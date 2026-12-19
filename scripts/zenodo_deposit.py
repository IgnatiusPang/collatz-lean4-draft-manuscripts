#!/usr/bin/env python3
# Copyright (c) 2026 Ignatius Pang.
# SPDX-License-Identifier: Apache-2.0
"""Zenodo REST API deposition, packaging, and git-push sync tool for collatz-lean4-draft-manuscripts.

Modular, strictly loop-free OOP implementation (`map` / `filter` only; zero
``for``/``while`` loops or comprehensions). Packages strictly committed Git tree
revisions via ``git archive`` under Concept RecID ``24750297``
(``10.5281/zenodo.24750297``).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from datetime import date
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Dict, List, Optional, Tuple
import urllib.error
import urllib.parse
import urllib.request

ROOT_DIR = Path(__file__).resolve().parent.parent
DIST_DIR = ROOT_DIR / "dist"
CITATIONS_PATH = ROOT_DIR / "CITATION.cff"
ZENODO_JSON_PATH = ROOT_DIR / ".zenodo.json"

REPO_SLUG = "collatz-lean4-draft-manuscripts"
CONCEPT_RECID = "24750297"
CONCEPT_DOI = "10.5281/zenodo.24750297"

PROD_HOST = "zenodo.org"
SANDBOX_HOST = "sandbox.zenodo.org"

EXCLUDE_DIRS = frozenset({".git", ".lake", ".worktrees", "__pycache__", "dist", "target"})
EXCLUDE_EXTS = frozenset({".DS_Store", ".c", ".dll", ".dylib", ".ilean", ".llbc", ".o", ".olean", ".pyc", ".so"})
EXCLUDE_NAMES = frozenset({".DS_Store", ".env"})


@dataclass(frozen=True)
class ZenodoConfig:
    """Immutable configuration holding repository paths and Zenodo Concept DOI constants."""

    root_dir: Path = ROOT_DIR
    dist_dir: Path = DIST_DIR
    citations_path: Path = CITATIONS_PATH
    zenodo_json_path: Path = ZENODO_JSON_PATH
    repo_slug: str = REPO_SLUG
    concept_recid: str = CONCEPT_RECID
    concept_doi: str = CONCEPT_DOI
    prod_host: str = PROD_HOST
    sandbox_host: str = SANDBOX_HOST


@dataclass(frozen=True)
class VersionBumper:
    """Semantic version parsing, normalisation, and metadata-file bumper."""

    config: ZenodoConfig = ZenodoConfig()

    @staticmethod
    def normalize_v_tag(version: str) -> str:
        """Return canonical ``vX.Y.Z`` version label."""
        return f"v{version.strip().lstrip('v')}"

    @staticmethod
    def strip_v(version: str) -> str:
        """Return bare ``X.Y.Z`` semantic version string."""
        return version.strip().lstrip("v")

    @classmethod
    def bump_semver(cls, version: str, part: str) -> str:
        """Increment ``major``, ``minor``, or ``patch`` component of ``X.Y.Z``."""
        parts = cls.strip_v(version).split(".")
        if len(parts) != 3 or not all(map(str.isdigit, parts)):
            raise ValueError(f"Unsupported semantic version '{version}'; expected X.Y.Z")
        major, minor, patch = int(parts[0]), int(parts[1]), int(parts[2])
        if part == "major":
            return f"{major + 1}.0.0"
        if part == "minor":
            return f"{major}.{minor + 1}.0"
        if part == "patch":
            return f"{major}.{minor}.{patch + 1}"
        raise ValueError(f"Unknown bump part: {part}")

    def read_cff_version(self) -> str:
        """Read current semantic version from ``CITATION.cff``."""
        text = self.config.citations_path.read_text(encoding="utf-8")
        match = re.search(r'^version:\s*["\']?([^"\'\r\n]+)["\']?', text, flags=re.MULTILINE)
        if not match:
            raise ValueError(f"Could not find 'version:' field in {self.config.citations_path}")
        return self.strip_v(match.group(1))

    def apply_bump(self, part: str) -> str:
        """Bump ``CITATION.cff`` and ``.zenodo.json`` in place and return ``vX.Y.Z``."""
        new_ver = self.bump_semver(self.read_cff_version(), part)
        new_tag = self.normalize_v_tag(new_ver)
        today = date.today().isoformat()

        cff_text = self.config.citations_path.read_text(encoding="utf-8")
        cff_text = re.sub(
            r'^(version:\s*)["\']?[^"\'\r\n]+["\']?',
            lambda m: f'{m.group(1)}"{new_ver}"',
            cff_text,
            count=1,
            flags=re.MULTILINE,
        )
        cff_text = re.sub(
            r'^(date-released:\s*)["\']?[^"\'\r\n]+["\']?',
            lambda m: f'{m.group(1)}"{today}"',
            cff_text,
            count=1,
            flags=re.MULTILINE,
        )
        cff_text = re.sub(
            r'^(doi:\s*)["\']?[^"\'\r\n]+["\']?',
            lambda m: f'{m.group(1)}"{self.config.concept_doi}"',
            cff_text,
            count=1,
            flags=re.MULTILINE,
        )
        self.config.citations_path.write_text(cff_text, encoding="utf-8")

        zen_data = json.loads(self.config.zenodo_json_path.read_text(encoding="utf-8"))
        zen_data["version"] = new_tag
        self.config.zenodo_json_path.write_text(
            json.dumps(zen_data, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
        print(f"Bumped CITATION.cff -> {new_ver} (Concept DOI {self.config.concept_doi}) and .zenodo.json -> {new_tag}")
        return new_tag


@dataclass(frozen=True)
class GitArchivePackager:
    """Packages strictly committed Git tree revisions via ``git archive``."""

    config: ZenodoConfig = ZenodoConfig()

    def run_git(self, args: List[str], capture: bool = True) -> subprocess.CompletedProcess:
        """Run git in ``config.root_dir`` and fail loudly on non-zero exit."""
        res = subprocess.run(
            ["git", "-C", str(self.config.root_dir), *args],
            capture_output=capture,
            text=True,
            check=False,
        )
        if res.returncode != 0:
            err = (res.stderr or res.stdout or "").strip()
            print(f"Git error ({' '.join(args)}): {err}", file=sys.stderr)
            sys.exit(res.returncode or 1)
        return res

    @staticmethod
    def is_allowed_rel_path(rel_path: str) -> bool:
        """Return True if a committed Git path belongs in the Zenodo archive."""
        if not rel_path:
            return False
        fpath = Path(rel_path)
        parts = fpath.parts
        if any(map(lambda p: p in EXCLUDE_DIRS or p.startswith("private"), parts[:-1])):
            return False
        if fpath.name in EXCLUDE_NAMES or fpath.suffix in EXCLUDE_EXTS or "private" in parts:
            return False
        return True

    def collect_committed_paths(self, git_ref: str = "HEAD") -> Tuple[str, ...]:
        """Return sorted committed paths at ``git_ref`` excluding build caches."""
        res = self.run_git(["ls-tree", "-r", "-z", "--name-only", git_ref])
        return tuple(sorted(filter(self.is_allowed_rel_path, res.stdout.split("\0"))))

    def package(self, version: str, git_ref: str = "HEAD") -> Path:
        """Create a clean distribution archive from committed ``git_ref`` via ``git archive``."""
        v_tag = VersionBumper.normalize_v_tag(version)
        self.config.dist_dir.mkdir(parents=True, exist_ok=True)
        prefix = f"{self.config.repo_slug}-{v_tag}"
        archive_path = self.config.dist_dir / f"{prefix}.zip"
        if archive_path.exists():
            archive_path.unlink()

        allowed = self.collect_committed_paths(git_ref)
        if not allowed:
            print(f"ERROR: No files matched under git ref '{git_ref}'.", file=sys.stderr)
            sys.exit(1)

        self.run_git([
            "archive",
            "--format=zip",
            f"--prefix={prefix}/",
            f"--output={archive_path}",
            git_ref,
            "--",
            *allowed,
        ])
        size_mb = archive_path.stat().st_size / (1024 * 1024)
        print(f"Packaged {len(allowed)} committed files from {git_ref} into {archive_path} ({size_mb:.2f} MB)")
        return archive_path


@dataclass(frozen=True)
class ZenodoApiClient:
    """Thin authenticated REST client for Zenodo / InvenioRDM deposition endpoints."""

    host: str
    token: str
    concept_recid: str = CONCEPT_RECID

    def api_url(self, path: str, query: str = "") -> str:
        """Construct a Zenodo HTTPS API URL."""
        return urllib.parse.urlunsplit(("https", self.host, path, query, ""))

    def request(
        self,
        url: str,
        method: str = "GET",
        data: Optional[bytes] = None,
        headers: Optional[Dict[str, str]] = None,
    ):
        """Execute an authenticated HTTP request against Zenodo."""
        req_headers = dict(headers or {})
        req_headers["Authorization"] = f"Bearer {self.token}"
        req = urllib.request.Request(url, data=data, headers=req_headers, method=method)
        try:
            with urllib.request.urlopen(req, timeout=300) as resp:
                raw = resp.read()
                return json.loads(raw.decode("utf-8")) if raw else {}
        except urllib.error.HTTPError as err:
            body = err.read().decode("utf-8", errors="replace")
            print(f"Zenodo HTTP {err.code} on {method} {url}: {body}", file=sys.stderr)
            sys.exit(1)
        except urllib.error.URLError as err:
            print(f"Network error on {method} {url}: {err.reason}", file=sys.stderr)
            sys.exit(1)

    def find_concept_depositions(self) -> List[dict]:
        """List depositions belonging to ``concept_recid``."""
        items = self.request(self.api_url("/api/deposit/depositions", "size=100"), method="GET")
        if not isinstance(items, list):
            return []
        return list(filter(lambda d: str(d.get("conceptrecid", "")) == self.concept_recid, items))

    def delete_draft_files(self, draft_id: int, draft_data: dict) -> None:
        """Remove inherited files from a new-version draft before uploading the replacement zip."""
        files = draft_data.get("files", ())
        if not files:
            return

        def _remove_one(fobj: dict) -> None:
            fid = fobj.get("id")
            target = fobj.get("links", {}).get("self") or self.api_url(f"/api/deposit/depositions/{draft_id}/files/{fid}")
            self.request(target, method="DELETE")

        _ = tuple(map(_remove_one, files))
        print(f"Removed {len(files)} inherited file(s) from draft {draft_id}.")

    def create_or_recover_newversion_draft(self, latest_pub_id: int) -> dict:
        """Create a new-version draft via InvenioRDM endpoint, falling back to legacy API."""
        rdm_url = self.api_url(f"/api/records/{latest_pub_id}/versions")
        req = urllib.request.Request(
            rdm_url,
            data=b"",
            headers={"Authorization": f"Bearer {self.token}"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=300) as resp:
                raw = resp.read()
                rdm_resp = json.loads(raw.decode("utf-8")) if raw else {}
            draft_id = int(rdm_resp["id"])
            return self.request(self.api_url(f"/api/deposit/depositions/{draft_id}"), method="GET")
        except urllib.error.HTTPError:
            nv_resp = self.request(self.api_url(f"/api/deposit/depositions/{latest_pub_id}/actions/newversion"), method="POST")
            latest_draft_url = nv_resp.get("links", {}).get("latest_draft")
            if not latest_draft_url:
                refreshed = self.find_concept_depositions()
                refreshed_drafts = tuple(filter(lambda d: not bool(d.get("submitted")), refreshed))
                if not refreshed_drafts:
                    print("ERROR: Could not locate newly created draft after actions/newversion.", file=sys.stderr)
                    sys.exit(1)
                draft_id_fb = max(refreshed_drafts, key=lambda d: int(d["id"]))["id"]
                latest_draft_url = self.api_url(f"/api/deposit/depositions/{draft_id_fb}")
            return self.request(latest_draft_url, method="GET")


@dataclass(frozen=True)
class ZenodoSyncOrchestrator:
    """Orchestrates version bumping, packaging, Git tagging/pushing, and Zenodo deposition."""

    config: ZenodoConfig = ZenodoConfig()

    @staticmethod
    def resolve_token(sandbox: bool) -> str:
        """Read Zenodo Personal Access Token strictly from environment variables."""
        expected = "ZENODO_SANDBOX_TOKEN" if sandbox else "ZENODO_TOKEN"
        token = os.environ.get(expected)
        if not token:
            print(f"ERROR: Missing required environment variable {expected}.", file=sys.stderr)
            sys.exit(1)
        return token

    def build_metadata_payload(self, version: str) -> dict:
        """Load ``.zenodo.json`` metadata and attach version + publication date."""
        if not self.config.zenodo_json_path.exists():
            print(f"ERROR: Missing metadata file {self.config.zenodo_json_path}", file=sys.stderr)
            sys.exit(1)
        raw_meta = json.loads(self.config.zenodo_json_path.read_text(encoding="utf-8"))
        meta = dict(filter(lambda kv: kv[0] not in {"doi", "conceptdoi", "prereserve_doi"}, raw_meta.items()))
        meta["version"] = VersionBumper.normalize_v_tag(version)
        meta["publication_date"] = date.today().isoformat()
        return {"metadata": meta}

    def run_deposition(self, args: argparse.Namespace) -> None:
        """Run idempotent Zenodo new-version upload and optional publication."""
        bumper = VersionBumper(self.config)
        packager = GitArchivePackager(self.config)
        host = self.config.sandbox_host if args.sandbox else self.config.prod_host
        env_label = "Sandbox" if args.sandbox else "Production"
        client = ZenodoApiClient(host=host, token=self.resolve_token(args.sandbox), concept_recid=self.config.concept_recid)
        v_tag = bumper.normalize_v_tag(args.version or bumper.read_cff_version())

        matching = client.find_concept_depositions()
        published = tuple(filter(lambda d: bool(d.get("submitted")), matching))
        drafts = tuple(filter(lambda d: not bool(d.get("submitted")), matching))
        latest_pub = max(published, key=lambda d: int(d["id"])) if published else None

        if latest_pub is not None:
            pub_ver = str(latest_pub.get("metadata", {}).get("version", ""))
            if bumper.strip_v(pub_ver) == bumper.strip_v(v_tag):
                print(
                    f"ZENODO_ALREADY_AT_VERSION: {v_tag} "
                    f"(concept_doi={self.config.concept_doi}, version_doi={latest_pub.get('doi')}, record_id={latest_pub.get('id')})"
                )
                return

        if args.deposition_id:
            draft_data = client.request(client.api_url(f"/api/deposit/depositions/{args.deposition_id}"), method="GET")
        elif drafts:
            existing_draft = max(drafts, key=lambda d: int(d["id"]))
            draft_data = client.request(client.api_url(f"/api/deposit/depositions/{existing_draft['id']}"), method="GET")
        elif latest_pub is not None:
            draft_data = client.create_or_recover_newversion_draft(int(latest_pub["id"]))
        elif args.initial_create or args.sandbox:
            draft_data = client.request(
                client.api_url("/api/deposit/depositions"),
                method="POST",
                data=b"{}",
                headers={"Content-Type": "application/json"},
            )
        else:
            print(
                f"ERROR: No existing deposition found on {env_label} for Concept RecID {self.config.concept_recid}. "
                "Refusing to create a stray Concept DOI without --initial-create.",
                file=sys.stderr,
            )
            sys.exit(1)

        draft_id = int(draft_data["id"])
        reserved_doi = draft_data.get("metadata", {}).get("prereserve_doi", {}).get("doi", "N/A")
        html_url = draft_data.get("links", {}).get("html", "")
        print(f"[{env_label}] Draft ID: {draft_id} | Reserved DOI: {reserved_doi}")
        if html_url:
            print(f"[{env_label}] Draft URL: {html_url}")

        client.delete_draft_files(draft_id, draft_data)
        draft_data = client.request(client.api_url(f"/api/deposit/depositions/{draft_id}"), method="GET")
        bucket_url = draft_data["links"]["bucket"]

        archive_path = packager.package(v_tag, git_ref=args.git_ref)
        client.request(
            f"{bucket_url}/{archive_path.name}",
            method="PUT",
            data=archive_path.read_bytes(),
            headers={"Content-Type": "application/octet-stream"},
        )
        print(f"[{env_label}] Uploaded {archive_path.name} to bucket.")

        meta_bytes = json.dumps(self.build_metadata_payload(v_tag)).encode("utf-8")
        client.request(
            client.api_url(f"/api/deposit/depositions/{draft_id}"),
            method="PUT",
            data=meta_bytes,
            headers={"Content-Type": "application/json"},
        )
        print(f"[{env_label}] Updated metadata for {v_tag}.")

        if args.publish:
            pub_data = client.request(client.api_url(f"/api/deposit/depositions/{draft_id}/actions/publish"), method="POST")
            print(
                f"ZENODO_PUBLISHED: concept_doi={pub_data.get('conceptdoi', self.config.concept_doi)} "
                f"version_doi={pub_data.get('doi', reserved_doi)} version={v_tag} record_id={pub_data.get('id', draft_id)}"
            )
        else:
            print(f"[{env_label}] Draft saved (unpublished). Re-run with --deposition-id {draft_id} --publish to mint DOI.")

    def run_sync_push(self, args: argparse.Namespace) -> None:
        """Create/verify annotated git tag on HEAD, push branch + tag, and publish to Zenodo."""
        bumper = VersionBumper(self.config)
        packager = GitArchivePackager(self.config)
        v_tag = bumper.normalize_v_tag(args.version or bumper.read_cff_version())
        head_sha = packager.run_git(["rev-parse", "HEAD"]).stdout.strip()
        tag_check = subprocess.run(
            ["git", "-C", str(self.config.root_dir), "rev-parse", "-q", "--verify", f"refs/tags/{v_tag}^{{commit}}"],
            capture_output=True,
            text=True,
            check=False,
        )
        if tag_check.returncode == 0:
            tag_sha = tag_check.stdout.strip()
            if tag_sha != head_sha:
                print(
                    f"ERROR: Existing tag {v_tag} points to {tag_sha[:7]}, not HEAD {head_sha[:7]}. Bump version first.",
                    file=sys.stderr,
                )
                sys.exit(1)
        else:
            packager.run_git(["tag", "-a", v_tag, "-m", f"Release {v_tag}"])
            print(f"Created annotated git tag {v_tag} on {head_sha[:7]}.")

        packager.run_git(["push", args.remote, args.branch, v_tag], capture=False)
        sync_args = argparse.Namespace(
            version=v_tag,
            git_ref=v_tag,
            deposition_id=args.deposition_id,
            sandbox=args.sandbox,
            publish=True,
            initial_create=args.initial_create,
        )
        self.run_deposition(sync_args)


_DEFAULT_BUMPER = VersionBumper()
_DEFAULT_PACKAGER = GitArchivePackager()
_DEFAULT_ORCHESTRATOR = ZenodoSyncOrchestrator()

normalize_v_tag = VersionBumper.normalize_v_tag
strip_v = VersionBumper.strip_v
bump_semver = VersionBumper.bump_semver
read_cff_version = _DEFAULT_BUMPER.read_cff_version
apply_version_bump = _DEFAULT_BUMPER.apply_bump
collect_committed_paths = _DEFAULT_PACKAGER.collect_committed_paths
package_repository = _DEFAULT_PACKAGER.package
run_deposition = _DEFAULT_ORCHESTRATOR.run_deposition
run_sync_push = _DEFAULT_ORCHESTRATOR.run_sync_push


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=f"Package, sync, and deposit {REPO_SLUG} on Zenodo.")
    parser.add_argument("--version", default=None, help="Target version label (defaults to CITATION.cff version).")
    parser.add_argument("--git-ref", default="HEAD", help="Committed Git ref to archive (default: HEAD).")
    parser.add_argument("--bump", choices=("patch", "minor", "major"), default=None, help="Bump CITATION.cff/.zenodo.json and exit.")
    parser.add_argument("--package", action="store_true", help="Build clean zip under dist/ from --git-ref only.")
    parser.add_argument("--new-version", action="store_true", help="Create/reuse new-version draft under Concept DOI.")
    parser.add_argument("--deposition-id", type=int, default=None, help="Explicit draft deposition ID to update.")
    parser.add_argument("--sandbox", action="store_true", help="Use sandbox.zenodo.org instead of production.")
    parser.add_argument("--publish", action="store_true", help="Publish deposition and mint permanent Version DOI.")
    parser.add_argument("--initial-create", action="store_true", help="Allow initial Concept DOI creation if absent.")
    parser.add_argument("--sync-push", action="store_true", help="Tag HEAD, push branch + tag to remote, and publish to Zenodo.")
    parser.add_argument("--remote", default="origin", help="Git remote for --sync-push (default: origin).")
    parser.add_argument("--branch", default="main", help="Git branch for --sync-push (default: main).")
    return parser.parse_args(argv)


def main() -> None:
    args = parse_args()
    if args.bump:
        apply_version_bump(args.bump)
        return
    if args.package:
        v_tag = normalize_v_tag(args.version or read_cff_version())
        package_repository(v_tag, git_ref=args.git_ref)
        return
    if args.sync_push:
        run_sync_push(args)
        return
    run_deposition(args)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | zenodo_deposit.py | Approved | 2026-12-19
