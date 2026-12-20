"""Declarative loop-free OOP CLI framework (`AsciiTable`, `CliOutputEmitter`, `CliCommandRegistry`)."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import reduce
import json
from typing import Callable, Dict, List, Optional, Sequence, Tuple


@dataclass(frozen=True)
class AsciiTable:
    """Immutable loop-free ASCII table formatter and CSV integer parser."""

    padding: str = "  "

    def format_table(self, headers: Sequence[str], rows: Sequence[Sequence[object]]) -> str:
        """Render aligned right-justified ASCII table with zero imperative loops."""
        hdrs = tuple(map(str, headers))
        str_rows = tuple(map(lambda row: tuple(map(str, row)), rows))
        init_widths = tuple(map(len, hdrs))

        def _merge_widths(cur_w: Tuple[int, ...], row: Tuple[str, ...]) -> Tuple[int, ...]:
            return tuple(map(lambda pair: pair[0] if pair[0] >= len(pair[1]) else len(pair[1]), zip(cur_w, row)))

        widths = reduce(_merge_widths, str_rows, init_widths)
        pad = self.padding

        def _render_row(cells: Tuple[str, ...]) -> str:
            return pad.join(map(lambda pair: pair[0].rjust(pair[1]), zip(cells, widths)))

        header_line = _render_row(hdrs)
        sep_line = pad.join(map(lambda w: "-" * w, widths))
        body_lines = tuple(map(_render_row, str_rows))
        return "\n".join((header_line, sep_line) + body_lines)

    def format_dicts(
        self,
        headers: Sequence[str],
        keys: Sequence[str],
        rows: Sequence[Dict[str, object]],
        default: str = "",
    ) -> str:
        """Render aligned right-justified ASCII table from dictionary rows loop-free."""
        return self.format_table(
            tuple(headers),
            tuple(map(lambda r: tuple(map(lambda k: str(r.get(k, default)), keys)), rows)),
        )

    @staticmethod
    def parse_int_csv(raw: str) -> List[int]:
        """Parse comma-separated integers cleanly without imperative loops."""
        parts = filter(lambda s: bool(s), map(lambda tok: tok.strip(), raw.split(",")))
        return list(map(int, parts))


@dataclass(frozen=True)
class CliOutputEmitter:
    """Immutable JSON / human-readable output emitter."""

    indent: int = 2

    def emit(
        self,
        payload: Dict[str, object],
        as_json: bool,
        printer: Optional[Callable[[Dict[str, object]], None]] = None,
    ) -> None:
        """Emit either indented JSON or formatted human-readable output."""
        if as_json or printer is None:
            print(json.dumps(payload, indent=self.indent))
        else:
            printer(payload)


@dataclass(frozen=True)
class ArgSpec:
    """Declarative specification for one `argparse` option or positional argument."""

    flags: Tuple[str, ...]
    kwargs: Dict[str, object]

    def register(self, parser: argparse.ArgumentParser) -> None:
        """Attach this argument to `parser`."""
        parser.add_argument(*self.flags, **self.kwargs)


@dataclass(frozen=True)
class SubcommandSpec:
    """Declarative subcommand specification pairing parser args with a handler callable."""

    name: str
    help_text: str
    args: Tuple[ArgSpec, ...]
    handler: Callable[[argparse.Namespace], None]

    def register(self, subparsers: argparse._SubParsersAction) -> None:
        """Register this subcommand and all its arguments onto `subparsers`."""
        parser = subparsers.add_parser(self.name, help=self.help_text)
        _ = tuple(map(lambda spec: spec.register(parser), self.args))


@dataclass(frozen=True)
class ProbeSubcommandSpec:
    """Declarative specification for a `Probe` + `Config` CLI subcommand."""

    name: str
    help_text: str
    args: Tuple[ArgSpec, ...]
    config_factory: Callable[[argparse.Namespace], object]
    probe_cls: type
    printer: Callable[[Dict[str, object]], None]

    def to_subcommand(self) -> SubcommandSpec:
        """Compile into a `SubcommandSpec` using `CliOutputEmitter`."""
        emitter = CliOutputEmitter()

        def _handle(ns: argparse.Namespace) -> None:
            cfg = self.config_factory(ns)
            emitter.emit(self.probe_cls().run(cfg).to_dict(), bool(ns.json), self.printer)

        return SubcommandSpec(name=self.name, help_text=self.help_text, args=self.args, handler=_handle)


@dataclass(frozen=True)
class CliCommandRegistry:
    """Immutable declarative CLI registry offering `O(1)` dict dispatch without loops."""

    specs: Tuple[SubcommandSpec, ...]
    dest_attr: str = "lab_command"

    def register_all(self, subparsers: argparse._SubParsersAction) -> None:
        """Register every subcommand spec onto `subparsers` loop-free."""
        _ = tuple(map(lambda spec: spec.register(subparsers), self.specs))

    def dispatch(self, args: argparse.Namespace) -> bool:
        """Dispatch `args` in `O(1)` via command-name mapping, returning True if handled."""
        cmd_name = getattr(args, self.dest_attr, None)
        if cmd_name is None:
            return False
        table = dict(map(lambda spec: (spec.name, spec.handler), self.specs))
        handler = table.get(cmd_name)
        if handler is None:
            return False
        handler(args)
        return True


_DEFAULT_TABLE = AsciiTable()
_DEFAULT_EMITTER = CliOutputEmitter()


def format_table(headers: Sequence[str], rows: Sequence[Sequence[object]]) -> str:
    """Format an aligned right-justified ASCII table loop-free."""
    return _DEFAULT_TABLE.format_table(headers, rows)


def format_dict_table(
    headers: Sequence[str],
    keys: Sequence[str],
    rows: Sequence[Dict[str, object]],
    default: str = "",
) -> str:
    """Format dictionary rows into an aligned ASCII table loop-free."""
    return _DEFAULT_TABLE.format_dicts(headers, keys, rows, default=default)


def parse_int_csv(raw: str) -> List[int]:
    """Parse a comma-separated list of integers loop-free."""
    return _DEFAULT_TABLE.parse_int_csv(raw)


def emit_output(
    payload: Dict[str, object],
    as_json: bool,
    printer: Optional[Callable[[Dict[str, object]], None]] = None,
) -> None:
    """Emit either JSON or formatted human-readable output."""
    _DEFAULT_EMITTER.emit(payload, as_json, printer)


__all__ = [
    "ArgSpec",
    "AsciiTable",
    "CliCommandRegistry",
    "CliOutputEmitter",
    "ProbeSubcommandSpec",
    "SubcommandSpec",
    "emit_output",
    "format_dict_table",
    "format_table",
    "parse_int_csv",
]

# APAF Bioinformatics | cli_framework.py | Approved | 2026-12-19
