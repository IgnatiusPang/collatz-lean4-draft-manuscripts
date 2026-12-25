#!/usr/bin/env python3
"""Local HTTP server for the Collatz Wall Observatory web application."""

from __future__ import annotations

import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

WEB_ROOT = Path(__file__).resolve().parent


def build_server(host: str, port: int) -> ThreadingHTTPServer:
    """Create a quiet ThreadingHTTPServer rooted at the observatory folder."""
    handler = partial(SimpleHTTPRequestHandler, directory=str(WEB_ROOT))
    return ThreadingHTTPServer((host, port), handler)


def main() -> None:
    parser = argparse.ArgumentParser(description="Serve Collatz Wall Observatory locally.")
    parser.add_argument("--host", default="127.0.0.1", help="Bind host (default: 127.0.0.1)")
    parser.add_argument("--port", type=int, default=8765, help="Bind port (default: 8765)")
    args = parser.parse_args()

    server = build_server(args.host, args.port)
    print(f"Serving Collatz Wall Observatory at http://{args.host}:{args.port}/")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down server.")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
