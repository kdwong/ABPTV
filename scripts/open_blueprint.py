"""Serve the existing mdblueprint preview locally and open the ABPTV catalogue."""

from __future__ import annotations

import argparse
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import socket
from urllib.error import URLError
from urllib.request import urlopen
import webbrowser

from blueprint_preview import prepare_preview


CATALOGUE = "/RepresentationTheory/RealCoveringGroups/index.html"


class PreviewHandler(SimpleHTTPRequestHandler):
    """Serve current proof statuses without retaining earlier responses."""

    def end_headers(self) -> None:
        self.send_header("Cache-Control", "no-store")
        super().end_headers()


class PreviewServer(ThreadingHTTPServer):
    # Windows otherwise permits two servers to bind the same listening port.
    allow_reuse_address = False

    def server_bind(self) -> None:
        if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()


def main() -> None:
    repository = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=Path, default=repository.parent / "tmp" / "site")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--no-open", action="store_true", help="Serve without opening a browser")
    parser.add_argument(
        "--prepared", action="store_true",
        help="Serve an already prepared publication without regenerating its catalogues",
    )
    arguments = parser.parse_args()
    site = arguments.site.resolve()
    if not (site / CATALOGUE.lstrip("/")).is_file():
        parser.error(
            f"The rendered ABPTV catalogue was not found under {site}. "
            "Generate the mdblueprint preview first, or supply --site."
        )

    if not arguments.prepared:
        try:
            prepare_preview(site)
        except (OSError, ValueError) as error:
            parser.error(str(error))

    url = f"http://127.0.0.1:{arguments.port}{CATALOGUE}"
    try:
        server = PreviewServer(
            ("127.0.0.1", arguments.port),
            partial(PreviewHandler, directory=str(site)),
        )
    except OSError:
        try:
            with urlopen(url, timeout=3) as response:
                existing = response.read(1024 * 1024)
            if (b"Langlands and Unitary Shimura Correspondences" not in existing
                    and b'id="abptv-graph-link"' not in existing):
                raise ValueError("The port belongs to another service")
        except (OSError, URLError, ValueError) as probe_error:
            parser.error(f"Port {arguments.port} is unavailable; choose another --port. {probe_error}")
        print(f"The local ABPTV blueprint is already available: {url}", flush=True)
        if not arguments.no_open:
            webbrowser.open(url)
        return

    print(f"ABPTV mathematical blueprint: {url}", flush=True)
    print("Keep this task running while reading. Press Ctrl+C here to stop it.", flush=True)
    if not arguments.no_open:
        webbrowser.open(url)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
