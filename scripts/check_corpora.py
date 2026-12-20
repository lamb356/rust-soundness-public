#!/usr/bin/env python3
"""Run minirustty-check across all checked-in Wall A-D Green/Red corpora."""
from __future__ import annotations

import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / "lean" / ".lake" / "build" / "bin" / "minirustty-check"
FUEL = "50000"

CORPORA = [
    ("green_hard.json", "accept"),
    ("green_wall_b.json", "accept"),
    ("green_wall_c.json", "accept"),
    ("green_wall_d.json", "accept"),
    ("red_wall_b_extra.json", "reject"),
    ("red_wall_c.json", "reject"),
    ("red_wall_d.json", "reject"),
]


def main() -> int:
    bin_path = BIN
    if len(sys.argv) == 3 and sys.argv[1] == "--bin":
        bin_path = pathlib.Path(sys.argv[2])
    elif len(sys.argv) != 1:
        print("usage: check_corpora.py [--bin PATH]", file=sys.stderr)
        return 2
    if not bin_path.is_file():
        print(f"Missing binary: {bin_path} (run: cd lean && lake build MiniRustTy minirustty-check)", file=sys.stderr)
        return 2
    total = 0
    failures = 0
    for name, expected in CORPORA:
        data = json.loads((ROOT / "data" / name).read_text())
        entries = data["entries"]
        lines = []
        for idx, entry in enumerate(entries):
            ir = entry.get("ir_v1_1") if name == "red_wall_c.json" and "ir_v1_1" in entry else entry.get("ir")
            if ir is None:
                continue
            eid = entry.get("id", f"{name}:{idx}")
            lines.append(json.dumps({"id": eid, "ir": ir}))
        proc = subprocess.run(
            [str(bin_path), "--jsonl", "--fuel", FUEL],
            input="\n".join(lines) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        out_lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        if len(out_lines) != len(lines):
            print(f"FAIL {name}: expected {len(lines)} outputs, got {len(out_lines)}", file=sys.stderr)
            return 1
        ok = 0
        for ln in out_lines:
            res = json.loads(ln)
            verdict = res.get("verdict")
            if verdict == expected:
                ok += 1
            else:
                failures += 1
                print(f"  MISMATCH {name} / {res.get('id')}: expected={expected} got={verdict} detail={res.get('detail')}", file=sys.stderr)
        total += len(out_lines)
        print(f"{name:24s} {ok:3d}/{len(out_lines):3d} {expected}")
    if failures:
        print(f"FAILED: {failures}/{total} mismatches", file=sys.stderr)
        return 1
    print(f"PASS: {total}/{total} corpus entries matched expected verdicts.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
