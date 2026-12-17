#!/usr/bin/env python3
"""
Reusable Cryptography Repository Hygiene, Link, Hype-Word & Mermaid Graph Linter.

Synthesizes:
  - `bark-shield/scripts/verify_all.sh` Step 5 (personal paths, broken local links,
    PEM blocks, Rust `todo!/unimplemented!`, hype-word audit)
  - `BlockstreamResearch/calla/formal-verification/CLAUDE.md` Mermaid graph rules
    (semantic status colors, neutral subgraph frames, no invalid label chars).

Usage:
  python3 check_hygiene.py [REPO_ROOT] [--check-hype] [--check-mermaid] [--allow-local-paths]
"""
import argparse
import pathlib
import re
import subprocess
import sys

SKIP_DIRS = {"target", ".lake", "refs", "references", "papers", ".git", ".cache", ".work"}
ALLOWED_EXTS = {".rs", ".lean", ".py", ".sh", ".yml", ".yaml", ".toml", ".json", ".md"}

HYPE_TERMS = [
    "breakthroughs?", "revolutionary", "game-changing", "super-verification",
    "super-verified", "crushed", "unbreakable", "blazing", "dramatically",
    "massive", "shocking", "world-first", "immunized", "slashed", "slashing",
    "collapsing", "battle-tested", "dead-simple", "rock-solid", "bleeding-edge",
    "next-gen", "ultra-", "huge", "incredible",
]
MD_HYPE_RX = re.compile(
    r"(?:" + "|".join((r"\b" + w) if w.endswith("-") else (r"\b" + w + r"\b") for w in HYPE_TERMS) + r")",
    re.IGNORECASE,
)
MD_LINK_RX = re.compile(r"!?\[[^\]\n]*\]\(([^)\n]+)\)")


def collect_files(root: pathlib.Path) -> list[pathlib.Path]:
    res = subprocess.run(["git", "-C", str(root), "ls-files"], capture_output=True, text=True, check=False)
    files: list[pathlib.Path] = []
    if res.returncode == 0 and res.stdout.strip():
        for rel in res.stdout.splitlines():
            p = root / rel
            if p.is_file() and p.suffix in ALLOWED_EXTS and not any(part in SKIP_DIRS for part in p.parts):
                files.append(p)
    else:
        for p in sorted(root.rglob("*")):
            if any(part in SKIP_DIRS for part in p.parts):
                continue
            if p.is_file() and p.suffix in ALLOWED_EXTS:
                files.append(p)
    return files


def check_mermaid_block(rel: pathlib.Path, start_line: int, block: str) -> list[str]:
    issues: list[str] = []
    lines = block.splitlines()
    if not lines:
        return issues
    first = lines[0].strip()
    if first.startswith("flowchart"):
        subgraphs = []
        styled = set()
        for off, raw in enumerate(lines, 0):
            s = raw.strip()
            m_sg = re.match(r'^subgraph\s+([A-Za-z0-9_]+)\b', s)
            if m_sg:
                subgraphs.append((m_sg.group(1), start_line + off))
            m_st = re.match(r'^style\s+([A-Za-z0-9_]+)\s+fill:none', s)
            if m_st:
                styled.add(m_st.group(1))
            # Check quoted node labels for forbidden Mermaid characters (` # ; |)
            for lbl in re.findall(r'\["([^"]*)"\]', s):
                if any(ch in lbl for ch in ("`", "|")):
                    issues.append(f"{rel}:{start_line + off}: Mermaid label contains backtick or pipe: {lbl!r}")
        for sg, ln in subgraphs:
            if sg not in styled:
                issues.append(
                    f"{rel}:{ln}: Mermaid subgraph '{sg}' missing neutral frame 'style {sg} fill:none,stroke:#868e96'"
                )
    return issues


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("root", nargs="?", default=".")
    ap.add_argument("--check-hype", action="store_true", help="Flag marketing/hype terms in Markdown")
    ap.add_argument("--check-mermaid", action="store_true", help="Validate CALLA-style Mermaid graph hygiene")
    ap.add_argument("--allow-local-paths", action="store_true", help="Allow /Users/... local machine pointers")
    args = ap.parse_args()

    root = pathlib.Path(args.root).resolve()
    files = collect_files(root)

    forbidden = [
        ("PEM private key block", re.compile("BEGIN " + r"(?:RSA |EC |OPENSSH )?PRIVATE KEY")),
        ("local file URL", re.compile("file:" + "///")),
    ]
    if not args.allow_local_paths:
        forbidden.append(("personal Unix home path", re.compile(r"/(?:Users|home)/[A-Za-z0-9._-]+/")))
        forbidden.append(("personal Windows path", re.compile(r"[A-Za-z]:\\Users\\")))

    rust_stubs = re.compile(r"\b(?:to" + r"do|unimple" + r"mented)!\s*\(")
    violations: list[str] = []

    for p in files:
        rel = p.relative_to(root)
        try:
            text = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        for label, rx in forbidden:
            for m in rx.finditer(text):
                ln = text.count("\n", 0, m.start()) + 1
                violations.append(f"{rel}:{ln}: {label} ({m.group(0)!r})")
        if p.suffix == ".rs":
            for m in rust_stubs.finditer(text):
                ln = text.count("\n", 0, m.start()) + 1
                violations.append(f"{rel}:{ln}: unimplemented Rust stub")
        if p.suffix == ".md":
            in_fence = False
            in_mermaid = False
            mermaid_start = 0
            mermaid_lines: list[str] = []
            for ln, line in enumerate(text.splitlines(), 1):
                stripped = line.lstrip()
                if stripped.startswith("```"):
                    if not in_fence:
                        in_fence = True
                        if stripped.startswith("```mermaid"):
                            in_mermaid = True
                            mermaid_start = ln + 1
                            mermaid_lines = []
                    else:
                        if in_mermaid and args.check_mermaid:
                            violations.extend(check_mermaid_block(rel, mermaid_start, "\n".join(mermaid_lines)))
                        in_fence = False
                        in_mermaid = False
                    continue
                if in_mermaid:
                    mermaid_lines.append(line)
                    continue
                if args.check_hype:
                    for m in MD_HYPE_RX.finditer(line):
                        violations.append(f"{rel}:{ln}: hype word ({m.group(0)!r})")
                if not in_fence:
                    for m in MD_LINK_RX.finditer(line):
                        target = m.group(1).strip()
                        if target.startswith("<") and target.endswith(">"):
                            target = target[1:-1].strip()
                        if target.startswith(("http://", "https://", "mailto:", "#")):
                            continue
                        path_part = target.split("#", 1)[0].strip()
                        if not path_part:
                            continue
                        resolved = (p.parent / path_part).resolve()
                        try:
                            resolved.relative_to(root)
                        except ValueError:
                            violations.append(f"{rel}:{ln}: link escapes repo root ({target!r})")
                            continue
                        if not resolved.exists():
                            violations.append(f"{rel}:{ln}: broken local markdown link ({target!r})")

    if violations:
        print("HYGIENE CHECK FAILED:", file=sys.stderr)
        for v in violations:
            print(f"  - {v}", file=sys.stderr)
        return 1

    print(f"check_hygiene.py: OK ({len(files)} files checked, 0 violations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
