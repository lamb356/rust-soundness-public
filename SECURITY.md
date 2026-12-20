# Security Policy

## Reporting a Vulnerability

Please report soundness gaps, counterexamples, or checker bugs privately via **GitHub Security Advisories** (Private Vulnerability Reporting) on the repository's **Security** tab — do not open a public issue with a working compiler exploit.

Include:
- The commit or release tag.
- A minimal `rust_ir_v1` or `rust_cfg_v1` JSON reproducer (plus `--fuel` / `--wall-d` flags).
- Expected vs. actual exit code and JSON verdict.
