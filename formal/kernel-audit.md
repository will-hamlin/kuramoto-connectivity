# Kernel audit: public report

The complete public report is [docs/verification.md](../docs/verification.md).

The independent local verification on 2026-11-28 passed a clean build of all
47 proof modules and both axiom-audit implementations over the same 514 theorem
declarations. The dependency union is exactly `propext`, `Classical.choice`,
and `Quot.sound`. The synthetic-axiom negative control was rejected.

All 52 source/configuration files in `verification/source-hashes.json` match
the checked artifacts. The public package preserves those files byte-for-byte.
Machine-specific paths and the private pre-build inventory were omitted from
this public summary; the proof sources and successful verification logs are
unchanged. See the report for the toolchain pins, compiled statement checks,
reproduction commands, and trust boundary.
