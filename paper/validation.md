# Final paper validation

Updated 2026-11-28 local date. The frozen manuscript is eight pages, US Letter, with 1-inch margins and 11-point main text (10-point references). It includes the exact theorem, all explicit quantitative lemmas, final cubic descent, references, application-motivation caveat, Lean reproduction information and AI/human review disclosure.

## Mathematical fidelity

`mathematical-review.md` records PASS for the final source. During translation review, three omitted domain restrictions were restored: t>0 in the order-parameter consequence, eta>=0 in the bulk lemma, and h>0 in the clustering wrapper. The expanded approved proofs and the main parameter choice already contained these restrictions. The final manuscript has no unresolved mathematical correction.

The separate full-proof review is `../proofs/m2-theorem-review.md`; it independently checked all analytic dependencies. The exact parameter ledger passed all 36 rational checks and its symbolic identity. Those earlier reviews are distinct from the subsequent Lean formalization in `../formal/`. No review is represented as human approval.

The November 28 revision changes the date, adds the formalization/reproduction paragraph, updates the AI disclosure, and compacts the bibliography. The mathematical statement and analytic proof text are unchanged. See `../formal/kernel-audit.md` and `../formal/statement-audit.md` for the separate formal verification evidence.

## Build and visual checks

- LaTeX compiled twice successfully. No overfull boxes or undefined references remain; one benign underfull bibliography line remains.
- Poppler `pdfinfo` confirms eight unencrypted pages, correct title, `Prepared for Will` author metadata and `Research draft; human review pending` subject metadata.
- The initial version's eight pages were all rendered and visually inspected. For the November 28 revision, re-rendered and inspected the changed title page and final disclosure/reference page (90/100 dpi). The final document remains eight pages; all seven references fit on its last page. No clipping, overlap or missing glyphs were found.
- Extracted the complete text with `pdftotext -layout` as an additional integrity check. Rendered PNGs and extracted text are rebuildable intermediates under ignored `tmp/pdfs/`.
- Editable source and final PDF are committed; auxiliary LaTeX files are ignored. `../scripts/build_paper.sh` rebuilds the document.

## Frozen artifact hashes

| Artifact | SHA-256 |
| --- | --- |
| paper/explicit-kuramoto-bound.tex | FAE39B94DC713D91007880008619FA724571B997ABE075F84D81875BD41AE4C4 |
| output/pdf/explicit-kuramoto-bound.pdf | 14444BEEABD171FC5459D639EBE520F9B53FCBA83A9D10EABCCCF5BAF5E3485C |

The PDF includes build timestamps, so a later rebuild can have a different PDF hash with identical content. No external submission or author contact occurred. Will's review of the theorem and key proof steps remains outstanding.
