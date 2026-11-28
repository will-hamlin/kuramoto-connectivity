# Proofs and verification

Start with `m2-theorem.md`: the complete explicit upper-bound proof with eta=2^-601. The four auxiliary proof files are `m2-order-parameters.md`, `m2-clustering.md`, `m2-bulk.md` and `m2-exceptional.md`. Each has a separate approved review; `m2-theorem-review.md` independently rechecks the whole proof, and `m2-statement-review.md` compares the claim with the mission.

`m2-plan.md` preserves the dependency plan. `../certify/m2_constants.py` checks all fixed rational choices and one polynomial identity; it is not a proof of the analytic lemmas. The complete theorem is now formally verified in [Lean](../formal/Kuramoto/Final.lean); see [verification](../docs/verification.md). Will has not yet independently reviewed the mathematics.
