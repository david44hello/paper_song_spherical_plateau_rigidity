# Verification and Assumption Audit (`366-CJ`, Version 1, Edition 1644)

## Automated Machine Checks

All proofs in `SphericalPlateau` are checked on Lean `v4.37.1` with `autoImplicit = false`, zero `sorry`, and zero custom axioms:

- `lake build SphericalPlateau`: exit code `0`, zero errors, zero warnings.
- `lake env lean PrintAxioms.lean`: all 87 audited declarations (17 main theorems/corollaries, 1 witness bundle check, and 69 unconditional pure-Mathlib engines) depend only on `[propext, Classical.choice, Quot.sound]`.
- `lake env leanchecker SphericalPlateau`: passed.
- `nanoda_bin 0.4.31` and `nanoda_bin 0.4.32` (on `leanexport` `.ndjson` of all 87 declarations): passed with `permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`.
- `con-ron --verified` and `con-leche --verified`: passed.

## Scope Honesty Summary

- **Classification:** Partial formalization (`own_steps=SOME`, `0` custom axioms).
- **Main theorem coverage:** 17 of 17 main theorem/corollary locations mapped in `SphericalPlateau/Paper/Statements.lean` and all 45 numbered environments mapped in `CLAIM_MAP.tsv`.
- **Directly invoked unconditional engines in main statements:**
  - `cor_ck_dist` (Cor. 5.1) and `cor_cm_dist` (Cor. 7.2) are proved directly via `PartIICore.cm_dist_arccos_sup_tendsto`;
  - `thm_below` (Thm. 1.10) is proved directly via `PartIVWords.thm_below_uniform_of_dense`;
  - `thm_energy` (Thm. 1.7) proves the energy lower bound directly via `PartIICore.cm_energy_lower_bound`;
  - `cor_answer` (Cor. 1.9) is deduced directly from `thm_entropy` (with the disjoint-union metric proved unconditionally in `PartIVAnalysis.cor_answer_disjoint_union_metric`);
  - `thm_unique` (Thm. 1.1) is deduced via `thm_stab`;
  - `thm_products` (Thm. 22.1) invokes the unconditional `0 < β < 1` proof alongside the analytic/counting/excision cores in `PartIVAnalysis`.
- **Standalone unconditional proofs of full paper lemmas/cores:**
  - `cj:words` (Lem. 15.2) is proved in full generality with zero geometric bridge assumptions;
  - `cm:square` (Prop. 6.1), `cn:comass` (Lem. 11.2), `cn:calibrated` (Lem. 12.1), `cj:pairs` (Lem. 17.2), `cj:conclusion` (Lem. 17.3), and the algebraic/analytic/combinatorial cores of `ck:measure`, `ck:algebra`, `ck:equal`, `ck:cut`, `cn:class`, `cn:leaves`, `cn:topology`, `cj:gap`, `cj:descend`, `cj:jacobian`, `cj:angles`, `thm:products`, and `thm:surfaces` are proved unconditionally in `SphericalPlateau/Proofs/*.lean`.
- **Remaining unformalized bridges:** All differential-geometric, geometric-measure-theory, and cited-literature inputs (including `366-BZ` v3 Lemmas 4.2, 16.1(c), 17.2, 18.4 and Theorem 1.14) are isolated as explicit typed fields in `SphericalPlateau/Defs/Interfaces.lean`, with non-vacuous compiled witnesses in `SphericalPlateau/Defs/Witnesses.lean`.
