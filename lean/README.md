<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron.**

Partial formalization of the paper's results: the algebraic, analytic, Fourier-calibration, ping-pong word, entropy, product-counterexample, and surface-conformal cores across Parts I–IV are proved directly with zero custom axioms, while all 17 main theorems and corollaries are formalized conditionally on explicitly typed cited literature results and named differential-geometric and geometric-measure-theory bridge steps of this paper's own proof (listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every theorem in this folder is checked by Lean's kernel | passed |
| nanoda and con-ron | Two independent proof checkers re-checked the exported proofs | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_song_spherical_plateau_rigidity/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Song's (2025) Spherical Plateau Rigidity Conjecture Holds

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_song_spherical_plateau_rigidity).

Lean 4 source: https://github.com/david44hello/paper_song_spherical_plateau_rigidity/tree/main/lean

## Scope and Status

This is a **partial formalization** built on Lean 4.37.1 and Mathlib with zero custom axioms and zero open proof placeholders. All 45 numbered environments of version 1 (13 theorems, 4 corollaries, 7 propositions, and 21 lemmas — including the 17 main theorem and corollary locations) are mapped in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

### Proved Directly Without Additional Geometric Assumptions

Every declaration below is proved unconditionally from Lean's three standard axioms on concrete real-object structures (with compiled non-vacuous witnesses in `SphericalPlateau/Defs/Witnesses.lean`):

- **Part I analytic, matrix, measure-theoretic, and Hilbert-space cores (`SphericalPlateau/Proofs/PartICore.lean`):**
  - Lemma 3.1 (`ck:measure`): exact Laplacian identity `Δ P_y(z) = -n h (1 - |∇ρ_z(y)|²) P_y(z) < 0` and interior measure vanishing `ν(Y) = 0` from `∫_Y f dν = 0` for strictly positive `f`;
  - Lemma 3.2 (`ck:algebra`): tangent-line convexity of `x ↦ x / (1 - t x)`, summed Jensen trace-derivative lower bound, strict positivity of `(d/dt) log q(t H₁)`, full strict monotonicity of `t ↦ q(t H₁)` on `(0, 1]`, Weierstrass product inequality, boundary degeneration bound `q(H) ≤ ε^{(n-3)/2} / ((n - 1)^{(n-1)/2} (1 - ε))`, and the exact strict dimension-3 gap `1 / 2 < (√3 / 2)³ = q₃`;
  - Lemma 3.3 (`ck:equal`): exact metric-scaling normalization `(h / (2 √n))^n (2^n q_n) = 1`, sharp Jacobian bound `≤ 1`, and almost-ODE norm triangle bound;
  - Lemma 3.4 (`ck:cut`): uniform derivative bound `2 + 4 (2 / ε) ≤ 66` on `{ε ≥ 1/8}`;
  - Proposition 4.1 Step 5 (`ck:inner`), Theorem 1.3 (`thm:stab`), Theorem 1.1 Step 3 (`thm:unique`), and Theorem 1.2 Step 4 (`thm:extrinsic`): Cauchy–Schwarz vanishing criterion, `4τ` triangle-inequality and good-pivot extraction on finite measure spaces, isometric-embedding limit identity, and finite-span linear isometry from inner-product preservation.
- **Part II energy, distance, conformal, and Kuratowski cores (`SphericalPlateau/Proofs/PartIICore.lean`):**
  - Proposition 6.1 (`cm:square`): exact pointwise and integral energy formula with the extra square `(h / 4)(n - d + 2)(1 - |∇ b_γ|²)` and the energy lower bound `∫ |df|² ≥ (h² / 4) vol(M)` (invoked directly by `thm_energy`);
  - Corollaries 5.1 and 7.2 (`ck:dist`, `cm:dist`): uniform `sup_γ` difference bound and uniform `arccos(sup_γ ·)` convergence (invoked directly by `cor_ck_dist` and `cor_cm_dist`);
  - Theorem 1.5 (`thm:rigid`, Caniato–Li–Song): 2D conformal trace inequality and `τ → 0⁺` area lower bound;
  - Theorem 1.6 (`thm:limits`): Kuratowski isometric embedding `sup_y |D(x, y) - D(x', y)| = D(x, x')` and the `L²(γ D)` reverse triangle inequality for the BCG approximating maps `f_c`.
- **Part III calibration, Fourier, Möbius, and topology cores (`SphericalPlateau/Proofs/PartIIICore.lean`):**
  - Lemma 11.1 (`cn:class`): exact finite-sum algebraic closedness `dΘ = 0` from the alternating orientation 2-cocycle identity;
  - Lemma 11.2 (`cn:comass`): complete Fourier-analytic comass bound `|Θ(u, v)| ≤ 8`, quantitative `|k| ≥ 2` spectral gap `8 √E₁ √F₁ + 4 √E₂ √F₂ ≤ 8 - 2 (E₂ + F₂)`, strict positivity of the interval variance `1 - (sin(π L) / (π L))² > 0` for `L > 0`, and `L²`-contraction `‖J u‖₂² ≤ ‖u‖₂²`;
  - Lemma 11.3 (`cn:leaves`): `L¹`-to-`L²` Lipschitz bound `∑ |ψ² - ψ'²| ≤ 2 ‖ψ - ψ'‖₂` and exact Möbius Poisson-kernel identity `P(w, ζ) P(z, A_w(ζ)) = P(A_{-w}(z), ζ)`;
  - Lemma 12.1 (`cn:calibrated`): almost-everywhere calibration `Θ_ω = 8` from `Θ_ω ≤ 8` and `∫ Θ_ω ≥ 8 μ(univ)`;
  - Proposition 13.3 (`cn:topology`) and Theorem 1.4 (`thm:classification`): multiplicity-one area count (`l = 1` and `N_j = 1`) and orthogonal-component distance `arccos 0 = π / 2`.
- **Part IV words, shortcuts-breed-words, descent, entropy, products, and surfaces cores (`SphericalPlateau/Proofs/PartIVWords.lean`, `SphericalPlateau/Proofs/PartIVAnalysis.lean`):**
  - Lemma 15.2 (`cj:words`): **complete unconditional proof** on any group action — ping-pong word injectivity, Poincaré-series divergence `¬ Summable`, and growth-rate bound `h' ≥ s`;
  - Proposition 15.1 (`cj:gap`): Gromov-hyperbolic containment `S_a ⊆ Q` and no-backtracking bound (Step 1), Busemann estimate (Step 2), overlap containment `S_b ⊆ a O_{r₂}(u o)` (Step 3), greedy Vitali extraction `greedyExtract` (Step 5), exponential margin upgrade `s > h₀` (Step 6), **complete deduction `(a) → (b)`** (`liminf |γ|_i ≥ ℓ(γ)`), and **complete contradiction step of (c)** via `cj_words`;
  - Proposition 16.1 (`cj:descend`) and Theorem 1.10 (`thm:below`): lift-distance lower bound from `cj:gap`(b) + closed-geodesic density, quotient-distance convergence from `cj:gap`(c), and **complete uniform convergence** on compact `N × N` from dense convergence and uniform Lipschitzness (invoked directly by `thm_below`);
  - Lemmas 17.2, 17.3, 18.1, and 20.1 (`cj:pairs`, `cj:conclusion`, `cj:jacobian`, `cj:angles`): Borel–Cantelli `μ(limsup E_j) = 0`, total-variation integral inequality, sharp natural-map Jacobian bound `|Jac F| ≤ (c / h₀)^n` and singular-value Gibbs-entropy stability `∑ (σ_j - 1 - log σ_j) ≤ -log(1 - δ)`, and angle convergence by supplementary-angle reversal;
  - Corollary 1.9 (`cor:answer`): **complete disjoint-union metric construction** on `M ⊕ N` extending `d_M` and `d_N` with `d(u, F u) = ε` on `U` (alongside direct deduction of `cor_answer` from `thm_entropy`);
  - Theorem 22.1 (`thm:products`): product entropy `h = √((h₁/α₁)² + (h₂/α₂)²)` and `β ∈ (0, 1)`, Cauchy–Schwarz speed inequality, ball-crossing estimate `(1 + 4/i)`, Margulis pair-counting bound `C² (K₁ + 1)(K₂ + 1) e^S`, strict shortcut distance drop, and codimension-`n₂` excision area decay (`n₂ ≥ 3`);
  - Theorem 23.1 (`thm:surfaces`): exact conformal `L²` identity `∫ (e^u - 1)² dσ ≤ 2 A (1 - 1 / h)` (eq. `cj:conf`) and collar-lemma systole lower bound `λ ≥ s² I_w / A`.

### Conditional Main Statements and Explicitly Typed Assumptions

All 17 main theorem and corollary locations in `SphericalPlateau/Paper/Statements.lean` are formalized conditionally on two openly separated classes of typed hypotheses (detailed in [WHAT_TO_READ.md](WHAT_TO_READ.md) and [AUDIT.md](AUDIT.md)):

1. **Cited external theorems from the literature:**
   - Besson–Courtois–Gallot (1991, 1995, 1996) and Ruan (2024) (unit-trace determinant inequality, spherical volume, natural map, and minimal entropy rigidity);
   - Furstenberg (1963) and Helgason (1984) (Poisson boundary uniqueness);
   - Song (2024, 2025), Sormani–Wenger (2011), Wenger (2005, 2011), Ambrosio–Kirchheim (2000), and Bonicatto–Del Nin–Pasqualetto (2022) (polyhedral approximation, intrinsic flat compactness, ultraproduct structure `(S1)`–`(S3)`, and 1-current cycle decomposition);
   - Bekka–de la Harpe–Valette (2008), Dixmier (1977), Myers–Steenrod, Hummel (1997), Thurston (1997), and uniformization;
   - Patterson–Sullivan (1979), Coornaert (1993), Roblin (2003), Margulis (1969), Katok (1982), and Mumford (1971);
   - Goel (companion paper `366-BZ` v3, Lemmas 4.2, 16.1(c), 17.2, 18.4 and Theorem 1.14: injective hull maps, inscribed volume lower semicontinuity, local retractions `R_β`, and local strict minimality).
2. **Differential-geometric and geometric-measure-theory steps of this paper's own proof not yet formalized from scratch (absent from Mathlib 4.37.1):**
   - **Part I (`thm:unique`, `thm:extrinsic`, `thm:stab`):** barycenter smooth manifold Hessian, BV push-forward & Poincaré inequality on hyperbolic balls (`ck:inner`), Fell weak-containment approximation (`ck:fell`), intrinsic flat limit + Lipschitz extension onto `P(M)`, and dense-set `G` construction + Myers–Steenrod isometry descent;
   - **Part II (`thm:energy`, `thm:rigid`, `thm:limits`):** Riemannian divergence theorem for `cm:square`, ball-Poincaré thick-part convergence (`cm:thick`), Deligne–Mumford pinching compactness, and flat-distance homotopy estimates on thick/thin parts;
   - **Part III (`thm:classification`):** ultralimit leaf bi-Lipschitz slicing (`cn:structure`), ideal-triangulation developing maps (`cn:develop`), horocycle winding cancellation (`cn:winding`), pinching homeomorphism (`cn:topology`), and atomless limit-set support (`cn:measures`);
   - **Part IV (`thm:entropy`, `cor:answer`, `thm:stable`, `thm:bilip`, `thm:every`, `thm:products`, `thm:surfaces`):** unit-tangent-bundle transversality and coarea formula (`cj:geodesics`), Sard/coarea domain `Ω_i` (`cj:good`), injective-hull maps and smoothing (`cj:maps`), CAT(0) comparison-angle semicontinuity + local distance charts + center-of-mass gluing (`thm:bilip`), smooth bump construction for `g_i` and `Z_i` (`thm:products`), and geodesic-flow ergodicity + Mumford compactness assembly (`thm:surfaces`).

## Guide

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the file-by-file map and [AUDIT.md](AUDIT.md) for the assumption and checker audit.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which installs Lean `v4.37.1` from `lean-toolchain`), then from this directory run:

```sh
lake build SphericalPlateau && lake env lean PrintAxioms.lean
```

Expected result: clean build with exit code `0`, zero warnings, and every declaration in `PrintAxioms.lean` depending only on Lean's three standard axioms.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
