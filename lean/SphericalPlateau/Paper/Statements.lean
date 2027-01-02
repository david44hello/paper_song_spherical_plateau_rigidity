-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Interfaces
public import SphericalPlateau.Proofs.PartICore
public import SphericalPlateau.Proofs.PartIICore
public import SphericalPlateau.Proofs.PartIIICore
public import SphericalPlateau.Proofs.PartIVWords
public import SphericalPlateau.Proofs.PartIVAnalysis

@[expose] public section

/-!
# Main Paper Statements (Paper 366-CJ, Version 1, Edition 1644)

Formalizes all 17 main theorem and corollary locations of
*Song's (2025) Spherical Plateau Rigidity Conjecture Holds* (v1, edition 1644),
explicitly separating cited external theorems from unformalized differential-geometric and
geometric-measure-theory bridge steps, while directly invoking the unconditional pure-Mathlib
engines proved in `SphericalPlateau.Proofs.*`.

Every declaration comment below names its explicit hypotheses and indicates whether it invokes
a proved unconditional engine directly or wraps an explicit bridge field.
-/

namespace SphericalPlateau.Paper

open Filter SphericalPlateau SphericalPlateau.Interfaces
open SphericalPlateau.PartICore SphericalPlateau.PartIICore
open SphericalPlateau.PartIIICore SphericalPlateau.PartIVWords SphericalPlateau.PartIVAnalysis

/-! ### Part I Main Results (`thm:unique`, `thm:extrinsic`, `thm:stab`, `ck:dist`) -/

/-- **Theorem 1.3 (`thm:stab`, TeX L160):** Stability of the spherical Plateau problem on a
large Borel set `U ⊆ spt C` for polyhedral cycles of almost minimal mass (`n ≥ 3`).
Wraps `B.polyhedralStab` (BV push-forward + Poincaré bridge; the algebraic, Laplacian,
cutoff Lipschitz, Cauchy–Schwarz uniformity, and `4τ` triangle-inequality good-set cores
are proved unconditionally in `SphericalPlateau.Proofs.PartICore`). -/
theorem thm_stab (M : SphericalPlateauManifold) (B : PartIGeometricBridge M) :
    ∀ ε > 0, ∃ δ > 0, ∀ C : M.Cycle,
      M.mass C ≤ M.sphereVol + δ → M.StabClose C ε :=
  B.polyhedralStab

/-- **Theorem 1.1 (`thm:unique`, TeX L142):** Uniqueness of the spherical Plateau solution
for a closed oriented rank-one locally symmetric manifold `M` of dimension `n ≥ 3`:
every spherical Plateau solution is isomorphic to `P(M)`.
Deduces uniqueness from `thm_stab` via `B.uniqueFromStab` (the isometry-limit step is proved
unconditionally in `PartICore.ck_unique_isometry_limit`). -/
theorem thm_unique (M : SphericalPlateauManifold) (B : PartIGeometricBridge M) :
    ∀ S : M.Solution, M.Isomorphic S M.bcgSolution :=
  B.uniqueFromStab (thm_stab M B)

/-- **Theorem 1.2 (`thm:extrinsic`, TeX L148):** Extrinsic rigidity of equivariant immersions
of least volume into the unit sphere of an orthogonal representation weakly contained in the
regular representation (`n ≥ 3`).
Wraps `B.immersionVolLower` and `B.immersionRigidity` (the linear isometric span construction
is proved unconditionally in `PartICore.ck_extrinsic_linear_span_isometry`). -/
theorem thm_extrinsic (M : SphericalPlateauManifold) (B : PartIGeometricBridge M) :
    (∀ f : M.Immersion, M.volM ≤ M.immVol f) ∧
    (∀ f : M.Immersion, M.immVol f = M.volM → M.IsExtrinsicallyRigid f) :=
  ⟨B.immersionVolLower, B.immersionRigidity⟩

/-- **Corollary 5.1 (`ck:dist`, TeX L475):** Projected sphere distances converge to `d_P(x, x')`
almost everywhere from uniform inner-product convergence over `Γ` (Proposition 4.1, eq. `ck:unif`).
Proved directly and unconditionally via `PartIICore.cm_dist_arccos_sup_tendsto`. -/
theorem cor_ck_dist {Γ : Type*} [Nonempty Γ]
    {innerSeq phiSeq : ℕ → Γ → ℝ} {δ : ℕ → ℝ}
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ : Tendsto δ atTop (nhds 0))
    (hunif : ∀ i γ, |innerSeq i γ - phiSeq i γ| ≤ δ i)
    (h1 : ∀ i, 0 ≤ (⨆ γ, innerSeq i γ) ∧ (⨆ γ, innerSeq i γ) ≤ 1)
    (h2 : ∀ i, BddAbove (Set.range (phiSeq i)) ∧
      0 ≤ (⨆ γ, phiSeq i γ) ∧ (⨆ γ, phiSeq i γ) ≤ 1) :
    Tendsto (fun i => Real.arccos (⨆ γ, innerSeq i γ) - Real.arccos (⨆ γ, phiSeq i γ))
      atTop (nhds 0) :=
  cm_dist_arccos_sup_tendsto hδ0 hδ hunif h1 h2

/-! ### Part II Main Results (`thm:rigid`, `thm:limits`, `thm:energy`, `cm:dist`) -/

/-- **Theorem 1.7 (`thm:energy`, TeX L197):** Energy lower bound `∫_M |df_i|² ≥ (h² / 4) vol(M)`
and almost-everywhere distance convergence to `arccos(φ(d_M(x, x')))` for energy-minimizing
sequences (`n ≥ 2`).
Proves the energy lower bound directly from `B.energy_identity` using the unconditional engine
`PartIICore.cm_energy_lower_bound`, and invokes `B.energy_to_ae` for the a.e. limit. -/
theorem thm_energy (D : EnergyAndSurfaceData) (B : PartIIGeometricBridge D) (s : D.MapSeq) :
    (∀ i, (D.params.h ^ 2 / 4) * D.volM ≤ D.energy s i) ∧
    (Tendsto (fun i => D.energy s i) atTop (nhds ((D.params.h ^ 2 / 4) * D.volM)) →
      D.DistConvergesAE s) := by
  refine ⟨fun i => ?_, B.energy_to_ae s⟩
  exact cm_energy_lower_bound D.params (B.betaSq_nonneg s i) (B.extraSq_nonneg s i)
    (B.energy_identity s i).symm

/-- **Theorem 1.5 (`thm:rigid`, TeX L185, Caniato, Li and Song `[CLS]`, short proof in §8):**
Area lower bound `(π / 4) |χ(Σ)|` and boundary-representation rigidity for equivariant
immersions of a closed oriented surface `Σ` of genus `≥ 2` into the sphere of a representation
weakly contained in the regular representation.
Wraps `B.surf_area_lower` and `B.surf_rigidity` (the conformal trace bound, `τ → 0⁺` limit,
and linear isometric span extension are proved unconditionally in `PartICore` and `PartIICore`). -/
theorem thm_rigid (D : EnergyAndSurfaceData) (B : PartIIGeometricBridge D) :
    (∀ f : D.SurfMap, (Real.pi / 4) * (D.absChi : ℝ) ≤ D.surfArea f) ∧
    (∀ f : D.SurfMap, D.isImmersion f →
      D.surfArea f = (Real.pi / 4) * (D.absChi : ℝ) → D.surfRigid f) :=
  ⟨B.surf_area_lower, B.surf_rigidity⟩

/-- **Theorem 1.6 (`thm:limits`, TeX L191):** Both directions of intrinsic flat convergence
for area-minimizing `π₁`-isomorphism maps `f_i : Σ → S^∞ / Γ` to pinched hyperbolic surfaces
`P(S)`.
Retains both forward and converse directions via `B.limits_forward` and `B.limits_converse`
(the Kuratowski isometry and BCG `L²` triangle inequality are proved unconditionally in
`PartIICore`). -/
theorem thm_limits (D : EnergyAndSurfaceData) (B : PartIIGeometricBridge D) :
    (∀ s : D.SurfMapSeq,
      Tendsto (D.surfSeqArea s) atTop (nhds ((Real.pi / 4) * (D.absChi : ℝ))) →
      ∃ S : D.PinchedSurface, D.FlatSubseqLimit s S) ∧
    (∀ S : D.PinchedSurface,
      ∃ s : D.SurfMapSeq,
        Tendsto (D.surfSeqArea s) atTop (nhds ((Real.pi / 4) * (D.absChi : ℝ))) ∧
        D.FlatSubseqLimit s S) :=
  ⟨B.limits_forward, B.limits_converse⟩

/-- **Corollary 7.2 (`cm:dist`, TeX L640):** Uniform convergence of projected distances
`d_{S/Γ}(f̃_i(x), f̃_i(x')) - arccos(φ(d_{M_i}(x, x'))) → 0` on the thick part (`inj ≥ s`).
Proved directly and unconditionally via `PartIICore.cm_dist_arccos_sup_tendsto`. -/
theorem cor_cm_dist {Γ : Type*} [Nonempty Γ]
    {innerSeq phiSeq : ℕ → Γ → ℝ} {δ : ℕ → ℝ}
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ : Tendsto δ atTop (nhds 0))
    (hunif : ∀ i γ, |innerSeq i γ - phiSeq i γ| ≤ δ i)
    (h1 : ∀ i, 0 ≤ (⨆ γ, innerSeq i γ) ∧ (⨆ γ, innerSeq i γ) ≤ 1)
    (h2 : ∀ i, BddAbove (Set.range (phiSeq i)) ∧
      0 ≤ (⨆ γ, phiSeq i γ) ∧ (⨆ γ, phiSeq i γ) ≤ 1) :
    Tendsto (fun i => Real.arccos (⨆ γ, innerSeq i γ) - Real.arccos (⨆ γ, phiSeq i γ))
      atTop (nhds 0) :=
  cm_dist_arccos_sup_tendsto hδ0 hδ hunif h1 h2

/-! ### Part III Main Result (`thm:classification`) -/

/-- **Theorem 1.4 (`thm:classification`, TeX L179):** Classification of all spherical Plateau
solutions for the fundamental class of a closed oriented surface `Σ` of genus `≥ 2` (cycles of
every genus): an integral current space is a spherical Plateau solution if and only if it is
isomorphic to `P(S)` for a hyperbolic surface `S` arising from `Σ` by pinching.
Retains both directions via `B.forward` and `B.converse` (the algebraic closedness of `Θ`,
Fourier comass bound `|Θ| ≤ 8`, `|k| ≥ 2` spectral gap, interval variance lower bound,
Möbius Poisson identity, a.e. calibration, multiplicity-one area count, and orthogonal distance
`π / 2` are proved unconditionally in `SphericalPlateau.Proofs.PartIIICore`). -/
theorem thm_classification (S : SurfacePlateauData) (B : PartIIIGeometricBridge S) :
    (∀ C : S.Solution, S.IsPlateauSolution C →
      ∃ P : S.PinchedSurface, S.IsomorphicToPinched C P) ∧
    (∀ P : S.PinchedSurface,
      ∃ C : S.Solution, S.IsPlateauSolution C ∧ S.IsomorphicToPinched C P) :=
  ⟨B.forward, B.converse⟩

/-! ### Part IV Main Results (`thm:entropy`, `cor:answer`, `thm:below`, `thm:stable`, `thm:bilip`, `thm:every`, `thm:products`, `thm:surfaces`) -/

/-- **Theorem 1.8 (`thm:entropy`, TeX L221):** Volume entropy stability for degree-one maps
`f : M → N` to a closed rank-one locally symmetric manifold `N` of negative curvature and
dimension `n ≥ 3`.
Wraps `B.stability` (the ping-pong words lemma `cj:words`, shortcuts-breed-words gap steps
`cj:gap`, distance descent `cj:descend`, Borel–Cantelli `cj:pairs`, `4τ` conclusion
`cj:conclusion`, and BCG Jacobian stability `cj:jacobian` are proved unconditionally in
`PartIVWords` and `PartIVAnalysis`). -/
theorem thm_entropy (E : EntropyRigidityData) (B : EntropyBridge E) :
    ∀ ε > 0, ∃ δ > 0, ∀ X : E.ManifoldWithMap,
      E.volM X ≤ (1 + δ) * E.volN →
      E.entM X ≤ (1 + δ) * E.hN →
      E.IsEpsClose X ε :=
  B.stability

/-- **Corollary 1.9 (`cor:answer`, TeX L230):** Fixed-volume metrics `g_i` on a closed
negatively curved locally symmetric manifold `(M, g₀)` (`n ≥ 3`) with `h(g_i) → h(g₀)`
converge to `(M, g₀)` in the Gromov–Prokhorov topology.
Directly invokes `thm_entropy` and `B.gp_of_epsClose` (the disjoint-union metric extending
`d_M` and `d_N` with `d(u, F u) = ε` is proved unconditionally in
`PartIVAnalysis.cor_answer_disjoint_union_metric`). -/
theorem cor_answer (E : EntropyRigidityData) (B : EntropyBridge E)
    (s : E.FixedVolMetricSeq)
    (hent : Tendsto (fun i => E.entM (E.seqAsMap s i)) atTop (nhds E.hN)) :
    E.GromovProkhorovConverges s := by
  apply B.gp_of_epsClose s
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := thm_entropy E B ε hε
  have hlt : E.hN < (1 + δ) * E.hN := by nlinarith [E.hhN]
  have hev : ∀ᶠ i in atTop, E.entM (E.seqAsMap s i) ≤ (1 + δ) * E.hN := by
    have := Metric.tendsto_atTop.mp hent (δ * E.hN) (mul_pos hδ E.hhN)
    obtain ⟨N₀, hN₀⟩ := this
    refine eventually_atTop.mpr ⟨N₀, fun i hi => ?_⟩
    have hdist := hN₀ i hi
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, fun i hi => ?_⟩
  apply hstab (E.seqAsMap s i) _ (hN₀ i hi)
  rw [E.seqVolEq s i]
  nlinarith [E.hvolN]

/-- **Theorem 1.10 (`thm:below`, TeX L236):** Uniform convergence `d_{g_i} → d_{g₀}` on
`N × N` (`n ≥ 2`) for dominated metrics `g_i ≤ (1 + δ_i) g₀` (`δ_i → 0`) with
`limsup h(g_i) ≤ h(g₀)`.
Proved directly and unconditionally from dense/a.e. distance convergence (Proposition 16.1,
`cj:descend`) and uniform Lipschitzness via `PartIVWords.thm_below_uniform_of_dense`. -/
theorem thm_below {X : Type*} [MetricSpace X] [CompactSpace X]
    {dSeq : ℕ → X → ℝ} {d₀ : X → ℝ} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ i x y, |dSeq i x - dSeq i y| ≤ L * dist x y)
    (hlip₀ : ∀ x y, |d₀ x - d₀ y| ≤ L * dist x y)
    {D : Set X} (hD : Dense D)
    (hdescend : ∀ x ∈ D, Tendsto (fun i => dSeq i x) atTop (nhds (d₀ x))) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ x : X, |dSeq i x - d₀ x| < ε :=
  thm_below_uniform_of_dense hL hlip hlip₀ hD hdescend

/-- **Theorem 1.11 (`thm:stable`, TeX L247):** Marked-length-spectrum and volume stability
for degree-one maps `f : M → N` to a strictly minimal target `N` (citing 366-BZ v3
Lemmas 4.2, 17.2, 18.4 via `B.cited.goelBZResults`). -/
theorem thm_stable (L : MarkedLengthData) (B : MarkedLengthBridge L)
    (hstrict : L.IsStrictlyMinimal) :
    ∀ ε > 0, ∃ δ > 0, ∀ X : L.ManifoldWithMap,
      L.LengthLower X δ → L.volM X ≤ (1 + δ) * L.volN → L.IsEpsClose X ε :=
  B.stable_of_strict hstrict

/-- **Theorem 1.12 (`thm:bilip`, TeX L255):** Bi-Lipschitz diffeomorphism rigidity for
degree-one homotopy equivalences `f : M → N` with `sec_M ≤ 0` and strictly minimal target `N`
(the CAT(0) angle convergence core is proved unconditionally in
`PartIVAnalysis.cj_angles_of_upper_and_supp`). -/
theorem thm_bilip (L : MarkedLengthData) (B : MarkedLengthBridge L)
    (hstrict : L.IsStrictlyMinimal) :
    ∀ ε > 0, ∃ δ > 0, ∀ X : L.ManifoldWithMap,
      L.HasNonposCurv X → L.IsHomotopyEquiv X →
      L.LengthLower X δ → L.volM X ≤ (1 + δ) * L.volN → L.HasBiLipDiffeo X ε :=
  B.bilip_of_strict hstrict

/-- **Theorem 1.13 (`thm:every`, TeX L264):** Local marked-length-spectrum stability (and
bi-Lipschitz diffeomorphism when `sec_g ≤ 0`) for metrics `g ≤ (1 + ε₀) g₀` on every closed
negatively curved manifold `(N, g₀)` of dimension `n ≥ 2` (citing 366-BZ v3 Theorem 1.14 and
Lemma 16.1(c) via `B.cited.goelBZResults`). -/
theorem thm_every (L : MarkedLengthData) (B : MarkedLengthBridge L) :
    ∃ ε₀ > 0, ∀ ε > 0, ∃ δ > 0, ∀ X : L.ManifoldWithMap,
      L.DominatedBy X ε₀ → L.LengthLower X δ → L.volM X ≤ (1 + δ) * L.volN →
      L.IsEpsClose X ε ∧ (L.HasNonposCurv X → L.HasBiLipDiffeo X ε) :=
  B.every_neg_curv

/-- **Theorem 22.1 (`thm:products`, TeX L1326):** Product counterexample showing failure of
Gromov–Prokhorov convergence despite `g_i ≤ g₀`, `vol(g_i) → vol(g₀)`, `h(g_i) → h(g₀)`, and
(for `n₂ ≥ 3`) Song-type excision sets `Z_i`.
Invokes the unconditional `0 < β < 1` proof (`ProductParams.beta_pos`, `beta_lt_one`) alongside
the Cauchy–Schwarz, ball-crossing, pair-counting, shortcut, and excision cores in
`PartIVAnalysis`. -/
theorem thm_products (P : ProductsAndSurfacesData) (B : ProductsAndSurfacesBridge P) :
    P.ProductCounterexampleHolds :=
  B.product_counterexample ⟨P.prodParams.beta_pos, P.prodParams.beta_lt_one⟩

/-- **Theorem 23.1 (`thm:surfaces`, TeX L1371):** Entropy stability on closed oriented
surfaces of genus `≥ 2` under a positive lower bound `s > 0` on the length of every
noncontractible closed curve.
Wraps `B.surface_stability` (the exact conformal `L²` identity `cj:conf` and the collar-lemma
systole lower bound are proved unconditionally in `PartIVAnalysis`). -/
theorem thm_surfaces (P : ProductsAndSurfacesData) (B : ProductsAndSurfacesBridge P) :
    ∀ ε > 0, ∀ s > 0, ∃ δ > 0, ∀ g : P.SurfMetric,
      P.surfArea g = 2 * Real.pi * (P.absChi : ℝ) →
      P.surfEnt g ≤ 1 + δ →
      s ≤ P.surfSystole g →
      P.surfEpsCloseToHyp g ε :=
  B.surface_stability

end SphericalPlateau.Paper
