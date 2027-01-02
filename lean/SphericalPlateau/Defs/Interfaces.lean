-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Core

@[expose] public section

/-!
# Typed Geometric-Analysis, GMT, and Cited-Theorem Interfaces (Paper 366-CJ)

Encapsulates the differential-geometric, geometric-measure-theory, and cited-literature
objects that are not yet in Mathlib 4.37.1, keeping every cited external theorem and
every paper-internal geometric-analysis / GMT bridge step explicitly typed and separated.
-/

namespace SphericalPlateau.Interfaces

/-! ### Part I: Spherical Plateau Problem in Dimension `n ≥ 3` -/

/-- Cited external results from the literature used in Part I. -/
structure PartICitedResults where
  /-- Besson–Courtois–Gallot (1995, 1996) and Ruan (2024): unit-trace determinant inequality
  `q(H₁) ≤ q_n` with unique equality at `H₁ = (1/n) I`. -/
  bcgRuanUnitTrace : Prop
  /-- Furstenberg (1963) / Helgason (1984): uniqueness of the Poisson boundary representation
  of the constant function `1` on `Y`. -/
  poissonUniqueness : Prop
  /-- Song (2025, Lemma 1.6, Thm 4.1) & Wenger (2005) & Sormani–Wenger (2011) &
  Ambrosio–Kirchheim (2000): polyhedral approximation of cycles, `SphereVol(M) = vol(M, g')`,
  and intrinsic flat compactness/continuity. -/
  songPolyhedralAndFlat : Prop
  /-- Bekka–de la Harpe–Valette (2008, Thm F.4.4) & Dixmier (1977, §3.4): Fell approximation
  of representations weakly contained in the regular representation. -/
  fellWeakContainment : Prop
  /-- Myers–Steenrod theorem & invariance of domain for local Riemannian isometries. -/
  myersSteenrod : Prop

/-- Data of a closed oriented rank-one locally symmetric manifold `M = Y / Γ` (`n ≥ 3`)
for Part I (`thm:unique`, `thm:extrinsic`, `thm:stab`). -/
structure SphericalPlateauManifold where
  params : RankOneParams
  hn3 : 3 ≤ params.n
  phi : SphericalFunction
  volM : ℝ
  hvolM : 0 < volM
  /-- Spherical volume `SphereVol(M) = vol(M, g')`. -/
  sphereVol : ℝ
  hsphereVol : sphereVol = volM
  /-- Abstract types of polyhedral cycles and spherical Plateau solutions. -/
  Cycle : Type
  Solution : Type
  /-- The canonical BCG solution `P(M) = (M, d_P, [M])`. -/
  bcgSolution : Solution
  /-- Isomorphism of integral current spaces. -/
  Isomorphic : Solution → Solution → Prop
  /-- Mass of a cycle. -/
  mass : Cycle → ℝ
  /-- `ε`-stability conclusion of Theorem 1.3 (`thm:stab`) for a cycle `C`. -/
  StabClose : Cycle → ℝ → Prop
  /-- Abstract type of weakly contained equivariant immersions `f : Y → S(H)`. -/
  Immersion : Type
  /-- Induced volume of `M` for an immersion `f`. -/
  immVol : Immersion → ℝ
  /-- Extrinsic rigidity conclusion `f = V ∘ P ∘ G` of Theorem 1.2 (`thm:extrinsic`). -/
  IsExtrinsicallyRigid : Immersion → Prop

/-- Explicit paper-internal differential-geometric / GMT bridge hypotheses for Part I
(the algebraic, measure-vanishing, almost-ODE, Cauchy–Schwarz, and `4τ` good-set cores are
proved unconditionally in `SphericalPlateau.Proofs.PartICore`). -/
structure PartIGeometricBridge (M : SphericalPlateauManifold) where
  cited : PartICitedResults
  /-- Proposition 4.1 (`ck:inner`) & Corollary 5.1 (`ck:dist`) BV push-forward + Poincaré
  step yielding `ε`-stability for polyhedral cycles of almost minimal mass. -/
  polyhedralStab : ∀ ε > 0, ∃ δ > 0, ∀ C : M.Cycle,
    M.mass C ≤ M.sphereVol + δ → M.StabClose C ε
  /-- Theorem 1.1 (`thm:unique`) Steps 1–3: intrinsic flat limit + Lipschitz extension +
  isometry onto `P(M)` from stability on polyhedral cycles. -/
  uniqueFromStab :
    (∀ ε > 0, ∃ δ > 0, ∀ C : M.Cycle, M.mass C ≤ M.sphereVol + δ → M.StabClose C ε) →
    ∀ S : M.Solution, M.Isomorphic S M.bcgSolution
  /-- Lemma 5.2 (`ck:fell`) + Theorem 1.2 (`thm:extrinsic`) Steps 1–4: volume lower bound
  and extrinsic rigidity `f = V ∘ P ∘ G` from Proposition 4.1 (`ck:inner`). -/
  immersionVolLower : ∀ f : M.Immersion, M.volM ≤ M.immVol f
  immersionRigidity : ∀ f : M.Immersion, M.immVol f = M.volM → M.IsExtrinsicallyRigid f

/-! ### Part II: Maps of Almost Least Energy and Limits of Maps of Surfaces -/

/-- Cited external results used in Part II. -/
structure PartIICitedResults where
  /-- Hummel (1997, Ch. IV) Deligne–Mumford / hyperbolic surface compactness with thick-thin
  decomposition. -/
  hummelCompactness : Prop
  /-- Sormani–Wenger (2011) & Wenger (2011) intrinsic flat distance triangle inequality and
  uniqueness of limits. -/
  sormaniWengerFlat : Prop
  /-- Uniformization theorem on closed oriented surfaces of genus `≥ 2`. -/
  uniformization : Prop

/-- Data for Part II (`thm:energy`, `thm:rigid`, `thm:limits`). -/
structure EnergyAndSurfaceData where
  params : RankOneParams
  volM : ℝ
  hvolM : 0 < volM
  /-- Sequence of smooth equivariant maps `f_i : M → S^∞ / Γ`. -/
  MapSeq : Type
  energy : MapSeq → ℕ → ℝ
  /-- Almost-everywhere distance convergence conclusion of Theorem 1.7 (`thm:energy`). -/
  DistConvergesAE : MapSeq → Prop
  /-- Closed surface data (`χ(Σ) < 0`, `|χ(Σ)| = absChi`). -/
  absChi : ℕ
  habsChi : 2 ≤ absChi
  /-- Equivariant maps `f : Y → S(H)` for a surface group (Theorem 1.5, `thm:rigid`). -/
  SurfMap : Type
  surfArea : SurfMap → ℝ
  isImmersion : SurfMap → Prop
  surfRigid : SurfMap → Prop
  /-- Hyperbolic surfaces arising from `Σ` by pinching (Theorem 1.6, `thm:limits`). -/
  PinchedSurface : Type
  /-- Sequence of `π₁`-isomorphism maps `f_i : Σ → S^∞ / Γ`. -/
  SurfMapSeq : Type
  surfSeqArea : SurfMapSeq → ℕ → ℝ
  /-- Intrinsic flat subsequential convergence `(f_i)_#[Σ] → P(S)`. -/
  FlatSubseqLimit : SurfMapSeq → PinchedSurface → Prop

/-- Explicit paper-internal geometric-analysis bridge for Part II (the exact energy square
identity `cm:square`, far-point Cauchy–Schwarz decay `cm:thick`, uniform `sup_γ` step
`cm:dist`, conformal area bound, and Kuratowski isometry are proved unconditionally in
`SphericalPlateau.Proofs.PartIICore`). -/
structure PartIIGeometricBridge (D : EnergyAndSurfaceData) where
  cited : PartIICitedResults
  /-- Exact energy identity `cm:square` applied to `f_i`:
  `∫ |d f_i|² - (h² / 4) vol(M) = ∫ |β_i|² + (h / 4)(n - d + 2) ∫ (1 - |∇ b_γ|²) |f_i|²`. -/
  betaSq : D.MapSeq → ℕ → ℝ
  extraSq : D.MapSeq → ℕ → ℝ
  betaSq_nonneg : ∀ s i, 0 ≤ betaSq s i
  extraSq_nonneg : ∀ s i, 0 ≤ extraSq s i
  energy_identity : ∀ s i,
    D.energy s i - D.params.h ^ 2 / 4 * D.volM =
      betaSq s i + D.params.h / 4 * (2 * (D.params.n : ℝ) - D.params.h) * extraSq s i
  /-- From `∫ |β_i|² → 0`, Proposition 7.1 + Corollary 7.2 give a.e. distance convergence. -/
  energy_to_ae : ∀ s,
    Filter.Tendsto (fun i => D.energy s i) Filter.atTop
      (nhds (D.params.h ^ 2 / 4 * D.volM)) → D.DistConvergesAE s
  /-- Theorem 1.5 (`thm:rigid`, Caniato–Li–Song): area lower bound and rigidity via
  `cm:square` + `cm:thick` + `ck:fell`. -/
  surf_area_lower : ∀ f : D.SurfMap, (Real.pi / 4) * (D.absChi : ℝ) ≤ D.surfArea f
  surf_rigidity : ∀ f : D.SurfMap, D.isImmersion f →
    D.surfArea f = (Real.pi / 4) * (D.absChi : ℝ) → D.surfRigid f
  /-- Theorem 1.6 (`thm:limits`) forward direction (subsequential convergence to `P(S)`). -/
  limits_forward : ∀ s : D.SurfMapSeq,
    Filter.Tendsto (D.surfSeqArea s) Filter.atTop (nhds ((Real.pi / 4) * (D.absChi : ℝ))) →
    ∃ S : D.PinchedSurface, D.FlatSubseqLimit s S
  /-- Theorem 1.6 (`thm:limits`) converse direction (every pinched `P(S)` is a limit). -/
  limits_converse : ∀ S : D.PinchedSurface,
    ∃ s : D.SurfMapSeq,
      Filter.Tendsto (D.surfSeqArea s) Filter.atTop (nhds ((Real.pi / 4) * (D.absChi : ℝ))) ∧
      D.FlatSubseqLimit s S

/-! ### Part III: Cycles of Every Genus — Classification for Surfaces -/

/-- Cited external results used in Part III. -/
structure PartIIICitedResults where
  /-- Song (2024, `So3`): (S1) ultraproduct embedding & `‖S_∞‖(Sing) = 0`,
  (S2) polyhedral lift `D_i ∈ C`, (S3) cyclic `π₁` of thin components. -/
  songStructureS1S2S3 : Prop
  /-- Thurston (1997, §3.4): completion of ideal-triangulated hyperbolic surfaces with
  hyperbolic holonomy has geodesic boundary. -/
  thurstonIdealCompletion : Prop
  /-- Bonicatto–Del Nin–Pasqualetto (2022): decomposition of 1-dimensional integral
  currents without boundary into closed curves. -/
  bdpDecomposition : Prop

/-- Data for Part III (`thm:classification`, `cn:*`). -/
structure SurfacePlateauData where
  absChi : ℕ
  habsChi : 2 ≤ absChi
  Solution : Type
  PinchedSurface : Type
  IsomorphicToPinched : Solution → PinchedSurface → Prop
  IsPlateauSolution : Solution → Prop

/-- Explicit paper-internal geometric/topological bridge for Part III (the algebraic closedness
of `Θ`, the Fourier comass bound `|Θ| ≤ 8`, the `|k| ≥ 2` spectral gap, the interval variance
lower bound, the Möbius Poisson-kernel identity, a.e. calibration, multiplicity-1 area count,
and orthogonal component distances are proved unconditionally in `SphericalPlateau.Proofs.PartIIICore`). -/
structure PartIIIGeometricBridge (S : SurfacePlateauData) where
  cited : PartIIICitedResults
  /-- Forward direction of Theorem 1.4 (`thm:classification`): calibrated ultralimit
  structure (`cn:structure`) + ideal triangulation (`cn:develop`, `cn:winding`, `cn:topology`)
  + orthogonality (`cn:measures`, `cn:orthogonal`). -/
  forward : ∀ C : S.Solution, S.IsPlateauSolution C →
    ∃ P : S.PinchedSurface, S.IsomorphicToPinched C P
  /-- Converse direction of Theorem 1.4 (`thm:classification`) from Theorem 1.6 (`thm:limits`). -/
  converse : ∀ P : S.PinchedSurface,
    ∃ C : S.Solution, S.IsPlateauSolution C ∧ S.IsomorphicToPinched C P

/-! ### Part IV: Entropy, Lengths of Closed Curves, and Distances -/

/-- Cited external results used in Part IV. -/
structure PartIVCitedResults where
  /-- Patterson–Sullivan (1979), Coornaert (1993), Roblin (2003): Patterson–Sullivan measure,
  shadow lemma, and ergodicity of geodesic flow for maximal entropy measure. -/
  pattersonSullivanRoblin : Prop
  /-- Besson–Courtois–Gallot (1995, 1996) & Ruan (2024): natural map and entropy inequality
  `h(M, f)^n vol(M) ≥ h(N)^n vol(N)`. -/
  bcgNaturalMap : Prop
  /-- Goel (366-BZ v3, Lemmas 4.2, 16.1(c), 17.2, 18.4, Thm 1.14): maps to the injective hull
  `Z`, lower semicontinuity of inscribed volume `V`, local retractions `R_β`, and local strict
  minimality of every negatively curved manifold. -/
  goelBZResults : Prop
  /-- Margulis (1969): asymptotic counting of orbit points `# {γ : k ≤ |γ| ≤ k+1} ≤ C e^{h k}`. -/
  margulisCounting : Prop
  /-- Katok (1982) & Mumford (1971) & collar lemma & uniformization: surface entropy-area
  inequality and compactness of hyperbolic surfaces with systole lower bound. -/
  katokMumfordCollar : Prop

/-- Data for entropy stability (`thm:entropy`, `cor:answer`, `thm:below`). -/
structure EntropyRigidityData where
  dim : ℕ
  hdim : 3 ≤ dim
  volN : ℝ
  hvolN : 0 < volN
  hN : ℝ
  hhN : 0 < hN
  ManifoldWithMap : Type
  volM : ManifoldWithMap → ℝ
  entM : ManifoldWithMap → ℝ
  IsEpsClose : ManifoldWithMap → ℝ → Prop
  /-- Metric-sequence type on fixed `M` for Corollary 1.9 (`cor:answer`). -/
  FixedVolMetricSeq : Type
  seqAsMap : FixedVolMetricSeq → ℕ → ManifoldWithMap
  seqVolEq : ∀ s i, volM (seqAsMap s i) = volN
  seqEntTendsto : FixedVolMetricSeq → Prop
  GromovProkhorovConverges : FixedVolMetricSeq → Prop

/-- Explicit paper-internal bridge for Theorem 1.8 (`thm:entropy`) and Corollary 1.9 (`cor:answer`).
The words lemma `cj:words`, shortcuts-breed-words gap `cj:gap`, descent `cj:descend`,
uniform convergence `thm:below`, Borel–Cantelli `cj:pairs`, `4τ` conclusion `cj:conclusion`,
BCG Jacobian stability `cj:jacobian`, and disjoint-union Gromov–Prokhorov metric are proved
unconditionally in `SphericalPlateau.Proofs.PartIVWords` and `PartIVAnalysis`. -/
structure EntropyBridge (E : EntropyRigidityData) where
  cited : PartIVCitedResults
  /-- Setting (S) + `cj:good` + `cj:geodesics` + `cj:pairs` + `cj:descend` + `cj:conclusion`
  contradiction assembly for Theorem 1.8 (`thm:entropy`). -/
  stability : ∀ ε > 0, ∃ δ > 0, ∀ X : E.ManifoldWithMap,
    E.volM X ≤ (1 + δ) * E.volN →
    E.entM X ≤ (1 + δ) * E.hN →
    E.IsEpsClose X ε
  /-- Gromov–Prokhorov convergence from `ε`-closeness (via the disjoint-union metric proved
  unconditionally in `cor_answer_disjoint_union_metric`). -/
  gp_of_epsClose : ∀ s : E.FixedVolMetricSeq,
    (∀ ε > 0, ∃ N₀, ∀ i ≥ N₀, E.IsEpsClose (E.seqAsMap s i) ε) →
    E.GromovProkhorovConverges s

/-- Data for marked-length stability (`thm:stable`, `thm:bilip`, `thm:every`). -/
structure MarkedLengthData where
  volN : ℝ
  hvolN : 0 < volN
  IsStrictlyMinimal : Prop
  ManifoldWithMap : Type
  volM : ManifoldWithMap → ℝ
  /-- Condition (1): every closed curve `c` has length `≥ (1 - δ) ℓ_N(f ∘ c)`. -/
  LengthLower : ManifoldWithMap → ℝ → Prop
  IsHomotopyEquiv : ManifoldWithMap → Prop
  HasNonposCurv : ManifoldWithMap → Prop
  IsEpsClose : ManifoldWithMap → ℝ → Prop
  /-- Conclusion of Theorem 1.12 (`thm:bilip`): `(1 + ε)`-bi-Lipschitz diffeomorphism
  homotopic to `f`. -/
  HasBiLipDiffeo : ManifoldWithMap → ℝ → Prop
  /-- Metric `g ≤ (1 + ε₀) g₀` on fixed `N` for Theorem 1.13 (`thm:every`). -/
  DominatedBy : ManifoldWithMap → ℝ → Prop

/-- Explicit paper-internal bridge for Theorems 1.11, 1.12, and 1.13 (`thm:stable`, `thm:bilip`,
`thm:every`), explicitly citing 366-BZ v3 (`GoelBZ`). The CAT(0) angle convergence core
`cj:angles` and `cj:pairs`/`cj:conclusion` are proved unconditionally in `PartIVAnalysis`. -/
structure MarkedLengthBridge (L : MarkedLengthData) where
  cited : PartIVCitedResults
  /-- Lemma 19.1 (`cj:maps`) + `cj:pairs` + `cj:conclusion` giving Theorem 1.11 (`thm:stable`). -/
  stable_of_strict : L.IsStrictlyMinimal →
    ∀ ε > 0, ∃ δ > 0, ∀ X : L.ManifoldWithMap,
      L.LengthLower X δ → L.volM X ≤ (1 + δ) * L.volN → L.IsEpsClose X ε
  /-- Lemma 20.1 (`cj:angles`) + local distance charts + center-of-mass gluing giving
  Theorem 1.12 (`thm:bilip`). -/
  bilip_of_strict : L.IsStrictlyMinimal →
    ∀ ε > 0, ∃ δ > 0, ∀ X : L.ManifoldWithMap,
      L.HasNonposCurv X → L.IsHomotopyEquiv X →
      L.LengthLower X δ → L.volM X ≤ (1 + δ) * L.volN → L.HasBiLipDiffeo X ε
  /-- Section 21 local strict minimality via `[GoelBZ, Thm 1.14 & Lem 16.1(c)]` giving
  Theorem 1.13 (`thm:every`). -/
  every_neg_curv : ∃ ε₀ > 0, ∀ ε > 0, ∃ δ > 0, ∀ X : L.ManifoldWithMap,
    L.DominatedBy X ε₀ → L.LengthLower X δ → L.volM X ≤ (1 + δ) * L.volN →
    L.IsEpsClose X ε ∧ (L.HasNonposCurv X → L.HasBiLipDiffeo X ε)

/-- Data and bridge for Theorem 22.1 (`thm:products`) and Theorem 23.1 (`thm:surfaces`). -/
structure ProductsAndSurfacesData where
  prodParams : ProductParams
  /-- Existence of smooth metrics `g_i ≤ g₀` on `N₁ × N₂` with `vol(g_i) → vol(g₀)`,
  `h(g_i) → h(g₀)`, no GP-convergent subsequence, and excision sets `Z_i` when `n₂ ≥ 3`. -/
  ProductCounterexampleHolds : Prop
  /-- Surface stability data for Theorem 23.1 (`thm:surfaces`). -/
  absChi : ℕ
  habsChi : 2 ≤ absChi
  SurfMetric : Type
  surfArea : SurfMetric → ℝ
  surfEnt : SurfMetric → ℝ
  surfSystole : SurfMetric → ℝ
  surfEpsCloseToHyp : SurfMetric → ℝ → Prop

structure ProductsAndSurfacesBridge (P : ProductsAndSurfacesData) where
  cited : PartIVCitedResults
  /-- Assembly of Theorem 22.1 (`thm:products`) from the analytic, counting, shortcut, and
  excision cores proved unconditionally in `PartIVAnalysis`. -/
  product_counterexample :
    0 < P.prodParams.beta ∧ P.prodParams.beta < 1 → P.ProductCounterexampleHolds
  /-- Assembly of Theorem 23.1 (`thm:surfaces`) from Katok's conformal `L²` bound, the
  collar-lemma systole bound (both proved unconditionally in `PartIVAnalysis`), Mumford
  compactness, and `cj:descend`. -/
  surface_stability : ∀ ε > 0, ∀ s > 0, ∃ δ > 0, ∀ g : P.SurfMetric,
    P.surfArea g = 2 * Real.pi * (P.absChi : ℝ) →
    P.surfEnt g ≤ 1 + δ →
    s ≤ P.surfSystole g →
    P.surfEpsCloseToHyp g ε

end SphericalPlateau.Interfaces
