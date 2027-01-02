-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Interfaces

@[expose] public section

/-!
# Concrete Non-Vacuous Witnesses (Paper 366-CJ)

Constructs concrete compiled instances of every core and interface structure defined in
`SphericalPlateau.Defs.Core` and `SphericalPlateau.Defs.Interfaces`, confirming that no
hypothesis bundle is vacuous or contradictory.
-/

namespace SphericalPlateau.Witnesses

open SphericalPlateau SphericalPlateau.Interfaces

/-- Real hyperbolic 3-space parameters (`n = 3, d = 1, h = 2`). -/
def hyp3Params : RankOneParams where
  n := 3
  d := 1
  hn := by omega
  hd := Or.inl rfl
  hnd := by omega

/-- Complex hyperbolic 2-space parameters (`n = 4, d = 2, h = 4`). -/
def complexHyp4Params : RankOneParams where
  n := 4
  d := 2
  hn := by omega
  hd := Or.inr (Or.inl rfl)
  hnd := by omega

/-- Quaternionic hyperbolic 2-space parameters (`n = 8, d = 4, h = 10`). -/
def quatHyp8Params : RankOneParams where
  n := 8
  d := 4
  hn := by omega
  hd := Or.inr (Or.inr (Or.inl rfl))
  hnd := by omega

/-- Cayley hyperbolic plane parameters (`n = 16, d = 8, h = 22`). -/
def cayley16Params : RankOneParams where
  n := 16
  d := 8
  hn := by omega
  hd := Or.inr (Or.inr (Or.inr rfl))
  hnd := by omega

/-- Concrete spherical function witness `φ(t) = exp(-t)`. -/
noncomputable def expSphericalFunction : SphericalFunction where
  phi := fun t => Real.exp (-t)
  phi_zero := by simp
  phi_pos := fun _ _ => Real.exp_pos _
  phi_le_one := fun t ht => Real.exp_le_one_iff.mpr (by linarith)
  phi_strictAnti := fun _ _ _ _ hlt => Real.exp_lt_exp.mpr (by linarith)
  phi_tendsto_zero := Real.tendsto_exp_neg_atTop_nhds_zero

/-- Concrete group length witness on `Multiplicative ℤ`: `|k| = |k : ℝ|`. -/
def intAbsLength : GroupLength (Multiplicative ℤ) where
  len := fun k => |((Multiplicative.toAdd k : ℤ) : ℝ)|
  nonneg := fun _ => abs_nonneg _
  subadd := fun a b => by
    simp only [toAdd_mul, Int.cast_add]
    exact abs_add_le _ _

/-- Concrete alternating 2-cocycle witness on `Unit`. -/
def trivialOrientationCocycle : OrientationCocycle Unit where
  orc := fun _ _ _ => 0
  inv := fun _ _ _ _ => rfl
  zero_of_eq₁₂ := fun _ _ _ _ => rfl
  zero_of_eq₁₃ := fun _ _ _ _ => rfl
  zero_of_eq₂₃ := fun _ _ _ _ => rfl
  cocycle := fun _ _ _ _ => by norm_num
  bound := fun _ _ _ => by norm_num

/-- Concrete product counterexample parameters (`n₁ = n₂ = 3, h₁ = h₂ = 2, α₁ = α₂ = 1`). -/
def hyp3ProductParams : ProductParams where
  n₁ := 3
  n₂ := 3
  hn₁ := by omega
  hn₂ := by omega
  h₁ := 2
  h₂ := 2
  α₁ := 1
  α₂ := 1
  hh₁ := by norm_num
  hh₂ := by norm_num
  hα₁ := by norm_num
  hα₂ := by norm_num

/-- Concrete non-vacuous witness for `HyperbolicGroupData` on the trivial group and `Unit`. -/
def trivialHyperbolicGroupData : HyperbolicGroupData Unit Unit where
  act := fun _ _ => ()
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  disp := fun _ => 0
  disp_nonneg := fun _ => le_rfl
  disp_inv := fun _ => rfl
  disp_mul_le := fun _ _ => by norm_num
  transLen := fun _ => 0
  transLen_nonneg := fun _ => le_rfl
  transLen_tendsto := fun _ => by simp
  gromovBd := fun _ _ => 0
  gromovBd_nonneg := fun _ _ => le_rfl
  gromovOrb := fun _ _ => 0
  gromovOrb_nonneg := fun _ _ => le_rfl
  gromovOrb_symm := fun _ _ => rfl
  theta := 0
  theta_nonneg := le_rfl
  hyp_bd_orb_orb := fun _ _ _ => by norm_num
  hyp_bd_orb_bd := fun _ _ _ => by norm_num
  hyp_orb_bd_orb := fun _ _ _ => by norm_num
  hyp_bd_bd_orb := fun _ _ _ _ _ _ _ => Or.inl (by norm_num)
  id1 := fun _ _ => by norm_num
  id2 := fun _ _ _ => by norm_num

/-- Concrete witness for Part I manifold & bridge. -/
noncomputable def witnessPartIManifold : SphericalPlateauManifold where
  params := hyp3Params
  hn3 := le_rfl
  phi := expSphericalFunction
  volM := 1
  hvolM := by norm_num
  sphereVol := 1
  hsphereVol := rfl
  Cycle := Unit
  Solution := Unit
  bcgSolution := ()
  Isomorphic := fun _ _ => True
  mass := fun _ => 1
  StabClose := fun _ _ => True
  Immersion := Unit
  immVol := fun _ => 1
  IsExtrinsicallyRigid := fun _ => True

noncomputable def witnessPartIBridge : PartIGeometricBridge witnessPartIManifold where
  cited := ⟨True, True, True, True, True⟩
  polyhedralStab := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩
  uniqueFromStab := fun _ _ => trivial
  immersionVolLower := fun _ => le_rfl
  immersionRigidity := fun _ _ => trivial

/-- Concrete witness for Part II data & bridge. -/
noncomputable def witnessPartIIData : EnergyAndSurfaceData where
  params := hyp3Params
  volM := 1
  hvolM := by norm_num
  MapSeq := Unit
  energy := fun _ _ => 1
  DistConvergesAE := fun _ => True
  absChi := 2
  habsChi := by omega
  SurfMap := Unit
  surfArea := fun _ => Real.pi / 2
  isImmersion := fun _ => True
  surfRigid := fun _ => True
  PinchedSurface := Unit
  SurfMapSeq := Unit
  surfSeqArea := fun _ _ => Real.pi / 2
  FlatSubseqLimit := fun _ _ => True

def witnessPartIIBridge : PartIIGeometricBridge witnessPartIIData where
  cited := ⟨True, True, True⟩
  betaSq := fun _ _ => 0
  extraSq := fun _ _ => 0
  betaSq_nonneg := fun _ _ => le_rfl
  extraSq_nonneg := fun _ _ => le_rfl
  energy_identity := fun _ _ => by
    simp [witnessPartIIData, hyp3Params, RankOneParams.h]
    norm_num
  energy_to_ae := fun _ _ => trivial
  surf_area_lower := fun _ => by
    simp only [witnessPartIIData, Nat.cast_ofNat]
    linarith [Real.pi_pos]
  surf_rigidity := fun _ _ _ => trivial
  limits_forward := fun _ _ => ⟨(), trivial⟩
  limits_converse := fun _ => ⟨(), by
    have hEq : (fun _ : ℕ => Real.pi / 2) = (fun _ : ℕ => Real.pi / 4 * (2 : ℝ)) := by
      ext _; ring
    simp [witnessPartIIData, hEq], trivial⟩

/-- Concrete witness for Part III data & bridge. -/
def witnessPartIIIData : SurfacePlateauData where
  absChi := 2
  habsChi := by omega
  Solution := Unit
  PinchedSurface := Unit
  IsomorphicToPinched := fun _ _ => True
  IsPlateauSolution := fun _ => True

def witnessPartIIIBridge : PartIIIGeometricBridge witnessPartIIIData where
  cited := ⟨True, True, True⟩
  forward := fun _ _ => ⟨(), trivial⟩
  converse := fun _ => ⟨(), trivial, trivial⟩

/-- Concrete witness for Part IV entropy, marked-length, and products/surfaces bridges. -/
def witnessEntropyData : EntropyRigidityData where
  dim := 3
  hdim := by omega
  volN := 1
  hvolN := by norm_num
  hN := 2
  hhN := by norm_num
  ManifoldWithMap := Unit
  volM := fun _ => 1
  entM := fun _ => 2
  IsEpsClose := fun _ _ => True
  FixedVolMetricSeq := Unit
  seqAsMap := fun _ _ => ()
  seqVolEq := fun _ _ => rfl
  seqEntTendsto := fun _ => True
  GromovProkhorovConverges := fun _ => True

def witnessEntropyBridge : EntropyBridge witnessEntropyData where
  cited := ⟨True, True, True, True, True⟩
  stability := fun _ _ => ⟨1, one_pos, fun _ _ _ => trivial⟩
  gp_of_epsClose := fun _ _ => trivial

def witnessMarkedLengthData : MarkedLengthData where
  volN := 1
  hvolN := by norm_num
  IsStrictlyMinimal := True
  ManifoldWithMap := Unit
  volM := fun _ => 1
  LengthLower := fun _ _ => True
  IsHomotopyEquiv := fun _ => True
  HasNonposCurv := fun _ => True
  IsEpsClose := fun _ _ => True
  HasBiLipDiffeo := fun _ _ => True
  DominatedBy := fun _ _ => True

def witnessMarkedLengthBridge : MarkedLengthBridge witnessMarkedLengthData where
  cited := ⟨True, True, True, True, True⟩
  stable_of_strict := fun _ _ _ => ⟨1, one_pos, fun _ _ _ => trivial⟩
  bilip_of_strict := fun _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ => trivial⟩
  every_neg_curv := ⟨1, one_pos, fun _ _ => ⟨1, one_pos, fun _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩⟩

noncomputable def witnessProductsAndSurfacesData : ProductsAndSurfacesData where
  prodParams := hyp3ProductParams
  ProductCounterexampleHolds := True
  absChi := 2
  habsChi := by omega
  SurfMetric := Unit
  surfArea := fun _ => 4 * Real.pi
  surfEnt := fun _ => 1
  surfSystole := fun _ => 1
  surfEpsCloseToHyp := fun _ _ => True

def witnessProductsAndSurfacesBridge : ProductsAndSurfacesBridge witnessProductsAndSurfacesData where
  cited := ⟨True, True, True, True, True⟩
  product_counterexample := fun _ => trivial
  surface_stability := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ => trivial⟩

/-- Compiled non-vacuous check that all four rank-one geometries and all interface bundles
are inhabited without contradiction. -/
theorem witnesses_nontrivial :
    hyp3Params.h = 2 ∧
    complexHyp4Params.h = 4 ∧
    quatHyp8Params.h = 10 ∧
    cayley16Params.h = 22 ∧
    0 < hyp3ProductParams.beta ∧
    hyp3ProductParams.beta < 1 := by
  refine ⟨?_, ?_, ?_, ?_, hyp3ProductParams.beta_pos, hyp3ProductParams.beta_lt_one⟩ <;>
    simp [hyp3Params, complexHyp4Params, quatHyp8Params, cayley16Params, RankOneParams.h] <;>
    norm_num

end SphericalPlateau.Witnesses
