-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Core Real-Object Definitions for Paper 366-CJ

Defines the foundational mathematical structures shared across Parts I–IV of
*Song's (2025) Spherical Plateau Rigidity Conjecture Holds*:

1. `RankOneParams`: rank-one symmetric space parameters `(n, d, h = n + d - 2)`,
   scaling factor `h² / (4 n)`, BCG optimal constant `q_n = (√n / h)^n`, and
   Harish-Chandra spherical function `φ` with induced metric `d_P = arccos ∘ φ ∘ d`.
2. `GroupLength`: subadditive length functions `|·|' : Γ → [0, ∞)` and their
   Poincaré-series growth rate `h' = inf {s ≥ 0 | ∑ exp(-s |γ|') < ∞}`.
3. `HyperbolicGroupData`: Gromov products, Busemann functions, shadows `O_r(y)`,
   and Patterson–Sullivan measures for Section 15 (`cj:gap`).
4. `EpsClose`: quantitative `ε`-closeness of metric measure spaces by a map `F`
   (Sections 1.3 and 1.4).
5. `OrientationCocycle`: alternating `Γ`-invariant 2-cocycle `or : Γ³ → ℝ` on a
   surface group (Section 11, `cn:class`).
6. `ProductParams`: parameters `(h₁, h₂, α₁, α₂)` for the product counterexample
   (Section 22, `thm:products`).
-/

namespace SphericalPlateau

/-- Parameters of a rank-one symmetric space of noncompact type (`Y` over `ℝ, ℂ, ℍ, 𝕆`). -/
structure RankOneParams where
  /-- Real dimension `n ≥ 2`. -/
  n : ℕ
  /-- Real dimension `d ∈ {1, 2, 4, 8}` of the underlying division algebra. -/
  d : ℕ
  hn : 2 ≤ n
  hd : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8
  hnd : d ≤ n

namespace RankOneParams

/-- Volume entropy `h = n + d - 2` of the rank-one symmetric space `(Y, g₀)`. -/
def h (P : RankOneParams) : ℝ := (P.n : ℝ) + (P.d : ℝ) - 2

/-- Metric scaling factor `h² / (4 n)` giving `g' = (h² / (4 n)) g₀`. -/
noncomputable def gPrimeScale (P : RankOneParams) : ℝ := P.h ^ 2 / (4 * (P.n : ℝ))

/-- Optimal BCG determinant ratio `q_n = (√n / h)^n`. -/
noncomputable def qOpt (P : RankOneParams) : ℝ := (Real.sqrt (P.n : ℝ) / P.h) ^ P.n

lemma h_pos (P : RankOneParams) : 0 < P.h := by
  unfold h
  have hn : (2 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hn
  have hd : (1 : ℝ) ≤ (P.d : ℝ) := by
    rcases P.hd with h1 | h1 | h1 | h1 <;> simp [h1]
  linarith

lemma n_pos (P : RankOneParams) : (0 : ℝ) < (P.n : ℝ) := by
  have : 0 < P.n := lt_of_lt_of_le (by norm_num) P.hn
  exact_mod_cast this

lemma n_gt_d_sub_two (P : RankOneParams) : (P.d : ℝ) - 2 < (P.n : ℝ) := by
  have hnd : (P.d : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hnd
  linarith

lemma two_n_sub_h_pos (P : RankOneParams) : 0 < 2 * (P.n : ℝ) - P.h := by
  unfold h
  have hnd : (P.d : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hnd
  linarith

lemma gPrimeScale_pos (P : RankOneParams) : 0 < P.gPrimeScale := by
  unfold gPrimeScale
  exact div_pos (sq_pos_of_pos P.h_pos) (mul_pos (by norm_num) P.n_pos)

lemma qOpt_pos (P : RankOneParams) : 0 < P.qOpt := by
  unfold qOpt
  exact pow_pos (div_pos (Real.sqrt_pos.mpr P.n_pos) P.h_pos) P.n

end RankOneParams

/-- Harish-Chandra spherical function `φ : ℝ → ℝ` for the lowest eigenvalue `-h² / 4`. -/
structure SphericalFunction where
  phi : ℝ → ℝ
  phi_zero : phi 0 = 1
  phi_pos : ∀ t ≥ 0, 0 < phi t
  phi_le_one : ∀ t ≥ 0, phi t ≤ 1
  phi_strictAnti : StrictAntiOn phi (Set.Ici 0)
  phi_tendsto_zero : Filter.Tendsto phi Filter.atTop (nhds 0)

/-- The BCG spherical distance `d_P(x, x') = arccos(φ(d(x, x')))`. -/
noncomputable def sphericalDist (Φ : SphericalFunction) (d : ℝ) : ℝ :=
  Real.arccos (Φ.phi d)

/-- Subadditive length function `|·|' : Γ → [0, ∞)` on a group `Γ` (Section 15). -/
structure GroupLength (Γ : Type*) [Group Γ] where
  len : Γ → ℝ
  nonneg : ∀ γ, 0 ≤ len γ
  subadd : ∀ γ₁ γ₂, len (γ₁ * γ₂) ≤ len γ₁ + len γ₂

namespace GroupLength

variable {Γ : Type*} [Group Γ]

/-- Subadditivity on powers: `|γ^k|' ≤ k |γ|'` for `k ≥ 1`. -/
lemma pow_le (L : GroupLength Γ) (γ : Γ) :
    ∀ k : ℕ, 1 ≤ k → L.len (γ ^ k) ≤ (k : ℝ) * L.len γ
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := L.pow_le γ (k + 1) (by omega)
    calc L.len (γ ^ (k + 2))
        = L.len (γ ^ (k + 1) * γ) := by rw [pow_succ]
      _ ≤ L.len (γ ^ (k + 1)) + L.len γ := L.subadd _ _
      _ ≤ ((k + 1 : ℕ) : ℝ) * L.len γ + L.len γ := by linarith
      _ = ((k + 2 : ℕ) : ℝ) * L.len γ := by push_cast; ring

/-- Subadditivity on nonempty lists of group elements. -/
lemma list_prod_le (L : GroupLength Γ) :
    ∀ l : List Γ, l ≠ [] → L.len l.prod ≤ (l.map L.len).sum
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: xs, _ => by
    have ih := L.list_prod_le (y :: xs) (List.cons_ne_nil _ _)
    calc L.len (x :: y :: xs).prod
        = L.len (x * (y :: xs).prod) := by simp
      _ ≤ L.len x + L.len (y :: xs).prod := L.subadd _ _
      _ ≤ L.len x + ((y :: xs).map L.len).sum := by linarith
      _ = ((x :: y :: xs).map L.len).sum := by simp

/-- The set of exponents `s ≥ 0` for which the Poincaré series `∑ exp(-s |γ|')` converges. -/
def convergentExponents (L : GroupLength Γ) : Set ℝ :=
  {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => Real.exp (-s * L.len γ))}

/-- Growth rate `h' ∈ [0, ∞]` of a length function (Section 15), encoded in `ENNReal`. -/
noncomputable def growthRate (L : GroupLength Γ) : ENNReal :=
  sInf {s : ENNReal | ∃ r : ℝ, 0 ≤ r ∧ s = ENNReal.ofReal r ∧
    Summable (fun γ : Γ => Real.exp (-r * L.len γ))}

end GroupLength

/-- Gromov-hyperbolic group action with Gromov products, Busemann functions, and
Patterson–Sullivan measure (Section 15, `cj:gap`). -/
structure HyperbolicGroupData (Γ : Type*) [Group Γ] (Bd : Type*) where
  /-- Left action of `Γ` on the ideal boundary `Bd`. -/
  act : Γ → Bd → Bd
  act_one : ∀ η, act 1 η = η
  act_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η)
  /-- Basepoint displacement `|γ| = d_Y(o, γ o)`. -/
  disp : Γ → ℝ
  disp_nonneg : ∀ γ, 0 ≤ disp γ
  disp_inv : ∀ γ, disp γ⁻¹ = disp γ
  disp_mul_le : ∀ γ₁ γ₂, disp (γ₁ * γ₂) ≤ disp γ₁ + disp γ₂
  /-- Translation length `ℓ(γ) = min_y d_Y(y, γ y)` satisfying `|γ^k| / k → ℓ(γ)`. -/
  transLen : Γ → ℝ
  transLen_nonneg : ∀ γ, 0 ≤ transLen γ
  transLen_tendsto : ∀ γ, Filter.Tendsto (fun k : ℕ => disp (γ ^ k) / (k : ℝ))
    Filter.atTop (nhds (transLen γ))
  /-- Gromov product `(η | γ o)_o` between boundary points and orbit points. -/
  gromovBd : Bd → Γ → ℝ
  gromovBd_nonneg : ∀ η γ, 0 ≤ gromovBd η γ
  /-- Gromov product `(γ₁ o | γ₂ o)_o` between orbit points. -/
  gromovOrb : Γ → Γ → ℝ
  gromovOrb_nonneg : ∀ γ₁ γ₂, 0 ≤ gromovOrb γ₁ γ₂
  gromovOrb_symm : ∀ γ₁ γ₂, gromovOrb γ₁ γ₂ = gromovOrb γ₂ γ₁
  /-- Hyperbolicity constant `ϑ ≥ 0`. -/
  theta : ℝ
  theta_nonneg : 0 ≤ theta
  /-- Gromov hyperbolicity `(x | y)_o ∧ (y | z)_o ≤ (x | z)_o + ϑ` (eq. `cj:hyp`). -/
  hyp_bd_orb_orb : ∀ η γ₁ γ₂,
    min (gromovBd η γ₁) (gromovOrb γ₁ γ₂) ≤ gromovBd η γ₂ + theta
  hyp_bd_orb_bd : ∀ η₁ γ η₂,
    min (gromovBd η₁ γ) (gromovBd η₂ γ) ≤ gromovBd η₁ γ + theta -- symmetric form below
  hyp_orb_bd_orb : ∀ γ₁ η γ₂,
    min (gromovBd η γ₁) (gromovBd η γ₂) ≤ gromovOrb γ₁ γ₂ + theta
  hyp_bd_bd_orb : ∀ η₁ η₂ γ₁ γ₂,
    ∀ r : ℝ, r ≤ gromovBd η₁ γ₁ → r ≤ gromovBd η₂ γ₁ →
      gromovBd η₁ γ₂ - 2 * theta ≤ gromovBd η₂ γ₂ ∨ r - 2 * theta ≤ gromovBd η₂ γ₂
  /-- First identity in eq. `cj:id1`: `(γ η | γ o)_o + (η | γ⁻¹ o)_o = |γ|`. -/
  id1 : ∀ γ η, gromovBd (act γ η) γ + gromovBd η γ⁻¹ = disp γ
  /-- Third identity in eq. `cj:id2` specialized to orbit points `p = a⁻¹ o, q = u o`:
  `(a η | a u o)_o = |a| + (η | u o)_o - (η | a⁻¹ o)_o - (a⁻¹ o | u o)_o`. -/
  id2 : ∀ a u η,
    gromovBd (act a η) (a * u) =
      disp a + gromovBd η u - gromovBd η a⁻¹ - gromovOrb a⁻¹ u

namespace HyperbolicGroupData

variable {Γ : Type*} [Group Γ] {Bd : Type*}

/-- Shadow `O_r(γ o) = {η ∈ ∂ : (η | γ o)_o ≥ |γ| - r}` (Section 15). -/
def shadow (D : HyperbolicGroupData Γ Bd) (r : ℝ) (γ : Γ) : Set Bd :=
  {η : Bd | D.disp γ - r ≤ D.gromovBd η γ}

/-- Busemann function `b_η(γ o, o) = |γ| - 2 (η | γ o)_o` (eq. `cj:id1`). -/
def busemann (D : HyperbolicGroupData Γ Bd) (η : Bd) (γ : Γ) : ℝ :=
  D.disp γ - 2 * D.gromovBd η γ

/-- The set `Q = {η ∈ ∂ : (η | u⁻¹ o)_o ≤ r₀}` in the proof of `cj:gap`(a). -/
def goodTarget (D : HyperbolicGroupData Γ Bd) (r₀ : ℝ) (u : Γ) : Set Bd :=
  {η : Bd | D.gromovBd η u⁻¹ ≤ r₀}

/-- Good elements `a ∈ Γ` in the proof of `cj:gap`(a). -/
def IsGood (D : HyperbolicGroupData Γ Bd) (r₁ : ℝ) (u a : Γ) : Prop :=
  D.gromovOrb a⁻¹ u ≤ r₁ ∧ D.gromovOrb a u⁻¹ ≤ r₁ ∧ 2 * r₁ + 2 * D.theta + 1 ≤ D.disp a

end HyperbolicGroupData

/-- Quantitative `ε`-closeness of `(M, d_M, μ_M)` to `(N, d_N, μ_N)` via a map `F : M → N`
and a large subset `U ⊆ M` (Section 1.3). -/
structure EpsClose {M N : Type*} (dM : M → M → ℝ) (dN : N → N → ℝ)
    (volM : Set M → ℝ) (volN : Set N → ℝ) (tvDiff : Set M → (M → N) → ℝ)
    (F : M → N) (ε : ℝ) : Prop where
  exists_good : ∃ U : Set M,
    Set.InjOn F U ∧
    volM Uᶜ ≤ ε ∧
    volN (F '' U)ᶜ ≤ ε ∧
    tvDiff U F ≤ ε ∧
    ∀ x ∈ U, ∀ x' ∈ U, |dM x x' - dN (F x) (F x')| ≤ ε

/-- Alternating `Γ`-invariant 2-cocycle `or : Γ³ → ℝ` on a surface group (Section 11). -/
structure OrientationCocycle (Γ : Type*) [Group Γ] where
  orc : Γ → Γ → Γ → ℝ
  inv : ∀ γ α₁ α₂ α₃, orc (γ * α₁) (γ * α₂) (γ * α₃) = orc α₁ α₂ α₃
  zero_of_eq₁₂ : ∀ α₁ α₂ α₃, α₁ = α₂ → orc α₁ α₂ α₃ = 0
  zero_of_eq₁₃ : ∀ α₁ α₂ α₃, α₁ = α₃ → orc α₁ α₂ α₃ = 0
  zero_of_eq₂₃ : ∀ α₁ α₂ α₃, α₂ = α₃ → orc α₁ α₂ α₃ = 0
  cocycle : ∀ α₀ α₁ α₂ α₃,
    orc α₁ α₂ α₃ = orc α₀ α₂ α₃ - orc α₀ α₁ α₃ + orc α₀ α₁ α₂
  bound : ∀ α₁ α₂ α₃, |orc α₁ α₂ α₃| ≤ 1

/-- Parameters for the product counterexample in Section 22 (`thm:products`). -/
structure ProductParams where
  n₁ : ℕ
  n₂ : ℕ
  hn₁ : 2 ≤ n₁
  hn₂ : 2 ≤ n₂
  h₁ : ℝ
  h₂ : ℝ
  α₁ : ℝ
  α₂ : ℝ
  hh₁ : 0 < h₁
  hh₂ : 0 < h₂
  hα₁ : 0 < α₁
  hα₂ : 0 < α₂

namespace ProductParams

/-- Volume entropy `h(g₀) = √((h₁ / α₁)² + (h₂ / α₂)²)` of the product metric. -/
noncomputable def hProd (P : ProductParams) : ℝ :=
  Real.sqrt ((P.h₁ / P.α₁) ^ 2 + (P.h₂ / P.α₂) ^ 2)

/-- Contraction ratio `β = h₁ / (α₁ h) ∈ (0, 1)`. -/
noncomputable def beta (P : ProductParams) : ℝ :=
  P.h₁ / (P.α₁ * P.hProd)

lemma hProd_pos (P : ProductParams) : 0 < P.hProd := by
  unfold hProd
  apply Real.sqrt_pos.mpr
  have h1 : 0 < (P.h₁ / P.α₁) ^ 2 := sq_pos_of_pos (div_pos P.hh₁ P.hα₁)
  have h2 : 0 < (P.h₂ / P.α₂) ^ 2 := sq_pos_of_pos (div_pos P.hh₂ P.hα₂)
  linarith

lemma beta_pos (P : ProductParams) : 0 < P.beta :=
  div_pos P.hh₁ (mul_pos P.hα₁ P.hProd_pos)

lemma beta_lt_one (P : ProductParams) : P.beta < 1 := by
  unfold beta
  rw [div_lt_one (mul_pos P.hα₁ P.hProd_pos)]
  have h1 : 0 < P.h₁ / P.α₁ := div_pos P.hh₁ P.hα₁
  have h2 : 0 < (P.h₂ / P.α₂) ^ 2 := sq_pos_of_pos (div_pos P.hh₂ P.hα₂)
  have hsq : P.h₁ / P.α₁ < P.hProd := by
    unfold hProd
    calc P.h₁ / P.α₁ = Real.sqrt ((P.h₁ / P.α₁) ^ 2) := (Real.sqrt_sq h1.le).symm
      _ < Real.sqrt ((P.h₁ / P.α₁) ^ 2 + (P.h₂ / P.α₂) ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ h2)
  have := (div_lt_iff₀ P.hα₁).mp hsq
  linarith

end ProductParams

end SphericalPlateau
