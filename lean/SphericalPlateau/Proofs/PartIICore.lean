-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Part II Unconditional Cores (`cm:square`, `cm:thick`, `cm:dist`, `thm:energy`, `thm:rigid`, `thm:limits`)

Proves the exact energy identity with the extra square (Proposition 6.1), uniform `sup_γ`
distance convergence (Corollary 7.2), conformal trace-area inequality (Theorem 1.5),
Kuratowski isometric embedding (Theorem 1.6 Step 4), and `L²` triangle inequality for the
BCG approximating maps (Theorem 1.6 Step 5), all unconditionally from Lean's three axioms.
-/

namespace SphericalPlateau.PartIICore

open scoped BigOperators
open Filter

/-! ### Proposition 6.1 (`cm:square`): Exact Energy Formula with Extra Square -/

/-- Pointwise algebraic identity in Proposition 6.1 (`cm:square`):
with `h = n + d - 2` and `Δb = n + (d - 2) τ`,
`(h / 2) Δb - (h² / 4) τ = h² / 4 + (h / 4) (n - d + 2) (1 - τ)`. -/
theorem cm_square_pointwise_identity (P : RankOneParams) (τ : ℝ) :
    (P.h / 2) * ((P.n : ℝ) + ((P.d : ℝ) - 2) * τ) - (P.h ^ 2 / 4) * τ =
      P.h ^ 2 / 4 + (P.h / 4) * ((P.n : ℝ) - (P.d : ℝ) + 2) * (1 - τ) := by
  unfold RankOneParams.h
  ring

/-- Integral assembly of Proposition 6.1 (`cm:square`):
given `∫ |β|² = ∫ |df|² + h * intCross + (h² / 4) * intGradSq` and the divergence-theorem
relation `2 * intCross + intLap = 0` with `intLap = n * vol + (d - 2) * intGradSq`,
deduces the exact energy identity (eq. `cm:sq`) and the energy lower bound. -/
theorem cm_square_integral_identity (P : RankOneParams)
    {intBetaSq intDfSq intCross intGradSq vol : ℝ}
    (hbeta : intBetaSq = intDfSq + P.h * intCross + (P.h ^ 2 / 4) * intGradSq)
    (hdiv : 2 * intCross + ((P.n : ℝ) * vol + ((P.d : ℝ) - 2) * intGradSq) = 0) :
    intBetaSq + (P.h / 4) * ((P.n : ℝ) - (P.d : ℝ) + 2) * (vol - intGradSq) =
      intDfSq - (P.h ^ 2 / 4) * vol := by
  have hcross : intCross = -(((P.n : ℝ) * vol + ((P.d : ℝ) - 2) * intGradSq) / 2) := by
    linarith
  rw [hbeta, hcross]
  unfold RankOneParams.h
  ring

/-- Energy lower bound in Theorem 1.7 (`thm:energy`) directly from Proposition 6.1 (`cm:square`). -/
theorem cm_energy_lower_bound (P : RankOneParams)
    {intBetaSq intDfSq intExtra vol : ℝ}
    (hbeta : 0 ≤ intBetaSq) (hextra : 0 ≤ intExtra)
    (hid : intBetaSq + (P.h / 4) * (2 * (P.n : ℝ) - P.h) * intExtra =
      intDfSq - (P.h ^ 2 / 4) * vol) :
    (P.h ^ 2 / 4) * vol ≤ intDfSq := by
  have hcoeff : 0 ≤ (P.h / 4) * (2 * (P.n : ℝ) - P.h) :=
    mul_nonneg (div_nonneg P.h_pos.le (by norm_num)) P.two_n_sub_h_pos.le
  have h2 : 0 ≤ (P.h / 4) * (2 * (P.n : ℝ) - P.h) * intExtra :=
    mul_nonneg hcoeff hextra
  linarith

/-! ### Corollary 7.2 (`cm:dist`): Uniform Supremum Convergence over `Γ` -/

/-- Uniform convergence of suprema: if `sup_γ |a_i γ - b_i γ| ≤ δ_i` with `b_i` bounded above
and `Γ` nonempty, then `|sup_γ a_i γ - sup_γ b_i γ| ≤ δ_i`. -/
theorem cm_dist_sup_diff_le {Γ : Type*} [Nonempty Γ]
    {a b : Γ → ℝ} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hb : BddAbove (Set.range b))
    (hclose : ∀ γ, |a γ - b γ| ≤ δ) :
    |(⨆ γ, a γ) - (⨆ γ, b γ)| ≤ δ := by
  obtain ⟨M, hM⟩ := hb
  have ha : BddAbove (Set.range a) := by
    refine ⟨M + δ, ?_⟩
    rintro _ ⟨γ, rfl⟩
    have h1 : a γ - b γ ≤ δ := (abs_le.mp (hclose γ)).2
    have h2 : b γ ≤ M := hM ⟨γ, rfl⟩
    linarith
  have hle1 : (⨆ γ, a γ) ≤ (⨆ γ, b γ) + δ := by
    apply ciSup_le
    intro γ
    have h1 : a γ ≤ b γ + δ := by linarith [(abs_le.mp (hclose γ)).2]
    have h2 : b γ ≤ ⨆ γ', b γ' := le_ciSup ⟨M, hM⟩ γ
    linarith
  have hle2 : (⨆ γ, b γ) ≤ (⨆ γ, a γ) + δ := by
    apply ciSup_le
    intro γ
    have h1 : b γ ≤ a γ + δ := by linarith [(abs_le.mp (hclose γ)).1]
    have h2 : a γ ≤ ⨆ γ', a γ' := le_ciSup ha γ
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform convergence of `arccos (sup_γ a_i γ) - arccos (sup_γ b_i γ) → 0`
in Corollary 7.2 (`cm:dist`) from `sup_γ |a_i γ - b_i γ| → 0` when both suprema lie in `[0, 1]`. -/
theorem cm_dist_arccos_sup_tendsto {Γ : Type*} [Nonempty Γ]
    {a b : ℕ → Γ → ℝ} {δ : ℕ → ℝ}
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ : Tendsto δ atTop (nhds 0))
    (hclose : ∀ i γ, |a i γ - b i γ| ≤ δ i)
    (ha_bdd : ∀ i, 0 ≤ (⨆ γ, a i γ) ∧ (⨆ γ, a i γ) ≤ 1)
    (hb_bdd : ∀ i, BddAbove (Set.range (b i)) ∧ 0 ≤ (⨆ γ, b i γ) ∧ (⨆ γ, b i γ) ≤ 1) :
    Tendsto (fun i => Real.arccos (⨆ γ, a i γ) - Real.arccos (⨆ γ, b i γ))
      atTop (nhds 0) := by
  have hunif : UniformContinuousOn Real.arccos (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_arccos.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη_spec⟩ := hunif ε hε
  rw [Metric.tendsto_atTop] at hδ
  obtain ⟨N, hN⟩ := hδ η hη
  refine ⟨N, fun i hi => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsup := cm_dist_sup_diff_le (hδ0 i) (hb_bdd i).1 (hclose i)
  have hδlt : δ i < η := by
    have := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 i)] at this
    exact this
  have hdist : dist (⨆ γ, a i γ) (⨆ γ, b i γ) < η := by
    rw [Real.dist_eq]
    exact lt_of_le_of_lt hsup hδlt
  have hres := hη_spec (⨆ γ, a i γ) (ha_bdd i) (⨆ γ, b i γ) (hb_bdd i).2 hdist
  simpa [Real.dist_eq] using hres

/-! ### Theorem 1.5 (`thm:rigid`): Conformal Energy-Area Inequality -/

/-- Pointwise 2D conformal trace inequality in eq. `cm:conf`:
if eigenvalues `0 ≤ λ₁, λ₂ ≤ 1` represent `g` relative to `g + τ σ₀`, then
`(1 / 2) * (λ₁ + λ₂) ≤ 1`. -/
theorem cm_rigid_conformal_trace_le {l₁ l₂ : ℝ} (h1 : l₁ ≤ 1) (h2 : l₂ ≤ 1) :
    (1 / 2 : ℝ) * (l₁ + l₂) ≤ 1 := by
  linarith

/-- Passing `τ → 0⁺` in Theorem 1.5 (`thm:rigid`):
if `c ≤ area(g + τ σ₀)` for all `τ > 0` and `area(g + τ σ₀) → area(g)` as `τ → 0⁺`, then
`c ≤ area(g)`. -/
theorem cm_rigid_area_lower_of_tau_limit {c areaG : ℝ} {areaTau : ℝ → ℝ}
    (hge : ∀ τ > 0, c ≤ areaTau τ)
    (hlim : Tendsto areaTau (nhdsWithin 0 (Set.Ioi 0)) (nhds areaG)) :
    c ≤ areaG := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ => hge τ hτ)

/-! ### Theorem 1.6 (`thm:limits`) Steps 4 & 5: Kuratowski Embedding & `L²` Triangle Inequality -/

/-- Kuratowski isometric embedding identity in Step 4 of Theorem 1.6 (`thm:limits`):
for any pseudometric `D` on `S`, `sup_{y ∈ S} |D(x, y) - D(x', y)| = D(x, x')`. -/
theorem cm_limits_kuratowski_isometry {S : Type*}
    {D : S → S → ℝ}
    (hself : ∀ x, D x x = 0)
    (hsymm : ∀ x y, D x y = D y x)
    (htri : ∀ x y z, D x z ≤ D x y + D y z)
    (x x' : S) :
    (⨆ y : S, |D x y - D x' y|) = D x x' := by
  have : Nonempty S := ⟨x⟩
  have hle : ∀ y, |D x y - D x' y| ≤ D x x' := fun y => by
    apply abs_le.mpr
    constructor
    · have := htri x' x y; rw [hsymm x' x] at this; linarith
    · have := htri x x' y; linarith
  have hbdd : BddAbove (Set.range fun y => |D x y - D x' y|) :=
    ⟨D x x', by rintro _ ⟨y, rfl⟩; exact hle y⟩
  apply le_antisymm
  · exact ciSup_le hle
  · have hge := le_ciSup hbdd x'
    have hnn : 0 ≤ D x x' := by
      have := htri x x' x; rw [hself, hsymm x' x] at this; linarith
    simpa [hself, abs_of_nonneg hnn] using hge

/-- Step 5 of Theorem 1.6 (`thm:limits`):
if `f(γ) = ‖F_γ‖` and `f'(γ) = ‖F'_γ‖` in `L²(γ D)` for each `γ ∈ s`, then
`∑_{γ ∈ s} (f γ - f' γ)² ≤ ∑_{γ ∈ s} ‖F_γ - F'_γ‖²`. -/
theorem cm_limits_bcg_l2_triangle {ι : Type*} {E : ι → Type*}
    [∀ γ, SeminormedAddCommGroup (E γ)]
    (s : Finset ι) (F F' : ∀ γ, E γ) :
    ∑ γ ∈ s, (‖F γ‖ - ‖F' γ‖) ^ 2 ≤ ∑ γ ∈ s, ‖F γ - F' γ‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro γ _
  have hrev : |‖F γ‖ - ‖F' γ‖| ≤ ‖F γ - F' γ‖ := abs_norm_sub_norm_le (F γ) (F' γ)
  have hsq : |‖F γ‖ - ‖F' γ‖| ^ 2 ≤ ‖F γ - F' γ‖ ^ 2 := by
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (norm_nonneg _)])
  simpa [sq_abs] using hsq

end SphericalPlateau.PartIICore
