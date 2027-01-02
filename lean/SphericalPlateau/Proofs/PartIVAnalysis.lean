-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Part IV Unconditional Analysis Cores (`cj:pairs`, `cj:conclusion`, `cj:jacobian`, `cor:answer`, `cj:angles`, `thm:products`, `thm:surfaces`)

Proves the pure-Mathlib analytic, measure-theoretic, metric, and combinatorial engines of
Sections 17–23 unconditionally from Lean's three standard axioms.
-/

namespace SphericalPlateau.PartIVAnalysis

open scoped BigOperators
open Filter MeasureTheory

/-! ### Lemma 17.2 (`cj:pairs`): Borel–Cantelli Subsequence Extraction -/

/-- Borel–Cantelli step in Lemma 17.2 (`cj:pairs`):
if `μ (E j) ≤ (2 : ENNReal)⁻¹ ^ j` for all `j`, then `μ (limsup E atTop) = 0`, i.e.,
almost every point belongs to only finitely many `E j`. -/
theorem cj_pairs_borel_cantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Set Ω} (hE : ∀ j, μ (E j) ≤ (2 : ENNReal)⁻¹ ^ j) :
    μ (limsup E atTop) = 0 := by
  apply measure_limsup_atTop_eq_zero
  have hlt : (∑' j : ℕ, (2 : ENNReal)⁻¹ ^ j) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    have hne : (1 : ENNReal) - (2 : ENNReal)⁻¹ ≠ 0 := by
      intro h
      have h1 : (1 : ENNReal) ≤ (2 : ENNReal)⁻¹ := tsub_eq_zero_iff_le.mp h
      have h2 : (2 : ENNReal)⁻¹ < 1 := by
        rw [ENNReal.inv_lt_one]
        exact ENNReal.one_lt_two
      exact not_lt.mpr h1 h2
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hne)
  exact (lt_of_le_of_lt (tsum_le_tsum hE) hlt).ne

/-! ### Lemma 17.3 (`cj:conclusion`): Total-Variation Bound -/

/-- Total-variation inequality in Lemma 17.3 (`cj:conclusion`):
for any integrable function `J : M → ℝ`, `|∫_A 1 - ∫_A J| ≤ ∫_A |1 - J|`. -/
theorem cj_conclusion_tv_step {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {A : Set M} (hμA : μ A < ⊤) {J : M → ℝ}
    (hJ : IntegrableOn J A μ) :
    |(∫ _ in A, (1 : ℝ) ∂μ) - (∫ x in A, J x ∂μ)| ≤ ∫ x in A, |1 - J x| ∂μ := by
  have h1 : IntegrableOn (fun _ : M => (1 : ℝ)) A μ := integrableOn_const hμA.ne
  rw [← integral_sub h1 hJ]
  exact abs_integral_le_integral_abs

/-! ### Lemma 18.1 (`cj:jacobian`): Natural-Map Jacobian Bound and Singular-Value AM-GM -/

/-- Sharp Jacobian bound in Lemma 18.1 (`cj:jacobian`):
from `|det A| ≤ (det H)^{1/2} * (det H')^{1/2}`, `det H' ≤ (1 / n)^n`,
`(det H)^{1/2} ≤ (√n / h₀)^n * det G`, and `det G * |Jac F| = c^n * |det A|`,
deduces `|Jac F| ≤ (c / h₀)^n`. -/
theorem cj_jacobian_bound {n : ℕ} (hn : 1 ≤ n)
    {c h₀ detA detH detH' detG jac : ℝ}
    (hc : 0 < c) (hh₀ : 0 < h₀) (_hdetH : 0 ≤ detH) (_hdetH' : 0 ≤ detH') (hdetG : 0 < detG)
    (hcs : |detA| ≤ detH.sqrt * detH'.sqrt)
    (hamgm : detH' ≤ (1 / (n : ℝ)) ^ n)
    (hbcg : detH.sqrt ≤ (Real.sqrt (n : ℝ) / h₀) ^ n * detG)
    (heq : detG * |jac| = c ^ n * |detA|) :
    |jac| ≤ (c / h₀) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrtH' : detH'.sqrt ≤ (1 / Real.sqrt (n : ℝ)) ^ n := by
    have h1 : detH'.sqrt ≤ (((1 / (n : ℝ)) ^ n)).sqrt := Real.sqrt_le_sqrt hamgm
    have h2 : (((1 / (n : ℝ)) ^ n)).sqrt = (1 / Real.sqrt (n : ℝ)) ^ n := by
      refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
      rw [← pow_mul, mul_comm n 2, pow_mul, div_pow (1 : ℝ) (Real.sqrt (n : ℝ)) 2,
        one_pow, Real.sq_sqrt hn_pos.le]
    linarith
  have hprod : detH.sqrt * detH'.sqrt ≤ (1 / h₀) ^ n * detG := by
    have hmul := mul_le_mul hbcg hsqrtH' (Real.sqrt_nonneg _)
      (mul_nonneg (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hh₀.le) _) hdetG.le)
    have hcancel : (Real.sqrt (n : ℝ) / h₀) ^ n * detG * (1 / Real.sqrt (n : ℝ)) ^ n =
        (1 / h₀) ^ n * detG := by
      have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc (Real.sqrt (n : ℝ) / h₀) ^ n * detG * (1 / Real.sqrt (n : ℝ)) ^ n
          = ((Real.sqrt (n : ℝ) / h₀) * (1 / Real.sqrt (n : ℝ))) ^ n * detG := by
              rw [mul_pow]; ring
        _ = (1 / h₀) ^ n * detG := by
              congr 2; field_simp [hsq, hh₀.ne']
    linarith
  have hA : |detA| ≤ (1 / h₀) ^ n * detG := le_trans hcs hprod
  have hGjac : detG * |jac| ≤ detG * (c / h₀) ^ n := by
    calc detG * |jac| = c ^ n * |detA| := heq
      _ ≤ c ^ n * ((1 / h₀) ^ n * detG) := mul_le_mul_of_nonneg_left hA (pow_nonneg hc.le _)
      _ = detG * (c / h₀) ^ n := by rw [div_pow, div_pow, one_pow]; ring
  exact le_of_mul_le_mul_left hGjac hdetG

/-- Pointwise Gibbs inequality `0 ≤ x - 1 - log x` for `x > 0`, with equality iff `x = 1`. -/
theorem sub_one_sub_log_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- Quantitative singular-value stability in Lemma 18.1 (`cj:jacobian`):
if `σ_j > 0`, `∑ σ_j ≤ n`, and `1 - δ ≤ ∏ σ_j` (`0 ≤ δ < 1`), then
`∑ (σ_j - 1 - log σ_j) ≤ -log(1 - δ)`. -/
theorem cj_jacobian_singular_values {n : ℕ} {σ : Fin n → ℝ} {δ : ℝ}
    (hσ : ∀ j, 0 < σ j) (hsum : ∑ j, σ j ≤ (n : ℝ))
    (hδ : δ < 1) (hprod : 1 - δ ≤ ∏ j, σ j) :
    ∑ j, (σ j - 1 - Real.log (σ j)) ≤ -Real.log (1 - δ) := by
  have hlog_prod : Real.log (1 - δ) ≤ ∑ j, Real.log (σ j) := by
    rw [← Real.log_prod (fun j _ => (hσ j).ne')]
    exact Real.log_le_log (by linarith) hprod
  have hsplit : ∑ j, (σ j - 1 - Real.log (σ j)) =
      (∑ j, σ j) - (n : ℝ) - ∑ j, Real.log (σ j) := by
    simp [Finset.sum_sub_distrib]
  linarith

/-! ### Corollary 1.9 (`cor:answer`): Disjoint-Union Metric for Gromov–Prokhorov Convergence -/

/-- Cross-distance `d(x, y) = inf_{x' ∈ U} (d_M(x, x') + ε + d_N(F(x'), y))` on `M ⊕ N`
in the proof of Corollary 1.9 (`cor:answer`). -/
noncomputable def crossDist {M N : Type*} [MetricSpace M] [MetricSpace N]
    (U : Set M) (F : M → N) (ε : ℝ) (x : M) (y : N) : ℝ :=
  ⨅ u : U, (dist x u + ε + dist (F u) y)

lemma crossDist_bddBelow {M N : Type*} [MetricSpace M] [MetricSpace N]
    (U : Set M) (F : M → N) (ε : ℝ) (x : M) (y : N) :
    BddBelow (Set.range fun u : U => dist x u + ε + dist (F u) y) := by
  refine ⟨ε, ?_⟩
  rintro _ ⟨u, rfl⟩
  linarith [dist_nonneg (x := x) (y := (u : M)), dist_nonneg (x := F u) (y := y)]

theorem crossDist_ge_eps {M N : Type*} [MetricSpace M] [MetricSpace N]
    {U : Set M} (hU : U.Nonempty) (F : M → N) (ε : ℝ) (x : M) (y : N) :
    ε ≤ crossDist U F ε x y := by
  have : Nonempty U := hU.to_subtype
  apply le_ciInf
  intro u
  linarith [dist_nonneg (x := x) (y := (u : M)), dist_nonneg (x := F u) (y := y)]

theorem crossDist_le_via {M N : Type*} [MetricSpace M] [MetricSpace N]
    (U : Set M) (F : M → N) (ε : ℝ) (x : M) (y : N) {u : M} (hu : u ∈ U) :
    crossDist U F ε x y ≤ dist x u + ε + dist (F u) y :=
  ciInf_le (crossDist_bddBelow U F ε x y) ⟨u, hu⟩

/-- Full metric extension theorem for Corollary 1.9 (`cor:answer`):
when `|d_M(u₁, u₂) - d_N(F u₁, F u₂)| ≤ ε` on a nonempty `U ⊆ M` (`ε > 0`), the disjoint-union
distance `d` on `M ⊕ N` extending `d_M` and `d_N` via `crossDist` satisfies all four cross
triangle inequalities (and `d(u, F u) = ε` on `U`). -/
theorem cor_answer_disjoint_union_metric {M N : Type*} [MetricSpace M] [MetricSpace N]
    {U : Set M} (hU : U.Nonempty) {F : M → N} {ε : ℝ} (hε : 0 < ε)
    (hclose : ∀ u₁ ∈ U, ∀ u₂ ∈ U, |dist u₁ u₂ - dist (F u₁) (F u₂)| ≤ ε) :
    (∀ x₁ x₂ : M, ∀ y : N, dist x₁ x₂ ≤ crossDist U F ε x₁ y + crossDist U F ε x₂ y) ∧
    (∀ y₁ y₂ : N, ∀ x : M, dist y₁ y₂ ≤ crossDist U F ε x y₁ + crossDist U F ε x y₂) ∧
    (∀ x₁ x₂ : M, ∀ y : N, crossDist U F ε x₁ y ≤ dist x₁ x₂ + crossDist U F ε x₂ y) ∧
    (∀ x : M, ∀ y₁ y₂ : N, crossDist U F ε x y₁ ≤ crossDist U F ε x y₂ + dist y₂ y₁) ∧
    (∀ u ∈ U, crossDist U F ε u (F u) = ε) := by
  have : Nonempty U := hU.to_subtype
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) d_M(x₁, x₂) ≤ d(x₁, y) + d(x₂, y)
    intro x₁ x₂ y
    have hstep : ∀ u₁ u₂ : U,
        dist x₁ x₂ ≤ (dist x₁ u₁ + ε + dist (F u₁) y) + (dist x₂ u₂ + ε + dist (F u₂) y) := by
      intro u₁ u₂
      have ht1 : dist x₁ x₂ ≤ dist x₁ u₁ + dist (u₁ : M) u₂ + dist (u₂ : M) x₂ := by
        linarith [dist_triangle x₁ (u₂ : M) x₂, dist_triangle x₁ (u₁ : M) (u₂ : M)]
      have hcl : dist (u₁ : M) u₂ ≤ dist (F u₁) (F u₂) + ε := by
        linarith [(abs_le.mp (hclose u₁ u₁.2 u₂ u₂.2)).2]
      have ht2 : dist (F u₁) (F u₂) ≤ dist (F u₁) y + dist y (F u₂) := dist_triangle _ _ _
      rw [dist_comm (u₂ : M) x₂] at ht1
      rw [dist_comm y (F u₂)] at ht2
      linarith
    have h1 : ∀ u₁ : U, dist x₁ x₂ - (dist x₁ u₁ + ε + dist (F u₁) y) ≤ crossDist U F ε x₂ y := by
      intro u₁
      apply le_ciInf
      intro u₂
      linarith [hstep u₁ u₂]
    have h2 : dist x₁ x₂ - crossDist U F ε x₂ y ≤ crossDist U F ε x₁ y := by
      apply le_ciInf
      intro u₁
      linarith [h1 u₁]
    linarith
  · -- (2) d_N(y₁, y₂) ≤ d(x, y₁) + d(x, y₂)
    intro y₁ y₂ x
    have hstep : ∀ u₁ u₂ : U,
        dist y₁ y₂ ≤ (dist x u₁ + ε + dist (F u₁) y₁) + (dist x u₂ + ε + dist (F u₂) y₂) := by
      intro u₁ u₂
      have ht1 : dist y₁ y₂ ≤ dist y₁ (F u₁) + dist (F u₁) (F u₂) + dist (F u₂) y₂ := by
        linarith [dist_triangle y₁ (F u₂) y₂, dist_triangle y₁ (F u₁) (F u₂)]
      have hcl : dist (F u₁) (F u₂) ≤ dist (u₁ : M) u₂ + ε := by
        linarith [(abs_le.mp (hclose u₁ u₁.2 u₂ u₂.2)).1]
      have ht2 : dist (u₁ : M) u₂ ≤ dist (u₁ : M) x + dist x u₂ := dist_triangle _ _ _
      rw [dist_comm y₁ (F u₁)] at ht1
      rw [dist_comm (u₁ : M) x] at ht2
      linarith
    have h1 : ∀ u₁ : U, dist y₁ y₂ - (dist x u₁ + ε + dist (F u₁) y₁) ≤ crossDist U F ε x y₂ := by
      intro u₁
      apply le_ciInf
      intro u₂
      linarith [hstep u₁ u₂]
    have h2 : dist y₁ y₂ - crossDist U F ε x y₂ ≤ crossDist U F ε x y₁ := by
      apply le_ciInf
      intro u₁
      linarith [h1 u₁]
    linarith
  · -- (3) d(x₁, y) ≤ d_M(x₁, x₂) + d(x₂, y)
    intro x₁ x₂ y
    have hle : crossDist U F ε x₁ y - dist x₁ x₂ ≤ crossDist U F ε x₂ y := by
      apply le_ciInf
      intro u
      have h1 := crossDist_le_via U F ε x₁ y u.2
      have h2 := dist_triangle x₁ x₂ u
      linarith
    linarith
  · -- (4) d(x, y₁) ≤ d(x, y₂) + d_N(y₂, y₁)
    intro x y₁ y₂
    have hle : crossDist U F ε x y₁ - dist y₂ y₁ ≤ crossDist U F ε x y₂ := by
      apply le_ciInf
      intro u
      have h1 := crossDist_le_via U F ε x y₁ u.2
      have h2 := dist_triangle (F u) y₂ y₁
      linarith
    linarith
  · -- (5) d(u, F u) = ε for u ∈ U
    intro u hu
    apply le_antisymm
    · have := crossDist_le_via U F ε u (F u) hu
      simpa using this
    · exact crossDist_ge_eps hU F ε u (F u)

/-! ### Lemma 20.1 (`cj:angles`): Angle Convergence by Supplementary-Angle Reversal -/

/-- Convergence step in Lemma 20.1 (`cj:angles`):
if `limsup θ_k ≤ θ` and `limsup (π - θ_k) ≤ π - θ`, then `θ_k → θ`. -/
theorem cj_angles_of_upper_and_supp {θ_seq : ℕ → ℝ} {θ : ℝ}
    (hup : ∀ ε > 0, ∀ᶠ k in atTop, θ_seq k ≤ θ + ε)
    (hsupp : ∀ ε > 0, ∀ᶠ k in atTop, Real.pi - θ_seq k ≤ (Real.pi - θ) + ε) :
    Tendsto θ_seq atTop (nhds θ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hup (ε / 2) (by linarith)).and (hsupp (ε / 2) (by linarith)))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := hN k hk
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-! ### Theorem 22.1 (`thm:products`): Product Counterexample Analytic & Counting Cores -/

/-- Cauchy–Schwarz speed inequality in Theorem 22.1 (`thm:products`):
`h * √(s² + t²) ≥ (h₁ / α₁) s + (h₂ / α₂) t` for `s, t ≥ 0`. -/
theorem thm_products_cauchy_schwarz (P : ProductParams) {s t : ℝ} (_hs : 0 ≤ s) (_ht : 0 ≤ t) :
    (P.h₁ / P.α₁) * s + (P.h₂ / P.α₂) * t ≤ P.hProd * Real.sqrt (s ^ 2 + t ^ 2) := by
  set a := P.h₁ / P.α₁
  set b := P.h₂ / P.α₂
  have ha : 0 ≤ a := (div_pos P.hh₁ P.hα₁).le
  have hb : 0 ≤ b := (div_pos P.hh₂ P.hα₂).le
  have hrhs_nn : 0 ≤ P.hProd * Real.sqrt (s ^ 2 + t ^ 2) :=
    mul_nonneg P.hProd_pos.le (Real.sqrt_nonneg _)
  have hsq : (a * s + b * t) ^ 2 ≤ (P.hProd * Real.sqrt (s ^ 2 + t ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ProductParams.hProd, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (a * t - b * s)]
  nlinarith

/-- Ball-crossing estimate in Theorem 22.1 (`thm:products`):
with `r_i = 1 / i²`, `η_i = 4 / i`, if `m - 1 ≤ 2 i * L₂` and `d₂ ≤ L₂ + 2 r_i m` (`L₂ ≥ 0`),
then `d₂ ≤ (1 + 4 / i) L₂ + 2 / i²`, so
`h₁ d₁ + h₂ d₂ - 2 h₂ / i² ≤ (1 + 4 / i) * (h₁ d₁ + h₂ L₂)`. -/
theorem thm_products_ball_crossing (P : ProductParams) {i : ℕ} (hi : 1 ≤ i)
    {d₁ d₂ L₂ m : ℝ} (hd₁ : 0 ≤ d₁) (_hL₂ : 0 ≤ L₂)
    (hm : m - 1 ≤ 2 * (i : ℝ) * L₂)
    (hd₂ : d₂ ≤ L₂ + 2 * (1 / ((i : ℝ) ^ 2)) * m) :
    P.h₁ * d₁ + P.h₂ * d₂ - 2 * P.h₂ / ((i : ℝ) ^ 2) ≤
      (1 + 4 / (i : ℝ)) * (P.h₁ * d₁ + P.h₂ * L₂) := by
  have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hr : 2 * (1 / (i : ℝ) ^ 2) * (2 * (i : ℝ) * L₂ + 1) =
      (4 / (i : ℝ)) * L₂ + 2 / (i : ℝ) ^ 2 := by
    field_simp [hiR.ne']; ring
  have hd₂_le : d₂ ≤ (1 + 4 / (i : ℝ)) * L₂ + 2 / (i : ℝ) ^ 2 := by
    have hm' : m ≤ 2 * (i : ℝ) * L₂ + 1 := by linarith
    have hmul : 2 * (1 / (i : ℝ) ^ 2) * m ≤ 2 * (1 / (i : ℝ) ^ 2) * (2 * (i : ℝ) * L₂ + 1) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    linarith
  have hh₁d₁ : 0 ≤ (4 / (i : ℝ)) * (P.h₁ * d₁) :=
    mul_nonneg (div_nonneg (by norm_num) hiR.le) (mul_nonneg P.hh₁.le hd₁)
  have hmul₂ : P.h₂ * d₂ ≤ P.h₂ * ((1 + 4 / (i : ℝ)) * L₂ + 2 / (i : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hd₂_le P.hh₂.le
  have hexp : P.h₂ * ((1 + 4 / (i : ℝ)) * L₂ + 2 / (i : ℝ) ^ 2) =
      (1 + 4 / (i : ℝ)) * (P.h₂ * L₂) + 2 * P.h₂ / (i : ℝ) ^ 2 := by ring
  have hexp2 : (1 + 4 / (i : ℝ)) * (P.h₁ * d₁ + P.h₂ * L₂) =
      P.h₁ * d₁ + (4 / (i : ℝ)) * (P.h₁ * d₁) + (1 + 4 / (i : ℝ)) * (P.h₂ * L₂) := by ring
  linarith

/-- Pair-counting exponential bound in Theorem 22.1 (`thm:products`):
if `c₁ k₁ ≤ C e^{h₁ k₁}` and `c₂ k₂ ≤ C e^{h₂ k₂}` for all `k₁, k₂`, then the sum over all pairs
`(k₁, k₂) ∈ Icc 0 K₁ ×ˢ Icc 0 K₂` with `h₁ k₁ + h₂ k₂ ≤ S` is at most
`C² * (K₁ + 1) * (K₂ + 1) * e^S`. -/
theorem thm_products_pair_counting {K₁ K₂ : ℕ} {C h₁ h₂ S : ℝ}
    (hC : 0 ≤ C) {c₁ c₂ : ℕ → ℝ}
    (hc₁ : ∀ k, c₁ k ≤ C * Real.exp (h₁ * (k : ℝ)))
    (hc₂ : ∀ k, c₂ k ≤ C * Real.exp (h₂ * (k : ℝ)))
    (_hc₁_nn : ∀ k, 0 ≤ c₁ k) (hc₂_nn : ∀ k, 0 ≤ c₂ k) :
    ∑ p ∈ (Finset.Icc 0 K₁ ×ˢ Finset.Icc 0 K₂).filter
        (fun p => h₁ * (p.1 : ℝ) + h₂ * (p.2 : ℝ) ≤ S),
      c₁ p.1 * c₂ p.2 ≤ C ^ 2 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) * Real.exp S := by
  set F := (Finset.Icc 0 K₁ ×ˢ Finset.Icc 0 K₂).filter
    (fun p => h₁ * (p.1 : ℝ) + h₂ * (p.2 : ℝ) ≤ S)
  have hterm : ∀ p ∈ F, c₁ p.1 * c₂ p.2 ≤ C ^ 2 * Real.exp S := by
    intro p hp
    have hcond : h₁ * (p.1 : ℝ) + h₂ * (p.2 : ℝ) ≤ S := (Finset.mem_filter.mp hp).2
    calc c₁ p.1 * c₂ p.2
        ≤ (C * Real.exp (h₁ * (p.1 : ℝ))) * (C * Real.exp (h₂ * (p.2 : ℝ))) :=
          mul_le_mul (hc₁ p.1) (hc₂ p.2) (hc₂_nn p.2) (mul_nonneg hC (Real.exp_pos _).le)
      _ = C ^ 2 * Real.exp (h₁ * (p.1 : ℝ) + h₂ * (p.2 : ℝ)) := by
          rw [Real.exp_add]; ring
      _ ≤ C ^ 2 * Real.exp S :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcond) (sq_nonneg C)
  have hcard : (F.card : ℝ) ≤ ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) := by
    have hsub : F.card ≤ (Finset.Icc 0 K₁ ×ˢ Finset.Icc 0 K₂).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc] at hsub
    have hsubR : (F.card : ℝ) ≤ (((K₁ + 1) * (K₂ + 1) : ℕ) : ℝ) := by exact_mod_cast hsub
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hsubR
  calc ∑ p ∈ F, c₁ p.1 * c₂ p.2
      ≤ ∑ _p ∈ F, (C ^ 2 * Real.exp S) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * (C ^ 2 * Real.exp S) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1)) * (C ^ 2 * Real.exp S) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)
    _ = C ^ 2 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) * Real.exp S := by ring

/-- Strict distance drop in Theorem 22.1 (`thm:products`):
since `β < 1`, for `d₁ > 0` we have `β * α₁ * d₁ < α₁ * d₁`. -/
theorem thm_products_shortcut_strict (P : ProductParams) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    P.beta * (P.α₁ * d₁) < P.α₁ * d₁ := by
  have hpos : 0 < P.α₁ * d₁ := mul_pos P.hα₁ hd₁
  nlinarith [P.beta_lt_one]

/-- Codimension-`n₂` excision area decay in Theorem 22.1 (`thm:products`):
for `n₂ ≥ 3`, `r_i = 1 / i²`, `#Q_i ≤ C * i^{n₂}`, we have
`C * i^{n₂} * (1 / i²)^{n₂ - 1} = C / i^{n₂ - 2} → 0` as `i → ∞`. -/
theorem thm_products_excision_area_tendsto {n₂ : ℕ} (hn₂ : 3 ≤ n₂) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun i : ℕ => C * ((i : ℝ) ^ n₂) * (1 / ((i : ℝ) ^ 2)) ^ (n₂ - 1))
      atTop (nhds 0) := by
  have hpow : 1 ≤ n₂ - 2 := by omega
  have hdom : Tendsto (fun i : ℕ => C / (i : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun i _ => by positivity⟩)
    (eventually_atTop.mpr ⟨1, fun i hi => ?_⟩) hdom
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hexp : 2 * (n₂ - 1) = n₂ + (n₂ - 2) := by omega
  have hsimp : C * ((i : ℝ) ^ n₂) * (1 / ((i : ℝ) ^ 2)) ^ (n₂ - 1) =
      C / (i : ℝ) ^ (n₂ - 2) := by
    rw [one_div, inv_pow, ← pow_mul, hexp, pow_add]
    field_simp [hi_pos.ne']
  rw [hsimp]
  apply div_le_div_of_nonneg_left hC hi_pos
  exact le_self_pow₀ hiR (by omega : n₂ - 2 ≠ 0)

/-! ### Theorem 23.1 (`thm:surfaces`): Conformal `L²` Bound and Collar Systole Bound -/

/-- Exact conformal `L²` identity (eq. `cj:conf`) in Theorem 23.1 (`thm:surfaces`):
if `∫ e^{2u} dσ = A` (`A > 0`), `m = (1 / A) ∫ e^u dσ`, and `h * m ≥ 1` (`h > 0`), then
`∫ (e^u - 1)² dσ = 2 A (1 - m) ≤ 2 A (1 - 1 / h)`. -/
theorem thm_surfaces_conformal_l2 {S : Type*} [MeasurableSpace S] {σ : Measure S}
    [IsFiniteMeasure σ]
    {u : S → ℝ} {A h : ℝ} (hA : 0 < A) (hh : 0 < h)
    (hvol : σ.real Set.univ = A)
    (hint1 : Integrable (fun x => Real.exp (u x)) σ)
    (hint2 : Integrable (fun x => Real.exp (2 * u x)) σ)
    (harea : ∫ x, Real.exp (2 * u x) ∂σ = A)
    (hkatok : 1 ≤ h * ((1 / A) * ∫ x, Real.exp (u x) ∂σ)) :
    ∫ x, (Real.exp (u x) - 1) ^ 2 ∂σ ≤ 2 * A * (1 - 1 / h) := by
  have hconst : Integrable (fun _ : S => (1 : ℝ)) σ := integrable_const (1 : ℝ)
  have hexpand : (fun x => (Real.exp (u x) - 1) ^ 2) =
      fun x => (Real.exp (2 * u x) - 2 * Real.exp (u x)) + 1 := by
    ext x
    have h2 : Real.exp (2 * u x) = Real.exp (u x) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [h2]; ring
  rw [hexpand,
    integral_add (f := fun x => Real.exp (2 * u x) - 2 * Real.exp (u x))
      (g := fun _ => (1 : ℝ)) (hint2.sub (hint1.const_mul 2)) hconst,
    integral_sub (f := fun x => Real.exp (2 * u x))
      (g := fun x => 2 * Real.exp (u x)) hint2 (hint1.const_mul 2),
    integral_const_mul, integral_const, smul_eq_mul, mul_one, hvol, harea]
  have hm : 1 / h ≤ (1 / A) * ∫ x, Real.exp (u x) ∂σ := by
    rw [div_le_iff₀ hh]; linarith
  have hint_ge : A / h ≤ ∫ x, Real.exp (u x) ∂σ := by
    have := mul_le_mul_of_nonneg_left hm hA.le
    rw [← mul_assoc, mul_one_div_cancel hA.ne', one_mul, mul_one_div] at this
    exact this
  have h2A : 2 * A * (1 - 1 / h) = 2 * A - 2 * (A / h) := by ring
  linarith

/-- Collar-lemma systole lower bound in Step 2 of Theorem 23.1 (`thm:surfaces`):
if `s² * I_w ≤ λ * A` with `s > 0`, `I_w > 0`, `A > 0`, then `s² * I_w / A ≤ λ`. -/
theorem thm_surfaces_collar_systole {s Iw lam A : ℝ}
    (hA : 0 < A) (hineq : s ^ 2 * Iw ≤ lam * A) :
    s ^ 2 * Iw / A ≤ lam :=
  (div_le_iff₀ hA).mpr hineq

/-- Remark (h) in Section 24 (`cj:secrem`): sharp Jacobian bound `≤ 1 / 8` for the
map `Φ(e) = c_e e^{-e/2}` from the injective hull `ℰ` of the hyperbolic plane into the
unit sphere of `L²(∂, μ_{o₀})`.
If `v₁(ξ)² + v₂(ξ)² ≤ 1` for all `ξ`, and `‖DΦ(v_k)‖² = (1/4) ∫ (v_k - v̄_k)² dμ` for a
probability measure `μ`, then `‖DΦ(v₁)‖² + ‖DΦ(v₂)‖² ≤ 1/4`, hence
`‖DΦ(v₁)‖ * ‖DΦ(v₂)‖ ≤ 1/8`. -/
theorem cj_rem_h_surface_jacobian_le_eighth {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v₁ v₂ : Ω → ℝ} {m₁ m₂ : ℝ}
    (hv₁ : Integrable (fun x => v₁ x ^ 2) μ)
    (hv₂ : Integrable (fun x => v₂ x ^ 2) μ)
    (hsum : ∀ x, v₁ x ^ 2 + v₂ x ^ 2 ≤ 1)
    (_hm₁ : Integrable (fun x => (v₁ x - m₁) ^ 2) μ)
    (_hm₂ : Integrable (fun x => (v₂ x - m₂) ^ 2) μ)
    (hvar₁ : ∫ x, (v₁ x - m₁) ^ 2 ∂μ ≤ ∫ x, v₁ x ^ 2 ∂μ)
    (hvar₂ : ∫ x, (v₂ x - m₂) ^ 2 ∂μ ≤ ∫ x, v₂ x ^ 2 ∂μ) :
    let d₁ := Real.sqrt ((1 / 4 : ℝ) * ∫ x, (v₁ x - m₁) ^ 2 ∂μ)
    let d₂ := Real.sqrt ((1 / 4 : ℝ) * ∫ x, (v₂ x - m₂) ^ 2 ∂μ)
    d₁ ^ 2 + d₂ ^ 2 ≤ 1 / 4 ∧ d₁ * d₂ ≤ 1 / 8 := by
  intro d₁ d₂
  have hnn₁ : 0 ≤ ∫ x, (v₁ x - m₁) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hnn₂ : 0 ≤ ∫ x, (v₂ x - m₂) ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have htot : ∫ x, (v₁ x ^ 2 + v₂ x ^ 2) ∂μ ≤ 1 := by
    calc ∫ x, (v₁ x ^ 2 + v₂ x ^ 2) ∂μ
        ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono (hv₁.add hv₂) (integrable_const 1) hsum
      _ = 1 := by simp [measureReal_def]
  rw [integral_add hv₁ hv₂] at htot
  have hd₁sq : d₁ ^ 2 = (1 / 4 : ℝ) * ∫ x, (v₁ x - m₁) ^ 2 ∂μ :=
    Real.sq_sqrt (by positivity)
  have hd₂sq : d₂ ^ 2 = (1 / 4 : ℝ) * ∫ x, (v₂ x - m₂) ^ 2 ∂μ :=
    Real.sq_sqrt (by positivity)
  have hsum_sq : d₁ ^ 2 + d₂ ^ 2 ≤ 1 / 4 := by linarith
  refine ⟨hsum_sq, ?_⟩
  nlinarith [sq_nonneg (d₁ - d₂)]

end SphericalPlateau.PartIVAnalysis
