-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Core
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# Part I Unconditional Cores (`ck:measure`, `ck:algebra`, `ck:equal`, `ck:cut`, `ck:inner`, `thm:stab`, `thm:unique`, `thm:extrinsic`)

Proves the pure-Mathlib algebraic, analytic, measure-theoretic, and Hilbert-space engines of
Part I unconditionally from Lean's three standard axioms.
-/

namespace SphericalPlateau.PartICore

open scoped BigOperators
open Filter MeasureTheory

/-! ### Lemma 3.1 (`ck:measure`): Laplacian Identity and Interior Measure Vanishing -/

/-- Pointwise Laplacian identity (eq. `ck:lap`):
for `h = n + d - 2` and `Δρ = n + (d - 2) g²`,
`P * (h² * g² - h * Δρ) = - n * h * (1 - g²) * P`. -/
theorem ck_measure_laplacian_formula (P : RankOneParams) (gSq val : ℝ) :
    val * (P.h ^ 2 * gSq - P.h * ((P.n : ℝ) + ((P.d : ℝ) - 2) * gSq)) =
      -(P.n : ℝ) * P.h * (1 - gSq) * val := by
  unfold RankOneParams.h
  ring

/-- Strict negativity of `Δ P_y(z)` for `z ∈ Y` where `|∇ρ_z(y)|² < 1` and `P_y(z) > 0`. -/
theorem ck_measure_laplacian_neg (P : RankOneParams) {gSq val : ℝ}
    (hg : gSq < 1) (hval : 0 < val) :
    -(P.n : ℝ) * P.h * (1 - gSq) * val < 0 := by
  have h1 : 0 < (P.n : ℝ) * P.h * (1 - gSq) * val :=
    mul_pos (mul_pos (mul_pos P.n_pos P.h_pos) (by linarith)) hval
  linarith

/-- Interior measure vanishing in Lemma 3.1 (`ck:measure`):
if `f : Y → ℝ` is strictly positive everywhere and `∫ z, f z ∂ν = 0` with `Integrable f ν`,
then `ν Set.univ = 0`. -/
theorem ck_measure_vanishes_on_interior {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {f : Y → ℝ}
    (hf_pos : ∀ z, 0 < f z) (hf_int : Integrable f ν)
    (hint : ∫ z, f z ∂ν = 0) :
    ν Set.univ = 0 := by
  have hnonneg : 0 ≤ᵐ[ν] f := Filter.Eventually.of_forall (fun z => (hf_pos z).le)
  have hae : f =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hf_int).mp hint
  have hfalse : ∀ᵐ z ∂ν, False := hae.mono (fun z hz => (hf_pos z).ne' hz)
  simpa [ae_iff] using hfalse

/-! ### Lemma 3.2 (`ck:algebra`): Monotonicity in `t` and Boundary Degeneration -/

/-- Tangent-line convexity inequality for `x ↦ x / (1 - t x)` on `(-∞, 1/t)`:
`x / (1 - t x) - x₀ / (1 - t x₀) ≥ (x - x₀) / (1 - t x₀)²` for `t ≥ 0`, `t x < 1`, `t x₀ < 1`. -/
theorem ck_algebra_tangent_convex {t x x₀ : ℝ}
    (ht : 0 ≤ t) (hx : t * x < 1) (hx₀ : t * x₀ < 1) :
    x₀ / (1 - t * x₀) + (x - x₀) / (1 - t * x₀) ^ 2 ≤ x / (1 - t * x) := by
  have h1 : 0 < 1 - t * x := by linarith
  have h0 : 0 < 1 - t * x₀ := by linarith
  have hden : 0 < (1 - t * x) * (1 - t * x₀) ^ 2 := mul_pos h1 (sq_pos_of_pos h0)
  have hmul : (x / (1 - t * x) - (x₀ / (1 - t * x₀) + (x - x₀) / (1 - t * x₀) ^ 2)) *
      ((1 - t * x) * (1 - t * x₀) ^ 2) = t * (x - x₀) ^ 2 := by
    have h1' : 1 - t * x ≠ 0 := h1.ne'
    have h0' : 1 - t * x₀ ≠ 0 := h0.ne'
    calc (x / (1 - t * x) - (x₀ / (1 - t * x₀) + (x - x₀) / (1 - t * x₀) ^ 2)) *
          ((1 - t * x) * (1 - t * x₀) ^ 2)
        = (x / (1 - t * x)) * (1 - t * x) * (1 - t * x₀) ^ 2 -
          (x₀ / (1 - t * x₀)) * (1 - t * x₀) * ((1 - t * x) * (1 - t * x₀)) -
          ((x - x₀) / (1 - t * x₀) ^ 2) * (1 - t * x₀) ^ 2 * (1 - t * x) := by ring
      _ = x * (1 - t * x₀) ^ 2 - x₀ * ((1 - t * x) * (1 - t * x₀)) - (x - x₀) * (1 - t * x) := by
          rw [div_mul_cancel₀ _ h1', div_mul_cancel₀ _ h0', div_mul_cancel₀ _ (pow_ne_zero 2 h0')]
      _ = t * (x - x₀) ^ 2 := by ring
  have hnonneg : 0 ≤ t * (x - x₀) ^ 2 := mul_nonneg ht (sq_nonneg _)
  have hdiff_nonneg : 0 ≤ x / (1 - t * x) - (x₀ / (1 - t * x₀) + (x - x₀) / (1 - t * x₀) ^ 2) :=
    nonneg_of_mul_nonneg_left (by linarith) hden
  linarith

/-- Summed Jensen bound in Lemma 3.2 (`ck:algebra`):
if `∑ μ_j = 2 - d` and `t μ_j < 1` for `t ∈ (0, 1]`, then
`∑ μ_j / (1 - t μ_j) ≥ - n (d - 2) / (n + t (d - 2))`. -/
theorem ck_algebra_trace_deriv_bound (P : RankOneParams) (hn3 : 3 ≤ P.n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {μ : Fin P.n → ℝ} (hsum : ∑ j, μ j = 2 - (P.d : ℝ))
    (hspec : ∀ j, t * μ j < 1) :
    -((P.n : ℝ) * ((P.d : ℝ) - 2)) / ((P.n : ℝ) + t * ((P.d : ℝ) - 2)) ≤
      ∑ j, μ j / (1 - t * μ j) := by
  have hn3R : (3 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast hn3
  set nR : ℝ := (P.n : ℝ)
  set dR : ℝ := (P.d : ℝ)
  set x₀ : ℝ := (2 - dR) / nR
  have hn_pos : 0 < nR := P.n_pos
  have hd1R : (1 : ℝ) ≤ dR := by
    rcases P.hd with h | h | h | h <;> simp [dR, h]
  have htx₀ : t * x₀ < 1 := by
    have hnum : t * (2 - dR) ≤ 1 := by
      have : 2 - dR ≤ 1 := by linarith
      nlinarith
    have hdiv : t * (2 - dR) / nR < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    simpa [x₀, mul_div_assoc] using hdiv
  have hterm : ∀ j, x₀ / (1 - t * x₀) + (μ j - x₀) / (1 - t * x₀) ^ 2 ≤
      μ j / (1 - t * μ j) := fun j => ck_algebra_tangent_convex ht0.le (hspec j) htx₀
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hcancel : (2 - dR) - nR * x₀ = 0 := by
    simp [x₀, mul_div_cancel₀ _ hn_pos.ne']
  rw [hcancel, zero_div, add_zero] at hsum_le
  have hdenom : 0 < nR + t * (dR - 2) := by
    have : t * (2 - dR) < nR := by
      have : 2 - dR ≤ 1 := by linarith
      nlinarith
    linarith
  have heq : nR * (x₀ / (1 - t * x₀)) = -(nR * (dR - 2)) / (nR + t * (dR - 2)) := by
    have h1mx : 1 - t * x₀ = (nR + t * (dR - 2)) / nR := by
      have : t * x₀ = t * (2 - dR) / nR := by simp [x₀, mul_div_assoc]
      rw [this]
      field_simp [hn_pos.ne']
      ring
    rw [h1mx]
    have hx₀_eq : nR * x₀ = 2 - dR := mul_div_cancel₀ _ hn_pos.ne'
    calc nR * (x₀ / ((nR + t * (dR - 2)) / nR))
        = (nR * x₀) * nR / (nR + t * (dR - 2)) := by field_simp [hn_pos.ne', hdenom.ne']
      _ = (2 - dR) * nR / (nR + t * (dR - 2)) := by rw [hx₀_eq]
      _ = -(nR * (dR - 2)) / (nR + t * (dR - 2)) := by ring
  rwa [← heq]

/-- Strict positivity of the logarithmic derivative `(d/dt) log q(t H₁)` on `(0, 1]`
in Lemma 3.2 (`ck:algebra`). -/
theorem ck_algebra_log_deriv_pos (P : RankOneParams) (hn3 : 3 ≤ P.n)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {μ : Fin P.n → ℝ} (hsum : ∑ j, μ j = 2 - (P.d : ℝ))
    (hspec : ∀ j, t * μ j < 1) :
    0 < (P.n : ℝ) / (2 * t) + ∑ j, μ j / (1 - t * μ j) := by
  have hbd := ck_algebra_trace_deriv_bound P hn3 ht0 ht1 hsum hspec
  have hn3R : (3 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast hn3
  have hd_le_n : (P.d : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hnd
  set nR : ℝ := (P.n : ℝ)
  set dR : ℝ := (P.d : ℝ)
  have hd1R : (1 : ℝ) ≤ dR := by
    rcases P.hd with h | h | h | h <;> simp [dR, h]
  have hdenom : 0 < nR + t * (dR - 2) := by
    have : t * (2 - dR) ≤ 1 := by nlinarith
    linarith
  have hnum : 0 < nR - t * (dR - 2) := by nlinarith
  have hcomb :
      nR / (2 * t) + -(nR * (dR - 2)) / (nR + t * (dR - 2)) =
        nR * (nR - t * (dR - 2)) / (2 * t * (nR + t * (dR - 2))) := by
    field_simp [ht0.ne', hdenom.ne']
    ring
  have hpos : 0 < nR * (nR - t * (dR - 2)) / (2 * t * (nR + t * (dR - 2))) :=
    div_pos (mul_pos P.n_pos hnum) (mul_pos (mul_pos two_pos ht0) hdenom)
  linarith

/-- Strict monotonicity of `t ↦ q(t H₁)` on `(0, 1]` in Lemma 3.2 (`ck:algebra`):
if `0 < t₁ < t₂ ≤ 1` and `det H₁ > 0`, `∑ μ_j = 2 - d`, `t μ_j < 1` on `(0, 1]`, then
`q(t₁ H₁) < q(t₂ H₁)`. -/
theorem ck_algebra_t_strictMono (P : RankOneParams) (hn3 : 3 ≤ P.n)
    {detH₁ : ℝ} (hdet : 0 < detH₁)
    {μ : Fin P.n → ℝ} (hsum : ∑ j, μ j = 2 - (P.d : ℝ))
    (hspec : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ j, t * μ j < 1) :
    StrictMonoOn
      (fun t => (t ^ P.n * detH₁).sqrt / ∏ j, (1 - t * μ j))
      (Set.Ioc 0 1) := by
  let g : ℝ → ℝ := fun t =>
    ((P.n : ℝ) / 2) * Real.log t + (1 / 2) * Real.log detH₁ -
      ∑ j, Real.log (1 - t * μ j)
  have hg_deriv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt g ((P.n : ℝ) / (2 * t) + ∑ j, μ j / (1 - t * μ j)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have h1 : HasDerivAt (fun s => ((P.n : ℝ) / 2) * Real.log s)
        (((P.n : ℝ) / 2) * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul _
    have h2 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * Real.log detH₁) 0 t :=
      hasDerivAt_const t _
    have h3 : HasDerivAt (fun s => ∑ j, Real.log (1 - s * μ j))
        (∑ j, -(μ j) / (1 - t * μ j)) t := by
      apply HasDerivAt.fun_sum
      intro j _
      have hj : 0 < 1 - t * μ j := by
        linarith [hspec t ht j]
      have hlin : HasDerivAt (fun s => 1 - s * μ j) (-(μ j)) t := by
        have hmul : HasDerivAt (fun s => s * μ j) (1 * μ j) t :=
          (hasDerivAt_id t).mul_const (μ j)
        have hsub : HasDerivAt (fun s => (1 : ℝ) - s * μ j) (0 - 1 * μ j) t :=
          (hasDerivAt_const t (1 : ℝ)).fun_sub hmul
        simpa using hsub
      have hcomp := (Real.hasDerivAt_log hj.ne').comp t hlin
      have hcomp' : HasDerivAt (fun s => Real.log (1 - s * μ j)) (-(μ j) / (1 - t * μ j)) t := by
        have hd : (1 - t * μ j)⁻¹ * -(μ j) = -(μ j) / (1 - t * μ j) := by ring
        rw [← hd]
        exact hcomp
      exact hcomp'
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    rw [add_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · field_simp [ht0.ne']
    · apply Finset.sum_congr rfl; intro j _; ring
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) :=
    fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Ioc 0 1) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hsub_Icc : Set.Icc t₁ t₂ ⊆ Set.Ioc 0 1 := fun t ht =>
      ⟨lt_of_lt_of_le ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩
    have hsub_Ioo : Set.Ioo t₁ t₂ ⊆ Set.Ioc 0 1 := fun t ht =>
      ⟨lt_trans ht₁.1 ht.1, le_trans ht.2.le ht₂.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt
      (hg_cont.mono hsub_Icc)
      (fun t ht => (hg_deriv t (hsub_Ioo ht)).differentiableAt.differentiableWithinAt)
    have hc' := hsub_Ioo hc
    have hpos : 0 < deriv g c := by
      rw [(hg_deriv c hc').deriv]
      exact ck_algebra_log_deriv_pos P hn3 hc'.1 hc'.2 hsum (fun j => hspec c hc' j)
    have hquot : 0 < (g t₂ - g t₁) / (t₂ - t₁) := by linarith
    have hdiff : 0 < g t₂ - g t₁ := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hquot
    linarith
  intro t₁ ht₁ t₂ ht₂ hlt
  have hexp_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Real.exp (g t) = (t ^ P.n * detH₁).sqrt / ∏ j, (1 - t * μ j) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hprod_pos : ∀ j, 0 < 1 - t * μ j := fun j => by linarith [hspec t ht j]
    simp only [g, Real.exp_sub, Real.exp_add, Real.exp_sum]
    have hprod_eq : (∏ j : Fin P.n, Real.exp (Real.log (1 - t * μ j))) =
        ∏ j : Fin P.n, (1 - t * μ j) := by
      apply Finset.prod_congr rfl; intro j _; exact Real.exp_log (hprod_pos j)
    rw [hprod_eq]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (pow_nonneg ht0.le _) hdet.le,
      ← Real.rpow_natCast t P.n, ← Real.rpow_mul ht0.le,
      Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hdet]
    ring_nf
  dsimp only
  rw [← hexp_eq t₁ ht₁, ← hexp_eq t₂ ht₂]
  exact Real.exp_lt_exp.mpr (hg_mono ht₁ ht₂ hlt)

/-- Weierstrass product lower bound: for `a_i ∈ [0, 1]`, `1 - ∑ a_i ≤ ∏ (1 - a_i)`. -/
theorem weierstrass_prod_sub_ge {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self _ _)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self _ _)
    have hs := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Boundary degeneration bound in Lemma 3.2 (`ck:algebra`):
for `n ≥ 3`, `λ_j ≥ 0`, `∑ λ_j ≤ 1`, `ε = 1 - λ_0 ∈ (0, 1)`,
`(∏ λ_j)^{1/2} / ∏ (1 - λ_j) ≤ ε^{(n-3)/2} / ((n - 1)^{(n-1)/2} (1 - ε))`. -/
theorem ck_algebra_boundary_bound {n : ℕ} (hn3 : 3 ≤ n)
    {lam : Fin n → ℝ} (h0 : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j ≤ 1)
    {i₀ : Fin n} (hε_pos : 0 < 1 - lam i₀) (hε_lt : 1 - lam i₀ < 1) :
    let ε := 1 - lam i₀
    (∏ j, lam j).sqrt / ∏ j, (1 - lam j) ≤
      (ε ^ (n - 3 : ℕ)).sqrt / ((((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt * (1 - ε)) := by
  intro ε
  set s := Finset.univ.erase i₀
  have hcard : s.card = n - 1 := by simp [s]
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by
    have : 0 < n - 1 := by omega
    rw [hcard]; exact_mod_cast this
  have hsum_s : ∑ j ∈ s, lam j ≤ ε := by
    have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₀)
    dsimp [ε, s]; linarith
  have hlam_le_one : ∀ j, lam j ≤ 1 := fun j =>
    le_trans (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j)) hsum
  have hprod_s_nonneg : 0 ≤ ∏ j ∈ s, lam j := Finset.prod_nonneg (fun j _ => h0 j)
  -- AM-GM on s: (∏_{j ∈ s} lam j) ≤ (ε / (n - 1))^(n - 1)
  have hprod_rpow : ∀ (t : Finset (Fin n)) (p : ℝ),
      (∏ j ∈ t, lam j) ^ p = ∏ j ∈ t, lam j ^ p := by
    intro t p
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx,
        Real.mul_rpow (h0 x) (Finset.prod_nonneg (fun j _ => h0 j)), ih]
  have hamgm : ∏ j ∈ s, lam j ≤ (ε / (s.card : ℝ)) ^ s.card := by
    have hw : ∑ j ∈ s, (1 / (s.card : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hcard_pos.ne']
    have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ)) lam
      (fun _ _ => div_nonneg zero_le_one hcard_pos.le) hw (fun j _ => h0 j)
    rw [← hprod_rpow s (1 / (s.card : ℝ)), ← Finset.mul_sum] at hgm
    have hrhs : (1 / (s.card : ℝ)) * ∑ j ∈ s, lam j ≤ ε / (s.card : ℝ) := by
      rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsum_s hcard_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hprod_s_nonneg _) (le_trans hgm hrhs)
      hcard_pos.le
    rw [← Real.rpow_mul hprod_s_nonneg, one_div, inv_mul_cancel₀ hcard_pos.ne',
      Real.rpow_one, Real.rpow_natCast] at hpow
    exact hpow
  -- Numerator bound: √(∏ lam) ≤ √(∏_{j ∈ s} lam) ≤ √(ε^(n-1) / (n-1)^(n-1))
  have hnum : (∏ j, lam j).sqrt ≤ (ε ^ (n - 1 : ℕ)).sqrt / (((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt := by
    have hprod_split : ∏ j, lam j = lam i₀ * ∏ j ∈ s, lam j :=
      (Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i₀)).symm
    have hle1 : ∏ j, lam j ≤ ∏ j ∈ s, lam j := by
      rw [hprod_split]
      exact mul_le_of_le_one_left hprod_s_nonneg (hlam_le_one i₀)
    have hle2 : ∏ j, lam j ≤ ε ^ (n - 1 : ℕ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ) := by
      rw [hcard, div_pow] at hamgm
      exact le_trans hle1 hamgm
    calc (∏ j, lam j).sqrt
        ≤ (ε ^ (n - 1 : ℕ) / ((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt := Real.sqrt_le_sqrt hle2
      _ = (ε ^ (n - 1 : ℕ)).sqrt / (((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt :=
          Real.sqrt_div (pow_nonneg hε_pos.le _) _
  -- Denominator bound: ∏ (1 - lam j) = ε * ∏_{j ∈ s} (1 - lam j) ≥ ε * (1 - ε)
  have hden : ε * (1 - ε) ≤ ∏ j, (1 - lam j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 - lam j) (Finset.mem_univ i₀)]
    have hw := weierstrass_prod_sub_ge s (fun j _ => h0 j) (fun j _ => hlam_le_one j)
    exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
  have hden_pos : 0 < ε * (1 - ε) := mul_pos hε_pos (by linarith)
  have hnm1 : n - 1 = (n - 3) + 2 := by omega
  have hsqrt_pow : (ε ^ (n - 1 : ℕ)).sqrt = ε * (ε ^ (n - 3 : ℕ)).sqrt := by
    rw [hnm1, pow_add, Real.sqrt_mul (pow_nonneg hε_pos.le _), Real.sqrt_sq hε_pos.le, mul_comm]
  have hden_sqrt_pos : 0 < (((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt := by
    apply Real.sqrt_pos.mpr
    apply pow_pos
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  calc (∏ j, lam j).sqrt / ∏ j, (1 - lam j)
      ≤ ((ε ^ (n - 1 : ℕ)).sqrt / (((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt) / (ε * (1 - ε)) :=
        div_le_div₀ (div_nonneg (Real.sqrt_nonneg _) hden_sqrt_pos.le) hnum hden_pos hden
    _ = (ε ^ (n - 3 : ℕ)).sqrt / ((((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt * (1 - ε)) := by
        rw [hsqrt_pow]
        field_simp [hε_pos.ne', hden_sqrt_pos.ne', (show 1 - ε ≠ 0 by linarith)]
        exact mul_div_cancel_left₀ _ hε_pos.ne'

/-- Exact strict gap in dimension `n = 3` (`d = 1, h = 2`) in Lemma 3.2 (`ck:algebra`):
`1 / 2 < (√3 / 2)³ = q₃`. -/
theorem ck_algebra_dim3_gap : (1 / 2 : ℝ) < (Real.sqrt 3 / 2) ^ 3 := by
  have hsq : ((1 / 2 : ℝ)) ^ 2 < ((Real.sqrt 3 / 2) ^ 3) ^ 2 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpow : ((Real.sqrt 3 / 2) ^ 3) ^ 2 = ((Real.sqrt 3) ^ 2) ^ 3 / 64 := by ring
    rw [hpow, h3]
    norm_num
  nlinarith [pow_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num : (0 : ℝ) ≤ 2)) 3]

/-- Boundary degeneration limit for `n ≥ 4` in Lemma 3.2 (`ck:algebra`):
`√(ε^(n - 3)) / (√((n - 1)^(n - 1)) * (1 - ε)) → 0` as `ε → 0⁺`. -/
theorem ck_algebra_dim4_tendsto_zero {n : ℕ} (hn4 : 4 ≤ n) :
    Tendsto
      (fun ε : ℝ => (ε ^ (n - 3 : ℕ)).sqrt / ((((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt * (1 - ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set c : ℝ := (((n - 1 : ℕ) : ℝ) ^ (n - 1 : ℕ)).sqrt
  have hc_pos : 0 < c := by
    apply Real.sqrt_pos.mpr
    apply pow_pos
    exact_mod_cast (by omega : 0 < n - 1)
  have hne : n - 3 ≠ 0 := by omega
  have hcont : ContinuousAt (fun ε : ℝ => (ε ^ (n - 3 : ℕ)).sqrt / (c * (1 - ε))) 0 := by
    refine ContinuousAt.div ?_ ?_ (by simp [hc_pos.ne'])
    · exact (Real.continuous_sqrt.comp (continuous_pow (n - 3))).continuousAt
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [zero_pow hne, Real.sqrt_zero, zero_div] using ht

/-- Markov good-set complement bound shared by Theorem 1.3 (`thm:stab`) and Lemma 17.3 (`cj:conclusion`):
if `∫⁻ x, f x ∂μ ≤ r * r` (`r > 0` in `ENNReal`), then `μ {x | r < f x} ≤ r`. -/
theorem good_set_markov_le {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {f : M → ENNReal} (hf : AEMeasurable f μ) {r : ENNReal}
    (hr0 : r ≠ 0) (hrtop : r ≠ ⊤)
    (hint : ∫⁻ x, f x ∂μ ≤ r * r) :
    μ {x | r < f x} ≤ r := by
  have hmarkov : r * μ {x | r ≤ f x} ≤ ∫⁻ x, f x ∂μ :=
    mul_meas_ge_le_lintegral₀ hf r
  have hsub : μ {x | r < f x} ≤ μ {x | r ≤ f x} :=
    measure_mono (fun _ (hx : r < f _) => le_of_lt hx)
  have hmul : r * μ {x | r < f x} ≤ r * r :=
    le_trans (mul_le_mul_right hsub r) (le_trans hmarkov hint)
  exact (ENNReal.mul_le_mul_iff_right hr0 hrtop).mp hmul

/-- Step 2 of Theorem 1.2 (`thm:extrinsic`): trivial-center conjugacy rigidity.
If `Γ` has trivial center, `S` generates `Γ`, and `κ₁ γ κ₁⁻¹ = κ₂ γ κ₂⁻¹` for all `γ ∈ S`,
then `κ₁ = κ₂`. -/
theorem ck_extrinsic_centerless_rigidity {Γ : Type*} [Group Γ]
    (hcenter : ∀ z : Γ, (∀ g : Γ, g * z = z * g) → z = 1)
    {S : Set Γ} (hgen : Subgroup.closure S = ⊤)
    {κ₁ κ₂ : Γ} (hconj : ∀ γ ∈ S, κ₁ * γ * κ₁⁻¹ = κ₂ * γ * κ₂⁻¹) :
    κ₁ = κ₂ := by
  set z := κ₂⁻¹ * κ₁
  have hz_comm_S : ∀ γ ∈ S, γ * z = z * γ := by
    intro γ hγ
    have h := hconj γ hγ
    have h1 : κ₂⁻¹ * (κ₁ * γ * κ₁⁻¹) * κ₁ = κ₂⁻¹ * (κ₂ * γ * κ₂⁻¹) * κ₁ := by rw [h]
    simpa [z, mul_assoc] using h1.symm
  have hz_all : ∀ g : Γ, g * z = z * g := by
    intro g
    have hg : g ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction hz_comm_S (by simp)
      (fun a b _ _ ha hb => by
        calc a * b * z = a * (b * z) := mul_assoc _ _ _
          _ = a * (z * b) := by rw [hb]
          _ = (a * z) * b := (mul_assoc _ _ _).symm
          _ = (z * a) * b := by rw [ha]
          _ = z * (a * b) := mul_assoc _ _ _)
      (fun a _ ha => by
        have h1 : a⁻¹ * (a * z) * a⁻¹ = a⁻¹ * (z * a) * a⁻¹ := by rw [ha]
        simpa [mul_assoc] using h1.symm) hg
  exact (eq_of_inv_mul_eq_one (hcenter z hz_all)).symm

/-! ### Lemma 3.3 (`ck:equal`) & Lemma 3.4 (`ck:cut`): Jacobian Scaling and Cutoff Lipschitz -/

/-- Exact normalization in Lemma 3.3 (`ck:equal`):
`(h / (2 √n))^n * (2^n * (√n / h)^n) = 1`. -/
theorem ck_equal_scaling_identity (P : RankOneParams) :
    (P.h / (2 * Real.sqrt (P.n : ℝ))) ^ P.n * (2 ^ P.n * P.qOpt) = 1 := by
  unfold RankOneParams.qOpt
  have hn : Real.sqrt (P.n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr P.n_pos).ne'
  have hh : P.h ≠ 0 := P.h_pos.ne'
  rw [← mul_pow, ← mul_pow]
  have h1 : P.h / (2 * Real.sqrt (P.n : ℝ)) * (2 * (Real.sqrt (P.n : ℝ) / P.h)) = 1 := by
    field_simp [hn, hh]
  rw [h1, one_pow]

/-- Sharp Jacobian bound in Lemma 3.3 (`ck:equal`):
if `0 ≤ detA ≤ detH` and `(detH)^{1/2} / detK ≤ q_n`, then
`(h / (2 √n))^n * (2^n * (detA)^{1/2} / detK) ≤ 1`. -/
theorem ck_equal_jacobian_bound (P : RankOneParams) {detA detH detK : ℝ}
    (_hdetA : 0 ≤ detA) (hA_le : detA ≤ detH) (hdetK : 0 < detK)
    (hq : detH.sqrt / detK ≤ P.qOpt) :
    (P.h / (2 * Real.sqrt (P.n : ℝ))) ^ P.n * (2 ^ P.n * detA.sqrt / detK) ≤ 1 := by
  have hscale_nonneg : 0 ≤ (P.h / (2 * Real.sqrt (P.n : ℝ))) ^ P.n :=
    pow_nonneg (div_nonneg P.h_pos.le (mul_nonneg two_pos.le (Real.sqrt_nonneg _))) _
  have hstep : detA.sqrt / detK ≤ P.qOpt :=
    le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hA_le) hdetK.le) hq
  calc (P.h / (2 * Real.sqrt (P.n : ℝ))) ^ P.n * (2 ^ P.n * detA.sqrt / detK)
      = (P.h / (2 * Real.sqrt (P.n : ℝ))) ^ P.n * (2 ^ P.n * (detA.sqrt / detK)) := by ring
    _ ≤ (P.h / (2 * Real.sqrt (P.n : ℝ))) ^ P.n * (2 ^ P.n * P.qOpt) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) hscale_nonneg
    _ = 1 := ck_equal_scaling_identity P

/-- Almost-ODE norm bound in Lemma 3.3 (`ck:equal`):
if `‖e* e v - v‖ ≤ δ₁ ‖v‖`, `‖e v - dotPsi‖ ≤ δ₂ ‖dotPsi‖`,
and `‖h s K⁻¹ s* dotPsi - e (e* dotPsi)‖ ≤ δ₄ ‖dotPsi‖`, then
`‖dotPsi - h s K⁻¹ s* dotPsi‖ ≤ (δ₄ + M * δ₂ + M * δ₁ + δ₂) ‖dotPsi‖`. -/
theorem ck_equal_almost_ode_bound {H : Type*} [SeminormedAddCommGroup H]
    {dotPsi ev ees_dotPsi hsk_dotPsi : H}
    {M δ₁ δ₂ δ₄ r : ℝ}
    (h1 : ‖hsk_dotPsi - ees_dotPsi‖ ≤ δ₄ * r)
    (h2 : ‖ees_dotPsi - ev‖ ≤ (M * δ₂ + M * δ₁) * r)
    (h3 : ‖ev - dotPsi‖ ≤ δ₂ * r) :
    ‖dotPsi - hsk_dotPsi‖ ≤ (δ₄ + M * δ₂ + M * δ₁ + δ₂) * r := by
  have htri : ‖dotPsi - hsk_dotPsi‖ ≤
      ‖dotPsi - ev‖ + ‖ev - ees_dotPsi‖ + ‖ees_dotPsi - hsk_dotPsi‖ := by
    calc ‖dotPsi - hsk_dotPsi‖
        = ‖(dotPsi - ev) + ((ev - ees_dotPsi) + (ees_dotPsi - hsk_dotPsi))‖ := by abel_nf
      _ ≤ ‖dotPsi - ev‖ + ‖(ev - ees_dotPsi) + (ees_dotPsi - hsk_dotPsi)‖ := norm_add_le _ _
      _ ≤ ‖dotPsi - ev‖ + (‖ev - ees_dotPsi‖ + ‖ees_dotPsi - hsk_dotPsi‖) := by
          linarith [norm_add_le (ev - ees_dotPsi) (ees_dotPsi - hsk_dotPsi)]
      _ = ‖dotPsi - ev‖ + ‖ev - ees_dotPsi‖ + ‖ees_dotPsi - hsk_dotPsi‖ := by ring
  rw [norm_sub_rev dotPsi ev, norm_sub_rev ev ees_dotPsi, norm_sub_rev ees_dotPsi hsk_dotPsi] at htri
  linarith

/-- Uniform derivative bound in Lemma 3.4 (`ck:cut`):
where `ε(ψ) ≥ 1/8`, `|dF(dotψ)| ≤ 2 / ε ≤ 16`, so the covariant derivative of `H(v, v)` is
bounded by `2 + 2 * 2 * (2 / ε) ≤ 66`. -/
theorem ck_cut_lipschitz_bound {ε : ℝ} (hε : (1 / 8 : ℝ) ≤ ε) :
    2 + 4 * (2 / ε) ≤ 66 := by
  have hpos : 0 < ε := by linarith
  have hdiv : 2 / ε ≤ 16 := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

/-! ### Proposition 4.1 Step 5, Theorem 1.3 (`thm:stab`), Theorem 1.1 Step 3, Theorem 1.2 Step 4 -/

/-- Cauchy–Schwarz vanishing criterion used in Proposition 4.1 Step 5 (`ck:inner`),
Proposition 7.1 Step 4 (`cm:thick`), and Proposition 14.2 (`cn:orthogonal`):
if for every `τ > 0`, eventually `|a_i| ≤ √τ + √τ`, then `a_i → 0`. -/
theorem cauchy_schwarz_vanish {a : ℕ → ℝ}
    (h : ∀ τ > 0, ∀ᶠ i in atTop, |a i| ≤ Real.sqrt τ + Real.sqrt τ) :
    Tendsto a atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set τ := (ε / 4) ^ 2
  have hτ : 0 < τ := sq_pos_of_pos (by linarith)
  have hsqrt : Real.sqrt τ = ε / 4 := Real.sqrt_sq (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h τ hτ)
  refine ⟨N, fun i hi => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hi' := hN i hi
  linarith

/-- Triangle-inequality `4τ` step shared by Theorem 1.3 (`thm:stab`) and Lemma 17.3 (`cj:conclusion`):
if `x, x' ∈ G` possess a pivot `z` with `d(z, x') ≤ τ`, `|d₁(x, z) - d(x, z)| ≤ τ`, and
`|d₁(z, x') - d(z, x')| ≤ τ`, then `|d₁(x, x') - d(x, x')| ≤ 4 τ`. -/
theorem good_set_4tau_triangle {X : Type*}
    {d d₁ : X → X → ℝ}
    (hd_symm : ∀ a b, d a b = d b a)
    (hd_tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hd₁_symm : ∀ a b, d₁ a b = d₁ b a)
    (hd₁_tri : ∀ a b c, d₁ a c ≤ d₁ a b + d₁ b c)
    {x x' z : X} {τ : ℝ}
    (hzx' : d z x' ≤ τ)
    (hxz : |d₁ x z - d x z| ≤ τ)
    (hzx'₁ : |d₁ z x' - d z x'| ≤ τ) :
    |d₁ x x' - d x x'| ≤ 4 * τ := by
  have h1 := abs_le.mp hxz
  have h2 := abs_le.mp hzx'₁
  have hupper : d₁ x x' - d x x' ≤ 4 * τ := by
    have t1 : d₁ x x' ≤ d₁ x z + d₁ z x' := hd₁_tri x z x'
    have t2 : d x z ≤ d x x' + d x' z := hd_tri x x' z
    rw [hd_symm x' z] at t2
    linarith
  have hlower : -(4 * τ) ≤ d₁ x x' - d x x' := by
    have t1 : d₁ x z ≤ d₁ x x' + d₁ x' z := hd₁_tri x x' z
    rw [hd₁_symm x' z] at t1
    have t2 : d x x' ≤ d x z + d z x' := hd_tri x z x'
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Existence of a good pivot `z ∈ B(x', τ)` when `μ(B(x', τ)) > 2 √ω` and the bad sets for `x`
and `x'` each have measure `≤ √ω` (used in `thm:stab` and `cj:conclusion`). -/
theorem exists_good_pivot {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {ball badX badX' : Set M} {ω : ENNReal}
    (hball : 2 * ω < μ ball)
    (hbx : μ badX ≤ ω) (hbx' : μ badX' ≤ ω) :
    ∃ z ∈ ball, z ∉ badX ∧ z ∉ badX' := by
  by_contra h
  push Not at h
  have hsub : ball ⊆ badX ∪ badX' := by
    intro z hz
    by_cases h1 : z ∈ badX
    · exact Or.inl h1
    · exact Or.inr (h z hz h1)
  have hle : μ ball ≤ 2 * ω := by
    calc μ ball ≤ μ (badX ∪ badX') := measure_mono hsub
      _ ≤ μ badX + μ badX' := measure_union_le _ _
      _ ≤ ω + ω := add_le_add hbx hbx'
      _ = 2 * ω := (two_mul ω).symm
  exact not_lt.mpr hle hball

/-- Step 3 of Theorem 1.1 (`thm:unique`):
if `d_∞(z, z') = lim d_i(u_i, u_i')`, `d_P(F(u_i), F(u_i')) → d_P(Θ(z), Θ(z'))`, and
`|d_i(u_i, u_i') - d_P(F(u_i), F(u_i'))| ≤ ε_i → 0`, then `d_∞(z, z') = d_P(Θ(z), Θ(z'))`. -/
theorem ck_unique_isometry_limit {dInf dP : ℝ} {dSeq dPSeq epsSeq : ℕ → ℝ}
    (h1 : Tendsto dSeq atTop (nhds dInf))
    (h2 : Tendsto dPSeq atTop (nhds dP))
    (h3 : Tendsto epsSeq atTop (nhds 0))
    (hclose : ∀ i, |dSeq i - dPSeq i| ≤ epsSeq i) :
    dInf = dP := by
  have hdiff : Tendsto (fun i => dSeq i - dPSeq i) atTop (nhds (dInf - dP)) := h1.sub h2
  have hzero : Tendsto (fun i => dSeq i - dPSeq i) atTop (nhds 0) :=
    squeeze_zero_norm hclose h3
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

/-- Step 4 of Theorem 1.2 (`thm:extrinsic`) and Theorem 1.5 (`thm:rigid`):
if `⟨f z, f z'⟩ = ⟨P z, P z'⟩` for all `z, z'`, then any finite linear combination preserves
squared norm: `‖∑ c_j f(z_j)‖² = ‖∑ c_j P(z_j)‖²`. -/
theorem ck_extrinsic_linear_span_isometry
    {ι : Type*} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {Z : Type*} (f : Z → H₁) (P : Z → H₂)
    (hinner : ∀ z z', inner ℝ (f z) (f z') = inner ℝ (P z) (P z'))
    (s : Finset ι) (c : ι → ℝ) (z : ι → Z) :
    ‖∑ i ∈ s, c i • f (z i)‖ ^ 2 = ‖∑ i ∈ s, c i • P (z i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hinner]

end SphericalPlateau.PartICore
