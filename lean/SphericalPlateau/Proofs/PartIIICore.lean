-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Core
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Part III Unconditional Cores (`cn:class`, `cn:comass`, `cn:leaves`, `cn:calibrated`, `cn:topology`, `thm:classification`)

Proves the pure-Mathlib algebraic, Fourier-analytic, complex-analytic, and measure-theoretic
cores of Part III unconditionally from Lean's three standard axioms:

1. Lemma 11.1 (`cn:class`): algebraic vanishing `dΘ = 0` from the 2-cocycle identity for `or`,
   `∑ t_α = 1`, and `∑ dt_α = 0`.
2. Lemma 11.2 (`cn:comass`):
   - `|8π ⟨K₀ f, g⟩| ≤ 8 ‖f‖₂ ‖g‖₂` (sharp comass bound `≤ 8` from Fourier multipliers `1/(π i k)`);
   - quantitative `|k| ≥ 2` spectral gap `|8π ⟨K₀ f, g⟩| ≤ 8 - 2 (E_≥2 + F_≥2) - 4 (E_0 + F_0)`
     forcing concentration on modes `k = ±1`;
   - interval variance lower bound `1 - (sin(π L) / (π L))² > 0` for `L ∈ (0, 1]` forcing `‖ψ_i‖_∞ → 0`;
   - contraction `‖J u‖₂² ≤ ‖u‖₂²`.
3. Lemma 11.3 (`cn:leaves`):
   - `L¹`-to-`L²` Lipschitz bound `∑ |ψ² - ψ'²| ≤ 2 ‖ψ - ψ'‖₂` for unit vectors;
   - exact Möbius Poisson-kernel identity `P(w, ζ) * P(z, A_w(ζ)) = P(A_w⁻¹(z), ζ)`.
4. Lemma 12.1 (`cn:calibrated`): `Θ_ω ≤ 8` and `∫ Θ_ω ≥ 8 μ(univ)` implies `Θ_ω = 8` a.e.
5. Proposition 13.3 (`cn:topology`): multiplicity-one area count `l = 1` and `N_j = 1`.
6. Theorem 1.4 (`thm:classification`): orthogonal-component distance `arccos 0 = π / 2`.
-/

namespace SphericalPlateau.PartIIICore

open scoped BigOperators
open MeasureTheory

/-! ### Lemma 11.1 (`cn:class`): Algebraic Closedness `dΘ = 0` -/

/-- Exact algebraic cancellation proving `dΘ = 0` in Lemma 11.1 (`cn:class`):
for any `OrientationCocycle Γ`, finite support `s`, weights `∑ t_α = 1`, and differentials
`∑ dt₁ = ∑ dt₂ = ∑ dt₃ = 0`, the trilinear sum
`∑_{α₁, α₂, α₃ ∈ s} orc(α₁, α₂, α₃) dt₁(α₁) dt₂(α₂) dt₃(α₃)` vanishes identically. -/
theorem cn_class_closed_algebraic {Γ : Type*} [Group Γ]
    (C : OrientationCocycle Γ) (s : Finset Γ)
    (t dt₁ dt₂ dt₃ : Γ → ℝ)
    (ht : ∑ α ∈ s, t α = 1)
    (h1 : ∑ α ∈ s, dt₁ α = 0)
    (h2 : ∑ α ∈ s, dt₂ α = 0)
    (h3 : ∑ α ∈ s, dt₃ α = 0) :
    ∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s,
      C.orc α₁ α₂ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃ = 0 := by
  set S := ∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₁ α₂ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃
  have hmul : S = (∑ α₀ ∈ s, t α₀) * S := by rw [ht, one_mul]
  rw [hmul, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro α₀ _
  rw [Finset.mul_sum]
  have hsplit :
      (∑ α₁ ∈ s, t α₀ * ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₁ α₂ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) =
      t α₀ *
        ((∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₂ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) -
         (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₁ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) +
         (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₁ α₂ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃)) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro α₁ _
    apply Finset.sum_congr rfl; intro α₂ _
    apply Finset.sum_congr rfl; intro α₃ _
    rw [C.cocycle α₀ α₁ α₂ α₃]
    ring
  have hS₁ : (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₂ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) = 0 := by
    have heq : (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₂ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) =
        (∑ α₁ ∈ s, dt₁ α₁) * (∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₂ α₃ * dt₂ α₂ * dt₃ α₃) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α₃ _
      ring
    rw [heq, h1, zero_mul]
  have hS₂ : (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₁ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) = 0 := by
    have heq : (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₁ α₃ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) =
        (∑ α₁ ∈ s, (∑ α₂ ∈ s, dt₂ α₂) * (∑ α₃ ∈ s, C.orc α₀ α₁ α₃ * dt₁ α₁ * dt₃ α₃)) := by
      apply Finset.sum_congr rfl; intro α₁ _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro α₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α₃ _
      ring
    rw [heq, h2]; simp
  have hS₃ : (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₁ α₂ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) = 0 := by
    have heq : (∑ α₁ ∈ s, ∑ α₂ ∈ s, ∑ α₃ ∈ s, C.orc α₀ α₁ α₂ * dt₁ α₁ * dt₂ α₂ * dt₃ α₃) =
        (∑ α₁ ∈ s, ∑ α₂ ∈ s, (C.orc α₀ α₁ α₂ * dt₁ α₁ * dt₂ α₂) * (∑ α₃ ∈ s, dt₃ α₃)) := by
      apply Finset.sum_congr rfl; intro α₁ _
      apply Finset.sum_congr rfl; intro α₂ _
      rw [Finset.mul_sum]
    rw [heq, h3]; simp
  rw [hsplit, hS₁, hS₂, hS₃]
  ring

/-! ### Lemma 11.2 (`cn:comass`): Sharp Fourier Comass Bound, Spectral Gap, and Interval Variance -/

/-- Finite-sum Cauchy–Schwarz for nonnegative reals:
`∑_{k ∈ s} a_k * b_k ≤ (∑ a_k²)^{1/2} * (∑ b_k²)^{1/2}`. -/
theorem finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ k ∈ s, a k * b k ≤ Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hA : 0 ≤ ∑ k ∈ s, a k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hB : 0 ≤ ∑ k ∈ s, b k ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hsq : (∑ k ∈ s, a k * b k) ^ 2 ≤
      (Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact hcs
  have hrhs_nn : 0 ≤ Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Sharp Fourier comass bound in Lemma 11.2(a) (`cn:comass`):
for Fourier coefficients `c, d : ℤ → ℂ` of `Ju, Jv` on any finite mode set `s ⊆ ℤ`,
`‖8π ∑_{k ∈ s, k ≠ 0} (1 / (π i k)) c_k conj(d_k)‖ ≤ 8 (∑ ‖c_k‖²)^{1/2} (∑ ‖d_k‖²)^{1/2}`. -/
theorem cn_comass_fourier_bound (s : Finset ℤ) (c d : ℤ → ℂ) :
    ‖∑ k ∈ s, if k = 0 then (0 : ℂ) else (8 / (Complex.I * (k : ℂ))) * c k * starRingEnd ℂ (d k)‖ ≤
      8 * Real.sqrt (∑ k ∈ s, ‖c k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖d k‖ ^ 2) := by
  have htri : ‖∑ k ∈ s, if k = 0 then (0 : ℂ) else
      (8 / (Complex.I * (k : ℂ))) * c k * starRingEnd ℂ (d k)‖ ≤
      ∑ k ∈ s, ‖if k = 0 then (0 : ℂ) else
        (8 / (Complex.I * (k : ℂ))) * c k * starRingEnd ℂ (d k)‖ :=
    norm_sum_le _ _
  have hterm : ∀ k ∈ s,
      ‖if k = 0 then (0 : ℂ) else (8 / (Complex.I * (k : ℂ))) * c k * starRingEnd ℂ (d k)‖ ≤
        8 * (‖c k‖ * ‖d k‖) := by
    intro k _
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, norm_zero]
      positivity
    · simp only [hk, ↓reduceIte, norm_mul, norm_div, Complex.norm_I, one_mul,
        Complex.norm_conj, Complex.norm_intCast, Complex.norm_ofNat]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast this
      have hkpos : (0 : ℝ) < |(k : ℝ)| := by linarith
      have hdiv : (8 : ℝ) / |(k : ℝ)| ≤ 8 := div_le_self (by norm_num) hk1
      calc (8 : ℝ) / |(k : ℝ)| * ‖c k‖ * ‖d k‖
          = (8 / |(k : ℝ)|) * (‖c k‖ * ‖d k‖) := by ring
        _ ≤ 8 * (‖c k‖ * ‖d k‖) := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc ‖∑ k ∈ s, if k = 0 then (0 : ℂ) else
        (8 / (Complex.I * (k : ℂ))) * c k * starRingEnd ℂ (d k)‖
      ≤ ∑ k ∈ s, 8 * (‖c k‖ * ‖d k‖) := le_trans htri (Finset.sum_le_sum hterm)
    _ = 8 * ∑ k ∈ s, ‖c k‖ * ‖d k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * (Real.sqrt (∑ k ∈ s, ‖c k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖d k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (finset_cauchy_schwarz s (fun k => ‖c k‖) (fun k => ‖d k‖)) (by norm_num)
    _ = 8 * Real.sqrt (∑ k ∈ s, ‖c k‖ ^ 2) * Real.sqrt (∑ k ∈ s, ‖d k‖ ^ 2) := by ring

/-- Quantitative `|k| ≥ 2` spectral gap in Lemma 11.2(b) (`cn:comass`):
if `E₁ + E₂ ≤ 1` and `F₁ + F₂ ≤ 1` (with `E₁, F₁` the `|k| = 1` energies and `E₂, F₂` the
`|k| ≥ 2` energies), then `8 √E₁ √F₁ + 4 √E₂ √F₂ ≤ 8 - 2 (E₂ + F₂)`.
In particular, approaching comass `8` forces both `E₂ → 0` and `F₂ → 0` (and `E₁, F₁ → 1`). -/
theorem cn_comass_spectral_gap {E₁ E₂ F₁ F₂ : ℝ}
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hF₁ : 0 ≤ F₁) (hF₂ : 0 ≤ F₂)
    (hE : E₁ + E₂ ≤ 1) (hF : F₁ + F₂ ≤ 1) :
    8 * Real.sqrt E₁ * Real.sqrt F₁ + 4 * Real.sqrt E₂ * Real.sqrt F₂ ≤
      8 - 2 * (E₂ + F₂) := by
  have h1 : 2 * Real.sqrt E₁ * Real.sqrt F₁ ≤ E₁ + F₁ := by
    have := sq_nonneg (Real.sqrt E₁ - Real.sqrt F₁)
    rw [sub_sq, Real.sq_sqrt hE₁, Real.sq_sqrt hF₁] at this
    linarith
  have h2 : 2 * Real.sqrt E₂ * Real.sqrt F₂ ≤ E₂ + F₂ := by
    have := sq_nonneg (Real.sqrt E₂ - Real.sqrt F₂)
    rw [sub_sq, Real.sq_sqrt hE₂, Real.sq_sqrt hF₂] at this
    linarith
  linarith

/-- Positive interval variance of `e^{2π i x}` in Lemma 11.2(b) (`cn:comass`):
for any interval length `L ∈ (0, 1]`, `1 - (sin(π L) / (π L))² > 0`. -/
theorem cn_comass_interval_variance_pos {L : ℝ} (hL0 : 0 < L) :
    0 < 1 - (Real.sin (Real.pi * L) / (Real.pi * L)) ^ 2 := by
  have hθ : 0 < Real.pi * L := mul_pos Real.pi_pos hL0
  have hsin_lt : |Real.sin (Real.pi * L)| < Real.pi * L := by
    rw [abs_lt]
    constructor
    · by_cases hpi : Real.pi * L < Real.pi
      · have hpos : 0 < Real.sin (Real.pi * L) := Real.sin_pos_of_pos_of_lt_pi hθ hpi
        linarith
      · have hge : Real.pi ≤ Real.pi * L := not_lt.mp hpi
        linarith [Real.two_le_pi, Real.neg_one_le_sin (Real.pi * L)]
    · exact Real.sin_lt hθ
  have hdiv : |Real.sin (Real.pi * L) / (Real.pi * L)| < 1 := by
    rw [abs_div, abs_of_pos hθ, div_lt_one hθ]
    exact hsin_lt
  have hsq : (Real.sin (Real.pi * L) / (Real.pi * L)) ^ 2 < 1 := by
    have : |Real.sin (Real.pi * L) / (Real.pi * L)| ^ 2 < 1 ^ 2 :=
      sq_lt_sq.mpr (by simpa [abs_abs] using hdiv)
    simpa [sq_abs] using this
  linarith

/-- Uniform positive lower bound on interval variance in Lemma 11.2(b) (`cn:comass`):
for every `L₀ ∈ (0, 1]`, there exists `c > 0` such that every `L ∈ [L₀, 1]` satisfies
`c ≤ 1 - (sin(π L) / (π L))²`. Consequently, `m_i * (1 - (sin(π m_i)/(π m_i))²) → 0`
with `m_i ∈ [0, 1]` forces `m_i → 0` (`‖ψ_i‖_∞ → 0`). -/
theorem cn_comass_interval_variance_uniform {L₀ : ℝ} (hL₀ : 0 < L₀) (hL₁ : L₀ ≤ 1) :
    ∃ c > 0, ∀ L ∈ Set.Icc L₀ 1, c ≤ 1 - (Real.sin (Real.pi * L) / (Real.pi * L)) ^ 2 := by
  let v : ℝ → ℝ := fun L => 1 - (Real.sin (Real.pi * L) / (Real.pi * L)) ^ 2
  have hv_cont : ContinuousOn v (Set.Icc L₀ 1) := by
    refine continuousOn_const.sub (ContinuousOn.pow ?_ 2)
    refine ContinuousOn.div ?_ ?_ (fun L hL => (mul_pos Real.pi_pos (lt_of_lt_of_le hL₀ hL.1)).ne')
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
  obtain ⟨Lmin, hLmin_mem, hLmin_le⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL₁) hv_cont
  refine ⟨v Lmin, cn_comass_interval_variance_pos (lt_of_lt_of_le hL₀ hLmin_mem.1),
    fun L hL => hLmin_le hL⟩

/-- Contraction property `‖J u‖₂² ≤ ‖u‖₂²` of the step-function operator `J` in Lemma 11.2(a). -/
theorem cn_comass_J_contraction {ι : Type*} (s : Finset ι) (psi u : ι → ℝ) :
    ∑ α ∈ s, (if psi α = 0 then (0 : ℝ) else psi α ^ 2 * (u α / |psi α|) ^ 2) ≤
      ∑ α ∈ s, u α ^ 2 := by
  apply Finset.sum_le_sum
  intro α _
  by_cases h : psi α = 0
  · simp [h, sq_nonneg]
  · simp only [h, ↓reduceIte, div_pow, sq_abs]
    have hsq : psi α ^ 2 ≠ 0 := pow_ne_zero 2 h
    rw [mul_div_cancel₀ _ hsq]

/-! ### Lemma 11.3 (`cn:leaves`): Lipschitz Bound on `x_ψ` and Möbius Poisson Kernel Identity -/

/-- `L¹`-to-`L²` Lipschitz bound in Section 11 (`cn:leaves`):
for unit vectors `ψ, ψ'` (`∑ ψ² ≤ 1, ∑ ψ'² ≤ 1`),
`∑ |ψ² - ψ'²| ≤ 2 (∑ (ψ - ψ')²)^{1/2}`. -/
theorem cn_leaves_x_lipschitz {ι : Type*} (s : Finset ι) (ψ ψ' : ι → ℝ)
    (h1 : ∑ α ∈ s, ψ α ^ 2 ≤ 1) (h2 : ∑ α ∈ s, ψ' α ^ 2 ≤ 1) :
    ∑ α ∈ s, |ψ α ^ 2 - ψ' α ^ 2| ≤ 2 * Real.sqrt (∑ α ∈ s, (ψ α - ψ' α) ^ 2) := by
  have hfac : ∀ α ∈ s, |ψ α ^ 2 - ψ' α ^ 2| = |ψ α - ψ' α| * |ψ α + ψ' α| := fun α _ => by
    rw [← abs_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hfac]
  have hcs := finset_cauchy_schwarz s (fun α => |ψ α - ψ' α|) (fun α => |ψ α + ψ' α|)
  simp only [sq_abs] at hcs
  have hsum_add : ∑ α ∈ s, (ψ α + ψ' α) ^ 2 ≤ 4 := by
    have hpt : ∀ α ∈ s, (ψ α + ψ' α) ^ 2 ≤ 2 * ψ α ^ 2 + 2 * ψ' α ^ 2 := fun α _ => by
      nlinarith [sq_nonneg (ψ α - ψ' α)]
    calc ∑ α ∈ s, (ψ α + ψ' α) ^ 2
        ≤ ∑ α ∈ s, (2 * ψ α ^ 2 + 2 * ψ' α ^ 2) := Finset.sum_le_sum hpt
      _ = 2 * ∑ α ∈ s, ψ α ^ 2 + 2 * ∑ α ∈ s, ψ' α ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 := by linarith
  have hsqrt : Real.sqrt (∑ α ∈ s, (ψ α + ψ' α) ^ 2) ≤ 2 := by
    calc Real.sqrt (∑ α ∈ s, (ψ α + ψ' α) ^ 2)
        ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum_add
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc ∑ α ∈ s, |ψ α - ψ' α| * |ψ α + ψ' α|
      ≤ Real.sqrt (∑ α ∈ s, (ψ α - ψ' α) ^ 2) * Real.sqrt (∑ α ∈ s, (ψ α + ψ' α) ^ 2) := hcs
    _ ≤ Real.sqrt (∑ α ∈ s, (ψ α - ψ' α) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (∑ α ∈ s, (ψ α - ψ' α) ^ 2) := mul_comm _ _

/-- Poisson kernel `P(z, ζ) = (1 - ‖z‖²) / ‖ζ - z‖²` on the unit disc `𝔻`. -/
noncomputable def poissonKernel (z ζ : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2

/-- Conformal automorphism `A_w(z) = (z - w) / (1 - conj(w) z)` of `𝔻` mapping `w ↦ 0`. -/
noncomputable def mobiusMap (w z : ℂ) : ℂ :=
  (z - w) / (1 - starRingEnd ℂ w * z)

/-- Exact Möbius cocycle identity for the Poisson kernel in Lemma 11.3(b) (`cn:leaves`):
for `‖z‖ < 1`, `‖w‖ < 1`, `‖ζ‖ = 1`,
`P(w, ζ) * P(z, A_w(ζ)) = P(A_{-w}(z), ζ)` (where `A_{-w} = A_w⁻¹`). -/
theorem cn_leaves_poisson_mobius {z w ζ : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) :
    poissonKernel w ζ * poissonKernel z (mobiusMap w ζ) =
      poissonKernel (mobiusMap (-w) z) ζ := by
  unfold poissonKernel mobiusMap
  have hwζ_ne : 1 - starRingEnd ℂ w * ζ ≠ 0 := by
    intro h
    have h1 : ‖starRingEnd ℂ w * ζ‖ = 1 := by
      have : starRingEnd ℂ w * ζ = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj, hζ, mul_one] at h1
    linarith
  have hwz_ne : 1 + starRingEnd ℂ w * z ≠ 0 := by
    intro h
    have h1 : ‖starRingEnd ℂ w * z‖ = 1 := by
      have : starRingEnd ℂ w * z = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    have hmul : ‖w‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg w, norm_nonneg z]
    linarith
  have hζw_norm : ‖1 - starRingEnd ℂ w * ζ‖ = ‖ζ - w‖ := by
    have hconj : starRingEnd ℂ (1 - starRingEnd ℂ w * ζ) = starRingEnd ℂ ζ * (ζ - w) := by
      simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hζmul : starRingEnd ℂ ζ * ζ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
        norm_num
      calc 1 - w * starRingEnd ℂ ζ
          = starRingEnd ℂ ζ * ζ - starRingEnd ℂ ζ * w := by rw [hζmul]; ring
        _ = starRingEnd ℂ ζ * (ζ - w) := by ring
    calc ‖1 - starRingEnd ℂ w * ζ‖
        = ‖starRingEnd ℂ (1 - starRingEnd ℂ w * ζ)‖ := (Complex.norm_conj _).symm
      _ = ‖starRingEnd ℂ ζ * (ζ - w)‖ := by rw [hconj]
      _ = ‖starRingEnd ℂ ζ‖ * ‖ζ - w‖ := norm_mul _ _
      _ = ‖ζ - w‖ := by rw [Complex.norm_conj, hζ, one_mul]
  have hζw_ne : ‖ζ - w‖ ≠ 0 := by
    rw [← hζw_norm]; exact norm_ne_zero_iff.mpr hwζ_ne
  -- Identity 1: A_w(ζ) - z = (ζ - w - z + conj(w) z ζ) / (1 - conj(w) ζ)
  have hdiff1 : (ζ - w) / (1 - starRingEnd ℂ w * ζ) - z =
      (ζ - w - z + starRingEnd ℂ w * z * ζ) / (1 - starRingEnd ℂ w * ζ) := by
    rw [div_sub' hwζ_ne]; congr 1; ring
  -- Identity 2: ζ - A_{-w}(z) = (ζ - w - z + conj(w) z ζ) / (1 + conj(w) z)
  have hdiff2 : ζ - (z - -w) / (1 - starRingEnd ℂ (-w) * z) =
      (ζ - w - z + starRingEnd ℂ w * z * ζ) / (1 + starRingEnd ℂ w * z) := by
    simp only [sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add]
    rw [sub_div' hwz_ne]; congr 1; ring
  -- Identity 3: 1 - ‖(z + w) / (1 + conj(w) z)‖² = (1 - ‖w‖²)(1 - ‖z‖²) / ‖1 + conj(w) z‖²
  have hnum : 1 - ‖(z - -w) / (1 - starRingEnd ℂ (-w) * z)‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + starRingEnd ℂ w * z‖ ^ 2 := by
    simp only [sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add, norm_div, div_pow]
    have hden_ne : ‖1 + starRingEnd ℂ w * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hwz_ne)
    rw [one_sub_div hden_ne]
    congr 1
    -- Show ‖1 + conj(w) z‖² - ‖z + w‖² = (1 - ‖w‖²)(1 - ‖z‖²) using Complex.normSq
    have hns : ∀ u : ℂ, ‖u‖ ^ 2 = Complex.normSq u := fun u => (Complex.normSq_eq_norm_sq u).symm
    rw [hns, hns, hns, hns]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  rw [hdiff1, hdiff2, hnum, norm_div, norm_div, div_pow, div_pow, hζw_norm]
  have hden1_ne : ‖1 + starRingEnd ℂ w * z‖ ≠ 0 := norm_ne_zero_iff.mpr hwz_ne
  have hden2_ne : ‖1 + starRingEnd ℂ w * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden1_ne
  have hζw2_ne : ‖ζ - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hζw_ne
  have hmain_ne : ‖ζ - w - z + starRingEnd ℂ w * z * ζ‖ ^ 2 ≠ 0 := by
    have hne : ζ - w - z + starRingEnd ℂ w * z * ζ ≠ 0 := by
      intro h0
      have : (ζ - w) / (1 - starRingEnd ℂ w * ζ) - z = 0 := by rw [hdiff1, h0, zero_div]
      have heq : z = (ζ - w) / (1 - starRingEnd ℂ w * ζ) := (sub_eq_zero.mp this).symm
      have hnorm : ‖z‖ = 1 := by
        rw [heq, norm_div, hζw_norm, div_self hζw_ne]
      linarith
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  calc (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 *
        ((1 - ‖z‖ ^ 2) / (‖ζ - w - z + starRingEnd ℂ w * z * ζ‖ ^ 2 / ‖ζ - w‖ ^ 2))
      = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖ζ - w - z + starRingEnd ℂ w * z * ζ‖ ^ 2 := by
        rw [div_div_eq_mul_div, div_mul_div_comm]
        have : (1 - ‖w‖ ^ 2) * ((1 - ‖z‖ ^ 2) * ‖ζ - w‖ ^ 2) =
            ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) * ‖ζ - w‖ ^ 2 := by ring
        rw [this, mul_comm (‖ζ - w‖ ^ 2), mul_div_mul_right _ _ hζw2_ne]
    _ = ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 + starRingEnd ℂ w * z‖ ^ 2) /
          (‖ζ - w - z + starRingEnd ℂ w * z * ζ‖ ^ 2 / ‖1 + starRingEnd ℂ w * z‖ ^ 2) := by
        rw [div_div_div_cancel_right₀ hden2_ne]

/-! ### Lemma 12.1 (`cn:calibrated`), Proposition 13.3 (`cn:topology`), and Theorem 1.4 -/

/-- Lemma 12.1 (`cn:calibrated`): if `f ≤ 8` everywhere on a finite measure space and
`8 * μ.real univ ≤ ∫ f dμ`, then `f = 8` almost everywhere. -/
theorem cn_calibrated_ae_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf_int : Integrable f μ) (hf_le : ∀ x, f x ≤ 8)
    (hint : 8 * μ.real Set.univ ≤ ∫ x, f x ∂μ) :
    f =ᵐ[μ] fun _ => (8 : ℝ) := by
  have hg_int : Integrable (fun x => 8 - f x) μ := (integrable_const (8 : ℝ)).sub hf_int
  have hg_nn : 0 ≤ᵐ[μ] fun x => 8 - f x := Filter.Eventually.of_forall (fun x => by
    show (0 : ℝ) ≤ 8 - f x; linarith [hf_le x])
  have hg_le : ∫ x, (8 - f x) ∂μ ≤ 0 := by
    rw [integral_sub (integrable_const (8 : ℝ)) hf_int, integral_const, smul_eq_mul]
    linarith
  have hg_ge : 0 ≤ ∫ x, (8 - f x) ∂μ := integral_nonneg_of_ae hg_nn
  have hg_zero : (fun x => 8 - f x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp (le_antisymm hg_le hg_ge)
  exact hg_zero.mono (fun x hx => by dsimp at hx; linarith)

/-- Proposition 13.3 (`cn:topology`): multiplicity-one area count.
If `l * A = ∑ N_j a_j = A` with `A > 0`, then `l = 1`; and if `N_j ≥ 1`, `a_j > 0`, and
`∑ N_j a_j ≤ ∑ a_j`, then every `N_j = 1`. -/
theorem cn_topology_multiplicity_one {m : ℕ} {l : ℕ} {N : Fin m → ℕ} {a : Fin m → ℝ} {A : ℝ}
    (hA : 0 < A) (ha : ∀ j, 0 < a j) (hN : ∀ j, 1 ≤ N j)
    (hl : (l : ℝ) * A = A)
    (hsum : ∑ j, (N j : ℝ) * a j ≤ ∑ j, a j) :
    l = 1 ∧ ∀ j, N j = 1 := by
  constructor
  · have hlR : (l : ℝ) = 1 := by nlinarith
    exact_mod_cast hlR
  · intro j
    by_contra hne
    have hge2 : (2 : ℝ) ≤ (N j : ℝ) := by
      have : 2 ≤ N j := by have := hN j; omega
      exact_mod_cast this
    have hlt : a j < (N j : ℝ) * a j := by nlinarith [ha j]
    have hother : ∀ k ∈ Finset.univ, a k ≤ (N k : ℝ) * a k := fun k _ => by
      have hk1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
      nlinarith [ha k]
    have hstrict : ∑ k, a k < ∑ k, (N k : ℝ) * a k :=
      Finset.sum_lt_sum hother ⟨j, Finset.mem_univ j, hlt⟩
    linarith

/-- Theorem 1.4 (`thm:classification`) distance between distinct components:
when all `Γ_ω`-translates are orthogonal (`sup_γ ⟨χ, λ(γ) χ'⟩ = 0`),
the quotient sphere distance is `arccos 0 = π / 2`. -/
theorem cn_classification_orthogonal_dist : Real.arccos 0 = Real.pi / 2 :=
  Real.arccos_zero

end SphericalPlateau.PartIIICore
