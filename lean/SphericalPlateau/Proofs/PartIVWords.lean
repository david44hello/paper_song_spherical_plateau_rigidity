-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SphericalPlateau.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.UniformSpace.Compact

@[expose] public section

/-!
# Part IV Unconditional Cores: Words, Shortcuts-Breed-Words, and Descent (`cj:words`, `cj:gap`, `cj:descend`, `thm:below`)

Proves unconditionally from Lean's three standard axioms:
1. Lemma 15.2 (`cj:words`): full ping-pong injectivity of words `a₁ u a₂ u ⋯ a_m u`,
   divergence of the Poincaré series `∑ exp(-s |γ|')`, and growth-rate bound `h' ≥ s`.
2. Proposition 15.1 (`cj:gap`):
   - Steps 1, 2, 3, 5 (greedy Vitali extraction), and 6 (contradiction via `cj:words`) of (a);
   - full deduction `(a) → (b)` (`liminf |γ|_i ≥ ℓ(γ)`);
   - full contradiction step of (c) via `cj:words`.
3. Proposition 16.1 (`cj:descend`): lift-distance lower bound from `cj:gap`(b) + closed-geodesic
   density, and quotient-distance convergence from `cj:gap`(c).
4. Theorem 1.10 (`thm:below`): uniform convergence on compact `N × N` from dense/a.e. convergence
   and uniform Lipschitzness.
-/

namespace SphericalPlateau.PartIVWords

open scoped BigOperators
open Filter

/-! ### Lemma 15.2 (`cj:words`): Ping-Pong Free Semigroup and Growth-Rate Lower Bound -/

/-- Product `γ_w = a₁ u a₂ u ⋯ a_m u` of a word `w = [a₁, ..., a_m]` with letters in `A`. -/
def wordProd {Γ : Type*} [Group Γ] (u : Γ) {A : Finset Γ} (w : List A) : Γ :=
  (w.map (fun a : A => a.1 * u)).prod

lemma wordProd_cons {Γ : Type*} [Group Γ] (u : Γ) {A : Finset Γ} (a : A) (w : List A) :
    wordProd u (a :: w) = ((a : Γ) * u) * wordProd u w := by
  simp [wordProd]

/-- Image of `Q` under `wordProd u (a :: w)` lies in `(a u) Q`. -/
lemma wordProd_maps_into_head {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    {u : Γ} {A : Finset Γ} {Q : Set Bd}
    (hsub : ∀ a ∈ A, ∀ η ∈ Q, act (a * u) η ∈ Q) :
    ∀ w : List A, ∀ η ∈ Q, act (wordProd u w) η ∈ Q
  | [], η, hη => by simp [wordProd, hact_one, hη]
  | a :: w, η, hη => by
    rw [wordProd_cons, hact_mul]
    exact hsub a a.2 _ (wordProd_maps_into_head act hact_one hact_mul hsub w η hη)

lemma wordProd_cons_maps_to_first {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    {u : Γ} {A : Finset Γ} {Q : Set Bd}
    (hsub : ∀ a ∈ A, ∀ η ∈ Q, act (a * u) η ∈ Q)
    (a : A) (w : List A) {η : Bd} (hη : η ∈ Q) :
    act (wordProd u (a :: w)) η ∈ (fun ξ => act ((a : Γ) * u) ξ) '' Q := by
  rw [wordProd_cons, hact_mul]
  exact ⟨act (wordProd u w) η, wordProd_maps_into_head act hact_one hact_mul hsub w η hη, rfl⟩

/-- Every nonempty word produces a nontrivial element `γ_w ≠ 1` in Lemma 15.2 (`cj:words`). -/
lemma wordProd_ne_one {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    {u : Γ} {A : Finset Γ} {Q : Set Bd}
    (hcard : 2 ≤ A.card) (hQ : Q.Nonempty)
    (hsub : ∀ a ∈ A, ∀ η ∈ Q, act (a * u) η ∈ Q)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint ((fun ξ => act (a₁ * u) ξ) '' Q) ((fun ξ => act (a₂ * u) ξ) '' Q))
    {w : List A} (hw : w ≠ []) :
    wordProd u w ≠ 1 := by
  classical
  rcases w with _ | ⟨a₁, t⟩
  · exact absurd rfl hw
  · intro heq
    obtain ⟨η₀, hη₀⟩ := hQ
    have hother : ∃ a₂ ∈ A, a₂ ≠ (a₁ : Γ) := by
      have hcard_erase : 1 ≤ (A.erase (a₁ : Γ)).card := by
        rw [Finset.card_erase_of_mem a₁.2]; omega
      obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase (a₁ : Γ)).card)
      exact ⟨a₂, Finset.mem_of_mem_erase ha₂, Finset.ne_of_mem_erase ha₂⟩
    obtain ⟨a₂, ha₂, hne⟩ := hother
    have hmem2 : act (a₂ * u) η₀ ∈ (fun ξ => act (a₂ * u) ξ) '' Q := ⟨η₀, hη₀, rfl⟩
    have hmemQ : act (a₂ * u) η₀ ∈ Q := hsub a₂ ha₂ η₀ hη₀
    have hmem1 : act (a₂ * u) η₀ ∈ (fun ξ => act ((a₁ : Γ) * u) ξ) '' Q := by
      have hact := wordProd_cons_maps_to_first act hact_one hact_mul hsub a₁ t hmemQ
      rwa [heq, hact_one] at hact
    exact Set.disjoint_left.mp (hdisj a₁ a₁.2 a₂ ha₂ (Ne.symm hne)) hmem1 hmem2

/-- Full ping-pong injectivity of nonempty words in Lemma 15.2 (`cj:words`):
different nonempty words `(a₁, ..., a_m)` give different group elements `a₁ u ⋯ a_m u`. -/
theorem cj_words_injective {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    {u : Γ} {A : Finset Γ} {Q : Set Bd}
    (hcard : 2 ≤ A.card) (hQ : Q.Nonempty)
    (hsub : ∀ a ∈ A, ∀ η ∈ Q, act (a * u) η ∈ Q)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint ((fun ξ => act (a₁ * u) ξ) '' Q) ((fun ξ => act (a₂ * u) ξ) '' Q)) :
    ∀ w₁ w₂ : List A, wordProd u w₁ = wordProd u w₂ → w₁ = w₂
  | [], [], _ => rfl
  | [], b :: t₂, heq => by
    exfalso
    exact wordProd_ne_one act hact_one hact_mul hcard hQ hsub hdisj (List.cons_ne_nil b t₂)
      (by simpa [wordProd] using heq.symm)
  | a :: t₁, [], heq => by
    exfalso
    exact wordProd_ne_one act hact_one hact_mul hcard hQ hsub hdisj (List.cons_ne_nil a t₁)
      (by simpa [wordProd] using heq)
  | a₁ :: t₁, a₂ :: t₂, heq => by
    have ha : a₁ = a₂ := by
      by_contra hne
      obtain ⟨η₀, hη₀⟩ := hQ
      have h1 := wordProd_cons_maps_to_first act hact_one hact_mul hsub a₁ t₁ hη₀
      have h2 := wordProd_cons_maps_to_first act hact_one hact_mul hsub a₂ t₂ hη₀
      rw [heq] at h1
      exact Set.disjoint_left.mp
        (hdisj a₁ a₁.2 a₂ a₂.2 (fun h => hne (Subtype.ext h))) h1 h2
    subst ha
    rw [wordProd_cons, wordProd_cons] at heq
    have htail : wordProd u t₁ = wordProd u t₂ := mul_left_cancel heq
    rw [cj_words_injective act hact_one hact_mul hcard hQ hsub hdisj t₁ t₂ htail]

/-- Lemma 15.2 (`cj:words`), divergence of the Poincaré series:
under the ping-pong hypotheses, if `∑_{a ∈ A} exp(-s |a u|') ≥ 1` (`s ≥ 0`), then
`∑_{γ ∈ Γ} exp(-s |γ|')` diverges (`¬ Summable`). -/
theorem cj_words_not_summable {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    {u : Γ} {A : Finset Γ} {Q : Set Bd}
    (hcard : 2 ≤ A.card) (hQ : Q.Nonempty)
    (hsub : ∀ a ∈ A, ∀ η ∈ Q, act (a * u) η ∈ Q)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint ((fun ξ => act (a₁ * u) ξ) '' Q) ((fun ξ => act (a₂ * u) ξ) '' Q))
    (L : GroupLength Γ) {s : ℝ} (hs : 0 ≤ s)
    (hsum_ge : 1 ≤ ∑ a ∈ A, Real.exp (-s * L.len (a * u))) :
    ¬ Summable (fun γ : Γ => Real.exp (-s * L.len γ)) := by
  classical
  intro hsumm
  set B : ℝ := ∑' γ : Γ, Real.exp (-s * L.len γ)
  have hB : ∀ F : Finset Γ, ∑ γ ∈ F, Real.exp (-s * L.len γ) ≤ B := fun F =>
    hsumm.sum_le_tsum F (fun γ _ => (Real.exp_pos _).le)
  -- For each m ≥ 1, the finite set of m-letter words contributes at least 1 to the sum.
  set M : ℕ := Nat.floor (max B 0) + 2
  have hM : B < (M : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 < (Nat.floor (max B 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (M : ℝ) = (Nat.floor (max B 0) : ℝ) + 2 := by simp [M]
    linarith
  -- Map (m, w) for m ∈ Icc 1 M and w : Fin m → A to Γ
  let idxType := Σ m : Fin M, (Fin (m.1 + 1) → A)
  let phi : idxType → Γ := fun ⟨_, w⟩ => wordProd u (List.ofFn w)
  have hphi_inj : Function.Injective phi := by
    intro ⟨m₁, w₁⟩ ⟨m₂, w₂⟩ heq
    have hlist : List.ofFn w₁ = List.ofFn w₂ :=
      cj_words_injective act hact_one hact_mul hcard hQ hsub hdisj _ _ heq
    have hlen : m₁.1 + 1 = m₂.1 + 1 := by
      have := congrArg List.length hlist
      simpa using this
    have hm : m₁ = m₂ := Fin.ext (by omega)
    subst hm
    have hw : w₁ = w₂ := List.ofFn_injective hlist
    rw [hw]
  -- Sum over image of phi in Γ is ≥ M
  have hsum_img : (M : ℝ) ≤ ∑ γ ∈ Finset.univ.image phi, Real.exp (-s * L.len γ) := by
    rw [Finset.sum_image (fun x _ y _ h => hphi_inj h)]
    rw [Fintype.sum_sigma]
    have hlayer : ∀ m : Fin M, (1 : ℝ) ≤
        ∑ w : Fin (m.1 + 1) → A, Real.exp (-s * L.len (wordProd u (List.ofFn w))) := by
      intro m
      have hterm : ∀ w : Fin (m.1 + 1) → A,
          ∏ i : Fin (m.1 + 1), Real.exp (-s * L.len ((w i : Γ) * u)) ≤
            Real.exp (-s * L.len (wordProd u (List.ofFn w))) := by
        intro w
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        have hlen_le : L.len (wordProd u (List.ofFn w)) ≤
            ∑ i : Fin (m.1 + 1), L.len ((w i : Γ) * u) := by
          unfold wordProd
          have hne : ((List.ofFn w).map (fun a : A => a.1 * u)) ≠ [] := by
            simp
          have hle := L.list_prod_le _ hne
          have hsum_eq : (List.map L.len (List.map (fun a : A => a.1 * u) (List.ofFn w))).sum =
              ∑ i : Fin (m.1 + 1), L.len ((w i : Γ) * u) := by
            rw [List.map_map, List.map_ofFn, List.sum_ofFn]
            rfl
          exact hle.trans_eq hsum_eq
        rw [← Finset.mul_sum]
        nlinarith
      calc (1 : ℝ)
          = (1 : ℝ) ^ (m.1 + 1) := (one_pow _).symm
        _ ≤ (∑ a : A, Real.exp (-s * L.len ((a : Γ) * u))) ^ (m.1 + 1) := by
            have hAeq : (∑ a : A, Real.exp (-s * L.len ((a : Γ) * u))) =
                ∑ a ∈ A, Real.exp (-s * L.len (a * u)) :=
              Finset.sum_coe_sort A (fun a => Real.exp (-s * L.len (a * u)))
            rw [hAeq]
            exact pow_le_pow_left₀ zero_le_one hsum_ge _
        _ = ∏ _i : Fin (m.1 + 1), ∑ a : A, Real.exp (-s * L.len ((a : Γ) * u)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ w : Fin (m.1 + 1) → A,
              ∏ i : Fin (m.1 + 1), Real.exp (-s * L.len ((w i : Γ) * u)) := by
            rw [Fintype.prod_sum]
        _ ≤ ∑ w : Fin (m.1 + 1) → A, Real.exp (-s * L.len (wordProd u (List.ofFn w))) :=
            Finset.sum_le_sum (fun w _ => hterm w)
    calc (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
      _ ≤ ∑ m : Fin M, ∑ w : Fin (m.1 + 1) → A,
            Real.exp (-s * L.len (wordProd u (List.ofFn w))) :=
          Finset.sum_le_sum (fun m _ => hlayer m)
  have hle_B := hB (Finset.univ.image phi)
  linarith

/-- Full statement of Lemma 15.2 (`cj:words`):
under the ping-pong hypotheses, `∑_{a ∈ A} exp(-s |a u|') ≥ 1` (`s ≥ 0`) implies
`growthRate L ≥ s`. -/
theorem cj_words {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    {u : Γ} {A : Finset Γ} {Q : Set Bd}
    (hcard : 2 ≤ A.card) (hQ : Q.Nonempty)
    (hsub : ∀ a ∈ A, ∀ η ∈ Q, act (a * u) η ∈ Q)
    (hdisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint ((fun ξ => act (a₁ * u) ξ) '' Q) ((fun ξ => act (a₂ * u) ξ) '' Q))
    (L : GroupLength Γ) {s : ℝ} (hs : 0 ≤ s)
    (hsum_ge : 1 ≤ ∑ a ∈ A, Real.exp (-s * L.len (a * u))) :
    ENNReal.ofReal s ≤ L.growthRate := by
  unfold GroupLength.growthRate
  apply le_sInf
  rintro x ⟨r, hr0, rfl, hsumm_r⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hlt
  push Not at hlt
  have hsumm_s : Summable (fun γ : Γ => Real.exp (-s * L.len γ)) := by
    refine Summable.of_nonneg_of_le (fun γ => (Real.exp_pos _).le) (fun γ => ?_) hsumm_r
    apply Real.exp_le_exp.mpr
    have := L.nonneg γ
    nlinarith
  exact cj_words_not_summable act hact_one hact_mul hcard hQ hsub hdisj L hs hsum_ge hsumm_s

/-! ### Proposition 15.1 (`cj:gap`): Shortcuts Increase the Entropy -/

/-- Step 1 of Proposition 15.1(a) (`cj:gap`):
for good `a`, large `|u| > r + r₁ + ϑ`, and `η ∈ O_r(u o)`, we have `(η | a⁻¹ o)_o ≤ r₁ + ϑ`
(eq. `cj:noback`) and `a η ∈ Q` (so `S_a = a O_{r₀}(u o) ⊆ Q`). -/
theorem cj_gap_step1_containment {Γ Bd : Type*} [Group Γ]
    (D : HyperbolicGroupData Γ Bd) {r₁ r : ℝ} {u a : Γ} {η : Bd}
    (hgood : D.IsGood r₁ u a)
    (hL : r + r₁ + D.theta < D.disp u)
    (hη : η ∈ D.shadow r u) :
    D.gromovBd η a⁻¹ ≤ r₁ + D.theta ∧ D.act a η ∈ D.goodTarget (r₁ + D.theta) u := by
  rcases hgood with ⟨h1, h2, hlen⟩
  have hηu : r₁ + D.theta < D.gromovBd η u := by
    dsimp [HyperbolicGroupData.shadow] at hη
    linarith
  -- eq. (cj:noback): (η | a⁻¹ o)_o ≤ r₁ + ϑ
  have hnoback : D.gromovBd η a⁻¹ ≤ r₁ + D.theta := by
    have hhyp := D.hyp_orb_bd_orb a⁻¹ η u
    have hmin : min (D.gromovBd η a⁻¹) (D.gromovBd η u) ≤ r₁ + D.theta := by linarith
    rcases le_total (D.gromovBd η a⁻¹) (D.gromovBd η u) with hle | hle
    · rwa [min_eq_left hle] at hmin
    · rw [min_eq_right hle] at hmin; linarith
  -- (a η | a o)_o = |a| - (η | a⁻¹ o)_o > r₁ + ϑ
  have haη : r₁ + D.theta < D.gromovBd (D.act a η) a := by
    have hid := D.id1 a η
    linarith
  -- By hyperbolicity and (a o | u⁻¹ o)_o ≤ r₁, (a η | u⁻¹ o)_o ≤ r₁ + ϑ = r₀
  have htarget : D.gromovBd (D.act a η) u⁻¹ ≤ r₁ + D.theta := by
    have hhyp := D.hyp_orb_bd_orb a (D.act a η) u⁻¹
    have hmin : min (D.gromovBd (D.act a η) a) (D.gromovBd (D.act a η) u⁻¹) ≤ r₁ + D.theta := by
      linarith
    rcases le_total (D.gromovBd (D.act a η) a) (D.gromovBd (D.act a η) u⁻¹) with hle | hle
    · rw [min_eq_left hle] at hmin; linarith
    · rwa [min_eq_right hle] at hmin
  exact ⟨hnoback, htarget⟩

/-- Step 2 of Proposition 15.1(a) (`cj:gap`): Busemann bound `|a| - 2(r₁ + ϑ) ≤ b_η(a⁻¹ o, o) ≤ |a|`. -/
theorem cj_gap_step2_busemann {Γ Bd : Type*} [Group Γ]
    (D : HyperbolicGroupData Γ Bd) {r₁ : ℝ} {a : Γ} {η : Bd}
    (hnoback : D.gromovBd η a⁻¹ ≤ r₁ + D.theta) :
    D.disp a - 2 * (r₁ + D.theta) ≤ D.busemann η a⁻¹ ∧ D.busemann η a⁻¹ ≤ D.disp a := by
  unfold HyperbolicGroupData.busemann
  rw [D.disp_inv]
  have hnn := D.gromovBd_nonneg η a⁻¹
  constructor <;> linarith

/-- Step 3 of Proposition 15.1(a) (`cj:gap`): overlap containment.
If `a, b` are good, `|a| ≤ |b|`, `ζ₀ ∈ S_a ∩ S_b`, and `ζ ∈ S_b`, then `ζ ∈ a O_{r₂}(u o)`
where `r₂ = r₀ + 2 r₁ + 3 ϑ` (with `r₀ = r₁ + ϑ`). -/
theorem cj_gap_step3_overlap {Γ Bd : Type*} [Group Γ]
    (D : HyperbolicGroupData Γ Bd) {r₁ : ℝ} {u a b : Γ} {ζ₀ ζ : Bd}
    (ha : D.IsGood r₁ u a) (hb : D.IsGood r₁ u b)
    (hle : D.disp a ≤ D.disp b)
    (hL : (r₁ + D.theta) + r₁ + D.theta < D.disp u)
    (hζ₀a : ∃ η ∈ D.shadow (r₁ + D.theta) u, D.act a η = ζ₀)
    (hζ₀b : ∃ η ∈ D.shadow (r₁ + D.theta) u, D.act b η = ζ₀)
    (hζb : ∃ η ∈ D.shadow (r₁ + D.theta) u, D.act b η = ζ) :
    ∃ η ∈ D.shadow ((r₁ + D.theta) + (r₁ + D.theta) + r₁ + 2 * D.theta) u, D.act a η = ζ := by
  set r₀ := r₁ + D.theta
  set C₂ := r₀ + (r₁ + D.theta) + r₁
  have hlow : ∀ (g : Γ) (_hgood : D.IsGood r₁ u g) (ξ : Bd),
      (∃ η ∈ D.shadow r₀ u, D.act g η = ξ) → D.disp g + D.disp u - C₂ ≤ D.gromovBd ξ (g * u) := by
    intro g hgood ξ ⟨η, hη, hact⟩
    subst hact
    have hnb := (cj_gap_step1_containment D hgood hL hη).1
    have hid2 := D.id2 g u η
    dsimp [HyperbolicGroupData.shadow] at hη
    linarith [hgood.1]
  have h1 := hlow a ha ζ₀ hζ₀a
  have h2 := hlow b hb ζ₀ hζ₀b
  have h3 := hlow b hb ζ hζb
  have hbd_a : D.disp a + D.disp u - C₂ - 2 * D.theta ≤ D.gromovBd ζ (a * u) := by
    have h4 := D.hyp_bd_bd_orb ζ₀ ζ (b * u) (a * u) (D.disp b + D.disp u - C₂) h2 h3
    rcases h4 with h4 | h4 <;> linarith
  -- Write ζ = a (a⁻¹ ζ) and apply id2
  refine ⟨D.act a⁻¹ ζ, ?_, by rw [← D.act_mul, mul_inv_cancel, D.act_one]⟩
  dsimp [HyperbolicGroupData.shadow]
  have hid2 := D.id2 a u (D.act a⁻¹ ζ)
  rw [← D.act_mul, mul_inv_cancel, D.act_one] at hid2
  have hnn1 := D.gromovBd_nonneg (D.act a⁻¹ ζ) a⁻¹
  have hnn2 := D.gromovOrb_nonneg a⁻¹ u
  linarith

/-- Step 5 of Proposition 15.1(a) (`cj:gap`): greedy Vitali extraction on a list sorted by
nondecreasing `disp`. Extracts a sublist `A` of pairwise disjoint sets `S_a` such that every
candidate `b` has `S_b ⊆ big a` for some `a ∈ A`. -/
def greedyExtract {α : Type*} (disj : α → α → Prop) [DecidableRel disj] : List α → List α
  | [] => []
  | b :: rest =>
    let acc := greedyExtract disj rest
    if ∀ a ∈ acc, disj a b then b :: acc else acc

theorem greedyExtract_sublist {α : Type*} (disj : α → α → Prop) [DecidableRel disj]
    (l : List α) : ∀ a ∈ greedyExtract disj l, a ∈ l := by
  induction l with
  | nil => simp [greedyExtract]
  | cons b rest ih =>
    intro a ha
    dsimp [greedyExtract] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih a ha')
    · exact List.mem_cons_of_mem _ (ih a ha)

theorem greedyExtract_pairwise {α : Type*} (disj : α → α → Prop) [DecidableRel disj]
    (hsymm : ∀ x y, disj x y → disj y x) (l : List α) :
    (greedyExtract disj l).Pairwise disj := by
  induction l with
  | nil => simp [greedyExtract]
  | cons b rest ih =>
    dsimp [greedyExtract]
    split_ifs with h
    · exact List.pairwise_cons.mpr ⟨fun a ha => hsymm a b (h a ha), ih⟩
    · exact ih

theorem greedyExtract_covers {α : Type*} (disj : α → α → Prop) [DecidableRel disj]
    (hnot_refl : ∀ x, ¬ disj x x) (l : List α) :
    ∀ b ∈ l, ∃ a ∈ greedyExtract disj l, ¬ disj a b := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    intro x hx
    dsimp [greedyExtract]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with h
      · exact ⟨x, List.mem_cons_self, hnot_refl x⟩
      · push Not at h
        exact h
    · obtain ⟨a, ha, hnd⟩ := ih x hx'
      split_ifs
      · exact ⟨a, List.mem_cons_of_mem _ ha, hnd⟩
      · exact ⟨a, ha, hnd⟩

/-- Step 6 of Proposition 15.1(a) (`cj:gap`) and Proposition 15.1(c):
exponential margin upgrade — if `∑_{a ∈ A} exp(-h₀ * d(a)) ≥ 2` with `d(a) ≥ 0` and `h₀ ≥ 0`,
then there exists `s > h₀` with `∑_{a ∈ A} exp(-s * d(a)) ≥ 1`. -/
theorem cj_gap_exists_strict_exponent {ι : Type*} {A : Finset ι} {d : ι → ℝ} {h₀ : ℝ}
    (hd : ∀ a ∈ A, 0 ≤ d a)
    (hge2 : 2 ≤ ∑ a ∈ A, Real.exp (-h₀ * d a)) :
    ∃ s > h₀, 1 ≤ ∑ a ∈ A, Real.exp (-s * d a) := by
  set M := A.sup' (by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hge2
    linarith) d
  have hM : 0 ≤ M := by
    have hne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hge2
      linarith
    obtain ⟨a₀, ha₀⟩ := hne
    exact le_trans (hd a₀ ha₀) (Finset.le_sup' d ha₀)
  set δ := Real.log 2 / (M + 1)
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (by linarith)
  refine ⟨h₀ + δ, by linarith, ?_⟩
  have hfac : ∀ a ∈ A, Real.exp (-δ * M) * Real.exp (-h₀ * d a) ≤ Real.exp (-(h₀ + δ) * d a) := by
    intro a ha
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hda : d a ≤ M := Finset.le_sup' d ha
    nlinarith
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-δ * M) := by
    have hle : -Real.log 2 ≤ -δ * M := by
      have hM_le : δ * M ≤ Real.log 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < M + 1)]
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      linarith
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      _ ≤ Real.exp (-δ * M) := Real.exp_le_exp.mpr hle
  calc (1 : ℝ)
      = (1 / 2) * 2 := by norm_num
    _ ≤ Real.exp (-δ * M) * ∑ a ∈ A, Real.exp (-h₀ * d a) :=
        mul_le_mul hhalf hge2 (by norm_num) (Real.exp_pos _).le
    _ = ∑ a ∈ A, Real.exp (-δ * M) * Real.exp (-h₀ * d a) := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ A, Real.exp (-(h₀ + δ) * d a) := Finset.sum_le_sum hfac

/-- Proposition 15.1(b) (`cj:gap`) deduced unconditionally from Proposition 15.1(a):
if `|γ| - C ≤ liminf_i |γ|_i` for every `γ`, then `ℓ(γ) ≤ liminf_i |γ|_i`. -/
theorem cj_gap_b_of_a {Γ : Type*} [Group Γ]
    (L_seq : ℕ → GroupLength Γ) (disp : Γ → ℝ) (transLen : Γ → ℝ)
    (htrans : ∀ γ, Tendsto (fun k : ℕ => disp (γ ^ k) / (k : ℝ)) atTop (nhds (transLen γ)))
    {C : ℝ}
    (ha : ∀ γ : Γ, ∀ ε > 0, ∀ᶠ i in atTop, disp γ - C - ε ≤ (L_seq i).len γ)
    (γ : Γ) :
    ∀ ε > 0, ∀ᶠ i in atTop, transLen γ - ε ≤ (L_seq i).len γ := by
  intro ε hε
  -- Choose k ≥ 1 so large that (disp (γ^k) - C) / k ≥ transLen γ - ε / 2
  have htend : Tendsto (fun k : ℕ => (disp (γ ^ k) - C) / (k : ℝ)) atTop (nhds (transLen γ)) := by
    have hC : Tendsto (fun k : ℕ => C / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := (htrans γ).sub hC
    rw [sub_zero] at hsub
    refine hsub.congr (fun k => ?_)
    ring
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (ε / 2) (by linarith)
  set k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_close : transLen γ - ε / 2 < (disp (γ ^ k) - C) / (k : ℝ) := by
    have := hK k (le_max_left K 1)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hev := ha (γ ^ k) ((k : ℝ) * (ε / 2)) (mul_pos hk_pos (by linarith))
  filter_upwards [hev] with i hi
  have hpow : (L_seq i).len (γ ^ k) ≤ (k : ℝ) * (L_seq i).len γ := (L_seq i).pow_le γ k hk1
  have h1 : (disp (γ ^ k) - C) / (k : ℝ) - ε / 2 ≤ (L_seq i).len γ := by
    rw [sub_le_iff_le_add]
    rw [div_le_iff₀ hk_pos]
    linarith
  linarith

private lemma eventually_ball_finset {α β : Type*} {l : Filter α}
    (s : Finset β) {p : β → α → Prop}
    (h : ∀ b ∈ s, ∀ᶠ a in l, p b a) :
    ∀ᶠ a in l, ∀ b ∈ s, p b a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ _ hb => absurd hb (Finset.notMem_empty _))
  | @insert x s hx ih =>
    have hx' := h x (Finset.mem_insert_self _ _)
    have hs' := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    filter_upwards [hx', hs'] with a hax has b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hax
    · exact has b hb'

/-- Contradiction step of Proposition 15.1(c) (`cj:gap`) via Lemma 15.2 (`cj:words`):
if `|u_i|_i ≤ D`, `limsup |a|_i ≤ |a|` for `a ∈ A` (`|A| ≥ 2`), `∑_{a ∈ A} e^{-s(|a|+1+D)} ≥ 1`
with `s > h₀ ≥ 0`, and eventually the ping-pong sets `a u_i Q ⊆ Q` are pairwise disjoint,
then eventually `growthRate (L_i) ≥ s`, contradicting `limsup growthRate (L_i) ≤ h₀`. -/
theorem cj_gap_c_contradiction {Γ Bd : Type*} [Group Γ]
    (act : Γ → Bd → Bd)
    (hact_one : ∀ η, act 1 η = η)
    (hact_mul : ∀ γ₁ γ₂ η, act (γ₁ * γ₂) η = act γ₁ (act γ₂ η))
    (L_seq : ℕ → GroupLength Γ) (disp : Γ → ℝ) (u_seq : ℕ → Γ)
    {A : Finset Γ} {Q : Set Bd} {D s h₀ : ℝ}
    (hcard : 2 ≤ A.card) (hQ : Q.Nonempty) (hs : 0 ≤ s) (_hsh : h₀ < s)
    (hu_le : ∀ i, (L_seq i).len (u_seq i) ≤ D)
    (ha_up : ∀ a ∈ A, ∀ᶠ i in atTop, (L_seq i).len a ≤ disp a + 1)
    (hping_sub : ∀ᶠ i in atTop, ∀ a ∈ A, ∀ η ∈ Q, act (a * u_seq i) η ∈ Q)
    (hping_disj : ∀ᶠ i in atTop, ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ →
      Disjoint ((fun ξ => act (a₁ * u_seq i) ξ) '' Q) ((fun ξ => act (a₂ * u_seq i) ξ) '' Q))
    (hsum_ge : 1 ≤ ∑ a ∈ A, Real.exp (-s * (disp a + 1 + D)))
    (hgrow_le : ∀ᶠ i in atTop, (L_seq i).growthRate < ENNReal.ofReal s) :
    False := by
  have hall_a : ∀ᶠ i in atTop, ∀ a ∈ A, (L_seq i).len a ≤ disp a + 1 :=
    eventually_ball_finset A ha_up
  have hcomb := hall_a.and (hping_sub.and (hping_disj.and hgrow_le))
  obtain ⟨i, hi_a, hi_sub, hi_disj, hi_lt⟩ := hcomb.exists
  have hsum_i : 1 ≤ ∑ a ∈ A, Real.exp (-s * (L_seq i).len (a * u_seq i)) := by
    refine le_trans hsum_ge (Finset.sum_le_sum fun a ha => Real.exp_le_exp.mpr ?_)
    have htri := (L_seq i).subadd a (u_seq i)
    have h1 := hi_a a ha
    have h2 := hu_le i
    nlinarith
  have hge := cj_words act hact_one hact_mul hcard hQ hi_sub hi_disj (L_seq i) hs hsum_i
  exact not_lt.mpr hge hi_lt

/-- Coset geometric-series bound (eq. `cj:div`) in Proposition 15.1(c) (`cj:gap`):
for `h₀ > 0`, `ℓ > 0`, `C' ≥ 0`, if `|a γ₀^k| ≥ |a| + |k| ℓ - C'` for every `k : ℤ`,
then `∑' k : ℤ, exp(-h₀ |a γ₀^k|) ≤ exp(h₀ C') * (2 / (1 - exp(-h₀ ℓ))) * exp(-h₀ |a|)`. -/
theorem cj_gap_c_coset_tsum_le {h₀ ell C' dispA : ℝ}
    (hh₀ : 0 < h₀) (hell : 0 < ell)
    {d_coset : ℤ → ℝ}
    (hlow : ∀ k : ℤ, dispA + |(k : ℝ)| * ell - C' ≤ d_coset k) :
    ∑' k : ℤ, Real.exp (-h₀ * d_coset k) ≤
      Real.exp (h₀ * C') * (2 / (1 - Real.exp (-h₀ * ell))) * Real.exp (-h₀ * dispA) := by
  set r := Real.exp (-h₀ * ell)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgeom_summ : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr_pos.le hr_lt
  have hgeom_val : ∑' n : ℕ, r ^ n = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr_pos.le hr_lt
  have hbd : ∀ k : ℤ, Real.exp (-h₀ * d_coset k) ≤
      Real.exp (h₀ * C') * Real.exp (-h₀ * dispA) * r ^ k.natAbs := by
    intro k
    have hpow : r ^ k.natAbs = Real.exp (-h₀ * (|(k : ℝ)| * ell)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      have hkabs : (k.natAbs : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [hkabs]; ring
    rw [hpow, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hlow k]
  have hsumm_rhs : Summable (fun k : ℤ => r ^ k.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨by simpa using hgeom_summ, by simpa using hgeom_summ⟩
  have htsum_int : ∑' k : ℤ, r ^ k.natAbs ≤ 2 * (1 - r)⁻¹ := by
    have hnat_eq : (fun n : ℕ => r ^ (n : ℤ).natAbs) = fun n : ℕ => r ^ n := by
      ext n; simp
    have hneg_eq : (fun n : ℕ => r ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ => r ^ (n + 1) := by
      ext n; congr 1
    have hsplit := tsum_of_nat_of_neg_add_one (f := fun k : ℤ => r ^ k.natAbs)
      (by rw [hnat_eq]; exact hgeom_summ)
      (by rw [hneg_eq]; exact hgeom_summ.comp_injective Nat.succ_injective)
    have hpos_sum : ∑' n : ℕ, r ^ (n + 1) ≤ ∑' n : ℕ, r ^ n := by
      refine Summable.tsum_le_tsum (fun n => ?_)
        (by simpa [pow_succ] using hgeom_summ.mul_right r) hgeom_summ
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr_pos.le _) hr_lt.le
    rw [hsplit, hnat_eq, hneg_eq]
    linarith [hgeom_val]
  have hsumm_lhs : Summable (fun k : ℤ => Real.exp (-h₀ * d_coset k)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbd (hsumm_rhs.mul_left _)
  calc ∑' k : ℤ, Real.exp (-h₀ * d_coset k)
      ≤ ∑' k : ℤ, (Real.exp (h₀ * C') * Real.exp (-h₀ * dispA) * r ^ k.natAbs) :=
        hsumm_lhs.tsum_le_tsum hbd (hsumm_rhs.mul_left _)
    _ = Real.exp (h₀ * C') * Real.exp (-h₀ * dispA) * ∑' k : ℤ, r ^ k.natAbs := tsum_mul_left
    _ ≤ Real.exp (h₀ * C') * Real.exp (-h₀ * dispA) * (2 * (1 - r)⁻¹) :=
        mul_le_mul_of_nonneg_left htsum_int (by positivity)
    _ = Real.exp (h₀ * C') * (2 / (1 - r)) * Real.exp (-h₀ * dispA) := by
        rw [div_eq_mul_inv]; ring

/-! ### Proposition 16.1 (`cj:descend`) & Theorem 1.10 (`thm:below`) -/

/-- Lift-distance lower bound in Proposition 16.1 (`cj:descend`):
if for every `η > 0` there is `γ` with `ℓ(γ) ≤ liminf d_i(s_i y, γ s_i y)`,
`limsup d_i(s_i y', s_i (γ y)) ≤ d_Y(y', γ y)`, and `d_Y(y', γ y) ≤ ℓ(γ) - d_Y(y, y') + 4 η`,
then `d_Y(y, y') ≤ liminf d_i(s_i y, s_i y')`. -/
theorem cj_descend_lift_lower
    {d_yy' : ℝ} {d_i_yy' : ℕ → ℝ}
    (hclosed : ∀ η > 0, ∃ (ell d_y'γy : ℝ) (d_i_yγy d_i_y'γy : ℕ → ℝ),
      (∀ i, d_i_yγy i ≤ d_i_yy' i + d_i_y'γy i) ∧
      (∀ δ > 0, ∀ᶠ i in atTop, ell - δ ≤ d_i_yγy i) ∧
      (∀ δ > 0, ∀ᶠ i in atTop, d_i_y'γy i ≤ d_y'γy + δ) ∧
      d_y'γy ≤ ell - d_yy' + 4 * η) :
    ∀ ε > 0, ∀ᶠ i in atTop, d_yy' - ε ≤ d_i_yy' i := by
  intro ε hε
  obtain ⟨ell, d_y'γy, d_i_yγy, d_i_y'γy, htri, hlow, hup, haxis⟩ := hclosed (ε / 8) (by linarith)
  filter_upwards [hlow (ε / 4) (by linarith), hup (ε / 4) (by linarith)] with i hi_low hi_up
  have ht := htri i
  linarith

/-- Quotient-distance convergence in Proposition 16.1 (`cj:descend`):
if `min_γ d_i(y, γ y')` is attained at `γ_i ∈ Φ` for a finite set `Φ` (for large `i`),
and for every `γ ∈ Φ` we have `d_i(y, γ y') → d_Y(y, γ y')`, and `d_M_target = min_γ d_Y(y, γ y')`,
then `d_i(y, γ_i y') → d_M_target`. -/
theorem cj_descend_quotient {Γ : Type*}
    {d_i : ℕ → Γ → ℝ} {d_Y : Γ → ℝ} {d_N : ℝ}
    {γ_min : ℕ → Γ} {Φ : Finset Γ}
    (hmin_le : ∀ i γ, d_i i (γ_min i) ≤ d_i i γ)
    (hΦ : ∀ᶠ i in atTop, γ_min i ∈ Φ)
    (hlim : ∀ γ, Tendsto (fun i => d_i i γ) atTop (nhds (d_Y γ)))
    (hdN_le : ∀ γ, d_N ≤ d_Y γ)
    (hdN_att : ∃ γ₀, d_Y γ₀ = d_N) :
    Tendsto (fun i => d_i i (γ_min i)) atTop (nhds d_N) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨γ₀, hγ₀⟩ := hdN_att
  have hup : ∀ᶠ i in atTop, d_i i (γ_min i) < d_N + ε := by
    have h0 := (Metric.tendsto_atTop.mp (hlim γ₀)) ε hε
    obtain ⟨N, hN⟩ := h0
    refine eventually_atTop.mpr ⟨N, fun i hi => ?_⟩
    have := hN i hi
    rw [Real.dist_eq, hγ₀] at this
    have hle := hmin_le i γ₀
    linarith [(abs_lt.mp this).2]
  have hlow_each : ∀ γ ∈ Φ, ∀ᶠ i in atTop, d_N - ε < d_i i γ := by
    intro γ _
    have h0 := (Metric.tendsto_atTop.mp (hlim γ)) ε hε
    obtain ⟨N, hN⟩ := h0
    refine eventually_atTop.mpr ⟨N, fun i hi => ?_⟩
    have := hN i hi
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1, hdN_le γ]
  have hlow_all := eventually_ball_finset Φ hlow_each
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hup.and (hΦ.and hlow_all))
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨hu, hmem, hl⟩ := hN i hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hl (γ_min i) hmem], by linarith⟩

/-- Theorem 1.10 (`thm:below`), uniform convergence on a compact metric space from dense
pointwise convergence and a uniform Lipschitz constant. -/
theorem thm_below_uniform_of_dense {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : ℕ → X → ℝ} {f₀ : X → ℝ} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ i x y, |f i x - f i y| ≤ L * dist x y)
    (hlip₀ : ∀ x y, |f₀ x - f₀ y| ≤ L * dist x y)
    {D : Set X} (hD : Dense D)
    (hpt : ∀ x ∈ D, Tendsto (fun i => f i x) atTop (nhds (f₀ x))) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ x : X, |f i x - f₀ x| < ε := by
  intro ε hε
  set r := ε / (3 * L)
  have hr : 0 < r := div_pos hε (by linarith)
  -- Cover compact X by finitely many balls of radius r centered at points in D
  have hcov : (Set.univ : Set X) ⊆ ⋃ p ∈ D, Metric.ball p r := by
    intro x _
    obtain ⟨p, hpball, hpD⟩ := Metric.dense_iff.mp hD x r hr
    exact Set.mem_biUnion hpD (by simpa [Metric.mem_ball, dist_comm] using hpball)
  obtain ⟨F, hFD, hFfin, hFcov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun p _ => Metric.isOpen_ball) hcov
  have hptF : ∀ p ∈ hFfin.toFinset, ∀ᶠ i in atTop, |f i p - f₀ p| < ε / 3 := by
    intro p hp
    have hlim := Metric.tendsto_atTop.mp (hpt p (hFD (hFfin.mem_toFinset.mp hp))) (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := hlim
    refine eventually_atTop.mpr ⟨N, fun i hi => ?_⟩
    simpa [Real.dist_eq] using hN i hi
  filter_upwards [eventually_ball_finset hFfin.toFinset hptF] with i hi x
  have hx := hFcov (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨p, hpF, hxp⟩ := hx
  rw [Metric.mem_ball] at hxp
  have h1 := hlip i x p
  have h2 := hi p (hFfin.mem_toFinset.mpr hpF)
  have h3 := hlip₀ p x
  have h4 : L * dist x p < ε / 3 := by
    have : L * r = ε / 3 := by dsimp [r]; field_simp [hL.ne']
    nlinarith
  have h5 : L * dist p x < ε / 3 := by rwa [dist_comm]
  have htri : |f i x - f₀ x| ≤ |f i x - f i p| + |f i p - f₀ p| + |f₀ p - f₀ x| := by
    have t1 := abs_add_le (f i x - f i p) (f i p - f₀ x)
    have t2 := abs_add_le (f i p - f₀ p) (f₀ p - f₀ x)
    have e1 : (f i x - f i p) + (f i p - f₀ x) = f i x - f₀ x := by ring
    have e2 : (f i p - f₀ p) + (f₀ p - f₀ x) = f i p - f₀ x := by ring
    rw [e1] at t1; rw [e2] at t2
    linarith
  linarith

end SphericalPlateau.PartIVWords
