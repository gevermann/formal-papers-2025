module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01015.Envelope
public import Papers.arxiv_2509_01015.ExternalRootLowerBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Main Theorem: Exact Limit Ratio of `P^×_{2,3}(x, x^n)`

Formalizes Theorem `\ref{MainTh}` and Section 3.2 of Dragan Stankov's
*Approximation of the number of nonunimodular zeros of a self-reciprocal polynomial*
(`arXiv:2509.01015`), proved under standard Lean axioms:

* Unimodular root lower bound (yielding the asymptotic upper bound on `C(P^×_{2,3}(x, x^n))`)
  by counting sign changes of `f1(·, n)` against the envelopes `envelopeUpper` and
  `envelopeLower` across the half-period partition of `[0, 2π]`.
* Combined with the Rouché external root lower bound from `ExternalRootLowerBound`, proves
  Theorem `\ref{MainTh}`: `HasLimitRatio P23InvC (Real.arccos (3 / 4) / Real.pi)` and
  `limitRatio P23InvC = Real.arccos (3 / 4) / Real.pi`.
* Explicit numerical enclosure `0.23 < arccos(3 / 4) / π < 0.231` and the Section 3.2
  specialization `P^×_{2,3}(x, x^{60})`.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 1 (`\label{MainTh}`, lines 266–274) and Section 3.1 (lines 730–796):
    `unimodularRootCount_specializePow_P23InvC_ge`, `nonunimodularRatio_specializePow_P23InvC_le`,
    `eventually_nonunimodularRatio_P23InvC_le`, `hasLimitRatio_P23InvC`, `limitRatio_P23InvC`,
    `arccos_three_fourths_div_pi_bounds`.
  * Section 3.2 (lines 816–818): `specializePow_P23Inv_60`, `natDegree_specializePow_P23InvC_60`,
    `externalRootCount_specializePow_P23InvC_60`, `internalRootCount_specializePow_P23InvC_60`,
    `unimodularRootCount_specializePow_P23InvC_60`,
    `nonunimodularRatio_specializePow_P23InvC_60`,
    `nonunimodularRatio_specializePow_P23InvC_60_bounds`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Filter Metric Polynomial Set Topology

private lemma card_le_sum_rootMultiplicity {P : ℂ[X]} (hP : P ≠ 0) (p : ℂ → Prop)
    [DecidablePred p] {S : Finset ℂ} (hS : ∀ z ∈ S, P.IsRoot z ∧ p z) :
    S.card ≤ ∑ z ∈ P.roots.toFinset with p z, P.rootMultiplicity z := by
  classical
  have hsub : S ⊆ P.roots.toFinset.filter p := fun z hz ↦ by
    rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP]; exact hS z hz
  calc S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ ∑ z ∈ S, P.rootMultiplicity z := Finset.sum_le_sum fun z hz ↦
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP).mpr (hS z hz).1)
    _ ≤ ∑ z ∈ P.roots.toFinset.filter p, P.rootMultiplicity z := Finset.sum_le_sum_of_subset hsub


/-- On `(0, 2π)`, the exponential map `t ↦ exp (I * t)` is injective. -/
private lemma exp_I_mul_injOn_Ioo :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * t)) (Set.Ioo 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨m, hm⟩
  have hre : t₁ = t₂ + (m : ℝ) * (2 * Real.pi) := by
    have hmul : Complex.I * (t₁ : ℂ) = Complex.I * ((t₂ + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; rw [hm]; ring
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hmul
  have hpi : 0 < 2 * Real.pi := by positivity
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hlt : |t₁ - t₂| < 2 * Real.pi :=
      abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
    have hge : 2 * Real.pi ≤ |t₁ - t₂| := by
      rw [show t₁ - t₂ = (m : ℝ) * (2 * Real.pi) by linarith, abs_mul, abs_of_pos hpi]; nlinarith
    linarith
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hre
  exact hre

section UnimodularUpperBound

private noncomputable def gridPt (n j : ℕ) : ℝ :=
  2 * (j : ℝ) * Real.pi / (2 * (n : ℝ) + 1)

private noncomputable def midPt (n j : ℕ) : ℝ :=
  (2 * (j : ℝ) + 1) * Real.pi / (2 * (n : ℝ) + 1)

private lemma gridPt_lt_midPt (n j : ℕ) : gridPt n j < midPt n j := by
  rw [gridPt, midPt, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith [Real.pi_pos]

private lemma midPt_pred_lt_gridPt (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    midPt n (j - 1) < gridPt n j := by
  rw [midPt, gridPt, div_lt_div_iff_of_pos_right (by positivity)]
  simp only [Nat.cast_sub hj, Nat.cast_one]
  nlinarith [Real.pi_pos]

private lemma midPt_mono (n : ℕ) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    midPt n j₁ ≤ midPt n j₂ := by
  rw [midPt, midPt, div_le_div_iff_of_pos_right (by positivity)]
  have : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hle
  nlinarith [Real.pi_pos]

private lemma f1_gridPt_even (n : ℕ) {j : ℕ} (hj : Even j) :
    f1 (gridPt n j) n = envelopeUpper (gridPt n j) := by
  refine f1_eq_envelopeUpper_of_cos_eq_one ?_
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [gridPt, show (2 * (n : ℝ) + 1) * (2 * (j : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) / 2 =
    (j : ℝ) * Real.pi by field_simp [hden]]
  rcases hj with ⟨m, rfl⟩
  rw [show ((m + m : ℕ) : ℝ) * Real.pi = (m : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_nat_mul_two_pi]

private lemma f1_gridPt_odd (n : ℕ) {j : ℕ} (hj : Odd j) :
    f1 (gridPt n j) n = envelopeLower (gridPt n j) := by
  refine f1_eq_envelopeLower_of_cos_eq_neg_one ?_
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rw [gridPt, show (2 * (n : ℝ) + 1) * (2 * (j : ℝ) * Real.pi / (2 * (n : ℝ) + 1)) / 2 =
    (j : ℝ) * Real.pi by field_simp [hden]]
  rcases hj with ⟨m, rfl⟩
  rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi = Real.pi + (m : ℤ) * (2 * Real.pi) by
      push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi]

private lemma f1_midPt (n j : ℕ) : f1 (midPt n j) n = -1 := by
  rw [f1_eq_quadratic_cos]
  have hden : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have harg : (2 * (n : ℝ) + 1) * midPt n j / 2 = (j : ℝ) * Real.pi + Real.pi / 2 := by
    rw [midPt]; field_simp [hden]
  rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; norm_num

private lemma continuous_f1_left (n : ℕ) : Continuous (fun t : ℝ ↦ f1 t n) := by
  rw [show (fun t : ℝ ↦ f1 t n) = fun t : ℝ ↦
      2 * Real.cos ((2 * (n : ℝ) + 1) * t) + 2 * Real.cos (((n : ℝ) + 1) * t) +
        2 * Real.cos ((n : ℝ) * t) + 1 from funext fun t ↦ f1_def t n]
  fun_prop

private lemma exists_root_f1_of_pos_gridPt {n j : ℕ} (hpos : 0 < f1 (gridPt n j) n)
    (hj1 : 1 ≤ j) :
    (∃ u ∈ Set.Ioo (midPt n (j - 1)) (gridPt n j), f1 u n = 0) ∧
    (∃ v ∈ Set.Ioo (gridPt n j) (midPt n j), f1 v n = 0) := by
  refine ⟨?_, ?_⟩
  · have hmem : (0 : ℝ) ∈ Set.Ioo (f1 (midPt n (j - 1)) n) (f1 (gridPt n j) n) := by
      rw [f1_midPt]; exact ⟨by norm_num, hpos⟩
    exact intermediate_value_Ioo (midPt_pred_lt_gridPt n hj1).le
      (continuous_f1_left n).continuousOn hmem
  · have hmem : (0 : ℝ) ∈ Set.Ioo (f1 (midPt n j) n) (f1 (gridPt n j) n) := by
      rw [f1_midPt]; exact ⟨by norm_num, hpos⟩
    exact intermediate_value_Ioo' (gridPt_lt_midPt n j).le
      (continuous_f1_left n).continuousOn hmem

/-- Explicit quantitative lower bound on the number of unimodular roots of `P^×_{2,3}(x, x^n)`
for every `n ≥ 1`. -/
theorem unimodularRootCount_specializePow_P23InvC_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 - Real.arccos (3 / 4) / Real.pi) * (4 * (n : ℝ) + 2) - 6 ≤
      (unimodularRootCount (specializePow n P23InvC) : ℝ) := by
  classical
  set c : ℝ := Real.arccos (3 / 4) / Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < c := div_pos (Real.arccos_pos.mpr (by norm_num)) hpi
  set Spos : Finset ℕ := (Finset.Icc 1 (2 * n)).filter (fun j ↦ 0 < f1 (gridPt n j) n)
  set A : Finset ℕ := (Finset.Icc 1 (2 * n)).filter
    (fun j ↦ Even j ∧ (1 - c) * (2 * (n : ℝ) + 1) ≤ (j : ℝ))
  set B : Finset ℕ := (Finset.Icc 1 (2 * n)).filter
    (fun j ↦ Odd j ∧ (j : ℝ) ≤ c * (2 * (n : ℝ) + 1))
  have hcover : Finset.Icc 1 (2 * n) ⊆ Spos ∪ (A ∪ B) := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hpos : 0 < f1 (gridPt n j) n
    · exact Or.inl (Finset.mem_filter.mpr ⟨hj, hpos⟩)
    · right
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj2 : j ≤ 2 * n := (Finset.mem_Icc.mp hj).2
      have ht_half_eq : gridPt n j / 2 = (j : ℝ) * Real.pi / (2 * (n : ℝ) + 1) := by
        rw [gridPt]; ring
      have ht_half_mem : gridPt n j / 2 ∈ Set.Icc 0 Real.pi := by
        refine ⟨by rw [gridPt]; positivity, ?_⟩
        rw [ht_half_eq, div_le_iff₀ hden]
        have hj2r : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hj2
        nlinarith
      rcases Nat.even_or_odd j with heven | hodd
      · left; refine Finset.mem_filter.mpr ⟨hj, heven, ?_⟩
        by_contra hlt; push Not at hlt
        have hlt_arc : gridPt n j / 2 < Real.arccos (-3 / 4) := by
          have h2 : (1 - c) * Real.pi = Real.arccos (-3 / 4) := by
            have := two_mul_arccos_neg_eq
            have hcpi : c * Real.pi = Real.arccos (3 / 4) := div_mul_cancel₀ _ hpi.ne'
            linarith
          rw [ht_half_eq, ← h2, div_lt_iff₀ hden]; nlinarith
        have hcos : -3 / 4 < Real.cos (gridPt n j / 2) := by
          have hgt := Real.strictAntiOn_cos ht_half_mem
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt_arc
          rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hgt
        apply hpos; rw [f1_gridPt_even n heven, envelopeUpper_def]; linarith
      · right; refine Finset.mem_filter.mpr ⟨hj, hodd, ?_⟩
        by_contra hgt; push Not at hgt
        have hgt_arc : Real.arccos (3 / 4) < gridPt n j / 2 := by
          have hcpi : c * Real.pi = Real.arccos (3 / 4) := div_mul_cancel₀ _ hpi.ne'
          rw [ht_half_eq, ← hcpi, lt_div_iff₀ hden]; nlinarith
        have hcos : Real.cos (gridPt n j / 2) < 3 / 4 := by
          have hlt := Real.strictAntiOn_cos
            ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ht_half_mem hgt_arc
          rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hlt
        apply hpos; rw [f1_gridPt_odd n hodd, envelopeLower_def]; linarith
  set M : ℕ := Nat.floor (c * (2 * (n : ℝ) + 1) / 2) + 1
  have hM_le : (M : ℝ) ≤ c * (2 * (n : ℝ) + 1) / 2 + 1 := by
    simp only [M, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ c * (2 * (n : ℝ) + 1) / 2)]
  have hB_card : B.card ≤ M := by
    simpa using Finset.card_le_card_of_injOn (s := B) (t := Finset.range M) (fun j ↦ j / 2)
      (fun j hj ↦ by
        rcases Finset.mem_filter.mp hj with ⟨_, _, hle⟩
        simp only [Finset.mem_coe, Finset.mem_range, M]
        have hfl : j / 2 ≤ Nat.floor (c * (2 * (n : ℝ) + 1) / 2) := Nat.le_floor <| by
          have h2r : 2 * ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.mul_div_le j 2
          linarith
        omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        rcases (Finset.mem_filter.mp hj₁).2.1 with ⟨k₁, rfl⟩
        rcases (Finset.mem_filter.mp hj₂).2.1 with ⟨k₂, rfl⟩
        dsimp only at heq; omega)
  have hA_card : A.card ≤ M := by
    simpa using Finset.card_le_card_of_injOn (s := A) (t := Finset.range M)
      (fun j ↦ (2 * n - j) / 2)
      (fun j hj ↦ by
        rcases Finset.mem_filter.mp hj with ⟨hjIcc, _, hge⟩
        have hj2 : j ≤ 2 * n := (Finset.mem_Icc.mp hjIcc).2
        simp only [Finset.mem_coe, Finset.mem_range, M]
        have hfl : (2 * n - j) / 2 ≤ Nat.floor (c * (2 * (n : ℝ) + 1) / 2) := Nat.le_floor <| by
          have hsub : ((2 * n - j : ℕ) : ℝ) = 2 * (n : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub hj2]; push_cast; ring
          have h2r : 2 * (((2 * n - j) / 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) - (j : ℝ) := by
            rw [← hsub]; exact_mod_cast Nat.mul_div_le (2 * n - j) 2
          linarith
        omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1le : j₁ ≤ 2 * n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1).2
        have h2le : j₂ ≤ 2 * n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1).2
        rcases (Finset.mem_filter.mp hj₁).2.1 with ⟨k₁, rfl⟩
        rcases (Finset.mem_filter.mp hj₂).2.1 with ⟨k₂, rfl⟩
        dsimp only at heq; omega)
  have hSpos_ge : (1 - c) * (2 * (n : ℝ) + 1) - 3 ≤ (Spos.card : ℝ) := by
    have hIcc : (Finset.Icc 1 (2 * n)).card = 2 * n := by simp
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le Spos (A ∪ B)
    have h3 := Finset.card_union_le A B
    have hnat : (2 * (n : ℝ)) ≤ (Spos.card : ℝ) + (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast (by omega : 2 * n ≤ Spos.card + A.card + B.card)
    have hAr : (A.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hA_card
    have hBr : (B.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hB_card
    linarith
  have hchoose : ∀ j ∈ Spos,
      (∃ u ∈ Set.Ioo (midPt n (j - 1)) (gridPt n j), f1 u n = 0) ∧
      (∃ v ∈ Set.Ioo (gridPt n j) (midPt n j), f1 v n = 0) := fun j hj ↦
    exists_root_f1_of_pos_gridPt (Finset.mem_filter.mp hj).2
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  let rootAngle : ℕ × Bool → ℝ := fun p ↦
    if h : p.1 ∈ Spos then
      if p.2 then (hchoose p.1 h).2.choose else (hchoose p.1 h).1.choose
    else 0
  have hrootAngle_mem : ∀ p ∈ Spos ×ˢ (Finset.univ : Finset Bool),
      f1 (rootAngle p) n = 0 ∧
      (if p.2 then rootAngle p ∈ Set.Ioo (gridPt n p.1) (midPt n p.1)
       else rootAngle p ∈ Set.Ioo (midPt n (p.1 - 1)) (gridPt n p.1)) := by
    intro ⟨j, b⟩ hp
    have hj : j ∈ Spos := (Finset.mem_product.mp hp).1
    cases b <;> simp only [rootAngle, hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨(hchoose j hj).1.choose_spec.2, (hchoose j hj).1.choose_spec.1⟩
    · exact ⟨(hchoose j hj).2.choose_spec.2, (hchoose j hj).2.choose_spec.1⟩
  have hrootAngle_Ioo : ∀ p ∈ Spos ×ˢ (Finset.univ : Finset Bool),
      rootAngle p ∈ Set.Ioo 0 (2 * Real.pi) := by
    intro ⟨j, b⟩ hp
    have hjIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
    have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hmid_pos : 0 < midPt n (j - 1) := by rw [midPt]; positivity
    have hmid_lt : midPt n j < 2 * Real.pi := by
      rw [midPt, div_lt_iff₀ hden]
      have hjr : (j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hjIcc.2
      nlinarith [Real.pi_pos]
    have hm := (hrootAngle_mem (j, b) hp).2
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
    · exact ⟨lt_trans hmid_pos hm.1, lt_trans hm.2 (lt_trans (gridPt_lt_midPt n j) hmid_lt)⟩
    · exact ⟨lt_trans (lt_trans hmid_pos (midPt_pred_lt_gridPt n hjIcc.1)) hm.1,
        lt_trans hm.2 hmid_lt⟩
  have hrootAngle_inj :
      Set.InjOn rootAngle ((Spos ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool)) : Set _) := by
    have horder : ∀ {j₁ j₂ : ℕ} {b₁ b₂ : Bool},
        (j₁, b₁) ∈ Spos ×ˢ (Finset.univ : Finset Bool) →
        (j₂, b₂) ∈ Spos ×ˢ (Finset.univ : Finset Bool) →
        j₁ < j₂ → rootAngle (j₁, b₁) < rootAngle (j₂, b₂) := by
      intro j₁ j₂ b₁ b₂ hp₁ hp₂ hlt
      have hm1 := (hrootAngle_mem (j₁, b₁) hp₁).2
      have hm2 := (hrootAngle_mem (j₂, b₂) hp₂).2
      have h1 : rootAngle (j₁, b₁) < midPt n j₁ := by
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1
        · exact lt_trans hm1.2 (gridPt_lt_midPt n j₁)
        · exact hm1.2
      have h2 : midPt n (j₂ - 1) < rootAngle (j₂, b₂) := by
        cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm2
        · exact hm2.1
        · exact lt_trans (midPt_pred_lt_gridPt n (by omega)) hm2.1
      linarith [midPt_mono n (by omega : j₁ ≤ j₂ - 1)]
    intro ⟨j₁, b₁⟩ hp₁ ⟨j₂, b₂⟩ hp₂ heq
    have hp₁' : (j₁, b₁) ∈ Spos ×ˢ (Finset.univ : Finset Bool) := Finset.mem_coe.mp hp₁
    have hp₂' : (j₂, b₂) ∈ Spos ×ˢ (Finset.univ : Finset Bool) := Finset.mem_coe.mp hp₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (horder hp₁' hp₂' hlt))
    · cases b₁ <;> cases b₂
      · rfl
      · have hm1 := (hrootAngle_mem (j₁, false) hp₁').2
        have hm2 := (hrootAngle_mem (j₁, true) hp₂').2
        simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith [hm1.2, hm2.1]
      · have hm1 := (hrootAngle_mem (j₁, true) hp₁').2
        have hm2 := (hrootAngle_mem (j₁, false) hp₂').2
        simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith [hm1.1, hm2.2]
      · rfl
    · exact absurd heq.symm (ne_of_lt (horder hp₂' hp₁' hgt))
  set Uset : Finset ℂ :=
    (Spos ×ˢ (Finset.univ : Finset Bool)).image (fun p ↦ Complex.exp (Complex.I * rootAngle p))
  have hUset_card : Uset.card = 2 * Spos.card := by
    rw [Finset.card_image_of_injOn]
    · simp [mul_comm]
    · intro p₁ hp₁ p₂ hp₂ heq
      exact hrootAngle_inj hp₁ hp₂
        (exp_I_mul_injOn_Ioo (hrootAngle_Ioo p₁ hp₁) (hrootAngle_Ioo p₂ hp₂) heq)
  have hU_ge_nat : 2 * Spos.card ≤ unimodularRootCount (specializePow n P23InvC) := by
    rw [← hUset_card, unimodularRootCount_eq_sum_rootMultiplicity]
    refine card_le_sum_rootMultiplicity (specializePow_P23InvC_ne_zero hn) _ fun z hz ↦ ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact ⟨(isRoot_specializePow_P23InvC_exp_iff n (rootAngle p)).mpr (hrootAngle_mem p hp).1,
      Complex.norm_exp_I_mul_ofReal _⟩
  have hU_ge : 2 * (Spos.card : ℝ) ≤ (unimodularRootCount (specializePow n P23InvC) : ℝ) := by
    exact_mod_cast hU_ge_nat
  linarith

/-- Explicit quantitative upper bound on `C(P^×_{2,3}(x, x^n))` for every `n ≥ 1`. -/
theorem nonunimodularRatio_specializePow_P23InvC_le {n : ℕ} (hn : 1 ≤ n) :
    nonunimodularRatio (specializePow n P23InvC) ≤
      Real.arccos (3 / 4) / Real.pi + 6 / (4 * (n : ℝ) + 2) := by
  have hdeg := natDegree_specializePow_P23InvC hn
  rw [nonunimodularRatio_eq_one_sub_unimodular (by omega), hdeg]
  have hden : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  rw [show ((4 * n + 2 : ℕ) : ℝ) = 4 * (n : ℝ) + 2 by push_cast; ring]
  have hU := unimodularRootCount_specializePow_P23InvC_ge hn
  have hdiv : (1 - Real.arccos (3 / 4) / Real.pi) - 6 / (4 * (n : ℝ) + 2) ≤
      (unimodularRootCount (specializePow n P23InvC) : ℝ) / (4 * (n : ℝ) + 2) := by
    rw [le_div_iff₀ hden]
    have hmul : ((1 - Real.arccos (3 / 4) / Real.pi) - 6 / (4 * (n : ℝ) + 2)) *
        (4 * (n : ℝ) + 2) = (1 - Real.arccos (3 / 4) / Real.pi) * (4 * (n : ℝ) + 2) - 6 := by
      field_simp [hden.ne']
    linarith
  linarith

/-- Asymptotic upper bound on `C(P^×_{2,3}(x, x^n))`. -/
theorem eventually_nonunimodularRatio_P23InvC_le :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      nonunimodularRatio (specializePow n P23InvC) ≤ Real.arccos (3 / 4) / Real.pi + ε := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (Nat.ceil (2 / ε) + 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : Nat.ceil (2 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : 2 / ε < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
    (by exact_mod_cast (by omega : Nat.ceil (2 / ε) < n))
  have h6 : 6 / (4 * (n : ℝ) + 2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 < ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp hnr]
    nlinarith
  linarith [nonunimodularRatio_specializePow_P23InvC_le hn1]

end UnimodularUpperBound


section MainTheorem

/-- Theorem `\ref{MainTh}` of `arXiv:2509.01015`: the nonunimodular zero ratio of
`P^×_{2,3}(x, x^n)` converges to `arccos(3 / 4) / π`. -/
theorem hasLimitRatio_P23InvC : HasLimitRatio P23InvC (Real.arccos (3 / 4) / Real.pi) := by
  rw [hasLimitRatio_iff, Metric.tendsto_atTop]
  intro ε hε
  have hle := eventually_nonunimodularRatio_P23InvC_le (ε / 2) (by positivity)
  have hge := eventually_le_nonunimodularRatio_P23InvC (ε / 2) (by positivity)
  rw [Filter.eventually_atTop] at hle hge
  rcases hle with ⟨N₁, hN₁⟩
  rcases hge with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The exact limit ratio `LC(P^×_{2,3}) = arccos(3 / 4) / π`. -/
theorem limitRatio_P23InvC : limitRatio P23InvC = Real.arccos (3 / 4) / Real.pi :=
  hasLimitRatio_P23InvC.limitRatio_eq

end MainTheorem

section NumericalAndSpecialization

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : 0 ≤ f 0) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t).deriv]; exact hf' t (le_of_lt (by simpa using ht)))
  exact le_trans hf0 (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa [show (3 : ℝ) * t ^ 2 / 6 = t ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 t).div_const 6
      exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub h1))
    (by simp) (fun t _ ↦ by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]) hx
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
        simpa [show (4 : ℝ) * t ^ 3 / 24 = t ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 t).div_const 24
      refine (((hasDerivAt_const t (1 : ℝ)).sub h1).add h2 |>.sub
        (Real.hasDerivAt_cos t)).congr_deriv ?_; ring)
    (by simp) (fun t ht ↦ by linarith [sin_ge_sub_cube ht]) hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        simpa [show (3 : ℝ) * t ^ 2 / 6 = t ^ 2 / 2 by ring] using
          (hasDerivAt_pow 3 t).div_const 6
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t := by
        simpa [show (5 : ℝ) * t ^ 4 / 120 = t ^ 4 / 24 by ring] using
          (hasDerivAt_pow 5 t).div_const 120
      exact (((hasDerivAt_id t).sub h1).add h2).sub (Real.hasDerivAt_sin t))
    (by simp) (fun t ht ↦ by linarith [cos_le_taylor4 ht]) hx
  linarith

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
        simpa [show (4 : ℝ) * t ^ 3 / 24 = t ^ 3 / 6 by ring] using
          (hasDerivAt_pow 4 t).div_const 24
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 720) (t ^ 5 / 120) t := by
        simpa [show (6 : ℝ) * t ^ 5 / 720 = t ^ 5 / 120 by ring] using
          (hasDerivAt_pow 6 t).div_const 720
      refine ((Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub h1).add h2).sub h3)).congr_deriv ?_; ring)
    (by simp) (fun t ht ↦ by linarith [sin_le_taylor5 ht]) hx
  linarith

/-- Numerical enclosure `0.23 < arccos(3 / 4) / π < 0.231` confirming the approximation
`0.230053456...` in Theorem `\ref{MainTh}` of `arXiv:2509.01015`. -/
theorem arccos_three_fourths_div_pi_bounds :
    (0.23 : ℝ) < Real.arccos (3 / 4) / Real.pi ∧
      Real.arccos (3 / 4) / Real.pi < (0.231 : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_d4
  constructor
  · rw [lt_div_iff₀ hpi]
    have hcos_gt : (3 / 4 : ℝ) < Real.cos 0.7226 := by
      linarith [taylor6_le_cos (x := (0.7226 : ℝ)) (by norm_num),
        show (3 / 4 : ℝ) < 1 - (0.7226 : ℝ) ^ 2 / 2 + (0.7226 : ℝ) ^ 4 / 24 -
          (0.7226 : ℝ) ^ 6 / 720 by norm_num]
    have harc_gt : (0.7226 : ℝ) < Real.arccos (3 / 4) := by
      rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 0.7226) (by linarith)]
      exact Real.arccos_lt_arccos (by norm_num) hcos_gt (Real.cos_le_one _)
    linarith
  · rw [div_lt_iff₀ hpi]
    have hcos_lt : Real.cos 0.7256 < (3 / 4 : ℝ) := by
      linarith [cos_le_taylor4 (x := (0.7256 : ℝ)) (by norm_num),
        show 1 - (0.7256 : ℝ) ^ 2 / 2 + (0.7256 : ℝ) ^ 4 / 24 < (3 / 4 : ℝ) by norm_num]
    have harc_lt : Real.arccos (3 / 4) < (0.7256 : ℝ) := by
      rw [← Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 0.7256) (by linarith)]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt (by norm_num)
    linarith

/-- Explicit specialization `P^×_{2,3}(x, x^{60})` from Section 3.2 of `arXiv:2509.01015`. -/
theorem specializePow_P23Inv_60 :
    specializePow 60 P23Inv =
      Polynomial.X ^ 242 + Polynomial.X ^ 182 + Polynomial.X ^ 181 +
        Polynomial.X ^ 121 + Polynomial.X ^ 61 + Polynomial.X ^ 60 + 1 := by
  rw [specializePow_P23Inv]
  ring

/-- The specialization `P^×_{2,3}(x, x^{60})` over `ℂ` has degree `242`. -/
theorem natDegree_specializePow_P23InvC_60 :
    (specializePow 60 P23InvC).natDegree = 242 :=
  natDegree_specializePow_P23InvC (by omega)

private lemma arccos_three_fourths_lt_29_pi_div_121 :
    Real.arccos (3 / 4) < 29 * Real.pi / 121 := by
  have hpi_gt := Real.pi_gt_d4
  have hpi_pos := Real.pi_pos
  set x₀ : ℝ := 29 * 3.1415 / 121
  have hx₀_lt : x₀ < 29 * Real.pi / 121 := by
    rw [show x₀ = 29 * 3.1415 / 121 from rfl, div_lt_div_iff_of_pos_right (by norm_num)]
    nlinarith
  have hcos_x₀ : Real.cos x₀ < 3 / 4 := by
    have htay := cos_le_taylor4 (x := x₀) (by simp only [x₀]; positivity)
    have hnum : 1 - x₀ ^ 2 / 2 + x₀ ^ 4 / 24 < (3 / 4 : ℝ) := by simp only [x₀]; norm_num
    linarith
  have hcos_lt : Real.cos (29 * Real.pi / 121) < 3 / 4 := by
    have hdec := Real.strictAntiOn_cos ⟨by simp only [x₀]; positivity, by simp only [x₀]; linarith⟩
      ⟨by positivity, by linarith⟩ hx₀_lt
    linarith
  rw [← Real.arccos_cos (x := 29 * Real.pi / 121) (by positivity) (by linarith)]
  exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt (by norm_num)

private lemma unimodularRootCount_ge_of_pos_gridPt {n : ℕ} (hn : 1 ≤ n) (T : Finset ℕ)
    (hT_sub : ∀ j ∈ T, j ∈ Finset.Icc 1 (2 * n))
    (hT_pos : ∀ j ∈ T, 0 < f1 (gridPt n j) n) :
    2 * T.card + 2 ≤ unimodularRootCount (specializePow n P23InvC) := by
  classical
  have hchoose : ∀ j ∈ T,
      (∃ u ∈ Set.Ioo (midPt n (j - 1)) (gridPt n j), f1 u n = 0) ∧
      (∃ v ∈ Set.Ioo (gridPt n j) (midPt n j), f1 v n = 0) := fun j hj ↦
    exists_root_f1_of_pos_gridPt (hT_pos j hj) (Finset.mem_Icc.mp (hT_sub j hj)).1
  let rootAngle : ℕ × Bool → ℝ := fun p ↦
    if h : p.1 ∈ T then
      if p.2 then (hchoose p.1 h).2.choose else (hchoose p.1 h).1.choose
    else 0
  have hmem : ∀ p ∈ T ×ˢ (Finset.univ : Finset Bool),
      f1 (rootAngle p) n = 0 ∧
      (if p.2 then rootAngle p ∈ Set.Ioo (gridPt n p.1) (midPt n p.1)
       else rootAngle p ∈ Set.Ioo (midPt n (p.1 - 1)) (gridPt n p.1)) := by
    intro ⟨j, b⟩ hp
    have hj : j ∈ T := (Finset.mem_product.mp hp).1
    cases b <;> simp only [rootAngle, hj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨(hchoose j hj).1.choose_spec.2, (hchoose j hj).1.choose_spec.1⟩
    · exact ⟨(hchoose j hj).2.choose_spec.2, (hchoose j hj).2.choose_spec.1⟩
  have hbounds : ∀ p ∈ T ×ˢ (Finset.univ : Finset Bool),
      midPt n 0 < rootAngle p ∧ rootAngle p < midPt n (2 * n) := by
    intro ⟨j, b⟩ hp
    have hjIcc := Finset.mem_Icc.mp (hT_sub j (Finset.mem_product.mp hp).1)
    have hlo_m : midPt n 0 ≤ midPt n (j - 1) := midPt_mono n (Nat.zero_le _)
    have hhi_m : midPt n j ≤ midPt n (2 * n) := midPt_mono n hjIcc.2
    have hm := (hmem (j, b) hp).2
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
    · exact ⟨lt_of_le_of_lt hlo_m hm.1,
        lt_of_lt_of_le (lt_trans hm.2 (gridPt_lt_midPt n j)) hhi_m⟩
    · exact ⟨lt_of_le_of_lt hlo_m (lt_trans (midPt_pred_lt_gridPt n hjIcc.1) hm.1),
        lt_of_lt_of_le hm.2 hhi_m⟩
  have hmid0_pos : 0 < midPt n 0 := by rw [midPt]; positivity
  have hmid_le : midPt n 0 ≤ midPt n (2 * n) := midPt_mono n (Nat.zero_le _)
  have hmid2n_lt : midPt n (2 * n) < 2 * Real.pi := by
    rw [midPt, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_pos]
  have hmid0_lt_2pi : midPt n 0 < 2 * Real.pi := lt_of_le_of_lt hmid_le hmid2n_lt
  have hmid2n_pos : 0 < midPt n (2 * n) := lt_of_lt_of_le hmid0_pos hmid_le
  have hinj :
      Set.InjOn rootAngle ((T ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool)) : Set _) := by
    have horder : ∀ {j₁ j₂ : ℕ} {b₁ b₂ : Bool},
        (j₁, b₁) ∈ T ×ˢ (Finset.univ : Finset Bool) →
        (j₂, b₂) ∈ T ×ˢ (Finset.univ : Finset Bool) →
        j₁ < j₂ → rootAngle (j₁, b₁) < rootAngle (j₂, b₂) := by
      intro j₁ j₂ b₁ b₂ hp₁ hp₂ hlt
      have hm1 := (hmem (j₁, b₁) hp₁).2
      have hm2 := (hmem (j₂, b₂) hp₂).2
      have h1 : rootAngle (j₁, b₁) < midPt n j₁ := by
        cases b₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm1
        · exact lt_trans hm1.2 (gridPt_lt_midPt n j₁)
        · exact hm1.2
      have h2 : midPt n (j₂ - 1) < rootAngle (j₂, b₂) := by
        cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm2
        · exact hm2.1
        · exact lt_trans (midPt_pred_lt_gridPt n (by omega)) hm2.1
      linarith [midPt_mono n (by omega : j₁ ≤ j₂ - 1)]
    intro ⟨j₁, b₁⟩ hp₁ ⟨j₂, b₂⟩ hp₂ heq
    have hp₁' := Finset.mem_coe.mp hp₁
    have hp₂' := Finset.mem_coe.mp hp₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (horder hp₁' hp₂' hlt))
    · cases b₁ <;> cases b₂
      · rfl
      · have hm1 := (hmem (j₁, false) hp₁').2
        have hm2 := (hmem (j₁, true) hp₂').2
        simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith [hm1.2, hm2.1]
      · have hm1 := (hmem (j₁, true) hp₁').2
        have hm2 := (hmem (j₁, false) hp₂').2
        simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2; linarith [hm1.1, hm2.2]
      · rfl
    · exact absurd heq.symm (ne_of_lt (horder hp₂' hp₁' hgt))
  obtain ⟨r₀, hr₀_oo, hr₀⟩ := intermediate_value_Ioo' hmid0_pos.le
    (continuous_f1_left n).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f1 (midPt n 0) n) (f1 0 n) by
      rw [f1_midPt, f1_def]; simp; norm_num)
  have hf1_2pi : f1 (2 * Real.pi) n = 7 := by
    rw [f1_def,
      show (2 * (n : ℝ) + 1) * (2 * Real.pi) = ((2 * n + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      show ((n : ℝ) + 1) * (2 * Real.pi) = ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi, Real.cos_nat_mul_two_pi, Real.cos_nat_mul_two_pi]
    norm_num
  obtain ⟨r₁, hr₁_oo, hr₁⟩ := intermediate_value_Ioo hmid2n_lt.le
    (continuous_f1_left n).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (f1 (midPt n (2 * n)) n) (f1 (2 * Real.pi) n) by
      rw [f1_midPt, hf1_2pi]; norm_num)
  set U0 : Finset ℂ :=
    (T ×ˢ (Finset.univ : Finset Bool)).image (fun p ↦ Complex.exp (Complex.I * rootAngle p))
  have hU0_card : U0.card = 2 * T.card := by
    rw [Finset.card_image_of_injOn]
    · simp [mul_comm]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hb1 := hbounds p₁ hp₁
      have hb2 := hbounds p₂ hp₂
      exact hinj hp₁ hp₂ (exp_I_mul_injOn_Ioo
        ⟨lt_trans hmid0_pos hb1.1, lt_trans hb1.2 hmid2n_lt⟩
        ⟨lt_trans hmid0_pos hb2.1, lt_trans hb2.2 hmid2n_lt⟩ heq)
  set z₀ : ℂ := Complex.exp (Complex.I * r₀)
  set z₁ : ℂ := Complex.exp (Complex.I * r₁)
  have hz₀_notMem : z₀ ∉ U0 := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, heq⟩
    have hb := hbounds p hp
    have hr_eq := exp_I_mul_injOn_Ioo ⟨hr₀_oo.1, lt_trans hr₀_oo.2 hmid0_lt_2pi⟩
      ⟨lt_trans hmid0_pos hb.1, lt_trans hb.2 hmid2n_lt⟩ heq.symm
    linarith [hr₀_oo.2, hb.1]
  have hz₁_notMem : z₁ ∉ U0 := by
    intro hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, heq⟩
    have hb := hbounds p hp
    have hr_eq := exp_I_mul_injOn_Ioo ⟨lt_trans hmid2n_pos hr₁_oo.1, hr₁_oo.2⟩
      ⟨lt_trans hmid0_pos hb.1, lt_trans hb.2 hmid2n_lt⟩ heq.symm
    linarith [hr₁_oo.1, hb.2]
  have hz₀_ne_z₁ : z₀ ≠ z₁ := fun heq ↦ by
    have hr_eq := exp_I_mul_injOn_Ioo ⟨hr₀_oo.1, lt_trans hr₀_oo.2 hmid0_lt_2pi⟩
      ⟨lt_trans hmid2n_pos hr₁_oo.1, hr₁_oo.2⟩ heq
    linarith [hr₀_oo.2, hr₁_oo.1]
  set Uall : Finset ℂ := insert z₀ (insert z₁ U0)
  have hUall_card : Uall.card = 2 * T.card + 2 := by
    simp only [Uall]
    rw [Finset.card_insert_of_notMem (by simp [hz₀_ne_z₁, hz₀_notMem]),
      Finset.card_insert_of_notMem hz₁_notMem, hU0_card]
  rw [← hUall_card, unimodularRootCount_eq_sum_rootMultiplicity]
  refine card_le_sum_rootMultiplicity (specializePow_P23InvC_ne_zero hn) _ fun z hz ↦ ?_
  simp only [Uall, Finset.mem_insert] at hz
  rcases hz with rfl | rfl | hz0
  · exact ⟨(isRoot_specializePow_P23InvC_exp_iff n r₀).mpr hr₀, Complex.norm_exp_I_mul_ofReal r₀⟩
  · exact ⟨(isRoot_specializePow_P23InvC_exp_iff n r₁).mpr hr₁, Complex.norm_exp_I_mul_ofReal r₁⟩
  · rcases Finset.mem_image.mp hz0 with ⟨p, hp, rfl⟩
    exact ⟨(isRoot_specializePow_P23InvC_exp_iff n (rootAngle p)).mpr (hmem p hp).1,
      Complex.norm_exp_I_mul_ofReal _⟩

private lemma le_unimodularRootCount_specializePow_P23InvC_60 :
    186 ≤ unimodularRootCount (specializePow 60 P23InvC) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc29 := arccos_three_fourths_lt_29_pi_div_121
  let Teven : Finset ℕ := (Finset.range 46).image (fun m ↦ 2 * (m + 1))
  let Todd : Finset ℕ := (Finset.range 46).image (fun m ↦ 2 * m + 29)
  let T : Finset ℕ := Teven ∪ Todd
  have hTeven_card : Teven.card = 46 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hTodd_card : Todd.card = 46 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hdisj_T : Disjoint Teven Todd := by
    rw [Finset.disjoint_left]
    intro j hje hjo
    rcases Finset.mem_image.mp hje with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hjo with ⟨m₂, _, heq⟩
    omega
  have hT_card : T.card = 92 := by
    rw [Finset.card_union_of_disjoint hdisj_T, hTeven_card, hTodd_card]
  have hT_sub : ∀ j ∈ T, j ∈ Finset.Icc 1 (2 * 60) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hje | hjo
    · rcases Finset.mem_image.mp hje with ⟨m, hm, rfl⟩
      have hm_lt : m < 46 := Finset.mem_range.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hjo with ⟨m, hm, rfl⟩
      have hm_lt : m < 46 := Finset.mem_range.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hT_pos : ∀ j ∈ T, 0 < f1 (gridPt 60 j) ((60 : ℕ) : ℝ) := by
    intro j hj
    rcases Finset.mem_union.mp hj with hje | hjo
    · rcases Finset.mem_image.mp hje with ⟨m, hm, rfl⟩
      have hm_lt : m < 46 := Finset.mem_range.mp hm
      have hev : Even (2 * (m + 1)) := ⟨m + 1, by ring⟩
      rw [f1_gridPt_even 60 hev, envelopeUpper_def]
      have hhalf : gridPt 60 (2 * (m + 1)) / 2 = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi / 121 := by
        rw [gridPt]; push_cast; ring
      have hj92 : ((2 * (m + 1) : ℕ) : ℝ) ≤ 92 := by exact_mod_cast (by omega : 2 * (m + 1) ≤ 92)
      have hlt_neg : gridPt 60 (2 * (m + 1)) / 2 < Real.arccos (-3 / 4) := by
        have harc_neg : Real.pi - Real.arccos (3 / 4) = Real.arccos (-3 / 4) := by
          linarith [two_mul_arccos_neg_eq]
        have h1 : ((2 * (m + 1) : ℕ) : ℝ) * Real.pi / 121 ≤ 92 * Real.pi / 121 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj92 hpi.le) (by norm_num)
        rw [hhalf, ← harc_neg]
        linarith
      have hcos : -3 / 4 < Real.cos (gridPt 60 (2 * (m + 1)) / 2) := by
        have hgt := Real.strictAntiOn_cos
          ⟨by rw [hhalf]; positivity, le_trans hlt_neg.le (Real.arccos_le_pi _)⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hlt_neg
        rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hgt
      linarith
    · rcases Finset.mem_image.mp hjo with ⟨m, hm, rfl⟩
      have hm_lt : m < 46 := Finset.mem_range.mp hm
      have hodd : Odd (2 * m + 29) := ⟨m + 14, by omega⟩
      rw [f1_gridPt_odd 60 hodd, envelopeLower_def]
      have hhalf : gridPt 60 (2 * m + 29) / 2 = ((2 * m + 29 : ℕ) : ℝ) * Real.pi / 121 := by
        rw [gridPt]; push_cast; ring
      have hj29 : (29 : ℝ) ≤ ((2 * m + 29 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 29 ≤ 2 * m + 29)
      have hj119 : ((2 * m + 29 : ℕ) : ℝ) ≤ 119 := by
        exact_mod_cast (by omega : 2 * m + 29 ≤ 119)
      have hgt_arc : Real.arccos (3 / 4) < gridPt 60 (2 * m + 29) / 2 := by
        have h1 : 29 * Real.pi / 121 ≤ ((2 * m + 29 : ℕ) : ℝ) * Real.pi / 121 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj29 hpi.le) (by norm_num)
        rw [hhalf]; linarith
      have hcos : Real.cos (gridPt 60 (2 * m + 29) / 2) < 3 / 4 := by
        have hle_pi : gridPt 60 (2 * m + 29) / 2 ≤ Real.pi := by
          rw [hhalf, div_le_iff₀ (by norm_num)]
          linarith [mul_le_mul_of_nonneg_right hj119 hpi.le]
        have hlt := Real.strictAntiOn_cos
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
          ⟨by rw [hhalf]; positivity, hle_pi⟩
          hgt_arc
        rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hlt
      linarith
  have hge := unimodularRootCount_ge_of_pos_gridPt (n := 60) (by omega) T hT_sub hT_pos
  rw [hT_card] at hge
  exact hge

/-- Exact external root count of `P^×_{2,3}(x, x^{60})` (Section 3.2, line 818):
`O(P^×_{2,3}(x, x^{60})) = 28`. -/
theorem externalRootCount_specializePow_P23InvC_60 :
    externalRootCount (specializePow 60 P23InvC) = 28 := by
  have hIO := internalRootCount_eq_externalRootCount_of_isSelfReciprocal
    (isSelfReciprocal_specializePow_P23InvC (n := 60) (by omega))
    (specializePow_P23InvC_ne_zero (by omega))
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount
    (specializePow 60 P23InvC)
  rw [natDegree_specializePow_P23InvC_60] at hsum
  have hO := le_externalRootCount_specializePow_P23InvC_60
  have hU := le_unimodularRootCount_specializePow_P23InvC_60
  omega

/-- Exact internal root count of `P^×_{2,3}(x, x^{60})` (Section 3.2, line 818):
`I(P^×_{2,3}(x, x^{60})) = 28`. -/
theorem internalRootCount_specializePow_P23InvC_60 :
    internalRootCount (specializePow 60 P23InvC) = 28 := by
  rw [internalRootCount_eq_externalRootCount_of_isSelfReciprocal
    (isSelfReciprocal_specializePow_P23InvC (n := 60) (by omega))
    (specializePow_P23InvC_ne_zero (by omega)),
    externalRootCount_specializePow_P23InvC_60]

/-- Exact unimodular root count of `P^×_{2,3}(x, x^{60})` (Section 3.2, lines 817–818):
`U(P^×_{2,3}(x, x^{60})) = 186 = 242 - 2 · 28`. -/
theorem unimodularRootCount_specializePow_P23InvC_60 :
    unimodularRootCount (specializePow 60 P23InvC) = 186 := by
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount
    (specializePow 60 P23InvC)
  rw [natDegree_specializePow_P23InvC_60, internalRootCount_specializePow_P23InvC_60,
    externalRootCount_specializePow_P23InvC_60] at hsum
  omega

/-- Exact nonunimodular zero ratio of `P^×_{2,3}(x, x^{60})` (Section 3.2, line 818):
`C(P^×_{2,3}(x, x^{60})) = 2 · 28 / 242 = 28 / 121`. -/
theorem nonunimodularRatio_specializePow_P23InvC_60 :
    nonunimodularRatio (specializePow 60 P23InvC) = 2 * 28 / 242 := by
  rw [nonunimodularRatio_eq_two_mul_externalRootCount
    (isSelfReciprocal_specializePow_P23InvC (n := 60) (by omega))
    (specializePow_P23InvC_ne_zero (by omega)),
    externalRootCount_specializePow_P23InvC_60, natDegree_specializePow_P23InvC_60]
  norm_num

/-- Numerical enclosure `0.2314 < C(P^×_{2,3}(x, x^{60})) < 0.2315` confirming
`2 · 28 / 242 ≈ 0.2314049587` in Section 3.2 (line 818) of `arXiv:2509.01015`. -/
theorem nonunimodularRatio_specializePow_P23InvC_60_bounds :
    (0.2314 : ℝ) < nonunimodularRatio (specializePow 60 P23InvC) ∧
      nonunimodularRatio (specializePow 60 P23InvC) < (0.2315 : ℝ) := by
  rw [nonunimodularRatio_specializePow_P23InvC_60]
  constructor <;> norm_num

end NumericalAndSpecialization

end Papers.arxiv_2509_01015
