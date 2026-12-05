module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21379.MainTheorem

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Dirac

/-!
# Isolation Spacing Counterexamples (`arXiv:2504.21379`, Erratum 1)

Machine-checked counterexamples on genuine `IsPiecewiseLaw` models witnessing the isolation spacing
discrepancy (`0 < λ_T < δ_T` vs `λ_T ≤ δ_T / 3`) in compiled
`main_arxiv.tex` (`arXiv:2504.21379`):

Section 2.1 (line 396) and Section 3.1 (line 607) specify only `0 < λ_T < δ_T`, whereas Appendix B
Step 1.1 (line 1674) uses `λ_T ≤ δ_T / 3`. When `N = 2`, `r = [0, δ, 2δ, 3δ]`, `λ = δ - 1`, and
`X` switches `Dirac 0 → Dirac 1 → Dirac 0`, NPID detects `r₁` on `[1, 2δ - 1]` and restarts on
`[2δ - 1, 3δ]`, leaving only two points of the middle segment so `r₂` goes undetected for every
Carlstein mean-dominant norm `L`.

## Main declarations

* `Papers.arxiv_2504_21379.nonparamCusum_eq_zero_of_const`
* `Papers.arxiv_2504_21379.err1Signal`, `err1SegDist`
* `Papers.arxiv_2504_21379.erratum_isolation_spacing_finite`
* `Papers.arxiv_2504_21379.erratum_isolation_spacing_concrete`
* `Papers.arxiv_2504_21379.erratum_isolation_spacing_asymptotic`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379`, lines 396, 607, 1674).

## Formalization Notes

Documents and witnesses Erratum 1 in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2504_21379

/-! ### 1. Constant-Segment CUSUM Vanishing and Erratum 1 Signal -/

section ErratumIsolationSpacing

private lemma sum_Icc_indicator_eq_card {X : ℕ → ℝ} {a b : ℕ} {u : ℝ} (hab : a ≤ b + 1)
    (hle : ∀ t ∈ Finset.Icc a b, X t ≤ u) :
    ∑ t ∈ Finset.Icc a b, (if X t ≤ u then (1 : ℝ) else 0) = ((b + 1 - a : ℕ) : ℝ) := by
  have heq : ∑ t ∈ Finset.Icc a b, (if X t ≤ u then (1 : ℝ) else 0) =
      ∑ _ ∈ Finset.Icc a b, (1 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦ by simp [hle t ht]
  have _ := hab
  rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]

/-- On any interval `[s, e]` where `X` takes a constant value `c`, `nonparamCusum X s b e u = 0`
for every split `s ≤ b < e` and threshold `u : ℝ`. -/
theorem nonparamCusum_eq_zero_of_const {X : ℕ → ℝ} {s b e : ℕ} {c : ℝ}
    (hsb : s ≤ b) (hbe : b < e) (hconst : ∀ t ∈ Finset.Icc s e, X t = c) (u : ℝ) :
    nonparamCusum X s b e u = 0 := by
  rw [nonparamCusum_def]
  by_cases hu : c ≤ u
  · have hL : ∑ t ∈ Finset.Icc s b, (if X t ≤ u then (1 : ℝ) else 0) =
        ((b - s + 1 : ℕ) : ℝ) := by
      rw [sum_Icc_indicator_eq_card (by omega) fun t ht ↦ by
        rw [hconst t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1,
          (Finset.mem_Icc.1 ht).2.trans hbe.le⟩)]
        exact hu]
      exact_mod_cast (show b + 1 - s = b - s + 1 by omega)
    have hR : ∑ t ∈ Finset.Icc (b + 1) e, (if X t ≤ u then (1 : ℝ) else 0) =
        ((e - b : ℕ) : ℝ) := by
      rw [sum_Icc_indicator_eq_card (by omega) fun t ht ↦ by
        rw [hconst t (Finset.mem_Icc.mpr ⟨hsb.trans (by
          have := (Finset.mem_Icc.1 ht).1; omega), (Finset.mem_Icc.1 ht).2⟩)]
        exact hu]
      exact_mod_cast (show e + 1 - (b + 1) = e - b by omega)
    rw [hL, hR]
    have hbal := cusum_weights_balanced (s := s) hbe
    linarith [mul_comm ((b - s + 1 : ℕ) : ℝ)
        √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))),
      mul_comm ((e - b : ℕ) : ℝ)
        √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))]
  · have hL : ∑ t ∈ Finset.Icc s b, (if X t ≤ u then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have ht0 := hconst t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1,
          (Finset.mem_Icc.1 ht).2.trans hbe.le⟩)
        simp [ht0, hu]
    have hR : ∑ t ∈ Finset.Icc (b + 1) e, (if X t ≤ u then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have ht0 := hconst t (Finset.mem_Icc.mpr ⟨hsb.trans (by
          have := (Finset.mem_Icc.1 ht).1; omega), (Finset.mem_Icc.1 ht).2⟩)
        simp [ht0, hu]
    rw [hL, hR, mul_zero, mul_zero, sub_zero]

/-- Deterministic 3-segment signal switching `0 → 1 → 0` across `[1, 3δ]`. -/
def err1Signal (δ t : ℕ) : ℝ :=
  if δ + 1 ≤ t ∧ t ≤ 2 * δ then 1 else 0

/-- Segment laws `(Dirac 0, Dirac 1, Dirac 0)` matching `err1Signal`. -/
def err1SegDist (k : ℕ) : Measure ℝ :=
  if k = 2 then Measure.dirac 1 else Measure.dirac 0

private lemma err1_cdf_zero (k : ℕ) :
    cdf (err1SegDist k) 0 = if k = 2 then 0 else 1 := by
  dsimp only [err1SegDist]
  split_ifs
  · simp only [TauCeti.Probability.cdf_dirac]; norm_num
  · simp only [TauCeti.Probability.cdf_dirac, le_rfl, ↓reduceIte]

private lemma err1_abs_segJump_zero {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    |segJump err1SegDist j 0| = 1 := by
  rw [segJump_def, err1_cdf_zero, err1_cdf_zero]
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> norm_num

private lemma err1_isPiecewiseLaw {δ : ℕ} (hδ : 1 ≤ δ) :
    IsPiecewiseLaw (Measure.dirac ()) (fun t _ ↦ err1Signal δ t) (3 * δ) 2 (fun k ↦ k * δ)
      err1SegDist := by
  refine ⟨⟨by simp, by simp, fun k _ ↦ by dsimp only; rw [Nat.add_mul, one_mul]; omega⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ _
    dsimp only [err1SegDist]
    split_ifs <;> infer_instance
  · intro k hk1 hk2 hEq
    have hcdf := congrArg (fun ν ↦ cdf ν 0) hEq
    rw [err1_cdf_zero, err1_cdf_zero] at hcdf
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num at hcdf
  · intro _ _ _; exact measurable_const
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hall : ∀ i ∈ S, err1Signal δ (i.val + 1) ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ err1Signal δ (i.val + 1)) ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
      have hterm : ∀ i ∈ S,
          Measure.dirac () ((fun _ : Unit ↦ err1Signal δ (i.val + 1)) ⁻¹' sets i) = 1 := by
        intro i hi
        have hpre : (fun _ : Unit ↦ err1Signal δ (i.val + 1)) ⁻¹' sets i = Set.univ := by
          ext ⟨⟩; simp [hall i hi]
        rw [hpre, measure_univ]
      rw [hinter, measure_univ, Finset.prod_eq_one hterm]
    · push Not at hall
      obtain ⟨i0, hi0S, hi0_not⟩ := hall
      have hpre0 : (fun _ : Unit ↦ err1Signal δ (i0.val + 1)) ⁻¹' sets i0 = ∅ := by
        ext ⟨⟩; simp [hi0_not]
      have hinter : (⋂ i ∈ S, (fun _ : Unit ↦ err1Signal δ (i.val + 1)) ⁻¹' sets i) = ∅ :=
        Set.eq_empty_of_subset_empty (hpre0 ▸ Set.biInter_subset_of_mem hi0S)
      rw [hinter, measure_empty, Finset.prod_eq_zero hi0S (by rw [hpre0, measure_empty])]
  · intro k hk1 hk2 t hlo hhi
    rw [Measure.map_const, measure_univ, one_smul]
    dsimp only at hlo hhi
    dsimp only [err1SegDist, err1Signal]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · have : ¬ (δ + 1 ≤ t ∧ t ≤ 2 * δ) := by omega
      rw [ite_eq_right this]; rfl
    · have : δ + 1 ≤ t ∧ t ≤ 2 * δ := by omega
      rw [ite_eq_left this]; rfl
    · have : ¬ (δ + 1 ≤ t ∧ t ≤ 2 * δ) := by omega
      rw [ite_eq_right this]; rfl

private lemma cusum_weights_le_one {s b e : ℕ} (hsb : s ≤ b) (hbe : b < e) :
    √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) ≤ 1 ∧
    √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) ≤ 1 := by
  let wL := √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  let wR := √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  have hsum := cusum_weights_sq_sum hsb hbe
  change ((b - s + 1 : ℕ) : ℝ) * wL ^ 2 + ((e - b : ℕ) : ℝ) * wR ^ 2 = 1 at hsum
  have hl1 : (1 : ℝ) ≤ ((b - s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - s + 1)
  have hr1 : (1 : ℝ) ≤ ((e - b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ e - b)
  have hwL_sq : wL ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg wR, mul_nonneg (by positivity : (0 : ℝ) ≤ ((e - b : ℕ) : ℝ))
      (sq_nonneg wR)]
  have hwR_sq : wR ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg wL, mul_nonneg (by positivity : (0 : ℝ) ≤ ((b - s + 1 : ℕ) : ℝ))
      (sq_nonneg wL)]
  constructor
  · exact le_of_sq_le_sq (by linarith) zero_le_one
  · exact le_of_sq_le_sq (by linarith) zero_le_one

private lemma err1_tail_cusum_abs_le_two {δ s b e : ℕ} (hδ : 2 ≤ δ) (hs : 2 * δ - 1 ≤ s)
    (hsb : s ≤ b) (hbe : b < e) (_he : e ≤ 3 * δ) (u : ℝ) :
    |nonparamCusum (err1Signal δ) s b e u| ≤ 2 := by
  rw [nonparamCusum_def]
  by_cases hu0 : u < 0
  · have hL : ∑ t ∈ Finset.Icc s b, (if err1Signal δ t ≤ u then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have hle : ¬ err1Signal δ t ≤ u := by dsimp only [err1Signal]; split_ifs <;> linarith
        exact ite_eq_right hle
    have hR : ∑ t ∈ Finset.Icc (b + 1) e, (if err1Signal δ t ≤ u then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        have hle : ¬ err1Signal δ t ≤ u := by dsimp only [err1Signal]; split_ifs <;> linarith
        exact ite_eq_right hle
    rw [hL, hR, mul_zero, mul_zero, sub_zero, abs_zero]
    norm_num
  · by_cases hu1 : 1 ≤ u
    · have hL : ∑ t ∈ Finset.Icc s b, (if err1Signal δ t ≤ u then (1 : ℝ) else 0) =
          ((b - s + 1 : ℕ) : ℝ) := by
        rw [sum_Icc_indicator_eq_card (by omega) fun t _ ↦ by
          dsimp only [err1Signal]
          split_ifs <;> linarith]
        exact_mod_cast (show b + 1 - s = b - s + 1 by omega)
      have hR : ∑ t ∈ Finset.Icc (b + 1) e, (if err1Signal δ t ≤ u then (1 : ℝ) else 0) =
          ((e - b : ℕ) : ℝ) := by
        rw [sum_Icc_indicator_eq_card (by omega) fun t _ ↦ by
          dsimp only [err1Signal]
          split_ifs <;> linarith]
        exact_mod_cast (show e + 1 - (b + 1) = e - b by omega)
      rw [hL, hR]
      have hbal := cusum_weights_balanced (s := s) hbe
      rw [show √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
            ((b - s + 1 : ℕ) : ℝ) -
          √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) *
            ((e - b : ℕ) : ℝ) = 0 by linarith, abs_zero]
      norm_num
    · have hu_lo : 0 ≤ u := not_lt.mp hu0
      have hu_hi : u < 1 := not_le.mp hu1
      have hterm : ∀ t : ℕ, (if err1Signal δ t ≤ u then (1 : ℝ) else 0) =
          1 - err1Signal δ t := fun t ↦ by
        by_cases hmid : δ + 1 ≤ t ∧ t ≤ 2 * δ
        · have hs1 : err1Signal δ t = 1 := ite_eq_left hmid
          rw [hs1, ite_eq_right (not_le.mpr hu_hi), sub_self]
        · have hs0 : err1Signal δ t = 0 := ite_eq_right hmid
          rw [hs0, ite_eq_left hu_lo, sub_zero]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        mul_one, show b + 1 - s = b - s + 1 by omega, show e + 1 - (b + 1) = e - b by omega]
      have hbal := cusum_weights_balanced (s := s) hbe
      set wL := √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
      set wR := √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
      have heq_sub :
          wL * (((b - s + 1 : ℕ) : ℝ) - ∑ t ∈ Finset.Icc s b, err1Signal δ t) -
            wR * (((e - b : ℕ) : ℝ) - ∑ t ∈ Finset.Icc (b + 1) e, err1Signal δ t) =
          wR * (∑ t ∈ Finset.Icc (b + 1) e, err1Signal δ t) -
            wL * (∑ t ∈ Finset.Icc s b, err1Signal δ t) := by
        have hbal' : ((b - s + 1 : ℕ) : ℝ) * wL = ((e - b : ℕ) : ℝ) * wR := hbal
        linarith
      rw [heq_sub]
      have hsum_bd : ∀ S : Finset ℕ, (∀ t ∈ S, 2 * δ - 1 ≤ t) →
          ∑ t ∈ S, err1Signal δ t ≤ 2 := by
        intro S hS
        have hsub : S.filter (fun t ↦ t = 2 * δ - 1 ∨ t = 2 * δ) ⊆ {2 * δ - 1, 2 * δ} := by
          intro t ht
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
          exact ht.2
        have hsum_eq : ∑ t ∈ S, err1Signal δ t =
            ∑ _ ∈ S.filter (fun t ↦ t = 2 * δ - 1 ∨ t = 2 * δ), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_ge := hS t ht
          dsimp only [err1Signal]
          split_ifs with h1 h2 h3
          · rfl
          · exfalso; apply h2; omega
          · exfalso; apply h1; omega
          · rfl
        rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (S.filter (fun t ↦ t = 2 * δ - 1 ∨ t = 2 * δ)).card ≤ 2 :=
          (Finset.card_le_card hsub).trans Finset.card_le_two
        exact_mod_cast hcard
      have hsL : ∑ t ∈ Finset.Icc s b, err1Signal δ t ≤ 2 :=
        hsum_bd _ fun t ht ↦ hs.trans (Finset.mem_Icc.1 ht).1
      have hsR : ∑ t ∈ Finset.Icc (b + 1) e, err1Signal δ t ≤ 2 :=
        hsum_bd _ fun t ht ↦ hs.trans (hsb.trans (by have := (Finset.mem_Icc.1 ht).1; omega))
      have hsL0 : 0 ≤ ∑ t ∈ Finset.Icc s b, err1Signal δ t :=
        Finset.sum_nonneg fun _ _ ↦ by dsimp only [err1Signal]; split_ifs <;> norm_num
      have hsR0 : 0 ≤ ∑ t ∈ Finset.Icc (b + 1) e, err1Signal δ t :=
        Finset.sum_nonneg fun _ _ ↦ by dsimp only [err1Signal]; split_ifs <;> norm_num
      obtain ⟨hwL1, hwR1⟩ := cusum_weights_le_one hsb hbe
      have hA : wR * (∑ t ∈ Finset.Icc (b + 1) e, err1Signal δ t) ≤ 2 :=
        (mul_le_mul_of_nonneg_right hwR1 hsR0).trans (by linarith)
      have hB : wL * (∑ t ∈ Finset.Icc s b, err1Signal δ t) ≤ 2 :=
        (mul_le_mul_of_nonneg_right hwL1 hsL0).trans (by linarith)
      have hA0 : 0 ≤ wR * (∑ t ∈ Finset.Icc (b + 1) e, err1Signal δ t) :=
        mul_nonneg (Real.sqrt_nonneg _) hsR0
      have hB0 : 0 ≤ wL * (∑ t ∈ Finset.Icc s b, err1Signal δ t) :=
        mul_nonneg (Real.sqrt_nonneg _) hsL0
      rw [abs_le]
      constructor <;> linarith

private lemma err1_npid_tail_nil {δ : ℕ} {zeta : ℝ} (hδ : 4 ≤ δ) (hzeta : 2 < zeta)
    (L : MeanDominantNorm (Fin (3 * δ))) :
    npid (err1Signal δ) (3 * δ) (2 * δ - 1) (3 * δ) (δ - 1) zeta L = [] := by
  have hse : 2 * δ - 1 < 3 * δ := by omega
  have hnone : firstDetection (err1Signal δ) (3 * δ) (2 * δ - 1) (3 * δ) (δ - 1) zeta L = none := by
    rw [firstDetection_def, List.find?_eq_none]
    rintro ⟨isR, s', e'⟩ hp
    simp only [decide_eq_true_eq, not_and, not_lt]
    intro hs'e'
    have hsub : 2 * δ - 1 ≤ s' ∧ e' ≤ 3 * δ := by
      suffices h : ∀ R L_ep, (∀ x ∈ R, 2 * δ - 1 < x ∧ x ≤ 3 * δ) →
          (∀ y ∈ L_ep, 2 * δ - 1 ≤ y ∧ y < 3 * δ) →
          (isR, s', e') ∈ interleaveIntervals (2 * δ - 1) (3 * δ) R L_ep →
          2 * δ - 1 ≤ s' ∧ e' ≤ 3 * δ from
        h _ _ (fun _ hx ↦ mem_rightEndpoints_bounds hse hx)
          (fun _ hy ↦ mem_leftEndpoints_bounds hse hy) hp
      intro R
      induction R with
      | nil =>
        intro L_ep _ hL hp'
        induction L_ep with
        | nil => simp at hp'
        | cons y ys ih =>
          simp only [interleaveIntervals_nil_cons, List.mem_cons, Prod.mk.injEq] at hp'
          rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
          · exact ⟨(hL s' List.mem_cons_self).1, le_rfl⟩
          · exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail
      | cons x xs ihR =>
        intro L_ep hR hL hp'
        cases L_ep with
        | nil =>
          simp only [interleaveIntervals_cons_nil, List.mem_cons, Prod.mk.injEq] at hp'
          rcases hp' with ⟨rfl, rfl, rfl⟩ | htail
          · exact ⟨le_rfl, (hR e' List.mem_cons_self).2⟩
          · exact ihR [] (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
              (fun _ h ↦ by simp at h) htail
        | cons y ys =>
          simp only [interleaveIntervals_cons_cons, List.mem_cons, Prod.mk.injEq] at hp'
          rcases hp' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | htail
          · exact ⟨le_rfl, (hR e' List.mem_cons_self).2⟩
          · exact ⟨(hL s' List.mem_cons_self).1, le_rfl⟩
          · exact ihR ys (fun z hz ↦ hR z (List.mem_cons_of_mem x hz))
              (fun z hz ↦ hL z (List.mem_cons_of_mem y hz)) htail
    set bStar := intervalArgmax (err1Signal δ) (3 * δ) s' e' L
    have hbStar := intervalArgmax_mem (X := err1Signal δ) (T := 3 * δ) (L := L) hs'e'
    rw [aggregation_def]
    have hle2 : L (aggVec (err1Signal δ) (3 * δ) s' bStar e') ≤ 2 := by
      refine L.le_of_forall_abs_le (by norm_num) fun i ↦ ?_
      rw [aggVec_apply]
      exact err1_tail_cusum_abs_le_two (by omega) hsub.1 hbStar.1 hbStar.2 hsub.2 _
    exact hle2.trans hzeta.le
  exact npid_eq_nil_of_none hse hnone

/-- **Erratum 1 Finite-Sample Theorem:** Whenever `4 ≤ δ`, `2 < zeta`, and
`zeta < (2 / 3) * √(δ (δ - 1) / (2δ - 1))`, running NPID with `λ = δ - 1` (`0 < λ < δ`) detects
only a single change-point (`length = 1 ≠ 2`) for every Carlstein mean-dominant norm `L`. -/
theorem erratum_isolation_spacing_finite {δ : ℕ} (hδ : 4 ≤ δ) {zeta : ℝ} (hzeta2 : 2 < zeta)
    (hzeta_hi : zeta < (2 / 3 : ℝ) * √(((δ : ℝ) * ((δ - 1 : ℕ) : ℝ)) / ((2 * δ - 1 : ℕ) : ℝ)))
    (L : MeanDominantNorm (Fin (3 * δ))) :
    1 ≤ δ - 1 ∧ δ - 1 < minSpacing 2 (fun k ↦ k * δ) ∧
      (npidSorted (err1Signal δ) (3 * δ) (δ - 1) zeta L).length = 1 := by
  have hminSp : minSpacing 2 (fun k ↦ k * δ) = δ := by
    refine le_antisymm
      ((minSpacing_le (N := 2) (r := fun k ↦ k * δ) le_rfl (by omega)).trans_eq
        (by simp [segSpacing_def]))
      (le_minSpacing_iff.mpr fun j hj1 _ ↦ ?_)
    rw [segSpacing_def, ← Nat.sub_mul, show j - (j - 1) = 1 by omega, one_mul]
  have hK4 : 4 ≤ numBlocks (3 * δ) (δ - 1) := by
    rw [numBlocks_def]
    refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
    omega
  set K := numBlocks (3 * δ) (δ - 1)
  have hrange2 : List.range' 1 K = 1 :: 2 :: List.range' 3 (K - 2) := by
    have hK_eq : K = (K - 2) + 2 := by omega
    rw [hK_eq]
    simp [List.range'_succ]
  have hR_eq : ∃ R_tail, rightEndpoints (3 * δ) (δ - 1) 1 (3 * δ) =
      δ :: (2 * δ - 1) :: R_tail := by
    rw [rightEndpoints_def, hrange2, List.map_cons, List.map_cons, List.filter_cons,
      List.filter_cons]
    have hg1 : rightGridPoint (3 * δ) (δ - 1) 1 = δ := by
      rw [rightGridPoint_def]
      exact (Nat.min_eq_left (by omega : 1 * (δ - 1) + 1 ≤ 3 * δ)).trans (by omega)
    have hg2 : rightGridPoint (3 * δ) (δ - 1) 2 = 2 * δ - 1 := by
      rw [rightGridPoint_def]
      exact (Nat.min_eq_left (by omega : 2 * (δ - 1) + 1 ≤ 3 * δ)).trans (by omega)
    rw [hg1, hg2]
    have hc1 : decide (1 < δ ∧ δ < 3 * δ) = true := decide_eq_true ⟨by omega, by omega⟩
    have hc2 : decide (1 < 2 * δ - 1 ∧ 2 * δ - 1 < 3 * δ) = true :=
      decide_eq_true ⟨by omega, by omega⟩
    simp only [hc1, hc2, ↓reduceIte, List.cons_append]
    exact ⟨_, rfl⟩
  have hL_eq : ∃ L_tail, leftEndpoints (3 * δ) (δ - 1) 1 (3 * δ) = (2 * δ + 1) :: L_tail := by
    rw [leftEndpoints_def, hrange2, List.map_cons, List.filter_cons]
    have hg1 : leftGridPoint (3 * δ) (δ - 1) 1 = 2 * δ + 1 := by
      rw [leftGridPoint_def]
      simp only [show ¬ (3 * δ ≤ 1 * (δ - 1) + 1) by omega, ↓reduceIte]
      omega
    rw [hg1]
    have hc1 : decide (1 < 2 * δ + 1 ∧ 2 * δ + 1 < 3 * δ) = true :=
      decide_eq_true ⟨by omega, by omega⟩
    simp only [hc1, ↓reduceIte, List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨R_tail, hR⟩ := hR_eq
  obtain ⟨L_tail, hL⟩ := hL_eq
  have hint : ∃ tail, interleaveIntervals 1 (3 * δ) (rightEndpoints (3 * δ) (δ - 1) 1 (3 * δ))
      (leftEndpoints (3 * δ) (δ - 1) 1 (3 * δ)) =
      (true, 1, δ) :: (false, 2 * δ + 1, 3 * δ) :: (true, 1, 2 * δ - 1) :: tail := by
    rw [hR, hL, interleaveIntervals_cons_cons]
    cases L_tail with
    | nil => rw [interleaveIntervals_cons_nil]; exact ⟨_, rfl⟩
    | cons y ys => rw [interleaveIntervals_cons_cons]; exact ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ := hint
  have h1_le : aggregation (err1Signal δ) (3 * δ) 1 δ L
      (intervalArgmax (err1Signal δ) (3 * δ) 1 δ L) ≤ zeta := by
    have h1lt : 1 < δ := by omega
    set bStar := intervalArgmax (err1Signal δ) (3 * δ) 1 δ L
    have hbStar := intervalArgmax_mem (X := err1Signal δ) (T := 3 * δ) (L := L) h1lt
    have hzero : aggVec (err1Signal δ) (3 * δ) 1 bStar δ = 0 := by
      ext i
      rw [aggVec_apply]
      refine nonparamCusum_eq_zero_of_const hbStar.1 hbStar.2 (c := 0) (fun t ht ↦ ?_) _
      have ht_le := (Finset.mem_Icc.1 ht).2
      dsimp only [err1Signal]
      split_ifs with hbad
      · exfalso; omega
      · rfl
    rw [aggregation_def, hzero, L.map_zero]
    linarith
  have h2_le : aggregation (err1Signal δ) (3 * δ) (2 * δ + 1) (3 * δ) L
      (intervalArgmax (err1Signal δ) (3 * δ) (2 * δ + 1) (3 * δ) L) ≤ zeta := by
    have h2lt : 2 * δ + 1 < 3 * δ := by omega
    set bStar := intervalArgmax (err1Signal δ) (3 * δ) (2 * δ + 1) (3 * δ) L
    have hbStar := intervalArgmax_mem (X := err1Signal δ) (T := 3 * δ) (L := L) h2lt
    have hzero : aggVec (err1Signal δ) (3 * δ) (2 * δ + 1) bStar (3 * δ) = 0 := by
      ext i
      rw [aggVec_apply]
      refine nonparamCusum_eq_zero_of_const hbStar.1 hbStar.2 (c := 0) (fun t ht ↦ ?_) _
      have ht_ge := (Finset.mem_Icc.1 ht).1
      dsimp only [err1Signal]
      split_ifs with hbad
      · exfalso; omega
      · rfl
    rw [aggregation_def, hzero, L.map_zero]
    linarith
  have h3_gt : zeta < aggregation (err1Signal δ) (3 * δ) 1 (2 * δ - 1) L
      (intervalArgmax (err1Signal δ) (3 * δ) 1 (2 * δ - 1) L) := by
    have h3lt : 1 < 2 * δ - 1 := by omega
    have hmax := le_aggregation_intervalArgmax (X := err1Signal δ) (T := 3 * δ) (L := L) h3lt
      (b := δ) (by omega) (by omega)
    have hcusum0 : nonparamCusum (err1Signal δ) 1 δ (2 * δ - 1) 0 =
        √(((δ : ℝ) * ((δ - 1 : ℕ) : ℝ)) / ((2 * δ - 1 : ℕ) : ℝ)) := by
      rw [nonparamCusum_def]
      have hL_sum : ∑ t ∈ Finset.Icc 1 δ, (if err1Signal δ t ≤ 0 then (1 : ℝ) else 0) =
          (δ : ℝ) := by
        rw [sum_Icc_indicator_eq_card (by omega) fun t ht ↦ by
          have hhi := (Finset.mem_Icc.1 ht).2
          dsimp only [err1Signal]
          have hnot : ¬ (δ + 1 ≤ t ∧ t ≤ 2 * δ) := by omega
          rw [ite_eq_right hnot]]
        exact_mod_cast (show δ + 1 - 1 = δ by omega)
      have hR_sum : ∑ t ∈ Finset.Icc (δ + 1) (2 * δ - 1),
          (if err1Signal δ t ≤ 0 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.1 ht
          dsimp only [err1Signal]
          have : δ + 1 ≤ t ∧ t ≤ 2 * δ := by omega
          simp [this]
      rw [hL_sum, hR_sum, mul_zero, sub_zero, show 2 * δ - 1 - δ = δ - 1 by omega,
        show δ - 1 + 1 = δ by omega, show 2 * δ - 1 - 1 + 1 = 2 * δ - 1 by omega]
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_nn : (0 : ℝ) ≤ ((δ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2d_pos : (0 : ℝ) < ((2 * δ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq :
          (√(((δ - 1 : ℕ) : ℝ) / ((δ : ℝ) * ((2 * δ - 1 : ℕ) : ℝ))) * (δ : ℝ)) ^ 2 =
            (√(((δ : ℝ) * ((δ - 1 : ℕ) : ℝ)) / ((2 * δ - 1 : ℕ) : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hδ_pos.ne', h2d_pos.ne']
      exact (Real.sqrt_sq (by positivity)).symm.trans
        ((congrArg Real.sqrt hsq).trans (Real.sqrt_sq (by positivity)))
    set s₀ := √(((δ : ℝ) * ((δ - 1 : ℕ) : ℝ)) / ((2 * δ - 1 : ℕ) : ℝ))
    have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg _
    have hagg_at_δ : (2 / 3 : ℝ) * s₀ ≤ aggregation (err1Signal δ) (3 * δ) 1 (2 * δ - 1) L δ := by
      rw [aggregation_def]
      refine (L.mean_le _).trans' ?_
      rw [Fintype.card_fin]
      have hcoord_le :
          ∑ i : Fin (3 * δ), (if i.val < δ ∨ 2 * δ ≤ i.val then s₀ else 0) ≤
            ∑ i : Fin (3 * δ), |aggVec (err1Signal δ) (3 * δ) 1 δ (2 * δ - 1) i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · rw [aggVec_apply]
          have hsig0 : err1Signal δ (i.val + 1) = 0 := by
            dsimp only [err1Signal]
            simp only [ite_eq_right_iff, and_imp]
            intro h1 h2
            exfalso
            omega
          rw [hsig0, hcusum0, abs_of_nonneg hs₀_nn]
        · exact abs_nonneg _
      have hsum_val :
          ∑ i : Fin (3 * δ), (if i.val < δ ∨ 2 * δ ≤ i.val then s₀ else 0) =
            (2 * (δ : ℝ)) * s₀ := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < δ ∨ 2 * δ ≤ k then s₀ else 0) (3 * δ)]
        rw [show 3 * δ = δ + (δ + δ) by omega, Finset.sum_range_add, Finset.sum_range_add]
        have hS1 : ∑ k ∈ Finset.range δ, (if k < δ ∨ 2 * δ ≤ k then s₀ else 0) =
            (δ : ℝ) * s₀ := by
          have heq : ∑ k ∈ Finset.range δ, (if k < δ ∨ 2 * δ ≤ k then s₀ else 0) =
              ∑ _ ∈ Finset.range δ, s₀ :=
            Finset.sum_congr rfl fun k hk ↦ by simp [Or.inl (Finset.mem_range.mp hk)]
          rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hS2 : ∑ k ∈ Finset.range δ,
            (if δ + k < δ ∨ 2 * δ ≤ δ + k then s₀ else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk' := Finset.mem_range.mp hk
            have hnot : ¬ (δ + k < δ ∨ 2 * δ ≤ δ + k) := by omega
            exact ite_eq_right hnot
        have hS3 : ∑ k ∈ Finset.range δ,
            (if δ + (δ + k) < δ ∨ 2 * δ ≤ δ + (δ + k) then s₀ else 0) = (δ : ℝ) * s₀ := by
          have heq : ∑ k ∈ Finset.range δ,
              (if δ + (δ + k) < δ ∨ 2 * δ ≤ δ + (δ + k) then s₀ else 0) =
              ∑ _ ∈ Finset.range δ, s₀ :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hy : 2 * δ ≤ δ + (δ + k) := by omega
              simp [Or.inr hy]
          rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hS1, hS2, hS3]
        ring
      have hsum_ge : (2 * (δ : ℝ)) * s₀ ≤
          ∑ i : Fin (3 * δ), |aggVec (err1Signal δ) (3 * δ) 1 δ (2 * δ - 1) i| :=
        hsum_val.symm.trans_le hcoord_le
      have hδ_ne : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (2 / 3 : ℝ) * s₀
          = ((3 * δ : ℕ) : ℝ)⁻¹ * ((2 * (δ : ℝ)) * s₀) := by
            push_cast
            field_simp [hδ_ne]
        _ ≤ ((3 * δ : ℕ) : ℝ)⁻¹ *
              ∑ i : Fin (3 * δ), |aggVec (err1Signal δ) (3 * δ) 1 δ (2 * δ - 1) i| :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg _))
    linarith [hmax, hagg_at_δ, hzeta_hi]
  have hfd : firstDetection (err1Signal δ) (3 * δ) 1 (3 * δ) (δ - 1) zeta L =
      some (true, 1, 2 * δ - 1) := by
    rw [firstDetection_def, htail, List.find?_cons]
    have hp1 : decide (1 < δ ∧ zeta < aggregation (err1Signal δ) (3 * δ) 1 δ L
        (intervalArgmax (err1Signal δ) (3 * δ) 1 δ L)) = false := by
      simp [not_lt.mpr h1_le]
    have hp2 : decide (2 * δ + 1 < 3 * δ ∧ zeta < aggregation (err1Signal δ) (3 * δ)
        (2 * δ + 1) (3 * δ) L (intervalArgmax (err1Signal δ) (3 * δ) (2 * δ + 1) (3 * δ) L)) =
        false := by
      simp [not_lt.mpr h2_le]
    have hp3 : decide (1 < 2 * δ - 1 ∧ zeta < aggregation (err1Signal δ) (3 * δ) 1 (2 * δ - 1) L
        (intervalArgmax (err1Signal δ) (3 * δ) 1 (2 * δ - 1) L)) = true := by
      simp [show 1 < 2 * δ - 1 by omega, h3_gt]
    simp only [hp1, hp2, hp3, List.find?_cons]
  refine ⟨by omega, by rw [hminSp]; omega, ?_⟩
  rw [npidSorted_def, npid_eq_cons_true (by omega : 1 < 3 * δ) hfd, err1_npid_tail_nil hδ hzeta2 L,
    (List.mergeSort_perm _ _).length_eq, List.length_singleton]

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have hhalf_pos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hlt2 : Real.exp (1 / 2) < 2 := by
    have hprod : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2)
          < Real.exp (-1 / 2) * Real.exp (1 / 2) := mul_lt_mul_of_pos_right hhalf hhalf_pos
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith [hhalf_pos]

private lemma two_lt_log_of_ge_sixteen {T : ℕ} (hT : 16 ≤ T) : 2 < Real.log (T : ℝ) := by
  have hexp2 : Real.exp 2 < 16 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    nlinarith [Real.exp_pos (1 : ℝ), exp_one_lt_four]
  have hT_gt : Real.exp 2 < (T : ℝ) := hexp2.trans_le (by exact_mod_cast hT)
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < T))).mpr hT_gt

private lemma log_three_mul_four_pow_lt (n : ℕ) :
    Real.log ((3 * 4 ^ (n + 2) : ℕ) : ℝ) < 2 * ((n + 3 : ℕ) : ℝ) := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h4e : (4 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    nlinarith
  have hTlt : ((3 * 4 ^ (n + 2) : ℕ) : ℝ) < Real.exp (2 * ((n + 3 : ℕ) : ℝ)) := by
    have hpow : (4 : ℝ) ^ (n + 2) < (Real.exp 2) ^ (n + 2) :=
      pow_lt_pow_left₀ h4e (by norm_num) (by omega)
    have h3lt : (3 : ℝ) < Real.exp 2 := lt_trans (by norm_num) h4e
    have hexp : Real.exp (2 * ((n + 3 : ℕ) : ℝ)) = Real.exp 2 * (Real.exp 2) ^ (n + 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_lt_mul' h3lt.le hpow (by positivity) (Real.exp_pos 2)
  exact (Real.log_lt_iff_lt_exp (by positivity)).mpr hTlt

private lemma sqrt_log_eventually_lt_pow (A : ℝ) (_hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * √(2 * ((n + 3 : ℕ) : ℝ)) < (2 : ℝ) ^ (n + 2) := by
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbig : ∀ᶠ n : ℕ in atTop, 2 * A ^ 2 < (2 : ℝ) ^ n :=
    hpow_atTop.eventually (eventually_gt_atTop (2 * A ^ 2))
  filter_upwards [hbig] with n hn
  have h_lin : ∀ k : ℕ, k + 3 ≤ 2 ^ (k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ']
      have hk4 : 4 ≤ 2 ^ (k + 2) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hlin_r : ((n + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast h_lin n
  have h2n_lt : 2 * A ^ 2 * ((n + 3 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) := by
    have h2 : 2 * A ^ 2 < (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc 2 * A ^ 2 * ((n + 3 : ℕ) : ℝ)
        < (2 : ℝ) ^ (n + 2) * ((n + 3 : ℕ) : ℝ) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ ≤ (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) := mul_le_mul_of_nonneg_left hlin_r (by positivity)
  have hsq : (A * √(2 * ((n + 3 : ℕ) : ℝ))) ^ 2 < ((2 : ℝ) ^ (n + 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def err1ConcreteDelta : ℕ := 10 ^ 8
private def err1ConcreteT : ℕ := 3 * err1ConcreteDelta
private def err1ConcreteN : ℕ := 2
private def err1Concreter (k : ℕ) : ℕ := k * err1ConcreteDelta
private def err1ConcreteLam : ℕ := err1ConcreteDelta - 1

/-- **Erratum 1 Concrete Counterexample (`δ = 10^8`, `λ = δ - 1`, `L = L_∞`):**
At `T = 3 * 10^8`, `N = 2`, `λ = δ - 1`, and `ζ_T = C₁_const √(log T)`, every hypothesis of
`npid_finiteSample_consistency` except `3 * λ ≤ δ` holds, yet `npidSorted` detects only `1`
change-point instead of `2`. -/
theorem erratum_isolation_spacing_concrete :
    let δ : ℕ := 10 ^ 8
    let T : ℕ := 3 * δ
    let N : ℕ := 2
    let r : ℕ → ℕ := fun k ↦ k * δ
    let lam : ℕ := δ - 1
    let P : Measure Unit := Measure.dirac ()
    let X : ℕ → Unit → ℝ := fun t _ ↦ err1Signal δ t
    let L : MeanDominantNorm (Fin T) := lInfMeanDominantNorm (Fin T)
    let C_tilde : ℕ → ℝ := fun _ ↦ 2 / 3
    let gamma : ℕ → ℝ := fun _ ↦ 1
    let zeta : ℝ := C₁_const * √(Real.log T)
    IsPiecewiseLaw P X T N r err1SegDist ∧
      13 ≤ T ∧ 1 ≤ N ∧ 1 ≤ lam ∧ lam < minSpacing N r ∧
      (∀ j, 1 ≤ j → j ≤ N → 0 < C_tilde j) ∧
      (∀ j, 1 ≤ j → j ≤ N → 0 < gamma j) ∧
      (∀ j, 1 ≤ j → j ≤ N →
        P.real {ω | L (fun i ↦ segJump err1SegDist j (X (i.val + 1) ω)) <
          C_tilde j / gamma j} = 0) ∧
      (∀ hN' : 1 ≤ N,
        C_under_const * √(Real.log T) ≤ minSignalStrength N hN' r C_tilde gamma) ∧
      C₁_const * √(Real.log T) ≤ zeta ∧
      (∀ hN' : 1 ≤ N,
        zeta < C₂_const * minSignalStrength N hN' r C_tilde gamma) ∧
      P.real {ω | (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N} = 0 := by
  change
    let P : Measure Unit := Measure.dirac ()
    let X : ℕ → Unit → ℝ := fun t _ ↦ err1Signal err1ConcreteDelta t
    let L : MeanDominantNorm (Fin err1ConcreteT) := lInfMeanDominantNorm (Fin err1ConcreteT)
    let C_tilde : ℕ → ℝ := fun _ ↦ 2 / 3
    let gamma : ℕ → ℝ := fun _ ↦ 1
    let zeta : ℝ := C₁_const * √(Real.log err1ConcreteT)
    IsPiecewiseLaw P X err1ConcreteT err1ConcreteN err1Concreter err1SegDist ∧
      13 ≤ err1ConcreteT ∧ 1 ≤ err1ConcreteN ∧ 1 ≤ err1ConcreteLam ∧
      err1ConcreteLam < minSpacing err1ConcreteN err1Concreter ∧
      (∀ j, 1 ≤ j → j ≤ err1ConcreteN → 0 < C_tilde j) ∧
      (∀ j, 1 ≤ j → j ≤ err1ConcreteN → 0 < gamma j) ∧
      (∀ j, 1 ≤ j → j ≤ err1ConcreteN →
        P.real {ω | L (fun i ↦ segJump err1SegDist j (X (i.val + 1) ω)) <
          C_tilde j / gamma j} = 0) ∧
      (∀ hN' : 1 ≤ err1ConcreteN,
        C_under_const * √(Real.log err1ConcreteT) ≤
          minSignalStrength err1ConcreteN hN' err1Concreter C_tilde gamma) ∧
      C₁_const * √(Real.log err1ConcreteT) ≤ zeta ∧
      (∀ hN' : 1 ≤ err1ConcreteN,
        zeta < C₂_const * minSignalStrength err1ConcreteN hN' err1Concreter C_tilde gamma) ∧
      P.real {ω |
        (npidSorted (fun t ↦ X t ω) err1ConcreteT err1ConcreteLam zeta L).length =
          err1ConcreteN} = 0
  dsimp only
  have hδ_val : err1ConcreteDelta = 10 ^ 8 := rfl
  have hT_val : err1ConcreteT = 3 * err1ConcreteDelta := rfl
  have hN_val : err1ConcreteN = 2 := rfl
  have hlam_val : err1ConcreteLam = err1ConcreteDelta - 1 := rfl
  have hδ4 : 4 ≤ err1ConcreteDelta := by rw [hδ_val]; norm_num
  have hTpos : 0 < err1ConcreteT := by rw [hT_val]; omega
  let P : Measure Unit := Measure.dirac ()
  let X : ℕ → Unit → ℝ := fun t _ ↦ err1Signal err1ConcreteDelta t
  let L : MeanDominantNorm (Fin err1ConcreteT) := lInfMeanDominantNorm (Fin err1ConcreteT)
  let C_tilde : ℕ → ℝ := fun _ ↦ 2 / 3
  let gamma : ℕ → ℝ := fun _ ↦ 1
  let zeta : ℝ := C₁_const * √(Real.log err1ConcreteT)
  have hLaw : IsPiecewiseLaw P X err1ConcreteT err1ConcreteN err1Concreter err1SegDist :=
    err1_isPiecewiseLaw (δ := err1ConcreteDelta) (by omega)
  have hsp : ∀ j, 1 ≤ j → segSpacing err1Concreter j = err1ConcreteDelta := fun j hj1 ↦ by
    rw [segSpacing_def, err1Concreter, err1Concreter, ← Nat.sub_mul,
      show j - (j - 1) = 1 by omega, one_mul]
  have hms_eq : ∀ hN' : 1 ≤ err1ConcreteN,
      minSignalStrength err1ConcreteN hN' err1Concreter C_tilde gamma = 20000 / 3 := by
    intro hN'
    have hconst : ∀ j, 1 ≤ j →
        C_tilde j * √(min (segSpacing err1Concreter j) (segSpacing err1Concreter (j + 1)) : ℝ) /
          gamma j = 20000 / 3 := by
      intro j hj1
      rw [hsp j hj1, hsp (j + 1) (by omega), min_self]
      have hsq : √(err1ConcreteDelta : ℝ) = 10000 := by
        rw [hδ_val, show ((10 ^ 8 : ℕ) : ℝ) = (10000 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      dsimp only [C_tilde, gamma]
      rw [hsq]
      norm_num
    refine le_antisymm ?_ ?_
    · exact (minSignalStrength_le hN' err1Concreter C_tilde gamma le_rfl hN').trans_eq
        (hconst 1 le_rfl)
    · rw [minSignalStrength_def, Finset.le_inf'_iff]
      intro j hj
      exact (hconst j (Finset.mem_Icc.mp hj).1).ge
  have hlog_lt6 : √(Real.log err1ConcreteT) < 6 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hTlt : (err1ConcreteT : ℝ) < Real.exp 29 := by
      have h1 : (err1ConcreteT : ℝ) < (2 : ℝ) ^ 29 := by rw [hT_val, hδ_val]; norm_num
      have h2 : (2 : ℝ) ^ 29 < (Real.exp 1) ^ 29 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
      have h3 : (Real.exp 1) ^ 29 = Real.exp 29 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hloglt : Real.log err1ConcreteT < 29 :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr hTlt
    have hsq : √(Real.log err1ConcreteT) ^ 2 < (6 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ err1ConcreteT)))]
      linarith
    nlinarith [Real.sqrt_nonneg (Real.log err1ConcreteT)]
  have hlog_gt1 : 1 < √(Real.log err1ConcreteT) := by
    have hlt2 := two_lt_log_of_ge_sixteen (T := err1ConcreteT) (by rw [hT_val]; omega)
    have hsq : (1 : ℝ) ^ 2 < √(Real.log err1ConcreteT) ^ 2 := by
      rw [Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ err1ConcreteT)))]
      linarith
    nlinarith [Real.sqrt_nonneg (Real.log err1ConcreteT)]
  have hzeta2 : 2 < zeta := by
    dsimp only [zeta]
    rw [C₁_const_def]
    linarith
  have hzeta_hi : zeta < (2 / 3 : ℝ) *
      √(((err1ConcreteDelta : ℝ) * ((err1ConcreteDelta - 1 : ℕ) : ℝ)) /
        ((2 * err1ConcreteDelta - 1 : ℕ) : ℝ)) := by
    have hdiv_ge : (5000 : ℝ) ^ 2 ≤
        ((err1ConcreteDelta : ℝ) * ((err1ConcreteDelta - 1 : ℕ) : ℝ)) /
          ((2 * err1ConcreteDelta - 1 : ℕ) : ℝ) := by
      rw [hδ_val]
      norm_num
    have h5000 : (5000 : ℝ) ≤
        √(((err1ConcreteDelta : ℝ) * ((err1ConcreteDelta - 1 : ℕ) : ℝ)) /
          ((2 * err1ConcreteDelta - 1 : ℕ) : ℝ)) := by
      simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5000)] using Real.sqrt_le_sqrt hdiv_ge
    dsimp only [zeta]
    rw [C₁_const_def]
    linarith
  have hfin := erratum_isolation_spacing_finite hδ4 hzeta2 hzeta_hi L
  have hsig_zero : ∀ j, 1 ≤ j → j ≤ err1ConcreteN →
      P.real {ω | L (fun i ↦ segJump err1SegDist j (X (i.val + 1) ω)) <
        C_tilde j / gamma j} = 0 := by
    intro j hj1 hjN
    rw [hN_val] at hjN
    have hge1 : 1 ≤ L (fun i ↦ segJump err1SegDist j (X (i.val + 1) ())) := by
      dsimp only [L]
      rw [lInfMeanDominantNorm_apply]
      have hX1 : err1Signal err1ConcreteDelta 1 = 0 := by
        dsimp only [err1Signal]
        exact ite_eq_right
          (by omega : ¬ (err1ConcreteDelta + 1 ≤ 1 ∧ 1 ≤ 2 * err1ConcreteDelta))
      have h0 : |segJump err1SegDist j (X (0 + 1) ())| = 1 := by
        dsimp only [X]
        rw [Nat.zero_add, hX1]
        exact err1_abs_segJump_zero hj1 hjN
      have hle := le_ciSup
        (f := fun i : Fin err1ConcreteT ↦ |segJump err1SegDist j (X (i.val + 1) ())|)
        (Finite.bddAbove_range _) ⟨0, hTpos⟩
      exact h0.ge.trans hle
    have hset : {ω : Unit | L (fun i ↦ segJump err1SegDist j (X (i.val + 1) ω)) <
        C_tilde j / gamma j} = ∅ := by
      ext ⟨⟩
      dsimp only [C_tilde, gamma]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith
    rw [hset, measureReal_empty]
  have hlen_ne : P.real {ω : Unit |
      (npidSorted (fun t ↦ X t ω) err1ConcreteT err1ConcreteLam zeta L).length =
        err1ConcreteN} = 0 := by
    have hset : {ω : Unit |
        (npidSorted (fun t ↦ X t ω) err1ConcreteT err1ConcreteLam zeta L).length =
          err1ConcreteN} = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h1 : (npidSorted (fun t ↦ X t ()) err1ConcreteT err1ConcreteLam zeta L).length = 1 :=
        hfin.2.2
      rw [h1, hN_val]
      omega
    rw [hset, measureReal_empty]
  have hzeta_lt : ∀ hN' : 1 ≤ err1ConcreteN,
      zeta < C₂_const * minSignalStrength err1ConcreteN hN' err1Concreter C_tilde gamma := by
    intro hN'
    rw [hms_eq hN', C₂_const_def, C_under_const_def]
    dsimp only [zeta]
    rw [C₁_const_def]
    have h6_lt : √6 < 3 := by
      have hsq : √6 ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    have h6_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
    have hinv6 : (1 : ℝ) / 3 < 1 / √6 := one_div_lt_one_div_of_lt h6_pos h6_lt
    linarith
  refine ⟨hLaw, by rw [hT_val]; omega, by rw [hN_val]; norm_num, hfin.1, hfin.2.1,
    fun _ _ _ ↦ by norm_num [C_tilde], fun _ _ _ ↦ by norm_num [gamma], hsig_zero,
    fun hN' ↦ by rw [hms_eq hN', C_under_const_def]; linarith, le_rfl, hzeta_lt, hlen_ne⟩

/-- **Erratum 1 Asymptotic Counterexample (`λ_T = δ_T - 1` vs `λ_T ≤ δ_T / 3`):**
For every threshold constant `C₁ : ℝ`, `C₂, C_under > 0`, and every sequence of Carlstein
mean-dominant norms `L n`, taking `δ n = 4^(n+2)`, `T n = 3 * δ n`, `N = 2`, `r n k = k * δ n`,
`lam n = δ n - 1`, and `zeta n = max C₁ 4 * √(log (T n))` satisfies all `(A1)` and `0 < λ < δ`
hypotheses of Theorem 1, yet `P_n(N̂ = 2) = 0 → 0 ≠ 1`. -/
theorem erratum_isolation_spacing_asymptotic (C₁ C₂ C_under : ℝ)
    (hC₂ : 0 < C₂) (hCu : 0 < C_under)
    (L : ∀ n : ℕ, MeanDominantNorm (Fin (3 * 4 ^ (n + 2)))) :
    let δ : ℕ → ℕ := fun n ↦ 4 ^ (n + 2)
    let T : ℕ → ℕ := fun n ↦ 3 * δ n
    let N : ℕ := 2
    let r : ℕ → ℕ → ℕ := fun n k ↦ k * δ n
    let lam : ℕ → ℕ := fun n ↦ δ n - 1
    let P : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
    let X : ℕ → ℕ → Unit → ℝ := fun n t _ ↦ err1Signal (δ n) t
    let C_tilde : ℕ → ℝ := fun _ ↦ 2 / 3
    let gamma : ℕ → ℝ := fun _ ↦ 1
    let zeta : ℕ → ℝ := fun n ↦ max C₁ 4 * √(Real.log (T n))
    (∀ n, IsPiecewiseLaw (P n) (X n) (T n) N (r n) err1SegDist) ∧
      Tendsto (fun n ↦ (T n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (minSpacing N (r n) : ℝ)) atTop atTop ∧
      (∀ n, 1 ≤ lam n ∧ lam n < minSpacing N (r n)) ∧
      (∀ n j, 1 ≤ j → j ≤ N →
        (P n).real {ω | L n (fun i ↦ segJump err1SegDist j (X n (i.val + 1) ω)) <
          C_tilde j / gamma j} = 0) ∧
      (∀ᶠ n in atTop, ∀ hN' : 1 ≤ N,
        C_under * √(Real.log (T n)) ≤ minSignalStrength N hN' (r n) C_tilde gamma) ∧
      (∀ᶠ n in atTop, ∀ hN' : 1 ≤ N,
        C₁ * √(Real.log (T n)) ≤ zeta n ∧
          zeta n < C₂ * minSignalStrength N hN' (r n) C_tilde gamma) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length = N})
        atTop (𝓝 0) := by
  let δ : ℕ → ℕ := fun n ↦ 4 ^ (n + 2)
  let T : ℕ → ℕ := fun n ↦ 3 * δ n
  let N : ℕ := 2
  let r : ℕ → ℕ → ℕ := fun n k ↦ k * δ n
  let lam : ℕ → ℕ := fun n ↦ δ n - 1
  let P : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
  let X : ℕ → ℕ → Unit → ℝ := fun n t _ ↦ err1Signal (δ n) t
  let C_tilde : ℕ → ℝ := fun _ ↦ 2 / 3
  let gamma : ℕ → ℝ := fun _ ↦ 1
  let zeta : ℕ → ℝ := fun n ↦ max C₁ 4 * √(Real.log (T n))
  have hδ16 : ∀ n, 16 ≤ δ n := fun n ↦
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsp : ∀ n j, 1 ≤ j → segSpacing (r n) j = δ n := fun n j hj1 ↦ by
    rw [segSpacing_def]; simp only [r]; rw [← Nat.sub_mul, show j - (j - 1) = 1 by omega, one_mul]
  have hminSp : ∀ n, minSpacing N (r n) = δ n := fun n ↦ by
    refine le_antisymm ?_ (le_minSpacing_iff.mpr fun j hj1 _ ↦ (hsp n j hj1).ge)
    exact (minSpacing_le (N := N) (r := r n) le_rfl (by dsimp only [N]; omega)).trans_eq
      (hsp n 1 le_rfl)
  have hms_eq : ∀ n (hN' : 1 ≤ N),
      minSignalStrength N hN' (r n) C_tilde gamma = (2 / 3 : ℝ) * (2 : ℝ) ^ (n + 2) := by
    intro n hN'
    have hconst : ∀ j, 1 ≤ j →
        C_tilde j * √(min (segSpacing (r n) j) (segSpacing (r n) (j + 1)) : ℝ) / gamma j =
          (2 / 3 : ℝ) * (2 : ℝ) ^ (n + 2) := by
      intro j hj1
      rw [hsp n j hj1, hsp n (j + 1) (by omega), min_self]
      have hsq : √((δ n : ℕ) : ℝ) = (2 : ℝ) ^ (n + 2) := by
        have hid : ((δ n : ℕ) : ℝ) = ((2 : ℝ) ^ (n + 2)) ^ 2 := by
          dsimp only [δ]
          push_cast
          rw [← pow_mul, mul_comm (n + 2) 2, pow_mul]
          norm_num
        rw [hid, Real.sqrt_sq (by positivity)]
      dsimp only [C_tilde, gamma]
      rw [hsq]
      ring
    refine le_antisymm ?_ ?_
    · exact (minSignalStrength_le hN' (r n) C_tilde gamma le_rfl hN').trans_eq (hconst 1 le_rfl)
    · rw [minSignalStrength_def, Finset.le_inf'_iff]
      intro j hj
      exact (hconst j (Finset.mem_Icc.mp hj).1).ge
  have hsig_zero : ∀ n j, 1 ≤ j → j ≤ N →
      (P n).real {ω | L n (fun i ↦ segJump err1SegDist j (X n (i.val + 1) ω)) <
        C_tilde j / gamma j} = 0 := by
    intro n j hj1 hjN
    have hge : 2 / 3 ≤ L n (fun i ↦ segJump err1SegDist j (X n (i.val + 1) ())) := by
      refine (L n |>.mean_le _).trans' ?_
      rw [Fintype.card_fin]
      have hjump0 : |segJump err1SegDist j 0| = 1 := err1_abs_segJump_zero hj1 hjN
      have hcoord_le :
          ∑ i : Fin (T n), (if i.val < δ n ∨ 2 * δ n ≤ i.val then (1 : ℝ) else 0) ≤
            ∑ i : Fin (T n), |segJump err1SegDist j (X n (i.val + 1) ())| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hi
        · have hsig0 : X n (i.val + 1) () = 0 := by
            dsimp only [X, err1Signal]
            simp only [ite_eq_right_iff, and_imp]
            intro h1 h2
            exfalso
            omega
          rw [hsig0, hjump0]
        · exact abs_nonneg _
      have hsum_val :
          ∑ i : Fin (T n), (if i.val < δ n ∨ 2 * δ n ≤ i.val then (1 : ℝ) else 0) =
            (2 * (δ n : ℝ)) := by
        dsimp only [T]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < δ n ∨ 2 * δ n ≤ k then (1 : ℝ) else 0)
          (3 * δ n), show 3 * δ n = δ n + (δ n + δ n) by omega,
          Finset.sum_range_add, Finset.sum_range_add]
        have hS1 : ∑ k ∈ Finset.range (δ n),
            (if k < δ n ∨ 2 * δ n ≤ k then (1 : ℝ) else 0) = (δ n : ℝ) := by
          have heq : ∑ k ∈ Finset.range (δ n),
              (if k < δ n ∨ 2 * δ n ≤ k then (1 : ℝ) else 0) =
              ∑ _ ∈ Finset.range (δ n), (1 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [Or.inl (Finset.mem_range.mp hk)]
          rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hS2 : ∑ k ∈ Finset.range (δ n),
            (if δ n + k < δ n ∨ 2 * δ n ≤ δ n + k then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk' := Finset.mem_range.mp hk
            have hnot : ¬ (δ n + k < δ n ∨ 2 * δ n ≤ δ n + k) := by omega
            exact ite_eq_right hnot
        have hS3 : ∑ k ∈ Finset.range (δ n),
            (if δ n + (δ n + k) < δ n ∨ 2 * δ n ≤ δ n + (δ n + k) then (1 : ℝ) else 0) =
            (δ n : ℝ) := by
          have heq : ∑ k ∈ Finset.range (δ n),
              (if δ n + (δ n + k) < δ n ∨ 2 * δ n ≤ δ n + (δ n + k) then (1 : ℝ) else 0) =
              ∑ _ ∈ Finset.range (δ n), (1 : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hy : 2 * δ n ≤ δ n + (δ n + k) := by omega
              simp [Or.inr hy]
          rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hS1, hS2, hS3]
        ring
      have hδ_ne : (δ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hδ16 n; omega)
      have hsum_ge := hsum_val.symm.trans_le hcoord_le
      calc (2 / 3 : ℝ) = ((T n : ℕ) : ℝ)⁻¹ * (2 * (δ n : ℝ)) := by
            dsimp only [T]; push_cast; field_simp [hδ_ne]
        _ ≤ ((T n : ℕ) : ℝ)⁻¹ * ∑ i : Fin (T n), |segJump err1SegDist j (X n (i.val + 1) ())| :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hset : {ω : Unit | L n (fun i ↦ segJump err1SegDist j (X n (i.val + 1) ω)) <
        C_tilde j / gamma j} = ∅ := by
      ext ⟨⟩
      dsimp only [C_tilde, gamma]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      linarith
    rw [hset, measureReal_empty]
  have hlog_bound : ∀ n, √(Real.log (T n)) < √(2 * ((n + 3 : ℕ) : ℝ)) := fun n ↦
    Real.sqrt_lt_sqrt (Real.log_nonneg (by
      have := hδ16 n; exact_mod_cast (by dsimp only [T]; omega : 1 ≤ T n)))
      (log_three_mul_four_pow_lt n)
  have hmax_pos : 0 < max C₁ 4 := lt_of_lt_of_le (by norm_num) (le_max_right C₁ 4)
  have hbig1 := sqrt_log_eventually_lt_pow ((3 / 2) * C_under) (by positivity)
  have hbig2 := sqrt_log_eventually_lt_pow ((3 / (2 * C₂)) * max C₁ 4) (by positivity)
  have hbig3 := sqrt_log_eventually_lt_pow (3 * max C₁ 4) (by positivity)
  have hA1_ev : ∀ᶠ n in atTop, ∀ hN' : 1 ≤ N,
      C_under * √(Real.log (T n)) ≤ minSignalStrength N hN' (r n) C_tilde gamma := by
    filter_upwards [hbig1] with n hn hN'
    rw [hms_eq n hN']
    have h1 := mul_lt_mul_of_pos_left (hlog_bound n) hCu
    linarith [hn]
  have hzeta_ev : ∀ᶠ n in atTop, ∀ hN' : 1 ≤ N,
      C₁ * √(Real.log (T n)) ≤ zeta n ∧
        zeta n < C₂ * minSignalStrength N hN' (r n) C_tilde gamma := by
    filter_upwards [hbig2] with n hn hN'
    refine ⟨mul_le_mul_of_nonneg_right (le_max_left C₁ 4) (Real.sqrt_nonneg _), ?_⟩
    rw [hms_eq n hN']
    dsimp only [zeta]
    have hlt1 : max C₁ 4 * √(Real.log (T n)) < max C₁ 4 * √(2 * ((n + 3 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left (hlog_bound n) hmax_pos
    have hlt2 : (3 / (2 * C₂)) * (max C₁ 4 * √(2 * ((n + 3 : ℕ) : ℝ))) < (2 : ℝ) ^ (n + 2) := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt2 (by positivity : 0 < (2 / 3 : ℝ) * C₂)
    have hid : ((2 / 3 : ℝ) * C₂) * ((3 / (2 * C₂)) * (max C₁ 4 * √(2 * ((n + 3 : ℕ) : ℝ)))) =
        max C₁ 4 * √(2 * ((n + 3 : ℕ) : ℝ)) := by
      field_simp [hC₂.ne']
    rw [hid] at hmul
    linarith
  have hprob_ev : ∀ᶠ n in atTop, (P n).real {ω |
      (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length = N} = 0 := by
    filter_upwards [hbig3] with n hn
    have hlog_gt1 : 1 < √(Real.log (T n)) := by
      have hlt2 : 2 < Real.log (T n : ℝ) :=
        two_lt_log_of_ge_sixteen (T := T n) (by have := hδ16 n; dsimp only [T]; omega)
      have hsq : (1 : ℝ) ^ 2 < √(Real.log (T n)) ^ 2 := by
        rw [Real.sq_sqrt (Real.log_nonneg (by
          have := hδ16 n; exact_mod_cast (by dsimp only [T]; omega : 1 ≤ T n)))]
        linarith
      nlinarith [Real.sqrt_nonneg (Real.log (T n))]
    have hzeta2 : 2 < zeta n := by
      dsimp only [zeta]
      have h4 : (4 : ℝ) ≤ max C₁ 4 := le_max_right C₁ 4
      nlinarith
    have hratio : ((2 : ℝ) ^ (n + 2)) ^ 2 / 4 ≤
        ((δ n : ℝ) * ((δ n - 1 : ℕ) : ℝ)) / ((2 * δ n - 1 : ℕ) : ℝ) := by
      have hδn : (δ n : ℝ) = ((2 : ℝ) ^ (n + 2)) ^ 2 := by
        dsimp only [δ]; push_cast; rw [← pow_mul, mul_comm (n + 2) 2, pow_mul]; norm_num
      have h16 : (16 : ℝ) ≤ (δ n : ℝ) := by exact_mod_cast hδ16 n
      rw [← hδn]
      have hnum : (δ n : ℝ) * (2 * (δ n : ℝ) - 1) ≤ 4 * (δ n : ℝ) * ((δ n : ℝ) - 1) := by
        nlinarith
      have h2d_pos : (0 : ℝ) < ((2 * δ n - 1 : ℕ) : ℝ) := by
        have := hδ16 n; exact_mod_cast (by omega : 0 < 2 * δ n - 1)
      have hcast1 : ((δ n - 1 : ℕ) : ℝ) = (δ n : ℝ) - 1 := by
        have := hδ16 n; rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast2 : ((2 * δ n - 1 : ℕ) : ℝ) = 2 * (δ n : ℝ) - 1 := by
        have := hδ16 n; rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast2] at h2d_pos
      rw [hcast1, hcast2]
      rw [div_le_div_iff₀ (by norm_num) h2d_pos]
      nlinarith
    have hsqrt_ge : (2 : ℝ) ^ (n + 2) / 2 ≤
        √(((δ n : ℝ) * ((δ n - 1 : ℕ) : ℝ)) / ((2 * δ n - 1 : ℕ) : ℝ)) := by
      have hid : ((2 : ℝ) ^ (n + 2) / 2) ^ 2 = ((2 : ℝ) ^ (n + 2)) ^ 2 / 4 := by ring
      simpa only [← hid, Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ (n + 2) / 2)] using
        Real.sqrt_le_sqrt hratio
    have hzeta_hi : zeta n < (2 / 3 : ℝ) *
        √(((δ n : ℝ) * ((δ n - 1 : ℕ) : ℝ)) / ((2 * δ n - 1 : ℕ) : ℝ)) := by
      dsimp only [zeta]
      have hlt1 : max C₁ 4 * √(Real.log (T n)) < max C₁ 4 * √(2 * ((n + 3 : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left (hlog_bound n) hmax_pos
      have hlt2 : 3 * (max C₁ 4 * √(2 * ((n + 3 : ℕ) : ℝ))) < (2 : ℝ) ^ (n + 2) := by
        linarith
      have hlt3 : max C₁ 4 * √(Real.log (T n)) < (1 / 3 : ℝ) * (2 : ℝ) ^ (n + 2) := by linarith
      linarith [hsqrt_ge]
    have hfin := erratum_isolation_spacing_finite (δ := δ n) (by have := hδ16 n; omega) hzeta2
      hzeta_hi (L n)
    have hset : {ω : Unit |
        (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length = N} = ∅ := by
      ext ⟨⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h1 : (npidSorted (fun t ↦ X n t ()) (T n) (lam n) (zeta n) (L n)).length = 1 :=
        hfin.2.2
      rw [h1]
      dsimp only [N]
      omega
    rw [hset, measureReal_empty]
  have hpow4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (n + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 2)
  have hminSp_atTop : Tendsto (fun n ↦ (minSpacing N (r n) : ℝ)) atTop atTop := by
    simpa only [hminSp, δ, Nat.cast_pow, Nat.cast_ofNat] using hpow4
  have hT_atTop : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop := by
    simpa only [T, δ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      hpow4.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  refine ⟨fun n ↦ err1_isPiecewiseLaw (δ := δ n) (by have := hδ16 n; omega), hT_atTop,
    hminSp_atTop, fun n ↦ ⟨?_, ?_⟩, hsig_zero, hA1_ev, hzeta_ev,
    tendsto_const_nhds.congr' (hprob_ev.mono fun _ h ↦ h.symm)⟩
  · change 1 ≤ δ n - 1
    have := hδ16 n
    omega
  · change δ n - 1 < minSpacing N (r n)
    rw [hminSp]
    have := hδ16 n
    omega

end ErratumIsolationSpacing

end Papers.arxiv_2504_21379

end
