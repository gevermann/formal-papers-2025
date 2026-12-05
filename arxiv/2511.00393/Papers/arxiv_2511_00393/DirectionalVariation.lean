module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev inequality on integer lattices",
   arXiv:2511.00393v1 (Sharp-Gagliardo-Nirenberg-2025-10-30.tex),
   https://arxiv.org/abs/2511.00393v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Directional Total Variation Bounds and Cuboid Rigidity on Integer Lattices

This file establishes the one-dimensional discrete total-variation telescoping inequality, its
attainment by discrete interval indicators, the sharp one-dimensional rigidity of finitely
supported functions whose constant nonzero modulus achieves half the total variation, and the
multidimensional coordinate-slice propagation characterizing signed cuboid indicators on `ℤ^n`.

## Main declarations

* `Papers.arxiv_2511_00393.integrable_abs_sub_succ_of_support_finite`: integrability with
  respect to counting measure of `k ↦ |g (k + 1) - g k|` for finitely supported `g : ℤ → ℝ`.
* `Papers.arxiv_2511_00393.two_mul_eq_sum_Ico_sub_add_sum_Ico_sub`: two-sided discrete
  telescoping identity expressing `2 * g k₀` on `[a, b]` when `g a = 0` and `g b = 0`.
* `Papers.arxiv_2511_00393.abs_le_half_integral_abs_sub_succ`: pointwise upper bound of
  `|g k₀|` by half the discrete total variation `∫ k, |g (k + 1) - g k| ∂Measure.count`.
* `Papers.arxiv_2511_00393.iSup_abs_le_half_integral_abs_sub_succ`: supremum form of the
  discrete total-variation bound `(⨆ k, |g k|) ≤ (1 / 2) * ∫ k, |g (k + 1) - g k| ∂Measure.count`.
* `Papers.arxiv_2511_00393.integral_abs_sub_succ_indicator_Icc`: attainment identity showing
  that the discrete total variation of `(Set.Icc a b).indicator 1` equals `2` whenever `a ≤ b`.
* `Papers.arxiv_2511_00393.eq_smul_indicator_Icc_of_abs_eq_half_integral`: sharp
  one-dimensional rigidity showing that equality between a positive constant modulus on `S ⊆ ℤ`
  and half the total variation forces `S = Set.Icc a b` and `g = ±c • (Set.Icc a b).indicator 1`.
* `Papers.arxiv_2511_00393.eq_smul_indicator_pi_Icc_of_slice_eq`: multidimensional rigidity
  showing that a finitely supported function on `Fin n → ℤ` with Cartesian-product support and
  slicewise total-variation saturation is a signed constant multiple of a discrete cuboid
  indicator.

## Source correspondence

Yongjie Shi and Chengjie Yu, *Sharp Gagliardo-Nirenberg inequality and logarithmic Sobolev
inequality on integer lattices*, `arXiv:2511.00393v1`
(`Sharp-Gagliardo-Nirenberg-2025-10-30.tex`, Section 3, proof of `\label{thm-G-N}`, lines
333–369):
* `\label{eq-f}` (lines 334–348): `two_mul_eq_sum_Ico_sub_add_sum_Ico_sub`,
  `abs_le_half_integral_abs_sub_succ`, `iSup_abs_le_half_integral_abs_sub_succ`.
* `\label{eq-|f|}` and `\label{eq-abs-f}` (lines 354–369):
  `integral_abs_sub_succ_indicator_Icc`, `eq_smul_indicator_Icc_of_abs_eq_half_integral`,
  `eq_smul_indicator_pi_Icc_of_slice_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00393

/-! ### One-dimensional telescoping bounds -/

private lemma integrable_count_of_support_subset {h : ℤ → ℝ} {s : Finset ℤ}
    (hs : ∀ k : ℤ, k ∉ s → h k = 0) :
    MeasureTheory.Integrable h MeasureTheory.Measure.count := by
  rw [MeasureTheory.integrable_count_iff]
  exact summable_of_ne_finset_zero (s := s) fun k hk ↦ by simp [hs k hk]

private lemma integral_count_eq_sum_of_support_subset {h : ℤ → ℝ} {s : Finset ℤ}
    (hs : ∀ k : ℤ, k ∉ s → h k = 0) :
    (∫ k : ℤ, h k ∂MeasureTheory.Measure.count) = ∑ k ∈ s, h k := by
  have hint := integrable_count_of_support_subset hs
  rw [MeasureTheory.integral_countable hint]
  have hterm : ∀ k : ℤ,
      (MeasureTheory.Measure.count : MeasureTheory.Measure ℤ).real {k} • h k = h k := by
    intro k
    simp [MeasureTheory.measureReal_def]
  simp_rw [hterm]
  exact tsum_eq_sum hs

private lemma exists_Ioo_bounds_of_support_finite {g : ℤ → ℝ} (hg : g.support.Finite) (k₀ : ℤ) :
    ∃ a b : ℤ, a < k₀ ∧ k₀ < b ∧ ∀ k : ℤ, (k ≤ a ∨ b ≤ k) → g k = 0 := by
  classical
  let s := hg.toFinset
  by_cases hs : s.Nonempty
  · refine ⟨min (k₀ - 1) (s.min' hs - 1), max (k₀ + 1) (s.max' hs + 1), ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by omega)
    · exact lt_of_lt_of_le (by omega) (le_max_left _ _)
    · intro k hk
      by_contra hgk
      have hmem : k ∈ s := hg.mem_toFinset.mpr hgk
      have hmin : s.min' hs ≤ k := s.min'_le k hmem
      have hmax : k ≤ s.max' hs := s.le_max' k hmem
      rcases hk with hka | hbk
      · have : k ≤ s.min' hs - 1 := le_trans hka (min_le_right _ _)
        omega
      · have : s.max' hs + 1 ≤ k := le_trans (le_max_right _ _) hbk
        omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨k₀ - 1, k₀ + 1, by omega, by omega, fun k _ ↦ ?_⟩
    by_contra hgk
    have hmem : k ∈ s := hg.mem_toFinset.mpr hgk
    rw [hs] at hmem
    exact Finset.notMem_empty k hmem

private lemma int_le_induction {P : ℤ → Prop} {a : ℤ} (hbase : P a)
    (hstep : ∀ m : ℤ, a ≤ m → P m → P (m + 1)) {b : ℤ} (hab : a ≤ b) : P b := by
  suffices ∀ n : ℕ, P (a + n) by
    convert this (b - a).toNat using 1
    omega
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    push_cast
    rw [← add_assoc]
    exact hstep (a + n) (by omega) ih

private lemma sum_Ico_succ_sub (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (g (k + 1) - g k)) = g b - g a := by
  refine int_le_induction
    (P := fun m ↦ (∑ k ∈ Finset.Ico a m, (g (k + 1) - g k)) = g m - g a) ?_ ?_ hab
  · simp
  · intro m _ ih
    have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hm : m ∉ Finset.Ico a m := by simp
    rw [hIco, Finset.sum_insert hm, ih]
    ring

private lemma sum_Ico_sub_succ (g : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, (g k - g (k + 1))) = g a - g b := by
  have h := sum_Ico_succ_sub (-g) hab
  simp only [Pi.neg_apply] at h
  have hsum :
      (∑ k ∈ Finset.Ico a b, (-g (k + 1) - -g k)) =
        ∑ k ∈ Finset.Ico a b, (g k - g (k + 1)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- For any finitely supported function `g : ℤ → ℝ`, the discrete forward-difference magnitude
`k ↦ |g (k + 1) - g k|` is integrable with respect to the counting measure on `ℤ`. -/
theorem integrable_abs_sub_succ_of_support_finite {g : ℤ → ℝ} (hg : g.support.Finite) :
    MeasureTheory.Integrable (fun k : ℤ ↦ |g (k + 1) - g k|) MeasureTheory.Measure.count := by
  obtain ⟨a, b, ha, hb, hzero⟩ := exists_Ioo_bounds_of_support_finite hg 0
  refine integrable_count_of_support_subset (s := Finset.Ico a b) fun k hk ↦ ?_
  simp only [Finset.mem_Ico, not_and_or, not_lt] at hk
  rcases hk with hka | hbk
  · rw [hzero (k + 1) (Or.inl (by omega)), hzero k (Or.inl (by omega)), sub_self, abs_zero]
  · rw [hzero (k + 1) (Or.inr (by omega)), hzero k (Or.inr hbk), sub_self, abs_zero]

/-- Two-sided discrete telescoping identity on `[a, b]`: if `a ≤ k₀ ≤ b` and `g` vanishes at the
endpoints `a` and `b`, then `2 * g k₀` equals the sum of downward steps on `[k₀, b)` plus the sum
of upward steps on `[a, k₀)`. -/
theorem two_mul_eq_sum_Ico_sub_add_sum_Ico_sub {g : ℤ → ℝ} {a b k₀ : ℤ}
    (hak : a ≤ k₀) (hkb : k₀ ≤ b) (ha : g a = 0) (hb : g b = 0) :
    2 * g k₀ = (∑ k ∈ Finset.Ico k₀ b, (g k - g (k + 1))) +
      ∑ k ∈ Finset.Ico a k₀, (g (k + 1) - g k) := by
  rw [sum_Ico_sub_succ g hkb, sum_Ico_succ_sub g hak, ha, hb]
  ring

private lemma integral_abs_sub_succ_eq_sum_Ico {g : ℤ → ℝ} {a b : ℤ}
    (hzero : ∀ k : ℤ, (k ≤ a ∨ b ≤ k) → g k = 0) :
    (∫ k : ℤ, |g (k + 1) - g k| ∂MeasureTheory.Measure.count) =
      ∑ k ∈ Finset.Ico a b, |g (k + 1) - g k| := by
  refine integral_count_eq_sum_of_support_subset fun k hk ↦ ?_
  simp only [Finset.mem_Ico, not_and_or, not_lt] at hk
  rcases hk with hka | hbk
  · rw [hzero (k + 1) (Or.inl (by omega)), hzero k (Or.inl (by omega)), sub_self, abs_zero]
  · rw [hzero (k + 1) (Or.inr (by omega)), hzero k (Or.inr hbk), sub_self, abs_zero]

/-- For a finitely supported function `g : ℤ → ℝ`, every pointwise magnitude `|g k₀|` is at most
half the `L¹` norm of its forward difference with respect to counting measure. -/
theorem abs_le_half_integral_abs_sub_succ {g : ℤ → ℝ} (hg : g.support.Finite) (k₀ : ℤ) :
    |g k₀| ≤ (1 / 2 : ℝ) * ∫ k : ℤ, |g (k + 1) - g k| ∂MeasureTheory.Measure.count := by
  obtain ⟨a, b, hak, hkb, hzero⟩ := exists_Ioo_bounds_of_support_finite hg k₀
  have htel := two_mul_eq_sum_Ico_sub_add_sum_Ico_sub hak.le hkb.le
    (hzero a (Or.inl le_rfl)) (hzero b (Or.inr le_rfl))
  have hint := integral_abs_sub_succ_eq_sum_Ico hzero
  have hsplit : (∑ k ∈ Finset.Ico a b, |g (k + 1) - g k|) =
      (∑ k ∈ Finset.Ico a k₀, |g (k + 1) - g k|) +
        ∑ k ∈ Finset.Ico k₀ b, |g k - g (k + 1)| := by
    rw [← Finset.Ico_union_Ico_eq_Ico hak.le hkb.le,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a k₀ b)]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ abs_sub_comm (g (k + 1)) (g k)
  have htri₁ : |∑ k ∈ Finset.Ico k₀ b, (g k - g (k + 1))| ≤
      ∑ k ∈ Finset.Ico k₀ b, |g k - g (k + 1)| := Finset.abs_sum_le_sum_abs _ _
  have htri₂ : |∑ k ∈ Finset.Ico a k₀, (g (k + 1) - g k)| ≤
      ∑ k ∈ Finset.Ico a k₀, |g (k + 1) - g k| := Finset.abs_sum_le_sum_abs _ _
  have habs2 : 2 * |g k₀| ≤
      |∑ k ∈ Finset.Ico k₀ b, (g k - g (k + 1))| +
        |∑ k ∈ Finset.Ico a k₀, (g (k + 1) - g k)| := by
    calc
      2 * |g k₀| = |2 * g k₀| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      _ = |(∑ k ∈ Finset.Ico k₀ b, (g k - g (k + 1))) +
            ∑ k ∈ Finset.Ico a k₀, (g (k + 1) - g k)| := by rw [htel]
      _ ≤ |∑ k ∈ Finset.Ico k₀ b, (g k - g (k + 1))| +
            |∑ k ∈ Finset.Ico a k₀, (g (k + 1) - g k)| := abs_add_le _ _
  linarith

/-- For a finitely supported function `g : ℤ → ℝ`, the supremum `⨆ k : ℤ, |g k|` is at most half
the `L¹` norm of its forward difference with respect to counting measure. -/
theorem iSup_abs_le_half_integral_abs_sub_succ {g : ℤ → ℝ} (hg : g.support.Finite) :
    (⨆ k : ℤ, |g k|) ≤ (1 / 2 : ℝ) * ∫ k : ℤ, |g (k + 1) - g k| ∂MeasureTheory.Measure.count :=
  ciSup_le (abs_le_half_integral_abs_sub_succ hg)

/-! ### Indicator attainment and one-dimensional rigidity -/

/-- For any nonempty discrete closed interval `Set.Icc a b` (`a ≤ b`) in `ℤ`, the discrete total
variation of its indicator function `(Set.Icc a b).indicator 1` equals `2`. -/
theorem integral_abs_sub_succ_indicator_Icc {a b : ℤ} (hab : a ≤ b) :
    (∫ k : ℤ,
      |(Set.Icc a b).indicator (1 : ℤ → ℝ) (k + 1) -
        (Set.Icc a b).indicator (1 : ℤ → ℝ) k| ∂MeasureTheory.Measure.count) = 2 := by
  classical
  let φ : ℤ → ℝ := fun k ↦
    |(Set.Icc a b).indicator (1 : ℤ → ℝ) (k + 1) - (Set.Icc a b).indicator (1 : ℤ → ℝ) k|
  have hsupp : ∀ k : ℤ, k ∉ ({a - 1, b} : Finset ℤ) → φ k = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hka, hkb⟩
    have hiff : k + 1 ∈ Set.Icc a b ↔ k ∈ Set.Icc a b := by
      simp only [Set.mem_Icc]
      omega
    by_cases hmem : k ∈ Set.Icc a b
    · simp [φ, Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mpr hmem)]
    · simp [φ, Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.mp hmem)]
  change (∫ k : ℤ, φ k ∂MeasureTheory.Measure.count) = 2
  rw [integral_count_eq_sum_of_support_subset hsupp]
  have hne : a - 1 ≠ b := by omega
  rw [Finset.sum_pair hne]
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have ha1_not : a - 1 ∉ Set.Icc a b := by
    simp only [Set.mem_Icc]
    omega
  have hb_succ : b + 1 ∉ Set.Icc a b := by
    simp only [Set.mem_Icc]
    omega
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  have hφa : φ (a - 1) = 1 := by
    dsimp only [φ]
    rw [sub_add_cancel, Set.indicator_of_mem ha_mem, Set.indicator_of_notMem ha1_not,
      Pi.one_apply, sub_zero, abs_one]
  have hφb : φ b = 1 := by
    dsimp only [φ]
    rw [Set.indicator_of_notMem hb_succ, Set.indicator_of_mem hb_mem, Pi.one_apply,
      zero_sub, abs_neg, abs_one]
  linarith

private lemma mono_on_Iic_of_step {g : ℤ → ℝ} {k₀ : ℤ}
    (hstep : ∀ k : ℤ, k < k₀ → g k ≤ g (k + 1)) {u v : ℤ} (huv : u ≤ v) (hvk : v ≤ k₀) :
    g u ≤ g v := by
  refine int_le_induction (P := fun m ↦ m ≤ k₀ → g u ≤ g m) (fun _ ↦ le_rfl)
    (fun m _ ih hmk ↦ ?_) huv hvk
  exact le_trans (ih (by omega)) (hstep m (by omega))

private lemma anti_on_Ici_of_step {g : ℤ → ℝ} {k₀ : ℤ}
    (hstep : ∀ k : ℤ, k₀ ≤ k → g (k + 1) ≤ g k) {u v : ℤ} (hku : k₀ ≤ u) (huv : u ≤ v) :
    g v ≤ g u := by
  refine int_le_induction (P := fun m ↦ g m ≤ g u) le_rfl (fun m hmu ih ↦ ?_) huv
  exact le_trans (hstep m (le_trans hku hmu)) ih

private lemma eq_smul_indicator_Icc_of_pos_at {g : ℤ → ℝ} (hg : g.support.Finite)
    {c : ℝ} (hc : 0 < c) {S : Set ℤ} {k₀ : ℤ} (hk₀ : k₀ ∈ S) (hgk₀ : g k₀ = c)
    (habs : ∀ k : ℤ, |g k| = c * S.indicator 1 k)
    (heq : c = (1 / 2 : ℝ) * ∫ k : ℤ, |g (k + 1) - g k| ∂MeasureTheory.Measure.count) :
    ∃ a b : ℤ, a ≤ b ∧ S = Set.Icc a b ∧ g = c • (Set.Icc a b).indicator 1 := by
  classical
  obtain ⟨A, B, hAk, hkB, hzero⟩ := exists_Ioo_bounds_of_support_finite hg k₀
  have htel := two_mul_eq_sum_Ico_sub_add_sum_Ico_sub hAk.le hkB.le
    (hzero A (Or.inl le_rfl)) (hzero B (Or.inr le_rfl))
  have hint := integral_abs_sub_succ_eq_sum_Ico hzero
  have hsplit : (∑ k ∈ Finset.Ico A B, |g (k + 1) - g k|) =
      (∑ k ∈ Finset.Ico A k₀, |g (k + 1) - g k|) +
        ∑ k ∈ Finset.Ico k₀ B, |g k - g (k + 1)| := by
    rw [← Finset.Ico_union_Ico_eq_Ico hAk.le hkB.le,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive A k₀ B)]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ abs_sub_comm (g (k + 1)) (g k)
  have hdiff_zero :
      (∑ k ∈ Finset.Ico A k₀, (|g (k + 1) - g k| - (g (k + 1) - g k))) +
        ∑ k ∈ Finset.Ico k₀ B, (|g k - g (k + 1)| - (g k - g (k + 1))) = 0 := by
    rw [Finset.sum_sub_distrib _ (fun k ↦ g (k + 1) - g k),
      Finset.sum_sub_distrib _ (fun k ↦ g k - g (k + 1))]
    linarith
  have hnonneg₁ : ∀ k ∈ Finset.Ico A k₀, 0 ≤ |g (k + 1) - g k| - (g (k + 1) - g k) :=
    fun k _ ↦ sub_nonneg.mpr (le_abs_self _)
  have hnonneg₂ : ∀ k ∈ Finset.Ico k₀ B, 0 ≤ |g k - g (k + 1)| - (g k - g (k + 1)) :=
    fun k _ ↦ sub_nonneg.mpr (le_abs_self _)
  have hsum₁_nonneg := Finset.sum_nonneg hnonneg₁
  have hsum₂_nonneg := Finset.sum_nonneg hnonneg₂
  have hsum₁_zero : (∑ k ∈ Finset.Ico A k₀, (|g (k + 1) - g k| - (g (k + 1) - g k))) = 0 := by
    linarith
  have hsum₂_zero : (∑ k ∈ Finset.Ico k₀ B, (|g k - g (k + 1)| - (g k - g (k + 1)))) = 0 := by
    linarith
  have hup_Ico := (Finset.sum_eq_zero_iff_of_nonneg hnonneg₁).mp hsum₁_zero
  have hdn_Ico := (Finset.sum_eq_zero_iff_of_nonneg hnonneg₂).mp hsum₂_zero
  have hstep_up : ∀ k : ℤ, k < k₀ → g k ≤ g (k + 1) := by
    intro k hk
    by_cases hAk' : A ≤ k
    · have h0 := hup_Ico k (Finset.mem_Ico.mpr ⟨hAk', hk⟩)
      have habs_eq : |g (k + 1) - g k| = g (k + 1) - g k := sub_eq_zero.mp h0
      linarith [abs_nonneg (g (k + 1) - g k)]
    · rw [hzero k (Or.inl (by omega)), hzero (k + 1) (Or.inl (by omega))]
  have hstep_dn : ∀ k : ℤ, k₀ ≤ k → g (k + 1) ≤ g k := by
    intro k hk
    by_cases hkB' : k < B
    · have h0 := hdn_Ico k (Finset.mem_Ico.mpr ⟨hk, hkB'⟩)
      have habs_eq : |g k - g (k + 1)| = g k - g (k + 1) := sub_eq_zero.mp h0
      linarith [abs_nonneg (g k - g (k + 1))]
    · rw [hzero (k + 1) (Or.inr (by omega)), hzero k (Or.inr (by omega))]
  have hgnonneg : ∀ k : ℤ, 0 ≤ g k := by
    intro k
    rcases le_total k k₀ with hkk | hkk
    · rcases le_total k A with hkA | hAk'
      · simp [hzero k (Or.inl hkA)]
      · have := mono_on_Iic_of_step hstep_up hAk' hkk
        simpa [hzero A (Or.inl le_rfl)] using this
    · rcases le_total B k with hBk | hkB'
      · simp [hzero k (Or.inr hBk)]
      · have := anti_on_Ici_of_step hstep_dn hkk hkB'
        simpa [hzero B (Or.inr le_rfl)] using this
  have hg_eq : ∀ k : ℤ, g k = c * S.indicator 1 k := by
    intro k
    rw [← abs_of_nonneg (hgnonneg k), habs k]
  have hS_sub : S ⊆ g.support := by
    intro k hk
    rw [Function.mem_support, hg_eq k, Set.indicator_of_mem hk, Pi.one_apply, mul_one]
    exact hc.ne'
  have hS_fin : S.Finite := hg.subset hS_sub
  let F := hS_fin.toFinset
  have hF : F.Nonempty := ⟨k₀, hS_fin.mem_toFinset.mpr hk₀⟩
  let a := F.min' hF
  let b := F.max' hF
  have haS : a ∈ S := hS_fin.mem_toFinset.mp (F.min'_mem hF)
  have hbS : b ∈ S := hS_fin.mem_toFinset.mp (F.max'_mem hF)
  have hab : a ≤ b := F.min'_le b (F.max'_mem hF)
  have hS_eq : S = Set.Icc a b := by
    ext k
    simp only [Set.mem_Icc]
    constructor
    · intro hk
      have hkF : k ∈ F := hS_fin.mem_toFinset.mpr hk
      exact ⟨F.min'_le k hkF, F.le_max' k hkF⟩
    · rintro ⟨hak, hkb⟩
      by_contra hkS
      have hgk0 : g k = 0 := by simp [hg_eq k, Set.indicator_of_notMem hkS]
      rcases le_total k k₀ with hkk | hkk
      · have hga : g a = c := by simp [hg_eq a, Set.indicator_of_mem haS]
        have hle := mono_on_Iic_of_step hstep_up hak hkk
        linarith
      · have hgb : g b = c := by simp [hg_eq b, Set.indicator_of_mem hbS]
        have hle := anti_on_Ici_of_step hstep_dn hkk hkb
        linarith
  refine ⟨a, b, hab, hS_eq, ?_⟩
  ext k
  rw [ ← hS_eq, Pi.smul_apply, smul_eq_mul, hg_eq k]

/-- Sharp one-dimensional total-variation rigidity: if a finitely supported function `g : ℤ → ℝ`
satisfies `|g k| = c * S.indicator 1 k` for `c > 0` and nonempty `S ⊆ ℤ`, and `c` equals half the
discrete total variation of `g`, then `S` is a nonempty closed discrete interval `Set.Icc a b` and
`g = ±c • (Set.Icc a b).indicator 1`. -/
theorem eq_smul_indicator_Icc_of_abs_eq_half_integral {g : ℤ → ℝ} (hg : g.support.Finite)
    {c : ℝ} (hc : 0 < c) {S : Set ℤ} (hS : S.Nonempty)
    (habs : ∀ k : ℤ, |g k| = c * S.indicator 1 k)
    (heq : c = (1 / 2 : ℝ) * ∫ k : ℤ, |g (k + 1) - g k| ∂MeasureTheory.Measure.count) :
    ∃ a b : ℤ, a ≤ b ∧ S = Set.Icc a b ∧
      (g = c • (Set.Icc a b).indicator 1 ∨ g = (-c) • (Set.Icc a b).indicator 1) := by
  obtain ⟨k₀, hk₀⟩ := hS
  have habs_k₀ : |g k₀| = c := by
    simpa [Set.indicator_of_mem hk₀] using habs k₀
  rcases abs_eq hc.le |>.mp habs_k₀ with hpos | hneg
  · obtain ⟨a, b, hab, hS_eq, hg_eq⟩ :=
      eq_smul_indicator_Icc_of_pos_at hg hc hk₀ hpos habs heq
    exact ⟨a, b, hab, hS_eq, Or.inl hg_eq⟩
  · have hg_neg_fin : (-g).support.Finite := by simpa [Function.support_neg] using hg
    have habs_neg : ∀ k : ℤ, |(-g) k| = c * S.indicator 1 k := fun k ↦ by
      simpa [Pi.neg_apply, abs_neg] using habs k
    have heq_neg :
        c = (1 / 2 : ℝ) * ∫ k : ℤ, |(-g) (k + 1) - (-g) k| ∂MeasureTheory.Measure.count := by
      have hcongr : (fun k : ℤ ↦ |(-g) (k + 1) - (-g) k|) = fun k : ℤ ↦ |g (k + 1) - g k| := by
        ext k
        simp only [Pi.neg_apply]
        rw [show -g (k + 1) - -g k = -(g (k + 1) - g k) by ring, abs_neg]
      rwa [hcongr]
    have hpos_neg : (-g) k₀ = c := by simp [Pi.neg_apply, hneg]
    obtain ⟨a, b, hab, hS_eq, hg_eq⟩ :=
      eq_smul_indicator_Icc_of_pos_at hg_neg_fin hc hk₀ hpos_neg habs_neg heq_neg
    refine ⟨a, b, hab, hS_eq, Or.inr ?_⟩
    calc
      g = - -g := (neg_neg g).symm
      _ = -(c • (Set.Icc a b).indicator 1) := by rw [hg_eq]
      _ = (-c) • (Set.Icc a b).indicator 1 := (neg_smul c _).symm

/-! ### Multidimensional coordinate-step sign and cuboid propagation -/

private lemma update_mem_iff_mem_image_of_eq_pi {n : ℕ} {A : Set (Fin n → ℤ)}
    (hprod : A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A) {z : Fin n → ℤ} (hz : z ∈ A)
    (i : Fin n) (k : ℤ) :
    Function.update z i k ∈ A ↔ k ∈ (· i) '' A := by
  constructor
  · intro hmem
    exact ⟨Function.update z i k, hmem, Function.update_self i k z⟩
  · intro hk
    rw [hprod]
    intro j _
    by_cases hji : j = i
    · subst hji
      simpa [Function.update_self] using hk
    · simpa [Function.update_of_ne hji] using ⟨z, hz, rfl⟩

private lemma support_slice_finite {n : ℕ} {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite)
    (z : Fin n → ℤ) (i : Fin n) :
    (fun k : ℤ ↦ f (Function.update z i k)).support.Finite := by
  have hinj : Function.Injective (Function.update z i) := fun k₁ k₂ h ↦ by
    have := congr_fun h i
    simpa [Function.update_self] using this
  exact hf.preimage hinj.injOn

private lemma slice_rigidity_of_mem {n : ℕ} {f : (Fin n → ℤ) → ℝ} (hf : f.support.Finite)
    {c : ℝ} (hc : 0 < c) {A : Set (Fin n → ℤ)}
    (hprod : A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A)
    (habs : ∀ z : Fin n → ℤ, |f z| = c * A.indicator 1 z)
    (hslice : ∀ (z : Fin n → ℤ) (i : Fin n), z ∈ A →
      c = (1 / 2 : ℝ) * ∫ k : ℤ,
        |f (Function.update z i (k + 1)) - f (Function.update z i k)|
          ∂MeasureTheory.Measure.count)
    {z : Fin n → ℤ} (hz : z ∈ A) (i : Fin n) :
    ∃ a b : ℤ, a ≤ b ∧ (· i) '' A = Set.Icc a b ∧
      ∀ t ∈ (· i) '' A, f (Function.update z i t) = f z := by
  have hS_ne : ((· i) '' A).Nonempty := ⟨z i, z, hz, rfl⟩
  have habs_slice : ∀ k : ℤ,
      |f (Function.update z i k)| = c * ((· i) '' A).indicator 1 k := by
    intro k
    rw [habs (Function.update z i k)]
    congr 1
    by_cases hk : k ∈ (· i) '' A
    · have hmem := (update_mem_iff_mem_image_of_eq_pi hprod hz i k).mpr hk
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hk]
    · have hnot := mt (update_mem_iff_mem_image_of_eq_pi hprod hz i k).mp hk
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hk]
  obtain ⟨a, b, hab, hS_eq, hg_cases⟩ :=
    eq_smul_indicator_Icc_of_abs_eq_half_integral (support_slice_finite hf z i) hc hS_ne
      habs_slice (hslice z i hz)
  refine ⟨a, b, hab, hS_eq, fun t ht ↦ ?_⟩
  have hzi : z i ∈ Set.Icc a b := hS_eq ▸ ⟨z, hz, rfl⟩
  have ht' : t ∈ Set.Icc a b := hS_eq ▸ ht
  rcases hg_cases with hpos | hneg
  · have h1 := congr_fun hpos t
    have h2 := congr_fun hpos (z i)
    simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem ht', Set.indicator_of_mem hzi,
      Pi.one_apply, Function.update_eq_self] at h1 h2
    exact h1.trans h2.symm
  · have h1 := congr_fun hneg t
    have h2 := congr_fun hneg (z i)
    simp only [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem ht', Set.indicator_of_mem hzi,
      Pi.one_apply, Function.update_eq_self] at h1 h2
    exact h1.trans h2.symm

/-- Multidimensional coordinate-slice rigidity on `ℤ^n`: if `f : (Fin n → ℤ) → ℝ` is finitely
supported, `|f| = c • A.indicator 1` for `c > 0` on a nonempty Cartesian product set
`A = ∏ᵢ πᵢ(A)`, and along every coordinate line through `A` the discrete total variation of `f`
equals `2 * c`, then `A` is a discrete cuboid `∏ᵢ Set.Icc (a i) (b i)` with `a i ≤ b i` and
`f = s • A.indicator 1` for `s = c` or `s = -c`. -/
theorem eq_smul_indicator_pi_Icc_of_slice_eq {n : ℕ} {f : (Fin n → ℤ) → ℝ}
    (hf : f.support.Finite) {c : ℝ} (hc : 0 < c) {A : Set (Fin n → ℤ)} (hA : A.Nonempty)
    (hprod : A = Set.pi Set.univ fun i : Fin n ↦ (· i) '' A)
    (habs : ∀ z : Fin n → ℤ, |f z| = c * A.indicator 1 z)
    (hslice : ∀ (z : Fin n → ℤ) (i : Fin n), z ∈ A →
      c = (1 / 2 : ℝ) * ∫ k : ℤ,
        |f (Function.update z i (k + 1)) - f (Function.update z i k)|
          ∂MeasureTheory.Measure.count) :
    ∃ (s : ℝ) (a b : Fin n → ℤ),
      (s = c ∨ s = -c) ∧ (∀ i : Fin n, a i ≤ b i) ∧
        A = (Set.pi Set.univ fun i : Fin n ↦ Set.Icc (a i) (b i)) ∧
        f = s • A.indicator 1 := by
  classical
  obtain ⟨z₀, hz₀⟩ := hA
  have hex : ∀ i : Fin n, ∃ ai bi : ℤ, ai ≤ bi ∧ (· i) '' A = Set.Icc ai bi := by
    intro i
    obtain ⟨ai, bi, hle, heq, _⟩ := slice_rigidity_of_mem hf hc hprod habs hslice hz₀ i
    exact ⟨ai, bi, hle, heq⟩
  choose a b hab hproj using hex
  have hA_cuboid : A = Set.pi Set.univ fun i : Fin n ↦ Set.Icc (a i) (b i) := by
    rw [hprod]
    ext z
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_congr' fun i ↦ by rw [hproj i]
  let diff : (Fin n → ℤ) → Finset (Fin n) :=
    fun z ↦ Finset.univ.filter fun i : Fin n ↦ z i ≠ z₀ i
  have hwalk : ∀ (m : ℕ) (z : Fin n → ℤ), z ∈ A → (diff z).card = m → f z = f z₀ := by
    intro m
    induction m with
    | zero =>
      intro z _ hcard
      have hz_eq : z = z₀ := by
        ext i
        by_contra hne
        have hi : i ∈ diff z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hpos : 0 < (diff z).card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      rw [hz_eq]
    | succ m ih =>
      intro z hz hcard
      have hne_set : (diff z).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne_set
      let z' := Function.update z i (z₀ i)
      have hz₀i : z₀ i ∈ (· i) '' A := ⟨z₀, hz₀, rfl⟩
      have hz'A : z' ∈ A := (update_mem_iff_mem_image_of_eq_pi hprod hz i (z₀ i)).mpr hz₀i
      obtain ⟨_, _, _, _, hconst⟩ := slice_rigidity_of_mem hf hc hprod habs hslice hz i
      have hfz' : f z' = f z := hconst (z₀ i) hz₀i
      have hdiff_eq : diff z' = (diff z).erase i := by
        ext j
        simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji
          simp [z']
        · simp [z', hji]
      have hcard' : (diff z').card = m := by
        rw [hdiff_eq, Finset.card_erase_of_mem hi]
        omega
      exact hfz'.symm.trans (ih z' hz'A hcard')
  have hconst_A : ∀ z ∈ A, f z = f z₀ := fun z hz ↦ hwalk (diff z).card z hz rfl
  have hs_abs : |f z₀| = c := by simpa [Set.indicator_of_mem hz₀] using habs z₀
  have hs_cases : f z₀ = c ∨ f z₀ = -c := (abs_eq hc.le).mp hs_abs
  refine ⟨f z₀, a, b, hs_cases, hab, hA_cuboid, ?_⟩
  ext z
  by_cases hz : z ∈ A
  · simp [hconst_A z hz, Set.indicator_of_mem hz]
  · have hfz0 : f z = 0 := abs_eq_zero.mp (by simpa [Set.indicator_of_notMem hz] using habs z)
    simp [hfz0, Set.indicator_of_notMem hz]

end Papers.arxiv_2511_00393
