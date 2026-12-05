module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svante Janson, "A note on Pólya urns: the
   winner may lead all the time", arXiv:2506.14859v1, https://arxiv.org/abs/2506.14859v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14859.Embedding

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main asymptotic and all-time leadership theorems for unfair Pólya urns

This file proves the main theorems and corollaries of Svante Janson's note *A note on Pólya urns:
the winner may lead all the time* (`arXiv:2506.14859`), both on the canonical path-law spaces
(`polyaUrnLaw` and `twoColorPolyaLaw`) and on arbitrary probability spaces via `HasLaw`.

## Main declarations

* `Papers.«arxiv-2506.14859».limitProportion` — measurable asymptotic proportion functional for
  colour `i₀`.
* `Papers.«arxiv-2506.14859».polyaUrnLaw_ae_tendsto_proportion_eq_one`,
  `Papers.«arxiv-2506.14859».ae_tendsto_proportion_eq_one_of_hasLaw` — when `m i₀ > m j` for all
  `j ≠ i₀` and `0 < x₀ i₀`, the proportion of colour `i₀` tends to `1` almost surely.
* `Papers.«arxiv-2506.14859».polyaUrnLaw_ae_tendsto_limitProportion`,
  `Papers.«arxiv-2506.14859».exists_ae_tendsto_proportion_mem_Ioo_of_hasLaw`,
  `Papers.«arxiv-2506.14859».polyaUrnLaw_eventually_isMajority_pos_and_lt_one`,
  `Papers.«arxiv-2506.14859».eventually_isMajority_pos_and_lt_one_of_hasLaw`,
  `Papers.«arxiv-2506.14859».polyaUrnLaw_eventually_isPlurality_pos_and_lt_one`,
  `Papers.«arxiv-2506.14859».eventually_isPlurality_pos_and_lt_one_of_hasLaw` — when `m j ≤ m i₀`
  for all `j` with at least one tying active colour `j₀ ≠ i₀`, the limiting proportion lies in
  `(0, 1)` almost surely and eventual majority/plurality holds with probability strictly in
  `(0, 1)`.
* `Papers.«arxiv-2506.14859».twoColorPolyaLaw_forall_white_lt_black_pos`,
  `Papers.«arxiv-2506.14859».forall_white_lt_black_pos_of_hasLaw` — two-colour main theorem: if
  `0 < mw ≤ mb` and `w₀ < b₀`, then `B_n > W_n` for all `n ≥ 0` with positive probability.
* `Papers.«arxiv-2506.14859».polyaUrnLaw_forall_isMajority_pos`,
  `Papers.«arxiv-2506.14859».forall_isMajority_pos_of_hasLaw`,
  `Papers.«arxiv-2506.14859».polyaUrnLaw_forall_isPlurality_pos`,
  `Papers.«arxiv-2506.14859».forall_isPlurality_pos_of_hasLaw` — multi-colour extension for
  all-time strict majority and strict plurality when `m j ≤ m i₀` for all `j ≠ i₀`.

## Source correspondence

* Introduction convergence and tied-weight probability bounds, main two-colour theorem, and
  multi-colour remark in `sjN17.tex`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2506_14859

/-! ### Measurable asymptotic proportion and event measurability -/

/-- Measurable asymptotic proportion `(x n i₀) / ∑ j, x n j` extracted via `liminf` on `ℝ≥0∞`
and projected to `ℝ`. When the proportion converges to a nonnegative limit `L`, this equals `L`. -/
@[expose] noncomputable def limitProportion {ι : Type*} [Fintype ι] (i₀ : ι)
    (x : ℕ → ι → ℕ) : ℝ :=
  (Filter.liminf (fun n ↦ ENNReal.ofReal ((x n i₀ : ℝ) / ∑ j, (x n j : ℝ))) atTop).toReal

theorem limitProportion_def {ι : Type*} [Fintype ι] (i₀ : ι) (x : ℕ → ι → ℕ) :
    limitProportion i₀ x =
      (Filter.liminf (fun n ↦ ENNReal.ofReal ((x n i₀ : ℝ) / ∑ j, (x n j : ℝ)))
        atTop).toReal := rfl

private lemma measurable_eval_proportion {ι : Type*} [Fintype ι] (i₀ : ι) (n : ℕ) :
    Measurable fun x : ℕ → ι → ℕ ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ) := by
  let _ : Countable (ι → ℕ) := inferInstance
  exact (measurable_of_countable fun y : ι → ℕ ↦ (y i₀ : ℝ) / ∑ j, (y j : ℝ)).comp
    (measurable_pi_apply n)

/-- `limitProportion i₀` is measurable on sample paths `ℕ → ι → ℕ`. -/
@[fun_prop]
theorem measurable_limitProportion {ι : Type*} [Fintype ι] (i₀ : ι) :
    Measurable (limitProportion i₀ (ι := ι)) := by
  have heq : limitProportion i₀ =
      fun x : ℕ → ι → ℕ ↦
        (Filter.liminf (fun n ↦ ENNReal.ofReal ((x n i₀ : ℝ) / ∑ j, (x n j : ℝ)))
          atTop).toReal :=
    funext (limitProportion_def i₀)
  rw [heq]
  exact Measurable.ennreal_toReal
    (Measurable.liminf fun n ↦ (measurable_eval_proportion i₀ n).ennreal_ofReal)

/-- When the proportion of colour `i₀` converges to a nonnegative limit `L`, `limitProportion`
equals `L`. -/
theorem limitProportion_eq_of_tendsto {ι : Type*} [Fintype ι] {i₀ : ι} {x : ℕ → ι → ℕ}
    {L : ℝ} (hL : 0 ≤ L)
    (h : Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ)) atTop (𝓝 L)) :
    limitProportion i₀ x = L := by
  rw [limitProportion_def, (ENNReal.tendsto_ofReal h).liminf_eq, ENNReal.toReal_ofReal hL]

private lemma measurableSet_eventually_pred {ι : Type*} [Finite ι] (P : (ι → ℕ) → Prop) :
    MeasurableSet {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, P (x n)} := by
  let _ : Countable (ι → ℕ) := inferInstance
  have hS : MeasurableSet {y : ι → ℕ | P y} := (Set.to_countable _).measurableSet
  have heq : {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, P (x n)} =
      ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), (fun x : ℕ → ι → ℕ ↦ x n) ⁻¹' {y | P y} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ hS.preimage (measurable_pi_apply n)

private lemma measurableSet_forall_pred {ι : Type*} [Finite ι] (P : (ι → ℕ) → Prop) :
    MeasurableSet {x : ℕ → ι → ℕ | ∀ n, P (x n)} := by
  let _ : Countable (ι → ℕ) := inferInstance
  have hS : MeasurableSet {y : ι → ℕ | P y} := (Set.to_countable _).measurableSet
  have heq : {x : ℕ → ι → ℕ | ∀ n, P (x n)} =
      ⋂ n : ℕ, (fun x : ℕ → ι → ℕ ↦ x n) ⁻¹' {y | P y} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ hS.preimage (measurable_pi_apply n)

private lemma measurableSet_tendsto_proportion_const {ι : Type*} [Fintype ι] (i₀ : ι) (c : ℝ) :
    MeasurableSet {x : ℕ → ι → ℕ | Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ)) atTop (𝓝 c)} :=
  measurableSet_tendsto (𝓝 c) (measurable_eval_proportion i₀)

private lemma measurableSet_tendsto_limitProportion {ι : Type*} [Fintype ι] (i₀ : ι) :
    MeasurableSet {x : ℕ → ι → ℕ |
      limitProportion i₀ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ)) atTop (𝓝 (limitProportion i₀ x))} := by
  have hm1 : MeasurableSet {x : ℕ → ι → ℕ | limitProportion i₀ x ∈ Set.Ioo (0 : ℝ) 1} :=
    measurableSet_Ioo.preimage (measurable_limitProportion i₀)
  have hm2 : MeasurableSet {x : ℕ → ι → ℕ |
      Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ) - limitProportion i₀ x) atTop (𝓝 0)} :=
    measurableSet_tendsto (𝓝 0) fun n ↦
      (measurable_eval_proportion i₀ n).sub (measurable_limitProportion i₀)
  have heq : {x : ℕ → ι → ℕ |
      limitProportion i₀ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ)) atTop (𝓝 (limitProportion i₀ x))} =
      {x : ℕ → ι → ℕ | limitProportion i₀ x ∈ Set.Ioo (0 : ℝ) 1} ∩
        {x : ℕ → ι → ℕ | Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ) -
          limitProportion i₀ x) atTop (𝓝 0)} := by
    ext x
    simp [tendsto_sub_nhds_zero_iff]
  rw [heq]
  exact hm1.inter hm2

/-! ### Embedded pure-birth asymptotic proportion and cylinder positivity -/

private lemma pbUrnState_eq_zero_of_init_zero {ι : Type*} [Fintype ι] {m x₀ : ι → ℕ}
    (hpos : ∃ i, 0 < x₀ i) {j : ι} (hj : x₀ j = 0) (n : ℕ) (ω : ι → ℕ → ℝ) :
    pbUrnState m x₀ n ω j = 0 := by
  induction n with
  | zero => simp [pbUrnState_zero, hj]
  | succ n ih =>
    rw [pbUrnState_succ m x₀ hpos n ω]
    have hwin := pbUrnWinner_pos m x₀ hpos n ω
    have hne : j ≠ pbUrnWinner m x₀ hpos n ω := fun heq ↦ by
      rw [heq] at hj
      omega
    rw [polyaAdd_of_ne _ _ hne, ih]

private lemma pbUrnState_pos_of_init_pos {ι : Type*} [Fintype ι] (m : ι → ℕ) {x₀ : ι → ℕ}
    {i : ι} (hi : 0 < x₀ i) (n : ℕ) (ω : ι → ℕ → ℝ) :
    0 < pbUrnState m x₀ n ω i :=
  lt_of_lt_of_le hi (pbUrnState_le m x₀ n ω i)

private lemma ae_tendsto_proportion_pbUrnState {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀) :
    let _ := Classical.decEq ι
    let T : Finset ι := Finset.univ.filter fun j : ι ↦ m j = m i₀ ∧ 0 < x₀ j
    ∀ᵐ ω ∂(pbUrnMeasure ι),
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω i₀ : ℝ) / ∑ j, (pbUrnState m x₀ n ω j : ℝ))
        atTop (𝓝 (pbLimit (x₀ i₀) (m i₀) (ω i₀) / ∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j))) := by
  classical
  let T : Finset ι := Finset.univ.filter fun j : ι ↦ m j = m i₀ ∧ 0 < x₀ j
  have hpos : ∃ i, 0 < x₀ i := ⟨i₀, hx₀⟩
  have hi₀T : i₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ i₀, rfl, hx₀⟩
  have hterm_ae : ∀ j : ι, ∀ᵐ ω ∂(pbUrnMeasure ι),
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω j : ℝ) / (pbUrnState m x₀ n ω i₀ : ℝ))
        atTop (𝓝 (if j ∈ T then pbLimit (x₀ j) (m j) (ω j) / pbLimit (x₀ i₀) (m i₀) (ω i₀)
          else 0)) := fun j ↦ by
    by_cases hjT : j ∈ T
    · simp only [hjT, ↓reduceIte]
      have hjmem := (Finset.mem_filter.1 hjT).2
      exact ae_tendsto_ratio_pbUrnState_of_eq hm hx₀ hjmem.2 hjmem.1
    · simp only [hjT, ↓reduceIte]
      by_cases hj0 : x₀ j = 0
      · refine ae_of_all _ fun ω ↦ ?_
        have hzero : ∀ n, (pbUrnState m x₀ n ω j : ℝ) / (pbUrnState m x₀ n ω i₀ : ℝ) = 0 := by
          intro n
          simp [pbUrnState_eq_zero_of_init_zero hpos hj0 n ω]
        simp_rw [hzero]
        exact tendsto_const_nhds
      · have hjpos : 0 < x₀ j := Nat.pos_of_ne_zero hj0
        have hne_i₀ : j ≠ i₀ := fun heq ↦ hjT (heq ▸ hi₀T)
        have hne_m : m j ≠ m i₀ :=
          fun heq ↦ hjT (Finset.mem_filter.2 ⟨Finset.mem_univ j, heq, hjpos⟩)
        have hlt : m j < m i₀ := lt_of_le_of_ne (hmle j hne_i₀) hne_m
        exact ae_tendsto_ratio_pbUrnState_of_lt hm hx₀ hjpos hlt
  have hall_ae : ∀ᵐ ω ∂(pbUrnMeasure ι), ∀ j : ι,
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω j : ℝ) / (pbUrnState m x₀ n ω i₀ : ℝ))
        atTop (𝓝 (if j ∈ T then pbLimit (x₀ j) (m j) (ω j) / pbLimit (x₀ i₀) (m i₀) (ω i₀)
          else 0)) :=
    ae_all_iff.2 hterm_ae
  filter_upwards [hall_ae] with ω hω
  have hsum_lim :
      Tendsto (fun n ↦ (∑ j, (pbUrnState m x₀ n ω j : ℝ)) / (pbUrnState m x₀ n ω i₀ : ℝ))
        atTop (𝓝 ((∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j)) / pbLimit (x₀ i₀) (m i₀) (ω i₀))) := by
    have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ hω j
    have hlim_eq :
        (∑ j : ι, if j ∈ T then pbLimit (x₀ j) (m j) (ω j) / pbLimit (x₀ i₀) (m i₀) (ω i₀)
          else 0) =
        (∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j)) / pbLimit (x₀ i₀) (m i₀) (ω i₀) := by
      rw [← Finset.sum_filter]
      have hsub_eq : (Finset.univ.filter fun j : ι ↦ j ∈ T) = T := by
        ext j; simp
      rw [hsub_eq, Finset.sum_div]
    rw [hlim_eq] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [Finset.sum_div]
  have hden_pos :
      0 < (∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j)) / pbLimit (x₀ i₀) (m i₀) (ω i₀) := by
    refine div_pos ?_ (pbLimit_pos (by exact_mod_cast hm i₀) (ω i₀))
    exact Finset.sum_pos (fun j _ ↦ pbLimit_pos (by exact_mod_cast hm j) (ω j)) ⟨i₀, hi₀T⟩
  have hinv := hsum_lim.inv₀ hden_pos.ne'
  rw [inv_div] at hinv
  refine hinv.congr fun n ↦ ?_
  rw [inv_div]

private lemma pbUrnMeasure_pbLimit_box_pos {ι : Type*} (m x₀ : ι → ℕ)
    (S : Finset ι) {A : ι → Set ℝ} (hAm : ∀ j ∈ S, MeasurableSet (A j))
    (hApos : ∀ j ∈ S, 0 < pbProb {s | pbLimit (x₀ j) (m j) s ∈ A j}) :
    0 < pbUrnMeasure ι {ω | ∀ j ∈ S, pbLimit (x₀ j) (m j) (ω j) ∈ A j} := by
  have hbox : {ω : ι → ℕ → ℝ | ∀ j ∈ S, pbLimit (x₀ j) (m j) (ω j) ∈ A j} =
      (S : Set ι).pi fun j ↦ (pbLimit (x₀ j) (m j)) ⁻¹' A j := by
    ext ω
    simp
  rw [hbox, pbUrnMeasure_def, Measure.infinitePi_pi _ fun j hj ↦
    (hAm j (Finset.mem_coe.1 hj)).preimage (measurable_pbLimit (x₀ j) (m j))]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j hj ↦ (hApos j hj).ne')

private lemma polyaUrnLaw_eventually_isMajority_pos {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀) :
    0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} := by
  classical
  let T : Finset ι := Finset.univ.filter fun j : ι ↦ m j = m i₀ ∧ 0 < x₀ j
  have hi₀T : i₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ i₀, rfl, hx₀⟩
  let ε : ℝ := 1 / ((T.card : ℝ) + 1)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  let A : ι → Set ℝ := fun j ↦ if j = i₀ then Set.Ioi (1 : ℝ) else Set.Iio ε
  have hAm : ∀ j ∈ T, MeasurableSet (A j) := fun j _ ↦ by
    by_cases hj : j = i₀
    · simp [A, hj, measurableSet_Ioi]
    · simp [A, hj, measurableSet_Iio]
  have hApos : ∀ j ∈ T, 0 < pbProb {s | pbLimit (x₀ j) (m j) s ∈ A j} := fun j hj ↦ by
    have hjx : (0 : ℝ) < x₀ j := by exact_mod_cast (Finset.mem_filter.1 hj).2.2
    have hmj : (0 : ℝ) < m j := by exact_mod_cast hm j
    by_cases hji : j = i₀
    · subst hji
      simpa [A] using pbProb_lt_pbLimit_pos hjx hmj 1
    · simpa [A, hji] using pbProb_pbLimit_lt_pos hjx hmj hε
  let E : Set (ι → ℕ → ℝ) := {ω | ∀ j ∈ T, pbLimit (x₀ j) (m j) (ω j) ∈ A j}
  have hE_pos : 0 < pbUrnMeasure ι E := pbUrnMeasure_pbLimit_box_pos m x₀ T hAm hApos
  have hae_E : ∀ᵐ ω ∂(pbUrnMeasure ι),
      ω ∈ E → ∃ N, ∀ n ≥ N, IsMajority (pbUrnState m x₀ n ω) i₀ := by
    filter_upwards [ae_tendsto_proportion_pbUrnState hm hx₀ hmle] with ω hlim hωE
    have hYi₀ : 1 < pbLimit (x₀ i₀) (m i₀) (ω i₀) := by
      simpa [A] using hωE i₀ hi₀T
    have hsum_er : ∑ j ∈ T.erase i₀, pbLimit (x₀ j) (m j) (ω j) < 1 := by
      have hle_sum : ∑ j ∈ T.erase i₀, pbLimit (x₀ j) (m j) (ω j) ≤
          ((T.erase i₀).card : ℝ) * ε := by
        have hlt_pt : ∀ j ∈ T.erase i₀, pbLimit (x₀ j) (m j) (ω j) ≤ ε := fun j hj ↦ by
          have hjT := Finset.mem_of_mem_erase hj
          have hjne := Finset.ne_of_mem_erase hj
          exact le_of_lt (by simpa [A, hjne] using hωE j hjT)
        exact (Finset.sum_le_sum hlt_pt).trans (by simp [nsmul_eq_mul])
      have hcard : ((T.erase i₀).card : ℝ) ≤ (T.card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      have h1 : ((T.erase i₀).card : ℝ) * ε ≤ (T.card : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hcard hε.le
      have h2 : (T.card : ℝ) * ε < 1 := by
        dsimp only [ε]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      exact lt_of_le_of_lt (hle_sum.trans h1) h2
    have hsum_lt : ∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j) < 2 * pbLimit (x₀ i₀) (m i₀) (ω i₀) := by
      rw [← Finset.add_sum_erase T _ hi₀T]
      linarith
    have hsum_pos : 0 < ∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j) :=
      Finset.sum_pos (fun j _ ↦ pbLimit_pos (by exact_mod_cast hm j) (ω j)) ⟨i₀, hi₀T⟩
    have hlim_gt : (1 / 2 : ℝ) <
        pbLimit (x₀ i₀) (m i₀) (ω i₀) / ∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j) := by
      rw [lt_div_iff₀ hsum_pos]
      linarith
    have hevent : ∀ᶠ n in atTop,
        (1 / 2 : ℝ) < (pbUrnState m x₀ n ω i₀ : ℝ) / ∑ j, (pbUrnState m x₀ n ω j : ℝ) :=
      hlim.eventually (lt_mem_nhds hlim_gt)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [isMajority_iff_sum_lt_two_mul]
    have hsum_state_pos : (0 : ℝ) < ∑ j, (pbUrnState m x₀ n ω j : ℝ) := by
      have hi₀_pos := pbUrnState_pos_of_init_pos m hx₀ n ω
      have hle : (pbUrnState m x₀ n ω i₀ : ℝ) ≤ ∑ j, (pbUrnState m x₀ n ω j : ℝ) :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
      have hi₀_r : (0 : ℝ) < pbUrnState m x₀ n ω i₀ := by exact_mod_cast hi₀_pos
      linarith
    have hratio := (lt_div_iff₀ hsum_state_pos).1 (hN n hn)
    have hreal : (∑ j, (pbUrnState m x₀ n ω j : ℝ)) < 2 * (pbUrnState m x₀ n ω i₀ : ℝ) := by
      linarith
    exact_mod_cast hreal
  let B : Set (ι → ℕ → ℝ) := {ω | ∃ N, ∀ n ≥ N, IsMajority (pbUrnState m x₀ n ω) i₀}
  have hB_pos : 0 < pbUrnMeasure ι B := by
    by_contra hnot
    have hB0 : pbUrnMeasure ι B = 0 := le_antisymm (not_lt.1 hnot) bot_le
    have hE_null : pbUrnMeasure ι E = 0 := by
      refine measure_mono_null (fun ω hωE ↦ ?_) (measure_union_null hB0 (ae_iff.1 hae_E))
      by_cases hB : ω ∈ B
      · exact Or.inl hB
      · exact Or.inr fun imp ↦ hB (imp hωE)
    exact hE_pos.ne' hE_null
  have hmeas_set : MeasurableSet {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} :=
    measurableSet_eventually_pred (fun s ↦ IsMajority s i₀)
  rwa [← (hasLaw_pbUrnState hm x₀).measure_eq hmeas_set]

private lemma polyaUrnLaw_eventually_isPlurality_lt_one {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀i : 0 < x₀ i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) :
    polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} < 1 := by
  classical
  obtain ⟨j₀, hj₀ne, hj₀eq, hj₀pos⟩ := hmtie
  let S : Finset ι := {i₀, j₀}
  let A : ι → Set ℝ := fun j ↦ if j = i₀ then Set.Iio (1 : ℝ) else Set.Ioi (1 : ℝ)
  have hAm : ∀ j ∈ S, MeasurableSet (A j) := fun j _ ↦ by
    by_cases hj : j = i₀
    · simp [A, hj, measurableSet_Iio]
    · simp [A, hj, measurableSet_Ioi]
  have hApos : ∀ j ∈ S, 0 < pbProb {s | pbLimit (x₀ j) (m j) s ∈ A j} := fun j hj ↦ by
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · simpa [A] using pbProb_pbLimit_lt_pos (by exact_mod_cast hx₀i) (by exact_mod_cast hm j)
        one_pos
    · have hj_eq : j = j₀ := Finset.mem_singleton.1 hj'
      subst hj_eq
      simpa [A, hj₀ne] using pbProb_lt_pbLimit_pos (by exact_mod_cast hj₀pos)
        (by exact_mod_cast hm j) 1
  let E : Set (ι → ℕ → ℝ) := {ω | ∀ j ∈ S, pbLimit (x₀ j) (m j) (ω j) ∈ A j}
  have hE_pos : 0 < pbUrnMeasure ι E := pbUrnMeasure_pbLimit_box_pos m x₀ S hAm hApos
  have hae_not : ∀ᵐ ω ∂(pbUrnMeasure ι),
      ω ∈ E → ¬ (∃ N, ∀ n ≥ N, IsPlurality (pbUrnState m x₀ n ω) i₀) := by
    filter_upwards [ae_tendsto_ratio_pbUrnState_of_eq hm hx₀i hj₀pos hj₀eq] with ω hlim hωE ⟨N, hN⟩
    have hYi₀ : pbLimit (x₀ i₀) (m i₀) (ω i₀) < 1 := by
      simpa [A] using hωE i₀ (Finset.mem_insert_self _ _)
    have hYj₀ : 1 < pbLimit (x₀ j₀) (m j₀) (ω j₀) := by
      simpa [A, hj₀ne] using hωE j₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hratio_gt : 1 < pbLimit (x₀ j₀) (m j₀) (ω j₀) / pbLimit (x₀ i₀) (m i₀) (ω i₀) :=
      (one_lt_div (pbLimit_pos (by exact_mod_cast hm i₀) (ω i₀))).2 (hYi₀.trans hYj₀)
    have hev : ∀ᶠ n in atTop,
        1 < (pbUrnState m x₀ n ω j₀ : ℝ) / (pbUrnState m x₀ n ω i₀ : ℝ) :=
      hlim.eventually (lt_mem_nhds hratio_gt)
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    let n : ℕ := max N M
    have hi₀_r : (0 : ℝ) < pbUrnState m x₀ n ω i₀ := by
      exact_mod_cast pbUrnState_pos_of_init_pos m hx₀i n ω
    have hlt_r : (pbUrnState m x₀ n ω i₀ : ℝ) < (pbUrnState m x₀ n ω j₀ : ℝ) :=
      (one_lt_div hi₀_r).1 (hM n (le_max_right N M))
    have hlt_nat : pbUrnState m x₀ n ω i₀ < pbUrnState m x₀ n ω j₀ := by exact_mod_cast hlt_r
    have hpl : pbUrnState m x₀ n ω j₀ < pbUrnState m x₀ n ω i₀ :=
      (isPlurality_iff _ _).1 (hN n (le_max_left N M)) j₀ hj₀ne
    omega
  let B : Set (ι → ℕ → ℝ) := {ω | ∃ N, ∀ n ≥ N, IsPlurality (pbUrnState m x₀ n ω) i₀}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ j ∈ S, (fun ω : ι → ℕ → ℝ ↦ pbLimit (x₀ j) (m j) (ω j)) ⁻¹' A j := by
      ext ω
      simp [E]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j hj ↦
      (hAm j hj).preimage ((measurable_pbLimit (x₀ j) (m j)).comp (measurable_pi_apply j))
  have hB_le : pbUrnMeasure ι B ≤ pbUrnMeasure ι Eᶜ := by
    have hae_sub : ∀ᵐ ω ∂(pbUrnMeasure ι), ω ∈ B → ω ∈ Eᶜ := by
      filter_upwards [hae_not] with ω hnot hB hE
      exact hnot hE hB
    exact measure_mono_ae hae_sub
  have hB_lt : pbUrnMeasure ι B < 1 := by
    rw [measure_compl hE_meas (measure_ne_top _ _), measure_univ] at hB_le
    refine lt_of_le_of_lt hB_le ?_
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hE_pos.ne'
  have hmeas_set : MeasurableSet {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} :=
    measurableSet_eventually_pred (fun s ↦ IsPlurality s i₀)
  rwa [← (hasLaw_pbUrnState hm x₀).measure_eq hmeas_set]

/-! ### Introduction convergence and probability bounds -/

/-- If colour `i₀` has `0 < x₀ i₀` and strictly maximal replacement weight `m i₀ > m j` for all
`j ≠ i₀`, then the proportion of colour `i₀` tends to `1` almost surely under `polyaUrnLaw`. -/
theorem polyaUrnLaw_ae_tendsto_proportion_eq_one {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmlt : ∀ j, j ≠ i₀ → m j < m i₀) :
    ∀ᵐ x ∂(polyaUrnLaw m x₀),
      Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ)) atTop (𝓝 1) := by
  classical
  let T : Finset ι := Finset.univ.filter fun j : ι ↦ m j = m i₀ ∧ 0 < x₀ j
  have hT_eq : T = {i₀} := by
    ext j
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hmj, _⟩
      by_contra hne
      exact (hmlt j hne).ne hmj
    · intro hji
      subst hji
      exact ⟨rfl, hx₀⟩
  have hae_pb : ∀ᵐ ω ∂(pbUrnMeasure ι),
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω i₀ : ℝ) / ∑ j, (pbUrnState m x₀ n ω j : ℝ))
        atTop (𝓝 1) := by
    filter_upwards [ae_tendsto_proportion_pbUrnState hm hx₀ fun j hj ↦ (hmlt j hj).le] with ω hω
    have hsumT : ∑ j ∈ T, pbLimit (x₀ j) (m j) (ω j) = pbLimit (x₀ i₀) (m i₀) (ω i₀) := by
      rw [hT_eq, Finset.sum_singleton]
    rw [hsumT, div_self (pbLimit_pos (by exact_mod_cast hm i₀) (ω i₀)).ne'] at hω
    exact hω
  rw [← (hasLaw_pbUrnState hm x₀).map_eq,
    ae_map_iff (hasLaw_pbUrnState hm x₀).aemeasurable (measurableSet_tendsto_proportion_const i₀ 1)]
  exact hae_pb

/-- `HasLaw` transport of `polyaUrnLaw_ae_tendsto_proportion_eq_one` to any probability space. -/
theorem ae_tendsto_proportion_eq_one_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {m : ι → ℕ} (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmlt : ∀ j, j ≠ i₀ → m j < m i₀) {X : Ω → ℕ → ι → ℕ}
    (hX : HasLaw X (polyaUrnLaw m x₀) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (X ω n i₀ : ℝ) / ∑ j, (X ω n j : ℝ)) atTop (𝓝 1) :=
  ae_of_ae_map hX.aemeasurable
    (hX.map_eq.symm ▸ polyaUrnLaw_ae_tendsto_proportion_eq_one hm hx₀ hmlt)

/-- When `m j ≤ m i₀` for all `j ≠ i₀` and at least one other initially present colour `j₀ ≠ i₀`
ties `m j₀ = m i₀`, the proportion of colour `i₀` converges almost surely under `polyaUrnLaw`
to `limitProportion i₀ x ∈ (0, 1)`. -/
theorem polyaUrnLaw_ae_tendsto_limitProportion {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) :
    ∀ᵐ x ∂(polyaUrnLaw m x₀),
      limitProportion i₀ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ (x n i₀ : ℝ) / ∑ j, (x n j : ℝ)) atTop (𝓝 (limitProportion i₀ x)) := by
  classical
  obtain ⟨j₀, hj₀ne, hj₀eq, hj₀pos⟩ := hmtie
  let T : Finset ι := Finset.univ.filter fun j : ι ↦ m j = m i₀ ∧ 0 < x₀ j
  have hi₀T : i₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ i₀, rfl, hx₀⟩
  have hj₀T : j₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀eq, hj₀pos⟩
  have hae_pb : ∀ᵐ ω ∂(pbUrnMeasure ι),
      limitProportion i₀ (fun n ↦ pbUrnState m x₀ n ω) ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ (pbUrnState m x₀ n ω i₀ : ℝ) / ∑ j, (pbUrnState m x₀ n ω j : ℝ))
        atTop (𝓝 (limitProportion i₀ (fun n ↦ pbUrnState m x₀ n ω))) := by
    filter_upwards [ae_tendsto_proportion_pbUrnState hm hx₀ hmle] with ω hω
    let Y : ι → ℝ := fun j ↦ pbLimit (x₀ j) (m j) (ω j)
    have hYpos : ∀ j, 0 < Y j := fun j ↦ pbLimit_pos (by exact_mod_cast hm j) (ω j)
    have hsum_er_pos : 0 < ∑ j ∈ T.erase i₀, Y j :=
      Finset.sum_pos (fun j _ ↦ hYpos j) ⟨j₀, Finset.mem_erase.2 ⟨hj₀ne, hj₀T⟩⟩
    have hsum_gt : Y i₀ < ∑ j ∈ T, Y j := by
      rw [← Finset.add_sum_erase T Y hi₀T]
      linarith
    have hsum_pos : 0 < ∑ j ∈ T, Y j := (hYpos i₀).trans hsum_gt
    have hL_mem : Y i₀ / ∑ j ∈ T, Y j ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (hYpos i₀) hsum_pos, (div_lt_one hsum_pos).2 hsum_gt⟩
    have hlim_eq : limitProportion i₀ (fun n ↦ pbUrnState m x₀ n ω) = Y i₀ / ∑ j ∈ T, Y j :=
      limitProportion_eq_of_tendsto hL_mem.1.le hω
    rw [hlim_eq]
    exact ⟨hL_mem, hω⟩
  rw [← (hasLaw_pbUrnState hm x₀).map_eq,
    ae_map_iff (hasLaw_pbUrnState hm x₀).aemeasurable (measurableSet_tendsto_limitProportion i₀)]
  exact hae_pb

/-- `HasLaw` transport of `polyaUrnLaw_ae_tendsto_limitProportion`: there exists a measurable
random variable `L : Ω → ℝ` taking values in `(0, 1)` a.s. to which colour `i₀`'s proportion
converges a.s. -/
theorem exists_ae_tendsto_proportion_mem_Ioo_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {m : ι → ℕ} (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι}
    (hx₀ : 0 < x₀ i₀) (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) {X : Ω → ℕ → ι → ℕ}
    (hX : HasLaw X (polyaUrnLaw m x₀) P) :
    ∃ L : Ω → ℝ, Measurable L ∧ ∀ᵐ ω ∂P,
      L ω ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ (X ω n i₀ : ℝ) / ∑ j, (X ω n j : ℝ)) atTop (𝓝 (L ω)) := by
  have hcomp_aem : AEMeasurable (fun ω ↦ limitProportion i₀ (X ω)) P :=
    (measurable_limitProportion i₀).comp_aemeasurable hX.aemeasurable
  let L : Ω → ℝ := hcomp_aem.mk _
  refine ⟨L, hcomp_aem.measurable_mk, ?_⟩
  have hae_map : ∀ᵐ ω ∂P,
      limitProportion i₀ (X ω) ∈ Set.Ioo (0 : ℝ) 1 ∧
      Tendsto (fun n ↦ (X ω n i₀ : ℝ) / ∑ j, (X ω n j : ℝ))
        atTop (𝓝 (limitProportion i₀ (X ω))) :=
    ae_of_ae_map hX.aemeasurable
      (hX.map_eq.symm ▸ polyaUrnLaw_ae_tendsto_limitProportion hm hx₀ hmle hmtie)
  filter_upwards [hae_map, hcomp_aem.ae_eq_mk] with ω hω heq
  dsimp only [L]
  rwa [← heq]

/-- In the tied maximal-weight regime, eventual strict majority of colour `i₀` occurs with
probability strictly between `0` and `1` under `polyaUrnLaw`. -/
theorem polyaUrnLaw_eventually_isMajority_pos_and_lt_one {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) :
    0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} ∧
    polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} < 1 := by
  refine ⟨polyaUrnLaw_eventually_isMajority_pos hm hx₀ hmle, ?_⟩
  have hsub : {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} ⊆
      {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} := fun x ⟨N, hN⟩ ↦
    ⟨N, fun n hn ↦ (hN n hn).isPlurality⟩
  exact lt_of_le_of_lt (measure_mono hsub) (polyaUrnLaw_eventually_isPlurality_lt_one hm hx₀ hmtie)

/-- `HasLaw` transport of `polyaUrnLaw_eventually_isMajority_pos_and_lt_one`. -/
theorem eventually_isMajority_pos_and_lt_one_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {m : ι → ℕ} (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι}
    (hx₀ : 0 < x₀ i₀) (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) {X : Ω → ℕ → ι → ℕ}
    (hX : HasLaw X (polyaUrnLaw m x₀) P) :
    0 < P {ω | ∃ N, ∀ n ≥ N, IsMajority (X ω n) i₀} ∧
    P {ω | ∃ N, ∀ n ≥ N, IsMajority (X ω n) i₀} < 1 := by
  rw [hX.measure_eq (measurableSet_eventually_pred (fun s ↦ IsMajority s i₀))]
  exact polyaUrnLaw_eventually_isMajority_pos_and_lt_one hm hx₀ hmle hmtie

/-- In the tied maximal-weight regime, eventual strict plurality of colour `i₀` occurs with
probability strictly between `0` and `1` under `polyaUrnLaw`. -/
theorem polyaUrnLaw_eventually_isPlurality_pos_and_lt_one {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hx₀ : 0 < x₀ i₀)
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) :
    0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} ∧
    polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} < 1 := by
  have hsub : {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} ⊆
      {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} := fun x ⟨N, hN⟩ ↦
    ⟨N, fun n hn ↦ (hN n hn).isPlurality⟩
  exact ⟨lt_of_lt_of_le (polyaUrnLaw_eventually_isMajority_pos hm hx₀ hmle) (measure_mono hsub),
    polyaUrnLaw_eventually_isPlurality_lt_one hm hx₀ hmtie⟩

/-- `HasLaw` transport of `polyaUrnLaw_eventually_isPlurality_pos_and_lt_one`. -/
theorem eventually_isPlurality_pos_and_lt_one_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {m : ι → ℕ} (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι}
    (hx₀ : 0 < x₀ i₀) (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (hmtie : ∃ j, j ≠ i₀ ∧ m j = m i₀ ∧ 0 < x₀ j) {X : Ω → ℕ → ι → ℕ}
    (hX : HasLaw X (polyaUrnLaw m x₀) P) :
    0 < P {ω | ∃ N, ∀ n ≥ N, IsPlurality (X ω n) i₀} ∧
    P {ω | ∃ N, ∀ n ≥ N, IsPlurality (X ω n) i₀} < 1 := by
  rw [hX.measure_eq (measurableSet_eventually_pred (fun s ↦ IsPlurality s i₀))]
  exact polyaUrnLaw_eventually_isPlurality_pos_and_lt_one hm hx₀ hmle hmtie

/-! ### Main two-colour theorem and multi-colour extensions -/

/-- **Main theorem (canonical law)**: in a two-colour unfair Pólya urn with `0 < mw ≤ mb` and
initial counts `w₀ < b₀` (allowing `w₀ = 0`), there is a positive probability that `W_n < B_n`
for all `n ≥ 0`. -/
theorem twoColorPolyaLaw_forall_white_lt_black_pos {mb mw b₀ w₀ : ℕ}
    (hmb : 0 < mb) (hmw : 0 < mw) (hm : mw ≤ mb) (h0 : w₀ < b₀) :
    0 < twoColorPolyaLaw mb mw b₀ w₀ {bw | ∀ n, (bw n).2 < (bw n).1} := by
  let m : Bool → ℕ := fun c ↦ cond c mb mw
  let x₀ : Bool → ℕ := fun c ↦ cond c b₀ w₀
  have hm_pos : ∀ c, 0 < m c := fun c ↦ by cases c <;> simp [m, hmb, hmw]
  have hmle : ∀ c, c ≠ true → m c ≤ m true := fun c hc ↦ by
    cases c
    · simpa [m] using hm
    · exact absurd rfl hc
  have hx₀_pos : 0 < x₀ true := by simp [x₀]; omega
  have hmaj0 : IsMajority x₀ true := by
    rw [isMajority_bool_true_iff]
    simpa [x₀] using h0
  have hev_pos := polyaUrnLaw_eventually_isMajority_pos hm_pos hx₀_pos hmle
  have hall_pos := polyaUrnLaw_pos_forall_isMajority_of_pos_eventually hm_pos x₀ true hmaj0 hev_pos
  let f : (ℕ → Bool → ℕ) → (ℕ → ℕ × ℕ) := fun x n ↦ (x n true, x n false)
  have hf : Measurable f := measurable_pi_iff.2 fun n ↦
    ((measurable_pi_apply true).comp (measurable_pi_apply n)).prodMk
      ((measurable_pi_apply false).comp (measurable_pi_apply n))
  have hS : MeasurableSet {bw : ℕ → ℕ × ℕ | ∀ n, (bw n).2 < (bw n).1} := by
    have heq : {bw : ℕ → ℕ × ℕ | ∀ n, (bw n).2 < (bw n).1} =
        ⋂ n : ℕ, (fun bw : ℕ → ℕ × ℕ ↦ bw n) ⁻¹' {p : ℕ × ℕ | p.2 < p.1} := by
      ext bw; simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      (measurableSet_lt measurable_snd measurable_fst).preimage (measurable_pi_apply n)
  have hpre : f ⁻¹' {bw : ℕ → ℕ × ℕ | ∀ n, (bw n).2 < (bw n).1} =
      {x : ℕ → Bool → ℕ | ∀ n, IsMajority (x n) true} := by
    ext x
    simp [f]
  rw [← polyaUrnLaw_map_pair_eq_twoColorPolyaLaw mb mw b₀ w₀, Measure.map_apply hf hS, hpre]
  exact hall_pos

/-- **Main theorem (`HasLaw` form)**: for any two-colour Pólya urn process `(B, W)` on a
probability space `(Ω, P)` with `0 < mw ≤ mb` and `w₀ < b₀`, `P {ω | ∀ n, W ω n < B ω n} > 0`. -/
theorem forall_white_lt_black_pos_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mb mw b₀ w₀ : ℕ} (hmb : 0 < mb) (hmw : 0 < mw) (hm : mw ≤ mb) (h0 : w₀ < b₀)
    {B W : Ω → ℕ → ℕ}
    (hBW : HasLaw (fun ω n ↦ (B ω n, W ω n)) (twoColorPolyaLaw mb mw b₀ w₀) P) :
    0 < P {ω | ∀ n, W ω n < B ω n} := by
  have hS : MeasurableSet {bw : ℕ → ℕ × ℕ | ∀ n, (bw n).2 < (bw n).1} := by
    have heq : {bw : ℕ → ℕ × ℕ | ∀ n, (bw n).2 < (bw n).1} =
        ⋂ n : ℕ, (fun bw : ℕ → ℕ × ℕ ↦ bw n) ⁻¹' {p : ℕ × ℕ | p.2 < p.1} := by
      ext bw; simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      (measurableSet_lt measurable_snd measurable_fst).preimage (measurable_pi_apply n)
  exact (hBW.measure_eq hS).symm ▸ twoColorPolyaLaw_forall_white_lt_black_pos hmb hmw hm h0

/-- **Multi-colour majority extension**: if `m j ≤ m i₀` for all `j ≠ i₀` and colour `i₀` has a
strict majority at time `0`, then colour `i₀` holds a strict majority at all times `n ≥ 0` with
positive probability under `polyaUrnLaw`. -/
theorem polyaUrnLaw_forall_isMajority_pos {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (h0 : IsMajority x₀ i₀) :
    0 < polyaUrnLaw m x₀ {x | ∀ n, IsMajority (x n) i₀} := by
  classical
  have hx₀ : 0 < x₀ i₀ := by
    rw [isMajority_iff] at h0
    have h0' : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, x₀ j := Nat.zero_le _
    omega
  exact polyaUrnLaw_pos_forall_isMajority_of_pos_eventually hm x₀ i₀ h0
    (polyaUrnLaw_eventually_isMajority_pos hm hx₀ hmle)

/-- `HasLaw` transport of `polyaUrnLaw_forall_isMajority_pos`. -/
theorem forall_isMajority_pos_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {m : ι → ℕ} (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι}
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀) (h0 : IsMajority x₀ i₀) {X : Ω → ℕ → ι → ℕ}
    (hX : HasLaw X (polyaUrnLaw m x₀) P) :
    0 < P {ω | ∀ n, IsMajority (X ω n) i₀} := by
  rw [hX.measure_eq (measurableSet_forall_pred (fun s ↦ IsMajority s i₀))]
  exact polyaUrnLaw_forall_isMajority_pos hm hmle h0

/-- **Multi-colour plurality extension**: if `m j ≤ m i₀` for all `j ≠ i₀` and colour `i₀` holds
a strict plurality at time `0`, then colour `i₀` holds a strict plurality at all times `n ≥ 0` with
positive probability under `polyaUrnLaw`. -/
theorem polyaUrnLaw_forall_isPlurality_pos {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι} (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀)
    (h0 : IsPlurality x₀ i₀) :
    0 < polyaUrnLaw m x₀ {x | ∀ n, IsPlurality (x n) i₀} := by
  rcases subsingleton_or_nontrivial ι with hsub | hnontriv
  · have huniv : {x : ℕ → ι → ℕ | ∀ n, IsPlurality (x n) i₀} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro n j hj
      exact absurd (Subsingleton.elim j i₀) hj
    rw [huniv, measure_univ]
    exact zero_lt_one
  · obtain ⟨j, hj⟩ := exists_ne i₀
    have hx₀ : 0 < x₀ i₀ := lt_of_le_of_lt (Nat.zero_le _) ((isPlurality_iff x₀ i₀).1 h0 j hj)
    have hsub : {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsMajority (x n) i₀} ⊆
        {x : ℕ → ι → ℕ | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} := fun x ⟨N, hN⟩ ↦
      ⟨N, fun n hn ↦ (hN n hn).isPlurality⟩
    have hev : 0 < polyaUrnLaw m x₀ {x | ∃ N, ∀ n ≥ N, IsPlurality (x n) i₀} :=
      lt_of_lt_of_le (polyaUrnLaw_eventually_isMajority_pos hm hx₀ hmle) (measure_mono hsub)
    exact polyaUrnLaw_pos_forall_isPlurality_of_pos_eventually hm x₀ i₀ h0 hev

/-- `HasLaw` transport of `polyaUrnLaw_forall_isPlurality_pos`. -/
theorem forall_isPlurality_pos_of_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {m : ι → ℕ} (hm : ∀ j, 0 < m j) {x₀ : ι → ℕ} {i₀ : ι}
    (hmle : ∀ j, j ≠ i₀ → m j ≤ m i₀) (h0 : IsPlurality x₀ i₀) {X : Ω → ℕ → ι → ℕ}
    (hX : HasLaw X (polyaUrnLaw m x₀) P) :
    0 < P {ω | ∀ n, IsPlurality (X ω n) i₀} := by
  rw [hX.measure_eq (measurableSet_forall_pred (fun s ↦ IsPlurality s i₀))]
  exact polyaUrnLaw_forall_isPlurality_pos hm hmle h0

end Papers.arxiv_2506_14859

end
