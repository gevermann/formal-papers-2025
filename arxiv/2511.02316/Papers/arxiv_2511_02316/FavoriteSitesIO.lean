module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangshuo Zhou, Zechun Hu, Renming Song,
   "Favorite sites of one-dimensional asymmetric simple random walk", arXiv:2511.02316v1,
   https://arxiv.org/abs/2511.02316. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02316.StoppingTimes
import all Papers.arxiv_2511_02316.StoppingTimes

/-!
# Infinitely Many Occurrences of $r$ Favorite Sites (Lemmas 3.1–3.2 and Theorem 1.1)

This module formalizes Lemma 3.1 (`lem3.3`), Lemma 3.2 (`lem:3.2`), the strong Markov lower bound
for the monotone excursion events $\widetilde{C}_m^1 \cap \cdots \cap \widetilde{C}_m^k \subseteq
C_m^k$, Equations (3.1)–(3.2), the transience of the favorite-site process $(\mathcal{K}(n))_{n \ge
1}$, the tail-increment invariance of $\{g(r) = \infty\}$, and Theorem 1.1 (`thm:1.1`) from
Section 3 of Guangshuo Zhou, Zechun Hu, and Renming Song, *Favorite sites of one-dimensional
asymmetric simple random walk* (`arXiv:2511.02316v1`).

## Main declarations

* `Papers.«arxiv-2511.02316».lem_3_1_prob_sum_indicator_gt_ge`,
  `Papers.«arxiv-2511.02316».lem_3_1_prob_sum_indicator_gt_ge_of_le`,
  `Papers.«arxiv-2511.02316».lem_3_1_prob_card_filter_gt_ge`,
  `Papers.«arxiv-2511.02316».lem_3_1_prob_card_filter_gt_ge_of_le`: Lemma 3.1 (`lem3.3`).
* `Papers.«arxiv-2511.02316».lem_3_2_prob_frequently_ge`: Lemma 3.2 (`lem:3.2`).
* `Papers.«arxiv-2511.02316».iInter_eventCTilde_subset_eventC`,
  `Papers.«arxiv-2511.02316».eventC_subset_eventCExists`,
  `Papers.«arxiv-2511.02316».prob_iInter_eventCTilde_ge`,
  `Papers.«arxiv-2511.02316».prob_eventC_ge`,
  `Papers.«arxiv-2511.02316».prob_frequently_favoriteSiteCount_eq_ge`: stopping-time inclusions and
  Equations (3.1)–(3.2).
* `Papers.«arxiv-2511.02316».ae_forall_not_frequently_mem_favoriteSiteSet`,
  `Papers.«arxiv-2511.02316».frequently_favoriteSiteCount_eq_iff_of_tail_increments`,
  `Papers.«arxiv-2511.02316».thm_1_1_favoriteSiteCount_eq_frequently_ae`,
  `Papers.«arxiv-2511.02316».thm_1_1_prob_infinite_favoriteSiteCount_eq_one`, and
  `IsAsymmetricSimpleRandomWalk.thm_1_1_favoriteSiteCount_eq_frequently_ae`:
  transience of $(\mathcal{K}(n))_{n \ge 1}$, tail-event invariance, and Theorem 1.1 (`thm:1.1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_02316

/-! ### 1. Lemma 3.1 (`lem3.3`, `Hu-Song-Zhou-11-4.tex:275-295`) -/

private theorem sum_indicator_Icc_eq_card_filter {Ω : Type*} (A : ℕ → Set Ω)
    [∀ j ω, Decidable (ω ∈ A j)] (n : ℕ) (ω : Ω) :
    ∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω =
      (((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card : ℝ) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ω ∈ A j <;> simp [hj]

private theorem measurable_card_filter_Icc {Ω : Type*} [MeasurableSpace Ω]
    {A : ℕ → Set Ω} [∀ j ω, Decidable (ω ∈ A j)] {n : ℕ}
    (hA : ∀ j ∈ Finset.Icc 1 n, MeasurableSet (A j)) :
    Measurable fun ω : Ω ↦ ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card := by
  have hsum : (fun ω : Ω ↦ ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card) =
      fun ω : Ω ↦ ∑ j ∈ Finset.Icc 1 n, (A j).indicator (fun _ ↦ (1 : ℕ)) ω := by
    funext ω; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : ω ∈ A j <;> simp [hj]
  rw [hsum]
  exact Finset.measurable_sum (Finset.Icc 1 n) fun j hj ↦ measurable_const.indicator (hA j hj)

private theorem integrable_and_integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hint_s, hsum_s⟩ := ih hf_s
    simp_rw [Finset.sum_insert ha]
    exact ⟨hf_a.add hint_s, by rw [integral_add hf_a hint_s, hsum_s]⟩

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P :=
  (integrable_and_integral_finset_sum_real P s hf).2

/-- Lemma 3.1 (`lem3.3`, `Hu-Song-Zhou-11-4.tex:275-295`), lower-bound form:
if $\mathbf{P}(A_j) \ge c$ for all $j \in \{1, \dots, n\}$ where $n \ge 1$, then for any
$k \le n$, $\mathbf{P}(\sum_{j=1}^n 1_{A_j} > k) \ge c - \frac{k(k+1)}{2n}$. -/
theorem lem_3_1_prob_sum_indicator_gt_ge_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ} (hn : 1 ≤ n)
    {A : ℕ → Set Ω} (hA : ∀ j ∈ Finset.Icc 1 n, MeasurableSet (A j))
    {c : ℝ} (hc : ∀ j ∈ Finset.Icc 1 n, c ≤ P.real (A j)) (hk : k ≤ n) :
    c - (k * (k + 1) : ℝ) / (2 * n) ≤
      P.real {ω : Ω | (k : ℝ) < ∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω} := by
  classical
  let N : Ω → ℕ := fun ω ↦ ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card
  have hNm : Measurable N := measurable_card_filter_Icc hA
  have hN_le : ∀ ω : Ω, N ω ≤ n := fun ω ↦
    (Finset.card_filter_le _ _).trans (by simp)
  let Q : ℕ → Set Ω := fun m ↦ {ω : Ω | N ω = m}
  have hQm : ∀ m : ℕ, MeasurableSet (Q m) := fun m ↦ hNm (measurableSet_singleton m)
  have hpt_sum : (fun ω : Ω ↦ ∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω) =
      fun ω : Ω ↦ ∑ m ∈ Finset.range (n + 1), (m : ℝ) * (Q m).indicator (1 : Ω → ℝ) ω := by
    funext ω; rw [sum_indicator_Icc_eq_card_filter]
    have hmem : N ω ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hN_le ω))
    rw [Finset.sum_eq_single (N ω)]
    · simp [Q, N]
    · intro m _ hm; simp [Q, N, Ne.symm hm]
    · intro hnot; exact absurd hmem hnot
  have hint_A : ∀ j ∈ Finset.Icc 1 n, Integrable ((A j).indicator (1 : Ω → ℝ)) P :=
    fun j hj ↦ (integrable_const (1 : ℝ)).indicator (hA j hj)
  have hint_Q : ∀ m : ℕ, Integrable (fun ω ↦ (m : ℝ) * (Q m).indicator (1 : Ω → ℝ) ω) P :=
    fun m ↦ ((integrable_const (1 : ℝ)).indicator (hQm m)).const_mul (m : ℝ)
  have hE_eq : ∑ j ∈ Finset.Icc 1 n, P.real (A j) =
      ∑ m ∈ Finset.range (n + 1), (m : ℝ) * P.real (Q m) := by
    have h1 : ∫ ω, (∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω) ∂P =
        ∑ j ∈ Finset.Icc 1 n, P.real (A j) := by
      rw [integral_finset_sum_real P _ hint_A]
      exact Finset.sum_congr rfl fun j hj ↦ integral_indicator_one (hA j hj)
    have h2 : ∫ ω, (∑ m ∈ Finset.range (n + 1), (m : ℝ) * (Q m).indicator (1 : Ω → ℝ) ω) ∂P =
        ∑ m ∈ Finset.range (n + 1), (m : ℝ) * P.real (Q m) := by
      rw [integral_finset_sum_real P _ fun m _ ↦ hint_Q m]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_const_mul, integral_indicator_one (hQm m)]
    rw [← h1, ← h2, hpt_sum]
  have hnc_le : (n : ℝ) * c ≤ ∑ m ∈ Finset.range (n + 1), (m : ℝ) * P.real (Q m) := by
    rw [← hE_eq]
    calc (n : ℝ) * c = ∑ _j ∈ Finset.Icc 1 n, c := by simp
      _ ≤ ∑ j ∈ Finset.Icc 1 n, P.real (A j) := Finset.sum_le_sum hc
  let E : Set Ω := {ω : Ω | (k : ℝ) < ∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω}
  have hE_set : E = {ω : Ω | k < N ω} := by
    ext ω; simp only [E, N, Set.mem_ofPred_eq, sum_indicator_Icc_eq_card_filter, Nat.cast_lt]
  have hEm : MeasurableSet E := hE_set ▸ hNm (MeasurableSet.of_discrete (s := Set.Ioi k))
  have hpt_E : ∀ ω : Ω, E.indicator (1 : Ω → ℝ) ω =
      ∑ m ∈ Finset.Ico (k + 1) (n + 1), (Q m).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    rw [hE_set]
    by_cases hgt : k < N ω
    · have hmem : N ω ∈ Finset.Ico (k + 1) (n + 1) :=
        Finset.mem_Ico.mpr ⟨hgt, Nat.lt_succ_of_le (hN_le ω)⟩
      rw [Set.indicator_of_mem hgt, Pi.one_apply, Finset.sum_eq_single (N ω)]
      · simp [Q]
      · intro m _ hm; simp [Q, Ne.symm hm]
      · intro hnot; exact absurd hmem hnot
    · rw [Set.indicator_of_notMem hgt, Finset.sum_eq_zero]
      intro m hm
      have hne : N ω ≠ m := by have := (Finset.mem_Ico.mp hm).1; omega
      simp [Q, hne]
  have hP_E : P.real E = ∑ m ∈ Finset.Ico (k + 1) (n + 1), P.real (Q m) := by
    rw [← integral_indicator_one hEm]; simp_rw [hpt_E]
    rw [integral_finset_sum_real P (Finset.Ico (k + 1) (n + 1))
      (f := fun m x ↦ (Q m).indicator (1 : Ω → ℝ) x)
      (fun m _ ↦ (integrable_const (1 : ℝ)).indicator (hQm m))]
    exact Finset.sum_congr rfl fun m _ ↦ integral_indicator_one (hQm m)
  have hsplit : ∑ m ∈ Finset.range (n + 1), (m : ℝ) * P.real (Q m) =
      ∑ m ∈ Finset.range (k + 1), (m : ℝ) * P.real (Q m) +
        ∑ m ∈ Finset.Ico (k + 1) (n + 1), (m : ℝ) * P.real (Q m) :=
    (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hk)).symm
  have hupper_tail : ∑ m ∈ Finset.Ico (k + 1) (n + 1), (m : ℝ) * P.real (Q m) ≤
      (n : ℝ) * P.real E := by
    rw [hP_E, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_Ico.mp hm).2
  have hlower_head : ∑ m ∈ Finset.range (k + 1), (m : ℝ) * P.real (Q m) ≤
      (k * (k + 1) : ℝ) / 2 := by
    have hle1 : ∑ m ∈ Finset.range (k + 1), (m : ℝ) * P.real (Q m) ≤
        ∑ m ∈ Finset.range (k + 1), (m : ℝ) :=
      Finset.sum_le_sum fun m _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (measureReal_le_one (μ := P) (s := Q m))
          (Nat.cast_nonneg m)
    have hnat : (∑ i ∈ Finset.range (k + 1), i) * 2 = (k + 1) * k := by
      simpa using Finset.sum_range_id_mul_two (k + 1)
    have hcast : (((∑ i ∈ Finset.range (k + 1), i) * 2 : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * c - (k * (k + 1) : ℝ) / 2 ≤ (n : ℝ) * P.real E := by linarith
  calc c - (k * (k + 1) : ℝ) / (2 * (n : ℝ))
      = ((n : ℝ) * c - (k * (k + 1) : ℝ) / 2) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ) * P.real E / (n : ℝ) := div_le_div_of_nonneg_right hmul hn_pos.le
    _ = P.real E := mul_div_cancel_left₀ (P.real E) hn_pos.ne'

/-- Lemma 3.1 (`lem3.3`, `Hu-Song-Zhou-11-4.tex:275-295`):
if $\mathbf{P}(A_j) = c > 0$ for all $j = 1, \dots, n$, then for any $k \in \{1, \dots, n - 1\}$,
$\mathbf{P}(\sum_{j=1}^n 1_{A_j} > k) \ge c - \frac{k(k+1)}{2n}$. -/
theorem lem_3_1_prob_sum_indicator_gt_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ}
    {A : ℕ → Set Ω} (hA : ∀ j ∈ Finset.Icc 1 n, MeasurableSet (A j))
    {c : ℝ} (hc : ∀ j ∈ Finset.Icc 1 n, P.real (A j) = c)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    c - (k * (k + 1) : ℝ) / (2 * n) ≤
      P.real {ω : Ω | (k : ℝ) < ∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω} := by
  have hk_bounds := Finset.mem_Icc.mp hk
  exact lem_3_1_prob_sum_indicator_gt_ge_of_le P (by omega) hA
    (fun j hj ↦ (hc j hj).ge) (by omega)

/-- Natural-cardinality form of Lemma 3.1 (`lem3.3`) under $\mathbf{P}(A_j) \ge c$. -/
theorem lem_3_1_prob_card_filter_gt_ge_of_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ} (hn : 1 ≤ n)
    {A : ℕ → Set Ω} [∀ j ω, Decidable (ω ∈ A j)]
    (hA : ∀ j ∈ Finset.Icc 1 n, MeasurableSet (A j))
    {c : ℝ} (hc : ∀ j ∈ Finset.Icc 1 n, c ≤ P.real (A j)) (hk : k ≤ n) :
    c - (k * (k + 1) : ℝ) / (2 * n) ≤
      P.real {ω : Ω | k < ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card} := by
  have hset : {ω : Ω | k < ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card} =
      {ω : Ω | (k : ℝ) < ∑ j ∈ Finset.Icc 1 n, (A j).indicator (1 : Ω → ℝ) ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, sum_indicator_Icc_eq_card_filter, Nat.cast_lt]
  rw [hset]
  exact lem_3_1_prob_sum_indicator_gt_ge_of_le P hn hA hc hk

/-- Natural-cardinality form of Lemma 3.1 (`lem3.3`) under $\mathbf{P}(A_j) = c$. -/
theorem lem_3_1_prob_card_filter_gt_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n k : ℕ}
    {A : ℕ → Set Ω} [∀ j ω, Decidable (ω ∈ A j)]
    (hA : ∀ j ∈ Finset.Icc 1 n, MeasurableSet (A j))
    {c : ℝ} (hc : ∀ j ∈ Finset.Icc 1 n, P.real (A j) = c)
    (hk : k ∈ Finset.Icc 1 (n - 1)) :
    c - (k * (k + 1) : ℝ) / (2 * n) ≤
      P.real {ω : Ω | k < ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card} := by
  have hk_bounds := Finset.mem_Icc.mp hk
  exact lem_3_1_prob_card_filter_gt_ge_of_le P (by omega) hA (fun j hj ↦ (hc j hj).ge) (by omega)

/-! ### 2. Lemma 3.2 (`lem:3.2`, `Hu-Song-Zhou-11-4.tex:298-314`) -/

/-- Lemma 3.2 (`lem:3.2`, `Hu-Song-Zhou-11-4.tex:298-314`):
let $(A_n)_{n \ge 1}$ be a sequence of measurable events and $c \in \mathbb{R}$. If
$\mathbf{P}(A_n) \ge c$ for all $n \ge 1$, then $\mathbf{P}(A_n \text{ i.o.}) \ge c$. -/
theorem lem_3_2_prob_frequently_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} (hA : ∀ n : ℕ, 1 ≤ n → MeasurableSet (A n))
    {c : ℝ} (hc : ∀ n : ℕ, 1 ≤ n → c ≤ P.real (A n)) :
    c ≤ P.real {ω : Ω | ∃ᶠ n in atTop, ω ∈ A n} := by
  classical
  let E : ℕ → ℕ → Set Ω :=
    fun k n ↦ {ω : Ω | k < ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card}
  let U : ℕ → Set Ω := fun k ↦ ⋃ n : ℕ, E k n
  have hEm : ∀ k n : ℕ, MeasurableSet (E k n) := fun k n ↦
    measurable_card_filter_Icc (n := n) (A := A) (fun j hj ↦ hA j (Finset.mem_Icc.mp hj).1)
      (MeasurableSet.of_discrete (s := Set.Ioi k))
  have hUm : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦ MeasurableSet.iUnion (hEm k)
  have hU_ge : ∀ k : ℕ, c ≤ P.real (U k) := fun k ↦ by
    have hle_n : ∀ n : ℕ, k + 1 ≤ n → c - (k * (k + 1) : ℝ) / (2 * n) ≤ P.real (U k) := by
      intro n hkn
      have h1 := lem_3_1_prob_card_filter_gt_ge_of_le (n := n) (k := k) P (by omega)
        (fun j hj ↦ hA j (Finset.mem_Icc.mp hj).1)
        (fun j hj ↦ hc j (Finset.mem_Icc.mp hj).1) (by omega)
      exact h1.trans (measureReal_mono (Set.subset_iUnion (E k) n))
    have htend : Tendsto (fun n : ℕ ↦ c - (k * (k + 1) : ℝ) / (2 * (n : ℝ))) atTop (𝓝 c) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((k * (k + 1) : ℝ) / 2) * ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((k * (k + 1) : ℝ) / 2)
      have heq : (fun n : ℕ ↦ c - (k * (k + 1) : ℝ) / (2 * (n : ℝ))) =
          fun n : ℕ ↦ c - ((k * (k + 1) : ℝ) / 2) * ((n : ℝ)⁻¹) := by funext n; ring
      rw [heq]; simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨k + 1, hle_n⟩)
  have hU_anti : Antitone U := fun _ _ hk _ hω ↦ by
    simp only [U, E, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    rcases hω with ⟨n, hn⟩; exact ⟨n, lt_of_le_of_lt hk hn⟩
  have hInter_eq : (⋂ k : ℕ, U k) = {ω : Ω | ∃ᶠ n in atTop, ω ∈ A n} := by
    ext ω
    simp only [U, E, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, frequently_atTop]
    constructor
    · intro hall N
      by_contra! hnone
      obtain ⟨n, hn⟩ := hall N
      have hsub : ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j) ⊆ Finset.Icc 1 N := fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        refine ⟨hj.1.1, ?_⟩
        by_contra! hgt; exact hnone j (le_of_lt hgt) hj.2
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard; omega
    · intro hfreq k
      have hstep : ∀ m : ℕ, ∃ n : ℕ, m ≤ ((Finset.Icc 1 n).filter fun j ↦ ω ∈ A j).card := by
        intro m
        induction m with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ m ih =>
          rcases ih with ⟨n₀, hn₀⟩
          obtain ⟨n₁, hn₁_ge, hn₁_mem⟩ := hfreq (max n₀ 1 + 1)
          have hss : Insert.insert n₁ ((Finset.Icc 1 n₀).filter fun j ↦ ω ∈ A j) ⊆
              (Finset.Icc 1 n₁).filter fun j ↦ ω ∈ A j := fun j hj ↦ by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
            rcases hj with rfl | ⟨⟨hj1, hjn₀⟩, hjA⟩
            · exact ⟨⟨by omega, le_rfl⟩, hn₁_mem⟩
            · exact ⟨⟨hj1, by omega⟩, hjA⟩
          have hnotMem : n₁ ∉ (Finset.Icc 1 n₀).filter fun j ↦ ω ∈ A j := by
            simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          have hcard := Finset.card_le_card hss
          rw [Finset.card_insert_of_notMem hnotMem] at hcard
          exact ⟨n₁, by omega⟩
      exact hstep (k + 1)
  rw [← hInter_eq, measureReal_def]
  have hP_tend := tendsto_measure_iInter_atTop (μ := P) (fun k ↦ (hUm k).nullMeasurableSet)
    hU_anti ⟨0, measure_ne_top P _⟩
  have hreal_tend : Tendsto (fun k : ℕ ↦ P.real (U k)) atTop
      (𝓝 (P (⋂ k : ℕ, U k)).toReal) := by
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp hP_tend
  exact ge_of_tendsto' hreal_tend hU_ge

/-! ### 3. Stopping-Time Finiteness, Inclusions, and Equations (3.1)–(3.2) -/

private theorem visitedAtLeastCount_eq_card_finset (s : ℕ → ℤ) (m n : ℕ) :
    visitedAtLeastCount s m n = (visitedAtLeastFinset s m n).card := by rfl

theorem eventC_def (m k : ℕ) :
    eventC m k = {s : ℕ → ℤ | timeT m k s < timeT (m + 1) 1 s} := by rfl

theorem eventCExists_def (m k : ℕ) :
    eventCExists m k =
      {s : ℕ → ℤ | ∃ n : ℕ, favoriteSiteCount s n = k ∧ maxLocalTime s n = m} := by rfl

theorem eventCTilde_def (m j : ℕ) :
    eventCTilde m j =
      {s : ℕ → ℤ | ∀ n : ℕ, timeT m (j - 1) s < n → n ≤ timeT m j s →
        s (timeT m (j - 1) s) < s n} := by rfl

/-- Almost surely under `walkLaw p x`, the trajectory starts at $x$ and takes $\pm 1$ steps. -/
theorem ae_init_and_unit_steps_walkLaw (p : unitInterval) (x : ℤ) :
    ∀ᵐ s ∂walkLaw p x,
      s 0 = x ∧ ∀ n : ℕ, s (n + 1) = s n + 1 ∨ s (n + 1) = s n - 1 := by
  rw [walkLaw_def]
  refine Filter.Eventually.and (markovChainLaw_dirac_ae_apply_zero (integerWalk p) x) ?_
  rw [ae_all_iff]; intro n
  let S : Set (ℤ × ℤ) := {q | q.2 = q.1 + 1 ∨ q.2 = q.1 - 1}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  change ∀ᵐ s ∂markovChainLaw (Measure.dirac x) (integerWalk p), (s n, s (n + 1)) ∈ S
  rw [ae_iff]
  change markovChainLaw (Measure.dirac x) (integerWalk p)
    ((fun s : ℕ → ℤ ↦ (s n, s (n + 1))) ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply (by fun_prop) hS.compl, markovChainLaw_map_pair_succ,
    Measure.compProd_apply hS.compl]
  have hzero : ∀ z : ℤ, (integerWalk p) z (Prod.mk z ⁻¹' S)ᶜ = 0 := fun z ↦ by
    rw [integerWalk_apply]
    apply bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete <;> simp [S]
  simp_rw [Set.preimage_compl, hzero, lintegral_zero]

/-- Fixed-time Markov factorization on `walkLaw p x` when the shifted event $B$ has constant
probability across all starting states $z \in \mathbb{Z}$. -/
private theorem walkLaw_inter_preimage_shift_iterate_of_const (p : unitInterval) (x : ℤ) (t : ℕ)
    {A B : Set (ℕ → ℤ)} (hA : MeasurableSet[Filtration.piLE t] A) (hB : MeasurableSet B)
    {c : ℝ≥0∞} (hc : ∀ z : ℤ, walkLaw p z B = c) :
    walkLaw p x (A ∩ (shift ℤ)^[t] ⁻¹' B) = walkLaw p x A * c := by
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (fun _ ↦ (t : WithTop ℕ)) :=
    isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) t
  have hAτ : MeasurableSet[hτ.measurableSpace] A := by
    rwa [IsStoppingTime.measurableSpace_const]
  have hne : {s : ℕ → ℤ | (t : WithTop ℕ) ≠ ⊤} = Set.univ := by ext s; simp
  have hθ : stoppedValue (fun n ↦ (shift ℤ)^[n]) (fun _ : ℕ → ℤ ↦ (t : WithTop ℕ)) =
      (shift ℤ)^[t] := by funext s; exact stoppedValue_of_eq rfl
  have hX : stoppedValue (fun n (s : ℕ → ℤ) ↦ s n) (fun _ : ℕ → ℤ ↦ (t : WithTop ℕ)) =
      fun s ↦ s t := by funext s; exact stoppedValue_of_eq rfl
  have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac x) (integerWalk p) hτ hAτ hB
  rw [← walkLaw_def, hne, Set.inter_univ, hθ, hX] at hsm
  rw [hsm]; simp_rw [← walkLaw_def, hc]
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

private def oscStepEvent : Set (ℕ → ℤ) :=
  {w : ℕ → ℤ | w 1 = w 0 + 1 ∧ w 2 = w 0}

private theorem measurableSet_oscStepEvent_piLE : MeasurableSet[Filtration.piLE 2] oscStepEvent :=
  measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
    simp only [oscStepEvent, Set.mem_ofPred_eq, h 0 (by omega), h 1 (by omega), h 2 (by omega)]

private theorem measurableSet_oscStepEvent : MeasurableSet oscStepEvent :=
  Filtration.piLE.le 2 _ measurableSet_oscStepEvent_piLE

private theorem walkLaw_step_add_one (p : unitInterval) (z : ℤ) :
    walkLaw p z {w : ℕ → ℤ | w 0 = z ∧ w 1 = z + 1} = ENNReal.ofReal (p : ℝ) := by
  have hB : MeasurableSet[Filtration.piLE 0] {w : ℕ → ℤ | w 0 = z} :=
    measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by simp [h 0 le_rfl]
  have hBm : MeasurableSet {w : ℕ → ℤ | w 0 = z} := Filtration.piLE.le 0 _ hB
  have h1 := Measure.markovChainLaw_inter_preimage_eval_succ (ν := Measure.dirac z)
    (κ := integerWalk p) 0 hB (MeasurableSet.of_discrete (s := ({z + 1} : Set ℤ)))
  have hset : {w : ℕ → ℤ | w 0 = z} ∩ (fun w : ℕ → ℤ ↦ w 1) ⁻¹' {z + 1} =
      {w : ℕ → ℤ | w 0 = z ∧ w 1 = z + 1} := by ext w; simp
  rw [← walkLaw_def, hset] at h1
  rw [h1, setLIntegral_congr_fun hBm (fun w (hw : w 0 = z) ↦ by
    rw [hw, integerWalk_apply_add_one]), lintegral_const, Measure.restrict_apply_univ]
  have hae0 : ∀ᵐ w ∂walkLaw p z, w 0 = z := by
    rw [walkLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) z
  have h0 : walkLaw p z {w : ℕ → ℤ | w 0 = z} = 1 := by
    rw [← measure_univ (μ := walkLaw p z)]
    refine measure_congr ?_; filter_upwards [hae0] with w hw; simp [hw]
  rw [h0, mul_one]

private theorem walkLaw_oscStepEvent (p : unitInterval) (z : ℤ) :
    walkLaw p z oscStepEvent = ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ))) := by
  let B : Set (ℕ → ℤ) := {w : ℕ → ℤ | w 0 = z ∧ w 1 = z + 1}
  have hB : MeasurableSet[Filtration.piLE 1] B :=
    measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
      simp only [B, Set.mem_ofPred_eq, h 0 (by omega), h 1 (by omega)]
  have hBm : MeasurableSet B := Filtration.piLE.le 1 _ hB
  have h1 := Measure.markovChainLaw_inter_preimage_eval_succ (ν := Measure.dirac z)
    (κ := integerWalk p) 1 hB (MeasurableSet.of_discrete (s := ({z} : Set ℤ)))
  rw [← walkLaw_def, setLIntegral_congr_fun hBm (fun w (hw : w ∈ B) ↦ by
    rw [hw.2, show ({z} : Set ℤ) = {z + 1 - 1} by ring_nf, integerWalk_apply_sub_one]),
    lintegral_const, Measure.restrict_apply_univ, walkLaw_step_add_one] at h1
  have hae0 : ∀ᵐ w ∂walkLaw p z, w 0 = z := by
    rw [walkLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) z
  have hae : ∀ᵐ w ∂walkLaw p z,
      w ∈ oscStepEvent ↔ w ∈ (B ∩ (fun w : ℕ → ℤ ↦ w 2) ⁻¹' {z}) := by
    filter_upwards [hae0] with w hw0
    simp only [oscStepEvent, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, hw0, true_and]
  rw [measure_congr hae, h1, mul_comm, ← ENNReal.ofReal_mul unitInterval.nonneg']

private def oscBlockEvent (m : ℕ) : Set (ℕ → ℤ) :=
  ⋂ i ∈ Set.Iio m, (shift ℤ)^[2 * i] ⁻¹' oscStepEvent

private theorem measurableSet_oscBlockEvent_piLE (m : ℕ) :
    MeasurableSet[Filtration.piLE (2 * m)] (oscBlockEvent m) := by
  refine measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_
  simp only [oscBlockEvent, Set.mem_iInter, Set.mem_Iio, Set.mem_preimage, oscStepEvent,
    Set.mem_ofPred_eq, shift_iterate_apply]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [h (0 + 2 * i) (by omega), h (1 + 2 * i) (by omega), h (2 + 2 * i) (by omega)]

private theorem measurableSet_oscBlockEvent (m : ℕ) : MeasurableSet (oscBlockEvent m) :=
  Filtration.piLE.le (2 * m) _ (measurableSet_oscBlockEvent_piLE m)

private theorem walkLaw_oscBlockEvent (p : unitInterval) (m : ℕ) (z : ℤ) :
    walkLaw p z (oscBlockEvent m) = (ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)))) ^ m := by
  induction m generalizing z with
  | zero => simp [oscBlockEvent]
  | succ m ih =>
    have hsplit : oscBlockEvent (m + 1) =
        oscBlockEvent m ∩ (shift ℤ)^[2 * m] ⁻¹' oscStepEvent := by
      ext w
      simp only [oscBlockEvent, Set.mem_iInter, Set.mem_Iio, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩,
        fun ⟨h1, h2⟩ i hi ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact h2
      · exact h1 i hlt
    rw [hsplit, walkLaw_inter_preimage_shift_iterate_of_const p z (2 * m)
      (measurableSet_oscBlockEvent_piLE m) measurableSet_oscStepEvent (walkLaw_oscStepEvent p),
      ih z, pow_succ]

private theorem localTime_ge_of_mem_oscBlockEvent {s : ℕ → ℤ} {m r : ℕ}
    (hs : (shift ℤ)^[2 * m * r] s ∈ oscBlockEvent m) :
    m ≤ localTime s (s (2 * m * r) + 1) (2 * m * (r + 1)) := by
  have hmem : ∀ i < m, s (2 * i + 1 + 2 * m * r) = s (2 * m * r) + 1 ∧
      s (2 * i + 2 + 2 * m * r) = s (2 * m * r) := by
    intro i hi
    simp only [oscBlockEvent, Set.mem_iInter, Set.mem_Iio, Set.mem_preimage, oscStepEvent,
      Set.mem_ofPred_eq, shift_iterate_apply] at hs
    have h0 : ∀ j ≤ i, s (2 * j + 2 * m * r) = s (2 * m * r) := fun j ↦ by
      induction j with
      | zero => intro _; simp
      | succ j ihj =>
        intro hj
        have hstep := (hs j (lt_of_lt_of_le (Nat.lt_succ_self j) (le_trans hj hi.le))).2
        rw [show 2 + 2 * j + 2 * m * r = 2 * (j + 1) + 2 * m * r by omega,
          show 0 + 2 * j + 2 * m * r = 2 * j + 2 * m * r by omega] at hstep
        exact hstep.trans (ihj (Nat.le_of_succ_le hj))
    have h1 := hs i hi
    rw [show 0 + 2 * i + 2 * m * r = 2 * i + 2 * m * r by omega,
      show 1 + 2 * i + 2 * m * r = 2 * i + 1 + 2 * m * r by omega,
      show 2 + 2 * i + 2 * m * r = 2 * i + 2 + 2 * m * r by omega,
      h0 i le_rfl] at h1
    exact h1
  let f : ℕ → ℕ := fun i ↦ 2 * i + 1 + 2 * m * r
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by dsimp [f] at h; omega
  have hsub : (Finset.range m).image f ⊆
      (Finset.Ioc 0 (2 * m * (r + 1))).filter (fun k ↦ s k = s (2 * m * r) + 1) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
    rcases hk with ⟨i, hi, rfl⟩
    exact ⟨⟨by dsimp [f]; omega, by dsimp [f]; nlinarith⟩, (hmem i hi).1⟩
  rw [localTime_def]
  calc m = ((Finset.range m).image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    _ ≤ ((Finset.Ioc 0 (2 * m * (r + 1))).filter (fun k ↦ s k = s (2 * m * r) + 1)).card :=
        Finset.card_le_card hsub

private theorem ae_frequently_oscBlockEvent {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (x : ℤ) (m : ℕ) :
    ∀ᵐ s ∂walkLaw p x, ∃ᶠ r in atTop, (shift ℤ)^[2 * m * r] s ∈ oscBlockEvent m := by
  let c : ℝ≥0∞ := (ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)))) ^ m
  have hc_pos : 0 < c :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (mul_pos hp0 (sub_pos.mpr hp1))) m
  let A : ℕ → Set (ℕ → ℤ) := fun r ↦ ((shift ℤ)^[2 * m * r] ⁻¹' oscBlockEvent m)ᶜ
  have hA_piLE : ∀ r : ℕ, MeasurableSet[Filtration.piLE (2 * m * (r + 1))] (A r) := fun r ↦ by
    refine MeasurableSet.compl (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_)
    simp only [Set.mem_preimage, oscBlockEvent, Set.mem_iInter, Set.mem_Iio, oscStepEvent,
      Set.mem_ofPred_eq, shift_iterate_apply]
    refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
    rw [h (0 + 2 * i + 2 * m * r) (by nlinarith),
      h (1 + 2 * i + 2 * m * r) (by nlinarith),
      h (2 + 2 * i + 2 * m * r) (by nlinarith)]
  have hAr_const : ∀ z : ℤ, walkLaw p z (oscBlockEvent m)ᶜ = 1 - c := fun z ↦ by
    rw [prob_compl_eq_one_sub (measurableSet_oscBlockEvent m), walkLaw_oscBlockEvent]
  have hblock : ∀ N k : ℕ,
      walkLaw p x (⋂ r ∈ Set.Ico N (N + k), A r) = (1 - c) ^ k := fun N k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hIco : Set.Ico N (N + (k + 1)) = Insert.insert (N + k) (Set.Ico N (N + k)) := by
        ext r; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
      have hInter : (⋂ r ∈ Set.Ico N (N + (k + 1)), A r) =
          (⋂ r ∈ Set.Ico N (N + k), A r) ∩
            (shift ℤ)^[2 * m * (N + k)] ⁻¹' (oscBlockEvent m)ᶜ := by
        rw [hIco, Set.biInter_insert, Set.inter_comm]; rfl
      have hmeas_prev : MeasurableSet[Filtration.piLE (2 * m * (N + k))]
          (⋂ r ∈ Set.Ico N (N + k), A r) :=
        MeasurableSet.biInter (Set.to_countable _) fun r hr ↦ by
          have hr_le : 2 * m * (r + 1) ≤ 2 * m * (N + k) := by
            have := (Set.mem_Ico.mp hr).2; nlinarith
          exact Filtration.piLE.mono hr_le _ (hA_piLE r)
      rw [hInter, walkLaw_inter_preimage_shift_iterate_of_const p x (2 * m * (N + k))
        hmeas_prev (measurableSet_oscBlockEvent m).compl hAr_const, ih, pow_succ]
  rw [ae_iff]
  have hcompl : {s : ℕ → ℤ | ¬ ∃ᶠ r in atTop, (shift ℤ)^[2 * m * r] s ∈ oscBlockEvent m} =
      ⋃ N : ℕ, ⋂ k : ℕ, ⋂ r ∈ Set.Ico N (N + k), A r := by
    ext s
    simp only [not_frequently, eventually_atTop, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_iInter, Set.mem_Ico, A, Set.mem_compl_iff, Set.mem_preimage]
    exact ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun k r ⟨hrN, _⟩ ↦ hN r hrN⟩,
      fun ⟨N, hN⟩ ↦ ⟨N, fun r hrN ↦ hN (r - N + 1) r ⟨hrN, by omega⟩⟩⟩
  rw [hcompl]
  refine measure_iUnion_null_iff.mpr fun N ↦ ?_
  have h1c_lt : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc_pos.ne'
  have htend : Tendsto (fun k : ℕ ↦ (1 - c) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1c_lt
  have hle : ∀ k : ℕ,
      walkLaw p x (⋂ j : ℕ, ⋂ r ∈ Set.Ico N (N + j), A r) ≤ (1 - c) ^ k := fun k ↦ by
    rw [← hblock N k]; exact measure_mono (Set.iInter_subset _ k)
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

/-- Deterministic lemma: if a trajectory visits every site only finitely many times and has
infinitely many $m$-oscillating blocks, then
$\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ is nonempty for all $k \in \mathbb{N}$. -/
private theorem nonempty_visitedAtLeastCount_ge_of_finite_of_frequently_oscBlockEvent
    {s : ℕ → ℤ} {m : ℕ} (hm : 1 ≤ m) (hfin : ∀ z : ℤ, {n : ℕ | s n = z}.Finite)
    (hfreq : ∃ᶠ r in atTop, (shift ℤ)^[2 * m * r] s ∈ oscBlockEvent m) (k : ℕ) :
    {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty := by
  classical
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ j ih =>
    rcases ih with ⟨N₀, hN₀⟩
    let F : Finset ℤ := visitedAtLeastFinset s m N₀
    have hbad_fin : {r : ℕ | s (2 * m * r) + 1 ∈ F}.Finite := by
      have hsub : {r : ℕ | s (2 * m * r) + 1 ∈ F} ⊆
          ⋃ z ∈ (F : Set ℤ), (fun r : ℕ ↦ 2 * m * r) ⁻¹' {n : ℕ | s n = z - 1} := fun r hr ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Finset.mem_coe] at hr ⊢
        exact ⟨s (2 * m * r) + 1, hr, by omega⟩
      refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet F) fun z _ ↦ ?_) hsub
      have hinj : Function.Injective (fun r : ℕ ↦ 2 * m * r) :=
        fun r₁ r₂ (h : 2 * m * r₁ = 2 * m * r₂) ↦ Nat.eq_of_mul_eq_mul_left (by omega) h
      exact (hfin (z - 1)).preimage hinj.injOn
    obtain ⟨R₀, hR₀⟩ := hbad_fin.bddAbove
    rw [frequently_atTop] at hfreq
    obtain ⟨r, hr_ge, hr_osc⟩ := hfreq (max R₀ N₀ + 1)
    have hr_not_F : s (2 * m * r) + 1 ∉ F := fun hmem ↦ by have := hR₀ hmem; omega
    let N₁ : ℕ := 2 * m * (r + 1)
    have hr_ge_N₀ : N₀ ≤ r := le_trans (le_max_right R₀ N₀) (by omega)
    have hN₀_le : N₀ ≤ N₁ :=
      (show N₀ ≤ 1 * (r + 1) by omega).trans (Nat.mul_le_mul_right (r + 1) (by omega))
    have hmem_N₁ : s (2 * m * r) + 1 ∈ visitedAtLeastFinset s m N₁ :=
      (mem_visitedAtLeastFinset_iff hm).mpr (localTime_ge_of_mem_oscBlockEvent hr_osc)
    have hss : Insert.insert (s (2 * m * r) + 1) F ⊆ visitedAtLeastFinset s m N₁ :=
      Finset.insert_subset_iff.mpr ⟨hmem_N₁, visitedAtLeastFinset_mono hN₀_le⟩
    have hcard := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hr_not_F] at hcard
    refine ⟨N₁, ?_⟩
    simp only [Set.mem_ofPred_eq, visitedAtLeastCount_eq_card_finset] at hN₀ ⊢
    dsimp only [F] at hcard; omega

/-- Almost surely under `walkLaw p x` (for $0 < p < 1$ with $p \ne 1/2$), for every $m \ge 1$ and
$k \in \mathbb{N}$, $\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ is nonempty. -/
theorem ae_nonempty_visitedAtLeastCount_ge {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) (x : ℤ) :
    ∀ᵐ s ∂walkLaw p x, ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ,
      {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty := by
  have hfin := integerWalk_ae_forall_finite_setOf_eq p hp_ne (Measure.dirac x)
  rw [← walkLaw_def] at hfin
  have hosc : ∀ᵐ s ∂walkLaw p x, ∀ m : ℕ, ∃ᶠ r in atTop,
      (shift ℤ)^[2 * m * r] s ∈ oscBlockEvent m :=
    ae_all_iff.mpr (ae_frequently_oscBlockEvent hp0 hp1 x)
  filter_upwards [hfin, hosc] with s hs_fin hs_osc m hm k
  exact nonempty_visitedAtLeastCount_ge_of_finite_of_frequently_oscBlockEvent
    hm hs_fin (hs_osc m) k

/-- Almost surely under `walkLaw p x` (for $0 < p < 1$ with $p \ne 1/2$), the maximum local time
$\xi(n)$ tends to $+\infty$ as $n \to \infty$. -/
theorem ae_tendsto_maxLocalTime_atTop {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) (x : ℤ) :
    ∀ᵐ s ∂walkLaw p x, Tendsto (maxLocalTime s) atTop atTop := by
  filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 hp_ne x] with s hs
  rw [tendsto_atTop_atTop]
  intro m
  obtain ⟨N, hN⟩ := hs (max m 1) (le_max_right m 1) 1
  have hpos : 0 < visitedAtLeastCount s (max m 1) N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hmax : max m 1 ≤ maxLocalTime s N :=
    (visitedAtLeastCount_pos_iff_le_maxLocalTime (le_max_right m 1)).mp hpos
  exact ⟨N, fun n hn ↦ le_trans (le_max_left m 1) (le_trans hmax (maxLocalTime_mono s hn))⟩

/-! #### Stopping-time properties of $T_m^k$ -/

private theorem stoppingTimeT_succ_of_eq_coe {m k t : ℕ} {s : ℕ → ℤ}
    (ht : stoppingTimeT m k s = (t : WithTop ℕ)) :
    stoppingTimeT m (k + 1) s = by
      classical
      exact if h : ∃ n : ℕ, t < n ∧ visitedAtLeastCount s m n = k + 1 then
        ((Nat.find h : ℕ) : WithTop ℕ) else ⊤ := by
  change (match stoppingTimeT m k s with | ⊤ => ⊤ | (t : ℕ) => _) = _; rw [ht]; rfl

private theorem stoppingTimeT_succ_of_eq_top {m k : ℕ} {s : ℕ → ℤ}
    (ht : stoppingTimeT m k s = ⊤) : stoppingTimeT m (k + 1) s = ⊤ := by
  change (match stoppingTimeT m k s with | ⊤ => ⊤ | (t : ℕ) => _) = ⊤; rw [ht]

/-- Whenever `stoppingTimeT m k s ≠ ⊤`, it coincides with `(timeT m k s : WithTop ℕ)` and is
monotone in $k$. -/
theorem stoppingTimeT_eq_coe_timeT_of_ne_top {m k : ℕ} {s : ℕ → ℤ}
    (h : stoppingTimeT m k s ≠ ⊤) :
    stoppingTimeT m k s = (timeT m k s : WithTop ℕ) ∧
      ∀ j ≤ k, stoppingTimeT m j s = (timeT m j s : WithTop ℕ) ∧
        timeT m j s ≤ timeT m k s := by
  classical
  induction k with
  | zero =>
    refine ⟨by simp, fun j hj ↦ ?_⟩; obtain rfl : j = 0 := Nat.le_zero.mp hj; simp
  | succ k ih =>
    have hk_ne : stoppingTimeT m k s ≠ ⊤ := fun htop ↦ h (stoppingTimeT_succ_of_eq_top htop)
    obtain ⟨h_eq_k, h_all_k⟩ := ih hk_ne
    have hsucc := stoppingTimeT_succ_of_eq_coe h_eq_k
    by_cases hex : ∃ n : ℕ, timeT m k s < n ∧ visitedAtLeastCount s m n = k + 1
    · rw [dite_eq_left hex] at hsucc
      have hfind_eq : Nat.find hex = timeT m (k + 1) s := by
        rw [timeT_succ]
        exact le_antisymm (le_csInf hex fun n hn ↦ Nat.find_min' hex hn)
          (Nat.sInf_le (Nat.find_spec hex))
      have hlt : timeT m k s < timeT m (k + 1) s := hfind_eq ▸ (Nat.find_spec hex).1
      rw [hfind_eq] at hsucc
      refine ⟨hsucc, fun j hj ↦ ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hlt_j
      · exact ⟨hsucc, le_rfl⟩
      · obtain ⟨hj_eq, hj_le⟩ := h_all_k j (Nat.le_of_lt_succ hlt_j)
        exact ⟨hj_eq, le_trans hj_le hlt.le⟩
    · rw [dite_eq_right hex] at hsucc; exact absurd hsucc h

/-- Whenever $\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ is nonempty ($m \ge 1$),
`stoppingTimeT m k s = (timeT m k s : WithTop ℕ)`. -/
theorem stoppingTimeT_eq_coe_timeT_of_nonempty {s : ℕ → ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) :
    stoppingTimeT m k s = (timeT m k s : WithTop ℕ) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hne_k : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty := by
      rcases hne with ⟨N, hN⟩; exact ⟨N, le_trans (Nat.le_succ k) hN⟩
    obtain ⟨_, hval_k, _⟩ := timeT_eq_sInf_and_count_eq hm hne_k
    obtain ⟨_, hval_k1, hlt_k1⟩ := timeT_eq_sInf_and_count_eq hm hne
    have hlt : timeT m k s < timeT m (k + 1) s := by
      by_contra! hle
      have := hlt_k1 (timeT m k s); have := visitedAtLeastCount_mono s m hle; omega
    have hex : ∃ n : ℕ, timeT m k s < n ∧ visitedAtLeastCount s m n = k + 1 :=
      ⟨timeT m (k + 1) s, hlt, hval_k1⟩
    rw [stoppingTimeT_succ_of_eq_coe (ih hne_k), dite_eq_left hex, timeT_succ]
    exact congrArg Nat.cast (le_antisymm (le_csInf hex fun n hn ↦ Nat.find_min' hex hn)
      (Nat.sInf_le (Nat.find_spec hex)))

/-- Almost surely under `walkLaw p x` (for $0 < p < 1$ with $p \ne 1/2$),
`stoppingTimeT m k s = (timeT m k s : WithTop ℕ)` for all $m \ge 1$ and $k \in \mathbb{N}$. -/
theorem ae_stoppingTimeT_eq_coe_timeT {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) (x : ℤ) :
    ∀ᵐ s ∂walkLaw p x, ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ,
      stoppingTimeT m k s = (timeT m k s : WithTop ℕ) := by
  filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 hp_ne x] with s hs m hm k
  exact stoppingTimeT_eq_coe_timeT_of_nonempty hm (hs m hm k)

/-- Almost surely under `walkLaw p x` (for $0 < p < 1$ with $p \ne 1/2$),
`stoppingTimeT m k s ≠ ⊤` for all $m \ge 1$ and $k \in \mathbb{N}$. -/
theorem ae_stoppingTimeT_ne_top {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp_ne : (p : ℝ) ≠ 1 / 2) (x : ℤ) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∀ᵐ s ∂walkLaw p x, stoppingTimeT m k s ≠ ⊤ := by
  filter_upwards [ae_stoppingTimeT_eq_coe_timeT hp0 hp1 hp_ne x] with s hs
  rw [hs m hm k]; exact WithTop.coe_ne_top

private theorem stoppingTimeT_eq_of_eqOn_Iic {m k N : ℕ} {s₁ s₂ : ℕ → ℤ}
    (h : ∀ n ≤ N, s₁ n = s₂ n) (hle : stoppingTimeT m k s₁ ≤ (N : WithTop ℕ)) :
    stoppingTimeT m k s₁ = stoppingTimeT m k s₂ := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hne₁ : stoppingTimeT m (k + 1) s₁ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top N))
    obtain ⟨heq₁_k1, hall₁⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne₁
    obtain ⟨heq₁_k, htk_le⟩ := hall₁ k (Nat.le_succ k)
    have htk1_le_N : timeT m (k + 1) s₁ ≤ N := by
      have hle' := hle; rw [heq₁_k1] at hle'; exact WithTop.coe_le_coe.mp hle'
    have htk_le_N : timeT m k s₁ ≤ N := le_trans htk_le htk1_le_N
    have ih_k : stoppingTimeT m k s₁ = stoppingTimeT m k s₂ := by
      apply ih; rw [heq₁_k]; exact WithTop.coe_le_coe.mpr htk_le_N
    have heq₂_k : stoppingTimeT m k s₂ = (timeT m k s₁ : WithTop ℕ) := ih_k.symm.trans heq₁_k
    have hsucc₁ := stoppingTimeT_succ_of_eq_coe heq₁_k
    have hsucc₂ := stoppingTimeT_succ_of_eq_coe heq₂_k
    by_cases hex₁ : ∃ n : ℕ, timeT m k s₁ < n ∧ visitedAtLeastCount s₁ m n = k + 1
    · rw [dite_eq_left hex₁] at hsucc₁
      have hfind₁_le : Nat.find hex₁ ≤ N := by
        have hle' := hle; rw [hsucc₁] at hle'; exact WithTop.coe_le_coe.mp hle'
      have hspec₁ := Nat.find_spec hex₁
      have hcnt_eq : ∀ n ≤ N, visitedAtLeastCount s₁ m n = visitedAtLeastCount s₂ m n :=
        fun n hn ↦ visitedAtLeastCount_congr fun i hi ↦ h i (le_trans hi hn)
      have hex₂ : ∃ n : ℕ, timeT m k s₁ < n ∧ visitedAtLeastCount s₂ m n = k + 1 :=
        ⟨Nat.find hex₁, hspec₁.1, (hcnt_eq _ hfind₁_le).symm.trans hspec₁.2⟩
      rw [dite_eq_left hex₂] at hsucc₂
      have hfind_eq : Nat.find hex₁ = Nat.find hex₂ := by
        apply le_antisymm
        · apply Nat.find_le
          have hfind₂_le : Nat.find hex₂ ≤ Nat.find hex₁ :=
            Nat.find_min' hex₂ ⟨hspec₁.1, (hcnt_eq _ hfind₁_le).symm.trans hspec₁.2⟩
          have hspec₂ := Nat.find_spec hex₂
          exact ⟨hspec₂.1, (hcnt_eq _ (le_trans hfind₂_le hfind₁_le)).trans hspec₂.2⟩
        · exact Nat.find_min' hex₂ ⟨hspec₁.1, (hcnt_eq _ hfind₁_le).symm.trans hspec₁.2⟩
      rw [hsucc₁, hsucc₂, hfind_eq]
    · rw [dite_eq_right hex₁] at hsucc₁
      exact absurd hsucc₁ hne₁

/-- Each $T_m^k$ (`stoppingTimeT m k`) is a stopping time with respect to `Filtration.piLE`. -/
theorem isStoppingTime_stoppingTimeT (m k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (stoppingTimeT m k) := by
  intro N
  refine measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hle ↦ by rwa [← stoppingTimeT_eq_of_eqOn_Iic h hle], fun hle ↦ ?_⟩
  have hsymm : ∀ n ≤ N, s₂ n = s₁ n := fun n hn ↦ (h n hn).symm
  rwa [← stoppingTimeT_eq_of_eqOn_Iic hsymm hle]

private theorem timeT_eq_of_eqOn_Iic_of_stoppingTimeT_le {m k N : ℕ} {s₁ s₂ : ℕ → ℤ}
    (h : ∀ n ≤ N, s₁ n = s₂ n) (hle : stoppingTimeT m k s₁ ≤ (N : WithTop ℕ)) :
    ∀ j ≤ k, timeT m j s₁ = timeT m j s₂ ∧ timeT m j s₁ ≤ N := by
  have hne₁ : stoppingTimeT m k s₁ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top N))
  obtain ⟨heq₁_k, hall₁⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne₁
  have htk_le : timeT m k s₁ ≤ N := by
    have hle' := hle; rw [heq₁_k] at hle'; exact WithTop.coe_le_coe.mp hle'
  intro j hj
  obtain ⟨heq₁_j, htj_le⟩ := hall₁ j hj
  have htj_le_N : timeT m j s₁ ≤ N := le_trans htj_le htk_le
  have hle_j : stoppingTimeT m j s₁ ≤ (N : WithTop ℕ) := by
    rw [heq₁_j]; exact WithTop.coe_le_coe.mpr htj_le_N
  have hst_eq := stoppingTimeT_eq_of_eqOn_Iic h hle_j
  have hne₂_j : stoppingTimeT m j s₂ ≠ ⊤ := by
    rw [← hst_eq, heq₁_j]; exact WithTop.coe_ne_top
  obtain ⟨heq₂_j, _⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hne₂_j
  have hcoe_eq : (timeT m j s₁ : WithTop ℕ) = (timeT m j s₂ : WithTop ℕ) :=
    heq₁_j.symm.trans (hst_eq.trans heq₂_j)
  exact ⟨WithTop.coe_inj.mp hcoe_eq, htj_le_N⟩

private theorem measurableSet_iInter_eventCTilde_inter_ne_top (m k : ℕ) :
    MeasurableSet[(isStoppingTime_stoppingTimeT m k).measurableSpace]
      ((⋂ j ∈ Set.Icc 1 k, eventCTilde m j) ∩ {s | stoppingTimeT m k s ≠ ⊤}) := by
  let hτ := isStoppingTime_stoppingTimeT m k
  let A := ⋂ j ∈ Set.Icc 1 k, eventCTilde m j
  have hunion : A ∩ {s | stoppingTimeT m k s ≠ ⊤} =
      ⋃ N : ℕ, (A ∩ {s | stoppingTimeT m k s = (N : WithTop ℕ)}) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, WithTop.ne_top_iff_exists]
    exact ⟨fun ⟨hs, N, hN⟩ ↦ ⟨N, hs, hN.symm⟩, fun ⟨N, hs, hN⟩ ↦ ⟨hs, N, hN.symm⟩⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun N ↦ (hτ.measurableSet_inter_eq_iff A N).mpr ?_
  refine measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_
  have hsymm : ∀ n ≤ N, s₂ n = s₁ n := fun n hn ↦ (h n hn).symm
  have hst_iff : stoppingTimeT m k s₁ = (N : WithTop ℕ) ↔
      stoppingTimeT m k s₂ = (N : WithTop ℕ) :=
    ⟨fun h1 ↦ by rw [← stoppingTimeT_eq_of_eqOn_Iic h h1.le, h1],
     fun h2 ↦ by rw [← stoppingTimeT_eq_of_eqOn_Iic hsymm h2.le, h2]⟩
  simp only [A, eventCTilde_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hA₁, hst₁⟩ ↦ ⟨?_, hst_iff.mp hst₁⟩, fun ⟨hA₂, hst₂⟩ ↦ ⟨?_, hst_iff.mpr hst₂⟩⟩
  · have htimes := timeT_eq_of_eqOn_Iic_of_stoppingTimeT_le h hst₁.le
    intro j ⟨hj1, hjk⟩ n hn1 hn2
    obtain ⟨htj_eq, htj_le⟩ := htimes j hjk
    obtain ⟨htj1_eq, htj1_le⟩ := htimes (j - 1) (by omega)
    rw [← h (timeT m (j - 1) s₂) (htj1_eq ▸ htj1_le), ← h n (le_trans hn2 (htj_eq ▸ htj_le)),
      ← htj1_eq]
    exact hA₁ j ⟨hj1, hjk⟩ n (htj1_eq.symm ▸ hn1) (htj_eq.symm ▸ hn2)
  · have htimes := timeT_eq_of_eqOn_Iic_of_stoppingTimeT_le hsymm hst₂.le
    intro j ⟨hj1, hjk⟩ n hn1 hn2
    obtain ⟨htj_eq, htj_le⟩ := htimes j hjk
    obtain ⟨htj1_eq, htj1_le⟩ := htimes (j - 1) (by omega)
    rw [← hsymm (timeT m (j - 1) s₁) (htj1_eq ▸ htj1_le),
      ← hsymm n (le_trans hn2 (htj_eq ▸ htj_le)), ← htj1_eq]
    exact hA₂ j ⟨hj1, hjk⟩ n (htj1_eq.symm ▸ hn1) (htj_eq.symm ▸ hn2)

/-! #### Inclusions $\widetilde{C}_m^1 \cap \cdots \cap \widetilde{C}_m^k \subseteq C_m^k \subseteq
\mathrm{eventCExists}\ m\ k$ -/

/-- For $m \ge 1$ and $k \ge 1$, on any trajectory $s$ where
$\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ is nonempty, if $s \in C_m^k$
($T_m^k < T_{m+1}^1$), then at time $n = T_m^k$ we have $\#\mathcal{K}(n) = k$ and $\xi(n) = m$,
so $s \in \mathrm{eventCExists}\ m\ k$ (Equation (2.6)). -/
theorem eventC_subset_eventCExists {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) {s : ℕ → ℤ}
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty) (hs : s ∈ eventC m k) :
    s ∈ eventCExists m k := by
  rw [eventC_def, Set.mem_ofPred_eq] at hs
  rw [eventCExists_def, Set.mem_ofPred_eq]
  set t := timeT m k s
  obtain ⟨_, hcnt_t, _⟩ := timeT_eq_sInf_and_count_eq hm hne
  have hpos_t : 0 < visitedAtLeastCount s m t := by rw [hcnt_t]; omega
  have hm_le_max : m ≤ maxLocalTime s t :=
    (visitedAtLeastCount_pos_iff_le_maxLocalTime hm).mp hpos_t
  have ht_pos : 1 ≤ t := by
    by_contra! ht0
    have ht_zero : t = 0 := by omega
    rw [ht_zero, maxLocalTime_zero] at hm_le_max; omega
  have hmax_lt : maxLocalTime s t < m + 1 := by
    by_contra! hge
    have hpos1 : 0 < visitedAtLeastCount s (m + 1) t :=
      (visitedAtLeastCount_pos_iff_le_maxLocalTime (by omega : 1 ≤ m + 1)).mpr hge
    have hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty := ⟨t, hpos1⟩
    obtain ⟨heq1, _, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ m + 1) hne1
    have hle1 : timeT (m + 1) 1 s ≤ t := heq1 ▸ Nat.sInf_le hpos1
    omega
  have hmax_eq : maxLocalTime s t = m := by omega
  have hfinset_eq : favoriteSiteFinset s t = visitedAtLeastFinset s m t := by
    ext z
    rw [mem_favoriteSiteFinset_iff ht_pos, mem_favoriteSiteSet_iff,
      mem_visitedAtLeastFinset_iff hm, hmax_eq]
    have hle := hmax_eq ▸ localTime_le_maxLocalTime s z t
    omega
  refine ⟨t, ?_, hmax_eq⟩
  rw [favoriteSiteCount_eq_card_finset ht_pos, hfinset_eq,
    ← visitedAtLeastCount_eq_card_finset, hcnt_t]

/-- Key induction for `(⋂ j ∈ Set.Icc 1 k, eventCTilde m j) ⊆ eventC m k`:
at each level $j \le k$, $\xi(T_m^j) \le m$ and every site visited at least $m$ times by $T_m^j$
lies at or to the left of $S_{T_m^j}$. -/
private theorem maxLocalTime_timeT_le_of_mem_iInter_eventCTilde {m k : ℕ} (hm : 1 ≤ m)
    {s : ℕ → ℤ} (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hs : s ∈ ⋂ j ∈ Set.Icc 1 k, eventCTilde m j) :
    ∀ j ≤ k, maxLocalTime s (timeT m j s) ≤ m ∧
      ∀ z ∈ visitedAtLeastFinset s m (timeT m j s), z ≤ s (timeT m j s) := by
  intro j
  induction j with
  | zero => intro _; simp [timeT_zero]
  | succ j ih =>
    intro hj1
    have hne_j1 : {n : ℕ | j + 1 ≤ visitedAtLeastCount s m n}.Nonempty := by
      rcases hne with ⟨N, hN⟩; exact ⟨N, le_trans hj1 hN⟩
    have hne_j : {n : ℕ | j ≤ visitedAtLeastCount s m n}.Nonempty := by
      rcases hne_j1 with ⟨N, hN⟩; exact ⟨N, le_trans (Nat.le_succ j) hN⟩
    obtain ⟨hmax_j, hsite_j⟩ := ih (Nat.le_of_succ_le hj1)
    obtain ⟨_, hcnt_j, _⟩ := timeT_eq_sInf_and_count_eq hm hne_j
    obtain ⟨_, hcnt_j1, hlt_j1⟩ := timeT_eq_sInf_and_count_eq hm hne_j1
    set t₀ := timeT m j s
    set t₁ := timeT m (j + 1) s
    have ht₀_lt : t₀ < t₁ := by
      by_contra! hle; have := visitedAtLeastCount_mono s m hle; omega
    have ht₁_pos : 1 ≤ t₁ := by omega
    have ht₀_le_pred : t₀ ≤ t₁ - 1 := by omega
    have hcnt_pred : visitedAtLeastCount s m (t₁ - 1) = j := by
      have h1 : j ≤ visitedAtLeastCount s m (t₁ - 1) :=
        hcnt_j ▸ visitedAtLeastCount_mono s m ht₀_le_pred
      have h2 : visitedAtLeastCount s m (t₁ - 1) < j + 1 := hlt_j1 (t₁ - 1) (by omega)
      omega
    have hfinset_pred : visitedAtLeastFinset s m (t₁ - 1) = visitedAtLeastFinset s m t₀ := by
      refine (Finset.eq_of_subset_of_card_le (visitedAtLeastFinset_mono ht₀_le_pred) ?_).symm
      rw [← visitedAtLeastCount_eq_card_finset, ← visitedAtLeastCount_eq_card_finset,
        hcnt_pred, hcnt_j]
    have hCT : ∀ n : ℕ, t₀ < n → n ≤ t₁ → s t₀ < s n := by
      simp only [Set.mem_iInter, Set.mem_Icc, eventCTilde_def, Set.mem_ofPred_eq] at hs
      simpa using hs (j + 1) ⟨by omega, hj1⟩
    have hloc_stay : ∀ z ∈ visitedAtLeastFinset s m t₀,
        localTime s z t₁ = localTime s z t₀ := fun z hz ↦ by
      have hz_le : z ≤ s t₀ := hsite_j z hz
      have hstep : ∀ d : ℕ, t₀ + d ≤ t₁ → localTime s z (t₀ + d) = localTime s z t₀ := fun d ↦ by
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          have hne_z : s (t₀ + d + 1) ≠ z := by have := hCT (t₀ + d + 1) (by omega) hd; omega
          rw [show t₀ + (d + 1) = (t₀ + d) + 1 by omega, localTime_succ,
            ite_eq_right hne_z, add_zero, ihd (by omega)]
      have h := hstep (t₁ - t₀) (by omega)
      rwa [Nat.add_sub_of_le ht₀_lt.le] at h
    refine ⟨maxLocalTime_le_iff.mpr fun z ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hz : z ∈ visitedAtLeastFinset s m t₀
      · rw [hloc_stay z hz]; exact le_trans (localTime_le_maxLocalTime s z t₀) hmax_j
      · have hz_pred : z ∉ visitedAtLeastFinset s m (t₁ - 1) := hfinset_pred.symm ▸ hz
        have hlt_m : localTime s z (t₁ - 1) < m := by
          by_contra! hge; exact hz_pred ((mem_visitedAtLeastFinset_iff hm).mpr hge)
        have hsucc := localTime_succ s z (t₁ - 1)
        rw [Nat.sub_add_cancel ht₁_pos] at hsucc; rw [hsucc]; split_ifs <;> omega
    · by_cases hz₀ : z ∈ visitedAtLeastFinset s m t₀
      · exact le_of_lt (lt_of_le_of_lt (hsite_j z hz₀) (hCT t₁ ht₀_lt le_rfl))
      · have hz_pred : z ∉ visitedAtLeastFinset s m (t₁ - 1) := hfinset_pred.symm ▸ hz₀
        have hlt_m : localTime s z (t₁ - 1) < m := by
          by_contra! hge; exact hz_pred ((mem_visitedAtLeastFinset_iff hm).mpr hge)
        have hge_m : m ≤ localTime s z t₁ := (mem_visitedAtLeastFinset_iff hm).mp hz
        have hsucc := localTime_succ s z (t₁ - 1)
        rw [Nat.sub_add_cancel ht₁_pos] at hsucc
        have hsz : s t₁ = z := by
          by_contra hne_z; rw [ite_eq_right hne_z, add_zero] at hsucc; omega
        omega

/-- Inclusion $\widetilde{C}_m^1 \cap \cdots \cap \widetilde{C}_m^k \subseteq C_m^k$
(`Hu-Song-Zhou-11-4.tex:341`): for $m \ge 1$ and $k \ge 1$, on any trajectory $s$ where
$\{n \mid k \le \mathrm{visitedAtLeastCount}\ s\ m\ n\}$ and
$\{n \mid 1 \le \mathrm{visitedAtLeastCount}\ s\ (m + 1)\ n\}$ are nonempty,
$s \in \bigcap_{j=1}^k \widetilde{C}_m^j \implies s \in C_m^k$. -/
theorem iInter_eventCTilde_subset_eventC {m k : ℕ} (hm : 1 ≤ m) {s : ℕ → ℤ}
    (hne : {n : ℕ | k ≤ visitedAtLeastCount s m n}.Nonempty)
    (hne1 : {n : ℕ | 1 ≤ visitedAtLeastCount s (m + 1) n}.Nonempty)
    (hs : s ∈ ⋂ j ∈ Set.Icc 1 k, eventCTilde m j) :
    s ∈ eventC m k := by
  rw [eventC_def, Set.mem_ofPred_eq]
  have hmax_le : maxLocalTime s (timeT m k s) ≤ m :=
    (maxLocalTime_timeT_le_of_mem_iInter_eventCTilde hm hne hs k le_rfl).1
  obtain ⟨_, hcnt1, _⟩ := timeT_eq_sInf_and_count_eq (by omega : 1 ≤ m + 1) hne1
  by_contra! hle
  have hcnt_le : 1 ≤ visitedAtLeastCount s (m + 1) (timeT m k s) :=
    hcnt1.symm.le.trans (visitedAtLeastCount_mono s (m + 1) hle)
  have hm1_le : m + 1 ≤ maxLocalTime s (timeT m k s) :=
    (visitedAtLeastCount_pos_iff_le_maxLocalTime (by omega : 1 ≤ m + 1)).mp (by omega)
  omega

/-! #### Rightward escape probability and Strong Markov lower bound (Equations (3.1)–(3.2)) -/

private def escapeRightEvent : Set (ℕ → ℤ) :=
  {w : ℕ → ℤ | ∀ n : ℕ, 1 ≤ n → w 0 < w n}

private theorem measurableSet_escapeRightEvent : MeasurableSet escapeRightEvent := by
  have h : escapeRightEvent = ⋂ (n : ℕ) (_ : 1 ≤ n), {w : ℕ → ℤ | w 0 < w n} := by
    ext w; simp [escapeRightEvent]
  rw [h]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_piLE_of_eqOn_Iic (N := n)
    (fun s₁ s₂ hs ↦ by simp [hs 0 (Nat.zero_le n), hs n le_rfl]) |> Filtration.piLE.le n _

private theorem walkLaw_escapeRightEvent {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (z : ℤ) :
    walkLaw p z escapeRightEvent = ENNReal.ofReal (1 - 2 * qParam p) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  let A : Set (ℕ → ℤ) := {w : ℕ → ℤ | w 0 = z ∧ w 1 = z + 1}
  let B : Set (ℕ → ℤ) := {u : ℕ → ℤ | hittingAfter (fun k u ↦ u k) {z} 0 u = ⊤}
  have hA : MeasurableSet[Filtration.piLE 1] A :=
    measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ by
      simp only [A, Set.mem_ofPred_eq, h 0 (by omega), h 1 (by omega)]
  have hB : MeasurableSet B := by
    have hcompl : B = {u : ℕ → ℤ | hittingAfter (fun k u ↦ u k) {z} 0 u ≠ ⊤}ᶜ := by
      ext u; simp [B]
    rw [hcompl]
    exact (measurableSet_hittingAfter_coord_ne_top
      (MeasurableSet.of_discrete (s := ({z} : Set ℤ))) 0).compl
  have hae : ∀ᵐ w ∂walkLaw p z,
      w ∈ escapeRightEvent ↔ w ∈ (A ∩ (shift ℤ)^[1] ⁻¹' B) := by
    filter_upwards [ae_init_and_unit_steps_walkLaw p z] with w ⟨hw0, hstep⟩
    simp only [escapeRightEvent, A, B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Function.iterate_one, shift_apply, hittingAfter_eq_top_iff, Set.mem_singleton_iff,
      Nat.zero_le, true_implies]
    refine ⟨fun h ↦ ⟨⟨hw0, ?_⟩, fun j ↦ ?_⟩, fun ⟨⟨_, hw1⟩, hne⟩ n hn ↦ ?_⟩
    · have h1 := h 1 le_rfl
      have hst0 := hstep 0; simp only [zero_add] at hst0
      rcases hst0 with h1' | h1' <;> omega
    · have := h (j + 1) (by omega); omega
    · have hpos : ∀ j : ℕ, z < w (j + 1) := fun j ↦ by
        induction j with
        | zero => simp only [zero_add]; omega
        | succ j ih =>
          have hne_j := hne (j + 1)
          rcases hstep (j + 1) with h1' | h1' <;> omega
      rw [hw0, ← Nat.sub_add_cancel hn]; exact hpos (n - 1)
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) (fun _ ↦ (1 : WithTop ℕ)) :=
    isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ ℤ)) 1
  have hAτ : MeasurableSet[hτ.measurableSpace] A := by
    rwa [IsStoppingTime.measurableSpace_const]
  have hne_top : {s : ℕ → ℤ | (1 : WithTop ℕ) ≠ ⊤} = Set.univ := by ext s; simp
  have hθ : stoppedValue (fun n ↦ (shift ℤ)^[n]) (fun _ : ℕ → ℤ ↦ (1 : WithTop ℕ)) =
      (shift ℤ)^[1] := by funext s; exact stoppedValue_of_eq rfl
  have hX : stoppedValue (fun n (s : ℕ → ℤ) ↦ s n) (fun _ : ℕ → ℤ ↦ (1 : WithTop ℕ)) =
      fun s ↦ s 1 := by funext s; exact stoppedValue_of_eq rfl
  have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac z) (integerWalk p) hτ hAτ hB
  rw [← walkLaw_def, hne_top, Set.inter_univ, hθ, hX] at hsm
  have hAm : MeasurableSet A := Filtration.piLE.le 1 _ hA
  have hB_prob : walkLaw p (z + 1) B = ENNReal.ofReal (1 - (1 - (p : ℝ)) / p) := by
    have hreal := integerWalk_hittingAfter_singleton_eq_top_real hp hp1 (a := z) (x := z + 1)
      (by omega)
    rw [show (z + 1 : ℤ) - z = 1 by omega, zpow_one, ← walkLaw_def] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (walkLaw p (z + 1)) B), ← measureReal_def, hreal]
  have hcongr : ∫⁻ x in A, markovChainLaw (Measure.dirac (x 1)) (integerWalk p) B ∂walkLaw p z =
      ∫⁻ _ in A, ENNReal.ofReal (1 - (1 - (p : ℝ)) / p) ∂walkLaw p z :=
    setLIntegral_congr_fun hAm fun w (hw : w ∈ A) ↦ by
      rw [← walkLaw_def, hw.2, hB_prob]
  rw [measure_congr hae, hsm, hcongr, lintegral_const, Measure.restrict_apply_univ,
    walkLaw_step_add_one, mul_comm, ← ENNReal.ofReal_mul hp0.le]
  congr 1; rw [qParam_apply]; field_simp [hp0.ne']; ring

/-- Strong Markov lower bound (`Hu-Song-Zhou-11-4.tex:339`):
for $1 / 2 < p < 1$, $m \ge 1$, and $k \in \mathbb{N}$,
$\mathbf{P}(\widetilde{C}_m^1 \cap \cdots \cap \widetilde{C}_m^k) \ge (1 - 2q)^k$. -/
theorem prob_iInter_eventCTilde_ge {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (1 - 2 * qParam p) ^ k ≤ (walkLaw0 p).real (⋂ j ∈ Set.Icc 1 k, eventCTilde m j) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 1 / 2 := ne_of_gt hp
  have hγ_pos : 0 ≤ 1 - 2 * qParam p := by rw [qParam_apply]; linarith
  suffices h_enn : ENNReal.ofReal ((1 - 2 * qParam p) ^ k) ≤
      walkLaw0 p (⋂ j ∈ Set.Icc 1 k, eventCTilde m j) by
    rw [measureReal_def]
    have h1 := ENNReal.toReal_mono (measure_ne_top (walkLaw0 p) _) h_enn
    rwa [ENNReal.toReal_ofReal (pow_nonneg hγ_pos k)] at h1
  induction k with
  | zero => simp
  | succ k ih =>
    have hτ := isStoppingTime_stoppingTimeT m k
    let A := ⋂ j ∈ Set.Icc 1 k, eventCTilde m j
    have hA_ne_top : MeasurableSet[hτ.measurableSpace]
        (A ∩ {s | stoppingTimeT m k s ≠ ⊤}) :=
      measurableSet_iInter_eventCTilde_inter_ne_top m k
    have hsub : (A ∩ {s | stoppingTimeT m k s ≠ ⊤}) ∩
        stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m k) ⁻¹' escapeRightEvent ⊆
        ⋂ j ∈ Set.Icc 1 (k + 1), eventCTilde m j := by
      rintro s ⟨⟨hsA, hτ_ne⟩, hshift⟩
      obtain ⟨hτ_eq, _⟩ := stoppingTimeT_eq_coe_timeT_of_ne_top hτ_ne
      have hθ : stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m k) s =
          (shift ℤ)^[timeT m k s] s := stoppedValue_of_eq hτ_eq
      rw [Set.mem_preimage, hθ, escapeRightEvent, Set.mem_ofPred_eq] at hshift
      simp only [shift_iterate_apply] at hshift
      simp only [Set.mem_iInter, Set.mem_Icc]
      intro j ⟨hj1, hjk1⟩
      rcases eq_or_lt_of_le hjk1 with rfl | hlt
      · rw [eventCTilde_def, Set.mem_ofPred_eq, Nat.add_sub_cancel]
        intro n hnk _
        have h1 := hshift (n - timeT m k s) (by omega)
        rwa [zero_add, Nat.sub_add_cancel hnk.le] at h1
      · simp only [A, Set.mem_iInter, Set.mem_Icc] at hsA
        exact hsA j ⟨hj1, Nat.le_of_lt_succ hlt⟩
    have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
      (Measure.dirac (0 : ℤ)) (integerWalk p) hτ hA_ne_top measurableSet_escapeRightEvent
    rw [← walkLaw0_def, Set.inter_assoc A, Set.inter_self] at hsm
    simp_rw [← walkLaw_def, walkLaw_escapeRightEvent hp hp1] at hsm
    rw [lintegral_const, Measure.restrict_apply_univ] at hsm
    have hae_fin : ∀ᵐ s ∂walkLaw0 p,
        s ∈ A ↔ s ∈ (A ∩ {s | stoppingTimeT m k s ≠ ⊤}) := by
      filter_upwards [ae_stoppingTimeT_ne_top hp0 hp1 hp_ne 0 hm k] with s hs
      simp [hs]
    rw [← measure_congr hae_fin] at hsm
    calc ENNReal.ofReal ((1 - 2 * qParam p) ^ (k + 1))
        = ENNReal.ofReal (1 - 2 * qParam p) * ENNReal.ofReal ((1 - 2 * qParam p) ^ k) := by
          rw [pow_succ', ENNReal.ofReal_mul hγ_pos]
      _ ≤ ENNReal.ofReal (1 - 2 * qParam p) * walkLaw0 p A := mul_le_mul_right ih _
      _ = walkLaw0 p ((A ∩ {s | stoppingTimeT m k s ≠ ⊤}) ∩
            stoppedValue (fun n ↦ (shift ℤ)^[n]) (stoppingTimeT m k) ⁻¹' escapeRightEvent) :=
          hsm.symm
      _ ≤ walkLaw0 p (⋂ j ∈ Set.Icc 1 (k + 1), eventCTilde m j) := measure_mono hsub

/-- Equation (3.1) (`e:step1`, `Hu-Song-Zhou-11-4.tex:343`):
for $1 / 2 < p < 1$, $m \ge 1$, and $k \in \mathbb{N}$, $\mathbf{P}(C_m^k) \ge (1 - 2q)^k$. -/
theorem prob_eventC_ge {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {m k : ℕ} (hm : 1 ≤ m) :
    (1 - 2 * qParam p) ^ k ≤ (walkLaw0 p).real (eventC m k) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 1 / 2 := ne_of_gt hp
  have hae : (⋂ j ∈ Set.Icc 1 k, eventCTilde m j) ≤ᵐ[walkLaw0 p] eventC m k := by
    filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 hp_ne 0] with s hs hmem
    exact iInter_eventCTilde_subset_eventC hm (hs m hm k) (hs (m + 1) (by omega) 1) hmem
  refine (prob_iInter_eventCTilde_ge hp hp1 hm k).trans ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

private theorem measurable_sInf_nat {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Ω → Prop}
    (hP : ∀ n : ℕ, MeasurableSet {ω : Ω | P n ω}) :
    Measurable fun ω : Ω ↦ sInf {n : ℕ | P n ω} := by
  have hsingle : ∀ N : ℕ, MeasurableSet {ω : Ω | sInf {n : ℕ | P n ω} = N} := fun N ↦ by
    cases N with
    | zero =>
      have h0 : {ω : Ω | sInf {n : ℕ | P n ω} = 0} =
          {ω : Ω | P 0 ω} ∪ ⋂ n : ℕ, {ω : Ω | P n ω}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro hs
          by_cases hex : ({n : ℕ | P n ω}).Nonempty
          · have hmem : sInf {n : ℕ | P n ω} ∈ {n : ℕ | P n ω} := Nat.sInf_mem hex
            rw [hs] at hmem; exact Or.inl hmem
          · rw [Set.not_nonempty_iff_eq_empty] at hex
            exact Or.inr fun n hn ↦ Set.notMem_empty n (hex ▸ hn)
        · rintro (hp0 | hall)
          · exact Nat.le_zero.mp (Nat.sInf_le (s := {n : ℕ | P n ω}) hp0)
          · have hempty : {n : ℕ | P n ω} = ∅ := Set.eq_empty_of_forall_notMem hall
            simp [hempty]
      rw [h0]; exact (hP 0).union (MeasurableSet.iInter fun n ↦ (hP n).compl)
    | succ N =>
      have hN : {ω : Ω | sInf {n : ℕ | P n ω} = N + 1} =
          {ω : Ω | P (N + 1) ω} ∩ ⋂ j ∈ Set.Iio (N + 1), {ω : Ω | P j ω}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Iio,
          Set.mem_compl_iff]
        constructor
        · intro hs
          have hex : ({n : ℕ | P n ω}).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at hs; omega
          have hmem : sInf {n : ℕ | P n ω} ∈ {n : ℕ | P n ω} := Nat.sInf_mem hex
          refine ⟨hs ▸ hmem, fun j hj hPj ↦ ?_⟩
          have := Nat.sInf_le (s := {n : ℕ | P n ω}) hPj; omega
        · rintro ⟨hPN, hlt⟩
          apply le_antisymm (Nat.sInf_le (s := {n : ℕ | P n ω}) hPN)
          by_contra! hlt'
          have hmem : sInf {n : ℕ | P n ω} ∈ {n : ℕ | P n ω} := Nat.sInf_mem ⟨N + 1, hPN⟩
          exact hlt _ hlt' hmem
      rw [hN]
      exact (hP (N + 1)).inter
        (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hP j).compl)
  intro S _
  have hpre : (fun ω : Ω ↦ sInf {n : ℕ | P n ω}) ⁻¹' S =
      ⋃ N ∈ S, {ω : Ω | sInf {n : ℕ | P n ω} = N} := by ext ω; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable S) fun N _ ↦ hsingle N

private theorem measurable_timeT (m k : ℕ) : Measurable (timeT m k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h : timeT m (k + 1) =
        fun s : ℕ → ℤ ↦ sInf {n : ℕ | timeT m k s < n ∧ visitedAtLeastCount s m n = k + 1} := by
      funext s; exact timeT_succ m k s
    rw [h]
    refine measurable_sInf_nat fun n ↦ ?_
    have h1 : MeasurableSet {s : ℕ → ℤ | timeT m k s < n} :=
      ih (MeasurableSet.of_discrete (s := Set.Iio n))
    have h2 : MeasurableSet {s : ℕ → ℤ | visitedAtLeastCount s m n = k + 1} :=
      ((measurable_visitedAtLeastCount_piLE m le_rfl).mono (Filtration.piLE.le n) le_rfl)
        (measurableSet_singleton (k + 1))
    exact h1.inter h2

private theorem measurableSet_eventC (m k : ℕ) : MeasurableSet (eventC m k) := by
  rw [eventC_def]
  have h : {s : ℕ → ℤ | timeT m k s < timeT (m + 1) 1 s} =
      (fun s : ℕ → ℤ ↦ (timeT m k s, timeT (m + 1) 1 s)) ⁻¹' {q : ℕ × ℕ | q.1 < q.2} := by
    ext s; simp
  rw [h]
  exact ((measurable_timeT m k).prodMk (measurable_timeT (m + 1) 1)) MeasurableSet.of_discrete

/-- Equation (3.2) (`e:step2`, `Hu-Song-Zhou-11-4.tex:351`):
for $1 / 2 < p < 1$ and $k \ge 1$,
$\mathbf{P}(\text{``}k \text{ favorite sites'' occurs i.o.}) \ge (1 - 2q)^k$. -/
theorem prob_frequently_favoriteSiteCount_eq_ge {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - 2 * qParam p) ^ k ≤
      (walkLaw0 p).real {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = k} := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 1 / 2 := ne_of_gt hp
  have hio := lem_3_2_prob_frequently_ge (walkLaw0 p)
    (A := fun m ↦ eventC m k) (fun m _ ↦ measurableSet_eventC m k)
    (fun m hm ↦ prob_eventC_ge hp hp1 hm)
  have hae : {s : ℕ → ℤ | ∃ᶠ m in atTop, s ∈ eventC m k} ≤ᵐ[walkLaw0 p]
      {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = k} := by
    filter_upwards [ae_nonempty_visitedAtLeastCount_ge hp0 hp1 hp_ne 0] with s hs hfreq
    rw [frequently_atTop] at hfreq ⊢
    intro N
    obtain ⟨m, hm_ge, hmC⟩ := hfreq (max N 1)
    have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm_ge
    have hN_le_m : N ≤ m := le_trans (le_max_left N 1) hm_ge
    have hEx := eventC_subset_eventCExists hm1 hk (hs m hm1 k) hmC
    rw [eventCExists_def, Set.mem_ofPred_eq] at hEx
    rcases hEx with ⟨n, hfav, hmax⟩
    exact ⟨n, le_trans hN_le_m (hmax ▸ maxLocalTime_le_self s n), hfav⟩
  refine hio.trans ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)

/-! ### 4. Transience of $(\mathcal{K}(n))_{n \ge 1}$, Tail-Event Invariance, and Theorem 1.1 -/

/-- Almost surely under `walkLaw0 p` ($1 / 2 < p < 1$), the favorite-site process
$(\mathcal{K}(n))_{n \ge 1}$ is transient: no fixed site $z \in \mathbb{Z}$ belongs to
$\mathcal{K}(n)$ infinitely often (`Hu-Song-Zhou-11-4.tex:355`). -/
theorem ae_forall_not_frequently_mem_favoriteSiteSet {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    ∀ᵐ s ∂walkLaw0 p, ∀ z : ℤ, ¬ ∃ᶠ n in atTop, z ∈ favoriteSiteSet s n := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 1 / 2 := ne_of_gt hp
  have hfin := integerWalk_ae_forall_finite_setOf_eq p hp_ne (Measure.dirac (0 : ℤ))
  rw [← walkLaw0_def] at hfin
  filter_upwards [hfin, ae_tendsto_maxLocalTime_atTop hp0 hp1 hp_ne 0] with s hs_fin hs_max z
  rw [not_frequently, eventually_atTop]
  have hfin_z : {k : ℕ | 0 < k ∧ s k = z}.Finite := (hs_fin z).subset fun k hk ↦ hk.2
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hs_max (totalLocalTimeNat s z + 1)
  refine ⟨N, fun n hn hz ↦ ?_⟩
  rw [mem_favoriteSiteSet_iff] at hz
  have hle := localTime_le_totalLocalTimeNat n hfin_z
  have hgt := hN n hn
  omega

/-- Deterministic tail-increment invariance of $\xi(n)$, $\mathcal{K}(n)$ (up to translation),
and $\#\mathcal{K}(n)$ (`Hu-Song-Zhou-11-4.tex:358-360`):
if two trajectories $s, s' : \mathbb{N} \to \mathbb{Z}$ visit every site only finitely many times,
have $\xi_s(n) \to \infty$, and share the same increments from time $N$ onwards, then for all
sufficiently large $n$, $\xi_{s'}(n) = \xi_s(n)$,
$\mathcal{K}_{s'}(n) = \mathcal{K}_s(n) + (s'(N) - s(N))$, and
$\#\mathcal{K}_{s'}(n) = \#\mathcal{K}_s(n)$. -/
theorem eventually_favoriteSiteSet_and_count_eq_of_tail_increments {s s' : ℕ → ℤ} {N : ℕ}
    (hfin : ∀ z : ℤ, {n : ℕ | s n = z}.Finite)
    (hfin' : ∀ z : ℤ, {n : ℕ | s' n = z}.Finite)
    (hmax : Tendsto (maxLocalTime s) atTop atTop)
    (hinc : ∀ n : ℕ, N ≤ n → s (n + 1) - s n = s' (n + 1) - s' n) :
    ∀ᶠ n in atTop,
      maxLocalTime s' n = maxLocalTime s n ∧
      favoriteSiteSet s' n = (fun z : ℤ ↦ z + (s' N - s N)) '' favoriteSiteSet s n ∧
      favoriteSiteCount s' n = favoriteSiteCount s n := by
  classical
  let d : ℤ := s' N - s N
  have hshift : ∀ n : ℕ, N ≤ n → s' n = s n + d := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have hk := hinc (N + k) (Nat.le_add_right N k)
      have ih_k := ih (Nat.le_add_right N k)
      rw [show N + (k + 1) = (N + k) + 1 by omega]; linarith
  let F : Finset ℤ :=
    ((Finset.Ioc 0 N).image s) ∪ ((Finset.Ioc 0 N).image fun k ↦ s' k - d)
  have hloc_out : ∀ z : ℤ, z ∉ F → ∀ n : ℕ, localTime s' (z + d) n = localTime s z n := by
    intro z hz n
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc, not_or, not_exists,
      not_and] at hz
    rw [localTime_def, localTime_def]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, and_congr_right_iff]
    intro ⟨hk0, _⟩
    by_cases hkN : k ≤ N
    · have h1 : s k ≠ z := hz.1 k ⟨hk0, hkN⟩
      have h2 : s' k ≠ z + d := fun h ↦ hz.2 k ⟨hk0, hkN⟩ (by omega)
      simp [h1, h2]
    · have h1 := hshift k (by omega); omega
  let M : ℕ := F.sup fun z ↦ max (totalLocalTimeNat s z) (totalLocalTimeNat s' (z + d))
  have hloc_in : ∀ z ∈ F, ∀ n : ℕ,
      localTime s z n ≤ M ∧ localTime s' (z + d) n ≤ M := fun z hz n ↦ by
    have hle_sup : max (totalLocalTimeNat s z) (totalLocalTimeNat s' (z + d)) ≤ M :=
      Finset.le_sup (f := fun z ↦ max (totalLocalTimeNat s z) (totalLocalTimeNat s' (z + d))) hz
    have h1 : localTime s z n ≤ totalLocalTimeNat s z :=
      localTime_le_totalLocalTimeNat n ((hfin z).subset fun k hk ↦ hk.2)
    have h2 : localTime s' (z + d) n ≤ totalLocalTimeNat s' (z + d) :=
      localTime_le_totalLocalTimeNat n ((hfin' (z + d)).subset fun k hk ↦ hk.2)
    exact ⟨le_trans h1 (le_trans (le_max_left _ _) hle_sup),
      le_trans h2 (le_trans (le_max_right _ _) hle_sup)⟩
  rw [eventually_atTop]
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hmax (M + 1)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hM_lt : M < maxLocalTime s n := hN₁ n hn
  have hmax_eq : maxLocalTime s' n = maxLocalTime s n := by
    apply le_antisymm
    · rw [maxLocalTime_le_iff]; intro w
      have hw : w = (w - d) + d := by omega
      rw [hw]
      by_cases hF : w - d ∈ F
      · exact le_trans (hloc_in (w - d) hF n).2 hM_lt.le
      · rw [hloc_out (w - d) hF n]; exact localTime_le_maxLocalTime s (w - d) n
    · obtain ⟨z₀, hz₀⟩ := exists_localTime_eq_maxLocalTime s n
      have hz₀_not_F : z₀ ∉ F := fun hF ↦ by have := (hloc_in z₀ hF n).1; omega
      calc maxLocalTime s n = localTime s z₀ n := hz₀.symm
        _ = localTime s' (z₀ + d) n := (hloc_out z₀ hz₀_not_F n).symm
        _ ≤ maxLocalTime s' n := localTime_le_maxLocalTime s' (z₀ + d) n
  have hset_eq : favoriteSiteSet s' n = (fun z : ℤ ↦ z + d) '' favoriteSiteSet s n := by
    ext w
    simp only [mem_favoriteSiteSet_iff, Set.mem_image, hmax_eq]
    constructor
    · intro hw
      refine ⟨w - d, ?_, by omega⟩
      by_cases hF : w - d ∈ F
      · have hle := (hloc_in (w - d) hF n).2
        rw [sub_add_cancel] at hle; omega
      · have heq := hloc_out (w - d) hF n
        rw [sub_add_cancel] at heq; omega
    · rintro ⟨z, hz, rfl⟩
      by_cases hF : z ∈ F
      · have := (hloc_in z hF n).1; omega
      · rw [hloc_out z hF n, hz]
  have hcnt_eq : favoriteSiteCount s' n = favoriteSiteCount s n := by
    rw [favoriteSiteCount_def, favoriteSiteCount_def, hset_eq]
    exact Set.ncard_image_of_injective _ fun z₁ z₂ (h : z₁ + d = z₂ + d) ↦ by omega
  exact ⟨hmax_eq, hset_eq, hcnt_eq⟩

/-- Tail-increment invariance of the event $\{g(r) = \infty\} = \{\exists^\infty n,
\#\mathcal{K}(n) = r\}$ (`Hu-Song-Zhou-11-4.tex:358-360`). -/
theorem frequently_favoriteSiteCount_eq_iff_of_tail_increments {s s' : ℕ → ℤ} {N : ℕ}
    (hfin : ∀ z : ℤ, {n : ℕ | s n = z}.Finite)
    (hfin' : ∀ z : ℤ, {n : ℕ | s' n = z}.Finite)
    (hmax : Tendsto (maxLocalTime s) atTop atTop)
    (hinc : ∀ n : ℕ, N ≤ n → s (n + 1) - s n = s' (n + 1) - s' n) (r : ℕ) :
    (∃ᶠ n in atTop, favoriteSiteCount s n = r) ↔
      (∃ᶠ n in atTop, favoriteSiteCount s' n = r) := by
  refine Filter.frequently_congr ?_
  filter_upwards [eventually_favoriteSiteSet_and_count_eq_of_tail_increments
    hfin hfin' hmax hinc] with n ⟨_, _, hcnt⟩
  rw [hcnt]

/-! #### Zero-one law and Theorem 1.1 (`thm:1.1`, `Hu-Song-Zhou-11-4.tex:103-105, 360-365`) -/

private def subInit (w : ℕ → ℤ) : ℕ → ℤ :=
  fun k ↦ w k - w 0

private def tailReset (N : ℕ) (u : ℕ → ℤ) : ℕ → ℤ :=
  fun n ↦ if n ≤ N then 0 else u (n - N)

private theorem measurable_subInit : Measurable subInit := by
  unfold subInit; fun_prop

private theorem measurable_tailReset (N : ℕ) : Measurable (tailReset N) := by
  refine Measurable.of_eval fun n ↦ ?_
  dsimp [tailReset]; split_ifs
  · exact measurable_const
  · exact measurable_pi_apply (n - N)

private theorem walkLaw_map_subInit (p : unitInterval) (z : ℤ) :
    (walkLaw p z).map subInit = walkLaw0 p := by
  let f : ℤ → ℤ := fun y ↦ y - z
  have hf : Measurable f := Measurable.of_discrete
  have hstep : ∀ s : ℤ, (integerWalk p s).map f = integerWalk p (f s) := fun s ↦ by
    rw [integerWalk_apply, integerWalk_apply]
    apply Measure.ext_of_lintegral
    intro g hg; rw [lintegral_map hg hf]
    simp only [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, f]
    ring_nf
  have hcomp := Measure.markovChainLaw_map_comp (Measure.dirac z) (integerWalk p) (integerWalk p)
    hf hstep
  have hdirac : (Measure.dirac z).map f = Measure.dirac (0 : ℤ) := by
    ext S hS
    rw [Measure.map_apply hf hS, Measure.dirac_apply' z (hS.preimage hf),
      Measure.dirac_apply' 0 hS]
    by_cases h0 : (0 : ℤ) ∈ S <;> simp [Set.indicator, f, h0]
  rw [hdirac, ← walkLaw_def, ← walkLaw0_def] at hcomp
  have hae : subInit =ᵐ[walkLaw p z] (fun w n ↦ f (w n)) := by
    have hae0 : ∀ᵐ w ∂walkLaw p z, w 0 = z := by
      rw [walkLaw_def]; exact markovChainLaw_dirac_ae_apply_zero (integerWalk p) z
    filter_upwards [hae0] with w hw0; funext n; simp [subInit, f, hw0]
  rw [Measure.map_congr hae, hcomp]

private theorem measurableSet_frequently_favoriteSiteCount_eq (r : ℕ) :
    MeasurableSet {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = r} := by
  have h : {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = r} =
      ⋂ N : ℕ, ⋃ (n : ℕ) (_ : N ≤ n), {s : ℕ → ℤ | favoriteSiteCount s n = r} := by
    ext s; simp [frequently_atTop]
  rw [h]
  refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ measurable_favoriteSiteCount n (measurableSet_singleton r)

/-- **Theorem 1.1** (`thm:1.1`, `Hu-Song-Zhou-11-4.tex:103-105, 360-365`):
for any asymmetric simple random walk on $\mathbb{Z}$ with $1 / 2 < p < 1$ and any integer
$r \ge 1$, the event $\#\mathcal{K}(n) = r$ ("$r$ favorite sites") occurs infinitely often almost
surely under $\mathbf{P} = \mathbf{P}_0$. -/
theorem thm_1_1_favoriteSiteCount_eq_frequently_ae {p : unitInterval} (hp : 1 / 2 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {r : ℕ} (hr : 1 ≤ r) :
    ∀ᵐ s ∂walkLaw0 p, ∃ᶠ n in atTop, favoriteSiteCount s n = r := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp_ne : (p : ℝ) ≠ 1 / 2 := ne_of_gt hp
  let E : Set (ℕ → ℤ) := {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = r}
  have hEm : MeasurableSet E := measurableSet_frequently_favoriteSiteCount_eq r
  have hfin0 := integerWalk_ae_forall_finite_setOf_eq p hp_ne (Measure.dirac (0 : ℤ))
  rw [← walkLaw0_def] at hfin0
  have hindep : ∀ (N : ℕ) {A : Set (ℕ → ℤ)}, MeasurableSet[Filtration.piLE N] A →
      walkLaw0 p (A ∩ E) = walkLaw0 p A * walkLaw0 p E := fun N A hA ↦ by
    let B : Set (ℕ → ℤ) := (tailReset N ∘ subInit) ⁻¹' E
    have hBm : MeasurableSet B := hEm.preimage ((measurable_tailReset N).comp measurable_subInit)
    have hae_E : ∀ᵐ s ∂walkLaw0 p, s ∈ E ↔ s ∈ ((shift ℤ)^[N] ⁻¹' B) := by
      filter_upwards [hfin0, ae_tendsto_maxLocalTime_atTop hp0 hp1 hp_ne 0] with s hs_fin hs_max
      let s' : ℕ → ℤ := tailReset N (subInit ((shift ℤ)^[N] s))
      have hs'_ge : ∀ n : ℕ, N ≤ n → s' n = s n - s N := fun n hn ↦ by
        dsimp [s', tailReset, subInit]; rw [shift_iterate_apply, shift_iterate_apply]
        split_ifs with hle
        · have : n = N := le_antisymm hle hn; subst this; omega
        · rw [Nat.sub_add_cancel hn, zero_add]
      have hinc : ∀ n : ℕ, N ≤ n → s (n + 1) - s n = s' (n + 1) - s' n := fun n hn ↦ by
        rw [hs'_ge n hn, hs'_ge (n + 1) (Nat.le_succ_of_le hn)]; ring
      have hfin' : ∀ z : ℤ, {n : ℕ | s' n = z}.Finite := fun z ↦ by
        have hsub : {n : ℕ | s' n = z} ⊆ Set.Iio N ∪ {n : ℕ | s n = z + s N} := fun n hn ↦ by
          rw [Set.mem_ofPred_eq] at hn
          by_cases hlt : n < N
          · exact Or.inl hlt
          · right; rw [Set.mem_ofPred_eq]; have := hs'_ge n (le_of_not_gt hlt); omega
        exact ((Set.finite_lt_nat N).union (hs_fin (z + s N))).subset hsub
      exact frequently_favoriteSiteCount_eq_iff_of_tail_increments
        hs_fin hfin' hs_max hinc r
    have hB_const : ∀ z : ℤ, walkLaw p z B = walkLaw0 p B := fun z ↦ by
      change walkLaw p z (subInit ⁻¹' (tailReset N ⁻¹' E)) =
        walkLaw0 p (subInit ⁻¹' (tailReset N ⁻¹' E))
      rw [← Measure.map_apply measurable_subInit (hEm.preimage (measurable_tailReset N)),
        ← Measure.map_apply measurable_subInit (hEm.preimage (measurable_tailReset N)),
        walkLaw_map_subInit p z, walkLaw_map_subInit p 0]
    have hB_eq_E : walkLaw0 p B = walkLaw0 p E := by
      have huniv := walkLaw_inter_preimage_shift_iterate_of_const p 0 N
        (A := Set.univ) MeasurableSet.univ hBm hB_const
      rw [Set.univ_inter, measure_univ, one_mul] at huniv
      rw [measure_congr hae_E, huniv]
    have hae_inter : ∀ᵐ s ∂walkLaw0 p,
        s ∈ (A ∩ E : Set (ℕ → ℤ)) ↔ s ∈ (A ∩ (shift ℤ)^[N] ⁻¹' B) := by
      filter_upwards [hae_E] with s hs
      exact and_congr_right' hs
    rw [measure_congr hae_inter,
      walkLaw_inter_preimage_shift_iterate_of_const p 0 N hA hBm
        (fun z ↦ (hB_const z).trans hB_eq_E)]
  let μ₁ : Measure (ℕ → ℤ) := (walkLaw0 p).restrict E
  let μ₂ : Measure (ℕ → ℤ) := (walkLaw0 p E) • (walkLaw0 p)
  have hμ_eq : μ₁ = μ₂ := by
    refine measure_eq_of_fin_marginals_eq fun n S hS ↦ ?_
    rw [Measure.map_apply (measurable_prefixProj n) hS,
      Measure.map_apply (measurable_prefixProj n) hS,
      Measure.restrict_apply (hS.preimage (measurable_prefixProj n)),
      smul_apply, smul_eq_mul, mul_comm]
    refine hindep n (measurableSet_piLE_of_eqOn_Iic fun s₁ s₂ h ↦ ?_)
    have hp_eq : prefixProj ℤ n s₁ = prefixProj ℤ n s₂ :=
      funext fun i ↦ h i.1 (le_of_lt i.2)
    simp [hp_eq]
  have hsq : walkLaw0 p E = walkLaw0 p E * walkLaw0 p E := by
    have h1 := congrArg (fun μ : Measure (ℕ → ℤ) ↦ μ E) hμ_eq
    simpa [μ₁, μ₂, Measure.restrict_apply hEm] using h1
  have hreal_sq : (walkLaw0 p).real E * (walkLaw0 p).real E = (walkLaw0 p).real E := by
    rw [measureReal_def, ← ENNReal.toReal_mul, ← hsq]
  have hγ_pos : 0 < 1 - 2 * qParam p := by rw [qParam_apply]; linarith
  have hreal_pos : 0 < (walkLaw0 p).real E :=
    lt_of_lt_of_le (pow_pos hγ_pos r) (prob_frequently_favoriteSiteCount_eq_ge hp hp1 hr)
  have hreal_one : (walkLaw0 p).real E = 1 := by nlinarith
  have henn_one : walkLaw0 p E = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (walkLaw0 p) E), ← measureReal_def, hreal_one,
      ENNReal.ofReal_one]
  rw [ae_iff]
  have hcompl := prob_compl_eq_one_sub hEm (μ := walkLaw0 p)
  rw [henn_one, tsub_self] at hcompl
  exact hcompl

/-- Probability-$1$ form of Theorem 1.1 (`Hu-Song-Zhou-11-4.tex:363`):
for $1 / 2 < p < 1$ and $r \ge 1$, $\mathbf{P}(g(r) = \infty) = 1$, where
$g(r) = \#\{n \ge 1 : \#\mathcal{K}(n) = r\}$. -/
theorem thm_1_1_prob_infinite_favoriteSiteCount_eq_one {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {r : ℕ} (hr : 1 ≤ r) :
    (walkLaw0 p).real
      {s : ℕ → ℤ | {n : ℕ | 1 ≤ n ∧ favoriteSiteCount s n = r}.Infinite} = 1 := by
  have hset : {s : ℕ → ℤ | {n : ℕ | 1 ≤ n ∧ favoriteSiteCount s n = r}.Infinite} =
      {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = r} := by
    ext s
    simp only [Set.mem_ofPred_eq, frequently_atTop]
    constructor
    · intro hinf N
      by_contra! hnone
      have hsub : {n : ℕ | 1 ≤ n ∧ favoriteSiteCount s n = r} ⊆ Set.Iio N := fun n hn ↦
        lt_of_not_ge fun hge ↦ hnone n hge hn.2
      exact hinf ((Set.finite_lt_nat N).subset hsub)
    · intro hfreq hfin
      obtain ⟨M, hM⟩ := hfin.bddAbove
      obtain ⟨n, hn_ge, hfav⟩ := hfreq (max M 1 + 1)
      have hn_le : n ≤ M := hM ⟨by omega, hfav⟩
      omega
  rw [hset, measureReal_def]
  have hae := thm_1_1_favoriteSiteCount_eq_frequently_ae hp hp1 hr
  have hone : walkLaw0 p {s : ℕ → ℤ | ∃ᶠ n in atTop, favoriteSiteCount s n = r} = 1 := by
    rw [← measure_univ (μ := walkLaw0 p)]
    refine measure_congr ?_; filter_upwards [hae] with s hs; simp [hs]
  simp [hone]

/-- **Theorem 1.1 on any i.i.d. partial-sum walk** (`thm:1.1`, `Hu-Song-Zhou-11-4.tex:103-105`):
for any realization `IsAsymmetricSimpleRandomWalk P p 0 X S` on a probability space $(\Omega,
\mathbf{P})$ with $1 / 2 < p < 1$ and any integer $r \ge 1$, almost surely $\#\mathcal{K}(n) = r$
occurs infinitely often. -/
theorem IsAsymmetricSimpleRandomWalk.thm_1_1_favoriteSiteCount_eq_frequently_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {X S : ℕ → Ω → ℤ}
    (h : IsAsymmetricSimpleRandomWalk P p 0 X S) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, favoriteSiteCount (fun k ↦ S k ω) n = r := by
  have hlaw := h.hasLaw_walkLaw
  have hae : ∀ᵐ s ∂P.map (fun ω k ↦ S k ω), ∃ᶠ n in atTop, favoriteSiteCount s n = r := by
    rw [hlaw.map_eq]
    exact Papers.arxiv_2511_02316.thm_1_1_favoriteSiteCount_eq_frequently_ae hp hp1 hr
  exact ae_of_ae_map hlaw.aemeasurable hae

end Papers.arxiv_2511_02316
