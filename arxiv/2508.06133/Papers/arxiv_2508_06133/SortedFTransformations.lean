module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixuan Wang, Yinyu Ye, Zijie Zhou, "LLM
   Serving Optimization with Variable Prefill and Decode Lengths", arXiv:2508.06133 (v5),
   https://arxiv.org/abs/2508.06133. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06133.Phase2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `Sorted-F` Output Balance and Serial Upper Bound

Formalization of Lemma 1 (`\label{lemma:output_balance}`, `algorithm.tex` and `appendalg.tex`)
and Lemma 2 (`\label{lemma:sf_serial}`, `proof.tex` and `proofappend.tex`) from Wang, Ye, and
Zhou (`arXiv:2508.06133v5`), for arbitrary subset-closed Phase 1 candidate families as well as the
dynamic and static peak-sum `Sorted-F` algorithms.

## Main declarations

- `Instance.batchMaxOutput`, `Instance.batchMinOutput`, `Instance.batchMinOutput_le_avgOutput`,
  `Instance.avgOutput_le_batchMaxOutput`: maximum/minimum batch decode lengths and extreme-value
  bounds relative to the batch average decode length.
- `lemma_output_balance_for_nat`, `lemma_output_balance_for`, `lemma_output_balance_nat`,
  `lemma_output_balance`, `lemma_output_balance_static`,
  `card_div_batchMaxOutput_le_inv_fMetric_for`, `card_div_batchMaxOutput_le_inv_fMetric`,
  `card_div_batchMaxOutput_le_inv_fMetric_static`: Lemma `lemma:output_balance` showing
  $\bar{o}(\mathcal{X}) \ge \frac{b}{2b-1} o_{\max}(\mathcal{X}) > \frac{1}{2} o_{\max}$
  and $\frac{|\mathcal{X}|}{D(\mathcal{X})} \le \frac{1}{F(\mathcal{X})} <
  \frac{2|\mathcal{X}|}{D(\mathcal{X})}$ for subset-closed, dynamic, and static optimal batches.
- `Instance.sum_univ_eq_sum_batches_of_decomp`, `Instance.sum_univ_eq_sum_batches`,
  `Instance.residualCardIn`, `Instance.tailCard`, `Instance.serialStartBound`,
  `Instance.chargingH`: batch-sum decomposition, residual cardinalities $N_k = |\mathcal{R}_k|$,
  serial start bounds $T_k = \sum_{h < k} D_h$, and the charging scalar
  $H = \sum_{k=1}^K N_k n_k f_k$.
- `staggered_sorted_batch_mem_le`, `phase2BatchSchedule_start_le_serial`,
  `lemma_sf_serial_of_decomp`, `lemma_sf_serial`, `lemma_sf_serial_static`: staggered within-batch
  feasibility, serial start-time bound, and Lemma `lemma:sf_serial` establishing
  $\mathrm{TEL}(\textup{Sorted-F}; \mathcal{I}) \le \sum_{k=1}^K N_k D_k \le 2 H$ for both the
  dynamic and static Phase 1 rules.

## Source correspondence

- `algorithm.tex` (`\label{lemma:output_balance}`, lines 29–30 and
  77–83), `appendalg.tex` (lines 4–19): output balance lemma and
  reciprocal metric bounds.
- `proof.tex` (`\label{lemma:sf_serial}`, lines 35–62),
  `proofappend.tex` (lines 11–55): staggered sorted feasibility,
  serial initiation comparison, and upper bound $\mathrm{TEL}(\textup{Sorted-F}; \mathcal{I}) \le
  \sum_{k=1}^K N_k D_k \le 2 H$.
-/

public section

namespace Papers.arxiv_2508_06133

/-! ### Batch Extreme Outputs and Output Balance (`lemma:output_balance`) -/

/-- Maximum decode length $o_{\max}(\mathcal{X}) = \max_{r_i \in \mathcal{X}} o_i$ of a batch
(defaulting to `0` on `∅`). -/
def Instance.batchMaxOutput (I : Instance) (X : Finset (Fin I.n)) : ℕ :=
  X.sup fun i ↦ (I.req i).o

/-- Definitional unfolding of `Instance.batchMaxOutput`. -/
lemma Instance.batchMaxOutput_def (I : Instance) (X : Finset (Fin I.n)) :
    I.batchMaxOutput X = X.sup fun i ↦ (I.req i).o := by rfl

/-- Every request in `X` has decode length at most `I.batchMaxOutput X`. -/
lemma Instance.le_batchMaxOutput (I : Instance) {X : Finset (Fin I.n)} {i : Fin I.n}
    (hi : i ∈ X) : (I.req i).o ≤ I.batchMaxOutput X :=
  Finset.le_sup (f := fun j : Fin I.n ↦ (I.req j).o) hi

/-- Upper bound criterion for `Instance.batchMaxOutput`. -/
lemma Instance.batchMaxOutput_le (I : Instance) {X : Finset (Fin I.n)} {m : ℕ}
    (h : ∀ i ∈ X, (I.req i).o ≤ m) : I.batchMaxOutput X ≤ m :=
  Finset.sup_le h

/-- Every nonempty batch contains a request attaining `I.batchMaxOutput X`. -/
lemma Instance.exists_mem_batchMaxOutput (I : Instance) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : ∃ i ∈ X, (I.req i).o = I.batchMaxOutput X := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image X (fun j ↦ (I.req j).o) hX
  exact ⟨i, hi, le_antisymm (I.le_batchMaxOutput hi) (I.batchMaxOutput_le hmax)⟩

/-- A nonempty batch in a valid instance has strictly positive maximum decode length. -/
lemma Instance.batchMaxOutput_pos {I : Instance} (hI : I.IsValid) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : 0 < I.batchMaxOutput X := by
  obtain ⟨i, hi⟩ := hX
  exact lt_of_lt_of_le (hI.o_pos i) (I.le_batchMaxOutput hi)

/-- Minimum decode length $o_{\min}(\mathcal{X}) = \min_{r_i \in \mathcal{X}} o_i$ of a batch
(defaulting to `0` on `∅`). -/
def Instance.batchMinOutput (I : Instance) (X : Finset (Fin I.n)) : ℕ :=
  if hX : X.Nonempty then X.inf' hX fun i ↦ (I.req i).o else 0

/-- Definitional unfolding of `Instance.batchMinOutput`. -/
lemma Instance.batchMinOutput_def (I : Instance) (X : Finset (Fin I.n)) :
    I.batchMinOutput X = if hX : X.Nonempty then X.inf' hX fun i ↦ (I.req i).o else 0 := by rfl

/-- `I.batchMinOutput X` is bounded above by every request's decode length in `X`. -/
lemma Instance.batchMinOutput_le (I : Instance) {X : Finset (Fin I.n)} {i : Fin I.n}
    (hi : i ∈ X) : I.batchMinOutput X ≤ (I.req i).o := by
  have hX : X.Nonempty := ⟨i, hi⟩
  simp only [Instance.batchMinOutput_def, hX, ↓reduceDIte]
  exact Finset.inf'_le (f := fun j : Fin I.n ↦ (I.req j).o) hi

/-- Lower bound criterion for `Instance.batchMinOutput` on nonempty batches. -/
lemma Instance.le_batchMinOutput (I : Instance) {X : Finset (Fin I.n)} (hX : X.Nonempty) {m : ℕ}
    (h : ∀ i ∈ X, m ≤ (I.req i).o) : m ≤ I.batchMinOutput X := by
  simp only [Instance.batchMinOutput_def, hX, ↓reduceDIte]
  exact Finset.le_inf' hX (fun j : Fin I.n ↦ (I.req j).o) h

/-- Every nonempty batch contains a request attaining `I.batchMinOutput X`. -/
lemma Instance.exists_mem_batchMinOutput (I : Instance) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : ∃ i ∈ X, (I.req i).o = I.batchMinOutput X := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image X (fun j ↦ (I.req j).o) hX
  exact ⟨i, hi, le_antisymm (I.le_batchMinOutput hX hmin) (I.batchMinOutput_le hi)⟩

/-- Minimum decode length is at most the average decode length on any nonempty batch. -/
lemma Instance.batchMinOutput_le_avgOutput (I : Instance) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : (I.batchMinOutput X : ℝ) ≤ I.avgOutput X := by
  have hnat : X.card * I.batchMinOutput X ≤ I.sumOutput X := by
    rw [Instance.sumOutput_def]
    calc X.card * I.batchMinOutput X
        = ∑ _i ∈ X, I.batchMinOutput X := by simp
      _ ≤ ∑ i ∈ X, (I.req i).o := Finset.sum_le_sum fun i hi ↦ I.batchMinOutput_le hi
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  rw [Instance.avgOutput_def, le_div_iff₀ hXc]
  have hreal : (X.card : ℝ) * (I.batchMinOutput X : ℝ) ≤ (I.sumOutput X : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Average decode length is at most the maximum decode length on any nonempty batch. -/
lemma Instance.avgOutput_le_batchMaxOutput (I : Instance) {X : Finset (Fin I.n)}
    (hX : X.Nonempty) : I.avgOutput X ≤ (I.batchMaxOutput X : ℝ) := by
  have hnat : I.sumOutput X ≤ X.card * I.batchMaxOutput X := by
    rw [Instance.sumOutput_def]
    calc ∑ i ∈ X, (I.req i).o
        ≤ ∑ _i ∈ X, I.batchMaxOutput X := Finset.sum_le_sum fun i hi ↦ I.le_batchMaxOutput hi
      _ = X.card * I.batchMaxOutput X := by simp
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  rw [Instance.avgOutput_def, div_le_iff₀ hXc]
  have hreal : (I.sumOutput X : ℝ) ≤ (X.card : ℝ) * (I.batchMaxOutput X : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Integer output-balance bounds for any subset-closed candidate family `P`: for every
`P`-optimal batch `X`,
$|\mathcal{X}|^2 o_{\max}(\mathcal{X}) \le (2|\mathcal{X}| - 1) \sum_{r_i \in \mathcal{X}} o_i$
and $|\mathcal{X}| o_{\max}(\mathcal{X}) < 2 \sum_{r_i \in \mathcal{X}} o_i$. -/
theorem lemma_output_balance_for_nat {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop}
    (hsub : ∀ {A B : Finset (Fin I.n)}, P B → A.Nonempty → A ⊆ B → P A)
    {R X : Finset (Fin I.n)} (hopt : I.IsOptimalBatchFor P R X) :
    X.card ^ 2 * I.batchMaxOutput X ≤ (2 * X.card - 1) * I.sumOutput X ∧
      X.card * I.batchMaxOutput X < 2 * I.sumOutput X := by
  have hopt' := hopt
  rw [Instance.isOptimalBatchFor_def] at hopt'
  obtain ⟨hXne, hXR, hXP, _⟩ := hopt'
  obtain ⟨imax, himax, homax⟩ := I.exists_mem_batchMaxOutput hXne
  by_cases hcard : X.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have hpos : 0 < (I.req a).o := hI.o_pos a
    simp only [Finset.card_singleton, Instance.batchMaxOutput_def, Instance.sumOutput_def,
      Finset.sup_singleton, Finset.sum_singleton]
    omega
  · have hcard2 : 2 ≤ X.card := by have := hXne.card_pos; omega
    set X' := X.erase imax
    have hX'card : X'.card + 1 = X.card := Finset.card_erase_add_one himax
    have hX'ne : X'.Nonempty := Finset.card_pos.mp (by omega)
    have hX'sub : X' ⊆ X := Finset.erase_subset imax X
    have hfle : I.fMetric X ≤ I.fMetric X' :=
      hopt.fMetric_le (hX'sub.trans hXR) hX'ne (hsub hXP hX'ne hX'sub)
    have hcross : I.sumOutput X * X'.card ^ 2 ≤ I.sumOutput X' * X.card ^ 2 :=
      (I.fMetric_le_iff hXne hX'ne).mp hfle
    have hsum : I.sumOutput X' + I.batchMaxOutput X = I.sumOutput X := by
      rw [Instance.sumOutput_def, Instance.sumOutput_def, ← homax, add_comm]
      exact Finset.add_sum_erase X (fun i ↦ (I.req i).o) himax
    have hSpos : 0 < I.sumOutput X := I.sumOutput_pos hI hXne
    have h2c : 1 ≤ 2 * X.card := by omega
    have hmul : X.card ^ 2 * I.batchMaxOutput X ≤ (2 * X.card - 1) * I.sumOutput X := by
      zify [h2c] at hcross hsum hX'card ⊢
      have h1 : (X'.card : ℤ) = (X.card : ℤ) - 1 := by omega
      have h2 : (I.sumOutput X' : ℤ) = (I.sumOutput X : ℤ) - (I.batchMaxOutput X : ℤ) := by omega
      rw [h1, h2] at hcross
      have _hident :
          (I.sumOutput X : ℤ) * ((X.card : ℤ) - 1) ^ 2 -
            ((I.sumOutput X : ℤ) - (I.batchMaxOutput X : ℤ)) * (X.card : ℤ) ^ 2 =
          (X.card : ℤ) ^ 2 * (I.batchMaxOutput X : ℤ) -
            (2 * (X.card : ℤ) - 1) * (I.sumOutput X : ℤ) := by ring
      linarith
    have hlt : X.card ^ 2 * I.batchMaxOutput X < 2 * X.card * I.sumOutput X :=
      lt_of_le_of_lt hmul (Nat.mul_lt_mul_of_pos_right (by omega) hSpos)
    have hlt' : X.card * (X.card * I.batchMaxOutput X) < X.card * (2 * I.sumOutput X) := by
      nlinarith
    exact ⟨hmul, Nat.lt_of_mul_lt_mul_left hlt'⟩

/-- Output-balance bounds (`lemma:output_balance`) for any subset-closed candidate family `P`:
$\frac{b}{2b - 1} o_{\max}(\mathcal{X}) \le \bar{o}(\mathcal{X})$ and
$\frac{1}{2} o_{\max}(\mathcal{X}) < \bar{o}(\mathcal{X})$. -/
theorem lemma_output_balance_for {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop}
    (hsub : ∀ {A B : Finset (Fin I.n)}, P B → A.Nonempty → A ⊆ B → P A)
    {R X : Finset (Fin I.n)} (hopt : I.IsOptimalBatchFor P R X) :
    ((X.card : ℝ) / (2 * (X.card : ℝ) - 1)) * (I.batchMaxOutput X : ℝ) ≤ I.avgOutput X ∧
      (I.batchMaxOutput X : ℝ) / 2 < I.avgOutput X := by
  have hopt' := hopt
  rw [Instance.isOptimalBatchFor_def] at hopt'
  have hcard_pos : 0 < X.card := hopt'.1.card_pos
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hcard_pos
  have h2c1 : 1 ≤ 2 * X.card := by omega
  have hden : (0 : ℝ) < 2 * (X.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ X.card := Nat.one_le_cast.mpr hcard_pos
    linarith
  obtain ⟨hle_nat, hlt_nat⟩ := lemma_output_balance_for_nat hI hsub hopt
  have hle_real : (X.card : ℝ) ^ 2 * (I.batchMaxOutput X : ℝ) ≤
      (2 * (X.card : ℝ) - 1) * (I.sumOutput X : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hle_nat
    push_cast [Nat.cast_sub h2c1] at h
    exact h
  have hlt_real : (X.card : ℝ) * (I.batchMaxOutput X : ℝ) < 2 * (I.sumOutput X : ℝ) := by
    exact_mod_cast hlt_nat
  refine ⟨?_, ?_⟩
  · rw [Instance.avgOutput_def, div_mul_eq_mul_div, div_le_div_iff₀ hden hXc]
    nlinarith
  · rw [Instance.avgOutput_def, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hXc]
    linarith

/-- Exact integer output-balance bound for any dynamic Phase 1 optimal batch `X`:
$|\mathcal{X}| \cdot o_{\max}(\mathcal{X}) < 2 \sum_{r_i \in \mathcal{X}} o_i$. -/
theorem lemma_output_balance_nat {I : Instance} (hI : I.IsValid) {R X : Finset (Fin I.n)}
    (hopt : I.IsOptimalBatch R X) :
    X.card * I.batchMaxOutput X < 2 * I.sumOutput X :=
  (lemma_output_balance_for_nat hI (fun hB _ hAB ↦ hB.subset hAB)
    ((I.isOptimalBatch_iff_for R X).mp hopt)).2

/-- Output-balance bounds (`lemma:output_balance`) for any dynamic Phase 1 optimal batch `X`:
$\frac{b}{2b - 1} o_{\max}(\mathcal{X}) \le \bar{o}(\mathcal{X})$ and
$\frac{1}{2} o_{\max}(\mathcal{X}) < \bar{o}(\mathcal{X})$. -/
theorem lemma_output_balance {I : Instance} (hI : I.IsValid) {R X : Finset (Fin I.n)}
    (hopt : I.IsOptimalBatch R X) :
    ((X.card : ℝ) / (2 * (X.card : ℝ) - 1)) * (I.batchMaxOutput X : ℝ) ≤ I.avgOutput X ∧
      (I.batchMaxOutput X : ℝ) / 2 < I.avgOutput X :=
  lemma_output_balance_for hI (fun hB _ hAB ↦ hB.subset hAB)
    ((I.isOptimalBatch_iff_for R X).mp hopt)

/-- Output-balance bounds (`lemma:output_balance`) for any static peak-sum Phase 1 optimal batch
`X`: $\frac{b}{2b - 1} o_{\max}(\mathcal{X}) \le \bar{o}(\mathcal{X})$ and
$\frac{1}{2} o_{\max}(\mathcal{X}) < \bar{o}(\mathcal{X})$. -/
theorem lemma_output_balance_static {I : Instance} (hI : I.IsValid) {R X : Finset (Fin I.n)}
    (hopt : I.IsOptimalStaticBatch R X) :
    ((X.card : ℝ) / (2 * (X.card : ℝ) - 1)) * (I.batchMaxOutput X : ℝ) ≤ I.avgOutput X ∧
      (I.batchMaxOutput X : ℝ) / 2 < I.avgOutput X :=
  lemma_output_balance_for hI (fun hB _ hAB ↦ hB.subset hAB)
    ((I.isOptimalStaticBatch_def R X).mp hopt)

/-- Reciprocal quality metric two-sided approximation (`algorithm.tex:29-30`) for any subset-closed
candidate family `P`:
$\frac{|\mathcal{X}|}{D(\mathcal{X})} \le \frac{1}{F(\mathcal{X})} <
\frac{2|\mathcal{X}|}{D(\mathcal{X})}$. -/
theorem card_div_batchMaxOutput_le_inv_fMetric_for {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop}
    (hsub : ∀ {A B : Finset (Fin I.n)}, P B → A.Nonempty → A ⊆ B → P A)
    {R X : Finset (Fin I.n)} (hopt : I.IsOptimalBatchFor P R X) :
    (X.card : ℝ) / (I.batchMaxOutput X : ℝ) ≤ 1 / I.fMetric X ∧
      1 / I.fMetric X < 2 * (X.card : ℝ) / (I.batchMaxOutput X : ℝ) := by
  have hopt' := hopt
  rw [Instance.isOptimalBatchFor_def] at hopt'
  have hXne : X.Nonempty := hopt'.1
  have hXc : (0 : ℝ) < X.card := Nat.cast_pos.mpr hXne.card_pos
  have hDpos : (0 : ℝ) < I.batchMaxOutput X := Nat.cast_pos.mpr (I.batchMaxOutput_pos hI hXne)
  have hSpos : (0 : ℝ) < I.sumOutput X := Nat.cast_pos.mpr (I.sumOutput_pos hI hXne)
  have havg_pos : 0 < I.avgOutput X := by
    rw [Instance.avgOutput_def]
    exact div_pos hSpos hXc
  have hinvF : 1 / I.fMetric X = (X.card : ℝ) / I.avgOutput X := by
    rw [I.fMetric_eq_avgOutput_div_card, one_div_div]
  have hle_avg : I.avgOutput X ≤ (I.batchMaxOutput X : ℝ) := I.avgOutput_le_batchMaxOutput hXne
  have hbal := (lemma_output_balance_for hI hsub hopt).2
  rw [hinvF]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hDpos havg_pos]
    nlinarith
  · rw [div_lt_div_iff₀ havg_pos hDpos]
    nlinarith

/-- Reciprocal quality metric two-sided approximation (`algorithm.tex:29-30`) for a dynamic Phase 1
optimal batch:
$\frac{|\mathcal{X}|}{D(\mathcal{X})} \le \frac{1}{F(\mathcal{X})} <
\frac{2|\mathcal{X}|}{D(\mathcal{X})}$. -/
theorem card_div_batchMaxOutput_le_inv_fMetric {I : Instance} (hI : I.IsValid)
    {R X : Finset (Fin I.n)} (hopt : I.IsOptimalBatch R X) :
    (X.card : ℝ) / (I.batchMaxOutput X : ℝ) ≤ 1 / I.fMetric X ∧
      1 / I.fMetric X < 2 * (X.card : ℝ) / (I.batchMaxOutput X : ℝ) :=
  card_div_batchMaxOutput_le_inv_fMetric_for hI (fun hB _ hAB ↦ hB.subset hAB)
    ((I.isOptimalBatch_iff_for R X).mp hopt)

/-- Reciprocal quality metric two-sided approximation (`algorithm.tex:29-30`) for a static peak-sum
Phase 1 optimal batch:
$\frac{|\mathcal{X}|}{D(\mathcal{X})} \le \frac{1}{F(\mathcal{X})} <
\frac{2|\mathcal{X}|}{D(\mathcal{X})}$. -/
theorem card_div_batchMaxOutput_le_inv_fMetric_static {I : Instance} (hI : I.IsValid)
    {R X : Finset (Fin I.n)} (hopt : I.IsOptimalStaticBatch R X) :
    (X.card : ℝ) / (I.batchMaxOutput X : ℝ) ≤ 1 / I.fMetric X ∧
      1 / I.fMetric X < 2 * (X.card : ℝ) / (I.batchMaxOutput X : ℝ) :=
  card_div_batchMaxOutput_le_inv_fMetric_for hI (fun hB _ hAB ↦ hB.subset hAB)
    ((I.isOptimalStaticBatch_def R X).mp hopt)

/-! ### Batch Partition Sums, Residual Cardinalities, Serial Bounds, and $H$ -/

/-- Sum over all requests equals sum over batches of any Phase 1 decomposition. -/
theorem Instance.sum_univ_eq_sum_batches_of_decomp {I : Instance}
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs) {α : Type*} [AddCommMonoid α] (f : Fin I.n → α) :
    ∑ i : Fin I.n, f i = ∑ k : Fin Bs.length, ∑ i ∈ Bs[k.1]'k.2, f i := by
  have hBs' := hBs
  rw [Instance.isPhase1Decomp_def] at hBs'
  have hunion : (Finset.univ : Finset (Fin I.n)) =
      Finset.univ.biUnion fun k : Fin Bs.length ↦ Bs[k.1]'k.2 := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    obtain ⟨⟨k, hk⟩, hi, _⟩ := hBs.existsUnique_batch i
    exact ⟨⟨k, hk⟩, trivial, hi⟩
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin Bs.length)) : Set (Fin Bs.length))
      fun k ↦ Bs[k.1]'k.2 := by
    intro a _ b _ hab
    have hpw := List.pairwise_iff_getElem.mp hBs'.1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hpw a.1 b.1 a.2 b.2 hlt
    · exact (hpw b.1 a.1 b.2 a.2 hgt).symm
  conv_lhs => rw [hunion]
  exact Finset.sum_biUnion hdisj

/-- Sum over all requests equals sum over dynamic Phase 1 batches of within-batch sums. -/
theorem Instance.sum_univ_eq_sum_batches {I : Instance} (hI : I.IsValid) {α : Type*}
    [AddCommMonoid α] (f : Fin I.n → α) :
    ∑ i : Fin I.n, f i =
      ∑ k : Fin I.sortedFPhase1.length, ∑ i ∈ I.sortedFPhase1[k.1]'k.2, f i :=
  I.sum_univ_eq_sum_batches_of_decomp (I.sortedFPhase1_isPhase1Decomp hI) f

/-- Residual request count $N_k = |\mathcal{R}_k|$ from batch index `k` onward (0-indexed). -/
def Instance.residualCardIn (I : Instance) (Bs : List (Finset (Fin I.n))) (k : ℕ) : ℕ :=
  (batchSuffixUnion Bs k).card

/-- Definitional unfolding of `Instance.residualCardIn`. -/
lemma Instance.residualCardIn_def (I : Instance) (Bs : List (Finset (Fin I.n))) (k : ℕ) :
    I.residualCardIn Bs k = (batchSuffixUnion Bs k).card := by rfl

/-- Recurrence $n_k + N_{k+1} = N_k$ for pairwise-disjoint batches. -/
lemma Instance.residualCardIn_succ_add_card (I : Instance) {Bs : List (Finset (Fin I.n))}
    (hpw : Bs.Pairwise Disjoint) {k : ℕ} (hk : k < Bs.length) :
    (Bs[k]'hk).card + I.residualCardIn Bs (k + 1) = I.residualCardIn Bs k := by
  have hR_eq : batchSuffixUnion Bs k = Bs[k]'hk ∪ batchSuffixUnion Bs (k + 1) := by
    simp only [batchSuffixUnion_def, List.drop_eq_getElem_cons hk, List.foldr_cons]
  have hdisj : Disjoint (Bs[k]'hk) (batchSuffixUnion Bs (k + 1)) := by
    rw [Finset.disjoint_left]
    intro a haX haR
    obtain ⟨Y, hY, haY⟩ := (mem_batchSuffixUnion_iff Bs (k + 1) a).mp haR
    obtain ⟨j, hj, hYeq⟩ := List.getElem_of_mem hY
    rw [List.length_drop] at hj
    have hj_lt : k + 1 + j < Bs.length := by omega
    have hYeq' : Bs[k + 1 + j]'hj_lt = Y := by simpa using hYeq
    exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hpw k (k + 1 + j) hk hj_lt (by omega))
      haX (hYeq'.symm ▸ haY)
  rw [Instance.residualCardIn_def, Instance.residualCardIn_def, hR_eq,
    Finset.card_union_of_disjoint hdisj]

private lemma card_foldr_union_of_pairwise_disjoint {n : ℕ} {Bs : List (Finset (Fin n))}
    (hpw : Bs.Pairwise Disjoint) :
    (Bs.foldr (fun A B : Finset (Fin n) ↦ A ∪ B) ∅).card = (Bs.map Finset.card).sum := by
  induction Bs with
  | nil => simp
  | cons X rest ih =>
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint X (rest.foldr (fun A B : Finset (Fin n) ↦ A ∪ B) ∅) := by
      rw [Finset.disjoint_left]
      intro a haX harest
      have hmem : a ∈ batchSuffixUnion rest 0 := by
        simpa [batchSuffixUnion_def] using harest
      obtain ⟨Y, hY, haY⟩ := (mem_batchSuffixUnion_iff rest 0 a).mp hmem
      rw [List.drop_zero] at hY
      exact Finset.disjoint_left.mp (hpw.1 Y hY) haX haY
    rw [List.foldr_cons, List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hdisj,
      ih hpw.2]

/-- Sum-over-batches formula $N_k = \sum_{j \ge k} |\mathcal{X}_j|$ for pairwise-disjoint
batches. -/
theorem Instance.residualCardIn_eq_sum (I : Instance) {Bs : List (Finset (Fin I.n))}
    (hpw : Bs.Pairwise Disjoint) (k : ℕ) :
    I.residualCardIn Bs k =
      ∑ j : Fin Bs.length, if k ≤ j.1 then (Bs[j.1]'j.2).card else 0 := by
  rw [Instance.residualCardIn_def, batchSuffixUnion_def,
    card_foldr_union_of_pairwise_disjoint hpw.drop]
  have h1 : ∀ (L : List (Finset (Fin I.n))) (m : ℕ),
      ((L.drop m).map Finset.card).sum =
        ∑ j : Fin L.length, if m ≤ j.1 then (L[j.1]'j.2).card else 0 := by
    intro L m
    induction L generalizing m with
    | nil => simp
    | cons X rest ih =>
      cases m with
      | zero =>
        simp only [List.drop_zero, List.map_cons, List.sum_cons, Nat.zero_le, ↓reduceIte]
        change X.card + (rest.map Finset.card).sum =
          ∑ j : Fin (rest.length + 1), ((X :: rest)[j.1]'j.2).card
        rw [Fin.sum_univ_succ]
        exact congrArg (X.card + ·) (ih 0)
      | succ m' =>
        rw [List.drop_succ_cons]
        change ((rest.drop m').map Finset.card).sum =
          ∑ j : Fin (rest.length + 1), if m' + 1 ≤ j.1 then ((X :: rest)[j.1]'j.2).card else 0
        rw [Fin.sum_univ_succ]
        have hhead :
            (if m' + 1 ≤ (0 : Fin (rest.length + 1)).1 then
              ((X :: rest)[(0 : Fin (rest.length + 1)).1]'(0 : Fin (rest.length + 1)).2).card
             else 0) = 0 := by simp
        rw [hhead, zero_add, ih m']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, Nat.add_le_add_iff_right, List.getElem_cons_succ]
  exact h1 Bs k

/-- `Instance.residualCardIn` is antitone in the batch index `k`. -/
lemma Instance.residualCardIn_anti (I : Instance) {Bs : List (Finset (Fin I.n))} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : I.residualCardIn Bs k₂ ≤ I.residualCardIn Bs k₁ := by
  rw [Instance.residualCardIn_def, Instance.residualCardIn_def]
  refine Finset.card_le_card fun a ha ↦ ?_
  obtain ⟨Y, hY, haY⟩ := (mem_batchSuffixUnion_iff Bs k₂ a).mp ha
  obtain ⟨j, hj, hYeq⟩ := List.getElem_of_mem hY
  rw [List.length_drop] at hj
  have hidx : k₂ - k₁ + j < (Bs.drop k₁).length := by rw [List.length_drop]; omega
  have hget : (Bs.drop k₁)[k₂ - k₁ + j]'hidx = Y := by
    simp only [List.getElem_drop]; rw [← hYeq, List.getElem_drop]; congr 1; omega
  exact (mem_batchSuffixUnion_iff Bs k₁ a).mpr ⟨Y, hget ▸ List.getElem_mem hidx, haY⟩

/-- Every residual cardinality is at most `I.n`. -/
lemma Instance.residualCardIn_le_n (I : Instance) (Bs : List (Finset (Fin I.n))) (k : ℕ) :
    I.residualCardIn Bs k ≤ I.n := by
  rw [Instance.residualCardIn_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin I.n)

/-- Number of requests $N_{>k} = \sum_{j > k} |\mathcal{X}_j|$ in dynamic Phase 1 batches
strictly after `k`. -/
noncomputable def Instance.tailCard (I : Instance) (k : ℕ) : ℕ :=
  (batchSuffixUnion I.sortedFPhase1 (k + 1)).card

/-- Definitional unfolding of `Instance.tailCard`. -/
lemma Instance.tailCard_def (I : Instance) (k : ℕ) :
    I.tailCard k = (batchSuffixUnion I.sortedFPhase1 (k + 1)).card := by rfl

/-- Sum-over-batches formula for `I.tailCard k`. -/
theorem Instance.tailCard_eq_sum {I : Instance} (hI : I.IsValid) (k : ℕ) :
    I.tailCard k =
      ∑ j : Fin I.sortedFPhase1.length,
        if k < j.1 then (I.sortedFPhase1[j.1]'j.2).card else 0 := by
  simpa [Instance.tailCard_def, ← Instance.residualCardIn_def, Nat.succ_le_iff] using
    I.residualCardIn_eq_sum (I.sortedFPhase1_pairwise_disjoint hI) (k + 1)

/-- Serial start-time bound $T_k = \sum_{h < k} D_h$ for batch `k` of `Bs` (0-indexed). -/
def Instance.serialStartBound (I : Instance) (Bs : List (Finset (Fin I.n))) (k : ℕ) : ℕ :=
  ((Bs.take k).map I.batchMaxOutput).sum

/-- Definitional unfolding of `Instance.serialStartBound`. -/
lemma Instance.serialStartBound_def (I : Instance) (Bs : List (Finset (Fin I.n))) (k : ℕ) :
    I.serialStartBound Bs k = ((Bs.take k).map I.batchMaxOutput).sum := by rfl

/-- Batch `0` has serial start bound `0`. -/
@[simp]
lemma Instance.serialStartBound_zero (I : Instance) (Bs : List (Finset (Fin I.n))) :
    I.serialStartBound Bs 0 = 0 := by
  simp [Instance.serialStartBound_def]

/-- Successor recurrence $T_{k+1} = T_k + D_k$ for `Instance.serialStartBound`. -/
lemma Instance.serialStartBound_succ (I : Instance) {Bs : List (Finset (Fin I.n))} {k : ℕ}
    (hk : k < Bs.length) :
    I.serialStartBound Bs (k + 1) =
      I.serialStartBound Bs k + I.batchMaxOutput (Bs[k]'hk) := by
  rw [Instance.serialStartBound_def, Instance.serialStartBound_def,
    List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- `Instance.serialStartBound` is monotone in the batch index `k`. -/
lemma Instance.serialStartBound_mono (I : Instance) {Bs : List (Finset (Fin I.n))}
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    I.serialStartBound Bs k₁ ≤ I.serialStartBound Bs k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < Bs.length
    · rw [I.serialStartBound_succ hm]; omega
    · have hge : Bs.length ≤ m := Nat.le_of_not_lt hm
      have heq : I.serialStartBound Bs (m + 1) = I.serialStartBound Bs m := by
        rw [Instance.serialStartBound_def, Instance.serialStartBound_def,
          List.take_of_length_le (Nat.le_succ_of_le hge), List.take_of_length_le hge]
      exact heq ▸ ih

/-- Charging scalar $H = \sum_{k=1}^K N_k n_k f_k$ linking the serial upper bound and the
optimum lower bound (`proof.tex:45`). -/
noncomputable def Instance.chargingH (I : Instance) (Bs : List (Finset (Fin I.n))) : ℝ :=
  ∑ k : Fin Bs.length,
    (I.residualCardIn Bs k.1 : ℝ) * ((Bs[k.1]'k.2).card : ℝ) * I.fMetric (Bs[k.1]'k.2)

/-- Definitional unfolding of `Instance.chargingH`. -/
lemma Instance.chargingH_def (I : Instance) (Bs : List (Finset (Fin I.n))) :
    I.chargingH Bs = ∑ k : Fin Bs.length,
      (I.residualCardIn Bs k.1 : ℝ) * ((Bs[k.1]'k.2).card : ℝ) * I.fMetric (Bs[k.1]'k.2) := by
  rfl

/-! ### Staggered Feasibility and Serial Comparison (`lemma:sf_serial`) -/

private lemma list_sum_map_le_finset_sum {α : Type*} {L : List α}
    {X : Finset α} (hnd : L.Nodup) (hsub : ∀ a ∈ L, a ∈ X) (f : α → ℕ) :
    (L.map f).sum ≤ ∑ a ∈ X, f a := by
  classical
  have hsub' : L.toFinset ⊆ X := fun a ha ↦ hsub a (List.mem_toFinset.mp ha)
  have heq : (L.map f).sum = ∑ a ∈ L.toFinset, f a := (List.sum_toFinset _ hnd).symm
  rw [heq]
  exact Finset.sum_le_sum_of_subset hsub'

private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ j : Fin L.length, f (L[j.1]'j.2) := by
  have heq : L.map f = List.ofFn (fun j : Fin L.length ↦ f (L[j.1]'j.2)) := by
    refine List.ext_getElem (by simp) fun m hm1 hm2 ↦ ?_
    simp
  rw [heq, List.sum_ofFn]

/-- Staggered sorted-$o$ memory lemma: if a duplicate-free list `L ⊆ X` from a feasible batch `X`
is ordered by nondecreasing decode length $o_i$ and scheduled with nondecreasing start times $p_i$,
then its memory usage at any timestep `t'` never exceeds `I.M`. -/
theorem staggered_sorted_batch_mem_le {I : Instance} {X : Finset (Fin I.n)}
    (hX : I.IsBatchFeasible X) {L : List (Fin I.n)} (hnd : L.Nodup) (hsub : ∀ r ∈ L, r ∈ X)
    (ho : L.Pairwise (fun a b ↦ (I.req a).o ≤ (I.req b).o))
    {p : Fin I.n → ℕ} (hp : L.Pairwise (fun a b ↦ p a ≤ p b)) (t' : ℕ) :
    (L.map fun r ↦
      if p r < t' ∧ t' ≤ p r + (I.req r).o then (I.req r).s + (t' - p r) else 0).sum ≤ I.M := by
  by_cases hex : ∃ j : Fin L.length,
      p (L[j.1]'j.2) < t' ∧ t' ≤ p (L[j.1]'j.2) + (I.req (L[j.1]'j.2)).o
  · classical
    have hne : (Finset.univ.filter fun j : Fin L.length ↦
        p (L[j.1]'j.2) < t' ∧ t' ≤ p (L[j.1]'j.2) + (I.req (L[j.1]'j.2)).o).Nonempty := by
      obtain ⟨j, hj⟩ := hex
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀mem, hj₀min⟩ := Finset.exists_min_image _ (fun j : Fin L.length ↦ j.1) hne
    have hj₀act := (Finset.mem_filter.mp hj₀mem).2
    set τ : ℕ := t' - p (L[j₀.1]'j₀.2)
    have hτ1 : 1 ≤ τ := by omega
    have hτo : τ ≤ (I.req (L[j₀.1]'j₀.2)).o := by omega
    have hpw_o := List.pairwise_iff_getElem.mp ho
    have hpw_p := List.pairwise_iff_getElem.mp hp
    have hterm : (L.map fun r ↦
        if p r < t' ∧ t' ≤ p r + (I.req r).o then (I.req r).s + (t' - p r) else 0).sum ≤
        (L.map fun r ↦ if 1 ≤ τ ∧ τ ≤ (I.req r).o then (I.req r).s + τ else 0).sum := by
      rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h1 h2
      · have hjge : j₀.1 ≤ j.1 :=
          hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
        have hple : p (L[j₀.1]'j₀.2) ≤ p (L[j.1]'j.2) := by
          rcases eq_or_lt_of_le hjge with heq | hlt
          · have : j₀ = j := Fin.ext heq; rw [this]
          · exact hpw_p j₀.1 j.1 j₀.2 j.2 hlt
        omega
      · exfalso
        have hjge : j₀.1 ≤ j.1 :=
          hj₀min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
        have hole : (I.req (L[j₀.1]'j₀.2)).o ≤ (I.req (L[j.1]'j.2)).o := by
          rcases eq_or_lt_of_le hjge with heq | hlt
          · have : j₀ = j := Fin.ext heq; rw [this]
          · exact hpw_o j₀.1 j.1 j₀.2 j.2 hlt
        exact h2 ⟨hτ1, hτo.trans hole⟩
      · exact Nat.zero_le _
      · exact le_rfl
    have hle_batch : (L.map fun r ↦
        if 1 ≤ τ ∧ τ ≤ (I.req r).o then (I.req r).s + τ else 0).sum ≤ I.batchMem X τ := by
      rw [Instance.batchMem_def]
      exact list_sum_map_le_finset_sum hnd hsub _
    exact (hterm.trans hle_batch).trans ((I.isBatchFeasible_iff.mp hX) τ)
  · push Not at hex
    have hzero : (L.map fun r ↦
        if p r < t' ∧ t' ≤ p r + (I.req r).o then (I.req r).s + (t' - p r) else 0).sum = 0 := by
      refine List.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      simp only [ite_eq_right_iff]
      intro h
      exact absurd h.2 (not_le.mpr (hex ⟨j, hj⟩ h.1))
    rw [hzero]
    exact Nat.zero_le _

private def batchPrefixLen {n : ℕ} (Bs : List (Finset (Fin n))) (k : ℕ) : ℕ :=
  ((Bs.take k).map Finset.card).sum

private lemma flatMap_sortBatchByOutput_length (I : Instance) (Bs : List (Finset (Fin I.n))) :
    (Bs.flatMap I.sortBatchByOutput).length = (Bs.map Finset.card).sum := by
  induction Bs with
  | nil => simp
  | cons X rest ih => simp [ih]

private lemma flatMap_sortBatchByOutput_split_at (I : Instance) (Bs : List (Finset (Fin I.n)))
    {k : ℕ} (hk : k < Bs.length) :
    Bs.flatMap I.sortBatchByOutput =
      (Bs.take k).flatMap I.sortBatchByOutput ++
      I.sortBatchByOutput (Bs[k]'hk) ++
      (Bs.drop (k + 1)).flatMap I.sortBatchByOutput := by
  have hsp : Bs.take k ++ Bs[k]'hk :: Bs.drop (k + 1) = Bs := by
    have h := List.take_append_drop k Bs
    rwa [List.drop_eq_getElem_cons hk] at h
  calc Bs.flatMap I.sortBatchByOutput
      = (Bs.take k ++ Bs[k]'hk :: Bs.drop (k + 1)).flatMap I.sortBatchByOutput := by
          rw [hsp]
    _ = (Bs.take k).flatMap I.sortBatchByOutput ++
          I.sortBatchByOutput (Bs[k]'hk) ++
          (Bs.drop (k + 1)).flatMap I.sortBatchByOutput := by
          rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]

private lemma batchPrefixLen_add_lt (I : Instance) (Bs : List (Finset (Fin I.n))) {k j : ℕ}
    (hk : k < Bs.length) (hj : j < (I.sortBatchByOutput (Bs[k]'hk)).length) :
    batchPrefixLen Bs k + j < (Bs.flatMap I.sortBatchByOutput).length := by
  have hsp := flatMap_sortBatchByOutput_split_at I Bs hk
  have hlen : (Bs.flatMap I.sortBatchByOutput).length =
      batchPrefixLen Bs k + (I.sortBatchByOutput (Bs[k]'hk)).length +
        ((Bs.drop (k + 1)).flatMap I.sortBatchByOutput).length := by
    rw [hsp, List.length_append, List.length_append, flatMap_sortBatchByOutput_length,
      batchPrefixLen]
  omega

private lemma flatMap_sortBatchByOutput_getElem_at (I : Instance) (Bs : List (Finset (Fin I.n)))
    {k j : ℕ} (hk : k < Bs.length) (hj : j < (I.sortBatchByOutput (Bs[k]'hk)).length) :
    (Bs.flatMap I.sortBatchByOutput)[batchPrefixLen Bs k + j]'(batchPrefixLen_add_lt I Bs hk hj) =
      (I.sortBatchByOutput (Bs[k]'hk))[j]'hj := by
  set pref := (Bs.take k).flatMap I.sortBatchByOutput
  set cur := I.sortBatchByOutput (Bs[k]'hk)
  set suf := (Bs.drop (k + 1)).flatMap I.sortBatchByOutput
  have hsp : Bs.flatMap I.sortBatchByOutput = (pref ++ cur) ++ suf :=
    flatMap_sortBatchByOutput_split_at I Bs hk
  have hplen : pref.length = batchPrefixLen Bs k := flatMap_sortBatchByOutput_length I _
  have hlt0 : batchPrefixLen Bs k + j < ((pref ++ cur) ++ suf).length := by
    rw [← hsp]; exact batchPrefixLen_add_lt I Bs hk hj
  have hlt1 : batchPrefixLen Bs k + j < (pref ++ cur).length := by
    rw [List.length_append, hplen]; omega
  calc (Bs.flatMap I.sortBatchByOutput)[batchPrefixLen Bs k + j]'(batchPrefixLen_add_lt I Bs hk hj)
      = ((pref ++ cur) ++ suf)[batchPrefixLen Bs k + j]'hlt0 := by simp [hsp]
    _ = (pref ++ cur)[batchPrefixLen Bs k + j]'hlt1 := List.getElem_append_left hlt1
    _ = cur[batchPrefixLen Bs k + j - pref.length]'(by omega) :=
          List.getElem_append_right (by omega)
    _ = cur[j]'hj := by congr 1; omega

private lemma flatMap_sortBatchByOutput_take_at (I : Instance) (Bs : List (Finset (Fin I.n)))
    {k j : ℕ} (hk : k < Bs.length) (hj : j < (I.sortBatchByOutput (Bs[k]'hk)).length) :
    (Bs.flatMap I.sortBatchByOutput).take (batchPrefixLen Bs k + j) =
      (Bs.take k).flatMap I.sortBatchByOutput ++
        (I.sortBatchByOutput (Bs[k]'hk)).take j := by
  set pref := (Bs.take k).flatMap I.sortBatchByOutput
  set cur := I.sortBatchByOutput (Bs[k]'hk)
  set suf := (Bs.drop (k + 1)).flatMap I.sortBatchByOutput
  have hsp : Bs.flatMap I.sortBatchByOutput = pref ++ (cur ++ suf) := by
    rw [flatMap_sortBatchByOutput_split_at I Bs hk, List.append_assoc]
  have hplen : pref.length = batchPrefixLen Bs k := flatMap_sortBatchByOutput_length I _
  rw [hsp, List.take_append, hplen, List.take_of_length_le (by rw [hplen]; omega),
    Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]

/-- Serial initiation bound for any Phase 1 decomposition `Bs` executed by Phase 2: every
request in `Bs[k]` starts no later than $T_k = \sum_{h < k} D_h$. -/
theorem phase2BatchSchedule_start_le_serial {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs) (hfeas : ∀ X, P X → I.IsBatchFeasible X) :
    ∀ (k : ℕ) (hk : k < Bs.length) (r : Fin I.n),
      r ∈ Bs[k]'hk → (I.phase2BatchSchedule Bs).start r ≤ I.serialStartBound Bs k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro hk
    set Xk := Bs[k]'hk
    set L := I.sortBatchByOutput Xk
    set ord := Bs.flatMap I.sortBatchByOutput
    have hLlen : ∀ j (hj : j < L.length),
        (I.phase2BatchSchedule Bs).start (L[j]'hj) ≤ I.serialStartBound Bs k := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        intro hj
        set idx := batchPrefixLen Bs k + j
        have hidx : idx < ord.length := batchPrefixLen_add_lt I Bs hk hj
        have hget : ord[idx]'hidx = L[j]'hj := flatMap_sortBatchByOutput_getElem_at I Bs hk hj
        have hspec := I.phase2Schedule_spec hI hBs.flatMap_sort_nodup
        rw [← I.phase2BatchSchedule_def Bs] at hspec
        rw [← hget]
        refine hspec.2.1 idx hidx (I.serialStartBound Bs k) ?_ ?_
        · intro u hu
          have hmem : ord[u]'(hu.trans hidx) ∈ ord.take idx := by
            have hu' : u < (ord.take idx).length := by rw [List.length_take]; omega
            have heq : (ord.take idx)[u]'hu' = ord[u]'(hu.trans hidx) := List.getElem_take
            rw [← heq]
            exact List.getElem_mem hu'
          rw [flatMap_sortBatchByOutput_take_at I Bs hk hj, List.mem_append] at hmem
          rcases hmem with hprev | hcur
          · rw [List.mem_flatMap] at hprev
            obtain ⟨Y, hYtake, hrY⟩ := hprev
            obtain ⟨k', hk'len, hYeq⟩ := List.getElem_of_mem hYtake
            rw [List.length_take] at hk'len
            have hk'lt : k' < k := by omega
            have hk'B : k' < Bs.length := hk'lt.trans hk
            have hYeq' : Bs[k']'hk'B = Y := by simpa [List.getElem_take] using hYeq
            have hmem' : ord[u]'(hu.trans hidx) ∈ Bs[k']'hk'B := by
              rw [hYeq']; exact (I.mem_sortBatchByOutput Y _).mp hrY
            exact (ihk k' hk'lt hk'B _ hmem').trans (I.serialStartBound_mono hk'lt.le)
          · obtain ⟨j', hj'len, hj'eq⟩ := List.getElem_of_mem hcur
            rw [List.length_take] at hj'len
            have hj'lt : j' < j := by omega
            have hj'L : j' < L.length := hj'lt.trans hj
            have heq' : L[j']'hj'L = ord[u]'(hu.trans hidx) := by
              simpa [List.getElem_take] using hj'eq
            rw [← heq']
            exact ihj j' hj'lt hj'L
        · intro t'
          set f : Fin I.n → ℕ := fun r ↦
            let p := (I.phase2BatchSchedule Bs).start r
            if p < t' ∧ t' ≤ p + (I.req r).o then (I.req r).s + (t' - p) else 0
          have hsum_take : (∑ u : Fin idx, f (ord[u.1]'(u.2.trans hidx))) =
              ((ord.take idx).map f).sum := by
            have hlist : List.ofFn (fun u : Fin idx ↦ f (ord[u.1]'(u.2.trans hidx))) =
                (ord.take idx).map f :=
              List.ext_getElem (by simp; omega) fun m hm1 hm2 ↦ by simp [List.getElem_take]
            rw [← hlist, List.sum_ofFn]
          by_cases ht' : t' ≤ I.serialStartBound Bs k
          · have hnot : ¬ (I.serialStartBound Bs k < t' ∧
                t' ≤ I.serialStartBound Bs k + (I.req (ord[idx]'hidx)).o) := by omega
            change (∑ u : Fin idx, f (ord[u.1]'(u.2.trans hidx))) +
              (if I.serialStartBound Bs k < t' ∧
                  t' ≤ I.serialStartBound Bs k + (I.req (ord[idx]'hidx)).o then
                (I.req (ord[idx]'hidx)).s + (t' - I.serialStartBound Bs k) else 0) ≤ I.M
            simp only [hnot, ↓reduceIte, add_zero, hsum_take]
            have hsub_sum :
                ((ord.take idx).map f).sum ≤ (I.phase2BatchSchedule Bs).memAt t' := by
              rw [Schedule.memAt_def]
              exact list_sum_map_le_finset_sum
                hBs.flatMap_sort_nodup.take (fun _ _ ↦ Finset.mem_univ _) f
            exact hsub_sum.trans
              ((Schedule.isFeasible_iff.mp (I.phase2BatchSchedule_isFeasible hI hBs)) t')
          · push Not at ht'
            have hzero_prev : (((Bs.take k).flatMap I.sortBatchByOutput).map f).sum = 0 := by
              refine List.sum_eq_zero fun x hx ↦ ?_
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              rw [List.mem_flatMap] at hr
              obtain ⟨Y, hYtake, hrY⟩ := hr
              obtain ⟨k', hk'len, hYeq⟩ := List.getElem_of_mem hYtake
              rw [List.length_take] at hk'len
              have hk'lt : k' < k := by omega
              have hk'B : k' < Bs.length := hk'lt.trans hk
              have hYeq' : Bs[k']'hk'B = Y := by simpa [List.getElem_take] using hYeq
              have hrk' : r ∈ Bs[k']'hk'B := by
                rw [hYeq']; exact (I.mem_sortBatchByOutput Y _).mp hrY
              have hfin :
                  (I.phase2BatchSchedule Bs).start r + (I.req r).o ≤ I.serialStartBound Bs k := by
                calc (I.phase2BatchSchedule Bs).start r + (I.req r).o
                    ≤ I.serialStartBound Bs k' + I.batchMaxOutput (Bs[k']'hk'B) :=
                      Nat.add_le_add (ihk k' hk'lt hk'B r hrk') (I.le_batchMaxOutput hrk')
                  _ = I.serialStartBound Bs (k' + 1) := (I.serialStartBound_succ hk'B).symm
                  _ ≤ I.serialStartBound Bs k := I.serialStartBound_mono hk'lt
              simp only [f, ite_eq_right_iff]
              intro hact
              omega
            set p' : Fin I.n → ℕ :=
              fun r ↦ if r = L[j]'hj then I.serialStartBound Bs k
                else (I.phase2BatchSchedule Bs).start r
            set L' := L.take (j + 1)
            have hL'_eq : L' = L.take j ++ [L[j]'hj] := by
              dsimp only [L']
              rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
            have hL'_nd : L'.Nodup := (I.sortBatchByOutput_nodup Xk).take
            have hL'_sub : ∀ r ∈ L', r ∈ Xk := fun r hr ↦
              (I.mem_sortBatchByOutput Xk r).mp (List.mem_of_mem_take hr)
            have hL'_o : L'.Pairwise (fun a b ↦ (I.req a).o ≤ (I.req b).o) :=
              (I.sortBatchByOutput_pairwise Xk).take
            have hnotmem : L[j]'hj ∉ L.take j := by
              have hnd := hL'_nd
              rw [hL'_eq, List.nodup_append] at hnd
              exact fun hm ↦ hnd.2.2 _ hm _ List.mem_cons_self rfl
            have hL'_p : L'.Pairwise (fun a b ↦ p' a ≤ p' b) := by
              rw [hL'_eq, List.pairwise_append]
              refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
              · rw [List.pairwise_iff_getElem]
                intro a b ha hb hab
                rw [List.length_take] at ha hb
                have ha' : a < j := by omega
                have hb' : b < j := by omega
                have haL : a < L.length := ha'.trans hj
                have hbL : b < L.length := hb'.trans hj
                have hne_a : L[a]'haL ≠ L[j]'hj := by
                  have hmem : L[a]'haL ∈ L.take j := by
                    have h : (L.take j)[a]'(by rw [List.length_take]; omega) = L[a]'haL :=
                      List.getElem_take
                    rw [← h]; exact List.getElem_mem _
                  exact fun h ↦ hnotmem (h ▸ hmem)
                have hne_b : L[b]'hbL ≠ L[j]'hj := by
                  have hmem : L[b]'hbL ∈ L.take j := by
                    have h : (L.take j)[b]'(by rw [List.length_take]; omega) = L[b]'hbL :=
                      List.getElem_take
                    rw [← h]; exact List.getElem_mem _
                  exact fun h ↦ hnotmem (h ▸ hmem)
                simp only [List.getElem_take, p', hne_a, hne_b, ↓reduceIte]
                have haO := flatMap_sortBatchByOutput_getElem_at I Bs hk haL
                have hbO := flatMap_sortBatchByOutput_getElem_at I Bs hk hbL
                rw [← haO, ← hbO]
                exact hspec.1 (batchPrefixLen Bs k + a) (batchPrefixLen Bs k + b)
                  (batchPrefixLen_add_lt I Bs hk haL) (batchPrefixLen_add_lt I Bs hk hbL) (by omega)
              · intro a ha b hb
                rw [List.mem_singleton.mp hb]
                have hne_a : a ≠ L[j]'hj := fun h ↦ hnotmem (h ▸ ha)
                simp only [p', hne_a, ↓reduceIte]
                obtain ⟨j', hj'len, hj'eq⟩ := List.getElem_of_mem ha
                rw [List.length_take] at hj'len
                have hj'lt : j' < j := by omega
                have hj'L : j' < L.length := hj'lt.trans hj
                have heq' : L[j']'hj'L = a := by simpa [List.getElem_take] using hj'eq
                rw [← heq']
                exact ihj j' hj'lt hj'L
            have hmap_eq :
                ((L.take j).map f).sum +
                  (if I.serialStartBound Bs k < t' ∧
                      t' ≤ I.serialStartBound Bs k + (I.req (L[j]'hj)).o then
                    (I.req (L[j]'hj)).s + (t' - I.serialStartBound Bs k) else 0) =
                (L'.map fun r ↦
                  if p' r < t' ∧ t' ≤ p' r + (I.req r).o then
                    (I.req r).s + (t' - p' r) else 0).sum := by
              rw [hL'_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
              congr 1
              · congr 1
                refine List.map_congr_left fun r hr ↦ ?_
                have hne : r ≠ L[j]'hj := fun h ↦ hnotmem (h ▸ hr)
                simp [f, p', hne]
              · simp [p']
            change (∑ u : Fin idx, f (ord[u.1]'(u.2.trans hidx))) +
              (if I.serialStartBound Bs k < t' ∧
                  t' ≤ I.serialStartBound Bs k + (I.req (ord[idx]'hidx)).o then
                (I.req (ord[idx]'hidx)).s + (t' - I.serialStartBound Bs k) else 0) ≤ I.M
            rw [hsum_take, flatMap_sortBatchByOutput_take_at I Bs hk hj, List.map_append,
              List.sum_append, hzero_prev, zero_add, hget, hmap_eq]
            exact staggered_sorted_batch_mem_le (hBs.feasible hfeas (List.getElem_mem hk))
              hL'_nd hL'_sub hL'_o hL'_p t'
    intro r hr
    have hrL : r ∈ L := (I.mem_sortBatchByOutput Xk r).mpr hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrL
    exact hLlen j hj

/-- Serial comparison lemma (`lemma:sf_serial`, `proof.tex:53-62`, `proofappend.tex:11-55`) for
any subset-closed feasible Phase 1 decomposition `Bs`: every request in `Bs[k]` starts by
`I.serialStartBound Bs k`, and
$\mathrm{TEL}(\textup{phase2BatchSchedule}(Bs); \mathcal{I}) \le \sum_{k=1}^K N_k D_k \le 2 H$. -/
theorem lemma_sf_serial_of_decomp {I : Instance} (hI : I.IsValid)
    {P : Finset (Fin I.n) → Prop} {Bs : List (Finset (Fin I.n))}
    (hBs : I.IsPhase1Decomp P Bs)
    (hfeas : ∀ X, P X → I.IsBatchFeasible X)
    (hsub : ∀ {A B : Finset (Fin I.n)}, P B → A.Nonempty → A ⊆ B → P A) :
    (∀ (k : ℕ) (hk : k < Bs.length) (r : Fin I.n), r ∈ Bs[k]'hk →
      (I.phase2BatchSchedule Bs).start r ≤ I.serialStartBound Bs k) ∧
    ((I.phase2BatchSchedule Bs).tel : ℝ) ≤
      (∑ k : Fin Bs.length,
        (I.residualCardIn Bs k.1 : ℝ) * (I.batchMaxOutput (Bs[k.1]'k.2) : ℝ)) ∧
    (∑ k : Fin Bs.length,
      (I.residualCardIn Bs k.1 : ℝ) * (I.batchMaxOutput (Bs[k.1]'k.2) : ℝ)) ≤
      2 * I.chargingH Bs := by
  have hBs' := hBs
  rw [Instance.isPhase1Decomp_def] at hBs'
  have hstart := phase2BatchSchedule_start_le_serial hI hBs hfeas
  have htel_nat : (I.phase2BatchSchedule Bs).tel ≤
      ∑ k : Fin Bs.length, I.residualCardIn Bs k.1 * I.batchMaxOutput (Bs[k.1]'k.2) := by
    have htake : ∀ (L : List (Finset (Fin I.n))) (m : ℕ), ((L.take m).map I.batchMaxOutput).sum =
        ∑ h : Fin L.length, if h.1 < m then I.batchMaxOutput (L[h.1]'h.2) else 0 := by
      intro L m
      induction L generalizing m with
      | nil => simp
      | cons X rest ih =>
        cases m with
        | zero => simp
        | succ m' =>
          rw [List.take_succ_cons, List.map_cons, List.sum_cons]
          change I.batchMaxOutput X + ((rest.take m').map I.batchMaxOutput).sum =
            ∑ h : Fin (rest.length + 1),
              if h.1 < m' + 1 then I.batchMaxOutput ((X :: rest)[h.1]'h.2) else 0
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, List.getElem_cons_zero,
            Fin.val_succ, Nat.succ_lt_succ_iff, List.getElem_cons_succ, ih m']
    have hsum_add : ∀ k : Fin Bs.length,
        I.serialStartBound Bs k.1 + I.batchMaxOutput (Bs[k.1]'k.2) =
          ∑ h : Fin Bs.length, if h.1 ≤ k.1 then I.batchMaxOutput (Bs[h.1]'h.2) else 0 := by
      intro k
      rw [← I.serialStartBound_succ k.2, Instance.serialStartBound_def, htake Bs (k.1 + 1)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp [Nat.lt_succ_iff]
    have hcomp_le : (I.phase2BatchSchedule Bs).tel ≤
        ∑ k : Fin Bs.length,
          (Bs[k.1]'k.2).card * (I.serialStartBound Bs k.1 + I.batchMaxOutput (Bs[k.1]'k.2)) := by
      rw [Schedule.tel_def, I.sum_univ_eq_sum_batches_of_decomp hBs]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc ∑ r ∈ Bs[k.1]'k.2, (I.phase2BatchSchedule Bs).completionTime r
          ≤ ∑ _r ∈ Bs[k.1]'k.2,
              (I.serialStartBound Bs k.1 + I.batchMaxOutput (Bs[k.1]'k.2)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            rw [Schedule.completionTime_apply]
            exact Nat.add_le_add (hstart k.1 k.2 r hr) (I.le_batchMaxOutput hr)
        _ = (Bs[k.1]'k.2).card *
              (I.serialStartBound Bs k.1 + I.batchMaxOutput (Bs[k.1]'k.2)) := by
            simp
    have hreord :
        (∑ k : Fin Bs.length,
          (Bs[k.1]'k.2).card * (I.serialStartBound Bs k.1 + I.batchMaxOutput (Bs[k.1]'k.2))) =
        ∑ h : Fin Bs.length, I.residualCardIn Bs h.1 * I.batchMaxOutput (Bs[h.1]'h.2) := by
      simp_rw [hsum_add, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [I.residualCardIn_eq_sum hBs'.1 h.1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    exact hcomp_le.trans_eq hreord
  have htel_real : ((I.phase2BatchSchedule Bs).tel : ℝ) ≤
      ∑ k : Fin Bs.length, (I.residualCardIn Bs k.1 : ℝ) * (I.batchMaxOutput (Bs[k.1]'k.2) : ℝ) :=
    by exact_mod_cast htel_nat
  have hcharge :
      (∑ k : Fin Bs.length,
        (I.residualCardIn Bs k.1 : ℝ) * (I.batchMaxOutput (Bs[k.1]'k.2) : ℝ)) ≤
      2 * I.chargingH Bs := by
    rw [Instance.chargingH_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hopt_k := hBs'.2.2 k.1 k.2
    have hopt_k' := hopt_k; rw [Instance.isOptimalBatchFor_def] at hopt_k'
    have hXc : (0 : ℝ) < (Bs[k.1]'k.2).card := Nat.cast_pos.mpr hopt_k'.1.card_pos
    have hbal := (lemma_output_balance_for hI hsub hopt_k).2
    have havg : I.avgOutput (Bs[k.1]'k.2) =
        ((Bs[k.1]'k.2).card : ℝ) * I.fMetric (Bs[k.1]'k.2) := by
      rw [I.fMetric_eq_avgOutput_div_card, mul_comm, div_mul_cancel₀ _ (ne_of_gt hXc)]
    have _hNk : (0 : ℝ) ≤ I.residualCardIn Bs k.1 := Nat.cast_nonneg _
    nlinarith
  exact ⟨hstart, htel_real, hcharge⟩

/-- Serial comparison lemma (`lemma:sf_serial`, `proof.tex:53-62`, `proofappend.tex:11-55`) for
dynamic `Sorted-F`: every request in $\mathcal{X}_k$ starts by $T_k = \sum_{h < k} D_h$, and
$\mathrm{TEL}(\textup{Sorted-F}; \mathcal{I}) \le \sum_{k=1}^K N_k D_k \le 2 H$. -/
theorem lemma_sf_serial {I : Instance} (hI : I.IsValid) :
    (∀ (k : ℕ) (hk : k < I.sortedFPhase1.length) (r : Fin I.n),
      r ∈ I.sortedFPhase1[k]'hk →
        I.sortedFSchedule.start r ≤ I.serialStartBound I.sortedFPhase1 k) ∧
    (I.sortedFSchedule.tel : ℝ) ≤
      (∑ k : Fin I.sortedFPhase1.length,
        (I.residualCardIn I.sortedFPhase1 k.1 : ℝ) *
          (I.batchMaxOutput (I.sortedFPhase1[k.1]'k.2) : ℝ)) ∧
    (∑ k : Fin I.sortedFPhase1.length,
      (I.residualCardIn I.sortedFPhase1 k.1 : ℝ) *
        (I.batchMaxOutput (I.sortedFPhase1[k.1]'k.2) : ℝ)) ≤
      2 * I.chargingH I.sortedFPhase1 := by
  simpa only [← I.sortedFSchedule_eq_phase2BatchSchedule] using
    lemma_sf_serial_of_decomp hI (I.sortedFPhase1_isPhase1Decomp hI)
      (fun _ h ↦ h) (fun hB _ hAB ↦ hB.subset hAB)

/-- Serial comparison lemma (`lemma:sf_serial`, `proof.tex:53-62`, `proofappend.tex:11-55`) for
static peak-sum `Sorted-F`: every request in $\mathcal{X}_k$ starts by $T_k = \sum_{h < k} D_h$,
and $\mathrm{TEL}(\textup{Sorted-F}_{\mathrm{static}}; \mathcal{I}) \le
\sum_{k=1}^K N_k D_k \le 2 H$. -/
theorem lemma_sf_serial_static {I : Instance} (hI : I.IsValid) :
    (∀ (k : ℕ) (hk : k < I.sortedFStaticPhase1.length) (r : Fin I.n),
      r ∈ I.sortedFStaticPhase1[k]'hk →
        I.sortedFStaticSchedule.start r ≤ I.serialStartBound I.sortedFStaticPhase1 k) ∧
    (I.sortedFStaticSchedule.tel : ℝ) ≤
      (∑ k : Fin I.sortedFStaticPhase1.length,
        (I.residualCardIn I.sortedFStaticPhase1 k.1 : ℝ) *
          (I.batchMaxOutput (I.sortedFStaticPhase1[k.1]'k.2) : ℝ)) ∧
    (∑ k : Fin I.sortedFStaticPhase1.length,
      (I.residualCardIn I.sortedFStaticPhase1 k.1 : ℝ) *
        (I.batchMaxOutput (I.sortedFStaticPhase1[k.1]'k.2) : ℝ)) ≤
      2 * I.chargingH I.sortedFStaticPhase1 := by
  simpa only [← I.sortedFStaticSchedule_eq_phase2BatchSchedule] using
    lemma_sf_serial_of_decomp hI (I.sortedFStaticPhase1_isPhase1Decomp hI)
      (fun _ h ↦ h.isBatchFeasible) (fun hB _ hAB ↦ hB.subset hAB)

end Papers.arxiv_2508_06133
