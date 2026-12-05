module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. Van Parys,
   "Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
   arXiv:2510.03072, https://arxiv.org/abs/2510.03072v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens and Bart P. G. Van Parys,
"Subgradient Methods for Nonsmooth Convex Functions with Adversarial Errors",
arXiv:2510.03072 (v1), https://arxiv.org/abs/2510.03072v1.
Original paper copyright (c) 2025 Martijn Gösgens, Bart P. G. Van Parys, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2510_03072/README.md for full attribution details.
-/
public import Papers.arxiv_2510_03072.ClassicalBounds

/-!
# Admissible Step-Size Schedules, Multiplier Equivalence, and Inner Bound

Admissibility predicate `StepSchedule.IsAdmissible`, admissible equivalence classes `ℋ(α)`,
multiplier characterization, counterexample to the missing initial step-size inequality, the
interpolating manifold of optimal noiseless schedules, and the key suboptimality inner-product bound
along adversarial subgradient trajectories.

## Main declarations

- `Papers.arxiv_2510_03072.StepSchedule.IsAdmissible`,
  `Papers.arxiv_2510_03072.admissibleSet`,
  `Papers.arxiv_2510_03072.admissibleClass`,
  `Papers.arxiv_2510_03072.isAdmissible_ofFin_iff_tailAvg_mono_and_init`,
  `Papers.arxiv_2510_03072.isAdmissible_ofFin_iff_suffixAvg_mono`,
  `Papers.arxiv_2510_03072.isAdmissible_iff_exists_nonneg_lambda`,
  `Papers.arxiv_2510_03072.isAdmissible_ofFin_iff_exists_nonneg_lambda`,
  `Papers.arxiv_2510_03072.not_exists_nonneg_lambda_of_tailAvg_mono_counterexample`,
  `Papers.arxiv_2510_03072.lastIterate_mem_admissibleClass`,
  `Papers.arxiv_2510_03072.nonempty_admissibleClass_iff`,
  `Papers.arxiv_2510_03072.classicalSchedule_mem_admissibleClass`,
  `Papers.arxiv_2510_03072.zamaniSchedule_mem_admissibleClass`,
  `Papers.arxiv_2510_03072.exists_ofFin_mem_admissibleClass_alphaNoiseless`,
  `Papers.arxiv_2510_03072.suboptimality_le_admissible_inner_bound`,
  `Papers.arxiv_2510_03072.suboptimality_minVal_le_admissible_inner_bound`.

## Source correspondence

Read against `nonsmooth.tex` (`arXiv:2510.03072v1`):
- Section 2.1;
- Appendix proof of the multiplier characterization.

## Formalization Notes

In Section 2.1 (`arXiv:2510.03072v1`), the prose defines $\mathcal{H}$ solely by monotonicity of
$k \mapsto \frac{1}{N - k} \sum_{j = k + 1}^N h_j$ for $k \in \{0, \dots, N - 1\}$, whereas the
appendix lemma characterizing $\mathcal{H}$ via nonnegative multipliers $\lambda'_0, \dots,
\lambda'_{N + 1} \ge 0$ additionally requires the initial step-size
bound $h_0 \le \frac{1}{N} \sum_{i = 1}^N h_i$ (equivalently monotonicity of
$m \mapsto \frac{1}{N + 1 - m} \sum_{j = m}^N h_j$ across $m \in \{0, \dots, N\}$). This is
witnessed on $N = 2$ and $h = (5, 1, 2)$ by
`not_exists_nonneg_lambda_of_tailAvg_mono_counterexample`, and `StepSchedule.IsAdmissible` adopts
the unified condition `avgWeight k.castSucc ≤ tailWeight k / (N - k)` equivalent to the multiplier
system.
-/

@[expose] public section

open Set BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2510_03072

/-- Unified admissibility predicate on `StepSchedule N`: validity together with
`w_k ≤ (∑_{j = k + 1}^N w_j) / (N - k)` for every `k ∈ Fin N`. -/
def StepSchedule.IsAdmissible {N : ℕ} (s : StepSchedule N) : Prop :=
  s.IsValid ∧ ∀ k : Fin N, s.avgWeight k.castSucc ≤ s.tailWeight k / (N - k.val : ℝ)

/-- Definitional unfolding of `StepSchedule.IsAdmissible`. -/
theorem StepSchedule.isAdmissible_def {N : ℕ} (s : StepSchedule N) :
    s.IsAdmissible =
      (s.IsValid ∧ ∀ k : Fin N, s.avgWeight k.castSucc ≤ s.tailWeight k / (N - k.val : ℝ)) := rfl

@[simp, grind =]
theorem StepSchedule.isAdmissible_iff {N : ℕ} {s : StepSchedule N} :
    s.IsAdmissible ↔
      s.IsValid ∧ ∀ k : Fin N, s.avgWeight k.castSucc ≤ s.tailWeight k / (N - k.val : ℝ) := Iff.rfl

/-- Set `ℋ` of all admissible horizon-`N` step-size schedules. -/
def admissibleSet (N : ℕ) : Set (StepSchedule N) := {s | s.IsAdmissible}

/-- Definitional unfolding of `admissibleSet`. -/
theorem admissibleSet_def (N : ℕ) : admissibleSet N = {s | s.IsAdmissible} := rfl

@[simp, grind =]
theorem mem_admissibleSet_iff {N : ℕ} {s : StepSchedule N} :
    s ∈ admissibleSet N ↔ s.IsAdmissible := Iff.rfl

/-- Equivalence class `ℋ(α)` of admissible step-size schedules inducing conic combination `α`. -/
def admissibleClass {N : ℕ} (α : Fin N → ℝ) : Set (StepSchedule N) :=
  {s | s.IsAdmissible ∧ s.conicComb = α}

/-- Definitional unfolding of `admissibleClass`. -/
theorem admissibleClass_def {N : ℕ} (α : Fin N → ℝ) :
    admissibleClass α = {s | s.IsAdmissible ∧ s.conicComb = α} := rfl

@[simp, grind =]
theorem mem_admissibleClass_iff {N : ℕ} {α : Fin N → ℝ} {s : StepSchedule N} :
    s ∈ admissibleClass α ↔ s.IsAdmissible ∧ s.conicComb = α := Iff.rfl

private lemma suffix_sum_split {N : ℕ} (w : Fin (N + 1) → ℝ) (m : Fin N) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ m.castSucc ≤ j), w j) =
      w m.castSucc + ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ m.castSucc < j), w j := by
  have hmem : m.castSucc ∉ Finset.univ.filter (fun j : Fin (N + 1) ↦ m.castSucc < j) := by simp
  have hins : Finset.univ.filter (fun j : Fin (N + 1) ↦ m.castSucc ≤ j) =
      insert m.castSucc (Finset.univ.filter (fun j : Fin (N + 1) ↦ m.castSucc < j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.lt_def, Fin.ext_iff]; omega
  rw [hins, Finset.sum_insert hmem]

private lemma filter_gt_eq_filter_ge_succ {N : ℕ} (m : Fin N) :
    Finset.univ.filter (fun j : Fin (N + 1) ↦ m.castSucc < j) =
      Finset.univ.filter (fun j : Fin (N + 1) ↦ m.succ ≤ j) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
    Fin.val_castSucc, Fin.val_succ]; omega

private lemma avg_step_iff {a t d : ℝ} (hd : 0 < d) :
    a ≤ t / d ↔ (a + t) / (d + 1) ≤ t / d := by
  have hd1 : 0 < d + 1 := by linarith
  rw [le_div_iff₀ hd, div_le_div_iff₀ hd1 hd]
  constructor <;> intro h <;> nlinarith

private lemma monotone_fin_iff_le_succ {M : ℕ} (u : Fin (M + 1) → ℝ) :
    Monotone u ↔ ∀ k : Fin M, u k.castSucc ≤ u k.succ := by
  refine ⟨fun hm k ↦ hm k.castSucc_le_succ, fun h i j hij ↦ ?_⟩
  have hnat : ∀ d : ℕ, ∀ a : ℕ, (ha : a + d < M + 1) →
      u ⟨a, by omega⟩ ≤ u ⟨a + d, ha⟩ := by
    intro d; induction d with
    | zero => intro a ha; simp
    | succ r ih => intro a ha; exact (ih a (by omega)).trans (h ⟨a + r, by omega⟩)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from hij)
  have hj_eq : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
  rw [hj_eq]; exact hnat d i.val (hd ▸ j.isLt)

/-- Suffix-average monotonicity characterization of admissibility for finite schedules `ofFin h`:
for `h ≥ 0` with `0 < ∑ i, h i`, `(ofFin h).IsAdmissible` iff
`m ↦ (∑_{j ≥ m} h_j) / (N + 1 - m)` is nondecreasing on `Fin (N + 1)`. -/
theorem isAdmissible_ofFin_iff_suffixAvg_mono {N : ℕ} {h : Fin (N + 1) → ℝ}
    (hh : ∀ i : Fin (N + 1), 0 ≤ h i) (hsum : 0 < ∑ i : Fin (N + 1), h i) :
    (StepSchedule.ofFin h).IsAdmissible ↔
      Monotone (fun m : Fin (N + 1) ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j), h j) /
          (N + 1 - m.val : ℝ)) := by
  rw [StepSchedule.isAdmissible_iff, and_iff_right (StepSchedule.isValid_ofFin_iff.mpr ⟨hh, hsum⟩),
    monotone_fin_iff_le_succ]
  refine forall_congr' fun k ↦ ?_
  set S : ℝ := ∑ i : Fin (N + 1), h i
  set T : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ k.castSucc < j), h j
  have hd : 0 < (N - k.val : ℝ) := by
    linarith [show (k.val : ℝ) < (N : ℝ) by exact_mod_cast k.isLt]
  rw [StepSchedule.avgWeight_ofFin, StepSchedule.tailWeight_def]
  simp_rw [StepSchedule.avgWeight_ofFin, ← Finset.sum_div]
  change h k.castSucc / S ≤ (T / S) / (N - k.val : ℝ) ↔ _
  rw [div_div, mul_comm S, ← div_div, div_le_div_iff_of_pos_right hsum, avg_step_iff hd]
  have hT_eq : h k.castSucc + T =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ k.castSucc ≤ j), h j :=
    (suffix_sum_split h k).symm
  have hT_ge : T = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ k.succ ≤ j), h j := by
    dsimp [T]; rw [filter_gt_eq_filter_ge_succ k]
  rw [hT_eq, hT_ge]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have hd1 : (N - k.val : ℝ) + 1 = (N + 1 - k.val : ℝ) := by ring
  have hd2 : (N - k.val : ℝ) = (N + 1 - (k.val + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hd1, hd2]

/-- Two-part characterization of `(ofFin h).IsAdmissible`: for `h ≥ 0` with `0 < ∑ i, h i`,
`(ofFin h).IsAdmissible` iff `k ↦ (∑_{j > k} h_j) / (N - k)` is nondecreasing on `Fin N` and
(whenever `1 ≤ N`) `h 0 ≤ (∑_{j ≥ 1} h_j) / N`. -/
theorem isAdmissible_ofFin_iff_tailAvg_mono_and_init {N : ℕ} {h : Fin (N + 1) → ℝ}
    (hh : ∀ i : Fin (N + 1), 0 ≤ h i) (hsum : 0 < ∑ i : Fin (N + 1), h i) :
    (StepSchedule.ofFin h).IsAdmissible ↔
      Monotone (fun k : Fin N ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ k.castSucc < j), h j) /
          (N - k.val : ℝ)) ∧
        (1 ≤ N →
          h 0 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ (0 : Fin (N + 1)) < j), h j) /
            (N : ℝ)) := by
  rw [isAdmissible_ofFin_iff_suffixAvg_mono hh hsum, monotone_fin_iff_le_succ]
  set u : Fin (N + 1) → ℝ := fun m ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j), h j) / (N + 1 - m.val : ℝ)
  set v : Fin N → ℝ := fun k ↦
    (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ k.castSucc < j), h j) / (N - k.val : ℝ)
  have huv : ∀ k : Fin N, v k = u k.succ := fun k ↦ by
    dsimp [u, v]
    rw [filter_gt_eq_filter_ge_succ k]
    simp only [Nat.cast_add, Nat.cast_one]
    congr 1; ring
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Subsingleton.monotone]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    have h0_iff : u (0 : Fin (M + 1)).castSucc ≤ u (0 : Fin (M + 1)).succ ↔
        h 0 ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 2)) < j), h j) /
          ((M + 1 : ℕ) : ℝ) := by
      dsimp [u]
      have hd : 0 < ((M + 1 : ℕ) : ℝ) := by positivity
      have h0c : (0 : Fin (M + 1)).castSucc = (0 : Fin (M + 2)) := rfl
      have h0_split : (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 2)) ≤ j),
          h j) = h 0 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 2)) < j), h j := by
        simpa [h0c] using suffix_sum_split h (0 : Fin (M + 1))
      have h1_eq : Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 1)).succ ≤ j) =
          Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 2)) < j) := by
        rw [← filter_gt_eq_filter_ge_succ (0 : Fin (M + 1)), h0c]
      change (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 2)) ≤ j), h j) /
          ((M + 1 : ℕ) + 1 - ((0 : Fin (M + 2)).val : ℝ)) ≤
        (∑ j ∈ Finset.univ.filter (fun j : Fin (M + 2) ↦ (0 : Fin (M + 1)).succ ≤ j), h j) /
          ((M + 1 : ℕ) + 1 - ((0 : Fin (M + 1)).succ.val : ℝ)) ↔ _
      rw [h0_split, h1_eq]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, zero_add, Nat.cast_add,
        Nat.cast_one]
      have hd3 : (M : ℝ) + 1 + 1 = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hd2 : (M : ℝ) + 1 + 1 - 1 = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hd2, hd3, ← avg_step_iff hd]; push_cast; rfl
    have htail_iff : Monotone v ↔ ∀ r : Fin M, u r.succ.castSucc ≤ u r.succ.succ := by
      rw [monotone_fin_iff_le_succ]
      refine forall_congr' fun r ↦ ?_
      rw [huv r.castSucc, huv r.succ, Fin.castSucc_succ]
    refine ⟨fun hall ↦ ⟨htail_iff.mpr fun r ↦ hall r.succ, fun _ ↦ h0_iff.mp (hall 0)⟩,
      fun ⟨htail, hinit⟩ k ↦ ?_⟩
    exact Fin.cases (h0_iff.mpr (hinit (by omega))) (htail_iff.mp htail) k

private lemma lambda_prefix_sum_iff {N : ℕ} (rhs : Fin N → ℝ) (lam : Fin (N + 2) → ℝ) :
    (∀ k : Fin N,
      (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
        (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i) = rhs k) ↔
      ∀ j : Fin N,
        (N - j.val : ℝ) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ j.val), lam i) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val), rhs k := by
  have hstep_sum : ∀ m : ℕ, (hm : m < N) →
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ m),
        ((N - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i)) =
        (N - m : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ m), lam i := by
    intro m; induction m with
    | zero =>
      intro hm
      have hf1 : Finset.univ.filter (fun k : Fin N ↦ k.val ≤ 0) = {⟨0, hm⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hf2 : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ 0) = {⟨0, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hf3 : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < 0) = ∅ := by simp
      rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton, hf3, Finset.sum_empty]
      simp
    | succ r ih =>
      intro hm
      have hsplitN : Finset.univ.filter (fun k : Fin N ↦ k.val ≤ r + 1) =
          insert ⟨r + 1, hm⟩ (Finset.univ.filter (fun k : Fin N ↦ k.val ≤ r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hsplitL : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ r + 1) =
          insert ⟨r + 1, by omega⟩ (Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hlt_eq : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < r + 1) =
          Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsplitN, Finset.sum_insert (by simp), ih (by omega), hsplitL, Finset.sum_insert (by simp),
        hlt_eq]
      push_cast; ring
  refine ⟨fun h j ↦ ?_, fun h k ↦ ?_⟩
  · rw [← hstep_sum j.val j.isLt]; exact Finset.sum_congr rfl fun k _ ↦ h k
  · rcases Nat.eq_zero_or_pos k.val with hk0 | hk_pos
    · have hj0 := h k
      have hf1 : Finset.univ.filter (fun k' : Fin N ↦ k'.val ≤ k.val) = {k} := by
        ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hf2 : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ k.val) =
          {⟨k.val, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hf3 : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val) = ∅ := by
        ext i; simp [hk0]
      rw [hf1, hf2, Finset.sum_singleton, Finset.sum_singleton] at hj0
      rw [hf3, Finset.sum_empty, sub_zero, hj0]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hj1 := h k; have hj0 := h ⟨r, by omega⟩
      rw [← hstep_sum k.val k.isLt] at hj1; rw [← hstep_sum r (by omega)] at hj0
      have hsplit1 : Finset.univ.filter (fun k' : Fin N ↦ k'.val ≤ k.val) =
          insert k (Finset.univ.filter (fun k' : Fin N ↦ k'.val ≤ r)) := by
        ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : k ∉ Finset.univ.filter (fun k' : Fin N ↦ k'.val ≤ r) := by simp [hr]
      rw [hsplit1, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, hj0] at hj1
      linarith

private lemma sum_rhs_avgWeight {N : ℕ} {s : StepSchedule N} (hs : s.IsValid) (j : Fin N) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val),
        (1 / (N + 1 : ℝ) - s.avgWeight k.castSucc)) =
      (N - j.val : ℝ) * (s.tailWeight j / (N - j.val : ℝ) - 1 / (N + 1 : ℝ)) := by
  have hd : (N - j.val : ℝ) ≠ 0 := by
    have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val)).card = j.val + 1 := by
    have hbij : (Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val)).card =
        (Finset.range (j.val + 1)).card := by
      refine Finset.card_bij (fun k _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro k hk; have hle := (Finset.mem_filter.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      · intro m hm; have hlt := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hpart : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val),
      s.avgWeight k.castSucc) + s.tailWeight j = 1 := by
    rw [StepSchedule.tailWeight_def, ← s.sum_avgWeight hs]
    have hrew : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val),
          s.avgWeight k.castSucc) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i ≤ j.castSucc), s.avgWeight i := by
      refine Finset.sum_bij (fun k _ ↦ k.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) ?_
        (fun _ _ ↦ rfl)
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro i hi
        have hii : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_filter.mp hi).2
        have hjlt : j.val < N := j.isLt
        exact ⟨⟨i.val, Nat.lt_of_le_of_lt hii hjlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii⟩, Fin.ext rfl⟩
    rw [hrew, ← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        le_or_gt]
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; exact not_lt_of_ge h1 h2
  rw [hcard, nsmul_eq_mul]
  have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val ≤ j.val), s.avgWeight k.castSucc =
      1 - s.tailWeight j := by linarith
  rw [h1]
  have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hd, hN1]; push_cast; ring

/-- **Unified Admissibility Multiplier Lemma**: for any valid schedule `s : StepSchedule N`,
`s.IsAdmissible` iff there exist nonnegative multipliers `λ_0, ..., λ_{N+1} ≥ 0` satisfying
`(N - k) λ_k - ∑_{i < k} λ_i = 1 / (N + 1) - w_k` for all `k ∈ Fin N`. -/
theorem isAdmissible_iff_exists_nonneg_lambda {N : ℕ} {s : StepSchedule N} (hs : s.IsValid) :
    s.IsAdmissible ↔
      ∃ lam : Fin (N + 2) → ℝ, (∀ i : Fin (N + 2), 0 ≤ lam i) ∧
        ∀ k : Fin N,
          (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
            (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i) =
            1 / (N + 1 : ℝ) - s.avgWeight k.castSucc := by
  set pref : Fin N → ℝ := fun j ↦ s.tailWeight j / (N - j.val : ℝ) - 1 / (N + 1 : ℝ)
  have heq_sys : ∀ lam : Fin (N + 2) → ℝ,
      (∀ k : Fin N,
        (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i) =
          1 / (N + 1 : ℝ) - s.avgWeight k.castSucc) ↔
        ∀ j : Fin N,
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ j.val), lam i) = pref j := by
    intro lam; rw [lambda_prefix_sum_iff]
    refine forall_congr' fun j ↦ ?_
    rw [sum_rhs_avgWeight hs j]
    have hd : (N - j.val : ℝ) ≠ 0 := by
      have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
      linarith
    exact mul_right_inj' hd
  have hstep_pref : ∀ k : Fin N,
      s.avgWeight k.castSucc ≤ s.tailWeight k / (N - k.val : ℝ) ↔
        (if hk0 : k.val = 0 then (0 : ℝ) else pref ⟨k.val - 1, by omega⟩) ≤ pref k := by
    intro k
    have hd : 0 < (N - k.val : ℝ) := by
      have : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast k.isLt
      linarith
    split_ifs with hk0
    · have htot : s.avgWeight k.castSucc + s.tailWeight k = 1 := by
        have h := sum_rhs_avgWeight hs k
        have hf1 : Finset.univ.filter (fun k' : Fin N ↦ k'.val ≤ k.val) = {k} := by
          ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hf1, Finset.sum_singleton, hk0, Nat.cast_zero, sub_zero] at h
        have hN_ne : (N : ℝ) ≠ 0 := by
          have : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          exact this.ne'
        have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hN_ne, hN1] at h
        have h2 : (1 - (N + 1 : ℝ) * s.avgWeight k.castSucc) -
            ((N + 1 : ℝ) * s.tailWeight k - N) = 0 := by linarith
        nlinarith
      rw [avg_step_iff hd, htot]
      dsimp [pref]; rw [hk0, Nat.cast_zero, sub_zero]
      have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
      have h1 : 1 / ((N : ℝ) + 1) = 1 / (N + 1 : ℝ) := rfl
      constructor <;> intro h
      · linarith
      · linarith
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hk1 : k.val - 1 = r := by omega
      have hsub1 : (⟨k.val - 1, by omega⟩ : Fin N) = ⟨r, by omega⟩ := Fin.ext hk1
      have htail_split : s.tailWeight ⟨r, by omega⟩ =
          s.avgWeight k.castSucc + s.tailWeight k := by
        rw [StepSchedule.tailWeight_def, StepSchedule.tailWeight_def,
          filter_gt_eq_filter_ge_succ ⟨r, by omega⟩]
        have hsucc_eq : (⟨r, by omega⟩ : Fin N).succ = k.castSucc := Fin.ext (by simp [hr])
        rw [hsucc_eq, suffix_sum_split s.avgWeight k]
      dsimp [pref]
      rw [hsub1, htail_split]
      have hcast_k : (⟨k.val - 1, by omega⟩ : Fin N).val = r := hk1
      have hdr2 : (N - (r : ℝ)) = (N - k.val : ℝ) + 1 := by rw [hr]; push_cast; ring
      have hdr1 : (N - (k.val - 1 : ℕ) : ℝ) = (N - k.val : ℝ) + 1 := by
        rw [hk1]; exact hdr2
      change s.avgWeight k.castSucc ≤ s.tailWeight k / (N - k.val : ℝ) ↔
        (s.avgWeight k.castSucc + s.tailWeight k) / (N - (k.val - 1 : ℕ) : ℝ) - 1 / (N + 1 : ℝ) ≤
          s.tailWeight k / (N - k.val : ℝ) - 1 / (N + 1 : ℝ)
      rw [hdr1, sub_le_sub_iff_right, ← avg_step_iff hd]
  refine ⟨fun hadm ↦ ?_, fun ⟨lam, hlam_nn, hlam_eq⟩ ↦ ?_⟩
  · let lam : Fin (N + 2) → ℝ := fun i ↦
      if hi : i.val < N then
        pref ⟨i.val, hi⟩ - (if hi0 : i.val = 0 then 0 else pref ⟨i.val - 1, by omega⟩)
      else 0
    refine ⟨lam, fun i ↦ ?_, (heq_sys lam).mpr fun j ↦ ?_⟩
    · dsimp [lam]; split_ifs with hi hi0
      · have h := (hstep_pref ⟨i.val, hi⟩).mp (hadm.2 ⟨i.val, hi⟩)
        split_ifs at h with hz
        · exact sub_nonneg.mpr h
        · exact False.elim (hz hi0)
      · have h := (hstep_pref ⟨i.val, hi⟩).mp (hadm.2 ⟨i.val, hi⟩)
        split_ifs at h with hz
        · exact False.elim (hi0 hz)
        · exact sub_nonneg.mpr h
      · exact le_rfl
    · have htel_lam : ∀ m : ℕ, (hm : m < N) →
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ m), lam i) =
            pref ⟨m, hm⟩ := by
        intro m; induction m with
        | zero =>
          intro hm
          have hf : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ 0) =
              {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hf, Finset.sum_singleton]
          have hlam0 : lam ⟨0, by omega⟩ = pref ⟨0, hm⟩ := by
            dsimp [lam]
            have h1 : (⟨0, by omega⟩ : Fin (N + 2)).val < N := hm
            simp only [h1, ↓reduceDIte, sub_zero]
          rw [hlam0]
        | succ r ih =>
          intro hm
          have hsplit : Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ r + 1) =
              insert ⟨r + 1, by omega⟩
                (Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ r)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
          have hlam_s : lam ⟨r + 1, by omega⟩ = pref ⟨r + 1, hm⟩ - pref ⟨r, by omega⟩ := by
            dsimp [lam]
            have h1 : (⟨r + 1, by omega⟩ : Fin (N + 2)).val < N := hm
            simp only [h1, ↓reduceDIte]
          rw [hlam_s]; ring
      exact htel_lam j.val j.isLt
  · have hpref := (heq_sys lam).mp hlam_eq
    refine ⟨hs, fun k ↦ (hstep_pref k).mpr ?_⟩
    split_ifs with hk0
    · rw [← hpref k]; exact Finset.sum_nonneg fun i _ ↦ hlam_nn i
    · rw [← hpref ⟨k.val - 1, by omega⟩, ← hpref k]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ hlam_nn i
      intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- **Finite-Schedule Admissibility Multiplier Lemma**: for `h : Fin (N + 1) → ℝ` with `h ≥ 0` and
`0 < ∑ i, h i`, `(StepSchedule.ofFin h).IsAdmissible` iff there exist `λ_0, ..., λ_{N+1} ≥ 0`
satisfying `(N - k) λ_k - ∑_{i < k} λ_i = 1 / (N + 1) - h_k / ∑ i, h_i` for all `k ∈ Fin N`. -/
theorem isAdmissible_ofFin_iff_exists_nonneg_lambda {N : ℕ} {h : Fin (N + 1) → ℝ}
    (hh : ∀ i : Fin (N + 1), 0 ≤ h i) (hsum : 0 < ∑ i : Fin (N + 1), h i) :
    (StepSchedule.ofFin h).IsAdmissible ↔
      ∃ lam : Fin (N + 2) → ℝ, (∀ i : Fin (N + 2), 0 ≤ lam i) ∧
        ∀ k : Fin N,
          (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
            (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i) =
            1 / (N + 1 : ℝ) - h k.castSucc / ∑ i : Fin (N + 1), h i := by
  rw [isAdmissible_iff_exists_nonneg_lambda (StepSchedule.isValid_ofFin_iff.mpr ⟨hh, hsum⟩)]
  simp_rw [StepSchedule.avgWeight_ofFin]

/-- **Counterexample for missing initial step-size inequality on `N = 2`**:
`h = ![5, 1, 2] : Fin 3 → ℝ` has strictly positive entries and nondecreasing tail averages
`k ↦ (∑_{j > k} h_j) / (2 - k)` on `Fin 2`, yet admits no nonnegative multiplier
solution `lam : Fin 4 → ℝ` to the admissibility system. -/
theorem not_exists_nonneg_lambda_of_tailAvg_mono_counterexample :
    let h : Fin 3 → ℝ := ![5, 1, 2]
    (∀ i : Fin 3, 0 < h i) ∧
      Monotone (fun k : Fin 2 ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ k.castSucc < j), h j) /
          (2 - k.val : ℝ)) ∧
      ¬ ∃ lam : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ lam i) ∧
        ∀ k : Fin 2,
          (2 - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
            (∑ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.val < k.val), lam i) =
            1 / 3 - h k.castSucc / ∑ i : Fin 3, h i := by
  dsimp only
  let h : Fin 3 → ℝ := ![5, 1, 2]
  have hpos : ∀ i : Fin 3, 0 < h i := fun i ↦ by fin_cases i <;> simp [h]
  have hsum_eq : ∑ i : Fin 3, h i = 8 := by rw [Fin.sum_univ_three]; simp [h]; norm_num
  have hmono : Monotone (fun k : Fin 2 ↦
      (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ k.castSucc < j), h j) / (2 - k.val : ℝ)) := by
    rw [monotone_fin_iff_le_succ]
    intro k; fin_cases k
    have hf0 : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 2).castSucc < j) = {1, 2} := by
      ext j; fin_cases j <;> decide
    have hf1 : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 1).succ.castSucc < j) = {2} := by
      ext j; fin_cases j <;> decide
    change (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 2).castSucc < j), h j) /
        (2 - (0 : Fin 2).val : ℝ) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 1).succ.castSucc < j), h j) /
        (2 - (0 : Fin 1).succ.val : ℝ)
    rw [hf0, hf1]; simp [h]; norm_num
  refine ⟨hpos, hmono, ?_⟩
  rintro ⟨lam, hlam_nn, hlam_eq⟩
  have hk0 := hlam_eq 0
  have hf_emp : Finset.univ.filter (fun i : Fin 4 ↦ i.val < (0 : Fin 2).val) = ∅ := by simp
  rw [hf_emp, Finset.sum_empty, sub_zero] at hk0
  have hsum_raw : ∑ i : Fin 3, ![5, 1, 2] i = (8 : ℝ) := hsum_eq
  rw [hsum_raw] at hk0
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.castSucc_zero,
    Matrix.cons_val_zero] at hk0
  have hlam0 := hlam_nn 0
  change (2 : ℝ) * lam ⟨0, by omega⟩ = 1 / 3 - 5 / 8 at hk0
  have hlam0' : 0 ≤ lam ⟨0, by omega⟩ := hlam_nn ⟨0, by omega⟩
  linarith

/-- Every nonnegative profile `α : Fin N → ℝ` is realized by `StepSchedule.lastIterate α ∈ ℋ(α)`. -/
theorem lastIterate_mem_admissibleClass {N : ℕ} {α : Fin N → ℝ} (hα : ∀ k : Fin N, 0 ≤ α k) :
    StepSchedule.lastIterate α ∈ admissibleClass α := by
  rw [mem_admissibleClass_iff, StepSchedule.isAdmissible_iff]
  refine ⟨⟨StepSchedule.isValid_lastIterate_iff.mpr hα, fun k ↦ ?_⟩, ?_⟩
  · rw [StepSchedule.avgWeight_lastIterate, StepSchedule.tailWeight_lastIterate]
    simp only [k.castSucc_lt_last.ne, ↓reduceIte]
    have hd : 0 ≤ (N - k.val : ℝ) := by
      linarith [show (k.val : ℝ) ≤ (N : ℝ) by exact_mod_cast k.isLt.le]
    positivity
  · ext k; simp

/-- Nonemptiness of `admissibleClass α` is equivalent to componentwise nonnegativity `α ≥ 0`. -/
theorem nonempty_admissibleClass_iff {N : ℕ} {α : Fin N → ℝ} :
    (admissibleClass α).Nonempty ↔ ∀ k : Fin N, 0 ≤ α k :=
  ⟨fun ⟨_s, hs⟩ k ↦ hs.2 ▸ StepSchedule.conicComb_nonneg hs.1.1 k,
    fun hα ↦ ⟨StepSchedule.lastIterate α, lastIterate_mem_admissibleClass hα⟩⟩

/-- For `0 < R` and `0 < L`, `classicalSchedule N R L` belongs to
`admissibleClass (alphaNoiseless R L N)`. -/
theorem classicalSchedule_mem_admissibleClass {N : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    classicalSchedule N R L ∈ admissibleClass (alphaNoiseless R L N) := by
  rw [mem_admissibleClass_iff, conicComb_classicalSchedule_eq_alphaNoiseless hL,
    and_iff_left rfl, classicalSchedule_def]
  set η : ℝ := R / (L * Real.sqrt (N + 1))
  have hη : 0 < η := div_pos hR (by positivity)
  have hh : ∀ i : Fin (N + 1), 0 ≤ classicalStepVec N R L i := fun _ ↦ hη.le
  have hsum : 0 < ∑ i : Fin (N + 1), classicalStepVec N R L i := by
    simp only [classicalStepVec_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; positivity
  rw [isAdmissible_ofFin_iff_suffixAvg_mono hh hsum]
  have hconst : ∀ m : Fin (N + 1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j), classicalStepVec N R L j) /
        (N + 1 - m.val : ℝ) = η := fun m ↦ by
    have hcard : ((Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j)).card : ℝ) =
        (N + 1 - m.val : ℝ) := by
      have hbij : (Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j)).card =
          (Finset.Ico m.val (N + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · intro j hj; exact Finset.mem_Ico.mpr ⟨Fin.le_def.mp (Finset.mem_filter.mp hj).2, j.isLt⟩
        · intro r hr; exact ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Finset.mem_Ico.mp hr).1⟩, rfl⟩
      rw [hbij, Nat.card_Ico, Nat.cast_sub m.isLt.le, Nat.cast_add, Nat.cast_one]
    simp only [classicalStepVec_apply, Finset.sum_const, nsmul_eq_mul, hcard]
    have hd : 0 < (N + 1 - m.val : ℝ) := by
      linarith [show (m.val : ℝ) < (N : ℝ) + 1 by exact_mod_cast m.isLt]
    exact mul_div_cancel_left₀ η hd.ne'
  simp_rw [hconst]; exact monotone_const

/-- For `0 ≤ R` and `0 < L`, `zamaniSchedule R L N` belongs to
`admissibleClass (alphaNoiseless R L N)`. -/
theorem zamaniSchedule_mem_admissibleClass {N : ℕ} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) :
    zamaniSchedule R L N ∈ admissibleClass (alphaNoiseless R L N) := by
  rw [zamaniSchedule_def]
  refine lastIterate_mem_admissibleClass fun k ↦ ?_
  rw [alphaNoiseless_apply]
  exact div_nonneg (mul_nonneg hR (sub_nonneg.mpr (by exact_mod_cast k.isLt.le))) (by positivity)

private noncomputable def backwardZ {N : ℕ} (α : Fin N → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => t
  | m + 1 =>
    let zPrev := backwardZ α t m
    if hm : N - 1 - m < N ∧ m < N then zPrev + α ⟨N - 1 - m, hm.1⟩ / zPrev else zPrev

private lemma backwardZ_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ k : Fin N, 0 ≤ α k) {t : ℝ}
    (ht : 0 < t) : ∀ m : ℕ, t ≤ backwardZ α t m ∧ 0 < backwardZ α t m := fun m ↦ by
  induction m with
  | zero => exact ⟨le_rfl, ht⟩
  | succ r ih =>
    dsimp [backwardZ]; split_ifs with hm
    · have hnn : 0 ≤ α ⟨N - 1 - r, hm.1⟩ / backwardZ α t r := div_nonneg (hα _) ih.2.le
      exact ⟨ih.1.trans (le_add_of_nonneg_right hnn), lt_add_of_lt_of_nonneg ih.2 hnn⟩
    · exact ih

private lemma continuousOn_backwardZ {N : ℕ} {α : Fin N → ℝ} (hα : ∀ k : Fin N, 0 ≤ α k)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∀ m : ℕ, ContinuousOn (fun t ↦ backwardZ α t m) (Set.Ici t₀) := fun m ↦ by
  induction m with
  | zero => exact continuousOn_id
  | succ r ih =>
    have hne : ∀ t ∈ Set.Ici t₀, backwardZ α t r ≠ 0 :=
      fun t ht ↦ (backwardZ_pos hα (ht₀.trans_le ht) r).2.ne'
    dsimp [backwardZ]; split_ifs with hm
    · exact ih.add (continuousOn_const.div ih hne)
    · exact ih

/-- **Interpolating Manifold of Optimal Noiseless Schedules**: for `0 < R`, `0 < L`, and
any terminal weight `hN ≥ R / (L √(N + 1))`, there exists a finite schedule `h : Fin (N + 1) → ℝ`
with `h (Fin.last N) = hN` such that
`StepSchedule.ofFin h ∈ admissibleClass (alphaNoiseless R L N)`. -/
theorem exists_ofFin_mem_admissibleClass_alphaNoiseless {N : ℕ} {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) {hN : ℝ} (hhN : R / (L * Real.sqrt (N + 1)) ≤ hN) :
    ∃ h : Fin (N + 1) → ℝ,
      h (Fin.last N) = hN ∧ StepSchedule.ofFin h ∈ admissibleClass (alphaNoiseless R L N) := by
  set α : Fin N → ℝ := alphaNoiseless R L N
  have hα_nn : ∀ k : Fin N, 0 ≤ α k := fun k ↦ by
    change 0 ≤ alphaNoiseless R L N k
    rw [alphaNoiseless_apply]
    exact div_nonneg (mul_nonneg hR.le (sub_nonneg.mpr (by exact_mod_cast k.isLt.le)))
      (by positivity)
  set M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  set c : ℝ := Real.sqrt (R / L) / (Real.sqrt M * Real.sqrt (Real.sqrt M))
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = R / (L * M * Real.sqrt M) := by
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (div_pos hR hL).le, Real.sq_sqrt hM.le, Real.sq_sqrt hsM.le]
    field_simp [hL.ne', hM.ne', hsM.ne']
  have hα_eq_c : ∀ k : Fin N, α k = (N - k.val : ℝ) * c ^ 2 := fun k ↦ by
    rw [hc_sq]; change alphaNoiseless R L N k = (N - k.val : ℝ) * (R / (L * M * Real.sqrt M))
    rw [alphaNoiseless_apply]; dsimp [M]
    have hpow3 : Real.sqrt ((N : ℝ) + 1) ^ 3 = ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) := by
      rw [pow_succ, Real.sq_sqrt hM.le]
    rw [hpow3]; field_simp [hL.ne', hM.ne', hsM.ne']
  have hz_at_c : ∀ m ≤ N, backwardZ α c m = ((m : ℝ) + 1) * c := fun m hm ↦ by
    induction m with
    | zero => simp [backwardZ]
    | succ r ih =>
      have hm_cond : N - 1 - r < N ∧ r < N := ⟨by omega, Nat.lt_of_succ_le hm⟩
      dsimp [backwardZ]
      split_ifs
      rw [ih (by omega), hα_eq_c ⟨N - 1 - r, hm_cond.1⟩]
      have hnat : N - (N - 1 - r) = r + 1 := by omega
      have hcast : (N - (N - 1 - r : ℕ) : ℝ) = (r : ℝ) + 1 := by
        have : (N : ℝ) - ((N - 1 - r : ℕ) : ℝ) = ((N - (N - 1 - r) : ℕ) : ℝ) :=
          (Nat.cast_sub (by omega : N - 1 - r ≤ N)).symm
        rw [this, hnat]; push_cast; ring
      rw [hcast]
      have hden : ((r : ℝ) + 1) * c ≠ 0 := by positivity
      field_simp [hden, hc_pos.ne']; push_cast; ring
  set F : ℝ → ℝ := fun t ↦ backwardZ α t N * t
  have hF_c : F c = R / (L * Real.sqrt (N + 1)) := by
    dsimp [F]; rw [hz_at_c N le_rfl]
    change M * c * c = R / (L * Real.sqrt M)
    rw [show M * c * c = M * c ^ 2 by ring, hc_sq]
    field_simp [hL.ne', hM.ne', hsM.ne']
  set b : ℝ := max c (Real.sqrt hN)
  have hcb : c ≤ b := le_max_left _ _
  have hcont_F : ContinuousOn F (Set.Icc c b) := by
    refine ContinuousOn.mul ?_ continuousOn_id
    exact (continuousOn_backwardZ hα_nn hc_pos N).mono fun z hz ↦ hz.1
  have hF_b : hN ≤ F b := by
    dsimp [F]
    have hzb : b ≤ backwardZ α b N := (backwardZ_pos hα_nn (hc_pos.trans_le hcb) N).1
    have hsq_b : hN ≤ b ^ 2 := by
      have hnh : 0 ≤ hN := (div_nonneg hR.le (by positivity)).trans hhN
      calc hN = Real.sqrt hN ^ 2 := (Real.sq_sqrt hnh).symm
        _ ≤ b ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg hN]) (le_max_right _ _)
    nlinarith
  obtain ⟨t, ⟨ht_ge_c, _⟩, hFt⟩ := intermediate_value_Icc hcb hcont_F ⟨by rwa [hF_c], hF_b⟩
  have ht_pos : 0 < t := hc_pos.trans_le ht_ge_c
  let zSeq : Fin (N + 1) → ℝ := fun m ↦ backwardZ α t (N - m.val)
  have hz_step : ∀ k : Fin N, zSeq k.castSucc = zSeq k.succ + α k / zSeq k.succ := fun k ↦ by
    dsimp [zSeq]
    rw [show N - k.val = (N - (k.val + 1)) + 1 by omega]
    dsimp [backwardZ]
    have hm_cond : N - 1 - (N - (k.val + 1)) < N ∧ N - (k.val + 1) < N := ⟨by omega, by omega⟩
    split_ifs
    rw [show (⟨N - 1 - (N - (k.val + 1)), hm_cond.1⟩ : Fin N) = k from Fin.ext (by simp; omega)]
  have hz_pos : ∀ m : Fin (N + 1), 0 < zSeq m :=
    fun m ↦ (backwardZ_pos hα_nn ht_pos (N - m.val)).2
  have hz_lower : ∀ m : Fin (N + 1), ((N - m.val : ℝ) + 1) * c ≤ zSeq m := fun m ↦ by
    suffices ∀ r ≤ N, ((r : ℝ) + 1) * c ≤ backwardZ α t r by
      have h := this (N - m.val) (Nat.sub_le N m.val)
      have hcast : ((N - m.val : ℕ) : ℝ) = (N - m.val : ℝ) := Nat.cast_sub (by omega : m.val ≤ N)
      rwa [hcast] at h
    intro r hr; induction r with
    | zero => simpa [backwardZ] using ht_ge_c
    | succ q ih =>
      have hm_cond : N - 1 - q < N ∧ q < N := ⟨by omega, Nat.lt_of_succ_le hr⟩
      dsimp [backwardZ]
      split_ifs
      rw [hα_eq_c ⟨N - 1 - q, hm_cond.1⟩]
      have hnat : N - (N - 1 - q) = q + 1 := by omega
      have hcast : (N - (N - 1 - q : ℕ) : ℝ) = (q : ℝ) + 1 := by
        have : (N : ℝ) - ((N - 1 - q : ℕ) : ℝ) = ((N - (N - 1 - q) : ℕ) : ℝ) :=
          (Nat.cast_sub (by omega : N - 1 - q ≤ N)).symm
        rw [this, hnat]; push_cast; ring
      rw [hcast]
      set uq : ℝ := backwardZ α t q; set aq : ℝ := ((q : ℝ) + 1) * c
      have haq_pos : 0 < aq := by positivity
      have huq_ge : aq ≤ uq := ih (by omega)
      have huq_pos : 0 < uq := haq_pos.trans_le huq_ge
      have hprod_ge : ((q : ℝ) + 1) * c ^ 2 ≤ aq * uq := by
        have h1 : ((q : ℝ) + 1) * c ^ 2 ≤ aq ^ 2 := by
          rw [show aq ^ 2 = ((q : ℝ) + 1) ^ 2 * c ^ 2 by dsimp [aq]; ring]
          have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 :=
            le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) q)
          have hq_nn : (0 : ℝ) ≤ (q : ℝ) + 1 := le_trans zero_le_one hq1
          have hq2 : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ 2 := by
            rw [sq ((q : ℝ) + 1)]
            exact le_mul_of_one_le_left hq_nn hq1
          exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg c)
        have h2 : aq ^ 2 ≤ aq * uq := by
          rw [show aq ^ 2 = aq * aq from sq (aq : ℝ)]
          exact mul_le_mul_of_nonneg_left huq_ge haq_pos.le
        exact h1.trans h2
      have hdiff : (uq + ((q : ℝ) + 1) * c ^ 2 / uq) - (aq + ((q : ℝ) + 1) * c ^ 2 / aq) =
          (uq - aq) * (aq * uq - ((q : ℝ) + 1) * c ^ 2) / (aq * uq) := by
        field_simp [haq_pos.ne', huq_pos.ne']; ring
      have hnonneg : 0 ≤ (uq + ((q : ℝ) + 1) * c ^ 2 / uq) -
          (aq + ((q : ℝ) + 1) * c ^ 2 / aq) := by
        rw [hdiff]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr huq_ge)
          (sub_nonneg.mpr hprod_ge)) (by positivity)
      have haq_eval : aq + ((q : ℝ) + 1) * c ^ 2 / aq = (((q + 1 : ℕ) : ℝ) + 1) * c := by
        dsimp [aq]; field_simp [hc_pos.ne']; push_cast; ring
      linarith
  set z₀ : ℝ := zSeq 0
  have hz0_pos : 0 < z₀ := hz_pos 0
  let h : Fin (N + 1) → ℝ := fun m ↦
    if hm : m.val < N then z₀ * (zSeq ⟨m.val, by omega⟩ - zSeq ⟨m.val + 1, by omega⟩)
    else z₀ * zSeq (Fin.last N)
  have hh_last : h (Fin.last N) = hN := by
    dsimp [h, z₀, zSeq]
    split_ifs with hm
    · exact False.elim (Nat.lt_irrefl N hm)
    · simpa [F, backwardZ] using hFt
  have hh_cast : ∀ k : Fin N, h k.castSucc = z₀ * (zSeq k.castSucc - zSeq k.succ) := fun k ↦ by
    dsimp [h]; split_ifs with hm
    · rfl
    · exact False.elim (hm k.isLt)
  have htail_h : ∀ m : Fin (N + 1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j), h j) = z₀ * zSeq m := by
    intro m
    suffices ∀ r : ℕ, (hr : r ≤ N) →
        (∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ N - r ≤ j.val), h j) =
          z₀ * zSeq ⟨N - r, by omega⟩ by
      have hsub : N - (N - m.val) = m.val := by omega
      have hfilt : Finset.univ.filter (fun j : Fin (N + 1) ↦ m ≤ j) =
          Finset.univ.filter (fun j : Fin (N + 1) ↦ N - (N - m.val) ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hsub]
      rw [hfilt, this (N - m.val) (Nat.sub_le N m.val)]
      congr 2; exact Fin.ext hsub
    intro r; induction r with
    | zero =>
      intro _
      have hf : Finset.univ.filter (fun j : Fin (N + 1) ↦ N - 0 ≤ j.val) = {Fin.last N} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_last]; omega
      rw [hf, Finset.sum_singleton]; dsimp [h]; simp [Fin.last]
    | succ q ih =>
      intro hr
      set k : Fin N := ⟨N - (q + 1), by omega⟩
      have hfilt_eq : Finset.univ.filter (fun j : Fin (N + 1) ↦ N - (q + 1) ≤ j.val) =
          Finset.univ.filter (fun j : Fin (N + 1) ↦ k.castSucc ≤ j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_castSucc, k]
      have hfilt_gt : Finset.univ.filter (fun j : Fin (N + 1) ↦ k.castSucc < j) =
          Finset.univ.filter (fun j : Fin (N + 1) ↦ N - q ≤ j.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc, k]; omega
      have hsucc : k.succ = ⟨N - q, by omega⟩ := Fin.ext (by simp [k]; omega)
      have hk_eq : (⟨N - (q + 1), by omega⟩ : Fin (N + 1)) = k.castSucc := Fin.ext rfl
      rw [hfilt_eq, suffix_sum_split h k, hfilt_gt, ih (by omega), hh_cast k, hsucc, hk_eq]
      ring
  have hh_nonneg : ∀ m : Fin (N + 1), 0 ≤ h m :=
    Fin.lastCases (hh_last ▸ (div_nonneg hR.le (by positivity)).trans hhN) fun k ↦ by
      rw [hh_cast k, show zSeq k.castSucc - zSeq k.succ = α k / zSeq k.succ by linarith [hz_step k]]
      exact mul_nonneg hz0_pos.le (div_nonneg (hα_nn k) (hz_pos k.succ).le)
  have hsum_h : ∑ i : Fin (N + 1), h i = z₀ ^ 2 := by
    have h0 := htail_h 0
    have huniv : Finset.univ.filter (fun j : Fin (N + 1) ↦ (0 : Fin (N + 1)) ≤ j) =
        Finset.univ := by ext j; simp
    rw [huniv] at h0; rw [h0]; ring
  have hsum_pos : 0 < ∑ i : Fin (N + 1), h i := hsum_h ▸ sq_pos_of_pos hz0_pos
  have hconic : (StepSchedule.ofFin h).conicComb = α := by
    ext k
    rw [StepSchedule.conicComb_ofFin, filter_gt_eq_filter_ge_succ k, htail_h k.succ, hsum_h,
      hh_cast k, show zSeq k.castSucc - zSeq k.succ = α k / zSeq k.succ by linarith [hz_step k]]
    field_simp [hz0_pos.ne', (hz_pos k.succ).ne']
  have hadm : (StepSchedule.ofFin h).IsAdmissible := by
    rw [StepSchedule.isAdmissible_iff,
      and_iff_right (StepSchedule.isValid_ofFin_iff.mpr ⟨hh_nonneg, hsum_pos⟩)]
    intro k
    rw [StepSchedule.avgWeight_ofFin, StepSchedule.tailWeight_def]
    simp_rw [StepSchedule.avgWeight_ofFin, ← Finset.sum_div]
    rw [filter_gt_eq_filter_ge_succ k, htail_h k.succ, hsum_h, hh_cast k,
      show zSeq k.castSucc - zSeq k.succ = α k / zSeq k.succ by linarith [hz_step k]]
    have hd : 0 < (N - k.val : ℝ) := by
      linarith [show (k.val : ℝ) < (N : ℝ) by exact_mod_cast k.isLt]
    have hz_succ_ge : (N - k.val : ℝ) * c ≤ zSeq k.succ := by
      have h := hz_lower k.succ
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h
      linarith
    have hkey : (N - k.val : ℝ) * α k ≤ zSeq k.succ ^ 2 := by
      rw [hα_eq_c k, show (N - k.val : ℝ) * ((N - k.val : ℝ) * c ^ 2) =
        ((N - k.val : ℝ) * c) ^ 2 by ring]
      exact sq_le_sq' (by linarith [hz_pos k.succ, mul_pos hd hc_pos]) hz_succ_ge
    rw [div_div, div_le_div_iff₀ (sq_pos_of_pos hz0_pos) (mul_pos (sq_pos_of_pos hz0_pos) hd)]
    have hzk : 0 < zSeq k.succ := hz_pos k.succ
    have hsimp1 : z₀ * (α k / zSeq k.succ) * (z₀ ^ 2 * (N - k.val : ℝ)) =
        z₀ ^ 3 * ((N - k.val : ℝ) * α k) / zSeq k.succ := by field_simp [hzk.ne']
    have hsimp2 : z₀ * zSeq k.succ * z₀ ^ 2 = z₀ ^ 3 * zSeq k.succ ^ 2 / zSeq k.succ := by
      field_simp [hzk.ne']
    rw [hsimp1, hsimp2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (by positivity)) hzk.le
  exact ⟨h, hh_last, hadm, hconic⟩

section AdmissibleInnerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Admissible Suboptimality Inner-Product Bound**: along any adversarial subgradient trajectory
`IsAdversarialSubgradTraj f s x₀ x g e` generated by `s ∈ admissibleClass α`, and for any
reference point `xStar : E`, `f(x_{N+1}) - f(xStar)` is bounded above by
`∑_{k=0}^N (1/(N+1)) ⟪g_k, x₀ - xStar⟫ - ∑_{k=0}^N ∑_{j<k} (α_j/(N-j)) ⟪g_k, g_j + e_j⟫`. -/
theorem suboptimality_le_admissible_inner_bound {N : ℕ} {α : Fin N → ℝ} {s : StepSchedule N}
    (hs : s ∈ admissibleClass α) {f : E → ℝ} {x₀ xStar : E} {x g : Fin (N + 2) → E}
    {e : Fin N → E} (htraj : IsAdversarialSubgradTraj f s x₀ x g e) :
    f (x (Fin.last (N + 1))) - f xStar ≤
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x₀ - xStar⟫_ℝ) -
        ∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
  obtain ⟨hadm, hα_eq⟩ := hs
  have hvalid : s.IsValid := hadm.1
  obtain ⟨lam, hlam_nn, hlam_eq⟩ := (isAdmissible_iff_exists_nonneg_lambda hvalid).mp hadm
  obtain ⟨hx0, _, hlast, hg_sub⟩ := htraj
  have hineq1 : ∀ k : Fin (N + 1),
      (1 / (N + 1 : ℝ)) * (f (x k.castSucc) - f xStar) ≤
        (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ := fun k ↦ by
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg_sub k.castSucc) xStar
    have hflip : -⟪g k.castSucc, xStar - x k.castSucc⟫_ℝ =
        ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hineq2 : (∑ k : Fin (N + 1), s.avgWeight k * (f (x (Fin.last (N + 1))) - f (x k.castSucc))) ≤
      0 := by
    have hsum_in : (∑ k : Fin (N + 1),
        s.avgWeight k * ⟪g (Fin.last (N + 1)), x k.castSucc - x (Fin.last (N + 1))⟫_ℝ) = 0 := by
      simp_rw [← real_inner_smul_right, ← inner_sum, smul_sub, Finset.sum_sub_distrib, ← hlast,
        ← Finset.sum_smul, s.sum_avgWeight hvalid, one_smul, sub_self, inner_zero_right]
    have hle : (∑ k : Fin (N + 1), s.avgWeight k * (f (x (Fin.last (N + 1))) - f (x k.castSucc))) ≤
        -(∑ k : Fin (N + 1),
          s.avgWeight k * ⟪g (Fin.last (N + 1)), x k.castSucc - x (Fin.last (N + 1))⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg_sub (Fin.last (N + 1))) (x k.castSucc)
      nlinarith [s.avgWeight_nonneg hvalid k]
    linarith
  have hineq3 : ∀ k : Fin (N + 1), ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
      lam ⟨i.val, by omega⟩ * (f (x k.castSucc) - f (x i.castSucc.castSucc)) ≤
        lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ :=
    fun k i _ ↦ by
      have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hg_sub k.castSucc)
        (x i.castSucc.castSucc)
      have hflip : -⟪g k.castSucc, x i.castSucc.castSucc - x k.castSucc⟫_ℝ =
          ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) (hlam_nn ⟨i.val, by omega⟩)
  have hsum1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hineq1 k
  have hsum3 : (∑ k : Fin (N + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
        lam ⟨i.val, by omega⟩ * (f (x k.castSucc) - f (x i.castSucc.castSucc))) ≤
      ∑ k : Fin (N + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
          lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i hi ↦ hineq3 k i hi
  have hlhs_collapse :
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * (f (x k.castSucc) - f xStar)) +
        (∑ k : Fin (N + 1), s.avgWeight k * (f (x (Fin.last (N + 1))) - f (x k.castSucc))) +
        (∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
            lam ⟨i.val, by omega⟩ * (f (x k.castSucc) - f (x i.castSucc.castSucc))) =
        f (x (Fin.last (N + 1))) - f xStar := by
    have hcard_all : (Fintype.card (Fin (N + 1)) : ℝ) = (N + 1 : ℝ) := by simp
    have hconst_xStar : ∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * f xStar = f xStar := by
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_all,
        mul_one_div_cancel (by positivity), one_mul]
    have hconst_last : ∑ k : Fin (N + 1), s.avgWeight k * f (x (Fin.last (N + 1))) =
        f (x (Fin.last (N + 1))) := by
      rw [← Finset.sum_mul, s.sum_avgWeight hvalid, one_mul]
    have hswap_fi :
        (∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
            lam ⟨i.val, by omega⟩ * f (x i.castSucc.castSucc)) =
        ∑ i : Fin N, (N - i.val : ℝ) * lam ⟨i.val, by omega⟩ * f (x i.castSucc.castSucc) := by
      have h1 : (∑ k : Fin (N + 1),
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
              lam ⟨i.val, by omega⟩ * f (x i.castSucc.castSucc)) =
          ∑ k : Fin (N + 1), ∑ i : Fin N,
            if i.val < k.val then lam ⟨i.val, by omega⟩ * f (x i.castSucc.castSucc) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_filter _ _
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfilt_eq : Finset.univ.filter (fun k : Fin (N + 1) ↦ i.val < k.val) =
          Finset.univ.filter (fun k : Fin (N + 1) ↦ i.castSucc < k) := rfl
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt_eq,
        card_filter_castSucc_lt i, mul_assoc]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hconst_xStar, hconst_last, hswap_fi]
    have hfk_sum : ∀ k : Fin (N + 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
          lam ⟨i.val, by omega⟩ * f (x k.castSucc)) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), lam ⟨i.val, by omega⟩) *
            f (x k.castSucc) := fun k ↦ (Finset.sum_mul _ _ _).symm
    simp_rw [hfk_sum]
    rw [Fin.sum_univ_castSucc (fun k ↦ (1 / (N + 1 : ℝ)) * f (x k.castSucc)),
      Fin.sum_univ_castSucc (fun k ↦ s.avgWeight k * f (x k.castSucc)),
      Fin.sum_univ_castSucc (fun k : Fin (N + 1) ↦
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val), lam ⟨i.val, by omega⟩) *
          f (x k.castSucc))]
    have hlast_coeff :
        (1 / (N + 1 : ℝ)) * f (x (Fin.last N).castSucc) -
          s.avgWeight (Fin.last N) * f (x (Fin.last N).castSucc) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < (Fin.last N).val),
            lam ⟨i.val, by omega⟩) * f (x (Fin.last N).castSucc) = 0 := by
      have hf_all : Finset.univ.filter (fun i : Fin N ↦ i.val < (Fin.last N).val) =
          Finset.univ := by ext i; simp
      rw [hf_all]
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · simp only [Nat.cast_zero, zero_add, div_one, Finset.univ_eq_empty, Finset.sum_empty,
          zero_mul, add_zero]
        have hsum1_w := s.sum_avgWeight hvalid
        rw [Fin.sum_univ_one] at hsum1_w
        have h0_eq : (Fin.last 0) = (0 : Fin 1) := rfl
        rw [h0_eq, hsum1_w]; ring
      · obtain ⟨M, hM_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
        subst hM_eq
        have hprefM := (lambda_prefix_sum_iff
          (fun k : Fin (M + 1) ↦ 1 / ((M + 1 : ℕ) + 1 : ℝ) - s.avgWeight k.castSucc) lam).mp
          hlam_eq (Fin.last M)
        have hsum_rhs_M := sum_rhs_avgWeight hvalid (Fin.last M)
        have htail_last : s.tailWeight (Fin.last M) = s.avgWeight (Fin.last (M + 1)) := by
          rw [StepSchedule.tailWeight_def]
          have hf_last : Finset.univ.filter
              (fun i : Fin (M + 2) ↦ (Fin.last M).castSucc < i) = {Fin.last (M + 1)} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.lt_def, Fin.val_castSucc, Fin.val_last, Fin.ext_iff]; omega
          rw [hf_last, Finset.sum_singleton]
        rw [hsum_rhs_M, htail_last] at hprefM
        have hsum_lam_eq : (∑ i : Fin (M + 1), lam ⟨i.val, by omega⟩) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 3) ↦ i.val ≤ M), lam i := by
          refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) ?_
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ (fun _ _ ↦ rfl)
          · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ i.isLt⟩
          · intro i hi; have hii := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        rw [hsum_lam_eq]
        have h1 : ((M + 1 : ℕ) : ℝ) - (Fin.last M).val = 1 := by simp
        rw [h1, one_mul, div_one] at hprefM
        have hfilt_last : Finset.univ.filter (fun i : Fin (M + 3) ↦ i.val ≤ (Fin.last M).val) =
            Finset.univ.filter (fun i : Fin (M + 3) ↦ i.val ≤ M) := rfl
        rw [← hfilt_last, hprefM]
        rw [show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring]
        ring
    have hstage_coeff : ∀ k : Fin N,
        (1 / (N + 1 : ℝ)) * f (x k.castSucc.castSucc) -
          s.avgWeight k.castSucc * f (x k.castSucc.castSucc) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.castSucc.val),
            lam ⟨i.val, by omega⟩) * f (x k.castSucc.castSucc) -
          (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ * f (x k.castSucc.castSucc) = 0 := fun k ↦ by
      have hsum_lt_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.castSucc.val),
            lam ⟨i.val, by omega⟩) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i := by
        refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) ?_
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ (fun _ _ ↦ rfl)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i hi; have hii := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii⟩, Fin.ext rfl⟩
      rw [hsum_lt_eq]
      have hk := hlam_eq k
      have hmult : ((N - k.val : ℝ) * lam ⟨k.val, by omega⟩ -
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val < k.val), lam i) *
            f (x k.castSucc.castSucc) =
          (1 / (N + 1 : ℝ) - s.avgWeight k.castSucc) * f (x k.castSucc.castSucc) := by rw [hk]
      linarith
    have hcomb_N : (∑ k : Fin N, (1 / (N + 1 : ℝ)) * f (x k.castSucc.castSucc)) -
        (∑ k : Fin N, s.avgWeight k.castSucc * f (x k.castSucc.castSucc)) +
        (∑ k : Fin N, (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.castSucc.val),
          lam ⟨i.val, by omega⟩) * f (x k.castSucc.castSucc)) -
        (∑ k : Fin N, (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ * f (x k.castSucc.castSucc)) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ hstage_coeff k
    have hrew_sub :
        (∑ i : Fin N, (1 / (N + 1 : ℝ)) * f (x i.castSucc.castSucc)) +
          (1 / (N + 1 : ℝ)) * f (x (Fin.last N).castSucc) - f xStar +
          (f (x (Fin.last (N + 1))) -
            ((∑ i : Fin N, s.avgWeight i.castSucc * f (x i.castSucc.castSucc)) +
              s.avgWeight (Fin.last N) * f (x (Fin.last N).castSucc))) +
          ((∑ i : Fin N, (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < i.castSucc.val),
              lam ⟨j.val, by omega⟩) * f (x i.castSucc.castSucc)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < (Fin.last N).val),
              lam ⟨j.val, by omega⟩) * f (x (Fin.last N).castSucc) -
            ∑ i : Fin N, (N - i.val : ℝ) * lam ⟨i.val, by omega⟩ * f (x i.castSucc.castSucc)) =
        (f (x (Fin.last (N + 1))) - f xStar) +
          ((1 / (N + 1 : ℝ)) * f (x (Fin.last N).castSucc) -
            s.avgWeight (Fin.last N) * f (x (Fin.last N).castSucc) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < (Fin.last N).val),
              lam ⟨i.val, by omega⟩) * f (x (Fin.last N).castSucc)) +
          ((∑ k : Fin N, (1 / (N + 1 : ℝ)) * f (x k.castSucc.castSucc)) -
            (∑ k : Fin N, s.avgWeight k.castSucc * f (x k.castSucc.castSucc)) +
            (∑ k : Fin N, (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.castSucc.val),
              lam ⟨i.val, by omega⟩) * f (x k.castSucc.castSucc)) -
            (∑ k : Fin N, (N - k.val : ℝ) * lam ⟨k.val, by omega⟩ *
              f (x k.castSucc.castSucc))) := by
      ring
    linarith [hrew_sub, hlast_coeff, hcomb_N]
  have hbound1 : f (x (Fin.last (N + 1))) - f xStar ≤
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ) +
        ∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
            lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ := by
    linarith
  have hrhs_k : ∀ k : Fin (N + 1),
      (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
          lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ) =
      (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x₀ - xStar⟫_ℝ -
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := fun k ↦ by
    have hxk_x0 : x k.castSucc - xStar =
        (x₀ - xStar) - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          s.step j • (g j.castSucc.castSucc + e j) := by
      have h0_sub := IsAdversarialSubgradTraj.sub_eq ⟨hx0, ‹_›, hlast, hg_sub⟩
        (i := 0) (k := k) (Fin.zero_le k)
      have hx0_cast : x (0 : Fin (N + 1)).castSucc = x₀ := by simpa using hx0
      rw [hx0_cast] at h0_sub
      have hf0 : Finset.univ.filter
          (fun j : Fin N ↦ (0 : Fin (N + 1)).val ≤ j.val ∧ j.val < k.val) =
          Finset.univ.filter (fun j : Fin N ↦ j.val < k.val) := by ext j; simp
      rw [hf0] at h0_sub
      calc x k.castSucc - xStar = (x₀ - xStar) + (x k.castSucc - x₀) := by abel
        _ = (x₀ - xStar) - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
              s.step j • (g j.castSucc.castSucc + e j) := by rw [h0_sub]; abel
    have hdouble_lam :
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
          lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ) =
        - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (s.step j * ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ j.val), lam i) *
              ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
          lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ =
            - ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val ≤ j.val ∧ j.val < k.val),
                (lam ⟨i.val, by omega⟩ * s.step j) *
                  ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := fun i hi ↦ by
        have hik : i.castSucc ≤ k := Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le
        rw [IsAdversarialSubgradTraj.sub_eq ⟨hx0, ‹_›, hlast, hg_sub⟩ hik, inner_neg_right,
          inner_sum]
        simp_rw [real_inner_smul_right]; rw [mul_neg, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      congr 1
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.val ≤ j.val ∧ j.val < k.val),
              (lam ⟨i.val, by omega⟩ * s.step j) *
                ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ) =
          ∑ i : Fin N, ∑ j : Fin N,
            if i.val ≤ j.val ∧ j.val < k.val then
              (lam ⟨i.val, by omega⟩ * s.step j) *
                ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hik
        · exact Finset.sum_filter _ _
        · symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hjk
          · exfalso; omega
          · rfl
      rw [h1, Finset.sum_comm]
      have h2 : (∑ j : Fin N, ∑ i : Fin N,
            if i.val ≤ j.val ∧ j.val < k.val then
              (lam ⟨i.val, by omega⟩ * s.step j) *
                ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val ≤ j.val),
              (lam ⟨i.val, by omega⟩ * s.step j) *
                ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hjk
        · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by simp [hjk]
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [hjk]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbij_lam : (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val ≤ j.val),
            lam ⟨i.val, by omega⟩) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ j.val), lam i := by
        refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by omega⟩) ?_
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ (fun _ _ ↦ rfl)
        · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        · intro i hi; have hii := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hii⟩, Fin.ext rfl⟩
      rw [← hbij_lam, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hlam_pref : ∀ j : Fin N,
        s.step j * (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ i.val ≤ j.val), lam i) =
          α j / (N - j.val : ℝ) - s.step j / (N + 1 : ℝ) := fun j ↦ by
      have hp := (lambda_prefix_sum_iff
        (fun k' : Fin N ↦ 1 / (N + 1 : ℝ) - s.avgWeight k'.castSucc) lam).mp hlam_eq j
      rw [sum_rhs_avgWeight hvalid j] at hp
      have hd : (N - j.val : ℝ) ≠ 0 := by
        have : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
        linarith
      have hp' := mul_left_cancel₀ hd hp
      rw [hp', mul_sub, ← mul_div_assoc, ← StepSchedule.conicComb_def, hα_eq]
      ring
    rw [hxk_x0, inner_sub_right, inner_sum, mul_sub, Finset.mul_sum, hdouble_lam]
    simp_rw [real_inner_smul_right, hlam_pref]
    have hcombine :
        (∑ x_1 ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          1 / (N + 1 : ℝ) * (s.step x_1 * ⟪g k.castSucc, g x_1.castSucc.castSucc + e x_1⟫_ℝ)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (α j / (N - j.val : ℝ) - s.step j / (N + 1 : ℝ)) *
            ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hrhs_sum :
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x k.castSucc - xStar⟫_ℝ) +
        (∑ k : Fin (N + 1),
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k.val),
            lam ⟨i.val, by omega⟩ * ⟪g k.castSucc, x k.castSucc - x i.castSucc.castSucc⟫_ℝ) =
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x₀ - xStar⟫_ℝ) -
        ∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hrhs_k k
  linarith

/-- Specialization of `suboptimality_le_admissible_inner_bound` to `f(x_{N+1}) - minVal f` when
`xStar` is a global minimizer of `f`. -/
theorem suboptimality_minVal_le_admissible_inner_bound {N : ℕ} {α : Fin N → ℝ}
    {s : StepSchedule N} (hs : s ∈ admissibleClass α) {f : E → ℝ} {x₀ xStar : E}
    (hmin : IsMinOn f Set.univ xStar) {x g : Fin (N + 2) → E} {e : Fin N → E}
    (htraj : IsAdversarialSubgradTraj f s x₀ x g e) :
    f (x (Fin.last (N + 1))) - minVal f ≤
      (∑ k : Fin (N + 1), (1 / (N + 1 : ℝ)) * ⟪g k.castSucc, x₀ - xStar⟫_ℝ) -
        ∑ k : Fin (N + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
            (α j / (N - j.val : ℝ)) * ⟪g k.castSucc, g j.castSucc.castSucc + e j⟫_ℝ := by
  rw [minVal_eq_of_isMinOn hmin]
  exact suboptimality_le_admissible_inner_bound hs htraj

end AdmissibleInnerBound

end Papers.arxiv_2510_03072
