module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_23918.Metrics

/-!
# Heavy-Traffic State-Space Collapse under JFSQ

Lyapunov drift tail bounds establishing heavy-traffic state-space collapse in both the
Sub-Halfin–Whitt regime (`Lemma \ref{lem:SSC-sup}`, `\eqref{ly-func-sub}`) and the
Super-Halfin–Whitt regime (`Lemma \ref{lem:SSC-super}`, `\eqref{ly-func}`) under any valid
Join-the-Fastest-Shortest-Queue routing rule (`arXiv:2509.23918v1`, Section 3.2 and
Appendices C–D).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_23918

section Helpers

private lemma min_abs_sub_le {a₁ b₁ a₂ b₂ : ℝ} :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha : |a₁ - a₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_left _ _
  have hb : |b₁ - b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := le_max_right _ _
  rcases abs_le.mp ha with ⟨ha1, ha2⟩
  rcases abs_le.mp hb with ⟨hb1, hb2⟩
  rw [abs_le]
  constructor
  · have h1 : -max |a₁ - a₂| |b₁ - b₂| ≤ a₁ - min a₂ b₂ := by
      have hm : min a₂ b₂ ≤ a₂ := min_le_left a₂ b₂
      linarith
    have h2 : -max |a₁ - a₂| |b₁ - b₂| ≤ b₁ - min a₂ b₂ := by
      have hm : min a₂ b₂ ≤ b₂ := min_le_right a₂ b₂
      linarith
    rcases min_cases a₁ b₁ with ⟨h1', _⟩ | ⟨h1', _⟩
    · rw [h1']; exact h1
    · rw [h1']; exact h2
  · rcases min_cases a₂ b₂ with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h2]
      have hmin1 : min a₁ b₁ ≤ a₁ := min_le_left a₁ b₁
      linarith
    · rw [h2]
      have hmin2 : min a₁ b₁ ≤ b₁ := min_le_right a₁ b₁
      linarith

private lemma totalWaitingJobs_addJob_of_zero {N b : ℕ} (q : QueueState N b) {n : Fin N}
    (hn0 : (q n : ℕ) = 0) :
    totalWaitingJobs (addJob q n) = totalWaitingJobs q := by
  simp only [totalWaitingJobs_eq]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [addJob_apply_self, hn0]
    have hmin : min 1 b ≤ 1 := Nat.min_le_left 1 b
    have hsub : min 1 b - 1 = 0 := by omega
    simp [hsub]
  · simp [addJob_apply_ne q hmn]

private lemma totalWaitingJobs_addJob_of_pos {N b : ℕ} (q : QueueState N b) {n : Fin N}
    (hn1 : 1 ≤ (q n : ℕ)) (hnb : (q n : ℕ) < b) :
    totalWaitingJobs (addJob q n) = totalWaitingJobs q + 1 := by
  classical
  simp only [totalWaitingJobs_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hself : (((addJob q n n : ℕ) - 1 : ℕ) : ℝ) = (((q n : ℕ) - 1 : ℕ) : ℝ) + 1 := by
    simp only [addJob_apply_self]
    have hmin : min ((q n : ℕ) + 1) b = (q n : ℕ) + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hnb)
    rw [hmin]
    have hsub : (q n : ℕ) + 1 - 1 = ((q n : ℕ) - 1) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  have hrest : ∑ m ∈ Finset.univ.erase n, (((addJob q n m : ℕ) - 1 : ℕ) : ℝ) =
      ∑ m ∈ Finset.univ.erase n, (((q m : ℕ) - 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [addJob_apply_ne q (Finset.ne_of_mem_erase hm)]
  rw [hself, hrest]; ring

private lemma totalWaitingJobs_subJob_diff {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    totalWaitingJobs (subJob q n) - totalWaitingJobs q =
      if 2 ≤ (q n : ℕ) then (-1 : ℝ) else 0 := by
  classical
  simp only [totalWaitingJobs_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hrest : ∑ m ∈ Finset.univ.erase n, (((subJob q n m : ℕ) - 1 : ℕ) : ℝ) =
      ∑ m ∈ Finset.univ.erase n, (((q m : ℕ) - 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [subJob_apply_ne q (Finset.ne_of_mem_erase hm)]
  rw [hrest]
  simp only [subJob_apply_self]
  by_cases h2 : 2 ≤ (q n : ℕ)
  · simp only [h2, ↓reduceIte]
    have hsub1 : (q n : ℕ) - 1 - 1 + 1 = (q n : ℕ) - 1 := by omega
    have hcast : (((q n : ℕ) - 1 - 1 + 1 : ℕ) : ℝ) = (((q n : ℕ) - 1 : ℕ) : ℝ) := by
      rw [hsub1]
    rw [Nat.cast_add, Nat.cast_one] at hcast
    linarith
  · simp only [h2, ↓reduceIte]
    have hsub0' : (q n : ℕ) - 1 = 0 := by omega
    simp [hsub0']

private lemma totalBusyServers_addJob_of_zero {N b : ℕ} (hb : 1 ≤ b) (q : QueueState N b)
    {n : Fin N} (hn0 : (q n : ℕ) = 0) :
    totalBusyServers (addJob q n) = totalBusyServers q + 1 := by
  classical
  simp only [totalBusyServers_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hself1 : (if 1 ≤ ((addJob q n n : ℕ)) then (1 : ℝ) else 0) = 1 := by
    simp only [addJob_apply_self, hn0]
    have hmin : 1 ≤ min 1 b := Nat.le_min.mpr ⟨le_rfl, hb⟩
    simp [hmin]
  have hself2 : (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) = 0 := by simp [hn0]
  have hrest : ∑ m ∈ Finset.univ.erase n, (if 1 ≤ ((addJob q n m : ℕ)) then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.univ.erase n, (if 1 ≤ (q m : ℕ) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [addJob_apply_ne q (Finset.ne_of_mem_erase hm)]
  rw [hself1, hself2, hrest]; ring

private lemma totalBusyServers_subJob_diff {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    totalBusyServers (subJob q n) - totalBusyServers q =
      if (q n : ℕ) = 1 then (-1 : ℝ) else 0 := by
  classical
  simp only [totalBusyServers_eq]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
  have hrest : ∑ m ∈ Finset.univ.erase n, (if 1 ≤ ((subJob q n m : ℕ)) then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.univ.erase n, (if 1 ≤ (q m : ℕ) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [subJob_apply_ne q (Finset.ne_of_mem_erase hm)]
  rw [hrest]
  simp only [subJob_apply_self]
  by_cases h1 : (q n : ℕ) = 1
  · simp [h1]
  · by_cases h0 : (q n : ℕ) = 0
    · simp [h0]
    · have hge2 : 2 ≤ (q n : ℕ) := by omega
      have hge1 : 1 ≤ (q n : ℕ) := by omega
      have hsub1 : 1 ≤ (q n : ℕ) - 1 := by omega
      simp [h1, hge1, hsub1]

private lemma totalWaitingJobs_step_le_one {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    |totalWaitingJobs (addJob q n) - totalWaitingJobs q| ≤ 1 ∧
      |totalWaitingJobs (subJob q n) - totalWaitingJobs q| ≤ 1 := by
  constructor
  · by_cases hn0 : (q n : ℕ) = 0
    · rw [totalWaitingJobs_addJob_of_zero q hn0, sub_self, abs_zero]; exact zero_le_one
    · by_cases hnb : (q n : ℕ) < b
      · rw [totalWaitingJobs_addJob_of_pos q (Nat.one_le_iff_ne_zero.mpr hn0) hnb]
        norm_num
      · have hq_eq : (q n : ℕ) = b :=
          le_antisymm (Nat.lt_succ_iff.mp (q n).isLt) (Nat.not_lt.mp hnb)
        have hself : addJob q n = q := (addJob_eq_self_iff q n).mpr hq_eq
        rw [hself, sub_self, abs_zero]; exact zero_le_one
  · rw [totalWaitingJobs_subJob_diff]
    split_ifs <;> norm_num

private lemma totalBusyServers_step_le_one {N b : ℕ} (q : QueueState N b) (n : Fin N) :
    |totalBusyServers (addJob q n) - totalBusyServers q| ≤ 1 ∧
      |totalBusyServers (subJob q n) - totalBusyServers q| ≤ 1 := by
  constructor
  · by_cases hn0 : (q n : ℕ) = 0
    · by_cases hb1 : 1 ≤ b
      · rw [totalBusyServers_addJob_of_zero hb1 q hn0]; norm_num
      · have hb0 : b = 0 := Nat.eq_zero_of_not_pos hb1
        have heq : addJob q n = q := (addJob_eq_self_iff q n).mpr (by omega)
        rw [heq, sub_self, abs_zero]; exact zero_le_one
    · have heq : totalBusyServers (addJob q n) = totalBusyServers q := by
        simp only [totalBusyServers_eq]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmn : m = n
        · subst hmn
          have h1 : 1 ≤ (q m : ℕ) := Nat.one_le_iff_ne_zero.mpr hn0
          have hb1 : 1 ≤ b := by have := (q m).isLt; omega
          simp [h1, hb1]
        · simp [addJob_apply_ne q hmn]
      rw [heq, sub_self, abs_zero]; exact zero_le_one
  · rw [totalBusyServers_subJob_diff]
    split_ifs <;> norm_num

private lemma one_div_one_add_le_exp_neg_half' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / (1 + x) ≤ Real.exp (-x / 2) := by
  have h1 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : 1 + (-x / 2) ≤ Real.exp (-x / 2) := by
    linarith [Real.add_one_le_exp (-x / 2)]
  linarith

private lemma prefix_sum_le_lam_mul_N {N N₂ : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    (hanti : Antitone μ) (hμ_sum : ∑ n : Fin N, μ n = (N : ℝ))
    (hN₂_le : N₂ ≤ N)
    (hN₂_sum : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂), μ n = lam * (N : ℝ)) :
    (N₂ : ℝ) ≤ lam * (N : ℝ) := by
  by_cases hN₂0 : N₂ = 0
  · subst hN₂0
    simp only [Nat.cast_zero]
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hN0_cast : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      simp [hN0_cast] at hN₂_sum
      simp [hN₂_sum]
  · by_cases hN0 : N = 0
    · omega
    · let S₁ : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ n.val < N₂)
      let S₂ : Finset (Fin N) := Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂)
      have hcard₁ : S₁.card = N₂ := by
        have hbi : (Finset.univ.filter (fun a : Fin N ↦ a.val < N₂)).card =
            (Finset.range N₂).card := by
          refine Finset.card_bij (fun a _ ↦ a.val)
            (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hN₂_le⟩,
              by simp [Finset.mem_range.mp hm], rfl⟩)
        simpa [S₁] using hbi
      have hsplit : (∑ n ∈ S₁, μ n) + (∑ n ∈ S₂, μ n) = (N : ℝ) := by
        rw [← hμ_sum]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ n.val < N₂) μ
      have hcard₂ : S₂.card = N - N₂ := by
        have h1 : (∑ _n ∈ S₁, (1 : ℕ)) + (∑ _n ∈ S₂, (1 : ℕ)) = ∑ _n ∈ Finset.univ, (1 : ℕ) :=
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ n.val < N₂) (fun _ ↦ 1)
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
        omega
      have hcross : ∀ i ∈ S₁, ∀ j ∈ S₂, μ j ≤ μ i := by
        intro i hi j hj
        have hi' : i.val < N₂ := (Finset.mem_filter.mp hi).2
        have hj' : ¬ j.val < N₂ := (Finset.mem_filter.mp hj).2
        exact hanti (show i ≤ j by change i.val ≤ j.val; omega)
      have hsum_cross : ((N - N₂ : ℕ) : ℝ) * (∑ i ∈ S₁, μ i) ≥
          (N₂ : ℝ) * (∑ j ∈ S₂, μ j) := by
        have h1 : ∑ i ∈ S₁, ∑ j ∈ S₂, μ j ≤ ∑ i ∈ S₁, ∑ j ∈ S₂, μ i :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hcross i hi j hj
        rw [Finset.sum_comm] at h1
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard₁, hcard₂] at h1
        linarith
      have hN₂_cast : ((N - N₂ : ℕ) : ℝ) = (N : ℝ) - (N₂ : ℝ) := Nat.cast_sub hN₂_le
      rw [hN₂_cast] at hsum_cross
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hS₁ : ∑ i ∈ S₁, μ i = lam * (N : ℝ) := hN₂_sum
      nlinarith

private lemma totalWaitingJobs_le_mul_ge_two {N b : ℕ} (q : QueueState N b) :
    totalWaitingJobs q ≤ ((b : ℝ) - 1) * (∑ n : Fin N, if 2 ≤ (q n : ℕ) then (1 : ℝ) else 0) := by
  simp only [totalWaitingJobs_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  by_cases h2 : 2 ≤ (q n : ℕ)
  · simp only [h2, ↓reduceIte, mul_one]
    have hle : (q n : ℕ) ≤ b := Nat.lt_succ_iff.mp (q n).isLt
    have hsub : (((q n : ℕ) - 1 : ℕ) : ℝ) = ((q n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ (q n : ℕ) by omega), Nat.cast_one]
    rw [hsub]
    have hq_cast : ((q n : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
    linarith
  · simp only [h2, ↓reduceIte, mul_zero]
    have hsub0 : (q n : ℕ) - 1 = 0 := by omega
    simp [hsub0]

private lemma exists_idle_of_totalBusyServers_lt {N b : ℕ} (q : QueueState N b)
    (hlt : totalBusyServers q < (N : ℝ)) :
    ∃ m : Fin N, (q m : ℕ) = 0 := by
  by_contra hno; push Not at hno
  have hall : totalBusyServers q = (N : ℝ) := by
    simp only [totalBusyServers_eq]
    have hterm : ∀ n : Fin N, (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) = 1 := fun n ↦ by
      have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr (hno n)
      simp [h1]
    simp_rw [hterm]; simp
  linarith

end Helpers

/-! ### 1. State-space collapse in the Sub-Halfin–Whitt regime (`Lemma \ref{lem:SSC-sup}`) -/

section SubHalfinWhittSSC

/-- Unified heavy-traffic Lyapunov function (`\eqref{ly-func-sub}`) in the Sub-Halfin–Whitt
regime: `V(q) = min(∑ (q_n - 1) 𝟙(q_n ≥ 2), N₂ + (1 - 1/(4ν)) N^{1-α} - ∑ 𝟙(q_n ≥ 1))`. -/
def subHWLyapunov {N b N₂ : ℕ} (α ν : ℝ) (q : QueueState N b) : ℝ :=
  min (totalWaitingJobs q)
    ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q)

theorem subHWLyapunov_def {N b N₂ : ℕ} (α ν : ℝ) (q : QueueState N b) :
    subHWLyapunov (N₂ := N₂) α ν q =
      min (totalWaitingJobs q)
        ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q) := by
  dsimp only [subHWLyapunov]

private lemma subHWLyapunov_step_le_one {N b N₂ : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (α ν : ℝ) {q q' : QueueState N b} (hqq' : q ≠ q')
    (hpos : 0 < jfsqRateKernel lam μ prob q q') :
    |@subHWLyapunov N b N₂ α ν q' - @subHWLyapunov N b N₂ α ν q| ≤ 1 := by
  classical
  rw [jfsqRateKernel_apply_of_ne lam μ prob hqq'] at hpos
  by_cases hex_add : ∃ n : Fin N, q' = addJob q n
  · obtain ⟨n, rfl⟩ := hex_add
    have hw := (totalWaitingJobs_step_le_one q n).1
    have hb := (totalBusyServers_step_le_one q n).1
    refine min_abs_sub_le.trans (max_le hw ?_)
    have heq : ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers (addJob q n)) -
        ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q) =
        -(totalBusyServers (addJob q n) - totalBusyServers q) := by ring
    rw [heq, abs_neg]; exact hb
  · push Not at hex_add
    have harr0 : (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by simp [hex_add n]
    rw [harr0, zero_add] at hpos
    have hex_sub : ∃ n : Fin N, q' = subJob q n := by
      by_contra hno; push Not at hno
      have hsub0 : (∑ n : Fin N, if q' = subJob q n then μ n else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by simp [hno n]
      linarith
    obtain ⟨n, rfl⟩ := hex_sub
    have hw := (totalWaitingJobs_step_le_one q n).2
    have hb := (totalBusyServers_step_le_one q n).2
    refine min_abs_sub_le.trans (max_le hw ?_)
    have heq : ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers (subJob q n)) -
        ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q) =
        -(totalBusyServers (subJob q n) - totalBusyServers q) := by ring
    rw [heq, abs_neg]; exact hb

private lemma lem_ssc_sub_upward_rate {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    {ν c₀ : ℝ}
    (hidle_of_ge : ∀ q : QueueState N b,
      c₀ * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q →
      ∃ m : Fin N, (q m : ℕ) = 0)
    (q : QueueState N b) (A : Finset (QueueState N b))
    (hq : c₀ * (N : ℝ) ^ (1 - α) < subHWLyapunov (N₂ := N₂) α ν q)
    (hA : ∀ q' ∈ A, subHWLyapunov (N₂ := N₂) α ν q < subHWLyapunov (N₂ := N₂) α ν q') :
    ∑ q' ∈ A, jfsqRateKernel lam μ prob q q' ≤ (N : ℝ) := by
  classical
  obtain ⟨m₀, hm₀⟩ := hidle_of_ge q hq.le
  have hterm : ∀ q' ∈ A, jfsqRateKernel lam μ prob q q' ≤
      ∑ n : Fin N, if q' = subJob q n then μ n else 0 := fun q' hq' ↦ by
    have hlt := hA q' hq'
    have hne : q ≠ q' := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rw [jfsqRateKernel_apply_of_ne lam μ prob hne]
    have harr0 : (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with heq
      · subst heq
        by_cases hp : prob q n = 0
        · simp [hp]
        · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
          have hn_le := hprob.shortest q n m₀ hp_pos
          have hn0 : (q n : ℕ) = 0 := by omega
          have hw_eq := totalWaitingJobs_addJob_of_zero q hn0
          have hb_eq := totalBusyServers_addJob_of_zero (by have := hsub.hb; omega) q hn0
          have hV_le : subHWLyapunov (N₂ := N₂) α ν (addJob q n) ≤
              subHWLyapunov (N₂ := N₂) α ν q := by
            dsimp only [subHWLyapunov]
            rw [hw_eq, hb_eq]
            exact min_le_min le_rfl (by linarith)
          linarith
      · rfl
    rw [harr0, zero_add]
  calc ∑ q' ∈ A, jfsqRateKernel lam μ prob q q'
      ≤ ∑ q' ∈ A, ∑ n : Fin N, if q' = subJob q n then μ n else 0 := Finset.sum_le_sum hterm
    _ ≤ ∑ q' : QueueState N b, ∑ n : Fin N, if q' = subJob q n then μ n else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun q' ↦
          Finset.sum_nonneg fun n _ ↦ by split_ifs <;> [exact (hsub.hμ_pos n).le; exact le_rfl]
    _ = ∑ n : Fin N, μ n := by rw [Finset.sum_comm]; simp
    _ = (N : ℝ) := hsub.hμ_sum

private lemma lem_ssc_sub_drift {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob)
    (hN₂_lt : N₂ < N)
    (hidle_of_ge : ∀ q : QueueState N b,
      (1 - 3 / (4 * (((b : ℝ) - 1) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε))) *
          (N : ℝ) ^ (1 - α) ≤
        subHWLyapunov (N₂ := N₂) α (((b : ℝ) - 1) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε) q →
      ∃ m : Fin N, (q m : ℕ) = 0)
    (q : QueueState N b)
    (hq : (1 - 3 / (4 * (((b : ℝ) - 1) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε))) *
        (N : ℝ) ^ (1 - α) ≤
      subHWLyapunov (N₂ := N₂) α (((b : ℝ) - 1) * rateAt (Nat.le_of_lt hsub.hN) μ N₂ / ε) q) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let ν := ((b : ℝ) - 1) * μ_N2 / ε
    ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
      (subHWLyapunov (N₂ := N₂) α ν) q ≤
      -(ε / (4 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α)) := by
  intro μ_N2 ν
  let c₀ : ℝ := 1 - 3 / (4 * ν)
  let γ : ℝ := ε / (4 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α)
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlam_pos : 0 < lam := by
    have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hsub.hN) (neg_lt_zero.mpr hsub.hα_pos)
    linarith [hsub.hlam]
  have hμ_N2_eq : μ_N2 = μ ⟨N₂, hN₂_lt⟩ := rateAt_of_lt _ μ hN₂_lt
  have hε_le_N2 : ε ≤ μ_N2 := by rw [hμ_N2_eq]; exact hsub.hμ_lower _
  have hμ_N2_pos : 0 < μ_N2 := lt_of_lt_of_le hsub.hε_pos hε_le_N2
  have hb_sub : (4 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
    linarith
  have hν_ge : 4 ≤ ν := by
    dsimp only [ν]
    rw [le_div_iff₀ hsub.hε_pos]
    nlinarith
  have hν_pos : 0 < ν := by linarith
  have hc₀_ge : 13 / 16 ≤ c₀ := by
    dsimp only [c₀]
    have : 3 / (4 * ν) ≤ 3 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  obtain ⟨m₀, hm₀⟩ := hidle_of_ge q hq
  rw [jumpGenerator_jfsqRateKernel_eq]
  by_cases hcase : totalWaitingJobs q ≤
      (N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q
  ·   have hVq : subHWLyapunov (N₂ := N₂) α ν q = totalWaitingJobs q := min_eq_left hcase
      have harr_le : ∑ n : Fin N, lam * (N : ℝ) * prob q n *
          (subHWLyapunov (N₂ := N₂) α ν (addJob q n) - subHWLyapunov (N₂ := N₂) α ν q) ≤ 0 := by
        refine Finset.sum_nonpos fun n _ ↦ ?_
        by_cases hp : prob q n = 0
        · simp [hp]
        · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
          have hn_le := hprob.shortest q n m₀ hp_pos
          have hn0 : (q n : ℕ) = 0 := by omega
          have hV_le : subHWLyapunov (N₂ := N₂) α ν (addJob q n) ≤
              subHWLyapunov (N₂ := N₂) α ν q := by
            calc subHWLyapunov (N₂ := N₂) α ν (addJob q n)
                ≤ totalWaitingJobs (addJob q n) := min_le_left _ _
              _ = totalWaitingJobs q := totalWaitingJobs_addJob_of_zero q hn0
              _ = subHWLyapunov (N₂ := N₂) α ν q := hVq.symm
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg hlam_pos.le hN_pos.le) (hprob.nonneg q n)) (by linarith)
      have hdep_le : ∑ n : Fin N, μ n *
          (subHWLyapunov (N₂ := N₂) α ν (subJob q n) - subHWLyapunov (N₂ := N₂) α ν q) ≤
          -(∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hV_le : subHWLyapunov (N₂ := N₂) α ν (subJob q n) - subHWLyapunov (N₂ := N₂) α ν q ≤
            if 2 ≤ (q n : ℕ) then (-1 : ℝ) else 0 := by
          calc subHWLyapunov (N₂ := N₂) α ν (subJob q n) - subHWLyapunov (N₂ := N₂) α ν q
              ≤ totalWaitingJobs (subJob q n) - totalWaitingJobs q :=
                sub_le_sub (min_le_left _ _) (le_of_eq hVq.symm)
            _ = if 2 ≤ (q n : ℕ) then (-1 : ℝ) else 0 := totalWaitingJobs_subJob_diff q n
        split_ifs with h2
        · simp only [h2, ↓reduceIte] at hV_le
          nlinarith [hsub.hμ_pos n]
        · simp only [h2, ↓reduceIte] at hV_le
          nlinarith [hsub.hμ_pos n]
      have hrate_ge : ε * (∑ n : Fin N, if 2 ≤ (q n : ℕ) then (1 : ℝ) else 0) ≤
          ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        split_ifs
        · rw [mul_one]; exact hsub.hμ_lower n
        · simp
      have hw_le := totalWaitingJobs_le_mul_ge_two q
      have hb_pos : 0 < (b : ℝ) - 1 := by linarith
      have h1 : ε / ((b : ℝ) - 1) * totalWaitingJobs q ≤
          ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
        nlinarith [hsub.hε_pos]
      have h2 : γ ≤ ε / ((b : ℝ) - 1) * (c₀ * (N : ℝ) ^ (1 - α)) := by
        dsimp only [γ]
        have h14 : (1 / 4 : ℝ) ≤ c₀ := by linarith
        calc ε / (4 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α)
            = ε / ((b : ℝ) - 1) * ((1 / 4) * (N : ℝ) ^ (1 - α)) := by
              field_simp [hb_pos.ne']
          _ ≤ ε / ((b : ℝ) - 1) * (c₀ * (N : ℝ) ^ (1 - α)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h14 hN1a_pos.le)
                (div_nonneg hsub.hε_pos.le hb_pos.le)
      have h3 : ε / ((b : ℝ) - 1) * (c₀ * (N : ℝ) ^ (1 - α)) ≤
          ε / ((b : ℝ) - 1) * totalWaitingJobs q :=
        mul_le_mul_of_nonneg_left (show c₀ * (N : ℝ) ^ (1 - α) ≤ totalWaitingJobs q by rwa [← hVq])
          (div_nonneg hsub.hε_pos.le hb_pos.le)
      linarith
  ·   push Not at hcase
      have hVq : subHWLyapunov (N₂ := N₂) α ν q =
          (N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q :=
        min_eq_right hcase.le
      have harr_le : ∑ n : Fin N, lam * (N : ℝ) * prob q n *
          (subHWLyapunov (N₂ := N₂) α ν (addJob q n) - subHWLyapunov (N₂ := N₂) α ν q) ≤
          -(lam * (N : ℝ)) := by
        have hterm : ∀ n : Fin N,
            lam * (N : ℝ) * prob q n *
                (subHWLyapunov (N₂ := N₂) α ν (addJob q n) - subHWLyapunov (N₂ := N₂) α ν q) ≤
              -(lam * (N : ℝ)) * prob q n := by
          intro n
          by_cases hp : prob q n = 0
          · simp [hp]
          · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
            have hn_le := hprob.shortest q n m₀ hp_pos
            have hn0 : (q n : ℕ) = 0 := by omega
            have hb_eq := totalBusyServers_addJob_of_zero (by have := hsub.hb; omega) q hn0
            have hV_le :
                subHWLyapunov (N₂ := N₂) α ν (addJob q n) - subHWLyapunov (N₂ := N₂) α ν q ≤
                  -1 := by
              dsimp only [subHWLyapunov]
              calc min (totalWaitingJobs (addJob q n))
                    ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                      totalBusyServers (addJob q n)) -
                    min (totalWaitingJobs q)
                      ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q)
                  ≤ ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                      totalBusyServers (addJob q n)) -
                      min (totalWaitingJobs q)
                        ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                          totalBusyServers q) :=
                    sub_le_sub_right (min_le_right _ _) _
                _ = -1 := by
                    change _ - subHWLyapunov (N₂ := N₂) α ν q = _
                    rw [hb_eq, hVq]; ring
            exact (mul_le_mul_of_nonneg_left hV_le
              (mul_nonneg (mul_nonneg hlam_pos.le hN_pos.le) (hprob.nonneg q n))).trans_eq (by ring)
        calc ∑ n : Fin N, lam * (N : ℝ) * prob q n *
              (subHWLyapunov (N₂ := N₂) α ν (addJob q n) - subHWLyapunov (N₂ := N₂) α ν q)
            ≤ ∑ n : Fin N, -(lam * (N : ℝ)) * prob q n := Finset.sum_le_sum fun n _ ↦ hterm n
          _ = -(lam * (N : ℝ)) * ∑ n : Fin N, prob q n := by rw [← Finset.mul_sum]
          _ = -(lam * (N : ℝ)) := by rw [hprob.sum_eq_one q, mul_one]
      have hdep_le : ∑ n : Fin N, μ n *
          (subHWLyapunov (N₂ := N₂) α ν (subJob q n) - subHWLyapunov (N₂ := N₂) α ν q) ≤
          ∑ n : Fin N, if (q n : ℕ) = 1 then μ n else 0 := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hV_le :
            subHWLyapunov (N₂ := N₂) α ν (subJob q n) - subHWLyapunov (N₂ := N₂) α ν q ≤
              if (q n : ℕ) = 1 then (1 : ℝ) else 0 := by
          dsimp only [subHWLyapunov]
          calc min (totalWaitingJobs (subJob q n))
                ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                  totalBusyServers (subJob q n)) -
                min (totalWaitingJobs q)
                  ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q)
              ≤ ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) -
                  totalBusyServers (subJob q n)) -
                  min (totalWaitingJobs q)
                    ((N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q) :=
                sub_le_sub_right (min_le_right _ _) _
            _ = -(totalBusyServers (subJob q n) - totalBusyServers q) := by
                change _ - subHWLyapunov (N₂ := N₂) α ν q = _
                rw [hVq]; ring
            _ = if (q n : ℕ) = 1 then (1 : ℝ) else 0 := by
                rw [totalBusyServers_subJob_diff]; split_ifs <;> ring
        split_ifs with h1
        · simp only [h1, ↓reduceIte] at hV_le
          nlinarith [hsub.hμ_pos n]
        · simp only [h1, ↓reduceIte] at hV_le
          nlinarith [hsub.hμ_pos n]
      have hsplit_dep : (∑ n : Fin N, if (q n : ℕ) = 1 then μ n else 0) +
          (∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) =
          ∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases h0 : (q n : ℕ) = 0
        · simp [h0]
        · by_cases h1 : (q n : ℕ) = 1
          · simp [h1]
          · have h2 : 2 ≤ (q n : ℕ) := by omega
            have h1' : 1 ≤ (q n : ℕ) := by omega
            simp [h1, h2, h1']
      have hbusy_split : (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) =
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if 1 ≤ (q n : ℕ) then μ n else 0) +
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
            if 1 ≤ (q n : ℕ) then μ n else 0) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ n.val < N₂)
          (fun n ↦ if 1 ≤ (q n : ℕ) then μ n else 0)).symm
      have hpref_eq : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
          if 1 ≤ (q n : ℕ) then μ n else 0) +
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if (q n : ℕ) = 0 then μ n else 0) = lam * (N : ℝ) := by
        rw [← Finset.sum_add_distrib, ← hsub.hN₂_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases h0 : (q n : ℕ) = 0
        · simp [h0]
        · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr h0
          simp [h0, h1]
      have htail_le : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
          if 1 ≤ (q n : ℕ) then μ n else 0) ≤
          μ_N2 * ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
            if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_ge : N₂ ≤ n.val := Nat.not_lt.mp (Finset.mem_filter.mp hn).2
        split_ifs
        · rw [mul_one, hμ_N2_eq]
          exact hsub.hanti (Fin.mk_le_mk.mpr hn_ge)
        · simp
      have hhead_ge : μ_N2 * (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
          if (q n : ℕ) = 0 then (1 : ℝ) else 0) ≤
          ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if (q n : ℕ) = 0 then μ n else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_lt : n.val < N₂ := (Finset.mem_filter.mp hn).2
        split_ifs
        · rw [mul_one, hμ_N2_eq]
          exact hsub.hanti (Fin.mk_le_mk.mpr hn_lt.le)
        · simp
      have hcount_id : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
          if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) -
          (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if (q n : ℕ) = 0 then (1 : ℝ) else 0) =
          totalBusyServers q - (N₂ : ℝ) := by
        have hb_split : totalBusyServers q =
            (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
              if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) +
            (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < N₂),
              if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin N ↦ n.val < N₂)
            (fun n ↦ if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0)).symm
        have hpref_cnt : (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
            if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) +
            (∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
              if (q n : ℕ) = 0 then (1 : ℝ) else 0) = (N₂ : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have hterm : ∀ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < N₂),
              (if 1 ≤ (q n : ℕ) then (1 : ℝ) else 0) +
                (if (q n : ℕ) = 0 then (1 : ℝ) else 0) = 1 := fun n _ ↦ by
            by_cases h0 : (q n : ℕ) = 0
            · simp [h0]
            · have h1 : 1 ≤ (q n : ℕ) := Nat.one_le_iff_ne_zero.mpr h0
              simp [h0, h1]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          have hbi : (Finset.univ.filter (fun a : Fin N ↦ a.val < N₂)).card =
              (Finset.range N₂).card := by
            refine Finset.card_bij (fun a _ ↦ a.val)
              (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hsub.hN₂_le⟩,
                by simp [Finset.mem_range.mp hm], rfl⟩)
          simpa using hbi
        linarith
      have hbusy_bound : totalBusyServers q - (N₂ : ℝ) ≤ (1 / (2 * ν)) * (N : ℝ) ^ (1 - α) := by
        have hdiff_eq : (1 - 1 / (4 * ν) - c₀) = 1 / (2 * ν) := by
          dsimp only [c₀]; field_simp [hν_pos.ne']; ring
        have hsub_eq : (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - c₀ * (N : ℝ) ^ (1 - α) =
            (1 / (2 * ν)) * (N : ℝ) ^ (1 - α) := by
          rw [← sub_mul, hdiff_eq]
        have hV_ge : c₀ * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q := hq
        rw [hVq] at hV_ge
        linarith
      have hb_pos : 0 < (b : ℝ) - 1 := by linarith
      have hw_ge_term : ε / ((b : ℝ) - 1) * (c₀ * (N : ℝ) ^ (1 - α)) ≤
          ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
        have hrate_ge : ε * (∑ n : Fin N, if 2 ≤ (q n : ℕ) then (1 : ℝ) else 0) ≤
            ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          split_ifs
          · rw [mul_one]; exact hsub.hμ_lower n
          · simp
        have hw_le := totalWaitingJobs_le_mul_ge_two q
        have h1 : ε / ((b : ℝ) - 1) * totalWaitingJobs q ≤
            ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
          nlinarith [hsub.hε_pos]
        have h2 : c₀ * (N : ℝ) ^ (1 - α) ≤ totalWaitingJobs q := by
          have hV_ge : c₀ * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q := hq
          rw [hVq] at hV_ge
          linarith
        exact (mul_le_mul_of_nonneg_left h2 (div_nonneg hsub.hε_pos.le hb_pos.le)).trans h1
      have hμ_nu : μ_N2 * (1 / (2 * ν)) = ε / (2 * ((b : ℝ) - 1)) := by
        dsimp only [ν]
        field_simp [hsub.hε_pos.ne', hμ_N2_pos.ne', hb_pos.ne']
      have hfinal_alg : μ_N2 * ((1 / (2 * ν)) * (N : ℝ) ^ (1 - α)) -
          ε / ((b : ℝ) - 1) * (c₀ * (N : ℝ) ^ (1 - α)) ≤ -γ := by
        have h1 : μ_N2 * ((1 / (2 * ν)) * (N : ℝ) ^ (1 - α)) =
            ε / (2 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α) := by
          calc μ_N2 * ((1 / (2 * ν)) * (N : ℝ) ^ (1 - α))
              = (μ_N2 * (1 / (2 * ν))) * (N : ℝ) ^ (1 - α) := by ring
            _ = ε / (2 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α) := by rw [hμ_nu]
        have h34 : (3 / 4 : ℝ) ≤ c₀ := by linarith
        dsimp only [γ]
        rw [h1]
        have hge : ε / ((b : ℝ) - 1) * ((3 / 4) * (N : ℝ) ^ (1 - α)) ≤
            ε / ((b : ℝ) - 1) * (c₀ * (N : ℝ) ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h34 hN1a_pos.le)
            (div_nonneg hsub.hε_pos.le hb_pos.le)
        have hlin : ε / (2 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α) -
            ε / ((b : ℝ) - 1) * ((3 / 4) * (N : ℝ) ^ (1 - α)) =
            -(ε / (4 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α)) := by
          field_simp [hb_pos.ne']; ring
        linarith
      have hmul_cnt : μ_N2 * (totalBusyServers q - (N₂ : ℝ)) ≤
          μ_N2 * ((1 / (2 * ν)) * (N : ℝ) ^ (1 - α)) :=
        mul_le_mul_of_nonneg_left hbusy_bound hμ_N2_pos.le
      nlinarith

/-- Lemma `\ref{lem:SSC-sup}` (`arXiv:2509.23918v1`, Section 3.2):
in the Sub-Halfin–Whitt regime under any valid JFSQ routing rule `prob`,
`ℙ(V(Q) ≥ (1 - 3 / (8 ν)) N^{1 - α}) ≤ exp(-2 r log N)` where `ν = (b - 1) μ_{N₂} / ε`. -/
theorem lem_ssc_sub {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptions N b r N₁ N₂ lam α ε δ μ)
    (hN_ssc : 128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 *
      rateAt (Nat.le_of_lt hsub.hN) μ N₂ * Real.log (N : ℝ) / ε ^ 2 ≤ (N : ℝ) ^ (1 - 2 * α))
    (hprob : IsJFSQRouting μ prob) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let ν := ((b : ℝ) - 1) * μ_N2 / ε
    (jfsqStationary (lam := lam) hsub.hlam_pos hsub.hμ_pos hprob).real
      {q : QueueState N b |
        (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q} ≤
      Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
  intro μ_N2 ν
  have hN0 : 0 < N := Nat.zero_lt_of_lt hsub.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsub.hN)
  have hlam_pos : 0 < lam := hsub.hlam_pos
  have hN₂_lt : N₂ < N := hsub.hN₂_lt
  have hμ_N2_eq : μ_N2 = μ ⟨N₂, hN₂_lt⟩ := rateAt_of_lt _ μ hN₂_lt
  have hε_le_N2 : ε ≤ μ_N2 := by rw [hμ_N2_eq]; exact hsub.hμ_lower _
  have hμ_N2_pos : 0 < μ_N2 := lt_of_lt_of_le hsub.hε_pos hε_le_N2
  have hb_sub : (4 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub.hb
    linarith
  have hν_ge : 4 ≤ ν := by
    dsimp only [ν]
    rw [le_div_iff₀ hsub.hε_pos]
    nlinarith
  have hν_pos : 0 < ν := by linarith
  let c₀ : ℝ := 1 - 3 / (4 * ν)
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hN₂_le_lamN : (N₂ : ℝ) ≤ lam * (N : ℝ) :=
    prefix_sum_le_lam_mul_N hsub.hanti hsub.hμ_sum hsub.hN₂_le hsub.hN₂_sum
  have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
    rw [hsub.hlam, sub_mul, one_mul, sub_eq_add_neg (1 : ℝ),
      Real.rpow_add hN_pos, Real.rpow_one]
    ring
  have hidle_of_ge : ∀ q : QueueState N b,
      c₀ * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q →
      ∃ m : Fin N, (q m : ℕ) = 0 := by
    intro q hq
    have h2 : c₀ * (N : ℝ) ^ (1 - α) ≤
        (N₂ : ℝ) + (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - totalBusyServers q :=
      hq.trans (min_le_right _ _)
    have hdiff_eq : (1 - 1 / (4 * ν) - c₀) = 1 / (2 * ν) := by
      dsimp only [c₀]; field_simp [hν_pos.ne']; ring
    have hhalf_le : 1 / (2 * ν) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hbusy_lt : totalBusyServers q < (N : ℝ) := by
      have h1 : totalBusyServers q ≤ (N₂ : ℝ) + (1 / (2 * ν)) * (N : ℝ) ^ (1 - α) := by
        have hsub_eq : (1 - 1 / (4 * ν)) * (N : ℝ) ^ (1 - α) - c₀ * (N : ℝ) ^ (1 - α) =
            (1 / (2 * ν)) * (N : ℝ) ^ (1 - α) := by
          rw [← sub_mul, hdiff_eq]
        linarith
      have h2' : (1 / (2 * ν)) * (N : ℝ) ^ (1 - α) ≤ (1 / 2) * (N : ℝ) ^ (1 - α) :=
        mul_le_mul_of_nonneg_right hhalf_le hN1a_pos.le
      linarith
    exact exists_idle_of_totalBusyServers_lt q hbusy_lt
  let γ : ℝ := ε / (4 * ((b : ℝ) - 1)) * (N : ℝ) ^ (1 - α)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    exact mul_pos (div_pos hsub.hε_pos (by linarith)) hN1a_pos
  let π := jfsqStationary hlam_pos hsub.hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam_pos hsub.hμ_pos hprob
  have hinv := isJumpInvariant_jfsqStationary hlam_pos hsub.hμ_pos hprob
  let r_step : ℝ := ((1 - c₀) / 4) * (N : ℝ) ^ (1 - α)
  have hr_step_nonneg : 0 ≤ r_step := by
    have h1c : (1 - c₀) / 4 = 3 / (16 * ν) := by
      dsimp only [c₀]; field_simp [hν_pos.ne']; ring
    dsimp only [r_step]
    rw [h1c]
    positivity
  have htail := lyapunovDriftTailBound_real
    (hasNonnegOffDiag_jfsqRateKernel hlam_pos.le (fun n ↦ (hsub.hμ_pos n).le) hprob.nonneg)
    hinv hγ_pos le_rfl zero_le_one hN_pos.le
    (fun _ _ hxy hpos ↦ subHWLyapunov_step_le_one (N₂ := N₂) α ν hxy hpos)
    (fun q A hq hA ↦ lem_ssc_sub_upward_rate hsub hprob hidle_of_ge q A hq hA)
    (fun q _ hq ↦ lem_ssc_sub_drift hsub hprob hN₂_lt hidle_of_ge q hq)
    (fun q hq _ ↦ False.elim (hq (Set.mem_univ q)))
    (r := r_step) hr_step_nonneg
  simp only [Set.compl_univ, measureReal_empty, mul_zero, add_zero] at htail
  have hthresh_eq : c₀ * (N : ℝ) ^ (1 - α) + 2 * 1 * r_step =
      (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) := by
    dsimp only [r_step, c₀]; field_simp [hν_pos.ne']; ring
  rw [hthresh_eq] at htail
  refine htail.trans ?_
  let x : ℝ := γ / (N : ℝ)
  have hx_eq : x = ε / (4 * ((b : ℝ) - 1) * (N : ℝ) ^ α) := by
    dsimp only [x, γ]
    have hrpow : (N : ℝ) ^ (1 - α) = (N : ℝ) / (N : ℝ) ^ α := by
      rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le,
        div_eq_mul_inv]
    rw [hrpow]; field_simp [hN_pos.ne', (Real.rpow_pos_of_pos hN_pos α).ne']
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hNpow_alpha_ge1 : 1 ≤ (N : ℝ) ^ α :=
    Real.one_le_rpow (by exact_mod_cast hsub.hN.le) hsub.hα_pos.le
  have hx1 : x ≤ 1 := by
    rw [hx_eq, div_le_one (by positivity)]
    nlinarith [hsub.hε_le]
  have hratio : (N : ℝ) * 1 / ((N : ℝ) * 1 + γ) ≤ Real.exp (-(x / 2)) := by
    have heq : (N : ℝ) * 1 / ((N : ℝ) * 1 + γ) = 1 / (1 + x) := by
      dsimp only [x]; field_simp [hN_pos.ne']
    rw [heq]
    have h1 := one_div_one_add_le_exp_neg_half' hx0 hx1
    have h2 : -x / 2 = -(x / 2) := by ring
    rwa [h2] at h1
  let k : ℕ := ⌊r_step⌋₊
  have hk_gt : r_step - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hlog8 := hsub.hlog_ge_eight
  have hlog_gt_one : 1 < Real.log (N : ℝ) := by linarith
  have hprod_ge : 3 * ((r : ℝ) + 1) * Real.log (N : ℝ) ≤ (x / 2) * r_step := by
    have hr_step_eq : r_step = (3 * ε / (16 * ((b : ℝ) - 1) * μ_N2)) * (N : ℝ) ^ (1 - α) := by
      dsimp only [r_step, c₀, ν]
      field_simp [hsub.hε_pos.ne', hμ_N2_pos.ne', (show (b : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [hx_eq, hr_step_eq]
    have hN_exp : (N : ℝ) ^ (1 - α) / (N : ℝ) ^ α = (N : ℝ) ^ (1 - 2 * α) := by
      rw [← Real.rpow_sub hN_pos]; congr 1; ring
    have hmain_eq : (ε / (4 * ((b : ℝ) - 1) * (N : ℝ) ^ α) / 2) *
        ((3 * ε / (16 * ((b : ℝ) - 1) * μ_N2)) * (N : ℝ) ^ (1 - α)) =
        (3 * ε ^ 2 / (128 * ((b : ℝ) - 1) ^ 2 * μ_N2)) * (N : ℝ) ^ (1 - 2 * α) := by
      rw [← hN_exp]
      field_simp [(Real.rpow_pos_of_pos hN_pos α).ne', hμ_N2_pos.ne',
        (show (b : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [hmain_eq]
    have hdom := (div_le_iff₀ (sq_pos_of_pos hsub.hε_pos)).mp hN_ssc
    have hden_pos : 0 < 128 * ((b : ℝ) - 1) ^ 2 * μ_N2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    calc 3 * ((r : ℝ) + 1) * Real.log (N : ℝ) * (128 * ((b : ℝ) - 1) ^ 2 * μ_N2)
        = 3 * (128 * ((r : ℝ) + 1) * ((b : ℝ) - 1) ^ 2 * μ_N2 * Real.log (N : ℝ)) := by ring
      _ ≤ 3 * ((N : ℝ) ^ (1 - 2 * α) * ε ^ 2) := by nlinarith
      _ = 3 * ε ^ 2 * (N : ℝ) ^ (1 - 2 * α) := by ring
  have hhalf_x : x / 2 ≤ 1 / 2 := by linarith
  calc ((N : ℝ) * 1 / ((N : ℝ) * 1 + γ)) ^ k
      ≤ (Real.exp (-(x / 2))) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ = Real.exp (-(x / 2) * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsub.hr
        have h1 : (x / 2) * (r_step - 1) ≤ (x / 2) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_gt.le (by positivity)
        nlinarith

/-- Corollary of `lem_ssc_sub` under `SubHWAssumptionsRepaired`. -/
theorem lem_ssc_sub_of_repaired {N b r N₁ N₂ : ℕ} {lam α ε δ : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsub : SubHWAssumptionsRepaired N b r N₁ N₂ lam α ε δ μ)
    (hprob : IsJFSQRouting μ prob) :
    let μ_N2 := rateAt (Nat.le_of_lt hsub.hN) μ N₂
    let ν := ((b : ℝ) - 1) * μ_N2 / ε
    (jfsqStationary (lam := lam) hsub.hlam_pos hsub.hμ_pos hprob).real
      {q : QueueState N b |
        (1 - 3 / (8 * ν)) * (N : ℝ) ^ (1 - α) ≤ subHWLyapunov (N₂ := N₂) α ν q} ≤
      Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) :=
  lem_ssc_sub hsub.toSubHWAssumptions hsub.hN_ssc hprob

end SubHalfinWhittSSC

/-! ### 2. State-space collapse in the Super-Halfin–Whitt regime (`Lemma \ref{lem:SSC-super}`) -/

section SuperHalfinWhittSSC

/-- Unified heavy-traffic Lyapunov function (`\eqref{ly-func}`) in the Super-Halfin–Whitt
regime: `V(q) = min(∑ (q_n - 1) 𝟙(q_n ≥ 2) - k N^α log N, N - ∑ 𝟙(q_n ≥ 1))`. -/
def superHWLyapunov {N b : ℕ} (α k : ℝ) (q : QueueState N b) : ℝ :=
  min (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ))
    ((N : ℝ) - totalBusyServers q)

theorem superHWLyapunov_def {N b : ℕ} (α k : ℝ) (q : QueueState N b) :
    superHWLyapunov α k q =
      min (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ))
        ((N : ℝ) - totalBusyServers q) := by
  dsimp only [superHWLyapunov]

private lemma superHWLyapunov_step_le_one {N b : ℕ} {lam : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ} (α k : ℝ) {q q' : QueueState N b} (hqq' : q ≠ q')
    (hpos : 0 < jfsqRateKernel lam μ prob q q') :
    |superHWLyapunov α k q' - superHWLyapunov α k q| ≤ 1 := by
  classical
  rw [jfsqRateKernel_apply_of_ne lam μ prob hqq'] at hpos
  by_cases hex_add : ∃ n : Fin N, q' = addJob q n
  · obtain ⟨n, rfl⟩ := hex_add
    have hw := (totalWaitingJobs_step_le_one q n).1
    have hb := (totalBusyServers_step_le_one q n).1
    refine min_abs_sub_le.trans (max_le ?_ ?_)
    · have heq : (totalWaitingJobs (addJob q n) - k * (N : ℝ) ^ α * Real.log (N : ℝ)) -
          (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ)) =
          totalWaitingJobs (addJob q n) - totalWaitingJobs q := by ring
      rw [heq]; exact hw
    · have heq : ((N : ℝ) - totalBusyServers (addJob q n)) - ((N : ℝ) - totalBusyServers q) =
          -(totalBusyServers (addJob q n) - totalBusyServers q) := by ring
      rw [heq, abs_neg]; exact hb
  · push Not at hex_add
    have harr0 : (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by simp [hex_add n]
    rw [harr0, zero_add] at hpos
    have hex_sub : ∃ n : Fin N, q' = subJob q n := by
      by_contra hno; push Not at hno
      have hsub0 : (∑ n : Fin N, if q' = subJob q n then μ n else 0) = 0 :=
        Finset.sum_eq_zero fun n _ ↦ by simp [hno n]
      linarith
    obtain ⟨n, rfl⟩ := hex_sub
    have hw := (totalWaitingJobs_step_le_one q n).2
    have hb := (totalBusyServers_step_le_one q n).2
    refine min_abs_sub_le.trans (max_le ?_ ?_)
    · have heq : (totalWaitingJobs (subJob q n) - k * (N : ℝ) ^ α * Real.log (N : ℝ)) -
          (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ)) =
          totalWaitingJobs (subJob q n) - totalWaitingJobs q := by ring
      rw [heq]; exact hw
    · have heq : ((N : ℝ) - totalBusyServers (subJob q n)) - ((N : ℝ) - totalBusyServers q) =
          -(totalBusyServers (subJob q n) - totalBusyServers q) := by ring
      rw [heq, abs_neg]; exact hb

private lemma lem_ssc_super_upward_rate {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ)
    (hprob : IsJFSQRouting μ prob)
    (hidle_of_ge : ∀ q : QueueState N b,
      (1 / (6 * μ ⟨0, lt_trans zero_lt_one hsup.hN⟩)) * (N : ℝ) ^ (1 - α) ≤
        superHWLyapunov α (kSuper r b (μ ⟨0, lt_trans zero_lt_one hsup.hN⟩) ε) q →
      ∃ m : Fin N, (q m : ℕ) = 0)
    (q : QueueState N b) (A : Finset (QueueState N b))
    (hq : (1 / (6 * μ ⟨0, lt_trans zero_lt_one hsup.hN⟩)) * (N : ℝ) ^ (1 - α) <
      superHWLyapunov α (kSuper r b (μ ⟨0, lt_trans zero_lt_one hsup.hN⟩) ε) q)
    (hA : ∀ q' ∈ A,
      superHWLyapunov α (kSuper r b (μ ⟨0, lt_trans zero_lt_one hsup.hN⟩) ε) q <
        superHWLyapunov α (kSuper r b (μ ⟨0, lt_trans zero_lt_one hsup.hN⟩) ε) q') :
    ∑ q' ∈ A, jfsqRateKernel lam μ prob q q' ≤ (N : ℝ) := by
  classical
  let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
  let k := kSuper r b μ₁ ε
  obtain ⟨m₀, hm₀⟩ := hidle_of_ge q hq.le
  have hterm : ∀ q' ∈ A, jfsqRateKernel lam μ prob q q' ≤
      ∑ n : Fin N, if q' = subJob q n then μ n else 0 := fun q' hq' ↦ by
    have hlt := hA q' hq'
    have hne : q ≠ q' := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rw [jfsqRateKernel_apply_of_ne lam μ prob hne]
    have harr0 : (∑ n : Fin N, if q' = addJob q n then lam * N * prob q n else 0) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with heq
      · subst heq
        by_cases hp : prob q n = 0
        · simp [hp]
        · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
          have hn_le := hprob.shortest q n m₀ hp_pos
          have hn0 : (q n : ℕ) = 0 := by omega
          have hw_eq := totalWaitingJobs_addJob_of_zero q hn0
          have hb_eq := totalBusyServers_addJob_of_zero (by have := hsup.hb; omega) q hn0
          have hV_le : superHWLyapunov α k (addJob q n) ≤ superHWLyapunov α k q := by
            dsimp only [superHWLyapunov]
            rw [hw_eq, hb_eq]
            exact min_le_min le_rfl (by linarith)
          linarith
      · rfl
    rw [harr0, zero_add]
  calc ∑ q' ∈ A, jfsqRateKernel lam μ prob q q'
      ≤ ∑ q' ∈ A, ∑ n : Fin N, if q' = subJob q n then μ n else 0 := Finset.sum_le_sum hterm
    _ ≤ ∑ q' : QueueState N b, ∑ n : Fin N, if q' = subJob q n then μ n else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun q' ↦
          Finset.sum_nonneg fun n _ ↦ by split_ifs <;> [exact (hsup.hμ_pos n).le; exact le_rfl]
    _ = ∑ n : Fin N, μ n := by rw [Finset.sum_comm]; simp
    _ = (N : ℝ) := hsup.hμ_sum

private lemma lem_ssc_super_drift {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ)
    (hprob : IsJFSQRouting μ prob)
    (hlog_gt_one : 1 < Real.log (N : ℝ))
    (hidle_of_ge : ∀ q : QueueState N b,
      (1 / (6 * μ ⟨0, lt_trans zero_lt_one hsup.hN⟩)) * (N : ℝ) ^ (1 - α) ≤
        superHWLyapunov α (kSuper r b (μ ⟨0, lt_trans zero_lt_one hsup.hN⟩) ε) q →
      ∃ m : Fin N, (q m : ℕ) = 0)
    (q : QueueState N b)
    (hq : (1 / (6 * μ ⟨0, lt_trans zero_lt_one hsup.hN⟩)) * (N : ℝ) ^ (1 - α) ≤
      superHWLyapunov α (kSuper r b (μ ⟨0, lt_trans zero_lt_one hsup.hN⟩) ε) q) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    ProbabilityTheory.jumpGenerator (jfsqRateKernel lam μ prob)
      (superHWLyapunov α (kSuper r b μ₁ ε)) q ≤
      -(23 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
  intro μ₁
  let k := kSuper r b μ₁ ε
  let c₁ := 1 / (6 * μ₁)
  let γ := 23 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ)
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsup.hN)
  have hα_pos : 0 < α := by linarith [hsup.hα_ge]
  have hlam_pos : 0 < lam := by
    have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hsup.hN) (neg_lt_zero.mpr hα_pos)
    linarith [hsup.hlam]
  have hμ₁_pos : 0 < μ₁ := by linarith [hsup.hμ_one]
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hb_sub_pos : 0 < (b : ℝ) - 1 := by
    have : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    linarith
  have hk_val : ε / ((b : ℝ) - 1) * k = 24 * (r : ℝ) * μ₁ := by
    dsimp only [k, kSuper]
    field_simp [hsup.hε_pos.ne', hb_sub_pos.ne']
  obtain ⟨m₀, hm₀⟩ := hidle_of_ge q hq
  rw [jumpGenerator_jfsqRateKernel_eq]
  have hw_ge_term : ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α) +
      k * (N : ℝ) ^ α * Real.log (N : ℝ)) ≤
      ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
    have hrate_ge : ε * (∑ n : Fin N, if 2 ≤ (q n : ℕ) then (1 : ℝ) else 0) ≤
        ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs
      · simp [hsup.hμ_lower n]
      · simp
    have hw_le := totalWaitingJobs_le_mul_ge_two q
    have h1 : ε / ((b : ℝ) - 1) * totalWaitingJobs q ≤
        ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb_sub_pos]
      nlinarith [hsup.hε_pos]
    have h2 : c₁ * (N : ℝ) ^ (1 - α) ≤
        totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ) :=
      hq.trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg hsup.hε_pos.le hb_sub_pos.le)).trans h1
  by_cases hcase : totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ) ≤
      (N : ℝ) - totalBusyServers q
  · have hVq : superHWLyapunov α k q =
        totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ) := min_eq_left hcase
    have harr_le : ∑ n : Fin N, lam * (N : ℝ) * prob q n *
        (superHWLyapunov α k (addJob q n) - superHWLyapunov α k q) ≤ 0 := by
      refine Finset.sum_nonpos fun n _ ↦ ?_
      by_cases hp : prob q n = 0
      · simp [hp]
      · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
        have hn_le := hprob.shortest q n m₀ hp_pos
        have hn0 : (q n : ℕ) = 0 := by omega
        have hV_le : superHWLyapunov α k (addJob q n) ≤ superHWLyapunov α k q := by
          calc superHWLyapunov α k (addJob q n)
              ≤ totalWaitingJobs (addJob q n) - k * (N : ℝ) ^ α * Real.log (N : ℝ) :=
                min_le_left _ _
            _ = totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ) := by
                rw [totalWaitingJobs_addJob_of_zero q hn0]
            _ = superHWLyapunov α k q := hVq.symm
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hdep_le : ∑ n : Fin N, μ n *
        (superHWLyapunov α k (subJob q n) - superHWLyapunov α k q) ≤
        -(∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hV_le : superHWLyapunov α k (subJob q n) - superHWLyapunov α k q ≤
          if 2 ≤ (q n : ℕ) then (-1 : ℝ) else 0 := by
        calc superHWLyapunov α k (subJob q n) - superHWLyapunov α k q
            ≤ (totalWaitingJobs (subJob q n) - k * (N : ℝ) ^ α * Real.log (N : ℝ)) -
                superHWLyapunov α k q :=
              sub_le_sub_right (min_le_left _ _) _
          _ = totalWaitingJobs (subJob q n) - totalWaitingJobs q := by rw [hVq]; ring
          _ = if 2 ≤ (q n : ℕ) then (-1 : ℝ) else 0 := totalWaitingJobs_subJob_diff q n
      split_ifs with h2
      · simp only [h2, ↓reduceIte] at hV_le
        nlinarith [hsup.hμ_pos n]
      · simp only [h2, ↓reduceIte] at hV_le
        nlinarith [hsup.hμ_pos n]
    have hγ_le : γ ≤ ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α) +
        k * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
      have h1 : ε / ((b : ℝ) - 1) * (k * (N : ℝ) ^ α * Real.log (N : ℝ)) =
          24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
        calc ε / ((b : ℝ) - 1) * (k * (N : ℝ) ^ α * Real.log (N : ℝ))
            = (ε / ((b : ℝ) - 1) * k) * (N : ℝ) ^ α * Real.log (N : ℝ) := by ring
          _ = 24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by rw [hk_val]
      have hnonneg : 0 ≤ ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α)) :=
        mul_nonneg (div_nonneg hsup.hε_pos.le hb_sub_pos.le) (by positivity)
      dsimp only [γ]
      nlinarith [mul_nonneg (Nat.cast_nonneg r)
        (mul_nonneg hμ₁_pos.le (mul_nonneg hNa_pos.le hlog_pos.le))]
    linarith
  · push Not at hcase
    have hVq : superHWLyapunov α k q = (N : ℝ) - totalBusyServers q := min_eq_right hcase.le
    have harr_le : ∑ n : Fin N, lam * (N : ℝ) * prob q n *
        (superHWLyapunov α k (addJob q n) - superHWLyapunov α k q) ≤ -(lam * (N : ℝ)) := by
      have hterm : ∀ n : Fin N,
          lam * (N : ℝ) * prob q n *
              (superHWLyapunov α k (addJob q n) - superHWLyapunov α k q) ≤
            -(lam * (N : ℝ)) * prob q n := by
        intro n
        by_cases hp : prob q n = 0
        · simp [hp]
        · have hp_pos : 0 < prob q n := lt_of_le_of_ne (hprob.nonneg q n) (Ne.symm hp)
          have hn_le := hprob.shortest q n m₀ hp_pos
          have hn0 : (q n : ℕ) = 0 := by omega
          have hb_eq := totalBusyServers_addJob_of_zero (by have := hsup.hb; omega) q hn0
          have hV_le : superHWLyapunov α k (addJob q n) - superHWLyapunov α k q ≤ -1 := by
            dsimp only [superHWLyapunov]
            calc min (totalWaitingJobs (addJob q n) - k * (N : ℝ) ^ α * Real.log (N : ℝ))
                  ((N : ℝ) - totalBusyServers (addJob q n)) -
                  min (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ))
                    ((N : ℝ) - totalBusyServers q)
                ≤ ((N : ℝ) - totalBusyServers (addJob q n)) -
                    min (totalWaitingJobs q - k * (N : ℝ) ^ α * Real.log (N : ℝ))
                      ((N : ℝ) - totalBusyServers q) :=
                  sub_le_sub_right (min_le_right _ _) _
              _ = -1 := by
                  change _ - superHWLyapunov α k q = _
                  rw [hb_eq, hVq]; ring
          exact (mul_le_mul_of_nonneg_left hV_le
            (mul_nonneg (mul_nonneg hlam_pos.le hN_pos.le) (hprob.nonneg q n))).trans_eq (by ring)
      calc ∑ n : Fin N, lam * (N : ℝ) * prob q n *
            (superHWLyapunov α k (addJob q n) - superHWLyapunov α k q)
          ≤ ∑ n : Fin N, -(lam * (N : ℝ)) * prob q n := Finset.sum_le_sum fun n _ ↦ hterm n
        _ = -(lam * (N : ℝ)) * ∑ n : Fin N, prob q n := by rw [← Finset.mul_sum]
        _ = -(lam * (N : ℝ)) := by rw [hprob.sum_eq_one q, mul_one]
    have hdep_le : ∑ n : Fin N, μ n *
        (superHWLyapunov α k (subJob q n) - superHWLyapunov α k q) ≤
        ∑ n : Fin N, if (q n : ℕ) = 1 then μ n else 0 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hV_le : superHWLyapunov α k (subJob q n) - superHWLyapunov α k q ≤
          if (q n : ℕ) = 1 then (1 : ℝ) else 0 := by
        calc superHWLyapunov α k (subJob q n) - superHWLyapunov α k q
            ≤ ((N : ℝ) - totalBusyServers (subJob q n)) - superHWLyapunov α k q :=
              sub_le_sub_right (min_le_right _ _) _
          _ = -(totalBusyServers (subJob q n) - totalBusyServers q) := by rw [hVq]; ring
          _ = if (q n : ℕ) = 1 then (1 : ℝ) else 0 := by
              rw [totalBusyServers_subJob_diff]; split_ifs <;> ring
      split_ifs with h1
      · simp only [h1, ↓reduceIte] at hV_le
        nlinarith [hsup.hμ_pos n]
      · simp only [h1, ↓reduceIte] at hV_le
        nlinarith [hsup.hμ_pos n]
    have hsplit_dep : (∑ n : Fin N, if (q n : ℕ) = 1 then μ n else 0) +
        (∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0) =
        ∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h0 : (q n : ℕ) = 0
      · simp [h0]
      · by_cases h1 : (q n : ℕ) = 1
        · simp [h1]
        · have h2 : 2 ≤ (q n : ℕ) := by omega
          have h1' : 1 ≤ (q n : ℕ) := by omega
          simp [h1, h2, h1']
    have hbusy_le_N : (∑ n : Fin N, if 1 ≤ (q n : ℕ) then μ n else 0) ≤ (N : ℝ) := by
      rw [← hsup.hμ_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact (hsup.hμ_pos n).le
    have hlamN : lam * (N : ℝ) = (N : ℝ) - (N : ℝ) ^ (1 - α) := by
      rw [hsup.hlam, sub_mul, one_mul, sub_eq_add_neg (1 : ℝ),
        Real.rpow_add hN_pos, Real.rpow_one]
      ring
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    have h1 : ε / ((b : ℝ) - 1) * (k * (N : ℝ) ^ α * Real.log (N : ℝ)) =
        24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by
      calc ε / ((b : ℝ) - 1) * (k * (N : ℝ) ^ α * Real.log (N : ℝ))
          = (ε / ((b : ℝ) - 1) * k) * (N : ℝ) ^ α * Real.log (N : ℝ) := by ring
        _ = 24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) := by rw [hk_val]
    have hnonneg : 0 ≤ ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α)) :=
      mul_nonneg (div_nonneg hsup.hε_pos.le hb_sub_pos.le) (by positivity)
    have hN1a_le_Na : (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ α * Real.log (N : ℝ) := by
      have hpow : (N : ℝ) ^ (1 - α) ≤ (N : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hsup.hN.le) (by linarith [hsup.hα_ge])
      calc (N : ℝ) ^ (1 - α)
          ≤ (N : ℝ) ^ α * 1 := by linarith
        _ ≤ (N : ℝ) ^ α * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_gt_one.le hNa_pos.le
    have hsub_le : (N : ℝ) ^ (1 - α) - 24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) ≤ -γ := by
      dsimp only [γ]
      have hprod_ge1 : 1 ≤ (r : ℝ) * μ₁ := by nlinarith [hsup.hμ_one]
      set X : ℝ := (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ)
      have hterm_ge : (N : ℝ) ^ (1 - α) ≤ X := by
        dsimp only [X]; nlinarith [mul_pos hNa_pos hlog_pos]
      have h24 : 24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) = 24 * X := by
        dsimp only [X]; ring
      have h23 : 23 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) = 23 * X := by
        dsimp only [X]; ring
      rw [h24, h23]
      calc (N : ℝ) ^ (1 - α) - 24 * X
          ≤ X - 24 * X := sub_le_sub_right hterm_ge _
        _ = -(23 * X) := by ring
    have hw_ge_split : ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α)) +
        24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ) ≤
        ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := by
      calc ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α)) +
            24 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ)
          = ε / ((b : ℝ) - 1) * (c₁ * (N : ℝ) ^ (1 - α) +
              k * (N : ℝ) ^ α * Real.log (N : ℝ)) := by
              dsimp only [k, kSuper]; field_simp [hsup.hε_pos.ne', hb_sub_pos.ne']
        _ ≤ ∑ n : Fin N, if 2 ≤ (q n : ℕ) then μ n else 0 := hw_ge_term
    linarith [harr_le, hdep_le, hsplit_dep, hbusy_le_N, hw_ge_split, hnonneg, hlamN, hsub_le]

/-- Lemma `\ref{lem:SSC-super}` (`arXiv:2509.23918v1`, Section 3.2):
in the Super-Halfin–Whitt regime under any valid JFSQ routing rule `prob`, with
`k = kSuper r b μ₁ ε` and `c₁ = 1 / (6 μ₁)`,
`ℙ(V(Q) ≥ (11 / 5) c₁ N^{1 - α}) ≤ exp(-2 r log N)`. -/
theorem lem_ssc_super {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ)
    (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper r b μ₁ ε
    let c₁ := 1 / (6 * μ₁)
    (jfsqStationary (lam := lam) (by
        have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast hsup.hN) (neg_lt_zero.mpr (by linarith [hsup.hα_ge]))
        linarith [hsup.hlam])
      hsup.hμ_pos hprob).real
      {q : QueueState N b | (11 / 5) * c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k q} ≤
      Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
  intro μ₁ k c₁
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hsup.hN)
  have hα_pos : 0 < α := by linarith [hsup.hα_ge]
  have hlam_pos : 0 < lam := by
    have hlt : (N : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hsup.hN) (neg_lt_zero.mpr hα_pos)
    linarith [hsup.hlam]
  have hμ₁_ge1 : 1 ≤ μ₁ := hsup.hμ_one
  have hμ₁_pos : 0 < μ₁ := by linarith
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hN_pos _
  have hNa_pos : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hN_pos _
  have hlog_gt_one : 1 < Real.log (N : ℝ) := hsup.hlog_gt_one
  have hN1a_dom : 24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 / ε ≤ (N : ℝ) ^ (1 - α) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := hsup.hr; omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by have := hsup.hb; omega)
    have hden_pos : 0 < 24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
    calc 24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 / ε
        = (μ₁ / ε) * (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) := by ring
      _ ≤ ((N : ℝ) ^ (1 - α) / (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2)) *
            (24 * (r : ℝ) * (b : ℝ) * Real.log (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsup.hμ₁_bound hden_pos.le
      _ = (N : ℝ) ^ (1 - α) := div_mul_cancel₀ _ hden_pos.ne'
  have hN1a_ge12 : 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 - α) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
    have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsup.hb
    have h5ε : 5 * ε ≤ (b : ℝ) := by linarith [hsup.hε_le_one]
    have hlog2 := hsup.hlog_ge_two
    have hlog_sq : 2 * Real.log (N : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
      rw [sq]; nlinarith
    have h1 : 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) * ε ≤
        24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 := by
      calc 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) * ε
          = (24 * (r : ℝ) * μ₁) * (5 * ε) * (2 * Real.log (N : ℝ)) := by ring
        _ ≤ (24 * (r : ℝ) * μ₁) * (b : ℝ) * (2 * Real.log (N : ℝ)) := by
            have hnonneg : 0 ≤ 24 * (r : ℝ) * μ₁ := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5ε hnonneg)
              (by positivity)
        _ = (24 * (r : ℝ) * (b : ℝ) * μ₁) * (2 * Real.log (N : ℝ)) := by ring
        _ ≤ (24 * (r : ℝ) * (b : ℝ) * μ₁) * Real.log (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 := by ring
    have h2 : 240 * (r : ℝ) * μ₁ * Real.log (N : ℝ) ≤
        24 * (r : ℝ) * (b : ℝ) * μ₁ * Real.log (N : ℝ) ^ 2 / ε := by
      rw [le_div_iff₀ hsup.hε_pos]; exact h1
    linarith
  have hidle_of_ge : ∀ q : QueueState N b, c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k q →
      ∃ m : Fin N, (q m : ℕ) = 0 := by
    intro q hq
    have h2 : c₁ * (N : ℝ) ^ (1 - α) ≤ (N : ℝ) - totalBusyServers q := hq.trans (min_le_right _ _)
    have hbusy_lt : totalBusyServers q < (N : ℝ) := by nlinarith
    exact exists_idle_of_totalBusyServers_lt q hbusy_lt
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := hsup.hr; omega)
  let γ : ℝ := 23 * (r : ℝ) * μ₁ * (N : ℝ) ^ α * Real.log (N : ℝ)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let π := jfsqStationary hlam_pos hsup.hμ_pos hprob
  have hprob_π : IsProbabilityMeasure π :=
    isProbabilityMeasure_jfsqStationary hlam_pos hsup.hμ_pos hprob
  have hinv := isJumpInvariant_jfsqStationary hlam_pos hsup.hμ_pos hprob
  let r_step : ℝ := (3 / 5) * c₁ * (N : ℝ) ^ (1 - α)
  have hr_step_nonneg : 0 ≤ r_step := by dsimp only [r_step]; positivity
  have htail := lyapunovDriftTailBound_real
    (hasNonnegOffDiag_jfsqRateKernel hlam_pos.le (fun n ↦ (hsup.hμ_pos n).le) hprob.nonneg)
    hinv hγ_pos le_rfl zero_le_one hN_pos.le
    (fun _ _ hxy hpos ↦ superHWLyapunov_step_le_one α k hxy hpos)
    (fun q A hq hA ↦ lem_ssc_super_upward_rate hsup hprob hidle_of_ge q A hq hA)
    (fun q _ hq ↦ lem_ssc_super_drift hsup hprob hlog_gt_one hidle_of_ge q hq)
    (fun q hq _ ↦ False.elim (hq (Set.mem_univ q)))
    (r := r_step) hr_step_nonneg
  simp only [Set.compl_univ, measureReal_empty, mul_zero, add_zero] at htail
  have hthresh_eq : c₁ * (N : ℝ) ^ (1 - α) + 2 * 1 * r_step =
      (11 / 5) * c₁ * (N : ℝ) ^ (1 - α) := by
    dsimp only [r_step]; ring
  rw [hthresh_eq] at htail
  refine htail.trans ?_
  let y : ℝ := γ / (N : ℝ)
  have hy_eq : y = 23 * (r : ℝ) * μ₁ * Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) := by
    dsimp only [y, γ]
    have hrpow : (N : ℝ) ^ (1 - α) = (N : ℝ) / (N : ℝ) ^ α := by
      rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one, Real.rpow_neg hN_pos.le,
        div_eq_mul_inv]
    rw [hrpow]; field_simp [hN_pos.ne', hNa_pos.ne']
  have hy0 : 0 ≤ y := by dsimp only [y]; positivity
  have hy_le : y ≤ 23 / 240 := by
    rw [hy_eq, div_le_iff₀ hN1a_pos]
    nlinarith
  have hratio : (N : ℝ) * 1 / ((N : ℝ) * 1 + γ) ≤ Real.exp (-(240 / 263 * y)) := by
    have heq : (N : ℝ) * 1 / ((N : ℝ) * 1 + γ) = 1 / (1 + y) := by
      dsimp only [y]; field_simp [hN_pos.ne']
    rw [heq]
    have h1 : 1 / (1 + y) ≤ 1 - 240 / 263 * y := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : y ^ 2 ≤ (23 / 240) * y := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hy_le hy0
      have hexp : (1 - 240 / 263 * y) * (1 + y) = 1 + 23 / 263 * y - 240 / 263 * y ^ 2 := by ring
      rw [hexp]
      linarith
    have h2 : -(240 / 263 * y) + 1 ≤ Real.exp (-(240 / 263 * y)) := Real.add_one_le_exp _
    linarith
  let m : ℕ := ⌊r_step⌋₊
  have hm_gt : r_step - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  calc ((N : ℝ) * 1 / ((N : ℝ) * 1 + γ)) ^ m
      ≤ (Real.exp (-(240 / 263 * y))) ^ m := pow_le_pow_left₀ (by positivity) hratio m
    _ = Real.exp (-(240 / 263 * y) * (m : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsup.hr
        have hrlog_ge1 : 1 ≤ (r : ℝ) * Real.log (N : ℝ) := by nlinarith
        have h1 : (240 / 263 * y) * (r_step - 1) ≤ (240 / 263 * y) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm_gt.le (by positivity)
        have hyr : y * r_step = (23 / 10) * (r : ℝ) * Real.log (N : ℝ) := by
          rw [hy_eq]
          dsimp only [r_step, c₁]
          field_simp [hN1a_pos.ne', hμ₁_pos.ne']
          norm_num
        linarith

/-- Literal `3 c₁ N^{1 - α}` threshold form of Lemma `\ref{lem:SSC-super}` (`arXiv:2509.23918v1`,
Section 3.2): `ℙ(V(Q) ≥ 3 c₁ N^{1 - α}) ≤ exp(-2 r log N)`. -/
theorem lem_ssc_super_three {N b r N₂ : ℕ} {lam α ε : ℝ} {μ : Fin N → ℝ}
    {prob : QueueState N b → Fin N → ℝ}
    (hsup : SuperHWAssumptions N b r N₂ lam α ε μ)
    (hprob : IsJFSQRouting μ prob) :
    let μ₁ := μ ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper r b μ₁ ε
    let c₁ := 1 / (6 * μ₁)
    (jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob).real
      {q : QueueState N b | 3 * c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k q} ≤
      Real.exp (-2 * (r : ℝ) * Real.log (N : ℝ)) := by
  intro μ₁ k c₁
  have hN0 : 0 < N := lt_trans zero_lt_one hsup.hN
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]; have : 0 < μ₁ := by linarith [hsup.hμ_one]
    positivity
  have hN1a_pos : 0 < (N : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN0) _
  have : IsProbabilityMeasure (jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob) :=
    isProbabilityMeasure_jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
  have hsub : {q : QueueState N b | 3 * c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k q} ⊆
      {q : QueueState N b | (11 / 5) * c₁ * (N : ℝ) ^ (1 - α) ≤ superHWLyapunov α k q} := by
    intro q hq
    simp only [Set.mem_ofPred_eq] at hq ⊢
    nlinarith [mul_pos hc₁_pos hN1a_pos]
  exact (measureReal_mono hsub).trans (lem_ssc_super hsup hprob)

end SuperHalfinWhittSSC

end Papers.arxiv_2509_23918
