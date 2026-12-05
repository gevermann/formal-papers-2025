module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kévin Perrot, Sylvain Sené, Léah Tapin,
   "Creation of fixed points in block-parallel Boolean automata networks", arXiv:2505.15499,
   https://arxiv.org/abs/2505.15499. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15499.Counting

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Creation of Fixed Points on Odd Positive Cycles

This module formalizes Theorem 4 (`theorem:mmj_oddn`, Subsection 4.4 `ss:cycle_thm`) of K. Perrot,
S. Sené, and L. Tapin, *Creation of fixed points in block-parallel Boolean automata networks*
(`arXiv:2505.15499`).

## Main definitions

- `Papers.arxiv_2505_15499.oddSchedule`: for `k ≥ 2` and `n = 2k + 1`, the schedule
  `μ_odd = {(0, 1, ..., k - 1), (k, k + 1, 2k, 2k - 1, ..., k + 2)} ∈ BP_{2k+1}`.
- `Papers.arxiv_2505_15499.oddFinalPred`: explicit final predecessor map of
  `f^{(2k+1)+}_{\{μ_odd\}}`.

## Main results

- `numSubsteps_oddSchedule`: `μ_odd` has `k * (k + 1)` substeps.
- `blockParDynamics_posCycleBAN_oddSchedule`: explicit parallelization formula for
  `f^{(2k+1)+}_{\{μ_odd\}}`.
- `theorem_mmj_oddn` (`theorem:mmj_oddn`): for `n = 2k + 1` with `k ≥ 2`, the interaction graph of
  `f^{n+}_{\{μ_odd\}}` has `k` cycles and `f^{n+}_{\{μ_odd\}}` has `2^k` fixed points.
-/

public section

namespace Papers.arxiv_2505_15499

/-! ### Theorem 4 (`theorem:mmj_oddn`): Odd positive cycles `n = 2k + 1`, `k ≥ 2` -/

private def oddBlockA (k : ℕ) : List (Fin (2 * k + 1)) :=
  (List.finRange k).map fun j ↦ ⟨j.val, by omega⟩

private def oddBlockBC (k : ℕ) : List (Fin (2 * k + 1)) :=
  (List.finRange (k + 1)).map fun r ↦
    if h0 : r.val = 0 then ⟨k, by omega⟩
    else if h1 : r.val = 1 then ⟨k + 1, by omega⟩
    else ⟨2 * k + 2 - r.val, by omega⟩

private lemma length_oddBlockA (k : ℕ) : (oddBlockA k).length = k := by
  simp [oddBlockA]

private lemma length_oddBlockBC (k : ℕ) : (oddBlockBC k).length = k + 1 := by
  simp [oddBlockBC]

private lemma mem_oddBlockA_iff {k : ℕ} (i : Fin (2 * k + 1)) :
    i ∈ oddBlockA k ↔ i.val < k := by
  simp only [oddBlockA, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    dsimp only at this
    omega
  · intro hlt
    exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩

private lemma mem_oddBlockBC_iff {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 1)) :
    i ∈ oddBlockBC k ↔ k ≤ i.val := by
  simp only [oddBlockBC, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    split_ifs at hval <;> dsimp only at hval <;> omega
  · intro hge
    by_cases h0 : i.val = k
    · refine ⟨⟨0, by omega⟩, ?_⟩
      ext; simp [h0]
    · by_cases h1 : i.val = k + 1
      · refine ⟨⟨1, by omega⟩, ?_⟩
        ext; simp [h1]
      · refine ⟨⟨2 * k + 2 - i.val, by omega⟩, ?_⟩
        ext
        have hne0 : 2 * k + 2 - i.val ≠ 0 := by omega
        have hne1 : 2 * k + 2 - i.val ≠ 1 := by omega
        simp only [hne0, ↓reduceDIte, hne1]
        omega

private lemma nodup_oddBlockA (k : ℕ) : (oddBlockA k).Nodup := by
  refine (List.nodup_finRange k).map ?_
  intro a b hab
  have hval := congrArg Fin.val hab
  exact Fin.ext hval

private lemma nodup_oddBlockBC {k : ℕ} (hk : 2 ≤ k) : (oddBlockBC k).Nodup := by
  refine (List.nodup_finRange (k + 1)).map ?_
  intro a b hab
  have hval := congrArg Fin.val hab
  dsimp only at hval
  split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)

/-- The block-parallel update schedule
`μ_odd = {(0, 1, ..., k - 1), (k, k + 1, 2k, 2k - 1, ..., k + 2)} ∈ BP_{2k+1}` for `k ≥ 2`. -/
def oddSchedule (k : ℕ) (hk : 2 ≤ k) : BlockParallelSchedule (2 * k + 1) where
  blocks := {oddBlockA k, oddBlockBC k}
  nonempty_mem := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · intro hnil
      have := congrArg List.length hnil
      rw [length_oddBlockA, List.length_nil] at this
      omega
    · intro hnil
      have := congrArg List.length hnil
      rw [length_oddBlockBC, List.length_nil] at this
      omega
  nodup_mem := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact nodup_oddBlockA k
    · exact nodup_oddBlockBC hk
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
    rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
    · exact (hne rfl).elim
    · intro a ha₁ ha₂
      rw [mem_oddBlockA_iff] at ha₁
      rw [mem_oddBlockBC_iff hk] at ha₂
      omega
    · intro a ha₁ ha₂
      rw [mem_oddBlockBC_iff hk] at ha₁
      rw [mem_oddBlockA_iff] at ha₂
      omega
    · exact (hne rfl).elim
  cover := by
    intro i
    by_cases hlt : i.val < k
    · exact ⟨oddBlockA k, Finset.mem_insert_self _ _, (mem_oddBlockA_iff i).mpr hlt⟩
    · exact ⟨oddBlockBC k, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (mem_oddBlockBC_iff hk i).mpr (Nat.le_of_not_lt hlt)⟩

/-- `μ_odd` has `k * (k + 1)` substeps. -/
theorem numSubsteps_oddSchedule {k : ℕ} (hk : 2 ≤ k) :
    (oddSchedule k hk).numSubsteps = k * (k + 1) := by
  rw [BlockParallelSchedule.numSubsteps_eq_lcm]
  have hblocks : (oddSchedule k hk).blocks = {oddBlockA k, oddBlockBC k} := rfl
  rw [hblocks, Finset.lcm_insert, Finset.lcm_singleton, length_oddBlockA, length_oddBlockBC]
  have hcop : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  simp only [normalize_eq]
  exact hcop.lcm_eq_mul

private lemma oddSchedule_upd_A {k : ℕ} (hk : 2 ≤ k) {j : ℕ} (hj : j < k) (t : ℕ) :
    (⟨j, by omega⟩ : Fin (2 * k + 1)) ∈ (oddSchedule k hk).substepBlock t ↔ t % k = j := by
  have hS : oddBlockA k ∈ (oddSchedule k hk).blocks := Finset.mem_insert_self _ _
  have hr : j < (oddBlockA k).length := by rw [length_oddBlockA]; exact hj
  have hget : (oddBlockA k)[j]'hr = ⟨j, by omega⟩ := by
    ext; simp [oddBlockA]
  have hmem := (oddSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_oddBlockA] at hmem

private lemma oddSchedule_upd_k {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    (⟨k, by omega⟩ : Fin (2 * k + 1)) ∈ (oddSchedule k hk).substepBlock t ↔ t % (k + 1) = 0 := by
  have hS : oddBlockBC k ∈ (oddSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hr : 0 < (oddBlockBC k).length := by rw [length_oddBlockBC]; omega
  have hget : (oddBlockBC k)[0]'hr = ⟨k, by omega⟩ := by
    ext; simp [oddBlockBC]
  have hmem := (oddSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_oddBlockBC] at hmem

private lemma oddSchedule_upd_k1 {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    (⟨k + 1, by omega⟩ : Fin (2 * k + 1)) ∈ (oddSchedule k hk).substepBlock t ↔
      t % (k + 1) = 1 := by
  have hS : oddBlockBC k ∈ (oddSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hr : 1 < (oddBlockBC k).length := by rw [length_oddBlockBC]; omega
  have hget : (oddBlockBC k)[1]'hr = ⟨k + 1, by omega⟩ := by
    ext; simp [oddBlockBC]
  have hmem := (oddSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_oddBlockBC] at hmem

private lemma oddSchedule_upd_C {k : ℕ} (hk : 2 ≤ k) {j : ℕ} (hj₁ : k + 2 ≤ j) (hj₂ : j ≤ 2 * k)
    (t : ℕ) :
    (⟨j, by omega⟩ : Fin (2 * k + 1)) ∈ (oddSchedule k hk).substepBlock t ↔
      t % (k + 1) = 2 * k + 2 - j := by
  have hS : oddBlockBC k ∈ (oddSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hr : 2 * k + 2 - j < (oddBlockBC k).length := by
    rw [length_oddBlockBC]; omega
  have hget : (oddBlockBC k)[2 * k + 2 - j]'hr = ⟨j, by omega⟩ := by
    ext
    simp only [oddBlockBC, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hne0 : 2 * k + 2 - j ≠ 0 := by omega
    have hne1 : 2 * k + 2 - j ≠ 1 := by omega
    simp only [hne0, ↓reduceDIte, hne1]
    omega
  have hmem := (oddSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_oddBlockBC] at hmem

/-- The explicit final predecessor map `p_odd` for `f^{(2k+1)+}_{\{μ_odd\}}`. -/
def oddFinalPred (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if i.val < k then ⟨k - 1, by omega⟩
  else if i.val < k + 2 then ⟨k + 2, by omega⟩
  else i

private lemma odd_groupA_uniform {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    ∀ j (hj : j < k),
      substepPred predFin (oddSchedule k hk) ((q + 1) * k) ⟨j, by omega⟩ =
        substepPred predFin (oddSchedule k hk) ((q + 1) * k) ⟨0, by omega⟩ := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) hj
      (oddSchedule_upd_A hk hj) q
    rw [predFin_mk_pos (Nat.succ_pos j) (by omega)] at h1
    have h2 : substepPred predFin (oddSchedule k hk) (q * k + (j + 1)) ⟨j, by omega⟩ =
        substepPred predFin (oddSchedule k hk) ((q + 1) * k) ⟨j, by omega⟩ :=
      substepPred_eq_mul_of_window predFin (oddSchedule k hk) (by omega : j < k)
        (oddSchedule_upd_A hk (by omega))
        (Or.inr ⟨Nat.succ_pos q, by rw [Nat.add_sub_cancel]; omega, by nlinarith⟩)
    exact h1.trans (h2.trans (ih (by omega)))

private lemma odd_groupB_uniform {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨k + 1, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨k, by omega⟩ := by
  have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) (by omega : 1 < k + 1)
    (oddSchedule_upd_k1 hk) q
  rw [predFin_mk_pos (by omega) (by omega)] at h1
  simp only [Nat.add_sub_cancel] at h1
  have h2 : substepPred predFin (oddSchedule k hk) (q * (k + 1) + 1) ⟨k, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨k, by omega⟩ :=
    substepPred_eq_mul_of_window predFin (oddSchedule k hk) (by omega : 0 < k + 1)
      (oddSchedule_upd_k hk) (Or.inr ⟨Nat.succ_pos q, by simp, by nlinarith⟩)
  exact h1.trans h2

private lemma odd_groupC_entry {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨k + 2, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨k + 1, by omega⟩ := by
  have hupd := oddSchedule_upd_C hk (j := k + 2) (le_refl _) (by omega)
  have hr : 2 * k + 2 - (k + 2) = k := by omega
  simp only [hr] at hupd
  have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) (by omega : k < k + 1) hupd q
  rw [predFin_mk_pos (by omega) (by omega)] at h1
  have hsub : k + 2 - 1 = k + 1 := by omega
  simp only [hsub] at h1
  have h2 : substepPred predFin (oddSchedule k hk) (q * (k + 1) + k) ⟨k + 1, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨k + 1, by omega⟩ :=
    substepPred_eq_mul_of_window predFin (oddSchedule k hk) (by omega : 1 < k + 1)
      (oddSchedule_upd_k1 hk) (Or.inr ⟨Nat.succ_pos q, by simp; omega, by nlinarith⟩)
  exact h1.trans h2

private lemma odd_groupC_step {k : ℕ} (hk : 2 ≤ k) (q : ℕ) {a : ℕ}
    (ha₁ : k + 2 < a) (ha₂ : a ≤ 2 * k) :
    substepPred predFin (oddSchedule k hk) ((q + 1) * (k + 1)) ⟨a, by omega⟩ =
      substepPred predFin (oddSchedule k hk) (q * (k + 1)) ⟨a - 1, by omega⟩ := by
  have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) (by omega : 2 * k + 2 - a < k + 1)
    (oddSchedule_upd_C hk (by omega) ha₂) q
  rw [predFin_mk_pos (by omega) (by omega)] at h1
  have h2 : substepPred predFin (oddSchedule k hk) (q * (k + 1) + (2 * k + 2 - a))
      ⟨a - 1, by omega⟩ =
      substepPred predFin (oddSchedule k hk) (q * (k + 1)) ⟨a - 1, by omega⟩ := by
    apply substepPred_eq_mul_of_window predFin (oddSchedule k hk)
      (by omega : 2 * k + 2 - (a - 1) < k + 1) (oddSchedule_upd_C hk (by omega) (by omega))
    rcases q with _ | q'
    · left; exact ⟨rfl, by omega⟩
    · right
      refine ⟨Nat.succ_pos q', ?_, ?_⟩
      · rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega
      · omega
  exact h1.trans h2

private lemma odd_groupC_shift {k : ℕ} (hk : 2 ≤ k) (c : ℕ) :
    ∀ (a b : ℕ), k + 2 + c ≤ a → (ha₂ : a ≤ 2 * k) → c ≤ b →
      substepPred predFin (oddSchedule k hk) (b * (k + 1)) ⟨a, by omega⟩ =
        substepPred predFin (oddSchedule k hk) ((b - c) * (k + 1)) ⟨a - c, by omega⟩ := by
  induction c with
  | zero => intro a b _ _ _; rfl
  | succ c ih =>
    intro a b ha₁ ha₂ hcb
    rcases b with _ | b'
    · omega
    · rw [odd_groupC_step hk b' (by omega) ha₂, ih (a - 1) b' (by omega) (by omega) (by omega)]
      congr 1
      · congr 1; omega
      · ext; dsimp only; omega

private lemma odd_groupA_bdy_main {k : ℕ} (hk : 2 ≤ k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k - 1) :
    substepPred predFin (oddSchedule k hk) (i * k) ⟨0, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((i - 1) * (k + 1)) ⟨2 * k, by omega⟩ := by
  rcases i with _ | q
  · omega
  · simp only [Nat.add_sub_cancel]
    have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) (by omega : 0 < k)
      (oddSchedule_upd_A hk (by omega : 0 < k)) q
    have hpred : predFin (⟨0, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ :=
      predFin_zero (by omega)
    rw [hpred] at h1
    simp only [Nat.add_zero] at h1
    have hupd := oddSchedule_upd_C hk (j := 2 * k) (by omega) (le_refl _)
    have hr : 2 * k + 2 - 2 * k = 2 := by omega
    simp only [hr] at hupd
    have h2 : substepPred predFin (oddSchedule k hk) (q * k) ⟨2 * k, by omega⟩ =
        substepPred predFin (oddSchedule k hk) (q * (k + 1)) ⟨2 * k, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (oddSchedule k hk) (by omega : 2 < k + 1) hupd
      rcases q with _ | q'
      · left; exact ⟨rfl, by omega⟩
      · right
        have hsub : k - 1 + 1 = k := by omega
        refine ⟨Nat.succ_pos q', ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; nlinarith
        · nlinarith
    exact h1.trans h2

private lemma odd_groupA_bdy_last {k : ℕ} (hk : 2 ≤ k) :
    substepPred predFin (oddSchedule k hk) ((k + 1) * k) ⟨0, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((k - 1) * (k + 1)) ⟨2 * k, by omega⟩ := by
  have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) (by omega : 0 < k)
    (oddSchedule_upd_A hk (by omega : 0 < k)) k
  have hpred : predFin (⟨0, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ :=
    predFin_zero (by omega)
  rw [hpred] at h1
  simp only [Nat.add_zero] at h1
  have hupd := oddSchedule_upd_C hk (j := 2 * k) (by omega) (le_refl _)
  have hr : 2 * k + 2 - 2 * k = 2 := by omega
  simp only [hr] at hupd
  have h2 : substepPred predFin (oddSchedule k hk) (k * k) ⟨2 * k, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((k - 1) * (k + 1)) ⟨2 * k, by omega⟩ := by
    apply substepPred_eq_mul_of_window predFin (oddSchedule k hk) (by omega : 2 < k + 1) hupd
    right
    refine ⟨by omega, ?_, ?_⟩
    · rcases k with _ | _ | k'
      · omega
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    · rcases k with _ | k'
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
  exact h1.trans h2

private lemma odd_groupB_bdy {k : ℕ} (hk : 2 ≤ k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k) :
    substepPred predFin (oddSchedule k hk) (i * (k + 1)) ⟨k, by omega⟩ =
      substepPred predFin (oddSchedule k hk) ((i - 1) * k) ⟨k - 1, by omega⟩ := by
  rcases i with _ | q
  · omega
  · simp only [Nat.add_sub_cancel]
    have h1 := substepPred_cycle_succ predFin (oddSchedule k hk) (by omega : 0 < k + 1)
      (oddSchedule_upd_k hk) q
    rw [predFin_mk_pos (by omega) (by omega)] at h1
    simp only [Nat.add_zero] at h1
    have h2 : substepPred predFin (oddSchedule k hk) (q * (k + 1)) ⟨k - 1, by omega⟩ =
        substepPred predFin (oddSchedule k hk) (q * k) ⟨k - 1, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (oddSchedule k hk) (by omega : k - 1 < k)
        (oddSchedule_upd_A hk (by omega : k - 1 < k))
      rcases q with _ | q'
      · left; exact ⟨rfl, by omega⟩
      · right
        have hsub : k - 1 + 1 = k := by omega
        refine ⟨Nat.succ_pos q', ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]; nlinarith
        · nlinarith
    exact h1.trans h2

private lemma substepPred_oddSchedule_final {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 1)) :
    substepPred predFin (oddSchedule k hk) (k * (k + 1)) i = oddFinalPred k hk i := by
  set P := substepPred predFin (oddSchedule k hk)
  have hmul : k * (k + 1) = (k + 1) * k := Nat.mul_comm k (k + 1)
  by_cases hiA : i.val < k
  · simp only [oddFinalPred, hiA, ↓reduceIte]
    have hA : P ((k + 1) * k) i = P ((k + 1) * k) ⟨0, by omega⟩ := odd_groupA_uniform hk k i.val hiA
    calc
      P (k * (k + 1)) i = P ((k + 1) * k) ⟨0, by omega⟩ := by rw [hmul]; exact hA
      _ = P ((k - 1) * (k + 1)) ⟨2 * k, by omega⟩ := odd_groupA_bdy_last hk
      _ = P (((k - 1) - (k - 2)) * (k + 1)) ⟨2 * k - (k - 2), by omega⟩ :=
        odd_groupC_shift hk (k - 2) (2 * k) (k - 1) (by omega) (le_refl _) (by omega)
      _ = P (1 * (k + 1)) ⟨k + 2, by omega⟩ := by
        congr 1
        · congr 1; omega
        · ext; dsimp only; omega
      _ = P (1 * (k + 1)) ⟨k + 1, by omega⟩ := odd_groupC_entry hk 0
      _ = P (1 * (k + 1)) ⟨k, by omega⟩ := odd_groupB_uniform hk 0
      _ = P ((1 - 1) * k) ⟨k - 1, by omega⟩ := odd_groupB_bdy hk (le_refl 1) (by omega)
      _ = ⟨k - 1, by omega⟩ := by simp [P]
  · by_cases hiB : i.val < k + 2
    · simp only [oddFinalPred, hiA, hiB, ↓reduceIte]
      have hBi : P (k * (k + 1)) i = P (k * (k + 1)) ⟨k, by omega⟩ := by
        have hcase : i.val = k ∨ i.val = k + 1 := by omega
        rcases hcase with h | h
        · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext h
          rw [hi_eq]
        · have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext h
          rw [hi_eq]
          have hkk : k * (k + 1) = ((k - 1) + 1) * (k + 1) := by congr 1; omega
          rw [hkk]
          exact odd_groupB_uniform hk (k - 1)
      have hk1_eq : (k - 1) * k = ((k - 2) + 1) * k := by congr 1; omega
      calc
        P (k * (k + 1)) i = P (k * (k + 1)) ⟨k, by omega⟩ := hBi
        _ = P ((k - 1) * k) ⟨k - 1, by omega⟩ := odd_groupB_bdy hk (by omega) (le_refl k)
        _ = P ((k - 1) * k) ⟨0, by omega⟩ := by
          rw [hk1_eq]
          exact odd_groupA_uniform hk (k - 2) (k - 1) (by omega)
        _ = P ((k - 2) * (k + 1)) ⟨2 * k, by omega⟩ := by
          have h := odd_groupA_bdy_main hk (i := k - 1) (by omega) (le_refl _)
          have hsub : k - 1 - 1 = k - 2 := by omega
          rwa [hsub] at h
        _ = P (((k - 2) - (k - 2)) * (k + 1)) ⟨2 * k - (k - 2), by omega⟩ :=
          odd_groupC_shift hk (k - 2) (2 * k) (k - 2) (by omega) (le_refl _) (le_refl _)
        _ = P 0 ⟨k + 2, by omega⟩ := by
          congr 1
          · simp
          · ext; dsimp only; omega
        _ = ⟨k + 2, by omega⟩ := substepPred_zero _ _ _
    · simp only [oddFinalPred, hiA, hiB, ↓reduceIte]
      have hj₁ : k + 2 ≤ i.val := by omega
      have hj₂ : i.val ≤ 2 * k := by omega
      set m := 2 * k + 2 - i.val
      have hm₁ : 2 ≤ m := by omega
      have hm₂ : m ≤ k := by omega
      have hshift1 := odd_groupC_shift hk (i.val - (k + 2)) i.val k (by omega) hj₂ (by omega)
      have hsub1 : k - (i.val - (k + 2)) = m := by omega
      have hsub2 : i.val - (i.val - (k + 2)) = k + 2 := by omega
      have hm_succ : m * (k + 1) = ((m - 1) + 1) * (k + 1) := by congr 1; omega
      have hm1_succ : (m - 1) * k = ((m - 2) + 1) * k := by congr 1; omega
      calc
        P (k * (k + 1)) i = P (m * (k + 1)) ⟨k + 2, by omega⟩ := by
          refine hshift1.trans ?_
          congr 1
          · rw [hsub1]
          · ext; dsimp only; exact hsub2
        _ = P (m * (k + 1)) ⟨k + 1, by omega⟩ := by
          rw [hm_succ]
          exact odd_groupC_entry hk (m - 1)
        _ = P (m * (k + 1)) ⟨k, by omega⟩ := by
          rw [hm_succ]
          exact odd_groupB_uniform hk (m - 1)
        _ = P ((m - 1) * k) ⟨k - 1, by omega⟩ := odd_groupB_bdy hk (by omega) hm₂
        _ = P ((m - 1) * k) ⟨0, by omega⟩ := by
          rw [hm1_succ]
          exact odd_groupA_uniform hk (m - 2) (k - 1) (by omega)
        _ = P ((m - 2) * (k + 1)) ⟨2 * k, by omega⟩ := by
          have h := odd_groupA_bdy_main hk (i := m - 1) (by omega) (by omega)
          have hsub : m - 1 - 1 = m - 2 := by omega
          rwa [hsub] at h
        _ = P (((m - 2) - (m - 2)) * (k + 1)) ⟨2 * k - (m - 2), by omega⟩ :=
          odd_groupC_shift hk (m - 2) (2 * k) (m - 2) (by omega) (le_refl _) (le_refl _)
        _ = P 0 i := by
          congr 1
          · simp
          · ext; dsimp only; omega
        _ = i := substepPred_zero _ _ _

/-- Explicit parallelization formula for `f^{(2k+1)+}_{\{μ_odd\}}` (`k ≥ 2`). -/
theorem blockParDynamics_posCycleBAN_oddSchedule {k : ℕ} (hk : 2 ≤ k)
    (x : Config (2 * k + 1)) (i : Fin (2 * k + 1)) :
    blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk) x i =
      x (oddFinalPred k hk i) := by
  rw [blockParDynamics_eq_substep, numSubsteps_oddSchedule hk,
    blockParSubstep_eq_substepPred (f := posCycleBAN (2 * k + 1)) (pred := predFin)
      (fun y j ↦ posCycleBAN_apply y j),
    substepPred_oddSchedule_final hk i]

/-- **Theorem 4 (`theorem:mmj_oddn`)**: Let `n = 2k + 1` for some `k ≥ 2`, and
`μ_odd = {(0, 1, ..., k - 1), (k, k + 1, 2k, 2k - 1, ..., k + 2)}`. Then the interaction graph of
`f^{n+}_{\{μ_odd\}}` has `k` cycles, and `f^{n+}_{\{μ_odd\}}` has `2^k` fixed points. -/
theorem theorem_mmj_oddn {k : ℕ} (hk : 2 ≤ k) :
    cycleCount (interactionGraph (blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk))) =
      k ∧
    Nat.card (Function.fixedPoints
      (blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk))) = 2 ^ k := by
  have hf : ∀ x i,
      blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk) x i = x (oddFinalPred k hk i) :=
    blockParDynamics_posCycleBAN_oddSchedule hk
  have hG : interactionGraph (blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk)) =
      funcDigraph (oddFinalPred k hk) := interactionGraph_eq_funcDigraph hf
  have hidem : ∀ i : Fin (2 * k + 1), oddFinalPred k hk (oddFinalPred k hk i) =
      oddFinalPred k hk i := by
    intro i
    by_cases h1 : i.val < k
    · have hk1 : k - 1 < k := by omega
      simp [oddFinalPred, h1, hk1]
    · by_cases h2 : i.val < k + 2
      · have hk2a : ¬(k + 2 < k) := by omega
        simp [oddFinalPred, h1, h2, hk2a]
      · simp [oddFinalPred, h1, h2]
  have hcyc : cycleCount (interactionGraph
      (blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk))) = k := by
    rw [hG, cycleCount_funcDigraph_of_idempotent hidem]
    let e : Fin k ≃ Function.fixedPoints (oddFinalPred k hk) :=
      { toFun := fun r ↦
          if hr : r.val = 0 then
            ⟨⟨k - 1, by omega⟩, by
              change oddFinalPred k hk ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩
              simp only [oddFinalPred]
              have hlt : k - 1 < k := by omega
              simp [hlt]⟩
          else
            ⟨⟨k + 1 + r.val, by omega⟩, by
              change oddFinalPred k hk ⟨k + 1 + r.val, by omega⟩ = ⟨k + 1 + r.val, by omega⟩
              simp only [oddFinalPred]
              have h1 : ¬(k + 1 + r.val < k) := by omega
              have h2 : ¬(k + 1 + r.val < k + 2) := by omega
              simp [h1, h2]⟩
        invFun := fun v ↦
          if hv : v.1.val = k - 1 then ⟨0, by omega⟩
          else ⟨v.1.val - (k + 1), by
            have hfix : oddFinalPred k hk v.1 = v.1 := v.2
            simp only [oddFinalPred] at hfix
            split_ifs at hfix with h1 h2
            · have := congrArg Fin.val hfix; dsimp only at this; omega
            · have := congrArg Fin.val hfix; dsimp only at this; omega
            · omega⟩
        left_inv := fun r ↦ by
          by_cases hr : r.val = 0
          · simp only [hr, ↓reduceDIte]
            exact Fin.ext hr.symm
          · simp only [hr, ↓reduceDIte]
            have hne : k + 1 + r.val ≠ k - 1 := by omega
            simp only [hne, ↓reduceDIte]
            ext; dsimp only; omega
        right_inv := fun ⟨v, hv⟩ ↦ by
          have hfix : oddFinalPred k hk v = v := hv
          simp only [oddFinalPred] at hfix
          by_cases h1 : v.val < k
          · simp only [h1, ↓reduceIte] at hfix
            have hv_eq : v.val = k - 1 := by
              have := congrArg Fin.val hfix; dsimp only at this; omega
            simp only [hv_eq, ↓reduceDIte]
            ext; exact hv_eq.symm
          · by_cases h2 : v.val < k + 2
            · simp only [h1, h2, ↓reduceIte] at hfix
              have := congrArg Fin.val hfix; dsimp only at this; omega
            · have hne : v.val ≠ k - 1 := by omega
              have hne0 : v.val - (k + 1) ≠ 0 := by omega
              simp only [hne, ↓reduceDIte, hne0]
              ext; dsimp only; omega }
    rw [← Nat.card_congr e, Nat.card_fin]
  have hfp := (card_fixedPoints_and_cycleCount_of_copy
    (f := blockParDynamics (posCycleBAN (2 * k + 1)) (oddSchedule k hk))
    (fun i ↦ ⟨oddFinalPred k hk i, fun x ↦ hf x i⟩)).2
  rw [hcyc] at hfp
  exact ⟨hcyc, hfp⟩

end Papers.arxiv_2505_15499
