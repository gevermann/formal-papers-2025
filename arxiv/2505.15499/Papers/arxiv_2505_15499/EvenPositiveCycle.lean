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

import Papers.arxiv_2505_15499.OddPositiveCycle
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Creation of Fixed Points on Even Positive Cycles and Unified Exponential Bound

This module formalizes Theorem 5 (`theorem:mmj_evenn`, Subsection 4.4 `ss:cycle_thm`), the unified
exponential bound in Section 5 (`s:conc`), and a sharpness witness for `k = 3` of K. Perrot,
S. Sené, and L. Tapin, *Creation of fixed points in block-parallel Boolean automata networks*
(`arXiv:2505.15499`).

## Main definitions

- `Papers.arxiv_2505_15499.evenSchedule`: for `k ≥ 4` and `n = 2k`, the schedule
  `μ_even = {(0), (1, ..., k - 1), (k, 2k - 1, k + 1, 2k - 2, ..., k + 2)} ∈ BP_{2k}`.
- `Papers.arxiv_2505_15499.evenFinalPred`: explicit final predecessor map of
  `f^{(2k)+}_{\{μ_even\}}`.

## Main results

- `numSubsteps_evenSchedule`: `μ_even` has `k * (k - 1)` substeps.
- `blockParDynamics_posCycleBAN_evenSchedule`: explicit parallelization formula for
  `f^{(2k)+}_{\{μ_even\}}`.
- `theorem_mmj_evenn` (`theorem:mmj_evenn`): for `n = 2k` with `k ≥ 4`, the interaction graph of
  `f^{n+}_{\{μ_even\}}` has `k - 1` cycles and `f^{n+}_{\{μ_even\}}` has `2^{k-1}` fixed points.
- `exists_blockParallelSchedule_posCycleBAN_exp`: unified exponential creation bound
  `2^{\\lfloor (n - 1) / 2 \\rfloor}` for all odd `n ≥ 5` and even `n ≥ 8`.
- `evenSchedule_k3_sharpness`: sharpness witness at `k = 3` (`n = 6`, `1` cycle).
-/

public section

namespace Papers.arxiv_2505_15499

/-! ### Theorem 5 (`theorem:mmj_evenn`): Even positive cycles `n = 2k`, `k ≥ 4` -/

private def evenBlockA (k : ℕ) (hk : 4 ≤ k) : List (Fin (2 * k)) :=
  [⟨0, by omega⟩]

private def evenBlockB (k : ℕ) : List (Fin (2 * k)) :=
  (List.finRange (k - 1)).map fun j ↦ ⟨j.val + 1, by omega⟩

private def evenBlockCD (k : ℕ) (hk : 4 ≤ k) : List (Fin (2 * k)) :=
  (List.finRange k).map fun r ↦
    if h0 : r.val = 0 then ⟨k, by omega⟩
    else if h1 : r.val = 1 then ⟨2 * k - 1, by omega⟩
    else if h2 : r.val = 2 then ⟨k + 1, by omega⟩
    else ⟨2 * k + 1 - r.val, by omega⟩

private lemma length_evenBlockA {k : ℕ} (hk : 4 ≤ k) : (evenBlockA k hk).length = 1 := by
  rfl

private lemma length_evenBlockB (k : ℕ) : (evenBlockB k).length = k - 1 := by
  simp [evenBlockB]

private lemma length_evenBlockCD {k : ℕ} (hk : 4 ≤ k) : (evenBlockCD k hk).length = k := by
  simp [evenBlockCD]

private lemma mem_evenBlockA_iff {k : ℕ} (hk : 4 ≤ k) (i : Fin (2 * k)) :
    i ∈ evenBlockA k hk ↔ i.val = 0 := by
  simp [evenBlockA, Fin.ext_iff]

private lemma mem_evenBlockB_iff {k : ℕ} (i : Fin (2 * k)) :
    i ∈ evenBlockB k ↔ 1 ≤ i.val ∧ i.val < k := by
  simp only [evenBlockB, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    dsimp only at this
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    ext; dsimp only; omega

private lemma mem_evenBlockCD_iff {k : ℕ} (hk : 4 ≤ k) (i : Fin (2 * k)) :
    i ∈ evenBlockCD k hk ↔ k ≤ i.val := by
  simp only [evenBlockCD, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, hr⟩
    have hval := congrArg Fin.val hr
    split_ifs at hval <;> dsimp only at hval <;> omega
  · intro hge
    by_cases h0 : i.val = k
    · refine ⟨⟨0, by omega⟩, ?_⟩; ext; simp [h0]
    · by_cases h1 : i.val = 2 * k - 1
      · refine ⟨⟨1, by omega⟩, ?_⟩; ext; simp [h1]
      · by_cases h2 : i.val = k + 1
        · refine ⟨⟨2, by omega⟩, ?_⟩; ext; simp [h2]
        · refine ⟨⟨2 * k + 1 - i.val, by omega⟩, ?_⟩
          ext
          have hne0 : 2 * k + 1 - i.val ≠ 0 := by omega
          have hne1 : 2 * k + 1 - i.val ≠ 1 := by omega
          have hne2 : 2 * k + 1 - i.val ≠ 2 := by omega
          simp only [hne0, hne1, hne2, ↓reduceDIte]
          omega

private lemma nodup_evenBlockB (k : ℕ) : (evenBlockB k).Nodup := by
  refine (List.nodup_finRange (k - 1)).map ?_
  intro a b hab
  have hval := congrArg Fin.val hab
  dsimp only at hval
  exact Fin.ext (by omega)

private lemma nodup_evenBlockCD {k : ℕ} (hk : 4 ≤ k) : (evenBlockCD k hk).Nodup := by
  refine (List.nodup_finRange k).map ?_
  intro a b hab
  have hval := congrArg Fin.val hab
  dsimp only at hval
  split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)

/-- The block-parallel update schedule
`μ_even = {(0), (1, ..., k - 1), (k, 2k - 1, k + 1, 2k - 2, ..., k + 2)} ∈ BP_{2k}` for `k ≥ 4`. -/
def evenSchedule (k : ℕ) (hk : 4 ≤ k) : BlockParallelSchedule (2 * k) where
  blocks := {evenBlockA k hk, evenBlockB k, evenBlockCD k hk}
  nonempty_mem := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · simp [evenBlockA]
    · intro hnil
      have := congrArg List.length hnil
      rw [length_evenBlockB, List.length_nil] at this
      omega
    · intro hnil
      have := congrArg List.length hnil
      rw [length_evenBlockCD hk, List.length_nil] at this
      omega
  nodup_mem := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · simp [evenBlockA]
    · exact nodup_evenBlockB k
    · exact nodup_evenBlockCD hk
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
    rcases hS₁ with rfl | rfl | rfl <;> rcases hS₂ with rfl | rfl | rfl
    · exact (hne rfl).elim
    · intro a ha₁ ha₂
      rw [mem_evenBlockA_iff hk] at ha₁; rw [mem_evenBlockB_iff] at ha₂; omega
    · intro a ha₁ ha₂
      rw [mem_evenBlockA_iff hk] at ha₁; rw [mem_evenBlockCD_iff hk] at ha₂; omega
    · intro a ha₁ ha₂
      rw [mem_evenBlockB_iff] at ha₁; rw [mem_evenBlockA_iff hk] at ha₂; omega
    · exact (hne rfl).elim
    · intro a ha₁ ha₂
      rw [mem_evenBlockB_iff] at ha₁; rw [mem_evenBlockCD_iff hk] at ha₂; omega
    · intro a ha₁ ha₂
      rw [mem_evenBlockCD_iff hk] at ha₁; rw [mem_evenBlockA_iff hk] at ha₂; omega
    · intro a ha₁ ha₂
      rw [mem_evenBlockCD_iff hk] at ha₁; rw [mem_evenBlockB_iff] at ha₂; omega
    · exact (hne rfl).elim
  cover := by
    intro i
    by_cases h0 : i.val = 0
    · exact ⟨evenBlockA k hk, Finset.mem_insert_self _ _, (mem_evenBlockA_iff hk i).mpr h0⟩
    · by_cases hlt : i.val < k
      · exact ⟨evenBlockB k, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          (mem_evenBlockB_iff i).mpr ⟨by omega, hlt⟩⟩
      · exact ⟨evenBlockCD k hk,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          (mem_evenBlockCD_iff hk i).mpr (Nat.le_of_not_lt hlt)⟩

/-- `μ_even` has `k * (k - 1)` substeps. -/
theorem numSubsteps_evenSchedule {k : ℕ} (hk : 4 ≤ k) :
    (evenSchedule k hk).numSubsteps = k * (k - 1) := by
  rw [BlockParallelSchedule.numSubsteps_eq_lcm]
  have hblocks : (evenSchedule k hk).blocks = {evenBlockA k hk, evenBlockB k, evenBlockCD k hk} :=
    rfl
  rw [hblocks, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton,
    length_evenBlockA hk, length_evenBlockB, length_evenBlockCD hk]
  simp only [normalize_eq]
  change Nat.lcm 1 (Nat.lcm (k - 1) k) = k * (k - 1)
  rw [Nat.lcm_one_left]
  have hcop : Nat.Coprime (k - 1) k := by
    have heq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [heq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (k - 1))
  rw [hcop.lcm_eq_mul, Nat.mul_comm]

private lemma evenSchedule_upd_0 {k : ℕ} (hk : 4 ≤ k) (t : ℕ) :
    (⟨0, by omega⟩ : Fin (2 * k)) ∈ (evenSchedule k hk).substepBlock t := by
  have hS : evenBlockA k hk ∈ (evenSchedule k hk).blocks := Finset.mem_insert_self _ _
  have hmem := (evenSchedule k hk).mem_substepBlock_iff_of_mem hS (r := 0) (by simp [evenBlockA]) t
  simpa [evenBlockA] using hmem.mpr (Nat.mod_one t)

private lemma evenSchedule_upd_B {k : ℕ} (hk : 4 ≤ k) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j < k) (t : ℕ) :
    (⟨j, by omega⟩ : Fin (2 * k)) ∈ (evenSchedule k hk).substepBlock t ↔ t % (k - 1) = j - 1 := by
  have hS : evenBlockB k ∈ (evenSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hr : j - 1 < (evenBlockB k).length := by rw [length_evenBlockB]; omega
  have hget : (evenBlockB k)[j - 1]'hr = ⟨j, by omega⟩ := by
    ext
    simp only [evenBlockB, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    omega
  have hmem := (evenSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_evenBlockB] at hmem

private lemma evenSchedule_upd_k {k : ℕ} (hk : 4 ≤ k) (t : ℕ) :
    (⟨k, by omega⟩ : Fin (2 * k)) ∈ (evenSchedule k hk).substepBlock t ↔ t % k = 0 := by
  have hS : evenBlockCD k hk ∈ (evenSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hr : 0 < (evenBlockCD k hk).length := by rw [length_evenBlockCD hk]; omega
  have hget : (evenBlockCD k hk)[0]'hr = ⟨k, by omega⟩ := by ext; simp [evenBlockCD]
  have hmem := (evenSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_evenBlockCD hk] at hmem

private lemma evenSchedule_upd_2k1 {k : ℕ} (hk : 4 ≤ k) (t : ℕ) :
    (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) ∈ (evenSchedule k hk).substepBlock t ↔ t % k = 1 := by
  have hS : evenBlockCD k hk ∈ (evenSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hr : 1 < (evenBlockCD k hk).length := by rw [length_evenBlockCD hk]; omega
  have hget : (evenBlockCD k hk)[1]'hr = ⟨2 * k - 1, by omega⟩ := by ext; simp [evenBlockCD]
  have hmem := (evenSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_evenBlockCD hk] at hmem

private lemma evenSchedule_upd_k1 {k : ℕ} (hk : 4 ≤ k) (t : ℕ) :
    (⟨k + 1, by omega⟩ : Fin (2 * k)) ∈ (evenSchedule k hk).substepBlock t ↔ t % k = 2 := by
  have hS : evenBlockCD k hk ∈ (evenSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hr : 2 < (evenBlockCD k hk).length := by rw [length_evenBlockCD hk]; omega
  have hget : (evenBlockCD k hk)[2]'hr = ⟨k + 1, by omega⟩ := by ext; simp [evenBlockCD]
  have hmem := (evenSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_evenBlockCD hk] at hmem

private lemma evenSchedule_upd_D_inner {k : ℕ} (hk : 4 ≤ k) {j : ℕ}
    (hj₁ : k + 2 ≤ j) (hj₂ : j ≤ 2 * k - 2) (t : ℕ) :
    (⟨j, by omega⟩ : Fin (2 * k)) ∈ (evenSchedule k hk).substepBlock t ↔
      t % k = 2 * k + 1 - j := by
  have hS : evenBlockCD k hk ∈ (evenSchedule k hk).blocks :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hr : 2 * k + 1 - j < (evenBlockCD k hk).length := by
    rw [length_evenBlockCD hk]; omega
  have hget : (evenBlockCD k hk)[2 * k + 1 - j]'hr = ⟨j, by omega⟩ := by
    ext
    simp only [evenBlockCD, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hne0 : 2 * k + 1 - j ≠ 0 := by omega
    have hne1 : 2 * k + 1 - j ≠ 1 := by omega
    have hne2 : 2 * k + 1 - j ≠ 2 := by omega
    simp only [hne0, hne1, hne2, ↓reduceDIte]
    omega
  have hmem := (evenSchedule k hk).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_evenBlockCD hk] at hmem

/-- The explicit final predecessor map `p_even` for `f^{(2k)+}_{\{μ_even\}}`. -/
def evenFinalPred (k : ℕ) (hk : 4 ≤ k) (i : Fin (2 * k)) : Fin (2 * k) :=
  if i.val = 0 then ⟨0, by omega⟩
  else if i.val < k then ⟨k - 1, by omega⟩
  else if i.val < k + 2 then ⟨k + 2, by omega⟩
  else if i.val = 2 * k - 1 then ⟨0, by omega⟩
  else i

private lemma even_groupA_step {k : ℕ} (hk : 4 ≤ k) (t : ℕ) :
    substepPred predFin (evenSchedule k hk) (t + 1) ⟨0, by omega⟩ =
      substepPred predFin (evenSchedule k hk) t ⟨2 * k - 1, by omega⟩ := by
  rw [substepPred_succ_of_mem predFin (evenSchedule k hk) (evenSchedule_upd_0 hk t),
    predFin_zero (by omega)]

private lemma even_groupB_uniform {k : ℕ} (hk : 4 ≤ k) (q : ℕ) :
    ∀ j (hj : j < k - 1),
      substepPred predFin (evenSchedule k hk) ((q + 1) * (k - 1)) ⟨j + 1, by omega⟩ =
        substepPred predFin (evenSchedule k hk) ((q + 1) * (k - 1)) ⟨1, by omega⟩ := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hupd := evenSchedule_upd_B hk (j := j + 2) (by omega) (by omega)
    have hsub : j + 2 - 1 = j + 1 := by omega
    simp only [hsub] at hupd
    have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) hj hupd q
    rw [predFin_mk_pos (by omega) (by omega)] at h1
    simp only [hsub] at h1
    have hupd' := evenSchedule_upd_B hk (j := j + 1) (by omega) (by omega)
    have hsub' : j + 1 - 1 = j := by omega
    simp only [hsub'] at hupd'
    have h2 : substepPred predFin (evenSchedule k hk) (q * (k - 1) + (j + 1)) ⟨j + 1, by omega⟩ =
        substepPred predFin (evenSchedule k hk) ((q + 1) * (k - 1)) ⟨j + 1, by omega⟩ :=
      substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : j < k - 1) hupd'
        (Or.inr ⟨Nat.succ_pos q, by simp, by nlinarith⟩)
    rw [h1, h2, ih (by omega)]

private lemma even_groupB_bdy_first {k : ℕ} (hk : 4 ≤ k) :
    substepPred predFin (evenSchedule k hk) (k - 1) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  have hupd := evenSchedule_upd_B hk (j := 1) (le_refl 1) (by omega)
  simp only [Nat.sub_self] at hupd
  have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : 0 < k - 1) hupd 0
  rw [predFin_mk_pos (by omega) (by omega)] at h1
  simpa using h1

private lemma even_groupB_bdy_main {k : ℕ} (hk : 4 ≤ k) {i : ℕ} (hi₁ : 2 ≤ i) (hi₂ : i ≤ k - 2) :
    substepPred predFin (evenSchedule k hk) (i * (k - 1)) ⟨1, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((i - 1) * k) ⟨2 * k - 1, by omega⟩ := by
  rcases i with _ | q
  · omega
  · simp only [Nat.add_sub_cancel]
    have hupd := evenSchedule_upd_B hk (j := 1) (le_refl 1) (by omega)
    simp only [Nat.sub_self] at hupd
    have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : 0 < k - 1) hupd q
    rw [predFin_mk_pos (by omega) (by omega)] at h1
    simp only [Nat.add_zero] at h1
    have hpos : 0 < q * (k - 1) := Nat.mul_pos (by omega) (by omega)
    have hstepA : substepPred predFin (evenSchedule k hk) (q * (k - 1)) ⟨0, by omega⟩ =
        substepPred predFin (evenSchedule k hk) (q * (k - 1) - 1) ⟨2 * k - 1, by omega⟩ := by
      have hsub := Nat.sub_add_cancel hpos
      conv_lhs => rw [← hsub]
      exact even_groupA_step hk (q * (k - 1) - 1)
    have h2 : substepPred predFin (evenSchedule k hk) (q * (k - 1) - 1) ⟨2 * k - 1, by omega⟩ =
        substepPred predFin (evenSchedule k hk) (q * k) ⟨2 * k - 1, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : 1 < k)
        (evenSchedule_upd_2k1 hk)
      right
      refine ⟨by omega, ?_, ?_⟩
      · rcases q with _ | q'
        · omega
        · simp only [Nat.add_sub_cancel]
          rw [Nat.lt_sub_iff_add_lt]
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
          have hsub : m + 4 - 1 = m + 3 := by omega
          have hq : q' + 2 ≤ m + 2 := by omega
          rw [hsub]
          nlinarith
      · apply Nat.sub_le_of_le_add
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        have hsub : m + 4 - 1 = m + 3 := by omega
        rw [hsub]
        nlinarith
    exact h1.trans (hstepA.trans h2)

private lemma even_groupB_bdy_last {k : ℕ} (hk : 4 ≤ k) :
    substepPred predFin (evenSchedule k hk) (k * (k - 1)) ⟨1, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((k - 2) * k) ⟨2 * k - 1, by omega⟩ := by
  have hupd := evenSchedule_upd_B hk (j := 1) (le_refl 1) (by omega)
  simp only [Nat.sub_self] at hupd
  have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : 0 < k - 1) hupd (k - 1)
  have hks : ((k - 1) + 1) * (k - 1) = k * (k - 1) := by congr 1; omega
  rw [hks, predFin_mk_pos (by omega) (by omega)] at h1
  simp only [Nat.add_zero] at h1
  have hpos : 0 < (k - 1) * (k - 1) := Nat.mul_pos (by omega) (by omega)
  have hstepA : substepPred predFin (evenSchedule k hk) ((k - 1) * (k - 1)) ⟨0, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((k - 1) * (k - 1) - 1) ⟨2 * k - 1, by omega⟩ := by
    have hsub := Nat.sub_add_cancel hpos
    conv_lhs => rw [← hsub]
    exact even_groupA_step hk ((k - 1) * (k - 1) - 1)
  have h2 : substepPred predFin (evenSchedule k hk) ((k - 1) * (k - 1) - 1) ⟨2 * k - 1, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((k - 2) * k) ⟨2 * k - 1, by omega⟩ := by
    apply substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : 1 < k)
      (evenSchedule_upd_2k1 hk)
    right
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.lt_sub_iff_add_lt]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have h1' : m + 4 - 2 - 1 = m + 1 := by omega
      have h2' : m + 4 - 1 = m + 3 := by omega
      rw [h1', h2']
      nlinarith
    · apply Nat.sub_le_of_le_add
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have h1' : m + 4 - 2 = m + 2 := by omega
      have h2' : m + 4 - 1 = m + 3 := by omega
      rw [h1', h2']
      nlinarith
  exact h1.trans (hstepA.trans h2)

private lemma even_groupC_uniform {k : ℕ} (hk : 4 ≤ k) (q : ℕ) :
    substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨k + 1, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨k, by omega⟩ := by
  have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : 2 < k)
    (evenSchedule_upd_k1 hk) q
  rw [predFin_mk_pos (by omega) (by omega)] at h1
  simp only [Nat.add_sub_cancel] at h1
  have h2 : substepPred predFin (evenSchedule k hk) (q * k + 2) ⟨k, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨k, by omega⟩ :=
    substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : 0 < k)
      (evenSchedule_upd_k hk) (Or.inr ⟨Nat.succ_pos q, by simp, by nlinarith⟩)
  exact h1.trans h2

private lemma even_groupC_bdy {k : ℕ} (hk : 4 ≤ k) {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ k - 1) :
    substepPred predFin (evenSchedule k hk) (i * k) ⟨k, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((i - 1) * (k - 1)) ⟨k - 1, by omega⟩ := by
  rcases i with _ | q
  · omega
  · simp only [Nat.add_sub_cancel]
    have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : 0 < k)
      (evenSchedule_upd_k hk) q
    rw [predFin_mk_pos (by omega) (by omega)] at h1
    simp only [Nat.add_zero] at h1
    have hupd := evenSchedule_upd_B hk (j := k - 1) (by omega) (by omega)
    have h2 : substepPred predFin (evenSchedule k hk) (q * k) ⟨k - 1, by omega⟩ =
        substepPred predFin (evenSchedule k hk) (q * (k - 1)) ⟨k - 1, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : k - 1 - 1 < k - 1)
        hupd
      rcases q with _ | q'
      · left; exact ⟨rfl, by omega⟩
      · right
        refine ⟨Nat.succ_pos q', ?_, ?_⟩
        · simp only [Nat.add_sub_cancel]
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
          have h1' : m + 4 - 1 = m + 3 := by omega
          have h2' : m + 3 - 1 = m + 2 := by omega
          rw [h1', h2']
          nlinarith
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
          have h1' : m + 4 - 1 = m + 3 := by omega
          have h2' : m + 3 - 1 = m + 2 := by omega
          rw [h1', h2']
          nlinarith
    exact h1.trans h2

private lemma even_groupD_entry {k : ℕ} (hk : 4 ≤ k) (q : ℕ) :
    substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨k + 2, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨k + 1, by omega⟩ := by
  have hupd := evenSchedule_upd_D_inner hk (j := k + 2) (le_refl _) (by omega)
  have hr : 2 * k + 1 - (k + 2) = k - 1 := by omega
  simp only [hr] at hupd
  have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : k - 1 < k) hupd q
  rw [predFin_mk_pos (by omega) (by omega)] at h1
  have hsub : k + 2 - 1 = k + 1 := by omega
  simp only [hsub] at h1
  have h2 : substepPred predFin (evenSchedule k hk) (q * k + (k - 1)) ⟨k + 1, by omega⟩ =
      substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨k + 1, by omega⟩ :=
    substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : 2 < k)
      (evenSchedule_upd_k1 hk) (Or.inr ⟨Nat.succ_pos q, by rw [Nat.add_sub_cancel]; omega, by
        rw [Nat.add_mul, Nat.one_mul]; omega⟩)
  exact h1.trans h2

private lemma even_groupD_step {k : ℕ} (hk : 4 ≤ k) (q : ℕ) {a : ℕ}
    (ha₁ : k + 2 < a) (ha₂ : a ≤ 2 * k - 1) :
    substepPred predFin (evenSchedule k hk) ((q + 1) * k) ⟨a, by omega⟩ =
      substepPred predFin (evenSchedule k hk) (q * k) ⟨a - 1, by omega⟩ := by
  by_cases ha_top : a = 2 * k - 1
  · subst ha_top
    have h1 := substepPred_cycle_succ predFin (evenSchedule k hk) (by omega : 1 < k)
      (evenSchedule_upd_2k1 hk) q
    rw [predFin_mk_pos (by omega) (by omega)] at h1
    have hupd' := evenSchedule_upd_D_inner hk (j := 2 * k - 1 - 1) (by omega) (by omega)
    have hr' : 2 * k + 1 - (2 * k - 1 - 1) = 3 := by omega
    simp only [hr'] at hupd'
    have h2 : substepPred predFin (evenSchedule k hk) (q * k + 1) ⟨2 * k - 1 - 1, by omega⟩ =
        substepPred predFin (evenSchedule k hk) (q * k) ⟨2 * k - 1 - 1, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : 3 < k) hupd'
      rcases q with _ | q'
      · left; exact ⟨rfl, by omega⟩
      · right; exact ⟨Nat.succ_pos q', by rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega,
          by omega⟩
    exact h1.trans h2
  · have ha_le : a ≤ 2 * k - 2 := by omega
    have hupd := evenSchedule_upd_D_inner hk (j := a) (by omega) ha_le
    have hupd' := evenSchedule_upd_D_inner hk (j := a - 1) (by omega) (by omega)
    have h1 := substepPred_cycle_succ predFin (evenSchedule k hk)
      (by omega : 2 * k + 1 - a < k) hupd q
    rw [predFin_mk_pos (by omega) (by omega)] at h1
    have h2 : substepPred predFin (evenSchedule k hk) (q * k + (2 * k + 1 - a)) ⟨a - 1, by omega⟩ =
        substepPred predFin (evenSchedule k hk) (q * k) ⟨a - 1, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (evenSchedule k hk)
        (by omega : 2 * k + 1 - (a - 1) < k) hupd'
      rcases q with _ | q'
      · left; exact ⟨rfl, by omega⟩
      · right
        refine ⟨Nat.succ_pos q', ?_, ?_⟩
        · rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]; omega
        · omega
    exact h1.trans h2

private lemma even_groupD_shift {k : ℕ} (hk : 4 ≤ k) (c : ℕ) :
    ∀ (a b : ℕ), k + 2 + c ≤ a → (ha₂ : a ≤ 2 * k - 1) → c ≤ b →
      substepPred predFin (evenSchedule k hk) (b * k) ⟨a, by omega⟩ =
        substepPred predFin (evenSchedule k hk) ((b - c) * k) ⟨a - c, by omega⟩ := by
  induction c with
  | zero => intro a b _ _ _; rfl
  | succ c ih =>
    intro a b ha₁ ha₂ hcb
    rcases b with _ | b'
    · omega
    · rw [even_groupD_step hk b' (by omega) ha₂, ih (a - 1) b' (by omega) (by omega) (by omega)]
      congr 1
      · congr 1; omega
      · ext; dsimp only; omega

private lemma substepPred_evenSchedule_2k1 {k : ℕ} (hk : 4 ≤ k) :
    substepPred predFin (evenSchedule k hk) ((k - 1) * k) ⟨2 * k - 1, by omega⟩ =
      ⟨0, by omega⟩ := by
  set P := substepPred predFin (evenSchedule k hk)
  calc
    P ((k - 1) * k) ⟨2 * k - 1, by omega⟩
        = P (((k - 1) - (k - 3)) * k) ⟨2 * k - 1 - (k - 3), by omega⟩ :=
      even_groupD_shift hk (k - 3) (2 * k - 1) (k - 1) (by omega) (le_refl _) (by omega)
    _ = P (2 * k) ⟨k + 2, by omega⟩ := by
      congr 1
      · congr 1; omega
      · ext; dsimp only; omega
    _ = P (2 * k) ⟨k + 1, by omega⟩ := even_groupD_entry hk 1
    _ = P (2 * k) ⟨k, by omega⟩ := even_groupC_uniform hk 1
    _ = P ((2 - 1) * (k - 1)) ⟨k - 1, by omega⟩ := even_groupC_bdy hk (by omega) (by omega)
    _ = P (1 * (k - 1)) ⟨1, by omega⟩ := by
      have hk1 : (⟨k - 1, by omega⟩ : Fin (2 * k)) = ⟨(k - 2) + 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hk1]
      exact even_groupB_uniform hk 0 (k - 2) (by omega)
    _ = ⟨0, by omega⟩ := by simpa [P] using even_groupB_bdy_first hk

private lemma substepPred_evenSchedule_final {k : ℕ} (hk : 4 ≤ k) (i : Fin (2 * k)) :
    substepPred predFin (evenSchedule k hk) (k * (k - 1)) i = evenFinalPred k hk i := by
  set P := substepPred predFin (evenSchedule k hk)
  have hmul : k * (k - 1) = (k - 1) * k := Nat.mul_comm k (k - 1)
  by_cases h0 : i.val = 0
  · simp only [evenFinalPred, h0, ↓reduceIte]
    have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi_eq, hmul]
    have hpos : 0 < (k - 1) * k := Nat.mul_pos (by omega) (by omega)
    have hstepA : P ((k - 1) * k) ⟨0, by omega⟩ =
        P ((k - 1) * k - 1) ⟨2 * k - 1, by omega⟩ := by
      have hsub := Nat.sub_add_cancel hpos
      conv_lhs => rw [← hsub]
      exact even_groupA_step hk ((k - 1) * k - 1)
    have hwin : P ((k - 1) * k - 1) ⟨2 * k - 1, by omega⟩ =
        P ((k - 1) * k) ⟨2 * k - 1, by omega⟩ := by
      apply substepPred_eq_mul_of_window predFin (evenSchedule k hk) (by omega : 1 < k)
        (evenSchedule_upd_2k1 hk)
      right
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.lt_sub_iff_add_lt]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have h1' : m + 4 - 1 = m + 3 := by omega
      have h2' : m + 3 - 1 = m + 2 := by omega
      rw [h1', h2']
      nlinarith
    exact hstepA.trans (hwin.trans (substepPred_evenSchedule_2k1 hk))
  · by_cases hiB : i.val < k
    · simp only [evenFinalPred, h0, hiB, ↓reduceIte]
      have hBi : P (k * (k - 1)) i = P (k * (k - 1)) ⟨1, by omega⟩ := by
        have hi_mk : i = ⟨(i.val - 1) + 1, by omega⟩ := by ext; dsimp only; omega
        have hk_mul : k * (k - 1) = ((k - 1) + 1) * (k - 1) := by congr 1; omega
        rw [hi_mk, hk_mul]
        exact even_groupB_uniform hk (k - 1) (i.val - 1) (by omega)
      calc
        P (k * (k - 1)) i = P (k * (k - 1)) ⟨1, by omega⟩ := hBi
        _ = P ((k - 2) * k) ⟨2 * k - 1, by omega⟩ := even_groupB_bdy_last hk
        _ = P (((k - 2) - (k - 3)) * k) ⟨2 * k - 1 - (k - 3), by omega⟩ :=
          even_groupD_shift hk (k - 3) (2 * k - 1) (k - 2) (by omega) (le_refl _) (by omega)
        _ = P (1 * k) ⟨k + 2, by omega⟩ := by
          congr 1
          · congr 1; omega
          · ext; dsimp only; omega
        _ = P (1 * k) ⟨k + 1, by omega⟩ := even_groupD_entry hk 0
        _ = P (1 * k) ⟨k, by omega⟩ := even_groupC_uniform hk 0
        _ = P ((1 - 1) * (k - 1)) ⟨k - 1, by omega⟩ := even_groupC_bdy hk (le_refl 1) (by omega)
        _ = ⟨k - 1, by omega⟩ := by simp [P]
    · by_cases hiC : i.val < k + 2
      · simp only [evenFinalPred, h0, hiB, hiC, ↓reduceIte]
        have hk1_mul : (k - 1) * k = ((k - 2) + 1) * k := by congr 1; omega
        have hCi : P ((k - 1) * k) i = P ((k - 1) * k) ⟨k, by omega⟩ := by
          have hcase : i.val = k ∨ i.val = k + 1 := by omega
          rcases hcase with h | h
          · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext h
            rw [hi_eq]
          · have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext h
            rw [hi_eq, hk1_mul]
            exact even_groupC_uniform hk (k - 2)
        have hk2_mul : (k - 2) * (k - 1) = ((k - 3) + 1) * (k - 1) := by congr 1; omega
        calc
          P (k * (k - 1)) i = P ((k - 1) * k) ⟨k, by omega⟩ := by rw [hmul]; exact hCi
          _ = P ((k - 2) * (k - 1)) ⟨k - 1, by omega⟩ := by
            have h := even_groupC_bdy hk (i := k - 1) (by omega) (le_refl _)
            have hsub : k - 1 - 1 = k - 2 := by omega
            rwa [hsub] at h
          _ = P ((k - 2) * (k - 1)) ⟨1, by omega⟩ := by
            have hk1_mk : (⟨k - 1, by omega⟩ : Fin (2 * k)) = ⟨(k - 2) + 1, by omega⟩ := by
              ext; dsimp only; omega
            rw [hk1_mk, hk2_mul]
            exact even_groupB_uniform hk (k - 3) (k - 2) (by omega)
          _ = P ((k - 3) * k) ⟨2 * k - 1, by omega⟩ := by
            have h := even_groupB_bdy_main hk (i := k - 2) (by omega) (le_refl _)
            have hsub : k - 2 - 1 = k - 3 := by omega
            rwa [hsub] at h
          _ = P (((k - 3) - (k - 3)) * k) ⟨2 * k - 1 - (k - 3), by omega⟩ :=
            even_groupD_shift hk (k - 3) (2 * k - 1) (k - 3) (by omega) (le_refl _) (le_refl _)
          _ = P 0 ⟨k + 2, by omega⟩ := by
            congr 1
            · simp
            · ext; dsimp only; omega
          _ = ⟨k + 2, by omega⟩ := substepPred_zero _ _ _
      · by_cases hiTop : i.val = 2 * k - 1
        · simp only [evenFinalPred, h0, hiB, hiC, ↓reduceIte]
          simp only [hiTop, ↓reduceIte]
          have hi_eq : i = ⟨2 * k - 1, by omega⟩ := Fin.ext hiTop
          rw [hi_eq, hmul]
          exact substepPred_evenSchedule_2k1 hk
        · simp only [evenFinalPred, h0, hiB, hiC, hiTop, ↓reduceIte]
          set m := 2 * k + 1 - i.val
          have hm₁ : 3 ≤ m := by omega
          have hm₂ : m ≤ k - 1 := by omega
          have hshift1 := even_groupD_shift hk (i.val - (k + 2)) i.val (k - 1) (by omega)
            (by omega) (by omega)
          have hsub1 : (k - 1) - (i.val - (k + 2)) = m := by omega
          have hsub2 : i.val - (i.val - (k + 2)) = k + 2 := by omega
          have hm_mul : m * k = ((m - 1) + 1) * k := by congr 1; omega
          have hm1_mul : (m - 1) * (k - 1) = ((m - 2) + 1) * (k - 1) := by congr 1; omega
          calc
            P (k * (k - 1)) i = P ((k - 1) * k) i := by rw [hmul]
            _ = P (m * k) ⟨k + 2, by omega⟩ := by
              refine hshift1.trans ?_
              congr 1
              · rw [hsub1]
              · ext; dsimp only; exact hsub2
            _ = P (m * k) ⟨k + 1, by omega⟩ := by
              rw [hm_mul]
              exact even_groupD_entry hk (m - 1)
            _ = P (m * k) ⟨k, by omega⟩ := by
              rw [hm_mul]
              exact even_groupC_uniform hk (m - 1)
            _ = P ((m - 1) * (k - 1)) ⟨k - 1, by omega⟩ := even_groupC_bdy hk (by omega) hm₂
            _ = P ((m - 1) * (k - 1)) ⟨1, by omega⟩ := by
              have hk1_mk : (⟨k - 1, by omega⟩ : Fin (2 * k)) = ⟨(k - 2) + 1, by omega⟩ := by
                ext; dsimp only; omega
              rw [hk1_mk, hm1_mul]
              exact even_groupB_uniform hk (m - 2) (k - 2) (by omega)
            _ = P ((m - 2) * k) ⟨2 * k - 1, by omega⟩ := by
              have h := even_groupB_bdy_main hk (i := m - 1) (by omega) (by omega)
              have hsub : m - 1 - 1 = m - 2 := by omega
              rwa [hsub] at h
            _ = P (((m - 2) - (m - 2)) * k) ⟨2 * k - 1 - (m - 2), by omega⟩ :=
              even_groupD_shift hk (m - 2) (2 * k - 1) (m - 2) (by omega) (le_refl _) (le_refl _)
            _ = P 0 i := by
              congr 1
              · simp
              · ext; dsimp only; omega
            _ = i := substepPred_zero _ _ _

/-- Explicit parallelization formula for `f^{(2k)+}_{\{μ_even\}}` (`k ≥ 4`). -/
theorem blockParDynamics_posCycleBAN_evenSchedule {k : ℕ} (hk : 4 ≤ k)
    (x : Config (2 * k)) (i : Fin (2 * k)) :
    blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk) x i =
      x (evenFinalPred k hk i) := by
  rw [blockParDynamics_eq_substep, numSubsteps_evenSchedule hk,
    blockParSubstep_eq_substepPred (f := posCycleBAN (2 * k)) (pred := predFin)
      (fun y j ↦ posCycleBAN_apply y j),
    substepPred_evenSchedule_final hk i]

/-- **Theorem 5 (`theorem:mmj_evenn`)**: Let `n = 2k` for some `k ≥ 4`, and
`μ_even = {(0), (1, ..., k - 1), (k, 2k - 1, k + 1, 2k - 2, ..., k + 2)}`. Then the interaction
graph of `f^{n+}_{\{μ_even\}}` has `k - 1` cycles, and `f^{n+}_{\{μ_even\}}` has `2^{k-1}` fixed
points. -/
theorem theorem_mmj_evenn {k : ℕ} (hk : 4 ≤ k) :
    cycleCount (interactionGraph (blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk))) =
      k - 1 ∧
    Nat.card (Function.fixedPoints
      (blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk))) = 2 ^ (k - 1) := by
  have hf : ∀ x i,
      blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk) x i = x (evenFinalPred k hk i) :=
    blockParDynamics_posCycleBAN_evenSchedule hk
  have hG : interactionGraph (blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk)) =
      funcDigraph (evenFinalPred k hk) := interactionGraph_eq_funcDigraph hf
  have hidem : ∀ i : Fin (2 * k), evenFinalPred k hk (evenFinalPred k hk i) =
      evenFinalPred k hk i := by
    intro i
    by_cases c0 : i.val = 0
    · simp [evenFinalPred, c0]
    · by_cases c1 : i.val < k
      · have hne0 : k - 1 ≠ 0 := by omega
        have hlt : k - 1 < k := by omega
        simp [evenFinalPred, c0, c1, hne0, hlt]
      · by_cases c2 : i.val < k + 2
        · have hb : ¬(k + 2 < k) := by omega
          have hd : k + 2 ≠ 2 * k - 1 := by omega
          simp [evenFinalPred, c0, c1, c2, hb, hd]
        · by_cases c3 : i.val = 2 * k - 1
          · have hev : evenFinalPred k hk i = ⟨0, by omega⟩ := by
              simp only [evenFinalPred, c0, c1, c2, ↓reduceIte]
              simp only [c3, ↓reduceIte]
            rw [hev]
            simp [evenFinalPred]
          · simp [evenFinalPred, c0, c1, c2, c3]
  have hcyc : cycleCount (interactionGraph
      (blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk))) = k - 1 := by
    rw [hG, cycleCount_funcDigraph_of_idempotent hidem]
    let e : Fin (k - 1) ≃ Function.fixedPoints (evenFinalPred k hk) :=
      { toFun := fun r ↦
          if hr0 : r.val = 0 then
            ⟨⟨0, by omega⟩, by
              change evenFinalPred k hk ⟨0, by omega⟩ = ⟨0, by omega⟩
              simp [evenFinalPred]⟩
          else if hr1 : r.val = 1 then
            ⟨⟨k - 1, by omega⟩, by
              change evenFinalPred k hk ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩
              simp only [evenFinalPred]
              have hne : k - 1 ≠ 0 := by omega
              have hlt : k - 1 < k := by omega
              simp [hne, hlt]⟩
          else
            ⟨⟨k + r.val, by omega⟩, by
              change evenFinalPred k hk ⟨k + r.val, by omega⟩ = ⟨k + r.val, by omega⟩
              have h0 : k + r.val ≠ 0 := by omega
              have h1 : ¬(k + r.val < k) := by omega
              have h2 : ¬(k + r.val < k + 2) := by omega
              have h3 : k + r.val ≠ 2 * k - 1 := by omega
              simp only [evenFinalPred, h0, h1, h2, h3, ↓reduceIte]⟩
        invFun := fun v ↦
          if hv0 : v.1.val = 0 then ⟨0, by omega⟩
          else if hv1 : v.1.val = k - 1 then ⟨1, by omega⟩
          else ⟨v.1.val - k, by
            have hfix : evenFinalPred k hk v.1 = v.1 := v.2
            by_cases c0 : v.1.val = 0
            · omega
            · by_cases c1 : v.1.val < k
              · simp only [evenFinalPred, c0, c1, ↓reduceIte] at hfix
                have := congrArg Fin.val hfix; dsimp only at this; omega
              · by_cases c2 : v.1.val < k + 2
                · simp only [evenFinalPred, c0, c1, c2, ↓reduceIte] at hfix
                  have := congrArg Fin.val hfix; dsimp only at this; omega
                · by_cases c3 : v.1.val = 2 * k - 1
                  · simp only [evenFinalPred, c0, c1, c2, ↓reduceIte] at hfix
                    simp only [c3, ↓reduceIte] at hfix
                    have : (0 : ℕ) = v.1.val := congrArg Fin.val hfix
                    omega
                  · omega⟩
        left_inv := fun r ↦ by
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceDIte]
            exact Fin.ext hr0.symm
          · by_cases hr1 : r.val = 1
            · have hne : k - 1 ≠ 0 := by omega
              simp only [hr0, ↓reduceDIte]
              simp only [hr1, ↓reduceDIte]
              simp only [hne, ↓reduceDIte]
              exact Fin.ext hr1.symm
            · have hne0 : k + r.val ≠ 0 := by omega
              have hne1 : k + r.val ≠ k - 1 := by omega
              simp only [hr0, hr1, ↓reduceDIte]
              simp only [hne0, hne1, ↓reduceDIte]
              ext; dsimp only; omega
        right_inv := fun ⟨v, hv⟩ ↦ by
          have hfix : evenFinalPred k hk v = v := hv
          by_cases c0 : v.val = 0
          · simp only [c0, ↓reduceDIte]
            ext; exact c0.symm
          · by_cases c1 : v.val < k
            · simp only [evenFinalPred, c0, c1, ↓reduceIte] at hfix
              have hv_eq : v.val = k - 1 := by
                have := congrArg Fin.val hfix; dsimp only at this; omega
              simp only [c0, ↓reduceDIte]
              simp only [hv_eq, ↓reduceDIte]
              have h10 : (1 : ℕ) ≠ 0 := by decide
              simp only [h10, ↓reduceDIte]
              ext; exact hv_eq.symm
            · by_cases c2 : v.val < k + 2
              · simp only [evenFinalPred, c0, c1, c2, ↓reduceIte] at hfix
                have := congrArg Fin.val hfix; dsimp only at this; omega
              · by_cases c3 : v.val = 2 * k - 1
                · simp only [evenFinalPred, c0, c1, c2, ↓reduceIte] at hfix
                  simp only [c3, ↓reduceIte] at hfix
                  have : (0 : ℕ) = v.val := congrArg Fin.val hfix
                  omega
                · have hne1 : v.val ≠ k - 1 := by omega
                  have hr0 : v.val - k ≠ 0 := by omega
                  have hr1 : v.val - k ≠ 1 := by omega
                  simp only [c0, hne1, ↓reduceDIte]
                  simp only [hr0, hr1, ↓reduceDIte]
                  ext; dsimp only; omega }
    rw [← Nat.card_congr e, Nat.card_fin]
  have hfp := (card_fixedPoints_and_cycleCount_of_copy
    (f := blockParDynamics (posCycleBAN (2 * k)) (evenSchedule k hk))
    (fun i ↦ ⟨evenFinalPred k hk i, fun x ↦ hf x i⟩)).2
  rw [hcyc] at hfp
  exact ⟨hcyc, hfp⟩

/-! ### Unified exponential bound (Section 5) and sharpness witness for `k = 3` -/

/-- Unified corollary of Theorems 4 and 5 (Section 5): for every size `n ≥ 5` with `n ≠ 6`, there
exists a block-parallel update schedule `μ ∈ BP_n` such that `f^{n+}_{\{μ\}}` has
`⌊(n - 1) / 2⌋` cycles and `2^{⌊(n - 1) / 2⌋}` fixed points (compared to `2` in parallel). -/
theorem exists_blockParallelSchedule_posCycleBAN_exp {n : ℕ} (hn : 5 ≤ n) (hn6 : n ≠ 6) :
    ∃ μ : BlockParallelSchedule n,
      cycleCount (interactionGraph (blockParDynamics (posCycleBAN n) μ)) = (n - 1) / 2 ∧
      Nat.card (Function.fixedPoints (blockParDynamics (posCycleBAN n) μ)) = 2 ^ ((n - 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 4 ≤ k := by omega
    have hdiv : (2 * k - 1) / 2 = k - 1 := by omega
    rw [hdiv]
    exact ⟨evenSchedule k hk, theorem_mmj_evenn hk⟩
  · have hk : 2 ≤ k := by omega
    have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hdiv]
    exact ⟨oddSchedule k hk, theorem_mmj_oddn hk⟩

/-- Sharpness witness for the `k ≥ 4` hypothesis in Theorem 5: at `k = 3` (`n = 6`), the analogous
schedule `{(0), (1, 2), (3, 5, 4)}` yields a single 6-element component (`1` cycle, `2` fixed
points) rather than `k - 1 = 2` cycles. -/
theorem evenSchedule_k3_sharpness :
    ∃ μ : BlockParallelSchedule 6,
      μ.blocks = {[(0 : Fin 6)], [1, 2], [3, 5, 4]} ∧
      cycleCount (interactionGraph (blockParDynamics (posCycleBAN 6) μ)) = 1 := by
  let μ : BlockParallelSchedule 6 :=
    { blocks := {[(0 : Fin 6)], [1, 2], [3, 5, 4]}
      nonempty_mem := by decide
      nodup_mem := by decide
      pairwise_disjoint := by
        intro S₁ hS₁ S₂ hS₂ hne
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
        rcases hS₁ with rfl | rfl | rfl <;> rcases hS₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · intro a h1 h2; revert a h1 h2; decide
        · intro a h1 h2; revert a h1 h2; decide
        · intro a h1 h2; revert a h1 h2; decide
        · exact (hne rfl).elim
        · intro a h1 h2; revert a h1 h2; decide
        · intro a h1 h2; revert a h1 h2; decide
        · intro a h1 h2; revert a h1 h2; decide
        · exact (hne rfl).elim
      cover := by decide }
  refine ⟨μ, rfl, ?_⟩
  have hnum : μ.numSubsteps = 6 := by
    rw [BlockParallelSchedule.numSubsteps_eq_lcm]
    decide
  have hmem : ∀ (t : ℕ) (i : Fin 6),
      i ∈ μ.substepBlock t ↔
        i = 0 ∨ (i = 1 ∧ t % 2 = 0) ∨ (i = 2 ∧ t % 2 = 1) ∨
        (i = 3 ∧ t % 3 = 0) ∨ (i = 5 ∧ t % 3 = 1) ∨ (i = 4 ∧ t % 3 = 2) := by
    have hA : ([(0 : Fin 6)]) ∈ μ.blocks := by decide
    have hB : ([(1 : Fin 6), 2]) ∈ μ.blocks := by decide
    have hC : ([(3 : Fin 6), 5, 4]) ∈ μ.blocks := by decide
    intro t i
    match i with
    | 0 =>
      simp only [true_or, iff_true]
      exact (μ.mem_substepBlock_iff_of_mem hA (r := 0) (by decide) t).mpr (Nat.mod_one t)
    | 1 => simpa using μ.mem_substepBlock_iff_of_mem hB (r := 0) (by decide) t
    | 2 => simpa using μ.mem_substepBlock_iff_of_mem hB (r := 1) (by decide) t
    | 3 => simpa using μ.mem_substepBlock_iff_of_mem hC (r := 0) (by decide) t
    | 4 => simpa using μ.mem_substepBlock_iff_of_mem hC (r := 2) (by decide) t
    | 5 => simpa using μ.mem_substepBlock_iff_of_mem hC (r := 1) (by decide) t
  have hpred6 : ∀ i : Fin 6,
      predFin i = match i with
        | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 := by
    intro i
    match i with
    | 0 => exact predFin_zero (by decide)
    | 1 => exact predFin_of_pos (1 : Fin 6) (by decide)
    | 2 => exact predFin_of_pos (2 : Fin 6) (by decide)
    | 3 => exact predFin_of_pos (3 : Fin 6) (by decide)
    | 4 => exact predFin_of_pos (4 : Fin 6) (by decide)
    | 5 => exact predFin_of_pos (5 : Fin 6) (by decide)
  let step : ℕ → Fin 6 → Fin 6 := fun t ↦
    Nat.rec id (fun s prev j ↦
      if j = 0 ∨ (j = 1 ∧ s % 2 = 0) ∨ (j = 2 ∧ s % 2 = 1) ∨
          (j = 3 ∧ s % 3 = 0) ∨ (j = 5 ∧ s % 3 = 1) ∨ (j = 4 ∧ s % 3 = 2) then
        prev (match j with
          | 0 => 5 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4)
      else prev j) t
  have hstep_eq : ∀ t j, substepPred predFin μ t j = step t j := by
    intro t
    induction t with
    | zero => intro j; exact substepPred_zero predFin μ j
    | succ t ih =>
      intro j
      by_cases h : j ∈ μ.substepBlock t
      · rw [substepPred_succ_of_mem _ _ h, ih]
        dsimp only [step]
        have hc := (hmem t j).mp h
        simp only [hc, ↓reduceIte, hpred6]
      · rw [substepPred_succ_of_notMem _ _ h, ih]
        dsimp only [step]
        have hc := mt (hmem t j).mpr h
        simp only [hc, ↓reduceIte]
  let p : Fin 6 → Fin 6 := fun i ↦
    match i with
    | 0 => 2 | 1 => 4 | 2 => 4 | 3 => 0 | 4 => 0 | 5 => 2
  have hp_eq : ∀ i : Fin 6, step 6 i = p i := by decide
  have hf : ∀ x i, blockParDynamics (posCycleBAN 6) μ x i = x (p i) := by
    intro x i
    rw [blockParDynamics_eq_substep, hnum,
      blockParSubstep_eq_substepPred (f := posCycleBAN 6) (pred := predFin)
        (fun y j ↦ posCycleBAN_apply y j),
      hstep_eq, hp_eq]
  rw [interactionGraph_eq_funcDigraph hf, cycleCount_funcDigraph_eq_componentCount,
    componentCount_eq_card]
  have hreach0 : ∀ u : Fin 6, (funcDigraph p).toSimpleGraphInclusive.Reachable u 0 := by
    have h04 : (funcDigraph p).toSimpleGraphInclusive.Adj 4 0 :=
      ⟨by decide, Or.inr ((funcDigraph_adj_iff p 0 4).mpr rfl)⟩
    have h42 : (funcDigraph p).toSimpleGraphInclusive.Adj 2 4 :=
      ⟨by decide, Or.inr ((funcDigraph_adj_iff p 4 2).mpr rfl)⟩
    have h20 : (funcDigraph p).toSimpleGraphInclusive.Adj 0 2 :=
      ⟨by decide, Or.inr ((funcDigraph_adj_iff p 2 0).mpr rfl)⟩
    have h14 : (funcDigraph p).toSimpleGraphInclusive.Adj 1 4 :=
      ⟨by decide, Or.inr ((funcDigraph_adj_iff p 4 1).mpr rfl)⟩
    have h30 : (funcDigraph p).toSimpleGraphInclusive.Adj 3 0 :=
      ⟨by decide, Or.inr ((funcDigraph_adj_iff p 0 3).mpr rfl)⟩
    have h52 : (funcDigraph p).toSimpleGraphInclusive.Adj 5 2 :=
      ⟨by decide, Or.inr ((funcDigraph_adj_iff p 2 5).mpr rfl)⟩
    intro u
    match u with
    | 0 => exact SimpleGraph.Reachable.refl 0
    | 1 => exact h14.reachable.trans h04.reachable
    | 2 => exact h20.symm.reachable
    | 3 => exact h30.reachable
    | 4 => exact h04.reachable
    | 5 => exact h52.reachable.trans h20.symm.reachable
  have : Unique (funcDigraph p).toSimpleGraphInclusive.ConnectedComponent :=
    ⟨⟨(funcDigraph p).toSimpleGraphInclusive.connectedComponentMk 0⟩, fun K ↦ by
      induction K using SimpleGraph.ConnectedComponent.ind with
      | _ u => exact SimpleGraph.ConnectedComponent.sound (hreach0 u)⟩
  exact Nat.card_unique

end Papers.arxiv_2505_15499
