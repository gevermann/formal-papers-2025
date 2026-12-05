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

import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Disconnected Exponential Family and Concrete Examples

This module formalizes Subsection 4.1 (`ss:arbit`, Theorem 1 and its `2n`-automata positive-cycle
variant), the `n = 5` running example from Section 2 (`s:def`, Figure 1), and the minimal `n = 3`
disconnected example from Section 4 (Figure 2) of K. Perrot, S. Sené, and L. Tapin, *Creation of
fixed points in block-parallel Boolean automata networks* (`arXiv:2505.15499`).

## Main definitions

- `Papers.arxiv_2505_15499.arbitBAN` and `arbitSchedule`: the size-`3n` family `ĥ^n` (negative
  `n`-cycle plus `2n` constant-`0` isolated nodes) and block-parallel schedule `μ̂^n`.
- `Papers.arxiv_2505_15499.arbitPosBAN` and `arbitPosSchedule`: the size-`2n` positive-cycle
  variant mentioned after Theorem 1.
- `Papers.arxiv_2505_15499.example5Schedule`: `μ_new = {(0, 1), (2, 3, 4)}` on `f^{5+}`.
- `Papers.arxiv_2505_15499.example3BAN` and `example3Schedule`: the minimal size-`3` example of
  Figure 2 (`f_0(x) = x_1`, `f_1(x) = x_0`, `f_2(x) = ¬x_2`, `μ = {(0, 1), (2)}`).

## Main results

- `fixedPoints_arbitBAN_eq_empty` and `fixedPoints_arbitBAN_blockSeq_eq_empty`: `ĥ^n` has no
  fixed points in parallel or under any block-sequential schedule for `n > 0`.
- `card_fixedPoints_arbitBAN_blockPar` (Theorem 1): `ĥ^n_{\{μ̂^n\}}` has `2^n` fixed points for
  every `n > 0`.
- `card_fixedPoints_arbitPosBAN_parallel` and `card_fixedPoints_arbitPosBAN_blockPar`: the
  size-`2n` variant moves from `2` parallel fixed points to `2^n` block-parallel fixed points in
  `n` substeps.
- `cycleCount_example5` and `card_fixedPoints_example5`: `f^{5+}_{\{μ_new\}}` has `2` cycles and
  `4` fixed points (`00000`, `11111`, `00111`, `11000`).
- `fixedPoints_example3_eq_empty` and `card_fixedPoints_example3_blockPar`: the size-`3` example
  moves from `0` parallel/block-sequential fixed points to `4` block-parallel fixed points.
-/

public section

namespace Papers.arxiv_2505_15499

/-! ### Subsection 4.1: From zero to an exponential number of fixed points -/

/-- The BAN `ĥ^n` of size `3n` whose interaction graph consists of a negative cycle on `{0, ...,
n - 1}` and `2n` constant-`0` isolated nodes `{n, ..., 3n - 1}`:
`ĥ^n_0(x) = ¬x_{n-1}`, `ĥ^n_i(x) = x_{i-1}` for `1 ≤ i < n`, and `ĥ^n_i(x) = 0` for
`n ≤ i < 3n`. -/
def arbitBAN (n : ℕ) : BAN (3 * n) :=
  fun x i ↦
    if h0 : i.val = 0 then
      !x ⟨n - 1, by omega⟩
    else if hlt : i.val < n then
      x ⟨i.val - 1, by omega⟩
    else
      false

/-- Evaluation of `arbitBAN n` at configuration `x` and automaton `i`. -/
theorem arbitBAN_apply {n : ℕ} (x : Config (3 * n)) (i : Fin (3 * n)) :
    arbitBAN n x i =
      if _ : i.val = 0 then !x ⟨n - 1, by omega⟩
      else if _ : i.val < n then x ⟨i.val - 1, by omega⟩
      else false := by
  rfl

/-- For `n > 0`, `ĥ^n` has no fixed points under the parallel update schedule. -/
theorem fixedPoints_arbitBAN_eq_empty {n : ℕ} (hn : 0 < n) :
    Function.fixedPoints (arbitBAN n) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hstep : ∀ k (hk : k < n), x ⟨k, by omega⟩ = x ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hfx := congrFun hx ⟨k + 1, by omega⟩
      simp only [arbitBAN, Nat.succ_ne_zero, ↓reduceDIte, hk, Nat.add_sub_cancel] at hfx
      exact hfx.symm.trans (ih (Nat.lt_of_succ_lt hk))
  have h0 := congrFun hx ⟨0, by omega⟩
  simp only [arbitBAN, ↓reduceDIte] at h0
  rw [hstep (n - 1) (Nat.sub_lt hn Nat.one_pos)] at h0
  cases hx0 : x ⟨0, by omega⟩ <;> simp [hx0] at h0

/-- For `n > 0`, `ĥ^n` has no fixed points under any block-sequential update schedule. -/
theorem fixedPoints_arbitBAN_blockSeq_eq_empty {n : ℕ} (hn : 0 < n)
    (μ : BlockSequentialSchedule (3 * n)) :
    Function.fixedPoints (blockSeqDynamics (arbitBAN n) μ) = ∅ := by
  rw [fixedPoints_blockSeqDynamics, fixedPoints_arbitBAN_eq_empty hn]

/-- The long o-block `(n, n + 1, ..., 3n - 1)` of length `2n` in `μ̂^n`. -/
private def arbitLongBlock (n : ℕ) : List (Fin (3 * n)) :=
  (List.finRange (2 * n)).map fun j ↦ ⟨n + j.val, by omega⟩

private lemma length_arbitLongBlock (n : ℕ) : (arbitLongBlock n).length = 2 * n := by
  simp [arbitLongBlock]

private lemma mem_arbitLongBlock_iff {n : ℕ} (i : Fin (3 * n)) :
    i ∈ arbitLongBlock n ↔ n ≤ i.val := by
  simp only [arbitLongBlock, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    dsimp only at this
    omega
  · intro hge
    refine ⟨⟨i.val - n, by omega⟩, ?_⟩
    ext
    dsimp only
    omega

private lemma nodup_arbitLongBlock (n : ℕ) : (arbitLongBlock n).Nodup := by
  refine (List.nodup_finRange (2 * n)).map ?_
  intro a b hab
  have := congrArg Fin.val hab
  dsimp only at this
  exact Fin.ext (by omega)

/-- The block-parallel update schedule
`μ̂^n = {(0), (1), ..., (n - 1), (n, n + 1, ..., 3n - 1)} ∈ BP_{3n}` for `n > 0`. -/
def arbitSchedule (n : ℕ) (hn : 0 < n) : BlockParallelSchedule (3 * n) where
  blocks :=
    insert (arbitLongBlock n)
      ((Finset.univ : Finset (Fin n)).image fun i ↦ [⟨i.val, by omega⟩])
  nonempty_mem := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · intro hnil
      have := congrArg List.length hnil
      rw [length_arbitLongBlock, List.length_nil] at this
      omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨_, rfl⟩ := hS
      simp
  nodup_mem := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact nodup_arbitLongBlock n
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨_, rfl⟩ := hS
      simp
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hS₁ hS₂
    rcases hS₁ with rfl | ⟨i, rfl⟩ <;> rcases hS₂ with rfl | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · intro a ha₁ ha₂
      rw [mem_arbitLongBlock_iff] at ha₁
      simp only [List.mem_singleton] at ha₂
      subst ha₂
      dsimp only at ha₁
      omega
    · intro a ha₁ ha₂
      rw [mem_arbitLongBlock_iff] at ha₂
      simp only [List.mem_singleton] at ha₁
      subst ha₁
      dsimp only at ha₂
      omega
    · intro a ha₁ ha₂
      simp only [List.mem_singleton] at ha₁ ha₂
      apply hne
      have : i.val = j.val := by
        have := congrArg Fin.val (ha₁.symm.trans ha₂)
        simpa using this
      have hij : i = j := Fin.ext this
      rw [hij]
  cover := by
    intro i
    by_cases hlt : i.val < n
    · refine ⟨[i], Finset.mem_insert_of_mem ?_, List.mem_singleton_self i⟩
      exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    · exact ⟨arbitLongBlock n, Finset.mem_insert_self _ _,
        (mem_arbitLongBlock_iff i).mpr (Nat.le_of_not_lt hlt)⟩

/-- The schedule `μ̂^n` has `2n` substeps. -/
theorem numSubsteps_arbitSchedule {n : ℕ} (hn : 0 < n) :
    (arbitSchedule n hn).numSubsteps = 2 * n := by
  rw [BlockParallelSchedule.numSubsteps_eq_lcm]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro S hS
    simp only [arbitSchedule, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hS
    rcases hS with rfl | ⟨_, rfl⟩
    · rw [length_arbitLongBlock]
    · simp
  · have hmem : arbitLongBlock n ∈ (arbitSchedule n hn).blocks := Finset.mem_insert_self _ _
    simpa [length_arbitLongBlock] using Finset.dvd_lcm (f := List.length) hmem

private lemma mem_substepBlock_arbitSchedule_of_lt {n : ℕ} (hn : 0 < n) (t : ℕ)
    {i : Fin (3 * n)} (hlt : i.val < n) :
    i ∈ (arbitSchedule n hn).substepBlock t := by
  have hS : [i] ∈ (arbitSchedule n hn).blocks := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
  have hmem := (arbitSchedule n hn).mem_substepBlock_iff_of_mem hS (r := 0) (by simp) t
  simpa using hmem.mpr (Nat.mod_one t)

private lemma mem_substepBlock_arbitSchedule_iff_of_ge {n : ℕ} (hn : 0 < n) (t : ℕ)
    {i : Fin (3 * n)} (hge : n ≤ i.val) :
    i ∈ (arbitSchedule n hn).substepBlock t ↔ t % (2 * n) = i.val - n := by
  have hS : arbitLongBlock n ∈ (arbitSchedule n hn).blocks := Finset.mem_insert_self _ _
  have hr : i.val - n < (arbitLongBlock n).length := by
    rw [length_arbitLongBlock]; omega
  have hget : (arbitLongBlock n)[i.val - n]'hr = i := by
    ext
    simp only [arbitLongBlock, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    omega
  have hmem := (arbitSchedule n hn).mem_substepBlock_iff_of_mem hS hr t
  rwa [hget, length_arbitLongBlock] at hmem

private lemma arbitBAN_substep_cycle_add {n : ℕ} (hn : 0 < n) (x : Config (3 * n)) (s : ℕ) :
    ∀ t ≤ n, ∀ (i : Fin (3 * n)), i.val < n →
      blockParSubstep (arbitBAN n) (arbitSchedule n hn) (s + t) x i =
        if hi : i.val < t then
          !(blockParSubstep (arbitBAN n) (arbitSchedule n hn) s x ⟨n + i.val - t, by omega⟩)
        else
          blockParSubstep (arbitBAN n) (arbitSchedule n hn) s x ⟨i.val - t, by omega⟩ := by
  intro t
  induction t with
  | zero =>
    intro _ i _
    simp
  | succ t ih =>
    intro ht i hlt
    rw [← Nat.add_assoc, blockParSubstep_succ,
      blockUpdate_apply_of_mem _ _ (mem_substepBlock_arbitSchedule_of_lt hn (s + t) hlt)]
    by_cases h0 : i.val = 0
    · simp only [arbitBAN, h0, ↓reduceDIte, Nat.succ_pos]
      have hprev := ih (by omega) ⟨n - 1, by omega⟩ (show n - 1 < n by omega)
      have hnotlt : ¬(n - 1 < t) := by omega
      simp only [hnotlt, ↓reduceDIte] at hprev
      rw [hprev]
      congr 2
      ext
      dsimp only
      omega
    · simp only [arbitBAN, h0, ↓reduceDIte, hlt]
      have hprev := ih (by omega) ⟨i.val - 1, by omega⟩ (show i.val - 1 < n by omega)
      rw [hprev]
      by_cases hilt : i.val < t + 1
      · have hilt' : i.val - 1 < t := by omega
        simp only [hilt, hilt', ↓reduceDIte]
        congr 2
        ext
        dsimp only
        omega
      · have hilt' : ¬(i.val - 1 < t) := by omega
        simp only [hilt, hilt', ↓reduceDIte]
        congr 1
        ext
        dsimp only
        omega

/-- After `2n` substeps, `ĥ^n_{\{μ̂^n\}}(x)` preserves the negative-cycle coordinates `i < n` and
sets all isolated coordinates `i ≥ n` to `false`. -/
theorem blockParDynamics_arbitBAN_apply {n : ℕ} (hn : 0 < n) (x : Config (3 * n))
    (i : Fin (3 * n)) :
    blockParDynamics (arbitBAN n) (arbitSchedule n hn) x i =
      if i.val < n then x i else false := by
  rw [blockParDynamics_eq_substep, numSubsteps_arbitSchedule hn]
  by_cases hlt : i.val < n
  · simp only [hlt, ↓reduceIte]
    have h2n : 2 * n = n + n := by omega
    rw [h2n]
    have hstep2 := arbitBAN_substep_cycle_add hn x n n (le_refl n) i hlt
    simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel_left] at hstep2
    rw [hstep2]
    have hstep1 := arbitBAN_substep_cycle_add hn x 0 n (le_refl n) i hlt
    simp only [Nat.zero_add, hlt, ↓reduceDIte, Nat.add_sub_cancel_left, blockParSubstep_zero]
      at hstep1
    rw [hstep1, Bool.not_not]
  · simp only [hlt, ↓reduceIte]
    have hge : n ≤ i.val := Nat.le_of_not_lt hlt
    set t₀ := i.val - n
    have ht₀ : t₀ < 2 * n := by omega
    have hmem_t₀ : i ∈ (arbitSchedule n hn).substepBlock t₀ := by
      rw [mem_substepBlock_arbitSchedule_iff_of_ge hn t₀ hge, Nat.mod_eq_of_lt ht₀]
    have hval_t₀ :
        blockParSubstep (arbitBAN n) (arbitSchedule n hn) (t₀ + 1) x i = false := by
      rw [blockParSubstep_succ, blockUpdate_apply_of_mem _ _ hmem_t₀]
      have h0 : i.val ≠ 0 := by omega
      simp [arbitBAN, h0, hlt]
    have hkeep : ∀ k, t₀ + 1 ≤ k → k ≤ 2 * n →
        blockParSubstep (arbitBAN n) (arbitSchedule n hn) k x i = false := by
      intro k hk₁ hk₂
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_or_lt_of_le hk₁ with heq | hlt'
        · exact heq ▸ hval_t₀
        · have hnotmem : i ∉ (arbitSchedule n hn).substepBlock k := by
            rw [mem_substepBlock_arbitSchedule_iff_of_ge hn k hge,
              Nat.mod_eq_of_lt (by omega)]
            omega
          rw [blockParSubstep_succ, blockUpdate_apply_of_notMem _ _ hnotmem]
          exact ih (by omega) (by omega)
    exact hkeep (2 * n) (by omega) (le_refl _)

/-- **Theorem 1 (Section 4.1)**: For every integer `n > 0`, under the block-parallel update
schedule `μ̂^n = {(0), (1), ..., (n - 1), (n, n + 1, ..., 3n - 1)}`, the dynamics
`ĥ^n_{\{μ̂^n\}}` has `2^n` fixed points (whereas `ĥ^n` has `0` fixed points in parallel or under
any block-sequential schedule). -/
theorem card_fixedPoints_arbitBAN_blockPar {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints (blockParDynamics (arbitBAN n) (arbitSchedule n hn))) =
      2 ^ n := by
  let e : (Fin n → Bool) ≃
      Function.fixedPoints (blockParDynamics (arbitBAN n) (arbitSchedule n hn)) :=
    { toFun := fun y ↦
        ⟨fun i ↦ if hlt : i.val < n then y ⟨i.val, hlt⟩ else false, by
          funext i
          rw [blockParDynamics_arbitBAN_apply hn]
          by_cases hlt : i.val < n <;> simp [hlt]⟩
      invFun := fun x i ↦ x.1 ⟨i.val, by omega⟩
      left_inv := fun y ↦ by
        funext i
        simp [i.isLt]
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        dsimp only
        have hfx := congrFun hx i
        rw [blockParDynamics_arbitBAN_apply hn] at hfx
        by_cases hlt : i.val < n
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hfx ⊢
          exact hfx }
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_fin]

/-! ### Positive-cycle variant of size `2n` (Observation after Theorem 1) -/

/-- The size-`2n` BAN obtained from `ĥ^n` by removing the negation at automaton `0` and removing
`n` constant-`0` automata: a positive cycle on `{0, ..., n - 1}` plus `n` constant-`0` isolated
nodes `{n, ..., 2n - 1}`. -/
def arbitPosBAN (n : ℕ) : BAN (2 * n) :=
  fun x i ↦
    if h0 : i.val = 0 then
      x ⟨n - 1, by omega⟩
    else if hlt : i.val < n then
      x ⟨i.val - 1, by omega⟩
    else
      false

private def arbitPosLongBlock (n : ℕ) : List (Fin (2 * n)) :=
  (List.finRange n).map fun j ↦ ⟨n + j.val, by omega⟩

private lemma length_arbitPosLongBlock (n : ℕ) : (arbitPosLongBlock n).length = n := by
  simp [arbitPosLongBlock]

private lemma mem_arbitPosLongBlock_iff {n : ℕ} (i : Fin (2 * n)) :
    i ∈ arbitPosLongBlock n ↔ n ≤ i.val := by
  simp only [arbitPosLongBlock, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, hj⟩
    have := congrArg Fin.val hj
    dsimp only at this
    omega
  · intro hge
    refine ⟨⟨i.val - n, by omega⟩, ?_⟩
    ext
    dsimp only
    omega

private lemma nodup_arbitPosLongBlock (n : ℕ) : (arbitPosLongBlock n).Nodup := by
  refine (List.nodup_finRange n).map ?_
  intro a b hab
  have := congrArg Fin.val hab
  dsimp only at this
  exact Fin.ext (by omega)

/-- The `n`-substep block-parallel schedule `{(0), ..., (n - 1), (n, ..., 2n - 1)} ∈ BP_{2n}` for
`n > 0`. -/
def arbitPosSchedule (n : ℕ) (hn : 0 < n) : BlockParallelSchedule (2 * n) where
  blocks :=
    insert (arbitPosLongBlock n)
      ((Finset.univ : Finset (Fin n)).image fun i ↦ [⟨i.val, by omega⟩])
  nonempty_mem := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · intro hnil
      have := congrArg List.length hnil
      rw [length_arbitPosLongBlock, List.length_nil] at this
      omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨_, rfl⟩ := hS
      simp
  nodup_mem := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact nodup_arbitPosLongBlock n
    · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
      obtain ⟨_, rfl⟩ := hS
      simp
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hS₁ hS₂
    rcases hS₁ with rfl | ⟨i, rfl⟩ <;> rcases hS₂ with rfl | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · intro a ha₁ ha₂
      rw [mem_arbitPosLongBlock_iff] at ha₁
      simp only [List.mem_singleton] at ha₂
      subst ha₂
      dsimp only at ha₁
      omega
    · intro a ha₁ ha₂
      rw [mem_arbitPosLongBlock_iff] at ha₂
      simp only [List.mem_singleton] at ha₁
      subst ha₁
      dsimp only at ha₂
      omega
    · intro a ha₁ ha₂
      simp only [List.mem_singleton] at ha₁ ha₂
      apply hne
      have : i.val = j.val := by
        have := congrArg Fin.val (ha₁.symm.trans ha₂)
        simpa using this
      rw [Fin.ext this]
  cover := by
    intro i
    by_cases hlt : i.val < n
    · refine ⟨[i], Finset.mem_insert_of_mem ?_, List.mem_singleton_self i⟩
      exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    · exact ⟨arbitPosLongBlock n, Finset.mem_insert_self _ _,
        (mem_arbitPosLongBlock_iff i).mpr (Nat.le_of_not_lt hlt)⟩

/-- The schedule `arbitPosSchedule n hn` has `n` substeps. -/
theorem numSubsteps_arbitPosSchedule {n : ℕ} (hn : 0 < n) :
    (arbitPosSchedule n hn).numSubsteps = n := by
  rw [BlockParallelSchedule.numSubsteps_eq_lcm]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro S hS
    simp only [arbitPosSchedule, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hS
    rcases hS with rfl | ⟨_, rfl⟩
    · rw [length_arbitPosLongBlock]
    · simp
  · have hmem : arbitPosLongBlock n ∈ (arbitPosSchedule n hn).blocks := Finset.mem_insert_self _ _
    simpa [length_arbitPosLongBlock] using Finset.dvd_lcm (f := List.length) hmem

/-- For `n > 0`, the size-`2n` positive variant has `2` fixed points in parallel. -/
theorem card_fixedPoints_arbitPosBAN_parallel {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints (arbitPosBAN n)) = 2 := by
  let e : Bool ≃ Function.fixedPoints (arbitPosBAN n) :=
    { toFun := fun b ↦
        ⟨fun i ↦ if i.val < n then b else false, by
          funext i
          by_cases h0 : i.val = 0
          · have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
            simp [arbitPosBAN, h0, hn1, hn]
          · by_cases hlt : i.val < n
            · have hpred : i.val - 1 < n := by omega
              simp [arbitPosBAN, h0, hlt, hpred]
            · simp [arbitPosBAN, h0, hlt]⟩
      invFun := fun x ↦ x.1 ⟨0, by omega⟩
      left_inv := fun b ↦ by simp [hn]
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        dsimp only
        have hstep : ∀ k (hk : k < n), x ⟨k, by omega⟩ = x ⟨0, by omega⟩ := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have hfx := congrFun hx ⟨k + 1, by omega⟩
            simp only [arbitPosBAN, Nat.succ_ne_zero, ↓reduceDIte, hk, Nat.add_sub_cancel] at hfx
            exact hfx.symm.trans (ih (Nat.lt_of_succ_lt hk))
        by_cases hlt : i.val < n
        · simp only [hlt, ↓reduceIte]
          exact (hstep i.val hlt).symm
        · simp only [hlt, ↓reduceIte]
          have hfx := congrFun hx i
          have h0 : i.val ≠ 0 := by omega
          simp only [arbitPosBAN, h0, ↓reduceDIte, hlt] at hfx
          exact hfx }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- For `n > 0`, the size-`2n` positive variant has `2^n` fixed points under the `n`-substep
block-parallel schedule `arbitPosSchedule n hn`. -/
theorem card_fixedPoints_arbitPosBAN_blockPar {n : ℕ} (hn : 0 < n) :
    Nat.card (Function.fixedPoints (blockParDynamics (arbitPosBAN n) (arbitPosSchedule n hn))) =
      2 ^ n := by
  have hmem_lt : ∀ (t : ℕ) (i : Fin (2 * n)), i.val < n →
      i ∈ (arbitPosSchedule n hn).substepBlock t := by
    intro t i hlt
    have hS : [i] ∈ (arbitPosSchedule n hn).blocks := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩
    have hmem := (arbitPosSchedule n hn).mem_substepBlock_iff_of_mem hS (r := 0) (by simp) t
    simpa using hmem.mpr (Nat.mod_one t)
  have hmem_ge : ∀ (t : ℕ) (i : Fin (2 * n)), n ≤ i.val →
      (i ∈ (arbitPosSchedule n hn).substepBlock t ↔ t % n = i.val - n) := by
    intro t i hge
    have hS : arbitPosLongBlock n ∈ (arbitPosSchedule n hn).blocks := Finset.mem_insert_self _ _
    have hr : i.val - n < (arbitPosLongBlock n).length := by
      rw [length_arbitPosLongBlock]; omega
    have hget : (arbitPosLongBlock n)[i.val - n]'hr = i := by
      ext
      simp only [arbitPosLongBlock, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      omega
    have hmem := (arbitPosSchedule n hn).mem_substepBlock_iff_of_mem hS hr t
    rwa [hget, length_arbitPosLongBlock] at hmem
  have hcycle : ∀ (x : Config (2 * n)) (t : ℕ), t ≤ n → ∀ (i : Fin (2 * n)), i.val < n →
      blockParSubstep (arbitPosBAN n) (arbitPosSchedule n hn) t x i =
        if hi : i.val < t then x ⟨n + i.val - t, by omega⟩ else x ⟨i.val - t, by omega⟩ := by
    intro x t
    induction t with
    | zero => intro _ i _; simp
    | succ t ih =>
      intro ht i hlt
      rw [blockParSubstep_succ, blockUpdate_apply_of_mem _ _ (hmem_lt t i hlt)]
      by_cases h0 : i.val = 0
      · simp only [arbitPosBAN, h0, ↓reduceDIte, Nat.succ_pos]
        have hprev := ih (by omega) ⟨n - 1, by omega⟩ (show n - 1 < n by omega)
        have hnotlt : ¬(n - 1 < t) := by omega
        simp only [hnotlt, ↓reduceDIte] at hprev
        rw [hprev]
        congr 1; ext; dsimp only; omega
      · simp only [arbitPosBAN, h0, ↓reduceDIte, hlt]
        have hprev := ih (by omega) ⟨i.val - 1, by omega⟩ (show i.val - 1 < n by omega)
        rw [hprev]
        by_cases hilt : i.val < t + 1
        · have hilt' : i.val - 1 < t := by omega
          simp only [hilt, hilt', ↓reduceDIte]
          congr 1; ext; dsimp only; omega
        · have hilt' : ¬(i.val - 1 < t) := by omega
          simp only [hilt, hilt', ↓reduceDIte]
          congr 1; ext; dsimp only; omega
  have hdyn : ∀ (x : Config (2 * n)) (i : Fin (2 * n)),
      blockParDynamics (arbitPosBAN n) (arbitPosSchedule n hn) x i =
        if i.val < n then x i else false := by
    intro x i
    rw [blockParDynamics_eq_substep, numSubsteps_arbitPosSchedule hn]
    by_cases hlt : i.val < n
    · simp only [hlt, ↓reduceIte]
      have h1 := hcycle x n (le_refl n) i hlt
      simpa [hlt] using h1
    · simp only [hlt, ↓reduceIte]
      have hge : n ≤ i.val := Nat.le_of_not_lt hlt
      set t₀ := i.val - n
      have ht₀ : t₀ < n := by omega
      have hval_t₀ :
          blockParSubstep (arbitPosBAN n) (arbitPosSchedule n hn) (t₀ + 1) x i = false := by
        rw [blockParSubstep_succ, blockUpdate_apply_of_mem _ _
          ((hmem_ge t₀ i hge).mpr (Nat.mod_eq_of_lt ht₀))]
        have h0 : i.val ≠ 0 := by omega
        simp [arbitPosBAN, h0, hlt]
      have hkeep : ∀ k, t₀ + 1 ≤ k → k ≤ n →
          blockParSubstep (arbitPosBAN n) (arbitPosSchedule n hn) k x i = false := by
        intro k hk₁ hk₂
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hk₁ with heq | hlt'
          · exact heq ▸ hval_t₀
          · have hnotmem : i ∉ (arbitPosSchedule n hn).substepBlock k := by
              rw [hmem_ge k i hge, Nat.mod_eq_of_lt (by omega)]
              omega
            rw [blockParSubstep_succ, blockUpdate_apply_of_notMem _ _ hnotmem]
            exact ih (by omega) (by omega)
      exact hkeep n (by omega) (le_refl n)
  let e : (Fin n → Bool) ≃
      Function.fixedPoints (blockParDynamics (arbitPosBAN n) (arbitPosSchedule n hn)) :=
    { toFun := fun y ↦
        ⟨fun i ↦ if hlt : i.val < n then y ⟨i.val, hlt⟩ else false, by
          funext i
          rw [hdyn]
          by_cases hlt : i.val < n <;> simp [hlt]⟩
      invFun := fun x i ↦ x.1 ⟨i.val, by omega⟩
      left_inv := fun y ↦ by funext i; simp [i.isLt]
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        dsimp only
        have hfx := congrFun hx i
        rw [hdyn] at hfx
        by_cases hlt : i.val < n
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, ↓reduceIte] at hfx ⊢
          exact hfx }
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_fin]

/-! ### Section 2 running example (`n = 5`, Figure 1) and Section 4 minimal example (Figure 2) -/

/-- The block-parallel schedule `μ_new = {(0, 1), (2, 3, 4)} ∈ BP_5` from Section 2. -/
def example5Schedule : BlockParallelSchedule 5 where
  blocks := {[(0 : Fin 5), 1], [2, 3, 4]}
  nonempty_mem := by decide
  nodup_mem := by decide
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
    rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
    · exact (hne rfl).elim
    · intro a ha₁ ha₂; revert a ha₁ ha₂; decide
    · intro a ha₁ ha₂; revert a ha₁ ha₂; decide
    · exact (hne rfl).elim
  cover := by decide

/-- `μ_new` has `6` substeps. -/
theorem numSubsteps_example5Schedule : example5Schedule.numSubsteps = 6 := by
  rw [BlockParallelSchedule.numSubsteps_eq_lcm]
  decide

private lemma mem_substepBlock_example5 (t : ℕ) (i : Fin 5) :
    i ∈ example5Schedule.substepBlock t ↔
      (i = 0 ∧ t % 2 = 0) ∨ (i = 1 ∧ t % 2 = 1) ∨
      (i = 2 ∧ t % 3 = 0) ∨ (i = 3 ∧ t % 3 = 1) ∨ (i = 4 ∧ t % 3 = 2) := by
  have h01 : ([(0 : Fin 5), 1]) ∈ example5Schedule.blocks := by decide
  have h234 : ([(2 : Fin 5), 3, 4]) ∈ example5Schedule.blocks := by decide
  match i with
  | ⟨0, _⟩ =>
    simpa using example5Schedule.mem_substepBlock_iff_of_mem h01 (r := 0) (by decide) t
  | ⟨1, _⟩ =>
    simpa using example5Schedule.mem_substepBlock_iff_of_mem h01 (r := 1) (by decide) t
  | ⟨2, _⟩ =>
    simpa using example5Schedule.mem_substepBlock_iff_of_mem h234 (r := 0) (by decide) t
  | ⟨3, _⟩ =>
    simpa using example5Schedule.mem_substepBlock_iff_of_mem h234 (r := 1) (by decide) t
  | ⟨4, _⟩ =>
    simpa using example5Schedule.mem_substepBlock_iff_of_mem h234 (r := 2) (by decide) t

private lemma predFin_five (i : Fin 5) :
    predFin i = match i with
      | 0 => 4
      | 1 => 0
      | 2 => 1
      | 3 => 2
      | 4 => 3 := by
  match i with
  | 0 => exact predFin_zero (by decide)
  | 1 => exact predFin_of_pos (1 : Fin 5) (by decide)
  | 2 => exact predFin_of_pos (2 : Fin 5) (by decide)
  | 3 => exact predFin_of_pos (3 : Fin 5) (by decide)
  | 4 => exact predFin_of_pos (4 : Fin 5) (by decide)

private def ex5PredStep : ℕ → Fin 5 → Fin 5
  | 0 => id
  | t + 1 => fun j ↦
      if (j = 0 ∧ t % 2 = 0) ∨ (j = 1 ∧ t % 2 = 1) ∨
          (j = 2 ∧ t % 3 = 0) ∨ (j = 3 ∧ t % 3 = 1) ∨ (j = 4 ∧ t % 3 = 2) then
        ex5PredStep t (match j with
          | 0 => 4
          | 1 => 0
          | 2 => 1
          | 3 => 2
          | 4 => 3)
      else
        ex5PredStep t j

private lemma substepPred_example5_eq (t : ℕ) (j : Fin 5) :
    substepPred predFin example5Schedule t j = ex5PredStep t j := by
  induction t generalizing j with
  | zero => exact substepPred_zero predFin example5Schedule j
  | succ t ih =>
    by_cases hmem : j ∈ example5Schedule.substepBlock t
    · rw [substepPred_succ_of_mem _ _ hmem, ih]
      dsimp only [ex5PredStep]
      have hcond := (mem_substepBlock_example5 t j).mp hmem
      simp only [hcond, ↓reduceIte, predFin_five]
    · rw [substepPred_succ_of_notMem _ _ hmem, ih]
      dsimp only [ex5PredStep]
      have hcond := mt (mem_substepBlock_example5 t j).mpr hmem
      simp only [hcond, ↓reduceIte]

/-- The final parallelization `g^{(6)} = f^{5+}_{\{μ_new\}}` maps `0, 1 ↦ x_1` and
`2, 3, 4 ↦ x_4`. -/
theorem blockParDynamics_example5_apply (x : Config 5) (i : Fin 5) :
    blockParDynamics (posCycleBAN 5) example5Schedule x i =
      x (if i.val < 2 then 1 else 4) := by
  rw [blockParDynamics_eq_substep, numSubsteps_example5Schedule]
  have hp := blockParSubstep_eq_substepPred (f := posCycleBAN 5) (pred := predFin)
    (fun y j ↦ posCycleBAN_apply y j) example5Schedule 6 x i
  rw [hp, substepPred_example5_eq]
  have h6 : ∀ j : Fin 5, ex5PredStep 6 j = if j.val < 2 then 1 else 4 := by decide
  rw [h6 i]

/-- The interaction graph of `f^{5+}_{\{μ_new\}}` has `2` directed cycles and `4` fixed points. -/
theorem example5_cycles_and_fixedPoints :
    cycleCount (interactionGraph (blockParDynamics (posCycleBAN 5) example5Schedule)) = 2 ∧
      Nat.card (Function.fixedPoints (blockParDynamics (posCycleBAN 5) example5Schedule)) = 4 := by
  let p : Fin 5 → Fin 5 := fun i ↦ if i.val < 2 then 1 else 4
  have hf : ∀ x i, blockParDynamics (posCycleBAN 5) example5Schedule x i = x (p i) :=
    blockParDynamics_example5_apply
  have hG : interactionGraph (blockParDynamics (posCycleBAN 5) example5Schedule) =
      funcDigraph p := interactionGraph_eq_funcDigraph hf
  have hidem : ∀ i : Fin 5, p (p i) = p i := by decide
  have hcyc : cycleCount (interactionGraph (blockParDynamics (posCycleBAN 5) example5Schedule)) =
      2 := by
    rw [hG, cycleCount_funcDigraph_of_idempotent hidem]
    let e : Bool ≃ Function.fixedPoints p :=
      { toFun := fun b ↦ ⟨if b then 4 else 1, by cases b <;> decide⟩
        invFun := fun v ↦ decide (v.1 = 4)
        left_inv := by decide
        right_inv := fun ⟨v, hv⟩ ↦ by
          ext
          revert v hv
          decide }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hfp := (card_fixedPoints_and_cycleCount_of_copy
    (f := blockParDynamics (posCycleBAN 5) example5Schedule) (fun i ↦ ⟨p i, fun x ↦ hf x i⟩)).2
  rw [hcyc] at hfp
  exact ⟨hcyc, hfp⟩

/-- The minimal disconnected size-`3` BAN of Figure 2: `f_0(x) = x_1`, `f_1(x) = x_0`,
`f_2(x) = ¬x_2`. -/
def example3BAN : BAN 3 :=
  fun x i ↦
    match i with
    | ⟨0, _⟩ => x 1
    | ⟨1, _⟩ => x 0
    | ⟨2, _⟩ => !x 2

/-- The block-parallel schedule `μ = {(0, 1), (2)} ∈ BP_3` of Figure 2. -/
def example3Schedule : BlockParallelSchedule 3 where
  blocks := {[(0 : Fin 3), 1], [2]}
  nonempty_mem := by decide
  nodup_mem := by decide
  pairwise_disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS₁ hS₂
    rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
    · exact (hne rfl).elim
    · intro a ha₁ ha₂; revert a ha₁ ha₂; decide
    · intro a ha₁ ha₂; revert a ha₁ ha₂; decide
    · exact (hne rfl).elim
  cover := by decide

/-- Figure 2's BAN has `0` fixed points in parallel (hence under any block-sequential schedule). -/
theorem fixedPoints_example3_eq_empty :
    Function.fixedPoints example3BAN = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have h2 := congrFun hx 2
  simp only [example3BAN] at h2
  cases h : x 2 <;> simp [h] at h2

/-- Figure 2's BAN under `μ = {(0, 1), (2)}` has `4` fixed points (`000`, `001`, `110`, `111`). -/
theorem card_fixedPoints_example3_blockPar :
    Nat.card (Function.fixedPoints (blockParDynamics example3BAN example3Schedule)) = 4 := by
  have hnum : example3Schedule.numSubsteps = 2 := by
    rw [BlockParallelSchedule.numSubsteps_eq_lcm]
    decide
  have h01 : ([(0 : Fin 3), 1]) ∈ example3Schedule.blocks := by decide
  have h2 : ([(2 : Fin 3)]) ∈ example3Schedule.blocks := by decide
  have h0_in_0 : (0 : Fin 3) ∈ example3Schedule.substepBlock 0 :=
    (example3Schedule.mem_substepBlock_iff_of_mem h01 (r := 0) (by decide) 0).mpr rfl
  have h1_not_0 : (1 : Fin 3) ∉ example3Schedule.substepBlock 0 := by
    intro h
    have hmod := (example3Schedule.mem_substepBlock_iff_of_mem h01 (r := 1) (by decide) 0).mp h
    exact absurd hmod (by decide)
  have h2_in_0 : (2 : Fin 3) ∈ example3Schedule.substepBlock 0 :=
    (example3Schedule.mem_substepBlock_iff_of_mem h2 (r := 0) (by decide) 0).mpr rfl
  have h0_not_1 : (0 : Fin 3) ∉ example3Schedule.substepBlock 1 := by
    intro h
    have hmod := (example3Schedule.mem_substepBlock_iff_of_mem h01 (r := 0) (by decide) 1).mp h
    exact absurd hmod (by decide)
  have h1_in_1 : (1 : Fin 3) ∈ example3Schedule.substepBlock 1 :=
    (example3Schedule.mem_substepBlock_iff_of_mem h01 (r := 1) (by decide) 1).mpr rfl
  have h2_in_1 : (2 : Fin 3) ∈ example3Schedule.substepBlock 1 :=
    (example3Schedule.mem_substepBlock_iff_of_mem h2 (r := 0) (by decide) 1).mpr rfl
  have hdyn : ∀ x : Config 3,
      x ∈ Function.fixedPoints (blockParDynamics example3BAN example3Schedule) ↔ x 0 = x 1 := by
    intro x
    change blockParDynamics example3BAN example3Schedule x = x ↔ x 0 = x 1
    rw [blockParDynamics_eq_substep, hnum, blockParSubstep_succ, blockParSubstep_succ,
      blockParSubstep_zero]
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [blockUpdate_apply_of_notMem _ _ h0_not_1,
        blockUpdate_apply_of_mem _ _ h0_in_0] at h0
      exact h0.symm
    · intro h01_eq
      funext i
      match i with
      | 0 =>
        rw [blockUpdate_apply_of_notMem _ _ h0_not_1, blockUpdate_apply_of_mem _ _ h0_in_0]
        exact h01_eq.symm
      | 1 =>
        rw [blockUpdate_apply_of_mem _ _ h1_in_1]
        change blockUpdate example3BAN (example3Schedule.substepBlock 0) x 0 = x 1
        rw [blockUpdate_apply_of_mem _ _ h0_in_0]
        rfl
      | 2 =>
        rw [blockUpdate_apply_of_mem _ _ h2_in_1]
        change (!(blockUpdate example3BAN (example3Schedule.substepBlock 0) x 2)) = x 2
        rw [blockUpdate_apply_of_mem _ _ h2_in_0]
        exact Bool.not_not (x 2)
  let e : (Bool × Bool) ≃
      Function.fixedPoints (blockParDynamics example3BAN example3Schedule) :=
    { toFun := fun ⟨a, b⟩ ↦
        ⟨fun i ↦ if i.val < 2 then a else b, (hdyn _).mpr rfl⟩
      invFun := fun x ↦ (x.1 0, x.1 2)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        have h01_eq : x 0 = x 1 := (hdyn x).mp hx
        match i with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => exact h01_eq
        | ⟨2, _⟩ => rfl }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end Papers.arxiv_2505_15499
