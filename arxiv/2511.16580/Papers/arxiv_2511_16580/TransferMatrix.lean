module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16580.Defs
public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Transfer-Matrix Product and Euler Factorization

Formalizes Sections 5 and 6 of `main.tex` (`arXiv:2511.16580v2`):
finite ordered transfer-matrix products and their convergence in `PowerSeries.WithPiTopology` to
`\mathcal{F}(q)` (Theorem 2), and the normalized Euler-type
factorization (Theorem 3).

## Main declarations

- `Papers.arxiv_2511_16580.transferProd`, `Papers.arxiv_2511_16580.blockSeparatedLe`,
  `Papers.arxiv_2511_16580.terminalState`: finite ordered transfer-matrix products,
  part-bounded block-separated overpartitions, and automaton terminal state.
- `Papers.arxiv_2511_16580.coeff_vecMul_transferProd_apply`,
  `Papers.arxiv_2511_16580.coeff_vecMul_transferProd_dot_finalStateVec`,
  `Papers.arxiv_2511_16580.transferMatrixInfiniteProd`,
  `Papers.arxiv_2511_16580.tendsto_transferProd`,
  `Papers.arxiv_2511_16580.limUnder_transferProd`,
  `Papers.arxiv_2511_16580.blockSeparatedSeries_eq_transferMatrixInfiniteProd`,
  `Papers.arxiv_2511_16580.blockSeparatedSeries_eq_limUnder_transferProd`,
  `Papers.arxiv_2511_16580.tendsto_vecMul_transferProd`: inductive counting step, coefficient
  stabilization, and Theorem 2 (`thm:matrix-detailed`).
- `Papers.arxiv_2511_16580.normalizedProd`, `Papers.arxiv_2511_16580.eulerPrefixProd`,
  `Papers.arxiv_2511_16580.normalizedMatrixInfiniteProd`,
  `Papers.arxiv_2511_16580.tendsto_normalizedProd`,
  `Papers.arxiv_2511_16580.pentagonalSeries_smul_transferMatrixInfiniteProd`,
  `Papers.arxiv_2511_16580.normalizedLimit₀`, `Papers.arxiv_2511_16580.normalizedLimit₁`,
  `Papers.arxiv_2511_16580.pentagonalSeries_mul_blockSeparatedSeries`,
  `Papers.arxiv_2511_16580.tprod_one_sub_X_pow_mul_blockSeparatedSeries`,
  `Papers.arxiv_2511_16580.blockSeparatedSeries_eq_partitionSeries_mul_normalizedLimit`:
  normalized Euler factorization (Theorem 3, `thm:euler-factorization`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.16580v2`):

- Sections 4–5 (`main.tex:443-709`, Theorem 2 `\label{thm:matrix-detailed}` at `674-709`):
  `transferProd`, `blockSeparatedLe`, `terminalState`, `coeff_vecMul_transferProd_apply`,
  `coeff_vecMul_transferProd_dot_finalStateVec`, `transferMatrixInfiniteProd`,
  `tendsto_transferProd`, `limUnder_transferProd`,
  `blockSeparatedSeries_eq_transferMatrixInfiniteProd`,
  `blockSeparatedSeries_eq_limUnder_transferProd`, `tendsto_vecMul_transferProd`.
- Section 6 / Theorem 3 `\label{thm:euler-factorization}` (`main.tex:712-830`):
  `one_sub_pow_smul_vecMul_transferMatrix`, `normalizedProd`, `eulerPrefixProd`,
  `eulerPrefixProd_smul_transferProd`, `normalizedSeq_eq_normalizedProd`,
  `eulerPrefixProd_mul_vecMul_transferProd`, `coeff_normalizedProd_succ_of_le`,
  `coeff_normalizedProd_eq_of_le`, `normalizedMatrixInfiniteProd`,
  `coeff_normalizedMatrixInfiniteProd`, `tendsto_normalizedProd`,
  `pentagonalSeries_smul_transferMatrixInfiniteProd`, `normalizedLimit₀`, `normalizedLimit₁`,
  `tendsto_normalizedSeq_fst`, `tendsto_normalizedSeq_snd`,
  `pentagonalSeries_mul_blockSeparatedSeries`,
  `blockSeparatedSeries_eq_partitionSeries_mul_normalizedLimit`,
  `blockSeparatedSeries_eq_ringInverse_pentagonalSeries_mul`,
  `blockSeparatedSeries_eq_inv_pentagonalSeries_mul`, `tprod_one_sub_X_pow_eq_pentagonalSeries`,
  `tprod_one_sub_X_pow_mul_blockSeparatedSeries`, `blockSeparatedSeries_eq_ringInverse_tprod_mul`,
  `blockSeparatedSeries_eq_inv_tprod_mul`.
-/

public section

namespace Papers.arxiv_2511_16580

open PowerSeries
open scoped Finset Matrix PowerSeries PowerSeries.WithPiTopology

/-! ### Bounded-Part-Size Overpartitions and Finite Transfer Products -/

/-- Ordered product `M_1(q) M_2(q) ⋯ M_N(q)` of the first `N` transfer matrices. -/
noncomputable def transferProd (R : Type*) [Semiring R] (N : ℕ) :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  ((List.range N).map (fun j ↦ transferMatrix R (j + 1))).prod

theorem transferProd_def (R : Type*) [Semiring R] (N : ℕ) :
    transferProd R N = ((List.range N).map (fun j ↦ transferMatrix R (j + 1))).prod := by
  unfold transferProd; rfl

@[simp]
theorem transferProd_zero (R : Type*) [Semiring R] :
    transferProd R 0 = 1 := by
  rw [transferProd_def, List.range_zero, List.map_nil, List.prod_nil]

theorem transferProd_succ (R : Type*) [Semiring R] (N : ℕ) :
    transferProd R (N + 1) = transferProd R N * transferMatrix R (N + 1) := by
  rw [transferProd_def, List.range_succ, List.map_append, List.map_singleton, List.prod_append,
    List.prod_singleton, transferProd_def]

/-- The finite set `\mathcal{B}_{\le N}(n)` of block-separated overpartitions of `n` whose parts
are all at most `N`. -/
def blockSeparatedLe (N n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (blockSeparatedOverpartitions n).filter fun x ↦ ∀ j ∈ x.1.parts, j ≤ N

theorem blockSeparatedLe_def (N n : ℕ) :
    blockSeparatedLe N n =
      (blockSeparatedOverpartitions n).filter fun x ↦ ∀ j ∈ x.1.parts, j ≤ N := by
  unfold blockSeparatedLe; rfl

@[simp, grind =]
theorem mem_blockSeparatedLe {N n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ blockSeparatedLe N n ↔
      IsBlockSeparatedOverpartition x.1 x.2 ∧ ∀ j ∈ x.1.parts, j ≤ N := by
  rw [blockSeparatedLe_def, Finset.mem_filter, mem_blockSeparatedOverpartitions]

/-- When `n ≤ N`, every part of a partition of `n` is at most `N`, so `blockSeparatedLe N n`
coincides with `blockSeparatedOverpartitions n`. -/
theorem blockSeparatedLe_eq_of_le {N n : ℕ} (hn : n ≤ N) :
    blockSeparatedLe N n = blockSeparatedOverpartitions n := by
  ext x
  rw [mem_blockSeparatedLe, mem_blockSeparatedOverpartitions]
  exact ⟨And.left, fun h ↦ ⟨h, fun j hj ↦ (Nat.Partition.le_of_mem_parts hj).trans hn⟩⟩

/-- Automaton terminal state of an overpartition `(p, S)`: state `0` if `p` has no parts or its
largest distinct part is not in `S`, and state `1` if its largest distinct part is in `S`. -/
def terminalState {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Fin 2 :=
  if h : p.parts.toFinset.Nonempty then
    if p.parts.toFinset.max' h ∈ S then 1 else 0
  else 0

theorem terminalState_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    terminalState p S =
      if h : p.parts.toFinset.Nonempty then
        if p.parts.toFinset.max' h ∈ S then 1 else 0
      else 0 := by
  unfold terminalState; rfl

theorem terminalState_eq_one_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    terminalState p S = 1 ↔ ∃ h : p.parts.toFinset.Nonempty, p.parts.toFinset.max' h ∈ S := by
  rw [terminalState_def]
  by_cases h1 : p.parts.toFinset.Nonempty
  · by_cases h2 : p.parts.toFinset.max' h1 ∈ S
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem terminalState_eq_zero_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    terminalState p S = 0 ↔ ∀ h : p.parts.toFinset.Nonempty, p.parts.toFinset.max' h ∉ S := by
  rw [terminalState_def]
  by_cases h1 : p.parts.toFinset.Nonempty
  · by_cases h2 : p.parts.toFinset.max' h1 ∈ S
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

@[simp]
theorem terminalState_zero_left (p : Nat.Partition 0) (S : Finset ℕ) :
    terminalState p S = 0 := by
  rw [terminalState_eq_zero_iff]
  intro h
  obtain ⟨a, ha⟩ := h
  simp at ha

@[simp]
theorem terminalState_empty {n : ℕ} (p : Nat.Partition n) :
    terminalState p ∅ = 0 := by
  rw [terminalState_eq_zero_iff]
  intro _ hm
  exact Finset.notMem_empty _ hm

private theorem initialStateVec_vecMul {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R⟦X⟧) (b : Fin 2) :
    (initialStateVec R ᵥ* M) b = M 0 b := by
  rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, initialStateVec_zero, initialStateVec_one,
    one_mul, zero_mul, add_zero]

private theorem dot_finalStateVec {R : Type*} [Semiring R] (v : Fin 2 → R⟦X⟧) :
    v ⬝ᵥ finalStateVec R = v 0 + v 1 := by
  rw [dotProduct, Fin.sum_univ_two, finalStateVec_zero, finalStateVec_one, mul_one, mul_one]

private theorem coeff_mul_blockGenSeries {R : Type*} [Semiring R] (f : R⟦X⟧) {j : ℕ}
    (hj : 0 < j) (n : ℕ) :
    (f * blockGenSeries R j).coeff n =
      ∑ m ∈ Finset.Icc 1 (n / j), f.coeff (n - m * j) := by
  rw [PowerSeries.coeff_mul]
  refine (Finset.sum_of_injOn (fun m ↦ (n - m * j, m * j)) ?_ ?_ ?_ ?_).symm
  · intro m₁ _ m₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hj (Prod.mk.inj h).2
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm
    have hmul : m * j ≤ n := (Nat.le_div_iff_mul_le hj).mp hm.2
    simp only [Finset.mem_coe, Finset.mem_antidiagonal]
    omega
  · rintro ⟨a, b⟩ hab hnot
    simp only [Finset.mem_antidiagonal] at hab
    by_cases hcoeff : (blockGenSeries R j).coeff b = 0
    · rw [hcoeff, mul_zero]
    · exfalso
      rw [coeff_blockGenSeries] at hcoeff
      have hcond : 0 < j ∧ 0 < b ∧ j ∣ b := by
        by_contra hc
        rw [ite_eq_right hc] at hcoeff
        exact hcoeff rfl
      rcases hcond.2.2 with ⟨m, rfl⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp at hcond
        · exact hmpos
      have hmle : m ≤ n / j := (Nat.le_div_iff_mul_le hj).mpr (by rw [mul_comm]; omega)
      apply hnot
      refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmle⟩, ?_⟩
      ext <;> dsimp
      · rw [mul_comm m j]; omega
      · rw [mul_comm m j]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hmpos : 0 < m * j := Nat.mul_pos hm.1 hj
    rw [coeff_blockGenSeries, ite_eq_left ⟨hj, hmpos, dvd_mul_left j m⟩, mul_one]

private theorem isChain_insert_iff_of_forall_ne {l : List ℕ} {S : Finset ℕ} {a : ℕ}
    (ha : ∀ x ∈ l, x ≠ a) :
    l.IsChain (fun u v ↦ ¬ (u ∈ insert a S ∧ v ∈ insert a S)) ↔
      l.IsChain (fun u v ↦ ¬ (u ∈ S ∧ v ∈ S)) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      have hx : x ≠ a := ha x (by simp)
      have hy : y ≠ a := ha y (by simp)
      have iht := ih fun z hz ↦ ha z (by simp [hz])
      rw [iht]
      simp [hx, hy]

private theorem head_distinctPartsList_eq_max' {k d : ℕ} {p : Nat.Partition k} {t : List ℕ}
    (h : distinctPartsList p = d :: t) (hne : p.parts.toFinset.Nonempty) :
    d = p.parts.toFinset.max' hne := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_max' _ d ?_
    rw [Multiset.mem_toFinset, ← mem_distinctPartsList, h]
    simp
  · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    have hmem : x ∈ distinctPartsList p := mem_distinctPartsList.mpr (Multiset.mem_toFinset.mp hx)
    rw [h] at hmem
    rcases List.mem_cons.mp hmem with rfl | hxt
    · exact le_rfl
    · have hpw : (distinctPartsList p).Pairwise (· > ·) :=
        (sortedGT_distinctPartsList p).pairwise
      rw [h, List.pairwise_cons] at hpw
      exact (hpw.1 x hxt).le

private theorem replicate_count_le {α : Type*} [DecidableEq α] (s : Multiset α) (a : α) :
    Multiset.replicate (s.count a) a ≤ s := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x = a
  · subst hx; simp
  · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx)]
    exact Nat.zero_le _

private theorem count_mul_le_of_partition {n : ℕ} (p : Nat.Partition n) (a : ℕ) :
    p.parts.count a * a ≤ n := by
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (replicate_count_le p.parts a)
  have hsum := congrArg Multiset.sum hu
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
  omega

private def insertBlock (N m n : ℕ) (hmn : m * (N + 1) ≤ n)
    (p' : Nat.Partition (n - m * (N + 1))) : Nat.Partition n where
  parts := Multiset.replicate m (N + 1) + p'.parts
  parts_pos ha := by
    rcases Multiset.mem_add.mp ha with ha | ha
    · rw [Multiset.eq_of_mem_replicate ha]
      exact Nat.succ_pos N
    · exact p'.parts_pos ha
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p'.parts_sum,
      Nat.add_sub_of_le hmn]

private theorem insertBlock_parts_le {N m n : ℕ} {hmn : m * (N + 1) ≤ n}
    {p' : Nat.Partition (n - m * (N + 1))} (hp' : ∀ j ∈ p'.parts, j ≤ N) :
    ∀ j ∈ (insertBlock N m n hmn p').parts, j ≤ N + 1 := by
  intro j hj
  rcases Multiset.mem_add.mp hj with hj | hj
  · rw [Multiset.eq_of_mem_replicate hj]
  · exact (hp' j hj).trans (Nat.le_succ N)

private theorem count_insertBlock {N m n : ℕ} {hmn : m * (N + 1) ≤ n}
    {p' : Nat.Partition (n - m * (N + 1))} (hp' : ∀ j ∈ p'.parts, j ≤ N) :
    (insertBlock N m n hmn p').parts.count (N + 1) = m := by
  have hnot : N + 1 ∉ p'.parts := fun h ↦ by have := hp' (N + 1) h; omega
  simp [insertBlock, Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot]

private theorem toFinset_insertBlock {N m n : ℕ} (hm : 1 ≤ m) {hmn : m * (N + 1) ≤ n}
    (p' : Nat.Partition (n - m * (N + 1))) :
    (insertBlock N m n hmn p').parts.toFinset = insert (N + 1) p'.parts.toFinset := by
  ext a
  simp only [insertBlock, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
    Finset.mem_insert]
  constructor
  · rintro (⟨_, rfl⟩ | ha)
    · exact Or.inl rfl
    · exact Or.inr ha
  · rintro (rfl | ha)
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr ha

private theorem distinctPartsList_insertBlock {N m n : ℕ} (hm : 1 ≤ m) {hmn : m * (N + 1) ≤ n}
    {p' : Nat.Partition (n - m * (N + 1))} (hp' : ∀ j ∈ p'.parts, j ≤ N) :
    distinctPartsList (insertBlock N m n hmn p') = (N + 1) :: distinctPartsList p' := by
  rw [distinctPartsList_def, toFinset_insertBlock hm, Finset.sort_insert]
  · rw [distinctPartsList_def]
  · intro b hb
    exact (hp' b (Multiset.mem_toFinset.mp hb)).trans (Nat.le_succ N)
  · intro hmem
    have := hp' (N + 1) (Multiset.mem_toFinset.mp hmem)
    omega

private theorem terminalState_insertBlock {N m n : ℕ} (hm : 1 ≤ m) {hmn : m * (N + 1) ≤ n}
    {p' : Nat.Partition (n - m * (N + 1))} (hp' : ∀ j ∈ p'.parts, j ≤ N) (S : Finset ℕ) :
    terminalState (insertBlock N m n hmn p') S = if N + 1 ∈ S then 1 else 0 := by
  have hne : (insertBlock N m n hmn p').parts.toFinset.Nonempty :=
    ⟨N + 1, by rw [toFinset_insertBlock hm]; simp⟩
  have hmax : (insertBlock N m n hmn p').parts.toFinset.max' hne = N + 1 := by
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun j hj ↦ ?_
      exact insertBlock_parts_le hp' j (Multiset.mem_toFinset.mp hj)
    · exact Finset.le_max' _ _ (by rw [toFinset_insertBlock hm]; simp)
  rw [terminalState_def, dite_eq_left hne, hmax]

private theorem isBlockSeparated_insertBlock_plain {N m n : ℕ} (hm : 1 ≤ m)
    {hmn : m * (N + 1) ≤ n} {p' : Nat.Partition (n - m * (N + 1))}
    (hp' : ∀ j ∈ p'.parts, j ≤ N) {S' : Finset ℕ}
    (hsep : IsBlockSeparatedOverpartition p' S') :
    IsBlockSeparatedOverpartition (insertBlock N m n hmn p') S' := by
  rw [isBlockSeparatedOverpartition_iff] at hsep ⊢
  have hnot : N + 1 ∉ S' := fun hmem ↦ by
    have := hp' (N + 1) (Multiset.mem_toFinset.mp (hsep.1 hmem))
    omega
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [toFinset_insertBlock hm]
    exact Finset.mem_insert_of_mem (hsep.1 ha)
  · rw [distinctPartsList_insertBlock hm hp']
    cases hlist : distinctPartsList p' with
    | nil => simp
    | cons d t =>
      have htail := hsep.2
      rw [hlist] at htail
      exact List.isChain_cons_cons.mpr ⟨fun ⟨h, _⟩ ↦ hnot h, htail⟩

private theorem isBlockSeparated_insertBlock_overlined {N m n : ℕ} (hm : 1 ≤ m)
    {hmn : m * (N + 1) ≤ n} {p' : Nat.Partition (n - m * (N + 1))}
    (hp' : ∀ j ∈ p'.parts, j ≤ N) {S' : Finset ℕ}
    (hsep : IsBlockSeparatedOverpartition p' S') (hterm : terminalState p' S' = 0) :
    IsBlockSeparatedOverpartition (insertBlock N m n hmn p') (insert (N + 1) S') := by
  rw [isBlockSeparatedOverpartition_iff] at hsep ⊢
  have hne : ∀ x ∈ distinctPartsList p', x ≠ N + 1 := fun x hx ↦ by
    have := hp' x (mem_distinctPartsList.mp hx)
    omega
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [toFinset_insertBlock hm]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hsep.1 ha')
  · rw [distinctPartsList_insertBlock hm hp']
    have htail_eq :
        (distinctPartsList p').IsChain
          (fun a b ↦ ¬ (a ∈ insert (N + 1) S' ∧ b ∈ insert (N + 1) S')) :=
      (isChain_insert_iff_of_forall_ne hne).mpr hsep.2
    cases hlist : distinctPartsList p' with
    | nil => simp
    | cons d t =>
      rw [hlist] at htail_eq
      have hne_p' : p'.parts.toFinset.Nonempty := by
        refine ⟨d, Multiset.mem_toFinset.mpr (mem_distinctPartsList.mp ?_)⟩
        rw [hlist]; simp
      have hdmax := head_distinctPartsList_eq_max' hlist hne_p'
      have hd_not : d ∉ S' := by
        rw [hdmax]
        exact (terminalState_eq_zero_iff.mp hterm) hne_p'
      have hd_ne : d ≠ N + 1 := hne d (by rw [hlist]; simp)
      have hd_not_ins : d ∉ insert (N + 1) S' := by simp [hd_ne, hd_not]
      exact List.isChain_cons_cons.mpr ⟨fun ⟨_, hd⟩ ↦ hd_not_ins hd, htail_eq⟩

private def eraseBlock (N n : ℕ) (p : Nat.Partition n) :
    Nat.Partition (n - p.parts.count (N + 1) * (N + 1)) where
  parts := p.parts - Multiset.replicate (p.parts.count (N + 1)) (N + 1)
  parts_pos ha := p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
  parts_sum := by
    have hle := replicate_count_le p.parts (N + 1)
    have hsum : (p.parts - Multiset.replicate (p.parts.count (N + 1)) (N + 1)).sum +
        (Multiset.replicate (p.parts.count (N + 1)) (N + 1)).sum = p.parts.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel hle]
    rw [Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
    omega

private theorem eraseBlock_parts_le {N n : ℕ} {p : Nat.Partition n}
    (hp : ∀ j ∈ p.parts, j ≤ N + 1) :
    ∀ j ∈ (eraseBlock N n p).parts, j ≤ N := by
  intro j hj
  have hj_le : j ≤ N + 1 := hp j (Multiset.mem_of_le (Multiset.sub_le_self _ _) hj)
  have hnot : N + 1 ∉ (eraseBlock N n p).parts := by
    rw [← Multiset.count_pos]
    simp [eraseBlock]
  have hjne : j ≠ N + 1 := fun heq ↦ hnot (heq ▸ hj)
  omega

private theorem insertBlock_eraseBlock {N n : ℕ} (p : Nat.Partition n) :
    insertBlock N (p.parts.count (N + 1)) n (count_mul_le_of_partition p (N + 1))
      (eraseBlock N n p) = p := by
  ext1
  dsimp [insertBlock, eraseBlock]
  rw [add_comm, Multiset.sub_add_cancel (replicate_count_le p.parts (N + 1))]

private theorem eraseBlock_insertBlock_parts {N m n : ℕ} {hmn : m * (N + 1) ≤ n}
    {p' : Nat.Partition (n - m * (N + 1))} (hp' : ∀ j ∈ p'.parts, j ≤ N) :
    (eraseBlock N n (insertBlock N m n hmn p')).parts = p'.parts := by
  dsimp [eraseBlock]
  rw [count_insertBlock hp']
  dsimp [insertBlock]
  rw [add_comm, Multiset.add_sub_cancel_right]

private theorem isBlockSeparated_eraseBlock {N n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hp : ∀ j ∈ p.parts, j ≤ N + 1) (hmem : N + 1 ∈ p.parts)
    (hsep : IsBlockSeparatedOverpartition p S) :
    IsBlockSeparatedOverpartition (eraseBlock N n p) (S.erase (N + 1)) := by
  set p' := eraseBlock N n p
  have hp' : ∀ j ∈ p'.parts, j ≤ N := eraseBlock_parts_le hp
  have hm : 1 ≤ p.parts.count (N + 1) := Multiset.one_le_count_iff_mem.mpr hmem
  have hpeq : insertBlock N (p.parts.count (N + 1)) n
      (count_mul_le_of_partition p (N + 1)) p' = p := insertBlock_eraseBlock p
  have hlist : distinctPartsList p = (N + 1) :: distinctPartsList p' := by
    conv_lhs => rw [← hpeq]
    exact distinctPartsList_insertBlock hm hp'
  rw [isBlockSeparatedOverpartition_iff] at hsep ⊢
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [Finset.mem_erase] at ha
    have hap : a ∈ p.parts.toFinset := hsep.1 ha.2
    rw [← hpeq, toFinset_insertBlock hm, Finset.mem_insert] at hap
    exact hap.resolve_left ha.1
  · have hchain := hsep.2
    rw [hlist] at hchain
    have htail : (distinctPartsList p').IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S)) :=
      match hdp : distinctPartsList p' with
      | [] => by simp
      | d :: t => by
        rw [hdp] at hchain
        exact (List.isChain_cons_cons.mp hchain).2
    have hne : ∀ x ∈ distinctPartsList p', x ≠ N + 1 := fun x hx ↦ by
      have := hp' x (mem_distinctPartsList.mp hx)
      omega
    by_cases hs : N + 1 ∈ S
    · rw [← Finset.insert_erase hs] at htail
      exact (isChain_insert_iff_of_forall_ne hne).mp htail
    · rwa [Finset.erase_eq_of_notMem hs]

private theorem terminalState_eraseBlock_eq_zero {N n : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hp : ∀ j ∈ p.parts, j ≤ N + 1) (hmem : N + 1 ∈ p.parts)
    (hsep : IsBlockSeparatedOverpartition p S) (hS : N + 1 ∈ S) :
    terminalState (eraseBlock N n p) (S.erase (N + 1)) = 0 := by
  rw [terminalState_eq_zero_iff]
  intro hne hm
  set p' := eraseBlock N n p
  have hp' : ∀ j ∈ p'.parts, j ≤ N := eraseBlock_parts_le hp
  have hmem_m : 1 ≤ p.parts.count (N + 1) := Multiset.one_le_count_iff_mem.mpr hmem
  have hpeq : insertBlock N (p.parts.count (N + 1)) n
      (count_mul_le_of_partition p (N + 1)) p' = p := insertBlock_eraseBlock p
  have hlist : distinctPartsList p = (N + 1) :: distinctPartsList p' := by
    conv_lhs => rw [← hpeq]
    exact distinctPartsList_insertBlock hmem_m hp'
  have hhead : ∃ d t, distinctPartsList p' = d :: t := by
    have hne_l : distinctPartsList p' ≠ [] := by
      obtain ⟨a, ha⟩ := hne
      intro heq
      have := mem_distinctPartsList.mpr (Multiset.mem_toFinset.mp ha)
      rw [heq] at this
      simp at this
    cases hdp : distinctPartsList p' with
    | nil => exact absurd hdp hne_l
    | cons d t => exact ⟨d, t, rfl⟩
  rcases hhead with ⟨d, t, hdp⟩
  have hdmax := head_distinctPartsList_eq_max' hdp hne
  have hchain := (isBlockSeparatedOverpartition_iff.mp hsep).2
  rw [hlist, hdp, List.isChain_cons_cons] at hchain
  rw [Finset.mem_erase, ← hdmax] at hm
  exact hchain.1 ⟨hS, hm.2⟩

private theorem sigma_partition_ext {N n : ℕ}
    {P : ∀ m : Finset.Icc 1 (n / (N + 1)),
      (Nat.Partition (n - m.1 * (N + 1)) × Finset ℕ) → Prop}
    {x y : Σ m : Finset.Icc 1 (n / (N + 1)),
      {z : Nat.Partition (n - m.1 * (N + 1)) × Finset ℕ // P m z}}
    (h1 : x.1 = y.1)
    (h2 : x.2.1.1.parts = y.2.1.1.parts)
    (h3 : x.2.1.2 = y.2.1.2) : x = y := by
  obtain ⟨m₁, ⟨⟨p₁, S₁⟩, hp₁⟩⟩ := x
  obtain ⟨m₂, ⟨⟨p₂, S₂⟩, hp₂⟩⟩ := y
  dsimp at h1 h2 h3
  subst h1
  subst h3
  have hp : p₁ = p₂ := Nat.Partition.ext h2
  subst hp
  rfl

private theorem blockSeparatedLe_succ_filter_notMem (N n : ℕ) (b : Fin 2) :
    ((blockSeparatedLe (N + 1) n).filter fun x ↦
        terminalState x.1 x.2 = b ∧ N + 1 ∉ x.1.parts) =
      (blockSeparatedLe N n).filter fun x ↦ terminalState x.1 x.2 = b := by
  ext x
  simp only [Finset.mem_filter, mem_blockSeparatedLe]
  constructor
  · rintro ⟨⟨hsep, hle⟩, hterm, hnot⟩
    refine ⟨⟨hsep, fun j hj ↦ ?_⟩, hterm⟩
    have h1 := hle j hj
    have h2 : j ≠ N + 1 := fun heq ↦ hnot (heq ▸ hj)
    omega
  · rintro ⟨⟨hsep, hle⟩, hterm⟩
    refine ⟨⟨hsep, fun j hj ↦ (hle j hj).trans (Nat.le_succ N)⟩, hterm, fun hmem ↦ ?_⟩
    have := hle (N + 1) hmem
    omega

private theorem max'_eq_of_mem_of_le {n a : ℕ} {p : Nat.Partition n}
    (hmem : a ∈ p.parts) (hle : ∀ j ∈ p.parts, j ≤ a)
    (hne : p.parts.toFinset.Nonempty := ⟨a, Multiset.mem_toFinset.mpr hmem⟩) :
    p.parts.toFinset.max' hne = a :=
  le_antisymm (Finset.max'_le _ _ _ fun j hj ↦ hle j (Multiset.mem_toFinset.mp hj))
    (Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hmem))

private theorem mem_of_terminalState_one {n a : ℕ} {p : Nat.Partition n} {S : Finset ℕ}
    (hmem : a ∈ p.parts) (hle : ∀ j ∈ p.parts, j ≤ a) (hterm : terminalState p S = 1) :
    a ∈ S := by
  obtain ⟨hne, hmax_mem⟩ := terminalState_eq_one_iff.mp hterm
  rwa [max'_eq_of_mem_of_le hmem hle hne] at hmax_mem

private def blockSeparatedSuccPlainEquiv (N n : ℕ) :
    {x // x ∈ (blockSeparatedLe (N + 1) n).filter fun x ↦
        terminalState x.1 x.2 = 0 ∧ N + 1 ∈ x.1.parts} ≃
      Σ m : Finset.Icc 1 (n / (N + 1)),
        {y // y ∈ blockSeparatedLe N (n - m.1 * (N + 1))} where
  toFun x :=
    have hx := Finset.mem_filter.mp x.2
    have hmem : N + 1 ∈ x.1.1.parts := hx.2.2
    have hle : ∀ j ∈ x.1.1.parts, j ≤ N + 1 := (mem_blockSeparatedLe.mp hx.1).2
    have hsep := (mem_blockSeparatedLe.mp hx.1).1
    let m := x.1.1.parts.count (N + 1)
    have hm1 : 1 ≤ m := Multiset.one_le_count_iff_mem.mpr hmem
    have hmn : m * (N + 1) ≤ n := count_mul_le_of_partition x.1.1 (N + 1)
    have hm_div : m ≤ n / (N + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mpr hmn
    let p' := eraseBlock N n x.1.1
    have hp' : ∀ j ∈ p'.parts, j ≤ N := eraseBlock_parts_le hle
    have hnotS : N + 1 ∉ x.1.2 := by
      have hne : x.1.1.parts.toFinset.Nonempty := ⟨N + 1, Multiset.mem_toFinset.mpr hmem⟩
      have hnot_max := (terminalState_eq_zero_iff.mp hx.2.1) hne
      rwa [max'_eq_of_mem_of_le hmem hle hne] at hnot_max
    have hsep' : IsBlockSeparatedOverpartition p' x.1.2 := by
      have := isBlockSeparated_eraseBlock hle hmem hsep
      rwa [Finset.erase_eq_of_notMem hnotS] at this
    ⟨⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_div⟩⟩,
      ⟨(p', x.1.2), mem_blockSeparatedLe.mpr ⟨hsep', hp'⟩⟩⟩
  invFun y :=
    have hm := Finset.mem_Icc.mp y.1.2
    have hmn : y.1.1 * (N + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp hm.2
    have hy := mem_blockSeparatedLe.mp y.2.2
    let p := insertBlock N y.1.1 n hmn y.2.1.1
    have hnotS : N + 1 ∉ y.2.1.2 := fun hmem ↦ by
      have := hy.2 (N + 1) (Multiset.mem_toFinset.mp (hy.1.isOverpartition hmem))
      omega
    have hterm : terminalState p y.2.1.2 = 0 := by
      rw [terminalState_insertBlock hm.1 hy.2, ite_eq_right hnotS]
    ⟨(p, y.2.1.2), Finset.mem_filter.mpr
      ⟨mem_blockSeparatedLe.mpr
        ⟨isBlockSeparated_insertBlock_plain hm.1 (hmn := hmn) hy.2 hy.1,
          insertBlock_parts_le (hmn := hmn) hy.2⟩,
        hterm, Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))⟩⟩
  left_inv x := by
    dsimp only
    apply Subtype.ext
    apply Prod.ext
    · exact insertBlock_eraseBlock x.1.1
    · rfl
  right_inv y := by
    have hy := mem_blockSeparatedLe.mp y.2.2
    have hm := Finset.mem_Icc.mp y.1.2
    have hmn : y.1.1 * (N + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp hm.2
    have hcnt : (insertBlock N y.1.1 n hmn y.2.1.1).parts.count (N + 1) = y.1.1 :=
      count_insertBlock hy.2
    dsimp only
    apply sigma_partition_ext
    · exact Subtype.ext hcnt
    · exact eraseBlock_insertBlock_parts hy.2
    · rfl

private def blockSeparatedSuccOverlinedEquiv (N n : ℕ) :
    {x // x ∈ (blockSeparatedLe (N + 1) n).filter fun x ↦
        terminalState x.1 x.2 = 1 ∧ N + 1 ∈ x.1.parts} ≃
      Σ m : Finset.Icc 1 (n / (N + 1)),
        {y // y ∈ (blockSeparatedLe N (n - m.1 * (N + 1))).filter fun y ↦
            terminalState y.1 y.2 = 0} where
  toFun x :=
    have hx := Finset.mem_filter.mp x.2
    have hmem : N + 1 ∈ x.1.1.parts := hx.2.2
    have hle : ∀ j ∈ x.1.1.parts, j ≤ N + 1 := (mem_blockSeparatedLe.mp hx.1).2
    have hsep := (mem_blockSeparatedLe.mp hx.1).1
    let m := x.1.1.parts.count (N + 1)
    have hm1 : 1 ≤ m := Multiset.one_le_count_iff_mem.mpr hmem
    have hmn : m * (N + 1) ≤ n := count_mul_le_of_partition x.1.1 (N + 1)
    have hm_div : m ≤ n / (N + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mpr hmn
    let p' := eraseBlock N n x.1.1
    have hp' : ∀ j ∈ p'.parts, j ≤ N := eraseBlock_parts_le hle
    have hS : N + 1 ∈ x.1.2 := mem_of_terminalState_one hmem hle hx.2.1
    have hsep' := isBlockSeparated_eraseBlock hle hmem hsep
    have hterm' := terminalState_eraseBlock_eq_zero hle hmem hsep hS
    ⟨⟨m, Finset.mem_Icc.mpr ⟨hm1, hm_div⟩⟩,
      ⟨(p', x.1.2.erase (N + 1)), Finset.mem_filter.mpr
        ⟨mem_blockSeparatedLe.mpr ⟨hsep', hp'⟩, hterm'⟩⟩⟩
  invFun y :=
    have hm := Finset.mem_Icc.mp y.1.2
    have hmn : y.1.1 * (N + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp hm.2
    have hyf := Finset.mem_filter.mp y.2.2
    have hy := mem_blockSeparatedLe.mp hyf.1
    let p := insertBlock N y.1.1 n hmn y.2.1.1
    have hterm : terminalState p (insert (N + 1) y.2.1.2) = 1 := by
      rw [terminalState_insertBlock hm.1 hy.2, ite_eq_left (Finset.mem_insert_self _ _)]
    ⟨(p, insert (N + 1) y.2.1.2), Finset.mem_filter.mpr
      ⟨mem_blockSeparatedLe.mpr
        ⟨isBlockSeparated_insertBlock_overlined hm.1 (hmn := hmn) hy.2 hy.1 hyf.2,
          insertBlock_parts_le (hmn := hmn) hy.2⟩,
        hterm, Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))⟩⟩
  left_inv x := by
    have hx := Finset.mem_filter.mp x.2
    have hS : N + 1 ∈ x.1.2 :=
      mem_of_terminalState_one hx.2.2 (mem_blockSeparatedLe.mp hx.1).2 hx.2.1
    dsimp only
    apply Subtype.ext
    apply Prod.ext
    · exact insertBlock_eraseBlock x.1.1
    · exact Finset.insert_erase hS
  right_inv y := by
    have hyf := Finset.mem_filter.mp y.2.2
    have hy := mem_blockSeparatedLe.mp hyf.1
    have hm := Finset.mem_Icc.mp y.1.2
    have hmn : y.1.1 * (N + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp hm.2
    have hcnt : (insertBlock N y.1.1 n hmn y.2.1.1).parts.count (N + 1) = y.1.1 :=
      count_insertBlock hy.2
    have hnotS : N + 1 ∉ y.2.1.2 := fun hmem ↦ by
      have := hy.2 (N + 1) (Multiset.mem_toFinset.mp (hy.1.isOverpartition hmem))
      omega
    dsimp only
    apply sigma_partition_ext
    · exact Subtype.ext hcnt
    · exact eraseBlock_insertBlock_parts hy.2
    · exact Finset.erase_insert hnotS

private theorem card_filter_blockSeparatedLe_succ_zero (N n : ℕ) :
    ((blockSeparatedLe (N + 1) n).filter fun x ↦ terminalState x.1 x.2 = 0).card =
      ((blockSeparatedLe N n).filter fun x ↦ terminalState x.1 x.2 = 0).card +
        ∑ m ∈ Finset.Icc 1 (n / (N + 1)), (blockSeparatedLe N (n - m * (N + 1))).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (blockSeparatedLe (N + 1) n).filter fun x ↦ terminalState x.1 x.2 = 0)
    (p := fun x ↦ N + 1 ∉ x.1.parts)
  simp only [Finset.filter_filter, not_not] at hsplit
  rw [← hsplit, blockSeparatedLe_succ_filter_notMem]
  congr 1
  rw [← Fintype.card_coe, Fintype.card_congr (blockSeparatedSuccPlainEquiv N n),
    Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.sum_coe_sort (Finset.Icc 1 (n / (N + 1)))
    (fun m ↦ (blockSeparatedLe N (n - m * (N + 1))).card)]

private theorem card_filter_blockSeparatedLe_succ_one (N n : ℕ) :
    ((blockSeparatedLe (N + 1) n).filter fun x ↦ terminalState x.1 x.2 = 1).card =
      ((blockSeparatedLe N n).filter fun x ↦ terminalState x.1 x.2 = 1).card +
        ∑ m ∈ Finset.Icc 1 (n / (N + 1)),
          ((blockSeparatedLe N (n - m * (N + 1))).filter
            fun x ↦ terminalState x.1 x.2 = 0).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (blockSeparatedLe (N + 1) n).filter fun x ↦ terminalState x.1 x.2 = 1)
    (p := fun x ↦ N + 1 ∉ x.1.parts)
  simp only [Finset.filter_filter, not_not] at hsplit
  rw [← hsplit, blockSeparatedLe_succ_filter_notMem]
  congr 1
  rw [← Fintype.card_coe, Fintype.card_congr (blockSeparatedSuccOverlinedEquiv N n),
    Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [Finset.sum_coe_sort (Finset.Icc 1 (n / (N + 1)))
    (fun m ↦ ((blockSeparatedLe N (n - m * (N + 1))).filter
      fun x ↦ terminalState x.1 x.2 = 0).card)]

private theorem card_filter_zero_add_one (N k : ℕ) :
    ((blockSeparatedLe N k).filter fun x ↦ terminalState x.1 x.2 = 0).card +
      ((blockSeparatedLe N k).filter fun x ↦ terminalState x.1 x.2 = 1).card =
      (blockSeparatedLe N k).card := by
  have hne : ((blockSeparatedLe N k).filter fun x ↦ terminalState x.1 x.2 = 1) =
      (blockSeparatedLe N k).filter fun x ↦ ¬ terminalState x.1 x.2 = 0 := by
    refine Finset.filter_congr fun x _ ↦ ?_
    have hfin : ∀ t : Fin 2, t = 1 ↔ ¬ t = 0 := by decide
    exact hfin _
  rw [hne, Finset.card_filter_add_card_filter_not]

/-- **Inductive automaton counting theorem** (Proposition `prop:transition` / proof of
Theorem `thm:matrix-detailed`): the `n`-th coefficient of entry `b` of `(1, 0) M_1 ⋯ M_N`
counts block-separated overpartitions of `n` with parts `≤ N` ending in state `b`. -/
theorem coeff_vecMul_transferProd_apply (R : Type*) [Semiring R] (N n : ℕ) (b : Fin 2) :
    ((initialStateVec R ᵥ* transferProd R N) b).coeff n =
      (((blockSeparatedLe N n).filter fun x ↦ terminalState x.1 x.2 = b).card : R) := by
  induction N generalizing n b with
  | zero =>
    rw [transferProd_zero, Matrix.vecMul_one]
    fin_cases b <;> dsimp
    · rw [initialStateVec_zero, PowerSeries.coeff_one]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hcard : ((blockSeparatedLe 0 0).filter
            fun x ↦ terminalState x.1 x.2 = 0).card = 1 := by
          have heq : (blockSeparatedLe 0 0).filter (fun x ↦ terminalState x.1 x.2 = 0) =
              {(default, ∅)} := by
            ext ⟨p, S⟩
            simp only [Finset.mem_filter, mem_blockSeparatedLe, Finset.mem_singleton,
              Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hsep, _⟩, _⟩
              refine ⟨Subsingleton.elim p default, Finset.eq_empty_of_forall_notMem fun a ha ↦ ?_⟩
              have hap := Multiset.mem_toFinset.mp (hsep.isOverpartition ha)
              simp at hap
            · rintro ⟨rfl, rfl⟩
              exact ⟨⟨isBlockSeparatedOverpartition_empty default, fun j hj ↦ by simp at hj⟩,
                terminalState_zero_left default ∅⟩
          rw [heq, Finset.card_singleton]
        rw [hcard, Nat.cast_one]
        simp
      · have hempty : (blockSeparatedLe 0 n).filter (fun x ↦ terminalState x.1 x.2 = 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨p, S⟩ hx
          simp only [Finset.mem_filter, mem_blockSeparatedLe] at hx
          have hzero : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun j hj ↦ by
            have := hx.1.2 j hj
            have := p.parts_pos hj
            omega
          have hsum := p.parts_sum
          rw [hzero, Multiset.sum_zero] at hsum
          omega
        simp [hn.ne', hempty]
    · rw [initialStateVec_one, map_zero]
      have hempty : (blockSeparatedLe 0 n).filter (fun x ↦ terminalState x.1 x.2 = 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨p, S⟩ hx
        simp only [Finset.mem_filter, mem_blockSeparatedLe] at hx
        have hzero : p.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun j hj ↦ by
          have := hx.1.2 j hj
          have := p.parts_pos hj
          omega
        have hne : p.parts.toFinset.Nonempty := (terminalState_eq_one_iff.mp hx.2).1
        obtain ⟨a, ha⟩ := hne
        rw [hzero] at ha
        simp at ha
      simp [hempty]
  | succ N ih =>
    rw [transferProd_succ, ← Matrix.vecMul_vecMul]
    set v := initialStateVec R ᵥ* transferProd R N
    fin_cases b <;> dsimp
    · have h0 : (v ᵥ* transferMatrix R (N + 1)) 0 =
          v 0 + (v 0 + v 1) * blockGenSeries R (N + 1) := by
        rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, transferMatrix_zero_zero,
          transferMatrix_one_zero, mul_add, mul_one, add_mul, add_assoc]
      rw [h0, map_add, coeff_mul_blockGenSeries _ (Nat.succ_pos N) n, ih n 0]
      simp only [map_add, ih]
      have hcard := card_filter_blockSeparatedLe_succ_zero N n
      rw [hcard, Nat.cast_add, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Nat.cast_add, card_filter_zero_add_one]
    · have h1 : (v ᵥ* transferMatrix R (N + 1)) 1 =
          v 1 + v 0 * blockGenSeries R (N + 1) := by
        rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, transferMatrix_zero_one,
          transferMatrix_one_one, mul_one, add_comm]
      rw [h1, map_add, coeff_mul_blockGenSeries _ (Nat.succ_pos N) n, ih n 1]
      simp only [ih]
      have hcard := card_filter_blockSeparatedLe_succ_one N n
      rw [hcard, Nat.cast_add, Nat.cast_sum]

/-- Summing over both terminal states yields the count of block-separated overpartitions of `n`
with parts at most `N`. -/
theorem coeff_vecMul_transferProd_dot_finalStateVec (R : Type*) [Semiring R] (N n : ℕ) :
    ((initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R).coeff n =
      ((blockSeparatedLe N n).card : R) := by
  rw [dot_finalStateVec, map_add, coeff_vecMul_transferProd_apply,
    coeff_vecMul_transferProd_apply, ← Nat.cast_add, card_filter_zero_add_one]

/-- Stabilization of the finite transfer product at degree `n ≤ N`: the `n`-th coefficient
equals `b(n) = (blockSeparatedSeries R).coeff n`. -/
theorem coeff_vecMul_transferProd_dot_finalStateVec_of_le (R : Type*) [Semiring R]
    {N n : ℕ} (hn : n ≤ N) :
    ((initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R).coeff n =
      (blockSeparatedSeries R).coeff n := by
  rw [coeff_vecMul_transferProd_dot_finalStateVec, blockSeparatedLe_eq_of_le hn,
    ← blockSeparatedCount_def, coeff_blockSeparatedSeries]

/-! ### Coefficient Stabilization and Theorem `thm:matrix-detailed` -/

/-- One-step coefficient stabilization for `transferProd R N`: multiplying by `M_{N+1}(q)` does
not alter coefficients of degree `d ≤ N`. -/
theorem coeff_transferProd_succ_of_le (R : Type*) [Semiring R] {d N : ℕ} (hd : d ≤ N)
    (a b : Fin 2) :
    (transferProd R (N + 1) a b).coeff d = (transferProd R N a b).coeff d := by
  have hlt : (d : ℕ∞) < (blockGenSeries R (N + 1)).order :=
    (Nat.cast_lt.mpr (Nat.lt_succ_of_le hd)).trans_le (le_order_blockGenSeries (R := R) (N + 1))
  rw [transferProd_succ, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases b <;> dsimp
  · rw [transferMatrix_zero_zero, transferMatrix_one_zero]
    have hmul : transferProd R N a 0 * (1 + blockGenSeries R (N + 1)) +
        transferProd R N a 1 * blockGenSeries R (N + 1) =
        transferProd R N a 0 +
          (transferProd R N a 0 + transferProd R N a 1) * blockGenSeries R (N + 1) := by
      rw [mul_add, mul_one, add_mul, add_assoc]
    rw [hmul, map_add, PowerSeries.coeff_mul_of_lt_order hlt, add_zero]
  · rw [transferMatrix_zero_one, transferMatrix_one_one, mul_one, map_add,
      PowerSeries.coeff_mul_of_lt_order hlt, zero_add]

/-- Stabilization of `transferProd R N`: for all `N ≥ d`, the `d`-th coefficient of each entry
matches its value at `N = d`. -/
theorem coeff_transferProd_eq_of_le (R : Type*) [Semiring R] {d N : ℕ} (hd : d ≤ N)
    (a b : Fin 2) :
    (transferProd R N a b).coeff d = (transferProd R d a b).coeff d := by
  induction N, hd using Nat.le_induction with
  | base => rfl
  | succ N hle ih => rw [coeff_transferProd_succ_of_le R hle, ih]

/-- Infinite ordered transfer-matrix product `\prod_{j \ge 1} M_j(q)` defined entrywise by the
stabilized coefficients of `transferProd R d`. -/
noncomputable def transferMatrixInfiniteProd (R : Type*) [Semiring R] :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  Matrix.of fun a b ↦ PowerSeries.mk fun d ↦ (transferProd R d a b).coeff d

theorem transferMatrixInfiniteProd_def (R : Type*) [Semiring R] :
    transferMatrixInfiniteProd R =
      Matrix.of fun a b ↦ PowerSeries.mk fun d ↦ (transferProd R d a b).coeff d := by
  unfold transferMatrixInfiniteProd; rfl

@[simp, grind =]
theorem coeff_transferMatrixInfiniteProd (R : Type*) [Semiring R] (a b : Fin 2) (d : ℕ) :
    (transferMatrixInfiniteProd R a b).coeff d = (transferProd R d a b).coeff d := by
  rw [transferMatrixInfiniteProd_def, Matrix.of_apply, PowerSeries.coeff_mk]

/-- Stabilization equality for `transferMatrixInfiniteProd R`: for all `d ≤ N`, the `d`-th
coefficient of each entry agrees with `transferProd R N`. -/
theorem coeff_transferMatrixInfiniteProd_eq_of_le (R : Type*) [Semiring R]
    {d N : ℕ} (hd : d ≤ N) (a b : Fin 2) :
    (transferMatrixInfiniteProd R a b).coeff d = (transferProd R N a b).coeff d := by
  rw [coeff_transferMatrixInfiniteProd, coeff_transferProd_eq_of_le R hd]

/-- Entrywise convergence of `transferProd R N` to `transferMatrixInfiniteProd R` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_transferProd_apply (R : Type*) [Semiring R] [TopologicalSpace R]
    (a b : Fin 2) :
    Filter.Tendsto (fun N ↦ transferProd R N a b) Filter.atTop
      (nhds (transferMatrixInfiniteProd R a b)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := d) fun N hN ↦ ?_
  exact (coeff_transferMatrixInfiniteProd_eq_of_le R hN a b).symm

/-- Convergence of the partial transfer-matrix products `M_1 ⋯ M_N` to
`transferMatrixInfiniteProd R` in the entrywise `PowerSeries.WithPiTopology`. -/
theorem tendsto_transferProd (R : Type*) [Semiring R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ transferProd R N) Filter.atTop
      (nhds (transferMatrixInfiniteProd R)) :=
  tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ tendsto_transferProd_apply R a b

/-- Limit form of the convergence of `transferProd R N` to `transferMatrixInfiniteProd R`
over a Hausdorff semiring `R`. -/
theorem limUnder_transferProd (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    Filter.limUnder Filter.atTop (fun N ↦ transferProd R N) = transferMatrixInfiniteProd R :=
  (tendsto_transferProd R).limUnder_eq

/-- **Theorem `thm:matrix-detailed`** (algebraic infinite matrix product form):
`(1, 0) (\prod_{j \ge 1} M_j(q)) (1, 1)^T = \mathcal{F}(q)`. -/
theorem blockSeparatedSeries_eq_transferMatrixInfiniteProd (R : Type*) [Semiring R] :
    (initialStateVec R ᵥ* transferMatrixInfiniteProd R) ⬝ᵥ finalStateVec R =
      blockSeparatedSeries R := by
  ext n
  rw [dot_finalStateVec, initialStateVec_vecMul, initialStateVec_vecMul, map_add,
    coeff_transferMatrixInfiniteProd, coeff_transferMatrixInfiniteProd,
    ← initialStateVec_vecMul (transferProd R n) 0, ← initialStateVec_vecMul (transferProd R n) 1,
    ← map_add, ← dot_finalStateVec,
    coeff_vecMul_transferProd_dot_finalStateVec_of_le R le_rfl]

/-- **Theorem `thm:matrix-detailed`** (`Filter.limUnder` infinite matrix product form):
`(1, 0) (lim_{N → ∞} M_1(q) ⋯ M_N(q)) (1, 1)^T = \mathcal{F}(q)`. -/
theorem blockSeparatedSeries_eq_limUnder_transferProd
    (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    (initialStateVec R ᵥ* Filter.limUnder Filter.atTop (fun N ↦ transferProd R N)) ⬝ᵥ
      finalStateVec R = blockSeparatedSeries R := by
  rw [limUnder_transferProd, blockSeparatedSeries_eq_transferMatrixInfiniteProd]

/-- **Theorem `thm:matrix-detailed`** (`PowerSeries.WithPiTopology` convergence form):
the finite transfer-matrix contractions `(1, 0) M_1 ⋯ M_N (1, 1)^T` converge to
`blockSeparatedSeries R`. -/
theorem tendsto_vecMul_transferProd (R : Type*) [Semiring R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ (initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R)
      Filter.atTop (nhds (blockSeparatedSeries R)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  exact tendsto_atTop_of_eventually_const (i₀ := d) fun N hN ↦
    coeff_vecMul_transferProd_dot_finalStateVec_of_le R hN

/-! ### Normalized Euler Factorization (Theorem 3, `thm:euler-factorization`) -/

/-- Row-vector normalization relation `(1 - q^j) • (V M_j(q)) = V \widehat{M}_j(q)` for
`j ≥ 1`. -/
theorem one_sub_pow_smul_vecMul_transferMatrix (R : Type*) [CommRing R]
    (V : Fin 2 → R⟦X⟧) {j : ℕ} (hj : 0 < j) :
    (1 - X ^ j : R⟦X⟧) • (V ᵥ* transferMatrix R j) = V ᵥ* normalizedTransferMatrix R j := by
  rw [← Matrix.vecMul_smul, one_sub_pow_smul_transferMatrix R hj]

/-- Ordered product `\widehat{M}_1(q) ⋯ \widehat{M}_N(q)` of the normalized transfer
matrices. -/
noncomputable def normalizedProd (R : Type*) [CommRing R] (N : ℕ) :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  ((List.range N).map (fun j ↦ normalizedTransferMatrix R (j + 1))).prod

theorem normalizedProd_def (R : Type*) [CommRing R] (N : ℕ) :
    normalizedProd R N =
      ((List.range N).map (fun j ↦ normalizedTransferMatrix R (j + 1))).prod := by
  unfold normalizedProd; rfl

@[simp]
theorem normalizedProd_zero (R : Type*) [CommRing R] :
    normalizedProd R 0 = 1 := by
  rw [normalizedProd_def, List.range_zero, List.map_nil, List.prod_nil]

theorem normalizedProd_succ (R : Type*) [CommRing R] (N : ℕ) :
    normalizedProd R (N + 1) = normalizedProd R N * normalizedTransferMatrix R (N + 1) := by
  rw [normalizedProd_def, List.range_succ, List.map_append, List.map_singleton, List.prod_append,
    List.prod_singleton, normalizedProd_def]

/-- Finite Euler prefix product `\prod_{j=1}^{N} (1 - q^j)`. -/
noncomputable def eulerPrefixProd (R : Type*) [CommRing R] (N : ℕ) : R⟦X⟧ :=
  ∏ j ∈ Finset.range N, (1 - X ^ (j + 1))

theorem eulerPrefixProd_def (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R N = ∏ j ∈ Finset.range N, (1 - X ^ (j + 1)) := by
  unfold eulerPrefixProd; rfl

@[simp]
theorem eulerPrefixProd_zero (R : Type*) [CommRing R] :
    eulerPrefixProd R 0 = 1 := by
  rw [eulerPrefixProd_def, Finset.range_zero, Finset.prod_empty]

theorem eulerPrefixProd_succ (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R (N + 1) = eulerPrefixProd R N * (1 - X ^ (N + 1)) := by
  rw [eulerPrefixProd_def, Finset.prod_range_succ, eulerPrefixProd_def]

/-- Convergence of the finite Euler prefix products `\prod_{j=1}^N (1 - q^j)` to
`PowerSeries.pentagonalSeries R` in `PowerSeries.WithPiTopology`. -/
theorem tendsto_eulerPrefixProd (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ eulerPrefixProd R N) Filter.atTop
      (nhds (PowerSeries.pentagonalSeries R)) := by
  have hc := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).comp Filter.tendsto_finset_range
  simpa only [eulerPrefixProd_def, Function.comp_def] using hc

/-- Normalization identity `(\prod_{j=1}^N (1 - q^j)) • M_1 ⋯ M_N = \widehat{M}_1 ⋯ \widehat{M}_N`.
-/
theorem eulerPrefixProd_smul_transferProd (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R N • transferProd R N = normalizedProd R N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [eulerPrefixProd_succ, transferProd_succ, mul_smul, smul_comm, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ih, one_sub_pow_smul_transferMatrix R (Nat.succ_pos N),
      normalizedProd_succ]

/-- The normalized recurrence sequence `normalizedSeq R N` equals the first row
`((1, 0) \widehat{M}_1 ⋯ \widehat{M}_N)` of `normalizedProd R N`. -/
theorem normalizedSeq_eq_normalizedProd (R : Type*) [CommRing R] (N : ℕ) :
    normalizedSeq R N = (normalizedProd R N 0 0, normalizedProd R N 0 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [normalizedSeq_succ, normalizedProd_succ, ih]
    refine Prod.ext ?_ ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_two, normalizedTransferMatrix_zero_zero,
        normalizedTransferMatrix_one_zero, mul_one, mul_comm]
    · dsimp
      rw [Matrix.mul_apply, Fin.sum_univ_two, normalizedTransferMatrix_zero_one,
        normalizedTransferMatrix_one_one, mul_comm (normalizedProd R N 0 0),
        mul_comm (normalizedProd R N 0 1)]

/-- Finite-prefix Euler relation: multiplying the finite transfer-matrix contraction by
`eulerPrefixProd R N` equals `\widehat{F}_0^{(N)} + \widehat{F}_1^{(N)}`. -/
theorem eulerPrefixProd_mul_vecMul_transferProd (R : Type*) [CommRing R] (N : ℕ) :
    eulerPrefixProd R N * ((initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R) =
      (normalizedSeq R N).1 + (normalizedSeq R N).2 := by
  rw [dot_finalStateVec, initialStateVec_vecMul, initialStateVec_vecMul, mul_add]
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R⟦X⟧ ↦ M 0 0)
    (eulerPrefixProd_smul_transferProd R N)
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R⟦X⟧ ↦ M 0 1)
    (eulerPrefixProd_smul_transferProd R N)
  have hpair := normalizedSeq_eq_normalizedProd R N
  have hf0 : (normalizedSeq R N).1 = normalizedProd R N 0 0 := congrArg Prod.fst hpair
  have hf1 : (normalizedSeq R N).2 = normalizedProd R N 0 1 := congrArg Prod.snd hpair
  simp only [Matrix.smul_apply, smul_eq_mul] at h0 h1
  rw [h0, h1, hf0, hf1]

/-- One-step coefficient stabilization for `normalizedProd R N`: multiplying by
`\widehat{M}_{N+1}(q)` does not alter coefficients of degree `d ≤ N`. -/
theorem coeff_normalizedProd_succ_of_le (R : Type*) [CommRing R] {d N : ℕ} (hd : d ≤ N)
    (a b : Fin 2) :
    (normalizedProd R (N + 1) a b).coeff d = (normalizedProd R N a b).coeff d := by
  have hnot : ¬ (N + 1 ≤ d) := by omega
  rw [normalizedProd_succ, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases b <;> dsimp
  · rw [normalizedTransferMatrix_zero_zero, normalizedTransferMatrix_one_zero, mul_one, map_add,
      PowerSeries.coeff_mul_X_pow', ite_eq_right hnot, add_zero]
  · rw [normalizedTransferMatrix_zero_one, normalizedTransferMatrix_one_one]
    have hmul : normalizedProd R N a 0 * X ^ (N + 1) +
        normalizedProd R N a 1 * (1 - X ^ (N + 1)) =
        normalizedProd R N a 1 +
          (normalizedProd R N a 0 - normalizedProd R N a 1) * X ^ (N + 1) := by ring
    rw [hmul, map_add, PowerSeries.coeff_mul_X_pow', ite_eq_right hnot, add_zero]

/-- Stabilization of `normalizedProd R N`: for all `N ≥ d`, the `d`-th coefficient of each entry
matches its value at `N = d`. -/
theorem coeff_normalizedProd_eq_of_le (R : Type*) [CommRing R] {d N : ℕ} (hd : d ≤ N)
    (a b : Fin 2) :
    (normalizedProd R N a b).coeff d = (normalizedProd R d a b).coeff d := by
  induction N, hd using Nat.le_induction with
  | base => rfl
  | succ N hle ih => rw [coeff_normalizedProd_succ_of_le R hle, ih]

/-- Infinite ordered normalized transfer-matrix product `\prod_{j \ge 1} \widehat{M}_j(q)`
defined entrywise by the stabilized coefficients of `normalizedProd R d`. -/
noncomputable def normalizedMatrixInfiniteProd (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  Matrix.of fun a b ↦ PowerSeries.mk fun d ↦ (normalizedProd R d a b).coeff d

theorem normalizedMatrixInfiniteProd_def (R : Type*) [CommRing R] :
    normalizedMatrixInfiniteProd R =
      Matrix.of fun a b ↦ PowerSeries.mk fun d ↦ (normalizedProd R d a b).coeff d := by
  unfold normalizedMatrixInfiniteProd; rfl

@[simp, grind =]
theorem coeff_normalizedMatrixInfiniteProd (R : Type*) [CommRing R] (a b : Fin 2) (d : ℕ) :
    (normalizedMatrixInfiniteProd R a b).coeff d = (normalizedProd R d a b).coeff d := by
  rw [normalizedMatrixInfiniteProd_def, Matrix.of_apply, PowerSeries.coeff_mk]

/-- Convergence of the finite normalized transfer-matrix products `\widehat{M}_1 ⋯ \widehat{M}_N`
to `normalizedMatrixInfiniteProd R` in `PowerSeries.WithPiTopology`. -/
theorem tendsto_normalizedProd (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ normalizedProd R N) Filter.atTop
      (nhds (normalizedMatrixInfiniteProd R)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := d) fun N hN ↦ ?_
  rw [coeff_normalizedMatrixInfiniteProd, coeff_normalizedProd_eq_of_le R hN]

/-- Matrix infinite-product Euler relation:
`(q)_\infty • (\prod_{j \ge 1} M_j(q)) = \prod_{j \ge 1} \widehat{M}_j(q)` over any commutative
ring `R`. -/
theorem pentagonalSeries_smul_transferMatrixInfiniteProd (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R • transferMatrixInfiniteProd R =
      normalizedMatrixInfiniteProd R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hsmul : Filter.Tendsto (fun N ↦ eulerPrefixProd R N • transferProd R N) Filter.atTop
      (nhds (PowerSeries.pentagonalSeries R • transferMatrixInfiniteProd R)) :=
    (tendsto_eulerPrefixProd R).smul (tendsto_transferProd R)
  simp_rw [eulerPrefixProd_smul_transferProd] at hsmul
  exact tendsto_nhds_unique hsmul (tendsto_normalizedProd R)

/-- One-step coefficient stabilization for `(normalizedSeq R N).1` at degree `d ≤ N`. -/
theorem coeff_normalizedSeq_fst_succ_of_le (R : Type*) [CommRing R] {d N : ℕ} (hd : d ≤ N) :
    ((normalizedSeq R (N + 1)).1).coeff d = ((normalizedSeq R N).1).coeff d := by
  rw [normalizedSeq_succ, map_add, PowerSeries.coeff_X_pow_mul']
  have hnot : ¬ (N + 1 ≤ d) := by omega
  simp [hnot]

/-- One-step coefficient stabilization for `(normalizedSeq R N).2` at degree `d ≤ N`. -/
theorem coeff_normalizedSeq_snd_succ_of_le (R : Type*) [CommRing R] {d N : ℕ} (hd : d ≤ N) :
    ((normalizedSeq R (N + 1)).2).coeff d = ((normalizedSeq R N).2).coeff d := by
  rw [normalizedSeq_succ, map_add, PowerSeries.coeff_X_pow_mul']
  have hnot : ¬ (N + 1 ≤ d) := by omega
  have hmul : (1 - X ^ (N + 1)) * (normalizedSeq R N).2 =
      (normalizedSeq R N).2 - X ^ (N + 1) * (normalizedSeq R N).2 := by ring
  rw [hmul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp [hnot]

/-- Stabilization of `(normalizedSeq R N).1`: for all `N ≥ d`, its `d`-th coefficient agrees
with its value at `N = d`. -/
theorem coeff_normalizedSeq_fst_eq_of_le (R : Type*) [CommRing R] {d N : ℕ} (hd : d ≤ N) :
    ((normalizedSeq R N).1).coeff d = ((normalizedSeq R d).1).coeff d := by
  induction N, hd using Nat.le_induction with
  | base => rfl
  | succ N hle ih => rw [coeff_normalizedSeq_fst_succ_of_le R hle, ih]

/-- Stabilization of `(normalizedSeq R N).2`: for all `N ≥ d`, its `d`-th coefficient agrees
with its value at `N = d`. -/
theorem coeff_normalizedSeq_snd_eq_of_le (R : Type*) [CommRing R] {d N : ℕ} (hd : d ≤ N) :
    ((normalizedSeq R N).2).coeff d = ((normalizedSeq R d).2).coeff d := by
  induction N, hd using Nat.le_induction with
  | base => rfl
  | succ N hle ih => rw [coeff_normalizedSeq_snd_succ_of_le R hle, ih]

/-- Limiting formal power series `\widehat{F}_0^{(\infty)}(q)` of the normalized sequence. -/
noncomputable def normalizedLimit₀ (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ ((normalizedSeq R d).1).coeff d

/-- Limiting formal power series `\widehat{F}_1^{(\infty)}(q)` of the normalized sequence. -/
noncomputable def normalizedLimit₁ (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ ((normalizedSeq R d).2).coeff d

theorem normalizedLimit₀_def (R : Type*) [CommRing R] :
    normalizedLimit₀ R = PowerSeries.mk fun d ↦ ((normalizedSeq R d).1).coeff d := by
  unfold normalizedLimit₀; rfl

theorem normalizedLimit₁_def (R : Type*) [CommRing R] :
    normalizedLimit₁ R = PowerSeries.mk fun d ↦ ((normalizedSeq R d).2).coeff d := by
  unfold normalizedLimit₁; rfl

@[simp, grind =]
theorem coeff_normalizedLimit₀ (R : Type*) [CommRing R] (d : ℕ) :
    (normalizedLimit₀ R).coeff d = ((normalizedSeq R d).1).coeff d := by
  rw [normalizedLimit₀_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem coeff_normalizedLimit₁ (R : Type*) [CommRing R] (d : ℕ) :
    (normalizedLimit₁ R).coeff d = ((normalizedSeq R d).2).coeff d := by
  rw [normalizedLimit₁_def, PowerSeries.coeff_mk]

/-- Convergence of `(normalizedSeq R N).1` to `normalizedLimit₀ R` in `PowerSeries.WithPiTopology`.
-/
theorem tendsto_normalizedSeq_fst (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ (normalizedSeq R N).1) Filter.atTop (nhds (normalizedLimit₀ R)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := d) fun N hN ↦ ?_
  rw [coeff_normalizedLimit₀, coeff_normalizedSeq_fst_eq_of_le R hN]

/-- Convergence of `(normalizedSeq R N).2` to `normalizedLimit₁ R` in `PowerSeries.WithPiTopology`.
-/
theorem tendsto_normalizedSeq_snd (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ (normalizedSeq R N).2) Filter.atTop (nhds (normalizedLimit₁ R)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := d) fun N hN ↦ ?_
  rw [coeff_normalizedLimit₁, coeff_normalizedSeq_snd_eq_of_le R hN]

/-- **Theorem 3 (`thm:euler-factorization`, denominator-free form)**:
`(q)_\infty \mathcal{F}(q) = \widehat{F}_0^{(\infty)}(q) + \widehat{F}_1^{(\infty)}(q)` over any
commutative ring `R`. -/
theorem pentagonalSeries_mul_blockSeparatedSeries (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R * blockSeparatedSeries R =
      normalizedLimit₀ R + normalizedLimit₁ R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hmul : Filter.Tendsto (fun N ↦ eulerPrefixProd R N *
      ((initialStateVec R ᵥ* transferProd R N) ⬝ᵥ finalStateVec R)) Filter.atTop
      (nhds (PowerSeries.pentagonalSeries R * blockSeparatedSeries R)) :=
    (tendsto_eulerPrefixProd R).mul (tendsto_vecMul_transferProd R)
  have hadd : Filter.Tendsto (fun N ↦ (normalizedSeq R N).1 + (normalizedSeq R N).2)
      Filter.atTop (nhds (normalizedLimit₀ R + normalizedLimit₁ R)) :=
    (tendsto_normalizedSeq_fst R).add (tendsto_normalizedSeq_snd R)
  simp_rw [eulerPrefixProd_mul_vecMul_transferProd] at hmul
  exact tendsto_nhds_unique hmul hadd

/-- **Theorem 3 (`thm:euler-factorization`, partition-series form)**:
`\mathcal{F}(q) = (\sum_{n \ge 0} p(n) q^n) (\widehat{F}_0^{(\infty)}(q) +
\widehat{F}_1^{(\infty)}(q))`. -/
theorem blockSeparatedSeries_eq_partitionSeries_mul_normalizedLimit (R : Type*) [CommRing R] :
    blockSeparatedSeries R =
      Nat.Partition.partitionSeries R * (normalizedLimit₀ R + normalizedLimit₁ R) := by
  calc
    blockSeparatedSeries R
        = (Nat.Partition.partitionSeries R * PowerSeries.pentagonalSeries R) *
            blockSeparatedSeries R := by
              rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]
    _ = Nat.Partition.partitionSeries R *
          (PowerSeries.pentagonalSeries R * blockSeparatedSeries R) := mul_assoc _ _ _
    _ = Nat.Partition.partitionSeries R * (normalizedLimit₀ R + normalizedLimit₁ R) := by
          rw [pentagonalSeries_mul_blockSeparatedSeries]

/-- **Theorem 3 (`thm:euler-factorization`, `Ring.inverse` form)**:
`\mathcal{F}(q) = (q)_\infty^{-1} (\widehat{F}_0^{(\infty)}(q) + \widehat{F}_1^{(\infty)}(q))`
over any commutative ring `R`. -/
theorem blockSeparatedSeries_eq_ringInverse_pentagonalSeries_mul (R : Type*) [CommRing R] :
    blockSeparatedSeries R =
      Ring.inverse (PowerSeries.pentagonalSeries R) *
        (normalizedLimit₀ R + normalizedLimit₁ R) := by
  have hu : IsUnit (PowerSeries.pentagonalSeries R) :=
    .of_mul_eq_one_right (Nat.Partition.partitionSeries R)
      (Nat.Partition.partitionSeries_mul_pentagonalSeries R)
  rw [← pentagonalSeries_mul_blockSeparatedSeries,
    Ring.inverse_mul_cancel_left (PowerSeries.pentagonalSeries R) (blockSeparatedSeries R) hu]

/-- **Theorem 3 (`thm:euler-factorization`, field inverse form)**:
`\mathcal{F}(q) = (q)_\infty^{-1} (\widehat{F}_0^{(\infty)}(q) + \widehat{F}_1^{(\infty)}(q))`
over any field `K`. -/
theorem blockSeparatedSeries_eq_inv_pentagonalSeries_mul (K : Type*) [Field K] :
    blockSeparatedSeries K =
      (PowerSeries.pentagonalSeries K)⁻¹ * (normalizedLimit₀ K + normalizedLimit₁ K) := by
  have hcc : PowerSeries.constantCoeff (PowerSeries.pentagonalSeries K) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    have h0 : pentagonal (0 : ℤ) = 0 := by simp [pentagonal_def]
    rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  rw [← pentagonalSeries_mul_blockSeparatedSeries, ← mul_assoc,
    PowerSeries.inv_mul_cancel _ hcc, one_mul]

/-- Infinite Euler product `\prod_{j \ge 1} (1 - q^j) = (q)_\infty` in `PowerSeries.WithPiTopology`.
-/
theorem tprod_one_sub_X_pow_eq_pentagonalSeries
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, (1 - X ^ (j + 1) : R⟦X⟧)) = PowerSeries.pentagonalSeries R :=
  (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).tprod_eq

/-- **Theorem 3 (`thm:euler-factorization`, infinite-product denominator-free form)**. -/
theorem tprod_one_sub_X_pow_mul_blockSeparatedSeries
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, (1 - X ^ (j + 1) : R⟦X⟧)) * blockSeparatedSeries R =
      normalizedLimit₀ R + normalizedLimit₁ R := by
  rw [tprod_one_sub_X_pow_eq_pentagonalSeries, pentagonalSeries_mul_blockSeparatedSeries]

/-- **Theorem 3 (`thm:euler-factorization`, infinite-product `Ring.inverse` form)**. -/
theorem blockSeparatedSeries_eq_ringInverse_tprod_mul
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    blockSeparatedSeries R =
      Ring.inverse (∏' j : ℕ, (1 - X ^ (j + 1) : R⟦X⟧)) *
        (normalizedLimit₀ R + normalizedLimit₁ R) := by
  rw [tprod_one_sub_X_pow_eq_pentagonalSeries,
    blockSeparatedSeries_eq_ringInverse_pentagonalSeries_mul]

/-- **Theorem 3 (`thm:euler-factorization`, infinite-product field inverse form)**. -/
theorem blockSeparatedSeries_eq_inv_tprod_mul
    (K : Type*) [Field K] [TopologicalSpace K] [T2Space K] :
    blockSeparatedSeries K =
      (∏' j : ℕ, (1 - X ^ (j + 1) : K⟦X⟧))⁻¹ *
        (normalizedLimit₀ K + normalizedLimit₁ K) := by
  rw [tprod_one_sub_X_pow_eq_pentagonalSeries,
    blockSeparatedSeries_eq_inv_pentagonalSeries_mul]

end Papers.arxiv_2511_16580
