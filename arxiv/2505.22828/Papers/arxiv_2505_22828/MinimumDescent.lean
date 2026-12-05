module

public import PaperLib.Combinatorics.Derangements.Excedance
public import Papers.arxiv_2505_22828.YoungCycle

import PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent

/-!
# Minimum Descent Count in Conjugacy Classes of the Symmetric Group

This module formalizes the characterization of the minimum descent count on conjugacy classes of
the finite symmetric group `Equiv.Perm (Fin n)`: the identity permutation is the unique
permutation with zero descents (`Equiv.Perm.descentCount_eq_zero_iff`, so its singleton conjugacy
class has descent-count image `{0}`), and every non-identity conjugacy class attains a minimum
descent count of `1`, realized by the Young-diagram row-cycle permutation `youngCyclePerm`
constructed in `Papers.arxiv_2505_22828.YoungCycle`.

## Main declarations

* `Papers.arxiv_2505_22828.eulerianNumber_pos_of_lt`,
  `Papers.arxiv_2505_22828.exists_perm_descentCount_eq_of_lt`,
  `Papers.arxiv_2505_22828.not_exists_perm_descentCount_eq_of_le`: for `1 ≤ n`, every `k < n` is
  attained as the descent count of a permutation in `Equiv.Perm (Fin n)`
  (`0 < Nat.eulerianNumber n k`), whereas no permutation attains `k ≥ n`
  (`Nat.eulerianNumber n n = 0`).
* `Papers.arxiv_2505_22828.one_le_descentCount_of_ne_one`: every non-identity permutation
  satisfies `1 ≤ σ.descentCount` (via `Equiv.Perm.descentCount_eq_zero_iff`).
* `Papers.arxiv_2505_22828.carrier_mk_one`,
  `Papers.arxiv_2505_22828.image_descentCount_carrier_mk_one`: the identity conjugacy class
  `(ConjClasses.mk (1 : Perm (Fin n))).carrier` is `{1}` and its image under `descentCount` is
  `{0}`.
* `Papers.arxiv_2505_22828.youngCyclePerm_descentCount`: whenever
  `ν ≠ TauCeti.Nat.Partition.ones n`, the Young-diagram witness permutation `youngCyclePerm ν` has
  `descentCount = 1`.
* `Papers.arxiv_2505_22828.exists_mem_descentCount_eq_one`,
  `Papers.arxiv_2505_22828.min_descentCount_eq_one`,
  `Papers.arxiv_2505_22828.sInf_descentCount_eq_one`: every non-identity conjugacy class in
  `Equiv.Perm (Fin n)` has minimum descent count `1`.
* `Papers.arxiv_2505_22828.example443Partition`,
  `Papers.arxiv_2505_22828.example443Partition_parts`,
  `Papers.arxiv_2505_22828.youngCyclePerm_example443Partition_apply`,
  `Papers.arxiv_2505_22828.youngCyclePerm_example443Partition_fullCycleType`,
  `Papers.arxiv_2505_22828.youngCyclePerm_example443Partition_descentCount`,
  `Papers.arxiv_2505_22828.card_fullCycle_descentCount_one_pos`: explicit verification for
  `(4, 4, 3) ⊢ 11` and positivity of the count of full `n`-cycles with one descent for `2 ≤ n`.

## Source correspondence

- `main.tex` (`arXiv:2505.22828`, Sections 1--2, CC0 1.0):
  - Section 1 (Eulerian descent range and trivial identity class range):
    `Papers.arxiv_2505_22828.eulerianNumber_pos_of_lt`,
    `Papers.arxiv_2505_22828.exists_perm_descentCount_eq_of_lt`,
    `Papers.arxiv_2505_22828.not_exists_perm_descentCount_eq_of_le`,
    `Papers.arxiv_2505_22828.carrier_mk_one`,
    `Papers.arxiv_2505_22828.image_descentCount_carrier_mk_one`.
  - Section 2, Theorem `\ref{1des}` and proof: `Equiv.Perm.descentCount_eq_zero_iff` (from
    `PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent`),
    `Papers.arxiv_2505_22828.one_le_descentCount_of_ne_one`,
    `Papers.arxiv_2505_22828.youngCyclePerm_descentCount`,
    `Papers.arxiv_2505_22828.exists_mem_descentCount_eq_one`,
    `Papers.arxiv_2505_22828.min_descentCount_eq_one`,
    `Papers.arxiv_2505_22828.sInf_descentCount_eq_one`.
  - Section 2, Example `\ref{exa}` and positivity of $L_n$:
    `Papers.arxiv_2505_22828.example443Partition`,
    `Papers.arxiv_2505_22828.youngCyclePerm_example443Partition_apply`,
    `Papers.arxiv_2505_22828.youngCyclePerm_example443Partition_fullCycleType`,
    `Papers.arxiv_2505_22828.youngCyclePerm_example443Partition_descentCount`,
    `Papers.arxiv_2505_22828.card_fullCycle_descentCount_one_pos`.

## Formalization Notes

- **Eulerian upper bound in Section 1 (lines 101--102)**: the introductory text states
  $0 < A_{n,k}$ and that every $k$ with $0 \le k \le n$ occurs as $\mathrm{des}(\pi)$ for some
  $\pi \in S_n$. For $n \ge 1$, every $\pi \in S_n$ satisfies $\mathrm{des}(\pi) \le n - 1$, so
  $A_{n,n} = 0$ (`Nat.eulerianNumber_eq_zero_of_le`,
  `Papers.arxiv_2505_22828.not_exists_perm_descentCount_eq_of_le`) and the realized descent counts
  for $n \ge 1$ are $0 \le k \le n - 1$ (`Papers.arxiv_2505_22828.eulerianNumber_pos_of_lt`,
  `Papers.arxiv_2505_22828.exists_perm_descentCount_eq_of_lt`).
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm

/-- For every `1 ≤ n` and `k < n`, the Eulerian number `Nat.eulerianNumber n k` is strictly
positive. -/
theorem eulerianNumber_pos_of_lt {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    0 < Nat.eulerianNumber n k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rcases k with _ | k'
    · simp
    · rcases m with _ | m'
      · omega
      · rw [Nat.eulerianNumber_succ_succ]
        have hlt : k' < m' + 1 := Nat.lt_of_succ_lt_succ hk
        have hpos : 0 < Nat.eulerianNumber (m' + 1) k' := ih (Nat.succ_pos m') hlt
        exact Nat.add_pos_right _ (Nat.mul_pos (Nat.sub_pos_of_lt hlt) hpos)

/-! ### Identity characterization and the trivial conjugacy class -/

section IdentityCharacterization

/-- Every non-identity permutation $\sigma \in \mathfrak{S}_n$ has at least one descent. -/
theorem one_le_descentCount_of_ne_one {n : ℕ} {σ : Perm (Fin n)} (h : σ ≠ 1) :
    1 ≤ σ.descentCount :=
  Nat.pos_of_ne_zero (mt Equiv.Perm.descentCount_eq_zero_iff.mp h)

/-- For every `1 ≤ n` and `k < n`, there exists a permutation in `Equiv.Perm (Fin n)` with
descent count `k`. -/
theorem exists_perm_descentCount_eq_of_lt {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    ∃ π : Perm (Fin n), π.descentCount = k := by
  have hpos :
      0 < (Finset.univ.filter fun π : Perm (Fin n) ↦ π.descentCount = k).card := by
    rw [card_filter_descentCount_eq_eulerianNumber]
    exact eulerianNumber_pos_of_lt hn hk
  obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
  exact ⟨π, (Finset.mem_filter.mp hπ).2⟩

/-- For every `1 ≤ n` and `n ≤ k` (in particular `k = n`), no permutation in `Equiv.Perm (Fin n)`
has descent count `k`, and the Eulerian number `Nat.eulerianNumber n k` vanishes. -/
theorem not_exists_perm_descentCount_eq_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    (¬ ∃ π : Perm (Fin n), π.descentCount = k) ∧ Nat.eulerianNumber n k = 0 := by
  refine ⟨?_, Nat.eulerianNumber_eq_zero_of_le hn hk⟩
  rintro ⟨π, rfl⟩
  have hle := descentCount_le_pred π
  omega

/-- The conjugacy class of the identity permutation in $\mathfrak{S}_n$ has carrier `{1}`. -/
theorem carrier_mk_one (n : ℕ) : (ConjClasses.mk (1 : Perm (Fin n))).carrier = {1} := by
  ext σ
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left,
    Set.mem_singleton_iff]

/-- The image of the identity conjugacy class under `descentCount` is `{0}`. -/
theorem image_descentCount_carrier_mk_one (n : ℕ) :
    Equiv.Perm.descentCount '' (ConjClasses.mk (1 : Perm (Fin n))).carrier = {0} := by
  rw [carrier_mk_one, Set.image_singleton, descentCount_perm_one]

end IdentityCharacterization

/-! ### Minimum descent count on non-identity conjugacy classes -/

section MinDescent

private lemma two_le_rowLen_zero_of_ne_ones {n : ℕ} {ν : Nat.Partition n}
    (hν : ν ≠ TauCeti.Nat.Partition.ones n) :
    2 ≤ (YoungDiagram.ofPartition ν).rowLen 0 := by
  by_contra hle
  have hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ 1 := Nat.le_of_not_lt hle
  apply hν
  ext m
  rw [TauCeti.Nat.Partition.ones_parts]
  have hall : ∀ k ∈ ν.parts, k = 1 := by
    intro k hk
    rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts] at hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    rw [List.mem_range] at hi
    have hpos : 0 < (YoungDiagram.ofPartition ν).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have hle_i : (YoungDiagram.ofPartition ν).rowLen i ≤ (YoungDiagram.ofPartition ν).rowLen 0 :=
      (YoungDiagram.ofPartition ν).rowLen_anti 0 i (Nat.zero_le i)
    omega
  have hrep : ν.parts = Multiset.replicate ν.parts.card 1 :=
    Multiset.eq_replicate_card.mpr hall
  have hsum : ν.parts.sum = n := ν.parts_sum
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  rw [hrep, hsum]

/-- Whenever `ν : Nat.Partition n` is not the all-ones partition `(1^n)`, the Young-diagram
witness permutation `youngCyclePerm ν` has descent count `1`. -/
theorem youngCyclePerm_descentCount {n : ℕ} {ν : Nat.Partition n}
    (hν : ν ≠ TauCeti.Nat.Partition.ones n) :
    (youngCyclePerm ν).descentCount = 1 := by
  let μ := YoungDiagram.ofPartition ν
  let e := youngCellEquiv ν
  let τ := youngCyclePerm ν
  have hrow2 : 2 ≤ μ.rowLen 0 := two_le_rowLen_zero_of_ne_ones hν
  have h00 : ((0, 0) : ℕ × ℕ) ∈ μ.cells := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have h01 : ((0, 1) : ℕ × ℕ) ∈ μ.cells := YoungDiagram.mem_iff_lt_rowLen.mpr hrow2
  have hlast : ((0, μ.rowLen 0 - 1) : ℕ × ℕ) ∈ μ.cells :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  let c00 : ↥μ.cells := ⟨(0, 0), h00⟩
  let c01 : ↥μ.cells := ⟨(0, 1), h01⟩
  let clast : ↥μ.cells := ⟨(0, μ.rowLen 0 - 1), hlast⟩
  let k0 : Fin n := e c00
  have hk0_lt : (k0 : ℕ) + 1 < n := by
    have hlt : e c00 < e c01 := (youngCellEquiv_lt_iff ν c00 c01).mpr (Or.inl Nat.zero_lt_one)
    exact lt_of_le_of_lt hlt (e c01).isLt
  have hmax : ∀ c : ↥μ.cells, e c ≤ e clast := by
    intro c
    by_cases hceq : c = clast
    · rw [hceq]
    · apply le_of_lt
      rw [youngCellEquiv_lt_iff]
      have hcol : c.1.2 < μ.rowLen 0 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl c.2)
      rcases lt_or_eq_of_le (Nat.le_pred_of_lt hcol) with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, Nat.pos_of_ne_zero fun hfst ↦ hceq ?_⟩
        exact Subtype.ext (Prod.ext hfst heq)
  have hk0_mem : k0 ∈ τ.descentSet := by
    rw [mem_descentSet_iff, isDescentAt_iff]
    refine ⟨hk0_lt, ?_⟩
    have hτk0 : τ k0 = e clast := by
      have hs : youngRowShift μ c00 = clast := by
        apply Subtype.ext
        apply Prod.ext
        · exact youngRowShift_apply_fst μ c00
        · rw [youngRowShift_apply_snd]; rfl
      change youngCyclePerm ν (e c00) = e clast
      rw [youngCyclePerm_apply_youngCellEquiv, hs]
    have hne : τ ⟨(k0 : ℕ) + 1, hk0_lt⟩ ≠ τ k0 := by
      intro heq
      have hinj : (⟨(k0 : ℕ) + 1, hk0_lt⟩ : Fin n) = k0 := τ.injective heq
      exact Nat.ne_of_gt (Nat.lt_succ_self (k0 : ℕ)) (congrArg Fin.val hinj)
    rw [hτk0] at hne ⊢
    rw [← Equiv.apply_symm_apply e (τ ⟨(k0 : ℕ) + 1, hk0_lt⟩)] at hne ⊢
    exact lt_of_le_of_ne (hmax _) hne
  have hset : τ.descentSet = {k0} := by
    ext x
    rw [Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hk0_mem⟩
    by_contra hxne
    rw [mem_descentSet_iff, isDescentAt_iff] at hx
    obtain ⟨hx_lt, hdesc⟩ := hx
    let y : Fin n := ⟨(x : ℕ) + 1, hx_lt⟩
    let c1 : ↥μ.cells := e.symm x
    let c2 : ↥μ.cells := e.symm y
    have hxy_lt : e c1 < e c2 := by
      change e (e.symm x) < e (e.symm y)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact Fin.lt_def.mpr (Nat.lt_succ_self (x : ℕ))
    have hc1_ne : c1 ≠ c00 := by
      intro heq
      apply hxne
      have he1 : e c1 = e c00 := congrArg e heq
      simpa [c1, k0] using he1
    have hτ_lt : e (youngRowShift μ c1) < e (youngRowShift μ c2) := by
      rw [youngCellEquiv_lt_iff]
      have hcoord := (youngCellEquiv_lt_iff ν c1 c2).mp hxy_lt
      rcases hcoord with hjlt | ⟨hjeq, hilt⟩
      · have hc1_fst : c1.1.1 = 0 := by
          by_contra hnz
          let ctop : ↥μ.cells := ⟨(0, c1.1.2), μ.up_left_mem (Nat.zero_le _) le_rfl c1.2⟩
          have h1 : e c1 < e ctop :=
            (youngCellEquiv_lt_iff ν c1 ctop).mpr (Or.inr ⟨rfl, Nat.pos_of_ne_zero hnz⟩)
          have h2 : e ctop < e c2 :=
            (youngCellEquiv_lt_iff ν ctop c2).mpr (Or.inl hjlt)
          have hval1 : (e c1 : ℕ) < (e ctop : ℕ) := h1
          have hval2 : (e ctop : ℕ) < (e c2 : ℕ) := h2
          have hvaleq : (e c2 : ℕ) = (e c1 : ℕ) + 1 := by
            change (e (e.symm y) : ℕ) = (e (e.symm x) : ℕ) + 1
            rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          omega
        have hj1_pos : 0 < c1.1.2 := by
          by_contra hj0
          have hj0' : c1.1.2 = 0 := Nat.eq_zero_of_not_pos hj0
          exact hc1_ne (Subtype.ext (Prod.ext hc1_fst hj0'))
        have hj2_ne : c2.1.2 ≠ 0 := by omega
        refine Or.inl ?_
        rw [youngRowShift_apply_snd, youngRowShift_apply_snd,
          ite_eq_right (Nat.ne_of_gt hj1_pos), ite_eq_right hj2_ne]
        omega
      · by_cases hj0 : c1.1.2 = 0
        · have hj20 : c2.1.2 = 0 := hjeq.symm.trans hj0
          rw [youngRowShift_apply_snd, youngRowShift_apply_snd, ite_eq_left hj0, ite_eq_left hj20,
            youngRowShift_apply_fst, youngRowShift_apply_fst]
          have hanti : μ.rowLen c1.1.1 ≤ μ.rowLen c2.1.1 := μ.rowLen_anti c2.1.1 c1.1.1 hilt.le
          rcases lt_or_eq_of_le (Nat.sub_le_sub_right hanti 1) with hlt_col | heq_col
          · exact Or.inl hlt_col
          · exact Or.inr ⟨heq_col, hilt⟩
        · have hj2_ne : c2.1.2 ≠ 0 := hjeq ▸ hj0
          refine Or.inr ⟨?_, ?_⟩
          · rw [youngRowShift_apply_snd, youngRowShift_apply_snd,
              ite_eq_right hj0, ite_eq_right hj2_ne, hjeq]
          · rw [youngRowShift_apply_fst, youngRowShift_apply_fst]
            exact hilt
    have hτx : τ x = e (youngRowShift μ c1) := by
      change youngCyclePerm ν x = youngCellEquiv ν (youngRowShift μ (e.symm x))
      conv_lhs => rw [← Equiv.apply_symm_apply e x]
      exact youngCyclePerm_apply_youngCellEquiv ν (e.symm x)
    have hτy : τ y = e (youngRowShift μ c2) := by
      change youngCyclePerm ν y = youngCellEquiv ν (youngRowShift μ (e.symm y))
      conv_lhs => rw [← Equiv.apply_symm_apply e y]
      exact youngCyclePerm_apply_youngCellEquiv ν (e.symm y)
    have hdesc' : e (youngRowShift μ c2) < e (youngRowShift μ c1) := by
      change τ y < τ x at hdesc
      rwa [hτx, hτy] at hdesc
    exact lt_asymm hτ_lt hdesc'
  rw [descentCount_def, hset, Finset.card_singleton]

/-- Every non-identity conjugacy class `C` in `Equiv.Perm (Fin n)` contains a permutation `τ`
with `τ.descentCount = 1`. -/
theorem exists_mem_descentCount_eq_one {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    (hC : C ≠ ConjClasses.mk 1) :
    ∃ τ ∈ C.carrier, τ.descentCount = 1 := by
  obtain ⟨σ, rfl⟩ := C.exists_rep
  have hσne : σ ≠ 1 := fun h ↦ hC (congrArg ConjClasses.mk h)
  have hσmem : σ ∈ (ConjClasses.mk σ).carrier := ConjClasses.mem_carrier_mk
  let ν : Nat.Partition n :=
    Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n)) σ.partition
  have hν : ν ≠ TauCeti.Nat.Partition.ones n := by
    intro heq
    have hparts : ν.parts = (TauCeti.Nat.Partition.ones n).parts := congrArg Nat.Partition.parts heq
    rw [TauCeti.parts_equivCast (Fintype.card_fin n) σ.partition,
      TauCeti.Nat.Partition.ones_parts] at hparts
    have hparts' : σ.partition.parts = Multiset.replicate (Fintype.card (Fin n)) 1 :=
      hparts.trans (congrArg (Multiset.replicate · 1) (Fintype.card_fin n).symm)
    exact hσne (parts_partition_eq_replicate_one_iff.mp hparts')
  exact ⟨youngCyclePerm ν, youngCyclePerm_mem_conjClass hσmem, youngCyclePerm_descentCount hν⟩

/-- On every non-identity conjugacy class `C` in `Equiv.Perm (Fin n)`, every element has at least
one descent and some element has exactly one descent. -/
theorem min_descentCount_eq_one {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    (hC : C ≠ ConjClasses.mk 1) :
    (∀ π ∈ C.carrier, 1 ≤ π.descentCount) ∧ ∃ τ ∈ C.carrier, τ.descentCount = 1 := by
  refine ⟨fun π hπ ↦ one_le_descentCount_of_ne_one fun h1 ↦ hC ?_,
    exists_mem_descentCount_eq_one hC⟩
  rw [ConjClasses.mem_carrier_iff_mk_eq, h1] at hπ
  exact hπ.symm

/-- For every non-identity conjugacy class `C` in `Equiv.Perm (Fin n)`, the minimum descent count
`sInf (Equiv.Perm.descentCount '' C.carrier)` equals `1`. -/
theorem sInf_descentCount_eq_one {n : ℕ} {C : ConjClasses (Perm (Fin n))}
    (hC : C ≠ ConjClasses.mk 1) :
    sInf (Equiv.Perm.descentCount '' C.carrier) = 1 := by
  obtain ⟨hge, τ, hτmem, hτdes⟩ := min_descentCount_eq_one hC
  have h1mem : 1 ∈ Equiv.Perm.descentCount '' C.carrier := ⟨τ, hτmem, hτdes⟩
  refine le_antisymm (Nat.sInf_le h1mem) (le_csInf ⟨1, h1mem⟩ ?_)
  rintro k ⟨π, hπ, rfl⟩
  exact hge π hπ

end MinDescent

/-! ### Worked example `(4, 4, 3) ⊢ 11` and positivity of $L_n$ -/

section Examples

/-- The integer partition `(4, 4, 3) ⊢ 11`. -/
def example443Partition : Nat.Partition 11 where
  parts := {4, 4, 3}
  parts_pos := by simp
  parts_sum := by decide

/-- The multiset of parts of `example443Partition` is `{4, 4, 3}`. -/
@[simp, grind =]
theorem example443Partition_parts : example443Partition.parts = {4, 4, 3} := by
  rfl

/-- Explicit one-line evaluation of `youngCyclePerm example443Partition`, matching the cycle
decomposition `(7, 4, 1)(10, 8, 5, 2)(11, 9, 6, 3)` (in `1`-based notation). -/
theorem youngCyclePerm_example443Partition_apply :
    ⇑(youngCyclePerm example443Partition) = ![6, 9, 10, 0, 1, 2, 3, 4, 5, 7, 8] := by
  let μ := YoungDiagram.ofPartition example443Partition
  have hsort : example443Partition.parts.sort (· ≥ ·) = [4, 4, 3] := by
    rw [example443Partition_parts, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  have hrow : ∀ i : ℕ, (YoungDiagram.ofPartition example443Partition).rowLen i =
      [4, 4, 3].getD i 0 := by
    intro i
    rw [YoungDiagram.rowLen_ofPartition, hsort]
  have hcol : ∀ j : ℕ, (YoungDiagram.ofPartition example443Partition).colLen j =
      [3, 3, 3, 2].getD j 0 := by
    intro j
    rw [YoungDiagram.colLen_ofPartition, example443Partition_parts]
    rcases j with _ | _ | _ | _ | j
    · decide
    · decide
    · decide
    · decide
    · have hnil : ({4, 4, 3} : Multiset ℕ).filter (j + 4 < ·) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        omega
      rw [hnil, Multiset.card_zero]
      rfl
  have hmem (i j : ℕ) (h : j < [4, 4, 3].getD i 0) : (i, j) ∈ μ.cells :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp only [μ]; rw [hrow i]; exact h)
  have hstep (k k' : Fin 11) (i j i' j' : ℕ)
      (h1 : j < [4, 4, 3].getD i 0) (h2 : j' < [4, 4, 3].getD i' 0)
      (hk : (∑ t ∈ Finset.range j, [3, 3, 3, 2].getD t 0) +
        ([3, 3, 3, 2].getD j 0 - 1 - i) = k)
      (hk' : (∑ t ∈ Finset.range j', [3, 3, 3, 2].getD t 0) +
        ([3, 3, 3, 2].getD j' 0 - 1 - i') = k')
      (hshift : i = i' ∧ (if j = 0 then [4, 4, 3].getD i 0 - 1 else j - 1) = j') :
      youngCyclePerm example443Partition k = k' := by
    let hc : (i, j) ∈ μ.cells := hmem i j h1
    let hc' : (i', j') ∈ μ.cells := hmem i' j' h2
    have he1 : youngCellEquiv example443Partition ⟨(i, j), hc⟩ = k := by
      apply Fin.ext
      rw [youngCellEquiv_val]
      dsimp only
      simp_rw [hcol]
      exact hk
    have he2 : youngCellEquiv example443Partition ⟨(i', j'), hc'⟩ = k' := by
      apply Fin.ext
      rw [youngCellEquiv_val]
      dsimp only
      simp_rw [hcol]
      exact hk'
    have hs : youngRowShift μ ⟨(i, j), hc⟩ = ⟨(i', j'), hc'⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · simpa [youngRowShift_apply_fst] using hshift.1
      · dsimp only [μ]
        simpa [youngRowShift_apply_snd, hrow] using hshift.2
    rw [← he1, youngCyclePerm_apply_youngCellEquiv, hs, he2]
  funext k
  fin_cases k
  · exact hstep 0 6 2 0 2 2 (by decide) (by decide) rfl rfl (by decide)
  · exact hstep 1 9 1 0 1 3 (by decide) (by decide) rfl rfl (by decide)
  · exact hstep 2 10 0 0 0 3 (by decide) (by decide) rfl rfl (by decide)
  · exact hstep 3 0 2 1 2 0 (by decide) (by decide) (by decide) rfl (by decide)
  · exact hstep 4 1 1 1 1 0 (by decide) (by decide) (by decide) rfl (by decide)
  · exact hstep 5 2 0 1 0 0 (by decide) (by decide) (by decide) rfl (by decide)
  · exact hstep 6 3 2 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 7 4 1 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 8 5 0 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 9 7 1 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hstep 10 8 0 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The full cycle type of `youngCyclePerm example443Partition` is `{4, 4, 3}`. -/
theorem youngCyclePerm_example443Partition_fullCycleType :
    (youngCyclePerm example443Partition).fullCycleType = {4, 4, 3} := by
  rw [youngCyclePerm_fullCycleType, example443Partition_parts]

/-- The descent count of `youngCyclePerm example443Partition` is `1`. -/
theorem youngCyclePerm_example443Partition_descentCount :
    (youngCyclePerm example443Partition).descentCount = 1 := by
  refine youngCyclePerm_descentCount fun h ↦ ?_
  have hcard : example443Partition.parts.card = (TauCeti.Nat.Partition.ones 11).parts.card :=
    congrArg (fun p : Nat.Partition 11 ↦ p.parts.card) h
  rw [example443Partition_parts, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    at hcard
  exact absurd hcard (by decide)

/-- For every `n ≥ 2`, the conjugacy class of full `n`-cycles in `Equiv.Perm (Fin n)` contains at
least one permutation with descent count `1`. -/
theorem card_fullCycle_descentCount_one_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (Finset.univ.filter fun π : Perm (Fin n) ↦
      π.cycleType = {n} ∧ π.descentCount = 1).card := by
  have hcyc : (finRotate n).cycleType = {n} := cycleType_finRotate_of_le hn
  have hne : ConjClasses.mk (finRotate n) ≠ ConjClasses.mk 1 := by
    intro h
    have hconj : IsConj (finRotate n) 1 := ConjClasses.mk_eq_mk_iff_isConj.mp h
    rw [isConj_one_left.mp hconj, cycleType_one] at hcyc
    exact Multiset.singleton_ne_zero n hcyc.symm
  obtain ⟨τ, hτmem, hτdes⟩ := exists_mem_descentCount_eq_one hne
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hτmem
  have hτcyc : τ.cycleType = {n} := (isConj_iff_cycleType_eq.mp hτmem).trans hcyc
  exact Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτcyc, hτdes⟩⟩

end Examples

end Papers.arxiv_2505_22828
