module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Fedin, A. A. Morozov, "Mathematical
   aspects of the decomposition of diagonal U(N) operators", arXiv:2510.11735 (v1),
   https://arxiv.org/abs/2510.11735. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2510_11735.GeneralizedSeq
public import «Papers».arxiv_2510_11735.DeformedSeq

/-!
# Recursive Multi-Jump Fractal Sequences and Column-Permutation Bridges

This module formalizes Subsection 5.2 (*Growing number of $L(k)$*) and the exact 2-transposition
column-permutation bridge for `deformedSeq 1` from M. M. Fedin and A. A. Morozov,
*"Mathematical aspects of the decomposition of diagonal U(N) operators"*, `arXiv:2510.11735v1`:
- The recursive interleaved auxiliary sequence `multiJumpBar` ($\overline{A}_{m+1}$) and
  multi-jump fractal generalized control sequence `multiJumpSeq` ($\widetilde{A}_{m+1}$,
  `fig:visual_proof_multi_spaces`), together with explicit evaluations for $m = 1, 2, 3$.
- Exact total gate count $2^{m+1} - 2$ (`totalGateCount_multiJumpSeq`), strict excess over the
  $2^m$ binary-tree minimum for $m \ge 2$ (`two_pow_lt_totalGateCount_multiJumpSeq`), control-wire
  multiplicity $2^{q+1}$ (`count_multiJumpSeq`), even multiplicity (`multiJumpSeq_isEven`), and
  the binary-counter prefix parity identity `genPrefixParity_multiJumpSeq`.
- Sign-matrix equality `genRMatrix_multiJumpSeq_eq_r2TensorPow` showing that the generalized sign
  matrix of `multiJumpSeq m hm` equals `r2TensorPow m` on the nose, yielding non-degenerate
  recurrent decompositions (`diagUnitary_succ_eq_multiJumpSeq`), instantiated unconditionally on
  $m = 2$, $n = 3$ qubits with `pauliX` in `witness_multiJumpSeq_decomposition`.
- Exact 2-transposition column-permutation realization of `deformedSeq 1` from `pbtSeq 5` via
  `diagramToGenSeq` (`diagramToGenSeq_pbtSeq_swap_eq_deformedSeq_one`,
  `fig:visual_proof_deform1`).

## Main declarations

- `Papers.«arxiv-2510.11735».multiJumpBar`, `Papers.«arxiv-2510.11735».multiJumpSeq`:
  recursive multi-jump fractal generalized control sequence $\widetilde{A}_{m+1}$
  (`fig:visual_proof_multi_spaces`).
- `Papers.«arxiv-2510.11735».totalGateCount_multiJumpSeq`,
  `Papers.«arxiv-2510.11735».two_pow_lt_totalGateCount_multiJumpSeq`,
  `Papers.«arxiv-2510.11735».count_multiJumpSeq`,
  `Papers.«arxiv-2510.11735».multiJumpSeq_isEven`: exact gate count, excess over $2^m$, wire
  multiplicities, and evenness.
- `Papers.«arxiv-2510.11735».genPrefixParity_multiJumpSeq`,
  `Papers.«arxiv-2510.11735».genPrefixParity_multiJumpSeq_bijective`,
  `Papers.«arxiv-2510.11735».genRMatrix_multiJumpSeq_eq_r2TensorPow`,
  `Papers.«arxiv-2510.11735».diagUnitary_succ_eq_multiJumpSeq`: binary-counter parity bijection,
  exact Walsh–Hadamard sign matrix identity, and recurrent decomposition.
- `Papers.«arxiv-2510.11735».diagramToGenSeq_pbtSeq_swap_eq_deformedSeq_one`: exact
  2-transposition column-permutation bridge from `pbtSeq 5` to `deformedSeq 1`
  (`fig:visual_proof_deform1`).
- `Papers.«arxiv-2510.11735».witness_multiJumpSeq_decomposition`: unconditional non-vacuity
  witness on $m = 2$, $n = 3$ qubits with `pauliX`.

## Source correspondence

- Subsection 5.2 (`parts/Chapter5.tex:1668-1784`, `fig:visual_proof_multi_spaces`):
  `multiJumpBar`, `multiJumpBar_split_zero`, `multiJumpBar_split_one`, `notMem_last_multiJumpBar`,
  `multiJumpSeq`, `multiJumpSeq_one`, `multiJumpSeq_succ`, `ofFn_multiJumpSeq_one`,
  `ofFn_multiJumpBar_one`, `ofFn_multiJumpSeq_two`, `ofFn_multiJumpBar_two`,
  `ofFn_multiJumpSeq_three`, `totalGateCount_multiJumpSeq`,
  `two_pow_lt_totalGateCount_multiJumpSeq`, `count_multiJumpSeq`, `multiJumpSeq_isEven`,
  `genPrefixParity_multiJumpSeq`, `genPrefixParity_multiJumpSeq_bijective`,
  `genRMatrix_multiJumpSeq_eq_r2TensorPow`, `diagUnitary_succ_eq_multiJumpSeq`,
  `witness_multiJumpSeq_decomposition`.
- Subsection 5.1 (`parts/Chapter5.tex:1175-1294`, `fig:visual_proof_deform1`):
  `diagramToGenSeq_pbtSeq_swap_eq_deformedSeq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix
open scoped BigOperators

/-! ### Subsection 5.2: Recursive multi-jump fractal sequence $\widetilde{A}_n$ -/

private theorem div_two_lt_pow {m : ℕ} (i : Fin (2 ^ (m + 1))) : i.1 / 2 < 2 ^ m := by
  have hi : i.1 < 2 ^ m * 2 := by simpa [pow_succ] using i.isLt
  omega

/-- Intermediate sequence $\overline{A}_{m+1}$ interleaving empty sets at 0-based even indices
(1-based odd indices) with embedded sets of `prev` at 0-based odd indices (1-based even indices)
(`parts/Chapter5.tex:1682`). -/
def multiJumpBar {m : ℕ} (prev : GenControlSeq (m + 1)) :
    Fin (2 ^ (m + 1)) → Finset (Fin (m + 1)) :=
  fun i ↦
    if i.1 % 2 = 0 then ∅
    else (prev ⟨i.1 / 2, div_two_lt_pow i⟩).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩

@[simp]
theorem multiJumpBar_split_zero {m : ℕ} (prev : GenControlSeq (m + 1)) (j : Fin (2 ^ m)) :
    multiJumpBar prev (qubitSplitEquiv m (j, 0)) = ∅ := by
  have hmod : (qubitSplitEquiv m (j, 0)).1 % 2 = 0 := by
    rw [qubitSplitEquiv_val]
    change (0 + 2 * j.1) % 2 = 0
    omega
  unfold multiJumpBar
  simp only [hmod, ↓reduceIte]

@[simp]
theorem multiJumpBar_split_one {m : ℕ} (prev : GenControlSeq (m + 1)) (j : Fin (2 ^ m)) :
    multiJumpBar prev (qubitSplitEquiv m (j, 1)) =
      (prev j).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
  have hmod : (qubitSplitEquiv m (j, 1)).1 % 2 ≠ 0 := by
    rw [qubitSplitEquiv_val]
    change (1 + 2 * j.1) % 2 ≠ 0
    omega
  have hdiv : (⟨(qubitSplitEquiv m (j, 1)).1 / 2,
      div_two_lt_pow (qubitSplitEquiv m (j, 1))⟩ : Fin (2 ^ m)) = j := by
    apply Fin.ext
    dsimp only
    rw [qubitSplitEquiv_val]
    change (1 + 2 * j.1) / 2 = j.1
    omega
  unfold multiJumpBar
  simp only [hmod, ↓reduceIte, hdiv]

@[simp]
theorem notMem_last_multiJumpBar {m : ℕ} (prev : GenControlSeq (m + 1))
    (i : Fin (2 ^ (m + 1))) :
    Fin.last m ∉ multiJumpBar prev i := by
  obtain ⟨⟨j, b⟩, rfl⟩ := (qubitSplitEquiv m).surjective i
  fin_cases b <;> simp [Fin.castSucc_ne_last]

/-- Recursive multi-jump fractal generalized control sequence $\widetilde{A}_{m+1}$ for $m \ge 1$,
with base $\widetilde{A}_2 = \{\{0\}, \{0\}\}$ and step
$\widetilde{A}_{m+2}(i) = \{\mathrm{last}(m)\} \cup \overline{A}_{m+1}(i)$
(`parts/Chapter5.tex:1680-1695`, `fig:visual_proof_multi_spaces`). -/
def multiJumpSeq : (m : ℕ) → (hm : 1 ≤ m) → GenControlSeq (m + 1)
  | 0, hm => absurd hm (by decide)
  | 1, _ => fun _ ↦ {0}
  | d + 2, _ =>
    fun i ↦ insert (Fin.last (d + 1))
      (multiJumpBar (multiJumpSeq (d + 1) (Nat.succ_le_succ (Nat.zero_le d))) i)

@[simp]
theorem multiJumpSeq_one (hm : 1 ≤ 1) : multiJumpSeq 1 hm = fun _ ↦ {0} := by rfl

@[simp]
theorem multiJumpSeq_succ {m : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m + 1) (i : Fin (2 ^ (m + 1))) :
    multiJumpSeq (m + 1) hm' i = insert (Fin.last m) (multiJumpBar (multiJumpSeq m hm) i) := by
  rcases m with _ | d
  · omega
  · rfl

/-- Explicit evaluation of $\widetilde{A}_2 = \{\{1\}, \{1\}\}$ (0-based `[{0}, {0}]`,
`parts/Chapter5.tex:1689`). -/
theorem ofFn_multiJumpSeq_one : List.ofFn (multiJumpSeq 1 (by decide)) = [{0}, {0}] := by decide

/-- Explicit evaluation of $\overline{A}_2 = \{\varnothing, \{1\}, \varnothing, \{1\}\}$ (0-based,
`parts/Chapter5.tex:1690`). -/
theorem ofFn_multiJumpBar_one :
    List.ofFn (multiJumpBar (multiJumpSeq 1 (by decide))) = [∅, {0}, ∅, {0}] := by decide

/-- Explicit evaluation of $\widetilde{A}_3 = \{\{2\}, \{1, 2\}, \{2\}, \{1, 2\}\}$ (0-based
`[{1}, {0, 1}, {1}, {0, 1}]`, `parts/Chapter5.tex:1691`). -/
theorem ofFn_multiJumpSeq_two :
    List.ofFn (multiJumpSeq 2 (by decide)) = [{1}, {0, 1}, {1}, {0, 1}] := by decide

/-- Explicit evaluation of $\overline{A}_3$ (`parts/Chapter5.tex:1692`). -/
theorem ofFn_multiJumpBar_two :
    List.ofFn (multiJumpBar (multiJumpSeq 2 (by decide))) =
      [∅, {1}, ∅, {0, 1}, ∅, {1}, ∅, {0, 1}] := by decide

/-- Explicit evaluation of
$\widetilde{A}_4 = \{\{3\}, \{2, 3\}, \{3\}, \{1, 2, 3\}, \{3\}, \{2, 3\}, \{3\}, \{1, 2, 3\}\}$
(0-based, `parts/Chapter5.tex:1693`). -/
theorem ofFn_multiJumpSeq_three :
    List.ofFn (multiJumpSeq 3 (by decide)) =
      [{2}, {1, 2}, {2}, {0, 1, 2}, {2}, {1, 2}, {2}, {0, 1, 2}] := by decide

/-- Exact total gate count $|\widetilde{A}_{m+1}| = 2^{m+1} - 2$ for the multi-jump fractal
sequence (`parts/Chapter5.tex:1681-1698`). -/
theorem totalGateCount_multiJumpSeq :
    ∀ (m : ℕ) (hm : 1 ≤ m), totalGateCount (multiJumpSeq m hm) = 2 ^ (m + 1) - 2
  | 0, hm => by omega
  | 1, hm => by rw [totalGateCount_def, multiJumpSeq_one hm]; decide
  | d + 2, hm => by
    let hm1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    have ih : totalGateCount (multiJumpSeq (d + 1) hm1) = 2 ^ (d + 2) - 2 :=
      totalGateCount_multiJumpSeq (d + 1) hm1
    rw [totalGateCount_def]
    change (∑ i : Fin (2 ^ (d + 2)), (multiJumpSeq (d + 2) hm i).card) = 2 ^ (d + 3) - 2
    simp_rw [multiJumpSeq_succ hm1 hm,
      Finset.card_insert_of_notMem (notMem_last_multiJumpBar _ _), Finset.sum_add_distrib]
    have hbar : (∑ i : Fin (2 ^ (d + 2)),
          (multiJumpBar (multiJumpSeq (d + 1) hm1) i).card) =
        totalGateCount (multiJumpSeq (d + 1) hm1) := by
      rw [← (qubitSplitEquiv (d + 1)).sum_comp, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, totalGateCount_def]
    have hones : (∑ _i : Fin (2 ^ (d + 2)), 1) = 2 ^ (d + 2) := by simp
    have hpow : 2 ≤ 2 ^ (d + 2) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ d + 2)
    rw [hbar, ih, hones, pow_succ 2 (d + 2)]
    omega

/-- For $m \ge 2$ ($n \ge 3$ qubits), `multiJumpSeq m hm` contains strictly more $L(k)$ operators
than the $2^m$ binary-tree minimum (`parts/Chapter5.tex:1698`). -/
theorem two_pow_lt_totalGateCount_multiJumpSeq {m : ℕ} (hm : 2 ≤ m) :
    2 ^ m < totalGateCount (multiJumpSeq m (by omega)) := by
  rw [totalGateCount_multiJumpSeq]
  have hpow4 : 4 ≤ 2 ^ m := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hm
  have hstep : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  omega

/-- Exact multiplicity formula: every control wire `q : Fin m` occurs $2^{q+1}$ times across
`multiJumpSeq m hm` (`parts/Chapter5.tex:1669-1684`). -/
theorem count_multiJumpSeq :
    ∀ (m : ℕ) (hm : 1 ≤ m) (q : Fin m),
      (∑ i : Fin (2 ^ m), if q ∈ multiJumpSeq m hm i then 1 else 0) = 2 ^ (q.1 + 1)
  | 0, hm, _ => by omega
  | 1, hm, q => by
    rw [multiJumpSeq_one hm]
    fin_cases q
    decide
  | d + 2, hm, q => by
    let hm1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    refine Fin.lastCases ?_ ?_ q
    · simp
    · intro r
      have hsum : (∑ i : Fin (2 ^ (d + 2)),
            if r.castSucc ∈ multiJumpSeq (d + 2) hm i then 1 else 0) =
          ∑ j : Fin (2 ^ (d + 1)),
            if r ∈ multiJumpSeq (d + 1) hm1 j then 1 else 0 := by
        rw [← (qubitSplitEquiv (d + 1)).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_two, multiJumpSeq_succ hm1 hm, multiJumpSeq_succ hm1 hm]
        simp [Fin.castSucc_ne_last]
      rw [hsum, count_multiJumpSeq (d + 1) hm1 r, Fin.val_castSucc]

/-- Every control wire occurs an even number of times in `multiJumpSeq m hm`
(`parts/Chapter5.tex:1669-1684`). -/
theorem multiJumpSeq_isEven (m : ℕ) (hm : 1 ≤ m) :
    IsEvenGenControlSeq (multiJumpSeq m hm) := by
  rw [isEvenGenControlSeq_iff]
  intro q
  change (∑ i : Fin (2 ^ m), if q ∈ multiJumpSeq m hm i then 1 else 0) % 2 = 0
  rw [count_multiJumpSeq m hm q, pow_succ]
  omega

private theorem sum_filter_lt_multiJumpBar {m : ℕ} (prev : GenControlSeq (m + 1))
    (j : Fin (2 ^ m)) (b : Fin 2) (r : Fin m) :
    (∑ k ∈ Finset.univ.filter (· < qubitSplitEquiv m (j, b)),
      if r.castSucc ∈ multiJumpBar prev k then 1 else 0) =
    ∑ u ∈ Finset.univ.filter (· < j), if r ∈ prev u then 1 else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, ← (qubitSplitEquiv m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hlt : qubitSplitEquiv m (u, 1) < qubitSplitEquiv m (j, b) ↔ u < j := by
    simp only [Fin.lt_def, qubitSplitEquiv_val]
    change 1 + 2 * u.1 < b.1 + 2 * j.1 ↔ u.1 < j.1
    have hb := b.isLt
    omega
  simp [hlt]

/-- Exact binary-counter parity identity: at every step `i : Fin (2 ^ m)`, the prefix parity tuple
of `multiJumpSeq m hm` equals `(bitsEquiv m).symm i` (`fig:visual_proof_multi_spaces`,
`parts/Chapter5.tex:1669-1784`). -/
theorem genPrefixParity_multiJumpSeq :
    ∀ (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 ^ m)),
      genPrefixParity (multiJumpSeq m hm) i = (bitsEquiv m).symm i
  | 0, hm, _ => by omega
  | 1, hm, i => by
    obtain ⟨ρ, rfl⟩ := (bitsEquiv 1).surjective i
    rw [Equiv.symm_apply_apply]
    funext (q : Fin 1)
    have hq : q = 0 := Subsingleton.elim q 0
    subst hq
    apply Fin.ext
    have hval : (bitsEquiv 1 ρ).1 = (ρ 0).1 := by
      rw [bitsEquiv_val_eq_bitIndex, bitIndex_def]
      simp
    simp only [genPrefixParity_apply, multiJumpSeq_one hm, Finset.mem_singleton, ↓reduceIte,
      Finset.sum_const, smul_eq_mul, mul_one]
    have hIio : Finset.univ.filter (· < bitsEquiv 1 ρ) = Finset.Iio (bitsEquiv 1 ρ) := by
      ext k; simp
    rw [hIio, Fin.card_Iio, hval]
    exact Nat.mod_eq_of_lt (ρ 0).isLt
  | d + 2, hm, i => by
    let hm1 : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    obtain ⟨⟨j, b⟩, rfl⟩ := (qubitSplitEquiv (d + 1)).surjective i
    rw [bitsEquiv_symm_qubitSplitEquiv, ← genPrefixParity_multiJumpSeq (d + 1) hm1 j]
    funext (q : Fin (d + 2))
    refine Fin.lastCases ?_ ?_ q
    · rw [Fin.snoc_last]
      rw [genPrefixParity_apply]
      apply Fin.ext
      change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (d + 2)) ↦
          k < qubitSplitEquiv (d + 1) (j, b)),
        if Fin.last (d + 1) ∈ multiJumpSeq (d + 2) hm k then 1 else 0) % 2 = b.1
      have hmem : ∀ k : Fin (2 ^ (d + 2)),
          Fin.last (d + 1) ∈ multiJumpSeq (d + 2) hm k := fun k ↦ by
        rw [multiJumpSeq_succ hm1 hm]
        exact Finset.mem_insert_self _ _
      simp only [hmem, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
      have hIio : Finset.univ.filter (fun k : Fin (2 ^ (d + 2)) ↦
          k < qubitSplitEquiv (d + 1) (j, b)) =
          Finset.Iio (qubitSplitEquiv (d + 1) (j, b)) := by
        ext k; simp
      rw [hIio, Fin.card_Iio, qubitSplitEquiv_val]
      change (b.1 + 2 * j.1) % 2 = b.1
      have hb := b.isLt
      omega
    · intro r
      rw [Fin.snoc_castSucc, genPrefixParity_apply, genPrefixParity_apply]
      apply Fin.ext
      change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (d + 2)) ↦
          k < qubitSplitEquiv (d + 1) (j, b)),
        if r.castSucc ∈ multiJumpSeq (d + 2) hm k then 1 else 0) % 2 =
        (∑ u ∈ Finset.univ.filter (· < j), if r ∈ multiJumpSeq (d + 1) hm1 u then 1 else 0) % 2
      congr 1
      have hbar : ∀ k : Fin (2 ^ (d + 2)),
          (r.castSucc ∈ multiJumpSeq (d + 2) hm k) ↔
            (r.castSucc ∈ multiJumpBar (multiJumpSeq (d + 1) hm1) k) := fun k ↦ by
        rw [multiJumpSeq_succ hm1 hm]
        simp [Fin.castSucc_ne_last]
      simp_rw [hbar]
      exact sum_filter_lt_multiJumpBar (multiJumpSeq (d + 1) hm1) j b r

/-- Bijectivity of `genPrefixParity` for `multiJumpSeq m hm` (`parts/Chapter5.tex:1669, 1698`). -/
theorem genPrefixParity_multiJumpSeq_bijective (m : ℕ) (hm : 1 ≤ m) :
    Function.Bijective (genPrefixParity (multiJumpSeq m hm)) := by
  have heq : genPrefixParity (multiJumpSeq m hm) = (bitsEquiv m).symm :=
    funext (genPrefixParity_multiJumpSeq m hm)
  rw [heq]
  exact (bitsEquiv m).symm.bijective

/-- The generalized sign matrix of `multiJumpSeq m hm` equals the unpermuted Walsh–Hadamard tensor
power `r2TensorPow m` on the nose (`fig:visual_proof_multi_spaces`,
`parts/Chapter5.tex:1669-1784`). -/
theorem genRMatrix_multiJumpSeq_eq_r2TensorPow (m : ℕ) (hm : 1 ≤ m) :
    genRMatrix (m + 1) (multiJumpSeq m hm) = r2TensorPow m := by
  rw [genRMatrix_succ_eq_r2TensorPow_submatrix]
  ext j i
  simp [genPrefixParity_multiJumpSeq m hm]

/-- Non-degenerate recurrent decomposition of every diagonal unitary $D_{m+1}(\alpha)$ along the
multi-jump fractal sequence `multiJumpSeq m hm` (`parts/Chapter5.tex:1669, 1698`). -/
theorem diagUnitary_succ_eq_multiJumpSeq {m : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsXMatrix X) (α : Fin (2 ^ (m + 1)) → ℝ) :
    let p := (genParamLinearEquiv (multiJumpSeq m hm)
      (genPrefixParity_multiJumpSeq_bijective m hm)).symm α
    diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m p.1) 1 *
        genUTail (m + 1) X (multiJumpSeq m hm) p.2 :=
  diagUnitary_succ_eq_genUTail hX (multiJumpSeq_isEven m hm)
    (genPrefixParity_multiJumpSeq_bijective m hm) α

/-! ### Exact 2-transposition column-permutation bridge and $n = 3$ witness -/

private theorem sum_filter_lt_eq_take_count {α : Type*} [DecidableEq α] {N : ℕ}
    (f : Fin N → α) (q : α) :
    ∀ {r : ℕ}, r ≤ N →
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < r), if f k = q then 1 else 0) =
        ((List.ofFn f).take r).count q
  | 0, _ => by simp
  | r + 1, hr => by
    let rFin : Fin N := ⟨r, hr⟩
    have hfilter : Finset.univ.filter (fun k : Fin N ↦ k.1 < r + 1) =
        insert rFin (Finset.univ.filter (fun k : Fin N ↦ k.1 < r)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, rFin]
      omega
    have hnotmem : rFin ∉ Finset.univ.filter (fun k : Fin N ↦ k.1 < r) := by simp [rFin]
    have hlen : r < (List.ofFn f).length := by simpa using hr
    rw [hfilter, Finset.sum_insert hnotmem,
      sum_filter_lt_eq_take_count f q (Nat.le_of_lt hr),
      List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
      List.count_append, List.getElem_ofFn]
    by_cases hfq : f rFin = q <;> simp [hfq, rFin, add_comm]

private def pbt5ParityFun (i : Fin 16) (q : Fin 4) : Fin 2 :=
  ⟨((([3, 2, 3, 1, 3, 2, 3, 0, 3, 2, 3, 1, 3, 2, 3, 0] :
      List (Fin 4)).take i.1).count q) % 2,
    Nat.mod_lt _ (by decide)⟩

private theorem prefixParity_pbtSeq_five_apply (i : Fin 16) (q : Fin 4) :
    prefixParity (pbtSeq 5 (by decide)) i q = pbt5ParityFun i q := by
  rw [prefixParity_apply]
  apply Fin.ext
  have hfilt : (Finset.univ.filter (· < i) : Finset (Fin 16)) =
      Finset.univ.filter (fun k : Fin 16 ↦ k.1 < i.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  have hsum := sum_filter_lt_eq_take_count (N := 16) (pbtSeq 5 (by decide)) q
    (Nat.le_of_lt i.isLt)
  change (∑ k ∈ Finset.univ.filter (· < i),
      if pbtSeq 5 (by decide) k = q then 1 else 0) % 2 = _
  rw [hfilt, hsum, ofFn_pbtSeq 5 (by decide), pbtList_four_eq]
  rfl

/-- Exact 2-transposition column-permutation realization of `deformedSeq 1`: applying
`Equiv.swap (5 : Fin 16) 7 * Equiv.swap (8 : Fin 16) 10` to the columns of the Perfect Binary Tree
parity diagram `prefixParity (pbtSeq 5 _)` yields `singletonGenSeq (deformedSeq 1)` via
`diagramToGenSeq` (`fig:visual_proof_deform1`, `parts/Chapter5.tex:1175-1294`). -/
theorem diagramToGenSeq_pbtSeq_swap_eq_deformedSeq_one :
    diagramToGenSeq
        (prefixParity (pbtSeq 5 (by decide)) ∘
          (Equiv.swap (5 : Fin 16) 7 * Equiv.swap (8 : Fin 16) 10 : Equiv.Perm (Fin 16))) =
      singletonGenSeq (deformedSeq 1) := by
  funext i
  ext q
  rw [mem_diagramToGenSeq_iff, singletonGenSeq_apply, Finset.mem_singleton,
    Function.comp_apply, Function.comp_apply, prefixParity_pbtSeq_five_apply,
    prefixParity_pbtSeq_five_apply, deformedSeq_apply]
  simp only [deformedList_one]
  fin_cases i <;> fin_cases q <;> decide

/-- Unconditional non-vacuity witness instantiating `multiJumpSeq` and
`diagUnitary_succ_eq_multiJumpSeq` on $m = 2$, $n = 3$ qubits with gate `pauliX`:
`totalGateCount` equals $6$ (strictly exceeding the $2^2 = 4$ minimum), the generalized sign matrix
equals `r2TensorPow 2`, and `diagUnitary 3 α` decomposes along `multiJumpSeq 2` for every phase
vector `α : Fin (2 ^ 3) → ℝ`. -/
theorem witness_multiJumpSeq_decomposition :
    totalGateCount (multiJumpSeq 2 (by decide)) = 6 ∧
      genRMatrix 3 (multiJumpSeq 2 (by decide)) = r2TensorPow 2 ∧
      ∀ α : Fin (2 ^ 3) → ℝ,
        let p := (genParamLinearEquiv (multiJumpSeq 2 (by decide))
          (genPrefixParity_multiJumpSeq_bijective 2 (by decide))).symm α
        diagUnitary 3 α =
          qubitKronecker (diagUnitary 2 p.1) 1 *
            genUTail 3 pauliX (multiJumpSeq 2 (by decide)) p.2 :=
  ⟨totalGateCount_multiJumpSeq 2 (by decide),
    genRMatrix_multiJumpSeq_eq_r2TensorPow 2 (by decide),
    fun α ↦ diagUnitary_succ_eq_multiJumpSeq (m := 2) (by decide) pauliX_isXMatrix α⟩

end Papers.arxiv_2510_11735
