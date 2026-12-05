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

public import «Papers».arxiv_2510_11735.SignMatrix
public import Mathlib.Data.Finset.Sort

/-!
# Generalized Subset Control Sequences, Column Symmetries, and Gate-Count Optimality

This module formalizes the generalized subset control sequences, Mathlib `Finset.noncommProd`
order-independence bridge, column-permutation diagram symmetries, and gate-count lower bound of
Section 5 of M. M. Fedin and A. A. Morozov, *"Mathematical aspects of the decomposition of diagonal
U(N) operators"*, `arXiv:2510.11735v1` (Subsection 5.2, `multiJumpBar` and `multiJumpSeq`, lives
in `Papers.«arxiv-2510.11735».MultiJumpSeq`):
- Generalized control sequences $\widetilde{A}_n$ assigning a finite subset of control wires to each
  recurrent circuit step, the canonical ascending-order product $\prod_{k \in S} L(k)$
  (`controlSetProd`), its order-independence under arbitrary index permutations and Mathlib's
  `Finset.noncommProd` (`controlSetProd_eq_noncommProd`), the generalized tail operator
  $U_{\mathrm{tail}}$ (`eq:U_tail_gen_def`), and the singleton embedding
  $A_n \mapsto \widetilde{A}_n$.
- Generalized even-multiplicity sequences (`IsEvenGenControlSeq`), prefix parities
  (`genPrefixParity`), and sign matrices (`genRMatrix`), together with their Hadamard submatrix
  identity, nonsingularity characterization, all-$\mathbb{N}$ permutation theorem
  (`exists_perm_genRMatrix_all_nat`), orthogonal-scale inverse, and recurrent diagonal unitary
  decomposition (`diagUnitary_succ_eq_genUTail`).
- The column-permutation diagram construction (`diagramToGenSeq`, `fig:diag_column_comm`) mapping
  any parity diagram starting at $0$ to an even generalized control sequence recovering the exact
  diagram parities, and the sharp $2^{n-1}$ lower bound on the total number of $L(k)$ operators
  (`two_pow_le_totalGateCount`) achieved by `pbtSeq`.

## Main declarations

- `Papers.«arxiv-2510.11735».GenControlSeq`: generalized control sequence $\widetilde{A}_n$.
- `Papers.«arxiv-2510.11735».controlSetProd`,
  `Papers.«arxiv-2510.11735».controlSetProd_order_independent`,
  `Papers.«arxiv-2510.11735».controlSetProd_eq_noncommProd`: product $\prod_{k \in S} L(k)$,
  list-permutation order-independence, and `Finset.noncommProd` equivalence.
- `Papers.«arxiv-2510.11735».genUTailStep`, `Papers.«arxiv-2510.11735».genUTail`,
  `Papers.«arxiv-2510.11735».singletonGenSeq`,
  `Papers.«arxiv-2510.11735».genUTail_singletonGenSeq`: generalized tail product and compatibility
  with ordinary control sequences.
- `Papers.«arxiv-2510.11735».IsEvenGenControlSeq`, `Papers.«arxiv-2510.11735».genPrefixParity`,
  `Papers.«arxiv-2510.11735».genRMatrix`,
  `Papers.«arxiv-2510.11735».exists_perm_genRMatrix_all_nat`,
  `Papers.«arxiv-2510.11735».genParamLinearEquiv`,
  `Papers.«arxiv-2510.11735».diagUnitary_succ_eq_genUTail`: generalized sign matrix, all-`ℕ`
  permutation theorem, and recurrent decomposition step.
- `Papers.«arxiv-2510.11735».diagramToGenSeq`, `Papers.«arxiv-2510.11735».diagramToGenSeq_isEven`,
  `Papers.«arxiv-2510.11735».genPrefixParity_diagramToGenSeq`: column-permuted parity diagrams.
- `Papers.«arxiv-2510.11735».totalGateCount`,
  `Papers.«arxiv-2510.11735».two_pow_le_totalGateCount`: gate-count functional and $2^{n-1}$
  optimality lower bound.

## Source correspondence

- Generalized sequence $\widetilde{A}_n$, `eq:U_tail_gen_def`, order-independence, and singleton
  embedding (`parts/Chapter5.tex:1628-1666`): `GenControlSeq`, `controlSetProd`,
  `controlMatrix_list_prod_of_perm`, `controlSetProd_eq_list_prod_of_perm`,
  `controlSetProd_order_independent`, `controlSetProd_eq_noncommProd`, `genUTailStep`, `genUTail`,
  `singletonGenSeq`, `genUTail_singletonGenSeq`, `ofFn_singletonGenSeq_pbtSeq_two`,
  `ofFn_singletonGenSeq_pbtSeq_three`, `ofFn_singletonGenSeq_pbtSeq_four`.
- Generalized sign matrix, column-permutation diagram symmetries (`fig:diag_column_comm`), and
  minimal $L(k)$ gate-count bound (`parts/Chapter5.tex:883-886, 1660-1666`):
  `IsEvenGenControlSeq`, `genPrefixParity`, `genRMatrix`,
  `genRMatrix_succ_eq_r2TensorPow_submatrix`, `isUnit_det_genRMatrix_iff_bijective`,
  `exists_perm_genRMatrix_all_nat`, `genRMatrix_inv_eq_transpose`, `diagUnitary_succ_eq_genUTail`,
  `diagramToGenSeq`, `diagramToGenSeq_isEven`, `genPrefixParity_diagramToGenSeq`,
  `diagramToGenSeq_pbtSeq_comp_perm`, `totalGateCount`, `two_pow_le_totalGateCount`,
  `totalGateCount_singleton_pbtSeq`.

## Formalization notes

None. Subsection 5.2 (`multiJumpBar`, `multiJumpSeq`) lives in
`Papers.«arxiv-2510.11735».MultiJumpSeq`.
-/

public section

namespace Papers.arxiv_2510_11735

open Matrix Complex
open scoped BigOperators Matrix

/-! ### Generalized control sequences $\widetilde{A}_n$ and order-independent control products -/

/-- Generalized control sequence $\widetilde{A}_n$ of $2^{n-1}$ subsets of $\{1, \dots, n - 1\}$
(represented 0-based as `Finset (Fin (n - 1))`, `parts/Chapter5.tex:1634-1639`). -/
abbrev GenControlSeq (n : ℕ) : Type :=
  Fin (2 ^ (n - 1)) → Finset (Fin (n - 1))

/-- Product $\prod_{k \in S} L(k)$ of control operators over a subset `S : Finset (Fin (n - 1))`
of control wires, multiplied in ascending order of `k` (`parts/Chapter5.tex:1641, 1657`). -/
def controlSetProd (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin (n - 1))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((S.sort (· ≤ ·)).map (controlMatrix n X)).prod

theorem controlSetProd_def (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin (n - 1))) :
    controlSetProd n X S = ((S.sort (· ≤ ·)).map (controlMatrix n X)).prod := by
  rfl

/-- Because all control matrices $L(k)$ commute pairwise, the product of $L(k)$ along a list of
control-wire indices is invariant under arbitrary list permutations
(`parts/Chapter5.tex:1651-1658`). -/
theorem controlMatrix_list_prod_of_perm (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    {L₁ L₂ : List (Fin (n - 1))} (h : L₁.Perm L₂) :
    (L₁.map (controlMatrix n X)).prod = (L₂.map (controlMatrix n X)).prod := by
  induction h with
  | nil => rfl
  | cons k _ ih => simp only [List.map_cons, List.prod_cons, ih]
  | swap k₁ k₂ L =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc,
      (controlMatrix_commute n X k₁ k₂).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any list permutation of `S.sort (· ≤ ·)` evaluates to `controlSetProd n X S`
(`parts/Chapter5.tex:1651-1658`). -/
theorem controlSetProd_eq_list_prod_of_perm (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin (n - 1))) {L : List (Fin (n - 1))} (h : L.Perm (S.sort (· ≤ ·))) :
    (L.map (controlMatrix n X)).prod = controlSetProd n X S :=
  controlMatrix_list_prod_of_perm n X h

/-- Order-independence of $\prod_{k \in S} L(k)$: for any duplicate-free list `L` whose elements are
precisely those of `S`, `(L.map (controlMatrix n X)).prod` equals `controlSetProd n X S`
(`parts/Chapter5.tex:1651-1658`). -/
theorem controlSetProd_order_independent (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin (n - 1))) {L : List (Fin (n - 1))} (hnd : L.Nodup)
    (hmem : ∀ k, k ∈ L ↔ k ∈ S) :
    (L.map (controlMatrix n X)).prod = controlSetProd n X S := by
  refine controlSetProd_eq_list_prod_of_perm n X S ?_
  rw [List.perm_ext_iff_of_nodup hnd (S.sort_nodup (· ≤ ·))]
  intro k
  rw [hmem, Finset.mem_sort]

@[simp]
theorem controlSetProd_empty (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    controlSetProd n X ∅ = 1 := by
  simp [controlSetProd]

@[simp]
theorem controlSetProd_singleton (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) :
    controlSetProd n X {k} = controlMatrix n X k := by
  symm
  simpa using controlSetProd_order_independent n X {k} (List.nodup_singleton k) (by simp)

/-- Inserting a fresh control wire `k ∉ S` multiplies `controlSetProd n X S` on the left by
`controlMatrix n X k`. -/
theorem controlSetProd_insert_of_notMem (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    {k : Fin (n - 1)} {S : Finset (Fin (n - 1))} (hk : k ∉ S) :
    controlSetProd n X (insert k S) = controlMatrix n X k * controlSetProd n X S := by
  have hnd : (k :: S.sort (· ≤ ·)).Nodup :=
    List.nodup_cons.mpr ⟨by simpa [Finset.mem_sort] using hk, S.sort_nodup (· ≤ ·)⟩
  have hmem : ∀ q, q ∈ k :: S.sort (· ≤ ·) ↔ q ∈ insert k S := by
    intro q
    simp [Finset.mem_sort]
  rw [← controlSetProd_order_independent n X (insert k S) hnd hmem, List.map_cons,
    List.prod_cons, controlSetProd_def]

/-- Order-independence bridge identifying `controlSetProd n X S` with Mathlib's
`Finset.noncommProd` for pairwise-commuting control matrices `controlMatrix n X`
(`parts/Chapter5.tex:1651-1658`). -/
theorem controlSetProd_eq_noncommProd (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin (n - 1))) :
    controlSetProd n X S =
      S.noncommProd (controlMatrix n X) (fun k _ m _ _ ↦ controlMatrix_commute n X k m) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [controlSetProd_empty]
    exact (Finset.noncommProd_empty _ _).symm
  | @insert k S hk ih =>
    rw [controlSetProd_insert_of_notMem n X hk, ih]
    exact (Finset.noncommProd_insert_of_notMem S k (controlMatrix n X) _ hk).symm

/-- Generalized single-step tail factor
$(I_{2^{n-1}} \otimes D_1(\beta)) \cdot \prod_{k \in S} L(k)$ on $n$ qubits (`eq:U_tail_gen_def`,
`parts/Chapter5.tex:1645-1648`). -/
noncomputable def genUTailStep :
    (n : ℕ) → Matrix (Fin 2) (Fin 2) ℂ → Finset (Fin (n - 1)) → ℝ →
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, _, _, _ => 1
  | m + 1, X, S, β =>
    qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 β) *
      controlSetProd (m + 1) X S

@[simp]
theorem genUTailStep_zero (X : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin 0)) (β : ℝ) :
    genUTailStep 0 X S β = 1 := by
  rfl

@[simp]
theorem genUTailStep_succ {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ) (S : Finset (Fin m)) (β : ℝ) :
    genUTailStep (m + 1) X S β =
      qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 β) *
        controlSetProd (m + 1) X S := by
  rfl

@[simp]
theorem genUTailStep_singleton (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin (n - 1)) (β : ℝ) :
    genUTailStep n X {k} β = uTailStep n X k β := by
  rcases n with _ | m
  · exact k.elim0
  · rw [genUTailStep_succ, controlSetProd_singleton, uTailStep_succ]

/-- Generalized recurrent tail operator
$U_{\mathrm{tail}} = \prod_{i=1}^{2^{n-1}} \bigl((I_{2^{n-1}} \otimes D_1(\beta_i)) \cdot
\prod_{k \in \widetilde{A}_n(i)} L(k)\bigr)$ (`eq:U_tail_gen_def`,
`parts/Chapter5.tex:1645-1648`). -/
noncomputable def genUTail (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (A : GenControlSeq n)
    (β : Fin (2 ^ (n - 1)) → ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn fun i : Fin (2 ^ (n - 1)) ↦ genUTailStep n X (A i) (β i)).prod

theorem genUTail_def (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (A : GenControlSeq n)
    (β : Fin (2 ^ (n - 1)) → ℝ) :
    genUTail n X A β =
      (List.ofFn fun i : Fin (2 ^ (n - 1)) ↦ genUTailStep n X (A i) (β i)).prod := by
  rfl

/-- Canonical singleton embedding $A_n \mapsto \widetilde{A}_n = \{\{A_n(i)\}\}$ viewing an ordinary
control sequence as a generalized control sequence (`parts/Chapter5.tex:1660-1666`). -/
def singletonGenSeq {n : ℕ} (A : ControlSeq n) : GenControlSeq n :=
  fun i ↦ {A i}

theorem singletonGenSeq_def {n : ℕ} (A : ControlSeq n) :
    singletonGenSeq A = fun i ↦ {A i} := by
  rfl

@[simp]
theorem singletonGenSeq_apply {n : ℕ} (A : ControlSeq n) (i : Fin (2 ^ (n - 1))) :
    singletonGenSeq A i = {A i} := by
  rfl

/-- Evaluating `genUTail` on `singletonGenSeq A` recovers `uTail`
(`parts/Chapter5.tex:1660-1666`). -/
@[simp]
theorem genUTail_singletonGenSeq (n : ℕ) (X : Matrix (Fin 2) (Fin 2) ℂ) (A : ControlSeq n)
    (β : Fin (2 ^ (n - 1)) → ℝ) :
    genUTail n X (singletonGenSeq A) β = uTail n X A β := by
  rw [genUTail_def, uTail_def]
  congr 2
  funext i
  exact genUTailStep_singleton n X (A i) (β i)

/-- Singleton embedding of $A_2 = \{1, 1\}$ (`[{0}, {0}]` in 0-based wires,
`parts/Chapter5.tex:1662`). -/
theorem ofFn_singletonGenSeq_pbtSeq_two :
    List.ofFn (singletonGenSeq (pbtSeq 2 (by decide))) = [{0}, {0}] := by
  simp [pbtList_def]

/-- Singleton embedding of $A_3 = \{2, 1, 2, 1\}$ (`[{1}, {0}, {1}, {0}]` in 0-based wires,
`parts/Chapter5.tex:1663`). -/
theorem ofFn_singletonGenSeq_pbtSeq_three :
    List.ofFn (singletonGenSeq (pbtSeq 3 (by decide))) = [{1}, {0}, {1}, {0}] := by
  simp [singletonGenSeq_def, pbtList_def]

/-- Singleton embedding of $A_4 = \{3, 2, 3, 1, 3, 2, 3, 1\}$ (0-based wires,
`parts/Chapter5.tex:1664`). -/
theorem ofFn_singletonGenSeq_pbtSeq_four :
    List.ofFn (singletonGenSeq (pbtSeq 4 (by decide))) =
      [{2}, {1}, {2}, {0}, {2}, {1}, {2}, {0}] := by
  simp [singletonGenSeq_def, pbtList_def]

/-! ### Generalized sign matrix, column-permutation diagrams, and gate-count lower bound -/

/-- Generalized $X$-exponent count $\widetilde{\chi}(\widetilde{A}_n, \rho)_i =
\sum_{q \in \widetilde{A}_n(i)} \rho_q$ on control bitstring $\rho$ at step $i$. -/
def genChiSeq {n : ℕ} (A : GenControlSeq n) (ρ : Fin (n - 1) → Fin 2)
    (i : Fin (2 ^ (n - 1))) : ℕ :=
  ∑ q ∈ A i, (ρ q).1

theorem genChiSeq_def {n : ℕ} (A : GenControlSeq n) (ρ : Fin (n - 1) → Fin 2) :
    genChiSeq A ρ = fun i ↦ ∑ q ∈ A i, (ρ q).1 := by
  rfl

@[simp]
theorem genChiSeq_apply {n : ℕ} (A : GenControlSeq n) (ρ : Fin (n - 1) → Fin 2)
    (i : Fin (2 ^ (n - 1))) :
    genChiSeq A ρ i = ∑ q ∈ A i, (ρ q).1 := by
  rfl

/-- On `singletonGenSeq A`, the generalized $X$-exponent count `genChiSeq` agrees with `chiSeq`. -/
theorem genChiSeq_singleton {n : ℕ} (A : ControlSeq n) (ρ : Fin (n - 1) → Fin 2)
    (i : Fin (2 ^ (n - 1))) :
    genChiSeq (singletonGenSeq A) ρ i = chiSeq A ρ i := by
  simp [genChiSeq]

/-- Even-multiplicity condition on a generalized control sequence $\widetilde{A}_n$: every control
wire $q \in \{1, \dots, n - 1\}$ appears in an even number of sets $\widetilde{A}_n(i)$. -/
def IsEvenGenControlSeq {n : ℕ} (A : GenControlSeq n) : Prop :=
  ∀ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if q ∈ A i then 1 else 0) % 2 = 0

@[simp]
theorem isEvenGenControlSeq_iff {n : ℕ} (A : GenControlSeq n) :
    IsEvenGenControlSeq A ↔
      ∀ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if q ∈ A i then 1 else 0) % 2 = 0 :=
  Iff.rfl

/-- `singletonGenSeq A` satisfies `IsEvenGenControlSeq` if and only if `A` satisfies
`IsEvenControlSeq`. -/
theorem isEvenGenControlSeq_singleton {n : ℕ} (A : ControlSeq n) :
    IsEvenGenControlSeq (singletonGenSeq A) ↔ IsEvenControlSeq A := by
  have hsum : ∀ q : Fin (n - 1),
      (∑ i : Fin (2 ^ (n - 1)), if q ∈ ({A i} : Finset (Fin (n - 1))) then 1 else 0) =
        ∑ i : Fin (2 ^ (n - 1)), if A i = q then 1 else 0 := fun q ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [eq_comm]
  simp_rw [isEvenGenControlSeq_iff, singletonGenSeq_apply, hsum, isEvenControlSeq_iff]

/-- Prefix-count parity modulo $2$ of control wire `q` across steps `k < i` in a generalized
control sequence $\widetilde{A}_n$ (`parts/Chapter5.tex:883-884, 1630`). -/
def genPrefixParity {n : ℕ} (A : GenControlSeq n) (i : Fin (2 ^ (n - 1))) (q : Fin (n - 1)) :
    Fin 2 :=
  ⟨(∑ k ∈ Finset.univ.filter (· < i), if q ∈ A k then 1 else 0) % 2,
    Nat.mod_lt _ (by decide)⟩

theorem genPrefixParity_def {n : ℕ} (A : GenControlSeq n) (i : Fin (2 ^ (n - 1))) :
    genPrefixParity A i = fun q ↦
      ⟨(∑ k ∈ Finset.univ.filter (· < i), if q ∈ A k then 1 else 0) % 2,
        Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem genPrefixParity_apply {n : ℕ} (A : GenControlSeq n) (i : Fin (2 ^ (n - 1)))
    (q : Fin (n - 1)) :
    genPrefixParity A i q =
      ⟨(∑ k ∈ Finset.univ.filter (· < i), if q ∈ A k then 1 else 0) % 2,
        Nat.mod_lt _ (by decide)⟩ := by
  rfl

@[simp]
theorem genPrefixParity_zero {m : ℕ} (A : GenControlSeq (m + 1)) :
    genPrefixParity A 0 = 0 := by
  ext q
  simp

@[simp]
theorem genPrefixParity_singleton {n : ℕ} (A : ControlSeq n) :
    genPrefixParity (singletonGenSeq A) = prefixParity A := by
  ext i q
  simp [eq_comm]

/-- Generalized $2^{n-1} \times 2^{n-1}$ sign matrix $\widetilde{r}_n$ associated to a generalized
control sequence $\widetilde{A}_n$. -/
def genRMatrix (n : ℕ) (A : GenControlSeq n) :
    Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℝ :=
  Matrix.of fun j i ↦
    (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), genChiSeq A ((bitsEquiv (n - 1)).symm j) k)

theorem genRMatrix_def (n : ℕ) (A : GenControlSeq n) :
    genRMatrix n A =
      Matrix.of fun j i ↦
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i),
          genChiSeq A ((bitsEquiv (n - 1)).symm j) k) := by
  rfl

@[simp]
theorem genRMatrix_apply (n : ℕ) (A : GenControlSeq n) (j i : Fin (2 ^ (n - 1))) :
    genRMatrix n A j i =
      (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i),
        genChiSeq A ((bitsEquiv (n - 1)).symm j) k) := by
  rfl

@[simp]
theorem genRMatrix_singleton (n : ℕ) (A : ControlSeq n) :
    genRMatrix n (singletonGenSeq A) = rMatrix n A := by
  ext j i
  simp

private theorem split_block_mul_apply {m : ℕ}
    {M₁ M₂ : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ}
    {B₁ B₂ : (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : ∀ ρ σ b₁ b₂,
      M₁ (qubitSplitEquiv m (bitsEquiv m ρ, b₁)) (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
        (if ρ = σ then (1 : ℂ) else 0) * B₁ ρ b₁ b₂)
    (h₂ : ∀ ρ σ b₁ b₂,
      M₂ (qubitSplitEquiv m (bitsEquiv m ρ, b₁)) (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
        (if ρ = σ then (1 : ℂ) else 0) * B₂ ρ b₁ b₂)
    (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    (M₁ * M₂)
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * (B₁ ρ * B₂ ρ) b₁ b₂ := by
  rw [Matrix.mul_apply, ← (qubitSplitEquiv m).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (bitsEquiv m ρ)]
  · simp_rw [h₁, h₂]
    by_cases hρσ : ρ = σ <;> simp [hρσ, Matrix.mul_apply]
  · intro j _ hj
    obtain ⟨τ, rfl⟩ := (bitsEquiv m).surjective j
    have hρτ : ρ ≠ τ := fun h ↦ hj (congr_arg (bitsEquiv m) h).symm
    simp [h₁, hρτ]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private theorem split_block_one_apply {m : ℕ} (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ)
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) b₁ b₂ := by
  by_cases hρσ : ρ = σ
  · subst hρσ
    by_cases hb : b₁ = b₂
    · subst hb; simp
    · have hne : qubitSplitEquiv m (bitsEquiv m ρ, b₁) ≠
          qubitSplitEquiv m (bitsEquiv m ρ, b₂) :=
        fun h ↦ hb (Prod.mk.inj ((qubitSplitEquiv m).injective h)).2
      simp [Matrix.one_apply_ne hb, Matrix.one_apply_ne hne]
  · have hne : qubitSplitEquiv m (bitsEquiv m ρ, b₁) ≠
        qubitSplitEquiv m (bitsEquiv m σ, b₂) :=
      fun h ↦ hρσ ((bitsEquiv m).injective
        (Prod.mk.inj ((qubitSplitEquiv m).injective h)).1)
    simp [hρσ, Matrix.one_apply_ne hne]

/-- Block-diagonal action of `controlSetProd (m + 1) X S` on split control-and-target qubit
coordinates: on control bitstring `ρ`, the product $\prod_{q \in S} L(q)$ acts on the target qubit
as $X^{\sum_{q \in S} \rho_q}$. -/
theorem controlSetProd_succ_apply_split {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin m)) (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    controlSetProd (m + 1) X S
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * (X ^ (∑ q ∈ S, (ρ q).1)) b₁ b₂ := by
  induction S using Finset.induction_on generalizing ρ σ b₁ b₂ with
  | empty =>
    rw [controlSetProd_empty (m + 1) X, Finset.sum_empty, pow_zero]
    exact split_block_one_apply ρ σ b₁ b₂
  | @insert k S hk ih =>
    rw [controlSetProd_insert_of_notMem (m + 1) X hk,
      split_block_mul_apply (controlMatrix_succ_apply_split X k) ih, ← pow_add,
      Finset.sum_insert hk]

/-- Block-diagonal action of a single generalized tail step `genUTailStep (m + 1) X S β` on split
control-and-target qubit coordinates. -/
theorem genUTailStep_succ_apply_split {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Finset (Fin m)) (β : ℝ) (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    genUTailStep (m + 1) X S β
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) * (diagSU2 β * X ^ (∑ q ∈ S, (ρ q).1)) b₁ b₂ := by
  have hdiag : ∀ (τ₁ τ₂ : Fin m → Fin 2) (c₁ c₂ : Fin 2),
      qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (diagSU2 β)
        (qubitSplitEquiv m (bitsEquiv m τ₁, c₁))
        (qubitSplitEquiv m (bitsEquiv m τ₂, c₂)) =
        (if τ₁ = τ₂ then (1 : ℂ) else 0) * diagSU2 β c₁ c₂ := by
    intro τ₁ τ₂ c₁ c₂
    simp [Matrix.one_apply, (bitsEquiv m).injective.eq_iff]
  rw [genUTailStep_succ]
  exact split_block_mul_apply hdiag (controlSetProd_succ_apply_split X S) ρ σ b₁ b₂

private theorem split_block_ofFn_prod_apply {m : ℕ} :
    ∀ {N : ℕ} (M : Fin N → Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ)
      (B : Fin N → (Fin m → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i : Fin N, ∀ ρ σ b₁ b₂,
        M i (qubitSplitEquiv m (bitsEquiv m ρ, b₁)) (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
          (if ρ = σ then (1 : ℂ) else 0) * B i ρ b₁ b₂) →
      ∀ ρ σ b₁ b₂,
        (List.ofFn M).prod
          (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
          (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
          (if ρ = σ then (1 : ℂ) else 0) * ((List.ofFn fun i ↦ B i ρ).prod) b₁ b₂
  | 0, _, _, _, ρ, σ, b₁, b₂ => split_block_one_apply ρ σ b₁ b₂
  | _ + 1, M, B, hall, ρ, σ, b₁, b₂ => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact split_block_mul_apply (hall 0)
      (split_block_ofFn_prod_apply (fun i ↦ M i.succ) (fun i ↦ B i.succ) fun i ↦ hall i.succ)
      ρ σ b₁ b₂

/-- Explicit entry formula for `genUTail (m + 1) X A β` on split control-and-target qubit
coordinates (`eq:U_tail_gen_def`). -/
theorem genUTail_succ_apply_split {m : ℕ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (A : GenControlSeq (m + 1)) (β : Fin (2 ^ m) → ℝ)
    (ρ σ : Fin m → Fin 2) (b₁ b₂ : Fin 2) :
    genUTail (m + 1) X A β
      (qubitSplitEquiv m (bitsEquiv m ρ, b₁))
      (qubitSplitEquiv m (bitsEquiv m σ, b₂)) =
      (if ρ = σ then (1 : ℂ) else 0) *
        ((List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ genChiSeq A ρ i).prod) b₁ b₂ :=
  split_block_ofFn_prod_apply
    (fun i : Fin (2 ^ m) ↦ genUTailStep (m + 1) X (A i) (β i))
    (fun (i : Fin (2 ^ m)) τ ↦ diagSU2 (β i) * X ^ genChiSeq A τ i)
    (fun i ↦ genUTailStep_succ_apply_split X (A i) (β i)) ρ σ b₁ b₂

/-- Under `IsEvenGenControlSeq A`, the total exponent sum
$\sum_i \widetilde{\chi}(\widetilde{A}_n, \rho)_i$ is even for every control bitstring $\rho$. -/
theorem genChiSeq_sum_mod_two_eq_zero {n : ℕ} {A : GenControlSeq n}
    (hEven : IsEvenGenControlSeq A) (ρ : Fin (n - 1) → Fin 2) :
    (∑ i : Fin (2 ^ (n - 1)), genChiSeq A ρ i) % 2 = 0 := by
  have hfiber : (∑ i : Fin (2 ^ (n - 1)), genChiSeq A ρ i) =
      ∑ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if q ∈ A i then 1 else 0) * (ρ q).1 := by
    calc
      (∑ i : Fin (2 ^ (n - 1)), genChiSeq A ρ i)
          = ∑ i : Fin (2 ^ (n - 1)), ∑ q : Fin (n - 1),
              (if q ∈ A i then 1 else 0) * (ρ q).1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [genChiSeq_apply, ite_mul]
      _ = ∑ q : Fin (n - 1), (∑ i : Fin (2 ^ (n - 1)), if q ∈ A i then 1 else 0) * (ρ q).1 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hfiber]
  refine Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun q _ ↦ ?_)
  exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero (hEven q)) _

/-- Under `IsXMatrix X` and `IsEvenGenControlSeq A`, the generalized tail operator `genUTail`
equals `blockDiagSU2 m (genRMatrix (m + 1) A *ᵥ β)` (`eq:U_tail_gen_def`). -/
theorem genUTail_succ_eq_blockDiagSU2_genRMatrix {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : GenControlSeq (m + 1)} (hEven : IsEvenGenControlSeq A)
    (β : Fin (2 ^ m) → ℝ) :
    genUTail (m + 1) X A β = blockDiagSU2 m (genRMatrix (m + 1) A *ᵥ β) := by
  ext p q
  obtain ⟨⟨j₁, b₁⟩, rfl⟩ := (qubitSplitEquiv m).surjective p
  obtain ⟨⟨j₂, b₂⟩, rfl⟩ := (qubitSplitEquiv m).surjective q
  obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j₁
  obtain ⟨σ, rfl⟩ := (bitsEquiv m).surjective j₂
  have hmod : (∑ i : Fin (2 ^ m), genChiSeq A ρ i) % 2 = 0 :=
    genChiSeq_sum_mod_two_eq_zero hEven ρ
  have hprod : (List.ofFn fun i : Fin (2 ^ m) ↦ diagSU2 (β i) * X ^ genChiSeq A ρ i).prod =
      diagSU2 (∑ i : Fin (2 ^ m),
        (-1 : ℝ) ^ (∑ k ∈ Finset.univ.filter (· < i), genChiSeq A ρ k) * β i) := by
    rw [prod_diagSU2_mul_pow_isXMatrix hX β (genChiSeq A ρ), hmod, pow_zero, mul_one]
  rw [genUTail_succ_apply_split, hprod, blockDiagSU2_apply_split]
  simp only [(bitsEquiv m).injective.eq_iff, Matrix.mulVec, dotProduct, genRMatrix_apply]
  have hsymm : (bitsEquiv (m + 1 - 1)).symm (bitsEquiv m ρ) = ρ :=
    (bitsEquiv m).symm_apply_apply ρ
  rw [hsymm]
  rfl

private theorem neg_one_pow_mod_two (s : ℕ) :
    (-1 : ℝ) ^ s = (-1 : ℝ) ^ (s % 2) := by
  conv_lhs => rw [← Nat.div_add_mod s 2]
  rw [pow_add, pow_mul]
  norm_num

/-- Column-selection identity for generalized control sequences: column `i` of
`genRMatrix (m + 1) A` equals column `bitsEquiv m (genPrefixParity A i)` of `r2TensorPow m`
(`eq:general_from_core`, `parts/Chapter5.tex:883-884`). -/
theorem genRMatrix_succ_eq_r2TensorPow_submatrix (m : ℕ) (A : GenControlSeq (m + 1)) :
    genRMatrix (m + 1) A =
      (r2TensorPow m).submatrix id (fun i ↦ bitsEquiv m (genPrefixParity A i)) := by
  ext j i
  obtain ⟨ρ, rfl⟩ := (bitsEquiv m).surjective j
  have hsymm : (bitsEquiv (m + 1 - 1)).symm (bitsEquiv m ρ) = ρ :=
    (bitsEquiv m).symm_apply_apply ρ
  simp only [genRMatrix_apply, hsymm, Matrix.submatrix_apply, id_eq, r2TensorPow_bitsEquiv_apply]
  let s : Finset (Fin (2 ^ m)) := Finset.univ.filter (· < i)
  have hfiber : (∑ k ∈ s, genChiSeq A ρ k) =
      ∑ q : Fin m, (ρ q).1 * (∑ k ∈ s, if q ∈ A k then 1 else 0) := by
    calc
      (∑ k ∈ s, genChiSeq A ρ k)
          = ∑ k ∈ s, ∑ q : Fin m, (ρ q).1 * (if q ∈ A k then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [genChiSeq_apply, mul_ite]
      _ = ∑ q : Fin m, (ρ q).1 * (∑ k ∈ s, if q ∈ A k then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
  change (-1 : ℝ) ^ (∑ k ∈ s, genChiSeq A ρ k) = _
  rw [hfiber, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [pow_mul', neg_one_pow_mod_two (∑ k ∈ s, if q ∈ A k then 1 else 0), ← pow_mul']
  rfl

private theorem bijective_of_injective_genPrefixParity {m : ℕ} {A : GenControlSeq (m + 1)}
    (hinj : Function.Injective (genPrefixParity A)) :
    Function.Bijective (genPrefixParity A) := by
  have hbij : Function.Bijective ((bitsEquiv m) ∘ genPrefixParity A) :=
    Finite.injective_iff_bijective.mp ((bitsEquiv m).injective.comp hinj)
  exact ⟨hinj, fun ρ ↦ let ⟨i, hi⟩ := hbij.2 (bitsEquiv m ρ); ⟨i, (bitsEquiv m).injective hi⟩⟩

/-- Nonsingularity characterization: `genRMatrix (m + 1) A` has invertible determinant if and only
if `genPrefixParity A` is bijective (`parts/Chapter5.tex:883-884`). -/
theorem isUnit_det_genRMatrix_iff_bijective (m : ℕ) (A : GenControlSeq (m + 1)) :
    IsUnit (genRMatrix (m + 1) A).det ↔ Function.Bijective (genPrefixParity A) := by
  constructor
  · intro hdet
    refine bijective_of_injective_genPrefixParity fun i₁ i₂ heq ↦ ?_
    by_contra hne
    have hzero : (genRMatrix (m + 1) A).det = 0 := by
      refine Matrix.det_zero_of_column_eq hne fun j ↦ ?_
      rw [genRMatrix_succ_eq_r2TensorPow_submatrix]
      simp [heq]
    rw [hzero] at hdet
    exact not_isUnit_zero hdet
  · intro hbij
    let σ : Equiv.Perm (Fin (2 ^ m)) :=
      (Equiv.ofBijective (genPrefixParity A) hbij).trans (bitsEquiv m)
    have hσ : genRMatrix (m + 1) A = (r2TensorPow m).submatrix id σ :=
      genRMatrix_succ_eq_r2TensorPow_submatrix m A
    rw [hσ]
    have hmul := congr_arg Matrix.det
      (r2TensorPow_submatrix_mul_transpose m (Equiv.refl _) σ)
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    exact IsUnit.of_mul_eq_one _ hmul

/-- For every $n : \mathbb{N}$ (covering both the $n = 0$ single-qubit case via `fun _ ↦ ∅` and
$n \ge 1$ via `singletonGenSeq (pbtSeq (n + 1) _)`), there exists an even generalized control
sequence `A : GenControlSeq (n + 1)` whose sign matrix `genRMatrix (n + 1) A` is a column
permutation of `r2TensorPow n` (`parts/Chapter5.tex:883-884, 1660-1666`). -/
theorem exists_perm_genRMatrix_all_nat (n : ℕ) :
    ∃ (A : GenControlSeq (n + 1)) (σ : Equiv.Perm (Fin (2 ^ n))),
      IsEvenGenControlSeq A ∧ genRMatrix (n + 1) A = (r2TensorPow n).submatrix id σ := by
  rcases n with _ | m
  · refine ⟨fun _ ↦ ∅, Equiv.refl _, fun q ↦ q.elim0, ?_⟩
    ext j i
    fin_cases j
    fin_cases i
    simp [r2TensorPow_zero]
  · obtain ⟨σ, hσ⟩ := exists_perm_rMatrix_pbtSeq (m + 1) (by omega)
    have hEven : IsEvenGenControlSeq (singletonGenSeq (pbtSeq (m + 2) (by omega))) :=
      (isEvenGenControlSeq_singleton _).mpr (pbtSeq_isEvenControlSeq (m + 2) (by omega))
    exact ⟨singletonGenSeq (pbtSeq (m + 2) (by omega)), σ, hEven,
      by simpa [genRMatrix_singleton] using hσ⟩

/-- Right-inverse identity $\widetilde{r}_{n+1} (2^{-n} \widetilde{r}_{n+1}^{\mathsf{T}}) = I_{2^n}$
for any generalized control sequence with bijective `genPrefixParity`. -/
theorem genRMatrix_mul_transpose {n : ℕ} {A : GenControlSeq (n + 1)}
    (hbij : Function.Bijective (genPrefixParity A)) :
    genRMatrix (n + 1) A * ((1 / 2 ^ n : ℝ) • (genRMatrix (n + 1) A)ᵀ) = 1 := by
  let σ : Equiv.Perm (Fin (2 ^ n)) :=
    (Equiv.ofBijective (genPrefixParity A) hbij).trans (bitsEquiv n)
  have hσ : genRMatrix (n + 1) A = (r2TensorPow n).submatrix id σ :=
    genRMatrix_succ_eq_r2TensorPow_submatrix n A
  rw [hσ]
  exact r2TensorPow_submatrix_mul_transpose n (Equiv.refl _) σ

/-- Left-inverse identity $(2^{-n} \widetilde{r}_{n+1}^{\mathsf{T}}) \widetilde{r}_{n+1} = I_{2^n}$
for any generalized control sequence with bijective `genPrefixParity`. -/
theorem genRMatrix_transpose_mul {n : ℕ} {A : GenControlSeq (n + 1)}
    (hbij : Function.Bijective (genPrefixParity A)) :
    ((1 / 2 ^ n : ℝ) • (genRMatrix (n + 1) A)ᵀ) * genRMatrix (n + 1) A = 1 := by
  let σ : Equiv.Perm (Fin (2 ^ n)) :=
    (Equiv.ofBijective (genPrefixParity A) hbij).trans (bitsEquiv n)
  have hσ : genRMatrix (n + 1) A = (r2TensorPow n).submatrix id σ :=
    genRMatrix_succ_eq_r2TensorPow_submatrix n A
  rw [hσ]
  exact r2TensorPow_submatrix_transpose_mul n (Equiv.refl _) σ

/-- Orthogonal-scale inverse $\widetilde{r}_{n+1}^{-1} = 2^{-n} \widetilde{r}_{n+1}^{\mathsf{T}}$
for any generalized control sequence with bijective `genPrefixParity`. -/
theorem genRMatrix_inv_eq_transpose {n : ℕ} {A : GenControlSeq (n + 1)}
    (hbij : Function.Bijective (genPrefixParity A)) :
    (genRMatrix (n + 1) A)⁻¹ = (1 / 2 ^ n : ℝ) • (genRMatrix (n + 1) A)ᵀ :=
  Matrix.inv_eq_right_inv (genRMatrix_mul_transpose hbij)

/-- Linear parameter equivalence $(\bar{\alpha}, \beta) \mapsto
\bar{\alpha} \otimes [1, 1] + (\widetilde{r}_{m+1} \beta) \otimes [1, -1]$ for any generalized
control sequence with bijective `genPrefixParity`. -/
noncomputable def genParamLinearEquiv {m : ℕ} (A : GenControlSeq (m + 1))
    (hbij : Function.Bijective (genPrefixParity A)) :
    ((Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) ≃ₗ[ℝ] (Fin (2 ^ (m + 1)) → ℝ) :=
  ((LinearEquiv.refl ℝ (Fin (2 ^ m) → ℝ)).prodCongr
    { toFun := fun β ↦ genRMatrix (m + 1) A *ᵥ β
      map_add' := fun β₁ β₂ ↦ Matrix.mulVec_add _ β₁ β₂
      map_smul' := fun c β ↦ by simp [Matrix.mulVec_smul]
      invFun := fun γ ↦ (1 / 2 ^ m : ℝ) • ((genRMatrix (m + 1) A)ᵀ *ᵥ γ)
      left_inv := fun β ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.smul_mul,
          genRMatrix_transpose_mul hbij, Matrix.one_mulVec]
      right_inv := fun γ ↦ by
        dsimp only
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← Matrix.mul_smul,
          genRMatrix_mul_transpose hbij, Matrix.one_mulVec] }).trans
    (halfSumDiffEquiv m)

@[simp]
theorem genParamLinearEquiv_apply {m : ℕ} (A : GenControlSeq (m + 1))
    (hbij : Function.Bijective (genPrefixParity A))
    (p : (Fin (2 ^ m) → ℝ) × (Fin (2 ^ m) → ℝ)) :
    genParamLinearEquiv A hbij p = halfSumDiffEquiv m (p.1, genRMatrix (m + 1) A *ᵥ p.2) := by
  rfl

@[simp]
theorem genParamLinearEquiv_symm_apply {m : ℕ} (A : GenControlSeq (m + 1))
    (hbij : Function.Bijective (genPrefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    (genParamLinearEquiv A hbij).symm α =
      (((halfSumDiffEquiv m).symm α).1,
        (1 / 2 ^ m : ℝ) • ((genRMatrix (m + 1) A)ᵀ *ᵥ ((halfSumDiffEquiv m).symm α).2)) := by
  rfl

/-- Generalized recurrent decomposition theorem: for any gate $X$ satisfying `IsXMatrix X` and any
generalized control sequence $\widetilde{A}_{m+1}$ satisfying `IsEvenGenControlSeq A` and
`Function.Bijective (genPrefixParity A)`, every diagonal unitary $D_{m+1}(\alpha)$ decomposes as
$(D_m(\bar{\alpha}) \otimes I_2) \cdot U_{\mathrm{tail}}(\widetilde{A}_{m+1}, \beta)$ at
$(\bar{\alpha}, \beta) = \mathcal{L}^{-1}(\alpha)$ (`parts/Chapter5.tex:883-884, 1630-1648`). -/
theorem diagUnitary_succ_eq_genUTail {m : ℕ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : IsXMatrix X) {A : GenControlSeq (m + 1)} (hEven : IsEvenGenControlSeq A)
    (hbij : Function.Bijective (genPrefixParity A)) (α : Fin (2 ^ (m + 1)) → ℝ) :
    let p := (genParamLinearEquiv A hbij).symm α
    diagUnitary (m + 1) α =
      qubitKronecker (diagUnitary m p.1) 1 * genUTail (m + 1) X A p.2 := by
  intro p
  have hp : genParamLinearEquiv A hbij (p.1, p.2) = α :=
    (genParamLinearEquiv A hbij).apply_symm_apply α
  rw [genUTail_succ_eq_blockDiagSU2_genRMatrix hX hEven p.2,
    qubitKronecker_diagUnitary_mul_blockDiagSU2, ← genParamLinearEquiv_apply A hbij (p.1, p.2), hp]

/-- Generalized jump sequence $\widetilde{A}_{m+1}$ induced by a column-wise parity diagram
`P : Fin (2 ^ m) → (Fin m → Fin 2)`: wire `q` belongs to step `i` if and only if bit `q` flips
between column `i` and cyclic successor column `(i + 1) mod 2^m` (`fig:diag_column_comm`,
`parts/Chapter5.tex:883-884`). -/
def diagramToGenSeq {m : ℕ} (P : Fin (2 ^ m) → (Fin m → Fin 2)) : GenControlSeq (m + 1) :=
  fun i ↦ Finset.univ.filter fun q ↦
    P i q ≠ P ⟨(i.1 + 1) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ q

@[simp]
theorem mem_diagramToGenSeq_iff {m : ℕ} (P : Fin (2 ^ m) → (Fin m → Fin 2))
    (i : Fin (2 ^ m)) (q : Fin m) :
    q ∈ diagramToGenSeq P i ↔
      P i q ≠ P ⟨(i.1 + 1) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ q := by
  simp [diagramToGenSeq]

private theorem fin2_ite_ne_mod_two (a b : Fin 2) :
    (if a ≠ b then 1 else 0) % 2 = (a.1 + b.1) % 2 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem diagramToGenSeq_prefix_mod_two {m : ℕ}
    (P : Fin (2 ^ m) → (Fin m → Fin 2)) (q : Fin m) :
    ∀ {r : ℕ} (hr : r < 2 ^ m),
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ m) ↦ k.1 < r),
        if q ∈ diagramToGenSeq P k then 1 else 0) % 2 =
        ((P ⟨0, Nat.two_pow_pos m⟩ q).1 + (P ⟨r, hr⟩ q).1) % 2
  | 0, hr => by
    have h0 : (Finset.univ.filter fun k : Fin (2 ^ m) ↦ k.1 < 0) = ∅ := by simp
    rw [h0, Finset.sum_empty]
    have heq : (⟨0, hr⟩ : Fin (2 ^ m)) = ⟨0, Nat.two_pow_pos m⟩ := rfl
    rw [heq]
    omega
  | r + 1, hr => by
    have hr0 : r < 2 ^ m := Nat.lt_of_succ_lt hr
    have hfilter : (Finset.univ.filter fun k : Fin (2 ^ m) ↦ k.1 < r + 1) =
        insert ⟨r, hr0⟩ (Finset.univ.filter fun k : Fin (2 ^ m) ↦ k.1 < r) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨r, hr0⟩ : Fin (2 ^ m)) ∉
        Finset.univ.filter fun k : Fin (2 ^ m) ↦ k.1 < r := by
      simp
    have hnext : (⟨(r + 1) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) =
        ⟨r + 1, hr⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hr
    rw [hfilter, Finset.sum_insert hnotmem, Nat.add_mod, diagramToGenSeq_prefix_mod_two P q hr0]
    simp only [mem_diagramToGenSeq_iff, hnext, fin2_ite_ne_mod_two]
    omega

/-- Every parity diagram `P : Fin (2 ^ m) → (Fin m → Fin 2)` induces an even generalized control
sequence (`fig:diag_column_comm`, `parts/Chapter5.tex:883-884`). -/
theorem diagramToGenSeq_isEven {m : ℕ} (P : Fin (2 ^ m) → (Fin m → Fin 2)) :
    IsEvenGenControlSeq (diagramToGenSeq P) := by
  intro (q : Fin m)
  change (∑ k : Fin (2 ^ m), if q ∈ diagramToGenSeq P k then 1 else 0) % 2 = 0
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hpos1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt hpos (by decide)
  have huniv : (Finset.univ : Finset (Fin (2 ^ m))) =
      insert ⟨2 ^ m - 1, hlt⟩ (Finset.univ.filter fun k : Fin (2 ^ m) ↦ k.1 < 2 ^ m - 1) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]
    exact (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt)).symm
  have hnotmem : (⟨2 ^ m - 1, hlt⟩ : Fin (2 ^ m)) ∉
      Finset.univ.filter fun k : Fin (2 ^ m) ↦ k.1 < 2 ^ m - 1 := by
    simp
  have hwrap : (⟨(2 ^ m - 1 + 1) % 2 ^ m, Nat.mod_lt _ hpos⟩ : Fin (2 ^ m)) = ⟨0, hpos⟩ := by
    apply Fin.ext
    dsimp only
    have hsucc : 2 ^ m - 1 + 1 = 2 ^ m := by omega
    rw [hsucc, Nat.mod_self]
  rw [huniv, Finset.sum_insert hnotmem, Nat.add_mod, diagramToGenSeq_prefix_mod_two P q hlt]
  simp only [mem_diagramToGenSeq_iff, hwrap, fin2_ite_ne_mod_two]
  omega

/-- For any parity diagram `P` initialized at `P 0 = 0`, the prefix parities of
`diagramToGenSeq P` recover `P` identically (`fig:diag_column_comm`,
`parts/Chapter5.tex:883-884`). -/
theorem genPrefixParity_diagramToGenSeq {m : ℕ} {P : Fin (2 ^ m) → (Fin m → Fin 2)}
    (hP0 : P ⟨0, pow_pos (by decide) m⟩ = 0) :
    genPrefixParity (diagramToGenSeq P) = P := by
  ext (i : Fin (2 ^ m)) (q : Fin m)
  have hmod := diagramToGenSeq_prefix_mod_two P q i.isLt
  have h0 : (P ⟨0, Nat.two_pow_pos m⟩ q).1 = 0 := by
    have heq : (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m)) = ⟨0, pow_pos (by decide) m⟩ := rfl
    rw [heq, hP0]
    rfl
  simp only [genPrefixParity_apply, Fin.lt_def]
  change (∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ m) ↦ k.1 < i.1),
      if q ∈ diagramToGenSeq P k then 1 else 0) % 2 = (P i q).1
  rw [hmod, h0, zero_add]
  exact Nat.mod_eq_of_lt (P i q).isLt

/-- Permuting the non-zero columns of any bijective parity diagram produces a non-degenerate
generalized control sequence with bijective `genPrefixParity` (`fig:diag_column_comm`,
`parts/Chapter5.tex:883-884`). -/
theorem genPrefixParity_diagramToGenSeq_bijective {m : ℕ} {P : Fin (2 ^ m) → (Fin m → Fin 2)}
    (hP0 : P ⟨0, pow_pos (by decide) m⟩ = 0) (hbij : Function.Bijective P) :
    Function.Bijective (genPrefixParity (diagramToGenSeq P)) := by
  rwa [genPrefixParity_diagramToGenSeq hP0]

/-- Permuting the non-zero columns of the Perfect Binary Tree diagram `prefixParity (pbtSeq ...)`
by any permutation `σ` fixing column `0` yields an even generalized control sequence with
bijective `genPrefixParity` (`fig:diag_column_comm`, `parts/Chapter5.tex:883-884`). -/
theorem diagramToGenSeq_pbtSeq_comp_perm {m : ℕ} (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin (2 ^ m))) (hσ : σ ⟨0, pow_pos (by decide) m⟩ = 0) :
    let A := diagramToGenSeq (prefixParity (pbtSeq (m + 1) (by omega)) ∘ σ)
    IsEvenGenControlSeq A ∧ Function.Bijective (genPrefixParity A) := by
  refine ⟨diagramToGenSeq_isEven _, genPrefixParity_diagramToGenSeq_bijective ?_ ?_⟩
  · simp only [Function.comp_apply, hσ]
    rw [← genPrefixParity_singleton, genPrefixParity_zero]
  · exact (prefixParity_pbtSeq_bijective m hm).comp σ.bijective

/-- Total number $\sum_{i=1}^{2^{n-1}} |\widetilde{A}_n(i)|$ of control gates $L(k)$ across all
steps of a generalized control sequence (`parts/Chapter5.tex:885, 1698`). -/
def totalGateCount {n : ℕ} (A : GenControlSeq n) : ℕ :=
  ∑ i : Fin (2 ^ (n - 1)), (A i).card

theorem totalGateCount_def {n : ℕ} (A : GenControlSeq n) :
    totalGateCount A = ∑ i : Fin (2 ^ (n - 1)), (A i).card := by
  rfl

@[simp]
theorem totalGateCount_singleton {n : ℕ} (A : ControlSeq n) :
    totalGateCount (singletonGenSeq A) = 2 ^ (n - 1) := by
  simp [totalGateCount]

/-- In any non-degenerate even generalized control sequence $\widetilde{A}_{m+1}$ with $m \ge 1$,
every step `i` contains at least one control gate (`parts/Chapter5.tex:885`). -/
theorem nonempty_step_of_even_of_bijective {m : ℕ} (hm : 1 ≤ m) {A : GenControlSeq (m + 1)}
    (hEven : IsEvenGenControlSeq A) (hbij : Function.Bijective (genPrefixParity A))
    (i : Fin (2 ^ m)) :
    (A i).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hempty
  by_cases hi : i.1 + 1 < 2 ^ m
  · let i' : Fin (2 ^ m) := ⟨i.1 + 1, hi⟩
    have hfilter : Finset.univ.filter (· < i') = insert i (Finset.univ.filter (· < i)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.ext_iff, i']
      omega
    have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
    have heq : genPrefixParity A i' = genPrefixParity A i := by
      ext (q : Fin m)
      change (∑ k ∈ Finset.univ.filter (· < i'), if q ∈ A k then 1 else 0) % 2 =
        (∑ k ∈ Finset.univ.filter (· < i), if q ∈ A k then 1 else 0) % 2
      rw [hfilter, Finset.sum_insert hnotmem]
      simp [hempty]
    have hii : i'.1 = i.1 := congr_arg Fin.val (hbij.1 heq)
    dsimp [i'] at hii
    omega
  · have hlast : i.1 + 1 = 2 ^ m := by have := i.isLt; omega
    have huniv : (Finset.univ : Finset (Fin (2 ^ m))) =
        insert i (Finset.univ.filter (· < i)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.lt_def, Fin.ext_iff]
      have hk : k.1 < i.1 + 1 := by rw [hlast]; exact k.isLt
      exact (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).symm
    have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
    have heq0 : genPrefixParity A i = genPrefixParity A 0 := by
      ext (q : Fin m)
      have hq : (∑ k : Fin (2 ^ m), if q ∈ A k then 1 else 0) % 2 = 0 := hEven q
      rw [huniv, Finset.sum_insert hnotmem] at hq
      simp only [hempty, Finset.notMem_empty, ↓reduceIte, zero_add] at hq
      rw [genPrefixParity_zero, Pi.zero_apply]
      simpa [genPrefixParity_apply] using hq
    have hi0 : i.1 = 0 := by simpa using congr_arg Fin.val (hbij.1 heq0)
    have hpow2 : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega

/-- Sharp lower bound on the number of $L(k)$ gates: every even generalized control sequence
$\widetilde{A}_{m+1}$ ($m \ge 1$) with bijective `genPrefixParity` uses at least $2^m$ gates
(`parts/Chapter5.tex:885`). -/
theorem two_pow_le_totalGateCount {m : ℕ} (hm : 1 ≤ m) {A : GenControlSeq (m + 1)}
    (hEven : IsEvenGenControlSeq A) (hbij : Function.Bijective (genPrefixParity A)) :
    2 ^ m ≤ totalGateCount A := by
  calc
    2 ^ m = ∑ _i : Fin (2 ^ m), 1 := by simp
    _ ≤ ∑ i : Fin (2 ^ m), (A i).card :=
      Finset.sum_le_sum fun i _ ↦
        Finset.card_pos.mpr (nonempty_step_of_even_of_bijective hm hEven hbij i)
    _ = totalGateCount A := rfl

/-- The Perfect Binary Tree sequence `pbtSeq (m + 1)` achieves the minimal $2^m$ gate bound with
equality (`parts/Chapter5.tex:885`). -/
theorem totalGateCount_singleton_pbtSeq (m : ℕ) (hm : 1 ≤ m) :
    totalGateCount (singletonGenSeq (pbtSeq (m + 1) (by omega))) = 2 ^ m :=
  totalGateCount_singleton _

end Papers.arxiv_2510_11735
