module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Brodutch, Gregory Baimetov, Edwin
   Tham, Nicolas Delfosse, "Recursive Clifford noise reduction", arXiv:2511.22624,
   https://arxiv.org/abs/2511.22624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22624.NoiseAndCliNR1
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive CliNR Trees, Algorithm 1, Proposition 1, and Lemmas 3–4

Formalization of `CliNR` trees `T(s, r)`, circuit partitioning, Algorithm 1
(`algorithm:generalized_CliNR_circuit`), Proposition 1 (`lemma:qubit_overhead`),
Lemma 3 (`lemma:clinrtlogical`, repaired with counterexamples to the literal source typos in
`eq:pbd` and `eq:pbl`), Lemma 4 (`lemma:clinrtoverhead`), and the exact level-sum expected
gate-count bound (`affineGateFormula`) of Brodutch, Baimetov, Tham, and Delfosse,
*Recursive Clifford noise reduction* (`arXiv:2511.22624`).

## Main definitions

- `Papers.arxiv_2511_22624.OrderedLeaf`, `Papers.arxiv_2511_22624.OrderedNode`, and
  `Papers.arxiv_2511_22624.OrderedTree`: depth-indexed finite ordered tree equipped with
  subcircuit size `s` and stabilizer check count `r` at each vertex (`main.tex` §3).
- `Papers.arxiv_2511_22624.OrderedTree.IsValid`: validity predicate requiring nonempty
  children at internal vertices and exact child-size conservation.
- `Papers.arxiv_2511_22624.OrderedTree.subtreesAtHeight` and
  `Papers.arxiv_2511_22624.subcircuitsAtHeight`: level-wise subtrees and exact partitioning of
  a `Cslib.Quantum.Circuit n` along any valid `CliNR` tree.
- `Papers.arxiv_2511_22624.algorithm1Qubits` and `Papers.arxiv_2511_22624.qubitOverhead`:
  qubit trace and qubit overhead of Algorithm 1.
- `Papers.arxiv_2511_22624.TreeExecution`: recursive stochastic execution of `CliNR(T, C)`
  backed at every node by `CliNR1Execution` wrappers.
- `Papers.arxiv_2511_22624.pBarFromBottom` and `Papers.arxiv_2511_22624.sHatFromBottom`:
  downward recursive upper bounds of Lemmas 3 and 4.

## Main results

- `Papers.arxiv_2511_22624.OrderedTree.sum_size_subtreesAtHeight`:
  `∑_i s(v_{ℓ, i}) = s(v_{0, 0})`.
- `Papers.arxiv_2511_22624.subcircuitsAtHeight_flatten_eq`: exact circuit concatenation.
- `Papers.arxiv_2511_22624.proposition_qubit_overhead` and
  `Papers.arxiv_2511_22624.qubitOverhead_eq`: Proposition 1 (`(2D + 1)n + 1` qubits).
- `Papers.arxiv_2511_22624.lemma_clinrt_logical` and
  `Papers.arxiv_2511_22624.lemma_clinrt_gateOverhead`: Lemmas 3 and 4.
- `Papers.arxiv_2511_22624.lemma3_literal_pbd_counterexample` and
  `Papers.arxiv_2511_22624.lemma3_literal_pbl_counterexample`: compiling counterexamples to
  the literal typos in `eq:pbd` (`(1 - p)^{s̄_D}`) and `eq:pbl` (`(1 - p)^{A_P}`).
- `Papers.arxiv_2511_22624.treeExecution_affine_gates_le`: exact level-sum affine gate bound.
-/

public section

namespace Papers.arxiv_2511_22624

open Cslib.Quantum

/-! ### 1. Ordered trees and `CliNR` trees (`main.tex` §3) -/

/-- A leaf vertex (depth `0`) of a `CliNR` tree with subcircuit size `size` and check count
`checks` (`main.tex` §3, lines 165–167). -/
@[ext]
structure OrderedLeaf where
  /-- Subcircuit size `s(v)` at this leaf. -/
  size : ℕ
  /-- Stabilizer check count `r(v)` at this leaf. -/
  checks : ℕ

/-- An internal vertex of a `CliNR` tree with subcircuit size `size`, check count `checks`,
and ordered list of children `children` (`main.tex` §3, lines 159–167). -/
@[ext]
structure OrderedNode (Child : Type) where
  /-- Subcircuit size `s(v)` at this vertex. -/
  size : ℕ
  /-- Stabilizer check count `r(v)` at this vertex. -/
  checks : ℕ
  /-- Ordered list of children of this vertex. -/
  children : List Child

/-- A finite uniform-depth ordered `CliNR` tree of depth `D` equipped with non-negative integer
labels `size` (`s(u)`) and `checks` (`r(u)`) at every vertex (`main.tex` §3). -/
@[expose]
def OrderedTree : ℕ → Type
  | 0 => OrderedLeaf
  | d + 1 => OrderedNode (OrderedTree d)

namespace OrderedTree

/-- Construct a depth-`0` leaf vertex. -/
@[expose] def leaf (size checks : ℕ) : OrderedTree 0 := OrderedLeaf.mk size checks

/-- Construct an internal vertex of depth `d + 1`. -/
@[expose] def node {d : ℕ} (size checks : ℕ) (children : List (OrderedTree d)) :
    OrderedTree (d + 1) :=
  OrderedNode.mk size checks children

@[simp]
theorem size_node {d : ℕ} (size checks : ℕ) (children : List (OrderedTree d)) :
    (OrderedTree.node size checks children).size = size := rfl

@[simp]
theorem children_node {d : ℕ} (size checks : ℕ) (children : List (OrderedTree d)) :
    (OrderedTree.node size checks children).children = children := rfl

/-- Subcircuit size `s(u)` associated with the root of an `OrderedTree`. -/
@[expose] def treeSize : {D : ℕ} → OrderedTree D → ℕ
  | 0, t => OrderedLeaf.size t
  | _ + 1, t => OrderedNode.size t

/-- Stabilizer check count `r(u)` associated with the root of an `OrderedTree`. -/
@[expose] def treeChecks : {D : ℕ} → OrderedTree D → ℕ
  | 0, t => OrderedLeaf.checks t
  | _ + 1, t => OrderedNode.checks t

/-- Subtree `T_{ℓ, j}` obtained by setting the root check count `r` to `0` (`main.tex:332`). -/
def resetRootChecks : {D : ℕ} → OrderedTree D → OrderedTree D
  | 0, t => OrderedLeaf.mk (OrderedLeaf.size t) 0
  | _ + 1, t => OrderedNode.mk (OrderedNode.size t) 0 (OrderedNode.children t)

@[simp]
theorem treeSize_resetRootChecks {D : ℕ} (t : OrderedTree D) :
    t.resetRootChecks.treeSize = t.treeSize := by
  cases D <;> rfl

@[simp]
theorem treeChecks_resetRootChecks {D : ℕ} (t : OrderedTree D) :
    t.resetRootChecks.treeChecks = 0 := by
  cases D <;> rfl

/-- Validity of a `CliNR` tree (`main.tex:165-167`): every internal vertex has at least one child
and its size equals the sum of the sizes of its children. -/
@[expose] def IsValid : {D : ℕ} → OrderedTree D → Prop
  | 0, _ => True
  | _ + 1, t =>
      t.children ≠ [] ∧ (t.children.map treeSize).sum = t.size ∧ ∀ u ∈ t.children, IsValid u

@[simp]
theorem treeSize_leaf (s r : ℕ) : (leaf s r).treeSize = s := rfl

@[simp]
theorem treeSize_node {d : ℕ} (s r : ℕ) (cs : List (OrderedTree d)) :
    (node s r cs).treeSize = s := rfl

@[simp]
theorem treeChecks_leaf (s r : ℕ) : (leaf s r).treeChecks = r := rfl

@[simp]
theorem treeChecks_node {d : ℕ} (s r : ℕ) (cs : List (OrderedTree d)) :
    (node s r cs).treeChecks = r := rfl

/-- Ordered list of all depth-`k` subtrees of a depth-`D` tree `t` (those rooted at level
`ℓ = D - k`), indexed by height `k ≤ D` from the leaves. -/
@[expose] def subtreesAtHeight :
    {D : ℕ} → OrderedTree D → (k : ℕ) → (hk : k ≤ D) → List (OrderedTree k)
  | 0, t, 0, _ => [t]
  | d + 1, t, k, hk =>
      if hEq : k = d + 1 then [hEq ▸ t]
      else t.children.flatMap fun c ↦
        c.subtreesAtHeight k (Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq))

@[simp]
theorem subtreesAtHeight_self {D : ℕ} (t : OrderedTree D) :
    t.subtreesAtHeight D le_rfl = [t] := by
  cases D with
  | zero => rfl
  | succ d => simp [subtreesAtHeight]

theorem subtreesAtHeight_of_le {d : ℕ} (t : OrderedTree (d + 1)) {k : ℕ} (hk : k ≤ d) :
    t.subtreesAtHeight k (Nat.le_succ_of_le hk) =
      t.children.flatMap (fun c ↦ c.subtreesAtHeight k hk) := by
  have hne : k ≠ d + 1 := by omega
  simp [subtreesAtHeight, hne]

@[simp]
theorem subtreesAtHeight_pred {d : ℕ} (t : OrderedTree (d + 1)) :
    t.subtreesAtHeight d (Nat.le_succ d) = t.children := by
  rw [subtreesAtHeight_of_le t le_rfl]
  simp [subtreesAtHeight_self]

/-- Every subtree at height `k ≤ D` of a valid tree is valid. -/
theorem isValid_of_mem_subtreesAtHeight {D : ℕ} {t : OrderedTree D} (ht : t.IsValid)
    {k : ℕ} (hk : k ≤ D) {u : OrderedTree k} (hu : u ∈ t.subtreesAtHeight k hk) :
    u.IsValid := by
  induction D with
  | zero =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0
    simp only [subtreesAtHeight_self, List.mem_singleton] at hu
    exact hu ▸ ht
  | succ d ih =>
    by_cases hEq : k = d + 1
    · subst hEq
      simp only [subtreesAtHeight_self, List.mem_singleton] at hu
      exact hu ▸ ht
    · have hk' : k ≤ d := Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq)
      rw [subtreesAtHeight_of_le t hk', List.mem_flatMap] at hu
      obtain ⟨c, hc_mem, hu_mem⟩ := hu
      exact ih (ht.2.2 c hc_mem) hk' hu_mem

/-- Every height `k ≤ D` of a valid `CliNR` tree is nonempty. -/
theorem subtreesAtHeight_ne_nil {D : ℕ} {t : OrderedTree D} (ht : t.IsValid)
    {k : ℕ} (hk : k ≤ D) : t.subtreesAtHeight k hk ≠ [] := by
  induction D with
  | zero =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0; simp
  | succ d ih =>
    by_cases hEq : k = d + 1
    · subst hEq; simp
    · have hk' : k ≤ d := Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq)
      rw [subtreesAtHeight_of_le t hk']
      obtain ⟨hcs_ne, _, hvalid⟩ := ht
      obtain ⟨c, hc_mem⟩ := List.exists_mem_of_ne_nil t.children hcs_ne
      obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ (ih (hvalid c hc_mem) hk')
      exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c, hc_mem, hu⟩)

/-- **Level-wise size conservation (`main.tex:170-174`)**: for every height `k ≤ D` (level
`ℓ = D - k`) of a valid `CliNR` tree `t`, `∑_i s(v_{ℓ, i}) = s(v_{0, 0})`. -/
theorem sum_size_subtreesAtHeight {D : ℕ} {t : OrderedTree D} (ht : t.IsValid)
    {k : ℕ} (hk : k ≤ D) :
    ((t.subtreesAtHeight k hk).map treeSize).sum = t.treeSize := by
  induction D with
  | zero =>
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0; simp
  | succ d ih =>
    by_cases hEq : k = d + 1
    · subst hEq; simp
    · have hk' : k ≤ d := Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq)
      rw [subtreesAtHeight_of_le t hk']
      obtain ⟨_, hsum, hvalid⟩ := ht
      have hflat : ∀ l : List (OrderedTree d),
          ((l.flatMap fun c ↦ c.subtreesAtHeight k hk').map treeSize).sum =
            (l.map fun c ↦ ((c.subtreesAtHeight k hk').map treeSize).sum).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a as iha => simp [iha]
      rw [hflat]
      change (t.children.map fun c ↦ ((c.subtreesAtHeight k hk').map treeSize).sum).sum = t.size
      rw [← hsum]
      congr 1
      refine List.map_congr_left fun c hc ↦ ?_
      exact ih (hvalid c hc) hk'

end OrderedTree

/-! ### 2. Circuit partitioning and special depth-1 trees (`main.tex:175-184, 226-228`) -/

/-- Partition a list `C` sequentially into contiguous blocks of lengths given by `sizes`. -/
def splitCircuitList {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | s :: ss, C => C.take s :: splitCircuitList ss (C.drop s)

theorem splitCircuitList_length {α : Type*} (sizes : List ℕ) (C : List α) :
    (splitCircuitList sizes C).length = sizes.length := by
  induction sizes generalizing C with
  | nil => rfl
  | cons s ss ih => simp [splitCircuitList, ih]

theorem splitCircuitList_map_length {α : Type*} (sizes : List ℕ) (C : List α)
    (hsum : sizes.sum = C.length) :
    (splitCircuitList sizes C).map List.length = sizes := by
  induction sizes generalizing C with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.sum_cons] at hsum
    simp only [splitCircuitList, List.map_cons, List.length_take, List.cons.injEq]
    refine ⟨by omega, ih (C.drop s) (by simp; omega)⟩

theorem splitCircuitList_flatten {α : Type*} (sizes : List ℕ) (C : List α)
    (hsum : sizes.sum = C.length) :
    (splitCircuitList sizes C).flatten = C := by
  induction sizes generalizing C with
  | nil =>
    simp only [List.sum_nil] at hsum
    exact (List.eq_nil_of_length_eq_zero hsum.symm).symm
  | cons s ss ih =>
    simp only [List.sum_cons] at hsum
    simp only [splitCircuitList, List.flatten_cons]
    rw [ih (C.drop s) (by simp; omega), List.take_append_drop]

/-- Subcircuit decomposition `C_{ℓ, 0}, C_{ℓ, 1}, ...` of an `n`-qubit `Cslib.Quantum.Circuit n`
at height `k ≤ D` (level `ℓ = D - k`) of a `CliNR` tree `t` (`main.tex:175-184`). -/
def subcircuitsAtHeight {n D : ℕ} (t : OrderedTree D) (C : Cslib.Quantum.Circuit n)
    (k : ℕ) (hk : k ≤ D) : List (Cslib.Quantum.Circuit n) :=
  splitCircuitList ((t.subtreesAtHeight k hk).map OrderedTree.treeSize) C

/-- Every subcircuit `C_{ℓ, i}` has exact gate count `s(v_{ℓ, i})`. -/
theorem subcircuitsAtHeight_map_length {n D : ℕ} {t : OrderedTree D} (ht : t.IsValid)
    (C : Cslib.Quantum.Circuit n) (hlen : C.length = t.treeSize) (k : ℕ) (hk : k ≤ D) :
    (subcircuitsAtHeight t C k hk).map List.length =
      (t.subtreesAtHeight k hk).map OrderedTree.treeSize :=
  splitCircuitList_map_length _ C ((t.sum_size_subtreesAtHeight ht hk).trans hlen.symm)

/-- Concatenating the subcircuits `C_{ℓ, 0}, C_{ℓ, 1}, ...` at any height `k ≤ D` recovers `C`
identically (and hence implements the exact same unitary `C.eval`). -/
theorem subcircuitsAtHeight_flatten_eq {n D : ℕ} {t : OrderedTree D} (ht : t.IsValid)
    (C : Cslib.Quantum.Circuit n) (hlen : C.length = t.treeSize) (k : ℕ) (hk : k ≤ D) :
    (subcircuitsAtHeight t C k hk).flatten = C :=
  splitCircuitList_flatten _ C ((t.sum_size_subtreesAtHeight ht hk).trans hlen.symm)

/-- The depth-1 `CliNR` tree recovering standard `CliNR_{1, r}(C)` (`main.tex:227`):
two vertices `v_{0, 0}` and `v_{1, 0}` with `r(v_{1, 0}) = r`. -/
@[expose] def clinr1Tree (s r : ℕ) : OrderedTree 1 :=
  OrderedTree.node s 0 [OrderedTree.leaf s r]

theorem clinr1Tree_isValid (s r : ℕ) : (clinr1Tree s r).IsValid := by
  simp [clinr1Tree, OrderedTree.IsValid, OrderedTree.node, OrderedTree.treeSize_leaf]

/-- The depth-1 `CliNR` tree recovering `CliNR_{t, r}(C)` (`main.tex:228`):
root `v_{0, 0}` with `t` children of sizes `sizes` and uniform check count `r`. -/
@[expose] def clinrTTree (sizes : List ℕ) (r : ℕ) : OrderedTree 1 :=
  OrderedTree.node sizes.sum 0 (sizes.map fun s ↦ OrderedTree.leaf s r)

theorem clinrTTree_isValid {sizes : List ℕ} (hne : sizes ≠ []) (r : ℕ) :
    (clinrTTree sizes r).IsValid := by
  refine ⟨by simp [clinrTTree, OrderedTree.node, hne], ?_, ?_⟩
  · simp [clinrTTree, OrderedTree.node, Function.comp_def, OrderedTree.treeSize_leaf]
  · intro u hu
    simp only [clinrTTree, OrderedTree.node, List.mem_map] at hu
    obtain ⟨s, _, rfl⟩ := hu
    trivial

/-! ### 3. Algorithm 1 qubit trace and Proposition 1 (`lemma:qubit_overhead`) -/

/-- Exact qubit count traced by Algorithm 1 (`algorithm:generalized_CliNR_circuit`,
`main.tex:198-219`): start with `n` input qubits (`C' = C_{0, 0}`), add `1` shared measurement
ancilla, and add `2n` ancilla qubits at each level `ℓ = 0, ..., D - 1`. -/
def algorithm1Qubits (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | d + 1 => algorithm1Qubits n d + 2 * n

/-- **Proposition 1 (`lemma:qubit_overhead`, `main.tex:259-260`)**: the recursive `CliNR`
implementation of an `n`-qubit Clifford circuit with a depth-`D` tree requires exactly
`(2D + 1)n + 1` qubits. -/
theorem proposition_qubit_overhead (n D : ℕ) :
    algorithm1Qubits n D = (2 * D + 1) * n + 1 := by
  induction D with
  | zero => simp [algorithm1Qubits]
  | succ d ih =>
    simp only [algorithm1Qubits, ih]
    ring

/-- Depth `D = 1` recovers the `3n + 1` qubit count of `CliNR_1` (`main.tex:263`). -/
theorem algorithm1Qubits_depth_one (n : ℕ) : algorithm1Qubits n 1 = clinr1Qubits n := by
  rw [proposition_qubit_overhead, lemma_clinr1_qubits]

/-- Qubit overhead `ω_Q = ((2D + 1)n + 1) / n` of recursive `CliNR` (`main.tex:125, 306`). -/
noncomputable def qubitOverhead (n D : ℕ) : ℝ := (algorithm1Qubits n D : ℝ) / (n : ℝ)

/-- Exact formula `ω_Q = (2D + 1) + 1 / n` for `n > 0` (`main.tex:306`). -/
theorem qubitOverhead_eq {n : ℕ} (hn : 0 < n) (D : ℕ) :
    qubitOverhead n D = (2 * (D : ℝ) + 1) + 1 / (n : ℝ) := by
  unfold qubitOverhead
  rw [proposition_qubit_overhead]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  push_cast
  field_simp [hn0]

/-- Asymptotic qubit overhead `ω_Q → 2D + 1` as `n → ∞` (`main.tex:262`). -/
theorem tendsto_qubitOverhead (D : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ qubitOverhead n D) Filter.atTop (nhds (2 * (D : ℝ) + 1)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (2 * (D : ℝ) + 1) + 1 / (n : ℝ))
      Filter.atTop (nhds ((2 * (D : ℝ) + 1) + 0)) :=
    hinv.const_add _
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact (qubitOverhead_eq hn D).symm

/-! ### 4. Level maxima/minima on `CliNR` trees -/

/-- Maximum element of a list of natural numbers (`0` for the empty list). -/
def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Minimum element of a list of natural numbers (`0` for the empty list). -/
def listMin : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: y :: xs => min x (listMin (y :: xs))

theorem le_listMax_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

theorem listMax_le_iff {l : List ℕ} {b : ℕ} :
    listMax l ≤ b ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp [listMax]
  | cons y ys ih =>
    simp only [listMax, max_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem listMin_le_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) : listMin l ≤ x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; exact le_rfl
    | cons z zs =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih (List.mem_cons.mpr hmem))

theorem le_listMin_of_forall {l : List ℕ} (hne : l ≠ []) {b : ℕ} (h : ∀ x ∈ l, b ≤ x) :
    b ≤ listMin l := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons y ys ih =>
    cases ys with
    | nil => exact h y (by simp)
    | cons z zs =>
      exact le_min (h y (by simp)) (ih (by simp) fun x hx ↦ h x (by simp [hx]))

/-- Maximum number of children of any vertex at height `k + 1` (`k + 1 ≤ D`). -/
def maxFanoutAtHeight {D : ℕ} (t : OrderedTree D) (k : ℕ) (hk : k + 1 ≤ D) : ℕ :=
  listMax (((t.subtreesAtHeight (k + 1) hk).map OrderedNode.children).map List.length)

/-- At height `d + 1` (the root of `t : OrderedTree (d + 1)`), `maxFanoutAtHeight` equals
`t.children.length` (`t_1`). -/
theorem maxFanoutAtHeight_root {d : ℕ} (t : OrderedTree (d + 1)) :
    maxFanoutAtHeight t d le_rfl = t.children.length := by
  unfold maxFanoutAtHeight
  rw [OrderedTree.subtreesAtHeight_self]
  change listMax [t.children.length] = t.children.length
  simp [listMax]

/-- Minimum stabilizer check count `r̲_{D - k}` over all vertices at height `k ≤ D`. -/
def minChecksAtHeight {D : ℕ} (t : OrderedTree D) (k : ℕ) (hk : k ≤ D) : ℕ :=
  listMin ((t.subtreesAtHeight k hk).map OrderedTree.treeChecks)

/-- Maximum stabilizer check count `r̄_{D - k}` over all vertices at height `k ≤ D`. -/
def maxChecksAtHeight {D : ℕ} (t : OrderedTree D) (k : ℕ) (hk : k ≤ D) : ℕ :=
  listMax ((t.subtreesAtHeight k hk).map OrderedTree.treeChecks)

/-- Maximum RSP+RSV block size `m̄_{D - k} = A_P n + r̄_{D - k} (A_V n + B_V)` at height `k ≤ D`. -/
def maxBlockSizeAtHeight (c : ImplementationConstants) (n : ℕ) {D : ℕ} (t : OrderedTree D)
    (k : ℕ) (hk : k ≤ D) : ℕ :=
  rsvBlockSize c n (maxChecksAtHeight t k hk)

/-- Maximum subcircuit size `s̄_D` among all leaves at height `0` (depth `D`). -/
def maxLeafSize {D : ℕ} (t : OrderedTree D) : ℕ :=
  listMax ((t.subtreesAtHeight 0 (Nat.zero_le D)).map OrderedTree.treeSize)

/-! ### 5. Recursive stochastic execution `TreeExecution` -/

/-- Direct execution at a leaf `u : OrderedLeaf`: logical error rate `q ∈ [0, g_p(u.size)]`
and exact gate count `sHat = u.size`. -/
structure LeafExecution (p : ℝ) (u : OrderedLeaf) (q sHat : ℝ) : Prop where
  /-- Leaf logical error rate is nonnegative. -/
  q_nonneg : 0 ≤ q
  /-- Direct implementation error rate is bounded by `g_p(u.size)`. -/
  q_le : q ≤ gp p u.size
  /-- Direct implementation gate count equals `u.size`. -/
  sHat_eq : sHat = (u.size : ℝ)

/-- Recursive execution at an internal node `u : OrderedNode Child` backed by child executions
and `CliNR1Execution` wrappers (`main.tex` §3 & §4.3). -/
structure NodeExecution (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    {Child : Type} (ChildExec : Child → ℝ → ℝ → Type) (childChecks : Child → ℕ)
    (u : OrderedNode Child) (q sHat : ℝ) where
  /-- Logical error rate `q` of each child subtree execution. -/
  qChild : Fin u.children.length → ℝ
  /-- Expected gate count `ŝ` of each child subtree execution. -/
  sChild : Fin u.children.length → ℝ
  /-- Recursive execution for each child subtree. -/
  subExec : (i : Fin u.children.length) → ChildExec u.children[i] (qChild i) (sChild i)
  /-- `CliNR_{1, r}` wrapper execution applied to each child subtree. -/
  wrapExec : (i : Fin u.children.length) →
    CliNR1Execution c n (childChecks u.children[i]) p (qChild i) (sChild i)
  /-- Root logical error rate is nonnegative. -/
  q_nonneg : 0 ≤ q
  /-- Union bound over sequential child `CliNR_1` blocks. -/
  q_le : q ≤ ∑ i : Fin u.children.length, (wrapExec i).pLog
  /-- Root expected gate count is nonnegative. -/
  sHat_nonneg : 0 ≤ sHat
  /-- Linearity of expected gate count over sequential child `CliNR_1` blocks. -/
  sHat_le : sHat ≤ ∑ i : Fin u.children.length, (wrapExec i).expectedGates

/-- Recursive stochastic execution of `CliNR(T, C)` on a depth-`D` `OrderedTree` with root
logical error rate `q` and expected gate count `sHat` (`main.tex` §3 & §4.3). -/
@[expose]
def TreeExecution (c : ImplementationConstants) (n : ℕ) (p : ℝ) :
    {D : ℕ} → OrderedTree D → ℝ → ℝ → Type
  | 0, u, q, sHat => PLift (LeafExecution p u q sHat)
  | _ + 1, u, q, sHat =>
      NodeExecution c n p (TreeExecution c n p) OrderedTree.treeChecks u q sHat

theorem TreeExecution.q_nonneg {c : ImplementationConstants} {n D : ℕ} {p q sHat : ℝ}
    {t : OrderedTree D} (E : TreeExecution c n p t q sHat) : 0 ≤ q := by
  cases D with
  | zero => exact E.down.q_nonneg
  | succ _ => exact NodeExecution.q_nonneg E

theorem TreeExecution.sHat_nonneg {c : ImplementationConstants} {n D : ℕ} {p q sHat : ℝ}
    {t : OrderedTree D} (E : TreeExecution c n p t q sHat) : 0 ≤ sHat := by
  cases D with
  | zero => rw [E.down.sHat_eq]; positivity
  | succ _ => exact NodeExecution.sHat_nonneg E

/-! ### 6. Downward recursive bounds and Lemmas 3 & 4 (`main.tex:419-478`) -/

/-- Downward recursive logical error upper bound `p̄_{b, D - k}` (`eq:pbd` & `eq:pbl`, repaired
with `g_p(s̄_D) = 1 - (1 - p)^{s̄_D}` at height `k = 0` and `(1 - p)^{A_P n}` in the numerator),
indexed by height `k` from the leaves (`fanoutH k` bounds fanout of height-`(k+1)` nodes,
`rMinH k` and `rMaxH k` bound check counts of height-`k` nodes). -/
@[expose] noncomputable def pBarFromBottom (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) : ℕ → ℝ
  | 0 => gp p sMax
  | k + 1 =>
      (fanoutH k : ℝ) *
        clinr1ErrorBoundSplit c n (rMinH k) (rsvBlockSize c n (rMaxH k)) p
          (pBarFromBottom c n p fanoutH rMinH rMaxH sMax k)

theorem pBarFromBottom_zero (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) :
    pBarFromBottom c n p fanoutH rMinH rMaxH sMax 0 = gp p sMax := rfl

theorem pBarFromBottom_succ (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax k : ℕ) :
    pBarFromBottom c n p fanoutH rMinH rMaxH sMax (k + 1) =
      (fanoutH k : ℝ) *
        clinr1ErrorBoundSplit c n (rMinH k) (rsvBlockSize c n (rMaxH k)) p
          (pBarFromBottom c n p fanoutH rMinH rMaxH sMax k) := rfl

/-- Downward recursive expected gate count upper bound `ŝ_{D - k}` (`eq:sbl`, `main.tex:466`),
indexed by height `k` from the leaves. -/
@[expose] noncomputable def sHatFromBottom (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) : ℕ → ℝ
  | 0 => (sMax : ℝ)
  | k + 1 =>
      (fanoutH k : ℝ) *
        clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH k)) p
          (pBarFromBottom c n p fanoutH rMinH rMaxH sMax k)
          (sHatFromBottom c n p fanoutH rMinH rMaxH sMax k)

theorem sHatFromBottom_zero (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) :
    sHatFromBottom c n p fanoutH rMinH rMaxH sMax 0 = (sMax : ℝ) := rfl

theorem sHatFromBottom_succ (c : ImplementationConstants) (n : ℕ) (p : ℝ)
    (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax k : ℕ) :
    sHatFromBottom c n p fanoutH rMinH rMaxH sMax (k + 1) =
      (fanoutH k : ℝ) *
        clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH k)) p
          (pBarFromBottom c n p fanoutH rMinH rMaxH sMax k)
          (sHatFromBottom c n p fanoutH rMinH rMaxH sMax k) := rfl

/-- Height-indexed structural bound predicate on a depth-`k` tree: leaf sizes `≤ sMax`,
height-`(j + 1)` node fanout `≤ fanoutH j`, and height-`j` child check counts in
`[rMinH j, rMaxH j]`. -/
@[expose] def SatisfiesHeightBounds (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) :
    {k : ℕ} → OrderedTree k → Prop
  | 0, u => u.size ≤ sMax
  | k + 1, u =>
      u.children.length ≤ fanoutH k ∧
        (∀ c ∈ u.children, rMinH k ≤ c.treeChecks ∧ c.treeChecks ≤ rMaxH k ∧
          SatisfiesHeightBounds fanoutH rMinH rMaxH sMax c)

theorem clinr1Tree_satisfiesHeightBounds (s r : ℕ) :
    SatisfiesHeightBounds (fun _ ↦ 1) (fun _ ↦ r) (fun _ ↦ r) s (clinr1Tree s r) := by
  refine ⟨by simp [clinr1Tree, OrderedTree.node], fun child hc ↦ ?_⟩
  simp only [clinr1Tree, OrderedTree.node, List.mem_singleton] at hc
  subst hc
  exact ⟨le_rfl, le_rfl, le_rfl⟩

theorem pBarFromBottom_nonneg (c : ImplementationConstants) (n : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) :
    ∀ k : ℕ, (∀ j < k, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1) →
      0 ≤ pBarFromBottom c n p fanoutH rMinH rMaxH sMax k
  | 0, _ => gp_nonneg hp0 (le_of_lt hp1) sMax
  | k + 1, hlt => by
    simp only [pBarFromBottom]
    have hprev0 : 0 ≤ pBarFromBottom c n p fanoutH rMinH rMaxH sMax k :=
      pBarFromBottom_nonneg c n hp0 hp1 fanoutH rMinH rMaxH sMax k
        (fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj))
    have hprev1 : pBarFromBottom c n p fanoutH rMinH rMaxH sMax k < 1 :=
      hlt k (Nat.lt_succ_self k)
    exact mul_nonneg (Nat.cast_nonneg _)
      (clinr1ErrorBoundSplit_nonneg c n _ _ hp0 hp1 hprev0 hprev1)

private theorem sHatFromBottom_nonneg (c : ImplementationConstants) (n : ℕ) {p : ℝ}
    (hp1 : p < 1) (fanoutH rMinH rMaxH : ℕ → ℕ) (sMax : ℕ) :
    ∀ k : ℕ, (∀ j < k, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1) →
      0 ≤ sHatFromBottom c n p fanoutH rMinH rMaxH sMax k
  | 0, _ => Nat.cast_nonneg sMax
  | k + 1, hlt => by
    simp only [sHatFromBottom]
    have hprev1 : pBarFromBottom c n p fanoutH rMinH rMaxH sMax k < 1 :=
      hlt k (Nat.lt_succ_self k)
    have hprev0 : 0 ≤ sHatFromBottom c n p fanoutH rMinH rMaxH sMax k :=
      sHatFromBottom_nonneg c n hp1 fanoutH rMinH rMaxH sMax k
        (fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj))
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    exact clinr1ExpectedGatesBoundSplit_nonneg c n _ hp1 hprev1 hprev0

/-- Core inductive theorem proving both Lemma 3 (`q ≤ p̄_{b, D - k}`) and Lemma 4
(`ŝ ≤ ŝ_{D - k}`) simultaneously for any `TreeExecution` obeying `SatisfiesHeightBounds`. -/
theorem treeExecution_bounds_from_bottom {c : ImplementationConstants} {n k : ℕ}
    {p q sHat : ℝ} {fanoutH rMinH rMaxH : ℕ → ℕ} {sMax : ℕ} {u : OrderedTree k}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hbnd : SatisfiesHeightBounds fanoutH rMinH rMaxH sMax u)
    (hlt : ∀ j < k, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1)
    (E : TreeExecution c n p u q sHat) :
    q ≤ pBarFromBottom c n p fanoutH rMinH rMaxH sMax k ∧
      sHat ≤ sHatFromBottom c n p fanoutH rMinH rMaxH sMax k := by
  induction k generalizing q sHat with
  | zero =>
    refine ⟨E.down.q_le.trans (gp_mono hp0 (le_of_lt hp1) hbnd), ?_⟩
    rw [E.down.sHat_eq]
    simp only [sHatFromBottom]
    exact_mod_cast hbnd
  | succ d ih =>
    obtain ⟨hfan, hchildren⟩ := hbnd
    have hprev_lt : pBarFromBottom c n p fanoutH rMinH rMaxH sMax d < 1 :=
      hlt d (Nat.lt_succ_self d)
    have hlt_sub : ∀ j < d, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1 :=
      fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)
    have hq_each : ∀ i : Fin u.children.length,
        (E.wrapExec i).pLog ≤
          clinr1ErrorBoundSplit c n (rMinH d) (rsvBlockSize c n (rMaxH d)) p
            (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d) := by
      intro i
      have hmem : u.children[i] ∈ u.children := List.getElem_mem i.2
      obtain ⟨hrMin, hrMax, hsub_bnd⟩ := hchildren u.children[i] hmem
      have hsub := ih hsub_bnd hlt_sub (E.subExec i)
      have hqChild0 : 0 ≤ E.qChild i := (E.subExec i).q_nonneg
      have hqChild1 : E.qChild i < 1 := lt_of_le_of_lt hsub.1 hprev_lt
      have h1 := lemma_clinr1_error hp0 hp1 hqChild0 hqChild1 (E.wrapExec i)
      exact h1.trans (clinr1ErrorBoundSplit_mono c n hp0 hp1 hqChild0 hsub.1 hprev_lt hrMin
        (rsvBlockSize_mono c n hrMax))
    have hs_each : ∀ i : Fin u.children.length,
        (E.wrapExec i).expectedGates ≤
          clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH d)) p
            (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d)
            (sHatFromBottom c n p fanoutH rMinH rMaxH sMax d) := by
      intro i
      have hmem : u.children[i] ∈ u.children := List.getElem_mem i.2
      obtain ⟨_, hrMax, hsub_bnd⟩ := hchildren u.children[i] hmem
      have hsub := ih hsub_bnd hlt_sub (E.subExec i)
      have hqChild1 : E.qChild i < 1 := lt_of_le_of_lt hsub.1 hprev_lt
      have hsChild0 : 0 ≤ E.sChild i := (E.subExec i).sHat_nonneg
      have h1 := lemma_clinr1_expectedGates hp1 hqChild1 hsChild0 (E.wrapExec i)
      exact h1.trans (clinr1ExpectedGatesBoundSplit_mono c n hp0 hp1 hsub.1 hprev_lt
        (rsvBlockSize_mono c n hrMax) hsChild0 hsub.2)
    have hq_nonneg : 0 ≤ clinr1ErrorBoundSplit c n (rMinH d) (rsvBlockSize c n (rMaxH d)) p
        (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d) :=
      clinr1ErrorBoundSplit_nonneg c n _ _ hp0 hp1
        (pBarFromBottom_nonneg c n hp0 hp1 fanoutH rMinH rMaxH sMax d hlt_sub) hprev_lt
    have hs_nonneg : 0 ≤ clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH d)) p
        (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d)
        (sHatFromBottom c n p fanoutH rMinH rMaxH sMax d) :=
      clinr1ExpectedGatesBoundSplit_nonneg c n _ hp1 hprev_lt
        (sHatFromBottom_nonneg c n hp1 fanoutH rMinH rMaxH sMax d hlt_sub)
    constructor
    · calc
        q ≤ ∑ i : Fin u.children.length, (E.wrapExec i).pLog := E.q_le
        _ ≤ ∑ _i : Fin u.children.length,
              clinr1ErrorBoundSplit c n (rMinH d) (rsvBlockSize c n (rMaxH d)) p
                (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d) :=
          Finset.sum_le_sum fun i _ ↦ hq_each i
        _ = (u.children.length : ℝ) *
              clinr1ErrorBoundSplit c n (rMinH d) (rsvBlockSize c n (rMaxH d)) p
                (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d) := by
          simp
        _ ≤ (fanoutH d : ℝ) *
              clinr1ErrorBoundSplit c n (rMinH d) (rsvBlockSize c n (rMaxH d)) p
                (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfan) hq_nonneg
    · calc
        sHat ≤ ∑ i : Fin u.children.length, (E.wrapExec i).expectedGates := E.sHat_le
        _ ≤ ∑ _i : Fin u.children.length,
              clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH d)) p
                (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d)
                (sHatFromBottom c n p fanoutH rMinH rMaxH sMax d) :=
          Finset.sum_le_sum fun i _ ↦ hs_each i
        _ = (u.children.length : ℝ) *
              clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH d)) p
                (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d)
                (sHatFromBottom c n p fanoutH rMinH rMaxH sMax d) := by
          simp
        _ ≤ (fanoutH d : ℝ) *
              clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n (rMaxH d)) p
                (pBarFromBottom c n p fanoutH rMinH rMaxH sMax d)
                (sHatFromBottom c n p fanoutH rMinH rMaxH sMax d) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfan) hs_nonneg

/-! ### Connecting a tree `t : OrderedTree D` to its own height-wise maxima/minima -/

/-- Totalized height-indexed maximum fanout function (`maxFanoutAtHeight t k`). -/
def treeFanoutH {D : ℕ} (t : OrderedTree D) (k : ℕ) : ℕ :=
  if h : k + 1 ≤ D then maxFanoutAtHeight t k h else 0

/-- Totalized height-indexed minimum check count (`minChecksAtHeight t k`). -/
def treeMinChecksH {D : ℕ} (t : OrderedTree D) (k : ℕ) : ℕ :=
  if h : k ≤ D then minChecksAtHeight t k h else 0

/-- Totalized height-indexed maximum check count (`maxChecksAtHeight t k`). -/
def treeMaxChecksH {D : ℕ} (t : OrderedTree D) (k : ℕ) : ℕ :=
  if h : k ≤ D then maxChecksAtHeight t k h else 0

private theorem subtreesAtHeight_mem_child {D : ℕ} {t : OrderedTree D} {k : ℕ}
    (hk : k + 1 ≤ D) {u : OrderedTree (k + 1)} (hu : u ∈ t.subtreesAtHeight (k + 1) hk)
    {c : OrderedTree k} (hc : c ∈ u.children) :
    c ∈ t.subtreesAtHeight k (Nat.le_of_succ_le hk) := by
  induction D with
  | zero => omega
  | succ d ih =>
    by_cases hEq : k + 1 = d + 1
    · have hkd : k = d := Nat.succ.inj hEq
      subst hkd
      simp only [OrderedTree.subtreesAtHeight_self, List.mem_singleton] at hu
      subst hu
      rw [OrderedTree.subtreesAtHeight_pred]
      exact hc
    · have hk' : k + 1 ≤ d := Nat.le_of_lt_succ (lt_of_le_of_ne hk hEq)
      rw [OrderedTree.subtreesAtHeight_of_le t hk', List.mem_flatMap] at hu
      obtain ⟨ch, hch_mem, hu_ch⟩ := hu
      rw [OrderedTree.subtreesAtHeight_of_le t (Nat.le_of_succ_le hk'), List.mem_flatMap]
      exact ⟨ch, hch_mem, ih hk' hu_ch⟩

private theorem satisfiesHeightBounds_of_mem {D : ℕ} (t : OrderedTree D) :
    ∀ {k : ℕ} (hk : k ≤ D) {u : OrderedTree k},
      u ∈ t.subtreesAtHeight k hk →
      SatisfiesHeightBounds (treeFanoutH t) (treeMinChecksH t) (treeMaxChecksH t)
        (maxLeafSize t) u := by
  intro k
  induction k with
  | zero =>
    intro hk u hu
    simp only [SatisfiesHeightBounds, maxLeafSize]
    exact le_listMax_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
  | succ k ih =>
    intro hk u hu
    have hfan_le : u.children.length ≤ treeFanoutH t k := by
      simp only [treeFanoutH, hk, ↓reduceDIte, maxFanoutAtHeight]
      refine le_listMax_of_mem (List.mem_map.mpr ⟨u.children, ?_, rfl⟩)
      exact List.mem_map.mpr ⟨u, hu, rfl⟩
    refine ⟨hfan_le, ?_⟩
    intro c hc
    have hk' : k ≤ D := Nat.le_of_succ_le hk
    have hc_mem : c ∈ t.subtreesAtHeight k hk' := subtreesAtHeight_mem_child hk hu hc
    have hrMin : treeMinChecksH t k ≤ c.treeChecks := by
      simp only [treeMinChecksH, hk', ↓reduceDIte, minChecksAtHeight]
      exact listMin_le_of_mem (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)
    have hrMax : c.treeChecks ≤ treeMaxChecksH t k := by
      simp only [treeMaxChecksH, hk', ↓reduceDIte, maxChecksAtHeight]
      exact le_listMax_of_mem (List.mem_map.mpr ⟨c, hc_mem, rfl⟩)
    exact ⟨hrMin, hrMax, ih hk' hc_mem⟩

/-- Every depth-`D` `OrderedTree` satisfies `SatisfiesHeightBounds` with its own height-wise
`treeFanoutH`, `treeMinChecksH`, `treeMaxChecksH`, and `maxLeafSize`. -/
theorem satisfiesHeightBounds_self {D : ℕ} (t : OrderedTree D) :
    SatisfiesHeightBounds (treeFanoutH t) (treeMinChecksH t) (treeMaxChecksH t)
      (maxLeafSize t) t :=
  satisfiesHeightBounds_of_mem t le_rfl (by simp)

/-- **Lemma 3 (`lemma:clinrtlogical`, `main.tex:419-454`, repaired `eq:clinarT_error`)**:
for any depth-`D` (`D = d + 1 ≥ 1`) `CliNR` tree `t`, physical error rate `0 ≤ p < 1`, and
recursive execution `E : TreeExecution c n p t q sHat`, provided every intermediate level bound
`p̄_{b, D - j} < 1` (`0 ≤ j < D`), the logical error rate `q` of `CliNR(T, C)` satisfies
`q ≤ t_1 * clinr1ErrorBoundSplit c n r̲_1 m̄_1 p p̄_{b, 1}`. -/
theorem lemma_clinrt_logical {c : ImplementationConstants} {n d : ℕ} {p q sHat : ℝ}
    {t : OrderedTree (d + 1)} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hlt : ∀ j < d + 1, pBarFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
      (treeMaxChecksH t) (maxLeafSize t) j < 1)
    (E : TreeExecution c n p t q sHat) :
    q ≤ (t.children.length : ℝ) *
      clinr1ErrorBoundSplit c n (minChecksAtHeight t d (Nat.le_succ d))
        (maxBlockSizeAtHeight c n t d (Nat.le_succ d)) p
        (pBarFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
          (treeMaxChecksH t) (maxLeafSize t) d) := by
  have h := (treeExecution_bounds_from_bottom hp0 hp1 (satisfiesHeightBounds_self t) hlt E).1
  simpa [pBarFromBottom, treeFanoutH, treeMinChecksH, treeMaxChecksH, maxBlockSizeAtHeight,
    maxFanoutAtHeight_root, Nat.le_succ] using h

/-- **Lemma 4 (`lemma:clinrtoverhead`, `main.tex:456-478`, `eq:clinrT_overhead`)**:
under the same conditions as Lemma 3 and `t.size > 0`, the gate overhead `sHat / t.size` of
`CliNR(T, C)` satisfies
`sHat / s ≤ (t_1 / s) * ((m̄_1 + ŝ_1) / ((1 - p)^{m̄_1} (1 - p̄_{b, 1})) + A_I n)`. -/
theorem lemma_clinrt_gateOverhead {c : ImplementationConstants} {n d : ℕ} {p q sHat : ℝ}
    {t : OrderedTree (d + 1)} (hp0 : 0 ≤ p) (hp1 : p < 1) (hs : 0 < t.size)
    (hlt : ∀ j < d + 1, pBarFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
      (treeMaxChecksH t) (maxLeafSize t) j < 1)
    (E : TreeExecution c n p t q sHat) :
    sHat / (t.size : ℝ) ≤
      ((t.children.length : ℝ) / (t.size : ℝ)) *
        clinr1ExpectedGatesBoundSplit c n
          (maxBlockSizeAtHeight c n t d (Nat.le_succ d)) p
          (pBarFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
            (treeMaxChecksH t) (maxLeafSize t) d)
          (sHatFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
            (treeMaxChecksH t) (maxLeafSize t) d) := by
  have h := (treeExecution_bounds_from_bottom hp0 hp1 (satisfiesHeightBounds_self t) hlt E).2
  have hs_pos : (0 : ℝ) < (t.size : ℝ) := by exact_mod_cast hs
  have hrew : sHat ≤ (t.children.length : ℝ) *
      clinr1ExpectedGatesBoundSplit c n
        (maxBlockSizeAtHeight c n t d (Nat.le_succ d)) p
        (pBarFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
          (treeMaxChecksH t) (maxLeafSize t) d)
        (sHatFromBottom c n p (treeFanoutH t) (treeMinChecksH t)
          (treeMaxChecksH t) (maxLeafSize t) d) := by
    simpa [sHatFromBottom, treeFanoutH, treeMinChecksH, treeMaxChecksH, maxBlockSizeAtHeight,
      maxFanoutAtHeight_root, Nat.le_succ] using h
  rw [← mul_div_right_comm]
  exact div_le_div_of_nonneg_right hrew (le_of_lt hs_pos)

/-! ### 7. Counterexamples to the literal source typos in Lemma 3 (`eq:pbd`, `eq:pbl`) -/

/-- **Counterexample to literal `eq:pbd` (`main.tex:438`)**:
`main.tex:438` writes `p̄_{bD} = (1 - p)^{s̄_D}` instead of `g_p(s̄_D) = 1 - (1 - p)^{s̄_D}`.
At `p = 9 / 10` and `s̄_D = 1`, the actual direct leaf error rate `g_p(1) = 9 / 10` strictly
exceeds `(1 - p)^1 = 1 / 10`. -/
theorem lemma3_literal_pbd_counterexample :
    let p : ℝ := 9 / 10
    let s : ℕ := 1
    (0 : ℝ) ≤ p ∧ p < 1 ∧ (1 - p) ^ s < gp p s := by
  dsimp only
  rw [gp_eq_one_sub_pow]
  norm_num

/-- **Counterexample to literal `eq:pbl` (`main.tex:431`)**:
`main.tex:431` writes `(1 - p)^{A_P}` instead of `(1 - p)^{A_P n}` in the RSP numerator term.
For `c = ⟨1, 0, 0, 0⟩`, `n = 2`, `r = 0`, `p = 1 / 10`, and `q = 0`, the literal `eq:pbl`
expression with `(1 - p)^{A_P}` evaluates to `10 / 81`, which is strictly smaller than the
actual `CliNR_1` logical error bound `19 / 81 = clinr1ErrorBound c 2 0 (1 / 10) 0`. -/
theorem lemma3_literal_pbl_counterexample :
    let c : ImplementationConstants := ⟨1, 0, 0, 0⟩
    let n : ℕ := 2
    let r : ℕ := 0
    let p : ℝ := 1 / 10
    let q : ℝ := 0
    let literalPbl :=
      ((1 - (1 - p) ^ c.aP * (1 - q)) * (2 : ℝ) ^ (-(r : ℤ)) +
          2 * gp p (c.aV * n + c.bV)) /
        ((1 - p) ^ rsvBlockSize c n r * (1 - q)) + gp p (c.aI * n)
    literalPbl < clinr1ErrorBound c n r p q := by
  dsimp only
  rw [clinr1ErrorBound_eq_split, clinr1ErrorBoundSplit_eq_add, rsvBlockSize_eq_add,
    gp_eq_one_sub_pow, gp_eq_one_sub_pow]
  norm_num

/-! ### 8. Exact level-sum affine expected-gate-count bound -/

/-- Exact level-sum affine gate-count recurrence on a tree `u : OrderedTree k` with
multiplicative per-level factor `a` and additive per-block overhead `b`:
`a^k * u.treeSize + b * ∑_{j : Fin k} a^{k - 1 - j} * |subtreesAtHeight u j|`. -/
@[expose] noncomputable def affineGateFormula (a b : ℝ) {k : ℕ} (u : OrderedTree k) : ℝ :=
  a ^ k * (u.treeSize : ℝ) +
    b * ∑ j : Fin k, a ^ (k - 1 - j.1) * ((u.subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ)

theorem affineGateFormula_eq_add (a b : ℝ) {k : ℕ} (u : OrderedTree k) :
    affineGateFormula a b u =
      a ^ k * (u.treeSize : ℝ) +
        b * ∑ j : Fin k,
          a ^ (k - 1 - j.1) * ((u.subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ) := rfl

/-- Clean structural induction identity for `affineGateFormula` on an internal node. -/
theorem affineGateFormula_node {a b : ℝ} {d : ℕ} {u : OrderedTree (d + 1)}
    (hsum : (u.children.map OrderedTree.treeSize).sum = u.size) :
    (∑ i : Fin u.children.length, (a * affineGateFormula a b u.children[i] + b)) =
      affineGateFormula a b u := by
  have hsum_size :
      (∑ i : Fin u.children.length, (u.children[i].treeSize : ℝ)) = (u.size : ℝ) := by
    have hnat : (∑ i : Fin u.children.length, u.children[i].treeSize) =
        (u.children.map OrderedTree.treeSize).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [← Nat.cast_sum, hnat, hsum]
  have hsum_height : ∀ j : Fin d,
      (∑ i : Fin u.children.length,
          ((u.children[i].subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ)) =
        ((u.subtreesAtHeight j.1 (Nat.le_succ_of_le (le_of_lt j.2))).length : ℝ) := by
    intro j
    have hnat : (∑ i : Fin u.children.length,
          (u.children[i].subtreesAtHeight j.1 (le_of_lt j.2)).length) =
        (u.subtreesAtHeight j.1 (Nat.le_succ_of_le (le_of_lt j.2))).length := by
      rw [OrderedTree.subtreesAtHeight_of_le u (le_of_lt j.2), List.length_flatMap,
        ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    exact_mod_cast hnat
  simp only [affineGateFormula]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_size]
  have hu_sz : u.treeSize = u.size := rfl
  have hpow : a * a ^ d * (u.size : ℝ) = a ^ (d + 1) * (u.size : ℝ) := by ring
  rw [hu_sz, hpow, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul,
    OrderedTree.subtreesAtHeight_pred]
  have hshift :
      (∑ i : Fin u.children.length,
          a * b * ∑ j : Fin d,
            a ^ (d - 1 - j.1) *
              ((u.children[i].subtreesAtHeight j.1 (le_of_lt j.2)).length : ℝ)) =
        b * ∑ j : Fin d,
          a ^ (d - j.1) *
            ((u.subtreesAtHeight j.1 (Nat.le_succ_of_le (le_of_lt j.2))).length : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [show a * b = b * a by ring, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, hsum_height j]
    have hexp : d - 1 - j.1 + 1 = d - j.1 := by omega
    rw [← mul_assoc, mul_comm a (a ^ (d - 1 - j.1)), ← pow_succ, hexp]
  rw [hshift]
  ring

/-- **Exact level-sum affine gate bound**: if `u : OrderedTree k` is valid and obeys
`SatisfiesHeightBounds fanoutH rMinH rMaxH sMax u` with `rMaxH j ≤ rTop` for all `j`, every
strict height error bound `pBarFromBottom ... j ≤ qMax < 1` (`j < k`), and the single-level
expected gate count satisfies `((mTop + s) / ((1 - p)^mTop * (1 - qMax)) + A_I n) ≤ a * s + b`,
then `sHat ≤ affineGateFormula a b u`. -/
theorem treeExecution_affine_gates_le {c : ImplementationConstants} {n k rTop : ℕ}
    {p q sHat qMax a b : ℝ} {fanoutH rMinH rMaxH : ℕ → ℕ} {sMax : ℕ} {u : OrderedTree k}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hqMax : qMax < 1)
    (hvalid : u.IsValid)
    (hbnd : SatisfiesHeightBounds fanoutH rMinH rMaxH sMax u)
    (hrTop : ∀ j, rMaxH j ≤ rTop)
    (hpbar : ∀ j < k, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j ≤ qMax)
    (hstep : ∀ s : ℝ, 0 ≤ s →
      clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n rTop) p qMax s ≤ a * s + b)
    (E : TreeExecution c n p u q sHat) :
    sHat ≤ affineGateFormula a b u := by
  induction k generalizing q sHat with
  | zero =>
    rw [E.down.sHat_eq]
    simp [affineGateFormula, OrderedTree.treeSize]
  | succ d ih =>
    obtain ⟨_, hsum_cs, hvalid_cs⟩ := hvalid
    obtain ⟨_, hchildren⟩ := hbnd
    have hlt_sub : ∀ j < d, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1 :=
      fun j hj ↦ lt_of_le_of_lt (hpbar j (Nat.lt_succ_of_lt hj)) hqMax
    have hbar_d : pBarFromBottom c n p fanoutH rMinH rMaxH sMax d ≤ qMax :=
      hpbar d (Nat.lt_succ_self d)
    have hchild_le : ∀ i : Fin u.children.length,
        (E.wrapExec i).expectedGates ≤ a * affineGateFormula a b u.children[i] + b := by
      intro i
      have hmem : u.children[i] ∈ u.children := List.getElem_mem i.2
      obtain ⟨_, hrMax_i, hsub_bnd⟩ := hchildren u.children[i] hmem
      have hq_i : E.qChild i ≤ qMax :=
        (treeExecution_bounds_from_bottom hp0 hp1 hsub_bnd hlt_sub (E.subExec i)).1.trans hbar_d
      have hq_lt : E.qChild i < 1 := lt_of_le_of_lt hq_i hqMax
      have hs0_i : 0 ≤ E.sChild i := (E.subExec i).sHat_nonneg
      have hs_i : E.sChild i ≤ affineGateFormula a b u.children[i] :=
        ih (hvalid_cs u.children[i] hmem) hsub_bnd
          (fun j hj ↦ hpbar j (Nat.lt_succ_of_lt hj)) (E.subExec i)
      have h1 := lemma_clinr1_expectedGates hp1 hq_lt hs0_i (E.wrapExec i)
      have h2 := clinr1ExpectedGatesBoundSplit_mono c n hp0 hp1 hq_i hqMax
        (rsvBlockSize_mono c n (hrMax_i.trans (hrTop _))) hs0_i hs_i
      have h3 := hstep (affineGateFormula a b u.children[i]) (hs0_i.trans hs_i)
      exact (h1.trans h2).trans h3
    calc
      sHat ≤ ∑ i : Fin u.children.length, (E.wrapExec i).expectedGates := E.sHat_le
      _ ≤ ∑ i : Fin u.children.length, (a * affineGateFormula a b u.children[i] + b) :=
        Finset.sum_le_sum fun i _ ↦ hchild_le i
      _ = affineGateFormula a b u := affineGateFormula_node hsum_cs

/-- Canonical recursive execution witness for any `u : OrderedTree k` whose downward error bounds
stay strictly below `1`, constructed using `canonicalCliNR1Execution` (`n ≥ 1`, `0 ≤ p < 1`). -/
noncomputable def canonicalTreeExecution {c : ImplementationConstants} {n : ℕ}
    (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {fanoutH rMinH rMaxH : ℕ → ℕ} {sMax : ℕ} :
    ∀ {k : ℕ} (u : OrderedTree k),
      SatisfiesHeightBounds fanoutH rMinH rMaxH sMax u →
      (∀ j < k, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1) →
      Σ' (q : ℝ) (sHat : ℝ), TreeExecution c n p u q sHat
  | 0, u, _, _ =>
      ⟨gp p u.size, (u.size : ℝ),
        PLift.up ⟨gp_nonneg hp0 (le_of_lt hp1) u.size, le_rfl, rfl⟩⟩
  | d + 1, u, hbnd, hlt =>
      have hlt_sub : ∀ j < d, pBarFromBottom c n p fanoutH rMinH rMaxH sMax j < 1 :=
        fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)
      let sub : (i : Fin u.children.length) →
          Σ' (q : ℝ) (sHat : ℝ), TreeExecution c n p u.children[i] q sHat :=
        fun i ↦ canonicalTreeExecution hn hp0 hp1 u.children[i]
          (hbnd.2 u.children[i] (List.getElem_mem i.2)).2.2 hlt_sub
      let wrap : (i : Fin u.children.length) →
          CliNR1Execution c n u.children[i].treeChecks p (sub i).1 (sub i).2.1 := fun i ↦
        canonicalCliNR1Execution c hn u.children[i].treeChecks hp0 hp1 (sub i).2.2.q_nonneg
      let qSum : ℝ := ∑ i : Fin u.children.length, (wrap i).pLog
      let sSum : ℝ := ∑ i : Fin u.children.length, (wrap i).expectedGates
      have hq1_each : ∀ i : Fin u.children.length, (sub i).1 < 1 := fun i ↦
        lt_of_le_of_lt
          (treeExecution_bounds_from_bottom hp0 hp1
            (hbnd.2 u.children[i] (List.getElem_mem i.2)).2.2 hlt_sub (sub i).2.2).1
          (hlt d (Nat.lt_succ_self d))
      have hqSum0 : 0 ≤ qSum :=
        Finset.sum_nonneg fun i _ ↦
          canonicalCliNR1Execution_pLog_nonneg c hn u.children[i].treeChecks hp0 hp1
            (sub i).2.2.q_nonneg (hq1_each i)
      have hsSum0 : 0 ≤ sSum :=
        Finset.sum_nonneg fun i _ ↦
          canonicalCliNR1Execution_expectedGates_nonneg c hn u.children[i].treeChecks hp0 hp1
            (sub i).2.2.q_nonneg (hq1_each i) (sub i).2.2.sHat_nonneg
      ⟨qSum, sSum, ⟨fun i ↦ (sub i).1, fun i ↦ (sub i).2.1, fun i ↦ (sub i).2.2, wrap,
        hqSum0, le_rfl, hsSum0, le_rfl⟩⟩

end Papers.arxiv_2511_22624
