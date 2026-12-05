module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Sergeev, "Generative Logic: A
   Deterministic Reasoning Engine", arXiv:2508.00017, https://arxiv.org/abs/2508.00017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00017.ConjecturePipeline
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Logic Block Grid, Hash-Table Inference, Tree Sharing, Partitioning, and Proof Graphs

This module formalizes the compilation, execution, and auditable proof-graph architecture of
Generative Logic (`main.tex`, Section 2 items 4–6, Section 3.1,
and Sections 3.5–3.7, lines 175–222 and 417–514).

## Main definitions

- `Papers.arxiv_2508_00017.HashRule`: implication key-value rule `(key, val)` stored in a Logic
  Block's local hash table (`main.tex:191-197, 455`).
- `Papers.arxiv_2508_00017.stepOp`, `iterStep`, and `deductiveClosure`: monotone hash-inference
  consequence operator (`OrderHom`), finite-cycle iteration, and least fixed point.
- `Papers.arxiv_2508_00017.peekAndPruneEmit` and `exhaustiveEmit`: peek-and-prune prefix lookup
  vs. exhaustive hash probing (`main.tex:457`).
- `Papers.arxiv_2508_00017.chainExecute`: sequential execution over a compiled chain of Logic
  Blocks (`main.tex:421-442, 447-449`).
- `Papers.arxiv_2508_00017.FiresAtBlock`: local-LE key-partitioning predicate requiring every
  hash key to contain at least one locally generated expression (`main.tex:459`).
- `Papers.arxiv_2508_00017.ProofNode` and `ValidProofGraph`: finite acyclic proof graph with
  explicit provenance pointers for independent replay verification (`main.tex:181, 480-507, 611`).

## Main results

- `Papers.arxiv_2508_00017.deductiveClosure_sound` and `deductiveClosure_eq_iUnion_iterStep`:
  semantic soundness and finitary reachability of hash-table forward chaining.
- `Papers.arxiv_2508_00017.peekAndPruneEmit_eq_exhaustiveEmit`: peek-and-prune prefix filtering
  is exact (zero loss of completeness and zero unsoundness, `main.tex:457`).
- `Papers.arxiv_2508_00017.chainExecute_eq_deductiveClosure_union` and
  `prefixTree_sharing_equiv`: compiling conjectures onto distributed Logic Block chains and sharing
  common prefixes in a tree preserves exact derived sets (`main.tex:421-442`).
- `Papers.arxiv_2508_00017.existsUnique_firesAtBlock_of_nonempty`: unique-block attribution —
  along any monotone chain of Logic Blocks, every nonempty derivable key fires in a unique block
  (`main.tex:459`), with `not_firesAtBlock_nil` witnessing sharpness for empty keys.
- `Papers.arxiv_2508_00017.contradiction_block_sound_semantic` and
  `contradiction_block_sound_nd`: soundness of proof-by-contradiction block extension
  `A → B → C → ¬D` (`main.tex:461-464`).
- `Papers.arxiv_2508_00017.validProofGraph_replay_sound` and
  `iterStep_exists_validProofGraph`: soundness and completeness of independent proof-graph replay
  verification (`main.tex:181, 500-507, 611`).
-/

public section

namespace Papers.arxiv_2508_00017

open Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-! ### Section 3.1 & 3.6.2: Hash-Table Implication Rules and Deductive Closure -/

/-- A hash-table implication rule `(A₁ ∧ … ∧ Aₘ) ⟹ C` stored in a Logic Block (`main.tex:191-197`),
where `key` is the list of premise expressions and `val` is the emitted conclusion. -/
@[ext]
structure HashRule (Expr : Type*) where
  /-- Premise expressions forming the hash key. -/
  key : List Expr
  /-- Conclusion expression returned as the hash value. -/
  val : Expr
  deriving DecidableEq

/-- Semantic validity of a `HashRule` under a truth predicate `sat : Expr → Prop`. -/
def HashRule.Valid {Expr : Type*} (sat : Expr → Prop) (r : HashRule Expr) : Prop :=
  (∀ e ∈ r.key, sat e) → sat r.val

/-- Single-cycle hash-inference operator on a set of known expressions, retaining `base` and
currently known expressions while firing every rule whose premise key is satisfied
(`main.tex:197, 451-457`). -/
def stepOp {Expr : Type*} (rules : List (HashRule Expr)) (base : Set Expr) :
    Set Expr →o Set Expr where
  toFun S := base ∪ S ∪ {e | ∃ r ∈ rules, r.val = e ∧ ∀ x ∈ r.key, x ∈ S}
  monotone' S₁ S₂ hS e he := by
    rcases he with (hb | hs) | ⟨r, hr, rfl, hkey⟩
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr (hS hs))
    · exact Or.inr ⟨r, hr, rfl, fun x hx ↦ hS (hkey x hx)⟩

/-- Finite-cycle iterative execution of hash-table inference starting from `base`. -/
def iterStep {Expr : Type*} (rules : List (HashRule Expr)) (base : Set Expr) : ℕ → Set Expr
  | 0 => base
  | n + 1 => stepOp rules base (iterStep rules base n)

/-- Full deductive closure of `base` under `rules`, defined as the least fixed point of
`stepOp rules base`. -/
def deductiveClosure {Expr : Type*} (rules : List (HashRule Expr)) (base : Set Expr) : Set Expr :=
  OrderHom.lfp (stepOp rules base)

/-- Monotonicity of `iterStep` in the cycle count `n`. -/
theorem iterStep_mono {Expr : Type*} (rules : List (HashRule Expr)) (base : Set Expr) :
    Monotone (iterStep rules base) := by
  apply monotone_nat_of_le_succ
  intro n e he
  exact Or.inl (Or.inr he)

/-- Base expressions lie in `deductiveClosure rules base`. -/
theorem base_subset_deductiveClosure {Expr : Type*} (rules : List (HashRule Expr))
    (base : Set Expr) : base ⊆ deductiveClosure rules base := by
  intro e he
  rw [deductiveClosure, ← OrderHom.map_lfp]
  exact Or.inl (Or.inl he)

/-- `deductiveClosure rules base` is closed under firing every rule in `rules`. -/
theorem rule_mem_deductiveClosure {Expr : Type*} {rules : List (HashRule Expr)} {base : Set Expr}
    {r : HashRule Expr} (hr : r ∈ rules)
    (hkey : ∀ x ∈ r.key, x ∈ deductiveClosure rules base) :
    r.val ∈ deductiveClosure rules base := by
  rw [deductiveClosure, ← OrderHom.map_lfp]
  exact Or.inr ⟨r, hr, rfl, hkey⟩

/-- Every finite cycle `iterStep rules base n` is contained in `deductiveClosure rules base`. -/
theorem iterStep_subset_deductiveClosure {Expr : Type*} (rules : List (HashRule Expr))
    (base : Set Expr) (n : ℕ) :
    iterStep rules base n ⊆ deductiveClosure rules base := by
  induction n with
  | zero => exact base_subset_deductiveClosure rules base
  | succ k ih =>
    have hstep := (stepOp rules base).monotone ih
    simpa only [iterStep, deductiveClosure, OrderHom.map_lfp] using hstep

private theorem list_subset_iUnion_of_mono {Expr : Type*} {F : ℕ → Set Expr}
    (hmono : Monotone F) :
    ∀ {l : List Expr}, (∀ x ∈ l, x ∈ ⋃ n, F n) → ∃ N : ℕ, ∀ x ∈ l, x ∈ F N
  | [], _ => ⟨0, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | a :: t, hall => by
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hall a List.mem_cons_self)
    obtain ⟨n₂, hn₂⟩ := list_subset_iUnion_of_mono hmono
      (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))
    refine ⟨max n₁ n₂, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hmono (le_max_left n₁ n₂) hn₁
    · exact hmono (le_max_right n₁ n₂) (hn₂ x hmem)

/-- Finitary compactness of hash-table deduction: the least fixed point `deductiveClosure` equals
the countable union of finite-cycle iterations `iterStep rules base n`. -/
theorem deductiveClosure_eq_iUnion_iterStep {Expr : Type*} (rules : List (HashRule Expr))
    (base : Set Expr) :
    deductiveClosure rules base = ⋃ n : ℕ, iterStep rules base n := by
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le (stepOp rules base)
    intro e he
    rcases he with (hb | hs) | ⟨r, hr, rfl, hkey⟩
    · exact Set.mem_iUnion.mpr ⟨0, hb⟩
    · exact hs
    · obtain ⟨N, hN⟩ := list_subset_iUnion_of_mono (iterStep_mono rules base) hkey
      exact Set.mem_iUnion.mpr ⟨N + 1, Or.inr ⟨r, hr, rfl, hN⟩⟩
  · exact Set.iUnion_subset (iterStep_subset_deductiveClosure rules base)

/-- Semantic soundness of hash-table forward chaining (`main.tex:191-197, 450-457`): if all rules
and base facts satisfy `sat`, then every expression in `deductiveClosure rules base` satisfies
`sat`. -/
theorem deductiveClosure_sound {Expr : Type*} (rules : List (HashRule Expr)) (base : Set Expr)
    (sat : Expr → Prop) (hrules : ∀ r ∈ rules, r.Valid sat) (hbase : ∀ e ∈ base, sat e) :
    ∀ e ∈ deductiveClosure rules base, sat e := by
  have hle : deductiveClosure rules base ⊆ {e | sat e} := by
    apply OrderHom.lfp_le (stepOp rules base)
    intro e he
    rcases he with (hb | hs) | ⟨r, hr, rfl, hkey⟩
    · exact hbase e hb
    · exact hs
    · exact hrules r hr hkey
  exact fun e he ↦ hle he

/-- Monotonicity of `deductiveClosure` in the base set of facts. -/
theorem deductiveClosure_mono_base {Expr : Type*} (rules : List (HashRule Expr))
    {A B : Set Expr} (hAB : A ⊆ B) :
    deductiveClosure rules A ⊆ deductiveClosure rules B := by
  apply OrderHom.lfp_le (stepOp rules A)
  intro e he
  rcases he with (hb | hs) | ⟨r, hr, rfl, hkey⟩
  · exact base_subset_deductiveClosure rules B (hAB hb)
  · exact hs
  · exact rule_mem_deductiveClosure hr hkey

/-- Closure absorption law: adding `B` after closing `A` yields the exact same deductive closure as
closing `A ∪ B` directly. -/
theorem deductiveClosure_union_left {Expr : Type*} (rules : List (HashRule Expr))
    (A B : Set Expr) :
    deductiveClosure rules (deductiveClosure rules A ∪ B) = deductiveClosure rules (A ∪ B) := by
  apply Set.Subset.antisymm
  · apply OrderHom.lfp_le (stepOp rules (deductiveClosure rules A ∪ B))
    intro e he
    rcases he with ((hA | hB) | hs) | ⟨r, hr, rfl, hkey⟩
    · exact deductiveClosure_mono_base rules Set.subset_union_left hA
    · exact base_subset_deductiveClosure rules (A ∪ B) (Or.inr hB)
    · exact hs
    · exact rule_mem_deductiveClosure hr hkey
  · apply deductiveClosure_mono_base rules
    exact Set.union_subset_union_left B (base_subset_deductiveClosure rules A)

/-! ### Section 3.6.2: Exactness of Peek-and-Prune Prefix Filtering -/

/-- A candidate sequence `pfx` passes the hash-table prefix check if it is a prefix of the key of
some stored implication rule (`main.tex:457`). -/
def isKeyPrefix {Expr : Type*} (rules : List (HashRule Expr)) (pfx : List Expr) : Prop :=
  ∃ r ∈ rules, pfx <+: r.key

/-- A candidate key `pfx` survives peek-and-prune weaving from `facts` iff every element lies in
`facts` and every intermediate prefix `q <+: pfx` passed `isKeyPrefix rules` (`main.tex:457`). -/
def AdmissiblePrefix {Expr : Type*} (rules : List (HashRule Expr)) (facts : Set Expr)
    (pfx : List Expr) : Prop :=
  (∀ e ∈ pfx, e ∈ facts) ∧ ∀ q, q <+: pfx → isKeyPrefix rules q

/-- Expressions emitted in one cycle by peek-and-prune prefix-pruned weaving (`main.tex:457`). -/
def peekAndPruneEmit {Expr : Type*} (rules : List (HashRule Expr)) (facts : Set Expr) : Set Expr :=
  {e | ∃ r ∈ rules, r.val = e ∧ AdmissiblePrefix rules facts r.key}

/-- Expressions emitted in one cycle by exhaustive hash lookup over all known facts. -/
def exhaustiveEmit {Expr : Type*} (rules : List (HashRule Expr)) (facts : Set Expr) : Set Expr :=
  {e | ∃ r ∈ rules, r.val = e ∧ ∀ x ∈ r.key, x ∈ facts}

/-- Lossless exactness of peek-and-prune (`main.tex:457`): abandoning branches whose prefix does not
occur as a key prefix in the hash table computes the exact same set of conclusions as exhaustive
lookup. -/
theorem peekAndPruneEmit_eq_exhaustiveEmit {Expr : Type*} (rules : List (HashRule Expr))
    (facts : Set Expr) :
    peekAndPruneEmit rules facts = exhaustiveEmit rules facts := by
  ext e
  constructor
  · rintro ⟨r, hr, rfl, hkey, -⟩
    exact ⟨r, hr, rfl, hkey⟩
  · rintro ⟨r, hr, rfl, hkey⟩
    exact ⟨r, hr, rfl, hkey, fun q hq ↦ ⟨r, hr, hq⟩⟩

/-! ### Section 3.5: Distributed Logic-Block Chains and Prefix-Tree Resource Sharing -/

/-- Execution of a compiled sequence of Logic Blocks `[b₁, …, bₖ]` (`main.tex:421-442, 447-449`),
where each block merges incoming parent mail with its local disintegrated expressions and forwards
its deductive closure to the next block. -/
def chainExecute {Expr : Type*} (rules : List (HashRule Expr)) (incoming : Set Expr) :
    List (Set Expr) → Set Expr
  | [] => deductiveClosure rules incoming
  | b :: rest => chainExecute rules (deductiveClosure rules (incoming ∪ b)) rest

/-- Equivalence of distributed Logic-Block chain execution with flat deductive closure over the
union of all premises along the chain (`main.tex:421-433`). -/
theorem chainExecute_eq_deductiveClosure_union {Expr : Type*} (rules : List (HashRule Expr)) :
    ∀ (chain : List (Set Expr)) (incoming : Set Expr),
      chainExecute rules incoming chain =
        deductiveClosure rules (incoming ∪ ⋃ b ∈ chain, b)
  | [], incoming => by
    simp [chainExecute]
  | b :: rest, incoming => by
    simp only [chainExecute]
    rw [chainExecute_eq_deductiveClosure_union rules rest
      (deductiveClosure rules (incoming ∪ b))]
    rw [deductiveClosure_union_left]
    congr 1
    ext x
    simp [Set.mem_iUnion, or_assoc]

/-- Semantic soundness of distributed Logic-Block chain execution. -/
theorem chainExecute_sound {Expr : Type*} (rules : List (HashRule Expr))
    (incoming : Set Expr) (chain : List (Set Expr)) (sat : Expr → Prop)
    (hrules : ∀ r ∈ rules, r.Valid sat)
    (hinc : ∀ e ∈ incoming, sat e)
    (hchain : ∀ b ∈ chain, ∀ e ∈ b, sat e) :
    ∀ e ∈ chainExecute rules incoming chain, sat e := by
  rw [chainExecute_eq_deductiveClosure_union]
  apply deductiveClosure_sound rules _ sat hrules
  intro e he
  rcases he with h1 | h2
  · exact hinc e h1
  · simp only [Set.mem_iUnion] at h2
    rcases h2 with ⟨b, hb, heb⟩
    exact hchain b hb e heb

/-- Prefix-tree resource sharing equivalence (`main.tex:434-442`): computing a shared conjecture
prefix `shared` once in a shared root subtree and fanning out its output to child branches `tail`
yields the exact same derived set as executing `shared ++ tail` independently. -/
theorem prefixTree_sharing_equiv {Expr : Type*} (rules : List (HashRule Expr))
    (incoming : Set Expr) (shared tail : List (Set Expr)) :
    chainExecute rules incoming (shared ++ tail) =
      chainExecute rules (chainExecute rules incoming shared) tail := by
  induction shared generalizing incoming with
  | nil =>
    simp only [List.nil_append, chainExecute]
    rw [chainExecute_eq_deductiveClosure_union, chainExecute_eq_deductiveClosure_union,
      deductiveClosure_union_left]
  | cons b rest ih =>
    simp only [List.cons_append, chainExecute]
    exact ih (deductiveClosure rules (incoming ∪ b))

/-! ### Section 3.6.2: Local-LE Key Partitioning / Unique-Block Attribution -/

/-- The local-LE attribution constraint (`main.tex:459`): given a cumulative chain of available
fact sets `F : Fin (k + 1) → Set Expr` along `k` Logic Blocks (where `F i.castSucc` is external
parent mail entering block `i` and `F i.succ \ F i.castSucc` are block `i`'s locally generated LEs),
a rule premise key `key` fires at block `i` iff all premises in `key` are available at block `i`
and at least one premise is locally generated in block `i`. -/
def FiresAtBlock {Expr : Type*} {k : ℕ} (F : Fin (k + 1) → Set Expr)
    (i : Fin k) (key : List Expr) : Prop :=
  (∀ e ∈ key, e ∈ F i.succ) ∧ ∃ e ∈ key, e ∈ F i.succ ∧ e ∉ F i.castSucc

/-- Every expression in a firing key is present in block `i`'s output fact set. -/
theorem FiresAtBlock.all_mem {Expr : Type*} {k : ℕ} {F : Fin (k + 1) → Set Expr}
    {i : Fin k} {key : List Expr} (h : FiresAtBlock F i key) :
    ∀ e ∈ key, e ∈ F i.succ :=
  h.1

/-- Every firing key contains at least one expression newly generated in block `i`. -/
theorem FiresAtBlock.exists_local {Expr : Type*} {k : ℕ} {F : Fin (k + 1) → Set Expr}
    {i : Fin k} {key : List Expr} (h : FiresAtBlock F i key) :
    ∃ e ∈ key, e ∈ F i.succ ∧ e ∉ F i.castSucc :=
  h.2

/-- Boundary sharpness of the local-LE optimization (`main.tex:459`): an empty premise key `[]`
(a 0-premise rule) never satisfies `FiresAtBlock` at any block. -/
theorem not_firesAtBlock_nil {Expr : Type*} {k : ℕ} (F : Fin (k + 1) → Set Expr) (i : Fin k) :
    ¬ FiresAtBlock F i [] := by
  rintro ⟨-, e, he, -⟩
  exact List.not_mem_nil he

/-- Unique-block attribution theorem (`main.tex:459`): along any monotone chain of Logic Block fact
sets `F 0 ⊆ F 1 ⊆ … ⊆ F k` with `F 0 = ∅`, requiring every hash key to contain at least one locally
generated LE guarantees that every nonempty key whose premises become available by block `k` is
computed in one and only one Logic Block (zero missed and zero duplicate inferences). -/
theorem existsUnique_firesAtBlock_of_nonempty {Expr : Type*} {k : ℕ}
    {F : Fin (k + 1) → Set Expr} (hmono : Monotone F) (hzero : F 0 = ∅)
    {key : List Expr} (hne : key ≠ []) (havail : ∀ e ∈ key, e ∈ F (Fin.last k)) :
    ∃! i : Fin k, FiresAtBlock F i key := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j ↦ ∀ e ∈ key, e ∈ F j)
  have hS_ne : S.Nonempty := by
    refine ⟨Fin.last k, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact havail
  let j₀ : Fin (k + 1) := S.min' hS_ne
  have hj₀_mem : ∀ e ∈ key, e ∈ F j₀ := by
    have hmem := S.min'_mem hS_ne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  have hj₀_ne_zero : j₀ ≠ 0 := by
    intro h0
    obtain ⟨e₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have he₀ : e₀ ∈ F 0 := h0 ▸ hj₀_mem e₀ List.mem_cons_self
    rw [hzero] at he₀
    exact Set.notMem_empty e₀ he₀
  let i₀ : Fin k := ⟨j₀.val - 1, by omega⟩
  have hi₀_succ : i₀.succ = j₀ := by
    ext
    have hpos : 0 < j₀.val := Nat.pos_of_ne_zero (fun hv ↦ hj₀_ne_zero (Fin.ext hv))
    simp [i₀]
    omega
  have hi₀_cast_lt : i₀.castSucc < j₀ := by
    rw [← hi₀_succ]
    exact Fin.castSucc_lt_succ
  have hi₀_not_all : ¬ ∀ e ∈ key, e ∈ F i₀.castSucc := by
    intro hall
    have hmem : i₀.castSucc ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall
    have hle : j₀ ≤ i₀.castSucc := S.min'_le i₀.castSucc hmem
    exact not_lt_of_ge hle hi₀_cast_lt
  push Not at hi₀_not_all
  obtain ⟨e₀, he₀_key, he₀_not⟩ := hi₀_not_all
  refine ⟨i₀, ?_, ?_⟩
  · refine ⟨fun e he ↦ hi₀_succ.symm ▸ hj₀_mem e he,
      e₀, he₀_key, hi₀_succ.symm ▸ hj₀_mem e₀ he₀_key, he₀_not⟩
  · rintro i ⟨hi_all, e₁, he₁_key, -, he₁_not⟩
    have hi_succ_mem : i.succ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi_all
    have hj₀_le : j₀ ≤ i.succ := S.min'_le i.succ hi_succ_mem
    have hle_i : i₀ ≤ i := by
      rw [← hi₀_succ] at hj₀_le
      have hv : i₀.val + 1 ≤ i.val + 1 := hj₀_le
      exact Fin.le_iff_val_le_val.mpr (by omega)
    have hnot_lt : ¬ i₀ < i := by
      intro hlt
      have hj₀_le_cast : j₀ ≤ i.castSucc := by
        rw [← hi₀_succ]
        exact Fin.le_iff_val_le_val.mpr (by
          have : i₀.val < i.val := hlt
          simp only [Fin.val_succ, Fin.val_castSucc]
          omega)
      exact he₁_not (hmono hj₀_le_cast (hj₀_mem e₁ he₁_key))
    exact le_antisymm (not_lt.mp hnot_lt) hle_i

/-! ### Section 3.6.3: Proof by Contradiction in Reasoning Contexts -/

/-- Semantic soundness of GL's proof-by-contradiction block extension (`main.tex:461-464`): if
attaching the negated conclusion block `{¬D}` to a premise chain `[A₁, …, Aₖ]` derives a
contradictory pair `(P, ¬P)` under sound hash rules, then the regularized conjecture
`A₁ → … → Aₖ → D` holds semantically. -/
theorem contradiction_block_sound_semantic {Atom : Type*}
    (rules : List (HashRule (Proposition Atom)))
    (premises : List (Proposition Atom)) (concl : Proposition Atom)
    (v : Atom → Prop) (hrules : ∀ r ∈ rules, r.Valid (evalProp v))
    {P : Proposition Atom}
    (hP : P ∈ chainExecute rules ∅
      (premises.map (fun A ↦ ({A} : Set (Proposition Atom))) ++ [{Proposition.neg concl}]))
    (hnotP : Proposition.neg P ∈ chainExecute rules ∅
      (premises.map (fun A ↦ ({A} : Set (Proposition Atom))) ++ [{Proposition.neg concl}])) :
    evalProp v (regularizedImp premises concl) := by
  classical
  rw [evalProp_regularizedImp_iff]
  intro hprem
  by_contra hnotD
  have hchain :
      ∀ b ∈ premises.map (fun A ↦ ({A} : Set (Proposition Atom))) ++ [{Proposition.neg concl}],
        ∀ e ∈ b, evalProp v e := by
    intro b hb e he
    rcases List.mem_append.mp hb with hpre | hneg
    · obtain ⟨A, hA, hAb⟩ := List.mem_map.mp hpre
      subst hAb
      rcases Set.mem_singleton_iff.mp he with rfl
      exact hprem e hA
    · rcases List.mem_singleton.mp hneg with rfl
      rcases Set.mem_singleton_iff.mp he with rfl
      exact (evalProp_neg v concl).mpr hnotD
  have h1 := chainExecute_sound rules ∅ _ (evalProp v) hrules (fun _ h ↦ False.elim h) hchain P hP
  have h2 := chainExecute_sound rules ∅ _ (evalProp v) hrules (fun _ h ↦ False.elim h) hchain
    (Proposition.neg P) hnotP
  exact ((evalProp_neg v P).mp h2) h1

/-- Syntactic soundness of GL's proof-by-contradiction reasoning context in `Cslib` classical
natural deduction (`main.tex:463`): if the extended chain `A₁ → … → Aₖ → ¬D` derives contradictory
formulas `P` and `¬P`, then `A₁ → … → Aₖ → D` is a globally valid theorem. -/
theorem contradiction_block_sound_nd {Atom : Type*} [DecidableEq Atom]
    (ps : List (Proposition Atom)) (concl P : Proposition Atom)
    (hP : DerivableIn (ND (CPL Atom)) (insert (Proposition.neg concl) ps.toFinset ⊢ P))
    (hnotP : DerivableIn (ND (CPL Atom))
      (insert (Proposition.neg concl) ps.toFinset ⊢ Proposition.neg P)) :
    DerivableIn (ND (CPL Atom)) (∅ ⊢ regularizedImp ps concl) := by
  obtain ⟨DP⟩ := hP
  obtain ⟨DnotP⟩ := hnotP
  have hbot : (ND (CPL Atom))⇓(insert (Proposition.neg concl) ps.toFinset ⊢ ⊥) :=
    Derivation.impE DnotP DP
  have hconcl : DerivableIn (ND (CPL Atom)) (ps.toFinset ⊢ concl) :=
    ⟨byContra hbot⟩
  have hunion : DerivableIn (ND (CPL Atom)) ((∅ ∪ ps.toFinset) ⊢ concl) := by
    simpa only [Finset.empty_union] using hconcl
  exact deriv_regularizedImp_of_ctx ps hunion

/-! ### Section 2 item 6, Section 3.7, Section 5.1: Auditable Proof Graphs & Replay Verification -/

/-- Explicit provenance justification attached to each step of an auditable GL proof graph
(`main.tex:181, 500-507, 611`). -/
inductive StepJustification : Type where
  /-- Step introduced directly from an initial axiom or premise. -/
  | axiomStep
  /-- Step derived by applying rule `ruleIdx` to previously derived parent step indices. -/
  | ruleStep (ruleIdx : ℕ) (parents : List ℕ)
  deriving DecidableEq

/-- A single hyperlinked node in a GL proof graph (`main.tex:502-506`), pairing the derived
expression with its explicit justification. -/
@[ext]
structure ProofNode (Expr : Type*) where
  /-- The derived Logical Entity or statement at this proof step. -/
  expr : Expr
  /-- The explicit provenance justification for `expr`. -/
  just : StepJustification
  deriving DecidableEq

/-- Independent step-by-step replay verifier for a GL proof graph (`main.tex:181, 506, 611`):
every node `i` is either an initial axiom or an inference via some rule `rules[rIdx]` whose parent
indices strictly precede `i` (ensuring a finite DAG) and whose expressions match `rules[rIdx].key`.
-/
def ValidProofGraph {Expr : Type*} (rules : List (HashRule Expr)) (axioms : Set Expr)
    (graph : List (ProofNode Expr)) : Prop :=
  ∀ (i : ℕ) (hi : i < graph.length),
    match graph[i] with
    | ⟨e, .axiomStep⟩ => e ∈ axioms
    | ⟨e, .ruleStep rIdx parents⟩ =>
      ∃ (hr : rIdx < rules.length),
        (∀ p ∈ parents, p < i) ∧
        (∀ (k : ℕ) (hk : k < parents.length),
          ∃ (hp : parents[k] < graph.length) (hk' : k < rules[rIdx].key.length),
            graph[parents[k]].expr = rules[rIdx].key[k]) ∧
        parents.length = rules[rIdx].key.length ∧
        e = rules[rIdx].val

/-- Soundness of independent proof-graph replay verification (`main.tex:506, 611`): any proof graph
passing `ValidProofGraph` guarantees semantic truth of every derived step (including the final goal)
without trusting the internal search engine. -/
theorem validProofGraph_replay_sound {Expr : Type*} (rules : List (HashRule Expr))
    (axioms : Set Expr) (graph : List (ProofNode Expr)) (sat : Expr → Prop)
    (hrules : ∀ r ∈ rules, r.Valid sat) (hax : ∀ e ∈ axioms, sat e)
    (hvalid : ValidProofGraph rules axioms graph) :
    ∀ (i : ℕ) (hi : i < graph.length), sat graph[i].expr := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hstep := hvalid i hi
    rcases hnode : graph[i] with ⟨e, j⟩
    rw [hnode] at hstep
    cases j with
    | axiomStep => exact hax e hstep
    | ruleStep rIdx parents =>
      rcases hstep with ⟨hr, hlt, hmatch, hlen, rfl⟩
      apply hrules rules[rIdx] (List.getElem_mem hr)
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk_par : k < parents.length := hlen.symm ▸ hk
      obtain ⟨hp, _, heq⟩ := hmatch k hk_par
      have hp_lt_i : parents[k] < i := hlt parents[k] (List.getElem_mem hk_par)
      rw [← heq]
      exact ih parents[k] hp_lt_i hp

private def shiftJust (offset : ℕ) : StepJustification → StepJustification
  | .axiomStep => .axiomStep
  | .ruleStep rIdx parents => .ruleStep rIdx (parents.map (· + offset))

private def shiftGraph {Expr : Type*} (offset : ℕ) (g : List (ProofNode Expr)) :
    List (ProofNode Expr) :=
  g.map (fun n ↦ ⟨n.expr, shiftJust offset n.just⟩)

private theorem validProofGraph_append {Expr : Type*} {rules : List (HashRule Expr)}
    {axioms : Set Expr} {g₁ g₂ : List (ProofNode Expr)}
    (h₁ : ValidProofGraph rules axioms g₁) (h₂ : ValidProofGraph rules axioms g₂) :
    ValidProofGraph rules axioms (g₁ ++ shiftGraph g₁.length g₂) := by
  intro i hi
  by_cases hlt : i < g₁.length
  · have hget : (g₁ ++ shiftGraph g₁.length g₂)[i] = g₁[i] := List.getElem_append_left hlt
    rw [hget]
    have hstep := h₁ i hlt
    rcases hnode : g₁[i] with ⟨e, j⟩
    rw [hnode] at hstep
    cases j with
    | axiomStep => exact hstep
    | ruleStep rIdx parents =>
      rcases hstep with ⟨hr, hplt, hmatch, hlen, rfl⟩
      refine ⟨hr, hplt, ?_, hlen, rfl⟩
      intro k hk
      obtain ⟨hp, hk', heq⟩ := hmatch k hk
      refine ⟨by simp [shiftGraph]; omega, hk', ?_⟩
      rw [List.getElem_append_left hp]
      exact heq
  · have hlen2 : i - g₁.length < g₂.length := by
      simp only [List.length_append, shiftGraph, List.length_map] at hi
      omega
    have hget : (g₁ ++ shiftGraph g₁.length g₂)[i] =
        ⟨g₂[i - g₁.length].expr, shiftJust g₁.length g₂[i - g₁.length].just⟩ := by
      rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp [shiftGraph]
    rw [hget]
    have hstep := h₂ (i - g₁.length) hlen2
    rcases hnode : g₂[i - g₁.length] with ⟨e, j⟩
    rw [hnode] at hstep
    cases j with
    | axiomStep => exact hstep
    | ruleStep rIdx parents =>
      rcases hstep with ⟨hr, hplt, hmatch, hlen, rfl⟩
      simp only [shiftJust]
      refine ⟨hr, ?_, ?_, by simp only [List.length_map, hlen], trivial⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have := hplt q hq
        omega
      · intro k hk
        have hk' : k < parents.length := by simpa using hk
        obtain ⟨hp, hkr, heq⟩ := hmatch k hk'
        have hp_lt :
            (parents.map (· + g₁.length))[k] < (g₁ ++ shiftGraph g₁.length g₂).length := by
          simp only [List.getElem_map, List.length_append, shiftGraph, List.length_map]
          omega
        refine ⟨hp_lt, hkr, ?_⟩
        simp only [List.getElem_map, List.getElem_append_right (Nat.le_add_left _ _),
          shiftGraph, Nat.add_sub_cancel]
        exact heq

private theorem exists_validProofGraph_list {Expr : Type*} {rules : List (HashRule Expr)}
    {axioms : Set Expr} :
    ∀ {l : List Expr},
      (∀ e ∈ l, ∃ g : List (ProofNode Expr),
        ValidProofGraph rules axioms g ∧ ∃ (idx : ℕ) (hidx : idx < g.length), g[idx].expr = e) →
      ∃ (g : List (ProofNode Expr)) (idxs : List ℕ),
        ValidProofGraph rules axioms g ∧
        idxs.length = l.length ∧
        ∀ (k : ℕ) (hk : k < idxs.length),
          ∃ (hp : idxs[k] < g.length) (hl : k < l.length), g[idxs[k]].expr = l[k]
  | [], _ => ⟨[], [], fun _ h ↦ False.elim (Nat.not_lt_zero _ h), rfl,
      fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | a :: t, hall => by
    obtain ⟨g₁, hg₁, idx₁, hidx₁, heq₁⟩ := hall a List.mem_cons_self
    obtain ⟨g₂, idxs₂, hg₂, hlen₂, hmatch₂⟩ :=
      exists_validProofGraph_list (fun e he ↦ hall e (List.mem_cons_of_mem a he))
    refine ⟨g₁ ++ shiftGraph g₁.length g₂, idx₁ :: idxs₂.map (· + g₁.length),
      validProofGraph_append hg₁ hg₂, by simp [hlen₂], ?_⟩
    intro k hk
    cases k with
    | zero =>
      refine ⟨by simp [shiftGraph]; omega, Nat.zero_lt_succ _, ?_⟩
      simp only [List.getElem_cons_zero]
      rw [List.getElem_append_left hidx₁]
      exact heq₁
    | succ m =>
      have hm : m < idxs₂.length := by simpa using hk
      obtain ⟨hp, hl, heq⟩ := hmatch₂ m hm
      refine ⟨by simp [shiftGraph]; omega, Nat.succ_lt_succ hl, ?_⟩
      simp only [List.getElem_cons_succ, List.getElem_map]
      rw [List.getElem_append_right (Nat.le_add_left _ _)]
      simp [shiftGraph, heq]

/-- Completeness of provenance recording (`main.tex:142, 181, 504`): every expression derived by
hash-table forward chaining in `n` cycles admits a finite, independently verifiable
`ValidProofGraph` witnessing its full derivation from `axioms` and `rules`. -/
theorem iterStep_exists_validProofGraph {Expr : Type*} (rules : List (HashRule Expr))
    (axioms : Set Expr) :
    ∀ (n : ℕ) {e : Expr}, e ∈ iterStep rules axioms n →
      ∃ g : List (ProofNode Expr),
        ValidProofGraph rules axioms g ∧ ∃ (idx : ℕ) (hidx : idx < g.length), g[idx].expr = e
  | 0, e, he => by
    refine ⟨[⟨e, .axiomStep⟩], ?_, 0, by simp, rfl⟩
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact he
  | n + 1, e, he => by
    rcases he with (hax | hprev) | ⟨r, hr, rfl, hkey⟩
    · refine ⟨[⟨e, .axiomStep⟩], ?_, 0, by simp, rfl⟩
      intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      exact hax
    · exact iterStep_exists_validProofGraph rules axioms n hprev
    · obtain ⟨rIdx, hrIdx, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨g, idxs, hg, hlen, hmatch⟩ :=
        exists_validProofGraph_list
          (fun x hx ↦ iterStep_exists_validProofGraph rules axioms n (hkey x hx))
      refine ⟨g ++ [⟨rules[rIdx].val, .ruleStep rIdx idxs⟩], ?_, g.length, by simp, by simp⟩
      intro i hi
      by_cases hlt : i < g.length
      · rw [List.getElem_append_left hlt]
        have hstep := hg i hlt
        rcases hnode : g[i] with ⟨x, j⟩
        rw [hnode] at hstep
        cases j with
        | axiomStep => exact hstep
        | ruleStep r' ps =>
          rcases hstep with ⟨hr', hplt, hm, hl', rfl⟩
          refine ⟨hr', hplt, ?_, hl', rfl⟩
          intro k hk
          obtain ⟨hp, hk', heq⟩ := hm k hk
          refine ⟨by simp; omega, hk', ?_⟩
          rw [List.getElem_append_left hp]
          exact heq
      · have hi_eq : i = g.length := by
          simp only [List.length_append, List.length_singleton] at hi
          omega
        subst hi_eq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        refine ⟨hrIdx, ?_, ?_, hlen, trivial⟩
        · intro p hp
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
          exact (hmatch k hk).1
        · intro k hk
          obtain ⟨hp, hk', heq⟩ := hmatch k hk
          refine ⟨by simp; omega, hk', ?_⟩
          rw [List.getElem_append_left hp]
          exact heq

/-! ### Non-degenerate Concrete Witness: Section 3.1 Transitivity Example -/

/-- Concrete end-to-end witness for the Section 3.1 transitivity example (`main.tex:201-212`):
`(n > m ∧ m > 2) ⟹ (n > 2)` compiled across 2 Logic Blocks, exhibiting simultaneously:
(1) a valid 3-node proof graph deriving `"n > 2"` from axioms `{"n > m", "m > 2"}`;
(2) unique-block attribution firing the key `["n > m", "m > 2"]` strictly in Logic Block 1 (not
Block 0), where `"m > 2"` is locally generated. -/
theorem section3_transitivity_witness :
    let rules : List (HashRule String) := [⟨["n > m", "m > 2"], "n > 2"⟩]
    let axioms : Set String := {"n > m", "m > 2"}
    let graph : List (ProofNode String) :=
      [⟨"n > m", .axiomStep⟩, ⟨"m > 2", .axiomStep⟩, ⟨"n > 2", .ruleStep 0 [0, 1]⟩]
    let F : Fin 3 → Set String :=
      fun j ↦ match j.val with | 0 => ∅ | 1 => {"n > m"} | _ => {"n > m", "m > 2"}
    ValidProofGraph rules axioms graph ∧
    (∃ (h : 2 < graph.length), graph[2].expr = "n > 2") ∧
    FiresAtBlock F ⟨1, by omega⟩ ["n > m", "m > 2"] ∧
    ¬ FiresAtBlock F ⟨0, by omega⟩ ["n > m", "m > 2"] := by
  refine ⟨?_, ⟨by decide, rfl⟩, ?_, ?_⟩
  · intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · refine ⟨by decide, ?_, ?_, rfl, rfl⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        omega
      · intro k hk
        have hk2 : k = 0 ∨ k = 1 := by
          simp only [List.length_cons, List.length_nil] at hk
          omega
        rcases hk2 with rfl | rfl
        · exact ⟨by simp, by simp, rfl⟩
        · exact ⟨by simp, by simp, rfl⟩
  · refine ⟨?_, "m > 2", by simp, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inr rfl
    · intro hmem
      have : ("m > 2" : String) = "n > m" := hmem
      exact absurd this (by decide)
  · rintro ⟨hall, -⟩
    have hmem : "m > 2" ∈ ({"n > m"} : Set String) := hall "m > 2" (by simp)
    have : ("m > 2" : String) = "n > m" := hmem
    exact absurd this (by decide)

end Papers.arxiv_2508_00017
