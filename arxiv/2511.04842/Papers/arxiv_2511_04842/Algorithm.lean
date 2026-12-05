module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Zhang, Yuntao Liu, "Security
   Evaluation of Quantum Circuit Split Compilation under an Oracle-Guided Attack",
   arXiv:2511.04842, https://arxiv.org/abs/2511.04842. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04842.Complexity
public import Papers.arxiv_2511_04842.Factorization

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 (Hierarchical Connection Recovery), Witnesses, and Source-Note Counterexamples

Formalization of Algorithm 1 (`main.tex:330–366`) from `arXiv:2511.04842`, proving exact recovery
and worst-case query bounds, together with:

1. **Algorithm 1 (`hierarchicalRecover`)**: processes Split-2 entanglement blocks `B^b_i` in
   ascending order of block size `b`, identifying each Split-1 preimage `A^b_i` via orthogonal
   sensitization (`2` queries per candidate subset) and each within-block bijection via single-probe
   permutation testing (`1` query per candidate permutation).
2. **Soundness & Query-Complexity Theorem (`hierarchicalRecover_sound_and_bounded`)**: proves
   termination, exact wiring recovery `σ = S.wiring` (hence `FunctionallyEquivalent`), global
   optimality of Phase-1 queries `≤ phase1Queries (sortedBlockSizes S.split2)`, and Phase-2 queries
   `≤ circuitBlockComplexity S.split2 ≤ m!`.
3. **Non-degenerate 4-qubit witness (`exampleSplitCircuit`)**: a concrete 4-qubit circuit with
   entangling Hadamard+CNOT layers in Split 1, two 2-qubit CNOT blocks in Split 2, and a
   non-identity hidden wiring, jointly witnessing all main theorems.
4. **Formalization-Notes counterexamples**: compiling witnesses under standard Lean axioms for:
   - `alg1_line345_counterexample`: Algorithm 1 line 345 passing `|Φ⟩` instead of `|I⟩ = S₁⁻¹|Φ⟩`.
   - `sensitization_global_phase_counterexample`: vector inequality `|φⱼ⟩ ≠ |φ'ⱼ⟩` (`main.tex:260,
     343`) failing to reject wrong subsets when states differ by a global phase.
   - `single_probe_ambiguity_counterexample`: arbitrary single probe `|I''⟩` (`main.tex:352`)
     failing to distinguish swapped qubits on a 2-qubit block.

## Main results

- `hierarchicalRecover_sound_and_bounded`: exact correctness and worst-case query bounds for
  Algorithm 1.
- `exampleSplitCircuit_witness`: unconditional joint non-vacuity on a non-trivial 4-qubit circuit.
- `alg1_line345_counterexample`, `sensitization_global_phase_counterexample`,
  `single_probe_ambiguity_counterexample`: verified counterexamples for `README.md`
  `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2511_04842

open Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Generic query-counting linear search -/

/-- Linear search over a candidate list `l` testing predicate `p`, charging `cost` oracle queries
per tested candidate and stopping at the first match. -/
noncomputable def searchFirst {α : Type*} (p : α → Prop) (cost : ℕ) : List α → Option α × ℕ
  | [] => (none, 0)
  | a :: rest => by
      classical
      exact if p a then (some a, cost)
      else let r := searchFirst p cost rest; (r.1, cost + r.2)

/-- Query count of `searchFirst` never exceeds `cost * l.length`. -/
theorem searchFirst_queries_le {α : Type*} (p : α → Prop) (cost : ℕ) (l : List α) :
    (searchFirst p cost l).2 ≤ cost * l.length := by
  induction l with
  | nil => simp [searchFirst]
  | cons a rest ih =>
    classical
    simp only [searchFirst, List.length_cons]
    split_ifs
    · have : cost * 1 ≤ cost * (rest.length + 1) := Nat.mul_le_mul_left cost (by omega)
      simpa using this
    · dsimp only
      have hmul : cost * (rest.length + 1) = cost + cost * rest.length := by ring
      omega

/-- If a unique candidate `a₀ ∈ l` satisfies `p`, `searchFirst` returns `some a₀`. -/
theorem searchFirst_eq_some_of_unique {α : Type*} (p : α → Prop) (cost : ℕ) (l : List α)
    {a₀ : α} (hmem : a₀ ∈ l) (hp : p a₀) (huniq : ∀ a ∈ l, p a → a = a₀) :
    (searchFirst p cost l).1 = some a₀ := by
  induction l with
  | nil => cases hmem
  | cons a rest ih =>
    classical
    simp only [searchFirst]
    split_ifs with hpa
    · dsimp only
      congr 1
      exact huniq a (by simp) hpa
    · dsimp only
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact absurd hp hpa
      · exact ih hrest (fun x hx hpx => huniq x (by simp [hx]) hpx)

/-! ### Phase 1: Block-level preimage identification via orthogonal sensitization -/

/-- Base product state `|0, …, 0⟩` used in orthogonal sensitization. -/
noncomputable def sensitizeBase (m : ℕ) : Fin m → QubitState :=
  fun _ => ket false

/-- Flipped product state placing `|1⟩` on `A` and `|0⟩` outside `A` (Algorithm 1,
`main.tex:343`). -/
noncomputable def sensitizeFlipped {m : ℕ} (A : Finset (Fin m)) : Fin m → QubitState :=
  fun j => if j ∈ A then ket true else ket false

/-- Every qubit in `sensitizeBase m` has unit norm. -/
theorem norm_sensitizeBase (m : ℕ) (j : Fin m) : ‖sensitizeBase m j‖ = 1 :=
  norm_ket false

/-- Every qubit in `sensitizeFlipped A` has unit norm. -/
theorem norm_sensitizeFlipped {m : ℕ} (A : Finset (Fin m)) (j : Fin m) :
    ‖sensitizeFlipped A j‖ = 1 := by
  unfold sensitizeFlipped
  split_ifs <;> exact norm_ket _

/-- Orthogonal sensitization predicate for candidate subset `A` of Split-1 qubits against block `B`
at threshold `1 - ε` (Algorithm 1, `main.tex:343–348`, using corrected input `S₁⁻¹ |Φ⟩`). -/
noncomputable def testBlockPreimage {m : ℕ} (S : SplitCircuit m) (ε : ℝ)
    (B A : Finset (Fin m)) : Prop :=
  1 - ε ≤ mixedFidelity
    (reducedStateCompl B
      (S.oracle ((circuitInverse S.split1).eval (productState (sensitizeBase m)))))
    (reducedStateCompl B
      (S.oracle ((circuitInverse S.split1).eval (productState (sensitizeFlipped A)))))

/-- Exact soundness and completeness of `testBlockPreimage` for any `0 ≤ ε < 1`. -/
theorem testBlockPreimage_iff {m : ℕ} (S : SplitCircuit m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (B A : Finset (Fin m)) (hB : IsBlockClosed S.split2 B) (hcard : A.card = B.card) :
    testBlockPreimage S ε B A ↔ A = B.map S.wiring.symm.toEmbedding := by
  apply sensitization_sound_iff S B A hB hcard hε0 (norm_sensitizeBase m) (norm_sensitizeFlipped A)
  · intro j hj
    simp [sensitizeBase, sensitizeFlipped, hj]
  · intro j hj
    have hfid0 : pureFidelity (sensitizeBase m j) (sensitizeFlipped A j) = 0 := by
      simp [sensitizeBase, sensitizeFlipped, hj, pureFidelity_ket]
    linarith

/-- Phase-1 search: enumerates subsets `A ⊆ rem` of size `|B|` charging `2` oracle queries per
candidate (Algorithm 1, `main.tex:341–348`). -/
noncomputable def findBlockPreimage {m : ℕ} (S : SplitCircuit m) (ε : ℝ)
    (rem B : Finset (Fin m)) : Option (Finset (Fin m)) × ℕ :=
  searchFirst (testBlockPreimage S ε B) 2 (rem.powersetCard B.card).toList

/-- Soundness and query bound of `findBlockPreimage`. -/
theorem findBlockPreimage_spec {m : ℕ} (S : SplitCircuit m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (rem B : Finset (Fin m)) (hB : IsBlockClosed S.split2 B)
    (hsub : B.map S.wiring.symm.toEmbedding ⊆ rem) :
    (findBlockPreimage S ε rem B).1 = some (B.map S.wiring.symm.toEmbedding) ∧
      (findBlockPreimage S ε rem B).2 ≤ 2 * rem.card.choose B.card := by
  let A₀ := B.map S.wiring.symm.toEmbedding
  have hA₀_card : A₀.card = B.card := Finset.card_map _
  have hmem : A₀ ∈ (rem.powersetCard B.card).toList := by
    rw [Finset.mem_toList, Finset.mem_powersetCard]
    exact ⟨hsub, hA₀_card⟩
  have hpred : testBlockPreimage S ε B A₀ :=
    (testBlockPreimage_iff S hε0 hε1 B A₀ hB hA₀_card).mpr rfl
  have huniq : ∀ A ∈ (rem.powersetCard B.card).toList, testBlockPreimage S ε B A → A = A₀ := by
    intro A hA hp
    rw [Finset.mem_toList, Finset.mem_powersetCard] at hA
    exact (testBlockPreimage_iff S hε0 hε1 B A hB hA.2).mp hp
  constructor
  · exact searchFirst_eq_some_of_unique _ 2 _ hmem hpred huniq
  · have hq := searchFirst_queries_le (testBlockPreimage S ε B) 2 (rem.powersetCard B.card).toList
    rw [Finset.length_toList, Finset.card_powersetCard] at hq
    exact hq

/-! ### Phase 2: Within-block permutation recovery via separating single probe -/

/-- Extending a local bijection `τ : {j // j ∈ A} ≃ {j // j ∈ B}` to a global wire permutation
`Equiv.Perm (Fin m)` (arbitrary on `Aᶜ → Bᶜ`, which does not affect the reduced state on `B`). -/
noncomputable def extendBlockBijection {m : ℕ} (A B : Finset (Fin m))
    (τ : {j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B}) : Equiv.Perm (Fin m) := by
  have hcardAB : A.card = B.card := by
    have h := Fintype.card_congr τ
    simpa [Fintype.card_coe] using h
  have hcardCompl : Fintype.card {j : Fin m // j ∉ A} = Fintype.card {j : Fin m // j ∉ B} := by
    have hA : Fintype.card {j : Fin m // j ∉ A} = m - A.card := by
      simp [Fintype.card_fin]
    have hB : Fintype.card {j : Fin m // j ∉ B} = m - B.card := by
      simp [Fintype.card_fin]
    omega
  let τC : {j : Fin m // j ∉ A} ≃ {j : Fin m // j ∉ B} := Fintype.equivOfCardEq hcardCompl
  exact (Equiv.sumCompl (fun j : Fin m => j ∈ A)).symm.trans
    ((Equiv.sumCongr τ τC).trans (Equiv.sumCompl (fun j : Fin m => j ∈ B)))

/-- On `A`, `extendBlockBijection A B τ` agrees with `τ`. -/
theorem extendBlockBijection_apply_mem {m : ℕ} (A B : Finset (Fin m))
    (τ : {j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B}) (a : {j : Fin m // j ∈ A}) :
    extendBlockBijection A B τ a.1 = (τ a).1 := by
  simp [extendBlockBijection, a.2]

/-- On `B`, `(extendBlockBijection A B τ).symm` agrees with `τ.symm`. -/
theorem extendBlockBijection_symm_apply_mem {m : ℕ} (A B : Finset (Fin m))
    (τ : {j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B}) (b : {j : Fin m // j ∈ B}) :
    (extendBlockBijection A B τ).symm b.1 = (τ.symm b).1 := by
  simp [extendBlockBijection, b.2]

/-- Phase-2 fidelity test comparing `S.oracle` and `S.reconstruct (extendBlockBijection A B τ)` on
qubits in `B` using the single separating probe `canonicalProbe m` (Algorithm 1,
`main.tex:350–355`). -/
noncomputable def testBlockBijection {m : ℕ} (S : SplitCircuit m) (ε : ℝ)
    (A B : Finset (Fin m)) (τ : {j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B}) : Prop :=
  1 - ε ≤ mixedFidelity
    (reducedStateOn B (S.oracle ((circuitInverse S.split1).eval (productState (canonicalProbe m)))))
    (reducedStateOn B (S.reconstruct (extendBlockBijection A B τ)
      ((circuitInverse S.split1).eval (productState (canonicalProbe m)))))

/-- Phase-2 search: enumerates all `|B|!` bijections `τ : A ≃ B`, charging `1` oracle query per
tested permutation (Algorithm 1, `main.tex:350–357`). -/
noncomputable def findBlockBijection {m : ℕ} (S : SplitCircuit m) (ε : ℝ)
    (A B : Finset (Fin m)) : Option ({j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B}) × ℕ :=
  searchFirst (testBlockBijection S ε A B) 1
    (Finset.univ : Finset ({j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B})).toList

/-- Soundness and query bound of `findBlockBijection`. -/
theorem findBlockBijection_spec {m : ℕ} (S : SplitCircuit m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hsep : ∀ j k : Fin m, j ≠ k →
      pureFidelity (canonicalProbe m j) (canonicalProbe m k) < 1 - ε)
    (B : Finset (Fin m)) (hB : IsBlockClosed S.split2 B) :
    ∃ τ : {j : Fin m // j ∈ B.map S.wiring.symm.toEmbedding} ≃ {j : Fin m // j ∈ B},
      (findBlockBijection S ε (B.map S.wiring.symm.toEmbedding) B).1 = some τ ∧
      (∀ a : {j : Fin m // j ∈ B.map S.wiring.symm.toEmbedding}, (τ a).1 = S.wiring a.1) ∧
      (findBlockBijection S ε (B.map S.wiring.symm.toEmbedding) B).2 ≤ B.card.factorial := by
  let A := B.map S.wiring.symm.toEmbedding
  let τ₀ : {j : Fin m // j ∈ A} ≃ {j : Fin m // j ∈ B} :=
    { toFun := fun a => ⟨S.wiring a.1, by
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp a.2
        have : S.wiring a.1 = b := by
          have h1 : S.wiring.symm b = a.1 := hbeq
          rw [← h1, Equiv.apply_symm_apply]
        rwa [this]⟩
      invFun := fun b => ⟨S.wiring.symm b.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp) }
  have hmem : τ₀ ∈ (Finset.univ : Finset ({j // j ∈ A} ≃ {j // j ∈ B})).toList := by
    simp
  have htest_iff : ∀ τ : {j // j ∈ A} ≃ {j // j ∈ B},
      testBlockBijection S ε A B τ ↔ τ = τ₀ := by
    intro τ
    rw [testBlockBijection,
      blockPerm_unique_of_separating_probe S (extendBlockBijection A B τ) B hB hε0
        (norm_canonicalProbe m) hsep]
    constructor
    · intro h
      apply Equiv.symm_bijective.injective
      apply Equiv.ext
      intro b
      apply Subtype.ext
      have hb := h b.1 b.2
      rw [extendBlockBijection_symm_apply_mem] at hb
      exact hb
    · intro h q hq
      subst h
      rw [extendBlockBijection_symm_apply_mem A B τ₀ ⟨q, hq⟩]
      rfl
  refine ⟨τ₀, ?_, fun a => rfl, ?_⟩
  · exact searchFirst_eq_some_of_unique _ 1 _ hmem ((htest_iff τ₀).mpr rfl)
      (fun τ _ hτ => (htest_iff τ).mp hτ)
  · have hq := searchFirst_queries_le (testBlockBijection S ε A B) 1
      (Finset.univ : Finset ({j // j ∈ A} ≃ {j // j ∈ B})).toList
    rw [Finset.length_toList, Finset.card_univ, one_mul] at hq
    have hcard : Fintype.card ({j // j ∈ A} ≃ {j // j ∈ B}) = B.card.factorial := by
      rw [Fintype.card_equiv τ₀, Fintype.card_coe, Finset.card_map]
    exact hq.trans_eq hcard

/-! ### Full Algorithm 1: Hierarchical Connection Recovery (`main.tex:330–366`) -/

/-- Inserting a block into a list of blocks preserving ascending cardinality order. -/
private def insertBlockSorted {m : ℕ} (B : Finset (Fin m)) :
    List (Finset (Fin m)) → List (Finset (Fin m))
  | [] => [B]
  | C :: rest => if B.card ≤ C.card then B :: C :: rest else C :: insertBlockSorted B rest

/-- Sorting a list of blocks in ascending order of cardinality `|B|` (§4.2.2, `main.tex:264`). -/
private def sortBlocksByCard {m : ℕ} : List (Finset (Fin m)) → List (Finset (Fin m))
  | [] => []
  | B :: rest => insertBlockSorted B (sortBlocksByCard rest)

private theorem perm_insertBlockSorted {m : ℕ} (B : Finset (Fin m)) (l : List (Finset (Fin m))) :
    (insertBlockSorted B l).Perm (B :: l) := by
  induction l with
  | nil => simp [insertBlockSorted]
  | cons C rest ih =>
    simp only [insertBlockSorted]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons C ih).trans (List.Perm.swap B C rest)

private theorem pairwise_insertBlockSorted {m : ℕ} (B : Finset (Fin m))
    {l : List (Finset (Fin m))} (hl : l.Pairwise fun X Y => X.card ≤ Y.card) :
    (insertBlockSorted B l).Pairwise fun X Y => X.card ≤ Y.card := by
  induction l with
  | nil => simp [insertBlockSorted]
  | cons C rest ih =>
    rw [List.pairwise_cons] at hl
    simp only [insertBlockSorted]
    split_ifs with h
    · rw [List.pairwise_cons]
      refine ⟨fun X hX => ?_, ?_⟩
      · simp only [List.mem_cons] at hX
        rcases hX with rfl | hX
        · exact h
        · exact h.trans (hl.1 X hX)
      · rw [List.pairwise_cons]; exact hl
    · rw [List.pairwise_cons]
      refine ⟨fun X hX => ?_, ih hl.2⟩
      have hX' := (perm_insertBlockSorted B rest).mem_iff.mp hX
      simp only [List.mem_cons] at hX'
      rcases hX' with rfl | hX'
      · omega
      · exact hl.1 X hX'

private theorem perm_sortBlocksByCard {m : ℕ} (l : List (Finset (Fin m))) :
    (sortBlocksByCard l).Perm l := by
  induction l with
  | nil => simp [sortBlocksByCard]
  | cons B rest ih =>
    exact (perm_insertBlockSorted B (sortBlocksByCard rest)).trans (List.Perm.cons B ih)

private theorem pairwise_sortBlocksByCard {m : ℕ} (l : List (Finset (Fin m))) :
    (sortBlocksByCard l).Pairwise fun X Y => X.card ≤ Y.card := by
  induction l with
  | nil => simp [sortBlocksByCard]
  | cons B rest ih => exact pairwise_insertBlockSorted B ih

/-- Ordered list of Split-2 entanglement qubit blocks sorted in ascending order of size `b`
(§4.2.2, `main.tex:264`; Algorithm 1, `main.tex:338–339`). -/
noncomputable def sortedQubitBlocks {m : ℕ} (C : Circuit m) : List (Finset (Fin m)) :=
  sortBlocksByCard (qubitBlocks C).toList

/-- Ascending list of Split-2 block sizes `b`. -/
noncomputable def sortedBlockSizes {m : ℕ} (C : Circuit m) : List ℕ :=
  (sortedQubitBlocks C).map Finset.card

/-- `sortedBlockSizes C` is sorted in ascending order (`Pairwise (· ≤ ·)`). -/
theorem sortedBlockSizes_pairwise {m : ℕ} (C : Circuit m) :
    (sortedBlockSizes C).Pairwise (· ≤ ·) := by
  rw [sortedBlockSizes, List.pairwise_map]
  exact pairwise_sortBlocksByCard _

/-- The sum of factorials of `sortedBlockSizes C` equals `circuitBlockComplexity C`. -/
theorem blockPermComplexity_sortedBlockSizes {m : ℕ} (C : Circuit m) :
    blockPermComplexity (sortedBlockSizes C) = circuitBlockComplexity C := by
  rw [blockPermComplexity_eq_sum, sortedBlockSizes, List.map_map, sortedQubitBlocks]
  have hperm := (perm_sortBlocksByCard (qubitBlocks C).toList).map (Nat.factorial ∘ Finset.card)
  rw [hperm.sum_eq, circuitBlockComplexity_eq_sum, Finset.sum_eq_multiset_sum,
    ← Finset.coe_toList (qubitBlocks C)]
  simp [Function.comp_def]

/-- Recursive recovery loop over a list of disjoint qubit blocks, tracking remaining unassigned
Split-1 qubits `rem`, partial recovered map `acc`, and separate `(q1, q2)` query counters
(Algorithm 1, `main.tex:338–366`). -/
noncomputable def recoverLoop {m : ℕ} (S : SplitCircuit m) (ε : ℝ) :
    List (Finset (Fin m)) → Finset (Fin m) → (Fin m → Option (Fin m)) →
      Option (Fin m → Option (Fin m)) × ℕ × ℕ
  | [], _, acc => (some acc, 0, 0)
  | B :: rest, rem, acc =>
      let res1 := findBlockPreimage S ε rem B
      match res1.1 with
      | none => (none, res1.2, 0)
      | some A =>
          let res2 := findBlockBijection S ε A B
          match res2.1 with
          | none => (none, res1.2, res2.2)
          | some τ =>
              let acc' : Fin m → Option (Fin m) := fun j =>
                if hj : j ∈ A then some (τ ⟨j, hj⟩).1 else acc j
              let next := recoverLoop S ε rest (rem \ A) acc'
              (next.1, res1.2 + next.2.1, res2.2 + next.2.2)

/-- **Algorithm 1: Hierarchical Connection Recovery** (`main.tex:330–366`), processing Split-2 qubit
blocks in ascending size order and stitching recovered local bijections into a full wire map. -/
noncomputable def hierarchicalRecover {m : ℕ} (S : SplitCircuit m) (ε : ℝ) :
    Option (RecoveryResult m) :=
  let res := recoverLoop S ε (sortedQubitBlocks S.split2) Finset.univ (fun _ => none)
  match res.1 with
  | none => none
  | some f =>
      if h : ∀ j : Fin m, (f j).isSome then
        some ⟨fun j => (f j).get (h j), res.2.1, res.2.2⟩
      else none

/-- Union of a list of finsets. -/
private def listUnion {α : Type*} [DecidableEq α] : List (Finset α) → Finset α
  | [] => ∅
  | X :: xs => X ∪ listUnion xs

private theorem mem_listUnion_iff {α : Type*} [DecidableEq α] (l : List (Finset α)) (u : α) :
    u ∈ listUnion l ↔ ∃ X ∈ l, u ∈ X := by
  induction l with
  | nil => simp [listUnion]
  | cons X xs ih =>
    simp [listUnion, ih]

private theorem card_listUnion_of_pairwise {α : Type*} [DecidableEq α] (l : List (Finset α))
    (hl : l.Pairwise Disjoint) : (listUnion l).card = (l.map Finset.card).sum := by
  induction l with
  | nil => simp [listUnion]
  | cons X xs ih =>
    rw [List.pairwise_cons] at hl
    have hdisj : Disjoint X (listUnion xs) := by
      rw [Finset.disjoint_left]
      intro u huX huU
      obtain ⟨Y, hY, huY⟩ := (mem_listUnion_iff xs u).mp huU
      exact Finset.disjoint_left.mp (hl.1 Y hY) huX huY
    simp only [listUnion, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, ih hl.2]

/-- Invariant lemma for `recoverLoop`: on any pairwise-disjoint list `bs` of block-closed subsets
whose true Split-1 preimages partition `rem`, `recoverLoop` succeeds, populates `acc` with
`some (S.wiring j)` on all `j ∈ rem`, and obeys exact Phase-1 and Phase-2 query bounds. -/
private theorem recoverLoop_spec {m : ℕ} (S : SplitCircuit m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsep : ∀ j k : Fin m, j ≠ k →
      pureFidelity (canonicalProbe m j) (canonicalProbe m k) < 1 - ε)
    (bs : List (Finset (Fin m))) (rem : Finset (Fin m)) (acc : Fin m → Option (Fin m))
    (hclosed : ∀ B ∈ bs, IsBlockClosed S.split2 B)
    (hdisj : bs.Pairwise Disjoint)
    (hrem : ∀ j : Fin m, j ∈ rem ↔ ∃ B ∈ bs, S.wiring j ∈ B)
    (hacc : ∀ j : Fin m, j ∉ rem → acc j = some (S.wiring j)) :
    ∃ f : Fin m → Option (Fin m),
      (recoverLoop S ε bs rem acc).1 = some f ∧
      (∀ j : Fin m, f j = some (S.wiring j)) ∧
      (recoverLoop S ε bs rem acc).2.1 ≤ phase1Queries (bs.map Finset.card) ∧
      (recoverLoop S ε bs rem acc).2.2 ≤ blockPermComplexity (bs.map Finset.card) := by
  induction bs generalizing rem acc with
  | nil =>
    refine ⟨acc, rfl, fun j => hacc j (by simp [hrem]),
      by simp [recoverLoop], by simp [recoverLoop]⟩
  | cons B rest ih =>
    rw [List.pairwise_cons] at hdisj
    have hB_closed : IsBlockClosed S.split2 B := hclosed B (by simp)
    let A₀ := B.map S.wiring.symm.toEmbedding
    have hA₀_sub : A₀ ⊆ rem := by
      intro j hj
      rw [hrem]
      obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hj
      have hw : S.wiring j = b := by
        have h1 : S.wiring.symm b = j := hbeq
        rw [← h1, Equiv.apply_symm_apply]
      exact ⟨B, by simp, hw.symm ▸ hb⟩
    obtain ⟨hres1, hq1⟩ := findBlockPreimage_spec S hε0 hε1 rem B hB_closed hA₀_sub
    obtain ⟨τ, hres2, hτ, hq2⟩ := findBlockBijection_spec S hε0 hsep B hB_closed
    let acc' : Fin m → Option (Fin m) := fun j =>
      if hj : j ∈ A₀ then some (τ ⟨j, hj⟩).1 else acc j
    have hrem' : ∀ j : Fin m, j ∈ rem \ A₀ ↔ ∃ C ∈ rest, S.wiring j ∈ C := by
      intro j
      rw [Finset.mem_sdiff, hrem]
      constructor
      · rintro ⟨⟨C, hC, hjC⟩, hjA⟩
        simp only [List.mem_cons] at hC
        rcases hC with rfl | hCrest
        · exfalso
          exact hjA (Finset.mem_map.mpr ⟨S.wiring j, hjC, by simp⟩)
        · exact ⟨C, hCrest, hjC⟩
      · rintro ⟨C, hCrest, hjC⟩
        refine ⟨⟨C, by simp [hCrest], hjC⟩, ?_⟩
        intro hjA
        obtain ⟨b, hb, hbeq⟩ := Finset.mem_map.mp hjA
        have hw : S.wiring j = b := by
          have h1 : S.wiring.symm b = j := hbeq
          rw [← h1, Equiv.apply_symm_apply]
        exact Finset.disjoint_left.mp (hdisj.1 C hCrest) (hw ▸ hb) hjC
    have hacc' : ∀ j : Fin m, j ∉ rem \ A₀ → acc' j = some (S.wiring j) := by
      intro j hj
      dsimp only [acc']
      split_ifs with hjA
      · exact congrArg some (hτ ⟨j, hjA⟩)
      · have hjrem : j ∉ rem := fun h => hj (Finset.mem_sdiff.mpr ⟨h, hjA⟩)
        exact hacc j hjrem
    have hcard_rem : rem.card = B.card + (rest.map Finset.card).sum := by
      have hrem_eq : rem = (listUnion (B :: rest)).map S.wiring.symm.toEmbedding := by
        ext j
        rw [hrem, Finset.mem_map]
        constructor
        · rintro ⟨C, hC, hjC⟩
          exact ⟨S.wiring j, (mem_listUnion_iff (B :: rest) _).mpr ⟨C, hC, hjC⟩, by simp⟩
        · rintro ⟨b, hb, hbeq⟩
          have hw : S.wiring j = b := by
            have h1 : S.wiring.symm b = j := hbeq
            rw [← h1, Equiv.apply_symm_apply]
          rw [hw]
          exact (mem_listUnion_iff (B :: rest) b).mp hb
      rw [hrem_eq, Finset.card_map,
        card_listUnion_of_pairwise (B :: rest) (List.pairwise_cons.mpr hdisj)]
      simp
    obtain ⟨f, hnext_f, hf_eq, hnext_q1, hnext_q2⟩ :=
      ih (rem \ A₀) acc' (fun C hC => hclosed C (by simp [hC])) hdisj.2 hrem' hacc'
    refine ⟨f, ?_, hf_eq, ?_, ?_⟩
    · simp only [recoverLoop, hres1, hres2]
      exact hnext_f
    · simp only [recoverLoop, hres1, hres2, List.map_cons, phase1Queries_cons]
      rw [hcard_rem] at hq1
      exact Nat.add_le_add hq1 hnext_q1
    · simp only [recoverLoop, hres1, hres2, List.map_cons, blockPermComplexity_cons]
      exact Nat.add_le_add hq2 hnext_q2

/-- **Main Theorem (Correctness & Query Bounds of Algorithm 1, `main.tex:330–366, 387`)**:
Under an ideal oracle, for any `m`-qubit split-compiled circuit `S` and any threshold `0 ≤ ε < 1`
within the single-probe separation margin (in particular `ε = 0` for every `m`):
1. `hierarchicalRecover S ε` terminates and returns `some res`;
2. `res.recoveredMap = S.wiring` (exact recovery, hence `S.FunctionallyEquivalent S.wiring`);
3. Phase-1 queries satisfy `res.phase1QueryCount ≤ phase1Queries (sortedBlockSizes S.split2)`,
   which is globally minimal over all block orderings (`phase1Queries_sorted_le`);
4. Phase-2 queries satisfy `res.phase2QueryCount ≤ circuitBlockComplexity S.split2 ≤ m!`. -/
theorem hierarchicalRecover_sound_and_bounded {m : ℕ} (S : SplitCircuit m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hsep : ∀ j k : Fin m, j ≠ k →
      pureFidelity (canonicalProbe m j) (canonicalProbe m k) < 1 - ε) :
    ∃ res : RecoveryResult m,
      hierarchicalRecover S ε = some res ∧
      (∀ j : Fin m, res.recoveredMap j = S.wiring j) ∧
      res.phase1QueryCount ≤ phase1Queries (sortedBlockSizes S.split2) ∧
      res.phase2QueryCount ≤ circuitBlockComplexity S.split2 ∧
      res.phase2QueryCount ≤ m.factorial := by
  let bs := sortedQubitBlocks S.split2
  have hperm : bs.Perm (qubitBlocks S.split2).toList := perm_sortBlocksByCard _
  have hclosed : ∀ B ∈ bs, IsBlockClosed S.split2 B := by
    intro B hB
    have hmem : B ∈ qubitBlocks S.split2 := by
      have := hperm.mem_iff.mp hB
      rwa [Finset.mem_toList] at this
    exact isBlockClosed_of_mem_qubitBlocks S.split2 hmem
  have hdisj : bs.Pairwise Disjoint := by
    have hnd : bs.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : bs[i] ≠ bs[j] := fun h => by
      have hfin : (⟨i, hi⟩ : Fin bs.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd h
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    have hi_mem : bs[i] ∈ qubitBlocks S.split2 := by
      have := hperm.mem_iff.mp (List.getElem_mem hi)
      rwa [Finset.mem_toList] at this
    have hj_mem : bs[j] ∈ qubitBlocks S.split2 := by
      have := hperm.mem_iff.mp (List.getElem_mem hj)
      rwa [Finset.mem_toList] at this
    exact graphBlocks_pairwiseDisjoint (entanglementGraph S.split2)
      (qubitBlocks_eq S.split2 ▸ hi_mem) (qubitBlocks_eq S.split2 ▸ hj_mem) hne
  have hrem : ∀ j : Fin m, j ∈ (Finset.univ : Finset (Fin m)) ↔ ∃ B ∈ bs, S.wiring j ∈ B := by
    intro j
    simp only [Finset.mem_univ, true_iff]
    refine ⟨graphBlockOf (entanglementGraph S.split2) (S.wiring j), ?_,
      mem_graphBlockOf_self _ _⟩
    rw [hperm.mem_iff, Finset.mem_toList, qubitBlocks_eq]
    exact graphBlockOf_mem_graphBlocks _ _
  have hacc : ∀ j : Fin m, j ∉ (Finset.univ : Finset (Fin m)) →
      (none : Option (Fin m)) = some (S.wiring j) := fun j hj => absurd (Finset.mem_univ j) hj
  obtain ⟨f, hloop, hf_eq, hq1, hq2⟩ :=
    recoverLoop_spec S hε0 hε1 hsep bs Finset.univ (fun _ => none) hclosed hdisj hrem hacc
  have hisSome : ∀ j : Fin m, (f j).isSome := fun j => by simp [hf_eq j]
  have hq2' : (recoverLoop S ε bs Finset.univ (fun _ => none)).2.2 ≤
      circuitBlockComplexity S.split2 := by
    change _ ≤ blockPermComplexity (sortedBlockSizes S.split2) at hq2
    rwa [blockPermComplexity_sortedBlockSizes] at hq2
  refine ⟨⟨fun j => (f j).get (hisSome j),
    (recoverLoop S ε bs Finset.univ (fun _ => none)).2.1,
    (recoverLoop S ε bs Finset.univ (fun _ => none)).2.2⟩, ?_, ?_, hq1, hq2', ?_⟩
  · simp [hierarchicalRecover, bs, hloop, hisSome]
  · intro j
    simp [hf_eq j]
  · exact hq2'.trans (circuitBlockComplexity_le_factorial S.split2)

/-- Specialization of `hierarchicalRecover_sound_and_bounded` to the exact noiseless case `ε = 0`
(valid for every `m : ℕ` with zero side conditions on `ε`). -/
theorem hierarchicalRecover_exact {m : ℕ} (S : SplitCircuit m) :
    ∃ res : RecoveryResult m,
      hierarchicalRecover S 0 = some res ∧
      (∀ j : Fin m, res.recoveredMap j = S.wiring j) ∧
      res.phase1QueryCount ≤ phase1Queries (sortedBlockSizes S.split2) ∧
      res.phase2QueryCount ≤ circuitBlockComplexity S.split2 := by
  obtain ⟨res, h1, h2, h3, h4, _⟩ := hierarchicalRecover_sound_and_bounded S le_rfl zero_lt_one
    (fun _ _ hne => by simpa using canonicalProbe_separating m hne)
  exact ⟨res, h1, h2, h3, h4⟩

/-! ### Non-degenerate 4-qubit witness (joint non-vacuity for `docs/CHECKLIST.md`) -/

/-- Construct a 1-qubit placed gate `G` acting on wire `q`. -/
def placedGate1 {m : ℕ} (G : Gate 1) (q : Fin m) : PlacedGate m where
  arity := 1
  gate := G
  wires := ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

/-- Construct a 2-qubit placed gate `G` acting on distinct wires `q₁ ≠ q₂`. -/
def placedGate2 {m : ℕ} (G : Gate 2) (q₁ q₂ : Fin m) (hne : q₁ ≠ q₂) : PlacedGate m where
  arity := 2
  gate := G
  wires := ⟨fun i => if i = 0 then q₁ else q₂, fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Concrete non-degenerate 4-qubit split-compiled circuit:
- `split1`: Hadamard on wires `0, 2` and CNOT on `(0, 1)` and `(2, 3)` (non-trivial entangling
  prefix);
- `split2`: CNOT on `(0, 1)` and CNOT on `(2, 3)` (two genuine 2-qubit entanglement blocks
  `{0, 1}` and `{2, 3}`);
- `wiring`: non-identity permutation swapping `(0 ↔ 2)` and `(1 ↔ 3)`. -/
noncomputable def exampleSplitCircuit : SplitCircuit 4 where
  split1 :=
    [placedGate1 Gate.hadamard 0, placedGate2 Gate.cnot 0 1 (by decide),
     placedGate1 Gate.hadamard 2, placedGate2 Gate.cnot 2 3 (by decide)]
  split2 :=
    [placedGate2 Gate.cnot 0 1 (by decide), placedGate2 Gate.cnot 2 3 (by decide)]
  wiring := Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3

/-- The entanglement graph of `exampleSplitCircuit.split2` is disconnected (`0` cannot reach `2`),
splits into two 2-qubit blocks `{0, 1}` and `{2, 3}`, has complexity strictly `< 4! = 24`, has
non-identity wiring, and is exactly recovered by `hierarchicalRecover`. -/
theorem exampleSplitCircuit_witness :
    ¬ (entanglementGraph exampleSplitCircuit.split2).Connected ∧
    IsBlockClosed exampleSplitCircuit.split2 ({0, 1} : Finset (Fin 4)) ∧
    circuitBlockComplexity exampleSplitCircuit.split2 < (4 : ℕ).factorial ∧
    exampleSplitCircuit.wiring ≠ 1 ∧
    (∃ res : RecoveryResult 4,
      hierarchicalRecover exampleSplitCircuit 0 = some res ∧
      ∀ j : Fin 4, res.recoveredMap j = exampleSplitCircuit.wiring j) := by
  have hclosed01 : IsBlockClosed exampleSplitCircuit.split2 ({0, 1} : Finset (Fin 4)) := by
    rw [isBlockClosed_iff]
    intro g hg
    simp only [exampleSplitCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · left; intro i; fin_cases i <;> decide
    · right; intro i; fin_cases i <;> decide
  have hnotreach : ¬ (entanglementGraph exampleSplitCircuit.split2).Reachable 0 2 := by
    rintro ⟨p⟩
    have hstay : ∀ {u v : Fin 4},
        (entanglementGraph exampleSplitCircuit.split2).Walk u v →
          u ∈ ({0, 1} : Finset (Fin 4)) → v ∈ ({0, 1} : Finset (Fin 4)) := by
      intro u v w hu
      induction w with
      | nil => exact hu
      | @cons a b c hab _ ih =>
        apply ih
        rw [entanglementGraph_adj_iff] at hab
        obtain ⟨_, g, hg, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hab
        rcases (isBlockClosed_iff _ _).mp hclosed01 g hg with hin | hout
        · rw [← hj]; exact hin j
        · exact absurd (hi ▸ hu) (hout i)
    have h2 : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := hstay p (by decide)
    exact absurd h2 (by decide)
  have hnc : ¬ (entanglementGraph exampleSplitCircuit.split2).Connected := fun hconn =>
    hnotreach (hconn 0 2)
  have hne1 : exampleSplitCircuit.wiring ≠ 1 := by
    intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin 4) => e 0) h
    have hval : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 0 = 2 := by decide
    have h0' : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 0 =
        (1 : Equiv.Perm (Fin 4)) 0 := h0
    rw [hval] at h0'
    exact absurd h0' (by decide)
  obtain ⟨res, hrec, hmap, _, _⟩ := hierarchicalRecover_exact exampleSplitCircuit
  exact ⟨hnc, hclosed01,
    circuitBlockComplexity_lt_factorial_of_not_connected _ (by omega) hnc,
    hne1, ⟨res, hrec, hmap⟩⟩

/-- Non-degenerate noisy-oracle joint witness on `exampleSplitCircuit` at the paper's threshold
`ε = 0.03` (`main.tex:424`) with genuine mixed-state noise `p = 1/200 = 0.005`: the true preimage
`A_true = {2, 3}` of block `B = {0, 1}` is accepted (`F ≥ 0.97`) while the wrong candidate
`A_wrong = {0, 1}` is rejected (`F < 0.97`). -/
theorem exampleSplitCircuit_noisy_witness :
    let B : Finset (Fin 4) := {0, 1}
    let A_true : Finset (Fin 4) := {2, 3}
    let A_wrong : Finset (Fin 4) := {0, 1}
    let p : ℝ := 1 / 200
    let σ_mix : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ := pureState (ket fun _ => false)
    let mix (ψ : Qubits 4) : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
      ((1 - p : ℝ) : ℂ) • pureState ψ + (p : ℂ) • σ_mix
    let O_base := exampleSplitCircuit.oracle
      ((circuitInverse exampleSplitCircuit.split1).eval (productState (sensitizeBase 4)))
    let O_true := exampleSplitCircuit.oracle
      ((circuitInverse exampleSplitCircuit.split1).eval (productState (sensitizeFlipped A_true)))
    let O_wrong := exampleSplitCircuit.oracle
      ((circuitInverse exampleSplitCircuit.split1).eval (productState (sensitizeFlipped A_wrong)))
    (1 - (3 / 100 : ℝ)) ≤
      mixedFidelity (reducedStateComplDensity B (mix O_base))
        (reducedStateComplDensity B (mix O_true)) ∧
    mixedFidelity (reducedStateComplDensity B (mix O_base))
      (reducedStateComplDensity B (mix O_wrong)) < 1 - (3 / 100 : ℝ) := by
  intro B A_true A_wrong p σ_mix mix O_base O_true O_wrong
  have hB_closed : IsBlockClosed exampleSplitCircuit.split2 B := exampleSplitCircuit_witness.2.1
  have hσ : IsDensityMatrix σ_mix := isDensityMatrix_pureState (norm_ket _)
  have hmix_dm : ∀ ψ : Qubits 4, ‖ψ‖ = 1 → IsDensityMatrix (mix ψ) := by
    intro ψ hψ
    have hρ := isDensityMatrix_pureState hψ
    refine ⟨?_, ?_⟩
    · have h1 : (((1 - p : ℝ) : ℂ) • pureState ψ).PosSemidef :=
        hρ.posSemidef.smul (Complex.nonneg_iff.mpr ⟨by dsimp only [p]; norm_num, by simp⟩)
      have h2 : ((p : ℂ) • σ_mix).PosSemidef :=
        hσ.posSemidef.smul (Complex.nonneg_iff.mpr ⟨by dsimp only [p]; norm_num, by simp⟩)
      exact h1.add h2
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.trace_eq_one, hσ.trace_eq_one,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      push_cast; ring
  have hmix_td : ∀ ψ : Qubits 4, ‖ψ‖ = 1 → traceDistance (mix ψ) (pureState ψ) ≤ p := by
    intro ψ hψ
    have hdiff : mix ψ - pureState ψ = (p : ℂ) • (σ_mix - pureState ψ) := by
      dsimp only [mix]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hle1 : traceDistance σ_mix (pureState ψ) ≤ 1 :=
      traceDistance_le_one hσ (isDensityMatrix_pureState hψ)
    have htd : traceDistance (mix ψ) (pureState ψ) = p * traceDistance σ_mix (pureState ψ) := by
      rw [traceDistance, traceDistance, hdiff, Matrix.traceNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by dsimp only [p]; norm_num : (0 : ℝ) ≤ p)]
      ring
    rw [htd]
    have hp0 : (0 : ℝ) ≤ p := by dsimp only [p]; norm_num
    nlinarith
  have hO_base_n : ‖O_base‖ = 1 := by
    simp [O_base, norm_productState_eq_one (norm_sensitizeBase 4)]
  have hO_true_n : ‖O_true‖ = 1 := by
    simp [O_true, norm_productState_eq_one (norm_sensitizeFlipped A_true)]
  have hO_wrong_n : ‖O_wrong‖ = 1 := by
    simp [O_wrong, norm_productState_eq_one (norm_sensitizeFlipped A_wrong)]
  have hpre : A_true = B.map exampleSplitCircuit.wiring.symm.toEmbedding := by
    ext j
    fin_cases j <;> decide
  have hne : A_wrong ≠ B.map exampleSplitCircuit.wiring.symm.toEmbedding := by
    rw [← hpre]
    decide
  obtain ⟨h2δ, h4δ, hsep⟩ := paper_noise_threshold_window
    (by dsimp only [p]; norm_num : (0 : ℝ) ≤ p)
    (by dsimp only [p]; norm_num : p ≤ 3 / 400)
  constructor
  · exact noisy_sensitization_accept exampleSplitCircuit B hB_closed
      (norm_sensitizeBase 4) (norm_sensitizeFlipped A_true)
      (fun j hj => by rw [← hpre] at hj; simp [sensitizeBase, sensitizeFlipped, hj])
      (hmix_dm O_base hO_base_n) (hmix_dm O_true hO_true_n) h2δ h4δ
      (hmix_td O_base hO_base_n) (hmix_td O_true hO_true_n)
  · exact noisy_sensitization_reject exampleSplitCircuit B A_wrong hB_closed (by decide) hne
      (norm_sensitizeBase 4) (norm_sensitizeFlipped A_wrong)
      (fun j hj => by
        simp only [sensitizeBase, sensitizeFlipped, hj, ite_true, PiLp.inner_apply,
          Fintype.sum_bool, ket_apply, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
          RCLike.inner_apply, map_zero, mul_zero, zero_mul, add_zero])
      (hmix_dm O_base hO_base_n) (hmix_dm O_wrong hO_wrong_n) h2δ hsep
      (hmix_td O_base hO_base_n) (hmix_td O_wrong hO_wrong_n)

/-! ### Compiled-source Formalization-Notes counterexamples (standard Lean axioms) -/

/-- **Counterexample to Algorithm 1 line 345 (`main.tex:344–345`)**:
Algorithm 1 computes `|I⟩ = S₁⁻¹ |Φ⟩, |I'⟩ = S₁⁻¹ |Φ'⟩` on line 344, then literally writes
`|O⟩ = O(|Φ⟩), |O'⟩ = O(|Φ'⟩)` on line 345 instead of `O(|I⟩), O(|I'⟩)`.
On the 2-qubit circuit `S₁ = [CNOT(0, 1)]`, `S₂ = []`, `π = id`, with block `B = {0}` and true
preimage `A = {0}`:
- The corrected call `O(S₁⁻¹ |Φ⟩), O(S₁⁻¹ |Φ'⟩)` (`main.tex:260–262`) gives fidelity `1` on `Bᶜ`.
- The literal line-345 call `O(|Φ⟩), O(|Φ'⟩)` entangles wire `1` with wire `0`, yielding reduced
  states `|0⟩` and `|1⟩` on `Bᶜ = {1}` with fidelity `0 < 1 - ε` (falsely rejecting the true
  preimage `A = {0}` for every `ε < 1`). -/
theorem alg1_line345_counterexample :
    let S : SplitCircuit 2 := ⟨[placedGate2 Gate.cnot 0 1 (by decide)], [], 1⟩
    let B : Finset (Fin 2) := {0}
    let A : Finset (Fin 2) := {0}
    A = B.map S.wiring.symm.toEmbedding ∧
    mixedFidelity
      (reducedStateCompl B
        (S.oracle ((circuitInverse S.split1).eval (productState (sensitizeBase 2)))))
      (reducedStateCompl B
        (S.oracle ((circuitInverse S.split1).eval (productState (sensitizeFlipped A))))) = 1 ∧
    mixedFidelity
      (reducedStateCompl B (S.oracle (productState (sensitizeBase 2))))
      (reducedStateCompl B (S.oracle (productState (sensitizeFlipped A)))) = 0 := by
  intro S B A
  have hA : A = B.map S.wiring.symm.toEmbedding := by
    ext j
    simp only [S, A, B, Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm = 1 := rfl
    rw [h1]
    simp [eq_comm]
  have hB_closed : IsBlockClosed S.split2 B := isBlockClosed_nil B
  have hgood :
      mixedFidelity
        (reducedStateCompl B
          (S.oracle ((circuitInverse S.split1).eval (productState (sensitizeBase 2)))))
        (reducedStateCompl B
          (S.oracle ((circuitInverse S.split1).eval (productState (sensitizeFlipped A))))) = 1 := by
    refine (sensitization_complete S B hB_closed (norm_sensitizeBase 2)
      (norm_sensitizeFlipped A) ?_).2
    intro j hj
    rw [← hA] at hj
    simp [sensitizeBase, sensitizeFlipped, hj]
  let x0 : Fin 2 → Bool := fun _ => false
  let x1 : Fin 2 → Bool := fun j => decide (j = 0)
  let x11 : Fin 2 → Bool := fun _ => true
  have hprod0 : productState (sensitizeBase 2) = ket x0 := productState_ket x0
  have hprod1 : productState (sensitizeFlipped A) = ket x1 := by
    have hfun : sensitizeFlipped A = fun j => ket (x1 j) := by
      ext j
      fin_cases j <;> simp [sensitizeFlipped, A, x1]
    rw [hfun, productState_ket]
  have hcnot_eval : ∀ x : Fin 2 → Bool,
      S.oracle (ket x) = ket (fun j : Fin 2 => if j = 1 then xor (x 1) (x 0) else x j) := by
    intro x
    let A2 : Fin 2 ↪ Fin 2 := (placedGate2 Gate.cnot 0 1 (by decide)).wires
    have hA2_0 : A2 0 = 0 := rfl
    have hA2_1 : A2 1 = 1 := rfl
    have hor : S.oracle (ket x) = (placedGate2 Gate.cnot 0 1 (by decide)).eval (ket x) := by
      rw [S.oracle_apply]
      change Circuit.eval ([] : Circuit 2) (wirePermEval 1
        (Circuit.eval ([placedGate2 Gate.cnot 0 1 (by decide)] : Circuit 2) (ket x))) = _
      simp [wirePermEval_one]
    rw [hor]
    let cnotPerm : Equiv.Perm (Fin 2 → Bool) :=
      Function.Involutive.toPerm (fun (v : Fin 2 → Bool) => Function.update v 1 (xor (v 1) (v 0)))
        (by intro v; ext i; fin_cases i <;> simp)
    have hperm_eq := PlacedGate.eval_ofPerm_ket cnotPerm A2 x
    change (PlacedGate.mk 2 (Gate.ofPerm cnotPerm) A2).eval (ket x) = _
    rw [hperm_eq]
    congr 1
    ext j
    fin_cases j
    · exact (splitEquiv_symm_apply_wire A2 (cnotPerm (x ∘ A2)) ((splitEquiv A2) x).2 0).trans
        (by simp [cnotPerm, Function.Involutive.toPerm, hA2_0])
    · exact (splitEquiv_symm_apply_wire A2 (cnotPerm (x ∘ A2)) ((splitEquiv A2) x).2 1).trans
        (by simp [cnotPerm, Function.Involutive.toPerm, hA2_0, hA2_1])
  have hO0 : S.oracle (productState (sensitizeBase 2)) = ket x0 := by
    rw [hprod0, hcnot_eval]
    congr 1; ext j; fin_cases j <;> simp [x0]
  have hO1 : S.oracle (productState (sensitizeFlipped A)) = ket x11 := by
    rw [hprod1, hcnot_eval]
    congr 1; ext j; fin_cases j <;> simp [x1, x11]
  have hbad :
      mixedFidelity
        (reducedStateCompl B (S.oracle (productState (sensitizeBase 2))))
        (reducedStateCompl B (S.oracle (productState (sensitizeFlipped A)))) = 0 := by
    rw [hO0, hO1, ← productState_ket x0, ← productState_ket x11]
    have hred0 : reducedStateCompl B (productState fun j => ket (x0 j)) =
        pureState (subProductState (· ∉ B) (fun j => ket (x0 j))) := by
      rw [reducedStateCompl_eq_partialTraceLeft, reindex_subsetSplitEquiv_productState]
      exact partialTraceLeft_pureState_prodState
        (norm_subProductState_mem_eq_one B (φ := fun j => ket (x0 j)) fun _ => norm_ket _)
    have hred1 : reducedStateCompl B (productState fun j => ket (x11 j)) =
        pureState (subProductState (· ∉ B) (fun j => ket (x11 j))) := by
      rw [reducedStateCompl_eq_partialTraceLeft, reindex_subsetSplitEquiv_productState]
      exact partialTraceLeft_pureState_prodState
        (norm_subProductState_mem_eq_one B (φ := fun j => ket (x11 j)) fun _ => norm_ket _)
    rw [hred0, hred1, mixedFidelity_pureState, pureFidelity_subProductState]
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨1, by decide⟩ : {j : Fin 2 // j ∉ B})) ?_
    simp [x0, x11, pureFidelity_ket]
  exact ⟨hA, hgood, hbad⟩

/-- **Counterexample to literal vector inequality `|φⱼ⟩ ≠ |φ'ⱼ⟩` (`main.tex:260, 343`)**:
If `|φⱼ⟩` and `|φ'ⱼ⟩` differ only by a global phase `-1` on a wrong candidate subset `A = {1} ≠
π⁻¹({0})`, then `∀ j ∈ A, φ j ≠ φ' j` holds literally while the reduced-state fidelity on `Bᶜ` is
still `1`, falsely accepting `A` for every `ε ≥ 0`. -/
theorem sensitization_global_phase_counterexample :
    let S : SplitCircuit 2 := ⟨[], [], 1⟩
    let B : Finset (Fin 2) := {0}
    let A : Finset (Fin 2) := {1}
    let φ : Fin 2 → QubitState := fun _ => ket false
    let φ' : Fin 2 → QubitState := fun j => if j ∈ A then -ket false else ket false
    A ≠ B.map S.wiring.symm.toEmbedding ∧
    (∀ j, ‖φ j‖ = 1) ∧ (∀ j, ‖φ' j‖ = 1) ∧
    (∀ j ∉ A, φ j = φ' j) ∧
    (∀ j ∈ A, φ j ≠ φ' j) ∧
    mixedFidelity
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
      (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ')))) = 1 := by
  intro S B A φ φ'
  have hne : A ≠ B.map S.wiring.symm.toEmbedding := by
    intro h
    have h1 : (1 : Fin 2) ∈ B.map S.wiring.symm.toEmbedding := h ▸ (by decide : (1 : Fin 2) ∈ A)
    simp only [S, B, Finset.mem_map, Finset.mem_singleton, Equiv.coe_toEmbedding] at h1
    obtain ⟨b, rfl, hbeq⟩ := h1
    have h1' : (1 : Equiv.Perm (Fin 2)).symm = 1 := rfl
    rw [h1'] at hbeq
    exact absurd hbeq (by decide)
  have hφ : ∀ j, ‖φ j‖ = 1 := fun _ => norm_ket false
  have hφ' : ∀ j, ‖φ' j‖ = 1 := fun j => by
    dsimp only [φ']
    split_ifs
    · rw [norm_neg]; exact norm_ket false
    · exact norm_ket false
  have hagree : ∀ j ∉ A, φ j = φ' j := fun j hj => by simp [φ, φ', hj]
  have hdiff : ∀ j ∈ A, φ j ≠ φ' j := fun j hj heq => by
    have hval : (1 : ℂ) = -1 := by
      have h0 := congrArg (fun v : QubitState => v.ofLp false) heq
      simpa [φ, φ', hj, ket_apply] using h0
    norm_num at hval
  have hfid :
      mixedFidelity
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ))))
        (reducedStateCompl B (S.oracle ((circuitInverse S.split1).eval (productState φ')))) =
        1 := by
    rw [sensitization_fidelity_eq S B (isBlockClosed_nil B) hφ hφ']
    refine Finset.prod_eq_one fun q _ => ?_
    dsimp only [φ, φ', S]
    split_ifs
    · rw [pureFidelity_eq_sq, inner_neg_right, norm_neg,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ket false), norm_ket]
      norm_num
    · exact pureFidelity_self (norm_ket false)
  exact ⟨hne, hφ, hφ', hagree, hdiff, hfid⟩

/-- **Counterexample to an arbitrary single probe in Algorithm 1 line 352 (`main.tex:352–355`)**:
On a 2-qubit block `B = {0, 1}` with `S₂ = [CNOT(0, 1)]` and `π = id`, the wrong wiring
`σ = swap 0 1 ≠ π` achieves fidelity `1` on the symmetric input `|I''⟩ = |00⟩`, showing that
within-block permutation recovery requires a separating probe such as `canonicalProbe`. -/
theorem single_probe_ambiguity_counterexample :
    let S : SplitCircuit 2 := ⟨[], [placedGate2 Gate.cnot 0 1 (by decide)], 1⟩
    let B : Finset (Fin 2) := Finset.univ
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let ψ : Fin 2 → QubitState := fun _ => ket false
    σ ≠ S.wiring ∧
    mixedFidelity
      (reducedStateOn B (S.oracle ((circuitInverse S.split1).eval (productState ψ))))
      (reducedStateOn B (S.reconstruct σ ((circuitInverse S.split1).eval (productState ψ)))) =
      1 := by
  intro S B σ ψ
  have hne : σ ≠ S.wiring := by
    intro h
    have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h
    simp [σ, S] at h0
  have hB_closed : IsBlockClosed S.split2 B := by
    rw [isBlockClosed_iff]
    intro g _
    exact Or.inl fun _ => Finset.mem_univ _
  have hψ : ∀ j, ‖ψ j‖ = 1 := fun _ => norm_ket false
  have hfid :
      mixedFidelity
        (reducedStateOn B (S.oracle ((circuitInverse S.split1).eval (productState ψ))))
        (reducedStateOn B (S.reconstruct σ ((circuitInverse S.split1).eval (productState ψ)))) =
        1 := by
    rw [blockPerm_fidelity_eq S σ B hB_closed hψ]
    refine Finset.prod_eq_one fun q _ => ?_
    exact pureFidelity_self (norm_ket false)
  exact ⟨hne, hfid⟩

end Papers.arxiv_2511_04842
