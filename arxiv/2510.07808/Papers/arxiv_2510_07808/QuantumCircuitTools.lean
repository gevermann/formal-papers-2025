module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2510_07808.Defs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Gate Primitives, Tree Combinatorics, and Disjoint Parallel Circuits

This module provides the foundational lemmas used in Section 2.1 and Section 4 of
`arXiv:2510.07808`, all proved unconditionally under standard Lean axioms on
`Cslib.Quantum.Circuit`:

## Main definitions

* `emb1`, `emb2`, `emb3`: wire embeddings of `1`, `2`, and `3` distinct qubits into `Fin n`.
* `placedH`, `placedCS`, `placedCNOT`, `placedTof`: placed `{H, CS, CNOT, Tof}` gates.

## Main results

* `eval_placedH_ket`, `eval_placedCS_ket`, `eval_placedCNOT_ket`, `eval_placedTof_ket`,
  `eval_hadamardList_ket`: exact computational-basis action of primitive gates and Hadamard layers.
* `toffoli_simulates_cnot`: Section 4.1 identity `Tof |1, a, b⟩ = (I ⊗ CNOT) |1, a, b⟩`.
* `php_circuit_solves_php`: Section 2.1 quantum circuit with cat-state advice solves
  `ParityHalvingRel` with certainty on all even-weight inputs.
* `exists_edgeColoring_of_isAcyclic`: every finite acyclic graph of maximum degree `≤ Δ` admits a
  proper `Δ`-edge-coloring.
* `tree_edgeXor_fiber`: `edgeXor T` is exact `2`-to-`1` onto `{0, 1}^E` (`z` and `¬z`) for any
  nonempty tree `T`.
* `completeBinaryTree_no_bounded_grid_embedding`: ball-volume obstruction showing that a complete
  binary tree of depth `9` (`1023` vertices, max degree `3`) admits no injective 2D-grid embedding
  with edge length `≤ 2`.
* `layered_parallel_matrix_eq`: interleaving layers of pairwise wire-disjoint copies of a layered
  quantum circuit has the same unitary as running the copies sequentially.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Quantum
open scoped BigOperators

/-! ### Wire Embeddings and Placed Primitive Gates -/

/-- Embedding of a single wire `a` into `Fin n`. -/
def emb1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ a, fun i j _ ↦ Subsingleton.elim i j⟩

@[simp] theorem emb1_apply {n : ℕ} (a : Fin n) (i : Fin 1) : emb1 a i = a := by
  rfl

/-- Embedding of two distinct wires `a ≠ b` into `Fin n`. -/
def emb2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij.symm hab
    · rfl⟩

@[simp] theorem emb2_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : emb2 a b hab 0 = a := by
  rfl

@[simp] theorem emb2_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : emb2 a b hab 1 = b := by
  rfl

/-- Embedding of three pairwise distinct wires `a, b, c` into `Fin n`. -/
def emb3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin n :=
  ⟨![a, b, c], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hab | exact absurd hij hac | exact absurd hij hbc |
        exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm hbc⟩

@[simp] theorem emb3_zero {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 0 = a := by
  rfl

@[simp] theorem emb3_one {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 1 = b := by
  rfl

@[simp] theorem emb3_two {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    emb3 a b c hab hac hbc 2 = c := by
  rfl

/-- Placed Hadamard gate on wire `a`. -/
@[expose] noncomputable def placedH {n : ℕ} (a : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, emb1 a⟩

@[simp] theorem placedH_arity {n : ℕ} (a : Fin n) : (placedH a).arity = 1 := rfl

@[simp] theorem placedH_wires {n : ℕ} (a : Fin n) : (placedH a).wires = emb1 a := rfl

theorem placedH_mem_paperGateSet {n : ℕ} (a : Fin n) :
    (⟨(placedH a).arity, (placedH a).gate⟩ : Σ k, Gate k) ∈ paperGateSet :=
  hadamard_mem_paperGateSet

/-- Placed controlled-phase (`CS`) gate on distinct wires `a, b`. -/
@[expose] noncomputable def placedCS {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PlacedGate n :=
  ⟨2, Gate.ctrlPhase 2, emb2 a b hab⟩

@[simp] theorem placedCS_arity {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (placedCS a b hab).arity = 2 := rfl

@[simp] theorem placedCS_wires {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (placedCS a b hab).wires = emb2 a b hab := rfl

theorem placedCS_mem_paperGateSet {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (⟨(placedCS a b hab).arity, (placedCS a b hab).gate⟩ : Σ k, Gate k) ∈ paperGateSet :=
  ctrlPhase_two_mem_paperGateSet

/-- Placed `CNOT` gate with control `a` and target `b`. -/
@[expose] noncomputable def placedCNOT {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PlacedGate n :=
  ⟨2, Gate.cnot, emb2 a b hab⟩

@[simp] theorem placedCNOT_arity {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (placedCNOT a b hab).arity = 2 := rfl

@[simp] theorem placedCNOT_wires {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (placedCNOT a b hab).wires = emb2 a b hab := rfl

theorem placedCNOT_mem_paperGateSet {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (⟨(placedCNOT a b hab).arity, (placedCNOT a b hab).gate⟩ : Σ k, Gate k) ∈ paperGateSet :=
  cnot_mem_paperGateSet

/-- Placed Toffoli gate with controls `a, b` and target `c`. -/
@[expose] noncomputable def placedTof {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : PlacedGate n :=
  ⟨3, Gate.toffoli, emb3 a b c hab hac hbc⟩

@[simp] theorem placedTof_arity {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (placedTof a b c hab hac hbc).arity = 3 := rfl

@[simp] theorem placedTof_wires {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (placedTof a b c hab hac hbc).wires = emb3 a b c hab hac hbc := rfl

theorem placedTof_mem_paperGateSet {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (⟨(placedTof a b c hab hac hbc).arity, (placedTof a b c hab hac hbc).gate⟩ :
      Σ k, Gate k) ∈ paperGateSet :=
  toffoli_mem_paperGateSet

theorem placedH_wires_eq {n : ℕ} (a : Fin n) (i : Fin (placedH a).arity) :
    (placedH a).wires i = a := by
  dsimp only [placedH]; exact emb1_apply a i

theorem placedCNOT_wires_cases {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (i : Fin (placedCNOT a b hab).arity) :
    (placedCNOT a b hab).wires i = a ∨ (placedCNOT a b hab).wires i = b := by
  dsimp only [placedCNOT]
  fin_cases i
  · exact Or.inl (by change emb2 a b hab 0 = a; exact emb2_zero a b hab)
  · exact Or.inr (by change emb2 a b hab 1 = b; exact emb2_one a b hab)

theorem placedCS_wires_cases {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (i : Fin (placedCS a b hab).arity) :
    (placedCS a b hab).wires i = a ∨ (placedCS a b hab).wires i = b := by
  dsimp only [placedCS]
  fin_cases i
  · exact Or.inl (by change emb2 a b hab 0 = a; exact emb2_zero a b hab)
  · exact Or.inr (by change emb2 a b hab 1 = b; exact emb2_one a b hab)

theorem placedTof_wires_cases {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin (placedTof a b c hab hac hbc).arity) :
    (placedTof a b c hab hac hbc).wires i = a ∨
    (placedTof a b c hab hac hbc).wires i = b ∨
    (placedTof a b c hab hac hbc).wires i = c := by
  dsimp only [placedTof]
  fin_cases i
  · exact Or.inl (by change emb3 a b c hab hac hbc 0 = a; exact emb3_zero a b c hab hac hbc)
  · exact Or.inr (Or.inl (by change emb3 a b c hab hac hbc 1 = b; exact emb3_one a b c hab hac hbc))
  · exact Or.inr (Or.inr (by change emb3 a b c hab hac hbc 2 = c; exact emb3_two a b c hab hac hbc))

/-! ### Exact Action of Primitive Gates on Basis States -/

theorem eval_placedH_ket {n : ℕ} (a : Fin n) (x : Fin n → Bool) :
    (placedH a).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x a false) +
          (if x a then (-1 : ℂ) else 1) • ket (Function.update x a true)) := by
  ext y
  dsimp only [placedH]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  simp only [Gate.hadamard_apply, Function.comp_apply, emb1_apply,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul]
  by_cases hoff : ∀ j, j ≠ a → y j = x j
  · have hcond : ∀ j, (¬∃ _ : Fin 1, a = j) → y j = x j := fun j hj ↦
      hoff j fun hja ↦ hj ⟨0, hja.symm⟩
    rw [ite_eq_left hcond]
    have hfalse : (y = Function.update x a false) ↔ y a = false := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro h; funext j; by_cases hja : j = a
        · subst hja; simp [h]
        · rw [Function.update_of_ne hja, hoff j hja]
    have htrue : (y = Function.update x a true) ↔ y a = true := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro h; funext j; by_cases hja : j = a
        · subst hja; simp [h]
        · rw [Function.update_of_ne hja, hoff j hja]
    rw [if_congr hfalse rfl rfl, if_congr htrue rfl rfl]
    cases y a <;> cases x a <;> simp [mul_comm]
  · push Not at hoff
    obtain ⟨j, hja, hjne⟩ := hoff
    have hcond : ¬∀ k, (¬∃ _ : Fin 1, a = k) → y k = x k := fun h ↦
      hjne (h j fun ⟨_, heq⟩ ↦ hja heq.symm)
    rw [ite_eq_right hcond]
    have hnf : y ≠ Function.update x a false := fun h ↦
      hjne (by rw [h, Function.update_of_ne hja])
    have hnt : y ≠ Function.update x a true := fun h ↦
      hjne (by rw [h, Function.update_of_ne hja])
    simp [hnf, hnt]

theorem eval_placedCS_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    (placedCS a b hab).eval (ket x) = (if x a && x b then Complex.I else 1) • ket x := by
  ext y
  dsimp only [placedCS]
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  dsimp only
  have hcond_apply :
      ((Gate.ctrlPhase 2 : Gate 2) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ emb2 a b hab) (x ∘ emb2 a b hab) =
      if y ∘ emb2 a b hab = x ∘ emb2 a b hab then
        if x a && x b then Complex.I else 1
      else 0 := by
    have h := Gate.ctrlPhase_cond_apply 2 false (y ∘ emb2 a b hab) (x ∘ emb2 a b hab)
    simp only [Bool.cond_false] at h
    rw [h]
    congr 1
    have hiff : (∀ i : Fin 2, (x ∘ emb2 a b hab) i = true) ↔ (x a && x b) = true := by
      simp [Fin.forall_fin_two]
    exact if_congr hiff rfl rfl
  rw [hcond_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right hyx, mul_zero]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, emb2 a b hab i = j) → y j = x j
    · by_cases h2 : y ∘ emb2 a b hab = x ∘ emb2 a b hab
      · exfalso
        apply hyx
        funext j
        by_cases hj : ∃ i : Fin 2, emb2 a b hab i = j
        · obtain ⟨i, rfl⟩ := hj; exact congrFun h2 i
        · exact h1 j hj
      · simp [h2]
    · rw [ite_eq_right h1]

theorem eval_placedCNOT_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    (placedCNOT a b hab).eval (ket x) = ket (Function.update x b (x b ^^ x a)) := by
  have hinv : Function.Involutive (fun v : Fin 2 → Bool ↦ Function.update v 1 (v 1 ^^ v 0)) :=
    fun v ↦ by funext i; fin_cases i <;> simp [Function.update]
  have h := PlacedGate.eval_ofPerm_ket (hinv.toPerm _) (emb2 a b hab) x
  change (placedCNOT a b hab).eval (ket x) = _ at h
  rw [h]
  congr 1
  funext j
  by_cases hjb : j = b
  · rw [hjb, Function.update_self]
    have hw := splitEquiv_symm_apply_wire (emb2 a b hab)
      (hinv.toPerm _ (x ∘ emb2 a b hab)) ((splitEquiv (emb2 a b hab) x).2) 1
    rw [emb2_one] at hw
    simpa [Function.update] using hw
  · by_cases hja : j = a
    · rw [hja, Function.update_of_ne hab]
      have hw := splitEquiv_symm_apply_wire (emb2 a b hab)
        (hinv.toPerm _ (x ∘ emb2 a b hab)) ((splitEquiv (emb2 a b hab) x).2) 0
      rw [emb2_zero] at hw
      simpa [Function.update] using hw
    · have hnot : ¬∃ i : Fin 2, emb2 a b hab i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hja (by simpa using hi.symm)
        · exact hjb (by simpa using hi.symm)
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
        Function.update_of_ne hjb]

theorem eval_placedTof_ket {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x : Fin n → Bool) :
    (placedTof a b c hab hac hbc).eval (ket x) =
      ket (Function.update x c (x c ^^ (x a && x b))) := by
  have hinv : Function.Involutive
      (fun v : Fin 3 → Bool ↦ Function.update v 2 (v 2 ^^ (v 0 && v 1))) :=
    fun v ↦ by funext i; fin_cases i <;> simp [Function.update]
  have h := PlacedGate.eval_ofPerm_ket (hinv.toPerm _) (emb3 a b c hab hac hbc) x
  change (placedTof a b c hab hac hbc).eval (ket x) = _ at h
  rw [h]
  congr 1
  funext j
  by_cases hjc : j = c
  · rw [hjc, Function.update_self]
    have hw := splitEquiv_symm_apply_wire (emb3 a b c hab hac hbc)
      (hinv.toPerm _ (x ∘ emb3 a b c hab hac hbc)) ((splitEquiv (emb3 a b c hab hac hbc) x).2) 2
    rw [emb3_two] at hw
    simpa [Function.update] using hw
  · by_cases hja : j = a
    · rw [hja, Function.update_of_ne hac]
      have hw := splitEquiv_symm_apply_wire (emb3 a b c hab hac hbc)
        (hinv.toPerm _ (x ∘ emb3 a b c hab hac hbc)) ((splitEquiv (emb3 a b c hab hac hbc) x).2) 0
      rw [emb3_zero] at hw
      simpa [Function.update] using hw
    · by_cases hjb : j = b
      · rw [hjb, Function.update_of_ne hbc]
        have hw := splitEquiv_symm_apply_wire (emb3 a b c hab hac hbc)
          (hinv.toPerm _ (x ∘ emb3 a b c hab hac hbc)) ((splitEquiv (emb3 a b c hab hac hbc) x).2) 1
        rw [emb3_one] at hw
        simpa [Function.update] using hw
      · have hnot : ¬∃ i : Fin 3, emb3 a b c hab hac hbc i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hja (by simpa using hi.symm)
          · exact hjb (by simpa using hi.symm)
          · exact hjc (by simpa using hi.symm)
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot, splitEquiv_apply_snd,
          Function.update_of_ne hjc]

/-- Applying Hadamard gates on a duplicate-free list of wires `L` transforms `|x⟩` into the uniform
signed superposition over all bitstrings agreeing with `x` outside `L`. -/
theorem eval_hadamardList_ket {n : ℕ} (L : List (Fin n)) (hL : L.Nodup)
    (x : Fin n → Bool) :
    Circuit.eval (L.map placedH) (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length •
        ∑ y : Fin n → Bool,
          (if ∀ j, j ∉ L → y j = x j then
            (-1 : ℂ) ^ (L.countP fun j ↦ x j && y j)
          else 0) • ket y := by
  induction L generalizing x with
  | nil =>
    simp only [List.map_nil, Circuit.eval_nil, List.length_nil, pow_zero, one_smul,
      List.not_mem_nil, not_false_eq_true, forall_const, List.countP_nil]
    symm
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have : ¬∀ j, y j = x j := fun h ↦ hy (funext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ x) h
  | cons a L ih =>
    obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
    rw [List.map_cons, Circuit.eval_cons, eval_placedH_ket]
    simp only [map_smul, map_add, ih hL', List.length_cons, pow_succ']
    rw [smul_add, smul_smul, smul_comm (if x a then (-1 : ℂ) else 1), smul_smul,
      ← smul_add, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    have hcount (b : Bool) :
        L.countP (fun j ↦ Function.update x a b j && y j) = L.countP (fun j ↦ x j && y j) := by
      refine List.countP_congr fun j hj ↦ ?_
      have hne : j ≠ a := fun h ↦ haL (h ▸ hj)
      rw [Function.update_of_ne hne]
    have hiff (b : Bool) :
        (∀ j, j ∉ L → y j = Function.update x a b j) ↔
          ((∀ j, j ∉ a :: L → y j = x j) ∧ y a = b) := by
      constructor
      · intro h
        refine ⟨fun j hj ↦ ?_, by simpa using h a haL⟩
        rw [List.mem_cons, not_or] at hj
        simpa [Function.update_of_ne hj.1] using h j hj.2
      · rintro ⟨h, hya⟩ j hjL
        by_cases hja : j = a
        · subst hja; simp [hya]
        · rw [Function.update_of_ne hja]
          exact h j (by simp [hja, hjL])
    rw [if_congr (hiff false) rfl rfl, if_congr (hiff true) rfl rfl, hcount false, hcount true]
    by_cases hoff : ∀ j, j ∉ a :: L → y j = x j
    · have ht : (∀ j, j ∉ a :: L → y j = x j) ↔ True := iff_true_intro hoff
      rw [if_congr ht rfl rfl, if_congr (and_congr_left' ht) rfl rfl,
        if_congr (and_congr_left' ht) rfl rfl]
      cases hya : y a <;> cases hxa : x a <;> simp [hya, hxa, pow_succ]
    · simp only [hoff, false_and, ↓reduceIte, mul_zero, add_zero]

/-! ### Section 4.1: Toffoli Simulates CNOT -/

/-- **Section 4.1 (`main.tex:892`)**: a Toffoli gate with first control fixed to `|1⟩` acts as
`I ⊗ CNOT` on the remaining two qubits. -/
theorem toffoli_simulates_cnot (a b : Bool) :
    (placedTof (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)).eval
        (ket ![true, a, b]) =
      (placedCNOT (1 : Fin 3) 2 (by decide)).eval (ket ![true, a, b]) := by
  rw [eval_placedTof_ket, eval_placedCNOT_ket]
  congr 1

/-! ### Section 2.1: Quantum Circuit for the Parity Halving Problem -/

/-- Left-half qubit embedding `Fin n ↪ Fin (n + n)` for the PHP circuit. -/
def phpEmbX (n : ℕ) : Fin n ↪ Fin (n + n) :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Right-half qubit embedding `Fin n ↪ Fin (n + n)` for the PHP circuit. -/
def phpEmbZ (n : ℕ) : Fin n ↪ Fin (n + n) :=
  ⟨fun i ↦ ⟨n + i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩

@[simp] theorem phpEmbX_val (n : ℕ) (i : Fin n) : (phpEmbX n i).1 = i.1 := by rfl

@[simp] theorem phpEmbZ_val (n : ℕ) (i : Fin n) : (phpEmbZ n i).1 = n + i.1 := by rfl

theorem phpEmbX_ne_phpEmbZ (n : ℕ) (i j : Fin n) : phpEmbX n i ≠ phpEmbZ n j := by
  intro h
  have := congrArg Fin.val h
  rw [phpEmbX_val, phpEmbZ_val] at this
  have := i.2
  omega

/-- Concatenate two `n`-bit strings into a `2n`-bit string. -/
def phpPair {n : ℕ} (a b : Fin n → Bool) : Fin (n + n) → Bool :=
  fun j ↦ if h : j.1 < n then a ⟨j.1, h⟩ else b ⟨j.1 - n, by omega⟩

private theorem phpPair_embX {n : ℕ} (a b : Fin n → Bool) (i : Fin n) :
    phpPair a b (phpEmbX n i) = a i := by
  have hi : (phpEmbX n i).1 < n := i.2
  dsimp only [phpPair]
  rw [dite_eq_left hi]
  congr 1

private theorem phpPair_embZ {n : ℕ} (a b : Fin n → Bool) (i : Fin n) :
    phpPair a b (phpEmbZ n i) = b i := by
  have hi : ¬((phpEmbZ n i).1 < n) := by rw [phpEmbZ_val]; omega
  dsimp only [phpPair]
  rw [dite_eq_right hi]
  congr 1
  apply Fin.ext
  dsimp only
  rw [phpEmbZ_val]
  omega

private theorem csList_eval_ket {n : ℕ} (k : ℕ) (hk : k ≤ n) (x z : Fin n → Bool) :
    Circuit.eval ((List.finRange k).map fun i ↦
        placedCS (phpEmbX n ⟨i.1, by omega⟩) (phpEmbZ n ⟨i.1, by omega⟩)
          (phpEmbX_ne_phpEmbZ n _ _))
      (ket (phpPair x z)) =
      Complex.I ^ (∑ i : Fin k, if x ⟨i.1, by omega⟩ && z ⟨i.1, by omega⟩ then 1 else 0) •
        ket (phpPair x z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : List.finRange (k + 1) =
        (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [hik])]; simp
        · have hik' : i = k := by simp at hi₁; omega
          subst hik'
          rw [List.getElem_append_right (by simp)]
          simp [Fin.last]
    rw [hsplit, List.map_append, List.map_map, List.map_singleton, Circuit.eval_append]
    have hcomp :
        (List.map ((fun i : Fin (k + 1) ↦
          placedCS (phpEmbX n ⟨i.1, by omega⟩) (phpEmbZ n ⟨i.1, by omega⟩)
            (phpEmbX_ne_phpEmbZ n _ _)) ∘ Fin.castSucc) (List.finRange k)) =
        (List.finRange k).map fun i ↦
          placedCS (phpEmbX n ⟨i.1, by omega⟩) (phpEmbZ n ⟨i.1, by omega⟩)
            (phpEmbX_ne_phpEmbZ n _ _) := rfl
    rw [hcomp, ih (by omega), map_smul, Circuit.eval_cons, Circuit.eval_nil, eval_placedCS_ket,
      phpPair_embX, phpPair_embZ, smul_smul, Fin.sum_univ_castSucc]
    congr 1
    rw [pow_add]
    change _ = Complex.I ^
        (∑ i : Fin k, if (x ⟨i.1, by omega⟩ && z ⟨i.1, by omega⟩) = true then 1 else 0) *
      Complex.I ^ (if (x ⟨k, by omega⟩ && z ⟨k, by omega⟩) = true then 1 else 0)
    cases h : x ⟨k, by omega⟩ && z ⟨k, by omega⟩ <;> simp [h, mul_comm]

/-- **Section 2.1 (`main.tex:354–362`)**: starting from `|x⟩ ⊗ (|0^n⟩ + |1^n⟩)/√2` on `2n` qubits
with `n ≥ 1` and `|x|` even, applying parallel `CS` gates between register `1` and register `2`
followed by `H^{⊗ n}` on register `2` yields probability `2^{-(n-1)}` on every `y` satisfying
`ParityHalvingRel n x y` and probability `0` otherwise. -/
theorem php_circuit_solves_php (n : ℕ) (hn : 1 ≤ n) (x : Fin n → Bool)
    (heven : Even (hammingWeight x)) :
    let catState : Qubits (n + n) :=
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (phpPair x fun _ ↦ false) + ket (phpPair x fun _ ↦ true))
    let csLayer : Circuit (n + n) :=
      (List.finRange n).map fun i ↦
        placedCS (phpEmbX n i) (phpEmbZ n i) (phpEmbX_ne_phpEmbZ n i i)
    let hLayer : Circuit (n + n) := (List.finRange n).map fun i ↦ placedH (phpEmbZ n i)
    let finalState : Qubits (n + n) := Circuit.eval (csLayer ++ hLayer) catState
    ∀ y : Fin n → Bool,
      (ParityHalvingRel n x y → ‖finalState.ofLp (phpPair x y)‖ ^ 2 = ((2 : ℝ) ^ (n - 1))⁻¹) ∧
      (¬ParityHalvingRel n x y → ‖finalState.ofLp (phpPair x y)‖ ^ 2 = 0) := by
  classical
  intro catState csLayer hLayer finalState y
  have hLnodup : ((List.finRange n).map (phpEmbZ n)).Nodup :=
    (List.nodup_finRange n).map (phpEmbZ n).injective
  have hcs0 : Circuit.eval csLayer (ket (phpPair x fun _ ↦ false)) =
      ket (phpPair x fun _ ↦ false) := by
    have h := csList_eval_ket (n := n) n le_rfl x (fun _ ↦ false)
    simpa [csLayer] using h
  have hcs1 : Circuit.eval csLayer (ket (phpPair x fun _ ↦ true)) =
      Complex.I ^ hammingWeight x • ket (phpPair x fun _ ↦ true) := by
    have h := csList_eval_ket (n := n) n le_rfl x (fun _ ↦ true)
    simpa [csLayer, hammingWeight_eq_sum] using h
  have hphase : Complex.I ^ hammingWeight x = (-1 : ℂ) ^ (hammingWeight x / 2) := by
    obtain ⟨k, hk⟩ := heven
    have hdiv : hammingWeight x / 2 = k := by omega
    rw [hdiv, hk, ← two_mul, pow_mul, Complex.I_sq]
  have hEvalH (b : Bool) :
      (Circuit.eval hLayer (ket (phpPair x fun _ ↦ b))).ofLp (phpPair x y) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
          if b then (-1 : ℂ) ^ hammingWeight y else 1 := by
    have hmap : hLayer = ((List.finRange n).map (phpEmbZ n)).map placedH := by
      simp [hLayer, List.map_map, Function.comp_def]
    rw [hmap, eval_hadamardList_ket _ hLnodup]
    simp only [List.length_map, List.length_finRange, WithLp.ofLp_smul, WithLp.ofLp_sum,
      Finset.sum_apply, Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hoff : ∀ j : Fin (n + n), j ∉ (List.finRange n).map (phpEmbZ n) →
        phpPair x y j = phpPair x (fun _ ↦ b) j := by
      intro j hj
      by_cases hjn : j.1 < n
      · simp [phpPair, hjn]
      · exfalso
        apply hj
        refine List.mem_map.mpr ⟨⟨j.1 - n, by omega⟩, List.mem_finRange _, ?_⟩
        apply Fin.ext
        rw [phpEmbZ_val]
        dsimp only
        omega
    rw [ite_eq_left hoff]
    have hcount : (((List.finRange n).map (phpEmbZ n)).countP
        fun j ↦ phpPair x (fun _ ↦ b) j && phpPair x y j) =
        if b then hammingWeight y else 0 := by
      rw [List.countP_map]
      have hcongr : (List.finRange n).countP
          (fun i ↦ phpPair x (fun _ ↦ b) (phpEmbZ n i) && phpPair x y (phpEmbZ n i)) =
          (List.finRange n).countP (fun i ↦ b && y i) :=
        List.countP_congr fun i _ ↦ by rw [phpPair_embZ, phpPair_embZ]
      change (List.finRange n).countP
          (fun i ↦ phpPair x (fun _ ↦ b) (phpEmbZ n i) && phpPair x y (phpEmbZ n i)) = _
      rw [hcongr]
      cases b
      · simp
      · simp only [Bool.true_and, ↓reduceIte, hammingWeight_eq_sum]
        rw [List.countP_eq_length_filter]
        have hcard : ((List.finRange n).filter fun i ↦ y i).length =
            (Finset.univ.filter fun i : Fin n ↦ y i = true).card := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
          congr 1
          ext i
          simp
        rw [hcard, Finset.card_filter]
    rw [hcount]
    cases b <;> simp
  have hamp : finalState.ofLp (phpPair x y) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) *
        (1 + (-1 : ℂ) ^ (hammingWeight x / 2 + hammingWeight y)) := by
    dsimp only [finalState, catState]
    rw [Circuit.eval_append, map_smul, map_add, hcs0, hcs1, hphase, map_smul, map_add,
      map_smul, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.smul_apply,
      Pi.add_apply, Pi.smul_apply, hEvalH false, hEvalH true]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, smul_eq_mul, pow_add, pow_succ']
    ring
  rw [hamp, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, ← pow_mul,
    inv_pow, mul_comm (n + 1) 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnorm_sum : ‖(1 : ℂ) + (-1 : ℂ) ^ (hammingWeight x / 2 + hammingWeight y)‖ ^ 2 =
      if hammingWeight y % 2 = (hammingWeight x / 2) % 2 then (4 : ℝ) else 0 := by
    rcases Nat.even_or_odd (hammingWeight x / 2 + hammingWeight y) with hE | hO
    · rw [Even.neg_one_pow hE]
      have hmod : hammingWeight y % 2 = (hammingWeight x / 2) % 2 := by
        obtain ⟨r, hr⟩ := hE; omega
      rw [ite_eq_left hmod]
      norm_num
    · rw [Odd.neg_one_pow hO]
      have hmod : hammingWeight y % 2 ≠ (hammingWeight x / 2) % 2 := by
        obtain ⟨r, hr⟩ := hO; omega
      rw [ite_eq_right hmod]
      norm_num
  have hrel : ParityHalvingRel n x y ↔ hammingWeight y % 2 = (hammingWeight x / 2) % 2 := by
    rw [parityHalvingRel_iff]
    exact and_iff_right heven
  have hpow2 : (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) := by
    have hsub : n + 1 = (n - 1) + 2 := by omega
    rw [hsub, pow_add]; ring
  rw [hnorm_sum]
  constructor
  · intro hphp
    rw [ite_eq_left (hrel.mp hphp), hpow2, mul_inv, mul_comm ((4 : ℝ)⁻¹), mul_assoc,
      inv_mul_cancel₀ (by norm_num), mul_one]
  · intro hnot
    rw [ite_eq_right (fun h ↦ hnot (hrel.mpr h))]; simp

/-! ### Tree Combinatorics: Proper `Δ`-Edge-Coloring and `edgeXor` Fiber -/

/-- Every finite acyclic graph with maximum vertex degree at most `Δ` admits a proper
`Δ`-edge-coloring. -/
theorem exists_edgeColoring_of_isAcyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsAcyclic) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) :
    ∃ col : G.edgeSet → Fin Δ,
      ∀ e₁ e₂ : G.edgeSet, ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) →
        e₁ ≠ e₂ → col e₁ ≠ col e₂ := by
  classical
  suffices ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → H.IsAcyclic → (∀ v, H.degree v ≤ Δ) →
      ∃ col : H.edgeSet → Fin Δ,
        ∀ e₁ e₂ : H.edgeSet, ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) →
          e₁ ≠ e₂ → col e₁ ≠ col e₂ by
    exact this G.edgeFinset.card G rfl hG hdeg
  intro m
  induction m with
  | zero =>
    intro H _ hcard _ _
    have hemp : IsEmpty H.edgeSet := by
      refine ⟨fun e ↦ ?_⟩
      have hmem : (e : Sym2 V) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr e.2
      rw [Finset.card_eq_zero.mp hcard] at hmem
      exact Finset.notMem_empty _ hmem
    exact ⟨fun e ↦ hemp.elim e, fun e ↦ hemp.elim e⟩
  | succ m ih =>
    intro H _ hcard hacyc hdegH
    have hne_edges : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀_mem⟩ := hne_edges
    have he₀_set : e₀ ∈ H.edgeSet := SimpleGraph.mem_edgeFinset.mp he₀_mem
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj0 : H.Adj u₀ v₀ := he₀_set
      let c := H.connectedComponentMk u₀
      have htree_c : c.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent c
      have hu₀_c : u₀ ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
      have hv₀_c : v₀ ∈ c.supp :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (SimpleGraph.ConnectedComponent.sound hadj0.symm.reachable)
      have hnt_c : Nontrivial c.supp := ⟨⟨⟨u₀, hu₀_c⟩, ⟨v₀, hv₀_c⟩,
        fun h ↦ hadj0.ne (congrArg Subtype.val h)⟩⟩
      obtain ⟨⟨u, hu⟩, hdeg_u_c⟩ := htree_c.exists_vert_degree_one_of_nontrivial
      have hdeg_u : H.degree u = 1 := by
        rw [← hdeg_u_c, SimpleGraph.degree, SimpleGraph.degree]
        refine Finset.card_bij (fun w hw ↦ ⟨w, by
            rw [SimpleGraph.mem_neighborFinset] at hw
            exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
              (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hu).symm.trans
                (SimpleGraph.ConnectedComponent.sound hw.reachable)).symm⟩)
          ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
        · intro w₁ _ w₂ _ h
          exact congrArg Subtype.val h
        · intro ⟨w, hw⟩ hmem
          rw [SimpleGraph.mem_neighborFinset] at hmem
          exact ⟨w, (SimpleGraph.mem_neighborFinset H u w).mpr hmem, rfl⟩
      obtain ⟨v, huv, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg_u
      let e : Sym2 V := s(u, v)
      let H' : SimpleGraph V := H.deleteEdges {e}
      have hH'_le : H' ≤ H := SimpleGraph.deleteEdges_le _
      have hH'_acyc : H'.IsAcyclic := hacyc.anti hH'_le
      have hH'_card : H'.edgeFinset.card = m := by
        have hsub : H'.edgeFinset = H.edgeFinset.erase e := by
          ext x
          simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
        rw [hsub, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr huv), hcard]
        omega
      have hH'_deg : ∀ w, H'.degree w ≤ Δ := fun w ↦
        (SimpleGraph.degree_le_of_le hH'_le).trans (hdegH w)
      obtain ⟨col', hcol'⟩ := ih H' hH'_card hH'_acyc hH'_deg
      let usedV : Finset (Fin Δ) :=
        (H'.incidenceFinset v).attach.image fun x ↦
          col' ⟨x.1, ((SimpleGraph.mem_incidenceFinset (G := H') (v := v) (e := x.1)).mp x.2).1⟩
      have hcard_used : usedV.card < Δ := by
        have hdeg_v_lt : H'.degree v < H.degree v := by
          rw [SimpleGraph.degree, SimpleGraph.degree]
          refine Finset.card_lt_card ⟨fun w hw ↦ ?_, ?_⟩
          · rw [SimpleGraph.mem_neighborFinset] at hw ⊢
            exact hH'_le hw
          · intro hsub
            have hu_mem : u ∈ H.neighborFinset v :=
              (SimpleGraph.mem_neighborFinset H v u).mpr huv.symm
            have hu_H' := (SimpleGraph.mem_neighborFinset H' v u).mp (hsub hu_mem)
            simp [H', e] at hu_H'
        calc usedV.card
            ≤ (H'.incidenceFinset v).attach.card := Finset.card_image_le
          _ = (H'.incidenceFinset v).card := Finset.card_attach
          _ = H'.degree v := SimpleGraph.card_incidenceFinset_eq_degree H' v
          _ < H.degree v := hdeg_v_lt
          _ ≤ Δ := hdegH v
      have hex_free : ∃ c₀ : Fin Δ, c₀ ∉ usedV := by
        by_contra hno
        push Not at hno
        have hcard_eq : usedV.card = Δ := by
          have : usedV = Finset.univ := Finset.eq_univ_iff_forall.mpr hno
          rw [this, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨c₀, hc₀⟩ := hex_free
      let col : H.edgeSet → Fin Δ := fun x ↦
        if hx : (x : Sym2 V) = e then c₀
        else col' ⟨x.1, by
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨x.2, hx⟩⟩
      refine ⟨col, fun e₁ e₂ w hw₁ hw₂ hne ↦ ?_⟩
      by_cases h1 : (e₁ : Sym2 V) = e
      · have h2 : (e₂ : Sym2 V) ≠ e := fun h ↦ hne (Subtype.ext (h1.trans h.symm))
        simp only [col, dite_eq_left h1, dite_eq_right h2]
        have hw_uv : w = u ∨ w = v := by
          rw [h1] at hw₁
          exact Sym2.mem_iff.mp hw₁
        rcases hw_uv with rfl | rfl
        · exfalso
          have hmem2 : (e₂ : Sym2 V) ∈ H.edgeSet := e₂.2
          obtain ⟨w', hw'⟩ := Sym2.mem_iff_exists.mp hw₂
          have hadj_uw' : H.Adj w w' := by
            rw [hw'] at hmem2
            exact hmem2
          have hw'_eq : w' = v := huniq w' hadj_uw'
          exact h2 (hw'.trans (by rw [hw'_eq]))
        · intro heq
          apply hc₀
          refine Finset.mem_image.mpr ⟨⟨e₂.1, ?_⟩, Finset.mem_attach _ _, heq.symm⟩
          rw [SimpleGraph.mem_incidenceFinset]
          exact ⟨by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e₂.2, h2⟩, hw₂⟩
      · by_cases h2 : (e₂ : Sym2 V) = e
        · simp only [col, dite_eq_right h1, dite_eq_left h2]
          have hw_uv : w = u ∨ w = v := by
            rw [h2] at hw₂
            exact Sym2.mem_iff.mp hw₂
          rcases hw_uv with rfl | rfl
          · exfalso
            have hmem1 : (e₁ : Sym2 V) ∈ H.edgeSet := e₁.2
            obtain ⟨w', hw'⟩ := Sym2.mem_iff_exists.mp hw₁
            have hadj_uw' : H.Adj w w' := by
              rw [hw'] at hmem1
              exact hmem1
            have hw'_eq : w' = v := huniq w' hadj_uw'
            exact h1 (hw'.trans (by rw [hw'_eq]))
          · intro heq
            apply hc₀
            refine Finset.mem_image.mpr ⟨⟨e₁.1, ?_⟩, Finset.mem_attach _ _, heq⟩
            rw [SimpleGraph.mem_incidenceFinset]
            exact ⟨by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e₁.2, h1⟩, hw₁⟩
        · simp only [col, dite_eq_right h1, dite_eq_right h2]
          exact hcol'
            ⟨e₁.1, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e₁.2, h1⟩⟩
            ⟨e₂.1, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e₂.2, h2⟩⟩
            w hw₁ hw₂ (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : H'.edgeSet → Sym2 V) h)))

/-- XOR of a function `w : G.edgeSet → Bool` along all edges of a walk. -/
private def walkEdgeXor {V : Type*} {G : SimpleGraph V} (w : G.edgeSet → Bool) :
    ∀ {u v : V}, G.Walk u v → Bool
  | _, _, .nil => false
  | _, _, .cons h p => w ⟨s(_, _), h⟩ ^^ walkEdgeXor w p

private theorem walkEdgeXor_concat {V : Type*} {G : SimpleGraph V} (w : G.edgeSet → Bool)
    {u v x : V} (p : G.Walk u v) (h : G.Adj v x) :
    walkEdgeXor w (p.concat h) = (walkEdgeXor w p ^^ w ⟨s(v, x), h⟩) := by
  induction p with
  | nil => simp [SimpleGraph.Walk.concat, walkEdgeXor]
  | cons h' p ih =>
    simp only [SimpleGraph.Walk.concat_cons, walkEdgeXor, ih, Bool.xor_assoc]

/-- For a nonempty tree `T`, `edgeXor T : (V → Bool) → (T.edgeSet → Bool)` is exact `2`-to-`1`
onto `T.edgeSet → Bool`, with every fiber of the form `{z₀, ¬z₀}`. -/
theorem tree_edgeXor_fiber {V : Type*} [Nonempty V] (T : SimpleGraph V) (hT : T.IsTree)
    (w : T.edgeSet → Bool) :
    ∃ z₀ : V → Bool, ∀ z : V → Bool, edgeXor T z = w ↔ z = z₀ ∨ z = (fun v ↦ !z₀ v) := by
  classical
  obtain ⟨r⟩ := ‹Nonempty V›
  let z₀ : V → Bool := fun v ↦ walkEdgeXor w (hT.existsUnique_path r v).choose
  have hz₀_adj : ∀ {u v : V} (h : T.Adj u v), (z₀ u ^^ z₀ v) = w ⟨s(u, v), h⟩ := by
    intro u v h
    set pu := (hT.existsUnique_path r u).choose
    set pv := (hT.existsUnique_path r v).choose
    have hpu : pu.IsPath := (hT.existsUnique_path r u).choose_spec.1
    have hpv : pv.IsPath := (hT.existsUnique_path r v).choose_spec.1
    by_cases hv_pu : v ∈ pu.support
    · have hcat : pu = pv.concat h.symm := hT.isAcyclic.path_concat hpv hpu h.symm hv_pu
      change (walkEdgeXor w pu ^^ walkEdgeXor w pv) = w ⟨s(u, v), h⟩
      rw [hcat, walkEdgeXor_concat]
      have hsym : (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩ :=
        Subtype.ext (Sym2.eq_swap)
      rw [hsym]
      cases walkEdgeXor w pv <;> cases w ⟨s(u, v), h⟩ <;> rfl
    · have hu_pv : u ∈ pv.support :=
        hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpv hpu h.symm hv_pu
      have hcat : pv = pu.concat h := hT.isAcyclic.path_concat hpu hpv h hu_pv
      change (walkEdgeXor w pu ^^ walkEdgeXor w pv) = w ⟨s(u, v), h⟩
      rw [hcat, walkEdgeXor_concat]
      cases walkEdgeXor w pu <;> cases w ⟨s(u, v), h⟩ <;> rfl
  have hz₀ : edgeXor T z₀ = w := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact hz₀_adj he
  refine ⟨z₀, fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · have hwalk : ∀ {u v : V} (p : T.Walk u v), (z u ^^ z₀ u) = (z v ^^ z₀ v) := by
      intro u v p
      induction p with
      | nil => rfl
      | @cons a b c hab _ ih =>
        have h1 : (z a ^^ z b) = (z₀ a ^^ z₀ b) := by
          have := congrFun (hz.trans hz₀.symm) ⟨s(a, b), hab⟩
          simpa only [edgeXor_mk] using this
        have h2 : (z a ^^ z₀ a) = (z b ^^ z₀ b) := by
          cases hza : z a <;> cases hzb : z b <;> cases h0a : z₀ a <;> cases h0b : z₀ b <;>
            simp [hza, hzb, h0a, h0b] at h1 ⊢
        exact h2.trans ih
    have hall : ∀ v : V, (z v ^^ z₀ v) = (z r ^^ z₀ r) := fun v ↦
      (hwalk (hT.existsUnique_path r v).choose).symm
    cases hb : z r ^^ z₀ r
    · left
      funext v
      have hv := hall v
      rw [hb] at hv
      cases hzv : z v <;> cases h0v : z₀ v <;> simp [hzv, h0v] at hv ⊢
    · right
      funext v
      have hv := hall v
      rw [hb] at hv
      cases hzv : z v <;> cases h0v : z₀ v <;> simp [hzv, h0v] at hv ⊢
  · rintro (rfl | rfl)
    · exact hz₀
    · rw [edgeXor_not, hz₀]

/-- Ball-volume obstruction (for `## Formalization Notes`): a complete binary tree of depth `9`
(`1023` vertices, max degree `3`) admits NO injective embedding into `ℤ × ℤ` mapping every edge to
Manhattan distance at most `2` (so an arbitrary degree-`3` tree is not 2D-grid-local without
choosing a planar/grid-embeddable tree). -/
theorem completeBinaryTree_no_bounded_grid_embedding :
    let V := Σ d : Fin 10, Fin (2 ^ d.1)
    let parent (d : Fin 9) (i : Fin (2 ^ (d.1 + 1))) : Fin (2 ^ d.1) :=
      ⟨i.1 / 2, by have hi := i.2; have _hp : 2 ^ (d.1 + 1) = 2 ^ d.1 * 2 := pow_succ _ _; omega⟩
    let adj (u v : V) : Prop :=
      (∃ (d : Fin 9) (hu : u.1.1 = d.1) (hv : v.1.1 = d.1 + 1),
        parent d ⟨v.2.1, hv ▸ v.2.2⟩ = ⟨u.2.1, hu ▸ u.2.2⟩) ∨
      (∃ (d : Fin 9) (hv : v.1.1 = d.1) (hu : u.1.1 = d.1 + 1),
        parent d ⟨u.2.1, hu ▸ u.2.2⟩ = ⟨v.2.1, hv ▸ v.2.2⟩)
    ¬∃ pos : V ↪ ℤ × ℤ,
      ∀ u v : V, adj u v → LayeredQuantumCircuit.gridDist (pos u) (pos v) ≤ 2 := by
  intro V parent adj
  rintro ⟨pos, hpos⟩
  let root : V := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  have hdist : ∀ u : V, LayeredQuantumCircuit.gridDist (pos u) (pos root) ≤ 2 * u.1.1 := by
    rintro ⟨⟨k, hk⟩, i⟩
    induction k with
    | zero =>
      rcases i with ⟨iv, hiv⟩
      have hiv0 : iv = 0 := by have h : iv < 1 := hiv; omega
      subst hiv0
      simp [root, LayeredQuantumCircuit.gridDist_eq]
    | succ k ih =>
      have hk9 : k < 9 := by omega
      let d : Fin 9 := ⟨k, hk9⟩
      let u : V := ⟨⟨k + 1, hk⟩, i⟩
      let p : V := ⟨⟨k, by omega⟩, parent d i⟩
      have hadj : adj p u := Or.inl ⟨d, rfl, rfl, rfl⟩
      have hstep : LayeredQuantumCircuit.gridDist (pos u) (pos p) ≤ 2 := by
        have hpu := hpos p u hadj
        rw [LayeredQuantumCircuit.gridDist_eq] at hpu ⊢
        have h1 : ((pos u).1 - (pos p).1).natAbs = ((pos p).1 - (pos u).1).natAbs := by omega
        have h2 : ((pos u).2 - (pos p).2).natAbs = ((pos p).2 - (pos u).2).natAbs := by omega
        omega
      have hih := ih (by omega) (parent d i)
      change LayeredQuantumCircuit.gridDist (pos u) (pos root) ≤ 2 * (k + 1)
      change LayeredQuantumCircuit.gridDist (pos p) (pos root) ≤ 2 * k at hih
      rw [LayeredQuantumCircuit.gridDist_eq] at hstep hih ⊢
      omega
  let B : Finset (ℤ × ℤ) :=
    (Finset.Icc (-18 : ℤ) 18).biUnion fun x ↦
      (Finset.Icc (-(18 - (x.natAbs : ℤ))) (18 - (x.natAbs : ℤ))).map
        ⟨fun y ↦ (x, y), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hcard_B : B.card ≤ 685 := by
    calc B.card
        ≤ ∑ x ∈ Finset.Icc (-18 : ℤ) 18,
            ((Finset.Icc (-(18 - (x.natAbs : ℤ))) (18 - (x.natAbs : ℤ))).map
              ⟨fun y ↦ (x, y), fun _ _ h ↦ congrArg Prod.snd h⟩).card := Finset.card_biUnion_le
      _ = ∑ x ∈ Finset.Icc (-18 : ℤ) 18, (2 * (18 - x.natAbs) + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.card_map, Int.card_Icc]
          have hx' := Finset.mem_Icc.mp hx
          have hna : x.natAbs ≤ 18 := by omega
          omega
      _ = 685 := by decide
  have hcard_V : Fintype.card V = 1023 := by
    simp only [V, Fintype.card_sigma, Fintype.card_fin]
    decide
  let shiftPos : V → ℤ × ℤ := fun u ↦ ((pos u).1 - (pos root).1, (pos u).2 - (pos root).2)
  have hinj : Function.Injective shiftPos := by
    intro u v h
    apply pos.injective
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [shiftPos] at h1 h2
    exact Prod.ext (by omega) (by omega)
  have hmaps : ∀ u ∈ (Finset.univ : Finset V), shiftPos u ∈ B := by
    intro u _
    have hd := hdist u
    have hu9 : u.1.1 ≤ 9 := by omega
    rw [LayeredQuantumCircuit.gridDist_eq] at hd
    simp only [B, shiftPos, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
    refine ⟨(pos u).1 - (pos root).1, ⟨by omega, by omega⟩,
      (pos u).2 - (pos root).2, ⟨by omega, by omega⟩, rfl⟩
  have hle : Fintype.card V ≤ B.card := by
    simpa [Finset.card_univ] using Finset.card_le_card_of_injOn shiftPos hmaps
      (fun u _ v _ h ↦ hinj h)
  omega

/-! ### Disjoint Parallel Layered Circuit Commutation -/

/-- Two circuits acting on disjoint wire embeddings commute. -/
theorem circuit_matrix_mapWires_comm {m₁ m₂ N : ℕ}
    (e₁ : Fin m₁ ↪ Fin N) (e₂ : Fin m₂ ↪ Fin N)
    (hdisj : ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂) (C₁ : Circuit m₁) (C₂ : Circuit m₂) :
    Circuit.matrix (C₁.mapWires e₁) * Circuit.matrix (C₂.mapWires e₂) =
      Circuit.matrix (C₂.mapWires e₂) * Circuit.matrix (C₁.mapWires e₁) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, Circuit.matrix_mapWires,
    ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
  have hstep {k₁ k₂ : ℕ} (A : Fin k₁ ↪ Fin N) (B : Fin k₂ ↪ Fin N)
      (hd : ∀ i₁ i₂, A i₁ ≠ B i₂) (P : Circuit k₁) (Q : Circuit k₂) :
      (∑ z : Fin N → Bool,
        if AgreeOff A y z ∧ AgreeOff B z x then
          (Circuit.matrix P : Matrix _ _ ℂ) (y ∘ A) (z ∘ A) *
            (Circuit.matrix Q : Matrix _ _ ℂ) (z ∘ B) (x ∘ B)
        else 0) =
      if ∀ j, (∀ i₁, A i₁ ≠ j) → (∀ i₂, B i₂ ≠ j) → y j = x j then
        (Circuit.matrix P : Matrix _ _ ℂ) (y ∘ A) (x ∘ A) *
          (Circuit.matrix Q : Matrix _ _ ℂ) (y ∘ B) (x ∘ B)
      else 0 := by
    let z₀ : Fin N → Bool := fun j ↦ if ∃ i, A i = j then x j else y j
    rw [Finset.sum_eq_single z₀]
    · have hz₀A : z₀ ∘ A = x ∘ A := funext fun i ↦ by simp [z₀]
      have hz₀B : z₀ ∘ B = y ∘ B := funext fun i ↦ by
        have hnot : ¬∃ i₁, A i₁ = B i := fun ⟨i₁, h⟩ ↦ hd i₁ i h
        simp [z₀, hnot]
      have hcond : (AgreeOff A y z₀ ∧ AgreeOff B z₀ x) ↔
          ∀ j, (∀ i₁, A i₁ ≠ j) → (∀ i₂, B i₂ ≠ j) → y j = x j := by
        constructor
        · rintro ⟨hA, hB⟩ j h1 h2
          exact (hA j h1).trans (hB j h2)
        · intro h
          refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · have hnot : ¬∃ i₁, A i₁ = j := fun ⟨i₁, hi⟩ ↦ hj i₁ hi
            simp [z₀, hnot]
          · by_cases hA : ∃ i₁, A i₁ = j
            · simp [z₀, hA]
            · simp only [z₀, ite_eq_right hA]
              exact h j (fun i₁ hi ↦ hA ⟨i₁, hi⟩) hj
      rw [if_congr hcond rfl rfl, hz₀A, hz₀B]
    · intro z _ hz
      rw [ite_eq_right]
      rintro ⟨hA, hB⟩
      apply hz
      funext j
      by_cases hAj : ∃ i₁, A i₁ = j
      · obtain ⟨i₁, rfl⟩ := hAj
        have hnotB : ∀ i₂, B i₂ ≠ A i₁ := fun i₂ h ↦ hd i₁ i₂ h.symm
        simpa [z₀] using hB (A i₁) hnotB
      · simp only [z₀, ite_eq_right hAj]
        exact (hA j fun i₁ hi ↦ hAj ⟨i₁, hi⟩).symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsw1 : ∀ z : Fin N → Bool, (AgreeOff e₂ z x ∧ AgreeOff e₁ y z) ↔
      (AgreeOff e₁ y z ∧ AgreeOff e₂ z x) := fun _ ↦ and_comm
  have hsw2 : ∀ z : Fin N → Bool, (AgreeOff e₁ z x ∧ AgreeOff e₂ y z) ↔
      (AgreeOff e₂ y z ∧ AgreeOff e₁ z x) := fun _ ↦ and_comm
  simp_rw [hsw1, hsw2]
  rw [hstep e₁ e₂ hdisj C₁ C₂, hstep e₂ e₁ (fun i₂ i₁ h ↦ hdisj i₁ i₂ h.symm) C₂ C₁]
  have hcond_iff :
      (∀ j, (∀ i₁, e₁ i₁ ≠ j) → (∀ i₂, e₂ i₂ ≠ j) → y j = x j) ↔
      (∀ j, (∀ i₂, e₂ i₂ ≠ j) → (∀ i₁, e₁ i₁ ≠ j) → y j = x j) :=
    ⟨fun h j h2 h1 ↦ h j h1 h2, fun h j h1 h2 ↦ h j h2 h1⟩
  rw [if_congr hcond_iff rfl rfl]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- Interleaving layers of pairwise wire-disjoint copies of a layered circuit produces the same
unitary as running the copies sequentially (`embs.flatMap (Circuit.mapWires · C.toCircuit)`). -/
theorem layered_parallel_matrix_eq {m N : ℕ} (C : LayeredQuantumCircuit m)
    (embs : List (Fin m ↪ Fin N)) (hembs : embs.Pairwise fun e₁ e₂ ↦ ∀ i₁ i₂, e₁ i₁ ≠ e₂ i₂) :
    Circuit.matrix (C.layers.flatMap fun Lyr ↦
        embs.flatMap fun e ↦ Circuit.mapWires e Lyr.gates) =
      Circuit.matrix (embs.flatMap fun e ↦ Circuit.mapWires e C.toCircuit) := by
  induction embs with
  | nil =>
    have hnil : (C.layers.flatMap fun _ ↦ ([] : Circuit N)) = [] := by
      induction C.layers with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    simp [hnil]
  | cons e embs ih =>
    obtain ⟨he_disj, hembs'⟩ := List.pairwise_cons.mp hembs
    rw [List.flatMap_cons, Circuit.matrix_append, ← ih hembs']
    suffices ∀ (Ls : List (QuantumLayer m)),
        Circuit.matrix (Ls.flatMap fun Lyr ↦ Circuit.mapWires e Lyr.gates ++
            embs.flatMap fun e' ↦ Circuit.mapWires e' Lyr.gates) =
          Circuit.matrix (Ls.flatMap fun Lyr ↦
              embs.flatMap fun e' ↦ Circuit.mapWires e' Lyr.gates) *
            Circuit.matrix (Circuit.mapWires e (Ls.flatMap QuantumLayer.gates)) by
      simpa [LayeredQuantumCircuit.toCircuit_eq, List.flatMap_cons] using this C.layers
    intro Ls
    induction Ls with
    | nil => simp
    | cons Lyr Ls ihL =>
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, Circuit.matrix_append,
        Circuit.matrix_append, Circuit.matrix_append, ihL,
        show Circuit.mapWires e (Lyr.gates ++ Ls.flatMap QuantumLayer.gates) =
          Circuit.mapWires e Lyr.gates ++ Circuit.mapWires e (Ls.flatMap QuantumLayer.gates) from
          List.map_append, Circuit.matrix_append]
      have hcomm_embs (M M' : Circuit m) :
          Circuit.matrix (embs.flatMap fun e' ↦ Circuit.mapWires e' M') *
              Circuit.matrix (Circuit.mapWires e M) =
            Circuit.matrix (Circuit.mapWires e M) *
              Circuit.matrix (embs.flatMap fun e' ↦ Circuit.mapWires e' M') := by
        clear ih ihL hembs hembs'
        induction embs with
        | nil => simp
        | cons e' embs'' ih2 =>
          rw [List.flatMap_cons, Circuit.matrix_append]
          have hd1 := he_disj e' List.mem_cons_self
          have hd2 := fun e'' he'' ↦ he_disj e'' (List.mem_cons_of_mem _ he'')
          have h1 := circuit_matrix_mapWires_comm e' e (fun i₁ i₂ h ↦ hd1 i₂ i₁ h.symm) M' M
          calc Circuit.matrix (embs''.flatMap fun e'' ↦ Circuit.mapWires e'' M') *
                Circuit.matrix (Circuit.mapWires e' M') * Circuit.matrix (Circuit.mapWires e M)
              = Circuit.matrix (embs''.flatMap fun e'' ↦ Circuit.mapWires e'' M') *
                  (Circuit.matrix (Circuit.mapWires e' M') *
                    Circuit.matrix (Circuit.mapWires e M)) := mul_assoc _ _ _
            _ = Circuit.matrix (embs''.flatMap fun e'' ↦ Circuit.mapWires e'' M') *
                  (Circuit.matrix (Circuit.mapWires e M) *
                    Circuit.matrix (Circuit.mapWires e' M')) := by rw [h1]
            _ = (Circuit.matrix (embs''.flatMap fun e'' ↦ Circuit.mapWires e'' M') *
                  Circuit.matrix (Circuit.mapWires e M)) *
                  Circuit.matrix (Circuit.mapWires e' M') := (mul_assoc _ _ _).symm
            _ = (Circuit.matrix (Circuit.mapWires e M) *
                  Circuit.matrix (embs''.flatMap fun e'' ↦ Circuit.mapWires e'' M')) *
                  Circuit.matrix (Circuit.mapWires e' M') := by rw [ih2 hd2]
            _ = Circuit.matrix (Circuit.mapWires e M) *
                  (Circuit.matrix (embs''.flatMap fun e'' ↦ Circuit.mapWires e'' M') *
                    Circuit.matrix (Circuit.mapWires e' M')) := mul_assoc _ _ _
      calc Circuit.matrix (Ls.flatMap fun L ↦ embs.flatMap fun e' ↦ Circuit.mapWires e' L.gates) *
            Circuit.matrix (Circuit.mapWires e (Ls.flatMap QuantumLayer.gates)) *
            (Circuit.matrix (embs.flatMap fun e' ↦ Circuit.mapWires e' Lyr.gates) *
              Circuit.matrix (Circuit.mapWires e Lyr.gates))
          = Circuit.matrix (Ls.flatMap fun L ↦ embs.flatMap fun e' ↦ Circuit.mapWires e' L.gates) *
              (Circuit.matrix (Circuit.mapWires e (Ls.flatMap QuantumLayer.gates)) *
                Circuit.matrix (embs.flatMap fun e' ↦ Circuit.mapWires e' Lyr.gates)) *
              Circuit.matrix (Circuit.mapWires e Lyr.gates) := by simp only [mul_assoc]
        _ = Circuit.matrix (Ls.flatMap fun L ↦ embs.flatMap fun e' ↦ Circuit.mapWires e' L.gates) *
              (Circuit.matrix (embs.flatMap fun e' ↦ Circuit.mapWires e' Lyr.gates) *
                Circuit.matrix (Circuit.mapWires e (Ls.flatMap QuantumLayer.gates))) *
              Circuit.matrix (Circuit.mapWires e Lyr.gates) := by rw [← hcomm_embs]
        _ = Circuit.matrix (Ls.flatMap fun L ↦ embs.flatMap fun e' ↦ Circuit.mapWires e' L.gates) *
              Circuit.matrix (embs.flatMap fun e' ↦ Circuit.mapWires e' Lyr.gates) *
              (Circuit.matrix (Circuit.mapWires e (Ls.flatMap QuantumLayer.gates)) *
                Circuit.matrix (Circuit.mapWires e Lyr.gates)) := by simp only [mul_assoc]

end Papers.arxiv_2510_07808
