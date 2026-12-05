module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory D. Kahanamoku-Meyer, John Blue,
   Thiago Bergamaschi, Craig Gidney, Isaac L. Chuang, "A log-depth in-place quantum Fourier
   transform that rarely needs ancillas", arXiv:2505.00701, https://arxiv.org/abs/2505.00701.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Quantum Circuits, Bit-Reversed QFT, and 2-Block Factorization

This module builds a layered quantum circuit abstraction (`LayeredCircuit`) directly on top of
`Cslib.Quantum.PlacedGate` and `Cslib.Quantum.Circuit` from `CslibFrontier`, tracking exact
parallel depth, gate count, maximum gate arity, and 1D nearest-neighbor / bounded-range locality.
It also defines the `n`-qubit bit-reversed QFT unitary `qftBitRev` (bridged directly to
`Cslib.Quantum.qft (2 ^ n)`), proves the exact product-state factorization (Eq. 4,
`eq:qft-product`) and the 2-block composition identity (Appendix A, line 701).

## Main definitions

* `Papers.arxiv_2505_00701.phaseGate`, `ctrlPhaseGate`, `swapGate`: elementary 1- and 2-qubit
  gates on `Cslib.Quantum.Gate`.
* `Papers.arxiv_2505_00701.IsParallelLayer`, `LayeredCircuit`: layered quantum circuits on
  `n` qubits with parallel depth, gate count, `ArityBounded`, and `LocalityRange`.
* `Papers.arxiv_2505_00701.bitsToNatBig`, `bitsToNatLittle`: big- and little-endian integer
  encodings of `n`-bit strings.
* `Papers.arxiv_2505_00701.qftBitRev`: exact `n`-qubit QFT unitary with big-endian input and
  little-endian output (matching Section 3 of `arXiv:2505.00701`).
* `Papers.arxiv_2505_00701.blockPhaseRot`: adjacent-block diagonal phase rotation
  `exp(2πi X_{i+1} Y_i / 2^{s₀ + s₁})`.

## Main results

* `Papers.arxiv_2505_00701.qftBitRev_apply_product`: product-state factorization
  (`eq:qft-product`).
* `Papers.arxiv_2505_00701.qftBitRev_add_eq`: 2-block composition identity (Appendix A).
-/

public section

namespace Papers.arxiv_2505_00701

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Elementary 1- and 2-Qubit Gates -/

section ElementaryGates

/-- Single-qubit diagonal phase gate `diag(1, exp(i θ))`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x : Fin 1 → Bool =>
      if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        split_ifs
        · rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
          have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero]
        · simp
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : y = z
      · subst h1; simp [Ne.symm hyx]
      · simp [h1]⟩

/-- Entries of `phaseGate θ`. -/
theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  by_cases hyx : y = x
  · subst hyx; simp [phaseGate]
  · simp [phaseGate, hyx]

/-- Two-qubit controlled phase gate `diag(1, 1, 1, exp(i θ))`. -/
noncomputable def ctrlPhaseGate (θ : ℝ) : Gate 2 :=
  ⟨Matrix.diagonal fun x : Fin 2 → Bool =>
      if x 0 && x 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        split_ifs
        · rw [Complex.star_def, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
          have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero]
        · simp
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : y = z
      · subst h1; simp [Ne.symm hyx]
      · simp [h1]⟩

/-- Entries of `ctrlPhaseGate θ`. -/
theorem ctrlPhaseGate_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (ctrlPhaseGate θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  by_cases hyx : y = x
  · subst hyx; simp [ctrlPhaseGate]
  · simp [ctrlPhaseGate, hyx]

/-- Two-qubit SWAP gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i => x i.rev) fun x => by
    funext i
    simp [Fin.rev_rev]

/-- Entries of `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = fun i => x i.rev then 1 else 0 := by
  unfold swapGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  rfl

/-- Single-wire embedding `Fin 1 ↪ Fin n`. -/
def wireSingle {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wireSingle_apply {n : ℕ} (a : Fin n) (i : Fin 1) :
    wireSingle a i = a := by
  rfl

/-- Two-wire embedding `Fin 2 ↪ Fin n` from distinct wires `a ≠ b`. -/
def wirePair {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wirePair_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    wirePair a b hab 0 = a := by
  rfl

@[simp] theorem wirePair_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    wirePair a b hab 1 = b := by
  rfl

/-- Three-wire embedding `Fin 3 ↪ Fin n` from pairwise distinct wires. -/
def wireTriple {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c, by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wireTriple_zero {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wireTriple a b c hab hac hbc 0 = a := by
  rfl

@[simp] theorem wireTriple_one {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wireTriple a b c hab hac hbc 1 = b := by
  rfl

@[simp] theorem wireTriple_two {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    wireTriple a b c hab hac hbc 2 = c := by
  rfl

/-- Placing a diagonal gate on `n` qubits yields a diagonal unitary matrix. -/
theorem place_phaseGate_apply {n : ℕ} (a : Fin n) (θ : ℝ) (y x : Fin n → Bool) :
    (place (wireSingle a) (phaseGate θ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x a then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  rw [place_apply, phaseGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i, wireSingle a i = j) → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y ∘ wireSingle a = x ∘ wireSingle a
      · exfalso
        apply hyx
        funext j
        by_cases hja : j = a
        · subst hja
          have h0 := congrFun h2 0
          simpa only [Function.comp_apply, wireSingle_apply] using h0
        · exact h1 j fun ⟨_, hi⟩ => hja hi.symm
      · exact ite_eq_right h2
    · exact ite_eq_right h1

/-- Placing `ctrlPhaseGate θ` on distinct wires `a ≠ b` yields a diagonal unitary matrix. -/
theorem place_ctrlPhaseGate_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (θ : ℝ)
    (y x : Fin n → Bool) :
    (place (wirePair a b hab) (ctrlPhaseGate θ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (if x a && x b then Complex.exp (Complex.I * (θ : ℂ)) else 1) else 0 := by
  rw [place_apply, ctrlPhaseGate_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp only [hyx, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i, wirePair a b hab i = j) → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y ∘ wirePair a b hab = x ∘ wirePair a b hab
      · exfalso
        apply hyx
        funext j
        by_cases hja : j = a
        · subst hja
          have h0 := congrFun h2 0
          simpa only [Function.comp_apply, wirePair_zero] using h0
        · by_cases hjb : j = b
          · subst hjb
            have h0 := congrFun h2 1
            simpa only [Function.comp_apply, wirePair_one] using h0
          · refine h1 j fun ⟨i, hi⟩ => ?_
            fin_cases i
            · exact hja hi.symm
            · exact hjb hi.symm
      · exact ite_eq_right h2
    · exact ite_eq_right h1

/-- Placing `Gate.hadamard` on wire `a`. -/
theorem place_hadamard_apply {n : ℕ} (a : Fin n) (y x : Fin n → Bool) :
    (place (wireSingle a) Gate.hadamard : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if ∀ j, j ≠ a → y j = x j then
        (if y a && x a then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ)
      else 0 := by
  rw [place_apply, Gate.hadamard_apply]
  simp only [Function.comp_apply, wireSingle_apply]
  have hiff : (∀ j, (¬∃ _ : Fin 1, a = j) → y j = x j) ↔
      (∀ j, j ≠ a → y j = x j) := by
    constructor
    · intro h j hja
      exact h j fun ⟨_, hi⟩ => hja hi.symm
    · intro h j hj
      exact h j fun hja => hj ⟨0, hja.symm⟩
  by_cases h : ∀ j, j ≠ a → y j = x j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- Placing `swapGate` on distinct wires `a ≠ b` swaps bits `a` and `b`. -/
theorem place_swapGate_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (y x : Fin n → Bool) :
    (place (wirePair a b hab) swapGate : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x ∘ Equiv.swap a b then 1 else 0 := by
  rw [place_apply, swapGate_apply]
  by_cases hy : y = x ∘ Equiv.swap a b
  · subst hy
    have h1 : ∀ j, (¬∃ i : Fin 2, wirePair a b hab i = j) →
        (x ∘ Equiv.swap a b) j = x j := by
      intro j hj
      have hja : j ≠ a := fun h => hj ⟨0, h.symm⟩
      have hjb : j ≠ b := fun h => hj ⟨1, h.symm⟩
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
    have h2 : (x ∘ Equiv.swap a b) ∘ wirePair a b hab =
        fun i : Fin 2 => (x ∘ wirePair a b hab) i.rev := by
      funext i
      fin_cases i
      · simp [Fin.rev]
      · simp [Fin.rev]
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, wirePair a b hab i = j) → y j = x j
    · rw [ite_eq_left h1]
      by_cases h2 : y ∘ wirePair a b hab = fun i : Fin 2 => (x ∘ wirePair a b hab) i.rev
      · exfalso
        apply hy
        funext j
        by_cases hja : j = a
        · subst hja
          have h0 := congrFun h2 0
          simpa [Fin.rev] using h0
        · by_cases hjb : j = b
          · subst hjb
            have h0 := congrFun h2 1
            simpa [Fin.rev] using h0
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hja hjb]
            refine h1 j fun ⟨i, hi⟩ => ?_
            fin_cases i
            · exact hja hi.symm
            · exact hjb hi.symm
      · exact ite_eq_right h2
    · exact ite_eq_right h1

end ElementaryGates

/-! ### Disjoint-Wire Commutation and Layered Quantum Circuits -/

section LayeredCircuits

/-- Two placed gates on `n` qubits are wire-disjoint. -/
@[expose] def GatesDisjoint {n : ℕ} (g₁ g₂ : PlacedGate n) : Prop :=
  ∀ i j, g₁.wires i ≠ g₂.wires j

/-- Two unitaries placed on disjoint wire sets commute. -/
theorem place_comm_of_disjoint {n k₁ k₂ : ℕ} (A : Fin k₁ ↪ Fin n) (B : Fin k₂ ↪ Fin n)
    (hAB : ∀ i j, A i ≠ B j) (U : Gate k₁) (V : Gate k₂) :
    place A U * place B V = place B V * place A U := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hoff : ∀ j : Fin n, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j
  · classical
    let z₁ : Fin n → Bool := fun j => if ∃ i, A i = j then x j else y j
    let z₂ : Fin n → Bool := fun j => if ∃ i, B i = j then x j else y j
    have hz₁_B : ∀ j, (¬∃ i, B i = j) → z₁ j = x j := fun j hj => by
      dsimp only [z₁]
      split_ifs with hA
      · rfl
      · exact hoff j hA hj
    have hz₁_A : ∀ j, (¬∃ i, A i = j) → y j = z₁ j := fun j hj => by
      dsimp only [z₁]; simp [hj]
    have hz₂_A : ∀ j, (¬∃ i, A i = j) → z₂ j = x j := fun j hj => by
      dsimp only [z₂]
      split_ifs with hB
      · rfl
      · exact hoff j hj hB
    have hz₂_B : ∀ j, (¬∃ i, B i = j) → y j = z₂ j := fun j hj => by
      dsimp only [z₂]; simp [hj]
    have hL : ∑ z : Fin n → Bool, (place A U : Matrix _ _ ℂ) y z * (place B V : Matrix _ _ ℂ) z x =
        (U : Matrix _ _ ℂ) (y ∘ A) (x ∘ A) * (V : Matrix _ _ ℂ) (y ∘ B) (x ∘ B) := by
      rw [Finset.sum_eq_single z₁]
      · rw [place_apply, place_apply, ite_eq_left hz₁_A, ite_eq_left hz₁_B]
        have hcompA : z₁ ∘ A = x ∘ A := by
          funext i; dsimp only [Function.comp_apply, z₁]; exact ite_eq_left ⟨i, rfl⟩
        have hcompB : z₁ ∘ B = y ∘ B := by
          funext j; dsimp only [Function.comp_apply, z₁]
          exact ite_eq_right fun ⟨i, hi⟩ => hAB i j hi
        rw [hcompA, hcompB]
      · intro z _ hz
        rw [place_apply, place_apply]
        split_ifs with h1 h2
        · exfalso
          apply hz
          funext j
          dsimp only [z₁]
          split_ifs with hA
          · obtain ⟨i, rfl⟩ := hA
            exact h2 (A i) fun ⟨j', hj'⟩ => hAB i j' hj'.symm
          · exact (h1 j hA).symm
        all_goals simp
      · intro h; exact absurd (Finset.mem_univ z₁) h
    have hR : ∑ z : Fin n → Bool, (place B V : Matrix _ _ ℂ) y z * (place A U : Matrix _ _ ℂ) z x =
        (V : Matrix _ _ ℂ) (y ∘ B) (x ∘ B) * (U : Matrix _ _ ℂ) (y ∘ A) (x ∘ A) := by
      rw [Finset.sum_eq_single z₂]
      · rw [place_apply, place_apply, ite_eq_left hz₂_B, ite_eq_left hz₂_A]
        have hcompB : z₂ ∘ B = x ∘ B := by
          funext j; dsimp only [Function.comp_apply, z₂]; exact ite_eq_left ⟨j, rfl⟩
        have hcompA : z₂ ∘ A = y ∘ A := by
          funext i; dsimp only [Function.comp_apply, z₂]
          exact ite_eq_right fun ⟨j, hj⟩ => hAB i j hj.symm
        rw [hcompA, hcompB]
      · intro z _ hz
        rw [place_apply, place_apply]
        split_ifs with h1 h2
        · exfalso
          apply hz
          funext j
          dsimp only [z₂]
          split_ifs with hB
          · obtain ⟨i, rfl⟩ := hB
            exact h2 (B i) fun ⟨j', hj'⟩ => hAB j' i hj'
          · exact (h1 j hB).symm
        all_goals simp
      · intro h; exact absurd (Finset.mem_univ z₂) h
    change ∑ z : Fin n → Bool, (place A U : Matrix _ _ ℂ) y z * (place B V : Matrix _ _ ℂ) z x =
      ∑ z : Fin n → Bool, (place B V : Matrix _ _ ℂ) y z * (place A U : Matrix _ _ ℂ) z x
    rw [hL, hR, mul_comm]
  · push Not at hoff
    obtain ⟨j₀, hjA, hjB, hne⟩ := hoff
    have hL : ∑ z : Fin n → Bool,
        (place A U : Matrix _ _ ℂ) y z * (place B V : Matrix _ _ ℂ) z x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [place_apply, place_apply]
      split_ifs with h1 h2
      · exfalso
        exact hne ((h1 j₀ fun ⟨i, hi⟩ => hjA i hi).trans (h2 j₀ fun ⟨i, hi⟩ => hjB i hi))
      all_goals simp
    have hR : ∑ z : Fin n → Bool,
        (place B V : Matrix _ _ ℂ) y z * (place A U : Matrix _ _ ℂ) z x = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [place_apply, place_apply]
      split_ifs with h1 h2
      · exfalso
        exact hne ((h1 j₀ fun ⟨i, hi⟩ => hjB i hi).trans (h2 j₀ fun ⟨i, hi⟩ => hjA i hi))
      all_goals simp
    change ∑ z : Fin n → Bool, (place A U : Matrix _ _ ℂ) y z * (place B V : Matrix _ _ ℂ) z x =
      ∑ z : Fin n → Bool, (place B V : Matrix _ _ ℂ) y z * (place A U : Matrix _ _ ℂ) z x
    rw [hL, hR]

/-- A list of placed gates forms a valid parallel layer if all gates act on pairwise disjoint
wires. -/
@[expose] def IsParallelLayer {n : ℕ} (L : List (PlacedGate n)) : Prop :=
  L.Pairwise GatesDisjoint

/-- Characterization of `IsParallelLayer` via pairwise gate disjointness. -/
theorem isParallelLayer_iff {n : ℕ} {L : List (PlacedGate n)} :
    IsParallelLayer L ↔ L.Pairwise GatesDisjoint := by rfl

/-- A **layered quantum circuit** on `n` qubits: a sequence of parallel gate layers whose
flattened list is a `Cslib.Quantum.Circuit n`. -/
structure LayeredCircuit (n : ℕ) where
  /-- The sequence of parallel layers, executed first to last. -/
  layers : List (List (PlacedGate n))
  /-- Every layer consists of gates on pairwise disjoint wires. -/
  valid : ∀ L ∈ layers, IsParallelLayer L

namespace LayeredCircuit

variable {n : ℕ}

/-- The parallel depth (number of layers) of a layered circuit. -/
@[expose] def depth (C : LayeredCircuit n) : ℕ :=
  C.layers.length

/-- Depth equals the number of layers. -/
theorem depth_eq_length (C : LayeredCircuit n) : C.depth = C.layers.length := by rfl

/-- Flatten a layered circuit into a `Cslib.Quantum.Circuit n`. -/
@[expose] def toCircuit (C : LayeredCircuit n) : Circuit n :=
  C.layers.flatten

/-- Flattened circuit equals `C.layers.flatten`. -/
theorem toCircuit_eq_flatten (C : LayeredCircuit n) : C.toCircuit = C.layers.flatten := by rfl

/-- Total number of elementary gates in a layered circuit. -/
@[expose] def gateCount (C : LayeredCircuit n) : ℕ :=
  C.toCircuit.length

/-- Gate count equals the length of the flattened circuit. -/
theorem gateCount_eq_length (C : LayeredCircuit n) : C.gateCount = C.toCircuit.length := by rfl

/-- The unitary matrix implemented by a layered circuit. -/
@[expose] noncomputable def matrix (C : LayeredCircuit n) : unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- Unitary matrix equals `Circuit.matrix C.toCircuit`. -/
theorem matrix_eq_toCircuit (C : LayeredCircuit n) : C.matrix = Circuit.matrix C.toCircuit := by rfl

/-- The linear isometric action of a layered circuit on `n`-qubit states. -/
@[expose] noncomputable def eval (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval C.toCircuit

/-- Every gate in `C` has arity at most `k`. -/
@[expose] def ArityBounded (k : ℕ) (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L, g.arity ≤ k

/-- Every gate in `C` acts only on wires within 1D distance `r` of one another. -/
@[expose] def LocalityRange (r : ℕ) (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C.layers, ∀ g ∈ L, ∀ i j : Fin g.arity,
    Int.natAbs ((g.wires i : ℤ) - (g.wires j : ℤ)) ≤ r

/-- Two layered circuits act on disjoint sets of wires. -/
@[expose] def WiresDisjoint (C₁ C₂ : LayeredCircuit n) : Prop :=
  ∀ L₁ ∈ C₁.layers, ∀ g₁ ∈ L₁, ∀ L₂ ∈ C₂.layers, ∀ g₂ ∈ L₂, GatesDisjoint g₁ g₂

/-- Empty circuit (depth 0, 0 gates, identity unitary). -/
def empty : LayeredCircuit n :=
  ⟨[], by simp⟩

@[simp] theorem depth_empty : (empty : LayeredCircuit n).depth = 0 := by rfl

@[simp] theorem gateCount_empty : (empty : LayeredCircuit n).gateCount = 0 := by rfl

@[simp] theorem matrix_empty : (empty : LayeredCircuit n).matrix = 1 := by rfl

theorem arityBounded_empty (k : ℕ) : (empty : LayeredCircuit n).ArityBounded k := by
  intro L hL; simp [empty] at hL

theorem localityRange_empty (r : ℕ) : (empty : LayeredCircuit n).LocalityRange r := by
  intro L hL; simp [empty] at hL

/-- Single-layer circuit from a verified parallel layer. -/
def singleLayer (L : List (PlacedGate n)) (hL : IsParallelLayer L) : LayeredCircuit n :=
  ⟨[L], by intro M hM; simp only [List.mem_singleton] at hM; rwa [hM]⟩

@[simp] theorem depth_singleLayer (L : List (PlacedGate n)) (hL : IsParallelLayer L) :
    (singleLayer L hL).depth = 1 := by rfl

@[simp] theorem gateCount_singleLayer (L : List (PlacedGate n)) (hL : IsParallelLayer L) :
    (singleLayer L hL).gateCount = L.length := by simp [singleLayer, gateCount, toCircuit]

/-- Single-gate circuit (depth 1, 1 gate). -/
def singleGate (g : PlacedGate n) : LayeredCircuit n :=
    singleLayer [g] (List.pairwise_singleton _ _)

@[simp] theorem depth_singleGate (g : PlacedGate n) : (singleGate g).depth = 1 := by rfl

@[simp] theorem gateCount_singleGate (g : PlacedGate n) : (singleGate g).gateCount = 1 := by
  simp [singleGate, singleLayer, gateCount, toCircuit]

@[simp] theorem matrix_singleGate (g : PlacedGate n) : (singleGate g).matrix = g.matrix := by
  simp [singleGate, singleLayer, matrix, toCircuit]

/-- Sequential composition of two layered circuits (`C₁` first, then `C₂`). -/
def append (C₁ C₂ : LayeredCircuit n) : LayeredCircuit n :=
  ⟨C₁.layers ++ C₂.layers, fun L hL =>
    (List.mem_append.mp hL).elim (C₁.valid L) (C₂.valid L)⟩

@[simp] theorem depth_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).depth = C₁.depth + C₂.depth := List.length_append

@[simp] theorem toCircuit_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).toCircuit = C₁.toCircuit ++ C₂.toCircuit := List.flatten_append

@[simp] theorem gateCount_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).gateCount = C₁.gateCount + C₂.gateCount := by simp [gateCount]

@[simp] theorem matrix_append (C₁ C₂ : LayeredCircuit n) :
    (C₁.append C₂).matrix = C₂.matrix * C₁.matrix := by simp [matrix]

theorem arityBounded_append {k : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h₁ : C₁.ArityBounded k) (h₂ : C₂.ArityBounded k) : (C₁.append C₂).ArityBounded k :=
  fun L hL => (List.mem_append.mp hL).elim (h₁ L) (h₂ L)

theorem localityRange_append {r : ℕ} {C₁ C₂ : LayeredCircuit n}
    (h₁ : C₁.LocalityRange r) (h₂ : C₂.LocalityRange r) : (C₁.append C₂).LocalityRange r :=
  fun L hL => (List.mem_append.mp hL).elim (h₁ L) (h₂ L)

/-- Sequential concatenation of a list of layered circuits. -/
def concat : List (LayeredCircuit n) → LayeredCircuit n
  | [] => empty
  | C :: Cs => C.append (concat Cs)

@[simp] theorem depth_concat : ∀ Cs : List (LayeredCircuit n),
    (concat Cs).depth = (Cs.map depth).sum
  | [] => rfl
  | C :: Cs => by simp [concat, depth_concat Cs]

@[simp] theorem gateCount_concat : ∀ Cs : List (LayeredCircuit n),
    (concat Cs).gateCount = (Cs.map gateCount).sum
  | [] => rfl
  | C :: Cs => by simp [concat, gateCount_concat Cs]

@[simp] theorem matrix_concat : ∀ Cs : List (LayeredCircuit n),
    (concat Cs).matrix = (Cs.map matrix).reverse.prod
  | [] => rfl
  | C :: Cs => by simp [concat, matrix_concat Cs]

theorem arityBounded_concat {k : ℕ} {Cs : List (LayeredCircuit n)}
    (h : ∀ C ∈ Cs, C.ArityBounded k) : (concat Cs).ArityBounded k := by
  induction Cs with
  | nil => exact arityBounded_empty k
  | cons C Cs ih =>
    exact arityBounded_append (h C List.mem_cons_self)
      (ih fun D hD => h D (List.mem_cons_of_mem C hD))

theorem localityRange_concat {r : ℕ} {Cs : List (LayeredCircuit n)}
    (h : ∀ C ∈ Cs, C.LocalityRange r) : (concat Cs).LocalityRange r := by
  induction Cs with
  | nil => exact localityRange_empty r
  | cons C Cs ih =>
    exact localityRange_append (h C List.mem_cons_self)
      (ih fun D hD => h D (List.mem_cons_of_mem C hD))

/-- Invert a single placed gate. -/
noncomputable def invertGate (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

@[simp] theorem matrix_invertGate (g : PlacedGate n) :
    (invertGate g).matrix = g.matrix⁻¹ := by
  simp only [invertGate, PlacedGate.matrix]
  have hmul : place g.wires g.gate⁻¹ * place g.wires g.gate = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  exact (inv_eq_of_mul_eq_one_left hmul).symm

/-- Invert a layered circuit by reversing layers and inverting each gate. -/
noncomputable def inv (C : LayeredCircuit n) : LayeredCircuit n :=
  ⟨(C.layers.map (fun L => (L.map invertGate).reverse)).reverse, by
    intro L hL
    rw [List.mem_reverse, List.mem_map] at hL
    obtain ⟨M, hM, rfl⟩ := hL
    have hMval := C.valid M hM
    rw [IsParallelLayer, List.pairwise_reverse, List.pairwise_map]
    refine hMval.imp ?_
    intro g₁ g₂ hdisj i j
    exact (hdisj j i).symm⟩

@[simp] theorem depth_inv (C : LayeredCircuit n) : C.inv.depth = C.depth := by
  simp [inv, depth]

private theorem circuit_matrix_reverse_map_invert (C : Circuit n) :
    Circuit.matrix (C.map invertGate).reverse = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp
  | cons g C ih =>
    simp [List.reverse_cons, Circuit.matrix_append, ih, _root_.mul_inv_rev]

private theorem toCircuit_inv_eq (C : LayeredCircuit n) :
    C.inv.toCircuit = (C.toCircuit.map invertGate).reverse := by
  change (C.layers.map (fun L => (L.map invertGate).reverse)).reverse.flatten =
    (C.layers.flatten.map invertGate).reverse
  induction C.layers with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.map_append, List.reverse_append]
    rw [ih]

@[simp] theorem matrix_inv (C : LayeredCircuit n) : C.inv.matrix = C.matrix⁻¹ := by
  rw [matrix, toCircuit_inv_eq, circuit_matrix_reverse_map_invert, matrix]

@[simp] theorem gateCount_inv (C : LayeredCircuit n) : C.inv.gateCount = C.gateCount := by
  simp [gateCount, toCircuit_inv_eq]

theorem arityBounded_inv {k : ℕ} {C : LayeredCircuit n} (h : C.ArityBounded k) :
    C.inv.ArityBounded k := by
  intro L hL g hg
  simp only [inv, List.mem_reverse, List.mem_map] at hL
  obtain ⟨M, hM, rfl⟩ := hL
  rw [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact h M hM g₀ hg₀

theorem localityRange_inv {r : ℕ} {C : LayeredCircuit n} (h : C.LocalityRange r) :
    C.inv.LocalityRange r := by
  intro L hL g hg i j
  simp only [inv, List.mem_reverse, List.mem_map] at hL
  obtain ⟨M, hM, rfl⟩ := hL
  rw [List.mem_reverse, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact h M hM g₀ hg₀ i j

/-- Embed a layered circuit on `m` qubits into `n` qubits along an injective wire map `e`. -/
def mapWires {m : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit m) : LayeredCircuit n :=
  ⟨C.layers.map (List.map (PlacedGate.mapWires e)), by
    intro L hL
    rw [List.mem_map] at hL
    obtain ⟨M, hM, rfl⟩ := hL
    rw [IsParallelLayer, List.pairwise_map]
    refine (C.valid M hM).imp ?_
    intro g₁ g₂ hdisj i j
    simp only [PlacedGate.mapWires]
    exact fun h => hdisj i j (e.injective h)⟩

@[simp] theorem depth_mapWires {m : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).depth = C.depth := by
  simp [mapWires, depth]

@[simp] theorem toCircuit_mapWires {m : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).toCircuit = Circuit.mapWires e C.toCircuit := by
  change (C.layers.map (List.map (PlacedGate.mapWires e))).flatten =
    C.layers.flatten.map (PlacedGate.mapWires e)
  induction C.layers with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

@[simp] theorem gateCount_mapWires {m : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).gateCount = C.gateCount := by
  rw [gateCount, toCircuit_mapWires, Circuit.mapWires, List.length_map, gateCount]

@[simp] theorem matrix_mapWires {m : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit m) :
    (C.mapWires e).matrix = place e C.matrix := by
  apply Subtype.ext
  ext y x
  rw [matrix, toCircuit_mapWires, Circuit.matrix_mapWires, place_apply, matrix]
  have hiff : AgreeOff e y x ↔ ∀ j, (¬∃ i, e i = j) → y j = x j := by
    simp [AgreeOff]
  by_cases h : ∀ j, (¬∃ i, e i = j) → y j = x j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem arityBounded_mapWires {m k : ℕ} (e : Fin m ↪ Fin n) {C : LayeredCircuit m}
    (h : C.ArityBounded k) : (C.mapWires e).ArityBounded k := by
  intro L hL g hg
  rw [mapWires, List.mem_map] at hL
  obtain ⟨M, hM, rfl⟩ := hL
  rw [List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact h M hM g₀ hg₀

theorem localityRange_mapWires_blockEmb {m o r : ℕ} (ho : o + m ≤ n) {C : LayeredCircuit m}
    (h : C.LocalityRange r) : (C.mapWires (blockEmb o ho)).LocalityRange r := by
  intro L hL g hg i j
  rw [mapWires, List.mem_map] at hL
  obtain ⟨M, hM, rfl⟩ := hL
  rw [List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have hw : ∀ k : Fin g₀.arity,
      (((g₀.mapWires (blockEmb o ho)).wires k : Fin n) : ℕ) = (g₀.wires k : ℕ) + o := fun k => by
    change (blockEmb o ho (g₀.wires k) : ℕ) = (g₀.wires k : ℕ) + o
    exact blockEmb_apply_val o ho (g₀.wires k)
  have h1 : (((g₀.mapWires (blockEmb o ho)).wires i : Fin n) : ℤ) -
      (((g₀.mapWires (blockEmb o ho)).wires j : Fin n) : ℤ) =
      ((g₀.wires i : Fin m) : ℤ) - ((g₀.wires j : Fin m) : ℤ) := by
    rw [hw i, hw j]
    push_cast
    ring
  rw [h1]
  exact h M hM g₀ hg₀ i j

/-- Zip two lists of layers by concatenating corresponding layers (padding the shorter with
empty layers). -/
private def zipLayers :
    List (List (PlacedGate n)) → List (List (PlacedGate n)) → List (List (PlacedGate n))
  | [], Ls₂ => Ls₂
  | Ls₁, [] => Ls₁
  | L₁ :: Ls₁, L₂ :: Ls₂ => (L₁ ++ L₂) :: zipLayers Ls₁ Ls₂

private theorem length_zipLayers (Ls₁ Ls₂ : List (List (PlacedGate n))) :
    (zipLayers Ls₁ Ls₂).length = max Ls₁.length Ls₂.length := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ => simp [zipLayers, ih, Nat.succ_max_succ]

private theorem length_flatten_zipLayers (Ls₁ Ls₂ : List (List (PlacedGate n))) :
    (zipLayers Ls₁ Ls₂).flatten.length = Ls₁.flatten.length + Ls₂.flatten.length := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.flatten_cons, List.length_append, ih]
      omega

private theorem mem_zipLayers {Ls₁ Ls₂ : List (List (PlacedGate n))}
    {L : List (PlacedGate n)} (hL : L ∈ zipLayers Ls₁ Ls₂) :
    L ∈ Ls₁ ∨ L ∈ Ls₂ ∨ ∃ L₁ ∈ Ls₁, ∃ L₂ ∈ Ls₂, L = L₁ ++ L₂ := by
  induction Ls₁ generalizing Ls₂ with
  | nil => exact Or.inr (Or.inl hL)
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => exact Or.inl hL
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.mem_cons] at hL
      rcases hL with rfl | htail
      · exact Or.inr (Or.inr ⟨L₁, List.mem_cons_self, L₂, List.mem_cons_self, rfl⟩)
      · rcases ih htail with h | h | ⟨A, hA, B, hB, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem L₁ h)
        · exact Or.inr (Or.inl (List.mem_cons_of_mem L₂ h))
        · exact Or.inr (Or.inr
            ⟨A, List.mem_cons_of_mem L₁ hA, B, List.mem_cons_of_mem L₂ hB, rfl⟩)

private theorem circuit_matrix_comm_of_disjoint {C₁ C₂ : Circuit n}
    (h : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, GatesDisjoint g₁ g₂) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  induction C₁ with
  | nil => simp
  | cons g₁ C₁ ih =>
    have h1 : ∀ g₂ ∈ C₂, GatesDisjoint g₁ g₂ := fun g₂ hg₂ => h g₁ List.mem_cons_self g₂ hg₂
    have h2 : ∀ g ∈ C₁, ∀ g₂ ∈ C₂, GatesDisjoint g g₂ :=
      fun g hg g₂ hg₂ => h g (List.mem_cons_of_mem g₁ hg) g₂ hg₂
    have hg₁ : g₁.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g₁.matrix := by
      clear ih h h2
      induction C₂ with
      | nil => simp
      | cons g₂ C₂ ih₂ =>
        have hstep : g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix :=
          place_comm_of_disjoint g₁.wires g₂.wires (h1 g₂ List.mem_cons_self) g₁.gate g₂.gate
        have htail := ih₂ fun g hg => h1 g (List.mem_cons_of_mem g₂ hg)
        simp only [Circuit.matrix_cons]
        calc g₁.matrix * (Circuit.matrix C₂ * g₂.matrix)
            = (g₁.matrix * Circuit.matrix C₂) * g₂.matrix := by rw [mul_assoc]
          _ = (Circuit.matrix C₂ * g₁.matrix) * g₂.matrix := by rw [htail]
          _ = Circuit.matrix C₂ * (g₁.matrix * g₂.matrix) := by rw [mul_assoc]
          _ = Circuit.matrix C₂ * (g₂.matrix * g₁.matrix) := by rw [hstep]
          _ = (Circuit.matrix C₂ * g₂.matrix) * g₁.matrix := by rw [mul_assoc]
    simp only [Circuit.matrix_cons]
    calc (Circuit.matrix C₁ * g₁.matrix) * Circuit.matrix C₂
        = Circuit.matrix C₁ * (g₁.matrix * Circuit.matrix C₂) := by rw [mul_assoc]
      _ = Circuit.matrix C₁ * (Circuit.matrix C₂ * g₁.matrix) := by rw [hg₁]
      _ = (Circuit.matrix C₁ * Circuit.matrix C₂) * g₁.matrix := by rw [mul_assoc]
      _ = (Circuit.matrix C₂ * Circuit.matrix C₁) * g₁.matrix := by rw [ih h2]
      _ = Circuit.matrix C₂ * (Circuit.matrix C₁ * g₁.matrix) := by rw [mul_assoc]

private theorem matrix_flatten_zipLayers {Ls₁ Ls₂ : List (List (PlacedGate n))}
    (hdisj : ∀ L₁ ∈ Ls₁, ∀ g₁ ∈ L₁, ∀ L₂ ∈ Ls₂, ∀ g₂ ∈ L₂, GatesDisjoint g₁ g₂) :
    Circuit.matrix (zipLayers Ls₁ Ls₂).flatten =
      Circuit.matrix Ls₂.flatten * Circuit.matrix Ls₁.flatten := by
  induction Ls₁ generalizing Ls₂ with
  | nil => simp [zipLayers]
  | cons L₁ Ls₁ ih =>
    cases Ls₂ with
    | nil => simp [zipLayers]
    | cons L₂ Ls₂ =>
      simp only [zipLayers, List.flatten_cons, Circuit.matrix_append]
      rw [ih (fun A hA g₁ hg₁ B hB g₂ hg₂ =>
        hdisj A (List.mem_cons_of_mem L₁ hA) g₁ hg₁ B (List.mem_cons_of_mem L₂ hB) g₂ hg₂)]
      have hcomm : Circuit.matrix Ls₁.flatten * Circuit.matrix L₂ =
          Circuit.matrix L₂ * Circuit.matrix Ls₁.flatten := by
        refine circuit_matrix_comm_of_disjoint ?_
        intro g₁ hg₁ g₂ hg₂
        rw [List.mem_flatten] at hg₁
        obtain ⟨A, hA, hgA⟩ := hg₁
        exact hdisj A (List.mem_cons_of_mem L₁ hA) g₁ hgA L₂ List.mem_cons_self g₂ hg₂
      calc (Circuit.matrix Ls₂.flatten * Circuit.matrix Ls₁.flatten) *
            (Circuit.matrix L₂ * Circuit.matrix L₁)
          = Circuit.matrix Ls₂.flatten * (Circuit.matrix Ls₁.flatten * Circuit.matrix L₂) *
            Circuit.matrix L₁ := by simp [mul_assoc]
        _ = Circuit.matrix Ls₂.flatten * (Circuit.matrix L₂ * Circuit.matrix Ls₁.flatten) *
            Circuit.matrix L₁ := by rw [hcomm]
        _ = (Circuit.matrix Ls₂.flatten * Circuit.matrix L₂) *
            (Circuit.matrix Ls₁.flatten * Circuit.matrix L₁) := by simp [mul_assoc]

/-- Parallel composition of two wire-disjoint layered circuits, running their layers
simultaneously. -/
def parallelComp (C₁ C₂ : LayeredCircuit n) (hdisj : WiresDisjoint C₁ C₂) :
    LayeredCircuit n :=
  ⟨zipLayers C₁.layers C₂.layers, by
    intro L hL
    rcases mem_zipLayers hL with h | h | ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    · exact C₁.valid L h
    · exact C₂.valid L h
    · rw [IsParallelLayer, List.pairwise_append]
      exact ⟨C₁.valid L₁ hL₁, C₂.valid L₂ hL₂,
        fun g₁ hg₁ g₂ hg₂ => hdisj L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂⟩⟩

@[simp] theorem depth_parallelComp (C₁ C₂ : LayeredCircuit n) (hdisj : WiresDisjoint C₁ C₂) :
    (parallelComp C₁ C₂ hdisj).depth = max C₁.depth C₂.depth :=
  length_zipLayers C₁.layers C₂.layers

@[simp] theorem gateCount_parallelComp (C₁ C₂ : LayeredCircuit n) (hdisj : WiresDisjoint C₁ C₂) :
    (parallelComp C₁ C₂ hdisj).gateCount = C₁.gateCount + C₂.gateCount :=
  length_flatten_zipLayers C₁.layers C₂.layers

@[simp] theorem matrix_parallelComp (C₁ C₂ : LayeredCircuit n) (hdisj : WiresDisjoint C₁ C₂) :
    (parallelComp C₁ C₂ hdisj).matrix = C₂.matrix * C₁.matrix :=
  matrix_flatten_zipLayers hdisj

theorem arityBounded_parallelComp {k : ℕ} {C₁ C₂ : LayeredCircuit n} (hdisj : WiresDisjoint C₁ C₂)
    (h₁ : C₁.ArityBounded k) (h₂ : C₂.ArityBounded k) :
    (parallelComp C₁ C₂ hdisj).ArityBounded k := by
  intro L hL g hg
  rcases mem_zipLayers hL with h | h | ⟨L₁, hL₁, L₂, hL₂, rfl⟩
  · exact h₁ L h g hg
  · exact h₂ L h g hg
  · rcases List.mem_append.mp hg with hg₁ | hg₂
    · exact h₁ L₁ hL₁ g hg₁
    · exact h₂ L₂ hL₂ g hg₂

theorem localityRange_parallelComp {r : ℕ} {C₁ C₂ : LayeredCircuit n} (hdisj : WiresDisjoint C₁ C₂)
    (h₁ : C₁.LocalityRange r) (h₂ : C₂.LocalityRange r) :
    (parallelComp C₁ C₂ hdisj).LocalityRange r := by
  intro L hL g hg i j
  rcases mem_zipLayers hL with h | h | ⟨L₁, hL₁, L₂, hL₂, rfl⟩
  · exact h₁ L h g hg i j
  · exact h₂ L h g hg i j
  · rcases List.mem_append.mp hg with hg₁ | hg₂
    · exact h₁ L₁ hL₁ g hg₁ i j
    · exact h₂ L₂ hL₂ g hg₂ i j

/-- Zip the layer lists of a list of layered circuits without carrying proof dependencies. -/
private def zipLayersList : List (LayeredCircuit n) → List (List (PlacedGate n))
  | [] => []
  | C :: Cs => zipLayers C.layers (zipLayersList Cs)

private theorem mem_gate_zipLayersList {Cs : List (LayeredCircuit n)}
    {L : List (PlacedGate n)} {g : PlacedGate n} (hL : L ∈ zipLayersList Cs) (hg : g ∈ L) :
    ∃ C ∈ Cs, ∃ M ∈ C.layers, g ∈ M := by
  induction Cs generalizing L with
  | nil => simp [zipLayersList] at hL
  | cons C Cs ih =>
    simp only [zipLayersList] at hL
    rcases mem_zipLayers hL with h1 | h2 | ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    · exact ⟨C, List.mem_cons_self, L, h1, hg⟩
    · obtain ⟨D, hD, M, hM, hgM⟩ := ih h2 hg
      exact ⟨D, List.mem_cons_of_mem C hD, M, hM, hgM⟩
    · rcases List.mem_append.mp hg with hg₁ | hg₂
      · exact ⟨C, List.mem_cons_self, L₁, hL₁, hg₁⟩
      · obtain ⟨D, hD, M, hM, hgM⟩ := ih hL₂ hg₂
        exact ⟨D, List.mem_cons_of_mem C hD, M, hM, hgM⟩

private theorem zipLayersList_valid {Cs : List (LayeredCircuit n)}
    (h : Cs.Pairwise WiresDisjoint) :
    ∀ L ∈ zipLayersList Cs, IsParallelLayer L := by
  induction Cs with
  | nil => intro L hL; simp [zipLayersList] at hL
  | cons C Cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    intro L hL
    simp only [zipLayersList] at hL
    rcases mem_zipLayers hL with h1 | h2 | ⟨L₁, hL₁, L₂, hL₂, rfl⟩
    · exact C.valid L h1
    · exact ih htail L h2
    · rw [IsParallelLayer, List.pairwise_append]
      refine ⟨C.valid L₁ hL₁, ih htail L₂ hL₂, fun g₁ hg₁ g₂ hg₂ => ?_⟩
      obtain ⟨D, hD, M, hM, hgM⟩ := mem_gate_zipLayersList hL₂ hg₂
      exact hhead D hD L₁ hL₁ g₁ hg₁ M hM g₂ hgM

/-- Parallel composition of a list of pairwise wire-disjoint layered circuits. -/
def parallelList (Cs : List (LayeredCircuit n)) (h : Cs.Pairwise WiresDisjoint) :
    LayeredCircuit n :=
  ⟨zipLayersList Cs, zipLayersList_valid h⟩

theorem depth_parallelList_le (Cs : List (LayeredCircuit n)) (h : Cs.Pairwise WiresDisjoint)
    {d : ℕ} (hd : ∀ C ∈ Cs, C.depth ≤ d) :
    (parallelList Cs h).depth ≤ d := by
  unfold parallelList depth
  dsimp only
  clear h
  induction Cs with
  | nil => simp [zipLayersList]
  | cons C Cs ih =>
    simp only [zipLayersList, length_zipLayers, max_le_iff]
    exact ⟨hd C List.mem_cons_self, ih fun D hD => hd D (List.mem_cons_of_mem C hD)⟩

@[simp] theorem gateCount_parallelList (Cs : List (LayeredCircuit n))
    (h : Cs.Pairwise WiresDisjoint) :
    (parallelList Cs h).gateCount = (Cs.map gateCount).sum := by
  unfold parallelList gateCount toCircuit
  dsimp only
  clear h
  induction Cs with
  | nil => simp [zipLayersList]
  | cons C Cs ih =>
    rw [zipLayersList, length_flatten_zipLayers, ih]
    simp

theorem matrix_parallelList (Cs : List (LayeredCircuit n)) (h : Cs.Pairwise WiresDisjoint) :
    (parallelList Cs h).matrix = (Cs.map matrix).reverse.prod := by
  unfold parallelList matrix toCircuit
  dsimp only
  induction Cs with
  | nil => simp [zipLayersList]
  | cons C Cs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    simp only [zipLayersList, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]
    rw [matrix_flatten_zipLayers, ih htail]
    intro L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂
    obtain ⟨D, hD, M, hM, hgM⟩ := mem_gate_zipLayersList hL₂ hg₂
    exact hhead D hD L₁ hL₁ g₁ hg₁ M hM g₂ hgM

theorem arityBounded_parallelList {k : ℕ} (Cs : List (LayeredCircuit n))
    (h : Cs.Pairwise WiresDisjoint) (hb : ∀ C ∈ Cs, C.ArityBounded k) :
    (parallelList Cs h).ArityBounded k := by
  intro L hL g hg
  obtain ⟨C, hC, M, hM, hgM⟩ := mem_gate_zipLayersList hL hg
  exact hb C hC M hM g hgM

theorem localityRange_parallelList {r : ℕ} (Cs : List (LayeredCircuit n))
    (h : Cs.Pairwise WiresDisjoint) (hr : ∀ C ∈ Cs, C.LocalityRange r) :
    (parallelList Cs h).LocalityRange r := by
  intro L hL g hg i j
  obtain ⟨C, hC, M, hM, hgM⟩ := mem_gate_zipLayersList hL hg
  exact hr C hC M hM g hgM i j

/-- Circuits mapped along disjoint embeddings are wire-disjoint. -/
theorem wiresDisjoint_mapWires {m₁ m₂ : ℕ} {e₁ : Fin m₁ ↪ Fin n} {e₂ : Fin m₂ ↪ Fin n}
    (he : ∀ i j, e₁ i ≠ e₂ j) (C₁ : LayeredCircuit m₁) (C₂ : LayeredCircuit m₂) :
    WiresDisjoint (C₁.mapWires e₁) (C₂.mapWires e₂) := by
  intro L₁ hL₁ g₁ hg₁ L₂ hL₂ g₂ hg₂ i j
  rw [mapWires, List.mem_map] at hL₁ hL₂
  obtain ⟨M₁, _, rfl⟩ := hL₁
  obtain ⟨M₂, _, rfl⟩ := hL₂
  rw [List.mem_map] at hg₁ hg₂
  obtain ⟨a₁, _, rfl⟩ := hg₁
  obtain ⟨a₂, _, rfl⟩ := hg₂
  simp only [PlacedGate.mapWires]
  exact he (a₁.wires i) (a₂.wires j)

end LayeredCircuit

end LayeredCircuits

/-! ### Bit-String Encodings and Bit-Reversed QFT -/

section BitEncodings

/-- Big-endian natural number value of an `n`-bit string (`x 0` is the most significant bit):
`∑_{i=0}^{n-1} 2^{n - 1 - i} x_i`. -/
@[expose] def bitsToNatBig {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0

/-- Sum formula for `bitsToNatBig`. -/
theorem bitsToNatBig_eq_sum {n : ℕ} (x : Fin n → Bool) :
    bitsToNatBig x = ∑ i : Fin n, if x i then 2 ^ (n - 1 - i.val) else 0 := by rfl

/-- Little-endian natural number value of an `n`-bit string (`y 0` is the least significant bit):
`∑_{i=0}^{n-1} 2^i y_i`. -/
@[expose] def bitsToNatLittle {n : ℕ} (y : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if y i then 2 ^ i.val else 0

/-- Sum formula for `bitsToNatLittle`. -/
theorem bitsToNatLittle_eq_sum {n : ℕ} (y : Fin n → Bool) :
    bitsToNatLittle y = ∑ i : Fin n, if y i then 2 ^ i.val else 0 := by rfl

/-- Bit-reversal of an `n`-bit string sends big-endian to little-endian. -/
theorem bitsToNatBig_comp_rev {n : ℕ} (x : Fin n → Bool) :
    bitsToNatBig (fun i => x i.rev) = bitsToNatLittle x := by
  unfold bitsToNatBig bitsToNatLittle
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have h : n - 1 - i.val = n - (i.val + 1) := by omega
  rw [h]

/-- Bit-reversal sends little-endian to big-endian. -/
theorem bitsToNatLittle_comp_rev {n : ℕ} (x : Fin n → Bool) :
    bitsToNatLittle (fun i => x i.rev) = bitsToNatBig x := by
  rw [← bitsToNatBig_comp_rev]
  congr 1; funext i; simp [Fin.rev_rev]

/-- Recursive formula for `bitsToNatLittle` on `Fin (n + 1)`. -/
theorem bitsToNatLittle_succ {n : ℕ} (y : Fin (n + 1) → Bool) :
    bitsToNatLittle y =
      (if y 0 then 1 else 0) + 2 * bitsToNatLittle (fun i : Fin n => y i.succ) := by
  unfold bitsToNatLittle
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum, mul_ite, mul_zero]

/-- Recursive formula for `bitsToNatBig` on `Fin (n + 1)`. -/
theorem bitsToNatBig_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNatBig x =
      (if x 0 then 2 ^ n else 0) + bitsToNatBig (fun i : Fin n => x i.succ) := by
  unfold bitsToNatBig
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : n - (i.val + 1) = n - 1 - i.val := by omega
  rw [h]

/-- `bitsToNatLittle y < 2 ^ n`. -/
theorem bitsToNatLittle_lt {n : ℕ} (y : Fin n → Bool) : bitsToNatLittle y < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNatLittle]
  | succ n ih =>
    rw [bitsToNatLittle_succ, pow_succ']
    have h := ih (fun i => y i.succ)
    cases y 0 <;> simp <;> omega

/-- `bitsToNatBig x < 2 ^ n`. -/
theorem bitsToNatBig_lt {n : ℕ} (x : Fin n → Bool) : bitsToNatBig x < 2 ^ n := by
  rw [← bitsToNatLittle_comp_rev]
  exact bitsToNatLittle_lt _

/-- Decode a natural number `< 2 ^ n` into its little-endian `n`-bit string. -/
def natToBitsLittle (n : ℕ) (k : ℕ) : Fin n → Bool :=
  fun i => k.testBit i.val

/-- Decode a natural number `< 2 ^ n` into its big-endian `n`-bit string. -/
def natToBitsBig (n : ℕ) (k : ℕ) : Fin n → Bool :=
  fun i => k.testBit (n - 1 - i.val)

theorem bitsToNatLittle_natToBitsLittle (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    bitsToNatLittle (natToBitsLittle n k) = k := by
  induction n generalizing k with
  | zero => simp [bitsToNatLittle]; omega
  | succ n ih =>
    rw [bitsToNatLittle_succ]
    have hdiv : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
    have htail : (fun i : Fin n => natToBitsLittle (n + 1) k i.succ) =
        natToBitsLittle n (k / 2) := by
      funext i
      simp [natToBitsLittle, Nat.testBit_succ]
    rw [htail, ih hdiv]
    have h0 : natToBitsLittle (n + 1) k 0 = decide (k % 2 = 1) := by
      simp [natToBitsLittle, Nat.testBit_zero]
    rw [h0]
    cases hmod : k % 2 with
    | zero => simp; omega
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      simp; omega

theorem natToBitsLittle_bitsToNatLittle {n : ℕ} (y : Fin n → Bool) :
    natToBitsLittle n (bitsToNatLittle y) = y := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    rw [bitsToNatLittle_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [natToBitsLittle, Fin.val_zero, Nat.testBit_zero]
      cases y 0 <;> simp
    | succ j =>
      simp only [natToBitsLittle, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if y 0 then 1 else 0) +
          2 * bitsToNatLittle (fun k : Fin n => y k.succ)) / 2 =
          bitsToNatLittle (fun k : Fin n => y k.succ) := by
        cases y 0
        · simp
        · simp; omega
      rw [hdiv]
      exact congrFun (ih (fun k : Fin n => y k.succ)) j

/-- Equivalence between `n`-bit strings and `ZMod (2 ^ n)` via little-endian encoding. -/
def bitsEquivZModLittle (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) where
  toFun y := (bitsToNatLittle y : ZMod (2 ^ n))
  invFun z := natToBitsLittle n z.val
  left_inv y := by
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt (bitsToNatLittle_lt y), natToBitsLittle_bitsToNatLittle]
  right_inv z := by
    have : NeZero (2 ^ n) := ⟨by positivity⟩
    dsimp only
    rw [bitsToNatLittle_natToBitsLittle n z.val_lt, ZMod.natCast_zmod_val]

/-- Equivalence between `n`-bit strings and `ZMod (2 ^ n)` via big-endian encoding. -/
def bitsEquivZModBig (n : ℕ) : (Fin n → Bool) ≃ ZMod (2 ^ n) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (bitsEquivZModLittle n)

theorem bitsEquivZModLittle_val {n : ℕ} (y : Fin n → Bool) :
    (bitsEquivZModLittle n y).val = bitsToNatLittle y := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  exact ZMod.val_natCast_of_lt (bitsToNatLittle_lt y)

theorem bitsEquivZModBig_val {n : ℕ} (x : Fin n → Bool) :
    (bitsEquivZModBig n x).val = bitsToNatBig x := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  change ((bitsToNatLittle (fun i => x i.rev) : ZMod (2 ^ n)).val) = bitsToNatBig x
  rw [bitsToNatLittle_comp_rev, ZMod.val_natCast_of_lt (bitsToNatBig_lt x)]

/-- Splitting a big-endian `(s₀ + s₁)`-bit string into its high `s₀` bits and low `s₁` bits. -/
theorem bitsToNatBig_add {s₀ s₁ : ℕ} (x : Fin (s₀ + s₁) → Bool) :
    bitsToNatBig x =
      2 ^ s₁ * bitsToNatBig (fun i : Fin s₀ => x (Fin.castAdd s₁ i)) +
        bitsToNatBig (fun j : Fin s₁ => x (Fin.natAdd s₀ j)) := by
  unfold bitsToNatBig
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castAdd, mul_ite, mul_zero]
    split_ifs
    · rw [← pow_add]
      congr 1; omega
    · rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_natAdd]
    have h : s₀ + s₁ - 1 - (s₀ + j.val) = s₁ - 1 - j.val := by omega
    rw [h]

/-- Splitting a little-endian `(s₀ + s₁)`-bit string into its low `s₀` bits and high `s₁` bits. -/
theorem bitsToNatLittle_add {s₀ s₁ : ℕ} (y : Fin (s₀ + s₁) → Bool) :
    bitsToNatLittle y =
      bitsToNatLittle (fun i : Fin s₀ => y (Fin.castAdd s₁ i)) +
        2 ^ s₀ * bitsToNatLittle (fun j : Fin s₁ => y (Fin.natAdd s₀ j)) := by
  unfold bitsToNatLittle
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_natAdd, mul_ite, mul_zero]
    split_ifs
    · rw [← pow_add]
    · rfl

end BitEncodings

/-! ### Bit-Reversed Quantum Fourier Transform and 2-Block Identity -/

section BitReversedQFT

/-- The **bit-reversed `n`-qubit quantum Fourier transform** (matching Section 3 of
`arXiv:2505.00701`, Eqs. 3–4 and footnote 2): big-endian input `x`, little-endian output `y`,
with entries `exp(2πi · big(x) · little(y) / 2^n) / √(2^n)`. Defined by reindexing
`Cslib.Quantum.qft (2 ^ n)`. -/
noncomputable def qftBitRev (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  ⟨(Cslib.Quantum.qft (2 ^ n) : Matrix (ZMod (2 ^ n)) (ZMod (2 ^ n)) ℂ).submatrix
      (bitsEquivZModLittle n) (bitsEquivZModBig n), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y y'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hqft := Matrix.mem_unitaryGroup_iff.mp (Cslib.Quantum.qft (2 ^ n)).2
    have hsum : ∑ x : Fin n → Bool,
        (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ)
          (bitsEquivZModLittle n y) (bitsEquivZModBig n x) *
        star ((Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ)
          (bitsEquivZModLittle n y') (bitsEquivZModBig n x)) =
        ∑ z : ZMod (2 ^ n),
        (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsEquivZModLittle n y) z *
        star ((Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ) (bitsEquivZModLittle n y') z) :=
      Fintype.sum_equiv (bitsEquivZModBig n) _ _ fun _ => rfl
    simpa only [Matrix.submatrix_apply, Matrix.star_apply] using
      hsum.trans (by
        have he := congrFun (congrFun hqft (bitsEquivZModLittle n y)) (bitsEquivZModLittle n y')
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
          (bitsEquivZModLittle n).injective.eq_iff] using he)⟩

/-- Explicit exponential entry formula for `qftBitRev n`. -/
theorem qftBitRev_apply (n : ℕ) (y x : Fin n → Bool) :
    (qftBitRev n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      Complex.exp (2 * π * Complex.I * (bitsToNatBig x : ℂ) * (bitsToNatLittle y : ℂ) /
          ((2 ^ n : ℕ) : ℂ)) /
        (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  change (Cslib.Quantum.qft (2 ^ n) : Matrix _ _ ℂ)
      (bitsEquivZModLittle n y) (bitsEquivZModBig n x) = _
  rw [Cslib.Quantum.qft_apply_eq_exp, bitsEquivZModLittle_val, bitsEquivZModBig_val]
  congr 2
  ring

/-- `qftBitRev 1` equals the Hadamard gate `Cslib.Quantum.Gate.hadamard`. -/
theorem qftBitRev_one_eq_hadamard : qftBitRev 1 = Gate.hadamard := by
  apply Subtype.ext
  ext y x
  rw [qftBitRev_apply, Gate.hadamard_apply]
  have hx : bitsToNatBig x = if x 0 then 1 else 0 := by
    unfold bitsToNatBig; rw [Fin.sum_univ_one]; simp
  have hy : bitsToNatLittle y = if y 0 then 1 else 0 := by
    unfold bitsToNatLittle; rw [Fin.sum_univ_one]; simp
  rw [hx, hy]
  cases hx0 : x 0 <;> cases hy0 : y 0
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, Nat.cast_one, mul_one, pow_one, Nat.cast_ofNat, Bool.and_self,
      Complex.ofReal_inv, neg_mul, one_mul, div_eq_mul_inv]
    have hpi : 2 * (π : ℂ) * Complex.I * (2 : ℂ)⁻¹ = (π : ℂ) * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]
    ring

/-- Helper: `exp(2πi · m) = 1` for any natural number `m`. -/
theorem exp_two_pi_I_nat (m : ℕ) : Complex.exp (2 * π * Complex.I * (m : ℂ)) = 1 := by
  have h : 2 * (π : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * π * Complex.I) := by ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- `(√2) ^ n = √(2 ^ n)` in `ℝ`. -/
private theorem sqrt_two_pow (n : ℕ) : (Real.sqrt 2) ^ n = Real.sqrt ((2 ^ n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← Real.sqrt_mul (by positivity)]
    push_cast
    rw [pow_succ]

/-- **Product-state factorization of the QFT (Equation 4, `eq:qft-product`)**:
`⟨y| QFT |x⟩ = ∏_{i=0}^{n-1} (1/√2) · (if y_i then exp(2πi · 2^i big(x) / 2^n) else 1)`. -/
theorem qftBitRev_apply_product (n : ℕ) (y x : Fin n → Bool) :
    (qftBitRev n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      ∏ i : Fin n,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if y i then
            Complex.exp (2 * π * Complex.I * (bitsToNatBig x : ℂ) * (2 : ℂ) ^ i.val /
              ((2 ^ n : ℕ) : ℂ))
          else 1) := by
  rw [qftBitRev_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hsqrt : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) = ((Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_pow, inv_pow, sqrt_two_pow, Complex.ofReal_inv]
  rw [hsqrt, div_eq_mul_inv, mul_comm]
  congr 1
  have hexp : ∀ i : Fin n,
      (if y i then
        Complex.exp (2 * π * Complex.I * (bitsToNatBig x : ℂ) * (2 : ℂ) ^ i.val /
          ((2 ^ n : ℕ) : ℂ))
      else 1) =
        Complex.exp (2 * π * Complex.I * (bitsToNatBig x : ℂ) *
          ((if y i then 2 ^ i.val else 0 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) := fun i => by
    cases y i <;> simp
  simp_rw [hexp, ← Complex.exp_sum]
  congr 1
  rw [bitsToNatLittle, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]

/-- Adjacent-block diagonal phase rotation on `s₀ + s₁` qubits:
`|Y, X⟩ ↦ exp(2πi · little(Y) · big(X) / 2^{s₀ + s₁}) |Y, X⟩`. -/
noncomputable def blockPhaseRot (s₀ s₁ : ℕ) : unitaryGroup (Fin (s₀ + s₁) → Bool) ℂ :=
  ⟨Matrix.diagonal fun z : Fin (s₀ + s₁) → Bool =>
      Complex.exp (2 * π * Complex.I *
        (bitsToNatLittle (fun i : Fin s₀ => z (Fin.castAdd s₁ i)) : ℂ) *
        (bitsToNatBig (fun j : Fin s₁ => z (Fin.natAdd s₀ j)) : ℂ) /
        ((2 ^ (s₀ + s₁) : ℕ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
        set a : ℝ := 2 * π *
          (bitsToNatLittle (fun i : Fin s₀ => y (Fin.castAdd s₁ i)) : ℝ) *
          (bitsToNatBig (fun j : Fin s₁ => y (Fin.natAdd s₀ j)) : ℝ) /
          ((2 ^ (s₀ + s₁) : ℕ) : ℝ)
        have ha : (2 * π * Complex.I *
            (bitsToNatLittle (fun i : Fin s₀ => y (Fin.castAdd s₁ i)) : ℂ) *
            (bitsToNatBig (fun j : Fin s₁ => y (Fin.natAdd s₀ j)) : ℂ) /
            ((2 ^ (s₀ + s₁) : ℕ) : ℂ)) = Complex.I * (a : ℂ) := by
          simp only [a]; push_cast; ring
        rw [ha]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
        have h0 : Complex.I * (a : ℂ) + -Complex.I * (a : ℂ) = 0 := by ring
        rw [h0, Complex.exp_zero]
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · simp only [hyx, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : y = z
      · subst h1; simp [Ne.symm hyx]
      · simp [h1]⟩

/-- Entries of `blockPhaseRot s₀ s₁`. -/
theorem blockPhaseRot_apply (s₀ s₁ : ℕ) (y x : Fin (s₀ + s₁) → Bool) :
    (blockPhaseRot s₀ s₁ : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (2 * π * Complex.I *
          (bitsToNatLittle (fun i : Fin s₀ => x (Fin.castAdd s₁ i)) : ℂ) *
          (bitsToNatBig (fun j : Fin s₁ => x (Fin.natAdd s₀ j)) : ℂ) /
          ((2 ^ (s₀ + s₁) : ℕ) : ℂ))
      else 0 := by
  by_cases hyx : y = x
  · subst hyx; simp [blockPhaseRot]
  · simp [blockPhaseRot, hyx]

/-- Left block embedding `Fin s₀ ↪ Fin (s₀ + s₁)`. -/
def leftBlockEmb (s₀ s₁ : ℕ) : Fin s₀ ↪ Fin (s₀ + s₁) :=
  ⟨Fin.castAdd s₁, Fin.castAdd_injective s₀ s₁⟩

@[simp] theorem leftBlockEmb_apply (s₀ s₁ : ℕ) (i : Fin s₀) :
    leftBlockEmb s₀ s₁ i = Fin.castAdd s₁ i := by
  rfl

/-- Right block embedding `Fin s₁ ↪ Fin (s₀ + s₁)`. -/
def rightBlockEmb (s₀ s₁ : ℕ) : Fin s₁ ↪ Fin (s₀ + s₁) :=
  ⟨Fin.natAdd s₀, Fin.natAdd_injective s₁ s₀⟩

@[simp] theorem rightBlockEmb_apply (s₀ s₁ : ℕ) (j : Fin s₁) :
    rightBlockEmb s₀ s₁ j = Fin.natAdd s₀ j := by
  rfl

/-- **2-Block QFT Composition Identity (Appendix A, line 701)**:
A `(s₀ + s₁)`-qubit QFT equals an `s₀`-qubit QFT on the first block, followed by the diagonal
phase rotation `blockPhaseRot s₀ s₁`, followed by an `s₁`-qubit QFT on the second block. -/
theorem qftBitRev_add_eq (s₀ s₁ : ℕ) :
    qftBitRev (s₀ + s₁) =
      place (rightBlockEmb s₀ s₁) (qftBitRev s₁) *
        blockPhaseRot s₀ s₁ *
        place (leftBlockEmb s₀ s₁) (qftBitRev s₀) := by
  apply Subtype.ext
  ext y x
  let x₀ : Fin s₀ → Bool := fun i => x (Fin.castAdd s₁ i)
  let x₁ : Fin s₁ → Bool := fun j => x (Fin.natAdd s₀ j)
  let y₀ : Fin s₀ → Bool := fun i => y (Fin.castAdd s₁ i)
  let y₁ : Fin s₁ → Bool := fun j => y (Fin.natAdd s₀ j)
  let mid : Fin (s₀ + s₁) → Bool := Fin.append y₀ x₁
  have hmid_L : ∀ j : Fin (s₀ + s₁), (¬∃ i, leftBlockEmb s₀ s₁ i = j) → mid j = x j := by
    intro j
    refine Fin.addCases (motive := fun j => (¬∃ i, leftBlockEmb s₀ s₁ i = j) → mid j = x j)
      (fun a hj => absurd ⟨a, rfl⟩ hj) (fun b _ => by simp [mid, x₁]) j
  have hmid_R : ∀ j : Fin (s₀ + s₁), (¬∃ i, rightBlockEmb s₀ s₁ i = j) → y j = mid j := by
    intro j
    refine Fin.addCases (motive := fun j => (¬∃ i, rightBlockEmb s₀ s₁ i = j) → y j = mid j)
      (fun a _ => by simp [mid, y₀]) (fun b hj => absurd ⟨b, rfl⟩ hj) j
  have hmid_compL : mid ∘ leftBlockEmb s₀ s₁ = y₀ := by
    funext i; simp [mid]
  have hmid_compR : mid ∘ rightBlockEmb s₀ s₁ = x₁ := by
    funext j; simp [mid]
  have hx_compL : x ∘ leftBlockEmb s₀ s₁ = x₀ := by
    funext i; rfl
  have hy_compR : y ∘ rightBlockEmb s₀ s₁ = y₁ := by
    funext j; rfl
  have hRHS : ((place (rightBlockEmb s₀ s₁) (qftBitRev s₁) * blockPhaseRot s₀ s₁ *
        place (leftBlockEmb s₀ s₁) (qftBitRev s₀) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x =
      (qftBitRev s₁ : Matrix _ _ ℂ) y₁ x₁ *
        Complex.exp (2 * π * Complex.I * (bitsToNatLittle y₀ : ℂ) * (bitsToNatBig x₁ : ℂ) /
          ((2 ^ (s₀ + s₁) : ℕ) : ℂ)) *
        (qftBitRev s₀ : Matrix _ _ ℂ) y₀ x₀ := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single mid]
    · rw [Finset.sum_eq_single mid]
      · rw [place_apply, blockPhaseRot_apply, place_apply, ite_eq_left hmid_R, ite_eq_left rfl,
          ite_eq_left hmid_L, hmid_compL, hmid_compR, hx_compL, hy_compR]
        have h1 : (fun i : Fin s₀ => mid (Fin.castAdd s₁ i)) = y₀ := hmid_compL
        have h2 : (fun j : Fin s₁ => mid (Fin.natAdd s₀ j)) = x₁ := hmid_compR
        rw [h1, h2]
      · intro w _ hw
        change (place (rightBlockEmb s₀ s₁) (qftBitRev s₁) : Matrix _ _ ℂ) y w *
            (blockPhaseRot s₀ s₁ : Matrix _ _ ℂ) w mid = 0
        rw [blockPhaseRot_apply, ite_eq_right hw, mul_zero]
      · intro h; exact absurd (Finset.mem_univ mid) h
    · intro z _ hz
      have h0 : ∑ w : Fin (s₀ + s₁) → Bool,
          (place (rightBlockEmb s₀ s₁) (qftBitRev s₁) : Matrix _ _ ℂ) y w *
          (blockPhaseRot s₀ s₁ : Matrix _ _ ℂ) w z *
          (place (leftBlockEmb s₀ s₁) (qftBitRev s₀) : Matrix _ _ ℂ) z x = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [place_apply, blockPhaseRot_apply, place_apply]
        split_ifs with h1 h2 h3
        · exfalso
          subst h2
          apply hz
          funext j
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · have := h1 (Fin.castAdd s₁ a) fun ⟨i, hi⟩ => by
              have hval := congrArg Fin.val hi
              simp only [rightBlockEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
              omega
            simpa [mid, y₀] using this.symm
          · have := h3 (Fin.natAdd s₀ b) fun ⟨i, hi⟩ => by
              have hval := congrArg Fin.val hi
              simp only [leftBlockEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at hval
              omega
            simpa [mid, x₁] using this
        all_goals simp
      simpa [Finset.sum_mul] using h0
    · intro h; exact absurd (Finset.mem_univ mid) h
  rw [hRHS, qftBitRev_apply, qftBitRev_apply, qftBitRev_apply, bitsToNatBig_add,
    bitsToNatLittle_add]
  have hsqrt : (Real.sqrt ((2 ^ (s₀ + s₁) : ℕ) : ℝ) : ℂ) =
      (Real.sqrt ((2 ^ s₁ : ℕ) : ℝ) : ℂ) * (Real.sqrt ((2 ^ s₀ : ℕ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 2
    push_cast
    rw [← pow_add, add_comm]
  rw [hsqrt]
  have hmul :
      (Complex.exp (2 * π * Complex.I * (bitsToNatBig x₁ : ℂ) * (bitsToNatLittle y₁ : ℂ) /
          ((2 ^ s₁ : ℕ) : ℂ)) / (Real.sqrt ((2 ^ s₁ : ℕ) : ℝ) : ℂ)) *
        Complex.exp (2 * π * Complex.I * (bitsToNatLittle y₀ : ℂ) * (bitsToNatBig x₁ : ℂ) /
          ((2 ^ (s₀ + s₁) : ℕ) : ℂ)) *
        (Complex.exp (2 * π * Complex.I * (bitsToNatBig x₀ : ℂ) * (bitsToNatLittle y₀ : ℂ) /
          ((2 ^ s₀ : ℕ) : ℂ)) / (Real.sqrt ((2 ^ s₀ : ℕ) : ℝ) : ℂ)) =
      Complex.exp (2 * π * Complex.I * (bitsToNatBig x₁ : ℂ) * (bitsToNatLittle y₁ : ℂ) /
            ((2 ^ s₁ : ℕ) : ℂ) +
          2 * π * Complex.I * (bitsToNatLittle y₀ : ℂ) * (bitsToNatBig x₁ : ℂ) /
            ((2 ^ (s₀ + s₁) : ℕ) : ℂ) +
          2 * π * Complex.I * (bitsToNatBig x₀ : ℂ) * (bitsToNatLittle y₀ : ℂ) /
            ((2 ^ s₀ : ℕ) : ℂ)) /
        ((Real.sqrt ((2 ^ s₁ : ℕ) : ℝ) : ℂ) * (Real.sqrt ((2 ^ s₀ : ℕ) : ℝ) : ℂ)) := by
    rw [Complex.exp_add, Complex.exp_add]
    ring
  rw [hmul]
  congr 1
  have hpow0 : ((2 ^ s₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hpow1 : ((2 ^ s₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hpow01 : ((2 ^ (s₀ + s₁) : ℕ) : ℂ) = ((2 ^ s₀ : ℕ) : ℂ) * ((2 ^ s₁ : ℕ) : ℂ) := by
    rw [pow_add, Nat.cast_mul]
  have hdiff :
      2 * π * Complex.I * ((2 ^ s₁ * bitsToNatBig x₀ + bitsToNatBig x₁ : ℕ) : ℂ) *
          ((bitsToNatLittle y₀ + 2 ^ s₀ * bitsToNatLittle y₁ : ℕ) : ℂ) /
          ((2 ^ (s₀ + s₁) : ℕ) : ℂ) =
        (2 * π * Complex.I * (bitsToNatBig x₁ : ℂ) * (bitsToNatLittle y₁ : ℂ) /
            ((2 ^ s₁ : ℕ) : ℂ) +
          2 * π * Complex.I * (bitsToNatLittle y₀ : ℂ) * (bitsToNatBig x₁ : ℂ) /
            ((2 ^ (s₀ + s₁) : ℕ) : ℂ) +
          2 * π * Complex.I * (bitsToNatBig x₀ : ℂ) * (bitsToNatLittle y₀ : ℂ) /
            ((2 ^ s₀ : ℕ) : ℂ)) +
          2 * π * Complex.I * ((bitsToNatBig x₀ * bitsToNatLittle y₁ : ℕ) : ℂ) := by
    rw [hpow01]
    push_cast
    field_simp [hpow0, hpow1]
    ring
  rw [hdiff, Complex.exp_add, exp_two_pi_I_nat, mul_one]

/-- Product of diagonal matrices is diagonal with the product of diagonal entries. -/
theorem circuit_matrix_of_diagonal {n : ℕ} (C : Circuit n) (φ : PlacedGate n → (Fin n → Bool) → ℂ)
    (hdiag : ∀ g ∈ C, ∀ y x, (g.matrix : Matrix _ _ ℂ) y x = if y = x then φ g x else 0)
    (y x : Fin n → Bool) :
    (Circuit.matrix C : Matrix _ _ ℂ) y x =
      if y = x then (C.map (fun g => φ g x)).prod else 0 := by
  induction C generalizing y x with
  | nil => simp [Matrix.one_apply]
  | cons g C ih =>
    simp only [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply, List.map_cons,
      List.prod_cons]
    have hg := hdiag g List.mem_cons_self
    have hC := fun u v => ih (fun g' hg' => hdiag g' (List.mem_cons_of_mem g hg')) u v
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, Finset.sum_eq_single y]
      · rw [hC y y, hg y y, ite_eq_left rfl, ite_eq_left rfl, mul_comm]
      · intro z _ hzy
        rw [hg z y, ite_eq_right hzy, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y) h
    · rw [ite_eq_right hyx]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : z = x
      · subst hzx; rw [hC y z, ite_eq_right hyx, zero_mul]
      · rw [hg z x, ite_eq_right hzx, mul_zero]

end BitReversedQFT

end Papers.arxiv_2505_00701
