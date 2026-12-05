module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2507_10395.CircuitGates
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Logical Transversal CNOT for Dual-Rail Constant-Excitation Codes

Formalization of two-block logical transversal CNOT gates for dual-rail concatenated
constant-excitation (CE) stabilizer and CSS codes:

1. Two-block coordinate embeddings `block1Idx`, `block2Idx`, bilinear tensor-product embedding
   `tensorBlocks`, and Pauli block homomorphisms `block1Pauli`, `block2Pauli`.
2. Bare bitwise `transversalCNOT`, its conjugation sign-flip on target pair stabilizers
   $-Z_{2j} Z_{2j+1}$, and the target Pauli-$X$ correction `evenTargetXCorrection`.
3. Corrected `logicalTransversalCNOT`, its alternating $CX / C_0 X$ bitwise realization,
   constant-excitation preservation, logical CNOT action on `dualRailCSS`, conjugation of logical
   Pauli operators, preservation of the two-block stabilizer group, and bitwise single-pair
   fault weight bound.

## Main declarations

- `block1Idx`, `block2Idx`, `tensorBlocks`, `block1Pauli`, `block2Pauli`, `transversalCNOT`,
  `evenTargetXCorrection`, `logicalTransversalCNOT`: two-block Hilbert space and Pauli
  embeddings, bare transversal CNOT, and corrected logical transversal CNOT.
- `transversalCNOT_conj_block2_dualRailPairZ`, `transversalCNOT_sign_flip_dualRailPairZ`,
  `logicalTransversalCNOT_eq_alternating`, `logicalTransversalCNOT_mem_fixedWeightSubspace`,
  `logicalTransversalCNOT_ketLogical`, `logicalTransversalCNOT_conj_logical`,
  `logicalTransversalCNOT_preserves_twoBlockStabilizer`,
  `bitwise_transversal_fault_weight_le_one`: sign-flip identity and all claims of Lemma 8.

## Source correspondence

- `arXiv:2507.10395v2`, Section V and Appendix
  (`Proof of Lemma \ref{prop:CNOT}`).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma pauliXVec_phase {n : ℕ} (a : Fin n → ZMod 2) : (pauliXVec a).phase = 0 := by rfl
private lemma pauliXVec_xVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).xVec j = zmod2ToBool n a j := by rfl
private lemma pauliXVec_zVec {n : ℕ} (a : Fin n → ZMod 2) (j : Fin n) :
    (pauliXVec a).zVec j = false := by rfl
private lemma pauliZVec_phase {n : ℕ} (h : Fin n → ZMod 2) : (pauliZVec h).phase = 0 := by rfl
private lemma pauliZVec_xVec {n : ℕ} (h : Fin n → ZMod 2) (j : Fin n) :
    (pauliZVec h).xVec j = false := by rfl
private lemma pauliZVec_zVec {n : ℕ} (h : Fin n → ZMod 2) (j : Fin n) :
    (pauliZVec h).zVec j = zmod2ToBool n h j := by rfl
private lemma shiftedPauliZVec_phase {n : ℕ} (y h : Fin n → ZMod 2) :
    (shiftedPauliZVec y h).phase = if h ⬝ᵥ y = 0 then 0 else 2 := by rfl
private lemma shiftedPauliZVec_xVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).xVec j = false := by rfl
private lemma shiftedPauliZVec_zVec {n : ℕ} (y h : Fin n → ZMod 2) (j : Fin n) :
    (shiftedPauliZVec y h).zVec j = zmod2ToBool n h j := by rfl

section TwoBlockTransversalCNOT

/-- Embedding of the `i`-th qubit of the first `m`-qubit block into `Fin (m + m)`. -/
def block1Idx {m : ℕ} (i : Fin m) : Fin (m + m) := Fin.castAdd m i

/-- Embedding of the `i`-th qubit of the second `m`-qubit block into `Fin (m + m)`. -/
def block2Idx {m : ℕ} (i : Fin m) : Fin (m + m) := Fin.natAdd m i

/-- Definitional expansion of `block1Idx`. -/
lemma block1Idx_def {m : ℕ} (i : Fin m) : block1Idx i = Fin.castAdd m i := by rfl

/-- Definitional expansion of `block2Idx`. -/
lemma block2Idx_def {m : ℕ} (i : Fin m) : block2Idx i = Fin.natAdd m i := by rfl

/-- Coordinate value of `block1Idx i`. -/
@[simp, grind =] lemma block1Idx_val {m : ℕ} (i : Fin m) : (block1Idx i).1 = i.1 := by rfl

/-- Coordinate value of `block2Idx i`. -/
@[simp, grind =] lemma block2Idx_val {m : ℕ} (i : Fin m) : (block2Idx i).1 = m + i.1 := by rfl

private lemma block1Idx_injective {m : ℕ} : Function.Injective (block1Idx (m := m)) :=
  Fin.castAdd_injective m m

private lemma block2Idx_injective {m : ℕ} : Function.Injective (block2Idx (m := m)) :=
  Fin.natAdd_injective m m

/-- Injectivity equivalence for `block1Idx`. -/
@[simp] lemma block1Idx_inj {m : ℕ} {i j : Fin m} : block1Idx i = block1Idx j ↔ i = j :=
  block1Idx_injective.eq_iff

/-- Injectivity equivalence for `block2Idx`. -/
@[simp] lemma block2Idx_inj {m : ℕ} {i j : Fin m} : block2Idx i = block2Idx j ↔ i = j :=
  block2Idx_injective.eq_iff

/-- Indices in block 1 and block 2 are always distinct. -/
lemma block1Idx_ne_block2Idx {m : ℕ} (i j : Fin m) : block1Idx i ≠ block2Idx j := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

private def twoBlockFinEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (m + m) where
  toFun := Sum.elim block1Idx block2Idx
  invFun k := if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - m, by omega⟩
  left_inv := by
    rintro (i | i) <;> simp [block1Idx, block2Idx]
  right_inv k := by
    by_cases hk : k.1 < m
    · simp [hk, block1Idx]
    · simp [hk, block2Idx, Fin.ext_iff]; omega

private lemma forall_fin_add {m : ℕ} {P : Fin (m + m) → Prop}
    (h1 : ∀ i : Fin m, P (block1Idx i)) (h2 : ∀ i : Fin m, P (block2Idx i)) :
    ∀ k : Fin (m + m), P k := by
  rw [← (twoBlockFinEquiv m).forall_congr_right]; rintro (i | i) <;> [exact h1 i; exact h2 i]

private lemma funext_fin_add {m : ℕ} {α : Type*} {f g : Fin (m + m) → α}
    (h1 : ∀ i : Fin m, f (block1Idx i) = g (block1Idx i))
    (h2 : ∀ i : Fin m, f (block2Idx i) = g (block2Idx i)) : f = g :=
  funext (forall_fin_add (P := fun k ↦ f k = g k) h1 h2)

private lemma sum_fin_two_block {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (m + m) → M) :
    (∑ k : Fin (m + m), f k) = (∑ i : Fin m, f (block1Idx i)) + (∑ i : Fin m, f (block2Idx i)) := by
  rw [← (twoBlockFinEquiv m).sum_comp f, Fintype.sum_sum_type]; rfl

private lemma prod_fin_two_block {M : Type*} [CommMonoid M] {m : ℕ} (f : Fin (m + m) → M) :
    (∏ k : Fin (m + m), f k) = (∏ i : Fin m, f (block1Idx i)) * (∏ i : Fin m, f (block2Idx i)) := by
  rw [← (twoBlockFinEquiv m).prod_comp f, Fintype.prod_sum_type]; rfl

/-- First-block coordinate projection `(Fin (m + m) → α) → (Fin m → α)`. -/
def splitBlock1 {m : ℕ} {α : Type*} (y : Fin (m + m) → α) : Fin m → α := fun i ↦ y (block1Idx i)

/-- Second-block coordinate projection `(Fin (m + m) → α) → (Fin m → α)`. -/
def splitBlock2 {m : ℕ} {α : Type*} (y : Fin (m + m) → α) : Fin m → α := fun i ↦ y (block2Idx i)

/-- Definitional expansion of `splitBlock1`. -/
lemma splitBlock1_def {m : ℕ} {α : Type*} (y : Fin (m + m) → α) :
    splitBlock1 y = fun i ↦ y (block1Idx i) := by rfl

/-- Definitional expansion of `splitBlock2`. -/
lemma splitBlock2_def {m : ℕ} {α : Type*} (y : Fin (m + m) → α) :
    splitBlock2 y = fun i ↦ y (block2Idx i) := by rfl

/-- Evaluation of `splitBlock1`. -/
@[simp, grind =] lemma splitBlock1_apply {m : ℕ} {α : Type*} (y : Fin (m + m) → α) (i : Fin m) :
    splitBlock1 y i = y (block1Idx i) := by rfl

/-- Evaluation of `splitBlock2`. -/
@[simp, grind =] lemma splitBlock2_apply {m : ℕ} {α : Type*} (y : Fin (m + m) → α) (i : Fin m) :
    splitBlock2 y i = y (block2Idx i) := by rfl

/-- Evaluation of `Fin.append` on block 1 indices. -/
@[simp] lemma append_block1Idx {m : ℕ} {α : Type*} (x₁ x₂ : Fin m → α) (i : Fin m) :
    Fin.append x₁ x₂ (block1Idx i) = x₁ i := by rw [block1Idx_def, Fin.append_left]

/-- Evaluation of `Fin.append` on block 2 indices. -/
@[simp] lemma append_block2Idx {m : ℕ} {α : Type*} (x₁ x₂ : Fin m → α) (i : Fin m) :
    Fin.append x₁ x₂ (block2Idx i) = x₂ i := by rw [block2Idx_def, Fin.append_right]

/-- `splitBlock1` of `Fin.append x₁ x₂` equals `x₁`. -/
@[simp] lemma splitBlock1_append {m : ℕ} {α : Type*} (x₁ x₂ : Fin m → α) :
    splitBlock1 (Fin.append x₁ x₂) = x₁ := by ext i; simp

/-- `splitBlock2` of `Fin.append x₁ x₂` equals `x₂`. -/
@[simp] lemma splitBlock2_append {m : ℕ} {α : Type*} (x₁ x₂ : Fin m → α) :
    splitBlock2 (Fin.append x₁ x₂) = x₂ := by ext i; simp

/-- Recombining `splitBlock1 y` and `splitBlock2 y` via `Fin.append` recovers `y`. -/
@[simp] lemma append_splitBlocks {m : ℕ} {α : Type*} (y : Fin (m + m) → α) :
    Fin.append (splitBlock1 y) (splitBlock2 y) = y :=
  funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp)

private def splitBlocksEquiv (m : ℕ) (α : Type*) :
    (Fin (m + m) → α) ≃ (Fin m → α) × (Fin m → α) where
  toFun y := (splitBlock1 y, splitBlock2 y); invFun p := Fin.append p.1 p.2
  left_inv y := append_splitBlocks y; right_inv p := by simp

/-- Bilinear tensor-product embedding of two `m`-qubit states into `QubitSpace (m + m)`. -/
noncomputable def tensorBlocks {m : ℕ} :
    QuantumInformation.QubitSpace m →ₗ[ℂ]
      QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace (m + m) where
  toFun ψ₁ :=
    { toFun := fun ψ₂ ↦
        WithLp.toLp 2 fun y ↦ ψ₁.ofLp (splitBlock1 y) * ψ₂.ofLp (splitBlock2 y)
      map_add' := fun _ _ ↦ by apply PiLp.ext; intro; simp [mul_add]
      map_smul' := fun _ _ ↦ by apply PiLp.ext; intro; simp [mul_left_comm] }
  map_add' _ _ := by apply LinearMap.ext; intro; apply PiLp.ext; intro; simp [add_mul]
  map_smul' _ _ := by apply LinearMap.ext; intro; apply PiLp.ext; intro; simp [mul_assoc]

/-- Coordinate formula for `tensorBlocks ψ₁ ψ₂`. -/
@[simp, grind =] lemma tensorBlocks_apply {m : ℕ}
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace m) (y : Fin (m + m) → Bool) :
    (tensorBlocks ψ₁ ψ₂).ofLp y = ψ₁.ofLp (splitBlock1 y) * ψ₂.ofLp (splitBlock2 y) := by rfl

/-- `tensorBlocks` maps computational basis kets to `ket (Fin.append x₁ x₂)`. -/
@[simp] theorem tensorBlocks_ket {m : ℕ} (x₁ x₂ : Fin m → Bool) :
    tensorBlocks (QuantumInformation.ket x₁) (QuantumInformation.ket x₂) =
      QuantumInformation.ket (Fin.append x₁ x₂) := by
  apply PiLp.ext; intro y; simp only [tensorBlocks_apply, QuantumInformation.ket_apply]
  by_cases h : y = Fin.append x₁ x₂
  · subst h; simp
  · by_cases h1 : splitBlock1 y = x₁ <;> by_cases h2 : splitBlock2 y = x₂
    · exact absurd (by rw [← h1, ← h2, append_splitBlocks]) h
    all_goals simp [h, h1, h2]

/-- Inner product multiplicativity of `tensorBlocks`. -/
theorem inner_tensorBlocks {m : ℕ} (ψ₁ φ₁ ψ₂ φ₂ : QuantumInformation.QubitSpace m) :
    ⟪tensorBlocks ψ₁ ψ₂, tensorBlocks φ₁ φ₂⟫_ℂ = ⟪ψ₁, φ₁⟫_ℂ * ⟪ψ₂, φ₂⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← (splitBlocksEquiv m Bool).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  simp only [splitBlocksEquiv, Equiv.coe_fn_symm_mk, RCLike.inner_apply, tensorBlocks_apply,
    splitBlock1_append, splitBlock2_append, map_mul]; ring

/-- Norm multiplicativity of `tensorBlocks`. -/
@[simp] theorem norm_tensorBlocks {m : ℕ} (ψ₁ ψ₂ : QuantumInformation.QubitSpace m) :
    ‖tensorBlocks ψ₁ ψ₂‖ = ‖ψ₁‖ * ‖ψ₂‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_tensorBlocks]
  have hr : RCLike.re (⟪ψ₁, ψ₁⟫_ℂ * ⟪ψ₂, ψ₂⟫_ℂ) =
      RCLike.re ⟪ψ₁, ψ₁⟫_ℂ * RCLike.re ⟪ψ₂, ψ₂⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hr, Real.sqrt_mul inner_self_nonneg]

/-- Group homomorphism embedding `g ∈ G_m` as `g ⊗ I^{\otimes m}` on the first block. -/
def block1Pauli (m : ℕ) : PauliOp m →* PauliOp (m + m) where
  toFun g :=
    { phase := g.phase, xVec := Fin.append g.xVec (fun _ ↦ false),
      zVec := Fin.append g.zVec (fun _ ↦ false) }
  map_one' := PauliOp.ext rfl (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
    (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
  map_mul' g h := by
    refine PauliOp.ext ?_ (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
      (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
    have hc : (Finset.univ.filter fun k : Fin (m + m) ↦
        Fin.append g.zVec (fun _ ↦ false) k && Fin.append h.xVec (fun _ ↦ false) k).card =
        (Finset.univ.filter fun i : Fin m ↦ g.zVec i && h.xVec i).card := by
      rw [Finset.card_filter, Finset.card_filter, sum_fin_two_block]; simp
    dsimp only; rw [mul_phase, mul_phase, hc]

/-- Group homomorphism embedding `g ∈ G_m` as `I^{\otimes m} ⊗ g` on the second block. -/
def block2Pauli (m : ℕ) : PauliOp m →* PauliOp (m + m) where
  toFun g :=
    { phase := g.phase, xVec := Fin.append (fun _ ↦ false) g.xVec,
      zVec := Fin.append (fun _ ↦ false) g.zVec }
  map_one' := PauliOp.ext rfl (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
    (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
  map_mul' g h := by
    refine PauliOp.ext ?_ (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
      (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
    have hc : (Finset.univ.filter fun k : Fin (m + m) ↦
        Fin.append (fun _ ↦ false) g.zVec k && Fin.append (fun _ ↦ false) h.xVec k).card =
        (Finset.univ.filter fun i : Fin m ↦ g.zVec i && h.xVec i).card := by
      rw [Finset.card_filter, Finset.card_filter, sum_fin_two_block]; simp
    dsimp only; rw [mul_phase, mul_phase, hc]

/-- Phase of `block1Pauli m g`. -/
@[simp, grind =] lemma block1Pauli_phase {m : ℕ} (g : PauliOp m) :
    (block1Pauli m g).phase = g.phase := by rfl
/-- $X$-vector of `block1Pauli m g`. -/
@[simp, grind =] lemma block1Pauli_xVec {m : ℕ} (g : PauliOp m) :
    (block1Pauli m g).xVec = Fin.append g.xVec (fun _ ↦ false) := by rfl
/-- $Z$-vector of `block1Pauli m g`. -/
@[simp, grind =] lemma block1Pauli_zVec {m : ℕ} (g : PauliOp m) :
    (block1Pauli m g).zVec = Fin.append g.zVec (fun _ ↦ false) := by rfl
/-- Phase of `block2Pauli m g`. -/
@[simp, grind =] lemma block2Pauli_phase {m : ℕ} (g : PauliOp m) :
    (block2Pauli m g).phase = g.phase := by rfl
/-- $X$-vector of `block2Pauli m g`. -/
@[simp, grind =] lemma block2Pauli_xVec {m : ℕ} (g : PauliOp m) :
    (block2Pauli m g).xVec = Fin.append (fun _ ↦ false) g.xVec := by rfl
/-- $Z$-vector of `block2Pauli m g`. -/
@[simp, grind =] lemma block2Pauli_zVec {m : ℕ} (g : PauliOp m) :
    (block2Pauli m g).zVec = Fin.append (fun _ ↦ false) g.zVec := by rfl

@[simp] private lemma block1Pauli_negOne (m : ℕ) : block1Pauli m negOne = negOne :=
  PauliOp.ext rfl (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
    (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))

@[simp] private lemma block2Pauli_negOne (m : ℕ) : block2Pauli m negOne = negOne :=
  PauliOp.ext rfl (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))
    (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))

private lemma negOne_comm (m : ℕ) (g : PauliOp m) : negOne * g = g * negOne := by
  ext <;> simp [add_comm]

@[simp] private lemma negOne_mul_self (m : ℕ) : (negOne : PauliOp m) * negOne = 1 := by
  ext <;> simp [show (2 : ZMod 4) + 2 = 0 by decide]

/-- Any operator on block 1 commutes with any operator on block 2. -/
theorem commute_block1Pauli_block2Pauli {m : ℕ} (g h : PauliOp m) :
    Commute (block1Pauli m g) (block2Pauli m h) := by
  rw [PauliOp.commute_iff, sum_fin_two_block]; simp

/-- Action of `block1Pauli m g` on `tensorBlocks ψ₁ ψ₂`. -/
@[simp] theorem block1Pauli_toLinearMap_tensorBlocks {m : ℕ} (g : PauliOp m)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace m) :
    (block1Pauli m g).toLinearMap (tensorBlocks ψ₁ ψ₂) = tensorBlocks (g.toLinearMap ψ₁) ψ₂ := by
  apply PiLp.ext; intro y
  simp only [PauliOp.toLinearMap_apply, tensorBlocks_apply, block1Pauli_phase]
  have hc : (Finset.univ.filter fun k : Fin (m + m) ↦
      (block1Pauli m g).zVec k && xor (y k) ((block1Pauli m g).xVec k)).card =
      (Finset.univ.filter fun i : Fin m ↦ g.zVec i && xor (splitBlock1 y i) (g.xVec i)).card := by
    rw [Finset.card_filter, Finset.card_filter, sum_fin_two_block]; simp
  have hs1 : (splitBlock1 fun k ↦ xor (y k) ((block1Pauli m g).xVec k)) =
      fun i ↦ xor (splitBlock1 y i) (g.xVec i) := by ext; simp
  have hs2 : (splitBlock2 fun k ↦ xor (y k) ((block1Pauli m g).xVec k)) = splitBlock2 y := by
    ext; simp
  rw [hc, hs1, hs2]; ring

/-- Action of `block2Pauli m g` on `tensorBlocks ψ₁ ψ₂`. -/
@[simp] theorem block2Pauli_toLinearMap_tensorBlocks {m : ℕ} (g : PauliOp m)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace m) :
    (block2Pauli m g).toLinearMap (tensorBlocks ψ₁ ψ₂) = tensorBlocks ψ₁ (g.toLinearMap ψ₂) := by
  apply PiLp.ext; intro y
  simp only [PauliOp.toLinearMap_apply, tensorBlocks_apply, block2Pauli_phase]
  have hc : (Finset.univ.filter fun k : Fin (m + m) ↦
      (block2Pauli m g).zVec k && xor (y k) ((block2Pauli m g).xVec k)).card =
      (Finset.univ.filter fun i : Fin m ↦ g.zVec i && xor (splitBlock2 y i) (g.xVec i)).card := by
    rw [Finset.card_filter, Finset.card_filter, sum_fin_two_block]; simp
  have hs1 : (splitBlock1 fun k ↦ xor (y k) ((block2Pauli m g).xVec k)) = splitBlock1 y := by
    ext; simp
  have hs2 : (splitBlock2 fun k ↦ xor (y k) ((block2Pauli m g).xVec k)) =
      fun i ↦ xor (splitBlock2 y i) (g.xVec i) := by ext; simp
  rw [hc, hs1, hs2]; ring

/-- Bitwise controlled-NOT involution `(x₁, x₂) ↦ (x₁, x₁ ⊕ x₂)` on `Fin (m + m) → Bool`. -/
def transversalCNOTPerm {m : ℕ} (y : Fin (m + m) → Bool) : Fin (m + m) → Bool :=
  Fin.append (splitBlock1 y) (fun i ↦ xor (splitBlock1 y i) (splitBlock2 y i))

/-- Definitional expansion of `transversalCNOTPerm`. -/
lemma transversalCNOTPerm_def {m : ℕ} (y : Fin (m + m) → Bool) :
    transversalCNOTPerm y =
      Fin.append (splitBlock1 y) (fun i ↦ xor (splitBlock1 y i) (splitBlock2 y i)) := by rfl

/-- `transversalCNOTPerm` is an involution. -/
theorem transversalCNOTPerm_involutive {m : ℕ} :
    Function.Involutive (transversalCNOTPerm (m := m)) := fun y ↦ by
  rw [transversalCNOTPerm_def, transversalCNOTPerm_def, splitBlock1_append, splitBlock2_append]
  have hx : (fun i : Fin m ↦ xor (splitBlock1 y i) (xor (splitBlock1 y i) (splitBlock2 y i))) =
      splitBlock2 y := by ext; simp
  rw [hx, append_splitBlocks]

/-- Bare bitwise transversal CNOT gate from block 1 (control) to block 2 (target). -/
noncomputable def transversalCNOT (m : ℕ) :
    QuantumInformation.QubitSpace (m + m) →ₗ[ℂ] QuantumInformation.QubitSpace (m + m) where
  toFun ψ := WithLp.toLp 2 fun y ↦ ψ.ofLp (transversalCNOTPerm y)
  map_add' _ _ := by apply PiLp.ext; intro; simp
  map_smul' _ _ := by apply PiLp.ext; intro; simp

/-- Definitional expansion of `transversalCNOT`. -/
lemma transversalCNOT_def (m : ℕ) :
    transversalCNOT m =
      { toFun := fun ψ ↦ WithLp.toLp 2 fun y ↦ ψ.ofLp (transversalCNOTPerm y)
        map_add' := fun _ _ ↦ by apply PiLp.ext; intro; simp
        map_smul' := fun _ _ ↦ by apply PiLp.ext; intro; simp } := by rfl

/-- Coordinate evaluation of `transversalCNOT`. -/
@[simp, grind =] lemma transversalCNOT_apply {m : ℕ}
    (ψ : QuantumInformation.QubitSpace (m + m)) (y : Fin (m + m) → Bool) :
    (transversalCNOT m ψ).ofLp y = ψ.ofLp (transversalCNOTPerm y) := by rfl

/-- Bare `transversalCNOT` is self-inverse. -/
@[simp] theorem transversalCNOT_comp_self (m : ℕ) :
    transversalCNOT m ∘ₗ transversalCNOT m = LinearMap.id := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  simp [transversalCNOTPerm_involutive y]

/-- Action of `transversalCNOT` on two-block computational basis states. -/
theorem transversalCNOT_tensorBlocks_ket {m : ℕ} (x₁ x₂ : Fin m → Bool) :
    transversalCNOT m (tensorBlocks (QuantumInformation.ket x₁) (QuantumInformation.ket x₂)) =
      tensorBlocks (QuantumInformation.ket x₁)
        (QuantumInformation.ket fun i ↦ xor (x₁ i) (x₂ i)) := by
  rw [tensorBlocks_ket, tensorBlocks_ket]; apply PiLp.ext; intro y
  rw [transversalCNOT_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hp : transversalCNOTPerm (Fin.append x₁ x₂) =
      Fin.append x₁ (fun i ↦ xor (x₁ i) (x₂ i)) := by simp [transversalCNOTPerm_def]
  by_cases hy : y = Fin.append x₁ (fun i ↦ xor (x₁ i) (x₂ i))
  · subst hy; rw [← hp, transversalCNOTPerm_involutive]; simp
  · have hne : transversalCNOTPerm y ≠ Fin.append x₁ x₂ := fun h ↦ hy <| by
      rw [← hp, ← h, transversalCNOTPerm_involutive]
    simp [hne, hy]

private lemma cnotPerm_apply_ne {m : ℕ} {c t k : Fin m} (hct : c ≠ t) (z : Fin m → Bool) :
    cnotPerm c t z k = if k = t then xor (z c) (z t) else z k := by
  rw [cnotPerm_apply, ite_eq_right hct]
  by_cases hkt : k = t
  · subst hkt; cases z c <;> simp [QuantumInformation.bitFlip_same]
  · cases z c <;> simp [hkt, QuantumInformation.bitFlip_ne _ hkt]

private lemma c0notPerm_apply_ne {m : ℕ} {c t k : Fin m} (hct : c ≠ t) (z : Fin m → Bool) :
    c0notPerm c t z k = if k = t then xor (!z c) (z t) else z k := by
  rw [c0notPerm_apply, ite_eq_right hct]
  by_cases hkt : k = t
  · subst hkt; cases z c <;> simp [QuantumInformation.bitFlip_same]
  · cases z c <;> simp [hkt, QuantumInformation.bitFlip_ne _ hkt]

private lemma foldr_cnotOp_apply {m : ℕ} :
    ∀ (l : List (Fin m)), l.Nodup →
      ∀ (ψ : QuantumInformation.QubitSpace (m + m)) (y : Fin (m + m) → Bool),
        (((l.map fun i ↦ cnotOp (block1Idx i) (block2Idx i)).foldr (· ∘ₗ ·) LinearMap.id) ψ).ofLp
          y = ψ.ofLp (Fin.append (splitBlock1 y)
            (fun j ↦ if j ∈ l then xor (splitBlock1 y j) (splitBlock2 y j) else splitBlock2 y j))
  | [], _, ψ, y => by
    simp only [List.map_nil, List.foldr_nil, LinearMap.id_apply, List.not_mem_nil, ↓reduceIte]
    exact (congrArg ψ.ofLp (append_splitBlocks y)).symm
  | i :: l, hnd, ψ, y => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, cnotOp_apply]
    rw [foldr_cnotOp_apply l hnd.2]; apply congrArg ψ.ofLp
    refine funext_fin_add (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [append_block1Idx, append_block1Idx, splitBlock1_apply,
        cnotPerm_apply_ne (block1Idx_ne_block2Idx i i),
        ite_eq_right (block1Idx_ne_block2Idx j i)]; rfl
    · simp only [append_block2Idx, splitBlock1_apply, splitBlock2_apply, List.mem_cons]
      rw [cnotPerm_apply_ne (block1Idx_ne_block2Idx i i),
        ite_eq_right (block1Idx_ne_block2Idx j i),
        cnotPerm_apply_ne (block1Idx_ne_block2Idx i i)]
      by_cases hji : j = i
      · subst hji; simp [hnd.1]
      · simp [hji, block2Idx_inj]

/-- Bare `transversalCNOT m` equals the bitwise composition of
`cnotOp (block1Idx i) (block2Idx i)` across `i : Fin m`. -/
theorem transversalCNOT_eq_foldr_cnotOp (m : ℕ) :
    transversalCNOT m =
      ((List.finRange m).map fun i ↦ cnotOp (block1Idx i) (block2Idx i)).foldr
        (· ∘ₗ ·) LinearMap.id := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [transversalCNOT_apply, foldr_cnotOp_apply (List.finRange m) (List.nodup_finRange m)]
  simp [transversalCNOTPerm_def]

private def cnotConjPauli {m : ℕ} (P : PauliOp (m + m)) : PauliOp (m + m) where
  phase := P.phase
  xVec := Fin.append (splitBlock1 P.xVec)
    (fun i ↦ xor (P.xVec (block1Idx i)) (P.xVec (block2Idx i)))
  zVec := Fin.append (fun i ↦ xor (P.zVec (block1Idx i)) (P.zVec (block2Idx i)))
    (splitBlock2 P.zVec)

private lemma cnot_phase_xor_identity (z1 z2 y1 y2 x1 x2 : Bool) :
    xor (z1 && xor y1 x1) (z2 && xor (xor y1 y2) x2) =
      xor (xor z1 z2 && xor y1 x1) (z2 && xor y2 (xor x1 x2)) := by
  cases z1 <;> cases z2 <;> cases y1 <;> cases y2 <;> cases x1 <;> cases x2 <;> decide

private lemma negOne_pow_prod_bool_eq {m : ℕ} (p q : Fin m → Bool) :
    (∏ i : Fin m, (if p i then (-1 : ℂ) else 1) * (if q i then (-1 : ℂ) else 1)) =
      ∏ i : Fin m, if xor (p i) (q i) then (-1 : ℂ) else 1 := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_; cases p i <;> cases q i <;> norm_num

private lemma transversalCNOT_conj_pauliOp {m : ℕ} (P : PauliOp (m + m)) :
    transversalCNOT m ∘ₗ P.toLinearMap ∘ₗ transversalCNOT m = (cnotConjPauli P).toLinearMap := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  simp only [LinearMap.comp_apply, transversalCNOT_apply, PauliOp.toLinearMap_apply]
  have hp : (cnotConjPauli P).phase = P.phase := rfl
  have hx_eq : transversalCNOTPerm (fun k ↦ xor (transversalCNOTPerm y k) (P.xVec k)) =
      fun k ↦ xor (y k) ((cnotConjPauli P).xVec k) := by
    refine funext_fin_add (fun i ↦ ?_) (fun i ↦ ?_)
    · simp [transversalCNOTPerm_def, cnotConjPauli]
    · simp only [transversalCNOTPerm_def, append_block2Idx, append_block1Idx,
        splitBlock1_apply, splitBlock2_apply, cnotConjPauli]
      cases y (block1Idx i) <;> cases y (block2Idx i) <;>
        cases P.xVec (block1Idx i) <;> cases P.xVec (block2Idx i) <;> rfl
  have hs_eq : (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (m + m) ↦
      P.zVec k && xor (transversalCNOTPerm y k) (P.xVec k)).card =
      (-1 : ℂ) ^ (Finset.univ.filter fun k : Fin (m + m) ↦
        (cnotConjPauli P).zVec k && xor (y k) ((cnotConjPauli P).xVec k)).card := by
    rw [negOne_pow_card_filter_eq_prod, negOne_pow_card_filter_eq_prod,
      prod_fin_two_block, prod_fin_two_block, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      negOne_pow_prod_bool_eq, negOne_pow_prod_bool_eq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [transversalCNOTPerm_def, append_block1Idx, append_block2Idx,
      splitBlock1_apply, splitBlock2_apply, cnotConjPauli]
    rw [cnot_phase_xor_identity]
  rw [hp, hx_eq, hs_eq]

private lemma mul_block1_block2_phase {m : ℕ} (p q : PauliOp m) :
    (block1Pauli m p * block2Pauli m q).phase = p.phase + q.phase := by
  have hzx : ∀ k : Fin (m + m),
      ((block1Pauli m p).zVec k && (block2Pauli m q).xVec k) = false :=
    forall_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp)
  have hc : (Finset.univ.filter fun k : Fin (m + m) ↦
      (block1Pauli m p).zVec k && (block2Pauli m q).xVec k).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
      rw [hzx k]; exact Bool.false_ne_true)
  rw [mul_phase, hc, Nat.cast_zero, mul_zero, add_zero, block1Pauli_phase, block2Pauli_phase]

private lemma mul_negOne_phase {m : ℕ} (p : PauliOp m) :
    (negOne * p).phase = 2 + p.phase := by simp [mul_phase]

/-- Conjugating a target pair stabilizer `-I ⊗ Z_{2j} Z_{2j+1}` by bare `transversalCNOT (2 * n)`
yields `-Z_{2j} Z_{2j+1} ⊗ Z_{2j} Z_{2j+1}`. -/
theorem transversalCNOT_conj_block2_dualRailPairZ {n : ℕ} (j : Fin n) :
    transversalCNOT (2 * n) ∘ₗ (block2Pauli (2 * n) (dualRailPairZ j)).toLinearMap ∘ₗ
        transversalCNOT (2 * n) =
      (negOne * (block1Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
        block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)))).toLinearMap := by
  rw [transversalCNOT_conj_pauliOp]; congr 1
  refine PauliOp.ext ?_
    (funext_fin_add (fun i ↦ by simp [cnotConjPauli]) (fun i ↦ by simp [cnotConjPauli]))
    (funext_fin_add (fun i ↦ by simp [cnotConjPauli, dualRailPairZ_def])
      (fun i ↦ by simp [cnotConjPauli, dualRailPairZ_def]))
  have hpz : (pauliZ (evenIdx j) * pauliZ (oddIdx j)).phase = 0 := by simp [mul_phase]
  have hcnot : (cnotConjPauli (block2Pauli (2 * n) (dualRailPairZ j))).phase = 2 := by
    simp [cnotConjPauli]
  rw [hcnot, mul_negOne_phase, mul_block1_block2_phase, hpz]; decide

/-- Sign-flip identity under bare `transversalCNOT (2 * n)`: multiplying `-Z_{2j} Z_{2j+1} ⊗ I`
with `-Z_{2j} Z_{2j+1} ⊗ Z_{2j} Z_{2j+1}` produces `+I ⊗ Z_{2j} Z_{2j+1}` (phase `+1`). -/
theorem transversalCNOT_sign_flip_dualRailPairZ {n : ℕ} (j : Fin n) :
    block1Pauli (2 * n) (dualRailPairZ j) * (negOne *
        (block1Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
          block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)))) =
      block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) := by
  rw [dualRailPairZ_def, map_mul (block1Pauli (2 * n)), block1Pauli_negOne]
  set A := block1Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j))
  set B := block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j))
  have hsq1 : A * A = 1 := by
    dsimp [A]; rw [← map_mul, show (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
      (pauliZ (evenIdx j) * pauliZ (oddIdx j)) = 1 by ext <;> simp, map_one]
  calc (negOne * A) * (negOne * (A * B))
      = negOne * (A * negOne) * (A * B) := by group
    _ = negOne * (negOne * A) * (A * B) := by rw [← negOne_comm (2 * n + 2 * n) A]
    _ = (negOne * negOne) * (A * A) * B := by group
    _ = B := by rw [negOne_mul_self, hsq1, one_mul, one_mul]

/-- Binary vector `0101...01` in `Fin (2 * n) → ZMod 2` supported on `oddIdx j`. -/
def oddBitVec (n : ℕ) : Fin (2 * n) → ZMod 2 := fun m ↦ if Even m.1 then 0 else 1

/-- Definitional expansion of `oddBitVec`. -/
lemma oddBitVec_def (n : ℕ) : oddBitVec n = fun m ↦ if Even m.1 then 0 else 1 := by rfl

/-- Evaluation of `oddBitVec`. -/
@[simp, grind =] lemma oddBitVec_apply (n : ℕ) (m : Fin (2 * n)) :
    oddBitVec n m = if Even m.1 then 0 else 1 := by rfl

/-- `oddBitVec n` has order two in `Fin (2 * n) → ZMod 2`. -/
@[simp] lemma oddBitVec_add_self (n : ℕ) : oddBitVec n + oddBitVec n = 0 := by
  ext m; by_cases hm : Even m.1 <;> simp [hm, show (1 : ZMod 2) + 1 = 0 by decide]

/-- For any unshifted CSS code, `(dualRailCSS C).shift = oddBitVec n`. -/
@[simp] lemma dualRailCSS_shift_eq_oddBitVec {n : ℕ} {C : CSSCode n} (hshift : C.shift = 0) :
    (dualRailCSS C).shift = oddBitVec n := by ext m; simp [hshift]

/-- Target Pauli-$X$ correction `\prod_{j=1}^n X_{2j}` on `block2Idx (oddIdx j)`. -/
def evenTargetXCorrection (n : ℕ) : PauliOp (2 * n + 2 * n) :=
  block2Pauli (2 * n) (pauliXVec (oddBitVec n))

/-- Definitional expansion of `evenTargetXCorrection`. -/
lemma evenTargetXCorrection_def (n : ℕ) :
    evenTargetXCorrection n = block2Pauli (2 * n) (pauliXVec (oddBitVec n)) := by rfl

private lemma pauliX_block2Idx_eq {m : ℕ} (i : Fin m) :
    pauliX (block2Idx i) = block2Pauli m (pauliX i) :=
  PauliOp.ext rfl (funext_fin_add (fun _ ↦ by simp [block1Idx_ne_block2Idx]) (fun _ ↦ by simp))
    (funext_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp))

private lemma list_prod_pauliX_oddIdx_singleBlock {n : ℕ} :
    ∀ (l : List (Fin n)), l.Nodup →
      let P := (l.map fun j ↦ pauliX (oddIdx j)).prod
      P.phase = 0 ∧ (∀ m : Fin (2 * n), P.xVec m =
        ((!decide (Even m.1)) && decide (⟨m.1 / 2, by omega⟩ ∈ l))) ∧
        (∀ m : Fin (2 * n), P.zVec m = false)
  | [], _ => by simp
  | a :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rcases list_prod_pauliX_oddIdx_singleBlock l hnd.2 with ⟨ihp, ihx, ihz⟩
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_, fun m ↦ by simp [ihz m]⟩
    · have h0 : (Finset.univ.filter fun m : Fin (2 * n) ↦
          (pauliX (oddIdx a)).zVec m && ((l.map fun j ↦ pauliX (oddIdx j)).prod).xVec m).card =
          0 := by simp
      rw [mul_phase, h0, pauliX_phase, ihp]; simp
    · intro m; rw [mul_xVec, pauliX_xVec, ihx m]
      by_cases hm : Even m.1
      · simp [hm, show m ≠ oddIdx a from fun h ↦ not_even_oddIdx a (h ▸ hm)]
      · by_cases heq : (⟨m.1 / 2, by omega⟩ : Fin n) = a
        · have hmo : m = oddIdx a := Fin.ext (by
            rw [Nat.even_iff] at hm; have hv := congrArg Fin.val heq; dsimp at hv
            rw [oddIdx_val]; omega)
          subst hmo; simp [not_even_oddIdx, oddIdx_div_two, hnd.1]
        · simp [hm, show m ≠ oddIdx a from fun h ↦ heq (by subst h; simp), heq]

/-- Product decomposition
`evenTargetXCorrection n = \prod_j X_{\mathrm{block2}(\mathrm{oddIdx}\,j)}`. -/
theorem evenTargetXCorrection_eq_prod (n : ℕ) :
    evenTargetXCorrection n =
      ((List.finRange n).map fun j ↦ pauliX (block2Idx (oddIdx j))).prod := by
  have hmap : ((List.finRange n).map fun j ↦ pauliX (block2Idx (oddIdx j))).prod =
      block2Pauli (2 * n) ((List.finRange n).map fun j ↦ pauliX (oddIdx j)).prod := by
    simp_rw [pauliX_block2Idx_eq]
    change ((List.finRange n).map (block2Pauli (2 * n) ∘ fun j ↦ pauliX (oddIdx j))).prod = _
    rw [← List.map_map]; exact (map_list_prod (block2Pauli (2 * n)) _).symm
  rw [hmap, evenTargetXCorrection_def]; congr 1
  rcases list_prod_pauliX_oddIdx_singleBlock (List.finRange n) (List.nodup_finRange n) with
    ⟨hp, hx, hz⟩
  ext m
  · exact (pauliXVec_phase (oddBitVec n)).trans hp.symm
  · rw [hx m, pauliXVec_xVec]; by_cases hm : Even m.1 <;> simp [hm]
  · exact (pauliXVec_zVec (oddBitVec n) m).trans (hz m).symm

/-- Corrected logical transversal CNOT gate `(I ⊗ \prod_j X_{2j}) ∘ transversalCNOT (2 * n)`. -/
noncomputable def logicalTransversalCNOT (n : ℕ) :
    QuantumInformation.QubitSpace (2 * n + 2 * n) →ₗ[ℂ]
      QuantumInformation.QubitSpace (2 * n + 2 * n) :=
  (evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n)

/-- Definitional expansion of `logicalTransversalCNOT`. -/
lemma logicalTransversalCNOT_def (n : ℕ) :
    logicalTransversalCNOT n =
      (evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n) := by rfl

/-- Exact action of `logicalTransversalCNOT n` on computational basis kets indexed by `ZMod 2`
vectors, mapping `ket u₁ ⊗ ket u₂` to `ket u₁ ⊗ ket (u₁ + u₂ + oddBitVec n)`. -/
theorem logicalTransversalCNOT_tensorBlocks_ket {n : ℕ} (u₁ u₂ : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n
        (tensorBlocks (QuantumInformation.ket (zmod2ToBool (2 * n) u₁))
          (QuantumInformation.ket (zmod2ToBool (2 * n) u₂))) =
      tensorBlocks (QuantumInformation.ket (zmod2ToBool (2 * n) u₁))
        (QuantumInformation.ket (zmod2ToBool (2 * n) (u₁ + u₂ + oddBitVec n))) := by
  rw [logicalTransversalCNOT_def, LinearMap.comp_apply, transversalCNOT_tensorBlocks_ket,
    ← zmod2ToBool_add, evenTargetXCorrection_def, block2Pauli_toLinearMap_tensorBlocks]
  congr 1; rw [PauliOp.toLinearMap_ket]
  have h0 : (Finset.univ.filter fun m : Fin (2 * n) ↦
      (pauliXVec (oddBitVec n)).zVec m && zmod2ToBool (2 * n) (u₁ + u₂) m).card = 0 := by
    simp [pauliXVec_zVec]
  have hx : (fun m : Fin (2 * n) ↦
      xor (zmod2ToBool (2 * n) (u₁ + u₂) m) ((pauliXVec (oddBitVec n)).xVec m)) =
      zmod2ToBool (2 * n) (u₁ + u₂ + oddBitVec n) := by
    have hv : (pauliXVec (oddBitVec n)).xVec = zmod2ToBool (2 * n) (oddBitVec n) := rfl
    rw [hv, ← zmod2ToBool_add]
  rw [pauliXVec_phase, h0, hx, phaseFactor_zero, pow_zero, mul_one, one_smul]

private lemma evenTargetXCorrection_mul_self (n : ℕ) :
    evenTargetXCorrection n * evenTargetXCorrection n = 1 := by
  rw [evenTargetXCorrection_def, ← map_mul, ← pauliXVec_add, oddBitVec_add_self,
    pauliXVec_zero, map_one]

private lemma transversalCNOT_comm_evenTargetXCorrection (n : ℕ) :
    transversalCNOT (2 * n) ∘ₗ (evenTargetXCorrection n).toLinearMap =
      (evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n) := by
  apply LinearMap.ext; intro ψ
  have hc := DFunLike.congr_fun (transversalCNOT_conj_pauliOp (evenTargetXCorrection n))
    (transversalCNOT (2 * n) ψ)
  have h1 := DFunLike.congr_fun (transversalCNOT_comp_self (2 * n)) ψ
  have heq : cnotConjPauli (evenTargetXCorrection n) = evenTargetXCorrection n := by
    refine PauliOp.ext rfl
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli, evenTargetXCorrection_def])
        (fun _ ↦ by simp [cnotConjPauli, evenTargetXCorrection_def]))
      (funext_fin_add
        (fun _ ↦ by simp [cnotConjPauli, evenTargetXCorrection_def, pauliXVec_zVec])
        (fun _ ↦ by simp [cnotConjPauli, evenTargetXCorrection_def, pauliXVec_zVec]))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hc h1
  rw [heq, h1] at hc; exact hc

/-- `logicalTransversalCNOT n` is self-inverse. -/
@[simp] theorem logicalTransversalCNOT_comp_self (n : ℕ) :
    logicalTransversalCNOT n ∘ₗ logicalTransversalCNOT n = LinearMap.id := by
  rw [logicalTransversalCNOT_def]
  calc ((evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n)) ∘ₗ
        ((evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n))
      = (evenTargetXCorrection n).toLinearMap ∘ₗ
          ((transversalCNOT (2 * n) ∘ₗ (evenTargetXCorrection n).toLinearMap) ∘ₗ
            transversalCNOT (2 * n)) := by ext; rfl
    _ = ((evenTargetXCorrection n).toLinearMap ∘ₗ (evenTargetXCorrection n).toLinearMap) ∘ₗ
          (transversalCNOT (2 * n) ∘ₗ transversalCNOT (2 * n)) := by
          rw [transversalCNOT_comm_evenTargetXCorrection]; ext; rfl
    _ = LinearMap.id := by
          rw [transversalCNOT_comp_self, LinearMap.comp_id, ← Module.End.mul_eq_comp, ← map_mul,
            evenTargetXCorrection_mul_self, map_one]; rfl

private lemma fin_div_two_cases {n : ℕ} {m : Fin (2 * n)} {j : Fin n}
    (h : (⟨m.1 / 2, by omega⟩ : Fin n) = j) : m = evenIdx j ∨ m = oddIdx j := by
  have hv := congrArg Fin.val h; dsimp at hv
  rcases Nat.even_or_odd m.1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; exact Fin.ext (by rw [evenIdx_val]; omega)
  · right; exact Fin.ext (by rw [oddIdx_val]; omega)

private lemma foldr_alternating_apply {n : ℕ} :
    ∀ (l : List (Fin n)), l.Nodup →
      ∀ (ψ : QuantumInformation.QubitSpace (2 * n + 2 * n)) (y : Fin (2 * n + 2 * n) → Bool),
        (((l.map fun j ↦ cnotOp (block1Idx (evenIdx j)) (block2Idx (evenIdx j)) ∘ₗ
            c0notOp (block1Idx (oddIdx j)) (block2Idx (oddIdx j))).foldr
          (· ∘ₗ ·) LinearMap.id) ψ).ofLp y =
          ψ.ofLp (Fin.append (splitBlock1 y) (fun m ↦ if ⟨m.1 / 2, by omega⟩ ∈ l then
            xor (xor (splitBlock1 y m) (splitBlock2 y m)) (!decide (Even m.1))
            else splitBlock2 y m))
  | [], _, ψ, y => by
    simp only [List.map_nil, List.foldr_nil, LinearMap.id_apply, List.not_mem_nil, ↓reduceIte]
    exact (congrArg ψ.ofLp (append_splitBlocks y)).symm
  | j :: l, hnd, ψ, y => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, cnotOp_apply, c0notOp_apply]
    rw [foldr_alternating_apply l hnd.2]; apply congrArg ψ.ofLp
    have hce := block1Idx_ne_block2Idx (evenIdx j) (evenIdx j)
    have hco := block1Idx_ne_block2Idx (oddIdx j) (oddIdx j)
    have h1 : ∀ m, cnotPerm (block1Idx (evenIdx j)) (block2Idx (evenIdx j)) y (block1Idx m) =
        y (block1Idx m) := fun m ↦ by
      rw [cnotPerm_apply_ne hce, ite_eq_right (block1Idx_ne_block2Idx m _)]
    have h2 : ∀ m, c0notPerm (block1Idx (oddIdx j)) (block2Idx (oddIdx j))
        (cnotPerm (block1Idx (evenIdx j)) (block2Idx (evenIdx j)) y) (block1Idx m) =
        y (block1Idx m) := fun m ↦ by
      rw [c0notPerm_apply_ne hco, ite_eq_right (block1Idx_ne_block2Idx m _), h1]
    refine funext_fin_add (fun m ↦ ?_) fun m ↦ ?_
    · rw [append_block1Idx, append_block1Idx, splitBlock1_apply]; exact h2 m
    · simp only [append_block2Idx, splitBlock1_apply, splitBlock2_apply, List.mem_cons, h2]
      rw [c0notPerm_apply_ne hco, h1 (oddIdx j)]; simp_rw [cnotPerm_apply_ne hce]
      by_cases hmj : (⟨m.1 / 2, by omega⟩ : Fin n) = j
      · simp only [hmj, true_or, ↓reduceIte, hnd.1, block2Idx_inj]
        rcases fin_div_two_cases hmj with rfl | rfl
        · simp [evenIdx_ne_oddIdx]
        · simp only [not_even_oddIdx, decide_false, Bool.not_false, ↓reduceIte,
            (evenIdx_ne_oddIdx j j).symm]
          cases y (block1Idx (oddIdx j)) <;> cases y (block2Idx (oddIdx j)) <;> rfl
      · simp [hmj, show m ≠ evenIdx j from fun h ↦ hmj (by subst h; simp),
          show m ≠ oddIdx j from fun h ↦ hmj (by subst h; simp), block2Idx_inj]

/-- Alternating `CX` and `C_0 X` decomposition: `logicalTransversalCNOT n` equals the bitwise
composition applying `cnotOp` on `evenIdx j` and `c0notOp` on `oddIdx j` across `j : Fin n`. -/
theorem logicalTransversalCNOT_eq_alternating (n : ℕ) :
    logicalTransversalCNOT n =
      ((List.finRange n).map fun j ↦
        cnotOp (block1Idx (evenIdx j)) (block2Idx (evenIdx j)) ∘ₗ
          c0notOp (block1Idx (oddIdx j)) (block2Idx (oddIdx j))).foldr
        (· ∘ₗ ·) LinearMap.id := by
  apply LinearMap.ext; intro ψ; apply PiLp.ext; intro y
  rw [foldr_alternating_apply (List.finRange n) (List.nodup_finRange n),
    logicalTransversalCNOT_def, LinearMap.comp_apply, evenTargetXCorrection_def,
    PauliOp.toLinearMap_apply, transversalCNOT_apply]
  have hz2 : ∀ k, (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k = false :=
    forall_fin_add (fun _ ↦ by simp) (fun _ ↦ by simp [pauliXVec_zVec])
  have h0 : (Finset.univ.filter fun k : Fin (2 * n + 2 * n) ↦
      (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).zVec k &&
        xor (y k) ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec k)).card = 0 := by
    simp [hz2]
  have hp : (block2Pauli (2 * n) (pauliXVec (oddBitVec n))).phase = 0 :=
    (block2Pauli_phase _).trans (pauliXVec_phase _)
  rw [hp, h0, phaseFactor_zero, pow_zero, mul_one, one_mul]; apply congrArg ψ.ofLp
  refine funext_fin_add (fun _ ↦ by simp [transversalCNOTPerm_def]) fun m ↦ ?_
  simp only [transversalCNOTPerm_def, append_block2Idx, List.mem_finRange, ↓reduceIte,
    splitBlock1_apply, splitBlock2_apply, block2Pauli_xVec, append_block1Idx]
  have hxv : (pauliXVec (oddBitVec n)).xVec m = !decide (Even m.1) := by
    rw [pauliXVec_xVec]; by_cases hm : Even m.1 <;> simp [hm]
  rw [hxv]
  cases y (block1Idx m) <;> cases y (block2Idx m) <;> cases decide (Even m.1) <;> rfl

private lemma vanish_of_pairZ_fix {n : ℕ} {ψ : QuantumInformation.QubitSpace (2 * n)}
    (hpair : ∀ j : Fin n, (dualRailPairZ j).toLinearMap ψ = ψ)
    {x : Fin (2 * n) → Bool} {j : Fin n} (heq : x (evenIdx j) = x (oddIdx j)) :
    ψ.ofLp x = 0 := by
  have hcoord := congrArg (fun φ : QuantumInformation.QubitSpace (2 * n) ↦ φ.ofLp x) (hpair j)
  rw [PauliOp.toLinearMap_apply] at hcoord
  have hcard : (Finset.univ.filter fun m : Fin (2 * n) ↦
      (dualRailPairZ j).zVec m && xor (x m) ((dualRailPairZ j).xVec m)).card =
      (if x (evenIdx j) then 1 else 0) + (if x (oddIdx j) then 1 else 0) := by
    have h1 : (evenIdx j).1 / 2 = j.1 := by rw [evenIdx_val]; omega
    have h2 : (oddIdx j).1 / 2 = j.1 := by rw [oddIdx_val]; omega
    rw [Finset.card_filter, sum_fin_two_mul, Finset.sum_eq_single j]
    · simp [h1, h2]
    · intro i _ hij
      have hi1 : (evenIdx i).1 / 2 ≠ j.1 := fun h ↦ hij (Fin.ext (by rw [evenIdx_val] at h; omega))
      have hi2 : (oddIdx i).1 / 2 ≠ j.1 := fun h ↦ hij (Fin.ext (by rw [oddIdx_val] at h; omega))
      simp [hi1, hi2]
    · intro hbad; exact absurd (Finset.mem_univ j) hbad
  have hx' : (fun m : Fin (2 * n) ↦ xor (x m) ((dualRailPairZ j).xVec m)) = x := by ext; simp
  rw [dualRailPairZ_phase, phaseFactor_two, hcard, hx', heq] at hcoord
  have hpow : (-1 : ℂ) ^ ((if x (oddIdx j) then 1 else 0) +
      (if x (oddIdx j) then 1 else 0)) = 1 := by cases x (oddIdx j) <;> norm_num
  rw [hpow, mul_one] at hcoord
  exact (mul_eq_zero.mp (by linear_combination -hcoord : (2 : ℂ) * ψ.ofLp x = 0)).resolve_left
    two_ne_zero

private lemma pairZ_xor_odd_bit_eq_one (a b c d : Bool) (h1 : a ≠ b)
    (h2 : xor a (xor c false) ≠ xor b (xor d true)) :
    (if c then 1 else 0) + (if d then 1 else 0) = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Constant-excitation preservation: for any pair-stabilized states `ψ₁, ψ₂`,
`logicalTransversalCNOT n (tensorBlocks ψ₁ ψ₂)` lies in
`QuantumInformation.fixedWeightSubspace (2 * n + 2 * n) (2 * n)`. -/
theorem logicalTransversalCNOT_mem_fixedWeightSubspace_of_pairZ_fix {n : ℕ}
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace (2 * n)}
    (h₁ : ∀ j : Fin n, (dualRailPairZ j).toLinearMap ψ₁ = ψ₁)
    (h₂ : ∀ j : Fin n, (dualRailPairZ j).toLinearMap ψ₂ = ψ₂) :
    logicalTransversalCNOT n (tensorBlocks ψ₁ ψ₂) ∈
      QuantumInformation.fixedWeightSubspace (2 * n + 2 * n) (2 * n) := by
  rw [QuantumInformation.mem_fixedWeightSubspace_iff]; intro y hy; by_contra hnz
  rw [logicalTransversalCNOT_def, LinearMap.comp_apply, evenTargetXCorrection_def,
    PauliOp.toLinearMap_apply, transversalCNOT_apply] at hnz
  set y_in := transversalCNOTPerm fun k ↦
    xor (y k) ((block2Pauli (2 * n) (pauliXVec (oddBitVec n))).xVec k)
  have hprod : (tensorBlocks ψ₁ ψ₂).ofLp y_in ≠ 0 := fun h0 ↦ hnz (by rw [h0, mul_zero])
  rw [tensorBlocks_apply] at hprod
  have hs1 : splitBlock1 y_in = splitBlock1 y := by ext; simp [y_in, transversalCNOTPerm_def]
  have hs2 : ∀ m : Fin (2 * n), splitBlock2 y_in m =
      xor (splitBlock1 y m) (xor (splitBlock2 y m) (!decide (Even m.1))) := fun m ↦ by
    have hxv : (pauliXVec (oddBitVec n)).xVec m = !decide (Even m.1) := by
      rw [pauliXVec_xVec]; by_cases hm : Even m.1 <;> simp [hm]
    simp [y_in, transversalCNOTPerm_def, hxv]
  have hp1 : ∀ j : Fin n, splitBlock1 y (evenIdx j) ≠ splitBlock1 y (oddIdx j) :=
    fun j heq ↦ left_ne_zero_of_mul hprod (hs1 ▸ vanish_of_pairZ_fix h₁ heq)
  have hp2 : ∀ j : Fin n, splitBlock2 y_in (evenIdx j) ≠ splitBlock2 y_in (oddIdx j) :=
    fun j heq ↦ right_ne_zero_of_mul hprod (vanish_of_pairZ_fix h₂ heq)
  apply hy
  rw [QuantumInformation.qubitBitWeight_def, Finset.card_filter, sum_fin_two_block,
    sum_fin_two_mul, sum_fin_two_mul]
  have ht1 : ∀ j : Fin n,
      (if y (block1Idx (evenIdx j)) = true then 1 else 0) +
        (if y (block1Idx (oddIdx j)) = true then 1 else 0) = 1 := fun j ↦ by
    have hne := hp1 j; rw [splitBlock1_apply, splitBlock1_apply] at hne
    cases h1 : y (block1Idx (evenIdx j)) <;> cases h2 : y (block1Idx (oddIdx j)) <;> simp_all
  have ht2 : ∀ j : Fin n,
      (if y (block2Idx (evenIdx j)) = true then 1 else 0) +
        (if y (block2Idx (oddIdx j)) = true then 1 else 0) = 1 := fun j ↦ by
    have h2' := hp2 j
    rw [hs2 (evenIdx j), hs2 (oddIdx j)] at h2'
    simp only [even_evenIdx, not_even_oddIdx, decide_true, decide_false, Bool.not_true,
      Bool.not_false, splitBlock1_apply, splitBlock2_apply] at h2'
    exact pairZ_xor_odd_bit_eq_one _ _ _ _ (hp1 j) h2'
  simp_rw [ht1, ht2]; simp [two_mul]

/-- Constant-excitation preservation of `logicalTransversalCNOT n` on codewords of any two
dual-rail concatenated stabilizer codes. -/
theorem logicalTransversalCNOT_mem_fixedWeightSubspace {n : ℕ} (S₁ S₂ : StabilizerCode n)
    {ψ₁ ψ₂ : QuantumInformation.QubitSpace (2 * n)}
    (hψ₁ : ψ₁ ∈ (dualRailStabilizer S₁).codespace)
    (hψ₂ : ψ₂ ∈ (dualRailStabilizer S₂).codespace) :
    logicalTransversalCNOT n (tensorBlocks ψ₁ ψ₂) ∈
      QuantumInformation.fixedWeightSubspace (2 * n + 2 * n) (2 * n) :=
  logicalTransversalCNOT_mem_fixedWeightSubspace_of_pairZ_fix
    (fun j ↦ hψ₁ _ (dualRailPairZ_mem_dualRailStabilizer S₁ j))
    (fun j ↦ hψ₂ _ (dualRailPairZ_mem_dualRailStabilizer S₂ j))

/-- Logical CNOT action of `logicalTransversalCNOT n` on logical computational basis states of
`dualRailCSS C` when `C.shift = 0`. -/
theorem logicalTransversalCNOT_ketLogical {n : ℕ} {C : CSSCode n} (hshift : C.shift = 0)
    (u₁ u₂ : Fin (2 * n) → ZMod 2) :
    logicalTransversalCNOT n
        (tensorBlocks ((dualRailCSS C).ketLogical u₁) ((dualRailCSS C).ketLogical u₂)) =
      tensorBlocks ((dualRailCSS C).ketLogical u₁) ((dualRailCSS C).ketLogical (u₁ + u₂)) := by
  let C' := dualRailCSS C
  have hs : C'.shift = oddBitVec n := dualRailCSS_shift_eq_oddBitVec hshift
  change logicalTransversalCNOT n (tensorBlocks (C'.ketLogical u₁) (C'.ketLogical u₂)) =
    tensorBlocks (C'.ketLogical u₁) (C'.ketLogical (u₁ + u₂))
  have hbili : ∀ v₁ v₂ : Fin (2 * n) → ZMod 2,
      tensorBlocks (C'.ketLogical v₁) (C'.ketLogical v₂) =
        (((Real.sqrt (Nat.card C'.C₂ : ℝ))⁻¹ : ℂ) * ((Real.sqrt (Nat.card C'.C₂ : ℝ))⁻¹ : ℂ)) •
          ∑ c₁ : C'.C₂, ∑ c₂ : C'.C₂,
            tensorBlocks (QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + v₁ + c₁.1)))
              (QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + v₂ + c₂.1))) :=
    fun v₁ v₂ ↦ by
      rw [CSSCode.ketLogical_def, CSSCode.ketLogical_def, map_smul, map_smul,
        LinearMap.smul_apply, smul_smul]; congr 1
      have hs1 : tensorBlocks (∑ c₁ : C'.C₂,
          QuantumInformation.ket (zmod2ToBool (2 * n) (C'.shift + v₁ + c₁.1))) =
          ∑ c₁ : C'.C₂, tensorBlocks (QuantumInformation.ket (zmod2ToBool (2 * n)
            (C'.shift + v₁ + c₁.1))) := map_sum tensorBlocks _ _
      rw [hs1, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
  rw [hbili u₁ u₂, hbili u₁ (u₁ + u₂), map_smul]; congr 1; rw [map_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_; rw [map_sum]
  let e : C'.C₂ ≃ C'.C₂ :=
    { toFun := fun c₂ ↦ ⟨c₁.1 + c₂.1, C'.C₂.add_mem c₁.2 c₂.2⟩
      invFun := fun c₂ ↦ ⟨c₂.1 - c₁.1, C'.C₂.sub_mem c₂.2 c₁.2⟩
      left_inv := fun c₂ ↦ Subtype.ext (add_sub_cancel_left c₁.1 c₂.1)
      right_inv := fun c₂ ↦ Subtype.ext (add_sub_cancel c₁.1 c₂.1) }
  refine Finset.sum_equiv e (fun _ ↦ by simp) fun c₂ _ ↦ ?_
  rw [logicalTransversalCNOT_tensorBlocks_ket]
  apply congrArg (tensorBlocks _); apply congrArg QuantumInformation.ket
  change zmod2ToBool (2 * n)
      ((C'.shift + u₁ + c₁.1) + (C'.shift + u₂ + c₂.1) + oddBitVec n) =
    zmod2ToBool (2 * n) (C'.shift + (u₁ + u₂) + (c₁.1 + c₂.1))
  rw [hs]; congr 1
  calc (oddBitVec n + u₁ + c₁.1) + (oddBitVec n + u₂ + c₂.1) + oddBitVec n
      = (oddBitVec n + oddBitVec n) + oddBitVec n + (u₁ + u₂) + (c₁.1 + c₂.1) := by abel
    _ = oddBitVec n + (u₁ + u₂) + (c₁.1 + c₂.1) := by rw [oddBitVec_add_self, zero_add]

private lemma oddBitVec_conj_pairZ {n : ℕ} (j : Fin n) :
    pauliXVec (oddBitVec n) * (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
        pauliXVec (oddBitVec n) = dualRailPairZ j := by
  ext m
  · have h0 : ∀ a : PauliOp (2 * n), (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliXVec (oddBitVec n)).zVec k && a.xVec k).card = 0 := fun _ ↦ by simp [pauliXVec_zVec]
    have h1 : (Finset.univ.filter fun k : Fin (2 * n) ↦
        (pauliXVec (oddBitVec n) * (pauliZ (evenIdx j) * pauliZ (oddIdx j))).zVec k &&
          (pauliXVec (oddBitVec n)).xVec k).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨oddIdx j, ?_⟩
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_zVec, pauliXVec_zVec,
        pauliZ_zVec, pauliXVec_xVec, Bool.false_bne, Bool.and_eq_true, Finset.mem_singleton]
      constructor
      · rintro ⟨hkz, hkx⟩
        by_cases he : k = evenIdx j
        · subst he; simp at hkx
        · simpa [he] using hkz
      · rintro rfl; simp [(evenIdx_ne_oddIdx j j).symm]
    rw [mul_phase, mul_phase, h0, h1, pauliXVec_phase, mul_phase, pauliZ_phase, dualRailPairZ_phase]
    simp
  · simp [pauliXVec_xVec]
  · simp [pauliXVec_zVec, dualRailPairZ_def]

private lemma logicalTransversalCNOT_conj_pauliOp {n : ℕ} (P : PauliOp (2 * n + 2 * n)) :
    logicalTransversalCNOT n ∘ₗ P.toLinearMap ∘ₗ logicalTransversalCNOT n =
      (evenTargetXCorrection n * cnotConjPauli P * evenTargetXCorrection n).toLinearMap := by
  have h1 : logicalTransversalCNOT n ∘ₗ P.toLinearMap ∘ₗ logicalTransversalCNOT n =
      (evenTargetXCorrection n).toLinearMap ∘ₗ
        (transversalCNOT (2 * n) ∘ₗ P.toLinearMap ∘ₗ transversalCNOT (2 * n)) ∘ₗ
        (evenTargetXCorrection n).toLinearMap := by
    rw [logicalTransversalCNOT_def]; apply LinearMap.ext; intro ψ
    change (evenTargetXCorrection n).toLinearMap (transversalCNOT (2 * n) (P.toLinearMap
      (((evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n)) ψ))) = _
    rw [← transversalCNOT_comm_evenTargetXCorrection n]; rfl
  rw [h1, transversalCNOT_conj_pauliOp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    ← map_mul, ← map_mul, mul_assoc]

private lemma commute_evenTargetXCorrection_block1 {n : ℕ} (g : PauliOp (2 * n)) :
    Commute (evenTargetXCorrection n) (block1Pauli (2 * n) g) :=
  (commute_block1Pauli_block2Pauli g (pauliXVec (oddBitVec n))).symm

private lemma commute_evenTargetXCorrection_dualRailTau {n : ℕ} (g : PauliOp n) :
    Commute (evenTargetXCorrection n) (block2Pauli (2 * n) (dualRailTau n g)) := by
  rw [evenTargetXCorrection_eq_prod]
  refine Commute.list_prod_left _ _ fun p hp ↦ ?_
  rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
  rw [pauliX_block2Idx_eq, Commute, SemiconjBy, ← map_mul, ← map_mul,
    (commute_pauliX_oddIdx_dualRailTau i g).eq]

private lemma conj_evenTargetXCorrection_eq_self {n : ℕ} {Q : PauliOp (2 * n + 2 * n)}
    (hQ : Commute (evenTargetXCorrection n) Q) :
    evenTargetXCorrection n * Q * evenTargetXCorrection n = Q := by
  rw [hQ.eq, mul_assoc, evenTargetXCorrection_mul_self, mul_one]

/-- Conjugation of `X̄ ⊗ I`, `I ⊗ X̄`, `Z̄ ⊗ I`, `I ⊗ Z̄`, and two-block pair stabilizers by
`logicalTransversalCNOT n` implements the exact logical CNOT and preserves pair-stabilizer signs.
-/
theorem logicalTransversalCNOT_conj_logical {n : ℕ} (x z : Fin n → ZMod 2) :
    (logicalTransversalCNOT n ∘ₗ
        (block1Pauli (2 * n) (dualRailTau n (pauliXVec x))).toLinearMap ∘ₗ
        logicalTransversalCNOT n =
      (block1Pauli (2 * n) (dualRailTau n (pauliXVec x)) *
        block2Pauli (2 * n) (dualRailTau n (pauliXVec x))).toLinearMap) ∧
    (logicalTransversalCNOT n ∘ₗ
        (block2Pauli (2 * n) (dualRailTau n (pauliXVec x))).toLinearMap ∘ₗ
        logicalTransversalCNOT n =
      (block2Pauli (2 * n) (dualRailTau n (pauliXVec x))).toLinearMap) ∧
    (logicalTransversalCNOT n ∘ₗ
        (block1Pauli (2 * n) (dualRailTau n (pauliZVec z))).toLinearMap ∘ₗ
        logicalTransversalCNOT n =
      (block1Pauli (2 * n) (dualRailTau n (pauliZVec z))).toLinearMap) ∧
    (logicalTransversalCNOT n ∘ₗ
        (block2Pauli (2 * n) (dualRailTau n (pauliZVec z))).toLinearMap ∘ₗ
        logicalTransversalCNOT n =
      (block1Pauli (2 * n) (dualRailTau n (pauliZVec z)) *
        block2Pauli (2 * n) (dualRailTau n (pauliZVec z))).toLinearMap) ∧
    (∀ j : Fin n,
      logicalTransversalCNOT n ∘ₗ
          (block1Pauli (2 * n) (dualRailPairZ j)).toLinearMap ∘ₗ logicalTransversalCNOT n =
        (block1Pauli (2 * n) (dualRailPairZ j)).toLinearMap) ∧
    (∀ j : Fin n,
      logicalTransversalCNOT n ∘ₗ
          (block2Pauli (2 * n) (dualRailPairZ j)).toLinearMap ∘ₗ logicalTransversalCNOT n =
        (block1Pauli (2 * n) (dualRailPairZ j) *
          block2Pauli (2 * n) (dualRailPairZ j)).toLinearMap) := by
  have heq_cnot : ∀ {P Q : PauliOp (2 * n + 2 * n)}, cnotConjPauli P = Q →
      Commute (evenTargetXCorrection n) Q →
      logicalTransversalCNOT n ∘ₗ P.toLinearMap ∘ₗ logicalTransversalCNOT n = Q.toLinearMap := by
    intro P Q hPQ hQ
    rw [logicalTransversalCNOT_conj_pauliOp, hPQ, conj_evenTargetXCorrection_eq_self hQ]
  refine ⟨heq_cnot ?_ ((commute_evenTargetXCorrection_block1 _).mul_right
      (commute_evenTargetXCorrection_dualRailTau _)),
    heq_cnot ?_ (commute_evenTargetXCorrection_dualRailTau _),
    heq_cnot ?_ (commute_evenTargetXCorrection_block1 _),
    heq_cnot ?_ ((commute_evenTargetXCorrection_block1 _).mul_right
      (commute_evenTargetXCorrection_dualRailTau _)),
    fun j ↦ heq_cnot ?_ (commute_evenTargetXCorrection_block1 _), fun j ↦ ?_⟩
  · refine PauliOp.ext ?_
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli]) (fun _ ↦ by simp [cnotConjPauli]))
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli, pauliXVec_zVec])
        (fun _ ↦ by simp [cnotConjPauli, pauliXVec_zVec]))
    rw [mul_block1_block2_phase]
    simp [cnotConjPauli, pauliXVec_phase]
  · refine PauliOp.ext (by simp [cnotConjPauli])
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli]) (fun _ ↦ by simp [cnotConjPauli]))
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli, pauliXVec_zVec])
        (fun _ ↦ by simp [cnotConjPauli, pauliXVec_zVec]))
  · refine PauliOp.ext (by simp [cnotConjPauli])
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli, pauliZVec_xVec])
        (fun _ ↦ by simp [cnotConjPauli, pauliZVec_xVec]))
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli]) (fun _ ↦ by simp [cnotConjPauli]))
  · refine PauliOp.ext ?_
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli, pauliZVec_xVec])
        (fun _ ↦ by simp [cnotConjPauli, pauliZVec_xVec]))
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli]) (fun _ ↦ by simp [cnotConjPauli]))
    rw [mul_block1_block2_phase]
    simp [cnotConjPauli, pauliZVec_phase]
  · refine PauliOp.ext (by simp [cnotConjPauli])
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli]) (fun _ ↦ by simp [cnotConjPauli]))
      (funext_fin_add (fun _ ↦ by simp [cnotConjPauli]) (fun _ ↦ by simp [cnotConjPauli]))
  · have hc : logicalTransversalCNOT n ∘ₗ
        (block2Pauli (2 * n) (dualRailPairZ j)).toLinearMap ∘ₗ logicalTransversalCNOT n =
        (evenTargetXCorrection n).toLinearMap ∘ₗ
          (transversalCNOT (2 * n) ∘ₗ (block2Pauli (2 * n) (dualRailPairZ j)).toLinearMap ∘ₗ
            transversalCNOT (2 * n)) ∘ₗ (evenTargetXCorrection n).toLinearMap := by
      rw [logicalTransversalCNOT_def]; apply LinearMap.ext; intro ψ
      change (evenTargetXCorrection n).toLinearMap (transversalCNOT (2 * n)
        ((block2Pauli (2 * n) (dualRailPairZ j)).toLinearMap
          (((evenTargetXCorrection n).toLinearMap ∘ₗ transversalCNOT (2 * n)) ψ))) = _
      rw [← transversalCNOT_comm_evenTargetXCorrection n]; rfl
    rw [hc, transversalCNOT_conj_block2_dualRailPairZ, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, ← mul_assoc]; congr 1
    have hb1 : negOne * block1Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) =
        block1Pauli (2 * n) (dualRailPairZ j) := by
      rw [dualRailPairZ_def, (block1Pauli (2 * n)).map_mul negOne _, block1Pauli_negOne]
    have hb2 : evenTargetXCorrection n *
        block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
        evenTargetXCorrection n = block2Pauli (2 * n) (dualRailPairZ j) := by
      rw [evenTargetXCorrection_def, ← map_mul, ← map_mul, oddBitVec_conj_pairZ]
    calc evenTargetXCorrection n *
          (negOne * (block1Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
            block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)))) *
          evenTargetXCorrection n
        = (evenTargetXCorrection n * block1Pauli (2 * n) (dualRailPairZ j)) *
            block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
            evenTargetXCorrection n := by
              rw [← mul_assoc negOne, hb1, mul_assoc _ _ (block2Pauli _ _)]
      _ = block1Pauli (2 * n) (dualRailPairZ j) * (evenTargetXCorrection n *
            block2Pauli (2 * n) (pauliZ (evenIdx j) * pauliZ (oddIdx j)) *
            evenTargetXCorrection n) := by
              rw [(commute_evenTargetXCorrection_block1 _).eq]; group
      _ = block1Pauli (2 * n) (dualRailPairZ j) * block2Pauli (2 * n) (dualRailPairZ j) := by
            rw [hb2]

private lemma pauliOp_inv_eq_cube {m : ℕ} (p : PauliOp m) : p⁻¹ = p * (p * p) := by
  have hz4 : ∀ x y : ZMod 4, (x + x + 2 * y) + (x + x + 2 * y) = 0 := by decide
  have h4 : (p * p) * (p * p) = 1 := by
    ext j
    · have h0 : (Finset.univ.filter fun k : Fin m ↦ (p * p).zVec k && (p * p).xVec k).card = 0 :=
        by simp
      rw [mul_phase, h0, Nat.cast_zero, mul_zero, add_zero, mul_phase, one_phase]; exact hz4 _ _
    · simp
    · simp
  exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← mul_assoc, mul_assoc (p * p), h4])

private def conjStableSubgroup {m : ℕ}
    (U : QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace m)
    (hU : U ∘ₗ U = LinearMap.id) (H : Subgroup (PauliOp m)) : Subgroup (PauliOp m) :=
  have hmul : ∀ {p q : PauliOp m}, (∃ p' ∈ H, U ∘ₗ p.toLinearMap ∘ₗ U = p'.toLinearMap) →
      (∃ q' ∈ H, U ∘ₗ q.toLinearMap ∘ₗ U = q'.toLinearMap) →
      ∃ r' ∈ H, U ∘ₗ (p * q).toLinearMap ∘ₗ U = r'.toLinearMap := by
    rintro p q ⟨p', hp', hp_eq⟩ ⟨q', hq', hq_eq⟩; refine ⟨p' * q', H.mul_mem hp' hq', ?_⟩
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    apply LinearMap.ext; intro ψ
    have h1 := DFunLike.congr_fun hU (q.toLinearMap (U ψ))
    have e1 := DFunLike.congr_fun hp_eq (q'.toLinearMap ψ)
    have e2 := DFunLike.congr_fun hq_eq ψ
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 e1 e2 ⊢; rw [← h1, e2, e1]
  { carrier := { p | ∃ p' ∈ H, U ∘ₗ p.toLinearMap ∘ₗ U = p'.toLinearMap }
    one_mem' := ⟨1, H.one_mem, by rw [map_one, Module.End.one_eq_id, LinearMap.id_comp, hU]⟩
    mul_mem' := hmul
    inv_mem' := fun {p} hp ↦ by rw [pauliOp_inv_eq_cube]; exact hmul hp (hmul hp hp) }

/-- Two-block stabilizer subgroup generated by `block1Pauli` and `block2Pauli` stabilizers. -/
def twoBlockStabilizerSubgroup {m : ℕ} (S : StabilizerCode m) : Subgroup (PauliOp (m + m)) :=
  Subgroup.closure ((block1Pauli m) '' (S.subgroup : Set (PauliOp m)) ∪
    (block2Pauli m) '' (S.subgroup : Set (PauliOp m)))

/-- Conjugating any two-block stabilizer of `dualRailCSS C` (`C.shift = 0`) by
`logicalTransversalCNOT n` produces an operator in
`twoBlockStabilizerSubgroup (dualRailCSS C)`. -/
theorem logicalTransversalCNOT_preserves_twoBlockStabilizer {n : ℕ} {C : CSSCode n}
    (hshift : C.shift = 0) {s : PauliOp (2 * n + 2 * n)}
    (hs : s ∈ twoBlockStabilizerSubgroup (dualRailCSS C).toStabilizerCode) :
    ∃ s' ∈ twoBlockStabilizerSubgroup (dualRailCSS C).toStabilizerCode,
      logicalTransversalCNOT n ∘ₗ s.toLinearMap ∘ₗ logicalTransversalCNOT n = s'.toLinearMap := by
  let H := twoBlockStabilizerSubgroup (dualRailCSS C).toStabilizerCode
  let K := conjStableSubgroup (logicalTransversalCNOT n) (logicalTransversalCNOT_comp_self n) H
  suffices H ≤ K from this hs
  have hsh0 : ∀ h : Fin n → ZMod 2, shiftedPauliZVec 0 h = pauliZVec h := fun h ↦ by
    ext <;> simp [shiftedPauliZVec_phase, pauliZVec_phase, shiftedPauliZVec_xVec, pauliZVec_xVec,
      shiftedPauliZVec_zVec, pauliZVec_zVec]
  have hmem_X : ∀ a ∈ C.C₂,
      dualRailTau n (pauliXVec a) ∈ (dualRailCSS C).toStabilizerCode.subgroup := fun a ha ↦ by
    rw [dualRailCSS_toStabilizerCode]; exact dualRailTau_mem_dualRailStabilizer _
      ((C.mem_toStabilizerCode_iff _).mpr ⟨a, ha, 0, (Submodule.euclideanDual C.C₁).zero_mem,
        by simp⟩)
  have hmem_Z : ∀ h ∈ Submodule.euclideanDual C.C₁,
      dualRailTau n (pauliZVec h) ∈ (dualRailCSS C).toStabilizerCode.subgroup := fun h hh ↦ by
    rw [dualRailCSS_toStabilizerCode]; exact dualRailTau_mem_dualRailStabilizer _
      ((C.mem_toStabilizerCode_iff _).mpr ⟨0, C.C₂.zero_mem, h, hh, by simp [hshift, hsh0]⟩)
  have hmem_P : ∀ j : Fin n,
      dualRailPairZ j ∈ (dualRailCSS C).toStabilizerCode.subgroup := fun j ↦ by
    rw [dualRailCSS_toStabilizerCode]; exact dualRailPairZ_mem_dualRailStabilizer _ j
  have hsub : ∀ {b : PauliOp (2 * n) →* PauliOp (2 * n + 2 * n)},
      (∀ s ∈ (dualRailCSS C).toStabilizerCode.subgroup, b s ∈ H) →
      (∀ a ∈ C.C₂, b (dualRailTau n (pauliXVec a)) ∈ K) →
      (∀ h ∈ Submodule.euclideanDual C.C₁, b (dualRailTau n (pauliZVec h)) ∈ K) →
      (∀ j : Fin n, b (dualRailPairZ j) ∈ K) →
      (dualRailCSS C).toStabilizerCode.subgroup ≤ K.comap b := by
    intro b _ hbX hbZ hbP
    rw [dualRailCSS_toStabilizerCode, dualRailStabilizer_subgroup_def, Subgroup.closure_le]
    rintro g (⟨g₀, hg₀, rfl⟩ | ⟨j, rfl⟩)
    · change g₀ ∈ C.toStabilizerCode.subgroup at hg₀
      rw [CSSCode.mem_toStabilizerCode_iff, hshift] at hg₀
      rcases hg₀ with ⟨a, ha, h, hh, rfl⟩; rw [hsh0, map_mul]
      exact Subgroup.mul_mem _ (hbX a ha) (hbZ h hh)
    · exact hbP j
  change s ∈ H at hs
  have hle : H ≤ K := by
    dsimp [H]; rw [twoBlockStabilizerSubgroup, Subgroup.closure_le]
    rintro p (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact hsub (fun s hs ↦ Subgroup.subset_closure (Or.inl ⟨s, hs, rfl⟩))
        (fun a ha ↦ ⟨_, H.mul_mem (Subgroup.subset_closure (Or.inl ⟨_, hmem_X a ha, rfl⟩))
          (Subgroup.subset_closure (Or.inr ⟨_, hmem_X a ha, rfl⟩)),
          (logicalTransversalCNOT_conj_logical a 0).1⟩)
        (fun h hh ↦ ⟨_, Subgroup.subset_closure (Or.inl ⟨_, hmem_Z h hh, rfl⟩),
          (logicalTransversalCNOT_conj_logical 0 h).2.2.1⟩)
        (fun j ↦ ⟨_, Subgroup.subset_closure (Or.inl ⟨_, hmem_P j, rfl⟩),
          (logicalTransversalCNOT_conj_logical 0 0).2.2.2.2.1 j⟩) hg
    · exact hsub (fun s hs ↦ Subgroup.subset_closure (Or.inr ⟨s, hs, rfl⟩))
        (fun a ha ↦ ⟨_, Subgroup.subset_closure (Or.inr ⟨_, hmem_X a ha, rfl⟩),
          (logicalTransversalCNOT_conj_logical a 0).2.1⟩)
        (fun h hh ↦ ⟨_, H.mul_mem (Subgroup.subset_closure (Or.inl ⟨_, hmem_Z h hh, rfl⟩))
          (Subgroup.subset_closure (Or.inr ⟨_, hmem_Z h hh, rfl⟩)),
          (logicalTransversalCNOT_conj_logical 0 h).2.2.2.1⟩)
        (fun j ↦ ⟨_, H.mul_mem (Subgroup.subset_closure (Or.inl ⟨_, hmem_P j, rfl⟩))
          (Subgroup.subset_closure (Or.inr ⟨_, hmem_P j, rfl⟩)),
          (logicalTransversalCNOT_conj_logical 0 0).2.2.2.2.2 j⟩) hg
  exact hle

/-- Unsigned restriction of a two-block Pauli operator `E ∈ G_{m + m}` to block 1. -/
def block1SlicePauli {m : ℕ} (E : PauliOp (m + m)) : PauliOp m where
  phase := 0; xVec := splitBlock1 E.xVec; zVec := splitBlock1 E.zVec

/-- Unsigned restriction of a two-block Pauli operator `E ∈ G_{m + m}` to block 2. -/
def block2SlicePauli {m : ℕ} (E : PauliOp (m + m)) : PauliOp m where
  phase := 0; xVec := splitBlock2 E.xVec; zVec := splitBlock2 E.zVec

/-- Bitwise transversality: any two-qubit Pauli fault `E ∈ G_{m + m}` supported on a single
transversal qubit pair `{block1Idx i, block2Idx i}` has weight at most `1` on block 1 and weight
at most `1` on block 2. -/
theorem bitwise_transversal_fault_weight_le_one {m : ℕ} (E : PauliOp (m + m)) (i : Fin m)
    (hsupp : ∀ k : Fin (m + m), (E.xVec k || E.zVec k) = true →
      k = block1Idx i ∨ k = block2Idx i) :
    (block1SlicePauli E).weight ≤ 1 ∧ (block2SlicePauli E).weight ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [PauliOp.weight_def]
    refine (Finset.card_le_card (s := _) (t := {i}) fun j hj ↦ ?_).trans (by simp)
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
    rcases hsupp (block1Idx j) hj.2 with h1 | h2
    · exact block1Idx_injective h1
    · exact absurd h2 (block1Idx_ne_block2Idx j i)
  · rw [PauliOp.weight_def]
    refine (Finset.card_le_card (s := _) (t := {i}) fun j hj ↦ ?_).trans (by simp)
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]
    rcases hsupp (block2Idx j) hj.2 with h1 | h2
    · exact absurd h1.symm (block1Idx_ne_block2Idx i j)
    · exact block2Idx_injective h2

end TwoBlockTransversalCNOT

end Papers.arxiv_2507_10395
