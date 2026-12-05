module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Giridhar, Philipp Vojta, Zohar
   Nussinov, Gerardo Ortiz, Andriy H. Nevidomskyy, "Algebraic Fusion in a (2+1)-dimensional
   Lattice Model with Generalized Symmetries", arXiv:2512.21436 (v1),
   https://arxiv.org/abs/2512.21436. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.CliffordGates

/-!
# Multi-Qubit Pauli-Word Conjugation Calculus

This module develops multi-qubit Pauli-$X$ and Pauli-$Z$ string products (`pauliXProd` and
`pauliZProd`) on `QuantumInformation.QubitSpace n` and proves exact `Unitary.conjStarAlgAut`
rules under Hadamard (`hadamardUnitary`), controlled-$Z$ (`czUnitary`), and controlled-$X$
(`cxUnitary`) gates, together with normal-form uniqueness (`pauliWord_inj`).
-/

public section

open QuantumInformation

namespace Papers.arxiv_2512_21436

section PauliWordCalculus

variable {n : ℕ}

private lemma symmDiff_empty_right {α : Type*} [DecidableEq α] (s : Finset α) :
    symmDiff s ∅ = s := by
  rw [← Finset.bot_eq_empty, symmDiff_bot]

lemma pauliXOp_commute (i j : Fin n) : Commute (pauliXOp i) (pauliXOp j) := by
  change pauliXOp i * pauliXOp j = pauliXOp j * pauliXOp i
  simp only [Module.End.mul_eq_comp]
  exact pauliXOp_comp_pauliXOp_comm i j

lemma pauliZOp_commute (i j : Fin n) : Commute (pauliZOp i) (pauliZOp j) := by
  change pauliZOp i * pauliZOp j = pauliZOp j * pauliZOp i
  simp only [Module.End.mul_eq_comp]
  exact pauliZOp_comp_pauliZOp_comm i j

lemma commute_half_one_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →ₗ[ℂ] H} (h : Commute A B) :
    Commute ((1 / 2 : ℂ) • (1 + A)) ((1 / 2 : ℂ) • (1 + B)) := by
  rw [Commute, SemiconjBy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, h.eq, add_assoc, add_left_comm]

lemma noncommProd_image {α β M : Type*} [DecidableEq β] [Monoid M]
    (s : Finset α) (g : α → β) (hg : Function.Injective g) (f : β → M)
    (comm : (↑(s.image g) : Set β).Pairwise (Function.onFun Commute f)) :
    (s.image g).noncommProd f comm = s.noncommProd (fun a ↦ f (g a))
      (fun _ ha₁ _ ha₂ hne ↦
        comm (Finset.mem_image_of_mem g ha₁) (Finset.mem_image_of_mem g ha₂) (hg.ne hne)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      calc (Finset.image g ∅).noncommProd f comm
          = (∅ : Finset β).noncommProd f (by simp) :=
            Finset.noncommProd_congr (Finset.image_empty g) (fun _ _ ↦ rfl) _
        _ = 1 := Finset.noncommProd_empty _ _
        _ = (∅ : Finset α).noncommProd (fun a ↦ f (g a)) _ := (Finset.noncommProd_empty _ _).symm
  | insert a s ha ih =>
      have ha' : g a ∉ s.image g := fun h ↦ ha (hg.mem_finset_image.mp h)
      have hcomm1 : (↑(s.image g) : Set β).Pairwise (Function.onFun Commute f) :=
        fun x hx y hy hxy ↦
          comm (Finset.mem_coe.mpr (Finset.image_insert g a s ▸ Finset.mem_insert_of_mem hx))
            (Finset.mem_coe.mpr (Finset.image_insert g a s ▸ Finset.mem_insert_of_mem hy))
            hxy
      have hcomm2 : (↑(insert (g a) (s.image g)) : Set β).Pairwise (Function.onFun Commute f) := by
        simpa [Finset.image_insert] using comm
      have hins := Finset.noncommProd_insert_of_notMem s a (fun b ↦ f (g b))
        (fun _ ha₁ _ ha₂ hne ↦
          comm (Finset.mem_image_of_mem g ha₁) (Finset.mem_image_of_mem g ha₂) (hg.ne hne)) ha
      calc (Finset.image g (insert a s)).noncommProd f comm
          = (insert (g a) (s.image g)).noncommProd f hcomm2 :=
            Finset.noncommProd_congr (Finset.image_insert _ _ _) (fun _ _ ↦ rfl) _
        _ = f (g a) * (s.image g).noncommProd f hcomm1 :=
            Finset.noncommProd_insert_of_notMem (s.image g) (g a) f hcomm2 ha'
        _ = f (g a) * s.noncommProd (fun b ↦ f (g b))
            (fun a₁ ha₁ a₂ ha₂ hne ↦
              comm (Finset.mem_image_of_mem g (Finset.mem_insert_of_mem ha₁))
                (Finset.mem_image_of_mem g (Finset.mem_insert_of_mem ha₂)) (hg.ne hne)) := by
            rw [ih hcomm1]
        _ = (insert a s).noncommProd (fun b ↦ f (g b)) _ := by
            rw [hins]

/-- Bitstring involution flipping all coordinates in `s : Finset (Fin n)`. -/
def flipSet (s : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if i ∈ s then !x i else x i

lemma flipSet_def (s : Finset (Fin n)) (x : Fin n → Bool) :
    flipSet s x = fun i ↦ if i ∈ s then !x i else x i := by
  rfl

@[simp, grind =]
lemma flipSet_apply (s : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    flipSet s x i = if i ∈ s then !x i else x i := by
  rfl

@[simp]
lemma flipSet_empty (x : Fin n → Bool) : flipSet (∅ : Finset (Fin n)) x = x := by
  ext i; simp

@[simp]
lemma flipSet_singleton (i : Fin n) (x : Fin n → Bool) :
    flipSet ({i} : Finset (Fin n)) x = bitFlip i x := by
  ext j
  by_cases hj : j = i <;> simp [hj, bitFlip_apply]

lemma flipSet_flipSet (s t : Finset (Fin n)) (x : Fin n → Bool) :
    flipSet s (flipSet t x) = flipSet (symmDiff s t) x := by
  ext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [Finset.mem_symmDiff, hs, ht]

lemma flipSet_involutive (s : Finset (Fin n)) : Function.Involutive (flipSet s) := by
  intro x
  rw [flipSet_flipSet, symmDiff_self, Finset.bot_eq_empty, flipSet_empty]

@[simp]
lemma flipSet_self (s : Finset (Fin n)) (x : Fin n → Bool) :
    flipSet s (flipSet s x) = x :=
  flipSet_involutive s x

private lemma flipSet_eq_iff (s : Finset (Fin n)) (y x : Fin n → Bool) :
    flipSet s y = x ↔ y = flipSet s x :=
  ⟨fun h ↦ by rw [← h, flipSet_self], fun h ↦ by rw [h, flipSet_self]⟩

/-- Multi-qubit Pauli-$X$ product $\prod_{i \in s} X_i$ on `QubitSpace n`. -/
def pauliXProd (s : Finset (Fin n)) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (flipSet s x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pauliXProd_def (s : Finset (Fin n)) (ψ : QubitSpace n) :
    pauliXProd s ψ = (WithLp.toLp 2 (fun x ↦ ψ.ofLp (flipSet s x)) : QubitSpace n) := by
  rfl

@[simp, grind =]
lemma pauliXProd_apply (s : Finset (Fin n)) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXProd s ψ).ofLp x = ψ.ofLp (flipSet s x) := by
  rfl

@[simp]
lemma pauliXProd_empty : pauliXProd (∅ : Finset (Fin n)) = 1 := by
  ext ψ x; rfl

@[simp]
lemma pauliXProd_singleton (i : Fin n) : pauliXProd ({i} : Finset (Fin n)) = pauliXOp i := by
  ext ψ x; simp

lemma pauliXProd_mul (s t : Finset (Fin n)) :
    pauliXProd s * pauliXProd t = pauliXProd (symmDiff s t) := by
  ext ψ x
  change (pauliXProd s (pauliXProd t ψ)).ofLp x = _
  simp [flipSet_flipSet, symmDiff_comm]

@[simp]
lemma pauliXProd_mul_self (s : Finset (Fin n)) : pauliXProd s * pauliXProd s = 1 := by
  rw [pauliXProd_mul, symmDiff_self, Finset.bot_eq_empty, pauliXProd_empty]

lemma pauliXProd_comm (s t : Finset (Fin n)) :
    pauliXProd s * pauliXProd t = pauliXProd t * pauliXProd s := by
  rw [pauliXProd_mul, pauliXProd_mul, symmDiff_comm]

lemma pauliXProd_ket (s : Finset (Fin n)) (x : Fin n → Bool) :
    pauliXProd s (ket x) = ket (flipSet s x) := by
  ext y
  simp [ket_apply, flipSet_eq_iff]

lemma pauliXProd_eq_noncommProd (s : Finset (Fin n)) :
    pauliXProd s = s.noncommProd pauliXOp (fun i _ j _ _ ↦ pauliXOp_commute i j) := by
  induction s using Finset.induction_on with
  | empty => exact pauliXProd_empty.trans (Finset.noncommProd_empty _ _).symm
  | insert a s ha ih =>
      have hsym : symmDiff ({a} : Finset (Fin n)) s = insert a s := by
        ext i; by_cases h : i = a <;> simp [Finset.mem_symmDiff, h, ha]
      have h1 : pauliXProd (insert a s) =
          pauliXOp a * s.noncommProd pauliXOp (fun i _ j _ _ ↦ pauliXOp_commute i j) := by
        rw [← hsym, ← pauliXProd_mul, pauliXProd_singleton, ih]
      have h2 := Finset.noncommProd_insert_of_notMem s a pauliXOp
        (fun i _ j _ _ ↦ pauliXOp_commute i j) ha
      exact h1.trans (by rw [h2])

/-- Multi-qubit Pauli-$Z$ product $\prod_{i \in s} Z_i$ on `QubitSpace n`. -/
def pauliZProd (s : Finset (Fin n)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ ∏ i ∈ s, bitSpin (x i))

lemma pauliZProd_def (s : Finset (Fin n)) :
    pauliZProd s = diagBasisOp (fun x ↦ ∏ i ∈ s, bitSpin (x i)) := by
  rfl

@[simp, grind =]
lemma pauliZProd_apply (s : Finset (Fin n)) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZProd s ψ).ofLp x = (∏ i ∈ s, (bitSpin (x i) : ℂ)) * ψ.ofLp x := by
  rw [pauliZProd_def, diagBasisOp_apply, Complex.ofReal_prod]

@[simp]
lemma pauliZProd_empty : pauliZProd (∅ : Finset (Fin n)) = 1 := by
  ext ψ x; simp

@[simp]
lemma pauliZProd_singleton (i : Fin n) : pauliZProd ({i} : Finset (Fin n)) = pauliZOp i := by
  ext ψ x; simp

lemma pauliZProd_mul (s t : Finset (Fin n)) :
    pauliZProd s * pauliZProd t = pauliZProd (symmDiff s t) := by
  classical
  ext ψ x
  change (pauliZProd s (pauliZProd t ψ)).ofLp x = _
  simp only [pauliZProd_apply]
  rw [← mul_assoc]
  congr 1
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
  congr 1
  have hsq : ∀ i ∈ s ∩ t, bitSpin (x i) * bitSpin (x i) = 1 := fun i _ ↦ bitSpin_mul_self _
  have hs : (∏ i ∈ s, bitSpin (x i)) =
      (∏ i ∈ s \ t, bitSpin (x i)) * ∏ i ∈ s ∩ t, bitSpin (x i) := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left : s ∩ t ⊆ s)]
    congr 1
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
  have ht : (∏ i ∈ t, bitSpin (x i)) =
      (∏ i ∈ t \ s, bitSpin (x i)) * ∏ i ∈ s ∩ t, bitSpin (x i) := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : s ∩ t ⊆ t)]
    congr 1
    exact Finset.prod_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hs, ht]
  calc ((∏ i ∈ s \ t, bitSpin (x i)) * ∏ i ∈ s ∩ t, bitSpin (x i)) *
        ((∏ i ∈ t \ s, bitSpin (x i)) * ∏ i ∈ s ∩ t, bitSpin (x i))
      = (∏ i ∈ s \ t, bitSpin (x i)) * (∏ i ∈ t \ s, bitSpin (x i)) *
          ∏ i ∈ s ∩ t, (bitSpin (x i) * bitSpin (x i)) := by
          rw [Finset.prod_mul_distrib]; ring
    _ = (∏ i ∈ s \ t, bitSpin (x i)) * (∏ i ∈ t \ s, bitSpin (x i)) := by
          rw [Finset.prod_congr rfl hsq, Finset.prod_const_one, mul_one]
    _ = ∏ i ∈ symmDiff s t, bitSpin (x i) := by
          rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]

@[simp]
lemma pauliZProd_mul_self (s : Finset (Fin n)) : pauliZProd s * pauliZProd s = 1 := by
  rw [pauliZProd_mul, symmDiff_self, Finset.bot_eq_empty, pauliZProd_empty]

lemma pauliZProd_comm (s t : Finset (Fin n)) :
    pauliZProd s * pauliZProd t = pauliZProd t * pauliZProd s := by
  rw [pauliZProd_mul, pauliZProd_mul, symmDiff_comm]

lemma pauliZProd_ket (s : Finset (Fin n)) (x : Fin n → Bool) :
    pauliZProd s (ket x) = (∏ i ∈ s, (bitSpin (x i) : ℂ)) • ket x := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [ket_apply, hy]

lemma pauliZProd_eq_noncommProd (s : Finset (Fin n)) :
    pauliZProd s = s.noncommProd pauliZOp (fun i _ j _ _ ↦ pauliZOp_commute i j) := by
  induction s using Finset.induction_on with
  | empty => exact pauliZProd_empty.trans (Finset.noncommProd_empty _ _).symm
  | insert a s ha ih =>
      have hsym : symmDiff ({a} : Finset (Fin n)) s = insert a s := by
        ext i; by_cases h : i = a <;> simp [Finset.mem_symmDiff, h, ha]
      have h1 : pauliZProd (insert a s) =
          pauliZOp a * s.noncommProd pauliZOp (fun i _ j _ _ ↦ pauliZOp_commute i j) := by
        rw [← hsym, ← pauliZProd_mul, pauliZProd_singleton, ih]
      have h2 := Finset.noncommProd_insert_of_notMem s a pauliZOp
        (fun i _ j _ _ ↦ pauliZOp_commute i j) ha
      exact h1.trans (by rw [h2])

lemma pauliXProd_mul_pauliZProd_comm (sx sz : Finset (Fin n)) :
    pauliXProd sx * pauliZProd sz =
      ((-1 : ℂ) ^ (sx ∩ sz).card) • (pauliZProd sz * pauliXProd sx) := by
  ext ψ x
  change (pauliXProd sx (pauliZProd sz ψ)).ofLp x =
    ((-1 : ℂ) ^ (sx ∩ sz).card) * (pauliZProd sz (pauliXProd sx ψ)).ofLp x
  simp only [pauliXProd_apply, pauliZProd_apply]
  rw [← mul_assoc]
  congr 1
  have hterm : ∀ i ∈ sz, (bitSpin (flipSet sx x i) : ℂ) =
      (if i ∈ sx then (-1 : ℂ) else 1) * (bitSpin (x i) : ℂ) := by
    intro i _
    by_cases hi : i ∈ sx <;> simp [hi, bitSpin_not]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  have hpow : (∏ i ∈ sz, if i ∈ sx then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (sx ∩ sz).card := by
    rw [Finset.prod_ite_mem, Finset.inter_comm, Finset.prod_const]
  rw [hpow]

private lemma pauliZProd_mul_pauliXProd_single_of_mem {sx : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ sx) : pauliZOp i * pauliXProd sx = - (pauliXProd sx * pauliZOp i) := by
  have h := pauliXProd_mul_pauliZProd_comm sx {i}
  have hinter : sx ∩ ({i} : Finset (Fin n)) = {i} := by ext j; simp [hi]
  rw [pauliZProd_singleton, hinter, Finset.card_singleton, pow_one, neg_one_smul] at h
  rw [h, neg_neg]

private lemma pauliZProd_mul_pauliXProd_single_of_not_mem {sx : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ sx) : pauliZOp i * pauliXProd sx = pauliXProd sx * pauliZOp i := by
  have h := pauliXProd_mul_pauliZProd_comm sx {i}
  have hinter : sx ∩ ({i} : Finset (Fin n)) = ∅ := by
    ext j; simp [hi]
  rw [pauliZProd_singleton, hinter, Finset.card_empty, pow_zero, one_smul] at h
  exact h.symm

private lemma hadamardUnitary_comm_pauliXProd {sx : Finset (Fin n)} {i : Fin n} (hi : i ∉ sx) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliXProd sx) = pauliXProd sx := by
  have h : (hadamardOp' i) ∘ₗ pauliXProd sx ∘ₗ (hadamardOp' i) = pauliXProd sx := by
    ext ψ x
    simp only [LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply', pauliXProd_apply,
      flipSet_apply, hi, ↓reduceIte, Function.update_self]
    have hflip : ∀ b : Bool, flipSet sx (Function.update x i b) =
        Function.update (flipSet sx x) i b := by
      intro b; ext j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    rw [hflip false, hflip true]
    have hinv := DFunLike.congr_fun (hadamardOp_comp_self' i) ψ
    have hx := congr_arg (fun v : QubitSpace n ↦ v.ofLp (flipSet sx x)) hinv
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      hadamardOp_apply', flipSet_apply, hi, ↓reduceIte, Function.update_self] at hx
    exact hx
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_hadamardUnitary, coe_hadamardUnitary]
  exact h

private lemma hadamardUnitary_comm_pauliZProd {sz : Finset (Fin n)} {i : Fin n} (hi : i ∉ sz) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliZProd sz) = pauliZProd sz := by
  have h : (hadamardOp' i) ∘ₗ pauliZProd sz ∘ₗ (hadamardOp' i) = pauliZProd sz := by
    ext ψ x
    simp only [LinearMap.coe_comp, Function.comp_apply, hadamardOp_apply', pauliZProd_apply]
    have hprod : ∀ b : Bool, (∏ j ∈ sz, (bitSpin (Function.update x i b j) : ℂ)) =
        ∏ j ∈ sz, (bitSpin (x j) : ℂ) := by
      intro b
      exact Finset.prod_congr rfl fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [Function.update_of_ne hji]
    rw [hprod false, hprod true]
    have hring : ∀ a b p c d : ℂ, a * (p * b + c * (p * d)) = p * (a * (b + c * d)) :=
      fun _ _ _ _ _ ↦ by ring
    rw [hring]
    congr 1
    have hinv := DFunLike.congr_fun (hadamardOp_comp_self' i) ψ
    have hx := congr_arg (fun v : QubitSpace n ↦ v.ofLp x) hinv
    rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, hadamardOp_apply',
      hadamardOp_apply', hadamardOp_apply'] at hx
    exact hx
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_hadamardUnitary, coe_hadamardUnitary]
  exact h

/-- Conjugation of `pauliXProd sx * pauliZProd sz` by `hadamardUnitary i`. -/
theorem conjStarAlgAut_hadamardUnitary_pauliWord (i : Fin n) (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (hadamardUnitary i) (pauliXProd sx * pauliZProd sz) =
      (if i ∈ sx ∧ i ∈ sz then (-1 : ℂ) else 1) •
        (pauliXProd (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sx {i} else sx) *
          pauliZProd (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sz {i} else sz)) := by
  have hsplit : ∀ (f : Finset (Fin n) → (QubitSpace n →ₗ[ℂ] QubitSpace n)),
      (∀ s t, f s * f t = f (symmDiff s t)) → ∀ (s : Finset (Fin n)),
      i ∈ s → f s = f {i} * f (s.erase i) := by
    intro f hf s hi
    rw [hf]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
  by_cases hx : i ∈ sx <;> by_cases hz : i ∈ sz
  · have hx0 : i ∉ sx.erase i := Finset.notMem_erase i sx
    have hz0 : i ∉ sz.erase i := Finset.notMem_erase i sz
    have hxsplit := hsplit pauliXProd pauliXProd_mul sx hx
    have hzsplit := hsplit pauliZProd pauliZProd_mul sz hz
    rw [pauliXProd_singleton] at hxsplit
    rw [pauliZProd_singleton] at hzsplit
    rw [hxsplit, hzsplit, map_mul, map_mul, map_mul,
      hadamardUnitary_comm_pauliXProd hx0, hadamardUnitary_comm_pauliZProd hz0,
      conjStarAlgAut_hadamardUnitary_pauliXOp, conjStarAlgAut_hadamardUnitary_pauliZOp]
    have hcommZ : pauliXProd (sx.erase i) * pauliXOp i = pauliXOp i * pauliXProd (sx.erase i) := by
      rw [← pauliXProd_singleton]; exact pauliXProd_comm _ _
    have hcommZ2 : pauliZOp i * pauliXProd (sx.erase i) =
        pauliXProd (sx.erase i) * pauliZOp i := pauliZProd_mul_pauliXProd_single_of_not_mem hx0
    have hZX : pauliZOp i * pauliXOp i = - (pauliXOp i * pauliZOp i) := by
      have h := anticommutatorOp_pauliXOp_pauliZOp_same i
      rw [anticommutatorOp_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
      exact eq_neg_of_add_eq_zero_right h
    have h1 : (if i ∈ sx ∧ i ∈ sz then (-1 : ℂ) else 1) = (-1 : ℂ) := by simp [hx, hz]
    have h2 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sx {i} else sx) = sx := by simp [hx, hz]
    have h3 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sz {i} else sz) = sz := by simp [hx, hz]
    rw [h1, h2, h3, neg_one_smul, hxsplit, hzsplit]
    calc (pauliZOp i * pauliXProd (sx.erase i)) * (pauliXOp i * pauliZProd (sz.erase i))
        = (pauliXProd (sx.erase i) * pauliZOp i) * (pauliXOp i * pauliZProd (sz.erase i)) := by
          rw [hcommZ2]
      _ = pauliXProd (sx.erase i) * (pauliZOp i * pauliXOp i) * pauliZProd (sz.erase i) := by
          simp only [mul_assoc]
      _ = pauliXProd (sx.erase i) * (-(pauliXOp i * pauliZOp i)) * pauliZProd (sz.erase i) := by
          rw [hZX]
      _ = -((pauliXProd (sx.erase i) * pauliXOp i) * (pauliZOp i * pauliZProd (sz.erase i))) := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((pauliXOp i * pauliXProd (sx.erase i)) * (pauliZOp i * pauliZProd (sz.erase i))) := by
          rw [hcommZ]
  · have hx0 : i ∉ sx.erase i := Finset.notMem_erase i sx
    have hsymX : symmDiff sx {i} = sx.erase i := by
      ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hx]
    rw [hsplit pauliXProd pauliXProd_mul sx hx, pauliXProd_singleton,
      map_mul, map_mul, conjStarAlgAut_hadamardUnitary_pauliXOp,
      hadamardUnitary_comm_pauliXProd hx0, hadamardUnitary_comm_pauliZProd hz]
    have hcomm : pauliZOp i * pauliXProd (sx.erase i) =
        pauliXProd (sx.erase i) * pauliZOp i := pauliZProd_mul_pauliXProd_single_of_not_mem hx0
    have h1 : (if i ∈ sx ∧ i ∈ sz then (-1 : ℂ) else 1) = 1 := by simp [hx, hz]
    have h2 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sx {i} else sx) = sx.erase i := by
      simp [hx, hz, hsymX]
    have h3 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sz {i} else sz) = symmDiff sz {i} := by
      simp [hx, hz]
    rw [h1, h2, h3, one_smul]
    calc (pauliZOp i * pauliXProd (sx.erase i)) * pauliZProd sz
        = (pauliXProd (sx.erase i) * pauliZOp i) * pauliZProd sz := by rw [hcomm]
      _ = pauliXProd (sx.erase i) * (pauliZProd {i} * pauliZProd sz) := by
          rw [pauliZProd_singleton, mul_assoc]
      _ = pauliXProd (sx.erase i) * pauliZProd (symmDiff sz {i}) := by
          rw [pauliZProd_mul, symmDiff_comm]
  · have hz0 : i ∉ sz.erase i := Finset.notMem_erase i sz
    have hsymZ : symmDiff sz {i} = sz.erase i := by
      ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hz]
    rw [hsplit pauliZProd pauliZProd_mul sz hz, pauliZProd_singleton,
      map_mul, map_mul, hadamardUnitary_comm_pauliXProd hx,
      conjStarAlgAut_hadamardUnitary_pauliZOp, hadamardUnitary_comm_pauliZProd hz0]
    have h1 : (if i ∈ sx ∧ i ∈ sz then (-1 : ℂ) else 1) = 1 := by simp [hx, hz]
    have h2 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sx {i} else sx) = symmDiff sx {i} := by
      simp [hx, hz]
    have h3 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sz {i} else sz) = sz.erase i := by
      simp [hx, hz, hsymZ]
    rw [h1, h2, h3, one_smul, ← mul_assoc, ← pauliXProd_singleton, pauliXProd_mul, symmDiff_comm]
  · have h1 : (if i ∈ sx ∧ i ∈ sz then (-1 : ℂ) else 1) = 1 := by simp [hx, hz]
    have h2 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sx {i} else sx) = sx := by simp [hx, hz]
    have h3 : (if (i ∈ sx) ≠ (i ∈ sz) then symmDiff sz {i} else sz) = sz := by simp [hx, hz]
    rw [h1, h2, h3, one_smul, map_mul,
      hadamardUnitary_comm_pauliXProd hx, hadamardUnitary_comm_pauliZProd hz]

private lemma czUnitary_comm_pauliZProd (a b : Fin n) (sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary a b) (pauliZProd sz) = pauliZProd sz := by
  have h : czOp' a b ∘ₗ pauliZProd sz ∘ₗ czOp' a b = pauliZProd sz := by
    rw [czOp_def', pauliZProd_def, ← LinearMap.comp_assoc,
      sub_eq_zero.mp (commutatorOp_diagBasisOp _ _), LinearMap.comp_assoc, ← czOp_def',
      czOp_comp_self', LinearMap.comp_id]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_czUnitary, coe_czUnitary]
  exact h

private lemma czUnitary_comm_pauliXProd {a b : Fin n} {sx : Finset (Fin n)}
    (ha : a ∉ sx) (hb : b ∉ sx) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary a b) (pauliXProd sx) = pauliXProd sx := by
  have h : czOp' a b ∘ₗ pauliXProd sx ∘ₗ czOp' a b = pauliXProd sx := by
    ext ψ x
    simp only [LinearMap.coe_comp, Function.comp_apply, czOp_apply', pauliXProd_apply,
      flipSet_apply, ha, hb, ↓reduceIte]
    cases x a <;> cases x b <;> simp
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_czUnitary, coe_czUnitary]
  exact h

/-- Conjugation of `pauliXProd sx * pauliZProd sz` by `czUnitary a b` for `a ≠ b`. -/
theorem conjStarAlgAut_czUnitary_pauliWord {a b : Fin n} (hab : a ≠ b) (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (czUnitary a b) (pauliXProd sx * pauliZProd sz) =
      (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) •
        (pauliXProd sx * pauliZProd (symmDiff
          (symmDiff sz (if a ∈ sx then {b} else ∅)) (if b ∈ sx then {a} else ∅))) := by
  have hsplit1 : ∀ (i : Fin n) (s : Finset (Fin n)), i ∈ s →
      pauliXProd s = pauliXOp i * pauliXProd (s.erase i) := by
    intro i s hi
    rw [← pauliXProd_singleton, pauliXProd_mul]
    congr 1; ext j; by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, hi]
  by_cases ha : a ∈ sx <;> by_cases hb : b ∈ sx
  · have ha0 : a ∉ (sx.erase a).erase b :=
      fun h ↦ Finset.notMem_erase a sx (Finset.erase_subset _ _ h)
    have hb0 : b ∉ (sx.erase a).erase b := Finset.notMem_erase b _
    have hbx : b ∈ sx.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hdecomp : pauliXProd sx =
        pauliXOp a * pauliXOp b * pauliXProd ((sx.erase a).erase b) := by
      rw [hsplit1 a sx ha, hsplit1 b (sx.erase a) hbx, mul_assoc]
    conv_lhs =>
      rw [map_mul, hdecomp, map_mul, map_mul, czUnitary_comm_pauliZProd,
        conjStarAlgAut_czUnitary_pauliXOp_left hab, conjStarAlgAut_czUnitary_pauliXOp_right hab,
        czUnitary_comm_pauliXProd ha0 hb0]
    have hZb : pauliZOp b * pauliXOp b = - (pauliXOp b * pauliZOp b) := by
      have h := anticommutatorOp_pauliXOp_pauliZOp_same b
      rw [anticommutatorOp_def, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at h
      exact eq_neg_of_add_eq_zero_right h
    have hZaXb : pauliZOp a * pauliXOp b = pauliXOp b * pauliZOp a := by
      simp only [Module.End.mul_eq_comp]
      exact (pauliXOp_comp_pauliZOp_comm hab.symm).symm
    have hcomm_Za : pauliZOp a * pauliXProd ((sx.erase a).erase b) =
        pauliXProd ((sx.erase a).erase b) * pauliZOp a :=
      pauliZProd_mul_pauliXProd_single_of_not_mem ha0
    have hcomm_Zb : pauliZOp b * pauliXProd ((sx.erase a).erase b) =
        pauliXProd ((sx.erase a).erase b) * pauliZOp b :=
      pauliZProd_mul_pauliXProd_single_of_not_mem hb0
    have h1 : (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) = (-1 : ℂ) := by simp [ha, hb]
    have h2 : (if a ∈ sx then ({b} : Finset (Fin n)) else ∅) = {b} := by simp [ha]
    have h3 : (if b ∈ sx then ({a} : Finset (Fin n)) else ∅) = {a} := by simp [hb]
    rw [h1, h2, h3, neg_one_smul]
    calc ((pauliXOp a * pauliZOp b) * (pauliZOp a * pauliXOp b) *
            pauliXProd ((sx.erase a).erase b)) * pauliZProd sz
        = (pauliXOp a * pauliZOp b * (pauliXOp b * pauliZOp a) *
            pauliXProd ((sx.erase a).erase b)) * pauliZProd sz := by
          rw [hZaXb]
      _ = (pauliXOp a * (pauliZOp b * pauliXOp b) * pauliZOp a *
            pauliXProd ((sx.erase a).erase b)) * pauliZProd sz := by
          simp only [mul_assoc]
      _ = -(pauliXOp a * pauliXOp b *
            (pauliZOp b * (pauliZOp a * pauliXProd ((sx.erase a).erase b))) * pauliZProd sz) := by
          rw [hZb]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(pauliXOp a * pauliXOp b *
            ((pauliZOp b * pauliXProd ((sx.erase a).erase b)) * pauliZOp a) * pauliZProd sz) := by
          rw [hcomm_Za, ← mul_assoc (pauliZOp b)]
      _ = -(pauliXOp a * pauliXOp b * pauliXProd ((sx.erase a).erase b) *
            (pauliZOp b * pauliZOp a * pauliZProd sz)) := by
          rw [hcomm_Zb]; simp only [mul_assoc]
      _ = -(pauliXProd sx * pauliZProd (symmDiff (symmDiff sz {b}) {a})) := by
          rw [← hdecomp, ← pauliZProd_singleton b, ← pauliZProd_singleton a,
            pauliZProd_mul, pauliZProd_mul]
          apply congr_arg Neg.neg
          apply congr_arg (pauliXProd sx * ·)
          apply congr_arg pauliZProd
          ext j
          by_cases hja : j = a <;> by_cases hjb : j = b <;>
            simp [Finset.mem_symmDiff, hja, hjb, hab, hab.symm]
  · have ha0 : a ∉ sx.erase a := Finset.notMem_erase a sx
    have hb0 : b ∉ sx.erase a := fun h ↦ hb (Finset.erase_subset _ _ h)
    conv_lhs =>
      rw [map_mul, hsplit1 a sx ha, map_mul, conjStarAlgAut_czUnitary_pauliXOp_left hab,
        czUnitary_comm_pauliXProd ha0 hb0, czUnitary_comm_pauliZProd]
    have hcomm : pauliZOp b * pauliXProd (sx.erase a) = pauliXProd (sx.erase a) * pauliZOp b :=
      pauliZProd_mul_pauliXProd_single_of_not_mem hb0
    have h1 : (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) = 1 := by simp [ha, hb]
    have h2 : (if a ∈ sx then ({b} : Finset (Fin n)) else ∅) = {b} := by simp [ha]
    have h3 : (if b ∈ sx then ({a} : Finset (Fin n)) else ∅) = ∅ := by simp [hb]
    rw [h1, h2, h3, one_smul, symmDiff_empty_right]
    calc ((pauliXOp a * pauliZOp b) * pauliXProd (sx.erase a)) * pauliZProd sz
        = (pauliXOp a * (pauliZOp b * pauliXProd (sx.erase a))) * pauliZProd sz := by
          simp only [mul_assoc]
      _ = (pauliXOp a * (pauliXProd (sx.erase a) * pauliZOp b)) * pauliZProd sz := by
          rw [hcomm]
      _ = (pauliXOp a * pauliXProd (sx.erase a)) * (pauliZOp b * pauliZProd sz) := by
          simp only [mul_assoc]
      _ = pauliXProd sx * pauliZProd (symmDiff sz {b}) := by
          rw [← hsplit1 a sx ha, ← pauliZProd_singleton b, pauliZProd_mul, symmDiff_comm]
  · have hb0 : b ∉ sx.erase b := Finset.notMem_erase b sx
    have ha0 : a ∉ sx.erase b := fun h ↦ ha (Finset.erase_subset _ _ h)
    conv_lhs =>
      rw [map_mul, hsplit1 b sx hb, map_mul, conjStarAlgAut_czUnitary_pauliXOp_right hab,
        czUnitary_comm_pauliXProd ha0 hb0, czUnitary_comm_pauliZProd]
    have hcomm1 : pauliZOp a * pauliXOp b = pauliXOp b * pauliZOp a := by
      simp only [Module.End.mul_eq_comp]
      exact (pauliXOp_comp_pauliZOp_comm hab.symm).symm
    have hcomm2 : pauliZOp a * pauliXProd (sx.erase b) = pauliXProd (sx.erase b) * pauliZOp a :=
      pauliZProd_mul_pauliXProd_single_of_not_mem ha0
    have h1 : (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) = 1 := by simp [ha, hb]
    have h2 : (if a ∈ sx then ({b} : Finset (Fin n)) else ∅) = ∅ := by simp [ha]
    have h3 : (if b ∈ sx then ({a} : Finset (Fin n)) else ∅) = {a} := by simp [hb]
    rw [h1, h2, h3, one_smul, symmDiff_empty_right]
    calc ((pauliZOp a * pauliXOp b) * pauliXProd (sx.erase b)) * pauliZProd sz
        = ((pauliXOp b * pauliZOp a) * pauliXProd (sx.erase b)) * pauliZProd sz := by
          rw [hcomm1]
      _ = (pauliXOp b * (pauliZOp a * pauliXProd (sx.erase b))) * pauliZProd sz := by
          rw [mul_assoc (pauliXOp b)]
      _ = (pauliXOp b * (pauliXProd (sx.erase b) * pauliZOp a)) * pauliZProd sz := by
          rw [hcomm2]
      _ = (pauliXOp b * pauliXProd (sx.erase b)) * (pauliZOp a * pauliZProd sz) := by
          simp only [mul_assoc]
      _ = pauliXProd sx * pauliZProd (symmDiff sz {a}) := by
          rw [← hsplit1 b sx hb, ← pauliZProd_singleton a, pauliZProd_mul, symmDiff_comm]
  · have h1 : (if a ∈ sx ∧ b ∈ sx then (-1 : ℂ) else 1) = 1 := by simp [ha, hb]
    have h2 : (if a ∈ sx then ({b} : Finset (Fin n)) else ∅) = ∅ := by simp [ha]
    have h3 : (if b ∈ sx then ({a} : Finset (Fin n)) else ∅) = ∅ := by simp [hb]
    rw [h1, h2, h3, one_smul, symmDiff_empty_right, symmDiff_empty_right,
      map_mul, czUnitary_comm_pauliXProd ha hb, czUnitary_comm_pauliZProd]

private lemma cxUnitary_comm_pauliXProd {c t : Fin n} {sx : Finset (Fin n)} (hc : c ∉ sx) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliXProd sx) = pauliXProd sx := by
  by_cases hct : c = t
  · subst hct
    have hid : (cxOp c c) = 1 := cxOp_same c
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_cxUnitary, coe_cxUnitary, hid]
    simp
  have h : cxOp c t ∘ₗ pauliXProd sx ∘ₗ cxOp c t = pauliXProd sx := by
    ext ψ x
    simp only [LinearMap.coe_comp, Function.comp_apply, cxOp_apply, pauliXProd_apply]
    have hbit : cnotBit c t (flipSet sx (cnotBit c t x)) = flipSet sx x := by
      ext j
      by_cases hj : j = t
      · rw [hj, cnotBit_eval hct]
        simp only [↓reduceIte, flipSet_apply, hc, cnotBit_eval hct, hct]
        by_cases ht : t ∈ sx <;> cases x t <;> cases x c <;> simp [ht]
      · simp [cnotBit_eval hct, hj]
    rw [hbit]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_cxUnitary, coe_cxUnitary]
  exact h

private lemma cxUnitary_comm_pauliZProd {c t : Fin n} {sz : Finset (Fin n)} (ht : t ∉ sz) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliZProd sz) = pauliZProd sz := by
  have h : cxOp c t ∘ₗ pauliZProd sz ∘ₗ cxOp c t = pauliZProd sz := by
    ext ψ x
    simp only [LinearMap.coe_comp, Function.comp_apply, cxOp_apply, pauliZProd_apply,
      cnotBit_cnotBit]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by
      have hjt : j ≠ t := fun h ↦ ht (h ▸ hj)
      by_cases hct : c = t
      · subst hct; simp
      · rw [cnotBit_eval hct]; simp [hjt]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_cxUnitary, coe_cxUnitary]
  exact h

/-- Conjugation of `pauliXProd sx * pauliZProd sz` by `cxUnitary c t` for `c ≠ t`. -/
theorem conjStarAlgAut_cxUnitary_pauliWord {c t : Fin n} (hct : c ≠ t)
    (sx sz : Finset (Fin n)) :
    Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliXProd sx * pauliZProd sz) =
      pauliXProd (symmDiff sx (if c ∈ sx then {t} else ∅)) *
        pauliZProd (symmDiff sz (if t ∈ sz then {c} else ∅)) := by
  have hxpart : Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliXProd sx) =
      pauliXProd (symmDiff sx (if c ∈ sx then {t} else ∅)) := by
    by_cases hc : c ∈ sx
    · have hdecomp : pauliXProd sx = pauliXOp c * pauliXProd (sx.erase c) := by
        rw [← pauliXProd_singleton, pauliXProd_mul]
        congr 1; ext j; by_cases hj : j = c <;> simp [Finset.mem_symmDiff, hj, hc]
      have hif : (if c ∈ sx then ({t} : Finset (Fin n)) else ∅) = {t} := by simp [hc]
      rw [hdecomp, map_mul, conjStarAlgAut_cxUnitary_pauliXOp_left hct,
        cxUnitary_comm_pauliXProd (Finset.notMem_erase c sx),
        ← pauliXProd_singleton c, ← pauliXProd_singleton t, mul_assoc, pauliXProd_mul,
        pauliXProd_mul, hif]
      congr 1
      ext j
      by_cases hjc : j = c <;> by_cases hjt : j = t <;>
        simp [Finset.mem_symmDiff, hjc, hjt, hc, hct, hct.symm]
    · simp [hc, symmDiff_empty_right, cxUnitary_comm_pauliXProd hc]
  have hzpart : Unitary.conjStarAlgAut ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n)
      (cxUnitary c t) (pauliZProd sz) =
      pauliZProd (symmDiff sz (if t ∈ sz then {c} else ∅)) := by
    by_cases ht : t ∈ sz
    · have hdecomp : pauliZProd sz = pauliZOp t * pauliZProd (sz.erase t) := by
        rw [← pauliZProd_singleton, pauliZProd_mul]
        congr 1; ext j; by_cases hj : j = t <;> simp [Finset.mem_symmDiff, hj, ht]
      have hif : (if t ∈ sz then ({c} : Finset (Fin n)) else ∅) = {c} := by simp [ht]
      rw [hdecomp, map_mul, conjStarAlgAut_cxUnitary_pauliZOp_right hct,
        cxUnitary_comm_pauliZProd (Finset.notMem_erase t sz),
        ← pauliZProd_singleton c, ← pauliZProd_singleton t, mul_assoc, pauliZProd_mul,
        pauliZProd_mul, hif]
      congr 1
      ext j
      by_cases hjc : j = c <;> by_cases hjt : j = t <;>
        simp [Finset.mem_symmDiff, hjc, hjt, ht, hct, hct.symm]
    · simp [ht, symmDiff_empty_right, cxUnitary_comm_pauliZProd ht]
  rw [map_mul, hxpart, hzpart]

/-- Uniqueness of `(sx, sz)` representation for `pauliXProd sx * pauliZProd sz`. -/
lemma pauliWord_inj {sx₁ sx₂ sz₁ sz₂ : Finset (Fin n)}
    (h : pauliXProd sx₁ * pauliZProd sz₁ = pauliXProd sx₂ * pauliZProd sz₂) :
    sx₁ = sx₂ ∧ sz₁ = sz₂ := by
  have hx : sx₁ = sx₂ := by
    have h0 := DFunLike.congr_fun h (ket (fun _ ↦ false))
    simp only [mul_apply_eq_comp, pauliZProd_ket, bitSpin_false, Complex.ofReal_one,
      Finset.prod_const_one, one_smul, pauliXProd_ket] at h0
    have hflip := ket_injective h0
    ext i
    have hi := congr_fun hflip i
    by_cases h1 : i ∈ sx₁ <;> by_cases h2 : i ∈ sx₂ <;> simp [h1, h2] at hi ⊢
  refine ⟨hx, ?_⟩
  subst hx
  have hz : pauliZProd sz₁ = pauliZProd sz₂ := by
    have h1 := congr_arg (fun T ↦ pauliXProd sx₁ * T) h
    simp only [← mul_assoc, pauliXProd_mul_self, one_mul] at h1
    exact h1
  ext i
  let ei : Fin n → Bool := fun j ↦ decide (j = i)
  have hi := DFunLike.congr_fun hz (ket ei)
  simp only [pauliZProd_ket] at hi
  have hscalar := congr_arg (fun v : QubitSpace n ↦ v.ofLp ei) hi
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hscalar
  have heval : ∀ (s : Finset (Fin n)),
      (∏ j ∈ s, (bitSpin (ei j) : ℂ)) = if i ∈ s then (-1 : ℂ) else 1 := by
    intro s
    have hterm : ∀ j ∈ s, (bitSpin (ei j) : ℂ) = if j = i then -1 else 1 := by
      intro j _
      by_cases hji : j = i <;> simp [ei, hji]
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq']
  rw [heval sz₁, heval sz₂] at hscalar
  by_cases h1 : i ∈ sz₁ <;> by_cases h2 : i ∈ sz₂ <;> simp [h1, h2] at hscalar ⊢
  · norm_num at hscalar
  · norm_num at hscalar

end PauliWordCalculus

end Papers.arxiv_2512_21436
