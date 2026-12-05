module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.CountingBounds
import Mathlib.Tactic.LinearCombination

/-!
# Placed-Gate, Single-Qubit Clifford, and CZ-Edge Helpers for Lower Bounds

This module provides placed-gate normalization lemmas, single-qubit Clifford closure results
(`isCliffordUnitary_of_mem_singleQubitCliffordGroup`, `isCliffordUnitary_placeOne`,
`isCliffordUnitary_singleQubitLayer`), phase-equivalence congruence for single-qubit layers, and
the `czEdgeMat` edge-set representation of `CZ` layers, supporting `LowerBoundsCommute` and
`LowerBounds` for Section 4.3 of Cleve–Ding–Schaeffer (`arXiv:2510.04921`).
-/

public section

namespace Papers.arxiv_2510_04921

open Matrix Finset Cslib.Quantum Cslib.BitString

/-- Any placed 1-qubit gate has the same unitary matrix as `placeOne`. -/
theorem placedGate1_matrix_eq_placeOne {n : ℕ} (U : Gate 1) (wires : Fin 1 ↪ Fin n) :
    (PlacedGate.mk 1 U wires).matrix = (placeOne U (wires 0)).matrix := by
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply, placeOne_matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 1, wires i = j) → y j = x j) ↔
      (∀ j, j ≠ wires 0 → y j = x j) := by
    constructor
    · intro h j h0; apply h j; rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0] at h0; exact h0 rfl
    · intro h j hj; exact h j (fun h0 => hj ⟨0, h0.symm⟩)
  have hfny : (fun _ : Fin 1 => y (wires 0)) = y ∘ wires := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  have hfnx : (fun _ : Fin 1 => x (wires 0)) = x ∘ wires := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  simp only [hiff, hfny, hfnx]

/-- Any placed 2-qubit gate has the same unitary matrix as `placeTwo`. -/
theorem placedGate2_matrix_eq_placeTwo {n : ℕ} (U : Gate 2) (wires : Fin 2 ↪ Fin n) :
    (PlacedGate.mk 2 U wires).matrix =
      (placeTwo U (wires 0) (wires 1)
        (fun h => by have := wires.injective h; simp at this)).matrix := by
  apply Subtype.ext; ext y x
  rw [PlacedGate.matrix_apply, placeTwo_matrix_apply]
  have hiff : (∀ j, (¬∃ i : Fin 2, wires i = j) → y j = x j) ↔
      (∀ j, j ≠ wires 0 → j ≠ wires 1 → y j = x j) := by
    constructor
    · intro h j h0 h1; apply h j; rintro ⟨i, rfl⟩; fin_cases i <;> simp_all
    · intro h j hj; exact h j (fun h0 => hj ⟨0, h0.symm⟩) (fun h1 => hj ⟨1, h1.symm⟩)
  have hfny : (fun i : Fin 2 => y (if i = 0 then wires 0 else wires 1)) = y ∘ wires := by
    funext i; fin_cases i <;> rfl
  have hfnx : (fun i : Fin 2 => x (if i = 0 then wires 0 else wires 1)) = x ∘ wires := by
    funext i; fin_cases i <;> rfl
  simp only [hiff, hfny, hfnx]

/-- Placing a 1-qubit gate on qubit `0` of a 1-qubit register is the gate itself. -/
theorem placeOne_fin1 (U : Gate 1) : (placeOne U (0 : Fin 1)).matrix = U := by
  apply Subtype.ext; ext y x
  rw [placeOne_matrix_apply]
  have hoff : ∀ j : Fin 1, j ≠ 0 → y j = x j := fun j hj => absurd (Subsingleton.elim j 0) hj
  rw [ite_eq_left hoff]
  have hy : (fun _ : Fin 1 => y 0) = y := funext fun i => by rw [Subsingleton.elim i 0]
  have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hy, hx]

/-- Single-qubit Clifford gate `axisToZ p` satisfying `axisToZ p * p * (axisToZ p)⁻¹ = Z`. -/
noncomputable def axisToZ : PauliAxis → Gate 1
  | .Z => 1
  | .X => Gate.hadamard
  | .Y => Gate.hadamard * phaseS⁻¹

theorem axisToZ_Z : axisToZ .Z = 1 := by rfl
theorem axisToZ_X : axisToZ .X = Gate.hadamard := by rfl
theorem axisToZ_Y : axisToZ .Y = Gate.hadamard * phaseS⁻¹ := by rfl

theorem axisToZ_mem_singleQubitCliffordGroup (p : PauliAxis) :
    axisToZ p ∈ singleQubitCliffordGroup := by
  cases p with
  | Z => exact one_mem _
  | X => exact hadamard_mem_singleQubitCliffordGroup
  | Y =>
    exact mul_mem hadamard_mem_singleQubitCliffordGroup
      (inv_mem phaseS_mem_singleQubitCliffordGroup)

private theorem sum_fin1_bool_helper (f : (Fin 1 → Bool) → ℂ) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  congr 1

private theorem pauliString_fin1_eq_one :
    pauliString (0 : Fin 1 → Bool) 0 = 1 := by
  simp [pauliString, pauliXPow_zero, pauliZPow_zero]

private theorem pauliString_fin1_eq_not :
    pauliString (fun _ : Fin 1 => true) 0 = Gate.not.val := by
  have h1 : (fun _ : Fin 1 => true) = Pi.single (0 : Fin 1) true := by
    funext i; rw [Subsingleton.elim i 0]; simp
  rw [h1, ← pauliXBasis_eq_pauliString, pauliXBasis_eq_placeOne, placeOne_fin1]

private theorem pauliString_fin1_eq_pauliZ :
    pauliString (0 : Fin 1 → Bool) (fun _ : Fin 1 => true) = Gate.pauliZ.val := by
  have h1 : (fun _ : Fin 1 => true) = Pi.single (0 : Fin 1) true := by
    funext i; rw [Subsingleton.elim i 0]; simp
  rw [h1, ← pauliZBasis_eq_pauliString, pauliZBasis_eq_placeOne, placeOne_fin1]

private theorem pauliString_fin1_eq_not_mul_pauliZ :
    pauliString (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) =
      Gate.not.val * Gate.pauliZ.val := by
  rw [← pauliString_fin1_eq_not, ← pauliString_fin1_eq_pauliZ, pauliString_mul, zero_dotProduct,
    add_zero, zero_add]
  have hs0 : signVal (0 : Bool) = 1 := signVal_false
  simp [hs0]

private theorem isCliffordUnitary_hadamard : IsCliffordUnitary Gate.hadamard := by
  have hH_H : Gate.hadamard.valᴴ = Gate.hadamard⁻¹.val :=
    (star_eq_conjTranspose Gate.hadamard.val).symm
  have hH_X : Gate.hadamard.val * Gate.not.val * Gate.hadamard.valᴴ = Gate.pauliZ.val := by
    rw [hH_H]; exact congrArg Subtype.val hadamard_conj_not
  have hH_Z : Gate.hadamard.val * Gate.pauliZ.val * Gate.hadamard.valᴴ = Gate.not.val := by
    rw [hH_H]; exact congrArg Subtype.val hadamard_conj_pauliZ
  rw [isCliffordUnitary_iff]; intro a b
  have ha_eq : a = fun _ => a 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hb_eq : b = fun _ => b 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [ha_eq, hb_eq]
  cases ha0 : a 0 <;> cases hb0 : b 0
  · refine ⟨1, 0, 0, by norm_num, ?_⟩
    change Gate.hadamard.val * pauliString 0 0 * Gate.hadamard.valᴴ = _
    rw [pauliString_fin1_eq_one, Matrix.mul_one, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp Gate.hadamard.2
  · refine ⟨1, fun _ => true, 0, by norm_num, ?_⟩
    change Gate.hadamard.val * pauliString 0 (fun _ => true) * Gate.hadamard.valᴴ = _
    rw [pauliString_fin1_eq_pauliZ, pauliString_fin1_eq_not, one_smul, hH_Z]
  · refine ⟨1, 0, fun _ => true, by norm_num, ?_⟩
    change Gate.hadamard.val * pauliString (fun _ => true) 0 * Gate.hadamard.valᴴ = _
    rw [pauliString_fin1_eq_not, pauliString_fin1_eq_pauliZ, one_smul, hH_X]
  · refine ⟨-1, fun _ => true, fun _ => true, by norm_num, ?_⟩
    rw [pauliString_fin1_eq_not_mul_pauliZ]
    have hZX : Gate.pauliZ.val * Gate.not.val = (-1 : ℂ) • (Gate.not.val * Gate.pauliZ.val) := by
      rw [← pauliString_fin1_eq_not, ← pauliString_fin1_eq_pauliZ, pauliString_mul, pauliString_mul,
        zero_dotProduct, zero_add, add_zero]
      have hd1 : (fun _ : Fin 1 => true) ⬝ᵥ (fun _ : Fin 1 => true) = true := rfl
      have hs0 : signVal (0 : Bool) = 1 := signVal_false
      simp [hd1, hs0]
    calc Gate.hadamard.val * (Gate.not.val * Gate.pauliZ.val) * Gate.hadamard.valᴴ
        = (Gate.hadamard.val * Gate.not.val * Gate.hadamard.valᴴ) *
            (Gate.hadamard.val * Gate.pauliZ.val * Gate.hadamard.valᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Gate.hadamard.valᴴ Gate.hadamard.val,
            ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp Gate.hadamard.2,
            Matrix.one_mul]
      _ = Gate.pauliZ.val * Gate.not.val := by rw [hH_X, hH_Z]
      _ = (-1 : ℂ) • (Gate.not.val * Gate.pauliZ.val) := hZX

private theorem isCliffordUnitary_phaseS : IsCliffordUnitary phaseS := by
  have hS_H : phaseS.valᴴ = phaseS⁻¹.val :=
    (star_eq_conjTranspose phaseS.val).symm
  have hS_X : phaseS.val * Gate.not.val * phaseS.valᴴ =
      Complex.I • (Gate.not.val * Gate.pauliZ.val) := by
    rw [hS_H]; simpa [Submonoid.coe_mul] using congrArg Subtype.val phaseS_conj_not
  have hS_Z : phaseS.val * Gate.pauliZ.val * phaseS.valᴴ = Gate.pauliZ.val := by
    rw [hS_H]; exact congrArg Subtype.val phaseS_conj_pauliZ
  rw [isCliffordUnitary_iff]; intro a b
  have ha_eq : a = fun _ => a 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hb_eq : b = fun _ => b 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [ha_eq, hb_eq]
  cases ha0 : a 0 <;> cases hb0 : b 0
  · refine ⟨1, 0, 0, by norm_num, ?_⟩
    change phaseS.val * pauliString 0 0 * phaseS.valᴴ = _
    rw [pauliString_fin1_eq_one, Matrix.mul_one, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp phaseS.2
  · refine ⟨1, 0, fun _ => true, by norm_num, ?_⟩
    change phaseS.val * pauliString 0 (fun _ => true) * phaseS.valᴴ = _
    rw [pauliString_fin1_eq_pauliZ, one_smul, hS_Z]
  · refine ⟨Complex.I, fun _ => true, fun _ => true, by norm_num, ?_⟩
    change phaseS.val * pauliString (fun _ => true) 0 * phaseS.valᴴ = _
    rw [pauliString_fin1_eq_not, pauliString_fin1_eq_not_mul_pauliZ, hS_X]
  · refine ⟨Complex.I, fun _ => true, 0, by norm_num, ?_⟩
    rw [pauliString_fin1_eq_not_mul_pauliZ, pauliString_fin1_eq_not]
    have hZsq : Gate.pauliZ.val * Gate.pauliZ.val = 1 := by
      rw [← pauliString_fin1_eq_pauliZ, pauliString_mul_self, zero_dotProduct]
      have hs0 : signVal (0 : Bool) = 1 := signVal_false
      simp [hs0]
    calc phaseS.val * (Gate.not.val * Gate.pauliZ.val) * phaseS.valᴴ
        = (phaseS.val * Gate.not.val * phaseS.valᴴ) *
            (phaseS.val * Gate.pauliZ.val * phaseS.valᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc phaseS.valᴴ phaseS.val,
            ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp phaseS.2, Matrix.one_mul]
      _ = Complex.I • (Gate.not.val * Gate.pauliZ.val) * Gate.pauliZ.val := by
          rw [hS_X, hS_Z]
      _ = Complex.I • Gate.not.val := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, hZsq, Matrix.mul_one]

/-- Every gate in `singleQubitCliffordGroup` is a 1-qubit `IsCliffordUnitary`. -/
theorem isCliffordUnitary_of_mem_singleQubitCliffordGroup {U : Gate 1}
    (hU : U ∈ singleQubitCliffordGroup) : IsCliffordUnitary U := by
  rw [singleQubitCliffordGroup_eq_closure] at hU
  refine Subgroup.closure_induction ?_ (IsCliffordUnitary.one 1)
    (fun _ _ _ _ h1 h2 => h1.mul h2) (fun _ _ h => h.inv) hU
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact isCliffordUnitary_hadamard
  · exact isCliffordUnitary_phaseS

/-- Placing any 1-qubit Clifford unitary on wire `q` produces an `n`-qubit Clifford unitary. -/
theorem isCliffordUnitary_placeOne {n : ℕ} {U : Gate 1} (hU : IsCliffordUnitary U) (q : Fin n) :
    IsCliffordUnitary (placeOne U q).matrix := by
  rw [isCliffordUnitary_iff]
  intro a b
  rcases (isCliffordUnitary_iff.mp hU) (fun _ => a q) (fun _ => b q) with ⟨ζ, a1, b1, hζ, hconj1⟩
  let a' : Fin n → Bool := Function.update a q (a1 0)
  let b' : Fin n → Bool := Function.update b q (b1 0)
  refine ⟨ζ, a', b', hζ, ?_⟩
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  have houter : ∀ v : Fin n → Bool,
      ((placeOne U q).matrix.val * pauliString a b) y v * ((placeOne U q).matrix.valᴴ) v x =
      if ∀ k, k ≠ q → x k = v k then
        ((placeOne U q).matrix.val * pauliString a b) y v *
          (U.valᴴ (fun _ => v q) (fun _ => x q))
      else 0 := by
    intro v
    rw [conjTranspose_apply, placeOne_matrix_apply]
    by_cases h1 : ∀ k, k ≠ q → x k = v k
    · rw [ite_eq_left h1, ite_eq_left h1, conjTranspose_apply]
    · rw [ite_eq_right h1, ite_eq_right h1, star_zero, mul_zero]
  have hsum_upd : ∀ (x₀ : Fin n → Bool) (F : (Fin n → Bool) → ℂ),
      (∀ w, ¬(∀ k, k ≠ q → x₀ k = w k) → F w = 0) →
      ∑ w : Fin n → Bool, F w = ∑ t : Bool, F (Function.update x₀ q t) := by
    intro x₀ F hF
    let S : Finset (Fin n → Bool) := Finset.univ.filter fun w => ∀ k, k ≠ q → x₀ k = w k
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun w _ hw => hF w (by simpa [S] using hw))]
    let e : Bool ≃ S :=
      { toFun := fun t => ⟨Function.update x₀ q t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun k hk => (Function.update_of_ne hk t x₀).symm⟩⟩
        invFun := fun w => w.1 q
        left_inv := fun t => Function.update_self q t x₀
        right_inv := fun ⟨w, hw⟩ => Subtype.ext (by
          funext k; dsimp only; by_cases hkq : k = q
          · subst hkq; exact Function.update_self k (w k) x₀
          · rw [Function.update_of_ne hkq]; exact (Finset.mem_filter.mp hw).2 k hkq) }
    rw [← Finset.sum_coe_sort S F, ← Equiv.sum_comp e]
    rfl
  rw [hsum_upd x _ (fun v hv => by rw [houter v, ite_eq_right hv])]
  have hinner : ∀ t : Bool,
      ((placeOne U q).matrix.val * pauliString a b) y (Function.update x q t) =
        ∑ s : Bool,
          U.val (fun _ => y q) (fun _ => s) *
            pauliString a b (Function.update y q s) (Function.update x q t) := by
    intro t
    rw [Matrix.mul_apply]
    rw [hsum_upd y _ (fun u hu => by
      rw [placeOne_matrix_apply, ite_eq_right hu, zero_mul])]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [placeOne_matrix_apply, ite_eq_left (fun k hk => (Function.update_of_ne hk s y).symm),
      Function.update_self]
  have hH : ∀ t : Bool,
      ((placeOne U q).matrix.valᴴ) (Function.update x q t) x =
        U.valᴴ (fun _ => t) (fun _ => x q) := by
    intro t
    rw [conjTranspose_apply, placeOne_matrix_apply,
      ite_eq_left (fun k hk => (Function.update_of_ne hk t x).symm), Function.update_self,
      conjTranspose_apply]
  simp_rw [hinner, hH]
  by_cases hoff : ∀ k, k ≠ q → x k = y k + a k
  · have hdot_split : ∀ (c : Fin n → Bool) (z : Fin n → Bool),
        c ⬝ᵥ z = (∑ k ∈ Finset.univ.erase q, c k * z k) + c q * z q := by
      intro c z
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q), add_comm]
    have hps_eq : ∀ s t : Bool,
        pauliString a b (Function.update y q s) (Function.update x q t) =
          (signVal (∑ k ∈ Finset.univ.erase q, b k * x k) : ℂ) *
            pauliString (fun _ : Fin 1 => a q) (fun _ : Fin 1 => b q)
              (fun _ => s) (fun _ => t) := by
      intro s t
      rw [pauliString_apply, pauliString_apply]
      have hiff : Function.update x q t = Function.update y q s + a ↔
          (fun _ : Fin 1 => t) = (fun _ : Fin 1 => s) + (fun _ : Fin 1 => a q) := by
        constructor
        · intro heq; funext _; simpa using congrFun heq q
        · intro heq; funext k
          by_cases hkq : k = q
          · subst hkq; simpa using congrFun heq 0
          · simp [Function.update_of_ne hkq, hoff k hkq]
      by_cases hst : (fun _ : Fin 1 => t) = (fun _ : Fin 1 => s) + (fun _ : Fin 1 => a q)
      · rw [ite_eq_left (hiff.mpr hst), ite_eq_left hst, hdot_split b (Function.update x q t)]
        have herase : ∑ k ∈ Finset.univ.erase q, b k * Function.update x q t k =
            ∑ k ∈ Finset.univ.erase q, b k * x k :=
          Finset.sum_congr rfl fun k hk => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        have hdot1 : (fun _ : Fin 1 => b q) ⬝ᵥ (fun _ : Fin 1 => t) = b q * t := by
          simp [dotProduct]
        rw [herase, Function.update_self, hdot1]
        change (signVal (_ ^^ _) : ℂ) = _
        rw [signVal_xor, Complex.ofReal_mul]
      · rw [ite_eq_right (fun hc => hst (hiff.mp hc)), ite_eq_right hst, mul_zero]
    simp_rw [hps_eq]
    have hfac : (∑ t : Bool,
        (∑ s : Bool, U.val (fun _ => y q) (fun _ => s) *
          ((signVal (∑ k ∈ Finset.univ.erase q, b k * x k) : ℂ) *
            pauliString (fun _ : Fin 1 => a q) (fun _ : Fin 1 => b q)
              (fun _ => s) (fun _ => t))) *
        U.valᴴ (fun _ => t) (fun _ => x q)) =
        (signVal (∑ k ∈ Finset.univ.erase q, b k * x k) : ℂ) *
          (U.val * pauliString (fun _ : Fin 1 => a q) (fun _ : Fin 1 => b q) *
            U.valᴴ) (fun _ => y q) (fun _ => x q) := by
      simp only [Matrix.mul_apply, sum_fin1_bool_helper, Fintype.sum_bool]
      ring
    rw [hfac, hconj1, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
    have hiff' : x = y + a' ↔ (fun _ : Fin 1 => x q) = (fun _ : Fin 1 => y q) + a1 := by
      constructor
      · intro heq; funext i; rw [Subsingleton.elim i 0]
        simpa [a'] using congrFun heq q
      · intro heq; funext k
        by_cases hkq : k = q
        · subst hkq; simpa [a'] using congrFun heq 0
        · simp [a', Function.update_of_ne hkq, hoff k hkq]
    by_cases hxy : (fun _ : Fin 1 => x q) = (fun _ : Fin 1 => y q) + a1
    · rw [ite_eq_left (hiff'.mpr hxy), ite_eq_left hxy, hdot_split b' x]
      have herase : ∑ k ∈ Finset.univ.erase q, b' k * x k =
          ∑ k ∈ Finset.univ.erase q, b k * x k :=
        Finset.sum_congr rfl fun k hk => by
          simp [b', Function.update_of_ne (Finset.mem_erase.mp hk).1]
      have hdot1 : b1 ⬝ᵥ (fun _ : Fin 1 => x q) = b' q * x q := by
        simp [dotProduct, b']
      rw [herase, ← hdot1]
      change _ = ζ * (signVal (_ ^^ _) : ℂ)
      rw [signVal_xor, Complex.ofReal_mul]; ring
    · rw [ite_eq_right (fun hc => hxy (hiff'.mp hc)), ite_eq_right hxy, mul_zero, mul_zero]
  · have hnot' : x ≠ y + a' := by
      intro heq; apply hoff; intro k hkq
      simpa [a', Function.update_of_ne hkq] using congrFun heq k
    rw [ite_eq_right hnot', mul_zero]
    apply Finset.sum_eq_zero; intro t _
    have hzero : (∑ s : Bool, U.val (fun _ => y q) (fun _ => s) *
        pauliString a b (Function.update y q s) (Function.update x q t)) = 0 := by
      apply Finset.sum_eq_zero; intro s _
      have hne : Function.update x q t ≠ Function.update y q s + a := by
        intro heq; apply hoff; intro k hkq
        simpa [Function.update_of_ne hkq] using congrFun heq k
      rw [pauliString_apply, ite_eq_right hne, mul_zero]
    rw [hzero, zero_mul]

/-- Every `singleQubitLayer` of 1-qubit Clifford unitaries is an `n`-qubit Clifford unitary. -/
theorem isCliffordUnitary_singleQubitLayer {n : ℕ} (g : Fin n → Gate 1)
    (hg : ∀ q, IsCliffordUnitary (g q)) :
    IsCliffordUnitary (singleQubitLayer g).matrix := by
  have haux : ∀ L : List (Fin n),
      IsCliffordUnitary (Circuit.matrix (L.map fun q => placeOne (g q) q)) := by
    intro L; induction L with
    | nil => exact IsCliffordUnitary.one n
    | cons r rs ih =>
      simp only [List.map_cons, Circuit.matrix_cons]
      exact ih.mul (isCliffordUnitary_placeOne (hg r) r)
  rw [singleQubitLayer_eq]
  exact haux (List.finRange n)

theorem placeOne_upToPhase {n : ℕ} {U V : Gate 1} (h : UpToPhase U V) (q : Fin n) :
    UpToPhase (placeOne U q).matrix (placeOne V q).matrix := by
  rcases upToPhase_iff.mp h with ⟨c, hc, hUV⟩
  rw [upToPhase_iff]
  refine ⟨c, hc, ?_⟩
  ext y x
  simp only [placeOne_matrix_apply, Matrix.smul_apply, smul_eq_mul, hUV]
  by_cases hoff : ∀ k, k ≠ q → y k = x k <;> simp [hoff]

theorem singleQubitLayer_upToPhase {n : ℕ} {f g : Fin n → Gate 1}
    (h : ∀ q, UpToPhase (f q) (g q)) :
    UpToPhase (singleQubitLayer f).matrix (singleQubitLayer g).matrix := by
  have haux : ∀ L : List (Fin n),
      UpToPhase (Circuit.matrix (L.map fun q => placeOne (f q) q))
        (Circuit.matrix (L.map fun q => placeOne (g q) q)) := by
    intro L
    induction L with
    | nil => simp [UpToPhase.refl]
    | cons r rs ih =>
      simp only [List.map_cons, Circuit.matrix_cons]
      exact ih.mul (placeOne_upToPhase (h r) r)
  rw [singleQubitLayer_eq, singleQubitLayer_eq]
  exact haux (List.finRange n)

/-- Symmetric zero-diagonal binary adjacency matrix associated to an edge set `E`. -/
private def edgeAdjMat {n : ℕ} (E : Finset {p : Fin n × Fin n // p.1 < p.2}) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if h1 : i < j then if (⟨(i, j), h1⟩ : {p : Fin n × Fin n // p.1 < p.2}) ∈ E then 1 else 0
    else if h2 : j < i then if (⟨(j, i), h2⟩ : {p : Fin n × Fin n // p.1 < p.2}) ∈ E then 1 else 0
    else 0

/-- Product of `CZ` gates for an edge set `E : Finset {p : Fin n × Fin n // p.1 < p.2}`. -/
noncomputable def czEdgeMat {n : ℕ} (E : Finset {p : Fin n × Fin n // p.1 < p.2}) :
    unitaryGroup (Fin n → Bool) ℂ :=
  (czGraphLayer (edgeAdjMat E)).matrix

theorem czEdgeMat_empty (n : ℕ) :
    czEdgeMat (∅ : Finset {p : Fin n × Fin n // p.1 < p.2}) = 1 := by
  apply Subtype.ext; ext y x
  rw [czEdgeMat, czGraphLayer_matrix_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hemp : czGraphPairs (edgeAdjMat (∅ : Finset {p : Fin n × Fin n // p.1 < p.2})) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    have h := (mem_czGraphPairs _ p).mp hp
    simp [edgeAdjMat, h.1] at h
  simp [hemp]

theorem czEdgeMat_symmDiff_singleton {n : ℕ}
    (E : Finset {p : Fin n × Fin n // p.1 < p.2})
    (e : {p : Fin n × Fin n // p.1 < p.2}) :
    czEdgeMat E * (czPlaced e.1.1 e.1.2 (ne_of_lt e.2)).matrix =
      czEdgeMat (symmDiff E {e}) := by
  have hpairs : ∀ (F : Finset {p : Fin n × Fin n // p.1 < p.2}),
      (czGraphPairs (edgeAdjMat F)).toFinset = F.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro F; ext p
    simp only [List.mem_toFinset, mem_czGraphPairs, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hlt, hG⟩
      refine ⟨⟨p, hlt⟩, ?_, rfl⟩
      by_contra hnot
      simp [edgeAdjMat, hlt, hnot] at hG
    · rintro ⟨⟨q, hq⟩, hmem, rfl⟩
      exact ⟨hq, by simp [edgeAdjMat, hq, hmem]⟩
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, czEdgeMat, czEdgeMat, czGraphLayer_matrix_apply]
  rw [Finset.sum_eq_single x]
  · rw [czGraphLayer_matrix_apply, czPlaced_matrix_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, hpairs, Finset.prod_map, Function.Embedding.coeFn_mk]
      by_cases he : e ∈ E
      · have hsd : symmDiff E {e} = E.erase e := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hqe : q = e <;> simp [hqe, he]
        rw [hsd, ← Finset.mul_prod_erase E _ he, mul_comm ((signVal (y e.1.1 && y e.1.2) : ℂ)),
          mul_assoc]
        have hsq : (signVal (y e.1.1 && y e.1.2) : ℂ) *
            (if (y e.1.1 && y e.1.2) = true then -1 else 1) = 1 := by
          cases y e.1.1 <;> cases y e.1.2 <;> simp
        rw [hsq, mul_one]
      · have hsd : symmDiff E {e} = insert e E := by
          ext q; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hqe : q = e <;> simp [hqe, he]
        rw [hsd, Finset.prod_insert he, mul_comm]
        congr 1
        cases y e.1.1 <;> cases y e.1.2 <;> simp
    · simp [hyx]
  · intro z _ hz
    rw [czPlaced_matrix_apply, ite_eq_right hz, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem isCliffordUnitary_czEdgeMat {n : ℕ}
    (E : Finset {p : Fin n × Fin n // p.1 < p.2}) : IsCliffordUnitary (czEdgeMat E) := by
  have hsym : (edgeAdjMat E)ᵀ = edgeAdjMat E := by
    ext i j; simp only [Matrix.transpose_apply, edgeAdjMat, Matrix.of_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hnot : ¬(j < i) := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · simp
    · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt hgt)
      simp [hgt, hnot]
  have hdiag : ∀ i, edgeAdjMat E i i = 0 := fun i => by simp [edgeAdjMat]
  exact (hasSymplecticAction_czGraphLayer (edgeAdjMat E) hsym hdiag).isCliffordUnitary

end Papers.arxiv_2510_04921
