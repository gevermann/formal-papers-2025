module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sounak Bhowmik, Travis S. Humble, Himanshu
   Thapliyal, "Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks",
   arXiv:2507.08202, https://arxiv.org/abs/2507.08202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08202.Defs
public import Papers.arxiv_2507_08202.ClassANoiseInjector
public import Papers.arxiv_2507_08202.ClassBAncillaTrigger
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Class-C QuPT: Hadamard Implant and Quantum Fourier Transform over `ℤ₂ⁿ`

This module formalizes Section IV-C (`main.tex:200-228`, Fig. 5) of Bhowmik, Humble, and
Thapliyal, *Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks*
(`arXiv:2507.08202`).

## Main definitions

* `Papers.arxiv_2507_08202.bitDot` and `phaseFactor`: bitwise inner product `x · z` and
  Walsh-Hadamard phase factor `(-1)^{x · z}` (`main.tex:205, 207`).
* `Papers.arxiv_2507_08202.hadamardTensor`: the `n`-qubit Walsh-Hadamard unitary `H^{⊗ n}`
  realizing the QFT over `ℤ₂ⁿ`.
* `Papers.arxiv_2507_08202.hadamardLayerCircuit`: gate-level `Cslib.Quantum.Circuit n` placing
  `Cslib.Quantum.Gate.hadamard` on every wire `i : Fin n`.
* `Papers.arxiv_2507_08202.classCControlled`: ancilla-controlled Class-C implant
  `C(H^{⊗ n})` triggered by a Pauli-`X` gate on the ancilla (`main.tex:213-219`).

## Main results

* `Papers.arxiv_2507_08202.phaseFactor_eq_ite_even`: `(-1)^{x · z} = +1` when the number of
  shared `1`-bits is even and `-1` when odd (`main.tex:207`).
* `Papers.arxiv_2507_08202.hadamardLayerCircuit_matrix`: the gate-level Hadamard layer circuit
  realizes `hadamardTensor n`.
* `Papers.arxiv_2507_08202.hadamardLayer_eval_eq` and `hadamardLayer_eval_sum_ket`: exact
  Section IV-C displayed equation (`main.tex:205`)
  `H^{⊗ n} |ψ⟩ = 2^{-n/2} ∑_z (∑_x (-1)^{x · z} α_x) |z⟩`.
* `Papers.arxiv_2507_08202.hadamardTensor_conj_wirePauliZ` and
  `expectationVal_wirePauliZ_hadamard_ket`: `H^{⊗ n} Z_i H^{⊗ n} = X_i` and zeroing of Pauli-`Z`
  expectation on computational basis states.
* `Papers.arxiv_2507_08202.classC_benign_stealth`, `classC_triggered_eval`, and
  `classC_noiseless_distortion_vs_classAB`: strict noiseless separation between triggered Class-C
  and Class-A/B Trojans (`main.tex:201, 224-228`).
-/

public section

namespace Papers.arxiv_2507_08202

open Cslib.Quantum Cslib.BitString Matrix Finset
open scoped Kronecker

/-! ### Bitwise inner product and phase factor `(-1)^{x · z}` (`main.tex:205, 207`) -/

/-- Number of bit positions where both binary strings `x` and `z` equal `1` (`main.tex:207`). -/
def bitDot {n : ℕ} (x z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i && z i).card

/-- Walsh-Hadamard phase factor `(-1)^{x · z}` (`main.tex:205, 207`). -/
def phaseFactor {n : ℕ} (x z : Fin n → Bool) : ℂ :=
  (-1 : ℂ) ^ bitDot x z

/-- Parity characterization (`main.tex:207`): `(-1)^{x · z}` equals `+1` when the number of
positions containing `1` in both `x` and `z` is even, and `-1` otherwise. -/
theorem phaseFactor_eq_ite_even {n : ℕ} (x z : Fin n → Bool) :
    phaseFactor x z = if Even (bitDot x z) then 1 else -1 := by
  rw [phaseFactor]
  by_cases h : Even (bitDot x z)
  · rw [ite_eq_left h, h.neg_one_pow]
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- Symmetry of the phase factor: `(-1)^{x · z} = (-1)^{z · x}`. -/
theorem phaseFactor_comm {n : ℕ} (x z : Fin n → Bool) :
    phaseFactor x z = phaseFactor z x := by
  simp only [phaseFactor, bitDot, Bool.and_comm]

/-- Product factorization of the phase factor across coordinates. -/
theorem phaseFactor_eq_prod {n : ℕ} (x z : Fin n → Bool) :
    phaseFactor x z = ∏ i : Fin n, (if x i && z i then (-1 : ℂ) else 1) := by
  rw [phaseFactor, bitDot, ← Finset.prod_filter (p := fun i : Fin n ↦ x i && z i)
    (f := fun _ ↦ (-1 : ℂ))]
  simp only [Finset.prod_const]

/-- Connection with `Cslib.BitString.signVal`: `phaseFactor x z = signVal (x ⬝ᵥ z)`. -/
theorem phaseFactor_eq_signVal {n : ℕ} (x z : Fin n → Bool) :
    phaseFactor x z = (signVal (x ⬝ᵥ z) : ℂ) := by
  rw [phaseFactor_eq_prod, dotProduct, signVal_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbit : ∀ a b : Bool, (if a && b then (-1 : ℂ) else 1) = (signVal (a * b) : ℂ) := by
    intro a b
    cases a <;> cases b
    · change (1 : ℂ) = (signVal false : ℂ); simp [signVal_false]
    · change (1 : ℂ) = (signVal false : ℂ); simp [signVal_false]
    · change (1 : ℂ) = (signVal false : ℂ); simp [signVal_false]
    · change (-1 : ℂ) = (signVal true : ℂ); simp [signVal_true]
  exact hbit (x i) (z i)

/-- Phase factor against the all-zero string is `1`. -/
@[simp]
theorem phaseFactor_zero_left {n : ℕ} (z : Fin n → Bool) :
    phaseFactor (fun _ : Fin n ↦ false) z = 1 := by
  simp [phaseFactor, bitDot]

/-- Phase factor against the all-zero string on the right is `1`. -/
@[simp]
theorem phaseFactor_zero_right {n : ℕ} (x : Fin n → Bool) :
    phaseFactor x (fun _ : Fin n ↦ false) = 1 := by
  simp [phaseFactor, bitDot]

/-- Phase factors are real (`star = id`). -/
@[simp]
theorem star_phaseFactor {n : ℕ} (x z : Fin n → Bool) :
    star (phaseFactor x z) = phaseFactor x z := by
  simp [phaseFactor]

/-- Multiplicative character property over `ℤ₂ⁿ`:
`(-1)^{(x ⊕ y) · z} = (-1)^{x · z} (-1)^{y · z}`. -/
theorem phaseFactor_add_left {n : ℕ} (x y z : Fin n → Bool) :
    phaseFactor (x + y) z = phaseFactor x z * phaseFactor y z := by
  rw [phaseFactor_eq_prod, phaseFactor_eq_prod, phaseFactor_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (if (x i ^^ y i) && z i then (-1 : ℂ) else 1) = _
  cases x i <;> cases y i <;> cases z i <;> simp

/-- Character orthogonality on `ℤ₂ⁿ`: `∑_z (-1)^{x · z}` equals `2^n` if `x = 0` and `0`
otherwise. -/
theorem sum_phaseFactor {n : ℕ} (x : Fin n → Bool) :
    ∑ z : Fin n → Bool, phaseFactor x z =
      if x = fun _ ↦ false then (2 ^ n : ℂ) else 0 := by
  by_cases hx : x = fun _ ↦ false
  · subst hx
    simp only [ite_true, phaseFactor_zero_left, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_cast
  · rw [ite_eq_right hx]
    have hex : ∃ i : Fin n, x i = true := by
      by_contra hall
      push Not at hall
      apply hx
      ext i
      cases hxi : x i
      · rfl
      · exact absurd hxi (hall i)
    obtain ⟨i, hi⟩ := hex
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun z ↦ Function.update z i (!z i)
        invFun := fun z ↦ Function.update z i (!z i)
        left_inv := fun z ↦ by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun z ↦ by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have hsum : (∑ z : Fin n → Bool, phaseFactor x z) =
        ∑ z : Fin n → Bool, phaseFactor x (flip z) :=
      (Fintype.sum_equiv flip _ _ (fun _ ↦ rfl)).symm
    have hneg : ∀ z : Fin n → Bool, phaseFactor x (flip z) = -phaseFactor x z := by
      intro z
      rw [phaseFactor_eq_prod, phaseFactor_eq_prod]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, (if x j && flip z j then (-1 : ℂ) else 1) =
          ∏ j ∈ Finset.univ.erase i, (if x j && z j then (-1 : ℂ) else 1) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [flip, hji]
      rw [hrest]
      simp only [flip, Equiv.coe_fn_mk, Function.update_self, hi, Bool.true_and]
      cases z i <;> simp
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    have h2 : (2 : ℂ) * (∑ z : Fin n → Bool, phaseFactor x z) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Orthogonality of columns of the Walsh-Hadamard transform:
`∑_w (-1)^{y · w} (-1)^{x · w} = 2^n` if `y = x` and `0` otherwise. -/
theorem sum_phaseFactor_mul {n : ℕ} (y x : Fin n → Bool) :
    ∑ w : Fin n → Bool, phaseFactor y w * phaseFactor x w =
      if y = x then (2 ^ n : ℂ) else 0 := by
  have hrew : ∀ w : Fin n → Bool, phaseFactor y w * phaseFactor x w = phaseFactor (y + x) w :=
    fun w ↦ (phaseFactor_add_left y x w).symm
  simp_rw [hrew, sum_phaseFactor]
  have heq : (y + x = fun _ ↦ false) ↔ (y = x) := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      change (y i ^^ x i) = false at hi
      cases hyi : y i <;> cases hxi : x i <;> simp_all
    · intro h; subst h; ext i; change (y i ^^ y i) = false; cases y i <;> rfl
  exact if_congr heq rfl rfl

/-! ### `n`-qubit Hadamard tensor `H^{⊗ n}` and gate-level circuit (`main.tex:203-209`) -/

/-- The `n`-qubit Walsh-Hadamard unitary `H^{⊗ n}` (Quantum Fourier Transform over `ℤ₂ⁿ`,
`main.tex:203-205`). -/
noncomputable def hadamardTensor (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.of fun z x ↦ (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor x z, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, star_mul', star_phaseFactor, Complex.star_def,
      Complex.conj_ofReal]
    have hfactor : ∀ w : Fin n → Bool,
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor w y *
          ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor w x) =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * (phaseFactor y w * phaseFactor x w) := by
      intro w
      have hsq : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
      rw [phaseFactor_comm w y, phaseFactor_comm w x]
      calc
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor y w *
            ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor x w)
            = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
                (phaseFactor y w * phaseFactor x w) := by ring
        _ = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * (phaseFactor y w * phaseFactor x w) := by rw [hsq]
    simp_rw [hfactor, ← Finset.mul_sum, sum_phaseFactor_mul]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      calc
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * (2 ^ n : ℂ)
            = (((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [inv_mul_cancel₀ h2ne, Complex.ofReal_one]
    · simp [hyx]⟩

/-- Matrix entries of `hadamardTensor n`: `(H^{⊗ n})_{z,x} = 2^{-n/2} (-1)^{x · z}`. -/
theorem hadamardTensor_apply (n : ℕ) (z x : Fin n → Bool) :
    (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor x z := by
  rfl

/-- `H^{⊗ n}` is Hermitian (`(H^{⊗ n})† = H^{⊗ n}`). -/
theorem hadamardTensor_isHermitian (n : ℕ) :
    (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).IsHermitian := by
  ext z x
  simp only [Matrix.conjTranspose_apply, hadamardTensor_apply, star_mul', star_phaseFactor,
    Complex.star_def, Complex.conj_ofReal, phaseFactor_comm]

/-- `H^{⊗ n}` is involutive (`H^{⊗ n} * H^{⊗ n} = I`). -/
@[simp]
theorem hadamardTensor_mul_self (n : ℕ) :
    hadamardTensor n * hadamardTensor n = 1 := by
  apply Subtype.ext
  have hU : (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (hadamardTensor n).2
  rw [Submonoid.coe_mul, Submonoid.coe_one]
  conv_lhs => rhs; rw [← (hadamardTensor_isHermitian n).eq]
  exact hU

/-- Prefix of `k` Hadamard gates on wires `0, …, k - 1` of an `n`-qubit register. -/
private noncomputable def hadamardPrefix (n : ℕ) : (k : ℕ) → k ≤ n → Circuit n
  | 0, _ => []
  | k + 1, hk =>
      hadamardPrefix n k (Nat.le_of_succ_le hk) ++
        [PlacedGate.mk 1 Gate.hadamard (singleWireEmb ⟨k, hk⟩)]

private theorem hadamardPrefix_matrix_apply (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (z x : Fin n → Bool),
      ((hadamardPrefix n k hk).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z x =
        if ∀ j : Fin n, k ≤ j.val → z j = x j then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
            ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
              (if z j && x j then (-1 : ℂ) else 1)
        else 0
  | 0, hk, z, x => by
    simp only [hadamardPrefix, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply, pow_zero,
      one_mul]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < 0) = ∅ := by
      ext j; simp
    rw [hfilt, Finset.prod_empty]
    have hiff : (z = x) ↔ (∀ j : Fin n, 0 ≤ j.val → z j = x j) := by
      simp [funext_iff]
    exact if_congr hiff rfl rfl
  | k + 1, hk, z, x => by
    let gk : PlacedGate n := PlacedGate.mk 1 Gate.hadamard (singleWireEmb ⟨k, hk⟩)
    have hmat : (hadamardPrefix n (k + 1) hk).matrix =
        gk.matrix * (hadamardPrefix n k (Nat.le_of_succ_le hk)).matrix := by
      simp [hadamardPrefix, gk, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil]
    rw [hmat, Submonoid.coe_mul, Matrix.mul_apply]
    let w0 : Fin n → Bool := Function.update z ⟨k, hk⟩ (x ⟨k, hk⟩)
    rw [Finset.sum_eq_single w0]
    · have hgk_cond : ∀ j : Fin n, (¬∃ i : Fin 1, gk.wires i = j) → z j = w0 j := by
        intro j hj
        have hjk : j ≠ ⟨k, hk⟩ := fun heq ↦ hj ⟨0, by simp [gk, heq]⟩
        simp [w0, hjk]
      have hgk_val : (gk.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) z w0 =
          (if z ⟨k, hk⟩ && x ⟨k, hk⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        rw [PlacedGate.matrix_apply, ite_eq_left hgk_cond]
        simp [gk, Gate.hadamard_apply, w0]
      rw [hgk_val, hadamardPrefix_matrix_apply n k (Nat.le_of_succ_le hk) w0 x]
      have hcond_iff : (∀ j : Fin n, k ≤ j.val → w0 j = x j) ↔
          (∀ j : Fin n, k + 1 ≤ j.val → z j = x j) := by
        constructor
        · intro h j hj
          have hjk : j ≠ ⟨k, hk⟩ := fun heq ↦ by
            have := congrArg Fin.val heq; simp at this; omega
          have hw : w0 j = z j := by simp [w0, hjk]
          rw [← hw]
          exact h j (by omega)
        · intro h j hj
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk; simp [w0]
          · have hlt : k + 1 ≤ j.val := by
              have hne : j.val ≠ k := fun heq ↦ hjk (Fin.ext heq)
              omega
            have hw : w0 j = z j := by simp [w0, hjk]
            rw [hw]
            exact h j hlt
      by_cases hcond : ∀ j : Fin n, k + 1 ≤ j.val → z j = x j
      · rw [ite_eq_left (hcond_iff.mpr hcond), ite_eq_left hcond]
        have hprod_eq :
            ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
              (if w0 j && x j then (-1 : ℂ) else 1) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k),
              (if z j && x j then (-1 : ℂ) else 1) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hlt : j.val < k := (Finset.mem_filter.mp hj).2
          have hjk : j ≠ ⟨k, hk⟩ := fun heq ↦ by
            have := congrArg Fin.val heq; simp at this; omega
          simp [w0, hjk]
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin n ↦ j.val < k)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨k, hk⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ j.val < k) := by
          simp
        rw [hprod_eq, hfilt, Finset.prod_insert hnotmem, pow_succ]
        ring
      · rw [ite_eq_right (mt hcond_iff.mp hcond), ite_eq_right hcond, mul_zero]
    · intro w _ hw
      by_cases hcond1 : ∀ j : Fin n, (¬∃ i : Fin 1, gk.wires i = j) → z j = w j
      · by_cases hcond2 : ∀ j : Fin n, k ≤ j.val → w j = x j
        · exfalso
          apply hw
          ext j
          by_cases hjk : j = ⟨k, hk⟩
          · subst hjk
            simp only [w0, Function.update_self]
            exact hcond2 ⟨k, hk⟩ (le_refl k)
          · have hnot : ¬∃ i : Fin 1, gk.wires i = j := by
              rintro ⟨i, hi⟩
              simp only [gk, singleWireEmb_apply] at hi
              exact hjk hi.symm
            simp only [w0, Function.update_of_ne hjk]
            exact (hcond1 j hnot).symm
        · rw [hadamardPrefix_matrix_apply n k (Nat.le_of_succ_le hk) w x, ite_eq_right hcond2,
            mul_zero]
      · rw [PlacedGate.matrix_apply, ite_eq_right hcond1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Gate-level Class-C Hadamard layer `H^{⊗ n}` placing `Cslib.Quantum.Gate.hadamard` on every
wire `0, …, n - 1` (`main.tex:203`). -/
noncomputable def hadamardLayerCircuit (n : ℕ) : Circuit n :=
  hadamardPrefix n n (le_refl n)

/-- Helper relating `(√2)^n` and `√(2^n)`. -/
private theorem sqrt_two_pow (n : ℕ) : Real.sqrt 2 ^ n = Real.sqrt (2 ^ n : ℝ) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by positivity)]

/-- The gate-level Hadamard layer circuit realizes `hadamardTensor n`. -/
theorem hadamardLayerCircuit_matrix (n : ℕ) :
    (hadamardLayerCircuit n).matrix = hadamardTensor n := by
  apply Subtype.ext
  ext z x
  rw [hadamardLayerCircuit, hadamardPrefix_matrix_apply n n (le_refl n) z x, hadamardTensor_apply]
  have hall : ∀ j : Fin n, n ≤ j.val → z j = x j := fun j hj ↦ absurd hj (not_le.mpr j.isLt)
  rw [ite_eq_left hall]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < n) = Finset.univ := by
    ext j; simp
  rw [hfilt, phaseFactor_eq_prod]
  have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, sqrt_two_pow]
  rw [hsqrt]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Bool.and_comm]

/-- **Section IV-C Main Equation (`main.tex:205`)**:
`H^{⊗ n} |ψ⟩ = (1 / √(2^n)) ∑_{z ∈ {0,1}^n} (∑_{x ∈ {0,1}^n} (-1)^{x · z} α_x) |z⟩`. -/
theorem hadamardLayer_eval_eq (n : ℕ) (ψ : Qubits n) :
    (hadamardLayerCircuit n).eval ψ =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ z : Fin n → Bool,
          (∑ x : Fin n → Bool, phaseFactor x z * ψ.ofLp x) • ket z := by
  apply PiLp.ext
  intro y
  rw [Circuit.eval, hadamardLayerCircuit_matrix, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp only [PiLp.smul_apply, smul_eq_mul, hadamardTensor_apply]
  have hsum_apply :
      (∑ z : Fin n → Bool,
          (∑ x : Fin n → Bool, phaseFactor x z * ψ.ofLp x) • ket z).ofLp y =
        ∑ x : Fin n → Bool, phaseFactor x y * ψ.ofLp x := by
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Equivalent statement of the Section IV-C equation directly on an explicitly expanded encoded
state `|ψ⟩ = ∑_x α_x |x⟩` (`main.tex:205`). -/
theorem hadamardLayer_eval_sum_ket (n : ℕ) (α : (Fin n → Bool) → ℂ) :
    (hadamardLayerCircuit n).eval (∑ x : Fin n → Bool, α x • ket x) =
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) •
        ∑ z : Fin n → Bool,
          (∑ x : Fin n → Bool, phaseFactor x z * α x) • ket z := by
  rw [hadamardLayer_eval_eq]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcoeff : (∑ w : Fin n → Bool, α w • ket w).ofLp x = α x := by
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro w _ hw; simp [hw.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hcoeff]

/-- On `|0^{⊗ n}⟩`, the Class-C Hadamard layer agrees identically with
`Cslib.Quantum.hadamardCodes 0 n` from `CslibFrontier`. -/
theorem hadamardLayer_eval_groundState_eq_hadamardCodes (n : ℕ) :
    (hadamardLayerCircuit n).eval (groundState n) =
      Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 n)) (groundState n) := by
  have h0 : 0 + n ≤ n := by omega
  rw [groundState_eq_ket, eval_hadamardCodes_ket h0 _ (fun _ ↦ rfl)]
  rw [hadamardLayer_eval_eq]
  have hsqrt : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
    rw [← Complex.ofReal_pow, inv_pow, sqrt_two_pow]
  rw [hsqrt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hinner : (∑ x : Fin n → Bool,
      phaseFactor x z * (ket (fun _ : Fin n ↦ false)).ofLp x) = 1 := by
    rw [Finset.sum_eq_single (fun _ : Fin n ↦ false)]
    · simp [ket_apply]
    · intro x _ hx; simp [ket_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hglue : glue (blockEmb 0 h0) z (fun _ : Fin n ↦ false) = z := by
    ext i
    rw [glue_blockEmb_apply]
    have hi : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + n := ⟨Nat.zero_le _, by simp⟩
    rw [dite_eq_left hi]
    simp
  rw [hinner, one_smul, hglue]

/-! ### Interference patterns, probability spreading, and Pauli conjugation (`main.tex:207-209`) -/

/-- Uniform amplitude spreading: applying `H^{⊗ n}` to any computational basis state `|x⟩` gives
measurement probability `2^{-n}` for every basis outcome `z`. -/
theorem hadamardLayer_eval_ket_measureProb (n : ℕ) (x z : Fin n → Bool) :
    measureProb ((hadamardLayerCircuit n).eval (ket x)) {z} = (2 ^ n : ℝ)⁻¹ := by
  rw [measureProb, Finset.sum_singleton, Circuit.eval, hadamardLayerCircuit_matrix,
    unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single x]
  · simp only [ket_apply, ite_true, mul_one, hadamardTensor_apply, norm_mul]
    have hph : ‖phaseFactor x z‖ = 1 := by
      rw [phaseFactor_eq_ite_even]
      split_ifs <;> simp
    rw [hph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by positivity)]
  · intro w _ hw; simp [ket_apply, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Constructive and destructive interference (`main.tex:207`)**: applying `H^{⊗ n}` to the
uniform superposition `2^{-n/2} ∑_x |x⟩` concentrates all amplitude constructively onto
`|0^{⊗ n}⟩` (amplitude `1`) and cancels destructively to `0` on every `z ≠ 0^{⊗ n}`. -/
theorem hadamardLayer_interference_uniform (n : ℕ) :
    (hadamardLayerCircuit n).eval
        ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x : Fin n → Bool, ket x) =
      groundState n := by
  rw [map_smul, hadamardLayer_eval_eq]
  apply PiLp.ext
  intro y
  simp only [PiLp.smul_apply, smul_eq_mul, groundState_apply]
  have hsum_y :
      (∑ z : Fin n → Bool,
          (∑ x : Fin n → Bool, phaseFactor x z * (∑ w : Fin n → Bool, ket w).ofLp x) • ket z).ofLp
        y =
      ∑ x : Fin n → Bool, phaseFactor x y := by
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    rw [Finset.sum_eq_single y]
    · simp only [ite_true, mul_one]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx1 : (∑ w : Fin n → Bool, ket w).ofLp x = 1 := by
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, ket_apply]
        rw [Finset.sum_eq_single x]
        · simp
        · intro w _ hw; simp [hw.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hx1, mul_one]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_y]
  have hcomm : (∑ x : Fin n → Bool, phaseFactor x y) = ∑ x : Fin n → Bool, phaseFactor y x :=
    Finset.sum_congr rfl fun x _ ↦ phaseFactor_comm x y
  rw [hcomm, sum_phaseFactor]
  by_cases hy : y = fun _ ↦ false
  · subst hy
    simp only [ite_true]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * (2 ^ n : ℂ))
          = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ * (Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((2 ^ n : ℝ) : ℂ) := by push_cast; ring
      _ = (((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) : ℝ) : ℂ) := by
            rw [← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      _ = 1 := by rw [inv_mul_cancel₀ h2ne, Complex.ofReal_one]
  · simp [hy]

/-- Pauli conjugation: `H^{⊗ n} Z_i H^{⊗ n} = X_i`. -/
theorem hadamardTensor_conj_wirePauliZ (n : ℕ) (i : Fin n) :
    (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        wirePauliZ n i *
        (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      wirePauliX n i := by
  ext y x
  rw [Matrix.mul_apply, wirePauliX_apply]
  have hmid : ∀ w : Fin n → Bool,
      ((hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * wirePauliZ n i) y w =
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor w y *
          (if w i then (-1 : ℂ) else 1) := by
    intro w
    rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · rw [hadamardTensor_apply, wirePauliZ_apply, ite_eq_left rfl]
    · intro u _ hu; rw [wirePauliZ_apply, ite_eq_right hu, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hmid, hadamardTensor_apply]
  have hrew : ∀ w : Fin n → Bool,
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor w y *
          (if w i then (-1 : ℂ) else 1) *
          ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor x w) =
        (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * phaseFactor (y + wireMask i) w * phaseFactor x w := by
    intro w
    have hsq : (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hmask : phaseFactor (wireMask i) w = if w i then (-1 : ℂ) else 1 := by
      rw [phaseFactor_eq_signVal, wireMask_dotProduct]
      cases w i <;> simp [signVal_false, signVal_true]
    rw [phaseFactor_add_left, hmask, phaseFactor_comm w y]
    calc
      (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor y w *
          (if w i then (-1 : ℂ) else 1) *
          ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) * phaseFactor x w)
          = ((((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 ^ n : ℝ))⁻¹ : ℝ) : ℂ)) *
              (phaseFactor y w * (if w i then (-1 : ℂ) else 1)) * phaseFactor x w := by ring
      _ = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * (phaseFactor y w * (if w i then (-1 : ℂ) else 1)) *
            phaseFactor x w := by rw [hsq]
  simp_rw [hrew, mul_assoc, ← Finset.mul_sum, sum_phaseFactor_mul]
  have heq : (y + wireMask i = x) ↔ (x = y + wireMask i) := eq_comm
  rw [if_congr heq rfl rfl]
  by_cases h : x = y + wireMask i
  · rw [ite_eq_left h, ite_eq_left h]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc
      (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) * (2 ^ n : ℂ)
          = (((2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      _ = 1 := by rw [inv_mul_cancel₀ h2ne, Complex.ofReal_one]
  · simp [h]

/-- Pauli conjugation: `H^{⊗ n} X_i H^{⊗ n} = Z_i`. -/
theorem hadamardTensor_conj_wirePauliX (n : ℕ) (i : Fin n) :
    (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        wirePauliX n i *
        (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      wirePauliZ n i := by
  have hH2 : (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
      (hadamardTensor n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
    have := congrArg Subtype.val (hadamardTensor_mul_self n)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  rw [← hadamardTensor_conj_wirePauliZ n i]
  calc
    (hadamardTensor n : Matrix _ _ ℂ) *
        ((hadamardTensor n : Matrix _ _ ℂ) * wirePauliZ n i *
          (hadamardTensor n : Matrix _ _ ℂ)) *
        (hadamardTensor n : Matrix _ _ ℂ)
        = ((hadamardTensor n : Matrix _ _ ℂ) * (hadamardTensor n : Matrix _ _ ℂ)) *
            wirePauliZ n i *
            ((hadamardTensor n : Matrix _ _ ℂ) * (hadamardTensor n : Matrix _ _ ℂ)) := by
          simp only [Matrix.mul_assoc]
    _ = wirePauliZ n i := by rw [hH2, one_mul, mul_one]

/-- Applying `H^{⊗ n}` to any computational basis state `|x⟩` collapses its Pauli-`Z_i`
expectation value from `± 1` to `0`. -/
theorem expectationVal_wirePauliZ_hadamard_ket (n : ℕ) (i : Fin n) (x : Fin n → Bool) :
    expectationVal (wirePauliZ n i) ((hadamardLayerCircuit n).eval (ket x)) = 0 := by
  rw [Circuit.eval, hadamardLayerCircuit_matrix, expectationVal_unitaryEquiv,
    (hadamardTensor_isHermitian n).eq, hadamardTensor_conj_wirePauliZ,
    expectationVal_wirePauliX_ket]

/-! ### Ancilla-controlled Class-C QuPT and noiseless separation (`main.tex:201, 213-228`) -/

/-- Ancilla-controlled Class-C Hadamard implant `C(H^{⊗ n})` (`main.tex:213-219`, Fig. 5). -/
noncomputable def classCControlled (n : ℕ) : unitaryGroup (Bool × (Fin n → Bool)) ℂ :=
  controlledUnitary (hadamardTensor n)

/-- Benign Class-C stealthiness: with ancilla at `|0⟩`, `C(H^{⊗ n})` leaves every QNN observable
expectation completely unchanged (`main.tex:217`). -/
theorem classC_benign_stealth (n : ℕ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (ψ : Qubits n) :
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ M)
        (unitaryEquiv (classCControlled n) (prodState (ket false) ψ)) =
      expectationVal M ψ :=
  expectationVal_controlledUnitary_benign (hadamardTensor n) M ψ

/-- Triggered Class-C activation: inserting Pauli-`X` on the ancilla applies `H^{⊗ n}` to the
encoded state even in a noiseless ideal simulator (`main.tex:201, 217`). -/
theorem classC_triggered_eval (n : ℕ) (ψ : Qubits n) :
    unitaryEquiv (classCControlled n * ancillaTriggerOp n) (prodState (ket false) ψ) =
      prodState (ket true) ((hadamardLayerCircuit n).eval ψ) := by
  rw [classCControlled, classB_triggered_eval, Circuit.eval, hadamardLayerCircuit_matrix]

/-- **Strict noiseless separation of Class-C from Class-A/B (`main.tex:201, 224-228, 303-306`)**:
for any register size `n ≥ 1`, wire `i : Fin n`, computational basis state `|x⟩`, and arbitrary
Class-A/B noise-injector sequence `Us`, in an ideal noiseless environment:
1. Benign execution, Class-A, and triggered Class-B all preserve `|⟨Z_i⟩| = 1`.
2. Triggered Class-C collapses `⟨I ⊗ Z_i⟩` to `0` (`≠ ⟨Z_i⟩`). -/
theorem classC_noiseless_distortion_vs_classAB (n : ℕ) (i : Fin n) (x : Fin n → Bool)
    (Us : List (unitaryGroup (Fin n → Bool) ℂ)) :
    ‖expectationVal (wirePauliZ n i) (unitaryEquiv (classAOperator Us) (ket x))‖ = 1 ∧
    ‖expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ wirePauliZ n i)
        (unitaryEquiv (controlledUnitary (classAOperator Us) * ancillaTriggerOp n)
          (prodState (ket false) (ket x)))‖ = 1 ∧
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ wirePauliZ n i)
        (unitaryEquiv (classCControlled n * ancillaTriggerOp n)
          (prodState (ket false) (ket x))) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [classAOperator_eq_one, unitaryEquiv_one, expectationVal_wirePauliZ_ket]
    cases x i <;> simp
  · rw [expectationVal_classB_triggered, classAOperator_eq_one, unitaryEquiv_one,
      expectationVal_wirePauliZ_ket]
    cases x i <;> simp
  · rw [classC_triggered_eval, expectationVal_one_kronecker_prodState_ket,
      expectationVal_wirePauliZ_hadamard_ket]

end Papers.arxiv_2507_08202
