module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Andrew Connelly, Mason
   Lovejoy-Johnson, "Affine Equivalence in the Clifford Hierarchy", arXiv:2507.14370,
   https://arxiv.org/abs/2507.14370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2507_14370.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard Clifford Gates, Affine Permutations, and Semi-Clifford Equivalences

This module defines elementary Clifford gates (`singleX`, `singleZ`, `singleS`, `gateCZ`,
`singleH`, `cnotUnitary`, `wirePerm`), proves they lie in `cliffordGroup n`, characterizes
Clifford permutations as invertible affine maps over $\mathbb{F}_2^n$ (`affinePermSubgroup`),
and defines affine equivalence (Definition 1, main.tex:105–106), affine conjugacy, Clifford
equivalence, semi-Clifford gates ($\mathcal{SC}$), and generalized semi-Clifford gates
($\mathcal{GSC}$).

## Main results

* `singleH_mem_cliffordGroup`, `singleS_mem_cliffordGroup`, `gateCZ_mem_cliffordGroup`,
  `cnotUnitary_mem_cliffordGroup`: standard generators lie in $\mathcal{CH}_2$.
* `mem_cliffordGroup_perm_iff_isAffineMap`: a permutation gate is Clifford iff it is affine.
* `mem_affinePermSubgroup_iff_exists_gl`: affine permutations are precisely maps `x ↦ A x + b`
  with `A ∈ GL(n, ZMod 2)`.
* `AffineEquiv`, `CliffordEquiv`, `IsSemiClifford`, `IsGeneralizedSemiClifford` and their
  invariance properties.
-/

public section

namespace Papers.arxiv_2507_14370

open Matrix Cslib.Quantum Cslib.BitString

/-! ### Standard Clifford gates (Hadamard, S, CZ, CNOT, SWAP) -/

/-- Single-qubit Pauli $X$ gate on wire `i`. -/
noncomputable def singleX {n : ℕ} (i : Fin n) : QubitUnitary n :=
  pauliXUnitary (fun j => decide (j = i))

theorem singleX_eq {n : ℕ} (i : Fin n) :
    singleX i = pauliXUnitary (fun j => decide (j = i)) := by
  rfl

/-- Single-qubit Pauli $Z$ gate on wire `i`. -/
noncomputable def singleZ {n : ℕ} (i : Fin n) : QubitUnitary n :=
  pauliZUnitary (fun j => decide (j = i))

theorem singleZ_eq {n : ℕ} (i : Fin n) :
    singleZ i = pauliZUnitary (fun j => decide (j = i)) := by
  rfl

/-- Single-qubit phase gate $S = \mathrm{diag}(1, i)$ on wire `i`. -/
noncomputable def singleS {n : ℕ} (i : Fin n) : QubitUnitary n :=
  diagUnitary (fun x => if x i then Complex.I else 1) (fun x => by
    cases x i <;> simp)

theorem singleS_isDiagonal {n : ℕ} (i : Fin n) : IsDiagonal (singleS i) :=
  diagUnitary_isDiagonal _ _

theorem diagEntry_singleS {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    diagEntry (singleS i) x = if x i then Complex.I else 1 :=
  diagEntry_diagUnitary _ _ x

/-- Two-qubit controlled-$Z$ gate `CZ` on wires `i, j`. -/
noncomputable def gateCZ {n : ℕ} (i j : Fin n) : QubitUnitary n :=
  diagUnitary (fun x => if x i && x j then (-1 : ℂ) else 1) (fun x => by
    cases x i <;> cases x j <;> simp)

theorem gateCZ_isDiagonal {n : ℕ} (i j : Fin n) : IsDiagonal (gateCZ i j) :=
  diagUnitary_isDiagonal _ _

theorem diagEntry_gateCZ {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    diagEntry (gateCZ i j) x = if x i && x j then (-1 : ℂ) else 1 :=
  diagEntry_diagUnitary _ _ x

/-- Single-qubit Hadamard gate $H$ acting on wire `i`. -/
noncomputable def singleH {n : ℕ} (i : Fin n) : QubitUnitary n :=
  ⟨Matrix.of fun y x =>
      if ∀ j, j ≠ i → y j = x j then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y i && x i then -1 else 1)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.of fun y x =>
        if ∀ j, j ≠ i → y j = x j then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y i && x i then -1 else 1)
        else 0
    change Mᴴ * M = 1
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hoff : ∀ j, j ≠ i → y j = x j
    · let z0 : Fin n → Bool := Function.update y i false
      let z1 : Fin n → Bool := Function.update y i true
      have hz01 : z0 ≠ z1 := by
        intro h; have := congr_fun h i; simp [z0, z1] at this
      have hsub : ∀ z : Fin n → Bool, z ∉ ({z0, z1} : Finset _) →
          Mᴴ y z * M z x = 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have hnot : ¬ (∀ j, j ≠ i → z j = y j) := by
          intro hzy
          cases hzi : z i
          · apply hz.1; ext j; by_cases hj : j = i
            · subst hj; simp [z0, hzi]
            · simp [z0, hj, hzy j hj]
          · apply hz.2; ext j; by_cases hj : j = i
            · subst hj; simp [z1, hzi]
            · simp [z1, hj, hzy j hj]
        simp [M, hnot]
      rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) (fun z _ hz => hsub z hz),
        Finset.sum_pair hz01]
      have hz0y : (∀ j, j ≠ i → z0 j = y j) = True :=
        propext ⟨fun _ => trivial, fun _ j hj => by simp [z0, hj]⟩
      have hz1y : (∀ j, j ≠ i → z1 j = y j) = True :=
        propext ⟨fun _ => trivial, fun _ j hj => by simp [z1, hj]⟩
      have hz0x : (∀ j, j ≠ i → z0 j = x j) = True :=
        propext ⟨fun _ => trivial, fun _ j hj => by simp [z0, hj, hoff j hj]⟩
      have hz1x : (∀ j, j ≠ i → z1 j = x j) = True :=
        propext ⟨fun _ => trivial, fun _ j hj => by simp [z1, hj, hoff j hj]⟩
      have h2inv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, hz0y, hz1y, hz0x, hz1x, ↓reduceIte]
      have hzi0 : z0 i = false := by simp [z0]
      have hzi1 : z1 i = true := by simp [z1]
      rw [hzi0, hzi1]
      by_cases hyx : y = x
      · subst hyx
        cases hyi : y i <;>
          (simp only [Complex.ofReal_inv, Bool.and_self, Bool.and_false, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, mul_one, star_inv₀, RCLike.star_def,
            Complex.conj_ofReal, mul_neg, star_neg, neg_mul, neg_neg];
           ring_nf; rw [h2inv]; ring)
      · have hyxi : y i ≠ x i := by
          intro heq; apply hyx; ext j
          by_cases hj : j = i
          · subst hj; exact heq
          · exact hoff j hj
        simp only [hyx, ↓reduceIte]
        cases hyi : y i <;> cases hxi : x i <;> simp [hyi, hxi] at hyxi ⊢
    · have hyx : y ≠ x := fun h => hoff (fun j _ => congr_fun h j)
      simp only [hyx, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hzy : ∀ j, j ≠ i → z j = y j
      · have hzx : ¬ (∀ j, j ≠ i → z j = x j) := fun h =>
          hoff (fun j hj => (hzy j hj).symm.trans (h j hj))
        simp [M, hzx]
      · simp [M, hzy]⟩

/-- Entrywise formula for `singleH i`. -/
theorem singleH_apply {n : ℕ} (i : Fin n) (y x : Fin n → Bool) :
    (singleH i).1 y x =
      if ∀ j, j ≠ i → y j = x j then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if y i && x i then -1 else 1)
      else 0 := by
  rfl

/-- `singleH i` is Hermitian and self-inverse. -/
theorem singleH_inv {n : ℕ} (i : Fin n) : (singleH i)⁻¹ = singleH i := by
  apply Subtype.ext; ext y x
  simp only [unitary_inv_val, Matrix.conjTranspose_apply, singleH_apply]
  have hiff : (∀ j, j ≠ i → x j = y j) ↔ (∀ j, j ≠ i → y j = x j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ i → y j = x j
  · have hx : ∀ j, j ≠ i → x j = y j := hiff.mpr h
    simp only [eq_true h, eq_true hx, ↓reduceIte, Bool.and_comm]
    cases (y i && x i) <;> simp
  · have hx : ¬ (∀ j, j ≠ i → x j = y j) := fun h' => h (hiff.mp h')
    simp only [eq_false h, eq_false hx, ↓reduceIte, star_zero]

/-- `singleH i * singleH i = 1`. -/
@[simp] theorem singleH_mul_self {n : ℕ} (i : Fin n) : singleH i * singleH i = 1 := by
  calc singleH i * singleH i = (singleH i)⁻¹ * singleH i := by rw [singleH_inv]
    _ = 1 := inv_mul_cancel _

/-- Conjugation by `singleH i` swaps bits `a i` and `b i` of a Pauli string up to sign. -/
theorem singleH_conj_pauliString {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    singleH i * pauliStringUnitary a b * (singleH i)⁻¹ =
      pauliPhaseUnitary n (if a i && b i then 2 else 0) *
        pauliStringUnitary (Function.update a i (b i)) (Function.update b i (a i)) := by
  rw [singleH_inv, phaseUnitary_signVal]
  apply Subtype.ext; ext y x
  rw [unitary_mul_val, unitary_mul_val, Matrix.mul_apply]
  have hsum : ∑ k : Fin n → Bool,
      ((singleH i).1 * (pauliStringUnitary a b).1) y k * (singleH i).1 k x =
      ∑ k : Fin n → Bool, ∑ z : Fin n → Bool,
        (singleH i).1 y z * (pauliStringUnitary a b).1 z k * (singleH i).1 k x := by
    apply Finset.sum_congr rfl; intro k _; rw [Matrix.mul_apply, Finset.sum_mul]
  rw [hsum]
  have hps : ∀ z k : Fin n → Bool,
      (pauliStringUnitary a b).1 z k =
        if k = z + a then (signVal (b ⬝ᵥ k) : ℂ) else 0 :=
    fun z k => by rw [pauliStringUnitary_val, Cslib.Quantum.pauliString_apply]
  simp only [hps]
  rw [Finset.sum_comm]
  have hinner : ∀ z : Fin n → Bool,
      ∑ k : Fin n → Bool,
        (singleH i).1 y z * (if k = z + a then (signVal (b ⬝ᵥ k) : ℂ) else 0) *
          (singleH i).1 k x =
      (singleH i).1 y z * (signVal (b ⬝ᵥ (z + a)) : ℂ) * (singleH i).1 (z + a) x := by
    intro z
    rw [Finset.sum_eq_single (z + a)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [unitary_mul_val, phaseUnitary_val, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul, pauliStringUnitary_val, Cslib.Quantum.pauliString_apply]
  let z0 : Fin n → Bool := Function.update y i false
  let z1 : Fin n → Bool := Function.update y i true
  have hz01 : z0 ≠ z1 := fun h => by have := congr_fun h i; simp [z0, z1] at this
  have hsub : ∀ z : Fin n → Bool, z ∉ ({z0, z1} : Finset _) →
      (singleH i).1 y z * (signVal (b ⬝ᵥ (z + a)) : ℂ) * (singleH i).1 (z + a) x = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot : ¬ (∀ j, j ≠ i → y j = z j) := by
      intro hyz
      cases hzi : z i
      · apply hz.1; ext j; by_cases hj : j = i
        · subst hj; simp [z0, hzi]
        · simp [z0, hj, hyz j hj]
      · apply hz.2; ext j; by_cases hj : j = i
        · subst hj; simp [z1, hzi]
        · simp [z1, hj, hyz j hj]
    simp [singleH_apply, hnot]
  rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) (fun z _ hz => hsub z hz),
    Finset.sum_pair hz01]
  by_cases hoff : ∀ j, j ≠ i → x j = (y + a) j
  · have hz0y : ∀ j, j ≠ i → y j = z0 j := fun j hj => by simp [z0, hj]
    have hz1y : ∀ j, j ≠ i → y j = z1 j := fun j hj => by simp [z1, hj]
    have hz0x : ∀ j, j ≠ i → (z0 + a) j = x j := fun j hj => by
      simp [z0, hj, hoff j hj]
    have hz1x : ∀ j, j ≠ i → (z1 + a) j = x j := fun j hj => by
      simp [z1, hj, hoff j hj]
    have hz0y' : (∀ j, j ≠ i → y j = z0 j) = True := eq_true hz0y
    have hz1y' : (∀ j, j ≠ i → y j = z1 j) = True := eq_true hz1y
    have hz0x' : (∀ j, j ≠ i → (z0 + a) j = x j) = True := eq_true hz0x
    have hz1x' : (∀ j, j ≠ i → (z1 + a) j = x j) = True := eq_true hz1x
    simp only [singleH_apply, hz0y', hz1y', hz0x', hz1x', ↓reduceIte]
    have hdot_split : ∀ (u v : Fin n → Bool),
        u ⬝ᵥ v = ((u i && v i) ^^ ∑ j ∈ Finset.univ.erase i, u j * v j) := by
      intro u v
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rfl
    let rest : Bool := ∑ j ∈ Finset.univ.erase i, b j * x j
    have hrest_z0 : ∑ j ∈ Finset.univ.erase i, b j * (z0 + a) j = rest := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hz0x j (Finset.ne_of_mem_erase hj)]
    have hrest_z1 : ∑ j ∈ Finset.univ.erase i, b j * (z1 + a) j = rest := by
      apply Finset.sum_congr rfl; intro j hj
      rw [hz1x j (Finset.ne_of_mem_erase hj)]
    have hrest_rhs : ∑ j ∈ Finset.univ.erase i, Function.update b i (a i) j * x j = rest := by
      apply Finset.sum_congr rfl; intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [hdot_split b (z0 + a), hrest_z0, hdot_split b (z1 + a), hrest_z1,
      hdot_split (Function.update b i (a i)) x, hrest_rhs]
    have hx_iff : (x = y + Function.update a i (b i)) ↔ (x i = (y i ^^ b i)) := by
      constructor
      · intro h; have := congr_fun h i; simpa [bool_add_eq_xor] using this
      · intro hi; ext j; by_cases hj : j = i
        · subst hj; simpa [bool_add_eq_xor] using hi
        · simpa [hj] using hoff j hj
    rw [if_congr hx_iff rfl rfl]
    simp only [Pi.add_apply, z0, z1, Function.update_self, bool_add_eq_xor,
      signVal_xor, Complex.ofReal_mul]
    have h2inv : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    cases hyi : y i <;> cases hxi : x i <;> cases hai : a i <;> cases hbi : b i <;>
      simp only [signVal, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
        Bool.and_true, Bool.and_false, Bool.xor_false, Bool.xor_true, ↓reduceIte, mul_one,
        one_mul, mul_neg, neg_mul, neg_neg, mul_zero, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_inv] <;>
      ring_nf <;>
      (rw [h2inv]; ring)
  · have hx_ne : x ≠ y + Function.update a i (b i) := by
      intro h; apply hoff; intro j hj
      have := congr_fun h j; simpa [hj] using this
    simp only [hx_ne, ↓reduceIte, mul_zero]
    have hnot0 : (∀ j, j ≠ i → (z0 + a) j = x j) = False := eq_false fun h =>
      hoff fun j hj => by have := h j hj; simpa [z0, hj] using this.symm
    have hnot1 : (∀ j, j ≠ i → (z1 + a) j = x j) = False := eq_false fun h =>
      hoff fun j hj => by have := h j hj; simpa [z1, hj] using this.symm
    simp only [singleH_apply, hnot0, hnot1, ↓reduceIte, mul_zero, add_zero]

/-- `singleH i` lies in the Clifford group $\mathcal{CH}_2$. -/
theorem singleH_mem_cliffordGroup {n : ℕ} (i : Fin n) : singleH i ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff, mem_cliffordHierarchy_succ_iff_pauliString le_rfl]
  intro a b
  rw [singleH_conj_pauliString, mem_cliffordHierarchy_one_iff, mem_pauliGroup_iff]
  exact ⟨if a i && b i then 2 else 0, Function.update a i (b i),
    Function.update b i (a i), rfl⟩

/-- Conjugation by `singleS i` sends `X^a Z^b` to `i^{a_i} X^a Z^{b ⊕ a_i e_i}`. -/
theorem singleS_conj_pauliString {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    singleS i * pauliStringUnitary a b * (singleS i)⁻¹ =
      pauliPhaseUnitary n (if a i then 1 else 0) *
        pauliStringUnitary a (Function.update b i (b i ^^ a i)) := by
  apply Subtype.ext; ext y x
  simp only [unitary_mul_val, unitary_inv_val, singleS, pauliStringUnitary_val,
    pauliPhaseUnitary_val, diagUnitary_val, conjTranspose_diagonal_eq, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
    Cslib.Quantum.pauliString_apply]
  by_cases hxy : x = y + a
  · simp only [hxy, ↓reduceIte]
    have hdot_upd : Function.update b i (b i ^^ a i) ⬝ᵥ (y + a) =
        ((b ⬝ᵥ (y + a)) ^^ (a i && (y i ^^ a i))) := by
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (s := Finset.univ) (a := i) (f := fun j => b j * (y + a) j)
          (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, Function.update b i (b i ^^ a i) j * (y + a) j =
          ∑ j ∈ Finset.univ.erase i, b j * (y + a) j := by
        apply Finset.sum_congr rfl; intro j hj; simp [Finset.ne_of_mem_erase hj]
      rw [hrest, Function.update_self]
      simp only [Pi.add_apply, bool_add_eq_xor]
      cases hbi : b i <;> cases hai : a i <;> cases hyi : y i <;>
        cases (∑ j ∈ Finset.univ.erase i, b j * (y + a) j) <;> rfl
    rw [hdot_upd, signVal_xor, Complex.ofReal_mul]
    simp only [Pi.add_apply, bool_add_eq_xor]
    have hI1 : Complex.I ^ (1 : ZMod 4).val = Complex.I := by
      change Complex.I ^ 1 = Complex.I; exact pow_one _
    rcases Bool.eq_false_or_eq_true (y i) with hyi | hyi <;>
      rcases Bool.eq_false_or_eq_true (a i) with hai | hai <;>
      simp only [hyi, hai, signVal, hI1, ZMod.val_zero, pow_zero, Bool.false_eq_true,
        Bool.true_and, Bool.false_and, Bool.xor_false, Bool.xor_true, Bool.not_true,
        Bool.not_false, ↓reduceIte, mul_one, one_mul, star_one, Complex.star_def,
        Complex.conj_I, mul_neg, Complex.ofReal_one, Complex.ofReal_neg] <;>
      ring_nf; rw [Complex.I_sq]; ring
  · simp [hxy]

/-- `singleS i` lies in the Clifford group $\mathcal{CH}_2$. -/
theorem singleS_mem_cliffordGroup {n : ℕ} (i : Fin n) : singleS i ∈ cliffordGroup n := by
  rw [mem_cliffordGroup_iff, mem_cliffordHierarchy_succ_iff_pauliString le_rfl]
  intro a b
  rw [singleS_conj_pauliString, mem_cliffordHierarchy_one_iff, mem_pauliGroup_iff]
  exact ⟨if a i then 1 else 0, a, Function.update b i (b i ^^ a i), rfl⟩

/-- `gateCZ i j` lies in the Clifford group $\mathcal{CH}_2$. -/
theorem gateCZ_mem_cliffordGroup {n : ℕ} (i j : Fin n) : gateCZ i j ∈ cliffordGroup n := by
  by_cases hij : i = j
  · subst hij
    have hZ : gateCZ i i = singleZ i := by
      apply IsDiagonal.ext (diagUnitary_isDiagonal _ _) (pauliZUnitary_isDiagonal _)
      intro x
      simp only [diagEntry_diagUnitary, diagEntry_pauliZUnitary]
      have hdot : (fun k : Fin n => decide (k = i)) ⬝ᵥ x = x i := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single i]
        · simp only [decide_true, bool_mul_eq_and, Bool.true_and]
        · intro k _ hki
          simp only [decide_eq_false hki, bool_mul_eq_and, Bool.false_and]; rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdot]
      cases x i <;> simp [signVal]
    rw [hZ]
    exact pauliGroup_le_cliffordGroup n (pauliZUnitary_mem_pauliGroup _)
  · rw [mem_cliffordGroup_iff, mem_cliffordHierarchy_succ_iff_pauliString le_rfl]
    intro a b
    rw [mem_cliffordHierarchy_one_iff, mem_pauliGroup_iff]
    let b' : Fin n → Bool :=
      Function.update (Function.update b i (b i ^^ a j)) j (b j ^^ a i)
    refine ⟨if a i && a j then 2 else 0, a, b', ?_⟩
    apply Subtype.ext; ext y x
    simp only [unitary_mul_val, unitary_inv_val, gateCZ, pauliStringUnitary_val,
      pauliPhaseUnitary_val, diagUnitary_val, conjTranspose_diagonal_eq, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      Cslib.Quantum.pauliString_apply]
    by_cases hxy : x = y + a
    · simp only [hxy, ↓reduceIte]
      have hdot_upd : b' ⬝ᵥ (y + a) =
          ((b ⬝ᵥ (y + a)) ^^ ((a j && (y i ^^ a i)) ^^ (a i && (y j ^^ a j)))) := by
        simp only [dotProduct]
        have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem,
          ← Finset.add_sum_erase (f := fun k => b k * (y + a) k) _ hi_mem,
          ← Finset.add_sum_erase (f := fun k => b k * (y + a) k) _ hj_mem]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, b' k * (y + a) k =
            ∑ k ∈ (Finset.univ.erase i).erase j, b k * (y + a) k := by
          apply Finset.sum_congr rfl; intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [b', hkj, hki]
        rw [hrest]
        have hb'i : b' i = (b i ^^ a j) := by simp [b', hij]
        have hb'j : b' j = (b j ^^ a i) := by simp [b']
        rw [hb'i, hb'j]
        simp only [Pi.add_apply]
        cases b i <;> cases b j <;> cases a i <;> cases a j <;> cases y i <;> cases y j <;>
          cases (∑ k ∈ (Finset.univ.erase i).erase j, b k * (y + a) k) <;> rfl
      rw [hdot_upd, signVal_xor, signVal_xor, Complex.ofReal_mul, Complex.ofReal_mul]
      simp only [Pi.add_apply, bool_add_eq_xor]
      have hI2 : Complex.I ^ (2 : ZMod 4).val = -1 := by
        change Complex.I ^ 2 = -1; exact Complex.I_sq
      rcases Bool.eq_false_or_eq_true (y i) with hyi | hyi <;>
        rcases Bool.eq_false_or_eq_true (y j) with hyj | hyj <;>
        rcases Bool.eq_false_or_eq_true (a i) with hai | hai <;>
        rcases Bool.eq_false_or_eq_true (a j) with haj | haj <;>
        simp [hyi, hyj, hai, haj, signVal, hI2]
    · simp [hxy]

/-- CNOT permutation on `Fin n → Bool` with control `c` and target `t` (`c ≠ t`). -/
def cnotPerm {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Equiv.Perm (Fin n → Bool) where
  toFun x := Function.update x t (x t ^^ x c)
  invFun x := Function.update x t (x t ^^ x c)
  left_inv x := by
    ext j; by_cases hj : j = t
    · subst hj; simp [hct]
    · simp [hj]
  right_inv x := by
    ext j; by_cases hj : j = t
    · subst hj; simp [hct]
    · simp [hj]

/-- CNOT unitary gate on distinct wires `c, t`. -/
noncomputable def cnotUnitary {n : ℕ} (c t : Fin n) (hct : c ≠ t) : QubitUnitary n :=
  permUnitaryHom n (cnotPerm c t hct)

/-- Evaluation formula for `cnotPerm`. -/
theorem cnotPerm_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    cnotPerm c t hct x = Function.update x t (x t ^^ x c) := by
  rfl

/-- `cnotUnitary` is the permutation unitary of `cnotPerm`. -/
theorem cnotUnitary_eq {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotUnitary c t hct = permUnitaryHom n (cnotPerm c t hct) := by
  rfl

/-- Wire-swap permutation on `Fin n → Bool` induced by `e : Equiv.Perm (Fin n)`. -/
def wirePerm {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Bool) :=
  Equiv.arrowCongr e (Equiv.refl Bool)

@[simp] theorem wirePerm_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    wirePerm e x i = x (e⁻¹ i) := by
  rfl

/-! ### Affine Permutations and Affine Equivalence (Section 2, Definition 1) -/

/-- A function `f : (Fin n → Bool) → (Fin n → Bool)` is affine over $\mathbb{F}_2$
iff `f (x + y) + f x + f y + f 0 = 0` for all `x, y`. -/
def IsAffineMap {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  ∀ x y : Fin n → Bool, f (x + y) + f x + f y + f 0 = 0

/-- Equivalently, `f (x + y) = f x + f y + f 0`. -/
theorem isAffineMap_iff {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool)) :
    IsAffineMap f ↔ ∀ x y : Fin n → Bool, f (x + y) = f x + f y + f 0 := by
  constructor <;> intro h x y
  · have h0 := h x y
    calc f (x + y) = f (x + y) + 0 := (add_zero _).symm
      _ = f (x + y) + (f (x + y) + f x + f y + f 0) := by rw [h0]
      _ = (f (x + y) + f (x + y)) + (f x + f y + f 0) := by abel
      _ = f x + f y + f 0 := by rw [Cslib.BitString.add_self, zero_add]
  · rw [h x y]
    calc (f x + f y + f 0) + f x + f y + f 0
        = (f x + f x) + (f y + f y) + (f 0 + f 0) := by abel
      _ = 0 := by simp [Cslib.BitString.add_self]

/-- The subgroup of affine permutations $\mathrm{AGL}(n, \mathbb{F}_2)$ inside
`Equiv.Perm (Fin n → Bool)`. -/
def affinePermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → Bool)) where
  carrier := { σ | IsAffineMap σ }
  one_mem' := by
    intro x y; change (x + y) + x + y + 0 = 0
    calc (x + y) + x + y + 0 = (x + x) + (y + y) := by abel
      _ = 0 := by simp [Cslib.BitString.add_self]
  mul_mem' := by
    intro σ τ hσ hτ
    have hσ' := (isAffineMap_iff σ).mp hσ
    have hτ' := (isAffineMap_iff τ).mp hτ
    intro x y
    have heq : (σ * τ) (x + y) = (σ * τ) x + (σ * τ) y + (σ * τ) 0 := by
      change σ (τ (x + y)) = σ (τ x) + σ (τ y) + σ (τ 0)
      rw [hτ' x y, hσ' (τ x + τ y) (τ 0), hσ' (τ x) (τ y)]
      calc σ (τ x) + σ (τ y) + σ 0 + σ (τ 0) + σ 0
          = σ (τ x) + σ (τ y) + σ (τ 0) + (σ 0 + σ 0) := by abel
        _ = σ (τ x) + σ (τ y) + σ (τ 0) := by rw [Cslib.BitString.add_self, add_zero]
    rw [heq]
    calc (σ * τ) x + (σ * τ) y + (σ * τ) 0 + (σ * τ) x + (σ * τ) y + (σ * τ) 0
        = ((σ * τ) x + (σ * τ) x) + ((σ * τ) y + (σ * τ) y) + ((σ * τ) 0 + (σ * τ) 0) := by abel
      _ = 0 := by simp [Cslib.BitString.add_self]
  inv_mem' := by
    intro σ hσ
    have hσ' := (isAffineMap_iff σ).mp hσ
    intro x y
    have heq : σ⁻¹ (x + y) = σ⁻¹ x + σ⁻¹ y + σ⁻¹ 0 := by
      apply σ.injective
      change σ (σ.symm (x + y)) = σ (σ.symm x + σ.symm y + σ.symm 0)
      rw [Equiv.apply_symm_apply, hσ' (σ.symm x + σ.symm y) (σ.symm 0), hσ' (σ.symm x) (σ.symm y),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      calc x + y = x + y + 0 + (σ 0 + σ 0) := by rw [Cslib.BitString.add_self]; simp
        _ = x + y + σ 0 + 0 + σ 0 := by abel
    rw [heq]
    calc σ⁻¹ x + σ⁻¹ y + σ⁻¹ 0 + σ⁻¹ x + σ⁻¹ y + σ⁻¹ 0
        = (σ⁻¹ x + σ⁻¹ x) + (σ⁻¹ y + σ⁻¹ y) + (σ⁻¹ 0 + σ⁻¹ 0) := by abel
      _ = 0 := by simp [Cslib.BitString.add_self]

theorem mem_affinePermSubgroup_iff {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    σ ∈ affinePermSubgroup n ↔ IsAffineMap σ :=
  Iff.rfl

/-- Converting between `Fin n → Bool` and `Fin n → ZMod 2` via `Cslib.BitString.bitEquiv`. -/
def boolToZMod2Vec {n : ℕ} : (Fin n → Bool) ≃+ (Fin n → ZMod 2) where
  toFun x i := bitEquiv.symm (x i)
  invFun v i := bitEquiv (v i)
  left_inv x := by ext i; simp
  right_inv v := by ext i; simp
  map_add' x y := by ext i; simp

theorem boolToZMod2Vec_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    boolToZMod2Vec x i = bitEquiv.symm (x i) := by
  rfl

theorem boolToZMod2Vec_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    boolToZMod2Vec.symm v i = bitEquiv (v i) := by
  rfl

/-- Every affine permutation has the form `x ↦ A x + b` for a unique `A ∈ GL(n, ZMod 2)`
and `b : Fin n → Bool`. -/
theorem mem_affinePermSubgroup_iff_exists_gl {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    σ ∈ affinePermSubgroup n ↔
      ∃ (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (b : Fin n → Bool),
        ∀ x, boolToZMod2Vec (σ x) = (A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ boolToZMod2Vec x +
          boolToZMod2Vec b := by
  constructor
  · intro hσ
    have hσ' := (isAffineMap_iff σ).mp hσ
    let lin : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      { toFun := fun v => boolToZMod2Vec (σ (boolToZMod2Vec.symm v) + σ 0)
        map_add' := fun u v => by
          rw [← map_add boolToZMod2Vec]
          congr 1
          rw [map_add boolToZMod2Vec.symm, hσ']
          calc σ (boolToZMod2Vec.symm u) + σ (boolToZMod2Vec.symm v) + σ 0 + σ 0
              = σ (boolToZMod2Vec.symm u) + σ (boolToZMod2Vec.symm v) + (σ 0 + σ 0) := by abel
            _ = σ (boolToZMod2Vec.symm u) + σ (boolToZMod2Vec.symm v) := by
                rw [Cslib.BitString.add_self, add_zero]
            _ = σ (boolToZMod2Vec.symm u) + σ (boolToZMod2Vec.symm v) + (σ 0 + σ 0) := by
                rw [Cslib.BitString.add_self, add_zero]
            _ = _ := by abel
        map_smul' := fun r v => by
          have hr : r = 0 ∨ r = 1 := by
            fin_cases r
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hr with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            have h0 : boolToZMod2Vec.symm (0 : Fin n → ZMod 2) = 0 := map_zero _
            rw [h0, Cslib.BitString.add_self, map_zero]
          · simp }
    have hlin_bij : Function.Bijective lin := by
      rw [← Finite.injective_iff_bijective]
      intro u v huv
      have h1 : σ (boolToZMod2Vec.symm u) + σ 0 = σ (boolToZMod2Vec.symm v) + σ 0 :=
        boolToZMod2Vec.injective huv
      have h2 : σ (boolToZMod2Vec.symm u) = σ (boolToZMod2Vec.symm v) := by
        have := congrArg (· + σ 0) h1
        simpa [Cslib.BitString.add_cancel_right] using this
      exact boolToZMod2Vec.symm.injective (σ.injective h2)
    let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.ofBijective lin hlin_bij
    let M : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.toLinearMap
    let Minv : Matrix (Fin n) (Fin n) (ZMod 2) := LinearMap.toMatrix' e.symm.toLinearMap
    let A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
      ⟨M, Minv, by
        simp only [M, Minv, ← LinearMap.toMatrix'_comp]
        have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
          ext v; simp
        rw [hcomp, LinearMap.toMatrix'_id], by
        simp only [M, Minv, ← LinearMap.toMatrix'_comp]
        have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
          ext v; simp
        rw [hcomp, LinearMap.toMatrix'_id]⟩
    refine ⟨A, σ 0, fun x => ?_⟩
    have hAx : (A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ boolToZMod2Vec x =
        lin (boolToZMod2Vec x) := by
      change (LinearMap.toMatrix' e.toLinearMap) *ᵥ boolToZMod2Vec x = _
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    rw [hAx]
    simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply, map_add]
    rw [add_assoc, ← map_add, Cslib.BitString.add_self, map_zero, add_zero]
  · rintro ⟨A, b, hAb⟩ x y
    have heq : σ (x + y) = σ x + σ y + σ 0 := by
      apply boolToZMod2Vec.injective
      simp only [map_add, hAb, Matrix.mulVec_add, map_zero, Matrix.mulVec_zero, zero_add]
      have hbb : boolToZMod2Vec b + boolToZMod2Vec b = 0 := by
        rw [← map_add, Cslib.BitString.add_self, map_zero]
      calc (A : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x +
            (A : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec y + boolToZMod2Vec b
          = (A : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec x +
            (A : Matrix _ _ (ZMod 2)) *ᵥ boolToZMod2Vec y + boolToZMod2Vec b +
            (boolToZMod2Vec b + boolToZMod2Vec b) := by rw [hbb, add_zero]
        _ = _ := by abel
    rw [heq]
    calc σ x + σ y + σ 0 + σ x + σ y + σ 0
        = (σ x + σ x) + (σ y + σ y) + (σ 0 + σ 0) := by abel
      _ = 0 := by simp [Cslib.BitString.add_self]

/-- Characterization of Clifford permutations: `permUnitaryHom n σ ∈ cliffordGroup n`
iff `σ ∈ affinePermSubgroup n` (main.tex:108, 759). -/
theorem mem_cliffordGroup_perm_iff_isAffineMap {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    permUnitaryHom n σ ∈ cliffordGroup n ↔ σ ∈ affinePermSubgroup n := by
  constructor
  · intro hσ
    suffices hinv : σ⁻¹ ∈ affinePermSubgroup n by
      simpa using (affinePermSubgroup n).inv_mem hinv
    intro x y
    have heq : σ⁻¹ (x + y) = σ⁻¹ x + σ⁻¹ y + σ⁻¹ 0 := by
      ext i
      have hZi : permUnitaryHom n σ * singleZ i * (permUnitaryHom n σ)⁻¹ ∈ pauliGroup n :=
        (mem_cliffordGroup_iff_forall_pauli _).mp hσ (singleZ i) (pauliZUnitary_mem_pauliGroup _)
      rcases (mem_pauliGroup_iff _).mp hZi with ⟨r, a, c, hrc⟩
      have hdiag : IsDiagonal (permUnitaryHom n σ * singleZ i * (permUnitaryHom n σ)⁻¹) :=
        (pauliZUnitary_isDiagonal _).conj_perm σ
      have ha0 : a = 0 := by
        by_contra hane
        have h0 : (permUnitaryHom n σ * singleZ i * (permUnitaryHom n σ)⁻¹).1 0 a = 0 := by
          rw [hdiag.val_eq_diagonal, Matrix.diagonal_apply_ne _ (Ne.symm hane)]
        rw [hrc, unitary_mul_val, pauliPhaseUnitary_val, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, pauliStringUnitary_val] at h0
        rw [Cslib.Quantum.pauliString_apply, zero_add] at h0
        simp only [↓reduceIte] at h0
        have hne1 : Complex.I ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
        have hne2 : (signVal (c ⬝ᵥ a) : ℂ) ≠ 0 := by
          cases c ⬝ᵥ a <;> simp [signVal]
        exact mul_ne_zero hne1 hne2 h0
      subst ha0
      have hentry : ∀ u : Fin n → Bool,
          (signVal (σ⁻¹ u i) : ℂ) = Complex.I ^ r.val * (signVal (c ⬝ᵥ u) : ℂ) := by
        intro u
        have h := congr_arg (fun M : QubitUnitary n => diagEntry M u) hrc
        rw [diagEntry_conj_perm] at h
        have hL : diagEntry (singleZ i) (σ⁻¹ u) = (signVal (σ⁻¹ u i) : ℂ) := by
          rw [singleZ, diagEntry_pauliZUnitary]
          have hdot : (fun j : Fin n => decide (j = i)) ⬝ᵥ σ⁻¹ u = σ⁻¹ u i := by
            simp only [dotProduct]
            rw [Finset.sum_eq_single i]
            · simp only [decide_true, bool_mul_eq_and, Bool.true_and]
            · intro j _ hji
              simp only [decide_eq_false hji, bool_mul_eq_and, Bool.false_and]; rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hdot]
        have hR : diagEntry (pauliPhaseUnitary n r * pauliStringUnitary 0 c) u =
            Complex.I ^ r.val * (signVal (c ⬝ᵥ u) : ℂ) := by
          rw [pauliStringUnitary_eq_mul, pauliXUnitary_zero, one_mul,
            (pauliPhaseUnitary_isDiagonal n r).diagEntry_mul (pauliZUnitary_isDiagonal c),
            diagEntry_pauliPhaseUnitary, diagEntry_pauliZUnitary]
        rw [hL, hR] at h
        exact h
      have hxy := hentry (x + y)
      have hx := hentry x
      have hy := hentry y
      have h0 := hentry 0
      have hprod : (signVal (σ⁻¹ (x + y) i) : ℂ) * (signVal (σ⁻¹ 0 i) : ℂ) =
          (signVal (σ⁻¹ x i) : ℂ) * (signVal (σ⁻¹ y i) : ℂ) := by
        rw [hxy, h0, hx, hy]
        have hdot : c ⬝ᵥ (x + y) = ((c ⬝ᵥ x) ^^ (c ⬝ᵥ y)) := dotProduct_add_bool c x y
        have hdot0 : c ⬝ᵥ (0 : Fin n → Bool) = false := by simp [dotProduct]; rfl
        rw [hdot, hdot0, signVal_false, signVal_xor, Complex.ofReal_one, Complex.ofReal_mul]
        ring
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← signVal_xor, ← signVal_xor] at hprod
      have hreal := Complex.ofReal_injective hprod
      have hbool : (σ⁻¹ (x + y) i ^^ σ⁻¹ 0 i) = (σ⁻¹ x i ^^ σ⁻¹ y i) := by
        cases h1 : σ⁻¹ (x + y) i <;> cases h2 : σ⁻¹ 0 i <;> cases h3 : σ⁻¹ x i <;>
          cases h4 : σ⁻¹ y i <;> simp [h1, h2, h3, h4, signVal] at hreal ⊢ <;> norm_num at hreal
      simp only [Pi.add_apply, bool_add_eq_xor]
      cases h1 : σ⁻¹ (x + y) i <;> cases h2 : σ⁻¹ 0 i <;> cases h3 : σ⁻¹ x i <;>
        cases h4 : σ⁻¹ y i <;> simp [h1, h2, h3, h4] at hbool ⊢
    rw [heq]
    calc σ⁻¹ x + σ⁻¹ y + σ⁻¹ 0 + σ⁻¹ x + σ⁻¹ y + σ⁻¹ 0
        = (σ⁻¹ x + σ⁻¹ x) + (σ⁻¹ y + σ⁻¹ y) + (σ⁻¹ 0 + σ⁻¹ 0) := by abel
      _ = 0 := by simp [Cslib.BitString.add_self]
  · intro hσ
    rw [mem_cliffordGroup_iff, mem_cliffordHierarchy_succ_iff_pauliString le_rfl]
    intro a b
    have hσ_aff := (isAffineMap_iff σ).mp hσ
    have hσinv_aff := (isAffineMap_iff (σ⁻¹ : Equiv.Perm (Fin n → Bool))).mp
      ((affinePermSubgroup n).inv_mem hσ)
    have hX : permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹ =
        pauliXUnitary (σ a + σ 0) := by
      rw [pauliXUnitary_eq_permUnitaryHom, pauliXUnitary_eq_permUnitaryHom, ← map_inv,
        ← map_mul, ← map_mul]
      congr 1; refine Equiv.ext fun y => ?_
      change σ (σ.symm y + a) = y + (σ a + σ 0)
      rw [hσ_aff (σ.symm y) a, Equiv.apply_symm_apply]
      abel
    let b' : Fin n → Bool := fun i => b ⬝ᵥ (σ⁻¹ (fun j => decide (j = i)) + σ⁻¹ 0)
    have hZ : permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹ =
        pauliPhaseUnitary n (if b ⬝ᵥ σ⁻¹ 0 then 2 else 0) * pauliZUnitary b' := by
      rw [phaseUnitary_signVal]
      apply IsDiagonal.ext ((pauliZUnitary_isDiagonal b).conj_perm σ)
        ((phaseUnitary_isDiagonal _ _).mul (pauliZUnitary_isDiagonal b'))
      intro y
      rw [diagEntry_conj_perm, diagEntry_pauliZUnitary,
        (phaseUnitary_isDiagonal _ _).diagEntry_mul (pauliZUnitary_isDiagonal b'),
        diagEntry_phaseUnitary, diagEntry_pauliZUnitary,
        ← Complex.ofReal_mul, ← signVal_xor]
      congr 2
      have hy_sum : y = ∑ i : Fin n, (fun j => if j = i then y i else false) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Ne.symm hij]; rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      let linInv : (Fin n → Bool) → (Fin n → Bool) := fun u => σ⁻¹ u + σ⁻¹ 0
      have hlinInv_add : ∀ u v, linInv (u + v) = linInv u + linInv v := by
        intro u v; simp only [linInv, hσinv_aff]
        calc σ⁻¹ u + σ⁻¹ v + σ⁻¹ 0 + σ⁻¹ 0
            = σ⁻¹ u + σ⁻¹ v + (σ⁻¹ 0 + σ⁻¹ 0) := by abel
          _ = σ⁻¹ u + σ⁻¹ v := by rw [Cslib.BitString.add_self, add_zero]
          _ = σ⁻¹ u + σ⁻¹ v + (σ⁻¹ 0 + σ⁻¹ 0) := by rw [Cslib.BitString.add_self, add_zero]
          _ = _ := by abel
      have hlinInv_zero : linInv 0 = 0 := by simp [linInv, Cslib.BitString.add_self]
      have hlinInv_sum : ∀ (t : Finset (Fin n)) (g : Fin n → (Fin n → Bool)),
          linInv (∑ i ∈ t, g i) = ∑ i ∈ t, linInv (g i) := by
        classical
        intro t g
        induction t using Finset.induction with
        | empty => simp [hlinInv_zero]
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hlinInv_add, ih]
      have hσy : σ⁻¹ y = linInv y + σ⁻¹ 0 := by
        simp [linInv, Cslib.BitString.add_cancel_right]
      rw [hσy]
      have hdot_add : ∀ u v : Fin n → Bool, b ⬝ᵥ (u + v) = (b ⬝ᵥ u ^^ b ⬝ᵥ v) :=
        dotProduct_add_bool b
      rw [hdot_add, Bool.xor_comm]
      congr 1
      conv_lhs => rw [hy_sum, hlinInv_sum]
      have hdot_sum : ∀ (t : Finset (Fin n)) (g : Fin n → (Fin n → Bool)),
          b ⬝ᵥ (∑ i ∈ t, g i) = ∑ i ∈ t, (b ⬝ᵥ g i) := by
        classical
        intro t g
        induction t using Finset.induction with
        | empty => simp [dotProduct]
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, hdot_add, ih]; rfl
      rw [hdot_sum]
      simp only [dotProduct]
      apply Finset.sum_congr rfl; intro i _
      cases hyi : y i
      · have h0 : (fun j : Fin n => if j = i then false else false) = 0 := by
          ext j; simp only [ite_self]; rfl
        rw [h0, hlinInv_zero]
        have hz : ∑ j : Fin n, b j * (0 : Fin n → Bool) j = false := by
          apply Finset.sum_eq_zero; intro j _; cases b j <;> rfl
        rw [hz]; cases b' i <;> rfl
      · have h1 : (fun j : Fin n => if j = i then true else false) =
            (fun j => decide (j = i)) := by ext j; by_cases h : j = i <;> simp [h]
        rw [h1]; change b' i = b' i * true; cases b' i <;> rfl
    have hcomb : permUnitaryHom n σ * pauliStringUnitary a b * (permUnitaryHom n σ)⁻¹ =
        (permUnitaryHom n σ * pauliXUnitary a * (permUnitaryHom n σ)⁻¹) *
        (permUnitaryHom n σ * pauliZUnitary b * (permUnitaryHom n σ)⁻¹) := by
      rw [pauliStringUnitary_eq_mul]; group
    rw [hcomb, hX, hZ, ← mul_assoc, ← pauliPhaseUnitary_mul_comm, mul_assoc,
      mem_cliffordHierarchy_one_iff, mem_pauliGroup_iff]
    exact ⟨if b ⬝ᵥ σ⁻¹ 0 then 2 else 0, σ a + σ 0, b', by rw [pauliStringUnitary_eq_mul]⟩

/-- `cnotPerm c t hct` is an affine permutation. -/
theorem cnotPerm_mem_affinePermSubgroup {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotPerm c t hct ∈ affinePermSubgroup n := by
  intro x y; ext j
  by_cases hj : j = t
  · subst hj
    simp only [cnotPerm, Equiv.coe_fn_mk, Function.update_self, Pi.add_apply, Pi.zero_apply,
      bool_add_eq_xor]
    cases x j <;> cases y j <;> cases x c <;> cases y c <;> rfl
  · simp only [cnotPerm, Equiv.coe_fn_mk, Function.update_of_ne hj, Pi.add_apply, Pi.zero_apply,
      bool_add_eq_xor]
    cases x j <;> cases y j <;> rfl

/-- `cnotUnitary c t hct` lies in the Clifford group $\mathcal{CH}_2$. -/
theorem cnotUnitary_mem_cliffordGroup {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotUnitary c t hct ∈ cliffordGroup n :=
  (mem_cliffordGroup_perm_iff_isAffineMap _).mpr (cnotPerm_mem_affinePermSubgroup c t hct)

/-- `wirePerm e` is an affine permutation. -/
theorem wirePerm_mem_affinePermSubgroup {n : ℕ} (e : Equiv.Perm (Fin n)) :
    wirePerm e ∈ affinePermSubgroup n := by
  intro x y; ext j
  simp only [wirePerm_apply, Pi.add_apply, Pi.zero_apply, bool_add_eq_xor]
  cases x (e⁻¹ j) <;> cases y (e⁻¹ j) <;> rfl

/-- Translation `Equiv.addRight a` is an affine permutation. -/
theorem addRight_mem_affinePermSubgroup {n : ℕ} (a : Fin n → Bool) :
    Equiv.addRight a ∈ affinePermSubgroup n := by
  intro x y; ext j
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.zero_apply, bool_add_eq_xor]
  cases x j <;> cases y j <;> cases a j <;> rfl

/-- The subgroup of Clifford permutation gates $\mathcal{P}_C = \mathcal{P} \cap \mathcal{CH}_2$. -/
noncomputable def cliffordPermGroup (n : ℕ) : Subgroup (QubitUnitary n) :=
  permGroup n ⊓ cliffordGroup n

theorem mem_cliffordPermGroup_iff {n : ℕ} (U : QubitUnitary n) :
    U ∈ cliffordPermGroup n ↔ ∃ σ ∈ affinePermSubgroup n, U = permUnitaryHom n σ := by
  constructor
  · rintro ⟨hP, hC⟩
    rcases (isPermutation_iff U).mp ((mem_permGroup_iff U).mp hP) with ⟨σ, rfl⟩
    exact ⟨σ, (mem_cliffordGroup_perm_iff_isAffineMap σ).mp hC, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(mem_permGroup_iff _).mpr ((isPermutation_iff _).mpr ⟨σ, rfl⟩),
      (mem_cliffordGroup_perm_iff_isAffineMap σ).mpr hσ⟩

/-- **Definition 1 (main.tex:105–106)**: Two $n$-qubit permutations $P_1, P_2$ are
**affine equivalent** ($P_1 \approx P_2$) iff $P_1 = L P_2 R$ for affine permutations $L, R$. -/
def AffineEquiv {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∃ L ∈ affinePermSubgroup n, ∃ R ∈ affinePermSubgroup n, P₁ = L * P₂ * R

theorem affineEquiv_iff {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) :
    AffineEquiv P₁ P₂ ↔ ∃ L ∈ affinePermSubgroup n, ∃ R ∈ affinePermSubgroup n, P₁ = L * P₂ * R :=
  Iff.rfl

/-- Affine conjugacy of permutations: $P_1 = A P_2 A^{-1}$ for an affine permutation $A$. -/
def AffineConjugate {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) : Prop :=
  ∃ A ∈ affinePermSubgroup n, P₁ = A * P₂ * A⁻¹

theorem affineConjugate_iff {n : ℕ} (P₁ P₂ : Equiv.Perm (Fin n → Bool)) :
    AffineConjugate P₁ P₂ ↔ ∃ A ∈ affinePermSubgroup n, P₁ = A * P₂ * A⁻¹ :=
  Iff.rfl

/-- Clifford equivalence of unitaries: $U_1 = C_L U_2 C_R$ for $C_L, C_R \in \mathcal{CH}_2$. -/
def CliffordEquiv {n : ℕ} (U₁ U₂ : QubitUnitary n) : Prop :=
  ∃ C_L ∈ cliffordGroup n, ∃ C_R ∈ cliffordGroup n, U₁ = C_L * U₂ * C_R

theorem cliffordEquiv_iff {n : ℕ} (U₁ U₂ : QubitUnitary n) :
    CliffordEquiv U₁ U₂ ↔ ∃ C_L ∈ cliffordGroup n, ∃ C_R ∈ cliffordGroup n, U₁ = C_L * U₂ * C_R :=
  Iff.rfl

theorem affineConjugate_imp_affineEquiv {n : ℕ} {P₁ P₂ : Equiv.Perm (Fin n → Bool)}
    (h : AffineConjugate P₁ P₂) : AffineEquiv P₁ P₂ := by
  rcases h with ⟨A, hA, rfl⟩
  exact ⟨A, hA, A⁻¹, (affinePermSubgroup n).inv_mem hA, rfl⟩

theorem affineEquiv_imp_cliffordEquiv {n : ℕ} {P₁ P₂ : Equiv.Perm (Fin n → Bool)}
    (h : AffineEquiv P₁ P₂) : CliffordEquiv (permUnitaryHom n P₁) (permUnitaryHom n P₂) := by
  rcases h with ⟨L, hL, R, hR, rfl⟩
  exact ⟨permUnitaryHom n L, (mem_cliffordGroup_perm_iff_isAffineMap L).mpr hL,
    permUnitaryHom n R, (mem_cliffordGroup_perm_iff_isAffineMap R).mpr hR, by simp⟩

theorem affineEquiv_equivalence (n : ℕ) : Equivalence (@AffineEquiv n) := by
  refine ⟨fun P => ⟨1, (affinePermSubgroup n).one_mem, 1, (affinePermSubgroup n).one_mem, by simp⟩,
    ?_, ?_⟩
  · rintro P₁ P₂ ⟨L, hL, R, hR, rfl⟩
    exact ⟨L⁻¹, (affinePermSubgroup n).inv_mem hL, R⁻¹, (affinePermSubgroup n).inv_mem hR, by group⟩
  · rintro P₁ P₂ P₃ ⟨L₁, hL₁, R₁, hR₁, rfl⟩ ⟨L₂, hL₂, R₂, hR₂, rfl⟩
    exact ⟨L₁ * L₂, (affinePermSubgroup n).mul_mem hL₁ hL₂,
      R₂ * R₁, (affinePermSubgroup n).mul_mem hR₂ hR₁, by group⟩

theorem affineConjugate_equivalence (n : ℕ) : Equivalence (@AffineConjugate n) := by
  refine ⟨fun P => ⟨1, (affinePermSubgroup n).one_mem, by simp⟩, ?_, ?_⟩
  · rintro P₁ P₂ ⟨A, hA, rfl⟩
    exact ⟨A⁻¹, (affinePermSubgroup n).inv_mem hA, by group⟩
  · rintro P₁ P₂ P₃ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    exact ⟨A₁ * A₂, (affinePermSubgroup n).mul_mem hA₁ hA₂, by group⟩

theorem cliffordEquiv_equivalence (n : ℕ) : Equivalence (@CliffordEquiv n) := by
  refine ⟨fun U => ⟨1, (cliffordGroup n).one_mem, 1, (cliffordGroup n).one_mem, by simp⟩, ?_, ?_⟩
  · rintro U₁ U₂ ⟨L, hL, R, hR, rfl⟩
    exact ⟨L⁻¹, (cliffordGroup n).inv_mem hL, R⁻¹, (cliffordGroup n).inv_mem hR, by group⟩
  · rintro U₁ U₂ U₃ ⟨L₁, hL₁, R₁, hR₁, rfl⟩ ⟨L₂, hL₂, R₂, hR₂, rfl⟩
    exact ⟨L₁ * L₂, (cliffordGroup n).mul_mem hL₁ hL₂,
      R₂ * R₁, (cliffordGroup n).mul_mem hR₂ hR₁, by group⟩

/-- Affine equivalence preserves $\mathcal{CH}_k$ for all $k \ge 2$. -/
theorem AffineEquiv.mem_cliffordHierarchy_iff {n k : ℕ} (hk : 2 ≤ k)
    {P₁ P₂ : Equiv.Perm (Fin n → Bool)} (h : AffineEquiv P₁ P₂) :
    permUnitaryHom n P₁ ∈ cliffordHierarchy n k ↔ permUnitaryHom n P₂ ∈ cliffordHierarchy n k := by
  rcases affineEquiv_imp_cliffordEquiv h with ⟨C_L, hL, C_R, hR, heq⟩
  rw [heq]
  exact mul_clifford_mem_cliffordHierarchy_iff hk hL hR _

/-- Affine equivalence preserves membership in $\mathcal{CH}$. -/
theorem AffineEquiv.inCliffordHierarchy_iff {n : ℕ}
    {P₁ P₂ : Equiv.Perm (Fin n → Bool)} (h : AffineEquiv P₁ P₂) :
    inCliffordHierarchy n (permUnitaryHom n P₁) ↔ inCliffordHierarchy n (permUnitaryHom n P₂) := by
  rcases affineEquiv_imp_cliffordEquiv h with ⟨C_L, hL, C_R, hR, heq⟩
  rw [heq]
  exact mul_clifford_inCliffordHierarchy_iff hL hR _

/-! ### Semi-Clifford and Generalized Semi-Clifford Gates -/

/-- A gate $U$ is **semi-Clifford** ($\mathcal{SC}$) iff $U = C_1 D C_2$ with
$C_1, C_2 \in \mathcal{CH}_2$ and $D$ diagonal. -/
def IsSemiClifford {n : ℕ} (U : QubitUnitary n) : Prop :=
  ∃ C₁ ∈ cliffordGroup n, ∃ C₂ ∈ cliffordGroup n, ∃ D ∈ diagSubgroup n, U = C₁ * D * C₂

theorem isSemiClifford_iff {n : ℕ} (U : QubitUnitary n) :
    IsSemiClifford U ↔
      ∃ C₁ ∈ cliffordGroup n, ∃ C₂ ∈ cliffordGroup n, ∃ D ∈ diagSubgroup n, U = C₁ * D * C₂ :=
  Iff.rfl

/-- A gate $U$ is **generalized semi-Clifford** ($\mathcal{GSC}$) iff $U = C_1 \pi D C_2$
with $C_1, C_2 \in \mathcal{CH}_2$, $\pi$ a permutation, and $D$ diagonal (main.tex:174). -/
def IsGeneralizedSemiClifford {n : ℕ} (U : QubitUnitary n) : Prop :=
  ∃ C₁ ∈ cliffordGroup n, ∃ C₂ ∈ cliffordGroup n,
    ∃ σ : Equiv.Perm (Fin n → Bool), ∃ D ∈ diagSubgroup n,
      U = C₁ * permUnitaryHom n σ * D * C₂

theorem isGeneralizedSemiClifford_iff {n : ℕ} (U : QubitUnitary n) :
    IsGeneralizedSemiClifford U ↔
      ∃ C₁ ∈ cliffordGroup n, ∃ C₂ ∈ cliffordGroup n,
        ∃ σ : Equiv.Perm (Fin n → Bool), ∃ D ∈ diagSubgroup n,
          U = C₁ * permUnitaryHom n σ * D * C₂ :=
  Iff.rfl

theorem IsSemiClifford.isGeneralizedSemiClifford {n : ℕ} {U : QubitUnitary n}
    (h : IsSemiClifford U) : IsGeneralizedSemiClifford U := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, D, hD, rfl⟩
  exact ⟨C₁, hC₁, C₂, hC₂, 1, D, hD, by simp⟩

/-- Clifford equivalence preserves `IsSemiClifford` (Corollary L196). -/
theorem CliffordEquiv.isSemiClifford_iff {n : ℕ} {U₁ U₂ : QubitUnitary n}
    (h : CliffordEquiv U₁ U₂) : IsSemiClifford U₁ ↔ IsSemiClifford U₂ := by
  have fwd : ∀ V₁ V₂ : QubitUnitary n,
      CliffordEquiv V₁ V₂ → IsSemiClifford V₂ → IsSemiClifford V₁ := by
    rintro _ _ ⟨C_L, hL, C_R, hR, rfl⟩ ⟨C₁, hC₁, C₂, hC₂, D, hD, rfl⟩
    exact ⟨C_L * C₁, (cliffordGroup n).mul_mem hL hC₁,
      C₂ * C_R, (cliffordGroup n).mul_mem hC₂ hR, D, hD, by group⟩
  exact ⟨fwd U₂ U₁ ((cliffordEquiv_equivalence n).symm h), fwd U₁ U₂ h⟩

/-- Clifford equivalence preserves `IsGeneralizedSemiClifford`. -/
theorem CliffordEquiv.isGeneralizedSemiClifford_iff {n : ℕ} {U₁ U₂ : QubitUnitary n}
    (h : CliffordEquiv U₁ U₂) :
    IsGeneralizedSemiClifford U₁ ↔ IsGeneralizedSemiClifford U₂ := by
  have fwd : ∀ V₁ V₂ : QubitUnitary n, CliffordEquiv V₁ V₂ →
      IsGeneralizedSemiClifford V₂ → IsGeneralizedSemiClifford V₁ := by
    rintro _ _ ⟨C_L, hL, C_R, hR, rfl⟩ ⟨C₁, hC₁, C₂, hC₂, σ, D, hD, rfl⟩
    exact ⟨C_L * C₁, (cliffordGroup n).mul_mem hL hC₁,
      C₂ * C_R, (cliffordGroup n).mul_mem hC₂ hR, σ, D, hD, by group⟩
  exact ⟨fwd U₂ U₁ ((cliffordEquiv_equivalence n).symm h), fwd U₁ U₂ h⟩

end Papers.arxiv_2507_14370
