module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Gioia, Anton A. Burkov, Taylor L.
   Hughes, "No-go theorem for single time-reversal invariant symmetry-protected Dirac fermions
   in 3+1d", arXiv:2508.19329 (v1), https://arxiv.org/abs/2508.19329. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# IR Dirac Algebra, Nambu Formalism, and Mass Symmetries

Infrared algebraic foundations of arXiv:2508.19329v1 (Sections 2, 3.1, 3.2, Appendix A) under
standard Lean axioms: RG equivariant surjection, single-Weyl chiral mass classification,
4×4 Weyl-basis Dirac Clifford algebra, 8×8 Nambu formalism with 6 masses & `U(2)` completeness,
`Sym₂(ℂ)` Table 2 (`tab:symtomass`), and Lorentz-breaking shift terms `γ⁰ γ⁵ γᵘ`.
-/

@[expose] public section

namespace Papers.arxiv_2508_19329

open Complex Matrix
open scoped Kronecker Matrix

private theorem eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num)
private noncomputable def circleI : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-! ## 1. Renormalization-Group Equivariant Surjection Lemma -/

/-- Uniqueness of the RG symmetry map under surjective `R` and faithful IR action. -/
theorem rgMap_unique {G_UV G_IR A_UV A_IR : Type*}
    [Monoid G_UV] [Monoid G_IR] [MulAction G_UV A_UV] [MulAction G_IR A_IR]
    [FaithfulSMul G_IR A_IR] (R : A_UV → A_IR) (hR : Function.Surjective R)
    (ρ₁ ρ₂ : G_UV → G_IR) (h₁ : ∀ g a, R (g • a) = ρ₁ g • R a)
    (h₂ : ∀ g a, R (g • a) = ρ₂ g • R a) : ρ₁ = ρ₂ := funext fun g =>
  eq_of_smul_eq_smul (α := A_IR) fun b => by obtain ⟨a, rfl⟩ := hR b; rw [← h₁ g a, h₂ g a]

/-- Surjective RG map `R : A_UV → A_IR` onto a faithful `MulAction` forces `ρ` to be a `→*`. -/
def rgMonoidHom {G_UV G_IR A_UV A_IR : Type*}
    [Monoid G_UV] [Monoid G_IR] [MulAction G_UV A_UV] [MulAction G_IR A_IR]
    [FaithfulSMul G_IR A_IR] (R : A_UV → A_IR) (hR : Function.Surjective R)
    (ρ : G_UV → G_IR) (hcomm : ∀ g a, R (g • a) = ρ g • R a) : G_UV →* G_IR where
  toFun := ρ; map_one' := eq_of_smul_eq_smul (α := A_IR) fun b => by
    obtain ⟨a, rfl⟩ := hR b; simpa using (hcomm 1 a).symm
  map_mul' g h := eq_of_smul_eq_smul (α := A_IR) fun b => by
    obtain ⟨a, rfl⟩ := hR b; simp [← hcomm, mul_smul]
@[simp] theorem rgMonoidHom_apply {G_UV G_IR A_UV A_IR : Type*} [Monoid G_UV] [Monoid G_IR]
    [MulAction G_UV A_UV] [MulAction G_IR A_IR] [FaithfulSMul G_IR A_IR] (R : A_UV → A_IR)
    (hR : Function.Surjective R) (ρ : G_UV → G_IR) (hcomm : ∀ g a, R (g • a) = ρ g • R a)
    (g : G_UV) : rgMonoidHom R hR ρ hcomm g = ρ g := rfl

/-- Group-law cocycle identity `ρ(g) ρ(h) ρ((g h)⁻¹) = 1` for the RG symmetry homomorphism. -/
theorem rgMap_mul_mul_inv_eq_one {G_UV G_IR A_UV A_IR : Type*}
    [Group G_UV] [Group G_IR] [MulAction G_UV A_UV] [MulAction G_IR A_IR]
    [FaithfulSMul G_IR A_IR] (R : A_UV → A_IR) (hR : Function.Surjective R)
    (ρ : G_UV → G_IR) (hcomm : ∀ g a, R (g • a) = ρ g • R a) (g h : G_UV) :
    ρ g * ρ h * ρ (g * h)⁻¹ = 1 := by
  let f := rgMonoidHom R hR ρ hcomm
  change f g * f h * f (g * h)⁻¹ = 1; rw [← map_mul, ← map_mul, mul_inv_cancel, map_one]

/-- Specialization of `rgMonoidHom` to permutation and `ℂ`-linear operator actions. -/
def rgHomOfPerm {G_UV G_IR A_UV A_IR : Type*} [Group G_UV] [Group G_IR]
    (R : A_UV → A_IR) (hR : Function.Surjective R) (α_UV : G_UV →* Equiv.Perm A_UV)
    (α_IR : G_IR →* Equiv.Perm A_IR) (hα : Function.Injective α_IR) (ρ : G_UV → G_IR)
    (hcomm : ∀ g a, R (α_UV g a) = α_IR (ρ g) (R a)) : G_UV →* G_IR where
  toFun := ρ; map_one' := hα <| Equiv.ext fun b => by
    obtain ⟨a, rfl⟩ := hR b; simpa [map_one] using (hcomm 1 a).symm
  map_mul' g h := hα <| Equiv.ext fun b => by obtain ⟨a, rfl⟩ := hR b; simp [← hcomm]
/-- Specialization of `rgMonoidHom` to `ℂ`-linear operator actions. -/
def rgHomOfLinear {G_UV G_IR A_UV A_IR : Type*} [Group G_UV] [Group G_IR]
    [AddCommGroup A_UV] [Module ℂ A_UV] [AddCommGroup A_IR] [Module ℂ A_IR]
    (R : A_UV → A_IR) (hR : Function.Surjective R) (α_UV : G_UV →* (A_UV →ₗ[ℂ] A_UV))
    (α_IR : G_IR →* (A_IR →ₗ[ℂ] A_IR)) (hα : Function.Injective α_IR) (ρ : G_UV → G_IR)
    (hcomm : ∀ g a, R (α_UV g a) = α_IR (ρ g) (R a)) : G_UV →* G_IR where
  toFun := ρ; map_one' := hα <| LinearMap.ext fun b => by
    obtain ⟨a, rfl⟩ := hR b; simpa [map_one] using (hcomm 1 a).symm
  map_mul' g h := hα <| LinearMap.ext fun b => by obtain ⟨a, rfl⟩ := hR b; simp [← hcomm]

/-! ## 2. Single Weyl Fermion Chiral Symmetry & Mass Classification -/

/-- Chiral `U(1)` action `z • M = z^2 M` on the single-Weyl complex mass parameter. -/
noncomputable def weylMassAction : Circle →* (ℂ →ₗ[ℂ] ℂ) where
  toFun z := ((z : ℂ) ^ 2) • LinearMap.id; map_one' := LinearMap.ext fun _ => by simp
  map_mul' z w := LinearMap.ext fun _ => by simp [Circle.coe_mul, mul_pow]; ring
@[simp] theorem weylMassAction_apply (z : Circle) (m : ℂ) :
    weylMassAction z m = (z : ℂ) ^ 2 * m := by simp [weylMassAction]

/-- A subgroup `H ≤ Circle` forbids the single-Weyl mass when only `M = 0` is `H`-invariant. -/
def forbidsWeylMass (H : Subgroup Circle) : Prop := ∀ M : ℂ, (∀ z ∈ H, (z : ℂ) ^ 2 * M = M) → M = 0
theorem forbidsWeylMass_iff (H : Subgroup Circle) :
    forbidsWeylMass H ↔ ∃ z ∈ H, (z : ℂ) ^ 2 ≠ 1 := by
  refine ⟨fun h => ?_, fun ⟨z, hz, hzne⟩ M hM => (mul_eq_zero.mp
    (by have := hM z hz; linear_combination this)).resolve_left (sub_ne_zero.mpr hzne)⟩
  by_contra hno; push Not at hno; exact one_ne_zero (h 1 fun z hz => by rw [hno z hz, one_mul])
private theorem circle_sq_eq_one_iff (z : Circle) :
    (z : ℂ) ^ 2 = 1 ↔ z ∈ Subgroup.zpowers (-1 : Circle) := by
  refine ⟨fun h => ?_, fun hz => ?_⟩
  · rcases sq_eq_one_iff.mp h with h1 | h1 <;>
      [exact (Circle.ext (by simpa using h1) : z = 1).symm ▸ Subgroup.one_mem _;
       exact (Circle.ext (by simpa using h1) : z = -1).symm ▸ Subgroup.mem_zpowers (-1)]
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [Circle.coe_zpow, Circle.coe_neg, Circle.coe_one, ← _root_.zpow_natCast,
      ← _root_.zpow_mul, mul_comm k _, _root_.zpow_mul]; norm_num
theorem forbidsWeylMass_iff_not_le_pmOne (H : Subgroup Circle) :
    forbidsWeylMass H ↔ ¬ H ≤ Subgroup.zpowers (-1 : Circle) := by
  rw [forbidsWeylMass_iff, IsConcreteLE.le_iff]
  exact ⟨fun ⟨z, hz, hne⟩ hle => hne ((circle_sq_eq_one_iff z).mpr (hle hz)), fun hnot => by
    push Not at hnot; obtain ⟨z, hz, hnm⟩ := hnot
    exact ⟨z, hz, fun hsq => hnm ((circle_sq_eq_one_iff z).mp hsq)⟩⟩
theorem forbidsWeylMass_top : forbidsWeylMass ⊤ :=
  (forbidsWeylMass_iff ⊤).mpr ⟨circleI, trivial, by change (I : ℂ) ^ 2 ≠ 1; norm_num⟩
theorem forbidsWeylMass_zpowers_exp {n : ℕ} (hn : 2 < n) :
    forbidsWeylMass (Subgroup.zpowers (Circle.exp (2 * Real.pi / n))) := by
  rw [forbidsWeylMass_iff]
  refine ⟨Circle.exp (2 * Real.pi / n), Subgroup.mem_zpowers _, fun hsq => ?_⟩
  have hpow : Circle.exp (2 * Real.pi / n) ^ 2 = 1 := Circle.ext (by simpa using hsq)
  rw [← Circle.exp_natCast_mul, Nat.cast_ofNat, Circle.exp_eq_one] at hpow; obtain ⟨k, hk⟩ := hpow
  have hkz : k * (n : ℤ) = 2 := by exact_mod_cast (show (k : ℝ) * n = 2 by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1 := congrArg (· * (n : ℝ)) hk; field_simp [Real.pi_ne_zero] at h1; linarith)
  rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith [show (2 : ℤ) < n from by exact_mod_cast hn]
theorem forbidsWeylMass_of_two_lt_natCard {H : Subgroup Circle}
    (hH : 2 < Nat.card H) : forbidsWeylMass H := by classical
  rw [forbidsWeylMass_iff_not_le_pmOne]; intro hle
  let f : H → Bool := fun x => decide ((x.1 : ℂ) = 1)
  have hinj : Function.Injective f := fun x y hxy => Subtype.ext <| Circle.ext <| by
    rcases sq_eq_one_iff.mp ((circle_sq_eq_one_iff x.1).mpr (hle x.2)) with hx | hx <;>
      rcases sq_eq_one_iff.mp ((circle_sq_eq_one_iff y.1).mpr (hle y.2)) with hy | hy <;>
      first | exact hx.trans hy.symm | (simp only [f, hx, hy] at hxy; norm_num at hxy)
  have := Nat.card_le_card_of_injective f hinj; simp at this; omega
theorem not_forbidsWeylMass_bot : ¬ forbidsWeylMass ⊥ := by
  rw [forbidsWeylMass_iff]; rintro ⟨z, hz, hne⟩; rw [Subgroup.mem_bot] at hz; subst hz; simp at hne
theorem not_forbidsWeylMass_pmOne : ¬ forbidsWeylMass (Subgroup.zpowers (-1 : Circle)) := by
  rw [forbidsWeylMass_iff_not_le_pmOne]; exact not_not.mpr le_rfl

/-! ## 3. Pauli Matrices & 4×4 Weyl-Basis Dirac Algebra -/

/-- Pauli identity matrix `σ⁰`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := 1
/-- Pauli matrix `σˣ = TauCeti.pauli ![1, 0, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
/-- Pauli matrix `σʸ = TauCeti.pauli ![0, 1, 0]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
/-- Pauli matrix `σᶻ = TauCeti.pauli ![0, 0, 1]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
theorem pauliX_eq_of : pauliX = !![(0 : ℂ), 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, TauCeti.pauli_apply]
theorem pauliY_eq_of : pauliY = !![(0 : ℂ), -I; I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, TauCeti.pauli_apply]
theorem pauliZ_eq_of : pauliZ = !![(1 : ℂ), 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem isHermitian_pauliI : pauliI.IsHermitian := Matrix.isHermitian_one
@[simp] theorem isHermitian_pauliX : pauliX.IsHermitian := TauCeti.isHermitian_pauli _
@[simp] theorem isHermitian_pauliY : pauliY.IsHermitian := TauCeti.isHermitian_pauli _
@[simp] theorem isHermitian_pauliZ : pauliZ.IsHermitian := TauCeti.isHermitian_pauli _
@[simp] theorem pauliI_conjTranspose : pauliIᴴ = pauliI := isHermitian_pauliI.eq
@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := isHermitian_pauliX.eq
@[simp] theorem pauliY_conjTranspose : pauliYᴴ = pauliY := isHermitian_pauliY.eq
@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := isHermitian_pauliZ.eq
@[simp] theorem pauliI_transpose : pauliIᵀ = pauliI := Matrix.transpose_one
@[simp] theorem pauliX_transpose : pauliXᵀ = pauliX := by
  rw [pauliX_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem pauliY_transpose : pauliYᵀ = -pauliY := by
  rw [pauliY_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem pauliZ_transpose : pauliZᵀ = pauliZ := by
  rw [pauliZ_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliI_map_star : pauliI.map star = pauliI := by
  ext; simp [pauliI, Matrix.one_apply, apply_ite]
theorem pauliX_map_star : pauliX.map star = pauliX := by
  rw [pauliX_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliY_map_star : pauliY.map star = -pauliY := by
  rw [pauliY_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_map_star : pauliZ.map star = pauliZ := by
  rw [pauliZ_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem pauliI_sq : pauliI * pauliI = pauliI := one_mul _
@[simp] theorem pauliX_sq : pauliX * pauliX = pauliI := by
  rw [pauliX, TauCeti.pauli_mul_self]; simp [pauliI, dotProduct, Fin.sum_univ_three]
@[simp] theorem pauliY_sq : pauliY * pauliY = pauliI := by
  rw [pauliY, TauCeti.pauli_mul_self]; simp [pauliI, dotProduct, Fin.sum_univ_three]
@[simp] theorem pauliZ_sq : pauliZ * pauliZ = pauliI := by
  rw [pauliZ, TauCeti.pauli_mul_self]; simp [pauliI, dotProduct, Fin.sum_univ_three]
theorem pauliX_mul_pauliY : pauliX * pauliY = I • pauliZ := by
  rw [pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliY_mul_pauliZ : pauliY * pauliZ = I • pauliX := by
  rw [pauliY_eq_of, pauliZ_eq_of, pauliX_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_mul_pauliX : pauliZ * pauliX = I • pauliY := by
  rw [pauliZ_eq_of, pauliX_eq_of, pauliY_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliY_mul_pauliX : pauliY * pauliX = -(I • pauliZ) := by
  rw [pauliY_eq_of, pauliX_eq_of, pauliZ_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(I • pauliX) := by
  rw [pauliZ_eq_of, pauliY_eq_of, pauliX_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(I • pauliY) := by
  rw [pauliX_eq_of, pauliZ_eq_of, pauliY_eq_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem pauliX_mul_pauliY_add : pauliX * pauliY + pauliY * pauliX = 0 := by
  rw [pauliX_mul_pauliY, pauliY_mul_pauliX, add_neg_cancel]
@[simp] theorem pauliY_mul_pauliZ_add : pauliY * pauliZ + pauliZ * pauliY = 0 := by
  rw [pauliY_mul_pauliZ, pauliZ_mul_pauliY, add_neg_cancel]
@[simp] theorem pauliZ_mul_pauliX_add : pauliZ * pauliX + pauliX * pauliZ = 0 := by
  rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, add_neg_cancel]

@[local simp] private theorem neg_kronecker {l m n p : Type*} (A : Matrix l m ℂ)
    (B : Matrix n p ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp
@[local simp] private theorem kronecker_neg {l m n p : Type*} (A : Matrix l m ℂ)
    (B : Matrix n p ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext; simp
private theorem kronecker_map_star {l m n p : Type*} (A : Matrix l m ℂ) (B : Matrix n p ℂ) :
    (A ⊗ₖ B).map star = A.map star ⊗ₖ B.map star := by ext; simp
private def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliI | 1 => pauliX | 2 => pauliY | 3 => pauliZ
private def pauliStarSign (i : Fin 4) : ℤ := if i = 2 then -1 else 1
private def pauliTauPHSign (i : Fin 4) : ℤ := if i = 3 then -1 else 1
private def pauliCommSign (a b : Fin 4) : ℤ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1
private theorem pauli4_conj_eq (a b : Fin 4) :
    pauli4 a * pauli4 b * pauli4 a = (pauliCommSign a b : ℂ) • pauli4 b := by
  fin_cases a <;> fin_cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli4, pauliCommSign, pauliI, pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]
private theorem clifford_sum_sq {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (v : Fin m → ℂ) (g : Fin m → Matrix d d ℂ) (η : Fin m → ℂ)
    (hsq : ∀ i, g i * g i = η i • 1) (hanti : ∀ i j, i ≠ j → g i * g j + g j * g i = 0) :
    (∑ i : Fin m, v i • g i) ^ 2 = (∑ i : Fin m, v i ^ 2 * η i) • (1 : Matrix d d ℂ) := by
  have hp (i j : Fin m) : (v i * v j) • (g i * g j) + (v j * v i) • (g j * g i) =
      if i = j then (2 * (v i ^ 2 * η i)) • (1 : Matrix d d ℂ) else 0 := by
    split_ifs with h
    · subst h; rw [← smul_add, ← two_smul ℂ, hsq, smul_smul, smul_smul]; congr 1; ring
    · rw [mul_comm (v j) (v i), ← smul_add, hanti i j h, smul_zero]
  refine smul_right_injective (Matrix d d ℂ) (by norm_num : (2 : ℂ) ≠ 0) ?_
  dsimp only; rw [two_smul ℂ, sq, Finset.sum_mul_sum]; simp_rw [smul_mul_smul_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib, hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_smul, ← Finset.mul_sum, smul_smul]

/-- Weyl-basis Dirac matrix `γ⁰ = σˣ ⊗ 1`. -/
def gamma0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX ⊗ₖ pauliI
/-- Weyl-basis Dirac matrix `γ¹ = i σʸ ⊗ sˣ`. -/
def gamma1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (I • pauliY) ⊗ₖ pauliX
/-- Weyl-basis Dirac matrix `γ² = i σʸ ⊗ sʸ`. -/
def gamma2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (I • pauliY) ⊗ₖ pauliY
/-- Weyl-basis Dirac matrix `γ³ = i σʸ ⊗ sᶻ`. -/
def gamma3 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (I • pauliY) ⊗ₖ pauliZ
/-- Indexed Weyl-basis Dirac gamma matrices `γ⁰..γ³`. -/
def gamma : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => gamma0 | 1 => gamma1 | 2 => gamma2 | 3 => gamma3
/-- Chiral matrix `γ⁵ = -(σᶻ ⊗ 1)`. -/
def gamma5 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := -(pauliZ ⊗ₖ pauliI)
/-- Charge-conjugation matrix `Ĉ = i γ⁰ γ² = -i σᶻ ⊗ sʸ`. -/
def chargeConjTrue : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := I • (gamma0 * gamma2)
/-- Sign-flipped expression `i σᶻ ⊗ sʸ` printed in `eq:weylbasis`. -/
def chargeConjPaper : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (I • pauliZ) ⊗ₖ pauliY
/-- Minkowski metric signature `(1, -1, -1, -1)`. -/
def minkowskiEta : Fin 4 → ℂ := ![1, -1, -1, -1]
private theorem ipauliy_sq : (I • pauliY) * (I • pauliY) = -pauliI := by
  rw [smul_mul_smul_comm, pauliY_sq, I_mul_I, neg_one_smul]
private theorem spatial_sq {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : S * S = pauliI) :
    ((I • pauliY) ⊗ₖ S) * ((I • pauliY) ⊗ₖ S) = -1 := by
  rw [← mul_kronecker_mul, ipauliy_sq, hS, neg_kronecker, pauliI, one_kronecker_one]
theorem gamma0_sq : gamma0 * gamma0 = 1 := by
  rw [gamma0, ← mul_kronecker_mul, pauliX_sq, pauliI_sq, pauliI, one_kronecker_one]
theorem gamma1_sq : gamma1 * gamma1 = -1 := spatial_sq pauliX_sq
theorem gamma2_sq : gamma2 * gamma2 = -1 := spatial_sq pauliY_sq
theorem gamma3_sq : gamma3 * gamma3 = -1 := spatial_sq pauliZ_sq
theorem gamma_sq (μ : Fin 4) : gamma μ * gamma μ = minkowskiEta μ • 1 := by
  fin_cases μ <;> simp [gamma, gamma0_sq, gamma1_sq, gamma2_sq, gamma3_sq, minkowskiEta]
private theorem gamma0_anticomm_spatial {S : Matrix (Fin 2) (Fin 2) ℂ} :
    gamma0 * ((I • pauliY) ⊗ₖ S) + ((I • pauliY) ⊗ₖ S) * gamma0 = 0 := by
  rw [gamma0, ← mul_kronecker_mul, ← mul_kronecker_mul, pauliI, one_mul, mul_one, mul_smul_comm,
    smul_mul_assoc, pauliX_mul_pauliY, pauliY_mul_pauliX]
  simp only [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, neg_kronecker, neg_add_cancel]
private theorem spatial_anticomm {S T : Matrix (Fin 2) (Fin 2) ℂ} (hST : S * T + T * S = 0) :
    ((I • pauliY) ⊗ₖ S) * ((I • pauliY) ⊗ₖ T) + ((I • pauliY) ⊗ₖ T) * ((I • pauliY) ⊗ₖ S) = 0 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ipauliy_sq, neg_kronecker, neg_kronecker,
    ← neg_add, ← kronecker_add, hST, kronecker_zero, neg_zero]
theorem gamma_anticomm_ne {μ ν : Fin 4} (h : μ ≠ ν) :
    gamma μ * gamma ν + gamma ν * gamma μ = 0 := by
  wlog hlt : μ < ν
  · rw [add_comm]; exact this h.symm (lt_of_le_of_ne (not_lt.mp hlt) h.symm)
  fin_cases μ <;> fin_cases ν <;> try exact absurd hlt (by decide)
  all_goals first | exact gamma0_anticomm_spatial | exact spatial_anticomm (by
    first | exact pauliX_mul_pauliY_add | exact pauliY_mul_pauliZ_add |
      (rw [add_comm]; exact pauliZ_mul_pauliX_add))
theorem gamma_clifford (μ ν : Fin 4) : gamma μ * gamma ν + gamma ν * gamma μ =
    (if μ = ν then (2 : ℂ) * minkowskiEta μ else 0) • 1 := by
  by_cases h : μ = ν
  · subst h; simp [gamma_sq, ← two_smul ℂ, smul_smul]
  · simp [h, gamma_anticomm_ne h]
@[simp] theorem isHermitian_gamma0 : gamma0.IsHermitian := by
  rw [IsHermitian, gamma0, conjTranspose_kronecker, pauliX_conjTranspose, pauliI_conjTranspose]
@[simp] theorem isHermitian_gamma5 : gamma5.IsHermitian := by
  rw [IsHermitian, gamma5, conjTranspose_neg, conjTranspose_kronecker, pauliZ_conjTranspose,
    pauliI_conjTranspose]
private theorem herm_ct {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᴴ = S) :
    ((I • pauliY) ⊗ₖ S)ᴴ = -((I • pauliY) ⊗ₖ S) := by
  rw [conjTranspose_kronecker, conjTranspose_smul, pauliY_conjTranspose, hS]; simp [smul_kronecker]
private theorem symm_tr {S : Matrix (Fin 2) (Fin 2) ℂ} (hS : Sᵀ = S) :
    ((I • pauliY) ⊗ₖ S)ᵀ = -((I • pauliY) ⊗ₖ S) := by
  rw [← kroneckerMap_transpose, transpose_smul, pauliY_transpose, hS, smul_neg, neg_kronecker]
@[simp] theorem gamma1_conjTranspose : gamma1ᴴ = -gamma1 := herm_ct pauliX_conjTranspose
@[simp] theorem gamma2_conjTranspose : gamma2ᴴ = -gamma2 := herm_ct pauliY_conjTranspose
@[simp] theorem gamma3_conjTranspose : gamma3ᴴ = -gamma3 := herm_ct pauliZ_conjTranspose
@[simp] theorem gamma0_transpose : gamma0ᵀ = gamma0 := by simp [gamma0, ← kroneckerMap_transpose]
@[simp] theorem gamma5_transpose : gamma5ᵀ = gamma5 := by simp [gamma5, ← kroneckerMap_transpose]
@[simp] theorem gamma1_transpose : gamma1ᵀ = -gamma1 := symm_tr pauliX_transpose
@[simp] theorem gamma2_transpose : gamma2ᵀ = gamma2 := by simp [gamma2, ← kroneckerMap_transpose]
@[simp] theorem gamma3_transpose : gamma3ᵀ = -gamma3 := symm_tr pauliZ_transpose
theorem gamma5_eq_mul : gamma5 = I • (gamma0 * gamma1 * gamma2 * gamma3) := by
  rw [gamma0, gamma1, gamma2, gamma3, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    show pauliX * (I • pauliY) * (I • pauliY) * (I • pauliY) = pauliZ from by
      rw [mul_assoc _ (I • pauliY) _, ipauliy_sq, pauliI, mul_neg, mul_one,
        mul_smul_comm, pauliX_mul_pauliY, smul_smul, I_mul_I, neg_one_smul, neg_neg],
    show pauliI * pauliX * pauliY * pauliZ = I • pauliI from by
      rw [show pauliI * pauliX = pauliX from one_mul _, pauliX_mul_pauliY, smul_mul_assoc,
        pauliZ_sq], kronecker_smul, smul_smul, I_mul_I, neg_one_smul, gamma5]
@[simp] theorem gamma5_sq : gamma5 * gamma5 = 1 := by
  rw [gamma5, neg_mul_neg, ← mul_kronecker_mul, pauliZ_sq, pauliI_sq, pauliI, one_kronecker_one]
theorem gamma5_anticomm (μ : Fin 4) : gamma5 * gamma μ + gamma μ * gamma5 = 0 := by
  fin_cases μ <;> simp only [gamma, gamma5, gamma0, gamma1, gamma2, gamma3, neg_mul, mul_neg,
    ← mul_kronecker_mul, pauliI, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_neg,
    smul_kronecker, ← neg_add]
  · rw [← add_kronecker, pauliZ_mul_pauliX_add, zero_kronecker, neg_zero]
  all_goals rw [← smul_add, ← add_kronecker, add_comm (pauliZ * pauliY), pauliY_mul_pauliZ_add,
    zero_kronecker, smul_zero, neg_zero]
theorem chargeConjTrue_eq : chargeConjTrue = -((I • pauliZ) ⊗ₖ pauliY) := by
  rw [chargeConjTrue, gamma0, gamma2, ← mul_kronecker_mul, pauliI, one_mul, mul_smul_comm,
    pauliX_mul_pauliY, smul_kronecker, smul_smul, I_mul_I, neg_one_smul]
theorem chargeConjTrue_eq_neg_paper : chargeConjTrue = -chargeConjPaper := chargeConjTrue_eq
theorem chargeConjTrue_ne_paper : chargeConjTrue ≠ chargeConjPaper := by
  intro h
  have h01 := congrFun (congrFun h ((0 : Fin 2), (0 : Fin 2))) ((0 : Fin 2), (1 : Fin 2))
  simp [chargeConjTrue_eq, chargeConjPaper, pauliZ_eq_of, pauliY_eq_of] at h01
  norm_num at h01
@[simp] theorem chargeConjTrue_sq : chargeConjTrue * chargeConjTrue = -1 := by
  rw [chargeConjTrue_eq, neg_mul_neg, ← mul_kronecker_mul, smul_mul_smul_comm, I_mul_I,
    neg_one_smul, pauliZ_sq, pauliY_sq, neg_kronecker, pauliI, one_kronecker_one]
private theorem cConj_pauli (a b : Fin 4) :
    chargeConjTrue * (pauli4 a ⊗ₖ pauli4 b) * (-chargeConjTrue) =
      ((pauliCommSign 3 a * pauliCommSign 2 b : ℤ) : ℂ) • (pauli4 a ⊗ₖ pauli4 b) := by
  simp only [chargeConjTrue_eq, neg_neg, neg_mul, ← mul_kronecker_mul, mul_smul_comm,
    smul_mul_assoc, smul_smul, I_mul_I, neg_one_smul, neg_kronecker, neg_neg]
  rw [show pauliZ = pauli4 3 from rfl, show pauliY = pauli4 2 from rfl, pauli4_conj_eq,
    pauli4_conj_eq, smul_kronecker, kronecker_smul, smul_smul]; push_cast; rfl
theorem chargeConjTrue_conj_gamma (μ : Fin 4) :
    chargeConjTrue * gamma μ * (-chargeConjTrue) = -(gamma μ)ᵀ := by
  fin_cases μ <;> dsimp only [gamma]
  · rw [gamma0_transpose, gamma0, show pauliX ⊗ₖ pauliI = pauli4 1 ⊗ₖ pauli4 0 from rfl,
      cConj_pauli]; norm_num [pauliCommSign]
  · rw [gamma1_transpose, gamma1, neg_neg, smul_kronecker, mul_smul_comm, smul_mul_assoc,
      show pauliY ⊗ₖ pauliX = pauli4 2 ⊗ₖ pauli4 1 from rfl, cConj_pauli]; simp [pauliCommSign]
  · rw [gamma2_transpose, gamma2, smul_kronecker, mul_smul_comm, smul_mul_assoc,
      show pauliY ⊗ₖ pauliY = pauli4 2 ⊗ₖ pauli4 2 from rfl, cConj_pauli]; simp [pauliCommSign]
  · rw [gamma3_transpose, gamma3, neg_neg, smul_kronecker, mul_smul_comm, smul_mul_assoc,
      show pauliY ⊗ₖ pauliZ = pauli4 2 ⊗ₖ pauli4 3 from rfl, cConj_pauli]; simp [pauliCommSign]

/-- Canonical Minkowski quadratic form `v ↦ v₀² - v₁² - v₂² - v₃²` and `CliffordAlgebra` map. -/
noncomputable def minkowskiQuadForm : QuadraticForm ℂ (Fin 4 → ℂ) :=
  QuadraticMap.proj 0 0 - QuadraticMap.proj 1 1 - QuadraticMap.proj 2 2 - QuadraticMap.proj 3 3
theorem minkowskiQuadForm_apply (v : Fin 4 → ℂ) :
    minkowskiQuadForm v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  simp only [minkowskiQuadForm, sub_apply, QuadraticMap.proj_apply]; ring
/-- `ℂ`-linear map `v ↦ ∑ μ, v μ γᵘ` generating the Dirac Clifford algebra. -/
noncomputable def diracLinearMap : (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ where
  toFun v := ∑ μ : Fin 4, v μ • gamma μ
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]
theorem diracLinearMap_sq (v : Fin 4 → ℂ) : diracLinearMap v * diracLinearMap v =
    algebraMap ℂ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (minkowskiQuadForm v) := by
  rw [Algebra.algebraMap_eq_smul_one, ← sq]
  simpa [diracLinearMap, minkowskiQuadForm_apply, minkowskiEta, Fin.sum_univ_four, sub_eq_add_neg]
    using clifford_sum_sq v gamma minkowskiEta gamma_sq (fun _ _ => gamma_anticomm_ne)
/-- Universal `ℂ`-algebra homomorphism from `CliffordAlgebra minkowskiQuadForm`
to `4×4` matrices. -/
noncomputable def diracCliffordHom :
    CliffordAlgebra minkowskiQuadForm →ₐ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CliffordAlgebra.lift minkowskiQuadForm ⟨diracLinearMap, diracLinearMap_sq⟩
@[simp] theorem diracCliffordHom_iota (v : Fin 4 → ℂ) :
    diracCliffordHom (CliffordAlgebra.ι minkowskiQuadForm v) = ∑ μ : Fin 4, v μ • gamma μ :=
  CliffordAlgebra.lift_ι_apply _ _ v
theorem diracCliffordHom_iota_single (μ : Fin 4) :
    diracCliffordHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single μ 1)) = gamma μ := by
  simp [Pi.single_apply]

/-! ## 4. 8×8 Nambu Formalism, 6 Dirac Masses, Completeness & U(2) Generators -/

/-- Nambu particle-hole operator `τˣ ⊗ 1 ⊗ 1`. -/
def nambuPHOp : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  pauliX ⊗ₖ (pauliI ⊗ₖ pauliI)
/-- Particle-hole redundancy condition `τˣ H* τˣ = -H` in the `8×8` Nambu basis. -/
def nambuPHCond (H : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) : Prop :=
  nambuPHOp * H.map star * nambuPHOp = -H
theorem nambuPHCond_iff (H : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :
    nambuPHCond H ↔ nambuPHOp * H.map star * nambuPHOp = -H := Iff.rfl
/-- Kinetic matrices `K_0, K_1, K_2` in the `8×8` Nambu Dirac Hamiltonian. -/
def nambuK : Fin 3 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ
  | 0 => pauliI ⊗ₖ (pauliZ ⊗ₖ pauliX)
  | 1 => pauliZ ⊗ₖ (pauliZ ⊗ₖ pauliY)
  | 2 => pauliI ⊗ₖ (pauliZ ⊗ₖ pauliZ)
/-- Six anticommuting Dirac mass matrices `M₁..M₆` in the `8×8` Nambu basis. -/
def nambuMassMat : Fin 6 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ
  | 0 => pauliZ ⊗ₖ (pauliX ⊗ₖ pauliI) | 1 => pauliI ⊗ₖ (pauliY ⊗ₖ pauliI)
  | 2 => pauliY ⊗ₖ (pauliZ ⊗ₖ pauliY) | 3 => pauliY ⊗ₖ (pauliI ⊗ₖ pauliY)
  | 4 => pauliX ⊗ₖ (pauliZ ⊗ₖ pauliY) | 5 => pauliX ⊗ₖ (pauliI ⊗ₖ pauliY)
/-- Four `U(2)` symmetry generators in the `8×8` Nambu basis. -/
def nambuU2Gen : Fin 4 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ
  | 0 => pauliZ ⊗ₖ (pauliI ⊗ₖ pauliI) | 1 => pauliZ ⊗ₖ (pauliZ ⊗ₖ pauliI)
  | 2 => pauliX ⊗ₖ (pauliX ⊗ₖ pauliY) | 3 => pauliY ⊗ₖ (pauliX ⊗ₖ pauliY)

private def pauli8 (i j k : Fin 4) : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  pauli4 i ⊗ₖ (pauli4 j ⊗ₖ pauli4 k)
private def kIdx : Fin 3 → Fin 4 × Fin 4 × Fin 4 | 0 => (0, 3, 1) | 1 => (3, 3, 2) | 2 => (0, 3, 3)
private def massIdx : Fin 6 → Fin 4 × Fin 4 × Fin 4
  | 0 => (3, 1, 0) | 1 => (0, 2, 0) | 2 => (2, 3, 2)
  | 3 => (2, 0, 2) | 4 => (1, 3, 2) | 5 => (1, 0, 2)
private def u2Idx : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | 0 => (3, 0, 0) | 1 => (3, 3, 0) | 2 => (1, 1, 2) | 3 => (2, 1, 2)
private theorem nambuK_eq_pauli8 (j : Fin 3) :
    nambuK j = pauli8 (kIdx j).1 (kIdx j).2.1 (kIdx j).2.2 := by fin_cases j <;> rfl
private theorem nambuMassMat_eq_pauli8 (α : Fin 6) :
    nambuMassMat α = pauli8 (massIdx α).1 (massIdx α).2.1 (massIdx α).2.2 := by fin_cases α <;> rfl
private theorem nambuU2Gen_eq_pauli8 (a : Fin 4) :
    nambuU2Gen a = pauli8 (u2Idx a).1 (u2Idx a).2.1 (u2Idx a).2.2 := by fin_cases a <;> rfl
private theorem isHermitian_pauli4 (i : Fin 4) : (pauli4 i).IsHermitian := by
  fin_cases i <;> simp [pauli4]
private theorem isHermitian_pauli8 (i j k : Fin 4) : (pauli8 i j k).IsHermitian := by
  rw [IsHermitian, pauli8, conjTranspose_kronecker, conjTranspose_kronecker,
    (isHermitian_pauli4 i).eq, (isHermitian_pauli4 j).eq, (isHermitian_pauli4 k).eq]
private theorem pauli4_sq (i : Fin 4) : pauli4 i * pauli4 i = 1 := by
  fin_cases i <;> simp [pauli4, pauliI]
private theorem pauli8_sq (i j k : Fin 4) : pauli8 i j k * pauli8 i j k = 1 := by
  rw [pauli8, ← mul_kronecker_mul, ← mul_kronecker_mul, pauli4_sq, pauli4_sq, pauli4_sq]; simp
private theorem pauli4_trace_mul (i j : Fin 4) :
    (pauli4 i * pauli4 j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauli4, pauliI, pauliX_eq_of, pauliY_eq_of,
    pauliZ_eq_of, Matrix.trace_fin_two] <;> norm_num
private theorem pauli8_trace_mul (i j k i' j' k' : Fin 4) :
    (pauli8 i j k * pauli8 i' j' k').trace = if i = i' ∧ j = j' ∧ k = k' then 8 else 0 := by
  rw [pauli8, pauli8, ← mul_kronecker_mul, ← mul_kronecker_mul, trace_kronecker, trace_kronecker,
    pauli4_trace_mul, pauli4_trace_mul, pauli4_trace_mul]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
    simp [hi, hj, hk]; norm_num
private theorem pauli8_trace_sum_mul (c : Fin 4 × Fin 4 × Fin 4 → ℂ) (p : Fin 4 × Fin 4 × Fin 4) :
    ((∑ q, c q • pauli8 q.1 q.2.1 q.2.2) * pauli8 p.1 p.2.1 p.2.2).trace = c p * 8 := by
  have hiff (q : Fin 4 × Fin 4 × Fin 4) : (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) ↔ q = p :=
    by simp [Prod.ext_iff]
  simp only [Finset.sum_mul, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    pauli8_trace_mul, hiff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem pauli8_li :
    LinearIndependent ℂ (fun p : Fin 4 × Fin 4 × Fin 4 => pauli8 p.1 p.2.1 p.2.2) := by
  rw [Fintype.linearIndependent_iff]; intro c hc p
  have hm := congrArg (fun M => (M * pauli8 p.1 p.2.1 p.2.2).trace) hc
  rw [pauli8_trace_sum_mul, Matrix.zero_mul, Matrix.trace_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (by norm_num)
private theorem pauli8_expand (H : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :
    H = ∑ p : Fin 4 × Fin 4 × Fin 4,
      ((8 : ℂ)⁻¹ * (H * pauli8 p.1 p.2.1 p.2.2).trace) • pauli8 p.1 p.2.1 p.2.2 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((pauli8_li.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])).symm ▸
      Submodule.mem_top : H ∈ _)
  exact hc.symm.trans (Finset.sum_congr rfl fun p _ => congrArg (· • pauli8 p.1 p.2.1 p.2.2)
    (by rw [← hc, pauli8_trace_sum_mul]; ring))
private theorem pauli4_map_star_eq (i : Fin 4) :
    (pauli4 i).map star = (pauliStarSign i : ℂ) • pauli4 i := by
  fin_cases i <;> simp only [pauli4, pauliStarSign, pauliI_map_star, pauliX_map_star,
    pauliY_map_star, pauliZ_map_star] <;> norm_num
private theorem pauli4_tauPH_eq (i : Fin 4) :
    pauliX * (pauli4 i).map star * pauliX = (pauliTauPHSign i : ℂ) • pauli4 i := by
  rw [pauli4_map_star_eq, mul_smul_comm, smul_mul_assoc]
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauli4, pauliStarSign, pauliTauPHSign, pauliI, pauliX_eq_of, pauliY_eq_of, pauliZ_eq_of]
private def nambuKConjSign : Fin 3 → Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0, _, j, k => pauliCommSign 3 j * pauliCommSign 1 k
  | 1, i, j, k => pauliCommSign 3 i * pauliCommSign 3 j * pauliCommSign 2 k
  | 2, _, j, k => pauliCommSign 3 j * pauliCommSign 3 k
private theorem pauliCommSign_zero (i : Fin 4) : pauliCommSign 0 i = 1 := by simp [pauliCommSign]
private theorem nambuK_conj_pauli8 (m : Fin 3) (i j k : Fin 4) :
    nambuK m * pauli8 i j k * nambuK m = (nambuKConjSign m i j k : ℂ) • pauli8 i j k := by
  rw [nambuK_eq_pauli8 m]
  fin_cases m <;> simp only [kIdx, pauli8, ← mul_kronecker_mul, pauli4_conj_eq, smul_kronecker,
    kronecker_smul, smul_smul, nambuKConjSign, pauliCommSign_zero, Int.cast_one] <;>
    (congr 1; push_cast; ring)
private theorem nambuPH_pauli8_eq (i j k : Fin 4) :
    nambuPHOp * (pauli8 i j k).map star * nambuPHOp =
      ((pauliTauPHSign i * pauliStarSign j * pauliStarSign k : ℤ) : ℂ) • pauli8 i j k := by
  rw [nambuPHOp, pauli8, kronecker_map_star, kronecker_map_star, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, pauliI, mul_one, one_mul,
    mul_one, one_mul, pauli4_tauPH_eq, pauli4_map_star_eq, pauli4_map_star_eq]
  simp only [smul_kronecker, kronecker_smul, smul_smul]; congr 1; push_cast; ring
theorem isHermitian_nambuK (j : Fin 3) : (nambuK j).IsHermitian :=
  nambuK_eq_pauli8 j ▸ isHermitian_pauli8 _ _ _
theorem nambuK_sq (j : Fin 3) : nambuK j * nambuK j = 1 := nambuK_eq_pauli8 j ▸ pauli8_sq _ _ _
private theorem nambuK_anticomm_pauli8 {j : Fin 3} {p : Fin 4 × Fin 4 × Fin 4}
    (hp : nambuKConjSign j p.1 p.2.1 p.2.2 = -1) :
    pauli8 p.1 p.2.1 p.2.2 * nambuK j + nambuK j * pauli8 p.1 p.2.1 p.2.2 = 0 := by
  have h := congrArg (· * nambuK j) (nambuK_conj_pauli8 j p.1 p.2.1 p.2.2)
  simp only [hp, Int.cast_neg, Int.cast_one, neg_one_smul, mul_assoc, nambuK_sq, mul_one,
    neg_mul] at h; rw [h, add_neg_cancel]
private theorem nambuK_comm_pauli8 {j : Fin 3} {p : Fin 4 × Fin 4 × Fin 4}
    (hp : nambuKConjSign j p.1 p.2.1 p.2.2 = 1) :
    pauli8 p.1 p.2.1 p.2.2 * nambuK j = nambuK j * pauli8 p.1 p.2.1 p.2.2 := by
  have h := congrArg (· * nambuK j) (nambuK_conj_pauli8 j p.1 p.2.1 p.2.2)
  simp only [hp, Int.cast_one, one_smul, mul_assoc, nambuK_sq, mul_one] at h; exact h.symm
theorem nambuK_anticomm_ne {j k : Fin 3} (h : j ≠ k) :
    nambuK j * nambuK k + nambuK k * nambuK j = 0 := by
  rw [nambuK_eq_pauli8 k, add_comm]; exact nambuK_anticomm_pauli8 (by
    fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl h | simp [kIdx, nambuKConjSign, pauliCommSign])
theorem nambuPH_nambuK_even (j : Fin 3) :
    nambuPHOp * (nambuK j).map star * nambuPHOp = nambuK j := by
  rw [nambuK_eq_pauli8, nambuPH_pauli8_eq]
  fin_cases j <;> simp [kIdx, pauliTauPHSign, pauliStarSign]
theorem nambuPHCond_i_nambuK (j : Fin 3) : nambuPHCond (I • nambuK j) := by
  have hm : (I • nambuK j).map star = (-I) • (nambuK j).map star := by ext r c; simp
  rw [nambuPHCond, hm, mul_smul_comm, smul_mul_assoc, neg_smul, nambuPH_nambuK_even]
theorem nambuPH_kin_eq_neg (k : Fin 3 → ℝ) :
    nambuPHOp * (∑ j : Fin 3, ((-k j : ℝ) : ℂ) • nambuK j).map star * nambuPHOp =
      -(∑ j : Fin 3, (k j : ℂ) • nambuK j) := by
  rw [show (∑ j : Fin 3, ((-k j : ℝ) : ℂ) • nambuK j).map star = ∑ j : Fin 3, (-(k j : ℂ)) •
      (nambuK j).map star by ext; simp [Matrix.sum_apply, Complex.conj_ofReal],
    Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_smul_comm, smul_mul_assoc, nambuPH_nambuK_even, neg_smul, Finset.sum_neg_distrib]
theorem isHermitian_nambuMassMat (α : Fin 6) : (nambuMassMat α).IsHermitian :=
  nambuMassMat_eq_pauli8 α ▸ isHermitian_pauli8 _ _ _
theorem nambuMassMat_sq (α : Fin 6) : nambuMassMat α * nambuMassMat α = 1 :=
  nambuMassMat_eq_pauli8 α ▸ pauli8_sq _ _ _
theorem nambuPHCond_nambuMassMat (α : Fin 6) : nambuPHCond (nambuMassMat α) := by
  rw [nambuPHCond, nambuMassMat_eq_pauli8, nambuPH_pauli8_eq]
  fin_cases α <;> simp [massIdx, pauliTauPHSign, pauliStarSign]
theorem nambuMassMat_anticomm_nambuK (α : Fin 6) (j : Fin 3) :
    nambuMassMat α * nambuK j + nambuK j * nambuMassMat α = 0 := by
  rw [nambuMassMat_eq_pauli8]; exact nambuK_anticomm_pauli8 (by
    fin_cases α <;> fin_cases j <;> simp [massIdx, nambuKConjSign, pauliCommSign])

/-- Single-mass gap identity: `(∑ j, k_j K_j + m M_α)² = (∑ j, k_j² + m²) • 1`. -/
theorem nambu_single_mass_gap_sq (k : Fin 3 → ℝ) (m : ℝ) (α : Fin 6) :
    (∑ j : Fin 3, (k j : ℂ) • nambuK j + (m : ℂ) • nambuMassMat α) ^ 2 =
      ((∑ j : Fin 3, (k j : ℂ) ^ 2) + (m : ℂ) ^ 2) •
        (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) := by
  let A := ∑ j : Fin 3, (k j : ℂ) • nambuK j; let B := (m : ℂ) • nambuMassMat α
  have hAB : A * B + B * A = 0 := by
    simp only [A, B, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, smul_mul_smul_comm]
    exact Finset.sum_eq_zero fun j _ => by
      rw [mul_comm (m : ℂ) (k j : ℂ), ← smul_add, add_comm (nambuK j * _),
        nambuMassMat_anticomm_nambuK, smul_zero]
  rw [sq, add_mul, mul_add, mul_add, add_assoc (A * A), ← add_assoc (A * B), hAB, zero_add, ← sq,
    show A ^ 2 = (∑ j : Fin 3, (k j : ℂ) ^ 2) • 1 from (by
      simpa [A] using clifford_sum_sq (fun j => (k j : ℂ)) nambuK (fun _ => 1)
        (fun j => by simp [nambuK_sq]) (fun _ _ => nambuK_anticomm_ne)),
    show B * B = ((m : ℂ) ^ 2) • 1 from by rw [smul_mul_smul_comm, nambuMassMat_sq, ← sq], add_smul]
theorem linearIndependent_nambuMassMat : LinearIndependent ℝ nambuMassMat :=
  (show nambuMassMat = fun α => pauli8 (massIdx α).1 (massIdx α).2.1 (massIdx α).2.2 from
    funext nambuMassMat_eq_pauli8) ▸ (pauli8_li.comp massIdx (by decide)).restrict_scalars' ℝ
theorem nambuMass_finrank : Module.finrank ℝ (Submodule.span ℝ (Set.range nambuMassMat)) = 6 := by
  rw [finrank_span_eq_card linearIndependent_nambuMassMat, Fintype.card_fin]
private theorem mass_sign_cases (i j k : Fin 4) : (i, j, k) ∈ Finset.image massIdx Finset.univ ∨
    pauliTauPHSign i * pauliStarSign j * pauliStarSign k = 1 ∨ nambuKConjSign 0 i j k = 1 ∨
    nambuKConjSign 1 i j k = 1 ∨ nambuKConjSign 2 i j k = 1 := by revert i j k; decide
private theorem u2_sign_cases (i j k : Fin 4) : (i, j, k) ∈ Finset.image u2Idx Finset.univ ∨
    pauliTauPHSign i * pauliStarSign j * pauliStarSign k = 1 ∨ nambuKConjSign 0 i j k = -1 ∨
    nambuKConjSign 1 i j k = -1 ∨ nambuKConjSign 2 i j k = -1 := by revert i j k; decide
private theorem nambu_completeness_aux {n : ℕ}
    {H : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ}
    (hH : H.IsHermitian) (hPH : nambuPHCond H) (idx : Fin n → Fin 4 × Fin 4 × Fin 4)
    (hinj : Function.Injective idx)
    (f : Fin n → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ)
    (hf : ∀ α, f α = pauli8 (idx α).1 (idx α).2.1 (idx α).2.2) (t : ℤ) (ht : t = 1 ∨ t = -1)
    (hs : ∀ m : Fin 3, nambuK m * H * nambuK m = (-(t : ℂ)) • H)
    (hcases : ∀ i j k, (i, j, k) ∈ Finset.image idx Finset.univ ∨
      pauliTauPHSign i * pauliStarSign j * pauliStarSign k = 1 ∨
      nambuKConjSign 0 i j k = t ∨ nambuKConjSign 1 i j k = t ∨ nambuKConjSign 2 i j k = t) :
    H ∈ Submodule.span ℝ (Set.range f) := by
  let c (p : Fin 4 × Fin 4 × Fin 4) : ℂ := (8 : ℂ)⁻¹ * (H * pauli8 p.1 p.2.1 p.2.2).trace
  have htr (p : Fin 4 × Fin 4 × Fin 4) :
      star (H * pauli8 p.1 p.2.1 p.2.2).trace = (H * pauli8 p.1 p.2.1 p.2.2).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq,
      (isHermitian_pauli8 p.1 p.2.1 p.2.2).eq, Matrix.trace_mul_comm]
  have hc_real (p) : star (c p) = c p := by
    simp only [c, star_mul, htr, star_inv₀, mul_comm (H * _).trace]; congr 1; norm_num
  have hmul (A B : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) :
      (A * B).map star = A.map star * B.map star := Matrix.map_mul (f := starRingEnd ℂ)
  have hph_c (p) :
      c p * ((pauliTauPHSign p.1 * pauliStarSign p.2.1 * pauliStarSign p.2.2 : ℤ) : ℂ) = -c p := by
    let P := pauli8 p.1 p.2.1 p.2.2
    have hP_star : nambuPHOp * P * nambuPHOp =
        ((pauliTauPHSign p.1 * pauliStarSign p.2.1 * pauliStarSign p.2.2 : ℤ) : ℂ) •
          P.map star := by
      have h0 := congrArg (Matrix.map · star) (nambuPH_pauli8_eq p.1 p.2.1 p.2.2)
      rw [hmul, hmul, show nambuPHOp.map star = nambuPHOp by
        rw [nambuPHOp, kronecker_map_star, kronecker_map_star, pauliX_map_star, pauliI_map_star],
        show (P.map star).map star = P by ext; simp] at h0
      exact h0.trans (by ext; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul, star_intCast]; rw [mul_comm])
    have h1 := congrArg (fun M => (M * P).trace) hPH
    rw [mul_assoc nambuPHOp, mul_assoc nambuPHOp, Matrix.trace_mul_comm, mul_assoc (H.map star),
      mul_assoc (H.map star), hP_star, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← hmul,
      show ((H * P).map star).trace = star (H * P).trace by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, star_sum],
      htr, neg_mul, Matrix.trace_neg] at h1
    linear_combination (8 : ℂ)⁻¹ * h1
  have hk_c (m : Fin 3) (p) : c p * (nambuKConjSign m p.1 p.2.1 p.2.2 : ℂ) = -(t : ℂ) * c p := by
    let P := pauli8 p.1 p.2.1 p.2.2; have h1 := congrArg (fun M => (M * P).trace) (hs m)
    rw [mul_assoc (nambuK m), mul_assoc (nambuK m), Matrix.trace_mul_comm, mul_assoc H,
      mul_assoc H, nambuK_conj_pauli8, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at h1
    linear_combination (8 : ℂ)⁻¹ * h1
  have hzero : ∀ p ∉ Finset.image idx Finset.univ, c p = 0 := by
    rintro ⟨i, j, k⟩ hp
    have hk (m : Fin 3) (hm : nambuKConjSign m i j k = t) : c (i, j, k) = 0 :=
      (mul_eq_zero.mp (by have h0 := hk_c m (i, j, k); rw [hm] at h0; linear_combination h0 :
        (2 : ℂ) * (t : ℂ) * c (i, j, k) = 0)).resolve_left
        (mul_ne_zero (by norm_num) (by rcases ht with rfl | rfl <;> norm_num))
    rcases hcases i j k with hmem | h1 | h1 | h1 | h1
    · exact absurd hmem hp
    · exact eq_zero_of_eq_neg (by simpa [h1] using hph_c (i, j, k))
    all_goals exact hk _ h1
  rw [show H = ∑ α : Fin n, (c (idx α)).re • f α from (pauli8_expand H).trans (by
    rw [← Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        change c p • _ = 0; rw [hzero p hp, zero_smul],
      Finset.sum_image fun _ _ _ _ h => hinj h]
    refine Finset.sum_congr rfl fun α _ => ?_
    have him : (c (idx α)).im = 0 := by
      have h0 := congrArg Complex.im (hc_real (idx α))
      simp only [star_def, conj_im] at h0; linarith
    change c (idx α) • pauli8 _ _ _ = _
    rw [← hf, show c (idx α) = ((c (idx α)).re : ℂ) from Complex.ext rfl (by simp [him])]
    ext; simp)]
  exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Completeness of the 6 Nambu Dirac mass matrices (`app:masses`). -/
theorem nambuMass_completeness {H : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ}
    (hH : H.IsHermitian) (hPH : nambuPHCond H)
    (hanti : ∀ j : Fin 3, H * nambuK j + nambuK j * H = 0) :
    H ∈ Submodule.span ℝ (Set.range nambuMassMat) :=
  nambu_completeness_aux hH hPH massIdx (by decide) nambuMassMat nambuMassMat_eq_pauli8
    1 (Or.inl rfl) (fun m => by
      have h0 := congrArg (nambuK m * ·) (hanti m)
      simp only [mul_add, ← mul_assoc, nambuK_sq, one_mul, mul_zero] at h0
      rw [eq_neg_of_add_eq_zero_left h0, Int.cast_one, neg_one_smul]) mass_sign_cases
theorem isHermitian_nambuU2Gen (a : Fin 4) : (nambuU2Gen a).IsHermitian :=
  nambuU2Gen_eq_pauli8 a ▸ isHermitian_pauli8 _ _ _
theorem nambuU2Gen_sq (a : Fin 4) : nambuU2Gen a * nambuU2Gen a = 1 :=
  nambuU2Gen_eq_pauli8 a ▸ pauli8_sq _ _ _
theorem nambuPHCond_nambuU2Gen (a : Fin 4) : nambuPHCond (nambuU2Gen a) := by
  rw [nambuPHCond, nambuU2Gen_eq_pauli8, nambuPH_pauli8_eq]
  fin_cases a <;> simp [u2Idx, pauliTauPHSign, pauliStarSign]
theorem nambuU2Gen_comm_nambuK (a : Fin 4) (j : Fin 3) :
    nambuU2Gen a * nambuK j = nambuK j * nambuU2Gen a := by
  rw [nambuU2Gen_eq_pauli8]; exact nambuK_comm_pauli8 (by
    fin_cases a <;> fin_cases j <;> simp [u2Idx, nambuKConjSign, pauliCommSign])
theorem linearIndependent_nambuU2Gen : LinearIndependent ℝ nambuU2Gen :=
  (show nambuU2Gen = fun a => pauli8 (u2Idx a).1 (u2Idx a).2.1 (u2Idx a).2.2 from
    funext nambuU2Gen_eq_pauli8) ▸ (pauli8_li.comp u2Idx (by decide)).restrict_scalars' ℝ
theorem nambuU2Gen_finrank : Module.finrank ℝ (Submodule.span ℝ (Set.range nambuU2Gen)) = 4 := by
  rw [finrank_span_eq_card linearIndependent_nambuU2Gen, Fintype.card_fin]
theorem nambuU2Gen_completeness {H : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ}
    (hH : H.IsHermitian) (hPH : nambuPHCond H)
    (hcomm : ∀ j : Fin 3, H * nambuK j = nambuK j * H) :
    H ∈ Submodule.span ℝ (Set.range nambuU2Gen) :=
  nambu_completeness_aux hH hPH u2Idx (by decide) nambuU2Gen nambuU2Gen_eq_pauli8 (-1) (Or.inr rfl)
    (fun m => by simp [← hcomm m, mul_assoc, nambuK_sq]) u2_sign_cases

/-! ## 5. Symmetric-Square Mass Space Sym₂(ℂ), Table 2 & Lorentz-Breaking Terms -/

/-- Symmetric-square `2 × 2` complex mass matrix `M` (`eq:massM`). -/
def sym2Mass (m : Fin 6 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(m 2 : ℂ) + (m 3 : ℂ) + ((m 4 : ℂ) + (m 5 : ℂ)) * I, (m 0 : ℂ) + (m 1 : ℂ) * I;
     (m 0 : ℂ) + (m 1 : ℂ) * I, (m 2 : ℂ) - (m 3 : ℂ) + ((m 4 : ℂ) - (m 5 : ℂ)) * I]
@[simp] theorem sym2Mass_transpose (m : Fin 6 → ℝ) : (sym2Mass m)ᵀ = sym2Mass m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mass]
theorem sym2Mass_isSymm (m : Fin 6 → ℝ) : (sym2Mass m).IsSymm := sym2Mass_transpose m
private theorem sym2Mass_zero : sym2Mass 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mass]

/-- Real subspace `Sym₂(ℂ)` and linear equivalence `(Fin 6 → ℝ) ≃ₗ[ℝ] Sym₂(ℂ)`. -/
def sym2Submodule : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | Mᵀ = M}; zero_mem' := by simp
  add_mem' hA hB := by simp_all [Matrix.transpose_add]
  smul_mem' c A hA := by simp_all [Matrix.transpose_smul]
@[simp] theorem mem_sym2Submodule_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M ∈ sym2Submodule ↔ Mᵀ = M := Iff.rfl
/-- `ℝ`-linear equivalence `(Fin 6 → ℝ) ≃ₗ[ℝ] Sym₂(ℂ)`. -/
noncomputable def sym2MassEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] sym2Submodule where
  toFun m := ⟨sym2Mass m, sym2Mass_transpose m⟩
  map_add' m n := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mass] <;> ring
  map_smul' c m := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mass] <;> ring
  invFun M := ![(M.1 0 1).re, (M.1 0 1).im, ((M.1 0 0).re + (M.1 1 1).re) / 2,
    ((M.1 0 0).re - (M.1 1 1).re) / 2, ((M.1 0 0).im + (M.1 1 1).im) / 2,
    ((M.1 0 0).im - (M.1 1 1).im) / 2]
  left_inv m := by ext k; fin_cases k <;> simp [sym2Mass]
  right_inv M := Subtype.ext <| by
    have h10 : M.1 1 0 = M.1 0 1 := by simpa using congrFun (congrFun M.2 0) 1
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [sym2Mass, h10] <;> ring
theorem sym2Mass_injective : Function.Injective sym2Mass := fun _ _ h =>
  sym2MassEquiv.injective (Subtype.ext h)

/-- Symmetric-square `U(2)` action `M ↦ U M Uᵀ` on `2×2` complex matrices. -/
def unitaryMassAct (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (U : Matrix (Fin 2) (Fin 2) ℂ) * M * (U : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
@[simp] theorem unitaryMassAct_one (M : Matrix (Fin 2) (Fin 2) ℂ) : unitaryMassAct 1 M = M := by
  simp [unitaryMassAct]
theorem unitaryMassAct_mul (U V : Matrix.unitaryGroup (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryMassAct (U * V) M = unitaryMassAct U (unitaryMassAct V M) := by
  simp only [unitaryMassAct, Matrix.UnitaryGroup.mul_val, Matrix.transpose_mul, mul_assoc]
theorem unitaryMassAct_transpose (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᵀ = M) :
    (unitaryMassAct U M)ᵀ = unitaryMassAct U M := by
  simp [unitaryMassAct, Matrix.transpose_mul, hM, mul_assoc]
/-- Anti-unitary time-reversal action `M ↦ M*` on `Sym₂(ℂ)` mass matrices. -/
def thetaMassAct (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := M.map star
@[simp] theorem thetaMassAct_sym2Mass (m : Fin 6 → ℝ) :
    thetaMassAct (sym2Mass m) = sym2Mass ![m 0, -m 1, m 2, m 3, -m 4, -m 5] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [thetaMassAct, sym2Mass] <;> ring

/-- Canonical embedding `SU(2) →* U(2)`. -/
def su2ToUnitary : TauCeti.SU2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  map_one' := rfl; map_mul' _ _ := rfl
/-- Axial `U(1)_A` embedding `z ↦ z • 1` into `U(2)`. -/
noncomputable def u1AHom : Circle →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun z := ⟨(z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    have hz : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_mul_cancel₀ z.coe_ne_zero]
    simp [Matrix.mem_unitaryGroup_iff, smul_smul, hz]⟩; map_one' := Subtype.ext (by simp)
  map_mul' z w := Subtype.ext (by simp [Circle.coe_mul, smul_smul, mul_comm])
/-- Vector `U(1)_V` embedding `z ↦ diag(z, z⁻¹)` into `U(2)`. -/
noncomputable def u1VHom : Circle →* Matrix.unitaryGroup (Fin 2) ℂ :=
  su2ToUnitary.comp TauCeti.SU2.torusHom
/-- Internal `ℤ₂^R` generator `τᶻ` inside `U(2)`. -/
def z2RMat : Matrix.unitaryGroup (Fin 2) ℂ := ⟨pauliZ, by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliZ_conjTranspose, pauliZ_sq,
    pauliI]⟩

/-- Row 1 of Table 2 (`tab:symtomass`, `Spin(1,3)`): `Aᵀ σʸ A = det(A) σʸ`, trivial flavor. -/
theorem spinor_bilinear_invariant (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Aᵀ * pauliY * A = A.det • pauliY := by
  rw [pauliY_eq_of, Matrix.det_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
theorem spinor_theta_bilinear :
    (-(I • pauliY))ᵀ * (I • pauliY) * (-(I • pauliY)) = I • pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY_eq_of, Matrix.mul_apply]
theorem table2_spin13 (m : Fin 6 → ℝ) :
    unitaryMassAct 1 (sym2Mass m) = sym2Mass m := unitaryMassAct_one _

/-- Row 4 of Table 2 (`tab:symtomass`, `U(1)_A`): invariance forbids all 6 Dirac masses. -/
theorem table2_u1A (m : Fin 6 → ℝ) :
    (∀ z : Circle, unitaryMassAct (u1AHom z) (sym2Mass m) = sym2Mass m) ↔ m = 0 := by
  refine ⟨fun h => ?_, fun hm z => by subst hm; rw [sym2Mass_zero]; simp [unitaryMassAct]⟩
  have hm := h circleI
  rw [show unitaryMassAct (u1AHom circleI) (sym2Mass m) = -sym2Mass m from by
    simp [unitaryMassAct, u1AHom, circleI, smul_smul]] at hm
  exact sym2Mass_injective ((Matrix.ext fun i j =>
    eq_zero_of_eq_neg (congrFun (congrFun hm i) j).symm).trans sym2Mass_zero.symm)
private theorem u1V_act_sym2 (z : Circle) (m : Fin 6 → ℝ) :
    unitaryMassAct (u1VHom z) (sym2Mass m) =
      !![(z : ℂ) ^ 2 * sym2Mass m 0 0, sym2Mass m 0 1;
         sym2Mass m 1 0, (z : ℂ)⁻¹ ^ 2 * sym2Mass m 1 1] := by
  rw [unitaryMassAct, show (u1VHom z : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.SU2.torusMatrix z from
    TauCeti.SU2.coe_torusHom z]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one,
      TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one, zero_mul,
      mul_zero, add_zero, zero_add, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ring
  · rw [mul_right_comm, mul_inv_cancel₀ z.coe_ne_zero, one_mul]
  · rw [mul_right_comm, inv_mul_cancel₀ z.coe_ne_zero, one_mul]
  · ring

/-- Row 5 of Table 2 (`tab:symtomass`, `U(1)_V`): kills `M₃..M₆`, preserves `M₁, M₂`. -/
theorem table2_u1V (m : Fin 6 → ℝ) :
    (∀ z : Circle, unitaryMassAct (u1VHom z) (sym2Mass m) = sym2Mass m) ↔
      m 2 = 0 ∧ m 3 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
  refine ⟨fun h => ?_, fun ⟨h2, h3, h4, h5⟩ z => by
    rw [u1V_act_sym2]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mass, h2, h3, h4, h5]⟩
  have hd (i : Fin 2) : (sym2Mass m) i i = 0 := eq_zero_of_eq_neg <| by
    have e := congrFun (congrFun (h circleI) i) i
    rw [u1V_act_sym2] at e; fin_cases i <;> simpa [circleI] using e.symm
  have h0 := Complex.ext_iff.mp (hd 0); have h1 := Complex.ext_iff.mp (hd 1)
  simp [sym2Mass] at h0 h1; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Row 3 of Table 2 (`tab:symtomass`, `SU(2)`): invariance forbids all 6 Dirac masses. -/
theorem table2_su2 (m : Fin 6 → ℝ) :
    (∀ g : TauCeti.SU2, unitaryMassAct (su2ToUnitary g) (sym2Mass m) = sym2Mass m) ↔ m = 0 := by
  refine ⟨fun h => ?_, fun hm g => by subst hm; rw [sym2Mass_zero]; simp [unitaryMassAct]⟩
  obtain ⟨h2, h3, h4, h5⟩ := (table2_u1V m).mp fun z => h (TauCeti.SU2.torusHom z)
  let w : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hw : w ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [w,
      Matrix.mul_apply, Matrix.star_eq_conjTranspose]), by simp [w, Matrix.det_fin_two]⟩
  have h01 : (sym2Mass m) 0 1 = 0 := eq_zero_of_eq_neg <| by
    simpa [unitaryMassAct, su2ToUnitary, w, Matrix.mul_apply, Fin.sum_univ_two, sym2Mass] using
      (congrFun (congrFun (h ⟨w, hw⟩) 0) 1).symm
  have h01c := Complex.ext_iff.mp h01; simp [sym2Mass] at h01c; ext k; fin_cases k <;> tauto

/-- Rows 2, 6, 7, 8 of Table 2 (`tab:symtomass`: `U(2)`, `Θ`, `ℤ₂^R`, `ℤ₂^R × U(1)_V`). -/
theorem table2_u2 (m : Fin 6 → ℝ) :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, unitaryMassAct U (sym2Mass m) = sym2Mass m) ↔ m = 0 :=
  ⟨fun h => (table2_u1A m).mp fun z => h (u1AHom z),
    fun hm U => by subst hm; rw [sym2Mass_zero]; simp [unitaryMassAct]⟩
theorem table2_theta (m : Fin 6 → ℝ) :
    thetaMassAct (sym2Mass m) = sym2Mass m ↔ m 1 = 0 ∧ m 4 = 0 ∧ m 5 = 0 := by
  rw [thetaMassAct_sym2Mass]; refine ⟨fun h => ?_, fun ⟨h1, h4, h5⟩ =>
    congrArg sym2Mass (by ext k; fin_cases k <;> simp [h1, h4, h5])⟩
  have he := congrFun (sym2Mass_injective h)
  exact ⟨by linarith [show -m 1 = m 1 from he 1], by linarith [show -m 4 = m 4 from he 4],
    by linarith [show -m 5 = m 5 from he 5]⟩
theorem table2_z2R (m : Fin 6 → ℝ) :
    unitaryMassAct z2RMat (sym2Mass m) = sym2Mass m ↔ m 0 = 0 ∧ m 1 = 0 := by
  rw [show unitaryMassAct z2RMat (sym2Mass m) = sym2Mass ![-m 0, -m 1, m 2, m 3, m 4, m 5] from by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [unitaryMassAct, z2RMat, pauliZ_eq_of, Matrix.mul_apply, sym2Mass] <;> ring]
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => congrArg sym2Mass (by ext k; fin_cases k <;> simp [h0, h1])⟩
  have he := congrFun (sym2Mass_injective h)
  exact ⟨by linarith [show -m 0 = m 0 from he 0], by linarith [show -m 1 = m 1 from he 1]⟩
theorem table2_z2R_u1V (m : Fin 6 → ℝ) : (unitaryMassAct z2RMat (sym2Mass m) = sym2Mass m ∧
    ∀ z : Circle, unitaryMassAct (u1VHom z) (sym2Mass m) = sym2Mass m) ↔ m = 0 := by
  rw [table2_z2R, table2_u1V]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩ => by ext k; fin_cases k <;> assumption,
    fun hm => by subst hm; simp⟩

/-- Lorentz-breaking momentum-shift matrices `γ⁰ γ⁵ γᵘ` (`eq:IRactionbroken`). -/
def lorentzBrokenTerm (μ : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gamma0 * gamma5 * gamma μ
theorem lorentzBrokenTerm_zero : lorentzBrokenTerm 0 = pauliZ ⊗ₖ pauliI := by
  simp only [lorentzBrokenTerm, gamma, gamma0, gamma5, mul_neg, ← mul_kronecker_mul, pauliI,
    mul_one, pauliX_mul_pauliZ, smul_mul_assoc, pauliY_mul_pauliX, smul_neg, smul_smul, I_mul_I,
    neg_one_smul, neg_neg, neg_kronecker]
private theorem lbt_spatial (S : Matrix (Fin 2) (Fin 2) ℂ) :
    gamma0 * gamma5 * ((I • pauliY) ⊗ₖ S) = -(pauliI ⊗ₖ S) := by
  simp only [gamma0, gamma5, mul_neg, ← mul_kronecker_mul, pauliX_mul_pauliZ, smul_mul_smul_comm,
    pauliY_sq, I_mul_I, neg_one_smul, neg_neg, pauliI, one_mul, mul_one, neg_kronecker]
theorem lorentzBrokenTerm_one : lorentzBrokenTerm 1 = -(pauliI ⊗ₖ pauliX) := lbt_spatial pauliX
theorem lorentzBrokenTerm_two : lorentzBrokenTerm 2 = -(pauliI ⊗ₖ pauliY) := lbt_spatial pauliY
theorem lorentzBrokenTerm_three : lorentzBrokenTerm 3 = -(pauliI ⊗ₖ pauliZ) := lbt_spatial pauliZ
theorem lorentzBrokenTerm_comm_gamma5 (μ : Fin 4) :
    lorentzBrokenTerm μ * gamma5 = gamma5 * lorentzBrokenTerm μ := by
  fin_cases μ <;> dsimp
  · rw [lorentzBrokenTerm_zero, gamma5, mul_neg, neg_mul]
  all_goals simp only [lorentzBrokenTerm_one, lorentzBrokenTerm_two, lorentzBrokenTerm_three,
    gamma5, neg_mul_neg, ← mul_kronecker_mul, pauliI, one_mul, mul_one]

/-- No `γ⁰ γ⁵ γᵘ` anticommutes with all Dirac kinetic terms `γ⁰ γ^ν`. -/
theorem lorentzBrokenTerm_not_anticomm_all_kinetic (μ : Fin 4) :
    ∃ ν : Fin 4, lorentzBrokenTerm μ * (gamma0 * gamma ν) +
      (gamma0 * gamma ν) * lorentzBrokenTerm μ ≠ 0 := by
  fin_cases μ <;> dsimp
  · refine ⟨1, fun h => ?_⟩
    rw [lorentzBrokenTerm_zero, gamma, gamma0, gamma1, ← mul_kronecker_mul, pauliI, one_mul,
      mul_smul_comm, pauliX_mul_pauliY, smul_smul, I_mul_I, neg_one_smul, neg_kronecker,
      mul_neg, neg_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, pauliZ_sq,
      ← neg_add, ← two_smul ℂ] at h
    exact absurd (congrFun (congrFun h (0, 0)) (0, 1)) (by simp [pauliI, pauliX_eq_of])
  all_goals
    refine ⟨0, fun h => ?_⟩
    simp only [lorentzBrokenTerm_one, lorentzBrokenTerm_two, lorentzBrokenTerm_three,
      gamma, gamma0_sq, mul_one, one_mul, ← two_smul ℂ] at h
    have h2 := congrArg (fun M => M * M) h
    rw [smul_mul_smul_comm, neg_mul_neg, ← mul_kronecker_mul, zero_mul] at h2
    simp [pauliI] at h2
end Papers.arxiv_2508_19329
