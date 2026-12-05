module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Benkovič, Mateja Grašič,
   "Generalized Jordan derivations of unital algebras", arXiv:2501.19078,
   https://arxiv.org/abs/2501.19078. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19078.Defs
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Characterization of Quasi Jordan Centralizers (Section 3 & Subsection 3.1)

Formalization of the general characterization theorems and matrix/semiprime applications in
Section 3 of Dominik Benkovič and Mateja Grašič, *Generalized Jordan derivations of unital
algebras* (`arXiv:2501.19078`, lines 249–365):

- Characterization of `QJCent(A)` and `JCent(A)` via `Z_Q(A)` and `Z_J(A)`
  (`mem_quasiJordanCentSubmodule_iff`, `mem_jordanCentSubmodule_iff`, Theorem 3.1 `\label{Theor2}`),
  coincidence corollaries (Corollary 3.2 `\label{Cor1}`), and Remark 3.3.
- Matrix algebras `M_n(A)` (`n ≥ 2`, Proposition 3.4) and semiprime algebras (Proposition 3.5
  `\label{Prop_Pra}`), including standard operator algebras, `B(E)`, and von Neumann algebras.

## Main declarations

- `Papers.arxiv_2501_19078.mem_quasiJordanCentSubmodule_iff`,
  `Papers.arxiv_2501_19078.mem_jordanCentSubmodule_iff`.
- `Papers.arxiv_2501_19078.jordanCent_eq_cent_of_jordanCenter_eq_center`,
  `Papers.arxiv_2501_19078.quasiJordanCent_eq_cent_of_quasiJordanCenter_eq_center`,
  `Papers.arxiv_2501_19078.quasiJordanCent_eq_jordanCent_of_quasiJordanCenter_eq_jordanCenter`,
  `Papers.arxiv_2501_19078.genJordanDer_eq_quasiJordanDer_of_quasiJordanCenter_eq_jordanCenter`.
- `Papers.arxiv_2501_19078.quasiJordanCent_matrix_eq_cent`,
  `Papers.arxiv_2501_19078.quasiJordanCent_eq_cent_of_isSemiprimeRing`,
  `Papers.arxiv_2501_19078.quasiJordanCent_standardOperatorAlgebra_eq_cent`,
  `Papers.arxiv_2501_19078.quasiJordanCent_continuousLinearMap_eq_cent`,
  `Papers.arxiv_2501_19078.isSemiprimeRing_vonNeumannAlgebra`,
  `Papers.arxiv_2501_19078.quasiJordanCent_vonNeumannAlgebra_eq_cent`.

## Source correspondence

- `main.tex` lines 249–365 (Theorem 3.1 `\label{Theor2}`,
  Corollary 3.2 `\label{Cor1}`, Remark 3.3, Proposition 3.4, and
  Proposition 3.5 `\label{Prop_Pra}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_19078

/-! ### 1. Characterization of `QJCent(A)` and `JCent(A)` (Theorem 3.1, Corollary 3.2) -/

private lemma inv_two_smul_two_nsmul {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] (x : A) :
    (2 : F)⁻¹ • ((2 : ℕ) • x) = x := by
  have h2 : ((2 : ℕ) • x) = (2 : F) • x := by rw [two_nsmul, two_smul]
  rw [h2, smul_smul, inv_mul_cancel₀ hchar, one_smul]

private lemma inv_two_smul_jordanMul_one {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] (a : A) :
    (2 : F)⁻¹ • (a ∘ⱼ 1) = a := by
  rw [jordanMul_one]; exact inv_two_smul_two_nsmul hchar a

private def jordanMulLeftLinear {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (a : A) : A →ₗ[F] A :=
  LinearMap.mulLeft F a + LinearMap.mulRight F a

private lemma jordanMulLeftLinear_apply {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    (a x : A) : jordanMulLeftLinear (F := F) a x = a ∘ⱼ x := rfl

section Characterization

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- Over a field `F` with `2 ≠ 0`, an `F`-linear map `f : A →ₗ[F] A` is a quasi Jordan
centralizer of a unital `F`-algebra `A` if and only if `f x = α ∘ⱼ x` for all `x : A` and
`α = (2 : F)⁻¹ • f 1 ∈ Z_Q(A)`. -/
theorem mem_quasiJordanCentSubmodule_iff (hchar : (2 : F) ≠ 0) {f : A →ₗ[F] A} :
    f ∈ quasiJordanCentSubmodule F A ↔
      (∀ x : A, f x = ((2 : F)⁻¹ • f 1) ∘ⱼ x) ∧
        ((2 : F)⁻¹ • f 1) ∈ quasiJordanCenter F A := by
  set α : A := (2 : F)⁻¹ • f 1
  rw [mem_quasiJordanCentSubmodule, mem_quasiJordanCenter]
  refine ⟨fun hf ↦ ?_, fun ⟨hfx, hα⟩ x y ↦ ?_⟩
  · have hfx : ∀ x : A, f x = α ∘ⱼ x := fun x ↦ by
      have h1 : f x ∘ⱼ 1 = x ∘ⱼ f 1 := hf x 1
      rw [jordanMul_one, jordanMul_comm x (f 1)] at h1
      calc f x = (2 : F)⁻¹ • ((2 : ℕ) • f x) := (inv_two_smul_two_nsmul hchar (f x)).symm
        _ = (2 : F)⁻¹ • (f 1 ∘ⱼ x) := by rw [h1]
        _ = α ∘ⱼ x := by rw [← smul_jordanMul]
    refine ⟨hfx, fun x y ↦ ?_⟩
    have h0 : f x ∘ⱼ y - x ∘ⱼ f y = 0 := sub_eq_zero.mpr (hf x y)
    rwa [hfx x, hfx y, jordanMul_assoc_sub_comm] at h0
  · apply sub_eq_zero.mp
    rw [hfx x, hfx y, jordanMul_assoc_sub_comm]
    exact hα x y

/-- Over a field `F` with `2 ≠ 0`, an `F`-linear map `f : A →ₗ[F] A` is a Jordan centralizer of
a unital `F`-algebra `A` if and only if `f x = α ∘ⱼ x` for all `x : A` and
`α = (2 : F)⁻¹ • f 1 ∈ Z_J(A)`. -/
theorem mem_jordanCentSubmodule_iff (hchar : (2 : F) ≠ 0) {f : A →ₗ[F] A} :
    f ∈ jordanCentSubmodule F A ↔
      (∀ x : A, f x = ((2 : F)⁻¹ • f 1) ∘ⱼ x) ∧
        ((2 : F)⁻¹ • f 1) ∈ jordanCenter F A := by
  set α : A := (2 : F)⁻¹ • f 1
  refine ⟨fun hf ↦ ?_, fun ⟨hfx, hα⟩ ↦ ?_⟩
  · have hfx : ∀ x : A, f x = α ∘ⱼ x :=
      ((mem_quasiJordanCentSubmodule_iff hchar).mp
        (jordanCentSubmodule_le_quasiJordanCentSubmodule hf)).1
    refine ⟨hfx, mem_jordanCenter.mpr fun x y ↦ ?_⟩
    have h0 : f (y ∘ⱼ x) - f y ∘ⱼ x = 0 :=
      sub_eq_zero.mpr ((mem_jordanCentSubmodule.mp hf) y x)
    rwa [hfx (y ∘ⱼ x), hfx y, jordanMul_left_assoc_sub] at h0
  · rw [mem_jordanCentSubmodule]
    intro x y
    apply sub_eq_zero.mp
    rw [hfx (x ∘ⱼ y), hfx x, jordanMul_left_assoc_sub]
    exact (mem_jordanCenter.mp hα) y x

private lemma jordanMul_mem_centSubmodule_of_mem_center {a : A}
    (ha : a ∈ Subalgebra.center F A) :
    jordanMulLeftLinear (F := F) a ∈ centSubmodule F A := by
  rw [mem_centSubmodule_iff]
  refine ⟨(2 : F) • a, Subalgebra.smul_mem _ ha (2 : F), fun x ↦ ?_⟩
  have hcomm : x * a = a * x := Subalgebra.mem_center_iff.mp ha x
  calc jordanMulLeftLinear (F := F) a x = a * x + x * a := rfl
    _ = (2 : F) • (a * x) := by rw [hcomm, ← two_smul F (a * x)]
    _ = ((2 : F) • a) * x := (smul_mul_assoc (2 : F) a x).symm

/-- Over a field `F` with `2 ≠ 0`, if `Z_J(A) = Z(A)`, then `JCent(A) = Cent(A)`. -/
theorem jordanCent_eq_cent_of_jordanCenter_eq_center (hchar : (2 : F) ≠ 0)
    (h : jordanCenter F A = Subalgebra.toSubmodule (Subalgebra.center F A)) :
    jordanCentSubmodule F A = centSubmodule F A := by
  refine le_antisymm (fun f hf ↦ ?_) centSubmodule_le_jordanCentSubmodule
  obtain ⟨hfx, hα⟩ := (mem_jordanCentSubmodule_iff hchar).mp hf
  rw [h, Subalgebra.mem_toSubmodule] at hα
  have hfeq : f = jordanMulLeftLinear (F := F) ((2 : F)⁻¹ • f 1) := LinearMap.ext hfx
  rw [hfeq]
  exact jordanMul_mem_centSubmodule_of_mem_center hα

/-- Over a field `F` with `2 ≠ 0`, if `Z_Q(A) = Z(A)`, then `QJCent(A) = Cent(A)`. -/
theorem quasiJordanCent_eq_cent_of_quasiJordanCenter_eq_center (hchar : (2 : F) ≠ 0)
    (h : quasiJordanCenter F A = Subalgebra.toSubmodule (Subalgebra.center F A)) :
    quasiJordanCentSubmodule F A = centSubmodule F A := by
  refine le_antisymm (fun f hf ↦ ?_)
    (centSubmodule_le_jordanCentSubmodule.trans jordanCentSubmodule_le_quasiJordanCentSubmodule)
  obtain ⟨hfx, hα⟩ := (mem_quasiJordanCentSubmodule_iff hchar).mp hf
  rw [h, Subalgebra.mem_toSubmodule] at hα
  have hfeq : f = jordanMulLeftLinear (F := F) ((2 : F)⁻¹ • f 1) := LinearMap.ext hfx
  rw [hfeq]
  exact jordanMul_mem_centSubmodule_of_mem_center hα

/-- Over a field `F` with `2 ≠ 0`, if `Z_Q(A) = Z_J(A)`, then `QJCent(A) = JCent(A)`. -/
theorem quasiJordanCent_eq_jordanCent_of_quasiJordanCenter_eq_jordanCenter (hchar : (2 : F) ≠ 0)
    (h : quasiJordanCenter F A = jordanCenter F A) :
    quasiJordanCentSubmodule F A = jordanCentSubmodule F A := by
  refine le_antisymm (fun f hf ↦ ?_) jordanCentSubmodule_le_quasiJordanCentSubmodule
  obtain ⟨hfx, hα⟩ := (mem_quasiJordanCentSubmodule_iff hchar).mp hf
  rw [h] at hα
  exact (mem_jordanCentSubmodule_iff hchar).mpr ⟨hfx, hα⟩

/-- Over a field `F` with `2 ≠ 0`, if `Z_Q(A) = Z_J(A)`, then `GJDer(A) = QJDer(A)`. -/
theorem genJordanDer_eq_quasiJordanDer_of_quasiJordanCenter_eq_jordanCenter (hchar : (2 : F) ≠ 0)
    (h : quasiJordanCenter F A = jordanCenter F A) :
    genJordanDerSubmodule F A = quasiJordanDerSubmodule F A := by
  have hqj : quasiJordanCentSubmodule F A = jordanCentSubmodule F A :=
    quasiJordanCent_eq_jordanCent_of_quasiJordanCenter_eq_jordanCenter hchar h
  refine le_antisymm (fun f hf ↦ ?_) quasiJordanDerSubmodule_le_genJordanDerSubmodule
  obtain ⟨g, h₀, hh₀⟩ := mem_genJordanDerSubmodule.mp hf
  let f₁ : A →ₗ[F] A := (2 : F)⁻¹ • (f + g)
  let f₂ : A →ₗ[F] A := (2 : F)⁻¹ • (f - g)
  have hf₁ : f₁ ∈ quasiJordanDerSubmodule F A := by
    rw [mem_quasiJordanDerSubmodule]
    refine ⟨h₀, fun x y ↦ ?_⟩
    have hsum : (f x ∘ⱼ y + x ∘ⱼ g y) + (g x ∘ⱼ y + x ∘ⱼ f y) = (2 : F) • h₀ (x ∘ⱼ y) := by
      rw [hh₀ x y, jordanMul_comm (g x) y, jordanMul_comm x (f y),
        add_comm (y ∘ⱼ g x) (f y ∘ⱼ x), hh₀ y x, jordanMul_comm y x, two_smul]
    calc f₁ x ∘ⱼ y + x ∘ⱼ f₁ y
        = (2 : F)⁻¹ • ((f x ∘ⱼ y + x ∘ⱼ g y) + (g x ∘ⱼ y + x ∘ⱼ f y)) := by
            simp only [f₁, LinearMap.smul_apply, LinearMap.add_apply, smul_jordanMul,
              jordanMul_smul, add_jordanMul, jordanMul_add, ← smul_add]
            congr 1; abel
      _ = h₀ (x ∘ⱼ y) := by rw [hsum, smul_smul, inv_mul_cancel₀ hchar, one_smul]
  have hf₂ : f₂ ∈ quasiJordanCentSubmodule F A := by
    rw [mem_quasiJordanCentSubmodule]
    intro x y
    apply sub_eq_zero.mp
    have hdiff : (f x ∘ⱼ y + x ∘ⱼ g y) - (g x ∘ⱼ y + x ∘ⱼ f y) = 0 := by
      rw [hh₀ x y, jordanMul_comm (g x) y, jordanMul_comm x (f y),
        add_comm (y ∘ⱼ g x) (f y ∘ⱼ x), hh₀ y x, jordanMul_comm y x, sub_self]
    calc f₂ x ∘ⱼ y - x ∘ⱼ f₂ y
        = (2 : F)⁻¹ • ((f x ∘ⱼ y + x ∘ⱼ g y) - (g x ∘ⱼ y + x ∘ⱼ f y)) := by
            simp only [f₂, LinearMap.smul_apply, sub_eq_add_neg, LinearMap.add_apply,
              LinearMap.neg_apply, smul_jordanMul, jordanMul_smul, add_jordanMul, neg_jordanMul,
              jordanMul_add, jordanMul_neg, ← smul_neg, ← smul_add]
            congr 1
            abel
      _ = 0 := by rw [hdiff, smul_zero]
  have hf₂_der : f₂ ∈ quasiJordanDerSubmodule F A := by
    rw [hqj] at hf₂
    exact (le_sup_left.trans sup_jordanCent_jordanDer_le_quasiJordanDer) hf₂
  have hfeq : f = f₁ + f₂ := by
    ext x
    simp only [f₁, f₂, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    rw [← smul_add, add_add_sub_cancel, ← two_smul F (f x), smul_smul,
      inv_mul_cancel₀ hchar, one_smul]
  rw [hfeq]
  exact (quasiJordanDerSubmodule F A).add_mem hf₁ hf₂_der

end Characterization

/-! ### 2. Matrix Algebras and Semiprime Algebras (Propositions 3.4, 3.5) -/

section MatrixAndSemiprime

private lemma lie_single_diag_single {n : Type*} [Fintype n] [DecidableEq n]
    {A : Type*} [Ring A] {i j : n} (hij : i ≠ j) (b : A) :
    ⁅Matrix.single i i b, Matrix.single i j (1 : A)⁆ = Matrix.single i j b := by
  rw [Ring.lie_def, Matrix.single_mul_single_same, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, sub_zero]

/-- For `n ≥ 2` and a field `F` with `2 ≠ 0`, every quasi Jordan centralizer of the matrix
algebra `M_n(A)` over a unital `F`-algebra `A` is a centralizer
(`QJCent(M_n(A)) = Cent(M_n(A))`). -/
theorem quasiJordanCent_matrix_eq_cent {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] {n : ℕ} (hn : 2 ≤ n) :
    quasiJordanCentSubmodule F (Matrix (Fin n) (Fin n) A) =
      centSubmodule F (Matrix (Fin n) (Fin n) A) := by
  refine quasiJordanCent_eq_cent_of_quasiJordanCenter_eq_center hchar (le_antisymm ?_
    (center_le_jordanCenter.trans jordanCenter_le_quasiJordanCenter))
  intro M hM
  rw [mem_quasiJordanCenter] at hM
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  have hcomm_unit : ∀ {i j : Fin n}, i ≠ j →
      M * Matrix.single i j (1 : A) = Matrix.single i j (1 : A) * M := fun {i j} hij ↦ by
    have h0 := hM (Matrix.single i i (1 : A)) (Matrix.single i j (1 : A))
    rwa [lie_single_diag_single hij (1 : A), Ring.lie_def, sub_eq_zero] at h0
  have hoff : ∀ {i j : Fin n}, i ≠ j → M j i = 0 := fun {i j} hij ↦ by
    have h := congrFun (congrFun (hcomm_unit hij) i) i
    simp [Matrix.mul_apply, Matrix.single_apply, hij.symm] at h
    exact h.symm
  have hdiag : ∀ {i j : Fin n}, i ≠ j → M i i = M j j := fun {i j} hij ↦ by
    simpa [Matrix.mul_apply, Matrix.single_apply] using congrFun (congrFun (hcomm_unit hij) i) j
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let a : A := M i₀ i₀
  have hM_diag : M = Matrix.diagonal (fun _ ↦ a) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi; simp [a]
      · simp [a, hdiag hi]
    · simp [hij, hoff (Ne.symm hij)]
  have ha_comm : ∀ b : A, b * a = a * b := fun b ↦ by
    have h0 := hM (Matrix.single i₀ i₀ b) (Matrix.single i₀ i₁ (1 : A))
    rw [lie_single_diag_single hi₀₁ b, Ring.lie_def, sub_eq_zero] at h0
    have h := congrFun (congrFun h0 i₀) i₁
    rw [hM_diag] at h
    simpa [Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply, a] using h.symm
  intro X
  rw [hM_diag]
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, ha_comm]

private lemma lie_eq_zero_of_mem_quasiJordanCenter_of_isSemiprimeRing
    {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A] [IsSemiprimeRing A]
    {a : A} (ha : a ∈ quasiJordanCenter F A) (x : A) :
    ⁅a, x⁆ = 0 := by
  rw [mem_quasiJordanCenter] at ha
  have h1 : ∀ y : A, ⁅a, x⁆ * ⁅x, y⁆ = 0 := fun y ↦ by
    have hxy : ⁅x, x * y⁆ = x * ⁅x, y⁆ := by simp only [Ring.lie_def]; noncomm_ring
    have h0 : ⁅a, ⁅x, x * y⁆⁆ = 0 := ha x (x * y)
    have hder : ⁅a, x * ⁅x, y⁆⁆ = ⁅a, x⁆ * ⁅x, y⁆ + x * ⁅a, ⁅x, y⁆⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    rwa [hxy, hder, ha x y, mul_zero, add_zero] at h0
  have hcomm_x : ⁅a, x⁆ * x = x * ⁅a, x⁆ := by
    have h2 : ∀ r : A, ⁅x, ⁅a, x⁆⁆ * r * ⁅x, ⁅a, x⁆⁆ = 0 := fun r ↦ by
      have hexp : ⁅x, r * ⁅a, x⁆⁆ = ⁅x, r⁆ * ⁅a, x⁆ + r * ⁅x, ⁅a, x⁆⁆ := by
        simp only [Ring.lie_def]; noncomm_ring
      have hmul : ⁅a, x⁆ * ⁅x, r * ⁅a, x⁆⁆ = 0 := h1 (r * ⁅a, x⁆)
      rw [hexp, mul_add, ← mul_assoc, h1 r, zero_mul, zero_add] at hmul
      have hmul2 : ⁅a, x⁆ * ⁅x, r * ⁅x, ⁅a, x⁆⁆⁆ = 0 := h1 (r * ⁅x, ⁅a, x⁆⁆)
      calc ⁅x, ⁅a, x⁆⁆ * r * ⁅x, ⁅a, x⁆⁆
          = x * (⁅a, x⁆ * (r * ⁅x, ⁅a, x⁆⁆)) -
              (⁅a, x⁆ * ⁅x, r * ⁅x, ⁅a, x⁆⁆⁆ + (⁅a, x⁆ * (r * ⁅x, ⁅a, x⁆⁆)) * x) := by
              simp only [Ring.lie_def]; noncomm_ring
        _ = 0 := by rw [hmul, hmul2, mul_zero, zero_mul, add_zero, sub_self]
    exact (sub_eq_zero.mp ((isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp
      inferInstance _ h2)).symm
  refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero (R := A)).mp inferInstance ⁅a, x⁆ fun r ↦ ?_
  have hr : ∀ z : A, ⁅a, x⁆ * x * z = ⁅a, x⁆ * z * x := fun z ↦ by
    have h := h1 z
    simp only [Ring.lie_def] at h ⊢
    calc (a * x - x * a) * x * z =
          (a * x - x * a) * (z * x) + (a * x - x * a) * (x * z - z * x) := by noncomm_ring
      _ = (a * x - x * a) * z * x := by rw [h, add_zero, mul_assoc]
  have hr3 : ⁅a, x⁆ * r * (a * x) = ⁅a, x⁆ * r * (x * a) := by
    calc ⁅a, x⁆ * r * (a * x) = ⁅a, x⁆ * (r * a) * x := by simp only [mul_assoc]
      _ = (⁅a, x⁆ * x * r) * a := by rw [← hr (r * a)]; simp only [mul_assoc]
      _ = ⁅a, x⁆ * r * (x * a) := by rw [hr r]; simp only [mul_assoc]
  calc ⁅a, x⁆ * r * ⁅a, x⁆
      = ⁅a, x⁆ * r * (a * x) - ⁅a, x⁆ * r * (x * a) := by simp only [Ring.lie_def, mul_sub]
    _ = 0 := sub_eq_zero.mpr hr3

/-- On a unital semiprime algebra `A` over a field `F` with `2 ≠ 0`, every quasi Jordan
centralizer is a centralizer (`QJCent(A) = Cent(A)`). -/
theorem quasiJordanCent_eq_cent_of_isSemiprimeRing {F A : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    [Ring A] [Algebra F A] [IsSemiprimeRing A] :
    quasiJordanCentSubmodule F A = centSubmodule F A := by
  refine quasiJordanCent_eq_cent_of_quasiJordanCenter_eq_center hchar (le_antisymm ?_
    (center_le_jordanCenter.trans jordanCenter_le_quasiJordanCenter))
  intro a ha
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  intro x
  exact (sub_eq_zero.mp (lie_eq_zero_of_mem_quasiJordanCenter_of_isSemiprimeRing ha x)).symm

/-- Every standard operator algebra `S ≤ B(E)` containing all finite-rank bounded operators on a
nontrivial normed space `E` with separating dual over a nontrivially normed field `𝕜` with
`2 ≠ 0` satisfies `QJCent(S) = Cent(S)`. -/
theorem quasiJordanCent_standardOperatorAlgebra_eq_cent
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] (hchar : (2 : 𝕜) ≠ 0)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E]
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E))) :
    quasiJordanCentSubmodule 𝕜 S = centSubmodule 𝕜 S := by
  have : IsPrimeRing S := S.isPrimeRing_of_finiteRankTwoSidedIdeal_le hS
  exact quasiJordanCent_eq_cent_of_isSemiprimeRing hchar

/-- The algebra `E →L[𝕜] E` (`B(E)`) of all bounded linear operators on a nontrivial normed
space `E` with separating dual over a nontrivially normed field `𝕜` with `2 ≠ 0` satisfies
`QJCent(B(E)) = Cent(B(E))`. -/
theorem quasiJordanCent_continuousLinearMap_eq_cent
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] (hchar : (2 : 𝕜) ≠ 0)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E] :
    quasiJordanCentSubmodule 𝕜 (E →L[𝕜] E) = centSubmodule 𝕜 (E →L[𝕜] E) :=
  quasiJordanCent_eq_cent_of_isSemiprimeRing hchar

/-- Every von Neumann algebra `M` on a complex Hilbert space `H` is a semiprime ring. -/
theorem isSemiprimeRing_vonNeumannAlgebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : IsSemiprimeRing M := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have h1 : (a : H →L[ℂ] H) * star (a : H →L[ℂ] H) * (a : H →L[ℂ] H) = 0 :=
    congrArg Subtype.val (ha (star a))
  have h2 : star (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) *
      (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) = 0 := by
    rw [star_mul, star_star]
    calc star (a : H →L[ℂ] H) * (a : H →L[ℂ] H) * (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H))
        = star (a : H →L[ℂ] H) * ((a : H →L[ℂ] H) * star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) := by
            simp only [mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  exact Subtype.ext (star_mul_self_eq_zero.mp (star_mul_self_eq_zero.mp h2))

/-- Every von Neumann algebra `M` on a complex Hilbert space `H` satisfies
`QJCent(M) = Cent(M)`. -/
theorem quasiJordanCent_vonNeumannAlgebra_eq_cent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    quasiJordanCentSubmodule ℂ M.toStarSubalgebra = centSubmodule ℂ M.toStarSubalgebra := by
  have hsp : IsSemiprimeRing M.toStarSubalgebra := by
    rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
    intro a ha
    have h0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp
      (isSemiprimeRing_vonNeumannAlgebra M)) ⟨a.1, a.2⟩
      (fun r ↦ Subtype.ext (congrArg Subtype.val (ha ⟨r.1, r.2⟩)))
    exact Subtype.ext (congrArg Subtype.val h0)
  exact quasiJordanCent_eq_cent_of_isSemiprimeRing two_ne_zero

end MatrixAndSemiprime

end Papers.arxiv_2501_19078
