module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Kiefer, Björn Schäfer, "Complete
   Classification of Directed Quantum Graphs on M2", arXiv:2507.15534 (v2),
   https://arxiv.org/abs/2507.15534v2, DOI: https://doi.org/10.1007/s11005-026-02052-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2507_15534.QuantumEdgeCorrespondences
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.Rpow

/-!
# Reflexive, Loopfree, KMS-Undirected, and GNS-Undirected Quantum Graphs

Modular automorphism group $\sigma_z(X) = \rho^{iz} X \rho^{-iz}$ on $M_n(\mathbb{C})$, opposite
algebra multiplication and flip maps on $B \otimes_{\mathbb{C}} B^{\mathrm{op}}$, and the three-way
equivalences between quantum edge spaces, quantum adjacency matrices, and quantum edge projections
for reflexive, loopfree, KMS-undirected, and GNS-undirected quantum graphs on $(M_n(\mathbb{C}),
\psi)$, together with tracial coincidence and properties of trivial and complete quantum graphs
under standard Lean axioms (`arXiv:2507.15534v2`, Section 2.4).

## Main declarations
* `cPowMatrix`, `modularAut`, `opMapLinear`, `opMulLinearMap`, `opFlipLinearEquiv`: complex matrix
  powers $\rho^w$, modular automorphisms $\sigma_z$, and opposite-algebra tensor maps.
* `IsReflexiveEdgeSpace`, `IsReflexiveAdjMatrix`, `IsReflexiveEdgeProj`,
  `isReflexiveEdgeSpace_iff_isReflexiveAdjMatrix`,
  `isReflexiveEdgeSpace_iff_isReflexiveEdgeProj`: reflexive quantum graphs and their equivalences.
* `IsLoopfreeEdgeSpace`, `IsLoopfreeAdjMatrix`, `IsLoopfreeEdgeProj`,
  `isLoopfreeEdgeSpace_iff_isLoopfreeAdjMatrix`,
  `isLoopfreeEdgeSpace_iff_isLoopfreeEdgeProj`: loopfree quantum graphs and their equivalences.
* `IsKMSUndirectedEdgeSpace`, `IsKMSUndirectedEdgeProj`, `IsKMSUndirectedAdjMatrix`,
  `isKMSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeProj`,
  `isKMSUndirectedEdgeSpace_iff_isKMSUndirectedAdjMatrix`: KMS-undirected quantum graphs.
* `IsGNSUndirectedEdgeSpace`, `IsGNSUndirectedEdgeProj`, `IsGNSUndirectedAdjMatrix`,
  `isGNSUndirectedEdgeSpace_iff_isGNSUndirectedEdgeProj`,
  `isGNSUndirectedEdgeSpace_iff_isGNSUndirectedAdjMatrix`,
  `isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial`: GNS-undirected quantum
  graphs and coincidence with KMS-undirectedness in the tracial case.
* `not_kmsUndirected_of_id_sigma_counterexample`: concrete counterexample on $M_2(\mathbb{C})$
  witnessing the flip-map typo in Section 2.4.
* `isReflexiveEdgeSpace_trivialEdgeSpace`, `isGNSUndirectedEdgeSpace_trivialEdgeSpace`,
  `isKMSUndirectedEdgeSpace_trivialEdgeSpace`, `isReflexiveEdgeSpace_completeEdgeSpace`,
  `isGNSUndirectedEdgeSpace_completeEdgeSpace`, `isKMSUndirectedEdgeSpace_completeEdgeSpace`.

## Source correspondence
* `\label{pre::def:(ir)reflxive_qgraphs}` and following proposition
  (`Chapter/2_preliminaries.tex`, lines 283–372): `cPowMatrix`,
  `modularAut`, `opMapLinear`, `opMulLinearMap`, `IsReflexiveEdgeSpace`, `IsReflexiveAdjMatrix`,
  `IsReflexiveEdgeProj`, `IsLoopfreeEdgeSpace`, `IsLoopfreeAdjMatrix`, `IsLoopfreeEdgeProj`,
  `isReflexiveEdgeSpace_iff_isReflexiveAdjMatrix`, `isReflexiveEdgeSpace_iff_isReflexiveEdgeProj`,
  `isLoopfreeEdgeSpace_iff_isLoopfreeAdjMatrix`, `isLoopfreeEdgeSpace_iff_isLoopfreeEdgeProj`.
* `\label{pre::def:GNS-KMS-undirected_quantum_graphs}` and following proposition
  (`Chapter/2_preliminaries.tex`, lines 377–468): `opFlipLinearEquiv`, `IsKMSUndirectedEdgeSpace`,
  `IsKMSUndirectedEdgeProj`, `IsKMSUndirectedAdjMatrix`, `IsGNSUndirectedEdgeSpace`,
  `IsGNSUndirectedEdgeProj`, `IsGNSUndirectedAdjMatrix`,
  `isKMSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeProj`,
  `isKMSUndirectedEdgeSpace_iff_isKMSUndirectedAdjMatrix`,
  `isGNSUndirectedEdgeSpace_iff_isGNSUndirectedEdgeProj`,
  `isGNSUndirectedEdgeSpace_iff_isGNSUndirectedAdjMatrix`,
  `isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial`.
* `\label{pre::example:properties}` (`Chapter/2_preliminaries.tex`, lines 470–473):
  `isReflexiveEdgeSpace_trivialEdgeSpace`, `isKMSUndirectedEdgeSpace_trivialEdgeSpace`,
  `isGNSUndirectedEdgeSpace_trivialEdgeSpace`, `isReflexiveEdgeSpace_completeEdgeSpace`,
  `isKMSUndirectedEdgeSpace_completeEdgeSpace`, `isGNSUndirectedEdgeSpace_completeEdgeSpace`.

## Formalization Notes
* In `\label{pre::def:GNS-KMS-undirected_quantum_graphs}` (`arXiv:2507.15534v2`,
  `Chapter/2_preliminaries.tex`, line 384), the display equation writes
  $\sigma(x \otimes y) = x \otimes y$ instead of the tensor-flip involution
  $\sigma(x \otimes y^{\mathrm{op}}) = y \otimes x^{\mathrm{op}}$ (`opFlipLinearEquiv`); under the
  identity map, $\sigma(P) = P$ holds for every directed graph, which fails to match $S = S^\ast$
  as witnessed on $M_2(\mathbb{C})$ by `not_kmsUndirected_of_id_sigma_counterexample`.
-/

public section

noncomputable section

open Matrix Complex Polynomial
open scoped TensorProduct ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2507_15534

/-! ### Complex matrix powers, modular automorphisms, and opposite-algebra maps -/

section ModularAndOpposite

/-- Complex power $\rho^w = \exp(w \log \rho)$ of a complex $n \times n$ matrix $\rho$. -/
def cPowMatrix {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (w • cfc Real.log ρ)
theorem cPowMatrix_def {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) :
    cPowMatrix ρ w = NormedSpace.exp (w • cfc Real.log ρ) := by rfl

@[simp, grind =] theorem cPowMatrix_zero {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    cPowMatrix ρ 0 = 1 := by rw [cPowMatrix, zero_smul, NormedSpace.exp_zero]
theorem cPowMatrix_add {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w₁ w₂ : ℂ) :
    cPowMatrix ρ (w₁ + w₂) = cPowMatrix ρ w₁ * cPowMatrix ρ w₂ := by
  rw [cPowMatrix, add_smul]
  exact Matrix.exp_add_of_commute _ _
    ((Commute.refl (cfc Real.log ρ)).smul_left w₁ |>.smul_right w₂)
@[simp] theorem cPowMatrix_mul_neg {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) :
    cPowMatrix ρ w * cPowMatrix ρ (-w) = 1 := by
  rw [← cPowMatrix_add, add_neg_cancel, cPowMatrix_zero]
@[simp] theorem cPowMatrix_neg_mul {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) :
    cPowMatrix ρ (-w) * cPowMatrix ρ w = 1 := by
  rw [← cPowMatrix_add, neg_add_cancel, cPowMatrix_zero]
theorem cPowMatrix_comm {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w₁ w₂ : ℂ) :
    cPowMatrix ρ w₁ * cPowMatrix ρ w₂ = cPowMatrix ρ w₂ * cPowMatrix ρ w₁ := by
  rw [← cPowMatrix_add, add_comm, cPowMatrix_add]
theorem cPowMatrix_ofReal {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) (s : ℝ) :
    cPowMatrix ρ (s : ℂ) = ρ ^ s := by
  rw [cPowMatrix, Complex.coe_smul, ← hρ.rpow_eq_exp_smul_cfc_log s]
@[simp] theorem cPowMatrix_one {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    cPowMatrix ρ 1 = ρ := by
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, cPowMatrix_ofReal hρ 1]
  exact CFC.rpow_one ρ hρ.posSemidef.nonneg
theorem cPowMatrix_neg_one {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    cPowMatrix ρ (-1) = ρ⁻¹ := by
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, cPowMatrix_ofReal hρ (-1), hρ.rpow_neg 1]
  exact CFC.rpow_one ρ⁻¹ hρ.inv.posSemidef.nonneg
theorem star_cPowMatrix {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) :
    star (cPowMatrix ρ w) = cPowMatrix ρ (star w) := by
  have hlog : star (cfc Real.log ρ) = cfc Real.log ρ := by rw [← cfc_star]; rfl
  change (NormedSpace.exp (w • cfc Real.log ρ))ᴴ = NormedSpace.exp (star w • cfc Real.log ρ)
  rw [← Matrix.exp_conjTranspose]; congr 1
  change star (w • cfc Real.log ρ) = star w • cfc Real.log ρ; rw [star_smul, hlog]

/-- Modular automorphism $\sigma_z(X) = \rho^{iz} X \rho^{-iz}$ on $M_n(\mathbb{C})$. -/
def modularAut {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := cPowMatrix ρ (Complex.I * z) * X * cPowMatrix ρ (-(Complex.I * z))
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp
theorem modularAut_def {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    ⇑(modularAut ρ z) = fun X ↦
      cPowMatrix ρ (Complex.I * z) * X * cPowMatrix ρ (-(Complex.I * z)) := by rfl
@[simp, grind =] theorem modularAut_apply {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    modularAut ρ z X = cPowMatrix ρ (Complex.I * z) * X * cPowMatrix ρ (-(Complex.I * z)) := by rfl
@[simp] theorem modularAut_zero {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    modularAut ρ 0 = LinearMap.id := by ext X; simp [modularAut]
theorem modularAut_add {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (z₁ z₂ : ℂ) :
    (modularAut ρ z₁).comp (modularAut ρ z₂) = modularAut ρ (z₁ + z₂) := by
  refine LinearMap.ext fun X ↦ ?_
  simp only [LinearMap.comp_apply, modularAut_apply, mul_add, neg_add_rev]
  calc cPowMatrix ρ (Complex.I * z₁) *
          (cPowMatrix ρ (Complex.I * z₂) * X * cPowMatrix ρ (-(Complex.I * z₂))) *
          cPowMatrix ρ (-(Complex.I * z₁))
      = (cPowMatrix ρ (Complex.I * z₁) * cPowMatrix ρ (Complex.I * z₂)) * X *
          (cPowMatrix ρ (-(Complex.I * z₂)) * cPowMatrix ρ (-(Complex.I * z₁))) := by
        simp only [Matrix.mul_assoc]
    _ = cPowMatrix ρ (Complex.I * z₁ + Complex.I * z₂) * X *
          cPowMatrix ρ (-(Complex.I * z₂) + -(Complex.I * z₁)) := by
        rw [← cPowMatrix_add, ← cPowMatrix_add]
theorem modularAut_half_I {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    modularAut ρ (Complex.I / 2) X = ρ ^ (-(1 / 2 : ℝ)) * X * ρ ^ (1 / 2 : ℝ) := by
  have hi : Complex.I * (Complex.I / 2) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I]; push_cast; ring
  rw [modularAut_apply, hi, ← Complex.ofReal_neg, neg_neg, cPowMatrix_ofReal hρ,
    cPowMatrix_ofReal hρ]
theorem modularAut_neg_I {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    modularAut ρ (-Complex.I) X = ρ * X * ρ⁻¹ := by
  have hi : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [modularAut_apply, hi, cPowMatrix_one hρ, cPowMatrix_neg_one hρ]

/-- Lift of a $\mathbb{C}$-linear map $f : B \to B$ to the opposite algebra $B^{\mathrm{op}}$. -/
def opMapLinear {B : Type*} [Ring B] [Algebra ℂ B] (f : B →ₗ[ℂ] B) : Bᵐᵒᵖ →ₗ[ℂ] Bᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv ℂ).toLinearMap.comp
    (f.comp (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap)
theorem opMapLinear_def {B : Type*} [Ring B] [Algebra ℂ B] (f : B →ₗ[ℂ] B) :
    opMapLinear f = (MulOpposite.opLinearEquiv ℂ).toLinearMap.comp
      (f.comp (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap) := by rfl
@[simp, grind =] theorem opMapLinear_op {B : Type*} [Ring B] [Algebra ℂ B] (f : B →ₗ[ℂ] B)
    (b : B) : opMapLinear f (MulOpposite.op b) = MulOpposite.op (f b) := by rfl

/-- Multiplication map $m : B \otimes_{\mathbb{C}} B^{\mathrm{op}} \to B$,
$a \otimes b^{\mathrm{op}} \mapsto a b$. -/
def opMulLinearMap (B : Type*) [Ring B] [Algebra ℂ B] : B ⊗[ℂ] Bᵐᵒᵖ →ₗ[ℂ] B :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a bOp ↦ a * bOp.unop)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ Algebra.smul_mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ Algebra.mul_smul_comm _ _ _)
theorem opMulLinearMap_def (B : Type*) [Ring B] [Algebra ℂ B] :
    opMulLinearMap B = TensorProduct.lift (LinearMap.mk₂ ℂ (fun a bOp ↦ a * bOp.unop)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ Algebra.smul_mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ Algebra.mul_smul_comm _ _ _)) := by rfl
@[simp, grind =] theorem opMulLinearMap_tmul_op {B : Type*} [Ring B] [Algebra ℂ B] (a b : B) :
    opMulLinearMap B (a ⊗ₜ[ℂ] MulOpposite.op b) = a * b := by rfl

/-- Involutive tensor-flip equivalence $\sigma : B \otimes_{\mathbb{C}} B^{\mathrm{op}}
\simeq_{\mathbb{C}} B \otimes_{\mathbb{C}} B^{\mathrm{op}}$,
$a \otimes b^{\mathrm{op}} \mapsto b \otimes a^{\mathrm{op}}$. -/
def opFlipLinearEquiv (B : Type*) [Ring B] [Algebra ℂ B] :
    (B ⊗[ℂ] Bᵐᵒᵖ) ≃ₗ[ℂ] (B ⊗[ℂ] Bᵐᵒᵖ) :=
  let f : B ⊗[ℂ] Bᵐᵒᵖ →ₗ[ℂ] B ⊗[ℂ] Bᵐᵒᵖ :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun a bOp ↦ bOp.unop ⊗ₜ[ℂ] MulOpposite.op a)
      (fun a₁ a₂ bOp ↦ by
        change bOp.unop ⊗ₜ[ℂ] (MulOpposite.op a₁ + MulOpposite.op a₂) = _
        rw [TensorProduct.tmul_add])
      (fun c a bOp ↦ by
        change bOp.unop ⊗ₜ[ℂ] (c • MulOpposite.op a) = _
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'])
      (fun a bOp₁ bOp₂ ↦ TensorProduct.add_tmul bOp₁.unop bOp₂.unop (MulOpposite.op a))
      (fun c a bOp ↦ TensorProduct.smul_tmul' c bOp.unop (MulOpposite.op a))
  have hf : f.comp f = LinearMap.id := TensorProduct.ext' fun a bOp ↦ by
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective bOp; rfl
  LinearEquiv.ofLinearMap f f hf hf
theorem opFlipLinearEquiv_def (B : Type*) [Ring B] [Algebra ℂ B] (a b : B) :
    opFlipLinearEquiv B (a ⊗ₜ[ℂ] MulOpposite.op b) = b ⊗ₜ[ℂ] MulOpposite.op a := by rfl
@[simp, grind =] theorem opFlipLinearEquiv_tmul_op {B : Type*} [Ring B] [Algebra ℂ B] (a b : B) :
    opFlipLinearEquiv B (a ⊗ₜ[ℂ] MulOpposite.op b) = b ⊗ₜ[ℂ] MulOpposite.op a := by rfl
@[simp] theorem opFlipLinearEquiv_apply_apply {B : Type*} [Ring B] [Algebra ℂ B]
    (P : B ⊗[ℂ] Bᵐᵒᵖ) : opFlipLinearEquiv B (opFlipLinearEquiv B P) = P := by
  refine P.inductionOn (fun a bOp ↦ ?_) fun _ _ hx hy ↦ by simp [map_add, hx, hy]
  obtain ⟨b, rfl⟩ := MulOpposite.op_surjective bOp; simp
@[simp] theorem opFlipLinearEquiv_symm (B : Type*) [Ring B] [Algebra ℂ B] :
    (opFlipLinearEquiv B).symm = opFlipLinearEquiv B :=
  LinearEquiv.ext fun P ↦ (opFlipLinearEquiv B).injective (by simp)

end ModularAndOpposite

/-! ### Reflexive and loopfree quantum graphs on $(M_n(\mathbb{C}), \psi)$ -/

section ReflexiveAndLoopfree

private theorem posDef_rpow_mul {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) (s t : ℝ) :
    ρ ^ s * ρ ^ t = ρ ^ (s + t) := (CFC.rpow_add hρ.isUnit).symm
private theorem posDef_rpow_zero' {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    ρ ^ (0 : ℝ) = 1 := CFC.rpow_zero ρ hρ.posSemidef.nonneg
private theorem posDef_rpow_neg_one' {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    ρ ^ (-1 : ℝ) = ρ⁻¹ := by
  rw [hρ.rpow_neg 1, CFC.rpow_one ρ⁻¹ hρ.inv.posSemidef.nonneg]
private theorem posDef_mul_inv {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    ρ * ρ⁻¹ = 1 := by simpa [cPowMatrix_one hρ, cPowMatrix_neg_one hρ] using cPowMatrix_mul_neg ρ 1
private theorem posDef_inv_mul {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    ρ⁻¹ * ρ = 1 := by simpa [cPowMatrix_neg_one hρ, cPowMatrix_one hρ] using cPowMatrix_neg_mul ρ 1

private theorem sum_single_mul_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k : Fin n, ∑ l : Fin n,
      Matrix.single k l (1 : ℂ) * M * Matrix.single l k (1 : ℂ) = M.trace • 1 := by
  ext p r
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hinner : ∀ k l : Fin n,
      (∑ u : Fin n, ∑ v : Fin n,
        (if k = p ∧ l = v then (1 : ℂ) else 0) * M v u * (if l = u ∧ k = r then 1 else 0)) =
      if k = p ∧ k = r then M l l else 0 := fun k l ↦ by
    rw [Finset.sum_eq_single l (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm])
      (by simp), Finset.sum_eq_single l (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
    by_cases hkp : k = p <;> by_cases hkr : k = r <;> simp [hkp, hkr]
  simp_rw [hinner]
  by_cases hpr : p = r
  · subst hpr
    rw [Finset.sum_eq_single p (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk]) (by simp)]
    simp [Matrix.trace, Matrix.diag]
  · rw [Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_]; · simp [hpr]
    split_ifs with h
    · exact absurd (h.1.symm.trans h.2) hpr
    · rfl

private theorem sum_single_mul_single_mid {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a c : Fin n) :
    ∑ b : Fin n, Matrix.single a b (1 : ℂ) * W * Matrix.single b c (1 : ℂ) =
      W.trace • Matrix.single a c (1 : ℂ) := by
  ext p r; simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply, Finset.sum_mul,
    Matrix.smul_apply, smul_eq_mul]
  have hinner : ∀ b : Fin n,
      (∑ u : Fin n, ∑ v : Fin n,
        (if a = p ∧ b = v then (1 : ℂ) else 0) * W v u * (if b = u ∧ c = r then 1 else 0)) =
      W b b * if a = p ∧ c = r then 1 else 0 := fun b ↦ by
    rw [Finset.sum_eq_single b (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm])
      (by simp), Finset.sum_eq_single b (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
    by_cases hap : a = p <;> by_cases hcr : c = r <;> simp [hap, hcr]
  simp_rw [hinner, ← Finset.sum_mul]; rfl

section DefsAndEquivs
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- A quantum edge space $S \subseteq M_n(\mathbb{C})$ is **reflexive** if $I_n \in S$. -/
def IsReflexiveEdgeSpace (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (1 : Matrix (Fin n) (Fin n) ℂ) ∈ S
theorem isReflexiveEdgeSpace_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsReflexiveEdgeSpace S = ((1 : Matrix (Fin n) (Fin n) ℂ) ∈ S) := by rfl
@[simp, grind =] theorem isReflexiveEdgeSpace_iff {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsReflexiveEdgeSpace S ↔ (1 : Matrix (Fin n) (Fin n) ℂ) ∈ S := Iff.rfl
/-- A quantum adjacency matrix $A$ is **reflexive** if
$m \circ (A \otimes \mathrm{Id}_n) \circ m^\ast = \mathrm{Id}_n$. -/
def IsReflexiveAdjMatrix (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
    ((TensorProduct.map A LinearMap.id).comp (comul ψ hψ)) = LinearMap.id
theorem isReflexiveAdjMatrix_def (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsReflexiveAdjMatrix ψ hψ A = ((mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
      ((TensorProduct.map A LinearMap.id).comp (comul ψ hψ)) = LinearMap.id) := by rfl
@[simp, grind =] theorem isReflexiveAdjMatrix_iff
    {A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} :
    IsReflexiveAdjMatrix ψ hψ A ↔ (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
      ((TensorProduct.map A LinearMap.id).comp (comul ψ hψ)) = LinearMap.id := Iff.rfl
/-- A quantum edge projection $P$ is **reflexive** if
$m((\mathrm{Id} \otimes \sigma_{i/2})(P)) = I_n$. -/
def IsReflexiveEdgeProj (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) : Prop :=
  opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
    (TensorProduct.map LinearMap.id
      (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2))) P) = 1
theorem isReflexiveEdgeProj_def
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    IsReflexiveEdgeProj ψ hψ P = (opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
      (TensorProduct.map LinearMap.id
        (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2))) P) = 1) := by rfl
@[simp, grind =] theorem isReflexiveEdgeProj_iff
    {P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ} :
    IsReflexiveEdgeProj ψ hψ P ↔ opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
      (TensorProduct.map LinearMap.id
        (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2))) P) = 1 := Iff.rfl
/-- A quantum edge space $S \subseteq M_n(\mathbb{C})$ is **loopfree** if $I_n \in S^\perp$ with
respect to `kmsInvInner ψ hψ`. -/
def IsLoopfreeEdgeSpace (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ x ∈ S, kmsInvInner ψ hψ 1 x = 0
theorem isLoopfreeEdgeSpace_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsLoopfreeEdgeSpace ψ hψ S = (∀ x ∈ S, kmsInvInner ψ hψ 1 x = 0) := by rfl
@[simp, grind =] theorem isLoopfreeEdgeSpace_iff {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsLoopfreeEdgeSpace ψ hψ S ↔ ∀ x ∈ S, kmsInvInner ψ hψ 1 x = 0 := Iff.rfl
theorem isLoopfreeEdgeSpace_iff_right {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsLoopfreeEdgeSpace ψ hψ S ↔ ∀ x ∈ S, kmsInvInner ψ hψ x 1 = 0 :=
  ⟨fun h x hx ↦ by rw [← kmsInvInner_conj_symm ψ hψ 1 x, h x hx, star_zero],
    fun h x hx ↦ by rw [← kmsInvInner_conj_symm ψ hψ x 1, h x hx, star_zero]⟩
theorem isLoopfreeEdgeSpace_iff_trace_mul_inv {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsLoopfreeEdgeSpace ψ hψ S ↔ ∀ x ∈ S, (x * (densityMatrix ψ hψ)⁻¹).trace = 0 := by
  simp_rw [isLoopfreeEdgeSpace_iff, kmsInvInner_one_left]
/-- A quantum adjacency matrix $A$ is **loopfree** if $m \circ (A \otimes \mathrm{Id}_n) \circ
m^\ast = 0$. -/
def IsLoopfreeAdjMatrix (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
    ((TensorProduct.map A LinearMap.id).comp (comul ψ hψ)) = 0
theorem isLoopfreeAdjMatrix_def (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsLoopfreeAdjMatrix ψ hψ A = ((mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
      ((TensorProduct.map A LinearMap.id).comp (comul ψ hψ)) = 0) := by rfl
@[simp, grind =] theorem isLoopfreeAdjMatrix_iff
    {A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} :
    IsLoopfreeAdjMatrix ψ hψ A ↔ (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
      ((TensorProduct.map A LinearMap.id).comp (comul ψ hψ)) = 0 := Iff.rfl
/-- A quantum edge projection $P$ is **loopfree** if $m((\mathrm{Id} \otimes \sigma_{i/2})(P)) =
0$. -/
def IsLoopfreeEdgeProj (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) : Prop :=
  opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
    (TensorProduct.map LinearMap.id
      (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2))) P) = 0
theorem isLoopfreeEdgeProj_def
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    IsLoopfreeEdgeProj ψ hψ P = (opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
      (TensorProduct.map LinearMap.id
        (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2))) P) = 0) := by rfl
@[simp, grind =] theorem isLoopfreeEdgeProj_iff
    {P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ} :
    IsLoopfreeEdgeProj ψ hψ P ↔ opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
      (TensorProduct.map LinearMap.id
        (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2))) P) = 0 := Iff.rfl

private theorem loopOp_edgeProj_eq_sum_of_isKMSInvONB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) :
    opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
      (TensorProduct.map LinearMap.id
        (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2)))
        (edgeSpaceToEdgeProj ψ hψ S)) =
      densityMatrix ψ hψ ^ (-(1 / 4 : ℝ)) *
        (∑ i : ι, kmsInvInner ψ hψ (X i) 1 • X i) *
        densityMatrix ψ hψ ^ (1 / 4 : ℝ) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  rw [edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB hONB]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, opMapLinear_op,
    opMulLinearMap_tmul_op, modularAut_half_I hρ, ρ]
  have hpow1 : ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (-(1 / 4 : ℝ)) = ρ⁻¹ := by
    rw [posDef_rpow_mul hρ, posDef_rpow_mul hρ,
      show -(1 / 4 : ℝ) + -(1 / 2) + -(1 / 4) = -1 by norm_num, posDef_rpow_neg_one' hρ]
  have hpow2 : ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 2 : ℝ) = ρ ^ (1 / 4 : ℝ) := by
    rw [posDef_rpow_mul hρ]; norm_num
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : ∀ k l : Fin n,
      (ρ ^ (-(1 / 4 : ℝ)) * X i * Matrix.single k l 1 * ρ ^ (-(1 / 4 : ℝ))) *
        (ρ ^ (-(1 / 2 : ℝ)) *
          (ρ ^ (-(1 / 4 : ℝ)) * star (X i) * Matrix.single l k 1 * ρ ^ (-(1 / 4 : ℝ))) *
          ρ ^ (1 / 2 : ℝ)) =
      (ρ ^ (-(1 / 4 : ℝ)) * X i) *
        (Matrix.single k l 1 * (ρ⁻¹ * star (X i)) * Matrix.single l k 1) *
        ρ ^ (1 / 4 : ℝ) := fun k l ↦ by
    calc _ = (ρ ^ (-(1 / 4 : ℝ)) * X i) *
            (Matrix.single k l 1 *
              ((ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (-(1 / 4 : ℝ))) * star (X i)) *
              Matrix.single l k 1) *
            (ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 2 : ℝ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hpow1, hpow2]
  dsimp only [ρ] at heq; simp_rw [heq, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_single_mul_single (ρ⁻¹ * star (X i)), Matrix.trace_mul_comm ρ⁻¹,
    ← kmsInvInner_one_right ψ hψ (X i), Matrix.mul_smul, Matrix.smul_mul, mul_one]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

private theorem loopOp_adjMatrix_eq_mul_loopOp_edgeProj
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
      ((TensorProduct.map (edgeSpaceToAdjMatrix ψ hψ S) LinearMap.id).comp (comul ψ hψ)) Y =
      opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
        (TensorProduct.map LinearMap.id
          (opMapLinear (modularAut (densityMatrix ψ hψ) (Complex.I / 2)))
          (edgeSpaceToEdgeProj ψ hψ S)) * Y := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  obtain ⟨X, hONB, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  let LP := opMulLinearMap (Matrix (Fin n) (Fin n) ℂ)
    (TensorProduct.map LinearMap.id (opMapLinear (modularAut ρ (Complex.I / 2)))
      (edgeSpaceToEdgeProj ψ hψ S))
  have hLP : LP = ρ ^ (-(1 / 4 : ℝ)) * (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) * ρ ^ (1 / 4 : ℝ) :=
    loopOp_edgeProj_eq_sum_of_isKMSInvONB ψ hψ hONB
  have hbasis : ∀ a c : Fin n,
      (mulLinearMap (Matrix (Fin n) (Fin n) ℂ)).comp
        ((TensorProduct.map (edgeSpaceToAdjMatrix ψ hψ S) LinearMap.id).comp (comul ψ hψ))
        (Matrix.single a c 1 * ρ⁻¹) = LP * (Matrix.single a c 1 * ρ⁻¹) := fun a c ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_single_mul_inv_densityMatrix hψ a c,
      map_sum, map_sum]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, mulLinearMap_tmul,
      edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB, Finset.sum_mul]
    rw [Finset.sum_comm, hLP, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : ρ⁻¹ * ρ ^ (1 / 4 : ℝ) = ρ ^ (-(3 / 4 : ℝ)) := by
      rw [← posDef_rpow_neg_one' hρ, posDef_rpow_mul hρ]; norm_num
    have htr : (ρ ^ (-(3 / 4 : ℝ)) * star (X i) * ρ ^ (-(1 / 4 : ℝ))).trace =
        kmsInvInner ψ hψ (X i) 1 := by
      rw [Matrix.trace_mul_comm _ (ρ ^ (-(1 / 4 : ℝ))), ← Matrix.mul_assoc, posDef_rpow_mul hρ,
        show -(1 / 4 : ℝ) + -(3 / 4) = -1 by norm_num, posDef_rpow_neg_one' hρ,
        Matrix.trace_mul_comm ρ⁻¹, kmsInvInner_one_right]
    have hassoc : ∀ b : Fin n,
        (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) * (Matrix.single a b 1 * ρ⁻¹) *
          (ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (-(1 / 4 : ℝ))) * (Matrix.single b c 1 * ρ⁻¹) =
        (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) *
          (Matrix.single a b 1 * (ρ ^ (-(3 / 4 : ℝ)) * star (X i) * ρ ^ (-(1 / 4 : ℝ))) *
            Matrix.single b c 1) * ρ⁻¹ := fun b ↦ by
      calc _ = (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) *
              (Matrix.single a b 1 * ((ρ⁻¹ * ρ ^ (1 / 4 : ℝ)) * star (X i) *
                ρ ^ (-(1 / 4 : ℝ))) * Matrix.single b c 1) * ρ⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hpow]
    dsimp only [ρ] at hassoc; simp_rw [hassoc]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_single_mul_single_mid, htr]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]; rfl
  have hY : Y = ∑ a : Fin n, ∑ c : Fin n, (Y * ρ) a c • (Matrix.single a c 1 * ρ⁻¹) := by
    have hYR : Y * ρ = ∑ a : Fin n, ∑ c : Fin n, (Y * ρ) a c • Matrix.single a c (1 : ℂ) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single (Y * ρ)]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
        ext u v; simp [Matrix.single_apply]
    calc Y = (Y * ρ) * ρ⁻¹ := by rw [Matrix.mul_assoc, posDef_mul_inv hρ, mul_one]
      _ = ∑ a : Fin n, ∑ c : Fin n, (Y * ρ) a c • (Matrix.single a c 1 * ρ⁻¹) := by
        conv_lhs => rw [hYR]; simp only [Finset.sum_mul, Matrix.smul_mul]
  conv_lhs => rw [hY]
  conv_rhs => rw [hY]
  simp only [map_sum, map_smul, Finset.mul_sum, Matrix.mul_smul, hbasis, LP, ρ]

/-- Equivalence of reflexivity between $S \subseteq M_n(\mathbb{C})$ and $P_S$. -/
theorem isReflexiveEdgeSpace_iff_isReflexiveEdgeProj
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsReflexiveEdgeSpace S ↔ IsReflexiveEdgeProj ψ hψ (edgeSpaceToEdgeProj ψ hψ S) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  obtain ⟨X, hONB, hfour⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  rw [isReflexiveEdgeSpace_iff, isReflexiveEdgeProj_iff,
    loopOp_edgeProj_eq_sum_of_isKMSInvONB ψ hψ hONB]
  rw [isKMSInvONB_def] at hONB
  have hpos : ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 4 : ℝ) = 1 := by
    rw [posDef_rpow_mul hρ, neg_add_cancel, posDef_rpow_zero' hρ]
  have hpos' : ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [posDef_rpow_mul hρ, add_neg_cancel, posDef_rpow_zero' hρ]
  refine ⟨fun h1 ↦ by rw [hfour 1 h1, mul_one, hpos], fun hLP ↦ ?_⟩
  have hproj : ∑ i, kmsInvInner ψ hψ (X i) 1 • X i = 1 := by
    calc ∑ i, kmsInvInner ψ hψ (X i) 1 • X i
        = (ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 4 : ℝ))) * (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) *
            (ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 4 : ℝ))) := by rw [hpos', one_mul, mul_one]
      _ = ρ ^ (1 / 4 : ℝ) *
            (ρ ^ (-(1 / 4 : ℝ)) * (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) * ρ ^ (1 / 4 : ℝ)) *
            ρ ^ (-(1 / 4 : ℝ)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hLP, mul_one, hpos']
  rw [← hproj]; exact Submodule.sum_mem S fun i _ ↦ S.smul_mem _ (hONB.1 i)

/-- Equivalence of reflexivity between $S \subseteq M_n(\mathbb{C})$ and $A_S$. -/
theorem isReflexiveEdgeSpace_iff_isReflexiveAdjMatrix
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsReflexiveEdgeSpace S ↔ IsReflexiveAdjMatrix ψ hψ (edgeSpaceToAdjMatrix ψ hψ S) := by
  rw [isReflexiveEdgeSpace_iff_isReflexiveEdgeProj ψ hψ S, isReflexiveEdgeProj_iff,
    isReflexiveAdjMatrix_iff]
  refine ⟨fun hLP ↦ LinearMap.ext fun Y ↦ ?_, fun hLA ↦ ?_⟩
  · rw [loopOp_adjMatrix_eq_mul_loopOp_edgeProj ψ hψ S Y, hLP, one_mul, LinearMap.id_apply]
  · have h1 := LinearMap.congr_fun hLA 1
    rwa [loopOp_adjMatrix_eq_mul_loopOp_edgeProj ψ hψ S 1, mul_one, LinearMap.id_apply] at h1

/-- Equivalence of loopfreeness between $S \subseteq M_n(\mathbb{C})$ and $P_S$. -/
theorem isLoopfreeEdgeSpace_iff_isLoopfreeEdgeProj
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsLoopfreeEdgeSpace ψ hψ S ↔ IsLoopfreeEdgeProj ψ hψ (edgeSpaceToEdgeProj ψ hψ S) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  obtain ⟨X, hONB, hfour⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  rw [isLoopfreeEdgeSpace_iff_right, isLoopfreeEdgeProj_iff,
    loopOp_edgeProj_eq_sum_of_isKMSInvONB ψ hψ hONB]
  rw [isKMSInvONB_def] at hONB
  have hpos' : ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [posDef_rpow_mul hρ, add_neg_cancel, posDef_rpow_zero' hρ]
  constructor
  · intro h0
    have hsum : (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [h0 (X i) (hONB.1 i), zero_smul]
    rw [hsum, mul_zero, zero_mul]
  · intro hLP
    have hproj : (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) = 0 := by
      calc ∑ i, kmsInvInner ψ hψ (X i) 1 • X i
          = (ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 4 : ℝ))) * (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) *
              (ρ ^ (1 / 4 : ℝ) * ρ ^ (-(1 / 4 : ℝ))) := by rw [hpos', one_mul, mul_one]
        _ = ρ ^ (1 / 4 : ℝ) *
              (ρ ^ (-(1 / 4 : ℝ)) * (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) * ρ ^ (1 / 4 : ℝ)) *
              ρ ^ (-(1 / 4 : ℝ)) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hLP, mul_zero, zero_mul]
    have hXi : ∀ j, kmsInvInner ψ hψ (X j) 1 = 0 := fun j ↦ by
      have hinner : kmsInvInner ψ hψ (X j) (∑ i, kmsInvInner ψ hψ (X i) 1 • X i) = 0 := by
        rw [hproj, kmsInvInner_zero_right]
      have hsum : ∀ (s : Finset (Fin (numQuantumEdges S))),
          kmsInvInner ψ hψ (X j) (∑ i ∈ s, kmsInvInner ψ hψ (X i) 1 • X i) =
            ∑ i ∈ s, kmsInvInner ψ hψ (X i) 1 * kmsInvInner ψ hψ (X j) (X i) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum] at hinner; simp_rw [hONB.2.1] at hinner
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)] at hinner
      simpa using hinner
    intro y hy; rw [← hfour y hy]
    have hsum : ∀ (s : Finset (Fin (numQuantumEdges S))),
        kmsInvInner ψ hψ (∑ i ∈ s, kmsInvInner ψ hψ (X i) y • X i) 1 =
          ∑ i ∈ s, star (kmsInvInner ψ hψ (X i) y) * kmsInvInner ψ hψ (X i) 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hXi i, mul_zero]

/-- Equivalence of loopfreeness between $S \subseteq M_n(\mathbb{C})$ and $A_S$. -/
theorem isLoopfreeEdgeSpace_iff_isLoopfreeAdjMatrix
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsLoopfreeEdgeSpace ψ hψ S ↔ IsLoopfreeAdjMatrix ψ hψ (edgeSpaceToAdjMatrix ψ hψ S) := by
  rw [isLoopfreeEdgeSpace_iff_isLoopfreeEdgeProj ψ hψ S, isLoopfreeEdgeProj_iff,
    isLoopfreeAdjMatrix_iff]
  refine ⟨fun hLP ↦ LinearMap.ext fun Y ↦ ?_, fun hLA ↦ ?_⟩
  · rw [loopOp_adjMatrix_eq_mul_loopOp_edgeProj ψ hψ S Y, hLP, zero_mul, LinearMap.zero_apply]
  · have h1 := LinearMap.congr_fun hLA 1
    rwa [loopOp_adjMatrix_eq_mul_loopOp_edgeProj ψ hψ S 1, mul_one, LinearMap.zero_apply] at h1

end DefsAndEquivs

end ReflexiveAndLoopfree

/-! ### KMS-undirected and GNS-undirected quantum graphs on $(M_n(\mathbb{C}), \psi)$ -/

section Undirected

private def starSubmodule {n : ℕ} (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {x | star x ∈ S}
  add_mem' hx hy := by change star _ ∈ S; rw [star_add]; exact S.add_mem hx hy
  zero_mem' := by change star 0 ∈ S; rw [star_zero]; exact S.zero_mem
  smul_mem' c x hx := by change star (c • x) ∈ S; rw [star_smul]; exact S.smul_mem (star c) hx

private theorem isKMSInvONB_starSubmodule {n : ℕ} {ι : Type*} [DecidableEq ι]
    {ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ} {hψ : IsFaithfulPosFunctional ψ}
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {X : ι → Matrix (Fin n) (Fin n) ℂ}
    (hONB : IsKMSInvONB ψ hψ S X) :
    IsKMSInvONB ψ hψ (starSubmodule S) (fun i ↦ star (X i)) := by
  rw [isKMSInvONB_def] at hONB ⊢
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, le_antisymm (Submodule.span_le.mpr ?_) fun z hz ↦ ?_⟩
  · change star (star (X i)) ∈ S; rw [star_star]; exact hONB.1 i
  · rw [kmsInvInner_star_star, hONB.2.1]; by_cases h : i = j <;> simp [h, eq_comm]
  · rintro _ ⟨i, rfl⟩; change star (star (X i)) ∈ S; rw [star_star]; exact hONB.1 i
  · have hsz : star z ∈ Submodule.span ℂ (Set.range X) := hONB.2.2.symm ▸ hz
    suffices hst : ∀ w ∈ Submodule.span ℂ (Set.range X),
        star w ∈ Submodule.span ℂ (Set.range fun i ↦ star (X i)) by
      simpa using hst (star z) hsz
    intro w hw
    refine Submodule.span_induction
      (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩)
      (by rw [star_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ hx hy ↦ by rw [star_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [star_smul]; exact Submodule.smul_mem _ _ hx) hw

private def posDefConj {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun X := ρ * X * ρ⁻¹
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp
private def cPowConj {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (w : ℂ) :
    Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun X := cPowMatrix ρ w * X * cPowMatrix ρ (-w)
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp

private theorem exists_poly_cPowConj {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    (w : ℂ) : ∃ p : ℂ[X], cPowConj ρ w = Polynomial.aeval (posDefConj ρ) p := by
  let u := hρ.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℂ := (u : Matrix (Fin n) (Fin n) ℂ)
  have hu := Unitary.mem_iff.mp u.2
  have hstarU_mul : star U * U = 1 := hu.1
  have hU_mul : U * star U = 1 := hu.2
  let uUnit : (Matrix (Fin n) (Fin n) ℂ)ˣ := Units.mkOfMulEqOne U (star U) hU_mul
  have huUnit_inv : (↑uUnit⁻¹ : Matrix (Fin n) (Fin n) ℂ) = star U :=
    Units.inv_eq_of_mul_eq_one_right hU_mul
  let μ : Fin n → ℝ := hρ.isHermitian.eigenvalues
  have hμ_pos : ∀ k : Fin n, 0 < μ k := hρ.eigenvalues_pos
  let L : Matrix (Fin n) (Fin n) ℂ := U * Matrix.diagonal (fun k ↦ (Real.log (μ k) : ℂ)) * star U
  have hL_herm : L.IsHermitian := by
    have hdiag : star (Matrix.diagonal fun k : Fin n ↦ (Real.log (μ k) : ℂ)) =
        Matrix.diagonal fun k ↦ (Real.log (μ k) : ℂ) := by
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij, hij.symm]
    change star L = L; dsimp only [L]; rw [star_mul, star_mul, star_star, hdiag, ← Matrix.mul_assoc]
  have hexp_diag : ∀ f : Fin n → ℂ, NormedSpace.exp (U * Matrix.diagonal f * star U) =
      U * Matrix.diagonal (fun k ↦ Complex.exp (f k)) * star U := fun f ↦ by
    have h1 : U * Matrix.diagonal f * star U = (uUnit : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal f * (↑uUnit⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by rw [huUnit_inv]; rfl
    rw [h1, Matrix.exp_units_conj, Matrix.exp_diagonal, huUnit_inv]
    congr 2; ext k; rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  have hρ_spec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U :=
    hρ.isHermitian.spectral_theorem
  have hexpL : NormedSpace.exp L = ρ := by
    rw [hexp_diag]
    have hfun : (fun k : Fin n ↦ Complex.exp (Real.log (μ k))) = RCLike.ofReal ∘ μ := by
      ext k; simp [← Complex.ofReal_exp, Real.exp_log (hμ_pos k)]
    rw [hfun]; exact hρ_spec.symm
  have hcfc : cfc Real.log ρ = L := by rw [← hexpL, hL_herm.cfc_log_exp]
  have hcPow : ∀ z : ℂ, cPowMatrix ρ z =
      U * Matrix.diagonal (fun k ↦ Complex.exp (z * (Real.log (μ k) : ℂ))) * star U := fun z ↦ by
    have hsmul : z • L = U * Matrix.diagonal (fun k ↦ z * (Real.log (μ k) : ℂ)) * star U := by
      have hd : z • Matrix.diagonal (fun k : Fin n ↦ (Real.log (μ k) : ℂ)) =
          Matrix.diagonal fun k ↦ z * (Real.log (μ k) : ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, mul_ite]
      dsimp only [L]; rw [← Algebra.smul_mul_assoc, ← Matrix.mul_smul, hd]
    rw [cPowMatrix, hcfc, hsmul, hexp_diag]
  have hρ_diag : star U * ρ * U = Matrix.diagonal fun k ↦ (μ k : ℂ) := by
    conv_lhs => rw [hρ_spec]
    calc star U * (U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U) * U
        = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ μ) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun k ↦ (μ k : ℂ) := by rw [hstarU_mul, one_mul, mul_one]; rfl
  have hρinv_diag : star U * ρ⁻¹ * U = Matrix.diagonal fun k ↦ ((μ k : ℂ))⁻¹ := by
    have hfn : (fun k : Fin n ↦ Complex.exp ((-1 : ℂ) * (Real.log (μ k) : ℂ))) =
        fun k ↦ ((μ k : ℂ))⁻¹ := by
      ext k; rw [neg_one_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (hμ_pos k)]
    rw [← cPowMatrix_neg_one hρ, hcPow (-1), hfn]
    calc star U * (U * Matrix.diagonal (fun k ↦ ((μ k : ℂ))⁻¹) * star U) * U
        = (star U * U) * Matrix.diagonal (fun k ↦ ((μ k : ℂ))⁻¹) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal fun k ↦ ((μ k : ℂ))⁻¹ := by rw [hstarU_mul, one_mul, mul_one]
  have hpow : ∀ (m : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n),
      (star U * ((posDefConj ρ ^ m) X) * U) j k =
        ((μ j : ℂ) / (μ k : ℂ)) ^ m * (star U * X * U) j k := by
    intro m; induction m with
    | zero => intro X j k; simp
    | succ m ih =>
      intro X j k
      have hstep : star U * ((posDefConj ρ ^ (m + 1)) X) * U =
          (star U * ρ * U) * (star U * ((posDefConj ρ ^ m) X) * U) * (star U * ρ⁻¹ * U) := by
        rw [pow_succ']
        change star U * (ρ * ((posDefConj ρ ^ m) X) * ρ⁻¹) * U = _
        calc star U * (ρ * ((posDefConj ρ ^ m) X) * ρ⁻¹) * U
            = star U * ρ * (U * star U) * ((posDefConj ρ ^ m) X) * (U * star U) * ρ⁻¹ * U := by
              rw [hU_mul, mul_one, mul_one]; simp only [Matrix.mul_assoc]
          _ = (star U * ρ * U) * (star U * ((posDefConj ρ ^ m) X) * U) * (star U * ρ⁻¹ * U) := by
              simp only [Matrix.mul_assoc]
      rw [hstep, hρ_diag, hρinv_diag, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
        ih X j k, pow_succ', div_eq_mul_inv]
      ring
  classical
  let ratio : Fin n × Fin n → ℂ := fun jk ↦ (μ jk.1 : ℂ) / (μ jk.2 : ℂ)
  let nodes : Finset ℂ := Finset.univ.image ratio
  let r : ℂ → ℂ := fun c ↦
    if h : ∃ jk : Fin n × Fin n, ratio jk = c then
      Complex.exp (w * ((Real.log (μ (Classical.choose h).1) : ℂ) -
        (Real.log (μ (Classical.choose h).2) : ℂ)))
    else 0
  let p : ℂ[X] := Lagrange.interpolate nodes id r
  refine ⟨p, LinearMap.ext fun X ↦ ?_⟩
  have hval : ∀ j k : Fin n, Polynomial.eval (ratio (j, k)) p =
      Complex.exp (w * (Real.log (μ j) : ℂ)) * Complex.exp (-w * (Real.log (μ k) : ℂ)) := by
    intro j k
    have hmem : ratio (j, k) ∈ nodes := Finset.mem_image_of_mem ratio (Finset.mem_univ (j, k))
    have heval := Lagrange.eval_interpolate_at_node r (Set.injOn_id (nodes : Set ℂ)) hmem
    simp only [id_eq, p] at heval ⊢; rw [heval]; dsimp only [r]; split_ifs with hex
    · have hchoose : ratio (Classical.choose hex) = ratio (j, k) := Classical.choose_spec hex
      let j' := (Classical.choose hex).1
      let k' := (Classical.choose hex).2
      have hreal : μ j' / μ k' = μ j / μ k :=
        Complex.ofReal_injective (by simpa [ratio, j', k'] using hchoose)
      have hlog : Real.log (μ j') - Real.log (μ k') = Real.log (μ j) - Real.log (μ k) := by
        rw [← Real.log_div (hμ_pos j').ne' (hμ_pos k').ne',
          ← Real.log_div (hμ_pos j).ne' (hμ_pos k).ne', hreal]
      have hlogC : (Real.log (μ j') : ℂ) - (Real.log (μ k') : ℂ) =
          (Real.log (μ j) : ℂ) - (Real.log (μ k) : ℂ) := by exact_mod_cast hlog
      rw [hlogC, mul_sub, sub_eq_add_neg, Complex.exp_add, neg_mul]
    · exact absurd ⟨(j, k), rfl⟩ hex
  have haeval : ∀ (q : ℂ[X]) (j k : Fin n),
      (star U * ((Polynomial.aeval (posDefConj ρ) q) X) * U) j k =
        Polynomial.eval (ratio (j, k)) q * (star U * X * U) j k := by
    intro q
    refine Polynomial.induction_on' q
      (fun q₁ q₂ h₁ h₂ j k ↦ by
        rw [map_add, LinearMap.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          Polynomial.eval_add, add_mul, h₁ j k, h₂ j k])
      fun m a j k ↦ ?_
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, hpow m X j k]
    ring
  have hconj_eq : star U * (cPowConj ρ w X) * U =
      star U * ((Polynomial.aeval (posDefConj ρ) p) X) * U := by
    have hmid : star U * (cPowConj ρ w X) * U =
        Matrix.diagonal (fun i ↦ Complex.exp (w * (Real.log (μ i) : ℂ))) * (star U * X * U) *
          Matrix.diagonal (fun i ↦ Complex.exp (-w * (Real.log (μ i) : ℂ))) := by
      change star U * (cPowMatrix ρ w * X * cPowMatrix ρ (-w)) * U = _
      rw [hcPow w, hcPow (-w)]
      calc _ = (star U * U) *
              Matrix.diagonal (fun i ↦ Complex.exp (w * (Real.log (μ i) : ℂ))) *
              (star U * X * U) *
              Matrix.diagonal (fun i ↦ Complex.exp (-w * (Real.log (μ i) : ℂ))) *
              (star U * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hstarU_mul, one_mul, mul_one]
    ext j k
    rw [haeval p j k, hval j k, hmid, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
  calc cPowConj ρ w X
      = (U * star U) * (cPowConj ρ w X) * (U * star U) := by rw [hU_mul, one_mul, mul_one]
    _ = U * (star U * (cPowConj ρ w X) * U) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (star U * ((Polynomial.aeval (posDefConj ρ) p) X) * U) * star U := by rw [hconj_eq]
    _ = (U * star U) * ((Polynomial.aeval (posDefConj ρ) p) X) * (U * star U) := by
        simp only [Matrix.mul_assoc]
    _ = (Polynomial.aeval (posDefConj ρ) p) X := by rw [hU_mul, one_mul, mul_one]

private theorem cPowMatrix_conj_mem_of_posDefConj_mem {n : ℕ}
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hS : ∀ x ∈ S, ρ * x * ρ⁻¹ ∈ S) (w : ℂ) {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ S) :
    cPowMatrix ρ w * x * cPowMatrix ρ (-w) ∈ S := by
  obtain ⟨p, hp⟩ := exists_poly_cPowConj hρ w
  change cPowConj ρ w x ∈ S; rw [hp]
  refine Polynomial.induction_on' p
    (fun _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact S.add_mem h₁ h₂) fun m a ↦ ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply]
  refine S.smul_mem a ?_
  induction m with
  | zero => simpa using hx
  | succ m ih => rw [pow_succ']; exact hS _ ih

private def blockConjMatrix {n : ℕ} (C D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun pq p'q' : Fin n × Fin n ↦ C pq.1 p'q'.1 * D p'q'.2 pq.2
private theorem blockConjMatrix_mulVec {n : ℕ} (C D X : Matrix (Fin n) (Fin n) ℂ) :
    (blockConjMatrix C D).mulVec (fun pq : Fin n × Fin n ↦ X pq.1 pq.2) =
      fun pq : Fin n × Fin n ↦ (C * X * D) pq.1 pq.2 := by
  ext ⟨p, q⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockConjMatrix,
    Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ by ring
private theorem star_blockConjMatrix {n : ℕ} (C D : Matrix (Fin n) (Fin n) ℂ) :
    star (blockConjMatrix C D) = blockConjMatrix (star C) (star D) := by
  ext ⟨p, q⟩ ⟨p', q'⟩; simp only [blockConjMatrix, star_eq_conjTranspose, conjTranspose_apply,
    Matrix.of_apply, star_mul]; ring
private theorem blockConjMatrix_mul {n : ℕ} (C₁ D₁ C₂ D₂ : Matrix (Fin n) (Fin n) ℂ) :
    blockConjMatrix C₁ D₁ * blockConjMatrix C₂ D₂ = blockConjMatrix (C₁ * C₂) (D₂ * D₁) := by
  ext ⟨p, q⟩ ⟨r, s⟩; simp only [blockConjMatrix, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
@[simp] private theorem blockConjMatrix_one {n : ℕ} :
    blockConjMatrix (1 : Matrix (Fin n) (Fin n) ℂ) 1 = 1 := by
  ext ⟨p, q⟩ ⟨r, s⟩; simp only [blockConjMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hp : p = r <;> by_cases hq : q = s <;> simp [hp, hq, eq_comm]

private theorem tensorOpEquivMatrix_map_conj {n : ℕ} (C D : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun X ↦ C * X * D
        map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
        map_smul' := fun _ _ ↦ by simp }
    tensorOpEquivMatrix n (TensorProduct.map f (opMapLinear f) P) =
      blockConjMatrix C D * tensorOpEquivMatrix n P * blockConjMatrix D C := by
  intro f; refine P.inductionOn ?_ fun x y hx hy ↦ by simp [map_add, mul_add, add_mul, hx, hy]
  intro a bOp; obtain ⟨b, rfl⟩ := MulOpposite.op_surjective bOp; ext ⟨p, q⟩ ⟨r, s⟩
  have h1 : ∀ r' s' : Fin n,
      (blockConjMatrix C D * tensorOpEquivMatrix n (a ⊗ₜ[ℂ] MulOpposite.op b)) (p, q) (r', s') =
        (C * a) p r' * (b * D) s' q := fun r' s' ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q' _ ↦ by
      simp only [blockConjMatrix, Matrix.of_apply, tensorOpEquivMatrix_tmul_op]; ring
  simp only [TensorProduct.map_tmul, opMapLinear_op, tensorOpEquivMatrix_tmul_op, f,
    LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [h1]; rw [Matrix.mul_assoc C b D, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ ↦ by simp only [blockConjMatrix, Matrix.of_apply]; ring
private theorem tensorOpEquivMatrix_map_modularAut {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    tensorOpEquivMatrix n
      (TensorProduct.map (modularAut ρ z) (opMapLinear (modularAut ρ z)) P) =
      blockConjMatrix (cPowMatrix ρ (Complex.I * z)) (cPowMatrix ρ (-(Complex.I * z))) *
        tensorOpEquivMatrix n P *
        blockConjMatrix (cPowMatrix ρ (-(Complex.I * z))) (cPowMatrix ρ (Complex.I * z)) :=
  tensorOpEquivMatrix_map_conj _ _ P

section UndirectedDefsAndEquivs
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- A quantum edge space $S \subseteq M_n(\mathbb{C})$ is **KMS-undirected** if $S^\ast = S$. -/
def IsKMSUndirectedEdgeSpace (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ x ∈ S, star x ∈ S
theorem isKMSUndirectedEdgeSpace_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsKMSUndirectedEdgeSpace S = (∀ x ∈ S, star x ∈ S) := by rfl
@[simp, grind =] theorem isKMSUndirectedEdgeSpace_iff
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsKMSUndirectedEdgeSpace S ↔ ∀ x ∈ S, star x ∈ S := Iff.rfl
/-- Set-equality characterization $S^\ast = S$ of `IsKMSUndirectedEdgeSpace`. -/
theorem isKMSUndirectedEdgeSpace_iff_star_eq {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsKMSUndirectedEdgeSpace S ↔ star '' (S : Set (Matrix (Fin n) (Fin n) ℂ)) = (S : Set _) := by
  refine ⟨fun h ↦ Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
    fun x hx ↦ ⟨star x, h x hx, star_star x⟩,
    fun h x hx ↦ by have : star x ∈ (S : Set _) := h ▸ ⟨x, hx, rfl⟩; exact this⟩
/-- A quantum edge projection $P$ is **KMS-undirected** if $\sigma(P) = P$. -/
def IsKMSUndirectedEdgeProj
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) : Prop :=
  opFlipLinearEquiv (Matrix (Fin n) (Fin n) ℂ) P = P
theorem isKMSUndirectedEdgeProj_def
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    IsKMSUndirectedEdgeProj P = (opFlipLinearEquiv (Matrix (Fin n) (Fin n) ℂ) P = P) := by rfl
@[simp, grind =] theorem isKMSUndirectedEdgeProj_iff
    {P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ} :
    IsKMSUndirectedEdgeProj P ↔ opFlipLinearEquiv (Matrix (Fin n) (Fin n) ℂ) P = P := Iff.rfl
/-- A quantum adjacency matrix $A$ is **KMS-undirected** if self-adjoint for `kmsInner ψ hψ`. -/
def IsKMSUndirectedAdjMatrix
    (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x y : Matrix (Fin n) (Fin n) ℂ, kmsInner ψ hψ (A x) y = kmsInner ψ hψ x (A y)
theorem isKMSUndirectedAdjMatrix_def
    (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsKMSUndirectedAdjMatrix ψ hψ A =
      (∀ x y : Matrix (Fin n) (Fin n) ℂ, kmsInner ψ hψ (A x) y = kmsInner ψ hψ x (A y)) := by rfl
@[simp, grind =] theorem isKMSUndirectedAdjMatrix_iff
    {A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} :
    IsKMSUndirectedAdjMatrix ψ hψ A ↔
      ∀ x y : Matrix (Fin n) (Fin n) ℂ, kmsInner ψ hψ (A x) y = kmsInner ψ hψ x (A y) := Iff.rfl
/-- A quantum edge space $S \subseteq M_n(\mathbb{C})$ is **GNS-undirected** if $S^\ast = S$ and
$\rho S \rho^{-1} = S$. -/
def IsGNSUndirectedEdgeSpace (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  IsKMSUndirectedEdgeSpace S ∧ ∀ x ∈ S, densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈ S
theorem isGNSUndirectedEdgeSpace_def (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsGNSUndirectedEdgeSpace ψ hψ S = (IsKMSUndirectedEdgeSpace S ∧
      ∀ x ∈ S, densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈ S) := by rfl
@[simp, grind =] theorem isGNSUndirectedEdgeSpace_iff
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsGNSUndirectedEdgeSpace ψ hψ S ↔ IsKMSUndirectedEdgeSpace S ∧
      ∀ x ∈ S, densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈ S := Iff.rfl
/-- Set-equality characterization $\rho S \rho^{-1} = S$ in `IsGNSUndirectedEdgeSpace`. -/
theorem isGNSUndirectedEdgeSpace_iff_image_eq {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsGNSUndirectedEdgeSpace ψ hψ S ↔ IsKMSUndirectedEdgeSpace S ∧
      (fun x ↦ densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹) '' (S : Set _) =
        (S : Set _) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.Subset.antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) fun x hx ↦ ?_, fun h x hx ↦ by
      have : densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈
          (S : Set (Matrix (Fin n) (Fin n) ℂ)) := h ▸ ⟨x, hx, rfl⟩
      exact this⟩
  have hinv_mem : ρ⁻¹ * x * ρ ∈ S := by
    simpa [cPowMatrix_neg_one hρ, cPowMatrix_one hρ] using
      cPowMatrix_conj_mem_of_posDefConj_mem hρ h (-1) hx
  refine ⟨ρ⁻¹ * x * ρ, hinv_mem, ?_⟩
  calc ρ * (ρ⁻¹ * x * ρ) * ρ⁻¹ = (ρ * ρ⁻¹) * x * (ρ * ρ⁻¹) := by simp only [Matrix.mul_assoc]
    _ = x := by rw [posDef_mul_inv hρ, one_mul, mul_one]

/-- A quantum edge projection $P \in M_n(\mathbb{C}) \otimes_{\mathbb{C}}
M_n(\mathbb{C})^{\mathrm{op}}$ is **GNS-undirected** if $\sigma(P) = P$ and
$(\sigma_z \otimes \sigma_z)(P) = P$ for all $z \in \mathbb{C}$. -/
def IsGNSUndirectedEdgeProj
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) : Prop :=
  IsKMSUndirectedEdgeProj P ∧ ∀ z : ℂ, TensorProduct.map (modularAut (densityMatrix ψ hψ) z)
    (opMapLinear (modularAut (densityMatrix ψ hψ) z)) P = P
theorem isGNSUndirectedEdgeProj_def
    (P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ) :
    IsGNSUndirectedEdgeProj ψ hψ P = (IsKMSUndirectedEdgeProj P ∧
      ∀ z : ℂ, TensorProduct.map (modularAut (densityMatrix ψ hψ) z)
        (opMapLinear (modularAut (densityMatrix ψ hψ) z)) P = P) := by rfl
@[simp, grind =] theorem isGNSUndirectedEdgeProj_iff
    {P : Matrix (Fin n) (Fin n) ℂ ⊗[ℂ] (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ} :
    IsGNSUndirectedEdgeProj ψ hψ P ↔ IsKMSUndirectedEdgeProj P ∧
      ∀ z : ℂ, TensorProduct.map (modularAut (densityMatrix ψ hψ) z)
        (opMapLinear (modularAut (densityMatrix ψ hψ) z)) P = P := Iff.rfl

/-- A quantum adjacency matrix $A : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is **GNS-undirected** if
it is self-adjoint with respect to `gnsInner ψ`. -/
def IsGNSUndirectedAdjMatrix
    (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x y : Matrix (Fin n) (Fin n) ℂ, gnsInner ψ (A x) y = gnsInner ψ x (A y)
theorem isGNSUndirectedAdjMatrix_def
    (A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    IsGNSUndirectedAdjMatrix ψ A =
      (∀ x y : Matrix (Fin n) (Fin n) ℂ, gnsInner ψ (A x) y = gnsInner ψ x (A y)) := by rfl
@[simp, grind =] theorem isGNSUndirectedAdjMatrix_iff
    {A : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ} :
    IsGNSUndirectedAdjMatrix ψ A ↔
      ∀ x y : Matrix (Fin n) (Fin n) ℂ, gnsInner ψ (A x) y = gnsInner ψ x (A y) := Iff.rfl

private theorem isKMSUndirectedEdgeSpace_iff_starSubmodule_eq
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} :
    IsKMSUndirectedEdgeSpace S ↔ starSubmodule S = S := by
  refine ⟨fun h ↦ Submodule.ext fun x ↦ ⟨fun hx ↦ by simpa using h (star x) hx, fun hx ↦ h x hx⟩,
    fun h x hx ↦ by have hx' : x ∈ starSubmodule S := h.symm ▸ hx; exact hx'⟩

/-- Equivalence of KMS-undirectedness between $S \subseteq M_n(\mathbb{C})$ and $P_S$. -/
theorem isKMSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeProj
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsKMSUndirectedEdgeSpace S ↔ IsKMSUndirectedEdgeProj (edgeSpaceToEdgeProj ψ hψ S) := by
  obtain ⟨X, hONB, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  have hflip : opFlipLinearEquiv (Matrix (Fin n) (Fin n) ℂ) (edgeSpaceToEdgeProj ψ hψ S) =
      edgeSpaceToEdgeProj ψ hψ (starSubmodule S) := by
    rw [edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB hONB,
      edgeSpaceToEdgeProj_eq_sum_of_isKMSInvONB (isKMSInvONB_starSubmodule hONB)]
    simp only [map_sum, opFlipLinearEquiv_tmul_op, star_star]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [isKMSUndirectedEdgeSpace_iff_starSubmodule_eq, isKMSUndirectedEdgeProj_iff, hflip,
    (edgeSpaceToEdgeProj_injective ψ hψ).eq_iff]

/-- Equivalence of KMS-undirectedness between $S \subseteq M_n(\mathbb{C})$ and $A_S$. -/
theorem isKMSUndirectedEdgeSpace_iff_isKMSUndirectedAdjMatrix
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsKMSUndirectedEdgeSpace S ↔ IsKMSUndirectedAdjMatrix ψ hψ (edgeSpaceToAdjMatrix ψ hψ S) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  obtain ⟨X, hONB, _⟩ := exists_kmsInvOrthonormalBasis ψ hψ S
  have hadj : ∀ x y : Matrix (Fin n) (Fin n) ℂ,
      kmsInner ψ hψ (edgeSpaceToAdjMatrix ψ hψ S x) y =
        kmsInner ψ hψ x (edgeSpaceToAdjMatrix ψ hψ (starSubmodule S) y) := fun x y ↦ by
    rw [edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB hONB x,
      edgeSpaceToAdjMatrix_eq_sum_of_isKMSInvONB (isKMSInvONB_starSubmodule hONB) y]
    simp only [kmsInner_def, star_sum, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, star_star]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hst : ∀ r : ℝ, star (ρ ^ r) = ρ ^ r := fun r ↦ (hρ.rpow_posDef r).isHermitian.eq
    have hpL : ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 2 : ℝ) = ρ ^ (1 / 4 : ℝ) := by
      rw [posDef_rpow_mul hρ]; norm_num
    have hpR : ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 4 : ℝ)) = ρ ^ (1 / 4 : ℝ) := by
      rw [posDef_rpow_mul hρ]; norm_num
    have hstarV : star ((ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) * x *
        (ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (-(1 / 4 : ℝ)))) =
        (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) * star x *
          (ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (-(1 / 4 : ℝ))) := by
      simp only [star_mul, star_star, hst, Matrix.mul_assoc]
    rw [hstarV]
    have hlhs : ((ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) * star x *
        (ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (-(1 / 4 : ℝ))) * ρ ^ (1 / 2 : ℝ) * y *
        ρ ^ (1 / 2 : ℝ)).trace =
        (star x * ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (1 / 4 : ℝ) * y * ρ ^ (1 / 4 : ℝ) *
          X i * ρ ^ (1 / 4 : ℝ)).trace := by
      calc _ = ((ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ)) *
              (star x * ρ ^ (1 / 4 : ℝ) * star (X i) * (ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 2 : ℝ)) *
                y * ρ ^ (1 / 2 : ℝ))).trace := by simp only [Matrix.mul_assoc]
        _ = (star x * ρ ^ (1 / 4 : ℝ) * star (X i) * (ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 2 : ℝ)) *
              y * (ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 4 : ℝ))) * X i * ρ ^ (1 / 4 : ℝ)).trace := by
            rw [Matrix.trace_mul_comm (ρ ^ (-(1 / 4 : ℝ)) * X i * ρ ^ (1 / 4 : ℝ))]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hpL, hpR]
    have hrhs : (star x * ρ ^ (1 / 2 : ℝ) *
        ((ρ ^ (-(1 / 4 : ℝ)) * star (X i) * ρ ^ (1 / 4 : ℝ)) * y *
          (ρ ^ (1 / 4 : ℝ) * X i * ρ ^ (-(1 / 4 : ℝ)))) * ρ ^ (1 / 2 : ℝ)).trace =
        (star x * ρ ^ (1 / 4 : ℝ) * star (X i) * ρ ^ (1 / 4 : ℝ) * y * ρ ^ (1 / 4 : ℝ) *
          X i * ρ ^ (1 / 4 : ℝ)).trace := by
      calc _ = (star x * (ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 4 : ℝ))) * star (X i) * ρ ^ (1 / 4 : ℝ) *
              y * ρ ^ (1 / 4 : ℝ) * X i * (ρ ^ (-(1 / 4 : ℝ)) * ρ ^ (1 / 2 : ℝ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hpR, hpL]
    exact hlhs.trans hrhs.symm
  rw [isKMSUndirectedEdgeSpace_iff_starSubmodule_eq, isKMSUndirectedAdjMatrix_iff]
  refine ⟨fun hS x y ↦ by rw [hadj x y, hS], fun hA ↦ edgeSpaceToAdjMatrix_injective ψ hψ ?_⟩
  refine LinearMap.ext fun y ↦ ?_
  let d := edgeSpaceToAdjMatrix ψ hψ (starSubmodule S) y - edgeSpaceToAdjMatrix ψ hψ S y
  have hd : kmsInner ψ hψ d d = 0 := by rw [kmsInner_sub_right, ← hadj d y, hA d y, sub_self]
  exact sub_eq_zero.mp ((kmsInner_self_eq_zero_iff ψ hψ).mp hd)

private theorem blockConj_cPow_comm_edgeSpaceProjMatrix
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hconj : ∀ x ∈ S, densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈ S) (w : ℂ) :
    blockConjMatrix (cPowMatrix (densityMatrix ψ hψ) w) (cPowMatrix (densityMatrix ψ hψ) (-w)) *
        edgeSpaceProjMatrix ψ hψ S =
      edgeSpaceProjMatrix ψ hψ S *
        blockConjMatrix (cPowMatrix (densityMatrix ψ hψ) w)
          (cPowMatrix (densityMatrix ψ hψ) (-w)) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  let M := edgeSpaceProjMatrix ψ hψ S
  have hMproj := isStarProjection_edgeSpaceProjMatrix ψ hψ S
  have hMidem : M * M = M := hMproj.isIdempotentElem.eq
  have hMstar : star M = M := hMproj.isSelfAdjoint
  have hinv_mat : ∀ z : ℂ,
      M * blockConjMatrix (cPowMatrix ρ z) (cPowMatrix ρ (-z)) * M =
        blockConjMatrix (cPowMatrix ρ z) (cPowMatrix ρ (-z)) * M := fun z ↦ by
    apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ ?_
    let c := ρ ^ (-(1 / 4 : ℝ))
    let cInv := ρ ^ (1 / 4 : ℝ)
    let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p q ↦ (M.mulVec v) (p, q)
    let X : Matrix (Fin n) (Fin n) ℂ := cInv * V * cInv
    have hcc : c * cInv = 1 := by
      dsimp only [c, cInv]; rw [posDef_rpow_mul hρ, neg_add_cancel, posDef_rpow_zero' hρ]
    have hcc' : cInv * c = 1 := by
      dsimp only [c, cInv]; rw [posDef_rpow_mul hρ, add_neg_cancel, posDef_rpow_zero' hρ]
    have hV : c * X * c = V := by
      calc c * (cInv * V * cInv) * c
          = (c * cInv) * V * (cInv * c) := by simp only [Matrix.mul_assoc]
        _ = V := by rw [hcc, hcc', one_mul, mul_one]
    have hvecX : (fun pq : Fin n × Fin n ↦ (c * X * c) pq.1 pq.2) = M.mulVec v := by
      rw [hV]; ext ⟨p, q⟩; rfl
    have hXmem : X ∈ S := by
      rw [← mulVec_edgeSpaceProjMatrix_eq_self_iff ψ hψ S X, hvecX, Matrix.mulVec_mulVec, hMidem]
    have hZmem : cPowMatrix ρ z * X * cPowMatrix ρ (-z) ∈ S :=
      cPowMatrix_conj_mem_of_posDefConj_mem hρ hconj z hXmem
    have hcomm1 : cPowMatrix ρ z * c = c * cPowMatrix ρ z := by
      dsimp only [c]; rw [← cPowMatrix_ofReal hρ (-(1 / 4 : ℝ)), cPowMatrix_comm]
    have hcomm2 : c * cPowMatrix ρ (-z) = cPowMatrix ρ (-z) * c := by
      dsimp only [c]; rw [← cPowMatrix_ofReal hρ (-(1 / 4 : ℝ)), cPowMatrix_comm]
    have hZweight : c * (cPowMatrix ρ z * X * cPowMatrix ρ (-z)) * c =
        cPowMatrix ρ z * V * cPowMatrix ρ (-z) := by
      calc c * (cPowMatrix ρ z * X * cPowMatrix ρ (-z)) * c
          = (c * cPowMatrix ρ z) * X * (cPowMatrix ρ (-z) * c) := by simp only [Matrix.mul_assoc]
        _ = cPowMatrix ρ z * (c * X * c) * cPowMatrix ρ (-z) := by
            rw [← hcomm1, ← hcomm2]; simp only [Matrix.mul_assoc]
        _ = cPowMatrix ρ z * V * cPowMatrix ρ (-z) := by rw [hV]
    let Bz := blockConjMatrix (cPowMatrix ρ z) (cPowMatrix ρ (-z))
    have hWvec : Bz.mulVec (M.mulVec v) = fun pq : Fin n × Fin n ↦
        (c * (cPowMatrix ρ z * X * cPowMatrix ρ (-z)) * c) pq.1 pq.2 := by
      rw [hZweight, ← blockConjMatrix_mulVec]; rfl
    have hfixed := (mulVec_edgeSpaceProjMatrix_eq_self_iff ψ hψ S _).mpr hZmem
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    change M.mulVec (Bz.mulVec (M.mulVec v)) = Bz.mulVec (M.mulVec v)
    rw [hWvec]; exact hfixed
  have h1 := hinv_mat w
  have h2 := congrArg star (hinv_mat (star w))
  rw [star_mul, star_mul, star_mul, hMstar, star_blockConjMatrix, star_cPowMatrix, star_cPowMatrix,
    star_neg, star_star, ← Matrix.mul_assoc] at h2
  exact h1.symm.trans h2

private theorem posDefConj_mem_of_blockConj_edgeSpaceProjMatrix
    {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hz : blockConjMatrix (densityMatrix ψ hψ) (densityMatrix ψ hψ)⁻¹ *
      edgeSpaceProjMatrix ψ hψ S *
      blockConjMatrix (densityMatrix ψ hψ)⁻¹ (densityMatrix ψ hψ) =
      edgeSpaceProjMatrix ψ hψ S)
    {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ∈ S) :
    densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈ S := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  have hcomm : blockConjMatrix ρ ρ⁻¹ * edgeSpaceProjMatrix ψ hψ S =
      edgeSpaceProjMatrix ψ hψ S * blockConjMatrix ρ ρ⁻¹ := by
    calc blockConjMatrix ρ ρ⁻¹ * edgeSpaceProjMatrix ψ hψ S
        = (blockConjMatrix ρ ρ⁻¹ * edgeSpaceProjMatrix ψ hψ S * blockConjMatrix ρ⁻¹ ρ) *
            blockConjMatrix ρ ρ⁻¹ := by
          rw [Matrix.mul_assoc, blockConjMatrix_mul, posDef_inv_mul hρ, blockConjMatrix_one,
            mul_one]
      _ = edgeSpaceProjMatrix ψ hψ S * blockConjMatrix ρ ρ⁻¹ := by rw [hz]
  let c := ρ ^ (-(1 / 4 : ℝ))
  have hc1 : c * ρ = ρ * c := by
    calc c * ρ = cPowMatrix ρ ((-(1 / 4 : ℝ) : ℝ) : ℂ) * cPowMatrix ρ 1 := by
          rw [cPowMatrix_ofReal hρ, cPowMatrix_one hρ]
      _ = cPowMatrix ρ 1 * cPowMatrix ρ ((-(1 / 4 : ℝ) : ℝ) : ℂ) := cPowMatrix_comm _ _ _
      _ = ρ * c := by rw [cPowMatrix_one hρ, cPowMatrix_ofReal hρ]
  have hc2 : ρ⁻¹ * c = c * ρ⁻¹ := by
    calc ρ⁻¹ * c = cPowMatrix ρ (-1) * cPowMatrix ρ ((-(1 / 4 : ℝ) : ℝ) : ℂ) := by
          rw [cPowMatrix_neg_one hρ, cPowMatrix_ofReal hρ]
      _ = cPowMatrix ρ ((-(1 / 4 : ℝ) : ℝ) : ℂ) * cPowMatrix ρ (-1) := cPowMatrix_comm _ _ _
      _ = c * ρ⁻¹ := by rw [cPowMatrix_ofReal hρ, cPowMatrix_neg_one hρ]
  have hweight : (fun pq : Fin n × Fin n ↦ (c * (ρ * x * ρ⁻¹) * c) pq.1 pq.2) =
      (blockConjMatrix ρ ρ⁻¹).mulVec (fun pq : Fin n × Fin n ↦ (c * x * c) pq.1 pq.2) := by
    rw [blockConjMatrix_mulVec]; ext ⟨p, q⟩
    have hm : c * (ρ * x * ρ⁻¹) * c = ρ * (c * x * c) * ρ⁻¹ := by
      calc c * (ρ * x * ρ⁻¹) * c = (c * ρ) * x * (ρ⁻¹ * c) := by simp only [Matrix.mul_assoc]
        _ = ρ * (c * x * c) * ρ⁻¹ := by rw [hc1, hc2]; simp only [Matrix.mul_assoc]
    exact congrFun (congrFun hm p) q
  rw [← mulVec_edgeSpaceProjMatrix_eq_self_iff ψ hψ S, hweight, Matrix.mulVec_mulVec, ← hcomm,
    ← Matrix.mulVec_mulVec, (mulVec_edgeSpaceProjMatrix_eq_self_iff ψ hψ S x).mpr hx]

/-- Equivalence of GNS-undirectedness between $S \subseteq M_n(\mathbb{C})$ and $P_S$. -/
theorem isGNSUndirectedEdgeSpace_iff_isGNSUndirectedEdgeProj
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsGNSUndirectedEdgeSpace ψ hψ S ↔
      IsGNSUndirectedEdgeProj ψ hψ (edgeSpaceToEdgeProj ψ hψ S) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  have hP : tensorOpEquivMatrix n (edgeSpaceToEdgeProj ψ hψ S) = edgeSpaceProjMatrix ψ hψ S := by
    rw [edgeSpaceToEdgeProj_def, StarAlgEquiv.apply_symm_apply]
  rw [isGNSUndirectedEdgeSpace_iff, isGNSUndirectedEdgeProj_iff]
  refine and_congr (isKMSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeProj ψ hψ S) ⟨fun hconj z ↦ ?_,
    fun hmod x hx ↦ ?_⟩
  · refine (tensorOpEquivMatrix n).injective
      (show tensorOpEquivMatrix n _ = tensorOpEquivMatrix n _ from ?_)
    rw [tensorOpEquivMatrix_map_modularAut, hP,
      blockConj_cPow_comm_edgeSpaceProjMatrix ψ hψ hconj (Complex.I * z), Matrix.mul_assoc,
      blockConjMatrix_mul, cPowMatrix_mul_neg, blockConjMatrix_one, mul_one]
  · have hz := congrArg (tensorOpEquivMatrix n) (hmod (-Complex.I))
    have hexp1 : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [tensorOpEquivMatrix_map_modularAut, hP, hexp1, cPowMatrix_one hρ,
      cPowMatrix_neg_one hρ] at hz
    exact posDefConj_mem_of_blockConj_edgeSpaceProjMatrix ψ hψ hz hx

private theorem adjToProjMatrix_cPowConj (w : ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) :
    adjToProjMatrix ψ hψ ((cPowConj (densityMatrix ψ hψ) (-w)).comp
      (B.comp (cPowConj (densityMatrix ψ hψ) w))) =
      blockConjMatrix (cPowMatrix (densityMatrix ψ hψ) (-w))
        (cPowMatrix (densityMatrix ψ hψ) w) *
        adjToProjMatrix ψ hψ B *
        blockConjMatrix (cPowMatrix (densityMatrix ψ hψ) w)
          (cPowMatrix (densityMatrix ψ hψ) (-w)) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  let c := ρ ^ (-(1 / 2 : ℝ))
  have hc1 : cPowMatrix ρ w * c = c * cPowMatrix ρ w := by
    dsimp only [c]; rw [← cPowMatrix_ofReal hρ, cPowMatrix_comm]
  have hc2 : c * cPowMatrix ρ (-w) = cPowMatrix ρ (-w) * c := by
    dsimp only [c]; rw [← cPowMatrix_ofReal hρ, cPowMatrix_comm]
  ext ⟨p, q⟩ ⟨r, s⟩
  have hin : cPowMatrix ρ w * (c * Matrix.single q s 1 * c) * cPowMatrix ρ (-w) =
      ∑ q' : Fin n, ∑ s' : Fin n,
        (cPowMatrix ρ w q' q * cPowMatrix ρ (-w) s s') • (c * Matrix.single q' s' 1 * c) := by
    have hmid : cPowMatrix ρ w * Matrix.single q s 1 * cPowMatrix ρ (-w) =
        ∑ q' : Fin n, ∑ s' : Fin n,
          (cPowMatrix ρ w q' q * cPowMatrix ρ (-w) s s') • Matrix.single q' s' (1 : ℂ) := by
      ext u v
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_eq_single s (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hk.symm])
        (by simp), Finset.sum_eq_single q (fun l _ hl ↦ by simp [hl.symm]) (by simp),
        Finset.sum_eq_single u (fun q' _ hq' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hq'])
        (by simp), Finset.sum_eq_single v (fun s' _ hs' ↦ by simp [hs']) (by simp)]
      simp
    calc cPowMatrix ρ w * (c * Matrix.single q s 1 * c) * cPowMatrix ρ (-w)
        = (cPowMatrix ρ w * c) * Matrix.single q s 1 * (c * cPowMatrix ρ (-w)) := by
          simp only [Matrix.mul_assoc]
      _ = c * (cPowMatrix ρ w * Matrix.single q s 1 * cPowMatrix ρ (-w)) * c := by
          rw [hc1, hc2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmid]; simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
          Matrix.smul_mul]
  let Z := B (cPowMatrix ρ w * (c * Matrix.single q s 1 * c) * cPowMatrix ρ (-w))
  have hZ : ∀ p' r' : Fin n, Z p' r' = ∑ q' : Fin n, ∑ s' : Fin n,
      (cPowMatrix ρ w q' q * cPowMatrix ρ (-w) s s') *
        adjToProjMatrix ψ hψ B (p', q') (r', s') := fun p' r' ↦ by
    dsimp only [Z]; rw [hin, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      adjToProjMatrix_apply, c, ρ]
  rw [adjToProjMatrix_apply]
  change (cPowMatrix ρ (-w) * Z * cPowMatrix ρ (-(-w))) p r = _
  rw [neg_neg]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockConjMatrix, Matrix.of_apply, hZ,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q' _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

private theorem adjMatrix_comm_cPowConj_of_mem {S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hconj : ∀ x ∈ S, densityMatrix ψ hψ * x * (densityMatrix ψ hψ)⁻¹ ∈ S) (w : ℂ) :
    (edgeSpaceToAdjMatrix ψ hψ S).comp (cPowConj (densityMatrix ψ hψ) w) =
      (cPowConj (densityMatrix ψ hψ) w).comp (edgeSpaceToAdjMatrix ψ hψ S) := by
  let ρ := densityMatrix ψ hψ
  suffices hinv : (cPowConj ρ (-w)).comp
      ((edgeSpaceToAdjMatrix ψ hψ S).comp (cPowConj ρ w)) = edgeSpaceToAdjMatrix ψ hψ S by
    refine LinearMap.ext fun X ↦ ?_
    have h1 := congrArg (cPowConj ρ w) (LinearMap.congr_fun hinv X)
    dsimp only [LinearMap.comp_apply, cPowConj, LinearMap.coe_mk, AddHom.coe_mk, ρ] at h1 ⊢
    rw [neg_neg] at h1
    calc edgeSpaceToAdjMatrix ψ hψ S (cPowMatrix (densityMatrix ψ hψ) w * X *
            cPowMatrix (densityMatrix ψ hψ) (-w))
        = (cPowMatrix (densityMatrix ψ hψ) w * cPowMatrix (densityMatrix ψ hψ) (-w)) *
            edgeSpaceToAdjMatrix ψ hψ S (cPowMatrix (densityMatrix ψ hψ) w * X *
              cPowMatrix (densityMatrix ψ hψ) (-w)) *
            (cPowMatrix (densityMatrix ψ hψ) w * cPowMatrix (densityMatrix ψ hψ) (-w)) := by
          rw [cPowMatrix_mul_neg, one_mul, mul_one]
      _ = cPowMatrix (densityMatrix ψ hψ) w *
            (cPowMatrix (densityMatrix ψ hψ) (-w) *
              edgeSpaceToAdjMatrix ψ hψ S (cPowMatrix (densityMatrix ψ hψ) w * X *
                cPowMatrix (densityMatrix ψ hψ) (-w)) *
              cPowMatrix (densityMatrix ψ hψ) w) *
            cPowMatrix (densityMatrix ψ hψ) (-w) := by simp only [Matrix.mul_assoc]
      _ = cPowMatrix (densityMatrix ψ hψ) w * edgeSpaceToAdjMatrix ψ hψ S X *
            cPowMatrix (densityMatrix ψ hψ) (-w) := h1
  apply (adjToProjMatrix ψ hψ).injective
  have hM : adjToProjMatrix ψ hψ (edgeSpaceToAdjMatrix ψ hψ S) = edgeSpaceProjMatrix ψ hψ S := by
    rw [edgeSpaceToAdjMatrix_def, LinearEquiv.apply_symm_apply]
  have hcomm := blockConj_cPow_comm_edgeSpaceProjMatrix ψ hψ hconj (-w)
  rw [neg_neg] at hcomm
  rw [adjToProjMatrix_cPowConj ψ hψ w, hM, hcomm, Matrix.mul_assoc, blockConjMatrix_mul,
    cPowMatrix_neg_mul, blockConjMatrix_one, mul_one]

private theorem kmsInner_eq_gnsInner_cPowConj (x y : Matrix (Fin n) (Fin n) ℂ) :
    kmsInner ψ hψ x y = gnsInner ψ x (cPowConj (densityMatrix ψ hψ) ((1 / 2 : ℝ) : ℂ) y) := by
  have hρ := densityMatrix_posDef ψ hψ
  rw [kmsInner_eq_apply, gnsInner_def]; congr 1
  simp only [cPowConj, LinearMap.coe_mk, AddHom.coe_mk, ← Complex.ofReal_neg,
    cPowMatrix_ofReal hρ, Matrix.mul_assoc]

/-- Equivalence of GNS-undirectedness between $S \subseteq M_n(\mathbb{C})$ and $A_S$. -/
theorem isGNSUndirectedEdgeSpace_iff_isGNSUndirectedAdjMatrix
    (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsGNSUndirectedEdgeSpace ψ hψ S ↔ IsGNSUndirectedAdjMatrix ψ (edgeSpaceToAdjMatrix ψ hψ S) := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  let A := edgeSpaceToAdjMatrix ψ hψ S
  let w₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  constructor
  · rintro ⟨hKMS, hconj⟩
    have hAKMS := (isKMSUndirectedEdgeSpace_iff_isKMSUndirectedAdjMatrix ψ hψ S).mp hKMS
    have hcomm := adjMatrix_comm_cPowConj_of_mem ψ hψ hconj w₀
    rw [isGNSUndirectedAdjMatrix_iff]; intro x y
    let y' := cPowConj ρ (-w₀) y
    have hy' : cPowConj ρ w₀ y' = y := by
      dsimp only [y', cPowConj, LinearMap.coe_mk, AddHom.coe_mk]; rw [neg_neg]
      calc cPowMatrix ρ w₀ * (cPowMatrix ρ (-w₀) * y * cPowMatrix ρ w₀) * cPowMatrix ρ (-w₀)
          = (cPowMatrix ρ w₀ * cPowMatrix ρ (-w₀)) * y *
              (cPowMatrix ρ w₀ * cPowMatrix ρ (-w₀)) := by simp only [Matrix.mul_assoc]
        _ = y := by rw [cPowMatrix_mul_neg, one_mul, mul_one]
    calc gnsInner ψ (A x) y = gnsInner ψ (A x) (cPowConj ρ w₀ y') := by rw [hy']
      _ = kmsInner ψ hψ (A x) y' := (kmsInner_eq_gnsInner_cPowConj ψ hψ (A x) y').symm
      _ = kmsInner ψ hψ x (A y') := hAKMS x y'
      _ = gnsInner ψ x (cPowConj ρ w₀ (A y')) := kmsInner_eq_gnsInner_cPowConj ψ hψ x (A y')
      _ = gnsInner ψ x (A y) := by
          have hc := LinearMap.congr_fun hcomm y'
          simp only [LinearMap.comp_apply] at hc; rw [← hc, hy']
  · intro hAGNS
    rw [isGNSUndirectedAdjMatrix_iff] at hAGNS
    have hAstar : ∀ u : Matrix (Fin n) (Fin n) ℂ, A (star u) = star (A u) :=
      (isQuantumAdjMatrix_edgeSpaceToAdjMatrix ψ hψ S).map_star
    have hsym : ∀ a b : Matrix (Fin n) (Fin n) ℂ,
        (ρ * A a * b).trace = (ρ * a * A b).trace := fun a b ↦ by
      have h := hAGNS (star a) b
      rw [gnsInner_def, gnsInner_def, ← trace_densityMatrix_mul ψ hψ,
        ← trace_densityMatrix_mul ψ hψ, hAstar a, star_star, star_star,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
      exact h
    have hAinv : (cPowConj ρ (-(-1))).comp (A.comp (cPowConj ρ (-1))) = A := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, neg_neg, cPowConj, LinearMap.coe_mk, AddHom.coe_mk,
        cPowMatrix_one hρ, cPowMatrix_neg_one hρ]
      have hcomm_inv : A (ρ⁻¹ * x * ρ) = ρ⁻¹ * A x * ρ := by
        apply traceFunctional_injective; refine LinearMap.ext fun z ↦ ?_
        rw [traceFunctional_apply, traceFunctional_apply]
        calc (A (ρ⁻¹ * x * ρ) * z).trace
            = (A (ρ⁻¹ * x * ρ) * z * (ρ⁻¹ * ρ)).trace := by rw [posDef_inv_mul hρ, mul_one]
          _ = (ρ * A (ρ⁻¹ * x * ρ) * (z * ρ⁻¹)).trace := by
              rw [show A (ρ⁻¹ * x * ρ) * z * (ρ⁻¹ * ρ) =
                (A (ρ⁻¹ * x * ρ) * (z * ρ⁻¹)) * ρ by simp only [Matrix.mul_assoc],
                Matrix.trace_mul_comm _ ρ, ← Matrix.mul_assoc]
          _ = (ρ * (ρ⁻¹ * x * ρ) * A (z * ρ⁻¹)).trace := hsym (ρ⁻¹ * x * ρ) (z * ρ⁻¹)
          _ = (x * (ρ * A (z * ρ⁻¹))).trace := by
              rw [show ρ * (ρ⁻¹ * x * ρ) * A (z * ρ⁻¹) =
                (ρ * ρ⁻¹) * x * (ρ * A (z * ρ⁻¹)) by simp only [Matrix.mul_assoc],
                posDef_mul_inv hρ, one_mul]
          _ = (ρ * A (z * ρ⁻¹) * x).trace := Matrix.trace_mul_comm x (ρ * A (z * ρ⁻¹))
          _ = (ρ * (z * ρ⁻¹) * A x).trace := hsym (z * ρ⁻¹) x
          _ = ((ρ⁻¹ * A x * ρ) * z).trace := by
              rw [show ρ * (z * ρ⁻¹) * A x = (ρ * z) * (ρ⁻¹ * A x) by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (ρ * z)]
              simp only [Matrix.mul_assoc]
      rw [hcomm_inv]
      calc ρ * (ρ⁻¹ * A x * ρ) * ρ⁻¹ = (ρ * ρ⁻¹) * A x * (ρ * ρ⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = A x := by rw [posDef_mul_inv hρ, one_mul, mul_one]
    have hM : adjToProjMatrix ψ hψ A = edgeSpaceProjMatrix ψ hψ S := by
      dsimp only [A]; rw [edgeSpaceToAdjMatrix_def, LinearEquiv.apply_symm_apply]
    have hz := congrArg (adjToProjMatrix ψ hψ) hAinv
    rw [adjToProjMatrix_cPowConj ψ hψ (-1) A, neg_neg, cPowMatrix_one hρ,
      cPowMatrix_neg_one hρ, hM] at hz
    have hconj : ∀ x ∈ S, ρ * x * ρ⁻¹ ∈ S := fun x hx ↦
      posDefConj_mem_of_blockConj_edgeSpaceProjMatrix ψ hψ hz hx
    have hcomm := adjMatrix_comm_cPowConj_of_mem ψ hψ hconj w₀
    refine ⟨?_, hconj⟩
    rw [isKMSUndirectedEdgeSpace_iff_isKMSUndirectedAdjMatrix ψ hψ S,
      isKMSUndirectedAdjMatrix_iff]
    intro x y
    calc kmsInner ψ hψ (A x) y
        = gnsInner ψ (A x) (cPowConj ρ w₀ y) := kmsInner_eq_gnsInner_cPowConj ψ hψ (A x) y
      _ = gnsInner ψ x (A (cPowConj ρ w₀ y)) := hAGNS x (cPowConj ρ w₀ y)
      _ = gnsInner ψ x (cPowConj ρ w₀ (A y)) := by
          rw [show A (cPowConj ρ w₀ y) = (A.comp (cPowConj ρ w₀)) y from rfl, hcomm]; rfl
      _ = kmsInner ψ hψ x (A y) := (kmsInner_eq_gnsInner_cPowConj ψ hψ x (A y)).symm

/-- When $\psi$ is tracial, GNS-undirectedness and KMS-undirectedness coincide. -/
theorem isGNSUndirectedEdgeSpace_iff_isKMSUndirectedEdgeSpace_of_isTracial
    (hT : IsTracialFunctional ψ) (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) :
    IsGNSUndirectedEdgeSpace ψ hψ S ↔ IsKMSUndirectedEdgeSpace S := by
  let ρ := densityMatrix ψ hψ
  have hρ : ρ.PosDef := densityMatrix_posDef ψ hψ
  rw [isTracialFunctional_def] at hT
  have hcomm : ∀ x : Matrix (Fin n) (Fin n) ℂ, ρ * x = x * ρ := fun x ↦ by
    apply traceFunctional_injective; refine LinearMap.ext fun y ↦ ?_
    calc traceFunctional (ρ * x) y
        = (ρ * (x * y)).trace := by rw [traceFunctional_apply, Matrix.mul_assoc]
      _ = ψ (x * y) := trace_densityMatrix_mul ψ hψ (x * y)
      _ = ψ (y * x) := hT x y
      _ = (ρ * (y * x)).trace := (trace_densityMatrix_mul ψ hψ (y * x)).symm
      _ = ((x * ρ) * y).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * y), Matrix.mul_assoc]
      _ = traceFunctional (x * ρ) y := (traceFunctional_apply (x * ρ) y).symm
  rw [isGNSUndirectedEdgeSpace_iff]
  exact and_iff_left fun x hx ↦ by
    change ρ * x * ρ⁻¹ ∈ S; rw [hcomm x, Matrix.mul_assoc, posDef_mul_inv hρ, mul_one]; exact hx

end UndirectedDefsAndEquivs

/-- Concrete counterexample on $M_2(\mathbb{C})$ showing that the identity flip formula
$\sigma(x \otimes y) = x \otimes y$ is satisfied by the directed edge space
$S = \mathbb{C} e_{01}$ even though $S \ne S^\ast$. -/
theorem not_kmsUndirected_of_id_sigma_counterexample :
    let ψ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
      (2 : ℂ) • traceFunctional (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ∃ (hQ : IsQuantumSet ψ) (S : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)),
      ¬ IsKMSUndirectedEdgeSpace S ∧
        (LinearMap.id : _ →ₗ[ℂ] _) (edgeSpaceToEdgeProj ψ hQ.isFaithfulPosFunctional S) =
          edgeSpaceToEdgeProj ψ hQ.isFaithfulPosFunctional S := by
  intro ψ
  have hψ1 : IsFaithfulPosFunctional (traceFunctional (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    isFaithfulPosFunctional_traceFunctional_iff.mpr Matrix.PosDef.one
  have hψ : IsFaithfulPosFunctional ψ := by simpa [ψ] using hψ1.smul (by norm_num : (0 : ℝ) < 2)
  have hQ : IsQuantumSet ψ := by
    rw [isQuantumSet_def]; refine ⟨hψ, ?_⟩
    rw [mul_comp_comul_smul_traceFunctional hψ]; simp [inv_one, Matrix.trace_one]
  refine ⟨hQ, Submodule.span ℂ {Matrix.single (0 : Fin 2) 1 1}, fun hkms ↦ ?_, rfl⟩
  have hmem := hkms (Matrix.single 0 1 1) (Submodule.mem_span_singleton_self _)
  rw [Submodule.mem_span_singleton] at hmem; obtain ⟨c, hc⟩ := hmem
  have hentry := congrFun (congrFun hc 1) 0
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [Matrix.smul_apply, Matrix.single_apply, star_eq_conjTranspose, conjTranspose_apply,
    h01, eq_self, and_self, false_and, ↓reduceIte, mul_zero, smul_eq_mul, star_one] at hentry
  exact zero_ne_one hentry

end Undirected

/-! ### Properties of trivial and complete quantum graphs on $M_n(\mathbb{C})$ -/

section ExampleProperties
variable {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (hψ : IsFaithfulPosFunctional ψ)

/-- The trivial quantum edge space $\mathrm{span}_{\mathbb{C}}\{I_n\}$ is reflexive. -/
theorem isReflexiveEdgeSpace_trivialEdgeSpace :
    IsReflexiveEdgeSpace (trivialEdgeSpace n) := by
  rw [isReflexiveEdgeSpace_iff, trivialEdgeSpace_def]; exact Submodule.mem_span_singleton_self 1
/-- The trivial quantum edge space $\mathrm{span}_{\mathbb{C}}\{I_n\}$ is KMS-undirected. -/
theorem isKMSUndirectedEdgeSpace_trivialEdgeSpace :
    IsKMSUndirectedEdgeSpace (trivialEdgeSpace n) := by
  intro x hx; rw [trivialEdgeSpace_def, Submodule.mem_span_singleton] at hx ⊢
  obtain ⟨c, rfl⟩ := hx; exact ⟨star c, by rw [star_smul, star_one]⟩
/-- The trivial quantum edge space $\mathrm{span}_{\mathbb{C}}\{I_n\}$ is GNS-undirected. -/
theorem isGNSUndirectedEdgeSpace_trivialEdgeSpace :
    IsGNSUndirectedEdgeSpace ψ hψ (trivialEdgeSpace n) := by
  have hρ := densityMatrix_posDef ψ hψ
  refine ⟨isKMSUndirectedEdgeSpace_trivialEdgeSpace, fun x hx ↦ ?_⟩
  rw [trivialEdgeSpace_def, Submodule.mem_span_singleton] at hx ⊢; obtain ⟨c, rfl⟩ := hx
  exact ⟨c, by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, posDef_mul_inv hρ]⟩
/-- The complete quantum edge space $M_n(\mathbb{C})$ is reflexive. -/
theorem isReflexiveEdgeSpace_completeEdgeSpace :
    IsReflexiveEdgeSpace (completeEdgeSpace n) := by
  rw [isReflexiveEdgeSpace_iff, completeEdgeSpace_def]; exact Submodule.mem_top
/-- The complete quantum edge space $M_n(\mathbb{C})$ is KMS-undirected. -/
theorem isKMSUndirectedEdgeSpace_completeEdgeSpace :
    IsKMSUndirectedEdgeSpace (completeEdgeSpace n) := by
  rw [isKMSUndirectedEdgeSpace_iff, completeEdgeSpace_def]; exact fun _ _ ↦ Submodule.mem_top
/-- The complete quantum edge space $M_n(\mathbb{C})$ is GNS-undirected. -/
theorem isGNSUndirectedEdgeSpace_completeEdgeSpace :
    IsGNSUndirectedEdgeSpace ψ hψ (completeEdgeSpace n) :=
  ⟨isKMSUndirectedEdgeSpace_completeEdgeSpace,
    by rw [completeEdgeSpace_def]; exact fun _ _ ↦ Submodule.mem_top⟩
end ExampleProperties

end Papers.arxiv_2507_15534
