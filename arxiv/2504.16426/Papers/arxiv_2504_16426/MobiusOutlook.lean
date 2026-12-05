module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Hazazi Ahmad Sumadi, Nurisya Mohd
   Shah, Umair Abdul Halim, Hishamuddin Zainuddin, "Qubit Geometry through Holomorphic
   Quantization", arXiv:2504.16426 (v1), https://arxiv.org/abs/2504.16426v1, DOI:
   https://doi.org/10.2478/qic-2025-0022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.GeneralizedCircle.Basic
public import PaperLib.Geometry.Complex.ProjectiveSpace
public import PaperLib.Geometry.Complex.FanoKStability.FubiniStudy
public import PaperLib.Geometry.GeometricStructures.QuadricProjective
public import PaperLib.Topology.Constructions.PermutationDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2504_16426.HopfLineBundle
public import Papers.arxiv_2504_16426.RiemannSphereSymmetry
public import TauCeti.Data.Sym.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Projectivization
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Topology.Sym.Basic

import PaperLib.Geometry.Complex.KahlerPotential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Projectivization
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.TwoForm.Basic
import TauCeti.Topology.Algebra.Projectivization

/-!
# Section 5 Möbius Outlook: 3-Transitivity, Generalized Circles, Qudit Hopf, Symmetric Product

This module formalizes the Section 5 Möbius outlook of `arXiv:2504.16426v1`:
1. Exact 3-transitivity of `PSL(2, ℂ)` on `OnePoint ℂ`.
2. Generalized circle invariance under `GL(2, ℂ)`, `PSL(2, ℂ)`, and `su2MobiusAction`.
3. The qudit generalized Hopf fibration `S¹ → S^{2n+1} → ℂP^n` via
   `TauCeti.ComplexProjectiveSpace.mk n` (reducing at `n = 1` to `hopfToOnePoint`).
4. The symmetric product `SP^n(ℂP¹) = Sym (OnePoint ℂ) n ≃ₜ (OnePoint ℂ)^n / S_n` (noting that
   `main.tex:693` omits the exponent `n` in writing `\mathbb{C}\text{P}^1 / S_n`) and its
   homeomorphisms to `TauCeti.ComplexProjectiveSpace n`.
5. Symplectic / Kähler structure and unitary + permutation invariance of the flat form on `ℂ^{n+1}`
   and the canonical Fubini–Study forms `TauCeti.fubiniStudyKahlerForm n` and
   `TauCeti.ComplexProjectiveSpace.fubiniStudyForm n`, together with the `U(n + 1)`-equivariant
   biholomorphism `ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞ TauCeti.ComplexProjectiveSpace n` and the `n = 1`
   pullback bridge to `OnePoint.fubiniStudyForm` and `cp1SymplecticForm`.
-/

public section

open Complex Matrix Metric Set Filter Function ComplexConjugate TauCeti Polynomial
open scoped Manifold Topology ContDiff EuclideanSpace MatrixGroups Real TauCeti.ComplexManifold
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace Sym
export PaperLib.Sym
  (permSetoid liftOfFn continuous_liftOfFn liftOfFn_ofFn quotientPermHomeomorph)
end Sym

namespace TauCeti.ComplexProjectiveSpace
export PaperLib.Geometry.Complex.ComplexProjectiveSpace
  (fubiniStudyForm isKahler_fubiniStudyForm tames_fubiniStudyForm)
end TauCeti.ComplexProjectiveSpace

namespace Papers.arxiv_2504_16426

/-! ### 1. Exact 3-transitivity and generalized circle invariance -/

/-- Exact 3-transitivity of `PSL(2, ℂ)` on `OnePoint ℂ` (Section 5 outlook, `main.tex:691`). -/
theorem psl_exact_three_transitive {x₁ x₂ x₃ y₁ y₂ y₃ : OnePoint ℂ}
    (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃) :
    ∃! g : PSL(2, ℂ), g • x₁ = y₁ ∧ g • x₂ = y₂ ∧ g • x₃ = y₃ := by
  let _ : IsAlgClosed ℂ := Complex.isAlgClosed
  have hb : Injective ![x₁, x₂, x₃] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hp : Injective ![y₁, y₂, y₃] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨g, hg, huniq⟩ := OnePoint.existsUnique_psl_smul_eq_of_injective hb hp
  refine ⟨g, ⟨?_, ?_, ?_⟩, fun h ⟨h₁, h₂, h₃⟩ ↦ huniq h ?_⟩
  · exact congrFun hg 0
  · exact congrFun hg 1
  · exact congrFun hg 2
  · ext i; fin_cases i <;> assumption

/-- Exact 3-transitivity of `PSL(2, ℂ)` on triples `Fin 3 → OnePoint ℂ`. -/
theorem psl_exact_three_transitive_triple {b p : Fin 3 → OnePoint ℂ}
    (hb : Injective b) (hp : Injective p) : ∃! g : PSL(2, ℂ), g • b = p := by
  let _ : IsAlgClosed ℂ := Complex.isAlgClosed
  exact OnePoint.existsUnique_psl_smul_eq_of_injective hb hp

/-- Generalized circle `a |z|² - 2 Re(conj b * z) + c = 0` in `OnePoint ℂ`, including `∞` iff
`a = 0`. -/
def generalizedCircleOnePoint (a : ℝ) (b : ℂ) (c : ℝ) : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | x.elim (a = 0) (fun z ↦ z ∈ Complex.genCircle a b c)}

theorem generalizedCircleOnePoint_def (a : ℝ) (b : ℂ) (c : ℝ) :
    generalizedCircleOnePoint a b c =
      {x : OnePoint ℂ | x.elim (a = 0) (fun z ↦ z ∈ Complex.genCircle a b c)} := by rfl

@[simp] theorem coe_mem_generalizedCircleOnePoint_iff {a : ℝ} {b : ℂ} {c : ℝ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ generalizedCircleOnePoint a b c ↔ Complex.genCircleQuad a b c z = 0 :=
  Iff.rfl

@[simp] theorem infty_mem_generalizedCircleOnePoint_iff {a : ℝ} {b : ℂ} {c : ℝ} :
    (OnePoint.infty : OnePoint ℂ) ∈ generalizedCircleOnePoint a b c ↔ a = 0 :=
  Iff.rfl

@[simp] theorem generalizedCircleOnePoint_smul {t : ℝ} (ht : t ≠ 0) (a : ℝ) (b : ℂ) (c : ℝ) :
    generalizedCircleOnePoint (t * a) ((t : ℂ) * b) (t * c) =
      generalizedCircleOnePoint a b c := by
  ext x; induction x using OnePoint.rec with
  | infty => simp [mul_eq_zero, ht]
  | coe z => simp [mul_eq_zero, ht]

/-- Predicate characterizing non-degenerate generalized circles (Euclidean circles and extended
lines) on `OnePoint ℂ`. -/
def IsGeneralizedCircleOnePoint (S : Set (OnePoint ℂ)) : Prop :=
  ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧ S = generalizedCircleOnePoint a b c

theorem isGeneralizedCircleOnePoint_def (S : Set (OnePoint ℂ)) :
    IsGeneralizedCircleOnePoint S =
      (∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧ S = generalizedCircleOnePoint a b c) := by
  rfl

theorem isGeneralizedCircleOnePoint_iff {S : Set (OnePoint ℂ)} :
    IsGeneralizedCircleOnePoint S ↔
      ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧ S = generalizedCircleOnePoint a b c :=
  Iff.rfl

theorem isGeneralizedCircleOnePoint_generalizedCircleOnePoint {a : ℝ} {b : ℂ} {c : ℝ}
    (h : a * c < ‖b‖ ^ 2) : IsGeneralizedCircleOnePoint (generalizedCircleOnePoint a b c) :=
  ⟨a, b, c, h, rfl⟩

/-- Every non-degenerate generalized circle `generalizedCircleOnePoint a b c` is closed in
`OnePoint ℂ`. -/
theorem isClosed_generalizedCircleOnePoint {a : ℝ} {b : ℂ} {c : ℝ} (h : a * c < ‖b‖ ^ 2) :
    IsClosed (generalizedCircleOnePoint a b c) := by
  by_cases ha : a = 0
  · subst ha
    rw [← isOpen_compl_iff, show (generalizedCircleOnePoint 0 b c)ᶜ =
        ((↑) : ℂ → OnePoint ℂ) '' (Complex.genCircle 0 b c)ᶜ by
      ext x; induction x using OnePoint.rec with
      | infty => simp
      | coe z => simp]
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _
      (Complex.isClosed_genCircle 0 b c).isOpen_compl
  · rw [show generalizedCircleOnePoint a b c =
        ((↑) : ℂ → OnePoint ℂ) '' Complex.genCircle a b c by
      ext x; induction x using OnePoint.rec with
      | infty => simp [ha]
      | coe z => simp]
    exact ((Complex.isCompact_genCircle_of_ne_zero ha h).image
      (OnePoint.continuous_coe (X := ℂ))).isClosed

private lemma mem_generalizedCircleOnePoint_iff_hermitian (a : ℝ) (b : ℂ) (c : ℝ)
    (x : OnePoint ℂ) :
    x ∈ generalizedCircleOnePoint a b c ↔
      star (x.elim ![1, 0] (fun z ↦ ![z, 1])) ⬝ᵥ
        ((!![(a : ℂ), -b; -conj b, (c : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          x.elim ![1, 0] (fun z ↦ ![z, 1])) = 0 := by
  induction x using OnePoint.rec with
  | infty => simp [dotProduct]
  | coe z =>
    have hquad : star ![z, (1 : ℂ)] ⬝ᵥ
        ((!![(a : ℂ), -b; -conj b, (c : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![z, 1]) =
        (Complex.genCircleQuad a b c z : ℂ) := by
      rw [Complex.ofReal_genCircleQuad]; simp [dotProduct]; ring
    rw [coe_mem_generalizedCircleOnePoint_iff, OnePoint.elim_some, hquad, Complex.ofReal_eq_zero]

/-- Möbius transformations in `GL(2, ℂ)` map generalized circles on `OnePoint ℂ` to generalized
circles (`main.tex:691`). -/
theorem gl2_smul_image_generalizedCircleOnePoint (M : GL (Fin 2) ℂ) {S : Set (OnePoint ℂ)}
    (hS : IsGeneralizedCircleOnePoint S) :
    IsGeneralizedCircleOnePoint ((M • ·) '' S) := by
  obtain ⟨a, b, c, hdisc, rfl⟩ := hS
  let N : Matrix (Fin 2) (Fin 2) ℂ := ((M⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  let H : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), -b; -conj b, (c : ℂ)]
  let H' : Matrix (Fin 2) (Fin 2) ℂ := Nᴴ * H * N
  let a' : ℝ := (H' 0 0).re
  let b' : ℂ := -(H' 0 1)
  let c' : ℝ := (H' 1 1).re
  have hH_herm : Hᴴ = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hH'_herm : H'ᴴ = H' := by
    simp [H', Matrix.conjTranspose_mul, hH_herm, Matrix.mul_assoc]
  have h00_im : (H' 0 0).im = 0 := by
    have h := congrFun (congrFun hH'_herm 0) 0
    have him := congrArg Complex.im h; simp at him; linarith
  have h11_im : (H' 1 1).im = 0 := by
    have h := congrFun (congrFun hH'_herm 1) 1
    have him := congrArg Complex.im h; simp at him; linarith
  have h10 : H' 1 0 = -conj b' := by
    have h := congrFun (congrFun hH'_herm 1) 0
    simp [b', ← h]
  have hH'_mat : H' = !![(a' : ℂ), -b'; -conj b', (c' : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j
    · apply Complex.ext <;> simp [a', h00_im]
    · simp [b']
    · exact h10
    · apply Complex.ext <;> simp [c', h11_im]
  have hdetN : N.det ≠ 0 := (M⁻¹ : GL (Fin 2) ℂ).det.ne_zero
  have hdisc' : a' * c' < ‖b'‖ ^ 2 := by
    have hdetH : H.det = ((a * c - ‖b‖ ^ 2 : ℝ) : ℂ) := by
      simp [H, Matrix.det_fin_two, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdetH' : H'.det = ((a' * c' - ‖b'‖ ^ 2 : ℝ) : ℂ) := by
      rw [hH'_mat]; simp [Matrix.det_fin_two, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdet_eq : H'.det = ((‖N.det‖ ^ 2 : ℝ) : ℂ) * H.det := by
      rw [show H' = Nᴴ * H * N from rfl, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
      ring
    have hre : a' * c' - ‖b'‖ ^ 2 = ‖N.det‖ ^ 2 * (a * c - ‖b‖ ^ 2) := by
      rw [hdetH] at hdet_eq
      exact_mod_cast hdetH'.symm.trans hdet_eq
    have hpos : 0 < ‖N.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdetN)
    nlinarith
  refine ⟨a', b', c', hdisc', ?_⟩
  ext x
  have heq : x ∈ generalizedCircleOnePoint a' b' c' ↔
      (M⁻¹ • x) ∈ generalizedCircleOnePoint a b c := by
    let w : Fin 2 → ℂ := x.elim ![1, 0] (fun z ↦ ![z, 1])
    have hw_H' : (M⁻¹ • x) ∈ generalizedCircleOnePoint a b c ↔
        star (N *ᵥ w) ⬝ᵥ (H *ᵥ (N *ᵥ w)) = 0 := by
      have hNx : ∃ lam : ℂ, lam ≠ 0 ∧
          (N *ᵥ w) = lam • (M⁻¹ • x).elim ![1, 0] (fun z ↦ ![z, 1]) := by
        induction x using OnePoint.rec with
        | infty =>
          rw [show w = ![1, 0] from rfl, OnePoint.smul_infty_eq_ite]
          by_cases h10' : N 1 0 = 0
          · have h00' : N 0 0 ≠ 0 := fun h ↦ hdetN (by simp [Matrix.det_fin_two, h, h10'])
            refine ⟨N 0 0, h00', ?_⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h10' h)]
            ext i; fin_cases i <;> simp [Matrix.mulVec_fin_two, h10']
          · refine ⟨N 1 0, h10', ?_⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h10')]
            ext i; fin_cases i
            · simp only [Matrix.mulVec_fin_two, Pi.smul_apply, smul_eq_mul, OnePoint.elim_some]
              change N 0 0 * 1 + N 0 1 * 0 = N 1 0 * (N 0 0 / N 1 0)
              rw [mul_one, mul_zero, add_zero, mul_div_cancel₀ _ h10']
            · simp only [Matrix.mulVec_fin_two, Pi.smul_apply, smul_eq_mul, OnePoint.elim_some]
              change N 1 0 * 1 + N 1 1 * 0 = N 1 0 * 1
              ring
        | coe z =>
          rw [show w = ![z, 1] from rfl, OnePoint.smul_some_eq_ite]
          by_cases hz' : N 1 0 * z + N 1 1 = 0
          · have h0z : N 0 0 * z + N 0 1 ≠ 0 := by
              intro h0
              have hdet0 : N.det = 0 := by
                have h1 : N 1 1 = -(N 1 0 * z) := eq_neg_of_add_eq_zero_right hz'
                have h0' : N 0 1 = -(N 0 0 * z) := eq_neg_of_add_eq_zero_right h0
                rw [Matrix.det_fin_two, h1, h0']; ring
              exact hdetN hdet0
            refine ⟨N 0 0 * z + N 0 1, h0z, ?_⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz' h)]
            ext i; fin_cases i <;> simp [Matrix.mulVec_fin_two, hz']
          · refine ⟨N 1 0 * z + N 1 1, hz', ?_⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hz')]
            ext i; fin_cases i
            · simp only [Matrix.mulVec_fin_two, Pi.smul_apply, smul_eq_mul, OnePoint.elim_some]
              change N 0 0 * z + N 0 1 * 1 =
                (N 1 0 * z + N 1 1) * ((N 0 0 * z + N 0 1) / (N 1 0 * z + N 1 1))
              rw [mul_one, mul_div_cancel₀ _ hz']
            · simp only [Matrix.mulVec_fin_two, Pi.smul_apply, smul_eq_mul, OnePoint.elim_some]
              change N 1 0 * z + N 1 1 * 1 = (N 1 0 * z + N 1 1) * 1
              ring
      obtain ⟨lam, hlam, hNw⟩ := hNx
      rw [mem_generalizedCircleOnePoint_iff_hermitian a b c (M⁻¹ • x), hNw, Matrix.mulVec_smul,
        dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_eq_zero, or_iff_right (mul_ne_zero hlam (star_ne_zero.mpr hlam))]
    have hquad_eq : star (N *ᵥ w) ⬝ᵥ (H *ᵥ (N *ᵥ w)) = star w ⬝ᵥ (H' *ᵥ w) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [hw_H', hquad_eq, show H' = !![(a' : ℂ), -b'; -conj b', (c' : ℂ)] from hH'_mat,
      ← mem_generalizedCircleOnePoint_iff_hermitian a' b' c' x]
  rw [mem_image]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ heq.mpr ?_, fun hx ↦ ⟨M⁻¹ • x, heq.mp hx, by simp⟩⟩
  subst hyx; simpa using hy

/-- Möbius transformations in `PSL(2, ℂ)` preserve `IsGeneralizedCircleOnePoint`. -/
theorem psl_smul_image_generalizedCircleOnePoint (g : PSL(2, ℂ)) {S : Set (OnePoint ℂ)}
    (hS : IsGeneralizedCircleOnePoint S) :
    IsGeneralizedCircleOnePoint ((g • ·) '' S) := by
  induction g using QuotientGroup.induction_on with
  | H A =>
    rw [show ((A : PSL(2, ℂ)) • · : OnePoint ℂ → OnePoint ℂ) =
        ((A : GL (Fin 2) ℂ) • ·) from funext (OnePoint.pslMk_smul A)]
    exact gl2_smul_image_generalizedCircleOnePoint (A : GL (Fin 2) ℂ) hS

/-- `SU(2)` Möbius transformations `su2MobiusAction g` preserve `IsGeneralizedCircleOnePoint`. -/
theorem su2MobiusAction_image_generalizedCircleOnePoint (g : TauCeti.SU2)
    {S : Set (OnePoint ℂ)} (hS : IsGeneralizedCircleOnePoint S) :
    IsGeneralizedCircleOnePoint ((su2MobiusAction g) '' S) := by
  rw [show su2MobiusAction g = ((TauCeti.SU2.toGL g) • ·) from funext (su2MobiusAction_def g)]
  exact gl2_smul_image_generalizedCircleOnePoint (TauCeti.SU2.toGL g) hS

/-! ### 2. Qudit generalized Hopf fibration S¹ → S^{2n+1} → ℂP^n -/

/-- Real dimension of `ℂ^{n+1}` is `2n + 2`, so its unit sphere is `S^{2n+1}`. -/
theorem finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 2 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin (n + 1))),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  ring

/-- Fibers, local trivializations, Serre fibration property, and `n = 1` specialization of the
generalized Hopf fibration `S¹ → S^{2n+1} → ℂP^n` (`main.tex:691`). -/
theorem quditHopfFibration_properties (n : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    (TauCeti.ComplexProjectiveSpace.mk n ⁻¹' {TauCeti.ComplexProjectiveSpace.mk n v} =
        Set.range (fun c : sphere (0 : ℂ) 1 ↦ c • v)) ∧
      Nonempty (sphere (0 : ℂ) 1 ≃ₜ
        TauCeti.ComplexProjectiveSpace.mk n ⁻¹' {TauCeti.ComplexProjectiveSpace.mk n v}) ∧
      TopCat.serreFibrations (TauCeti.ComplexProjectiveSpace.hopfHom n) ∧
      Function.Surjective (TauCeti.ComplexProjectiveSpace.mk n) := by
  refine ⟨?_, ⟨TauCeti.ComplexProjectiveSpace.hopfFiberHomeomorph v⟩,
    TauCeti.ComplexProjectiveSpace.mk_mem_serreFibrations n,
    TauCeti.ComplexProjectiveSpace.mk_surjective n⟩
  ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range,
    TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]

/-- Specialization of `TauCeti.ComplexProjectiveSpace.mk 1` to `hopfToOnePoint`. -/
theorem quditHopfFibration_one_eq_hopfToOnePoint (w : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    TauCeti.ComplexProjectiveSpace.homeomorphOnePoint
      (TauCeti.ComplexProjectiveSpace.mk 1 (swapSphereC2 w)) = hopfToOnePoint w := by
  rfl

/-! ### 3. Symmetric product SP^n(ℂP¹) = Sym (OnePoint ℂ) n ≃ₜ (ℂP¹)^n / S_n ≃ₜ ℂP^n -/

/-- Symmetric product `SP^n(ℂP¹) := Sym (OnePoint ℂ) n` (`main.tex:693`, where the source writes
`SP^n(\mathbb{C}\text{P}^1) = \mathbb{C}\text{P}^1 / S_n` omitting the Cartesian power `n`). -/
abbrev SymProdCP1 (n : ℕ) : Type := Sym (OnePoint ℂ) n

private def cp1PolyFactor (x : OnePoint ℂ) : ℂ[X] :=
  x.elim (1 : ℂ[X]) (fun z ↦ X - C z)

private lemma cp1PolyFactor_monic (x : OnePoint ℂ) : (cp1PolyFactor x).Monic := by
  induction x using OnePoint.rec with
  | infty => simp [cp1PolyFactor]
  | coe z => simpa [cp1PolyFactor] using Polynomial.monic_X_sub_C z

private lemma cp1PolyFactor_ne_zero (x : OnePoint ℂ) : cp1PolyFactor x ≠ 0 :=
  (cp1PolyFactor_monic x).ne_zero

private lemma cp1PolyFactor_degree_le (x : OnePoint ℂ) :
    (cp1PolyFactor x).degree ≤ (1 : WithBot ℕ) := by
  induction x using OnePoint.rec with
  | infty => simp [cp1PolyFactor]
  | coe z => simp [cp1PolyFactor, Polynomial.degree_X_sub_C]

private noncomputable def polyCoeffVec (n : ℕ) : ℂ[X] →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (fun i : Fin (n + 1) ↦ p.coeff i)
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

private lemma polyCoeffVec_ne_zero {n : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0) (hpdeg : p.natDegree ≤ n) :
    polyCoeffVec n p ≠ 0 := fun h ↦ by
  have hi : p.coeff p.natDegree = 0 := by
    simpa [polyCoeffVec] using congrFun (congrArg WithLp.ofLp h) ⟨p.natDegree,
      Nat.lt_succ_of_le hpdeg⟩
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hi

private lemma eq_of_polyCoeffVec_eq {n : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (h : polyCoeffVec n p = polyCoeffVec n q) : p = q := by
  ext k
  by_cases hk : k ≤ n
  · simpa [polyCoeffVec] using congrFun (congrArg WithLp.ofLp h) ⟨k, Nat.lt_succ_of_le hk⟩
  · have hkn : n < k := Nat.not_le.mp hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hkn),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hkn)]

private lemma symProdPoly_monic {n : ℕ} (f : Fin n → OnePoint ℂ) :
    (∏ i : Fin n, cp1PolyFactor (f i)).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ ↦ cp1PolyFactor_monic (f i)

private lemma symProdPoly_ne_zero {n : ℕ} (f : Fin n → OnePoint ℂ) :
    ∏ i : Fin n, cp1PolyFactor (f i) ≠ 0 :=
  (symProdPoly_monic f).ne_zero

private lemma symProdPoly_natDegree_le {n : ℕ} (f : Fin n → OnePoint ℂ) :
    (∏ i : Fin n, cp1PolyFactor (f i)).natDegree ≤ n := by
  by_cases h0 : (∏ i : Fin n, cp1PolyFactor (f i)) = 0
  · simp [h0]
  · have hdeg : (∏ i : Fin n, cp1PolyFactor (f i)).degree ≤ (n : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ cp1PolyFactor_degree_le (f i)).trans ?_
      simp
    exact Polynomial.natDegree_le_of_degree_le hdeg

private lemma count_roots_symProdPoly {n : ℕ} [DecidableEq (OnePoint ℂ)]
    (f : Fin n → OnePoint ℂ) (z : ℂ) :
    (∏ i : Fin n, cp1PolyFactor (f i)).roots.count z =
      (Finset.univ.filter fun i : Fin n ↦ f i = (z : OnePoint ℂ)).card := by
  classical
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ cp1PolyFactor_ne_zero (f i)),
    Multiset.count_bind, Finset.card_filter]
  have hterm : ∀ i : Fin n, (cp1PolyFactor (f i)).roots.count z =
      if f i = (z : OnePoint ℂ) then 1 else 0 := fun i ↦ by
    cases hfi : f i using OnePoint.rec with
    | infty => simp [cp1PolyFactor]
    | coe w =>
      simp only [cp1PolyFactor, OnePoint.elim_some, Polynomial.roots_X_sub_C,
        Multiset.count_singleton, OnePoint.coe_eq_coe]
      by_cases hw : w = z
      · simp [hw]
      · simp [hw, Ne.symm hw]
  simp_rw [hterm]
  rfl

private lemma ofFn_eq_of_symProdPoly_eq {n : ℕ} {f g : Fin n → OnePoint ℂ}
    (h : ∏ i : Fin n, cp1PolyFactor (f i) = ∏ i : Fin n, cp1PolyFactor (g i)) :
    Sym.ofFn f = Sym.ofFn g := by
  classical
  have hfin (h' : Fin n → OnePoint ℂ) :
      Multiset.count (OnePoint.infty : OnePoint ℂ) (Sym.ofFn h' : Multiset (OnePoint ℂ)) +
        (∏ i : Fin n, cp1PolyFactor (h' i)).roots.card = n := by
    have hcard : (∏ i : Fin n, cp1PolyFactor (h' i)).roots.card =
        (Finset.univ.filter fun i : Fin n ↦ h' i ≠ OnePoint.infty).card := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        cp1PolyFactor_ne_zero (h' i)), Multiset.card_bind, Finset.card_filter]
      have hterm : ∀ i : Fin n, (cp1PolyFactor (h' i)).roots.card =
          if h' i ≠ OnePoint.infty then 1 else 0 := fun i ↦ by
        cases hhi : h' i using OnePoint.rec with
        | infty => simp [cp1PolyFactor]
        | coe w => simp [cp1PolyFactor, Polynomial.roots_X_sub_C]
      change (Finset.univ.val.map (Multiset.card ∘ fun i ↦ (cp1PolyFactor (h' i)).roots)).sum =
        ∑ x : Fin n, if h' x ≠ OnePoint.infty then 1 else 0
      simp only [Function.comp_apply, hterm]
      rfl
    rw [hcard, Sym.count_coe_ofFn]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i ↦ h' i = OnePoint.infty)
    simpa [Finset.card_fin] using hsum
  apply Sym.ext
  ext x
  induction x using OnePoint.rec with
  | infty =>
    have hf := hfin f
    have hg := hfin g
    rw [h] at hf
    omega
  | coe z =>
    rw [Sym.count_coe_ofFn, Sym.count_coe_ofFn, ← count_roots_symProdPoly,
      ← count_roots_symProdPoly, h]

private lemma coeff_prod_linear_eq {n : ℕ} (ab : Fin n → ℂ × ℂ) (j : ℕ) :
    (∏ i : Fin n, (C (ab i).1 * X + C (ab i).2)).coeff j =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        if j = s.card then (∏ i ∈ s, (ab i).1) * (∏ i ∈ Finset.univ \ s, (ab i).2) else 0 := by
  have hprod : ∏ i : Fin n, (C (ab i).1 * X + C (ab i).2) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        C ((∏ i ∈ s, (ab i).1) * (∏ i ∈ Finset.univ \ s, (ab i).2)) * X ^ s.card := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, map_mul]
    ring
  rw [hprod, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]

private lemma continuous_sum_finset {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CommMonoid β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert x s hxs ih =>
    simp_rw [Finset.prod_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_polyCoeffVec_prod_linear (n : ℕ) :
    Continuous (fun ab : Fin n → ℂ × ℂ ↦
      polyCoeffVec n (∏ i : Fin n, (C (ab i).1 * X + C (ab i).2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
  simp_rw [coeff_prod_linear_eq]
  refine continuous_sum_finset _ _ fun s _ ↦ ?_
  by_cases hj : (j : ℕ) = s.card
  · simp only [hj, ite_true]
    exact (continuous_prod_finset _ _ fun i _ ↦
        continuous_fst.comp (continuous_apply i)).mul
      (continuous_prod_finset _ _ fun i _ ↦ continuous_snd.comp (continuous_apply i))
  · simp only [hj, ite_false]
    exact continuous_const

private noncomputable def symProdRawToProj (n : ℕ) (f : Fin n → OnePoint ℂ) :
    Projectivization ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
  Projectivization.mk ℂ (polyCoeffVec n (∏ i : Fin n, cp1PolyFactor (f i)))
    (polyCoeffVec_ne_zero (symProdPoly_ne_zero f) (symProdPoly_natDegree_le f))

private lemma continuous_symProdRawToProj (n : ℕ) : Continuous (symProdRawToProj n) := by
  classical
  refine continuous_iff_continuousAt.mpr fun f₀ ↦ ?_
  let chartSet (i : Fin n) : Set (OnePoint ℂ) :=
    if f₀ i = OnePoint.infty then {((0 : ℂ) : OnePoint ℂ)}ᶜ else {OnePoint.infty}ᶜ
  let locPair (i : Fin n) (x : OnePoint ℂ) : ℂ × ℂ :=
    if f₀ i = OnePoint.infty then (OnePoint.invChart x, -1) else (1, -OnePoint.affineChart x)
  have hopen (i : Fin n) : IsOpen (chartSet i) := by
    dsimp only [chartSet]; split_ifs <;> exact isClosed_singleton.isOpen_compl
  have hmem (i : Fin n) : f₀ i ∈ chartSet i := by
    dsimp only [chartSet]; split_ifs with hi
    · simp [hi]
    · simp [hi]
  have hcont_pair (i : Fin n) : ContinuousAt (locPair i) (f₀ i) := by
    dsimp only [locPair]; split_ifs with hi
    · exact (OnePoint.invChart.continuousAt (by rw [hi, OnePoint.invChart_source]; simp)).prodMk
        continuousAt_const
    · exact continuousAt_const.prodMk
        (OnePoint.affineChart.continuousAt (by rw [OnePoint.affineChart_source]; exact hi)).neg
  let U : Set (Fin n → OnePoint ℂ) := Set.pi Set.univ chartSet
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ hopen i
  have hf₀_U : f₀ ∈ U := fun i _ ↦ hmem i
  let locVec (f : Fin n → OnePoint ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
    polyCoeffVec n (∏ i : Fin n, (C (locPair i (f i)).1 * X + C (locPair i (f i)).2))
  have hU_eq : ∀ f ∈ U, ∃ c : ℂ, c ≠ 0 ∧
      ∏ i : Fin n, (C (locPair i (f i)).1 * X + C (locPair i (f i)).2) =
        C c * ∏ i : Fin n, cp1PolyFactor (f i) := fun f hf ↦ by
    have hfactor : ∀ i : Fin n, ∃ c : ℂ, c ≠ 0 ∧
        C (locPair i (f i)).1 * X + C (locPair i (f i)).2 = C c * cp1PolyFactor (f i) := fun i ↦ by
      have hfi : f i ∈ chartSet i := hf i (Set.mem_univ i)
      dsimp only [locPair, chartSet] at hfi ⊢
      split_ifs with h0
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h0 h')] at hfi
        cases hfx : f i using OnePoint.rec with
        | infty => exact ⟨-1, by norm_num, by simp [cp1PolyFactor, OnePoint.invChart_infty]⟩
        | coe z =>
          have hz : z ≠ 0 := fun hz0 ↦ hfi (by rw [hfx, hz0]; rfl)
          refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩
          simp only [cp1PolyFactor, OnePoint.elim_some, OnePoint.invChart_coe]
          rw [map_neg, map_one, mul_sub, ← map_mul, inv_mul_cancel₀ hz, map_one, sub_eq_add_neg]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h0)] at hfi
        cases hfx : f i using OnePoint.rec with
        | infty => exact absurd hfx hfi
        | coe z =>
          refine ⟨1, one_ne_zero, ?_⟩
          simp [cp1PolyFactor, OnePoint.affineChart_coe, sub_eq_add_neg]
    choose c hc_ne hc_eq using hfactor
    refine ⟨∏ i : Fin n, c i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hc_ne i), ?_⟩
    simp_rw [hc_eq, Finset.prod_mul_distrib, map_prod]
  have hloc_nz : ∀ f ∈ U, locVec f ≠ 0 := fun f hf ↦ by
    obtain ⟨c, hc_ne, hprod_eq⟩ := hU_eq f hf
    have hne : ∏ i : Fin n, (C (locPair i (f i)).1 * X + C (locPair i (f i)).2) ≠ 0 := by
      rw [hprod_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) (symProdPoly_ne_zero f)
    have hdeg :
        (∏ i : Fin n, (C (locPair i (f i)).1 * X + C (locPair i (f i)).2)).natDegree ≤ n := by
      rw [hprod_eq]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (symProdPoly_natDegree_le f)
    exact polyCoeffVec_ne_zero hne hdeg
  have hcont_at : ContinuousAt locVec f₀ :=
    (continuous_polyCoeffVec_prod_linear n).continuousAt.comp
      (continuousAt_pi.mpr fun i ↦ ContinuousAt.comp (g := locPair i)
        (f := fun f : Fin n → OnePoint ℂ ↦ f i) (hcont_pair i) (continuousAt_apply i f₀))
  let Uset : Set (EuclideanSpace ℂ (Fin (n + 1))) := {v | v ≠ 0}
  let F : (Fin n → OnePoint ℂ) → {v : EuclideanSpace ℂ (Fin (n + 1)) // v ∈ Uset} := fun f ↦
    if hf : f ∈ U then ⟨locVec f, hloc_nz f hf⟩ else ⟨locVec f₀, hloc_nz f₀ hf₀_U⟩
  have hF_ev : (fun f ↦ (F f).1) =ᶠ[𝓝 f₀] locVec :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hf₀_U) fun f hf ↦ by simp [F, hf]
  have hF_cont : ContinuousAt F f₀ :=
    (Topology.IsInducing.subtypeVal (t := Uset)).continuousAt_iff (f := F) |>.mpr
      (hcont_at.congr hF_ev.symm)
  have hmk_cont : ContinuousAt (fun f ↦ Projectivization.mk' ℂ (F f)) f₀ :=
    Projectivization.continuous_mk'.continuousAt.comp hF_cont
  have hev : (fun f ↦ Projectivization.mk' ℂ (F f)) =ᶠ[𝓝 f₀] symProdRawToProj n := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hf₀_U) fun f hf ↦ ?_
    obtain ⟨c, hc_ne, hprod_eq⟩ := hU_eq f hf
    have hF_val : (F f).1 = locVec f := by simp [F, hf]
    rw [Projectivization.mk'_eq_mk]
    change Projectivization.mk ℂ (F f).1 (F f).2 = symProdRawToProj n f
    simp_rw [hF_val]
    rw [symProdRawToProj, Projectivization.mk_eq_mk_iff']
    refine ⟨Units.mk0 c hc_ne, ?_⟩
    change c • polyCoeffVec n (∏ i : Fin n, cp1PolyFactor (f i)) = locVec f
    rw [← map_smul, smul_eq_C_mul]
    simp only [locVec, hprod_eq]
  exact hmk_cont.congr hev

private lemma symProdRawToProj_comp_perm (n : ℕ) (f : Fin n → OnePoint ℂ)
    (σ : Equiv.Perm (Fin n)) :
    symProdRawToProj n (f ∘ σ) = symProdRawToProj n f := by
  simp only [symProdRawToProj]
  congr 2
  exact Equiv.prod_comp σ fun i ↦ cp1PolyFactor (f i)

private noncomputable def symProdToProjFun (n : ℕ) :
    Sym (OnePoint ℂ) n → Projectivization ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
  Sym.liftOfFn (symProdRawToProj n) (symProdRawToProj_comp_perm n)

private lemma continuous_symProdToProjFun (n : ℕ) : Continuous (symProdToProjFun n) :=
  Sym.continuous_liftOfFn (symProdRawToProj_comp_perm n) (continuous_symProdRawToProj n)

private lemma bijective_symProdToProjFun (n : ℕ) : Function.Bijective (symProdToProjFun n) := by
  constructor
  · intro q₁ q₂ hq
    obtain ⟨f, rfl⟩ := Sym.ofFn_surjective q₁
    obtain ⟨g, rfl⟩ := Sym.ofFn_surjective q₂
    rw [symProdToProjFun, Sym.liftOfFn_ofFn, Sym.liftOfFn_ofFn] at hq
    rw [symProdRawToProj, symProdRawToProj, Projectivization.mk_eq_mk_iff'] at hq
    obtain ⟨c, hc⟩ := hq
    change (c : ℂ) • polyCoeffVec n (∏ i : Fin n, cp1PolyFactor (g i)) =
      polyCoeffVec n (∏ i : Fin n, cp1PolyFactor (f i)) at hc
    rw [← map_smul, smul_eq_C_mul] at hc
    have hP_deg : (C (c : ℂ) * ∏ i : Fin n, cp1PolyFactor (g i)).natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans (symProdPoly_natDegree_le g)
    have hpoly : C (c : ℂ) * ∏ i : Fin n, cp1PolyFactor (g i) =
        ∏ i : Fin n, cp1PolyFactor (f i) :=
      eq_of_polyCoeffVec_eq hP_deg (symProdPoly_natDegree_le f) hc
    have hlc := congrArg Polynomial.leadingCoeff hpoly
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      (symProdPoly_monic g).leadingCoeff, mul_one,
      (symProdPoly_monic f).leadingCoeff] at hlc
    rw [hlc, map_one, one_mul] at hpoly
    exact (ofFn_eq_of_symProdPoly_eq hpoly).symm
  · intro y
    induction y using Projectivization.ind with
    | h v hv =>
      let p : ℂ[X] := ∑ i : Fin (n + 1), C (v i) * X ^ (i : ℕ)
      have hp_deg : p.natDegree ≤ n := by
        refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        refine (Polynomial.natDegree_C_mul_X_pow_le (v i) (i : ℕ)).trans ?_
        exact Nat.lt_succ_iff.mp i.isLt
      have hp_vec : polyCoeffVec n p = v := by
        ext i
        simp only [polyCoeffVec, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, p,
          Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact (Finset.sum_eq_single i (fun j _ hji ↦ by
          simp [Fin.val_inj.ne.mpr hji.symm]) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans
          (by simp)
      have hp_ne : p ≠ 0 := fun h0 ↦ hv (by rw [← hp_vec, h0, map_zero])
      have hcard_le : p.roots.card ≤ n := (Polynomial.card_roots' p).trans hp_deg
      let l : List ℂ := p.roots.toList
      have hl_len : l.length ≤ n := by simpa [l] using hcard_le
      let f : Fin n → OnePoint ℂ := fun i ↦
        if hi : (i : ℕ) < l.length then ((l[(i : ℕ)]'hi : ℂ) : OnePoint ℂ) else OnePoint.infty
      have hprod_fin : ∏ i : Fin n, cp1PolyFactor (f i) =
          (p.roots.map fun r : ℂ ↦ X - C r).prod := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin n ↦ (i : ℕ) < l.length)]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬(i : ℕ) < l.length),
            cp1PolyFactor (f i) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hnot := (Finset.mem_filter.mp hi).2
            simp [f, hnot, cp1PolyFactor]
        rw [h1, mul_one]
        have hbij : Finset.prod (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < l.length))
            (fun i ↦ cp1PolyFactor (f i)) =
            ∏ i : Fin l.length, (X - C l[i.1]) := by
          by_cases hl0 : l.length = 0
          · have he : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < l.length) = ∅ := by
              ext i; simp [hl0]
            rw [he, Finset.prod_empty]
            have : IsEmpty (Fin l.length) := ⟨fun j ↦ absurd j.2 (by omega)⟩
            exact (Finset.prod_eq_one fun j _ ↦ isEmptyElim j).symm
          · refine Finset.prod_nbij'
              (fun i ↦ ⟨i.1 % l.length, Nat.mod_lt _ (Nat.pos_of_ne_zero hl0)⟩)
              (fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hl_len⟩) ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
            · intro i hi
              have hlt := (Finset.mem_filter.mp hi).2
              ext; exact Nat.mod_eq_of_lt hlt
            · intro j _; ext; exact Nat.mod_eq_of_lt j.2
            · intro i hi
              have hlt := (Finset.mem_filter.mp hi).2
              have hfi : f i = ((l[(i : ℕ)]'hlt : ℂ) : OnePoint ℂ) := by
                dsimp only [f]; split_ifs; rfl
              rw [hfi]
              simp only [cp1PolyFactor, OnePoint.elim_some]
              have hidx : l[(i : ℕ)]'hlt = l[(i : ℕ) % l.length]'(Nat.mod_lt _
                  (Nat.pos_of_ne_zero hl0)) := by
                congr 1; exact (Nat.mod_eq_of_lt hlt).symm
              rw [hidx]
        have hlist : (List.finRange l.length).map (fun i : Fin l.length ↦ X - C l[i.1]) =
            l.map (fun r : ℂ ↦ X - C r) := by
          have hfn : List.map (fun r : ℂ ↦ X - C r) (List.ofFn fun i : Fin l.length ↦ l[i.1]) =
              List.ofFn (fun i : Fin l.length ↦ X - C l[i.1]) :=
            List.map_ofFn
          rw [List.ofFn_getElem] at hfn
          rw [hfn, List.ofFn_eq_map]
        have hprod1 : ∏ i : Fin l.length, (X - C l[i.1]) =
            ((List.finRange l.length).map (fun i : Fin l.length ↦ X - C l[i.1])).prod := by
          rw [Fin.prod_univ_def]
        have hprod2 : (l.map (fun r : ℂ ↦ X - C r)).prod =
            (p.roots.map fun r : ℂ ↦ X - C r).prod := by
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
        exact hbij.trans (hprod1.trans ((congrArg List.prod hlist).trans hprod2))
      have hsplit : p = C p.leadingCoeff * (p.roots.map fun r : ℂ ↦ X - C r).prod :=
        (IsAlgClosed.splits p).eq_prod_roots
      refine ⟨Sym.ofFn f, ?_⟩
      rw [symProdToProjFun, Sym.liftOfFn_ofFn]
      rw [symProdRawToProj, Projectivization.mk_eq_mk_iff']
      have hlc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      refine ⟨(Units.mk0 p.leadingCoeff hlc_ne)⁻¹, ?_⟩
      change (p.leadingCoeff)⁻¹ • v = polyCoeffVec n (∏ i : Fin n, cp1PolyFactor (f i))
      rw [← hp_vec, ← map_smul, smul_eq_C_mul, hprod_fin]
      congr 1
      calc C p.leadingCoeff⁻¹ * p
          = C p.leadingCoeff⁻¹ * (C p.leadingCoeff * (p.roots.map fun r : ℂ ↦ X - C r).prod) := by
              rw [← hsplit]
        _ = (C p.leadingCoeff⁻¹ * C p.leadingCoeff) * (p.roots.map fun r : ℂ ↦ X - C r).prod := by
              ring
        _ = (p.roots.map fun r : ℂ ↦ X - C r).prod := by
              rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul]

/-- Homeomorphism between the symmetric product `SP^n(ℂP¹) = Sym (OnePoint ℂ) n` and `ℂP^n`
(`main.tex:693`). -/
noncomputable def symProdCP1HomeomorphCPN (n : ℕ) :
    Sym (OnePoint ℂ) n ≃ₜ TauCeti.ComplexProjectiveSpace n :=
  let eqv : Sym (OnePoint ℂ) n ≃ Projectivization ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
    Equiv.ofBijective (symProdToProjFun n) (bijective_symProdToProjFun n)
  let hcont : Continuous eqv := continuous_symProdToProjFun n
  (hcont.homeoOfEquivCompactToT2).trans (Projectivization.homeomorphComplexProjectiveSpace n)

/-- Homeomorphism between the permutation-orbit quotient `(OnePoint ℂ)^n / S_n` and `ℂP^n`
(`main.tex:693`), factoring through `Sym.quotientPermHomeomorph`. -/
noncomputable def symProdQuotientPermHomeomorphCPN (n : ℕ) :
    Quotient (Sym.permSetoid n (OnePoint ℂ)) ≃ₜ TauCeti.ComplexProjectiveSpace n :=
  Sym.quotientPermHomeomorph.trans (symProdCP1HomeomorphCPN n)

/-! ### 4. Symplectic / Kähler form `∑_{j=0}^n dz_j ∧ d\bar{z}_j` invariance (`main.tex:694`) -/

private noncomputable def flatKahlerBilin (n : ℕ) :
    (Fin (n + 1) → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) →L[ℝ] ℝ :=
  ∑ j : Fin (n + 1),
    let pj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) j
    let b : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
      (2 : ℝ) • (Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM)
    b.bilinearComp pj pj

private lemma flatKahlerBilin_apply (n : ℕ) (u v : Fin (n + 1) → ℂ) :
    flatKahlerBilin n u v = 2 * ∑ j : Fin (n + 1), (conj (u j) * v j).im := by
  simp only [flatKahlerBilin, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.proj_apply, smul_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma flatKahlerBilin_self (n : ℕ) (u : Fin (n + 1) → ℂ) :
    flatKahlerBilin n u u = 0 := by
  rw [flatKahlerBilin_apply]
  have h0 : ∑ j : Fin (n + 1), (conj (u j) * u j).im = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [h0, mul_zero]

private noncomputable def flatKahlerBilinForm (n : ℕ) :
    LinearMap.BilinForm ℝ (Fin (n + 1) → ℂ) :=
  (ContinuousLinearMap.coeLM ℝ).comp (flatKahlerBilin n).toLinearMap

private noncomputable def flatKahlerSymplecticForm (n : ℕ) :
    TauCeti.SymplecticForm (Fin (n + 1) → ℂ) where
  toBilinForm := flatKahlerBilinForm n
  isAlt := flatKahlerBilin_self n
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := flatKahlerBilinForm n)
      (flatKahlerBilin_self n)).nondegenerate_iff_separatingLeft.mpr fun u hu ↦ ?_
    have hself : flatKahlerBilin n u (Complex.I • u) = 0 := hu (Complex.I • u)
    rw [flatKahlerBilin_apply] at hself
    have him : ∑ j : Fin (n + 1), (conj (u j) * (Complex.I * u j)).im =
        ∑ j : Fin (n + 1), ‖u j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show conj (u j) * (Complex.I * u j) = Complex.I * (conj (u j) * u j) by ring,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.I_mul_im, Complex.ofReal_re]
    change 2 * ∑ j : Fin (n + 1), (conj (u j) * (Complex.I * u j)).im = 0 at hself
    rw [him] at hself
    have hsum : ∑ j : Fin (n + 1), ‖u j‖ ^ 2 = 0 := by linarith
    ext j
    have hj : ‖u j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖u i‖).mp hsum j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- Canonical flat Kähler symplectic two-form
`(i / 2) ∑_{j=0}^n dz_j ∧ d\bar{z}_j = ∑_{j=0}^n dx_j ∧ dy_j` (scaled by `2` so `(u, v) ↦
2 ∑ Im(conj(u_j) v_j)`) on `ℂ^{n+1}` (`main.tex:694`). -/
noncomputable def flatKahlerForm (n : ℕ) :
    SmoothTwoForm 𝓘(ℝ, Fin (n + 1) → ℂ) (Fin (n + 1) → ℂ) :=
  (flatKahlerSymplecticForm n).constSmooth

theorem eval₂_flatKahlerForm (n : ℕ) (z : Fin (n + 1) → ℂ)
    (u v : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) z) :
    SmoothBundleForm.eval₂ (flatKahlerForm n) z u v =
      2 * ∑ j : Fin (n + 1),
        (conj (NormedSpace.fromTangentSpace z u j) * NormedSpace.fromTangentSpace z v j).im := by
  rw [flatKahlerForm, TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply]
  change flatKahlerBilin n (NormedSpace.fromTangentSpace z u)
    (NormedSpace.fromTangentSpace z v) = _
  exact flatKahlerBilin_apply n _ _

/-- `flatKahlerForm n` is closed and nondegenerate (symplectic) on `ℂ^{n+1}`. -/
theorem isSymplectic_flatKahlerForm (n : ℕ) : (flatKahlerForm n).IsSymplectic :=
  TauCeti.SymplecticForm.isSymplectic_constSmooth (flatKahlerSymplecticForm n)

/-- Unitary transformations `U ∈ U(n + 1)` preserve `flatKahlerForm n` (`main.tex:694`). -/
theorem mpullback_unitary_flatKahlerForm (n : ℕ) (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    let L : (Fin (n + 1) → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
      (Matrix.UnitaryGroup.toLinearEquiv U).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
    SmoothForm.mpullback L L.contDiff.contMDiff (flatKahlerForm n) = flatKahlerForm n := by
  intro L
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_flatKahlerForm, eval₂_flatKahlerForm]
  have hdf (w : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) z) :
      NormedSpace.fromTangentSpace (L z)
          (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) L z w) =
        L (NormedSpace.fromTangentSpace z w) := by
    rw [mfderiv_eq_fderiv, L.fderiv]; rfl
  rw [hdf u, hdf v]
  congr 1
  have hsum : ∑ j : Fin (n + 1),
      conj (L (NormedSpace.fromTangentSpace z u) j) *
        L (NormedSpace.fromTangentSpace z v) j =
      ∑ j : Fin (n + 1),
        conj (NormedSpace.fromTangentSpace z u j) * NormedSpace.fromTangentSpace z v j := by
    have hL (w : Fin (n + 1) → ℂ) : L w = (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ w :=
      Matrix.UnitaryGroup.toLinearEquiv_apply U w
    rw [hL, hL]
    change star ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ NormedSpace.fromTangentSpace z u) ⬝ᵥ
        ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ NormedSpace.fromTangentSpace z v) =
      star (NormedSpace.fromTangentSpace z u) ⬝ᵥ NormedSpace.fromTangentSpace z v
    have hU : (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ *
        (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 :=
      Unitary.star_mul_self_of_mem U.2
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  simpa only [Complex.im_sum] using congrArg Complex.im hsum

/-- Coordinate permutations `σ ∈ S_{n+1}` preserve `flatKahlerForm n` (`main.tex:694`). -/
theorem mpullback_perm_flatKahlerForm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    let P : (Fin (n + 1) → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
      (LinearEquiv.funCongrLeft ℂ ℂ σ).toLinearMap.toContinuousLinearMap.restrictScalars ℝ
    SmoothForm.mpullback P P.contDiff.contMDiff (flatKahlerForm n) = flatKahlerForm n := by
  intro P
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_flatKahlerForm, eval₂_flatKahlerForm]
  have hdf (w : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) z) :
      NormedSpace.fromTangentSpace (P z)
          (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) P z w) =
        P (NormedSpace.fromTangentSpace z w) := by
    rw [mfderiv_eq_fderiv, P.fderiv]; rfl
  rw [hdf u, hdf v]
  congr 1
  exact Equiv.sum_comp σ fun j ↦
    (conj (NormedSpace.fromTangentSpace z u j) * NormedSpace.fromTangentSpace z v j).im

/-- Coordinatewise complex conjugation `z_j ↦ \bar{z}_j` reverses the sign of `flatKahlerForm n`
(noting `main.tex:694` writes "invariant under any change of `z_j` and `\bar{z}_j`": conjugation
exchanges `dz_j` and `d\bar{z}_j`, flipping orientation / sign just as on `ℂP¹`). -/
theorem mpullback_conj_flatKahlerForm (n : ℕ) :
    let C : (Fin (n + 1) → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) :=
      ContinuousLinearMap.pi fun j ↦
        Complex.conjCLE.toContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℂ) j)
    SmoothForm.mpullback C C.contDiff.contMDiff (flatKahlerForm n) = -(flatKahlerForm n) := by
  intro C
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  rw [SmoothForm.eval₂_mpullback, SmoothBundleForm.eval₂_neg, eval₂_flatKahlerForm,
    eval₂_flatKahlerForm]
  have hdf (w : TangentSpace 𝓘(ℝ, Fin (n + 1) → ℂ) z) :
      NormedSpace.fromTangentSpace (C z)
          (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) C z w) =
        C (NormedSpace.fromTangentSpace z w) := by
    rw [mfderiv_eq_fderiv, C.fderiv]; rfl
  rw [hdf u, hdf v]
  have hsum : ∑ j : Fin (n + 1),
      (conj (C (NormedSpace.fromTangentSpace z u) j) *
        C (NormedSpace.fromTangentSpace z v) j).im =
      -∑ j : Fin (n + 1),
        (conj (NormedSpace.fromTangentSpace z u j) * NormedSpace.fromTangentSpace z v j).im := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (conj (conj (NormedSpace.fromTangentSpace z u j)) *
        conj (NormedSpace.fromTangentSpace z v j)).im =
      -(conj (NormedSpace.fromTangentSpace z u j) * NormedSpace.fromTangentSpace z v j).im
    rw [← map_mul, Complex.conj_im]
  rw [hsum]; ring

/-- The canonical Fubini–Study Kähler form `TauCeti.fubiniStudyKahlerForm n` is symplectic
(closed and nondegenerate) on `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem isSymplectic_fubiniStudyKahlerForm (n : ℕ) :
    (TauCeti.fubiniStudyKahlerForm n).IsSymplectic :=
  (TauCeti.isKahler_fubiniStudyKahlerForm n).isSymplectic

/-- `TauCeti.fubiniStudyKahlerForm n` is everywhere nonzero on `ℙ ℂ (Fin (n + 1) → ℂ)` for
`n ≠ 0`. -/
theorem fubiniStudyKahlerForm_apply_ne_zero (n : ℕ) [NeZero n]
    (x : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (TauCeti.fubiniStudyKahlerForm n).1 x ≠ 0 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ))
  let v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x := Pi.single (0 : Fin n) (1 : ℂ)
  have hv : v ≠ 0 := fun h ↦ by
    have h' : (Pi.single (0 : Fin n) (1 : ℂ) : Fin n → ℂ) = 0 := h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h' 0)
  have hpos : 0 < (TauCeti.fubiniStudyKahlerForm n).eval₂ x v (J x v) :=
    SmoothTwoForm.tames_iff.mp (TauCeti.isKahler_fubiniStudyKahlerForm n).tames x v hv
  intro h0
  have hev : (TauCeti.fubiniStudyKahlerForm n).eval₂ x v (J x v) = 0 := by
    rw [SmoothBundleForm.eval₂_apply, h0]; rfl
  linarith

/-- Projective `U(n + 1)`-invariance and `S_{n + 1}` coordinate-permutation invariance of the
canonical Fubini–Study Kähler symplectic form on `ℙ ℂ (Fin (n + 1) → ℂ)` (`main.tex:694`). -/
theorem mpullback_unitary_and_perm_fubiniStudyKahlerForm (n : ℕ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    SmoothForm.mpullback (TauCeti.unitaryBiholomorph n U)
        ((TauCeti.unitaryBiholomorph n U).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (TauCeti.fubiniStudyKahlerForm n) = TauCeti.fubiniStudyKahlerForm n ∧
      SmoothForm.mpullback (TauCeti.unitaryBiholomorph n (Matrix.permutationUnitary σ))
        ((TauCeti.unitaryBiholomorph n
          (Matrix.permutationUnitary σ)).isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (TauCeti.fubiniStudyKahlerForm n) = TauCeti.fubiniStudyKahlerForm n :=
  ⟨TauCeti.mpullback_unitaryBiholomorph_fubiniStudyKahlerForm n U,
    TauCeti.mpullback_unitaryBiholomorph_fubiniStudyKahlerForm n (Matrix.permutationUnitary σ)⟩

/-- The canonical Fubini–Study form `TauCeti.ComplexProjectiveSpace.fubiniStudyForm n` is
symplectic (closed and nondegenerate) on `TauCeti.ComplexProjectiveSpace n`. -/
theorem isSymplectic_complexProjectiveSpace_fubiniStudyForm (n : ℕ) :
    (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n).IsSymplectic :=
  (TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyForm n).isSymplectic

/-- `TauCeti.ComplexProjectiveSpace.fubiniStudyForm n` is everywhere nonzero on
`TauCeti.ComplexProjectiveSpace n` for `n ≠ 0`. -/
theorem complexProjectiveSpace_fubiniStudyForm_apply_ne_zero (n : ℕ) [NeZero n]
    (x : TauCeti.ComplexProjectiveSpace n) :
    (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n).1 x ≠ 0 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
    (TauCeti.ComplexProjectiveSpace n)
  let v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x := Pi.single (0 : Fin n) (1 : ℂ)
  have hv : v ≠ 0 := fun h ↦ by
    have h' : (Pi.single (0 : Fin n) (1 : ℂ) : Fin n → ℂ) = 0 := h
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h' 0)
  have hpos : 0 < (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n).eval₂ x v (J x v) :=
    SmoothTwoForm.tames_iff.mp (TauCeti.ComplexProjectiveSpace.tames_fubiniStudyForm n) x v hv
  intro h0
  have hev : (TauCeti.ComplexProjectiveSpace.fubiniStudyForm n).eval₂ x v (J x v) = 0 := by
    rw [SmoothBundleForm.eval₂_apply, h0]; rfl
  linarith

private noncomputable def cpnProjectivizationHomeomorph (n : ℕ) :
    ℙ ℂ (Fin (n + 1) → ℂ) ≃ₜ TauCeti.ComplexProjectiveSpace n :=
  ((EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.mapProjectivization).trans
    (Projectivization.homeomorphComplexProjectiveSpace n)

private lemma cpnProjectivizationHomeomorph_affineChart_symm (n : ℕ) (k : Fin (n + 1))
    (z : Fin n → ℂ) :
    cpnProjectivizationHomeomorph n ((Projectivization.affineChart (K := ℂ) k).symm z) =
      (TauCeti.ComplexProjectiveSpace.affineChart k).symm z := by
  rw [cpnProjectivizationHomeomorph, Homeomorph.trans_apply,
    Projectivization.affineChart_symm_apply, ContinuousLinearEquiv.mapProjectivization_mk,
    Projectivization.homeomorphComplexProjectiveSpace_apply,
    TauCeti.ComplexProjectiveSpace.affineChart_symm_apply,
    TauCeti.ComplexProjectiveSpace.affineParam_def]
  congr 1
  apply Subtype.ext
  rw [TauCeti.ComplexProjectiveSpace.coe_affineUnitVector_apply]
  have hv : (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm
      (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) =
      TauCeti.ComplexProjectiveSpace.affineVector k z := by
    ext i
    refine k.succAboveCases ?_ ?_ i
    · simp [TauCeti.ComplexProjectiveSpace.affineVector_apply_self]
    · intro j; simp [TauCeti.ComplexProjectiveSpace.affineVector_apply_succAbove]
  change ((‖(EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm
      (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)‖ : ℝ) : ℂ)⁻¹ •
      (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z) =
    ‖TauCeti.ComplexProjectiveSpace.affineVector k z‖⁻¹ •
      TauCeti.ComplexProjectiveSpace.affineVector k z
  rw [hv, ← Complex.ofReal_inv]
  ext i
  simp [Complex.real_smul]

/-- Smooth biholomorphism `ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞ TauCeti.ComplexProjectiveSpace n`
identifying the algebraic projectivization model of `ℂPⁿ` with the sphere-quotient model. -/
noncomputable def cpnProjectivizationDiffeomorph (n : ℕ) :
    ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯
      TauCeti.ComplexProjectiveSpace n where
  toEquiv := (cpnProjectivizationHomeomorph n).toEquiv
  contMDiff_toFun := by
    intro p
    obtain ⟨k, hp⟩ := Projectivization.exists_mem_affineOpen p
    have hnhds := (Projectivization.isOpen_affineOpen k).mem_nhds hp
    refine (((TauCeti.ComplexProjectiveSpace.contMDiff_affineChart_symm k ∞).comp_contMDiffOn
      (Projectivization.contMDiffOn_affineChart (𝕜 := ℂ) k ∞)).congr fun y hy ↦ ?_).contMDiffAt
      hnhds
    have hy' : (Projectivization.affineChart (K := ℂ) k).symm
        (Projectivization.affineChart (K := ℂ) k y) = y :=
      (Projectivization.affineChart (K := ℂ) k).left_inv (by simpa using hy)
    simp only [Function.comp_apply]
    change cpnProjectivizationHomeomorph n y = _
    rw [← cpnProjectivizationHomeomorph_affineChart_symm n k, hy']
  contMDiff_invFun := by
    intro q
    obtain ⟨k, hq⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen q
    have hnhds := (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hq
    refine (((Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) k ∞).comp_contMDiffOn
      (TauCeti.ComplexProjectiveSpace.contMDiffOn_affineChart k ∞)).congr
      fun y hy ↦ ?_).contMDiffAt hnhds
    have hy' : (TauCeti.ComplexProjectiveSpace.affineChart k).symm
        (TauCeti.ComplexProjectiveSpace.affineChart k y) = y :=
      (TauCeti.ComplexProjectiveSpace.affineChart k).left_inv (by simpa using hy)
    have hsymm : (cpnProjectivizationHomeomorph n).symm
        ((TauCeti.ComplexProjectiveSpace.affineChart k).symm
          (TauCeti.ComplexProjectiveSpace.affineChart k y)) =
        (Projectivization.affineChart (K := ℂ) k).symm
          (TauCeti.ComplexProjectiveSpace.affineChart k y) := by
      rw [← cpnProjectivizationHomeomorph_affineChart_symm n k]
      exact (cpnProjectivizationHomeomorph n).symm_apply_apply _
    simp only [Function.comp_apply]
    change (cpnProjectivizationHomeomorph n).symm y = _
    rw [← hsymm, hy']

/-- Underlying map of `cpnProjectivizationDiffeomorph n` matches
`Projectivization.homeomorphComplexProjectiveSpace n` composed with `Projectivization.map` along
`(EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm`. -/
theorem cpnProjectivizationDiffeomorph_apply (n : ℕ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    cpnProjectivizationDiffeomorph n p =
      Projectivization.homeomorphComplexProjectiveSpace n
        (Projectivization.map (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.toLinearMap
          (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.injective p) := by
  change cpnProjectivizationHomeomorph n p = _
  rw [cpnProjectivizationHomeomorph, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_mapProjectivization]

/-- `cpnProjectivizationDiffeomorph n` is equivariant for the `U(n + 1)` actions on
`ℙ ℂ (Fin (n + 1) → ℂ)` and `TauCeti.ComplexProjectiveSpace n`. -/
theorem cpnProjectivizationDiffeomorph_unitaryBiholomorph (n : ℕ)
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    cpnProjectivizationDiffeomorph n (TauCeti.unitaryBiholomorph n U p) =
      U • cpnProjectivizationDiffeomorph n p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [TauCeti.unitaryBiholomorph_mk, cpnProjectivizationDiffeomorph_apply,
      cpnProjectivizationDiffeomorph_apply, Projectivization.map_mk, Projectivization.map_mk,
      Projectivization.homeomorphComplexProjectiveSpace_apply,
      Projectivization.homeomorphComplexProjectiveSpace_apply,
      TauCeti.ComplexProjectiveSpace.smul_mk]
    congr 1
    apply Subtype.ext
    let vE : EuclideanSpace ℂ (Fin (n + 1)) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm v
    let Uiso := Matrix.UnitaryGroup.toLinearIsometryEquiv U
    have hUv : Uiso vE =
        (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm
          ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) := by
      ext i; simp [Uiso, vE, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    have hnorm : ‖(EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm
        ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)‖ = ‖vE‖ := by
      rw [← hUv, Uiso.norm_map]
    rw [LinearIsometryEquiv.coe_smul_unitSphere]
    change ((‖(EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm
        ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v)‖ : ℝ) : ℂ)⁻¹ •
        (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm
          ((U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) =
      Uiso (((‖vE‖ : ℝ) : ℂ)⁻¹ • vE)
    rw [map_smul, hUv, hnorm]

/-- Pullback of `TauCeti.fubiniStudyKahlerForm 1` along `OnePoint.diffeomorphProjectivization ℂ ∞`
equals `(2 * Real.pi) • OnePoint.fubiniStudyForm`. -/
theorem mpullback_diffeomorphProjectivization_fubiniStudyKahlerForm_one :
    SmoothForm.mpullback (OnePoint.diffeomorphProjectivization ℂ ∞)
        (((OnePoint.diffeomorphProjectivization ℂ ∞).isLocalDiffeomorph.restrictScalars
          ℝ).contMDiff)
        (TauCeti.fubiniStudyKahlerForm 1) =
      (2 * Real.pi) • OnePoint.fubiniStudyForm := by
  let Φ := OnePoint.diffeomorphProjectivization ℂ ∞
  let hΦ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ Φ :=
    (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  let e₁ : ℂ →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℂ
  have hcomp : Φ ∘ ((↑) : ℂ → OnePoint ℂ) =
      (Projectivization.affineChart (K := ℂ) 1).symm ∘ e₁ := by
    funext z
    simp only [Function.comp_apply, Φ, OnePoint.coe_diffeomorphProjectivization]
    have hmem : OnePoint.equivProjectivization ℂ (z : OnePoint ℂ) ∈
        (Projectivization.affineChart (K := ℂ) 1).source := by
      rw [Projectivization.affineChart_source,
        OnePoint.equivProjectivization_mem_affineOpen_one_iff]
      exact OnePoint.coe_ne_infty z
    have hleft := (Projectivization.affineChart (K := ℂ) 1).left_inv hmem
    rw [← hleft, OnePoint.affineChart_one_equivProjectivization]
    congr 1
    ext i; simp [e₁, OnePoint.affineChart_coe]
  refine SmoothBundleForm.eq_of_forall_mem_dense OnePoint.denseRange_coe ?_
  rintro _ ⟨z, rfl⟩
  refine SmoothBundleForm.apply_eq_of_eval₂_eq fun u v ↦ ?_
  let uC : ℂ := u
  let vC : ℂ := v
  let u₀ : TangentSpace 𝓘(ℝ, ℂ) z := uC
  let v₀ : TangentSpace 𝓘(ℝ, ℂ) z := vC
  have hι : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) :=
    contMDiff_onePoint_coe_real.of_le le_top
  have hcoe_mfderiv (w : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z (w : TangentSpace 𝓘(ℝ, ℂ) z) =
        (w : TangentSpace 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) := by
    have hchart : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ((↑) : ℂ → OnePoint ℂ) = id := by
      funext t; simp [writtenInExtChartAt, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z :=
      hι.mdifferentiableAt (by simp)
    rw [mfderiv]
    split_ifs
    rw [hchart, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, fderiv_id]; rfl
  have hLHS :
      (SmoothForm.mpullback Φ hΦ (TauCeti.fubiniStudyKahlerForm 1)).eval₂ (z : OnePoint ℂ) u v =
        (SmoothForm.mpullback ((Projectivization.affineChart (K := ℂ) 1).symm ∘ e₁)
          ((TauCeti.contMDiff_affineChart_symm_real 1 ∞).comp e₁.contDiff.contMDiff)
          (TauCeti.fubiniStudyKahlerForm 1)).eval₂ z u₀ v₀ := by
    have h1 :
        (SmoothForm.mpullback ((↑) : ℂ → OnePoint ℂ) hι
          (SmoothForm.mpullback Φ hΦ (TauCeti.fubiniStudyKahlerForm 1))).eval₂ z u₀ v₀ =
        (SmoothForm.mpullback Φ hΦ (TauCeti.fubiniStudyKahlerForm 1)).eval₂
          (z : OnePoint ℂ) u v := by
      rw [SmoothForm.eval₂_mpullback]
      exact congrArg₂ (SmoothBundleForm.eval₂ _ (z : OnePoint ℂ))
        (hcoe_mfderiv uC) (hcoe_mfderiv vC)
    rw [← h1, SmoothForm.mpullback_mpullback]
    have hcongr : SmoothForm.mpullback (Φ ∘ ((↑) : ℂ → OnePoint ℂ)) (hΦ.comp hι)
        (TauCeti.fubiniStudyKahlerForm 1) =
        SmoothForm.mpullback ((Projectivization.affineChart (K := ℂ) 1).symm ∘ e₁)
          ((TauCeti.contMDiff_affineChart_symm_real 1 ∞).comp e₁.contDiff.contMDiff)
          (TauCeti.fubiniStudyKahlerForm 1) := by
      ext x a; simp only [SmoothForm.coe_mpullback, hcomp]
    rw [hcongr]
  rw [hLHS, ← SmoothForm.mpullback_mpullback e₁ (Projectivization.affineChart (K := ℂ) 1).symm
      e₁.contDiff.contMDiff (TauCeti.contMDiff_affineChart_symm_real 1 ∞),
    SmoothForm.eval₂_mpullback, TauCeti.mpullback_affineChart_symm_fubiniStudyKahlerForm_eval₂]
  have he₁_deriv (w : TangentSpace 𝓘(ℝ, ℂ) z) :
      NormedSpace.fromTangentSpace (e₁ z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) e₁ z w) = e₁ (NormedSpace.fromTangentSpace z w) := by
    rw [mfderiv_eq_fderiv, e₁.fderiv]; rfl
  rw [he₁_deriv u₀, he₁_deriv v₀, SmoothForm.eval₂_smul]
  change _ = (2 * Real.pi) • SmoothBundleForm.eval₂ OnePoint.fubiniStudyForm (z : OnePoint ℂ) uC vC
  rw [OnePoint.eval₂_fubiniStudyForm_coe, OnePoint.fubiniStudyDensity_def, smul_eq_mul]
  rw [TauCeti.fsHerm_def, TauCeti.fsR2_def, TauCeti.fsHinner_def, TauCeti.fsHinner_def,
    TauCeti.fsHinner_def]
  simp only [Fin.sum_univ_one, e₁, ContinuousLinearMap.pi_apply, ContinuousLinearMap.id_apply]
  change -(2 * (uC * conj vC / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) -
        uC * conj z * (z * conj vC) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2)).im =
      2 * Real.pi * ((Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ * (conj uC * vC).im)
  have hden : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hdenC : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hsimp :
      2 * (uC * conj vC / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) -
        uC * conj z * (z * conj vC) / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) =
      (((2 / (1 + ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ)) * (uC * conj vC) := by
    have hzz : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    push_cast
    field_simp [hdenC]
    rw [hzz]; push_cast; ring
  rw [hsimp, Complex.im_ofReal_mul]
  have him : -(uC * conj vC).im = (conj uC * vC).im := by
    simp [Complex.mul_im]; ring
  rw [← mul_neg, him, ← mul_assoc]
  congr 1
  field_simp [Real.pi_ne_zero, hden.ne']

/-- Twice the pullback of `TauCeti.fubiniStudyKahlerForm 1` along
`OnePoint.diffeomorphProjectivization ℂ ∞` recovers the paper's `cp1SymplecticForm`. -/
theorem two_smul_mpullback_diffeomorphProjectivization_fubiniStudyKahlerForm_one :
    (2 : ℝ) • SmoothForm.mpullback (OnePoint.diffeomorphProjectivization ℂ ∞)
        (((OnePoint.diffeomorphProjectivization ℂ ∞).isLocalDiffeomorph.restrictScalars
          ℝ).contMDiff)
        (TauCeti.fubiniStudyKahlerForm 1) =
      cp1SymplecticForm := by
  rw [mpullback_diffeomorphProjectivization_fubiniStudyKahlerForm_one, smul_smul,
    cp1SymplecticForm_def]
  congr 1; ring

end Papers.arxiv_2504_16426
