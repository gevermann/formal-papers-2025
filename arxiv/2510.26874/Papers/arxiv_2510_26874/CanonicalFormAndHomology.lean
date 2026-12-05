module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2510_26874.TransverseFourierIntegrals
public import TauCeti.AlgebraicTopology.Singular.Twisted.Relative
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Canonical ε-Factorized Differential Equations and Rapid-Decay Homology

Formalizes Sections 7.1–7.2d (`Sections/Canonical_form.tex:1-507`) of `arXiv:2510.26874v1`:
Pfaffian gauge covariance and `V`-elimination (7.1), oriented real blow-up `X̃` and rapid-decay
homology `(X̃, Q)` (7.2a), branch-cut and hyperbolic Bessel period integrals with `L326` erratum
(7.2b), Block 1–2 period matrix, Wronskian `det = -1`, `P^{(ss)} P^{(u)}`, `L338` erratum, and
`ε`-form (7.2c), and Block 3 period matrix, commutation, and zero-curvature (7.2d). The closed
1-forms `dG₁`–`dG₄` (Section 7.2e) are formalized in `Papers.arxiv_2510_26874.CanonicalForm1Form`.
-/

namespace Papers.arxiv_2510_26874

open Filter Set MeasureTheory Matrix TauCeti unitInterval
open scoped Topology Real Matrix.Norms.Elementwise InnerProductSpace RealInnerProductSpace

public section

private lemma hasDerivAt_matrix_of {n m : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → Matrix (Fin n) (Fin m) E}
    {df : Matrix (Fin n) (Fin m) E} {x : 𝕜}
    (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (df i j) x) : HasDerivAt f df x :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr (h i)
private lemma d_add {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ f s + g s) (df + dg) t := hf.add hg
private lemma d_sub {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ f s - g s) (df - dg) t := hf.sub hg
private lemma d_neg {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ -f s) (-df) t := hf.neg
private lemma d_mul {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ f s * g s) (df * g t + f t * dg) t := hf.mul hg
private lemma d_sq {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f t * df) t := (hf.pow 2).congr_deriv (by ring)
private lemma d_cube {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f t ^ 2 * df) t := (hf.pow 3).congr_deriv (by ring)
private lemma d_div {f g : ℂ → ℂ} {df dg t : ℂ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t)
    (h0 : g t ≠ 0) : HasDerivAt (fun s ↦ f s / g s) ((df * g t - f t * dg) / g t ^ 2) t :=
  hf.div hg h0
private lemma d_inv {f : ℂ → ℂ} {df t : ℂ} (hf : HasDerivAt f df t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s ↦ (f s)⁻¹) (-df / f t ^ 2) t := (hf.inv h0).congr_deriv (by ring)

/-! ## Section 7.1: Gauge Covariance and Block `V`-Elimination -/
section GaugeAndVElim

/-- Pfaffian gauge-transformed connection `U⁻¹ * (Ω * U - dU)` (`eq:DEtransform`). -/
noncomputable def pfaffianGaugeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [CommRing E] (U dU Ω : Matrix ι ι E) : Matrix ι ι E := U⁻¹ * (Ω * U - dU)
theorem pfaffianGaugeMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [CommRing E]
    (U dU Ω : Matrix ι ι E) :
    pfaffianGaugeMatrix U dU Ω = U⁻¹ * (Ω * U - dU) := by unfold pfaffianGaugeMatrix; rfl
@[simp] theorem pfaffianGaugeMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [CommRing E] (U dU Ω : Matrix ι ι E) (i j : ι) :
    pfaffianGaugeMatrix U dU Ω i j = (U⁻¹ * (Ω * U - dU)) i j := by rw [pfaffianGaugeMatrix_def]
/-- **Pfaffian gauge covariance** (`eq:DEtransform`): if `J = U *ᵥ J'`, `U * U⁻¹ = 1`, and
`HasDerivAt J (Ω *ᵥ J) t`, then `HasDerivAt J' ((U⁻¹ * (Ω * U - dU)) *ᵥ J') t`. -/
theorem hasDerivAt_pfaffianGauge {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField E] [NormedAlgebra 𝕜 E] {U : 𝕜 → Matrix (Fin n) (Fin n) E}
    {J J' : 𝕜 → Fin n → E} {Ω : 𝕜 → Matrix (Fin n) (Fin n) E} {dU : Matrix (Fin n) (Fin n) E}
    {dJ' : Fin n → E} {t : 𝕜} (hEq : ∀ᶠ s in 𝓝 t, J s = U s *ᵥ J' s) (hInv : U t * (U t)⁻¹ = 1)
    (hJ : HasDerivAt J (Ω t *ᵥ J t) t) (hU : HasDerivAt U dU t) (hJ' : HasDerivAt J' dJ' t) :
    HasDerivAt J' (pfaffianGaugeMatrix (U t) dU (Ω t) *ᵥ J' t) t := by
  have hprod : HasDerivAt (fun s ↦ U s *ᵥ J' s) (dU *ᵥ J' t + U t *ᵥ dJ') t := by
    rw [hasDerivAt_pi]; intro i
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hasDerivAt_pi.mp
      (hasDerivAt_pi.mp hU i) j).mul (hasDerivAt_pi.mp hJ' j)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp only [Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib])
  have heq : dU *ᵥ J' t + U t *ᵥ dJ' = Ω t *ᵥ (U t *ᵥ J' t) :=
    hEq.self_of_nhds ▸ hprod.unique (hJ.congr_of_eventuallyEq (hEq.mono fun _ h ↦ h.symm))
  exact (show dJ' = pfaffianGaugeMatrix (U t) dU (Ω t) *ᵥ J' t by
    rw [← one_mulVec dJ', ← mul_eq_one_comm.mp hInv, ← mulVec_mulVec,
      show U t *ᵥ dJ' = (Ω t * U t - dU) *ᵥ J' t from by
        rw [sub_mulVec, ← mulVec_mulVec]; exact eq_sub_of_add_eq' heq,
      mulVec_mulVec, ← pfaffianGaugeMatrix_def]) ▸ hJ'
/-- Derivative form of Pfaffian gauge covariance for `U : ℝ → Matrix (Fin n) (Fin n) ℂ` and
`J' : ℝ → Fin n → ℂ`. -/
theorem deriv_pfaffianGauge {n : ℕ} {U : ℝ → Matrix (Fin n) (Fin n) ℂ} {J J' : ℝ → Fin n → ℂ}
    {Ω : ℝ → Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (hEq : ∀ᶠ s in 𝓝 t, J s = U s *ᵥ J' s)
    (hInv : U t * (U t)⁻¹ = 1) (hJ : deriv J t = Ω t *ᵥ J t) (hJ_diff : DifferentiableAt ℝ J t)
    (hU_diff : DifferentiableAt ℝ U t) (hJ'_diff : DifferentiableAt ℝ J' t) :
    deriv J' t = ((U t)⁻¹ * (Ω t * U t - deriv U t)) *ᵥ J' t :=
  (hasDerivAt_pfaffianGauge hEq hInv (hJ ▸ hJ_diff.hasDerivAt) hU_diff.hasDerivAt
    hJ'_diff.hasDerivAt).deriv
/-- Composition law for two consecutive Pfaffian gauge transformations `U₁` and `U₂`. -/
theorem pfaffianGaugeMatrix_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [CommRing E]
    {U₁ U₂ : Matrix ι ι E} (h₁ : IsUnit U₁.det) (h₂ : IsUnit U₂.det) (dU₁ dU₂ Ω : Matrix ι ι E) :
    pfaffianGaugeMatrix (U₁ * U₂) (dU₁ * U₂ + U₁ * dU₂) Ω =
      pfaffianGaugeMatrix U₂ dU₂ (pfaffianGaugeMatrix U₁ dU₁ Ω) := by
  have hinv : (U₁ * U₂)⁻¹ = U₂⁻¹ * U₁⁻¹ := inv_eq_left_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U₁⁻¹, nonsing_inv_mul _ h₁, Matrix.one_mul,
      nonsing_inv_mul _ h₂])
  rw [pfaffianGaugeMatrix_def, pfaffianGaugeMatrix_def, pfaffianGaugeMatrix_def, hinv]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U₁⁻¹ U₁ dU₂, nonsing_inv_mul _ h₁, Matrix.one_mul]; abel
/-- Maximal-cut `ε`-reduction (`Canonical_form.tex:141-149`): if `dP = Ω₀ * P`, rotating
`Ω₀ + ε • Ω₁` by `P` annihilates the `O(ε⁰)` part leaving `ε • (P⁻¹ * Ω₁ * P)`. -/
theorem pfaffianGaugeMatrix_maximalCut {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*}
    [CommRing E] (P Ω₀ Ω₁ : Matrix ι ι E) (ε : E) :
    pfaffianGaugeMatrix P (Ω₀ * P) (Ω₀ + ε • Ω₁) = ε • (P⁻¹ * Ω₁ * P) := by
  rw [pfaffianGaugeMatrix_def, Matrix.add_mul, add_sub_cancel_left, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]
/-- Secondary lower-triangular elimination matrix `V = [[I_m, 0], [G, I_k]]` (`eq:Vmatrix2`). -/
def vElimBlock {m k : ℕ} {R : Type*} [Ring R] (G : Matrix (Fin k) (Fin m) R) :
    Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R := fromBlocks 1 0 G 1
theorem vElimBlock_def {m k : ℕ} {R : Type*} [Ring R] (G : Matrix (Fin k) (Fin m) R) :
    vElimBlock G = fromBlocks 1 0 G 1 := by unfold vElimBlock; rfl
theorem vElimBlock_mul_neg {m k : ℕ} {R : Type*} [Ring R] (G : Matrix (Fin k) (Fin m) R) :
    vElimBlock G * vElimBlock (-G) = 1 := by
  rw [vElimBlock_def, vElimBlock_def, fromBlocks_multiply]; simp [← fromBlocks_one]
theorem vElimBlock_inv {m k : ℕ} {R : Type*} [CommRing R] (G : Matrix (Fin k) (Fin m) R) :
    (vElimBlock G)⁻¹ = vElimBlock (-G) := inv_eq_right_inv (vElimBlock_mul_neg G)
/-- `V`-elimination constraint (`eq:constraint`, `Canonical_form.tex:505`): for strictly
block-lower-triangular `Ω₀ = [[0, 0], [B, 0]]`, `V⁻¹ * (Ω₀ * V - dV) = 0 ↔ dG = B`. -/
theorem vElimBlock_constraint_iff {m k : ℕ} {R : Type*} [CommRing R]
    (G dG B : Matrix (Fin k) (Fin m) R) :
    pfaffianGaugeMatrix (vElimBlock G) (fromBlocks 0 0 dG 0) (fromBlocks 0 0 B 0) = 0 ↔ dG = B := by
  rw [pfaffianGaugeMatrix_def, vElimBlock_inv, vElimBlock_def, vElimBlock_def, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_one]
  rw [show (fromBlocks 0 0 B 0 - fromBlocks 0 0 dG 0 :
      Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) = fromBlocks 0 0 (B - dG) 0 by
    ext (i | i) (j | j) <;> simp, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add]
  rw [← fromBlocks_zero, fromBlocks_inj]; simp [sub_eq_zero, eq_comm]
/-- `ε`-factorization under `V`-elimination (`eq:constraint` RHS): if `dG = B`, then
`V⁻¹ * ((Ω₀ + ε • Ω₁') * V - dV) = ε • (V⁻¹ * Ω₁' * V)`. -/
theorem vElimBlock_eps_factorized {m k : ℕ} {R : Type*} [CommRing R]
    (G B : Matrix (Fin k) (Fin m) R) (ε : R) (Ω₁' : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R) :
    pfaffianGaugeMatrix (vElimBlock G) (fromBlocks 0 0 B 0) (fromBlocks 0 0 B 0 + ε • Ω₁') =
      ε • ((vElimBlock G)⁻¹ * Ω₁' * vElimBlock G) := by
  have h0 := (vElimBlock_constraint_iff G B B).mpr rfl; rw [pfaffianGaugeMatrix_def] at h0 ⊢
  rw [Matrix.add_mul, add_sub_right_comm, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, h0, zero_add]
/-- Concrete `6 × 6` `V`-matrix (`eq:Vmatrix2`, `L493-501`) indexed by `Fin 4 ⊕ Fin 2`. -/
def vElimMatrix {R : Type*} [Ring R] (g₁ g₂ g₃ g₄ : R) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) R := vElimBlock !![g₁, 0, g₂, 0; g₃, 0, g₄, 0]
/-- Componentwise constraint equivalence for `vElimMatrix`. -/
theorem vElimMatrix_constraint_iff {R : Type*} [CommRing R]
    (g₁ g₂ g₃ g₄ dg₁ dg₂ dg₃ dg₄ b₁ b₂ b₃ b₄ : R) :
    pfaffianGaugeMatrix (vElimMatrix g₁ g₂ g₃ g₄)
        (fromBlocks 0 0 !![dg₁, 0, dg₂, 0; dg₃, 0, dg₄, 0] 0)
        (fromBlocks 0 0 !![b₁, 0, b₂, 0; b₃, 0, b₄, 0] 0) = 0 ↔
      dg₁ = b₁ ∧ dg₂ = b₂ ∧ dg₃ = b₃ ∧ dg₄ = b₄ := by
  rw [vElimMatrix, vElimBlock_constraint_iff]
  exact ⟨fun h ↦ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 2,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 2⟩, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

end GaugeAndVElim

/-! ## Section 7.2a: Oriented Real Blow-Up `X̃` and Rapid-Decay Homology -/
section RapidDecayHomology
open CategoryTheory

/-- Oriented real blow-up `X̃` of `ℂℙ¹` (`OnePoint ℂ`) at `{±ŵ₂, ∞}` (`Canonical_form.tex:259`). -/
inductive OrientedBlowUpCP1 (wHat₂ : ℝ) : Type
  | interior (z : {z : ℂ // z ≠ (wHat₂ : ℂ) ∧ z ≠ -(wHat₂ : ℂ)}) : OrientedBlowUpCP1 wHat₂
  | posPt (θ : Circle) : OrientedBlowUpCP1 wHat₂
  | negPt (θ : Circle) : OrientedBlowUpCP1 wHat₂
  | inftyPt (φ : Circle) : OrientedBlowUpCP1 wHat₂
/-- Blow-down projection `X̃ → ℂℙ¹` (`OnePoint ℂ`). -/
def blowUpProj (wHat₂ : ℝ) : OrientedBlowUpCP1 wHat₂ → OnePoint ℂ
  | .interior z => (z.1 : OnePoint ℂ) | .posPt _ => ((wHat₂ : ℂ) : OnePoint ℂ)
  | .negPt _ => ((-(wHat₂ : ℂ) : ℂ) : OnePoint ℂ) | .inftyPt _ => OnePoint.infty
private noncomputable def dirAt (p z : ℂ) : ℂ :=
  ((1 + ‖z - p‖)⁻¹ : ℝ) • ((‖z - p‖⁻¹ : ℝ) • (z - p))
private noncomputable def dirAtInfty (z : ℂ) : ℂ := ((1 + ‖z‖)⁻¹ : ℝ) • starRingEnd ℂ z
private lemma dirAt_sub_posReal {p : ℂ} {r : ℝ} (hr : 0 < r) :
    dirAt p (p - (r : ℂ)) = -(((1 + r)⁻¹ : ℝ) : ℂ) := by
  simp only [dirAt, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, Complex.real_smul]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
private lemma dirAtInfty_neg_posReal {r : ℝ} (hr : 0 < r) :
    dirAtInfty (-(r : ℂ)) = -(((r / (1 + r) : ℝ) : ℂ)) := by
  simp only [dirAtInfty, map_neg, Complex.conj_ofReal, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, Complex.real_smul]; push_cast; ring
/-- Topological embedding of `OrientedBlowUpCP1 wHat₂` into `ℂℙ¹ × ℂ³`. -/
noncomputable def blowUpEmbed (wHat₂ : ℝ) : OrientedBlowUpCP1 wHat₂ → OnePoint ℂ × ℂ × ℂ × ℂ
  | .interior z => (↑z.1, dirAt (wHat₂ : ℂ) z.1, dirAt (-(wHat₂ : ℂ)) z.1, dirAtInfty z.1)
  | .posPt θ => (↑(wHat₂ : ℂ), (θ : ℂ), dirAt (-(wHat₂ : ℂ)) (wHat₂ : ℂ), dirAtInfty (wHat₂ : ℂ))
  | .negPt θ =>
      (↑(-(wHat₂ : ℂ)), dirAt (wHat₂ : ℂ) (-(wHat₂ : ℂ)), (θ : ℂ), dirAtInfty (-(wHat₂ : ℂ)))
  | .inftyPt φ => (OnePoint.infty, 0, 0, (φ : ℂ))
noncomputable instance instTopologicalSpaceOrientedBlowUpCP1 (wHat₂ : ℝ) :
    TopologicalSpace (OrientedBlowUpCP1 wHat₂) :=
  TopologicalSpace.induced (blowUpEmbed wHat₂) inferInstance
theorem blowUpEmbed_injective {wHat₂ : ℝ} (hw : wHat₂ ≠ 0) :
    Function.Injective (blowUpEmbed wHat₂) := by
  intro a b h; have h0 := congrArg Prod.fst h
  have hwC : (wHat₂ : ℂ) ≠ -(wHat₂ : ℂ) := fun heq ↦ hw (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp (by linear_combination heq : (2 : ℂ) * (wHat₂ : ℂ) = 0)).resolve_left
      two_ne_zero))
  rcases a with za | θa | θa | φa <;> rcases b with zb | θb | θb | φb <;>
    simp only [blowUpEmbed, OnePoint.coe_eq_coe] at h0
  all_goals first
    | exact absurd h0 (OnePoint.coe_ne_infty _) | exact absurd h0 (OnePoint.infty_ne_coe _)
    | exact absurd h0 hwC | exact absurd h0.symm hwC | exact congrArg _ (Subtype.ext h0)
    | exact absurd h0 za.2.1 | exact absurd h0 za.2.2
    | exact absurd h0.symm zb.2.1 | exact absurd h0.symm zb.2.2
    | exact congrArg _ (Circle.coe_injective (congrArg (fun p : _ × _ × _ × _ ↦ p.2.1) h))
    | exact congrArg _ (Circle.coe_injective (congrArg (fun p : _ × _ × _ × _ ↦ p.2.2.1) h))
    | exact congrArg _ (Circle.coe_injective (congrArg (fun p : _ × _ × _ × _ ↦ p.2.2.2) h))
theorem t2Space_orientedBlowUpCP1 {wHat₂ : ℝ} (hw : wHat₂ ≠ 0) :
    T2Space (OrientedBlowUpCP1 wHat₂) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, blowUpEmbed_injective hw⟩
theorem continuous_blowUpProj (wHat₂ : ℝ) : Continuous (blowUpProj wHat₂) := by
  rw [show blowUpProj wHat₂ = Prod.fst ∘ blowUpEmbed wHat₂ from by ext x; cases x <;> rfl]
  exact continuous_fst.comp continuous_induced_dom
/-- Admissible rapid-decay boundary subset `Q ⊂ X̃` (`eq:Q-explicit`,
`Canonical_form.tex:275-282`). -/
def decayBoundaryQ (wHat₂ : ℝ) : Set (OrientedBlowUpCP1 wHat₂) :=
  {p | match p with
    | .interior _ => False | .posPt _ => True | .negPt _ => True | .inftyPt φ => (φ : ℂ).re < 0}
@[simp] theorem mem_decayBoundaryQ_posPt (wHat₂ : ℝ) (θ : Circle) :
    OrientedBlowUpCP1.posPt θ ∈ decayBoundaryQ wHat₂ := trivial
@[simp] theorem mem_decayBoundaryQ_negPt (wHat₂ : ℝ) (θ : Circle) :
    OrientedBlowUpCP1.negPt θ ∈ decayBoundaryQ wHat₂ := trivial
@[simp] theorem mem_decayBoundaryQ_inftyPt_iff (wHat₂ : ℝ) (φ : Circle) :
    OrientedBlowUpCP1.inftyPt φ ∈ decayBoundaryQ wHat₂ ↔ (φ : ℂ).re < 0 := Iff.rfl
/-- Exact angular characterization of the decaying arc at `∞` (`Canonical_form.tex:277`):
for `φ ∈ (0, 2π)`, `inftyPt (Circle.exp φ) ∈ Q ↔ φ ∈ (π/2, 3π/2)`. -/
theorem mem_decayBoundaryQ_inftyPt_exp_iff (wHat₂ : ℝ) {φ : ℝ}
    (hφ : φ ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    OrientedBlowUpCP1.inftyPt (Circle.exp φ) ∈ decayBoundaryQ wHat₂ ↔
      φ ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2) := by
  rw [mem_decayBoundaryQ_inftyPt_iff, Circle.coe_exp, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  refine ⟨fun hc ↦ ⟨lt_of_not_ge fun h ↦ hc.not_ge
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], h⟩),
    lt_of_not_ge fun h ↦ hc.not_ge (by
      rw [← Real.cos_sub_two_pi φ]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hφ.2]⟩)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hcos : Real.cos φ = -Real.sin (φ - Real.pi / 2) := by
    simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using
      Real.cos_add (φ - Real.pi / 2) (Real.pi / 2)
  rw [hcos, neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
/-- Topological pair `(X̃, Q)` for rapid-decay homology `H_1^{rel}(X̃, Q) ≅ H_1^{rd}(X, u)`. -/
noncomputable abbrev orientedBlowUpPair (wHat₂ : ℝ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (OrientedBlowUpCP1 wHat₂)) (decayBoundaryQ wHat₂)
/-- Rapid-decay relative homology `H_k^{rel}(X̃, Q; L)` via `TopPair.twistedHomology`. -/
noncomputable abbrev rapidDecayHomology (R : Type*) [Ring R] (wHat₂ : ℝ)
    (L : LocalCoefficientSystem R (orientedBlowUpPair wHat₂).fst) (k : ℕ) : ModuleCat R :=
  (orientedBlowUpPair wHat₂).twistedHomology L k
private noncomputable def gamma2Real (wHat₂ t : ℝ) : ℝ := -(wHat₂ + (1 - t) / t)
private lemma gamma2_sub_pos {t : I} (h0 : (t : ℝ) ≠ 0) (h1 : (t : ℝ) ≠ 1) :
    0 < (1 - (t : ℝ)) / (t : ℝ) :=
  div_pos (sub_pos.mpr (lt_of_le_of_ne t.2.2 h1)) (lt_of_le_of_ne t.2.1 (Ne.symm h0))
private noncomputable def gamma2Fun {wHat₂ : ℝ} (hw : 0 < wHat₂) (t : I) :
    OrientedBlowUpCP1 wHat₂ :=
  if h0 : (t : ℝ) = 0 then .inftyPt (Circle.exp Real.pi)
  else if h1 : (t : ℝ) = 1 then .negPt (Circle.exp Real.pi)
  else .interior ⟨((gamma2Real wHat₂ t : ℝ) : ℂ), have := gamma2_sub_pos h0 h1
    ⟨fun h ↦ by have := Complex.ofReal_injective h; unfold gamma2Real at this; linarith [hw],
     fun h ↦ by have := Complex.ofReal_injective (h.trans (Complex.ofReal_neg _).symm)
                unfold gamma2Real at this; linarith⟩⟩
private lemma continuous_gamma2Fun {wHat₂ : ℝ} (hw : 0 < wHat₂) : Continuous (gamma2Fun hw) := by
  rw [continuous_induced_rng]
  have hcomp0 : Continuous (fun t : I ↦ (blowUpEmbed wHat₂ (gamma2Fun hw t)).1) := by
    rw [continuous_iff_continuousAt]; intro t; rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [ContinuousAt, show (blowUpEmbed wHat₂ (gamma2Fun hw t)).1 = OnePoint.infty by
        simp [gamma2Fun, ← ht0, blowUpEmbed], OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨_, hKc⟩; obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall 0
      filter_upwards [(continuous_subtype_val.tendsto t).eventually
        (Iio_mem_nhds (by rw [← ht0]; positivity : (t : ℝ) < (|R| + wHat₂ + 1)⁻¹))] with s hs
      by_cases hs0 : (s : ℝ) = 0; · simp [gamma2Fun, hs0, blowUpEmbed]
      have hs1 : (s : ℝ) ≠ 1 := by
        have := inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg R] : (1 : ℝ) < |R| + wHat₂ + 1)
        linarith
      have hgt := lt_inv_of_lt_inv₀ (lt_of_le_of_ne s.2.1 (Ne.symm hs0)) (by simpa using hs)
      refine Or.inl ⟨((gamma2Real wHat₂ s : ℝ) : ℂ), fun hm ↦ ?_,
        by simp [gamma2Fun, hs0, hs1, blowUpEmbed]⟩
      have hmem := hKR hm; rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hdiv : (1 - (s : ℝ)) / (s : ℝ) = ((s : ℝ))⁻¹ - 1 := by field_simp [hs0]
      rw [Complex.norm_real, Real.norm_eq_abs, gamma2Real, abs_neg,
        abs_of_pos (by have := gamma2_sub_pos hs0 hs1; linarith)] at hmem
      linarith [le_abs_self R]
    · refine (OnePoint.continuous_coe.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.comp (by unfold gamma2Real; fun_prop
          (disch := exact ht0.ne') : ContinuousAt (fun s : I ↦ gamma2Real wHat₂ s) t))).congr ?_
      filter_upwards [(continuous_subtype_val.tendsto t).eventually (Ioi_mem_nhds ht0)] with s hs
      by_cases hs1 : (s : ℝ) = 1
      · simp only [gamma2Fun, hs1, one_ne_zero, ↓reduceDIte, blowUpEmbed, Function.comp_apply,
          OnePoint.coe_eq_coe]; unfold gamma2Real; push_cast; ring
      · simp [gamma2Fun, hs.ne', hs1, blowUpEmbed]
  have hcomp123 : Continuous fun t : I ↦ (blowUpEmbed wHat₂ (gamma2Fun hw t)).2 := by
    have heq : (fun t : I ↦ (blowUpEmbed wHat₂ (gamma2Fun hw t)).2) = fun t : I ↦
        (-(((t : ℝ) / (2 * wHat₂ * (t : ℝ) + 1) : ℝ) : ℂ), -((t : ℝ) : ℂ), -((((wHat₂ * (t : ℝ)
          + (1 - (t : ℝ))) / ((1 + wHat₂) * (t : ℝ) + (1 - (t : ℝ))) : ℝ) : ℂ))) := by
      funext t; by_cases ht0 : (t : ℝ) = 0
      · simp [gamma2Fun, ht0, blowUpEmbed, Circle.coe_exp, Complex.exp_pi_mul_I]
      by_cases ht1 : (t : ℝ) = 1
      · simp only [gamma2Fun, ht1, ↓reduceDIte, blowUpEmbed, one_ne_zero, Circle.coe_exp,
          Complex.exp_pi_mul_I, Prod.mk.injEq]
        rw [dirAtInfty_neg_posReal hw,
          show -(wHat₂ : ℂ) = wHat₂ - ((2 * wHat₂ : ℝ) : ℂ) by push_cast; ring,
          dirAt_sub_posReal (by positivity)]
        refine ⟨by congr 2; ring, by simp, ?_⟩
        congr 2; field_simp [show 1 + wHat₂ ≠ 0 by linarith]; ring
      have hp := gamma2_sub_pos ht0 ht1
      have hne2 : (1 + wHat₂) * (t : ℝ) + (1 - (t : ℝ)) ≠ 0 := by
        have := t.2.1; have := t.2.2; nlinarith
      simp only [gamma2Fun, ht0, ht1, ↓reduceDIte, blowUpEmbed, Prod.mk.injEq]
      rw [show ((gamma2Real wHat₂ t : ℝ) : ℂ) = wHat₂ - (((2 * wHat₂ + (1 - (t : ℝ)) / (t : ℝ) :
          ℝ) : ℂ)) by unfold gamma2Real; push_cast; ring, dirAt_sub_posReal (by linarith),
        show wHat₂ - (((2 * wHat₂ + (1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ)) = (-(wHat₂ : ℂ)) -
          (((1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ) by push_cast; ring, dirAt_sub_posReal hp,
        show (-(wHat₂ : ℂ)) - (((1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ) =
          -((wHat₂ + (1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ) by push_cast; ring,
        dirAtInfty_neg_posReal (by linarith)]
      refine ⟨?_, ?_, ?_⟩ <;> congr 2
      · rw [show 1 + (2 * wHat₂ + (1 - (t : ℝ)) / (t : ℝ)) =
            (2 * wHat₂ * (t : ℝ) + 1) / (t : ℝ) by field_simp [ht0]; ring]
        field_simp [ht0, show 2 * wHat₂ * (t : ℝ) + 1 ≠ 0 by have := t.2.1; nlinarith]
      · field_simp [ht0, show 1 + (1 - (t : ℝ)) / (t : ℝ) ≠ 0 by positivity]; ring
      · field_simp [ht0, show 1 + (wHat₂ + (1 - (t : ℝ)) / (t : ℝ)) ≠ 0 by positivity, hne2]; ring
    rw [heq]; exact (Complex.continuous_ofReal.comp (continuous_subtype_val.div (by fun_prop)
      fun t ↦ by have := t.2.1; nlinarith)).neg.prodMk
      ((Complex.continuous_ofReal.comp continuous_subtype_val).neg.prodMk
        (Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun t : I ↦
          wHat₂ * (t : ℝ) + (1 - (t : ℝ))).div (by fun_prop) fun t ↦ by
          have := t.2.1; have := t.2.2; nlinarith)).neg)
  exact hcomp0.prodMk hcomp123
/-- Rapid-decay ray `γ₂` from `(∞, π)` (`-∞`) to `(-ŵ₂, π)` (`Canonical_form.tex:202, 295`). -/
noncomputable def gamma2Path {wHat₂ : ℝ} (hw : 0 < wHat₂) :
    Path (OrientedBlowUpCP1.inftyPt (Circle.exp Real.pi) : OrientedBlowUpCP1 wHat₂)
      (OrientedBlowUpCP1.negPt (Circle.exp Real.pi)) where
  toFun := gamma2Fun hw
  continuous_toFun := continuous_gamma2Fun hw
  source' := by simp [gamma2Fun]
  target' := by simp [gamma2Fun]
theorem gamma2Path_endpoints_mem_Q {wHat₂ : ℝ} (hw : 0 < wHat₂) :
    (gamma2Path hw 0 ∈ decayBoundaryQ wHat₂) ∧ (gamma2Path hw 1 ∈ decayBoundaryQ wHat₂) := by
  rw [Path.source, Path.target]; refine ⟨?_, mem_decayBoundaryQ_negPt wHat₂ _⟩
  rw [mem_decayBoundaryQ_inftyPt_iff, Circle.coe_exp, Complex.exp_pi_mul_I]; norm_num
/-- **Relative 1-cycle closedness of `γ₂`** (`Canonical_form.tex:288-303`): for every local
coefficient system `L` on `X̃`, the twisted boundary of `γ₂` vanishes modulo `Q` in
`(orientedBlowUpPair wHat₂).twistedChainComplex L`. -/
theorem gamma2_relative_cycle {R : Type*} [Ring R] {wHat₂ : ℝ} (hw : 0 < wHat₂)
    (L : LocalCoefficientSystem R (orientedBlowUpPair wHat₂).fst) :
    let P := orientedBlowUpPair wHat₂
    let simplex := TauCeti.TopCat.simplex₁ (gamma2Path hw).toContinuousMap
    LocalCoefficientSystem.ιTwistedChainComplex L 1 simplex ≫
      (L.twistedChainComplex).d 1 0 ≫ (P.twistedChainComplexπ L).f 0 = 0 := by
  intro P simplex
  have hface : ∀ i : Fin 2, LocalCoefficientSystem.ιTwistedChainComplex L 0
      ((TopCat.toSSet.obj P.fst).map (SimplexCategory.δ i).op simplex) ≫
        (P.twistedChainComplexπ L).f 0 = 0 := by
    intro i; apply TopPair.ιTwistedChainComplex_twistedChainComplexπ_f_of_range_subset
    rw [TopPair.range_ofSubset_map]; fin_cases i
    · change range (TauCeti.TopCat.simplexMap ((TopCat.toSSet.obj
          (TopCat.of (OrientedBlowUpCP1 wHat₂))).δ 0
          (TauCeti.TopCat.simplex₁ (gamma2Path hw).toContinuousMap))) ⊆ decayBoundaryQ wHat₂
      rw [TauCeti.TopCat.δ_zero_simplex₁]; rintro _ ⟨_, rfl⟩
      rw [TauCeti.TopCat.simplexMap_toSSetObj₀Equiv_symm_apply]
      exact (gamma2Path_endpoints_mem_Q hw).2
    · change range (TauCeti.TopCat.simplexMap ((TopCat.toSSet.obj
          (TopCat.of (OrientedBlowUpCP1 wHat₂))).δ 1
          (TauCeti.TopCat.simplex₁ (gamma2Path hw).toContinuousMap))) ⊆ decayBoundaryQ wHat₂
      rw [TauCeti.TopCat.δ_one_simplex₁]; rintro _ ⟨_, rfl⟩
      rw [TauCeti.TopCat.simplexMap_toSSetObj₀Equiv_symm_apply]
      exact (gamma2Path_endpoints_mem_Q hw).1
  rw [← Category.assoc, LocalCoefficientSystem.ιTwistedChainComplex_d L 0 simplex,
    Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [Preadditive.zsmul_comp, Category.assoc, hface i, Limits.comp_zero, smul_zero]
/-- Relative homology class `[γ₂] ∈ H_1^{rel}(X̃, Q; L)` in `TopPair.twistedHomology`. -/
noncomputable def gamma2TwistedHomologyClass {R : Type*} [Ring R] {wHat₂ : ℝ} (hw : 0 < wHat₂)
    (L : LocalCoefficientSystem R (orientedBlowUpPair wHat₂).fst) :
    L.obj (LocalCoefficientSystem.initialVertex
      (TauCeti.TopCat.simplex₁ (gamma2Path hw).toContinuousMap)) ⟶
      rapidDecayHomology R wHat₂ L 1 :=
  let P := orientedBlowUpPair wHat₂; let K := P.twistedChainComplex L
  let simplex := TauCeti.TopCat.simplex₁ (gamma2Path hw).toContinuousMap
  have hcyc : (LocalCoefficientSystem.ιTwistedChainComplex L 1 simplex ≫
      (P.twistedChainComplexπ L).f 1) ≫ K.d 1 0 = 0 := by
    dsimp only [K]; rw [Category.assoc, (P.twistedChainComplexπ L).comm 1 0, ← Category.assoc]
    exact gamma2_relative_cycle hw L
  K.liftCycles (LocalCoefficientSystem.ιTwistedChainComplex L 1 simplex ≫
    (P.twistedChainComplexπ L).f 1) 0 (by simp) hcyc ≫ K.homologyπ 1

end RapidDecayHomology

/-! ## Section 7.2b: Branch-Cut Bessel Period Integrals and `L326` Erratum -/
section BranchCutIntegrals

private lemma sqrt_sub_mul_cos_sq {w θ : ℝ} (hw : 0 < w) (hθ : θ ∈ Ioo 0 Real.pi) :
    Real.sqrt (w ^ 2 - (w * Real.cos θ) ^ 2) = w * Real.sin θ := by
  rw [show w ^ 2 - (w * Real.cos θ) ^ 2 = (w * Real.sin θ) ^ 2 by
    linear_combination -w ^ 2 * Real.sin_sq_add_cos_sq θ]
  exact Real.sqrt_sq (mul_pos hw (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).le
private lemma intervalIntegral_sqrt_cos_subst {w : ℝ} (hw : 0 < w) (F : ℝ → ℝ) :
    ∫ z in -w..w, F z * Real.exp z / Real.sqrt (w ^ 2 - z ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi, F (w * Real.cos θ) * Real.exp (w * Real.cos θ) := by
  let g : ℝ → ℝ := fun z ↦ F z * Real.exp z / Real.sqrt (w ^ 2 - z ^ 2)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := Real.pi)
    (f := fun θ ↦ w * Real.cos θ) (f' := fun θ ↦ -w * Real.sin θ) (g := g) (by fun_prop)
    (fun θ _ ↦ ((Real.hasDerivAt_cos θ).const_mul w).congr_deriv (by ring)) fun θ hθ ↦ by
      have hθ' : θ ∈ Ioo 0 Real.pi := by simpa [Real.pi_pos.le] using hθ
      nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2]
  rw [Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one] at hsub
  conv_rhs at hsub => rw [intervalIntegral.integral_symm]
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (g ∘ fun θ ↦ w * Real.cos θ) θ * (-w * Real.sin θ) =
      -∫ θ in (0 : ℝ)..Real.pi, F (w * Real.cos θ) * Real.exp (w * Real.cos θ) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {θ : ℝ | ¬θ ≠ Real.pi} = 0)] with θ hpi hθ
    have hθ' : θ ∈ Ioc 0 Real.pi := by simpa [Real.pi_pos.le] using hθ
    have hlt := lt_of_le_of_ne hθ'.2 hpi; dsimp [g]; rw [sqrt_sub_mul_cos_sq hw ⟨hθ'.1, hlt⟩]
    field_simp [hw.ne', (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hlt).ne']
  rw [hsub] at hcongr; linarith
/-- Branch-cut integral for `u(z₃) = exp z₃ / √(ŵ₂² - z₃²)` on `γ₁'` (`Canonical_form.tex:326`). -/
theorem integral_exp_div_sqrt_sub_sq {w : ℝ} (hw : 0 < w) :
    ∫ z in -w..w, Real.exp z / Real.sqrt (w ^ 2 - z ^ 2) = Real.pi * Real.besselI 0 w := by
  have hsub := intervalIntegral_sqrt_cos_subst hw (fun _ ↦ 1); simp only [one_mul] at hsub
  rw [Real.besselI_zero_eq_integral, ← hsub]; field_simp [Real.pi_ne_zero]
/-- Branch-cut integral for `z₃ u(z₃)` on `γ₁'` (`Canonical_form.tex:327`). -/
theorem integral_mul_exp_div_sqrt_sub_sq {w : ℝ} (hw : 0 < w) :
    ∫ z in -w..w, z * Real.exp z / Real.sqrt (w ^ 2 - z ^ 2) =
      Real.pi * w * Real.besselI 1 w := by
  have hint : ∫ θ in (0 : ℝ)..Real.pi, (w * Real.cos θ) * Real.exp (w * Real.cos θ) =
      w * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (w * Real.cos θ) * Real.cos (1 * θ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; simp only [one_mul]; ring
  have hb := Real.besselI_int_eq_integral 1 w; norm_num at hb
  rw [intervalIntegral_sqrt_cos_subst hw (fun z ↦ z), hint, hb]; field_simp [Real.pi_ne_zero]
/-- Hyperbolic integral and integrability on `γ₂` (`Canonical_form.tex:326`) for `0 < w`. -/
theorem integral_Ioi_exp_neg_mul_cosh {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-w * Real.cosh t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-w * Real.cosh t) = Real.besselK 0 w := by
  refine ⟨by simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hw, ?_⟩
  rw [Real.besselK_def]; congr 1; ext t; simp
/-- Hyperbolic integral and integrability for `z₃ u(z₃)` on `γ₂` (`Canonical_form.tex:327`)
for `0 < w`. -/
theorem integral_Ioi_neg_mul_cosh_mul_exp {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ (-w * Real.cosh t) * Real.exp (-w * Real.cosh t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (-w * Real.cosh t) * Real.exp (-w * Real.cosh t) =
        -w * Real.besselK 1 w := by
  refine ⟨IntegrableOn.congr_fun
    ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hw).const_mul (-w))
    (fun t _ ↦ by simp; ring) measurableSet_Ioi, ?_⟩
  rw [Real.besselK_def, ← integral_const_mul]; congr 1; ext t; simp; ring
private lemma setIntegral_Iio_sqrt_cosh_subst {w : ℝ} (hw : 0 < w) (F : ℝ → ℝ) :
    ∫ z in Iio (-w), F z * Real.exp z / Real.sqrt (z ^ 2 - w ^ 2) =
      ∫ t in Ioi (0 : ℝ), F (-w * Real.cosh t) * Real.exp (-w * Real.cosh t) := by
  let φ : ℝ → ℝ := fun t ↦ -w * Real.cosh t
  let φ' : ℝ → ℝ := fun t ↦ -w * Real.sinh t
  have him : φ '' Ioi (0 : ℝ) = Iio (-w) := by
    ext z; constructor
    · rintro ⟨t, ht : 0 < t, rfl⟩
      have h1 := Real.one_lt_cosh.mpr ht.ne'
      change -w * Real.cosh t < -w; nlinarith
    · intro (hz : z < -w)
      have hx : 1 < -z / w := (one_lt_div hw).mpr (by linarith)
      refine ⟨Real.arcosh (-z / w), Real.arcosh_pos hx, ?_⟩
      dsimp [φ]; rw [Real.cosh_arcosh hx.le]; field_simp [hw.ne']
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := fun t _ ↦
    (((Real.hasDerivAt_cosh t).const_mul (-w)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn φ (Ioi 0) := fun t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) heq ↦ by
    have hc : Real.cosh t₁ = Real.cosh t₂ := mul_left_cancel₀ (neg_ne_zero.mpr hw.ne') heq
    exact Real.cosh_injOn ht₁.le ht₂.le hc
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun z ↦ F z * Real.exp z / Real.sqrt (z ^ 2 - w ^ 2))
  rw [him] at hsub
  rw [hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hphi'_neg : φ' t < 0 := by dsimp [φ']; nlinarith
  have hsq : (φ t) ^ 2 - w ^ 2 = (w * Real.sinh t) ^ 2 := by
    dsimp [φ]
    have hc2 : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    calc (-w * Real.cosh t) ^ 2 - w ^ 2 = w ^ 2 * (Real.cosh t ^ 2 - 1) := by ring
      _ = w ^ 2 * Real.sinh t ^ 2 := by rw [hc2]
      _ = (w * Real.sinh t) ^ 2 := by ring
  rw [smul_eq_mul, abs_of_neg hphi'_neg, hsq, Real.sqrt_sq (mul_pos hw hs).le]
  dsimp [φ, φ']
  field_simp [hw.ne', hs.ne']
/-- Contour substitution `z₃ = -ŵ₂ cosh t` along `γ₂` on `(-∞, -ŵ₂)`
(`Canonical_form.tex:326`). -/
theorem integral_Iio_exp_div_sqrt_sub_sq {w : ℝ} (hw : 0 < w) :
    ∫ z in Iio (-w), Real.exp z / Real.sqrt (z ^ 2 - w ^ 2) = Real.besselK 0 w := by
  have hsub := setIntegral_Iio_sqrt_cosh_subst hw (fun _ ↦ 1)
  simp only [one_mul] at hsub
  exact hsub.trans (integral_Ioi_exp_neg_mul_cosh hw).2
/-- Contour substitution `z₃ = -ŵ₂ cosh t` for `z₃ u(z₃)` along `γ₂`
(`Canonical_form.tex:327`). -/
theorem integral_Iio_mul_exp_div_sqrt_sub_sq {w : ℝ} (hw : 0 < w) :
    ∫ z in Iio (-w), z * Real.exp z / Real.sqrt (z ^ 2 - w ^ 2) = -w * Real.besselK 1 w := by
  exact (setIntegral_Iio_sqrt_cosh_subst hw (fun z ↦ z)).trans
    (integral_Ioi_neg_mul_cosh_mul_exp hw).2
/-- Full cut-encircling period `∫_{γ₁} u(z₃) dz₃ = 2 ∫_{γ₁'} u(z₃) dz₃` (`eq:twice`, `L319`). -/
noncomputable def gamma1Period (w : ℝ) : ℝ :=
  2 * ∫ z in -w..w, Real.exp z / Real.sqrt (w ^ 2 - z ^ 2)
/-- Full cut-encircling period `∫_{γ₁} z₃ u(z₃) dz₃ = 2 ∫_{γ₁'} z₃ u(z₃) dz₃` (`eq:twice`). -/
noncomputable def gamma1ZPeriod (w : ℝ) : ℝ :=
  2 * ∫ z in -w..w, z * Real.exp z / Real.sqrt (w ^ 2 - z ^ 2)
theorem one_div_two_pi_mul_gamma1Period {w : ℝ} (hw : 0 < w) :
    (1 / (2 * Real.pi)) * gamma1Period w = Real.besselI 0 w := by
  rw [gamma1Period, integral_exp_div_sqrt_sub_sq hw]; field_simp [Real.pi_ne_zero]
theorem one_div_two_pi_mul_gamma1ZPeriod {w : ℝ} (hw : 0 < w) :
    (1 / (2 * Real.pi)) * gamma1ZPeriod w = w * Real.besselI 1 w := by
  rw [gamma1ZPeriod, integral_mul_exp_div_sqrt_sub_sq hw]; field_simp [Real.pi_ne_zero]
/-- Case-1 erratum (`Canonical_form.tex:326`): with `γ₁` encircling `[-ŵ₂, ŵ₂]`
(`I(γ₁) = 2 I(γ₁')`), printed `1/π` yields `2 * I₀(ŵ₂) ≠ I₀(ŵ₂)` for `ŵ₂ > 0`, whereas `1/(2π)`
gives `I₀(ŵ₂)`. -/
theorem block1_L326_factor_two_erratum {w : ℝ} (hw : 0 < w) :
    (1 / Real.pi) * gamma1Period w = 2 * Real.besselI 0 w ∧
      (1 / Real.pi) * gamma1Period w ≠ Real.besselI 0 w := by
  have heq : (1 / Real.pi) * gamma1Period w = 2 * Real.besselI 0 w := by
    rw [gamma1Period, integral_exp_div_sqrt_sub_sq hw]; field_simp [Real.pi_ne_zero]
  exact ⟨heq, by rw [heq]; linarith [Real.besselI_zero_left_pos w]⟩

end BranchCutIntegrals

/-! ## Section 7.2c: Block 1 & Block 2 Period Matrix, Splitting, and `ε`-Form -/
section Block1And2

/-- Block 1 period matrix `P|_{block 1}` (`Canonical_form.tex:328-331`). -/
noncomputable def block1PeriodMatrix (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.besselI 0 w, Real.besselK 0 w], ![w * Real.besselI 1 w, -w * Real.besselK 1 w]]
/-- Wronskian determinant `det(P|_{block 1}) = -1` for `w > 0`. -/
theorem block1PeriodMatrix_det {w : ℝ} (hw : 0 < w) : (block1PeriodMatrix w).det = -1 := by
  rw [block1PeriodMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hwron := Real.besselI_mul_besselK_add_one_add 0 hw; rw [zero_add] at hwron
  rw [show Real.besselI 0 w * (-w * Real.besselK 1 w) - Real.besselK 0 w * (w * Real.besselI 1 w) =
      -w * (Real.besselI 0 w * Real.besselK 1 w + Real.besselI 1 w * Real.besselK 0 w) by ring,
    hwron]; field_simp [hw.ne']
/-- Semi-simple lower-triangular factor `P^{(ss)}|_{block 1}` (`Canonical_form.tex:336-339`,
with corrected `I₁(w)` in `(1, 0)` in place of printed `I(ŵ₂)` at `L338`). -/
noncomputable def block1SemiSimple (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.besselI 0 w, 0], ![w * Real.besselI 1 w, -(Real.besselI 0 w)⁻¹]]
/-- Unipotent upper-triangular factor `P^{(u)}|_{block 1}` (`Canonical_form.tex:336`). -/
noncomputable def block1Unipotent (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, Real.besselK 0 w / Real.besselI 0 w], ![0, 1]]
theorem block1SemiSimple_det (w : ℝ) : (block1SemiSimple w).det = -1 := by
  rw [block1SemiSimple, Matrix.det_fin_two]
  simp [mul_neg, mul_inv_cancel₀ (Real.besselI_zero_left_pos w).ne']
theorem block1Unipotent_det (w : ℝ) : (block1Unipotent w).det = 1 := by
  rw [block1Unipotent, Matrix.det_fin_two]; simp
/-- Factorization `P|_{block 1} = P^{(ss)}|_{block 1} * P^{(u)}|_{block 1}` for `w > 0`. -/
theorem block1SemiSimple_mul_unipotent {w : ℝ} (hw : 0 < w) :
    block1SemiSimple w * block1Unipotent w = block1PeriodMatrix w := by
  have hI0 := (Real.besselI_zero_left_pos w).ne'
  have hwron := Real.besselI_mul_besselK_add_one_add 0 hw; rw [zero_add] at hwron
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block1SemiSimple, block1Unipotent, block1PeriodMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hI0]
  · field_simp [hI0, hw.ne'] at hwron ⊢; linarith
/-- Strict inequality `I₁(w) < I₀(w)` for all `w : ℝ`. -/
theorem besselI_one_lt_besselI_zero (w : ℝ) : Real.besselI 1 w < Real.besselI 0 w := by
  have h1 := Real.besselI_int_eq_integral 1 w; norm_num at h1
  rw [Real.besselI_zero_eq_integral, h1, ← sub_pos, one_div, ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), show (∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (w * Real.cos θ) - Real.exp (w * Real.cos θ) * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (w * Real.cos θ) * (1 - Real.cos θ) by
      congr 1; ext θ; ring, intervalIntegral.integral_of_le Real.pi_pos.le]
  refine mul_pos (inv_pos.mpr Real.pi_pos) ((setIntegral_pos_iff_support_of_nonneg_ae ?_
    (by fun_prop : Continuous _).integrableOn_Ioc).mpr ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ))
  · exact lt_of_lt_of_le (by simp [Real.pi_pos] : (0 : ENNReal) < volume (Ioo 0 Real.pi))
      (measure_mono (fun θ hθ ↦ ⟨(mul_pos (Real.exp_pos _) (sub_pos.mpr
        (by rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨hθ.1.le, hθ.2.le⟩ hθ.1))).ne',
        hθ.1, hθ.2.le⟩ : Ioo 0 Real.pi ⊆ Function.support
          (fun θ ↦ Real.exp (w * Real.cos θ) * (1 - Real.cos θ)) ∩ Ioc 0 Real.pi))
/-- Printed `P^{(ss)}|_{block 1}` at `Canonical_form.tex:338` if `I(ŵ₂)` is read as `I₀(ŵ₂)`. -/
noncomputable def block1SemiSimplePrinted (w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.besselI 0 w, 0], ![w * Real.besselI 0 w, -(Real.besselI 0 w)⁻¹]]
/-- Case-1 erratum (`Canonical_form.tex:338`): replacing `I₁(ŵ₂)` by `I₀(ŵ₂)` in `(1, 0)` breaks
the `P^{(ss)} P^{(u)} = P` factorization for every `w > 0`. -/
theorem block1_L338_subscript_erratum {w : ℝ} (hw : 0 < w) :
    (block1SemiSimplePrinted w * block1Unipotent w) 1 0 ≠ (block1PeriodMatrix w) 1 0 := by
  simp only [block1SemiSimplePrinted, block1Unipotent, block1PeriodMatrix, Matrix.mul_apply,
    Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero]
  exact fun h ↦ (besselI_one_lt_besselI_zero w).ne' (mul_left_cancel₀ hw.ne' h)

/-- Original Block 1 ODE matrix `Ω_{ŵ₂}|_{block 1}` (`Canonical_form.tex:341`). -/
noncomputable def block1OmegaOrig (w eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * eps / w, 1 / w], ![w, 0]]
/-- Block 1 ODE matrix after semi-simple rotation (`Canonical_form.tex:343-346`). -/
noncomputable def block1OmegaAfterSS (w eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-2 * eps / w, -1 / (w * Real.besselI 0 w ^ 2)],
              ![-2 * eps * Real.besselI 0 w * Real.besselI 1 w, 0]]
/-- Block 1 secondary `V`-transformation (`Canonical_form.tex:350-359`). -/
noncomputable def block1V (w eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-eps * Real.besselI 0 w ^ 2, eps]]
/-- Combined Block 1 `ε`-form transformation `U|_{block 1}` (`eq:Ublock1`, `L361-364`). -/
noncomputable def block1U (w eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.besselI 0 w, 0],
              ![w * Real.besselI 1 w + eps * Real.besselI 0 w, -eps / Real.besselI 0 w]]
/-- Target `ε`-factorized Block 1 ODE matrix (`eq:deqB1`, `L368-371`). -/
noncomputable def block1OmegaEps (w eps : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-eps / w) • Matrix.of ![![1, (Real.besselI 0 w)⁻¹ ^ 2], ![Real.besselI 0 w ^ 2, 1]]
theorem block1SemiSimple_mul_block1V (w eps : ℝ) :
    block1SemiSimple w * block1V w eps = block1U w eps := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block1SemiSimple, block1V, block1U, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [(Real.besselI_zero_left_pos w).ne']
  · ring
private lemma lowerTri2_inv {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (Matrix.of ![![a, 0], ![b, c]])⁻¹ = Matrix.of ![![a⁻¹, 0], ![-b / (a * c), c⁻¹]] := by
  refine inv_eq_left_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hc]; field_simp [ha, hc]; ring
private lemma hasDerivAt_besselI_zero {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (Real.besselI 0) (Real.besselI 1 w) w := by simpa using Real.hasDerivAt_besselI 0 hw
private lemma hasDerivAt_mul_besselI_one {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.besselI 1 t) (w * Real.besselI 0 w) w := by
  have hd := (hasDerivAt_id w).mul (Real.hasDerivAt_besselI 1 hw)
  have hrec := Real.besselI_sub_besselI 1 hw
  simp only [id_eq, sub_self, show (1 : ℝ) + 1 = 2 by norm_num] at hd hrec
  refine hd.congr_deriv ?_; field_simp [hw] at hrec ⊢; linarith
theorem hasDerivAt_block1SemiSimple {w : ℝ} (hw : w ≠ 0) : HasDerivAt block1SemiSimple
    (Matrix.of ![![Real.besselI 1 w, 0],
                 ![w * Real.besselI 0 w, Real.besselI 1 w / Real.besselI 0 w ^ 2]]) w := by
  refine hasDerivAt_matrix_of fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, block1SemiSimple,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> first
    | exact hasDerivAt_besselI_zero hw | exact hasDerivAt_const w 0
    | exact hasDerivAt_mul_besselI_one hw
    | exact ((hasDerivAt_besselI_zero hw).inv (Real.besselI_zero_left_pos w).ne').neg.congr_deriv
        (by ring)
private lemma hasDerivAt_block1V {w eps : ℝ} (hw : w ≠ 0) : HasDerivAt (fun t ↦ block1V t eps)
    (Matrix.of ![![0, 0], ![-2 * eps * Real.besselI 0 w * Real.besselI 1 w, 0]]) w := by
  refine hasDerivAt_matrix_of fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, block1V, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> first
    | exact hasDerivAt_const w 1 | exact hasDerivAt_const w 0 | exact hasDerivAt_const w eps
    | exact (((hasDerivAt_besselI_zero hw).pow 2).const_mul (-eps)).congr_deriv (by ring)
private lemma hasDerivAt_matrix_mul {n : ℕ} {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField E] [NormedAlgebra 𝕜 E] {A B : 𝕜 → Matrix (Fin n) (Fin n) E}
    {dA dB : Matrix (Fin n) (Fin n) E} {t : 𝕜} (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) :
    HasDerivAt (fun s ↦ A s * B s) (dA * B t + A t * dB) t :=
  hasDerivAt_matrix_of fun i j ↦ ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) k).mul
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB k) j)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib])

/-- Semi-simple gauge rotation on Block 1 (`Canonical_form.tex:343-346`). -/
theorem block1_ss_gauge {w : ℝ} (hw : w ≠ 0) (eps : ℝ) :
    pfaffianGaugeMatrix (block1SemiSimple w) (deriv block1SemiSimple w) (block1OmegaOrig w eps) =
      block1OmegaAfterSS w eps := by
  have hI0 := (Real.besselI_zero_left_pos w).ne'
  have hd : deriv block1SemiSimple w = _ := (hasDerivAt_block1SemiSimple hw).deriv
  have hinv : (block1SemiSimple w)⁻¹ =
      Matrix.of ![![(Real.besselI 0 w)⁻¹, 0], ![w * Real.besselI 1 w, -Real.besselI 0 w]] := by
    rw [block1SemiSimple, lowerTri2_inv hI0 (neg_ne_zero.mpr (inv_ne_zero hI0))]
    ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [hI0]
  rw [pfaffianGaugeMatrix_def, hd, hinv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [block1OmegaOrig, block1SemiSimple, block1OmegaAfterSS, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp [hI0, hw] <;> ring
/-- Direct integration condition (`Canonical_form.tex:357`): for `V = [[1, 0], [ε G(w), ε]]`,
`V⁻¹ (Ω' V - dV)` splits as `R₀ + ε R₁`, where `R₀ = 0 ↔ G'(w) = -(I₀(w)²)'`. -/
theorem block1V_constraint_at_eps_zero {w : ℝ} (hw : w ≠ 0) (G : ℝ → ℝ) (eps : ℝ)
    (heps : eps ≠ 0) :
    let Vw := Matrix.of ![![1, 0], ![eps * G w, eps]]
    let R0 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![0, 0], ![-(deriv G w + deriv (fun t ↦ Real.besselI 0 t ^ 2) w), 0]]
    let R1 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![-(2 / w + G w / (w * Real.besselI 0 w ^ 2)), -(w * Real.besselI 0 w ^ 2)⁻¹],
                  ![G w * (2 / w + G w / (w * Real.besselI 0 w ^ 2)),
                    G w / (w * Real.besselI 0 w ^ 2)]]
    pfaffianGaugeMatrix Vw (Matrix.of ![![0, 0], ![eps * deriv G w, 0]])
        (block1OmegaAfterSS w eps) = R0 + eps • R1 ∧
      (R0 = 0 ↔ deriv G w = -deriv (fun t ↦ Real.besselI 0 t ^ 2) w) := by
  intro Vw R0 R1
  have hinv : Vw⁻¹ = Matrix.of ![![1, 0], ![-G w, eps⁻¹]] := by
    rw [show Vw = Matrix.of ![![1, 0], ![eps * G w, eps]] from rfl, lowerTri2_inv one_ne_zero heps]
    ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [heps]
  refine ⟨?_, ⟨fun h ↦ ?_, fun h ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [R0, h]⟩⟩
  · dsimp only [Vw, R0, R1]
    rw [pfaffianGaugeMatrix_def, hinv, show deriv (fun t ↦ Real.besselI 0 t ^ 2) w =
      2 * Real.besselI 0 w * Real.besselI 1 w from
      (((hasDerivAt_besselI_zero hw).pow 2).congr_deriv (by ring)).deriv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block1OmegaAfterSS, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [(Real.besselI_zero_left_pos w).ne', hw, heps] <;> ring
  · have h10 := congrFun (congrFun h 1) 0
    simp only [R0, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.zero_apply] at h10; linarith
/-- Secondary `V₁` gauge transformation yielding `eq:deqB1` (`Canonical_form.tex:368-371`). -/
theorem block1_v_gauge {w eps : ℝ} (hw : w ≠ 0) (heps : eps ≠ 0) :
    pfaffianGaugeMatrix (block1V w eps) (deriv (fun t ↦ block1V t eps) w)
        (block1OmegaAfterSS w eps) = block1OmegaEps w eps := by
  have hd : deriv (fun t ↦ block1V t eps) w = _ := (hasDerivAt_block1V (eps := eps) hw).deriv
  have hinv : (block1V w eps)⁻¹ = Matrix.of ![![1, 0], ![Real.besselI 0 w ^ 2, eps⁻¹]] := by
    rw [block1V, lowerTri2_inv one_ne_zero heps]
    ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [heps]
  rw [pfaffianGaugeMatrix_def, hd, hinv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [block1V, block1OmegaAfterSS, block1OmegaEps, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [(Real.besselI_zero_left_pos w).ne', hw, heps] <;> ring
/-- Combined one-step Block 1 gauge transformation by `U|_{block 1}` (`eq:Ublock1`, `eq:deqB1`). -/
theorem block1_full_gauge {w eps : ℝ} (hw : w ≠ 0) (heps : eps ≠ 0) :
    pfaffianGaugeMatrix (block1U w eps) (deriv (fun t ↦ block1U t eps) w)
        (block1OmegaOrig w eps) = block1OmegaEps w eps := by
  have hdSS := hasDerivAt_block1SemiSimple hw; have hdV := hasDerivAt_block1V (eps := eps) hw
  have h1 : IsUnit (block1SemiSimple w).det := by rw [block1SemiSimple_det]; exact isUnit_one.neg
  have h2 : IsUnit (block1V w eps).det := by rw [block1V, Matrix.det_fin_two]; simp [heps]
  have hd1 : deriv block1SemiSimple w = _ := hdSS.deriv
  have hd2 : deriv (fun t ↦ block1V t eps) w = _ := hdV.deriv
  rw [show deriv (fun t ↦ block1U t eps) w = deriv block1SemiSimple w * block1V w eps +
      block1SemiSimple w * deriv (fun t ↦ block1V t eps) w by
    rw [show (fun t ↦ block1U t eps) = fun t ↦ block1SemiSimple t * block1V t eps from
      funext fun t ↦ (block1SemiSimple_mul_block1V t eps).symm, hd1, hd2]
    exact (hasDerivAt_matrix_mul hdSS hdV).deriv,
    ← block1SemiSimple_mul_block1V w eps, pfaffianGaugeMatrix_comp h1 h2,
    block1_ss_gauge hw eps, block1_v_gauge hw heps]

/-- Block 1–2 shift matrix `exp(i x) [[1, 0], [i x, 1]]` (`eq:relationB1B2`, `eq:Ublock2`). -/
noncomputable def block2ShiftMatrix (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (Complex.I * x) • Matrix.of ![![1, 0], ![Complex.I * x, 1]]
theorem block2ShiftMatrix_def (x : ℂ) : block2ShiftMatrix x =
    Complex.exp (Complex.I * x) • Matrix.of ![![1, 0], ![Complex.I * x, 1]] := by
  unfold block2ShiftMatrix; rfl
/-- Direct link between `block2ShiftMatrix` and `masterJ₁..masterJ₄`
(`TransverseFourierIntegrals`). -/
theorem block2ShiftMatrix_masterJ {d : ℕ} {bHat kPerp : EuclideanSpace ℝ (Fin d)} {wHat₁ : ℝ}
    (hb : bHat ≠ 0) (hw : wHat₁ ≠ 0) :
    ![masterJ₃ bHat kPerp wHat₁, masterJ₄ bHat kPerp wHat₁] =
      block2ShiftMatrix (-(⟪bHat, kPerp⟫_ℝ : ℂ)) *ᵥ
        ![masterJ₁ bHat kPerp wHat₁, masterJ₂ bHat kPerp wHat₁] := by
  ext i; fin_cases i
  · simp [block2ShiftMatrix_def, mulVec, dotProduct, Fin.sum_univ_two, masterJ₃_eq_exp_mul_masterJ₁]
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      block2ShiftMatrix_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mulVec, dotProduct,
      Fin.sum_univ_two, mul_neg]
    rw [masterJ₄_eq_exp_mul_masterJ₁_add_masterJ₂ hb hw]
    simp only [← neg_mul]; ring
/-- Block 2 transformation matrix `U|_{block 2}` (`eq:Ublock2`, `L378-382`). -/
noncomputable def block2TransformU (w₁ eps : ℝ) (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  block2ShiftMatrix x * (block1U w₁ eps).map Complex.ofReal
private lemma pfaffianGaugeMatrix_map_ofReal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUnit U.det) (dU Ω : Matrix (Fin n) (Fin n) ℝ) :
    (pfaffianGaugeMatrix U dU Ω).map Complex.ofReal = pfaffianGaugeMatrix
      (U.map Complex.ofReal) (dU.map Complex.ofReal) (Ω.map Complex.ofReal) := by
  have hinv : (U.map Complex.ofReal)⁻¹ = U⁻¹.map Complex.ofReal := inv_eq_left_inv (by
    rw [show U⁻¹.map Complex.ofReal * U.map Complex.ofReal = (U⁻¹ * U).map Complex.ofReal from by
      ext i j; simp [Matrix.mul_apply], nonsing_inv_mul _ hU]; ext i j
    simp [Matrix.one_apply, apply_ite])
  rw [pfaffianGaugeMatrix_def, pfaffianGaugeMatrix_def, hinv]; ext i j; simp [Matrix.mul_apply]
/-- Conjugation of Block 1 to Block 2's `ε`-factorized ODE (`eq:deqB2`, `L387-390`). -/
theorem block2_full_gauge {w₁ eps : ℝ} (hw : w₁ ≠ 0) (heps : eps ≠ 0) (x : ℂ) :
    let S := block2ShiftMatrix x
    let Ω₂ := S * (block1OmegaOrig w₁ eps).map Complex.ofReal * S⁻¹
    pfaffianGaugeMatrix (block2TransformU w₁ eps x) (deriv (fun t ↦ block2TransformU t eps x) w₁)
        Ω₂ = (block1OmegaEps w₁ eps).map Complex.ofReal := by
  intro S Ω₂
  have hSdet : IsUnit S.det := by
    rw [show S = block2ShiftMatrix x from rfl, block2ShiftMatrix_def, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_fin_two]; simp
  have hU1_detR : IsUnit (block1U w₁ eps).det := by
    rw [← block1SemiSimple_mul_block1V, Matrix.det_mul, block1SemiSimple_det, block1V,
      Matrix.det_fin_two]; simp [heps]
  have hU1_detC : IsUnit ((block1U w₁ eps).map Complex.ofReal).det := by
    rw [show ((block1U w₁ eps).map Complex.ofReal).det = -(eps : ℂ) by
      rw [Matrix.det_fin_two]; simp [block1U]
      field_simp [Complex.ofReal_ne_zero.mpr (Real.besselI_zero_left_pos w₁).ne']]
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr heps)).isUnit
  have hdU1 := (hasDerivAt_matrix_mul (hasDerivAt_block1SemiSimple hw)
    (hasDerivAt_block1V (eps := eps) hw)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (block1SemiSimple_mul_block1V t eps).symm)
  have hU1d : HasDerivAt (fun t ↦ (block1U t eps).map Complex.ofReal)
      ((deriv (fun t ↦ block1U t eps) w₁).map Complex.ofReal) w₁ :=
    (hasDerivAt_matrix_of fun i j ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w₁
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hdU1 i) j)).congr_deriv
      (by exact congrArg (Matrix.map · Complex.ofReal) hdU1.deriv.symm)
  have h0 : pfaffianGaugeMatrix S 0 Ω₂ = (block1OmegaOrig w₁ eps).map Complex.ofReal := by
    rw [pfaffianGaugeMatrix_def, sub_zero]; simp only [Ω₂, Matrix.mul_assoc]
    rw [nonsing_inv_mul _ hSdet, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hSdet,
      Matrix.one_mul]
  rw [show deriv (fun t ↦ block2TransformU t eps x) w₁ = 0 * (block1U w₁ eps).map Complex.ofReal +
      S * (deriv (fun t ↦ block1U t eps) w₁).map Complex.ofReal by
    rw [Matrix.zero_mul, zero_add]
    exact ((hasDerivAt_matrix_mul (hasDerivAt_const w₁ S) hU1d).congr_deriv
      (by rw [Matrix.zero_mul, zero_add])).deriv, block2TransformU,
    pfaffianGaugeMatrix_comp hSdet hU1_detC, h0, ← pfaffianGaugeMatrix_map_ofReal hU1_detR,
    block1_full_gauge hw heps]

end Block1And2

/-! ## Section 7.2d: Block 3 Period Matrix, Commutation, and Zero-Curvature -/
section Block3

/-- Dimensionless transverse momentum squared `k_⊥² = ŵ₁² + ŵ₂² - 2 γ ŵ₁ ŵ₂` (`L435`). -/
def kPerpSq (w₁ w₂ γ : ℂ) : ℂ := w₁ ^ 2 + w₂ ^ 2 - 2 * γ * w₁ * w₂
/-- Shorthand `λ = x² + k_⊥²` (`eq:lambdadef`, `L433`). -/
def lambdaVar (w₁ w₂ γ x : ℂ) : ℂ := x ^ 2 + kPerpSq w₁ w₂ γ
/-- Square-root invariant `Λ = √((γ² - 1) λ)` (`eq:zPmAndLambda`, `L133`). -/
noncomputable def Lambda (w₁ w₂ γ x : ℂ) : ℂ := ((γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x) ^ (1 / 2 : ℂ)
/-- Upper pole `z_+` of the Block 3 twist `v(z₃)` (`eq:zPmAndLambda`, `L130-132`). -/
noncomputable def zPlus (w₁ w₂ γ x : ℂ) : ℂ :=
  w₂ * (Complex.I * x * (w₂ - γ * w₁) + Complex.I * w₁ * Lambda w₁ w₂ γ x) / kPerpSq w₁ w₂ γ
/-- Lower pole `z_-` of the Block 3 twist `v(z₃)` (`eq:zPmAndLambda`, `L130-132`). -/
noncomputable def zMinus (w₁ w₂ γ x : ℂ) : ℂ :=
  w₂ * (Complex.I * x * (w₂ - γ * w₁) - Complex.I * w₁ * Lambda w₁ w₂ γ x) / kPerpSq w₁ w₂ γ
/-- Pole separation `z = z_+ - z_- = 2 i ŵ₁ ŵ₂ Λ / k_⊥²` (`eq:lambdadef`, `L433`). -/
noncomputable def zGap (w₁ w₂ γ x : ℂ) : ℂ :=
  2 * Complex.I * w₁ * w₂ * Lambda w₁ w₂ γ x / kPerpSq w₁ w₂ γ
theorem kPerpSq_def (w₁ w₂ γ : ℂ) :
    kPerpSq w₁ w₂ γ = w₁ ^ 2 + w₂ ^ 2 - 2 * γ * w₁ * w₂ := by unfold kPerpSq; rfl
theorem lambdaVar_def (w₁ w₂ γ x : ℂ) :
    lambdaVar w₁ w₂ γ x = x ^ 2 + kPerpSq w₁ w₂ γ := by unfold lambdaVar; rfl
theorem Lambda_def (w₁ w₂ γ x : ℂ) :
    Lambda w₁ w₂ γ x = ((γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x) ^ (1 / 2 : ℂ) := by unfold Lambda; rfl
theorem zPlus_def (w₁ w₂ γ x : ℂ) : zPlus w₁ w₂ γ x =
    w₂ * (Complex.I * x * (w₂ - γ * w₁) + Complex.I * w₁ * Lambda w₁ w₂ γ x) /
      kPerpSq w₁ w₂ γ := by unfold zPlus; rfl
theorem zMinus_def (w₁ w₂ γ x : ℂ) : zMinus w₁ w₂ γ x =
    w₂ * (Complex.I * x * (w₂ - γ * w₁) - Complex.I * w₁ * Lambda w₁ w₂ γ x) /
      kPerpSq w₁ w₂ γ := by unfold zMinus; rfl
theorem zGap_def (w₁ w₂ γ x : ℂ) : zGap w₁ w₂ γ x =
    2 * Complex.I * w₁ * w₂ * Lambda w₁ w₂ γ x / kPerpSq w₁ w₂ γ := by unfold zGap; rfl
theorem zPlus_sub_zMinus (w₁ w₂ γ x : ℂ) :
    zPlus w₁ w₂ γ x - zMinus w₁ w₂ γ x = zGap w₁ w₂ γ x := by unfold zPlus zMinus zGap; ring
private lemma cpow_half_sq {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
theorem Lambda_sq {w₁ w₂ γ x : ℂ} (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ≠ 0) :
    Lambda w₁ w₂ γ x ^ 2 = (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x := cpow_half_sq hLam
private lemma kPerpSq_symm (w₁ w₂ γ : ℂ) : kPerpSq w₂ w₁ γ = kPerpSq w₁ w₂ γ := by
  unfold kPerpSq; ring
private lemma lambdaVar_symm (w₁ w₂ γ x : ℂ) :
    lambdaVar w₂ w₁ γ x = lambdaVar w₁ w₂ γ x := by unfold lambdaVar; rw [kPerpSq_symm]
private lemma zGap_symm (w₁ w₂ γ x : ℂ) : zGap w₂ w₁ γ x = zGap w₁ w₂ γ x := by
  unfold zGap Lambda; rw [lambdaVar_symm, kPerpSq_symm]; ring

/-- Block 3 maximal-cut transformation `U|_{block 3}` (`eq:Ublock3`, `L401-405`). -/
noncomputable def block3TransformU (w₁ w₂ γ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 * Complex.I * w₁ * w₂ * (γ ^ 2 - 1) ^ (1 / 2 : ℂ))⁻¹ •
    Matrix.of ![![-Complex.exp (zMinus w₁ w₂ γ x), Complex.exp (zPlus w₁ w₂ γ x)],
                ![-zMinus w₁ w₂ γ x * Complex.exp (zMinus w₁ w₂ γ x),
                  zPlus w₁ w₂ γ x * Complex.exp (zPlus w₁ w₂ γ x)]]
theorem block3TransformU_det {w₁ w₂ γ x : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hkp : kPerpSq w₁ w₂ γ ≠ 0) (hg : γ ^ 2 - 1 ≠ 0) : (block3TransformU w₁ w₂ γ x).det =
      Complex.I * Lambda w₁ w₂ γ x * Complex.exp (zMinus w₁ w₂ γ x + zPlus w₁ w₂ γ x) /
        (2 * w₁ * w₂ * (γ ^ 2 - 1) * kPerpSq w₁ w₂ γ) := by
  rw [block3TransformU, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -Complex.exp (zMinus w₁ w₂ γ x) * (zPlus w₁ w₂ γ x * Complex.exp (zPlus w₁ w₂ γ x)) -
      Complex.exp (zPlus w₁ w₂ γ x) * (-zMinus w₁ w₂ γ x * Complex.exp (zMinus w₁ w₂ γ x)) =
      -(zGap w₁ w₂ γ x) * Complex.exp (zMinus w₁ w₂ γ x + zPlus w₁ w₂ γ x) by
    rw [← zPlus_sub_zMinus w₁ w₂ γ x, Complex.exp_add]; ring,
    inv_pow, mul_pow, mul_pow, mul_pow, mul_pow, cpow_half_sq hg, zGap]
  field_simp [hw₁, hw₂, hkp, hg]; rw [Complex.I_sq]; ring

/-- Residue basis verification (`Canonical_form.tex:125-126, 401-405`). -/
theorem block3_residue_basis {w₁ w₂ γ x : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (hkp : kPerpSq w₁ w₂ γ ≠ 0) (hg : γ ^ 2 - 1 ≠ 0) (hlam : lambdaVar w₁ w₂ γ x ≠ 0)
    (hsplit : (γ ^ 2 - 1) ^ (1 / 2 : ℂ) * lambdaVar w₁ w₂ γ x ^ (1 / 2 : ℂ) =
      Lambda w₁ w₂ γ x) :
    let resMinus := lambdaVar w₁ w₂ γ x ^ (1 / 2 : ℂ) * Complex.exp (zMinus w₁ w₂ γ x) /
      (zMinus w₁ w₂ γ x - zPlus w₁ w₂ γ x)
    let resPlus := lambdaVar w₁ w₂ γ x ^ (1 / 2 : ℂ) * Complex.exp (zPlus w₁ w₂ γ x) /
      (zPlus w₁ w₂ γ x - zMinus w₁ w₂ γ x)
    ![resMinus, resPlus] =
      ![kPerpSq w₁ w₂ γ * block3TransformU w₁ w₂ γ x 0 0,
        kPerpSq w₁ w₂ γ * block3TransformU w₁ w₂ γ x 0 1] := by
  have hg0 : (γ ^ 2 - 1) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hg)
  have hlam0 : lambdaVar w₁ w₂ γ x ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hlam)
  have hL0 : Lambda w₁ w₂ γ x ≠ 0 := by rw [← hsplit]; exact mul_ne_zero hg0 hlam0
  ext i; fin_cases i <;> dsimp
  on_goal 1 => rw [show zMinus w₁ w₂ γ x - zPlus w₁ w₂ γ x = -zGap w₁ w₂ γ x by
    rw [← zPlus_sub_zMinus]; ring]
  on_goal 2 => rw [zPlus_sub_zMinus]
  all_goals
    simp only [block3TransformU, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, zGap]
    rw [← hsplit]; field_simp [hw₁, hw₂, hkp, hg0, hL0, hlam0]

/-- Block 3 matrix template `[[A, e^z B], [e^{-z} B, A]]` (`L410-429`). -/
noncomputable def block3Mat (A B z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![A, Complex.exp z * B], ![Complex.exp (-z) * B, A]]
theorem block3Mat_comm (A₁ B₁ A₂ B₂ z : ℂ) :
    block3Mat A₁ B₁ z * block3Mat A₂ B₂ z = block3Mat A₂ B₂ z * block3Mat A₁ B₁ z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block3Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private noncomputable def block3A_w1 (w₁ w₂ γ x : ℂ) : ℂ :=
  (w₁ - γ * w₂) / lambdaVar w₁ w₂ γ x - 1 / w₁
private noncomputable def block3B_w1 (w₁ w₂ γ x : ℂ) : ℂ :=
  (w₁ - γ * w₂) * (1 / lambdaVar w₁ w₂ γ x - 2 / kPerpSq w₁ w₂ γ) + 1 / w₁
private noncomputable def block3A_w2 (w₁ w₂ γ x : ℂ) : ℂ := block3A_w1 w₂ w₁ γ x
private noncomputable def block3B_w2 (w₁ w₂ γ x : ℂ) : ℂ := block3B_w1 w₂ w₁ γ x
private noncomputable def block3A_gamma (w₁ w₂ γ x : ℂ) : ℂ :=
  γ / (1 - γ ^ 2) - w₁ * w₂ / lambdaVar w₁ w₂ γ x
private noncomputable def block3B_gamma (w₁ w₂ γ x : ℂ) : ℂ :=
  γ / (γ ^ 2 - 1) - w₁ * w₂ * (1 / lambdaVar w₁ w₂ γ x - 2 / kPerpSq w₁ w₂ γ)
private noncomputable def block3A_x (w₁ w₂ γ x : ℂ) : ℂ := x / lambdaVar w₁ w₂ γ x
private noncomputable def block3B_x (w₁ w₂ γ x : ℂ) : ℂ := x / lambdaVar w₁ w₂ γ x
/-- Block 3 `ε`-form matrix `Ω'_{ŵ₁}` (`Canonical_form.tex:410-415`). -/
noncomputable def block3OmegaW1 (w₁ w₂ γ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  block3Mat (block3A_w1 w₁ w₂ γ x) (block3B_w1 w₁ w₂ γ x) (zGap w₁ w₂ γ x)
/-- Block 3 `ε`-form matrix `Ω'_{ŵ₂}` obtained from `Ω'_{ŵ₁}` by swapping `ŵ₁ ↔ ŵ₂` (`L417`). -/
noncomputable def block3OmegaW2 (w₁ w₂ γ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  block3Mat (block3A_w2 w₁ w₂ γ x) (block3B_w2 w₁ w₂ γ x) (zGap w₁ w₂ γ x)
/-- Block 3 `ε`-form matrix `Ω'_γ` (`Canonical_form.tex:419-424`). -/
noncomputable def block3OmegaGamma (w₁ w₂ γ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  block3Mat (block3A_gamma w₁ w₂ γ x) (block3B_gamma w₁ w₂ γ x) (zGap w₁ w₂ γ x)
/-- Block 3 `ε`-form matrix `Ω'_x` (`Canonical_form.tex:425-428`). -/
noncomputable def block3OmegaX (w₁ w₂ γ x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  block3Mat (block3A_x w₁ w₂ γ x) (block3B_x w₁ w₂ γ x) (zGap w₁ w₂ γ x)
private lemma block3OmegaW2_eq_swap (w₁ w₂ γ x : ℂ) :
    block3OmegaW2 w₁ w₂ γ x = block3OmegaW1 w₂ w₁ γ x := by
  unfold block3OmegaW2 block3OmegaW1 block3A_w2 block3B_w2; rw [zGap_symm]

/-- Pairwise commutation `[Ω'_a, Ω'_b] = 0` for all 6 pairs among `{ŵ₁, ŵ₂, γ, x}`. -/
theorem block3Omega_comm (w₁ w₂ γ x : ℂ) :
    block3OmegaW1 w₁ w₂ γ x * block3OmegaW2 w₁ w₂ γ x =
      block3OmegaW2 w₁ w₂ γ x * block3OmegaW1 w₁ w₂ γ x ∧
    block3OmegaW1 w₁ w₂ γ x * block3OmegaGamma w₁ w₂ γ x =
      block3OmegaGamma w₁ w₂ γ x * block3OmegaW1 w₁ w₂ γ x ∧
    block3OmegaW1 w₁ w₂ γ x * block3OmegaX w₁ w₂ γ x =
      block3OmegaX w₁ w₂ γ x * block3OmegaW1 w₁ w₂ γ x ∧
    block3OmegaW2 w₁ w₂ γ x * block3OmegaGamma w₁ w₂ γ x =
      block3OmegaGamma w₁ w₂ γ x * block3OmegaW2 w₁ w₂ γ x ∧
    block3OmegaW2 w₁ w₂ γ x * block3OmegaX w₁ w₂ γ x =
      block3OmegaX w₁ w₂ γ x * block3OmegaW2 w₁ w₂ γ x ∧
    block3OmegaGamma w₁ w₂ γ x * block3OmegaX w₁ w₂ γ x =
      block3OmegaX w₁ w₂ γ x * block3OmegaGamma w₁ w₂ γ x :=
  ⟨block3Mat_comm _ _ _ _ _, block3Mat_comm _ _ _ _ _, block3Mat_comm _ _ _ _ _,
   block3Mat_comm _ _ _ _ _, block3Mat_comm _ _ _ _ _, block3Mat_comm _ _ _ _ _⟩

private noncomputable def gDkp (w₁ w₂ γ dw₁ dw₂ dγ : ℂ) : ℂ :=
  2 * (w₁ - γ * w₂) * dw₁ + 2 * (w₂ - γ * w₁) * dw₂ - 2 * w₁ * w₂ * dγ
private noncomputable def gDlam (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  gDkp w₁ w₂ γ dw₁ dw₂ dγ + 2 * x * dx
private noncomputable def gDL (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  (gDlam w₁ w₂ γ x dw₁ dw₂ dγ dx / (2 * lambdaVar w₁ w₂ γ x) + γ * dγ / (γ ^ 2 - 1)) *
    Lambda w₁ w₂ γ x
private noncomputable def block3Kc (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  dw₁ * block3B_w1 w₁ w₂ γ x + dw₂ * block3B_w2 w₁ w₂ γ x +
    dγ * block3B_gamma w₁ w₂ γ x + dx * block3B_x w₁ w₂ γ x
private lemma hasDerivAt_cpow_half {f : ℂ → ℂ} {f' t : ℂ} (hf : HasDerivAt f f' t)
    (h0 : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ f s ^ (1 / 2 : ℂ)) ((f' / (2 * f t)) * f t ^ (1 / 2 : ℂ)) t := by
  have hz := Complex.slitPlane_ne_zero h0
  have h1 : f t ^ (1 / 2 - 1 : ℂ) * f t = f t ^ (1 / 2 : ℂ) := by
    conv_rhs => rw [show (1 / 2 : ℂ) = (1 / 2 - 1) + 1 by norm_num, Complex.cpow_add _ _ hz,
      Complex.cpow_one]
  refine (hf.cpow_const h0).congr_deriv ?_; rw [← h1]; field_simp [hz]
private lemma hasDerivAt_kPerpSq {w₁ w₂ γ : ℂ → ℂ} {dw₁ dw₂ dγ t : ℂ}
    (h1 : HasDerivAt w₁ dw₁ t) (h2 : HasDerivAt w₂ dw₂ t) (hg : HasDerivAt γ dγ t) :
    HasDerivAt (fun s ↦ kPerpSq (w₁ s) (w₂ s) (γ s)) (gDkp (w₁ t) (w₂ t) (γ t) dw₁ dw₂ dγ) t :=
  ((d_sub (d_add (d_sq h1) (d_sq h2)) (d_mul (d_mul (hg.const_mul 2) h1) h2)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [kPerpSq])).congr_deriv (by simp [gDkp]; ring)
private lemma hasDerivAt_lambdaVar {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (h1 : HasDerivAt w₁ dw₁ t) (h2 : HasDerivAt w₂ dw₂ t) (hg : HasDerivAt γ dγ t)
    (hx : HasDerivAt x dx t) : HasDerivAt (fun s ↦ lambdaVar (w₁ s) (w₂ s) (γ s) (x s))
      (gDlam (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t :=
  ((d_add (d_sq hx) (hasDerivAt_kPerpSq h1 h2 hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [lambdaVar])).congr_deriv (by simp [gDlam]; ring)
private lemma hasDerivAt_Lambda {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (h1 : HasDerivAt w₁ dw₁ t) (h2 : HasDerivAt w₂ dw₂ t) (hg : HasDerivAt γ dγ t)
    (hx : HasDerivAt x dx t)
    (hLam : (γ t ^ 2 - 1) * lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ Lambda (w₁ s) (w₂ s) (γ s) (x s))
      (gDL (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t :=
  (hasDerivAt_cpow_half (d_mul ((d_sq hg).sub_const 1)
    (hasDerivAt_lambdaVar h1 h2 hg hx)) hLam).congr_deriv (by
      have h0 := Complex.slitPlane_ne_zero hLam
      simp only [gDL, Lambda]; field_simp [left_ne_zero_of_mul h0, right_ne_zero_of_mul h0]; ring)
private structure BCtx (w₁ w₂ γ x : ℂ → ℂ) (dw₁ dw₂ dγ dx t : ℂ) : Prop where
  h1 : HasDerivAt w₁ dw₁ t
  h2 : HasDerivAt w₂ dw₂ t
  hg : HasDerivAt γ dγ t
  hx : HasDerivAt x dx t
  hw₁ : w₁ t ≠ 0
  hw₂ : w₂ t ≠ 0
  hkp : kPerpSq (w₁ t) (w₂ t) (γ t) ≠ 0
  hlam : lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ≠ 0
  hLam : (γ t ^ 2 - 1) * lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ∈ Complex.slitPlane
private lemma hasDerivAt_zGap {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (c : BCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ zGap (w₁ s) (w₂ s) (γ s) (x s))
      (zGap (w₁ t) (w₂ t) (γ t) (x t) * block3Kc (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) t := by
  have hg2 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero c.hLam)
  refine ((d_div (d_mul (d_mul (c.h1.const_mul (2 * Complex.I)) c.h2)
    (hasDerivAt_Lambda c.h1 c.h2 c.hg c.hx c.hLam)) (hasDerivAt_kPerpSq c.h1 c.h2 c.hg)
    c.hkp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [zGap])).congr_deriv ?_
  simp only [zGap, block3Kc, block3B_w1, block3B_w2, block3B_gamma, block3B_x, gDL, gDlam, gDkp]
  rw [kPerpSq_symm (w₁ t) (w₂ t) (γ t), lambdaVar_symm (w₁ t) (w₂ t) (γ t) (x t)]
  field_simp [c.hw₁, c.hw₂, c.hkp, c.hlam, hg2]; dsimp only [lambdaVar, kPerpSq]; ring
private noncomputable def block3MatDeriv (B dA dB z K : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![dA, Complex.exp z * (z * K * B + dB)],
              ![Complex.exp (-z) * (-(z * K) * B + dB), dA]]
private lemma hasDerivAt_block3Mat {A B z : ℂ → ℂ} {dA dB K t : ℂ}
    (hA : HasDerivAt A dA t) (hB : HasDerivAt B dB t) (hz : HasDerivAt z (z t * K) t) :
    HasDerivAt (fun s ↦ block3Mat (A s) (B s) (z s)) (block3MatDeriv (B t) dA dB (z t) K) t := by
  refine hasDerivAt_matrix_of fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [block3Mat, block3MatDeriv, Matrix.of_apply] <;> first
    | simpa using hA | simpa using (d_mul hz.cexp hB).congr_deriv (by ring)
    | simpa using (d_mul (d_neg hz).cexp hB).congr_deriv (by ring)
private lemma block3MatDeriv_eq_of {B₁ dA₁ dB₁ K₁ B₂ dA₂ dB₂ K₂ z : ℂ}
    (hA : dA₁ = dA₂) (hB : dB₁ = dB₂) (hK : K₁ * B₁ = K₂ * B₂) :
    block3MatDeriv B₁ dA₁ dB₁ z K₁ = block3MatDeriv B₂ dA₂ dB₂ z K₂ := by
  simp only [block3MatDeriv, hA,
    show z * K₁ * B₁ + dB₁ = z * K₂ * B₂ + dB₂ by rw [mul_assoc, hK, ← mul_assoc, hB],
    show -(z * K₁) * B₁ + dB₁ = -(z * K₂) * B₂ + dB₂ by
      rw [neg_mul, mul_assoc, hK, ← mul_assoc, ← neg_mul, hB]]
private noncomputable def dA_w1 (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  ((dw₁ - (dγ * w₂ + γ * dw₂)) * lambdaVar w₁ w₂ γ x -
    (w₁ - γ * w₂) * gDlam w₁ w₂ γ x dw₁ dw₂ dγ dx) / lambdaVar w₁ w₂ γ x ^ 2 + dw₁ / w₁ ^ 2
private noncomputable def dB_w1 (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  (dw₁ - (dγ * w₂ + γ * dw₂)) * (1 / lambdaVar w₁ w₂ γ x - 2 / kPerpSq w₁ w₂ γ) +
    (w₁ - γ * w₂) * (-gDlam w₁ w₂ γ x dw₁ dw₂ dγ dx / lambdaVar w₁ w₂ γ x ^ 2 +
      2 * gDkp w₁ w₂ γ dw₁ dw₂ dγ / kPerpSq w₁ w₂ γ ^ 2) - dw₁ / w₁ ^ 2
private noncomputable def dA_gam (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  (dγ * (1 - γ ^ 2) + 2 * γ ^ 2 * dγ) / (1 - γ ^ 2) ^ 2 -
    ((dw₁ * w₂ + w₁ * dw₂) * lambdaVar w₁ w₂ γ x - w₁ * w₂ * gDlam w₁ w₂ γ x dw₁ dw₂ dγ dx) /
      lambdaVar w₁ w₂ γ x ^ 2
private noncomputable def dB_gam (w₁ w₂ γ x dw₁ dw₂ dγ dx : ℂ) : ℂ :=
  (dγ * (γ ^ 2 - 1) - 2 * γ ^ 2 * dγ) / (γ ^ 2 - 1) ^ 2 -
    ((dw₁ * w₂ + w₁ * dw₂) * (1 / lambdaVar w₁ w₂ γ x - 2 / kPerpSq w₁ w₂ γ) +
      w₁ * w₂ * (-gDlam w₁ w₂ γ x dw₁ dw₂ dγ dx / lambdaVar w₁ w₂ γ x ^ 2 +
        2 * gDkp w₁ w₂ γ dw₁ dw₂ dγ / kPerpSq w₁ w₂ γ ^ 2))
private lemma hasDerivAt_block3OmegaW1 {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (c : BCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ block3OmegaW1 (w₁ s) (w₂ s) (γ s) (x s))
      (block3MatDeriv (block3B_w1 (w₁ t) (w₂ t) (γ t) (x t))
        (dA_w1 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx)
        (dB_w1 (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) (zGap (w₁ t) (w₂ t) (γ t) (x t))
        (block3Kc (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx)) t :=
  have hdL := hasDerivAt_lambdaVar c.h1 c.h2 c.hg c.hx; have hsub := d_sub c.h1 (d_mul c.hg c.h2)
  hasDerivAt_block3Mat
    ((d_sub (d_div hsub hdL c.hlam) (d_div (hasDerivAt_const t (1 : ℂ)) c.h1 c.hw₁)).congr_deriv
      (by simp only [dA_w1]; field_simp [c.hw₁, c.hlam]; ring))
    ((d_add (d_mul hsub (d_sub (d_div (hasDerivAt_const t (1 : ℂ)) hdL c.hlam)
      (d_div (hasDerivAt_const t (2 : ℂ)) (hasDerivAt_kPerpSq c.h1 c.h2 c.hg) c.hkp)))
      (d_div (hasDerivAt_const t (1 : ℂ)) c.h1 c.hw₁)).congr_deriv
      (by simp only [dB_w1]; field_simp [c.hw₁, c.hlam, c.hkp]; ring))
    (hasDerivAt_zGap c)
private lemma hasDerivAt_block3OmegaGamma {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (c : BCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    HasDerivAt (fun s ↦ block3OmegaGamma (w₁ s) (w₂ s) (γ s) (x s))
      (block3MatDeriv (block3B_gamma (w₁ t) (w₂ t) (γ t) (x t))
        (dA_gam (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx)
        (dB_gam (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) (zGap (w₁ t) (w₂ t) (γ t) (x t))
        (block3Kc (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx)) t :=
  have hg2 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero c.hLam)
  have h1g2 : 1 - γ t ^ 2 ≠ 0 := fun h ↦ hg2 (by linear_combination -h)
  have hdL := hasDerivAt_lambdaVar c.h1 c.h2 c.hg c.hx
  hasDerivAt_block3Mat
    ((d_sub (d_div c.hg (d_sub (hasDerivAt_const t 1) (d_sq c.hg)) h1g2)
      (d_div (d_mul c.h1 c.h2) hdL c.hlam)).congr_deriv
      (by simp only [dA_gam]; field_simp [h1g2, c.hlam]; ring))
    ((d_sub (d_div c.hg ((d_sq c.hg).sub_const 1) hg2) (d_mul (d_mul c.h1 c.h2) (d_sub
      (d_div (hasDerivAt_const t (1 : ℂ)) hdL c.hlam) (d_div (hasDerivAt_const t (2 : ℂ))
        (hasDerivAt_kPerpSq c.h1 c.h2 c.hg) c.hkp)))).congr_deriv
      (by simp only [dB_gam]; field_simp [hg2, c.hlam, c.hkp]; ring))
    (hasDerivAt_zGap c)
private lemma hasDerivAt_block3OmegaX {w₁ w₂ γ x : ℂ → ℂ} {dw₁ dw₂ dγ dx t : ℂ}
    (c : BCtx w₁ w₂ γ x dw₁ dw₂ dγ dx t) :
    let dAB := (dx * lambdaVar (w₁ t) (w₂ t) (γ t) (x t) -
      x t * gDlam (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx) / lambdaVar (w₁ t) (w₂ t) (γ t) (x t) ^ 2
    HasDerivAt (fun s ↦ block3OmegaX (w₁ s) (w₂ s) (γ s) (x s)) (block3MatDeriv (block3B_x (w₁ t)
      (w₂ t) (γ t) (x t)) dAB dAB (zGap (w₁ t) (w₂ t) (γ t) (x t))
      (block3Kc (w₁ t) (w₂ t) (γ t) (x t) dw₁ dw₂ dγ dx)) t :=
  hasDerivAt_block3Mat (d_div c.hx (hasDerivAt_lambdaVar c.h1 c.h2 c.hg c.hx) c.hlam)
    (d_div c.hx (hasDerivAt_lambdaVar c.h1 c.h2 c.hg c.hx) c.hlam) (hasDerivAt_zGap c)

/-- **Zero-curvature / integrability** of the Block 3 `ε`-form connection: `∂_a Ω'_b = ∂_b Ω'_a`
for all 6 variable pairs `(a, b)` among `{ŵ₁, ŵ₂, γ, x}`. -/
theorem block3Omega_zero_curvature {w₁ w₂ γ x : ℂ}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (hkp : kPerpSq w₁ w₂ γ ≠ 0)
    (hlam : lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane)
    (hLam : (γ ^ 2 - 1) * lambdaVar w₁ w₂ γ x ∈ Complex.slitPlane) :
    deriv (fun t ↦ block3OmegaW2 t w₂ γ x) w₁ = deriv (fun t ↦ block3OmegaW1 w₁ t γ x) w₂ ∧
    deriv (fun t ↦ block3OmegaGamma t w₂ γ x) w₁ = deriv (fun t ↦ block3OmegaW1 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ block3OmegaX t w₂ γ x) w₁ = deriv (fun t ↦ block3OmegaW1 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ block3OmegaGamma w₁ t γ x) w₂ = deriv (fun t ↦ block3OmegaW2 w₁ w₂ t x) γ ∧
    deriv (fun t ↦ block3OmegaX w₁ t γ x) w₂ = deriv (fun t ↦ block3OmegaW2 w₁ w₂ γ t) x ∧
    deriv (fun t ↦ block3OmegaX w₁ w₂ t x) γ = deriv (fun t ↦ block3OmegaGamma w₁ w₂ γ t) x := by
  have hlam0 := Complex.slitPlane_ne_zero hlam
  have hkp' : kPerpSq w₂ w₁ γ ≠ 0 := by rwa [kPerpSq_symm]
  have hlam' : lambdaVar w₂ w₁ γ x ≠ 0 := by rwa [lambdaVar_symm]
  have hLam' : (γ ^ 2 - 1) * lambdaVar w₂ w₁ γ x ∈ Complex.slitPlane := by rwa [lambdaVar_symm]
  have hg2 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hLam)
  have h1g2 : 1 - γ ^ 2 ≠ 0 := fun h ↦ hg2 (by linear_combination -h)
  let c (a : ℂ) {t : ℂ} : HasDerivAt (fun _ : ℂ ↦ a) 0 t := hasDerivAt_const t a
  let hi (t : ℂ) := hasDerivAt_id' t
  have d1 := hasDerivAt_block3OmegaW1 ⟨c w₂, hi w₁, c γ, c x, hw₂, hw₁, hkp', hlam', hLam'⟩
  have d2 := hasDerivAt_block3OmegaW1 ⟨c w₁, hi w₂, c γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d3 := hasDerivAt_block3OmegaGamma ⟨hi w₁, c w₂, c γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d4 := hasDerivAt_block3OmegaW1 ⟨c w₁, c w₂, hi γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d5 := hasDerivAt_block3OmegaX ⟨hi w₁, c w₂, c γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d6 := hasDerivAt_block3OmegaW1 ⟨c w₁, c w₂, c γ, hi x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d7 := hasDerivAt_block3OmegaGamma ⟨c w₁, hi w₂, c γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d8 := hasDerivAt_block3OmegaW1 ⟨c w₂, c w₁, hi γ, c x, hw₂, hw₁, hkp', hlam', hLam'⟩
  have d9 := hasDerivAt_block3OmegaX ⟨c w₁, hi w₂, c γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d10 := hasDerivAt_block3OmegaW1 ⟨c w₂, c w₁, c γ, hi x, hw₂, hw₁, hkp', hlam', hLam'⟩
  have d11 := hasDerivAt_block3OmegaX ⟨c w₁, c w₂, hi γ, c x, hw₁, hw₂, hkp, hlam0, hLam⟩
  have d12 := hasDerivAt_block3OmegaGamma ⟨c w₁, c w₂, c γ, hi x, hw₁, hw₂, hkp, hlam0, hLam⟩
  rw [zGap_symm w₁ w₂ γ x] at d1 d8 d10; simp only [block3OmegaW2_eq_swap]
  refine ⟨(d1.deriv.trans ?_).trans d2.deriv.symm, (d3.deriv.trans ?_).trans d4.deriv.symm,
    (d5.deriv.trans ?_).trans d6.deriv.symm, (d7.deriv.trans ?_).trans d8.deriv.symm,
    (d9.deriv.trans ?_).trans d10.deriv.symm, (d11.deriv.trans ?_).trans d12.deriv.symm⟩ <;>
    refine block3MatDeriv_eq_of ?_ ?_ (by
      dsimp only [block3Kc, block3B_w2, block3B_w1, block3B_gamma, block3B_x]
      field_simp [hw₁, hw₂, hkp, hkp', hlam0, hlam']; dsimp only [lambdaVar, kPerpSq]; ring)
  all_goals
    dsimp only [dA_w1, dB_w1, dA_gam, dB_gam, gDlam, gDkp]
    field_simp [hw₁, hw₂, hkp, hkp', hlam0, hlam', hg2, h1g2]
    dsimp only [lambdaVar, kPerpSq]; ring

end Block3

end

end Papers.arxiv_2510_26874
