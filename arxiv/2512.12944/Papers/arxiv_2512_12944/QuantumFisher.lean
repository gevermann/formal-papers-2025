module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuyuki Yoshida, "Intrinsic Geometry of
   Operational Contexts: A Riemannian-Style Framework for Quantum Channels", arXiv:2512.12944
   (v1), https://arxiv.org/abs/2512.12944. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12944.SLayer
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantum Fisher Metrics and Relative-Entropy Hessians (`arXiv:2512.12944v1`, §§4.3, 7.2)

Formalizes Section 4.3 (Definition 4.5, eq. (4.4) `\label{eq:F-from-entropy}`, Proposition 4.6)
and Section 7.2 (Definition 7.4, eq. (7.1) `\label{eq:info-F}`, and Proposition 7.5) of Kazuyuki
Yoshida, *Intrinsic Geometry of Operational Contexts: A Riemannian-Style Framework for Quantum
Channels* (`arXiv:2512.12944v1`), under standard Lean axioms.

## Main declarations

- **Information-geometric self-preservation functional** (`entropySelfPreservation`,
  `entropySelfPreservation_def`, `entropySelfPreservation_self`,
  `entropySelfPreservation_nonneg`):
  `F(θ) = D(ρ(θ) ‖ ρ(θ⋆))` realized via `Matrix.relativeEntropy` and `EReal.toReal`.
- **Symmetric Logarithmic Derivative (SLD) and SLD Fisher metric**
  (`IsSymmetricLogarithmicDerivative`, `sldOperator`,
  `isSymmetricLogarithmicDerivative_sldOperator`, `isSymmetricLogarithmicDerivative_unique`,
  `sldMetric`, `sldMetric_eq_re_trace`, `sldMetric_symm`, `sldMetric_posSemidef`,
  `sldMetric_eigenbasis_sum`).
- **Kubo–Mori–Bogoliubov (KMB) quantum Fisher metric and Proposition 4.6** (`kmbMetric`,
  `kmbMetric_eq_trace_daleckiiKrein`, `kmbMetric_symm`, `kmbMetric_posSemidef`, `kmbMetric_pos`,
  `relativeEntropy_hessian_eq_kmb`): proves without any commutativity assumption that the
  intrinsic Hessian metric of `θ ↦ D(ρ(θ) ‖ ρ(θ⋆))` at `θ⋆` equals the KMB quantum Fisher
  information metric `Re Tr((D log)(ρ(θ⋆))[∂_i ρ] · ∂_j ρ)`.
- **Petz monotone metric comparison and commuting SLD corollary** (`kmbMetric_ge_sld`,
  `kmbMetric_eq_sld_of_commute`, `relativeEntropy_hessian_eq_sld_of_commute`): proves the Petz
  inequality `g^{SLD} ≤ g^{KMB}` and shows equality whenever tangent perturbations commute with
  `ρ(θ⋆)`, yielding the SLD formula `g_{ij} = Re Tr(ρ(θ⋆) L_i L_j)`.
- **Classical Fisher information limit (Proposition 7.5)** (`classicalFisherLimit_hessian`,
  `classicalFisherLimit_hessian_diagonal`): for any fixed orthonormal basis `U` and smooth
  positive probability family `p`, the relative-entropy Hessian of `θ ↦ U diag(p_θ) Uᴴ` equals
  the classical Fisher information matrix `∑_x p_{θ⋆}(x) ∂_i log p_θ(x) ∂_j log p_θ(x)`.

## Source correspondence

`Yoshida_geometry_2025-12-15.tex` (`arXiv:2512.12944v1`):
- Section 4.3, Definition 4.5 (`\label{eq:F-from-entropy}`): `entropySelfPreservation*`.
- Section 4.3, Proposition 4.6: `IsSymmetricLogarithmicDerivative*`, `sldOperator`, `sldMetric*`,
  `kmbMetric*`, `relativeEntropy_hessian_eq_kmb`, `kmbMetric_ge_sld`,
  `kmbMetric_eq_sld_of_commute`, `relativeEntropy_hessian_eq_sld_of_commute`.
- Section 7.2, Definition 7.4 (`\label{eq:info-F}`) and Proposition 7.5:
  `classicalFisherLimit_hessian`, `classicalFisherLimit_hessian_diagonal`.
-/

public section

open scoped Matrix MatrixOrder ComplexOrder

namespace Papers.arxiv_2512_12944

/-! ### Private Algebraic, Spectral, and Calculus Helpers -/

section PrivateHelpers

variable {n : Type*} [Fintype n]

private lemma eigUnitary_conj_mul [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ) = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma eigUnitary_mul_conj [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix n n ℂ) * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self hA.eigenvectorUnitary

private lemma spectral_decomp [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun a : n ↦ (hA.eigenvalues a : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem

private lemma conj_unitary_mul_conj [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1)
    (A B : Matrix n n ℂ) :
    U * A * Uᴴ * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  calc
    U * A * Uᴴ * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma isHermitian_conj_by (U : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (Uᴴ * X * U).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

private lemma isHermitian_conj_left (U : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (U * X * Uᴴ).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

private lemma isHermitian_half_anticomm {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((1 / 2 : ℂ) • (A * B + B * A)).IsHermitian := by
  have hsum : (A * B + B * A).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hA.eq, hB.eq, add_comm]
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsum.eq]
  congr 1
  norm_num

private lemma trace_conj_mul_eq (U A B : Matrix n n ℂ) :
    (U * A * Uᴴ * B).trace = (A * (Uᴴ * B * U)).trace := by
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma dslope_log_comm (a b : ℝ) : dslope Real.log a b = dslope Real.log b a := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  · rw [dslope_of_ne Real.log hne.symm, dslope_of_ne Real.log hne, slope_comm]

private lemma dslope_log_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < dslope Real.log a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [dslope_of_ne Real.log hab.ne', slope_def_field]
    exact div_pos (sub_pos.mpr (Real.log_lt_log ha hab)) (sub_pos.mpr hab)
  · rw [dslope_same, Real.deriv_log]; exact inv_pos.mpr ha
  · rw [dslope_log_comm, dslope_of_ne Real.log hba.ne', slope_def_field]
    exact div_pos (sub_pos.mpr (Real.log_lt_log hb hba)) (sub_pos.mpr hba)

private lemma two_div_add_le_dslope_log_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 / (a + b) ≤ dslope Real.log a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [dslope_same, Real.deriv_log]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    norm_num
  · have hb : 0 < b := ha.trans hlt
    rw [dslope_of_ne Real.log hlt.ne', slope_def_field,
      div_le_div_iff₀ (add_pos ha hb) (sub_pos.mpr hlt)]
    set x : ℝ := b / a
    have hx1 : 1 ≤ x := (one_le_div ha).mpr hab
    let g : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
    have hg_deriv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (t⁻¹ - 4 / (t + 1) ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hnum : HasDerivAt (fun u : ℝ ↦ 2 * (u - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := (hasDerivAt_id t).add_const 1
      have hdiv := hnum.div hden (by linarith : t + 1 ≠ 0)
      rw [show (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 = 4 / (t + 1) ^ 2 by ring] at hdiv
      exact (Real.hasDerivAt_log ht_pos.ne').sub hdiv
    have hg_mono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ))
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : 1 ≤ t := interior_subset ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht'
      have ht1_pos : 0 < t + 1 := by linarith
      rw [(hg_deriv t ht').deriv,
        show t⁻¹ - 4 / (t + 1) ^ 2 = (t - 1) ^ 2 / (t * (t + 1) ^ 2) by
          field_simp [ht_pos.ne', ht1_pos.ne']; ring]
      positivity
    have hg0 : g 1 ≤ g x := hg_mono le_rfl hx1 hx1
    have hlogx : 2 * (x - 1) / (x + 1) ≤ Real.log x := by
      rw [show g 1 = 0 by simp [g]] at hg0
      exact sub_nonneg.mp hg0
    have hquot : 2 * (x - 1) / (x + 1) = 2 * (b - a) / (a + b) := by
      simp only [x]
      have ha0 : a ≠ 0 := ha.ne'
      have hab0 : a + b ≠ 0 := (add_pos ha hb).ne'
      field_simp [ha0, hab0]; ring
    rw [Real.log_div hb.ne' ha.ne', hquot] at hlogx
    exact (div_le_iff₀ (add_pos ha hb)).mp hlogx

private lemma two_div_add_le_dslope_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 / (a + b) ≤ dslope Real.log a b := by
  rcases le_total a b with hab | hba
  · exact two_div_add_le_dslope_log_of_le ha hab
  · rw [add_comm a b, dslope_log_comm]; exact two_div_add_le_dslope_log_of_le hb hba

private def traceCLM : Matrix n n ℂ →L[ℝ] ℂ where
  toFun := Matrix.trace
  map_add' := Matrix.trace_add
  map_smul' _ _ := by simp [Complex.real_smul]
  cont := by
    change Continuous (fun A : Matrix n n ℂ ↦ ∑ i : n, A i i)
    fun_prop

private noncomputable def reTraceMulCLM : Matrix n n ℂ →L[ℝ] (Matrix n n ℂ →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun Y ↦ RCLike.re (X * Y).trace
            map_add' := fun Y₁ Y₂ ↦ by simp [Matrix.mul_add]
            map_smul' := fun r Y ↦ by simp [Complex.real_smul] }
      map_add' := fun X₁ X₂ ↦ ContinuousLinearMap.ext fun Y ↦ by simp [Matrix.add_mul]
      map_smul' := fun r X ↦ ContinuousLinearMap.ext fun Y ↦ by simp [Complex.real_smul] }

private lemma reTraceMulCLM_apply (X Y : Matrix n n ℂ) :
    reTraceMulCLM X Y = RCLike.re (X * Y).trace := rfl

private lemma isHermitian_fderiv_of_isHermitian {m : Type*} [Finite m] {k : ℕ}
    {ρ : EuclideanSpace ℝ (Fin k) → Matrix m m ℂ}
    (hρ_herm : ∀ θ, (ρ θ).IsHermitian) {θ : EuclideanSpace ℝ (Fin k)}
    (hdiff : DifferentiableAt ℝ ρ θ) (v : EuclideanSpace ℝ (Fin k)) :
    (fderiv ℝ ρ θ v).IsHermitian := by
  let _ : Fintype m := Fintype.ofFinite m
  classical
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  let starCLM : Matrix m m ℂ →L[ℝ] Matrix m m ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r X ↦ by ext a b; simp [Complex.real_smul] }
  have hcomp : starCLM ∘ ρ = ρ := by
    ext x a b; exact congr_fun (congr_fun (hρ_herm x).eq a) b
  have hfd : HasFDerivAt (starCLM ∘ ρ) (starCLM.comp (fderiv ℝ ρ θ)) θ :=
    starCLM.hasFDerivAt.comp θ hdiff.hasFDerivAt
  rw [hcomp] at hfd
  exact congr_arg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] Matrix m m ℂ ↦ L v)
    (hfd.unique hdiff.hasFDerivAt)

private lemma trace_fderiv_eq_zero_of_trace_const {k : ℕ}
    {ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ}
    {c : ℂ} (htr : ∀ θ, (ρ θ).trace = c) {θ : EuclideanSpace ℝ (Fin k)}
    (hdiff : DifferentiableAt ℝ ρ θ) (v : EuclideanSpace ℝ (Fin k)) :
    (fderiv ℝ ρ θ v).trace = 0 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcomp : (traceCLM (n := n)) ∘ ρ = fun _ ↦ c := by ext x; exact htr x
  have hfd : HasFDerivAt ((traceCLM (n := n)) ∘ ρ)
      ((traceCLM (n := n)).comp (fderiv ℝ ρ θ)) θ :=
    (traceCLM (n := n)).hasFDerivAt.comp θ hdiff.hasFDerivAt
  rw [hcomp] at hfd
  exact congr_arg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℂ ↦ L v)
    (hfd.unique (hasFDerivAt_const c θ))

private lemma hasFDerivAt_selfAdjoint_lift {m : Type*} [Finite m] {k : ℕ}
    {ρ : EuclideanSpace ℝ (Fin k) → Matrix m m ℂ}
    (hρ_herm : ∀ θ, (ρ θ).IsHermitian) {θ : EuclideanSpace ℝ (Fin k)}
    (hdiff : DifferentiableAt ℝ ρ θ) :
    let ρSA : EuclideanSpace ℝ (Fin k) → selfAdjoint (Matrix m m ℂ) :=
      fun x ↦ ⟨ρ x, Matrix.isHermitian_iff_isSelfAdjoint.mp (hρ_herm x)⟩
    let dρSA : EuclideanSpace ℝ (Fin k) →L[ℝ] selfAdjoint (Matrix m m ℂ) :=
      { toFun := fun v ↦
          ⟨fderiv ℝ ρ θ v,
            Matrix.isHermitian_iff_isSelfAdjoint.mp
              (isHermitian_fderiv_of_isHermitian hρ_herm hdiff v)⟩
        map_add' := fun u v ↦ Subtype.ext (map_add (fderiv ℝ ρ θ) u v)
        map_smul' := fun r v ↦ Subtype.ext (map_smul (fderiv ℝ ρ θ) r v)
        cont := (fderiv ℝ ρ θ).continuous.subtype_mk _ }
    HasFDerivAt ρSA dρSA θ := by
  let _ : Fintype m := Fintype.ofFinite m
  classical
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  intro ρSA dρSA
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards
    [Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt) hc]
    with h hh
  exact hh

private lemma spectrum_subset_Ioi_of_posDef [DecidableEq n] {A : Matrix n n ℂ} (hA : A.PosDef) :
    spectrum ℝ A ⊆ Set.Ioi (0 : ℝ) := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  exact hA.eigenvalues_pos i

end PrivateHelpers

/-! ### Definitions 4.5 & 7.4: Relative-Entropy Self-Preservation Functional -/

section EntropySelfPreservation

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- Information-geometric self-preservation functional `F(θ) = D(ρ(θ) ‖ ρ(θ⋆))`, realized as a
real-valued functional via `Matrix.relativeEntropy` and `EReal.toReal`. -/
noncomputable def entropySelfPreservation
    (ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ)
    (θStar θ : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (Matrix.relativeEntropy (ρ θ) (ρ θStar)).toReal

theorem entropySelfPreservation_def
    (ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ)
    (θStar θ : EuclideanSpace ℝ (Fin k)) :
    entropySelfPreservation ρ θStar θ =
      (Matrix.relativeEntropy (ρ θ) (ρ θStar)).toReal := by rfl

@[simp]
theorem entropySelfPreservation_self
    (ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ)
    (θStar : EuclideanSpace ℝ (Fin k)) :
    entropySelfPreservation ρ θStar θStar = 0 := by
  simp [entropySelfPreservation_def, Matrix.relativeEntropy_self]

theorem entropySelfPreservation_nonneg
    {ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ}
    {θStar θ : EuclideanSpace ℝ (Fin k)}
    (hρ : (ρ θ).IsDensityMatrix) (hρStar : (ρ θStar).IsDensityMatrix) :
    0 ≤ entropySelfPreservation ρ θStar θ := by
  rw [entropySelfPreservation_def]
  exact EReal.toReal_nonneg (Matrix.IsDensityMatrix.relativeEntropy_nonneg hρ hρStar)

end EntropySelfPreservation

/-! ### Symmetric Logarithmic Derivative (SLD) and SLD Fisher Metric -/

section SLDMetric

variable {n : Type*} [Fintype n]

/-- A Hermitian matrix `L` is a *Symmetric Logarithmic Derivative (SLD)* of a perturbation `dρ` at
a state `ρ₀` if `dρ = (1 / 2) (ρ₀ L + L ρ₀)`. -/
def IsSymmetricLogarithmicDerivative (ρ₀ dρ L : Matrix n n ℂ) : Prop :=
  L.IsHermitian ∧ dρ = (1 / 2 : ℂ) • (ρ₀ * L + L * ρ₀)

theorem isSymmetricLogarithmicDerivative_def (ρ₀ dρ L : Matrix n n ℂ) :
    IsSymmetricLogarithmicDerivative ρ₀ dρ L =
      (L.IsHermitian ∧ dρ = (1 / 2 : ℂ) • (ρ₀ * L + L * ρ₀)) := by rfl

@[simp]
theorem isSymmetricLogarithmicDerivative_iff {ρ₀ dρ L : Matrix n n ℂ} :
    IsSymmetricLogarithmicDerivative ρ₀ dρ L ↔
      L.IsHermitian ∧ dρ = (1 / 2 : ℂ) • (ρ₀ * L + L * ρ₀) := by exact Iff.rfl

/-- Uniqueness of the Symmetric Logarithmic Derivative at a faithful state `ρ₀`. -/
theorem isSymmetricLogarithmicDerivative_unique {ρ₀ dρ L₁ L₂ : Matrix n n ℂ}
    (hρ₀ : ρ₀.PosDef)
    (h₁ : IsSymmetricLogarithmicDerivative ρ₀ dρ L₁)
    (h₂ : IsSymmetricLogarithmicDerivative ρ₀ dρ L₂) :
    L₁ = L₂ := by
  classical
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal (fun a : n ↦ (hH.eigenvalues a : ℂ))
  have hU1 : Uᴴ * U = 1 := eigUnitary_conj_mul hH
  have hU2 : U * Uᴴ = 1 := eigUnitary_mul_conj hH
  have hsum : ρ₀ * (L₁ - L₂) + (L₁ - L₂) * ρ₀ = 0 := by
    have h2 : ρ₀ * L₁ + L₁ * ρ₀ = ρ₀ * L₂ + L₂ * ρ₀ :=
      smul_right_injective (Matrix n n ℂ) (by norm_num : (1 / 2 : ℂ) ≠ 0) (h₁.2.symm.trans h₂.2)
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc
      ρ₀ * L₁ - ρ₀ * L₂ + (L₁ * ρ₀ - L₂ * ρ₀)
        = (ρ₀ * L₁ + L₁ * ρ₀) - (ρ₀ * L₂ + L₂ * ρ₀) := by abel
      _ = 0 := sub_eq_zero.mpr h2
  set Y : Matrix n n ℂ := Uᴴ * (L₁ - L₂) * U
  have hDY : D * Y + Y * D = 0 := by
    have hconj : Uᴴ * (ρ₀ * (L₁ - L₂) + (L₁ - L₂) * ρ₀) * U = 0 := by
      rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, spectral_decomp hH] at hconj
    have t1 : Uᴴ * (U * D * Uᴴ * (L₁ - L₂)) * U = D * Y := by
      calc
        Uᴴ * (U * D * Uᴴ * (L₁ - L₂)) * U = (Uᴴ * U) * D * (Uᴴ * (L₁ - L₂) * U) := by
          simp only [Matrix.mul_assoc]
        _ = D * Y := by rw [hU1, Matrix.one_mul]
    have t2 : Uᴴ * ((L₁ - L₂) * (U * D * Uᴴ)) * U = Y * D := by
      calc
        Uᴴ * ((L₁ - L₂) * (U * D * Uᴴ)) * U = (Uᴴ * (L₁ - L₂) * U) * D * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
        _ = Y * D := by rw [hU1, Matrix.mul_one]
    rw [t1, t2] at hconj; exact hconj
  have hY0 : Y = 0 := by
    ext a b
    have hab := congr_fun (congr_fun hDY a) b
    simp only [D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.zero_apply] at hab
    have hfac : ((hH.eigenvalues a + hH.eigenvalues b : ℝ) : ℂ) * Y a b = 0 := by
      push_cast; linear_combination hab
    exact (mul_eq_zero.mp hfac).resolve_left
      (Complex.ofReal_ne_zero.mpr (add_pos (hρ₀.eigenvalues_pos a) (hρ₀.eigenvalues_pos b)).ne')
  refine sub_eq_zero.mp ?_
  calc
    L₁ - L₂ = (U * Uᴴ) * (L₁ - L₂) * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    _ = U * Y * Uᴴ := by simp only [Y, Matrix.mul_assoc]
    _ = 0 := by rw [hY0, Matrix.mul_zero, Matrix.zero_mul]

variable [DecidableEq n]

/-- Explicit eigenbasis construction of the Symmetric Logarithmic Derivative at a faithful state
`ρ₀` (`hρ₀ : ρ₀.PosDef`): in the eigenbasis `U` of `ρ₀` with positive eigenvalues `λ`,
`(Uᴴ L U)_{ab} = (2 / (λ_a + λ_b)) (Uᴴ dρ U)_{ab}`. -/
noncomputable def sldOperator (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef) (dρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  let hH := hρ₀.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  U * (Matrix.of fun a b ↦
    ((2 / (hH.eigenvalues a + hH.eigenvalues b) : ℝ) : ℂ) * (Uᴴ * dρ * U) a b) * Uᴴ

private lemma conj_sldOperator_apply (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    (dρ : Matrix n n ℂ) (a b : n) :
    let hH := hρ₀.isHermitian
    let U : Matrix n n ℂ := hH.eigenvectorUnitary
    (Uᴴ * sldOperator ρ₀ hρ₀ dρ * U) a b =
      ((2 / (hH.eigenvalues a + hH.eigenvalues b) : ℝ) : ℂ) * (Uᴴ * dρ * U) a b := by
  intro hH U
  have h1 : Uᴴ * U = 1 := eigUnitary_conj_mul hH
  have heq : Uᴴ * sldOperator ρ₀ hρ₀ dρ * U =
      Matrix.of fun i j ↦
        ((2 / (hH.eigenvalues i + hH.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * dρ * U) i j := by
    simp only [sldOperator, U]
    calc
      Uᴴ * (U * (Matrix.of fun i j ↦
          ((2 / (hH.eigenvalues i + hH.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * dρ * U) i j) * Uᴴ) * U
        = (Uᴴ * U) * (Matrix.of fun i j ↦
          ((2 / (hH.eigenvalues i + hH.eigenvalues j) : ℝ) : ℂ) * (Uᴴ * dρ * U) i j) *
            (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  rw [heq]; rfl

/-- For any Hermitian tangent perturbation `dρ` at a faithful state `ρ₀`, `sldOperator ρ₀ hρ₀ dρ`
satisfies the SLD defining equation. -/
theorem isSymmetricLogarithmicDerivative_sldOperator (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) :
    IsSymmetricLogarithmicDerivative ρ₀ dρ (sldOperator ρ₀ hρ₀ dρ) := by
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  set M : Matrix n n ℂ := Matrix.of fun a b ↦
    ((2 / (hH.eigenvalues a + hH.eigenvalues b) : ℝ) : ℂ) * (Uᴴ * dρ * U) a b
  have hU1 : Uᴴ * U = 1 := eigUnitary_conj_mul hH
  have hU2 : U * Uᴴ = 1 := eigUnitary_mul_conj hH
  have hX_herm : (Uᴴ * dρ * U).IsHermitian := isHermitian_conj_by U hdρ
  have hM_herm : M.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hXab : star ((Uᴴ * dρ * U) b a) = (Uᴴ * dρ * U) a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hX_herm.eq a) b
    rw [Complex.star_def] at hXab
    rw [hXab, add_comm (hH.eigenvalues b) (hH.eigenvalues a), mul_comm]
  refine ⟨isHermitian_conj_left U hM_herm, ?_⟩
  set D : Matrix n n ℂ := Matrix.diagonal (fun a : n ↦ (hH.eigenvalues a : ℂ))
  have hDM : D * M + M * D = (2 : ℂ) • (Uᴴ * dρ * U) := by
    ext a b
    simp only [D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, M, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hne : ((hH.eigenvalues a + hH.eigenvalues b : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (add_pos (hρ₀.eigenvalues_pos a) (hρ₀.eigenvalues_pos b)).ne'
    push_cast at hne ⊢
    field_simp [hne]
  change dρ = (1 / 2 : ℂ) • (ρ₀ * (U * M * Uᴴ) + (U * M * Uᴴ) * ρ₀)
  rw [spectral_decomp hH, conj_unitary_mul_conj hU1 D M, conj_unitary_mul_conj hU1 M D,
    ← Matrix.add_mul, ← Matrix.mul_add, hDM, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num
  calc
    dρ = 1 * dρ * 1 := by simp
    _ = (U * Uᴴ) * dρ * (U * Uᴴ) := by rw [hU2]
    _ = U * (Uᴴ * dρ * U) * Uᴴ := by simp only [Matrix.mul_assoc]

/-- The SLD (Bures–Helstrom) quantum Fisher information metric at a faithful state `ρ₀`:
`g^{SLD}_{ρ₀}(dρ₁, dρ₂) = Re Tr(ρ₀ L₁ L₂)`. -/
noncomputable def sldMetric (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    (dρ₁ dρ₂ : Matrix n n ℂ) : ℝ :=
  RCLike.re (ρ₀ * sldOperator ρ₀ hρ₀ dρ₁ * sldOperator ρ₀ hρ₀ dρ₂).trace

theorem sldMetric_def (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef) (dρ₁ dρ₂ : Matrix n n ℂ) :
    sldMetric ρ₀ hρ₀ dρ₁ dρ₂ =
      RCLike.re (ρ₀ * sldOperator ρ₀ hρ₀ dρ₁ * sldOperator ρ₀ hρ₀ dρ₂).trace := by rfl

/-- Evaluation of `sldMetric` using any SLD operators `L₁, L₂` for `dρ₁, dρ₂`. -/
theorem sldMetric_eq_re_trace (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ₁ dρ₂ L₁ L₂ : Matrix n n ℂ}
    (h₁ : IsSymmetricLogarithmicDerivative ρ₀ dρ₁ L₁)
    (h₂ : IsSymmetricLogarithmicDerivative ρ₀ dρ₂ L₂) :
    sldMetric ρ₀ hρ₀ dρ₁ dρ₂ = RCLike.re (ρ₀ * L₁ * L₂).trace := by
  have hd₁ : dρ₁.IsHermitian := h₁.2.symm ▸ isHermitian_half_anticomm hρ₀.isHermitian h₁.1
  have hd₂ : dρ₂.IsHermitian := h₂.2.symm ▸ isHermitian_half_anticomm hρ₀.isHermitian h₂.1
  have hL₁ : sldOperator ρ₀ hρ₀ dρ₁ = L₁ :=
    isSymmetricLogarithmicDerivative_unique hρ₀
      (isSymmetricLogarithmicDerivative_sldOperator ρ₀ hρ₀ hd₁) h₁
  have hL₂ : sldOperator ρ₀ hρ₀ dρ₂ = L₂ :=
    isSymmetricLogarithmicDerivative_unique hρ₀
      (isSymmetricLogarithmicDerivative_sldOperator ρ₀ hρ₀ hd₂) h₂
  rw [sldMetric_def, hL₁, hL₂]

/-- Symmetry of the SLD quantum Fisher metric on Hermitian tangent matrices. -/
theorem sldMetric_symm (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ₁ dρ₂ : Matrix n n ℂ} (hdρ₁ : dρ₁.IsHermitian) (hdρ₂ : dρ₂.IsHermitian) :
    sldMetric ρ₀ hρ₀ dρ₁ dρ₂ = sldMetric ρ₀ hρ₀ dρ₂ dρ₁ := by
  set L₁ := sldOperator ρ₀ hρ₀ dρ₁
  set L₂ := sldOperator ρ₀ hρ₀ dρ₂
  have hL₁ : L₁.IsHermitian := (isSymmetricLogarithmicDerivative_sldOperator ρ₀ hρ₀ hdρ₁).1
  have hL₂ : L₂.IsHermitian := (isSymmetricLogarithmicDerivative_sldOperator ρ₀ hρ₀ hdρ₂).1
  have hconj : star (ρ₀ * L₁ * L₂).trace = (ρ₀ * L₂ * L₁).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hL₂.eq, hL₁.eq, hρ₀.isHermitian.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      Matrix.trace_mul_cycle]
  rw [sldMetric_def, sldMetric_def, ← RCLike.conj_re (ρ₀ * L₁ * L₂).trace,
    ← RCLike.star_def, hconj]

/-- Eigenbasis expansion of the SLD quantum Fisher metric on Hermitian perturbations:
`g^{SLD}_{ρ₀}(dρ₁, dρ₂) = ∑_{a, b} (2 / (λ_a + λ_b)) Re((Uᴴ dρ₁ U)_{ab} (Uᴴ dρ₂ U)_{ba})`. -/
theorem sldMetric_eigenbasis_sum (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ₁ dρ₂ : Matrix n n ℂ} (hdρ₁ : dρ₁.IsHermitian) (hdρ₂ : dρ₂.IsHermitian) :
    sldMetric ρ₀ hρ₀ dρ₁ dρ₂ =
      let hH := hρ₀.isHermitian
      let U : Matrix n n ℂ := hH.eigenvectorUnitary
      ∑ a : n, ∑ b : n,
        (2 / (hH.eigenvalues a + hH.eigenvalues b)) *
          RCLike.re ((Uᴴ * dρ₁ * U) a b * (Uᴴ * dρ₂ * U) b a) := by
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  set L₁ := sldOperator ρ₀ hρ₀ dρ₁
  set L₂ := sldOperator ρ₀ hρ₀ dρ₂
  have hsld₁ := isSymmetricLogarithmicDerivative_sldOperator ρ₀ hρ₀ hdρ₁
  have hsld₂ := isSymmetricLogarithmicDerivative_sldOperator ρ₀ hρ₀ hdρ₂
  have hconj : star (ρ₀ * L₁ * L₂).trace = (L₁ * ρ₀ * L₂).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hsld₂.1.eq, hsld₁.1.eq, hH.eq, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      Matrix.trace_mul_cycle]
  have hre_eq : RCLike.re (dρ₁ * L₂).trace = sldMetric ρ₀ hρ₀ dρ₁ dρ₂ := by
    conv_lhs => rw [hsld₁.2]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      show ((1 / 2 : ℂ) • ((ρ₀ * L₁ * L₂).trace + (L₁ * ρ₀ * L₂).trace)) =
        ((1 / 2 : ℝ) : ℂ) * ((ρ₀ * L₁ * L₂).trace + (L₁ * ρ₀ * L₂).trace) by
        simp [smul_eq_mul]]
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.add_re]
    have hre_conj : (L₁ * ρ₀ * L₂).trace.re = (ρ₀ * L₁ * L₂).trace.re := by
      rw [← hconj, Complex.star_def, Complex.conj_re]
    rw [hre_conj, sldMetric_def, RCLike.re_to_complex]
    ring
  rw [← hre_eq]
  have hU2 : U * Uᴴ = 1 := eigUnitary_mul_conj hH
  set X₁ : Matrix n n ℂ := Uᴴ * dρ₁ * U
  set Y₂ : Matrix n n ℂ := Uᴴ * L₂ * U
  have htr : (dρ₁ * L₂).trace = (X₁ * Y₂).trace := by
    calc
      (dρ₁ * L₂).trace = (U * Uᴴ * dρ₁ * (U * Uᴴ) * L₂).trace := by rw [hU2]; simp
      _ = (U * X₁ * Uᴴ * L₂).trace := by simp only [X₁, Matrix.mul_assoc]
      _ = (X₁ * Y₂).trace := trace_conj_mul_eq U X₁ L₂
  rw [htr]
  conv_lhs => simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hL₂ba : Y₂ b a =
      ((2 / (hH.eigenvalues b + hH.eigenvalues a) : ℝ) : ℂ) * (Uᴴ * dρ₂ * U) b a :=
    conj_sldOperator_apply ρ₀ hρ₀ dρ₂ b a
  rw [hL₂ba, add_comm (hH.eigenvalues b) (hH.eigenvalues a),
    show X₁ a b *
        (((2 / (hH.eigenvalues a + hH.eigenvalues b) : ℝ) : ℂ) * (Uᴴ * dρ₂ * U) b a) =
      ((2 / (hH.eigenvalues a + hH.eigenvalues b) : ℝ) : ℂ) *
        (X₁ a b * (Uᴴ * dρ₂ * U) b a) by ring,
    RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]

/-- Diagonal eigenbasis form of `sldMetric`:
`g^{SLD}_{ρ₀}(dρ, dρ) = ∑_{a, b} (2 / (λ_a + λ_b)) ‖(Uᴴ dρ U)_{ab}‖²`. -/
theorem sldMetric_self_eigenbasis_sum (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) :
    sldMetric ρ₀ hρ₀ dρ dρ =
      let hH := hρ₀.isHermitian
      let U : Matrix n n ℂ := hH.eigenvectorUnitary
      ∑ a : n, ∑ b : n,
        (2 / (hH.eigenvalues a + hH.eigenvalues b)) * ‖(Uᴴ * dρ * U) a b‖ ^ 2 := by
  rw [sldMetric_eigenbasis_sum ρ₀ hρ₀ hdρ hdρ]
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  have hX : (Uᴴ * dρ * U).IsHermitian := isHermitian_conj_by U hdρ
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hba : (Uᴴ * dρ * U) b a = star ((Uᴴ * dρ * U) a b) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hX.eq b) a).symm
  rw [hba, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Positive semidefiniteness of the SLD quantum Fisher metric on Hermitian perturbations. -/
theorem sldMetric_posSemidef (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) :
    0 ≤ sldMetric ρ₀ hρ₀ dρ dρ := by
  rw [sldMetric_self_eigenbasis_sum ρ₀ hρ₀ hdρ]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  have hpos : 0 < hρ₀.isHermitian.eigenvalues a + hρ₀.isHermitian.eigenvalues b :=
    add_pos (hρ₀.eigenvalues_pos a) (hρ₀.eigenvalues_pos b)
  positivity

end SLDMetric

/-! ### Kubo–Mori–Bogoliubov (KMB) Metric and Proposition 4.6 (General Non-Commuting Case) -/

section KMBMetric

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Kubo–Mori–Bogoliubov (KMB) quantum Fisher information metric at a faithful state `ρ₀`:
`g^{KMB}_{ρ₀}(dρ₁, dρ₂) = ∑_{a, b} dslope Real.log (λ_a) (λ_b) Re((Uᴴ dρ₁ U)_{ab}
(Uᴴ dρ₂ U)_{ba})`. -/
noncomputable def kmbMetric (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    (dρ₁ dρ₂ : Matrix n n ℂ) : ℝ :=
  let hH := hρ₀.isHermitian
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  ∑ a : n, ∑ b : n,
    dslope Real.log (hH.eigenvalues a) (hH.eigenvalues b) *
      RCLike.re ((Uᴴ * dρ₁ * U) a b * (Uᴴ * dρ₂ * U) b a)

theorem kmbMetric_def (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef) (dρ₁ dρ₂ : Matrix n n ℂ) :
    kmbMetric ρ₀ hρ₀ dρ₁ dρ₂ =
      let hH := hρ₀.isHermitian
      let U : Matrix n n ℂ := hH.eigenvectorUnitary
      ∑ a : n, ∑ b : n,
        dslope Real.log (hH.eigenvalues a) (hH.eigenvalues b) *
          RCLike.re ((Uᴴ * dρ₁ * U) a b * (Uᴴ * dρ₂ * U) b a) := by rfl

/-- Identification of `kmbMetric` with the Daleckii–Krein Fréchet derivative of `cfc Real.log`:
`g^{KMB}_{ρ₀}(dρ₁, dρ₂) = Re Tr((D log)(ρ₀)[dρ₁] · dρ₂)`. -/
theorem kmbMetric_eq_trace_daleckiiKrein (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ₁ dρ₂ : Matrix n n ℂ} (hdρ₁ : dρ₁.IsHermitian) :
    kmbMetric ρ₀ hρ₀ dρ₁ dρ₂ =
      RCLike.re (Matrix.daleckiiKreinCLM Real.log
        ⟨ρ₀, Matrix.isHermitian_iff_isSelfAdjoint.mp hρ₀.isHermitian⟩
        ⟨dρ₁, Matrix.isHermitian_iff_isSelfAdjoint.mp hdρ₁⟩ * dρ₂).trace := by
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  rw [kmbMetric_def, Matrix.daleckiiKreinCLM_apply]
  dsimp only [hH, U]
  rw [trace_conj_mul_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.hadamard_apply,
    Matrix.map_apply, Matrix.dividedDiffMatrix_apply, RCLike.algebraMap_eq_ofReal, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc, RCLike.re_ofReal_mul]

/-- Symmetry of the KMB quantum Fisher metric. -/
theorem kmbMetric_symm (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef) (dρ₁ dρ₂ : Matrix n n ℂ) :
    kmbMetric ρ₀ hρ₀ dρ₁ dρ₂ = kmbMetric ρ₀ hρ₀ dρ₂ dρ₁ := by
  rw [kmbMetric_def, kmbMetric_def]
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  dsimp only [hH, U]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [dslope_log_comm, mul_comm ((Uᴴ * dρ₁ * U) b a) ((Uᴴ * dρ₂ * U) a b)]

/-- Diagonal eigenbasis sum of the KMB quantum Fisher metric on a Hermitian perturbation:
`g^{KMB}_{ρ₀}(dρ, dρ) = ∑_{a, b} dslope Real.log (λ_a) (λ_b) ‖(Uᴴ dρ U)_{ab}‖²`. -/
theorem kmbMetric_self_eq_sum (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) :
    kmbMetric ρ₀ hρ₀ dρ dρ =
      let hH := hρ₀.isHermitian
      let U : Matrix n n ℂ := hH.eigenvectorUnitary
      ∑ a : n, ∑ b : n,
        dslope Real.log (hH.eigenvalues a) (hH.eigenvalues b) * ‖(Uᴴ * dρ * U) a b‖ ^ 2 := by
  rw [kmbMetric_def]
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  have hX : (Uᴴ * dρ * U).IsHermitian := isHermitian_conj_by U hdρ
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hba : (Uᴴ * dρ * U) b a = star ((Uᴴ * dρ * U) a b) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hX.eq b) a).symm
  rw [hba, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Positive semidefiniteness of the KMB quantum Fisher metric on Hermitian perturbations. -/
theorem kmbMetric_posSemidef (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) :
    0 ≤ kmbMetric ρ₀ hρ₀ dρ dρ := by
  rw [kmbMetric_self_eq_sum ρ₀ hρ₀ hdρ]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  have hpos := dslope_log_pos (hρ₀.eigenvalues_pos a) (hρ₀.eigenvalues_pos b)
  positivity

/-- Strict positivity of the KMB quantum Fisher metric on nonzero Hermitian perturbations. -/
theorem kmbMetric_pos (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) (hne : dρ ≠ 0) :
    0 < kmbMetric ρ₀ hρ₀ dρ dρ := by
  rw [kmbMetric_self_eq_sum ρ₀ hρ₀ hdρ]
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := eigUnitary_mul_conj hH
  have hXne : Uᴴ * dρ * U ≠ 0 := fun hzero ↦ hne <| by
    calc
      dρ = (U * Uᴴ) * dρ * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * dρ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  have hex : ∃ a b : n, (Uᴴ * dρ * U) a b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hXne (Matrix.ext fun a b ↦ hall a b)
  obtain ⟨a₀, b₀, hab₀⟩ := hex
  have hterm_pos :
      0 < dslope Real.log (hH.eigenvalues a₀) (hH.eigenvalues b₀) * ‖(Uᴴ * dρ * U) a₀ b₀‖ ^ 2 :=
    mul_pos (dslope_log_pos (hρ₀.eigenvalues_pos a₀) (hρ₀.eigenvalues_pos b₀))
      (pow_pos (norm_pos_iff.mpr hab₀) 2)
  have hrow_pos :
      0 < ∑ b : n, dslope Real.log (hH.eigenvalues a₀) (hH.eigenvalues b) *
        ‖(Uᴴ * dρ * U) a₀ b‖ ^ 2 :=
    Finset.sum_pos' (fun b _ ↦ mul_nonneg
      (dslope_log_pos (hρ₀.eigenvalues_pos a₀) (hρ₀.eigenvalues_pos b)).le (sq_nonneg _))
      ⟨b₀, Finset.mem_univ b₀, hterm_pos⟩
  exact Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg
    (dslope_log_pos (hρ₀.eigenvalues_pos a) (hρ₀.eigenvalues_pos b)).le (sq_nonneg _))
    ⟨a₀, Finset.mem_univ a₀, hrow_pos⟩

private lemma hasFDerivAt_entropySelfPreservation {k : ℕ}
    {ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ}
    (hρ_dm : ∀ θ, (ρ θ).IsDensityMatrix)
    (hρ_pos : ∀ θ, (ρ θ).PosDef)
    (hρ_diff : Differentiable ℝ ρ)
    (θStar θ : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (entropySelfPreservation ρ θStar)
      ((reTraceMulCLM (cfc Real.log (ρ θ) - cfc Real.log (ρ θStar))).comp (fderiv ℝ ρ θ)) θ := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let f : ℝ → ℝ := fun x ↦ x * Real.log x
  let ρSA : EuclideanSpace ℝ (Fin k) → selfAdjoint (Matrix n n ℂ) :=
    fun x ↦ ⟨ρ x, Matrix.isHermitian_iff_isSelfAdjoint.mp (hρ_dm x).isHermitian⟩
  have hF_eq : entropySelfPreservation ρ θStar =
      fun x ↦ RCLike.re (Matrix.traceSpectralFun f (ρSA x)) -
        reTraceMulCLM (cfc Real.log (ρ θStar)) (ρ x) := by
    ext x
    rw [entropySelfPreservation_def, Matrix.relativeEntropy_of_posDef (hρ_pos θStar),
      EReal.toReal_coe, Matrix.mul_sub, Matrix.trace_sub, map_sub]
    have h1 : RCLike.re (ρ x * cfc Real.log (ρ x)).trace =
        RCLike.re (Matrix.traceSpectralFun f (ρSA x)) := by
      have hv := (hρ_dm x).isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
      have hneg : cfc Real.negMulLog (ρ x) = -cfc f (ρ x) := by
        rw [show Real.negMulLog = fun t : ℝ ↦ -f t by ext t; simp [Real.negMulLog, f], cfc_neg]
      rw [Matrix.vonNeumannEntropy_def, hneg, Matrix.trace_neg, map_neg] at hv
      rw [Matrix.traceSpectralFun_def]; linarith
    rw [h1, reTraceMulCLM_apply, Matrix.trace_mul_comm]
  rw [hF_eq]
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi (0 : ℝ)) :=
    contDiffOn_id.mul (Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne')
  have hspec : spectrum ℝ (ρ θ) ⊆ Set.Ioi (0 : ℝ) := spectrum_subset_Ioi_of_posDef (hρ_pos θ)
  have htr_fd := Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn
    isOpen_Ioi (convex_Ioi (0 : ℝ)) hf_c1 (A := ρSA θ) hspec
  have hρSA_fd := hasFDerivAt_selfAdjoint_lift (fun x ↦ (hρ_dm x).isHermitian) (hρ_diff θ)
  have hsub := (((RCLike.reCLM (K := ℂ)).hasFDerivAt.comp (ρSA θ) htr_fd).comp θ hρSA_fd).sub
    ((reTraceMulCLM (cfc Real.log (ρ θStar))).hasFDerivAt.comp θ (hρ_diff θ).hasFDerivAt)
  convert hsub using 1
  · ext x; rfl
  · ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, RCLike.reCLM_apply,
      Matrix.traceSpectralGradCLM_apply, reTraceMulCLM_apply]
    have hcfc_deriv : cfc (deriv f) (ρ θ) = cfc Real.log (ρ θ) + 1 := by
      have hcongr : cfc (deriv f) (ρ θ) = cfc (fun x : ℝ ↦ Real.log x + 1) (ρ θ) := by
        refine cfc_congr fun x hx ↦ ?_
        have hx_pos : 0 < x := hspec hx
        have hmul : HasDerivAt f (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hx_pos.ne')
        rw [one_mul, mul_inv_cancel₀ hx_pos.ne'] at hmul
        exact hmul.deriv
      have hρ_sa : IsSelfAdjoint (ρ θ) :=
        Matrix.isHermitian_iff_isSelfAdjoint.mp (hρ_dm θ).isHermitian
      rw [hcongr, cfc_add (ρ θ) Real.log (fun _ ↦ (1 : ℝ))
        ((ρ θ).finite_real_spectrum.continuousOn _) ((ρ θ).finite_real_spectrum.continuousOn _),
        cfc_const (1 : ℝ) (ρ θ) (ha := hρ_sa)]
      simp
    change RCLike.re ((cfc Real.log (ρ θ) - cfc Real.log (ρ θStar)) * fderiv ℝ ρ θ v).trace =
      RCLike.re (cfc (deriv f) (ρ θ) * fderiv ℝ ρ θ v).trace -
        RCLike.re (cfc Real.log (ρ θStar) * fderiv ℝ ρ θ v).trace
    rw [hcfc_deriv, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, map_add,
      trace_fderiv_eq_zero_of_trace_const (fun x ↦ (hρ_dm x).trace) (hρ_diff θ) v,
      map_zero, add_zero, Matrix.sub_mul, Matrix.trace_sub, map_sub]

/-- **General non-commuting relative-entropy Hessian equals the KMB quantum Fisher metric**:
for any smooth family `ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ` of faithful density matrices
(with no commutativity assumption), the intrinsic Hessian metric of `θ ↦ D(ρ(θ) ‖ ρ(θ⋆))` at `θ⋆`
coincides with the Kubo–Mori–Bogoliubov quantum Fisher information metric. -/
theorem relativeEntropy_hessian_eq_kmb {k : ℕ}
    (ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ)
    (hρ_dm : ∀ θ, (ρ θ).IsDensityMatrix)
    (hρ_pos : ∀ θ, (ρ θ).PosDef)
    (hρ_diff : Differentiable ℝ ρ)
    (θStar : EuclideanSpace ℝ (Fin k))
    (i j : Fin k)
    (hρ_diff2 : DifferentiableAt ℝ
      (fun θ ↦ fderiv ℝ ρ θ (EuclideanSpace.single j 1)) θStar) :
    intrinsicMetric (entropySelfPreservation ρ θStar) θStar i j =
      kmbMetric (ρ θStar) (hρ_pos θStar)
        (fderiv ℝ ρ θStar (EuclideanSpace.single i 1))
        (fderiv ℝ ρ θStar (EuclideanSpace.single j 1)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let vj : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j 1
  let vi : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
  let ρSA : EuclideanSpace ℝ (Fin k) → selfAdjoint (Matrix n n ℂ) :=
    fun x ↦ ⟨ρ x, Matrix.isHermitian_iff_isSelfAdjoint.mp (hρ_dm x).isHermitian⟩
  have hfirst : (fun θ ↦ fderiv ℝ (entropySelfPreservation ρ θStar) θ vj) =
      fun θ ↦ reTraceMulCLM (Matrix.spectralFun Real.log (ρSA θ) - cfc Real.log (ρ θStar))
        (fderiv ℝ ρ θ vj) := by
    ext θ
    rw [(hasFDerivAt_entropySelfPreservation hρ_dm hρ_pos hρ_diff θStar θ).fderiv]
    simp [Matrix.spectralFun_def, ρSA]
  have hlog_c1 : ContDiffOn ℝ 1 Real.log (Set.Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun x (hx : 0 < x) ↦ hx.ne'
  have hdk := Matrix.hasFDerivAt_spectralFun_of_contDiffOn
    isOpen_Ioi (convex_Ioi (0 : ℝ)) hlog_c1 (A := ρSA θStar)
    (spectrum_subset_Ioi_of_posDef (hρ_pos θStar))
  have hρSA_fd := hasFDerivAt_selfAdjoint_lift (fun x ↦ (hρ_dm x).isHermitian) (hρ_diff θStar)
  have hA_fd := (hdk.comp θStar hρSA_fd).sub_const (cfc Real.log (ρ θStar))
  have hprod : HasFDerivAt
      (fun θ ↦ reTraceMulCLM (Matrix.spectralFun Real.log (ρSA θ) - cfc Real.log (ρ θStar))
        (fderiv ℝ ρ θ vj)) _ θStar :=
    (reTraceMulCLM.hasFDerivAt.comp θStar hA_fd).clm_apply hρ_diff2.hasFDerivAt
  rw [intrinsicMetric_apply]
  change fderiv ℝ (fun θ ↦ fderiv ℝ (entropySelfPreservation ρ θStar) θ vj) θStar vi = _
  rw [hfirst, hprod.fderiv]
  have hA0 : Matrix.spectralFun Real.log (ρSA θStar) - cfc Real.log (ρ θStar) = 0 := by
    simp [Matrix.spectralFun_def, ρSA]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Function.comp_apply, hA0, map_zero, zero_apply, zero_add]
  have hdρi_herm : (fderiv ℝ ρ θStar vi).IsHermitian :=
    isHermitian_fderiv_of_isHermitian (fun x ↦ (hρ_dm x).isHermitian) (hρ_diff θStar) vi
  rw [kmbMetric_eq_trace_daleckiiKrein (ρ θStar) (hρ_pos θStar) hdρi_herm]
  rfl

end KMBMetric

/-! ### Petz Monotone Metric Comparison and Commuting SLD Corollary -/

section PetzComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Petz monotone metric comparison (`g^{SLD} ≤ g^{KMB}`)**: the Kubo–Mori–Bogoliubov metric
dominates the minimal SLD (Bures–Helstrom) quantum Fisher metric on Hermitian perturbations. -/
theorem kmbMetric_ge_sld (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ : Matrix n n ℂ} (hdρ : dρ.IsHermitian) :
    sldMetric ρ₀ hρ₀ dρ dρ ≤ kmbMetric ρ₀ hρ₀ dρ dρ := by
  rw [sldMetric_self_eigenbasis_sum ρ₀ hρ₀ hdρ, kmbMetric_self_eq_sum ρ₀ hρ₀ hdρ]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (two_div_add_le_dslope_log (hρ₀.eigenvalues_pos a) (hρ₀.eigenvalues_pos b))
    (sq_nonneg _)

/-- When a Hermitian tangent perturbation `dρ₁` commutes with `ρ₀`, the KMB and SLD quantum Fisher
metrics agree: `g^{KMB}_{ρ₀}(dρ₁, dρ₂) = g^{SLD}_{ρ₀}(dρ₁, dρ₂)`. -/
theorem kmbMetric_eq_sld_of_commute (ρ₀ : Matrix n n ℂ) (hρ₀ : ρ₀.PosDef)
    {dρ₁ dρ₂ : Matrix n n ℂ} (hdρ₁ : dρ₁.IsHermitian) (hdρ₂ : dρ₂.IsHermitian)
    (hcomm : Commute dρ₁ ρ₀) :
    kmbMetric ρ₀ hρ₀ dρ₁ dρ₂ = sldMetric ρ₀ hρ₀ dρ₁ dρ₂ := by
  rw [kmbMetric_def, sldMetric_eigenbasis_sum ρ₀ hρ₀ hdρ₁ hdρ₂]
  set hH := hρ₀.isHermitian
  set U : Matrix n n ℂ := ↑hH.eigenvectorUnitary
  set D : Matrix n n ℂ := Matrix.diagonal (fun a : n ↦ (hH.eigenvalues a : ℂ))
  have hU1 : Uᴴ * U = 1 := eigUnitary_conj_mul hH
  have hcommD : (Uᴴ * dρ₁ * U) * D = D * (Uᴴ * dρ₁ * U) := by
    have hρ₀_eq : ρ₀ = U * D * Uᴴ := spectral_decomp hH
    calc
      (Uᴴ * dρ₁ * U) * D = Uᴴ * dρ₁ * (U * D * Uᴴ) * U := by
        simp only [Matrix.mul_assoc]; rw [hU1, Matrix.mul_one]
      _ = Uᴴ * (dρ₁ * ρ₀) * U := by rw [← hρ₀_eq]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (ρ₀ * dρ₁) * U := by rw [hcomm.eq]
      _ = Uᴴ * (U * D * Uᴴ) * dρ₁ * U := by rw [hρ₀_eq]; simp only [Matrix.mul_assoc]
      _ = D * (Uᴴ * dρ₁ * U) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
  dsimp only [hH, U]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rcases eq_or_ne (hH.eigenvalues a) (hH.eigenvalues b) with heq | hne
  · rw [heq, dslope_same, Real.deriv_log]
    have hpos : hH.eigenvalues b ≠ 0 := (hρ₀.eigenvalues_pos b).ne'
    rw [show (hH.eigenvalues b)⁻¹ = 2 / (hH.eigenvalues b + hH.eigenvalues b) by
      field_simp [hpos]; ring]
  · have hab := congr_fun (congr_fun hcommD a) b
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul] at hab
    have hdiff : ((hH.eigenvalues a - hH.eigenvalues b : ℝ) : ℂ) * (Uᴴ * dρ₁ * U) a b = 0 := by
      push_cast; linear_combination -hab
    have hzero : (Uᴴ * dρ₁ * U) a b = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    rw [hzero]
    simp

/-- **Commuting SLD corollary**: when each first-order tangent derivative `∂_i ρ(θ⋆)` commutes with
`ρ(θ⋆)`, the relative-entropy Hessian coincides with the SLD quantum Fisher metric
`g_{ij} = Re Tr(ρ(θ⋆) L_i L_j)` for the unique SLD operators `L_i`. -/
theorem relativeEntropy_hessian_eq_sld_of_commute {k : ℕ}
    (ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ)
    (hρ_dm : ∀ θ, (ρ θ).IsDensityMatrix)
    (hρ_pos : ∀ θ, (ρ θ).PosDef)
    (hρ_diff : Differentiable ℝ ρ)
    (θStar : EuclideanSpace ℝ (Fin k))
    (hρ_diff2 : ∀ j : Fin k, DifferentiableAt ℝ
      (fun θ ↦ fderiv ℝ ρ θ (EuclideanSpace.single j 1)) θStar)
    (hcomm : ∀ i : Fin k,
      Commute (fderiv ℝ ρ θStar (EuclideanSpace.single i 1)) (ρ θStar)) :
    ∃ L : Fin k → Matrix n n ℂ,
      (∀ i : Fin k,
        IsSymmetricLogarithmicDerivative (ρ θStar)
          (fderiv ℝ ρ θStar (EuclideanSpace.single i 1)) (L i)) ∧
      ∀ i j : Fin k,
        intrinsicMetric (entropySelfPreservation ρ θStar) θStar i j =
          RCLike.re (ρ θStar * L i * L j).trace := by
  let L : Fin k → Matrix n n ℂ :=
    fun i ↦ sldOperator (ρ θStar) (hρ_pos θStar) (fderiv ℝ ρ θStar (EuclideanSpace.single i 1))
  have hdρ_herm : ∀ i : Fin k, (fderiv ℝ ρ θStar (EuclideanSpace.single i 1)).IsHermitian :=
    fun i ↦ isHermitian_fderiv_of_isHermitian (fun x ↦ (hρ_dm x).isHermitian) (hρ_diff θStar) _
  refine ⟨L, fun i ↦ isSymmetricLogarithmicDerivative_sldOperator (ρ θStar) (hρ_pos θStar)
    (hdρ_herm i), fun i j ↦ ?_⟩
  rw [relativeEntropy_hessian_eq_kmb ρ hρ_dm hρ_pos hρ_diff θStar i j (hρ_diff2 j),
    kmbMetric_eq_sld_of_commute (ρ θStar) (hρ_pos θStar) (hdρ_herm i) (hdρ_herm j) (hcomm i),
    sldMetric_def]

end PetzComparison

/-! ### Classical Fisher Information Limit in an Arbitrary Orthonormal Basis -/

section ClassicalFisherLimit

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- **Classical Fisher limit in an arbitrary fixed orthonormal basis**: for any unitary matrix `U`
and smooth positive probability family `p`, letting `ρ(θ) = U diag(p_θ) Uᴴ`, the relative-entropy
Hessian at `θ⋆` equals the classical Fisher information matrix
`∑_x p_{θ⋆}(x) ∂_i log p_θ(x)|_{θ⋆} ∂_j log p_θ(x)|_{θ⋆}`. -/
theorem classicalFisherLimit_hessian
    (U : Matrix.unitaryGroup n ℂ)
    (p : EuclideanSpace ℝ (Fin k) → n → ℝ)
    (hp_pos : ∀ θ x, 0 < p θ x)
    (hp_sum : ∀ θ, ∑ x : n, p θ x = 1)
    (hp_diff : ∀ x, Differentiable ℝ (fun θ ↦ p θ x))
    (θStar : EuclideanSpace ℝ (Fin k))
    (hp_diff2 : ∀ (j : Fin k) (x : n),
      DifferentiableAt ℝ (fun θ ↦ fderiv ℝ (fun η ↦ p η x) θ (EuclideanSpace.single j 1)) θStar)
    (i j : Fin k) :
    intrinsicMetric
      (entropySelfPreservation
        (fun θ ↦ Matrix.unitaryChannel (U : Matrix n n ℂ)
          (Matrix.diagonal (fun x : n ↦ (p θ x : ℂ)))) θStar)
      θStar i j =
      ∑ x : n,
        p θStar x *
          fderiv ℝ (fun θ ↦ Real.log (p θ x)) θStar (EuclideanSpace.single i 1) *
          fderiv ℝ (fun θ ↦ Real.log (p θ x)) θStar (EuclideanSpace.single j 1) := by
  let Umat : Matrix n n ℂ := U
  have hU1 : Umatᴴ * Umat = 1 := by
    simpa only [Umat, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self U
  have hU2 : Umat * Umatᴴ = 1 := by
    simpa only [Umat, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self U
  let embedCLM : (n → ℝ) →L[ℝ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ Matrix.unitaryChannel Umat (Matrix.diagonal (fun x : n ↦ (v x : ℂ)))
        map_add' := fun v w ↦ by
          simp only [Matrix.unitaryChannel_apply]
          rw [show Matrix.diagonal (fun x : n ↦ ((v + w) x : ℂ)) =
              Matrix.diagonal (fun x : n ↦ (v x : ℂ)) +
              Matrix.diagonal (fun x : n ↦ (w x : ℂ)) by
            ext a b; simp [Matrix.diagonal_apply]; split_ifs <;> simp]
          rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r v ↦ by
          simp only [Matrix.unitaryChannel_apply, RingHom.id_apply]
          rw [show Matrix.diagonal (fun x : n ↦ ((r • v) x : ℂ)) =
              r • Matrix.diagonal (fun x : n ↦ (v x : ℂ)) by
            ext a b; simp [Matrix.diagonal_apply, Complex.real_smul]]
          rw [Matrix.mul_smul, Matrix.smul_mul] }
  let ρ : EuclideanSpace ℝ (Fin k) → Matrix n n ℂ := fun θ ↦ embedCLM (p θ)
  have hp_vec_diff : Differentiable ℝ p := differentiable_pi.mpr hp_diff
  have hρ_diff : Differentiable ℝ ρ := fun θ ↦
    (embedCLM.hasFDerivAt.comp θ (hp_vec_diff θ).hasFDerivAt).differentiableAt
  have hρ_fderiv : ∀ θ v, fderiv ℝ ρ θ v =
      embedCLM (fun x : n ↦ fderiv ℝ (fun η ↦ p η x) θ v) := by
    intro θ v
    have hcomp := (embedCLM.hasFDerivAt.comp θ (hp_vec_diff θ).hasFDerivAt).fderiv
    change fderiv ℝ (embedCLM ∘ p) θ v = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    congr 1; ext x
    have hproj : HasFDerivAt (fun η ↦ p η x)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) x).comp (fderiv ℝ p θ)) θ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) x).hasFDerivAt.comp θ
        (hp_vec_diff θ).hasFDerivAt
    exact (congr_arg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ ↦ L v) hproj.fderiv).symm
  have hρ_pos : ∀ θ, (ρ θ).PosDef := by
    intro θ
    have hD_pos : (Matrix.diagonal (fun x : n ↦ (p θ x : ℂ))).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun x ↦ by rw [Complex.pos_iff]; exact ⟨hp_pos θ x, rfl⟩
    have hU_inj : Function.Injective Umatᴴ.mulVec := fun x y hxy ↦ by
      have h1 := congr_arg Umat.mulVec hxy
      simpa only [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec] using h1
    simpa only [ρ, embedCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.unitaryChannel_apply, Matrix.conjTranspose_conjTranspose] using
      hD_pos.conjTranspose_mul_mul_same hU_inj
  have hρ_dm : ∀ θ, (ρ θ).IsDensityMatrix := by
    intro θ
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨(hρ_pos θ).posSemidef, ?_⟩
    change (Umat * Matrix.diagonal (fun x : n ↦ (p θ x : ℂ)) * Umatᴴ).trace = 1
    rw [Matrix.trace_conj_of_conjTranspose_mul_self hU1, Matrix.trace_diagonal]
    exact_mod_cast hp_sum θ
  have hρ_diff2 : ∀ m : Fin k, DifferentiableAt ℝ
      (fun θ ↦ fderiv ℝ ρ θ (EuclideanSpace.single m 1)) θStar := by
    intro m
    have heq : (fun θ ↦ fderiv ℝ ρ θ (EuclideanSpace.single m 1)) =
        fun θ ↦ embedCLM
          (fun x : n ↦ fderiv ℝ (fun η ↦ p η x) θ (EuclideanSpace.single m 1)) := by
      funext θ; exact hρ_fderiv θ (EuclideanSpace.single m 1)
    rw [heq]
    exact embedCLM.differentiableAt.comp θStar (differentiableAt_pi.mpr (hp_diff2 m))
  have hcomm : ∀ m : Fin k,
      Commute (fderiv ℝ ρ θStar (EuclideanSpace.single m 1)) (ρ θStar) := by
    intro m
    rw [hρ_fderiv θStar (EuclideanSpace.single m 1)]
    change Commute
      (Umat * Matrix.diagonal (fun x : n ↦
        (fderiv ℝ (fun η ↦ p η x) θStar (EuclideanSpace.single m 1) : ℂ)) * Umatᴴ)
      (Umat * Matrix.diagonal (fun x : n ↦ (p θStar x : ℂ)) * Umatᴴ)
    rw [Commute, SemiconjBy, conj_unitary_mul_conj hU1, conj_unitary_mul_conj hU1,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2; ext x y; simp only [Matrix.diagonal_apply]; split_ifs <;> ring
  have hdρ_herm : ∀ m : Fin k, (fderiv ℝ ρ θStar (EuclideanSpace.single m 1)).IsHermitian :=
    fun m ↦ isHermitian_fderiv_of_isHermitian (fun x ↦ (hρ_dm x).isHermitian) (hρ_diff θStar) _
  let L : Fin k → Matrix n n ℂ := fun m ↦
    embedCLM (fun x : n ↦
      fderiv ℝ (fun η ↦ Real.log (p η x)) θStar (EuclideanSpace.single m 1))
  have hlog_deriv : ∀ (m : Fin k) (x : n),
      fderiv ℝ (fun η ↦ Real.log (p η x)) θStar (EuclideanSpace.single m 1) =
        (p θStar x)⁻¹ * fderiv ℝ (fun η ↦ p η x) θStar (EuclideanSpace.single m 1) := by
    intro m x
    have hfd := (Real.hasDerivAt_log (hp_pos θStar x).ne').comp_hasFDerivAt θStar
      (hp_diff x θStar).hasFDerivAt
    change fderiv ℝ (Real.log ∘ fun η ↦ p η x) θStar (EuclideanSpace.single m 1) = _
    rw [hfd.fderiv, smul_apply, smul_eq_mul]
  have hL_sld : ∀ m : Fin k,
      IsSymmetricLogarithmicDerivative (ρ θStar)
        (fderiv ℝ ρ θStar (EuclideanSpace.single m 1)) (L m) := by
    intro m
    refine ⟨isHermitian_conj_left Umat (Matrix.isHermitian_diagonal_iff.mpr fun x ↦
      Complex.conj_ofReal _), ?_⟩
    rw [hρ_fderiv θStar (EuclideanSpace.single m 1)]
    change Umat * Matrix.diagonal _ * Umatᴴ = (1 / 2 : ℂ) •
      (Umat * Matrix.diagonal _ * Umatᴴ * (Umat * Matrix.diagonal _ * Umatᴴ) +
       Umat * Matrix.diagonal _ * Umatᴴ * (Umat * Matrix.diagonal _ * Umatᴴ))
    rw [conj_unitary_mul_conj hU1, conj_unitary_mul_conj hU1, ← Matrix.add_mul, ← Matrix.mul_add,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext a b
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    split_ifs with hab
    · subst hab
      rw [hlog_deriv m a]
      have hpne : (p θStar a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos θStar a).ne'
      push_cast; field_simp [hpne]; ring
    · simp
  change intrinsicMetric (entropySelfPreservation ρ θStar) θStar i j = _
  rw [relativeEntropy_hessian_eq_kmb ρ hρ_dm hρ_pos hρ_diff θStar i j (hρ_diff2 j),
    kmbMetric_eq_sld_of_commute (ρ θStar) (hρ_pos θStar) (hdρ_herm i) (hdρ_herm j) (hcomm i),
    sldMetric_eq_re_trace (ρ θStar) (hρ_pos θStar) (hL_sld i) (hL_sld j)]
  change RCLike.re ((Umat * Matrix.diagonal _ * Umatᴴ) * (Umat * Matrix.diagonal _ * Umatᴴ) *
    (Umat * Matrix.diagonal _ * Umatᴴ)).trace = _
  rw [conj_unitary_mul_conj hU1, conj_unitary_mul_conj hU1,
    Matrix.trace_conj_of_conjTranspose_mul_self hU1,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]

/-- Diagonal specialization (`U = 1`) of `classicalFisherLimit_hessian`. -/
theorem classicalFisherLimit_hessian_diagonal
    (p : EuclideanSpace ℝ (Fin k) → n → ℝ)
    (hp_pos : ∀ θ x, 0 < p θ x)
    (hp_sum : ∀ θ, ∑ x : n, p θ x = 1)
    (hp_diff : ∀ x, Differentiable ℝ (fun θ ↦ p θ x))
    (θStar : EuclideanSpace ℝ (Fin k))
    (hp_diff2 : ∀ (j : Fin k) (x : n),
      DifferentiableAt ℝ (fun θ ↦ fderiv ℝ (fun η ↦ p η x) θ (EuclideanSpace.single j 1)) θStar)
    (i j : Fin k) :
    intrinsicMetric
      (entropySelfPreservation (fun θ ↦ Matrix.diagonal (fun x : n ↦ (p θ x : ℂ))) θStar)
      θStar i j =
      ∑ x : n,
        p θStar x *
          fderiv ℝ (fun θ ↦ Real.log (p θ x)) θStar (EuclideanSpace.single i 1) *
          fderiv ℝ (fun θ ↦ Real.log (p θ x)) θStar (EuclideanSpace.single j 1) := by
  have h := classicalFisherLimit_hessian (1 : Matrix.unitaryGroup n ℂ) p hp_pos hp_sum hp_diff
    θStar hp_diff2 i j
  have hfun : (fun θ ↦ Matrix.unitaryChannel ((1 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)
      (Matrix.diagonal (fun x : n ↦ (p θ x : ℂ)))) =
      (fun θ ↦ Matrix.diagonal (fun x : n ↦ (p θ x : ℂ))) := by
    funext θ
    simp [Matrix.unitaryChannel_apply]
  rw [hfun] at h
  exact h

end ClassicalFisherLimit

end Papers.arxiv_2512_12944
