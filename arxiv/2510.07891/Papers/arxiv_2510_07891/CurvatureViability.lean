module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Bermudez, "Metric Signature as an
   Auxiliary Order Parameter: A Causal Viability Criterion", arXiv:2510.07891 (v1),
   https://arxiv.org/abs/2510.07891v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Overall Metric Sign Reversal: Curvature, Volume, d'Alembertian, and Signature

Formalizes the geometric invariance and sign-reversal identities under $g \mapsto -g$ in
Section 3 ("Causal and spectral viability of the signature branches") of Miguel Bermudez,
*Metric Signature as an Auxiliary Order Parameter: A Causal Viability Criterion*
(`arXiv:2510.07891v1`), under standard Lean axioms.

## Main declarations

* `TauCeti.Manifold.negNondegenerateMetric` (from
  `PaperLib.Geometry.RobertsonWalker.WarpedProduct`),
  `Papers.arxiv_2510_07891.negNondegenerateMetric_negNondegenerateMetric`: overall sign reversal
  $g \mapsto -g$ on smooth nondegenerate metrics.
* `Papers.arxiv_2510_07891.negNondegenerateMetric_koszul`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_isMetricCompatible_iff`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_isLeviCivitaConnection_iff`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_leviCivitaConnection`: invariance of metric
  compatibility and the Levi-Civita connection under $g \mapsto -g$.
* `Papers.arxiv_2510_07891.negNondegenerateMetric_sharp`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_curvatureTensor`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_ricciTensor`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_ricciOp`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_ricciOp_leviCivita`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_scalarCurvature`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_scalarCurvature_leviCivita`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_scalarCurvature_sq`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_isScalarFlat_iff`: negation of the musical
  sharp isomorphism, invariance of the Riemann and Ricci curvature tensors, negation of the Ricci
  operator and scalar curvature $R[-g] = -R[g]$, and invariance $R^2[-g] = R^2[g]$.
* `Papers.arxiv_2510_07891.negNondegenerateMetric_chartGramMatrix`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_chartVolumeDensity`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_chartVolume`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_volume`: negation of the chart Gram matrix and
  invariance of $\sqrt{|\det g|}$ and the pseudo-Riemannian volume measure.
* `Papers.arxiv_2510_07891.negNondegenerateMetric_lorentzGrad`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_hessianOp`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_hessian`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_hessian_eq`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_dalembertian`: negation of the metric gradient,
  Hessian operator, and d'Alembertian $\Box_{-g} = -\Box_g$, and invariance of the Hessian bilinear
  form.
* `TauCeti.Manifold.signature_negNondegenerateMetric` (from
  `PaperLib.Geometry.RobertsonWalker.WarpedProduct`),
  `Papers.arxiv_2510_07891.signature_fst_add_snd`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_isLorentzianMetric_iff`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_isLorentzianMetric_swap`,
  `Papers.arxiv_2510_07891.isLorentzianMetric_negNondegenerateMetric_swap`,
  `Papers.arxiv_2510_07891.negNondegenerateMetric_isLorentzianMetric_iff_fst_eq_one`,
  `Papers.arxiv_2510_07891.isLorentzianMetric_negNondegenerateMetric_iff_fst_eq_one`,
  `Papers.arxiv_2510_07891.not_isLorentzianMetric_one_of_finrank_four`: signature swap
  $(q, p) \mapsto (p, q)$ under $g \mapsto -g$ and 4D $(3, 1) \leftrightarrow (1, 3)$ Lorentzian
  branch exchange, together with 4D Minkowski witnesses.

## Source correspondence

* Section 3 (`signature_order_parameter_note.tex`, lines 279–288), Equation `(22)`
  (`eq:sign-reversal`): invariance and sign-flip identities under $g \mapsto -g$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07891

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Overall Metric Sign Reversal `g ↦ -g` and Connection Invariance -/

section MetricSignReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Negating a metric twice recovers the original metric. -/
theorem negNondegenerateMetric_negNondegenerateMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    negNondegenerateMetric (negNondegenerateMetric g) = g := by
  ext x u v
  simp

/-- Reversing the sign of a metric reverses the Koszul expression. -/
theorem negNondegenerateMetric_koszul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    (negNondegenerateMetric g).koszul X Y Z x = -(g.koszul X Y Z x) := by
  rw [ContMDiffNondegenerateMetric.koszul_apply, ContMDiffNondegenerateMetric.koszul_apply]
  have h1 : (fun y ↦ negNondegenerateMetric g y (Y y) (Z y)) =
      -(fun y ↦ g y (Y y) (Z y)) :=
    funext fun y ↦ negNondegenerateMetric_apply g y (Y y) (Z y)
  have h2 : (fun y ↦ negNondegenerateMetric g y (Z y) (X y)) =
      -(fun y ↦ g y (Z y) (X y)) :=
    funext fun y ↦ negNondegenerateMetric_apply g y (Z y) (X y)
  have h3 : (fun y ↦ negNondegenerateMetric g y (X y) (Y y)) =
      -(fun y ↦ g y (X y) (Y y)) :=
    funext fun y ↦ negNondegenerateMetric_apply g y (X y) (Y y)
  rw [h1, h2, h3, mvfderiv_neg, mvfderiv_neg, mvfderiv_neg]
  simp only [neg_apply, negNondegenerateMetric_apply]
  ring

/-- A covariant derivative is metric-compatible with `-g` if and only if it is compatible
with `g`. -/
theorem negNondegenerateMetric_isMetricCompatible_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (negNondegenerateMetric g).IsMetricCompatible cov ↔ g.IsMetricCompatible cov := by
  simp only [ContMDiffNondegenerateMetric.isMetricCompatible_def]
  constructor <;> intro h x Y Z hY hZ v
  · have hx := h hY hZ v
    have hfun : (fun y ↦ negNondegenerateMetric g y (Y y) (Z y)) =
        -(fun y ↦ g y (Y y) (Z y)) :=
      funext fun y ↦ negNondegenerateMetric_apply g y (Y y) (Z y)
    rw [hfun, mvfderiv_neg, neg_apply, negNondegenerateMetric_apply,
      negNondegenerateMetric_apply] at hx
    linarith
  · have hfun : (fun y ↦ negNondegenerateMetric g y (Y y) (Z y)) =
        -(fun y ↦ g y (Y y) (Z y)) :=
      funext fun y ↦ negNondegenerateMetric_apply g y (Y y) (Z y)
    rw [hfun, mvfderiv_neg, neg_apply, negNondegenerateMetric_apply,
      negNondegenerateMetric_apply, h hY hZ v]
    ring

end MetricSignReversal

section FiniteDimSignReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A covariant derivative is a Levi-Civita connection of `-g` if and only if it is a
Levi-Civita connection of `g`. -/
theorem negNondegenerateMetric_isLeviCivitaConnection_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    (negNondegenerateMetric g).IsLeviCivitaConnection cov ↔ g.IsLeviCivitaConnection cov := by
  constructor
  · intro h
    exact ⟨(negNondegenerateMetric_isMetricCompatible_iff g cov).1 h.isMetricCompatible, h.torsion⟩
  · intro h
    exact ⟨(negNondegenerateMetric_isMetricCompatible_iff g cov).2 h.isMetricCompatible, h.torsion⟩

/-- **Levi-Civita invariance under `g ↦ -g`**:
`(negNondegenerateMetric g).leviCivitaConnection` equals `g.leviCivitaConnection`. -/
theorem negNondegenerateMetric_leviCivitaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (negNondegenerateMetric g).leviCivitaConnection = g.leviCivitaConnection := by
  apply CovariantDerivative.ext
  funext Y x
  ext v
  by_cases hY : MDiffAt (T% Y) x
  · exact (negNondegenerateMetric g).isLeviCivitaConnection_leviCivitaConnection.uniqueness
      ((negNondegenerateMetric_isLeviCivitaConnection_iff g g.leviCivitaConnection).2
        g.isLeviCivitaConnection_leviCivitaConnection) hY v
  · rw [ContMDiffNondegenerateMetric.leviCivitaConnection_eq_zero_of_not_mdifferentiableAt _ hY,
      ContMDiffNondegenerateMetric.leviCivitaConnection_eq_zero_of_not_mdifferentiableAt _ hY]

/-- Reversing the sign of `g` negates the musical sharp isomorphism `g♯`. -/
theorem negNondegenerateMetric_sharp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (φ : Module.Dual ℝ (TangentSpace I x)) :
    (negNondegenerateMetric g).sharp x φ = -(g.sharp x φ) := by
  refine (((negNondegenerateMetric g).eq_sharp_iff x (-(g.sharp x φ)) φ).2 fun w ↦ ?_).symm
  rw [negNondegenerateMetric_apply, map_neg, neg_apply, g.apply_sharp_apply, neg_neg]

end FiniteDimSignReversal

/-! ### 2. Curvature, Ricci, and Scalar Curvature under `g ↦ -g` -/

section CurvatureSignReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Invariance of the Riemann curvature tensor under `g ↦ -g`. -/
theorem negNondegenerateMetric_curvatureTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (negNondegenerateMetric g).leviCivitaConnection.curvatureTensor x =
      g.leviCivitaConnection.curvatureTensor x := by
  have hcov : (negNondegenerateMetric g).leviCivitaConnection = g.leviCivitaConnection :=
    negNondegenerateMetric_leviCivitaConnection g
  simp_rw [hcov]

/-- Invariance of the Ricci curvature tensor under `g ↦ -g`. -/
theorem negNondegenerateMetric_ricciTensor
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (negNondegenerateMetric g).leviCivitaConnection.ricciTensor x =
      g.leviCivitaConnection.ricciTensor x := by
  have hcov : (negNondegenerateMetric g).leviCivitaConnection = g.leviCivitaConnection :=
    negNondegenerateMetric_leviCivitaConnection g
  simp_rw [hcov]

/-- Reversing the sign of `g` negates the Ricci operator `ricciOp` for any smooth connection
`cov`. -/
theorem negNondegenerateMetric_ricciOp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov.ContMDiffCovariantDerivative ∞] (x : M) :
    (negNondegenerateMetric g).ricciOp cov x = -(g.ricciOp cov x) := by
  rw [ContMDiffNondegenerateMetric.ricciOp_def]
  refine ((LinearMap.BilinForm.eq_metricOp_iff ((negNondegenerateMetric g).nondegenerate x)
    (cov.ricciTensor x) (-(g.ricciOp cov x))).2 fun u v ↦ ?_).symm
  change negNondegenerateMetric g x (-(g.ricciOp cov x u)) v = cov.ricciTensor x u v
  rw [negNondegenerateMetric_apply, map_neg, neg_apply, neg_neg, g.apply_ricciOp_apply]

/-- Reversing the sign of `g` negates the Levi-Civita Ricci operator. -/
theorem negNondegenerateMetric_ricciOp_leviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (negNondegenerateMetric g).ricciOp (negNondegenerateMetric g).leviCivitaConnection x =
      -(g.ricciOp g.leviCivitaConnection x) := by
  rw [negNondegenerateMetric_ricciOp]
  have hcov : (negNondegenerateMetric g).leviCivitaConnection = g.leviCivitaConnection :=
    negNondegenerateMetric_leviCivitaConnection g
  simp_rw [hcov]

/-- Reversing the sign of `g` negates the scalar curvature `R[g]` for any smooth connection
`cov`. -/
theorem negNondegenerateMetric_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov.ContMDiffCovariantDerivative ∞] (x : M) :
    (negNondegenerateMetric g).scalarCurvature cov x = -(g.scalarCurvature cov x) := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp,
    ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp,
    negNondegenerateMetric_ricciOp, map_neg]

/-- **Scalar curvature sign reversal (Levi-Civita)**: `R[-g] = -R[g]`. -/
theorem negNondegenerateMetric_scalarCurvature_leviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (negNondegenerateMetric g).scalarCurvature (negNondegenerateMetric g).leviCivitaConnection x =
      -(g.scalarCurvature g.leviCivitaConnection x) := by
  rw [ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp,
    ContMDiffNondegenerateMetric.scalarCurvature_eq_trace_ricciOp,
    negNondegenerateMetric_ricciOp_leviCivita, map_neg]

/-- **Quadratic curvature invariance**: `R[-g]^2 = R[g]^2`. -/
theorem negNondegenerateMetric_scalarCurvature_sq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (negNondegenerateMetric g).scalarCurvature
        (negNondegenerateMetric g).leviCivitaConnection x ^ 2 =
      g.scalarCurvature g.leviCivitaConnection x ^ 2 := by
  rw [negNondegenerateMetric_scalarCurvature_leviCivita, neg_sq]

/-- Scalar flatness is invariant under `g ↦ -g`. -/
theorem negNondegenerateMetric_isScalarFlat_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [cov.ContMDiffCovariantDerivative ∞] :
    (negNondegenerateMetric g).IsScalarFlat cov ↔ g.IsScalarFlat cov := by
  simp only [ContMDiffNondegenerateMetric.isScalarFlat_iff,
    negNondegenerateMetric_scalarCurvature, neg_eq_zero]

end CurvatureSignReversal

/-! ### 3. Volume Density and Volume Measure Invariance under `g ↦ -g` -/

section VolumeSignReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reversing the sign of `g` negates the chart Gram matrix. -/
theorem negNondegenerateMetric_chartGramMatrix
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (α x : M) :
    (negNondegenerateMetric g).chartGramMatrix α x = -(g.chartGramMatrix α x) := by
  ext i j
  simp only [ContMDiffNondegenerateMetric.chartGramMatrix_apply, Matrix.neg_apply,
    negNondegenerateMetric_apply]

/-- **Volume density invariance**: `√|det(-g)| = √|det g|` in every coordinate chart. -/
theorem negNondegenerateMetric_chartVolumeDensity
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (α x : M) :
    (negNondegenerateMetric g).chartVolumeDensity α x = g.chartVolumeDensity α x := by
  rw [ContMDiffNondegenerateMetric.chartVolumeDensity_def,
    ContMDiffNondegenerateMetric.chartVolumeDensity_def, negNondegenerateMetric_chartGramMatrix,
    Matrix.det_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Chart volume measure invariance**:
`(negNondegenerateMetric g).chartVolume α = g.chartVolume α`. -/
theorem negNondegenerateMetric_chartVolume [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (α : M) :
    (negNondegenerateMetric g).chartVolume α = g.chartVolume α := by
  ext s hs
  rw [ContMDiffNondegenerateMetric.chartVolume_apply (negNondegenerateMetric g) α hs,
    ContMDiffNondegenerateMetric.chartVolume_apply g α hs]
  simp_rw [negNondegenerateMetric_chartVolumeDensity]

/-- **Global pseudo-Riemannian volume invariance**:
`(negNondegenerateMetric g).volume = g.volume`. -/
theorem negNondegenerateMetric_volume [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (negNondegenerateMetric g).volume = g.volume :=
  ((negNondegenerateMetric g).eq_volume_iff.2 fun α ↦ by
    rw [g.volume_restrict_source α, negNondegenerateMetric_chartVolume]).symm

end VolumeSignReversal

/-! ### 4. Gradient, Hessian, and d'Alembertian under `g ↦ -g` -/

section DifferentialOpsSignReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reversing the sign of `g` negates the metric gradient `grad_g ψ`. -/
theorem negNondegenerateMetric_lorentzGrad
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (ψ : M → ℝ) (x : M) :
    TauCeti.Manifold.lorentzGrad (negNondegenerateMetric g) ψ x =
      -(TauCeti.Manifold.lorentzGrad g ψ x) := by
  rw [lorentzGrad_def, lorentzGrad_def, negNondegenerateMetric_sharp]

/-- Reversing the sign of `g` negates the pseudo-Riemannian Hessian operator for smooth `ψ`. -/
theorem negNondegenerateMetric_hessianOp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (x : M) :
    (negNondegenerateMetric g).hessianOp ψ x = -(g.hessianOp ψ x) := by
  rw [ContMDiffNondegenerateMetric.hessianOp_def, ContMDiffNondegenerateMetric.hessianOp_def,
    negNondegenerateMetric_leviCivitaConnection]
  have hgrad : lorentzGrad (negNondegenerateMetric g) ψ = -lorentzGrad g ψ :=
    funext fun y ↦ negNondegenerateMetric_lorentzGrad g ψ y
  rw [hgrad]
  exact g.leviCivitaConnection.isCovariantDerivativeOnUniv.neg
    ((contMDiff_lorentzGrad g hψ).mdifferentiableAt (by simp))

/-- **Hessian form invariance**: `Hess_{-g} ψ(x)(u, v) = Hess_g ψ(x)(u, v)` for smooth `ψ`. -/
theorem negNondegenerateMetric_hessian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (x : M) (u v : TangentSpace I x) :
    (negNondegenerateMetric g).hessian ψ x u v = g.hessian ψ x u v := by
  rw [ContMDiffNondegenerateMetric.hessian_def, ContMDiffNondegenerateMetric.hessian_def]
  change negNondegenerateMetric g x ((negNondegenerateMetric g).hessianOp ψ x u) v =
    g x (g.hessianOp ψ x u) v
  rw [negNondegenerateMetric_hessianOp g hψ x, negNondegenerateMetric_apply, neg_apply, map_neg,
    neg_apply, neg_neg]

/-- Equality of the full Hessian bilinear forms under `g ↦ -g`. -/
theorem negNondegenerateMetric_hessian_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (x : M) :
    (negNondegenerateMetric g).hessian ψ x = g.hessian ψ x := by
  ext u v
  exact negNondegenerateMetric_hessian g hψ x u v

/-- **d'Alembertian sign reversal**: `□_{-g} ψ = -□_g ψ` for smooth `ψ`. -/
theorem negNondegenerateMetric_dalembertian
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (x : M) :
    (negNondegenerateMetric g).dalembertian ψ x = -(g.dalembertian ψ x) := by
  rw [ContMDiffNondegenerateMetric.dalembertian_eq_trace_hessianOp,
    ContMDiffNondegenerateMetric.dalembertian_eq_trace_hessianOp,
    negNondegenerateMetric_hessianOp g hψ x, ContinuousLinearMap.toLinearMap_neg, map_neg]

end DifferentialOpsSignReversal

/-! ### 5. Signature Swap `(q, p) ↦ (p, q)` and 4D Lorentzian Branch Exchange -/

section SignatureSwap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For a nondegenerate metric, `sigPos + sigNeg = finrank ℝ E`. -/
theorem signature_fst_add_snd
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (g.signature x).1 + (g.signature x).2 = Module.finrank ℝ E := by
  rw [ContMDiffNondegenerateMetric.signature_fst, ContMDiffNondegenerateMetric.signature_snd]
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (g x).toBilinForm.toQuadraticMap
    ((g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x)))
  rw [hsum, (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq]

/-- A metric has Lorentzian signature `(n, 1)` (`n` positive, `1` negative) if and only if
`-g` has signature `(1, n)` everywhere. -/
theorem negNondegenerateMetric_isLorentzianMetric_iff (n : ℕ)
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TauCeti.Manifold.IsLorentzianMetric n g ↔
      ∀ x : M, (negNondegenerateMetric g).signature x = (1, n) := by
  simp only [TauCeti.Manifold.isLorentzianMetric_iff, signature_negNondegenerateMetric]
  constructor <;> intro h x <;> have hx := h x
  · rw [hx]
  · exact Prod.ext (Prod.mk.inj hx).2 (Prod.mk.inj hx).1

/-- **4D Lorentzian branch exchange**: `g` has signature `(3, 1)` (`(-, +, +, +)`) if and only
if `-g` has signature `(1, 3)` (`(+, -, -, -)`). -/
theorem negNondegenerateMetric_isLorentzianMetric_swap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TauCeti.Manifold.IsLorentzianMetric 3 g ↔
      ∀ x : M, (negNondegenerateMetric g).signature x = (1, 3) :=
  negNondegenerateMetric_isLorentzianMetric_iff 3 g

/-- **Reverse 4D Lorentzian branch exchange**: `-g` has signature `(3, 1)` (`(-, +, +, +)`) if
and only if `g` has signature `(1, 3)` (`(+, -, -, -)`). -/
theorem isLorentzianMetric_negNondegenerateMetric_swap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TauCeti.Manifold.IsLorentzianMetric 3 (negNondegenerateMetric g) ↔
      ∀ x : M, g.signature x = (1, 3) := by
  simpa only [negNondegenerateMetric_negNondegenerateMetric] using
    negNondegenerateMetric_isLorentzianMetric_swap (negNondegenerateMetric g)

/-- In 4D (`finrank ℝ E = 4`), `g` is `(3, 1)` Lorentzian iff
`(negNondegenerateMetric g).signature` has first component `1`. -/
theorem negNondegenerateMetric_isLorentzianMetric_iff_fst_eq_one
    (hdim : Module.finrank ℝ E = 4) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TauCeti.Manifold.IsLorentzianMetric 3 g ↔
      ∀ x : M, ((negNondegenerateMetric g).signature x).1 = 1 := by
  rw [negNondegenerateMetric_isLorentzianMetric_swap]
  constructor
  · intro h x
    rw [h x]
  · intro h x
    have hsum := signature_fst_add_snd (negNondegenerateMetric g) x
    rw [hdim, h x] at hsum
    exact Prod.ext (h x) (by omega)

/-- In 4D (`finrank ℝ E = 4`), `negNondegenerateMetric g` is `(3, 1)` Lorentzian iff
`g.signature` has first component `1`. -/
theorem isLorentzianMetric_negNondegenerateMetric_iff_fst_eq_one
    (hdim : Module.finrank ℝ E = 4) (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    TauCeti.Manifold.IsLorentzianMetric 3 (negNondegenerateMetric g) ↔
      ∀ x : M, (g.signature x).1 = 1 := by
  simpa only [negNondegenerateMetric_negNondegenerateMetric] using
    negNondegenerateMetric_isLorentzianMetric_iff_fst_eq_one hdim (negNondegenerateMetric g)

/-- On any nonempty 4D manifold, `IsLorentzianMetric 1 h` is impossible because `IsLorentzianMetric`
fixes signature `(n, 1)` (so `1 + 1 ≠ 4`); the opposite 4D Lorentzian branch `(1, 3)` is recorded
directly by `signature x = (1, 3)`. -/
theorem not_isLorentzianMetric_one_of_finrank_four [Nonempty M]
    (hdim : Module.finrank ℝ E = 4) (h : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ¬ TauCeti.Manifold.IsLorentzianMetric 1 h := by
  intro hl
  obtain ⟨x⟩ := ‹Nonempty M›
  have hsum := signature_fst_add_snd h x
  have hx := (TauCeti.Manifold.isLorentzianMetric_iff 1 h).1 hl x
  rw [hx, hdim] at hsum
  omega

end SignatureSwap

/-! ### 6. Four-Dimensional Minkowski Witness -/

section MinkowskiWitness

/-- On 4D Minkowski space, `-minkowskiMetric4` has signature `(1, 3)` everywhere. -/
theorem negNondegenerateMetric_minkowskiMetric4_signature (x : EuclideanSpace ℝ (Fin 4)) :
    (negNondegenerateMetric minkowskiMetric4).signature x = (1, 3) :=
  (negNondegenerateMetric_isLorentzianMetric_swap minkowskiMetric4).1
    isLorentzianMetric_minkowskiMetric4 x

/-- Because `minkowskiMetric4` is 4-dimensional, `negNondegenerateMetric minkowskiMetric4` does
not satisfy `IsLorentzianMetric 1` (which requires `(1, 1)`), and instead has signature
`(1, 3)`. -/
theorem not_isLorentzianMetric_one_negNondegenerateMetric_minkowskiMetric4 :
    ¬ TauCeti.Manifold.IsLorentzianMetric 1 (negNondegenerateMetric minkowskiMetric4) :=
  not_isLorentzianMetric_one_of_finrank_four (finrank_euclideanSpace_fin)
    (negNondegenerateMetric minkowskiMetric4)

/-- Reversing the sign of `minkowskiMetric4` negates its d'Alembertian on smooth test functions. -/
theorem negNondegenerateMetric_minkowskiMetric4_dalembertian
    {ψ : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (negNondegenerateMetric minkowskiMetric4).dalembertian ψ x =
      -(minkowskiMetric4.dalembertian ψ x) :=
  negNondegenerateMetric_dalembertian minkowskiMetric4 hψ x

end MinkowskiWitness

end Papers.arxiv_2510_07891
