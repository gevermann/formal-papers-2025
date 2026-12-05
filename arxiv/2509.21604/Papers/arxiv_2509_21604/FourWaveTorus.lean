module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Elokhin, "Asymptotics for a class of
   singular integrals of quotients with highly degenerate denominators", arXiv:2509.21604 (v1),
   https://arxiv.org/abs/2509.21604. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_21604/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2509_21604.Basic
public import Papers.arxiv_2509_21604.FourWaveAppendix
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# Intrinsic Four-Wave Interaction Hamiltonian on `\mathbb{T}^n \times \mathbb{T}^n`

Intrinsic manifold formulation of Section 4 (`Appendix`, `Lemma 4.1`)
of Alexey Elokhin, *Asymptotics for a class of singular integrals of quotients with highly
degenerate denominators* (`arXiv:2509.21604v1`) on the `2\pi`-periodic product torus
`\mathbb{T}^n \times \mathbb{T}^n`:

1. Flat Riemannian metric `torus2PiFlatMetric` on `Torus2Pi n = Fin n → AddCircle (2 * Real.pi)`
   and product Riemannian manifold `FourWaveTorusSpace n` modelled on `fourWaveModel n`.
2. Smooth `2\pi`-periodic dispersion `kupiainenDispersionTorus` and four-wave interaction
   Hamiltonian `fourWaveOmegaTorus`, together with its covering pullback and Riemannian covector
   gradient norm `covectorNormGrad_fourWaveOmegaTorus`.
3. Intrinsic `Lemma 4.1(1)` (`fourWaveTorus_critical_point_iff`), `Lemma 4.1(2)`
   (`fourWaveTorus_exists_degenerate_critical_zero` and non-Morse witness
   `fourWaveTorus_not_q_one_at_degenerate`), and `Lemma 4.1(3)`
   (`fourWaveTorus_hasUniformDegeneracyLowerBound` with `q = 2`).

## Source correspondence

* Section 4 (`Appendix`, `Lemma 4.1`):
  `integrals_en_7_.tex` lines 512–589.
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2509_21604

/-! ### `2\pi`-periodic flat torus and four-wave phase space -/

/-- Positivity of the period `2\pi` on `Torus2Pi`, scoped to `Papers.arxiv_2509_21604`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

open scoped Papers.arxiv_2509_21604

/-- The `n`-dimensional torus `\mathbb{T}^n = (\mathbb{R} / 2\pi\mathbb{Z})^n` of period `2\pi`.
-/
abbrev Torus2Pi (n : ℕ) : Type :=
  Fin n → AddCircle (2 * Real.pi)

/-- Smooth model with corners for `Torus2Pi n`. -/
abbrev torus2PiModel (n : ℕ) : ModelWithCorners ℝ (Fin n → ℝ) (ModelPi fun _ : Fin n ↦ ℝ) :=
  ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)

/-- Smooth model with corners for the phase space `\mathbb{T}^n \times \mathbb{T}^n`. -/
abbrev fourWaveModel (n : ℕ) :
    ModelWithCorners ℝ ((Fin n → ℝ) × (Fin n → ℝ))
      (ModelProd (ModelPi fun _ : Fin n ↦ ℝ) (ModelPi fun _ : Fin n ↦ ℝ)) :=
  (torus2PiModel n).prod (torus2PiModel n)

/-- Universal covering map `EuclideanSpace ℝ (Fin n) → Torus2Pi n` used to descend the flat
Euclidean metric to the `2\pi`-periodic torus. -/
private def ofEuclidean2Pi (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Torus2Pi n :=
  fun i ↦ (x.ofLp i : AddCircle (2 * Real.pi))

private theorem surjective_ofEuclidean2Pi (n : ℕ) : Function.Surjective (ofEuclidean2Pi n) :=
  fun z ↦
    ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose,
      funext fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose_spec⟩

private theorem contMDiff_ofEuclidean2Pi (n : ℕ) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) k (ofEuclidean2Pi n) :=
  contMDiff_pi_iff.2 fun i ↦ (AddCircle.contMDiff_coe (2 * Real.pi) k).comp
    (((ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contMDiff)

private theorem hasMFDerivAt_ofEuclidean2Pi (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) (ofEuclidean2Pi n) x
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap :=
  ((AddCircle.hasMFDerivAt_coe_pi (2 * Real.pi)
    ((EuclideanSpace.equiv (Fin n) ℝ) x)).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp _)

private theorem mfderiv_ofEuclidean2Pi_apply (n : ℕ) (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) (ofEuclidean2Pi n) x v = v.ofLp := by
  rw [(hasMFDerivAt_ofEuclidean2Pi n x).mfderiv]
  rfl

private theorem isLocalDiffeomorph_ofEuclidean2Pi (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) ((∞ : ℕ∞ω) + 1)
      (ofEuclidean2Pi n) :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_ofEuclidean2Pi n _)
    (le_trans (by simp) le_self_add) fun y ↦
      ⟨EuclideanSpace.equiv (Fin n) ℝ, (hasMFDerivAt_ofEuclidean2Pi n y).mfderiv.symm⟩

private theorem euclidMetric2Pi_compat {n : ℕ} (x x' : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
    (v' w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x') :
    ofEuclidean2Pi n x = ofEuclidean2Pi n x' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) (ofEuclidean2Pi n) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) (ofEuclidean2Pi n) x' v' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) (ofEuclidean2Pi n) x w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n) (ofEuclidean2Pi n) x' w' →
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := (∞ : ℕ∞ω))
        le_top).inner x v w =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := (∞ : ℕ∞ω))
        le_top).inner x' v' w' := by
  intro _ hv hw
  have hv' : (v : EuclideanSpace ℝ (Fin n)) = (v' : EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofEuclidean2Pi_apply n x v).symm.trans
        (hv.trans (mfderiv_ofEuclidean2Pi_apply n x' v'))
  have hw' : (w : EuclideanSpace ℝ (Fin n)) = (w' : EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofEuclidean2Pi_apply n x w).symm.trans
        (hw.trans (mfderiv_ofEuclidean2Pi_apply n x' w'))
  simp only [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) =
    inner ℝ (v' : EuclideanSpace ℝ (Fin n)) (w' : EuclideanSpace ℝ (Fin n))
  exact congrArg₂ (inner ℝ) hv' hw'

/-- The canonical flat `C^∞` Riemannian metric on `Torus2Pi n`. -/
def torus2PiFlatMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (torus2PiModel n) ∞ (Fin n → ℝ)
      (fun x : Torus2Pi n ↦ TangentSpace (torus2PiModel n) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := (∞ : ℕ∞ω)) le_top).descend
    (isLocalDiffeomorph_ofEuclidean2Pi n) (surjective_ofEuclidean2Pi n) euclidMetric2Pi_compat

/-- In `torus2PiFlatMetric n`, the inner product of tangent vectors `v, w : Fin n → ℝ` is the
standard coordinate dot product `∑ i, v i * w i`. -/
@[simp]
theorem torus2PiFlatMetric_inner (n : ℕ) (x : Torus2Pi n) (v w : Fin n → ℝ) :
    (torus2PiFlatMetric n).inner x v w = ∑ i, v i * w i := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean2Pi n x
  let vE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm v
  let wE : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm w
  have hv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n)
      (ofEuclidean2Pi n) y vE = v := by
    rw [mfderiv_ofEuclidean2Pi_apply]; rfl
  have hw : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (torus2PiModel n)
      (ofEuclidean2Pi n) y wE = w := by
    rw [mfderiv_ofEuclidean2Pi_apply]; rfl
  have hdesc := Bundle.ContMDiffRiemannianMetric.descend_inner_mfderiv
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := (∞ : ℕ∞ω)) le_top)
    (isLocalDiffeomorph_ofEuclidean2Pi n) (surjective_ofEuclidean2Pi n) euclidMetric2Pi_compat
    y vE wE
  rw [hv, hw, Bundle.ContMDiffRiemannianMetric.ofLE_inner] at hdesc
  rw [torus2PiFlatMetric, hdesc]
  change inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm v)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm w) = ∑ i, v i * w i
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- The flat product Riemannian metric on `\mathbb{T}^n \times \mathbb{T}^n`. -/
def fourWaveProdMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (fourWaveModel n) ∞ ((Fin n → ℝ) × (Fin n → ℝ))
      (fun p : Torus2Pi n × Torus2Pi n ↦ TangentSpace (fourWaveModel n) p) :=
  (torus2PiFlatMetric n).prodTangentSpace (torus2PiFlatMetric n)

/-- Inner product formula for `fourWaveProdMetric n`. -/
@[simp]
theorem fourWaveProdMetric_inner (n : ℕ) (p : Torus2Pi n × Torus2Pi n)
    (v w : TangentSpace (fourWaveModel n) p) :
    (fourWaveProdMetric n).inner p v w =
      ∑ i : Fin n, (v.1 i * w.1 i + v.2 i * w.2 i) := by
  rw [fourWaveProdMetric, Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply,
    torus2PiFlatMetric_inner, torus2PiFlatMetric_inner, Finset.sum_add_distrib]

/-- The `2n`-dimensional flat Riemannian torus `\mathbb{T}^n \times \mathbb{T}^n` carrying
`fourWaveProdMetric n` via `TauCeti.WithMetric`. -/
abbrev FourWaveTorusSpace (n : ℕ) : Type :=
  TauCeti.WithMetric (fourWaveProdMetric n)

/-- Definitional unfolding lemma for `FourWaveTorusSpace`. -/
theorem fourWaveTorusSpace_def (n : ℕ) :
    FourWaveTorusSpace n = TauCeti.WithMetric (fourWaveProdMetric n) := by
  rfl

/-- The tangent space dimension of `FourWaveTorusSpace n` is `2 * n`. -/
theorem finrank_tangentSpace_fourWaveTorusSpace {n : ℕ} (p : FourWaveTorusSpace n) :
    Module.finrank ℝ (TangentSpace (fourWaveModel n) p) = 2 * n := by
  change Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = 2 * n
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]

/-- `FourWaveTorusSpace n` has a second-countable topology. -/
scoped instance instSecondCountableTopologyFourWaveTorusSpace (n : ℕ) :
    SecondCountableTopology (FourWaveTorusSpace n) :=
  (TauCeti.WithMetric.homeomorph (fourWaveProdMetric n)).secondCountableTopology

/-- `FourWaveTorusSpace n` is a `T₃` topological space. -/
scoped instance instT3SpaceFourWaveTorusSpace (n : ℕ) : T3Space (FourWaveTorusSpace n) :=
  (TauCeti.WithMetric.homeomorph (fourWaveProdMetric n)).symm.t3Space

/-- `FourWaveTorusSpace n` is path-connected and hence connected. -/
scoped instance instConnectedSpaceFourWaveTorusSpace (n : ℕ) :
    ConnectedSpace (FourWaveTorusSpace n) :=
  (TauCeti.WithMetric.homeomorph (fourWaveProdMetric n)).symm.connectedSpace_iff.mp
    inferInstance

/-- Canonical Riemannian `MetricSpace` structure on `FourWaveTorusSpace n`. -/
scoped instance instMetricSpaceFourWaveTorusSpace (n : ℕ) : MetricSpace (FourWaveTorusSpace n) :=
  TauCeti.MetricSpace.ofRiemannianMetric (fourWaveModel n) (FourWaveTorusSpace n)

/-- `FourWaveTorusSpace n` satisfies `IsRiemannianManifold` with respect to its Riemannian
distance. -/
scoped instance instIsRiemannianManifoldFourWaveTorusSpace (n : ℕ) :
    IsRiemannianManifold (fourWaveModel n) (FourWaveTorusSpace n) :=
  inferInstance

/-- The `C^2` packaged Riemannian metric on `FourWaveTorusSpace n` matching its
`RiemannianBundle` instance. -/
def fourWaveTorusMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (fourWaveModel n) 2 ((Fin n → ℝ) × (Fin n → ℝ))
      (fun p : FourWaveTorusSpace n ↦ TangentSpace (fourWaveModel n) p) :=
  (TauCeti.WithMetric.metric (fourWaveProdMetric n)).ofLE (by simp)

/-- Fibrewise inner product on `FourWaveTorusSpace n` in coordinate form. -/
@[simp]
theorem inner_fourWaveTorusSpace {n : ℕ} (p : FourWaveTorusSpace n)
    (v w : TangentSpace (fourWaveModel n) p) :
    inner ℝ v w = ∑ i : Fin n, (v.1 i * w.1 i + v.2 i * w.2 i) := by
  rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
  exact fourWaveProdMetric_inner n p.ofWithMetric v w

/-- Squared Riemannian norm of a tangent vector on `FourWaveTorusSpace n`. -/
@[simp]
theorem norm_sq_fourWaveTorusSpace {n : ℕ} (p : FourWaveTorusSpace n)
    (v : TangentSpace (fourWaveModel n) p) :
    ‖v‖ ^ 2 = ∑ i : Fin n, (v.1 i ^ 2 + v.2 i ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_fourWaveTorusSpace]
  simp only [sq]

/-! ### Covering projections onto `Torus2Pi n` and `FourWaveTorusSpace n` -/

/-- Coordinate covering projection `(Fin n → ℝ) → Torus2Pi n`. -/
def torus2PiCover (n : ℕ) (x : Fin n → ℝ) : Torus2Pi n :=
  fun i ↦ (x i : AddCircle (2 * Real.pi))

/-- Unfolding lemma for `torus2PiCover`. -/
theorem torus2PiCover_def (n : ℕ) (x : Fin n → ℝ) :
    torus2PiCover n x = fun i ↦ (x i : AddCircle (2 * Real.pi)) := by
  rfl

/-- Coordinatewise evaluation of `torus2PiCover`. -/
@[simp]
theorem torus2PiCover_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    torus2PiCover n x i = (x i : AddCircle (2 * Real.pi)) := by
  rfl

/-- `torus2PiCover n` is surjective. -/
theorem surjective_torus2PiCover (n : ℕ) : Function.Surjective (torus2PiCover n) :=
  fun u ↦ ⟨fun i ↦ (QuotientAddGroup.mk_surjective (u i)).choose,
    funext fun i ↦ (QuotientAddGroup.mk_surjective (u i)).choose_spec⟩

/-- Smoothness of `torus2PiCover n` at any order `k : ℕ∞ω`. -/
theorem contMDiff_torus2PiCover (n : ℕ) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (torus2PiModel n) k (torus2PiCover n) :=
  contMDiff_pi_iff.2 fun i ↦
    (AddCircle.contMDiff_coe (2 * Real.pi) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contMDiff

/-- `torus2PiCover n` has manifold differential equal to the identity of `Fin n → ℝ`. -/
theorem hasMFDerivAt_torus2PiCover (n : ℕ) (x : Fin n → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (torus2PiModel n) (torus2PiCover n) x
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
  AddCircle.hasMFDerivAt_coe_pi (2 * Real.pi) x

/-- `torus2PiCover n` is a `C^k` local diffeomorphism for every `k ≥ 1`. -/
theorem isLocalDiffeomorph_torus2PiCover (n : ℕ) (k : ℕ∞ω) (hk : (1 : ℕ∞ω) ≤ k) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) (torus2PiModel n) k (torus2PiCover n) :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_torus2PiCover n _) hk fun y ↦
    ⟨ContinuousLinearEquiv.refl ℝ (Fin n → ℝ), (hasMFDerivAt_torus2PiCover n y).mfderiv.symm⟩

/-- Universal covering projection `((Fin n → ℝ) × (Fin n → ℝ)) → FourWaveTorusSpace n`. -/
def fourWaveCover (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : FourWaveTorusSpace n :=
  TauCeti.WithMetric.toWithMetric (fourWaveProdMetric n)
    (torus2PiCover n p.1, torus2PiCover n p.2)

/-- Unfolding lemma for `fourWaveCover`. -/
theorem fourWaveCover_def (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    fourWaveCover n p = TauCeti.WithMetric.toWithMetric (fourWaveProdMetric n)
      (torus2PiCover n p.1, torus2PiCover n p.2) := by
  rfl

/-- Underlying pair of torus elements of `fourWaveCover n p`. -/
@[simp]
theorem ofWithMetric_fourWaveCover (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    (fourWaveCover n p).ofWithMetric = (torus2PiCover n p.1, torus2PiCover n p.2) := by
  rfl

/-- `fourWaveCover n` is surjective. -/
theorem surjective_fourWaveCover (n : ℕ) : Function.Surjective (fourWaveCover n) := by
  intro q
  obtain ⟨x, hx⟩ := surjective_torus2PiCover n q.ofWithMetric.1
  obtain ⟨y, hy⟩ := surjective_torus2PiCover n q.ofWithMetric.2
  refine ⟨(x, y), ?_⟩
  apply TauCeti.WithMetric.ofWithMetric_injective
  simp only [ofWithMetric_fourWaveCover, hx, hy, Prod.mk.eta]

/-- Smoothness of `fourWaveCover n` at any order `k : ℕ∞ω`. -/
theorem contMDiff_fourWaveCover (n : ℕ) (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n) k (fourWaveCover n) := by
  have hprod : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n) k
      (Prod.map (torus2PiCover n) (torus2PiCover n)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (contMDiff_torus2PiCover n k).prodMap (contMDiff_torus2PiCover n k)
  have hcomp : fourWaveCover n =
      TauCeti.WithMetric.toWithMetric (fourWaveProdMetric n) ∘
        Prod.map (torus2PiCover n) (torus2PiCover n) := rfl
  rw [hcomp]
  exact TauCeti.WithMetric.contMDiff_toWithMetric.comp hprod

/-- `fourWaveCover n` has manifold differential equal to the identity of
`(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem hasMFDerivAt_fourWaveCover (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n) (fourWaveCover n) p
      (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))) := by
  have hprod : HasMFDerivAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
      (Prod.map (torus2PiCover n) (torus2PiCover n)) p
      (ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    refine ((hasMFDerivAt_torus2PiCover n p.1).prodMap
      (hasMFDerivAt_torus2PiCover n p.2)).congr_mfderiv ?_
    rw [(hasMFDerivAt_torus2PiCover n p.1).mfderiv,
      (hasMFDerivAt_torus2PiCover n p.2).mfderiv]
    ext ⟨u, v⟩ <;> rfl
  have hcomp : fourWaveCover n =
      TauCeti.WithMetric.toWithMetric (fourWaveProdMetric n) ∘
        Prod.map (torus2PiCover n) (torus2PiCover n) := rfl
  rw [hcomp]
  exact ((TauCeti.WithMetric.hasMFDerivAt_toWithMetric
    (g := fourWaveProdMetric n) _).comp p hprod).congr_mfderiv
      (ContinuousLinearMap.id_comp _)

/-- Manifold differential of `fourWaveCover n`. -/
@[simp]
theorem mfderiv_fourWaveCover (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n) (fourWaveCover n) p =
      ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (hasMFDerivAt_fourWaveCover n p).mfderiv

/-- `fourWaveCover n` is a `C^k` local diffeomorphism for every `k ≥ 1`. -/
theorem isLocalDiffeomorph_fourWaveCover (n : ℕ) (k : ℕ∞ω) (hk : (1 : ℕ∞ω) ≤ k) :
    IsLocalDiffeomorph 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n) k (fourWaveCover n) := by
  have hprod : IsLocalDiffeomorph 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n) k
      (Prod.map (torus2PiCover n) (torus2PiCover n)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorph_torus2PiCover n k hk).prodMap
      (isLocalDiffeomorph_torus2PiCover n k hk)
  let Φ := (TauCeti.WithMetric.diffeomorph (fourWaveProdMetric n) k).symm
  have hcomp : fourWaveCover n = Φ ∘ Prod.map (torus2PiCover n) (torus2PiCover n) := by
    funext p
    simp [Φ, fourWaveCover_def]
    rfl
  rw [hcomp]
  intro p
  exact (hprod p).comp _ _ (Φ.isLocalDiffeomorph _)

/-! ### Intrinsic dispersion `kupiainenDispersionTorus` and Hamiltonian `fourWaveOmegaTorus` -/

private theorem one_sub_cos_div_two (θ : ℝ) :
    (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  linarith

/-- The Kupiainen lattice dispersion relation
`\lambda^*(u) = \sum_{i=1}^n \sin^2(u^i / 2) + m = \sum_{i=1}^n (1 - \cos u^i) / 2 + m`
defined intrinsically on `Torus2Pi n`. -/
def kupiainenDispersionTorus {n : ℕ} (m : ℝ) (u : Torus2Pi n) : ℝ :=
  ∑ i : Fin n, (1 - (AddCircle.toCircle (u i) : ℂ).re) / 2 + m

/-- Unfolding lemma for `kupiainenDispersionTorus`. -/
theorem kupiainenDispersionTorus_def {n : ℕ} (m : ℝ) (u : Torus2Pi n) :
    kupiainenDispersionTorus m u =
      ∑ i : Fin n, (1 - (AddCircle.toCircle (u i) : ℂ).re) / 2 + m := by
  rfl

/-- Composing `kupiainenDispersionTorus m` with `torus2PiCover n` recovers `kupiainenDispersion m`.
-/
@[simp]
theorem kupiainenDispersionTorus_comp_cover {n : ℕ} (m : ℝ) (y : Fin n → ℝ) :
    kupiainenDispersionTorus m (torus2PiCover n y) = kupiainenDispersion m y := by
  simp only [kupiainenDispersionTorus_def, kupiainenDispersion_def, torus2PiCover_apply,
    AddCircle.re_toCircle_coe]
  have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  simp only [hpi, one_mul, one_sub_cos_div_two]

/-- The intrinsic four-wave interaction Hamiltonian
`\Omega_k(x, y) = \lambda^*(x) + \lambda^*(y) - \lambda^*(x + y - k) - \lambda^*(k)`
on `FourWaveTorusSpace n`. -/
def fourWaveOmegaTorus {n : ℕ} (k : Torus2Pi n) (p : FourWaveTorusSpace n) : ℝ :=
  kupiainenDispersionTorus 0 p.ofWithMetric.1 + kupiainenDispersionTorus 0 p.ofWithMetric.2 -
    kupiainenDispersionTorus 0 (p.ofWithMetric.1 + p.ofWithMetric.2 - k) -
    kupiainenDispersionTorus 0 k

/-- Unfolding lemma for `fourWaveOmegaTorus`. -/
theorem fourWaveOmegaTorus_def {n : ℕ} (k : Torus2Pi n) (p : FourWaveTorusSpace n) :
    fourWaveOmegaTorus k p =
      kupiainenDispersionTorus 0 p.ofWithMetric.1 +
        kupiainenDispersionTorus 0 p.ofWithMetric.2 -
        kupiainenDispersionTorus 0 (p.ofWithMetric.1 + p.ofWithMetric.2 - k) -
        kupiainenDispersionTorus 0 k := by
  rfl

/-- Additive mass invariance of `fourWaveOmegaTorus`. -/
theorem fourWaveOmegaTorus_eq_kupiainenDispersion {n : ℕ} (m : ℝ) (k : Torus2Pi n)
    (p : FourWaveTorusSpace n) :
    fourWaveOmegaTorus k p =
      kupiainenDispersionTorus m p.ofWithMetric.1 +
        kupiainenDispersionTorus m p.ofWithMetric.2 -
        kupiainenDispersionTorus m (p.ofWithMetric.1 + p.ofWithMetric.2 - k) -
        kupiainenDispersionTorus m k := by
  simp only [fourWaveOmegaTorus_def, kupiainenDispersionTorus_def]
  ring

/-- Composing `fourWaveOmegaTorus` with the covering projections recovers `fourWaveOmega`. -/
@[simp]
theorem fourWaveOmegaTorus_comp_cover {n : ℕ} (k_lift x y : Fin n → ℝ) :
    fourWaveOmegaTorus (torus2PiCover n k_lift) (fourWaveCover n (x, y)) =
      fourWaveOmega k_lift x y := by
  have hsum : torus2PiCover n x + torus2PiCover n y - torus2PiCover n k_lift =
      torus2PiCover n (x + y - k_lift) := by
    ext i
    simp [torus2PiCover_apply, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]
  simp only [fourWaveOmegaTorus_def, ofWithMetric_fourWaveCover, hsum,
    kupiainenDispersionTorus_comp_cover, fourWaveOmega_def]

/-- The diagonal configuration `(k, k)` always lies in the zero-level set of
`fourWaveOmegaTorus k`. -/
@[simp]
theorem fourWaveOmegaTorus_self_self {n : ℕ} (k : Torus2Pi n) :
    fourWaveOmegaTorus k (TauCeti.WithMetric.toWithMetric (fourWaveProdMetric n) (k, k)) = 0 := by
  obtain ⟨k_lift, rfl⟩ := surjective_torus2PiCover n k
  have hcov : TauCeti.WithMetric.toWithMetric (fourWaveProdMetric n)
      (torus2PiCover n k_lift, torus2PiCover n k_lift) = fourWaveCover n (k_lift, k_lift) := rfl
  rw [hcov, fourWaveOmegaTorus_comp_cover, fourWaveOmega_self_self]

/-- Coordinatewise `C^∞` smoothness of `(k_lift, x, y) ↦ fourWaveOmega k_lift x y`. -/
private theorem contDiff_uncurry_fourWaveOmega (n : ℕ) :
    ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      fourWaveOmega q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      fourWaveOmega q.1 q.2.1 q.2.2) =
      fun q ↦ (∑ i : Fin n, Real.sin (q.2.1 i / 2) ^ 2) +
        (∑ i : Fin n, Real.sin (q.2.2 i / 2) ^ 2) -
        (∑ i : Fin n, Real.sin ((q.2.1 i + q.2.2 i - q.1 i) / 2) ^ 2) -
        (∑ i : Fin n, Real.sin (q.1 i / 2) ^ 2) := by
    ext q
    simp [fourWaveOmega_def, kupiainenDispersion_def]
  rw [hfun]
  have hlin : ∀ i : Fin n, ContDiff ℝ ∞ fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      q.1 i := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ)))).contDiff
  have hlinX : ∀ i : Fin n, ContDiff ℝ ∞ fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      q.2.1 i := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))))).contDiff
  have hlinY : ∀ i : Fin n, ContDiff ℝ ∞ fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
      q.2.2 i := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × (Fin n → ℝ))))).contDiff
  refine (((ContDiff.sum fun i _ ↦ (Real.contDiff_sin.comp ((hlinX i).div_const 2)).pow 2).add
    (ContDiff.sum fun i _ ↦ (Real.contDiff_sin.comp ((hlinY i).div_const 2)).pow 2)).sub
    (ContDiff.sum fun i _ ↦ (Real.contDiff_sin.comp
      ((((hlinX i).add (hlinY i)).sub (hlin i)).div_const 2)).pow 2)).sub
    (ContDiff.sum fun i _ ↦ (Real.contDiff_sin.comp ((hlin i).div_const 2)).pow 2)

/-- Joint `C^∞` smoothness of `(k, p) ↦ fourWaveOmegaTorus k p` on
`Torus2Pi n × FourWaveTorusSpace n`. -/
theorem contMDiff_uncurry_fourWaveOmegaTorus (n : ℕ) :
    ContMDiff ((torus2PiModel n).prod (fourWaveModel n)) 𝓘(ℝ) ∞
      (fun q : Torus2Pi n × FourWaveTorusSpace n ↦ fourWaveOmegaTorus q.1 q.2) := by
  let cov : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) → Torus2Pi n × FourWaveTorusSpace n :=
    Prod.map (torus2PiCover n) (fourWaveCover n)
  have hcov_loc : IsLocalDiffeomorph 𝓘(ℝ, (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))
      ((torus2PiModel n).prod (fourWaveModel n)) ∞ cov := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorph_torus2PiCover n ∞ (by simp)).prodMap
      (isLocalDiffeomorph_fourWaveCover n ∞ (by simp))
  have hcov_surj : Function.Surjective cov :=
    (surjective_torus2PiCover n).prodMap (surjective_fourWaveCover n)
  rw [← hcov_loc.contMDiff_comp_iff hcov_surj le_rfl]
  have hcomp : ((fun q : Torus2Pi n × FourWaveTorusSpace n ↦ fourWaveOmegaTorus q.1 q.2) ∘ cov) =
      fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ fourWaveOmega q.1 q.2.1 q.2.2 := by
    ext q
    exact fourWaveOmegaTorus_comp_cover q.1 q.2.1 q.2.2
  rw [hcomp, contMDiff_iff_contDiff]
  exact contDiff_uncurry_fourWaveOmega n

/-- Joint continuity of `(k, p) ↦ fourWaveOmegaTorus k p` on
`Torus2Pi n × FourWaveTorusSpace n`. -/
theorem continuous_uncurry_fourWaveOmegaTorus (n : ℕ) :
    Continuous (fun q : Torus2Pi n × FourWaveTorusSpace n ↦ fourWaveOmegaTorus q.1 q.2) :=
  (contMDiff_uncurry_fourWaveOmegaTorus n).continuous

/-- `fourWaveOmegaTorus k` is `C^∞` on `FourWaveTorusSpace n`. -/
theorem contMDiff_infty_fourWaveOmegaTorus {n : ℕ} (k : Torus2Pi n) :
    ContMDiff (fourWaveModel n) 𝓘(ℝ) ∞ (fourWaveOmegaTorus k) := by
  obtain ⟨k_lift, rfl⟩ := surjective_torus2PiCover n k
  have hcov_loc := isLocalDiffeomorph_fourWaveCover n ∞ (by simp)
  rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover n) le_rfl]
  have hcomp : (fourWaveOmegaTorus (torus2PiCover n k_lift) ∘ fourWaveCover n) =
      fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fourWaveOmega k_lift p.1 p.2 := by
    ext p
    exact fourWaveOmegaTorus_comp_cover k_lift p.1 p.2
  have hcomp2 : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fourWaveOmega k_lift p.1 p.2) =
      (fun q : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦ fourWaveOmega q.1 q.2.1 q.2.2) ∘
        fun p ↦ (k_lift, p) :=
    rfl
  rw [hcomp, contMDiff_iff_contDiff, hcomp2]
  exact (contDiff_uncurry_fourWaveOmega n).comp ((contDiff_const (c := k_lift)).prodMk contDiff_id)

/-- `fourWaveOmegaTorus k` is `C^5` on `FourWaveTorusSpace n` (as required by `Theorem 1.1`). -/
theorem contMDiff_fourWaveOmegaTorus {n : ℕ} (k : Torus2Pi n) :
    ContMDiff (fourWaveModel n) 𝓘(ℝ) 5 (fourWaveOmegaTorus k) :=
  (contMDiff_infty_fourWaveOmegaTorus k).of_le (by norm_cast)

/-- Manifold differential `mvfderiv` of `fourWaveOmegaTorus` lifted along `fourWaveCover n`. -/
theorem mvfderiv_fourWaveOmegaTorus {n : ℕ} (k_lift x y : Fin n → ℝ) :
    mvfderiv (fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift))
      (fourWaveCover n (x, y)) = fourWaveFDeriv k_lift x y := by
  have hΩ_md : MDifferentiableAt (fourWaveModel n) 𝓘(ℝ)
      (fourWaveOmegaTorus (torus2PiCover n k_lift)) (fourWaveCover n (x, y)) :=
    ((contMDiff_fourWaveOmegaTorus (torus2PiCover n k_lift)) _).mdifferentiableAt (by norm_cast)
  have hcov_md : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
      (fourWaveCover n) (x, y) :=
    (hasMFDerivAt_fourWaveCover n (x, y)).mdifferentiableAt
  have hcomp_eq : (fourWaveOmegaTorus (torus2PiCover n k_lift) ∘ fourWaveCover n) =
      fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fourWaveOmega k_lift p.1 p.2 := by
    ext p
    exact fourWaveOmegaTorus_comp_cover k_lift p.1 p.2
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := mvfderiv_comp_apply (x, y) hΩ_md hcov_md (v : (Fin n → ℝ) × (Fin n → ℝ))
  have h2 : mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
      (fourWaveCover n) (x, y) (v : (Fin n → ℝ) × (Fin n → ℝ)) = v := by
    rw [mfderiv_fourWaveCover]
    rfl
  rw [h2] at h1
  rw [← h1, hcomp_eq, mvfderiv_eq_fderiv, (hasFDerivAt_fourWaveOmega k_lift x y).fderiv]
  rfl

/-- Exact formula for the Riemannian covector norm `\|d\Omega_k(p)\|_g` at
`p = fourWaveCover n (x, y)`. -/
theorem covectorNormGrad_fourWaveOmegaTorus {n : ℕ} (k_lift x y : Fin n → ℝ) :
    covectorNormGrad (I := fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift))
        (fourWaveCover n (x, y)) =
      Real.sqrt (∑ i : Fin n,
        (fourWavePartialX k_lift x y i ^ 2 + fourWavePartialY k_lift x y i ^ 2)) := by
  let p := fourWaveCover n (x, y)
  let g₀ : TangentSpace (fourWaveModel n) p :=
    (fourWavePartialX k_lift x y, fourWavePartialY k_lift x y)
  have hriesz : rieszDual (I := fourWaveModel n) p
      (mvfderiv (fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift)) p) = g₀ := by
    symm
    refine (Riemannian.Tensor.eq_rieszDual_iff_inner_eq (I := fourWaveModel n)).2 fun w ↦ ?_
    rw [mvfderiv_fourWaveOmegaTorus, inner_fourWaveTorusSpace]
    exact (fourWaveFDeriv_apply k_lift x y w.1 w.2).symm
  have hcov : covectorNormGrad (I := fourWaveModel n)
      (fourWaveOmegaTorus (torus2PiCover n k_lift)) p =
      ‖rieszDual (I := fourWaveModel n) p
        (mvfderiv (fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift)) p)‖ := by
    rfl
  rw [hcov, hriesz, norm_eq_sqrt_real_inner, inner_fourWaveTorusSpace]
  simp only [g₀, sq]

/-! ### Intrinsic `Lemma 4.1(1)–(3)` on `\mathbb{T}^n \times \mathbb{T}^n` -/

/-- `Lemma 4.1(1)` on `\mathbb{T}^n \times \mathbb{T}^n`: a projected point
`fourWaveCover n (x, y)` is a critical point of `fourWaveOmegaTorus (torus2PiCover n k_lift)`
if and only if every coordinate satisfies `IsCriticalFourWaveAngle k_lift x y i`. -/
theorem fourWaveTorus_critical_point_iff {n : ℕ} (k_lift x y : Fin n → ℝ) :
    mvfderiv (fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift))
        (fourWaveCover n (x, y)) = 0 ↔
      ∀ i : Fin n, IsCriticalFourWaveAngle k_lift x y i := by
  have h0 : mvfderiv (fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift))
        (fourWaveCover n (x, y)) = 0 ↔ fourWaveFDeriv k_lift x y = 0 := by
    have hmv := mvfderiv_fourWaveOmegaTorus k_lift x y
    constructor <;> intro h
    · exact hmv.symm.trans h
    · exact hmv.trans h
  rw [h0, ← (hasFDerivAt_fourWaveOmega k_lift x y).fderiv,
    ← isCriticalFourWave_iff_fderiv, fourWave_critical_point_iff]

/-- Characterization of `criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k)` at lifted
coordinates `(k_lift, x, y)`. -/
theorem mem_criticalZeroSet_fourWaveOmegaTorus_iff {n : ℕ} (k_lift x y : Fin n → ℝ) :
    fourWaveCover n (x, y) ∈
        criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift)) ↔
      fourWaveOmega k_lift x y = 0 ∧ ∀ i : Fin n, IsCriticalFourWaveAngle k_lift x y i := by
  rw [mem_criticalZeroSet, fourWaveOmegaTorus_comp_cover, fourWaveTorus_critical_point_iff]

/-- `Lemma 4.1(2)` on `\mathbb{T}^n \times \mathbb{T}^n`: whenever `k` has a coordinate
`k i = \pi / 2 + \pi j` (`j : \mathbb{Z}`), `fourWaveOmegaTorus k` admits a degenerate critical
zero `p \in \Psi` whose lifted Hessian determinant vanishes. -/
theorem fourWaveTorus_exists_degenerate_critical_zero {n : ℕ} (k : Torus2Pi n)
    (hk : ∃ i : Fin n, ∃ j : ℤ,
      k i = ((Real.pi / 2 + Real.pi * j : ℝ) : AddCircle (2 * Real.pi))) :
    ∃ p ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k),
      ∃ k_lift x y : Fin n → ℝ,
        torus2PiCover n k_lift = k ∧ fourWaveCover n (x, y) = p ∧
          (fourWaveHessian k_lift x y).det = 0 := by
  classical
  obtain ⟨i₀, j₀, hk₀⟩ := hk
  let k_lift : Fin n → ℝ := fun i ↦
    if i = i₀ then Real.pi / 2 + Real.pi * j₀
    else (QuotientAddGroup.mk_surjective (k i)).choose
  have hklift : torus2PiCover n k_lift = k := by
    ext i
    dsimp only [torus2PiCover, k_lift]
    split_ifs with hi
    · rw [hi, hk₀]
    · exact (QuotientAddGroup.mk_surjective (k i)).choose_spec
  have hcos : Real.cos (k_lift i₀) = 0 := by
    simp only [k_lift, ↓reduceIte]
    rw [show Real.pi / 2 + Real.pi * (j₀ : ℝ) = Real.pi / 2 + (j₀ : ℝ) * Real.pi by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]
    ring
  let p : FourWaveTorusSpace n := fourWaveCover n (k_lift, k_lift)
  have hp_mem : p ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k) := by
    rw [← hklift, mem_criticalZeroSet_fourWaveOmegaTorus_iff]
    refine ⟨fourWaveOmega_self_self k_lift, fun i ↦ ?_⟩
    exact Or.inl ⟨0, 0, by simp, by simp⟩
  have hdet : (fourWaveHessian k_lift k_lift k_lift).det = 0 := by
    rw [fourWave_hessian_det]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [show k_lift i₀ + k_lift i₀ - k_lift i₀ = k_lift i₀ by ring, hcos]; ring),
      mul_zero]
  exact ⟨p, hp_mem, k_lift, k_lift, k_lift, hklift, rfl, hdet⟩

private theorem one_sub_cos_le_half_sq (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have h1 : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    linarith [one_sub_cos_div_two t]
  have h2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private theorem half_le_sin_of_nonneg_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.sin t := by
  have hb := Real.sin_bound (abs_le.mpr ⟨by linarith, ht1⟩)
  rw [abs_of_nonneg ht0] at hb
  have hsub : t - t ^ 3 / 6 - t ^ 5 / 100 ≤ Real.sin t := by
    linarith [(abs_le.mp hb).1]
  have ht3 : t ^ 3 ≤ t := by
    have : t ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have ht5 : t ^ 5 ≤ t := by
    have : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
    nlinarith
  linarith

private theorem fourWavePartialX_eq {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) :
    fourWavePartialX k x y i = (Real.sin (x i) - Real.sin (x i + y i - k i)) / 2 := by
  rfl

private theorem fourWavePartialY_eq {n : ℕ} (k x y : Fin n → ℝ) (i : Fin n) :
    fourWavePartialY k x y i = (Real.sin (y i) - Real.sin (x i + y i - k i)) / 2 := by
  rfl

/-- Non-Morse / sharpness witness for `Lemma 4.1(2)`: whenever `k` has a coordinate
`k i = \pi / 2 + \pi j`, the `q = 1` degeneracy lower bound `HasDegeneracyLowerBound ... C 1`
fails for every `C > 0`. -/
theorem fourWaveTorus_not_q_one_at_degenerate {n : ℕ} (k : Torus2Pi n)
    (hk : ∃ i : Fin n, ∃ j : ℤ,
      k i = ((Real.pi / 2 + Real.pi * j : ℝ) : AddCircle (2 * Real.pi)))
    (C : ℝ) (hC : 0 < C) :
    ¬ HasDegeneracyLowerBound (I := fourWaveModel n) (fourWaveOmegaTorus k) C 1 := by
  classical
  obtain ⟨i₀, j₀, hk₀⟩ := hk
  let k_lift : Fin n → ℝ := fun i ↦
    if i = i₀ then Real.pi / 2 + Real.pi * j₀
    else (QuotientAddGroup.mk_surjective (k i)).choose
  have hklift : torus2PiCover n k_lift = k := by
    ext i
    dsimp only [torus2PiCover, k_lift]
    split_ifs with hi
    · rw [hi, hk₀]
    · exact (QuotientAddGroup.mk_surjective (k i)).choose_spec
  have hcos : Real.cos (k_lift i₀) = 0 := by
    simp only [k_lift, ↓reduceIte]
    rw [show Real.pi / 2 + Real.pi * (j₀ : ℝ) = Real.pi / 2 + (j₀ : ℝ) * Real.pi by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_int_mul_pi]
    ring
  let a : FourWaveTorusSpace n := fourWaveCover n (k_lift, k_lift)
  have ha_mem : a ∈ criticalZeroSet (fourWaveModel n) (fourWaveOmegaTorus k) := by
    rw [← hklift, mem_criticalZeroSet_fourWaveOmegaTorus_iff]
    exact ⟨fourWaveOmega_self_self k_lift, fun i ↦ Or.inl ⟨0, 0, by simp, by simp⟩⟩
  let h : FourWaveTorusSpace n → ℝ := fun p ↦ (AddCircle.toCircle (p.ofWithMetric.1 i₀) : ℂ).re
  have hh_comp : ∀ x y : Fin n → ℝ, h (fourWaveCover n (x, y)) = Real.cos (x i₀) := by
    intro x y
    simp only [h, ofWithMetric_fourWaveCover, torus2PiCover_apply, AddCircle.re_toCircle_coe]
    have hpi : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
    rw [hpi, one_mul]
  have hh_smooth : ContMDiff (fourWaveModel n) 𝓘(ℝ) 1 h := by
    have hcov_loc := isLocalDiffeomorph_fourWaveCover n 1 le_rfl
    rw [← hcov_loc.contMDiff_comp_iff (surjective_fourWaveCover n) le_rfl]
    have hfun : (h ∘ fourWaveCover n) = fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Real.cos (p.1 i₀) := by
      ext p; exact hh_comp p.1 p.2
    rw [hfun, contMDiff_iff_contDiff]
    have hproj : ContDiff ℝ 1 fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 i₀ :=
      ((ContinuousLinearMap.proj (R := ℝ) i₀).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).contDiff
    exact Real.contDiff_cos.comp hproj
  have hh_deriv_bound : ∀ p (v : TangentSpace (fourWaveModel n) p),
      ‖mvfderiv (fourWaveModel n) h p v‖ₑ ≤ (1 : ℝ≥0) * ‖v‖ₑ := by
    intro p v
    revert v
    obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover n p
    intro v
    have hh_md : MDifferentiableAt (fourWaveModel n) 𝓘(ℝ) h (fourWaveCover n (x, y)) :=
      (hh_smooth _).mdifferentiableAt one_ne_zero
    have hcov_md : MDifferentiableAt 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
        (fourWaveCover n) (x, y) :=
      (hasMFDerivAt_fourWaveCover n (x, y)).mdifferentiableAt
    have hfun : (h ∘ fourWaveCover n) = fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ Real.cos (q.1 i₀) := by
      ext q; exact hh_comp q.1 q.2
    let L : (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i₀).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
    have hfd : HasFDerivAt (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ Real.cos (q.1 i₀))
        ((-Real.sin (x i₀)) • L) (x, y) := by
      change HasFDerivAt (Real.cos ∘ ⇑L) ((-Real.sin (L (x, y))) • L) (x, y)
      exact (Real.hasDerivAt_cos (L (x, y))).comp_hasFDerivAt (x, y) L.hasFDerivAt
    have h1 := mvfderiv_comp_apply (x, y) hh_md hcov_md (v : (Fin n → ℝ) × (Fin n → ℝ))
    have h2 : mfderiv 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) (fourWaveModel n)
        (fourWaveCover n) (x, y) (v : (Fin n → ℝ) × (Fin n → ℝ)) = v := by
      rw [mfderiv_fourWaveCover]
      rfl
    rw [h2, hfun, mvfderiv_eq_fderiv, hfd.fderiv] at h1
    have hval : mvfderiv (fourWaveModel n) h (fourWaveCover n (x, y)) v =
        -(Real.sin (x i₀) * v.1 i₀) := by
      rw [← h1]
      simp [L]
      rfl
    rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    rw [hval, Real.norm_eq_abs, abs_neg, abs_mul]
    have h1' : |Real.sin (x i₀)| * |v.1 i₀| ≤ 1 * |v.1 i₀| :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
    have h2' : |v.1 i₀| ≤ ‖v‖ := by
      have hsq : |v.1 i₀| ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [norm_sq_fourWaveTorusSpace, sq_abs]
        have hle1 : v.1 i₀ ^ 2 ≤ v.1 i₀ ^ 2 + v.2 i₀ ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        exact hle1.trans (Finset.single_le_sum
          (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
      rw [← Real.sqrt_sq (abs_nonneg (v.1 i₀)), ← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  have hh_lip : ∀ p q : FourWaveTorusSpace n, |h p - h q| ≤ (edist p q).toReal := by
    intro p q
    have he := TauCeti.Manifold.edist_le_mul_riemannianEDist hh_smooth one_ne_zero
      hh_deriv_bound p q
    rw [ENNReal.coe_one, one_mul, ← IsRiemannianManifold.out (I := fourWaveModel n) p q,
      edist_dist, Real.dist_eq] at he
    have hto := ENNReal.toReal_mono (edist_ne_top p q) he
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hto
  intro hdeg
  obtain ⟨U, hU, hbound⟩ := hdeg a ha_mem
  let path : ℝ → FourWaveTorusSpace n :=
    fun t ↦ fourWaveCover n (k_lift + t • Pi.single i₀ 1, k_lift)
  have hpath_cont : Continuous path := by
    refine (contMDiff_fourWaveCover n 1).continuous.comp ?_
    refine Continuous.prodMk ?_ continuous_const
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hpath0 : path 0 = a := by
    simp only [path, zero_smul, add_zero, a]
  have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), path t ∈ U :=
    hpath_cont.continuousAt.eventually (by rwa [hpath0])
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.eventually_nhds_iff_ball.mp hU_ev
  let t : ℝ := min (1 / 2) (min (δ / 2) C)
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) hC)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_one : t ≤ 1 := ht_half.trans (by norm_num)
  have ht_δ : |t| < δ := by
    rw [abs_of_pos ht_pos]
    exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have ht_C : t ≤ C := (min_le_right _ _).trans (min_le_right _ _)
  have hmemU : path t ∈ U :=
    hδU t (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using ht_δ))
  have hdist_lower : t / 2 ≤ (edist a (path t)).toReal := by
    have h1 := hh_lip a (path t)
    have hha : h a = 0 := by rw [hh_comp, hcos]
    have hhb : h (path t) = Real.cos (k_lift i₀ + t) := by
      dsimp only [path]
      rw [hh_comp]
      simp [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same]
    have hsin : |Real.cos (k_lift i₀ + t)| = |Real.sin t| := by
      rw [Real.cos_add, hcos, zero_mul, zero_sub, abs_neg, abs_mul]
      have hs : Real.sin (k_lift i₀) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (k_lift i₀)
        rw [hcos] at this
        linarith
      have habs_s : |Real.sin (k_lift i₀)| = 1 := by
        rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]
      rw [habs_s, one_mul]
    rw [hha, hhb, zero_sub, abs_neg, hsin] at h1
    have h2 : t / 2 ≤ |Real.sin t| :=
      (half_le_sin_of_nonneg_le_one ht_pos.le ht_one).trans (le_abs_self _)
    exact h2.trans h1
  have hgrad_upper :
      covectorNormGrad (I := fourWaveModel n) (fourWaveOmegaTorus k) (path t) ≤ t ^ 2 / 4 := by
    dsimp only [path]
    rw [← hklift, covectorNormGrad_fourWaveOmegaTorus]
    have hsum : ∑ i : Fin n,
        (fourWavePartialX k_lift (k_lift + t • Pi.single i₀ 1) k_lift i ^ 2 +
          fourWavePartialY k_lift (k_lift + t • Pi.single i₀ 1) k_lift i ^ 2) =
        ((Real.sin (k_lift i₀) - Real.sin (k_lift i₀ + t)) / 2) ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp only [fourWavePartialX_eq, fourWavePartialY_eq, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_same, smul_eq_mul, mul_one]
        rw [show k_lift i₀ + t + k_lift i₀ - k_lift i₀ = k_lift i₀ + t by ring, sub_self,
          zero_div, sq, mul_zero, zero_add]
      · intro i _ hi
        simp only [fourWavePartialX_eq, fourWavePartialY_eq, Pi.add_apply, Pi.smul_apply,
          Pi.single_eq_of_ne hi, smul_zero, add_zero]
        rw [show k_lift i + k_lift i - k_lift i = k_lift i by ring, sub_self, zero_div, sq,
          mul_zero, add_zero]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [hsum, Real.sqrt_sq_eq_abs, abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two]
    have hsin_diff : |Real.sin (k_lift i₀) - Real.sin (k_lift i₀ + t)| =
        |Real.sin (k_lift i₀)| * |1 - Real.cos t| := by
      rw [Real.sin_add, hcos, zero_mul, add_zero, ← mul_one_sub, abs_mul]
    have hs : Real.sin (k_lift i₀) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (k_lift i₀)
      rw [hcos] at this
      linarith
    have habs_s : |Real.sin (k_lift i₀)| = 1 := by
      rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]
    rw [hsin_diff, habs_s, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one t))]
    have hcos_le := one_sub_cos_le_half_sq t
    linarith
  have hle := hbound (path t) hmemU
  rw [Real.rpow_one] at hle
  have hprod_le : C * (t / 2) ≤ C * (edist a (path t)).toReal :=
    mul_le_mul_of_nonneg_left hdist_lower hC.le
  have hcontra : C * (t / 2) ≤ t ^ 2 / 4 := hprod_le.trans (hle.trans hgrad_upper)
  have hstrict : t ^ 2 / 4 < C * (t / 2) := by
    have ht_lt : t < 2 * C := by linarith
    have hmul : t * t < (2 * C) * t := mul_lt_mul_of_pos_right ht_lt ht_pos
    linarith
  linarith

/-- `Lemma 4.1(3)` on `\mathbb{T}^n \times \mathbb{T}^n`: `fourWaveOmegaTorus` satisfies the
uniform `q = 2` gradient degeneracy lower bound `\eqref{grad_cond_manifold}` over all parameters
`k \in \mathbb{T}^n` and all critical zeros `a \in \Psi_k`. -/
theorem fourWaveTorus_hasUniformDegeneracyLowerBound (n : ℕ) :
    ∃ C > 0, HasUniformDegeneracyLowerBound (I := fourWaveModel n)
      (fun k : Torus2Pi n ↦ fourWaveOmegaTorus k) C 2 := by
  obtain ⟨C₀, hC₀_pos, hcoord⟩ := fourWave_degeneracy_q_two n
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun k a ha ↦ ?_⟩
  obtain ⟨k_lift, rfl⟩ := surjective_torus2PiCover n k
  obtain ⟨⟨x, y⟩, rfl⟩ := surjective_fourWaveCover n a
  have hcrit_ang : ∀ i : Fin n, IsCriticalFourWaveAngle k_lift x y i :=
    (mem_criticalZeroSet_fourWaveOmegaTorus_iff k_lift x y).mp ha |>.2
  have hcrit : IsCriticalFourWave k_lift x y :=
    (fourWave_critical_point_iff k_lift x y).mpr hcrit_ang
  obtain ⟨r₀, hr₀_pos, hbound⟩ := hcoord k_lift x y hcrit
  let U : Set (FourWaveTorusSpace n) :=
    fourWaveCover n '' Metric.ball (x, y) r₀
  have hU_open : IsOpen U :=
    (isLocalDiffeomorph_fourWaveCover n 1 le_rfl).isOpenMap _ Metric.isOpen_ball
  have haU : fourWaveCover n (x, y) ∈ U := ⟨(x, y), Metric.mem_ball_self hr₀_pos, rfl⟩
  refine ⟨U, hU_open.mem_nhds haU, fun b hbU ↦ ?_⟩
  obtain ⟨⟨x', y'⟩, hball, rfl⟩ := hbU
  let Δx : Fin n → ℝ := x' - x
  let Δy : Fin n → ℝ := y' - y
  have hΔ : ∀ i : Fin n, |Δx i| ≤ r₀ ∧ |Δy i| ≤ r₀ := fun i ↦ by
    have hdist : dist (x', y') (x, y) < r₀ := Metric.mem_ball.mp hball
    rw [Prod.dist_eq, max_lt_iff] at hdist
    have hx_i : |Δx i| < r₀ := by
      simpa only [Δx, Pi.sub_apply, Real.dist_eq] using (dist_le_pi_dist x' x i).trans_lt hdist.1
    have hy_i : |Δy i| < r₀ := by
      simpa only [Δy, Pi.sub_apply, Real.dist_eq] using (dist_le_pi_dist y' y i).trans_lt hdist.2
    exact ⟨hx_i.le, hy_i.le⟩
  let γ : ℝ → FourWaveTorusSpace n := fun t ↦ fourWaveCover n (x + t • Δx, y + t • Δy)
  have hγ_line_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (x + s • Δx, y + s • Δy)) (Δx, Δy) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • Δx) Δx t := by
      simpa using (((hasDerivAt_id t).smul_const Δx).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ y + s • Δy) Δy t := by
      simpa using (((hasDerivAt_id t).smul_const Δy).const_add y)
    exact h1.prodMk h2
  have hγ_smooth : ContMDiffOn 𝓘(ℝ) (fourWaveModel n) 1 γ (Icc (0 : ℝ) 1) := by
    refine ((contMDiff_fourWaveCover n 1).comp ?_).contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ0 : γ 0 = fourWaveCover n (x, y) := by simp [γ]
  have hγ1 : γ 1 = fourWaveCover n (x', y') := by
    simp only [γ, one_smul, Δx, Δy, add_sub_cancel]
  let S : ℝ := ∑ i : Fin n, (Δx i ^ 2 + Δy i ^ 2)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hvel : ∀ t : ℝ, mfderiv 𝓘(ℝ) (fourWaveModel n) γ t (1 : ℝ) =
      ((Δx, Δy) : TangentSpace (fourWaveModel n) (γ t)) := fun t ↦ by
    have hline_mfd := hasMFDerivAt_iff_hasFDerivAt.mpr (hγ_line_deriv t).hasFDerivAt
    have hγ_mfd := (hasMFDerivAt_fourWaveCover n _).comp t hline_mfd
    have h1 : mfderiv 𝓘(ℝ) (fourWaveModel n) γ t (1 : ℝ) =
        ((ContinuousLinearMap.id ℝ ((Fin n → ℝ) × (Fin n → ℝ)) ∘SL
          ContinuousLinearMap.toSpanSingleton ℝ (Δx, Δy)) (1 : ℝ) :
          TangentSpace (fourWaveModel n) (γ t)) :=
      DFunLike.congr_fun hγ_mfd.mfderiv (1 : ℝ)
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    rfl
  have hlen : pathELength (fourWaveModel n) γ 0 1 = ENNReal.ofReal (Real.sqrt S) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have hcon : ∀ t : ℝ, ‖mfderiv 𝓘(ℝ) (fourWaveModel n) γ t (1 : ℝ)‖ₑ =
        ENNReal.ofReal (Real.sqrt S) := fun t ↦ by
      rw [← ofReal_norm]
      congr 1
      rw [norm_eq_sqrt_real_inner, inner_fourWaveTorusSpace, hvel t]
      simp only [S, sq]
    have hfn : (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ) (fourWaveModel n) γ t 1‖ₑ) =
        fun _ ↦ ENNReal.ofReal (Real.sqrt S) := funext hcon
    rw [hfn, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hdist_le : (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ≤
      Real.sqrt S := by
    have he := TauCeti.IsRiemannianManifold.edist_le_pathELength (I := fourWaveModel n)
      hγ_smooth zero_le_one
    rw [hγ0, hγ1, hlen] at he
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg S)] at hto
  have hdist_sq_le :
      (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 2 ≤ S := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hdist_le 2
    rwa [Real.sq_sqrt hS_nonneg] at h1
  have hdist_quart_le :
      (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 4 ≤ S ^ 2 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hdist_sq_le 2
    linarith
  have hgrad_sq : C₀ * (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 4 ≤
      covectorNormGrad (I := fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift))
        (fourWaveCover n (x', y')) ^ 2 := by
    have h1 : C₀ * (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 4 ≤
        C₀ * S ^ 2 := mul_le_mul_of_nonneg_left hdist_quart_le hC₀_pos.le
    have h2 := hbound Δx Δy hΔ
    have hxy' : x + Δx = x' ∧ y + Δy = y' := ⟨add_sub_cancel x x', add_sub_cancel y y'⟩
    rw [hxy'.1, hxy'.2] at h2
    have hcov_sq : covectorNormGrad (I := fourWaveModel n)
        (fourWaveOmegaTorus (torus2PiCover n k_lift)) (fourWaveCover n (x', y')) ^ 2 =
        ∑ i : Fin n, (fourWavePartialX k_lift x' y' i ^ 2 +
          fourWavePartialY k_lift x' y' i ^ 2) := by
      rw [covectorNormGrad_fourWaveOmegaTorus]
      exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hcov_sq]
    exact h1.trans h2
  have hsqrt : Real.sqrt
      (C₀ * (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 4) ≤
      covectorNormGrad (I := fourWaveModel n) (fourWaveOmegaTorus (torus2PiCover n k_lift))
        (fourWaveCover n (x', y')) := by
    have h1 := Real.sqrt_le_sqrt hgrad_sq
    rwa [Real.sqrt_sq (covectorNormGrad_nonneg _ _)] at h1
  have hlhs : Real.sqrt
      (C₀ * (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 4) =
      Real.sqrt C₀ *
        (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ (2 : ℝ) := by
    rw [Real.sqrt_mul hC₀_pos.le,
      show (edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 4 =
        ((edist (fourWaveCover n (x, y)) (fourWaveCover n (x', y'))).toReal ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _), Real.rpow_two]
  rwa [← hlhs]

/-- Pointwise `q = 2` degeneracy lower bound for each fixed `k : Torus2Pi n`, with constant
independent of `k`. -/
theorem fourWaveTorus_hasDegeneracyLowerBound (n : ℕ) :
    ∃ C > 0, ∀ k : Torus2Pi n,
      HasDegeneracyLowerBound (I := fourWaveModel n) (fourWaveOmegaTorus k) C 2 :=
  fourWaveTorus_hasUniformDegeneracyLowerBound n

end Papers.arxiv_2509_21604
