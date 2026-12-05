module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni da Silva Nunes, Jaime Ripoll, "A
   lower bound of the energy functional of a class of vector fields and a characterization of
   the sphere", arXiv:2504.18975 (v1), https://arxiv.org/abs/2504.18975. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.VectorFieldEnergy
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import PaperLib.Geometry.Riemannian.SphereMoments
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Infimum of the Vector-Field Energy Functional on Round Spheres

This module formalizes Theorem `\ref{inf}` of Nunes and Ripoll (`arXiv:2504.18975v1`, Section 2):
for $k > 0$ and $n = d + 1 \ge 2$ ($1 \le d$), the infimum of the vector-field Dirichlet energy
functional
$$F(X) = \frac{\int_{\mathbb{S}_k^n} \|\nabla X\|_{\mathrm{HS}}^2 \, dV}
  {\int_{\mathbb{S}_k^n} \|X\|^2 \, dV}$$
over all nonzero smooth vector fields $X \in \Xi(\mathbb{S}_k^n) \setminus \{0\}$ on the
$n$-dimensional sphere $\mathbb{S}_k^n$ of constant sectional curvature $k^2$ equals $k^2$, and is
attained by the orthogonal projection onto $T\mathbb{S}_k^n$ of any nonzero constant vector field
on $\mathbb{R}^{n+1}$.

## Main declarations

* `Papers.«arxiv-2504.18975».unitSphereConstProjField`: tangential projection onto
  $T\mathbb{S}^{d+1}$ of a constant vector $c \in \mathbb{R}^{d+2}$.
* `Papers.«arxiv-2504.18975».vectorFieldEnergy_unitSphereConstProjField_eq_one`: for $c \ne 0$,
  `unitSphereConstProjField c` has unit energy $F = 1$.
* `Papers.«arxiv-2504.18975».unitSphere_vectorFieldEnergy_ge`: for $1 \le d$, every nonzero smooth
  vector field on $\mathbb{S}^{d+1}$ satisfies $F(X) \ge 1$.
* `Papers.«arxiv-2504.18975».sphereConstProjField`: tangential projection onto $T\mathbb{S}_k^{d+1}$
  of a constant vector $c \in \mathbb{R}^{d+2}$.
* `Papers.«arxiv-2504.18975».sphere_vectorFieldEnergy_ge`,
  `Papers.«arxiv-2504.18975».sphere_vectorFieldEnergy_constProj_eq`,
  `Papers.«arxiv-2504.18975».sInf_sphere_vectorFieldEnergy_eq`: Theorem `\ref{inf}` on
  $\mathbb{S}_k^{d+1}$ for all $k > 0$ and $1 \le d$.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module
  MvPolynomial Riemannian Set VectorField
open PaperLib.Geometry.Riemannian TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal EuclideanSpace InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2504_18975

private abbrev Amb (d : ℕ) := EuclideanSpace ℝ (Fin (d + 2))
private abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : Amb d) 1

private lemma integrable_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finsetSum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### 1. Tangential projection of constant vector fields on the unit sphere -/

section UnitSphereConstantField

/-- The tangential projection onto $T_p \mathbb{S}^{d+1}$ of a constant ambient vector field
$c \in \mathbb{R}^{d+2}$, realized as the round gradient of $q \mapsto \langle c, q \rangle$. -/
@[expose] def unitSphereConstProjField {d : ℕ} (c : EuclideanSpace ℝ (Fin (d + 2)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    TangentSpace (𝓡 (d + 1)) p :=
  TauCeti.Manifold.mgradient (𝓡 (d + 1))
    (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      inner ℝ c (q : EuclideanSpace ℝ (Fin (d + 2)))) p

/-- Definitional unfolding of `unitSphereConstProjField`. -/
theorem unitSphereConstProjField_def {d : ℕ} (c : EuclideanSpace ℝ (Fin (d + 2)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    unitSphereConstProjField c p =
      TauCeti.Manifold.mgradient (𝓡 (d + 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          inner ℝ c (q : EuclideanSpace ℝ (Fin (d + 2)))) p :=
  rfl

private lemma contMDiff_height_unitSphere {d : ℕ} (c : Amb d) :
    ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (fun q : UnitSphere d ↦ inner ℝ c (q : Amb d)) :=
  ((innerSL ℝ c).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

/-- The tangential projection of a constant vector field on $\mathbb{S}^{d+1}$ is smooth. -/
theorem contMDiff_unitSphereConstProjField {d : ℕ} (c : EuclideanSpace ℝ (Fin (d + 2))) :
    ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% (unitSphereConstProjField c)) :=
  TauCeti.Manifold.contMDiff_mgradient (contMDiff_height_unitSphere c)

/-- In ambient coordinates, `unitSphereConstProjField c p` equals $c - \langle c, p \rangle p$. -/
theorem mvfderiv_coe_unitSphereConstProjField {d : ℕ} (c : EuclideanSpace ℝ (Fin (d + 2)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    mvfderiv (𝓡 (d + 1))
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 →
          EuclideanSpace ℝ (Fin (d + 2))) p (unitSphereConstProjField c p) =
      c - inner ℝ c (p : EuclideanSpace ℝ (Fin (d + 2))) •
        (p : EuclideanSpace ℝ (Fin (d + 2))) :=
  TauCeti.mvfderiv_coe_mgradient_inner_coe_sphere c p

/-- The squared norm of `unitSphereConstProjField c` at $p$ is
$\|c\|^2 - \langle c, p \rangle^2$. -/
theorem norm_unitSphereConstProjField_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin (d + 2)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    ‖unitSphereConstProjField c p‖ ^ 2 =
      ‖c‖ ^ 2 - inner ℝ c (p : EuclideanSpace ℝ (Fin (d + 2))) ^ 2 :=
  TauCeti.norm_mgradient_inner_coe_sphere_sq c p

/-- Any nonzero constant vector $c \in \mathbb{R}^{d+2}$ has a nonvanishing tangential projection
on $\mathbb{S}^{d+1}$ ($1 \le d$). -/
theorem unitSphereConstProjField_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {c : EuclideanSpace ℝ (Fin (d + 2))} (hc : c ≠ 0) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      unitSphereConstProjField c p ≠ 0 := by
  by_contra! hall
  have hcoord (i : Fin (d + 2)) : c i ^ 2 = ‖c‖ ^ 2 := by
    let p : UnitSphere d := ⟨EuclideanSpace.single i 1, by simp⟩
    have h0 := congrArg (fun v ↦ ‖v‖ ^ 2) (hall p)
    rw [norm_unitSphereConstProjField_sq] at h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, p,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real] at h0
    linarith
  have hsum : ∑ i : Fin (d + 2), c i ^ 2 = ∑ _i : Fin (d + 2), ‖c‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at hsum
  have hcnorm : 0 < ‖c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

/-- The Levi-Civita covariant derivative of `unitSphereConstProjField c` is
$\nabla_v (\mathrm{proj}_T c) = -\langle c, p \rangle v$. -/
theorem leviCivitaConnection_unitSphereConstProjField {d : ℕ}
    (c : EuclideanSpace ℝ (Fin (d + 2)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)
    (v : TangentSpace (𝓡 (d + 1)) p) :
    (leviCivitaConnection (𝓡 (d + 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1))
        (unitSphereConstProjField c) p v =
      -inner ℝ c (p : EuclideanSpace ℝ (Fin (d + 2))) • v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  let V_ext := extend (EuclideanSpace ℝ (Fin (d + 1))) v
  have hι : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, Amb d) ((↑) : UnitSphere d → Amb d) p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ)
      (fun q : UnitSphere d ↦ inner ℝ c (q : Amb d)) p :=
    (contMDiff_height_unitSphere c p).mdifferentiableAt (by simp)
  have hhι : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ, Amb d)
      (fun q : UnitSphere d ↦ inner ℝ c (q : Amb d) • (q : Amb d)) p := hh.smul hι
  have hmd : MDifferentiableAt (𝓡 (d + 1)) (𝓡 (d + 1)).tangent
      (T% (unitSphereConstProjField c)) p :=
    (contMDiff_unitSphereConstProjField c p).mdifferentiableAt (by simp)
  have hgauss :=
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (d + 1))).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_sphere (m := 2) p) inner_tangentSpace_sphere
      (mdifferentiableAt_extend (𝓡 (d + 1)) (EuclideanSpace ℝ (Fin (d + 1))) v) hmd w
  have hv_ext : V_ext p = v := extend_apply_self (EuclideanSpace ℝ (Fin (d + 1))) v
  rw [← hv_ext, hgauss, extend_apply_self,
    show (fun y : UnitSphere d ↦
        mvfderiv (𝓡 (d + 1)) ((↑) : UnitSphere d → Amb d) y (unitSphereConstProjField c y)) =
      fun y : UnitSphere d ↦ c - inner ℝ c (y : Amb d) • (y : Amb d) from
      funext (mvfderiv_coe_unitSphereConstProjField c),
    mvfderiv_fun_sub mdifferentiableAt_const hhι, mvfderiv_const, mvfderiv_fun_smul hh hι]
  simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    inner_neg_left, inner_add_left, real_inner_smul_left,
    inner_coe_mvfderiv_subtypeVal_sphere, ← inner_tangentSpace_sphere]
  rw [hv_ext]
  ring

private lemma tensorSqNorm_unitSphereConstProjField {d : ℕ} (c : Amb d) (p : UnitSphere d) :
    tensorSqNorm (𝓡 (d + 1)) (fun y ↦
      ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d))
        (unitSphereConstProjField c) y).toLinearMap) p =
      ((d + 1 : ℕ) : ℝ) * inner ℝ c (p : Amb d) ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) p)
  rw [tensorSqNorm_def]
  have hterm (i j : Fin (Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) p))) :
      inner ℝ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d))
          (unitSphereConstProjField c) p (b i)) (b j) ^ 2 =
        if i = j then inner ℝ c (p : Amb d) ^ 2 else 0 := by
    rw [leviCivitaConnection_unitSphereConstProjField, real_inner_smul_left, b.inner_eq_ite]
    split_ifs with hij
    · subst hij; ring
    · ring
  change ∑ i, ∑ j, inner ℝ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d))
      (unitSphereConstProjField c) p (b i)) (b j) ^ 2 = _
  simp only [hterm]
  have hrow (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) p))) :
      (∑ j, if i = j then inner ℝ c (p : Amb d) ^ 2 else 0) = inner ℝ c (p : Amb d) ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ hij ↦ ite_eq_right hij.symm)
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℕ) : ℝ) * _ = _
  rw [finrank_euclideanSpace_fin]

private lemma integral_coord_mul_coord_uniformSphere {d : ℕ} (i j : Fin (d + 2)) :
    ∫ p : UnitSphere d, (p : Amb d) i * (p : Amb d) j ∂uniformSphereMeasure (Amb d) =
      if i = j then 1 / ((d + 2 : ℕ) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    rw [show (fun p : UnitSphere d ↦ (p : Amb d) i * (p : Amb d) i) =
        fun p : UnitSphere d ↦ (p : Amb d) i ^ 2 from funext fun _ ↦ (sq _).symm,
      integral_coord_sq_uniformSphereMeasure (d := d + 1) i]
    push_cast; ring
  · simp only [hij, ite_false]
    obtain ⟨_, _, hmp, _, _⟩ := isometry_reflection_coord_sphere (d := d + 1) i
    have hcomp := hmp.integral_comp
      (coordReflectionSphereIsometry (d := d + 1) i).toHomeomorph.measurableEmbedding
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin ((d + 1) + 1))) 1 ↦
        (q : Amb d) i * (q : Amb d) j)
    have hneg : (fun q : UnitSphere d ↦
          ((coordReflectionSphereIsometry (d := d + 1) i q : UnitSphere d) : Amb d) i *
            ((coordReflectionSphereIsometry (d := d + 1) i q : UnitSphere d) : Amb d) j) =
        fun q : UnitSphere d ↦ -((q : Amb d) i * (q : Amb d) j) := by
      ext q; rw [coe_coordReflectionSphereIsometry_apply, coe_coordReflectionSphereIsometry_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij)]; ring
    rw [hneg, integral_neg] at hcomp; linarith

private lemma integral_inner_sq_riemannianVolume_sphere {d : ℕ} (c : Amb d) :
    ∫ p : UnitSphere d, inner ℝ c (p : Amb d) ^ 2
        ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) =
      (1 / ((d + 2 : ℕ) : ℝ)) * ‖c‖ ^ 2 *
        riemannianTotalVolume (𝓡 (d + 1)) (UnitSphere d) := by
  have hexp : (fun p : UnitSphere d ↦ inner ℝ c (p : Amb d) ^ 2) =
      fun p : UnitSphere d ↦
        ∑ i : Fin (d + 2), ∑ j : Fin (d + 2), (c i * c j) * ((p : Amb d) i * (p : Amb d) j) := by
    ext p; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_trivial]; ring
  have hint (i j : Fin (d + 2)) :
      Integrable (fun p : UnitSphere d ↦ (c i * c j) * ((p : Amb d) i * (p : Amb d) j))
        (uniformSphereMeasure (Amb d)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner (i : Fin (d + 2)) :
      ∑ j : Fin (d + 2), ∫ p : UnitSphere d, (c i * c j) * ((p : Amb d) i * (p : Amb d) j)
        ∂uniformSphereMeasure (Amb d) = (c i ^ 2) * (1 / ((d + 2 : ℕ) : ℝ)) := by
    simp_rw [integral_const_mul, integral_coord_mul_coord_uniformSphere, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure, smul_eq_mul, hexp,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, hinner]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- On the unit sphere $\mathbb{S}^{d+1}$, the tangential projection of any nonzero constant
vector $c \in \mathbb{R}^{d+2}$ has energy $F(\mathrm{proj}_T c) = 1$. -/
theorem vectorFieldEnergy_unitSphereConstProjField_eq_one {d : ℕ}
    {c : EuclideanSpace ℝ (Fin (d + 2))} (hc : c ≠ 0) :
    Riemannian.vectorFieldEnergy (𝓡 (d + 1)) (unitSphereConstProjField c) = 1 := by
  let V := riemannianTotalVolume (𝓡 (d + 1)) (UnitSphere d)
  have hVpos : 0 < V := riemannianTotalVolume_sphere_pos (d := d + 1)
  have hcnorm : 0 < ‖c‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc)
  have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdir : vectorFieldDirichletEnergy (𝓡 (d + 1)) (unitSphereConstProjField c) =
      (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * ‖c‖ ^ 2 * V := by
    rw [vectorFieldDirichletEnergy_def]; simp_rw [tensorSqNorm_unitSphereConstProjField]
    rw [integral_const_mul, integral_inner_sq_riemannianVolume_sphere]; ring
  have hl2 : vectorFieldL2NormSq (𝓡 (d + 1)) (unitSphereConstProjField c) =
      (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * ‖c‖ ^ 2 * V := by
    rw [vectorFieldL2NormSq_def]; simp_rw [norm_unitSphereConstProjField_sq]
    have hint1 : Integrable (fun _ : UnitSphere d ↦ ‖c‖ ^ 2)
        (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
      continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun p : UnitSphere d ↦ inner ℝ c (p : Amb d) ^ 2)
        (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hint1 hint2, integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
      integral_inner_sq_riemannianVolume_sphere,
      show ((d + 2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    field_simp; ring
  rw [vectorFieldEnergy_def, hdir, hl2, div_self]; positivity

end UnitSphereConstantField

/-! ### 2. Energy lower bound on the unit sphere -/

section UnitSphereLowerBound

private def ambientVecAt {d : ℕ} {p : UnitSphere d} (v : TangentSpace (𝓡 (d + 1)) p) : Amb d :=
  mvfderiv (𝓡 (d + 1)) ((↑) : UnitSphere d → Amb d) p v

private def ambientVec {d : ℕ} (X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p)
    (p : UnitSphere d) : Amb d :=
  ambientVecAt (X p)

private lemma inner_coe_ambientVecAt {d : ℕ} {p : UnitSphere d}
    (v : TangentSpace (𝓡 (d + 1)) p) :
    inner ℝ (p : Amb d) (ambientVecAt v) = 0 :=
  inner_coe_mvfderiv_subtypeVal_sphere p v

private lemma inner_ambientVecAt {d : ℕ} {p : UnitSphere d}
    (u v : TangentSpace (𝓡 (d + 1)) p) :
    inner ℝ (ambientVecAt u) (ambientVecAt v) = inner ℝ u v :=
  (inner_tangentSpace_sphere p u v).symm

private lemma norm_ambientVecAt_sq {d : ℕ} {p : UnitSphere d}
    (v : TangentSpace (𝓡 (d + 1)) p) :
    ‖ambientVecAt v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_ambientVecAt, real_inner_self_eq_norm_sq]

private lemma contMDiff_ambientVec {d : ℕ}
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X)) :
    ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, Amb d) ∞ (ambientVec X) :=
  ((contMDiff_coe_sphere (m := ∞)).contMDiff_mvfderiv_apply le_rfl).comp hX

private lemma mvfderiv_ambientVec {d : ℕ}
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (p : UnitSphere d) (v : TangentSpace (𝓡 (d + 1)) p) :
    mvfderiv (𝓡 (d + 1)) (ambientVec X) p v =
      ambientVecAt ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p v) -
        inner ℝ (X p) v • (p : Amb d) := by
  let z := mvfderiv (𝓡 (d + 1)) (ambientVec X) p v
  let w := ambientVecAt ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p v)
  have hp : inner ℝ (p : Amb d) (p : Amb d) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  have hnorm : inner ℝ (p : Amb d) z = -inner ℝ (X p) v := by
    have h0 := congrArg (fun f ↦ mvfderiv (𝓡 (d + 1)) f p v)
      (funext (fun y ↦ inner_coe_ambientVecAt (X y)) :
        (fun y : UnitSphere d ↦ inner ℝ (y : Amb d) (ambientVec X y)) = fun _ ↦ 0)
    rw [TauCeti.mvfderiv_inner_apply
          ((contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero)
          ((contMDiff_ambientVec hX p).mdifferentiableAt (by simp)),
        mvfderiv_const, zero_apply] at h0
    have h1 : inner ℝ (mvfderiv (𝓡 (d + 1)) ((↑) : UnitSphere d → Amb d) p v) (ambientVec X p) =
        inner ℝ (X p) v := by
      dsimp only [ambientVec, ambientVecAt]
      rw [← inner_tangentSpace_sphere, real_inner_comm]
    linarith
  have htan_mem : z - inner ℝ (p : Amb d) z • (p : Amb d) - w ∈ (ℝ ∙ (p : Amb d))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_sub_right,
      real_inner_smul_right, hp, inner_coe_ambientVecAt]; ring
  have htan_zero : z - inner ℝ (p : Amb d) z • (p : Amb d) - w = 0 := by
    let u : (ℝ ∙ (p : Amb d))ᗮ := ⟨_, htan_mem⟩
    change (u : Amb d) = 0
    rw [Submodule.coe_eq_zero, ← norm_eq_zero,
      ← LinearIsometryEquiv.norm_map (R := ℝ) (sphereTangentEquiv (n := d + 1) p).symm u,
      norm_eq_zero]
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    set q := (sphereTangentEquiv (n := d + 1) p).symm u
    let Q_ext := extend (EuclideanSpace ℝ (Fin (d + 1))) q
    have hq_ext : Q_ext p = q := extend_apply_self (EuclideanSpace ℝ (Fin (d + 1))) q
    have hq : mvfderiv (𝓡 (d + 1)) ((↑) : UnitSphere d → Amb d) p q = (u : Amb d) := by
      rw [mvfderiv_apply_eq_mfderiv_apply, ← coe_sphereTangentEquiv_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [inner_tangentSpace_sphere, hq]
    dsimp only [u]
    have hgauss :=
      (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (d + 1))).inner_apply_eq_inner_mvfderiv
        (contMDiff_coe_sphere (m := 2) p) inner_tangentSpace_sphere
        (mdifferentiableAt_extend (𝓡 (d + 1)) (EuclideanSpace ℝ (Fin (d + 1))) v)
        ((hX p).mdifferentiableAt (by simp)) q
    rw [extend_apply_self] at hgauss
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp htan_mem, mul_zero, sub_zero]
    have hzq : inner ℝ z (z - inner ℝ (p : Amb d) z • (p : Amb d) - w) =
        inner ℝ w (z - inner ℝ (p : Amb d) z • (p : Amb d) - w) := by
      have hu : (u : Amb d) = z - inner ℝ (p : Amb d) z • (p : Amb d) - w := rfl
      rw [← hu, ← hq]
      dsimp only [z]
      rw [show ambientVec X = fun y ↦ mvfderiv (𝓡 (d + 1)) ((↑) : UnitSphere d → Amb d) y (X y)
            from rfl,
        ← hgauss, inner_tangentSpace_sphere]
      rfl
    linarith
  calc z = (z - inner ℝ (p : Amb d) z • (p : Amb d) - w) +
          (w + inner ℝ (p : Amb d) z • (p : Amb d)) := by abel
    _ = w - inner ℝ (X p) v • (p : Amb d) := by
      rw [htan_zero, hnorm, zero_add, neg_smul, sub_eq_add_neg]

private def coordField {d : ℕ} (X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p)
    (a : Fin (d + 2)) (p : UnitSphere d) : ℝ :=
  inner ℝ (ambientVec X p) (EuclideanSpace.single a 1)

private lemma coordField_eq_apply {d : ℕ}
    (X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p) (a : Fin (d + 2)) (p : UnitSphere d) :
    coordField X a p = (ambientVec X p) a := by
  simp [coordField, EuclideanSpace.inner_single_right]

private lemma coordField_eq_innerSL {d : ℕ}
    (X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p) (a : Fin (d + 2)) :
    coordField X a = innerSL ℝ (EuclideanSpace.single a (1 : ℝ)) ∘ ambientVec X :=
  funext fun y ↦ by
    simp only [coordField, Function.comp_apply, innerSL_apply_apply, real_inner_comm]

private lemma contMDiff_coordField {d : ℕ}
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (a : Fin (d + 2)) :
    ContMDiff (𝓡 (d + 1)) 𝓘(ℝ) ∞ (coordField X a) := by
  rw [coordField_eq_innerSL]
  exact (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).contDiff.contMDiff.comp
    (contMDiff_ambientVec hX)

private lemma sum_norm_sq_mgradient_coordField {d : ℕ}
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (p : UnitSphere d) :
    ∑ a : Fin (d + 2), ‖mgradient (𝓡 (d + 1)) (coordField X a) p‖ ^ 2 =
      tensorSqNorm (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X y).toLinearMap) p +
        ‖X p‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) p)
  have hp : ‖(p : Amb d)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere p, one_pow]
  have hgrad_inner (a : Fin (d + 2)) (v : TangentSpace (𝓡 (d + 1)) p) :
      inner ℝ (mgradient (𝓡 (d + 1)) (coordField X a) p) v =
        (ambientVecAt ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p v) -
          inner ℝ (X p) v • (p : Amb d)) a := by
    rw [TauCeti.Manifold.inner_mgradient, coordField_eq_innerSL,
      (innerSL ℝ (EuclideanSpace.single a (1 : ℝ))).mvfderiv_comp_apply
        ((contMDiff_ambientVec hX p).mdifferentiableAt (by simp)),
      innerSL_apply_apply, mvfderiv_ambientVec hX, real_inner_comm]
    simp [EuclideanSpace.inner_single_right]
  have hparseval_T (w : TangentSpace (𝓡 (d + 1)) p) :
      ‖w‖ ^ 2 = ∑ i, inner ℝ w (b i) ^ 2 := by
    calc ‖w‖ ^ 2 = inner ℝ w w := (real_inner_self_eq_norm_sq w).symm
      _ = inner ℝ w (∑ i, inner ℝ (b i) w • b i) := by rw [b.sum_repr' w]
      _ = ∑ i, inner ℝ w (b i) ^ 2 := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_smul_right, real_inner_comm (b i) w, sq]
  calc ∑ a : Fin (d + 2), ‖mgradient (𝓡 (d + 1)) (coordField X a) p‖ ^ 2
      = ∑ a : Fin (d + 2), ∑ i,
          inner ℝ (mgradient (𝓡 (d + 1)) (coordField X a) p) (b i) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ hparseval_T _
    _ = ∑ i, ∑ a : Fin (d + 2),
          (ambientVecAt ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p (b i)) -
            inner ℝ (X p) (b i) • (p : Amb d)) a ^ 2 := by
        rw [Finset.sum_comm]; simp_rw [hgrad_inner]
    _ = ∑ i, ‖ambientVecAt ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p (b i)) -
          inner ℝ (X p) (b i) • (p : Amb d)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (EuclideanSpace.real_norm_sq_eq _).symm
    _ = ∑ i, (‖(leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p (b i)‖ ^ 2 +
          inner ℝ (X p) (b i) ^ 2) := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_sub_sq_real, norm_ambientVecAt_sq, real_inner_smul_right,
          real_inner_comm (p : Amb d),
          inner_coe_ambientVecAt, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp]; ring
    _ = (∑ i, ‖(leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X p (b i)‖ ^ 2) +
          (∑ i, inner ℝ (X p) (b i) ^ 2) := Finset.sum_add_distrib
    _ = tensorSqNorm (𝓡 (d + 1))
          (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X y).toLinearMap) p +
          ‖X p‖ ^ 2 := by
        rw [tensorSqNorm_def, ← hparseval_T (X p)]
        exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ hparseval_T _)

private lemma sum_coordField_sq {d : ℕ}
    (X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p) (p : UnitSphere d) :
    ∑ a : Fin (d + 2), coordField X a p ^ 2 = ‖X p‖ ^ 2 := by
  simp_rw [coordField_eq_apply]; rw [← EuclideanSpace.real_norm_sq_eq]
  exact norm_ambientVecAt_sq (X p)

private lemma integral_coordField_unitSphereConstProjField {d : ℕ}
    (c : Amb d) (a : Fin (d + 2)) :
    ∫ p : UnitSphere d, coordField (unitSphereConstProjField c) a p
        ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) =
      (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) *
        riemannianTotalVolume (𝓡 (d + 1)) (UnitSphere d) * c a := by
  let V := riemannianTotalVolume (𝓡 (d + 1)) (UnitSphere d)
  have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : (fun p : UnitSphere d ↦ coordField (unitSphereConstProjField c) a p) =
      fun p : UnitSphere d ↦
        c a - ∑ b : Fin (d + 2), c b * ((p : Amb d) b * (p : Amb d) a) := by
    ext p; rw [coordField_eq_apply, ambientVec, ambientVecAt, mvfderiv_coe_unitSphereConstProjField]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Finset.sum_mul]
    exact congrArg (c a - ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
  have hint1 : Integrable (fun _ : UnitSphere d ↦ c a)
      (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable
      (fun p : UnitSphere d ↦ ∑ b : Fin (d + 2), c b * ((p : Amb d) b * (p : Amb d) a))
      (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b (b : Fin (d + 2)) :
      Integrable (fun p : UnitSphere d ↦ c b * ((p : Amb d) b * (p : Amb d) a))
        (uniformSphereMeasure (Amb d)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hexp, integral_sub hint1 hint2, integral_const, smul_eq_mul, ← riemannianTotalVolume_def,
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure, smul_eq_mul,
    integral_finsetSum _ fun b _ ↦ hint_b b]
  simp_rw [integral_const_mul, integral_coord_mul_coord_uniformSphere, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast; field_simp; ring

private lemma vectorFieldDirichletInner_unitSphereConstProjField {d : ℕ}
    {Y : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hY : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Y))
    (c : Amb d) :
    vectorFieldDirichletInner (𝓡 (d + 1)) Y (unitSphereConstProjField c) =
      vectorFieldL2Inner (𝓡 (d + 1)) (unitSphereConstProjField c) Y := by
  have hpt (p : UnitSphere d) :
      tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d))
          (unitSphereConstProjField c) p).toLinearMap =
      -(inner ℝ c (p : Amb d) * divergence (𝓡 (d + 1)) Y p) := by
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) p)
    rw [tensorInner_def, divergence_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    have hterm (i j : Fin (Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) p))) :
        inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap (b i)) (b j) *
          inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d))
            (unitSphereConstProjField c) p).toLinearMap (b i)) (b j) =
          if i = j then
            -inner ℝ c (p : Amb d) *
              inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap (b i))
                (b i)
          else 0 := by
      simp only [ContinuousLinearMap.coe_coe]
      rw [leviCivitaConnection_unitSphereConstProjField, real_inner_smul_left, b.inner_eq_ite]
      split_ifs with hij
      · subst hij; ring
      · ring
    change ∑ i, ∑ j,
        inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap (b i)) (b j) *
          inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d))
            (unitSphereConstProjField c) p).toLinearMap (b i)) (b j) = _
    have hrow (i : Fin (Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) p))) :
        (∑ j, if i = j then
          -inner ℝ c (p : Amb d) *
            inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap (b i))
              (b i)
        else 0) =
          -inner ℝ c (p : Amb d) *
            inner ℝ (((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap (b i))
              (b i) := by
      rw [Finset.sum_eq_single i (fun j _ hij ↦ ite_eq_right hij.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left rfl]
    simp only [hterm, hrow]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i)])
  rw [vectorFieldDirichletInner_def, vectorFieldL2Inner_def]
  simp_rw [hpt]
  rw [integral_neg,
    TauCeti.Manifold.integral_mul_divergence
      ((contMDiff_height_unitSphere c).of_le (by simp))
      (HasCompactSupport.of_compactSpace _)
      (hY.of_le (by simp)),
    neg_neg]
  exact integral_congr_ae (.of_forall fun p ↦ (TauCeti.Manifold.inner_mgradient (Y p)).symm)

private lemma integrable_tensorSqNorm_leviCivita_sphere {d : ℕ}
    {Z : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hZ : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Z)) :
    Integrable (fun p : UnitSphere d ↦ tensorSqNorm (𝓡 (d + 1))
      (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Z y).toLinearMap) p)
      (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) := by
  have hdiff : Continuous (fun p : UnitSphere d ↦
      ∑ a : Fin (d + 2), ‖mgradient (𝓡 (d + 1)) (coordField Z a) p‖ ^ 2) := by
    have ht (a : Fin (d + 2)) : Continuous
        (fun p : UnitSphere d ↦ ‖mgradient (𝓡 (d + 1)) (coordField Z a) p‖ ^ 2) :=
      ((contMDiff_mgradient (n := ∞) (contMDiff_coordField hZ a)).continuous.norm_bundle).pow 2
    fun_prop
  refine (hdiff.sub ((hZ.continuous.norm_bundle).pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.congr (.of_forall fun p ↦ ?_)
  dsimp only [Pi.sub_apply, Pi.pow_apply]
  rw [sum_norm_sq_mgradient_coordField hZ p, add_sub_cancel_right]

private lemma tensorInner_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A B : V →ₗ[ℝ] V) :
    tensorInner A B = tensorInner B A := by
  rw [tensorInner_def, tensorInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma tensorInner_add_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A B C : V →ₗ[ℝ] V) :
    tensorInner (A + B) C = tensorInner A C + tensorInner B C := by
  rw [tensorInner_symm, tensorInner_add_right, tensorInner_symm C A, tensorInner_symm C B]

private lemma tensorSqNorm_eq_tensorInner_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (A : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    tensorSqNorm I A x = tensorInner (A x) (A x) := by
  simp only [tensorInner_def, tensorSqNorm_def, sq]

private lemma tensorInner_eq_polarization {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (A B : V →ₗ[ℝ] V) :
    tensorInner A B =
      (1 / 2 : ℝ) * (tensorInner (A + B) (A + B) - tensorInner A A - tensorInner B B) := by
  rw [tensorInner_add_left, tensorInner_add_right, tensorInner_add_right, tensorInner_symm B A]
  ring

private lemma tensorInner_leviCivita_eq_polarization_sphere {d : ℕ}
    {U W : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hU : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% U))
    (hW : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% W))
    (p : UnitSphere d) :
    tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) U p).toLinearMap
      ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) W p).toLinearMap =
    (1 / 2 : ℝ) * (
      tensorSqNorm (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) (U + W) y).toLinearMap) p -
      tensorSqNorm (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) U y).toLinearMap) p -
      tensorSqNorm (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) W y).toLinearMap) p) := by
  have hadd := (leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)).isCovariantDerivativeOnUniv.add
    ((hU p).mdifferentiableAt (by simp)) ((hW p).mdifferentiableAt (by simp))
  rw [tensorSqNorm_eq_tensorInner_self (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) (U + W) y).toLinearMap) p,
    tensorSqNorm_eq_tensorInner_self (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) U y).toLinearMap) p,
    tensorSqNorm_eq_tensorInner_self (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) W y).toLinearMap) p]
  have hcov_add :
      ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) (U + W) p).toLinearMap =
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) U p).toLinearMap +
          ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) W p).toLinearMap := by
    ext v; exact DFunLike.congr_fun hadd v
  rw [hcov_add, tensorInner_eq_polarization]

private lemma vectorFieldDirichletEnergy_add_of_inner_zero {d : ℕ}
    {Y P : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hY : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Y))
    (hP : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% P))
    (hYP : vectorFieldDirichletInner (𝓡 (d + 1)) Y P = 0) :
    vectorFieldDirichletEnergy (𝓡 (d + 1)) (Y + P) =
      vectorFieldDirichletEnergy (𝓡 (d + 1)) Y + vectorFieldDirichletEnergy (𝓡 (d + 1)) P := by
  rw [← vectorFieldDirichletInner_self, vectorFieldDirichletInner_def]
  have hcont (U W : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p)
      (hU : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% U))
      (hW : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% W)) :
      Integrable (fun p : UnitSphere d ↦
        tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) U p).toLinearMap
          ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) W p).toLinearMap)
        (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) := by
    have h1 := integrable_tensorSqNorm_leviCivita_sphere (hU.add_section hW)
    have h2 := integrable_tensorSqNorm_leviCivita_sphere hU
    have h3 := integrable_tensorSqNorm_leviCivita_sphere hW
    exact (((h1.sub h2).sub h3).const_mul (1 / 2 : ℝ)).congr
      (.of_forall fun p ↦ (tensorInner_leviCivita_eq_polarization_sphere hU hW p).symm)
  have hpt (p : UnitSphere d) :
      tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) (Y + P) p).toLinearMap
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) (Y + P) p).toLinearMap =
      tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap +
      2 * tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap +
      tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap := by
    have hadd := (leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)).isCovariantDerivativeOnUniv.add
      ((hY p).mdifferentiableAt (by simp)) ((hP p).mdifferentiableAt (by simp))
    have hcov_add :
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) (Y + P) p).toLinearMap =
          ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap +
            ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap := by
      ext v; exact DFunLike.congr_fun hadd v
    rw [hcov_add, tensorInner_add_left, tensorInner_add_right, tensorInner_add_right,
      tensorInner_symm ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap]
    ring
  simp_rw [hpt]
  rw [integral_add
        (f := fun p ↦
          tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
            ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap +
          2 * tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
            ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap)
        (g := fun p ↦
          tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap
            ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap)
        ((hcont Y Y hY hY).add ((hcont Y P hY hP).const_mul 2)) (hcont P P hP hP),
    integral_add
        (f := fun p ↦
          tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
            ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap)
        (g := fun p ↦
          2 * tensorInner ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) Y p).toLinearMap
            ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) P p).toLinearMap)
        (hcont Y Y hY hY) ((hcont Y P hY hP).const_mul 2),
    integral_const_mul, ← vectorFieldDirichletInner_def, ← vectorFieldDirichletInner_def,
    ← vectorFieldDirichletInner_def, vectorFieldDirichletInner_self,
    vectorFieldDirichletInner_self, hYP]
  ring

private lemma vectorFieldL2NormSq_add_of_inner_zero {d : ℕ}
    {Y P : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hY : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Y))
    (hP : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% P))
    (hYP : vectorFieldL2Inner (𝓡 (d + 1)) Y P = 0) :
    vectorFieldL2NormSq (𝓡 (d + 1)) (Y + P) =
      vectorFieldL2NormSq (𝓡 (d + 1)) Y + vectorFieldL2NormSq (𝓡 (d + 1)) P := by
  rw [vectorFieldL2NormSq_def]
  simp_rw [Pi.add_apply, norm_add_sq_real]
  have hint_Y : Integrable (fun p : UnitSphere d ↦ ‖Y p‖ ^ 2)
      (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
    (hY.continuous.norm_bundle).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_P : Integrable (fun p : UnitSphere d ↦ ‖P p‖ ^ 2)
      (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
    (hP.continuous.norm_bundle).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIYP : Integrable (fun p : UnitSphere d ↦ inner ℝ (Y p) (P p))
      (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
    (hY.continuous.inner_bundle hP.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add
        (f := fun p ↦ ‖Y p‖ ^ 2 + 2 * inner ℝ (Y p) (P p))
        (g := fun p ↦ ‖P p‖ ^ 2)
        (hint_Y.add (hIYP.const_mul 2)) hint_P,
    integral_add
        (f := fun p ↦ ‖Y p‖ ^ 2)
        (g := fun p ↦ 2 * inner ℝ (Y p) (P p))
        hint_Y (hIYP.const_mul 2),
    integral_const_mul,
    ← vectorFieldL2NormSq_def, ← vectorFieldL2NormSq_def, ← vectorFieldL2Inner_def, hYP]
  ring

/-- **Energy lower bound on the unit sphere $\mathbb{S}^{d+1}$ ($1 \le d$).**
Every nonzero smooth vector field $X$ on $\mathbb{S}^{d+1}$ satisfies $F(X) \ge 1$. -/
theorem unitSphere_vectorFieldEnergy_ge {d : ℕ} (hd : 1 ≤ d)
    {X : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1,
      TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (hne : ∃ p, X p ≠ 0) :
    1 ≤ Riemannian.vectorFieldEnergy (𝓡 (d + 1)) X := by
  let V := riemannianTotalVolume (𝓡 (d + 1)) (UnitSphere d)
  have hVpos : 0 < V := riemannianTotalVolume_sphere_pos (d := d + 1)
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  let c : Amb d := WithLp.toLp 2 fun a : Fin (d + 2) ↦
    (((d + 2 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * V)) *
      ∫ p : UnitSphere d, coordField X a p ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d)
  let P : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p := unitSphereConstProjField c
  let Y : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p := X - P
  have hP_cd : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% P) :=
    contMDiff_unitSphereConstProjField c
  have hY_cd : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Y) := hX.sub_section hP_cd
  have hY_mean (a : Fin (d + 2)) :
      ∫ p : UnitSphere d, coordField Y a p ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) = 0 := by
    have hsub : coordField Y a = fun p ↦ coordField X a p - coordField P a p :=
      funext fun p ↦ by
        simp only [coordField, ambientVec, ambientVecAt, Y, Pi.sub_apply, map_sub, inner_sub_left]
    have hint (Z : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p)
        (hZ : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Z)) :
        Integrable (coordField Z a) (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
      (contMDiff_coordField hZ a).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hsub, integral_sub (hint X hX) (hint P hP_cd),
      integral_coordField_unitSphereConstProjField]
    have hcancel : (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * V *
        (((d + 2 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * V)) = 1 := by field_simp
    change _ - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * V *
      ((((d + 2 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) * V)) * _) = 0
    rw [← mul_assoc, hcancel, one_mul, sub_self]
  have hint_norm (Z : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p)
      (hZ : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% Z)) :
      Integrable (fun p : UnitSphere d ↦ ‖Z p‖ ^ 2)
        (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
    (hZ.continuous.norm_bundle).pow 2 |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hY_spec (a : Fin (d + 2)) :
      ((d + 1 : ℕ) : ℝ) *
          ∫ p : UnitSphere d, coordField Y a p ^ 2 ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) ≤
        ∫ p : UnitSphere d, ‖mgradient (𝓡 (d + 1)) (coordField Y a) p‖ ^ 2
          ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) := by
    have hbound := le_integral_norm_sq_mgradient_sphere_of_ortho (d := d + 1)
      (contMDiff_coordField hY_cd a) 1 fun ℓ hℓ Q hQ ↦ by
        have hℓ0 : ℓ = 0 := Nat.lt_one_iff.mp hℓ; subst hℓ0
        obtain ⟨hQhom, _⟩ := mem_harmonicSubmodule_iff.mp hQ
        rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
          MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hQhom
        rw [hQhom]
        simp_rw [MvPolynomial.sphereEval_apply, MvPolynomial.eval_C, mul_comm _ (Q.coeff 0)]
        rw [integral_const_mul, hY_mean a, mul_zero]
    have hcoeff : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) - 1) =
        ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [hcoeff] at hbound
  have hY_dir_ge :
      vectorFieldL2NormSq (𝓡 (d + 1)) Y ≤ vectorFieldDirichletEnergy (𝓡 (d + 1)) Y := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hY_spec a
    have hint_sq (a : Fin (d + 2)) :
        Integrable (fun p : UnitSphere d ↦ coordField Y a p ^ 2)
          (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
      ((contMDiff_coordField hY_cd a).continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_grad (a : Fin (d + 2)) :
        Integrable (fun p : UnitSphere d ↦ ‖mgradient (𝓡 (d + 1)) (coordField Y a) p‖ ^ 2)
          (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
      (((contMDiff_mgradient (n := ∞)
        (contMDiff_coordField hY_cd a)).continuous.norm_bundle).pow
        2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun a _ ↦ hint_sq a,
      ← integral_finsetSum _ fun a _ ↦ hint_grad a] at hsum
    simp_rw [sum_coordField_sq, sum_norm_sq_mgradient_coordField hY_cd] at hsum
    rw [integral_add (integrable_tensorSqNorm_leviCivita_sphere hY_cd) (hint_norm Y hY_cd),
      ← vectorFieldDirichletEnergy_def, ← vectorFieldL2NormSq_def] at hsum
    push_cast at hsum
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hL2_nonneg : 0 ≤ vectorFieldL2NormSq (𝓡 (d + 1)) Y :=
      vectorFieldL2NormSq_nonneg (𝓡 (d + 1)) Y
    nlinarith
  have hYP_l2 : vectorFieldL2Inner (𝓡 (d + 1)) Y P = 0 := by
    rw [vectorFieldL2Inner_def]
    have hpt (p : UnitSphere d) :
        inner ℝ (Y p) (P p) = ∑ a : Fin (d + 2), c a * coordField Y a p := by
      rw [← inner_ambientVecAt]
      dsimp only [ambientVecAt, P]
      have hperp :
          inner ℝ (mvfderiv (𝓡 (d + 1)) ((↑) : UnitSphere d → Amb d) p (Y p)) (p : Amb d) = 0 := by
        rw [real_inner_comm]
        exact inner_coe_mvfderiv_subtypeVal_sphere p (Y p)
      rw [mvfderiv_coe_unitSphereConstProjField, inner_sub_right,
        real_inner_smul_right, hperp, mul_zero, sub_zero,
        real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [coordField_eq_apply, ambientVec, ambientVecAt, star_trivial, mul_comm]
    simp_rw [hpt]
    have hint_yp (a : Fin (d + 2)) :
        Integrable (fun p : UnitSphere d ↦ c a * coordField Y a p)
          (riemannianVolume (𝓡 (d + 1)) (UnitSphere d)) :=
      (continuous_const.mul
        (contMDiff_coordField hY_cd a).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun a _ ↦ hint_yp a]
    simp_rw [integral_const_mul, hY_mean, mul_zero, Finset.sum_const_zero]
  have hYP_dir : vectorFieldDirichletInner (𝓡 (d + 1)) Y P = 0 := by
    rw [vectorFieldDirichletInner_unitSphereConstProjField hY_cd, vectorFieldL2Inner_def]
    simp_rw [real_inner_comm (Y _)]; exact hYP_l2
  have hP_dir_eq : vectorFieldDirichletEnergy (𝓡 (d + 1)) P =
      vectorFieldL2NormSq (𝓡 (d + 1)) P := by
    by_cases hc0 : c = 0
    · have hP0 : P = 0 := funext fun p ↦ by
        simp [P, unitSphereConstProjField_def, hc0]
      simp [hP0]
    · have hE := vectorFieldEnergy_unitSphereConstProjField_eq_one hc0
      have hpos := vectorFieldL2NormSq_pos (𝓡 (d + 1)) hP_cd.continuous
        (unitSphereConstProjField_ne_zero hd hc0)
      rw [vectorFieldEnergy_def, div_eq_one_iff_eq hpos.ne'] at hE
      exact hE
  have hX_eq : X = Y + P := funext fun p ↦ (sub_add_cancel (X p) (P p)).symm
  have hX_dir : vectorFieldDirichletEnergy (𝓡 (d + 1)) X =
      vectorFieldDirichletEnergy (𝓡 (d + 1)) Y + vectorFieldDirichletEnergy (𝓡 (d + 1)) P := by
    rw [hX_eq]
    exact vectorFieldDirichletEnergy_add_of_inner_zero hY_cd hP_cd hYP_dir
  have hX_l2 : vectorFieldL2NormSq (𝓡 (d + 1)) X =
      vectorFieldL2NormSq (𝓡 (d + 1)) Y + vectorFieldL2NormSq (𝓡 (d + 1)) P := by
    rw [hX_eq]
    exact vectorFieldL2NormSq_add_of_inner_zero hY_cd hP_cd hYP_l2
  rw [vectorFieldEnergy_def, one_le_div (vectorFieldL2NormSq_pos (𝓡 (d + 1)) hX.continuous hne),
    hX_l2, hX_dir]
  linarith

end UnitSphereLowerBound

/-! ### 3. Rescaling to $\mathbb{S}_k^{d+1}$ of constant sectional curvature $k^2$ -/

section RadiusRescaling

private abbrev SphereOfCurvature (d : ℕ) (k : ℝ) (hk : 0 < k) :=
  TauCeti.WithMetric
    (TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1) (1 / k) (one_div_pos.mpr hk))

/-- The orthogonal projection onto $T \mathbb{S}_k^{d+1}$ of a constant ambient vector field
$c \in \mathbb{R}^{d+2}$ on the sphere $\mathbb{S}_k^{d+1}$ of radius $1/k$ and constant sectional
curvature $k^2$. -/
@[expose] def sphereConstProjField {d : ℕ} (k : ℝ) (hk : 0 < k)
    (c : EuclideanSpace ℝ (Fin (d + 2)))
    (x : TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / k) (one_div_pos.mpr hk))) :
    TangentSpace (𝓡 (d + 1)) x :=
  VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric
    (unitSphereConstProjField c) x

/-- Definitional unfolding of `sphereConstProjField`. -/
theorem sphereConstProjField_def {d : ℕ} (k : ℝ) (hk : 0 < k)
    (c : EuclideanSpace ℝ (Fin (d + 2)))
    (x : TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / k) (one_div_pos.mpr hk))) :
    sphereConstProjField k hk c x =
      VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric
        (unitSphereConstProjField c) x :=
  rfl

private lemma isLocalRiemannianIsometry_ofWithMetric {d : ℕ} (k : ℝ) (hk : 0 < k) :
    let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
      (1 / k) (one_div_pos.mpr hk)
    let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_k.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (TauCeti.WithMetric.ofWithMetric : SphereOfCurvature d k hk → UnitSphere d) := by
  let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
    (1 / k) (one_div_pos.mpr hk)
  let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
    ⟨g_k.toRiemannianMetric⟩
  refine
    { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun x ↦ ?_
      inner_mfderiv := fun x v w ↦ (TauCeti.WithMetric.inner_def x v w).symm }
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
  exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩

private lemma isLocalRiemannianIsometry_toWithMetric {d : ℕ} (k : ℝ) (hk : 0 < k) :
    let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
      (1 / k) (one_div_pos.mpr hk)
    let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_k.toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (TauCeti.WithMetric.toWithMetric g_k : UnitSphere d → SphereOfCurvature d k hk) := by
  let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
    (1 / k) (one_div_pos.mpr hk)
  let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
    ⟨g_k.toRiemannianMetric⟩
  refine
    { contMDiff := TauCeti.WithMetric.contMDiff_toWithMetric
      isInvertible_mfderiv := fun p ↦ ?_
      inner_mfderiv := fun p v w ↦ ?_ }
  · rw [TauCeti.WithMetric.mfderiv_toWithMetric]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rfl

private lemma leviCivitaConnection_ofWithMetric_mpullback {d : ℕ} (k : ℝ) (hk : 0 < k)
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (x : SphereOfCurvature d k hk) (v : TangentSpace (𝓡 (d + 1)) x) :
    mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x
      ((leviCivitaConnection (𝓡 (d + 1)) (SphereOfCurvature d k hk))
        (VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric X) x v) =
    (leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X x.ofWithMetric
      (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x v) := by
  let r : ℝ := 1 / k
  have hr : 0 < r := one_div_pos.mpr hk
  let g_0 : ContMDiffRiemannianMetric (𝓡 (d + 1)) ω (EuclideanSpace ℝ (Fin (d + 1)))
      (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
    sphereRoundMetric (E := Amb d) (n := d + 1)
  let g_resc : ContMDiffRiemannianMetric (𝓡 (d + 1)) ω (EuclideanSpace ℝ (Fin (d + 1)))
      (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
    g_0.rescale (fun _ ↦ r ^ 2) contMDiff_const (fun _ ↦ pow_pos hr 2)
  have h1 :
      mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x
        ((leviCivitaConnection (𝓡 (d + 1)) (SphereOfCurvature d k hk))
          (VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric X) x v) =
      (let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
          ⟨g_resc.toRiemannianMetric⟩;
        (leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X x.ofWithMetric
          (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x v)) := by
    let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_resc.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle (𝓡 (d + 1)) 1 (EuclideanSpace ℝ (Fin (d + 1)))
        (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) le_top
    have hiso : TauCeti.IsLocalRiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
        (TauCeti.WithMetric.ofWithMetric : SphereOfCurvature d k hk → UnitSphere d) :=
      { contMDiff := TauCeti.WithMetric.contMDiff_ofWithMetric
        isInvertible_mfderiv := fun y ↦ by
          rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
          exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
        inner_mfderiv := fun y u w ↦ by
          rw [TauCeti.WithMetric.inner_def]
          change g_resc.inner y.ofWithMetric
              (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric y u)
              (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric y w) =
            (TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
                (1 / k) (one_div_pos.mpr hk)).inner y.ofWithMetric
              (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric y u)
              (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric y w)
          dsimp only [g_resc, g_0]
          rw [Bundle.ContMDiffRiemannianMetric.rescale_inner, sphereRoundMetric_inner,
            sphereRoundMetricOfRadius_inner, inner_tangentSpace_sphere] }
    exact hiso.mfderiv_leviCivitaConnection_mpullback
      ((hX x.ofWithMetric).mdifferentiableAt (by simp)) v
  have h2 := Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_const_apply
    g_0 le_top (pow_pos hr 2)
    ((hX x.ofWithMetric).mdifferentiableAt (by simp))
  have h2' := DFunLike.congr_fun h2
    (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x v)
  exact h1.trans h2'

private lemma inner_leviCivitaConnection_ofWithMetric_sq {d : ℕ} (k : ℝ) (hk : 0 < k)
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (x : SphereOfCurvature d k hk) (u w : TangentSpace (𝓡 (d + 1)) x) :
    (inner ℝ
        ((leviCivitaConnection (𝓡 (d + 1)) (SphereOfCurvature d k hk))
          (VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric X) x u)
        w) ^ 2 =
      (inner ℝ
        ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X x.ofWithMetric
          ((1 / k) • mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x u))
        ((1 / k) • mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x w)) ^ 2 := by
  have hconn := leviCivitaConnection_ofWithMetric_mpullback k hk hX x u
  rw [TauCeti.WithMetric.inner_def, hconn,
    sphereRoundMetricOfRadius_inner (one_div_pos.mpr hk) x.ofWithMetric,
    (leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d) X x.ofWithMetric).map_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

private lemma tensorSqNorm_leviCivitaConnection_mpullback_ofWithMetric {d : ℕ} (k : ℝ) (hk : 0 < k)
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X))
    (x : SphereOfCurvature d k hk) :
    tensorSqNorm (𝓡 (d + 1))
        (fun y ↦
          ((leviCivitaConnection (𝓡 (d + 1)) (SphereOfCurvature d k hk))
            (VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1))
              TauCeti.WithMetric.ofWithMetric X) y).toLinearMap) x =
      tensorSqNorm (𝓡 (d + 1))
        (fun y ↦ ((leviCivitaConnection (𝓡 (d + 1)) (UnitSphere d)) X y).toLinearMap)
        x.ofWithMetric := by
  let r : ℝ := 1 / k
  have hr : 0 < r := one_div_pos.mpr hk
  let b_x := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d + 1)) x)
  have hgk_inner (a c : TangentSpace (𝓡 (d + 1)) x.ofWithMetric) :
      (TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1) r hr).inner x.ofWithMetric a c =
        r ^ 2 * inner ℝ a c :=
    sphereRoundMetricOfRadius_inner hr x.ofWithMetric a c
  let w : Fin (Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) x)) →
      TangentSpace (𝓡 (d + 1)) x.ofWithMetric :=
    fun i ↦ r • mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x (b_x i)
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [w]
    have hin := TauCeti.WithMetric.inner_def x (b_x i) (b_x j)
    rw [hgk_inner, b_x.inner_eq_ite] at hin
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with hij
    · subst hij; simp only [ite_true] at hin
      rw [eq_inv_of_mul_eq_one_right hin.symm]
      field_simp [hr.ne']
    · simp only [hij, ite_false] at hin
      rw [← mul_assoc, ← sq, ← hin]
  have hw_span : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
    rw [top_le_iff]
    exact Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin]; rfl)
  obtain ⟨b_1, hb_1⟩ :
      ∃ b_1 : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 (d + 1)) x))) ℝ
        (TangentSpace (𝓡 (d + 1)) x.ofWithMetric), ∀ i, b_1 i = w i :=
    ⟨OrthonormalBasis.mk hw_orth hw_span, congrFun (OrthonormalBasis.coe_mk hw_orth hw_span)⟩
  rw [tensorSqNorm_eq_sum_of_orthonormalBasis (𝓡 (d + 1)) _ x b_x,
    tensorSqNorm_eq_sum_of_orthonormalBasis (𝓡 (d + 1)) _ x.ofWithMetric b_1]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hb_1, hb_1]
  exact inner_leviCivitaConnection_ofWithMetric_sq k hk hX x (b_x i) (b_x j)

private def withMetricOfLEIsometry (d : ℕ) :
    TauCeti.RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (TauCeti.WithMetric
        ((sphereRoundMetric (E := Amb d) (n := d + 1)).ofLE
          (le_top : (∞ : ℕ∞ω) ≤ ω)))
      (UnitSphere d) where
  toFun := TauCeti.WithMetric.ofWithMetric
  invFun := TauCeti.WithMetric.toWithMetric _
  left_inv x := TauCeti.WithMetric.toWithMetric_ofWithMetric _ x
  right_inv x := TauCeti.WithMetric.ofWithMetric_toWithMetric _ x
  contMDiff_toFun := TauCeti.WithMetric.contMDiff_ofWithMetric
  contMDiff_invFun := TauCeti.WithMetric.contMDiff_toWithMetric
  inner_mfderiv' x v w := by
    change inner ℝ
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x v)
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x w) =
      inner ℝ v w
    rw [TauCeti.WithMetric.inner_def, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
      sphereRoundMetric_inner, inner_tangentSpace_sphere]

private lemma inner_mfderiv_withMetric_comp {d : ℕ}
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p))
    (x : TauCeti.WithMetric g₁) (v w : TangentSpace (𝓡 (d + 1)) x) :
    inner ℝ
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1))
          (TauCeti.WithMetric.toWithMetric g₂ ∘ TauCeti.WithMetric.ofWithMetric) x v)
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1))
          (TauCeti.WithMetric.toWithMetric g₂ ∘ TauCeti.WithMetric.ofWithMetric) x w) =
      g₂.inner x.ofWithMetric
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x v)
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x w) := by
  rw [mfderiv_comp x
      (TauCeti.WithMetric.contMDiff_toWithMetric.mdifferentiableAt WithTop.top_ne_zero)
      (TauCeti.WithMetric.contMDiff_ofWithMetric.mdifferentiableAt WithTop.top_ne_zero),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.WithMetric.inner_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric,
    TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

private def withMetricSameInnerIsometry {d : ℕ}
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p))
    (hinner : ∀ (p : UnitSphere d) (u w : TangentSpace (𝓡 (d + 1)) p),
      g₂.inner p u w = g₁.inner p u w) :
    TauCeti.RiemannianIsometry (𝓡 (d + 1)) (𝓡 (d + 1))
      (TauCeti.WithMetric g₁) (TauCeti.WithMetric g₂) where
  toFun x := TauCeti.WithMetric.toWithMetric g₂ x.ofWithMetric
  invFun y := TauCeti.WithMetric.toWithMetric g₁ y.ofWithMetric
  left_inv x := TauCeti.WithMetric.toWithMetric_ofWithMetric g₁ x
  right_inv y := TauCeti.WithMetric.toWithMetric_ofWithMetric g₂ y
  contMDiff_toFun :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  contMDiff_invFun :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  inner_mfderiv' x v w := by
    change inner ℝ
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1))
          (TauCeti.WithMetric.toWithMetric g₂ ∘ TauCeti.WithMetric.ofWithMetric) x v)
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1))
          (TauCeti.WithMetric.toWithMetric g₂ ∘ TauCeti.WithMetric.ofWithMetric) x w) =
      inner ℝ v w
    rw [inner_mfderiv_withMetric_comp, TauCeti.WithMetric.inner_def, hinner]

private lemma integral_riemannianVolume_ofWithMetric {d : ℕ} (k : ℝ) (hk : 0 < k)
    (φ : UnitSphere d → ℝ) :
    ∫ x : SphereOfCurvature d k hk, φ x.ofWithMetric
        ∂riemannianVolume (𝓡 (d + 1)) (SphereOfCurvature d k hk) =
      ((1 / k) ^ 2) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) / 2) *
        ∫ p : UnitSphere d, φ p ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) := by
  let g_1 : ContMDiffRiemannianMetric (𝓡 (d + 1)) ∞ (EuclideanSpace ℝ (Fin (d + 1)))
      (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
    (sphereRoundMetric (E := Amb d) (n := d + 1)).ofLE (le_top : (∞ : ℕ∞ω) ≤ ω)
  let g_resc := g_1.rescale (fun _ ↦ (1 / k) ^ 2) contMDiff_const
    (fun _ ↦ pow_pos (one_div_pos.mpr hk) 2)
  let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
    (1 / k) (one_div_pos.mpr hk)
  have hinner : ∀ (p : UnitSphere d) (u w : TangentSpace (𝓡 (d + 1)) p),
      g_k.inner p u w = g_resc.inner p u w := fun p u w ↦ by
    dsimp only [g_k, g_resc, g_1]
    rw [sphereRoundMetricOfRadius_inner, Bundle.ContMDiffRiemannianMetric.rescale_inner,
      Bundle.ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner,
      inner_tangentSpace_sphere]
  let iso_k := withMetricSameInnerIsometry (g₁ := g_resc) (g₂ := g_k) hinner
  have h0 : ∫ x : SphereOfCurvature d k hk, φ x.ofWithMetric
      ∂riemannianVolume (𝓡 (d + 1)) (SphereOfCurvature d k hk) =
      ∫ x : TauCeti.WithMetric g_resc, φ x.ofWithMetric
        ∂riemannianVolume (𝓡 (d + 1)) (TauCeti.WithMetric g_resc) := by
    have hcomp := iso_k.measurePreserving_riemannianVolume.integral_comp
      iso_k.toHomeomorph.measurableEmbedding (fun y : SphereOfCurvature d k hk ↦ φ y.ofWithMetric)
    have hfn : (fun x : TauCeti.WithMetric g_resc ↦ φ (iso_k x).ofWithMetric) =
        (fun x : TauCeti.WithMetric g_resc ↦ φ x.ofWithMetric) :=
      funext fun x ↦ by
        change φ (TauCeti.WithMetric.toWithMetric g_k x.ofWithMetric).ofWithMetric = _
        rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]
    rw [hfn] at hcomp
    exact hcomp.symm
  have h1 := TauCeti.WithMetric.integral_riemannianVolume_rescale
    (g := g_1) (f := fun _ ↦ (1 / k) ^ 2) (hf := contMDiff_const)
    (hf_pos := fun _ ↦ pow_pos (one_div_pos.mpr hk) 2) φ
  have h2 : ∫ x : TauCeti.WithMetric g_1, φ x.ofWithMetric
      ∂riemannianVolume (𝓡 (d + 1)) (TauCeti.WithMetric g_1) =
      ∫ p : UnitSphere d, φ p ∂riemannianVolume (𝓡 (d + 1)) (UnitSphere d) :=
    (withMetricOfLEIsometry d).measurePreserving_riemannianVolume.integral_comp
      (withMetricOfLEIsometry d).toHomeomorph.measurableEmbedding φ
  simp_rw [smul_eq_mul, integral_const_mul] at h1
  rw [h0, h1, h2]

private lemma vectorFieldEnergy_mpullback_ofWithMetric {d : ℕ} (k : ℝ) (hk : 0 < k)
    {X : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X)) :
    vectorFieldEnergy (𝓡 (d + 1))
        (VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1))
          (TauCeti.WithMetric.ofWithMetric : SphereOfCurvature d k hk → UnitSphere d) X) =
      k ^ 2 * vectorFieldEnergy (𝓡 (d + 1)) X := by
  let r : ℝ := 1 / k
  have hr : 0 < r := one_div_pos.mpr hk
  let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1) r hr
  let X_k : Π x : SphereOfCurvature d k hk, TangentSpace (𝓡 (d + 1)) x :=
    VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric X
  have hof : ∀ x : SphereOfCurvature d k hk,
      mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric x (X_k x) =
        X x.ofWithMetric := by
    intro x
    let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_k.toRiemannianMetric⟩
    exact (isLocalRiemannianIsometry_ofWithMetric k hk).mfderiv_apply_mpullback X x
  have hnorm_k (x : SphereOfCurvature d k hk) :
      ‖X_k x‖ ^ 2 = r ^ 2 * ‖X x.ofWithMetric‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def, hof,
      sphereRoundMetricOfRadius_inner, real_inner_self_eq_norm_sq]
  let c_vol : ℝ := (r ^ 2) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) / 2)
  have hc_vol_pos : 0 < c_vol := Real.rpow_pos_of_pos (pow_pos hr 2) _
  have hdir_k : vectorFieldDirichletEnergy (𝓡 (d + 1)) X_k =
      c_vol * vectorFieldDirichletEnergy (𝓡 (d + 1)) X := by
    rw [vectorFieldDirichletEnergy_def]
    dsimp only [X_k]
    simp_rw [tensorSqNorm_leviCivitaConnection_mpullback_ofWithMetric k hk hX]
    exact integral_riemannianVolume_ofWithMetric k hk _
  have hl2_k : vectorFieldL2NormSq (𝓡 (d + 1)) X_k =
      c_vol * r ^ 2 * vectorFieldL2NormSq (𝓡 (d + 1)) X := by
    rw [vectorFieldL2NormSq_def]
    have hnorm' : (fun x : SphereOfCurvature d k hk ↦ ‖X_k x‖ ^ 2) =
        fun x ↦ r ^ 2 * ‖X x.ofWithMetric‖ ^ 2 := funext hnorm_k
    rw [hnorm', integral_riemannianVolume_ofWithMetric k hk (fun p ↦ r ^ 2 * ‖X p‖ ^ 2),
      integral_const_mul, ← vectorFieldL2NormSq_def]
    dsimp only [c_vol, r]
    ring
  rw [vectorFieldEnergy_def, hdir_k, hl2_k, vectorFieldEnergy_def,
    show r ^ 2 = (k ^ 2)⁻¹ by simp [r]]
  field_simp [hc_vol_pos.ne', hk.ne']

/-- **Energy lower bound on $\mathbb{S}_k^{d+1}$ (Theorem `\ref{inf}`, lower bound).**
For $k > 0$ and $d \ge 1$ ($n = d + 1 \ge 2$), every nonzero smooth vector field $X$ on the
$(d+1)$-dimensional sphere $\mathbb{S}_k^{d+1}$ of constant sectional curvature $k^2$ satisfies
$F(X) \ge k^2$. -/
theorem sphere_vectorFieldEnergy_ge {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : 0 < k)
    {X : Π x : TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / k) (one_div_pos.mpr hk)),
      TangentSpace (𝓡 (d + 1)) x}
    (hX : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X)) (hne : ∃ x, X x ≠ 0) :
    k ^ 2 ≤ Riemannian.vectorFieldEnergy (𝓡 (d + 1)) X := by
  let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
    (1 / k) (one_div_pos.mpr hk)
  let X_1 : Π p : UnitSphere d, TangentSpace (𝓡 (d + 1)) p :=
    VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) (TauCeti.WithMetric.toWithMetric g_k) X
  have hX_1_cd : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X_1) := by
    let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_k.toRiemannianMetric⟩
    exact (isLocalRiemannianIsometry_toWithMetric k hk).contMDiff_mpullback hX
  have hX_1_ne : ∃ p, X_1 p ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨x₀.ofWithMetric, fun h0 ↦ hx₀ ?_⟩
    have h1 : mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (TauCeti.WithMetric.toWithMetric g_k)
        x₀.ofWithMetric (X_1 x₀.ofWithMetric) = X x₀ := by
      let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
        ⟨g_k.toRiemannianMetric⟩
      exact (isLocalRiemannianIsometry_toWithMetric k hk).mfderiv_apply_mpullback X x₀.ofWithMetric
    rw [h0] at h1; simp only [map_zero] at h1; exact h1.symm
  have hX_eq : X = VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1))
      (TauCeti.WithMetric.ofWithMetric : SphereOfCurvature d k hk → UnitSphere d) X_1 := by
    ext x
    let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_k.toRiemannianMetric⟩
    apply (isLocalRiemannianIsometry_ofWithMetric k hk).mfderiv_injective x
    rw [(isLocalRiemannianIsometry_ofWithMetric k hk).mfderiv_apply_mpullback,
      ← TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g_k) x.ofWithMetric
        (X_1 x.ofWithMetric),
      (isLocalRiemannianIsometry_toWithMetric k hk).mfderiv_apply_mpullback X x.ofWithMetric,
      TauCeti.WithMetric.toWithMetric_ofWithMetric]
  rw [hX_eq, vectorFieldEnergy_mpullback_ofWithMetric k hk hX_1_cd]
  nlinarith [unitSphere_vectorFieldEnergy_ge hd hX_1_cd hX_1_ne, sq_pos_of_pos hk]

/-- **Attainment of $k^2$ on $\mathbb{S}_k^{d+1}$ (Theorem `\ref{inf}`, minimizer).**
For $k > 0$, $d \ge 1$, and any nonzero constant vector $c \in \mathbb{R}^{d+2}$, the tangential
projection field `sphereConstProjField k hk c` is smooth, nonzero, and achieves
$F(\text{sphereConstProjField } k\;hk\;c) = k^2$. -/
theorem sphere_vectorFieldEnergy_constProj_eq {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : 0 < k)
    {c : EuclideanSpace ℝ (Fin (d + 2))} (hc : c ≠ 0) :
    ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% (sphereConstProjField k hk c)) ∧
      (∃ x, sphereConstProjField k hk c x ≠ 0) ∧
      Riemannian.vectorFieldEnergy (𝓡 (d + 1)) (sphereConstProjField k hk c) = k ^ 2 := by
  let g_k := TauCeti.sphereRoundMetricOfRadius (E := Amb d) (n := d + 1)
    (1 / k) (one_div_pos.mpr hk)
  refine ⟨?_, ?_, ?_⟩
  · let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
      ⟨g_k.toRiemannianMetric⟩
    exact (isLocalRiemannianIsometry_ofWithMetric k hk).contMDiff_mpullback
      (contMDiff_unitSphereConstProjField c)
  · obtain ⟨p₀, hp₀⟩ := unitSphereConstProjField_ne_zero hd hc
    refine ⟨TauCeti.WithMetric.toWithMetric g_k p₀, fun h0 ↦ hp₀ ?_⟩
    have h1 : mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric g_k p₀)
        (sphereConstProjField k hk c (TauCeti.WithMetric.toWithMetric g_k p₀)) =
        unitSphereConstProjField c p₀ := by
      let _ : RiemannianBundle (fun p : UnitSphere d ↦ TangentSpace (𝓡 (d + 1)) p) :=
        ⟨g_k.toRiemannianMetric⟩
      exact (isLocalRiemannianIsometry_ofWithMetric k hk).mfderiv_apply_mpullback
        (unitSphereConstProjField c) (TauCeti.WithMetric.toWithMetric g_k p₀)
    rw [h0] at h1; simp only [map_zero] at h1; exact h1.symm
  · have hdef : sphereConstProjField k hk c =
        VectorField.mpullback (𝓡 (d + 1)) (𝓡 (d + 1)) TauCeti.WithMetric.ofWithMetric
          (unitSphereConstProjField c) := rfl
    rw [hdef,
      vectorFieldEnergy_mpullback_ofWithMetric k hk (contMDiff_unitSphereConstProjField c),
      vectorFieldEnergy_unitSphereConstProjField_eq_one hc, mul_one]

/-- **Infimum of the vector-field energy functional on $\mathbb{S}_k^{d+1}$ (Theorem `\ref{inf}`).**
For $k > 0$ and $d \ge 1$ ($n = d + 1 \ge 2$),
$$\inf_{X \in \Xi(\mathbb{S}_k^{d+1}) \setminus \{0\}} F(X) = k^2.$$ -/
theorem sInf_sphere_vectorFieldEnergy_eq {d : ℕ} (hd : 1 ≤ d) {k : ℝ} (hk : 0 < k) :
    sInf {E : ℝ | ∃ X : Π x : TauCeti.WithMetric
      (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (d + 2))) (n := d + 1)
        (1 / k) (one_div_pos.mpr hk)),
      TangentSpace (𝓡 (d + 1)) x,
      ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)).tangent ∞ (T% X) ∧ (∃ x, X x ≠ 0) ∧
        E = Riemannian.vectorFieldEnergy (𝓡 (d + 1)) X} = k ^ 2 := by
  let c₀ : Amb d := EuclideanSpace.single 0 1
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg WithLp.ofLp h0) 0
    simp [c₀] at h1
  obtain ⟨hP_cd, hP_ne, hP_eq⟩ := sphere_vectorFieldEnergy_constProj_eq hd hk hc₀
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨k ^ 2, ?_⟩ ⟨sphereConstProjField k hk c₀, hP_cd, hP_ne, hP_eq.symm⟩
    rintro E ⟨X, hX, hne, rfl⟩
    exact sphere_vectorFieldEnergy_ge hd hk hX hne
  · refine le_csInf ⟨k ^ 2, sphereConstProjField k hk c₀, hP_cd, hP_ne, hP_eq.symm⟩ ?_
    rintro E ⟨X, hX, hne, rfl⟩
    exact sphere_vectorFieldEnergy_ge hd hk hX hne

end RadiusRescaling

end Papers.arxiv_2504_18975
end
