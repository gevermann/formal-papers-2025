module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces", arXiv:2504.13514,
   https://arxiv.org/abs/2504.13514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2504_13514.TorseForming
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Torqued and anti-torqued vector fields on the upper half-space model

This module formalizes the upper-half-space constructions and global counterexamples on the
hyperbolic upper half-space `TauCeti.UpperHalfSpace E` under standard Lean axioms, following
Aydin, Mihai, and Özgür (`arXiv:2504.13514`).

## Main declarations

* `Papers.«arxiv-2504.13514».horizField` and
  `Papers.«arxiv-2504.13514».verticalAntiTorquedField`: the global orthonormal frame fields on the
  upper half-space model, together with their Levi-Civita covariant derivatives,
  `Papers.«arxiv-2504.13514».isAntiTorqued_verticalAntiTorquedField`, and
  `Papers.«arxiv-2504.13514».isUnitGeodesic_verticalAntiTorquedField`.
* `Papers.«arxiv-2504.13514».torquedCounterexampleField`,
  `Papers.«arxiv-2504.13514».torquedCounterexampleScalar`, and
  `Papers.«arxiv-2504.13514».torquedForm`: an explicit global proper torqued vector field with
  nowhere-zero conformal scalar on `UpperHalfSpace E` for every dimension at least two
  (`Papers.«arxiv-2504.13514».isProperTorqued_torquedCounterexample`), showing why additional
  hypotheses (such as compactness of level sets / properness of the conformal scalar) are needed
  for non-existence.
* `Papers.«arxiv-2504.13514».antiTorquedCounterexampleField` and
  `Papers.«arxiv-2504.13514».antiTorquedCounterexampleScalar`: an explicit global anti-torqued
  vector field on `UpperHalfSpace E` in every dimension whose conformal scalar is non-constant and
  takes values strictly in `(0, 1)`.
* `Papers.«arxiv-2504.13514».antiTorquedOneDimScalar`: an explicit proper, non-constant conformal
  scalar bounded below by `3` showing that in dimension one (`[Subsingleton E]`),
  `verticalAntiTorquedField` is anti-torqued even with a proper conformal scalar avoiding `-1`, `0`,
  and `1`.

## Source correspondence

* Section 3 (`Manuscript-Aydin-Mihai-Ozgur.tex`, label `ex3.1`): global orthonormal frame on the
  upper half-space model, Levi-Civita connection formulas, and the global constant-scalar
  anti-torqued unit geodesic field (`verticalAntiTorquedField`).
* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, labels `torq-hyp-nonexis` and
  `anti-hyp-nonexis`): global counterexamples on `UpperHalfSpace E` to the un-repaired
  non-existence statements for proper torqued and non-constant-scalar anti-torqued vector fields.

## Formalization notes

See `README.md#formalization-notes`: `isProperTorqued_torquedCounterexample` shows that global
proper torqued vector fields with nowhere-zero conformal scalar exist on `ℍⁿ` (`n ≥ 2`) when `f`
is not assumed proper, while `isAntiTorqued_antiTorquedCounterexample` and
`isAntiTorqued_verticalAntiTorquedField_oneDim` show that global non-constant-scalar anti-torqued
vector fields avoiding `-1`, `0`, and `1` exist on `ℍⁿ` when `f` is not proper (all `n ≥ 1`) or
when `n = 1` (even for proper `f`).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold TauCeti Topology

namespace Papers.arxiv_2504_13514

open CovariantDerivative TauCeti TauCeti.UpperHalfSpace

section HeightCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- The height coordinate on `UpperHalfSpace E` is smooth. -/
theorem contMDiff_height : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (height (E := E)) := by
  have h : (height (E := E)) = (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe := by
    funext x
    exact (snd_coe x).symm
  rw [h]
  exact (WithLp.sndL 2 ℝ E ℝ).contDiff.contMDiff.comp (contMDiff_coe.of_le le_top)

/-- Differentiability of `height` at every point. -/
private lemma mdifferentiableAt_height (x : UpperHalfSpace E) :
    MDifferentiableAt J 𝓘(ℝ) (height (E := E)) x :=
  (contMDiff_height x).mdifferentiableAt (by simp)

/-- The inclusion `UpperHalfSpace.coe` is locally the identity in charts, so its vector-valued
derivative identifies each tangent vector with its model-space representative. -/
private lemma mvfderiv_coe_apply (x : UpperHalfSpace E) (v : TangentSpace J x) :
    mvfderiv J (UpperHalfSpace.coe : UpperHalfSpace E → P) x v =
      tangentSpaceCastModel J x v := by
  have hcoe : MDifferentiableAt J J (UpperHalfSpace.coe : UpperHalfSpace E → P) x :=
    (contMDiff_coe x).mdifferentiableAt (by simp)
  have h := hcoe.tangentSpaceCastModel_mfderiv_apply v
  have hwritten :
      writtenInExtChartAt J J x (UpperHalfSpace.coe : UpperHalfSpace E → P) =ᶠ[
        𝓝 (extChartAt J x x)] id := by
    have hmem : (extChartAt J x).target ∈ 𝓝 (extChartAt J x x) := by
      have h := extChartAt_target_mem_nhdsWithin (I := J) x
      rwa [(J).range_eq_univ, nhdsWithin_univ] at h
    filter_upwards [hmem] with p hp
    have hright : extChartAt J x ((extChartAt J x).symm p) = p :=
      (extChartAt J x).right_inv hp
    calc
      writtenInExtChartAt J J x (UpperHalfSpace.coe : UpperHalfSpace E → P) p
          = extChartAt J (UpperHalfSpace.coe x)
              (UpperHalfSpace.coe ((extChartAt J x).symm p)) := rfl
      _ = (UpperHalfSpace.coe ((extChartAt J x).symm p) : P) := by simp
      _ = chartAt P x ((extChartAt J x).symm p) := (chartAt_apply x _).symm
      _ = extChartAt J x ((extChartAt J x).symm p) := by simp [extChartAt]
      _ = p := hright
  rw [hwritten.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at h
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact h

/-- For any continuous linear map `L : P →L[ℝ] F`, differentiating `L ∘ coe` evaluates `L` on the
model-space representative of the tangent vector. -/
private lemma mvfderiv_clm_comp_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : P →L[ℝ] F) (x : UpperHalfSpace E) (v : TangentSpace J x) :
    mvfderiv J (L ∘ (UpperHalfSpace.coe : UpperHalfSpace E → P)) x v =
      L (tangentSpaceCastModel J x v) := by
  have hcoe : MDifferentiableAt J J (UpperHalfSpace.coe : UpperHalfSpace E → P) x :=
    (contMDiff_coe x).mdifferentiableAt (by simp)
  rw [L.mvfderiv_comp_apply hcoe v, mvfderiv_coe_apply]

/-- Differentiating `height` at `x` in direction `v` extracts the vertical component of `v`. -/
theorem mvfderiv_height_apply (x : UpperHalfSpace E) (v : TangentSpace J x) :
    mvfderiv J (height (E := E)) x v = (tangentSpaceCastModel J x v).snd := by
  have h : (height (E := E)) = (WithLp.sndL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe := by
    funext y
    exact (snd_coe y).symm
  rw [h]
  exact mvfderiv_clm_comp_coe (WithLp.sndL 2 ℝ E ℝ) x v

end HeightCalculus

section FrameAndConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- Differentiating `height` along a constant coordinate field `constantField u` returns `u.snd`. -/
theorem mvfderiv_height_constantField (x : UpperHalfSpace E) (u : P) :
    mvfderiv J (height (E := E)) x (constantField u x) = u.snd := by
  rw [mvfderiv_height_apply, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The canonical horizontal coordinate vector field `(x, t) ↦ t ∂_u` on `UpperHalfSpace E`. -/
@[nolint defsWithUnderscore]
def horizField (u : E) (x : UpperHalfSpace E) : TangentSpace J x :=
  height x • constantField (WithLp.toLp 2 (u, 0)) x

/-- Evaluating `horizField u` at `x` scales the constant horizontal field by `height x`. -/
@[simp]
theorem horizField_apply (u : E) (x : UpperHalfSpace E) :
    horizField u x = height x • constantField (WithLp.toLp 2 (u, 0)) x := by
  rw [horizField]

/-- Reading `horizField u x` in the model space gives `height x • (u, 0)`. -/
theorem tangentSpaceCastModel_horizField (u : E) (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (horizField u x) = height x • WithLp.toLp 2 (u, 0) := by
  rw [horizField_apply, map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The canonical downward vertical unit vector field `(x, t) ↦ -t ∂_t` on `UpperHalfSpace E`. -/
@[nolint defsWithUnderscore]
def verticalAntiTorquedField (x : UpperHalfSpace E) : TangentSpace J x :=
  (-height x) • constantField (WithLp.toLp 2 (0, 1)) x

/-- Evaluating `verticalAntiTorquedField` at `x` scales the constant vertical field by
`-height x`. -/
@[simp]
theorem verticalAntiTorquedField_apply (x : UpperHalfSpace E) :
    verticalAntiTorquedField x = (-height x) • constantField (WithLp.toLp 2 (0, 1)) x := by
  rw [verticalAntiTorquedField]

/-- Reading `verticalAntiTorquedField x` in the model space gives `(-height x) • (0, 1)`. -/
theorem tangentSpaceCastModel_verticalAntiTorquedField (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (verticalAntiTorquedField x) =
      (-height x) • WithLp.toLp 2 (0, 1) := by
  rw [verticalAntiTorquedField_apply, map_smul, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Smoothness of a scalar multiple of a constant coordinate field on `UpperHalfSpace E`. -/
private lemma contMDiff_smul_constantField [CompleteSpace E] {g : UpperHalfSpace E → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) g) (v : P) :
    ContMDiff J ((J).prod J) (⊤ : ℕ∞)
      (fun x : UpperHalfSpace E ↦ TotalSpace.mk' P x (g x • constantField v x)) :=
  hg.smul_section (contMDiff_constantField v)

/-- The horizontal coordinate field `horizField u` is smooth on `UpperHalfSpace E`. -/
theorem contMDiff_horizField [CompleteSpace E] (u : E) :
    ContMDiff J ((J).prod J) (⊤ : ℕ∞) (T% (horizField u)) := by
  have h : (fun x : UpperHalfSpace E ↦ TotalSpace.mk' P x (horizField u x)) =
      fun x : UpperHalfSpace E ↦
        TotalSpace.mk' P x (height x • constantField (WithLp.toLp 2 (u, 0)) x) := by
    funext x
    rw [horizField_apply]
  rw [h]
  exact contMDiff_smul_constantField contMDiff_height (WithLp.toLp 2 (u, 0))

/-- The vertical vector field `verticalAntiTorquedField` is smooth on `UpperHalfSpace E`. -/
theorem contMDiff_verticalAntiTorquedField [CompleteSpace E] :
    ContMDiff J ((J).prod J) (⊤ : ℕ∞) (T% (verticalAntiTorquedField (E := E))) := by
  have h : (fun x : UpperHalfSpace E ↦ TotalSpace.mk' P x (verticalAntiTorquedField x)) =
      fun x : UpperHalfSpace E ↦
        TotalSpace.mk' P x ((-height x) • constantField (WithLp.toLp 2 (0, 1)) x) := by
    funext x
    rw [verticalAntiTorquedField_apply]
  rw [h]
  exact contMDiff_smul_constantField contMDiff_height.neg (WithLp.toLp 2 (0, 1))

/-- The hyperbolic inner product of two horizontal fields `horizField u` and `horizField v` equals
the Euclidean inner product `⟪u, v⟫` independently of the base point. -/
theorem inner_horizField (u v : E) (x : UpperHalfSpace E) :
    inner ℝ (horizField u x) (horizField v x) = inner ℝ u v := by
  rw [inner_def, tangentSpaceCastModel_horizField, tangentSpaceCastModel_horizField,
    real_inner_smul_left, real_inner_smul_right, WithLp.prod_inner_apply]
  simp only [inner_zero_right, add_zero]
  have hx : height x ≠ 0 := (height_pos x).ne'
  field_simp

/-- Every horizontal field `horizField u` is everywhere orthogonal to `verticalAntiTorquedField`. -/
theorem inner_horizField_vertical (u : E) (x : UpperHalfSpace E) :
    inner ℝ (horizField u x) (verticalAntiTorquedField x) = 0 := by
  rw [inner_def, tangentSpaceCastModel_horizField, tangentSpaceCastModel_verticalAntiTorquedField,
    real_inner_smul_left, real_inner_smul_right, WithLp.prod_inner_apply]
  simp

/-- `verticalAntiTorquedField` has unit hyperbolic squared norm everywhere. -/
theorem inner_vertical_self (x : UpperHalfSpace E) :
    inner ℝ (verticalAntiTorquedField x) (verticalAntiTorquedField x) = 1 := by
  rw [inner_def, tangentSpaceCastModel_verticalAntiTorquedField, real_inner_smul_left,
    real_inner_smul_right, WithLp.prod_inner_apply]
  simp only [inner_zero_right, zero_add, real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one]
  have hx : height x ≠ 0 := (height_pos x).ne'
  field_simp

/-- `verticalAntiTorquedField` is a unit vector field everywhere on `UpperHalfSpace E`. -/
theorem norm_verticalAntiTorquedField (x : UpperHalfSpace E) :
    ‖verticalAntiTorquedField x‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_vertical_self, Real.sqrt_one]

/-- Extending an orthonormal basis of `E` by `verticalAntiTorquedField` produces a global
orthonormal frame of `UpperHalfSpace E`. -/
theorem orthonormal_horizField_vertical {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (x : UpperHalfSpace E) :
    Orthonormal ℝ
      (Sum.elim (fun i ↦ horizField (b i) x) (fun _ : Unit ↦ verticalAntiTorquedField x)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | ⟨⟩) (j | ⟨⟩)
  · rw [Sum.elim_inl, Sum.elim_inl, inner_horizField]
    by_cases hij : i = j
    · subst hij
      simp [b.orthonormal.1]
    · simp [b.orthonormal.2 hij, hij]
  · rw [Sum.elim_inl, Sum.elim_inr, inner_horizField_vertical]
    simp
  · rw [Sum.elim_inr, Sum.elim_inl, real_inner_comm, inner_horizField_vertical]
    simp
  · rw [Sum.elim_inr, inner_vertical_self]
    simp

variable [FiniteDimensional ℝ E]

/-- Covariant derivative of a scalar multiple of the constant vertical coordinate field, read in
the model space. -/
private lemma tangentSpaceCastModel_leviCivitaConnection_smul_const_vertical
    {g : UpperHalfSpace E → ℝ} (x : UpperHalfSpace E)
    (hg : MDifferentiableAt J 𝓘(ℝ) g x) (v : TangentSpace J x) :
    tangentSpaceCastModel J x
        (leviCivitaConnection J (UpperHalfSpace E)
          (g • constantField (WithLp.toLp 2 (0, 1))) x v) =
      (g x * -(height x)⁻¹) • tangentSpaceCastModel J x v +
        mvfderiv J g x v • WithLp.toLp 2 (0, 1) := by
  let cov := leviCivitaConnection J (UpperHalfSpace E)
  let eₙ : P := WithLp.toLp 2 (0, 1)
  have hconst : MDifferentiableAt J ((J).prod J)
      (fun y : UpperHalfSpace E ↦ TotalSpace.mk' P y (constantField (E := E) eₙ y)) x :=
    (contMDiff_constantField eₙ x).mdifferentiableAt (by simp)
  rw [cov.isCovariantDerivativeOnUniv.leibniz hconst hg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  let u : P := tangentSpaceCastModel J x v
  have hv_const : v = (tangentSpaceCastModel J x).symm u := by simp [u]
  have hconn :
      tangentSpaceCastModel J x (cov (constantField eₙ) x v) = (-(height x)⁻¹) • u := by
    rw [hv_const, leviCivitaConnection_const_apply]
    have hu_inner : inner ℝ u eₙ = u.snd := by
      simp [eₙ, WithLp.prod_inner_apply]
    have he_snd : eₙ.snd = 1 := rfl
    rw [hu_inner, he_snd, one_smul, sub_self, zero_sub, smul_neg, neg_smul]
  rw [hconn, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, smul_smul]

/-- General covariant derivative of `verticalAntiTorquedField` in any tangent direction `v`. -/
theorem leviCivitaConnection_verticalAntiTorquedField_apply (x : UpperHalfSpace E)
    (v : TangentSpace J x) :
    leviCivitaConnection J (UpperHalfSpace E) verticalAntiTorquedField x v =
      v - inner ℝ (verticalAntiTorquedField x) v • verticalAntiTorquedField x := by
  let eₙ : P := WithLp.toLp 2 (0, 1)
  have hfield : (verticalAntiTorquedField (E := E)) =
      (fun y : UpperHalfSpace E ↦ -height y) • constantField eₙ := by
    funext y
    exact verticalAntiTorquedField_apply y
  have hneg : MDifferentiableAt J 𝓘(ℝ) (fun y : UpperHalfSpace E ↦ -height y) x :=
    (mdifferentiableAt_height x).neg
  apply (tangentSpaceCastModel J x).injective
  conv_lhs => rw [hfield]
  rw [tangentSpaceCastModel_leviCivitaConnection_smul_const_vertical x hneg v]
  simp only [map_sub, map_smul]
  let u : P := tangentSpaceCastModel J x v
  have hd : mvfderiv J (fun y : UpperHalfSpace E ↦ -height y) x v = -u.snd := by
    have hfun : (fun y : UpperHalfSpace E ↦ -height y) = -(height (E := E)) := rfl
    rw [hfun, mvfderiv_neg, neg_apply, mvfderiv_height_apply]
  have hinner :
      inner ℝ (verticalAntiTorquedField x) v = -u.snd / height x := by
    rw [inner_def, tangentSpaceCastModel_verticalAntiTorquedField, real_inner_smul_left,
      WithLp.prod_inner_apply]
    simp only [inner_zero_left, zero_add, RCLike.inner_apply, conj_trivial, mul_one]
    change (-height x * u.snd) / height x ^ 2 = -u.snd / height x
    have hx : height x ≠ 0 := (height_pos x).ne'
    field_simp
  rw [hd, hinner, tangentSpaceCastModel_verticalAntiTorquedField, smul_smul]
  have hx : height x ≠ 0 := (height_pos x).ne'
  have hc1 : (-height x) * (-(height x)⁻¹) = (1 : ℝ) := by field_simp
  have hc2 : (-u.snd / height x) * (-height x) = u.snd := by field_simp
  rw [hc1, one_smul, hc2, neg_smul, sub_eq_add_neg]

/-- `∇_{horizField u} verticalAntiTorquedField = horizField u`. -/
theorem leviCivitaConnection_horiz_vertical (u : E) (x : UpperHalfSpace E) :
    leviCivitaConnection J (UpperHalfSpace E) verticalAntiTorquedField x (horizField u x) =
      horizField u x := by
  rw [leviCivitaConnection_verticalAntiTorquedField_apply, real_inner_comm,
    inner_horizField_vertical, zero_smul, sub_zero]

/-- `∇_{verticalAntiTorquedField} verticalAntiTorquedField = 0`. -/
theorem leviCivitaConnection_vertical_vertical (x : UpperHalfSpace E) :
    leviCivitaConnection J (UpperHalfSpace E) verticalAntiTorquedField x
      (verticalAntiTorquedField x) = 0 := by
  rw [leviCivitaConnection_verticalAntiTorquedField_apply, inner_vertical_self, one_smul,
    sub_self]

/-- Covariant derivative of a horizontal field `horizField v` along an arbitrary direction `w`. -/
private lemma leviCivitaConnection_horiz_apply (v : E) (x : UpperHalfSpace E)
    (w : TangentSpace J x) :
    tangentSpaceCastModel J x
        (leviCivitaConnection J (UpperHalfSpace E) (horizField v) x w) =
      inner ℝ (tangentSpaceCastModel J x w).fst v • WithLp.toLp 2 (0, 1) -
        (tangentSpaceCastModel J x w).snd • WithLp.toLp 2 (v, 0) +
        (tangentSpaceCastModel J x w).snd • WithLp.toLp 2 (v, 0) := by
  let cov := leviCivitaConnection J (UpperHalfSpace E)
  let ev : P := WithLp.toLp 2 (v, 0)
  have hfield : (horizField (E := E) v) = (height (E := E)) • constantField ev := by
    funext y
    exact horizField_apply v y
  have hconst : MDifferentiableAt J ((J).prod J)
      (fun y : UpperHalfSpace E ↦ TotalSpace.mk' P y (constantField (E := E) ev y)) x :=
    (contMDiff_constantField ev x).mdifferentiableAt (by simp)
  rw [hfield, cov.isCovariantDerivativeOnUniv.leibniz hconst (mdifferentiableAt_height x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  let u : P := tangentSpaceCastModel J x w
  have hw_const : w = (tangentSpaceCastModel J x).symm u := by simp [u]
  rw [hw_const, leviCivitaConnection_const_apply, mvfderiv_height_apply, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  have hx : height x ≠ 0 := (height_pos x).ne'
  have hmul : height x * (height x)⁻¹ = 1 := mul_inv_cancel₀ hx
  have huv : inner ℝ u ev = inner ℝ u.fst v := by
    simp [ev, WithLp.prod_inner_apply]
  have hev_snd : ev.snd = 0 := rfl
  rw [hmul, one_smul, huv, hev_snd, zero_smul, sub_zero]
  simp [u, ev]

/-- `∇_{horizField u} (horizField v) = -⟪u, v⟫ • verticalAntiTorquedField`. -/
theorem leviCivitaConnection_horiz_horiz (u v : E) (x : UpperHalfSpace E) :
    leviCivitaConnection J (UpperHalfSpace E) (horizField v) x (horizField u x) =
      (-inner ℝ u v) • verticalAntiTorquedField x := by
  apply (tangentSpaceCastModel J x).injective
  rw [leviCivitaConnection_horiz_apply, tangentSpaceCastModel_horizField,
    map_smul, tangentSpaceCastModel_verticalAntiTorquedField]
  simp only [WithLp.smul_fst, WithLp.toLp_fst, WithLp.smul_snd, WithLp.toLp_snd, smul_zero,
    zero_smul, sub_zero, add_zero, real_inner_smul_left, smul_smul]
  have hring : height x * inner ℝ u v = (-inner ℝ u v) * (-height x) := by ring
  rw [hring]

/-- For orthogonal horizontal directions `u ⊥ v`, `∇_{horizField u} (horizField v) = 0`. -/
theorem leviCivitaConnection_horiz_horiz_of_inner_eq_zero {u v : E} (huv : inner ℝ u v = 0)
    (x : UpperHalfSpace E) :
    leviCivitaConnection J (UpperHalfSpace E) (horizField v) x (horizField u x) = 0 := by
  rw [leviCivitaConnection_horiz_horiz, huv, neg_zero, zero_smul]

/-- For a unit horizontal vector `‖u‖ = 1`, `∇_{horizField u} (horizField u) = -vertical`. -/
theorem leviCivitaConnection_horiz_self {u : E} (hu : ‖u‖ = 1) (x : UpperHalfSpace E) :
    leviCivitaConnection J (UpperHalfSpace E) (horizField u) x (horizField u x) =
      -verticalAntiTorquedField x := by
  rw [leviCivitaConnection_horiz_horiz, real_inner_self_eq_norm_sq, hu, one_pow, neg_one_smul]

/-- `∇_{verticalAntiTorquedField} (horizField v) = 0`. -/
theorem leviCivitaConnection_vertical_horiz (v : E) (x : UpperHalfSpace E) :
    leviCivitaConnection J (UpperHalfSpace E) (horizField v) x
      (verticalAntiTorquedField x) = 0 := by
  apply (tangentSpaceCastModel J x).injective
  rw [leviCivitaConnection_horiz_apply, tangentSpaceCastModel_verticalAntiTorquedField, map_zero]
  simp

/-- The vertical vector field `verticalAntiTorquedField` is globally anti-torqued on
`UpperHalfSpace E` with constant conformal scalar `1`. -/
theorem isAntiTorqued_verticalAntiTorquedField :
    IsAntiTorqued (verticalAntiTorquedField (E := E)) (fun _ ↦ 1) := by
  refine ⟨contMDiff_verticalAntiTorquedField, contMDiff_const, fun x h ↦ ?_,
    fun _ ↦ one_ne_zero, fun x v ↦ ?_⟩
  · have hnorm := norm_verticalAntiTorquedField x
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · rw [one_smul]
    exact leviCivitaConnection_verticalAntiTorquedField_apply x v

/-- The vertical vector field `verticalAntiTorquedField` is a global unit geodesic vector field on
`UpperHalfSpace E`. -/
theorem isUnitGeodesic_verticalAntiTorquedField :
    IsUnitGeodesic (verticalAntiTorquedField (E := E)) :=
  ⟨contMDiff_verticalAntiTorquedField, norm_verticalAntiTorquedField,
    leviCivitaConnection_vertical_vertical⟩

end FrameAndConnection

section TorquedCounterexample

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- The linear potential `x ↦ ⟪x.fst, e₀⟫` on `UpperHalfSpace E`. -/
@[nolint defsWithUnderscore]
def torquedPotential (e₀ : E) (x : UpperHalfSpace E) : ℝ :=
  inner ℝ (x : P).fst e₀

/-- Unfolding formula for `torquedPotential`. -/
@[simp]
theorem torquedPotential_apply (e₀ : E) (x : UpperHalfSpace E) :
    torquedPotential e₀ x = inner ℝ (x : P).fst e₀ := by
  rw [torquedPotential]

/-- The linear map `p ↦ ⟪p.fst, e₀⟫` on `P`. -/
private def torquedPotentialCLM (e₀ : E) : P →L[ℝ] ℝ :=
  (innerSL ℝ e₀).comp (WithLp.fstL 2 ℝ E ℝ)

private lemma torquedPotential_eq_clm (e₀ : E) :
    torquedPotential e₀ = (torquedPotentialCLM e₀) ∘ UpperHalfSpace.coe := by
  funext x
  simp [torquedPotentialCLM, real_inner_comm]

/-- The potential `torquedPotential e₀` is smooth on `UpperHalfSpace E`. -/
theorem contMDiff_torquedPotential (e₀ : E) :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (torquedPotential e₀) := by
  rw [torquedPotential_eq_clm]
  exact (torquedPotentialCLM e₀).contDiff.contMDiff.comp (contMDiff_coe.of_le le_top)

private def torquedPotentialMap (e₀ : E) : C^∞⟮J, UpperHalfSpace E; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨torquedPotential e₀, contMDiff_torquedPotential e₀⟩

/-- The generating 1-form `ω = d(torquedPotential e₀)` for the global proper torqued
counterexample on `UpperHalfSpace E`. -/
@[nolint defsWithUnderscore]
def torquedForm (e₀ : E) : SmoothForm J (UpperHalfSpace E) ℝ 1 :=
  mextDerivₗ J 0 (SmoothForm.ofFunction (torquedPotentialMap e₀))

/-- Evaluating `torquedForm e₀` on a tangent vector `v` extracts `⟪v.fst, e₀⟫`. -/
@[simp]
theorem torquedForm_apply (e₀ : E) (x : UpperHalfSpace E) (v : TangentSpace J x) :
    (torquedForm e₀).1 x ![v] = inner ℝ (tangentSpaceCastModel J x v).fst e₀ := by
  rw [torquedForm, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
  change mvfderiv J (torquedPotential e₀) x v = _
  rw [torquedPotential_eq_clm, mvfderiv_clm_comp_coe]
  simp [torquedPotentialCLM, real_inner_comm]

/-- When `‖e₀‖ = 1`, the generating 1-form `torquedForm e₀` is nowhere zero. -/
theorem torquedForm_ne_zero {e₀ : E} (he₀ : ‖e₀‖ = 1) (x : UpperHalfSpace E) :
    (torquedForm e₀).1 x ≠ 0 := by
  intro h0
  have heval : (torquedForm e₀).1 x ![constantField (WithLp.toLp 2 (e₀, 0)) x] = 0 := by
    simpa using congrFun (congrArg DFunLike.coe h0) ![constantField (WithLp.toLp 2 (e₀, 0)) x]
  rw [torquedForm_apply, constantField_apply, ContinuousLinearEquiv.apply_symm_apply] at heval
  simp only [WithLp.toLp_fst, real_inner_self_eq_norm_sq, he₀, one_pow] at heval
  exact one_ne_zero heval

/-- The global proper torqued vector field `V(x, t) = exp(⟪x, e₀⟫) ∂_t` on `UpperHalfSpace E`. -/
@[nolint defsWithUnderscore]
def torquedCounterexampleField (e₀ : E) (x : UpperHalfSpace E) : TangentSpace J x :=
  Real.exp (torquedPotential e₀ x) • constantField (WithLp.toLp 2 (0, 1)) x

/-- Unfolding formula for `torquedCounterexampleField`. -/
@[simp]
theorem torquedCounterexampleField_apply (e₀ : E) (x : UpperHalfSpace E) :
    torquedCounterexampleField e₀ x =
      Real.exp (torquedPotential e₀ x) • constantField (WithLp.toLp 2 (0, 1)) x := by
  rw [torquedCounterexampleField]

/-- The vector field `torquedCounterexampleField e₀` is smooth. -/
theorem contMDiff_torquedCounterexampleField [CompleteSpace E] (e₀ : E) :
    ContMDiff J ((J).prod J) (⊤ : ℕ∞) (T% (torquedCounterexampleField e₀)) := by
  have h :
      (fun x : UpperHalfSpace E ↦ TotalSpace.mk' P x (torquedCounterexampleField e₀ x)) =
        fun x : UpperHalfSpace E ↦
          TotalSpace.mk' P x
            (Real.exp (torquedPotential e₀ x) • constantField (WithLp.toLp 2 (0, 1)) x) := by
    funext x
    rw [torquedCounterexampleField_apply]
  rw [h]
  exact contMDiff_smul_constantField
    (Real.contDiff_exp.contMDiff.comp (contMDiff_torquedPotential e₀))
    (WithLp.toLp 2 (0, 1))

/-- The vector field `torquedCounterexampleField e₀` is nowhere zero. -/
theorem torquedCounterexampleField_ne_zero (e₀ : E) (x : UpperHalfSpace E) :
    torquedCounterexampleField e₀ x ≠ 0 := by
  intro h
  have hmodel := congrArg (tangentSpaceCastModel J x) h
  rw [torquedCounterexampleField_apply, map_smul, map_zero, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hmodel
  have hsnd := congrArg WithLp.snd hmodel
  simp only [WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one, WithLp.zero_snd] at hsnd
  exact Real.exp_ne_zero _ hsnd

/-- The conformal scalar `f(x, t) = -exp(⟪x, e₀⟫) / t` for the proper torqued counterexample. -/
@[nolint defsWithUnderscore]
def torquedCounterexampleScalar (e₀ : E) (x : UpperHalfSpace E) : ℝ :=
  -(Real.exp (torquedPotential e₀ x)) / height x

/-- Unfolding formula for `torquedCounterexampleScalar`. -/
@[simp]
theorem torquedCounterexampleScalar_apply (e₀ : E) (x : UpperHalfSpace E) :
    torquedCounterexampleScalar e₀ x = -(Real.exp (torquedPotential e₀ x)) / height x := by
  rw [torquedCounterexampleScalar]

/-- The conformal scalar `torquedCounterexampleScalar e₀` is smooth. -/
theorem contMDiff_torquedCounterexampleScalar (e₀ : E) :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (torquedCounterexampleScalar e₀) := by
  have h : torquedCounterexampleScalar e₀ =
      fun x : UpperHalfSpace E ↦ -(Real.exp (torquedPotential e₀ x)) / height x := by
    funext x
    exact torquedCounterexampleScalar_apply e₀ x
  rw [h]
  exact (Real.contDiff_exp.contMDiff.comp (contMDiff_torquedPotential e₀)).neg.div₀
    contMDiff_height fun x ↦ (height_pos x).ne'

/-- The conformal scalar `torquedCounterexampleScalar e₀` is nowhere zero. -/
theorem torquedCounterexampleScalar_ne_zero (e₀ : E) (x : UpperHalfSpace E) :
    torquedCounterexampleScalar e₀ x ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _)) (height_pos x).ne'

/-- When `‖e₀‖ = 1`, `(torquedCounterexampleField e₀, torquedCounterexampleScalar e₀,
torquedForm e₀)` is a global proper torqued vector field on `UpperHalfSpace E` with nowhere-zero
conformal scalar, refuting the un-repaired non-existence claim in all dimensions at least two. -/
theorem isProperTorqued_torquedCounterexample [FiniteDimensional ℝ E] {e₀ : E}
    (he₀ : ‖e₀‖ = 1) :
    IsProperTorqued (torquedCounterexampleField e₀) (torquedCounterexampleScalar e₀)
      (torquedForm e₀) := by
  let eₙ : P := WithLp.toLp 2 (0, 1)
  refine ⟨⟨⟨contMDiff_torquedCounterexampleField e₀, contMDiff_torquedCounterexampleScalar e₀,
    torquedCounterexampleField_ne_zero e₀, fun x v ↦ ?_⟩,
    torquedCounterexampleScalar_ne_zero e₀, torquedForm_ne_zero he₀⟩, fun x ↦ ?_⟩
  · have hfield : torquedCounterexampleField e₀ =
        (fun y : UpperHalfSpace E ↦ Real.exp (torquedPotential e₀ y)) • constantField eₙ := by
      funext y
      exact torquedCounterexampleField_apply e₀ y
    have hexp : MDifferentiableAt J 𝓘(ℝ)
        (fun y : UpperHalfSpace E ↦ Real.exp (torquedPotential e₀ y)) x :=
      ((Real.contDiff_exp.contMDiff.comp (contMDiff_torquedPotential e₀)) x).mdifferentiableAt
        (by simp)
    apply (tangentSpaceCastModel J x).injective
    conv_lhs => rw [hfield]
    rw [tangentSpaceCastModel_leviCivitaConnection_smul_const_vertical x hexp v]
    simp only [map_add, map_smul]
    have hd :
        mvfderiv J (fun y : UpperHalfSpace E ↦ Real.exp (torquedPotential e₀ y)) x v =
          Real.exp (torquedPotential e₀ x) * (torquedForm e₀).1 x ![v] := by
      have hpot : MDifferentiableAt J 𝓘(ℝ) (torquedPotential e₀) x :=
        (contMDiff_torquedPotential e₀ x).mdifferentiableAt (by simp)
      have hcomp := mvfderiv_comp_apply_of_differentiableAt
        (Real.differentiableAt_exp (x := torquedPotential e₀ x)) hpot v
      have hfun : (fun y : UpperHalfSpace E ↦ Real.exp (torquedPotential e₀ y)) =
          Real.exp ∘ torquedPotential e₀ := rfl
      rw [hfun, hcomp, (Real.hasDerivAt_exp (torquedPotential e₀ x)).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      have hmvf : mvfderiv J (torquedPotential e₀) x v = (torquedForm e₀).1 x ![v] := by
        rw [torquedForm, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
        rfl
      rw [hmvf, mul_comm]
    rw [hd, torquedCounterexampleScalar_apply, torquedCounterexampleField_apply, map_smul,
      constantField_apply, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
    have hcoeff1 :
        Real.exp (torquedPotential e₀ x) * -(height x)⁻¹ =
          -Real.exp (torquedPotential e₀ x) / height x := by
      ring
    have hcoeff2 :
        Real.exp (torquedPotential e₀ x) * (torquedForm e₀).1 x ![v] =
          (torquedForm e₀).1 x ![v] * Real.exp (torquedPotential e₀ x) := by
      ring
    rw [hcoeff1, hcoeff2]
  · rw [torquedForm_apply, torquedCounterexampleField_apply, map_smul, constantField_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    simp

end TorquedCounterexample

section AntiTorquedScalars

variable {E : Type*} [NormedAddCommGroup E]

/-- The conformal scalar `f(x, t) = (√(1 + t²))⁻¹` paired with
`antiTorquedCounterexampleField`. -/
@[nolint defsWithUnderscore]
def antiTorquedCounterexampleScalar (x : UpperHalfSpace E) : ℝ :=
  (Real.sqrt (1 + height x ^ 2))⁻¹

/-- Unfolding formula for `antiTorquedCounterexampleScalar`. -/
@[simp]
theorem antiTorquedCounterexampleScalar_apply (x : UpperHalfSpace E) :
    antiTorquedCounterexampleScalar x = (Real.sqrt (1 + height x ^ 2))⁻¹ := by
  rw [antiTorquedCounterexampleScalar]

private lemma one_add_height_sq_pos (x : UpperHalfSpace E) : 0 < 1 + height x ^ 2 := by
  positivity

private lemma sqrt_one_add_height_sq_pos (x : UpperHalfSpace E) :
    0 < Real.sqrt (1 + height x ^ 2) :=
  Real.sqrt_pos.mpr (one_add_height_sq_pos x)

/-- `antiTorquedCounterexampleScalar` takes values strictly inside `(0, 1)` everywhere, so it never
takes values `-1`, `0`, or `1`. -/
theorem antiTorquedCounterexampleScalar_mem_Ioo (x : UpperHalfSpace E) :
    antiTorquedCounterexampleScalar x ∈ Set.Ioo 0 1 := by
  have hs_gt : 1 < Real.sqrt (1 + height x ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith [sq_pos_of_pos (height_pos x)]
  refine ⟨inv_pos.mpr (sqrt_one_add_height_sq_pos x), ?_⟩
  rw [antiTorquedCounterexampleScalar_apply, inv_lt_one_iff₀]
  exact Or.inr hs_gt

/-- `antiTorquedCounterexampleScalar` is non-constant on `UpperHalfSpace E`. -/
theorem exists_ne_antiTorquedCounterexampleScalar :
    ∃ x y : UpperHalfSpace E,
      antiTorquedCounterexampleScalar x ≠ antiTorquedCounterexampleScalar y := by
  have hp₁ : 0 < (WithLp.toLp 2 ((0 : E), (1 : ℝ))).snd := by simp
  have hp₂ : 0 < (WithLp.toLp 2 ((0 : E), (2 : ℝ))).snd := by simp
  refine ⟨mk (WithLp.toLp 2 (0, 1)) hp₁, mk (WithLp.toLp 2 (0, 2)) hp₂, fun h ↦ ?_⟩
  rw [antiTorquedCounterexampleScalar_apply, antiTorquedCounterexampleScalar_apply,
    height_mk, height_mk, WithLp.toLp_snd, WithLp.toLp_snd, inv_inj] at h
  have hsq := congrArg (fun r : ℝ ↦ r ^ 2) h
  norm_num at hsq

/-- Conformal scalar `f(x, t) = t + t⁻¹ + 1` used in dimension one (`[Subsingleton E]`) to show
that `verticalAntiTorquedField` is anti-torqued even with a proper non-constant scalar avoiding
`-1`, `0`, and `1`. -/
@[nolint defsWithUnderscore]
def antiTorquedOneDimScalar (x : UpperHalfSpace E) : ℝ :=
  height x + (height x)⁻¹ + 1

/-- Unfolding formula for `antiTorquedOneDimScalar`. -/
@[simp]
theorem antiTorquedOneDimScalar_apply (x : UpperHalfSpace E) :
    antiTorquedOneDimScalar x = height x + (height x)⁻¹ + 1 := by
  rw [antiTorquedOneDimScalar]

/-- `antiTorquedOneDimScalar` is bounded below by `3` everywhere, hence nowhere `-1`, `0`, or
`1`. -/
theorem three_le_antiTorquedOneDimScalar (x : UpperHalfSpace E) :
    3 ≤ antiTorquedOneDimScalar x := by
  have ht : 0 < height x := height_pos x
  have hsq : 0 ≤ (height x - 1) ^ 2 := sq_nonneg _
  have hsum : 2 ≤ height x + (height x)⁻¹ := by
    have hdiv : 0 ≤ (height x - 1) ^ 2 / height x := div_nonneg hsq ht.le
    have hid : (height x - 1) ^ 2 / height x = height x + (height x)⁻¹ - 2 := by
      field_simp
      ring
    linarith
  rw [antiTorquedOneDimScalar_apply]
  linarith

/-- `antiTorquedOneDimScalar` is non-constant on `UpperHalfSpace E`. -/
theorem exists_ne_antiTorquedOneDimScalar :
    ∃ x y : UpperHalfSpace E, antiTorquedOneDimScalar x ≠ antiTorquedOneDimScalar y := by
  have hp₁ : 0 < (WithLp.toLp 2 ((0 : E), (1 : ℝ))).snd := by simp
  have hp₂ : 0 < (WithLp.toLp 2 ((0 : E), (2 : ℝ))).snd := by simp
  refine ⟨mk (WithLp.toLp 2 (0, 1)) hp₁, mk (WithLp.toLp 2 (0, 2)) hp₂, ?_⟩
  rw [antiTorquedOneDimScalar_apply, antiTorquedOneDimScalar_apply, height_mk, height_mk,
    WithLp.toLp_snd, WithLp.toLp_snd]
  norm_num

variable [NormedSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

private lemma contMDiff_sqrt_one_add_height_sq :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (fun x : UpperHalfSpace E ↦ Real.sqrt (1 + height x ^ 2)) := by
  intro x
  have hrad : ContMDiffAt J 𝓘(ℝ) (⊤ : ℕ∞) (fun y : UpperHalfSpace E ↦ 1 + height y ^ 2) x :=
    contMDiffAt_const.add ((contMDiff_height x).pow 2)
  exact (Real.contDiffAt_sqrt (one_add_height_sq_pos x).ne').contMDiffAt.comp x hrad

/-- The conformal scalar `antiTorquedCounterexampleScalar` is smooth. -/
theorem contMDiff_antiTorquedCounterexampleScalar :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (antiTorquedCounterexampleScalar (E := E)) := by
  have h : antiTorquedCounterexampleScalar (E := E) =
      fun x : UpperHalfSpace E ↦ (Real.sqrt (1 + height x ^ 2))⁻¹ := by
    funext x
    exact antiTorquedCounterexampleScalar_apply x
  rw [h]
  exact contMDiff_sqrt_one_add_height_sq.inv₀ fun x ↦ (sqrt_one_add_height_sq_pos x).ne'

/-- The scalar `antiTorquedOneDimScalar` is smooth on `UpperHalfSpace E`. -/
theorem contMDiff_antiTorquedOneDimScalar :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (antiTorquedOneDimScalar (E := E)) := by
  have h : antiTorquedOneDimScalar (E := E) =
      fun x : UpperHalfSpace E ↦ height x + (height x)⁻¹ + 1 := by
    funext x
    exact antiTorquedOneDimScalar_apply x
  rw [h]
  exact (contMDiff_height.add (contMDiff_height.inv₀ fun x ↦ (height_pos x).ne')).add
    contMDiff_const

/-- In dimension one (`[Subsingleton E]`), `antiTorquedOneDimScalar` is a proper map to `ℝ`. -/
theorem isProperMap_antiTorquedOneDimScalar [Subsingleton E] :
    IsProperMap (antiTorquedOneDimScalar (E := E)) := by
  rw [isProperMap_iff_isCompact_preimage]
  have hf_cont : Continuous (antiTorquedOneDimScalar (E := E)) :=
    contMDiff_antiTorquedOneDimScalar.continuous
  refine ⟨hf_cont, fun K hK ↦ ?_⟩
  rcases hK.isBounded.subset_closedBall (0 : ℝ) with ⟨r, hr⟩
  set R : ℝ := max 1 r
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  have hsub : antiTorquedOneDimScalar (E := E) ⁻¹' K ⊆
      {x : UpperHalfSpace E | height x ∈ Set.Icc R⁻¹ R} := by
    intro x hx
    have hx_ball : antiTorquedOneDimScalar x ∈ Metric.closedBall (0 : ℝ) r := hr hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx_ball
    have hx_le : antiTorquedOneDimScalar x ≤ R :=
      (le_abs_self _).trans (hx_ball.trans (le_max_right 1 r))
    have ht_pos : 0 < height x := height_pos x
    have ht_inv_pos : 0 < (height x)⁻¹ := inv_pos.mpr ht_pos
    rw [antiTorquedOneDimScalar_apply] at hx_le
    refine ⟨?_, by linarith⟩
    have hinv_le : (height x)⁻¹ ≤ R := by linarith
    exact inv_le_of_inv_le₀ ht_pos hinv_le
  let hψ_pos (t : ℝ) : 0 < (WithLp.toLp 2 ((0 : E), Real.exp t)).snd := by
    rw [WithLp.toLp_snd]
    exact Real.exp_pos t
  let ψ : ℝ → UpperHalfSpace E := fun t ↦ mk (WithLp.toLp 2 (0, Real.exp t)) (hψ_pos t)
  have hψ_cont : Continuous ψ := by
    have hcoe : (UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ ψ =
        (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap ∘
          (fun t : ℝ ↦ ((0 : E), Real.exp t)) := by
      funext t
      simp [ψ]
    have hmd : ContMDiff 𝓘(ℝ) J (⊤ : ℕ∞) ((UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ ψ) := by
      rw [hcoe]
      let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
      exact L.contDiff.contMDiff.comp
        ((contDiff_const (c := (0 : E))).prodMk Real.contDiff_exp).contMDiff
    exact (contMDiff_coe_comp_iff.mp hmd).continuous
  have himage : {x : UpperHalfSpace E | height x ∈ Set.Icc R⁻¹ R} ⊆
      ψ '' Set.Icc (Real.log R⁻¹) (Real.log R) := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨Real.log (height x), ⟨Real.log_le_log (inv_pos.mpr hR_pos) hx1,
      Real.log_le_log (height_pos x) hx2⟩, ?_⟩
    apply ext_fst_height
    · exact Subsingleton.elim _ _
    · simp [ψ, Real.exp_log (height_pos x)]
  have hcomp : IsCompact (ψ '' Set.Icc (Real.log R⁻¹) (Real.log R)) :=
    isCompact_Icc.image hψ_cont
  exact hcomp.of_isClosed_subset (hK.isClosed.preimage hf_cont) (hsub.trans himage)

end AntiTorquedScalars

section AntiTorquedCounterexamples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- The vector field `V(x, t) = (-t / √(1 + t²)) ∂_t` providing a global non-constant-scalar
anti-torqued vector field on `UpperHalfSpace E` in all dimensions. -/
@[nolint defsWithUnderscore]
def antiTorquedCounterexampleField (x : UpperHalfSpace E) : TangentSpace J x :=
  (-(height x) / Real.sqrt (1 + height x ^ 2)) • constantField (WithLp.toLp 2 (0, 1)) x

/-- Unfolding formula for `antiTorquedCounterexampleField`. -/
@[simp]
theorem antiTorquedCounterexampleField_apply (x : UpperHalfSpace E) :
    antiTorquedCounterexampleField x =
      (-(height x) / Real.sqrt (1 + height x ^ 2)) • constantField (WithLp.toLp 2 (0, 1)) x := by
  rw [antiTorquedCounterexampleField]

/-- The vector field `antiTorquedCounterexampleField` is smooth. -/
theorem contMDiff_antiTorquedCounterexampleField [CompleteSpace E] :
    ContMDiff J ((J).prod J) (⊤ : ℕ∞) (T% (antiTorquedCounterexampleField (E := E))) := by
  have h :
      (fun x : UpperHalfSpace E ↦ TotalSpace.mk' P x (antiTorquedCounterexampleField x)) =
        fun x : UpperHalfSpace E ↦
          TotalSpace.mk' P x
            ((-(height x) / Real.sqrt (1 + height x ^ 2)) •
              constantField (WithLp.toLp 2 (0, 1)) x) := by
    funext x
    rw [antiTorquedCounterexampleField_apply]
  rw [h]
  exact contMDiff_smul_constantField
    (contMDiff_height.neg.div₀ contMDiff_sqrt_one_add_height_sq
      fun x ↦ (sqrt_one_add_height_sq_pos x).ne')
    (WithLp.toLp 2 (0, 1))

/-- The vector field `antiTorquedCounterexampleField` is nowhere zero. -/
theorem antiTorquedCounterexampleField_ne_zero (x : UpperHalfSpace E) :
    antiTorquedCounterexampleField x ≠ 0 := by
  intro h
  have hmodel := congrArg (tangentSpaceCastModel J x) h
  rw [antiTorquedCounterexampleField_apply, map_smul, map_zero, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hmodel
  have hsnd := congrArg WithLp.snd hmodel
  simp only [WithLp.smul_snd, WithLp.toLp_snd, smul_eq_mul, mul_one, WithLp.zero_snd] at hsnd
  exact div_ne_zero (neg_ne_zero.mpr (height_pos x).ne')
    (sqrt_one_add_height_sq_pos x).ne' hsnd

private lemma hasDerivAt_neg_div_sqrt (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -r / Real.sqrt (1 + r ^ 2))
      (-((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹) t := by
  have hrad : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hrad
  have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1) t := (hasDerivAt_id t).neg
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 + r ^ 2)) ((2 * t) / (2 * Real.sqrt (1 + t ^ 2)))
      t := by
    have hpow : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).pow 2)
    exact hpow.sqrt hrad.ne'
  have hdiv := h1.div h2 hs.ne'
  convert hdiv using 1
  have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hrad.le
  rw [hsq]
  have hsne : Real.sqrt (1 + t ^ 2) ≠ 0 := hs.ne'
  have hrne : 1 + t ^ 2 ≠ 0 := hrad.ne'
  field_simp
  rw [hsq]
  ring

private lemma tangentSpaceCastModel_antiTorquedCounterexampleField (x : UpperHalfSpace E) :
    tangentSpaceCastModel J x (antiTorquedCounterexampleField x) =
      (-(height x) / Real.sqrt (1 + height x ^ 2)) • WithLp.toLp 2 (0, 1) := by
  rw [antiTorquedCounterexampleField_apply, map_smul, constantField_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- `antiTorquedCounterexampleField` is globally anti-torqued on `UpperHalfSpace E` with
conformal scalar `antiTorquedCounterexampleScalar`. -/
theorem isAntiTorqued_antiTorquedCounterexample [FiniteDimensional ℝ E] :
    IsAntiTorqued (antiTorquedCounterexampleField (E := E))
      (antiTorquedCounterexampleScalar (E := E)) := by
  let cov := leviCivitaConnection J (UpperHalfSpace E)
  let eₙ : P := WithLp.toLp 2 (0, 1)
  refine ⟨contMDiff_antiTorquedCounterexampleField, contMDiff_antiTorquedCounterexampleScalar,
    antiTorquedCounterexampleField_ne_zero,
    fun x ↦ (antiTorquedCounterexampleScalar_mem_Ioo x).1.ne', fun x v ↦ ?_⟩
  let φ : ℝ → ℝ := fun r ↦ -r / Real.sqrt (1 + r ^ 2)
  have hfield : (antiTorquedCounterexampleField (E := E)) =
      (fun y : UpperHalfSpace E ↦ φ (height y)) • constantField eₙ := by
    funext y
    exact antiTorquedCounterexampleField_apply y
  have hφ : MDifferentiableAt J 𝓘(ℝ) (fun y : UpperHalfSpace E ↦ φ (height y)) x :=
    ((hasDerivAt_neg_div_sqrt (height x)).differentiableAt.mdifferentiableAt.comp x
      (mdifferentiableAt_height x))
  apply (tangentSpaceCastModel J x).injective
  conv_lhs => rw [hfield]
  rw [tangentSpaceCastModel_leviCivitaConnection_smul_const_vertical x hφ v]
  simp only [map_smul, map_sub]
  let u : P := tangentSpaceCastModel J x v
  have hd :
      mvfderiv J (fun y : UpperHalfSpace E ↦ φ (height y)) x v =
        -((1 + height x ^ 2) * Real.sqrt (1 + height x ^ 2))⁻¹ * u.snd := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt
      (hasDerivAt_neg_div_sqrt (height x)).differentiableAt (mdifferentiableAt_height x) v
    have hfun : (fun y : UpperHalfSpace E ↦ φ (height y)) = φ ∘ height := rfl
    rw [hfun, hcomp, (hasDerivAt_neg_div_sqrt (height x)).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mvfderiv_height_apply]
    exact mul_comm _ _
  have hinner :
      inner ℝ (antiTorquedCounterexampleField x) v =
        -(u.snd / (Real.sqrt (1 + height x ^ 2) * height x)) := by
    rw [inner_def, tangentSpaceCastModel_antiTorquedCounterexampleField x,
      real_inner_smul_left, WithLp.prod_inner_apply]
    simp only [inner_zero_left, zero_add, RCLike.inner_apply, conj_trivial, mul_one]
    have hx : height x ≠ 0 := (height_pos x).ne'
    have hs : Real.sqrt (1 + height x ^ 2) ≠ 0 := (sqrt_one_add_height_sq_pos x).ne'
    change (-(height x) / Real.sqrt (1 + height x ^ 2) * u.snd) / height x ^ 2 = _
    field_simp
  rw [hd, antiTorquedCounterexampleScalar_apply, hinner, antiTorquedCounterexampleField_apply,
    map_smul, constantField_apply, ContinuousLinearEquiv.apply_symm_apply, smul_smul]
  have hx : height x ≠ 0 := (height_pos x).ne'
  have hs : Real.sqrt (1 + height x ^ 2) ≠ 0 := (sqrt_one_add_height_sq_pos x).ne'
  have hsq : Real.sqrt (1 + height x ^ 2) ^ 2 = 1 + height x ^ 2 :=
    Real.sq_sqrt (one_add_height_sq_pos x).le
  have hc1 : φ (height x) * -(height x)⁻¹ = (Real.sqrt (1 + height x ^ 2))⁻¹ := by
    dsimp [φ]
    field_simp
  have hc2 :
      -((1 + height x ^ 2) * Real.sqrt (1 + height x ^ 2))⁻¹ * u.snd =
        -((Real.sqrt (1 + height x ^ 2))⁻¹ *
          (-(u.snd / (Real.sqrt (1 + height x ^ 2) * height x)) *
            (-(height x) / Real.sqrt (1 + height x ^ 2)))) := by
    have hne : 1 + height x ^ 2 ≠ 0 := (one_add_height_sq_pos x).ne'
    field_simp
    rw [hsq]
  rw [hc1, hc2, smul_sub, smul_smul, sub_eq_add_neg, neg_smul]

/-- In dimension one (`[Subsingleton E]`), `verticalAntiTorquedField` is anti-torqued with the
conformal scalar `antiTorquedOneDimScalar`. -/
theorem isAntiTorqued_verticalAntiTorquedField_oneDim [FiniteDimensional ℝ E] [Subsingleton E] :
    IsAntiTorqued (verticalAntiTorquedField (E := E)) (antiTorquedOneDimScalar (E := E)) := by
  refine ⟨contMDiff_verticalAntiTorquedField, contMDiff_antiTorquedOneDimScalar,
    fun x h ↦ ?_, fun x ↦ ?_, fun x v ↦ ?_⟩
  · have hnorm := norm_verticalAntiTorquedField x
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · linarith [three_le_antiTorquedOneDimScalar x]
  · have hv : v = (-((tangentSpaceCastModel J x v).snd) / height x) •
        verticalAntiTorquedField x := by
      apply (tangentSpaceCastModel J x).injective
      rw [map_smul, tangentSpaceCastModel_verticalAntiTorquedField, smul_smul]
      have hx : height x ≠ 0 := (height_pos x).ne'
      have hc : (-((tangentSpaceCastModel J x v).snd) / height x) * (-height x) =
          (tangentSpaceCastModel J x v).snd := by
        field_simp
      rw [hc]
      apply (WithLp.ext_iff 2).mpr
      refine Prod.ext (Subsingleton.elim _ _) ?_
      simp
    rw [hv, map_smul, leviCivitaConnection_vertical_vertical, smul_zero, real_inner_smul_right,
      inner_vertical_self, mul_one, sub_self, smul_zero]

end AntiTorquedCounterexamples

end Papers.arxiv_2504_13514
