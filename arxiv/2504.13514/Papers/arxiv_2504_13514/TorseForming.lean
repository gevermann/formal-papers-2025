module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces", arXiv:2504.13514v1,
   https://arxiv.org/abs/2504.13514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Foliation.GodbillonVey
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita

/-!
# Torse-forming, torqued, and anti-torqued vector fields

This module develops the Riemannian geometry of torse-forming vector fields and their special
subclasses—concircular, recurrent, torqued, proper torqued, and anti-torqued vector fields—under
standard Lean axioms, following Aydin, Mihai, and Özgür (`arXiv:2504.13514v1`).

## Main declarations

* `TauCeti.Manifold.vectorFieldFlatForm` (imported) and `Papers.arxiv_2504_13514.generative`:
  metric duality between smooth vector fields and smooth degree-one differential forms.
* `Papers.arxiv_2504_13514.IsTorseForming`, `Papers.arxiv_2504_13514.IsProperTorseForming`,
  `Papers.arxiv_2504_13514.IsConcircular`, `Papers.arxiv_2504_13514.IsRecurrent`,
  `Papers.arxiv_2504_13514.IsTorqued`, `Papers.arxiv_2504_13514.IsProperTorqued`,
  `Papers.arxiv_2504_13514.IsAntiTorqued`, and `Papers.arxiv_2504_13514.IsUnitGeodesic`:
  the defining covariant-derivative predicates for torse-forming vector fields and their special
  classes.
* `Papers.arxiv_2504_13514.not_const_norm_of_isProperTorqued`,
  `Papers.arxiv_2504_13514.not_const_norm_of_isTorqued_nonvanish_opens`, and
  `Papers.arxiv_2504_13514.not_const_norm_of_isTorqued_exists_ne_zero`: a proper torqued vector
  field cannot have constant length (under both pointwise and open-subset properness).
* `Papers.arxiv_2504_13514.isUnitGeodesic_of_isAntiTorqued_const_norm`: every anti-torqued vector
  field of constant length is a unit geodesic vector field.
* `Papers.arxiv_2504_13514.generative_eq_of_isProperTorseForming_const_norm` and
  `Papers.arxiv_2504_13514.isAntiTorqued_of_isProperTorseForming_norm_eq_one`: a proper
  torse-forming vector field of constant length is parallel to its generative, and unit proper
  torse-forming vector fields are anti-torqued.
* `Papers.arxiv_2504_13514.restrictVectorField`, `Papers.arxiv_2504_13514.restrictOneForm`,
  `Papers.arxiv_2504_13514.leviCivitaConnection_restrictOpen`, and `.restrictOpen` lemmas for
  open submanifolds.

## Source correspondence

* Section 1 (`Manuscript-Aydin-Mihai-Ozgur.tex`, equations `tors` and `a-tor`): metric duality
  (`vectorFieldFlatForm`, `generative`) and the definitions of torse-forming, proper
  torse-forming, concircular, recurrent, torqued, proper torqued, and anti-torqued vector fields.
* Section 3 (`Manuscript-Aydin-Mihai-Ozgur.tex`, labels `torq-nonconst`, `anti-unit`,
  `tors-cons`): constant-length obstructions and characterizations
  (`eq_zero_of_isTorqued_const_norm`, `not_const_norm_of_isProperTorqued`,
  `not_const_norm_of_isTorqued_nonvanish_opens`, `not_const_norm_of_isTorqued_exists_ne_zero`,
  `isUnitGeodesic_of_isAntiTorqued_const_norm`,
  `leviCivitaConnection_self_ne_zero_of_isProperTorqued`,
  `generative_eq_of_isTorseForming_const_norm`,
  `generative_eq_of_isProperTorseForming_const_norm`,
  `isAntiTorqued_of_isProperTorseForming_norm_eq_one`).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold TauCeti

namespace Papers.arxiv_2504_13514

open CovariantDerivative Riemannian.Tensor TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Duality

variable [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The dual 1-form `vectorFieldFlatForm V hV` vanishes at `x` if and only if `V` vanishes at
`x`. -/
theorem vectorFieldFlatForm_eq_zero_iff
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    (V : Π x : M, TangentSpace I x) (hV : CMDiff (⊤ : ℕ∞) (T% V)) (x : M) :
    (vectorFieldFlatForm V hV).1 x = 0 ↔ V x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  · have h0 : inner ℝ (V x) (V x) = 0 := by
      simpa [vectorFieldFlatForm_apply] using congrFun (congrArg DFunLike.coe h) ![V x]
    exact inner_self_eq_zero.mp h0
  · have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hv, vectorFieldFlatForm_apply, h, inner_zero_left]
    rfl

/-- If `V` does not vanish at `x`, then its dual 1-form `vectorFieldFlatForm V hV` does not
vanish at `x`. -/
theorem vectorFieldFlatForm_ne_zero
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    {V : Π x : M, TangentSpace I x} (hV : CMDiff (⊤ : ℕ∞) (T% V)) {x : M}
    (hVx : V x ≠ 0) :
    (vectorFieldFlatForm V hV).1 x ≠ 0 :=
  (vectorFieldFlatForm_eq_zero_iff V hV x).not.mpr hVx

variable [FiniteDimensional ℝ E]

/-- The generative vector field dual to a smooth 1-form `ω`, characterized by
`⟪generative ω x, v⟫ = ω_x(v)`. -/
@[nolint defsWithUnderscore]
def generative (ω : SmoothForm I M ℝ 1) (x : M) : TangentSpace I x :=
  rieszDual (I := I) x (SmoothForm.degreeOneEquiv ω x)

/-- Defining formula for `generative` via the fibrewise Riesz duality equivalence. -/
theorem generative_def (ω : SmoothForm I M ℝ 1) (x : M) :
    generative ω x = rieszDual (I := I) x (SmoothForm.degreeOneEquiv ω x) := by
  rw [generative]

/-- Pairing the generative vector field of `ω` on the left with a tangent vector evaluates `ω`. -/
@[simp]
theorem inner_generative (ω : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    inner ℝ (generative ω x) v = ω.1 x ![v] := by
  rw [generative_def, inner_rieszDual, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Pairing a tangent vector with the generative vector field of `ω` on the right evaluates `ω`. -/
@[simp]
theorem inner_generative_right (ω : SmoothForm I M ℝ 1) (x : M) (v : TangentSpace I x) :
    inner ℝ v (generative ω x) = ω.1 x ![v] := by
  rw [real_inner_comm, inner_generative]

/-- A tangent vector equals `generative ω x` if and only if pairing it with every tangent vector
agrees with `ω` at `x`. -/
theorem eq_generative_iff {ω : SmoothForm I M ℝ 1} {x : M} {w : TangentSpace I x} :
    w = generative ω x ↔ ∀ v, inner ℝ w v = ω.1 x ![v] := by
  rw [generative_def, eq_rieszDual_iff_inner_eq]
  simp only [SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- The generative vector field of `ω` vanishes at `x` if and only if `ω` vanishes at `x`. -/
@[simp]
theorem generative_eq_zero_iff {ω : SmoothForm I M ℝ 1} {x : M} :
    generative ω x = 0 ↔ ω.1 x = 0 := by
  rw [generative_def, LinearIsometryEquiv.map_eq_zero_iff]
  refine ⟨fun h ↦ ContinuousAlternatingMap.ext fun v ↦ ?_,
    fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  · have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hv, ← SmoothForm.degreeOneEquiv_apply_apply_vec, h]
    rfl
  · rw [SmoothForm.degreeOneEquiv_apply_apply_vec, h]
    rfl

/-- The generative vector field dual to a smooth 1-form is smooth. -/
theorem contMDiff_generative
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    (ω : SmoothForm I M ℝ 1) : CMDiff (⊤ : ℕ∞) (T% (generative ω)) := by
  intro x
  have : IsManifold I (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) M := by
    simpa using ‹IsManifold I (⊤ : ℕ∞) M›
  have hriesz :
      ContMDiffAt I I.tangent (⊤ : ℕ∞)
        (fun y ↦ TotalSpace.mk' E y (rieszDual (I := I) y (SmoothForm.degreeOneEquiv ω y))) x := by
    refine contMDiffAt_rieszDual (I := I) (n := (⊤ : ℕ∞)) x (mem_chart_source H x) fun j ↦ ?_
    have hframeOn :
        ContMDiffOn I (I.prod 𝓘(ℝ, E)) (⊤ : ℕ∞)
          (fun y ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x j y))
          (trivializationAt E (TangentSpace I) x).baseSet :=
      contMDiffOn_chartLocalFrame (I := I) (n := (⊤ : ℕ∞)) x j
    have hframe :
        ContMDiffAt I (I.prod 𝓘(ℝ, E)) (⊤ : ℕ∞)
          (fun y ↦ TotalSpace.mk' E y (chartLocalFrame (I := I) x j y)) x :=
      hframeOn.contMDiffAt
        ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
          (FiberBundle.mem_baseSet_trivializationAt' x))
    have hclm :
        ContMDiffAt I (I.prod 𝓘(ℝ)) (⊤ : ℕ∞)
          (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y
            (SmoothForm.degreeOneEquiv ω y (chartLocalFrame (I := I) x j y))) x :=
      ((SmoothForm.degreeOneEquiv ω).contMDiff x).clm_bundle_apply hframe
    exact (contMDiffAt_totalSpace_iff.mp hclm).2
  simpa only [← generative_def] using hriesz

/-- Taking the generative vector field of `vectorFieldFlatForm` recovers the vector field. -/
@[simp]
theorem generative_vectorFieldFlatForm
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    (V : Π x : M, TangentSpace I x) (hV : CMDiff (⊤ : ℕ∞) (T% V)) :
    generative (vectorFieldFlatForm V hV) = V := by
  funext x
  symm
  rw [eq_generative_iff]
  intro v
  simp

/-- Taking `vectorFieldFlatForm` of the generative vector field of a smooth 1-form recovers the
1-form. -/
@[simp]
theorem vectorFieldFlatForm_generative
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    (ω : SmoothForm I M ℝ 1) :
    vectorFieldFlatForm (generative ω) (contMDiff_generative ω) = ω := by
  ext x v
  have hv : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  rw [hv]
  simp

end Duality

section Predicates

variable [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- A nowhere-vanishing smooth vector field `V` is torse-forming with conformal scalar `f` and
generating 1-form `ω` when `∇_v V = f x • v + ω_x(v) • V x` everywhere. -/
@[expose, nolint defsWithUnderscore]
def IsTorseForming (V : Π x : M, TangentSpace I x) (f : M → ℝ) (ω : SmoothForm I M ℝ 1) :
    Prop :=
  CMDiff (⊤ : ℕ∞) (T% V) ∧ ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ x, V x ≠ 0) ∧
    ∀ x (v : TangentSpace I x),
      leviCivitaConnection I M V x v = f x • v + (ω.1 x ![v]) • V x

/-- Unfolding characterization of `IsTorseForming`. -/
theorem isTorseForming_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : SmoothForm I M ℝ 1) :
    IsTorseForming V f ω ↔
      CMDiff (⊤ : ℕ∞) (T% V) ∧ ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ x, V x ≠ 0) ∧
        ∀ x (v : TangentSpace I x),
          leviCivitaConnection I M V x v = f x • v + (ω.1 x ![v]) • V x :=
  Iff.rfl

theorem IsTorseForming.contMDiff_field {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) :
    CMDiff (⊤ : ℕ∞) (T% V) :=
  h.1

theorem IsTorseForming.contMDiff_scalar {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f :=
  h.2.1

theorem IsTorseForming.ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) (x : M) :
    V x ≠ 0 :=
  h.2.2.1 x

theorem IsTorseForming.covariantDerivative_eq {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M V x v = f x • v + (ω.1 x ![v]) • V x :=
  h.2.2.2 x v

/-- A torse-forming vector field is proper when both its conformal scalar and its generating 1-form
are nowhere zero. -/
@[expose, nolint defsWithUnderscore]
def IsProperTorseForming (V : Π x : M, TangentSpace I x) (f : M → ℝ) (ω : SmoothForm I M ℝ 1) :
    Prop :=
  IsTorseForming V f ω ∧ (∀ x, f x ≠ 0) ∧ (∀ x, ω.1 x ≠ 0)

/-- Unfolding characterization of `IsProperTorseForming`. -/
theorem isProperTorseForming_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : SmoothForm I M ℝ 1) :
    IsProperTorseForming V f ω ↔ IsTorseForming V f ω ∧ (∀ x, f x ≠ 0) ∧ (∀ x, ω.1 x ≠ 0) :=
  Iff.rfl

theorem IsProperTorseForming.isTorseForming {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω) :
    IsTorseForming V f ω :=
  h.1

theorem IsProperTorseForming.scalar_ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω) (x : M) :
    f x ≠ 0 :=
  h.2.1 x

theorem IsProperTorseForming.form_ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω) (x : M) :
    ω.1 x ≠ 0 :=
  h.2.2 x

theorem IsProperTorseForming.generative_ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω) (x : M) :
    generative ω x ≠ 0 :=
  generative_eq_zero_iff.not.mpr (h.form_ne_zero x)

/-- A torse-forming vector field is concircular when its generating 1-form vanishes identically. -/
@[expose, nolint defsWithUnderscore]
def IsConcircular (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  IsTorseForming V f 0

/-- Unfolding characterization of `IsConcircular`. -/
theorem isConcircular_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsConcircular V f ↔ IsTorseForming V f 0 :=
  Iff.rfl

/-- A torse-forming vector field is recurrent when its conformal scalar vanishes identically. -/
@[expose, nolint defsWithUnderscore]
def IsRecurrent (V : Π x : M, TangentSpace I x) (ω : SmoothForm I M ℝ 1) : Prop :=
  IsTorseForming V 0 ω

/-- Unfolding characterization of `IsRecurrent`. -/
theorem isRecurrent_iff (V : Π x : M, TangentSpace I x) (ω : SmoothForm I M ℝ 1) :
    IsRecurrent V ω ↔ IsTorseForming V 0 ω :=
  Iff.rfl

/-- A torqued vector field is a torse-forming vector field whose generating 1-form vanishes on the
vector field itself. -/
@[expose, nolint defsWithUnderscore]
def IsTorqued (V : Π x : M, TangentSpace I x) (f : M → ℝ) (ω : SmoothForm I M ℝ 1) : Prop :=
  IsTorseForming V f ω ∧ ∀ x, ω.1 x ![V x] = 0

/-- Unfolding characterization of `IsTorqued`. -/
theorem isTorqued_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) (ω : SmoothForm I M ℝ 1) :
    IsTorqued V f ω ↔ IsTorseForming V f ω ∧ ∀ x, ω.1 x ![V x] = 0 :=
  Iff.rfl

theorem IsTorqued.isTorseForming {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) :
    IsTorseForming V f ω :=
  h.1

theorem IsTorqued.orth {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) (x : M) :
    ω.1 x ![V x] = 0 :=
  h.2 x

/-- Equivalently, a torse-forming vector field is torqued if and only if it is everywhere orthogonal
to its generative vector field. -/
theorem isTorqued_iff_inner_generative_eq_zero (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : SmoothForm I M ℝ 1) :
    IsTorqued V f ω ↔ IsTorseForming V f ω ∧ ∀ x, inner ℝ (V x) (generative ω x) = 0 := by
  simp only [isTorqued_iff, inner_generative_right]

/-- A proper torqued vector field is a proper torse-forming vector field whose generating 1-form
vanishes on the vector field itself. -/
@[expose, nolint defsWithUnderscore]
def IsProperTorqued (V : Π x : M, TangentSpace I x) (f : M → ℝ) (ω : SmoothForm I M ℝ 1) :
    Prop :=
  IsProperTorseForming V f ω ∧ ∀ x, ω.1 x ![V x] = 0

/-- Unfolding characterization of `IsProperTorqued`. -/
theorem isProperTorqued_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (ω : SmoothForm I M ℝ 1) :
    IsProperTorqued V f ω ↔ IsProperTorseForming V f ω ∧ ∀ x, ω.1 x ![V x] = 0 :=
  Iff.rfl

theorem IsProperTorqued.isProperTorseForming {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) :
    IsProperTorseForming V f ω :=
  h.1

theorem IsProperTorqued.orth {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) (x : M) :
    ω.1 x ![V x] = 0 :=
  h.2 x

theorem IsProperTorqued.isTorqued {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) :
    IsTorqued V f ω :=
  ⟨h.1.1, h.2⟩

/-- An anti-torqued vector field with nowhere-vanishing smooth conformal scalar `f` satisfies
`∇_v V = f x • (v - ⟪V x, v⟫ • V x)` everywhere. -/
@[expose, nolint defsWithUnderscore]
def IsAntiTorqued (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  CMDiff (⊤ : ℕ∞) (T% V) ∧ ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ x, V x ≠ 0) ∧ (∀ x, f x ≠ 0) ∧
    ∀ x (v : TangentSpace I x),
      leviCivitaConnection I M V x v = f x • (v - inner ℝ (V x) v • V x)

/-- Unfolding characterization of `IsAntiTorqued`. -/
theorem isAntiTorqued_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsAntiTorqued V f ↔
      CMDiff (⊤ : ℕ∞) (T% V) ∧ ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧ (∀ x, V x ≠ 0) ∧
        (∀ x, f x ≠ 0) ∧
        ∀ x (v : TangentSpace I x),
          leviCivitaConnection I M V x v = f x • (v - inner ℝ (V x) v • V x) :=
  Iff.rfl

theorem IsAntiTorqued.contMDiff_field {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) :
    CMDiff (⊤ : ℕ∞) (T% V) :=
  h.1

theorem IsAntiTorqued.contMDiff_scalar {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f :=
  h.2.1

theorem IsAntiTorqued.ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (x : M) :
    V x ≠ 0 :=
  h.2.2.1 x

theorem IsAntiTorqued.scalar_ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (x : M) :
    f x ≠ 0 :=
  h.2.2.2.1 x

theorem IsAntiTorqued.covariantDerivative_eq {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (x : M) (v : TangentSpace I x) :
    leviCivitaConnection I M V x v = f x • (v - inner ℝ (V x) v • V x) :=
  h.2.2.2.2 x v

/-- Every anti-torqued vector field is proper torse-forming with generative `-f • V`. -/
theorem IsAntiTorqued.isProperTorseForming {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) :
    ∃ ω : SmoothForm I M ℝ 1, IsProperTorseForming V f ω ∧ generative ω = -f • V := by
  let g : C^((⊤ : ℕ∞) : WithTop ℕ∞)⟮I, M; ℝ⟯ := ⟨f, h.contMDiff_scalar⟩
  let ω : SmoothForm I M ℝ 1 :=
    -SmoothForm.funSMulₗ g (vectorFieldFlatForm V h.contMDiff_field)
  have hω_apply (x : M) (v : TangentSpace I x) :
      ω.1 x ![v] = -(f x * inner ℝ (V x) v) := by
    rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, vectorFieldFlatForm_apply,
      smul_eq_mul]
    rfl
  refine ⟨ω, ⟨⟨h.contMDiff_field, h.contMDiff_scalar, h.ne_zero, fun x v ↦ ?_⟩,
      h.scalar_ne_zero, fun x h0 ↦ ?_⟩, ?_⟩
  · rw [h.covariantDerivative_eq, hω_apply, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  · have hV0 : -(f x * inner ℝ (V x) (V x)) = 0 := by
      simpa [hω_apply] using congrFun (congrArg DFunLike.coe h0) ![V x]
    have hinner : inner ℝ (V x) (V x) = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp hV0) with hf | hv
      · exact (h.scalar_ne_zero x hf).elim
      · exact hv
    exact h.ne_zero x (inner_self_eq_zero.mp hinner)
  · funext x
    symm
    rw [eq_generative_iff]
    intro v
    change inner ℝ ((-f x) • V x) v = ω.1 x ![v]
    rw [neg_smul, inner_neg_left, real_inner_smul_left, hω_apply]

/-- A smooth unit vector field `V` is a unit geodesic vector field when `∇_V V = 0`. -/
@[expose, nolint defsWithUnderscore]
def IsUnitGeodesic (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff (⊤ : ℕ∞) (T% V) ∧ (∀ x, ‖V x‖ = 1) ∧ ∀ x, leviCivitaConnection I M V x (V x) = 0

/-- Unfolding characterization of `IsUnitGeodesic`. -/
theorem isUnitGeodesic_iff (V : Π x : M, TangentSpace I x) :
    IsUnitGeodesic V ↔
      CMDiff (⊤ : ℕ∞) (T% V) ∧ (∀ x, ‖V x‖ = 1) ∧
        ∀ x, leviCivitaConnection I M V x (V x) = 0 :=
  Iff.rfl

theorem IsUnitGeodesic.contMDiff_field {V : Π x : M, TangentSpace I x} (h : IsUnitGeodesic V) :
    CMDiff (⊤ : ℕ∞) (T% V) :=
  h.1

theorem IsUnitGeodesic.norm_eq_one {V : Π x : M, TangentSpace I x} (h : IsUnitGeodesic V)
    (x : M) :
    ‖V x‖ = 1 :=
  h.2.1 x

theorem IsUnitGeodesic.covariantDerivative_self_eq_zero {V : Π x : M, TangentSpace I x}
    (h : IsUnitGeodesic V) (x : M) :
    leviCivitaConnection I M V x (V x) = 0 :=
  h.2.2 x

end Predicates

section ConstantLength

variable [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- Differentiating `‖V‖²` along any direction via metric compatibility shows that a smooth
vector field of constant length has `⟪∇_v V, V x⟫ = 0` everywhere. -/
private lemma inner_leviCivitaConnection_eq_zero_of_const_norm
    {V : Π x : M, TangentSpace I x} (hV : CMDiff (⊤ : ℕ∞) (T% V))
    (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) (x : M) (v : TangentSpace I x) :
    inner ℝ (leviCivitaConnection I M V x v) (V x) = 0 := by
  have hconst : (fun y : M ↦ inner ℝ (V y) (V y)) = fun _ ↦ ‖V x‖ ^ 2 := by
    funext y
    rw [real_inner_self_eq_norm_sq, hnorm y x]
  have hVd : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hmet := (isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)).isMetricCompatible
  have hderiv := hmet.mvfderiv_inner_eq (FiberBundle.extend E v) hVd hVd
  dsimp only at hderiv
  rw [FiberBundle.extend_apply_self, hconst, mvfderiv_const, zero_apply,
    real_inner_comm (V x)] at hderiv
  rw [real_inner_comm]
  linarith

/-- If a torqued vector field `(V, f, ω)` has constant length, then both `f` and `ω` vanish
everywhere. -/
theorem eq_zero_of_isTorqued_const_norm {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    ∀ x, f x = 0 ∧ ω.1 x = 0 := by
  intro x
  have hinner (v : TangentSpace I x) :
      f x * inner ℝ v (V x) + ω.1 x ![v] * inner ℝ (V x) (V x) = 0 := by
    have h0 := inner_leviCivitaConnection_eq_zero_of_const_norm h.isTorseForming.contMDiff_field
      hnorm x v
    rw [h.isTorseForming.covariantDerivative_eq, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at h0
    exact h0
  have hVsq : inner ℝ (V x) (V x) ≠ 0 := inner_self_ne_zero.mpr (h.isTorseForming.ne_zero x)
  have hf : f x = 0 := by
    have hV := hinner (V x)
    rw [h.orth x, zero_mul, add_zero] at hV
    exact (mul_eq_zero.mp hV).resolve_right hVsq
  refine ⟨hf, ContinuousAlternatingMap.ext fun u ↦ ?_⟩
  have hu : u = ![u 0] := by
    ext i
    fin_cases i
    rfl
  have h0 := hinner (u 0)
  rw [hf, zero_mul, zero_add] at h0
  rw [hu]
  exact (mul_eq_zero.mp h0).resolve_right hVsq

/-- A proper torqued vector field on a nonempty Riemannian manifold never has constant length. -/
theorem not_forall_norm_eq_of_isProperTorqued [Nonempty M] {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) :
    ¬ ∀ x y, ‖V x‖ = ‖V y‖ := by
  intro hnorm
  obtain ⟨x⟩ := ‹Nonempty M›
  exact h.isProperTorseForming.scalar_ne_zero x
    (eq_zero_of_isTorqued_const_norm h.isTorqued hnorm x).1

/-- A proper torqued vector field on a nonempty Riemannian manifold never has constant norm `c`. -/
theorem not_const_norm_of_isProperTorqued [Nonempty M] {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) :
    ¬ (∃ c : ℝ, ∀ x, ‖V x‖ = c) := by
  rintro ⟨c, hc⟩
  exact not_forall_norm_eq_of_isProperTorqued h fun x y ↦ (hc x).trans (hc y).symm

/-- A torqued vector field whose conformal scalar or generating 1-form is nonzero at some point
never has constant length (requiring neither `[Nonempty M]` nor pointwise nowhere-vanishing). -/
theorem not_const_norm_of_isTorqued_exists_ne_zero {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) (hne : ∃ x : M, f x ≠ 0 ∨ ω.1 x ≠ 0) :
    ¬ (∃ c : ℝ, ∀ x, ‖V x‖ = c) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ := hne
  have h0 := eq_zero_of_isTorqued_const_norm h (fun a b ↦ (hc a).trans (hc b).symm) x
  exact hx.elim (· h0.1) (· h0.2)

/-- Under the open-subset nonvanishing reading of properness (no nonempty open subset on which both
`f` and `ω` vanish identically), a torqued vector field on a nonempty Riemannian manifold never
has constant length. -/
theorem not_const_norm_of_isTorqued_nonvanish_opens [Nonempty M]
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω)
    (hopen : ∀ U : Opens M, (U : Set M).Nonempty → ¬ ((∀ x ∈ U, f x = 0) ∧ ∀ x ∈ U, ω.1 x = 0)) :
    ¬ (∃ c : ℝ, ∀ x, ‖V x‖ = c) := by
  rintro ⟨c, hc⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have h0 := eq_zero_of_isTorqued_const_norm h fun a b ↦ (hc a).trans (hc b).symm
  exact hopen ⊤ ⟨x₀, trivial⟩ ⟨fun x _ ↦ (h0 x).1, fun x _ ↦ (h0 x).2⟩

/-- An anti-torqued vector field of constant length is a unit geodesic vector field. -/
theorem isUnitGeodesic_of_isAntiTorqued_const_norm {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    IsUnitGeodesic V := by
  have hnorm_one (x : M) : ‖V x‖ = 1 := by
    have h0 := inner_leviCivitaConnection_eq_zero_of_const_norm h.contMDiff_field hnorm x (V x)
    rw [h.covariantDerivative_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h0
    have hsq : ‖V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.ne_zero x))
    have hmul : f x * ‖V x‖ ^ 2 * (1 - ‖V x‖ ^ 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h1 | h1
    · rcases mul_eq_zero.mp h1 with hf | hv
      · exact (h.scalar_ne_zero x hf).elim
      · exact (hsq hv).elim
    · have hsq_one : ‖V x‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg (V x)]
  refine ⟨h.contMDiff_field, hnorm_one, fun x ↦ ?_⟩
  rw [h.covariantDerivative_eq, real_inner_self_eq_norm_sq, hnorm_one x, one_pow, one_smul,
    sub_self, smul_zero]

/-- An anti-torqued vector field with constant norm `c` is a unit geodesic vector field. -/
theorem isUnitGeodesic_of_isAntiTorqued_exists_const_norm {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} (h : IsAntiTorqued V f) (hc : ∃ c : ℝ, ∀ x, ‖V x‖ = c) :
    IsUnitGeodesic V :=
  let ⟨_, hcx⟩ := hc
  isUnitGeodesic_of_isAntiTorqued_const_norm h fun x y ↦ (hcx x).trans (hcx y).symm

/-- Any torqued vector field `(V, f, ω)` satisfies `∇_{V x} V = f x • V x` everywhere, so `V` is a
geodesic vector field with potential function `f`. -/
theorem IsTorqued.covariantDerivative_self_eq {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) (x : M) :
    leviCivitaConnection I M V x (V x) = f x • V x := by
  rw [h.isTorseForming.covariantDerivative_eq, h.orth x, zero_smul, add_zero]

/-- A proper torqued vector field satisfies `∇_{V x} V = f x • V x ≠ 0` at every point, so it is a
non-trivial geodesic vector field with potential function `f` and never has `∇_V V = 0`. -/
theorem leviCivitaConnection_self_ne_zero_of_isProperTorqued {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) (x : M) :
    leviCivitaConnection I M V x (V x) ≠ 0 := by
  rw [h.isTorqued.covariantDerivative_self_eq]
  exact smul_ne_zero (h.isProperTorseForming.scalar_ne_zero x)
    (h.isProperTorseForming.isTorseForming.ne_zero x)

/-- On a nonempty Riemannian manifold, no proper torqued vector field is a unit geodesic vector
field. -/
theorem not_isUnitGeodesic_of_isProperTorqued [Nonempty M] {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) :
    ¬ IsUnitGeodesic V := by
  intro hug
  obtain ⟨x⟩ := ‹Nonempty M›
  exact leviCivitaConnection_self_ne_zero_of_isProperTorqued h x
    (hug.covariantDerivative_self_eq_zero x)

/-- For any torse-forming vector field of constant length, the generative vector field is a scalar
multiple of the field itself: `W = (-f / ‖V‖²) • V`. -/
theorem generative_eq_of_isTorseForming_const_norm {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω)
    (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    ∀ x, generative ω x = (-f x / ‖V x‖ ^ 2) • V x := by
  intro x
  symm
  rw [eq_generative_iff]
  intro v
  have h0 := inner_leviCivitaConnection_eq_zero_of_const_norm h.contMDiff_field hnorm x v
  rw [h.covariantDerivative_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h0
  rw [real_inner_comm] at h0
  have hsq : ‖V x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.ne_zero x))
  rw [real_inner_smul_left, div_mul_eq_mul_div, div_eq_iff hsq]
  linarith

/-- For a proper torse-forming vector field of constant length, the generative vector field
satisfies `W = (-f / ‖V‖²) • V`. -/
theorem generative_eq_of_isProperTorseForming_const_norm {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω)
    (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    ∀ x, generative ω x = (-f x / ‖V x‖ ^ 2) • V x :=
  generative_eq_of_isTorseForming_const_norm h.isTorseForming hnorm

/-- For a proper torse-forming vector field of constant length, the vector field is everywhere a
scalar multiple of its generative: `V = (-‖V‖² / f) • W`. -/
theorem field_eq_smul_generative_of_isProperTorseForming_const_norm
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsProperTorseForming V f ω) (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    ∀ x, V x = (-(‖V x‖ ^ 2) / f x) • generative ω x := by
  intro x
  rw [generative_eq_of_isProperTorseForming_const_norm h hnorm x, smul_smul]
  have hf : f x ≠ 0 := h.scalar_ne_zero x
  have hV : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr (h.isTorseForming.ne_zero x)
  have hcoeff : -(‖V x‖ ^ 2) / f x * (-f x / ‖V x‖ ^ 2) = 1 := by
    field_simp
  rw [hcoeff, one_smul]

/-- For any torse-forming vector field of constant length, `V` and its generative are everywhere
linearly dependent. -/
theorem not_linearIndependent_of_isTorseForming_const_norm
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorseForming V f ω) (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    ∀ x, ¬ LinearIndependent ℝ ![V x, generative ω x] := by
  intro x hli
  have hgen := generative_eq_of_isTorseForming_const_norm h hnorm x
  set c : ℝ := -f x / ‖V x‖ ^ 2
  have hsum : (∑ i : Fin 2, ![c, (-1 : ℝ)] i • ![V x, generative ω x] i) = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hgen]
    rw [neg_one_smul, add_neg_eq_zero]
  have hcoeff := (Fintype.linearIndependent_iff.mp hli ![c, -1] hsum) 1
  norm_num at hcoeff

/-- For a proper torse-forming vector field of constant length, `V` and its generative are
everywhere linearly dependent. -/
theorem not_linearIndependent_of_isProperTorseForming_const_norm
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsProperTorseForming V f ω) (hnorm : ∀ x y, ‖V x‖ = ‖V y‖) :
    ∀ x, ¬ LinearIndependent ℝ ![V x, generative ω x] :=
  not_linearIndependent_of_isTorseForming_const_norm h.isTorseForming hnorm

/-- A unit torse-forming vector field satisfies the anti-torqued covariant derivative equation. -/
theorem eq_antiTorqued_of_isTorseForming_norm_eq_one {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) (hnorm : ∀ x, ‖V x‖ = 1) :
    ∀ x (v : TangentSpace I x),
      leviCivitaConnection I M V x v = f x • (v - inner ℝ (V x) v • V x) := by
  intro x v
  have hgen := generative_eq_of_isTorseForming_const_norm h
    (fun a b ↦ (hnorm a).trans (hnorm b).symm) x
  have hω : ω.1 x ![v] = -(f x * inner ℝ (V x) v) := by
    rw [← inner_generative, hgen, hnorm x, one_pow, div_one, real_inner_smul_left, neg_mul]
  rw [h.covariantDerivative_eq, hω, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]

/-- Every unit torse-forming vector field with nowhere-vanishing conformal scalar is
anti-torqued. -/
theorem isAntiTorqued_of_isTorseForming_norm_eq_one {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) (hf : ∀ x, f x ≠ 0)
    (hnorm : ∀ x, ‖V x‖ = 1) :
    IsAntiTorqued V f :=
  ⟨h.contMDiff_field, h.contMDiff_scalar, h.ne_zero, hf,
    eq_antiTorqued_of_isTorseForming_norm_eq_one h hnorm⟩

/-- Every unit proper torse-forming vector field is anti-torqued. -/
theorem isAntiTorqued_of_isProperTorseForming_norm_eq_one {V : Π x : M, TangentSpace I x}
    {f : M → ℝ} {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω)
    (hnorm : ∀ x, ‖V x‖ = 1) :
    IsAntiTorqued V f :=
  isAntiTorqued_of_isTorseForming_norm_eq_one h.isTorseForming h.scalar_ne_zero hnorm

end ConstantLength

section OpenRestriction

/-- Restrict a tangent vector field from `M` to an open submanifold `U` via the canonical
tangent-space identification. -/
@[nolint defsWithUnderscore]
def restrictVectorField (U : Opens M) (V : Π x : M, TangentSpace I x) (x : U) :
    TangentSpace I x :=
  (tangentSpaceOpenEquiv (I := I) x).symm (V x.1)

/-- Evaluating the restriction of `V` to `U` applies the inverse tangent-space equivalence. -/
@[simp]
theorem restrictVectorField_apply (U : Opens M) (V : Π x : M, TangentSpace I x) (x : U) :
    restrictVectorField U V x = (tangentSpaceOpenEquiv (I := I) x).symm (V x.1) := by
  rw [restrictVectorField]

/-- Applying the tangent-space identification to `restrictVectorField U V x` recovers `V x.1`. -/
theorem tangentSpaceOpenEquiv_restrictVectorField (U : Opens M) (V : Π x : M, TangentSpace I x)
    (x : U) :
    tangentSpaceOpenEquiv (I := I) x (restrictVectorField U V x) = V x.1 := by
  rw [restrictVectorField_apply, ContinuousLinearEquiv.apply_symm_apply]

private lemma isLocalRiemannianIsometry_subtype_val
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    IsLocalRiemannianIsometry I I (Subtype.val : U → M) where
  contMDiff := contMDiff_subtype_val
  isInvertible_mfderiv x :=
    ⟨tangentSpaceOpenEquiv (I := I) x, (mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact (inner_tangentSpace_open U x v w).symm

private lemma restrictVectorField_eq_mpullback
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M)
    (V : Π x : M, TangentSpace I x) :
    restrictVectorField U V = VectorField.mpullback I I (Subtype.val : U → M) V := by
  funext x
  symm
  rw [(isLocalRiemannianIsometry_subtype_val U).mpullback_apply_eq_iff V]
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_restrictVectorField]

/-- Restricting a vector field that is smooth on `U` yields a smooth vector field on `U`. -/
theorem contMDiff_restrictVectorField_of_contMDiffOn [IsManifold I (⊤ : ℕ∞) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [CompleteSpace E] (U : Opens M)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff[(U : Set M)] (⊤ : ℕ∞) (T% V)) :
    CMDiff (⊤ : ℕ∞) (T% (restrictVectorField U V)) := by
  rw [restrictVectorField_eq_mpullback]
  intro x
  have hiso := isLocalRiemannianIsometry_subtype_val (I := I) U
  have h := ContMDiffWithinAt.mpullback_vectorField_preimage (I := I) (I' := I)
    (hV x.1 x.2) (contMDiff_subtype_val (n := (⊤ : ℕ∞))).contMDiffAt
    (hiso.isInvertible_mfderiv x) le_rfl
  have hpre : (Subtype.val : U → M) ⁻¹' (U : Set M) = Set.univ :=
    Set.ext fun y ↦ iff_true_intro y.2
  rwa [hpre, contMDiffWithinAt_univ] at h

/-- Restricting a smooth vector field to an open submanifold preserves smoothness. -/
theorem contMDiff_restrictVectorField [IsManifold I (⊤ : ℕ∞) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [CompleteSpace E] (U : Opens M)
    {V : Π x : M, TangentSpace I x} (hV : CMDiff (⊤ : ℕ∞) (T% V)) :
    CMDiff (⊤ : ℕ∞) (T% (restrictVectorField U V)) :=
  contMDiff_restrictVectorField_of_contMDiffOn U hV.contMDiffOn

/-- Restrict a smooth 1-form from `M` to an open submanifold `U` by smooth pullback along the
inclusion. -/
@[nolint defsWithUnderscore]
def restrictOneForm [IsManifold I 1 M] (U : Opens M) (ω : SmoothForm I M ℝ 1) :
    SmoothForm I U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val ω

/-- Evaluating the restricted 1-form applies `ω` to the ambient image of the tangent vector. -/
@[simp]
theorem restrictOneForm_apply [IsManifold I 1 M] (U : Opens M) (ω : SmoothForm I M ℝ 1) (x : U)
    (v : TangentSpace I x) :
    (restrictOneForm U ω).1 x ![v] = ω.1 x.1 ![tangentSpaceOpenEquiv (I := I) x v] := by
  have hv : (fun i : Fin 1 ↦ mfderiv I I (Subtype.val : U → M) x (![v] i)) =
      ![tangentSpaceOpenEquiv (I := I) x v] := by
    ext i
    fin_cases i
    dsimp
    rw [mfderiv_subtype_val]
    rfl
  rw [restrictOneForm, SmoothForm.mpullback_apply, hv]

/-- The restriction of a 1-form to `U` vanishes at `x` if and only if the ambient 1-form vanishes
at `x.1`. -/
@[simp]
theorem restrictOneForm_eq_zero_iff [IsManifold I 1 M] (U : Opens M) (ω : SmoothForm I M ℝ 1)
    (x : U) :
    (restrictOneForm U ω).1 x = 0 ↔ ω.1 x.1 = 0 := by
  refine ⟨fun h ↦ ContinuousAlternatingMap.ext fun w ↦ ?_,
    fun h ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  · have hw : w = ![w 0] := by
      ext i
      fin_cases i
      rfl
    have h0 := congrFun (congrArg DFunLike.coe h)
      ![(tangentSpaceOpenEquiv (I := I) x).symm (w 0)]
    rw [restrictOneForm_apply, ContinuousLinearEquiv.apply_symm_apply] at h0
    rw [hw]
    exact h0
  · have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [hv, restrictOneForm_apply, h]
    rfl

variable [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The generative vector field of a restricted 1-form is the restriction of its generative vector
field. -/
theorem generative_restrictOneForm (U : Opens M) (ω : SmoothForm I M ℝ 1) (x : U) :
    generative (restrictOneForm U ω) x =
      (tangentSpaceOpenEquiv (I := I) x).symm (generative ω x.1) := by
  symm
  rw [eq_generative_iff]
  intro v
  rw [inner_tangentSpace_open, ContinuousLinearEquiv.apply_symm_apply]
  change inner ℝ (generative ω x.1) (tangentSpaceOpenEquiv (I := I) x v) =
    (restrictOneForm U ω).1 x ![v]
  exact (inner_generative ω x.1 _).trans (restrictOneForm_apply U ω x v).symm

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- The Levi-Civita connection of an open submanifold `U` agrees with the ambient Levi-Civita
connection under the canonical tangent-space identification. -/
theorem leviCivitaConnection_restrictOpen (U : Opens M) {V : Π x : M, TangentSpace I x}
    {x : U} (hV : MDiffAt (T% V) x.1) (v : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x
        (leviCivitaConnection I U (restrictVectorField U V) x v) =
      leviCivitaConnection I M V x.1 (tangentSpaceOpenEquiv (I := I) x v) := by
  have hiso := isLocalRiemannianIsometry_subtype_val (I := I) U
  have hnat := hiso.mfderiv_leviCivitaConnection_mpullback hV v
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, ← restrictVectorField_eq_mpullback]
    at hnat
  exact hnat

/-- A torse-forming vector field restricts to a torse-forming vector field on any open
submanifold. -/
theorem IsTorseForming.restrictOpen {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) (U : Opens M) :
    IsTorseForming (restrictVectorField U V) (f ∘ Subtype.val) (restrictOneForm U ω) := by
  refine ⟨contMDiff_restrictVectorField U h.contMDiff_field,
    h.contMDiff_scalar.comp contMDiff_subtype_val,
    fun x ↦ (tangentSpaceOpenEquiv (I := I) x).symm.map_ne_zero_iff.mpr (h.ne_zero x.1),
    fun x v ↦ ?_⟩
  apply (tangentSpaceOpenEquiv (I := I) x).injective
  have hVd : MDiffAt (T% V) x.1 := (h.contMDiff_field x.1).mdifferentiableAt (by simp)
  rw [leviCivitaConnection_restrictOpen U hVd v, map_add, map_smul, map_smul,
    Function.comp_apply, restrictOneForm_apply, tangentSpaceOpenEquiv_restrictVectorField]
  exact h.covariantDerivative_eq x.1 (tangentSpaceOpenEquiv (I := I) x v)

/-- A proper torse-forming vector field restricts to a proper torse-forming vector field on any
open submanifold. -/
theorem IsProperTorseForming.restrictOpen {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorseForming V f ω) (U : Opens M) :
    IsProperTorseForming (restrictVectorField U V) (f ∘ Subtype.val) (restrictOneForm U ω) :=
  ⟨h.isTorseForming.restrictOpen U, fun x ↦ h.scalar_ne_zero x.1,
    fun x ↦ (restrictOneForm_eq_zero_iff U ω x).not.mpr (h.form_ne_zero x.1)⟩

/-- A torqued vector field restricts to a torqued vector field on any open submanifold. -/
theorem IsTorqued.restrictOpen {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) (U : Opens M) :
    IsTorqued (restrictVectorField U V) (f ∘ Subtype.val) (restrictOneForm U ω) := by
  refine ⟨h.isTorseForming.restrictOpen U, fun x ↦ ?_⟩
  rw [restrictOneForm_apply, tangentSpaceOpenEquiv_restrictVectorField]
  exact h.orth x.1

/-- A proper torqued vector field restricts to a proper torqued vector field on any open
submanifold. -/
theorem IsProperTorqued.restrictOpen {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsProperTorqued V f ω) (U : Opens M) :
    IsProperTorqued (restrictVectorField U V) (f ∘ Subtype.val) (restrictOneForm U ω) :=
  ⟨h.isProperTorseForming.restrictOpen U, (h.isTorqued.restrictOpen U).2⟩

/-- An anti-torqued vector field restricts to an anti-torqued vector field on any open
submanifold. -/
theorem IsAntiTorqued.restrictOpen {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (U : Opens M) :
    IsAntiTorqued (restrictVectorField U V) (f ∘ Subtype.val) := by
  refine ⟨contMDiff_restrictVectorField U h.contMDiff_field,
    h.contMDiff_scalar.comp contMDiff_subtype_val,
    fun x ↦ (tangentSpaceOpenEquiv (I := I) x).symm.map_ne_zero_iff.mpr (h.ne_zero x.1),
    fun x ↦ h.scalar_ne_zero x.1, fun x v ↦ ?_⟩
  apply (tangentSpaceOpenEquiv (I := I) x).injective
  have hVd : MDiffAt (T% V) x.1 := (h.contMDiff_field x.1).mdifferentiableAt (by simp)
  rw [leviCivitaConnection_restrictOpen U hVd v, map_smul, map_sub, map_smul,
    Function.comp_apply, inner_tangentSpace_open, tangentSpaceOpenEquiv_restrictVectorField]
  exact h.covariantDerivative_eq x.1 (tangentSpaceOpenEquiv (I := I) x v)

end OpenRestriction

end Papers.arxiv_2504_13514
