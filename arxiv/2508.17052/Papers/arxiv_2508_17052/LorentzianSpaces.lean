module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Kharitonov, Argam Ohanyan,
   "Topological cones and positively polarizable hyperbolic norms", arXiv:2508.17052,
   https://arxiv.org/abs/2508.17052v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
/-!
# Lorentzian Vector Spaces, Wick Rotations, Causal Cones, and Lorentz–Hilbert Spaces
This module develops the dimension-free theory of Lorentzian symmetric bilinear forms, Lorentz
orthogonal decompositions, positive-definite Wick-rotation inner products and norms, causal sets
and future/past cones, the reverse Cauchy–Schwarz inequality with its strict collinearity equality
characterization, causal self-duality, Lorentz–Hilbert spaces, Krein-space orthogonal splittings,
and sequential forward/backward order completeness on arbitrary real vector spaces.
## Main declarations
* `BilinForm.IsLorentzian`: symmetric bilinear forms admitting a direct-sum
  decomposition `V = V₁ ⊕ V₂` into a one-dimensional positive-definite line `V₁` and a
  negative-definite complement `V₂`, with `IsLorentzian.exists_unit_timelike`,
  `IsLorentzian.isCompl_span_orthogonal`, `IsLorentzian.pos_on_span`,
  `IsLorentzian.neg_on_orthogonal`, and `IsLorentzian.nondegenerate`.
* `BilinForm.timeCoord`, `BilinForm.spaceProj`,
  `BilinForm.wickBilin`, `BilinForm.wickInnerCore`,
  `BilinForm.wickNorm`, `BilinForm.wickUniformSpace`,
  `BilinForm.wickTopology`, `BilinForm.wickNormedAddCommGroup`: Lorentz
  coordinates and positive-definite Wick-rotation inner product, norm, uniformity, and topology.
* `BilinForm.causalSet`, `BilinForm.causalNorm`,
  `BilinForm.causalFuture`, `BilinForm.causalPast`,
  `BilinForm.causalFutureCone`: causal vectors, causal length, future/past cones,
  reverse Cauchy–Schwarz (`causalNorm_mul_le_of_mem_causalFuture`) with strict collinearity
  equality characterization (`apply_eq_causalNorm_mul_iff_of_mem_causalFuture`), proper-future
  characterization of Lorentzianity (`isLorentzian_iff_exists_proper_causalFuture`), and causal
  self-duality (`isCausalSelfDual_causalFuture`).
* `BilinForm.IsLorentzHilbert`, `BilinForm.lorentzReflection`,
  `BilinForm.minkowskiProd`, `IsSeqForwardComplete`, `IsSeqBackwardComplete`:
  Lorentz–Hilbert spaces, Householder Lorentz reflections, decomposition independence of the Wick
  uniformity, Krein-space splitting, infinite-dimensional Minkowski–Hilbert models, and sequential
  forward/backward completeness.
## Source correspondence
Anchored to Ethan Kharitonov and Argam Ohanyan, *"Topological cones and positively polarizable
hyperbolic norms"* (`arXiv:2508.17052v2`), Sections 3.2 and 3.3:
* `\label{Definition: Lorentzianinnerproducts}` (`Hypnorm.tex:708-710`) and `Hypnorm.tex:712`
  nondegeneracy: `BilinForm.IsLorentzian`, `BilinForm.IsLorentzian.nontrivial`,
  `BilinForm.IsLorentzian.nondegenerate`.
* `\label{Prop: lorentz decomposition}` (`Hypnorm.tex:714-727`):
  `BilinForm.IsLorentzian.exists_unit_timelike`, `BilinForm.IsLorentzian.isCompl_span_orthogonal`,
  `BilinForm.IsLorentzian.pos_on_span`, `BilinForm.IsLorentzian.neg_on_orthogonal`.
* `Hypnorm.tex:729-745`: `BilinForm.timeCoord`, `BilinForm.spaceProj`, `BilinForm.wickBilin`,
  `BilinForm.wickInnerCore`, `BilinForm.wickNorm`.
* `Hypnorm.tex:748-794` and `\label{Lemma: alpha positive on future}`: `BilinForm.causalSet`,
  `BilinForm.causalNorm`, `BilinForm.causalFuture`, `BilinForm.causalPast`,
  `BilinForm.wickNorm_spaceProj_le_timeCoord`, `BilinForm.causalFuture_smul`,
  `BilinForm.causalNorm_mul_le_of_mem_causalFuture`.
* `\label{Prop: Future cones in Lorentzian vector spaces and their spans}`
  (`Hypnorm.tex:796-831`), `Hypnorm.tex:833-835`, and `\label{Theorem: proper implies Lorentz}`
  (`Hypnorm.tex:843-851`): `BilinForm.causalFutureCone`,
  `BilinForm.apply_eq_causalNorm_mul_iff_of_mem_causalFuture`,
  `BilinForm.causalFuture_sub_causalFuture`,
  `BilinForm.isLorentzian_iff_exists_proper_causalFuture`.
* `Hypnorm.tex:901-927`: `BilinForm.causalDual`, `BilinForm.IsCausalSelfDual`,
  `BilinForm.isCausalSelfDual_causalFuture`.
* `\label{Def: Lorentz Hilbert}` (`Hypnorm.tex:933-935`), `Hypnorm.tex:937-952`, and
  `Hypnorm.tex:1028-1031`: `BilinForm.IsLorentzHilbert`, `BilinForm.lorentzReflection`,
  `BilinForm.wickUniformSpace_eq`, `BilinForm.isLorentzHilbert_iff_forall`,
  `BilinForm.completeSpace_wickUniformSpace_iff_orthogonal`,
  `BilinForm.IsLorentzHilbert.exists_krein_decomposition`,
  `IsSeqForwardComplete`, `IsSeqBackwardComplete`.
## Formalization Notes
None.
-/

@[expose] public section
open scoped Pointwise Topology Uniformity
open LinearMap (BilinForm)

namespace Papers.arxiv_2508_17052

namespace BilinForm
open LinearMap.BilinForm

section Lorentzian
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A real bilinear form `B` on `V` is *Lorentzian* if it is symmetric and `V` decomposes as a
direct sum `V₁ ⊕ V₂` where `V₁` is spanned by a nonzero vector, `B` is strictly positive on
nonzero vectors of `V₁`, and `B` is strictly negative on nonzero vectors of `V₂`. -/
def IsLorentzian (B : BilinForm ℝ V) : Prop :=
  B.IsSymm ∧ ∃ V₁ V₂ : Submodule ℝ V, IsCompl V₁ V₂ ∧
    (∃ e : V, e ≠ 0 ∧ V₁ = ℝ ∙ e) ∧
    (∀ x ∈ V₁, x ≠ 0 → 0 < B x x) ∧
    (∀ y ∈ V₂, y ≠ 0 → B y y < 0)
theorem isLorentzian_def (B : BilinForm ℝ V) :
    (IsLorentzian B) =
      (B.IsSymm ∧ ∃ V₁ V₂ : Submodule ℝ V, IsCompl V₁ V₂ ∧
        (∃ e : V, e ≠ 0 ∧ V₁ = ℝ ∙ e) ∧
        (∀ x ∈ V₁, x ≠ 0 → 0 < B x x) ∧
        (∀ y ∈ V₂, y ≠ 0 → B y y < 0)) := rfl
@[simp, grind =]
theorem isLorentzian_iff {B : BilinForm ℝ V} :
    (IsLorentzian B) ↔
      B.IsSymm ∧ ∃ V₁ V₂ : Submodule ℝ V, IsCompl V₁ V₂ ∧
        (∃ e : V, e ≠ 0 ∧ V₁ = ℝ ∙ e) ∧
        (∀ x ∈ V₁, x ≠ 0 → 0 < B x x) ∧
        (∀ y ∈ V₂, y ≠ 0 → B y y < 0) := Iff.rfl
/-- Every Lorentzian bilinear form is symmetric. -/
theorem IsLorentzian.isSymm {B : BilinForm ℝ V} (hL : (IsLorentzian B)) : B.IsSymm := hL.1
/-- Every Lorentzian vector space is nontrivial (dimension at least one). -/
theorem IsLorentzian.nontrivial {B : BilinForm ℝ V} (hL : IsLorentzian B) : Nontrivial V := by
  obtain ⟨_, _, _, _, ⟨e, he, _⟩, _, _⟩ := hL; exact ⟨⟨e, 0, he⟩⟩

/-- For a symmetric bilinear form `B`, `w` lies in `(ℝ ∙ t)⊥` iff `B w t = 0`. -/
theorem mem_orthogonal_span_singleton_iff {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t w : V} :
    w ∈ B.orthogonal (ℝ ∙ t) ↔ B w t = 0 := by
  rw [mem_orthogonal_iff]
  refine ⟨fun h ↦ hSymm.eq w t ▸ h t (Submodule.mem_span_singleton_self t), fun h n hn ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
  rw [smul_left, hSymm.eq t w, h, mul_zero]

/-- Every Lorentzian vector space contains a unit timelike vector `t` satisfying `B t t = 1`. -/
theorem IsLorentzian.exists_unit_timelike {B : BilinForm ℝ V} (hL : (IsLorentzian B)) :
    ∃ t : V, B t t = 1 := by
  obtain ⟨_, _, _, _, ⟨e, he, rfl⟩, hpos, _⟩ := hL
  have he_pos : 0 < B e e := hpos e (Submodule.mem_span_singleton_self e) he
  refine ⟨(√(B e e))⁻¹ • e, ?_⟩
  rw [smul_left, smul_right, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt he_pos.le,
    inv_mul_cancel₀ he_pos.ne']

/-- On any Lorentzian vector space, every timelike vector `t` (`0 < B t t`) induces a Lorentz
direct-sum decomposition `V = (ℝ ∙ t) ⊕ (ℝ ∙ t)⊥` in which `B` is positive definite on `ℝ ∙ t`
and negative definite on `(ℝ ∙ t)⊥`. -/
theorem IsLorentzian.lorentz_decomposition {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    IsCompl (ℝ ∙ t) (B.orthogonal (ℝ ∙ t)) ∧
      (∀ x ∈ (ℝ ∙ t : Submodule ℝ V), x ≠ 0 → 0 < B x x) ∧
      (∀ w ∈ B.orthogonal (ℝ ∙ t), w ≠ 0 → B w w < 0) := by
  refine ⟨B.isCompl_span_singleton_orthogonal ht.ne', ?_, ?_⟩
  · intro x hx hx_ne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hc : c ≠ 0 := fun hc0 ↦ hx_ne (by simp [hc0])
    rw [smul_left, smul_right, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hc) ht
  · obtain ⟨hSymm, _, V₂, hCompl, ⟨e, _, rfl⟩, _, hneg⟩ := hL
    have hsup : (ℝ ∙ e) ⊔ V₂ = ⊤ := hCompl.sup_eq_top
    intro w hw hw_ne
    rw [mem_orthogonal_span_singleton_iff hSymm] at hw
    by_contra h_not_neg
    push Not at h_not_neg
    obtain ⟨u₁, hu₁, t₂, ht₂, ht_eq⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : t ∈ _)
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨v₁, hv₁, w₂, hw₂, hw_eq⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : w ∈ _)
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
    have hc₁ : c₁ ≠ 0 := fun hc₁0 ↦ by
      have ht_in : t ∈ V₂ := by rw [← ht_eq, hc₁0, zero_smul, zero_add]; exact ht₂
      have ht_ne : t ≠ 0 := fun ht0 ↦ by simp [ht0] at ht
      linarith [hneg t ht_in ht_ne]
    let z : V := c₂ • t - c₁ • w
    have hz_mem : z ∈ V₂ := by
      have hz_eq : z = c₂ • t₂ - c₁ • w₂ := by
        dsimp [z]
        rw [← ht_eq, ← hw_eq, smul_add, smul_add, smul_smul, smul_smul, mul_comm c₂ c₁]
        abel
      rw [hz_eq]
      exact V₂.sub_mem (V₂.smul_mem c₂ ht₂) (V₂.smul_mem c₁ hw₂)
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      have hrel : c₂ • t = c₁ • w := sub_eq_zero.mp hz0
      have hBt : B (c₂ • t) t = B (c₁ • w) t := congrArg (fun x ↦ B x t) hrel
      rw [smul_left, smul_left, hw, mul_zero] at hBt
      have hc₂ : c₂ = 0 := (mul_eq_zero.mp hBt).resolve_right ht.ne'
      rw [hc₂, zero_smul] at hrel
      exact hw_ne ((smul_eq_zero.mp hrel.symm).resolve_left hc₁)
    have htw : B t w = 0 := hSymm.eq w t ▸ hw
    have hexp : B z z = c₂ ^ 2 * B t t + c₁ ^ 2 * B w w := by
      dsimp [z]; simp only [sub_left, sub_right, smul_left, smul_right, hw, htw]; ring
    have hz_nonneg : 0 ≤ B z z := by rw [hexp]; positivity
    linarith [hneg z hz_mem hz_ne]

/-- For any timelike vector `t` (`0 < B t t`) in a Lorentzian space, `ℝ ∙ t` and `B.orthogonal
(ℝ ∙ t)` are complementary submodules. -/
theorem IsLorentzian.isCompl_span_orthogonal {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) : IsCompl (ℝ ∙ t) (B.orthogonal (ℝ ∙ t)) :=
  (hL.lorentz_decomposition ht).1

/-- For any timelike vector `t` (`0 < B t t`) in a Lorentzian space, `B` is strictly positive on
nonzero vectors of `ℝ ∙ t`. -/
theorem IsLorentzian.pos_on_span {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) : ∀ x ∈ (ℝ ∙ t : Submodule ℝ V), x ≠ 0 → 0 < B x x :=
  (hL.lorentz_decomposition ht).2.1

/-- For any timelike vector `t` (`0 < B t t`) in a Lorentzian space, `B` is strictly negative on
nonzero vectors of `B.orthogonal (ℝ ∙ t)`. -/
theorem IsLorentzian.neg_on_orthogonal {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) : ∀ w ∈ B.orthogonal (ℝ ∙ t), w ≠ 0 → B w w < 0 :=
  (hL.lorentz_decomposition ht).2.2

/-- On `B.orthogonal (ℝ ∙ t)` for a timelike vector `t`, `B` is nonpositive. -/
theorem IsLorentzian.nonpos_on_orthogonal {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) {w : V} (hw : w ∈ B.orthogonal (ℝ ∙ t)) : B w w ≤ 0 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · exact (hL.neg_on_orthogonal ht w hw hw0).le

/-- On `B.orthogonal (ℝ ∙ t)` for a timelike vector `t`, `B w w = 0` iff `w = 0`. -/
theorem IsLorentzian.orthogonal_self_eq_zero_iff {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) {w : V} (hw : w ∈ B.orthogonal (ℝ ∙ t)) :
    B w w = 0 ↔ w = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (hL.neg_on_orthogonal ht w hw hne).ne h0,
    by rintro rfl; simp⟩

/-- Every Lorentzian bilinear form is nondegenerate (without assuming finite dimensionality). -/
theorem IsLorentzian.nondegenerate {B : BilinForm ℝ V} (hL : (IsLorentzian B)) :
    B.Nondegenerate := by
  obtain ⟨t, ht⟩ := hL.exists_unit_timelike
  have ht_pos : 0 < B t t := by linarith
  have hleft : B.SeparatingLeft := fun x hx ↦
    (hL.orthogonal_self_eq_zero_iff ht_pos
      ((mem_orthogonal_span_singleton_iff hL.isSymm).mpr (hx t))).mp (hx x)
  exact ⟨hleft, fun x hx ↦ hleft x fun y ↦ hL.isSymm.eq x y ▸ hx y⟩

/-! ### Wick rotation inner product, norm, uniformity, and topology -/

/-- The time coordinate `α_v = B v t` of `v` along `t`. -/
def timeCoord (B : BilinForm ℝ V) (t v : V) : ℝ := B v t

theorem timeCoord_def (B : BilinForm ℝ V) (t v : V) : (timeCoord B) t v = B v t := rfl
/-- The time coordinate `v ↦ B v t` as a linear functional `V →ₗ[ℝ] ℝ`. -/
def timeCoordLinear (B : BilinForm ℝ V) (t : V) : V →ₗ[ℝ] ℝ := B.flip t
@[simp, grind =] theorem timeCoordLinear_apply (B : BilinForm ℝ V) (t v : V) :
    (timeCoordLinear B) t v = (timeCoord B) t v := rfl
@[simp] theorem timeCoord_zero (B : BilinForm ℝ V) (t : V) : (timeCoord B) t 0 = 0 := by
  simp [timeCoord]
theorem timeCoord_add (B : BilinForm ℝ V) (t u v : V) :
    (timeCoord B) t (u + v) = (timeCoord B) t u + (timeCoord B) t v := by simp [timeCoord]
@[simp] theorem timeCoord_neg (B : BilinForm ℝ V) (t v : V) :
    (timeCoord B) t (-v) = -(timeCoord B) t v := by simp [timeCoord]
theorem timeCoord_sub (B : BilinForm ℝ V) (t u v : V) :
    (timeCoord B) t (u - v) = (timeCoord B) t u - (timeCoord B) t v := by simp [timeCoord]
@[simp] theorem timeCoord_smul (B : BilinForm ℝ V) (t : V) (c : ℝ) (v : V) :
    (timeCoord B) t (c • v) = c * (timeCoord B) t v := by simp [timeCoord]
@[simp] theorem timeCoord_neg_left (B : BilinForm ℝ V) (t v : V) :
    (timeCoord B) (-t) v = -(timeCoord B) t v := by simp [timeCoord]

/-- The spatial projection `w_v = v - B v t • t` onto `(ℝ ∙ t)⊥` when `B t t = 1`. -/
def spaceProj (B : BilinForm ℝ V) (t v : V) : V := v - B v t • t

theorem spaceProj_def (B : BilinForm ℝ V) (t v : V) : (spaceProj B) t v = v - B v t • t := rfl
/-- The spatial projection `v ↦ v - B v t • t` as a linear map `V →ₗ[ℝ] V`. -/
def spaceProjLinear (B : BilinForm ℝ V) (t : V) : V →ₗ[ℝ] V :=
  LinearMap.id - ((timeCoordLinear B) t).smulRight t
@[simp, grind =] theorem spaceProjLinear_apply (B : BilinForm ℝ V) (t v : V) :
    (spaceProjLinear B) t v = (spaceProj B) t v := rfl
@[simp] theorem spaceProj_zero (B : BilinForm ℝ V) (t : V) : (spaceProj B) t 0 = 0 := by
  simp [spaceProj]
theorem spaceProj_add (B : BilinForm ℝ V) (t u v : V) :
    (spaceProj B) t (u + v) = (spaceProj B) t u + (spaceProj B) t v :=
      map_add ((spaceProjLinear B) t) u v
@[simp] theorem spaceProj_neg (B : BilinForm ℝ V) (t v : V) :
    (spaceProj B) t (-v) = -(spaceProj B) t v := map_neg ((spaceProjLinear B) t) v
theorem spaceProj_sub (B : BilinForm ℝ V) (t u v : V) :
    (spaceProj B) t (u - v) = (spaceProj B) t u - (spaceProj B) t v :=
      map_sub ((spaceProjLinear B) t) u v
@[simp] theorem spaceProj_smul (B : BilinForm ℝ V) (t : V) (c : ℝ) (v : V) :
    (spaceProj B) t (c • v) = c • (spaceProj B) t v := map_smul ((spaceProjLinear B) t) c v
@[simp] theorem spaceProj_neg_left (B : BilinForm ℝ V) (t v : V) :
    (spaceProj B) (-t) v = (spaceProj B) t v := by simp [spaceProj]

/-- Decomposition identity `α_v • t + w_v = v`. -/
@[simp] theorem timeCoord_add_spaceProj (B : BilinForm ℝ V) (t v : V) :
    (timeCoord B) t v • t + (spaceProj B) t v = v := add_sub_cancel _ _
theorem timeCoord_self {B : BilinForm ℝ V} {t : V} (ht : B t t = 1) : (timeCoord B) t t = 1 := ht
theorem spaceProj_self {B : BilinForm ℝ V} {t : V} (ht : B t t = 1) : (spaceProj B) t t = 0 := by
  rw [spaceProj_def, ht, one_smul, sub_self]
theorem timeCoord_spaceProj {B : BilinForm ℝ V} {t : V} (ht : B t t = 1) (v : V) :
    (timeCoord B) t ((spaceProj B) t v) = 0 := by
  rw [spaceProj_def, timeCoord_def, sub_left, smul_left, ht, mul_one, sub_self]
theorem spaceProj_mem_orthogonal {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t : V}
    (ht : B t t = 1) (v : V) : (spaceProj B) t v ∈ B.orthogonal (ℝ ∙ t) :=
  (mem_orthogonal_span_singleton_iff hSymm).mpr ((timeCoord_spaceProj (B := B)) ht v)
theorem timeCoord_eq_zero_of_mem_orthogonal {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t v : V}
    (hv : v ∈ B.orthogonal (ℝ ∙ t)) : (timeCoord B) t v = 0 :=
  (mem_orthogonal_span_singleton_iff hSymm).mp hv
theorem spaceProj_eq_self_of_mem_orthogonal {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t v : V}
    (hv : v ∈ B.orthogonal (ℝ ∙ t)) : (spaceProj B) t v = v := by
  rw [spaceProj_def, (mem_orthogonal_span_singleton_iff hSymm).mp hv, zero_smul, sub_zero]
theorem spaceProj_idem {B : BilinForm ℝ V} {t : V} (ht : B t t = 1) (v : V) :
    (spaceProj B) t ((spaceProj B) t v) = (spaceProj B) t v := by
  rw [spaceProj_def, ← timeCoord_def, (timeCoord_spaceProj (B := B)) ht, zero_smul, sub_zero]

/-- Orthogonal expansion `B v u = α_v * α_u + B w_v w_u` for a unit timelike vector `t`. -/
theorem bilin_eq_timeCoord_add_spaceProj {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t : V}
    (ht : B t t = 1) (v u : V) :
    B v u = (timeCoord B) t v * (timeCoord B) t u + B ((spaceProj B) t v) ((spaceProj B) t u) := by
  have hwv : B ((spaceProj B) t v) t = 0 := (timeCoord_spaceProj (B := B)) ht v
  have htwu : B t ((spaceProj B) t u) = 0 :=
    hSymm.eq ((spaceProj B) t u) t ▸ (timeCoord_spaceProj (B := B)) ht u
  conv_lhs => rw [← (timeCoord_add_spaceProj B) t v, ← (timeCoord_add_spaceProj B) t u]
  simp only [add_left, add_right, smul_left, smul_right, ht, hwv, htwu, mul_one, mul_zero,
    add_zero, zero_add]
  ring

/-- The Wick-rotation bilinear form `(v, u)_t = α_v α_u - B w_v w_u` associated to `t`. -/
def wickBilin (B : BilinForm ℝ V) (t : V) : BilinForm ℝ V :=
  (LinearMap.mul ℝ ℝ).compl₁₂ ((timeCoordLinear B) t) ((timeCoordLinear B) t) -
    B.comp ((spaceProjLinear B) t) ((spaceProjLinear B) t)
theorem wickBilin_def (B : BilinForm ℝ V) (t : V) :
    (wickBilin B) t =
      (LinearMap.mul ℝ ℝ).compl₁₂ ((timeCoordLinear B) t) ((timeCoordLinear B) t) -
        B.comp ((spaceProjLinear B) t) ((spaceProjLinear B) t) := rfl
theorem wickBilin_apply (B : BilinForm ℝ V) (t v u : V) :
    (wickBilin B) t v u =
      (timeCoord B) t v * (timeCoord B) t u - B ((spaceProj B) t v) ((spaceProj B) t u) := rfl
/-- Explicit formula `(v, u)_t = 2 B(v, t) B(u, t) - B(v, u)` when `B` is symmetric and
`B t t = 1`. -/
theorem wickBilin_eq_two_mul_sub {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t : V}
    (ht : B t t = 1) (v u : V) :
    (wickBilin B) t v u = 2 * B v t * B u t - B v u := by
  rw [wickBilin_apply, (bilin_eq_timeCoord_add_spaceProj (B := B)) hSymm ht v u, timeCoord_def,
    timeCoord_def]
  ring
@[simp]
theorem wickBilin_neg_left (B : BilinForm ℝ V) (t : V) : (wickBilin B) (-t) = (wickBilin B) t := by
  ext v u; simp [wickBilin_apply]

/-- When `B` is symmetric, the Wick-rotation bilinear form `B.wickBilin t` is symmetric. -/
theorem isSymm_wickBilin {B : BilinForm ℝ V} (hSymm : B.IsSymm) (t : V) :
    ((wickBilin B) t).IsSymm :=
  ⟨fun v u ↦ by rw [wickBilin_apply, wickBilin_apply, mul_comm, hSymm.eq ((spaceProj B) t v)]⟩
theorem wickBilin_self_nonneg {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v : V) : 0 ≤ (wickBilin B) t v v := by
  rw [wickBilin_apply]
  have hw := hL.nonpos_on_orthogonal (by linarith) ((spaceProj_mem_orthogonal (B :=
    B)) hL.isSymm ht v)
  nlinarith [sq_nonneg ((timeCoord B) t v)]
theorem wickBilin_self_eq_zero_iff {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v : V) : (wickBilin B) t v v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp⟩
  rw [wickBilin_apply] at h0
  have ht_pos : 0 < B t t := by linarith
  have hw_orth := (spaceProj_mem_orthogonal (B := B)) hL.isSymm ht v
  have hw_nonpos := hL.nonpos_on_orthogonal ht_pos hw_orth
  have htime : (timeCoord B) t v = 0 :=
    mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg ((timeCoord B) t v)])
  have hspace : (spaceProj B) t v = 0 :=
    (hL.orthogonal_self_eq_zero_iff ht_pos hw_orth).mp (by nlinarith)
  rw [← (timeCoord_add_spaceProj B) t v, htime, hspace, zero_smul, add_zero]

/-- Positive definiteness of the Wick-rotation inner product on any Lorentzian space. -/
theorem wickBilin_self_pos {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    {v : V} (hv : v ≠ 0) : 0 < (wickBilin B) t v v :=
  lt_of_le_of_ne ((wickBilin_self_nonneg (B := B)) hL ht v)
    (fun h0 ↦ hv (((wickBilin_self_eq_zero_iff (B := B)) hL ht v).mp h0.symm))

/-- `InnerProductSpace.Core` structure induced by the Wick-rotation bilinear form `B.wickBilin t`
on a Lorentzian vector space. -/
@[instance_reducible]
def wickInnerCore (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1) :
    InnerProductSpace.Core ℝ V where
  inner v u := (wickBilin B) t v u
  conj_inner_symm x y := by simpa using (isSymm_wickBilin hL.isSymm t).eq y x
  re_inner_nonneg x := by simpa using (wickBilin_self_nonneg (B := B)) hL ht x
  add_left x y z := LinearMap.map_add₂ ((wickBilin B) t) x y z
  smul_left x y r := by simp
  definite x hx := ((wickBilin_self_eq_zero_iff (B := B)) hL ht x).mp hx
@[simp]
theorem wickInnerCore_inner (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    (v u : V) : ((wickInnerCore B) hL ht).inner v u = (wickBilin B) t v u := rfl
/-- The Wick-rotation norm `n(v) = √((v, v)_t)` bundled as a real `Seminorm ℝ V`. -/
noncomputable def wickNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1) :
    Seminorm ℝ V :=
  let c : PreInnerProductSpace.Core ℝ V := ((wickInnerCore B) hL ht).toCore
  let ng : SeminormedAddCommGroup V := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ V _ _ _ c
  Seminorm.of (fun v ↦ √((wickBilin B) t v v))
    (fun x y ↦ @norm_add_le V ng.toSeminormedAddGroup x y)
    (fun a x ↦ by
      change √((wickBilin B) t (a • x) (a • x)) = ‖a‖ * √((wickBilin B) t x x)
      rw [smul_left, smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg a),
        Real.sqrt_sq_eq_abs, Real.norm_eq_abs])
theorem wickNorm_apply (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    (v : V) : (wickNorm B) hL ht v = √((wickBilin B) t v v) := rfl
theorem wickNorm_eq_sqrt_timeCoord_sq_sub (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v : V) :
    (wickNorm B) hL ht v =
      √((timeCoord B) t v ^ 2 - B ((spaceProj B) t v) ((spaceProj B) t v)) := by
  rw [wickNorm_apply, wickBilin_apply, sq]
theorem wickNorm_nonneg (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    (v : V) : 0 ≤ (wickNorm B) hL ht v := Real.sqrt_nonneg _
@[simp] theorem wickNorm_sq (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    (v : V) : (wickNorm B) hL ht v ^ 2 = (wickBilin B) t v v :=
  Real.sq_sqrt ((wickBilin_self_nonneg (B := B)) hL ht v)
@[simp] theorem wickNorm_eq_zero_iff (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v : V) : (wickNorm B) hL ht v = 0 ↔ v = 0 := by
  rw [wickNorm_apply, Real.sqrt_eq_zero ((wickBilin_self_nonneg (B := B)) hL ht v),
    (wickBilin_self_eq_zero_iff (B := B)) hL ht v]
theorem wickNorm_pos_iff (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    {v : V} : 0 < (wickNorm B) hL ht v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, (wickNorm_eq_zero_iff B) hL ht v]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(wickNorm_nonneg B) hL ht v, h⟩⟩
@[simp] theorem wickNorm_self (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1) :
    (wickNorm B) hL ht t = 1 := by
  rw [wickNorm_apply, wickBilin_apply, (timeCoord_self (B := B)) ht, (spaceProj_self (B :=
    B)) ht]; simp
theorem wickBilin_spaceProj_right (B : BilinForm ℝ V) {t : V} (ht : B t t = 1) (v u : V) :
    (wickBilin B) t v ((spaceProj B) t u) = -B ((spaceProj B) t v) ((spaceProj B) t u) := by
  rw [wickBilin_apply, (timeCoord_spaceProj (B := B)) ht u, (spaceProj_idem (B :=
    B)) ht u, mul_zero, zero_sub]
theorem wickBilin_spaceProj_left (B : BilinForm ℝ V) {t : V} (ht : B t t = 1) (v u : V) :
    (wickBilin B) t ((spaceProj B) t v) u = -B ((spaceProj B) t v) ((spaceProj B) t u) := by
  rw [wickBilin_apply, (timeCoord_spaceProj (B := B)) ht v, (spaceProj_idem (B :=
    B)) ht v, zero_mul, zero_sub]
theorem wickNorm_spaceProj_sq (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : B t t = 1)
    (v : V) :
    (wickNorm B) hL ht ((spaceProj B) t v) ^ 2 = -B ((spaceProj B) t v) ((spaceProj B) t v) := by
  rw [wickNorm_sq, (wickBilin_spaceProj_left B) ht, (spaceProj_idem (B := B)) ht]
theorem wickNorm_sq_eq_timeCoord_sq_add_spaceProj_sq (B : BilinForm ℝ V) (hL : (IsLorentzian B))
    {t : V} (ht : B t t = 1) (v : V) :
    (wickNorm B) hL ht v ^ 2 =
      (timeCoord B) t v ^ 2 + (wickNorm B) hL ht ((spaceProj B) t v) ^ 2 := by
  rw [wickNorm_sq, wickBilin_apply, wickNorm_spaceProj_sq, sq]; ring

/-- Cauchy–Schwarz inequality for the Wick-rotation inner product and norm. -/
theorem abs_wickBilin_le_wickNorm_mul (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v u : V) :
    |(wickBilin B) t v u| ≤ (wickNorm B) hL ht v * (wickNorm B) hL ht u := by
  let c : PreInnerProductSpace.Core ℝ V := ((wickInnerCore B) hL ht).toCore
  have h := @InnerProductSpace.Core.norm_inner_le_norm ℝ V _ _ _ c v u
  rwa [Real.norm_eq_abs, @InnerProductSpace.Core.norm_eq_sqrt_re_inner ℝ V _ _ _ c v,
    @InnerProductSpace.Core.norm_eq_sqrt_re_inner ℝ V _ _ _ c u] at h

private theorem eq_smul_of_wickBilin_sq_eq {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) {v u : V} (hu0 : u ≠ 0)
    (hsq : (wickBilin B) t v u ^ 2 = (wickBilin B) t v v * (wickBilin B) t u u) :
    v = ((wickBilin B) t v u / (wickBilin B) t u u) • u := by
  have hu_pos : 0 < (wickBilin B) t u u := (wickBilin_self_pos (B := B)) hL ht hu0
  let r : ℝ := (wickBilin B) t v u / (wickBilin B) t u u
  have hz0 : (wickBilin B) t (v - r • u) (v - r • u) = 0 := by
    simp only [sub_left, sub_right, smul_left, smul_right]
    rw [(isSymm_wickBilin hL.isSymm t).eq u v]
    dsimp [r]; field_simp [hu_pos.ne']; linarith
  exact sub_eq_zero.mp (((wickBilin_self_eq_zero_iff (B := B)) hL ht (v - r • u)).mp hz0)

/-- Equality in the absolute-value Cauchy–Schwarz inequality for `B.wickBilin t` holds if and only
if `v` and `u` are collinear. -/
theorem abs_wickBilin_eq_wickNorm_mul_iff (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v u : V) :
    |(wickBilin B) t v u| = (wickNorm B) hL ht v * (wickNorm B) hL ht u ↔
      (∃ c : ℝ, v = c • u) ∨ (∃ c : ℝ, u = c • v) := by
  constructor
  · intro heq
    by_cases hu0 : u = 0
    · exact Or.inr ⟨0, by simp [hu0]⟩
    · have h1 : |(wickBilin B) t v u| ^ 2 = ((wickNorm B) hL ht v * (wickNorm B) hL ht u) ^ 2 :=
        congrArg (· ^ 2) heq
      rw [sq_abs, mul_pow, wickNorm_sq, wickNorm_sq] at h1
      exact Or.inl ⟨_, eq_smul_of_wickBilin_sq_eq hL ht hu0 h1⟩
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · rw [smul_left, abs_mul, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg ((wickBilin_self_nonneg (B := B)) hL ht u), ← (wickNorm_sq B) hL ht u]; ring
    · rw [smul_right, abs_mul, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg ((wickBilin_self_nonneg (B := B)) hL ht v), ← (wickNorm_sq B) hL ht v]; ring

/-- Equality in the signed Cauchy–Schwarz inequality for `B.wickBilin t` holds if and only if
`v` and `u` are nonnegatively collinear. -/
theorem wickBilin_eq_wickNorm_mul_iff (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v u : V) :
    (wickBilin B) t v u = (wickNorm B) hL ht v * (wickNorm B) hL ht u ↔
      (∃ c : ℝ, 0 ≤ c ∧ v = c • u) ∨ (∃ c : ℝ, 0 ≤ c ∧ u = c • v) := by
  constructor
  · intro heq
    by_cases hu0 : u = 0
    · exact Or.inr ⟨0, le_rfl, by simp [hu0]⟩
    · have hu_pos : 0 < (wickBilin B) t u u := (wickBilin_self_pos (B := B)) hL ht hu0
      have hrhs : 0 ≤ (wickNorm B) hL ht v * (wickNorm B) hL ht u :=
        mul_nonneg ((wickNorm_nonneg B) hL ht v) ((wickNorm_nonneg B) hL ht u)
      have h1 : (wickBilin B) t v u ^ 2 = ((wickNorm B) hL ht v * (wickNorm B) hL ht u) ^ 2 :=
        congrArg (· ^ 2) heq
      rw [mul_pow, wickNorm_sq, wickNorm_sq] at h1
      exact Or.inl ⟨_, div_nonneg (heq ▸ hrhs) hu_pos.le, eq_smul_of_wickBilin_sq_eq hL ht hu0 h1⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · rw [smul_left, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc,
        ← (wickNorm_sq B) hL ht u]; ring
    · rw [smul_right, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc,
        ← (wickNorm_sq B) hL ht v]; ring

/-- The Lorentzian form `B` is bounded with constant `1` with respect to any Wick-rotation norm:
`|B v u| ≤ n(v) n(u)`. -/
theorem abs_apply_le_wickNorm_mul (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v u : V) :
    |B v u| ≤ (wickNorm B) hL ht v * (wickNorm B) hL ht u := by
  let v' : V := (timeCoord B) t v • t - (spaceProj B) t v
  have htime : (timeCoord B) t v' = (timeCoord B) t v := by
    simp [v', timeCoord_sub, (timeCoord_self (B := B)) ht, (timeCoord_spaceProj (B := B)) ht]
  have hspace : (spaceProj B) t v' = -(spaceProj B) t v := by
    simp [v', spaceProj_sub, (spaceProj_self (B := B)) ht, (spaceProj_idem (B := B)) ht]
  have hB : B v u = (wickBilin B) t v' u := by
    rw [wickBilin_apply, htime, hspace, neg_left, sub_neg_eq_add,
      (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht v u]
  have hnorm : (wickNorm B) hL ht v' = (wickNorm B) hL ht v := by
    rw [wickNorm_apply, wickNorm_apply, wickBilin_apply, wickBilin_apply, htime, hspace,
      neg_left, neg_right, neg_neg]
  rw [hB, ← hnorm]
  exact (abs_wickBilin_le_wickNorm_mul B) hL ht v' u

/-- The Wick-rotation norm bundled as an `AddGroupNorm V`. -/
noncomputable def wickAddGroupNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) : AddGroupNorm V where
  toAddGroupSeminorm := ((wickNorm B) hL ht).toAddGroupSeminorm
  eq_zero_of_map_eq_zero' x hx := ((wickNorm_eq_zero_iff B) hL ht x).mp hx

/-- The `UniformSpace V` induced by the Wick-rotation norm `B.wickNorm hL ht`. -/
@[instance_reducible]
noncomputable def wickUniformSpace (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) : UniformSpace V :=
  ((wickNorm B) hL ht).toAddGroupSeminorm.toSeminormedAddCommGroup.toUniformSpace

/-- The `TopologicalSpace V` induced by the Wick-rotation norm `B.wickNorm hL ht`. -/
@[instance_reducible]
noncomputable def wickTopology (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) : TopologicalSpace V :=
  ((wickUniformSpace B) hL ht).toTopologicalSpace

/-- The `NormedAddCommGroup V` induced by the Wick-rotation norm via
`AddGroupNorm.toNormedAddCommGroup`. -/
@[instance_reducible]
noncomputable def wickNormedAddCommGroup (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) : NormedAddCommGroup V :=
  ((wickAddGroupNorm B) hL ht).toNormedAddCommGroup
@[simp] theorem wickNormedAddCommGroup_toUniformSpace (B : BilinForm ℝ V) (hL : (IsLorentzian B))
    {t : V} (ht : B t t = 1) :
    ((wickNormedAddCommGroup B) hL ht).toUniformSpace = (wickUniformSpace B) hL ht := rfl
@[simp] theorem wickNormedAddCommGroup_toTopologicalSpace (B : BilinForm ℝ V)
  (hL : (IsLorentzian B))
    {t : V} (ht : B t t = 1) :
    ((wickNormedAddCommGroup B) hL ht).toUniformSpace.toTopologicalSpace =
      (wickTopology B) hL ht := rfl
@[simp] theorem wickNormedAddCommGroup_norm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) (v : V) :
    @norm V ((wickNormedAddCommGroup B) hL ht).toNorm v = (wickNorm B) hL ht v := rfl

/-! ### Causal sets, future and past cones, reverse Cauchy–Schwarz, and self-duality -/

/-- The set of causal vectors `C(V) = {v : V | 0 ≤ B v v}`. -/
def causalSet (B : BilinForm ℝ V) : Set V := {v : V | 0 ≤ B v v}

theorem causalSet_def (B : BilinForm ℝ V) : (causalSet (B := B)) = {v : V | 0 ≤ B v v} := rfl
@[simp, grind =] theorem mem_causalSet_iff {B : BilinForm ℝ V} {v : V} :
    v ∈ (causalSet (B := B)) ↔ 0 ≤ B v v := Iff.rfl
/-- The zero vector is causal. -/
theorem zero_mem_causalSet (B : BilinForm ℝ V) : (0 : V) ∈ (causalSet (B := B)) := by simp
theorem neg_mem_causalSet_iff {B : BilinForm ℝ V} {v : V} :
    -v ∈ (causalSet (B := B)) ↔ v ∈ (causalSet (B := B)) := by simp

theorem smul_mem_causalSet {B : BilinForm ℝ V} (c : ℝ) {v : V} (hv : v ∈ (causalSet (B := B))) :
    c • v ∈ (causalSet (B := B)) := by
  rw [mem_causalSet_iff, smul_left, smul_right, ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg c) hv

/-- The causal length `‖v‖ = √(B v v)` of a vector `v : V`. -/
noncomputable def causalNorm (B : BilinForm ℝ V) (v : V) : ℝ := √(B v v)

theorem causalNorm_def (B : BilinForm ℝ V) (v : V) : (causalNorm B) v = √(B v v) := rfl
theorem causalNorm_nonneg (B : BilinForm ℝ V) (v : V) : 0 ≤ (causalNorm B) v := Real.sqrt_nonneg _
@[simp] theorem causalNorm_zero (B : BilinForm ℝ V) : (causalNorm B) 0 = 0 := by simp [causalNorm]
@[simp] theorem causalNorm_neg (B : BilinForm ℝ V) (v : V) :
    (causalNorm B) (-v) = (causalNorm B) v := by simp [causalNorm]

theorem causalNorm_smul_of_nonneg (B : BilinForm ℝ V) {c : ℝ} (hc : 0 ≤ c) (v : V) :
    (causalNorm B) (c • v) = c * (causalNorm B) v := by
  rw [causalNorm_def, causalNorm_def, smul_left, smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem causalNorm_sq {B : BilinForm ℝ V} {v : V} (hv : v ∈ (causalSet (B := B))) :
    (causalNorm B) v ^ 2 = B v v := Real.sq_sqrt hv

/-- The causal future set `C_t^+(V) = {v ∈ C(V) | 0 ≤ B v t}` oriented by `t`. -/
def causalFuture (B : BilinForm ℝ V) (t : V) : Set V := {v ∈ (causalSet (B := B)) | 0 ≤ B v t}

theorem causalFuture_def (B : BilinForm ℝ V) (t : V) :
    (causalFuture B) t = {v ∈ (causalSet (B := B)) | 0 ≤ B v t} := rfl
@[simp, grind =] theorem mem_causalFuture_iff {B : BilinForm ℝ V} {t v : V} :
    v ∈ (causalFuture B) t ↔ v ∈ (causalSet (B := B)) ∧ 0 ≤ B v t := Iff.rfl
/-- The causal past set `C_t^-(V) = {v ∈ C(V) | B v t ≤ 0}` oriented by `t`. -/
def causalPast (B : BilinForm ℝ V) (t : V) : Set V := {v ∈ (causalSet (B := B)) | B v t ≤ 0}

theorem causalPast_def (B : BilinForm ℝ V) (t : V) :
    (causalPast (B := B)) t = {v ∈ (causalSet (B := B)) | B v t ≤ 0} := rfl
@[simp, grind =] theorem mem_causalPast_iff {B : BilinForm ℝ V} {t v : V} :
    v ∈ (causalPast (B := B)) t ↔ v ∈ (causalSet (B := B)) ∧ B v t ≤ 0 := Iff.rfl
/-- Zero belongs to every causal future set. -/
theorem zero_mem_causalFuture (B : BilinForm ℝ V) (t : V) : (0 : V) ∈ (causalFuture B) t := by simp
/-- Zero belongs to every causal past set. -/
theorem zero_mem_causalPast (B : BilinForm ℝ V) (t : V) : (0 : V) ∈ (causalPast (B := B)) t := by
  simp
theorem self_mem_causalFuture {B : BilinForm ℝ V} {t : V} (ht : 0 ≤ B t t) :
    t ∈ (causalFuture B) t := ⟨ht, ht⟩
theorem neg_mem_causalFuture_iff {B : BilinForm ℝ V} {t v : V} :
    -v ∈ (causalFuture B) t ↔ v ∈ (causalPast (B := B)) t := by simp
theorem neg_mem_causalPast_iff {B : BilinForm ℝ V} {t v : V} :
    -v ∈ (causalPast (B := B)) t ↔ v ∈ (causalFuture B) t := by simp
@[simp] theorem causalFuture_neg (B : BilinForm ℝ V) (t : V) :
    (causalFuture B) (-t) = (causalPast (B := B)) t := by ext v; simp
@[simp] theorem causalPast_neg (B : BilinForm ℝ V) (t : V) :
    (causalPast (B := B)) (-t) = (causalFuture B) t := by ext v; simp
theorem neg_causalFuture (B : BilinForm ℝ V) (t : V) :
    -(causalFuture B) t = (causalPast (B := B)) t := by ext v; simp

/-- The causal set is the union of the causal future and causal past along any `t`. -/
theorem causalSet_eq_causalFuture_union_causalPast (B : BilinForm ℝ V) (t : V) :
    (causalSet (B := B)) = (causalFuture B) t ∪ (causalPast (B := B)) t := by
  ext v
  simp only [Set.mem_union, mem_causalFuture_iff, mem_causalPast_iff, ← and_or_left]
  exact (and_iff_left (le_total 0 (B v t))).symm

/-- On the causal future `B.causalFuture t` of a unit timelike vector `t`, the Wick norm of the
spatial projection is bounded above by the time coordinate: `n(w_x) ≤ α_x`. -/
theorem wickNorm_spaceProj_le_timeCoord {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : B t t = 1) {x : V} (hx : x ∈ (causalFuture B) t) :
    (wickNorm B) hL ht ((spaceProj B) t x) ≤ (timeCoord B) t x := by
  have hxx : 0 ≤ B x x := hx.1
  have hxt : 0 ≤ (timeCoord B) t x := hx.2
  rw [(bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht x x, ← sq,
    ← neg_neg (B ((spaceProj B) t x) ((spaceProj B) t x)),
      ← (wickNorm_spaceProj_sq B) hL ht x] at hxx
  nlinarith [(wickNorm_nonneg B) hL ht ((spaceProj B) t x)]

/-- Positive scaling invariance of causal future sets: `C_{c • t}^+(V) = C_t^+(V)` for `0 < c`. -/
theorem causalFuture_smul (B : BilinForm ℝ V) (t : V) {c : ℝ} (hc : 0 < c) :
    (causalFuture B) (c • t) = (causalFuture B) t := by
  ext v; simp [mul_nonneg_iff_of_pos_left hc]

/-- Positive scaling invariance of causal past sets: `C_{c • t}^-(V) = C_t^-(V)` for `0 < c`. -/
theorem causalPast_smul (B : BilinForm ℝ V) (t : V) {c : ℝ} (hc : 0 < c) :
    (causalPast (B := B)) (c • t) = (causalPast (B := B)) t := by
  ext v
  simp only [mem_causalPast_iff, smul_right]
  exact and_congr_right'
    ⟨fun h ↦ nonpos_of_mul_nonpos_right h hc, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩

private theorem unit_timelike_of_pos {B : BilinForm ℝ V} {t : V} (ht : 0 < B t t) :
    ∃ t₀ : V, B t₀ t₀ = 1 ∧ (causalFuture B) t₀ = (causalFuture B) t := by
  refine ⟨(√(B t t))⁻¹ • t, ?_, (causalFuture_smul B) t (inv_pos.mpr (Real.sqrt_pos.mpr ht))⟩
  rw [smul_left, smul_right, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt ht.le,
    inv_mul_cancel₀ ht.ne']

/-- For any two vectors `u, v` in a future cone `B.causalFuture t` (`0 < B t t`), `0 ≤ B u v`. -/
theorem apply_nonneg_of_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) {u v : V} (hu : u ∈ (causalFuture B) t) (hv : v ∈ (causalFuture B) t) :
    0 ≤ B u v := by
  obtain ⟨t₀, ht₀, hF⟩ := unit_timelike_of_pos ht
  rw [← hF] at hu hv
  have hwu := (wickNorm_spaceProj_le_timeCoord (B := B)) hL ht₀ hu
  have hwv := (wickNorm_spaceProj_le_timeCoord (B := B)) hL ht₀ hv
  have hcs := (abs_wickBilin_le_wickNorm_mul B) hL ht₀ ((spaceProj B) t₀ u) ((spaceProj B) t₀ v)
  rw [(wickBilin_spaceProj_left B) ht₀, (spaceProj_idem (B := B)) ht₀] at hcs
  have hprod := mul_le_mul hwu hwv ((wickNorm_nonneg B) hL ht₀ _) hu.2
  rw [(bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht₀ u v]
  linarith [le_abs_self (-B ((spaceProj B) t₀ u) ((spaceProj B) t₀ v))]

/-- Reverse Cauchy–Schwarz inequality on any future cone `B.causalFuture t` (`0 < B t t`):
`‖u‖ * ‖v‖ ≤ B u v` for all `u, v ∈ (causalFuture B) t`. -/
theorem causalNorm_mul_le_of_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) {u v : V} (hu : u ∈ (causalFuture B) t) (hv : v ∈ (causalFuture B) t) :
    (causalNorm B) u * (causalNorm B) v ≤ B u v := by
  have huv_nn : 0 ≤ B u v := (apply_nonneg_of_mem_causalFuture (B := B)) hL ht hu hv
  by_cases hvv : 0 < B v v
  · let v' : V := ((causalNorm B) v)⁻¹ • v
    have hv'1 : B v' v' = 1 := by
      dsimp [v']
      rw [smul_left, smul_right, ← mul_assoc, ← sq, inv_pow, (causalNorm_sq (B := B)) hv.1,
        inv_mul_cancel₀ hvv.ne']
    have hu'_nonpos := hL.nonpos_on_orthogonal (by linarith)
      ((spaceProj_mem_orthogonal (B := B)) hL.isSymm hv'1 u)
    have hexp := (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm hv'1 u u
    rw [timeCoord_def, ← sq] at hexp
    have hsq1 : B u u ≤ (B u v') ^ 2 := by linarith
    have huv' : B u v' = ((causalNorm B) v)⁻¹ * B u v := by simp [v']
    have hsq2 : ((causalNorm B) u * (causalNorm B) v) ^ 2 ≤ B u v ^ 2 := by
      rw [mul_pow, (causalNorm_sq (B := B)) hu.1, (causalNorm_sq (B := B)) hv.1]
      have hmul := mul_le_mul_of_nonneg_right hsq1 hv.1
      rw [huv', mul_pow, inv_pow, (causalNorm_sq (B := B)) hv.1] at hmul
      have hsimp : (B v v)⁻¹ * B u v ^ 2 * B v v = B u v ^ 2 := by field_simp [hvv.ne']
      linarith
    nlinarith [mul_nonneg ((causalNorm_nonneg B) u) ((causalNorm_nonneg B) v)]
  · have hvv0 : B v v = 0 := le_antisymm (not_lt.mp hvv) hv.1
    simpa [causalNorm_def, hvv0] using huv_nn

private theorem eq_smul_of_eq_causalNorm_mul_of_pos {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {u v : V} (hu : u ∈ (causalSet (B := B))) (hvv : 0 < B v v)
    (heq : B u v = (causalNorm B) u * (causalNorm B) v) :
    ∃ c : ℝ, 0 ≤ c ∧ u = c • v := by
  have hnv_pos : 0 < (causalNorm B) v := Real.sqrt_pos.mpr hvv
  let v' : V := ((causalNorm B) v)⁻¹ • v
  have hv'1 : B v' v' = 1 := by
    dsimp [v']
    rw [smul_left, smul_right, ← mul_assoc, ← sq, inv_pow, (causalNorm_sq (B := B)) hvv.le,
      inv_mul_cancel₀ hvv.ne']
  have huv' : B u v' = (causalNorm B) u := by
    dsimp [v']; rw [smul_right, heq]; field_simp [hnv_pos.ne']
  have hu'0_B : B ((spaceProj B) v' u) ((spaceProj B) v' u) = 0 := by
    have hexp := (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm hv'1 u u
    rw [timeCoord_def, huv', ← sq, (causalNorm_sq (B := B)) hu] at hexp
    linarith
  have hu'0 : (spaceProj B) v' u = 0 :=
    (hL.orthogonal_self_eq_zero_iff (by linarith)
      ((spaceProj_mem_orthogonal (B := B)) hL.isSymm hv'1 u)).mp hu'0_B
  refine ⟨(causalNorm B) u * ((causalNorm B) v)⁻¹,
    mul_nonneg ((causalNorm_nonneg B) u) (inv_nonneg.mpr hnv_pos.le), ?_⟩
  have hdecomp := (timeCoord_add_spaceProj B) v' u
  rw [timeCoord_def, huv', hu'0, add_zero] at hdecomp
  simpa [v', smul_smul] using hdecomp.symm

/-- Strict collinearity characterization of equality in the reverse Cauchy–Schwarz inequality on a
future cone `(causalFuture B) t` (`0 < B t t`). -/
theorem apply_eq_causalNorm_mul_iff_of_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) {u v : V} (hu : u ∈ (causalFuture B) t)
    (hv : v ∈ (causalFuture B) t) :
    B u v = (causalNorm B) u * (causalNorm B) v ↔
      (∃ c : ℝ, 0 ≤ c ∧ u = c • v) ∨ (∃ c : ℝ, 0 ≤ c ∧ v = c • u) := by
  constructor
  · intro heq
    by_cases hvv : 0 < B v v
    · exact Or.inl (eq_smul_of_eq_causalNorm_mul_of_pos hL hu.1 hvv heq)
    · by_cases huu : 0 < B u u
      · refine Or.inr (eq_smul_of_eq_causalNorm_mul_of_pos hL hv.1 huu ?_)
        rw [hL.isSymm.eq v u, mul_comm]; exact heq
      · obtain ⟨t₀, ht₀, hF⟩ := unit_timelike_of_pos ht
        rw [← hF] at hu hv
        have huu0 : B u u = 0 := le_antisymm (not_lt.mp huu) hu.1
        have hvv0 : B v v = 0 := le_antisymm (not_lt.mp hvv) hv.1
        have huv0 : B u v = 0 := by simpa [causalNorm_def, huu0] using heq
        have hau : (timeCoord B) t₀ u = (wickNorm B) hL ht₀ ((spaceProj B) t₀ u) := by
          have hexp := (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht₀ u u
          have hwsq := (wickNorm_spaceProj_sq B) hL ht₀ u
          have ha_nn : 0 ≤ (timeCoord B) t₀ u := hu.2
          nlinarith [(wickNorm_nonneg B) hL ht₀ ((spaceProj B) t₀ u)]
        have hav : (timeCoord B) t₀ v = (wickNorm B) hL ht₀ ((spaceProj B) t₀ v) := by
          have hexp := (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht₀ v v
          have hwsq := (wickNorm_spaceProj_sq B) hL ht₀ v
          have ha_nn : 0 ≤ (timeCoord B) t₀ v := hv.2
          nlinarith [(wickNorm_nonneg B) hL ht₀ ((spaceProj B) t₀ v)]
        have hcs_eq : (wickBilin B) t₀ ((spaceProj B) t₀ u) ((spaceProj B) t₀ v) =
            (wickNorm B) hL ht₀ ((spaceProj B) t₀ u) * (wickNorm B) hL ht₀ ((spaceProj B) t₀ v)
              := by
          have hexp := (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht₀ u v
          rw [(wickBilin_spaceProj_left B) ht₀, (spaceProj_idem (B := B)) ht₀]
          linarith [hau ▸ hav ▸ hexp]
        rcases ((wickBilin_eq_wickNorm_mul_iff B) hL ht₀ _ _).mp hcs_eq with
          ⟨c, hc, hwu⟩ | ⟨c, hc, hwv⟩
        · refine Or.inl ⟨c, hc, ?_⟩
          have hac : (timeCoord B) t₀ u = c * (timeCoord B) t₀ v := by
            rw [hau, hwu, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc, ← hav]
          rw [← (timeCoord_add_spaceProj B) t₀ u, hac, hwu, ← smul_smul, ← smul_add,
            (timeCoord_add_spaceProj B)]
        · refine Or.inr ⟨c, hc, ?_⟩
          have hac : (timeCoord B) t₀ v = c * (timeCoord B) t₀ u := by
            rw [hav, hwv, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hc, ← hau]
          rw [← (timeCoord_add_spaceProj B) t₀ v, hac, hwv, ← smul_smul, ← smul_add,
            (timeCoord_add_spaceProj B)]
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · rw [smul_left, (causalNorm_smul_of_nonneg B) hc, mul_assoc, ← sq, (causalNorm_sq (B :=
      B)) hv.1]
    · rw [smul_right, (causalNorm_smul_of_nonneg B) hc, ← mul_assoc, mul_comm ((causalNorm B) u) c,
        mul_assoc, ← sq, (causalNorm_sq (B := B)) hu.1]

/-- If `t' ∈ B.causalFuture t` with `0 < B t t`, then `B.causalFuture t ⊆ B.causalFuture t'`. -/
theorem causalFuture_subset_of_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) {t' : V} (ht' : t' ∈ (causalFuture B) t) :
    (causalFuture B) t ⊆ (causalFuture B) t' := fun _ hv ↦
  ⟨hv.1, (apply_nonneg_of_mem_causalFuture (B := B)) hL ht hv ht'⟩

/-- Future-cone invariance under timelike basepoint change: any timelike `t' ∈ B.causalFuture t`
determines the exact same future cone `(causalFuture B) t' = (causalFuture B) t`. -/
theorem causalFuture_eq_of_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t t' : V}
    (ht : 0 < B t t) (ht'_mem : t' ∈ (causalFuture B) t) (ht' : 0 < B t' t') :
    (causalFuture B) t' = (causalFuture B) t := by
  have hsub₁ := (causalFuture_subset_of_mem_causalFuture (B := B)) hL ht ht'_mem
  exact Set.Subset.antisymm
    ((causalFuture_subset_of_mem_causalFuture (B :=
      B)) hL ht' (hsub₁ ((self_mem_causalFuture (B := B)) ht.le)))
    hsub₁

theorem add_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t)
    {u v : V} (hu : u ∈ (causalFuture B) t) (hv : v ∈ (causalFuture B) t) :
    u + v ∈ (causalFuture B) t := by
  have huv : 0 ≤ B u v := (apply_nonneg_of_mem_causalFuture (B := B)) hL ht hu hv
  have hvu : 0 ≤ B v u := hL.isSymm.eq u v ▸ huv
  have hu1 : 0 ≤ B u u := hu.1
  have hv1 : 0 ≤ B v v := hv.1
  refine ⟨?_, by rw [add_left]; linarith [hu.2, hv.2]⟩
  rw [mem_causalSet_iff, add_left, add_right, add_right]
  linarith

theorem smul_mem_causalFuture {B : BilinForm ℝ V} {t : V} {c : ℝ} (hc : 0 ≤ c) {v : V}
    (hv : v ∈ (causalFuture B) t) : c • v ∈ (causalFuture B) t :=
  ⟨(smul_mem_causalSet (B := B)) c hv.1, by rw [smul_left]; exact mul_nonneg hc hv.2⟩

/-- Reverse triangle inequality for `B.causalNorm` on any future cone `B.causalFuture t`. -/
theorem causalNorm_add_ge_of_mem_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) {u v : V} (hu : u ∈ (causalFuture B) t) (hv : v ∈ (causalFuture B) t) :
    (causalNorm B) u + (causalNorm B) v ≤ (causalNorm B) (u + v) := by
  have huv_mem := (add_mem_causalFuture (B := B)) hL ht hu hv
  have hrcs := (causalNorm_mul_le_of_mem_causalFuture (B := B)) hL ht hu hv
  have hsq : ((causalNorm B) u + (causalNorm B) v) ^ 2 ≤ (causalNorm B) (u + v) ^ 2 := by
    rw [(causalNorm_sq (B := B)) huv_mem.1, add_pow_two, (causalNorm_sq (B :=
      B)) hu.1, (causalNorm_sq (B := B)) hv.1,
      add_left, add_right, add_right, hL.isSymm.eq v u]
    linarith
  nlinarith [(causalNorm_nonneg B) (u + v), (causalNorm_nonneg B) u, (causalNorm_nonneg B) v]

/-- The causal future `B.causalFuture t` (`0 < B t t`) bundled as a `PointedCone ℝ V`. -/
def causalFutureCone (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    PointedCone ℝ V where
  carrier := (causalFuture B) t
  zero_mem' := (zero_mem_causalFuture (B := B)) t
  add_mem' hu hv := (add_mem_causalFuture (B := B)) hL ht hu hv
  smul_mem' c _ hv := (smul_mem_causalFuture (B := B)) c.2 hv
@[simp]
theorem coe_causalFutureCone (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t) :
    ((causalFutureCone B) hL ht : Set V) = (causalFuture B) t := rfl
@[simp]
theorem mem_causalFutureCone {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V} (ht : 0 < B t t)
    {x : V} : x ∈ (causalFutureCone B) hL ht ↔ x ∈ (causalFuture B) t := Iff.rfl
/-- Properness (pointedness) of any future cone in a Lorentzian space:
`x ∈ (causalFuture B) t` and `-x ∈ (causalFuture B) t` imply `x = 0`. -/
theorem eq_zero_of_mem_causalFuture_of_neg_mem {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) {x : V} (hx : x ∈ (causalFuture B) t) (hneg : -x ∈ (causalFuture B) t) :
    x = 0 := by
  have hxt0 : B x t = 0 := by
    have h2 : 0 ≤ -B x t := by simpa using hneg.2
    linarith [hx.2]
  have hx_orth := (mem_orthogonal_span_singleton_iff hL.isSymm).mpr hxt0
  exact (hL.orthogonal_self_eq_zero_iff ht hx_orth).mp
    (le_antisymm (hL.nonpos_on_orthogonal ht hx_orth) hx.1)

theorem causalFuture_inter_neg_eq_singleton {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) : (causalFuture B) t ∩ -(causalFuture B) t = {0} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hnx⟩ ↦ (eq_zero_of_mem_causalFuture_of_neg_mem (B := B)) hL ht hx hnx, ?_⟩
  rintro rfl
  exact ⟨(zero_mem_causalFuture (B := B)) t, by simp⟩

theorem causalFuture_inter_causalPast_eq_singleton {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) : (causalFuture B) t ∩ (causalPast (B := B)) t = {0} := by
  rw [← (neg_causalFuture B) t]; exact (causalFuture_inter_neg_eq_singleton (B := B)) hL ht

private theorem shift_mem_causalFuture {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t₀ : V}
    (ht₀ : B t₀ t₀ = 1) (y : V) {r : ℝ} (hr : |B y t₀| + |B y y| + 1 ≤ r) :
    r • t₀ + (2⁻¹ : ℝ) • y ∈ (causalFuture B) t₀ := by
  have ha1 : -|B y t₀| ≤ B y t₀ := neg_abs_le _
  have hb1 : -|B y y| ≤ B y y := neg_abs_le _
  have ha0 : 0 ≤ |B y t₀| := abs_nonneg _
  have hb0 : 0 ≤ |B y y| := abs_nonneg _
  have ht₀y : B t₀ y = B y t₀ := hSymm.eq t₀ y
  refine ⟨?_, ?_⟩
  · have hexp : B (r • t₀ + (2⁻¹ : ℝ) • y) (r • t₀ + (2⁻¹ : ℝ) • y) =
        r * (r + B y t₀) + B y y / 4 := by
      simp only [add_left, add_right, smul_left, smul_right, ht₀, ht₀y]; ring
    rw [mem_causalSet_iff, hexp]
    nlinarith
  · have hexp : B (r • t₀ + (2⁻¹ : ℝ) • y) t₀ = r + B y t₀ / 2 := by
      simp only [add_left, smul_left, ht₀]; ring
    rw [hexp]; linarith

/-- Every vector in `V` is a difference of two vectors in `B.causalFuture t` whenever `B` is
symmetric and `0 < B t t`: `(causalFuture B) t - (causalFuture B) t = Set.univ`. -/
theorem causalFuture_sub_causalFuture {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t : V}
    (ht : 0 < B t t) : (causalFuture B) t - (causalFuture B) t = Set.univ := by
  obtain ⟨t₀, ht₀, hF⟩ := unit_timelike_of_pos ht
  rw [← hF]
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_sub]
  let r : ℝ := |B x t₀| + |B x x| + 1
  refine ⟨r • t₀ + (2⁻¹ : ℝ) • x, shift_mem_causalFuture hSymm ht₀ x le_rfl,
    r • t₀ + (2⁻¹ : ℝ) • (-x), shift_mem_causalFuture hSymm ht₀ (-x) (by simp [r]), ?_⟩
  module

/-- Any future set `B.causalFuture t` (`0 < B t t`) spans the entire vector space `V`. -/
theorem span_causalFuture {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t : V} (ht : 0 < B t t) :
    Submodule.span ℝ ((causalFuture B) t) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Set.mem_sub.mp
    (((causalFuture_sub_causalFuture (B := B)) hSymm ht).symm ▸ Set.mem_univ x)
  exact Submodule.sub_mem _ (Submodule.subset_span hv₁) (Submodule.subset_span hv₂)

/-- A symmetric bilinear form `B` on `V` is Lorentzian if and only if `V` admits a proper future
set (`0 < B t t` and `v, -v ∈ (causalFuture B) t → v = 0`). -/
theorem isLorentzian_iff_exists_proper_causalFuture {B : BilinForm ℝ V} (hSymm : B.IsSymm) :
    (IsLorentzian B) ↔
      ∃ t : V, 0 < B t t ∧ ∀ v, v ∈ (causalFuture B) t → -v ∈ (causalFuture B) t → v = 0 := by
  constructor
  · intro hL
    obtain ⟨t, ht⟩ := hL.exists_unit_timelike
    have ht_pos : 0 < B t t := by linarith
    exact ⟨t, ht_pos, fun v hv hnv ↦ (eq_zero_of_mem_causalFuture_of_neg_mem (B :=
      B)) hL ht_pos hv hnv⟩
  · rintro ⟨t, ht, hprop⟩
    have ht_ne : t ≠ 0 := fun ht0 ↦ by simp [ht0] at ht
    refine ⟨hSymm, ℝ ∙ t, B.orthogonal (ℝ ∙ t), B.isCompl_span_singleton_orthogonal ht.ne',
      ⟨t, ht_ne, rfl⟩, ?_, ?_⟩
    · intro x hx hx_ne
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hc : c ≠ 0 := fun hc0 ↦ hx_ne (by simp [hc0])
      rw [smul_left, smul_right, ← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc) ht
    · intro w hw hw_ne
      rw [mem_orthogonal_span_singleton_iff hSymm] at hw
      by_contra h_not_neg
      push Not at h_not_neg
      exact hw_ne (hprop w ⟨h_not_neg, by linarith⟩ ⟨by simpa using h_not_neg, by simp [hw]⟩)

theorem isLorentzian_iff_exists_causalFuture_inter_neg_eq_singleton {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) :
    (IsLorentzian B) ↔ ∃ t : V, 0 < B t t ∧ (causalFuture B) t ∩ -(causalFuture B) t = {0} := by
  rw [(isLorentzian_iff_exists_proper_causalFuture (B := B)) hSymm]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h v hv hnv ↦ ?_⟩
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_neg, Set.mem_singleton_iff]
    refine ⟨fun ⟨hv, hnv⟩ ↦ h v hv hnv, ?_⟩
    rintro rfl
    exact ⟨(zero_mem_causalFuture (B := B)) t, by simp⟩
  · exact Set.mem_singleton_iff.mp (h ▸ ⟨hv, hnv⟩)

theorem isLorentzian_iff_exists_causalFuture_inter_causalPast_eq_singleton {B : BilinForm ℝ V}
    (hSymm : B.IsSymm) :
    (IsLorentzian B) ↔ ∃ t : V, 0 < B t t ∧ (causalFuture B) t ∩ (causalPast (B := B)) t = {0} := by
  simp_rw [← (neg_causalFuture B)]
  exact (isLorentzian_iff_exists_causalFuture_inter_neg_eq_singleton (B := B)) hSymm

/-- The causal dual `S* = {v ∈ C(V) | ∀ x ∈ S, 0 ≤ B v x}` of a subset `S ⊆ V`. -/
def causalDual (B : BilinForm ℝ V) (S : Set V) : Set V :=
  {v ∈ (causalSet (B := B)) | ∀ x ∈ S, 0 ≤ B v x}

theorem causalDual_def (B : BilinForm ℝ V) (S : Set V) :
    (causalDual B) S = {v ∈ (causalSet (B := B)) | ∀ x ∈ S, 0 ≤ B v x} := rfl
@[simp, grind =]
theorem mem_causalDual_iff {B : BilinForm ℝ V} {S : Set V} {v : V} :
    v ∈ (causalDual B) S ↔ v ∈ (causalSet (B := B)) ∧ ∀ x ∈ S, 0 ≤ B v x := Iff.rfl
/-- A subset `S ⊆ V` is *causally self-dual* if `S = B.causalDual S`. -/
def IsCausalSelfDual (B : BilinForm ℝ V) (S : Set V) : Prop := S = (causalDual B) S

theorem isCausalSelfDual_def (B : BilinForm ℝ V) (S : Set V) :
    (IsCausalSelfDual B) S = (S = (causalDual B) S) := rfl
@[simp, grind =]
theorem isCausalSelfDual_iff {B : BilinForm ℝ V} {S : Set V} :
    (IsCausalSelfDual B) S ↔ S = (causalDual B) S := Iff.rfl
theorem subset_causalDual_of_subset_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {t : V} (ht : 0 < B t t) {S : Set V} (hS : S ⊆ (causalFuture B) t) :
    S ⊆ (causalDual B) S := fun _ hv ↦
  ⟨(hS hv).1, fun _ hx ↦ (apply_nonneg_of_mem_causalFuture (B := B)) hL ht (hS hv) (hS hx)⟩

/-- Characterization of a future cone as the full nonnegative polar in `V`: a vector `v : V` has
nonnegative Lorentzian pairing with every `x ∈ (causalFuture B) t` (`0 < B t t`) if and only if
`v ∈ (causalFuture B) t` (causalness `0 ≤ B v v` holds automatically). -/
theorem setOf_forall_apply_nonneg_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) :
    {v : V | ∀ x ∈ (causalFuture B) t, 0 ≤ B v x} = (causalFuture B) t := by
  obtain ⟨t₀, ht₀, hF⟩ := unit_timelike_of_pos ht
  rw [← hF]
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hv ↦ ?_, fun hv x hx ↦ (apply_nonneg_of_mem_causalFuture (B :=
    B)) hL (by linarith) hv hx⟩
  have hvt₀ : 0 ≤ B v t₀ := hv t₀ ((self_mem_causalFuture (B := B)) (by linarith))
  refine ⟨?_, hvt₀⟩
  rw [mem_causalSet_iff]
  by_contra hvv_neg
  push Not at hvv_neg
  let r : ℝ := (wickNorm B) hL ht₀ ((spaceProj B) t₀ v)
  have hexp := (bilin_eq_timeCoord_add_spaceProj (B := B)) hL.isSymm ht₀ v v
  have hwsq := (wickNorm_spaceProj_sq B) hL ht₀ v
  have hr_sq : (timeCoord B) t₀ v ^ 2 < r ^ 2 := by dsimp [r]; nlinarith
  have hr_nn : 0 ≤ r := (wickNorm_nonneg B) hL ht₀ _
  have ha_nn : 0 ≤ (timeCoord B) t₀ v := hvt₀
  have ha_lt_r : (timeCoord B) t₀ v < r := by nlinarith
  have hr_pos : 0 < r := lt_of_le_of_lt ha_nn ha_lt_r
  let w' : V := r⁻¹ • (spaceProj B) t₀ v
  have hw't₀ : B w' t₀ = 0 := (mem_orthogonal_span_singleton_iff hL.isSymm).mp
    (Submodule.smul_mem _ _ ((spaceProj_mem_orthogonal (B := B)) hL.isSymm ht₀ v))
  have ht₀w' : B t₀ w' = 0 := hL.isSymm.eq w' t₀ ▸ hw't₀
  have hw'w' : B w' w' = -1 := by
    dsimp [w']
    rw [smul_left, smul_right, ← mul_assoc, ← sq, inv_pow, ← neg_eq_iff_eq_neg,
      ← mul_neg, ← hwsq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')
  let x : V := t₀ + w'
  have hx_mem : x ∈ (causalFuture B) t₀ := by
    refine ⟨?_, by dsimp [x]; simp only [add_left, ht₀, hw't₀]; linarith⟩
    rw [mem_causalSet_iff]; dsimp [x]
    simp only [add_left, add_right, ht₀, hw't₀, ht₀w', hw'w']; linarith
  have hvx_nonneg : 0 ≤ B v x := hv x hx_mem
  have hvx_eq : B v x = (timeCoord B) t₀ v - r := by
    conv_lhs => rw [← (timeCoord_add_spaceProj B) t₀ v]
    dsimp [x, w']
    have hwvt₀ : B ((spaceProj B) t₀ v) t₀ = 0 := (timeCoord_spaceProj (B := B)) ht₀ v
    have ht₀wv : B t₀ ((spaceProj B) t₀ v) = 0 := hL.isSymm.eq _ _ ▸ hwvt₀
    simp only [add_left, add_right, smul_left, smul_right, ht₀, ht₀wv, hwvt₀]
    have hbwv : B ((spaceProj B) t₀ v) ((spaceProj B) t₀ v) = -(r ^ 2) := by
      dsimp [r]; linarith [hwsq]
    rw [hbwv]; field_simp [hr_pos.ne']; ring
  linarith

/-- Every future cone `B.causalFuture t` (`0 < B t t`) in a Lorentzian space is causally
self-dual (`F = F*`). -/
theorem isCausalSelfDual_causalFuture {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t : V}
    (ht : 0 < B t t) : (IsCausalSelfDual B) ((causalFuture B) t) := by
  rw [isCausalSelfDual_iff]
  refine Set.Subset.antisymm ((subset_causalDual_of_subset_causalFuture (B :=
    B)) hL ht Set.Subset.rfl)
    fun v hv ↦ ?_
  rw [← (setOf_forall_apply_nonneg_causalFuture (B := B)) hL ht]
  exact hv.2

/-! ### Lorentz–Hilbert spaces, Lorentz reflections, Krein decomposition, and examples -/

/-- A real bilinear form `B` on `V` makes `(V, B)` a *Lorentz–Hilbert space* if `B` is Lorentzian
and `V` is complete with respect to the Wick-rotation uniformity in some Lorentz decomposition. -/
def IsLorentzHilbert (B : BilinForm ℝ V) : Prop :=
  ∃ (hL : (IsLorentzian B)) (t : V) (ht : B t t = 1), @CompleteSpace V ((wickUniformSpace B) hL ht)

theorem isLorentzHilbert_def (B : BilinForm ℝ V) :
    (IsLorentzHilbert B) =
      ∃ (hL : (IsLorentzian B)) (t : V) (ht : B t t = 1),
        @CompleteSpace V ((wickUniformSpace B) hL ht) := rfl
@[simp, grind =]
theorem isLorentzHilbert_iff {B : BilinForm ℝ V} :
    (IsLorentzHilbert B) ↔
      ∃ (hL : (IsLorentzian B)) (t : V) (ht : B t t = 1),
        @CompleteSpace V ((wickUniformSpace B) hL ht) := Iff.rfl
/-- Every Lorentz–Hilbert space is Lorentzian. -/
theorem IsLorentzHilbert.isLorentzian {B : BilinForm ℝ V} (hLH : (IsLorentzHilbert B)) :
    (IsLorentzian B) := hLH.choose

private theorem householder_axis_self_ne_zero {B : BilinForm ℝ V} (hL : (IsLorentzian B))
    {t₁ t₂' : V} (ht₁ : B t₁ t₁ = 1) (ht₂' : B t₂' t₂' = 1) (h12 : 0 ≤ B t₁ t₂')
    (hu : t₁ - t₂' ≠ 0) : B (t₁ - t₂') (t₁ - t₂') ≠ 0 := by
  intro h0
  have ht₁_pos : 0 < B t₁ t₁ := by linarith
  have ht₁_mem : t₁ ∈ (causalFuture B) t₁ := (self_mem_causalFuture (B := B)) ht₁_pos.le
  have ht₂'_mem : t₂' ∈ (causalFuture B) t₁ :=
    ⟨by rw [mem_causalSet_iff, ht₂']; norm_num, hL.isSymm.eq t₂' t₁ ▸ h12⟩
  have h12_eq1 : B t₁ t₂' = 1 := by
    simp only [sub_left, sub_right, ht₁, ht₂', hL.isSymm.eq t₂' t₁] at h0; linarith
  have hcs_eq : B t₁ t₂' = (causalNorm B) t₁ * (causalNorm B) t₂' := by
    simp [causalNorm_def, ht₁, ht₂', h12_eq1]
  rcases ((apply_eq_causalNorm_mul_iff_of_mem_causalFuture (B := B)) hL ht₁_pos ht₁_mem ht₂'_mem).mp
    hcs_eq with ⟨c, hc, hcol⟩ | ⟨c, hc, hcol⟩
  · have hB : B t₁ t₁ = B (c • t₂') (c • t₂') := congrArg (fun x ↦ B x x) hcol
    rw [ht₁, smul_left, smul_right, ht₂', mul_one, ← sq] at hB
    have hc1 : c = 1 := by nlinarith
    exact hu (sub_eq_zero.mpr (by simpa [hc1] using hcol))
  · have hB : B t₂' t₂' = B (c • t₁) (c • t₁) := congrArg (fun x ↦ B x x) hcol
    rw [ht₂', smul_left, smul_right, ht₁, mul_one, ← sq] at hB
    have hc1 : c = 1 := by nlinarith
    exact hu (sub_eq_zero.mpr (by simpa [hc1] using hcol.symm))

private theorem householder_map_involutive {B : BilinForm ℝ V} {u : V} (hu : u = 0 ∨ B u u ≠ 0)
    (v : V) :
    let f : V →ₗ[ℝ] V := LinearMap.id - ((2 / B u u) • B.flip u).smulRight u
    f (f v) = v := by
  intro f
  change (v - ((2 / B u u) • B v u) • u) -
    ((2 / B u u) • B (v - ((2 / B u u) • B v u) • u) u) • u = v
  rcases hu with rfl | hBuu
  · simp
  · simp only [smul_eq_mul, sub_left, smul_left]
    have hcoeff : 2 / B u u * (B v u - 2 / B u u * B v u * B u u) = -(2 / B u u * B v u) := by
      field_simp [hBuu]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem householder_axis_or {B : BilinForm ℝ V} (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) :
    let u : V := t₁ - @ite V (0 ≤ B t₁ t₂) (Classical.propDecidable _) t₂ (-t₂)
    u = 0 ∨ B u u ≠ 0 := by
  intro u
  by_cases hu : u = 0
  · exact Or.inl hu
  · refine Or.inr (householder_axis_self_ne_zero hL ht₁ ?_ ?_ hu)
    · split_ifs <;> simp [ht₂]
    · split_ifs with h
      · exact h
      · simp only [neg_right]; linarith

/-- Explicit Householder Lorentz reflection mapping a unit timelike vector `t₁` to
`if 0 ≤ B t₁ t₂ then t₂ else -t₂` while preserving `B`, `wickBilin`, and `wickNorm`. -/
noncomputable def lorentzReflection (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) : V ≃ₗ[ℝ] V :=
  let u : V := t₁ - @ite V (0 ≤ B t₁ t₂) (Classical.propDecidable _) t₂ (-t₂)
  let f : V →ₗ[ℝ] V := LinearMap.id - ((2 / B u u) • B.flip u).smulRight u
  { toLinearMap := f
    invFun := f
    left_inv := by exact householder_map_involutive (householder_axis_or hL ht₁ ht₂)
    right_inv := by exact householder_map_involutive (householder_axis_or hL ht₁ ht₂) }

theorem lorentzReflection_involutive (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) (v : V) :
    (lorentzReflection B) hL ht₁ ht₂ ((lorentzReflection B) hL ht₁ ht₂ v) = v :=
  ((lorentzReflection B) hL ht₁ ht₂).left_inv v
@[simp] theorem lorentzReflection_symm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) :
    ((lorentzReflection B) hL ht₁ ht₂).symm = (lorentzReflection B) hL ht₁ ht₂ := by
  ext; rfl

private theorem householder_map_bilin {B : BilinForm ℝ V} (hSymm : B.IsSymm) {u : V}
    (hu : u = 0 ∨ B u u ≠ 0) (v w : V) :
    let f : V →ₗ[ℝ] V := LinearMap.id - ((2 / B u u) • B.flip u).smulRight u
    B (f v) (f w) = B v w := by
  intro f
  change B (v - ((2 / B u u) • B v u) • u) (w - ((2 / B u u) • B w u) • u) = B v w
  rcases hu with rfl | hBuu
  · simp
  · simp only [smul_eq_mul, sub_left, sub_right, smul_left, smul_right, hSymm.eq u w]
    field_simp [hBuu]; ring

/-- The Householder Lorentz reflection preserves the Lorentzian bilinear form `B`. -/
@[simp]
theorem apply_lorentzReflection (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) (v w : V) :
    B ((lorentzReflection B) hL ht₁ ht₂ v) ((lorentzReflection B) hL ht₁ ht₂ w) = B v w :=
  householder_map_bilin hL.isSymm (householder_axis_or hL ht₁ ht₂) v w

private theorem householder_map_self {B : BilinForm ℝ V} (hSymm : B.IsSymm) {t₁ t₂' : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂' : B t₂' t₂' = 1) (hu : t₁ - t₂' = 0 ∨ B (t₁ - t₂') (t₁ - t₂') ≠ 0) :
    let u : V := t₁ - t₂'
    ((LinearMap.id - ((2 / B u u) • B.flip u).smulRight u : V →ₗ[ℝ] V)) t₁ = t₂' := by
  intro u
  change t₁ - ((2 / B u u) • B t₁ u) • u = t₂'
  rcases hu with hu0 | hBuu
  · have heq : t₁ = t₂' := sub_eq_zero.mp hu0
    have hu0' : u = 0 := hu0
    rw [hu0', smul_zero, sub_zero, heq]
  · simp only [smul_eq_mul]
    have h2tu : 2 * B t₁ u = B u u := by
      dsimp [u]; simp only [sub_left, sub_right, ht₁, ht₂', hSymm.eq t₂' t₁]; ring
    have h1 : 2 / B u u * B t₁ u = 1 := by rw [div_mul_eq_mul_div, h2tu, div_self hBuu]
    rw [h1, one_smul]; dsimp [u]; abel

/-- The Householder Lorentz reflection sends `t₁` to `t₂` if `0 ≤ B t₁ t₂` and `-t₂` otherwise. -/
theorem lorentzReflection_self (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) [Decidable (0 ≤ B t₁ t₂)] :
    (lorentzReflection B) hL ht₁ ht₂ t₁ = if 0 ≤ B t₁ t₂ then t₂ else -t₂ := by
  have hite : (if 0 ≤ B t₁ t₂ then t₂ else -t₂) =
      @ite V (0 ≤ B t₁ t₂) (Classical.propDecidable _) t₂ (-t₂) := by congr
  rw [hite]
  refine householder_map_self hL.isSymm ht₁ ?_ (householder_axis_or hL ht₁ ht₂)
  split_ifs <;> simp [ht₂]

/-- `B.lorentzReflection hL ht₁ ht₂` intertwines `B.wickBilin t₁` and `B.wickBilin t₂`. -/
@[simp]
theorem wickBilin_lorentzReflection (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) (v w : V) :
    (wickBilin B) t₂ ((lorentzReflection B) hL ht₁ ht₂ v) ((lorentzReflection B) hL ht₁ ht₂ w) =
      (wickBilin B) t₁ v w := by
  classical
  let L := (lorentzReflection B) hL ht₁ ht₂
  let t₂' : V := if 0 ≤ B t₁ t₂ then t₂ else -t₂
  have hLt₁ : L t₁ = t₂' := (lorentzReflection_self B) hL ht₁ ht₂
  have ht₂'1 : B t₂' t₂' = 1 := by dsimp [t₂']; split_ifs <;> simp [ht₂]
  have hwick_eq : (wickBilin B) t₂ = (wickBilin B) t₂' := by dsimp [t₂']; split_ifs <;> simp
  rw [hwick_eq, (wickBilin_eq_two_mul_sub (B := B)) hL.isSymm ht₂'1 (L v) (L w), ← hLt₁,
    (apply_lorentzReflection B) hL ht₁ ht₂ v t₁, (apply_lorentzReflection B) hL ht₁ ht₂ w t₁,
    (apply_lorentzReflection B) hL ht₁ ht₂ v w,
    ← (wickBilin_eq_two_mul_sub (B := B)) hL.isSymm ht₁ v w]

/-- `B.lorentzReflection hL ht₁ ht₂` is an isometric isomorphism from `(V, B.wickNorm hL ht₁)`
onto `(V, (wickNorm B) hL ht₂)`. -/
@[simp]
theorem wickNorm_lorentzReflection (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) (v : V) :
    (wickNorm B) hL ht₂ ((lorentzReflection B) hL ht₁ ht₂ v) = (wickNorm B) hL ht₁ v := by
  rw [wickNorm_apply, wickNorm_apply, (wickBilin_lorentzReflection B) hL ht₁ ht₂ v v]

/-- Quantitative equivalence of Wick norms on `id_V` for any two unit timelike vectors `t₁, t₂`. -/
theorem wickNorm_le_mul_wickNorm (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) (v : V) :
    (wickNorm B) hL ht₂ v ≤ √(2 * (wickNorm B) hL ht₁ t₂ ^ 2 + 1) * (wickNorm B) hL ht₁ v := by
  have hvt₂ := mul_self_le_mul_self (abs_nonneg _) ((abs_apply_le_wickNorm_mul B) hL ht₁ v t₂)
  have hvv := (abs_apply_le_wickNorm_mul B) hL ht₁ v v
  have hc_nn : 0 ≤ 2 * (wickNorm B) hL ht₁ t₂ ^ 2 + 1 := by positivity
  have hsq : (wickNorm B) hL ht₂ v ^ 2 ≤
      (√(2 * (wickNorm B) hL ht₁ t₂ ^ 2 + 1) * (wickNorm B) hL ht₁ v) ^ 2 := by
    rw [wickNorm_sq, (wickBilin_eq_two_mul_sub (B :=
      B)) hL.isSymm ht₂ v v, mul_pow, Real.sq_sqrt hc_nn]
    nlinarith [sq_abs (B v t₂), neg_le_abs (B v v)]
  nlinarith [(wickNorm_nonneg B) hL ht₂ v,
    mul_nonneg (Real.sqrt_nonneg (2 * (wickNorm B) hL ht₁ t₂ ^ 2 +
      1)) ((wickNorm_nonneg B) hL ht₁ v)]

private theorem wickUniformSpace_le (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) :
    (wickUniformSpace B) hL ht₁ ≤ (wickUniformSpace B) hL ht₂ := by
  let g₁ := (wickNormedAddCommGroup B) hL ht₁
  let g₂ := (wickNormedAddCommGroup B) hL ht₂
  let C : ℝ := √(2 * (wickNorm B) hL ht₁ t₂ ^ 2 + 1)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  change 𝓤[g₁.toUniformSpace] ≤ 𝓤[g₂.toUniformSpace]
  rw [(@Metric.uniformity_basis_dist V g₁.toPseudoMetricSpace).le_basis_iff
    (@Metric.uniformity_basis_dist V g₂.toPseudoMetricSpace)]
  refine fun ε hε ↦ ⟨ε / C, div_pos hε hC, fun p hp ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hp ⊢
  rw [@dist_eq_norm V (@NormedAddCommGroup.toSeminormedAddCommGroup V g₁)] at hp
  rw [@dist_eq_norm V (@NormedAddCommGroup.toSeminormedAddCommGroup V g₂)]
  have hlt := mul_lt_mul_of_pos_left hp hC
  rw [mul_div_cancel₀ _ hC.ne'] at hlt
  exact lt_of_le_of_lt ((wickNorm_le_mul_wickNorm B) hL ht₁ ht₂ (p.1 - p.2)) hlt

/-- Any two unit timelike vectors induce the exact same `UniformSpace V` via Wick rotation. -/
theorem wickUniformSpace_eq (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) :
    (wickUniformSpace B) hL ht₁ = (wickUniformSpace B) hL ht₂ :=
  le_antisymm ((wickUniformSpace_le B) hL ht₁ ht₂) ((wickUniformSpace_le B) hL ht₂ ht₁)

/-- Any two unit timelike vectors induce the exact same `TopologicalSpace V` via Wick rotation. -/
theorem wickTopology_eq (B : BilinForm ℝ V) (hL : (IsLorentzian B)) {t₁ t₂ : V}
    (ht₁ : B t₁ t₁ = 1) (ht₂ : B t₂ t₂ = 1) :
    (wickTopology B) hL ht₁ = (wickTopology B) hL ht₂ := by
  rw [wickTopology, wickTopology, (wickUniformSpace_eq B) hL ht₁ ht₂]

/-- Independence of choice of Lorentz decomposition in the definition of Lorentz–Hilbert space. -/
theorem isLorentzHilbert_iff_forall {B : BilinForm ℝ V} :
    (IsLorentzHilbert B) ↔
      (IsLorentzian B) ∧ ∀ (hL : (IsLorentzian B)) (t : V) (ht : B t t = 1),
        @CompleteSpace V ((wickUniformSpace B) hL ht) := by
  refine ⟨fun ⟨hL₀, t₀, ht₀, hComp₀⟩ ↦ ⟨hL₀, fun hL t ht ↦ ?_⟩, fun ⟨hL, hall⟩ ↦ ?_⟩
  · rwa [(wickUniformSpace_eq B) hL ht ht₀]
  · obtain ⟨t, ht⟩ := hL.exists_unit_timelike
    exact ⟨hL, t, ht, hall hL t ht⟩

private theorem uc_of_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (h : ∀ x y, ‖f x - f y‖ ≤ ‖x - y‖) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  refine fun ε hε ↦ ⟨ε, hε, fun {x y} hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  exact lt_of_le_of_lt (h x y) hxy

private theorem completeSpace_iff_subspace_of_split {E : Type*} [NormedAddCommGroup E]
    (p : E → Prop) (h0 : p 0) (α : E → ℝ) (P : E → E) (hp : ∀ x, p (P x)) (ι : ℝ → E)
    (hleft : ∀ x, ι (α x) + P x = x) (hright₁ : ∀ a y, p y → α (ι a + y) = a)
    (hright₂ : ∀ a y, p y → P (ι a + y) = y)
    (hα : ∀ x y, |α x - α y| ≤ ‖x - y‖) (hP : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖)
    (hι : ∀ a b, ‖ι a - ι b‖ ≤ |a - b|) :
    CompleteSpace E ↔ CompleteSpace {x : E // p x} := by
  have huc_α : UniformContinuous α := uc_of_norm_sub_le α hα
  have huc_P : UniformContinuous P := uc_of_norm_sub_le P hP
  have huc_ι : UniformContinuous ι := uc_of_norm_sub_le ι hι
  let ue : E ≃ᵤ ℝ × {x : E // p x} :=
    { toFun := fun x ↦ (α x, ⟨P x, hp x⟩)
      invFun := fun q ↦ ι q.1 + q.2.1
      left_inv := hleft
      right_inv := fun ⟨a, y, hy⟩ ↦ Prod.ext (hright₁ a y hy) (Subtype.ext (hright₂ a y hy))
      uniformContinuous_toFun := huc_α.prodMk (huc_P.subtype_mk hp)
      uniformContinuous_invFun :=
        (huc_ι.comp uniformContinuous_fst).add (uniformContinuous_subtype_val.comp
          uniformContinuous_snd) }
  have hne : Nonempty {x : E // p x} := ⟨⟨0, h0⟩⟩
  rw [ue.completeSpace_iff, completeSpace_prod_of_nonempty]
  exact and_iff_right inferInstance

private theorem completeSpace_subspace_of_retract {E F : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [NormedAddCommGroup F] (p : F → Prop) (j : E → F) (hj : ∀ x, p (j x))
    (r : F → E) (hleft : ∀ x, r (j x) = x) (hright : ∀ y, p y → j (r y) = y)
    (huc_j : ∀ x y, ‖j x - j y‖ ≤ ‖x - y‖) (huc_r : ∀ x y, ‖r x - r y‖ ≤ ‖x - y‖) :
    CompleteSpace {y : F // p y} := by
  let ue : E ≃ᵤ {y : F // p y} :=
    { toFun := fun x ↦ ⟨j x, hj x⟩
      invFun := fun y ↦ r y.1
      left_inv := hleft
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (hright y hy)
      uniformContinuous_toFun := (uc_of_norm_sub_le j huc_j).subtype_mk hj
      uniformContinuous_invFun := (uc_of_norm_sub_le r huc_r).comp uniformContinuous_subtype_val }
  exact ue.completeSpace_iff.mp inferInstance

/-- Completeness of `(V, B.wickUniformSpace hL ht)` is equivalent to completeness of its orthogonal
spatial complement `B.orthogonal (ℝ ∙ t)` under the subspace uniformity. -/
theorem completeSpace_wickUniformSpace_iff_orthogonal (B : BilinForm ℝ V) (hL : (IsLorentzian B))
    {t : V} (ht : B t t = 1) :
    @CompleteSpace V ((wickUniformSpace B) hL ht) ↔
      @CompleteSpace (B.orthogonal (ℝ ∙ t)) (((wickUniformSpace B) hL ht).comap Subtype.val) := by
  refine @completeSpace_iff_subspace_of_split V ((wickNormedAddCommGroup B) hL ht)
    (· ∈ B.orthogonal (ℝ ∙ t)) (B.orthogonal (ℝ ∙ t)).zero_mem ((timeCoord B) t) ((spaceProj B) t)
    ((spaceProj_mem_orthogonal (B :=
      B)) hL.isSymm ht) (fun a ↦ a • t) ((timeCoord_add_spaceProj B) t)
    (fun a y hy ↦ by simp [timeCoord_add, (timeCoord_self (B := B)) ht,
      (timeCoord_eq_zero_of_mem_orthogonal (B := B)) hL.isSymm hy])
    (fun a y hy ↦ by simp [spaceProj_add, (spaceProj_self (B := B)) ht,
      (spaceProj_eq_self_of_mem_orthogonal (B := B)) hL.isSymm hy])
    (fun x y ↦ ?_) (fun x y ↦ ?_) (fun a b ↦ ?_)
  · change |(timeCoord B) t x - (timeCoord B) t y| ≤ (wickNorm B) hL ht (x - y)
    rw [← (timeCoord_sub B)]
    have hpyth := (wickNorm_sq_eq_timeCoord_sq_add_spaceProj_sq B) hL ht (x - y)
    have hsq : |(timeCoord B) t (x - y)| ^ 2 ≤ (wickNorm B) hL ht (x - y) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg ((wickNorm B) hL ht ((spaceProj B) t (x - y)))]
    nlinarith [(wickNorm_nonneg B) hL ht (x - y), abs_nonneg ((timeCoord B) t (x - y))]
  · change (wickNorm B) hL ht ((spaceProj B) t x - (spaceProj B) t y) ≤ (wickNorm B) hL ht (x - y)
    rw [← (spaceProj_sub B)]
    have hpyth := (wickNorm_sq_eq_timeCoord_sq_add_spaceProj_sq B) hL ht (x - y)
    nlinarith [sq_nonneg ((timeCoord B) t (x - y)), (wickNorm_nonneg B) hL ht (x - y),
      (wickNorm_nonneg B) hL ht ((spaceProj B) t (x - y))]
  · change (wickNorm B) hL ht (a • t - b • t) ≤ |a - b|
    rw [← sub_smul, map_smul_eq_mul, Real.norm_eq_abs, (wickNorm_self B) hL ht, mul_one]

/-- Krein-space decomposition: every Lorentz–Hilbert space admits an orthogonal direct-sum
decomposition `V = V₊ ⊕ V₋` (`V₊ = ℝ ∙ t`, `V₋ = B.orthogonal (ℝ ∙ t)`) where `(V₊, B|_{V₊})` and
`(V₋, -B|_{V₋})` are both complete positive-definite real inner product spaces. -/
theorem IsLorentzHilbert.exists_krein_decomposition {B : BilinForm ℝ V}
    (hLH : (IsLorentzHilbert B)) :
    ∃ Vpos Vneg : Submodule ℝ V,
      IsCompl Vpos Vneg ∧
      (∀ x ∈ Vpos, ∀ y ∈ Vneg, B x y = 0) ∧
      ∃ (nPos : NormedAddCommGroup Vpos)
        (ipPos : @InnerProductSpace ℝ Vpos _ nPos.toSeminormedAddCommGroup)
        (nNeg : NormedAddCommGroup Vneg)
        (ipNeg : @InnerProductSpace ℝ Vneg _ nNeg.toSeminormedAddCommGroup),
        (∀ x y : Vpos, @inner ℝ Vpos ipPos.toInner x y = B x y) ∧
        (∀ x y : Vneg, @inner ℝ Vneg ipNeg.toInner x y = -B x y) ∧
        @CompleteSpace Vpos nPos.toUniformSpace ∧
        @CompleteSpace Vneg nNeg.toUniformSpace := by
  obtain ⟨hL, t, ht, hComp⟩ := hLH
  let Vpos : Submodule ℝ V := ℝ ∙ t
  let Vneg : Submodule ℝ V := B.orthogonal (ℝ ∙ t)
  refine ⟨Vpos, Vneg, hL.isCompl_span_orthogonal (by linarith), fun x hx y hy ↦ hy x hx, ?_⟩
  let ngV : NormedAddCommGroup V := (wickNormedAddCommGroup B) hL ht
  let nPos : NormedAddCommGroup Vpos := @Submodule.normedAddCommGroup ℝ V _ ngV _ Vpos
  let nNeg : NormedAddCommGroup Vneg := @Submodule.normedAddCommGroup ℝ V _ ngV _ Vneg
  let nsPos : @NormedSpace ℝ Vpos _ nPos.toSeminormedAddCommGroup :=
    { norm_smul_le := fun r x ↦ le_of_eq (map_smul_eq_mul ((wickNorm B) hL ht) r x.1) }
  let nsNeg : @NormedSpace ℝ Vneg _ nNeg.toSeminormedAddCommGroup :=
    { norm_smul_le := fun r x ↦ le_of_eq (map_smul_eq_mul ((wickNorm B) hL ht) r x.1) }
  let ipPos : @InnerProductSpace ℝ Vpos _ nPos.toSeminormedAddCommGroup :=
    { toNormedSpace := nsPos
      inner := fun x y ↦ B x.1 y.1
      norm_sq_eq_re_inner := fun ⟨_, hx⟩ ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change (wickNorm B) hL ht (a • t) ^ 2 = B (a • t) (a • t)
        rw [wickNorm_sq, wickBilin_apply, spaceProj_smul, (spaceProj_self (B := B)) ht, smul_zero,
          zero_left, sub_zero, timeCoord_smul, (timeCoord_self (B :=
            B)) ht, smul_left, smul_right, ht]
        ring
      conj_inner_symm := fun x y ↦ by simpa using hL.isSymm.eq y.1 x.1
      add_left := fun x y z ↦ LinearMap.map_add₂ B x.1 y.1 z.1
      smul_left := fun x y r ↦ by simp }
  let ipNeg : @InnerProductSpace ℝ Vneg _ nNeg.toSeminormedAddCommGroup :=
    { toNormedSpace := nsNeg
      inner := fun x y ↦ -B x.1 y.1
      norm_sq_eq_re_inner := fun ⟨x, hx⟩ ↦ by
        change (wickNorm B) hL ht x ^ 2 = -B x x
        rw [wickNorm_sq, wickBilin_apply, (timeCoord_eq_zero_of_mem_orthogonal (B :=
          B)) hL.isSymm hx,
          (spaceProj_eq_self_of_mem_orthogonal (B := B)) hL.isSymm hx, zero_mul, zero_sub]
      conj_inner_symm := fun x y ↦ by simpa using congrArg Neg.neg (hL.isSymm.eq y.1 x.1)
      add_left := fun x y z ↦ by simp; ring
      smul_left := fun x y r ↦ by simp }
  refine ⟨nPos, ipPos, nNeg, ipNeg, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_,
    ((completeSpace_wickUniformSpace_iff_orthogonal B) hL ht).mp hComp⟩
  refine @completeSpace_subspace_of_retract ℝ V _ _ ngV (· ∈ Vpos) (fun a ↦ a • t)
    (fun a ↦ Submodule.smul_mem _ a (Submodule.mem_span_singleton_self t)) ((timeCoord B) t)
    (fun a ↦ by simp [(timeCoord_self (B := B)) ht])
    (fun y hy ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy; simp [(timeCoord_self (B := B)) ht])
    (fun a b ↦ ?_) (fun x y ↦ ?_)
  · change (wickNorm B) hL ht (a • t - b • t) ≤ |a - b|
    rw [← sub_smul, map_smul_eq_mul, Real.norm_eq_abs, (wickNorm_self B) hL ht, mul_one]
  · change |(timeCoord B) t x - (timeCoord B) t y| ≤ (wickNorm B) hL ht (x - y)
    rw [← (timeCoord_sub B)]
    have hpyth := (wickNorm_sq_eq_timeCoord_sq_add_spaceProj_sq B) hL ht (x - y)
    have hsq : |(timeCoord B) t (x - y)| ^ 2 ≤ (wickNorm B) hL ht (x - y) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg ((wickNorm B) hL ht ((spaceProj B) t (x - y)))]
    nlinarith [(wickNorm_nonneg B) hL ht (x - y), abs_nonneg ((timeCoord B) t (x - y))]
end Lorentzian

section MinkowskiProd
/-- Canonical Minkowski bilinear form `B((a₁, x₁), (a₂, x₂)) = a₁ * a₂ - ⟪x₁, x₂⟫_ℝ` on `ℝ × H`
for an arbitrary (possibly infinite-dimensional) real inner product space `H`. -/
noncomputable def minkowskiProd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    BilinForm ℝ (ℝ × H) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ H) (LinearMap.fst ℝ ℝ H) -
    (innerₗ H).compl₁₂ (LinearMap.snd ℝ ℝ H) (LinearMap.snd ℝ ℝ H)
@[simp]
theorem minkowskiProd_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : ℝ × H) : minkowskiProd H p q = p.1 * q.1 - inner ℝ p.2 q.2 := rfl
/-- For every real inner product space `H`, `minkowskiProd H` is Lorentzian on `ℝ × H`. -/
theorem isLorentzian_minkowskiProd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsLorentzian (minkowskiProd H) := by
  let e : ℝ × H := (1, 0)
  refine ⟨⟨fun p q ↦ by simp [mul_comm, real_inner_comm]⟩, ℝ ∙ e,
    LinearMap.ker (LinearMap.fst ℝ ℝ H), IsCompl.of_eq ?_ ?_,
    ⟨e, fun h ↦ one_ne_zero (congrArg Prod.fst h), rfl⟩, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro ⟨a, x⟩ ⟨h₁, h₂⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h₁
    have ha0 : a = 0 := h₂
    have hc0 : c = 0 := by simpa [e, ha0] using congrArg Prod.fst hc
    have hx0 : x = 0 := by simpa [e, hc0] using (congrArg Prod.snd hc).symm
    simp [ha0, hx0]
  · rw [eq_top_iff]
    rintro ⟨a, x⟩ _
    have hdecomp : (a, x) = a • e + ((0 : ℝ), x) := by ext <;> simp [e]
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e)) rfl
  · rintro _ hx hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hc : c ≠ 0 := fun hc0 ↦ hne (by simp [hc0])
    simp only [minkowskiProd_apply, e, Prod.smul_fst, smul_eq_mul, mul_one, Prod.smul_snd,
      smul_zero, inner_zero_right, sub_zero]
    exact mul_self_pos.mpr hc
  · rintro ⟨a, x⟩ ha hne
    have ha0 : a = 0 := ha
    have hx : x ≠ 0 := fun hx0 ↦ hne (Prod.ext ha0 hx0)
    simp [ha0, hx]

/-- For every real Hilbert space `H` (finite- or infinite-dimensional), `(ℝ × H, minkowskiProd H)`
is a Lorentz–Hilbert space. -/
theorem isLorentzHilbert_minkowskiProd (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsLorentzHilbert (minkowskiProd H) := by
  let B := minkowskiProd H
  have hL : (IsLorentzian B) := isLorentzian_minkowskiProd H
  let t : ℝ × H := (1, 0)
  have ht : B t t = 1 := by simp [B, t]
  refine ⟨hL, t, ht, ((completeSpace_wickUniformSpace_iff_orthogonal B) hL ht).mpr ?_⟩
  have hnormW : ∀ x : H, (wickNorm B) hL ht (0, x) = ‖x‖ := fun x ↦ by
    have htime : (timeCoord B) t (0, x) = 0 := by simp [timeCoord, B, t]
    have hspace : (spaceProj B) t (0, x) = (0, x) := by simp [spaceProj, B, t]
    rw [wickNorm_apply, wickBilin_apply, htime, hspace, zero_mul, zero_sub,
      minkowskiProd_apply, mul_zero, zero_sub, neg_neg, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg x)]
  refine @completeSpace_subspace_of_retract H (ℝ × H) _ _ ((wickNormedAddCommGroup B) hL ht)
    (· ∈ B.orthogonal (ℝ ∙ t)) (fun x ↦ (0, x))
    (fun x ↦ by rw [mem_orthogonal_span_singleton_iff hL.isSymm]; simp [B, t]) Prod.snd
    (fun _ ↦ rfl)
    (fun ⟨a, x⟩ hy ↦ by
      have ha0 : a = 0 := by simpa [B, t] using (mem_orthogonal_span_singleton_iff hL.isSymm).mp hy
      ext <;> simp [ha0])
    (fun x y ↦ ?_) (fun p q ↦ ?_)
  · change (wickNorm B) hL ht ((0, x) - (0, y)) ≤ ‖x - y‖
    have hsub : ((0 : ℝ), x) - (0, y) = (0, x - y) := by ext <;> simp
    rw [hsub, hnormW]
  · change ‖p.2 - q.2‖ ≤ (wickNorm B) hL ht (p - q)
    have hsp : (spaceProj B) t (p - q) = (0, p.2 - q.2) := by ext <;> simp [spaceProj, B, t]
    have hpyth := (wickNorm_sq_eq_timeCoord_sq_add_spaceProj_sq B) hL ht (p - q)
    rw [hsp, hnormW] at hpyth
    nlinarith [sq_nonneg ((timeCoord B) t (p - q)), norm_nonneg (p.2 - q.2),
      (wickNorm_nonneg B) hL ht (p - q)]

/-- Concrete infinite-dimensional Lorentz–Hilbert model on `ℝ × ℓ²(ℕ, ℝ)`. -/
theorem isLorentzHilbert_minkowskiProd_l2Nat :
    IsLorentzHilbert (minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  isLorentzHilbert_minkowskiProd (lp (fun _ : ℕ ↦ ℝ) 2)
end MinkowskiProd
end BilinForm

/-! ### Sequential forward and backward order completeness -/
/-- A topological preordered space `X` is *sequentially forward complete* if every monotone
sequence in `X` that is bounded above converges in `X`. -/
def IsSeqForwardComplete (X : Type*) [TopologicalSpace X] [Preorder X] : Prop :=
  ∀ u : ℕ → X, Monotone u → BddAbove (Set.range u) → ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x)
theorem isSeqForwardComplete_def (X : Type*) [TopologicalSpace X] [Preorder X] :
    IsSeqForwardComplete X = (∀ u : ℕ → X, Monotone u → BddAbove (Set.range u) →
      ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x)) := rfl
@[simp, grind =] theorem isSeqForwardComplete_iff {X : Type*} [TopologicalSpace X] [Preorder X] :
    IsSeqForwardComplete X ↔ ∀ u : ℕ → X, Monotone u → BddAbove (Set.range u) →
      ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x) := Iff.rfl
/-- A topological preordered space `X` is *sequentially backward complete* if every antitone
sequence in `X` that is bounded below converges in `X`. -/
def IsSeqBackwardComplete (X : Type*) [TopologicalSpace X] [Preorder X] : Prop :=
  ∀ u : ℕ → X, Antitone u → BddBelow (Set.range u) → ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x)
theorem isSeqBackwardComplete_def (X : Type*) [TopologicalSpace X] [Preorder X] :
    IsSeqBackwardComplete X = (∀ u : ℕ → X, Antitone u → BddBelow (Set.range u) →
      ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x)) := rfl
@[simp, grind =] theorem isSeqBackwardComplete_iff {X : Type*} [TopologicalSpace X] [Preorder X] :
    IsSeqBackwardComplete X ↔ ∀ u : ℕ → X, Antitone u → BddBelow (Set.range u) →
      ∃ x : X, Filter.Tendsto u Filter.atTop (nhds x) := Iff.rfl
/-- Sequential backward completeness of `X` is equivalent to sequential forward completeness of the
order dual `Xᵒᵈ`. -/
theorem isSeqBackwardComplete_iff_orderDual {X : Type*} [TopologicalSpace X] [Preorder X] :
    IsSeqBackwardComplete X ↔ IsSeqForwardComplete Xᵒᵈ := Iff.rfl
end Papers.arxiv_2508_17052
