module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed,
   "Improved and Refined Bohr-Type Inequalities for Slice Regular Functions over Octonions",
   arXiv:2507.01981v1, https://arxiv.org/abs/2507.01981v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01981.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Octonionic Slice Algebra, Splitting Lemma, and Background Bohr Theorems

Slice-algebraic foundations over $\mathbb{O} = \mathrm{CayleyDickson}(\mathbb{H})$: general
Splitting Lemma for an arbitrary splitting basis, stem-function recovery and uniqueness, slice
product, slice-preserving functions, slice conjugation, normal function, slice reciprocals,
closed-form identifications of the extremal M\"obius and Carath\'eodory families, and background
octonionic Bohr inequalities on $\mathbb{B}$ and $\Pi$.

## Main declarations

- `Papers.arxiv_2507_01981.IsSplittingBasis`,
  `Papers.arxiv_2507_01981.isSplittingBasis_imI_splittingFrame`,
  `Papers.arxiv_2507_01981.eq_sum_sliceEmbed_mul_of_isSplittingBasis`,
  `Papers.arxiv_2507_01981.splitting_lemma`: general splitting bases and Splitting Lemma.
- `Papers.arxiv_2507_01981.stemFst_eq_half_add`,
  `Papers.arxiv_2507_01981.stemSnd_eq_neg_half_mul_sub`,
  `Papers.arxiv_2507_01981.stemSnd_eq_of_im_ne_zero`,
  `Papers.arxiv_2507_01981.stemSnd_eq_zero_of_im_eq_zero`,
  `Papers.arxiv_2507_01981.stemPair_unique_of_inducedSliceFun_eqOn`: stem recovery & uniqueness.
- `Papers.arxiv_2507_01981.stemMulFst`, `Papers.arxiv_2507_01981.stemMulSnd`,
  `Papers.arxiv_2507_01981.IsStemPair.mul`, `Papers.arxiv_2507_01981.sliceProd`,
  `Papers.arxiv_2507_01981.IsSlicePreservingStem`,
  `Papers.arxiv_2507_01981.sliceProd_eq_mul_of_isSlicePreserving`,
  `Papers.arxiv_2507_01981.stemConjFst`, `Papers.arxiv_2507_01981.stemConjSnd`,
  `Papers.arxiv_2507_01981.IsStemPair.conj`, `Papers.arxiv_2507_01981.sliceConj`,
  `Papers.arxiv_2507_01981.sliceNormal`, `Papers.arxiv_2507_01981.sliceNormal_comm`,
  `Papers.arxiv_2507_01981.isSlicePreservingStem_normal`,
  `Papers.arxiv_2507_01981.sliceZeroSet`, `Papers.arxiv_2507_01981.sliceRecip`,
  `Papers.arxiv_2507_01981.sliceNormal_mul_sliceRecip`,
  `Papers.arxiv_2507_01981.sliceProd_recip_eq_one`,
  `Papers.arxiv_2507_01981.mul_sliceRecip_of_isSlicePreserving`: slice product, conjugation,
  normal function, zero set, and reciprocal cancellation off $\mathcal{Z}_{N(f)}$.
- `Papers.arxiv_2507_01981.sliceBallMobius_eq_inv_mul`,
  `Papers.arxiv_2507_01981.sliceBallMobius_eq_sliceProd_recip`,
  `Papers.arxiv_2507_01981.sliceHalfSpaceExtremal_eq_sub_mul_inv`,
  `Papers.arxiv_2507_01981.sliceHalfSpaceExtremal_eq_sub_sliceProd_recip`: extremal formulas.
- `Papers.arxiv_2507_01981.theoremB_bohr_octonion`, `Papers.arxiv_2507_01981.theoremB_sharp`,
  `Papers.arxiv_2507_01981.frontier_halfSpacePi`,
  `Papers.arxiv_2507_01981.infDist_frontier_halfSpacePi`,
  `Papers.arxiv_2507_01981.theoremF_halfSpace_bohr`: background Bohr theorems.

## Source correspondence

Corresponds to `P1-Octonion-Slice_-Aha-Aha-24-06-2025.tex`
(`arXiv:2507.01981v1`): Section 2.2 (stem recovery, Splitting Lemma, slice product, slice-preserving
functions, slice conjugate, normal function, zero set, slice reciprocal), Section 3, and Section
1 (Theorem B and Theorem F).

## Formalization Notes

None in this module; all results hold under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2507_01981

open Filter Metric Set Topology
open TauCeti (DivisionOctonionReal)
open TauCeti.DivisionOctonionReal
open TauCeti.CayleyDickson (add_fst inner_mul_mul_left inv_mul_cancel_left₀ left_alternative
  normSq one_fst real_inner_eq_re_mul_star self_add_star self_mul_star smul_fst star_mul_self
  trace trace_apply trace_mul_comm trace_mul_star_comm)
open scoped RealInnerProductSpace

/-! ### 1. General Splitting Basis and Splitting Lemma -/

section SplittingBasis

/-- A pair `(I, J)` with `I ∈ imaginaryUnitSphere` and `J : Fin 4 → DivisionOctonionReal` forms a
splitting basis of $\mathbb{O}$ when $J_0 = 1$, each $J_m$ has unit norm, and the four planes
$\mathbb{C}_I J_m = \mathrm{span}_{\mathbb{R}}\{J_m, I J_m\}$ are pairwise orthogonal. -/
def IsSplittingBasis (I : DivisionOctonionReal) (J : Fin 4 → DivisionOctonionReal) : Prop :=
  I ∈ imaginaryUnitSphere ∧ J 0 = 1 ∧ (∀ m : Fin 4, ‖J m‖ = 1) ∧
    ∀ m n : Fin 4, m ≠ n → ⟪J m, J n⟫ = 0 ∧ ⟪J m, I * J n⟫ = 0

/-- Definitional characterization of `IsSplittingBasis`. -/
@[simp, grind =]
theorem isSplittingBasis_iff {I : DivisionOctonionReal} {J : Fin 4 → DivisionOctonionReal} :
    IsSplittingBasis I J ↔
      I ∈ imaginaryUnitSphere ∧ J 0 = 1 ∧ (∀ m : Fin 4, ‖J m‖ = 1) ∧
        ∀ m n : Fin 4, m ≠ n → ⟪J m, J n⟫ = 0 ∧ ⟪J m, I * J n⟫ = 0 :=
  Iff.rfl

/-- The canonical quaternion unit $\mathbf{i} = \langle \langle 0, 1, 0, 0 \rangle, 0 \rangle$
together with the standard frame `splittingFrame` forms a splitting basis of $\mathbb{O}$. -/
theorem isSplittingBasis_imI_splittingFrame :
    IsSplittingBasis (⟨⟨0, 1, 0, 0⟩, 0⟩ : DivisionOctonionReal) splittingFrame := by
  refine ⟨imI_mem_imaginaryUnitSphere, splittingFrame_zero, norm_splittingFrame, ?_⟩
  intro m n hmn
  fin_cases m <;> fin_cases n
  all_goals first
    | exact absurd rfl hmn
    | constructor <;> (rw [real_inner_eq_re_mul_star]; simp)

private lemma inner_self_mul_eq_zero {I : DivisionOctonionReal}
    (hI : I ∈ imaginaryUnitSphere) (u : DivisionOctonionReal) : ⟪u, I * u⟫ = 0 := by
  have h1 : ⟪I * u, u⟫ = -⟪u, I * u⟫ := inner_left_mul_of_mem_imaginaryUnitSphere hI u u
  have h2 : ⟪I * u, u⟫ = ⟪u, I * u⟫ := real_inner_comm _ _
  linarith

/-- The eight vectors $\{J_m, I J_m\}_{m \in \mathrm{Fin}\,4}$ associated to a splitting basis
`(I, J)` form an orthonormal family in $\mathbb{O}$. -/
theorem orthonormal_of_isSplittingBasis {I : DivisionOctonionReal}
    {J : Fin 4 → DivisionOctonionReal} (hIJ : IsSplittingBasis I J) :
    Orthonormal ℝ (fun p : Fin 4 × Bool ↦ if p.2 then I * J p.1 else J p.1) := by
  rcases hIJ with ⟨hI, _, hnorm, horth⟩
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rcases p with ⟨m, _ | _⟩
    · exact hnorm m
    · simp only [↓reduceIte, norm_mul, hI.2, hnorm m, mul_one]
  · rcases p with ⟨m, b₁⟩
    rcases q with ⟨n, b₂⟩
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (horth m n fun h ↦ hpq (by simp [h])).1
    · by_cases hmn : m = n
      · subst hmn; exact inner_self_mul_eq_zero hI (J m)
      · exact (horth m n hmn).2
    · rw [inner_left_mul_of_mem_imaginaryUnitSphere hI]
      by_cases hmn : m = n
      · subst hmn; rw [inner_self_mul_eq_zero hI (J m), neg_zero]
      · rw [(horth m n hmn).2, neg_zero]
    · rw [inner_mul_mul_left, hI.2, one_pow, one_mul, (horth m n fun h ↦ hpq (by simp [h])).1]

/-- Orthogonal reconstruction of any octonion $y \in \mathbb{O}$ with respect to an arbitrary
splitting basis `(I, J)`: $y = \sum_{m=0}^3 \iota_I(\pi_{I, J_m}(y))\,J_m$. -/
theorem eq_sum_sliceEmbed_mul_of_isSplittingBasis {I : DivisionOctonionReal}
    {J : Fin 4 → DivisionOctonionReal} (hIJ : IsSplittingBasis I J)
    (y : DivisionOctonionReal) :
    y = ∑ m : Fin 4, sliceEmbed I (sliceProj I (J m) y) * J m := by
  let v : Fin 4 × Bool → DivisionOctonionReal := fun p ↦ if p.2 then I * J p.1 else J p.1
  have hon : Orthonormal ℝ v := orthonormal_of_isSplittingBasis hIJ
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
    hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [finrank_eq_eight])
  let b : OrthonormalBasis (Fin 4 × Bool) ℝ DivisionOctonionReal :=
    OrthonormalBasis.mk hon hspan.ge
  have hrepr : ∑ p : Fin 4 × Bool, ⟪v p, y⟫ • v p = y := by simpa [b] using b.sum_repr' y
  conv_lhs => rw [← hrepr, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [v, ↓reduceIte, Bool.false_eq_true, sliceEmbed_def, sliceProj_re, sliceProj_im,
    add_mul, smul_mul_assoc, one_mul, real_inner_comm y]
  abel

/-- **General Splitting Lemma**: for any splitting basis `(I, J)` of $\mathbb{O}$ and any left
slice regular function $f$ on $U \subseteq \mathbb{O}$, there exist four complex holomorphic
functions $f_m : U_I \to \mathbb{C}$ ($m \in \mathrm{Fin}\,4$) such that
$f(\iota_I(z)) = \sum_{m=0}^3 \iota_I(f_m(z))\,J_m$ for all $z \in U_I$. -/
theorem splitting_lemma {I : DivisionOctonionReal} {J : Fin 4 → DivisionOctonionReal}
    (hIJ : IsSplittingBasis I J) {U : Set DivisionOctonionReal}
    {f : DivisionOctonionReal → DivisionOctonionReal} (hf : IsLeftSliceRegularOn f U) :
    ∃ fn : Fin 4 → ℂ → ℂ,
      (∀ m : Fin 4, DifferentiableOn ℂ (fn m) (slicePreimage U I)) ∧
      ∀ z ∈ slicePreimage U I,
        f (sliceEmbed I z) = ∑ m : Fin 4, sliceEmbed I (fn m z) * J m :=
  ⟨fun m z ↦ sliceProj I (J m) (f (sliceEmbed I z)),
    fun m ↦ differentiableOn_sliceProj hf hIJ.1 (J m),
    fun z _ ↦ eq_sum_sliceEmbed_mul_of_isSplittingBasis hIJ (f (sliceEmbed I z))⟩

/-- Splitting Lemma for stem-regular functions `IsSliceRegularOn f U`. -/
theorem splitting_lemma_of_isSliceRegularOn {I : DivisionOctonionReal}
    {J : Fin 4 → DivisionOctonionReal} (hIJ : IsSplittingBasis I J)
    {U : Set DivisionOctonionReal} {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsSliceRegularOn f U) :
    ∃ fn : Fin 4 → ℂ → ℂ,
      (∀ m : Fin 4, DifferentiableOn ℂ (fn m) (slicePreimage U I)) ∧
      ∀ z ∈ slicePreimage U I,
        f (sliceEmbed I z) = ∑ m : Fin 4, sliceEmbed I (fn m z) * J m :=
  splitting_lemma hIJ hf.isLeftSliceRegularOn

end SplittingBasis

/-! ### 2. Stem Function Recovery and Uniqueness -/

section StemRecovery

/-- Recovery of the first stem component $F_1(z) = \frac{1}{2}(f(x) + f(\bar{x}))$ from the
induced slice function $f = \mathcal{I}(F_1, F_2)$ at $x = \iota_I(z)$. -/
theorem stemFst_eq_half_add {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hD : Complex.IsConjInvariant D) (hF : IsStemPair D F₁ F₂)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ D) :
    F₁ z = (2 : ℝ)⁻¹ •
      (inducedSliceFun F₁ F₂ (sliceEmbed I z) +
        inducedSliceFun F₁ F₂ (star (sliceEmbed I z))) := by
  rw [star_sliceEmbed hI z, inducedSliceFun_sliceEmbed hF hI hz,
    inducedSliceFun_sliceEmbed hF hI (hD hz), (hF hz).1, (hF hz).2, mul_neg]
  have hadd : F₁ z + I * F₂ z + (F₁ z + -(I * F₂ z)) = (2 : ℝ) • F₁ z := by
    rw [two_smul]; abel
  rw [hadd, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Recovery of the second stem component
$F_2(z) = -\frac{1}{2} I (f(\iota_I(z)) - f(\overline{\iota_I(z)}))$ along any slice
$I \in \mathbb{S}_{\mathbb{O}}$. -/
theorem stemSnd_eq_neg_half_mul_sub {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hD : Complex.IsConjInvariant D) (hF : IsStemPair D F₁ F₂)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} (hz : z ∈ D) :
    F₂ z = -(2 : ℝ)⁻¹ •
      (I * (inducedSliceFun F₁ F₂ (sliceEmbed I z) -
        inducedSliceFun F₁ F₂ (star (sliceEmbed I z)))) := by
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  rw [star_sliceEmbed hI z, inducedSliceFun_sliceEmbed hF hI hz,
    inducedSliceFun_sliceEmbed hF hI (hD hz), (hF hz).1, (hF hz).2, mul_neg]
  have hsub : F₁ z + I * F₂ z - (F₁ z + -(I * F₂ z)) = (2 : ℝ) • (I * F₂ z) := by
    rw [two_smul]; abel
  rw [hsub, mul_smul_comm, ← left_alternative I (F₂ z), hII, neg_mul, one_mul, smul_neg,
    neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Recovery of $F_2(z_x)$ at a non-real point $x \in \Omega_D$ via the intrinsic imaginary unit
$I_x = \mathrm{sliceImUnit}\,x$:
$F_2(z_x) = -\frac{1}{2} I_x (f(x) - f(\bar{x}))$. -/
theorem stemSnd_eq_of_im_ne_zero {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hD : Complex.IsConjInvariant D) (hF : IsStemPair D F₁ F₂)
    {x : DivisionOctonionReal} (hx : x ∈ circularization D)
    (him : (sliceCoord x).im ≠ 0) :
    F₂ (sliceCoord x) =
      -(2 : ℝ)⁻¹ •
        (sliceImUnit x * (inducedSliceFun F₁ F₂ x - inducedSliceFun F₁ F₂ (star x))) := by
  have hv : x - x.fst.re • (1 : DivisionOctonionReal) ≠ 0 := fun h0 ↦
    him (by rw [sliceCoord_im, h0, norm_zero])
  have hx_eq : sliceEmbed (sliceImUnit x) (sliceCoord x) = x :=
    re_smul_one_add_im_smul_sliceImUnit x
  simpa only [hx_eq] using stemSnd_eq_neg_half_mul_sub hD hF
    (sliceImUnit_mem_imaginaryUnitSphere hv) ((mem_circularization_iff_sliceCoord_mem hD).mp hx)

/-- On real points $z \in D$ ($\mathrm{Im}(z) = 0$), the second stem component $F_2(z)$ vanishes.
-/
theorem stemSnd_eq_zero_of_im_eq_zero {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) {z : ℂ} (hz : z ∈ D) (him : z.im = 0) : F₂ z = 0 :=
  hF.snd_eq_zero_of_im_eq_zero hz him

/-- Uniqueness of stem functions: two stem pairs on a conjugation-invariant domain $D$ inducing
the same slice function on $\Omega_D$ coincide on $D$. -/
theorem stemPair_unique_of_inducedSliceFun_eqOn
    {D : Set ℂ} {F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal}
    (hD : Complex.IsConjInvariant D) (hF : IsStemPair D F₁ F₂) (hG : IsStemPair D G₁ G₂)
    (heq : Set.EqOn (inducedSliceFun F₁ F₂) (inducedSliceFun G₁ G₂) (circularization D)) :
    Set.EqOn F₁ G₁ D ∧ Set.EqOn F₂ G₂ D := by
  set I₀ : DivisionOctonionReal := ⟨⟨0, 1, 0, 0⟩, 0⟩
  have hI₀ : I₀ ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere
  have hmem : ∀ {z : ℂ}, z ∈ D →
      sliceEmbed I₀ z ∈ circularization D ∧ star (sliceEmbed I₀ z) ∈ circularization D :=
    fun hz ↦ ⟨sliceEmbed_mem_circularization hI₀ hz, by
      rw [star_sliceEmbed hI₀]; exact sliceEmbed_mem_circularization hI₀ (hD hz)⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [stemFst_eq_half_add hD hF hI₀ hz, stemFst_eq_half_add hD hG hI₀ hz,
      heq (hmem hz).1, heq (hmem hz).2]
  · rw [stemSnd_eq_neg_half_mul_sub hD hF hI₀ hz, stemSnd_eq_neg_half_mul_sub hD hG hI₀ hz,
      heq (hmem hz).1, heq (hmem hz).2]

end StemRecovery

/-! ### 3. Slice Product, Conjugation, Normal Function, Reciprocal, and Extremal Families -/

section SliceAlgebra

/-- First component $(F G)_1(z) := F_1(z) G_1(z) - F_2(z) G_2(z)$ of the stem product. -/
def stemMulFst (F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal) (z : ℂ) : DivisionOctonionReal :=
  F₁ z * G₁ z - F₂ z * G₂ z

/-- Definitional unfolding of `stemMulFst`. -/
theorem stemMulFst_def (F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemMulFst F₁ F₂ G₁ G₂ z = F₁ z * G₁ z - F₂ z * G₂ z := rfl

/-- Second component $(F G)_2(z) := F_1(z) G_2(z) + F_2(z) G_1(z)$ of the stem product. -/
def stemMulSnd (F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal) (z : ℂ) : DivisionOctonionReal :=
  F₁ z * G₂ z + F₂ z * G₁ z

/-- Definitional unfolding of `stemMulSnd`. -/
theorem stemMulSnd_def (F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemMulSnd F₁ F₂ G₁ G₂ z = F₁ z * G₂ z + F₂ z * G₁ z := rfl

/-- The stem product of two stem pairs on $D$ is again a stem pair on $D$. -/
theorem IsStemPair.mul {D : Set ℂ} {F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) (hG : IsStemPair D G₁ G₂) :
    IsStemPair D (stemMulFst F₁ F₂ G₁ G₂) (stemMulSnd F₁ F₂ G₁ G₂) := fun _ hz ↦
  ⟨by simp only [stemMulFst_def, (hF hz).1, (hF hz).2, (hG hz).1, (hG hz).2, neg_mul_neg],
   by simp only [stemMulSnd_def, (hF hz).1, (hF hz).2, (hG hz).1, (hG hz).2, mul_neg, neg_mul,
     neg_add]⟩

/-- The slice product $(f \cdot g)(x) := \mathcal{I}(F G)(x)$ induced by the stem product of
`(F₁, F₂)` and `(G₁, G₂)`. -/
noncomputable def sliceProd (F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal)
    (x : DivisionOctonionReal) : DivisionOctonionReal :=
  inducedSliceFun (stemMulFst F₁ F₂ G₁ G₂) (stemMulSnd F₁ F₂ G₁ G₂) x

/-- Definitional unfolding of `sliceProd`. -/
theorem sliceProd_def (F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    sliceProd F₁ F₂ G₁ G₂ x =
      inducedSliceFun (stemMulFst F₁ F₂ G₁ G₂) (stemMulSnd F₁ F₂ G₁ G₂) x := rfl

/-- Evaluation of the slice product on a slice $\iota_I(z)$ ($I \in \mathbb{S}_{\mathbb{O}}$,
$z \in D$). -/
theorem sliceProd_sliceEmbed {D : Set ℂ} {F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) (hG : IsStemPair D G₁ G₂)
    {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : z ∈ D) :
    sliceProd F₁ F₂ G₁ G₂ (sliceEmbed I z) =
      (F₁ z * G₁ z - F₂ z * G₂ z) + I * (F₁ z * G₂ z + F₂ z * G₁ z) := by
  rw [sliceProd_def, inducedSliceFun_sliceEmbed (IsStemPair.mul hF hG) hI hz,
    stemMulFst_def, stemMulSnd_def]

/-- A stem pair `(F₁, F₂)` is slice-preserving on $D$ if both $F_1(z)$ and $F_2(z)$ take values
in the real axis $\mathbb{R} \cdot 1$ for every $z \in D$. -/
def IsSlicePreservingStem (D : Set ℂ) (F₁ F₂ : ℂ → DivisionOctonionReal) : Prop :=
  ∀ ⦃z : ℂ⦄, z ∈ D →
    (∃ r₁ : ℝ, F₁ z = r₁ • (1 : DivisionOctonionReal)) ∧
    (∃ r₂ : ℝ, F₂ z = r₂ • (1 : DivisionOctonionReal))

/-- Definitional characterization of `IsSlicePreservingStem`. -/
@[simp, grind =]
theorem isSlicePreservingStem_iff {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal} :
    IsSlicePreservingStem D F₁ F₂ ↔
      ∀ ⦃z : ℂ⦄, z ∈ D →
        (∃ r₁ : ℝ, F₁ z = r₁ • (1 : DivisionOctonionReal)) ∧
        (∃ r₂ : ℝ, F₂ z = r₂ • (1 : DivisionOctonionReal)) := Iff.rfl

/-- If the left factor `(F₁, F₂)` is slice-preserving on $D$, then the slice product coincides with
the pointwise octonionic product throughout $\Omega_D$. -/
theorem sliceProd_eq_mul_of_isSlicePreserving
    {D : Set ℂ} {F₁ F₂ G₁ G₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) (hG : IsStemPair D G₁ G₂)
    (hpres : IsSlicePreservingStem D F₁ F₂)
    {x : DivisionOctonionReal} (hx : x ∈ circularization D) :
    sliceProd F₁ F₂ G₁ G₂ x = inducedSliceFun F₁ F₂ x * inducedSliceFun G₁ G₂ x := by
  rcases hx with ⟨I, hI, z, hz, rfl⟩
  rcases hpres hz with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  rw [sliceProd_sliceEmbed hF hG hI hz, inducedSliceFun_sliceEmbed hF hI hz,
    inducedSliceFun_sliceEmbed hG hI hz, hr₁, hr₂]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, add_mul,
    ← left_alternative I (G₂ z), hII, neg_mul, one_mul, smul_neg]
  abel

/-- First component $\overline{F_1}$ of the conjugate stem pair. -/
def stemConjFst (F₁ : ℂ → DivisionOctonionReal) (z : ℂ) : DivisionOctonionReal := star (F₁ z)

/-- Definitional unfolding of `stemConjFst`. -/
theorem stemConjFst_def (F₁ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemConjFst F₁ z = star (F₁ z) := rfl

/-- Second component $\overline{F_2}$ of the conjugate stem pair. -/
def stemConjSnd (F₂ : ℂ → DivisionOctonionReal) (z : ℂ) : DivisionOctonionReal := star (F₂ z)

/-- Definitional unfolding of `stemConjSnd`. -/
theorem stemConjSnd_def (F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemConjSnd F₂ z = star (F₂ z) := rfl

/-- Componentwise octonionic conjugation preserves stem pairs. -/
theorem IsStemPair.conj {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) : IsStemPair D (stemConjFst F₁) (stemConjSnd F₂) := fun _ hz ↦ by
  simp only [stemConjFst_def, stemConjSnd_def, (hF hz).1, (hF hz).2, star_neg, and_self]

/-- The slice conjugate $f^c := \mathcal{I}(\overline{F_1}, \overline{F_2})$ of a slice function
induced by `(F₁, F₂)`. -/
noncomputable def sliceConj (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    DivisionOctonionReal := inducedSliceFun (stemConjFst F₁) (stemConjSnd F₂) x

/-- Definitional unfolding of `sliceConj`. -/
theorem sliceConj_def (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    sliceConj F₁ F₂ x = inducedSliceFun (stemConjFst F₁) (stemConjSnd F₂) x := rfl

/-- The normal function (symmetrization) $N(f) := f \cdot f^c$ of a slice function induced by
`(F₁, F₂)`. -/
noncomputable def sliceNormal (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    DivisionOctonionReal := sliceProd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) x

/-- Definitional unfolding of `sliceNormal`. -/
theorem sliceNormal_def (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    sliceNormal F₁ F₂ x = sliceProd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) x := rfl

private lemma stemNormal_fst_eq (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z =
      (normSq (F₁ z) - normSq (F₂ z)) • (1 : DivisionOctonionReal) := by
  simp only [stemMulFst_def, stemConjFst_def, stemConjSnd_def, self_mul_star, sub_smul]

private lemma stemNormal_snd_eq (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z =
      trace (F₁ z * star (F₂ z)) • (1 : DivisionOctonionReal) := by
  have hstar : star (F₁ z * star (F₂ z)) = F₂ z * star (F₁ z) := by rw [star_mul, star_star]
  rw [stemMulSnd_def, stemConjFst_def, stemConjSnd_def, ← hstar, self_add_star]

/-- Commutativity of the normal function: $f \cdot f^c = f^c \cdot f$. -/
theorem sliceNormal_comm (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    sliceProd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) x =
      sliceProd (stemConjFst F₁) (stemConjSnd F₂) F₁ F₂ x := by
  have hfst : stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) =
      stemMulFst (stemConjFst F₁) (stemConjSnd F₂) F₁ F₂ := funext fun z ↦ by
    simp only [stemMulFst_def, stemConjFst_def, stemConjSnd_def, self_mul_star, star_mul_self]
  have hsnd : stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) =
      stemMulSnd (stemConjFst F₁) (stemConjSnd F₂) F₁ F₂ := funext fun z ↦ by
    have hstar : star (star (F₁ z) * F₂ z) = star (F₂ z) * F₁ z := by rw [star_mul, star_star]
    rw [stemNormal_snd_eq, stemMulSnd_def, stemConjFst_def, stemConjSnd_def, ← hstar,
      self_add_star, trace_mul_comm (star (F₁ z)), trace_mul_star_comm]
  rw [sliceProd_def, sliceProd_def, hfst, hsnd]

/-- The stem pair of the normal function $N(f) = f \cdot f^c$ is slice-preserving on every
subset $D \subseteq \mathbb{C}$. -/
theorem isSlicePreservingStem_normal (D : Set ℂ) (F₁ F₂ : ℂ → DivisionOctonionReal) :
    IsSlicePreservingStem D
      (stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂))
      (stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂)) := fun z _ ↦
  ⟨⟨_, stemNormal_fst_eq F₁ F₂ z⟩, ⟨_, stemNormal_snd_eq F₁ F₂ z⟩⟩

/-- The slice reciprocal $f^{-\bullet}(x) := N(f)(x)^{-1} f^c(x)$ of a slice function induced by
`(F₁, F₂)`. -/
noncomputable def sliceRecip (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    DivisionOctonionReal := (sliceNormal F₁ F₂ x)⁻¹ * sliceConj F₁ F₂ x

/-- Definitional unfolding of `sliceRecip`. -/
theorem sliceRecip_def (F₁ F₂ : ℂ → DivisionOctonionReal) (x : DivisionOctonionReal) :
    sliceRecip F₁ F₂ x = (sliceNormal F₁ F₂ x)⁻¹ * sliceConj F₁ F₂ x := rfl

/-- Complex inverse coordinate of the slice-preserving normal stem $N(f)$. -/
noncomputable def stemNormalInv (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) : ℂ :=
  (⟨(stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z).fst.re,
    (stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z).fst.re⟩ : ℂ)⁻¹

/-- Definitional unfolding of `stemNormalInv`. -/
theorem stemNormalInv_def (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemNormalInv F₁ F₂ z =
      (⟨(stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z).fst.re,
        (stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z).fst.re⟩ : ℂ)⁻¹ := rfl

/-- First stem component of the slice reciprocal $f^{-\bullet} = N(f)^{-1} \cdot f^c$. -/
noncomputable def stemRecipFst (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    DivisionOctonionReal :=
  (stemNormalInv F₁ F₂ z).re • star (F₁ z) - (stemNormalInv F₁ F₂ z).im • star (F₂ z)

/-- Definitional unfolding of `stemRecipFst`. -/
theorem stemRecipFst_def (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemRecipFst F₁ F₂ z =
      (stemNormalInv F₁ F₂ z).re • star (F₁ z) - (stemNormalInv F₁ F₂ z).im • star (F₂ z) := rfl

/-- Second stem component of the slice reciprocal $f^{-\bullet} = N(f)^{-1} \cdot f^c$. -/
noncomputable def stemRecipSnd (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    DivisionOctonionReal :=
  (stemNormalInv F₁ F₂ z).re • star (F₂ z) + (stemNormalInv F₁ F₂ z).im • star (F₁ z)

/-- Definitional unfolding of `stemRecipSnd`. -/
theorem stemRecipSnd_def (F₁ F₂ : ℂ → DivisionOctonionReal) (z : ℂ) :
    stemRecipSnd F₁ F₂ z =
      (stemNormalInv F₁ F₂ z).re • star (F₂ z) + (stemNormalInv F₁ F₂ z).im • star (F₁ z) := rfl

private lemma sliceEmbed_inv {I : DivisionOctonionReal} (hI : I ∈ imaginaryUnitSphere) (w : ℂ) :
    (sliceEmbed I w)⁻¹ = sliceEmbed I w⁻¹ := by
  by_cases hw : w = 0
  · subst hw; simp [TauCeti.CayleyDickson.inv_zero]
  · have hsw : sliceEmbed I w ≠ 0 := fun h0 ↦
      hw (norm_eq_zero.mp (by rw [← norm_sliceEmbed hI w, h0, norm_zero]))
    have hmul : sliceEmbed I w * sliceEmbed I w⁻¹ = 1 := by
      rw [← sliceEmbed_mul hI, mul_inv_cancel₀ hw, sliceEmbed_one]
    calc (sliceEmbed I w)⁻¹ = (sliceEmbed I w)⁻¹ * 1 := (mul_one _).symm
      _ = (sliceEmbed I w)⁻¹ * (sliceEmbed I w * sliceEmbed I w⁻¹) := by rw [hmul]
      _ = sliceEmbed I w⁻¹ := inv_mul_cancel_left₀ (sliceEmbed I w⁻¹) hsw

private lemma sliceEmbed_mul_assoc_general {I : DivisionOctonionReal} (w₁ w₂ : ℂ)
    (e : DivisionOctonionReal) :
    (sliceEmbed I w₁ * sliceEmbed I w₂) * e = sliceEmbed I w₁ * (sliceEmbed I w₂ * e) := by
  simp only [sliceEmbed_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    left_alternative I e]

private lemma stemNormalInv_star {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) {z : ℂ} (hz : z ∈ D) :
    stemNormalInv F₁ F₂ (star z) = star (stemNormalInv F₁ F₂ z) := by
  have hN := IsStemPair.mul hF (IsStemPair.conj hF)
  rw [stemNormalInv, stemNormalInv, star_inv₀]
  congr 1
  apply Complex.ext
  · rw [(hN hz).1]; simp
  · rw [(hN hz).2]; simp

/-- The stem pair of the slice reciprocal of a stem pair on $D$ is again a stem pair on $D$. -/
theorem IsStemPair.recip {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) : IsStemPair D (stemRecipFst F₁ F₂) (stemRecipSnd F₁ F₂) := by
  intro z hz
  have hinv := stemNormalInv_star hF hz
  refine ⟨?_, ?_⟩
  · rw [stemRecipFst, stemRecipFst, hinv, (hF hz).1, (hF hz).2]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, star_neg, neg_smul, smul_neg,
      neg_neg]
  · rw [stemRecipSnd, stemRecipSnd, hinv, (hF hz).1, (hF hz).2]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, star_neg, neg_smul, smul_neg,
      neg_add]

/-- The slice reciprocal of a slice-preserving stem pair is again slice-preserving. -/
theorem isSlicePreservingStem_recip {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hpres : IsSlicePreservingStem D F₁ F₂) :
    IsSlicePreservingStem D (stemRecipFst F₁ F₂) (stemRecipSnd F₁ F₂) := by
  intro z hz
  rcases hpres hz with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  set w := stemNormalInv F₁ F₂ z
  refine ⟨⟨w.re * r₁ - w.im * r₂, ?_⟩, ⟨w.re * r₂ + w.im * r₁, ?_⟩⟩ <;>
    simp [stemRecipFst, stemRecipSnd, hr₁, hr₂, TauCeti.CayleyDickson.star_smul, smul_smul,
      sub_smul, add_smul, w]

/-- The slice reciprocal `sliceRecip F₁ F₂` agrees on $\Omega_D$ with the slice function induced
by `(stemRecipFst F₁ F₂, stemRecipSnd F₁ F₂)`. -/
theorem sliceRecip_eq_inducedSliceFun {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) {x : DivisionOctonionReal} (hx : x ∈ circularization D) :
    sliceRecip F₁ F₂ x = inducedSliceFun (stemRecipFst F₁ F₂) (stemRecipSnd F₁ F₂) x := by
  rcases hx with ⟨I, hI, z, hz, rfl⟩
  have hII : I * I = -1 := mul_self_eq_neg_one_of_mem_imaginaryUnitSphere hI
  rcases isSlicePreservingStem_normal D F₁ F₂ hz with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  have hN : sliceNormal F₁ F₂ (sliceEmbed I z) = sliceEmbed I ⟨r₁, r₂⟩ := by
    rw [sliceNormal_def, sliceProd_def,
      inducedSliceFun_sliceEmbed (IsStemPair.mul hF (IsStemPair.conj hF)) hI hz,
      hr₁, hr₂, mul_smul_comm, mul_one, sliceEmbed_def]
  have hw : stemNormalInv F₁ F₂ z = (⟨r₁, r₂⟩ : ℂ)⁻¹ := by
    simp [stemNormalInv, hr₁, hr₂]
  rw [sliceRecip_def, hN, sliceEmbed_inv hI, ← hw, sliceConj_def,
    inducedSliceFun_sliceEmbed (IsStemPair.conj hF) hI hz,
    inducedSliceFun_sliceEmbed (IsStemPair.recip hF) hI hz,
    stemConjFst_def, stemConjSnd_def, stemRecipFst, stemRecipSnd, sliceEmbed_def]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    ← left_alternative I (star (F₂ z)), hII, neg_mul, smul_neg]
  abel

/-- For a slice-preserving stem pair `(F₁, F₂)` on $D$, the slice reciprocal equals the pointwise
octonionic inverse on $\Omega_D$. -/
theorem sliceRecip_eq_inv_of_isSlicePreserving {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) (hpres : IsSlicePreservingStem D F₁ F₂)
    {x : DivisionOctonionReal} (hx : x ∈ circularization D) :
    sliceRecip F₁ F₂ x = (inducedSliceFun F₁ F₂ x)⁻¹ := by
  rcases hx with ⟨I, hI, z, hz, rfl⟩
  rcases hpres hz with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  have hconj : sliceConj F₁ F₂ (sliceEmbed I z) = sliceEmbed I ⟨r₁, r₂⟩ := by
    rw [sliceConj_def, inducedSliceFun_sliceEmbed (IsStemPair.conj hF) hI hz,
      stemConjFst_def, stemConjSnd_def, hr₁, hr₂, TauCeti.CayleyDickson.star_smul,
      TauCeti.CayleyDickson.star_smul, star_one, mul_smul_comm, mul_one, sliceEmbed_def]
  have hval : inducedSliceFun F₁ F₂ (sliceEmbed I z) = sliceEmbed I ⟨r₁, r₂⟩ := by
    rw [inducedSliceFun_sliceEmbed hF hI hz, hr₁, hr₂, mul_smul_comm, mul_one, sliceEmbed_def]
  have hnorm : sliceNormal F₁ F₂ (sliceEmbed I z) = sliceEmbed I (⟨r₁, r₂⟩ * ⟨r₁, r₂⟩) := by
    rw [sliceNormal_def, sliceProd_eq_mul_of_isSlicePreserving hF (IsStemPair.conj hF) hpres
        (sliceEmbed_mem_circularization hI hz), hval, ← sliceConj_def, hconj, sliceEmbed_mul hI]
  rw [sliceRecip_def, hnorm, hconj, hval, sliceEmbed_inv hI, sliceEmbed_inv hI, ← sliceEmbed_mul hI]
  congr 1
  by_cases hw : (⟨r₁, r₂⟩ : ℂ) = 0
  · simp [hw]
  · rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw, mul_one]

/-- The zero set $\mathcal{Z}_f := \{x \in U : f(x) = 0\}$ of a function on
$U \subseteq \mathbb{O}$. -/
def sliceZeroSet (f : DivisionOctonionReal → DivisionOctonionReal)
    (U : Set DivisionOctonionReal) : Set DivisionOctonionReal :=
  {x ∈ U | f x = 0}

/-- Definitional unfolding of `sliceZeroSet`. -/
theorem sliceZeroSet_def (f : DivisionOctonionReal → DivisionOctonionReal)
    (U : Set DivisionOctonionReal) :
    sliceZeroSet f U = {x ∈ U | f x = 0} :=
  rfl

/-- Membership characterization of `sliceZeroSet`. -/
@[simp, grind =]
theorem mem_sliceZeroSet_iff {f : DivisionOctonionReal → DivisionOctonionReal}
    {U : Set DivisionOctonionReal} {x : DivisionOctonionReal} :
    x ∈ sliceZeroSet f U ↔ x ∈ U ∧ f x = 0 :=
  Iff.rfl

/-- Off the zero set $\mathcal{Z}_{N(f)}$, multiplying `sliceNormal` by `sliceRecip` recovers the
slice conjugate: $N(f)(x) \cdot f^{-\bullet}(x) = f^c(x)$. -/
theorem sliceNormal_mul_sliceRecip {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    {x : DivisionOctonionReal}
    (hx : x ∈ circularization D \ sliceZeroSet (sliceNormal F₁ F₂) (circularization D)) :
    sliceNormal F₁ F₂ x * sliceRecip F₁ F₂ x = sliceConj F₁ F₂ x := by
  have hne : sliceNormal F₁ F₂ x ≠ 0 := fun h0 ↦ hx.2 ⟨hx.1, h0⟩
  rw [sliceRecip_def, TauCeti.CayleyDickson.mul_inv_cancel_left₀ _ hne]

/-- Off the zero set $\mathcal{Z}_{N(f)}$, the slice product of $f$ with its slice reciprocal
$f^{-\bullet}$ equals $1$: $(f \cdot f^{-\bullet})(x) = 1$. -/
theorem sliceProd_recip_eq_one {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) {x : DivisionOctonionReal}
    (hx : x ∈ circularization D \ sliceZeroSet (sliceNormal F₁ F₂) (circularization D)) :
    sliceProd F₁ F₂ (stemRecipFst F₁ F₂) (stemRecipSnd F₁ F₂) x = 1 := by
  have hne : sliceNormal F₁ F₂ x ≠ 0 := fun h0 ↦ hx.2 ⟨hx.1, h0⟩
  rcases hx.1 with ⟨I, hI, z, hz, rfl⟩
  rcases isSlicePreservingStem_normal D F₁ F₂ hz with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
  have hN : sliceNormal F₁ F₂ (sliceEmbed I z) = sliceEmbed I ⟨r₁, r₂⟩ := by
    rw [sliceNormal_def, sliceProd_def,
      inducedSliceFun_sliceEmbed (IsStemPair.mul hF (IsStemPair.conj hF)) hI hz,
      hr₁, hr₂, mul_smul_comm, mul_one, sliceEmbed_def]
  have hr_ne : (⟨r₁, r₂⟩ : ℂ) ≠ 0 := fun h0 ↦
    hne (by rw [hN, h0, sliceEmbed_zero])
  set w : ℂ := stemNormalInv F₁ F₂ z
  have hw_eq : w = (⟨r₁, r₂⟩ : ℂ)⁻¹ := by simp [w, stemNormalInv, hr₁, hr₂]
  have hmul_one : w * (⟨r₁, r₂⟩ : ℂ) = 1 := by rw [hw_eq, inv_mul_cancel₀ hr_ne]
  have hre_eq : w.re * r₁ - w.im * r₂ = 1 := by
    simpa [Complex.mul_re] using congrArg Complex.re hmul_one
  have him_eq : w.re * r₂ + w.im * r₁ = 0 := by
    simpa [Complex.mul_im, add_comm] using congrArg Complex.im hmul_one
  have h1 : F₁ z * (w.re • star (F₁ z) - w.im • star (F₂ z)) -
      F₂ z * (w.re • star (F₂ z) + w.im • star (F₁ z)) = 1 := by
    have hsplit : F₁ z * (w.re • star (F₁ z) - w.im • star (F₂ z)) -
        F₂ z * (w.re • star (F₂ z) + w.im • star (F₁ z)) =
        w.re • stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z -
          w.im • stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z := by
      simp only [stemMulFst_def, stemMulSnd_def, stemConjFst_def, stemConjSnd_def, mul_sub,
        mul_add, mul_smul_comm, smul_sub, smul_add]
      abel
    rw [hsplit, hr₁, hr₂, smul_smul, smul_smul, ← sub_smul, hre_eq, one_smul]
  have h2 : F₁ z * (w.re • star (F₂ z) + w.im • star (F₁ z)) +
      F₂ z * (w.re • star (F₁ z) - w.im • star (F₂ z)) = 0 := by
    have hsplit : F₁ z * (w.re • star (F₂ z) + w.im • star (F₁ z)) +
        F₂ z * (w.re • star (F₁ z) - w.im • star (F₂ z)) =
        w.re • stemMulSnd F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z +
          w.im • stemMulFst F₁ F₂ (stemConjFst F₁) (stemConjSnd F₂) z := by
      simp only [stemMulFst_def, stemMulSnd_def, stemConjFst_def, stemConjSnd_def, mul_sub,
        mul_add, mul_smul_comm, smul_sub, smul_add]
      abel
    rw [hsplit, hr₁, hr₂, smul_smul, smul_smul, ← add_smul, him_eq, zero_smul]
  rw [sliceProd_sliceEmbed hF (IsStemPair.recip hF) hI hz, stemRecipFst_def, stemRecipSnd_def]
  change (F₁ z * (w.re • star (F₁ z) - w.im • star (F₂ z)) -
      F₂ z * (w.re • star (F₂ z) + w.im • star (F₁ z))) +
    I * (F₁ z * (w.re • star (F₂ z) + w.im • star (F₁ z)) +
      F₂ z * (w.re • star (F₁ z) - w.im • star (F₂ z))) = 1
  rw [h1, h2, mul_zero, add_zero]

/-- For a slice-preserving stem pair `(F₁, F₂)` on $D$, off the zero set $\mathcal{Z}_f$ one has
$f(x) \cdot f^{-\bullet}(x) = 1$. -/
theorem mul_sliceRecip_of_isSlicePreserving {D : Set ℂ} {F₁ F₂ : ℂ → DivisionOctonionReal}
    (hF : IsStemPair D F₁ F₂) (hpres : IsSlicePreservingStem D F₁ F₂)
    {x : DivisionOctonionReal}
    (hx : x ∈ circularization D \ sliceZeroSet (inducedSliceFun F₁ F₂) (circularization D)) :
    inducedSliceFun F₁ F₂ x * sliceRecip F₁ F₂ x = 1 := by
  have hne : inducedSliceFun F₁ F₂ x ≠ 0 := fun h0 ↦ hx.2 ⟨hx.1, h0⟩
  rw [sliceRecip_eq_inv_of_isSlicePreserving hF hpres hx.1,
    TauCeti.CayleyDickson.mul_inv_cancel₀ hne]

/-- First stem component of the real-affine slice-preserving map $x \mapsto c \cdot 1 + b x$. -/
def realAffineStemFst (c b : ℝ) (z : ℂ) : DivisionOctonionReal :=
  (c + b * z.re) • (1 : DivisionOctonionReal)

/-- Definitional unfolding of `realAffineStemFst`. -/
theorem realAffineStemFst_def (c b : ℝ) (z : ℂ) :
    realAffineStemFst c b z = (c + b * z.re) • (1 : DivisionOctonionReal) := rfl

/-- Second stem component of the real-affine slice-preserving map $x \mapsto c \cdot 1 + b x$. -/
def realAffineStemSnd (b : ℝ) (z : ℂ) : DivisionOctonionReal :=
  (b * z.im) • (1 : DivisionOctonionReal)

/-- Definitional unfolding of `realAffineStemSnd`. -/
theorem realAffineStemSnd_def (b : ℝ) (z : ℂ) :
    realAffineStemSnd b z = (b * z.im) • (1 : DivisionOctonionReal) := rfl

private lemma isStemPair_realAffineStem (c b : ℝ) :
    IsStemPair Set.univ (realAffineStemFst c b) (realAffineStemSnd b) := fun _ _ ↦ by
  simp [realAffineStemFst, realAffineStemSnd, neg_smul]

/-- `(realAffineStemFst c b, realAffineStemSnd b)` induces $x \mapsto c \cdot 1 + b x$. -/
theorem inducedSliceFun_realAffineStem (c b : ℝ) (x : DivisionOctonionReal) :
    inducedSliceFun (realAffineStemFst c b) (realAffineStemSnd b) x =
      c • (1 : DivisionOctonionReal) + b • x := by
  obtain ⟨I, hI, z, rfl, _, _⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_eq x
  rw [inducedSliceFun_sliceEmbed (isStemPair_realAffineStem c b) hI (Set.mem_univ z)]
  simp only [realAffineStemFst, realAffineStemSnd, sliceEmbed_def, add_smul, mul_smul_comm,
    mul_one, smul_add, smul_smul]
  abel

/-- Closed-form formula for the unit-ball extremal family `sliceBallMobius`:
for $a \in (-1, 1)$, $u \in \mathbb{O}$, and $x \in \mathbb{B}$,
$f_{a, u}(x) = (1 - a x)^{-1} ((a \cdot 1 - x) u)$. -/
theorem sliceBallMobius_eq_inv_mul {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (u : DivisionOctonionReal) {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    sliceBallMobius a u x =
      (1 - a • x)⁻¹ * ((a • (1 : DivisionOctonionReal) - x) * u) := by
  obtain ⟨I, hI, z, rfl, hznorm, _⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_eq x
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hznorm]; exact mem_unitBall_iff.mp hx
  have h1ax : 1 - a • sliceEmbed I z = sliceEmbed I (1 - (a : ℂ) * z) := by
    rw [sliceEmbed_sub, sliceEmbed_one, ← Complex.real_smul, sliceEmbed_smul]
  have hax : a • (1 : DivisionOctonionReal) - sliceEmbed I z = sliceEmbed I ((a : ℂ) - z) := by
    rw [sliceEmbed_sub, sliceEmbed_ofReal]
  rw [sliceBallMobius_sliceEmbed ha u hI hz, Complex.diskMoebiusSub_apply, h1ax, hax,
    sliceEmbed_inv hI, ← sliceEmbed_mul_assoc_general, ← sliceEmbed_mul hI, div_eq_inv_mul]

/-- Identification of `sliceBallMobius a u` on $\mathbb{B}$ as the slice product of the slice
reciprocal of $x \mapsto 1 - a x$ with $x \mapsto (a \cdot 1 - x) u$. -/
theorem sliceBallMobius_eq_sliceProd_recip {a : ℝ} (ha : a ∈ Set.Ioo (-1 : ℝ) 1)
    (u : DivisionOctonionReal) {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    sliceBallMobius a u x =
      sliceProd
        (stemRecipFst (realAffineStemFst 1 (-a)) (realAffineStemSnd (-a)))
        (stemRecipSnd (realAffineStemFst 1 (-a)) (realAffineStemSnd (-a)))
        (fun z ↦ (a - z.re) • u) (fun z ↦ (-z.im) • u) x := by
  have hP := isStemPair_realAffineStem 1 (-a)
  have hP_pres : IsSlicePreservingStem Set.univ (realAffineStemFst 1 (-a))
      (realAffineStemSnd (-a)) := fun _ _ ↦ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hQ : IsStemPair Set.univ (fun z : ℂ ↦ (a - z.re) • u) (fun z : ℂ ↦ (-z.im) • u) :=
    fun _ _ ↦ by simp [neg_smul]
  have hxU : x ∈ circularization (Set.univ : Set ℂ) := by rw [circularization_univ]; trivial
  have hQ_eval : inducedSliceFun (fun z : ℂ ↦ (a - z.re) • u) (fun z : ℂ ↦ (-z.im) • u) x =
      (a • (1 : DivisionOctonionReal) - x) * u := by
    obtain ⟨I, hI, z, rfl, _, _⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_eq x
    rw [inducedSliceFun_sliceEmbed hQ hI (Set.mem_univ z)]
    simp only [sliceEmbed_def, sub_smul, neg_smul, mul_neg, mul_smul_comm, sub_mul, add_mul,
      smul_mul_assoc, one_mul]
    abel
  rw [sliceProd_eq_mul_of_isSlicePreserving (IsStemPair.recip hP) hQ
      (isSlicePreservingStem_recip hP_pres) hxU,
    ← sliceRecip_eq_inducedSliceFun hP hxU, sliceRecip_eq_inv_of_isSlicePreserving hP hP_pres hxU,
    inducedSliceFun_realAffineStem, one_smul, neg_smul, ← sub_eq_add_neg, hQ_eval]
  exact sliceBallMobius_eq_inv_mul ha u hx

/-- Closed-form formula for the half-space extremal family `sliceHalfSpaceExtremal`:
for $a \in \mathbb{R}$ and $x \in \mathbb{B}$,
$g_a(x) = a \cdot 1 - (2(1 - a) x)(1 - x)^{-1}$. -/
theorem sliceHalfSpaceExtremal_eq_sub_mul_inv (a : ℝ)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    sliceHalfSpaceExtremal a x =
      a • (1 : DivisionOctonionReal) - ((2 * (1 - a)) • x) * (1 - x)⁻¹ := by
  obtain ⟨I, hI, z, rfl, hznorm, _⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed_eq x
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hznorm]; exact mem_unitBall_iff.mp hx
  have h1z : (1 : ℂ) - z ≠ 0 := fun h0 ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl _ hz
  have halg : (1 : ℂ) - ((1 - a : ℝ) : ℂ) * Complex.cayleyCaratheodoryKernel z =
      (a : ℂ) - (((2 * (1 - a) : ℝ) : ℂ) * z) * (1 - z)⁻¹ := by
    rw [Complex.cayleyCaratheodoryKernel_apply, div_eq_mul_inv]; push_cast; field_simp [h1z]; ring
  have h1x : (1 : DivisionOctonionReal) - sliceEmbed I z = sliceEmbed I (1 - z) := by
    rw [sliceEmbed_sub, sliceEmbed_one]
  rw [sliceHalfSpaceExtremal_sliceEmbed a hI hz, halg, sliceEmbed_sub, sliceEmbed_ofReal,
    sliceEmbed_mul hI, ← Complex.real_smul, sliceEmbed_smul, ← sliceEmbed_inv hI, h1x]

/-- Identification of `sliceHalfSpaceExtremal a` on $\mathbb{B}$ via the slice product of
$x \mapsto 2(1 - a) x$ with the slice reciprocal of $x \mapsto 1 - x$. -/
theorem sliceHalfSpaceExtremal_eq_sub_sliceProd_recip (a : ℝ)
    {x : DivisionOctonionReal} (hx : x ∈ unitBall) :
    sliceHalfSpaceExtremal a x =
      a • (1 : DivisionOctonionReal) -
        sliceProd
          (realAffineStemFst 0 (2 * (1 - a))) (realAffineStemSnd (2 * (1 - a)))
          (stemRecipFst (realAffineStemFst 1 (-1)) (realAffineStemSnd (-1)))
          (stemRecipSnd (realAffineStemFst 1 (-1)) (realAffineStemSnd (-1))) x := by
  have hP := isStemPair_realAffineStem 1 (-1)
  have hxU : x ∈ circularization (Set.univ : Set ℂ) := by rw [circularization_univ]; trivial
  rw [sliceProd_eq_mul_of_isSlicePreserving (isStemPair_realAffineStem 0 (2 * (1 - a)))
      (IsStemPair.recip hP) (fun _ _ ↦ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) hxU,
    ← sliceRecip_eq_inducedSliceFun hP hxU,
    sliceRecip_eq_inv_of_isSlicePreserving hP (fun _ _ ↦ ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩) hxU,
    inducedSliceFun_realAffineStem, inducedSliceFun_realAffineStem]
  simp only [zero_smul, zero_add, one_smul, neg_smul, ← sub_eq_add_neg]
  exact sliceHalfSpaceExtremal_eq_sub_mul_inv a hx

end SliceAlgebra

/-! ### 4. Background Bohr Inequalities on the Unit Ball and Real Half-Space -/

section BackgroundBohr

/-- Octonionic Bohr inequality on the open unit ball $\mathbb{B}$: if $f$ is left slice regular
on $\mathbb{B}$ with $\|f(x)\| \le 1$ for all $x \in \mathbb{B}$, then
$\sum_{k=0}^\infty \|x^k a_k\| \le 1$ whenever $\|x\| \le 1 / 3$. -/
theorem theoremB_bohr_octonion
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) (hbound : ∀ x ∈ unitBall, ‖f x‖ ≤ 1)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 1 / 3) :
    (∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖) ≤ 1 :=
  bohr_tsum_norm_pow_mul_le_one hf hbound hx

/-- Sharpness of the octonionic Bohr radius $1 / 3$ on $\mathbb{B}$: for every
$r \in (1 / 3, 1)$, there exist a slice regular self-map $f$ of $\mathbb{B}$ and a point
$x \in \mathbb{B}$ of norm $r$ with $\sum_{k=0}^\infty \|x^k a_k\| > 1$. -/
theorem theoremB_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ (f : DivisionOctonionReal → DivisionOctonionReal) (x : DivisionOctonionReal),
      IsSliceRegularOn f unitBall ∧ (∀ y ∈ unitBall, ‖f y‖ < 1) ∧
      ‖x‖ = r ∧ 1 < ∑' k : ℕ, ‖pow x k * sliceMaclaurinCoeff f k‖ :=
  exists_strict_bohr_of_one_third_lt hr

private lemma continuous_octRe : Continuous fun y : DivisionOctonionReal ↦ y.fst.re := by
  have h : (fun y : DivisionOctonionReal ↦ y.fst.re) =
      fun y ↦ (trace : DivisionOctonionReal →ₗ[ℝ] ℝ) y / 2 := by
    ext y; rw [trace_apply, mul_div_cancel_left₀ _ two_ne_zero]
  rw [h]
  exact (LinearMap.toContinuousLinearMap
    (trace : DivisionOctonionReal →ₗ[ℝ] ℝ)).continuous.div_const 2

/-- The topological frontier of the real half-space $\Pi = \{y \in \mathbb{O} : \mathrm{Re}(y) \le
1\}$ is the hyperplane $\{y \in \mathbb{O} : \mathrm{Re}(y) = 1\}$. -/
theorem frontier_halfSpacePi :
    frontier halfSpacePi = {y : DivisionOctonionReal | y.fst.re = 1} := by
  have hclosed : IsClosed halfSpacePi := isClosed_le continuous_octRe continuous_const
  have hint : interior halfSpacePi = {y : DivisionOctonionReal | y.fst.re < 1} := by
    apply Set.Subset.antisymm
    · intro y hy
      have hy_le : y.fst.re ≤ 1 := interior_subset hy
      by_contra hlt
      have hy_eq : y.fst.re = 1 := le_antisymm hy_le (not_lt.mp hlt)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      set y' : DivisionOctonionReal := y + (ε / 2) • (1 : DivisionOctonionReal)
      have hdist : dist y' y < ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one,
          Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
      have hy'_mem : y' ∈ halfSpacePi := hball hdist
      rw [mem_halfSpacePi_iff] at hy'_mem
      simp only [y', add_fst, smul_fst, one_fst, Quaternion.re_add, Quaternion.re_smul,
        Quaternion.re_one, smul_eq_mul, mul_one, hy_eq] at hy'_mem
      linarith
    · exact interior_maximal (fun _ hy ↦ mem_halfSpacePi_iff.mpr (le_of_lt hy))
        (isOpen_lt continuous_octRe continuous_const)
  rw [frontier, hclosed.closure_eq, hint]
  ext y
  simp only [Set.mem_sdiff, mem_halfSpacePi_iff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- For any point $y \in \Pi = \{x \in \mathbb{O} : \mathrm{Re}(x) \le 1\}$, the Euclidean distance
from $y$ to the boundary $\partial \Pi$ equals $1 - \mathrm{Re}(y)$. -/
theorem infDist_frontier_halfSpacePi {y : DivisionOctonionReal} (hy : y ∈ halfSpacePi) :
    Metric.infDist y (frontier halfSpacePi) = 1 - y.fst.re := by
  rw [frontier_halfSpacePi]
  have hy_le : y.fst.re ≤ 1 := mem_halfSpacePi_iff.mp hy
  set w₀ : DivisionOctonionReal := y + (1 - y.fst.re) • (1 : DivisionOctonionReal)
  have hw₀ : w₀ ∈ {w : DivisionOctonionReal | w.fst.re = 1} := by
    simp only [w₀, Set.mem_ofPred_eq, add_fst, smul_fst, one_fst, Quaternion.re_add,
      Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one]
    ring
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hw₀).trans_eq ?_
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hy_le)]
  · refine (Metric.le_infDist ⟨w₀, hw₀⟩).mpr fun w hw ↦ ?_
    rw [dist_eq_norm]
    have hre : (y - w).fst.re = y.fst.re - 1 := by simp [Set.mem_ofPred_eq.mp hw]
    have hsq : (1 - y.fst.re) ^ 2 ≤ ‖y - w‖ ^ 2 := by
      rw [norm_sq_eq_sum, hre]
      nlinarith [sq_nonneg (y - w).fst.imI, sq_nonneg (y - w).fst.imJ, sq_nonneg (y - w).fst.imK,
        sq_nonneg (y - w).snd.re, sq_nonneg (y - w).snd.imI, sq_nonneg (y - w).snd.imJ,
        sq_nonneg (y - w).snd.imK]
    exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Half-space octonionic Bohr inequality: if $f$ is left slice regular on $\mathbb{B}$ with
$f(\mathbb{B}) \subseteq \Pi = \{y \in \mathbb{O} : \mathrm{Re}(y) \le 1\}$, then
$\sum_{k=1}^\infty \|x^k a_k\| \le \mathrm{dist}(f(0), \partial \Pi)$ for every $x \in \mathbb{O}$
with $\|x\| \le 1 / 3$. -/
theorem theoremF_halfSpace_bohr
    {f : DivisionOctonionReal → DivisionOctonionReal}
    (hf : IsLeftSliceRegularOn f unitBall) (hre : ∀ x ∈ unitBall, f x ∈ halfSpacePi)
    {x : DivisionOctonionReal} (hx : ‖x‖ ≤ 1 / 3) :
    (∑' k : ℕ, ‖pow x (k + 1) * sliceMaclaurinCoeff f (k + 1)‖) ≤
      Metric.infDist (f 0) (frontier halfSpacePi) := by
  rw [infDist_frontier_halfSpacePi (hre 0 (mem_ball_self one_pos))]
  exact halfSpace_tsum_norm_pow_mul_le hf hre hx

end BackgroundBohr

end Papers.arxiv_2507_01981
