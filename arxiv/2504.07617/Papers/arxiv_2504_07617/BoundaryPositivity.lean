module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2504_07617.Stoltz
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.Pick.Boundary

/-!
# Boundary Support and Localized Positivity

This module formalizes under standard Lean axioms the Schwarz-symmetric real holomorphic
extension of functions on $\mathbb{C}_+$, the boundary support $[\varphi] \subseteq
\overline{\mathbb{R}}$, the equality between the support of the representing Radon measure and the
boundary support, the unit-disc boundary support correspondence, and the global and localized
boundary positivity criteria for endofunctions.

## Main declarations

* `Papers.«arxiv-2504.07617».IsRealHolomorphic`, `Papers.«arxiv-2504.07617».realExtension`,
  `Papers.«arxiv-2504.07617».realExtensionEquiv`: Schwarz-symmetric holomorphic functions on
  $\mathbb{C} \setminus \mathbb{R}$ and their canonical bijection with holomorphic functions on
  $\mathbb{C}_+$.
* `Papers.«arxiv-2504.07617».HasSphereHolomorphicExtensionAt`,
  `Papers.«arxiv-2504.07617».boundarySupport`, `Papers.«arxiv-2504.07617».canonicalExtension`,
  `Papers.«arxiv-2504.07617».boundarySupport_eq_empty_iff_eq_real_const`,
  `Papers.«arxiv-2504.07617».support_representingMeasure_eq_boundarySupport`,
  `Papers.«arxiv-2504.07617».discBoundarySupport`: holomorphic extendability in
  $\overline{\mathbb{C}}$, closedness and real-analyticity properties of $[\varphi]$, Liouville
  characterization of empty boundary support, identity $\mathrm{supp}\,\lambda = [\varphi]$, and
  unit-disc boundary support correspondence.
* `Papers.«arxiv-2504.07617».im_nonneg_iff_im_nonneg_nhds_onePointReal`,
  `Papers.«arxiv-2504.07617».isEndofunction_iff_im_nonneg_nhds_boundarySupport`: global boundary
  positivity near $\overline{\mathbb{R}}$ and localized boundary positivity near $[\varphi]$.

## Source correspondence

* Section 1 (lines 167–175, 350–375): real holomorphic extensions, boundary support $[\varphi]$,
  equality with the support of the representing measure, unit-disc boundary support, global
  boundary positivity, and real-analyticity outside $[\varphi]$.
* Section 3 (lines 1097–1135): localized positivity near $[\varphi]$.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Real holomorphic extensions and boundary support $[\varphi]$ -/

/-- A function $f : \mathbb{C} \to \mathbb{C}$ is real holomorphic on $\mathbb{C} \setminus
\mathbb{R}$ if it is holomorphic off the real axis and satisfies Schwarz reflection symmetry
$\overline{f(\overline{z})} = f(z)$ for all $z \in \mathbb{C} \setminus \mathbb{R}$. -/
def IsRealHolomorphic (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | z.im ≠ 0} ∧ ∀ z : ℂ, z.im ≠ 0 → conj (f (conj z)) = f z

/-- Unfolding lemma for `IsRealHolomorphic`. -/
theorem isRealHolomorphic_def (f : ℂ → ℂ) : IsRealHolomorphic f ↔
    DifferentiableOn ℂ f {z : ℂ | z.im ≠ 0} ∧ ∀ z : ℂ, z.im ≠ 0 → conj (f (conj z)) = f z := by
  rw [IsRealHolomorphic]

/-- Pointwise characterization of `IsRealHolomorphic`. -/
@[simp, grind =] theorem isRealHolomorphic_iff {f : ℂ → ℂ} : IsRealHolomorphic f ↔
    DifferentiableOn ℂ f {z : ℂ | z.im ≠ 0} ∧ ∀ z : ℂ, z.im ≠ 0 → conj (f (conj z)) = f z :=
  Iff.rfl

/-- Canonical real extension of $\varphi : \mathbb{C} \to \mathbb{C}$ from $\mathbb{C}_+$ to
$\mathbb{C} \setminus \mathbb{R}$ (extended by $0$ on $\mathbb{R}$). -/
def realExtension (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then φ z else if z.im < 0 then conj (φ (conj z)) else 0

/-- Unfolding lemma for `realExtension`. -/
theorem realExtension_def (φ : ℂ → ℂ) (z : ℂ) :
    realExtension φ z = if 0 < z.im then φ z else if z.im < 0 then conj (φ (conj z)) else 0 := by
  rw [realExtension]

/-- On $\mathbb{C}_+$, `realExtension φ` agrees with `φ`. -/
@[simp, grind =] theorem realExtension_of_im_pos (φ : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) :
    realExtension φ z = φ z := by rw [realExtension_def]; simp [hz]

/-- On $\mathbb{C}_-$, `realExtension φ z` equals $\overline{\varphi(\overline{z})}$. -/
@[simp, grind =] theorem realExtension_of_im_neg (φ : ℂ → ℂ) {z : ℂ} (hz : z.im < 0) :
    realExtension φ z = conj (φ (conj z)) := by rw [realExtension_def]; simp [not_lt_of_gt hz, hz]

/-- On $\mathbb{R}$, `realExtension φ` takes the default value $0$. -/
@[simp, grind =] theorem realExtension_of_im_eq_zero (φ : ℂ → ℂ) {z : ℂ} (hz : z.im = 0) :
    realExtension φ z = 0 := by rw [realExtension_def]; simp [hz]

/-- Evaluating `realExtension φ` at a real point gives $0$. -/
theorem realExtension_ofReal (φ : ℂ → ℂ) (x : ℝ) : realExtension φ x = 0 :=
  realExtension_of_im_eq_zero φ (ofReal_im x)

/-- Schwarz symmetry $\overline{\mathrm{realExtension}\,\varphi(\overline{z})} =
\mathrm{realExtension}\,\varphi(z)$ holds on all of $\mathbb{C}$. -/
@[simp] theorem realExtension_conj (φ : ℂ → ℂ) (z : ℂ) :
    conj (realExtension φ (conj z)) = realExtension φ z := by
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · rw [realExtension_of_im_pos φ (by simp [hneg]), realExtension_of_im_neg φ hneg]
  · rw [realExtension_of_im_eq_zero φ (by simp [hzero]), realExtension_of_im_eq_zero φ hzero,
      map_zero]
  · rw [realExtension_of_im_neg φ (by simp [hpos]), realExtension_of_im_pos φ hpos,
      conj_conj, conj_conj]

private lemma isOpen_im_ne_zero : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage continuous_im
private lemma isOpen_im_lt_zero : IsOpen {z : ℂ | z.im < 0} :=
  isOpen_lt continuous_im continuous_const

/-- If $\varphi$ is holomorphic on $\mathbb{C}_+$, then `realExtension φ` is real holomorphic on
$\mathbb{C} \setminus \mathbb{R}$. -/
theorem isRealHolomorphic_realExtension {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) : IsRealHolomorphic (realExtension φ) := by
  refine ⟨fun z hz ↦ ?_, fun z _ ↦ realExtension_conj φ z⟩
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have himg : (starRingEnd ℂ) '' upperHalfPlaneSet = {w : ℂ | w.im < 0} := by
      ext w; simp only [mem_image, upperHalfPlaneSet, mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, hwu⟩ ↦ by subst hwu; simpa using hu,
        fun hw ↦ ⟨conj w, by simpa using hw, conj_conj w⟩⟩
    exact (((himg ▸ TauCeti.differentiableOn_conj_conj hφ).congr
      fun w hw ↦ realExtension_of_im_neg φ hw).differentiableAt
        (isOpen_im_lt_zero.mem_nhds hneg)).differentiableWithinAt
  · exact ((hφ.congr fun w hw ↦ realExtension_of_im_pos φ hw).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hpos)).differentiableWithinAt

/-- Bijection between holomorphic functions on $\mathbb{C}_+$ (zero outside $\mathbb{C}_+$) and
real holomorphic functions on $\mathbb{C} \setminus \mathbb{R}$ (zero on $\mathbb{R}$). -/
def realExtensionEquiv :
    {φ : ℂ → ℂ // DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ∀ z ∉ upperHalfPlaneSet, φ z = 0} ≃
      {f : ℂ → ℂ // IsRealHolomorphic f ∧ ∀ x : ℝ, f x = 0} where
  toFun φ := ⟨realExtension φ.1, isRealHolomorphic_realExtension φ.2.1, realExtension_ofReal φ.1⟩
  invFun f := ⟨fun z ↦ if 0 < z.im then f.1 z else 0,
    (f.2.1.1.mono fun _ hz ↦ ne_of_gt hz).congr (fun _ (hz : 0 < _) ↦ by simp [hz]),
    fun _ (hz : ¬ 0 < _) ↦ by simp [hz]⟩
  left_inv φ := by
    ext z; dsimp only; by_cases hz : 0 < z.im <;> simp [hz, φ.2.2 z]
  right_inv f := by
    ext z; dsimp only
    rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
    · have hpos' : 0 < (conj z).im := by simp [hneg]
      rw [realExtension_of_im_neg _ hneg]; simp only [hpos', ↓reduceIte]; exact f.2.1.2 z hneg.ne
    · rw [realExtension_of_im_eq_zero _ hzero,
        show z = (z.re : ℂ) from Complex.ext rfl (by simp [hzero]), f.2.2]
    · rw [realExtension_of_im_pos _ hpos]; simp [hpos]

/-- Evaluating `realExtensionEquiv` gives `realExtension`. -/
@[simp] theorem realExtensionEquiv_apply_coe
    (φ : {φ : ℂ → ℂ // DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ∀ z ∉ upperHalfPlaneSet, φ z = 0}) :
    (realExtensionEquiv φ : ℂ → ℂ) = realExtension φ.1 := by
  change (realExtensionEquiv.toFun φ : ℂ → ℂ) = realExtension φ.1; rw [realExtensionEquiv]

/-- Evaluating `realExtensionEquiv.symm` restricts to $\mathbb{C}_+$ and extends by $0$. -/
@[simp] theorem realExtensionEquiv_symm_apply_coe
    (f : {f : ℂ → ℂ // IsRealHolomorphic f ∧ ∀ x : ℝ, f x = 0}) (z : ℂ) :
    (realExtensionEquiv.symm f : ℂ → ℂ) z = if 0 < z.im then f.1 z else 0 := by
  change (realExtensionEquiv.invFun f : ℂ → ℂ) z = if 0 < z.im then f.1 z else 0
  rw [realExtensionEquiv]

/-- Holomorphic extendability of $f : \mathbb{C} \to \mathbb{C}$ (defined off $\mathbb{R}$) to an
open neighborhood of $t \in \overline{\mathbb{R}}$ in the Riemann sphere
$\overline{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$. -/
def HasSphereHolomorphicExtensionAt (f : ℂ → ℂ) (t : OnePoint ℝ) : Prop :=
  ∃ U : Set (OnePoint ℂ), IsOpen U ∧ coeOnePointReal t ∈ U ∧
    ∃ F : OnePoint ℂ → ℂ,
      (∀ z : ℂ, z.im ≠ 0 → (z : OnePoint ℂ) ∈ U → F (z : OnePoint ℂ) = f z) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ F (z : OnePoint ℂ)) {z : ℂ | (z : OnePoint ℂ) ∈ U} ∧
      (∞ ∈ U →
        DifferentiableAt ℂ (fun w : ℂ ↦ if w = 0 then F ∞ else F ((w⁻¹ : ℂ) : OnePoint ℂ)) 0)

/-- Unfolding lemma for `HasSphereHolomorphicExtensionAt`. -/
theorem hasSphereHolomorphicExtensionAt_def (f : ℂ → ℂ) (t : OnePoint ℝ) :
    HasSphereHolomorphicExtensionAt f t ↔
      ∃ U : Set (OnePoint ℂ), IsOpen U ∧ coeOnePointReal t ∈ U ∧
        ∃ F : OnePoint ℂ → ℂ,
          (∀ z : ℂ, z.im ≠ 0 → (z : OnePoint ℂ) ∈ U → F (z : OnePoint ℂ) = f z) ∧
          DifferentiableOn ℂ (fun z : ℂ ↦ F (z : OnePoint ℂ)) {z : ℂ | (z : OnePoint ℂ) ∈ U} ∧
          (∞ ∈ U → DifferentiableAt ℂ
            (fun w : ℂ ↦ if w = 0 then F ∞ else F ((w⁻¹ : ℂ) : OnePoint ℂ)) 0) := by
  rw [HasSphereHolomorphicExtensionAt]

/-- Finite-point chart characterization of `HasSphereHolomorphicExtensionAt` at $x_0 \in
\mathbb{R}$. -/
theorem hasSphereHolomorphicExtensionAt_coe_iff {f : ℂ → ℂ} {x₀ : ℝ} :
    HasSphereHolomorphicExtensionAt f (x₀ : OnePoint ℝ) ↔
      ∃ V : Set ℂ, IsOpen V ∧ (x₀ : ℂ) ∈ V ∧
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ ∀ z ∈ V, z.im ≠ 0 → g z = f z := by
  rw [hasSphereHolomorphicExtensionAt_def]
  refine ⟨fun ⟨U, hU, hxU, F, hFf, hFdiff, _⟩ ↦
    ⟨{z : ℂ | (z : OnePoint ℂ) ∈ U}, hU.preimage OnePoint.continuous_coe,
      by simpa using hxU, fun z ↦ F (z : OnePoint ℂ), hFdiff, fun z hz hzim ↦ hFf z hzim hz⟩,
    fun ⟨V, hV, hxV, g, hgdiff, hgf⟩ ↦ ?_⟩
  refine ⟨((↑) : ℂ → OnePoint ℂ) '' V, OnePoint.isOpenEmbedding_coe.isOpenMap V hV,
    by simp [hxV], OnePoint.rec 0 g, ?_, ?_, fun hinf ↦ by simp at hinf⟩
  · intro z hzim hzV
    rw [mem_image] at hzV
    obtain ⟨w, hwV, hwz⟩ := hzV
    cases OnePoint.coe_injective hwz; exact hgf z hwV hzim
  · rw [show {z : ℂ | (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' V} = V from
      preimage_image_eq V OnePoint.coe_injective]
    exact hgdiff

/-- Chart characterization at $\infty$ of `HasSphereHolomorphicExtensionAt` via $w = z^{-1}$. -/
theorem hasSphereHolomorphicExtensionAt_infty_iff {f : ℂ → ℂ} :
    HasSphereHolomorphicExtensionAt f ∞ ↔
      ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (0 : ℂ) r) ∧
        ∀ z : ℂ, z.im ≠ 0 → ‖z‖⁻¹ < r → g z⁻¹ = f z := by
  rw [hasSphereHolomorphicExtensionAt_def]
  refine ⟨fun ⟨U, hU, hinfU, F, hFf, hFdiff, hFinf⟩ ↦ ?_, fun ⟨r, hr, g, hgdiff, hgf⟩ ↦ ?_⟩
  · rw [coeOnePointReal_infty] at hinfU
    obtain ⟨R, hRpos, hR⟩ :=
      ((OnePoint.isOpen_iff_of_mem hinfU).mp hU).2.isBounded.exists_pos_norm_le
    refine ⟨R⁻¹, inv_pos.mpr hRpos,
      fun w ↦ if w = 0 then F ∞ else F ((w⁻¹ : ℂ) : OnePoint ℂ), fun w hw ↦ ?_, ?_⟩
    · by_cases hw0 : w = 0
      · subst hw0; exact (hFinf hinfU).differentiableWithinAt
      · have hwU : ((w⁻¹ : ℂ) : OnePoint ℂ) ∈ U := by
          by_contra huU
          have hle := hR w⁻¹ huU; rw [norm_inv] at hle
          have hlt : ‖w‖ < R⁻¹ := by simpa using hw
          linarith [(lt_inv_comm₀ (norm_pos_iff.mpr hw0) hRpos).mp hlt]
        have hd_u : DifferentiableAt ℂ (fun u : ℂ ↦ F ((u⁻¹ : ℂ) : OnePoint ℂ)) w :=
          (hFdiff.differentiableAt
            ((hU.preimage OnePoint.continuous_coe).mem_nhds hwU)).comp w (differentiableAt_inv hw0)
        refine (hd_u.congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [isOpen_ne.mem_nhds hw0] with u hu; simp [hu]
    · intro z hzim hz_inv
      have hz0 : z ≠ 0 := fun h ↦ hzim (by simp [h])
      have hgt : R < ‖z‖ := (inv_lt_inv₀ (norm_pos_iff.mpr hz0) hRpos).mp hz_inv
      simp only [inv_ne_zero hz0, ↓reduceIte, inv_inv]
      refine hFf z hzim ?_
      by_contra hzU; exact (hR z hzU).not_gt hgt
  · let K : Set ℂ := closedBall (0 : ℂ) r⁻¹
    let U : Set (OnePoint ℂ) := insert ∞ (((↑) : ℂ → OnePoint ℂ) '' Kᶜ)
    have hinfU : ∞ ∈ U := mem_insert _ _
    have hpre_c : (((↑) : ℂ → OnePoint ℂ) ⁻¹' U)ᶜ = K := by
      ext z; simp [U, OnePoint.coe_injective.eq_iff]
    have hpre_U : {z : ℂ | (z : OnePoint ℂ) ∈ U} = Kᶜ := by
      ext z; simp [U, OnePoint.coe_injective.eq_iff]
    have hU_open : IsOpen U := (OnePoint.isOpen_iff_of_mem hinfU).mpr
      ⟨by rw [hpre_c]; exact isClosed_closedBall, by rw [hpre_c]; exact isCompact_closedBall 0 r⁻¹⟩
    refine ⟨U, hU_open, by simpa using hinfU, OnePoint.rec (g 0) (fun z ↦ g z⁻¹), ?_, ?_, ?_⟩
    · intro z hzim hzU
      have hzk : r⁻¹ < ‖z‖ := by
        have : z ∈ {w : ℂ | (w : OnePoint ℂ) ∈ U} := hzU
        rw [hpre_U] at this; simpa [K] using this
      exact hgf z hzim ((inv_lt_comm₀ ((inv_pos.mpr hr).trans hzk) hr).mpr hzk)
    · rw [hpre_U]; intro z hzK
      have hzk : r⁻¹ < ‖z‖ := by simpa [K] using hzK
      have hz0 : z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hr).trans hzk)
      have hball : z⁻¹ ∈ ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, norm_inv]
        exact (inv_lt_comm₀ (norm_pos_iff.mpr hz0) hr).mpr hzk
      exact ((hgdiff.differentiableAt (isOpen_ball.mem_nhds hball)).comp z
        (differentiableAt_inv hz0)).differentiableWithinAt
    · intro _
      change DifferentiableAt ℂ (fun w : ℂ ↦ if w = 0 then g 0 else g (w⁻¹)⁻¹) 0
      rw [show (fun w : ℂ ↦ if w = 0 then g 0 else g (w⁻¹)⁻¹) = g by
        ext w; by_cases hw : w = 0 <;> simp [hw]]
      exact hgdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))

/-- The boundary support $[\varphi] \subseteq \overline{\mathbb{R}}$ of $\varphi : \mathbb{C} \to
\mathbb{C}$ is the complement of the points in $\overline{\mathbb{R}}$ across which
`realExtension φ` extends holomorphically in $\overline{\mathbb{C}}$. -/
def boundarySupport (φ : ℂ → ℂ) : Set (OnePoint ℝ) :=
  {t : OnePoint ℝ | ¬ HasSphereHolomorphicExtensionAt (realExtension φ) t}

/-- Unfolding lemma for `boundarySupport`. -/
theorem boundarySupport_def (φ : ℂ → ℂ) : boundarySupport φ =
    {t : OnePoint ℝ | ¬ HasSphereHolomorphicExtensionAt (realExtension φ) t} := by
  rw [boundarySupport]

/-- Membership in `boundarySupport φ`. -/
@[simp, grind =] theorem mem_boundarySupport_iff {φ : ℂ → ℂ} {t : OnePoint ℝ} :
    t ∈ boundarySupport φ ↔ ¬ HasSphereHolomorphicExtensionAt (realExtension φ) t := Iff.rfl

/-- The boundary support $[\varphi]$ is a closed subset of $\overline{\mathbb{R}}$. -/
theorem isClosed_boundarySupport (φ : ℂ → ℂ) : IsClosed (boundarySupport φ) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro t ht
  simp only [mem_compl_iff, mem_boundarySupport_iff, Classical.not_not] at ht
  obtain ⟨U, hU, htU, F, hFf, hFdiff, hFinf⟩ := ht
  refine ⟨coeOnePointReal ⁻¹' U, fun s hs ↦ ?_,
    hU.preimage isClosedEmbedding_coeOnePointReal.continuous, htU⟩
  simp only [mem_compl_iff, mem_boundarySupport_iff, Classical.not_not]
  exact ⟨U, hU, hs, F, hFf, hFdiff, hFinf⟩

private lemma continuousAt_witness_of_mem {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    {F : OnePoint ℂ → ℂ}
    (hFdiff : DifferentiableOn ℂ (fun z : ℂ ↦ F (z : OnePoint ℂ)) {z : ℂ | (z : OnePoint ℂ) ∈ U})
    (hFinf : ∞ ∈ U →
      DifferentiableAt ℂ (fun w : ℂ ↦ if w = 0 then F ∞ else F ((w⁻¹ : ℂ) : OnePoint ℂ)) 0)
    {p : OnePoint ℂ} (hp : p ∈ U) : ContinuousAt F p := by
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    have hlim := (hFinf hp).continuousAt.tendsto.comp tendsto_inv₀_cobounded
    simp only [↓reduceIte] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_cobounded_le_norm (1 : ℝ)] with z hz
    simp [inv_ne_zero (norm_pos_iff.mp (one_pos.trans_le hz))]
  | coe z =>
    exact OnePoint.continuousAt_coe.mpr
      (hFdiff.differentiableAt ((hU.preimage OnePoint.continuous_coe).mem_nhds hp)).continuousAt

private lemma tendsto_mul_ray_infty {s : ℂ} (hs : ‖s‖ = 1) :
    Tendsto (fun y : ℝ ↦ ((s * (y : ℂ) : ℂ) : OnePoint ℂ)) atTop (𝓝 ∞) := by
  refine TauCeti.tendsto_coe_infty_of_tendsto_cobounded
    (tendsto_norm_atTop_iff_cobounded.mp (tendsto_id.congr' ?_))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; simp [hs, Real.norm_of_nonneg hy]

private lemma tendsto_add_ray_nhdsWithin (x : ℝ) (s : ℂ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + s * (y : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
  have h0 : Tendsto (fun y : ℝ ↦ (x : ℂ) + s * (y : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by
    simpa using (tendsto_const_nhds (x := (x : ℂ))).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0))
  exact h0.mono_left nhdsWithin_le_nhds

private lemma im_eq_zero_of_sphereExtension {f : ℂ → ℂ}
    (hreal : ∀ z : ℂ, z.im ≠ 0 → conj (f (conj z)) = f z) {t : OnePoint ℝ}
    {U : Set (OnePoint ℂ)} (hU : IsOpen U) (htU : coeOnePointReal t ∈ U) {F : OnePoint ℂ → ℂ}
    (hFf : ∀ z : ℂ, z.im ≠ 0 → (z : OnePoint ℂ) ∈ U → F (z : OnePoint ℂ) = f z)
    (hFdiff : DifferentiableOn ℂ (fun z : ℂ ↦ F (z : OnePoint ℂ)) {z : ℂ | (z : OnePoint ℂ) ∈ U})
    (hFinf : ∞ ∈ U →
      DifferentiableAt ℂ (fun w : ℂ ↦ if w = 0 then F ∞ else F ((w⁻¹ : ℂ) : OnePoint ℂ)) 0) :
    (F (coeOnePointReal t)).im = 0 := by
  have hFc := continuousAt_witness_of_mem hU hFdiff hFinf htU
  rw [← conj_eq_iff_im]
  induction t using OnePoint.rec with
  | infty =>
    rw [coeOnePointReal_infty] at hFc htU ⊢
    have hpos := tendsto_mul_ray_infty norm_I
    have hneg := tendsto_mul_ray_infty (by simp : ‖-I‖ = 1)
    refine tendsto_nhds_unique ((continuous_conj.tendsto _).comp (hFc.tendsto.comp hpos))
      ((hFc.tendsto.comp hneg).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hpos.eventually (hU.mem_nhds htU),
      hneg.eventually (hU.mem_nhds htU)] with y hy hUp hUn
    have hp : (I * (y : ℂ)).im ≠ 0 := by simp [hy.ne']
    have hn : (-I * (y : ℂ)).im ≠ 0 := by simp [hy.ne']
    simp only [Function.comp_apply]; rw [hFf _ hn hUn, hFf _ hp hUp,
      show -I * (y : ℂ) = conj (I * (y : ℂ)) by simp, ← hreal _ hp, conj_conj]
  | coe x₀ =>
    rw [coeOnePointReal_coe] at hFc htU ⊢
    have hU_open : IsOpen {z : ℂ | (z : OnePoint ℂ) ∈ U} := hU.preimage OnePoint.continuous_coe
    have hpos := tendsto_add_ray_nhdsWithin x₀ I
    have hneg := tendsto_add_ray_nhdsWithin x₀ (-I)
    have hFc' := OnePoint.continuousAt_coe.mp hFc
    refine tendsto_nhds_unique ((continuous_conj.tendsto _).comp (hFc'.tendsto.comp hpos))
      ((hFc'.tendsto.comp hneg).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, hpos.eventually (hU_open.mem_nhds htU),
      hneg.eventually (hU_open.mem_nhds htU)] with y (hy : 0 < y) hUp hUn
    have hp : ((x₀ : ℂ) + I * (y : ℂ)).im ≠ 0 := by simp [hy.ne']
    have hn : ((x₀ : ℂ) + -I * (y : ℂ)).im ≠ 0 := by simp [hy.ne']
    simp only [Function.comp_apply]; rw [hFf _ hn hUn, hFf _ hp hUp,
      show (x₀ : ℂ) + -I * (y : ℂ) = conj ((x₀ : ℂ) + I * (y : ℂ)) by simp,
      ← hreal _ hp, conj_conj]

private lemma tendsto_vertical_of_chart {f g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) {x : ℝ}
    (hxV : (x : ℂ) ∈ V) (hg : DifferentiableOn ℂ g V)
    (hgf : ∀ z ∈ V, z.im ≠ 0 → g z = f z) :
    Tendsto (fun y : ℝ ↦ f ((x : ℂ) + I * (y : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (g (x : ℂ))) := by
  have hpos := tendsto_add_ray_nhdsWithin x I
  refine ((hg.differentiableAt (hV.mem_nhds hxV)).continuousAt.tendsto.comp hpos).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos.eventually (hV.mem_nhds hxV)] with y (hy : 0 < y) hyV
  exact hgf _ hyV (by simp [hy.ne'])

/-- Canonical global holomorphic extension of $\varphi$ to
$(\mathbb{C} \setminus \mathbb{R}) \cup (\mathbb{R} \setminus [\varphi])$ (and $0$ on
$[\varphi] \cap \mathbb{R}$), defined on regular boundary points by the vertical boundary limit
$\lim_{y \to 0^+} \varphi(x + i y)$. -/
def canonicalExtension (φ : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z.im ≠ 0 then realExtension φ z
    else if ((z.re : ℝ) : OnePoint ℝ) ∉ boundarySupport φ
      then limUnder (𝓝[>] (0 : ℝ)) (fun y : ℝ ↦ φ ((z.re : ℂ) + I * (y : ℂ)))
      else 0

/-- Off the real axis, `canonicalExtension φ` agrees with `realExtension φ`. -/
@[simp] theorem canonicalExtension_of_im_ne_zero (φ : ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    canonicalExtension φ z = realExtension φ z := by rw [canonicalExtension]; simp [hz]

/-- On $\mathbb{C}_+$, `canonicalExtension φ` agrees with $\varphi$. -/
@[simp] theorem canonicalExtension_of_im_pos (φ : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) :
    canonicalExtension φ z = φ z := by
  rw [canonicalExtension_of_im_ne_zero φ hz.ne', realExtension_of_im_pos φ hz]

/-- At a regular real point $x \in \mathbb{R}$ outside $[\varphi]$, `canonicalExtension φ x` equals
the vertical limit $\lim_{y \to 0^+} \varphi(x + i y)$. -/
theorem canonicalExtension_ofReal_of_notMem (φ : ℂ → ℂ) {x : ℝ}
    (hx : (x : OnePoint ℝ) ∉ boundarySupport φ) :
    canonicalExtension φ (x : ℂ) =
      limUnder (𝓝[>] (0 : ℝ)) (fun y : ℝ ↦ φ ((x : ℂ) + I * (y : ℂ))) := by
  rw [canonicalExtension]; simp [hx]

/-- At a singular real point $x \in \mathbb{R}$ in $[\varphi]$, `canonicalExtension φ x = 0`. -/
theorem canonicalExtension_ofReal_of_mem (φ : ℂ → ℂ) {x : ℝ}
    (hx : (x : OnePoint ℝ) ∈ boundarySupport φ) :
    canonicalExtension φ (x : ℂ) = 0 := by rw [canonicalExtension]; simp [hx]

private lemma canonicalExtension_eq_chart {φ g : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ g V) (hgf : ∀ z ∈ V, z.im ≠ 0 → g z = realExtension φ z) :
    EqOn (canonicalExtension φ) g V := fun z hzV ↦ by
  by_cases hzim : z.im ≠ 0
  · rw [canonicalExtension_of_im_ne_zero φ hzim, hgf z hzV hzim]
  · push Not at hzim
    have hzx : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
    have hnot : ((z.re : ℝ) : OnePoint ℝ) ∉ boundarySupport φ := by
      rw [mem_boundarySupport_iff, Classical.not_not, hasSphereHolomorphicExtensionAt_coe_iff]
      exact ⟨V, hV, hzx ▸ hzV, g, hg, hgf⟩
    rw [← hzx, canonicalExtension_ofReal_of_notMem φ hnot]
    refine ((tendsto_vertical_of_chart hV (hzx ▸ hzV) hg hgf).congr' ?_).limUnder_eq
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact realExtension_of_im_pos φ (by simp [hy])

private lemma isOpen_canonicalExtensionDomain (φ : ℂ → ℂ) :
    IsOpen {z : ℂ | z.im ≠ 0 ∨ ((z.re : ℝ) : OnePoint ℝ) ∉ boundarySupport φ} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  by_cases hzim : z.im ≠ 0
  · exact ⟨{w : ℂ | w.im ≠ 0}, fun _ hw ↦ Or.inl hw, isOpen_im_ne_zero, hzim⟩
  · have hnot := hz.resolve_left hzim
    push Not at hzim
    have hzx : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
    obtain ⟨V, hV, hxV, g, hg, hgf⟩ :=
      hasSphereHolomorphicExtensionAt_coe_iff.mp (not_not.mp hnot)
    refine ⟨V, fun w hwV ↦ ?_, hV, hzx ▸ hxV⟩
    by_cases hwim : w.im ≠ 0
    · exact Or.inl hwim
    · push Not at hwim
      have hwx : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (by simp [hwim])
      exact Or.inr fun hm ↦ hm (hasSphereHolomorphicExtensionAt_coe_iff.mpr
        ⟨V, hV, hwx ▸ hwV, g, hg, hgf⟩)

/-- For any $\varphi$ holomorphic on $\mathbb{C}_+$, `canonicalExtension φ` is holomorphic on the
open domain $(\mathbb{C} \setminus \mathbb{R}) \cup (\mathbb{R} \setminus [\varphi])$. -/
theorem differentiableOn_canonicalExtension {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) :
    DifferentiableOn ℂ (canonicalExtension φ)
      {z : ℂ | z.im ≠ 0 ∨ ((z.re : ℝ) : OnePoint ℝ) ∉ boundarySupport φ} := by
  intro z hz
  by_cases hzim : z.im ≠ 0
  · have hd := (isRealHolomorphic_realExtension hφ).1.differentiableAt
      (isOpen_im_ne_zero.mem_nhds hzim)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_im_ne_zero.mem_nhds hzim] with w hw
    exact canonicalExtension_of_im_ne_zero φ hw
  · have hnot := hz.resolve_left hzim
    push Not at hzim
    have hzx : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hzim])
    obtain ⟨V, hV, hxV, g, hg, hgf⟩ :=
      hasSphereHolomorphicExtensionAt_coe_iff.mp (not_not.mp hnot)
    have hzV : z ∈ V := hzx ▸ hxV
    exact ((hg.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hzV)
        (canonicalExtension_eq_chart hV hg hgf))).differentiableWithinAt

/-- At every real point $x \in \mathbb{R}$ outside $[\varphi]$, `canonicalExtension φ` takes a real
value. -/
theorem canonicalExtension_ofReal_im_eq_zero (φ : ℂ → ℂ) {x : ℝ}
    (hx : (x : OnePoint ℝ) ∉ boundarySupport φ) :
    (canonicalExtension φ (x : ℂ)).im = 0 := by
  obtain ⟨U, hU, hxU, F, hFf, hFdiff, hFinf⟩ := not_not.mp (mem_boundarySupport_iff.not.mp hx)
  have him0 := im_eq_zero_of_sphereExtension (fun z _ ↦ realExtension_conj φ z)
    hU hxU hFf hFdiff hFinf
  rw [coeOnePointReal_coe] at hxU him0
  rwa [canonicalExtension_eq_chart (hU.preimage OnePoint.continuous_coe) hFdiff
    (fun z hz hzim ↦ hFf z hzim hz) hxU]

/-- Outside $[\varphi]$, the real part of `canonicalExtension φ` restricts to a real-analytic
function on every subset $I \subseteq \mathbb{R}$ disjoint from $[\varphi] \cap \mathbb{R}$. -/
theorem analyticOnNhd_re_canonicalExtension {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) {I : Set ℝ}
    (hI : Disjoint I (((↑) : ℝ → OnePoint ℝ) ⁻¹' boundarySupport φ)) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ (canonicalExtension φ (x : ℂ)).re) I := by
  intro x hxI
  have hxnot : (x : OnePoint ℝ) ∉ boundarySupport φ := Set.disjoint_left.mp hI hxI
  have han : AnalyticAt ℂ (canonicalExtension φ) (x : ℂ) :=
    ((differentiableOn_canonicalExtension hφ).analyticOnNhd
      (isOpen_canonicalExtensionDomain φ)) (x : ℂ) (Or.inr (by simpa using hxnot))
  exact (Complex.reCLM.analyticAt _).comp
    ((han.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x))

/-- Liouville characterization of empty boundary support: for $\varphi$ holomorphic on
$\mathbb{C}_+$, $[\varphi] = \emptyset$ if and only if $\varphi$ is equal on $\mathbb{C}_+$ to a
real constant. -/
theorem boundarySupport_eq_empty_iff_eq_real_const {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) :
    boundarySupport φ = ∅ ↔ ∃ c : ℝ, ∀ z ∈ upperHalfPlaneSet, φ z = c := by
  refine ⟨fun hempty ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hdom : {z : ℂ | z.im ≠ 0 ∨ ((z.re : ℝ) : OnePoint ℝ) ∉ boundarySupport φ} = univ := by
      ext z; simp [hempty]
    have hentire : Differentiable ℂ (canonicalExtension φ) :=
      differentiableOn_univ.mp (hdom ▸ differentiableOn_canonicalExtension hφ)
    have hinf : (∞ : OnePoint ℝ) ∉ boundarySupport φ := by simp [hempty]
    obtain ⟨U, hU, hinfU, F, hFf, hFdiff, hFinf⟩ := not_not.mp hinf
    rw [coeOnePointReal_infty] at hinfU
    have hFc := OnePoint.continuousAt_infty'.mp (continuousAt_witness_of_mem hU hFdiff hFinf hinfU)
    rw [coclosedCompact_eq_cocompact] at hFc
    have hU_coc : {z : ℂ | (z : OnePoint ℂ) ∈ U} ∈ cocompact ℂ := by
      change ((↑) : ℂ → OnePoint ℂ) ⁻¹' U ∈ cocompact ℂ
      simpa using ((OnePoint.isOpen_iff_of_mem hinfU).mp hU).2.compl_mem_cocompact
    have hlim : Tendsto (canonicalExtension φ) (cocompact ℂ) (𝓝 (F ∞)) :=
      hFc.congr' (Filter.eventuallyEq_of_mem hU_coc
        (canonicalExtension_eq_chart (hU.preimage OnePoint.continuous_coe) hFdiff
          (fun z hz hzim ↦ hFf z hzim hz)).symm)
    have hconst : ∀ z : ℂ, canonicalExtension φ z = F ∞ :=
      congrFun (hentire.eq_const_of_tendsto_cocompact hlim)
    have h0_im := canonicalExtension_ofReal_im_eq_zero φ (x := 0) (by simp [hempty])
    refine ⟨(F ∞).re, fun z hz ↦ ?_⟩
    rw [← canonicalExtension_of_im_pos φ hz, hconst z]
    exact Complex.ext rfl (by rw [← hconst ((0 : ℝ) : ℂ)]; exact h0_im)
  · rw [eq_empty_iff_forall_notMem]; intro t
    rw [mem_boundarySupport_iff, Classical.not_not, hasSphereHolomorphicExtensionAt_def]
    refine ⟨univ, isOpen_univ, mem_univ _, fun _ ↦ (c : ℂ), fun z hzim _ ↦ ?_,
      differentiableOn_const _, fun _ ↦ by simp only [ite_self]; exact differentiableAt_const _⟩
    rcases lt_or_gt_of_ne hzim with hneg | hpos
    · rw [realExtension_of_im_neg φ hneg, hc (conj z) (by change 0 < (conj z).im; simp [hneg]),
        conj_ofReal]
    · rw [realExtension_of_im_pos φ hpos, hc z hpos]

/-! ### Equality of measure support and boundary support, and unit-disc boundary support -/

private def negOneCircle : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
@[simp] private lemma coe_negOneCircle : (negOneCircle : ℂ) = -1 := rfl

private lemma negOneCircle_mul_self (z : Circle) : negOneCircle * (negOneCircle * z) = z := by
  apply Circle.ext; change (-1 : ℂ) * ((-1 : ℂ) * (z : ℂ)) = (z : ℂ); ring

private def invNegOnePointReal : OnePoint ℝ ≃ₜ OnePoint ℝ :=
  onePointRealHomeomorphCircle.trans
    ((Homeomorph.mulLeft negOneCircle).trans onePointRealHomeomorphCircle.symm)

private lemma invNegOnePointReal_involutive : Function.Involutive invNegOnePointReal := fun s ↦ by
  dsimp only [invNegOnePointReal, Homeomorph.trans_apply]
  change onePointRealHomeomorphCircle.symm
    (negOneCircle * (onePointRealHomeomorphCircle
      (onePointRealHomeomorphCircle.symm (negOneCircle * onePointRealHomeomorphCircle s)))) = s
  rw [onePointRealHomeomorphCircle.apply_symm_apply, negOneCircle_mul_self,
    onePointRealHomeomorphCircle.symm_apply_apply]

@[simp] private lemma invNegOnePointReal_infty :
    invNegOnePointReal ∞ = ((0 : ℝ) : OnePoint ℝ) := by
  apply onePointRealHomeomorphCircle.injective
  dsimp only [invNegOnePointReal, Homeomorph.trans_apply]
  rw [onePointRealHomeomorphCircle_coe, onePointRealHomeomorphCircle.apply_symm_apply,
    onePointRealHomeomorphCircle_infty]
  apply Circle.ext; change (-1 : ℂ) * (1 : ℂ) = (TauCeti.boundaryCayley 0 : ℂ)
  rw [TauCeti.coe_boundaryCayley]; norm_num

@[simp] private lemma invNegOnePointReal_zero :
    invNegOnePointReal ((0 : ℝ) : OnePoint ℝ) = ∞ := by
  rw [← invNegOnePointReal_infty]; exact invNegOnePointReal_involutive ∞

private lemma invNegOnePointReal_coe_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    invNegOnePointReal (x : OnePoint ℝ) = ((-x⁻¹ : ℝ) : OnePoint ℝ) := by
  apply onePointRealHomeomorphCircle.injective
  dsimp only [invNegOnePointReal, Homeomorph.trans_apply]
  rw [onePointRealHomeomorphCircle_coe, onePointRealHomeomorphCircle.apply_symm_apply,
    onePointRealHomeomorphCircle_coe]
  apply Circle.ext
  change (-1 : ℂ) * (TauCeti.boundaryCayley x : ℂ) = (TauCeti.boundaryCayley (-x⁻¹) : ℂ)
  rw [TauCeti.coe_boundaryCayley, TauCeti.coe_boundaryCayley]; push_cast
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  have h1 : (x : ℂ) + I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
  have h2 : -(x : ℂ)⁻¹ + I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [add_im, neg_im, inv_im, ofReal_im, neg_zero, zero_div, I_im, zero_add] at this
    norm_num at this
  rw [mul_div_assoc', div_eq_div_iff h1 h2]
  have h1_c : (x : ℂ) * (x : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hxC
  calc
    (-1 : ℂ) * ((x : ℂ) - I) * (-(x : ℂ)⁻¹ + I)
      = ((x : ℂ) * (x : ℂ)⁻¹) - I * (x : ℂ) - I * (x : ℂ)⁻¹ + I ^ 2 := by ring
    _ = 1 - I * (x : ℂ) - I * (x : ℂ)⁻¹ - 1 := by rw [h1_c, I_sq]; ring
    _ = -((x : ℂ) * (x : ℂ)⁻¹) - I * (x : ℂ)⁻¹ - I * (x : ℂ) - I ^ 2 := by
        rw [h1_c, I_sq]; ring
    _ = (-(x : ℂ)⁻¹ - I) * ((x : ℂ) + I) := by ring

private lemma atomicKernel_invNegOnePointReal (s : OnePoint ℝ) {z : ℂ} (hz : z ≠ 0) :
    atomicKernel (invNegOnePointReal s) (-1 / z) = atomicKernel s z := by
  induction s using OnePoint.rec with
  | infty =>
    rw [invNegOnePointReal_infty, atomicKernel_coe, atomicKernel_infty]; push_cast
    rw [show (1 : ℂ) + 0 * (-1 / z) = 1 by ring, show (0 : ℂ) - -1 / z = z⁻¹ by ring,
      one_div, inv_inv]
  | coe x =>
    by_cases hx : x = 0
    · subst hx; rw [invNegOnePointReal_zero, atomicKernel_infty, atomicKernel_coe]; push_cast
      rw [show (1 : ℂ) + 0 * z = 1 by ring, show (0 : ℂ) - z = -z by ring,
        show (-1 : ℂ) / z = -(z⁻¹) by ring, div_neg, one_div]
    · rw [invNegOnePointReal_coe_of_ne_zero hx, atomicKernel_coe, atomicKernel_coe]
      have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
      push_cast
      by_cases hxz : (x : ℂ) - z = 0
      · have hzx : z = (x : ℂ) := (sub_eq_zero.mp hxz).symm
        subst hzx
        have hden0 : -(x : ℂ)⁻¹ - -1 / (x : ℂ) = 0 := by
          rw [neg_div, one_div, sub_neg_eq_add, neg_add_cancel]
        rw [hden0, sub_self, div_zero, div_zero]
      · have hden2 : -(x : ℂ)⁻¹ - -1 / z ≠ 0 := fun h0 ↦ hxz <| by
          have := congrArg ((x : ℂ) * z * ·) h0; field_simp [hxC, hz] at this
          linear_combination this
        rw [div_eq_div_iff hden2 hxz, neg_div, one_div]
        have hx1 : (x : ℂ) * (x : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hxC
        have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
        calc
          (1 + -(x : ℂ)⁻¹ * -z⁻¹) * ((x : ℂ) - z)
            = (x : ℂ) - z + ((x : ℂ) * (x : ℂ)⁻¹) * z⁻¹ - (x : ℂ)⁻¹ * (z * z⁻¹) := by ring
          _ = (x : ℂ) - z + z⁻¹ - (x : ℂ)⁻¹ := by rw [hx1, hz1]; ring
          _ = -((x : ℂ) * (x : ℂ)⁻¹) * z + (x : ℂ) * (z * z⁻¹) + z⁻¹ - (x : ℂ)⁻¹ := by
              rw [hx1, hz1]; ring
          _ = (1 + (x : ℂ) * z) * (-(x : ℂ)⁻¹ - -z⁻¹) := by ring

private lemma half_dist_le_norm_sub {x x₀ δ : ℝ} {z : ℂ} (hx : 2 * δ ≤ |x - x₀|)
    (hz : z ∈ ball (x₀ : ℂ) δ) : |x - x₀| / 2 ≤ ‖(x : ℂ) - z‖ := by
  have hz_lt : ‖z - (x₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hz
  have htri : ‖(x : ℂ) - (x₀ : ℂ)‖ - ‖z - (x₀ : ℂ)‖ ≤ ‖(x : ℂ) - z‖ := by
    simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le ((x : ℂ) - (x₀ : ℂ)) (z - (x₀ : ℂ))
  have hxx₀ : ‖(x : ℂ) - (x₀ : ℂ)‖ = |x - x₀| := by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

private lemma finite_notMem_support_iff_notMem_boundarySupport {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) (x₀ : ℝ) :
    (x₀ : OnePoint ℝ) ∉ (representingMeasure φ).support ↔
      (x₀ : OnePoint ℝ) ∉ boundarySupport φ := by
  let ν := representingMeasure φ
  let ρ := realPartMeasure ν
  have hreal_ext : ∀ z : ℂ, z.im ≠ 0 → realExtension φ z = nevanlinnaIntegral (φ I).re ν z := by
    intro z hzim
    rcases lt_or_gt_of_ne hzim with hneg | hpos
    · rw [realExtension_of_im_neg φ hneg,
        representingMeasure_spec hφ him (by change 0 < (conj z).im; simp [hneg]),
        ← nevanlinnaIntegral_conj, conj_conj]
    · rw [realExtension_of_im_pos φ hpos, representingMeasure_spec hφ him hpos]
  refine ⟨fun hnsupp ↦ ?_, fun hnbd ↦ ?_⟩
  · obtain ⟨U, hUnhds, hU0⟩ := Measure.notMem_support_iff_exists.mp hnsupp
    obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp
      (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hUnhds)
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hρ0 : ρ (ball x₀ (2 * δ)) = 0 := by
      rw [show 2 * δ = r by dsimp [δ]; ring, realPartMeasure_apply]
      exact measure_mono_null (image_subset_iff.mpr hball_sub) hU0
    have hae : ∀ᵐ x ∂ρ, 2 * δ ≤ |x - x₀| :=
      (measure_eq_zero_iff_ae_notMem.mp hρ0).mono fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, not_lt] at hx; exact hx
    rw [mem_boundarySupport_iff, Classical.not_not, hasSphereHolomorphicExtensionAt_coe_iff]
    let K : ℂ → ℝ → ℂ := fun z x ↦ (1 + (x : ℂ) * z) / ((x : ℂ) - z)
    let K' : ℂ → ℝ → ℂ := fun z x ↦ (1 + (x : ℂ) ^ 2) / ((x : ℂ) - z) ^ 2
    refine ⟨ball (x₀ : ℂ) δ, isOpen_ball, mem_ball_self hδ,
      fun z ↦ ((φ I).re : ℂ) + (ν.real {∞} : ℂ) * z + ∫ x : ℝ, K z x ∂ρ, ?_, fun z _ hzim ↦ ?_⟩
    · refine (((differentiableOn_const _).add (differentiableOn_id.const_mul _)).add
        fun z₀ hz₀ ↦ ?_)
      let B : ℝ := (1 + 2 * |x₀| ^ 2) / δ ^ 2 + 8
      have hK_meas : ∀ z : ℂ, AEStronglyMeasurable (K z) ρ := fun z ↦
        ((measurable_const.add (Complex.measurable_ofReal.mul_const z)).div
          (Complex.measurable_ofReal.sub measurable_const)).aestronglyMeasurable
      have hK'_meas : AEStronglyMeasurable (K' z₀) ρ :=
        ((measurable_const.add (Complex.measurable_ofReal.pow_const 2)).div
          ((Complex.measurable_ofReal.sub measurable_const).pow_const 2)).aestronglyMeasurable
      have hK_int : Integrable (K z₀) ρ := by
        refine Integrable.of_bound (hK_meas z₀) ((1 + |x₀| * ‖z₀‖) / δ + 2 * ‖z₀‖)
          (hae.mono fun x hx ↦ ?_)
        set t : ℝ := |x - x₀|
        have ht_δ : δ ≤ t / 2 := by linarith
        have ht_ne : t ≠ 0 := by linarith
        have hden := half_dist_le_norm_sub hx hz₀
        have hx_le : |x| ≤ t + |x₀| := by simpa [t] using abs_sub_le x x₀ 0
        have hnum : ‖1 + (x : ℂ) * z₀‖ ≤ 1 + (t + |x₀|) * ‖z₀‖ :=
          ((norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs])).trans (by gcongr)
        have ht_pos : 0 < t / 2 := hδ.trans_le ht_δ
        dsimp only [K]; rw [norm_div]
        calc
          ‖1 + (x : ℂ) * z₀‖ / ‖(x : ℂ) - z₀‖
            ≤ (1 + |x₀| * ‖z₀‖ + t * ‖z₀‖) / ‖(x : ℂ) - z₀‖ := by
              have := ht_pos.trans_le hden; gcongr; linarith
          _ = (1 + |x₀| * ‖z₀‖) / ‖(x : ℂ) - z₀‖ + (t * ‖z₀‖) / ‖(x : ℂ) - z₀‖ := add_div _ _ _
          _ ≤ (1 + |x₀| * ‖z₀‖) / δ + (t * ‖z₀‖) / (t / 2) := by gcongr; exact ht_δ.trans hden
          _ = (1 + |x₀| * ‖z₀‖) / δ + 2 * ‖z₀‖ := by congr 1; field_simp [ht_ne]
      have hdb : ∀ᵐ x ∂ρ, ∀ z ∈ ball (x₀ : ℂ) δ, ‖K' z x‖ ≤ B ∧ HasDerivAt (K · x) (K' z x) z := by
        refine hae.mono fun x hx z hz ↦ ?_
        set t : ℝ := |x - x₀|
        have ht_δ : δ ≤ t / 2 := by linarith
        have ht_ne : t ≠ 0 := by linarith
        have ht_pos : 0 < t / 2 := hδ.trans_le ht_δ
        have hden := half_dist_le_norm_sub hx hz
        have hne : (x : ℂ) - z ≠ 0 := norm_pos_iff.mp (ht_pos.trans_le hden)
        refine ⟨?_, ?_⟩
        · have hx_le : |x| ≤ t + |x₀| := by simpa [t] using abs_sub_le x x₀ 0
          have hsq : x ^ 2 ≤ (t + |x₀|) ^ 2 := by
            rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2
          have hx2_le : 1 + x ^ 2 ≤ (1 + 2 * |x₀| ^ 2) + 2 * t ^ 2 := by
            nlinarith [sq_nonneg (t - |x₀|)]
          have hnum_eq : ‖(1 : ℂ) + (x : ℂ) ^ 2‖ = 1 + x ^ 2 := by
            rw [show (1 : ℂ) + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          dsimp only [K', B]; rw [norm_div, norm_pow, hnum_eq]
          calc
            (1 + x ^ 2) / ‖(x : ℂ) - z‖ ^ 2
              ≤ ((1 + 2 * |x₀| ^ 2) + 2 * t ^ 2) / ‖(x : ℂ) - z‖ ^ 2 := by gcongr
            _ = (1 + 2 * |x₀| ^ 2) / ‖(x : ℂ) - z‖ ^ 2 + (2 * t ^ 2) / ‖(x : ℂ) - z‖ ^ 2 :=
                add_div _ _ _
            _ ≤ (1 + 2 * |x₀| ^ 2) / δ ^ 2 + (2 * t ^ 2) / (t / 2) ^ 2 := by
                gcongr; exact ht_δ.trans hden
            _ = (1 + 2 * |x₀| ^ 2) / δ ^ 2 + 8 := by congr 1; field_simp [ht_ne]; ring
        · exact (((hasDerivAt_const z (1 : ℂ)).add
            ((hasDerivAt_id z).const_mul (x : ℂ))).div
            ((hasDerivAt_const z (x : ℂ)).sub (hasDerivAt_id z)) hne).congr_deriv
            (by simp only [K', Pi.sub_apply, Pi.add_apply, id_eq]; congr 1; ring)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_ball.mem_nhds hz₀)
        (Eventually.of_forall hK_meas) hK_int hK'_meas (hdb.mono fun _ h z hz ↦ (h z hz).1)
        (integrable_const B) (hdb.mono fun _ h z hz ↦ (h z hz).2)).2.differentiableAt
        |>.differentiableWithinAt
    · rw [hreal_ext z hzim, nevanlinnaIntegral_eq_add_integral_realPartMeasure (φ I).re ν hzim]
  · obtain ⟨V, hV, hxV, g, hgdiff, hgf⟩ :=
      hasSphereHolomorphicExtensionAt_coe_iff.mp (not_not.mp hnbd)
    obtain ⟨r, hr, hball_V⟩ := Metric.isOpen_iff.mp hV (x₀ : ℂ) hxV
    let δ : ℝ := r / 3
    have hδ : 0 < δ := by positivity
    let R : Set ℂ := Icc (x₀ - δ) (x₀ + δ) ×ℂ Icc 0 δ
    have hR_sub : R ⊆ V := fun z hzR ↦ hball_V <| by
      obtain ⟨hzre, hzim⟩ := mem_reProdIm.mp hzR
      rw [mem_ball, dist_eq_norm]
      have hre_le : |(z - (x₀ : ℂ)).re| ≤ δ := by
        simp only [sub_re, ofReal_re]
        exact abs_sub_le_iff.mpr ⟨by linarith [hzre.2], by linarith [hzre.1]⟩
      have him_le : |(z - (x₀ : ℂ)).im| ≤ δ := by
        simp only [sub_im, ofReal_im, sub_zero, abs_of_nonneg hzim.1]; exact hzim.2
      have hsum := Complex.norm_le_abs_re_add_abs_im (z - (x₀ : ℂ))
      dsimp only [δ] at hre_le him_le; linarith
    classical
    let G : ℂ → ℂ := fun z ↦ if z ∈ V then g z else φ z
    have hG_rep : ∀ z ∈ upperHalfPlaneSet,
        G z = (ν.real {∞} : ℂ) * z + ∫ x, TauCeti.nevanlinnaKernel z x ∂ρ + (φ I).re := by
      intro z hz
      have hGz : G z = φ z := by
        dsimp only [G]; split_ifs with hzV
        · rw [hgf z hzV (ne_of_gt hz), realExtension_of_im_pos φ hz]
        · rfl
      rw [hGz, representingMeasure_spec hφ him hz,
        nevanlinnaIntegral_eq_add_integral_realPartMeasure (φ I).re ν (ne_of_gt hz)]
      simp only [TauCeti.nevanlinnaKernel_def]; ring
    have hG_cont : ContinuousOn (fun z ↦ (G z).im) R :=
      continuous_im.comp_continuousOn ((hgdiff.continuousOn.mono hR_sub).congr
        fun z hz ↦ by dsimp only [G]; simp [hR_sub hz])
    have hG_zero : ∀ u ∈ Icc (x₀ - δ) (x₀ + δ), (G (u : ℂ)).im = 0 := fun u hu ↦ by
      have huV : (u : ℂ) ∈ V := hR_sub (mem_reProdIm.mpr ⟨by simpa using hu, by simp [hδ.le]⟩)
      have hunot : (u : OnePoint ℝ) ∉ boundarySupport φ := fun hm ↦
        hm (hasSphereHolomorphicExtensionAt_coe_iff.mpr ⟨V, hV, huV, g, hgdiff, hgf⟩)
      dsimp only [G]; simp only [huV, ↓reduceIte,
        ← canonicalExtension_eq_chart hV hgdiff hgf huV]
      exact canonicalExtension_ofReal_im_eq_zero φ hunot
    have hIcc0 :=
      TauCeti.measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hG_rep (by linarith) hδ hG_cont hG_zero
    exact Measure.notMem_support_iff_exists.mpr ⟨((↑) : ℝ → OnePoint ℝ) '' Ioo (x₀ - δ) (x₀ + δ),
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Ioo).mem_nhds
        ⟨x₀, ⟨by linarith, by linarith⟩, rfl⟩,
      by rw [← realPartMeasure_apply]; exact measure_mono_null Ioo_subset_Icc_self hIcc0⟩

/-- For any holomorphic function $\varphi$ on $\mathbb{C}_+$ with $\mathrm{Im}\,\varphi \ge 0$, the
support of its representing Radon measure $\lambda$ on $\overline{\mathbb{R}}$ equals its boundary
support $[\varphi]$. -/
theorem support_representingMeasure_eq_boundarySupport {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) :
    (representingMeasure φ).support = boundarySupport φ := by
  ext t; rw [← not_iff_not]
  induction t using OnePoint.rec with
  | coe x₀ => exact finite_notMem_support_iff_notMem_boundarySupport hφ him x₀
  | infty =>
    let ψ : ℂ → ℂ := fun z ↦ φ (-1 / z)
    have hmaps_inv : MapsTo (fun z : ℂ ↦ -1 / z) upperHalfPlaneSet upperHalfPlaneSet := by
      intro z hz
      have hzim : 0 < z.im := hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzim
      change 0 < (-1 / z).im; rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
      exact div_pos hzim (normSq_pos.mpr hz0)
    have hdiff_inv : DifferentiableOn ℂ (fun z : ℂ ↦ -1 / z) upperHalfPlaneSet :=
      (differentiableOn_const (-1 : ℂ)).div differentiableOn_id fun z hz h0 ↦ by
        have hzim : 0 < z.im := hz; simp [h0] at hzim
    have hψ : DifferentiableOn ℂ ψ upperHalfPlaneSet := hφ.comp hdiff_inv hmaps_inv
    have hψ_im : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (ψ z).im := fun z hz ↦ him _ (hmaps_inv hz)
    have hrep_ψ : representingMeasure ψ = (representingMeasure φ).map invNegOnePointReal := by
      refine eq_representingMeasure_of_eq (α := (φ I).re) fun z hz ↦ ?_
      have hz0 : z ≠ 0 := fun h ↦ by have hzim : 0 < z.im := hz; simp [h] at hzim
      dsimp only [ψ]
      rw [representingMeasure_spec hφ him (hmaps_inv hz), nevanlinnaIntegral_def,
        nevanlinnaIntegral_def, invNegOnePointReal.measurableEmbedding.integral_map]
      congr 1; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
      have key := atomicKernel_invNegOnePointReal (invNegOnePointReal s) hz0
      rwa [invNegOnePointReal_involutive s] at key
    have hsupp_iff : ∞ ∉ (representingMeasure φ).support ↔
        ((0 : ℝ) : OnePoint ℝ) ∉ (representingMeasure ψ).support := by
      rw [hrep_ψ, Measure.notMem_support_iff_exists, Measure.notMem_support_iff_exists]
      refine ⟨fun ⟨U, hU, hU0⟩ ↦ ⟨invNegOnePointReal.symm ⁻¹' U,
        invNegOnePointReal.symm.continuous.continuousAt.preimage_mem_nhds
          (by rw [← invNegOnePointReal_infty, invNegOnePointReal.symm_apply_apply]; exact hU),
        ?_⟩, fun ⟨V, hV, hV0⟩ ↦ ⟨invNegOnePointReal ⁻¹' V,
          invNegOnePointReal.continuous.continuousAt.preimage_mem_nhds
            (by rw [invNegOnePointReal_infty]; exact hV), ?_⟩⟩
      · rw [invNegOnePointReal.measurableEmbedding.map_apply]
        have hpre : invNegOnePointReal ⁻¹' (invNegOnePointReal.symm ⁻¹' U) = U := by
          ext s; simp only [mem_preimage]
          rw [Homeomorph.symm_apply_apply]
        rwa [hpre]
      · rwa [invNegOnePointReal.measurableEmbedding.map_apply] at hV0
    have hreal_ψ : ∀ w : ℂ, w.im ≠ 0 → realExtension ψ w = realExtension φ (-w⁻¹) := fun w hw ↦ by
      have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · have hneg_inv : (-w⁻¹).im < 0 := by
          rw [neg_im, inv_im, neg_div, neg_neg]
          exact div_neg_of_neg_of_pos hneg (normSq_pos.mpr hw0)
        rw [realExtension_of_im_neg ψ hneg, realExtension_of_im_neg φ hneg_inv]
        dsimp only [ψ]; rw [show conj (-w⁻¹) = -1 / conj w by simp [neg_div, one_div]]
      · have hpos_inv : 0 < (-w⁻¹).im := by
          rw [neg_im, inv_im, neg_div, neg_neg]
          exact div_pos hpos (normSq_pos.mpr hw0)
        rw [realExtension_of_im_pos ψ hpos, realExtension_of_im_pos φ hpos_inv]
        dsimp only [ψ]; rw [neg_div, one_div]
    have hbd_iff : ∞ ∉ boundarySupport φ ↔ ((0 : ℝ) : OnePoint ℝ) ∉ boundarySupport ψ := by
      rw [mem_boundarySupport_iff, mem_boundarySupport_iff, Classical.not_not, Classical.not_not,
        hasSphereHolomorphicExtensionAt_infty_iff, hasSphereHolomorphicExtensionAt_coe_iff]
      refine ⟨fun ⟨r, hr, g, hgdiff, hgf⟩ ↦ ?_, fun ⟨V, hV, h0V, h, hhdiff, hhf⟩ ↦ ?_⟩
      · refine ⟨ball (0 : ℂ) r, isOpen_ball, by simpa using hr, fun w : ℂ ↦ g (-w),
          hgdiff.comp (differentiableOn_neg (ball (0 : ℂ) r)) (fun w hw ↦ by simpa using hw),
          fun w hw hwim ↦ ?_⟩
        have hw0 : w ≠ 0 := fun h0 ↦ hwim (by simp [h0])
        have hmim : (-w⁻¹).im ≠ 0 := by
          rw [neg_im, inv_im, neg_div, neg_neg]; exact div_ne_zero hwim (normSq_pos.mpr hw0).ne'
        have heq := hgf (-w⁻¹) hmim (by simpa [norm_neg, norm_inv] using mem_ball_zero_iff.mp hw)
        rw [neg_inv, inv_inv] at heq; dsimp only
        rw [heq, hreal_ψ w hwim, show (-w)⁻¹ = -w⁻¹ by ring]
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (0 : ℂ) (by simpa using h0V)
        refine ⟨r, hr, fun w : ℂ ↦ h (-w),
          (hhdiff.mono hball).comp (differentiableOn_neg (ball (0 : ℂ) r))
            (fun w hw ↦ by simpa using hw),
          fun z hzim hz_inv ↦ ?_⟩
        have hz0 : z ≠ 0 := fun h0 ↦ hzim (by simp [h0])
        have hw_im : (-z⁻¹).im ≠ 0 := by
          rw [neg_im, inv_im, neg_div, neg_neg]; exact div_ne_zero hzim (normSq_pos.mpr hz0).ne'
        have hinv_neg : (-z⁻¹)⁻¹ = -z := by rw [inv_neg, inv_inv]
        dsimp only
        rw [hhf (-z⁻¹) (hball (by simpa [mem_ball_zero_iff, norm_inv] using hz_inv)) hw_im,
          hreal_ψ (-z⁻¹) hw_im, hinv_neg, neg_neg]
    rw [hsupp_iff, hbd_iff]
    exact finite_notMem_support_iff_notMem_boundarySupport hψ hψ_im 0

/-- Purely imaginary Schwarz reflection of $f : \mathbb{C} \to \mathbb{C}$ from the open unit disk
$D = \{z \in \mathbb{C} \mid \|z\| < 1\}$ to $\mathbb{C} \setminus \mathbb{T}$ via
$\overline{F(\overline{z})} = -F(1 / z)$. -/
def discImaginaryExtension (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖z‖ < 1 then f z else if 1 < ‖z‖ then -conj (f (1 / conj z)) else 0

/-- Unfolding lemma for `discImaginaryExtension`. -/
theorem discImaginaryExtension_def (f : ℂ → ℂ) (z : ℂ) : discImaginaryExtension f z =
    if ‖z‖ < 1 then f z else if 1 < ‖z‖ then -conj (f (1 / conj z)) else 0 := by
  rw [discImaginaryExtension]

/-- Purely imaginary reflection relation $\overline{F(\overline{z})} = -F(1 / z)$ for $z \neq 0$
with $\|z\| \neq 1$. -/
theorem conj_discImaginaryExtension_conj (f : ℂ → ℂ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1) :
    conj (discImaginaryExtension f (conj z)) = -discImaginaryExtension f (1 / z) := by
  rcases lt_or_gt_of_ne hz1 with hlt | hgt
  · have hlt_c : ‖conj z‖ < 1 := by simpa using hlt
    have hgt_i : 1 < ‖1 / z‖ := by
      rw [one_div, norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hlt
    rw [discImaginaryExtension_def, discImaginaryExtension_def,
      ite_eq_left hlt_c, ite_eq_right (not_lt_of_gt hgt_i), ite_eq_left hgt_i]
    simp [one_div]
  · have hgt_c : 1 < ‖conj z‖ := by simpa using hgt
    have hlt_i : ‖1 / z‖ < 1 := by rw [one_div, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    rw [discImaginaryExtension_def, discImaginaryExtension_def,
      ite_eq_right (not_lt_of_gt hgt_c), ite_eq_left hgt_c, ite_eq_left hlt_i]
    simp [one_div]

/-- Boundary support $[f] \subseteq \mathbb{T}$ of a function $f$ on the open unit disk $D$, defined
as the complement in $\mathbb{T}$ of the points to a neighborhood of which
`discImaginaryExtension f` extends holomorphically in $\mathbb{C}$. -/
def discBoundarySupport (f : ℂ → ℂ) : Set Circle :=
  {ζ : Circle | ¬ ∃ V : Set ℂ, IsOpen V ∧ (ζ : ℂ) ∈ V ∧
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ ∀ z ∈ V, ‖z‖ ≠ 1 → g z = discImaginaryExtension f z}

/-- Unfolding lemma for `discBoundarySupport`. -/
theorem discBoundarySupport_def (f : ℂ → ℂ) : discBoundarySupport f =
    {ζ : Circle | ¬ ∃ V : Set ℂ, IsOpen V ∧ (ζ : ℂ) ∈ V ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧
        ∀ z ∈ V, ‖z‖ ≠ 1 → g z = discImaginaryExtension f z} := by rw [discBoundarySupport]

/-- Membership characterization for `discBoundarySupport`. -/
@[simp, grind =] theorem mem_discBoundarySupport_iff {f : ℂ → ℂ} {ζ : Circle} :
    ζ ∈ discBoundarySupport f ↔ ¬ ∃ V : Set ℂ, IsOpen V ∧ (ζ : ℂ) ∈ V ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧
        ∀ z ∈ V, ‖z‖ ≠ 1 → g z = discImaginaryExtension f z := Iff.rfl

/-- Boundary homeomorphism $\overline{\mathbb{R}} \simeq \mathbb{T}$ induced by
`cayleyToDisk` ($x \mapsto (i - x)/(i + x)$, $\infty \mapsto -1$). -/
def cayleyBoundaryHomeomorph : OnePoint ℝ ≃ₜ Circle :=
  onePointRealHomeomorphCircle.trans (Homeomorph.mulLeft negOneCircle)

/-- At a finite boundary point $x \in \mathbb{R}$, `cayleyBoundaryHomeomorph` agrees with
`cayleyToDisk x`. -/
@[simp] theorem coe_cayleyBoundaryHomeomorph_coe (x : ℝ) :
    (cayleyBoundaryHomeomorph (x : OnePoint ℝ) : ℂ) = cayleyToDisk (x : ℂ) := by
  dsimp only [cayleyBoundaryHomeomorph, Homeomorph.trans_apply]
  rw [onePointRealHomeomorphCircle_coe, cayleyToDisk_eq_neg]
  change (-1 : ℂ) * (TauCeti.boundaryCayley x : ℂ) = -(((x : ℂ) - I) / ((x : ℂ) + I))
  rw [TauCeti.coe_boundaryCayley, neg_one_mul]

/-- At $\infty$, `cayleyBoundaryHomeomorph` evaluates to $-1 \in \mathbb{T}$. -/
@[simp] theorem coe_cayleyBoundaryHomeomorph_infty :
    (cayleyBoundaryHomeomorph ∞ : ℂ) = -1 := by simp [cayleyBoundaryHomeomorph]

private lemma diskToUpperHalfPlane_im (z : ℂ) :
    (diskToUpperHalfPlane z).im = (1 - normSq z) / normSq (1 + z) := by
  rw [diskToUpperHalfPlane_def, div_im]
  simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, one_re, one_im, add_re, add_im,
    normSq_apply]; ring

private lemma one_add_cayleyToDisk_ne_zero {w : ℂ} (hw : I + w ≠ 0) : 1 + cayleyToDisk w ≠ 0 := by
  rw [cayleyToDisk_def]; intro h0
  have := congrArg (· * (I + w)) h0; field_simp [hw] at this
  have him := congrArg Complex.im this; simp at him

private lemma realExtension_diskToUpperHalfPlane {φ ϕ : ℂ → ℂ}
    (hφϕ : ∀ w ∈ upperHalfPlaneSet, φ w = I * ϕ (cayleyToDisk w)) {z : ℂ}
    (hz_neg1 : 1 + z ≠ 0) (hz_norm : ‖z‖ ≠ 1) :
    realExtension φ (diskToUpperHalfPlane z) = I * discImaginaryExtension ϕ z := by
  have hden_pos : 0 < normSq (1 + z) := normSq_pos.mpr hz_neg1
  rcases lt_or_gt_of_ne hz_norm with hlt | hgt
  · have hnsq_lt : normSq z < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    have hw_pos : 0 < (diskToUpperHalfPlane z).im := by
      rw [diskToUpperHalfPlane_im]; exact div_pos (by linarith) hden_pos
    rw [realExtension_of_im_pos φ hw_pos, hφϕ _ hw_pos,
      cayleyToDisk_diskToUpperHalfPlane hz_neg1, discImaginaryExtension_def]; simp [hlt]
  · have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hgt; norm_num at hgt
    have hcz0 : conj z ≠ 0 := star_ne_zero.mpr hz0
    have hnsq_gt : 1 < normSq z := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    have hw_neg : (diskToUpperHalfPlane z).im < 0 := by
      rw [diskToUpperHalfPlane_im]; exact div_neg_of_neg_of_pos (by linarith) hden_pos
    have hc_neg1 : 1 + conj z ≠ 0 := fun h ↦ hz_neg1 (by simpa using congrArg conj h)
    have h1_neg1 : 1 + 1 / conj z ≠ 0 := fun h ↦ hc_neg1 <| by
      have := congrArg (conj z * ·) h; field_simp [hcz0] at this; linear_combination this
    have hc_disk : conj (diskToUpperHalfPlane z) = diskToUpperHalfPlane (1 / conj z) := by
      rw [diskToUpperHalfPlane_def, diskToUpperHalfPlane_def, map_div₀, map_mul, conj_I,
        map_sub, map_add, map_one, div_eq_div_iff hc_neg1 h1_neg1]; field_simp [hcz0]; ring
    rw [realExtension_of_im_neg φ hw_neg, hφϕ _ (by simp [hw_neg]), hc_disk,
      cayleyToDisk_diskToUpperHalfPlane h1_neg1, map_mul, conj_I, discImaginaryExtension_def]
    simp only [not_lt_of_gt hgt, hgt, ↓reduceIte]; ring

/-- Under the Cayley correspondence $\varphi(w) = i\,\phi(\mathrm{cayleyToDisk}(w))$ on
$\mathbb{C}_+$, the boundary support $[\varphi] \subseteq \overline{\mathbb{R}}$ corresponds via
`cayleyBoundaryHomeomorph` to the unit-disc boundary support $[\phi] \subseteq \mathbb{T}$. -/
theorem mem_discBoundarySupport_cayleyBoundaryHomeomorph_iff {φ ϕ : ℂ → ℂ}
    (hφϕ : ∀ w ∈ upperHalfPlaneSet, φ w = I * ϕ (cayleyToDisk w)) (s : OnePoint ℝ) :
    cayleyBoundaryHomeomorph s ∈ discBoundarySupport ϕ ↔ s ∈ boundarySupport φ := by
  rw [mem_discBoundarySupport_iff, mem_boundarySupport_iff, not_iff_not]
  induction s using OnePoint.rec with
  | coe x₀ =>
    rw [hasSphereHolomorphicExtensionAt_coe_iff]
    have hx₀_I : I + (x₀ : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
    refine ⟨fun ⟨V, hV, hζV, g, hgdiff, hgf⟩ ↦ ?_, fun ⟨W, hW, hxW, h, hhdiff, hhf⟩ ↦ ?_⟩
    · let W : Set ℂ := {w : ℂ | I + w ≠ 0 ∧ cayleyToDisk w ∈ V}
      have hcont_c : ContinuousOn cayleyToDisk {w : ℂ | I + w ≠ 0} := by
        rw [funext cayleyToDisk_def]; exact (continuousOn_const.sub continuousOn_id).div
          (continuousOn_const.add continuousOn_id) fun _ hw ↦ hw
      have hdiff_c : DifferentiableOn ℂ cayleyToDisk W := by
        rw [funext cayleyToDisk_def]; exact ((differentiableOn_const I).sub differentiableOn_id).div
          ((differentiableOn_const I).add differentiableOn_id) fun _ hw ↦ hw.1
      refine ⟨W, hcont_c.isOpen_inter_preimage
        (isOpen_ne.preimage (continuous_const.add continuous_id)) hV,
        ⟨hx₀_I, by simpa using hζV⟩, fun w ↦ I * g (cayleyToDisk w),
        (hgdiff.comp hdiff_c fun _ hw ↦ hw.2).const_mul I, fun w hw hwim ↦ ?_⟩
      have hc1 := one_add_cayleyToDisk_ne_zero hw.1
      have hnorm_ne : ‖cayleyToDisk w‖ ≠ 1 := fun hn1 ↦ hwim <| by
        rw [← diskToUpperHalfPlane_cayleyToDisk hw.1, diskToUpperHalfPlane_im,
          normSq_eq_norm_sq, hn1]; simp
      dsimp only; rw [hgf _ hw.2 hnorm_ne, ← realExtension_diskToUpperHalfPlane hφϕ hc1 hnorm_ne,
        diskToUpperHalfPlane_cayleyToDisk hw.1]
    · let V : Set ℂ := {z : ℂ | 1 + z ≠ 0 ∧ diskToUpperHalfPlane z ∈ W}
      have hcont_d : ContinuousOn diskToUpperHalfPlane {z : ℂ | 1 + z ≠ 0} := by
        rw [funext diskToUpperHalfPlane_def]
        exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
          (continuousOn_const.add continuousOn_id) fun _ hz ↦ hz
      have hdiff_d : DifferentiableOn ℂ diskToUpperHalfPlane V := by
        rw [funext diskToUpperHalfPlane_def]
        exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).const_mul I).div
          ((differentiableOn_const (1 : ℂ)).add differentiableOn_id) fun _ hz ↦ hz.1
      refine ⟨V, hcont_d.isOpen_inter_preimage
        (isOpen_ne.preimage (continuous_const.add continuous_id)) hW,
        ⟨by simpa using one_add_cayleyToDisk_ne_zero hx₀_I,
          by simpa [diskToUpperHalfPlane_cayleyToDisk hx₀_I] using hxW⟩,
        fun z ↦ -I * h (diskToUpperHalfPlane z),
        (hhdiff.comp hdiff_d fun _ hz ↦ hz.2).const_mul (-I), fun z hz hznorm ↦ ?_⟩
      have hwim : (diskToUpperHalfPlane z).im ≠ 0 := by
        rw [diskToUpperHalfPlane_im]
        have hnsq_ne : 1 - normSq z ≠ 0 := fun h0 ↦ hznorm <| by
          rw [normSq_eq_norm_sq] at h0; nlinarith [norm_nonneg z]
        exact div_ne_zero hnsq_ne (normSq_pos.mpr hz.1).ne'
      dsimp only; rw [hhf _ hz.2 hwim, realExtension_diskToUpperHalfPlane hφϕ hz.1 hznorm]
      linear_combination -discImaginaryExtension ϕ z * I_sq
  | infty =>
    rw [hasSphereHolomorphicExtensionAt_infty_iff, coe_cayleyBoundaryHomeomorph_infty]
    let toDisk : ℂ → ℂ := fun u ↦ (I * u - 1) / (I * u + 1)
    let fromDisk : ℂ → ℂ := fun z ↦ -I * (1 + z) / (1 - z)
    refine ⟨fun ⟨V, hV, hm1V, g, hgdiff, hgf⟩ ↦ ?_, fun ⟨r, hr, h, hhdiff, hhf⟩ ↦ ?_⟩
    · have hcont_td : ContinuousAt toDisk 0 :=
        (((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const) (by simp))
      obtain ⟨δ, hδ, hball_td⟩ := Metric.mem_nhds_iff.mp
        (hcont_td.preimage_mem_nhds (hV.mem_nhds (by simpa [toDisk] using hm1V)))
      let r : ℝ := min δ (1 / 2)
      have hr : 0 < r := lt_min hδ (by positivity)
      have hden_ne : ∀ u ∈ ball (0 : ℂ) r, I * u + 1 ≠ 0 := fun u hu h0 ↦ by
        have hlt : ‖u‖ < 1 / 2 := (mem_ball_zero_iff.mp hu).trans_le (min_le_right _ _)
        have h1 : ‖I * u‖ = 1 := by rw [show I * u = -1 by linear_combination h0]; simp
        rw [norm_mul, norm_I, one_mul] at h1; linarith
      refine ⟨r, hr, fun u ↦ I * g (toDisk u),
        (hgdiff.comp (((differentiableOn_id.const_mul I).sub (differentiableOn_const 1)).div
          ((differentiableOn_id.const_mul I).add (differentiableOn_const 1)) hden_ne)
          fun u hu ↦ hball_td (ball_subset_ball (min_le_left _ _) hu)).const_mul I,
        fun z hzim hz_inv ↦ ?_⟩
      have hz0 : z ≠ 0 := fun h0 ↦ hzim (by simp [h0])
      have hzin_ball : z⁻¹ ∈ ball (0 : ℂ) r := by simpa [mem_ball_zero_iff, norm_inv] using hz_inv
      have hden_z : I * z⁻¹ + 1 ≠ 0 := hden_ne z⁻¹ hzin_ball
      have hiz : I + z ≠ 0 := fun h0 ↦ hden_z <| by
        have := congrArg (· * z⁻¹) h0; rwa [add_mul, mul_inv_cancel₀ hz0, zero_mul] at this
      have htd_eq : toDisk z⁻¹ = cayleyToDisk z := by
        dsimp only [toDisk]; rw [cayleyToDisk_def, div_eq_div_iff hden_z hiz]
        have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
        calc
          (I * z⁻¹ - 1) * (I + z)
            = I ^ 2 * z⁻¹ + I * (z * z⁻¹) - I - z := by ring
          _ = -z⁻¹ - z := by rw [hz1, I_sq]; ring
          _ = I ^ 2 * z⁻¹ + I - I * (z * z⁻¹) - z := by rw [hz1, I_sq]; ring
          _ = (I - z) * (I * z⁻¹ + 1) := by ring
      have hc1 := one_add_cayleyToDisk_ne_zero hiz
      have hnorm_ne : ‖cayleyToDisk z‖ ≠ 1 := fun hn1 ↦ hzim <| by
        rw [← diskToUpperHalfPlane_cayleyToDisk hiz, diskToUpperHalfPlane_im,
          normSq_eq_norm_sq, hn1]; simp
      dsimp only
      rw [htd_eq, hgf _ (htd_eq ▸ hball_td (ball_subset_ball (min_le_left _ _) hzin_ball)) hnorm_ne,
        ← realExtension_diskToUpperHalfPlane hφϕ hc1 hnorm_ne,
        diskToUpperHalfPlane_cayleyToDisk hiz]
    · let V : Set ℂ := {z : ℂ | 1 - z ≠ 0 ∧ fromDisk z ∈ ball (0 : ℂ) r}
      have hcont_fd : ContinuousOn fromDisk {z : ℂ | 1 - z ≠ 0} :=
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).div
          (continuousOn_const.sub continuousOn_id) fun _ hz ↦ hz
      have hdiff_fd : DifferentiableOn ℂ fromDisk V :=
        (((differentiableOn_const (1 : ℂ)).add differentiableOn_id).const_mul (-I)).div
          ((differentiableOn_const (1 : ℂ)).sub differentiableOn_id) fun _ hz ↦ hz.1
      refine ⟨V, hcont_fd.isOpen_inter_preimage
        (isOpen_ne.preimage (continuous_const.sub continuous_id)) isOpen_ball,
        ⟨by norm_num, by simp [fromDisk, hr]⟩,
        fun z ↦ -I * h (fromDisk z), (hhdiff.comp hdiff_fd fun _ hz ↦ hz.2).const_mul (-I),
        fun z hz hznorm ↦ ?_⟩
      have hz_neg1 : 1 + z ≠ 0 := fun h0 ↦ by
        have hz_eq : z = -1 := by linear_combination h0
        subst hz_eq; simp at hznorm
      have hfd_eq : fromDisk z = (diskToUpperHalfPlane z)⁻¹ := by
        dsimp only [fromDisk]
        rw [diskToUpperHalfPlane_def, inv_div, div_eq_div_iff hz.1 (mul_ne_zero I_ne_zero hz.1)]
        linear_combination -(1 + z) * (1 - z) * I_sq
      have hwim : (diskToUpperHalfPlane z).im ≠ 0 := by
        rw [diskToUpperHalfPlane_im]
        have hnsq_ne : 1 - normSq z ≠ 0 := fun h0 ↦ hznorm <| by
          rw [normSq_eq_norm_sq] at h0; nlinarith [norm_nonneg z]
        exact div_ne_zero hnsq_ne (normSq_pos.mpr hz_neg1).ne'
      dsimp only
      rw [hfd_eq, hhf (diskToUpperHalfPlane z) hwim
        (by simpa [mem_ball_zero_iff, hfd_eq, norm_inv] using hz.2),
        realExtension_diskToUpperHalfPlane hφϕ hz_neg1 hznorm]
      linear_combination -discImaginaryExtension ϕ z * I_sq

/-- Set-level correspondence between `boundarySupport φ` and `discBoundarySupport ϕ` under
`cayleyBoundaryHomeomorph`. -/
theorem image_cayleyBoundaryHomeomorph_boundarySupport {φ ϕ : ℂ → ℂ}
    (hφϕ : ∀ w ∈ upperHalfPlaneSet, φ w = I * ϕ (cayleyToDisk w)) :
    cayleyBoundaryHomeomorph '' boundarySupport φ = discBoundarySupport ϕ := by
  ext ζ; obtain ⟨s, rfl⟩ := cayleyBoundaryHomeomorph.surjective ζ
  rw [cayleyBoundaryHomeomorph.injective.mem_set_image,
    mem_discBoundarySupport_cayleyBoundaryHomeomorph_iff hφϕ]

/-! ### Global boundary positivity and localized positivity near $[\varphi]$ -/

/-- Global boundary positivity: if $\varphi$ is holomorphic on $\mathbb{C}_+$ and
$\mathrm{Im}\,\varphi(z) \ge 0$ on $\mathbb{C}_+ \cap U$ for some open neighborhood $U$ of
$\overline{\mathbb{R}}$ in $\overline{\mathbb{C}}$, then $\mathrm{Im}\,\varphi(z) \ge 0$ throughout
$\mathbb{C}_+$. -/
theorem im_nonneg_of_im_nonneg_nhds_onePointReal {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hR : Set.range coeOnePointReal ⊆ U)
    (himU : ∀ z ∈ upperHalfPlaneSet, (z : OnePoint ℂ) ∈ U → 0 ≤ (φ z).im) :
    ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im := by
  intro z₁ hz₁
  by_contra hneg; push Not at hneg
  let S : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet
  let K₀ : Set (OnePoint ℂ) := closure S \ U
  have hK₀_sub : K₀ ⊆ S := by
    rintro p ⟨hp_cl, hp_notU⟩
    rw [TauCeti.closure_coe_image_upperHalfPlaneSet] at hp_cl
    rcases hp_cl with rfl | ⟨z, hz_ge, rfl⟩
    · exact absurd (hR ⟨∞, coeOnePointReal_infty⟩) hp_notU
    · have hz_ge' : 0 ≤ z.im := hz_ge
      rcases hz_ge'.eq_or_lt with hz0 | hz_pos
      · have hzx : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simp [hz0.symm])
        exact absurd (hR ⟨z.re, by simp [hzx]⟩) hp_notU
      · exact ⟨z, hz_pos, rfl⟩
  let K : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' K₀
  have hK_sub : K ⊆ upperHalfPlaneSet := fun z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := hK₀_sub hz; cases OnePoint.coe_injective hwz; exact hw
  have hK_compact : IsCompact K := OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.mpr
    ((image_preimage_eq_of_subset (hK₀_sub.trans (image_subset_range _ _))).symm ▸
      (isClosed_closure.sdiff hU).isCompact)
  have hz₁K : z₁ ∈ K := ⟨subset_closure ⟨z₁, hz₁, rfl⟩,
    fun hz₁U ↦ (himU z₁ hz₁ hz₁U).not_gt hneg⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn ⟨z₁, hz₁K⟩
    (continuous_im.comp_continuousOn (hφ.continuousOn.mono hK_sub))
  have hz₀_lt : (φ z₀).im < 0 := (hz₀_min hz₁K).trans_lt hneg
  let g : ℂ → ℂ := fun z ↦ Complex.exp (I * φ z)
  have hg_norm : ∀ z : ℂ, ‖g z‖ = Real.exp (-(φ z).im) := fun z ↦ by
    dsimp only [g]; rw [Complex.norm_exp]; simp [mul_re]
  have hmax : IsMaxOn (norm ∘ g) upperHalfPlaneSet z₀ := fun z hz ↦ by
    simp only [Function.comp_apply, hg_norm]; refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    by_cases hzU : (z : OnePoint ℂ) ∈ U
    · exact hz₀_lt.le.trans (himU z hz hzU)
    · exact hz₀_min ⟨subset_closure ⟨z, hz, rfl⟩, hzU⟩
  have hnorm_eq := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet ((hφ.const_mul I).cexp)
    (hK_sub hz₀K) hmax
  obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp (hU.preimage OnePoint.continuous_coe) 0
    (hR ⟨(0 : ℝ), by simp⟩)
  let w : ℂ := I * ((ε / 2 : ℝ) : ℂ)
  have hw_H : w ∈ upperHalfPlaneSet := by change 0 < w.im; simp [w, half_pos hε]
  have hw_U : (w : OnePoint ℂ) ∈ U := hball_U <| by
    rw [mem_ball_zero_iff]; dsimp only [w]
    rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have heq : ‖g w‖ = ‖g z₀‖ := hnorm_eq hw_H
  rw [hg_norm, hg_norm] at heq
  linarith [Real.exp_injective heq, himU w hw_H hw_U]

/-- Equivalence form of global boundary positivity near $\overline{\mathbb{R}}$. -/
theorem im_nonneg_iff_im_nonneg_nhds_onePointReal {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) :
    (∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) ↔
      ∃ U : Set (OnePoint ℂ), IsOpen U ∧ Set.range coeOnePointReal ⊆ U ∧
        ∀ z ∈ upperHalfPlaneSet, (z : OnePoint ℂ) ∈ U → 0 ≤ (φ z).im :=
  ⟨fun him ↦ ⟨univ, isOpen_univ, subset_univ _, fun z hz _ ↦ him z hz⟩,
    fun ⟨_, hU, hR, himU⟩ ↦ im_nonneg_of_im_nonneg_nhds_onePointReal hφ hU hR himU⟩

/-- Localized boundary positivity: a holomorphic function $\varphi$ on $\mathbb{C}_+$ different
from real constants is an endofunction if and only if there exists an open neighborhood $U$ of
$[\varphi]$ in $\overline{\mathbb{C}}$ such that $\mathrm{Im}\,\varphi(z) \ge 0$ for all
$z \in U \cap \mathbb{C}_+$. -/
theorem isEndofunction_iff_im_nonneg_nhds_boundarySupport {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (hconst : ¬ ∃ c : ℝ, ∀ z ∈ upperHalfPlaneSet, φ z = c) :
    IsEndofunction φ ↔
      ∃ U : Set (OnePoint ℂ), IsOpen U ∧
        coeOnePointReal '' boundarySupport φ ⊆ U ∧
        ∀ z ∈ upperHalfPlaneSet, (z : OnePoint ℂ) ∈ U → 0 ≤ (φ z).im := by
  refine ⟨fun hendo ↦ ⟨univ, isOpen_univ, subset_univ _,
    fun z hz _ ↦ ((isEndofunction_iff.mp hendo).2 z hz).le⟩, fun ⟨U, hU, hsuppU, himU⟩ ↦ ?_⟩
  suffices him_all : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im from
    ((im_nonneg_iff_isEndofunction_or_eq_const hφ).mp him_all).resolve_right hconst
  intro z₀ hz₀
  by_contra hneg; push Not at hneg
  let r : ℝ := -(φ z₀).im / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let φ_r : ℂ → ℂ := fun z ↦ φ z + I * (r : ℂ)
  have hex_V : ∀ s : OnePoint ℝ, s ∉ boundarySupport φ →
      ∃ V : Set (OnePoint ℂ), IsOpen V ∧ coeOnePointReal s ∈ V ∧
        ∀ z ∈ upperHalfPlaneSet, (z : OnePoint ℂ) ∈ V → 0 ≤ (φ_r z).im := fun s hs ↦ by
    obtain ⟨W, hW, hsW, F, hFf, hFdiff, hFinf⟩ := not_not.mp hs
    have hFc := continuousAt_witness_of_mem hW hFdiff hFinf hsW
    have him0 := im_eq_zero_of_sphereExtension (fun z _ ↦ realExtension_conj φ z)
      hW hsW hFf hFdiff hFinf
    obtain ⟨V, hV_sub, hV_open, hsV⟩ := mem_nhds_iff.mp <| Filter.inter_mem (hW.mem_nhds hsW)
      ((continuous_im.continuousAt.comp hFc).preimage_mem_nhds
        ((isOpen_lt continuous_const continuous_id).mem_nhds (show -r < (F (coeOnePointReal s)).im
          by simp [him0, hr])))
    refine ⟨V, hV_open, hsV, fun z hz hzV ↦ ?_⟩
    obtain ⟨hzW, hz_gt⟩ := hV_sub hzV
    change -r < (F (z : OnePoint ℂ)).im at hz_gt
    rw [hFf z (ne_of_gt hz) hzW, realExtension_of_im_pos φ hz] at hz_gt
    dsimp only [φ_r]; simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith
  choose V hV_open hsV hV_nonneg using hex_V
  classical
  let V_all : Set (OnePoint ℂ) :=
    ⋃ (s : OnePoint ℝ), if hs : s ∉ boundarySupport φ then V s hs else ∅
  have hV_all_open : IsOpen V_all := isOpen_iUnion fun s ↦ by
    by_cases hs : s ∉ boundarySupport φ
    · simp only [hs]; exact hV_open s hs
    · simp only [hs]; exact isOpen_empty
  have hpos_r := im_nonneg_of_im_nonneg_nhds_onePointReal (hφ.add_const _)
    (hU.union hV_all_open)
    (fun _ ⟨s, hs_eq⟩ ↦ by
      rw [← hs_eq]
      by_cases hs : s ∈ boundarySupport φ
      · exact Or.inl (hsuppU ⟨s, hs, rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨s, by
          simp only [hs, not_false_eq_true, ↓reduceDIte]; exact hsV s hs⟩))
    (fun z hz hzW ↦ hzW.elim
      (fun hzU ↦ by
        change 0 ≤ (φ z + I * (r : ℂ)).im
        simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
        linarith [himU z hz hzU])
      (fun hzV ↦ by
        obtain ⟨s, hsV_mem⟩ := mem_iUnion.mp hzV
        by_cases hs : s ∈ boundarySupport φ
        · have hmem : ¬ s ∉ boundarySupport φ := not_not.mpr hs
          simp only [hmem, ↓reduceDIte, mem_empty_iff_false] at hsV_mem
        · simp only [hs, not_false_eq_true, ↓reduceDIte] at hsV_mem
          exact hV_nonneg s hs z hz hsV_mem))
    z₀ hz₀
  change 0 ≤ (φ z₀ + I * (r : ℂ)).im at hpos_r
  simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im] at hpos_r
  dsimp only [r] at hpos_r; linarith

end Papers.arxiv_2504_07617

end

end
