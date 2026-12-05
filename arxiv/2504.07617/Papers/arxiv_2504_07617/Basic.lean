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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import TauCeti.Analysis.Complex.Pick.Nevanlinna
public import TauCeti.Analysis.Complex.UpperHalfPlane.Compactification
public import TauCeti.Topology.Compactification.OnePoint.Map
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Endofunctions of the Upper Half-Plane and Herglotz–Nevanlinna Representation

This module formalizes the foundational objects and integral representation theory in Lean with
standard axioms for endofunctions of the open upper half-plane
$\mathbb{C}_+ = \{z \in \mathbb{C} \mid \mathrm{Im}\, z > 0\}$ and Radon measures on its
compactified boundary $\overline{\mathbb{R}} = \mathbb{R} \sqcup \{\infty\}$ inside the Riemann
sphere $\overline{\mathbb{C}} = \mathbb{C} \sqcup \{\infty\}$.

## Main declarations

* `Papers.«arxiv-2504.07617».onePointRealHomeomorphCircle`,
  `Papers.«arxiv-2504.07617».cayleyToDisk`, `Papers.«arxiv-2504.07617».diskToUpperHalfPlane`:
  homeomorphism $\overline{\mathbb{R}} \simeq \mathbb{T}$ extending the boundary Cayley map, the
  closed embedding $\overline{\mathbb{R}} \hookrightarrow \overline{\mathbb{C}}$, Polish/Borel
  Radon measure structure on `OnePoint ℝ`, decomposition into the atom at $\infty$ and finite
  measure on $\mathbb{R}$, and the biholomorphic Cayley correspondence between $D$ and
  $\mathbb{C}_+$.
* `Papers.«arxiv-2504.07617».IsEndofunction`, `Papers.«arxiv-2504.07617».Endofunction`,
  `Papers.«arxiv-2504.07617».IsAutofunction`, `Papers.«arxiv-2504.07617».Autofunction`,
  `Papers.«arxiv-2504.07617».atomicKernel`: endofunctions $\mathrm{End}(\mathbb{C}_+)$, Pick
  dichotomy, autofunction group $\mathrm{Aut}(\mathbb{C}_+)$, and atomic endofunctions
  $\phi_s(z) = (1 + sz)/(s - z)$ ($\phi_\infty(z) = z$).
* `Papers.«arxiv-2504.07617».nevanlinnaIntegral`,
  `Papers.«arxiv-2504.07617».existsUnique_representingMeasure_of_im_nonneg`,
  `Papers.«arxiv-2504.07617».representingMeasure`: Herglotz–Nevanlinna integral representation,
  uniqueness on both $\mathbb{T}$ and $\overline{\mathbb{R}}$, and canonical representing measure.
* `Papers.«arxiv-2504.07617».image_div_add_upperHalfPlaneSet`,
  `Papers.«arxiv-2504.07617».isEndofunction_div_add_const_iff`,
  `Papers.«arxiv-2504.07617».isEndofunction_mul_add_const_iff`: complete characterizations and
  representing measures of elementary linear fractional and affine endofunctions.

## Source correspondence

* Introduction (lines 141–158): endofunctions on $\mathbb{C}_+$ and atomic kernels $\phi_s$.
* Section 1 (lines 228–349): Herglotz–Riesz and Nevanlinna integral representations, uniqueness of
  representing Radon measures on $\overline{\mathbb{R}}$, and Example 1.1 (i)–(ii).
* Section 2 (lines 387–398, 448–456): algebraic structure of $\mathrm{End}(\mathbb{C}_+)$,
  $\mathrm{Aut}(\mathbb{C}_+)$, and atomic autofunctions $\phi_s$.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped BoundedContinuousFunction ComplexConjugate NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Compactified real line `OnePoint ℝ`, Cayley correspondence, and Radon measures -/

private lemma isEmbedding_boundaryCayley : IsEmbedding TauCeti.boundaryCayley :=
  (funext TauCeti.boundaryCayleyHomeomorph_apply :
    (Subtype.val ∘ TauCeti.boundaryCayleyHomeomorph : ℝ → Circle) = TauCeti.boundaryCayley) ▸
    IsEmbedding.subtypeVal.comp TauCeti.boundaryCayleyHomeomorph.isEmbedding

private lemma range_boundaryCayley : range TauCeti.boundaryCayley = {(1 : Circle)}ᶜ := by
  ext z; simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ TauCeti.boundaryCayley_ne_one x,
    fun hz ↦ ⟨TauCeti.circleCayleyInv z, TauCeti.boundaryCayley_circleCayleyInv hz⟩⟩

/-- The homeomorphism $\overline{\mathbb{R}} \simeq \mathbb{T}$ extending the boundary Cayley map
$x \mapsto (x - i)/(x + i)$ by sending $\infty \mapsto 1$. -/
def onePointRealHomeomorphCircle : OnePoint ℝ ≃ₜ Circle :=
  OnePoint.equivOfIsEmbeddingOfRangeEq (1 : Circle) TauCeti.boundaryCayley
    isEmbedding_boundaryCayley range_boundaryCayley

/-- Evaluating `onePointRealHomeomorphCircle` at a finite real point gives `boundaryCayley`. -/
@[simp] theorem onePointRealHomeomorphCircle_coe (x : ℝ) :
    onePointRealHomeomorphCircle (x : OnePoint ℝ) = TauCeti.boundaryCayley x := by
  rw [onePointRealHomeomorphCircle, OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe]

/-- Evaluating `onePointRealHomeomorphCircle` at $\infty$ gives $1 \in \mathbb{T}$. -/
@[simp] theorem onePointRealHomeomorphCircle_infty :
    onePointRealHomeomorphCircle ∞ = (1 : Circle) := by
  rw [onePointRealHomeomorphCircle, OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty]

/-- On finite real points, `onePointRealHomeomorphCircle` agrees with `boundaryCayleyHomeomorph`. -/
theorem onePointRealHomeomorphCircle_coe_eq_boundaryCayleyHomeomorph (x : ℝ) :
    onePointRealHomeomorphCircle (x : OnePoint ℝ) =
      (TauCeti.boundaryCayleyHomeomorph x : Circle) := by
  rw [onePointRealHomeomorphCircle_coe, TauCeti.boundaryCayleyHomeomorph_apply]

/-- The inverse of `onePointRealHomeomorphCircle` sends $1 \in \mathbb{T}$ to $\infty$. -/
@[simp] theorem onePointRealHomeomorphCircle_symm_one :
    onePointRealHomeomorphCircle.symm (1 : Circle) = ∞ :=
  onePointRealHomeomorphCircle.symm_apply_eq.mpr onePointRealHomeomorphCircle_infty.symm

/-- Away from $1 \in \mathbb{T}$, `onePointRealHomeomorphCircle.symm` equals `circleCayleyInv`. -/
@[simp] theorem onePointRealHomeomorphCircle_symm_of_ne_one {z : Circle} (hz : z ≠ 1) :
    onePointRealHomeomorphCircle.symm z = (TauCeti.circleCayleyInv z : OnePoint ℝ) := by
  rw [Homeomorph.symm_apply_eq, onePointRealHomeomorphCircle_coe,
    TauCeti.boundaryCayley_circleCayleyInv hz]

/-- The Cayley map $w \mapsto (i - w)/(i + w)$ sending $\mathbb{C}_+$ onto the unit disk $D$. -/
def cayleyToDisk (w : ℂ) : ℂ := (I - w) / (I + w)
/-- Unfolding lemma for `cayleyToDisk`. -/
theorem cayleyToDisk_def (w : ℂ) : cayleyToDisk w = (I - w) / (I + w) := by rw [cayleyToDisk]

/-- `cayleyToDisk` is the negative of `(w - i)/(w + i)`. -/
theorem cayleyToDisk_eq_neg (w : ℂ) : cayleyToDisk w = -((w - I) / (w + I)) := by
  rw [cayleyToDisk_def, add_comm I w, ← neg_div]; congr 1; ring

/-- The inverse Cayley map $z \mapsto i(1 - z)/(1 + z)$ sending $D$ onto $\mathbb{C}_+$. -/
def diskToUpperHalfPlane (z : ℂ) : ℂ := I * (1 - z) / (1 + z)
/-- Unfolding lemma for `diskToUpperHalfPlane`. -/
theorem diskToUpperHalfPlane_def (z : ℂ) : diskToUpperHalfPlane z = I * (1 - z) / (1 + z) := by
  rw [diskToUpperHalfPlane]

/-- `diskToUpperHalfPlane z` equals `i(1 + (-z))/(1 - (-z))`. -/
theorem diskToUpperHalfPlane_eq_neg_arg (z : ℂ) :
    diskToUpperHalfPlane z = I * (1 + -z) / (1 - -z) := by
  rw [diskToUpperHalfPlane_def, sub_neg_eq_add, ← sub_eq_add_neg]

/-- `diskToUpperHalfPlane` is a left inverse to `cayleyToDisk` away from $-i$. -/
theorem diskToUpperHalfPlane_cayleyToDisk {w : ℂ} (hw : I + w ≠ 0) :
    diskToUpperHalfPlane (cayleyToDisk w) = w := by
  rw [cayleyToDisk_eq_neg, diskToUpperHalfPlane_eq_neg_arg, neg_neg]
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub (by rwa [add_comm])

/-- `cayleyToDisk` is a left inverse to `diskToUpperHalfPlane` away from $-1$. -/
theorem cayleyToDisk_diskToUpperHalfPlane {z : ℂ} (hz : 1 + z ≠ 0) :
    cayleyToDisk (diskToUpperHalfPlane z) = z := by
  rw [cayleyToDisk_def, diskToUpperHalfPlane_def,
    show I + I * (1 - z) / (1 + z) = 2 * I / (1 + z) by field_simp [hz]; ring,
    show I - I * (1 - z) / (1 + z) = 2 * I * z / (1 + z) by field_simp [hz]; ring]
  field_simp [hz, mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) I_ne_zero]

private lemma bijOn_neg_ball : BijOn Neg.neg (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  ⟨fun _ hz ↦ by simpa using hz, neg_injective.injOn, fun z hz ↦ ⟨-z, by simpa using hz, by simp⟩⟩

/-- `cayleyToDisk` maps the open upper half-plane bijectively onto the open unit disk. -/
theorem bijOn_cayleyToDisk_upperHalfPlaneSet : BijOn cayleyToDisk upperHalfPlaneSet (ball 0 1) :=
  (bijOn_neg_ball.comp TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet).congr
    fun w _ ↦ (cayleyToDisk_eq_neg w).symm

/-- `diskToUpperHalfPlane` maps the open unit disk bijectively onto the open upper half-plane. -/
theorem bijOn_diskToUpperHalfPlane_ball : BijOn diskToUpperHalfPlane (ball 0 1) upperHalfPlaneSet :=
  (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.comp bijOn_neg_ball).congr
    fun z _ ↦ (diskToUpperHalfPlane_eq_neg_arg z).symm

/-- `cayleyToDisk` is holomorphic on the open upper half-plane. -/
theorem differentiableOn_cayleyToDisk_upperHalfPlaneSet :
    DifferentiableOn ℂ cayleyToDisk upperHalfPlaneSet :=
  ((TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono (s := upperHalfPlaneSet)
    fun _ hz ↦ Set.mem_ofPred.mpr (le_of_lt hz)).neg).congr fun w _ ↦ cayleyToDisk_eq_neg w

/-- `diskToUpperHalfPlane` is holomorphic on the open unit disk. -/
theorem differentiableOn_diskToUpperHalfPlane_ball :
    DifferentiableOn ℂ diskToUpperHalfPlane (ball 0 1) := by
  rw [funext diskToUpperHalfPlane_def]
  refine ((differentiableOn_const (1 : ℂ) |>.sub differentiableOn_id).const_mul I).div
    ((differentiableOn_const (1 : ℂ)).add differentiableOn_id) fun z hz h0 ↦ ?_
  have hz1 : z = -1 := by linear_combination h0
  subst hz1; simp at hz

/-- Boundary half-angle parametrization: for $\cos(t/2) \neq 0$, $e^{it} \mapsto \tan(t/2)$. -/
theorem diskToUpperHalfPlane_circleExp {t : ℝ} (ht : Real.cos (t / 2) ≠ 0) :
    diskToUpperHalfPlane (Circle.exp t : ℂ) = (Real.tan (t / 2) : ℂ) := by
  have hc : Complex.cos ((t : ℂ) / 2) ≠ 0 := by exact_mod_cast ht
  rw [diskToUpperHalfPlane_def, Circle.coe_exp, exp_mul_I, Real.tan_eq_sin_div_cos]; push_cast
  rw [show (t : ℂ) = 2 * ((t : ℂ) / 2) by ring, Complex.cos_two_mul, Complex.sin_two_mul]
  set u : ℂ := (t : ℂ) / 2
  have h1 : 1 + (2 * Complex.cos u ^ 2 - 1 + 2 * Complex.sin u * Complex.cos u * I) =
      2 * Complex.cos u * (Complex.cos u + Complex.sin u * I) := by ring
  have h2 : I * (1 - (2 * Complex.cos u ^ 2 - 1 + 2 * Complex.sin u * Complex.cos u * I)) =
      2 * Complex.sin u * (Complex.cos u + Complex.sin u * I) := by
    linear_combination
      -2 * I * Complex.sin_sq_add_cos_sq u - 2 * Complex.sin u * Complex.cos u * I_sq
  have hexp : Complex.cos u + Complex.sin u * I ≠ 0 :=
    (exp_mul_I u).symm ▸ Complex.exp_ne_zero _
  rw [h1, h2, show 2 * u / 2 = u by ring]; field_simp [hc, hexp]

/-- Borel measurable space structure on `OnePoint ℝ`. -/
scoped instance instMeasurableSpaceOnePointReal : MeasurableSpace (OnePoint ℝ) := borel (OnePoint ℝ)
/-- `OnePoint ℝ` is a Borel space with respect to its scoped measurable space instance. -/
scoped instance instBorelSpaceOnePointReal : BorelSpace (OnePoint ℝ) := ⟨rfl⟩
/-- `OnePoint ℝ` has second-countable topology via `onePointRealHomeomorphCircle`. -/
scoped instance instSecondCountableTopologyOnePointReal : SecondCountableTopology (OnePoint ℝ) :=
  onePointRealHomeomorphCircle.secondCountableTopology
/-- `OnePoint ℝ` is a Polish space via `onePointRealHomeomorphCircle`. -/
scoped instance instPolishSpaceOnePointReal : PolishSpace (OnePoint ℝ) :=
  onePointRealHomeomorphCircle.isClosedEmbedding.polishSpace

/-- Every finite Borel measure on `OnePoint ℝ` is inner regular and regular (a Radon measure). -/
theorem innerRegular_and_regular_of_isFiniteMeasure (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] : ν.InnerRegular ∧ ν.Regular := ⟨inferInstance, inferInstance⟩

private lemma measurableEmbedding_coe_onePointReal : MeasurableEmbedding ((↑) : ℝ → OnePoint ℝ) :=
  OnePoint.isOpenEmbedding_coe.measurableEmbedding

/-- Finite-line restriction of a Borel measure on $\overline{\mathbb{R}}$ via pullback. -/
def realPartMeasure (ν : Measure (OnePoint ℝ)) : Measure ℝ :=
  Measure.comap ((↑) : ℝ → OnePoint ℝ) ν
/-- Unfolding lemma for `realPartMeasure`. -/
theorem realPartMeasure_def (ν : Measure (OnePoint ℝ)) :
    realPartMeasure ν = Measure.comap ((↑) : ℝ → OnePoint ℝ) ν := by rw [realPartMeasure]

/-- Pullback to $\mathbb{R}$ preserves finiteness of measures on $\overline{\mathbb{R}}$. -/
scoped instance instIsFiniteMeasureRealPartMeasure (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] : IsFiniteMeasure (realPartMeasure ν) :=
  ⟨by rw [realPartMeasure_def, measurableEmbedding_coe_onePointReal.comap_apply]
      exact measure_lt_top ν _⟩

/-- Measure of any subset of $\mathbb{R}$ under `realPartMeasure`. -/
@[simp] theorem realPartMeasure_apply (ν : Measure (OnePoint ℝ)) (s : Set ℝ) :
    realPartMeasure ν s = ν (((↑) : ℝ → OnePoint ℝ) '' s) := by
  rw [realPartMeasure_def, measurableEmbedding_coe_onePointReal.comap_apply]

/-- Total mass of `realPartMeasure ν` equals $\nu(\overline{\mathbb{R}} \setminus \{\infty\})$. -/
theorem realPartMeasure_univ (ν : Measure (OnePoint ℝ)) : realPartMeasure ν univ = ν {∞}ᶜ := by
  rw [realPartMeasure_apply, image_univ, OnePoint.compl_infty]

/-- Assemble a Borel measure on $\overline{\mathbb{R}}$ from atom $a$ at $\infty$ and $\rho$. -/
def mkOnePointMeasure (a : ℝ≥0) (ρ : Measure ℝ) : Measure (OnePoint ℝ) :=
  (a : ENNReal) • Measure.dirac ∞ + Measure.map ((↑) : ℝ → OnePoint ℝ) ρ
/-- Unfolding lemma for `mkOnePointMeasure`. -/
theorem mkOnePointMeasure_def (a : ℝ≥0) (ρ : Measure ℝ) : mkOnePointMeasure a ρ =
    (a : ENNReal) • Measure.dirac ∞ + Measure.map ((↑) : ℝ → OnePoint ℝ) ρ := by
  rw [mkOnePointMeasure]

/-- `mkOnePointMeasure a ρ` is finite whenever $\rho$ is finite. -/
scoped instance instIsFiniteMeasureMkOnePointMeasure (a : ℝ≥0) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] : IsFiniteMeasure (mkOnePointMeasure a ρ) :=
  ⟨by rw [mkOnePointMeasure_def, add_apply, smul_apply, smul_eq_mul]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _), measure_lt_top _ _⟩⟩

/-- The mass of `mkOnePointMeasure a ρ` at $\{\infty\}$ is $a$. -/
@[simp] theorem mkOnePointMeasure_apply_infty (a : ℝ≥0) (ρ : Measure ℝ) :
    mkOnePointMeasure a ρ {∞} = a := by
  rw [mkOnePointMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton ∞),
    Measure.map_apply measurableEmbedding_coe_onePointReal.measurable (measurableSet_singleton ∞)]
  simp

/-- The real-valued mass of `mkOnePointMeasure a ρ` at $\{\infty\}$ is $a$. -/
@[simp] theorem mkOnePointMeasure_real_infty (a : ℝ≥0) (ρ : Measure ℝ) :
    (mkOnePointMeasure a ρ).real {∞} = a := by simp [measureReal_def]

/-- Taking `realPartMeasure` of `mkOnePointMeasure a ρ` recovers $\rho$. -/
@[simp] theorem realPartMeasure_mkOnePointMeasure (a : ℝ≥0) (ρ : Measure ℝ) :
    realPartMeasure (mkOnePointMeasure a ρ) = ρ := by
  ext s hs
  have himg := measurableEmbedding_coe_onePointReal.measurableSet_image' hs
  rw [realPartMeasure_apply, mkOnePointMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ himg,
    Measure.map_apply measurableEmbedding_coe_onePointReal.measurable himg,
    preimage_image_eq _ OnePoint.coe_injective]; simp

/-- Every finite Borel measure on $\overline{\mathbb{R}}$ is reconstructed from its atom at
$\infty$ and its restriction `realPartMeasure` on $\mathbb{R}$. -/
@[simp] theorem mkOnePointMeasure_realPartMeasure (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] : mkOnePointMeasure (ν.real {∞}).toNNReal (realPartMeasure ν) = ν := by
  rw [mkOnePointMeasure_def, realPartMeasure_def, measurableEmbedding_coe_onePointReal.map_comap,
    ← OnePoint.compl_infty]
  have hatom : ((ν.real {∞}).toNNReal : ENNReal) • Measure.dirac (∞ : OnePoint ℝ) =
      ν.restrict {∞} := by
    change ENNReal.ofReal (ν.real {∞}) • Measure.dirac (∞ : OnePoint ℝ) = ν.restrict {∞}
    rw [ofReal_measureReal (measure_ne_top ν {∞})]
    ext s hs; rw [smul_apply, Measure.dirac_apply' _ hs, Measure.restrict_apply hs]
    by_cases hmem : (∞ : OnePoint ℝ) ∈ s
    · simp [Set.indicator_of_mem hmem, inter_eq_right.mpr (singleton_subset_iff.mpr hmem)]
    · simp [Set.indicator_of_notMem hmem, inter_singleton_eq_empty.mpr hmem]
  rw [hatom, Measure.restrict_add_restrict_compl (measurableSet_singleton ∞)]

/-- Bochner integration on $\overline{\mathbb{R}}$ splits into $\{\infty\}$ and $\mathbb{R}$. -/
theorem integral_onePointReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ν : Measure (OnePoint ℝ)) {f : OnePoint ℝ → E}
    (hf : Integrable f ν) : ∫ s : OnePoint ℝ, f s ∂ν =
      ν.real {∞} • f ∞ + ∫ x : ℝ, f (x : OnePoint ℝ) ∂(realPartMeasure ν) := by
  calc
    ∫ s, f s ∂ν = ∫ s, f s ∂(ν.restrict {∞} + ν.restrict {∞}ᶜ) := by
      rw [Measure.restrict_add_restrict_compl (measurableSet_singleton ∞)]
    _ = ∫ s, f s ∂(ν.restrict {∞}) + ∫ s, f s ∂(ν.restrict {∞}ᶜ) :=
      integral_add_measure hf.restrict hf.restrict
    _ = ν.real {∞} • f ∞ + ∫ s, f s ∂(Measure.map ((↑) : ℝ → OnePoint ℝ) (realPartMeasure ν)) := by
      rw [integral_singleton, realPartMeasure_def, measurableEmbedding_coe_onePointReal.map_comap,
        ← OnePoint.compl_infty]
    _ = ν.real {∞} • f ∞ + ∫ x : ℝ, f (x : OnePoint ℝ) ∂(realPartMeasure ν) := by
      rw [measurableEmbedding_coe_onePointReal.integral_map]

/-- Continuous functions on compact $\overline{\mathbb{R}}$ satisfy the integral splitting. -/
theorem integral_onePointReal_of_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] {f : OnePoint ℝ → E}
    (hf : Continuous f) : ∫ s : OnePoint ℝ, f s ∂ν =
      ν.real {∞} • f ∞ + ∫ x : ℝ, f (x : OnePoint ℝ) ∂(realPartMeasure ν) :=
  integral_onePointReal ν (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))

/-- Total mass of a finite measure on $\overline{\mathbb{R}}$ splits into $\{\infty\}$ and
$\mathbb{R}$. -/
theorem measureReal_univ_onePointReal (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] :
    ν.real univ = ν.real {∞} + (realPartMeasure ν).real univ := by
  simpa using integral_onePointReal_of_continuous ν (continuous_const : Continuous fun _ ↦ (1 : ℝ))

/-- Canonical inclusion $\overline{\mathbb{R}} \hookrightarrow \overline{\mathbb{C}}$. -/
def coeOnePointReal : OnePoint ℝ → OnePoint ℂ := OnePoint.map ((↑) : ℝ → ℂ)
/-- Unfolding lemma for `coeOnePointReal`. -/
theorem coeOnePointReal_def : coeOnePointReal = OnePoint.map ((↑) : ℝ → ℂ) := by
  rw [coeOnePointReal]
/-- Evaluating `coeOnePointReal` at a finite real point. -/
@[simp] theorem coeOnePointReal_coe (x : ℝ) :
    coeOnePointReal (x : OnePoint ℝ) = ((x : ℂ) : OnePoint ℂ) := by
  rw [coeOnePointReal_def, OnePoint.map_some]
/-- Evaluating `coeOnePointReal` at $\infty$. -/
@[simp] theorem coeOnePointReal_infty : coeOnePointReal ∞ = ∞ := by
  rw [coeOnePointReal_def, OnePoint.map_infty]

/-- `coeOnePointReal` is a closed topological embedding into $\overline{\mathbb{C}}$. -/
theorem isClosedEmbedding_coeOnePointReal : Topology.IsClosedEmbedding coeOnePointReal := by
  rw [coeOnePointReal_def]
  exact TauCeti.isClosedEmbedding_onePointMap Complex.isometry_ofReal.isClosedEmbedding

/-! ### Endofunctions $\mathrm{End}(\mathbb{C}_+)$, autofunctions $\mathrm{Aut}(\mathbb{C}_+)$,
and atomic kernels $\phi_s$ -/

/-- A function $\varphi : \mathbb{C} \to \mathbb{C}$ is an endofunction of $\mathbb{C}_+$ if it is
holomorphic on $\mathbb{C}_+$ and maps $\mathbb{C}_+$ into itself. -/
def IsEndofunction (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ upperHalfPlaneSet ∧ MapsTo φ upperHalfPlaneSet upperHalfPlaneSet
/-- Unfolding lemma for `IsEndofunction`. -/
theorem isEndofunction_def (φ : ℂ → ℂ) : IsEndofunction φ ↔
    DifferentiableOn ℂ φ upperHalfPlaneSet ∧ MapsTo φ upperHalfPlaneSet upperHalfPlaneSet := by
  rw [IsEndofunction]
/-- Pointwise imaginary-part characterization of `IsEndofunction`. -/
theorem isEndofunction_iff {φ : ℂ → ℂ} : IsEndofunction φ ↔
    DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet, 0 < (φ z).im := by
  rw [IsEndofunction]; rfl

/-- Pick dichotomy: a holomorphic function $\varphi$ on $\mathbb{C}_+$ satisfies
$\mathrm{Im}\,\varphi(z) \ge 0$ for all $z \in \mathbb{C}_+$ iff either $\varphi$ is an
endofunction or $\varphi$ is equal on $\mathbb{C}_+$ to a real constant. -/
theorem im_nonneg_iff_isEndofunction_or_eq_const {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet) :
    (∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) ↔
      IsEndofunction φ ∨ ∃ c : ℝ, ∀ z ∈ upperHalfPlaneSet, φ z = c := by
  refine ⟨fun him ↦ ?_, ?_⟩
  · by_cases hpos : ∀ z ∈ upperHalfPlaneSet, 0 < (φ z).im
    · exact Or.inl (isEndofunction_iff.mpr ⟨hφ, hpos⟩)
    · push Not at hpos; obtain ⟨z₀, hz₀, hz₀_le⟩ := hpos
      let c : ℝ := (φ z₀).re
      have hφz₀ : φ z₀ = (c : ℂ) := Complex.ext rfl (le_antisymm hz₀_le (him z₀ hz₀))
      let g : ℂ → ℂ := fun z ↦ (φ z - (c : ℂ) + I)⁻¹
      have hne : ∀ z ∈ upperHalfPlaneSet, φ z - (c : ℂ) + I ≠ 0 := fun z hz h0 ↦ by
        have := congrArg Complex.im h0
        simp only [add_im, sub_im, ofReal_im, sub_zero, I_im, zero_im] at this
        linarith [him z hz]
      have hgz₀ : ‖g z₀‖ = 1 := by simp [g, hφz₀]
      have hmax : IsMaxOn (norm ∘ g) upperHalfPlaneSet z₀ := fun z hz ↦ by
        simp only [Function.comp_apply, g, norm_inv, hgz₀]
        exact inv_le_one_of_one_le₀ ((show 1 ≤ (φ z - (c : ℂ) + I).im by
          simp only [add_im, sub_im, ofReal_im, sub_zero, I_im]; linarith [him z hz]).trans
          ((le_abs_self _).trans (abs_im_le_norm _)))
      have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
        (((hφ.sub_const (c : ℂ)).add_const I).inv hne) hz₀ hmax
      refine Or.inr ⟨c, fun z hz ↦ ?_⟩
      have hinv := inv_inj.mp (heq hz); dsimp only at hinv; rw [hφz₀] at hinv
      linear_combination hinv
  · rintro (hendo | ⟨c, hc⟩) z hz
    · exact ((isEndofunction_iff.mp hendo).2 z hz).le
    · simp [hc z hz]

/-- Bundled carrier for $\mathrm{End}(\mathbb{C}_+)$, the holomorphic self-maps of $\mathbb{H}$. -/
structure Endofunction where
  /-- Underlying self-map of the open upper half-plane `ℍ`. -/
  toFun : ℍ → ℍ
  /-- Holomorphicity on `ℂ₊`. -/
  differentiableOn' : DifferentiableOn ℂ
    (fun z : ℂ ↦ if hz : 0 < z.im then (toFun ⟨z, hz⟩ : ℂ) else 0) upperHalfPlaneSet

namespace Endofunction

instance : FunLike Endofunction ℍ ℍ where
  coe := Endofunction.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {φ ψ : Endofunction} (h : ∀ z : ℍ, φ z = ψ z) : φ = ψ := DFunLike.ext φ ψ h
@[simp] theorem toFun_eq_coe (φ : Endofunction) : φ.toFun = φ := rfl

/-- Extension of $\varphi \in \mathrm{End}(\mathbb{C}_+)$ to $\mathbb{C}$ by zero outside
$\mathbb{C}_+$. -/
def extend (φ : Endofunction) (z : ℂ) : ℂ := if hz : 0 < z.im then (φ ⟨z, hz⟩ : ℂ) else 0
/-- Unfolding lemma for `Endofunction.extend`. -/
theorem extend_def (φ : Endofunction) (z : ℂ) :
    φ.extend z = if hz : 0 < z.im then (φ ⟨z, hz⟩ : ℂ) else 0 := by rw [extend]
/-- On $\mathbb{C}_+$, `φ.extend z` evaluates `φ ⟨z, hz⟩`. -/
@[simp] theorem extend_apply_of_im_pos (φ : Endofunction) {z : ℂ} (hz : 0 < z.im) :
    φ.extend z = (φ ⟨z, hz⟩ : ℂ) := by rw [extend_def]; split_ifs; rfl
/-- Evaluating `φ.extend` at `(z : ℂ)` for `z : ℍ` yields `(φ z : ℂ)`. -/
@[simp] theorem extend_coe (φ : Endofunction) (z : ℍ) : φ.extend (z : ℂ) = (φ z : ℂ) :=
  φ.extend_apply_of_im_pos z.im_pos

/-- `φ.extend` is holomorphic on $\mathbb{C}_+$. -/
theorem differentiableOn_extend (φ : Endofunction) :
    DifferentiableOn ℂ φ.extend upperHalfPlaneSet := by
  rw [funext φ.extend_def]; exact φ.differentiableOn'

/-- `φ.extend` satisfies `IsEndofunction`. -/
theorem isEndofunction_extend (φ : Endofunction) : IsEndofunction φ.extend :=
  isEndofunction_iff.mpr ⟨φ.differentiableOn_extend, fun _ hz ↦ by
    rw [extend_apply_of_im_pos φ hz]; exact (φ ⟨_, hz⟩).im_pos⟩

/-- Construct a bundled `Endofunction` from an unbundled function satisfying `IsEndofunction`. -/
def ofIsEndofunction {f : ℂ → ℂ} (hf : IsEndofunction f) : Endofunction where
  toFun z := ⟨f z, (isEndofunction_iff.mp hf).2 z z.im_pos⟩
  differentiableOn' := (isEndofunction_iff.mp hf).1.congr fun z hz ↦ by
    have hz' : 0 < z.im := hz; split_ifs; rfl

@[simp] theorem coe_ofIsEndofunction_apply {f : ℂ → ℂ} (hf : IsEndofunction f) (z : ℍ) :
    ((ofIsEndofunction hf z : ℍ) : ℂ) = f z := by
  change ((ofIsEndofunction hf).toFun z : ℂ) = f z; rw [ofIsEndofunction]
@[simp] theorem extend_ofIsEndofunction {f : ℂ → ℂ} (hf : IsEndofunction f) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : (ofIsEndofunction hf).extend z = f z := by
  rw [extend_apply_of_im_pos _ hz, coe_ofIsEndofunction_apply]

/-- Composition monoid structure on $\mathrm{End}(\mathbb{C}_+)$. -/
instance : Monoid Endofunction where
  one := ⟨id, differentiableOn_id.congr fun z hz ↦ by
    have hz' : 0 < z.im := hz; split_ifs; rfl⟩
  mul φ ψ := ⟨fun z ↦ φ (ψ z), (φ.differentiableOn_extend.comp ψ.differentiableOn_extend
    (isEndofunction_def _ |>.mp ψ.isEndofunction_extend).2).congr fun z hz ↦ by
      have hz' : 0 < z.im := hz; simp [hz']⟩
  one_mul _ := by ext : 1; rfl
  mul_one _ := by ext : 1; rfl
  mul_assoc _ _ _ := by ext : 1; rfl

@[simp] theorem one_apply (z : ℍ) : (1 : Endofunction) z = z := by rfl
@[simp] theorem mul_apply (φ ψ : Endofunction) (z : ℍ) : (φ * ψ) z = φ (ψ z) := by rfl

/-- Pointwise addition on $\mathrm{End}(\mathbb{C}_+)$. -/
instance : AddCommSemigroup Endofunction where
  add φ ψ := ⟨fun z ↦ ⟨(φ z : ℂ) + (ψ z : ℂ), add_pos (φ z).im_pos (ψ z).im_pos⟩,
    (φ.differentiableOn_extend.add ψ.differentiableOn_extend).congr fun z hz ↦ by
      have hz' : 0 < z.im := hz; simp [hz']⟩
  add_assoc φ ψ χ := by ext z : 1; exact UpperHalfPlane.ext (add_assoc _ _ _)
  add_comm φ ψ := by ext z : 1; exact UpperHalfPlane.ext (add_comm _ _)

@[simp] theorem coe_add_apply (φ ψ : Endofunction) (z : ℍ) :
    (((φ + ψ) z : ℍ) : ℂ) = (φ z : ℂ) + (ψ z : ℂ) := by rfl

/-- Action of positive real scalars `{r : ℝ // 0 < r}` on $\mathrm{End}(\mathbb{C}_+)$. -/
instance : MulAction {r : ℝ // 0 < r} Endofunction where
  smul r φ := ⟨fun z ↦ r • φ z, (φ.differentiableOn_extend.const_smul (r.1 : ℂ)).congr
    fun z hz ↦ by have hz' : 0 < z.im := hz; simp [hz', Complex.real_smul]⟩
  one_smul φ := by ext z : 1; exact one_smul _ (φ z)
  mul_smul r s φ := by ext z : 1; exact mul_smul r s (φ z)

@[simp] theorem posSMul_apply (r : {r : ℝ // 0 < r}) (φ : Endofunction) (z : ℍ) :
    (r • φ) z = r • φ z := by rfl

/-- Constant inclusion $\mathbb{C}_+ \hookrightarrow \mathrm{End}(\mathbb{C}_+)$. -/
def const (c : ℍ) : Endofunction := ⟨fun _ ↦ c, (differentiableOn_const (c : ℂ)).congr fun z hz ↦ by
  have hz' : 0 < z.im := hz; split_ifs; rfl⟩

@[simp] theorem const_apply (c z : ℍ) : const c z = c := by
  change (const c).toFun z = c; rw [const]
/-- Adding $c \in \mathbb{C}_+$ to $\varphi \in \mathrm{End}(\mathbb{C}_+)$ gives `c + φ z`. -/
theorem coe_const_add_apply (c : ℍ) (φ : Endofunction) (z : ℍ) :
    (((const c + φ) z : ℍ) : ℂ) = (c : ℂ) + (φ z : ℂ) := by rw [coe_add_apply, const_apply]

end Endofunction

/-- Unbundled predicate for autofunctions $\mathrm{Aut}(\mathbb{C}_+)$. -/
def IsAutofunction (φ : ℂ → ℂ) : Prop :=
  IsEndofunction φ ∧ BijOn φ upperHalfPlaneSet upperHalfPlaneSet
/-- Unfolding lemma for `IsAutofunction`. -/
theorem isAutofunction_def (φ : ℂ → ℂ) :
    IsAutofunction φ ↔ IsEndofunction φ ∧ BijOn φ upperHalfPlaneSet upperHalfPlaneSet := by
  rw [IsAutofunction]
/-- Characterization of `IsAutofunction` by holomorphicity and `BijOn`. -/
theorem isAutofunction_iff {φ : ℂ → ℂ} : IsAutofunction φ ↔
    DifferentiableOn ℂ φ upperHalfPlaneSet ∧ BijOn φ upperHalfPlaneSet upperHalfPlaneSet := by
  rw [isAutofunction_def, isEndofunction_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.mapsTo⟩, h2⟩⟩

/-- The inverse on $\mathbb{C}_+$ of an autofunction is again an autofunction. -/
theorem IsAutofunction.invFunOn {φ : ℂ → ℂ} (hφ : IsAutofunction φ) :
    IsAutofunction (Function.invFunOn φ upperHalfPlaneSet) := by
  obtain ⟨hdiff, hbij⟩ := isAutofunction_iff.mp hφ
  refine isAutofunction_iff.mpr ⟨?_, hbij.symm hbij.invOn_invFunOn.symm⟩
  have hinv := DifferentiableOn.invFunOn hdiff isOpen_upperHalfPlaneSet hbij.injOn
  rwa [hbij.image_eq] at hinv

/-- Bundled carrier for $\mathrm{Aut}(\mathbb{C}_+)$, holomorphic bijections of $\mathbb{H}$. -/
structure Autofunction extends Equiv ℍ ℍ where
  /-- Holomorphicity of the forward self-map on `ℂ₊`. -/
  differentiableOn' : DifferentiableOn ℂ
    (fun z : ℂ ↦ if hz : 0 < z.im then (toFun ⟨z, hz⟩ : ℂ) else 0) upperHalfPlaneSet

namespace Autofunction

instance : EquivLike Autofunction ℍ ℍ where
  coe φ := φ.toFun
  inv φ := φ.invFun
  left_inv φ := φ.left_inv
  right_inv φ := φ.right_inv
  coe_injective' f g h₁ _ := by
    cases f with | mk ef _ => cases g with | mk eg _ => congr; exact Equiv.ext (congrFun h₁)

@[ext] theorem ext {φ ψ : Autofunction} (h : ∀ z : ℍ, φ z = ψ z) : φ = ψ := DFunLike.ext φ ψ h

/-- Forgetful coercion from `Autofunction` to `Endofunction`. -/
def toEndofunction (φ : Autofunction) : Endofunction := ⟨φ, φ.differentiableOn'⟩
@[simp] theorem toEndofunction_apply (φ : Autofunction) (z : ℍ) : φ.toEndofunction z = φ z := by
  change φ.toEndofunction.toFun z = φ z; rw [toEndofunction]

/-- `φ.toEndofunction.extend` satisfies `IsAutofunction`. -/
theorem isAutofunction_extend (φ : Autofunction) : IsAutofunction φ.toEndofunction.extend := by
  refine isAutofunction_def _ |>.mpr ⟨φ.toEndofunction.isEndofunction_extend,
    ⟨(isEndofunction_def _ |>.mp φ.toEndofunction.isEndofunction_extend).2, ?_, ?_⟩⟩
  · intro z hz w hw hzw
    have hz' : 0 < z.im := hz; have hw' : 0 < w.im := hw
    rw [Endofunction.extend_apply_of_im_pos _ hz',
      Endofunction.extend_apply_of_im_pos _ hw', toEndofunction_apply, toEndofunction_apply] at hzw
    exact congrArg UpperHalfPlane.coe (φ.toEquiv.injective (UpperHalfPlane.ext hzw))
  · intro w hw; let u : ℍ := φ.toEquiv.symm ⟨w, hw⟩
    exact ⟨(u : ℂ), u.im_pos, by
      rw [Endofunction.extend_coe, toEndofunction_apply]
      exact congrArg UpperHalfPlane.coe (φ.toEquiv.apply_symm_apply ⟨w, hw⟩)⟩

/-- Construct an `Autofunction` from a bijective `Endofunction`. -/
def ofBijective (φ : Endofunction) (hφ : Function.Bijective φ) : Autofunction :=
  ⟨Equiv.ofBijective φ hφ, φ.differentiableOn'⟩
@[simp] theorem ofBijective_apply (φ : Endofunction) (hφ : Function.Bijective φ) (z : ℍ) :
    ofBijective φ hφ z = φ z := by
  change (ofBijective φ hφ).toEquiv z = φ z; rw [ofBijective]; rfl

/-- An `Endofunction` comes from an `Autofunction` iff it is bijective on $\mathbb{H}$. -/
theorem exists_toEndofunction_eq_iff {φ : Endofunction} :
    (∃ ψ : Autofunction, ψ.toEndofunction = φ) ↔ Function.Bijective φ :=
  ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ ψ.toEquiv.bijective, fun hφ ↦ ⟨ofBijective φ hφ, by ext z : 1; simp⟩⟩

/-- Construct an `Autofunction` from an unbundled function satisfying `IsAutofunction`. -/
def ofIsAutofunction {f : ℂ → ℂ} (hf : IsAutofunction f) : Autofunction :=
  ofBijective (Endofunction.ofIsEndofunction (isAutofunction_def f |>.mp hf).1)
    (show Function.Bijective (Endofunction.ofIsEndofunction (isAutofunction_def f |>.mp hf).1) from
      ⟨fun z w h ↦ UpperHalfPlane.ext <| (isAutofunction_def f |>.mp hf).2.injOn z.im_pos w.im_pos
          (by simpa using congrArg UpperHalfPlane.coe h),
        fun w ↦ by
          obtain ⟨z, hz, hzw⟩ := (isAutofunction_def f |>.mp hf).2.surjOn w.im_pos
          exact ⟨⟨z, hz⟩, UpperHalfPlane.ext (by simpa using hzw)⟩⟩)

@[simp] theorem coe_ofIsAutofunction_apply {f : ℂ → ℂ} (hf : IsAutofunction f) (z : ℍ) :
    ((ofIsAutofunction hf z : ℍ) : ℂ) = f z := by
  rw [ofIsAutofunction, ofBijective_apply, Endofunction.coe_ofIsEndofunction_apply]

/-- Inverse of an `Autofunction`, holomorphic by the holomorphic inverse function theorem. -/
def symm (φ : Autofunction) : Autofunction where
  toEquiv := φ.toEquiv.symm
  differentiableOn' := by
    refine (isAutofunction_iff.mp φ.isAutofunction_extend.invFunOn).1.congr fun w hw ↦ ?_
    have hw' : 0 < w.im := hw; split_ifs
    let u : ℍ := φ.toEquiv.symm ⟨w, hw'⟩
    have hfu : φ.toEndofunction.extend (u : ℂ) = w := by
      rw [Endofunction.extend_coe, toEndofunction_apply]
      exact congrArg UpperHalfPlane.coe (φ.toEquiv.apply_symm_apply ⟨w, hw'⟩)
    exact (hfu ▸ (isAutofunction_iff.mp φ.isAutofunction_extend).2.injOn.leftInvOn_invFunOn
      u.im_pos).symm

@[simp] theorem symm_apply_apply (φ : Autofunction) (z : ℍ) : φ.symm (φ z) = z := by
  change φ.symm.toEquiv (φ z) = z; rw [symm]; exact φ.toEquiv.symm_apply_apply z
@[simp] theorem apply_symm_apply (φ : Autofunction) (z : ℍ) : φ (φ.symm z) = z := by
  change φ.toEquiv (φ.symm.toEquiv z) = z; rw [symm]; exact φ.toEquiv.apply_symm_apply z

/-- Composition group structure on $\mathrm{Aut}(\mathbb{C}_+)$. -/
instance : Group Autofunction where
  one := ⟨Equiv.refl ℍ, differentiableOn_id.congr fun z hz ↦ by
    have hz' : 0 < z.im := hz; split_ifs; rfl⟩
  mul φ ψ := ⟨ψ.toEquiv.trans φ.toEquiv,
    (φ.toEndofunction * ψ.toEndofunction).differentiableOn_extend.congr fun z hz ↦ by
      have hz' : 0 < z.im := hz; simp [hz']; rfl⟩
  inv := symm
  one_mul _ := by ext : 1; rfl
  mul_one _ := by ext : 1; rfl
  mul_assoc _ _ _ := by ext : 1; rfl
  inv_mul_cancel φ := by ext z : 1; exact φ.symm_apply_apply z

@[simp] theorem one_apply (z : ℍ) : (1 : Autofunction) z = z := by rfl
@[simp] theorem mul_apply (φ ψ : Autofunction) (z : ℍ) : (φ * ψ) z = φ (ψ z) := by rfl
@[simp] theorem inv_apply (φ : Autofunction) (z : ℍ) : φ⁻¹ z = φ.symm z := by rfl

/-- Inclusion of $\mathrm{Aut}(\mathbb{C}_+)$ into $\mathrm{End}(\mathbb{C}_+)$. -/
def toEndofunctionMonoidHom : Autofunction →* Endofunction where
  toFun := toEndofunction
  map_one' := by ext z : 1; simp
  map_mul' _ _ := by ext z : 1; simp

end Autofunction

/-- Atomic Nevanlinna kernel $\phi_s(z)$ for $s \in \overline{\mathbb{R}}$ and $z \in \mathbb{C}$,
given by $(1 + sz)/(s - z)$ for finite $s \in \mathbb{R}$ and $z$ at $s = \infty$. -/
def atomicKernel (s : OnePoint ℝ) (z : ℂ) : ℂ :=
  OnePoint.rec z (fun x : ℝ ↦ (1 + (x : ℂ) * z) / ((x : ℂ) - z)) s
/-- Unfolding lemma for `atomicKernel`. -/
theorem atomicKernel_def (s : OnePoint ℝ) (z : ℂ) :
    atomicKernel s z = OnePoint.rec z (fun x : ℝ ↦ (1 + (x : ℂ) * z) / ((x : ℂ) - z)) s := by
  rw [atomicKernel]
/-- At a finite boundary point $x \in \mathbb{R}$, `atomicKernel x z = (1 + x z)/(x - z)`. -/
@[simp] theorem atomicKernel_coe (x : ℝ) (z : ℂ) :
    atomicKernel (x : OnePoint ℝ) z = (1 + (x : ℂ) * z) / ((x : ℂ) - z) := by
  rw [atomicKernel_def]; rfl
/-- At $x \in \mathbb{R}$, `atomicKernel x z` coincides with `TauCeti.nevanlinnaKernel z x`. -/
theorem atomicKernel_coe_eq_nevanlinnaKernel (x : ℝ) (z : ℂ) :
    atomicKernel (x : OnePoint ℝ) z = TauCeti.nevanlinnaKernel z x := by
  rw [atomicKernel_coe, TauCeti.nevanlinnaKernel_def]
/-- At $s = \infty$, `atomicKernel ∞ z = z`. -/
@[simp] theorem atomicKernel_infty (z : ℂ) : atomicKernel ∞ z = z := by rw [atomicKernel_def]; rfl

/-- Every atomic kernel fixes $i \in \mathbb{C}_+$: $\phi_s(i) = i$. -/
@[simp] theorem atomicKernel_I (s : OnePoint ℝ) : atomicKernel s I = I := by
  induction s using OnePoint.rec with
  | infty => exact atomicKernel_infty I
  | coe x =>
    rw [atomicKernel_coe, div_eq_iff (fun h ↦ by have := congrArg Complex.im h; simp at this)]
    linear_combination I_sq

/-- Schwarz symmetry of the atomic kernel: $\phi_s(\overline{z}) = \overline{\phi_s(z)}$. -/
@[simp] theorem atomicKernel_conj (s : OnePoint ℝ) (z : ℂ) :
    atomicKernel s (conj z) = conj (atomicKernel s z) := by
  induction s using OnePoint.rec <;> simp

/-- Imaginary part of `atomicKernel` at a finite boundary point $x \in \mathbb{R}$. -/
theorem atomicKernel_coe_im (x : ℝ) (z : ℂ) :
    (atomicKernel (x : OnePoint ℝ) z).im = z.im * (1 + x ^ 2) / normSq ((x : ℂ) - z) := by
  rw [atomicKernel_coe_eq_nevanlinnaKernel, TauCeti.nevanlinnaKernel_im]

/-- On $\mathbb{C}_+$, `atomicKernel s z` has strictly positive imaginary part. -/
theorem atomicKernel_im_pos (s : OnePoint ℝ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    0 < (atomicKernel s z).im := by
  have hzim : 0 < z.im := hz
  induction s using OnePoint.rec with
  | infty => simpa using hzim
  | coe x =>
    rw [atomicKernel_coe_im]
    have hne : (x : ℂ) - z ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp only [sub_im, ofReal_im, zero_sub, zero_im] at this
      linarith
    exact div_pos (mul_pos hzim (by positivity)) (normSq_pos.mpr hne)

/-- Under `onePointRealHomeomorphCircle`, the Cayley-coordinate Herglotz kernel on $\mathbb{T}$
becomes `atomicKernel s z`. -/
theorem I_mul_herglotzKernel_onePointRealHomeomorphCircle (s : OnePoint ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    I * (((onePointRealHomeomorphCircle s : ℂ) + (z - I) / (z + I)) /
      ((onePointRealHomeomorphCircle s : ℂ) - (z - I) / (z + I))) = atomicKernel s z := by
  induction s using OnePoint.rec with
  | infty =>
    simp only [onePointRealHomeomorphCircle_infty, Circle.coe_one, atomicKernel_infty]
    field_simp [TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz), I_mul_I]; ring
  | coe x =>
    simpa only [onePointRealHomeomorphCircle_coe, atomicKernel_coe_eq_nevanlinnaKernel] using
      TauCeti.I_mul_herglotzKernel_cayley z x hz

/-- For any nonreal $z \in \mathbb{C} \setminus \mathbb{R}$, $s \mapsto \phi_s(z)$ is continuous
on $\overline{\mathbb{R}}$. -/
theorem continuous_atomicKernel_left {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (fun s : OnePoint ℝ ↦ atomicKernel s z) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, (TauCeti.continuous_nevanlinnaKernel hz).congr
    fun x ↦ (atomicKernel_coe_eq_nevanlinnaKernel x z).symm⟩
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, atomicKernel_infty]
  have hcob : Tendsto (fun x : ℝ ↦ (x : ℂ) - z) (cobounded ℝ) (cobounded ℂ) :=
    (tendsto_sub_const_cobounded z).comp Complex.isometry_ofReal.antilipschitzWith.tendsto_cobounded
  have hlim : Tendsto (fun x : ℝ ↦ z + (1 + z ^ 2) * ((x : ℂ) - z)⁻¹) (cobounded ℝ) (𝓝 z) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv₀_cobounded.comp hcob).const_mul (1 + z ^ 2))
  refine hlim.congr fun x ↦ ?_
  have hne : (x : ℂ) - z ≠ 0 := fun h ↦ hz <| by
    simpa only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] using congrArg Complex.im h
  rw [atomicKernel_coe_eq_nevanlinnaKernel, TauCeti.nevanlinnaKernel_eq_add_div hne, div_eq_mul_inv]

/-- Bundled continuous function $s \mapsto \phi_s(z)$ in $C(\overline{\mathbb{R}}, \mathbb{C})$ for
$z \in \mathbb{C} \setminus \mathbb{R}$. -/
def atomicKernelContinuousMap (z : ℂ) (hz : z.im ≠ 0) : C(OnePoint ℝ, ℂ) :=
  ⟨fun s ↦ atomicKernel s z, continuous_atomicKernel_left hz⟩

@[simp] theorem atomicKernelContinuousMap_apply (z : ℂ) (hz : z.im ≠ 0) (s : OnePoint ℝ) :
    atomicKernelContinuousMap z hz s = atomicKernel s z := by
  rw [atomicKernelContinuousMap]; rfl

/-- Each `atomicKernel s` ($s \in \overline{\mathbb{R}}$) is an endofunction of $\mathbb{C}_+$. -/
theorem isEndofunction_atomicKernel (s : OnePoint ℝ) : IsEndofunction (atomicKernel s) := by
  refine isEndofunction_iff.mpr ⟨?_, fun _ hz ↦ atomicKernel_im_pos s hz⟩
  induction s using OnePoint.rec with
  | infty => rw [funext atomicKernel_infty]; exact differentiableOn_id
  | coe x =>
    rw [funext (atomicKernel_coe x)]
    refine ((differentiableOn_const (1 : ℂ)).add
      (differentiableOn_id.const_mul (x : ℂ))).div
      ((differentiableOn_const (x : ℂ)).sub differentiableOn_id) fun z hz h0 ↦ ?_
    have hzim : 0 < z.im := hz
    have := congrArg Complex.im h0
    simp only [sub_im, ofReal_im, zero_sub, zero_im] at this; linarith

private lemma atomicKernel_neg_comp (s : OnePoint ℝ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    atomicKernel (OnePoint.map Neg.neg s) (atomicKernel s z) = z := by
  induction s using OnePoint.rec with
  | infty => simp
  | coe x =>
    have hxz : (x : ℂ) - z ≠ 0 := fun h ↦ by
      have hzim : 0 < z.im := hz
      have := congrArg Complex.im h; simp only [sub_im, ofReal_im, zero_sub, zero_im] at this
      linarith
    have hx2 : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
    simp only [OnePoint.map_some, atomicKernel_coe]; push_cast
    have hnum : 1 + -(x : ℂ) * ((1 + (x : ℂ) * z) / ((x : ℂ) - z)) =
        (-z * (1 + (x : ℂ) ^ 2)) / ((x : ℂ) - z) := by field_simp [hxz]; ring
    have hden : -(x : ℂ) - (1 + (x : ℂ) * z) / ((x : ℂ) - z) =
        (-(1 + (x : ℂ) ^ 2)) / ((x : ℂ) - z) := by field_simp [hxz]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ hxz]; field_simp [hx2]

/-- For every $s \in \overline{\mathbb{R}}$, `atomicKernel s` is an autofunction of
$\mathbb{C}_+$, with inverse `atomicKernel (OnePoint.map Neg.neg s)`. -/
theorem isAutofunction_atomicKernel (s : OnePoint ℝ) : IsAutofunction (atomicKernel s) := by
  refine isAutofunction_def _ |>.mpr ⟨isEndofunction_atomicKernel s, Set.InvOn.bijOn
    ⟨fun z hz ↦ atomicKernel_neg_comp s hz, fun z hz ↦ ?_⟩
    (isEndofunction_def _ |>.mp (isEndofunction_atomicKernel s)).2
    (isEndofunction_def _ |>.mp (isEndofunction_atomicKernel (OnePoint.map Neg.neg s))).2⟩
  simpa [TauCeti.onePointMap_involutive neg_involutive s] using
    atomicKernel_neg_comp (OnePoint.map Neg.neg s) hz

/-- Bundled atomic endofunction $\phi_s \in \mathrm{End}(\mathbb{C}_+)$. -/
def atomicEndofunction (s : OnePoint ℝ) : Endofunction :=
  Endofunction.ofIsEndofunction (isEndofunction_atomicKernel s)

@[simp] theorem coe_atomicEndofunction_apply (s : OnePoint ℝ) (z : ℍ) :
    ((atomicEndofunction s z : ℍ) : ℂ) = atomicKernel s z := by
  rw [atomicEndofunction, Endofunction.coe_ofIsEndofunction_apply]

/-- Bundled atomic autofunction $\phi_s \in \mathrm{Aut}(\mathbb{C}_+)$. -/
def atomicAutofunction (s : OnePoint ℝ) : Autofunction :=
  Autofunction.ofIsAutofunction (isAutofunction_atomicKernel s)

@[simp] theorem coe_atomicAutofunction_apply (s : OnePoint ℝ) (z : ℍ) :
    ((atomicAutofunction s z : ℍ) : ℂ) = atomicKernel s z := by
  rw [atomicAutofunction, Autofunction.coe_ofIsAutofunction_apply]

/-! ### Herglotz–Nevanlinna integral representation and uniqueness on $\overline{\mathbb{R}}$ -/

/-- The Herglotz–Nevanlinna integral $\alpha + \int_{\overline{\mathbb{R}}} \phi_s(z)\,\nu(ds)$ for
$\alpha \in \mathbb{R}$ and a Borel measure $\nu$ on $\overline{\mathbb{R}}$. -/
def nevanlinnaIntegral (α : ℝ) (ν : Measure (OnePoint ℝ)) (z : ℂ) : ℂ :=
  (α : ℂ) + ∫ s : OnePoint ℝ, atomicKernel s z ∂ν

/-- Unfolding lemma for `nevanlinnaIntegral`. -/
theorem nevanlinnaIntegral_def (α : ℝ) (ν : Measure (OnePoint ℝ)) (z : ℂ) :
    nevanlinnaIntegral α ν z = (α : ℂ) + ∫ s : OnePoint ℝ, atomicKernel s z ∂ν := by
  rw [nevanlinnaIntegral]

/-- Splitting the mass at $\infty$ writes `nevanlinnaIntegral α ν z` as
$\alpha + \nu(\{\infty\}) z + \int_{\mathbb{R}} \frac{1 + xz}{x - z}\,\nu(dx)$. -/
theorem nevanlinnaIntegral_eq_add_integral_realPartMeasure (α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] {z : ℂ} (hz : z.im ≠ 0) :
    nevanlinnaIntegral α ν z = (α : ℂ) + (ν.real {∞} : ℂ) * z +
      ∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z) ∂(realPartMeasure ν) := by
  rw [nevanlinnaIntegral_def,
    integral_onePointReal_of_continuous ν (continuous_atomicKernel_left hz)]
  simp only [atomicKernel_infty, atomicKernel_coe, Complex.real_smul, add_assoc]

/-- Evaluating `nevanlinnaIntegral α ν` at $i$ gives $\alpha + i\,\nu(\overline{\mathbb{R}})$. -/
@[simp] theorem nevanlinnaIntegral_I (α : ℝ) (ν : Measure (OnePoint ℝ)) :
    nevanlinnaIntegral α ν I = (α : ℂ) + (ν.real univ : ℂ) * I := by
  rw [nevanlinnaIntegral_def]; simp [Complex.real_smul]

/-- The real part of `nevanlinnaIntegral α ν I` is $\alpha$. -/
theorem nevanlinnaIntegral_I_re (α : ℝ) (ν : Measure (OnePoint ℝ)) :
    (nevanlinnaIntegral α ν I).re = α := by simp

/-- The imaginary part of `nevanlinnaIntegral α ν I` is $\nu(\overline{\mathbb{R}})$. -/
theorem nevanlinnaIntegral_I_im (α : ℝ) (ν : Measure (OnePoint ℝ)) :
    (nevanlinnaIntegral α ν I).im = ν.real univ := by simp

/-- Pushing $\nu$ along `onePointRealHomeomorphCircle` identifies `nevanlinnaIntegral α ν` with the
Cayley-coordinate Herglotz transform on $\mathbb{T}$. -/
theorem nevanlinnaIntegral_eq_add_I_mul_herglotzTransform (α : ℝ) (ν : Measure (OnePoint ℝ))
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    nevanlinnaIntegral α ν z =
      (α : ℂ) + I * (ν.map onePointRealHomeomorphCircle).herglotzTransform ((z - I) / (z + I)) := by
  rw [nevanlinnaIntegral_def, Measure.herglotzTransform_def, ← integral_const_mul,
    onePointRealHomeomorphCircle.measurableEmbedding.integral_map]
  exact congrArg ((α : ℂ) + ·) (integral_congr_ae (ae_of_all _ fun s ↦
    (I_mul_herglotzKernel_onePointRealHomeomorphCircle s hz).symm))

/-- For finite $\nu$, `nevanlinnaIntegral α ν` is holomorphic on $\mathbb{C}_+$. -/
theorem differentiableOn_nevanlinnaIntegral (α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] : DifferentiableOn ℂ (nevanlinnaIntegral α ν) upperHalfPlaneSet := by
  refine (TauCeti.differentiableOn_and_im_nonneg_iff_exists_eq_I_mul_herglotzTransform_cayley_add
    |>.mpr ⟨ν.map onePointRealHomeomorphCircle, α, inferInstance, fun z hz ↦ ?_⟩).1
  rw [nevanlinnaIntegral_eq_add_I_mul_herglotzTransform α ν hz, add_comm]

/-- For finite $\nu$, `nevanlinnaIntegral α ν` has nonnegative imaginary part on $\mathbb{C}_+$. -/
theorem nevanlinnaIntegral_im_nonneg (α : ℝ) (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν]
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : 0 ≤ (nevanlinnaIntegral α ν z).im := by
  refine (TauCeti.differentiableOn_and_im_nonneg_iff_exists_eq_I_mul_herglotzTransform_cayley_add
    |>.mpr ⟨ν.map onePointRealHomeomorphCircle, α, inferInstance, fun w hw ↦ ?_⟩).2 z hz
  rw [nevanlinnaIntegral_eq_add_I_mul_herglotzTransform α ν hw, add_comm]

/-- `nevanlinnaIntegral α ν` (with $\nu$ finite) is an endofunction if and only if $\nu \neq 0$. -/
theorem isEndofunction_nevanlinnaIntegral_iff {α : ℝ} {ν : Measure (OnePoint ℝ)}
    [IsFiniteMeasure ν] : IsEndofunction (nevanlinnaIntegral α ν) ↔ ν ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hne ↦ ?_⟩
  · subst h0
    have hI := (isEndofunction_iff.mp h).2 I (by simp [upperHalfPlaneSet])
    simp at hI
  · rcases (im_nonneg_iff_isEndofunction_or_eq_const
      (differentiableOn_nevanlinnaIntegral α ν)).mp
      (fun _ hz ↦ nevanlinnaIntegral_im_nonneg α ν hz) with hendo | ⟨c, hc⟩
    · exact hendo
    · exfalso
      have hI := congrArg Complex.im (hc I (by simp [upperHalfPlaneSet]))
      rw [nevanlinnaIntegral_I_im, ofReal_im] at hI
      exact hne (Measure.measure_univ_eq_zero.mp
        ((measureReal_eq_zero_iff (measure_ne_top ν univ)).mp hI))

private lemma continuous_coe_circle : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val

private def circleCharBCF (k : ℤ) : Circle →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z : Circle ↦ ((z ^ k : Circle) : ℂ),
    Continuous.zpow₀ continuous_coe_circle k fun z ↦ Or.inl (Circle.coe_ne_zero z)⟩

private lemma circleCharBCF_apply (k : ℤ) (z : Circle) :
    circleCharBCF k z = ((z ^ k : Circle) : ℂ) := rfl

private lemma circleCharBCF_zero : circleCharBCF 0 = 1 := by
  ext z; change ((z ^ (0 : ℤ) : Circle) : ℂ) = 1; simp

private lemma circleCharBCF_mul (j k : ℤ) :
    circleCharBCF j * circleCharBCF k = circleCharBCF (j + k) := by
  ext z; change circleCharBCF j z * circleCharBCF k z = circleCharBCF (j + k) z
  simp [circleCharBCF_apply, zpow_add]

private lemma star_circleCharBCF (k : ℤ) : star (circleCharBCF k) = circleCharBCF (-k) := by
  ext z; change conj (circleCharBCF k z) = circleCharBCF (-k) z
  rw [circleCharBCF_apply, circleCharBCF_apply, zpow_neg, ← Circle.coe_inv_eq_conj]

private def circleFourierStarSubalgebra : StarSubalgebra ℂ (Circle →ᵇ ℂ) where
  carrier := Submodule.span ℂ (range circleCharBCF)
  mul_mem' {a b} ha hb := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact circleCharBCF_mul j k ▸ Submodule.subset_span ⟨_, rfl⟩
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
    | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  one_mem' := circleCharBCF_zero ▸ Submodule.subset_span ⟨0, rfl⟩
  add_mem' := add_mem
  zero_mem' := zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← circleCharBCF_zero]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact star_circleCharBCF k ▸ Submodule.subset_span ⟨-k, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [star_add]; exact add_mem hu hv
    | smul c u _ hu => rw [star_smul]; exact Submodule.smul_mem _ (star c) hu

private lemma hasFPowerSeriesAt_herglotz_aux (μ : Measure Circle) [IsFiniteMeasure μ] :
    HasFPowerSeriesAt (fun w : ℂ ↦ (μ.herglotzTransform w + (μ.real univ : ℂ)) / 2)
      (.ofScalars ℂ fun n : ℕ ↦ ∫ z : Circle, conj (z : ℂ) ^ n ∂μ) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
  rw [zero_add]; have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  simp_rw [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  have hsum_coeff : Summable (fun n : ℕ ↦ w ^ n * ∫ z : Circle, conj (z : ℂ) ^ n ∂μ) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg w) hw_lt).mul_right (μ.real univ)) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq (by simp))
      (pow_nonneg (norm_nonneg w) n)
  refine hsum_coeff.hasSum_iff.mpr ?_
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (fun z : Circle ↦ (w * conj (z : ℂ)) ^ n) μ :=
    fun n ↦ ((continuous_const.mul (continuous_conj.comp continuous_coe_circle)).pow n
      |>.aestronglyMeasurable)
  have hf_lint : ∑' n : ℕ, ∫⁻ z : Circle, ‖(w * conj (z : ℂ)) ^ n‖ₑ ∂μ ≠ ⊤ := by
    have heq : (fun n : ℕ ↦ ∫⁻ z : Circle, ‖(w * conj (z : ℂ)) ^ n‖ₑ ∂μ) =
        fun n : ℕ ↦ (‖w‖ₑ ^ n) * μ univ := by
      ext n
      rw [show (fun z : Circle ↦ ‖(w * conj (z : ℂ)) ^ n‖ₑ) = fun _ ↦ ‖w‖ₑ ^ n by
        ext z; rw [eNorm_pow, eNorm_mul, RCLike.eNorm_conj, Circle.eNorm_coe, mul_one],
        lintegral_const]
    rw [heq, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (measure_ne_top μ univ)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr ((tsub_pos_iff_lt.mpr
      (by rw [eNorm_eq_nnNorm]; exact_mod_cast hw_lt)).ne')
  have hterm : (fun n : ℕ ↦ w ^ n * ∫ z : Circle, conj (z : ℂ) ^ n ∂μ) =
      fun n : ℕ ↦ ∫ z : Circle, (w * conj (z : ℂ)) ^ n ∂μ := by
    ext n; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (mul_pow w (conj (z : ℂ)) n).symm)
  rw [hterm, ← integral_tsum hf_meas hf_lint]
  have hpoint : (fun z : Circle ↦ ∑' n : ℕ, (w * conj (z : ℂ)) ^ n) =
      fun z : Circle ↦ (((z : ℂ) + w) / ((z : ℂ) - w) + 1) / 2 := by
    ext z
    rw [tsum_geometric_of_norm_lt_one (by simpa using hw_lt), ← Circle.coe_inv_eq_conj,
      Circle.coe_inv]
    have hz0 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    have hzw : (z : ℂ) - w ≠ 0 := fun h ↦ hw_lt.ne ((sub_eq_zero.mp h) ▸ Circle.norm_coe z)
    have h1w : 1 - w * (z : ℂ)⁻¹ ≠ 0 := fun h ↦ hzw <| by
      have := congrArg ((z : ℂ) * ·) h
      rw [mul_sub, mul_one, mul_zero, ← mul_assoc, mul_comm (z : ℂ) w, mul_assoc,
        mul_inv_cancel₀ hz0, mul_one] at this; exact this
    field_simp [hz0, hzw, h1w]; ring
  have hint_ker : Integrable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (continuous_coe_circle.add continuous_const).div
      (continuous_coe_circle.sub continuous_const) fun z (h : (z : ℂ) - w = 0) ↦
        hw_lt.ne ((sub_eq_zero.mp h) ▸ Circle.norm_coe z)
  rw [hpoint, integral_div, integral_add hint_ker (integrable_const 1),
    Measure.herglotzTransform_def]; simp

/-- Uniqueness of the Herglotz representing measure on the unit circle $\mathbb{T}$. -/
theorem eq_of_herglotzTransform_eq_on_ball {μ₁ μ₂ : Measure Circle} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂]
    (h : ∀ w ∈ ball (0 : ℂ) 1, μ₁.herglotzTransform w = μ₂.herglotzTransform w) : μ₁ = μ₂ := by
  have hm0 : (μ₁.real univ : ℂ) = (μ₂.real univ : ℂ) := by
    simpa using h 0 (mem_ball_self one_pos)
  have hev : (fun w : ℂ ↦ (μ₁.herglotzTransform w + (μ₁.real univ : ℂ)) / 2) =ᶠ[𝓝 0]
      fun w : ℂ ↦ (μ₂.herglotzTransform w + (μ₂.real univ : ℂ)) / 2 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw; rw [h w hw, hm0]
  have hcoeff : (fun n : ℕ ↦ ∫ z : Circle, conj (z : ℂ) ^ n ∂μ₁) =
      fun n : ℕ ↦ ∫ z : Circle, conj (z : ℂ) ^ n ∂μ₂ :=
    (FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℂ)
      (c := fun n : ℕ ↦ ∫ z : Circle, conj (z : ℂ) ^ n ∂μ₁)
      (fun n : ℕ ↦ ∫ z : Circle, conj (z : ℂ) ^ n ∂μ₂)).mp
      ((hasFPowerSeriesAt_herglotz_aux μ₁).eq_formalMultilinearSeries_of_eventually
        (hasFPowerSeriesAt_herglotz_aux μ₂) hev)
  have hchar : ∀ k : ℤ, ∫ z : Circle, circleCharBCF k z ∂μ₁ =
      ∫ z : Circle, circleCharBCF k z ∂μ₂ := fun k ↦ by
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · have hconj : ∀ μ : Measure Circle, ∫ z : Circle, circleCharBCF (n : ℤ) z ∂μ =
          conj (∫ z : Circle, conj (z : ℂ) ^ n ∂μ) := fun μ ↦ by
        rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        change ((z ^ (n : ℤ) : Circle) : ℂ) = conj (conj (z : ℂ) ^ n)
        rw [zpow_natCast, Circle.coe_pow, map_pow, conj_conj]
      rw [hconj μ₁, hconj μ₂, congrFun hcoeff n]
    · have hneg : ∀ μ : Measure Circle, ∫ z : Circle, circleCharBCF (-(n : ℤ)) z ∂μ =
          ∫ z : Circle, conj (z : ℂ) ^ n ∂μ := fun μ ↦
        integral_congr_ae (ae_of_all _ fun z ↦ by
          rw [circleCharBCF_apply, zpow_neg, zpow_natCast, ← inv_pow, Circle.coe_pow,
            Circle.coe_inv_eq_conj])
      rw [hneg μ₁, hneg μ₂, congrFun hcoeff n]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := circleFourierStarSubalgebra)
    (fun z₁ z₂ hz ↦ ⟨circleCharBCF 1, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ
      (circleCharBCF 1), StarSubalgebra.mem_map.mpr ⟨circleCharBCF 1,
        Submodule.subset_span ⟨1, rfl⟩, rfl⟩, rfl⟩,
      by simpa [circleCharBCF_apply] using Circle.coe_injective.ne hz⟩) fun g hg ↦ ?_
  change g ∈ Submodule.span ℂ (range circleCharBCF) at hg
  induction hg using Submodule.span_induction with
  | mem f hf => obtain ⟨k, rfl⟩ := hf; exact hchar k
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [FunLike.coe_add, Pi.add_apply]
    rw [integral_add (u.integrable μ₁) (v.integrable μ₁),
      integral_add (u.integrable μ₂) (v.integrable μ₂), hu, hv]
  | smul c u _ hu =>
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hu]

/-- Herglotz–Riesz representation with uniqueness on the open unit disk $D$. -/
theorem existsUnique_isFiniteMeasure_eq_herglotzTransform_add {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (ball 0 1)) (hre : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (ϕ w).re) :
    ∃! μ : Measure Circle, IsFiniteMeasure μ ∧
      ∀ w ∈ ball (0 : ℂ) 1, ϕ w = μ.herglotzTransform w + (ϕ 0).im * I := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hϕ hre
  refine ⟨μ, ⟨hμ, hrep⟩, fun ν ⟨hν, hνrep⟩ ↦ ?_⟩
  let _ := hμ; let _ := hν
  exact eq_of_herglotzTransform_eq_on_ball fun w hw ↦ by
    linear_combination (hνrep w hw).symm + hrep w hw

/-- Uniqueness of $(\alpha, \nu)$ in the Herglotz–Nevanlinna integral representation. -/
theorem nevanlinnaIntegral_injOn_upperHalfPlaneSet {α₁ α₂ : ℝ}
    {ν₁ ν₂ : Measure (OnePoint ℝ)} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : ∀ z ∈ upperHalfPlaneSet, nevanlinnaIntegral α₁ ν₁ z = nevanlinnaIntegral α₂ ν₂ z) :
    α₁ = α₂ ∧ ν₁ = ν₂ := by
  have hα : α₁ = α₂ := by simpa using congrArg Complex.re (h I (by simp [upperHalfPlaneSet]))
  subst hα; refine ⟨rfl, ?_⟩
  have hmap : ν₁.map onePointRealHomeomorphCircle = ν₂.map onePointRealHomeomorphCircle := by
    refine eq_of_herglotzTransform_eq_on_ball fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.surjOn hw
    have hz_eq := h z hz
    rw [nevanlinnaIntegral_eq_add_I_mul_herglotzTransform α₁ ν₁ hz,
      nevanlinnaIntegral_eq_add_I_mul_herglotzTransform α₁ ν₂ hz] at hz_eq
    exact mul_left_cancel₀ I_ne_zero (add_left_cancel hz_eq)
  have hsymm := fun (ν : Measure (OnePoint ℝ)) ↦
    Measure.map_map onePointRealHomeomorphCircle.symm.continuous.measurable
      onePointRealHomeomorphCircle.continuous.measurable (μ := ν)
  calc
    ν₁ = (ν₁.map onePointRealHomeomorphCircle).map onePointRealHomeomorphCircle.symm := by
      rw [hsymm]; simp
    _ = (ν₂.map onePointRealHomeomorphCircle).map onePointRealHomeomorphCircle.symm := by rw [hmap]
    _ = ν₂ := by rw [hsymm]; simp

/-- Existence and uniqueness of the representing measure on $\overline{\mathbb{R}}$ for any
holomorphic function $\varphi$ on $\mathbb{C}_+$ with $\mathrm{Im}\,\varphi \ge 0$. -/
theorem existsUnique_representingMeasure_of_im_nonneg {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) :
    ∃! ν : Measure (OnePoint ℝ), IsFiniteMeasure ν ∧
      ∀ z ∈ upperHalfPlaneSet, φ z = nevanlinnaIntegral (φ I).re ν z := by
  obtain ⟨μ, hμ, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_I_mul_herglotzTransform_cayley_add hφ him
  let _ := hμ
  let ν : Measure (OnePoint ℝ) := μ.map onePointRealHomeomorphCircle.symm
  have hmap : ν.map onePointRealHomeomorphCircle = μ := by
    dsimp only [ν]; rw [Measure.map_map onePointRealHomeomorphCircle.continuous.measurable
      onePointRealHomeomorphCircle.symm.continuous.measurable]; simp
  have hνrep : ∀ z ∈ upperHalfPlaneSet, φ z = nevanlinnaIntegral (φ I).re ν z := fun z hz ↦ by
    rw [nevanlinnaIntegral_eq_add_I_mul_herglotzTransform (φ I).re ν hz, hmap, hrep z hz, add_comm]
  refine ⟨ν, ⟨inferInstance, hνrep⟩, fun ν' ⟨hν', hν'rep⟩ ↦ ?_⟩
  let _ := hν'
  exact (nevanlinnaIntegral_injOn_upperHalfPlaneSet fun z hz ↦
    (hν'rep z hz).symm.trans (hνrep z hz)).2

/-- Existence and uniqueness of the nonzero representing measure for
$\varphi \in \mathrm{End}(\mathbb{C}_+)$. -/
theorem existsUnique_representingMeasure_of_isEndofunction {φ : ℂ → ℂ} (hφ : IsEndofunction φ) :
    ∃! ν : Measure (OnePoint ℝ), IsFiniteMeasure ν ∧ ν ≠ 0 ∧
      ∀ z ∈ upperHalfPlaneSet, φ z = nevanlinnaIntegral (φ I).re ν z := by
  obtain ⟨hdiff, him_pos⟩ := isEndofunction_iff.mp hφ
  obtain ⟨ν, ⟨hν, hrep⟩, hunique⟩ :=
    existsUnique_representingMeasure_of_im_nonneg hdiff fun z hz ↦ (him_pos z hz).le
  let _ := hν
  have hne : ν ≠ 0 := (isEndofunction_nevanlinnaIntegral_iff (α := (φ I).re)).mp
    (isEndofunction_iff.mpr ⟨differentiableOn_nevanlinnaIntegral _ _,
      fun z hz ↦ hrep z hz ▸ him_pos z hz⟩)
  exact ⟨ν, ⟨hν, hne, hrep⟩, fun ν' ⟨hν', _, hν'rep⟩ ↦ hunique ν' ⟨hν', hν'rep⟩⟩

/-- Canonical representing measure on $\overline{\mathbb{R}}$ of a Pick function $\varphi$ on
$\mathbb{C}_+$ (and $0$ otherwise). -/
def representingMeasure (φ : ℂ → ℂ) : Measure (OnePoint ℝ) := by
  classical
  exact if h : DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im
    then (existsUnique_representingMeasure_of_im_nonneg h.1 h.2).exists.choose else 0

/-- `representingMeasure φ` is always a finite Borel measure on $\overline{\mathbb{R}}$. -/
scoped instance instIsFiniteMeasureRepresentingMeasure (φ : ℂ → ℂ) :
    IsFiniteMeasure (representingMeasure φ) := by
  rw [representingMeasure]; split_ifs with h
  · exact (existsUnique_representingMeasure_of_im_nonneg h.1 h.2).exists.choose_spec.1
  · infer_instance

/-- Every holomorphic $\varphi$ on $\mathbb{C}_+$ with $\mathrm{Im}\,\varphi \ge 0$ is represented
by `representingMeasure φ`. -/
theorem representingMeasure_spec {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    φ z = nevanlinnaIntegral (φ I).re (representingMeasure φ) z := by
  have hp : DifferentiableOn ℂ φ upperHalfPlaneSet ∧ ∀ w ∈ upperHalfPlaneSet, 0 ≤ (φ w).im :=
    ⟨hφ, him⟩
  rw [representingMeasure]; split_ifs
  exact (existsUnique_representingMeasure_of_im_nonneg hp.1 hp.2).exists.choose_spec.2 z hz

/-- Uniqueness elimination for `representingMeasure`. -/
theorem eq_representingMeasure_of_eq {φ : ℂ → ℂ} {α : ℝ} {ν : Measure (OnePoint ℝ)}
    [IsFiniteMeasure ν] (h : ∀ z ∈ upperHalfPlaneSet, φ z = nevanlinnaIntegral α ν z) :
    representingMeasure φ = ν := by
  have hφ := (differentiableOn_nevanlinnaIntegral α ν).congr fun z hz ↦ h z hz
  have him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im := fun z hz ↦
    h z hz ▸ nevanlinnaIntegral_im_nonneg α ν hz
  exact (nevanlinnaIntegral_injOn_upperHalfPlaneSet fun z hz ↦
    (representingMeasure_spec hφ him hz).symm.trans (h z hz)).2

/-- `representingMeasure` recovers $\nu$ from `nevanlinnaIntegral α ν`. -/
@[simp] theorem representingMeasure_nevanlinnaIntegral (α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] : representingMeasure (nevanlinnaIntegral α ν) = ν :=
  eq_representingMeasure_of_eq fun _ _ ↦ rfl

/-- The representing measure of an atomic endofunction $\phi_s$ is the Dirac measure $\delta_s$. -/
@[simp] theorem representingMeasure_atomicKernel (s : OnePoint ℝ) :
    representingMeasure (atomicKernel s) = Measure.dirac s :=
  eq_representingMeasure_of_eq (α := 0) fun _ _ ↦ by simp [nevanlinnaIntegral_def]

/-- Integrating the Nevanlinna kernel against $\frac{dx}{\pi(1 + x^2)}$ gives $i$. -/
theorem integral_nevanlinnaKernel_cauchy {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z) * ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ) = I := by
  let w : ℝ → ENNReal := fun x ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)
  have hw_int : Integrable (fun x : ℝ ↦ (Real.pi * (1 + x ^ 2))⁻¹) volume := by
    simpa [mul_inv_rev, mul_comm] using integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  let ρ : Measure ℝ := volume.withDensity w
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
  let ν₀ : Measure (OnePoint ℝ) := mkOnePointMeasure 0 ρ
  have hF_eq : ∀ u ∈ upperHalfPlaneSet, nevanlinnaIntegral 0 ν₀ u =
      ∫ x : ℝ, (1 + (x : ℂ) * u) / ((x : ℂ) - u) * ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ) := fun u hu ↦ by
    rw [nevanlinnaIntegral_eq_add_integral_realPartMeasure 0 ν₀ (ne_of_gt hu),
      mkOnePointMeasure_real_infty, realPartMeasure_mkOnePointMeasure]
    simp only [NNReal.coe_zero, ofReal_zero, zero_mul, add_zero, zero_add, ρ]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [w]; rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_comm]
  have hIm : ∀ u ∈ upperHalfPlaneSet, (nevanlinnaIntegral 0 ν₀ u).im = 1 := fun u hu ↦ by
    have huim : 0 < u.im := hu; rw [hF_eq u hu]
    have hint : Integrable (fun x : ℝ ↦
        (1 + (x : ℂ) * u) / ((x : ℂ) - u) * ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ)) volume := by
      refine (hw_int.norm.const_mul
        ((‖u + I‖ + ‖u - I‖) / (‖u + I‖ - ‖u - I‖))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real, ← TauCeti.nevanlinnaKernel_def]
      exact mul_le_mul_of_nonneg_right (TauCeti.norm_nevanlinnaKernel_le hu x)
        (norm_nonneg ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ))
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    have hpoint : ∀ x : ℝ,
        Complex.imCLM ((1 + (x : ℂ) * u) / ((x : ℂ) - u) * ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ)) =
        (Real.pi * u.im)⁻¹ * (1 + (u.im⁻¹ * (x - u.re)) ^ 2)⁻¹ := fun x ↦ by
      rw [Complex.imCLM_apply]
      have hx2 : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
      have hnsq : normSq ((x : ℂ) - u) = (x - u.re) ^ 2 + u.im ^ 2 := by
        simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]; ring
      have him_eq : ((1 + (x : ℂ) * u) / ((x : ℂ) - u) * ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ)).im =
          (TauCeti.nevanlinnaKernel u x).im * (Real.pi * (1 + x ^ 2))⁻¹ := by
        rw [← TauCeti.nevanlinnaKernel_def, mul_comm, ← Complex.real_smul, Complex.smul_im,
          smul_eq_mul, mul_comm]
      rw [him_eq, TauCeti.nevanlinnaKernel_im, hnsq]
      field_simp [hx2, huim.ne', (by positivity : (x - u.re) ^ 2 + u.im ^ 2 ≠ 0), Real.pi_ne_zero]
      ring
    simp_rw [hpoint]; rw [integral_const_mul,
      integral_sub_right_eq_self (fun y : ℝ ↦ (1 + (u.im⁻¹ * y) ^ 2)⁻¹) u.re,
      integral_univ_inv_one_add_mul_sq u.im⁻¹, abs_inv, div_inv_eq_mul, abs_of_pos huim]
    field_simp [Real.pi_ne_zero, huim.ne']
  obtain ⟨k, hk⟩ := ((differentiableOn_nevanlinnaIntegral 0 ν₀).analyticOnNhd
    isOpen_upperHalfPlaneSet).eq_const_of_im_eq_const hIm isOpen_upperHalfPlaneSet
    ⟨⟨I, by simp [upperHalfPlaneSet]⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hFI : nevanlinnaIntegral 0 ν₀ I = I := by
    rw [nevanlinnaIntegral_I, ofReal_zero, zero_add]
    have hmass : ν₀.real univ = 1 := by
      rw [measureReal_univ_onePointReal, mkOnePointMeasure_real_infty,
        realPartMeasure_mkOnePointMeasure, NNReal.coe_zero, zero_add, measureReal_def,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← integral_toReal (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        show (fun x : ℝ ↦ (w x).toReal) = fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹ by
          ext x; rw [ENNReal.toReal_ofReal (by positivity), mul_inv_rev, mul_comm],
        integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
    simp [hmass]
  rw [← hF_eq z hz, hk z hz, (hk I (by simp [upperHalfPlaneSet])).symm.trans hFI]

/-! ### Elementary linear fractional and affine endofunctions -/

/-- For $a \neq 0$ and $\mathrm{Im}\,c > 0$, the image of $\mathbb{C}_+$ under
$z \mapsto \frac{a}{z + c}$ is the open disk of center $\frac{-ia}{2\,\mathrm{Im}\,c}$ and radius
$\frac{|a|}{2\,\mathrm{Im}\,c}$. -/
theorem image_div_add_upperHalfPlaneSet {a c : ℂ} (ha : a ≠ 0) (hc : 0 < c.im) :
    (fun z : ℂ ↦ a / (z + c)) '' upperHalfPlaneSet =
      ball (-I * a / (2 * (c.im : ℂ))) (‖a‖ / (2 * c.im)) := by
  have h2c : (0 : ℝ) < 2 * c.im := by positivity
  have hcC : (c.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  ext w; simp only [mem_image, mem_ball, dist_eq_norm]
  have hball_iff : ∀ {u : ℂ}, u ≠ 0 →
      (‖u - -I * a / (2 * (c.im : ℂ))‖ < ‖a‖ / (2 * c.im) ↔ c.im < (a / u).im) := fun {u} hu ↦ by
    have hnorm : ‖u - -I * a / (2 * (c.im : ℂ))‖ = ‖(2 * c.im : ℝ) • u + I * a‖ / (2 * c.im) := by
      rw [show u - -I * a / (2 * (c.im : ℂ)) = ((2 * c.im : ℝ) • u + I * a) / (2 * (c.im : ℂ)) by
        rw [Complex.real_smul]; push_cast; field_simp [hcC]; ring,
        norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hc.le]
    rw [hnorm, div_lt_div_iff_of_pos_right h2c,
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    have hnsq : normSq ((2 * c.im : ℝ) • u + I * a) < normSq a ↔
        c.im * normSq u < a.im * u.re - a.re * u.im := by
      simp only [normSq_apply, add_re, add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        mul_re, mul_im, I_re, I_im]; constructor <;> intro h <;> nlinarith
    rw [hnsq, show (a / u).im = (a.im * u.re - a.re * u.im) / normSq u by rw [div_im]; ring,
      lt_div_iff₀ (normSq_pos.mpr hu)]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hzim : 0 < z.im := hz
    have hzc : z + c ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp only [add_im, zero_im] at this; linarith
    rw [hball_iff (div_ne_zero ha hzc), div_div_cancel₀ ha, add_im]; linarith
  · have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_sub, norm_neg, norm_div, norm_mul, norm_neg, norm_I, one_mul,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hc.le] at hw
      exact lt_irrefl _ hw
    have him : c.im < (a / w).im := (hball_iff hw0).mp hw
    exact ⟨a / w - c, by simp only [upperHalfPlaneSet, mem_ofPred_eq, sub_im]; linarith,
      by rw [sub_add_cancel, div_div_cancel₀ ha]⟩

private lemma im_neg_I_mul_div_two_mul (a : ℂ) (y : ℝ) :
    (-I * a / (2 * (y : ℂ))).im = -a.re / (2 * y) := by
  rw [show -I * a / (2 * (y : ℂ)) = ((2 * y)⁻¹ : ℝ) • (-I * a) by
    rw [Complex.real_smul, div_eq_inv_mul]; push_cast; ring, Complex.smul_im, smul_eq_mul]
  simp [mul_im, div_eq_inv_mul, mul_comm]

/-- For $a \neq 0$, $\varphi(z) = \frac{a}{z + c} + b$ is an endofunction of $\mathbb{C}_+$ iff
$\mathrm{Im}\,b \ge 0$, $\mathrm{Im}\,c \ge 0$, and
$|a| + \mathrm{Re}\,a \le 2\,(\mathrm{Im}\,b)\,(\mathrm{Im}\,c)$. -/
theorem isEndofunction_div_add_const_iff {a b c : ℂ} (ha : a ≠ 0) :
    IsEndofunction (fun z ↦ a / (z + c) + b) ↔
      0 ≤ b.im ∧ 0 ≤ c.im ∧ ‖a‖ + a.re ≤ 2 * b.im * c.im := by
  rw [isEndofunction_iff]
  refine ⟨fun ⟨_, hmaps⟩ ↦ ?_, fun ⟨hb, hc, habc⟩ ↦ ?_⟩
  · have hc : 0 ≤ c.im := by
      by_contra hlt; push Not at hlt
      have hnc : 0 < -c.im := neg_pos.mpr hlt
      let r : ℝ := min ((-c.im) / (2 * (‖a‖ + 1))) ((|b.im| + 1)⁻¹)
      have hr : 0 < r := lt_min (div_pos hnc (by positivity)) (by positivity)
      let z : ℂ := -c + (r : ℂ) * I * a
      have hz : z ∈ upperHalfPlaneSet := by
        simp only [upperHalfPlaneSet, mem_ofPred_eq, z, add_im, neg_im, mul_re, mul_im,
          ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero]
        have hbd : r * |a.re| ≤ (-c.im) / 2 :=
          (mul_le_mul (min_le_left _ _) ((abs_re_le_norm a).trans (lt_add_one ‖a‖).le)
            (abs_nonneg _) (div_nonneg hnc.le (by positivity))).trans_eq
            (by have hpos : ‖a‖ + 1 ≠ 0 := (by positivity); field_simp [hpos])
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le a.re) hr.le]
      have hpos : 0 < (a / (z + c) + b).im := hmaps z hz
      rw [show a / (z + c) = -((r⁻¹ : ℝ) : ℂ) * I by
        rw [show z + c = (r : ℂ) * I * a by simp [z]]; push_cast
        field_simp [ha, ofReal_ne_zero.mpr hr.ne', I_ne_zero]; rw [I_sq]; ring] at hpos
      simp only [add_im, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_one, neg_zero, zero_mul, add_zero] at hpos
      linarith [le_abs_self b.im, (le_inv_comm₀ (by positivity) hr).mpr (min_le_right _ _)]
    have hb : 0 ≤ b.im := by
      by_contra hlt; push Not at hlt
      have hnb : 0 < -b.im := neg_pos.mpr hlt
      let t : ℝ := 2 * (‖a‖ + 1) / (-b.im)
      have ht : 0 < t := div_pos (by positivity) hnb
      let z : ℂ := (t : ℂ) * I
      have hpos : 0 < (a / (z + c) + b).im := hmaps z (by simpa [upperHalfPlaneSet, z] using ht)
      have hzc_norm : t ≤ ‖z + c‖ :=
        (show t ≤ (z + c).im by
          simp only [z, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one,
            zero_mul, add_zero]; linarith).trans ((le_abs_self _).trans (abs_im_le_norm _))
      have hdiv_lt : (a / (z + c)).im < (-b.im) / 2 :=
        (((le_abs_self _).trans (abs_im_le_norm _)).trans
          ((norm_div a (z + c)).le.trans
            (div_le_div_of_nonneg_left (norm_nonneg a) ht hzc_norm))).trans_lt
          ((div_lt_div_of_pos_right (lt_add_one ‖a‖) ht).trans_eq
            (by dsimp only [t]; have h1 : ‖a‖ + 1 ≠ 0 := (by positivity); field_simp [h1, hnb.ne']))
      rw [add_im] at hpos; linarith
    refine ⟨hb, hc, ?_⟩
    rcases hc.eq_or_lt with hc0 | hcpos
    · rw [← hc0, mul_zero]
      have hcone : ∀ x : ℝ, ∀ y : ℝ, 0 < y → 0 ≤ a.im * x - a.re * y := fun x y hy ↦ by
        by_contra hneg; push Not at hneg
        let ζ₀ : ℂ := (x : ℂ) + (y : ℂ) * I
        have hζ₀ : 0 < ζ₀.im := by simpa [ζ₀] using hy
        have hζ₀_ne : ζ₀ ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.im h0; rw [zero_im] at this; linarith
        have haζ_neg : (a / ζ₀).im < 0 := by
          rw [div_im, ← sub_div,
            show a.im * ζ₀.re - a.re * ζ₀.im = a.im * x - a.re * y by simp [ζ₀]]
          exact div_neg_of_neg_of_pos hneg (normSq_pos.mpr hζ₀_ne)
        let r : ℝ := -(a / ζ₀).im / (b.im + 1)
        have hr : 0 < r := div_pos (neg_pos.mpr haζ_neg) (by linarith)
        let z : ℂ := -c + (r : ℂ) * ζ₀
        have hpos : 0 < (a / (z + c) + b).im := hmaps z (by
          simp only [upperHalfPlaneSet, mem_ofPred_eq, z, add_im, neg_im, ← hc0, neg_zero,
            zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
          exact mul_pos hr hζ₀)
        rw [show a / (z + c) = ((r⁻¹ : ℝ) : ℂ) * (a / ζ₀) by
          rw [show z + c = (r : ℂ) * ζ₀ by simp [z]]; push_cast
          field_simp [ofReal_ne_zero.mpr hr.ne', hζ₀_ne]] at hpos
        have hrinv : r⁻¹ * (a / ζ₀).im = -(b.im + 1) := by
          dsimp only [r]; rw [inv_div, div_neg, neg_mul, div_mul_cancel₀ _ haζ_neg.ne]
        rw [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hrinv] at hpos; linarith
      have haim : a.im = 0 := by
        by_contra haim
        have := hcone ((a.re - 1) / a.im) 1 one_pos
        rw [mul_div_cancel₀ _ haim] at this; linarith
      have hare : a.re ≤ 0 := by linarith [hcone 0 1 one_pos]
      have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (by simpa using haim)
      have hna : ‖a‖ = -a.re := by
        simpa [← ha_eq, Real.norm_eq_abs, abs_of_nonpos hare] using Complex.norm_real a.re
      linarith
    · by_contra hgt; push Not at hgt
      have h2c : 0 < 2 * c.im := by positivity
      let R : ℝ := ‖a‖ / (2 * c.im)
      have hR : 0 < R := div_pos (norm_pos_iff.mpr ha) h2c
      let L : ℝ := (2 * b.im * c.im - a.re) / (2 * c.im)
      have hLR : L < R := by dsimp only [L, R]; rw [div_lt_div_iff_of_pos_right h2c]; linarith
      let r : ℝ := max (R / 2) ((L + R) / 2)
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
      let c₀ : ℂ := -I * a / (2 * (c.im : ℂ))
      let w : ℂ := c₀ - (r : ℂ) * I
      have hw_ball : w ∈ ball c₀ R := by
        rw [mem_ball, dist_eq_norm, show w - c₀ = -(r : ℂ) * I by simp [w], norm_mul, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_I, mul_one]
        exact max_lt (half_lt_self hR) (by linarith)
      rw [← image_div_add_upperHalfPlaneSet ha hcpos] at hw_ball
      obtain ⟨z, hz, hzw⟩ := hw_ball
      have hpos : 0 < (w + b).im := hzw ▸ hmaps z hz
      have hrL : L < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hsum : (w + b).im = L - r := by
        rw [add_im, show w.im = c₀.im - r by simp [w], im_neg_I_mul_div_two_mul a c.im]
        dsimp only [L]; field_simp [h2c.ne']; ring
      linarith
  · have hzc_ne : ∀ z ∈ upperHalfPlaneSet, z + c ≠ 0 := fun z hz h0 ↦ by
      have hzim : 0 < z.im := hz
      have := congrArg Complex.im h0; simp only [add_im, zero_im] at this; linarith
    refine ⟨((differentiableOn_const a).div
      (differentiableOn_id.add (differentiableOn_const c)) hzc_ne).add_const b, fun z hz ↦ ?_⟩
    have hzim : 0 < z.im := hz
    rcases hc.eq_or_lt with hc0 | hcpos
    · rw [← hc0, mul_zero] at habc
      have heq0 : ‖a‖ = -a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
      have haim0 : a.im = 0 := by
        have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]; ring
        nlinarith [sq_nonneg a.im, show ‖a‖ ^ 2 = a.re ^ 2 by rw [heq0]; ring]
      have hare_neg : a.re < 0 := by linarith [norm_pos_iff.mpr ha]
      rw [add_im, div_im, haim0, zero_mul, zero_div, zero_sub, add_im, ← hc0, add_zero,
        ← neg_div]
      linarith [div_pos (by nlinarith : 0 < -(a.re * z.im)) (normSq_pos.mpr (hzc_ne z hz))]
    · have h2c : 0 < 2 * c.im := by positivity
      let c₀ : ℂ := -I * a / (2 * (c.im : ℂ))
      have hw_mem : a / (z + c) ∈ ball c₀ (‖a‖ / (2 * c.im)) := by
        dsimp only [c₀]; rw [← image_div_add_upperHalfPlaneSet ha hcpos]; exact ⟨z, hz, rfl⟩
      rw [mem_ball, dist_eq_norm] at hw_mem
      have hdiff_im : (-a.re / (2 * c.im)) - (a / (z + c)).im < ‖a‖ / (2 * c.im) := by
        have hle : (c₀ - a / (z + c)).im ≤ ‖a / (z + c) - c₀‖ := by
          rw [norm_sub_rev]; exact (le_abs_self _).trans (abs_im_le_norm _)
        rw [sub_im, im_neg_I_mul_div_two_mul a c.im] at hle; exact hle.trans_lt hw_mem
      have hlower : -(‖a‖ + a.re) / (2 * c.im) < (a / (z + c)).im := by
        have : -a.re / (2 * c.im) - ‖a‖ / (2 * c.im) = -(‖a‖ + a.re) / (2 * c.im) := by ring
        linarith
      have hrew : -(‖a‖ + a.re) / (2 * c.im) + b.im =
          (2 * b.im * c.im - (‖a‖ + a.re)) / (2 * c.im) := by field_simp [h2c.ne']; ring
      rw [add_im]; linarith [div_nonneg (by linarith : 0 ≤ 2 * b.im * c.im - (‖a‖ + a.re)) h2c.le]

/-- For real $a, b, c \in \mathbb{R}$ with $a < 0$, the representing measure of
$z \mapsto \frac{a}{z + c} + b$ is $\frac{-a}{1 + c^2}\,\delta_{-c}$. -/
theorem representingMeasure_div_add_const_of_real {a b c : ℝ} (ha : a < 0) :
    representingMeasure (fun z : ℂ ↦ (a : ℂ) / (z + c) + b) =
      ENNReal.ofReal ((-a) / (1 + c ^ 2)) • Measure.dirac ((-c : ℝ) : OnePoint ℝ) := by
  let ν : Measure (OnePoint ℝ) :=
    ENNReal.ofReal ((-a) / (1 + c ^ 2)) • Measure.dirac ((-c : ℝ) : OnePoint ℝ)
  have : IsFiniteMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine eq_representingMeasure_of_eq (α := b + a * c / (1 + c ^ 2)) fun z hz ↦ ?_
  have hzc : z + (c : ℂ) ≠ 0 := fun h0 ↦ by
    have hzim : 0 < z.im := hz
    have := congrArg Complex.im h0
    simp only [add_im, ofReal_im, add_zero, zero_im] at this; linarith
  have hc2 : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + c ^ 2 ≠ 0)
  rw [nevanlinnaIntegral_def, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (by positivity)), Complex.real_smul,
    atomicKernel_coe]
  push_cast; rw [show -(c : ℂ) - z = -(z + (c : ℂ)) by ring]
  field_simp [hzc, hc2]; ring

/-- Pick characterization of complex affine maps: $z \mapsto az + b$ has nonnegative imaginary
part throughout $\mathbb{C}_+$ iff $a \in [0, \infty)$ and $\mathrm{Im}\,b \ge 0$. -/
theorem im_mul_add_const_nonneg_iff {a b : ℂ} :
    (∀ z ∈ upperHalfPlaneSet, 0 ≤ (a * z + b).im) ↔
      a.im = 0 ∧ 0 ≤ a.re ∧ 0 ≤ b.im := by
  refine ⟨fun him ↦ ?_, fun ⟨haim, hare, hbim⟩ z hz ↦ ?_⟩
  · have hxy : ∀ x : ℝ, ∀ y : ℝ, 0 < y → 0 ≤ a.im * x + a.re * y + b.im := fun x y hy ↦ by
      have h0 := him ((x : ℂ) + (y : ℂ) * I) (by simpa [upperHalfPlaneSet] using hy)
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] at h0
      linarith
    have haim : a.im = 0 := by
      by_contra hne
      have := hxy ((-a.re - b.im - 1) / a.im) 1 one_pos
      rw [mul_div_cancel₀ _ hne] at this; linarith
    have hare : 0 ≤ a.re := by
      by_contra hlt; push Not at hlt
      have := hxy 0 ((|b.im| + 1) / (-a.re)) (div_pos (by positivity) (by linarith))
      rw [haim, zero_mul, zero_add] at this
      have hmul : a.re * ((|b.im| + 1) / -a.re) = -(|b.im| + 1) := by field_simp [hlt.ne]
      linarith [le_abs_self b.im]
    have hbim : 0 ≤ b.im := by
      rcases hare.eq_or_lt with hare0 | hare_pos
      · simpa [haim, ← hare0] using hxy 0 1 one_pos
      · by_contra hlt; push Not at hlt
        have := hxy 0 ((-b.im) / (2 * a.re)) (div_pos (by linarith) (by positivity))
        rw [haim, zero_mul, zero_add] at this
        have hmul : a.re * (-b.im / (2 * a.re)) = -b.im / 2 := by field_simp [hare_pos.ne']
        linarith
    exact ⟨haim, hare, hbim⟩
  · have hzim : 0 < z.im := hz
    rw [add_im, mul_im, haim, zero_mul, add_zero]; nlinarith

/-- For $a \neq 0$, an affine function $\varphi(z) = az + b$ is an endofunction of $\mathbb{C}_+$
iff $a \in (0, \infty)$ and $\mathrm{Im}\,b \ge 0$. -/
theorem isEndofunction_mul_add_const_iff {a b : ℂ} (ha : a ≠ 0) :
    IsEndofunction (fun z ↦ a * z + b) ↔ a.im = 0 ∧ 0 < a.re ∧ 0 ≤ b.im := by
  rw [isEndofunction_iff]
  refine ⟨fun ⟨_, hmaps⟩ ↦ ?_, fun ⟨haim, hare, hbim⟩ ↦ ?_⟩
  · obtain ⟨haim, hare, hbim⟩ := im_mul_add_const_nonneg_iff.mp fun z hz ↦ (hmaps z hz).le
    exact ⟨haim, lt_of_le_of_ne hare (fun hr0 ↦ ha (Complex.ext hr0.symm haim)), hbim⟩
  · refine ⟨(differentiableOn_id.const_mul a).add_const b, fun z hz ↦ ?_⟩
    have hzim : 0 < z.im := hz; rw [add_im, mul_im, haim, zero_mul, add_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos hare hzim) hbim

/-- Representing measure of an affine Pick function $z \mapsto az + b$ ($a \ge 0$,
$\mathrm{Im}\,b \ge 0$). -/
theorem representingMeasure_mul_add_const {a : ℝ} (ha : 0 ≤ a) {b : ℂ} (hb : 0 ≤ b.im) :
    representingMeasure (fun z : ℂ ↦ (a : ℂ) * z + b) =
      mkOnePointMeasure a.toNNReal
        (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (b.im / (Real.pi * (1 + x ^ 2)))) := by
  let ρ : Measure ℝ :=
    volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (b.im / (Real.pi * (1 + x ^ 2)))
  have hw_int : Integrable (fun x : ℝ ↦ b.im / (Real.pi * (1 + x ^ 2))) volume :=
    (show (fun x : ℝ ↦ b.im / (Real.pi * (1 + x ^ 2))) =
      fun x : ℝ ↦ (b.im / Real.pi) * (1 + x ^ 2)⁻¹ by
        ext x; rw [div_eq_mul_inv, mul_inv_rev]; ring) ▸
      integrable_inv_one_add_sq.const_mul (b.im / Real.pi)
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hw_int.hasFiniteIntegral
  let ν : Measure (OnePoint ℝ) := mkOnePointMeasure a.toNNReal ρ
  refine eq_representingMeasure_of_eq (α := b.re) fun z hz ↦ ?_
  rw [nevanlinnaIntegral_eq_add_integral_realPartMeasure b.re ν (ne_of_gt hz),
    mkOnePointMeasure_real_infty, Real.coe_toNNReal a ha, realPartMeasure_mkOnePointMeasure]
  dsimp only [ρ]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x : ℝ ↦ (ENNReal.ofReal (b.im / (Real.pi * (1 + x ^ 2)))).toReal •
      ((1 + (x : ℂ) * z) / ((x : ℂ) - z))) =
      fun x : ℝ ↦ (b.im : ℂ) *
        ((1 + (x : ℂ) * z) / ((x : ℂ) - z) * ((Real.pi * (1 + x ^ 2))⁻¹ : ℝ)) by
      ext x; rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, div_eq_mul_inv]
      push_cast; ring,
    integral_const_mul, integral_nevanlinnaKernel_cauchy hz]
  linear_combination -(re_add_im b)

/-- Representing measure of a constant Pick function $z \mapsto b$ ($\mathrm{Im}\,b \ge 0$). -/
theorem representingMeasure_const {b : ℂ} (hb : 0 ≤ b.im) :
    representingMeasure (fun _ ↦ b) =
      (ENNReal.ofReal (b.im / Real.pi) •
        volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((1 + x ^ 2)⁻¹))).map
        ((↑) : ℝ → OnePoint ℝ) := by
  have h0 := representingMeasure_mul_add_const (le_refl (0 : ℝ)) hb
  simp only [ofReal_zero, zero_mul, zero_add, Real.toNNReal_zero, mkOnePointMeasure_def,
    ENNReal.coe_zero, zero_smul] at h0
  rw [h0, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]; congr 2; ext x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (div_nonneg hb Real.pi_pos.le)]
  congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ring

/-- Atom at $\infty$ of the representing measure of $z \mapsto az + b$ ($a \ge 0$,
$\mathrm{Im}\,b \ge 0$). -/
@[simp] theorem representingMeasure_mul_add_const_real_infty {a : ℝ} (ha : 0 ≤ a) {b : ℂ}
    (hb : 0 ≤ b.im) :
    (representingMeasure (fun z : ℂ ↦ (a : ℂ) * z + b)).real {∞} = a := by
  rw [representingMeasure_mul_add_const ha hb, mkOnePointMeasure_real_infty, Real.coe_toNNReal a ha]

/-- Finite-line restriction of the representing measure of $z \mapsto az + b$ ($a \ge 0$,
$\mathrm{Im}\,b \ge 0$). -/
@[simp] theorem realPartMeasure_representingMeasure_mul_add_const {a : ℝ} (ha : 0 ≤ a) {b : ℂ}
    (hb : 0 ≤ b.im) :
    realPartMeasure (representingMeasure (fun z : ℂ ↦ (a : ℂ) * z + b)) =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (b.im / (Real.pi * (1 + x ^ 2))) := by
  rw [representingMeasure_mul_add_const ha hb, realPartMeasure_mkOnePointMeasure]

end Papers.arxiv_2504_07617

end

end
