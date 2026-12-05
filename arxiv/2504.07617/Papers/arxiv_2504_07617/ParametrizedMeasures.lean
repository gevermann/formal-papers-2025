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

public import Papers.arxiv_2504_07617.ContactDegree
public import Papers.arxiv_2504_07617.MarkovOperator
public import Papers.arxiv_2504_07617.OperatorMonotonicity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Explicit Parametrized Representing Measures and Contact Example

This module formalizes under standard Lean axioms the three-case explicit decomposition of the
parametrized representing measures $\mu_{{}_s M}$ ($s \in \overline{\mathbb{R}}$) and Example 2.6
from Section 2 of the paper, together with joint non-vacuity checks on concrete non-degenerate
endofunctions and endomatrices.

## Main declarations

* `Papers.«arxiv-2504.07617».moebiusMeasure_leftTranslate_of_mem_glPlusReal`: Case 1 (autofunction
  case $M \in \mathrm{GL}_+(2, \mathbb{R})$), showing $\mu_{{}_s M}$ is an atomic measure at
  $M^{-1}.s$ with explicit weight $\frac{1 + s^2}{1 + (M^{-1}.s)^2}\frac{ad - bc}{(a - cs)^2}$.
* `Papers.«arxiv-2504.07617».moebiusMeasure_leftTranslate_of_contactDegree_lt_one`: Case 2
  (non-contact case $0 < \kappa(M) < 1$), showing $\mu_{{}_s M}(dx) =
  \frac{\mathrm{Im}\,\phi_{{}_s M}(x)}{\pi (1 + x^2)}\,dx$ on $\mathbb{R}$ with
  $\mu_{{}_s M}(\{\infty\}) = 0$.
* `Papers.«arxiv-2504.07617».moebiusMeasure_leftTranslate_contact_non_tangency`,
  `Papers.«arxiv-2504.07617».leftTranslate_contact_projective_and_formulas`,
  `Papers.«arxiv-2504.07617».moebiusMeasure_leftTranslate_contact_tangency`: Case 3 (contact case
  $\kappa(M) = 1$ with $M$ not an automatrix), giving pure Lebesgue density away from the
  contact point and $\mu_{{}_s M}(dx) = p\,\delta_t + \frac{\mathrm{Im}\,q}{\pi(1 + x^2)}\,dx$
  at the contact point $s = M.t$, together with the projective factorization and explicit
  formulas for $p$ and $q$.
* `Papers.«arxiv-2504.07617».example27Matrix`, `Papers.«arxiv-2504.07617».example27Endomatrix`,
  `Papers.«arxiv-2504.07617».image_moebiusMap_example27`,
  `Papers.«arxiv-2504.07617».leftTranslate_example27_of_ne`,
  `Papers.«arxiv-2504.07617».leftTranslate_example27_eq`,
  `Papers.«arxiv-2504.07617».example27_contactPoint_ne_s_counterexample`: Example 2.6 and
  counterexample to the misprinted contact point $s$ when $s \neq \sigma$.
* `Papers.«arxiv-2504.07617».joint_nonvacuity_main_theorems`: joint satisfiability check on
  non-degenerate domain objects.

## Source correspondence

* Section 2 (lines 916–1031): three-case explicit formulas for $\mu_{{}_s M}$ and Example 2.6.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate CStarAlgebra MatrixGroups MatrixOrder NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

private def mkGL2 {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) : GL (Fin 2) R :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]])
    (by rwa [Matrix.det_fin_two_of])

@[simp] private lemma mkGL2_val {R : Type*} [Field R] (a b c d : R) (h : a * d - b * c ≠ 0) :
    (mkGL2 a b c d h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![a, b], ![c, d]] := rfl

/-! ### Case 1: Automatrix case $M \in \mathrm{GL}_+(2, \mathbb{R})$ -/

/-- Case 1 (automatrix case): for $A \in \mathrm{GL}_+(2, \mathbb{R})$ and
$s \in \overline{\mathbb{R}}$, $\mu_{{}_s A}$ is a single atom at $A^{-1}.s$ with
weight `realMoebiusWeight A (A⁻¹ • s)`, which for $s \in \mathbb{R}$ and
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $a - cs \neq 0$ equals
$\frac{1 + s^2}{1 + (A^{-1}.s)^2} \frac{ad - bc}{(a - cs)^2}$. -/
theorem moebiusMeasure_leftTranslate_of_mem_glPlusReal {A : GL (Fin 2) ℝ} (hA : A ∈ GLPlusReal)
    (s : OnePoint ℝ) :
    let M : EndomatrixSubmonoid :=
      ⟨glRealToComplex A, mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr hA)⟩
    moebiusMeasure (leftTranslateEndomatrix M s) =
      ENNReal.ofReal (realMoebiusWeight A (A⁻¹ • s)) • Measure.dirac (A⁻¹ • s) ∧
      ∀ (x : ℝ), s = (x : OnePoint ℝ) → A 0 0 - A 1 0 * x ≠ 0 →
        realMoebiusWeight A (A⁻¹ • s) =
          ((1 + x ^ 2) / (1 + ((A 1 1 * x - A 0 1) / (A 0 0 - A 1 0 * x)) ^ 2)) *
            ((A 0 0 * A 1 1 - A 0 1 * A 1 0) / (A 0 0 - A 1 0 * x) ^ 2) := by
  intro M
  refine ⟨?_, fun x hs hx ↦ ?_⟩
  · have heq_meas : moebiusMeasure (leftTranslateEndomatrix M s) =
        realMoebiusTransformedMeasure A (Measure.dirac s) := by
      have h1 : moebiusMeasure (leftTranslateEndomatrix M s) =
          representingMeasure (atomicKernel s ∘ moebiusMap (glRealToComplex A)) := by
        rw [moebiusMeasure_def]
        refine eq_representingMeasure_of_eq (α := (moebiusMap (leftTranslateEndomatrix M s).1 I).re)
          fun z hz ↦ ?_
        have hsM : IsEndomatrix (leftTranslateEndomatrix M s).1 :=
          mem_endomatrixSubmonoid_iff.mp (leftTranslateEndomatrix M s).2
        have hcomp_endo : IsEndofunction (atomicKernel s ∘ moebiusMap (glRealToComplex A)) := by
          rw [isEndofunction_def]
          have hs_e := (isEndofunction_def _).mp (isEndofunction_atomicKernel s)
          have hA_e := (isEndofunction_def _).mp
            (isEndomatrix_glRealToComplex_iff.mpr hA).isEndofunction_moebiusMap
          exact ⟨hs_e.1.comp hA_e.1 hA_e.2, fun z hz ↦ hs_e.2 (hA_e.2 hz)⟩
        have hspec2 := representingMeasure_spec
          (isEndofunction_def _ |>.mp hcomp_endo).1
          (fun u hu ↦ (isEndofunction_iff.mp hcomp_endo).2 u hu |>.le) hz
        have hI_eq : (moebiusMap (leftTranslateEndomatrix M s).1 I).re =
            ((atomicKernel s ∘ moebiusMap (glRealToComplex A)) I).re := by
          change (moebiusMap (leftTranslateEndomatrix M s).1 I).re =
            (atomicKernel s (moebiusMap M.1 I)).re
          rw [moebiusMap_leftTranslateEndomatrix M s (by change 0 < I.im; simp)]
        rw [moebiusMap_leftTranslateEndomatrix M s hz, hI_eq]
        exact hspec2
      rw [h1, representingMeasure_comp_glPlusReal (isEndofunction_atomicKernel s) hA,
        representingMeasure_atomicKernel]
    rw [heq_meas, realMoebiusTransformedMeasure_def]
    ext E hE
    have hmeas_w := (continuous_realMoebiusWeight A).measurable.ennreal_ofReal
    have hmeas_g := (realMoebiusHomeomorph A⁻¹).continuous.measurable
    rw [withDensity_apply _ hE, smul_apply, smul_eq_mul, ← lintegral_indicator hE,
      lintegral_map (hmeas_w.indicator hE) hmeas_g,
      lintegral_dirac'
        (f := fun a ↦ E.indicator (fun x ↦ ENNReal.ofReal (realMoebiusWeight A x))
          ((realMoebiusHomeomorph A⁻¹) a))
        s ((hmeas_w.indicator hE).comp hmeas_g),
      realMoebiusHomeomorph_apply, Measure.dirac_apply' _ hE]
    by_cases hmem : A⁻¹ • s ∈ E <;> simp [hmem]
  · subst hs
    simpa only [Matrix.det_fin_two] using realMoebiusWeight_inv_smul_coe_of_ne_zero A hx

/-! ### Case 2: Non-contact case $0 < \kappa(M) < 1$ -/

/-- Case 2 (non-contact case): if $M \in \mathrm{GL}_+(2, \mathbb{C})$ is not an automatrix and
$0 < \kappa(M) < 1$, then for every $s \in \overline{\mathbb{R}}$, $\phi_{{}_s M}(\mathbb{C}_+)$
is bounded and $\mu_{{}_s M}$ is supported on $\mathbb{R}$ with Lebesgue density
$x \mapsto \mathrm{Im}\,\phi_{{}_s M}(x) / (\pi (1 + x^2))$ and $\mu_{{}_s M}(\{\infty\}) = 0$. -/
theorem moebiusMeasure_leftTranslate_of_contactDegree_lt_one {M : EndomatrixSubmonoid}
    (hnotAuto : ¬ IsAutomatrix M.1) (hk : contactDegree M.1 < 1) (s : OnePoint ℝ) :
    Bornology.IsBounded (moebiusMap (leftTranslateEndomatrix M s).1 '' upperHalfPlaneSet) ∧
      (moebiusMeasure (leftTranslateEndomatrix M s)) {∞} = 0 ∧
      moebiusMeasure (leftTranslateEndomatrix M s) =
        Measure.map ((↑) : ℝ → OnePoint ℝ)
          (volume.withDensity fun x : ℝ ↦
            ENNReal.ofReal ((moebiusMap (leftTranslateEndomatrix M s).1 (x : ℂ)).im /
              (Real.pi * (1 + x ^ 2)))) := by
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  have hdisj : Disjoint (boundaryCircline M.1) (Set.range coeOnePointReal) :=
    (contactDegree_lt_one_iff_disjoint hM hnotAuto).mp
      ⟨(contactDegree_pos_and_le_one hM hnotAuto).1, hk⟩
  have hbdd_M : Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet) := by
    rw [isBounded_image_moebiusMap_iff_forall_ne_infty]
    intro t ht
    have hmem : (∞ : OnePoint ℂ) ∈ boundaryCircline M.1 := by
      rw [boundaryCircline_def]; exact ⟨coeOnePointReal t, ⟨t, rfl⟩, ht⟩
    have hinf_range : (∞ : OnePoint ℂ) ∈ Set.range coeOnePointReal :=
      ⟨∞, coeOnePointReal_infty⟩
    exact Set.disjoint_left.mp hdisj hmem hinf_range
  have hbdd_s : Bornology.IsBounded
      (moebiusMap (leftTranslateEndomatrix M s).1 '' upperHalfPlaneSet) := by
    induction s using OnePoint.rec with
    | infty => simpa using hbdd_M
    | coe x =>
      rw [isBounded_image_moebiusMap_iff_forall_ne_infty]
      intro t ht
      have hmem_bc : M.1 • coeOnePointReal t ∈ boundaryCircline M.1 := by
        rw [boundaryCircline_def]; exact ⟨coeOnePointReal t, ⟨t, rfl⟩, rfl⟩
      have hnot_real : M.1 • coeOnePointReal t ∉ Set.range coeOnePointReal :=
        Set.disjoint_left.mp hdisj hmem_bc
      rw [leftTranslateEndomatrix_coe, Submonoid.coe_mul, mul_smul] at ht
      let A := glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x))
      have hA_x : A • coeOnePointReal (x : OnePoint ℝ) = ∞ := by
        rw [coeOnePointReal_coe, OnePoint.smul_some_eq_infty_iff]
        have hpos : 0 < 1 + x ^ 2 := by positivity
        simp only [A, glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
          coe_atomicSLMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]
        push_cast; field_simp [Real.sqrt_ne_zero'.mpr hpos]; ring
      have heq_x : M.1 • coeOnePointReal t = coeOnePointReal (x : OnePoint ℝ) := by
        have := congrArg (A⁻¹ • ·) ht
        rw [inv_smul_smul, ← hA_x, inv_smul_smul] at this
        exact this
      exact hnot_real ⟨(x : OnePoint ℝ), heq_x.symm⟩
  have hwd := moebiusMeasure_eq_withDensity_of_isBounded hbdd_s
  refine ⟨hbdd_s, ?_, hwd⟩
  rw [hwd, Measure.map_apply OnePoint.continuous_coe.measurable (measurableSet_singleton ∞)]
  have hempty : ((↑) : ℝ → OnePoint ℝ) ⁻¹' {∞} = ∅ := by ext x; simp
  rw [hempty]; simp

/-! ### Case 3: Contact case $\kappa(M) = 1$ ($M$ not an automatrix) -/

/-- Case 3a (contact case away from the tangency point): when $M \in \mathrm{GL}_+(2, \mathbb{C})$
is not an automatrix with $\kappa(M) = 1$, for every $s \in \overline{\mathbb{R}}$ with
$\mathrm{coeOnePointReal}\,s \notin M.\overline{\mathbb{R}}$, ${}_s M(\mathbb{C}_+)$ is bounded and
$\mu_{{}_s M}$ is purely absolutely continuous with density
$\mathrm{Im}\,\phi_{{}_s M}(x) / (\pi (1 + x^2))$. -/
theorem moebiusMeasure_leftTranslate_contact_non_tangency {M : EndomatrixSubmonoid}
    (s : OnePoint ℝ) (hs : coeOnePointReal s ∉ boundaryCircline M.1) :
    Bornology.IsBounded (moebiusMap (leftTranslateEndomatrix M s).1 '' upperHalfPlaneSet) ∧
      (moebiusMeasure (leftTranslateEndomatrix M s)) {∞} = 0 ∧
      moebiusMeasure (leftTranslateEndomatrix M s) =
        Measure.map ((↑) : ℝ → OnePoint ℝ)
          (volume.withDensity fun x : ℝ ↦
            ENNReal.ofReal ((moebiusMap (leftTranslateEndomatrix M s).1 (x : ℂ)).im /
              (Real.pi * (1 + x ^ 2)))) := by
  have hbdd_s : Bornology.IsBounded
      (moebiusMap (leftTranslateEndomatrix M s).1 '' upperHalfPlaneSet) := by
    rw [isBounded_image_moebiusMap_iff_forall_ne_infty]
    intro t ht
    induction s using OnePoint.rec with
    | infty =>
      rw [leftTranslateEndomatrix_infty] at ht
      apply hs
      rw [boundaryCircline_def]
      exact ⟨coeOnePointReal t, ⟨t, rfl⟩, ht.trans coeOnePointReal_infty.symm⟩
    | coe x =>
      rw [leftTranslateEndomatrix_coe, Submonoid.coe_mul, mul_smul] at ht
      let A := glRealToComplex (Matrix.SpecialLinearGroup.toGL (atomicSLMatrix x))
      have hA_x : A • coeOnePointReal (x : OnePoint ℝ) = ∞ := by
        rw [coeOnePointReal_coe, OnePoint.smul_some_eq_infty_iff]
        have hpos : 0 < 1 + x ^ 2 := by positivity
        simp only [A, glRealToComplex_apply, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
          coe_atomicSLMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue]
        push_cast; field_simp [Real.sqrt_ne_zero'.mpr hpos]; ring
      have heq_x : M.1 • coeOnePointReal t = coeOnePointReal (x : OnePoint ℝ) := by
        have := congrArg (A⁻¹ • ·) ht
        rw [inv_smul_smul, ← hA_x, inv_smul_smul] at this
        exact this
      apply hs
      rw [boundaryCircline_def]
      exact ⟨coeOnePointReal t, ⟨t, rfl⟩, heq_x⟩
  have hwd := moebiusMeasure_eq_withDensity_of_isBounded hbdd_s
  refine ⟨hbdd_s, ?_, hwd⟩
  rw [hwd, Measure.map_apply OnePoint.continuous_coe.measurable (measurableSet_singleton ∞)]
  have hempty : ((↑) : ℝ → OnePoint ℝ) ⁻¹' {∞} = ∅ := by ext x; simp
  rw [hempty]; simp

/-- Projective matrix factorization and explicit parameter formulas in Case 3b:
when $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{GL}_+(2, \mathbb{C})$ maps a
finite real point $t \in \mathbb{R}$ to a finite real point $s \in \mathbb{R}$
($M.t = s$), we have $a - cs \neq 0$, $t = (ds - b)/(a - cs)$,
$(-a + cs)^2 + (-b + ds)^2 \neq 0$,
$$\begin{pmatrix} s & 1 \\ -1 & s \end{pmatrix} M \begin{pmatrix} t & -1 \\ 1 & t \end{pmatrix}
  = \frac{(-a + cs)^2 + (-b + ds)^2}{a - cs} \begin{pmatrix} p & q \\ 0 & 1 \end{pmatrix},$$
and $\phi_{{}_s M}(z) = p\,\phi_t(z) + q$ for all $z \in \mathbb{C}_+$, where
$$p = \frac{(ad - bc)(1 + s^2)}{(-a + cs)^2 + (-b + ds)^2}, \qquad
  q = \frac{(ac + bd)(s^2 - 1) + (c^2 + d^2 - a^2 - b^2) s}{(-a + cs)^2 + (-b + ds)^2}.$$ -/
theorem leftTranslate_contact_projective_and_formulas {M : EndomatrixSubmonoid} {s t : ℝ}
    (hMt : M.1 • coeOnePointReal (t : OnePoint ℝ) = coeOnePointReal (s : OnePoint ℝ)) :
    let a := M.1 0 0
    let b := M.1 0 1
    let c := M.1 1 0
    let d := M.1 1 1
    let den := (-a + c * (s : ℂ)) ^ 2 + (-b + d * (s : ℂ)) ^ 2
    let p := (a * d - b * c) * (1 + (s : ℂ) ^ 2) / den
    let q := ((a * c + b * d) * ((s : ℂ) ^ 2 - 1) +
      (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) * (s : ℂ)) / den
    a - c * (s : ℂ) ≠ 0 ∧
      (t : ℂ) = (d * (s : ℂ) - b) / (a - c * (s : ℂ)) ∧
      den ≠ 0 ∧
      Matrix.of ![![(s : ℂ), 1], ![-1, (s : ℂ)]] *
        (M.1 : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.of ![![(t : ℂ), -1], ![1, (t : ℂ)]] =
        (den / (a - c * (s : ℂ))) • Matrix.of ![![p, q], ![0, 1]] ∧
      ∀ z ∈ upperHalfPlaneSet,
        moebiusMap (leftTranslateEndomatrix M (s : OnePoint ℝ)).1 z =
          p * atomicKernel (t : OnePoint ℝ) z + q := by
  intro a b c d den p q
  have hden_t : c * (t : ℂ) + d ≠ 0 := by
    intro h0
    have hinf : M.1 • coeOnePointReal (t : OnePoint ℝ) = ∞ := by
      rw [coeOnePointReal_coe, OnePoint.smul_some_eq_infty_iff]; exact h0
    exact OnePoint.infty_ne_coe _ (hinf.symm.trans (hMt.trans (coeOnePointReal_coe s)))
  have hst_eq : (a * (t : ℂ) + b) / (c * (t : ℂ) + d) = (s : ℂ) := by
    have h1 := hMt
    rw [coeOnePointReal_coe, coeOnePointReal_coe, smul_coe_eq_moebiusMap hden_t,
      OnePoint.coe_eq_coe, moebiusMap_def] at h1
    exact h1
  have hlin : (a - c * (s : ℂ)) * (t : ℂ) = d * (s : ℂ) - b := by
    rw [div_eq_iff hden_t] at hst_eq; linear_combination hst_eq
  have hadbc : a * d - b * c ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact M.1.det_ne_zero
  have hacs : a - c * (s : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hlin
    have hb_eq : b = d * (s : ℂ) := by linear_combination -hlin.symm
    have ha_eq : a = c * (s : ℂ) := by linear_combination h0
    apply hadbc; rw [ha_eq, hb_eq]; ring
  have ht_eq : (t : ℂ) = (d * (s : ℂ) - b) / (a - c * (s : ℂ)) :=
    (eq_div_iff hacs).mpr (by linear_combination hlin)
  have hden_ne : den ≠ 0 := by
    intro hden0
    have h1t2 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
    have hrel : den = (a - c * (s : ℂ)) ^ 2 * (1 + (t : ℂ) ^ 2) := by
      rw [ht_eq]; field_simp [hacs]; ring
    rw [hden0] at hrel
    exact mul_ne_zero (pow_ne_zero 2 hacs) h1t2 hrel.symm
  have hmat : Matrix.of ![![(s : ℂ), 1], ![-1, (s : ℂ)]] *
      (M.1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.of ![![(t : ℂ), -1], ![1, (t : ℂ)]] =
      (den / (a - c * (s : ℂ))) • Matrix.of ![![p, q], ![0, 1]] := by
    let D2 : ℂ := a - c * (s : ℂ)
    have hD2 : D2 ≠ 0 := hacs
    have htD2 : (t : ℂ) * D2 = d * (s : ℂ) - b := by rw [ht_eq]; exact div_mul_cancel₀ _ hD2
    have hpden : p * den = (a * d - b * c) * (1 + (s : ℂ) ^ 2) := div_mul_cancel₀ _ hden_ne
    have hqden : q * den =
        (a * c + b * d) * ((s : ℂ) ^ 2 - 1) + (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) * (s : ℂ) :=
      div_mul_cancel₀ _ hden_ne
    have hdenD2 : (den / D2) * D2 = den := div_mul_cancel₀ _ hD2
    ext i j
    apply mul_right_cancel₀ (mul_ne_zero hD2 hden_ne)
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · calc
        (((s : ℂ) * M.1 0 0 + 1 * M.1 1 0) * (t : ℂ) +
            ((s : ℂ) * M.1 0 1 + 1 * M.1 1 1) * 1) * (D2 * den)
          = (((s : ℂ) * a + c) * ((t : ℂ) * D2) + ((s : ℂ) * b + d) * D2) * den := by
            dsimp only [a, b, c, d]; ring
        _ = (((s : ℂ) * a + c) * (d * (s : ℂ) - b) + ((s : ℂ) * b + d) * D2) * den := by
            rw [htD2]
        _ = ((a * d - b * c) * (1 + (s : ℂ) ^ 2)) * den := by
            dsimp only [D2, a, b, c, d]; ring
        _ = (p * den) * den := by rw [← hpden]
        _ = (den / D2 * p) * (D2 * den) := by
            calc (p * den) * den = p * den * ((den / D2) * D2) := by rw [hdenD2]
              _ = (den / D2 * p) * (D2 * den) := by ring
    · calc
        (((s : ℂ) * M.1 0 0 + 1 * M.1 1 0) * (-1) +
            ((s : ℂ) * M.1 0 1 + 1 * M.1 1 1) * (t : ℂ)) * (D2 * den)
          = (((s : ℂ) * b + d) * ((t : ℂ) * D2) - ((s : ℂ) * a + c) * D2) * den := by
            dsimp only [a, b, c, d]; ring
        _ = (((s : ℂ) * b + d) * (d * (s : ℂ) - b) - ((s : ℂ) * a + c) * D2) * den := by
            rw [htD2]
        _ = (((a * c + b * d) * ((s : ℂ) ^ 2 - 1) +
              (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) * (s : ℂ))) * den := by
            dsimp only [D2, a, b, c, d]; ring
        _ = (q * den) * den := by rw [← hqden]
        _ = (den / D2 * q) * (D2 * den) := by
            calc (q * den) * den = q * den * ((den / D2) * D2) := by rw [hdenD2]
              _ = (den / D2 * q) * (D2 * den) := by ring
    · calc
        (((-1) * M.1 0 0 + (s : ℂ) * M.1 1 0) * (t : ℂ) +
            ((-1) * M.1 0 1 + (s : ℂ) * M.1 1 1) * 1) * (D2 * den)
          = ((c * (s : ℂ) - a) * ((t : ℂ) * D2) + (d * (s : ℂ) - b) * D2) * den := by
            dsimp only [a, b, c, d]; ring
        _ = ((c * (s : ℂ) - a) * (d * (s : ℂ) - b) + (d * (s : ℂ) - b) * D2) * den := by
            rw [htD2]
        _ = (den / D2 * 0) * (D2 * den) := by
            dsimp only [D2, a, b, c, d]; ring
    · calc
        (((-1) * M.1 0 0 + (s : ℂ) * M.1 1 0) * (-1) +
            ((-1) * M.1 0 1 + (s : ℂ) * M.1 1 1) * (t : ℂ)) * (D2 * den)
          = ((d * (s : ℂ) - b) * ((t : ℂ) * D2) + (a - c * (s : ℂ)) * D2) * den := by
            dsimp only [a, b, c, d]; ring
        _ = ((d * (s : ℂ) - b) * (d * (s : ℂ) - b) + (a - c * (s : ℂ)) * D2) * den := by
            rw [htD2]
        _ = den * den := by
            dsimp only [den, D2, a, b, c, d]; ring
        _ = ((den / D2) * D2) * den := by rw [hdenD2]
        _ = (den / D2 * 1) * (D2 * den) := by ring
  refine ⟨hacs, ht_eq, hden_ne, hmat, fun z hz ↦ ?_⟩
  rw [moebiusMap_leftTranslateEndomatrix M (s : OnePoint ℝ) hz, atomicKernel_coe,
    atomicKernel_coe, moebiusMap_def]
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  have hden_z : c * z + d ≠ 0 := (isEndomatrix_iff.mp hM z hz).1
  have htz : (t : ℂ) - z ≠ 0 := fun h0 ↦ by
    have hzim : 0 < z.im := hz
    have := congrArg Complex.im h0; simp at this; linarith
  have hsz : (s : ℂ) - (a * z + b) / (c * z + d) ≠ 0 := fun h0 ↦ by
    have hzim : moebiusMap M.1 z ∈ upperHalfPlaneSet := (isEndomatrix_iff.mp hM z hz).2
    rw [moebiusMap_def] at hzim
    have hzim' : 0 < ((a * z + b) / (c * z + d)).im := hzim
    have := congrArg Complex.im h0; simp at this; linarith
  let w : ℂ := (a * z + b) / (c * z + d)
  let t' : ℂ := (d * (s : ℂ) - b) / (a - c * (s : ℂ))
  have hsw : (s : ℂ) - w ≠ 0 := hsz
  have htz' : t' - z ≠ 0 := by rwa [ht_eq] at htz
  change (1 + (s : ℂ) * w) / ((s : ℂ) - w) =
    p * ((1 + (t : ℂ) * z) / ((t : ℂ) - z)) + q
  rw [ht_eq]
  change (1 + (s : ℂ) * w) / ((s : ℂ) - w) = p * ((1 + t' * z) / (t' - z)) + q
  rw [div_eq_iff hsw]
  have h1 : (p * ((1 + t' * z) / (t' - z)) + q) * ((s : ℂ) - w) =
      (p * (1 + t' * z) + q * (t' - z)) * ((s : ℂ) - w) / (t' - z) := by
    field_simp [htz']
  rw [h1, eq_div_iff htz']
  dsimp only [den] at hden_ne
  let D1 : ℂ := c * z + d
  let D2 : ℂ := a - c * (s : ℂ)
  have hD1 : D1 ≠ 0 := hden_z
  have hD2 : D2 ≠ 0 := hacs
  have hwD1 : w * D1 = a * z + b := div_mul_cancel₀ _ hD1
  have htD2 : t' * D2 = d * (s : ℂ) - b := div_mul_cancel₀ _ hD2
  have hpden : p * den = (a * d - b * c) * (1 + (s : ℂ) ^ 2) := div_mul_cancel₀ _ hden_ne
  have hqden : q * den =
      (a * c + b * d) * ((s : ℂ) ^ 2 - 1) + (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) * (s : ℂ) :=
    div_mul_cancel₀ _ hden_ne
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hD1 hD2) hden_ne)
  calc
    ((1 + (s : ℂ) * w) * (t' - z)) * (D1 * D2 * den)
      = ((D1 + (s : ℂ) * (w * D1)) * (t' * D2 - z * D2)) * den := by ring
    _ = ((D1 + (s : ℂ) * (a * z + b)) * ((d * (s : ℂ) - b) - z * D2)) * den := by
      rw [hwD1, htD2]
    _ = (((a * d - b * c) * (1 + (s : ℂ) ^ 2)) * (D2 + (d * (s : ℂ) - b) * z) +
          ((a * c + b * d) * ((s : ℂ) ^ 2 - 1) + (c ^ 2 + d ^ 2 - a ^ 2 - b ^ 2) * (s : ℂ)) *
            ((d * (s : ℂ) - b) - z * D2)) *
          ((s : ℂ) * D1 - (a * z + b)) := by
      dsimp only [D1, D2, den, a, b, c, d]; ring
    _ = ((p * den) * (D2 + (t' * D2) * z) + (q * den) * (t' * D2 - z * D2)) *
          ((s : ℂ) * D1 - w * D1) := by
      rw [← hpden, ← hqden, ← htD2, ← hwD1]
    _ = ((p * (1 + t' * z) + q * (t' - z)) * ((s : ℂ) - w)) * (D1 * D2 * den) := by ring

/-- Case 3b (representing measure at the tangency point): whenever $\phi_{{}_s M}(z) = p\,\phi_t(z)
+ q$ on $\mathbb{C}_+$ with $p > 0$ and $\mathrm{Im}\,q \ge 0$, the representing measure
$\mu_{{}_s M}$ decomposes into an atom of mass $p$ at $t$ plus the Lebesgue-continuous part
$\frac{\mathrm{Im}\,q}{\pi(1 + x^2)}\,dx$ on $\mathbb{R}$. -/
theorem moebiusMeasure_leftTranslate_contact_tangency {M : EndomatrixSubmonoid}
    {s t : OnePoint ℝ} {p : ℝ} {q : ℂ} (hp : 0 < p) (hq : 0 ≤ q.im)
    (hdecomp : ∀ z ∈ upperHalfPlaneSet,
      moebiusMap (leftTranslateEndomatrix M s).1 z = (p : ℂ) * atomicKernel t z + q) :
    moebiusMeasure (leftTranslateEndomatrix M s) =
      ENNReal.ofReal p • Measure.dirac t +
        Measure.map ((↑) : ℝ → OnePoint ℝ)
          (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (q.im / (Real.pi * (1 + x ^ 2)))) := by
  have hdens : (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (q.im / (Real.pi * (1 + x ^ 2)))) =
      ENNReal.ofReal (q.im / Real.pi) •
        volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)⁻¹ := by
    ext A hA
    rw [smul_apply, withDensity_apply _ hA, withDensity_apply _ hA, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1 with x
    rw [← ENNReal.ofReal_mul (div_nonneg hq Real.pi_pos.le)]
    congr 1; field_simp [Real.pi_ne_zero]
  rw [hdens, moebiusMeasure_def]
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac t) := by
    rw [isFiniteMeasure_iff]; simp
  have hfin2 : IsFiniteMeasure
      (Measure.map ((↑) : ℝ → OnePoint ℝ)
        (ENNReal.ofReal (q.im / Real.pi) •
          volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)⁻¹)) := by
    by_cases hq0 : q.im = 0
    · rw [isFiniteMeasure_iff]; simp [hq0]
    · rw [← representingMeasure_const hq]; infer_instance
  refine eq_representingMeasure_of_eq (α := p * (atomicKernel t I).re + q.re) fun z hz ↦ ?_
  have hint1 : Integrable (fun u : OnePoint ℝ ↦ atomicKernel u z)
      (ENNReal.ofReal p • Measure.dirac t) :=
    (continuous_atomicKernel_left (ne_of_gt hz)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun u : OnePoint ℝ ↦ atomicKernel u z)
      (Measure.map ((↑) : ℝ → OnePoint ℝ)
        (ENNReal.ofReal (q.im / Real.pi) •
          volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)⁻¹)) :=
    (continuous_atomicKernel_left (ne_of_gt hz)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hdecomp z hz, nevanlinnaIntegral_def, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_dirac, ← representingMeasure_const hq]
  have hconst := representingMeasure_spec (differentiableOn_const q) (fun _ _ ↦ hq) hz
  rw [nevanlinnaIntegral_def] at hconst
  have hker : ∫ u : OnePoint ℝ, atomicKernel u z ∂(representingMeasure (fun _ : ℂ ↦ q)) =
      q - (q.re : ℂ) := by
    conv_rhs => lhs; rw [hconst]
    ring
  rw [hker]; simp [ENNReal.toReal_ofReal hp.le, Complex.real_smul]; ring

/-! ### Example 2.6: Explicit contact family $M(\sigma)$ -/

/-- The $2 \times 2$ complex matrix $M(\sigma)$ from Example 2.6:
$M(\sigma) = \begin{pmatrix} \sigma & -1 \\ 1 & \sigma \end{pmatrix}
\begin{pmatrix} p & ir \\ 0 & 1 \end{pmatrix}
\begin{pmatrix} \tau & 1 \\ -1 & \tau \end{pmatrix}$. -/
@[expose] def example27Matrix (σ τ p r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(σ : ℂ), -1], ![1, (σ : ℂ)]] *
    Matrix.of ![![(p : ℂ), I * (r : ℂ)], ![0, 1]] *
    Matrix.of ![![(τ : ℂ), 1], ![-1, (τ : ℂ)]]

/-- Determinant of `example27Matrix σ τ p r` is $(1 + \sigma^2) p (1 + \tau^2)$. -/
theorem det_example27Matrix (σ τ p r : ℝ) :
    (example27Matrix σ τ p r).det =
      (((1 + σ ^ 2) * p * (1 + τ ^ 2) : ℝ) : ℂ) := by
  simp only [example27Matrix, Matrix.det_mul, Matrix.det_fin_two_of]
  push_cast; ring

/-- Invertible matrix in $\mathrm{GL}(2, \mathbb{C})$ for `example27Matrix` when $p > 0$. -/
@[expose] def example27GL (σ τ p r : ℝ) (hp : 0 < p) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (example27Matrix σ τ p r) (by
    rw [det_example27Matrix]
    have hpos : 0 < (1 + σ ^ 2) * p * (1 + τ ^ 2) := by positivity
    exact_mod_cast hpos.ne')

@[simp] theorem coe_example27GL (σ τ p r : ℝ) (hp : 0 < p) :
    (example27GL σ τ p r hp : Matrix (Fin 2) (Fin 2) ℂ) = example27Matrix σ τ p r := rfl

private lemma isEndomatrix_upperTriangularShift (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    IsEndomatrix (mkGL2 (p : ℂ) (I * (r : ℂ)) 0 1 (by
      simp only [mul_one, mul_zero, sub_zero]; exact_mod_cast hp.ne')) := by
  let g₂ : GL (Fin 2) ℂ := mkGL2 (p : ℂ) (I * (r : ℂ)) 0 1 (by
    simp only [mul_one, mul_zero, sub_zero]; exact_mod_cast hp.ne')
  rw [isEndomatrix_iff]
  intro z hz
  have hzim : 0 < z.im := hz
  have hden : g₂ 1 0 * z + g₂ 1 1 = 1 := by simp [g₂]
  refine ⟨by simp, ?_⟩
  change 0 < (moebiusMap g₂ z).im
  rw [moebiusMap_def, hden, div_one]
  simp only [g₂, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, one_mul]
  linarith [mul_pos hp hzim]

private lemma isEndomatrix_example27GL (σ τ p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    IsEndomatrix (example27GL σ τ p r hp) := by
  let g₁ : GL (Fin 2) ℝ := mkGL2 σ (-1) 1 σ (by nlinarith)
  have hg₁ : g₁ ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]; nlinarith
  let g₂ : GL (Fin 2) ℂ := mkGL2 (p : ℂ) (I * (r : ℂ)) 0 1 (by
    simp only [mul_one, mul_zero, sub_zero]; exact_mod_cast hp.ne')
  have hg₂ : IsEndomatrix g₂ := isEndomatrix_upperTriangularShift p r hp hr
  let g₃ : GL (Fin 2) ℝ := mkGL2 τ 1 (-1) τ (by nlinarith)
  have hg₃ : g₃ ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]; nlinarith
  have heq : example27GL σ τ p r hp = glRealToComplex g₁ * g₂ * glRealToComplex g₃ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example27GL, example27Matrix, g₁, g₂, g₃, glRealToComplex_apply, Matrix.mul_apply,
        Fin.sum_univ_two]
  rw [heq]
  have h12 : IsEndomatrix (glRealToComplex g₁ * g₂) :=
    mem_endomatrixSubmonoid_iff.mp
      (EndomatrixSubmonoid.mul_mem
        (mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr hg₁))
        (mem_endomatrixSubmonoid_iff.mpr hg₂))
  exact mem_endomatrixSubmonoid_iff.mp
    (EndomatrixSubmonoid.mul_mem (mem_endomatrixSubmonoid_iff.mpr h12)
      (mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr hg₃)))

/-- Bundled endomatrix $M(\sigma) \in \mathrm{GL}_+(2, \mathbb{C})$ for $p > 0, r > 0$. -/
def example27Endomatrix (σ τ p r : ℝ) (hp : 0 < p) (hr : 0 < r) : EndomatrixSubmonoid :=
  ⟨example27GL σ τ p r hp, mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_example27GL σ τ p r hp hr)⟩

private lemma boundaryCircline_example27GL (σ τ p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    let R : ℝ := (1 + σ ^ 2) / (2 * r)
    boundaryCircline (example27GL σ τ p r hp) =
      ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere ((σ : ℂ) + (R : ℂ) * I) R := by
  intro R
  let M : GL (Fin 2) ℂ := example27GL σ τ p r hp
  have hM10 : M 1 0 = ((p * τ - σ : ℝ) : ℂ) - (r : ℂ) * I := by
    simp only [M, coe_example27GL, example27Matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    push_cast; ring
  have hM11 : M 1 1 = ((p + σ * τ : ℝ) : ℂ) + (r * τ : ℝ) * I := by
    simp only [M, coe_example27GL, example27Matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    push_cast; ring
  have hM00 : M 0 0 = ((σ * p * τ + 1 : ℝ) : ℂ) - (σ * r : ℝ) * I := by
    simp only [M, coe_example27GL, example27Matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    push_cast; ring
  have hM01 : M 0 1 = ((σ * p - τ : ℝ) : ℂ) + (σ * r * τ : ℝ) * I := by
    simp only [M, coe_example27GL, example27Matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    push_cast; ring
  have him_eq : (M 1 1 * conj (M 1 0)).im = r * p * (1 + τ ^ 2) := by
    rw [hM11, hM10]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [add_im, add_re, mul_im, mul_re, sub_im, sub_re, neg_im, neg_re,
      ofReal_re, ofReal_im, I_re, I_im, zero_add, add_zero, sub_zero, zero_sub,
      mul_one, mul_zero, neg_zero]
    ring
  have him_pos : 0 < (M 1 1 * conj (M 1 0)).im := by
    rw [him_eq]; positivity
  rw [boundaryCircline_eq_sphere_of_im_pos him_pos]
  have hden_eq : 2 * (M 1 1 * conj (M 1 0)).im = 2 * r * p * (1 + τ ^ 2) := by
    rw [him_eq]; ring
  have hdet_norm : ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ = (1 + σ ^ 2) * p * (1 + τ ^ 2) := by
    rw [coe_example27GL, det_example27Matrix, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hr_eq : ‖(M : Matrix (Fin 2) (Fin 2) ℂ).det‖ / (2 * (M 1 1 * conj (M 1 0)).im) = R := by
    rw [hdet_norm, hden_eq]; dsimp only [R]
    have hp_ne : p ≠ 0 := hp.ne'
    have hτ_ne : 1 + τ ^ 2 ≠ 0 := by positivity
    field_simp [hp_ne, hτ_ne, hr.ne']
  have hc_eq : I * (M 0 0 * conj (M 1 1) - M 0 1 * conj (M 1 0)) /
      ((2 * (M 1 1 * conj (M 1 0)).im : ℝ) : ℂ) = (σ : ℂ) + (R : ℂ) * I := by
    rw [hden_eq, hM00, hM01, hM10, hM11]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, sub_neg_eq_add]
    have hnum : I * ((((σ * p * τ + 1 : ℝ) : ℂ) - (σ * r : ℝ) * I) *
        (((p + σ * τ : ℝ) : ℂ) + -((r * τ : ℝ) * I)) -
        (((σ * p - τ : ℝ) : ℂ) + (σ * r * τ : ℝ) * I) *
        (((p * τ - σ : ℝ) : ℂ) + (r : ℂ) * I)) =
        ((p * (1 + τ ^ 2) : ℝ) : ℂ) * (2 * (r : ℂ) * (σ : ℂ) + (1 + (σ : ℂ) ^ 2) * I) := by
      push_cast; ring_nf; simp only [I_sq]; ring
    rw [hnum]
    have hpC : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    have hτC : (1 : ℂ) + (τ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + τ ^ 2 ≠ 0)
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    dsimp only [R]; push_cast
    field_simp [hpC, hτC, hrC]
  rw [hr_eq, hc_eq]

/-- Example 2.6 (image disk and contact degree): for $p > 0$ and $r > 0$, $M(\sigma)$ maps
$\mathbb{C}_+$ onto the open disk of radius $(1 + \sigma^2)/(2r)$ centered at
$\sigma + i(1 + \sigma^2)/(2r)$, and $\kappa(M(\sigma)) = 1$. -/
theorem image_moebiusMap_example27 (σ τ p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    let R : ℝ := (1 + σ ^ 2) / (2 * r)
    moebiusMap (example27GL σ τ p r hp) '' upperHalfPlaneSet =
        Metric.ball ((σ : ℂ) + (R : ℂ) * I) R ∧
      contactDegree (example27GL σ τ p r hp) = 1 := by
  intro R
  have hR : 0 < R := div_pos (by positivity) (by positivity)
  have h2rR : 2 * r * R = 1 + σ ^ 2 := by dsimp only [R]; field_simp [hr.ne']
  let g₁ : GL (Fin 2) ℝ := mkGL2 σ (-1) 1 σ (by nlinarith)
  have hg₁ : g₁ ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]; nlinarith
  let g₂ : GL (Fin 2) ℂ := mkGL2 (p : ℂ) (I * (r : ℂ)) 0 1 (by
    simp only [mul_one, mul_zero, sub_zero]; exact_mod_cast hp.ne')
  have hg₂ : IsEndomatrix g₂ := isEndomatrix_upperTriangularShift p r hp hr
  let g₃ : GL (Fin 2) ℝ := mkGL2 τ 1 (-1) τ (by nlinarith)
  have hg₃ : g₃ ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]; nlinarith
  have heq : example27GL σ τ p r hp = glRealToComplex g₁ * (g₂ * glRealToComplex g₃) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Units.val_mul, coe_example27GL, example27Matrix, g₁, g₂, g₃,
        glRealToComplex_apply, mkGL2_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
       push_cast; ring)
  have himg3 : moebiusMap (glRealToComplex g₃) '' upperHalfPlaneSet = upperHalfPlaneSet := by
    have hauto := isAutomatrix_iff_image_upperHalfPlaneSet_eq.mp
      (isAutomatrix_glRealToComplex_of_mem_glPlusReal hg₃)
    ext w
    simp only [mem_image]
    refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [← hw]
      exact (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hg₃) z hz).2
    · have hmem : (w : OnePoint ℂ) ∈
          (glRealToComplex g₃ • ·) '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) := by
        rw [hauto]; exact ⟨w, hw, rfl⟩
      rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hzw⟩
      have hden := (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hg₃) z hz).1
      have hzw' : glRealToComplex g₃ • (z : OnePoint ℂ) = (w : OnePoint ℂ) := hzw
      rw [smul_coe_eq_moebiusMap hden, OnePoint.coe_eq_coe] at hzw'
      exact ⟨z, hz, hzw'⟩
  have himg2 : moebiusMap g₂ '' upperHalfPlaneSet = {w : ℂ | r < w.im} := by
    ext w
    simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hzim : 0 < z.im := hz
      rw [← hw, moebiusMap_def]
      simp only [g₂, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add, div_one, add_im, mul_im, ofReal_re, ofReal_im, add_zero, I_re, I_im,
        one_mul]
      linarith [mul_pos hp hzim]
    · refine ⟨(w - I * (r : ℂ)) / (p : ℂ), ?_, ?_⟩
      · rw [Complex.div_ofReal_im]
        simp only [sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, one_mul, zero_mul]
        exact div_pos (by linarith) hp
      · rw [moebiusMap_def]
        simp only [g₂, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, zero_add, div_one]
        have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp [hpC]; ring
  have himg1 : moebiusMap (glRealToComplex g₁) '' {w : ℂ | r < w.im} =
      Metric.ball ((σ : ℂ) + (R : ℂ) * I) R := by
    ext z
    simp only [mem_image, mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
    have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have hs2_ne : (1 : ℂ) + (σ : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (1 : ℝ) + σ ^ 2 ≠ 0)
    have h2rR_C : (2 : ℂ) * (r : ℂ) * (R : ℂ) = 1 + (σ : ℂ) ^ 2 := by exact_mod_cast h2rR
    refine ⟨fun ⟨w, hw, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hwσ : w + (σ : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
      have hg₁_eq : moebiusMap (glRealToComplex g₁) w = ((σ : ℂ) * w - 1) / (w + (σ : ℂ)) := by
        rw [moebiusMap_def, glRealToComplex_apply, glRealToComplex_apply,
          glRealToComplex_apply, glRealToComplex_apply]
        simp only [g₁, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, one_mul, ofReal_neg, ofReal_one]; ring
      have hdiff : moebiusMap (glRealToComplex g₁) w - ((σ : ℂ) + (R : ℂ) * I) =
          (-I * (R : ℂ) * (w + (σ : ℂ) - ((2 : ℝ) : ℂ) * I * (r : ℂ))) / (w + (σ : ℂ)) := by
        rw [hg₁_eq]
        field_simp [hwσ]
        push_cast; ring_nf; simp only [I_sq]; linear_combination h2rR_C
      rw [← hz, hdiff, norm_div, norm_mul, norm_mul, norm_neg, norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ (norm_pos_iff.mpr hwσ)]
      have hsq_lt : ‖w + (σ : ℂ) - ((2 : ℝ) : ℂ) * I * (r : ℂ)‖ ^ 2 < ‖w + (σ : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im,
          mul_im, mul_one, mul_zero, sub_zero, add_zero]
        nlinarith
      have hlt : ‖w + (σ : ℂ) - ((2 : ℝ) : ℂ) * I * (r : ℂ)‖ < ‖w + (σ : ℂ)‖ :=
        lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt
      nlinarith
    · have hzσ : (σ : ℂ) - z ≠ 0 := fun h0 ↦ by
        rw [sub_eq_zero] at h0; subst h0
        simp [Complex.norm_real, Real.norm_of_nonneg hR.le] at hz
      let w : ℂ := ((σ : ℂ) * z + 1) / ((σ : ℂ) - z)
      have hwσ_eq : w + (σ : ℂ) = (1 + (σ : ℂ) ^ 2) / ((σ : ℂ) - z) := by
        dsimp only [w]; field_simp [hzσ]; ring
      have hwσ : w + (σ : ℂ) ≠ 0 := by
        rw [hwσ_eq]; exact div_ne_zero hs2_ne hzσ
      have hmz : moebiusMap (glRealToComplex g₁) w = z := by
        rw [moebiusMap_def, glRealToComplex_apply, glRealToComplex_apply,
          glRealToComplex_apply, glRealToComplex_apply]
        simp only [g₁, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.isValue, one_mul, ofReal_neg, ofReal_one]
        dsimp only [w]
        have hnum : (σ : ℂ) * (((σ : ℂ) * z + 1) / ((σ : ℂ) - z)) + -1 =
            z * (1 + (σ : ℂ) ^ 2) / ((σ : ℂ) - z) := by
          field_simp [hzσ]; ring
        rw [hnum, hwσ_eq, div_div_div_cancel_right₀ hzσ, mul_div_cancel_right₀ z hs2_ne]
      have hdiff : z - ((σ : ℂ) + (R : ℂ) * I) =
          (-I * (R : ℂ) * (w + (σ : ℂ) - ((2 : ℝ) : ℂ) * I * (r : ℂ))) / (w + (σ : ℂ)) := by
        have hg₁_eq : moebiusMap (glRealToComplex g₁) w = ((σ : ℂ) * w - 1) / (w + (σ : ℂ)) := by
          rw [moebiusMap_def, glRealToComplex_apply, glRealToComplex_apply,
            glRealToComplex_apply, glRealToComplex_apply]
          simp only [g₁, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Fin.isValue, one_mul, ofReal_neg, ofReal_one]; ring
        rw [← hmz, hg₁_eq]
        field_simp [hwσ]
        push_cast; ring_nf; simp only [I_sq]; linear_combination h2rR_C
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_neg, norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_iff₀ (norm_pos_iff.mpr hwσ)] at hz
      have hlt : ‖w + (σ : ℂ) - ((2 : ℝ) : ℂ) * I * (r : ℂ)‖ < ‖w + (σ : ℂ)‖ := by nlinarith
      have hsq_lt : ‖w + (σ : ℂ) - ((2 : ℝ) : ℂ) * I * (r : ℂ)‖ ^ 2 < ‖w + (σ : ℂ)‖ ^ 2 :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply] at hsq_lt
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im,
        mul_im, mul_one, mul_zero, sub_zero, add_zero] at hsq_lt
      exact ⟨w, by nlinarith, hmz⟩
  have h23_endo : IsEndomatrix (g₂ * glRealToComplex g₃) :=
    mem_endomatrixSubmonoid_iff.mp
      (EndomatrixSubmonoid.mul_mem (mem_endomatrixSubmonoid_iff.mpr hg₂)
        (mem_endomatrixSubmonoid_iff.mpr (isEndomatrix_glRealToComplex_iff.mpr hg₃)))
  have h1_endo : IsEndomatrix (glRealToComplex g₁) := isEndomatrix_glRealToComplex_iff.mpr hg₁
  have h3_endo : IsEndomatrix (glRealToComplex g₃) := isEndomatrix_glRealToComplex_iff.mpr hg₃
  have hpt_eq : ∀ z ∈ upperHalfPlaneSet,
      moebiusMap (example27GL σ τ p r hp) z =
        moebiusMap (glRealToComplex g₁) (moebiusMap g₂ (moebiusMap (glRealToComplex g₃) z)) := by
    intro z hz
    rw [heq, moebiusMap_mul (isEndomatrix_iff.mp h23_endo z hz).1
      (isEndomatrix_iff.mp h1_endo _ (isEndomatrix_iff.mp h23_endo z hz).2).1,
      moebiusMap_mul (isEndomatrix_iff.mp h3_endo z hz).1
        (isEndomatrix_iff.mp hg₂ _ (isEndomatrix_iff.mp h3_endo z hz).2).1]
  have himg_full : moebiusMap (example27GL σ τ p r hp) '' upperHalfPlaneSet =
      Metric.ball ((σ : ℂ) + (R : ℂ) * I) R := by
    have hcomp3 :
        (fun z ↦ moebiusMap (glRealToComplex g₁)
          (moebiusMap g₂ (moebiusMap (glRealToComplex g₃) z))) =
        moebiusMap (glRealToComplex g₁) ∘ moebiusMap g₂ ∘ moebiusMap (glRealToComplex g₃) := rfl
    rw [image_congr hpt_eq, hcomp3, image_comp, image_comp, himg3, himg2, himg1]
  refine ⟨himg_full, ?_⟩
  have hM := isEndomatrix_example27GL σ τ p r hp hr
  have hnotAuto : ¬ IsAutomatrix (example27GL σ τ p r hp) := by
    intro hauto
    have hsurj := isAutomatrix_iff_image_upperHalfPlaneSet_eq.mp hauto
    have hmem_ball : (((σ : ℂ) + ((3 * R : ℝ) : ℂ) * I : ℂ) : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet :=
      ⟨(σ : ℂ) + ((3 * R : ℝ) : ℂ) * I, by
        change 0 < ((σ : ℂ) + ((3 * R : ℝ) : ℂ) * I).im; simp; linarith, rfl⟩
    rw [← hsurj] at hmem_ball
    rcases hmem_ball with ⟨_, ⟨z, hz, rfl⟩, hzw⟩
    have hden := (isEndomatrix_iff.mp hM z hz).1
    have hzw' : example27GL σ τ p r hp • (z : OnePoint ℂ) =
        (((σ : ℂ) + ((3 * R : ℝ) : ℂ) * I : ℂ) : OnePoint ℂ) := hzw
    rw [smul_coe_eq_moebiusMap hden, OnePoint.coe_eq_coe] at hzw'
    have hin : moebiusMap (example27GL σ τ p r hp) z ∈ Metric.ball ((σ : ℂ) + (R : ℂ) * I) R :=
      himg_full ▸ ⟨z, hz, rfl⟩
    rw [hzw', Metric.mem_ball, dist_eq_norm] at hin
    have hnorm : ‖((σ : ℂ) + ((3 * R : ℝ) : ℂ) * I) - ((σ : ℂ) + (R : ℂ) * I)‖ = 2 * R := by
      have : ((σ : ℂ) + ((3 * R : ℝ) : ℂ) * I) - ((σ : ℂ) + (R : ℂ) * I) =
          ((2 * R : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_I, mul_one]
    linarith
  rw [contactDegree_eq_one_iff hM hnotAuto, boundaryCircline_example27GL σ τ p r hp hr]
  refine ⟨((σ : ℂ) : OnePoint ℂ), ⟨⟨(σ : ℂ), ?_, rfl⟩, ⟨(σ : OnePoint ℝ), coeOnePointReal_coe σ⟩⟩,
    ?_⟩
  · rw [Metric.mem_sphere, dist_eq_norm]
    have : (σ : ℂ) - ((σ : ℂ) + (R : ℂ) * I) = -((R : ℂ) * I) := by ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_I, mul_one]
  · rintro y ⟨⟨w, hw, rfl⟩, ⟨s, hs⟩⟩
    induction s using OnePoint.rec with
    | infty =>
      rw [coeOnePointReal_infty] at hs
      exact absurd hs.symm (OnePoint.coe_ne_infty _)
    | coe x =>
      rw [coeOnePointReal_coe, OnePoint.coe_eq_coe] at hs
      subst hs
      rw [Metric.mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hR.le,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hw
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im,
        mul_im, mul_one, mul_zero, sub_zero, add_zero] at hw
      have hxσ : x = σ := by nlinarith
      subst hxσ; rfl

/-- Example 2.6 (left translate for $s \neq \sigma$):
${}_s M(\sigma) = \frac{s - \sigma}{\sqrt{1 + s^2}} M\left(\frac{1 + s\sigma}{s - \sigma}\right)$,
which maps $\mathbb{C}_+$ onto the bounded disk contacting $\mathbb{R}$ uniquely at
$\sigma' = \frac{1 + s\sigma}{s - \sigma}$. -/
theorem leftTranslate_example27_of_ne (σ τ s p r : ℝ) (hp : 0 < p) (hr : 0 < r)
    (hs : s ≠ σ) :
    let σ' : ℝ := (1 + s * σ) / (s - σ)
    let R' : ℝ := (1 + σ' ^ 2) / (2 * r)
    ((leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (s : OnePoint ℝ)).1 :
        Matrix (Fin 2) (Fin 2) ℂ) =
      (((s - σ) / √(1 + s ^ 2) : ℝ) : ℂ) • example27Matrix σ' τ p r ∧
    moebiusMap (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (s : OnePoint ℝ)).1 ''
        upperHalfPlaneSet =
      Metric.ball ((σ' : ℂ) + (R' : ℂ) * I) R' ∧
    contactDegree (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (s : OnePoint ℝ)).1 =
      1 := by
  intro σ' R'
  have hsσ : s - σ ≠ 0 := sub_ne_zero.mpr hs
  have hsqrt_ne : (√(1 + s ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsσC : ((s : ℂ) - (σ : ℂ)) ≠ 0 := by exact_mod_cast hsσ
  have hmat : ((leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (s : OnePoint ℝ)).1 :
        Matrix (Fin 2) (Fin 2) ℂ) =
      (((s - σ) / √(1 + s ^ 2) : ℝ) : ℂ) • example27Matrix σ' τ p r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [leftTranslateEndomatrix_coe, Submonoid.coe_mul, example27Endomatrix,
        coe_example27GL, example27Matrix, glRealToComplex_apply,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_atomicSLMatrix,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Units.val_mul, ofReal_div, ofReal_sub, Matrix.smul_apply, smul_eq_mul, σ']
       push_cast; field_simp [hsqrt_ne, hsσC]; ring)
  let c : ℂˣ := Units.mk0 (((s - σ) / √(1 + s ^ 2) : ℝ) : ℂ)
    (ofReal_ne_zero.mpr (div_ne_zero hsσ (Real.sqrt_ne_zero'.mpr (by positivity))))
  have hgl : (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (s : OnePoint ℝ)).1 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * example27GL σ' τ p r hp := by
    ext i j
    have hij := congrFun (congrFun hmat i) j
    simpa [c, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, coe_example27GL] using hij
  refine ⟨hmat, ?_, ?_⟩
  · have hcongr : moebiusMap
        (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (s : OnePoint ℝ)).1 =
        moebiusMap (example27GL σ' τ p r hp) := by
      ext z; rw [hgl, moebiusMap_scalar_mul]
    rw [hcongr]
    exact (image_moebiusMap_example27 σ' τ p r hp hr).1
  · rw [hgl, contactDegree_scalar_mul]
    exact (image_moebiusMap_example27 σ' τ p r hp hr).2

/-- Example 2.6 (left translate at $s = \sigma$):
${}_\sigma M(\sigma) = \sqrt{1 + \sigma^2} \begin{pmatrix} p & ir \\ 0 & 1 \end{pmatrix}
\begin{pmatrix} \tau & 1 \\ -1 & \tau \end{pmatrix}$,
which maps $\mathbb{C}_+$ onto the shifted upper half-plane
$\{w \in \mathbb{C} \mid r < \mathrm{Im}\,w\} = \mathbb{C}_+ + ir$. -/
theorem leftTranslate_example27_eq (σ τ p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    ((leftTranslateEndomatrix
          (example27Endomatrix σ τ p r hp hr) (σ : OnePoint ℝ)).1 :
        Matrix (Fin 2) (Fin 2) ℂ) =
      ((√(1 + σ ^ 2) : ℝ) : ℂ) •
        (Matrix.of ![![(p : ℂ), I * (r : ℂ)], ![0, 1]] *
          Matrix.of ![![(τ : ℂ), 1], ![-1, (τ : ℂ)]]) ∧
    moebiusMap
        (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (σ : OnePoint ℝ)).1 ''
        upperHalfPlaneSet =
      {w : ℂ | r < w.im} := by
  have hpos : 0 < 1 + σ ^ 2 := by positivity
  have hsqrt_ne : (√(1 + σ ^ 2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  have hsq : (√(1 + σ ^ 2) : ℂ) ^ 2 = (1 : ℂ) + (σ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hpos.le
  have hmat : ((leftTranslateEndomatrix
        (example27Endomatrix σ τ p r hp hr) (σ : OnePoint ℝ)).1 :
        Matrix (Fin 2) (Fin 2) ℂ) =
      ((√(1 + σ ^ 2) : ℝ) : ℂ) •
        (Matrix.of ![![(p : ℂ), I * (r : ℂ)], ![0, 1]] *
          Matrix.of ![![(τ : ℂ), 1], ![-1, (τ : ℂ)]]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [leftTranslateEndomatrix_coe, Submonoid.coe_mul, example27Endomatrix,
        coe_example27GL, example27Matrix, glRealToComplex_apply,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_atomicSLMatrix,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Units.val_mul, Matrix.smul_apply, smul_eq_mul]
       push_cast; field_simp [hsqrt_ne]; rw [hsq]; ring)
  refine ⟨hmat, ?_⟩
  let g₂ : GL (Fin 2) ℂ := mkGL2 (p : ℂ) (I * (r : ℂ)) 0 1 (by
    simp only [mul_one, mul_zero, sub_zero]; exact_mod_cast hp.ne')
  let g₃ : GL (Fin 2) ℝ := mkGL2 τ 1 (-1) τ (by nlinarith)
  have hg₃ : g₃ ∈ GLPlusReal := by
    rw [mem_glPlusReal_iff, mkGL2_val, Matrix.det_fin_two_of]; nlinarith
  have hg₂ : IsEndomatrix g₂ := isEndomatrix_upperTriangularShift p r hp hr
  let c : ℂˣ := Units.mk0 ((√(1 + σ ^ 2) : ℝ) : ℂ) hsqrt_ne
  have hgl : (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (σ : OnePoint ℝ)).1 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c * (g₂ * glRealToComplex g₃) := by
    ext i j
    have hij := congrFun (congrFun hmat i) j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [c, Units.val_mk0, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      simpa [g₂, g₃, glRealToComplex_apply, mkGL2_val, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul] using hij
  have hcongr : ∀ z ∈ upperHalfPlaneSet,
      moebiusMap
          (leftTranslateEndomatrix (example27Endomatrix σ τ p r hp hr) (σ : OnePoint ℝ)).1 z =
        moebiusMap g₂ (moebiusMap (glRealToComplex g₃) z) := by
    intro z hz
    have h3 : IsEndomatrix (glRealToComplex g₃) := isEndomatrix_glRealToComplex_iff.mpr hg₃
    rw [hgl, moebiusMap_scalar_mul,
      moebiusMap_mul (isEndomatrix_iff.mp h3 z hz).1
        (isEndomatrix_iff.mp hg₂ _ (isEndomatrix_iff.mp h3 z hz).2).1]
  have himg3 : moebiusMap (glRealToComplex g₃) '' upperHalfPlaneSet = upperHalfPlaneSet := by
    have hauto := isAutomatrix_iff_image_upperHalfPlaneSet_eq.mp
      (isAutomatrix_glRealToComplex_of_mem_glPlusReal hg₃)
    ext w; simp only [mem_image]
    refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
    · rw [← hw]; exact (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hg₃) z hz).2
    · have hmem : (w : OnePoint ℂ) ∈
          (glRealToComplex g₃ • ·) '' (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) := by
        rw [hauto]; exact ⟨w, hw, rfl⟩
      rcases hmem with ⟨_, ⟨z, hz, rfl⟩, hzw⟩
      have hden := (isEndomatrix_iff.mp (isEndomatrix_glRealToComplex_iff.mpr hg₃) z hz).1
      have hzw' : glRealToComplex g₃ • (z : OnePoint ℂ) = (w : OnePoint ℂ) := hzw
      rw [smul_coe_eq_moebiusMap hden, OnePoint.coe_eq_coe] at hzw'
      exact ⟨z, hz, hzw'⟩
  have hcomp_eq : (fun z ↦ moebiusMap g₂ (moebiusMap (glRealToComplex g₃) z)) ''
      upperHalfPlaneSet =
      moebiusMap g₂ '' (moebiusMap (glRealToComplex g₃) '' upperHalfPlaneSet) :=
    image_comp (moebiusMap g₂) (moebiusMap (glRealToComplex g₃)) upperHalfPlaneSet
  rw [image_congr hcongr, hcomp_eq, himg3]
  ext w; simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have hzim : 0 < z.im := hz
    rw [← hw, moebiusMap_def]
    simp only [g₂, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, div_one, add_im, mul_im, ofReal_re, ofReal_im, add_zero, I_re, I_im,
      one_mul]
    linarith [mul_pos hp hzim]
  · refine ⟨(w - I * (r : ℂ)) / (p : ℂ), ?_, ?_⟩
    · rw [Complex.div_ofReal_im]
      simp only [sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, one_mul, zero_mul]
      exact div_pos (by linarith) hp
    · rw [moebiusMap_def]
      simp only [g₂, mkGL2_val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, zero_add, div_one]
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp [hpC]; ring

/-- Counterexample for Example 2.6: for $\sigma = 0, \tau = 0, p = 1, r = 1$ and $s = 2 \neq 0$,
the image disk of ${}_2 M(0)$ contacts $\mathbb{R}$ uniquely at
$\frac{1 + 2 \cdot 0}{2 - 0} = \frac{1}{2}$, not at $s = 2$ (as misstated on line 1029). -/
theorem example27_contactPoint_ne_s_counterexample :
    let M : EndomatrixSubmonoid := example27Endomatrix 0 0 1 1 (by norm_num) (by norm_num)
    boundaryCircline (leftTranslateEndomatrix M ((2 : ℝ) : OnePoint ℝ)).1 ∩
        Set.range coeOnePointReal =
      {(((1 / 2 : ℝ) : ℂ) : OnePoint ℂ)} ∧
    (((2 : ℝ) : ℂ) : OnePoint ℂ) ∉
      boundaryCircline (leftTranslateEndomatrix M ((2 : ℝ) : OnePoint ℝ)).1 ∩
        Set.range coeOnePointReal := by
  intro M
  have h := leftTranslate_example27_of_ne 0 0 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h_eq : (1 + (2 : ℝ) * 0) / (2 - 0) = 1 / 2 := by norm_num
  have hmat := h.1
  let c : ℂˣ := Units.mk0 (((2 - 0) / √(1 + 2 ^ 2) : ℝ) : ℂ)
    (ofReal_ne_zero.mpr (by positivity))
  have hgl : (leftTranslateEndomatrix M ((2 : ℝ) : OnePoint ℝ)).1 =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c *
        example27GL (1 / 2) 0 1 1 (by norm_num) := by
    ext i j
    have hij := congrFun (congrFun hmat i) j
    rw [h_eq] at hij
    simpa [c, M, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, coe_example27GL]
      using hij
  have hbc := boundaryCircline_example27GL (1 / 2) 0 1 1 (by norm_num) (by norm_num)
  dsimp only at hbc
  have hR_val : (1 + ((1 / 2 : ℝ)) ^ 2) / (2 * (1 : ℝ)) = 5 / 8 := by norm_num
  rw [hR_val] at hbc
  have hbc_eq : boundaryCircline (leftTranslateEndomatrix M ((2 : ℝ) : OnePoint ℝ)).1 =
      ((↑) : ℂ → OnePoint ℂ) ''
        Metric.sphere (((1 / 2 : ℝ) : ℂ) + ((5 / 8 : ℝ) : ℂ) * I) (5 / 8) := by
    rw [hgl, boundaryCircline_scalar_mul, hbc]
  have hinter : boundaryCircline (leftTranslateEndomatrix M ((2 : ℝ) : OnePoint ℝ)).1 ∩
      Set.range coeOnePointReal = {(((1 / 2 : ℝ) : ℂ) : OnePoint ℂ)} := by
    rw [hbc_eq]
    ext y
    simp only [mem_inter_iff, mem_image, mem_range, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, hw, rfl⟩, ⟨s, hs⟩⟩
      induction s using OnePoint.rec with
      | infty =>
        rw [coeOnePointReal_infty] at hs
        exact absurd hs.symm (OnePoint.coe_ne_infty _)
      | coe x =>
        rw [coeOnePointReal_coe, OnePoint.coe_eq_coe] at hs
        subst hs
        rw [Metric.mem_sphere, dist_eq_norm,
          ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5 / 8),
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hw
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im,
          mul_im, mul_one, mul_zero, sub_zero, add_zero] at hw
        have hx : x = 1 / 2 := by nlinarith
        subst hx; rfl
    · rintro rfl
      refine ⟨⟨((1 / 2 : ℝ) : ℂ), ?_, rfl⟩, ⟨((1 / 2 : ℝ) : OnePoint ℝ), coeOnePointReal_coe _⟩⟩
      rw [Metric.mem_sphere, dist_eq_norm]
      have : ((1 / 2 : ℝ) : ℂ) - (((1 / 2 : ℝ) : ℂ) + ((5 / 8 : ℝ) : ℂ) * I) =
          -(((5 / 8 : ℝ) : ℂ) * I) := by ring
      rw [this, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8), norm_I, mul_one]
  refine ⟨hinter, ?_⟩
  rw [hinter, mem_singleton_iff, OnePoint.coe_eq_coe]
  intro h2
  have := congrArg Complex.re h2
  simp at this
  norm_num at this

/-! ### Joint non-vacuity on a non-degenerate contact endomatrix -/

/-- Joint non-vacuity witness: on the non-automatrix contact endomatrix $M(1) \in
\mathrm{GL}_+(2,\mathbb{C})$ (with $p = r = 1, \sigma = 1, \tau = 0$) and its non-zero
representing measure $\nu = \mu_{M(1)}$, all hypotheses of Theorem 2.1, Theorem 2.3, Theorem 2.4,
Corollary 2.5, and Remark 4 hold simultaneously on a genuine non-degenerate object. -/
theorem joint_nonvacuity_main_theorems :
    let M : EndomatrixSubmonoid := example27Endomatrix 1 0 1 1 (by norm_num) (by norm_num)
    let ν : Measure (OnePoint ℝ) := moebiusMeasure M
    IsEndomatrix M.1 ∧
    ¬ IsAutomatrix M.1 ∧
    contactDegree M.1 = 1 ∧
    Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet) ∧
    IsFiniteMeasure ν ∧
    ν ≠ 0 ∧
    (transformedMeasure M ν).support = Set.univ ∧
    moebiusEndofunction (M * M) = moebiusEndofunction M * moebiusEndofunction M := by
  intro M ν
  have hM : IsEndomatrix M.1 := mem_endomatrixSubmonoid_iff.mp M.2
  have himg := image_moebiusMap_example27 1 0 1 1 (by norm_num) (by norm_num)
  have hbdd : Bornology.IsBounded (moebiusMap M.1 '' upperHalfPlaneSet) := by
    rw [show M.1 = example27GL 1 0 1 1 (by norm_num) from rfl, himg.1]
    exact Metric.isBounded_ball
  have hnotAuto : ¬ IsAutomatrix M.1 := by
    intro hauto
    have hsurj := isAutomatrix_iff_image_upperHalfPlaneSet_eq.mp hauto
    have hmem_ball : (((1 : ℂ) + (2 : ℂ) * I : ℂ) : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet :=
      ⟨(1 : ℂ) + (2 : ℂ) * I, by change 0 < ((1 : ℂ) + (2 : ℂ) * I).im; simp, rfl⟩
    rw [← hsurj] at hmem_ball
    rcases hmem_ball with ⟨_, ⟨z, hz, rfl⟩, hzw⟩
    have hden := (isEndomatrix_iff.mp hM z hz).1
    have hzw' : M.1 • (z : OnePoint ℂ) = (((1 : ℂ) + (2 : ℂ) * I : ℂ) : OnePoint ℂ) := hzw
    rw [smul_coe_eq_moebiusMap hden, OnePoint.coe_eq_coe] at hzw'
    have hin : moebiusMap M.1 z ∈ Metric.ball ((1 : ℂ) + (1 : ℂ) * I) 1 := by
      have h1_ball : moebiusMap M.1 '' upperHalfPlaneSet =
          Metric.ball ((1 : ℂ) + (1 : ℂ) * I) 1 := by
        have h' := himg.1
        norm_num at h'
        simpa [M, example27Endomatrix] using h'
      exact h1_ball ▸ ⟨z, hz, rfl⟩
    rw [hzw', Metric.mem_ball, dist_eq_norm] at hin
    have hnorm : ‖((1 : ℂ) + (2 : ℂ) * I) - ((1 : ℂ) + (1 : ℂ) * I)‖ = 1 := by
      have : ((1 : ℂ) + (2 : ℂ) * I) - ((1 : ℂ) + (1 : ℂ) * I) = I := by ring
      rw [this, norm_I]
    linarith
  have hν_ne : ν ≠ 0 := by
    intro h0
    have hI : moebiusMap M.1 I = nevanlinnaIntegral (moebiusMap M.1 I).re ν I := by
      dsimp only [ν]; rw [moebiusMeasure_def]
      exact representingMeasure_spec (isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap).1
        (fun _ hz ↦ ((isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap).2 hz).le)
        (by change 0 < I.im; simp)
    rw [h0, nevanlinnaIntegral_def, integral_zero_measure, add_zero] at hI
    have him : (moebiusMap M.1 I).im = 0 := by rw [hI]; simp
    have hpos : 0 < (moebiusMap M.1 I).im :=
      ((isEndofunction_def _ |>.mp hM.isEndofunction_moebiusMap).2 (by change 0 < I.im; simp))
    linarith
  exact ⟨hM, hnotAuto, himg.2, hbdd, inferInstance, hν_ne,
    support_transformedMeasure_of_not_isAutomatrix hnotAuto hν_ne,
    moebiusEndofunction_mul M M⟩

end Papers.arxiv_2504_07617

end

end
