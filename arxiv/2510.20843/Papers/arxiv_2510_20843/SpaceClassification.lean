module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Banerjee, "Necessary And Sufficient
   Characterization Of Absolutely Continuous Functions Defined Over Unbounded Intervals",
   arXiv:2510.20843v2, https://arxiv.org/abs/2510.20843. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.Characterization
public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.Defs
public import PaperLib.MeasureTheory.Function.GlobalAbsoluteContinuity.FunctionSpaces
public import Papers.arxiv_2510_20843.PeriodicSqrtExample
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Rpow

/-!
# Space Classification, Theorems 1–2, and Venn Diagram

This module formalizes the function spaces, main theorems, applications, and Venn-diagram space
classification from Gourav Banerjee's *Necessary And Sufficient Characterization Of Absolutely
Continuous Functions Defined Over Unbounded Intervals* (`arXiv:2510.20843v2`).

## Main declarations

- **Paper function spaces on `I : Set ℝ`**:
  `L1GSpace`, `ACSpace`, `ACLocSpace`, and `L1HSpace` (with Lebesgue measurability
  `NullMeasurable f (volume.restrict I)`, and Lebesgue-measurable finite-measure subsets
  `NullMeasurableSet K volume` in `L1GSpace`), together with `_def` / `mem_*_iff` lemmas,
  unconditional measurability of `I.domRestrict f` for locally AC functions and `I.domRestrict
  (derivWithin f I)` on any interval (`I.OrdConnected`), bridges to `AbsolutelyContinuousOn`,
  `LocallyAbsolutelyContinuousOn`, `MemFiniteMeasureIntegrableOn`, and `MemSuperlevelFiniteOn`,
  and intrinsic `derivWithin` compatibility.
- **Section 1 & compact-interval FTC (Introduction & Section 3)**:
  `absolutelyContinuousOnInterval_iff_Ioo`, `mem_acSpace_Icc_iff_Ioo`,
  `acSpace_Icc_ae_differentiable_and_ftc`, `indefiniteIntegral_mem_acSpace_Icc`,
  `mem_acSpace_Icc_iff_exists_integrableOn`, `id_mem_acSpace_univ_and_deriv_not_integrable`,
  `acSpace_subset_acLocSpace`, `deriv_locallyIntegrableOn_of_mem_acSpace`, and
  `periodicSqrt_mem_acLocSpace_and_notMem_acSpace`.
- **Section 3 (Theorem 0.8 / Theorem 1 and Remark 0.10)**:
  `mem_acSpace_iff_acLoc_and_deriv`, `mem_acSpace_iff_derivWithin`, `mem_acSpace_univ_iff`,
  `periodicSqrt_mem_acLocSpace_univ`, `deriv_periodicSqrt_notMem_l1GSpace_univ`, and
  `periodicSqrt_notMem_acSpace_univ_via_l1GSpace`.
- **Section 3 (Theorem 0.11 / Theorem 2 and Remark 0.12)**:
  `l1GSpace_subset_l1HSpace_of_nullMeasurableSet`, `l1GSpace_subset_l1HSpace_of_measurableSet`,
  `l1GSpace_subset_l1HSpace`, `l1GSpace_ssubset_l1HSpace`,
  `l1GSpace_eq_l1HSpace_of_subsingleton`, `l1GSpace_ssubset_l1HSpace_univ`,
  `compl_l1HSpace_subset_compl_l1GSpace`, `deriv_mem_l1HSpace_of_mem_acSpace`,
  `derivWithin_mem_l1HSpace_of_mem_acSpace`, `deriv_periodicSqrt_notMem_l1HSpace_univ`, and
  `periodicSqrt_notMem_acSpace_univ_via_l1HSpace`.
- **Section 2 (Classification of spaces and Venn diagram)**:
  `L1Space`, `LInftySpace`, `L1LocSpace`, `mem_l1GSpace_iff_exists_l1Space_add_lInftySpace`,
  verbatim witnesses `vennFun1`, `vennFun2`, `vennFun3`, `vennFun4`, `vennFun5`, `vennFun6`,
  `vennFun7` with their exact region memberships, all strict inclusions (`⊂`) and
  incomparabilities depicted in the Venn diagram on $\mathbb{R}$, the nontriviality witness
  `l1Space_inter_lInftySpace_nontrivial`, the joint non-vacuity witness
  `jointNonvacuityFun` / `joint_nonvacuity_example_univ`, and the abstract-discrepancy
  counterexamples `not_l1GSpace_subset_l1Space_univ` and
  `cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc`.

## Source correspondence

Corresponds to `arXiv:2510.20843v2` (`main.tex`):
- Section 1 (lines 42–100) & Section 3 compact-interval FTC (lines 258–280): compact-interval
  open-subinterval AC characterization, classical Lebesgue FTC, and unbounded-interval remarks.
- Section 2, Definition 0.1 & Notations 0.2–0.5 (lines 105–137): `L1GSpace`, `ACSpace`,
  `ACLocSpace`, `L1HSpace`.
- Section 2, Venn diagram & examples $f_1, \dots, f_7$ (lines 138–228): `L1Space`, `LInftySpace`,
  `L1LocSpace`, `vennFun1`–`vennFun7`, and the complete Venn-diagram inclusions and separations on
  $\mathbb{R}$.
- Section 3, Theorem 0.8 / Theorem 1 & Remark 0.10 (lines 354–551): `mem_acSpace_univ_iff`,
  `mem_acSpace_iff_acLoc_and_deriv`, `mem_acSpace_iff_derivWithin`, and the `periodicSqrt`
  application.
- Section 3, Theorem 0.11 / Theorem 2 & Remark 0.12 (lines 554–619):
  $L^1_G(\mathbb{I}) \subsetneq L^1_H(\mathbb{I})$ for non-degenerate intervals $\mathbb{I}$ and
  the `periodicSqrt` superlevel application.

## Formalization Notes

- Abstract (`main.tex:30`): states that Lebesgue's Fundamental Theorem of Calculus characterizes
  absolute continuity on `[a, b]` simply by the derivative belonging to
  $L^1_{\mathrm{loc}}([a, b])$, omitting the integral representation
  $f(x) = f(a) + \int_a^x f'(t)\,dt$ (given accurately in Section 1, `main.tex:52–62`, and Section
  3, `main.tex:262–280`).
  Counterexample: `cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc`; sharp statement:
  `mem_acSpace_Icc_iff_exists_integrableOn`.
- Abstract (`main.tex:33`): describes $L^1_G(\mathbb{R})$ as "a strict subspace of
  $L^1(\mathbb{R})$", whereas $L^1(\mathbb{R}) \subsetneq L^1_G(\mathbb{R}) \subsetneq
  L^1_{\mathrm{loc}}(\mathbb{R})$ (as shown in Section 2, `main.tex:138–202`, and stated in
  Section 3, `main.tex:348`).
  Counterexample: `not_l1GSpace_subset_l1Space_univ`; sharp inclusions:
  `l1Space_ssubset_l1GSpace_univ`, `l1GSpace_ssubset_l1LocSpace_univ`.
- Theorem 0.11 / Theorem 2 (`main.tex:555`): states $L^1_G(\mathbb{I}) \subsetneq
  L^1_H(\mathbb{I})$ for an interval $\mathbb{I}$ without excluding empty or singleton intervals,
  on which both spaces coincide (`l1GSpace_eq_l1HSpace_of_subsingleton`); strictness holds for
  every non-degenerate interval (`l1GSpace_ssubset_l1HSpace`).
-/

public section

namespace Papers.arxiv_2510_20843

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### 1. Paper Function Spaces, Measurability, and Bridges on Intervals -/

section PaperSpaces

/-- The generalized integrable space $L^1_G(\mathbb{I})$ from `arXiv:2510.20843v2`: Lebesgue
measurable functions $f \colon \mathbb{I} \to \mathbb{R}$ satisfying $\int_K |f| < \infty$ for
every Lebesgue measurable subset $K \subseteq \mathbb{I}$ of finite Lebesgue measure. -/
@[nolint defsWithUnderscore, expose] def L1GSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧
    ∀ ⦃K : Set ℝ⦄, NullMeasurableSet K volume → K ⊆ I → volume K < ∞ →
      (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞}

/-- Definitional unfolding of `L1GSpace`. -/
theorem l1GSpace_def (I : Set ℝ) :
    L1GSpace I =
      {f | NullMeasurable f (volume.restrict I) ∧
        ∀ ⦃K : Set ℝ⦄, NullMeasurableSet K volume → K ⊆ I → volume K < ∞ →
          (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞} := rfl

/-- Membership characterization for `L1GSpace`. -/
@[simp]
theorem mem_l1GSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1GSpace I ↔
      NullMeasurable f (volume.restrict I) ∧
        ∀ ⦃K : Set ℝ⦄, NullMeasurableSet K volume → K ⊆ I → volume K < ∞ →
          (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞ := Iff.rfl

/-- The globally absolutely continuous function space $AC(\mathbb{I})$ from `arXiv:2510.20843v2`:
Lebesgue measurable functions on $\mathbb{I}$ that are globally absolutely continuous on
$\mathbb{I}$. -/
@[nolint defsWithUnderscore, expose] def ACSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧ AbsolutelyContinuousOn f I}

/-- Definitional unfolding of `ACSpace`. -/
theorem acSpace_def (I : Set ℝ) :
    ACSpace I = {f | NullMeasurable f (volume.restrict I) ∧ AbsolutelyContinuousOn f I} := rfl

/-- Membership characterization for `ACSpace`. -/
@[simp]
theorem mem_acSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ ACSpace I ↔ NullMeasurable f (volume.restrict I) ∧ AbsolutelyContinuousOn f I := Iff.rfl

/-- The locally absolutely continuous function space $AC_{\mathrm{loc}}(\mathbb{I})$ from
`arXiv:2510.20843v2`: Lebesgue measurable functions on $\mathbb{I}$ that are globally absolutely
continuous on every compact subset $K \subseteq \mathbb{I}$. -/
@[nolint defsWithUnderscore, expose] def ACLocSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧
    ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K}

/-- Definitional unfolding of `ACLocSpace`. -/
theorem acLocSpace_def (I : Set ℝ) :
    ACLocSpace I =
      {f | NullMeasurable f (volume.restrict I) ∧
        ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K} := rfl

/-- Membership characterization for `ACLocSpace`. -/
@[simp]
theorem mem_acLocSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ ACLocSpace I ↔
      NullMeasurable f (volume.restrict I) ∧
        ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K := Iff.rfl

/-- The superlevel-finite space $L^1_H(\mathbb{I})$ from `arXiv:2510.20843v2`: Lebesgue measurable
functions on $\mathbb{I}$ admitting $M > 0$ such that
$\mu(\{x \in \mathbb{I} \mid M \le |f(x)|\}) < \infty$. -/
@[nolint defsWithUnderscore, expose] def L1HSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧
    ∃ M : ℝ, 0 < M ∧ volume {x ∈ I | M ≤ |f x|} < ∞}

/-- Definitional unfolding of `L1HSpace`. -/
theorem l1HSpace_def (I : Set ℝ) :
    L1HSpace I =
      {f | NullMeasurable f (volume.restrict I) ∧
        ∃ M : ℝ, 0 < M ∧ volume {x ∈ I | M ≤ |f x|} < ∞} := rfl

/-- Membership characterization for `L1HSpace`. -/
@[simp]
theorem mem_l1HSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1HSpace I ↔
      NullMeasurable f (volume.restrict I) ∧
        ∃ M : ℝ, 0 < M ∧ volume {x ∈ I | M ≤ |f x|} < ∞ := Iff.rfl

private lemma nullMeasurable_iff_aestronglyMeasurable {f : ℝ → ℝ} {I : Set ℝ} :
    NullMeasurable f (volume.restrict I) ↔ AEStronglyMeasurable f (volume.restrict I) :=
  ⟨fun h ↦ h.aemeasurable.aestronglyMeasurable, fun h ↦ h.aemeasurable.nullMeasurable⟩

private lemma nullMeasurable_of_measurable_domRestrict {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : Measurable (I.domRestrict f)) :
    NullMeasurable f (volume.restrict I) :=
  (aemeasurable_restrict_of_measurable_subtype hI hf).nullMeasurable

/-- The boundary `I \ interior I` of an order-connected subset `I ⊆ ℝ` is finite (at most two
points). -/
private lemma finite_sdiff_interior_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    (I \ interior I).Finite := by
  by_cases hne : (I \ interior I).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub_lt : Set.Subsingleton {y ∈ I \ interior I | y < x₀} := fun y hy z hz ↦ by
      by_contra hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · exact hz.1.2 (mem_interior.mpr ⟨Set.Ioo y x₀,
          Set.Ioo_subset_Icc_self.trans (hI.out hy.1.1 hx₀.1), isOpen_Ioo, hlt, hz.2⟩)
      · exact hyz heq
      · exact hy.1.2 (mem_interior.mpr ⟨Set.Ioo z x₀,
          Set.Ioo_subset_Icc_self.trans (hI.out hz.1.1 hx₀.1), isOpen_Ioo, hgt, hy.2⟩)
    have hsub_gt : Set.Subsingleton {y ∈ I \ interior I | x₀ < y} := fun y hy z hz ↦ by
      by_contra hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · exact hy.1.2 (mem_interior.mpr ⟨Set.Ioo x₀ z,
          Set.Ioo_subset_Icc_self.trans (hI.out hx₀.1 hz.1.1), isOpen_Ioo, hy.2, hlt⟩)
      · exact hyz heq
      · exact hz.1.2 (mem_interior.mpr ⟨Set.Ioo x₀ y,
          Set.Ioo_subset_Icc_self.trans (hI.out hx₀.1 hy.1.1), isOpen_Ioo, hz.2, hgt⟩)
    have hcov : I \ interior I ⊆
        ({x₀} ∪ {y ∈ I \ interior I | y < x₀}) ∪ {y ∈ I \ interior I | x₀ < y} := fun y hy ↦ by
      rcases lt_trichotomy y x₀ with h | rfl | h
      · exact Or.inl (Or.inr ⟨hy, h⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨hy, h⟩
    exact (((Set.finite_singleton x₀).union hsub_lt.finite).union hsub_gt.finite).subset hcov
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- A locally absolutely continuous function on an interval `I ⊆ ℝ` (`I.OrdConnected`) has
Borel-measurable restriction `I.domRestrict f` automatically, since `f` is continuous on
`interior I` and `I \ interior I` is finite. -/
theorem measurable_domRestrict_of_locallyAbsolutelyContinuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : LocallyAbsolutelyContinuousOn f I) :
    Measurable (I.domRestrict f) := by
  let B : Set I := {x : I | x.1 ∉ interior I}
  have hB_eq : B = Subtype.val ⁻¹' (I \ interior I) := by
    ext x; exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩
  have hB_fin : B.Finite :=
    hB_eq ▸ (finite_sdiff_interior_of_ordConnected hI).preimage Subtype.val_injective.injOn
  refine measurable_of_measurable_on_compl_finite B hB_fin ?_
  let ι : (Bᶜ : Set I) → interior I := fun x ↦ ⟨x.1.1, not_not.mp x.2⟩
  have hι_cont : Continuous ι :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x ↦ not_not.mp x.2)
  have hmeas_int : Measurable ((interior I).domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp
      ((hf.mono interior_subset).continuousOn isOpen_interior)).measurable
  exact hmeas_int.comp hι_cont.measurable

/-- A globally absolutely continuous function on an interval `I ⊆ ℝ` has Borel-measurable
restriction `I.domRestrict f`. -/
theorem measurable_domRestrict_of_absolutelyContinuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hf : AbsolutelyContinuousOn f I) :
    Measurable (I.domRestrict f) :=
  measurable_domRestrict_of_locallyAbsolutelyContinuousOn hI hf.locallyAbsolutelyContinuousOn

/-- On any interval `I ⊆ ℝ` (`I.OrdConnected`), membership in `ACSpace I` coincides with
`AbsolutelyContinuousOn f I`. -/
theorem mem_acSpace_iff_absolutelyContinuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) :
    f ∈ ACSpace I ↔ AbsolutelyContinuousOn f I :=
  ⟨fun hf ↦ (mem_acSpace_iff.mp hf).2,
   fun hf ↦ mem_acSpace_iff.mpr
     ⟨nullMeasurable_of_measurable_domRestrict hI.measurableSet
       (measurable_domRestrict_of_absolutelyContinuousOn hI hf), hf⟩⟩

/-- On any interval `I ⊆ ℝ` (`I.OrdConnected`), membership in `ACLocSpace I` coincides with
`LocallyAbsolutelyContinuousOn f I`. -/
theorem mem_acLocSpace_iff_locallyAbsolutelyContinuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) :
    f ∈ ACLocSpace I ↔ LocallyAbsolutelyContinuousOn f I := by
  rw [mem_acLocSpace_iff, ← locallyAbsolutelyContinuousOn_iff_forall_isCompact hI]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨nullMeasurable_of_measurable_domRestrict hI.measurableSet
      (measurable_domRestrict_of_locallyAbsolutelyContinuousOn hI h), h⟩⟩

/-- Every function in `L1GSpace I` belongs to `MemFiniteMeasureIntegrableOn f I volume`. -/
theorem memFiniteMeasureIntegrableOn_of_mem_l1GSpace {f : ℝ → ℝ} {I : Set ℝ}
    (hf : f ∈ L1GSpace I) :
    MemFiniteMeasureIntegrableOn f I volume := by
  obtain ⟨hf_meas, hf_int⟩ := mem_l1GSpace_iff.mp hf
  have hAE_I := nullMeasurable_iff_aestronglyMeasurable.mp hf_meas
  refine memFiniteMeasureIntegrableOn_iff.mpr ⟨hAE_I, fun K hK hKI hK_fin ↦ ?_⟩
  refine ⟨hAE_I.mono_measure (Measure.restrict_mono hKI le_rfl), ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using
    hf_int hK.nullMeasurableSet hKI hK_fin

/-- Bridge between `L1GSpace I` and `MemFiniteMeasureIntegrableOn f I volume` on any measurable
set `I ⊆ ℝ`. -/
theorem mem_l1GSpace_iff_memFiniteMeasureIntegrableOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) :
    f ∈ L1GSpace I ↔ MemFiniteMeasureIntegrableOn f I volume :=
  ⟨memFiniteMeasureIntegrableOn_of_mem_l1GSpace, fun hf_G ↦ mem_l1GSpace_iff.mpr
    ⟨nullMeasurable_iff_aestronglyMeasurable.mpr hf_G.aestronglyMeasurable,
     fun _ _ hKI hK_fin ↦ by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using
       (hf_G.integrableOn_of_lt_top hI hKI hK_fin).2⟩⟩

/-- For a globally Borel-measurable function `f : ℝ → ℝ` and measurable set `I`, membership in
`L1GSpace I` coincides with `MemFiniteMeasureIntegrableOn f I volume`. -/
theorem mem_l1GSpace_of_measurable {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : Measurable f) :
    f ∈ L1GSpace I ↔ MemFiniteMeasureIntegrableOn f I volume :=
  ⟨memFiniteMeasureIntegrableOn_of_mem_l1GSpace, fun hf_G ↦ mem_l1GSpace_iff.mpr
    ⟨nullMeasurable_of_measurable_domRestrict hI (hf.comp measurable_subtype_coe),
     fun _ _ hKI hK_fin ↦ by simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using
       (hf_G.integrableOn_of_lt_top hI hKI hK_fin).2⟩⟩

/-- On any measurable set `I ⊆ ℝ`, `deriv f ∈ L1GSpace I` is equivalent to
`MemFiniteMeasureIntegrableOn (deriv f) I volume`. -/
theorem deriv_mem_l1GSpace_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I) :
    deriv f ∈ L1GSpace I ↔ MemFiniteMeasureIntegrableOn (deriv f) I volume :=
  mem_l1GSpace_of_measurable hI (measurable_deriv f)

/-- On a measurable set `I`, every `f ∈ L1GSpace I` has finite absolute integral even over
arbitrary subsets `K ⊆ I` of finite measure. -/
theorem lintegral_abs_lt_top_of_mem_l1GSpace_of_lt_top {f : ℝ → ℝ} {I K : Set ℝ}
    (hI : MeasurableSet I) (hf : f ∈ L1GSpace I) (hKI : K ⊆ I) (hK : volume K < ∞) :
    (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞ := by
  have hInt := (memFiniteMeasureIntegrableOn_of_mem_l1GSpace hf).integrableOn_of_lt_top hI hKI hK
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hInt.2

/-- Every function in `L1HSpace I` belongs to `MemSuperlevelFiniteOn f I volume`. -/
theorem memSuperlevelFiniteOn_of_mem_l1HSpace {f : ℝ → ℝ} {I : Set ℝ}
    (hf : f ∈ L1HSpace I) :
    MemSuperlevelFiniteOn f I volume := by
  obtain ⟨hf_meas, M, hM_pos, hM_fin⟩ := mem_l1HSpace_iff.mp hf
  exact memSuperlevelFiniteOn_iff.mpr ⟨nullMeasurable_iff_aestronglyMeasurable.mp hf_meas,
    M, hM_pos, by simpa only [Real.norm_eq_abs] using hM_fin⟩

/-- Bridge between `L1HSpace I` and `MemSuperlevelFiniteOn f I volume`. -/
theorem mem_l1HSpace_iff_memSuperlevelFiniteOn {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1HSpace I ↔ MemSuperlevelFiniteOn f I volume :=
  ⟨memSuperlevelFiniteOn_of_mem_l1HSpace, fun hf_H ↦ by
    obtain ⟨hf_ae, M, hM_pos, hM_fin⟩ := memSuperlevelFiniteOn_iff.mp hf_H
    exact mem_l1HSpace_iff.mpr ⟨nullMeasurable_iff_aestronglyMeasurable.mpr hf_ae,
      M, hM_pos, by simpa only [Real.norm_eq_abs] using hM_fin⟩⟩

/-- For a globally Borel-measurable function `f : ℝ → ℝ` and measurable set `I`, membership in
`L1HSpace I` coincides with `MemSuperlevelFiniteOn f I volume`. -/
theorem mem_l1HSpace_of_measurable {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : Measurable f) :
    f ∈ L1HSpace I ↔ MemSuperlevelFiniteOn f I volume :=
  ⟨memSuperlevelFiniteOn_of_mem_l1HSpace, fun hf_H ↦ by
    obtain ⟨_, M, hM_pos, hM_fin⟩ := memSuperlevelFiniteOn_iff.mp hf_H
    exact mem_l1HSpace_iff.mpr
      ⟨nullMeasurable_of_measurable_domRestrict hI (hf.comp measurable_subtype_coe),
       M, hM_pos, by simpa only [Real.norm_eq_abs] using hM_fin⟩⟩

/-- On any set `I ⊆ ℝ`, `deriv f ∈ L1HSpace I` is equivalent to
`MemSuperlevelFiniteOn (deriv f) I volume`. -/
theorem deriv_mem_l1HSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    deriv f ∈ L1HSpace I ↔ MemSuperlevelFiniteOn (deriv f) I volume :=
  mem_l1HSpace_iff_memSuperlevelFiniteOn

/-- At every interior point `x ∈ interior I`, the restricted derivative `derivWithin f I x`
agrees with the unrestricted derivative `deriv f x`. -/
private lemma derivWithin_eq_deriv_of_mem_interior {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}
    (hx : x ∈ interior I) :
    derivWithin f I x = deriv f x :=
  derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)

/-- On any interval `I ⊆ ℝ` (`I.OrdConnected`), `derivWithin f I` agrees with `deriv f` almost
everywhere on `I`. -/
theorem derivWithin_ae_eq_deriv_of_ordConnected (f : ℝ → ℝ) {I : Set ℝ}
    (hI : I.OrdConnected) :
    derivWithin f I =ᵐ[volume.restrict I] deriv f := by
  have hae_not_bdy : ∀ᵐ x, x ∉ I \ interior I :=
    measure_eq_zero_iff_ae_notMem.mp (volume_sdiff_interior_of_ordConnected hI)
  rw [EventuallyEq, ae_restrict_iff' hI.measurableSet]
  filter_upwards [hae_not_bdy] with x hx_bdy hxI
  have hx_int : x ∈ interior I := by_contra fun hnot ↦ hx_bdy ⟨hxI, hnot⟩
  exact derivWithin_eq_deriv_of_mem_interior hx_int

/-- For any function `f : ℝ → ℝ` and any interval `I ⊆ ℝ` (`I.OrdConnected`), the restriction
`I.domRestrict (derivWithin f I)` is Borel measurable on `I`. -/
theorem measurable_domRestrict_derivWithin {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    Measurable (I.domRestrict (derivWithin f I)) := by
  let B : Set I := {x : I | x.1 ∉ interior I}
  have hB_eq : B = Subtype.val ⁻¹' (I \ interior I) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩
  have hB_fin : B.Finite := by
    rw [hB_eq]
    exact (finite_sdiff_interior_of_ordConnected hI).preimage Subtype.val_injective.injOn
  refine measurable_of_measurable_on_compl_finite B hB_fin ?_
  let ι : (Bᶜ : Set I) → interior I := fun x ↦ ⟨x.1.1, not_not.mp x.2⟩
  have hι_meas : Measurable ι :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hmeas_int : Measurable ((interior I).domRestrict (deriv f)) :=
    (measurable_deriv f).comp measurable_subtype_coe
  have hcomp : Bᶜ.domRestrict (I.domRestrict (derivWithin f I)) =
      (interior I).domRestrict (deriv f) ∘ ι := by
    ext x
    exact derivWithin_eq_deriv_of_mem_interior (not_not.mp x.2)
  rw [hcomp]
  exact hmeas_int.comp hι_meas

/-- On any interval `I ⊆ ℝ`, `derivWithin f I ∈ L1GSpace I ↔ deriv f ∈ L1GSpace I`. -/
theorem derivWithin_mem_l1GSpace_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    derivWithin f I ∈ L1GSpace I ↔ deriv f ∈ L1GSpace I := by
  rw [mem_l1GSpace_iff_memFiniteMeasureIntegrableOn hI.measurableSet,
    deriv_mem_l1GSpace_iff hI.measurableSet,
    memFiniteMeasureIntegrableOn_congr_ae (derivWithin_ae_eq_deriv_of_ordConnected f hI)]

/-- On any interval `I ⊆ ℝ`, `derivWithin f I ∈ L1HSpace I ↔ deriv f ∈ L1HSpace I`. -/
theorem derivWithin_mem_l1HSpace_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    derivWithin f I ∈ L1HSpace I ↔ deriv f ∈ L1HSpace I := by
  rw [mem_l1HSpace_iff_memSuperlevelFiniteOn, deriv_mem_l1HSpace_iff,
    memSuperlevelFiniteOn_congr_ae hI.measurableSet.nullMeasurableSet
      (derivWithin_ae_eq_deriv_of_ordConnected f hI)]

end PaperSpaces

/-! ### 2. Section 1: Classical Compact-Interval FTC and Unbounded-Interval Remarks -/

section Introduction

/-- On a compact interval `[a, b]` (`a ≤ b`), membership in `ACSpace (Set.Icc a b)` coincides
with Mathlib's `AbsolutelyContinuousOnInterval f a b`. -/
theorem mem_acSpace_Icc_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    f ∈ ACSpace (Set.Icc a b) ↔ AbsolutelyContinuousOnInterval f a b := by
  rw [mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc,
    absolutelyContinuousOn_Icc_iff hab]

/-- Open-subinterval characterization of `AbsolutelyContinuousOnInterval` on `[a, b]` (`a ≤ b`)
via pairwise disjoint open subintervals `(x i, y i)`. -/
theorem absolutelyContinuousOnInterval_iff_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (x y : ℕ → ℝ),
        (∀ i < n, x i < y i ∧ x i ∈ Set.Icc a b ∧ y i ∈ Set.Icc a b) →
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (x i) (y i)) →
        ∑ i ∈ Finset.range n, (y i - x i) < δ →
        ∑ i ∈ Finset.range n, |f (y i) - f (x i)| < ε := by
  rw [← absolutelyContinuousOn_Icc_iff hab, absolutelyContinuousOn_iff_strict_Ioo]
  have hdist : ∀ (n : ℕ) (x y : ℕ → ℝ),
      ∑ i ∈ Finset.range n, dist (f (x i)) (f (y i)) =
        ∑ i ∈ Finset.range n, |f (y i) - f (x i)| := fun n x y ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [Real.dist_eq, abs_sub_comm]
  exact ⟨fun h ε hε ↦ let ⟨δ, hδ, hstep⟩ := h ε hε
      ⟨δ, hδ, fun n x y hxy hdisj hsum ↦ hdist n x y ▸ hstep n x y hxy hdisj hsum⟩,
    fun h ε hε ↦ let ⟨δ, hδ, hstep⟩ := h ε hε
      ⟨δ, hδ, fun n x y hxy hdisj hsum ↦ hdist n x y ▸ hstep n x y hxy hdisj hsum⟩⟩

/-- Open-subinterval characterization of `ACSpace (Set.Icc a b)` (`a ≤ b`). -/
theorem mem_acSpace_Icc_iff_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    f ∈ ACSpace (Set.Icc a b) ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (x y : ℕ → ℝ),
        (∀ i < n, x i < y i ∧ x i ∈ Set.Icc a b ∧ y i ∈ Set.Icc a b) →
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (x i) (y i)) →
        ∑ i ∈ Finset.range n, (y i - x i) < δ →
        ∑ i ∈ Finset.range n, |f (y i) - f (x i)| < ε := by
  rw [mem_acSpace_Icc_iff hab, absolutelyContinuousOnInterval_iff_Ioo hab]

/-- **Lebesgue Fundamental Theorem of Calculus (forward part)** on `[a, b]` (`a ≤ b`): if
$f \in AC([a, b])$, then $f$ is differentiable a.e. on $[a, b]$, $f' \in L^1([a, b])$, and
$f(x) = f(a) + \int_a^x f'(t)\,dt$ for all $x \in [a, b]$. -/
theorem acSpace_Icc_ae_differentiable_and_ftc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : f ∈ ACSpace (Set.Icc a b)) :
    (∀ᵐ x ∂volume.restrict (Set.Icc a b), DifferentiableAt ℝ f x) ∧
      IntegrableOn (deriv f) (Set.Icc a b) volume ∧
      ∀ x ∈ Set.Icc a b, f x = f a + ∫ t in a..x, deriv f t := by
  have hf_ac := (mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mp hf
  exact ⟨hf_ac.locallyAbsolutelyContinuousOn.ae_differentiableAt ordConnected_Icc,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      ((absolutelyContinuousOn_Icc_iff hab).mp hf_ac).intervalIntegrable_deriv,
    fun _ hx ↦ hf_ac.eq_add_integral_deriv ordConnected_Icc ⟨le_rfl, hab⟩ hx⟩

/-- **Lebesgue Fundamental Theorem of Calculus (converse part)** on `[a, b]` (`a ≤ b`): if
$g \in L^1([a, b])$, then $F(x) = \int_a^x g(t)\,dt$ belongs to $AC([a, b])$, $F' = g$ a.e.
on $[a, b]$, and $F(x) = F(a) + \int_a^x F'(t)\,dt$ for all $x \in [a, b]$. -/
theorem indefiniteIntegral_mem_acSpace_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Set.Icc a b) volume) :
    (fun x ↦ ∫ t in a..x, g t) ∈ ACSpace (Set.Icc a b) ∧
      deriv (fun x ↦ ∫ t in a..x, g t) =ᵐ[volume.restrict (Set.Icc a b)] g ∧
      ∀ x ∈ Set.Icc a b,
        (∫ t in a..x, g t) =
          (∫ t in a..a, g t) + ∫ t in a..x, deriv (fun u ↦ ∫ s in a..u, g s) t := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in a..x, g t
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have hF_ac : AbsolutelyContinuousOn F (Set.Icc a b) := (absolutelyContinuousOn_Icc_iff hab).mpr
    (hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  have hderiv : deriv F =ᵐ[volume.restrict (Set.Icc a b)] g := by
    have hae := IntervalIntegrable.ae_hasDerivAt_integral hint
    rw [uIcc_of_le hab] at hae
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with x hx hmem
    exact (hx hmem a ⟨le_rfl, hab⟩).deriv
  exact ⟨(mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mpr hF_ac, hderiv,
    fun _ hx ↦ hF_ac.eq_add_integral_deriv ordConnected_Icc ⟨le_rfl, hab⟩ hx⟩

/-- **Indefinite-integral characterization of $AC([a, b])$**: for $a \le b$, a function lies in
$AC([a, b])$ if and only if it agrees on $[a, b]$ with $f(a) + \int_a^x g(t)\,dt$ for some
$g \in L^1([a, b])$. -/
theorem mem_acSpace_Icc_iff_exists_integrableOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    f ∈ ACSpace (Set.Icc a b) ↔
      ∃ g : ℝ → ℝ, IntegrableOn g (Set.Icc a b) volume ∧
        ∀ x ∈ Set.Icc a b, f x = f a + ∫ t in a..x, g t := by
  refine ⟨fun hf ↦ let ⟨_, hg_int, hftc⟩ := acSpace_Icc_ae_differentiable_and_ftc hab hf
      ⟨deriv f, hg_int, hftc⟩, ?_⟩
  rintro ⟨g, hg_int, heq⟩
  have hF_ac : AbsolutelyContinuousOn (fun x ↦ f a + ∫ t in a..x, g t) (Set.Icc a b) :=
    (absolutelyContinuousOn_const (f a) (Set.Icc a b)).add
      ((mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mp
        (indefiniteIntegral_mem_acSpace_Icc hab hg_int).1)
  exact (mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mpr
    (hF_ac.congr fun x hx ↦ (heq x hx).symm)

/-- The identity function `x ↦ x` belongs to `ACSpace Set.univ`, while its derivative fails to lie
in `L¹(ℝ)`. -/
theorem id_mem_acSpace_univ_and_deriv_not_integrable :
    (fun x : ℝ ↦ x) ∈ ACSpace Set.univ ∧ ¬ Integrable (deriv (fun x : ℝ ↦ x)) volume :=
  ⟨(mem_acSpace_iff_absolutelyContinuousOn ordConnected_univ).mpr (absolutelyContinuousOn_id _),
   by rw [deriv_id'']; exact memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.2⟩

/-- Every function in `ACSpace I` belongs to `ACLocSpace I` on any interval `I ⊆ ℝ`. -/
theorem acSpace_subset_acLocSpace {I : Set ℝ} (hI : I.OrdConnected) :
    ACSpace I ⊆ ACLocSpace I := fun _ hf ↦
  (mem_acLocSpace_iff_locallyAbsolutelyContinuousOn hI).mpr
    ((mem_acSpace_iff_absolutelyContinuousOn hI).mp hf).locallyAbsolutelyContinuousOn

/-- If `f ∈ ACSpace I` on an interval `I ⊆ ℝ`, then `deriv f` is locally integrable on `I`. -/
theorem deriv_locallyIntegrableOn_of_mem_acSpace {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : f ∈ ACSpace I) :
    LocallyIntegrableOn (deriv f) I volume :=
  ((mem_acSpace_iff_absolutelyContinuousOn hI).mp
    hf).locallyAbsolutelyContinuousOn.locallyIntegrableOn_deriv hI

/-- `periodicSqrt` belongs to `ACLocSpace Set.univ` and `deriv periodicSqrt` is locally integrable
on `ℝ`, yet `periodicSqrt ∉ ACSpace Set.univ`. -/
theorem periodicSqrt_mem_acLocSpace_and_notMem_acSpace :
    periodicSqrt ∈ ACLocSpace Set.univ ∧
      LocallyIntegrableOn (deriv periodicSqrt) Set.univ volume ∧
      periodicSqrt ∉ ACSpace Set.univ :=
  ⟨(mem_acLocSpace_iff_locallyAbsolutelyContinuousOn ordConnected_univ).mpr
      locallyAbsolutelyContinuousOn_periodicSqrt_univ,
   locallyAbsolutelyContinuousOn_periodicSqrt_univ.locallyIntegrableOn_deriv ordConnected_univ,
   fun hf ↦ not_absolutelyContinuousOn_periodicSqrt_univ
      ((mem_acSpace_iff_absolutelyContinuousOn ordConnected_univ).mp hf)⟩

end Introduction

/-! ### 3. Sections 3–4: Theorem 1 and Application -/

section Theorem1

/-- **Characterization of global absolute continuity on intervals**: for any interval
$I \subseteq \mathbb{R}$ (`I.OrdConnected`), $f \in AC(I)$ if and only if
$f \in AC_{\mathrm{loc}}(I)$ and $f' \in L^1_G(I)$. -/
theorem mem_acSpace_iff_acLoc_and_deriv {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ} :
    f ∈ ACSpace I ↔ f ∈ ACLocSpace I ∧ deriv f ∈ L1GSpace I := by
  rw [mem_acSpace_iff_absolutelyContinuousOn hI,
    mem_acLocSpace_iff_locallyAbsolutelyContinuousOn hI,
    deriv_mem_l1GSpace_iff hI.measurableSet]
  exact absolutelyContinuousOn_iff_locallyAbsolutelyContinuousOn_and_deriv hI

/-- **Intrinsic interval-derivative characterization**: for any interval $I \subseteq \mathbb{R}$,
$f \in AC(I)$ if and only if $f \in AC_{\mathrm{loc}}(I)$ and
$\mathrm{derivWithin}\,f\,I \in L^1_G(I)$. -/
theorem mem_acSpace_iff_derivWithin {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ} :
    f ∈ ACSpace I ↔ f ∈ ACLocSpace I ∧ derivWithin f I ∈ L1GSpace I := by
  rw [mem_acSpace_iff_acLoc_and_deriv hI, derivWithin_mem_l1GSpace_iff hI]

/-- **Whole-line characterization of global absolute continuity**: $f \in AC(\mathbb{R})$ if and
only if $f \in AC_{\mathrm{loc}}(\mathbb{R})$ and $f' \in L^1_G(\mathbb{R})$. -/
theorem mem_acSpace_univ_iff {f : ℝ → ℝ} :
    f ∈ ACSpace Set.univ ↔ f ∈ ACLocSpace Set.univ ∧ deriv f ∈ L1GSpace Set.univ :=
  mem_acSpace_iff_acLoc_and_deriv ordConnected_univ

/-- `periodicSqrt` belongs to $AC_{\mathrm{loc}}(\mathbb{R})$. -/
theorem periodicSqrt_mem_acLocSpace_univ :
    periodicSqrt ∈ ACLocSpace Set.univ :=
  (mem_acLocSpace_iff_locallyAbsolutelyContinuousOn ordConnected_univ).mpr
    locallyAbsolutelyContinuousOn_periodicSqrt_univ

/-- `deriv periodicSqrt` fails to lie in $L^1_G(\mathbb{R})$, witnessed by `periodicSqrtTestSet`. -/
theorem deriv_periodicSqrt_notMem_l1GSpace_univ :
    deriv periodicSqrt ∉ L1GSpace Set.univ := by
  rw [deriv_mem_l1GSpace_iff MeasurableSet.univ]
  exact not_memFiniteMeasureIntegrableOn_deriv_periodicSqrt

/-- `periodicSqrt ∉ ACSpace Set.univ`, deduced from `mem_acSpace_univ_iff` and
`deriv_periodicSqrt_notMem_l1GSpace_univ`. -/
theorem periodicSqrt_notMem_acSpace_univ_via_l1GSpace :
    periodicSqrt ∉ ACSpace Set.univ := by
  rw [mem_acSpace_univ_iff]
  exact fun h ↦ deriv_periodicSqrt_notMem_l1GSpace_univ h.2

end Theorem1

/-! ### 4. Theorem 2 and Section 5: Superlevel-Finite Space and Application -/

section Theorem2

/-- On any Lebesgue-measurable set $S \subseteq \mathbb{R}$,
$L^1_G(S) \subseteq L^1_H(S)$. -/
theorem l1GSpace_subset_l1HSpace_of_nullMeasurableSet {S : Set ℝ}
    (hS : NullMeasurableSet S volume) :
    L1GSpace S ⊆ L1HSpace S := by
  intro f hf
  exact mem_l1HSpace_iff_memSuperlevelFiniteOn.mpr
    ((memFiniteMeasureIntegrableOn_of_mem_l1GSpace hf).memSuperlevelFiniteOn hS)

/-- On any Borel-measurable set $S \subseteq \mathbb{R}$, $L^1_G(S) \subseteq L^1_H(S)$. -/
theorem l1GSpace_subset_l1HSpace_of_measurableSet {S : Set ℝ} (hS : MeasurableSet S) :
    L1GSpace S ⊆ L1HSpace S :=
  l1GSpace_subset_l1HSpace_of_nullMeasurableSet hS.nullMeasurableSet

/-- On any interval $\mathbb{I} \subseteq \mathbb{R}$ (`I.OrdConnected`),
$L^1_G(\mathbb{I}) \subseteq L^1_H(\mathbb{I})$. -/
theorem l1GSpace_subset_l1HSpace {I : Set ℝ} (hI : I.OrdConnected) :
    L1GSpace I ⊆ L1HSpace I :=
  l1GSpace_subset_l1HSpace_of_measurableSet hI.measurableSet

/-- On any non-degenerate interval $\mathbb{I} \subseteq \mathbb{R}$ (`I.OrdConnected` and
`I.Nontrivial`), the inclusion $L^1_G(\mathbb{I}) \subsetneq L^1_H(\mathbb{I})$ is strict,
witnessed by $x \mapsto 1 / (x - x_0)$ for a point $x_0 \in \mathbb{I}$. -/
theorem l1GSpace_ssubset_l1HSpace {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nontrivial) :
    L1GSpace I ⊂ L1HSpace I := by
  refine ⟨l1GSpace_subset_l1HSpace hI, ?_⟩
  obtain ⟨x₀, hx₀, x₁, hx₁, hne'⟩ := hne
  wlog hlt : x₀ < x₁ generalizing x₀ x₁
  · exact this x₁ hx₁ x₀ hx₀ hne'.symm (lt_of_le_of_ne (not_lt.mp hlt) hne'.symm)
  let f : ℝ → ℝ := fun x ↦ 1 / (x - x₀)
  have hf_meas : Measurable f := measurable_const.div (measurable_id.sub measurable_const)
  have hf_H : f ∈ L1HSpace I := by
    refine mem_l1HSpace_iff.mpr ⟨hf_meas.nullMeasurable, 1, one_pos, ?_⟩
    have hsub : {x ∈ I | (1 : ℝ) ≤ |f x|} ⊆ Set.Icc (x₀ - 1) (x₀ + 1) := by
      intro x ⟨_, hx⟩
      dsimp only [f] at hx
      rw [one_div, abs_inv] at hx
      have hne0 : x - x₀ ≠ 0 := by
        intro h0
        rw [h0, abs_zero, inv_zero] at hx
        linarith
      have hle : |x - x₀| ≤ 1 := by
        have hpos : 0 < |x - x₀| := abs_pos.mpr hne0
        simpa using inv_le_one_of_one_le₀ hx
      have habs := abs_le.mp hle
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans_lt ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hf_notG : f ∉ L1GSpace I := by
    intro hG
    have hK_sub : Set.Ioo x₀ x₁ ⊆ I :=
      Set.Ioo_subset_Icc_self.trans (hI.out hx₀ hx₁)
    have hK_fin : volume (Set.Ioo x₀ x₁) < ∞ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hf_G := memFiniteMeasureIntegrableOn_of_mem_l1GSpace hG
    have hInt : IntegrableOn f (Set.Ioo x₀ x₁) volume :=
      hf_G.integrableOn measurableSet_Ioo hK_sub hK_fin
    have hII : IntervalIntegrable f volume x₀ x₁ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hInt
    have hII' : IntervalIntegrable (fun y : ℝ ↦ 1 / ((y + x₀) - x₀)) volume (x₀ - x₀) (x₁ - x₀) :=
      hII.comp_add_right x₀
    simp only [add_sub_cancel_right, sub_self, one_div] at hII'
    rw [intervalIntegrable_inv_iff, Set.uIcc_of_le (sub_nonneg.mpr hlt.le)] at hII'
    rcases hII' with h0 | hnot
    · linarith
    · exact hnot ⟨le_rfl, sub_nonneg.mpr hlt.le⟩
  exact Set.not_subset.mpr ⟨f, hf_H, hf_notG⟩

/-- On an empty or singleton set $I \subseteq \mathbb{R}$ (`I.Subsingleton`),
$L^1_G(I) = L^1_H(I)$ (both equal `Set.univ`), explaining why non-degeneracy is required for strict
inclusion in Theorem 2. -/
theorem l1GSpace_eq_l1HSpace_of_subsingleton {I : Set ℝ} (hI : I.Subsingleton) :
    L1GSpace I = L1HSpace I := by
  have hvol : volume I = 0 := hI.countable.measure_zero volume
  have hres : volume.restrict I = 0 := Measure.restrict_eq_zero.mpr hvol
  ext f
  have hf_meas : NullMeasurable f (volume.restrict I) :=
    nullMeasurable_iff_aestronglyMeasurable.mpr (hres ▸ aestronglyMeasurable_zero_measure f)
  refine ⟨fun _ ↦ mem_l1HSpace_iff.mpr ⟨hf_meas, 1, one_pos, ?_⟩,
    fun _ ↦ mem_l1GSpace_iff.mpr ⟨hf_meas, fun K _ hKI _ ↦ ?_⟩⟩
  · rw [measure_mono_null (Set.sep_subset I _) hvol]; exact ENNReal.zero_lt_top
  · rw [Measure.restrict_eq_zero.mpr (measure_mono_null hKI hvol), lintegral_zero_measure]
    exact ENNReal.zero_lt_top

/-- Complement inclusion $(L^1_H(\mathbb{I}))^c \subseteq (L^1_G(\mathbb{I}))^c$ for any interval
$\mathbb{I} \subseteq \mathbb{R}$. -/
theorem compl_l1HSpace_subset_compl_l1GSpace {I : Set ℝ} (hI : I.OrdConnected) :
    (L1HSpace I)ᶜ ⊆ (L1GSpace I)ᶜ :=
  Set.compl_subset_compl.mpr (l1GSpace_subset_l1HSpace hI)

/-- Necessary superlevel-finiteness condition for $AC(\mathbb{I})$: if $f \in AC(\mathbb{I})$, then
$f' \in L^1_H(\mathbb{I})$. -/
theorem deriv_mem_l1HSpace_of_mem_acSpace {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : f ∈ ACSpace I) :
    deriv f ∈ L1HSpace I :=
  l1GSpace_subset_l1HSpace hI ((mem_acSpace_iff_acLoc_and_deriv hI).mp hf).2

/-- Intrinsic interval-derivative form of the $L^1_H(\mathbb{I})$ necessary criterion. -/
theorem derivWithin_mem_l1HSpace_of_mem_acSpace {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : f ∈ ACSpace I) :
    derivWithin f I ∈ L1HSpace I :=
  (derivWithin_mem_l1HSpace_iff hI).mpr (deriv_mem_l1HSpace_of_mem_acSpace hI hf)

/-- `deriv periodicSqrt` does not belong to $L^1_H(\mathbb{R})$. -/
theorem deriv_periodicSqrt_notMem_l1HSpace_univ :
    deriv periodicSqrt ∉ L1HSpace Set.univ := by
  rw [deriv_mem_l1HSpace_iff]
  exact not_memSuperlevelFiniteOn_deriv_periodicSqrt

/-- Contrapositive deduction `f' ∉ L^1_H(ℝ) ⇒ f' ∉ L^1_G(ℝ) ⇒ f ∉ AC(ℝ)` for `periodicSqrt`. -/
theorem periodicSqrt_notMem_acSpace_univ_via_l1HSpace :
    deriv periodicSqrt ∉ L1GSpace Set.univ ∧ periodicSqrt ∉ ACSpace Set.univ := by
  have hnotG : deriv periodicSqrt ∉ L1GSpace Set.univ := fun hG ↦
    deriv_periodicSqrt_notMem_l1HSpace_univ (l1GSpace_subset_l1HSpace ordConnected_univ hG)
  exact ⟨hnotG, fun hAC ↦ hnotG (mem_acSpace_univ_iff.mp hAC).2⟩

end Theorem2

/-! ### 5. Section 2: Standard Spaces, Decomposition, Venn Witnesses, and Classification -/

section SpaceClassification

/-- The Lebesgue integrable space $L^1(I)$ as a subset of `ℝ → ℝ`: Lebesgue measurable functions
on $I$ that are integrable on $I$. -/
@[nolint defsWithUnderscore, expose] def L1Space (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧ IntegrableOn f I volume}

/-- Definitional unfolding of `L1Space`. -/
theorem l1Space_def (I : Set ℝ) :
    L1Space I = {f | NullMeasurable f (volume.restrict I) ∧ IntegrableOn f I volume} :=
  rfl

/-- Membership characterization for `L1Space`. -/
@[simp]
theorem mem_l1Space_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1Space I ↔ NullMeasurable f (volume.restrict I) ∧ IntegrableOn f I volume :=
  Iff.rfl

/-- Direct equivalence between `L1Space I` and `IntegrableOn f I volume`. -/
theorem mem_l1Space_iff_integrableOn {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1Space I ↔ IntegrableOn f I volume :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨nullMeasurable_iff_aestronglyMeasurable.mpr h.aestronglyMeasurable, h⟩⟩

/-- The essentially bounded space $L^\infty(I)$ as a subset of `ℝ → ℝ`. -/
@[nolint defsWithUnderscore, expose] def LInftySpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧ MemLp f ∞ (volume.restrict I)}

/-- Definitional unfolding of `LInftySpace`. -/
theorem lInftySpace_def (I : Set ℝ) :
    LInftySpace I = {f | NullMeasurable f (volume.restrict I) ∧ MemLp f ∞ (volume.restrict I)} :=
  rfl

/-- Membership characterization for `LInftySpace`. -/
@[simp]
theorem mem_lInftySpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ LInftySpace I ↔ NullMeasurable f (volume.restrict I) ∧ MemLp f ∞ (volume.restrict I) :=
  Iff.rfl

/-- Direct equivalence between `LInftySpace I` and `MemLp f ∞ (volume.restrict I)`. -/
theorem mem_lInftySpace_iff_memLp {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ LInftySpace I ↔ MemLp f ∞ (volume.restrict I) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨nullMeasurable_iff_aestronglyMeasurable.mpr h.aestronglyMeasurable, h⟩⟩

/-- The locally integrable space $L^1_{\mathrm{loc}}(I)$ as a subset of `ℝ → ℝ`. -/
@[nolint defsWithUnderscore, expose] def L1LocSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | NullMeasurable f (volume.restrict I) ∧ LocallyIntegrableOn f I volume}

/-- Definitional unfolding of `L1LocSpace`. -/
theorem l1LocSpace_def (I : Set ℝ) :
    L1LocSpace I = {f | NullMeasurable f (volume.restrict I) ∧ LocallyIntegrableOn f I volume} :=
  rfl

/-- Membership characterization for `L1LocSpace`. -/
@[simp]
theorem mem_l1LocSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1LocSpace I ↔ NullMeasurable f (volume.restrict I) ∧ LocallyIntegrableOn f I volume :=
  Iff.rfl

private lemma aestronglyMeasurable_of_locallyIntegrableOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallyIntegrableOn f I volume) :
    AEStronglyMeasurable f (volume.restrict I) := by
  let B : ℚ × ℕ → Set ℝ := fun p ↦ Metric.ball (p.1 : ℝ) (1 / ((p.2 : ℝ) + 1))
  let S : Type := {p : ℚ × ℕ // IntegrableOn f (B p ∩ I) volume}
  have hcover : ∀ x ∈ I, ∃ p : S, x ∈ B p.1 ∩ I := by
    intro x hx
    obtain ⟨s, hs_nhds, hs_int⟩ := hf x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hs_nhds
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hr : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show x - 1 / ((k : ℝ) + 1) < x + 1 / ((k : ℝ) + 1) by linarith)
    have hxq : dist x (q : ℝ) < 1 / ((k : ℝ) + 1) := by
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith
    refine ⟨⟨(q, k), hs_int.mono_set fun y ⟨hyB, hyI⟩ ↦ hball ⟨?_, hyI⟩⟩, hxq, hx⟩
    rw [Metric.mem_ball] at hyB ⊢
    linarith [dist_triangle y (q : ℝ) x, dist_comm (q : ℝ) x]
  have hI_eq : I = ⋃ p : S, B p.1 ∩ I := by
    ext x
    exact ⟨fun hx ↦ let ⟨p, hp⟩ := hcover x hx; Set.mem_iUnion.mpr ⟨p, hp⟩,
      fun hx ↦ let ⟨_, hp⟩ := Set.mem_iUnion.mp hx; hp.2⟩
  rw [hI_eq, aestronglyMeasurable_iUnion_iff]
  exact fun p ↦ p.2.aestronglyMeasurable

/-- Direct equivalence between `L1LocSpace I` and `LocallyIntegrableOn f I volume`. -/
theorem mem_l1LocSpace_iff_locallyIntegrableOn {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1LocSpace I ↔ LocallyIntegrableOn f I volume :=
  ⟨fun h ↦ h.2, fun h ↦
    ⟨nullMeasurable_iff_aestronglyMeasurable.mpr
      (aestronglyMeasurable_of_locallyIntegrableOn h), h⟩⟩

/-- Inclusion $L^1(S) \subseteq L^1_G(S)$ for any subset $S \subseteq \mathbb{R}$. -/
theorem l1Space_subset_l1GSpace {S : Set ℝ} :
    L1Space S ⊆ L1GSpace S := fun _ hf ↦
  let ⟨hf_meas, hf_int⟩ := mem_l1Space_iff.mp hf
  mem_l1GSpace_iff.mpr ⟨hf_meas, fun _ _ hKS _ ↦ by
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using (hf_int.mono_set hKS).2⟩

/-- Inclusion $L^\infty(S) \subseteq L^1_G(S)$ for any measurable subset
$S \subseteq \mathbb{R}$. -/
theorem lInftySpace_subset_l1GSpace {S : Set ℝ} (hS : MeasurableSet S) :
    LInftySpace S ⊆ L1GSpace S := fun _ hf ↦
  (mem_l1GSpace_iff_memFiniteMeasureIntegrableOn hS).mpr
    (mem_lInftySpace_iff.mp hf).2.memFiniteMeasureIntegrableOn_top

/-- Inclusion $L^1_G(S) \subseteq L^1_{\mathrm{loc}}(S)$ for any measurable subset
$S \subseteq \mathbb{R}$. -/
theorem l1GSpace_subset_l1LocSpace {S : Set ℝ} (hS : MeasurableSet S) :
    L1GSpace S ⊆ L1LocSpace S := fun _ hf ↦
  mem_l1LocSpace_iff.mpr ⟨(mem_l1GSpace_iff.mp hf).1,
    (memFiniteMeasureIntegrableOn_of_mem_l1GSpace hf).locallyIntegrableOn hS⟩

/-- Combined inclusion $L^1_G(S) \subseteq L^1_{\mathrm{loc}}(S) \cap L^1_H(S)$ for any measurable
subset $S \subseteq \mathbb{R}$. -/
theorem l1GSpace_subset_l1LocSpace_inter_l1HSpace {S : Set ℝ} (hS : MeasurableSet S) :
    L1GSpace S ⊆ L1LocSpace S ∩ L1HSpace S :=
  Set.subset_inter (l1GSpace_subset_l1LocSpace hS) (l1GSpace_subset_l1HSpace_of_measurableSet hS)

/-- If $f \in AC(I)$ on an interval $I \subseteq \mathbb{R}$, then $f' \in L^1_{\mathrm{loc}}(I)$.
-/
theorem deriv_mem_l1LocSpace_of_mem_acSpace {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : f ∈ ACSpace I) :
    deriv f ∈ L1LocSpace I :=
  l1GSpace_subset_l1LocSpace hI.measurableSet ((mem_acSpace_iff_acLoc_and_deriv hI).mp hf).2

/-- **Characterization $L^1_G(I) = L^1(I) + L^\infty(I)$**: on any Borel-measurable set
$I \subseteq \mathbb{R}$, $f \in L^1_G(I)$ if and only if $f$ decomposes pointwise everywhere on
$I$ as $g + h$ with $g \in L^1(I)$ and $h \in L^\infty(I)$. -/
theorem mem_l1GSpace_iff_exists_l1Space_add_lInftySpace {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) :
    f ∈ L1GSpace I ↔
      ∃ g ∈ L1Space I, ∃ h ∈ LInftySpace I, ∀ x ∈ I, f x = g x + h x := by
  constructor
  · intro hf
    obtain ⟨g₀, h₀, hg₀, hh₀, hf_ae⟩ :=
      (memFiniteMeasureIntegrableOn_iff_exists_integrableOn_add_memLp_top hI).mp
        (memFiniteMeasureIntegrableOn_of_mem_l1GSpace hf)
    let g : ℝ → ℝ := fun x ↦ f x - h₀ x
    have hg_ae : g =ᵐ[volume.restrict I] g₀ := by
      filter_upwards [hf_ae] with x hx
      dsimp only [g, Pi.add_apply] at hx ⊢; linarith
    exact ⟨g, mem_l1Space_iff_integrableOn.mpr (Integrable.congr hg₀ hg_ae.symm),
      h₀, mem_lInftySpace_iff_memLp.mpr hh₀, fun x _ ↦ by dsimp only [g]; ring⟩
  · rintro ⟨g, hg, h, hh, heq⟩
    have hgG := memFiniteMeasureIntegrableOn_of_mem_l1GSpace (l1Space_subset_l1GSpace hg)
    have hhG := memFiniteMeasureIntegrableOn_of_mem_l1GSpace (lInftySpace_subset_l1GSpace hI hh)
    exact (mem_l1GSpace_iff_memFiniteMeasureIntegrableOn hI).mpr
      ((hgG.add hhG).congr_ae (ae_restrict_of_forall_mem hI fun x hx ↦ (heq x hx).symm))

/-- First Venn-diagram witness function $f_1(x) = x$, lying in
$L^1_{\mathrm{loc}}(\mathbb{R}) \setminus L^1_H(\mathbb{R})$. -/
@[nolint defsWithUnderscore, expose] def vennFun1 (x : ℝ) : ℝ := x

/-- Definitional unfolding of `vennFun1`. -/
theorem vennFun1_def (x : ℝ) : vennFun1 x = x := rfl

/-- Second Venn-diagram witness function
$f_2(x) = \sum_{n=1}^{\infty} n \cdot \chi_{[n, n + 1/n^2]}(x)$, lying in
$(L^1_{\mathrm{loc}}(\mathbb{R}) \cap L^1_H(\mathbb{R})) \setminus L^1_G(\mathbb{R})$. -/
@[nolint defsWithUnderscore, expose] noncomputable def vennFun2 (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) *
    (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
      (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `vennFun2`. -/
theorem vennFun2_def (x : ℝ) :
    vennFun2 x =
      ∑' n : ℕ, ((n : ℝ) + 1) *
        (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
          (fun _ ↦ (1 : ℝ)) x := rfl

/-- Third Venn-diagram witness function $f_3(x) = 1 / x$ (with totalized value `0` at `0`), lying
in $L^1_H(\mathbb{R}) \setminus L^1_{\mathrm{loc}}(\mathbb{R})$. -/
@[nolint defsWithUnderscore, expose] noncomputable def vennFun3 (x : ℝ) : ℝ := 1 / x

/-- Definitional unfolding of `vennFun3`. -/
theorem vennFun3_def (x : ℝ) : vennFun3 x = 1 / x := rfl

/-- `vennFun1` belongs to $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem vennFun1_mem_l1LocSpace_univ : vennFun1 ∈ L1LocSpace Set.univ :=
  mem_l1LocSpace_iff_locallyIntegrableOn.mpr
    ((continuous_id : Continuous (fun x : ℝ ↦ x)).locallyIntegrable (μ := volume)
      |>.locallyIntegrableOn Set.univ)

/-- `vennFun1` does not belong to $L^1_H(\mathbb{R})$. -/
theorem vennFun1_notMem_l1HSpace_univ : vennFun1 ∉ L1HSpace Set.univ := by
  rw [show vennFun1 = fun x : ℝ ↦ x from funext vennFun1_def,
    mem_l1HSpace_iff_memSuperlevelFiniteOn]
  exact not_memSuperlevelFiniteOn_id_univ

/-- `vennFun1` does not belong to $L^1_G(\mathbb{R})$. -/
theorem vennFun1_notMem_l1GSpace_univ : vennFun1 ∉ L1GSpace Set.univ := fun h ↦
  vennFun1_notMem_l1HSpace_univ (l1GSpace_subset_l1HSpace ordConnected_univ h)

private lemma vennTerm_eq_zero_of_lt {n : ℕ} {x : ℝ} (hx : x < (n : ℝ) + 1) :
    ((n : ℝ) + 1) *
      (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
        (fun _ ↦ (1 : ℝ)) x = 0 := by
  have hnot : x ∉ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2) := fun h ↦
    hx.not_ge h.1
  rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma vennTerm_summable (x : ℝ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) *
      (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
        (fun _ ↦ (1 : ℝ)) x) := by
  refine summable_of_ne_finset_zero (s := Finset.range (⌊max x 0⌋₊ + 1)) fun n hn ↦
    vennTerm_eq_zero_of_lt ?_
  have hfl : max x 0 < (⌊max x 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle : (⌊max x 0⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (not_lt.mp (Finset.mem_range.not.mp hn))
  linarith [le_max_left x 0]

private lemma measurable_vennFun2 : Measurable vennFun2 := by
  let S : ℕ → ℝ → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) *
    (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) x
  refine measurable_of_tendsto_metrizable
    (fun N ↦ Finset.measurable_sum (Finset.range N) fun _ _ ↦
      measurable_const.mul (measurable_const.indicator measurableSet_Icc))
    (tendsto_pi_nhds.mpr fun x ↦ by
      rw [vennFun2_def]; exact (vennTerm_summable x).hasSum.tendsto_sum_nat)

/-- `vennFun2` belongs to $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem vennFun2_mem_l1LocSpace_univ : vennFun2 ∈ L1LocSpace Set.univ := by
  refine mem_l1LocSpace_iff.mpr ⟨measurable_vennFun2.nullMeasurable, ?_⟩
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hx' := hR hx; rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx'
  let M : ℕ := ⌊max R 0⌋₊ + 1
  let F : ℝ → ℝ := ∑ n ∈ Finset.range M, fun x ↦ ((n : ℝ) + 1) *
    (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator (fun _ ↦ (1 : ℝ)) x
  have hEq : Set.EqOn F vennFun2 (Set.Icc (-R) R) := fun x hx ↦ by
    rw [vennFun2_def, tsum_eq_sum (s := Finset.range M)]
    · simp [F]
    · intro n hn
      have hfl : max R 0 < (⌊max R 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (⌊max R 0⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (not_lt.mp (Finset.mem_range.not.mp hn))
      exact vennTerm_eq_zero_of_lt (by linarith [hx.2, le_max_left R 0])
  have hF_int : IntegrableOn F (Set.Icc (-R) R) volume := by
    refine integrable_finsetSum' (Finset.range M) fun n _ ↦
      IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        (measurable_const.mul (measurable_const.indicator measurableSet_Icc)).aestronglyMeasurable
        ((n : ℝ) + 1) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)
    · rw [Set.indicator_of_mem hx, mul_one, abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hx, mul_zero, abs_zero]; positivity
  exact (hF_int.congr_fun hEq measurableSet_Icc).mono_set hK_sub

private lemma volume_iUnion_vennIcc_lt_top :
    volume (⋃ n : ℕ, Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)) < ∞ := by
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  calc volume (⋃ n : ℕ, Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2))
      ≤ ∑' n : ℕ, volume (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)) :=
        measure_iUnion_le _
    _ = ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) :=
        tsum_congr fun n ↦ by rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- `vennFun2` belongs to $L^1_H(\mathbb{R})$. -/
theorem vennFun2_mem_l1HSpace_univ : vennFun2 ∈ L1HSpace Set.univ := by
  refine mem_l1HSpace_iff.mpr ⟨measurable_vennFun2.nullMeasurable, 1, one_pos, ?_⟩
  let U : Set ℝ := ⋃ n : ℕ, Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)
  have hsub : {x ∈ (Set.univ : Set ℝ) | (1 : ℝ) ≤ |vennFun2 x|} ⊆ U := fun x ⟨_, hx⟩ ↦ by
    by_contra hxU
    have hterm0 : ∀ n : ℕ, ((n : ℝ) + 1) *
        (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
          (fun _ ↦ (1 : ℝ)) x = 0 := fun n ↦ by
      rw [Set.indicator_of_notMem (fun h ↦ hxU (Set.mem_iUnion.mpr ⟨n, h⟩)), mul_zero]
    have hzero : vennFun2 x = 0 := by rw [vennFun2_def, funext hterm0, tsum_zero]
    rw [hzero, abs_zero] at hx; linarith
  exact (measure_mono hsub).trans_lt volume_iUnion_vennIcc_lt_top

/-- `vennFun2` does not belong to $L^1_G(\mathbb{R})$. -/
theorem vennFun2_notMem_l1GSpace_univ : vennFun2 ∉ L1GSpace Set.univ := by
  intro hG
  let I_n : ℕ → Set ℝ := fun n ↦ Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)
  let K : Set ℝ := ⋃ n : ℕ, I_n n
  have hI_meas : ∀ n : ℕ, MeasurableSet (I_n n) := fun _ ↦ measurableSet_Ioo
  have hsep : ∀ {a b : ℕ} {x : ℝ}, a < b → x ∈ I_n a →
      x ∉ Set.Icc ((b : ℝ) + 1) ((b : ℝ) + 1 + 1 / ((b : ℝ) + 1) ^ 2) :=
    fun {a} {b} {x} hab hxa hxb ↦ by
      have hle : (a : ℝ) + 1 + 1 ≤ (b : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hab) 1
      have hle1 : 1 / ((a : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀
        (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a])) (by positivity)
      linarith [hxa.2, hxb.1, hle, hle1]
  have hI_disj : Pairwise (Disjoint on I_n) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (I_n i) (I_n j) := fun hlt ↦
      Set.disjoint_left.mpr fun x hxi hxj ↦ hsep hlt hxi (Set.Ioo_subset_Icc_self hxj)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  have hK_fin : volume K < ∞ :=
    (measure_mono (Set.iUnion_mono fun _ ↦ Set.Ioo_subset_Icc_self)).trans_lt
      volume_iUnion_vennIcc_lt_top
  have hval : ∀ (n : ℕ) {x : ℝ}, x ∈ I_n n → vennFun2 x = (n : ℝ) + 1 := fun n x hx ↦ by
    rw [vennFun2_def, tsum_eq_single n]
    · rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx), mul_one]
    · intro m hm
      have hnot : x ∉ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 1 + 1 / ((m : ℝ) + 1) ^ 2) := by
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · intro hmem
          have hle : (m : ℝ) + 1 + 1 ≤ (n : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
          have hle1 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀
            (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])) (by positivity)
          linarith [hx.1, hmem.2, hle, hle1]
        · exact hsep hgt hx
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hTerm : ∀ n : ℕ,
      ∫⁻ x in I_n n, ENNReal.ofReal |vennFun2 x| = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hEq : Set.EqOn (fun x ↦ ENNReal.ofReal |vennFun2 x|)
        (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1)) (I_n n) := fun x hx ↦ by
      dsimp only; rw [hval n hx, abs_of_nonneg (by positivity)]
    rw [setLIntegral_congr_fun (hI_meas n) hEq, setLIntegral_const]
    dsimp only [I_n]; rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hHarmonic_top : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))) = ∞ := by
    rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
    exact le_of_tendsto'
      ((ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_sum_range_one_div_nat_succ_atTop).congr
        fun N ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity)
      fun N ↦ le_iSup (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (1 / ((i : ℝ) + 1))) N
  have hK_top : (∫⁻ x in K, ENNReal.ofReal |vennFun2 x|) = ∞ := by
    dsimp only [K]; rw [lintegral_iUnion hI_meas hI_disj]; simp_rw [hTerm]; exact hHarmonic_top
  exact ((mem_l1GSpace_iff.mp hG).2 (MeasurableSet.iUnion hI_meas).nullMeasurableSet
    (Set.subset_univ _) hK_fin).ne hK_top

private lemma measurable_vennFun3 : Measurable vennFun3 :=
  measurable_const.div measurable_id

/-- `vennFun3` belongs to $L^1_H(\mathbb{R})$. -/
theorem vennFun3_mem_l1HSpace_univ : vennFun3 ∈ L1HSpace Set.univ := by
  refine mem_l1HSpace_iff.mpr ⟨measurable_vennFun3.nullMeasurable, 1, one_pos, ?_⟩
  have hsub : {x ∈ (Set.univ : Set ℝ) | (1 : ℝ) ≤ |vennFun3 x|} ⊆ Set.Icc (-1) 1 :=
    fun x ⟨_, hx⟩ ↦ by
      rw [vennFun3_def, one_div, abs_inv] at hx
      have hx_ne : x ≠ 0 := by rintro rfl; norm_num at hx
      have hpos : 0 < |x| := abs_pos.mpr hx_ne
      exact abs_le.mp (by simpa using inv_le_one_of_one_le₀ hx)
  exact (measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- `vennFun3` does not belong to $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem vennFun3_notMem_l1LocSpace_univ : vennFun3 ∉ L1LocSpace Set.univ := fun hloc ↦ by
  have hEq : vennFun3 = fun x : ℝ ↦ x⁻¹ := funext fun x ↦ by rw [vennFun3_def, one_div]
  have hInt_Ioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) volume := by
    rw [← hEq]
    exact ((locallyIntegrableOn_univ.mp (mem_l1LocSpace_iff.mp hloc).2).integrableOn_isCompact
      isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hII := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hInt_Ioc
  rw [intervalIntegrable_inv_iff, Set.uIcc_of_le zero_le_one] at hII
  rcases hII with h01 | h0not
  · norm_num at h01
  · exact h0not ⟨le_rfl, zero_le_one⟩

/-- `vennFun3` does not belong to $L^1_G(\mathbb{R})$. -/
theorem vennFun3_notMem_l1GSpace_univ : vennFun3 ∉ L1GSpace Set.univ := fun hG ↦
  vennFun3_notMem_l1LocSpace_univ (l1GSpace_subset_l1LocSpace MeasurableSet.univ hG)

/-- Fourth Venn-diagram witness function $f_4$ from `main.tex:186-190`:
$f_4(x) = 1 / \sqrt{|x|}$ for $-1 \le x \le 1, x \ne 0$, and $0$ otherwise, lying in
$L^1(\mathbb{R}) \setminus L^\infty(\mathbb{R})$. -/
@[nolint defsWithUnderscore, expose] noncomputable def vennFun4 (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0 then 1 / Real.sqrt |x| else 0

/-- Definitional unfolding of `vennFun4`. -/
theorem vennFun4_def (x : ℝ) :
    vennFun4 x = if -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0 then 1 / Real.sqrt |x| else 0 := rfl

/-- Fifth Venn-diagram witness function $f_5(x) = 1$ from `main.tex:191`, lying in
$L^\infty(\mathbb{R}) \setminus L^1(\mathbb{R})$. -/
@[nolint defsWithUnderscore, expose] def vennFun5 (_x : ℝ) : ℝ := 1

/-- Definitional unfolding of `vennFun5`. -/
theorem vennFun5_def (x : ℝ) : vennFun5 x = 1 := rfl

/-- Sixth Venn-diagram witness function $f_6$ from `main.tex:192-196`:
$f_6(x) = 1$ for $-1 \le x \le 1$ and $0$ otherwise, lying in
$(L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})) \setminus \{0\}$. -/
@[nolint defsWithUnderscore, expose] noncomputable def vennFun6 (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 then 1 else 0

/-- Definitional unfolding of `vennFun6`. -/
theorem vennFun6_def (x : ℝ) :
    vennFun6 x = if -1 ≤ x ∧ x ≤ 1 then 1 else 0 := rfl

/-- Seventh Venn-diagram witness function $f_7$ from `main.tex:197-201`:
$f_7(x) = 1 / \sqrt{|x|}$ for $-1 \le x \le 1, x \ne 0$, and $1$ otherwise, lying in
$L^1_G(\mathbb{R}) \setminus (L^1(\mathbb{R}) \cup L^\infty(\mathbb{R}))$. -/
@[nolint defsWithUnderscore, expose] noncomputable def vennFun7 (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0 then 1 / Real.sqrt |x| else 1

/-- Definitional unfolding of `vennFun7`. -/
theorem vennFun7_def (x : ℝ) :
    vennFun7 x = if -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0 then 1 / Real.sqrt |x| else 1 := rfl

private lemma notMem_lInftySpace_univ_of_unbounded_near_zero {f : ℝ → ℝ}
    (hbig : ∀ M : ℝ, 0 < M → ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Ioo (0 : ℝ) r, M < |f x|) :
    f ∉ LInftySpace Set.univ := fun hInf ↦ by
  have hMemLp : MemLp f ∞ (volume.restrict Set.univ) := (mem_lInftySpace_iff.mp hInf).2
  set C : ℝ := (eLpNorm f ∞ (volume.restrict Set.univ)).toReal
  have hAE : ∀ᵐ x ∂volume, ‖f x‖ ≤ C := by
    have h1 : ∀ᵐ x ∂volume.restrict Set.univ, ‖f x‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Set.univ)] with x hx
      rw [← eLpNorm_exponent_top hMemLp.aestronglyMeasurable] at hx
      exact ENNReal.toReal_mono hMemLp.eLpNorm_lt_top.ne hx
    rwa [Measure.restrict_univ] at h1
  obtain ⟨r, hr_pos, hr_big⟩ := hbig (max C 0 + 1) (by positivity)
  have hvol_pos : 0 < volume (Set.Ioo (0 : ℝ) r) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr_pos)
  have hnot : volume {x ∈ Set.Ioo (0 : ℝ) r | C < ‖f x‖} = 0 :=
    measure_mono_null (fun x ⟨_, hx⟩ ↦ not_le.mpr hx) (ae_iff.mp hAE)
  have hsub : Set.Ioo (0 : ℝ) r ⊆ {x ∈ Set.Ioo (0 : ℝ) r | C < ‖f x‖} := fun x hx ↦
    ⟨hx, by rw [Real.norm_eq_abs]; linarith [hr_big x hx, le_max_left C 0]⟩
  exact hvol_pos.ne' (measure_mono_null hsub hnot)

private lemma one_div_sqrt_gt_of_mem_Ioo {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Set.Ioo (0 : ℝ) (min 1 (1 / (4 * M ^ 2)))) :
    M < 1 / Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hsqrt_lt : Real.sqrt x < 1 / (2 * M) := by
    have hsq := Real.sqrt_lt_sqrt hx.1.le (hx.2.trans_le (min_le_right _ _))
    rwa [show (1 : ℝ) / (4 * M ^ 2) = (1 / (2 * M)) ^ 2 by rw [div_pow, one_pow, mul_pow]; norm_num,
      Real.sqrt_sq (by positivity)] at hsq
  have hdiv_gt : 2 * M < 1 / Real.sqrt x := by
    rw [← one_div_one_div (2 * M)]; exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  linarith

/-- `vennFun4` belongs to $L^1(\mathbb{R})$. -/
theorem vennFun4_mem_l1Space_univ : vennFun4 ∈ L1Space Set.univ := by
  rw [mem_l1Space_iff_integrableOn, integrableOn_univ]
  let g : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ 1 / Real.sqrt t)
  let gNeg : ℝ → ℝ := (Set.Ioo (-1 : ℝ) 0).indicator (fun t ↦ 1 / Real.sqrt (-t))
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hEq01 : Set.EqOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (fun x ↦ 1 / Real.sqrt x)
      (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx.1.le]; norm_num
  have hg_on : IntegrableOn (fun x : ℝ ↦ 1 / Real.sqrt x) (Set.Ioo (0 : ℝ) 1) volume :=
    hrpow.congr_fun hEq01 measurableSet_Ioo
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg_on
  have hII_pos : IntervalIntegrable (fun x : ℝ ↦ 1 / Real.sqrt x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg_on
  have hII_neg : IntervalIntegrable (fun x : ℝ ↦ 1 / Real.sqrt (-x)) volume (-1) 0 := by
    have h1 := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ ↦ 1 / Real.sqrt x)
      (a := 0) (b := 1)).mp hII_pos
    simpa only [neg_zero] using h1.symm
  have hgNeg_int : Integrable gNeg volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hII_neg)
  have hnull : volume ({(-1 : ℝ), 0, 1} : Set ℝ) = 0 :=
    (Set.Finite.insert (-1 : ℝ) (Set.Finite.insert (0 : ℝ) (Set.finite_singleton 1))).measure_zero
      volume
  refine (hg_int.add hgNeg_int).congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  have hx_ne : x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx
  dsimp only [Pi.add_apply, g, gNeg, vennFun4]
  by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx01, Set.indicator_of_notMem (fun h ↦ by linarith [hx01.1, h.2]),
      add_zero]
    split_ifs with h
    · rw [abs_of_pos hx01.1]
    · exact absurd ⟨by linarith [hx01.1], hx01.2.le, hx_ne.2.1⟩ h
  · by_cases hx10 : x ∈ Set.Ioo (-1 : ℝ) 0
    · rw [Set.indicator_of_notMem hx01, Set.indicator_of_mem hx10, zero_add]
      split_ifs with h
      · rw [abs_of_neg hx10.2]
      · exact absurd ⟨hx10.1.le, by linarith [hx10.2], hx_ne.2.1⟩ h
    · rw [Set.indicator_of_notMem hx01, Set.indicator_of_notMem hx10, add_zero]
      split_ifs with h
      · rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
        · exact absurd ⟨lt_of_le_of_ne h.1 hx_ne.1.symm, hlt⟩ hx10
        · exact absurd ⟨hgt, lt_of_le_of_ne h.2.1 hx_ne.2.2⟩ hx01
      · rfl

/-- `vennFun4` does not belong to $L^\infty(\mathbb{R})$. -/
theorem vennFun4_notMem_lInftySpace_univ : vennFun4 ∉ LInftySpace Set.univ :=
  notMem_lInftySpace_univ_of_unbounded_near_zero fun M hM ↦
    ⟨min 1 (1 / (4 * M ^ 2)), lt_min zero_lt_one (by positivity), fun x hx ↦ by
      rw [vennFun4_def]
      split_ifs with h
      · rw [abs_of_pos hx.1, abs_of_nonneg (by positivity)]
        exact one_div_sqrt_gt_of_mem_Ioo hM hx
      · exact absurd ⟨by linarith [hx.1], (hx.2.trans_le (min_le_left _ _)).le, hx.1.ne'⟩ h⟩

/-- `vennFun5` belongs to $L^\infty(\mathbb{R})$. -/
theorem vennFun5_mem_lInftySpace_univ : vennFun5 ∈ LInftySpace Set.univ :=
  mem_lInftySpace_iff_memLp.mpr (memLp_top_const (1 : ℝ))

/-- `vennFun5` does not belong to $L^1(\mathbb{R})$. -/
theorem vennFun5_notMem_l1Space_univ : vennFun5 ∉ L1Space Set.univ := fun h ↦
  memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.2
    (integrableOn_univ.mp (mem_l1Space_iff.mp h).2)

/-- `vennFun6` is not the zero function. -/
theorem vennFun6_ne_zero : vennFun6 ≠ 0 := fun h ↦ by
  have h0 : vennFun6 0 = 1 := by simp [vennFun6]
  rw [h] at h0; norm_num at h0

/-- `vennFun6` belongs to $L^1(\mathbb{R})$. -/
theorem vennFun6_mem_l1Space_univ : vennFun6 ∈ L1Space Set.univ := by
  have hEq : vennFun6 = (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [vennFun6, Set.indicator_apply, Set.mem_Icc]
  rw [mem_l1Space_iff_integrableOn, integrableOn_univ, hEq]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      aestronglyMeasurable_const 1 (Eventually.of_forall fun _ ↦ by norm_num))

/-- `vennFun6` belongs to $L^\infty(\mathbb{R})$. -/
theorem vennFun6_mem_lInftySpace_univ : vennFun6 ∈ LInftySpace Set.univ := by
  refine mem_lInftySpace_iff_memLp.mpr (memLp_top_of_bound
    (measurable_const.ite measurableSet_Icc measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ ?_))
  dsimp only [vennFun6]; split_ifs <;> norm_num

/-- `vennFun7` belongs to $L^1_G(\mathbb{R})$. -/
theorem vennFun7_mem_l1GSpace_univ : vennFun7 ∈ L1GSpace Set.univ := by
  refine (mem_l1GSpace_iff_exists_l1Space_add_lInftySpace MeasurableSet.univ).mpr ?_
  let h : ℝ → ℝ := fun x ↦ if -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0 then 0 else 1
  have hEqSet : {x : ℝ | -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0} = Set.Icc (-1 : ℝ) 1 \ {0} := by
    ext x; simp [Set.mem_Icc, and_assoc]
  have hset : MeasurableSet {x : ℝ | -1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0} :=
    hEqSet ▸ measurableSet_Icc.diff (measurableSet_singleton 0)
  have hh_mem : h ∈ LInftySpace Set.univ := mem_lInftySpace_iff_memLp.mpr
    (memLp_top_of_bound (measurable_const.ite hset measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by dsimp only [h]; split_ifs <;> norm_num))
  refine ⟨vennFun4, vennFun4_mem_l1Space_univ, h, hh_mem, fun x _ ↦ ?_⟩
  dsimp only [vennFun7, vennFun4, h]; split_ifs <;> ring

/-- `vennFun7` does not belong to $L^1(\mathbb{R})$. -/
theorem vennFun7_notMem_l1Space_univ : vennFun7 ∉ L1Space Set.univ := fun h1 ↦ by
  have hEq : Set.EqOn vennFun7 (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) := fun x hx ↦ by
    have hnot : ¬ (-1 ≤ x ∧ x ≤ 1 ∧ x ≠ 0) := fun h ↦ by linarith [Set.mem_Ioi.mp hx, h.2.1]
    simp [vennFun7, hnot]
  have hInt_one := ((mem_l1Space_iff.mp h1).2.mono_set (Set.subset_univ _)).congr_fun
    hEq measurableSet_Ioi
  exact hInt_one.2.ne (by simp [Real.volume_Ioi])

/-- `vennFun7` does not belong to $L^\infty(\mathbb{R})$. -/
theorem vennFun7_notMem_lInftySpace_univ : vennFun7 ∉ LInftySpace Set.univ :=
  notMem_lInftySpace_univ_of_unbounded_near_zero fun M hM ↦
    ⟨min 1 (1 / (4 * M ^ 2)), lt_min zero_lt_one (by positivity), fun x hx ↦ by
      rw [vennFun7_def]
      split_ifs with h
      · rw [abs_of_pos hx.1, abs_of_nonneg (by positivity)]
        exact one_div_sqrt_gt_of_mem_Ioo hM hx
      · exact absurd ⟨by linarith [hx.1], (hx.2.trans_le (min_le_left _ _)).le, hx.1.ne'⟩ h⟩

/-- Strict inclusion $L^1(\mathbb{R}) \subsetneq L^1_G(\mathbb{R})$, witnessed by `vennFun5`. -/
theorem l1Space_ssubset_l1GSpace_univ : L1Space Set.univ ⊂ L1GSpace Set.univ :=
  ⟨l1Space_subset_l1GSpace, Set.not_subset.mpr
    ⟨vennFun5, lInftySpace_subset_l1GSpace MeasurableSet.univ vennFun5_mem_lInftySpace_univ,
      vennFun5_notMem_l1Space_univ⟩⟩

/-- Strict inclusion $L^\infty(\mathbb{R}) \subsetneq L^1_G(\mathbb{R})$, witnessed by
`vennFun4`. -/
theorem lInftySpace_ssubset_l1GSpace_univ : LInftySpace Set.univ ⊂ L1GSpace Set.univ :=
  ⟨lInftySpace_subset_l1GSpace MeasurableSet.univ, Set.not_subset.mpr
    ⟨vennFun4, l1Space_subset_l1GSpace vennFun4_mem_l1Space_univ,
      vennFun4_notMem_lInftySpace_univ⟩⟩

/-- Incomparability: $L^1(\mathbb{R}) \nsubseteq L^\infty(\mathbb{R})$, witnessed by `vennFun4`. -/
theorem l1Space_not_subset_lInftySpace_univ : ¬ (L1Space Set.univ ⊆ LInftySpace Set.univ) :=
  fun hsub ↦ vennFun4_notMem_lInftySpace_univ (hsub vennFun4_mem_l1Space_univ)

/-- Incomparability: $L^\infty(\mathbb{R}) \nsubseteq L^1(\mathbb{R})$, witnessed by `vennFun5`. -/
theorem lInftySpace_not_subset_l1Space_univ : ¬ (LInftySpace Set.univ ⊆ L1Space Set.univ) :=
  fun hsub ↦ vennFun5_notMem_l1Space_univ (hsub vennFun5_mem_lInftySpace_univ)

/-- Strict inclusion $L^1(\mathbb{R}) \cup L^\infty(\mathbb{R}) \subsetneq L^1_G(\mathbb{R})$,
witnessed by `vennFun7`. -/
theorem l1Space_union_lInftySpace_ssubset_l1GSpace_univ :
    L1Space Set.univ ∪ LInftySpace Set.univ ⊂ L1GSpace Set.univ :=
  ⟨Set.union_subset l1Space_subset_l1GSpace (lInftySpace_subset_l1GSpace MeasurableSet.univ),
   Set.not_subset.mpr ⟨vennFun7, vennFun7_mem_l1GSpace_univ,
     fun h ↦ h.elim vennFun7_notMem_l1Space_univ vennFun7_notMem_lInftySpace_univ⟩⟩

/-- Strict inclusion $L^1_G(\mathbb{R}) \subsetneq L^1_{\mathrm{loc}}(\mathbb{R}) \cap
L^1_H(\mathbb{R})$, witnessed by `vennFun2`. -/
theorem l1GSpace_ssubset_l1LocSpace_inter_l1HSpace_univ :
    L1GSpace Set.univ ⊂ L1LocSpace Set.univ ∩ L1HSpace Set.univ :=
  ⟨l1GSpace_subset_l1LocSpace_inter_l1HSpace MeasurableSet.univ,
   Set.not_subset.mpr ⟨vennFun2, ⟨vennFun2_mem_l1LocSpace_univ, vennFun2_mem_l1HSpace_univ⟩,
     vennFun2_notMem_l1GSpace_univ⟩⟩

/-- Incomparability: $L^1_{\mathrm{loc}}(\mathbb{R}) \nsubseteq L^1_H(\mathbb{R})$, witnessed by
`vennFun1`. -/
theorem l1LocSpace_not_subset_l1HSpace_univ : ¬ (L1LocSpace Set.univ ⊆ L1HSpace Set.univ) :=
  fun hsub ↦ vennFun1_notMem_l1HSpace_univ (hsub vennFun1_mem_l1LocSpace_univ)

/-- Incomparability: $L^1_H(\mathbb{R}) \nsubseteq L^1_{\mathrm{loc}}(\mathbb{R})$, witnessed by
`vennFun3`. -/
theorem l1HSpace_not_subset_l1LocSpace_univ : ¬ (L1HSpace Set.univ ⊆ L1LocSpace Set.univ) :=
  fun hsub ↦ vennFun3_notMem_l1LocSpace_univ (hsub vennFun3_mem_l1HSpace_univ)

/-- Explicit joint non-vacuity function on $\mathbb{R}$:
$f(x) = x + 2\sqrt{\max(0, \min(x, 1))}$. -/
@[nolint defsWithUnderscore, expose] noncomputable def jointNonvacuityFun (x : ℝ) : ℝ :=
  x + 2 * Real.sqrt (max 0 (min x 1))

/-- Definitional unfolding of `jointNonvacuityFun`. -/
theorem jointNonvacuityFun_def (x : ℝ) :
    jointNonvacuityFun x = x + 2 * Real.sqrt (max 0 (min x 1)) := rfl

private lemma clamp01_lipschitz :
    ∀ x y : ℝ, |max (0 : ℝ) (min y 1) - max 0 (min x 1)| ≤ |y - x| := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (max 0 (min y 1)), abs_sub_comm y x]; exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  simp only [max_def, min_def, abs_le]; split_ifs <;> constructor <;> linarith

/-- `jointNonvacuityFun` belongs to $AC(\mathbb{R})$. -/
theorem jointNonvacuityFun_mem_acSpace_univ : jointNonvacuityFun ∈ ACSpace Set.univ := by
  have hsqrt_ac : AbsolutelyContinuousOn (fun t : ℝ ↦ 2 * Real.sqrt t) (Set.Icc 0 1) := by
    rw [absolutelyContinuousOn_Icc_iff zero_le_one]
    exact (Real.absolutelyContinuousOnInterval_sqrt 0 1).const_mul 2
  have hclamp_ac :
      AbsolutelyContinuousOn (fun x : ℝ ↦ 2 * Real.sqrt (max 0 (min x 1))) Set.univ := by
    rw [absolutelyContinuousOn_iff_strict_Ioo]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := absolutelyContinuousOn_iff_Ioo.mp hsqrt_ac ε hε
    refine ⟨δ, hδ, fun n a b hab hdisj hsum ↦ ?_⟩
    let c : ℝ → ℝ := fun t ↦ max 0 (min t 1)
    have hc_mono : Monotone c := fun u v huv ↦ max_le_max le_rfl (min_le_min huv le_rfl)
    have hc_mem : ∀ t : ℝ, c t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    have hdisj' :
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (fun i ↦ Set.Ioo (c (a i)) (c (b i))) := by
      intro i hi j hj hij
      have hi' := hab i (Finset.mem_range.mp hi); have hj' := hab j (Finset.mem_range.mp hj)
      have hsep : b i ≤ a j ∨ b j ≤ a i := by
        by_contra hnot; push Not at hnot
        have hlt : max (a i) (a j) < min (b i) (b j) :=
          lt_min (max_lt hi'.1 hnot.1) (max_lt hnot.2 hj'.1)
        let mid := (max (a i) (a j) + min (b i) (b j)) / 2
        have h1 : max (a i) (a j) < mid := by dsimp only [mid]; linarith
        have h2 : mid < min (b i) (b j) := by dsimp only [mid]; linarith
        exact Set.disjoint_left.mp (hdisj hi hj hij)
          ⟨(le_max_left (a i) (a j)).trans_lt h1, h2.trans_le (min_le_left (b i) (b j))⟩
          ⟨(le_max_right (a i) (a j)).trans_lt h1, h2.trans_le (min_le_right (b i) (b j))⟩
      rcases hsep with h1 | h2
      · exact Set.disjoint_left.mpr fun x hxi hxj ↦ by linarith [hxi.2, hxj.1, hc_mono h1]
      · exact Set.disjoint_left.mpr fun x hxi hxj ↦ by linarith [hxi.1, hxj.2, hc_mono h2]
    have hsum' : ∑ i ∈ Finset.range n, (c (b i) - c (a i)) < δ := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi ↦ ?_) hsum
      have hi' := (hab i (Finset.mem_range.mp hi)).1.le
      have hsub := clamp01_lipschitz (a i) (b i)
      rwa [abs_of_nonneg (sub_nonneg.mpr (hc_mono hi')), abs_of_nonneg (sub_nonneg.mpr hi')] at hsub
    exact hstep n (fun i ↦ c (a i)) (fun i ↦ c (b i))
      (fun i hi ↦ ⟨hc_mono (hab i hi).1.le, hc_mem _, hc_mem _⟩) hdisj' hsum'
  exact (mem_acSpace_iff_absolutelyContinuousOn ordConnected_univ).mpr
    (((absolutelyContinuousOn_id Set.univ).add hclamp_ac).congr fun _ _ ↦ rfl)

/-- `jointNonvacuityFun` belongs to $AC_{\mathrm{loc}}(\mathbb{R})$. -/
theorem jointNonvacuityFun_mem_acLocSpace_univ : jointNonvacuityFun ∈ ACLocSpace Set.univ :=
  acSpace_subset_acLocSpace ordConnected_univ jointNonvacuityFun_mem_acSpace_univ

/-- `deriv jointNonvacuityFun` belongs to $L^1_G(\mathbb{R})$. -/
theorem deriv_jointNonvacuityFun_mem_l1GSpace_univ :
    deriv jointNonvacuityFun ∈ L1GSpace Set.univ :=
  (mem_acSpace_univ_iff.mp jointNonvacuityFun_mem_acSpace_univ).2

private lemma deriv_jointNonvacuityFun_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv jointNonvacuityFun x = 1 + 1 / Real.sqrt x := by
  have heq : 1 + 2 * (1 / (2 * Real.sqrt x)) = 1 + 1 / Real.sqrt x := by
    field_simp [(Real.sqrt_pos.mpr hx.1).ne']
  have hderiv : HasDerivAt (fun t : ℝ ↦ t + 2 * Real.sqrt t) (1 + 1 / Real.sqrt x) x := by
    have h1 := (hasDerivAt_id x).add ((Real.hasDerivAt_sqrt hx.1.ne').const_mul 2)
    rwa [heq] at h1
  refine (hderiv.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  rw [jointNonvacuityFun_def, min_eq_left ht.2.le, max_eq_right ht.1.le]

private lemma deriv_jointNonvacuityFun_Ioi {x : ℝ} (hx : x ∈ Set.Ioi (1 : ℝ)) :
    deriv jointNonvacuityFun x = 1 := by
  refine ((by simpa using (hasDerivAt_id x).add_const (2 * (1 : ℝ)) :
      HasDerivAt (fun t : ℝ ↦ t + 2 * (1 : ℝ)) 1 x).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  rw [jointNonvacuityFun_def, min_eq_right (Set.mem_Ioi.mp ht).le, max_eq_right zero_le_one]
  norm_num

/-- `deriv jointNonvacuityFun` does not belong to $L^1(\mathbb{R})$ since it equals `1` on
$(1, \infty)$. -/
theorem deriv_jointNonvacuityFun_notMem_l1Space_univ :
    deriv jointNonvacuityFun ∉ L1Space Set.univ := fun h1 ↦ by
  have hInt_one := ((mem_l1Space_iff.mp h1).2.mono_set (Set.subset_univ _)).congr_fun
    (fun _ hx ↦ deriv_jointNonvacuityFun_Ioi hx) measurableSet_Ioi
  exact hInt_one.2.ne (by simp [Real.volume_Ioi])

/-- `deriv jointNonvacuityFun` does not belong to $L^\infty(\mathbb{R})$ since it equals
$1 + 1 / \sqrt{x}$ on $(0, 1)$. -/
theorem deriv_jointNonvacuityFun_notMem_lInftySpace_univ :
    deriv jointNonvacuityFun ∉ LInftySpace Set.univ :=
  notMem_lInftySpace_univ_of_unbounded_near_zero fun M hM ↦
    ⟨min 1 (1 / (4 * M ^ 2)), lt_min zero_lt_one (by positivity), fun x hx ↦ by
      rw [deriv_jointNonvacuityFun_Ioo ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩,
        abs_of_pos (by positivity)]
      linarith [one_div_sqrt_gt_of_mem_Ioo hM hx]⟩

/-- Joint non-vacuity witness on $\mathbb{R}$: `jointNonvacuityFun` satisfies both sides of
`mem_acSpace_univ_iff` (`∈ ACSpace Set.univ`, `∈ ACLocSpace Set.univ`, `deriv ∈ L1GSpace Set.univ`)
while its derivative lies strictly outside $L^1(\mathbb{R}) \cup L^\infty(\mathbb{R})$. -/
theorem joint_nonvacuity_example_univ :
    jointNonvacuityFun ∈ ACSpace Set.univ ∧
      jointNonvacuityFun ∈ ACLocSpace Set.univ ∧
      deriv jointNonvacuityFun ∈ L1GSpace Set.univ ∧
      deriv jointNonvacuityFun ∉ L1Space Set.univ ∧
      deriv jointNonvacuityFun ∉ LInftySpace Set.univ :=
  ⟨jointNonvacuityFun_mem_acSpace_univ, jointNonvacuityFun_mem_acLocSpace_univ,
   deriv_jointNonvacuityFun_mem_l1GSpace_univ, deriv_jointNonvacuityFun_notMem_l1Space_univ,
   deriv_jointNonvacuityFun_notMem_lInftySpace_univ⟩

/-- Strict inclusion $L^1_G(\mathbb{R}) \subsetneq L^1_{\mathrm{loc}}(\mathbb{R})$, witnessed by
`vennFun1`. -/
theorem l1GSpace_ssubset_l1LocSpace_univ : L1GSpace Set.univ ⊂ L1LocSpace Set.univ :=
  ⟨l1GSpace_subset_l1LocSpace MeasurableSet.univ,
   Set.not_subset.mpr ⟨vennFun1, vennFun1_mem_l1LocSpace_univ, vennFun1_notMem_l1GSpace_univ⟩⟩

/-- Strict inclusion $L^1_G(\mathbb{R}) \subsetneq L^1_H(\mathbb{R})$, witnessed by `vennFun3`. -/
theorem l1GSpace_ssubset_l1HSpace_univ : L1GSpace Set.univ ⊂ L1HSpace Set.univ :=
  ⟨l1GSpace_subset_l1HSpace ordConnected_univ,
   Set.not_subset.mpr ⟨vennFun3, vennFun3_mem_l1HSpace_univ, vennFun3_notMem_l1GSpace_univ⟩⟩

/-- Nontriviality of the overlap $L^1(\mathbb{R}) \cap L^\infty(\mathbb{R})$ in the Venn diagram,
witnessed by `vennFun6`. -/
theorem l1Space_inter_lInftySpace_nontrivial :
    ∃ f : ℝ → ℝ, f ≠ 0 ∧ f ∈ L1Space Set.univ ∩ LInftySpace Set.univ :=
  ⟨vennFun6, vennFun6_ne_zero, vennFun6_mem_l1Space_univ, vennFun6_mem_lInftySpace_univ⟩

/-- Disproof of the abstract remark describing $L^1_G(\mathbb{R})$ as a subspace of
$L^1(\mathbb{R})$: $L^1_G(\mathbb{R}) \nsubseteq L^1(\mathbb{R})$ (while $L^1(\mathbb{R})
\subsetneq L^1_G(\mathbb{R}) \subsetneq L^1_{\mathrm{loc}}(\mathbb{R})$). -/
theorem not_l1GSpace_subset_l1Space_univ : ¬ (L1GSpace Set.univ ⊆ L1Space Set.univ) :=
  l1Space_ssubset_l1GSpace_univ.2

/-- Disproof of the abstract remark claiming that $f' \in L^1_{\mathrm{loc}}([a, b])$ alone
characterizes $f \in AC([a, b])$: the Cantor function is continuous with derivative `0` almost
everywhere (hence in $L^1_{\mathrm{loc}}([0, 1])$), yet fails to be absolutely continuous on
$[0, 1]$. -/
theorem cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc :
    Continuous TauCeti.cantorFunction ∧
      deriv TauCeti.cantorFunction ∈ L1LocSpace (Set.Icc 0 1) ∧
      TauCeti.cantorFunction ∉ ACSpace (Set.Icc 0 1) :=
  ⟨TauCeti.continuous_cantorFunction, mem_l1LocSpace_iff_locallyIntegrableOn.mpr
    (((locallyIntegrable_const (0 : ℝ)).congr
      (TauCeti.ae_hasDerivAt_cantorFunction.mono fun _ hx ↦ hx.deriv.symm)).locallyIntegrableOn _),
   fun hAC ↦ TauCeti.not_absolutelyContinuousOnInterval_cantorFunction
     ((mem_acSpace_Icc_iff zero_le_one).mp hAC)⟩

end SpaceClassification

end Papers.arxiv_2510_20843
