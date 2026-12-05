module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Banerjee, "Necessary Aand Sufficient
   Characterization Of Absolutely Continuous Functions Defined Over Unbounded Intervals",
   arXiv:2510.20843, https://arxiv.org/abs/2510.20843. Original paper copyright (c) 2025 the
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
classification from Gourav Banerjee's *Necessary and Sufficient Characterization of Absolutely
Continuous functions defined over unbounded intervals* (`arXiv:2510.20843`).

## Main declarations

- **Paper function spaces on `I : Set ℝ`**:
  `L1GSpace`, `ACSpace`, `ACLocSpace`, and `L1HSpace`, together with `_def` / `mem_*_iff` lemmas,
  unconditional measurability of `I.domRestrict f` for locally AC functions and `I.domRestrict
  (derivWithin f I)` on any interval (`I.OrdConnected`), bridges to `AbsolutelyContinuousOn`,
  `LocallyAbsolutelyContinuousOn`, `MemFiniteMeasureIntegrableOn`, and `MemSuperlevelFiniteOn`,
  and intrinsic `derivWithin` compatibility.
- **Section 1 (Introduction)**:
  `absolutelyContinuousOnInterval_iff_Ioo`, `mem_acSpace_Icc_iff_Ioo`,
  `acSpace_Icc_ae_differentiable_and_ftc`, `indefiniteIntegral_mem_acSpace_Icc`,
  `mem_acSpace_Icc_iff_exists_integrableOn`, `id_mem_acSpace_univ_and_deriv_not_integrable`,
  `acSpace_subset_acLocSpace`, `deriv_locallyIntegrableOn_of_mem_acSpace`, and
  `periodicSqrt_mem_acLocSpace_and_notMem_acSpace`.
- **Sections 3–4 (Theorem 1 and application)**:
  `mem_acSpace_iff_acLoc_and_deriv`, `mem_acSpace_iff_derivWithin`, `mem_acSpace_univ_iff`,
  `periodicSqrt_mem_acLocSpace_univ`, `deriv_periodicSqrt_notMem_l1GSpace_univ`, and
  `periodicSqrt_notMem_acSpace_univ_via_l1GSpace`.
- **Theorem 2 and Section 5 application**:
  `l1GSpace_subset_l1HSpace_of_measurableSet`, `l1GSpace_subset_l1HSpace`,
  `l1GSpace_ssubset_l1HSpace_univ`, `compl_l1HSpace_subset_compl_l1GSpace`,
  `deriv_mem_l1HSpace_of_mem_acSpace`, `derivWithin_mem_l1HSpace_of_mem_acSpace`,
  `deriv_periodicSqrt_notMem_l1HSpace_univ`, and `periodicSqrt_notMem_acSpace_univ_via_l1HSpace`.
- **Section 6 (Classification of spaces and Venn diagram)**:
  `L1Space`, `LInftySpace`, `L1LocSpace`, `mem_l1GSpace_iff_exists_l1Space_add_lInftySpace`,
  `vennFun1`, `vennFun2`, `vennFun3` with their exact region memberships, all strict inclusions
  (`⊂`) and incomparabilities depicted in the Venn diagram on $\mathbb{R}$, the nontriviality
  witness `l1Space_inter_lInftySpace_nontrivial`, the joint non-vacuity witness
  `jointNonvacuityFun` / `joint_nonvacuity_example_univ`, and the abstract-discrepancy
  counterexamples `not_l1GSpace_subset_l1Space_univ` and
  `cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc`.

## Source correspondence

Corresponds to `arXiv:2510.20843` (`main.tex`):
- Definitions (lines 28–43): `L1GSpace`, `ACSpace`, `ACLocSpace`, `L1HSpace`.
- Section 1 (lines 47–83): compact-interval open-subinterval AC characterization, classical
  Lebesgue Fundamental Theorem of Calculus, and motivating unbounded-interval remarks.
- Sections 3–4 (lines 147–338): Theorem 1 (`mem_acSpace_univ_iff`,
  `mem_acSpace_iff_acLoc_and_deriv`, `mem_acSpace_iff_derivWithin`) and the `periodicSqrt`
  application.
- Theorem 2 and Section 5 (lines 342–395): $L^1_G(\mathbb{I}) \subset L^1_H(\mathbb{I})$ and
  the `periodicSqrt` superlevel application.
- Section 6 (lines 396–433): `L1Space`, `LInftySpace`, `L1LocSpace`, `vennFun1`, `vennFun2`,
  `vennFun3`, and the complete Venn-diagram inclusions and separations on $\mathbb{R}$.

## Formalization Notes

- Abstract (`main.tex:18`): states that Lebesgue's Fundamental Theorem of Calculus characterizes
  absolute continuity on `[a, b]` simply by the derivative belonging to
  $L^1_{\mathrm{loc}}([a, b])$, omitting the integral representation
  $f(x) = f(a) + \int_a^x f'(t)\,dt$ (given accurately in Section 1, `main.tex:55-72`).
  Counterexample: `cantorFunction_deriv_mem_l1LocSpace_and_notMem_acSpace_Icc`; sharp statement:
  `mem_acSpace_Icc_iff_exists_integrableOn`.
- Abstract (`main.tex:21`): describes $L^1_G(\mathbb{R})$ as "a strict subspace of
  $L^1(\mathbb{R})$", whereas $L^1(\mathbb{R}) \subsetneq L^1_G(\mathbb{R}) \subsetneq
  L^1_{\mathrm{loc}}(\mathbb{R})$ (as stated in Section 1, `main.tex:77`, and shown in Section 6).
  Counterexample: `not_l1GSpace_subset_l1Space_univ`; sharp inclusions:
  `l1Space_ssubset_l1GSpace_univ`, `l1GSpace_ssubset_l1LocSpace_univ`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20843

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Interval

/-! ### 1. Paper Function Spaces, Measurability, and Bridges on Intervals -/

section PaperSpaces

/-- The generalized integrable space $L^1_G(\mathbb{I})$ from `arXiv:2510.20843`: functions
$f \colon \mathbb{R} \to \mathbb{R}$ whose domain restriction to $I$ is measurable and satisfy
$\int_K |f| < \infty$ for every measurable subset $K \subseteq I$ of finite Lebesgue measure. -/
def L1GSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧
    ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ I → volume K < ∞ →
      (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞}

/-- Definitional unfolding of `L1GSpace`. -/
theorem l1GSpace_def (I : Set ℝ) :
    L1GSpace I =
      {f | Measurable (I.domRestrict f) ∧
        ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ I → volume K < ∞ →
          (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞} :=
  rfl

/-- Membership characterization for `L1GSpace`. -/
@[simp]
theorem mem_l1GSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1GSpace I ↔
      Measurable (I.domRestrict f) ∧
        ∀ ⦃K : Set ℝ⦄, MeasurableSet K → K ⊆ I → volume K < ∞ →
          (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞ :=
  Iff.rfl

/-- The globally absolutely continuous function space $AC(\mathbb{I})$ from `arXiv:2510.20843`:
functions measurable on $I$ that are globally absolutely continuous on $I$. -/
def ACSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧ AbsolutelyContinuousOn f I}

/-- Definitional unfolding of `ACSpace`. -/
theorem acSpace_def (I : Set ℝ) :
    ACSpace I = {f | Measurable (I.domRestrict f) ∧ AbsolutelyContinuousOn f I} :=
  rfl

/-- Membership characterization for `ACSpace`. -/
@[simp]
theorem mem_acSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ ACSpace I ↔ Measurable (I.domRestrict f) ∧ AbsolutelyContinuousOn f I :=
  Iff.rfl

/-- The locally absolutely continuous function space $AC_{\mathrm{loc}}(\mathbb{I})$ from
`arXiv:2510.20843`: functions measurable on $I$ that are globally absolutely continuous on every
compact subset $K \subseteq I$. -/
def ACLocSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧
    ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K}

/-- Definitional unfolding of `ACLocSpace`. -/
theorem acLocSpace_def (I : Set ℝ) :
    ACLocSpace I =
      {f | Measurable (I.domRestrict f) ∧
        ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K} :=
  rfl

/-- Membership characterization for `ACLocSpace`. -/
@[simp]
theorem mem_acLocSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ ACLocSpace I ↔
      Measurable (I.domRestrict f) ∧
        ∀ ⦃K : Set ℝ⦄, IsCompact K → K ⊆ I → AbsolutelyContinuousOn f K :=
  Iff.rfl

/-- The superlevel-finite space $L^1_H(\mathbb{I})$ from `arXiv:2510.20843`: functions measurable
on $I$ admitting $M > 0$ such that $\mu(\{x \in I \mid M \le |f(x)|\}) < \infty$. -/
def L1HSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧
    ∃ M : ℝ, 0 < M ∧ volume {x ∈ I | M ≤ |f x|} < ∞}

/-- Definitional unfolding of `L1HSpace`. -/
theorem l1HSpace_def (I : Set ℝ) :
    L1HSpace I =
      {f | Measurable (I.domRestrict f) ∧
        ∃ M : ℝ, 0 < M ∧ volume {x ∈ I | M ≤ |f x|} < ∞} :=
  rfl

/-- Membership characterization for `L1HSpace`. -/
@[simp]
theorem mem_l1HSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1HSpace I ↔
      Measurable (I.domRestrict f) ∧
        ∃ M : ℝ, 0 < M ∧ volume {x ∈ I | M ≤ |f x|} < ∞ :=
  Iff.rfl

/-- The boundary `I \ interior I` of an order-connected subset `I ⊆ ℝ` is finite (at most two
points). -/
private lemma finite_sdiff_interior_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    (I \ interior I).Finite := by
  by_cases hne : (I \ interior I).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub_lt : Set.Subsingleton {y ∈ I \ interior I | y < x₀} := by
      intro y hy z hz
      by_contra hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · refine hz.1.2 (mem_interior.mpr ⟨Set.Ioo y x₀, ?_, isOpen_Ioo, ⟨hlt, hz.2⟩⟩)
        exact Set.Ioo_subset_Icc_self.trans (hI.out hy.1.1 hx₀.1)
      · exact hyz heq
      · refine hy.1.2 (mem_interior.mpr ⟨Set.Ioo z x₀, ?_, isOpen_Ioo, ⟨hgt, hy.2⟩⟩)
        exact Set.Ioo_subset_Icc_self.trans (hI.out hz.1.1 hx₀.1)
    have hsub_gt : Set.Subsingleton {y ∈ I \ interior I | x₀ < y} := by
      intro y hy z hz
      by_contra hyz
      rcases lt_trichotomy y z with hlt | heq | hgt
      · refine hy.1.2 (mem_interior.mpr ⟨Set.Ioo x₀ z, ?_, isOpen_Ioo, ⟨hy.2, hlt⟩⟩)
        exact Set.Ioo_subset_Icc_self.trans (hI.out hx₀.1 hz.1.1)
      · exact hyz heq
      · refine hz.1.2 (mem_interior.mpr ⟨Set.Ioo x₀ y, ?_, isOpen_Ioo, ⟨hz.2, hgt⟩⟩)
        exact Set.Ioo_subset_Icc_self.trans (hI.out hx₀.1 hy.1.1)
    have hcov : I \ interior I ⊆
        ({x₀} ∪ {y ∈ I \ interior I | y < x₀}) ∪ {y ∈ I \ interior I | x₀ < y} := by
      intro y hy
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
    ext x
    exact ⟨fun hx ↦ ⟨x.2, hx⟩, fun hx ↦ hx.2⟩
  have hB_fin : B.Finite := by
    rw [hB_eq]
    exact (finite_sdiff_interior_of_ordConnected hI).preimage Subtype.val_injective.injOn
  refine measurable_of_measurable_on_compl_finite B hB_fin ?_
  let ι : (Bᶜ : Set I) → interior I := fun x ↦ ⟨x.1.1, not_not.mp x.2⟩
  have hι_cont : Continuous ι :=
    Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
      (fun x ↦ not_not.mp x.2)
  have hcont_int : ContinuousOn f (interior I) :=
    (hf.mono interior_subset).continuousOn isOpen_interior
  have hmeas_int : Measurable ((interior I).domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.mp hcont_int).measurable
  have hcomp : Bᶜ.domRestrict (I.domRestrict f) = (interior I).domRestrict f ∘ ι := rfl
  rw [hcomp]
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
   fun hf ↦ mem_acSpace_iff.mpr ⟨measurable_domRestrict_of_absolutelyContinuousOn hI hf, hf⟩⟩

/-- On any interval `I ⊆ ℝ` (`I.OrdConnected`), membership in `ACLocSpace I` coincides with
`LocallyAbsolutelyContinuousOn f I`. -/
theorem mem_acLocSpace_iff_locallyAbsolutelyContinuousOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) :
    f ∈ ACLocSpace I ↔ LocallyAbsolutelyContinuousOn f I := by
  rw [mem_acLocSpace_iff, ← locallyAbsolutelyContinuousOn_iff_forall_isCompact hI]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨measurable_domRestrict_of_locallyAbsolutelyContinuousOn hI h, h⟩⟩

/-- Every function in `L1GSpace I` on a measurable set `I` belongs to
`MemFiniteMeasureIntegrableOn f I volume`. -/
theorem memFiniteMeasureIntegrableOn_of_mem_l1GSpace {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : f ∈ L1GSpace I) :
    MemFiniteMeasureIntegrableOn f I volume := by
  obtain ⟨hf_meas, hf_int⟩ := mem_l1GSpace_iff.mp hf
  have hAE_I : AEStronglyMeasurable f (volume.restrict I) :=
    (aemeasurable_restrict_of_measurable_subtype hI hf_meas).aestronglyMeasurable
  rw [memFiniteMeasureIntegrableOn_iff]
  refine ⟨hAE_I, fun K hK hKI hK_fin ↦ ?_⟩
  refine ⟨hAE_I.mono_measure (Measure.restrict_mono hKI le_rfl), ?_⟩
  have hlt := hf_int hK hKI hK_fin
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hlt

/-- Bridge between `L1GSpace I` and `MemFiniteMeasureIntegrableOn f I volume` on any measurable
set `I ⊆ ℝ`. -/
theorem mem_l1GSpace_iff_memFiniteMeasureIntegrableOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) :
    f ∈ L1GSpace I ↔ Measurable (I.domRestrict f) ∧ MemFiniteMeasureIntegrableOn f I volume := by
  constructor
  · intro hf
    exact ⟨(mem_l1GSpace_iff.mp hf).1, memFiniteMeasureIntegrableOn_of_mem_l1GSpace hI hf⟩
  · rintro ⟨hf_meas, hf_G⟩
    refine mem_l1GSpace_iff.mpr ⟨hf_meas, fun K hK hKI hK_fin ↦ ?_⟩
    have hfin := ((memFiniteMeasureIntegrableOn_iff.mp hf_G).2 hK hKI hK_fin).2
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin

/-- For a globally Borel-measurable function `f : ℝ → ℝ` and measurable set `I`, membership in
`L1GSpace I` coincides with `MemFiniteMeasureIntegrableOn f I volume`. -/
theorem mem_l1GSpace_of_measurable {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : Measurable f) :
    f ∈ L1GSpace I ↔ MemFiniteMeasureIntegrableOn f I volume := by
  rw [mem_l1GSpace_iff_memFiniteMeasureIntegrableOn hI]
  exact and_iff_right (hf.comp measurable_subtype_coe)

/-- On any measurable set `I ⊆ ℝ`, `deriv f ∈ L1GSpace I` is equivalent to
`MemFiniteMeasureIntegrableOn (deriv f) I volume`. -/
theorem deriv_mem_l1GSpace_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I) :
    deriv f ∈ L1GSpace I ↔ MemFiniteMeasureIntegrableOn (deriv f) I volume :=
  mem_l1GSpace_of_measurable hI (measurable_deriv f)

/-- On a measurable set `I`, every `f ∈ L1GSpace I` has finite absolute integral even over
arbitrary Lebesgue subsets `K ⊆ I` of finite measure. -/
theorem lintegral_abs_lt_top_of_mem_l1GSpace_of_lt_top {f : ℝ → ℝ} {I K : Set ℝ}
    (hI : MeasurableSet I) (hf : f ∈ L1GSpace I) (hKI : K ⊆ I) (hK : volume K < ∞) :
    (∫⁻ x in K, ENNReal.ofReal |f x|) < ∞ := by
  have hInt := (memFiniteMeasureIntegrableOn_of_mem_l1GSpace hI hf).integrableOn_of_lt_top
    hI hKI hK
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hInt.2

/-- Every function in `L1HSpace I` on a measurable set `I` belongs to
`MemSuperlevelFiniteOn f I volume`. -/
theorem memSuperlevelFiniteOn_of_mem_l1HSpace {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : f ∈ L1HSpace I) :
    MemSuperlevelFiniteOn f I volume := by
  obtain ⟨hf_meas, M, hM_pos, hM_fin⟩ := mem_l1HSpace_iff.mp hf
  have hAE_I : AEStronglyMeasurable f (volume.restrict I) :=
    (aemeasurable_restrict_of_measurable_subtype hI hf_meas).aestronglyMeasurable
  refine memSuperlevelFiniteOn_iff.mpr ⟨hAE_I, M, hM_pos, ?_⟩
  simpa only [Real.norm_eq_abs] using hM_fin

/-- Bridge between `L1HSpace I` and `MemSuperlevelFiniteOn f I volume` on any measurable
set `I ⊆ ℝ`. -/
theorem mem_l1HSpace_iff_memSuperlevelFiniteOn {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) :
    f ∈ L1HSpace I ↔ Measurable (I.domRestrict f) ∧ MemSuperlevelFiniteOn f I volume := by
  constructor
  · intro hf
    exact ⟨(mem_l1HSpace_iff.mp hf).1, memSuperlevelFiniteOn_of_mem_l1HSpace hI hf⟩
  · rintro ⟨hf_meas, hf_H⟩
    obtain ⟨_, M, hM_pos, hM_fin⟩ := memSuperlevelFiniteOn_iff.mp hf_H
    refine mem_l1HSpace_iff.mpr ⟨hf_meas, M, hM_pos, ?_⟩
    simpa only [Real.norm_eq_abs] using hM_fin

/-- For a globally Borel-measurable function `f : ℝ → ℝ` and measurable set `I`, membership in
`L1HSpace I` coincides with `MemSuperlevelFiniteOn f I volume`. -/
theorem mem_l1HSpace_of_measurable {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : Measurable f) :
    f ∈ L1HSpace I ↔ MemSuperlevelFiniteOn f I volume := by
  rw [mem_l1HSpace_iff_memSuperlevelFiniteOn hI]
  exact and_iff_right (hf.comp measurable_subtype_coe)

/-- On any measurable set `I ⊆ ℝ`, `deriv f ∈ L1HSpace I` is equivalent to
`MemSuperlevelFiniteOn (deriv f) I volume`. -/
theorem deriv_mem_l1HSpace_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : MeasurableSet I) :
    deriv f ∈ L1HSpace I ↔ MemSuperlevelFiniteOn (deriv f) I volume :=
  mem_l1HSpace_of_measurable hI (measurable_deriv f)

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
  exact and_iff_right (measurable_domRestrict_derivWithin hI)

/-- On any interval `I ⊆ ℝ`, `derivWithin f I ∈ L1HSpace I ↔ deriv f ∈ L1HSpace I`. -/
theorem derivWithin_mem_l1HSpace_iff {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected) :
    derivWithin f I ∈ L1HSpace I ↔ deriv f ∈ L1HSpace I := by
  rw [mem_l1HSpace_iff_memSuperlevelFiniteOn hI.measurableSet,
    deriv_mem_l1HSpace_iff hI.measurableSet,
    memSuperlevelFiniteOn_congr_ae hI.measurableSet.nullMeasurableSet
      (derivWithin_ae_eq_deriv_of_ordConnected f hI)]
  exact and_iff_right (measurable_domRestrict_derivWithin hI)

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
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hstep⟩ := h ε hε
    exact ⟨δ, hδ, fun n x y hxy hdisj hsum ↦ hdist n x y ▸ hstep n x y hxy hdisj hsum⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hstep⟩ := h ε hε
    exact ⟨δ, hδ, fun n x y hxy hdisj hsum ↦ hdist n x y ▸ hstep n x y hxy hdisj hsum⟩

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
  have hf_ac : AbsolutelyContinuousOn f (Set.Icc a b) :=
    (mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mp hf
  have hf_aci : AbsolutelyContinuousOnInterval f a b :=
    (absolutelyContinuousOn_Icc_iff hab).mp hf_ac
  refine ⟨hf_ac.locallyAbsolutelyContinuousOn.ae_differentiableAt ordConnected_Icc, ?_, ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_aci.intervalIntegrable_deriv
  · exact fun x hx ↦ hf_ac.eq_add_integral_deriv ordConnected_Icc ⟨le_rfl, hab⟩ hx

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
  have hint : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have hF_aci : AbsolutelyContinuousOnInterval F a b :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hF_ac : AbsolutelyContinuousOn F (Set.Icc a b) :=
    (absolutelyContinuousOn_Icc_iff hab).mpr hF_aci
  have hF_mem : F ∈ ACSpace (Set.Icc a b) :=
    (mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mpr hF_ac
  have hderiv : deriv F =ᵐ[volume.restrict (Set.Icc a b)] g := by
    have hae := IntervalIntegrable.ae_hasDerivAt_integral hint
    rw [uIcc_of_le hab] at hae
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with x hx hmem
    exact (hx hmem a ⟨le_rfl, hab⟩).deriv
  exact ⟨hF_mem, hderiv,
    fun x hx ↦ hF_ac.eq_add_integral_deriv ordConnected_Icc ⟨le_rfl, hab⟩ hx⟩

/-- **Indefinite-integral characterization of $AC([a, b])$**: for $a \le b$, a function lies in
$AC([a, b])$ if and only if it agrees on $[a, b]$ with $f(a) + \int_a^x g(t)\,dt$ for some
$g \in L^1([a, b])$. -/
theorem mem_acSpace_Icc_iff_exists_integrableOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    f ∈ ACSpace (Set.Icc a b) ↔
      ∃ g : ℝ → ℝ, IntegrableOn g (Set.Icc a b) volume ∧
        ∀ x ∈ Set.Icc a b, f x = f a + ∫ t in a..x, g t := by
  constructor
  · intro hf
    obtain ⟨_, hg_int, hftc⟩ := acSpace_Icc_ae_differentiable_and_ftc hab hf
    exact ⟨deriv f, hg_int, hftc⟩
  · rintro ⟨g, hg_int, heq⟩
    have hF_mem := (indefiniteIntegral_mem_acSpace_Icc hab hg_int).1
    have hF_ac : AbsolutelyContinuousOn (fun x ↦ f a + ∫ t in a..x, g t) (Set.Icc a b) :=
      (absolutelyContinuousOn_const (f a) (Set.Icc a b)).add
        ((mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mp hF_mem)
    exact (mem_acSpace_iff_absolutelyContinuousOn ordConnected_Icc).mpr
      (hF_ac.congr fun x hx ↦ (heq x hx).symm)

/-- The identity function `x ↦ x` belongs to `ACSpace Set.univ`, while its derivative fails to lie
in `L¹(ℝ)`. -/
theorem id_mem_acSpace_univ_and_deriv_not_integrable :
    (fun x : ℝ ↦ x) ∈ ACSpace Set.univ ∧ ¬ Integrable (deriv (fun x : ℝ ↦ x)) volume := by
  refine ⟨(mem_acSpace_iff_absolutelyContinuousOn ordConnected_univ).mpr
    (absolutelyContinuousOn_id Set.univ), ?_⟩
  have hderiv : deriv (fun x : ℝ ↦ x) = fun _ : ℝ ↦ (1 : ℝ) := deriv_id''
  rw [hderiv]
  exact memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.2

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
      periodicSqrt ∉ ACSpace Set.univ := by
  refine ⟨(mem_acLocSpace_iff_locallyAbsolutelyContinuousOn ordConnected_univ).mpr
      locallyAbsolutelyContinuousOn_periodicSqrt_univ, ?_, ?_⟩
  · exact locallyAbsolutelyContinuousOn_periodicSqrt_univ.locallyIntegrableOn_deriv
      ordConnected_univ
  · intro hf
    exact not_absolutelyContinuousOn_periodicSqrt_univ
      ((mem_acSpace_iff_absolutelyContinuousOn ordConnected_univ).mp hf)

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

/-- On any Borel-measurable set $S \subseteq \mathbb{R}$, $L^1_G(S) \subseteq L^1_H(S)$. -/
theorem l1GSpace_subset_l1HSpace_of_measurableSet {S : Set ℝ} (hS : MeasurableSet S) :
    L1GSpace S ⊆ L1HSpace S := by
  intro f hf
  have hf_meas : Measurable (S.domRestrict f) := (mem_l1GSpace_iff.mp hf).1
  have hf_G := memFiniteMeasureIntegrableOn_of_mem_l1GSpace hS hf
  exact (mem_l1HSpace_iff_memSuperlevelFiniteOn hS).mpr
    ⟨hf_meas, hf_G.memSuperlevelFiniteOn_of_measurableSet hS⟩

/-- On any interval $\mathbb{I} \subseteq \mathbb{R}$ (`I.OrdConnected`),
$L^1_G(\mathbb{I}) \subseteq L^1_H(\mathbb{I})$. -/
theorem l1GSpace_subset_l1HSpace {I : Set ℝ} (hI : I.OrdConnected) :
    L1GSpace I ⊆ L1HSpace I :=
  l1GSpace_subset_l1HSpace_of_measurableSet hI.measurableSet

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
  rw [deriv_mem_l1HSpace_iff MeasurableSet.univ]
  exact not_memSuperlevelFiniteOn_deriv_periodicSqrt

/-- Contrapositive deduction `f' ∉ L^1_H(ℝ) ⇒ f' ∉ L^1_G(ℝ) ⇒ f ∉ AC(ℝ)` for `periodicSqrt`. -/
theorem periodicSqrt_notMem_acSpace_univ_via_l1HSpace :
    deriv periodicSqrt ∉ L1GSpace Set.univ ∧ periodicSqrt ∉ ACSpace Set.univ := by
  have hnotG : deriv periodicSqrt ∉ L1GSpace Set.univ := fun hG ↦
    deriv_periodicSqrt_notMem_l1HSpace_univ (l1GSpace_subset_l1HSpace ordConnected_univ hG)
  have hnotAC : periodicSqrt ∉ ACSpace Set.univ := fun hAC ↦
    hnotG ((mem_acSpace_univ_iff.mp hAC).2)
  exact ⟨hnotG, hnotAC⟩

end Theorem2

/-! ### 5. Section 6: Standard Spaces, Decomposition, Venn Witnesses, and Classification -/

section SpaceClassification

/-- The Lebesgue integrable space $L^1(I)$ as a subset of `ℝ → ℝ`: functions with measurable
domain restriction to $I$ that are integrable on $I$. -/
def L1Space (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧ IntegrableOn f I volume}

/-- Definitional unfolding of `L1Space`. -/
theorem l1Space_def (I : Set ℝ) :
    L1Space I = {f | Measurable (I.domRestrict f) ∧ IntegrableOn f I volume} :=
  rfl

/-- Membership characterization for `L1Space`. -/
@[simp]
theorem mem_l1Space_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1Space I ↔ Measurable (I.domRestrict f) ∧ IntegrableOn f I volume :=
  Iff.rfl

/-- The essentially bounded space $L^\infty(I)$ as a subset of `ℝ → ℝ`. -/
def LInftySpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧ MemLp f ∞ (volume.restrict I)}

/-- Definitional unfolding of `LInftySpace`. -/
theorem lInftySpace_def (I : Set ℝ) :
    LInftySpace I = {f | Measurable (I.domRestrict f) ∧ MemLp f ∞ (volume.restrict I)} :=
  rfl

/-- Membership characterization for `LInftySpace`. -/
@[simp]
theorem mem_lInftySpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ LInftySpace I ↔ Measurable (I.domRestrict f) ∧ MemLp f ∞ (volume.restrict I) :=
  Iff.rfl

/-- The locally integrable space $L^1_{\mathrm{loc}}(I)$ as a subset of `ℝ → ℝ`. -/
def L1LocSpace (I : Set ℝ) : Set (ℝ → ℝ) :=
  {f | Measurable (I.domRestrict f) ∧ LocallyIntegrableOn f I volume}

/-- Definitional unfolding of `L1LocSpace`. -/
theorem l1LocSpace_def (I : Set ℝ) :
    L1LocSpace I = {f | Measurable (I.domRestrict f) ∧ LocallyIntegrableOn f I volume} :=
  rfl

/-- Membership characterization for `L1LocSpace`. -/
@[simp]
theorem mem_l1LocSpace_iff {f : ℝ → ℝ} {I : Set ℝ} :
    f ∈ L1LocSpace I ↔ Measurable (I.domRestrict f) ∧ LocallyIntegrableOn f I volume :=
  Iff.rfl

/-- Inclusion $L^1(S) \subseteq L^1_G(S)$ for any subset $S \subseteq \mathbb{R}$. -/
theorem l1Space_subset_l1GSpace {S : Set ℝ} :
    L1Space S ⊆ L1GSpace S := by
  intro f hf
  obtain ⟨hf_meas, hf_int⟩ := mem_l1Space_iff.mp hf
  refine mem_l1GSpace_iff.mpr ⟨hf_meas, fun K _ hKS _ ↦ ?_⟩
  have hfin := (hf_int.mono_set hKS).2
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin

/-- Inclusion $L^\infty(S) \subseteq L^1_G(S)$ for any measurable subset
$S \subseteq \mathbb{R}$. -/
theorem lInftySpace_subset_l1GSpace {S : Set ℝ} (hS : MeasurableSet S) :
    LInftySpace S ⊆ L1GSpace S := by
  intro f hf
  obtain ⟨hf_meas, hf_inf⟩ := mem_lInftySpace_iff.mp hf
  exact (mem_l1GSpace_iff_memFiniteMeasureIntegrableOn hS).mpr
    ⟨hf_meas, hf_inf.memFiniteMeasureIntegrableOn_top⟩

/-- Inclusion $L^1_G(S) \subseteq L^1_{\mathrm{loc}}(S)$ for any measurable subset
$S \subseteq \mathbb{R}$. -/
theorem l1GSpace_subset_l1LocSpace {S : Set ℝ} (hS : MeasurableSet S) :
    L1GSpace S ⊆ L1LocSpace S := by
  intro f hf
  have hf_meas : Measurable (S.domRestrict f) := (mem_l1GSpace_iff.mp hf).1
  have hf_G := memFiniteMeasureIntegrableOn_of_mem_l1GSpace hS hf
  exact mem_l1LocSpace_iff.mpr ⟨hf_meas, hf_G.locallyIntegrableOn hS⟩

/-- Combined inclusion $L^1_G(S) \subseteq L^1_{\mathrm{loc}}(S) \cap L^1_H(S)$ for any measurable
subset $S \subseteq \mathbb{R}$. -/
theorem l1GSpace_subset_l1LocSpace_inter_l1HSpace {S : Set ℝ} (hS : MeasurableSet S) :
    L1GSpace S ⊆ L1LocSpace S ∩ L1HSpace S :=
  Set.subset_inter (l1GSpace_subset_l1LocSpace hS)
    (l1GSpace_subset_l1HSpace_of_measurableSet hS)

/-- If $f \in AC(I)$ on an interval $I \subseteq \mathbb{R}$, then $f' \in L^1_{\mathrm{loc}}(I)$.
-/
theorem deriv_mem_l1LocSpace_of_mem_acSpace {I : Set ℝ} (hI : I.OrdConnected)
    {f : ℝ → ℝ} (hf : f ∈ ACSpace I) :
    deriv f ∈ L1LocSpace I :=
  l1GSpace_subset_l1LocSpace hI.measurableSet ((mem_acSpace_iff_acLoc_and_deriv hI).mp hf).2

/-- **Characterization $L^1_G(I) = L^1(I) + L^\infty(I)$**: on any Borel-measurable set
$I \subseteq \mathbb{R}$, $f \in L^1_G(I)$ if and only if $I.\mathrm{domRestrict}\,f$ is
measurable and $f$ decomposes pointwise everywhere on $I$ as $g + h$ with $g \in L^1(I)$ and
$h \in L^\infty(I)$. -/
theorem mem_l1GSpace_iff_exists_l1Space_add_lInftySpace {f : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) :
    f ∈ L1GSpace I ↔
      Measurable (I.domRestrict f) ∧
        ∃ g ∈ L1Space I, ∃ h ∈ LInftySpace I, ∀ x ∈ I, f x = g x + h x := by
  constructor
  · intro hf
    obtain ⟨hf_meas, _⟩ := mem_l1GSpace_iff.mp hf
    refine ⟨hf_meas, ?_⟩
    let f₀ : ℝ → ℝ := I.indicator f
    have hf₀_meas : Measurable f₀ := by
      refine measurable_of_restrict_of_restrict_compl hI ?_ ?_
      · have h1 : I.domRestrict f₀ = I.domRestrict f := by
          ext x
          exact Set.indicator_of_mem x.2 f
        rw [h1]
        exact hf_meas
      · have h2 : Iᶜ.domRestrict f₀ = fun _ ↦ (0 : ℝ) := by
          ext x
          exact Set.indicator_of_notMem x.2 f
        rw [h2]
        exact measurable_const
    have hf_ae : f =ᵐ[volume.restrict I] f₀ := by
      filter_upwards [ae_restrict_mem hI] with x hx
      exact (Set.indicator_of_mem hx f).symm
    have hf₀_G : MemFiniteMeasureIntegrableOn f₀ I volume :=
      (memFiniteMeasureIntegrableOn_of_mem_l1GSpace hI hf).congr_ae hf_ae
    have hf₀_H : MemSuperlevelFiniteOn f₀ I volume :=
      hf₀_G.memSuperlevelFiniteOn_of_measurableSet hI
    obtain ⟨M, hM_pos, hM_fin⟩ := hf₀_H.exists_superlevel_lt_top
    let A : Set ℝ := {x ∈ I | M ≤ |f₀ x|}
    have hA_meas : MeasurableSet A :=
      hI.inter (measurableSet_le measurable_const (continuous_abs.measurable.comp hf₀_meas))
    have hAS : A ⊆ I := fun _ hx ↦ hx.1
    have hA_fin : volume A < ∞ := by
      simpa only [A, Real.norm_eq_abs] using hM_fin
    let g : ℝ → ℝ := A.indicator f₀
    let h : ℝ → ℝ := (I \ A).indicator f₀
    have hg_meas : Measurable g := hf₀_meas.indicator hA_meas
    have hh_meas : Measurable h := hf₀_meas.indicator (hI.diff hA_meas)
    have hg_mem : g ∈ L1Space I := by
      refine mem_l1Space_iff.mpr ⟨hg_meas.comp measurable_subtype_coe, ?_⟩
      have hIntA : IntegrableOn f₀ A volume := hf₀_G.integrableOn hA_meas hAS hA_fin
      exact ((integrable_indicator_iff hA_meas).mpr hIntA).integrableOn
    have hh_mem : h ∈ LInftySpace I := by
      refine mem_lInftySpace_iff.mpr ⟨hh_meas.comp measurable_subtype_coe, ?_⟩
      refine memLp_top_of_bound hh_meas.aestronglyMeasurable M (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ I \ A
      · rw [show h x = f₀ x from Set.indicator_of_mem hx f₀, Real.norm_eq_abs]
        exact (lt_of_not_ge fun hge ↦ hx.2 ⟨hx.1, hge⟩).le
      · rw [show h x = 0 from Set.indicator_of_notMem hx f₀, norm_zero]
        exact hM_pos.le
    refine ⟨g, hg_mem, h, hh_mem, fun x hxI ↦ ?_⟩
    have hf₀_eq : f₀ x = f x := Set.indicator_of_mem hxI f
    by_cases hxA : x ∈ A
    · have hxnot : x ∉ I \ A := fun hx ↦ hx.2 hxA
      simp [g, h, Set.indicator_of_mem hxA, Set.indicator_of_notMem hxnot, hf₀_eq]
    · have hxdiff : x ∈ I \ A := ⟨hxI, hxA⟩
      simp [g, h, Set.indicator_of_notMem hxA, Set.indicator_of_mem hxdiff, hf₀_eq]
  · rintro ⟨hf_meas, g, hg, h, hh, heq⟩
    have hgG := memFiniteMeasureIntegrableOn_of_mem_l1GSpace hI (l1Space_subset_l1GSpace hg)
    have hhG := memFiniteMeasureIntegrableOn_of_mem_l1GSpace hI (lInftySpace_subset_l1GSpace hI hh)
    have hgh_ae : f =ᵐ[volume.restrict I] g + h :=
      ae_restrict_of_forall_mem hI fun x hx ↦ heq x hx
    exact (mem_l1GSpace_iff_memFiniteMeasureIntegrableOn hI).mpr
      ⟨hf_meas, (hgG.add hhG).congr_ae hgh_ae.symm⟩

/-- First Venn-diagram witness function $f_1(x) = x$, lying in
$L^1_{\mathrm{loc}}(\mathbb{R}) \setminus L^1_H(\mathbb{R})$. -/
def vennFun1 (x : ℝ) : ℝ := x

/-- Definitional unfolding of `vennFun1`. -/
theorem vennFun1_def (x : ℝ) : vennFun1 x = x :=
  rfl

/-- Second Venn-diagram witness function
$f_2(x) = \sum_{n=1}^{\infty} n \cdot \chi_{[n, n + 1/n^2]}(x)$, lying in
$(L^1_{\mathrm{loc}}(\mathbb{R}) \cap L^1_H(\mathbb{R})) \setminus L^1_G(\mathbb{R})$. -/
noncomputable def vennFun2 (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) *
    (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
      (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `vennFun2`. -/
theorem vennFun2_def (x : ℝ) :
    vennFun2 x =
      ∑' n : ℕ, ((n : ℝ) + 1) *
        (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
          (fun _ ↦ (1 : ℝ)) x :=
  rfl

/-- Third Venn-diagram witness function $f_3(x) = 1 / x$ (with totalized value `0` at `0`), lying
in $L^1_H(\mathbb{R}) \setminus L^1_{\mathrm{loc}}(\mathbb{R})$. -/
noncomputable def vennFun3 (x : ℝ) : ℝ := 1 / x

/-- Definitional unfolding of `vennFun3`. -/
theorem vennFun3_def (x : ℝ) : vennFun3 x = 1 / x :=
  rfl

/-- `vennFun1` belongs to $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem vennFun1_mem_l1LocSpace_univ : vennFun1 ∈ L1LocSpace Set.univ := by
  refine mem_l1LocSpace_iff.mpr
    ⟨(measurable_id (α := ℝ)).comp measurable_subtype_coe, ?_⟩
  have hcont : Continuous vennFun1 := continuous_id
  exact (hcont.locallyIntegrable (μ := volume)).locallyIntegrableOn Set.univ

/-- `vennFun1` does not belong to $L^1_H(\mathbb{R})$. -/
theorem vennFun1_notMem_l1HSpace_univ : vennFun1 ∉ L1HSpace Set.univ := by
  rw [show vennFun1 = fun x : ℝ ↦ x from funext vennFun1_def]
  have hmeas : Measurable (fun x : ℝ ↦ x) := measurable_id
  rw [mem_l1HSpace_of_measurable MeasurableSet.univ hmeas]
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
  refine summable_of_ne_finset_zero (s := Finset.range (⌊max x 0⌋₊ + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  have hlt : x < (n : ℝ) + 1 := by
    have hfl : max x 0 < (⌊max x 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (⌊max x 0⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [le_max_left x 0]
  exact vennTerm_eq_zero_of_lt hlt

private lemma measurable_vennFun2 : Measurable vennFun2 := by
  let S : ℕ → ℝ → ℝ := fun N x ↦ ∑ n ∈ Finset.range N, ((n : ℝ) + 1) *
    (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
      (fun _ ↦ (1 : ℝ)) x
  have hS_meas : ∀ N : ℕ, Measurable (S N) := fun N ↦ by
    refine Finset.measurable_sum (Finset.range N) fun n _ ↦ ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Icc)
  have hS_tend : Tendsto S atTop (𝓝 vennFun2) :=
    tendsto_pi_nhds.mpr fun x ↦ by
      rw [vennFun2_def]
      exact (vennTerm_summable x).hasSum.tendsto_sum_nat
  exact measurable_of_tendsto_metrizable hS_meas hS_tend

/-- `vennFun2` belongs to $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem vennFun2_mem_l1LocSpace_univ : vennFun2 ∈ L1LocSpace Set.univ := by
  refine mem_l1LocSpace_iff.mpr ⟨measurable_vennFun2.comp measurable_subtype_coe, ?_⟩
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hx' := hR hx
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hx'
  let M : ℕ := ⌊max R 0⌋₊ + 1
  let F : ℝ → ℝ := ∑ n ∈ Finset.range M, fun x ↦ ((n : ℝ) + 1) *
    (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
      (fun _ ↦ (1 : ℝ)) x
  have hEq : Set.EqOn F vennFun2 (Set.Icc (-R) R) := by
    intro x hx
    rw [vennFun2_def, tsum_eq_sum (s := Finset.range M)]
    · simp [F]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hfl : max R 0 < (⌊max R 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : (⌊max R 0⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      exact vennTerm_eq_zero_of_lt (by linarith [hx.2, le_max_left R 0])
  have hF_int : IntegrableOn F (Set.Icc (-R) R) volume := by
    refine integrable_finsetSum' (Finset.range M) fun n _ ↦ ?_
    have hmeas : Measurable (fun x : ℝ ↦ ((n : ℝ) + 1) *
        (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
          (fun _ ↦ (1 : ℝ)) x) :=
      measurable_const.mul (measurable_const.indicator measurableSet_Icc)
    have hIcc_fin : volume (Set.Icc (-R) R) < ∞ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hIcc_fin hmeas.aestronglyMeasurable ((n : ℝ) + 1)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)
    · rw [Set.indicator_of_mem hx, mul_one, abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hx, mul_zero, abs_zero]; positivity
  exact (hF_int.congr_fun hEq measurableSet_Icc).mono_set hK_sub

private lemma volume_iUnion_vennIcc_lt_top :
    volume (⋃ n : ℕ, Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)) < ∞ := by
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  calc
    volume (⋃ n : ℕ, Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2))
      ≤ ∑' n : ℕ, volume (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)) :=
        measure_iUnion_le _
    _ = ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
        refine tsum_congr fun n ↦ ?_
        rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- `vennFun2` belongs to $L^1_H(\mathbb{R})$. -/
theorem vennFun2_mem_l1HSpace_univ : vennFun2 ∈ L1HSpace Set.univ := by
  refine mem_l1HSpace_iff.mpr ⟨measurable_vennFun2.comp measurable_subtype_coe, 1, one_pos, ?_⟩
  let U : Set ℝ := ⋃ n : ℕ, Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)
  have hsub : {x ∈ (Set.univ : Set ℝ) | (1 : ℝ) ≤ |vennFun2 x|} ⊆ U := by
    intro x ⟨_, hx⟩
    by_contra hxU
    have hzero : vennFun2 x = 0 := by
      rw [vennFun2_def]
      have hterm0 : ∀ n : ℕ, ((n : ℝ) + 1) *
          (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
            (fun _ ↦ (1 : ℝ)) x = 0 := fun n ↦ by
        have hnot : x ∉ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2) := fun h ↦
          hxU (Set.mem_iUnion.mpr ⟨n, h⟩)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) *
          (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)).indicator
            (fun _ ↦ (1 : ℝ)) x) = (fun _ ↦ (0 : ℝ)) from funext hterm0, tsum_zero]
    rw [hzero, abs_zero] at hx
    linarith
  exact (measure_mono hsub).trans_lt volume_iUnion_vennIcc_lt_top

/-- `vennFun2` does not belong to $L^1_G(\mathbb{R})$. -/
theorem vennFun2_notMem_l1GSpace_univ : vennFun2 ∉ L1GSpace Set.univ := by
  intro hG
  let I_n : ℕ → Set ℝ := fun n ↦
    Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2)
  let K : Set ℝ := ⋃ n : ℕ, I_n n
  have hI_meas : ∀ n : ℕ, MeasurableSet (I_n n) := fun _ ↦ measurableSet_Ioo
  have hK_meas : MeasurableSet K := MeasurableSet.iUnion hI_meas
  have hI_disj : Pairwise (Disjoint on I_n) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hijR : (i : ℝ) + 1 + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
    have hsq : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hle1 : 1 / ((i : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    dsimp only [I_n] at hxi hxj
    linarith [hxi.2, hxj.1, hijR, hle1]
  have hK_fin : volume K < ∞ := by
    refine (measure_mono (Set.iUnion_mono fun n ↦ Set.Ioo_subset_Icc_self)).trans_lt
      volume_iUnion_vennIcc_lt_top
  have hval : ∀ (n : ℕ) {x : ℝ}, x ∈ I_n n → vennFun2 x = (n : ℝ) + 1 := by
    intro n x hx
    rw [vennFun2_def, tsum_eq_single n]
    · rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx), mul_one]
    · intro m hm
      have hnot : x ∉ Set.Icc ((m : ℝ) + 1) ((m : ℝ) + 1 + 1 / ((m : ℝ) + 1) ^ 2) := by
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have hle : (m : ℝ) + 1 + 1 ≤ (n : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 1
          have hsq : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
          have hle1 : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
          intro hmem
          linarith [hx.1, hmem.2, hle, hle1]
        · have hle : (n : ℝ) + 1 + 1 ≤ (m : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hgt) 1
          have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hle1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
          intro hmem
          linarith [hx.2, hmem.1, hle, hle1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
  have hTerm : ∀ n : ℕ,
      ∫⁻ x in I_n n, ENNReal.ofReal |vennFun2 x| = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hEq : Set.EqOn (fun x ↦ ENNReal.ofReal |vennFun2 x|)
        (fun _ ↦ ENNReal.ofReal ((n : ℝ) + 1)) (I_n n) := fun x hx ↦ by
      dsimp only
      rw [hval n hx, abs_of_nonneg (by positivity)]
    rw [setLIntegral_congr_fun (hI_meas n) hEq, setLIntegral_const]
    dsimp only [I_n]
    rw [Real.volume_Ioo]
    have hmul := (ENNReal.ofReal_mul (show 0 ≤ (n : ℝ) + 1 by positivity)
      (q := ((n : ℝ) + 1 + 1 / ((n : ℝ) + 1) ^ 2) - ((n : ℝ) + 1))).symm
    rw [hmul]
    congr 1
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hHarmonic_top : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))) = ∞ := by
    rw [ENNReal.tsum_eq_iSup_nat, eq_top_iff]
    have hTend :
        Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ENNReal.ofReal (1 / ((i : ℝ) + 1)))
          atTop (𝓝 ∞) :=
      (ENNReal.tendsto_ofReal_atTop.comp Real.tendsto_sum_range_one_div_nat_succ_atTop).congr
        fun N ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity
    exact le_of_tendsto' hTend fun N ↦
      le_iSup (fun k : ℕ ↦ ∑ i ∈ Finset.range k, ENNReal.ofReal (1 / ((i : ℝ) + 1))) N
  have hK_top : (∫⁻ x in K, ENNReal.ofReal |vennFun2 x|) = ∞ := by
    dsimp only [K]
    rw [lintegral_iUnion hI_meas hI_disj]
    simp_rw [hTerm]
    exact hHarmonic_top
  exact ((mem_l1GSpace_iff.mp hG).2 hK_meas (Set.subset_univ _) hK_fin).ne hK_top

private lemma measurable_vennFun3 : Measurable vennFun3 := by
  change Measurable (fun x : ℝ ↦ 1 / x)
  exact measurable_const.div measurable_id

/-- `vennFun3` belongs to $L^1_H(\mathbb{R})$. -/
theorem vennFun3_mem_l1HSpace_univ : vennFun3 ∈ L1HSpace Set.univ := by
  refine mem_l1HSpace_iff.mpr ⟨measurable_vennFun3.comp measurable_subtype_coe, 1, one_pos, ?_⟩
  have hsub : {x ∈ (Set.univ : Set ℝ) | (1 : ℝ) ≤ |vennFun3 x|} ⊆ Set.Icc (-1) 1 := by
    intro x ⟨_, hx⟩
    rw [vennFun3_def, one_div, abs_inv] at hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    have hax : |x| ≤ 1 := by
      have hpos : 0 < |x| := abs_pos.mpr hx_ne
      simpa using inv_le_one_of_one_le₀ hx
    exact abs_le.mp hax
  refine (measure_mono hsub).trans_lt ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- `vennFun3` does not belong to $L^1_{\mathrm{loc}}(\mathbb{R})$. -/
theorem vennFun3_notMem_l1LocSpace_univ : vennFun3 ∉ L1LocSpace Set.univ := by
  intro hloc
  have hLoc : LocallyIntegrable vennFun3 volume :=
    locallyIntegrableOn_univ.mp (mem_l1LocSpace_iff.mp hloc).2
  have hInt_Icc : IntegrableOn vennFun3 (Set.Icc 0 1) volume :=
    hLoc.integrableOn_isCompact isCompact_Icc
  have hEq : vennFun3 = fun x : ℝ ↦ x⁻¹ := by
    ext x
    rw [vennFun3_def, one_div]
  have hInt_Ioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioc 0 1) volume := by
    rw [← hEq]
    exact hInt_Icc.mono_set Set.Ioc_subset_Icc_self
  have hII : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hInt_Ioc
  rw [intervalIntegrable_inv_iff, Set.uIcc_of_le zero_le_one] at hII
  rcases hII with h01 | h0not
  · norm_num at h01
  · exact h0not ⟨le_rfl, zero_le_one⟩

/-- `vennFun3` does not belong to $L^1_G(\mathbb{R})$. -/
theorem vennFun3_notMem_l1GSpace_univ : vennFun3 ∉ L1GSpace Set.univ := fun hG ↦
  vennFun3_notMem_l1LocSpace_univ (l1GSpace_subset_l1LocSpace MeasurableSet.univ hG)

/-- Unbounded $L^1(\mathbb{R})$ spike `(0, 1).indicator (fun x ↦ 1 / √x)` separating
$L^1(\mathbb{R})$ from $L^\infty(\mathbb{R})$. -/
private noncomputable def vennSpikeFun (x : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ 1 / Real.sqrt t) x

private lemma measurable_vennSpikeFun : Measurable vennSpikeFun :=
  (measurable_const.div Real.continuous_sqrt.measurable).indicator measurableSet_Ioo

private lemma vennSpikeFun_mem_l1Space_univ : vennSpikeFun ∈ L1Space Set.univ := by
  refine mem_l1Space_iff.mpr ⟨measurable_vennSpikeFun.comp measurable_subtype_coe, ?_⟩
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hEq : Set.EqOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (fun x ↦ 1 / Real.sqrt x)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx.1.le]
    norm_num
  have hInt_Ioo : IntegrableOn (fun x : ℝ ↦ 1 / Real.sqrt x) (Set.Ioo (0 : ℝ) 1) volume :=
    hrpow.congr_fun hEq measurableSet_Ioo
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr hInt_Ioo).integrableOn

private lemma notMem_lInftySpace_univ_of_unbounded_near_zero {f : ℝ → ℝ}
    (hbig : ∀ M : ℝ, 0 < M → ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) r, M < |f x|) :
    f ∉ LInftySpace Set.univ := by
  intro hInf
  have hMemLp : MemLp f ∞ (volume.restrict Set.univ) := (mem_lInftySpace_iff.mp hInf).2
  set C : ℝ := (eLpNorm f ∞ (volume.restrict Set.univ)).toReal
  have hAE : ∀ᵐ x ∂volume, ‖f x‖ ≤ C := by
    have h1 : ∀ᵐ x ∂volume.restrict Set.univ, ‖f x‖ ≤ C := by
      filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Set.univ)]
        with x hx
      rw [← eLpNorm_exponent_top hMemLp.aestronglyMeasurable] at hx
      exact ENNReal.toReal_mono hMemLp.eLpNorm_lt_top.ne hx
    rwa [Measure.restrict_univ] at h1
  obtain ⟨r, hr_pos, hr_big⟩ := hbig (max C 0 + 1) (by positivity)
  have hvol_pos : 0 < volume (Set.Ioo (0 : ℝ) r) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr_pos)
  have hnot : volume {x ∈ Set.Ioo (0 : ℝ) r | C < ‖f x‖} = 0 :=
    measure_mono_null (fun x ⟨_, hx⟩ ↦ show ¬ ‖f x‖ ≤ C from not_le.mpr hx) (ae_iff.mp hAE)
  have hsub : Set.Ioo (0 : ℝ) r ⊆ {x ∈ Set.Ioo (0 : ℝ) r | C < ‖f x‖} := by
    intro x hx
    refine ⟨hx, ?_⟩
    rw [Real.norm_eq_abs]
    linarith [hr_big x hx, le_max_left C 0]
  exact hvol_pos.ne' (measure_mono_null hsub hnot)

private lemma one_div_sqrt_gt_of_mem_Ioo {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Set.Ioo (0 : ℝ) (min 1 (1 / (4 * M ^ 2)))) :
    M < 1 / Real.sqrt x := by
  have hx_lt : x < 1 / (4 * M ^ 2) := hx.2.trans_le (min_le_right _ _)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hsqrt_lt : Real.sqrt x < 1 / (2 * M) := by
    have hsq := Real.sqrt_lt_sqrt hx.1.le hx_lt
    have hrhs : Real.sqrt (1 / (4 * M ^ 2)) = 1 / (2 * M) := by
      rw [show (1 : ℝ) / (4 * M ^ 2) = (1 / (2 * M)) ^ 2 by
        rw [div_pow, one_pow, mul_pow]; norm_num]
      exact Real.sqrt_sq (by positivity)
    rwa [hrhs] at hsq
  have hdiv_gt : 2 * M < 1 / Real.sqrt x := by
    rw [← one_div_one_div (2 * M)]
    exact one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  linarith

private lemma vennSpikeFun_notMem_lInftySpace_univ : vennSpikeFun ∉ LInftySpace Set.univ := by
  refine notMem_lInftySpace_univ_of_unbounded_near_zero fun M hM ↦ ?_
  refine ⟨min 1 (1 / (4 * M ^ 2)), lt_min zero_lt_one (by positivity), fun x hx ↦ ?_⟩
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  rw [vennSpikeFun, Set.indicator_of_mem hx_Ioo, abs_of_nonneg (by positivity)]
  exact one_div_sqrt_gt_of_mem_Ioo hM hx

/-- Strict inclusion $L^1(\mathbb{R}) \subsetneq L^1_G(\mathbb{R})$. -/
theorem l1Space_ssubset_l1GSpace_univ : L1Space Set.univ ⊂ L1GSpace Set.univ := by
  refine ⟨l1Space_subset_l1GSpace, Set.not_subset.mpr ⟨fun _ ↦ 1, ?_, ?_⟩⟩
  · exact (mem_l1GSpace_of_measurable MeasurableSet.univ measurable_const).mpr
      memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.1
  · intro h
    exact memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.2
      (integrableOn_univ.mp (mem_l1Space_iff.mp h).2)

/-- Strict inclusion $L^\infty(\mathbb{R}) \subsetneq L^1_G(\mathbb{R})$. -/
theorem lInftySpace_ssubset_l1GSpace_univ : LInftySpace Set.univ ⊂ L1GSpace Set.univ :=
  ⟨lInftySpace_subset_l1GSpace MeasurableSet.univ, Set.not_subset.mpr
    ⟨vennSpikeFun, l1Space_subset_l1GSpace vennSpikeFun_mem_l1Space_univ,
      vennSpikeFun_notMem_lInftySpace_univ⟩⟩

/-- Incomparability: $L^1(\mathbb{R}) \nsubseteq L^\infty(\mathbb{R})$. -/
theorem l1Space_not_subset_lInftySpace_univ : ¬ (L1Space Set.univ ⊆ LInftySpace Set.univ) :=
  fun hsub ↦ vennSpikeFun_notMem_lInftySpace_univ (hsub vennSpikeFun_mem_l1Space_univ)

/-- Incomparability: $L^\infty(\mathbb{R}) \nsubseteq L^1(\mathbb{R})$. -/
theorem lInftySpace_not_subset_l1Space_univ : ¬ (LInftySpace Set.univ ⊆ L1Space Set.univ) := by
  intro hsub
  have h1_inf : (fun _ : ℝ ↦ (1 : ℝ)) ∈ LInftySpace Set.univ :=
    mem_lInftySpace_iff.mpr ⟨measurable_const.comp measurable_subtype_coe,
      memLp_top_const (1 : ℝ)⟩
  have h1_l1 := hsub h1_inf
  exact memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.2
    (integrableOn_univ.mp (mem_l1Space_iff.mp h1_l1).2)

/-- Strict inclusion $L^1(\mathbb{R}) \cup L^\infty(\mathbb{R}) \subsetneq L^1_G(\mathbb{R})$. -/
theorem l1Space_union_lInftySpace_ssubset_l1GSpace_univ :
    L1Space Set.univ ∪ LInftySpace Set.univ ⊂ L1GSpace Set.univ := by
  refine ⟨Set.union_subset l1Space_subset_l1GSpace
      (lInftySpace_subset_l1GSpace MeasurableSet.univ), ?_⟩
  let f : ℝ → ℝ := fun x ↦ 1 + vennSpikeFun x
  have hf_meas : Measurable f := measurable_const.add measurable_vennSpikeFun
  have hf_G : f ∈ L1GSpace Set.univ := by
    refine (mem_l1GSpace_iff_exists_l1Space_add_lInftySpace MeasurableSet.univ).mpr
      ⟨hf_meas.comp measurable_subtype_coe, vennSpikeFun, vennSpikeFun_mem_l1Space_univ,
        fun _ ↦ 1, ?_, fun x _ ↦ add_comm _ _⟩
    exact mem_lInftySpace_iff.mpr ⟨measurable_const.comp measurable_subtype_coe, memLp_top_const 1⟩
  have hf_not_l1 : f ∉ L1Space Set.univ := by
    intro hf1
    have hInt_f : Integrable f volume := integrableOn_univ.mp (mem_l1Space_iff.mp hf1).2
    have hInt_sp : Integrable vennSpikeFun volume :=
      integrableOn_univ.mp (mem_l1Space_iff.mp vennSpikeFun_mem_l1Space_univ).2
    have hEq : f - vennSpikeFun = fun _ : ℝ ↦ (1 : ℝ) := by ext x; simp [f]
    exact memFiniteMeasureIntegrableOn_one_univ_and_not_integrable.2
      (hEq ▸ hInt_f.sub hInt_sp)
  have hf_not_lInf : f ∉ LInftySpace Set.univ := by
    intro hfInf
    have hMem_f : MemLp f ∞ (volume.restrict Set.univ) := (mem_lInftySpace_iff.mp hfInf).2
    have hMem_1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞ (volume.restrict Set.univ) := memLp_top_const 1
    have hEq : f - (fun _ : ℝ ↦ (1 : ℝ)) = vennSpikeFun := by ext x; simp [f]
    exact vennSpikeFun_notMem_lInftySpace_univ
      (mem_lInftySpace_iff.mpr ⟨measurable_vennSpikeFun.comp measurable_subtype_coe,
        hEq ▸ hMem_f.sub hMem_1⟩)
  exact Set.not_subset.mpr ⟨f, hf_G, fun h ↦ h.elim hf_not_l1 hf_not_lInf⟩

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
noncomputable def jointNonvacuityFun (x : ℝ) : ℝ :=
  x + 2 * Real.sqrt (max 0 (min x 1))

/-- Definitional unfolding of `jointNonvacuityFun`. -/
theorem jointNonvacuityFun_def (x : ℝ) :
    jointNonvacuityFun x = x + 2 * Real.sqrt (max 0 (min x 1)) :=
  rfl

private lemma clamp01_lipschitz :
    ∀ x y : ℝ, |max (0 : ℝ) (min y 1) - max 0 (min x 1)| ≤ |y - x| := by
  intro x y
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (max 0 (min y 1)), abs_sub_comm y x]
    exact this y x (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  simp only [max_def, min_def, abs_le]
  split_ifs <;> constructor <;> linarith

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
    have hcab : ∀ i < n, c (a i) ≤ c (b i) ∧ c (a i) ∈ Set.Icc (0 : ℝ) 1 ∧
        c (b i) ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦
      ⟨hc_mono (hab i hi).1.le, hc_mem _, hc_mem _⟩
    have hdisj' :
        Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
          (fun i ↦ Set.Ioo (c (a i)) (c (b i))) := by
      intro i hi j hj hij
      have hi' := hab i (Finset.mem_range.mp hi)
      have hj' := hab j (Finset.mem_range.mp hj)
      have hsep : b i ≤ a j ∨ b j ≤ a i := by
        by_contra hnot
        push Not at hnot
        have hlt : max (a i) (a j) < min (b i) (b j) :=
          lt_min (max_lt hi'.1 hnot.1) (max_lt hnot.2 hj'.1)
        let mid := (max (a i) (a j) + min (b i) (b j)) / 2
        have hmi : mid ∈ Set.Ioo (a i) (b i) :=
          ⟨lt_of_le_of_lt (le_max_left (a i) (a j)) (by dsimp [mid]; linarith),
           lt_of_lt_of_le (by dsimp [mid]; linarith) (min_le_left (b i) (b j))⟩
        have hmj : mid ∈ Set.Ioo (a j) (b j) :=
          ⟨lt_of_le_of_lt (le_max_right (a i) (a j)) (by dsimp [mid]; linarith),
           lt_of_lt_of_le (by dsimp [mid]; linarith) (min_le_right (b i) (b j))⟩
        exact Set.disjoint_left.mp (hdisj hi hj hij) hmi hmj
      rcases hsep with h1 | h2
      · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_; linarith [hxi.2, hxj.1, hc_mono h1]
      · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_; linarith [hxi.1, hxj.2, hc_mono h2]
    have hsum' : ∑ i ∈ Finset.range n, (c (b i) - c (a i)) < δ := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi ↦ ?_) hsum
      have hi' := (hab i (Finset.mem_range.mp hi)).1.le
      have hsub := clamp01_lipschitz (a i) (b i)
      rw [abs_of_nonneg (sub_nonneg.mpr (hc_mono hi')),
        abs_of_nonneg (sub_nonneg.mpr hi')] at hsub
      exact hsub
    exact hstep n (fun i ↦ c (a i)) (fun i ↦ c (b i)) hcab hdisj' hsum'
  have hAC : AbsolutelyContinuousOn jointNonvacuityFun Set.univ :=
    ((absolutelyContinuousOn_id Set.univ).add hclamp_ac).congr fun _ _ ↦ rfl
  exact (mem_acSpace_iff_absolutelyContinuousOn ordConnected_univ).mpr hAC

/-- `jointNonvacuityFun` belongs to $AC_{\mathrm{loc}}(\mathbb{R})$. -/
theorem jointNonvacuityFun_mem_acLocSpace_univ : jointNonvacuityFun ∈ ACLocSpace Set.univ :=
  acSpace_subset_acLocSpace ordConnected_univ jointNonvacuityFun_mem_acSpace_univ

/-- `deriv jointNonvacuityFun` belongs to $L^1_G(\mathbb{R})$. -/
theorem deriv_jointNonvacuityFun_mem_l1GSpace_univ :
    deriv jointNonvacuityFun ∈ L1GSpace Set.univ :=
  (mem_acSpace_univ_iff.mp jointNonvacuityFun_mem_acSpace_univ).2

private lemma deriv_jointNonvacuityFun_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv jointNonvacuityFun x = 1 + 1 / Real.sqrt x := by
  have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
  have hderiv : HasDerivAt (fun t : ℝ ↦ t + 2 * Real.sqrt t) (1 + 1 / Real.sqrt x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 2 * Real.sqrt t) (1 + 2 * (1 / (2 * Real.sqrt x))) x :=
      (hasDerivAt_id x).add ((Real.hasDerivAt_sqrt hx.1.ne').const_mul 2)
    have heq : 1 + 2 * (1 / (2 * Real.sqrt x)) = 1 + 1 / Real.sqrt x := by field_simp [hne]
    rwa [heq] at h1
  refine (hderiv.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  rw [jointNonvacuityFun_def, min_eq_left ht.2.le, max_eq_right ht.1.le]

private lemma deriv_jointNonvacuityFun_Ioi {x : ℝ} (hx : x ∈ Set.Ioi (1 : ℝ)) :
    deriv jointNonvacuityFun x = 1 := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ t + 2 * (1 : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (2 * (1 : ℝ))
  refine (hderiv.congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
  rw [jointNonvacuityFun_def, min_eq_right (Set.mem_Ioi.mp ht).le, max_eq_right zero_le_one]
  norm_num

/-- `deriv jointNonvacuityFun` does not belong to $L^1(\mathbb{R})$ since it equals `1` on
$(1, \infty)$. -/
theorem deriv_jointNonvacuityFun_notMem_l1Space_univ :
    deriv jointNonvacuityFun ∉ L1Space Set.univ := by
  intro h1
  have hInt_Ioi : IntegrableOn (deriv jointNonvacuityFun) (Set.Ioi 1) volume :=
    (mem_l1Space_iff.mp h1).2.mono_set (Set.subset_univ _)
  have hInt_one : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) volume :=
    hInt_Ioi.congr_fun (fun _ hx ↦ deriv_jointNonvacuityFun_Ioi hx) measurableSet_Ioi
  have htop : (∫⁻ _ in Set.Ioi (1 : ℝ), ‖(1 : ℝ)‖ₑ) = ∞ := by simp [Real.volume_Ioi]
  exact hInt_one.2.ne htop

/-- `deriv jointNonvacuityFun` does not belong to $L^\infty(\mathbb{R})$ since it equals
$1 + 1 / \sqrt{x}$ on $(0, 1)$. -/
theorem deriv_jointNonvacuityFun_notMem_lInftySpace_univ :
    deriv jointNonvacuityFun ∉ LInftySpace Set.univ := by
  refine notMem_lInftySpace_univ_of_unbounded_near_zero fun M hM ↦ ?_
  refine ⟨min 1 (1 / (4 * M ^ 2)), lt_min zero_lt_one (by positivity), fun x hx ↦ ?_⟩
  have hx_Ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  rw [deriv_jointNonvacuityFun_Ioo hx_Ioo, abs_of_pos (by positivity)]
  linarith [one_div_sqrt_gt_of_mem_Ioo hM hx]

/-- Joint non-vacuity witness on $\mathbb{R}$: `jointNonvacuityFun` satisfies both sides of
`mem_acSpace_univ_iff` (`∈ ACSpace Set.univ`, `∈ ACLocSpace Set.univ`, `deriv ∈ L1GSpace Set.univ`)
while its derivative lies strictly outside $L^1(\mathbb{R}) \cup L^\infty(\mathbb{R})$. -/
theorem joint_nonvacuity_example_univ :
    jointNonvacuityFun ∈ ACSpace Set.univ ∧
      jointNonvacuityFun ∈ ACLocSpace Set.univ ∧
      deriv jointNonvacuityFun ∈ L1GSpace Set.univ ∧
      deriv jointNonvacuityFun ∉ L1Space Set.univ ∧
      deriv jointNonvacuityFun ∉ LInftySpace Set.univ :=
  ⟨jointNonvacuityFun_mem_acSpace_univ,
   jointNonvacuityFun_mem_acLocSpace_univ,
   deriv_jointNonvacuityFun_mem_l1GSpace_univ,
   deriv_jointNonvacuityFun_notMem_l1Space_univ,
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
witnessed by $\mathbf{1}_{[0, 1]}$. -/
theorem l1Space_inter_lInftySpace_nontrivial :
    ∃ f : ℝ → ℝ, f ≠ 0 ∧ f ∈ L1Space Set.univ ∩ LInftySpace Set.univ := by
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hne : f ≠ 0 := fun h ↦ by
    have h0 : f 0 = 1 := Set.indicator_of_mem (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) _
    rw [h] at h0
    norm_num at h0
  have hf_l1 : f ∈ L1Space Set.univ := by
    refine mem_l1Space_iff.mpr ⟨hf_meas.comp measurable_subtype_coe, ?_⟩
    have hIcc_fin : volume (Set.Icc (0 : ℝ) 1) < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hInt_Icc : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
      IntegrableOn.of_bound hIcc_fin aestronglyMeasurable_const 1
        (Eventually.of_forall fun _ ↦ by norm_num)
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hInt_Icc).integrableOn
  have hf_inf : f ∈ LInftySpace Set.univ := by
    refine mem_lInftySpace_iff.mpr ⟨hf_meas.comp measurable_subtype_coe, ?_⟩
    refine memLp_top_of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp [f, Set.indicator_of_mem hx]
    · simp [f, Set.indicator_of_notMem hx]
  exact ⟨f, hne, hf_l1, hf_inf⟩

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
      TauCeti.cantorFunction ∉ ACSpace (Set.Icc 0 1) := by
  refine ⟨TauCeti.continuous_cantorFunction, ?_, ?_⟩
  · refine mem_l1LocSpace_iff.mpr
      ⟨(measurable_deriv TauCeti.cantorFunction).comp measurable_subtype_coe, ?_⟩
    have hae : deriv TauCeti.cantorFunction =ᵐ[volume] 0 := by
      filter_upwards [TauCeti.ae_hasDerivAt_cantorFunction] with x hx
      exact hx.deriv
    exact ((locallyIntegrable_const (0 : ℝ)).congr hae.symm).locallyIntegrableOn (Set.Icc 0 1)
  · intro hAC
    exact TauCeti.not_absolutelyContinuousOnInterval_cantorFunction
      ((mem_acSpace_Icc_iff zero_le_one).mp hAC)

end SpaceClassification

end Papers.arxiv_2510_20843
