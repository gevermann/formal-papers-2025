module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hulse, "Unique Bernoulli Gibbs states
   and g -measures", arXiv:2504.15750, https://arxiv.org/abs/2504.15750, DOI:
   https://doi.org/10.1017/etds.2026.10330. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Probability.StatisticalMechanics.GibbsExistence
public import PaperLib.Dynamics.Ergodic.GMeasure
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Metrizable.Basic

/-!
# Specifications and Gibbs States

Sequence-space cylinder helpers, outside sums, ratio variations, DLR specifications,
consistency equivalences, finite-volume Markov kernels, Gibbs states, and a counterexample to the
cylinder-indexing typo on line 438 of `main.tex`.

## Main declarations (`Papers.arxiv_2504_15750.*`)

- `agreeOn`, `patch`, `measurableSet_cylinder`, `eq_of_measurable_cylinderEvents_of_agreeOn`,
  `sumOutside`: coordinate agreement, patching, cylinder measurability, and outside sums.
- `ratioInf`, `eratioInf`, `eratioSup`, `ratioSup`, `posLog`: ratio variations and log guard.
- `Specification`, `Specification.consistent_trans`, `Specification.consistent_iff_div_patch_eq`,
  `Specification.volKernel`, `Specification.piEval`, `Specification.piSet`,
  `Specification.piCyl`, `Specification.IsGibbsState`,
  `Specification.isGibbsState_iff_isVolDLRCompatible`, `Specification.isGibbsState_iff_singletons`.
- `uniformSpec`, `line438_cyl_not_summable`.

## Source correspondence

In `main.tex` (Sections 1–2):
- Lines 93–139 (`\eqref{1ai}`, `\eqref{1aii}`): `agreeOn`, `sumOutside`, `Specification`,
  `Specification.IsContinuous`, `Specification.IsPositive`, `Specification.IsShiftInvariant`,
  `Specification.IsGibbsState`.
- Lines 260–265: `ratioInf`, `eratioInf`, `eratioSup`, `ratioSup`, `ratioSup_eq_inv_ratioInf`.
- Lines 307–309 & 1000: `Specification.isGibbsState_iff_singletons`.
- Lines 436–446: `Specification.piEval`, `Specification.piSet`, `Specification.piCyl`,
  `Specification.isGibbsState_iff_isVolDLRCompatible`.
- Lines 479–498 (`\eqref{1aiii}`): `Specification.consistent_trans`,
  `Specification.phi_div_patch_eq`, `Specification.consistent_iff_div_patch_eq`.

## Statement discrepancies and formalization notes

- On line 438 of `main.tex`, the definition of
  $\pi_\Lambda^{\mathcal{V}}(f \mid x)$ writes $y \in [x]_\Lambda$ instead of
  $y \in [x]_{\Lambda^c}$ (contrast `\eqref{1ai}` on line 113). When $I = \mathbb{Z}$ and
  $S = \mathrm{Bool}$, $[x]_{\{0\}}$ is infinite (`line438_cyl_not_summable`), so summing
  $\phi_{\{0\}}(y)$ over $y \in [x]_{\{0\}}$ diverges for `uniformSpec Bool`.
-/

public section

namespace Papers.arxiv_2504_15750

open MeasureTheory hiding cylinder
open ProbabilityTheory SymbolicDynamics.FullShift Set Filter Topology
open scoped ENNReal Topology

/-! ### Sequence-space agreement, patching, and finite outside sums -/

section ConfigHelpers
variable {I S : Type*}

/-- Configurations $x, y : I \to S$ agree on $\Lambda \subseteq I$
(alias of `ProbabilityTheory.configAgreeOn`). -/
abbrev agreeOn (Λ : Set I) (x y : I → S) : Prop := configAgreeOn Λ x y
/-- Definitional unfolding of `agreeOn`. -/
theorem agreeOn_def (Λ : Set I) (x y : I → S) : agreeOn Λ x y = ∀ i ∈ Λ, x i = y i :=
  configAgreeOn_def Λ x y
/-- Characterization of `agreeOn Λ x y`. -/
@[grind =] theorem agreeOn_iff {Λ : Set I} {x y : I → S} :
    agreeOn Λ x y ↔ ∀ i ∈ Λ, x i = y i := configAgreeOn_iff
/-- Agreement on the empty set holds trivially. -/
theorem agreeOn_empty (x y : I → S) : agreeOn ∅ x y := agreeOn_iff.mpr fun _ h ↦ h.elim
/-- Agreement on `Set.univ` is equality of configurations. -/
theorem agreeOn_univ_iff {x y : I → S} : agreeOn Set.univ x y ↔ x = y :=
  ⟨fun h ↦ funext fun i ↦ agreeOn_iff.mp h i (Set.mem_univ i),
   fun h ↦ agreeOn_iff.mpr fun _ _ ↦ h ▸ rfl⟩
/-- Reflexivity of `agreeOn`. -/
theorem agreeOn_refl (Λ : Set I) (x : I → S) : agreeOn Λ x x := configAgreeOn_refl Λ x
/-- Symmetry of `agreeOn`. -/
theorem agreeOn_symm {Λ : Set I} {x y : I → S} (h : agreeOn Λ x y) :
    agreeOn Λ y x := configAgreeOn_symm h
/-- Transitivity of `agreeOn`. -/
theorem agreeOn_trans {Λ : Set I} {x y z : I → S} (hxy : agreeOn Λ x y) (hyz : agreeOn Λ y z) :
    agreeOn Λ x z := configAgreeOn_trans hxy hyz
/-- Antitonicity of `agreeOn` in $\Lambda$. -/
theorem agreeOn_mono {Λ₁ Λ₂ : Set I} (h : Λ₁ ⊆ Λ₂) {x y : I → S} (hxy : agreeOn Λ₂ x y) :
    agreeOn Λ₁ x y := configAgreeOn_mono h hxy
/-- `updateCoord x i s` agrees with $x$ outside $\{i\}$. -/
theorem agreeOn_updateCoord_compl (x : I → S) (i : I) (s : S) :
    agreeOn ({i}ᶜ : Set I) (updateCoord x i s) x :=
  agreeOn_iff.mpr fun _ hj ↦ updateCoord_of_ne (by simpa using hj)
/-- `spliceConfig Λ y x` agrees with $x$ outside $\Lambda$. -/
theorem agreeOn_spliceConfig_compl (Λ : Finset I) (y x : I → S) :
    agreeOn ((Λ : Set I)ᶜ) (spliceConfig Λ y x) x :=
  agreeOn_iff.mpr fun _ hj ↦ spliceConfig_of_notMem (by simpa using hj)

/-- Patch pattern $\zeta : \Lambda \to S$ onto boundary configuration $x$. -/
noncomputable def patch (Λ : Finset I) (x : I → S) (ζ : Λ → S) : I → S :=
  fun i ↦ @dite _ (i ∈ Λ) (Classical.propDecidable (i ∈ Λ)) (fun hi ↦ ζ ⟨i, hi⟩) (fun _ ↦ x i)
/-- Definitional unfolding of `patch`. -/
theorem patch_def (Λ : Finset I) (x : I → S) (ζ : Λ → S) : patch Λ x ζ =
    fun i ↦ @dite _ (i ∈ Λ) (Classical.propDecidable (i ∈ Λ))
      (fun hi ↦ ζ ⟨i, hi⟩) (fun _ ↦ x i) := by rfl
/-- Evaluating `patch Λ x ζ` on $i \in \Lambda$ returns $\zeta_i$. -/
@[simp, grind =] theorem patch_of_mem {Λ : Finset I} {x : I → S} {ζ : Λ → S} {i : I}
    (hi : i ∈ Λ) : patch Λ x ζ i = ζ ⟨i, hi⟩ := by simp [patch, hi]
/-- Evaluating `patch Λ x ζ` outside $\Lambda$ returns $x_i$. -/
@[simp, grind =] theorem patch_of_notMem {Λ : Finset I} {x : I → S} {ζ : Λ → S} {i : I}
    (hi : i ∉ Λ) : patch Λ x ζ i = x i := by simp [patch, hi]
/-- Patching on the empty volume leaves $x$ unchanged. -/
@[simp] theorem patch_empty (x : I → S) (ζ : (∅ : Finset I) → S) : patch ∅ x ζ = x := by
  ext i; simp
/-- Patching agrees with the background configuration outside $\Lambda$. -/
theorem agreeOn_patch_compl (Λ : Finset I) (x : I → S) (ζ : Λ → S) :
    agreeOn ((Λ : Set I)ᶜ) (patch Λ x ζ) x :=
  agreeOn_iff.mpr fun _ hi ↦ patch_of_notMem (by simpa using hi)
/-- Two configurations patched with the same $\zeta$ agree on $\Lambda$. -/
theorem agreeOn_patch_self (Λ : Finset I) (x y : I → S) (ζ : Λ → S) :
    agreeOn (Λ : Set I) (patch Λ x ζ) (patch Λ y ζ) :=
  agreeOn_iff.mpr fun _ hi ↦ by rw [patch_of_mem hi, patch_of_mem hi]
/-- Patching depends only on the outside coordinates of $x$. -/
theorem patch_eq_of_agreeOn_compl {Λ : Finset I} {x y : I → S}
    (h : agreeOn ((Λ : Set I)ᶜ) x y) (ζ : Λ → S) : patch Λ x ζ = patch Λ y ζ := by
  ext i; by_cases hi : i ∈ Λ <;> simp [hi, fun hn ↦ agreeOn_iff.mp h i (by simpa using hn)]
/-- Patching `x` with its own restriction returns `x`. -/
@[simp] theorem patch_restrict (Λ : Finset I) (x : I → S) : patch Λ x (Λ.restrict x) = x := by
  ext i; by_cases hi : i ∈ Λ <;> simp [hi, Finset.restrict_def]
/-- Restricting `patch Λ x ζ` to `Λ` recovers `ζ`. -/
@[simp] theorem restrict_patch (Λ : Finset I) (x : I → S) (ζ : Λ → S) :
    Λ.restrict (patch Λ x ζ) = ζ := by ext i; simp [i.2]
/-- Re-patching on a larger volume `Λ ⊇ K` overwrites an inner patch on `K`. -/
theorem patch_patch_of_subset {K Λ : Finset I} (hK : K ⊆ Λ) (x : I → S) (η : K → S)
    (ζ : Λ → S) : patch Λ (patch K x η) ζ = patch Λ x ζ :=
  patch_eq_of_agreeOn_compl (agreeOn_mono (Set.compl_subset_compl.mpr hK)
    (agreeOn_patch_compl K x η)) ζ
/-- Re-patching on the same volume overwrites the previous pattern. -/
@[simp] theorem patch_self (Λ : Finset I) (x : I → S) (ζ₁ ζ₂ : Λ → S) :
    patch Λ (patch Λ x ζ₁) ζ₂ = patch Λ x ζ₂ := patch_patch_of_subset Subset.rfl x ζ₁ ζ₂
/-- Splicing `patch Λ x ζ` onto `x` along `Λ` returns `patch Λ x ζ`. -/
@[simp] theorem spliceConfig_patch (Λ : Finset I) (x : I → S) (ζ : Λ → S) :
    spliceConfig Λ (patch Λ x ζ) x = patch Λ x ζ := by ext i; by_cases hi : i ∈ Λ <;> simp [hi]
/-- A patched configuration lies in `cylinder Λ z` iff `ζ = Λ.restrict z`. -/
theorem patch_mem_cylinder_iff (Λ : Finset I) (x z : I → S) (ζ : Λ → S) :
    patch Λ x ζ ∈ cylinder Λ z ↔ ζ = Λ.restrict z :=
  ⟨fun h ↦ funext fun i ↦ by simpa [patch_of_mem i.2, Finset.restrict_def] using h i.1 i.2,
    fun h i hi ↦ by subst h; simp [patch_of_mem hi, Finset.restrict_def]⟩
/-- Continuity of `x ↦ patch Λ x ζ` in the product topology. -/
theorem continuous_patch [TopologicalSpace S] (Λ : Finset I) (ζ : Λ → S) :
    Continuous fun x ↦ patch Λ x ζ := continuous_pi fun i ↦ by
  by_cases hi : i ∈ Λ <;> [simpa [patch, hi] using continuous_const;
    simpa [patch, hi] using continuous_apply i]
/-- Product measurability of `x ↦ patch Λ x ζ`. -/
theorem measurable_patch [MeasurableSpace S] (Λ : Finset I) (ζ : Λ → S) :
    Measurable fun x ↦ patch Λ x ζ := measurable_pi_iff.mpr fun i ↦ by
  by_cases hi : i ∈ Λ <;> [simp [hi]; simpa [patch, hi] using measurable_pi_apply i]
/-- Boundary measurability of `x ↦ patch Λ x ζ` wrt `cylinderEvents (Λᶜ : Set I)`. -/
theorem measurable_patch_cylinderEvents_compl [MeasurableSpace S] (Λ : Finset I) (ζ : Λ → S) :
    Measurable[cylinderEvents (Λᶜ : Set I)] (fun x ↦ patch Λ x ζ) := by
  refine @measurable_pi_iff _ _ _ (cylinderEvents (Λᶜ : Set I)) _ _ |>.mpr fun i ↦ ?_
  by_cases hi : i ∈ Λ <;> [simp [hi, measurable_const];
    simp [hi, measurable_cylinderEvent_apply (Δ := (Λᶜ : Set I)) hi]]
/-- Boundary strong measurability of `x ↦ patch Λ x ζ` on countable finite discrete products. -/
theorem stronglyMeasurable_patch_cylinderEvents_compl [Countable I] [TopologicalSpace S]
    [DiscreteTopology S] [Finite S] [MeasurableSpace S] [BorelSpace S] (Λ : Finset I)
    (ζ : Λ → S) : StronglyMeasurable[cylinderEvents (Λᶜ : Set I)] (fun x ↦ patch Λ x ζ) :=
  (measurable_patch_cylinderEvents_compl Λ ζ).stronglyMeasurable
/-- Measurability of finite-volume cylinders `cylinder Λ z` in the product $\sigma$-algebra. -/
theorem measurableSet_cylinder [MeasurableSpace S] [MeasurableSingletonClass S] (Λ : Finset I)
    (z : I → S) : MeasurableSet (cylinder Λ z) := by
  rw [cylinder_eq_set_pi]; exact MeasurableSet.pi Λ.countable_toSet fun i _ ↦ .singleton (z i)
/-- Any `cylinderEvents Δ`-measurable real function depends only on coordinates in `Δ`. -/
theorem eq_of_measurable_cylinderEvents_of_agreeOn [MeasurableSpace S] {Δ : Set I}
    {f : (I → S) → ℝ} (hf : Measurable[cylinderEvents Δ] f) {x y : I → S}
    (hxy : agreeOn Δ x y) : f x = f y := by
  let mxy : MeasurableSpace (I → S) :=
    { MeasurableSet' := fun A ↦ x ∈ A ↔ y ∈ A
      measurableSet_empty := Iff.rfl
      measurableSet_compl := fun _ h ↦ h.not
      measurableSet_iUnion := fun _ h ↦ by simp only [Set.mem_iUnion]; exact exists_congr h }
  have hle : cylinderEvents Δ ≤ mxy := by
    refine iSup₂_le fun i hi ↦ ?_
    rintro _ ⟨s, -, rfl⟩
    change x i ∈ s ↔ y i ∈ s
    rw [agreeOn_iff.mp hxy i hi]
  have hmem : x ∈ f ⁻¹' {f x} ↔ y ∈ f ⁻¹' {f x} := hle _ (hf (MeasurableSet.singleton (f x)))
  exact (hmem.mp rfl).symm

/-- Finite outside sum $\sum_{y \in [x]_{\Lambda^c}} g(y)$. -/
noncomputable def sumOutside [Fintype S] (Λ : Finset I) (x : I → S) (g : (I → S) → ℝ) : ℝ := by
  classical exact ∑ ζ : Λ → S, g (patch Λ x ζ)

section SumOutside
variable [Fintype S]
/-- Unfolding `sumOutside` as a finite sum over `ζ : Λ → S`. -/
theorem sumOutside_def (Λ : Finset I) (x : I → S) (g : (I → S) → ℝ) :
    sumOutside Λ x g = by classical exact ∑ ζ : Λ → S, g (patch Λ x ζ) := by rfl
/-- Explicit `Finset.univ` sum representation of `sumOutside` under `[DecidableEq I]`. -/
theorem sumOutside_eq_sum_patch [DecidableEq I] (Λ : Finset I) (x : I → S) (g : (I → S) → ℝ) :
    sumOutside Λ x g = ∑ ζ : Λ → S, g (patch Λ x ζ) := by
  classical dsimp only [sumOutside]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
/-- `sumOutside Λ x g` depends only on coordinates of $x$ outside $\Lambda$. -/
theorem sumOutside_eq_of_agreeOn_compl {Λ : Finset I} {x y : I → S}
    (h : agreeOn ((Λ : Set I)ᶜ) x y) (g : (I → S) → ℝ) : sumOutside Λ x g = sumOutside Λ y g := by
  classical simp only [sumOutside_def]; exact Finset.sum_congr rfl fun ζ _ ↦
    congrArg g (patch_eq_of_agreeOn_compl h ζ)
/-- Summing outside the empty set evaluates $g$ at $x$. -/
@[simp] theorem sumOutside_empty (x : I → S) (g : (I → S) → ℝ) : sumOutside ∅ x g = g x := by
  classical rw [sumOutside_def, Finset.sum_eq_single ((∅ : Finset I).restrict x)]
  · simp
  · exact fun _ _ hne ↦ (hne (funext fun i ↦ (Finset.notMem_empty i.1 i.2).elim)).elim
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- Summing outside a singleton `{n}` sums `g (updateCoord x n s)` over `s : S`. -/
theorem sumOutside_singleton (n : I) (x : I → S) (g : (I → S) → ℝ) :
    sumOutside {n} x g = ∑ s : S, g (updateCoord x n s) := by
  classical rw [sumOutside_def]
  let e : (({n} : Finset I) → S) ≃ S :=
    ⟨fun ζ ↦ ζ ⟨n, Finset.mem_singleton_self n⟩, fun s _ ↦ s,
      fun ζ ↦ funext fun i ↦ by
        obtain rfl : i = ⟨n, Finset.mem_singleton_self n⟩ :=
          Subtype.ext (Finset.mem_singleton.mp i.2)
        rfl,
      fun _ ↦ rfl⟩
  convert Fintype.sum_equiv e (fun ζ ↦ g (patch {n} x ζ)) (fun s ↦ g (updateCoord x n s)) fun ζ ↦ ?_
  congr 1; ext k; rcases eq_or_ne k n with rfl | hk <;> [simp [e]; simp [hk, updateCoord_of_ne hk]]
/-- Outside sum of a constant function $c$. -/
theorem sumOutside_const (Λ : Finset I) (x : I → S) (c : ℝ) :
    sumOutside Λ x (fun _ ↦ c) = (Fintype.card S : ℝ) ^ Λ.card * c := by
  classical rw [sumOutside_def, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
/-- Additivity of `sumOutside` in the integrand. -/
theorem sumOutside_add (Λ : Finset I) (x : I → S) (f g : (I → S) → ℝ) :
    sumOutside Λ x (fun y ↦ f y + g y) = sumOutside Λ x f + sumOutside Λ x g := by
  classical simp only [sumOutside_def, Finset.sum_add_distrib]
/-- Scalar homogeneity on the left for `sumOutside`. -/
theorem sumOutside_mul_left (Λ : Finset I) (x : I → S) (c : ℝ) (g : (I → S) → ℝ) :
    sumOutside Λ x (fun y ↦ c * g y) = c * sumOutside Λ x g := by
  classical simp only [sumOutside_def, Finset.mul_sum]
/-- Scalar homogeneity on the right for `sumOutside`. -/
theorem sumOutside_mul_right (Λ : Finset I) (x : I → S) (g : (I → S) → ℝ) (c : ℝ) :
    sumOutside Λ x (fun y ↦ g y * c) = sumOutside Λ x g * c := by
  classical simp only [sumOutside_def, Finset.sum_mul]
/-- Nonnegativity of `sumOutside` for nonnegative functions. -/
theorem sumOutside_nonneg (Λ : Finset I) (x : I → S) {g : (I → S) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    0 ≤ sumOutside Λ x g := by classical exact Finset.sum_nonneg fun ζ _ ↦ hg _
/-- Pointwise lower bound `g x ≤ sumOutside Λ x g` for nonnegative `g`. -/
theorem le_sumOutside (Λ : Finset I) (x : I → S) {g : (I → S) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    g x ≤ sumOutside Λ x g := by
  let _ := Classical.decEq I
  rw [sumOutside_eq_sum_patch]
  simpa using Finset.single_le_sum (fun ζ _ ↦ hg (patch Λ x ζ)) (Finset.mem_univ (Λ.restrict x))
/-- Strict positivity of `sumOutside` for strictly positive functions when $S$ is nonempty. -/
theorem sumOutside_pos [Nonempty S] (Λ : Finset I) (x : I → S) {g : (I → S) → ℝ}
    (hg : ∀ y, 0 < g y) : 0 < sumOutside Λ x g := by
  classical rw [sumOutside_def]; exact Finset.sum_pos (fun ζ _ ↦ hg _) Finset.univ_nonempty
/-- Monotonicity of `sumOutside` in the integrand. -/
theorem sumOutside_mono (Λ : Finset I) (x : I → S) {f g : (I → S) → ℝ} (h : ∀ y, f y ≤ g y) :
    sumOutside Λ x f ≤ sumOutside Λ x g := by classical exact Finset.sum_le_sum fun ζ _ ↦ h _
/-- Continuity of `x ↦ sumOutside Λ x g` when $g$ is continuous. -/
theorem continuous_sumOutside [TopologicalSpace S] (Λ : Finset I) {g : (I → S) → ℝ}
    (hg : Continuous g) : Continuous fun x ↦ sumOutside Λ x g := by
  classical simp_rw [sumOutside_def]
  exact continuous_finsetSum _ fun ζ _ ↦ hg.comp (continuous_patch Λ ζ)
/-- Boundary measurability of `x ↦ sumOutside Λ x g` wrt `cylinderEvents (Λᶜ : Set I)`. -/
theorem measurable_sumOutside_cylinderEvents_compl [MeasurableSpace S] (Λ : Finset I)
    {g : (I → S) → ℝ} (hg : Measurable g) :
    Measurable[cylinderEvents (Λᶜ : Set I)] (fun x ↦ sumOutside Λ x g) := by
  classical simp_rw [sumOutside_def]
  exact Finset.measurable_sum _ fun ζ _ ↦ hg.comp (measurable_patch_cylinderEvents_compl Λ ζ)
/-- Product measurability of `x ↦ sumOutside Λ x g` when $g$ is measurable. -/
theorem measurable_sumOutside [MeasurableSpace S] (Λ : Finset I) {g : (I → S) → ℝ}
    (hg : Measurable g) : Measurable fun x ↦ sumOutside Λ x g :=
  (measurable_sumOutside_cylinderEvents_compl Λ hg).mono cylinderEvents_le_pi le_rfl
/-- Boundary strong measurability of `x ↦ sumOutside Λ x g` wrt `cylinderEvents (Λᶜ : Set I)`. -/
theorem stronglyMeasurable_sumOutside_cylinderEvents_compl [MeasurableSpace S] (Λ : Finset I)
    {g : (I → S) → ℝ} (hg : Measurable g) :
    StronglyMeasurable[cylinderEvents (Λᶜ : Set I)] (fun x ↦ sumOutside Λ x g) :=
  (measurable_sumOutside_cylinderEvents_compl Λ hg).stronglyMeasurable
/-- Nesting decomposition for $K \subseteq \Lambda$. -/
theorem sumOutside_subset_eq [DecidableEq I] {K Λ : Finset I} (hK : K ⊆ Λ) (x : I → S)
    (g : (I → S) → ℝ) : sumOutside Λ x g = sumOutside (Λ \ K) x (fun y ↦ sumOutside K y g) := by
  rw [sumOutside_eq_sum_patch, sumOutside_eq_sum_patch]
  simp_rw [sumOutside_eq_sum_patch, ← Fintype.sum_prod_type']
  let e : (Λ → S) ≃ (((Λ \ K : Finset I) → S) × (K → S)) :=
    ⟨fun ζ ↦ (fun i ↦ ζ ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩, fun i ↦ ζ ⟨i.1, hK i.2⟩),
     fun p i ↦ if hi : i.1 ∈ K then p.2 ⟨i.1, hi⟩ else p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩,
     fun _ ↦ funext fun i ↦ by by_cases hi : i.1 ∈ K <;> simp [hi],
     fun _ ↦ Prod.ext (funext fun i ↦ by simp [(Finset.mem_sdiff.mp i.2).2])
       (funext fun i ↦ by simp [i.2])⟩
  refine Fintype.sum_equiv e _ _ fun ζ ↦ ?_; congr 1; ext i
  by_cases hiK : i ∈ K
  · simp [e, hiK, hK hiK]
  · by_cases hiΛ : i ∈ Λ <;> [simp [e, hiK, hiΛ, Finset.mem_sdiff.mpr ⟨hiΛ, hiK⟩];
      simp [e, hiK, hiΛ, show i ∉ Λ \ K from fun h ↦ hiΛ (Finset.mem_sdiff.mp h).1]]
end SumOutside
end ConfigHelpers

/-! ### Ratio variations and extended-real guards -/

section RatioVariation
variable {I S : Type*}

/-- Lower ratio variation $\bar{r}_\Lambda(f) = \inf \{f(x)/f(y) : x_\Lambda = y_\Lambda\}$
(alias of `ProbabilityTheory.configRatioInf`). -/
noncomputable abbrev ratioInf (Λ : Set I) (f : (I → S) → ℝ) : ℝ := configRatioInf Λ f
/-- Extended-real lower ratio variation $\bar{r}_\Lambda(f)$ in $\mathbb{R}_{\ge 0}^\infty$
(alias of `ProbabilityTheory.configERatioInf`). -/
noncomputable abbrev eratioInf (Λ : Set I) (f : (I → S) → ℝ) : ℝ≥0∞ := configERatioInf Λ f
/-- Extended-real upper ratio variation $r_\Lambda(f)$ in $\mathbb{R}_{\ge 0}^\infty$
(alias of `ProbabilityTheory.configERatioSup`). -/
noncomputable abbrev eratioSup (Λ : Set I) (f : (I → S) → ℝ) : ℝ≥0∞ := configERatioSup Λ f
/-- Real upper ratio variation $r_\Lambda(f)$ via `ENNReal.toReal`
(alias of `ProbabilityTheory.configRatioSup`). -/
noncomputable abbrev ratioSup (Λ : Set I) (f : (I → S) → ℝ) : ℝ := configRatioSup Λ f
/-- Extended-real nonnegative logarithm guard mapping $\top \mapsto \top$. -/
noncomputable def posLog (u : ℝ≥0∞) : ℝ≥0∞ :=
  if u = ⊤ then ⊤ else ENNReal.ofReal (Real.log u.toReal)

/-- Definitional unfolding of `ratioInf`. -/
theorem ratioInf_def (Λ : Set I) (f : (I → S) → ℝ) :
    ratioInf Λ f = sInf {r : ℝ | ∃ x y, agreeOn Λ x y ∧ r = f x / f y} :=
  configRatioInf_def Λ f
/-- Definitional unfolding of `eratioInf`. -/
theorem eratioInf_def (Λ : Set I) (f : (I → S) → ℝ) : eratioInf Λ f =
    ⨅ (x : I → S) (y : I → S) (_ : agreeOn Λ x y), ENNReal.ofReal (f x / f y) :=
  configERatioInf_def Λ f
/-- Definitional unfolding of `eratioSup`. -/
theorem eratioSup_def (Λ : Set I) (f : (I → S) → ℝ) : eratioSup Λ f =
    ⨆ (x : I → S) (y : I → S) (_ : agreeOn Λ x y), ENNReal.ofReal (f x / f y) :=
  configERatioSup_def Λ f
/-- Definitional unfolding of `ratioSup`. -/
theorem ratioSup_def (Λ : Set I) (f : (I → S) → ℝ) :
    ratioSup Λ f = (eratioSup Λ f).toReal := configRatioSup_def Λ f
/-- Definitional unfolding of `posLog`. -/
theorem posLog_def (u : ℝ≥0∞) :
    posLog u = if u = ⊤ then ⊤ else ENNReal.ofReal (Real.log u.toReal) := by rfl

/-- Nonnegativity of `ratioInf` for nonnegative functions. -/
theorem ratioInf_nonneg {Λ : Set I} {f : (I → S) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ratioInf Λ f := configRatioInf_nonneg Λ hf
/-- `ratioInf Λ f ≤ 1` for strictly positive functions. -/
theorem ratioInf_le_one {Λ : Set I} {f : (I → S) → ℝ} (hf : ∀ x, 0 < f x) :
    ratioInf Λ f ≤ 1 := by
  rw [ratioInf_def]
  by_cases hne : Nonempty (I → S)
  · obtain ⟨x⟩ := hne
    exact csInf_le ⟨0, fun _ ⟨a, b, _, hr⟩ ↦ hr ▸ div_nonneg (hf a).le (hf b).le⟩
      ⟨x, x, agreeOn_refl Λ x, (div_self (hf x).ne').symm⟩
  · have he : {r : ℝ | ∃ x y : I → S, agreeOn Λ x y ∧ r = f x / f y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, _⟩ ↦ hne ⟨x⟩
    rw [he, Real.sInf_empty]; norm_num
/-- Lower-bound property `ratioInf Λ f ≤ f x / f y` when `agreeOn Λ x y`. -/
theorem ratioInf_le_div {Λ : Set I} {f : (I → S) → ℝ} (hf : ∀ x, 0 ≤ f x) {x y : I → S}
    (hxy : agreeOn Λ x y) : ratioInf Λ f ≤ f x / f y := configRatioInf_le_div hf hxy
/-- Greatest lower bound property for `ratioInf`. -/
theorem le_ratioInf [Nonempty (I → S)] {Λ : Set I} {f : (I → S) → ℝ} {r : ℝ}
    (h : ∀ x y, agreeOn Λ x y → r ≤ f x / f y) : r ≤ ratioInf Λ f := by
  obtain ⟨x⟩ := ‹Nonempty (I → S)›
  rw [ratioInf_def]
  exact le_csInf ⟨f x / f x, x, x, agreeOn_refl Λ x, rfl⟩ fun _ ⟨a, b, hab, hr⟩ ↦ hr ▸ h a b hab
/-- Monotonicity of `ratioInf` with respect to set inclusion. -/
theorem ratioInf_mono {Λ₁ Λ₂ : Set I} {f : (I → S) → ℝ} (hf : ∀ x, 0 ≤ f x) (hsub : Λ₁ ⊆ Λ₂) :
    ratioInf Λ₁ f ≤ ratioInf Λ₂ f := by
  by_cases hne : Nonempty (I → S)
  · exact le_ratioInf fun x y hxy ↦ ratioInf_le_div hf (agreeOn_mono hsub hxy)
  · have h1 : {r : ℝ | ∃ x y : I → S, agreeOn Λ₁ x y ∧ r = f x / f y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, _⟩ ↦ hne ⟨x⟩
    have h2 : {r : ℝ | ∃ x y : I → S, agreeOn Λ₂ x y ∧ r = f x / f y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, _⟩ ↦ hne ⟨x⟩
    rw [ratioInf_def, ratioInf_def, h1, h2]
/-- Strict positivity of `ratioInf Λ f` for positive continuous functions on nonempty compact
products. -/
theorem ratioInf_pos_of_continuous [TopologicalSpace S] [CompactSpace (I → S)] [Nonempty (I → S)]
    (Λ : Set I) {f : (I → S) → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_cont : Continuous f) :
    0 < ratioInf Λ f := by
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  exact (div_pos (hf_pos xmin) (hf_pos xmax)).trans_le (le_ratioInf fun x y _ ↦
    div_le_div₀ (hf_pos x).le (hmin (Set.mem_univ x)) (hf_pos y) (hmax (Set.mem_univ y)))

/-- Pointwise bound `eratioInf Λ f ≤ ENNReal.ofReal (f x / f y)` under `agreeOn Λ x y`. -/
theorem eratioInf_le_ofReal_div {Λ : Set I} {f : (I → S) → ℝ} {x y : I → S}
    (hxy : agreeOn Λ x y) : eratioInf Λ f ≤ ENNReal.ofReal (f x / f y) := by
  rw [eratioInf_def]; exact iInf₂_le_of_le x y (iInf_le _ hxy)
/-- Greatest lower bound property for `eratioInf`. -/
theorem le_eratioInf {Λ : Set I} {f : (I → S) → ℝ} {c : ℝ≥0∞}
    (h : ∀ x y, agreeOn Λ x y → c ≤ ENNReal.ofReal (f x / f y)) : c ≤ eratioInf Λ f := by
  rw [eratioInf_def]; exact le_iInf fun x ↦ le_iInf fun y ↦ le_iInf fun hxy ↦ h x y hxy
/-- `eratioInf Λ f ≤ 1` when `I → S` is nonempty and `f` is positive. -/
theorem eratioInf_le_one [Nonempty (I → S)] {Λ : Set I} {f : (I → S) → ℝ} (hf : ∀ x, 0 < f x) :
    eratioInf Λ f ≤ 1 := by
  obtain ⟨x⟩ := ‹Nonempty (I → S)›
  exact (eratioInf_le_ofReal_div (agreeOn_refl Λ x)).trans_eq (by simp [(hf x).ne'])
/-- Identification `eratioInf Λ f = ENNReal.ofReal (ratioInf Λ f)` for nonnegative `f`. -/
theorem eratioInf_eq_ofReal_ratioInf [Nonempty (I → S)] {Λ : Set I} {f : (I → S) → ℝ}
    (hf : ∀ x, 0 ≤ f x) : eratioInf Λ f = ENNReal.ofReal (ratioInf Λ f) := by
  obtain ⟨x₀⟩ := ‹Nonempty (I → S)›
  have hne : eratioInf Λ f ≠ ⊤ := ((eratioInf_le_ofReal_div (agreeOn_refl Λ x₀)).trans
    (by by_cases h0 : f x₀ = 0 <;> simp [h0]) |>.trans_lt ENNReal.one_lt_top).ne
  refine le_antisymm ?_ (le_eratioInf fun x y hxy ↦
    ENNReal.ofReal_le_ofReal (ratioInf_le_div hf hxy))
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (le_ratioInf fun x y hxy ↦ ((ENNReal.toReal_le_toReal hne
    ENNReal.ofReal_ne_top).mpr (eratioInf_le_ofReal_div hxy)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (hf x) (hf y))))

/-- Pointwise bound `ENNReal.ofReal (f x / f y) ≤ eratioSup Λ f` under `agreeOn Λ x y`. -/
theorem ofReal_div_le_eratioSup {Λ : Set I} {f : (I → S) → ℝ} {x y : I → S}
    (hxy : agreeOn Λ x y) : ENNReal.ofReal (f x / f y) ≤ eratioSup Λ f := by
  rw [eratioSup_def]; exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le hxy le_rfl))
/-- Least upper bound property for `eratioSup`. -/
theorem eratioSup_le {Λ : Set I} {f : (I → S) → ℝ} {c : ℝ≥0∞}
    (h : ∀ x y, agreeOn Λ x y → ENNReal.ofReal (f x / f y) ≤ c) : eratioSup Λ f ≤ c := by
  rw [eratioSup_def]; exact iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ h x y hxy
/-- Real-bound variant `eratioSup Λ f ≤ ENNReal.ofReal c` from pairwise ratio bounds. -/
theorem eratioSup_le_ofReal {Λ : Set I} {f : (I → S) → ℝ} {c : ℝ}
    (h : ∀ x y, agreeOn Λ x y → f x / f y ≤ c) : eratioSup Λ f ≤ ENNReal.ofReal c :=
  eratioSup_le fun x y hxy ↦ ENNReal.ofReal_le_ofReal (h x y hxy)
/-- `1 ≤ eratioSup Λ f` when `I → S` is nonempty and `f` is positive. -/
theorem one_le_eratioSup [Nonempty (I → S)] {Λ : Set I} {f : (I → S) → ℝ} (hf : ∀ x, 0 < f x) :
    1 ≤ eratioSup Λ f := by
  obtain ⟨x⟩ := ‹Nonempty (I → S)›
  exact (by simp [(hf x).ne'] : (1 : ℝ≥0∞) = ENNReal.ofReal (f x / f x)).trans_le
    (ofReal_div_le_eratioSup (agreeOn_refl Λ x))
/-- Antitonicity of `eratioSup` in the agreement set $\Lambda$. -/
theorem eratioSup_mono {Λ₁ Λ₂ : Set I} {f : (I → S) → ℝ} (hsub : Λ₁ ⊆ Λ₂) :
    eratioSup Λ₂ f ≤ eratioSup Λ₁ f := configERatioSup_mono f hsub
/-- Reciprocal relation `eratioSup Λ f = (eratioInf Λ f)⁻¹` for positive functions. -/
theorem eratioSup_eq_inv_eratioInf (Λ : Set I) {f : (I → S) → ℝ} (hf : ∀ x, 0 < f x) :
    eratioSup Λ f = (eratioInf Λ f)⁻¹ := configERatioSup_eq_inv_configERatioInf Λ hf
/-- Finiteness of `eratioSup Λ f` for positive continuous functions on a compact space. -/
theorem eratioSup_ne_top_of_continuous [TopologicalSpace S] [CompactSpace (I → S)] (Λ : Set I)
    {f : (I → S) → ℝ} (hf_pos : ∀ x, 0 < f x) (hf_cont : Continuous f) : eratioSup Λ f ≠ ⊤ := by
  by_cases hne : Nonempty (I → S)
  · obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
    refine ((eratioSup_le_ofReal (c := f xmax / f xmin) fun x y _ ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top).ne
    exact div_le_div₀ (hf_pos xmax).le (hmax (Set.mem_univ x)) (hf_pos xmin) (hmin (Set.mem_univ y))
  · simp [eratioSup_def, show IsEmpty (I → S) from not_nonempty_iff.mp hne]
/-- Identification `eratioSup Λ f = ENNReal.ofReal (ratioSup Λ f)` when `eratioSup Λ f ≠ ⊤`. -/
theorem eratioSup_eq_ofReal_ratioSup {Λ : Set I} {f : (I → S) → ℝ} (h : eratioSup Λ f ≠ ⊤) :
    eratioSup Λ f = ENNReal.ofReal (ratioSup Λ f) := by
  rw [ratioSup_def]; exact (ENNReal.ofReal_toReal h).symm

/-- Nonnegativity of `ratioSup`. -/
theorem ratioSup_nonneg (Λ : Set I) (f : (I → S) → ℝ) : 0 ≤ ratioSup Λ f := by
  rw [ratioSup_def]; exact ENNReal.toReal_nonneg
/-- Upper-bound property `f x / f y ≤ ratioSup Λ f` when `eratioSup Λ f ≠ ⊤` and `agreeOn Λ x y`. -/
theorem div_le_ratioSup {Λ : Set I} {f : (I → S) → ℝ} (htop : eratioSup Λ f ≠ ⊤) {x y : I → S}
    (hxy : agreeOn Λ x y) : f x / f y ≤ ratioSup Λ f := by
  by_cases hle : f x / f y ≤ 0
  · exact hle.trans (ratioSup_nonneg Λ f)
  · rw [← ENNReal.toReal_ofReal (not_le.mp hle).le, ratioSup_def]
    exact ENNReal.toReal_mono htop (ofReal_div_le_eratioSup hxy)
/-- Least upper bound property for `ratioSup` given a nonnegative bound `c`. -/
theorem ratioSup_le {Λ : Set I} {f : (I → S) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, agreeOn Λ x y → f x / f y ≤ c) : ratioSup Λ f ≤ c := by
  rw [ratioSup_def, ← ENNReal.toReal_ofReal hc]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eratioSup_le_ofReal h)
/-- `1 ≤ ratioSup Λ f` for positive `f` when `I → S` is nonempty and `eratioSup Λ f ≠ ⊤`. -/
theorem one_le_ratioSup_of_ne_top [Nonempty (I → S)] {Λ : Set I} {f : (I → S) → ℝ}
    (hf : ∀ x, 0 < f x) (htop : eratioSup Λ f ≠ ⊤) : 1 ≤ ratioSup Λ f := by
  simpa [ratioSup_def] using ENNReal.toReal_mono htop (one_le_eratioSup hf)
/-- `1 ≤ ratioSup Λ f` for positive continuous functions on nonempty compact products. -/
theorem one_le_ratioSup_of_continuous [TopologicalSpace S] [CompactSpace (I → S)]
    [Nonempty (I → S)] (Λ : Set I) {f : (I → S) → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_cont : Continuous f) : 1 ≤ ratioSup Λ f :=
  one_le_ratioSup_of_ne_top hf_pos (eratioSup_ne_top_of_continuous Λ hf_pos hf_cont)
/-- Strict positivity of `ratioSup Λ f` for positive continuous functions on nonempty compact
products. -/
theorem ratioSup_pos_of_continuous [TopologicalSpace S] [CompactSpace (I → S)]
    [Nonempty (I → S)] (Λ : Set I) {f : (I → S) → ℝ} (hf_pos : ∀ x, 0 < f x)
    (hf_cont : Continuous f) : 0 < ratioSup Λ f :=
  zero_lt_one.trans_le (one_le_ratioSup_of_continuous Λ hf_pos hf_cont)
/-- Antitonicity of `ratioSup` when `eratioSup Λ₁ f ≠ ⊤`. -/
theorem ratioSup_mono_of_ne_top {Λ₁ Λ₂ : Set I} {f : (I → S) → ℝ} (hsub : Λ₁ ⊆ Λ₂)
    (htop : eratioSup Λ₁ f ≠ ⊤) : ratioSup Λ₂ f ≤ ratioSup Λ₁ f := by
  rw [ratioSup_def, ratioSup_def]; exact ENNReal.toReal_mono htop (eratioSup_mono hsub)
/-- Antitonicity of `ratioSup` for positive continuous functions on compact products. -/
theorem ratioSup_mono_of_continuous [TopologicalSpace S] [CompactSpace (I → S)]
    {Λ₁ Λ₂ : Set I} {f : (I → S) → ℝ} (hsub : Λ₁ ⊆ Λ₂) (hf_pos : ∀ x, 0 < f x)
    (hf_cont : Continuous f) : ratioSup Λ₂ f ≤ ratioSup Λ₁ f :=
  ratioSup_mono_of_ne_top hsub (eratioSup_ne_top_of_continuous Λ₁ hf_pos hf_cont)
/-- Reciprocal identity `ratioSup Λ f = (ratioInf Λ f)⁻¹` for positive functions when `I → S`
is nonempty and `eratioSup Λ f ≠ ⊤`. -/
theorem ratioSup_eq_inv_ratioInf [Nonempty (I → S)] (Λ : Set I) {f : (I → S) → ℝ}
    (hf : ∀ x, 0 < f x) (htop : eratioSup Λ f ≠ ⊤) : ratioSup Λ f = (ratioInf Λ f)⁻¹ := by
  have hpos : 0 < ratioInf Λ f := (ratioInf_nonneg fun x ↦ (hf x).le).lt_of_ne' fun h0 ↦
    htop (by rw [eratioSup_eq_inv_eratioInf Λ hf,
      eratioInf_eq_ofReal_ratioInf fun x ↦ (hf x).le, h0, ENNReal.ofReal_zero, ENNReal.inv_zero])
  rw [ratioSup_def, eratioSup_eq_inv_eratioInf Λ hf,
    eratioInf_eq_ofReal_ratioInf fun x ↦ (hf x).le, ← ENNReal.ofReal_inv_of_pos hpos,
    ENNReal.toReal_ofReal (inv_pos.mpr hpos).le]
/-- Reciprocal identity `ratioInf Λ f = (ratioSup Λ f)⁻¹` for positive functions when `I → S`
is nonempty and `eratioSup Λ f ≠ ⊤`. -/
theorem ratioInf_eq_inv_ratioSup [Nonempty (I → S)] (Λ : Set I) {f : (I → S) → ℝ}
    (hf : ∀ x, 0 < f x) (htop : eratioSup Λ f ≠ ⊤) : ratioInf Λ f = (ratioSup Λ f)⁻¹ := by
  rw [ratioSup_eq_inv_ratioInf Λ hf htop, inv_inv]

/-- Splicing lower bound for `eratioInf` over `A ∩ B`. -/
theorem eratioInf_inter_ge (A B : Set I) {f : (I → S) → ℝ} (hf : ∀ x, 0 < f x) :
    eratioInf A f * eratioInf B f ≤ eratioInf (A ∩ B) f :=
  configERatioInf_inter_ge A B hf
/-- Splicing upper bound for `eratioSup` over `A ∩ B`. -/
theorem eratioSup_inter_le (A B : Set I) {f : (I → S) → ℝ} (hf : ∀ x, 0 < f x) :
    eratioSup (A ∩ B) f ≤ eratioSup A f * eratioSup B f :=
  configERatioSup_inter_le A B hf
/-- Integer-interval splicing lower bound for `eratioInf`. -/
theorem eratioInf_splice_ge (a b : ℤ) {f : (ℤ → S) → ℝ} (hf : ∀ x, 0 < f x) :
    eratioInf (Set.Iic b) f * eratioInf (Set.Ici a) f ≤ eratioInf (Set.Icc a b) f := by
  simpa [Set.Iic_inter_Ici] using eratioInf_inter_ge (Set.Iic b) (Set.Ici a) hf
/-- Integer-interval splicing upper bound for `eratioSup`. -/
theorem eratioSup_splice_le (a b : ℤ) {f : (ℤ → S) → ℝ} (hf : ∀ x, 0 < f x) :
    eratioSup (Set.Icc a b) f ≤ eratioSup (Set.Iic b) f * eratioSup (Set.Ici a) f := by
  simpa [Set.Iic_inter_Ici] using eratioSup_inter_le (Set.Iic b) (Set.Ici a) hf

/-- `posLog ⊤ = ⊤`. -/
@[simp] theorem posLog_top : posLog ⊤ = ⊤ := by simp [posLog_def]
/-- `posLog 1 = 0`. -/
@[simp] theorem posLog_one : posLog 1 = 0 := by simp [posLog_def]
/-- For $r \ge 1$, `posLog (ENNReal.ofReal r) = ENNReal.ofReal (Real.log r)`. -/
theorem posLog_ofReal_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    posLog (ENNReal.ofReal r) = ENNReal.ofReal (Real.log r) := by
  simp [posLog_def, ENNReal.toReal_ofReal (zero_le_one.trans hr)]
/-- `posLog u = ⊤ ↔ u = ⊤`. -/
@[simp] theorem posLog_eq_top_iff {u : ℝ≥0∞} : posLog u = ⊤ ↔ u = ⊤ := by
  by_cases hu : u = ⊤ <;> simp [posLog_def, hu, ENNReal.ofReal_ne_top]
/-- `posLog u < ⊤ ↔ u < ⊤`. -/
@[simp] theorem posLog_lt_top_iff {u : ℝ≥0∞} : posLog u < ⊤ ↔ u < ⊤ := by
  simp [lt_top_iff_ne_top]
/-- Monotonicity of `posLog` on $\mathbb{R}_{\ge 0}^\infty$. -/
theorem posLog_mono {u v : ℝ≥0∞} (huv : u ≤ v) : posLog u ≤ posLog v := by
  by_cases hv : v = ⊤; · simp [hv]
  have hu : u ≠ ⊤ := (huv.trans_lt (lt_top_iff_ne_top.mpr hv)).ne
  simp only [posLog_def, hu, hv, ↓reduceIte]
  by_cases hu0 : u = 0; · simp [hu0]
  exact ENNReal.ofReal_le_ofReal
    (Real.log_le_log (ENNReal.toReal_pos hu0 hu) (ENNReal.toReal_mono hv huv))
/-- Additivity `posLog (u * v) = posLog u + posLog v` for $u, v \ge 1$. -/
theorem posLog_mul {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    posLog (u * v) = posLog u + posLog v := by
  have hu0 : u ≠ 0 := ( zero_lt_one.trans_le hu ).ne'
  have hv0 : v ≠ 0 := ( zero_lt_one.trans_le hv ).ne'
  by_cases hut : u = ⊤; · simp [hut, ENNReal.top_mul hv0]
  by_cases hvt : v = ⊤; · simp [hvt, ENNReal.mul_top hu0]
  have huvt : u * v ≠ ⊤ := ENNReal.mul_ne_top hut hvt
  have hu1 : 1 ≤ u.toReal := by simpa using ENNReal.toReal_mono hut hu
  have hv1 : 1 ≤ v.toReal := by simpa using ENNReal.toReal_mono hvt hv
  simp only [posLog_def, hut, hvt, huvt, ↓reduceIte, ENNReal.toReal_mul]
  rw [Real.log_mul (zero_lt_one.trans_le hu1).ne' (zero_lt_one.trans_le hv1).ne',
    ENNReal.ofReal_add (Real.log_nonneg hu1) (Real.log_nonneg hv1)]
end RatioVariation

/-! ### DLR specifications, finite-volume Markov kernels, and Gibbs states -/

section Specifications

/-- A DLR specification $\{\phi_\Lambda\}_{\Lambda \in \mathcal{C}}$ on $S^I$. -/
structure Specification (I S : Type*) [Fintype S] [MeasurableSpace S] where
  /-- Probability weight $\phi_\Lambda(x)$ on finite volume $\Lambda$. -/
  phi : Finset I → (I → S) → ℝ
  /-- Nonnegativity $\phi_\Lambda \ge 0$. -/
  nonneg : ∀ Λ x, 0 ≤ phi Λ x
  /-- Measurability of $\phi_\Lambda$ for every finite $\Lambda$. -/
  measurable : ∀ Λ, Measurable (phi Λ)
  /-- Boundary normalization $\sum_{y \in [x]_{\Lambda^c}} \phi_\Lambda(y) = 1$ ($\Lambda \ne
  \emptyset$). -/
  sum_eq_one : ∀ Λ x, Λ.Nonempty → sumOutside Λ x (phi Λ) = 1
  /-- Consistency $\phi_\Lambda(x) = \phi_K(x) \sum_{y \in [x]_{K^c}} \phi_\Lambda(y)$ for
  nonempty $K \subseteq \Lambda$. -/
  consistent : ∀ {K Λ : Finset I}, K.Nonempty → K ⊆ Λ → ∀ x,
    phi Λ x = phi K x * sumOutside K x (phi Λ)

namespace Specification
section BasicProps
variable {I S : Type*} [Fintype S] [MeasurableSpace S] (V : Specification I S)

/-- Extensionality of specifications by pointwise equality of weights. -/
@[ext] theorem ext {V₁ V₂ : Specification I S} (h : ∀ Λ x, V₁.phi Λ x = V₂.phi Λ x) :
    V₁ = V₂ := by cases V₁; cases V₂; congr; ext Λ x; exact h Λ x
/-- Equality of specifications from equality of weight functions on every volume. -/
theorem eq_of_phi_eq {V₁ V₂ : Specification I S} (h : ∀ Λ, V₁.phi Λ = V₂.phi Λ) : V₁ = V₂ :=
  ext fun Λ x ↦ congrFun (h Λ) x

/-- Positivity of a specification: $\phi_\Lambda > 0$ for nonempty finite $\Lambda$. -/
def IsPositive : Prop := ∀ Λ x, Λ.Nonempty → 0 < V.phi Λ x
/-- Definitional unfolding of `Specification.IsPositive`. -/
theorem isPositive_def : V.IsPositive = ∀ Λ x, Λ.Nonempty → 0 < V.phi Λ x := by rfl
/-- Characterization of `Specification.IsPositive`. -/
@[grind =] theorem isPositive_iff :
    V.IsPositive ↔ ∀ Λ x, Λ.Nonempty → 0 < V.phi Λ x := Iff.rfl
/-- Continuity of a specification: $\phi_\Lambda$ is continuous for nonempty finite $\Lambda$. -/
def IsContinuous [TopologicalSpace S] : Prop := ∀ Λ, Λ.Nonempty → Continuous (V.phi Λ)
/-- Definitional unfolding of `Specification.IsContinuous`. -/
theorem isContinuous_def [TopologicalSpace S] :
    V.IsContinuous = ∀ Λ, Λ.Nonempty → Continuous (V.phi Λ) := by rfl
/-- Characterization of `Specification.IsContinuous`. -/
@[grind =] theorem isContinuous_iff [TopologicalSpace S] :
    V.IsContinuous ↔ ∀ Λ, Λ.Nonempty → Continuous (V.phi Λ) := Iff.rfl
/-- Shift invariance of a specification on $S^{\mathbb{Z}}$. -/
def IsShiftInvariant (V : Specification ℤ S) : Prop := ∀ (i : ℤ) (Λ : Finset ℤ) (x : ℤ → S),
  Λ.Nonempty → V.phi (Λ.map (Equiv.addLeft i).toEmbedding) x = V.phi Λ (shift i x)
/-- Definitional unfolding of `Specification.IsShiftInvariant`. -/
theorem isShiftInvariant_def (V : Specification ℤ S) : V.IsShiftInvariant = ∀ (i : ℤ)
    (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
      V.phi (Λ.map (Equiv.addLeft i).toEmbedding) x = V.phi Λ (shift i x) := by rfl
/-- Characterization of `Specification.IsShiftInvariant`. -/
@[grind =] theorem isShiftInvariant_iff (V : Specification ℤ S) : V.IsShiftInvariant ↔
    ∀ (i : ℤ) (Λ : Finset ℤ) (x : ℤ → S), Λ.Nonempty →
      V.phi (Λ.map (Equiv.addLeft i).toEmbedding) x = V.phi Λ (shift i x) := Iff.rfl

/-- Upper bound $\phi_\Lambda(x) \le 1$ for nonempty finite $\Lambda$. -/
theorem phi_le_one {Λ : Finset I} (hΛ : Λ.Nonempty) (x : I → S) : V.phi Λ x ≤ 1 :=
  (le_sumOutside Λ x (V.nonneg Λ)).trans_eq (V.sum_eq_one Λ x hΛ)

omit [MeasurableSpace S] in
/-- Transitivity of pairwise consistency: if consistency holds for $(K', K)$ and $(K, \Lambda)$
with $K' \subseteq K$, then it holds for $(K', \Lambda)$. -/
theorem consistent_trans {phi : Finset I → (I → S) → ℝ} {K' K Λ : Finset I} (hK'K : K' ⊆ K)
    (hK' : ∀ x, phi K x = phi K' x * sumOutside K' x (phi K))
    (hK : ∀ x, phi Λ x = phi K x * sumOutside K x (phi Λ)) (x : I → S) :
    phi Λ x = phi K' x * sumOutside K' x (phi Λ) := by
  classical
  have hsum : sumOutside K' x (phi Λ) = sumOutside K' x (phi K) * sumOutside K x (phi Λ) := by
    rw [sumOutside_def, sumOutside_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [hK (patch K' x ζ), sumOutside_eq_of_agreeOn_compl
      (agreeOn_mono (Set.compl_subset_compl.mpr hK'K) (agreeOn_patch_compl K' x ζ))]
  rw [hsum, ← mul_assoc, ← hK' x, hK x]

/-- Ratio consistency for positive specifications:
$\phi_K(x)/\phi_K(y) = \phi_\Lambda(x)/\phi_\Lambda(y)$ whenever $y$ is patched from $x$ on
nonempty $K \subseteq \Lambda$. -/
theorem phi_div_patch_eq (hpos : V.IsPositive) {K Λ : Finset I} (hK : K.Nonempty) (hKΛ : K ⊆ Λ)
    (x : I → S) (ζ : K → S) :
    V.phi K x / V.phi K (patch K x ζ) = V.phi Λ x / V.phi Λ (patch K x ζ) := by
  have ⟨i₀, _⟩ := hK
  have : Nonempty S := ⟨x i₀⟩
  have hZ : sumOutside K x (V.phi Λ) ≠ 0 :=
    (sumOutside_pos K x fun y ↦ hpos Λ y (hK.mono hKΛ)).ne'
  rw [V.consistent hK hKΛ x, V.consistent hK hKΛ (patch K x ζ),
    sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl K x ζ), mul_div_mul_right _ _ hZ]

omit [MeasurableSpace S] in
/-- Equivalence between multiplicative consistency and ratio consistency on $K \subseteq \Lambda$
for positive functions normalized on $K$. -/
theorem consistent_iff_div_patch_eq {K : Finset I} {phiK phiΛ : (I → S) → ℝ}
    (hposK : ∀ x, 0 < phiK x) (hposΛ : ∀ x, 0 < phiΛ x)
    (hsumK : ∀ x, sumOutside K x phiK = 1) :
    (∀ x, phiΛ x = phiK x * sumOutside K x phiΛ) ↔
      ∀ x xStar : I → S, phiK x / phiK (patch K x (K.restrict xStar)) =
        phiΛ x / phiΛ (patch K x (K.restrict xStar)) := by
  classical
  refine ⟨fun h x xStar ↦ ?_, fun h x ↦ ?_⟩
  · by_cases hK : K.Nonempty
    · obtain ⟨i₀, _⟩ := hK; have : Nonempty S := ⟨x i₀⟩
      have hZ : sumOutside K x phiΛ ≠ 0 := (sumOutside_pos K x hposΛ).ne'
      rw [h x, h (patch K x (K.restrict xStar)),
        sumOutside_eq_of_agreeOn_compl (agreeOn_patch_compl K x _), mul_div_mul_right _ _ hZ]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hK; simp [(hposK x).ne', (hposΛ x).ne']
  · have hcross : ∀ ζ : K → S, phiΛ x * phiK (patch K x ζ) = phiK x * phiΛ (patch K x ζ) := by
      intro ζ
      have hr := h x (patch K x ζ); rw [restrict_patch] at hr
      exact ((div_eq_div_iff (hposK _).ne' (hposΛ _).ne').mp hr).symm
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (K → S)) = Finset.univ)
      fun ζ _ ↦ hcross ζ
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← sumOutside_def, ← sumOutside_def, hsumK x,
      mul_one] at hsum
    exact hsum

/-- Canonical finite-volume Markov kernel $\gamma_\Lambda^\mathcal{V}(x, \cdot)$. -/
noncomputable def volKernel (Λ : Finset I) : Kernel (I → S) (I → S) := by
  let _ := Classical.decEq I
  exact
    { toFun := fun x ↦ if Λ.Nonempty then
        ∑ ζ : Λ → S, ENNReal.ofReal (V.phi Λ (patch Λ x ζ)) • Measure.dirac (patch Λ x ζ)
      else Measure.dirac x
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
        by_cases hΛ : Λ.Nonempty
        · simp only [hΛ, ↓reduceIte, ← Measure.sum_fintype, Measure.sum_apply _ hE, tsum_fintype,
            smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
          exact Finset.measurable_sum _ fun ζ _ ↦ Measurable.mul
            (ENNReal.measurable_ofReal.comp ((V.measurable Λ).comp (measurable_patch Λ ζ)))
            ((measurable_const.indicator hE).comp (measurable_patch Λ ζ))
        · simp only [hΛ, ↓reduceIte, Measure.dirac_apply' _ hE]
          exact measurable_const.indicator hE }
/-- Evaluation of `V.volKernel` at `∅` is `Measure.dirac`. -/
@[simp] theorem volKernel_empty (x : I → S) : V.volKernel ∅ x = Measure.dirac x := by
  let _ := Classical.decEq I; simp [volKernel]
/-- Evaluation of `V.volKernel` at a nonempty finite volume $\Lambda$. -/
theorem volKernel_apply {Λ : Finset I} (hΛ : Λ.Nonempty) (x : I → S) :
    V.volKernel Λ x = by
      let _ := Classical.decEq I
      exact ∑ ζ : Λ → S, ENNReal.ofReal (V.phi Λ (patch Λ x ζ)) • Measure.dirac (patch Λ x ζ) := by
  let _ := Classical.decEq I; simp only [volKernel, Kernel.coe_mk, hΛ, ↓reduceIte]
/-- `V.volKernel Λ` is a Markov kernel for every finite $\Lambda$. -/
scoped instance instIsMarkovKernelVolKernel (Λ : Finset I) : IsMarkovKernel (V.volKernel Λ) where
  isProbabilityMeasure x := by
    let _ := Classical.decEq I; by_cases hΛ : Λ.Nonempty
    · refine ⟨?_⟩
      rw [V.volKernel_apply hΛ x, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
        tsum_fintype]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg (fun ζ _ ↦ V.nonneg Λ _), ← sumOutside_eq_sum_patch,
        V.sum_eq_one Λ x hΛ, ENNReal.ofReal_one]
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hΛ; rw [V.volKernel_empty x]; infer_instance
/-- The kernel family `V.volKernel` is boundary-only. -/
theorem isBoundaryOnlyVolKernel : IsBoundaryOnlyVolKernel V.volKernel := by
  let _ := Classical.decEq I; intro Λ η ζ heq; by_cases hΛ : Λ.Nonempty
  · rw [V.volKernel_apply hΛ η, V.volKernel_apply hΛ ζ]
    exact Finset.sum_congr rfl fun ξ _ ↦ by
      rw [patch_eq_of_agreeOn_compl (agreeOn_iff.mpr fun k hk ↦ heq k (by simpa using hk)) ξ]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hΛ
    rw [funext fun k ↦ heq k (Finset.notMem_empty k)]

/-- Conditional expectation $\pi_\Lambda^\mathcal{V}(g \mid x)$. -/
noncomputable def piEval (Λ : Finset I) (g : (I → S) → ℝ) (x : I → S) : ℝ :=
  sumOutside Λ x (fun y ↦ V.phi Λ y * g y)
/-- Unapplied definitional unfolding of `Specification.piEval`. -/
theorem piEval_def (Λ : Finset I) (g : (I → S) → ℝ) :
    V.piEval Λ g = fun x ↦ sumOutside Λ x (fun y ↦ V.phi Λ y * g y) := by rfl
/-- Pointwise evaluation of `Specification.piEval`. -/
theorem piEval_apply (Λ : Finset I) (g : (I → S) → ℝ) (x : I → S) :
    V.piEval Λ g x = sumOutside Λ x (fun y ↦ V.phi Λ y * g y) := by rfl
/-- Conditional probability $\pi_\Lambda^\mathcal{V}(E \mid x)$ of an event $E$. -/
noncomputable def piSet (Λ : Finset I) (E : Set (I → S)) (x : I → S) : ℝ :=
  V.piEval Λ (E.indicator 1) x
/-- Unapplied definitional unfolding of `Specification.piSet`. -/
theorem piSet_def (Λ : Finset I) (E : Set (I → S)) :
    V.piSet Λ E = V.piEval Λ (E.indicator 1) := by rfl
/-- Pointwise evaluation of `Specification.piSet`. -/
theorem piSet_apply (Λ : Finset I) (E : Set (I → S)) (x : I → S) :
    V.piSet Λ E x = V.piEval Λ (E.indicator 1) x := by rfl
/-- Conditional probability $\pi_\Lambda^\mathcal{V}([z]_\Lambda \mid x)$ of a cylinder. -/
noncomputable def piCyl (Λ : Finset I) (z x : I → S) : ℝ := V.piSet Λ (cylinder Λ z) x
/-- Unapplied definitional unfolding of `Specification.piCyl`. -/
theorem piCyl_def (Λ : Finset I) (z : I → S) :
    V.piCyl Λ z = V.piSet Λ (cylinder Λ z) := by rfl
/-- Pointwise unfolding of `Specification.piCyl` as `V.piSet Λ (cylinder Λ z) x`. -/
theorem piCyl_apply (Λ : Finset I) (z x : I → S) :
    V.piCyl Λ z x = V.piSet Λ (cylinder Λ z) x := by rfl
/-- Evaluation of `V.piCyl Λ z x` as $\phi_\Lambda(z_\Lambda x_{\Lambda^c})$. -/
@[simp] theorem piCyl_eq_phi_patch (Λ : Finset I) (z x : I → S) :
    V.piCyl Λ z x = V.phi Λ (patch Λ x (Λ.restrict z)) := by
  let _ := Classical.decEq I
  rw [piCyl, piSet, piEval, sumOutside_eq_sum_patch, Finset.sum_eq_single (Λ.restrict z)]
  · simp [patch_mem_cylinder_iff]
  · intro ζ _ hne; simp [Set.indicator_of_notMem (by rwa [patch_mem_cylinder_iff])]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
/-- Self-evaluation $\pi_\Lambda^\mathcal{V}([x]_\Lambda \mid x) = \phi_\Lambda(x)$. -/
theorem piCyl_self (Λ : Finset I) (x : I → S) : V.piCyl Λ x x = V.phi Λ x := by simp

/-- Integral of a measurable function against `V.volKernel Λ x` when $\Lambda$ is nonempty. -/
theorem integral_volKernel_of_nonempty {Λ : Finset I} (hΛ : Λ.Nonempty) (x : I → S)
    {g : (I → S) → ℝ} (hg : Measurable g) :
    ∫ y, g (spliceConfig Λ y x) ∂(V.volKernel Λ x) = V.piEval Λ g x := by
  classical
  have hgsp : Measurable fun y ↦ g (spliceConfig Λ y x) :=
    hg.comp ((measurable_uncurry_spliceConfig Λ).comp (measurable_id.prodMk measurable_const))
  rw [V.volKernel_apply hΛ x, integral_finsetSum_measure (fun ζ _ ↦
    (integrable_dirac' hgsp.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top),
    piEval, sumOutside_def]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (V.nonneg Λ _),
    integral_dirac' _ _ hgsp.stronglyMeasurable, spliceConfig_patch, smul_eq_mul]

/-- Continuity of a specification implies the Feller property for `V.volKernel`. -/
theorem isFellerVolKernel_of_isContinuous [Countable I] [TopologicalSpace S] [DiscreteTopology S]
    [BorelSpace S] (hcont : V.IsContinuous) : IsFellerVolKernel V.volKernel := by
  intro Λ f; by_cases hΛ : Λ.Nonempty
  · rw [show (fun x ↦ ∫ y, f (spliceConfig Λ y x) ∂(V.volKernel Λ x)) = V.piEval Λ f from
      funext fun x ↦ V.integral_volKernel_of_nonempty hΛ x f.continuous.measurable]
    exact continuous_sumOutside Λ ((hcont Λ hΛ).mul f.continuous)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hΛ
    rw [show (fun x ↦ ∫ y, f (spliceConfig ∅ y x) ∂(V.volKernel ∅ x)) = f from
      funext fun x ↦ by simp [V.volKernel_empty, integral_const]]; exact f.continuous

/-- A probability measure $\mu$ is a Gibbs state for $\mathcal{V}$. -/
def IsGibbsState (μ : Measure (I → S)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (Λ : Finset I), Λ.Nonempty → ∀ z : I → S,
    μ[(cylinder Λ z).indicator (1 : (I → S) → ℝ) | cylinderEvents (Λᶜ : Set I)] =ᵐ[μ]
      fun x ↦ sumOutside Λ x (fun y ↦ V.phi Λ y * (cylinder Λ z).indicator 1 y)
/-- Definitional unfolding of `Specification.IsGibbsState`. -/
theorem isGibbsState_def (μ : Measure (I → S)) : V.IsGibbsState μ = (IsProbabilityMeasure μ ∧
    ∀ (Λ : Finset I), Λ.Nonempty → ∀ z : I → S,
      μ[(cylinder Λ z).indicator (1 : (I → S) → ℝ) | cylinderEvents (Λᶜ : Set I)] =ᵐ[μ]
        fun x ↦ sumOutside Λ x (fun y ↦ V.phi Λ y * (cylinder Λ z).indicator 1 y)) := by rfl
/-- Characterization of `Specification.IsGibbsState`. -/
@[grind =] theorem isGibbsState_iff (μ : Measure (I → S)) : V.IsGibbsState μ ↔
    IsProbabilityMeasure μ ∧ ∀ (Λ : Finset I), Λ.Nonempty → ∀ z : I → S,
      μ[(cylinder Λ z).indicator (1 : (I → S) → ℝ) | cylinderEvents (Λᶜ : Set I)] =ᵐ[μ]
        fun x ↦ sumOutside Λ x (fun y ↦ V.phi Λ y * (cylinder Λ z).indicator 1 y) := Iff.rfl

omit [Fintype S] in
private lemma nonempty_of_prob (μ : Measure (I → S)) [IsProbabilityMeasure μ] :
    Nonempty (I → S) := by
  by_contra h; have h1 := ‹IsProbabilityMeasure μ›.measure_univ
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1; exact zero_ne_one h1

private lemma integral_volKernel_indicator_inter {Λ : Finset I} (hΛ : Λ.Nonempty)
    {C B : Set (I → S)} (hC : MeasurableSet C) (hB : MeasurableSet[cylinderEvents (Λᶜ : Set I)] B)
    (x : I → S) :
    ∫ y, (C ∩ B).indicator (1 : (I → S) → ℝ) (spliceConfig Λ y x) ∂(V.volKernel Λ x) =
      B.indicator (V.piSet Λ C) x := by
  let _ := Classical.decEq I
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
  rw [V.integral_volKernel_of_nonempty hΛ x (g := (C ∩ B).indicator (1 : (I → S) → ℝ))
    (measurable_const.indicator (hC.inter hB_pi)), piEval, sumOutside_eq_sum_patch]
  have hsplit : (∑ ζ : Λ → S, V.phi Λ (patch Λ x ζ) * (C ∩ B).indicator 1 (patch Λ x ζ)) =
      ∑ ζ : Λ → S, B.indicator (1 : (I → S) → ℝ) x *
        (V.phi Λ (patch Λ x ζ) * C.indicator 1 (patch Λ x ζ)) := Finset.sum_congr rfl fun ζ _ ↦ by
    have hBy := eq_of_measurable_cylinderEvents_of_agreeOn (f := B.indicator (1 : (I → S) → ℝ))
      (measurable_const.indicator hB) (agreeOn_patch_compl Λ x ζ)
    by_cases hxB : x ∈ B <;> by_cases hyC : patch Λ x ζ ∈ C <;>
      [(have hyB : patch Λ x ζ ∈ B := by by_contra hn; simp [hxB, hn] at hBy
        simp [hxB, hyC, hyB]);
       simp [hxB, hyC];
       (have hyB : patch Λ x ζ ∉ B := fun hn ↦ by simp [hxB, hn] at hBy
        simp [hxB, hyC, hyB]);
       simp [hxB, hyC]]
  rw [hsplit, ← Finset.mul_sum]; by_cases hxB : x ∈ B <;>
    simp [hxB, piSet, piEval, sumOutside_eq_sum_patch]

/-- Equivalence between `V.IsGibbsState μ` and finite-volume DLR compatibility
`IsVolDLRCompatible V.volKernel μ`. -/
theorem isGibbsState_iff_isVolDLRCompatible [MeasurableSingletonClass S] (μ : Measure (I → S)) :
    V.IsGibbsState μ ↔ IsProbabilityMeasure μ ∧ IsVolDLRCompatible V.volKernel μ := by
  classical
  refine ⟨fun ⟨hprob, hgibbs⟩ ↦ ⟨hprob, fun Λ g hg ⟨M, hM⟩ ↦ ?_⟩, fun ⟨hprob, hdlr⟩ ↦ ⟨hprob, ?_⟩⟩
  · by_cases hΛ : Λ.Nonempty; swap
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hΛ; congr with ξ; simp [integral_const]
    obtain ⟨x₀⟩ := nonempty_of_prob μ
    let Φ : (I → S) × (I → S) → (I → S) := fun p ↦ spliceConfig Λ p.2 p.1
    have hΦ : Measurable Φ := (measurable_uncurry_spliceConfig Λ).comp measurable_swap
    let ν : Measure (I → S) := (μ ⊗ₘ V.volKernel Λ).map Φ
    have hprobν : IsProbabilityMeasure ν := inferInstance
    have hμν : μ = ν := by
      refine ext_of_generate_finite (squareCylinders fun _ ↦ {s : Set S | MeasurableSet s})
        generateFrom_squareCylinders.symm (isPiSystem_squareCylinders
          (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) fun _ ↦ MeasurableSet.univ)
        (fun E hE ↦ ?_) (by rw [measure_univ, hprobν.measure_univ])
      obtain ⟨Γ, t, _, rfl⟩ := hE; let B : Set (I → S) := ((Γ \ Λ : Finset I) : Set I).pi t
      have hB_meas : MeasurableSet[cylinderEvents (Λᶜ : Set I)] B := by
        dsimp only [B]; rw [Set.pi_def]
        exact MeasurableSet.biInter (Γ \ Λ).countable_toSet fun k hk ↦
          (measurable_cylinderEvent_apply (Finset.mem_sdiff.mp (Finset.mem_coe.mp hk)).2)
            MeasurableSet.of_discrete
      have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB_meas
      let P : Finset (Λ → S) := Finset.univ.filter fun ζ ↦ ∀ i : Λ, i.1 ∈ Γ → ζ i ∈ t i.1
      have hsplit : ((Γ : Set I).pi t) = ⋃ ζ ∈ P, (cylinder Λ (patch Λ x₀ ζ) ∩ B) := by
        ext x; simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_inter_iff,
          SymbolicDynamics.FullShift.mem_cylinder, P, Finset.mem_filter, Finset.mem_univ,
          true_and, B]
        refine ⟨fun hx ↦ ⟨Λ.restrict x, ⟨fun i hi ↦ hx i.1 hi, fun i hi ↦ by
          simp [Finset.restrict_def, hi], fun i hi ↦ hx i (Finset.mem_sdiff.mp hi).1⟩⟩,
          fun ⟨ζ, hζ1, hζ2, hζ3⟩ i hi ↦ ?_⟩
        by_cases hiΛ : i ∈ Λ
        · rw [hζ2 i hiΛ, patch_of_mem hiΛ]; exact hζ1 ⟨i, hiΛ⟩ hi
        · exact hζ3 i (Finset.mem_sdiff.mpr ⟨hi, hiΛ⟩)
      have hdisj : PairwiseDisjoint (P : Set (Λ → S)) fun ζ ↦ cylinder Λ (patch Λ x₀ ζ) ∩ B := by
        intro ζ₁ _ ζ₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
        rintro x ⟨hx₁, _⟩ ⟨hx₂, _⟩
        exact hne (funext fun ⟨i, hi⟩ ↦ (by simpa [hi] using hx₁ i hi : x i = ζ₁ ⟨i, hi⟩).symm.trans
          (by simpa [hi] using hx₂ i hi))
      rw [hsplit, measure_biUnion_finset hdisj fun _ _ ↦ (measurableSet_cylinder Λ _).inter hB_pi,
        measure_biUnion_finset hdisj fun _ _ ↦ (measurableSet_cylinder Λ _).inter hB_pi]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      let C := cylinder Λ (patch Λ x₀ ζ); have hC : MeasurableSet C := measurableSet_cylinder Λ _
      have hC_int : Integrable (C.indicator (1 : (I → S) → ℝ)) μ :=
        (integrable_const (1 : ℝ)).indicator hC
      have hLHS : μ.real (C ∩ B) = ∫ x in B, V.piCyl Λ (patch Λ x₀ ζ) x ∂μ := by
        rw [← integral_indicator_one (hC.inter hB_pi),
          show (C ∩ B).indicator (1 : (I → S) → ℝ) = B.indicator (C.indicator 1) from by
            ext x; by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;> simp [hxB, hxC],
          integral_indicator hB_pi, ← setIntegral_condExp cylinderEvents_le_pi hC_int hB_meas]
        exact setIntegral_congr_ae hB_pi ((hgibbs Λ hΛ _).mono fun x hx _ ↦ hx)
      have hRHS : ν.real (C ∩ B) = ∫ x in B, V.piCyl Λ (patch Λ x₀ ζ) x ∂μ := by
        have hCB_m : Measurable ((C ∩ B).indicator (1 : (I → S) → ℝ)) :=
          measurable_const.indicator (hC.inter hB_pi)
        have hint_c : Integrable (fun p ↦ (C ∩ B).indicator (1 : (I → S) → ℝ) (Φ p))
            (μ ⊗ₘ V.volKernel Λ) := Integrable.of_bound (hCB_m.comp hΦ).aestronglyMeasurable 1
          (Eventually.of_forall fun p ↦ by by_cases hp : Φ p ∈ C ∩ B <;> simp [hp])
        dsimp only [ν]; rw [← integral_indicator_one (hC.inter hB_pi),
          integral_map hΦ.aemeasurable hCB_m.aestronglyMeasurable, Measure.integral_compProd hint_c]
        dsimp only [Φ]
        simp_rw [show ∀ x, (∫ y, (C ∩ B).indicator (1 : (I → S) → ℝ)
            (spliceConfig Λ y x) ∂(V.volKernel Λ x)) = B.indicator (V.piCyl Λ (patch Λ x₀ ζ)) x
          from fun x ↦ V.integral_volKernel_indicator_inter hΛ hC hB_meas x,
          integral_indicator hB_pi]
      have hreal : μ.real (C ∩ B) = ν.real (C ∩ B) := hLHS.trans hRHS.symm
      simp only [measureReal_def] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp hreal
    have hint_g : Integrable (fun p ↦ g (Φ p)) (μ ⊗ₘ V.volKernel Λ) :=
      Integrable.of_bound (hg.comp hΦ).aestronglyMeasurable M
        (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hM (Φ p))
    calc ∫ ξ, g ξ ∂μ = ∫ ξ, g ξ ∂ν := by rw [hμν]
      _ = ∫ p, g (Φ p) ∂(μ ⊗ₘ V.volKernel Λ) := integral_map hΦ.aemeasurable hg.aestronglyMeasurable
      _ = ∫ ξ, (∫ ξ', g (spliceConfig Λ ξ' ξ) ∂(V.volKernel Λ ξ)) ∂μ :=
        Measure.integral_compProd hint_g
  · intro Λ hΛ z; have hC : MeasurableSet (cylinder Λ z) := measurableSet_cylinder Λ z
    have hsm : StronglyMeasurable[cylinderEvents (Λᶜ : Set I)]
        (fun x ↦ sumOutside Λ x (fun y ↦ V.phi Λ y * (cylinder Λ z).indicator 1 y)) :=
      stronglyMeasurable_sumOutside_cylinderEvents_compl Λ
        ((V.measurable Λ).mul (measurable_const.indicator hC))
    refine (ae_eq_condExp_of_forall_setIntegral_eq cylinderEvents_le_pi
      ((integrable_const (1 : ℝ)).indicator hC) (fun B _ _ ↦ (Integrable.of_bound
        (hsm.mono cylinderEvents_le_pi).aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact (sumOutside_mono Λ x fun y ↦ by by_cases hy : y ∈ cylinder Λ z <;>
              simp [hy, V.nonneg Λ y]).trans_eq (V.sum_eq_one Λ x hΛ)
          · exact sumOutside_nonneg Λ x fun y ↦
              mul_nonneg (V.nonneg Λ y) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)))
        |>.integrableOn) (fun B hB _ ↦ ?_) hsm.aestronglyMeasurable).symm
    have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
    let g : (I → S) → ℝ := (cylinder Λ z ∩ B).indicator 1
    have hdlr_g := hdlr Λ g (measurable_const.indicator (hC.inter hB_pi))
      ⟨1, fun ξ ↦ by by_cases hξ : ξ ∈ cylinder Λ z ∩ B <;> simp [g, hξ]⟩
    rw [show ∫ x in B, sumOutside Λ x (fun y ↦ V.phi Λ y * (cylinder Λ z).indicator 1 y) ∂μ =
        ∫ x, (∫ y, g (spliceConfig Λ y x) ∂(V.volKernel Λ x)) ∂μ from by
      rw [← integral_indicator hB_pi]; exact integral_congr_ae (Eventually.of_forall fun x ↦
        (V.integral_volKernel_indicator_inter hΛ hC hB x).symm), ← hdlr_g,
      show ∫ x, g x ∂μ = ∫ x in B, (cylinder Λ z).indicator (1 : (I → S) → ℝ) x ∂μ from by
      rw [show g = B.indicator ((cylinder Λ z).indicator 1) from by
        ext x; by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ cylinder Λ z <;> simp [g, hxB, hxC],
        integral_indicator hB_pi]]; rfl

private lemma condExp_inter_cylinder_eq [MeasurableSingletonClass S]
    {μ : Measure (I → S)} [IsProbabilityMeasure μ] {L Γ : Finset I} (hL : L.Nonempty) (hLΓ : L ⊆ Γ)
    {D : Set (I → S)} (hD_meas : MeasurableSet[cylinderEvents (Lᶜ : Set I)] D)
    {z : I → S} {w : Γ → S}
    (hcompL : ∀ z' : I → S, μ[(cylinder L z').indicator (1 : (I → S) → ℝ) |
      cylinderEvents (Lᶜ : Set I)] =ᵐ[μ] fun x ↦ V.phi L (patch L x (L.restrict z')))
    (hD_patch : ∀ x ∈ D, patch L x (L.restrict z) = patch Γ x w) :
    μ[(cylinder L z ∩ D).indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)] =ᵐ[μ]
      fun x ↦ V.phi L (patch Γ x w) *
        μ[D.indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)] x := by
  classical
  have hD_pi : MeasurableSet D := cylinderEvents_le_pi D hD_meas
  have hCD_int : Integrable ((cylinder L z ∩ D).indicator (1 : (I → S) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator ((measurableSet_cylinder L z).inter hD_pi)
  have hD_int : Integrable (D.indicator (1 : (I → S) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hD_pi
  have hC_int : Integrable ((cylinder L z).indicator (1 : (I → S) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_cylinder L z)
  have hphi_sm : StronglyMeasurable[cylinderEvents (Γᶜ : Set I)]
      (fun x ↦ V.phi L (patch Γ x w)) :=
    ((V.measurable L).comp (measurable_patch_cylinderEvents_compl Γ w)).stronglyMeasurable
  have hphi_aem : AEStronglyMeasurable (fun x ↦ V.phi L (patch Γ x w)) μ :=
    (hphi_sm.mono cylinderEvents_le_pi).aestronglyMeasurable
  have hmul_int : Integrable ((fun x ↦ V.phi L (patch Γ x w)) * D.indicator (1 : (I → S) → ℝ)) μ :=
    hD_int.bdd_mul hphi_aem (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (V.nonneg L _)]; exact V.phi_le_one hL _)
  have hmul_ce := condExp_mul_of_stronglyMeasurable_left hphi_sm hmul_int hD_int
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (cylinderEvents_le_pi (Δ := (Γᶜ : Set I)))
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun _ _ _ ↦ (integrable_condExp.bdd_mul
      hphi_aem (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (V.nonneg L _)]; exact V.phi_le_one hL _)).integrableOn)
    (fun B hB _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable
    (hphi_sm.mul stronglyMeasurable_condExp).aestronglyMeasurable
  have hB_pi : MeasurableSet B := cylinderEvents_le_pi B hB
  have hLHS : ∫ x in B, μ[(cylinder L z ∩ D).indicator (1 : (I → S) → ℝ) |
      cylinderEvents (Γᶜ : Set I)] x ∂μ = ∫ x in B ∩ D, V.phi L (patch Γ x w) ∂μ := by
    rw [setIntegral_condExp (cylinderEvents_le_pi (Δ := (Γᶜ : Set I))) hCD_int hB,
      ← integral_indicator hB_pi,
      show B.indicator ((cylinder L z ∩ D).indicator (1 : (I → S) → ℝ)) =
        (B ∩ D).indicator ((cylinder L z).indicator 1) from by
        ext x; by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ D <;>
          by_cases h3 : x ∈ cylinder L z <;> simp [h1, h2, h3],
      integral_indicator (hB_pi.inter hD_pi),
      ← setIntegral_condExp (cylinderEvents_le_pi (Δ := (Lᶜ : Set I))) hC_int
        ((cylinderEvents_mono (Set.compl_subset_compl.mpr hLΓ) B hB).inter hD_meas)]
    refine setIntegral_congr_ae (hB_pi.inter hD_pi) ?_
    filter_upwards [hcompL z] with x hx hxBD; rw [hx, hD_patch x hxBD.2]
  have hRHS : ∫ x in B, V.phi L (patch Γ x w) *
        μ[D.indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)] x ∂μ =
      ∫ x in B ∩ D, V.phi L (patch Γ x w) ∂μ := by
    change ∫ x in B, ((fun x ↦ V.phi L (patch Γ x w)) *
      μ[D.indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)]) x ∂μ = _
    rw [setIntegral_congr_ae hB_pi (hmul_ce.mono fun x hx _ ↦ hx.symm),
      setIntegral_condExp (cylinderEvents_le_pi (Δ := (Γᶜ : Set I))) hmul_int hB,
      ← integral_indicator hB_pi,
      show B.indicator ((fun x ↦ V.phi L (patch Γ x w)) * D.indicator (1 : (I → S) → ℝ)) =
        (B ∩ D).indicator (fun x ↦ V.phi L (patch Γ x w)) from by
        ext x; by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ D <;> simp [h1, h2],
      integral_indicator (hB_pi.inter hD_pi)]
  exact hLHS.trans hRHS.symm

/-- Dobrushin's characterization of Gibbs states for positive specifications via single-site
conditional probabilities. -/
theorem isGibbsState_iff_singletons [MeasurableSingletonClass S] (hpos : V.IsPositive)
    (μ : Measure (I → S)) : V.IsGibbsState μ ↔ IsProbabilityMeasure μ ∧
      ∀ (n : I) (s : S),
        μ[(cylinder {n} (fun _ ↦ s)).indicator (1 : (I → S) → ℝ) |
          cylinderEvents ({n}ᶜ : Set I)] =ᵐ[μ] fun x ↦ V.phi {n} (updateCoord x n s) := by
  classical
  refine ⟨fun ⟨hprob, hgibbs⟩ ↦ ⟨hprob, fun n s ↦ ?_⟩, fun ⟨hprob, hsingle⟩ ↦ ⟨hprob, ?_⟩⟩
  · have hn := hgibbs {n} (Finset.singleton_nonempty n) (fun _ ↦ s); rw [Finset.coe_singleton] at hn
    refine hn.trans (Eventually.of_forall fun x ↦ ?_)
    change V.piCyl {n} (fun _ ↦ s) x = V.phi {n} (updateCoord x n s)
    rw [piCyl_eq_phi_patch]; refine congrArg (V.phi {n}) (funext fun k ↦ ?_)
    rcases eq_or_ne k n with rfl | hk <;>
      [simp [Finset.restrict_def]; simp [hk, updateCoord_of_ne hk]]
  · intro Λ hΛ z; obtain ⟨x₀⟩ := nonempty_of_prob μ
    have hcomp_n : ∀ (n : I) (z₁ : I → S),
        μ[(cylinder ({n} : Finset I) z₁).indicator (1 : (I → S) → ℝ) |
          cylinderEvents (({n} : Finset I) : Set I)ᶜ] =ᵐ[μ]
          fun x ↦ V.phi {n} (patch {n} x (({n} : Finset I).restrict z₁)) := by
      intro n z₁
      rw [Finset.coe_singleton, show cylinder ({n} : Finset I) z₁ = cylinder {n} (fun _ ↦ z₁ n)
        from Set.ext fun y ↦ by simp [SymbolicDynamics.FullShift.mem_cylinder]]
      refine (hsingle n (z₁ n)).trans (Eventually.of_forall fun x ↦ congrArg (V.phi {n}) ?_)
      ext k; rcases eq_or_ne k n with rfl | hk <;>
        [simp [Finset.restrict_def]; simp [hk, updateCoord_of_ne hk]]
    suffices h : ∀ (Γ : Finset I), Γ.Nonempty → ∀ z' : I → S,
        μ[(cylinder Γ z').indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)] =ᵐ[μ]
          fun x ↦ V.phi Γ (patch Γ x (Γ.restrict z')) from
      (h Λ hΛ z).trans (Eventually.of_forall fun x ↦ (V.piCyl_eq_phi_patch Λ z x).symm)
    intro Γ; induction Γ using Finset.induction_on with
    | empty => exact fun hne ↦ (Finset.not_nonempty_empty hne).elim
    | @insert n K hnK ih =>
      intro _ z'; by_cases hK : K.Nonempty; swap
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hK
        rw [show insert n (∅ : Finset I) = {n} by ext; simp]; exact hcomp_n n z'
      let Γ := insert n K; have hΓ : Γ.Nonempty := ⟨n, Finset.mem_insert_self n K⟩
      let C : (Γ → S) → Set (I → S) := fun w ↦ cylinder Γ (patch Γ x₀ w)
      let q : (Γ → S) → (I → S) → ℝ :=
        fun w ↦ μ[(C w).indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)]
      have h_ratio_L : ∀ {L : Finset I} (hL : L.Nonempty) (hLΓ : L ⊆ Γ)
          (hcompL : ∀ z₁ : I → S, μ[(cylinder L z₁).indicator (1 : (I → S) → ℝ) |
            cylinderEvents (Lᶜ : Set I)] =ᵐ[μ] fun x ↦ V.phi L (patch L x (L.restrict z₁)))
          (u v : Γ → S) (huv : ∀ i : Γ, i.1 ∉ L → u i = v i),
          ∀ᵐ x ∂μ, q u x * V.phi Γ (patch Γ x v) = q v x * V.phi Γ (patch Γ x u) := by
        intro L hL hLΓ hcompL u v huv
        let D : Set (I → S) := {x | ∀ i : Γ, i.1 ∉ L → x i.1 = u i}
        have hD_meas : MeasurableSet[cylinderEvents (Lᶜ : Set I)] D := by
          let f : I → Set (I → S) :=
            fun i ↦ if hi : i ∈ Γ then (fun x ↦ x i) ⁻¹' {u ⟨i, hi⟩} else Set.univ
          rw [show D = ⋂ i ∈ (Γ \ L : Finset I), f i from by
            ext x; simp only [D, Set.mem_iInter, Finset.mem_sdiff, f]
            exact ⟨fun h i hi ↦ by simp [hi.1, h ⟨i, hi.1⟩ hi.2],
              fun h i hiL ↦ by simpa [i.2] using h i.1 ⟨i.2, hiL⟩⟩]
          exact MeasurableSet.biInter (Γ \ L).countable_toSet fun i hi ↦ by
            have hi' := Finset.mem_sdiff.mp hi
            simpa [f, hi'.1] using (measurable_cylinderEvent_apply (Δ := (Lᶜ : Set I)) hi'.2)
              MeasurableSet.of_discrete
        have hC_eq : ∀ w : Γ → S, (∀ i : Γ, i.1 ∉ L → w i = u i) →
            C w = cylinder L (patch Γ x₀ w) ∩ D := fun w hw ↦ Set.ext fun x ↦ by
          simp only [C, D, Set.mem_inter_iff, SymbolicDynamics.FullShift.mem_cylinder]
          refine ⟨fun hx ↦ ⟨fun i hi ↦ hx i (hLΓ hi), fun i hi ↦ by
            simpa [patch_of_mem i.2, hw i hi] using hx i.1 i.2⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
          by_cases hiL : i ∈ L; · exact h1 i hiL
          · simpa [patch_of_mem hi, hw ⟨i, hi⟩ hiL] using h2 ⟨i, hi⟩ hiL
        have hD_patch : ∀ w : Γ → S, (∀ i : Γ, i.1 ∉ L → w i = u i) →
            ∀ x ∈ D, patch L x (L.restrict (patch Γ x₀ w)) = patch Γ x w := fun w hw x hx ↦ by
          ext i; by_cases hiL : i ∈ L
          · simp [patch_of_mem hiL, Finset.restrict_def, patch_of_mem (hLΓ hiL)]
          · by_cases hiΓ : i ∈ Γ
            · simpa [patch_of_notMem hiL, patch_of_mem hiΓ, hw ⟨i, hiΓ⟩ hiL] using hx ⟨i, hiΓ⟩ hiL
            · simp [patch_of_notMem hiL, patch_of_notMem hiΓ]
        have hu_ce := V.condExp_inter_cylinder_eq hL hLΓ hD_meas hcompL (hD_patch u fun _ _ ↦ rfl)
        have hv_ce := V.condExp_inter_cylinder_eq hL hLΓ hD_meas hcompL
          (hD_patch v fun i hi ↦ (huv i hi).symm)
        rw [← hC_eq u fun _ _ ↦ rfl] at hu_ce
        rw [← hC_eq v fun i hi ↦ (huv i hi).symm] at hv_ce
        filter_upwards [hu_ce, hv_ce] with x hxu hxv
        have hsum_eq : sumOutside L (patch Γ x u) (V.phi Γ) =
            sumOutside L (patch Γ x v) (V.phi Γ) :=
          sumOutside_eq_of_agreeOn_compl (agreeOn_iff.mpr fun k hk ↦ by
            have hkL : k ∉ L := by simpa using hk
            by_cases hkΓ : k ∈ Γ <;> [simp [patch_of_mem hkΓ, huv ⟨k, hkΓ⟩ hkL];
              simp [patch_of_notMem hkΓ]]) _
        have hxu' : q u x = V.phi L (patch Γ x u) * _ := hxu
        have hxv' : q v x = V.phi L (patch Γ x v) * _ := hxv
        rw [hxu', hxv', V.consistent hL hLΓ (patch Γ x v), V.consistent hL hLΓ (patch Γ x u),
          hsum_eq]; ring
      have h_all : ∀ w v : Γ → S,
          ∀ᵐ x ∂μ, q w x * V.phi Γ (patch Γ x v) = q v x * V.phi Γ (patch Γ x w) := by
        intro w v; let u : Γ → S := fun i ↦ if i.1 = n then v i else w i
        have hwu := h_ratio_L (Finset.singleton_nonempty n)
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self n K)) (hcomp_n n) w u
          fun i hi ↦ by simp [u, show i.1 ≠ n from fun h ↦ hi (by simp [h])]
        have huv := h_ratio_L hK (Finset.subset_insert n K) (ih hK) u v fun i hi ↦ by
          simp [u, (Finset.mem_insert.mp i.2).resolve_right hi]
        filter_upwards [hwu, huv] with x h1 h2
        refine mul_right_cancel₀ (hpos Γ (patch Γ x u) hΓ).ne' ?_
        calc (q w x * V.phi Γ (patch Γ x v)) * V.phi Γ (patch Γ x u)
            = (q w x * V.phi Γ (patch Γ x u)) * V.phi Γ (patch Γ x v) := by ring
          _ = (q u x * V.phi Γ (patch Γ x v)) * V.phi Γ (patch Γ x w) := by rw [h1]; ring
          _ = (q v x * V.phi Γ (patch Γ x u)) * V.phi Γ (patch Γ x w) := by rw [h2]
          _ = (q v x * V.phi Γ (patch Γ x w)) * V.phi Γ (patch Γ x u) := by ring
      have hsum1 : (∑ v : Γ → S, (C v).indicator (1 : (I → S) → ℝ)) = fun _ ↦ 1 := by
        ext x; rw [Finset.sum_apply, Finset.sum_eq_single (Γ.restrict x)]
        · rw [Set.indicator_of_mem (fun i hi ↦ by simp [patch_of_mem hi, Finset.restrict_def]),
            Pi.one_apply]
        · intro v _ hv
          have hx : x ∉ C v := fun h ↦ hv (funext fun i ↦ by
            simpa [patch_of_mem i.2, Finset.restrict_def] using (h i.1 i.2).symm)
          simp [hx]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hsum_q : (fun x ↦ ∑ v : Γ → S, q v x) =ᵐ[μ] (1 : (I → S) → ℝ) := by
        have hce := (condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset (Γ → S)))
          (f := fun v ↦ (C v).indicator (1 : (I → S) → ℝ))
          (fun v _ ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_cylinder Γ _))
          (cylinderEvents (Γᶜ : Set I))).symm
        rw [hsum1, condExp_const (cylinderEvents_le_pi (Δ := (Γᶜ : Set I))) (1 : ℝ)] at hce
        exact hce.mono fun x hx ↦ by simpa [q, Finset.sum_apply] using hx
      have hq_eq : ∀ w : Γ → S, q w =ᵐ[μ] fun x ↦ V.phi Γ (patch Γ x w) := fun w ↦ by
        filter_upwards [ae_all_iff.mpr (h_all w), hsum_q] with x hxw hxq
        have hsum := Finset.sum_congr (rfl : Finset.univ = (Finset.univ : Finset (Γ → S)))
          fun v _ ↦ hxw v
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← sumOutside_def, V.sum_eq_one Γ x hΓ, mul_one]
          at hsum
        have hxq' : (∑ v : Γ → S, q v x) = 1 := hxq
        rw [hxq', one_mul] at hsum; exact hsum
      have hC_z' : C (Γ.restrict z') = cylinder Γ z' := Set.ext fun x ↦ by
        simp only [C, SymbolicDynamics.FullShift.mem_cylinder]
        exact forall₂_congr fun i hi ↦ by simp [patch_of_mem hi, Finset.restrict_def]
      change μ[(cylinder Γ z').indicator (1 : (I → S) → ℝ) | cylinderEvents (Γᶜ : Set I)] =ᵐ[μ]
        fun x ↦ V.phi Γ (patch Γ x (Γ.restrict z'))
      simpa [q, hC_z'] using hq_eq (Γ.restrict z')

end BasicProps
end Specification
end Specifications

/-! ### Compiled-source statement-discrepancy counterexample -/

section UniformErratum

/-- Uniform Bernoulli specification on $S^{\mathbb{Z}}$ with $\phi_\Lambda(x) =
|S|^{-|\Lambda|}$. -/
noncomputable def uniformSpec (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S] :
    Specification ℤ S where
  phi Λ _ := (Fintype.card S : ℝ)⁻¹ ^ Λ.card
  nonneg _ _ := by positivity
  measurable _ := measurable_const
  sum_eq_one Λ x _ := by
    rw [sumOutside_const, ← mul_pow,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow]
  consistent {K Λ} _ _ x := by
    rw [sumOutside_const, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow, one_mul]

/-- Evaluation of `(uniformSpec S).phi`. -/
@[simp] theorem uniformSpec_phi (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
    (Λ : Finset ℤ) (x : ℤ → S) :
    (uniformSpec S).phi Λ x = (Fintype.card S : ℝ)⁻¹ ^ Λ.card := by rfl
/-- `uniformSpec S` is positive. -/
theorem isPositive_uniformSpec (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S] :
    (uniformSpec S).IsPositive := fun _ _ _ ↦
  pow_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _
/-- `uniformSpec S` is continuous for any topology on $S$. -/
theorem isContinuous_uniformSpec (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S]
    [TopologicalSpace S] : (uniformSpec S).IsContinuous := fun _ _ ↦ continuous_const
/-- `uniformSpec S` is shift-invariant. -/
theorem isShiftInvariant_uniformSpec (S : Type*) [Fintype S] [Nonempty S] [MeasurableSpace S] :
    (uniformSpec S).IsShiftInvariant := fun _ _ _ _ ↦ by simp [uniformSpec_phi]

/-- Counterexample on $\mathrm{Bool}^{\mathbb{Z}}$ showing that summing $\phi_\Lambda(y)$ over
$y \in [x]_\Lambda$ diverges for `uniformSpec Bool`, whereas `sumOutside` equals $1$. -/
theorem line438_cyl_not_summable (x : ℤ → Bool) :
    (cylinder ({0} : Finset ℤ) x).Infinite ∧
      ¬ Summable (fun y : cylinder ({0} : Finset ℤ) x ↦ (uniformSpec Bool).phi {0} y.1) ∧
      (∃ F : Finset (cylinder ({0} : Finset ℤ) x),
        1 < ∑ y ∈ F, (uniformSpec Bool).phi {0} y.1) ∧
      sumOutside ({0} : Finset ℤ) x ((uniformSpec Bool).phi {0}) = 1 := by
  classical
  let g : ℕ → ℤ → Bool := fun n k ↦ if k = 0 then x 0 else decide (k = (n + 1 : ℤ))
  have hg_mem : ∀ n : ℕ, g n ∈ cylinder ({0} : Finset ℤ) x := fun n i hi ↦ by
    obtain rfl : i = 0 := Finset.mem_singleton.mp hi; simp [g]
  have hg_inj : Function.Injective fun n : ℕ ↦ (⟨g n, hg_mem n⟩ : cylinder ({0} : Finset ℤ) x) := by
    intro m n h
    have hval := congrArg (fun p : cylinder ({0} : Finset ℤ) x ↦ p.1 (m + 1 : ℤ)) h
    have hm0 : (m + 1 : ℤ) ≠ 0 := by omega
    simp only [g, hm0, ↓reduceIte] at hval
    have htrue : decide ((m + 1 : ℤ) = (n + 1 : ℤ)) = true := hval.symm
    rw [decide_eq_true_iff] at htrue; omega
  have hinf : (cylinder ({0} : Finset ℤ) x).Infinite :=
    Set.infinite_of_injective_forall_mem (fun m n h ↦ hg_inj (Subtype.ext h)) hg_mem
  have : Infinite (cylinder ({0} : Finset ℤ) x) := hinf.to_subtype
  have hval : ∀ y : cylinder ({0} : Finset ℤ) x,
      (uniformSpec Bool).phi {0} y.1 = (1 / 2 : ℝ) := fun _ ↦ by norm_num [uniformSpec_phi]
  refine ⟨hinf, ?_, ?_, (uniformSpec Bool).sum_eq_one {0} x (Finset.singleton_nonempty 0)⟩
  · simp_rw [hval, summable_const_iff]; norm_num
  · refine ⟨({⟨g 0, hg_mem 0⟩, ⟨g 1, hg_mem 1⟩, ⟨g 2, hg_mem 2⟩} : Finset _), ?_⟩
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · norm_num [uniformSpec_phi]
    · simp [hg_inj.ne (by decide : (1 : ℕ) ≠ 2)]
    · simp [hg_inj.ne (by decide : (0 : ℕ) ≠ 1), hg_inj.ne (by decide : (0 : ℕ) ≠ 2)]

end UniformErratum

end Papers.arxiv_2504_15750
