module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2503_09168.Defs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Restriction and Concatenation for Multiagent Plans

This module formalizes Sections 4.1–4.5 (Definition 4.1 `\label{def:conccurv}`, Proposition 4.2
`\label{prop:cost+}`, and restriction/concatenation of lifted solutions) of Mauro Bonafini,
Giulia Cavagnari, and Antonio Marigonda, *"Optimal control for multiagent systems with simultaneous
aggregation"* (`arXiv:2503.09168v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_09168.restrictCurve`, `concatCurve`: curve restriction and concatenation
  of Definition 4.1(1)–(2).
- `Papers.arxiv_2503_09168.restrictMeasure`, `evalDisintegrationKernel`,
  `concatCouplingMeasure`, `concatMeasure`: measure restriction and disintegration-based
  concatenation of Definition 4.1(3)–(4).
- `Papers.arxiv_2503_09168.multiplicity_restrictMeasure`, `runningCost_concatMeasure`,
  `finalCost_concatMeasure`, `runningCost_restrictMeasure_le`, `finalCost_restrictMeasure_right`:
  Proposition 4.2.
- `Papers.arxiv_2503_09168.restrictDynamics`, `evalWasserstein`, `hasClosedSolutionGraph_self`,
  `hasFiniteMoment_restrictMeasure`, `hasFiniteMoment_concatMeasure`,
  `restrictMeasure_mem_liftedSolutions`, `concatMeasure_mem_liftedSolutions`: second-moment
  preservation, restriction, and concatenation of trajectory and lifted solutions.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open scoped Papers.arxiv_2503_09168

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev W2 (d : ℕ) := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))

/-! ## Section 4.1: Definition 4.1 — Restriction and Concatenation of Curves -/

section Curves

variable {a b c a' b' : ℝ} {d : ℕ}

/-- Inclusion of compact time intervals $J = [a', b'] \subseteq I = [a, c]$ as a continuous map. -/
def intervalInclusion (ha : a ≤ a') (hb' : b' ≤ c) : C(Set.Icc a' b', Set.Icc a c) where
  toFun t := ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

@[simp] theorem intervalInclusion_coe (ha : a ≤ a') (hb' : b' ≤ c) (t : Set.Icc a' b') :
    ((intervalInclusion ha hb' t : Set.Icc a c) : ℝ) = t := by rfl

/-- Definition 4.1(1) (`\label{def:conccurv}`, curve restriction $\gamma|_J$):
Given $\gamma \in \Gamma_{[a, c]}$ and $J = [a', b'] \subseteq [a, c]$ (`ha : a ≤ a'`,
`hb' : b' ≤ c`), the restriction $\gamma|_J \in \Gamma_{[a', b']}$ is defined by
$\gamma|_J(t) = \gamma(t)$ for all $t \in J$. -/
def restrictCurve (ha : a ≤ a') (hb' : b' ≤ c) (γ : PathSpace a c d) : PathSpace a' b' d :=
  γ.comp (intervalInclusion ha hb')

theorem restrictCurve_def (ha : a ≤ a') (hb' : b' ≤ c) (γ : PathSpace a c d) :
    restrictCurve ha hb' γ = γ.comp (intervalInclusion ha hb') := by rfl

@[simp] theorem restrictCurve_apply (ha : a ≤ a') (hb' : b' ≤ c) (γ : PathSpace a c d)
    (t : Set.Icc a' b') :
    restrictCurve ha hb' γ t = γ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ := by rfl

@[simp] theorem restrictCurve_id (γ : PathSpace a b d) :
    restrictCurve (le_refl a) (le_refl b) γ = γ := by ext t; rfl

theorem restrictCurve_restrictCurve {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ c)
    (ha₂ : a₁ ≤ a₂) (hb₂ : b₂ ≤ b₁) (γ : PathSpace a c d) :
    restrictCurve ha₂ hb₂ (restrictCurve ha₁ hb₁ γ) =
      restrictCurve (ha₁.trans ha₂) (hb₂.trans hb₁) γ := by ext t; rfl

theorem continuous_restrictCurve (ha : a ≤ a') (hb' : b' ≤ c) :
    Continuous (restrictCurve ha hb' : PathSpace a c d → PathSpace a' b' d) :=
  ContinuousMap.continuous_precomp (intervalInclusion ha hb')

theorem measurable_restrictCurve (ha : a ≤ a') (hb' : b' ≤ c) :
    Measurable (restrictCurve ha hb' : PathSpace a c d → PathSpace a' b' d) :=
  (continuous_restrictCurve ha hb').measurable

theorem extendCurve_restrictCurve_of_mem (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (γ : PathSpace a c d) {t : ℝ} (ht : t ∈ Set.Icc a' b') :
    extendCurve a' b' hab' (restrictCurve ha hb' γ) t =
      extendCurve a c (ha.trans (hab'.trans hb')) γ t := by
  rw [extendCurve_of_mem a' b' hab' _ ht,
    extendCurve_of_mem a c (ha.trans (hab'.trans hb')) _ ⟨ha.trans ht.1, ht.2.trans hb'⟩,
    restrictCurve_apply]

theorem eqOn_extendCurve_restrictCurve (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (γ : PathSpace a c d) :
    Set.EqOn (extendCurve a' b' hab' (restrictCurve ha hb' γ))
      (extendCurve a c (ha.trans (hab'.trans hb')) γ) (Set.Icc a' b') :=
  fun _ ht ↦ extendCurve_restrictCurve_of_mem ha hab' hb' γ ht

/-- Clamping map from $[a, c]$ onto a subinterval $[a', b']$ as a continuous map. -/
noncomputable def intervalProj (hab' : a' ≤ b') : C(Set.Icc a c, Set.Icc a' b') where
  toFun t := Set.projIcc a' b' hab' t.1
  continuous_toFun := continuous_projIcc.comp continuous_subtype_val

@[simp] theorem intervalProj_apply (hab' : a' ≤ b') (t : Set.Icc a c) :
    intervalProj hab' t = Set.projIcc a' b' hab' t.1 := by rfl

/-- Definition 4.1(2) (`\label{def:conccurv}`, curve concatenation $\gamma_1 \oplus \gamma_2$):
Given $\gamma_1 \in \Gamma_{[a, b]}$ and $\gamma_2 \in \Gamma_{[b, c]}$ with $a \le b \le c$,
the concatenation $\gamma_1 \oplus \gamma_2 \in \Gamma_{[a, c]}$ coincides with $\gamma_1$ on
$[a, b]$ and with $\gamma_2$ on $[b, c]$ whenever $\gamma_1(b) = \gamma_2(b)$. -/
noncomputable def concatCurve (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) : PathSpace a c d :=
  γ₁.comp (intervalProj hab) + γ₂.comp (intervalProj hbc) -
    ContinuousMap.const (Set.Icc a c) (γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩)

theorem concatCurve_def (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) :
    concatCurve hab hbc γ₁ γ₂ =
      γ₁.comp (intervalProj hab) + γ₂.comp (intervalProj hbc) -
        ContinuousMap.const (Set.Icc a c) (γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩) := by rfl

theorem concatCurve_apply_eq_extendCurve (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) (t : Set.Icc a c) :
    concatCurve hab hbc γ₁ γ₂ t =
      extendCurve a b hab γ₁ t.1 + extendCurve b c hbc γ₂ t.1 -
        γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩ := by rw [extendCurve_def, extendCurve_def]; rfl

theorem concatCurve_apply_of_le (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) (t : Set.Icc a c) (ht : (t : ℝ) ≤ b) :
    concatCurve hab hbc γ₁ γ₂ t = γ₁ ⟨t.1, t.2.1, ht⟩ := by
  rw [concatCurve_apply_eq_extendCurve, extendCurve_of_mem a b hab γ₁ ⟨t.2.1, ht⟩,
    extendCurve_def, Set.projIcc_of_le_left hbc ht, add_sub_cancel_right]

theorem concatCurve_apply_of_ge (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) (t : Set.Icc a c) (ht : b ≤ (t : ℝ)) :
    concatCurve hab hbc γ₁ γ₂ t =
      γ₂ ⟨t.1, ht, t.2.2⟩ - γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩ +
        γ₁ ⟨b, Set.right_mem_Icc.mpr hab⟩ := by
  rw [concatCurve_apply_eq_extendCurve, extendCurve_of_mem b c hbc γ₂ ⟨ht, t.2.2⟩,
    extendCurve_def, Set.projIcc_of_right_le hab ht]; abel

theorem concatCurve_apply_of_ge_of_eq (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d)
    (hγ : γ₁ ⟨b, Set.right_mem_Icc.mpr hab⟩ = γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩)
    (t : Set.Icc a c) (ht : b ≤ (t : ℝ)) :
    concatCurve hab hbc γ₁ γ₂ t = γ₂ ⟨t.1, ht, t.2.2⟩ := by
  rw [concatCurve_apply_of_ge hab hbc γ₁ γ₂ t ht, hγ, sub_add_cancel]

@[simp] theorem concatCurve_apply (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) (t : Set.Icc a c) :
    concatCurve hab hbc γ₁ γ₂ t =
      if ht : (t : ℝ) ≤ b then γ₁ ⟨t.1, t.2.1, ht⟩
      else γ₂ ⟨t.1, le_of_not_ge ht, t.2.2⟩ - γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩ +
        γ₁ ⟨b, Set.right_mem_Icc.mpr hab⟩ := by
  split_ifs with ht
  · exact concatCurve_apply_of_le hab hbc γ₁ γ₂ t ht
  · exact concatCurve_apply_of_ge hab hbc γ₁ γ₂ t (le_of_not_ge ht)

theorem continuous_concatCurve (hab : a ≤ b) (hbc : b ≤ c) :
    Continuous (fun p : PathSpace a b d × PathSpace b c d ↦ concatCurve hab hbc p.1 p.2) :=
  ((((ContinuousMap.continuous_precomp (intervalProj hab)).comp continuous_fst).add
    ((ContinuousMap.continuous_precomp (intervalProj hbc)).comp continuous_snd)).sub
    (ContinuousMap.continuous_const'.comp (by simpa [Function.comp_def] using
      (continuous_evalMap b c d ⟨b, Set.left_mem_Icc.mpr hbc⟩).comp continuous_snd)))

theorem measurable_concatCurve (hab : a ≤ b) (hbc : b ≤ c) :
    Measurable (fun p : PathSpace a b d × PathSpace b c d ↦ concatCurve hab hbc p.1 p.2) :=
  (continuous_concatCurve hab hbc).measurable

@[simp] theorem restrictCurve_concatCurve_left (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d) :
    restrictCurve (le_refl a) hbc (concatCurve hab hbc γ₁ γ₂) = γ₁ := by
  ext t; rw [restrictCurve_apply, concatCurve_apply_of_le hab hbc γ₁ γ₂ _ t.2.2]

theorem restrictCurve_concatCurve_right (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d)
    (hγ : γ₁ ⟨b, Set.right_mem_Icc.mpr hab⟩ = γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩) :
    restrictCurve hab (le_refl c) (concatCurve hab hbc γ₁ γ₂) = γ₂ := by
  ext t; rw [restrictCurve_apply, concatCurve_apply_of_ge_of_eq hab hbc γ₁ γ₂ hγ _ t.2.1]

@[simp] theorem concatCurve_restrictCurve (hab : a ≤ b) (hbc : b ≤ c) (γ : PathSpace a c d) :
    concatCurve hab hbc (restrictCurve (le_refl a) hbc γ)
      (restrictCurve hab (le_refl c) γ) = γ := by
  ext t; by_cases ht : (t : ℝ) ≤ b
  · rw [concatCurve_apply_of_le hab hbc _ _ t ht, restrictCurve_apply]
  · rw [concatCurve_apply_of_ge_of_eq hab hbc _ _ rfl t (le_of_not_ge ht), restrictCurve_apply]

/-- Uniqueness characterization of curve concatenation in Definition 4.1(2). -/
theorem concatCurve_unique (hab : a ≤ b) (hbc : b ≤ c)
    (γ₁ : PathSpace a b d) (γ₂ : PathSpace b c d)
    (hγ : γ₁ ⟨b, Set.right_mem_Icc.mpr hab⟩ = γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩)
    (γ : PathSpace a c d) :
    (restrictCurve (le_refl a) hbc γ = γ₁ ∧ restrictCurve hab (le_refl c) γ = γ₂) ↔
      γ = concatCurve hab hbc γ₁ γ₂ := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst h₁ h₂; exact (concatCurve_restrictCurve hab hbc γ).symm
  · subst h; exact ⟨restrictCurve_concatCurve_left hab hbc γ₁ γ₂,
      restrictCurve_concatCurve_right hab hbc γ₁ γ₂ hγ⟩

/-! ## Section 4.2: Definition 4.1(3) — Measure Restriction -/

/-- Definition 4.1(3) (`\label{def:conccurv}`, measure restriction $\boldsymbol{\eta}|_J$). -/
noncomputable def restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    (η : ProbabilityMeasure (PathSpace a c d)) : ProbabilityMeasure (PathSpace a' b' d) :=
  η.map (restrictCurve ha hb')

theorem restrictMeasure_def (ha : a ≤ a') (hb' : b' ≤ c)
    (η : ProbabilityMeasure (PathSpace a c d)) :
    restrictMeasure ha hb' η = η.map (restrictCurve ha hb') := by rfl

@[simp] theorem restrictMeasure_toMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    (η : ProbabilityMeasure (PathSpace a c d)) :
    ((restrictMeasure ha hb' η : ProbabilityMeasure (PathSpace a' b' d)) :
      Measure (PathSpace a' b' d)) =
    (η : Measure (PathSpace a c d)).map (restrictCurve ha hb') := by rfl

@[simp] theorem restrictMeasure_id (η : ProbabilityMeasure (PathSpace a b d)) :
    restrictMeasure (le_refl a) (le_refl b) η = η := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [restrictMeasure_toMeasure, show (restrictCurve (le_refl a) (le_refl b) :
    PathSpace a b d → PathSpace a b d) = id from funext fun γ ↦ restrictCurve_id γ, Measure.map_id]

theorem restrictMeasure_restrictMeasure {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ c)
    (ha₂ : a₁ ≤ a₂) (hb₂ : b₂ ≤ b₁) (η : ProbabilityMeasure (PathSpace a c d)) :
    restrictMeasure ha₂ hb₂ (restrictMeasure ha₁ hb₁ η) =
      restrictMeasure (ha₁.trans ha₂) (hb₂.trans hb₁) η := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [restrictMeasure_toMeasure, restrictMeasure_toMeasure, restrictMeasure_toMeasure,
    Measure.map_map (measurable_restrictCurve _ _) (measurable_restrictCurve _ _)]; rfl

/-- Integral characterization of measure restriction $\boldsymbol{\eta}|_J$ in Definition 4.1(3)
for extended nonnegative Borel functions. -/
theorem lintegral_restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    (η : ProbabilityMeasure (PathSpace a c d)) {φ : PathSpace a' b' d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ γ, φ γ ∂(restrictMeasure ha hb' η : Measure (PathSpace a' b' d)) =
      ∫⁻ γ, φ (restrictCurve ha hb' γ) ∂(η : Measure (PathSpace a c d)) := by
  rw [restrictMeasure_toMeasure, lintegral_map hφ (measurable_restrictCurve ha hb')]

/-- Integral characterization of measure restriction $\boldsymbol{\eta}|_J$ in Definition 4.1(3)
for real-valued Bochner integrable functions. -/
theorem integral_restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    (η : ProbabilityMeasure (PathSpace a c d)) {φ : PathSpace a' b' d → ℝ}
    (hφ : AEStronglyMeasurable φ (restrictMeasure ha hb' η : Measure (PathSpace a' b' d))) :
    ∫ γ, φ γ ∂(restrictMeasure ha hb' η : Measure (PathSpace a' b' d)) =
      ∫ γ, φ (restrictCurve ha hb' γ) ∂(η : Measure (PathSpace a c d)) := by
  rw [restrictMeasure_toMeasure, integral_map (measurable_restrictCurve ha hb').aemeasurable hφ]

@[simp] theorem evalPushforward_restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c) (t : Set.Icc a' b')
    (η : ProbabilityMeasure (PathSpace a c d)) :
    evalPushforward a' b' t (restrictMeasure ha hb' η) =
      evalPushforward a c ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ η := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [evalPushforward_toMeasure, evalPushforward_toMeasure, restrictMeasure_toMeasure,
    Measure.map_map (measurable_evalMap a' b' d t) (measurable_restrictCurve ha hb')]
  congr 1; ext γ; simp

/-! ## Section 4.3: Definition 4.1(4) — Measure Concatenation via Disintegration -/

/-- The Borel disintegration kernel $\{\boldsymbol{\eta}_x\}_{x \in \mathbb{R}^d}$ of
$\boldsymbol{\eta} \in \mathscr{P}(\Gamma_{[a, b]})$ with respect to $\mathsf{e}_t$ in
Definition 4.1(4). -/
noncomputable def evalDisintegrationKernel (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    Kernel (EuclideanSpace ℝ (Fin d)) (PathSpace a b d) :=
  ProbabilityTheory.condDistrib id (evalMap a b d t) (η : Measure (PathSpace a b d))

theorem evalDisintegrationKernel_def (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    evalDisintegrationKernel a b t η =
      ProbabilityTheory.condDistrib id (evalMap a b d t) (η : Measure (PathSpace a b d)) := by rfl

scoped instance instIsMarkovKernelEvalDisintegrationKernel
    (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    IsMarkovKernel (evalDisintegrationKernel a b t η) := by
  rw [evalDisintegrationKernel_def]; infer_instance

theorem evalDisintegrationKernel_comp_evalPushforward (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    evalDisintegrationKernel a b t η ∘ₘ
      ((evalPushforward a b t η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) = (η : Measure (PathSpace a b d)) := by
  rw [evalDisintegrationKernel_def, evalPushforward_toMeasure]
  simpa using ProbabilityTheory.condDistrib_comp_map
    (measurable_evalMap a b d t).aemeasurable aemeasurable_id

theorem compProd_evalPushforward_evalDisintegrationKernel (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    ((evalPushforward a b t η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) ⊗ₘ
      evalDisintegrationKernel a b t η =
    (η : Measure (PathSpace a b d)).map (fun γ ↦ (evalMap a b d t γ, γ)) := by
  rw [evalDisintegrationKernel_def, evalPushforward_toMeasure]
  simpa using ProbabilityTheory.compProd_map_condDistrib
    (measurable_evalMap a b d t).aemeasurable aemeasurable_id

/-- Fiber concentration of the disintegration kernel in Definition 4.1(4). -/
theorem ae_eval_eq_of_evalDisintegrationKernel (a b : ℝ) {d : ℕ} (t : Set.Icc a b)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    ∀ᵐ x ∂((evalPushforward a b t η : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))),
      ∀ᵐ γ ∂evalDisintegrationKernel a b t η x, γ t = x := by
  have hS : MeasurableSet {p : Euc d × PathSpace a b d | p.2 t = p.1} :=
    (isClosed_eq (by simpa [Function.comp_def] using
      (continuous_evalMap a b d t).comp continuous_snd) continuous_fst).measurableSet
  rw [← Measure.ae_compProd_iff hS, compProd_evalPushforward_evalDisintegrationKernel]
  exact (ae_map_iff ((measurable_evalMap a b d t).prodMk measurable_id).aemeasurable hS).mpr
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- The disintegrated coupling measure on $\Gamma_{[a, b]} \times \Gamma_{[b, c]}$. -/
noncomputable def concatCouplingMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    Measure (PathSpace a b d × PathSpace b c d) :=
  (evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ ×ₖ
    evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) ∘ₘ
  ((evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)))

theorem concatCouplingMeasure_def (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    concatCouplingMeasure hab hbc η₁ η₂ =
      (evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ ×ₖ
        evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) ∘ₘ
      ((evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) := by
  rfl

scoped instance instIsProbabilityMeasureConcatCouplingMeasure
    (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    IsProbabilityMeasure (concatCouplingMeasure hab hbc η₁ η₂) := by
  rw [concatCouplingMeasure_def]; infer_instance

/-- Definition 4.1(4) (`\label{def:conccurv}`, measure concatenation
$\boldsymbol{\eta}_1 \oplus \boldsymbol{\eta}_2$). -/
noncomputable def concatMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    ProbabilityMeasure (PathSpace a c d) :=
  ProbabilityMeasure.map ⟨concatCouplingMeasure hab hbc η₁ η₂, inferInstance⟩
    (fun p ↦ concatCurve hab hbc p.1 p.2)

theorem concatMeasure_def (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    concatMeasure hab hbc η₁ η₂ =
      ProbabilityMeasure.map ⟨concatCouplingMeasure hab hbc η₁ η₂, inferInstance⟩
        (fun p ↦ concatCurve hab hbc p.1 p.2) := by rfl

@[simp] theorem concatMeasure_toMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    ((concatMeasure hab hbc η₁ η₂ : ProbabilityMeasure (PathSpace a c d)) :
      Measure (PathSpace a c d)) =
    (concatCouplingMeasure hab hbc η₁ η₂).map (fun p ↦ concatCurve hab hbc p.1 p.2) := by rfl

/-- Disintegration formula of Definition 4.1(4) for extended nonnegative
Borel functions. -/
theorem lintegral_concatMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    {φ : PathSpace a c d → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ γ, φ γ ∂(concatMeasure hab hbc η₁ η₂ : Measure (PathSpace a c d)) =
      ∫⁻ x, ∫⁻ γ₁, ∫⁻ γ₂, φ (concatCurve hab hbc γ₁ γ₂)
        ∂evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂ x
        ∂evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ x
        ∂((evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcomp : Measurable fun p : PathSpace a b d × PathSpace b c d ↦
      φ (concatCurve hab hbc p.1 p.2) := hφ.comp (measurable_concatCurve hab hbc)
  rw [concatMeasure_toMeasure, concatCouplingMeasure_def, lintegral_map hφ
      (measurable_concatCurve hab hbc),
    Measure.lintegral_bind (Kernel.measurable _).aemeasurable hcomp.aemeasurable]
  exact lintegral_congr fun x ↦ Kernel.lintegral_prod _ _ x hcomp

/-- Disintegration formula of Definition 4.1(4) for real-valued Bochner
integrable functions. -/
theorem integral_concatMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    {φ : PathSpace a c d → ℝ} (hφ_meas : Measurable φ)
    (hφ : Integrable φ (concatMeasure hab hbc η₁ η₂ : Measure (PathSpace a c d))) :
    ∫ γ, φ γ ∂(concatMeasure hab hbc η₁ η₂ : Measure (PathSpace a c d)) =
      ∫ x, ∫ γ₁, ∫ γ₂, φ (concatCurve hab hbc γ₁ γ₂)
        ∂evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂ x
        ∂evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ x
        ∂((evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  let κ := evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ ×ₖ
    evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂
  let μb := ((evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ :
    ProbabilityMeasure (Euc d)) : Measure (Euc d))
  let g : PathSpace a b d × PathSpace b c d → ℝ := fun p ↦ φ (concatCurve hab hbc p.1 p.2)
  have hg_int : Integrable g (μb.bind κ) := by
    rwa [concatMeasure_toMeasure, integrable_map_measure hφ_meas.aestronglyMeasurable
      (measurable_concatCurve hab hbc).aemeasurable] at hφ
  have hae_int : ∀ᵐ x ∂μb, Integrable g (κ x) := ((Measure.integrable_bind_iff
    (Kernel.measurable _) (hφ_meas.comp (measurable_concatCurve hab hbc)).aestronglyMeasurable).mp
      hg_int).1
  rw [concatMeasure_toMeasure, integral_map (measurable_concatCurve hab hbc).aemeasurable
    hφ_meas.aestronglyMeasurable, concatCouplingMeasure_def]
  change ∫ p, g p ∂μb.bind κ = _
  rw [Measure.integral_bind (Kernel.measurable _).aemeasurable hg_int]
  refine integral_congr_ae (hae_int.mono fun x hx ↦ ?_)
  dsimp only [κ] at hx ⊢; rw [Kernel.prod_apply, ← Measure.compProd_const] at hx ⊢
  simpa using Measure.integral_compProd hx

theorem concatCouplingMeasure_map_fst (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    (concatCouplingMeasure hab hbc η₁ η₂).map Prod.fst = (η₁ : Measure (PathSpace a b d)) := by
  let κ := evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ ×ₖ
    evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂
  have hfst : κ.map Prod.fst = κ.fst := by
    ext x : 1; rw [Kernel.fst_apply, Kernel.map_apply _ measurable_fst]
  rw [concatCouplingMeasure_def]; change (κ ∘ₘ _).map Prod.fst = _
  rw [Measure.map_comp _ _ measurable_fst, hfst, Kernel.fst_prod,
    evalDisintegrationKernel_comp_evalPushforward]

theorem concatCouplingMeasure_map_snd (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) :
    (concatCouplingMeasure hab hbc η₁ η₂).map Prod.snd = (η₂ : Measure (PathSpace b c d)) := by
  let κ := evalDisintegrationKernel a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ ×ₖ
    evalDisintegrationKernel b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂
  have hsnd : κ.map Prod.snd = κ.snd := by
    ext x : 1; rw [Kernel.snd_apply, Kernel.map_apply _ measurable_snd]
  rw [concatCouplingMeasure_def]; change (κ ∘ₘ _).map Prod.snd = _
  rw [Measure.map_comp _ _ measurable_snd, hsnd, Kernel.snd_prod, hμ,
    evalDisintegrationKernel_comp_evalPushforward]

/-- Almost every pair $(\gamma_1, \gamma_2)$ under the disintegrated coupling measure satisfies
$\gamma_1(b) = \gamma_2(b)$ (Definition 4.1(4)). -/
theorem ae_eval_eq_of_concatCouplingMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) :
    ∀ᵐ p ∂concatCouplingMeasure hab hbc η₁ η₂,
      p.1 ⟨b, Set.right_mem_Icc.mpr hab⟩ = p.2 ⟨b, Set.left_mem_Icc.mpr hbc⟩ := by
  let tb₁ : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
  let tb₂ : Set.Icc b c := ⟨b, Set.left_mem_Icc.mpr hbc⟩
  have hc₁ : Continuous (fun p : PathSpace a b d × PathSpace b c d ↦ p.1 tb₁) := by
    simpa [Function.comp_def] using (continuous_evalMap a b d tb₁).comp continuous_fst
  have hc₂ : Continuous (fun p : PathSpace a b d × PathSpace b c d ↦ p.2 tb₂) := by
    simpa [Function.comp_def] using (continuous_evalMap b c d tb₂).comp continuous_snd
  have hS : MeasurableSet {p : PathSpace a b d × PathSpace b c d | p.1 tb₁ = p.2 tb₂} :=
    (isClosed_eq hc₁ hc₂).measurableSet
  rw [concatCouplingMeasure_def, Measure.ae_comp_iff hS]
  have hae₂ := ae_eval_eq_of_evalDisintegrationKernel b c tb₂ η₂; rw [← hμ] at hae₂
  filter_upwards [ae_eval_eq_of_evalDisintegrationKernel a b tb₁ η₁, hae₂] with x hx₁ hx₂
  rw [Kernel.prod_apply]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx₁,
    Measure.quasiMeasurePreserving_snd.ae hx₂] with p hp₁ hp₂
  exact hp₁.trans hp₂.symm

@[simp] theorem restrictMeasure_concatMeasure_left (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d)) :
    restrictMeasure (le_refl a) hbc (concatMeasure hab hbc η₁ η₂) = η₁ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [restrictMeasure_toMeasure, concatMeasure_toMeasure,
    Measure.map_map (measurable_restrictCurve _ _) (measurable_concatCurve hab hbc),
    show (restrictCurve (le_refl a) hbc ∘ fun p : PathSpace a b d × PathSpace b c d ↦
      concatCurve hab hbc p.1 p.2) = Prod.fst from by ext p t; simp,
    concatCouplingMeasure_map_fst]

theorem restrictMeasure_concatMeasure_right (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) :
    restrictMeasure hab (le_refl c) (concatMeasure hab hbc η₁ η₂) = η₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [restrictMeasure_toMeasure, concatMeasure_toMeasure,
    Measure.map_map (measurable_restrictCurve _ _) (measurable_concatCurve hab hbc)]
  have hcongr : (restrictCurve hab (le_refl c) ∘ fun p : PathSpace a b d × PathSpace b c d ↦
      concatCurve hab hbc p.1 p.2) =ᵐ[concatCouplingMeasure hab hbc η₁ η₂] Prod.snd :=
    (ae_eval_eq_of_concatCouplingMeasure hab hbc η₁ η₂ hμ).mono fun p hp ↦
      restrictCurve_concatCurve_right hab hbc p.1 p.2 hp
  rw [Measure.map_congr hcongr, concatCouplingMeasure_map_snd hab hbc η₁ η₂ hμ]

end Curves

/-! ## Section 4.4: Proposition 4.2 — Cost Functionals under Restriction and Concatenation -/

section Prop4_2

variable {a b c a' b' : ℝ} {d : ℕ} {ψ phi : ℝ → ℝ≥0∞}
  {L : Set.Icc a c → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
  {G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}

/-- Proposition 4.2(1) (`\label{prop:cost+}`, extended-real multiplicity invariance under
restriction). -/
@[simp] theorem multiplicityENNReal_restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    (t : Set.Icc a' b') (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a c d)) :
    multiplicityENNReal a' b' t y (restrictMeasure ha hb' η) =
      multiplicityENNReal a c ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ y η := by
  rw [multiplicityENNReal_def, multiplicityENNReal_def, evalPushforward_restrictMeasure]

/-- Proposition 4.2(1) (`\label{prop:cost+}`, real-valued multiplicity invariance under
restriction): $\mathrm{Mul}_{\boldsymbol{\eta}}(t, y) = \mathrm{Mul}_{\boldsymbol{\eta}|_J}(t, y)$
for $t \in J = [a', b'] \subseteq [a, c]$ and $y \in \mathbb{R}^d$. -/
@[simp] theorem multiplicity_restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    (t : Set.Icc a' b') (y : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a c d)) :
    multiplicity a' b' t y (restrictMeasure ha hb' η) =
      multiplicity a c ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ y η := by
  rw [multiplicity_def, multiplicity_def, multiplicityENNReal_restrictMeasure]

private theorem IsAdmissibleWeight.measurable_restrict (hψ : IsAdmissibleWeight ψ) :
    Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦ ψ x.1) :=
  (show Antitone (fun x : Set.Icc (0 : ℝ) 1 ↦ ψ x.1) from
    fun ⟨_, hx⟩ ⟨_, hy⟩ hxy ↦ hψ.antitone_on hx hy hxy).measurable

private theorem continuous_pathEval (a b : ℝ) (d : ℕ) :
    Continuous (fun p : Set.Icc a b × PathSpace a b d ↦ p.2 p.1) :=
  continuous_eval.comp (continuous_snd.prodMk continuous_fst)

private theorem measurable_multiplicityENNReal (a b : ℝ)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun p : Set.Icc a b × Euc d ↦ multiplicityENNReal a b p.1 p.2 η) := by
  let S : Set ((Set.Icc a b × Euc d) × PathSpace a b d) := {q | q.1.2 = q.2 q.1.1}
  have hS : MeasurableSet S := (isClosed_eq (continuous_snd.comp continuous_fst)
    ((continuous_pathEval a b d).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).measurableSet
  rw [show (fun p : Set.Icc a b × Euc d ↦ multiplicityENNReal a b p.1 p.2 η) = fun p ↦
      ∫⁻ γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, γ) ∂(η : Measure (PathSpace a b d)) from
    funext fun p ↦ by
      rw [multiplicityENNReal_eq_setOf, show (fun γ : PathSpace a b d ↦ S.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (p, γ)) = (Prod.mk p ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞))
        from rfl, lintegral_indicator_const (hS.preimage measurable_prodMk_left), one_mul]; rfl]
  exact (measurable_const.indicator hS).lintegral_prod_right'

private theorem measurable_multiplicity (a b : ℝ) (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun p : Set.Icc a b × Euc d ↦ multiplicity a b p.1 p.2 η) := by
  simp_rw [multiplicity_def]; exact (measurable_multiplicityENNReal a b η).ennreal_toReal

/-- Joint Borel measurability of $(t, y) \mapsto \psi(\mathrm{Mul}_{\boldsymbol{\eta}}(t, y))$. -/
theorem measurable_weight_multiplicity (a b : ℝ)
    (hψ : IsAdmissibleWeight ψ) (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ↦
      ψ (multiplicity a b p.1 p.2 η)) := by
  have hm : Measurable (fun p : Set.Icc a b × Euc d ↦
      (⟨multiplicity a b p.1 p.2 η, multiplicity_mem_Icc a b p.1 p.2 η⟩ : Set.Icc (0 : ℝ) 1)) :=
    Measurable.subtype_mk (measurable_multiplicity a b η)
  exact hψ.measurable_restrict.comp hm

private theorem measurable_evalPushforward (a b : ℝ) (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun t : Set.Icc a b ↦ evalPushforward a b t η) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe
    (fun t : Set.Icc a b ↦ ((evalPushforward a b t η : ProbabilityMeasure (Euc d)) :
      Measure (Euc d))) fun s hs ↦ ?_)
  let S : Set (Set.Icc a b × PathSpace a b d) := (fun p ↦ p.2 p.1) ⁻¹' s
  have hS : MeasurableSet S := (continuous_pathEval a b d).measurable hs
  rw [show (fun t : Set.Icc a b ↦
      ((evalPushforward a b t η : ProbabilityMeasure (Euc d)) : Measure (Euc d)) s) = fun t ↦
      ∫⁻ γ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, γ) ∂(η : Measure (PathSpace a b d)) from
    funext fun t ↦ by
      rw [evalPushforward_toMeasure, Measure.map_apply (measurable_evalMap a b d t) hs,
        show (fun γ : PathSpace a b d ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, γ)) =
          (Prod.mk t ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator_const (hS.preimage measurable_prodMk_left), one_mul]
      congr 1; ext γ; simp [S]]
  exact (measurable_const.indicator hS).lintegral_prod_right'

private theorem measurable_finalCost_integrand (a b : ℝ) (hab : a ≤ b)
    (hϕ : IsAdmissibleWeight phi) (hG : IsAdmissibleFinalCost d G)
    (η : ProbabilityMeasure (PathSpace a b d)) :
    let tb : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
    Measurable (fun γ : PathSpace a b d ↦
      phi (multiplicity a b tb (γ tb) η) * G (γ tb, evalPushforward a b tb η)) := by
  intro tb
  have hev : Measurable (fun γ : PathSpace a b d ↦ γ tb) := (continuous_eval_const tb).measurable
  exact ((measurable_weight_multiplicity a b hϕ η).comp (measurable_const.prodMk hev)).mul
    (hG.measurable.comp (hev.prodMk measurable_const))

/-- Second part of Proposition 4.2(4):
$\mathscr{G}_\phi(\boldsymbol{\eta}) = \mathscr{G}_\phi(\boldsymbol{\eta}|_{[b, c]})$ for any
$\boldsymbol{\eta} \in \mathscr{P}(\Gamma_{[a, c]})$ with $a \le b \le c$. -/
theorem finalCost_restrictMeasure_right (hab : a ≤ b) (hbc : b ≤ c)
    (hϕ : IsAdmissibleWeight phi) (hG : IsAdmissibleFinalCost d G)
    (η : ProbabilityMeasure (PathSpace a c d)) :
    finalCost a c (hab.trans hbc) phi G η =
      finalCost b c hbc phi G (restrictMeasure hab (le_refl c) η) := by
  rw [finalCost_def, finalCost_def]; dsimp only
  rw [lintegral_restrictMeasure hab (le_refl c) η
    (measurable_finalCost_integrand b c hbc hϕ hG (restrictMeasure hab (le_refl c) η))]
  exact lintegral_congr fun _ ↦ by simp

/-- Proposition 4.2(3):
$\mathscr{G}_\phi(\boldsymbol{\eta}_1 \oplus \boldsymbol{\eta}_2) =
\mathscr{G}_\phi(\boldsymbol{\eta}_2)$ when
${\mathsf{e}_b}_\sharp \boldsymbol{\eta}_1 = {\mathsf{e}_b}_\sharp \boldsymbol{\eta}_2$. -/
theorem finalCost_concatMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (hϕ : IsAdmissibleWeight phi) (hG : IsAdmissibleFinalCost d G)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) :
    finalCost a c (hab.trans hbc) phi G (concatMeasure hab hbc η₁ η₂) =
      finalCost b c hbc phi G η₂ := by
  rw [finalCost_restrictMeasure_right hab hbc hϕ hG (concatMeasure hab hbc η₁ η₂),
    restrictMeasure_concatMeasure_right hab hbc η₁ η₂ hμ]

/-- Restriction of a running cost Lagrangian $L$ from $[a, c]$ to $[a', b'] \subseteq [a, c]$. -/
def restrictRunningCost (ha : a ≤ a') (hb' : b' ≤ c)
    (L : Set.Icc a c → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (t : Set.Icc a' b') :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
  L (intervalInclusion ha hb' t)

theorem restrictRunningCost_def (ha : a ≤ a') (hb' : b' ≤ c)
    (L : Set.Icc a c → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (t : Set.Icc a' b') :
    restrictRunningCost ha hb' L t = L (intervalInclusion ha hb' t) := by rfl

@[simp] theorem restrictRunningCost_apply (ha : a ≤ a') (hb' : b' ≤ c)
    (L : Set.Icc a c → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (t : Set.Icc a' b') (x z : EuclideanSpace ℝ (Fin d))
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    restrictRunningCost ha hb' L t x z μ =
      L ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ x z μ := by rfl

@[simp] theorem restrictRunningCost_id
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    restrictRunningCost (le_refl a) (le_refl b) L = L := by ext t x z μ; rfl

theorem restrictRunningCost_restrictRunningCost {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ c)
    (ha₂ : a₁ ≤ a₂) (hb₂ : b₂ ≤ b₁)
    (L : Set.Icc a c → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    restrictRunningCost ha₂ hb₂ (restrictRunningCost ha₁ hb₁ L) =
      restrictRunningCost (ha₁.trans ha₂) (hb₂.trans hb₁) L := by ext t x z μ; rfl

private theorem measurable_restrictRunningCost (ha : a ≤ a') (hb' : b' ≤ c)
    (hL : Measurable (fun p : Set.Icc a c × Euc d × Euc d × ProbabilityMeasure (Euc d) ↦
      L p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Measurable (fun p : Set.Icc a' b' × Euc d × Euc d × ProbabilityMeasure (Euc d) ↦
      restrictRunningCost ha hb' L p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  hL.comp (((intervalInclusion ha hb').continuous.measurable.comp
    measurable_fst).prodMk measurable_snd)

/-- Restriction of an admissible running cost to a compact subinterval preserves admissibility. -/
theorem IsAdmissibleRunningCost.restrict (ha : a ≤ a') (hb' : b' ≤ c)
    (hL : IsAdmissibleRunningCost a c d L) :
    IsAdmissibleRunningCost a' b' d (restrictRunningCost ha hb' L) := by
  have h_meas := measurable_restrictRunningCost ha hb' hL.measurable
  refine ⟨h_meas, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb')
      hL.ae_seq_lsc] with t ht htJ
    exact ht ⟨ha.trans htJ.1, htJ.2.trans hb'⟩
  · intro x z μ
    have ht : Measurable (fun t : Set.Icc a' b' ↦ restrictRunningCost ha hb' L t x z μ) :=
      h_meas.comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : Set.Icc a' b' ↦ (x, z, μ)))
    exact ht.aemeasurable
  · exact fun t x μ ↦ hL.convex_velocity (intervalInclusion ha hb' t) x μ

theorem derivEval_eq_deriv_of_mem_Ioo (hab : a ≤ b)
    (γ : PathSpace a b d) {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    derivEval a b hab ⟨t, Set.Ioo_subset_Icc_self ht⟩ γ = deriv (extendCurve a b hab γ) t := by
  rw [derivEval_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

theorem derivEval_restrictCurve_of_mem_Ioo (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (γ : PathSpace a c d) {t : ℝ} (ht : t ∈ Set.Ioo a' b') :
    derivEval a' b' hab' ⟨t, Set.Ioo_subset_Icc_self ht⟩ (restrictCurve ha hb' γ) =
      derivEval a c (ha.trans (hab'.trans hb')) ⟨t, ha.trans ht.1.le, ht.2.le.trans hb'⟩ γ := by
  have ht' : t ∈ Set.Ioo a c := ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb'⟩
  rw [derivEval_eq_deriv_of_mem_Ioo hab' _ ht,
    derivEval_eq_deriv_of_mem_Ioo (ha.trans (hab'.trans hb')) _ ht']
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact extendCurve_restrictCurve_of_mem ha hab' hb' γ hs

private theorem ae_mem_Ioo_restrict_Icc (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), t ∈ Set.Ioo a b := by
  filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
    self_mem_ae_restrict measurableSet_Icc] with t ht hIcc
  exact ht.mpr hIcc

private theorem runningCost_inner_eq_lintegral_deriv (hab : a ≤ b) (ψ : ℝ → ℝ≥0∞)
    (L : Set.Icc a b → Euc d → Euc d → ProbabilityMeasure (Euc d) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a b d)) (γ : PathSpace a b d) :
    (∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
        ψ (multiplicity a b ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
          L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ γ) (evalPushforward a b ⟨t, ht⟩ η)
      else 0) =
    ∫⁻ t in Set.Icc a b, (Set.Icc a b).indicator (fun t ↦
      let tI : Set.Icc a b := Set.projIcc a b hab t
      ψ (multiplicity a b tI (γ tI) η) *
        L tI (γ tI) (deriv (extendCurve a b hab γ) t) (evalPushforward a b tI η)) t := by
  refine lintegral_congr_ae ((ae_mem_Ioo_restrict_Icc a b).mono fun t ht ↦ ?_)
  have htIcc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  dsimp only; split_ifs; rw [Set.indicator_of_mem htIcc]
  rw [Set.projIcc_of_mem hab htIcc, derivEval_eq_deriv_of_mem_Ioo hab γ ht]

private theorem measurable_runningCost_integrand (hab : a ≤ b) (hψ : IsAdmissibleWeight ψ)
    {L : Set.Icc a b → Euc d → Euc d → ProbabilityMeasure (Euc d) → ℝ≥0∞}
    (hL : Measurable (fun p : Set.Icc a b × Euc d × Euc d × ProbabilityMeasure (Euc d) ↦
      L p.1 p.2.1 p.2.2.1 p.2.2.2))
    (η : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun γ : PathSpace a b d ↦ ∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
        ψ (multiplicity a b ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
          L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ γ) (evalPushforward a b ⟨t, ht⟩ η)
      else 0) := by
  simp_rw [runningCost_inner_eq_lintegral_deriv hab ψ L η]
  have hcont_ext : Continuous (fun p : PathSpace a b d × ℝ ↦ extendCurve a b hab p.1 p.2) := by
    rw [show (fun p : PathSpace a b d × ℝ ↦ extendCurve a b hab p.1 p.2) =
        (fun q : PathSpace a b d × Set.Icc a b ↦ q.1 q.2) ∘
          (fun p : PathSpace a b d × ℝ ↦ (p.1, Set.projIcc a b hab p.2)) from
      funext fun p ↦ by rw [Function.comp_apply, extendCurve_def]]
    exact continuous_eval.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have htI : Measurable (fun p : PathSpace a b d × ℝ ↦ Set.projIcc a b hab p.2) :=
    continuous_projIcc.measurable.comp measurable_snd
  have hγt : Measurable (fun p : PathSpace a b d × ℝ ↦ p.1 (Set.projIcc a b hab p.2)) := by
    simpa [← extendCurve_def] using hcont_ext.measurable
  have hprod : Measurable (fun p : PathSpace a b d × ℝ ↦
      let tI : Set.Icc a b := Set.projIcc a b hab p.2
      ψ (multiplicity a b tI (p.1 tI) η) *
        L tI (p.1 tI) (deriv (extendCurve a b hab p.1) p.2) (evalPushforward a b tI η)) :=
    ((measurable_weight_multiplicity a b hψ η).comp (htI.prodMk hγt)).mul (hL.comp (htI.prodMk
      (hγt.prodMk ((measurable_deriv_with_param hcont_ext).prodMk
        ((measurable_evalPushforward a b η).comp htI)))))
  have hind : (fun p : PathSpace a b d × ℝ ↦
      (Set.Icc a b).indicator (fun t ↦
        let tI : Set.Icc a b := Set.projIcc a b hab t
        ψ (multiplicity a b tI (p.1 tI) η) *
          L tI (p.1 tI) (deriv (extendCurve a b hab p.1) t) (evalPushforward a b tI η)) p.2) =
    (Set.univ ×ˢ Set.Icc a b).indicator (fun p : PathSpace a b d × ℝ ↦
      let tI : Set.Icc a b := Set.projIcc a b hab p.2
      ψ (multiplicity a b tI (p.1 tI) η) *
        L tI (p.1 tI) (deriv (extendCurve a b hab p.1) p.2) (evalPushforward a b tI η)) := by
    ext ⟨γ, t⟩; by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
  exact ((hind ▸ hprod.indicator (MeasurableSet.univ.prod measurableSet_Icc))).lintegral_prod_right'

private theorem runningCost_inner_restrict_eq (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (ψ : ℝ → ℝ≥0∞) (L : Set.Icc a c → Euc d → Euc d → ProbabilityMeasure (Euc d) → ℝ≥0∞)
    (η : ProbabilityMeasure (PathSpace a c d)) (γ : PathSpace a c d) :
    (∫⁻ t in Set.Icc a' b', if ht : t ∈ Set.Icc a' b' then
        ψ (multiplicity a' b' ⟨t, ht⟩ (restrictCurve ha hb' γ ⟨t, ht⟩)
            (restrictMeasure ha hb' η)) *
          restrictRunningCost ha hb' L ⟨t, ht⟩ (restrictCurve ha hb' γ ⟨t, ht⟩)
            (derivEval a' b' hab' ⟨t, ht⟩ (restrictCurve ha hb' γ))
            (evalPushforward a' b' ⟨t, ht⟩ (restrictMeasure ha hb' η))
      else 0) =
    ∫⁻ t in Set.Icc a' b', if ht : t ∈ Set.Icc a c then
        ψ (multiplicity a c ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
          L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a c (ha.trans (hab'.trans hb')) ⟨t, ht⟩ γ)
            (evalPushforward a c ⟨t, ht⟩ η)
      else 0 := by
  refine lintegral_congr_ae ((ae_mem_Ioo_restrict_Icc a' b').mono fun t ht ↦ ?_)
  have htJ : t ∈ Set.Icc a' b' := Set.Ioo_subset_Icc_self ht
  have htI : t ∈ Set.Icc a c := ⟨ha.trans htJ.1, htJ.2.trans hb'⟩
  dsimp only; split_ifs; simp [derivEval_restrictCurve_of_mem_Ioo ha hab' hb' γ ht]

private theorem runningCost_restrictMeasure_eq_of_measurable
    (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c) (hψ : IsAdmissibleWeight ψ)
    (hL : Measurable (fun p : Set.Icc a c × Euc d × Euc d × ProbabilityMeasure (Euc d) ↦
      L p.1 p.2.1 p.2.2.1 p.2.2.2))
    (η : ProbabilityMeasure (PathSpace a c d)) :
    runningCost a' b' hab' ψ (restrictRunningCost ha hb' L) (restrictMeasure ha hb' η) =
      ∫⁻ γ : PathSpace a c d, (∫⁻ t in Set.Icc a' b', if ht : t ∈ Set.Icc a c then
          ψ (multiplicity a c ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
            L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a c (ha.trans (hab'.trans hb')) ⟨t, ht⟩ γ)
              (evalPushforward a c ⟨t, ht⟩ η)
        else 0) ∂(η : Measure (PathSpace a c d)) := by
  rw [runningCost_def, lintegral_restrictMeasure ha hb' η
    (measurable_runningCost_integrand hab' hψ (measurable_restrictRunningCost ha hb' hL)
      (restrictMeasure ha hb' η))]
  exact lintegral_congr (runningCost_inner_restrict_eq ha hab' hb' ψ L η)

/-- First part of Proposition 4.2(4):
$\mathscr{L}_\psi(\boldsymbol{\eta}) \ge \mathscr{L}_\psi(\boldsymbol{\eta}|_J)$ for any
$J = [a', b'] \subseteq [a, c]$ and $\boldsymbol{\eta} \in \mathscr{P}(\Gamma_{[a, c]})$. -/
theorem runningCost_restrictMeasure_le (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (hψ : IsAdmissibleWeight ψ) (hL : IsAdmissibleRunningCost a c d L)
    (η : ProbabilityMeasure (PathSpace a c d)) :
    runningCost a' b' hab' ψ (restrictRunningCost ha hb' L) (restrictMeasure ha hb' η) ≤
      runningCost a c (ha.trans (hab'.trans hb')) ψ L η := by
  rw [runningCost_restrictMeasure_eq_of_measurable ha hab' hb' hψ hL.measurable η, runningCost_def]
  exact lintegral_mono fun _ ↦ lintegral_mono_set (Set.Icc_subset_Icc ha hb')

/-- Additivity of the running cost under interval splitting $[a, c] = [a, b] \cup [b, c]$. -/
theorem runningCost_eq_add_restrictMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (hψ : IsAdmissibleWeight ψ) (hL : IsAdmissibleRunningCost a c d L)
    (η : ProbabilityMeasure (PathSpace a c d)) :
    runningCost a c (hab.trans hbc) ψ L η =
      runningCost a b hab ψ (restrictRunningCost (le_refl a) hbc L)
        (restrictMeasure (le_refl a) hbc η) +
      runningCost b c hbc ψ (restrictRunningCost hab (le_refl c) L)
        (restrictMeasure hab (le_refl c) η) := by
  have hac : a ≤ c := hab.trans hbc
  rw [runningCost_restrictMeasure_eq_of_measurable (le_refl a) hab hbc hψ hL.measurable η,
    runningCost_restrictMeasure_eq_of_measurable hab hbc (le_refl c) hψ hL.measurable η,
    runningCost_def]
  have h_meas₁ : Measurable (fun γ : PathSpace a c d ↦
      ∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a c then
          ψ (multiplicity a c ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
            L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a c hac ⟨t, ht⟩ γ) (evalPushforward a c ⟨t, ht⟩ η)
        else 0) := by
    simp_rw [← runningCost_inner_restrict_eq (le_refl a) hab hbc ψ L η]
    exact (measurable_runningCost_integrand hab hψ
      (measurable_restrictRunningCost (le_refl a) hbc hL.measurable)
      (restrictMeasure (le_refl a) hbc η)).comp (measurable_restrictCurve (le_refl a) hbc)
  rw [← lintegral_add_left h_meas₁]; refine lintegral_congr fun γ ↦ ?_
  have hdisj : Disjoint (Set.Icc a b) (Set.Ioc b c) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.1
  have hsplit := lintegral_union (μ := volume) (f := fun t : ℝ ↦
    if ht : t ∈ Set.Icc a c then
      ψ (multiplicity a c ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
        L ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval a c hac ⟨t, ht⟩ γ) (evalPushforward a c ⟨t, ht⟩ η)
    else 0) measurableSet_Ioc hdisj
  rwa [Set.Icc_union_Ioc_eq_Icc hab hbc,
    Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc] at hsplit

/-- Proposition 4.2(2):
$\mathscr{L}_\psi(\boldsymbol{\eta}_1 \oplus \boldsymbol{\eta}_2) =
\mathscr{L}_\psi(\boldsymbol{\eta}_1) + \mathscr{L}_\psi(\boldsymbol{\eta}_2)$ when
${\mathsf{e}_b}_\sharp \boldsymbol{\eta}_1 = {\mathsf{e}_b}_\sharp \boldsymbol{\eta}_2$. -/
theorem runningCost_concatMeasure (hab : a ≤ b) (hbc : b ≤ c)
    (hψ : IsAdmissibleWeight ψ) (hL : IsAdmissibleRunningCost a c d L)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂) :
    runningCost a c (hab.trans hbc) ψ L (concatMeasure hab hbc η₁ η₂) =
      runningCost a b hab ψ (restrictRunningCost (le_refl a) hbc L) η₁ +
      runningCost b c hbc ψ (restrictRunningCost hab (le_refl c) L) η₂ := by
  rw [runningCost_eq_add_restrictMeasure hab hbc hψ hL (concatMeasure hab hbc η₁ η₂),
    restrictMeasure_concatMeasure_left hab hbc η₁ η₂,
    restrictMeasure_concatMeasure_right hab hbc η₁ η₂ hμ]

end Prop4_2

/-! ## Section 4.5: Restriction and Concatenation of Lifted Multiagent Solutions -/

private theorem ae_map_of_ae_of_continuous {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → Y} (hf : Continuous f)
    {P : Y → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂μ.map f, P y := by
  rw [ae_iff] at h ⊢
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null h
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le; rw [zero_add]
  obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ :=
    hN_meas.compl.exists_isCompact_sdiff_lt (measure_ne_top μ Nᶜ) hε.ne'
  calc (μ.map f) {y : Y | ¬ P y}
      ≤ (μ.map f) (f '' K)ᶜ := measure_mono <| by
          rintro y hy ⟨x, hxK, rfl⟩; exact hy (by_contra fun hnot ↦ hK_sub hxK (hN_sub hnot))
    _ = μ (f ⁻¹' (f '' K)ᶜ) :=
        Measure.map_apply hf.measurable ((hK_comp.image hf).isClosed.measurableSet).compl
    _ ≤ μ (N ∪ (Nᶜ \ K)) := measure_mono fun x hx ↦ by
        by_cases hxN : x ∈ N
        · exact Or.inl hxN
        · exact Or.inr ⟨hxN, fun hxK ↦ hx ⟨x, hxK, rfl⟩⟩
    _ ≤ μ N + μ (Nᶜ \ K) := measure_union_le _ _
    _ ≤ ε := by rw [hN_null, zero_add]; exact hK_lt.le

section TrajectorySolutions

variable {a b c a' b' : ℝ} {d : ℕ}
  {F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
  {θ : Set.Icc a c → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}

/-- Restriction of a multiagent dynamics multifunction $F$ from $[a, c]$ to
$[a', b'] \subseteq [a, c]$. -/
def restrictDynamics (ha : a ≤ a') (hb' : b' ≤ c)
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc a' b') :
    EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) :=
  F (intervalInclusion ha hb' t)

theorem restrictDynamics_def (ha : a ≤ a') (hb' : b' ≤ c)
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc a' b') :
    restrictDynamics ha hb' F t = F (intervalInclusion ha hb' t) := by rfl

@[simp] theorem restrictDynamics_apply (ha : a ≤ a') (hb' : b' ≤ c)
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc a' b') (x : EuclideanSpace ℝ (Fin d))
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    restrictDynamics ha hb' F t x μ =
      F ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ x μ := by rfl

@[simp] theorem restrictDynamics_id
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    restrictDynamics (le_refl a) (le_refl b) F = F := by ext t x μ; rfl

theorem restrictDynamics_restrictDynamics {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ c)
    (ha₂ : a₁ ≤ a₂) (hb₂ : b₂ ≤ b₁)
    (F : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    restrictDynamics ha₂ hb₂ (restrictDynamics ha₁ hb₁ F) =
      restrictDynamics (ha₁.trans ha₂) (hb₂.trans hb₁) F := by ext t x μ; rfl

theorem restrictCurve_mem_trajectorySolutions (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    {x : EuclideanSpace ℝ (Fin d)} {γ : PathSpace a c d}
    (hγ : γ ∈ trajectorySolutions a c (ha.trans (hab'.trans hb')) F θ x) :
    restrictCurve ha hb' γ ∈
      trajectorySolutions a' b' hab' (restrictDynamics ha hb' F)
        (fun t ↦ θ ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩)
        (restrictCurve ha hb' γ ⟨a', Set.left_mem_Icc.mpr hab'⟩) := by
  have hac : a ≤ c := ha.trans (hab'.trans hb')
  rcases (mem_trajectorySolutions_iff a c hac F θ x γ).mp hγ with ⟨hAC, _, hF⟩
  rw [mem_trajectorySolutions_iff]
  refine ⟨(hAC.mono (by rw [uIcc_of_le hab', uIcc_of_le hac]; exact Set.Icc_subset_Icc ha hb'))
    |>.congr (by rw [uIcc_of_le hab']; exact (eqOn_extendCurve_restrictCurve ha hab' hb' γ).symm),
    rfl, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb') hF,
    ae_mem_Ioo_restrict_Icc a' b'] with t ht htIoo htJ
  rw [derivEval_restrictCurve_of_mem_Ioo ha hab' hb' γ htIoo]
  exact ht ⟨ha.trans htJ.1, htJ.2.trans hb'⟩

theorem concatCurve_mem_trajectorySolutions (hab : a ≤ b) (hbc : b ≤ c)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {γ₁ : PathSpace a b d} {γ₂ : PathSpace b c d}
    (hγ₁ : γ₁ ∈ trajectorySolutions a b hab (restrictDynamics (le_refl a) hbc F)
      (fun t ↦ θ ⟨t.1, t.2.1, t.2.2.trans hbc⟩) x₁)
    (hγ₂ : γ₂ ∈ trajectorySolutions b c hbc (restrictDynamics hab (le_refl c) F)
      (fun t ↦ θ ⟨t.1, hab.trans t.2.1, t.2.2⟩) x₂)
    (hγ : γ₁ ⟨b, Set.right_mem_Icc.mpr hab⟩ = γ₂ ⟨b, Set.left_mem_Icc.mpr hbc⟩) :
    concatCurve hab hbc γ₁ γ₂ ∈ trajectorySolutions a c (hab.trans hbc) F θ x₁ := by
  have hac : a ≤ c := hab.trans hbc
  have hleft := restrictCurve_concatCurve_left hab hbc γ₁ γ₂
  have hright := restrictCurve_concatCurve_right hab hbc γ₁ γ₂ hγ
  rcases (mem_trajectorySolutions_iff a b hab _ _ x₁ γ₁).mp hγ₁ with ⟨hAC₁, hinit₁, hF₁⟩
  rcases (mem_trajectorySolutions_iff b c hbc _ _ x₂ γ₂).mp hγ₂ with ⟨hAC₂, _, hF₂⟩
  rw [mem_trajectorySolutions_iff]
  refine ⟨((hleft ▸ hAC₁).congr (by
      rw [uIcc_of_le hab]; exact eqOn_extendCurve_restrictCurve (le_refl a) hab hbc _)).trans
    ((hright ▸ hAC₂).congr (by
      rw [uIcc_of_le hbc]; exact eqOn_extendCurve_restrictCurve hab hbc (le_refl c) _)),
    by rw [concatCurve_apply_of_le hab hbc γ₁ γ₂ ⟨a, Set.left_mem_Icc.mpr hac⟩ hab, hinit₁], ?_⟩
  rw [show volume.restrict (Set.Icc a c) = volume.restrict (Set.Icc a b ∪ Set.Icc b c) by
    rw [Set.Icc_union_Icc_eq_Icc hab hbc], ae_restrict_union_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [hF₁, ae_mem_Ioo_restrict_Icc a b] with t ht htIoo htI
    have hderiv :=
      derivEval_restrictCurve_of_mem_Ioo (le_refl a) hab hbc (concatCurve hab hbc γ₁ γ₂) htIoo
    rw [hleft] at hderiv
    rw [← hderiv, concatCurve_apply_of_le hab hbc γ₁ γ₂ ⟨t, htI⟩ (Set.Ioo_subset_Icc_self htIoo).2]
    exact ht (Set.Ioo_subset_Icc_self htIoo)
  · filter_upwards [hF₂, ae_mem_Ioo_restrict_Icc b c] with t ht htIoo htI
    have hderiv :=
      derivEval_restrictCurve_of_mem_Ioo hab hbc (le_refl c) (concatCurve hab hbc γ₁ γ₂) htIoo
    rw [hright] at hderiv
    rw [← hderiv,
      concatCurve_apply_of_ge_of_eq hab hbc γ₁ γ₂ hγ ⟨t, htI⟩ (Set.Ioo_subset_Icc_self htIoo).1]
    exact ht (Set.Ioo_subset_Icc_self htIoo)

end TrajectorySolutions

section LiftedSolutions

variable {a b c a' b' : ℝ} {hab : a ≤ b} {d : ℕ}
  {F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
  {Fc : Set.Icc a c → EuclideanSpace ℝ (Fin d) →
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
  {μ μb : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
  {η : ProbabilityMeasure (PathSpace a b d)} {ηc : ProbabilityMeasure (PathSpace a c d)}
  {η₁ : ProbabilityMeasure (PathSpace a b d)} {η₂ : ProbabilityMeasure (PathSpace b c d)}

/-- The time-$t$ marginal ${\mathsf{e}_t}_\sharp \boldsymbol{\eta} \in \mathscr{P}_2(\mathbb{R}^d)$
of an admissible lifted multiagent solution $\boldsymbol{\eta} \in \boldsymbol{S}_{[a, b]}(\mu)$. -/
noncomputable def evalWasserstein (hη : η ∈ liftedSolutions a b hab F μ) (t : Set.Icc a b) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.WassersteinSpace.mk (evalPushforward a b t η)
    (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη t)

theorem evalWasserstein_def (hη : η ∈ liftedSolutions a b hab F μ) (t : Set.Icc a b) :
    evalWasserstein hη t = TauCeti.WassersteinSpace.mk (evalPushforward a b t η)
      (hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη t) := by rfl

@[simp] theorem evalWasserstein_toProbabilityMeasure
    (hη : η ∈ liftedSolutions a b hab F μ) (t : Set.Icc a b) :
    ((evalWasserstein hη t : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) = evalPushforward a b t η :=
  TauCeti.WassersteinSpace.coe_mk _ _

@[simp] theorem evalWasserstein_initial (hη : η ∈ liftedSolutions a b hab F μ) :
    evalWasserstein hη ⟨a, Set.left_mem_Icc.mpr hab⟩ = μ :=
  TauCeti.WassersteinSpace.ext <| by
    rw [evalWasserstein_toProbabilityMeasure, evalPushforward_initial_of_mem_liftedSolutions hη]

theorem liftedSolutions_congr_wasserstein (hab : a ≤ b)
    (F : Set.Icc a b → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)))
    {μ₁ μ₂ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : (μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) =
      (μ₂ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) :
    liftedSolutions a b hab F μ₁ = liftedSolutions a b hab F μ₂ := by
  rw [TauCeti.WassersteinSpace.ext hμ]

/-- On a degenerate interval $[a, a]$, the trajectory solution graph is always closed in
$\mathbb{R}^d \times \Gamma_{[a,a]}$. -/
theorem hasClosedSolutionGraph_self (a : ℝ) {d : ℕ}
    (F : Set.Icc a a → EuclideanSpace ℝ (Fin d) →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))) :
    HasClosedSolutionGraph a a (le_refl a) F := by
  rw [hasClosedSolutionGraph_iff]; intro θ _hθ
  have hvol : volume.restrict (Set.Icc a a) = 0 :=
    Measure.restrict_eq_zero.mpr (by rw [Set.Icc_self, Real.volume_singleton])
  have heq : {p : Euc d × PathSpace a a d | p.2 ∈ trajectorySolutions a a (le_refl a) F θ p.1} =
      {p : Euc d × PathSpace a a d |
        evalMap a a d ⟨a, Set.left_mem_Icc.mpr (le_refl a)⟩ p.2 = p.1} := by
    ext p; simp only [Set.mem_ofPred_eq, mem_trajectorySolutions_iff, evalMap_apply]
    refine ⟨fun h ↦ h.2.1, fun hinit ↦ ⟨?_, hinit, by rw [hvol]; simp⟩⟩
    rw [show extendCurve a a (le_refl a) p.2 = fun _ ↦ p.2 ⟨a, Set.left_mem_Icc.mpr (le_refl a)⟩
      from funext fun t ↦ by
        rw [extendCurve_def]; congr 1
        exact Subtype.ext <| le_antisymm
          (Set.projIcc a a (le_refl a) t).2.2 (Set.projIcc a a (le_refl a) t).2.1]
  rw [heq]; exact isClosed_eq ((continuous_evalMap a a d _).comp continuous_snd) continuous_fst

/-- Restriction of a path measure with finite second moment retains finite second moment. -/
theorem hasFiniteMoment_restrictMeasure (ha : a ≤ a') (hb' : b' ≤ c)
    {η : ProbabilityMeasure (PathSpace a c d)}
    (hη : TauCeti.HasFiniteMoment 2 (η : Measure (PathSpace a c d))) :
    TauCeti.HasFiniteMoment 2
      ((restrictMeasure ha hb' η : ProbabilityMeasure (PathSpace a' b' d)) :
        Measure (PathSpace a' b' d)) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : PathSpace a' b' d)]
  have hmeas : Measurable (fun γ' : PathSpace a' b' d ↦
      edist (0 : PathSpace a' b' d) γ' ^ (2 : ℝ≥0∞).toReal) :=
    measurable_edist_right.pow_const _
  rw [restrictMeasure_toMeasure, lintegral_map hmeas (measurable_restrictCurve ha hb')]
  have hfin :
      ∫⁻ γ : PathSpace a c d, edist (0 : PathSpace a c d) γ ^ (2 : ℝ≥0∞).toReal
        ∂(η : Measure (PathSpace a c d)) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
      (0 : PathSpace a c d) (η : Measure (PathSpace a c d))).mp hη
  refine ne_top_of_le_ne_top hfin (lintegral_mono fun γ ↦ ?_)
  refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
  rw [edist_dist, edist_dist, dist_zero_left, dist_zero_left]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr fun t ↦ by
    rw [restrictCurve_apply]; exact ContinuousMap.norm_coe_le_norm γ _

theorem restrictMeasure_mem_liftedSolutions (ha : a ≤ a') (hab' : a' ≤ b') (hb' : b' ≤ c)
    (hF : HasClosedSolutionGraph a' b' hab' (restrictDynamics ha hb' Fc))
    (hη : ηc ∈ liftedSolutions a c (ha.trans (hab'.trans hb')) Fc μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (ηc : Measure (PathSpace a c d))) :
    restrictMeasure ha hb' ηc ∈
      liftedSolutions a' b' hab' (restrictDynamics ha hb' Fc)
        (evalWasserstein hη ⟨a', ha, hab'.trans hb'⟩) := by
  have hfin := hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη
  rw [mem_liftedSolutions_iff_ae_of_isClosed hF _ _
    (hasFiniteMoment_restrictMeasure ha hb' hη_fin)]
  have hfin' : ∀ t : Set.Icc a' b', TauCeti.HasFiniteMoment 2
      ((evalPushforward a' b' t (restrictMeasure ha hb' ηc) : ProbabilityMeasure (Euc d)) :
        Measure (Euc d)) := fun t ↦ by
    rw [evalPushforward_restrictMeasure]; exact hfin ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩
  refine ⟨hfin', by rw [evalPushforward_restrictMeasure, evalWasserstein_toProbabilityMeasure], ?_⟩
  rw [restrictMeasure_toMeasure, show
    (fun t : Set.Icc a' b' ↦ TauCeti.WassersteinSpace.mk
      (evalPushforward a' b' t (restrictMeasure ha hb' ηc)) (hfin' t)) = fun t ↦
      TauCeti.WassersteinSpace.mk (evalPushforward a c ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩ ηc)
        (hfin ⟨t.1, ha.trans t.2.1, t.2.2.trans hb'⟩) from
    funext fun t ↦ TauCeti.WassersteinSpace.ext <| by simp]
  exact ae_map_of_ae_of_continuous (continuous_restrictCurve ha hb')
    ((liftedSolutions_subset_ae hη hfin).mono fun _ hγ ↦
      restrictCurve_mem_trajectorySolutions ha hab' hb' hγ)

theorem restrictMeasure_left_mem_liftedSolutions (hab : a ≤ b) (hbc : b ≤ c)
    (hF : HasClosedSolutionGraph a b hab (restrictDynamics (le_refl a) hbc Fc))
    (hη : ηc ∈ liftedSolutions a c (hab.trans hbc) Fc μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (ηc : Measure (PathSpace a c d))) :
    restrictMeasure (le_refl a) hbc ηc ∈
      liftedSolutions a b hab (restrictDynamics (le_refl a) hbc Fc) μ := by
  have h := restrictMeasure_mem_liftedSolutions (le_refl a) hab hbc hF hη hη_fin
  rwa [evalWasserstein_initial hη] at h

theorem restrictMeasure_right_mem_liftedSolutions (hab : a ≤ b) (hbc : b ≤ c)
    (hF : HasClosedSolutionGraph b c hbc (restrictDynamics hab (le_refl c) Fc))
    (hη : ηc ∈ liftedSolutions a c (hab.trans hbc) Fc μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (ηc : Measure (PathSpace a c d))) :
    restrictMeasure hab (le_refl c) ηc ∈
      liftedSolutions b c hbc (restrictDynamics hab (le_refl c) Fc)
        (evalWasserstein hη ⟨b, hab, hbc⟩) :=
  restrictMeasure_mem_liftedSolutions hab hbc (le_refl c) hF hη hη_fin

theorem restrictMeasure_mem_liftedSolutions_self (ha : a ≤ b') (hb' : b' ≤ c)
    (hη : ηc ∈ liftedSolutions a c (ha.trans hb') Fc μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (ηc : Measure (PathSpace a c d))) :
    restrictMeasure ha hb' ηc ∈
      liftedSolutions b' b' (le_refl b') (restrictDynamics ha hb' Fc)
        (evalWasserstein hη ⟨b', ha, hb'⟩) :=
  restrictMeasure_mem_liftedSolutions ha (le_refl b') hb' (hasClosedSolutionGraph_self b' _)
    hη hη_fin

theorem restrictMeasure_left_mem_liftedSolutions_self (hac : a ≤ c)
    (hη : ηc ∈ liftedSolutions a c hac Fc μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (ηc : Measure (PathSpace a c d))) :
    restrictMeasure (le_refl a) hac ηc ∈
      liftedSolutions a a (le_refl a) (restrictDynamics (le_refl a) hac Fc) μ :=
  restrictMeasure_left_mem_liftedSolutions (le_refl a) hac (hasClosedSolutionGraph_self a _)
    hη hη_fin

theorem restrictMeasure_right_mem_liftedSolutions_self (hac : a ≤ c)
    (hη : ηc ∈ liftedSolutions a c hac Fc μ)
    (hη_fin : TauCeti.HasFiniteMoment 2 (ηc : Measure (PathSpace a c d))) :
    restrictMeasure hac (le_refl c) ηc ∈
      liftedSolutions c c (le_refl c) (restrictDynamics hac (le_refl c) Fc)
        (evalWasserstein hη ⟨c, hac, le_refl c⟩) :=
  restrictMeasure_right_mem_liftedSolutions hac (le_refl c) (hasClosedSolutionGraph_self c _)
    hη hη_fin

private theorem evalPushforward_concatMeasure_of_le (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (t : Set.Icc a c) (ht : t.1 ≤ b) :
    evalPushforward a c t (concatMeasure hab hbc η₁ η₂) =
      evalPushforward a b ⟨t.1, t.2.1, ht⟩ η₁ := by
  have h := evalPushforward_restrictMeasure (le_refl a) hbc ⟨t.1, t.2.1, ht⟩
    (concatMeasure hab hbc η₁ η₂)
  rw [restrictMeasure_concatMeasure_left hab hbc η₁ η₂] at h; exact h.symm

private theorem evalPushforward_concatMeasure_of_ge (hab : a ≤ b) (hbc : b ≤ c)
    (η₁ : ProbabilityMeasure (PathSpace a b d)) (η₂ : ProbabilityMeasure (PathSpace b c d))
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂)
    (t : Set.Icc a c) (ht : b ≤ t.1) :
    evalPushforward a c t (concatMeasure hab hbc η₁ η₂) =
      evalPushforward b c ⟨t.1, ht, t.2.2⟩ η₂ := by
  have h := evalPushforward_restrictMeasure hab (le_refl c) ⟨t.1, ht, t.2.2⟩
    (concatMeasure hab hbc η₁ η₂)
  rw [restrictMeasure_concatMeasure_right hab hbc η₁ η₂ hμ] at h; exact h.symm

/-- Concatenation of two compatible path measures with finite second moments retains finite
second moment. -/
theorem hasFiniteMoment_concatMeasure (hab : a ≤ b) (hbc : b ≤ c)
    {η₁ : ProbabilityMeasure (PathSpace a b d)} {η₂ : ProbabilityMeasure (PathSpace b c d)}
    (hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂)
    (hη₁ : TauCeti.HasFiniteMoment 2 (η₁ : Measure (PathSpace a b d)))
    (hη₂ : TauCeti.HasFiniteMoment 2 (η₂ : Measure (PathSpace b c d))) :
    TauCeti.HasFiniteMoment 2
      ((concatMeasure hab hbc η₁ η₂ : ProbabilityMeasure (PathSpace a c d)) :
        Measure (PathSpace a c d)) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
    (0 : PathSpace a c d)]
  have hmeas : Measurable (fun γ : PathSpace a c d ↦
      edist (0 : PathSpace a c d) γ ^ (2 : ℝ≥0∞).toReal) :=
    measurable_edist_right.pow_const _
  rw [concatMeasure_toMeasure, lintegral_map hmeas (measurable_concatCurve hab hbc)]
  let f₁ : PathSpace a b d → ℝ≥0∞ :=
    fun γ₁ ↦ edist (0 : PathSpace a b d) γ₁ ^ (2 : ℝ≥0∞).toReal
  let f₂ : PathSpace b c d → ℝ≥0∞ :=
    fun γ₂ ↦ edist (0 : PathSpace b c d) γ₂ ^ (2 : ℝ≥0∞).toReal
  have hf₁ : Measurable f₁ := measurable_edist_right.pow_const _
  have hf₂ : Measurable f₂ := measurable_edist_right.pow_const _
  have hbound : ∀ p : PathSpace a b d × PathSpace b c d,
      edist (0 : PathSpace a c d) (concatCurve hab hbc p.1 p.2) ^ (2 : ℝ≥0∞).toReal ≤
        2 * f₁ p.1 + 8 * f₂ p.2 := fun p ↦ by
    have hnorm : ‖concatCurve hab hbc p.1 p.2‖ ≤ ‖p.1‖ + 2 * ‖p.2‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      rw [concatCurve_apply_eq_extendCurve, extendCurve_def, extendCurve_def]
      have h1 : ‖p.1 (Set.projIcc a b hab t.1)‖ ≤ ‖p.1‖ := ContinuousMap.norm_coe_le_norm p.1 _
      have h2 : ‖p.2 (Set.projIcc b c hbc t.1)‖ ≤ ‖p.2‖ := ContinuousMap.norm_coe_le_norm p.2 _
      have h3 : ‖p.2 ⟨b, Set.left_mem_Icc.mpr hbc⟩‖ ≤ ‖p.2‖ :=
        ContinuousMap.norm_coe_le_norm p.2 _
      calc
        ‖p.1 (Set.projIcc a b hab t.1) + p.2 (Set.projIcc b c hbc t.1) -
            p.2 ⟨b, Set.left_mem_Icc.mpr hbc⟩‖
          ≤ ‖p.1 (Set.projIcc a b hab t.1) + p.2 (Set.projIcc b c hbc t.1)‖ +
              ‖p.2 ⟨b, Set.left_mem_Icc.mpr hbc⟩‖ := norm_sub_le _ _
        _ ≤ ‖p.1 (Set.projIcc a b hab t.1)‖ + ‖p.2 (Set.projIcc b c hbc t.1)‖ +
              ‖p.2 ⟨b, Set.left_mem_Icc.mpr hbc⟩‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖p.1‖ + ‖p.2‖ + ‖p.2‖ := add_le_add (add_le_add h1 h2) h3
        _ = ‖p.1‖ + 2 * ‖p.2‖ := by ring
    have hsq : ‖concatCurve hab hbc p.1 p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 8 * ‖p.2‖ ^ 2 := by
      have hsq₁ : ‖concatCurve hab hbc p.1 p.2‖ ^ 2 ≤ (‖p.1‖ + 2 * ‖p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      nlinarith [sq_nonneg (‖p.1‖ - 2 * ‖p.2‖)]
    dsimp only [f₁, f₂]
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two,
      edist_dist, dist_zero_left, edist_dist, dist_zero_left, edist_dist, dist_zero_left,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    calc
      ENNReal.ofReal (‖concatCurve hab hbc p.1 p.2‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖p.1‖ ^ 2 + 8 * ‖p.2‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
      _ = 2 * ENNReal.ofReal (‖p.1‖ ^ 2) + 8 * ENNReal.ofReal (‖p.2‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hfin₁ : ∫⁻ γ₁ : PathSpace a b d, f₁ γ₁ ∂(η₁ : Measure (PathSpace a b d)) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
      (0 : PathSpace a b d) (η₁ : Measure (PathSpace a b d))).mp hη₁
  have hfin₂ : ∫⁻ γ₂ : PathSpace b c d, f₂ γ₂ ∂(η₂ : Measure (PathSpace b c d)) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
      (0 : PathSpace b c d) (η₂ : Measure (PathSpace b c d))).mp hη₂
  have hfin_rhs :
      2 * ∫⁻ γ₁ : PathSpace a b d, f₁ γ₁ ∂(η₁ : Measure (PathSpace a b d)) +
        8 * ∫⁻ γ₂ : PathSpace b c d, f₂ γ₂ ∂(η₂ : Measure (PathSpace b c d)) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hfin₁, ENNReal.mul_ne_top (by simp) hfin₂⟩
  refine ne_top_of_le_ne_top hfin_rhs ?_
  have hm₁ : Measurable (fun p : PathSpace a b d × PathSpace b c d ↦ f₁ p.1) :=
    hf₁.comp measurable_fst
  have hm₂ : Measurable (fun p : PathSpace a b d × PathSpace b c d ↦ f₂ p.2) :=
    hf₂.comp measurable_snd
  calc
    ∫⁻ p : PathSpace a b d × PathSpace b c d,
        edist (0 : PathSpace a c d) (concatCurve hab hbc p.1 p.2) ^ (2 : ℝ≥0∞).toReal
          ∂concatCouplingMeasure hab hbc η₁ η₂
      ≤ ∫⁻ p : PathSpace a b d × PathSpace b c d, (2 * f₁ p.1 + 8 * f₂ p.2)
          ∂concatCouplingMeasure hab hbc η₁ η₂ := lintegral_mono hbound
    _ = 2 * ∫⁻ p, f₁ p.1 ∂concatCouplingMeasure hab hbc η₁ η₂ +
          8 * ∫⁻ p, f₂ p.2 ∂concatCouplingMeasure hab hbc η₁ η₂ := by
        rw [lintegral_add_left (hm₁.const_mul 2), lintegral_const_mul _ hm₁,
          lintegral_const_mul _ hm₂]
    _ = 2 * ∫⁻ γ₁, f₁ γ₁ ∂(η₁ : Measure (PathSpace a b d)) +
          8 * ∫⁻ γ₂, f₂ γ₂ ∂(η₂ : Measure (PathSpace b c d)) := by
        rw [← lintegral_map hf₁ measurable_fst, concatCouplingMeasure_map_fst,
          ← lintegral_map hf₂ measurable_snd, concatCouplingMeasure_map_snd hab hbc η₁ η₂ hμ]

theorem concatMeasure_mem_liftedSolutions (hab : a ≤ b) (hbc : b ≤ c)
    (hF : HasClosedSolutionGraph a c (hab.trans hbc) Fc)
    (hη₁ : η₁ ∈ liftedSolutions a b hab (restrictDynamics (le_refl a) hbc Fc) μ)
    (hη₂ : η₂ ∈ liftedSolutions b c hbc (restrictDynamics hab (le_refl c) Fc) μb)
    (hμb : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      (μb : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
    (hη₁_fin : TauCeti.HasFiniteMoment 2 (η₁ : Measure (PathSpace a b d)))
    (hη₂_fin : TauCeti.HasFiniteMoment 2 (η₂ : Measure (PathSpace b c d))) :
    concatMeasure hab hbc η₁ η₂ ∈ liftedSolutions a c (hab.trans hbc) Fc μ := by
  have hac : a ≤ c := hab.trans hbc
  have hμ : evalPushforward a b ⟨b, Set.right_mem_Icc.mpr hab⟩ η₁ =
      evalPushforward b c ⟨b, Set.left_mem_Icc.mpr hbc⟩ η₂ :=
    hμb.trans (evalPushforward_initial_of_mem_liftedSolutions hη₂).symm
  have hfin₁ := hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη₁
  have hfin₂ := hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη₂
  have htraj₁ := liftedSolutions_subset_ae hη₁ hfin₁
  have htraj₂ := liftedSolutions_subset_ae hη₂ hfin₂
  rw [mem_liftedSolutions_iff_ae_of_isClosed hF _ _
    (hasFiniteMoment_concatMeasure hab hbc hμ hη₁_fin hη₂_fin)]
  have hfin : ∀ t : Set.Icc a c, TauCeti.HasFiniteMoment 2
      ((evalPushforward a c t (concatMeasure hab hbc η₁ η₂) : ProbabilityMeasure (Euc d)) :
        Measure (Euc d)) := fun t ↦ by
    by_cases ht : t.1 ≤ b
    · rw [evalPushforward_concatMeasure_of_le hab hbc η₁ η₂ t ht]; exact hfin₁ ⟨t.1, t.2.1, ht⟩
    · rw [evalPushforward_concatMeasure_of_ge hab hbc η₁ η₂ hμ t (le_of_not_ge ht)]
      exact hfin₂ ⟨t.1, le_of_not_ge ht, t.2.2⟩
  refine ⟨hfin, by rw [evalPushforward_concatMeasure_of_le hab hbc η₁ η₂
    ⟨a, Set.left_mem_Icc.mpr hac⟩ hab, evalPushforward_initial_of_mem_liftedSolutions hη₁], ?_⟩
  rw [concatMeasure_toMeasure]
  let θ : Set.Icc a c → W2 d := fun t ↦
    TauCeti.WassersteinSpace.mk (evalPushforward a c t (concatMeasure hab hbc η₁ η₂)) (hfin t)
  rw [show (fun t : Set.Icc a b ↦ TauCeti.WassersteinSpace.mk (evalPushforward a b t η₁) (hfin₁ t))
      = fun t ↦ θ ⟨t.1, t.2.1, t.2.2.trans hbc⟩ from funext fun t ↦ TauCeti.WassersteinSpace.ext
        (by simpa [θ] using (evalPushforward_concatMeasure_of_le hab hbc η₁ η₂
          ⟨t.1, t.2.1, t.2.2.trans hbc⟩ t.2.2).symm)] at htraj₁
  rw [show (fun t : Set.Icc b c ↦ TauCeti.WassersteinSpace.mk (evalPushforward b c t η₂) (hfin₂ t))
      = fun t ↦ θ ⟨t.1, hab.trans t.2.1, t.2.2⟩ from funext fun t ↦ TauCeti.WassersteinSpace.ext
        (by simpa [θ] using (evalPushforward_concatMeasure_of_ge hab hbc η₁ η₂ hμ
          ⟨t.1, hab.trans t.2.1, t.2.2⟩ t.2.1).symm)] at htraj₂
  refine ae_map_of_ae_of_continuous (continuous_concatCurve hab hbc) ?_
  have hae₁ : ∀ᵐ p ∂concatCouplingMeasure hab hbc η₁ η₂,
      p.1 ∈ trajectorySolutions a b hab (restrictDynamics (le_refl a) hbc Fc)
        (fun t ↦ θ ⟨t.1, t.2.1, t.2.2.trans hbc⟩) (p.1 ⟨a, Set.left_mem_Icc.mpr hab⟩) :=
    ae_of_ae_map measurable_fst.aemeasurable (by rwa [concatCouplingMeasure_map_fst hab hbc η₁ η₂])
  have hae₂ : ∀ᵐ p ∂concatCouplingMeasure hab hbc η₁ η₂,
      p.2 ∈ trajectorySolutions b c hbc (restrictDynamics hab (le_refl c) Fc)
        (fun t ↦ θ ⟨t.1, hab.trans t.2.1, t.2.2⟩) (p.2 ⟨b, Set.left_mem_Icc.mpr hbc⟩) :=
    ae_of_ae_map measurable_snd.aemeasurable
      (by rwa [concatCouplingMeasure_map_snd hab hbc η₁ η₂ hμ])
  filter_upwards [hae₁, hae₂, ae_eval_eq_of_concatCouplingMeasure hab hbc η₁ η₂ hμ]
    with p hp₁ hp₂ hpeq
  have hmem := concatCurve_mem_trajectorySolutions (θ := θ) hab hbc hp₁ hp₂ hpeq
  rwa [concatCurve_apply_of_le hab hbc p.1 p.2 ⟨a, Set.left_mem_Icc.mpr hac⟩ hab]

end LiftedSolutions

end Papers.arxiv_2503_09168

end
