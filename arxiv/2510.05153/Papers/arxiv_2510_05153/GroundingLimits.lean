module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Liu, "An Algorithmic
   Information-Theoretic Perspective on the Symbol Grounding Problem", arXiv:2510.05153 (v1),
   https://arxiv.org/abs/2510.05153. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.Incompleteness
public import Papers.arxiv_2510_05153.GroundingFramework

import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# Non-Inferability of Grounding, Chaitin's Judgment Limit, and Uncomputability of Optimal Grounding

This module formalizes Section 4 (*The Non-Inferable Nature of the Grounding Act*), Section 5
(*The Incompleteness of Algorithmic Judgment*), Section 6 (*The Uncomputability of Optimal
Grounding*), and the five-stage hierarchy of Section 7 (*Conclusion*) of Zhangchi Liu, *An
Algorithmic Information-Theoretic Perspective on the Symbol Grounding Problem*
(`arXiv:2510.05153v1`):

- **Section 4 (Definition 4.1 and Theorem 4.2)**:
  - Deterministic total and partial inference processes (`IsInferenceProcess`,
    `IsPartialInferenceProcess`) vs. systemic grounding acts (`IsPlainGroundingAct`,
    `IsPrefixGroundingAct`).
  - **The Non-Inferability of the Grounding Act (Theorem 4.2)**: conservation of algorithmic
    information under total inference (`information_conservation_of_inference`), partial inference
    (`information_conservation_of_partial_inference`), and two-input computations
    (`information_conservation_of_computation`), negligible mutual information with adversarial
    worlds (`negligible_mutual_info_for_adversarial_world`), positive external information and
    input requirements (`external_information_required_for_grounding_act`,
    `external_information_required_for_prefix_grounding_act`,
    `external_input_required_for_plain_grounding_act`,
    `external_input_required_for_prefix_grounding_act`), and non-inferability of grounding acts
    under both total and partial inference (`non_inferability_of_plain_grounding_act`,
    `non_inferability_of_prefix_grounding_act`, `non_inferability_of_plain_grounding_act_partrec`,
    `non_inferability_of_prefix_grounding_act_partrec`).
- **Section 5 (Definition 5.1 and Theorem 5.2)**:
  - Algorithmic judgment systems both as Kleene verifier codes (`plainJudgmentComplexity`,
    `prefixJudgmentComplexity`, `JudgmentProvesLowerBound`, `IsPlainSoundJudgmentSystem`,
    `IsPrefixSoundJudgmentSystem`, `exists_soundJudgmentSystem_proving_threshold`) and as proof
    enumerators (`EnumeratesLowerBound`, `IsPlainSoundEnumerator`, `IsPrefixSoundEnumerator`,
    `exists_soundEnumerator_proving_threshold`), plus c.e. formal-system corollaries.
  - **Limitation of Algorithmic Judgment (Theorem 5.2, Chaitin)**: quantitative Chaitin horizons
    for verifiers and enumerators (`quantitative_chaitin_horizon_plain`,
    `quantitative_chaitin_horizon_prefix`, `quantitative_chaitin_horizon_plain_enum`,
    `quantitative_chaitin_horizon_prefix_enum`), existential limits and unprovably complex worlds
    (`limitation_of_algorithmic_judgment_plain`, `limitation_of_algorithmic_judgment_prefix`,
    `exists_unprovable_complex_world_plain`, `exists_unprovable_complex_world_prefix`,
    `limitation_of_re_judgment_system_plain`, `limitation_of_re_judgment_system_prefix`).
- **Section 6 (Definition 6.1, Theorem 6.2, and Remark 6.3)**:
  - Optimal grounding descriptions (`IsOptimalPlainGrounding`, `IsOptimalPrefixGrounding`) and
    total/partial optimal grounding procedures (`PerformsOptimalPlainGrounding`,
    `PerformsOptimalPrefixGrounding`, `PerformsOptimalPlainGroundingPart`,
    `PerformsOptimalPrefixGroundingPart`).
  - **Uncomputability of Optimal Grounding (Theorem 6.2)**: reductions and impossibility for both
    total computable and partial recursive algorithms (`uncomputability_of_optimal_plain_grounding`,
    `uncomputability_of_optimal_prefix_grounding`, `not_exists_computable_optimal_plain_grounding`,
    `not_exists_computable_optimal_prefix_grounding`, `not_exists_partrec_optimal_plain_grounding`,
    `not_exists_partrec_optimal_prefix_grounding`).
  - **Existence vs. Computability (Remark 6.3)**: trivial printer programs
    (`exists_printer_univPlainMachine`, `exists_printer_univPrefixMachine`), well-ordering least
    positive length (`isLeast_plainComplexity`, `isLeast_prefixComplexity`), existence of minimal
    descriptions (`isOptimalPlainGrounding_minPlainProg`, `isOptimalPrefixGrounding_minPrefixProg`),
    non-c.e. and uncomputable verification of optimality (`not_rePred_isOptimalPlainGrounding`,
    `not_computablePred_isOptimalPlainGrounding`, `not_rePred_isOptimalPrefixGrounding`,
    `not_computablePred_isOptimalPrefixGrounding`), and synthesis
    (`existence_vs_computability_of_optimal_grounding`).
- **Section 7 (Conclusion)**:
  - Assembly of the complete five-stage hierarchy (`five_stage_symbol_grounding_hierarchy`).

## Main declarations

- `Papers.arxiv_2510_05153.IsInferenceProcess`,
  `Papers.arxiv_2510_05153.IsPartialInferenceProcess`,
  `Papers.arxiv_2510_05153.IsPlainGroundingAct`,
  `Papers.arxiv_2510_05153.IsPrefixGroundingAct`,
  `Papers.arxiv_2510_05153.information_conservation_of_inference`,
  `Papers.arxiv_2510_05153.information_conservation_of_partial_inference`,
  `Papers.arxiv_2510_05153.information_conservation_of_computation`,
  `Papers.arxiv_2510_05153.external_information_required_for_grounding_act`,
  `Papers.arxiv_2510_05153.external_information_required_for_prefix_grounding_act`,
  `Papers.arxiv_2510_05153.external_input_required_for_plain_grounding_act`,
  `Papers.arxiv_2510_05153.external_input_required_for_prefix_grounding_act`,
  `Papers.arxiv_2510_05153.non_inferability_of_plain_grounding_act`,
  `Papers.arxiv_2510_05153.non_inferability_of_prefix_grounding_act`,
  `Papers.arxiv_2510_05153.non_inferability_of_plain_grounding_act_partrec`,
  `Papers.arxiv_2510_05153.non_inferability_of_prefix_grounding_act_partrec`: Definition 4.1 and
  Theorem 4.2 (*The Non-Inferability of the Grounding Act (AIT)*).
- `Papers.arxiv_2510_05153.plainJudgmentComplexity`,
  `Papers.arxiv_2510_05153.prefixJudgmentComplexity`,
  `Papers.arxiv_2510_05153.JudgmentProvesLowerBound`,
  `Papers.arxiv_2510_05153.IsPlainSoundJudgmentSystem`,
  `Papers.arxiv_2510_05153.IsPrefixSoundJudgmentSystem`,
  `Papers.arxiv_2510_05153.EnumeratesLowerBound`,
  `Papers.arxiv_2510_05153.IsPlainSoundEnumerator`,
  `Papers.arxiv_2510_05153.IsPrefixSoundEnumerator`,
  `Papers.arxiv_2510_05153.quantitative_chaitin_horizon_plain`,
  `Papers.arxiv_2510_05153.quantitative_chaitin_horizon_prefix`,
  `Papers.arxiv_2510_05153.quantitative_chaitin_horizon_plain_enum`,
  `Papers.arxiv_2510_05153.quantitative_chaitin_horizon_prefix_enum`,
  `Papers.arxiv_2510_05153.limitation_of_re_judgment_system_plain`,
  `Papers.arxiv_2510_05153.limitation_of_re_judgment_system_prefix`: Definition 5.1 and
  Theorem 5.2 (*Limitation of Algorithmic Judgment (Chaitin)*).
- `Papers.arxiv_2510_05153.IsOptimalPlainGrounding`,
  `Papers.arxiv_2510_05153.IsOptimalPrefixGrounding`,
  `Papers.arxiv_2510_05153.PerformsOptimalPlainGrounding`,
  `Papers.arxiv_2510_05153.PerformsOptimalPrefixGrounding`,
  `Papers.arxiv_2510_05153.PerformsOptimalPlainGroundingPart`,
  `Papers.arxiv_2510_05153.PerformsOptimalPrefixGroundingPart`,
  `Papers.arxiv_2510_05153.uncomputability_of_optimal_plain_grounding`,
  `Papers.arxiv_2510_05153.uncomputability_of_optimal_prefix_grounding`,
  `Papers.arxiv_2510_05153.not_exists_partrec_optimal_plain_grounding`,
  `Papers.arxiv_2510_05153.not_exists_partrec_optimal_prefix_grounding`,
  `Papers.arxiv_2510_05153.not_rePred_isOptimalPlainGrounding`,
  `Papers.arxiv_2510_05153.not_rePred_isOptimalPrefixGrounding`,
  `Papers.arxiv_2510_05153.existence_vs_computability_of_optimal_grounding`: Definition 6.1,
  Theorem 6.2 (*Uncomputability of Optimal Grounding*), and Remark 6.3 (*Existence vs.
  Computability*).
- `Papers.arxiv_2510_05153.five_stage_symbol_grounding_hierarchy`: Section 7 (*Conclusion*).

## Source correspondence

Corresponds to
`arXiv:2510.05153`
`An_Algorithmic_Information-Theoretic_Perspective_on_the_Symbol_Grounding_Problem.tex`
(`arXiv:2510.05153v1`, Sections 4–7):
- Section 4, Definition 4.1 (`Inference vs. Grounding Act`, lines 119–125): `IsInferenceProcess`,
  `isInferenceProcess_def`, `isInferenceProcess_iff`, `IsPartialInferenceProcess`,
  `isPartialInferenceProcess_def`, `isPartialInferenceProcess_iff`, `IsPlainGroundingAct`,
  `isPlainGroundingAct_def`, `isPlainGroundingAct_iff`, `IsPrefixGroundingAct`,
  `isPrefixGroundingAct_def`, `isPrefixGroundingAct_iff`.
- Section 4, Theorem 4.2 (`The Non-Inferability of the Grounding Act (AIT)`, lines 127–138):
  `information_conservation_of_inference`, `information_conservation_of_partial_inference`,
  `information_conservation_of_computation`, `negligible_mutual_info_for_adversarial_world`,
  `external_information_required_for_grounding_act`,
  `external_information_required_for_prefix_grounding_act`,
  `external_input_required_for_plain_grounding_act`,
  `external_input_required_for_prefix_grounding_act`,
  `non_inferability_of_plain_grounding_act`, `non_inferability_of_prefix_grounding_act`,
  `non_inferability_of_plain_grounding_act_partrec`,
  `non_inferability_of_prefix_grounding_act_partrec`.
- Section 5, Definition 5.1 (`Algorithmic Judgment System`, lines 144–146):
  `plainJudgmentComplexity`, `prefixJudgmentComplexity`, `JudgmentProvesLowerBound`,
  `IsPlainSoundJudgmentSystem`, `IsPrefixSoundJudgmentSystem`,
  `exists_soundJudgmentSystem_proving_threshold`, `EnumeratesLowerBound`,
  `IsPlainSoundEnumerator`, `IsPrefixSoundEnumerator`, `exists_soundEnumerator_proving_threshold`.
- Section 5, Theorem 5.2 (`Limitation of Algorithmic Judgment (Chaitin)`, lines 148–159):
  `quantitative_chaitin_horizon_plain`, `quantitative_chaitin_horizon_prefix`,
  `quantitative_chaitin_horizon_plain_enum`, `quantitative_chaitin_horizon_prefix_enum`,
  `limitation_of_algorithmic_judgment_plain`, `limitation_of_algorithmic_judgment_prefix`,
  `exists_unprovable_complex_world_plain`, `exists_unprovable_complex_world_prefix`,
  `limitation_of_re_judgment_system_plain`, `limitation_of_re_judgment_system_prefix`.
- Section 6, Definition 6.1 (`Optimal Grounding Act`, lines 165–167): `IsOptimalPlainGrounding`,
  `isOptimalPlainGrounding_iff`, `IsOptimalPrefixGrounding`, `isOptimalPrefixGrounding_iff`,
  `PerformsOptimalPlainGrounding`, `PerformsOptimalPrefixGrounding`,
  `PerformsOptimalPlainGroundingPart`, `PerformsOptimalPrefixGroundingPart`.
- Section 6, Theorem 6.2 (`Uncomputability of Optimal Grounding`, lines 171–182):
  `computable_plainComplexity_of_performsOptimalPlainGrounding`,
  `computable_prefixComplexity_of_performsOptimalPrefixGrounding`,
  `uncomputability_of_optimal_plain_grounding`, `not_exists_computable_optimal_plain_grounding`,
  `uncomputability_of_optimal_prefix_grounding`, `not_exists_computable_optimal_prefix_grounding`,
  `partrec_plainComplexity_of_performsOptimalPlainGroundingPart`,
  `partrec_prefixComplexity_of_performsOptimalPrefixGroundingPart`,
  `not_exists_partrec_optimal_plain_grounding`,
  `not_exists_partrec_optimal_prefix_grounding`.
- Section 6, Remark 6.3 (`Existence vs. Computability`, lines 184–188):
  `exists_printer_univPlainMachine`, `exists_printer_univPrefixMachine`,
  `isLeast_plainComplexity`, `isLeast_prefixComplexity`, `isOptimalPlainGrounding_minPlainProg`,
  `exists_isOptimalPlainGrounding`, `isOptimalPrefixGrounding_minPrefixProg`,
  `exists_isOptimalPrefixGrounding`, `not_rePred_isOptimalPlainGrounding`,
  `not_computablePred_isOptimalPlainGrounding`, `not_rePred_isOptimalPrefixGrounding`,
  `not_computablePred_isOptimalPrefixGrounding`, `existence_vs_computability_of_optimal_grounding`.
- Section 7 (`Conclusion`, lines 190–204): `five_stage_symbol_grounding_hierarchy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_05153

open Encodable Denumerable Computable Computability InformationTheory

section NonInferabilityOfGroundingAct

/-- An inference process `f : List Bool → List Bool` is a total deterministic computable
transformation performed by a symbolic system using its existing code. -/
@[expose]
def IsInferenceProcess (f : List Bool → List Bool) : Prop :=
  Computable f

/-- Definitional characterization of `IsInferenceProcess`. -/
lemma isInferenceProcess_def (f : List Bool → List Bool) :
    IsInferenceProcess f = Computable f := rfl

/-- Logical characterization of `IsInferenceProcess`. -/
@[simp, grind =]
lemma isInferenceProcess_iff {f : List Bool → List Bool} :
    IsInferenceProcess f ↔ Computable f := Iff.rfl

/-- The identity transformation on symbolic systems is a deterministic inference process. -/
theorem isInferenceProcess_id : IsInferenceProcess id :=
  Computable.id

/-- A partial inference process `f : List Bool →. List Bool` is a partial recursive computation
performed by a symbolic system using its existing code. -/
@[expose]
def IsPartialInferenceProcess (f : List Bool →. List Bool) : Prop :=
  Partrec f

/-- Definitional characterization of `IsPartialInferenceProcess`. -/
lemma isPartialInferenceProcess_def (f : List Bool →. List Bool) :
    IsPartialInferenceProcess f = Partrec f := rfl

/-- Logical characterization of `IsPartialInferenceProcess`. -/
@[simp, grind =]
lemma isPartialInferenceProcess_iff {f : List Bool →. List Bool} :
    IsPartialInferenceProcess f ↔ Partrec f := Iff.rfl

/-- Every total deterministic inference process is in particular a partial inference process. -/
lemma IsInferenceProcess.isPartialInferenceProcess {f : List Bool → List Bool}
    (hf : IsInferenceProcess f) : IsPartialInferenceProcess (fun S ↦ Part.some (f S)) :=
  (isInferenceProcess_iff.mp hf).partrec

/-- A plain grounding act from system `S_g` to system `S_g'` for a new world `g'` at compression
threshold `c : ℕ` is a systemic code modification from `S_g` (which fails to ground `g'` at
threshold `c`) to a new program `S_g'` that grounds `g'` at threshold `c`. -/
@[expose]
def IsPlainGroundingAct (S_g S_g' : List Bool) (c : ℕ) (g' : List Bool) : Prop :=
  ¬ PlainGrounds S_g c g' ∧ PlainGrounds S_g' c g'

/-- Definitional characterization of `IsPlainGroundingAct`. -/
lemma isPlainGroundingAct_def (S_g S_g' : List Bool) (c : ℕ) (g' : List Bool) :
    IsPlainGroundingAct S_g S_g' c g' = (¬ PlainGrounds S_g c g' ∧ PlainGrounds S_g' c g') := rfl

/-- Logical characterization of `IsPlainGroundingAct`. -/
@[simp, grind =]
lemma isPlainGroundingAct_iff {S_g S_g' : List Bool} {c : ℕ} {g' : List Bool} :
    IsPlainGroundingAct S_g S_g' c g' ↔
      ¬ (plainComplexityCond g' S_g + c < g'.length) ∧
        plainComplexityCond g' S_g' + c < g'.length := by
  rw [isPlainGroundingAct_def, plainGrounds_iff, plainGrounds_iff]

/-- A prefix-free grounding act from system `S_g` to system `S_g'` for a new world `g'` at
compression threshold `c : ℕ` is a systemic code modification from `S_g` (which fails to ground
`g'` at threshold `c`) to a new program `S_g'` that grounds `g'` at threshold `c` in prefix-free
Kolmogorov complexity. -/
@[expose]
def IsPrefixGroundingAct (S_g S_g' : List Bool) (c : ℕ) (g' : List Bool) : Prop :=
  ¬ PrefixGrounds S_g c g' ∧ PrefixGrounds S_g' c g'

/-- Definitional characterization of `IsPrefixGroundingAct`. -/
lemma isPrefixGroundingAct_def (S_g S_g' : List Bool) (c : ℕ) (g' : List Bool) :
    IsPrefixGroundingAct S_g S_g' c g' =
      (¬ PrefixGrounds S_g c g' ∧ PrefixGrounds S_g' c g') := rfl

/-- Logical characterization of `IsPrefixGroundingAct`. -/
@[simp, grind =]
lemma isPrefixGroundingAct_iff {S_g S_g' : List Bool} {c : ℕ} {g' : List Bool} :
    IsPrefixGroundingAct S_g S_g' c g' ↔
      ¬ (prefixComplexityCond g' S_g + c < g'.length) ∧
        prefixComplexityCond g' S_g' + c < g'.length := by
  rw [isPrefixGroundingAct_def, prefixGrounds_iff, prefixGrounds_iff]

/-- Conservation of algorithmic information under deterministic total inference: for any
`IsInferenceProcess f`, there exists a constant `c_f : ℕ` such that for every system `S` and
world `g'`:
1. `plainComplexity (f S) ≤ plainComplexity S + c_f` and
   `prefixComplexity (f S) ≤ prefixComplexity S + c_f`.
2. `plainComplexityCond g' S ≤ plainComplexityCond g' (f S) + c_f` and
   `prefixComplexityCond g' S ≤ prefixComplexityCond g' (f S) + c_f`. -/
theorem information_conservation_of_inference
    {f : List Bool → List Bool} (hf : IsInferenceProcess f) :
    ∃ c_f : ℕ, ∀ S g' : List Bool,
      plainComplexity (f S) ≤ plainComplexity S + c_f ∧
      prefixComplexity (f S) ≤ prefixComplexity S + c_f ∧
      plainComplexityCond g' S ≤ plainComplexityCond g' (f S) + c_f ∧
      prefixComplexityCond g' S ≤ prefixComplexityCond g' (f S) + c_f := by
  rw [isInferenceProcess_iff] at hf
  obtain ⟨c₁, hc₁⟩ := exists_complexity_map_le hf
  obtain ⟨c₂, hc₂⟩ := plainComplexityCond_le_map_cond hf
  obtain ⟨c₃, hc₃⟩ := prefixComplexityCond_le_map_cond hf
  refine ⟨max c₁ (max c₂ c₃), fun S g' ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := (hc₁ S []).2.1
    have hm : c₁ ≤ max c₁ (max c₂ c₃) := le_max_left _ _
    omega
  · have h := (hc₁ S []).2.2.2
    have hm : c₁ ≤ max c₁ (max c₂ c₃) := le_max_left _ _
    omega
  · have h := hc₂ g' S
    have hm : c₂ ≤ max c₁ (max c₂ c₃) := (le_max_left c₂ c₃).trans (le_max_right _ _)
    omega
  · have h := hc₃ g' S
    have hm : c₃ ≤ max c₁ (max c₂ c₃) := (le_max_right c₂ c₃).trans (le_max_right _ _)
    omega

/-- Conservation of algorithmic information under partial recursive inference: for any
`IsPartialInferenceProcess f`, there exists a constant `c_f : ℕ` such that whenever `S_out ∈ f S`,
for every world `g'`:
1. `plainComplexity S_out ≤ plainComplexity S + c_f` and
   `prefixComplexity S_out ≤ prefixComplexity S + c_f`.
2. `plainComplexityCond g' S ≤ plainComplexityCond g' S_out + c_f` and
   `prefixComplexityCond g' S ≤ prefixComplexityCond g' S_out + c_f`. -/
theorem information_conservation_of_partial_inference
    {f : List Bool →. List Bool} (hf : IsPartialInferenceProcess f) :
    ∃ c_f : ℕ, ∀ S S_out g' : List Bool, S_out ∈ f S →
      plainComplexity S_out ≤ plainComplexity S + c_f ∧
      prefixComplexity S_out ≤ prefixComplexity S + c_f ∧
      plainComplexityCond g' S ≤ plainComplexityCond g' S_out + c_f ∧
      prefixComplexityCond g' S ≤ prefixComplexityCond g' S_out + c_f := by
  rw [isPartialInferenceProcess_iff] at hf
  obtain ⟨c₁, hc₁⟩ := plainComplexityCond_partrec_map_le hf
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_partrec_map_le hf
  obtain ⟨c₃, hc₃⟩ := plainComplexityCond_le_partrec_cond hf
  obtain ⟨c₄, hc₄⟩ := prefixComplexityCond_le_partrec_cond hf
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun S S_out g' hmem ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := hc₁ S S_out [] hmem
    rw [← plainComplexity_def, ← plainComplexity_def] at h
    omega
  · have h := hc₂ S S_out [] hmem
    rw [← prefixComplexity_def, ← prefixComplexity_def] at h
    omega
  · have h := hc₃ g' S S_out hmem
    omega
  · have h := hc₄ g' S S_out hmem
    omega

/-- Conservation of algorithmic information for a two-input computation `M : List Bool → List Bool
→. List Bool` taking a system `S_g` and an external input `u`: there exists `c_M : ℕ` such that
whenever `S_out ∈ M S_g u`:
1. `prefixComplexity S_out ≤ prefixComplexity S_g + prefixComplexity u + c_M` and
   `plainComplexity S_out ≤ 2 * plainComplexity S_g + plainComplexity u + c_M`.
2. Relative to the existing system `S_g`, `prefixComplexityCond S_out S_g ≤
   prefixComplexityCond u S_g + c_M` and `plainComplexityCond S_out S_g ≤
   plainComplexityCond u S_g + c_M`. -/
theorem information_conservation_of_computation
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ S_g u S_out : List Bool, S_out ∈ M S_g u →
      prefixComplexity S_out ≤ prefixComplexity S_g + prefixComplexity u + c_M ∧
      plainComplexity S_out ≤ 2 * plainComplexity S_g + plainComplexity u + c_M ∧
      prefixComplexityCond S_out S_g ≤ prefixComplexityCond u S_g + c_M ∧
      plainComplexityCond S_out S_g ≤ plainComplexityCond u S_g + c_M := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_partrec₂_le hM
  obtain ⟨c₂, hc₂⟩ := plainComplexity_partrec₂_le hM
  obtain ⟨c₃, hc₃⟩ := prefixComplexityCond_partrec₂_le hM
  obtain ⟨c₄, hc₄⟩ := plainComplexityCond_partrec₂_le hM
  obtain ⟨c₅, hc₅⟩ := exists_self_prefixComplexityCond_le
  obtain ⟨c₆, hc₆⟩ := exists_self_plainComplexityCond_le
  refine ⟨max (max c₁ c₂) (max (c₅ + c₃) (2 * c₆ + c₄)), fun S_g u S_out hmem ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := hc₁ S_g u S_out hmem
    omega
  · have h := hc₂ S_g u S_out hmem
    omega
  · have h := hc₃ S_g u S_out S_g hmem
    have hs := hc₅ S_g
    omega
  · have h := hc₄ S_g u S_out S_g hmem
    have hs := hc₆ S_g
    omega

/-- Negligible algorithmic mutual information between any fixed system `S_g` and an adversarial
world `g'`: there exist universal constants `c₀ c₁ : ℕ` such that for every system `S_g` and
length `n : ℕ`, there exist worlds `g'_plain` and `g'_prefix` of length `n` that `S_g` fails to
ground at every threshold `c` while sharing at most constant plain mutual information
(`plainMutualInfo S_g g'_plain ≤ c₀`) and at most logarithmic prefix-free mutual information
(`prefixMutualInfo S_g g'_prefix ≤ 2 * Nat.log2 n + c₁`). -/
theorem negligible_mutual_info_for_adversarial_world :
    ∃ c₀ c₁ : ℕ, ∀ (S_g : List Bool) (n : ℕ),
      ∃ g'_plain g'_prefix : List Bool,
        g'_plain.length = n ∧
        g'_prefix.length = n ∧
        n ≤ plainComplexityCond g'_plain S_g ∧
        (∀ c : ℕ, ¬ PlainGrounds S_g c g'_plain) ∧
        plainMutualInfo S_g g'_plain ≤ (c₀ : ℤ) ∧
        n ≤ prefixComplexityCond g'_prefix S_g ∧
        (∀ c : ℕ, ¬ PrefixGrounds S_g c g'_prefix) ∧
        prefixMutualInfo S_g g'_prefix ≤ 2 * (Nat.log2 n : ℤ) + (c₁ : ℤ) := by
  obtain ⟨c₀, hc₀⟩ := plainComplexity_le_length
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₀, c₁, fun S_g n ↦ ?_⟩
  obtain ⟨gp, hplen, hpcond, hpnot⟩ := limitation_of_static_grounding_plain S_g n
  obtain ⟨gq, hqlen, hqcond, hqnot⟩ := limitation_of_static_grounding_prefix S_g n
  refine ⟨gp, gq, hplen, hqlen, hpcond, hpnot, ?_, hqcond, hqnot, ?_⟩
  · rw [plainMutualInfo_def]
    have hup := hc₀ gp
    rw [hplen] at hup
    omega
  · rw [prefixMutualInfo_def]
    have hup := hc₁ gq
    rw [hqlen] at hup
    omega

/-- External information required by any grounding act on an `S_g`-incompressible world in plain
Kolmogorov complexity: there exists `c₀ : ℕ` such that whenever `g'.length ≤ plainComplexityCond g'
S_g` and `PlainGrounds S_g' c g'`, we have `c < 2 * plainComplexityCond S_g' S_g + c₀`. -/
theorem external_information_required_for_grounding_act :
    ∃ c₀ : ℕ, ∀ (S_g S_g' g' : List Bool) (c : ℕ),
      g'.length ≤ plainComplexityCond g' S_g →
      PlainGrounds S_g' c g' →
      c < 2 * plainComplexityCond S_g' S_g + c₀ := by
  obtain ⟨c₀, hc₀⟩ := Computability.plainComplexityCond_le_two_mul_add_cond
  refine ⟨c₀, fun S_g S_g' g' c hincomp hgr ↦ ?_⟩
  rw [plainGrounds_iff] at hgr
  have hchain := hc₀ S_g S_g' g'
  omega

/-- External information required by any grounding act on an `S_g`-incompressible world
in prefix-free Kolmogorov complexity: there exists `c₀ : ℕ` such that whenever
`g'.length ≤ prefixComplexityCond g' S_g` and `PrefixGrounds S_g' c g'`, we have
`c < prefixComplexityCond S_g' S_g + c₀`. -/
theorem external_information_required_for_prefix_grounding_act :
    ∃ c₀ : ℕ, ∀ (S_g S_g' g' : List Bool) (c : ℕ),
      g'.length ≤ prefixComplexityCond g' S_g →
      PrefixGrounds S_g' c g' →
      c < prefixComplexityCond S_g' S_g + c₀ := by
  obtain ⟨c₀, hc₀⟩ := Computability.exists_prefixComplexityCond_trans
  refine ⟨c₀, fun S_g S_g' g' c hincomp hgr ↦ ?_⟩
  rw [prefixGrounds_iff] at hgr
  have hchain := hc₀ g' S_g' S_g
  omega

/-- External input information required for any computational grounding update in prefix-free
Kolmogorov complexity: for any two-input partial computable update mechanism
`M : List Bool → List Bool →. List Bool`, there exists a constant `c_M : ℕ` such that whenever
`S_g' ∈ M S_g u` grounds an `S_g`-incompressible world `g'` at threshold `c`, the external input `u`
must carry strictly more than `c - c_M` bits relative to `S_g` (`c < prefixComplexityCond u S_g +
c_M`). -/
theorem external_input_required_for_prefix_grounding_act
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ (S_g u S_g' g' : List Bool) (c : ℕ),
      g'.length ≤ prefixComplexityCond g' S_g →
      S_g' ∈ M S_g u →
      PrefixGrounds S_g' c g' →
      c < prefixComplexityCond u S_g + c_M := by
  obtain ⟨c₀, hc₀⟩ := external_information_required_for_prefix_grounding_act
  obtain ⟨c₁, hc₁⟩ := information_conservation_of_computation hM
  refine ⟨c₀ + c₁, fun S_g u S_g' g' c hincomp hmem hgr ↦ ?_⟩
  have hinfo := hc₀ S_g S_g' g' c hincomp hgr
  have hcons := (hc₁ S_g u S_g' hmem).2.2.1
  omega

/-- External input information required for any computational grounding update in plain Kolmogorov
complexity: for any two-input partial computable update mechanism
`M : List Bool → List Bool →. List Bool`, there exists a constant `c_M : ℕ` such that whenever
`S_g' ∈ M S_g u` grounds an `S_g`-incompressible world `g'` at threshold `c`, the external input `u`
must satisfy `c < 2 * plainComplexityCond u S_g + c_M`. -/
theorem external_input_required_for_plain_grounding_act
    {M : List Bool → List Bool →. List Bool} (hM : Partrec₂ M) :
    ∃ c_M : ℕ, ∀ (S_g u S_g' g' : List Bool) (c : ℕ),
      g'.length ≤ plainComplexityCond g' S_g →
      S_g' ∈ M S_g u →
      PlainGrounds S_g' c g' →
      c < 2 * plainComplexityCond u S_g + c_M := by
  obtain ⟨c₀, hc₀⟩ := external_information_required_for_grounding_act
  obtain ⟨c₁, hc₁⟩ := information_conservation_of_computation hM
  refine ⟨c₀ + 2 * c₁, fun S_g u S_g' g' c hincomp hmem hgr ↦ ?_⟩
  have hinfo := hc₀ S_g S_g' g' c hincomp hgr
  have hcons := (hc₁ S_g u S_g' hmem).2.2.2
  omega

/-- Non-Inferability of the Grounding Act in plain Kolmogorov complexity for total deterministic
inference `f : List Bool → List Bool`: there exist constants `c_f c₀ : ℕ` such that for any system
`S_g`, threshold `c ≥ c_f`, and length `n > c₀ + c`, some adversarial world `g'` of length `n`
cannot be grounded by `f S_g` at threshold `c`, whereas `S_g' := g'` performs the grounding act. -/
theorem non_inferability_of_plain_grounding_act
    {f : List Bool → List Bool} (hf : IsInferenceProcess f) :
    ∃ c_f c₀ : ℕ, ∀ (S_g : List Bool) (c n : ℕ),
      c_f ≤ c → c₀ + c < n →
      ∃ g' : List Bool,
        g'.length = n ∧
        n ≤ plainComplexityCond g' S_g ∧
        ¬ PlainGrounds (f S_g) c g' ∧
        ¬ IsPlainGroundingAct S_g (f S_g) c g' ∧
        IsPlainGroundingAct S_g g' c g' := by
  obtain ⟨c_f, hcons⟩ := information_conservation_of_inference hf
  obtain ⟨c₀, hc₀⟩ := exists_isStaticallyGrounded
  refine ⟨c_f, c₀, fun S_g c n hcf hlen ↦ ?_⟩
  obtain ⟨g', hglen, hgincomp, hgnot⟩ := limitation_of_static_grounding_plain S_g n
  have hcond_f : plainComplexityCond g' S_g ≤ plainComplexityCond g' (f S_g) + c_f :=
    (hcons S_g g').2.2.1
  have hnot_f : ¬ PlainGrounds (f S_g) c g' := by
    rw [plainGrounds_iff]
    omega
  have hgr_self : PlainGrounds g' c g' := hc₀ c g' (by omega)
  exact ⟨g', hglen, hgincomp, hnot_f, fun hact ↦ hnot_f hact.2, ⟨hgnot c, hgr_self⟩⟩

/-- Non-Inferability of the Grounding Act in prefix-free Kolmogorov complexity for total
deterministic inference `f : List Bool → List Bool`: there exist constants `c_f c₀ : ℕ` such that
for any system `S_g`, threshold `c ≥ c_f`, and length `n > c₀ + c`, some adversarial world `g'` of
length `n` cannot be grounded by `f S_g` at threshold `c`, whereas `S_g' := g'` performs the
grounding act. -/
theorem non_inferability_of_prefix_grounding_act
    {f : List Bool → List Bool} (hf : IsInferenceProcess f) :
    ∃ c_f c₀ : ℕ, ∀ (S_g : List Bool) (c n : ℕ),
      c_f ≤ c → c₀ + c < n →
      ∃ g' : List Bool,
        g'.length = n ∧
        n ≤ prefixComplexityCond g' S_g ∧
        ¬ PrefixGrounds (f S_g) c g' ∧
        ¬ IsPrefixGroundingAct S_g (f S_g) c g' ∧
        IsPrefixGroundingAct S_g g' c g' := by
  obtain ⟨c_f, hcons⟩ := information_conservation_of_inference hf
  obtain ⟨c₀, hc₀⟩ := exists_isPrefixStaticallyGrounded
  refine ⟨c_f, c₀, fun S_g c n hcf hlen ↦ ?_⟩
  obtain ⟨g', hglen, hgincomp, hgnot⟩ := limitation_of_static_grounding_prefix S_g n
  have hcond_f : prefixComplexityCond g' S_g ≤ prefixComplexityCond g' (f S_g) + c_f :=
    (hcons S_g g').2.2.2
  have hnot_f : ¬ PrefixGrounds (f S_g) c g' := by
    rw [prefixGrounds_iff]
    omega
  have hgr_self : PrefixGrounds g' c g' := hc₀ c g' (by omega)
  exact ⟨g', hglen, hgincomp, hnot_f, fun hact ↦ hnot_f hact.2, ⟨hgnot c, hgr_self⟩⟩

/-- Non-Inferability of the Grounding Act in plain Kolmogorov complexity for general partial
recursive inference `f : List Bool →. List Bool`: no halting output `S_out ∈ f S_g` can ground the
adversarial world `g'` at threshold `c ≥ c_f`, whereas `S_g' := g'` performs the grounding act. -/
theorem non_inferability_of_plain_grounding_act_partrec
    {f : List Bool →. List Bool} (hf : IsPartialInferenceProcess f) :
    ∃ c_f c₀ : ℕ, ∀ (S_g : List Bool) (c n : ℕ),
      c_f ≤ c → c₀ + c < n →
      ∃ g' : List Bool,
        g'.length = n ∧
        n ≤ plainComplexityCond g' S_g ∧
        (∀ S_out ∈ f S_g, ¬ PlainGrounds S_out c g' ∧ ¬ IsPlainGroundingAct S_g S_out c g') ∧
        IsPlainGroundingAct S_g g' c g' := by
  obtain ⟨c_f, hcons⟩ := information_conservation_of_partial_inference hf
  obtain ⟨c₀, hc₀⟩ := exists_isStaticallyGrounded
  refine ⟨c_f, c₀, fun S_g c n hcf hlen ↦ ?_⟩
  obtain ⟨g', hglen, hgincomp, hgnot⟩ := limitation_of_static_grounding_plain S_g n
  have hgr_self : PlainGrounds g' c g' := hc₀ c g' (by omega)
  refine ⟨g', hglen, hgincomp, fun S_out hmem ↦ ?_, ⟨hgnot c, hgr_self⟩⟩
  have hcond_f : plainComplexityCond g' S_g ≤ plainComplexityCond g' S_out + c_f :=
    (hcons S_g S_out g' hmem).2.2.1
  have hnot_f : ¬ PlainGrounds S_out c g' := by
    rw [plainGrounds_iff]
    omega
  exact ⟨hnot_f, fun hact ↦ hnot_f hact.2⟩

/-- Non-Inferability of the Grounding Act in prefix-free Kolmogorov complexity for general partial
recursive inference `f : List Bool →. List Bool`: no halting output `S_out ∈ f S_g` can ground the
adversarial world `g'` at threshold `c ≥ c_f`, whereas `S_g' := g'` performs the grounding act. -/
theorem non_inferability_of_prefix_grounding_act_partrec
    {f : List Bool →. List Bool} (hf : IsPartialInferenceProcess f) :
    ∃ c_f c₀ : ℕ, ∀ (S_g : List Bool) (c n : ℕ),
      c_f ≤ c → c₀ + c < n →
      ∃ g' : List Bool,
        g'.length = n ∧
        n ≤ prefixComplexityCond g' S_g ∧
        (∀ S_out ∈ f S_g, ¬ PrefixGrounds S_out c g' ∧ ¬ IsPrefixGroundingAct S_g S_out c g') ∧
        IsPrefixGroundingAct S_g g' c g' := by
  obtain ⟨c_f, hcons⟩ := information_conservation_of_partial_inference hf
  obtain ⟨c₀, hc₀⟩ := exists_isPrefixStaticallyGrounded
  refine ⟨c_f, c₀, fun S_g c n hcf hlen ↦ ?_⟩
  obtain ⟨g', hglen, hgincomp, hgnot⟩ := limitation_of_static_grounding_prefix S_g n
  have hgr_self : PrefixGrounds g' c g' := hc₀ c g' (by omega)
  refine ⟨g', hglen, hgincomp, fun S_out hmem ↦ ?_, ⟨hgnot c, hgr_self⟩⟩
  have hcond_f : prefixComplexityCond g' S_g ≤ prefixComplexityCond g' S_out + c_f :=
    (hcons S_g S_out g' hmem).2.2.2
  have hnot_f : ¬ PrefixGrounds S_out c g' := by
    rw [prefixGrounds_iff]
    omega
  exact ⟨hnot_f, fun hact ↦ hnot_f hact.2⟩

end NonInferabilityOfGroundingAct

section AlgorithmicJudgmentIncompleteness

/-- Plain Kolmogorov complexity $C(\mathcal{S}^*)$ of an algorithmic judgment system
`S_star : Nat.Partrec.Code` via its canonical binary representation `Computability.codeToString`. -/
@[expose]
noncomputable def plainJudgmentComplexity (S_star : Nat.Partrec.Code) : ℕ :=
  plainComplexity (codeToString S_star)

/-- Definitional characterization of `plainJudgmentComplexity`. -/
lemma plainJudgmentComplexity_def (S_star : Nat.Partrec.Code) :
    plainJudgmentComplexity S_star = plainComplexity (codeToString S_star) := rfl

/-- Prefix-free Kolmogorov complexity $K(\mathcal{S}^*)$ of an algorithmic judgment system
`S_star : Nat.Partrec.Code` via its canonical binary representation `Computability.codeToString`. -/
@[expose]
noncomputable def prefixJudgmentComplexity (S_star : Nat.Partrec.Code) : ℕ :=
  prefixComplexity (codeToString S_star)

/-- Definitional characterization of `prefixJudgmentComplexity`. -/
lemma prefixJudgmentComplexity_def (S_star : Nat.Partrec.Code) :
    prefixJudgmentComplexity S_star = prefixComplexity (codeToString S_star) := rfl

/-- An algorithmic judgment verifier `S_star : Nat.Partrec.Code` certifies the complexity lower
bound statement "$K(g) > L$" (or "$C(g) > L$") if `S_star` halts on `encode (g, L)`. -/
@[expose]
def JudgmentProvesLowerBound (S_star : Nat.Partrec.Code) (g : List Bool) (L : ℕ) : Prop :=
  (S_star.eval (encode (g, L))).Dom

/-- Definitional characterization of `JudgmentProvesLowerBound`. -/
lemma judgmentProvesLowerBound_def (S_star : Nat.Partrec.Code) (g : List Bool) (L : ℕ) :
    JudgmentProvesLowerBound S_star g L = (S_star.eval (encode (g, L))).Dom := rfl

/-- Logical characterization of `JudgmentProvesLowerBound`. -/
@[simp, grind =]
lemma judgmentProvesLowerBound_iff {S_star : Nat.Partrec.Code} {g : List Bool} {L : ℕ} :
    JudgmentProvesLowerBound S_star g L ↔ (S_star.eval (encode (g, L))).Dom := Iff.rfl

/-- An algorithmic judgment verifier `S_star : Nat.Partrec.Code` is sound for plain Kolmogorov
complexity lower bounds if every certified judgment satisfies `L < plainComplexity g`. -/
@[expose]
def IsPlainSoundJudgmentSystem (S_star : Nat.Partrec.Code) : Prop :=
  ∀ (g : List Bool) (L : ℕ), JudgmentProvesLowerBound S_star g L → L < plainComplexity g

/-- Definitional characterization of `IsPlainSoundJudgmentSystem`. -/
lemma isPlainSoundJudgmentSystem_def (S_star : Nat.Partrec.Code) :
    IsPlainSoundJudgmentSystem S_star =
      (∀ (g : List Bool) (L : ℕ),
        JudgmentProvesLowerBound S_star g L → L < plainComplexity g) := rfl

/-- Logical characterization of `IsPlainSoundJudgmentSystem`. -/
@[simp, grind =]
lemma isPlainSoundJudgmentSystem_iff {S_star : Nat.Partrec.Code} :
    IsPlainSoundJudgmentSystem S_star ↔
      ∀ (g : List Bool) (L : ℕ),
        JudgmentProvesLowerBound S_star g L → L < plainComplexity g := Iff.rfl

/-- An algorithmic judgment verifier `S_star : Nat.Partrec.Code` is sound for prefix-free Kolmogorov
complexity lower bounds if every certified judgment satisfies `L < prefixComplexity g`. -/
@[expose]
def IsPrefixSoundJudgmentSystem (S_star : Nat.Partrec.Code) : Prop :=
  ∀ (g : List Bool) (L : ℕ), JudgmentProvesLowerBound S_star g L → L < prefixComplexity g

/-- Definitional characterization of `IsPrefixSoundJudgmentSystem`. -/
lemma isPrefixSoundJudgmentSystem_def (S_star : Nat.Partrec.Code) :
    IsPrefixSoundJudgmentSystem S_star =
      (∀ (g : List Bool) (L : ℕ),
        JudgmentProvesLowerBound S_star g L → L < prefixComplexity g) := rfl

/-- Logical characterization of `IsPrefixSoundJudgmentSystem`. -/
@[simp, grind =]
lemma isPrefixSoundJudgmentSystem_iff {S_star : Nat.Partrec.Code} :
    IsPrefixSoundJudgmentSystem S_star ↔
      ∀ (g : List Bool) (L : ℕ),
        JudgmentProvesLowerBound S_star g L → L < prefixComplexity g := Iff.rfl

/-- Intended-domain non-vacuity of sound algorithmic judgment verifiers: for every threshold `L₀`,
some Kleene code `S_star` and world `g₀` satisfy soundness for both plain and prefix-free bounds
and certify `JudgmentProvesLowerBound S_star g₀ L₀`. -/
theorem exists_soundJudgmentSystem_proving_threshold (L₀ : ℕ) :
    ∃ (S_star : Nat.Partrec.Code) (g₀ : List Bool),
      IsPlainSoundJudgmentSystem S_star ∧
      IsPrefixSoundJudgmentSystem S_star ∧
      JudgmentProvesLowerBound S_star g₀ L₀ := by
  obtain ⟨R, g₀, hRE, hsound, hRg₀⟩ := exists_rePred_sound_plain_prefix_witness L₀
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hRE
  have hdom_iff : ∀ (g : List Bool) (L : ℕ), R (g, L) ↔ JudgmentProvesLowerBound c g L := by
    intro g L
    have h := congr_fun hc (encode (g, L))
    simp only [encodek] at h
    rw [judgmentProvesLowerBound_iff, h, Part.dom_iff_mem]
    simp
  refine ⟨c, g₀, ?_, ?_, (hdom_iff g₀ L₀).mp hRg₀⟩
  · intro g L hdom
    exact (hsound g L ((hdom_iff g L).mpr hdom)).1
  · intro g L hdom
    exact (hsound g L ((hdom_iff g L).mpr hdom)).2

/-- Quantitative Chaitin horizon for plain algorithmic judgment verifiers: there exists a universal
constant `c₀ : ℕ` such that no sound plain judgment verifier `S_star` can prove `C(g) > m` for any
world `g` and bound `m ≥ plainJudgmentComplexity S_star + c₀`. -/
theorem quantitative_chaitin_horizon_plain :
    ∃ c₀ : ℕ, ∀ S_star : Nat.Partrec.Code,
      IsPlainSoundJudgmentSystem S_star →
      ∀ (g : List Bool) (m : ℕ),
        plainJudgmentComplexity S_star + c₀ ≤ m → ¬ JudgmentProvesLowerBound S_star g m :=
  exists_plain_chaitin_bound_code_uncond

/-- Quantitative Chaitin horizon for prefix-free algorithmic judgment verifiers: there exists a
universal constant `c₀ : ℕ` such that no sound prefix-free judgment verifier `S_star` can prove
`K(g) > m` for any world `g` and bound `m ≥ prefixJudgmentComplexity S_star + c₀`. -/
theorem quantitative_chaitin_horizon_prefix :
    ∃ c₀ : ℕ, ∀ S_star : Nat.Partrec.Code,
      IsPrefixSoundJudgmentSystem S_star →
      ∀ (g : List Bool) (m : ℕ),
        prefixJudgmentComplexity S_star + c₀ ≤ m → ¬ JudgmentProvesLowerBound S_star g m :=
  exists_prefix_chaitin_bound_code_uncond

/-- Limitation of Algorithmic Judgment in plain Kolmogorov complexity: any sound plain judgment
verifier `S_star` admits a bound `L : ℕ` beyond which it cannot certify `C(g) > m` for any world
`g` and `m ≥ L`. -/
theorem limitation_of_algorithmic_judgment_plain
    {S_star : Nat.Partrec.Code} (hS : IsPlainSoundJudgmentSystem S_star) :
    ∃ L : ℕ,
      (∀ g : List Bool, ¬ JudgmentProvesLowerBound S_star g L) ∧
      ∀ (g : List Bool) (m : ℕ), L ≤ m → ¬ JudgmentProvesLowerBound S_star g m := by
  obtain ⟨c₀, hc₀⟩ := quantitative_chaitin_horizon_plain
  refine ⟨plainJudgmentComplexity S_star + c₀, ?_, fun g m hm ↦ hc₀ S_star hS g m hm⟩
  exact fun g ↦ hc₀ S_star hS g (plainJudgmentComplexity S_star + c₀) le_rfl

/-- Limitation of Algorithmic Judgment in prefix-free Kolmogorov complexity: any sound prefix-free
judgment verifier `S_star` admits a bound `L : ℕ` beyond which it cannot certify `K(g) > m` for any
world `g` and `m ≥ L`. -/
theorem limitation_of_algorithmic_judgment_prefix
    {S_star : Nat.Partrec.Code} (hS : IsPrefixSoundJudgmentSystem S_star) :
    ∃ L : ℕ,
      (∀ g : List Bool, ¬ JudgmentProvesLowerBound S_star g L) ∧
      ∀ (g : List Bool) (m : ℕ), L ≤ m → ¬ JudgmentProvesLowerBound S_star g m := by
  obtain ⟨c₀, hc₀⟩ := quantitative_chaitin_horizon_prefix
  refine ⟨prefixJudgmentComplexity S_star + c₀, ?_, fun g m hm ↦ hc₀ S_star hS g m hm⟩
  exact fun g ↦ hc₀ S_star hS g (prefixJudgmentComplexity S_star + c₀) le_rfl

/-- Existence of complex worlds beyond the horizon of any sound plain judgment verifier `S_star`:
for every `m ≥ L`, some world `g` truly satisfies `m < plainComplexity g` while `S_star` cannot
prove `JudgmentProvesLowerBound S_star g m`. -/
theorem exists_unprovable_complex_world_plain
    {S_star : Nat.Partrec.Code} (hS : IsPlainSoundJudgmentSystem S_star) :
    ∃ L : ℕ, ∀ m ≥ L,
      ∃ g : List Bool, m < plainComplexity g ∧ ¬ JudgmentProvesLowerBound S_star g m := by
  obtain ⟨L, -, hL⟩ := limitation_of_algorithmic_judgment_plain hS
  refine ⟨L, fun m hm ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_gt_plainComplexity m
  exact ⟨g, hg, hL g m hm⟩

/-- Existence of complex worlds beyond the horizon of any sound prefix-free judgment verifier
`S_star`: for every `m ≥ L`, some world `g` truly satisfies `m < prefixComplexity g` while `S_star`
cannot prove `JudgmentProvesLowerBound S_star g m`. -/
theorem exists_unprovable_complex_world_prefix
    {S_star : Nat.Partrec.Code} (hS : IsPrefixSoundJudgmentSystem S_star) :
    ∃ L : ℕ, ∀ m ≥ L,
      ∃ g : List Bool, m < prefixComplexity g ∧ ¬ JudgmentProvesLowerBound S_star g m := by
  obtain ⟨L, -, hL⟩ := limitation_of_algorithmic_judgment_prefix hS
  refine ⟨L, fun m hm ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_gt_prefixComplexity m
  exact ⟨g, hg, hL g m hm⟩

/-- Enumerator model of an algorithmic judgment system: `E : Nat.Partrec.Code` enumerates the
lower bound judgment `(g, L)` if running `E` on some proof index `n : ℕ` outputs `encode (g, L)`. -/
@[expose]
def EnumeratesLowerBound (E : Nat.Partrec.Code) (g : List Bool) (L : ℕ) : Prop :=
  ∃ n : ℕ, encode (g, L) ∈ E.eval n

/-- Definitional characterization of `EnumeratesLowerBound`. -/
lemma enumeratesLowerBound_def (E : Nat.Partrec.Code) (g : List Bool) (L : ℕ) :
    EnumeratesLowerBound E g L = (∃ n : ℕ, encode (g, L) ∈ E.eval n) := rfl

/-- Logical characterization of `EnumeratesLowerBound`. -/
@[simp, grind =]
lemma enumeratesLowerBound_iff {E : Nat.Partrec.Code} {g : List Bool} {L : ℕ} :
    EnumeratesLowerBound E g L ↔ ∃ n : ℕ, encode (g, L) ∈ E.eval n := Iff.rfl

/-- An enumerator `E : Nat.Partrec.Code` is sound for plain Kolmogorov complexity lower bounds if
every enumerated pair `(g, L)` satisfies `L < plainComplexity g`. -/
@[expose]
def IsPlainSoundEnumerator (E : Nat.Partrec.Code) : Prop :=
  ∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L → L < plainComplexity g

/-- Definitional characterization of `IsPlainSoundEnumerator`. -/
lemma isPlainSoundEnumerator_def (E : Nat.Partrec.Code) :
    IsPlainSoundEnumerator E =
      (∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L → L < plainComplexity g) := rfl

/-- Logical characterization of `IsPlainSoundEnumerator`. -/
@[simp, grind =]
lemma isPlainSoundEnumerator_iff {E : Nat.Partrec.Code} :
    IsPlainSoundEnumerator E ↔
      ∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L → L < plainComplexity g := Iff.rfl

/-- An enumerator `E : Nat.Partrec.Code` is sound for prefix-free Kolmogorov complexity lower bounds
if every enumerated pair `(g, L)` satisfies `L < prefixComplexity g`. -/
@[expose]
def IsPrefixSoundEnumerator (E : Nat.Partrec.Code) : Prop :=
  ∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L → L < prefixComplexity g

/-- Definitional characterization of `IsPrefixSoundEnumerator`. -/
lemma isPrefixSoundEnumerator_def (E : Nat.Partrec.Code) :
    IsPrefixSoundEnumerator E =
      (∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L → L < prefixComplexity g) := rfl

/-- Logical characterization of `IsPrefixSoundEnumerator`. -/
@[simp, grind =]
lemma isPrefixSoundEnumerator_iff {E : Nat.Partrec.Code} :
    IsPrefixSoundEnumerator E ↔
      ∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L → L < prefixComplexity g := Iff.rfl

/-- Intended-domain non-vacuity of sound judgment enumerators: for every threshold `L₀`, there
exists a Kleene enumerator `E` and world `g₀` that is simultaneously plain-sound and prefix-sound
and enumerates `(g₀, L₀)`. -/
theorem exists_soundEnumerator_proving_threshold (L₀ : ℕ) :
    ∃ (E : Nat.Partrec.Code) (g₀ : List Bool),
      IsPlainSoundEnumerator E ∧
      IsPrefixSoundEnumerator E ∧
      EnumeratesLowerBound E g₀ L₀ := by
  obtain ⟨c, hc⟩ := plainComplexity_le_prefixComplexity
  obtain ⟨g₀, -, hplain⟩ := exists_length_eq_and_le_plainComplexity (L₀ + c + 1)
  have hCK := hc g₀
  let E := Nat.Partrec.Code.const (encode (g₀, L₀))
  have hiff : ∀ (g : List Bool) (L : ℕ), EnumeratesLowerBound E g L ↔ g = g₀ ∧ L = L₀ := by
    intro g L
    simp only [EnumeratesLowerBound, E, Nat.Partrec.Code.eval_const, Part.mem_some_iff,
      encode_inj, Prod.mk.injEq, exists_const]
  refine ⟨E, g₀, ?_, ?_, (hiff g₀ L₀).mpr ⟨rfl, rfl⟩⟩
  · intro g L henum
    rcases (hiff g L).mp henum with ⟨rfl, rfl⟩
    omega
  · intro g L henum
    rcases (hiff g L).mp henum with ⟨rfl, rfl⟩
    omega

private lemma primrec_bits : Primrec Nat.bits := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ L ↦
    if L.length = 0 then some []
    else (L[L.length / 2]?).map fun tl ↦ decide (L.length % 2 = 1) :: tl
  have hg : Primrec₂ g := by
    have hzero : PrimrecPred (fun p : Unit × List (List Bool) ↦ p.2.length = 0) :=
      Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0)
    have hidx : Primrec (fun p : Unit × List (List Bool) ↦ p.2[p.2.length / 2]?) :=
      Primrec.list_getElem?.comp Primrec.snd
        (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
    have hbit : Primrec (fun p : Unit × List (List Bool) ↦ decide (p.2.length % 2 = 1)) :=
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
        (Primrec.const 1)).decide
    have hcons : Primrec₂ (fun (p : Unit × List (List Bool)) (tl : List Bool) ↦
        decide (p.2.length % 2 = 1) :: tl) :=
      (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd).to₂
    exact Primrec.ite hzero (Primrec.const (some [])) (Primrec.option_map hidx hcons)
  have hrec : Primrec₂ (fun (_ : Unit) n ↦ Nat.bits n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) n ↦ Nat.bits n) hg fun _ n ↦ ?_
    simp only [g, List.length_map, List.length_range]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [List.getElem?_map, List.getElem?_range hdiv]
      simp only [Option.map_some]
      congr 1
      have hbit : Nat.bit (decide ((m + 1) % 2 = 1)) ((m + 1) / 2) = m + 1 := by
        by_cases hmod : (m + 1) % 2 = 1 <;> simp [hmod, Nat.bit] <;> omega
      conv_rhs => rw [← hbit]
      rw [Nat.bits_append_bit ((m + 1) / 2) (decide ((m + 1) % 2 = 1)) (fun h0 ↦ by
        simp only [decide_eq_true_eq]
        omega)]
  exact hrec.comp (Primrec.const ()) Primrec.id

private lemma computable_codeToString : Computable codeToString :=
  (primrec_bits.comp Primrec.encode).to_comp

private def enumCode (p : ℕ) : Nat.Partrec.Code :=
  (decode (α := Nat.Partrec.Code) p.unpair.1).getD Nat.Partrec.Code.zero

private lemma enumCode_pair_encode (E : Nat.Partrec.Code) (m : ℕ) :
    enumCode (Nat.pair (encode E) m) = E := by
  simp [enumCode]

private def enumStage (p s : ℕ) : Option ℕ :=
  if (enumCode p).evaln s.unpair.1 s.unpair.2 = some p.unpair.2 then some 0 else none

private lemma enumStage_eq_some_iff {p s u : ℕ} :
    enumStage p s = some u ↔
      (enumCode p).evaln s.unpair.1 s.unpair.2 = some p.unpair.2 ∧ u = 0 := by
  rw [enumStage]
  by_cases h : (enumCode p).evaln s.unpair.1 s.unpair.2 = some p.unpair.2
  · simp [h, eq_comm]
  · simp [h]

private lemma primrec₂_enumStage : Primrec₂ enumStage := by
  have hE : Primrec (fun a : ℕ × ℕ ↦ enumCode a.1) :=
    Primrec.option_getD.comp
      (Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
      (Primrec.const Nat.Partrec.Code.zero)
  have hevaln : Primrec (fun a : ℕ × ℕ ↦ (enumCode a.1).evaln a.2.unpair.1 a.2.unpair.2) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair hE).pair
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
  have htarget : Primrec (fun a : ℕ × ℕ ↦ some a.1.unpair.2) :=
    Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have hpred : PrimrecPred (fun a : ℕ × ℕ ↦
      (enumCode a.1).evaln a.2.unpair.1 a.2.unpair.2 = some a.1.unpair.2) :=
    Primrec.eq.comp hevaln htarget
  exact (Primrec.ite hpred (Primrec.const (some 0)) (Primrec.const none)).to₂

private lemma exists_enumSearchCode :
    ∃ cSearch : Nat.Partrec.Code,
      ∀ (E : Nat.Partrec.Code) (g : List Bool) (L : ℕ),
        (cSearch.eval (Nat.pair (encode E) (encode (g, L)))).Dom ↔
          EnumeratesLowerBound E g L := by
  have hpart : Partrec (fun p : ℕ ↦ Nat.rfindOpt (enumStage p)) :=
    Partrec.rfindOpt primrec₂_enumStage.to_comp
  obtain ⟨cSearch, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hpart)
  refine ⟨cSearch, fun E g L ↦ ?_⟩
  rw [hc, Nat.rfindOpt_dom]
  simp only [Option.mem_def, enumStage_eq_some_iff, Nat.unpair_pair, enumCode_pair_encode]
  constructor
  · rintro ⟨s, u, hsome, -⟩
    exact ⟨s.unpair.2, Nat.Partrec.Code.evaln_sound hsome⟩
  · rintro ⟨n, hmem⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hmem with ⟨k, hk⟩
    exact ⟨Nat.pair k n, 0, by simpa [Nat.unpair_pair] using hk, rfl⟩

/-- Quantitative Chaitin horizon for plain complexity enumerators: there exists a universal
constant `c₀ : ℕ` such that no sound plain enumerator `E : Nat.Partrec.Code` can enumerate `(g, m)`
for any world `g` and bound `m ≥ plainJudgmentComplexity E + c₀`. -/
theorem quantitative_chaitin_horizon_plain_enum :
    ∃ c₀ : ℕ, ∀ E : Nat.Partrec.Code,
      IsPlainSoundEnumerator E →
      ∀ (g : List Bool) (m : ℕ),
        plainJudgmentComplexity E + c₀ ≤ m → ¬ EnumeratesLowerBound E g m := by
  obtain ⟨cSearch, hcSearch⟩ := exists_enumSearchCode
  let V : Nat.Partrec.Code → Nat.Partrec.Code := fun E ↦ cSearch.curry (encode E)
  have hV_comp : Computable (fun s : List Bool ↦ codeToString (V (stringToCode s))) := by
    have hV : Computable V :=
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cSearch) Primrec.encode).to_comp
    exact computable_codeToString.comp (hV.comp computable_stringToCode)
  obtain ⟨c_map, hc_map⟩ := exists_complexity_map_le hV_comp
  obtain ⟨c₀, hc₀⟩ := exists_plain_chaitin_bound_code_uncond
  refine ⟨c_map + c₀, fun E hE g m hm henum ↦ ?_⟩
  have hsoundV : ∀ (x : List Bool) (k : ℕ), ((V E).eval (encode (x, k))).Dom →
      k < plainComplexity x := by
    intro x k hdom
    rw [Nat.Partrec.Code.eval_curry, hcSearch] at hdom
    exact hE x k hdom
  have hVdom : ((V E).eval (encode (g, m))).Dom := by
    rw [Nat.Partrec.Code.eval_curry, hcSearch]
    exact henum
  have hcomp_V :
      plainComplexity (codeToString (V E)) ≤ plainComplexity (codeToString E) + c_map := by
    simpa [V, stringToCode_codeToString] using (hc_map (codeToString E) []).2.1
  have hm_ge : plainComplexity (codeToString (V E)) + c₀ ≤ m := by
    rw [plainJudgmentComplexity_def] at hm
    omega
  exact hc₀ (V E) hsoundV g m hm_ge hVdom

/-- Quantitative Chaitin horizon for prefix-free complexity enumerators: there exists a universal
constant `c₀ : ℕ` such that no sound prefix-free enumerator `E : Nat.Partrec.Code` can enumerate
`(g, m)` for any world `g` and bound `m ≥ prefixJudgmentComplexity E + c₀`. -/
theorem quantitative_chaitin_horizon_prefix_enum :
    ∃ c₀ : ℕ, ∀ E : Nat.Partrec.Code,
      IsPrefixSoundEnumerator E →
      ∀ (g : List Bool) (m : ℕ),
        prefixJudgmentComplexity E + c₀ ≤ m → ¬ EnumeratesLowerBound E g m := by
  obtain ⟨cSearch, hcSearch⟩ := exists_enumSearchCode
  let V : Nat.Partrec.Code → Nat.Partrec.Code := fun E ↦ cSearch.curry (encode E)
  have hV_comp : Computable (fun s : List Bool ↦ codeToString (V (stringToCode s))) := by
    have hV : Computable V :=
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cSearch) Primrec.encode).to_comp
    exact computable_codeToString.comp (hV.comp computable_stringToCode)
  obtain ⟨c_map, hc_map⟩ := exists_complexity_map_le hV_comp
  obtain ⟨c₀, hc₀⟩ := exists_prefix_chaitin_bound_code_uncond
  refine ⟨c_map + c₀, fun E hE g m hm henum ↦ ?_⟩
  have hsoundV : ∀ (x : List Bool) (k : ℕ), ((V E).eval (encode (x, k))).Dom →
      k < prefixComplexity x := by
    intro x k hdom
    rw [Nat.Partrec.Code.eval_curry, hcSearch] at hdom
    exact hE x k hdom
  have hVdom : ((V E).eval (encode (g, m))).Dom := by
    rw [Nat.Partrec.Code.eval_curry, hcSearch]
    exact henum
  have hcomp_V :
      prefixComplexity (codeToString (V E)) ≤ prefixComplexity (codeToString E) + c_map := by
    simpa [V, stringToCode_codeToString] using (hc_map (codeToString E) []).2.2.2
  have hm_ge : prefixComplexity (codeToString (V E)) + c₀ ≤ m := by
    rw [prefixJudgmentComplexity_def] at hm
    omega
  exact hc₀ (V E) hsoundV g m hm_ge hVdom

/-- Chaitin's incompleteness corollary for any computably enumerable sound formal judgment system
in plain Kolmogorov complexity: if `R : List Bool × ℕ → Prop` is `REPred` and sound
(`R (g, L) → L < plainComplexity g`), then there exists a horizon `L : ℕ` beyond which `¬ R (g, m)`
holds universally while worlds with `m < plainComplexity g` exist at every level `m ≥ L`. -/
theorem limitation_of_re_judgment_system_plain
    {R : List Bool × ℕ → Prop} (hR : REPred R)
    (hsound : ∀ (g : List Bool) (L : ℕ), R (g, L) → L < plainComplexity g) :
    ∃ L : ℕ,
      (∀ (g : List Bool) (m : ℕ), L ≤ m → ¬ R (g, m)) ∧
      ∀ m ≥ L, ∃ g : List Bool, m < plainComplexity g ∧ ¬ R (g, m) := by
  obtain ⟨L, hL⟩ := exists_chaitin_bound_of_rePred_lt_plainComplexity hR hsound
  refine ⟨L, hL, fun m hm ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_gt_plainComplexity m
  exact ⟨g, hg, hL g m hm⟩

/-- Chaitin's incompleteness corollary for any computably enumerable sound formal judgment system
in prefix-free Kolmogorov complexity: if `R : List Bool × ℕ → Prop` is `REPred` and sound
(`R (g, L) → L < prefixComplexity g`), then there exists a horizon `L : ℕ` beyond which
`¬ R (g, m)` holds universally while worlds with `m < prefixComplexity g` exist at every level
`m ≥ L`. -/
theorem limitation_of_re_judgment_system_prefix
    {R : List Bool × ℕ → Prop} (hR : REPred R)
    (hsound : ∀ (g : List Bool) (L : ℕ), R (g, L) → L < prefixComplexity g) :
    ∃ L : ℕ,
      (∀ (g : List Bool) (m : ℕ), L ≤ m → ¬ R (g, m)) ∧
      ∀ m ≥ L, ∃ g : List Bool, m < prefixComplexity g ∧ ¬ R (g, m) := by
  obtain ⟨L, hL⟩ := exists_chaitin_bound_of_rePred_lt_prefixComplexity hR hsound
  refine ⟨L, hL, fun m hm ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_gt_prefixComplexity m
  exact ⟨g, hg, hL g m hm⟩

end AlgorithmicJudgmentIncompleteness

section UncomputabilityOfOptimalGrounding

/-- A program `p : List Bool` is an optimal plain grounding description for a world `g : List Bool`
if `p` generates `g` on `Computability.univPlainMachine` and minimizes program length `|p|` among
all programs generating `g`. -/
@[expose]
def IsOptimalPlainGrounding (g p : List Bool) : Prop :=
  g ∈ univPlainMachine p [] ∧ ∀ q : List Bool, g ∈ univPlainMachine q [] → p.length ≤ q.length

/-- Definitional characterization of `IsOptimalPlainGrounding`. -/
lemma isOptimalPlainGrounding_def (g p : List Bool) :
    IsOptimalPlainGrounding g p =
      (g ∈ univPlainMachine p [] ∧
        ∀ q : List Bool, g ∈ univPlainMachine q [] → p.length ≤ q.length) := rfl

/-- Characterization of `IsOptimalPlainGrounding g p` by `g ∈ univPlainMachine p []` and
`p.length = plainComplexity g`. -/
@[simp, grind =]
theorem isOptimalPlainGrounding_iff {g p : List Bool} :
    IsOptimalPlainGrounding g p ↔ g ∈ univPlainMachine p [] ∧ p.length = plainComplexity g := by
  rw [isOptimalPlainGrounding_def]
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ⟨hmem, ?_⟩, fun ⟨hmem, hlen⟩ ↦ ⟨hmem, fun q hq ↦ ?_⟩⟩
  · obtain ⟨q, hqlen, hqmem⟩ := exists_prog_plainComplexity g
    exact le_antisymm ((hmin q hqmem).trans_eq hqlen) (plainComplexity_le hmem)
  · rw [hlen]
    exact plainComplexity_le hq

/-- A program `p : List Bool` is an optimal prefix-free grounding description for a world
`g : List Bool` if `p` generates `g` on `Computability.univPrefixMachine` and minimizes program
length `|p|` among all programs generating `g`. -/
@[expose]
def IsOptimalPrefixGrounding (g p : List Bool) : Prop :=
  g ∈ univPrefixMachine p [] ∧ ∀ q : List Bool, g ∈ univPrefixMachine q [] → p.length ≤ q.length

/-- Definitional characterization of `IsOptimalPrefixGrounding`. -/
lemma isOptimalPrefixGrounding_def (g p : List Bool) :
    IsOptimalPrefixGrounding g p =
      (g ∈ univPrefixMachine p [] ∧
        ∀ q : List Bool, g ∈ univPrefixMachine q [] → p.length ≤ q.length) := rfl

/-- Characterization of `IsOptimalPrefixGrounding g p` by `g ∈ univPrefixMachine p []` and
`p.length = prefixComplexity g`. -/
@[simp, grind =]
theorem isOptimalPrefixGrounding_iff {g p : List Bool} :
    IsOptimalPrefixGrounding g p ↔ g ∈ univPrefixMachine p [] ∧ p.length = prefixComplexity g := by
  rw [isOptimalPrefixGrounding_def]
  refine ⟨fun ⟨hmem, hmin⟩ ↦ ⟨hmem, ?_⟩, fun ⟨hmem, hlen⟩ ↦ ⟨hmem, fun q hq ↦ ?_⟩⟩
  · obtain ⟨q, hqlen, hqmem⟩ := exists_prog_prefixComplexity g
    exact le_antisymm ((hmin q hqmem).trans_eq hqlen) (prefixComplexity_le hmem)
  · rw [hlen]
    exact prefixComplexity_le hq

/-- A total mapping `A : List Bool → List Bool` performs the Optimal Grounding Act in plain
Kolmogorov complexity if `A g` is an optimal plain grounding description for every world `g`. -/
@[expose]
def PerformsOptimalPlainGrounding (A : List Bool → List Bool) : Prop :=
  ∀ g : List Bool, IsOptimalPlainGrounding g (A g)

/-- Definitional characterization of `PerformsOptimalPlainGrounding`. -/
lemma performsOptimalPlainGrounding_def (A : List Bool → List Bool) :
    PerformsOptimalPlainGrounding A = (∀ g : List Bool, IsOptimalPlainGrounding g (A g)) := rfl

/-- Logical characterization of `PerformsOptimalPlainGrounding`. -/
@[simp, grind =]
lemma performsOptimalPlainGrounding_iff {A : List Bool → List Bool} :
    PerformsOptimalPlainGrounding A ↔
      ∀ g : List Bool, g ∈ univPlainMachine (A g) [] ∧ (A g).length = plainComplexity g := by
  simp [PerformsOptimalPlainGrounding]

/-- A total mapping `A : List Bool → List Bool` performs the Optimal Grounding Act in prefix-free
Kolmogorov complexity if `A g` is an optimal prefix-free grounding description for every `g`. -/
@[expose]
def PerformsOptimalPrefixGrounding (A : List Bool → List Bool) : Prop :=
  ∀ g : List Bool, IsOptimalPrefixGrounding g (A g)

/-- Definitional characterization of `PerformsOptimalPrefixGrounding`. -/
lemma performsOptimalPrefixGrounding_def (A : List Bool → List Bool) :
    PerformsOptimalPrefixGrounding A = (∀ g : List Bool, IsOptimalPrefixGrounding g (A g)) := rfl

/-- Logical characterization of `PerformsOptimalPrefixGrounding`. -/
@[simp, grind =]
lemma performsOptimalPrefixGrounding_iff {A : List Bool → List Bool} :
    PerformsOptimalPrefixGrounding A ↔
      ∀ g : List Bool, g ∈ univPrefixMachine (A g) [] ∧ (A g).length = prefixComplexity g := by
  simp [PerformsOptimalPrefixGrounding]

/-- A partial mapping `A : List Bool →. List Bool` performs the Optimal Grounding Act in plain
Kolmogorov complexity if it halts on every world `g` with an optimal plain grounding description
`p ∈ A g`. -/
@[expose]
def PerformsOptimalPlainGroundingPart (A : List Bool →. List Bool) : Prop :=
  ∀ g : List Bool, ∃ p ∈ A g, IsOptimalPlainGrounding g p

/-- Definitional characterization of `PerformsOptimalPlainGroundingPart`. -/
lemma performsOptimalPlainGroundingPart_def (A : List Bool →. List Bool) :
    PerformsOptimalPlainGroundingPart A =
      (∀ g : List Bool, ∃ p ∈ A g, IsOptimalPlainGrounding g p) := rfl

/-- Logical characterization of `PerformsOptimalPlainGroundingPart`. -/
@[simp, grind =]
lemma performsOptimalPlainGroundingPart_iff {A : List Bool →. List Bool} :
    PerformsOptimalPlainGroundingPart A ↔
      ∀ g : List Bool,
        ∃ p ∈ A g, g ∈ univPlainMachine p [] ∧ p.length = plainComplexity g := by
  simp [PerformsOptimalPlainGroundingPart]

/-- A partial mapping `A : List Bool →. List Bool` performs the Optimal Grounding Act in prefix-free
Kolmogorov complexity if it halts on every world `g` with an optimal prefix-free grounding
description `p ∈ A g`. -/
@[expose]
def PerformsOptimalPrefixGroundingPart (A : List Bool →. List Bool) : Prop :=
  ∀ g : List Bool, ∃ p ∈ A g, IsOptimalPrefixGrounding g p

/-- Definitional characterization of `PerformsOptimalPrefixGroundingPart`. -/
lemma performsOptimalPrefixGroundingPart_def (A : List Bool →. List Bool) :
    PerformsOptimalPrefixGroundingPart A =
      (∀ g : List Bool, ∃ p ∈ A g, IsOptimalPrefixGrounding g p) := rfl

/-- Logical characterization of `PerformsOptimalPrefixGroundingPart`. -/
@[simp, grind =]
lemma performsOptimalPrefixGroundingPart_iff {A : List Bool →. List Bool} :
    PerformsOptimalPrefixGroundingPart A ↔
      ∀ g : List Bool,
        ∃ p ∈ A g, g ∈ univPrefixMachine p [] ∧ p.length = prefixComplexity g := by
  simp [PerformsOptimalPrefixGroundingPart]

/-- Reduction from computing plain Kolmogorov complexity $C(g)$ to performing the Optimal Grounding
Act: if `A` performs optimal plain grounding and is computable, then measuring `(A g).length`
computes `plainComplexity`. -/
theorem computable_plainComplexity_of_performsOptimalPlainGrounding
    {A : List Bool → List Bool} (hA : PerformsOptimalPlainGrounding A) (hcomp : Computable A) :
    Computable plainComplexity :=
  (Primrec.list_length.to_comp.comp hcomp).of_eq fun g ↦
    (performsOptimalPlainGrounding_iff.mp hA g).2

/-- Reduction from computing prefix-free Kolmogorov complexity $K(g)$ to performing the Optimal
Grounding Act: if `A` performs optimal prefix-free grounding and is computable, then measuring
`(A g).length` computes `prefixComplexity`. -/
theorem computable_prefixComplexity_of_performsOptimalPrefixGrounding
    {A : List Bool → List Bool} (hA : PerformsOptimalPrefixGrounding A) (hcomp : Computable A) :
    Computable prefixComplexity :=
  (Primrec.list_length.to_comp.comp hcomp).of_eq fun g ↦
    (performsOptimalPrefixGrounding_iff.mp hA g).2

/-- Uncomputability of Optimal Grounding in plain Kolmogorov complexity: any total mapping `A`
performing the Optimal Grounding Act is uncomputable. -/
theorem uncomputability_of_optimal_plain_grounding
    {A : List Bool → List Bool} (hA : PerformsOptimalPlainGrounding A) :
    ¬ Computable A :=
  fun hcomp ↦ not_computable_plainComplexity_of_chaitin
    (computable_plainComplexity_of_performsOptimalPlainGrounding hA hcomp)

/-- No general total computable algorithm can perform the Optimal Grounding Act in plain Kolmogorov
complexity. -/
theorem not_exists_computable_optimal_plain_grounding :
    ¬ ∃ A : List Bool → List Bool, Computable A ∧ PerformsOptimalPlainGrounding A :=
  fun ⟨_, hcomp, hA⟩ ↦ uncomputability_of_optimal_plain_grounding hA hcomp

/-- Uncomputability of Optimal Grounding in prefix-free Kolmogorov complexity: any total mapping `A`
performing the Optimal Grounding Act is uncomputable. -/
theorem uncomputability_of_optimal_prefix_grounding
    {A : List Bool → List Bool} (hA : PerformsOptimalPrefixGrounding A) :
    ¬ Computable A :=
  fun hcomp ↦ not_computable_prefixComplexity_of_chaitin
    (computable_prefixComplexity_of_performsOptimalPrefixGrounding hA hcomp)

/-- No general total computable algorithm can perform the Optimal Grounding Act in prefix-free
Kolmogorov complexity. -/
theorem not_exists_computable_optimal_prefix_grounding :
    ¬ ∃ A : List Bool → List Bool, Computable A ∧ PerformsOptimalPrefixGrounding A :=
  fun ⟨_, hcomp, hA⟩ ↦ uncomputability_of_optimal_prefix_grounding hA hcomp

/-- Reduction from `plainComplexity` to a partial optimal plain grounding procedure
`A : List Bool →. List Bool`: if `Partrec A` and `PerformsOptimalPlainGroundingPart A`, then
`fun g ↦ (plainComplexity g : Part ℕ)` is partial recursive. -/
theorem partrec_plainComplexity_of_performsOptimalPlainGroundingPart
    {A : List Bool →. List Bool} (hA : PerformsOptimalPlainGroundingPart A) (hpart : Partrec A) :
    Partrec (fun g : List Bool ↦ (plainComplexity g : Part ℕ)) := by
  have hmap : Partrec (fun g : List Bool ↦ (A g).map List.length) :=
    Partrec.map hpart (Primrec.list_length.to_comp.comp Computable.snd).to₂
  refine hmap.of_eq fun g ↦ ?_
  obtain ⟨p, hpmem, -, hplen⟩ := performsOptimalPlainGroundingPart_iff.mp hA g
  rw [Part.eq_some_iff.mpr hpmem]
  simp [hplen]

/-- Reduction from `prefixComplexity` to a partial optimal prefix-free grounding procedure
`A : List Bool →. List Bool`: if `Partrec A` and `PerformsOptimalPrefixGroundingPart A`, then
`fun g ↦ (prefixComplexity g : Part ℕ)` is partial recursive. -/
theorem partrec_prefixComplexity_of_performsOptimalPrefixGroundingPart
    {A : List Bool →. List Bool} (hA : PerformsOptimalPrefixGroundingPart A) (hpart : Partrec A) :
    Partrec (fun g : List Bool ↦ (prefixComplexity g : Part ℕ)) := by
  have hmap : Partrec (fun g : List Bool ↦ (A g).map List.length) :=
    Partrec.map hpart (Primrec.list_length.to_comp.comp Computable.snd).to₂
  refine hmap.of_eq fun g ↦ ?_
  obtain ⟨p, hpmem, -, hplen⟩ := performsOptimalPrefixGroundingPart_iff.mp hA g
  rw [Part.eq_some_iff.mpr hpmem]
  simp [hplen]

/-- No general partial recursive algorithm can perform the Optimal Grounding Act in plain
Kolmogorov complexity. -/
theorem not_exists_partrec_optimal_plain_grounding :
    ¬ ∃ A : List Bool →. List Bool, Partrec A ∧ PerformsOptimalPlainGroundingPart A :=
  fun ⟨_, hpart, hA⟩ ↦
    not_partrec_plainComplexity
      (partrec_plainComplexity_of_performsOptimalPlainGroundingPart hA hpart)

/-- No general partial recursive algorithm can perform the Optimal Grounding Act in prefix-free
Kolmogorov complexity. -/
theorem not_exists_partrec_optimal_prefix_grounding :
    ¬ ∃ A : List Bool →. List Bool, Partrec A ∧ PerformsOptimalPrefixGroundingPart A :=
  fun ⟨_, hpart, hA⟩ ↦
    not_partrec_prefixComplexity
      (partrec_prefixComplexity_of_performsOptimalPrefixGroundingPart hA hpart)

/-- Existence of a trivial "print `g`" program family for `Computability.univPlainMachine`: a
fixed universal prefix `π : List Bool` satisfies `g ∈ univPlainMachine (π ++ g) []` for every
world `g : List Bool`. -/
theorem exists_printer_univPlainMachine :
    ∃ π : List Bool, ∀ g : List Bool,
      g ∈ univPlainMachine (π ++ g) [] ∧ (π ++ g).length = g.length + π.length := by
  have hM : IsPlainMachine (fun p _ : List Bool ↦ Part.some p) :=
    isPlainMachine_iff.mpr Computable.fst.partrec
  obtain ⟨π, hπ⟩ := universal_univPlainMachine hM
  refine ⟨π, fun g ↦ ⟨?_, by simp [Nat.add_comm]⟩⟩
  rw [hπ g []]
  exact Part.mem_some g

/-- Existence of a trivial "print `g`" program family for `Computability.univPrefixMachine`: a
fixed universal prefix `π : List Bool` satisfies `g ∈ univPrefixMachine (π ++ selfDelim g) []` for
every world `g : List Bool`. -/
theorem exists_printer_univPrefixMachine :
    ∃ π : List Bool, ∀ g : List Bool,
      g ∈ univPrefixMachine (π ++ selfDelim g) [] ∧
      (π ++ selfDelim g).length = 2 * g.length + 1 + π.length := by
  obtain ⟨π, hπ⟩ := universal_univPrefixMachine isPrefixFreeMachine_selfDelimMachine
  refine ⟨π, fun g ↦ ⟨?_, by simp [length_selfDelim, Nat.add_comm]⟩⟩
  rw [hπ (selfDelim g) [], selfDelimMachine_selfDelim]
  exact Part.mem_some g

/-- Well-ordering characterization of `plainComplexity g` as the least element of the non-empty
set of positive integers formed by lengths of programs generating `g` on `univPlainMachine`. -/
theorem isLeast_plainComplexity (g : List Bool) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ p : List Bool, p.length = n ∧ g ∈ univPlainMachine p []}
      (plainComplexity g) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hplen, hpmem⟩ := exists_prog_plainComplexity g
    exact ⟨by have := plainComplexity_pos g; omega, p, hplen, hpmem⟩
  · rintro n ⟨_, p, rfl, hpmem⟩
    exact plainComplexity_le hpmem

/-- Well-ordering characterization of `prefixComplexity g` as the least element of the non-empty
set of positive integers formed by lengths of programs generating `g` on `univPrefixMachine`. -/
theorem isLeast_prefixComplexity (g : List Bool) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ p : List Bool, p.length = n ∧ g ∈ univPrefixMachine p []}
      (prefixComplexity g) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hplen, hpmem⟩ := exists_prog_prefixComplexity g
    exact ⟨by have := one_le_prefixComplexity g; omega, p, hplen, hpmem⟩
  · rintro n ⟨_, p, rfl, hpmem⟩
    exact prefixComplexity_le hpmem

/-- For every world `g : List Bool`, the canonical minimal plain program `minPlainProg g []`
is an optimal plain grounding description for `g`. -/
theorem isOptimalPlainGrounding_minPlainProg (g : List Bool) :
    IsOptimalPlainGrounding g (minPlainProg g []) :=
  isOptimalPlainGrounding_iff.mpr
    ⟨mem_univPlainMachine_minPlainProg g [], length_minPlainProg g []⟩

/-- For every world `g : List Bool`, an optimal plain grounding description exists. -/
theorem exists_isOptimalPlainGrounding (g : List Bool) :
    ∃ p : List Bool, IsOptimalPlainGrounding g p :=
  ⟨minPlainProg g [], isOptimalPlainGrounding_minPlainProg g⟩

/-- For every world `g : List Bool`, the canonical minimal prefix-free program `minPrefixProg g []`
is an optimal prefix-free grounding description for `g`. -/
theorem isOptimalPrefixGrounding_minPrefixProg (g : List Bool) :
    IsOptimalPrefixGrounding g (minPrefixProg g []) :=
  isOptimalPrefixGrounding_iff.mpr
    ⟨mem_univPrefixMachine_minPrefixProg g [], length_minPrefixProg g []⟩

/-- For every world `g : List Bool`, an optimal prefix-free grounding description exists. -/
theorem exists_isOptimalPrefixGrounding (g : List Bool) :
    ∃ p : List Bool, IsOptimalPrefixGrounding g p :=
  ⟨minPrefixProg g [], isOptimalPrefixGrounding_minPrefixProg g⟩

private lemma partrec_complexity_of_rePred_optimal
    {P : List Bool × List Bool → Prop} {f : List Bool → ℕ}
    (hRE : REPred P)
    (hex : ∀ g : List Bool, ∃ p : List Bool, P (g, p))
    (hlen : ∀ g p : List Bool, P (g, p) → p.length = f g) :
    Partrec (fun g : List Bool ↦ (f g : Part ℕ)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hRE
  have hdom_iff : ∀ g p : List Bool, P (g, p) ↔ (c.eval (encode (g, p))).Dom := by
    intro g p
    have h := congr_fun hc (encode (g, p))
    simp only [encodek] at h
    rw [h, Part.dom_iff_mem]
    simp
  let cand : ℕ → List Bool := fun s ↦ (decode (α := List Bool) s.unpair.2).getD []
  let stage : List Bool → ℕ → Option (List Bool) := fun g s ↦
    if (c.evaln s.unpair.1 (encode (g, cand s))).isSome = true then some (cand s) else none
  have hcand : Primrec cand :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])
  have hstage : Primrec₂ stage := by
    have hevaln : Primrec (fun gs : List Bool × ℕ ↦
        c.evaln gs.2.unpair.1 (encode (gs.1, cand gs.2))) :=
      Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
          (Primrec.encode.comp (Primrec.fst.pair (hcand.comp Primrec.snd)))
    have hisSome : PrimrecPred (fun gs : List Bool × ℕ ↦
        (c.evaln gs.2.unpair.1 (encode (gs.1, cand gs.2))).isSome = true) :=
      Primrec.eq.comp (Primrec.option_isSome.comp hevaln) (Primrec.const true)
    exact (Primrec.ite hisSome (Primrec.option_some.comp (hcand.comp Primrec.snd))
      (Primrec.const none)).to₂
  let A : List Bool →. List Bool := fun g ↦ Nat.rfindOpt (stage g)
  have hA : Partrec A := Partrec.rfindOpt hstage.to_comp
  have hmap : Partrec (fun g : List Bool ↦ (A g).map List.length) :=
    Partrec.map hA (Primrec.list_length.to_comp.comp Computable.snd).to₂
  refine hmap.of_eq fun g ↦ ?_
  have hdom : (A g).Dom := by
    obtain ⟨p, hp⟩ := hex g
    have hc_dom : (c.eval (encode (g, p))).Dom := (hdom_iff g p).mp hp
    rcases Part.dom_iff_mem.mp hc_dom with ⟨v, hv⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hv with ⟨k, hk⟩
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair k (encode p), p, ?_⟩
    have hmem_cand : cand (Nat.pair k (encode p)) = p := by
      simp [cand, Nat.unpair_pair]
    have hsome : (c.evaln k (encode (g, p))).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨v, hk⟩
    rw [Option.mem_def]
    dsimp only [stage]
    rw [Nat.unpair_pair, hmem_cand]
    split_ifs <;> simp_all
  obtain ⟨q, hqmem⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hqmem
  simp only [stage, Option.mem_def] at hs
  split_ifs at hs with hsome
  have hq : q = cand s := by simpa [eq_comm] using hs
  rcases Option.isSome_iff_exists.mp hsome with ⟨v, hv⟩
  have hP : P (g, q) := (hdom_iff g q).mpr <| Part.dom_iff_mem.mpr
    ⟨v, by simpa [hq] using Nat.Partrec.Code.evaln_sound hv⟩
  rw [Part.eq_some_iff.mpr hqmem]
  simp [hlen g q hP]

/-- Optimality of plain grounding descriptions is not computably enumerable: there exists no
computably enumerable procedure capable of verifying `IsOptimalPlainGrounding g p`. -/
theorem not_rePred_isOptimalPlainGrounding :
    ¬ REPred (fun gp : List Bool × List Bool ↦ IsOptimalPlainGrounding gp.1 gp.2) := by
  intro hRE
  exact not_partrec_plainComplexity <|
    partrec_complexity_of_rePred_optimal hRE exists_isOptimalPlainGrounding fun g p hp ↦
      (isOptimalPlainGrounding_iff.mp hp).2

/-- Optimality of plain grounding descriptions is uncomputable (`¬ ComputablePred`). -/
theorem not_computablePred_isOptimalPlainGrounding :
    ¬ ComputablePred (fun gp : List Bool × List Bool ↦ IsOptimalPlainGrounding gp.1 gp.2) :=
  fun hcomp ↦ not_rePred_isOptimalPlainGrounding hcomp.to_re

/-- Optimality of prefix-free grounding descriptions is not computably enumerable: there exists no
computably enumerable procedure capable of verifying `IsOptimalPrefixGrounding g p`. -/
theorem not_rePred_isOptimalPrefixGrounding :
    ¬ REPred (fun gp : List Bool × List Bool ↦ IsOptimalPrefixGrounding gp.1 gp.2) := by
  intro hRE
  exact not_partrec_prefixComplexity <|
    partrec_complexity_of_rePred_optimal hRE exists_isOptimalPrefixGrounding fun g p hp ↦
      (isOptimalPrefixGrounding_iff.mp hp).2

/-- Optimality of prefix-free grounding descriptions is uncomputable (`¬ ComputablePred`). -/
theorem not_computablePred_isOptimalPrefixGrounding :
    ¬ ComputablePred (fun gp : List Bool × List Bool ↦ IsOptimalPrefixGrounding gp.1 gp.2) :=
  fun hcomp ↦ not_rePred_isOptimalPrefixGrounding hcomp.to_re

/-- Existence vs. Computability of Optimal Grounding: optimal grounding descriptions exist for
every world by the well-ordering principle, yet neither finding them (by total or partial
algorithms) nor verifying their optimality (even computably enumerably) can be mechanized. -/
theorem existence_vs_computability_of_optimal_grounding :
    (∃ A : List Bool → List Bool, PerformsOptimalPlainGrounding A) ∧
    (¬ ∃ A : List Bool →. List Bool, Partrec A ∧ PerformsOptimalPlainGroundingPart A) ∧
    ¬ REPred (fun gp : List Bool × List Bool ↦ IsOptimalPlainGrounding gp.1 gp.2) ∧
    (∃ A : List Bool → List Bool, PerformsOptimalPrefixGrounding A) ∧
    (¬ ∃ A : List Bool →. List Bool, Partrec A ∧ PerformsOptimalPrefixGroundingPart A) ∧
    ¬ REPred (fun gp : List Bool × List Bool ↦ IsOptimalPrefixGrounding gp.1 gp.2) :=
  ⟨⟨fun g ↦ minPlainProg g [], isOptimalPlainGrounding_minPlainProg⟩,
    not_exists_partrec_optimal_plain_grounding,
    not_rePred_isOptimalPlainGrounding,
    ⟨fun g ↦ minPrefixProg g [], isOptimalPrefixGrounding_minPrefixProg⟩,
    not_exists_partrec_optimal_prefix_grounding,
    not_rePred_isOptimalPrefixGrounding⟩

end UncomputabilityOfOptimalGrounding

section FiveStageHierarchy

/-- The five-stage hierarchy of algorithmic information-theoretic limitations on symbol grounding:
1. **Incompressibility of reality**: any purely symbolic system `S_pure` grounds asymptotically
   fraction `0` of finite worlds of any length schedule and fails infinitely often almost surely on
   Cantor space.
2. **Relativity of randomness**: every statically grounded system `S_g` has a distinct adversarial
   world `g'` of the same length with zero compression relative to `S_g`.
3. **Conservation of information**: grounding an `S_g`-incompressible world cannot be inferred from
   `S_g` by any partial recursive inference `f` and requires external algorithmic input `u` for
   any two-input update mechanism `M`.
4. **Chaitin's limit**: any sound judgment verifier, enumerator, or c.e. formal system has a
   complexity horizon beyond which it cannot certify complexity lower bounds.
5. **Uncomputability of optimal grounding**: optimal grounding descriptions exist for all worlds,
   yet no partial algorithm can find them and no c.e. procedure can verify their optimality. -/
theorem five_stage_symbol_grounding_hierarchy :
    (∀ (S_pure : List Bool) (n : ℕ → ℕ) (c : ℕ),
      Filter.Tendsto (fun k : ℕ ↦ plainGroundedFraction S_pure k (n k)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ ↦ prefixGroundedFraction S_pure k (n k)) Filter.atTop (nhds 0) ∧
      fairCoinMeasure
        {X : ℕ → Bool | ∃ c' : ℕ, ∃ᶠ m in Filter.atTop, PrefixGrounds S_pure c' (prefixWord X m)} =
        0 ∧
      fairCoinMeasure
        {X : ℕ → Bool |
          ∃ᶠ m in Filter.atTop, PlainGrounds S_pure (5 * Nat.log2 m + c) (prefixWord X m)} = 0) ∧
    (∀ {S_g g : List Bool} {c : ℕ}, IsPrefixStaticallyGrounded S_g c g →
      ∃ g' : List Bool, g'.length = g.length ∧ g' ≠ g ∧
        g.length ≤ prefixComplexityCond g' S_g ∧
        ∀ c' : ℕ, ¬ IsPrefixStaticallyGrounded S_g c' g') ∧
    ((∀ {f : List Bool →. List Bool}, IsPartialInferenceProcess f →
        ∃ c_f c₀ : ℕ, ∀ (S_g : List Bool) (c n : ℕ), c_f ≤ c → c₀ + c < n →
          ∃ g' : List Bool, g'.length = n ∧ n ≤ prefixComplexityCond g' S_g ∧
            (∀ S_out ∈ f S_g,
              ¬ PrefixGrounds S_out c g' ∧ ¬ IsPrefixGroundingAct S_g S_out c g') ∧
            IsPrefixGroundingAct S_g g' c g') ∧
      (∀ {M : List Bool → List Bool →. List Bool}, Partrec₂ M →
        ∃ c_M : ℕ, ∀ (S_g u S_g' g' : List Bool) (c : ℕ),
          g'.length ≤ prefixComplexityCond g' S_g → S_g' ∈ M S_g u → PrefixGrounds S_g' c g' →
          c < prefixComplexityCond u S_g + c_M)) ∧
    ((∃ c₀ : ℕ, ∀ E : Nat.Partrec.Code, IsPrefixSoundEnumerator E →
        ∀ (g : List Bool) (m : ℕ),
          prefixJudgmentComplexity E + c₀ ≤ m → ¬ EnumeratesLowerBound E g m) ∧
      (∀ {R : List Bool × ℕ → Prop}, REPred R →
        (∀ (g : List Bool) (L : ℕ), R (g, L) → L < prefixComplexity g) →
        ∃ L : ℕ, ∀ m ≥ L, ∃ g : List Bool, m < prefixComplexity g ∧ ¬ R (g, m))) ∧
    ((∀ g : List Bool, ∃ p : List Bool, IsOptimalPrefixGrounding g p) ∧
      (¬ ∃ A : List Bool →. List Bool, Partrec A ∧ PerformsOptimalPrefixGroundingPart A) ∧
      ¬ REPred (fun gp : List Bool × List Bool ↦ IsOptimalPrefixGrounding gp.1 gp.2)) := by
  refine ⟨fun S_pure n c ↦ ?_, fun hS ↦ ?_, ⟨fun hf ↦ ?_, fun hM ↦ ?_⟩,
    ⟨quantitative_chaitin_horizon_prefix_enum, fun hR hs ↦ ?_⟩,
    ⟨exists_isOptimalPrefixGrounding, not_exists_partrec_optimal_prefix_grounding,
      not_rePred_isOptimalPrefixGrounding⟩⟩
  · exact ⟨tendsto_plainGroundedFraction_atTop_zero S_pure n,
      tendsto_prefixGroundedFraction_atTop_zero S_pure n,
      prefixGrounds_exists_threshold_frequently_measure_zero S_pure,
      plainGrounds_frequently_measure_zero S_pure c⟩
  · obtain ⟨_, hc₀⟩ := static_grounding_inductive_bias_blind_spot_prefix
    obtain ⟨g', hlen, hne, hge, -, hnot⟩ := hc₀ hS
    exact ⟨g', hlen, hne, hge, hnot⟩
  · exact non_inferability_of_prefix_grounding_act_partrec hf
  · exact external_input_required_for_prefix_grounding_act hM
  · obtain ⟨L, -, hL⟩ := limitation_of_re_judgment_system_prefix hR hs
    exact ⟨L, hL⟩

end FiveStageHierarchy

end Papers.arxiv_2510_05153

end
