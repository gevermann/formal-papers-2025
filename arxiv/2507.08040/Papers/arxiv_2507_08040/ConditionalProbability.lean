module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny,
"Conditional Probability formula as a consequence of the Insufficient Reason Principle",
arXiv:2507.08040 (v1), https://arxiv.org/abs/2507.08040v1.
Original paper copyright (c) 2025 Alexander Dukhovny, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2507_08040/README.md.
-/

public import Papers.arxiv_2507_08040.ObjectiveCalculus
public import Papers.arxiv_2507_08040.RelativeDivergence

/-!
# Conditional Probability Formula from the Maximum Relative Divergence Principle

Derivation of the classical conditional probability formula $P(B \mid A) = P(A \cap B) / P(A)$ from
the Insufficient Reason Principle formulated via the Maximum Relative Divergence Principle (MRDP) on
the three-event inclusion chain $W = \{\emptyset, A \cap B, A\}$, together with a concrete
non-degenerate probability space witness on $\mathrm{Fin}\,4$. All results use standard Lean axioms.

## Source correspondence

In `main.tex` (arXiv:2507.08040v1, Section 3, lines 72–93):
- Event chain $W = \{\emptyset, A \cap B, A\}$ ordered by inclusion and grading functions $G$ and
  $F_x$ (lines 78–83): `eventChainOrderIso`, `isGradingFunction_priorEventGrading_iff`,
  `isGradingFunction_condCandidateGrading_iff`, `gradingFunctionsWithBounds_eventChain_eq_image`,
  `chainRelDiv_condCandidateGrading_eq_cpObjective`.
- Derivation of $P(B \mid A) = P(A \cap B) / P(A)$ from MRDP (lines 74–93): `toReal_cond_apply`,
  `isMaxRelDivGrading_eventChain_iff_eq_div`,
  `rescaledGrading_priorEventGrading_eq_condCandidateGrading`, `isMaxRelDivGrading_eventChain_iff`,
  `isMaxRelDivGrading_condCandidateGrading_iff`, `existsUnique_maxRelDivGrading_eventChain`,
  `maxRelDivGrading_apply_interEvent_eq_cond`.
-/

public section

open InformationTheory MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2507_08040

/-! ### Order isomorphism on `eventChain A B` and prior / candidate gradings -/

section EventChainGradings

/-- Under strict inclusions $\emptyset \subset A \cap B \subset A$, `Fin 3` is order-isomorphic to
`eventChain A B` via $0 \mapsto \emptyset$, $1 \mapsto A \cap B$, $2 \mapsto A$. -/
noncomputable def eventChainOrderIso {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    Fin 3 ≃o eventChain A B where
  toFun := ![emptyEvent A B, interEvent A B, baseEvent A B]
  invFun S := by
    classical
    exact if (S : Set Ω) = ∅ then 0 else if (S : Set Ω) = A ∩ B then 1 else 2
  left_inv i := by
    classical
    fin_cases i <;> simp [h₁.ne', (h₁.trans h₂).ne', h₂.ne']
  right_inv S := by
    classical
    rcases eq_emptyEvent_or_interEvent_or_baseEvent S with rfl | rfl | rfl <;>
      simp [h₁.ne', (h₁.trans h₂).ne', h₂.ne']
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;>
      simp [← Subtype.coe_le_coe, h₁.not_ge, h₂.not_ge, (h₁.trans h₂).not_ge]

/-- `eventChainOrderIso h₁ h₂ 0` equals `emptyEvent A B`. -/
@[simp, grind =]
theorem eventChainOrderIso_zero {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    eventChainOrderIso h₁ h₂ 0 = emptyEvent A B := by rfl

/-- `eventChainOrderIso h₁ h₂ 1` equals `interEvent A B`. -/
@[simp, grind =]
theorem eventChainOrderIso_one {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    eventChainOrderIso h₁ h₂ 1 = interEvent A B := by rfl

/-- `eventChainOrderIso h₁ h₂ 2` equals `baseEvent A B`. -/
@[simp, grind =]
theorem eventChainOrderIso_two {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    eventChainOrderIso h₁ h₂ 2 = baseEvent A B := by rfl

/-- `eventChainOrderIso h₁ h₂ (Fin.last 2)` equals `baseEvent A B`. -/
@[grind =]
theorem eventChainOrderIso_last {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    eventChainOrderIso h₁ h₂ (Fin.last 2) = baseEvent A B := by rfl

/-- Inverse evaluation of `eventChainOrderIso` at `emptyEvent A B`. -/
@[simp, grind =]
theorem eventChainOrderIso_symm_emptyEvent {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    (eventChainOrderIso h₁ h₂).symm (emptyEvent A B) = 0 :=
  (eventChainOrderIso h₁ h₂).symm_apply_eq.2 (eventChainOrderIso_zero h₁ h₂).symm

/-- Inverse evaluation of `eventChainOrderIso` at `interEvent A B`. -/
@[simp, grind =]
theorem eventChainOrderIso_symm_interEvent {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    (eventChainOrderIso h₁ h₂).symm (interEvent A B) = 1 :=
  (eventChainOrderIso h₁ h₂).symm_apply_eq.2 (eventChainOrderIso_one h₁ h₂).symm

/-- Inverse evaluation of `eventChainOrderIso` at `baseEvent A B`. -/
@[simp, grind =]
theorem eventChainOrderIso_symm_baseEvent {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    (eventChainOrderIso h₁ h₂).symm (baseEvent A B) = 2 :=
  (eventChainOrderIso h₁ h₂).symm_apply_eq.2 (eventChainOrderIso_two h₁ h₂).symm

/-- Strict inequalities $0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$ imply strict set
inclusions $\emptyset \subset A \cap B \subset A$. -/
theorem ssubset_of_measureReal_pos_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A) :
    (∅ : Set Ω) ⊂ A ∩ B ∧ A ∩ B ⊂ A := by
  refine ⟨Set.ssubset_iff_subset_ne.2 ⟨Set.empty_subset _, fun hEq ↦ ?_⟩,
    Set.ssubset_iff_subset_ne.2 ⟨Set.inter_subset_left, fun hEq ↦ ?_⟩⟩
  · rw [← hEq, measureReal_empty] at hAB_pos; exact lt_irrefl 0 hAB_pos
  · rw [hEq] at hAB_lt; exact lt_irrefl _ hAB_lt

/-- Strict chain non-degeneracy $\emptyset \subset A \cap B \subset A$ together with
`IsGradingFunction (priorEventGrading μ A B)` holds if and only if
$0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$. -/
theorem isGradingFunction_priorEventGrading_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} :
    ((∅ : Set Ω) ⊂ A ∩ B ∧ A ∩ B ⊂ A ∧ IsGradingFunction (priorEventGrading μ A B)) ↔
      (0 < μ.real (A ∩ B) ∧ μ.real (A ∩ B) < μ.real A) := by
  refine ⟨fun ⟨h₁, h₂, hG⟩ ↦ ?_, fun ⟨hAB_pos, hAB_lt⟩ ↦ ?_⟩
  · have hlt₁ : emptyEvent A B < interEvent A B := by simpa [← Subtype.coe_lt_coe] using h₁
    have hlt₂ : interEvent A B < baseEvent A B := by simpa [← Subtype.coe_lt_coe] using h₂
    have hG₁ := hG.strictMono hlt₁
    have hG₂ := hG.strictMono hlt₂
    simpa using And.intro hG₁ hG₂
  · obtain ⟨h₁, h₂⟩ := ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt
    refine ⟨h₁, h₂, ?_⟩
    rw [isGradingFunction_iff_strictMono_comp (eventChainOrderIso h₁ h₂),
      Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · simpa using hAB_pos
    · simpa using hAB_lt

/-- When $0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, `priorEventGrading μ A B` is a
grading function on `eventChain A B`. -/
theorem isGradingFunction_priorEventGrading {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A) :
    IsGradingFunction (priorEventGrading μ A B) :=
  ((isGradingFunction_priorEventGrading_iff μ).2 ⟨hAB_pos, hAB_lt⟩).2.2

/-- Under $\emptyset \subset A \cap B \subset A$, `condCandidateGrading A B x` is a grading
function on `eventChain A B` if and only if $x \in (0, 1)$. -/
theorem isGradingFunction_condCandidateGrading_iff {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) {x : ℝ} :
    IsGradingFunction (condCandidateGrading A B x) ↔ x ∈ Set.Ioo 0 1 := by
  rw [isGradingFunction_iff_strictMono_comp (eventChainOrderIso h₁ h₂),
    Fin.strictMono_iff_lt_succ]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx0, hx1⟩ i ↦ ?_⟩
  · simpa [h₁] using h 0
  · simpa [h₁, h₂] using h 1
  · fin_cases i
    · simpa [h₁] using hx0
    · simpa [h₁, h₂] using hx1

/-- Under $\emptyset \subset A \cap B \subset A$, `condCandidateGrading A B x` belongs to
`gradingFunctionsWithBounds (eventChain A B) 0 1` if and only if $x \in (0, 1)$. -/
theorem condCandidateGrading_mem_gradingFunctionsWithBounds_iff {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) {x : ℝ} :
    condCandidateGrading A B x ∈ gradingFunctionsWithBounds (eventChain A B) 0 1 ↔
      x ∈ Set.Ioo 0 1 := by
  rw [mem_gradingFunctionsWithBounds_fin_iff (eventChainOrderIso h₁ h₂),
    isGradingFunction_condCandidateGrading_iff h₁ h₂]
  simp [h₁, h₂]

/-- Every admissible grading function $F \in \mathrm{gradingFunctionsWithBounds}(\mathrm{eventChain}
\,A\,B, 0, 1)$ under $\emptyset \subset A \cap B \subset A$ satisfies $F(A \cap B) \in (0, 1)$ and
$F = \mathrm{condCandidateGrading}\,A\,B\,(F(A \cap B))$. -/
theorem eq_condCandidateGrading_of_mem_gradingFunctionsWithBounds {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) {F : eventChain A B → ℝ}
    (hF : F ∈ gradingFunctionsWithBounds (eventChain A B) 0 1) :
    F (interEvent A B) ∈ Set.Ioo 0 1 ∧ F = condCandidateGrading A B (F (interEvent A B)) := by
  obtain ⟨hF_gf, hF0, hF2⟩ :=
    (mem_gradingFunctionsWithBounds_fin_iff (eventChainOrderIso h₁ h₂)).1 hF
  rw [eventChainOrderIso_zero] at hF0
  rw [eventChainOrderIso_last] at hF2
  have hlt₁ : emptyEvent A B < interEvent A B := by simpa [← Subtype.coe_lt_coe] using h₁
  have hlt₂ : interEvent A B < baseEvent A B := by simpa [← Subtype.coe_lt_coe] using h₂
  have hx0 : 0 < F (interEvent A B) := by
    rw [← hF0]
    exact hF_gf.strictMono hlt₁
  have hx1 : F (interEvent A B) < 1 := by
    rw [← hF2]
    exact hF_gf.strictMono hlt₂
  refine ⟨⟨hx0, hx1⟩, ?_⟩
  ext S
  rcases eq_emptyEvent_or_interEvent_or_baseEvent S with rfl | rfl | rfl
  · simp [hF0]
  · simp [h₁]
  · simp [h₁, h₂, hF2]

/-- Under $\emptyset \subset A \cap B \subset A$, the admissible class
`gradingFunctionsWithBounds (eventChain A B) 0 1` is the image of $(0, 1)$ under
`condCandidateGrading A B`. -/
theorem gradingFunctionsWithBounds_eventChain_eq_image {Ω : Type*} {A B : Set Ω}
    (h₁ : (∅ : Set Ω) ⊂ A ∩ B) (h₂ : A ∩ B ⊂ A) :
    gradingFunctionsWithBounds (eventChain A B) 0 1 =
      condCandidateGrading A B '' Set.Ioo 0 1 := by
  ext F
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain ⟨hx, hEq⟩ := eq_condCandidateGrading_of_mem_gradingFunctionsWithBounds h₁ h₂ hF
    exact ⟨F (interEvent A B), hx, hEq.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact (condCandidateGrading_mem_gradingFunctionsWithBounds_iff h₁ h₂).2 hx

/-- Along `eventChain A B` with $0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, the chain
relative divergence of `condCandidateGrading A B x` from `priorEventGrading μ A B` equals
`cpObjective (μ.real (A ∩ B)) (μ.real A) x`. -/
theorem chainRelDiv_condCandidateGrading_eq_cpObjective {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB_pos : 0 < μ.real (A ∩ B))
    (hAB_lt : μ.real (A ∩ B) < μ.real A) (x : ℝ) :
    chainRelDiv (condCandidateGrading A B x) (priorEventGrading μ A B) =
      cpObjective (μ.real (A ∩ B)) (μ.real A) x := by
  obtain ⟨h₁, h₂⟩ := ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt
  rw [chainRelDiv_eq_two_step (eventChainOrderIso h₁ h₂), cpObjective_apply]
  simp [h₁, h₂]

end EventChainGradings

/-! ### Conditional probability formula as a consequence of MRDP -/

section ConditionalProbabilityFromMRDP

/-- Real-valued conditional probability identity: for a measurable conditioning event $A$ of finite
measure $\mu(A) \ne \infty$, $(\mu[B \mid A])_{\mathbb{R}} = \mu_{\mathbb{R}}(A \cap B) /
\mu_{\mathbb{R}}(A)$. -/
theorem toReal_cond_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {A B : Set Ω}
    (hA : MeasurableSet A) (hfin : μ A ≠ ∞) :
    (μ[B | A]).toReal = μ.real (A ∩ B) / μ.real A := by
  have hmul : (μ[B | A]).toReal * μ.real A = μ.real (A ∩ B) := by
    have h := congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter' hA hfin B)
    rwa [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def] at h
  rcases eq_or_ne (μ.real A) 0 with hA0 | hA0
  · have hμA0 : μ A = 0 := (measureReal_eq_zero_iff hfin).1 hA0
    simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hμA0, hA0]
  · exact (eq_div_iff hA0).2 hmul

/-- For any finite measure $\mu$ and measurable conditioning event $A$,
$(\mu[B \mid A])_{\mathbb{R}} = \mu_{\mathbb{R}}(A \cap B) / \mu_{\mathbb{R}}(A)$. -/
theorem toReal_cond_apply_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) :
    (μ[B | A]).toReal = μ.real (A ∩ B) / μ.real A :=
  toReal_cond_apply μ hA (measure_ne_top μ A)

/-- **MRDP ratio characterization on `eventChain A B`**: when
$0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, a function $F$ on `eventChain A B`
satisfies `IsMaxRelDivGrading (priorEventGrading μ A B) 0 1` over
`gradingFunctionsWithBounds (eventChain A B) 0 1` if and only if
$F = \mathrm{condCandidateGrading}\,A\,B\,(\mu_{\mathbb{R}}(A \cap B) / \mu_{\mathbb{R}}(A))$. -/
theorem isMaxRelDivGrading_eventChain_iff_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A)
    {F : eventChain A B → ℝ} :
    IsMaxRelDivGrading (priorEventGrading μ A B) 0 1
        (gradingFunctionsWithBounds (eventChain A B) 0 1) F ↔
      F = condCandidateGrading A B (μ.real (A ∩ B) / μ.real A) := by
  obtain ⟨h₁, h₂⟩ := ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt
  have hdiv_mem := div_mem_Ioo_of_pos_of_lt hAB_pos hAB_lt
  simp only [InformationTheory.isMaxRelDivGrading_iff]
  have hadm : ∀ H ∈ gradingFunctionsWithBounds (eventChain A B) 0 1,
      H ∈ gradingFunctionsWithBounds (eventChain A B) 0 1 ∧
        SummableChainRelDiv H (priorEventGrading μ A B) :=
    fun H hH ↦ ⟨hH, summableChainRelDiv_fin (eventChainOrderIso h₁ h₂) H _⟩
  refine ⟨fun ⟨_, hF_mem, hmax⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨hx, hF_eq⟩ := eq_condCandidateGrading_of_mem_gradingFunctionsWithBounds h₁ h₂ hF_mem
    have hmax_x : IsMaxOn (cpObjective (μ.real (A ∩ B)) (μ.real A)) (Set.Ioo 0 1)
        (F (interEvent A B)) := by
      intro y hy
      have hy_mem : condCandidateGrading A B y ∈
          gradingFunctionsWithBounds (eventChain A B) 0 1 :=
        (condCandidateGrading_mem_gradingFunctionsWithBounds_iff h₁ h₂).2 hy
      have hle := hmax (condCandidateGrading A B y) hy_mem
      rw [hF_eq] at hle
      simp only [chainRelDiv_condCandidateGrading_eq_cpObjective μ hAB_pos hAB_lt] at hle
      exact hle
    have hx_eq := (isMaxOn_cpObjective_iff hAB_pos hAB_lt hx).1 hmax_x
    rwa [hx_eq] at hF_eq
  · subst hEq
    refine ⟨hadm, (condCandidateGrading_mem_gradingFunctionsWithBounds_iff h₁ h₂).2 hdiv_mem,
      fun H hH ↦ ?_⟩
    rw [gradingFunctionsWithBounds_eventChain_eq_image h₁ h₂] at hH
    rcases hH with ⟨y, hy, rfl⟩
    simp only [chainRelDiv_condCandidateGrading_eq_cpObjective μ hAB_pos hAB_lt]
    exact isMaxOn_cpObjective_div hAB_pos hAB_lt hy

/-- Agreement with the general finite-chain MRDP affine rescaling: when
$0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, `rescaledGrading` of
`priorEventGrading μ A B` on $[0, 1]$ coincides with
`condCandidateGrading A B (μ.real (A ∩ B) / μ.real A)`. -/
theorem rescaledGrading_priorEventGrading_eq_condCandidateGrading {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : Set Ω} (hAB_pos : 0 < μ.real (A ∩ B))
    (hAB_lt : μ.real (A ∩ B) < μ.real A) :
    rescaledGrading (eventChainOrderIso (ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt).1
        (ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt).2)
      (priorEventGrading μ A B) 0 1 =
      condCandidateGrading A B (μ.real (A ∩ B) / μ.real A) := by
  set w := eventChainOrderIso (ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt).1
    (ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt).2
  have hG : IsGradingFunction (priorEventGrading μ A B) :=
    isGradingFunction_priorEventGrading μ hAB_pos hAB_lt
  have hmax : IsMaxRelDivGrading (priorEventGrading μ A B) 0 1
      (gradingFunctionsWithBounds (eventChain A B) 0 1)
      (rescaledGrading w (priorEventGrading μ A B) 0 1) :=
    (isMaxRelDivGrading_fin_iff w (by decide) hG zero_lt_one).2 rfl
  exact (isMaxRelDivGrading_eventChain_iff_eq_div μ hAB_pos hAB_lt).1 hmax

/-- **MRDP conditional probability characterization on `eventChain A B`**: for a probability
measure $\mu$, measurable event $A$, and $0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$,
`IsMaxRelDivGrading` over `gradingFunctionsWithBounds (eventChain A B) 0 1` holds if and only if
$F = \mathrm{condCandidateGrading}\,A\,B\,((\mu[B \mid A])_{\mathbb{R}})$. -/
theorem isMaxRelDivGrading_eventChain_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A)
    {F : eventChain A B → ℝ} :
    IsMaxRelDivGrading (priorEventGrading μ A B) 0 1
        (gradingFunctionsWithBounds (eventChain A B) 0 1) F ↔
      F = condCandidateGrading A B ((μ[B | A]).toReal) := by
  rw [isMaxRelDivGrading_eventChain_iff_eq_div μ hAB_pos hAB_lt,
    toReal_cond_apply_of_isFiniteMeasure μ hA]

/-- **Parameter-level MRDP characterization**: for a probability measure $\mu$, measurable event
$A$, and $0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, `condCandidateGrading A B x` is
MRDP-optimal on `eventChain A B` if and only if $x = (\mu[B \mid A])_{\mathbb{R}}$. -/
theorem isMaxRelDivGrading_condCandidateGrading_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A) {x : ℝ} :
    IsMaxRelDivGrading (priorEventGrading μ A B) 0 1
        (gradingFunctionsWithBounds (eventChain A B) 0 1) (condCandidateGrading A B x) ↔
      x = (μ[B | A]).toReal := by
  obtain ⟨h₁, _⟩ := ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt
  rw [isMaxRelDivGrading_eventChain_iff μ hA hAB_pos hAB_lt, condCandidateGrading_inj_iff h₁]

/-- **Existence and uniqueness of the MRDP-optimal grading on `eventChain A B`**: when
$0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, there exists a unique grading function in
`gradingFunctionsWithBounds (eventChain A B) 0 1` maximizing relative divergence from
`priorEventGrading μ A B`. -/
theorem existsUnique_maxRelDivGrading_eventChain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Set Ω} (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A) :
    ∃! F : eventChain A B → ℝ,
      IsMaxRelDivGrading (priorEventGrading μ A B) 0 1
        (gradingFunctionsWithBounds (eventChain A B) 0 1) F := by
  refine ⟨condCandidateGrading A B (μ.real (A ∩ B) / μ.real A),
    (isMaxRelDivGrading_eventChain_iff_eq_div μ hAB_pos hAB_lt).2 rfl, fun F hF ↦
      (isMaxRelDivGrading_eventChain_iff_eq_div μ hAB_pos hAB_lt).1 hF⟩

/-- **Conditional Probability Formula from the Maximum Relative Divergence Principle**: for any
probability measure $\mu$, measurable conditioning event $A$, and events $A, B$ satisfying
$0 < \mu_{\mathbb{R}}(A \cap B) < \mu_{\mathbb{R}}(A)$, every MRDP-optimal grading $F$ on
`eventChain A B` assigns the value
$F(A \cap B) = (\mu[B \mid A])_{\mathbb{R}} = \mu_{\mathbb{R}}(A \cap B) / \mu_{\mathbb{R}}(A)$ to
the intersection event. -/
theorem maxRelDivGrading_apply_interEvent_eq_cond {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A)
    (hAB_pos : 0 < μ.real (A ∩ B)) (hAB_lt : μ.real (A ∩ B) < μ.real A)
    {F : eventChain A B → ℝ}
    (hF : IsMaxRelDivGrading (priorEventGrading μ A B) 0 1
      (gradingFunctionsWithBounds (eventChain A B) 0 1) F) :
    F (interEvent A B) = (μ[B | A]).toReal ∧
      F (interEvent A B) = μ.real (A ∩ B) / μ.real A := by
  obtain ⟨h₁, _⟩ := ssubset_of_measureReal_pos_of_lt μ hAB_pos hAB_lt
  have hF_div : F (interEvent A B) = μ.real (A ∩ B) / μ.real A := by
    rw [(isMaxRelDivGrading_eventChain_iff_eq_div μ hAB_pos hAB_lt).1 hF,
      condCandidateGrading_interEvent h₁]
  refine ⟨?_, hF_div⟩
  rw [hF_div, toReal_cond_apply_of_isFiniteMeasure μ hA]

end ConditionalProbabilityFromMRDP

/-! ### Concrete non-degenerate intended-domain witness on $\mathrm{Fin}\,4$ -/

section FinFourWitness

/-- Uniform probability measure on the four-outcome sample space $\mathrm{Fin}\,4$. -/
noncomputable def uniformFinFourMeasure : Measure (Fin 4) :=
  (PMF.uniformFintype (Fin 4)).toMeasure

/-- Definitional unfolding of `uniformFinFourMeasure`. -/
theorem uniformFinFourMeasure_def :
    uniformFinFourMeasure = (PMF.uniformFintype (Fin 4)).toMeasure := by rfl

/-- `uniformFinFourMeasure` is a probability measure on $\mathrm{Fin}\,4$. -/
theorem isProbabilityMeasure_uniformFinFourMeasure :
    IsProbabilityMeasure uniformFinFourMeasure := by
  rw [uniformFinFourMeasure_def]; infer_instance

/-- Conditioning event $A = \{0, 1, 2\} \subseteq \mathrm{Fin}\,4$ of probability $3 / 4$. -/
def finFourEventA : Set (Fin 4) := {0, 1, 2}

/-- Definitional unfolding of `finFourEventA`. -/
theorem finFourEventA_def : finFourEventA = ({0, 1, 2} : Set (Fin 4)) := by rfl

/-- Membership characterization for `finFourEventA`. -/
@[simp, grind =]
theorem mem_finFourEventA_iff {x : Fin 4} :
    x ∈ finFourEventA ↔ x = 0 ∨ x = 1 ∨ x = 2 := by simp [finFourEventA_def]

/-- Target event $B = \{0, 2, 3\} \subseteq \mathrm{Fin}\,4$ with $A \cap B = \{0, 2\}$,
$A \setminus B = \{1\}$, and $B \setminus A = \{3\}$. -/
def finFourEventB : Set (Fin 4) := {0, 2, 3}

/-- Definitional unfolding of `finFourEventB`. -/
theorem finFourEventB_def : finFourEventB = ({0, 2, 3} : Set (Fin 4)) := by rfl

/-- Membership characterization for `finFourEventB`. -/
@[simp, grind =]
theorem mem_finFourEventB_iff {x : Fin 4} :
    x ∈ finFourEventB ↔ x = 0 ∨ x = 2 ∨ x = 3 := by simp [finFourEventB_def]

/-- Joint intended-domain non-vacuity witness on $\mathrm{Fin}\,4$: under the uniform probability
measure on $\mathrm{Fin}\,4$ with $A = \{0, 1, 2\}$ and $B = \{0, 2, 3\}$, all hypotheses of
`maxRelDivGrading_apply_interEvent_eq_cond` hold with $A \setminus B \ne \emptyset$ and
$B \setminus A \ne \emptyset$, the unique MRDP maximizer is
`condCandidateGrading finFourEventA finFourEventB (2 / 3)`, and
`(uniformFinFourMeasure[finFourEventB | finFourEventA]).toReal = 2 / 3`. -/
theorem uniformFinFour_maxRelDivGrading_cond :
    IsProbabilityMeasure uniformFinFourMeasure ∧
      MeasurableSet finFourEventA ∧
      (finFourEventA \ finFourEventB).Nonempty ∧
      (finFourEventB \ finFourEventA).Nonempty ∧
      0 < uniformFinFourMeasure.real (finFourEventA ∩ finFourEventB) ∧
      uniformFinFourMeasure.real (finFourEventA ∩ finFourEventB) <
        uniformFinFourMeasure.real finFourEventA ∧
      IsMaxRelDivGrading
        (priorEventGrading uniformFinFourMeasure finFourEventA finFourEventB) 0 1
        (gradingFunctionsWithBounds (eventChain finFourEventA finFourEventB) 0 1)
        (condCandidateGrading finFourEventA finFourEventB (2 / 3)) ∧
      (uniformFinFourMeasure[finFourEventB | finFourEventA]).toReal = 2 / 3 := by
  have hprob : IsProbabilityMeasure uniformFinFourMeasure :=
    isProbabilityMeasure_uniformFinFourMeasure
  have hA_meas : MeasurableSet finFourEventA := trivial
  have hAB_sdiff : (finFourEventA \ finFourEventB).Nonempty := ⟨1, by simp⟩
  have hBA_sdiff : (finFourEventB \ finFourEventA).Nonempty := ⟨3, by simp⟩
  have hA_finset : finFourEventA = ↑({0, 1, 2} : Finset (Fin 4)) := by ext x; simp
  have hAB_finset : finFourEventA ∩ finFourEventB = ↑({0, 2} : Finset (Fin 4)) := by
    ext x; fin_cases x <;> simp
  have hμA : uniformFinFourMeasure.real finFourEventA = 3 / 4 := by
    rw [Measure.real_def, uniformFinFourMeasure_def, hA_finset, PMF.toMeasure_apply_finset]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, Finset.sum_const]
    have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    rw [hcard, nsmul_eq_mul, ENNReal.toReal_mul]; norm_num
  have hμAB : uniformFinFourMeasure.real (finFourEventA ∩ finFourEventB) = 1 / 2 := by
    rw [Measure.real_def, uniformFinFourMeasure_def, hAB_finset, PMF.toMeasure_apply_finset]
    simp only [PMF.uniformFintype_apply, Fintype.card_fin, Finset.sum_const]
    have hcard : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    rw [hcard, nsmul_eq_mul, ENNReal.toReal_mul]; norm_num
  have hAB_pos : 0 < uniformFinFourMeasure.real (finFourEventA ∩ finFourEventB) := by linarith
  have hAB_lt : uniformFinFourMeasure.real (finFourEventA ∩ finFourEventB) <
      uniformFinFourMeasure.real finFourEventA := by linarith
  have hcond : (uniformFinFourMeasure[finFourEventB | finFourEventA]).toReal = 2 / 3 := by
    rw [toReal_cond_apply uniformFinFourMeasure hA_meas (measure_ne_top _ _), hμAB, hμA]; norm_num
  have hmax : IsMaxRelDivGrading
      (priorEventGrading uniformFinFourMeasure finFourEventA finFourEventB) 0 1
      (gradingFunctionsWithBounds (eventChain finFourEventA finFourEventB) 0 1)
      (condCandidateGrading finFourEventA finFourEventB (2 / 3)) :=
    (isMaxRelDivGrading_condCandidateGrading_iff uniformFinFourMeasure hA_meas hAB_pos hAB_lt).2
      hcond.symm
  exact ⟨hprob, hA_meas, hAB_sdiff, hBA_sdiff, hAB_pos, hAB_lt, hmax, hcond⟩

end FinFourWitness

end Papers.arxiv_2507_08040
