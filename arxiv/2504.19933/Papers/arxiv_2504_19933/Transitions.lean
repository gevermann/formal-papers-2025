module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19933.Problem

/-!
# Dynamic Task Assignment Problem: State Transitions and Invariants

Formalizes Section 3.3 of `arXiv:2504.19933v1` (*Problem Behavior*) under standard Lean axioms on
`DTAPInstance` and `DTAPState` from `Papers.«arxiv-2504.19933».Problem`:

- **Transition operators**: state update functions `DTAPState.caseArrival`,
  `DTAPState.planActivity`, `DTAPState.startActivity`, `DTAPState.completeActivity`,
  `DTAPState.scheduleResources`, and `DTAPState.completeCase` with `@[simp, grind =]` field laws.
- **Timed single-step transition relation**: inductive `DTAPTransition` encoding all six
  transition rules (`\label{def:events}`) and monotone simulation-time progression.
- **Invariants**: exact active-plus-busy case-count (`systemCaseCount`) laws and preservation of
  structural state well-formedness (`DTAPState.WellFormed`) across every transition.

## Main declarations

- `Papers.«arxiv-2504.19933».DTAPState.caseArrival`,
  `Papers.«arxiv-2504.19933».DTAPState.planActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.startActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.completeActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.scheduleResources`,
  `Papers.«arxiv-2504.19933».DTAPState.completeCase`.
- `Papers.«arxiv-2504.19933».DTAPTransition`, `Papers.«arxiv-2504.19933».DTAPTransition.time_le`.
- `Papers.«arxiv-2504.19933».DTAPState.systemCaseCount_caseArrival`,
  `Papers.«arxiv-2504.19933».DTAPState.systemCaseCount_planActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.systemCaseCount_completeActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.systemCaseCount_completeCase`.
- `Papers.«arxiv-2504.19933».DTAPState.WellFormed.caseArrival`,
  `Papers.«arxiv-2504.19933».DTAPState.WellFormed.planActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.WellFormed.startActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.WellFormed.scheduleResources`,
  `Papers.«arxiv-2504.19933».DTAPState.WellFormed.completeActivity`,
  `Papers.«arxiv-2504.19933».DTAPState.WellFormed.completeCase`.

## Source correspondence

Corresponds to `03_problem_description.tex` (`arXiv:2504.19933v1`,
L87–108, `\label{def:events}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

universe u v

/-! ### 1. DTAP State Transition Operators (`\label{def:events}`) -/

section DTAPTransitions
variable {M : Type u} {L : Type v}

/-- **Case Arrival** (`\label{def:events}`): a new case `c` (initialized at `startAct`) enters the
active-case multiset `C^a_τ`. -/
def DTAPState.caseArrival (s : DTAPState M L) (c : DTAPCase L) : DTAPState M L :=
  { s with activeCases := c ::ₘ s.activeCases }

@[simp, grind =]
lemma DTAPState.caseArrival_activeCases (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).activeCases = c ::ₘ s.activeCases := (rfl)

@[simp, grind =]
lemma DTAPState.caseArrival_busyCases (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).busyCases = s.busyCases := (rfl)

@[simp, grind =]
lemma DTAPState.caseArrival_activeResources (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).activeResources = s.activeResources := (rfl)

@[simp, grind =]
lemma DTAPState.caseArrival_busyResources (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).busyResources = s.busyResources := (rfl)

@[simp, grind =]
lemma DTAPState.caseArrival_assignments (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).assignments = s.assignments := (rfl)

@[simp, grind =]
lemma DTAPState.caseArrival_decisionStep (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).decisionStep = s.decisionStep := (rfl)

/-- **Plan Activity** (`\label{def:events}`): assigns active resource `m` to active case `c`,
moving `m` from `M^a` to `M^b`, moving `c` from `C^a` to `C^b`, and advancing `t ↦ t + 1`. -/
def DTAPState.planActivity [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) : DTAPState M L where
  activeResources := s.activeResources \ {m}
  busyResources := s.busyResources ∪ {m}
  activeCases := s.activeCases.erase c
  busyCases := c ::ₘ s.busyCases
  assignments := s.assignments
  decisionStep := s.decisionStep + 1

@[simp, grind =]
lemma DTAPState.planActivity_activeResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).activeResources = s.activeResources \ {m} := (rfl)

@[simp, grind =]
lemma DTAPState.planActivity_busyResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).busyResources = s.busyResources ∪ {m} := (rfl)

@[simp, grind =]
lemma DTAPState.planActivity_activeCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).activeCases = s.activeCases.erase c := (rfl)

@[simp, grind =]
lemma DTAPState.planActivity_busyCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).busyCases = c ::ₘ s.busyCases := (rfl)

@[simp, grind =]
lemma DTAPState.planActivity_assignments [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).assignments = s.assignments := (rfl)

@[simp, grind =]
lemma DTAPState.planActivity_decisionStep [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).decisionStep = s.decisionStep + 1 := (rfl)

/-- **Start Activity** (`\label{def:events}`): records the sampled completion timestamp `τ_comp` for
assignment `(m, c)` by inserting `(m, c, τ_comp)` into `B_τ` without advancing simulation time. -/
def DTAPState.startActivity (s : DTAPState M L) (b : DTAPAssignment M L) : DTAPState M L :=
  { s with assignments := s.assignments ∪ {b} }

@[simp, grind =]
lemma DTAPState.startActivity_assignments (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).assignments = s.assignments ∪ {b} := (rfl)

@[simp, grind =]
lemma DTAPState.startActivity_activeCases (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).activeCases = s.activeCases := (rfl)

@[simp, grind =]
lemma DTAPState.startActivity_busyCases (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).busyCases = s.busyCases := (rfl)

@[simp, grind =]
lemma DTAPState.startActivity_activeResources (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).activeResources = s.activeResources := (rfl)

@[simp, grind =]
lemma DTAPState.startActivity_busyResources (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).busyResources = s.busyResources := (rfl)

@[simp, grind =]
lemma DTAPState.startActivity_decisionStep (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).decisionStep = s.decisionStep := (rfl)

/-- **Complete Activity** (non-terminal next activity `l' ≠ endAct`, `\label{def:events}`): removes
`b` from `B_τ`, frees `b.resource` from `M^b_τ` (returning it to `M^a_τ` iff `retainResource`), and
moves `b.taskCase` from `C^b_τ` back to `C^a_τ` with updated current activity `l'`. -/
def DTAPState.completeActivity [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    DTAPState M L where
  activeResources := if retainResource then s.activeResources ∪ {b.resource} else s.activeResources
  busyResources := s.busyResources \ {b.resource}
  activeCases := b.taskCase.withActivity l' ::ₘ s.activeCases
  busyCases := s.busyCases.erase b.taskCase
  assignments := s.assignments \ {b}
  decisionStep := s.decisionStep

@[simp, grind =]
lemma DTAPState.completeActivity_activeResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').activeResources =
      if retainResource then s.activeResources ∪ {b.resource} else s.activeResources := (rfl)

@[simp, grind =]
lemma DTAPState.completeActivity_busyResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').busyResources = s.busyResources \ {b.resource} :=
  (rfl)

@[simp, grind =]
lemma DTAPState.completeActivity_activeCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').activeCases =
      b.taskCase.withActivity l' ::ₘ s.activeCases := (rfl)

@[simp, grind =]
lemma DTAPState.completeActivity_busyCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').busyCases = s.busyCases.erase b.taskCase := (rfl)

@[simp, grind =]
lemma DTAPState.completeActivity_assignments [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').assignments = s.assignments \ {b} := (rfl)

@[simp, grind =]
lemma DTAPState.completeActivity_decisionStep [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').decisionStep = s.decisionStep := (rfl)

/-- **Schedule Resources** (`\label{def:events}`): adjusts the active-resource pool to a resampled
subset `M_new ⊆ M \ M^b_τ` according to calendar `P` and weights `V`. -/
def DTAPState.scheduleResources (s : DTAPState M L) (M_new : Set M) : DTAPState M L :=
  { s with activeResources := M_new }

@[simp, grind =]
lemma DTAPState.scheduleResources_activeResources (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).activeResources = M_new := (rfl)

@[simp, grind =]
lemma DTAPState.scheduleResources_busyResources (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).busyResources = s.busyResources := (rfl)

@[simp, grind =]
lemma DTAPState.scheduleResources_activeCases (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).activeCases = s.activeCases := (rfl)

@[simp, grind =]
lemma DTAPState.scheduleResources_busyCases (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).busyCases = s.busyCases := (rfl)

@[simp, grind =]
lemma DTAPState.scheduleResources_assignments (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).assignments = s.assignments := (rfl)

@[simp, grind =]
lemma DTAPState.scheduleResources_decisionStep (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).decisionStep = s.decisionStep := (rfl)

/-- **Complete Case** (`\label{def:events}`): when a completed activity reaches `endAct`, removes
`b` from `B_τ`, releases `b.resource` from `M^b_τ` (returning it to `M^a_τ` iff `retainResource`),
and removes `b.taskCase` from `C^b_τ` without reinserting it into `C^a_τ`. -/
def DTAPState.completeCase [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) : DTAPState M L where
  activeResources := if retainResource then s.activeResources ∪ {b.resource} else s.activeResources
  busyResources := s.busyResources \ {b.resource}
  activeCases := s.activeCases
  busyCases := s.busyCases.erase b.taskCase
  assignments := s.assignments \ {b}
  decisionStep := s.decisionStep

@[simp, grind =]
lemma DTAPState.completeCase_activeResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).activeResources =
      if retainResource then s.activeResources ∪ {b.resource} else s.activeResources := (rfl)

@[simp, grind =]
lemma DTAPState.completeCase_busyResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).busyResources = s.busyResources \ {b.resource} := (rfl)

@[simp, grind =]
lemma DTAPState.completeCase_activeCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).activeCases = s.activeCases := (rfl)

@[simp, grind =]
lemma DTAPState.completeCase_busyCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).busyCases = s.busyCases.erase b.taskCase := (rfl)

@[simp, grind =]
lemma DTAPState.completeCase_assignments [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).assignments = s.assignments \ {b} := (rfl)

@[simp, grind =]
lemma DTAPState.completeCase_decisionStep [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).decisionStep = s.decisionStep := (rfl)

/-! ### 2. Timed Single-Step Transition Relation and Invariants -/

/-- Timed single-step transition relation `(τ, s_τ) → (τ', s_{τ'})` of a DTAP instance `P`,
collecting all six transition types of `\label{def:events}`. -/
inductive DTAPTransition [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
    (P : DTAPInstance M L) : ℝ → DTAPState M L → ℝ → DTAPState M L → Prop where
  /-- Arrival of a new case initialized at `P.startAct` with arrival timestamp `τ'`. -/
  | caseArrival {τ τ' : ℝ} {s : DTAPState M L} (c : DTAPCase L)
      (hτ : τ ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
      DTAPTransition P τ s τ' (s.caseArrival c)
  /-- Agent selection of a feasible `(resource, case)` assignment at fixed time `τ' = τ`. -/
  | planActivity {τ : ℝ} {s : DTAPState M L} (m : M) (c : DTAPCase L)
      (hfeas : s.IsFeasibleCaseAssignment P m c) :
      DTAPTransition P τ s τ (s.planActivity m c)
  /-- Creation of assignment tuple `(m, c, τ_comp)` in `B_τ` at fixed time `τ' = τ`. -/
  | startActivity {τ : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (hm : b.resource ∈ s.busyResources) (hc : b.taskCase ∈ s.busyCases)
      (hcomp : τ ≤ b.completionTime) :
      DTAPTransition P τ s τ (s.startActivity b)
  /-- Completion of `b ∈ B_τ` transitioning to a non-terminal next activity `l' ≠ P.endAct`. -/
  | completeActivity {τ τ' : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (retainResource : Bool) (l' : L)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (htime : b.completionTime = τ')
      (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support) (hne : l' ≠ P.endAct) :
      DTAPTransition P τ s τ' (s.completeActivity b retainResource l')
  /-- Hourly/periodic resource-calendar update adjusting `M^a` disjointly from `M^b`. -/
  | scheduleResources {τ τ' : ℝ} {s : DTAPState M L} (M_new : Set M)
      (hτ : τ ≤ τ') (hdisj : Disjoint M_new s.busyResources) :
      DTAPTransition P τ s τ' (s.scheduleResources M_new)
  /-- Completion of `b ∈ B_τ` reaching `P.endAct` and removing `b.taskCase` from the system. -/
  | completeCase {τ τ' : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (retainResource : Bool)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (htime : b.completionTime = τ')
      (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
      DTAPTransition P τ s τ' (s.completeCase b retainResource)

/-- Every `DTAPTransition` advances simulation time monotonically (`τ ≤ τ'`). -/
theorem DTAPTransition.time_le [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
    {P : DTAPInstance M L} {τ τ' : ℝ} {s s' : DTAPState M L}
    (htr : DTAPTransition P τ s τ' s') : τ ≤ τ' := by
  cases htr with
  | caseArrival _ hτ _ _ => exact hτ
  | planActivity _ _ _ => exact le_rfl
  | startActivity _ _ _ _ => exact le_rfl
  | completeActivity _ _ _ hτ _ _ _ _ => exact hτ
  | scheduleResources _ hτ _ => exact hτ
  | completeCase _ _ hτ _ _ _ => exact hτ

/-- `Case Arrival` increments the active-plus-busy case count `|C^a| + |C^b|` by `1`. -/
theorem DTAPState.systemCaseCount_caseArrival (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).systemCaseCount = s.systemCaseCount + 1 := by
  simp [DTAPState.systemCaseCount_apply, DTAPState.caseArrival]
  omega

/-- `Plan Activity` preserves the total active-plus-busy case count `|C^a| + |C^b|` whenever
`c ∈ C^a_τ`. -/
theorem DTAPState.systemCaseCount_planActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} {c : DTAPCase L} (m : M) (hc : c ∈ s.activeCases) :
    (s.planActivity m c).systemCaseCount = s.systemCaseCount := by
  simp only [DTAPState.systemCaseCount_apply, DTAPState.planActivity, Multiset.card_cons]
  have hcard : Multiset.card (s.activeCases.erase c) + 1 = Multiset.card s.activeCases := by
    rw [← Multiset.card_cons, Multiset.cons_erase hc]
  omega

/-- `Start Activity` preserves the total active-plus-busy case count `|C^a| + |C^b|`. -/
theorem DTAPState.systemCaseCount_startActivity (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).systemCaseCount = s.systemCaseCount := by
  simp [DTAPState.systemCaseCount_apply]

/-- Non-terminal `Complete Activity` preserves `|C^a| + |C^b|` whenever `b.taskCase ∈ C^b_τ`. -/
theorem DTAPState.systemCaseCount_completeActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} {b : DTAPAssignment M L} (retainResource : Bool) (l' : L)
    (hc : b.taskCase ∈ s.busyCases) :
    (s.completeActivity b retainResource l').systemCaseCount = s.systemCaseCount := by
  simp only [DTAPState.systemCaseCount_apply, DTAPState.completeActivity, Multiset.card_cons]
  have hcard : Multiset.card (s.busyCases.erase b.taskCase) + 1 = Multiset.card s.busyCases := by
    rw [← Multiset.card_cons, Multiset.cons_erase hc]
  omega

/-- `Schedule Resources` preserves the total active-plus-busy case count `|C^a| + |C^b|`. -/
theorem DTAPState.systemCaseCount_scheduleResources (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).systemCaseCount = s.systemCaseCount := by
  simp [DTAPState.systemCaseCount_apply]

/-- `Complete Case` decrements `|C^a| + |C^b|` by `1` whenever `b.taskCase ∈ C^b_τ`. -/
theorem DTAPState.systemCaseCount_completeCase [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} {b : DTAPAssignment M L} (retainResource : Bool)
    (hc : b.taskCase ∈ s.busyCases) :
    (s.completeCase b retainResource).systemCaseCount + 1 = s.systemCaseCount := by
  simp only [DTAPState.systemCaseCount_apply, DTAPState.completeCase]
  have hcard : Multiset.card (s.busyCases.erase b.taskCase) + 1 = Multiset.card s.busyCases := by
    rw [← Multiset.card_cons, Multiset.cons_erase hc]
  omega

/-- `Case Arrival` preserves structural state well-formedness `DTAPState.WellFormed`. -/
theorem DTAPState.WellFormed.caseArrival {s : DTAPState M L} (hs : s.WellFormed)
    (c : DTAPCase L) : (s.caseArrival c).WellFormed where
  disjoint_resources := hs.disjoint_resources
  assignment_resource_mem := hs.assignment_resource_mem
  assignment_case_mem := hs.assignment_case_mem

/-- `Plan Activity` preserves structural state well-formedness `DTAPState.WellFormed`. -/
theorem DTAPState.WellFormed.planActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} (hs : s.WellFormed) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).WellFormed where
  disjoint_resources := by
    rw [Set.disjoint_left]
    rintro x ⟨hxA, hxne⟩ (hxB | rfl)
    · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB
    · exact hxne rfl
  assignment_resource_mem := fun b hb ↦ Or.inl (hs.assignment_resource_mem b hb)
  assignment_case_mem := fun b hb ↦ Multiset.mem_cons_of_mem (hs.assignment_case_mem b hb)

/-- `Start Activity` preserves structural state well-formedness `DTAPState.WellFormed`. -/
theorem DTAPState.WellFormed.startActivity
    {s : DTAPState M L} (hs : s.WellFormed) {b : DTAPAssignment M L}
    (hm : b.resource ∈ s.busyResources) (hc : b.taskCase ∈ s.busyCases) :
    (s.startActivity b).WellFormed where
  disjoint_resources := hs.disjoint_resources
  assignment_resource_mem := by
    rintro b' (hb' | rfl)
    · exact hs.assignment_resource_mem b' hb'
    · exact hm
  assignment_case_mem := by
    rintro b' (hb' | rfl)
    · exact hs.assignment_case_mem b' hb'
    · exact hc

/-- `Schedule Resources` preserves `DTAPState.WellFormed` whenever `Disjoint M_new s.busyResources`.
-/
theorem DTAPState.WellFormed.scheduleResources
    {s : DTAPState M L} (hs : s.WellFormed) {M_new : Set M}
    (hdisj : Disjoint M_new s.busyResources) :
    (s.scheduleResources M_new).WellFormed where
  disjoint_resources := hdisj
  assignment_resource_mem := hs.assignment_resource_mem
  assignment_case_mem := hs.assignment_case_mem

/-- `Complete Activity` preserves `DTAPState.WellFormed` when no remaining assignment in `B_τ \ {b}`
aliases `b.resource` or `b.taskCase`. -/
theorem DTAPState.WellFormed.completeActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} (hs : s.WellFormed) {b : DTAPAssignment M L}
    (retainResource : Bool) (l' : L)
    (hres : ∀ b' ∈ s.assignments, b' ≠ b → b'.resource ≠ b.resource)
    (hcase : ∀ b' ∈ s.assignments, b' ≠ b → b'.taskCase ≠ b.taskCase) :
    (s.completeActivity b retainResource l').WellFormed where
  disjoint_resources := by
    rw [DTAPState.completeActivity_activeResources, DTAPState.completeActivity_busyResources,
      Set.disjoint_left]
    intro x hxA hxB
    split_ifs at hxA with hret
    · rcases hxA with hxA | rfl
      · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
      · exact hxB.2 rfl
    · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
  assignment_resource_mem := fun b' hb' ↦
    ⟨hs.assignment_resource_mem b' hb'.1, hres b' hb'.1 hb'.2⟩
  assignment_case_mem := fun b' hb' ↦
    (Multiset.mem_erase_of_ne (hcase b' hb'.1 hb'.2)).mpr (hs.assignment_case_mem b' hb'.1)

/-- `Complete Case` preserves `DTAPState.WellFormed` when no remaining assignment in `B_τ \ {b}`
aliases `b.resource` or `b.taskCase`. -/
theorem DTAPState.WellFormed.completeCase [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} (hs : s.WellFormed) {b : DTAPAssignment M L} (retainResource : Bool)
    (hres : ∀ b' ∈ s.assignments, b' ≠ b → b'.resource ≠ b.resource)
    (hcase : ∀ b' ∈ s.assignments, b' ≠ b → b'.taskCase ≠ b.taskCase) :
    (s.completeCase b retainResource).WellFormed where
  disjoint_resources := by
    rw [DTAPState.completeCase_activeResources, DTAPState.completeCase_busyResources,
      Set.disjoint_left]
    intro x hxA hxB
    split_ifs at hxA with hret
    · rcases hxA with hxA | rfl
      · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
      · exact hxB.2 rfl
    · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
  assignment_resource_mem := fun b' hb' ↦
    ⟨hs.assignment_resource_mem b' hb'.1, hres b' hb'.1 hb'.2⟩
  assignment_case_mem := fun b' hb' ↦
    (Multiset.mem_erase_of_ne (hcase b' hb'.1 hb'.2)).mpr (hs.assignment_case_mem b' hb'.1)

end DTAPTransitions

end Papers.arxiv_2504_19933
