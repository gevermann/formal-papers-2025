module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Danilov, "On the existence of stable
   contract systems", arXiv:2505.12721 (v1), https://arxiv.org/abs/2505.12721. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_12721/README.md.
-/

public import PaperLib.Order.PartialOrder.ChoiceFunction.SetPlott

import Mathlib.Order.Preorder.Finite

/-!
# Contract Systems, Fleiner's Two-Agent Reduction, and Classical Matchings

This module formalizes the foundational definitions of stable contract systems (two-agent,
multi-agent bipartite, and classical linear-order matching) and Fleiner's two-agent reduction via
aggregated Plott choice functions, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_12721.IsAcceptable`, `Papers.arxiv_2505_12721.IsUnblocked`,
  `Papers.arxiv_2505_12721.IsStable`: two-agent contract system acceptability, unblockedness,
  and stability.
- `Papers.arxiv_2505_12721.agentContracts`, `Papers.arxiv_2505_12721.IsMultiAcceptable`,
  `Papers.arxiv_2505_12721.IsMultiUnblocked`, `Papers.arxiv_2505_12721.IsMultiStable`:
  multi-agent bipartite contract systems and stability.
- `Papers.arxiv_2505_12721.aggChoice`, `Papers.arxiv_2505_12721.liftFiberChoice`,
  `Papers.arxiv_2505_12721.fiberChoice`: Fleiner's two-agent choice aggregation (from ambient
  operators and from per-agent fiber choice functions) with Plott preservation and stability
  equivalence (`isMultiStable_iff_isStable_aggChoice`).
- `Papers.arxiv_2505_12721.IsClassicalMatching`,
  `Papers.arxiv_2505_12721.IsClassicalBlocking`, `Papers.arxiv_2505_12721.IsClassicalStable`:
  classical bipartite matching stability under per-agent linear orders, singleton-or-empty maximal
  fiber choice, and equivalence with two-agent fiber-choice stability
  (`isClassicalStable_iff_isStable_fiberChoice_maximalChoice`).

## Source correspondence

- `main.tex` (`arXiv:2505.12721v1`, Sections 1–2):
  - Section 2 (`main.tex:73–79`, Definition S1–S2): `IsAcceptable`, `IsUnblocked`, `IsStable`.
  - Section 2 (`main.tex:65–73`, multi-agent network & Fleiner reduction): `agentContracts`,
    `IsMultiAcceptable`, `IsMultiUnblocked`, `IsMultiStable`, `aggChoice`, `liftFiberChoice`,
    `fiberChoice`, `isChoiceFun_aggChoice`, `isConsistent_aggChoice`, `isSubstitutable_aggChoice`,
    `isPlott_aggChoice`, `isChoiceFun_fiberChoice`, `isConsistent_fiberChoice`,
    `isSubstitutable_fiberChoice`, `isPlott_fiberChoice`, `isMultiStable_iff_isStable_aggChoice`.
  - Sections 1–2 (`main.tex:25–27, 63`, classical bipartite matching): `IsClassicalMatching`,
    `IsClassicalBlocking`, `IsClassicalStable`, `maximalChoice_fiber_eq_singleton_or_empty`,
    `maximalChoice_fiber_eq_singleton_or_empty_of_finite`,
    `isClassicalStable_iff_isStable_fiberChoice_maximalChoice`,
    `isPlott_fiberChoice_maximalChoice`, `isPlott_fiberChoice_maximalChoice_of_finite`.
-/

public section

namespace Papers.arxiv_2505_12721

open PaperLib.Order.SetChoice

/-! ### Two-Agent Contract Systems -/

section TwoAgent

variable {E : Type*}

/-- A contract system `S : Set E` is *acceptable* for `C : Set E → Set E` when `C S = S`. -/
def IsAcceptable (C : Set E → Set E) (S : Set E) : Prop := C S = S

/-- Definitional equality for `IsAcceptable`. -/
lemma isAcceptable_def (C : Set E → Set E) (S : Set E) :
    IsAcceptable C S = (C S = S) := by rfl

/-- Characterization of `IsAcceptable`. -/
@[simp, grind =]
lemma isAcceptable_iff {C : Set E → Set E} {S : Set E} : IsAcceptable C S ↔ C S = S := Iff.rfl

/-- Projection from `IsAcceptable C S` to `C S = S`. -/
lemma IsAcceptable.eq {C : Set E → Set E} {S : Set E} (h : IsAcceptable C S) : C S = S := h

/-- The empty contract system is acceptable for any choice function. -/
lemma isAcceptable_empty {C : Set E → Set E} (hC : IsChoiceFun C) : IsAcceptable C ∅ :=
  hC.apply_empty

/-- A contract system `S : Set E` is *unblocked* for `(F, W)` if every contract `e` chosen by
both `F` and `W` from `insert e S` already belongs to `S`. -/
def IsUnblocked (F W : Set E → Set E) (S : Set E) : Prop :=
  ∀ e : E, e ∈ F (insert e S) → e ∈ W (insert e S) → e ∈ S

/-- Definitional equality for `IsUnblocked`. -/
lemma isUnblocked_def (F W : Set E → Set E) (S : Set E) :
    IsUnblocked F W S = ∀ e : E, e ∈ F (insert e S) → e ∈ W (insert e S) → e ∈ S := by rfl

/-- Characterization of `IsUnblocked`. -/
lemma isUnblocked_iff {F W : Set E → Set E} {S : Set E} :
    IsUnblocked F W S ↔ ∀ e : E, e ∈ F (insert e S) → e ∈ W (insert e S) → e ∈ S := Iff.rfl

/-- Projection from `IsUnblocked`: a mutually chosen contract lies in `S`. -/
lemma IsUnblocked.mem_of_mem {F W : Set E → Set E} {S : Set E} (h : IsUnblocked F W S) {e : E}
    (hF : e ∈ F (insert e S)) (hW : e ∈ W (insert e S)) : e ∈ S := h e hF hW

/-- Symmetry of unblockedness in the two choice operators. -/
lemma IsUnblocked.symm {F W : Set E → Set E} {S : Set E} (h : IsUnblocked F W S) :
    IsUnblocked W F S := fun e hW hF ↦ h e hF hW

/-- Unblockedness is symmetric in `F` and `W`. -/
lemma isUnblocked_comm {F W : Set E → Set E} {S : Set E} :
    IsUnblocked F W S ↔ IsUnblocked W F S := ⟨IsUnblocked.symm, IsUnblocked.symm⟩

/-- A contract system `S : Set E` is *stable* for `(F, W)` if it is acceptable for both `F` and
`W` and unblocked with respect to `(F, W)`. -/
def IsStable (F W : Set E → Set E) (S : Set E) : Prop :=
  IsAcceptable F S ∧ IsAcceptable W S ∧ IsUnblocked F W S

/-- Definitional equality for `IsStable`. -/
lemma isStable_def (F W : Set E → Set E) (S : Set E) :
    IsStable F W S = (IsAcceptable F S ∧ IsAcceptable W S ∧ IsUnblocked F W S) := by rfl

/-- Characterization of `IsStable`. -/
@[simp, grind =]
lemma isStable_iff {F W : Set E → Set E} {S : Set E} :
    IsStable F W S ↔ IsAcceptable F S ∧ IsAcceptable W S ∧ IsUnblocked F W S := Iff.rfl

/-- Projection from `IsStable` to firm acceptability. -/
lemma IsStable.acceptable_firm {F W : Set E → Set E} {S : Set E} (h : IsStable F W S) :
    IsAcceptable F S := h.1

/-- Projection from `IsStable` to worker acceptability. -/
lemma IsStable.acceptable_worker {F W : Set E → Set E} {S : Set E} (h : IsStable F W S) :
    IsAcceptable W S := h.2.1

/-- Projection from `IsStable` to unblockedness. -/
lemma IsStable.unblocked {F W : Set E → Set E} {S : Set E} (h : IsStable F W S) :
    IsUnblocked F W S := h.2.2

/-- Two-agent stability is symmetric in `F` and `W`. -/
lemma isStable_comm {F W : Set E → Set E} {S : Set E} : IsStable F W S ↔ IsStable W F S :=
  ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩

end TwoAgent

/-! ### Multi-Agent Bipartite Contract Network and Fleiner's Reduction -/

section MultiAgent

/-- The set of contracts incident to agent `v : V` under endpoint assignment `agent : E → V`. -/
def agentContracts {V E : Type*} (agent : E → V) (v : V) : Set E := {e : E | agent e = v}

/-- Definitional equality for `agentContracts`. -/
lemma agentContracts_def {V E : Type*} (agent : E → V) (v : V) :
    agentContracts agent v = {e : E | agent e = v} := by rfl

/-- Membership characterization for `agentContracts`. -/
@[simp, grind =]
lemma mem_agentContracts_iff {V E : Type*} {agent : E → V} {v : V} {e : E} :
    e ∈ agentContracts agent v ↔ agent e = v := Iff.rfl

/-- Every contract belongs to the incident contract set of its own endpoint. -/
lemma mem_agentContracts_self {V E : Type*} (agent : E → V) (e : E) :
    e ∈ agentContracts agent (agent e) := mem_agentContracts_iff.mpr rfl

/-- Distinct agents have disjoint sets of incident contracts. -/
lemma disjoint_agentContracts {V E : Type*} (agent : E → V) {v₁ v₂ : V} (hne : v₁ ≠ v₂) :
    Disjoint (agentContracts agent v₁) (agentContracts agent v₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The contract sets `agentContracts agent v` cover `E`. -/
lemma iUnion_agentContracts {V E : Type*} (agent : E → V) :
    (⋃ v : V, agentContracts agent v) = Set.univ := by
  ext e; simp

/-- Inserting `e` into `S ∩ agentContracts agent (agent e)` equals intersecting `insert e S` with
`agentContracts agent (agent e)`. -/
lemma insert_inter_agentContracts_eq {V E : Type*} (agent : E → V) (S : Set E) (e : E) :
    insert e (S ∩ agentContracts agent (agent e)) =
      insert e S ∩ agentContracts agent (agent e) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_inter_iff, mem_agentContracts_iff]
  constructor
  · rintro (rfl | ⟨hxS, hxa⟩)
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨Or.inr hxS, hxa⟩
  · rintro ⟨rfl | hxS, hxa⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxS, hxa⟩

/-- A contract system `S : Set E` is *multi-agent acceptable* if every firm `f` and worker `w`
accepts its local slice `S ∩ agentContracts _ _`. -/
def IsMultiAcceptable {F_id W_id E : Type*} (Cf : F_id → Set E → Set E)
    (Cw : W_id → Set E → Set E) (firm : E → F_id) (worker : E → W_id) (S : Set E) : Prop :=
  (∀ f, Cf f (S ∩ agentContracts firm f) = S ∩ agentContracts firm f) ∧
    (∀ w, Cw w (S ∩ agentContracts worker w) = S ∩ agentContracts worker w)

/-- Definitional equality for `IsMultiAcceptable`. -/
lemma isMultiAcceptable_def {F_id W_id E : Type*} (Cf : F_id → Set E → Set E)
    (Cw : W_id → Set E → Set E) (firm : E → F_id) (worker : E → W_id) (S : Set E) :
    IsMultiAcceptable Cf Cw firm worker S =
      ((∀ f, Cf f (S ∩ agentContracts firm f) = S ∩ agentContracts firm f) ∧
        (∀ w, Cw w (S ∩ agentContracts worker w) = S ∩ agentContracts worker w)) := by rfl

/-- Characterization of `IsMultiAcceptable`. -/
lemma isMultiAcceptable_iff {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E} :
    IsMultiAcceptable Cf Cw firm worker S ↔
      (∀ f, Cf f (S ∩ agentContracts firm f) = S ∩ agentContracts firm f) ∧
        (∀ w, Cw w (S ∩ agentContracts worker w) = S ∩ agentContracts worker w) := Iff.rfl

/-- Projection from `IsMultiAcceptable` to firm-wise acceptability. -/
lemma IsMultiAcceptable.firm_eq {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E}
    (h : IsMultiAcceptable Cf Cw firm worker S) (f : F_id) :
    Cf f (S ∩ agentContracts firm f) = S ∩ agentContracts firm f := h.1 f

/-- Projection from `IsMultiAcceptable` to worker-wise acceptability. -/
lemma IsMultiAcceptable.worker_eq {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E}
    (h : IsMultiAcceptable Cf Cw firm worker S) (w : W_id) :
    Cw w (S ∩ agentContracts worker w) = S ∩ agentContracts worker w := h.2 w

/-- A contract system `S : Set E` is *multi-agent unblocked* if every contract `e` chosen by its
firm and worker from `insert e (S ∩ agentContracts _ _)` already belongs to `S`. -/
def IsMultiUnblocked {F_id W_id E : Type*} (Cf : F_id → Set E → Set E)
    (Cw : W_id → Set E → Set E) (firm : E → F_id) (worker : E → W_id) (S : Set E) : Prop :=
  ∀ e : E,
    e ∈ Cf (firm e) (insert e (S ∩ agentContracts firm (firm e))) →
    e ∈ Cw (worker e) (insert e (S ∩ agentContracts worker (worker e))) →
    e ∈ S

/-- Definitional equality for `IsMultiUnblocked`. -/
lemma isMultiUnblocked_def {F_id W_id E : Type*} (Cf : F_id → Set E → Set E)
    (Cw : W_id → Set E → Set E) (firm : E → F_id) (worker : E → W_id) (S : Set E) :
    IsMultiUnblocked Cf Cw firm worker S =
      (∀ e : E,
        e ∈ Cf (firm e) (insert e (S ∩ agentContracts firm (firm e))) →
        e ∈ Cw (worker e) (insert e (S ∩ agentContracts worker (worker e))) →
        e ∈ S) := by rfl

/-- Characterization of `IsMultiUnblocked`. -/
lemma isMultiUnblocked_iff {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E} :
    IsMultiUnblocked Cf Cw firm worker S ↔
      ∀ e : E,
        e ∈ Cf (firm e) (insert e (S ∩ agentContracts firm (firm e))) →
        e ∈ Cw (worker e) (insert e (S ∩ agentContracts worker (worker e))) →
        e ∈ S := Iff.rfl

/-- Projection from `IsMultiUnblocked`: any mutually desired contract belongs to `S`. -/
lemma IsMultiUnblocked.mem_of_mem {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E}
    (h : IsMultiUnblocked Cf Cw firm worker S) {e : E}
    (hF : e ∈ Cf (firm e) (insert e (S ∩ agentContracts firm (firm e))))
    (hW : e ∈ Cw (worker e) (insert e (S ∩ agentContracts worker (worker e)))) : e ∈ S :=
  h e hF hW

/-- A contract system `S : Set E` is *multi-agent stable* if it is multi-agent acceptable and
multi-agent unblocked. -/
def IsMultiStable {F_id W_id E : Type*} (Cf : F_id → Set E → Set E)
    (Cw : W_id → Set E → Set E) (firm : E → F_id) (worker : E → W_id) (S : Set E) : Prop :=
  IsMultiAcceptable Cf Cw firm worker S ∧ IsMultiUnblocked Cf Cw firm worker S

/-- Definitional equality for `IsMultiStable`. -/
lemma isMultiStable_def {F_id W_id E : Type*} (Cf : F_id → Set E → Set E)
    (Cw : W_id → Set E → Set E) (firm : E → F_id) (worker : E → W_id) (S : Set E) :
    IsMultiStable Cf Cw firm worker S =
      (IsMultiAcceptable Cf Cw firm worker S ∧ IsMultiUnblocked Cf Cw firm worker S) := by rfl

/-- Characterization of `IsMultiStable`. -/
@[simp, grind =]
lemma isMultiStable_iff {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E} :
    IsMultiStable Cf Cw firm worker S ↔
      IsMultiAcceptable Cf Cw firm worker S ∧ IsMultiUnblocked Cf Cw firm worker S := Iff.rfl

/-- Projection from `IsMultiStable` to multi-agent acceptability. -/
lemma IsMultiStable.acceptable {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E}
    (h : IsMultiStable Cf Cw firm worker S) : IsMultiAcceptable Cf Cw firm worker S := h.1

/-- Projection from `IsMultiStable` to multi-agent unblockedness. -/
lemma IsMultiStable.unblocked {F_id W_id E : Type*} {Cf : F_id → Set E → Set E}
    {Cw : W_id → Set E → Set E} {firm : E → F_id} {worker : E → W_id} {S : Set E}
    (h : IsMultiStable Cf Cw firm worker S) : IsMultiUnblocked Cf Cw firm worker S := h.2

/-- Fleiner's aggregated choice operator on `Set E` induced by per-agent choice operators
`C : V → Set E → Set E`. -/
def aggChoice {V E : Type*} (agent : E → V) (C : V → Set E → Set E) (A : Set E) : Set E :=
  {e : E | e ∈ C (agent e) (A ∩ agentContracts agent (agent e))}

/-- Definitional equality for `aggChoice`. -/
lemma aggChoice_def {V E : Type*} (agent : E → V) (C : V → Set E → Set E) (A : Set E) :
    aggChoice agent C A = {e : E | e ∈ C (agent e) (A ∩ agentContracts agent (agent e))} := by
  rfl

/-- Membership characterization for `aggChoice`. -/
@[simp, grind =]
lemma mem_aggChoice_iff {V E : Type*} {agent : E → V} {C : V → Set E → Set E} {A : Set E}
    {e : E} :
    e ∈ aggChoice agent C A ↔ e ∈ C (agent e) (A ∩ agentContracts agent (agent e)) := Iff.rfl

/-- Intersecting `aggChoice agent C A` with `agentContracts agent v` recovers
`C v (A ∩ agentContracts agent v)` when each `C v` is a choice function. -/
lemma aggChoice_inter_agentContracts {V E : Type*} {agent : E → V} {C : V → Set E → Set E}
    (hC : ∀ v, IsChoiceFun (C v)) (A : Set E) (v : V) :
    aggChoice agent C A ∩ agentContracts agent v = C v (A ∩ agentContracts agent v) := by
  ext e
  simp only [Set.mem_inter_iff, mem_aggChoice_iff, mem_agentContracts_iff]
  constructor
  · rintro ⟨heC, rfl⟩
    exact heC
  · intro heC
    have hev : agent e = v := ((hC v).mem heC).2
    exact ⟨hev.symm ▸ heC, hev⟩

/-- Aggregation preserves the choice-function property. -/
theorem isChoiceFun_aggChoice {V E : Type*} (agent : E → V) {C : V → Set E → Set E}
    (hC : ∀ v, IsChoiceFun (C v)) : IsChoiceFun (aggChoice agent C) :=
  isChoiceFun_iff.mpr fun _ e he ↦ ((hC (agent e)).mem (mem_aggChoice_iff.mp he)).1

/-- Aggregation preserves substitutability. -/
theorem isSubstitutable_aggChoice {V E : Type*} (agent : E → V) {C : V → Set E → Set E}
    (hC : ∀ v, IsSubstitutable (C v)) : IsSubstitutable (aggChoice agent C) := by
  rw [isSubstitutable_iff]
  intro A B hAB e ⟨heB, heA⟩
  have hsub : A ∩ agentContracts agent (agent e) ⊆ B ∩ agentContracts agent (agent e) :=
    Set.inter_subset_inter_left _ hAB
  exact (hC (agent e)).mem_of_mem_of_subset hsub heB ⟨heA, rfl⟩

/-- Aggregation preserves consistency whenever every component operator is a consistent choice
function. -/
theorem isConsistent_aggChoice {V E : Type*} (agent : E → V) {C : V → Set E → Set E}
    (hCc : ∀ v, IsChoiceFun (C v)) (hCo : ∀ v, IsConsistent (C v)) :
    IsConsistent (aggChoice agent C) := by
  rw [isConsistent_iff]
  intro A B hAB hBA
  ext e
  simp only [mem_aggChoice_iff]
  have hCA_sub : C (agent e) (A ∩ agentContracts agent (agent e)) ⊆
      B ∩ agentContracts agent (agent e) := by
    intro x hx
    have hxA : x ∈ A ∩ agentContracts agent (agent e) := (hCc (agent e)).mem hx
    have hx_agg : x ∈ aggChoice agent C A := by
      rw [mem_aggChoice_iff]
      have hax : agent x = agent e := hxA.2
      exact hax.symm ▸ hx
    exact ⟨hAB hx_agg, hxA.2⟩
  have hBA_sub : B ∩ agentContracts agent (agent e) ⊆ A ∩ agentContracts agent (agent e) :=
    Set.inter_subset_inter_left _ hBA
  rw [(hCo (agent e)).eq_of_subset hCA_sub hBA_sub]

/-- Aggregation preserves the Plott property. -/
theorem isPlott_aggChoice {V E : Type*} (agent : E → V) {C : V → Set E → Set E}
    (hC : ∀ v, IsPlott (C v)) : IsPlott (aggChoice agent C) :=
  isPlott_iff.mpr
    ⟨isChoiceFun_aggChoice agent fun v ↦ (hC v).isChoiceFun,
      isConsistent_aggChoice agent (fun v ↦ (hC v).isChoiceFun) (fun v ↦ (hC v).isConsistent),
      isSubstitutable_aggChoice agent fun v ↦ (hC v).isSubstitutable⟩

/-- Multi-agent acceptability is equivalent to two-agent acceptability for the aggregated choice
operators whenever all agents use choice functions. -/
theorem isMultiAcceptable_iff_isAcceptable_aggChoice {F_id W_id E : Type*}
    {Cf : F_id → Set E → Set E} {Cw : W_id → Set E → Set E}
    (hCf : ∀ f, IsChoiceFun (Cf f)) (hCw : ∀ w, IsChoiceFun (Cw w))
    (firm : E → F_id) (worker : E → W_id) (S : Set E) :
    IsMultiAcceptable Cf Cw firm worker S ↔
      IsAcceptable (aggChoice firm Cf) S ∧ IsAcceptable (aggChoice worker Cw) S := by
  rw [isMultiAcceptable_iff, isAcceptable_iff, isAcceptable_iff]
  constructor
  · rintro ⟨hf, hw⟩
    refine ⟨?_, ?_⟩ <;> ext e <;> simp only [mem_aggChoice_iff]
    · rw [hf (firm e), Set.mem_inter_iff, mem_agentContracts_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
    · rw [hw (worker e), Set.mem_inter_iff, mem_agentContracts_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩
  · rintro ⟨hf, hw⟩
    refine ⟨fun f ↦ ?_, fun w ↦ ?_⟩
    · rw [← aggChoice_inter_agentContracts hCf S f, hf]
    · rw [← aggChoice_inter_agentContracts hCw S w, hw]

/-- Multi-agent unblockedness equals two-agent unblockedness for the aggregated choice
operators. -/
theorem isMultiUnblocked_iff_isUnblocked_aggChoice {F_id W_id E : Type*}
    (Cf : F_id → Set E → Set E) (Cw : W_id → Set E → Set E)
    (firm : E → F_id) (worker : E → W_id) (S : Set E) :
    IsMultiUnblocked Cf Cw firm worker S ↔
      IsUnblocked (aggChoice firm Cf) (aggChoice worker Cw) S := by
  simp only [isMultiUnblocked_iff, isUnblocked_iff, mem_aggChoice_iff,
    ← insert_inter_agentContracts_eq]

/-- Fleiner's reduction equivalence: a contract system is multi-agent stable if and only if it is
two-agent stable with respect to the aggregated firm and worker choice operators. -/
theorem isMultiStable_iff_isStable_aggChoice {F_id W_id E : Type*}
    {Cf : F_id → Set E → Set E} {Cw : W_id → Set E → Set E}
    (hCf : ∀ f, IsChoiceFun (Cf f)) (hCw : ∀ w, IsChoiceFun (Cw w))
    (firm : E → F_id) (worker : E → W_id) (S : Set E) :
    IsMultiStable Cf Cw firm worker S ↔
      IsStable (aggChoice firm Cf) (aggChoice worker Cw) S := by
  rw [isMultiStable_iff, isStable_iff,
    isMultiAcceptable_iff_isAcceptable_aggChoice hCf hCw firm worker S,
    isMultiUnblocked_iff_isUnblocked_aggChoice Cf Cw firm worker S, and_assoc]

/-- Lift a per-agent fiber choice operator on `{e : E // agent e = v}` to `Set E → Set E`. -/
def liftFiberChoice {V E : Type*} (agent : E → V)
    (C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v})
    (v : V) (A : Set E) : Set E :=
  Subtype.val '' C v {x | x.1 ∈ A}

/-- Definitional equality for `liftFiberChoice`. -/
lemma liftFiberChoice_def {V E : Type*} (agent : E → V)
    (C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v})
    (v : V) (A : Set E) :
    liftFiberChoice agent C v A = Subtype.val '' C v {x | x.1 ∈ A} := by
  rfl

/-- Membership characterization for `liftFiberChoice`. -/
@[simp, grind =]
lemma mem_liftFiberChoice_iff {V E : Type*} {agent : E → V}
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    {v : V} {A : Set E} {e : E} :
    e ∈ liftFiberChoice agent C v A ↔
      ∃ he : agent e = v, ⟨e, he⟩ ∈ C v {x | x.1 ∈ A} := by
  simp only [liftFiberChoice_def, Set.mem_image, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hmem, rfl⟩
    exact ⟨ha, hmem⟩
  · rintro ⟨he, hmem⟩
    exact ⟨e, he, hmem, rfl⟩

/-- Lifting a fiber choice function produces an ambient choice function. -/
theorem isChoiceFun_liftFiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsChoiceFun (C v)) (v : V) :
    IsChoiceFun (liftFiberChoice agent C v) := by
  rw [isChoiceFun_iff]
  intro A e he
  rcases mem_liftFiberChoice_iff.mp he with ⟨_, hmem⟩
  exact (hC v).mem hmem

/-- Lifting a substitutable fiber operator produces a substitutable ambient operator. -/
theorem isSubstitutable_liftFiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsSubstitutable (C v)) (v : V) :
    IsSubstitutable (liftFiberChoice agent C v) := by
  rw [isSubstitutable_iff]
  intro A B hAB e ⟨heB, heA⟩
  rcases mem_liftFiberChoice_iff.mp heB with ⟨hev, hmem⟩
  refine mem_liftFiberChoice_iff.mpr ⟨hev, ?_⟩
  have hsub : ({x : {e : E // agent e = v} | x.1 ∈ A}) ⊆ {x | x.1 ∈ B} :=
    fun _ hx ↦ hAB hx
  exact (hC v).mem_of_mem_of_subset hsub hmem heA

/-- Lifting a consistent fiber operator produces a consistent ambient operator. -/
theorem isConsistent_liftFiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsConsistent (C v)) (v : V) :
    IsConsistent (liftFiberChoice agent C v) := by
  rw [isConsistent_iff]
  intro A B hAB hBA
  have hsub1 : C v {x | x.1 ∈ A} ⊆ {x | x.1 ∈ B} := fun x hx ↦
    hAB (mem_liftFiberChoice_iff.mpr ⟨x.2, hx⟩)
  have hsub2 : ({x : {e : E // agent e = v} | x.1 ∈ B}) ⊆ {x | x.1 ∈ A} :=
    fun _ hx ↦ hBA hx
  rw [liftFiberChoice_def, liftFiberChoice_def, (hC v).eq_of_subset hsub1 hsub2]

/-- Lifting a fiber Plott function produces an ambient Plott function. -/
theorem isPlott_liftFiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsPlott (C v)) (v : V) :
    IsPlott (liftFiberChoice agent C v) :=
  isPlott_iff.mpr
    ⟨isChoiceFun_liftFiberChoice agent (fun u ↦ (hC u).isChoiceFun) v,
      isConsistent_liftFiberChoice agent (fun u ↦ (hC u).isConsistent) v,
      isSubstitutable_liftFiberChoice agent (fun u ↦ (hC u).isSubstitutable) v⟩

/-- Aggregated choice operator on `Set E` induced directly by per-agent choice functions on the
fibers `{e : E // agent e = v}`. -/
def fiberChoice {V E : Type*} (agent : E → V)
    (C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v})
    (A : Set E) : Set E :=
  {e : E | ⟨e, rfl⟩ ∈ C (agent e) {x | x.1 ∈ A}}

/-- Definitional equality for `fiberChoice`. -/
lemma fiberChoice_def {V E : Type*} (agent : E → V)
    (C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v})
    (A : Set E) :
    fiberChoice agent C A = {e : E | ⟨e, rfl⟩ ∈ C (agent e) {x | x.1 ∈ A}} := by
  rfl

/-- Membership characterization for `fiberChoice`. -/
@[simp, grind =]
lemma mem_fiberChoice_iff {V E : Type*} {agent : E → V}
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    {A : Set E} {e : E} :
    e ∈ fiberChoice agent C A ↔ ⟨e, rfl⟩ ∈ C (agent e) {x | x.1 ∈ A} :=
  Iff.rfl

/-- `fiberChoice` equals `aggChoice` applied to `liftFiberChoice`. -/
lemma fiberChoice_eq_aggChoice {V E : Type*} (agent : E → V)
    (C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}) :
    fiberChoice agent C = aggChoice agent (liftFiberChoice agent C) := by
  ext A e
  rw [mem_fiberChoice_iff, mem_aggChoice_iff, mem_liftFiberChoice_iff]
  have hset : {x : {x : E // agent x = agent e} | x.1 ∈ A ∩ agentContracts agent (agent e)} =
      {x | x.1 ∈ A} := by
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2⟩⟩
  rw [hset]
  exact ⟨fun he ↦ ⟨rfl, he⟩, fun ⟨_, he⟩ ↦ he⟩

/-- Intersecting `fiberChoice agent C A` with `agentContracts agent v` gives `Subtype.val ''` of
the fiber choice when `C v` is a choice function. -/
lemma fiberChoice_inter_agentContracts {V E : Type*} {agent : E → V}
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsChoiceFun (C v)) (A : Set E) (v : V) :
    fiberChoice agent C A ∩ agentContracts agent v = Subtype.val '' C v {x | x.1 ∈ A} := by
  rw [fiberChoice_eq_aggChoice, aggChoice_inter_agentContracts
    (isChoiceFun_liftFiberChoice agent hC), liftFiberChoice_def]
  have hset : {x : {e : E // agent e = v} | x.1 ∈ A ∩ agentContracts agent v} =
      {x | x.1 ∈ A} := by
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2⟩⟩
  rw [hset]

/-- `fiberChoice` is a choice function when each fiber operator is a choice function. -/
theorem isChoiceFun_fiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsChoiceFun (C v)) : IsChoiceFun (fiberChoice agent C) := by
  rw [fiberChoice_eq_aggChoice]
  exact isChoiceFun_aggChoice agent (isChoiceFun_liftFiberChoice agent hC)

/-- `fiberChoice` is substitutable when each fiber operator is substitutable. -/
theorem isSubstitutable_fiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsSubstitutable (C v)) : IsSubstitutable (fiberChoice agent C) := by
  rw [fiberChoice_eq_aggChoice]
  exact isSubstitutable_aggChoice agent (isSubstitutable_liftFiberChoice agent hC)

/-- `fiberChoice` is consistent when each fiber operator is a consistent choice function. -/
theorem isConsistent_fiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hCc : ∀ v, IsChoiceFun (C v)) (hCo : ∀ v, IsConsistent (C v)) :
    IsConsistent (fiberChoice agent C) := by
  rw [fiberChoice_eq_aggChoice]
  exact isConsistent_aggChoice agent
    (isChoiceFun_liftFiberChoice agent hCc)
    (isConsistent_liftFiberChoice agent hCo)

/-- `fiberChoice` is a Plott function when every fiber choice operator is Plott. -/
theorem isPlott_fiberChoice {V E : Type*} (agent : E → V)
    {C : ∀ v : V, Set {e : E // agent e = v} → Set {e : E // agent e = v}}
    (hC : ∀ v, IsPlott (C v)) : IsPlott (fiberChoice agent C) := by
  rw [fiberChoice_eq_aggChoice]
  exact isPlott_aggChoice agent (isPlott_liftFiberChoice agent hC)

/-- Multi-agent stability for lifted fiber choice functions is equivalent to two-agent stability
for the corresponding fiber-choice operators. -/
theorem isMultiStable_liftFiberChoice_iff_isStable_fiberChoice {F_id W_id E : Type*}
    (firm : E → F_id) (worker : E → W_id)
    {Cf : ∀ f : F_id, Set {e : E // firm e = f} → Set {e : E // firm e = f}}
    {Cw : ∀ w : W_id, Set {e : E // worker e = w} → Set {e : E // worker e = w}}
    (hCf : ∀ f, IsChoiceFun (Cf f)) (hCw : ∀ w, IsChoiceFun (Cw w)) (S : Set E) :
    IsMultiStable (liftFiberChoice firm Cf) (liftFiberChoice worker Cw) firm worker S ↔
      IsStable (fiberChoice firm Cf) (fiberChoice worker Cw) S := by
  rw [fiberChoice_eq_aggChoice, fiberChoice_eq_aggChoice]
  exact isMultiStable_iff_isStable_aggChoice
    (isChoiceFun_liftFiberChoice firm hCf)
    (isChoiceFun_liftFiberChoice worker hCw)
    firm worker S

end MultiAgent

/-! ### Classical Bipartite Matching Specialization -/

section ClassicalMatching

/-- A contract system `S : Set E` is a *classical matching* if every firm and worker holds at
most one contract in `S`. -/
def IsClassicalMatching {F_id W_id E : Type*} (firm : E → F_id) (worker : E → W_id)
    (S : Set E) : Prop :=
  (∀ f, (S ∩ agentContracts firm f).Subsingleton) ∧
    (∀ w, (S ∩ agentContracts worker w).Subsingleton)

/-- Definitional equality for `IsClassicalMatching`. -/
lemma isClassicalMatching_def {F_id W_id E : Type*} (firm : E → F_id) (worker : E → W_id)
    (S : Set E) :
    IsClassicalMatching firm worker S =
      ((∀ f, (S ∩ agentContracts firm f).Subsingleton) ∧
        (∀ w, (S ∩ agentContracts worker w).Subsingleton)) := by rfl

/-- Characterization of `IsClassicalMatching`. -/
lemma isClassicalMatching_iff {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {S : Set E} :
    IsClassicalMatching firm worker S ↔
      (∀ f, (S ∩ agentContracts firm f).Subsingleton) ∧
        (∀ w, (S ∩ agentContracts worker w).Subsingleton) := Iff.rfl

/-- Projection from `IsClassicalMatching` to firm subsingletonicity. -/
lemma IsClassicalMatching.firm_subsingleton {F_id W_id E : Type*} {firm : E → F_id}
    {worker : E → W_id} {S : Set E} (h : IsClassicalMatching firm worker S) (f : F_id) :
    (S ∩ agentContracts firm f).Subsingleton := h.1 f

/-- Projection from `IsClassicalMatching` to worker subsingletonicity. -/
lemma IsClassicalMatching.worker_subsingleton {F_id W_id E : Type*} {firm : E → F_id}
    {worker : E → W_id} {S : Set E} (h : IsClassicalMatching firm worker S) (w : W_id) :
    (S ∩ agentContracts worker w).Subsingleton := h.2 w

/-- A contract `e : E` *classically blocks* `S : Set E` under per-agent linear orders `leF` and
`leW` if `e ∉ S` and both endpoints strictly prefer `e` to all their contracts in `S`. -/
def IsClassicalBlocking {F_id W_id E : Type*} (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w})
    (S : Set E) (e : E) : Prop :=
  e ∉ S ∧
    (∀ s : {x : E // firm x = firm e}, s.1 ∈ S → @LT.lt _ (leF (firm e)).toLT s ⟨e, rfl⟩) ∧
    (∀ t : {x : E // worker x = worker e}, t.1 ∈ S →
      @LT.lt _ (leW (worker e)).toLT t ⟨e, rfl⟩)

/-- Definitional equality for `IsClassicalBlocking`. -/
lemma isClassicalBlocking_def {F_id W_id E : Type*} (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w})
    (S : Set E) (e : E) :
    IsClassicalBlocking firm worker leF leW S e =
      (e ∉ S ∧
        (∀ s : {x : E // firm x = firm e}, s.1 ∈ S →
          @LT.lt _ (leF (firm e)).toLT s ⟨e, rfl⟩) ∧
        (∀ t : {x : E // worker x = worker e}, t.1 ∈ S →
          @LT.lt _ (leW (worker e)).toLT t ⟨e, rfl⟩)) := by rfl

/-- Characterization of `IsClassicalBlocking`. -/
lemma isClassicalBlocking_iff {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}}
    {S : Set E} {e : E} :
    IsClassicalBlocking firm worker leF leW S e ↔
      e ∉ S ∧
        (∀ s : {x : E // firm x = firm e}, s.1 ∈ S →
          @LT.lt _ (leF (firm e)).toLT s ⟨e, rfl⟩) ∧
        (∀ t : {x : E // worker x = worker e}, t.1 ∈ S →
          @LT.lt _ (leW (worker e)).toLT t ⟨e, rfl⟩) := Iff.rfl

/-- A classically blocking contract does not belong to `S`. -/
lemma IsClassicalBlocking.not_mem {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}}
    {S : Set E} {e : E} (h : IsClassicalBlocking firm worker leF leW S e) : e ∉ S := h.1

/-- Firm strict preference projection from `IsClassicalBlocking`. -/
lemma IsClassicalBlocking.firm_lt {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}}
    {S : Set E} {e : E} (h : IsClassicalBlocking firm worker leF leW S e)
    {s : {x : E // firm x = firm e}} (hs : s.1 ∈ S) :
    @LT.lt _ (leF (firm e)).toLT s ⟨e, rfl⟩ := h.2.1 s hs

/-- Worker strict preference projection from `IsClassicalBlocking`. -/
lemma IsClassicalBlocking.worker_lt {F_id W_id E : Type*} {firm : E → F_id}
    {worker : E → W_id} {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}}
    {S : Set E} {e : E} (h : IsClassicalBlocking firm worker leF leW S e)
    {t : {x : E // worker x = worker e}} (ht : t.1 ∈ S) :
    @LT.lt _ (leW (worker e)).toLT t ⟨e, rfl⟩ := h.2.2 t ht

/-- A contract system `S : Set E` is *classically stable* if it is a classical matching and
admits no classically blocking contract. -/
def IsClassicalStable {F_id W_id E : Type*} (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}) (S : Set E) : Prop :=
  IsClassicalMatching firm worker S ∧
    ∀ e : E, ¬ IsClassicalBlocking firm worker leF leW S e

/-- Definitional equality for `IsClassicalStable`. -/
lemma isClassicalStable_def {F_id W_id E : Type*} (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}) (S : Set E) :
    IsClassicalStable firm worker leF leW S =
      (IsClassicalMatching firm worker S ∧
        ∀ e : E, ¬ IsClassicalBlocking firm worker leF leW S e) := by rfl

/-- Characterization of `IsClassicalStable`. -/
@[simp, grind =]
lemma isClassicalStable_iff {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}} {S : Set E} :
    IsClassicalStable firm worker leF leW S ↔
      IsClassicalMatching firm worker S ∧
        ∀ e : E, ¬ IsClassicalBlocking firm worker leF leW S e := Iff.rfl

/-- Projection from `IsClassicalStable` to the matching condition. -/
lemma IsClassicalStable.matching {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}} {S : Set E}
    (h : IsClassicalStable firm worker leF leW S) : IsClassicalMatching firm worker S := h.1

/-- Projection from `IsClassicalStable` to absence of blocking contracts. -/
lemma IsClassicalStable.not_blocking {F_id W_id E : Type*} {firm : E → F_id} {worker : E → W_id}
    {leF : ∀ f : F_id, LinearOrder {e : E // firm e = f}}
    {leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}} {S : Set E}
    (h : IsClassicalStable firm worker leF leW S) (e : E) :
    ¬ IsClassicalBlocking firm worker leF leW S e := h.2 e

/-- On any linear order, `maximalChoice P A` has at most one element. -/
theorem subsingleton_maximalChoice (P : Type*) [LinearOrder P] (A : Set P) :
    (maximalChoice P A).Subsingleton := by
  intro x hx y hy
  rw [mem_maximalChoice_iff] at hx hy
  rcases le_total x y with hxy | hyx
  · exact le_antisymm hxy (hx.2 hy.1 hxy)
  · exact le_antisymm (hy.2 hx.1 hyx) hyx

/-- On a well-founded-above linear order, `maximalChoice P A` of any nonempty set is the singleton
of its maximum element. -/
theorem maximalChoice_eq_singleton_of_nonempty (P : Type*) [LinearOrder P] [WellFoundedGT P]
    {A : Set P} (hA : A.Nonempty) :
    ∃ m ∈ A, maximalChoice P A = {m} ∧ ∀ x ∈ A, x ≤ m := by
  rcases hA with ⟨x₀, hx₀⟩
  obtain ⟨m, _, hm⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ A) x₀ hx₀
  have hmax : ∀ x ∈ A, x ≤ m := fun x hx ↦ by
    rcases le_total x m with hxm | hmx
    · exact hxm
    · exact hm.2 hx hmx
  have hm_mem : m ∈ maximalChoice P A := mem_maximalChoice_iff.mpr hm
  refine ⟨m, hm.1, ?_, hmax⟩
  exact Set.Subset.antisymm (fun x hx ↦ subsingleton_maximalChoice P A hx hm_mem)
    (Set.singleton_subset_iff.mpr hm_mem)

/-- On a well-founded-above linear order, `fiberChoice` with `maximalChoice` on each fiber
`agentContracts agent v` is either empty or the singleton `{m.1}` of the maximum contract. -/
theorem maximalChoice_fiber_eq_singleton_or_empty {V E : Type*} (agent : E → V)
    (le : ∀ v : V, LinearOrder {e : E // agent e = v})
    (hWF : ∀ v : V, @WellFoundedGT {e : E // agent e = v} (le v).toLT)
    (A : Set E) (v : V) :
    (A ∩ agentContracts agent v = ∅ ∧
        fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) A ∩
          agentContracts agent v = ∅) ∨
      ∃ m : {e : E // agent e = v},
        m.1 ∈ A ∧
          fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) A ∩
            agentContracts agent v = {m.1} ∧
          ∀ x : {e : E // agent e = v}, x.1 ∈ A → (le v).le x m := by
  let _ := le v
  let _ := hWF v
  rw [fiberChoice_inter_agentContracts (fun u ↦ @isChoiceFun_maximalChoice _ (le u).toLE)]
  by_cases hne : ({x : {e : E // agent e = v} | x.1 ∈ A}).Nonempty
  · obtain ⟨m, hmA, hmeq, hmmax⟩ :=
      maximalChoice_eq_singleton_of_nonempty {e : E // agent e = v} hne
    refine Or.inr ⟨m, hmA, ?_, hmmax⟩
    rw [hmeq, Set.image_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine Or.inl ⟨?_, ?_⟩
    · ext e
      simp only [Set.mem_inter_iff, mem_agentContracts_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro heA hev
      have hmem : (⟨e, hev⟩ : {x : E // agent x = v}) ∈
          {x : {e : E // agent e = v} | x.1 ∈ A} := heA
      rw [hne] at hmem
      exact hmem
    · rw [hne, (@isChoiceFun_maximalChoice _ (le v).toLE).apply_empty, Set.image_empty]

/-- Finite version of `maximalChoice_fiber_eq_singleton_or_empty`. -/
theorem maximalChoice_fiber_eq_singleton_or_empty_of_finite {V E : Type*} [Finite E]
    (agent : E → V) (le : ∀ v : V, LinearOrder {e : E // agent e = v})
    (A : Set E) (v : V) :
    (A ∩ agentContracts agent v = ∅ ∧
        fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) A ∩
          agentContracts agent v = ∅) ∨
      ∃ m : {e : E // agent e = v},
        m.1 ∈ A ∧
          fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) A ∩
            agentContracts agent v = {m.1} ∧
          ∀ x : {e : E // agent e = v}, x.1 ∈ A → (le v).le x m :=
  maximalChoice_fiber_eq_singleton_or_empty agent le
    (fun v ↦ let _ := le v; inferInstance) A v

/-- Under well-founded-above per-agent linear orders, `fiberChoice` with `maximalChoice` is a
Plott choice function. -/
theorem isPlott_fiberChoice_maximalChoice {V E : Type*} (agent : E → V)
    (le : ∀ v : V, LinearOrder {e : E // agent e = v})
    (hWF : ∀ v : V, @WellFoundedGT {e : E // agent e = v} (le v).toLT) :
    IsPlott (fiberChoice agent fun v ↦ @maximalChoice _ (le v).toLE) :=
  isPlott_fiberChoice agent fun v ↦
    let _ := le v; let _ := hWF v; isPlott_maximalChoice {e : E // agent e = v}

/-- On a finite contract set, `fiberChoice` with per-agent linear orders is a Plott choice
function. -/
theorem isPlott_fiberChoice_maximalChoice_of_finite {V E : Type*} [Finite E] (agent : E → V)
    (le : ∀ v : V, LinearOrder {e : E // agent e = v}) :
    IsPlott (fiberChoice agent fun v ↦ @maximalChoice _ (le v).toLE) :=
  isPlott_fiberChoice agent fun v ↦
    let _ := le v; isPlott_maximalChoice_of_finite {e : E // agent e = v}

private lemma mem_fiberChoice_maximalChoice_iff_of_eq {V E : Type*} {agent : E → V}
    (le : ∀ v : V, LinearOrder {e : E // agent e = v}) {v : V} {A : Set E} {e : E}
    (he : agent e = v) :
    e ∈ fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) A ↔
      @Maximal {x : E // agent x = v} (le v).toLE (·.1 ∈ A) ⟨e, he⟩ := by
  subst he
  rw [mem_fiberChoice_iff, mem_maximalChoice_iff]
  simp only [Set.mem_ofPred_eq]

private lemma mem_fiberChoice_maximalChoice_insert_iff {V E : Type*} (agent : E → V)
    (le : ∀ v : V, LinearOrder {e : E // agent e = v}) {S : Set E} {e : E} (heS : e ∉ S) :
    e ∈ fiberChoice agent (fun v ↦ @maximalChoice _ (le v).toLE) (insert e S) ↔
      ∀ s : {x : E // agent x = agent e}, s.1 ∈ S →
        @LT.lt _ (le (agent e)).toLT s ⟨e, rfl⟩ := by
  let _ := le (agent e)
  simp only [mem_fiberChoice_iff, mem_maximalChoice_iff, Maximal, Set.mem_ofPred_eq,
    Set.mem_insert_iff, true_or, true_and]
  constructor
  · intro hmax s hsS
    rcases lt_or_ge s ⟨e, rfl⟩ with hlt | hge
    · exact hlt
    · exfalso
      have hle : s ≤ ⟨e, rfl⟩ := hmax (Or.inr hsS) hge
      have heq : s.1 = e := congr_arg Subtype.val (le_antisymm hle hge)
      rw [heq] at hsS
      exact heS hsS
  · intro hlt y hy hey
    rcases hy with hy_eq | hyS
    · have : y = ⟨e, rfl⟩ := Subtype.ext hy_eq
      rw [this]
    · exact absurd (hlt y hyS) (not_lt_of_ge hey)

/-- Acceptability for the fiber maximal-element choice operator of a linear order family equals
holding at most one contract per agent. -/
theorem isAcceptable_fiberChoice_maximalChoice_iff {V E : Type*} (agent : E → V)
    (le : ∀ v : V, LinearOrder {e : E // agent e = v}) (S : Set E) :
    IsAcceptable (fiberChoice agent fun v ↦ @maximalChoice _ (le v).toLE) S ↔
      ∀ v, (S ∩ agentContracts agent v).Subsingleton := by
  rw [isAcceptable_iff]
  constructor
  · intro hS v e₁ he₁ e₂ he₂
    have he₁F : e₁ ∈ fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) S :=
      hS.symm ▸ he₁.1
    have he₂F : e₂ ∈ fiberChoice agent (fun u ↦ @maximalChoice _ (le u).toLE) S :=
      hS.symm ▸ he₂.1
    have hm₁ := (mem_fiberChoice_maximalChoice_iff_of_eq le he₁.2).mp he₁F
    have hm₂ := (mem_fiberChoice_maximalChoice_iff_of_eq le he₂.2).mp he₂F
    let _ := le v
    have hsub : (⟨e₁, he₁.2⟩ : {x : E // agent x = v}) = ⟨e₂, he₂.2⟩ :=
      subsingleton_maximalChoice {x : E // agent x = v} {x | x.1 ∈ S}
        (mem_maximalChoice_iff.mpr hm₁) (mem_maximalChoice_iff.mpr hm₂)
    exact congr_arg Subtype.val hsub
  · intro hsub
    refine Set.Subset.antisymm
      ((isChoiceFun_fiberChoice agent
        (fun v ↦ @isChoiceFun_maximalChoice _ (le v).toLE)).subset S) ?_
    intro e heS
    rw [mem_fiberChoice_iff, mem_maximalChoice_iff]
    refine ⟨heS, fun y hyS _ ↦ ?_⟩
    have hy_sub : y = ⟨e, rfl⟩ := Subtype.ext (hsub (agent e) ⟨hyS, y.2⟩ ⟨heS, rfl⟩)
    rw [hy_sub]

/-- Unblockedness for the fiber maximal-element choice operators of `leF` and `leW` equals
having no classically blocking contract. -/
theorem isUnblocked_fiberChoice_maximalChoice_iff {F_id W_id E : Type*}
    (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}) (S : Set E) :
    IsUnblocked
        (fiberChoice firm fun f ↦ @maximalChoice _ (leF f).toLE)
        (fiberChoice worker fun w ↦ @maximalChoice _ (leW w).toLE) S ↔
      ∀ e : E, ¬ IsClassicalBlocking firm worker leF leW S e := by
  rw [isUnblocked_iff]
  constructor
  · intro hunb e ⟨heS, hF, hW⟩
    exact heS (hunb e
      ((mem_fiberChoice_maximalChoice_insert_iff firm leF heS).mpr hF)
      ((mem_fiberChoice_maximalChoice_insert_iff worker leW heS).mpr hW))
  · intro hnoblock e hF hW
    by_contra heS
    exact hnoblock e
      ⟨heS,
        (mem_fiberChoice_maximalChoice_insert_iff firm leF heS).mp hF,
        (mem_fiberChoice_maximalChoice_insert_iff worker leW heS).mp hW⟩

/-- Classical bipartite matching stability under per-agent linear orders is equivalent to
two-agent stability with respect to the fiber-choice operators induced by `maximalChoice`. -/
theorem isClassicalStable_iff_isStable_fiberChoice_maximalChoice {F_id W_id E : Type*}
    (firm : E → F_id) (worker : E → W_id)
    (leF : ∀ f : F_id, LinearOrder {e : E // firm e = f})
    (leW : ∀ w : W_id, LinearOrder {e : E // worker e = w}) (S : Set E) :
    IsClassicalStable firm worker leF leW S ↔
      IsStable
        (fiberChoice firm fun f ↦ @maximalChoice _ (leF f).toLE)
        (fiberChoice worker fun w ↦ @maximalChoice _ (leW w).toLE) S := by
  rw [isClassicalStable_iff, isClassicalMatching_iff, isStable_iff,
    isAcceptable_fiberChoice_maximalChoice_iff,
    isAcceptable_fiberChoice_maximalChoice_iff,
    isUnblocked_fiberChoice_maximalChoice_iff, and_assoc]

end ClassicalMatching

end Papers.arxiv_2505_12721
