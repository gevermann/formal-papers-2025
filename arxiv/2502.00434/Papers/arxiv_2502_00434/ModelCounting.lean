module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.Foundations
public import Papers.arxiv_2502_00434.STS

/-!
# Dynamic Programming Setup and Recurrences over Nice Tree Decompositions

Formalization of the dynamic programming tables, root reading, and four node-transition recurrences
from Section 5.1 of Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`, lines 1102–1231):

1. **Dynamic programming setup (`N-def`)**: `bagVars`, `bagCons`, `subtreeVars`, `subtreeCons`,
   `forgottenVars`, `forgottenCons`, `StateTuple`, `addTuple`, `dpSet`, `dpCount`, and the root
   model-count identity `dpCount_root_eq_modelCount`.
2. **DP recurrence lemmas**: `dpCount_leaf`, `dpCount_introduce_var`, `dpCount_introduce_con`,
   `dpCount_forget_var`, `dpCount_forget_con`, `dpCount_join`, and `dpCount_join_ite`.

## Source correspondence

- `\label{N-def}` and `\label{section:model_counting}`: `dpSet`, `dpCount`,
  `dpCount_root_eq_modelCount`.
- `\label{leaf-lemma}`: `dpCount_leaf`.
- `\label{introduceLemma}`: `dpCount_introduce_var`, `dpCount_introduce_con`.
- `\label{forgetLemma}`: `dpCount_forget_var`, `dpCount_forget_con`.
- `\label{join-lemma}`: `dpCount_join`, `dpCount_join_ite`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. DP Setup, Below-Bag Subsets, State Tuples, and `N-def` -/

section DPSetup
section VarSubsets
variable {V I J : Type*} [Fintype V]

/-- Variables occurring in bag `X t` (`b_V(t)`). -/
noncomputable def bagVars (X : J → Set (V ⊕ I)) (t : J) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ Sum.inl v ∈ X t
lemma bagVars_def (X : J → Set (V ⊕ I)) (t : J) :
    bagVars X t = by classical exact Finset.univ.filter fun v ↦ Sum.inl v ∈ X t := by rfl
@[simp, grind =]
lemma mem_bagVars_iff {X : J → Set (V ⊕ I)} {t : J} {v : V} :
    v ∈ bagVars X t ↔ Sum.inl v ∈ X t := by classical simp [bagVars]

/-- Variables occurring in the rooted subtree below `t` (`V_t`). -/
noncomputable def subtreeVars {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    (t : J) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ∃ s ∈ hT.sector r t, Sum.inl v ∈ X s
lemma subtreeVars_def {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    (t : J) :
    subtreeVars hT r X t =
      by classical exact Finset.univ.filter fun v ↦ ∃ s ∈ hT.sector r t, Sum.inl v ∈ X s := by rfl
@[simp, grind =]
lemma mem_subtreeVars_iff {T : SimpleGraph J} {hT : T.IsTree} {r : J}
    {X : J → Set (V ⊕ I)} {t : J} {v : V} :
    v ∈ subtreeVars hT r X t ↔ ∃ s ∈ hT.sector r t, Sum.inl v ∈ X s := by
  classical simp [subtreeVars]

/-- Variables forgotten strictly below `t` (`\widetilde{V_t} = V_t \ b_V(t)`). -/
noncomputable def forgottenVars {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (X : J → Set (V ⊕ I)) (t : J) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ (∃ s ∈ hT.sector r t, Sum.inl v ∈ X s) ∧ Sum.inl v ∉ X t
lemma forgottenVars_def {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    (t : J) :
    forgottenVars hT r X t = by
      classical
      exact Finset.univ.filter fun v ↦ (∃ s ∈ hT.sector r t, Sum.inl v ∈ X s) ∧
        Sum.inl v ∉ X t := by rfl
@[simp, grind =]
lemma mem_forgottenVars_iff {T : SimpleGraph J} {hT : T.IsTree} {r : J}
    {X : J → Set (V ⊕ I)} {t : J} {v : V} :
    v ∈ forgottenVars hT r X t ↔
      (∃ s ∈ hT.sector r t, Sum.inl v ∈ X s) ∧ Sum.inl v ∉ X t := by
  classical simp [forgottenVars]
lemma mem_forgottenVars_iff_belowBagSet {T : SimpleGraph J} {hT : T.IsTree} {r : J}
    {X : J → Set (V ⊕ I)} {t : J} {v : V} :
    v ∈ forgottenVars hT r X t ↔ Sum.inl v ∈ belowBagSet hT r X t := by
  rw [mem_forgottenVars_iff, mem_belowBagSet_iff]
  exact ⟨fun ⟨⟨s, hs, hvs⟩, hvt⟩ ↦ ⟨⟨s, hs, fun hst ↦ hvt (hst ▸ hvs), hvs⟩, hvt⟩,
    fun ⟨⟨s, hs, _, hvs⟩, hvt⟩ ↦ ⟨⟨s, hs, hvs⟩, hvt⟩⟩
lemma bagVars_subset_subtreeVars {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (X : J → Set (V ⊕ I)) (t : J) : bagVars X t ⊆ subtreeVars hT r X t := fun _ hv ↦
  mem_subtreeVars_iff.mpr ⟨t, hT.self_mem_sector r t, mem_bagVars_iff.mp hv⟩
lemma forgottenVars_subset_subtreeVars {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (X : J → Set (V ⊕ I)) (t : J) : forgottenVars hT r X t ⊆ subtreeVars hT r X t := fun _ hv ↦
  mem_subtreeVars_iff.mpr (mem_forgottenVars_iff.mp hv).1
lemma disjoint_bagVars_forgottenVars {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (X : J → Set (V ⊕ I)) (t : J) : Disjoint (bagVars X t) (forgottenVars hT r X t) :=
  Finset.disjoint_left.mpr fun _ hvb hvf ↦ (mem_forgottenVars_iff.mp hvf).2 (mem_bagVars_iff.mp hvb)
lemma bagVars_union_forgottenVars [DecidableEq V] {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (X : J → Set (V ⊕ I)) (t : J) :
    bagVars X t ∪ forgottenVars hT r X t = subtreeVars hT r X t := by
  ext v
  simp only [Finset.mem_union, mem_bagVars_iff, mem_forgottenVars_iff, mem_subtreeVars_iff]
  refine ⟨fun h ↦ h.elim (fun hv ↦ ⟨t, hT.self_mem_sector r t, hv⟩) And.left, fun h ↦ ?_⟩
  by_cases hvt : Sum.inl v ∈ X t
  · exact Or.inl hvt
  · exact Or.inr ⟨h, hvt⟩
lemma bagVars_eq_empty_of_bag_eq_empty {X : J → Set (V ⊕ I)} {t : J} (h : X t = ∅) :
    bagVars X t = ∅ := by ext v; simp [h]
lemma forgottenVars_root_eq_univ (F : ConstraintSystem V I) {T : SimpleGraph J}
    {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X) {r : J}
    (hr : X r = ∅) : forgottenVars hTD.isTree r X r = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro v; rw [mem_forgottenVars_iff_belowBagSet, belowBagSet_root_of_bag_eq_empty hTD hr]; trivial
lemma subtreeVars_root_eq_univ (F : ConstraintSystem V I) {T : SimpleGraph J}
    {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X) {r : J}
    (hr : X r = ∅) : subtreeVars hTD.isTree r X r = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro v
  exact forgottenVars_subset_subtreeVars hTD.isTree r X r
    ((forgottenVars_root_eq_univ F hTD hr) ▸ Finset.mem_univ v)
end VarSubsets

section ConSubsets
variable {V I J : Type*} [Fintype I]

/-- Constraints occurring in bag `X t` (`b_F(t)`). -/
noncomputable def bagCons (X : J → Set (V ⊕ I)) (t : J) : Finset I := by
  classical exact Finset.univ.filter fun c ↦ Sum.inr c ∈ X t
lemma bagCons_def (X : J → Set (V ⊕ I)) (t : J) :
    bagCons X t = by classical exact Finset.univ.filter fun c ↦ Sum.inr c ∈ X t := by rfl
@[simp, grind =]
lemma mem_bagCons_iff {X : J → Set (V ⊕ I)} {t : J} {c : I} :
    c ∈ bagCons X t ↔ Sum.inr c ∈ X t := by classical simp [bagCons]

/-- Constraints occurring in the rooted subtree below `t` (`F_t`). -/
noncomputable def subtreeCons {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    (t : J) : Finset I := by
  classical exact Finset.univ.filter fun c ↦ ∃ s ∈ hT.sector r t, Sum.inr c ∈ X s
lemma subtreeCons_def {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    (t : J) :
    subtreeCons hT r X t =
      by classical exact Finset.univ.filter fun c ↦ ∃ s ∈ hT.sector r t, Sum.inr c ∈ X s := by rfl
@[simp, grind =]
lemma mem_subtreeCons_iff {T : SimpleGraph J} {hT : T.IsTree} {r : J}
    {X : J → Set (V ⊕ I)} {t : J} {c : I} :
    c ∈ subtreeCons hT r X t ↔ ∃ s ∈ hT.sector r t, Sum.inr c ∈ X s := by
  classical simp [subtreeCons]

/-- Constraints forgotten strictly below `t` (`F_t \ b_F(t)`). -/
noncomputable def forgottenCons {T : SimpleGraph J} (hT : T.IsTree) (r : J)
    (X : J → Set (V ⊕ I)) (t : J) : Finset I := by
  classical
  exact Finset.univ.filter fun c ↦ (∃ s ∈ hT.sector r t, Sum.inr c ∈ X s) ∧ Sum.inr c ∉ X t
lemma forgottenCons_def {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I))
    (t : J) :
    forgottenCons hT r X t = by
      classical
      exact Finset.univ.filter fun c ↦ (∃ s ∈ hT.sector r t, Sum.inr c ∈ X s) ∧
        Sum.inr c ∉ X t := by rfl
@[simp, grind =]
lemma mem_forgottenCons_iff {T : SimpleGraph J} {hT : T.IsTree} {r : J}
    {X : J → Set (V ⊕ I)} {t : J} {c : I} :
    c ∈ forgottenCons hT r X t ↔
      (∃ s ∈ hT.sector r t, Sum.inr c ∈ X s) ∧ Sum.inr c ∉ X t := by
  classical simp [forgottenCons]
lemma mem_forgottenCons_iff_belowBagSet {T : SimpleGraph J} {hT : T.IsTree} {r : J}
    {X : J → Set (V ⊕ I)} {t : J} {c : I} :
    c ∈ forgottenCons hT r X t ↔ Sum.inr c ∈ belowBagSet hT r X t := by
  rw [mem_forgottenCons_iff, mem_belowBagSet_iff]
  exact ⟨fun ⟨⟨s, hs, hcs⟩, hct⟩ ↦ ⟨⟨s, hs, fun hst ↦ hct (hst ▸ hcs), hcs⟩, hct⟩,
    fun ⟨⟨s, hs, _, hcs⟩, hct⟩ ↦ ⟨⟨s, hs, hcs⟩, hct⟩⟩
lemma bagCons_eq_empty_of_bag_eq_empty {X : J → Set (V ⊕ I)} {t : J} (h : X t = ∅) :
    bagCons X t = ∅ := by ext c; simp [h]
lemma forgottenCons_root_eq_univ (F : ConstraintSystem V I) {T : SimpleGraph J}
    {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X) {r : J}
    (hr : X r = ∅) : forgottenCons hTD.isTree r X r = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro c; rw [mem_forgottenCons_iff_belowBagSet, belowBagSet_root_of_bag_eq_empty hTD hr]; trivial
end ConSubsets

section BothSubsets
lemma card_bagVars_add_bagCons_le {V I J : Type*} [Fintype V] [Fintype I]
    (X : J → Set (V ⊕ I)) (t : J) (hfin : (X t).Finite) :
    (bagVars X t).card + (bagCons X t).card ≤ (X t).ncard := by
  classical
  let sV : Finset (V ⊕ I) := (bagVars X t).image (Sum.inl : V → V ⊕ I)
  let sI : Finset (V ⊕ I) := (bagCons X t).image (Sum.inr : I → V ⊕ I)
  have hdisj : Disjoint sV sI := Finset.disjoint_left.mpr fun _ hxV hxI ↦ by
    rcases Finset.mem_image.mp hxV with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxI with ⟨_, _, heq⟩; cases heq
  have hsub : ((sV ∪ sI : Finset (V ⊕ I)) : Set (V ⊕ I)) ⊆ X t := fun x hx ↦ by
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, sV, sI, Finset.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩ | ⟨c, hc, rfl⟩
    · exact mem_bagVars_iff.mp hv
    · exact mem_bagCons_iff.mp hc
  have hcV : sV.card = (bagVars X t).card := Finset.card_image_of_injective _ Sum.inl_injective
  have hcI : sI.card = (bagCons X t).card := Finset.card_image_of_injective _ Sum.inr_injective
  rw [← hcV, ← hcI, ← Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hfin

/-- Any constraint forgotten strictly below `t` has its entire scope in `subtreeVars t`. -/
theorem scope_subset_subtreeVars_of_mem_forgottenCons {V I J : Type*} [Fintype V] [Fintype I]
    (F : ConstraintSystem V I) {T : SimpleGraph J} {X : J → Set (V ⊕ I)}
    (hTD : F.incidenceGraph.IsTreeDecomposition T X) {r t : J} {c : I}
    (hc : c ∈ forgottenCons hTD.isTree r X t) :
    F.scope c ⊆ subtreeVars hTD.isTree r X t := fun v hv ↦ by
  obtain ⟨s, hvs, hcs⟩ := hTD.exists_bag_of_adj ((F.incidenceGraph_adj_inl_inr v c).mpr hv)
  obtain ⟨hs_sec, _⟩ := mem_sector_ne_of_mem_belowBagSet hTD
    (mem_forgottenCons_iff_belowBagSet.mp hc) hcs
  exact mem_subtreeVars_iff.mpr ⟨s, hs_sec, hvs⟩
end BothSubsets

section StateTuples
variable {I : Type*} {S : I → Type*}

/-- Tuple of reachable STS states indexed by a finite constraint subset `F' : Finset I`
(`S(F')`). -/
abbrev StateTuple (A : ∀ c : I, STS (S c)) (F' : Finset I) : Type _ :=
  ∀ c : F', {s : S c.1 // s ∈ (A c.1).Reachable}

/-- Pointwise reachable-state monoid addition on `StateTuple A F'`. -/
noncomputable def addTuple {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s₁ s₂ : StateTuple A F') : StateTuple A F' :=
  fun c ↦ (A c.1).addState (hcomm c.1) (s₁ c) (s₂ c)
lemma addTuple_def {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s₁ s₂ : StateTuple A F') :
    addTuple hcomm s₁ s₂ = fun c ↦ (A c.1).addState (hcomm c.1) (s₁ c) (s₂ c) := by rfl
@[simp, grind =]
lemma addTuple_apply {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s₁ s₂ : StateTuple A F') (c : F') :
    addTuple hcomm s₁ s₂ c = (A c.1).addState (hcomm c.1) (s₁ c) (s₂ c) := by rfl
lemma addTuple_comm {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s₁ s₂ : StateTuple A F') :
    addTuple hcomm s₁ s₂ = addTuple hcomm s₂ s₁ :=
  funext fun c ↦ (A c.1).addState_comm (hcomm c.1) (s₁ c) (s₂ c)
lemma addTuple_assoc {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s₁ s₂ s₃ : StateTuple A F') :
    addTuple hcomm (addTuple hcomm s₁ s₂) s₃ = addTuple hcomm s₁ (addTuple hcomm s₂ s₃) :=
  funext fun c ↦ (A c.1).addState_assoc (hcomm c.1) (s₁ c) (s₂ c) (s₃ c)

/-- Zero/initial state tuple on `F'` sending each `c ∈ F'` to `(A c).start`. -/
def zeroTuple (A : ∀ c : I, STS (S c)) (F' : Finset I) : StateTuple A F' :=
  fun c ↦ (A c.1).startReachable
@[simp]
lemma zeroTuple_apply (A : ∀ c : I, STS (S c)) (F' : Finset I) (c : F') :
    zeroTuple A F' c = (A c.1).startReachable := by rfl
lemma addTuple_zero_left {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s : StateTuple A F') : addTuple hcomm (zeroTuple A F') s = s :=
  funext fun c ↦ (A c.1).addState_start_left (hcomm c.1) (s c)
lemma addTuple_zero_right {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    {F' : Finset I} (s : StateTuple A F') : addTuple hcomm s (zeroTuple A F') = s :=
  funext fun c ↦ (A c.1).addState_start_right (hcomm c.1) (s c)

/-- Canonical `Finset` enumerating all reachable states of a finite STS. -/
noncomputable def reachableFinset {S₀ : Type*} [Finite S₀] (A : STS S₀) :
    Finset {s : S₀ // s ∈ A.Reachable} :=
  (Set.toFinite (Set.univ : Set {s : S₀ // s ∈ A.Reachable})).toFinset
@[simp]
lemma mem_reachableFinset {S₀ : Type*} [Finite S₀] (A : STS S₀)
    (s : {s : S₀ // s ∈ A.Reachable}) : s ∈ reachableFinset A := by
  simp [reachableFinset]

/-- Canonical `Finset` enumerating all `StateTuple A F'` when each `S c` is finite. -/
noncomputable def stateTupleFinset (A : ∀ c : I, STS (S c)) [∀ c, Finite (S c)] (F' : Finset I) :
    Finset (StateTuple A F') :=
  (Set.toFinite (Set.univ : Set (StateTuple A F'))).toFinset
@[simp]
lemma mem_stateTupleFinset (A : ∀ c : I, STS (S c)) [∀ c, Finite (S c)] (F' : Finset I)
    (s : StateTuple A F') : s ∈ stateTupleFinset A F' := by
  simp [stateTupleFinset]
lemma card_stateTuple_le (A : ∀ c : I, STS (S c)) [∀ c, Finite (S c)]
    {w : ℕ} (hw : ∀ c : I, Nat.card (S c) ≤ w) (F' : Finset I) :
    Nat.card (StateTuple A F') ≤ w ^ F'.card := by
  classical
  let _ : ∀ c, Fintype (S c) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (StateTuple A F') := Pi.instFintype
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  calc
    (∏ c : F', Fintype.card {s : S c.1 // s ∈ (A c.1).Reachable})
      ≤ ∏ c : F', Fintype.card (S c.1) :=
        Finset.prod_le_prod fun c _ ↦ Fintype.card_subtype_le _
    _ ≤ ∏ _c : F', w :=
        Finset.prod_le_prod fun c _ ↦ (Nat.card_eq_fintype_card (α := S c.1)).symm ▸ hw c.1
    _ = w ^ F'.card := by simp
end StateTuples

section PartialExt
variable {V : Type*} [DecidableEq V]

/-- Zero-extension of a partial assignment `τ : U → Bool` to `V → Bool`. -/
def extZero {U : Finset V} (τ : U → Bool) (v : V) : Bool :=
  if h : v ∈ U then τ ⟨v, h⟩ else false
lemma extZero_def {U : Finset V} (τ : U → Bool) (v : V) :
    extZero τ v = if h : v ∈ U then τ ⟨v, h⟩ else false := by rfl
@[simp, grind =]
lemma extZero_of_mem {U : Finset V} (τ : U → Bool) {v : V} (hv : v ∈ U) :
    extZero τ v = τ ⟨v, hv⟩ := dite_eq_left hv
@[simp, grind =]
lemma extZero_of_notMem {U : Finset V} (τ : U → Bool) {v : V} (hv : v ∉ U) :
    extZero τ v = false := dite_eq_right hv

private lemma extZero_cast {U₁ U₂ : Finset V} (h : U₁ = U₂) (τ : U₁ → Bool) :
    extZero (fun w : U₂ ↦ τ ⟨w.1, h ▸ w.2⟩) = extZero τ := by
  funext w
  by_cases hw : w ∈ U₂
  · rw [extZero_of_mem _ hw, extZero_of_mem _ (h ▸ hw)]
  · rw [extZero_of_notMem _ hw, extZero_of_notMem _ (h ▸ hw)]
lemma deltaPartial_congr {S₀ : Type*} (A : STS S₀) (sc : Finset V) (φ : V → Bool)
    {α β : V → Bool} (U : Finset V) (h : ∀ v ∈ sc ∩ U, α v = β v) :
    A.deltaPartial sc φ α U = A.deltaPartial sc φ β U := by
  have h0 : ((sc ∩ U).filter fun v ↦ xor (α v) (φ v) = false) =
      ((sc ∩ U).filter fun v ↦ xor (β v) (φ v) = false) :=
    Finset.filter_congr fun v hv ↦ by rw [h v hv]
  have h1 : ((sc ∩ U).filter fun v ↦ xor (α v) (φ v) = true) =
      ((sc ∩ U).filter fun v ↦ xor (β v) (φ v) = true) :=
    Finset.filter_congr fun v hv ↦ by rw [h v hv]
  have hq0 : STS.q0 sc φ α U = STS.q0 sc φ β U := congrArg Finset.card h0
  have hq1 : STS.q1 sc φ α U = STS.q1 sc φ β U := congrArg Finset.card h1
  rw [STS.deltaPartial_def, STS.deltaPartial_def, hq0, hq1]
lemma deltaPartial_inter_eq {S₀ : Type*} (A : STS S₀) (sc : Finset V) (φ α : V → Bool)
    {U₁ U₂ : Finset V} (h : sc ∩ U₁ = sc ∩ U₂) :
    A.deltaPartial sc φ α U₁ = A.deltaPartial sc φ α U₂ := by
  have hq0 : STS.q0 sc φ α U₁ = STS.q0 sc φ α U₂ :=
    congrArg (fun s ↦ (s.filter fun v ↦ xor (α v) (φ v) = false).card) h
  have hq1 : STS.q1 sc φ α U₁ = STS.q1 sc φ α U₂ :=
    congrArg (fun s ↦ (s.filter fun v ↦ xor (α v) (φ v) = true).card) h
  rw [STS.deltaPartial_def, STS.deltaPartial_def, hq0, hq1]
lemma deltaPartial_eq_of_disjoint {S₀ : Type*} (A : STS S₀) (sc : Finset V) (φ α : V → Bool)
    {U : Finset V} (h : Disjoint sc U) : A.deltaPartial sc φ α U = A.start := by
  have hinter : sc ∩ U = sc ∩ ∅ := by
    rw [Finset.disjoint_iff_inter_eq_empty.mp h, Finset.inter_empty]
  rw [deltaPartial_inter_eq A sc φ α hinter, STS.deltaPartial_empty]
end PartialExt

section DPDefinitions
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] {S : I → Type*}

/-- Definition `N-def`: the finite set `N(t, α, sbar)` of partial assignments `τ : V_t → Bool`
extending `α : b_V(t) → Bool`, landing in `sbar c` on `forgottenVars t` for each `c ∈ b_F(t)`,
and reaching an accepting state on `V_t` for each forgotten constraint `c ∈ F_t \ b_F(t)`. -/
noncomputable def dpSet (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    Finset (subtreeVars hT r X t → Bool) := by
  classical
  exact Finset.univ.filter fun τ ↦
    (∀ v : bagVars X t, τ ⟨v.1, bagVars_subset_subtreeVars hT r X t v.2⟩ = α v) ∧
    (∀ c : bagCons X t,
      (A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ) (forgottenVars hT r X t) =
        (sbar c).1) ∧
    (∀ c ∈ forgottenCons hT r X t,
      (A c).deltaPartial (F.scope c) (φ c) (extZero τ) (subtreeVars hT r X t) ∈ (A c).accepting)
lemma dpSet_def (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    dpSet F A φ hT r X t α sbar =
      by
        classical
        exact Finset.univ.filter fun τ ↦
          (∀ v : bagVars X t, τ ⟨v.1, bagVars_subset_subtreeVars hT r X t v.2⟩ = α v) ∧
          (∀ c : bagCons X t,
            (A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ) (forgottenVars hT r X t) =
              (sbar c).1) ∧
          (∀ c ∈ forgottenCons hT r X t,
            (A c).deltaPartial (F.scope c) (φ c) (extZero τ) (subtreeVars hT r X t) ∈
              (A c).accepting) := by rfl
@[simp, grind =]
lemma mem_dpSet_iff (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t))
    (τ : subtreeVars hT r X t → Bool) :
    τ ∈ dpSet F A φ hT r X t α sbar ↔
      (∀ v : bagVars X t, τ ⟨v.1, bagVars_subset_subtreeVars hT r X t v.2⟩ = α v) ∧
      (∀ c : bagCons X t,
        (A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ) (forgottenVars hT r X t) =
          (sbar c).1) ∧
      (∀ c ∈ forgottenCons hT r X t,
        (A c).deltaPartial (F.scope c) (φ c) (extZero τ) (subtreeVars hT r X t) ∈
          (A c).accepting) := by
  classical simp [dpSet]

/-- The DP count `n(t, α, sbar) = |N(t, α, sbar)|`. -/
noncomputable def dpCount (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) : ℕ :=
  (dpSet F A φ hT r X t α sbar).card
lemma dpCount_def (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    {T : SimpleGraph J} (hT : T.IsTree) (r : J) (X : J → Set (V ⊕ I)) (t : J)
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    dpCount F A φ hT r X t α sbar = (dpSet F A φ hT r X t α sbar).card := by rfl

/-- At the root `r` of a tree decomposition with empty root bag `X r = ∅`, `dpCount r α₀ sbar₀`
equals `F.modelCount` whenever `(A, φ)` describes `F`. -/
theorem dpCount_root_eq_modelCount (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool)
    (hdesc : ∀ c : I, ∀ α : V → Bool,
      F.eval c α = true ↔ (A c).deltaPartial (F.scope c) (φ c) α (F.scope c) ∈ (A c).accepting)
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r : J} (hr : X r = ∅) (α₀ : bagVars X r → Bool) (sbar₀ : StateTuple A (bagCons X r)) :
    dpCount F A φ hTD.isTree r X r α₀ sbar₀ = F.modelCount := by
  classical
  rw [dpCount_def, F.modelCount_eq_card_filter]
  have hV_empty := bagVars_eq_empty_of_bag_eq_empty hr
  have hC_empty := bagCons_eq_empty_of_bag_eq_empty hr
  have hsub_univ := subtreeVars_root_eq_univ F hTD hr
  have hfor_univ := forgottenCons_root_eq_univ F hTD hr
  have hinter_c : ∀ c : I, F.scope c ∩ subtreeVars hTD.isTree r X r = F.scope c ∩ F.scope c :=
    fun c ↦ by simp [hsub_univ]
  refine Finset.card_bij (fun τ _ ↦ extZero τ) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_dpSet_iff] at hτ; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c ↦ (hdesc c (extZero τ)).mpr ?_⟩
    have hacc := hτ.2.2 c (hfor_univ ▸ Finset.mem_univ c)
    rwa [deltaPartial_inter_eq _ _ _ _ (hinter_c c)] at hacc
  · intro τ₁ _ τ₂ _ heq
    ext ⟨v, hv⟩
    have h := congr_fun heq v
    rwa [extZero_of_mem τ₁ hv, extZero_of_mem τ₂ hv] at h
  · intro α hα
    rw [Finset.mem_filter] at hα
    refine ⟨fun v ↦ α v.1, ?_, funext fun v ↦ extZero_of_mem _ (hsub_univ ▸ Finset.mem_univ v)⟩
    rw [mem_dpSet_iff]
    refine ⟨fun ⟨v, hv⟩ ↦ absurd (hV_empty ▸ hv) (Finset.notMem_empty v),
      fun ⟨c, hc⟩ ↦ absurd (hC_empty ▸ hc) (Finset.notMem_empty c), fun c _ ↦ ?_⟩
    have hcon : extZero (fun w : subtreeVars hTD.isTree r X r ↦ α w.1) = α :=
      funext fun v ↦ extZero_of_mem _ (hsub_univ ▸ Finset.mem_univ v)
    rw [deltaPartial_inter_eq _ _ _ _ (hinter_c c), hcon]
    exact (hdesc c α).mp (hα.2 c)
end DPDefinitions
end DPSetup

/-! ### 2. The Four DP Recurrence Lemmas (`leaf`, `introduce`, `forget`, `join`) -/

section DPRecurrence
section RecHelpers
private lemma notMem_subtree_of_notMem_bag_of_mem_parent {W J : Type*} {G : SimpleGraph W}
    {T : SimpleGraph J} {X : J → Set W} (hTD : G.IsTreeDecomposition T X) {r t t' : J}
    (hch : hTD.isTree.IsChild r t t') {x : W} (hx : x ∈ X t) (hx' : x ∉ X t') :
    ∀ s ∈ hTD.isTree.sector r t', x ∉ X s := fun s hs hxs ↦
  hx' ((hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber x))
    hxs hx (hTD.isTree.uniquePath_isPath s t)
    (mem_uniquePath_of_mem_sector_notMem_sector hTD.isTree hs
      (hTD.isTree.notMem_sector_of_isChild hch)))

private lemma subtreeVars_eq_of_unique_child_var_subset {V I J : Type*} [Fintype V]
    {T : SimpleGraph J} {hT : T.IsTree} {r t t' : J} {X : J → Set (V ⊕ I)}
    (hc : ∀ c', hT.IsChild r t c' ↔ c' = t') (hsub : ∀ v : V, Sum.inl v ∈ X t → Sum.inl v ∈ X t') :
    subtreeVars hT r X t = subtreeVars hT r X t' := by
  have hch : hT.IsChild r t t' := (hc t').mpr rfl
  ext w; simp only [mem_subtreeVars_iff]
  constructor
  · rintro ⟨s, hs, hws⟩
    by_cases hst : s = t
    · subst hst; exact ⟨t', hT.self_mem_sector r t', hsub w hws⟩
    · obtain ⟨c', ⟨hc', hsc'⟩, -⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hs, hst⟩
      exact ⟨s, (hc c').mp hc' ▸ hsc', hws⟩
  · rintro ⟨s, hs, hws⟩; exact ⟨s, hT.isAncestor_trans hch.isAncestor hs, hws⟩

/-- Extend a Boolean assignment `α : U → Bool` by setting `v ↦ b`. -/
def extendVar {V : Type*} [DecidableEq V] {U U' : Finset V} (α : U → Bool) (v : V) (b : Bool)
    (w : U') : Bool :=
  if w.1 = v then b else if h : w.1 ∈ U then α ⟨w.1, h⟩ else false
@[simp, grind =]
lemma extendVar_self {V : Type*} [DecidableEq V] {U U' : Finset V} (α : U → Bool) (v : V)
    (b : Bool) (hv : v ∈ U') : extendVar α v b ⟨v, hv⟩ = b := by simp [extendVar]
lemma extendVar_of_ne {V : Type*} [DecidableEq V] {U U' : Finset V} (α : U → Bool) (v : V)
    (b : Bool) {w : U'} (hwv : w.1 ≠ v) (hwU : w.1 ∈ U) :
    extendVar α v b w = α ⟨w.1, hwU⟩ := by simp [extendVar, hwv, hwU]

/-- Restrict a `StateTuple` along a subset inclusion `F₁ ⊆ F₂`. -/
def recastTuple {I : Type*} {S : I → Type*} {A : ∀ c : I, STS (S c)} {F₁ F₂ : Finset I}
    (h : F₁ ⊆ F₂) (s : StateTuple A F₂) : StateTuple A F₁ :=
  fun c ↦ s ⟨c.1, h c.2⟩
@[simp, grind =]
lemma recastTuple_apply {I : Type*} {S : I → Type*} {A : ∀ c : I, STS (S c)} {F₁ F₂ : Finset I}
    (h : F₁ ⊆ F₂) (s : StateTuple A F₂) (c : F₁) :
    recastTuple h s c = s ⟨c.1, h c.2⟩ := by rfl

/-- Extend a `StateTuple` on `F₁` to `F₂ ⊆ insert c F₁` by assigning `sc` at `c`. -/
def extendTuple {I : Type*} [DecidableEq I] {S : I → Type*} {A : ∀ c : I, STS (S c)}
    {c : I} {F₁ F₂ : Finset I} (h : F₂ ⊆ insert c F₁) (s : StateTuple A F₁)
    (sc : {x : S c // x ∈ (A c).Reachable}) (d : F₂) :
    {x : S d.1 // x ∈ (A d.1).Reachable} :=
  if hd : d.1 = c
  then cast (congrArg (fun i ↦ {x : S i // x ∈ (A i).Reachable}) hd.symm) sc
  else s ⟨d.1, (Finset.mem_insert.mp (h d.2)).resolve_left hd⟩
@[simp]
lemma extendTuple_self {I : Type*} [DecidableEq I] {S : I → Type*} {A : ∀ c : I, STS (S c)}
    {c : I} {F₁ F₂ : Finset I} (h : F₂ ⊆ insert c F₁) (s : StateTuple A F₁)
    (sc : {x : S c // x ∈ (A c).Reachable}) (hc : c ∈ F₂) :
    extendTuple h s sc ⟨c, hc⟩ = sc := by simp [extendTuple]
lemma extendTuple_of_ne {I : Type*} [DecidableEq I] {S : I → Type*} {A : ∀ c : I, STS (S c)}
    {c : I} {F₁ F₂ : Finset I} (h : F₂ ⊆ insert c F₁) (s : StateTuple A F₁)
    (sc : {x : S c // x ∈ (A c).Reachable}) {d : F₂} (hdc : d.1 ≠ c) :
    extendTuple h s sc d = s ⟨d.1, (Finset.mem_insert.mp (h d.2)).resolve_left hdc⟩ := by
  simp [extendTuple, hdc]
end RecHelpers

section LeafAndIntroduce
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] {S : I → Type*}

/-- **Lemma `leaf-lemma`**: at any leaf node `t` (no children in the rooted tree `(T, r)`),
`dpCount t α sbar` is `1` if `sbar c = (A c).start` for all `c ∈ b_F(t)`, and `0` otherwise. -/
theorem dpCount_leaf (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r t : J} (hleaf : ∀ c, ¬ hTD.isTree.IsChild r t c) (α : bagVars X t → Bool)
    (sbar : StateTuple A (bagCons X t)) :
    dpCount F A φ hTD.isTree r X t α sbar =
      by classical exact if (∀ c : bagCons X t, (sbar c).1 = (A c.1).start) then 1 else 0 := by
  classical
  have hsec : hTD.isTree.sector r t = {t} := by
    rw [hTD.isTree.sector_eq_insert_biUnion_children r t]; ext s; simp [hleaf]
  have hsubV : subtreeVars hTD.isTree r X t = bagVars X t := by ext v; simp [hsec]
  have hforV : forgottenVars hTD.isTree r X t = ∅ := by ext v; simp [hsec]
  have hforC : forgottenCons hTD.isTree r X t = ∅ := by ext c; simp [hsec]
  let τ₀ : subtreeVars hTD.isTree r X t → Bool := fun v ↦ α ⟨v.1, hsubV ▸ v.2⟩
  have hcond1 : ∀ τ : subtreeVars hTD.isTree r X t → Bool,
      (∀ v : bagVars X t, τ ⟨v.1, bagVars_subset_subtreeVars hTD.isTree r X t v.2⟩ = α v) ↔
        τ = τ₀ := fun τ ↦
    ⟨fun h ↦ funext fun ⟨v, hv⟩ ↦ h ⟨v, hsubV ▸ hv⟩, fun h v ↦ by rw [h]⟩
  rw [dpCount_def]
  by_cases hs : ∀ c : bagCons X t, (sbar c).1 = (A c.1).start
  · rw [ite_eq_left hs]
    have hsing : dpSet F A φ hTD.isTree r X t α sbar = {τ₀} := by
      ext τ; rw [mem_dpSet_iff, Finset.mem_singleton, hcond1 τ]
      refine ⟨And.left, fun h ↦ h ▸ ⟨rfl, fun c ↦ ?_,
        fun c hc ↦ absurd (hforC ▸ hc) (Finset.notMem_empty c)⟩⟩
      rw [hforV, STS.deltaPartial_empty, hs c]
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right hs]
    have hemp : dpSet F A φ hTD.isTree r X t α sbar = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ hs fun c ↦ by
        have hc := (mem_dpSet_iff _ _ _ _ _ _ _ _ _ _).mp hτ |>.2.1 c
        rw [hforV, STS.deltaPartial_empty] at hc; exact hc.symm
    rw [hemp, Finset.card_empty]

/-- **Lemma `introduceLemma` (variable case)**: at an introduce node `t` with unique child `t'`
introducing variable `v` (`X t = insert (.inl v) (X t')`), extending `α` by `(v, b)` preserves
`dpCount` for both `b = false` and `b = true`. -/
theorem dpCount_introduce_var (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) {T : SimpleGraph J} {X : J → Set (V ⊕ I)}
    (hTD : F.incidenceGraph.IsTreeDecomposition T X) {r t t' : J}
    (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = t') {v : V} (hv : Sum.inl v ∉ X t')
    (hX : X t = insert (.inl v) (X t')) (α : bagVars X t' → Bool) (b : Bool)
    (sbar : StateTuple A (bagCons X t)) :
    dpCount F A φ hTD.isTree r X t (extendVar α v b) sbar =
      dpCount F A φ hTD.isTree r X t' α
        (recastTuple (fun _ hc' ↦ mem_bagCons_iff.mpr
          (hX ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc'))) sbar) := by
  classical
  have hch : hTD.isTree.IsChild r t t' := (hc t').mpr rfl
  have hv_not_sub : v ∉ subtreeVars hTD.isTree r X t' := fun hm ↦ by
    obtain ⟨s, hs, hvs⟩ := mem_subtreeVars_iff.mp hm
    exact notMem_subtree_of_notMem_bag_of_mem_parent hTD hch (hX ▸ Set.mem_insert _ _) hv s hs hvs
  have hV_sub' : bagVars X t' ⊆ bagVars X t := fun _ hw ↦
    mem_bagVars_iff.mpr (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp hw))
  have hsubV : subtreeVars hTD.isTree r X t = insert v (subtreeVars hTD.isTree r X t') := by
    ext w; simp only [mem_subtreeVars_iff, Finset.mem_insert]
    constructor
    · rintro ⟨s, hs, hws⟩
      by_cases hst : s = t
      · subst hst; rw [hX, Set.mem_insert_iff] at hws
        exact hws.elim (fun h ↦ Or.inl (Sum.inl.inj h))
          (fun h ↦ Or.inr ⟨t', hTD.isTree.self_mem_sector r t', h⟩)
      · obtain ⟨c', ⟨hc', hsc'⟩, -⟩ :=
          (hTD.isTree.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hs, hst⟩
        exact Or.inr ⟨s, (hc c').mp hc' ▸ hsc', hws⟩
    · rintro (rfl | ⟨s, hs, hws⟩)
      · exact ⟨t, hTD.isTree.self_mem_sector r t, hX ▸ Set.mem_insert _ _⟩
      · exact ⟨s, hTD.isTree.isAncestor_trans hch.isAncestor hs, hws⟩
  have hC_sub : bagCons X t' ⊆ bagCons X t := fun _ hc' ↦
    mem_bagCons_iff.mpr (hX ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc'))
  have hC_sub' : bagCons X t ⊆ bagCons X t' := fun _ hc' ↦ by
    have hm := mem_bagCons_iff.mp hc'; rw [hX, Set.mem_insert_iff] at hm
    exact mem_bagCons_iff.mpr (hm.resolve_left fun h ↦ by cases h)
  have hforV : forgottenVars hTD.isTree r X t = forgottenVars hTD.isTree r X t' := by
    ext w; rw [mem_forgottenVars_iff_belowBagSet, mem_forgottenVars_iff_belowBagSet,
      IsIntroduceNode.belowBagSet_eq hTD hc hX]
  have hforC : forgottenCons hTD.isTree r X t = forgottenCons hTD.isTree r X t' := by
    ext c; rw [mem_forgottenCons_iff_belowBagSet, mem_forgottenCons_iff_belowBagSet,
      IsIntroduceNode.belowBagSet_eq hTD hc hX]
  have hv_not_scope : ∀ c ∈ forgottenCons hTD.isTree r X t', v ∉ F.scope c := by
    intro c hcm hvsc
    have hv_not_below : Sum.inl v ∉ belowBagSet hTD.isTree r X t' := fun hvb ↦
      hv_not_sub (forgottenVars_subset_subtreeVars hTD.isTree r X t'
        (mem_forgottenVars_iff_belowBagSet.mpr hvb))
    exact not_adj_belowBagSet_compl hTD r t' (mem_forgottenCons_iff_belowBagSet.mp hcm)
      hv_not_below hv ((F.incidenceGraph_adj_inr_inl c v).mpr hvsc)
  have hsubV_sub : subtreeVars hTD.isTree r X t' ⊆ subtreeVars hTD.isTree r X t := fun _ hw ↦
    hsubV ▸ Finset.mem_insert_of_mem hw
  have hinter_c : ∀ c ∈ forgottenCons hTD.isTree r X t',
      F.scope c ∩ subtreeVars hTD.isTree r X t' = F.scope c ∩ subtreeVars hTD.isTree r X t := by
    intro c hcm; rw [hsubV]; ext w; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩,
      fun ⟨h1, h2⟩ ↦ h2.elim (fun heq ↦ absurd (heq ▸ h1) (hv_not_scope c hcm)) (And.intro h1)⟩
  rw [dpCount_def, dpCount_def]
  refine Finset.card_bij (fun τ _ w ↦ τ ⟨w.1, hsubV_sub w.2⟩) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_dpSet_iff] at hτ ⊢
    have hcon_sub : ∀ w ∈ subtreeVars hTD.isTree r X t',
        extZero (fun x : subtreeVars hTD.isTree r X t' ↦ τ ⟨x.1, hsubV_sub x.2⟩) w = extZero τ w :=
      fun w hw ↦ by rw [extZero_of_mem _ hw, extZero_of_mem _ (hsubV_sub hw)]
    refine ⟨fun w ↦ ?_, fun c ↦ ?_, fun c hcm ↦ ?_⟩
    · have h1 := hτ.1 ⟨w.1, hV_sub' w.2⟩
      have hne : w.1 ≠ v := fun heq ↦ hv (heq ▸ mem_bagVars_iff.mp w.2)
      rwa [extendVar_of_ne (w := ⟨w.1, hV_sub' w.2⟩) α v b hne w.2] at h1
    · rw [deltaPartial_congr _ _ _ _ fun w hw ↦
        hcon_sub w (forgottenVars_subset_subtreeVars hTD.isTree r X t'
          (Finset.inter_subset_right hw)), ← hforV]
      exact hτ.2.1 ⟨c.1, hC_sub c.2⟩
    · rw [deltaPartial_congr _ _ _ _ fun w hw ↦ hcon_sub w (Finset.inter_subset_right hw),
        deltaPartial_inter_eq _ _ _ _ (hinter_c c hcm)]
      exact hτ.2.2 c (hforC ▸ hcm)
  · intro τ₁ hτ₁ τ₂ hτ₂ heq
    rw [mem_dpSet_iff] at hτ₁ hτ₂
    ext ⟨w, hw⟩; rw [hsubV, Finset.mem_insert] at hw
    rcases hw with rfl | hw'
    · have hvb : w ∈ bagVars X t := mem_bagVars_iff.mpr (hX ▸ Set.mem_insert _ _)
      have h1 := hτ₁.1 ⟨w, hvb⟩; have h2 := hτ₂.1 ⟨w, hvb⟩
      rw [extendVar_self] at h1 h2; exact h1.trans h2.symm
    · exact congr_fun heq ⟨w, hw'⟩
  · intro τ' hτ'
    rw [mem_dpSet_iff] at hτ'
    have hcon_ext : ∀ w ∈ subtreeVars hTD.isTree r X t',
        extZero (extendVar τ' v b : subtreeVars hTD.isTree r X t → Bool) w = extZero τ' w := by
      intro w hw
      have hwv : w ≠ v := fun heq ↦ hv_not_sub (heq ▸ hw)
      rw [extZero_of_mem _ (hsubV_sub hw), extZero_of_mem _ hw,
        extendVar_of_ne (w := ⟨w, hsubV_sub hw⟩) τ' v b hwv hw]
    refine ⟨extendVar τ' v b, ?_, funext fun ⟨w, hw⟩ ↦
      extendVar_of_ne (w := ⟨w, hsubV_sub hw⟩) τ' v b (fun h ↦ hv_not_sub (h ▸ hw)) hw⟩
    rw [mem_dpSet_iff]
    refine ⟨fun w ↦ ?_, fun c ↦ ?_, fun c hcm ↦ ?_⟩
    · by_cases hwv : w.1 = v
      · have hwe : w = ⟨v, mem_bagVars_iff.mpr (hX ▸ Set.mem_insert _ _)⟩ := Subtype.ext hwv
        rw [hwe, extendVar_self, extendVar_self]
      · have hw' : w.1 ∈ bagVars X t' := by
          have hm := mem_bagVars_iff.mp w.2; rw [hX, Set.mem_insert_iff] at hm
          exact mem_bagVars_iff.mpr (hm.resolve_left fun h ↦ hwv (Sum.inl.inj h))
        rw [extendVar_of_ne (w := w) α v b hwv hw',
          extendVar_of_ne (w := ⟨w.1, bagVars_subset_subtreeVars hTD.isTree r X t w.2⟩)
            τ' v b hwv (bagVars_subset_subtreeVars hTD.isTree r X t' hw')]
        exact hτ'.1 ⟨w.1, hw'⟩
    · rw [hforV, deltaPartial_congr _ _ _ _ fun w hw ↦
        hcon_ext w (forgottenVars_subset_subtreeVars hTD.isTree r X t'
          (Finset.inter_subset_right hw))]
      exact hτ'.2.1 ⟨c.1, hC_sub' c.2⟩
    · have hcm' : c ∈ forgottenCons hTD.isTree r X t' := hforC ▸ hcm
      rw [deltaPartial_inter_eq _ _ _ _ (hinter_c c hcm').symm,
        deltaPartial_congr _ _ _ _ fun w hw ↦ hcon_ext w (Finset.inter_subset_right hw)]
      exact hτ'.2.2 c hcm'

/-- **Lemma `introduceLemma` (constraint case)**: at an introduce node `t` with unique child `t'`
introducing constraint `con` (`X t = insert (.inr con) (X t')`), `dpCount` equals `dpCount t'`
when `sbar con = (A con).start`, and `0` otherwise. -/
theorem dpCount_introduce_con (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) {T : SimpleGraph J} {X : J → Set (V ⊕ I)}
    (hTD : F.incidenceGraph.IsTreeDecomposition T X) {r t t' : J}
    (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = t') {con : I} (hcon : Sum.inr con ∉ X t')
    (hX : X t = insert (.inr con) (X t')) (α : bagVars X t → Bool)
    (sbar : StateTuple A (bagCons X t)) :
    dpCount F A φ hTD.isTree r X t α sbar = by
      classical
      exact if (sbar ⟨con, mem_bagCons_iff.mpr (hX ▸ Set.mem_insert _ _)⟩).1 = (A con).start
      then dpCount F A φ hTD.isTree r X t'
        (fun v ↦ α ⟨v.1, mem_bagVars_iff.mpr
          (hX ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp v.2))⟩)
        (recastTuple (fun _ hc' ↦ mem_bagCons_iff.mpr
          (hX ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc'))) sbar)
      else 0 := by
  classical
  have hch : hTD.isTree.IsChild r t t' := (hc t').mpr rfl
  have hV_eq : bagVars X t = bagVars X t' := by ext v; simp [hX]
  have hsubV : subtreeVars hTD.isTree r X t = subtreeVars hTD.isTree r X t' :=
    subtreeVars_eq_of_unique_child_var_subset hc fun _ hv ↦
      (hX ▸ hv).resolve_left fun h ↦ by cases h
  have hforV : forgottenVars hTD.isTree r X t = forgottenVars hTD.isTree r X t' := by
    ext v; rw [mem_forgottenVars_iff_belowBagSet, mem_forgottenVars_iff_belowBagSet,
      IsIntroduceNode.belowBagSet_eq hTD hc hX]
  have hforC : forgottenCons hTD.isTree r X t = forgottenCons hTD.isTree r X t' := by
    ext c; rw [mem_forgottenCons_iff_belowBagSet, mem_forgottenCons_iff_belowBagSet,
      IsIntroduceNode.belowBagSet_eq hTD hc hX]
  have hdisj : Disjoint (F.scope con) (forgottenVars hTD.isTree r X t') :=
    Finset.disjoint_left.mpr fun v hv_sc hv_for ↦ by
      have hnb : Sum.inr con ∉ belowBagSet hTD.isTree r X t' := fun hcb ↦ by
        obtain ⟨⟨s, hs, _, hcs⟩, _⟩ := (mem_belowBagSet_iff _).mp hcb
        exact notMem_subtree_of_notMem_bag_of_mem_parent hTD hch
          (hX ▸ Set.mem_insert _ _) hcon s hs hcs
      exact not_adj_belowBagSet_compl hTD r t' (mem_forgottenVars_iff_belowBagSet.mp hv_for)
        hnb hcon ((F.incidenceGraph_adj_inl_inr v con).mpr hv_sc)
  have hcon_mem : con ∈ bagCons X t := mem_bagCons_iff.mpr (hX ▸ Set.mem_insert _ _)
  have hC_sub : bagCons X t' ⊆ bagCons X t := fun _ hc' ↦
    mem_bagCons_iff.mpr (hX ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc'))
  rw [dpCount_def]
  by_cases hs : (sbar ⟨con, hcon_mem⟩).1 = (A con).start
  · rw [ite_eq_left hs, dpCount_def]
    refine Finset.card_bij (fun τ _ w ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩) ?_ ?_ ?_
    · intro τ hτ
      rw [mem_dpSet_iff] at hτ ⊢
      refine ⟨fun v ↦ hτ.1 ⟨v.1, hV_eq.symm ▸ v.2⟩, fun c ↦ ?_, fun c hcm ↦ ?_⟩
      · rw [extZero_cast hsubV, ← hforV]; exact hτ.2.1 ⟨c.1, hC_sub c.2⟩
      · rw [extZero_cast hsubV, ← hsubV]; exact hτ.2.2 c (hforC ▸ hcm)
    · intro τ₁ _ τ₂ _ heq; ext ⟨w, hw⟩; exact congr_fun heq ⟨w, hsubV ▸ hw⟩
    · intro τ' hτ'
      rw [mem_dpSet_iff] at hτ'
      refine ⟨fun w ↦ τ' ⟨w.1, hsubV ▸ w.2⟩, ?_, funext fun _ ↦ rfl⟩
      rw [mem_dpSet_iff]
      refine ⟨fun v ↦ hτ'.1 ⟨v.1, hV_eq ▸ v.2⟩, fun c ↦ ?_, fun c hcm ↦ ?_⟩
      · have hcm := mem_bagCons_iff.mp c.2; rw [hX, Set.mem_insert_iff] at hcm
        rcases hcm with h | h
        · have hce : c = ⟨con, hcon_mem⟩ := Subtype.ext (Sum.inr.inj h)
          rw [hce, hforV, deltaPartial_eq_of_disjoint _ _ _ _ hdisj, hs]
        · rw [extZero_cast hsubV.symm, hforV]; exact hτ'.2.1 ⟨c.1, mem_bagCons_iff.mpr h⟩
      · rw [extZero_cast hsubV.symm, hsubV]; exact hτ'.2.2 c (hforC ▸ hcm)
  · rw [ite_eq_right hs]
    have hemp : dpSet F A φ hTD.isTree r X t α sbar = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun τ hτ ↦ by
        have h2 := (mem_dpSet_iff _ _ _ _ _ _ _ _ _ _).mp hτ |>.2.1 ⟨con, hcon_mem⟩
        rw [hforV, deltaPartial_eq_of_disjoint _ _ _ _ hdisj] at h2; exact hs h2.symm
    rw [hemp, Finset.card_empty]
end LeafAndIntroduce

section ForgetAndJoin
section StepAt
variable {V I : Type*} [DecidableEq V] {S : I → Type*}

/-- Single-variable transition step `stepAt` at constraint `c` on variable `v` with value `b`,
defined in the reachable-state monoid. -/
noncomputable def stepAt (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) (c : I) (v : V) (b : Bool)
    (s' : {x : S c // x ∈ (A c).Reachable}) : {x : S c // x ∈ (A c).Reachable} :=
  (A c).addState (hcomm c) s'
    ⟨(A c).deltaPartial (F.scope c) (φ c) (fun _ ↦ b) {v},
      (A c).deltaPartial_mem_reachable _ _ _ _⟩
lemma stepAt_val (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) (c : I) (v : V) (b : Bool)
    (s' : {x : S c // x ∈ (A c).Reachable}) :
    (stepAt F A φ hcomm c v b s').1 =
      if v ∈ F.scope c then (if xor b (φ c v) then (A c).f1 s'.1 else (A c).f0 s'.1) else s'.1 := by
  obtain ⟨l, hl⟩ := s'.2
  have hs' : s' = ⟨(A c).delta l, (A c).delta_mem_reachable l⟩ := Subtype.ext hl.symm
  dsimp only [stepAt]; rw [hs']
  by_cases hv : v ∈ F.scope c
  · rw [ite_eq_left hv]
    cases hbit : xor b (φ c v)
    · have hdp : (⟨(A c).deltaPartial (F.scope c) (φ c) (fun _ ↦ b) {v},
          (A c).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c).Reachable}) =
          ⟨(A c).delta [false], (A c).delta_mem_reachable [false]⟩ := by
        apply Subtype.ext; change (A c).deltaPartial _ _ _ _ = (A c).delta [false]
        rw [STS.deltaPartial_singleton, ite_eq_left hv, hbit]; rfl
      rw [hdp, STS.addState_delta]
      change (A c).delta (l ++ [false]) = _
      rw [STS.delta_append_singleton_false]; rfl
    · have hdp : (⟨(A c).deltaPartial (F.scope c) (φ c) (fun _ ↦ b) {v},
          (A c).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c).Reachable}) =
          ⟨(A c).delta [true], (A c).delta_mem_reachable [true]⟩ := by
        apply Subtype.ext; change (A c).deltaPartial _ _ _ _ = (A c).delta [true]
        rw [STS.deltaPartial_singleton, ite_eq_left hv, hbit]; rfl
      rw [hdp, STS.addState_delta]
      change (A c).delta (l ++ [true]) = _
      rw [STS.delta_append_singleton_true]; rfl
  · rw [ite_eq_right hv]
    have hdp : (⟨(A c).deltaPartial (F.scope c) (φ c) (fun _ ↦ b) {v},
        (A c).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c).Reachable}) =
        (A c).startReachable := by
      apply Subtype.ext; change (A c).deltaPartial _ _ _ _ = (A c).start
      rw [STS.deltaPartial_singleton, ite_eq_right hv]
    rw [hdp, (A c).addState_start_right (hcomm c)]

/-- Coordinatewise `stepAt` lifting a `StateTuple` from `F₂` to `F₁ ⊆ F₂`. -/
noncomputable def stepTuple (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) {F₁ F₂ : Finset I} (h : F₁ ⊆ F₂) (v : V) (b : Bool)
    (s' : StateTuple A F₂) : StateTuple A F₁ :=
  fun c ↦ stepAt F A φ hcomm c.1 v b (s' ⟨c.1, h c.2⟩)

/-- The finite set `σ_b(v, sbar)` of child state tuples `s'` stepping to `sbar` under `v = b`. -/
noncomputable def preimageStep (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {F₁ F₂ : Finset I} (h : F₁ ⊆ F₂) (b : Bool) (v : V) (sbar : StateTuple A F₁) :
    Finset (StateTuple A F₂) := by
  classical
  exact (stateTupleFinset A F₂).filter fun s' ↦ stepTuple F A φ hcomm h v b s' = sbar
@[simp, grind =]
lemma mem_preimageStep_iff (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)] {F₁ F₂ : Finset I} (h : F₁ ⊆ F₂)
    (b : Bool) (v : V) (sbar : StateTuple A F₁) (s' : StateTuple A F₂) :
    s' ∈ preimageStep F A φ hcomm h b v sbar ↔ stepTuple F A φ hcomm h v b s' = sbar := by
  classical simp [preimageStep]

/-- Reachable states `s` of `A con` whose combination with `α` on `U` lands in `(A con).accepting`.
-/
noncomputable def acceptingForgetStates (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    (con : I) {U : Finset V} (α : U → Bool) : Finset {x : S con // x ∈ (A con).Reachable} := by
  classical
  let sAlpha : {x : S con // x ∈ (A con).Reachable} :=
    ⟨(A con).deltaPartial (F.scope con) (φ con) (extZero α) U,
      (A con).deltaPartial_mem_reachable _ _ _ _⟩
  exact (reachableFinset (A con)).filter fun s ↦
    ((A con).addState (hcomm con) sAlpha s).1 ∈ (A con).accepting
@[simp, grind =]
lemma mem_acceptingForgetStates_iff (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    (con : I) {U : Finset V} (α : U → Bool) (s : {x : S con // x ∈ (A con).Reachable}) :
    s ∈ acceptingForgetStates F A φ hcomm con α ↔
      ((A con).addState (hcomm con)
        ⟨(A con).deltaPartial (F.scope con) (φ con) (extZero α) U,
          (A con).deltaPartial_mem_reachable _ _ _ _⟩ s).1 ∈ (A con).accepting := by
  classical simp [acceptingForgetStates]

/-- Pairs `(s₁, s₂)` of child state tuples whose sum equals `sbar`. -/
noncomputable def joinPairs {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    [∀ c, Finite (S c)] {F₀ F₁ F₂ : Finset I} (h₁ : F₀ ⊆ F₁) (h₂ : F₀ ⊆ F₂)
    (sbar : StateTuple A F₀) : Finset (StateTuple A F₁ × StateTuple A F₂) := by
  classical
  exact (stateTupleFinset A F₁ ×ˢ stateTupleFinset A F₂).filter fun p ↦
    addTuple hcomm (recastTuple h₁ p.1) (recastTuple h₂ p.2) = sbar
@[simp, grind =]
lemma mem_joinPairs_iff {A : ∀ c : I, STS (S c)} (hcomm : ∀ c : I, (A c).IsCommutative)
    [∀ c, Finite (S c)] {F₀ F₁ F₂ : Finset I} (h₁ : F₀ ⊆ F₁) (h₂ : F₀ ⊆ F₂)
    (sbar : StateTuple A F₀) (p : StateTuple A F₁ × StateTuple A F₂) :
    p ∈ joinPairs hcomm h₁ h₂ sbar ↔
      addTuple hcomm (recastTuple h₁ p.1) (recastTuple h₂ p.2) = sbar := by
  classical simp [joinPairs]
end StepAt

section RecTheorems
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] {S : I → Type*}

/-- **Lemma `forgetLemma` (variable case)**: at a forget node `t` with unique child `t'`
forgetting variable `v` (`X t' = insert (.inl v) (X t)`), `dpCount` sums `dpCount t'` over both
extensions `(v ↦ false)` and `(v ↦ true)` and matching preimage tuples `preimageStep`. -/
theorem dpCount_forget_var (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r t t' : J} (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = t') {v : V} (hv : Sum.inl v ∉ X t)
    (hX' : X t' = insert (.inl v) (X t)) (α : bagVars X t → Bool)
    (sbar : StateTuple A (bagCons X t)) :
    let hC_sub : bagCons X t ⊆ bagCons X t' := fun _ hc_mem ↦
      mem_bagCons_iff.mpr (hX' ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc_mem))
    dpCount F A φ hTD.isTree r X t α sbar =
      (∑ s' ∈ preimageStep F A φ hcomm hC_sub false v sbar,
        dpCount F A φ hTD.isTree r X t' (extendVar α v false) s') +
      (∑ s' ∈ preimageStep F A φ hcomm hC_sub true v sbar,
        dpCount F A φ hTD.isTree r X t' (extendVar α v true) s') := by
  classical
  dsimp only
  have hC_sub : bagCons X t ⊆ bagCons X t' := fun _ hc_mem ↦
    mem_bagCons_iff.mpr (hX' ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc_mem))
  have hV_sub : bagVars X t ⊆ bagVars X t' := fun _ hw ↦
    mem_bagVars_iff.mpr (hX' ▸ Set.mem_insert_of_mem _ (mem_bagVars_iff.mp hw))
  have hsubV : subtreeVars hTD.isTree r X t = subtreeVars hTD.isTree r X t' :=
    subtreeVars_eq_of_unique_child_var_subset hc fun _ hw ↦ hX' ▸ Set.mem_insert_of_mem _ hw
  have hforV : forgottenVars hTD.isTree r X t = insert v (forgottenVars hTD.isTree r X t') := by
    ext w; rw [mem_forgottenVars_iff_belowBagSet, Finset.mem_insert,
      mem_forgottenVars_iff_belowBagSet,
      IsForgetNode.belowBagSet_eq_insert hTD hc hv hX']; simp
  have hv_not_for' : v ∉ forgottenVars hTD.isTree r X t' := fun hvb ↦
    ((mem_belowBagSet_iff _).mp (mem_forgottenVars_iff_belowBagSet.mp hvb)).2
      (hX' ▸ Set.mem_insert _ _)
  have hforC : forgottenCons hTD.isTree r X t = forgottenCons hTD.isTree r X t' := by
    ext c; rw [mem_forgottenCons_iff_belowBagSet, mem_forgottenCons_iff_belowBagSet,
      IsForgetNode.belowBagSet_eq_insert hTD hc hv hX']; simp
  have hv_bag' : v ∈ bagVars X t' := mem_bagVars_iff.mpr (hX' ▸ Set.mem_insert _ _)
  have hv_sub' : v ∈ subtreeVars hTD.isTree r X t' :=
    bagVars_subset_subtreeVars hTD.isTree r X t' hv_bag'
  have hv_sub : v ∈ subtreeVars hTD.isTree r X t := hsubV ▸ hv_sub'
  have hstep_dp : ∀ (τ : subtreeVars hTD.isTree r X t → Bool) (b : Bool),
      τ ⟨v, hv_sub⟩ = b → ∀ c : bagCons X t,
      (A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ) (forgottenVars hTD.isTree r X t) =
      (stepAt F A φ hcomm c.1 v b
        ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ) (forgottenVars hTD.isTree r X t'),
          (A c.1).deltaPartial_mem_reachable _ _ _ _⟩).1 := by
    intro τ b hτv c
    have hdisj : Disjoint (forgottenVars hTD.isTree r X t') ({v} : Finset V) :=
      Finset.disjoint_singleton_right.mpr hv_not_for'
    have hfor_eq : forgottenVars hTD.isTree r X t = forgottenVars hTD.isTree r X t' ∪ {v} := by
      rw [hforV, Finset.insert_eq, Finset.union_comm]
    have hadd := (A c.1).deltaPartial_union_disjoint (hcomm c.1) (F.scope c.1) (φ c.1)
      (extZero τ) hdisj
    rw [← hfor_eq] at hadd
    have hval := congrArg Subtype.val hadd; dsimp only at hval; rw [hval]
    dsimp only [stepAt]; congr 2
    exact Subtype.ext (deltaPartial_congr _ _ _ _ fun w hw ↦ by
      have hwv := Finset.mem_singleton.mp (Finset.inter_subset_right hw)
      rw [hwv, extZero_of_mem _ hv_sub, hτv])
  have hcount_b : ∀ b : Bool,
      ((dpSet F A φ hTD.isTree r X t α sbar).filter fun τ ↦ τ ⟨v, hv_sub⟩ = b).card =
        ∑ s' ∈ preimageStep F A φ hcomm hC_sub b v sbar,
          dpCount F A φ hTD.isTree r X t' (extendVar α v b) s' := by
    intro b
    have hcard_eq :
        ((dpSet F A φ hTD.isTree r X t α sbar).filter fun τ ↦ τ ⟨v, hv_sub⟩ = b).card =
          ((preimageStep F A φ hcomm hC_sub b v sbar).sigma
            fun s' ↦ dpSet F A φ hTD.isTree r X t' (extendVar α v b) s').card := by
      refine Finset.card_bij
        (fun τ _ ↦
          let τ' : subtreeVars hTD.isTree r X t' → Bool := fun w ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩
          let s' : StateTuple A (bagCons X t') := fun c ↦
            ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ')
                (forgottenVars hTD.isTree r X t'),
              (A c.1).deltaPartial_mem_reachable _ _ _ _⟩
          ⟨s', τ'⟩) ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter, mem_dpSet_iff] at hτ
        rcases hτ with ⟨⟨hτ1, hτ2, hτ3⟩, hτv⟩
        dsimp only [Finset.mem_sigma]
        have hcon : extZero (fun w : subtreeVars hTD.isTree r X t' ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩) =
            extZero τ := extZero_cast hsubV τ
        have hstep : stepTuple F A φ hcomm hC_sub v b (fun c ↦
            ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1)
                (extZero fun w : subtreeVars hTD.isTree r X t' ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩)
                (forgottenVars hTD.isTree r X t'),
              (A c.1).deltaPartial_mem_reachable _ _ _ _⟩) = sbar := by
          funext c; apply Subtype.ext
          have hst := hstep_dp τ b hτv c
          rw [hτ2 c] at hst
          refine Eq.trans ?_ hst.symm
          dsimp only [stepTuple]
          congr 2
          apply Subtype.ext; change (A c.1).deltaPartial _ _ _ _ = _
          rw [hcon]
        refine Finset.mem_sigma.mpr ⟨(mem_preimageStep_iff ..).mpr hstep, ?_⟩
        rw [mem_dpSet_iff]
        refine ⟨fun w ↦ ?_, fun _ ↦ rfl, fun c hcm ↦ ?_⟩
        · by_cases hwv : w.1 = v
          · have hwe : w = ⟨v, hv_bag'⟩ := Subtype.ext hwv
            rw [hwe, extendVar_self]; exact hτv
          · have hw_bag : w.1 ∈ bagVars X t := by
              have hm := mem_bagVars_iff.mp w.2; rw [hX', Set.mem_insert_iff] at hm
              exact mem_bagVars_iff.mpr (hm.resolve_left fun h ↦ hwv (Sum.inl.inj h))
            rw [extendVar_of_ne (w := w) α v b hwv hw_bag]; exact hτ1 ⟨w.1, hw_bag⟩
        · rw [hcon, ← hsubV]; exact hτ3 c (hforC ▸ hcm)
      · intro τ₁ _ τ₂ _ heq
        have h2 := eq_of_heq (Sigma.ext_iff.mp heq).2
        ext ⟨w, hw⟩; exact congr_fun h2 ⟨w, hsubV ▸ hw⟩
      · intro ⟨s', τ'⟩ hp
        rw [Finset.mem_sigma, mem_preimageStep_iff, mem_dpSet_iff] at hp
        rcases hp with ⟨hstep, hτ'1, hτ'2, hτ'3⟩
        refine ⟨fun w ↦ τ' ⟨w.1, hsubV ▸ w.2⟩, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_dpSet_iff]
          have hcon : extZero (fun w : subtreeVars hTD.isTree r X t ↦ τ' ⟨w.1, hsubV ▸ w.2⟩) =
              extZero τ' := extZero_cast hsubV.symm τ'
          have hτ'v : τ' ⟨v, hv_sub'⟩ = b := by
            have h1 := hτ'1 ⟨v, hv_bag'⟩; rwa [extendVar_self] at h1
          refine ⟨⟨fun w ↦ ?_, fun c ↦ ?_, fun c hcm ↦ ?_⟩, hτ'v⟩
          · have h1 := hτ'1 ⟨w.1, hV_sub w.2⟩
            have hwv : w.1 ≠ v := fun heq ↦ hv (heq ▸ mem_bagVars_iff.mp w.2)
            rwa [extendVar_of_ne (w := ⟨w.1, hV_sub w.2⟩) α v b hwv w.2] at h1
          · rw [hstep_dp (fun w ↦ τ' ⟨w.1, hsubV ▸ w.2⟩) b hτ'v c]
            have hc_s' : (⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1)
                (extZero fun w : subtreeVars hTD.isTree r X t ↦ τ' ⟨w.1, hsubV ▸ w.2⟩)
                (forgottenVars hTD.isTree r X t'),
                (A c.1).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c.1).Reachable}) =
                s' ⟨c.1, hC_sub c.2⟩ := by
              apply Subtype.ext; change (A c.1).deltaPartial _ _ _ _ = _
              rw [hcon]; exact hτ'2 ⟨c.1, hC_sub c.2⟩
            rw [hc_s']; exact congrArg Subtype.val (congr_fun hstep c)
          · rw [hcon, hsubV]; exact hτ'3 c (hforC ▸ hcm)
        · refine Sigma.ext (funext fun c ↦ Subtype.ext ?_) (heq_of_eq rfl)
          dsimp only; exact hτ'2 c
    rw [hcard_eq, Finset.card_sigma]; rfl
  rw [dpCount_def, ← (dpSet F A φ hTD.isTree r X t α sbar).card_filter_add_card_filter_not
    (fun τ ↦ τ ⟨v, hv_sub⟩ = false)]
  have htrue : (dpSet F A φ hTD.isTree r X t α sbar).filter (fun τ ↦ ¬ τ ⟨v, hv_sub⟩ = false) =
      (dpSet F A φ hTD.isTree r X t α sbar).filter (fun τ ↦ τ ⟨v, hv_sub⟩ = true) := by
    ext τ; cases τ ⟨v, hv_sub⟩ <;> simp
  rw [htrue, hcount_b false, hcount_b true]

/-- **Lemma `forgetLemma` (constraint case)**: at a forget node `t` with unique child `t'`
forgetting constraint `con` (`X t' = insert (.inr con) (X t)`), `dpCount` sums `dpCount t'` over all
reachable states `s ∈ acceptingForgetStates` of `A con`. -/
theorem dpCount_forget_con [DecidableEq I] (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c))
    (φ : I → V → Bool) (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r t t' : J} (hc : ∀ c', hTD.isTree.IsChild r t c' ↔ c' = t') {con : I}
    (hcon : Sum.inr con ∉ X t) (hX' : X t' = insert (.inr con) (X t))
    (α : bagVars X t → Bool) (sbar : StateTuple A (bagCons X t)) :
    let hC_sub' : bagCons X t' ⊆ insert con (bagCons X t) := fun _ hc_mem ↦ by
      have hm := mem_bagCons_iff.mp hc_mem; rw [hX', Set.mem_insert_iff] at hm
      exact hm.elim (fun h ↦ (Sum.inr.inj h) ▸ Finset.mem_insert_self _ _)
        (fun h ↦ Finset.mem_insert_of_mem (mem_bagCons_iff.mpr h))
    let α' : bagVars X t' → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr
        (by have hm := mem_bagVars_iff.mp v.2; rw [hX', Set.mem_insert_iff] at hm
            exact hm.resolve_left fun h ↦ by cases h)⟩
    dpCount F A φ hTD.isTree r X t α sbar =
      ∑ s ∈ acceptingForgetStates F A φ hcomm con α,
        dpCount F A φ hTD.isTree r X t' α' (extendTuple hC_sub' sbar s) := by
  classical
  dsimp only
  have hC_sub : bagCons X t ⊆ bagCons X t' := fun _ hc_mem ↦
    mem_bagCons_iff.mpr (hX' ▸ Set.mem_insert_of_mem _ (mem_bagCons_iff.mp hc_mem))
  have hC_sub' : bagCons X t' ⊆ insert con (bagCons X t) := fun _ hc_mem ↦ by
    have hm := mem_bagCons_iff.mp hc_mem; rw [hX', Set.mem_insert_iff] at hm
    exact hm.elim (fun h ↦ (Sum.inr.inj h) ▸ Finset.mem_insert_self _ _)
      (fun h ↦ Finset.mem_insert_of_mem (mem_bagCons_iff.mpr h))
  have hV_eq : bagVars X t' = bagVars X t := by ext v; simp [hX']
  let α' : bagVars X t' → Bool := fun v ↦ α ⟨v.1, hV_eq ▸ v.2⟩
  have hsubV : subtreeVars hTD.isTree r X t = subtreeVars hTD.isTree r X t' :=
    subtreeVars_eq_of_unique_child_var_subset hc fun _ hv ↦ hX' ▸ Set.mem_insert_of_mem _ hv
  have hforV : forgottenVars hTD.isTree r X t = forgottenVars hTD.isTree r X t' := by
    ext v; rw [mem_forgottenVars_iff_belowBagSet, mem_forgottenVars_iff_belowBagSet,
      IsForgetNode.belowBagSet_eq_insert hTD hc hcon hX']; simp
  have hforC : forgottenCons hTD.isTree r X t = insert con (forgottenCons hTD.isTree r X t') := by
    ext c; rw [mem_forgottenCons_iff_belowBagSet, Finset.mem_insert,
      mem_forgottenCons_iff_belowBagSet,
      IsForgetNode.belowBagSet_eq_insert hTD hc hcon hX']; simp
  have hcon_bag' : con ∈ bagCons X t' := mem_bagCons_iff.mpr (hX' ▸ Set.mem_insert _ _)
  have hcon_for : con ∈ forgottenCons hTD.isTree r X t := hforC ▸ Finset.mem_insert_self _ _
  have hsplit_tau : ∀ τ : subtreeVars hTD.isTree r X t → Bool,
      (∀ v : bagVars X t, τ ⟨v.1, bagVars_subset_subtreeVars hTD.isTree r X t v.2⟩ = α v) →
      (A con).deltaPartial (F.scope con) (φ con) (extZero τ) (subtreeVars hTD.isTree r X t) =
        ((A con).addState (hcomm con)
          ⟨(A con).deltaPartial (F.scope con) (φ con) (extZero α) (bagVars X t),
            (A con).deltaPartial_mem_reachable _ _ _ _⟩
          ⟨(A con).deltaPartial (F.scope con) (φ con) (extZero τ)
            (forgottenVars hTD.isTree r X t'),
            (A con).deltaPartial_mem_reachable _ _ _ _⟩).1 := by
    intro τ hτ1
    have hsub_u : subtreeVars hTD.isTree r X t = bagVars X t ∪ forgottenVars hTD.isTree r X t' := by
      rw [← hforV, bagVars_union_forgottenVars]
    have hdisj : Disjoint (bagVars X t) (forgottenVars hTD.isTree r X t') := by
      rw [← hforV]; exact disjoint_bagVars_forgottenVars hTD.isTree r X t
    have hadd := (A con).deltaPartial_union_disjoint (hcomm con) (F.scope con) (φ con)
      (extZero τ) hdisj
    rw [← hsub_u] at hadd
    have hval := congrArg Subtype.val hadd; dsimp only at hval; rw [hval]
    congr 2; apply Subtype.ext
    exact deltaPartial_congr _ _ _ _ fun w hw ↦ by
      have hwb := (Finset.mem_inter.mp hw).2
      rw [extZero_of_mem _ (bagVars_subset_subtreeVars hTD.isTree r X t hwb), extZero_of_mem _ hwb]
      exact hτ1 ⟨w, hwb⟩
  rw [dpCount_def]
  have hcard_eq : (dpSet F A φ hTD.isTree r X t α sbar).card =
      ((acceptingForgetStates F A φ hcomm con α).sigma
        fun s ↦ dpSet F A φ hTD.isTree r X t' α' (extendTuple hC_sub' sbar s)).card := by
    refine Finset.card_bij
      (fun τ _ ↦
        let τ' : subtreeVars hTD.isTree r X t' → Bool := fun w ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩
        ⟨⟨(A con).deltaPartial (F.scope con) (φ con) (extZero τ')
            (forgottenVars hTD.isTree r X t'),
          (A con).deltaPartial_mem_reachable _ _ _ _⟩, τ'⟩) ?_ ?_ ?_
    · intro τ hτ
      rw [mem_dpSet_iff] at hτ; rcases hτ with ⟨hτ1, hτ2, hτ3⟩
      have hcon_eq : extZero (fun w : subtreeVars hTD.isTree r X t' ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩) =
          extZero τ := extZero_cast hsubV τ
      refine Finset.mem_sigma.mpr ⟨(mem_acceptingForgetStates_iff ..).mpr ?_, ?_⟩
      · dsimp only
        have hs_eq : (⟨(A con).deltaPartial (F.scope con) (φ con)
            (extZero fun w : subtreeVars hTD.isTree r X t' ↦ τ ⟨w.1, hsubV.symm ▸ w.2⟩)
            (forgottenVars hTD.isTree r X t'),
            (A con).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A con).Reachable}) =
            ⟨(A con).deltaPartial (F.scope con) (φ con) (extZero τ)
              (forgottenVars hTD.isTree r X t'),
              (A con).deltaPartial_mem_reachable _ _ _ _⟩ := by
          apply Subtype.ext; change (A con).deltaPartial _ _ _ _ = _; rw [hcon_eq]
        rw [hs_eq, ← hsplit_tau τ hτ1]; exact hτ3 con hcon_for
      · rw [mem_dpSet_iff]
        refine ⟨fun v ↦ hτ1 ⟨v.1, hV_eq ▸ v.2⟩, fun c ↦ ?_, fun c hcm ↦ ?_⟩
        · by_cases hcc : c.1 = con
          · have hce : c = ⟨con, hcon_bag'⟩ := Subtype.ext hcc
            rw [hce, extendTuple_self]
          · have hcb : c.1 ∈ bagCons X t := by
              have hm := mem_bagCons_iff.mp c.2; rw [hX', Set.mem_insert_iff] at hm
              exact mem_bagCons_iff.mpr (hm.resolve_left fun h ↦ hcc (Sum.inr.inj h))
            rw [extendTuple_of_ne hC_sub' sbar _ hcc, hcon_eq, ← hforV]; exact hτ2 ⟨c.1, hcb⟩
        · rw [hcon_eq, ← hsubV]; exact hτ3 c (hforC ▸ Finset.mem_insert_of_mem hcm)
    · intro τ₁ _ τ₂ _ heq
      have h2 := eq_of_heq (Sigma.ext_iff.mp heq).2
      ext ⟨w, hw⟩; exact congr_fun h2 ⟨w, hsubV ▸ hw⟩
    · intro ⟨s, τ'⟩ hp
      rw [Finset.mem_sigma, mem_acceptingForgetStates_iff, mem_dpSet_iff] at hp
      rcases hp with ⟨hs_acc, hτ'1, hτ'2, hτ'3⟩
      refine ⟨fun w ↦ τ' ⟨w.1, hsubV ▸ w.2⟩, ?_, ?_⟩
      · rw [mem_dpSet_iff]
        have hcon_eq : extZero (fun w : subtreeVars hTD.isTree r X t ↦ τ' ⟨w.1, hsubV ▸ w.2⟩) =
            extZero τ' := extZero_cast hsubV.symm τ'
        have h1 : ∀ v : bagVars X t,
            τ' ⟨v.1, hsubV ▸ bagVars_subset_subtreeVars hTD.isTree r X t v.2⟩ = α v :=
          fun v ↦ hτ'1 ⟨v.1, hV_eq.symm ▸ v.2⟩
        refine ⟨h1, fun c ↦ ?_, fun c hcm ↦ ?_⟩
        · have hc_ne : c.1 ≠ con := fun heq ↦ hcon (heq ▸ mem_bagCons_iff.mp c.2)
          rw [hcon_eq, hforV]
          have h2 := hτ'2 ⟨c.1, hC_sub c.2⟩; rwa [extendTuple_of_ne hC_sub' sbar s hc_ne] at h2
        · have hcm_cases : c = con ∨ c ∈ forgottenCons hTD.isTree r X t' :=
            Finset.mem_insert.mp (hforC ▸ hcm)
          rcases hcm_cases with rfl | hcm'
          · rw [hsplit_tau _ h1]
            have h2 := hτ'2 ⟨c, hcon_bag'⟩; rw [extendTuple_self] at h2
            have hs_eq : (⟨(A c).deltaPartial (F.scope c) (φ c)
                (extZero fun w : subtreeVars hTD.isTree r X t ↦ τ' ⟨w.1, hsubV ▸ w.2⟩)
                (forgottenVars hTD.isTree r X t'),
                (A c).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c).Reachable}) = s := by
              apply Subtype.ext; change (A c).deltaPartial _ _ _ _ = _
              rw [hcon_eq]; exact h2
            rw [hs_eq]; exact hs_acc
          · rw [hcon_eq, hsubV]; exact hτ'3 c hcm'
      · refine Sigma.ext (Subtype.ext ?_) (heq_of_eq rfl)
        have h2 := hτ'2 ⟨con, hcon_bag'⟩; rwa [extendTuple_self] at h2
  rw [hcard_eq, Finset.card_sigma]; rfl

/-- **Lemma `join-lemma`**: at a join node `t` with distinct children `t₁ ≠ t₂`
(`X t = X t₁ = X t₂`), `dpCount t α sbar` is the convolution over `addTuple` of `dpCount t₁` and
`dpCount t₂`. -/
theorem dpCount_join (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r t t₁ t₂ : J} (hne : t₁ ≠ t₂) (hc : ∀ c, hTD.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂) (α : bagVars X t → Bool)
    (sbar : StateTuple A (bagCons X t)) :
    let hC₁ : bagCons X t ⊆ bagCons X t₁ := fun _ hm ↦
      mem_bagCons_iff.mpr (hX₁ ▸ mem_bagCons_iff.mp hm)
    let hC₂ : bagCons X t ⊆ bagCons X t₂ := fun _ hm ↦
      mem_bagCons_iff.mpr (hX₂ ▸ mem_bagCons_iff.mp hm)
    let α₁ : bagVars X t₁ → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
    let α₂ : bagVars X t₂ → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
    dpCount F A φ hTD.isTree r X t α sbar =
      ∑ p ∈ joinPairs hcomm hC₁ hC₂ sbar,
        dpCount F A φ hTD.isTree r X t₁ α₁ p.1 * dpCount F A φ hTD.isTree r X t₂ α₂ p.2 := by
  classical
  dsimp only
  have hch₁ : hTD.isTree.IsChild r t t₁ := (hc t₁).mpr (Or.inl rfl)
  have hch₂ : hTD.isTree.IsChild r t t₂ := (hc t₂).mpr (Or.inr rfl)
  have hV₁ : bagVars X t₁ = bagVars X t := by ext v; simp [hX₁]
  have hV₂ : bagVars X t₂ = bagVars X t := by ext v; simp [hX₂]
  have hC₁ : bagCons X t ⊆ bagCons X t₁ := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₁ ▸ mem_bagCons_iff.mp hm)
  have hC₂ : bagCons X t ⊆ bagCons X t₂ := fun _ hm ↦
    mem_bagCons_iff.mpr (hX₂ ▸ mem_bagCons_iff.mp hm)
  let α₁ : bagVars X t₁ → Bool := fun v ↦ α ⟨v.1, hV₁ ▸ v.2⟩
  let α₂ : bagVars X t₂ → Bool := fun v ↦ α ⟨v.1, hV₂ ▸ v.2⟩
  have hforV_union : forgottenVars hTD.isTree r X t =
      forgottenVars hTD.isTree r X t₁ ∪ forgottenVars hTD.isTree r X t₂ := by
    ext v; rw [mem_forgottenVars_iff_belowBagSet, Finset.mem_union,
      mem_forgottenVars_iff_belowBagSet, mem_forgottenVars_iff_belowBagSet,
      IsJoinNode.belowBagSet_eq_union hTD hc hX₁ hX₂]; rfl
  have hforV_disj : Disjoint (forgottenVars hTD.isTree r X t₁)
      (forgottenVars hTD.isTree r X t₂) := Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    Set.disjoint_left.mp (IsJoinNode.disjoint_belowBagSet hTD hch₁ hch₂ hne)
      (mem_forgottenVars_iff_belowBagSet.mp hv₁) (mem_forgottenVars_iff_belowBagSet.mp hv₂)
  have hforC_union : forgottenCons hTD.isTree r X t =
      forgottenCons hTD.isTree r X t₁ ∪ forgottenCons hTD.isTree r X t₂ := by
    ext c; rw [mem_forgottenCons_iff_belowBagSet, Finset.mem_union,
      mem_forgottenCons_iff_belowBagSet, mem_forgottenCons_iff_belowBagSet,
      IsJoinNode.belowBagSet_eq_union hTD hc hX₁ hX₂]; rfl
  have hsubV₁_sub : subtreeVars hTD.isTree r X t₁ ⊆ subtreeVars hTD.isTree r X t := fun _ hv ↦ by
    obtain ⟨s, hs, hvs⟩ := mem_subtreeVars_iff.mp hv
    exact mem_subtreeVars_iff.mpr ⟨s, hTD.isTree.isAncestor_trans hch₁.isAncestor hs, hvs⟩
  have hsubV₂_sub : subtreeVars hTD.isTree r X t₂ ⊆ subtreeVars hTD.isTree r X t := fun _ hv ↦ by
    obtain ⟨s, hs, hvs⟩ := mem_subtreeVars_iff.mp hv
    exact mem_subtreeVars_iff.mpr ⟨s, hTD.isTree.isAncestor_trans hch₂.isAncestor hs, hvs⟩
  have hsubV_union : subtreeVars hTD.isTree r X t =
      subtreeVars hTD.isTree r X t₁ ∪ subtreeVars hTD.isTree r X t₂ := by
    rw [← bagVars_union_forgottenVars, hforV_union]; ext v
    simp only [Finset.mem_union, ← bagVars_union_forgottenVars, hV₁, hV₂]; tauto
  have hsubV_inter : ∀ v, v ∈ subtreeVars hTD.isTree r X t₁ → v ∈ subtreeVars hTD.isTree r X t₂ →
      v ∈ bagVars X t := fun v hv₁ hv₂ ↦ by
    by_contra hvt
    exact Finset.disjoint_left.mp hforV_disj
      (mem_forgottenVars_iff.mpr ⟨mem_subtreeVars_iff.mp hv₁, by rwa [← hX₁, ← mem_bagVars_iff]⟩)
      (mem_forgottenVars_iff.mpr ⟨mem_subtreeVars_iff.mp hv₂, by rwa [← hX₂, ← mem_bagVars_iff]⟩)
  have hsum_eq :
      (∑ p ∈ joinPairs hcomm hC₁ hC₂ sbar,
        dpCount F A φ hTD.isTree r X t₁ α₁ p.1 * dpCount F A φ hTD.isTree r X t₂ α₂ p.2) =
      ((joinPairs hcomm hC₁ hC₂ sbar).sigma fun p ↦
        dpSet F A φ hTD.isTree r X t₁ α₁ p.1 ×ˢ
          dpSet F A φ hTD.isTree r X t₂ α₂ p.2).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_product, dpCount_def, dpCount_def]
  rw [dpCount_def, hsum_eq]
  refine Finset.card_bij
    (fun τ _ ↦
      let τ₁ : subtreeVars hTD.isTree r X t₁ → Bool := fun w ↦ τ ⟨w.1, hsubV₁_sub w.2⟩
      let τ₂ : subtreeVars hTD.isTree r X t₂ → Bool := fun w ↦ τ ⟨w.1, hsubV₂_sub w.2⟩
      let s₁ : StateTuple A (bagCons X t₁) := fun c ↦
        ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ₁) (forgottenVars hTD.isTree r X t₁),
          (A c.1).deltaPartial_mem_reachable _ _ _ _⟩
      let s₂ : StateTuple A (bagCons X t₂) := fun c ↦
        ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ₂) (forgottenVars hTD.isTree r X t₂),
          (A c.1).deltaPartial_mem_reachable _ _ _ _⟩
      ⟨(s₁, s₂), (τ₁, τ₂)⟩) ?_ ?_ ?_
  · intro τ hτ
    rw [mem_dpSet_iff] at hτ; rcases hτ with ⟨hτ1, hτ2, hτ3⟩
    rw [Finset.mem_sigma, mem_joinPairs_iff, Finset.mem_product]
    have hcon₁ : ∀ w ∈ subtreeVars hTD.isTree r X t₁,
        extZero (fun x : subtreeVars hTD.isTree r X t₁ ↦ τ ⟨x.1, hsubV₁_sub x.2⟩) w = extZero τ w :=
      fun w hw ↦ by rw [extZero_of_mem _ hw, extZero_of_mem _ (hsubV₁_sub hw)]
    have hcon₂ : ∀ w ∈ subtreeVars hTD.isTree r X t₂,
        extZero (fun x : subtreeVars hTD.isTree r X t₂ ↦ τ ⟨x.1, hsubV₂_sub x.2⟩) w = extZero τ w :=
      fun w hw ↦ by rw [extZero_of_mem _ hw, extZero_of_mem _ (hsubV₂_sub hw)]
    refine ⟨funext fun c ↦ Subtype.ext ?_, ⟨?_, ?_⟩⟩
    · have hadd := (A c.1).deltaPartial_union_disjoint (hcomm c.1) (F.scope c.1) (φ c.1)
        (extZero τ) hforV_disj
      rw [← hforV_union] at hadd
      have hval := congrArg Subtype.val hadd; dsimp only at hval
      rw [hτ2 c] at hval
      refine Eq.trans ?_ hval.symm
      dsimp only [addTuple, recastTuple]; congr 2
      · exact Subtype.ext (deltaPartial_congr _ _ _ _ fun w hw ↦
          hcon₁ w (forgottenVars_subset_subtreeVars hTD.isTree r X t₁
            (Finset.inter_subset_right hw)))
      · exact Subtype.ext (deltaPartial_congr _ _ _ _ fun w hw ↦
          hcon₂ w (forgottenVars_subset_subtreeVars hTD.isTree r X t₂
            (Finset.inter_subset_right hw)))
    · rw [mem_dpSet_iff]
      refine ⟨fun v ↦ hτ1 ⟨v.1, hV₁ ▸ v.2⟩, fun _ ↦ rfl, fun c hcm ↦ ?_⟩
      have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F hTD hcm
      have hinter₁ : F.scope c ∩ subtreeVars hTD.isTree r X t₁ =
          F.scope c ∩ subtreeVars hTD.isTree r X t :=
        (Finset.inter_eq_left.mpr hsc).trans
          (Finset.inter_eq_left.mpr (hsc.trans hsubV₁_sub)).symm
      rw [deltaPartial_congr _ _ _ _ fun w hw ↦ hcon₁ w (Finset.inter_subset_right hw),
        deltaPartial_inter_eq _ _ _ _ hinter₁]
      exact hτ3 c (hforC_union ▸ Finset.mem_union_left _ hcm)
    · rw [mem_dpSet_iff]
      refine ⟨fun v ↦ hτ1 ⟨v.1, hV₂ ▸ v.2⟩, fun _ ↦ rfl, fun c hcm ↦ ?_⟩
      have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F hTD hcm
      have hinter₂ : F.scope c ∩ subtreeVars hTD.isTree r X t₂ =
          F.scope c ∩ subtreeVars hTD.isTree r X t :=
        (Finset.inter_eq_left.mpr hsc).trans
          (Finset.inter_eq_left.mpr (hsc.trans hsubV₂_sub)).symm
      rw [deltaPartial_congr _ _ _ _ fun w hw ↦ hcon₂ w (Finset.inter_subset_right hw),
        deltaPartial_inter_eq _ _ _ _ hinter₂]
      exact hτ3 c (hforC_union ▸ Finset.mem_union_right _ hcm)
  · intro τ₁ _ τ₂ _ heq
    have hpair := eq_of_heq (Sigma.ext_iff.mp heq).2
    ext ⟨w, hw⟩; rw [hsubV_union, Finset.mem_union] at hw
    rcases hw with hw₁ | hw₂
    · exact congr_fun (congrArg Prod.fst hpair) ⟨w, hw₁⟩
    · exact congr_fun (congrArg Prod.snd hpair) ⟨w, hw₂⟩
  · intro ⟨⟨s₁, s₂⟩, ⟨τ₁, τ₂⟩⟩ hp
    rw [Finset.mem_sigma, mem_joinPairs_iff, Finset.mem_product, mem_dpSet_iff,
      mem_dpSet_iff] at hp
    rcases hp with ⟨hadd, ⟨hτ₁1, hτ₁2, hτ₁3⟩, ⟨hτ₂1, hτ₂2, hτ₂3⟩⟩
    let τ : subtreeVars hTD.isTree r X t → Bool := fun w ↦
      if hw₁ : w.1 ∈ subtreeVars hTD.isTree r X t₁ then τ₁ ⟨w.1, hw₁⟩
      else τ₂ ⟨w.1, (Finset.mem_union.mp (hsubV_union ▸ w.2)).resolve_left hw₁⟩
    have hτ_eq₁ : ∀ w : subtreeVars hTD.isTree r X t₁, τ ⟨w.1, hsubV₁_sub w.2⟩ = τ₁ w :=
      fun w ↦ dite_eq_left w.2
    have hτ_eq₂ : ∀ w : subtreeVars hTD.isTree r X t₂, τ ⟨w.1, hsubV₂_sub w.2⟩ = τ₂ w := by
      intro w; dsimp only [τ]
      by_cases hw₁ : w.1 ∈ subtreeVars hTD.isTree r X t₁
      · rw [dite_eq_left hw₁]
        have hwb := hsubV_inter w.1 hw₁ w.2
        exact (hτ₁1 ⟨w.1, hV₁.symm ▸ hwb⟩).trans (hτ₂1 ⟨w.1, hV₂.symm ▸ hwb⟩).symm
      · rw [dite_eq_right hw₁]
    have hcon₁ : ∀ w ∈ subtreeVars hTD.isTree r X t₁, extZero τ w = extZero τ₁ w :=
      fun w hw ↦ by rw [extZero_of_mem _ (hsubV₁_sub hw), extZero_of_mem _ hw, hτ_eq₁ ⟨w, hw⟩]
    have hcon₂ : ∀ w ∈ subtreeVars hTD.isTree r X t₂, extZero τ w = extZero τ₂ w :=
      fun w hw ↦ by rw [extZero_of_mem _ (hsubV₂_sub hw), extZero_of_mem _ hw, hτ_eq₂ ⟨w, hw⟩]
    refine ⟨τ, ?_, ?_⟩
    · rw [mem_dpSet_iff]
      refine ⟨fun v ↦ ?_, fun c ↦ ?_, fun c hcm ↦ ?_⟩
      · have hv_b₁ : v.1 ∈ bagVars X t₁ := hV₁.symm ▸ v.2
        have hv₁ := bagVars_subset_subtreeVars hTD.isTree r X t₁ hv_b₁
        rw [hτ_eq₁ ⟨v.1, hv₁⟩]; exact hτ₁1 ⟨v.1, hv_b₁⟩
      · have hadd_dp := (A c.1).deltaPartial_union_disjoint (hcomm c.1) (F.scope c.1) (φ c.1)
          (extZero τ) hforV_disj
        rw [← hforV_union] at hadd_dp
        have hval := congrArg Subtype.val hadd_dp; dsimp only at hval; rw [hval]
        have h1 : (A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ)
            (forgottenVars hTD.isTree r X t₁) = (s₁ ⟨c.1, hC₁ c.2⟩).1 := by
          rw [deltaPartial_congr _ _ _ _ fun w hw ↦ hcon₁ w
            (forgottenVars_subset_subtreeVars hTD.isTree r X t₁ (Finset.inter_subset_right hw))]
          exact hτ₁2 ⟨c.1, hC₁ c.2⟩
        have h2 : (A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ)
            (forgottenVars hTD.isTree r X t₂) = (s₂ ⟨c.1, hC₂ c.2⟩).1 := by
          rw [deltaPartial_congr _ _ _ _ fun w hw ↦ hcon₂ w
            (forgottenVars_subset_subtreeVars hTD.isTree r X t₂ (Finset.inter_subset_right hw))]
          exact hτ₂2 ⟨c.1, hC₂ c.2⟩
        have hsub_eq : ((A c.1).addState (hcomm c.1)
            ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ)
              (forgottenVars hTD.isTree r X t₁),
              (A c.1).deltaPartial_mem_reachable _ _ _ _⟩
            ⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1) (extZero τ)
              (forgottenVars hTD.isTree r X t₂),
              (A c.1).deltaPartial_mem_reachable _ _ _ _⟩).1 =
            ((A c.1).addState (hcomm c.1) (s₁ ⟨c.1, hC₁ c.2⟩) (s₂ ⟨c.1, hC₂ c.2⟩)).1 := by
          congr 2 <;> exact Subtype.ext (by assumption)
        exact hsub_eq.trans (congrArg Subtype.val (congr_fun hadd c))
      · rw [hforC_union, Finset.mem_union] at hcm
        rcases hcm with hcm₁ | hcm₂
        · have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F hTD hcm₁
          have hinter₁ : F.scope c ∩ subtreeVars hTD.isTree r X t =
              F.scope c ∩ subtreeVars hTD.isTree r X t₁ :=
            (Finset.inter_eq_left.mpr (hsc.trans hsubV₁_sub)).trans
              (Finset.inter_eq_left.mpr hsc).symm
          rw [deltaPartial_inter_eq _ _ _ _ hinter₁,
            deltaPartial_congr _ _ _ _ fun w hw ↦ hcon₁ w (Finset.inter_subset_right hw)]
          exact hτ₁3 c hcm₁
        · have hsc := scope_subset_subtreeVars_of_mem_forgottenCons F hTD hcm₂
          have hinter₂ : F.scope c ∩ subtreeVars hTD.isTree r X t =
              F.scope c ∩ subtreeVars hTD.isTree r X t₂ :=
            (Finset.inter_eq_left.mpr (hsc.trans hsubV₂_sub)).trans
              (Finset.inter_eq_left.mpr hsc).symm
          rw [deltaPartial_inter_eq _ _ _ _ hinter₂,
            deltaPartial_congr _ _ _ _ fun w hw ↦ hcon₂ w (Finset.inter_subset_right hw)]
          exact hτ₂3 c hcm₂
    · have hτ₁_eq : (fun w : subtreeVars hTD.isTree r X t₁ ↦ τ ⟨w.1, hsubV₁_sub w.2⟩) = τ₁ :=
        funext hτ_eq₁
      have hτ₂_eq : (fun w : subtreeVars hTD.isTree r X t₂ ↦ τ ⟨w.1, hsubV₂_sub w.2⟩) = τ₂ :=
        funext hτ_eq₂
      have hs₁_eq : (fun c : bagCons X t₁ ↦
          (⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1)
              (extZero fun w : subtreeVars hTD.isTree r X t₁ ↦ τ ⟨w.1, hsubV₁_sub w.2⟩)
              (forgottenVars hTD.isTree r X t₁),
            (A c.1).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c.1).Reachable})) = s₁ :=
        funext fun c ↦ Subtype.ext (by
          change (A c.1).deltaPartial _ _ _ _ = _
          rw [hτ₁_eq]; exact hτ₁2 c)
      have hs₂_eq : (fun c : bagCons X t₂ ↦
          (⟨(A c.1).deltaPartial (F.scope c.1) (φ c.1)
              (extZero fun w : subtreeVars hTD.isTree r X t₂ ↦ τ ⟨w.1, hsubV₂_sub w.2⟩)
              (forgottenVars hTD.isTree r X t₂),
            (A c.1).deltaPartial_mem_reachable _ _ _ _⟩ : {x // x ∈ (A c.1).Reachable})) = s₂ :=
        funext fun c ↦ Subtype.ext (by
          change (A c.1).deltaPartial _ _ _ _ = _
          rw [hτ₂_eq]; exact hτ₂2 c)
      exact Sigma.ext (Prod.ext hs₁_eq hs₂_eq) (heq_of_eq (Prod.ext hτ₁_eq hτ₂_eq))

/-- Explicit double-sum indicator form of `dpCount_join`. -/
theorem dpCount_join_ite (F : ConstraintSystem V I) (A : ∀ c : I, STS (S c)) (φ : I → V → Bool)
    (hcomm : ∀ c : I, (A c).IsCommutative) [∀ c, Finite (S c)]
    {T : SimpleGraph J} {X : J → Set (V ⊕ I)} (hTD : F.incidenceGraph.IsTreeDecomposition T X)
    {r t t₁ t₂ : J} (hne : t₁ ≠ t₂) (hc : ∀ c, hTD.isTree.IsChild r t c ↔ c = t₁ ∨ c = t₂)
    (hX₁ : X t = X t₁) (hX₂ : X t = X t₂) (α : bagVars X t → Bool)
    (sbar : StateTuple A (bagCons X t)) :
    let hC₁ : bagCons X t ⊆ bagCons X t₁ := fun _ hm ↦
      mem_bagCons_iff.mpr (hX₁ ▸ mem_bagCons_iff.mp hm)
    let hC₂ : bagCons X t ⊆ bagCons X t₂ := fun _ hm ↦
      mem_bagCons_iff.mpr (hX₂ ▸ mem_bagCons_iff.mp hm)
    let α₁ : bagVars X t₁ → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr (hX₁.symm ▸ mem_bagVars_iff.mp v.2)⟩
    let α₂ : bagVars X t₂ → Bool := fun v ↦
      α ⟨v.1, mem_bagVars_iff.mpr (hX₂.symm ▸ mem_bagVars_iff.mp v.2)⟩
    dpCount F A φ hTD.isTree r X t α sbar =
      ∑ s₁ ∈ stateTupleFinset A (bagCons X t₁), ∑ s₂ ∈ stateTupleFinset A (bagCons X t₂),
        by
          classical
          exact if addTuple hcomm (recastTuple hC₁ s₁) (recastTuple hC₂ s₂) = sbar then
            dpCount F A φ hTD.isTree r X t₁ α₁ s₁ * dpCount F A φ hTD.isTree r X t₂ α₂ s₂
          else 0 := by
  classical
  dsimp only
  rw [dpCount_join F A φ hcomm hTD hne hc hX₁ hX₂ α sbar, ← Finset.sum_product']
  rw [joinPairs, Finset.sum_filter]
end RecTheorems
end ForgetAndJoin
end DPRecurrence


end Papers.arxiv_2502_00434
