module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19226.TypicalConnectivity

/-!
# `k`-Vertex-Connected Graph Subsets and the Double-Diamond Graph

Formalization of `k`-vertex-connected vertex subsets of a simple graph as a connectivity lattice in
`Set V`, together with the seven-vertex double-diamond graph counterexample refuting `(CL0)`,
`(CL1)`, and typical connectivity at `k = 2`, corresponding to Example `\label{exaJ}` in Section 3
of *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and Bernardus A. Wessels
(`arXiv:2501.19226`, lines 620–637) inside `namespace Papers.arxiv_2501_19226` under standard
Lean axioms.

## Main declarations

- **`k`-vertex-connected subsets as a connectivity:** `IsKVertexConnected`,
  `isKVertexConnected_zero_iff`, `isKVertexConnected_succ_iff`,
  `isConnectivity_setOf_isKVertexConnected`, `not_isCl0_setOf_isKVertexConnected`.
- **Seven-vertex double-diamond graph and failure of `(CL1)`:** `doubleDiamondAdj`,
  `doubleDiamondGraph`, `instDecidableAdjDoubleDiamondGraph`, `leftDiamond`, `rightDiamond`,
  `isKVertexConnected_two_leftDiamond`, `isKVertexConnected_two_rightDiamond`,
  `leftDiamond_inter_rightDiamond_nonempty`, `not_isKVertexConnected_two_union_diamonds`,
  `not_isCl1_isKVertexConnected_two_doubleDiamondGraph`,
  `not_isTypicalConnectivity_isKVertexConnected_two_doubleDiamondGraph`.
- **Cardinality-guard comparison:** `isKVertexConnected_two_pair_of_adj`,
  `setOf_isKVertexConnected_two_doubleDiamondGraph_card_gt_two`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`, Section 3, lines 620–637):
- `\label{exaJ}` (lines 620–637): `IsKVertexConnected`, `isConnectivity_setOf_isKVertexConnected`,
  `not_isCl0_setOf_isKVertexConnected`, `doubleDiamondGraph`, `leftDiamond`, `rightDiamond`,
  `isKVertexConnected_two_leftDiamond`, `isKVertexConnected_two_rightDiamond`,
  `not_isKVertexConnected_two_union_diamonds`,
  `not_isCl1_isKVertexConnected_two_doubleDiamondGraph`,
  `not_isTypicalConnectivity_isKVertexConnected_two_doubleDiamondGraph`,
  `isKVertexConnected_two_pair_of_adj`,
  `setOf_isKVertexConnected_two_doubleDiamondGraph_card_gt_two`.

## Formalization Notes

- **`arXiv:2501.19226`, `main.tex`, Example `\label{exaJ}`, lines 621 & 636 (2-element edge
  subsets under literal vertex-deletion wording):** Line 621 defines a connected vertex subset `C`
  to be `k`-connected when it remains connected (and nonempty) after removing up to `k - 1`
  vertices (`IsKVertexConnected`), without Diestel's cardinality guard `k < |C|`. Under the literal
  definition at `k = 2`, removing one vertex from an adjacent pair `{u, v}` leaves a connected
  singleton (`isKVertexConnected_two_pair_of_adj`), whereas imposing `k < |C|` yields the two
  diamonds as the unique 2-connected subsets
  (`setOf_isKVertexConnected_two_doubleDiamondGraph_card_gt_two`). Both `IsConnectivity` and the
  failure of `(CL0)` and `(CL1)` hold already for the literal definition
  (`isConnectivity_setOf_isKVertexConnected`,
  `not_isCl1_isKVertexConnected_two_doubleDiamondGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### `k`-Vertex-Connected Graph Subsets and the Double-Diamond Graph -/

section KVertexConnectedSubsets

/-- A vertex subset `C` of a simple graph `G` is `k`-vertex-connected when `G.induce C` is connected
and remains connected upon deleting any finite set `F` of fewer than `k` vertices. -/
def IsKVertexConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) (C : Set V) : Prop :=
  (G.induce C).Connected ∧ ∀ F : Finset V, F.card < k → (G.induce (C \ (F : Set V))).Connected
lemma isKVertexConnected_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (C : Set V) :
    IsKVertexConnected G k C ↔
      (G.induce C).Connected ∧
        ∀ F : Finset V, F.card < k → (G.induce (C \ (F : Set V))).Connected := Iff.rfl
@[simp, grind =] lemma isKVertexConnected_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {C : Set V} :
    IsKVertexConnected G k C ↔
      (G.induce C).Connected ∧
        ∀ F : Finset V, F.card < k → (G.induce (C \ (F : Set V))).Connected := Iff.rfl

/-- At `k = 0`, `IsKVertexConnected G 0 C` coincides with `(G.induce C).Connected`. -/
lemma isKVertexConnected_zero_iff {V : Type*} {G : SimpleGraph V} {C : Set V} :
    IsKVertexConnected G 0 C ↔ (G.induce C).Connected := by
  simp [isKVertexConnected_iff]

/-- At `k + 1`, `IsKVertexConnected G (k + 1) C` holds iff deleting any `F : Finset V` with
`F.card ≤ k` leaves `G.induce (C \ F)` connected. -/
lemma isKVertexConnected_succ_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {C : Set V} :
    IsKVertexConnected G (k + 1) C ↔
      ∀ F : Finset V, F.card ≤ k → (G.induce (C \ (F : Set V))).Connected := by
  rw [isKVertexConnected_iff]
  refine ⟨fun ⟨_, h⟩ F hF ↦ h F (Nat.lt_succ_of_le hF), fun h ↦ ⟨?_, fun F hF ↦
    h F (Nat.le_of_lt_succ hF)⟩⟩
  have h0 := h ∅ (Nat.zero_le k)
  rwa [Finset.coe_empty, Set.sdiff_empty] at h0

/-- For every simple graph `G` and every `k : ℕ`, the family
`{C : Set V | IsKVertexConnected G k C}` of `k`-vertex-connected subsets is a connectivity in
`Set V`. -/
theorem isConnectivity_setOf_isKVertexConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsConnectivity {C : Set V | IsKVertexConnected G k C} := by
  rw [isConnectivity_iff, isSubchainmail_iff_forall_isMail_exists]
  intro M hM
  obtain ⟨⟨m₀, hm₀⟩, S, hS⟩ := isMail_iff.mp hM
  let Z : Set (Set V) := (↑) '' M
  refine ⟨⋃₀ Z, isKVertexConnected_iff.mpr ⟨?_, fun F hFk ↦ ?_⟩, isLUB_sSup Z⟩
  · obtain ⟨⟨v, hvS⟩⟩ := S.2.1.nonempty
    have hinter : (⋂₀ Z).Nonempty :=
      ⟨v, Set.mem_sInter.mpr (by rintro _ ⟨m, hm, rfl⟩; exact hS m hm hvS)⟩
    exact simpleGraph_connected_induce_sUnion ⟨m₀.1, m₀, hm₀, rfl⟩
      (by rintro _ ⟨m, -, rfl⟩; exact m.2.1) hinter
  · obtain ⟨⟨w, hwS⟩⟩ := (S.2.2 F hFk).nonempty
    let Z' : Set (Set V) := (fun C ↦ C \ (F : Set V)) '' Z
    have hZ'_eq : ⋃₀ Z' = (⋃₀ Z) \ (F : Set V) := by
      ext x
      constructor
      · rintro ⟨_, ⟨C, hCZ, rfl⟩, hxC, hxF⟩
        exact ⟨⟨C, hCZ, hxC⟩, hxF⟩
      · rintro ⟨⟨C, hCZ, hxC⟩, hxF⟩
        exact ⟨C \ (F : Set V), ⟨C, hCZ, rfl⟩, hxC, hxF⟩
    have hinter' : (⋂₀ Z').Nonempty := by
      refine ⟨w, Set.mem_sInter.mpr ?_⟩
      rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨hS m hm hwS.1, hwS.2⟩
    rw [← hZ'_eq]
    exact simpleGraph_connected_induce_sUnion ⟨m₀.1 \ (F : Set V), m₀.1, ⟨m₀, hm₀, rfl⟩, rfl⟩
      (by rintro _ ⟨_, ⟨m, -, rfl⟩, rfl⟩; exact m.2.2 F hFk) hinter'

/-- The empty vertex set is never `k`-vertex-connected, so `(CL0)` fails for every `G` and `k`. -/
theorem not_isCl0_setOf_isKVertexConnected {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ¬ IsCl0 {C : Set V | IsKVertexConnected G k C} := by
  rw [isCl0_iff]
  intro h0
  obtain ⟨⟨v, hv⟩⟩ := h0.1.nonempty
  exact hv

/-- Boolean adjacency matrix of the seven-vertex double-diamond graph on `Fin 7` consisting of two
four-cycles `0 - 1 - 3 - 2 - 0` and `3 - 4 - 6 - 5 - 3` sharing vertex `3`. -/
def doubleDiamondAdj : Fin 7 → Fin 7 → Bool
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 3 | 3, 1 | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 6 | 6, 4 | 5, 6 | 6, 5 => true
  | _, _ => false

/-- Seven-vertex double-diamond simple graph on `Fin 7` formed by two four-cycles sharing vertex
`3`. -/
def doubleDiamondGraph : SimpleGraph (Fin 7) where
  Adj u v := doubleDiamondAdj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

@[simp, grind =] lemma doubleDiamondGraph_adj_iff {u v : Fin 7} :
    doubleDiamondGraph.Adj u v ↔ doubleDiamondAdj u v = true := Iff.rfl

/-- Decidable adjacency relation on `doubleDiamondGraph`. -/
scoped instance instDecidableAdjDoubleDiamondGraph : DecidableRel doubleDiamondGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (doubleDiamondAdj u v = true))

/-- Left four-cycle `{0, 1, 2, 3}` of `doubleDiamondGraph`. -/
def leftDiamond : Set (Fin 7) := {0, 1, 2, 3}
lemma leftDiamond_def : leftDiamond = ({0, 1, 2, 3} : Set (Fin 7)) := rfl
@[simp, grind =] lemma mem_leftDiamond_iff {v : Fin 7} :
    v ∈ leftDiamond ↔ v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simp [leftDiamond_def]

/-- Right four-cycle `{3, 4, 5, 6}` of `doubleDiamondGraph`. -/
def rightDiamond : Set (Fin 7) := {3, 4, 5, 6}
lemma rightDiamond_def : rightDiamond = ({3, 4, 5, 6} : Set (Fin 7)) := rfl
@[simp, grind =] lemma mem_rightDiamond_iff {v : Fin 7} :
    v ∈ rightDiamond ↔ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by simp [rightDiamond_def]

private lemma reachable_induce_of_eq_or_adj {V : Type*} {G : SimpleGraph V} {T : Set V}
    (u v : ↥T) (h : u.1 = v.1 ∨ G.Adj u.1 v.1) :
    (G.induce T).Reachable u v := by
  rcases h with heq | hadj
  · exact Subtype.ext heq ▸ SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable hadj

private lemma connected_induce_of_hub {V : Type*} {G : SimpleGraph V} {T : Set V} {h : V}
    (hh : h ∈ T) (hadj : ∀ x ∈ T, x = h ∨ G.Adj h x) :
    (G.induce T).Connected := by
  let hT : ↥T := ⟨h, hh⟩
  have hreach : ∀ x : ↥T, (G.induce T).Reachable hT x := fun x ↦
    reachable_induce_of_eq_or_adj hT x
      ((hadj x.1 x.2).imp Eq.symm id)
  exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨hT⟩ }

private lemma isKVertexConnected_two_of_fourCycle {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac_ne : a ≠ c) (hbd_ne : b ≠ d) :
    IsKVertexConnected G 2 ({a, b, c, d} : Set V) := by
  classical
  rw [isKVertexConnected_succ_iff]
  intro F hF
  let T : Set V := ({a, b, c, d} : Set V) \ (F : Set V)
  have hmemT : ∀ x ∈ T, (x = a ∨ x = b ∨ x = c ∨ x = d) ∧ x ∉ F := fun x hx ↦
    ⟨by simpa using hx.1, hx.2⟩
  by_cases haF : a ∈ F
  · have hc_not : c ∉ F := fun hcF ↦ hac_ne (Finset.card_le_one.mp hF a haF c hcF)
    refine connected_induce_of_hub (h := c) ⟨by simp, hc_not⟩ fun x hxT ↦ ?_
    obtain ⟨rfl | rfl | rfl | rfl, hxF⟩ := hmemT x hxT
    · exact absurd haF hxF
    · exact Or.inr hbc.symm
    · exact Or.inl rfl
    · exact Or.inr hcd
  · by_cases hcF : c ∈ F
    · refine connected_induce_of_hub (h := a) ⟨by simp, haF⟩ fun x hxT ↦ ?_
      obtain ⟨rfl | rfl | rfl | rfl, hxF⟩ := hmemT x hxT
      · exact Or.inl rfl
      · exact Or.inr hab
      · exact absurd hcF hxF
      · exact Or.inr hda.symm
    · have hbd : b ∉ F ∨ d ∉ F := by
        by_contra hboth; push Not at hboth
        exact hbd_ne (Finset.card_le_one.mp hF b hboth.1 d hboth.2)
      let aT : ↥T := ⟨a, by simp, haF⟩
      let cT : ↥T := ⟨c, by simp, hcF⟩
      have hac_reach : (G.induce T).Reachable aT cT := by
        rcases hbd with hbF | hdF
        · let bT : ↥T := ⟨b, by simp, hbF⟩
          exact (reachable_induce_of_eq_or_adj aT bT (Or.inr hab)).trans
            (reachable_induce_of_eq_or_adj bT cT (Or.inr hbc))
        · let dT : ↥T := ⟨d, by simp, hdF⟩
          exact (reachable_induce_of_eq_or_adj aT dT (Or.inr hda.symm)).trans
            (reachable_induce_of_eq_or_adj dT cT (Or.inr hcd.symm))
      have hreach : ∀ x : ↥T, (G.induce T).Reachable aT x := fun x ↦ by
        obtain ⟨hx_eq | hx_eq | hx_eq | hx_eq, -⟩ := hmemT x.1 x.2
        · exact reachable_induce_of_eq_or_adj aT x (Or.inl hx_eq.symm)
        · exact reachable_induce_of_eq_or_adj aT x (Or.inr (hx_eq.symm ▸ hab))
        · exact hac_reach.trans (reachable_induce_of_eq_or_adj cT x (Or.inl hx_eq.symm))
        · exact reachable_induce_of_eq_or_adj aT x (Or.inr (hx_eq.symm ▸ hda.symm))
      exact { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v), nonempty := ⟨aT⟩ }

/-- The left diamond `{0, 1, 2, 3}` is 2-vertex-connected in `doubleDiamondGraph`. -/
theorem isKVertexConnected_two_leftDiamond :
    IsKVertexConnected doubleDiamondGraph 2 leftDiamond := by
  have heq : leftDiamond = ({0, 1, 3, 2} : Set (Fin 7)) := by ext v; fin_cases v <;> simp
  rw [heq]
  exact isKVertexConnected_two_of_fourCycle (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The right diamond `{3, 4, 5, 6}` is 2-vertex-connected in `doubleDiamondGraph`. -/
theorem isKVertexConnected_two_rightDiamond :
    IsKVertexConnected doubleDiamondGraph 2 rightDiamond := by
  have heq : rightDiamond = ({3, 4, 6, 5} : Set (Fin 7)) := by ext v; fin_cases v <;> simp
  rw [heq]
  exact isKVertexConnected_two_of_fourCycle (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- `leftDiamond` and `rightDiamond` have nonempty intersection (`3` lies in both). -/
theorem leftDiamond_inter_rightDiamond_nonempty : (leftDiamond ∩ rightDiamond).Nonempty :=
  ⟨3, by simp, by simp⟩

private lemma walk_mem_leftHalf_of_notMem_three {T : Set (Fin 7)} (h3 : (3 : Fin 7) ∉ T)
    {u w : ↥T} (q : (doubleDiamondGraph.induce T).Walk u w)
    (hu : u.1 ∈ ({0, 1, 2} : Set (Fin 7))) : w.1 ∈ ({0, 1, 2} : Set (Fin 7)) := by
  induction q with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    apply ih
    have hb3 : b.1 ≠ 3 := fun h ↦ h3 (h ▸ b.2)
    have hadj' : doubleDiamondAdj a.1 b.1 = true := doubleDiamondGraph_adj_iff.mp hadj
    rcases a with ⟨av, _⟩; rcases b with ⟨bv, _⟩
    fin_cases av <;> fin_cases bv <;> simp_all [doubleDiamondAdj]

/-- Deleting the cut-vertex `3` disconnects `leftDiamond ∪ rightDiamond = Set.univ`, so their union
is not 2-vertex-connected in `doubleDiamondGraph`. -/
theorem not_isKVertexConnected_two_union_diamonds :
    ¬ IsKVertexConnected doubleDiamondGraph 2 (leftDiamond ∪ rightDiamond) := by
  intro hk
  let F : Finset (Fin 7) := {3}
  have hconn := hk.2 F (by decide)
  let T : Set (Fin 7) := (leftDiamond ∪ rightDiamond) \ (F : Set (Fin 7))
  let v0 : ↥T := ⟨0, Or.inl (by simp), by simp [F]⟩
  let v6 : ↥T := ⟨6, Or.inr (by simp), by simp [F]⟩
  obtain ⟨p⟩ := hconn.preconnected v0 v6
  have h6_mem : v6.1 ∈ ({0, 1, 2} : Set (Fin 7)) :=
    walk_mem_leftHalf_of_notMem_three (by simp [T, F]) p (by simp [v0])
  revert h6_mem; decide

/-- Condition `(CL1)` fails for `{C : Set (Fin 7) | IsKVertexConnected doubleDiamondGraph 2 C}`. -/
theorem not_isCl1_isKVertexConnected_two_doubleDiamondGraph :
    ¬ IsCl1 {C : Set (Fin 7) | IsKVertexConnected doubleDiamondGraph 2 C} := by
  intro hcl1
  have hcs1 := isCl1_set_iff.mp hcl1
  have hsub : ({leftDiamond, rightDiamond} : Set (Set (Fin 7))) ⊆
      {C : Set (Fin 7) | IsKVertexConnected doubleDiamondGraph 2 C} := by
    rintro _ (rfl | h)
    · exact isKVertexConnected_two_leftDiamond
    · rw [Set.mem_singleton_iff.mp h]; exact isKVertexConnected_two_rightDiamond
  have hinter : (⋂₀ ({leftDiamond, rightDiamond} : Set (Set (Fin 7)))).Nonempty := by
    rw [Set.sInter_pair]; exact leftDiamond_inter_rightDiamond_nonempty
  have hunion := isCs1_iff.mp hcs1 hsub ⟨leftDiamond, Or.inl rfl⟩ hinter
  rw [Set.sUnion_pair] at hunion
  exact not_isKVertexConnected_two_union_diamonds hunion

/-- `{C : Set (Fin 7) | IsKVertexConnected doubleDiamondGraph 2 C}` is not a typical
connectivity. -/
theorem not_isTypicalConnectivity_isKVertexConnected_two_doubleDiamondGraph :
    ¬ IsTypicalConnectivity {C : Set (Fin 7) | IsKVertexConnected doubleDiamondGraph 2 C} :=
  fun h ↦ not_isCl1_isKVertexConnected_two_doubleDiamondGraph (isTypicalConnectivity_iff.mp h).1

/-- Any adjacent pair `{u, v}` in a simple graph satisfies the literal `k = 2` deletion condition
`IsKVertexConnected G 2 {u, v}`, since deleting one vertex leaves a connected singleton. -/
theorem isKVertexConnected_two_pair_of_adj {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) : IsKVertexConnected G 2 ({u, v} : Set V) := by
  classical
  rw [isKVertexConnected_succ_iff]
  intro F hF
  by_cases hu : u ∈ F
  · have hv : v ∉ F := fun hvF ↦ hadj.ne (Finset.card_le_one.mp hF u hu v hvF)
    refine connected_induce_of_hub (h := v) ⟨by simp, hv⟩ fun x hx ↦ ?_
    rcases hx.1 with rfl | hxv
    · exact absurd hu hx.2
    · exact Or.inl (Set.mem_singleton_iff.mp hxv)
  · refine connected_induce_of_hub (h := u) ⟨by simp, hu⟩ fun x hx ↦ ?_
    rcases hx.1 with rfl | hxv
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.mp hxv ▸ hadj)

private lemma mem_of_opposite_nonadj_in_fourCycle {G : SimpleGraph (Fin 7)} {C : Set (Fin 7)}
    (hk : IsKVertexConnected G 2 C) {a b c d : Fin 7} (hC : C ⊆ {a, b, c, d})
    (haC : a ∈ C) (hcC : c ∈ C) (hac_ne : a ≠ c) (hab_ne : a ≠ b) (hcb_ne : c ≠ b)
    (hno_ac : ¬ G.Adj a c) : d ∈ C := by
  by_contra hd_not
  have haT : a ∈ C \ (({b} : Finset (Fin 7)) : Set (Fin 7)) := ⟨haC, by simp [hab_ne]⟩
  have hcT : c ∈ C \ (({b} : Finset (Fin 7)) : Set (Fin 7)) := ⟨hcC, by simp [hcb_ne]⟩
  have hcard : ({b} : Finset (Fin 7)).card < 2 := by simp
  obtain ⟨p⟩ := (hk.2 {b} hcard).preconnected ⟨a, haT⟩ ⟨c, hcT⟩
  cases p with
  | nil => exact hac_ne rfl
  | @cons _ w _ hadj _ =>
    have hw_sub := hC w.2.1
    have hwb : w.1 ≠ b := by simpa using w.2.2
    have hwd : w.1 ≠ d := fun h ↦ hd_not (h ▸ w.2.1)
    have hwa : w.1 ≠ a := (G.ne_of_adj hadj).symm
    rcases hw_sub with hw_eq | hw_eq | hw_eq | hw_eq
    · exact hwa hw_eq
    · exact hwb hw_eq
    · exact hno_ac (hw_eq ▸ hadj)
    · exact hwd hw_eq

private lemma eq_fourCycle_of_subset {C : Set (Fin 7)}
    (hk : IsKVertexConnected doubleDiamondGraph 2 C)
    {S : Finset (Fin 7)} (hSC : (S : Set (Fin 7)) ⊆ C) (hScard : 2 < S.card)
    {a b c d : Fin 7} (hC : C ⊆ {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hno_ac : ¬ doubleDiamondGraph.Adj a c) (hno_bd : ¬ doubleDiamondGraph.Adj b d) :
    C = {a, b, c, d} := by
  have hpair : (a ∈ C ∧ c ∈ C) ∨ (b ∈ C ∧ d ∈ C) := by
    by_contra hnot; push Not at hnot
    have hS_le : S.card ≤ 2 := by
      classical
      have hfib_ac : (S.filter fun x ↦ x = a ∨ x = c).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        obtain ⟨hxS, rfl | rfl⟩ := Finset.mem_filter.mp hx <;>
          obtain ⟨hyS, rfl | rfl⟩ := Finset.mem_filter.mp hy
        · rfl
        · exact absurd (hSC hyS) (hnot.1 (hSC hxS))
        · exact absurd (hSC hxS) (hnot.1 (hSC hyS))
        · rfl
      have hfib_bd : (S.filter fun x ↦ ¬ (x = a ∨ x = c)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        obtain ⟨hxS, hx_not⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyS, hy_not⟩ := Finset.mem_filter.mp hy
        have hx_bd : x = b ∨ x = d := by
          rcases hC (hSC hxS) with rfl | rfl | rfl | hxd
          exacts [absurd (Or.inl rfl) hx_not, Or.inl rfl, absurd (Or.inr rfl) hx_not,
            Or.inr (Set.mem_singleton_iff.mp hxd)]
        have hy_bd : y = b ∨ y = d := by
          rcases hC (hSC hyS) with rfl | rfl | rfl | hyd
          exacts [absurd (Or.inl rfl) hy_not, Or.inl rfl, absurd (Or.inr rfl) hy_not,
            Or.inr (Set.mem_singleton_iff.mp hyd)]
        rcases hx_bd with rfl | rfl <;> rcases hy_bd with rfl | rfl
        · rfl
        · exact absurd (hSC hyS) (hnot.2 (hSC hxS))
        · exact absurd (hSC hxS) (hnot.2 (hSC hyS))
        · rfl
      have hsum := Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x = a ∨ x = c)
      omega
    omega
  refine Set.Subset.antisymm hC ?_
  rcases hpair with ⟨haC, hcC⟩ | ⟨hbC, hdC⟩
  · have hdC : d ∈ C :=
      mem_of_opposite_nonadj_in_fourCycle hk hC haC hcC hac hab hbc.symm hno_ac
    have hC' : C ⊆ {a, d, c, b} := fun x hx ↦ by
      rcases hC hx with rfl | rfl | rfl | hxd <;> simp_all
    have hbC : b ∈ C :=
      mem_of_opposite_nonadj_in_fourCycle hk hC' haC hcC hac had hcd hno_ac
    rintro x (rfl | rfl | rfl | hxd)
    exacts [haC, hbC, hcC, (Set.mem_singleton_iff.mp hxd) ▸ hdC]
  · have hC1 : C ⊆ {b, a, d, c} := fun x hx ↦ by
      rcases hC hx with rfl | rfl | rfl | hxd <;> simp_all
    have hcC : c ∈ C :=
      mem_of_opposite_nonadj_in_fourCycle hk hC1 hbC hdC hbd hab.symm had.symm hno_bd
    have hC2 : C ⊆ {b, c, d, a} := fun x hx ↦ by
      rcases hC hx with rfl | rfl | rfl | hxd <;> simp_all
    have haC : a ∈ C :=
      mem_of_opposite_nonadj_in_fourCycle hk hC2 hbC hdC hbd hbc hcd.symm hno_bd
    rintro x (rfl | rfl | rfl | hxd)
    exacts [haC, hbC, hcC, (Set.mem_singleton_iff.mp hxd) ▸ hdC]

/-- Under Diestel's cardinality guard (`2 < S.card`), the 2-vertex-connected subsets of
`doubleDiamondGraph` are precisely `{leftDiamond, rightDiamond}`. -/
theorem setOf_isKVertexConnected_two_doubleDiamondGraph_card_gt_two :
    {C : Set (Fin 7) | IsKVertexConnected doubleDiamondGraph 2 C ∧
      ∃ S : Finset (Fin 7), (S : Set (Fin 7)) ⊆ C ∧ 2 < S.card} =
      {leftDiamond, rightDiamond} := by
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hk, S, hSC, hScard⟩ ↦ ?_, ?_⟩
  · have hsep3 : ¬ ((∃ u ∈ C, u ∈ ({0, 1, 2} : Set (Fin 7))) ∧
        (∃ v ∈ C, v ∈ ({4, 5, 6} : Set (Fin 7)))) := by
      rintro ⟨⟨u, huC, huL⟩, ⟨v, hvC, hvR⟩⟩
      have hu3 : u ≠ 3 := by fin_cases u <;> simp_all
      have hv3 : v ≠ 3 := by fin_cases v <;> simp_all
      obtain ⟨p⟩ := (hk.2 {3} (by decide)).preconnected
        ⟨u, huC, by simpa using hu3⟩ ⟨v, hvC, by simpa using hv3⟩
      have hvL : v ∈ ({0, 1, 2} : Set (Fin 7)) :=
        walk_mem_leftHalf_of_notMem_three (by simp) p huL
      fin_cases v <;> simp_all
    by_cases hL : ∃ u ∈ C, u ∈ ({0, 1, 2} : Set (Fin 7))
    · have hsubL : C ⊆ {0, 1, 3, 2} := fun x hxC ↦ by
        fin_cases x
        exacts [by simp, by simp, by simp, by simp,
          False.elim (hsep3 ⟨hL, ⟨4, hxC, by simp⟩⟩),
          False.elim (hsep3 ⟨hL, ⟨5, hxC, by simp⟩⟩),
          False.elim (hsep3 ⟨hL, ⟨6, hxC, by simp⟩⟩)]
      have heq := eq_fourCycle_of_subset hk hSC hScard hsubL
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      refine Or.inl (heq.trans ?_)
      ext v; fin_cases v <;> simp
    · have hsubR : C ⊆ {3, 4, 6, 5} := fun x hxC ↦ by
        fin_cases x
        exacts [False.elim (hL ⟨0, hxC, by simp⟩),
          False.elim (hL ⟨1, hxC, by simp⟩),
          False.elim (hL ⟨2, hxC, by simp⟩),
          by simp, by simp, by simp, by simp]
      have heq := eq_fourCycle_of_subset hk hSC hScard hsubR
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      refine Or.inr (heq.trans ?_)
      ext v; fin_cases v <;> simp
  · rintro (rfl | rfl)
    · refine ⟨isKVertexConnected_two_leftDiamond, {0, 1, 2, 3}, ?_, by decide⟩
      intro x hx; fin_cases x <;> simp_all
    · refine ⟨isKVertexConnected_two_rightDiamond, {3, 4, 5, 6}, ?_, by decide⟩
      intro x hx; fin_cases x <;> simp_all

end KVertexConnectedSubsets

end Papers.arxiv_2501_19226
