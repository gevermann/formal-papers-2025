module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.GameTheory

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Last-Move Theorem, Three-Valued Game Outcomes, and Pairing Principle

Last-player / second-to-last-player winning predicates, the forgotten-vertex strategy-stealing
theorem, three-valued game outcomes $o(H) \in \{\mathcal{A}, \mathcal{SL}, \mathcal{E}\}$, and
the Pairing Principle for `arXiv:2503.21672`:

- Last-move and second-to-last-move predicates `EnforcerWinsLast`, `EnforcerWinsSecondLast`,
  `AvoiderWinsLast`, `AvoiderWinsSecondLast`, determinacy equivalences, transversal duality
  (`obs_dual_avoiderWinsLast_iff`, `obs_dual_avoiderWinsSecondLast_iff`), isomorphism invariance,
  and edge-monotonicity.
- Theorem `\ref{theo:last}` (`theo_last_enforcer`, `theo_last_avoider`): any player with a
  winning strategy as last player also has one as second-to-last player.
- Three-valued game outcome `Outcome` and `outcome`, dual outcome characterization
  (`outcome_dual_eq_*`), and isomorphism invariance (`iso_outcome_eq`).
- Proposition `\ref{prop:pairing}` (Pairing Principle: `IsPairing`, `prop_pairing`).

## Main declarations

- `Papers.arxiv_2503_21672.EnforcerWinsLast`,
  `Papers.arxiv_2503_21672.EnforcerWinsSecondLast`,
  `Papers.arxiv_2503_21672.AvoiderWinsLast`,
  `Papers.arxiv_2503_21672.AvoiderWinsSecondLast`
- `Papers.arxiv_2503_21672.obs_dual_avoiderWinsLast_iff`,
  `Papers.arxiv_2503_21672.obs_dual_avoiderWinsSecondLast_iff`
- `Papers.arxiv_2503_21672.theo_last_enforcer`,
  `Papers.arxiv_2503_21672.theo_last_avoider`
- `Papers.arxiv_2503_21672.Outcome`, `Papers.arxiv_2503_21672.outcome`
- `Papers.arxiv_2503_21672.IsPairing`, `Papers.arxiv_2503_21672.prop_pairing`

## Source correspondence

- `main.tex` (`arXiv:2503.21672`, Section `\ref{sec:general}`,
  lines 155–256 and 428–444): Observation `\ref{obs_dual}` (last/second-to-last),
  Theorem `\ref{theo:last}`, outcome `o(H)`, edge-monotonicity half of Proposition
  `\ref{prop:monotonicity}`, and Proposition `\ref{prop:pairing}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

section LastAndOutcome

variable {V W : Type*}

/-- Enforcer wins on `H` as the last player (`EnforcerWins false` if `H` is even,
`EnforcerWins true` if `H` is odd). -/
def EnforcerWinsLast (H : Hypergraph V) : Prop :=
  (IsEven H ∧ EnforcerWins false H) ∨ (IsOdd H ∧ EnforcerWins true H)

/-- Enforcer wins on `H` as the second-to-last player (`EnforcerWins true` if `H` is even,
`EnforcerWins false` if `H` is odd). -/
def EnforcerWinsSecondLast (H : Hypergraph V) : Prop :=
  (IsEven H ∧ EnforcerWins true H) ∨ (IsOdd H ∧ EnforcerWins false H)

/-- Avoider wins on `H` as the last player (`AvoiderWins false` if `H` is even,
`AvoiderWins true` if `H` is odd). -/
def AvoiderWinsLast (H : Hypergraph V) : Prop :=
  (IsEven H ∧ AvoiderWins false H) ∨ (IsOdd H ∧ AvoiderWins true H)

/-- Avoider wins on `H` as the second-to-last player (`AvoiderWins true` if `H` is even,
`AvoiderWins false` if `H` is odd). -/
def AvoiderWinsSecondLast (H : Hypergraph V) : Prop :=
  (IsEven H ∧ AvoiderWins true H) ∨ (IsOdd H ∧ AvoiderWins false H)

lemma enforcerWinsLast_def (H : Hypergraph V) :
    EnforcerWinsLast H ↔ (IsEven H ∧ EnforcerWins false H) ∨ (IsOdd H ∧ EnforcerWins true H) := by
  exact Iff.rfl

lemma enforcerWinsSecondLast_def (H : Hypergraph V) :
    EnforcerWinsSecondLast H ↔
      (IsEven H ∧ EnforcerWins true H) ∨ (IsOdd H ∧ EnforcerWins false H) := by
  exact Iff.rfl

lemma avoiderWinsLast_def (H : Hypergraph V) :
    AvoiderWinsLast H ↔ (IsEven H ∧ AvoiderWins false H) ∨ (IsOdd H ∧ AvoiderWins true H) := by
  exact Iff.rfl

lemma avoiderWinsSecondLast_def (H : Hypergraph V) :
    AvoiderWinsSecondLast H ↔
      (IsEven H ∧ AvoiderWins true H) ∨ (IsOdd H ∧ AvoiderWins false H) := by
  exact Iff.rfl

theorem IsEven.finite {H : Hypergraph V} (h : IsEven H) : V(H).Finite :=
  ((isEven_def H).mp h).1

theorem IsEven.even {H : Hypergraph V} (h : IsEven H) : Even H.order :=
  ((isEven_def H).mp h).2

theorem IsOdd.finite {H : Hypergraph V} (h : IsOdd H) : V(H).Finite :=
  ((isOdd_def H).mp h).1

theorem IsOdd.odd {H : Hypergraph V} (h : IsOdd H) : Odd H.order :=
  ((isOdd_def H).mp h).2

theorem EnforcerWinsLast.finite {H : Hypergraph V} (h : EnforcerWinsLast H) : V(H).Finite :=
  h.elim (fun h ↦ h.1.finite) fun h ↦ h.1.finite

theorem EnforcerWinsSecondLast.finite {H : Hypergraph V} (h : EnforcerWinsSecondLast H) :
    V(H).Finite :=
  h.elim (fun h ↦ h.1.finite) fun h ↦ h.1.finite

theorem AvoiderWinsLast.finite {H : Hypergraph V} (h : AvoiderWinsLast H) : V(H).Finite :=
  h.elim (fun h ↦ h.1.finite) fun h ↦ h.1.finite

theorem AvoiderWinsSecondLast.finite {H : Hypergraph V} (h : AvoiderWinsSecondLast H) :
    V(H).Finite :=
  h.elim (fun h ↦ h.1.finite) fun h ↦ h.1.finite

theorem avoiderWinsLast_iff_not_enforcerWinsSecondLast {H : Hypergraph V} (hV : V(H).Finite) :
    AvoiderWinsLast H ↔ ¬ EnforcerWinsSecondLast H := by
  rcases isEven_or_isOdd hV with he | ho
  · have hno : ¬ IsOdd H := fun ho' ↦ not_isEven_and_isOdd ⟨he, ho'⟩
    simp [avoiderWinsLast_def, enforcerWinsSecondLast_def, he, hno,
      avoiderWins_iff_not_enforcerWins hV false]
  · have hne : ¬ IsEven H := fun he' ↦ not_isEven_and_isOdd ⟨he', ho⟩
    simp [avoiderWinsLast_def, enforcerWinsSecondLast_def, ho, hne,
      avoiderWins_iff_not_enforcerWins hV true]

theorem enforcerWinsLast_iff_not_avoiderWinsSecondLast {H : Hypergraph V} (hV : V(H).Finite) :
    EnforcerWinsLast H ↔ ¬ AvoiderWinsSecondLast H := by
  rcases isEven_or_isOdd hV with he | ho
  · have hno : ¬ IsOdd H := fun ho' ↦ not_isEven_and_isOdd ⟨he, ho'⟩
    simp [enforcerWinsLast_def, avoiderWinsSecondLast_def, he, hno,
      enforcerWins_iff_not_avoiderWins hV false]
  · have hne : ¬ IsEven H := fun he' ↦ not_isEven_and_isOdd ⟨he', ho⟩
    simp [enforcerWinsLast_def, avoiderWinsSecondLast_def, ho, hne,
      enforcerWins_iff_not_avoiderWins hV true]

/-- Transversal duality for last player (`Observation \ref{obs_dual}`). -/
theorem obs_dual_avoiderWinsLast_iff (H : Hypergraph V) :
    AvoiderWinsLast H ↔ EnforcerWinsLast (hypergraphDual H) := by
  simp [avoiderWinsLast_def, enforcerWinsLast_def, isEven_hypergraphDual_iff,
    isOdd_hypergraphDual_iff, obs_dual_avoiderWins_iff]

/-- Transversal duality for second-to-last player (`Observation \ref{obs_dual}`). -/
theorem obs_dual_avoiderWinsSecondLast_iff (H : Hypergraph V) :
    AvoiderWinsSecondLast H ↔ EnforcerWinsSecondLast (hypergraphDual H) := by
  simp [avoiderWinsSecondLast_def, enforcerWinsSecondLast_def, isEven_hypergraphDual_iff,
    isOdd_hypergraphDual_iff, obs_dual_avoiderWins_iff]

theorem iso_enforcerWinsLast_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    EnforcerWinsLast H₁ ↔ EnforcerWinsLast H₂ := by
  simp [enforcerWinsLast_def, iso_isEven_iff φ, iso_isOdd_iff φ, iso_enforcerWins_iff φ]

theorem iso_enforcerWinsSecondLast_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    EnforcerWinsSecondLast H₁ ↔ EnforcerWinsSecondLast H₂ := by
  simp [enforcerWinsSecondLast_def, iso_isEven_iff φ, iso_isOdd_iff φ, iso_enforcerWins_iff φ]

theorem iso_avoiderWinsLast_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    AvoiderWinsLast H₁ ↔ AvoiderWinsLast H₂ := by
  simp [avoiderWinsLast_def, iso_isEven_iff φ, iso_isOdd_iff φ, iso_avoiderWins_iff φ]

theorem iso_avoiderWinsSecondLast_iff {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    AvoiderWinsSecondLast H₁ ↔ AvoiderWinsSecondLast H₂ := by
  simp [avoiderWinsSecondLast_def, iso_isEven_iff φ, iso_isOdd_iff φ, iso_avoiderWins_iff φ]

theorem EnforcerWinsLast.mono_edges {H₁ H₂ : Hypergraph V} (hV : V(H₁) = V(H₂))
    (hE : E(H₁) ⊆ E(H₂)) (hwin : EnforcerWinsLast H₁) : EnforcerWinsLast H₂ := by
  have hev : IsEven H₁ ↔ IsEven H₂ := by simp [isEven_def, Hypergraph.order_def, hV]
  have hodd : IsOdd H₁ ↔ IsOdd H₂ := by simp [isOdd_def, Hypergraph.order_def, hV]
  rcases hwin with ⟨he, hf⟩ | ⟨ho, ht⟩
  · exact Or.inl ⟨hev.mp he, hf.mono_edges hV hE⟩
  · exact Or.inr ⟨hodd.mp ho, ht.mono_edges hV hE⟩

theorem EnforcerWinsSecondLast.mono_edges {H₁ H₂ : Hypergraph V} (hV : V(H₁) = V(H₂))
    (hE : E(H₁) ⊆ E(H₂)) (hwin : EnforcerWinsSecondLast H₁) : EnforcerWinsSecondLast H₂ := by
  have hev : IsEven H₁ ↔ IsEven H₂ := by simp [isEven_def, Hypergraph.order_def, hV]
  have hodd : IsOdd H₁ ↔ IsOdd H₂ := by simp [isOdd_def, Hypergraph.order_def, hV]
  rcases hwin with ⟨he, ht⟩ | ⟨ho, hf⟩
  · exact Or.inl ⟨hev.mp he, ht.mono_edges hV hE⟩
  · exact Or.inr ⟨hodd.mp ho, hf.mono_edges hV hE⟩

theorem AvoiderWinsLast.mono_edges {H₁ H₂ : Hypergraph V} (hV : V(H₁) = V(H₂))
    (hE : E(H₁) ⊆ E(H₂)) (hwin : AvoiderWinsLast H₂) : AvoiderWinsLast H₁ := by
  have hV₂ : V(H₂).Finite := hV ▸ hwin.finite
  have hV₁ : V(H₁).Finite := hV ▸ hV₂
  rw [avoiderWinsLast_iff_not_enforcerWinsSecondLast hV₁]
  intro hE₁
  exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast hV₂).mp hwin (hE₁.mono_edges hV hE)

theorem AvoiderWinsSecondLast.mono_edges {H₁ H₂ : Hypergraph V} (hV : V(H₁) = V(H₂))
    (hE : E(H₁) ⊆ E(H₂)) (hwin : AvoiderWinsSecondLast H₂) : AvoiderWinsSecondLast H₁ := by
  have hV₂ : V(H₂).Finite := hV ▸ hwin.finite
  have hV₁ : V(H₁).Finite := hV ▸ hV₂
  rw [← not_not (a := AvoiderWinsSecondLast H₁),
    ← enforcerWinsLast_iff_not_avoiderWinsSecondLast hV₁]
  intro hE₁
  exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV₂).mp (hE₁.mono_edges hV hE) hwin

private theorem theo_last_enforcer_aux : ∀ n : ℕ, ∀ {H : Hypergraph V}, H.order ≤ n →
    (IsEven H → EnforcerWins false H → ∀ u ∈ V(H), EnforcerWins false (deleteVertex H u)) ∧
    (IsEven H → EnforcerWins false H → EnforcerWins true H) ∧
    (IsOdd H → EnforcerWins true H → EnforcerWins false H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hord
    have hA : IsEven H → EnforcerWins false H → ∀ u ∈ V(H),
        EnforcerWins false (deleteVertex H u) := by
      intro he hf u hu
      have hpos : 2 ≤ H.order := by
        have hp : 0 < V(H).ncard := (Set.ncard_pos he.finite).mpr ⟨u, hu⟩
        rw [← Hypergraph.order_def] at hp
        rcases he.even with ⟨k, hk⟩
        omega
      have hVu : V(deleteVertex H u).Nonempty := by
        have hord_u : (deleteVertex H u).order + 1 = H.order :=
          order_deleteVertex_of_mem he.finite hu
        have hpos_u : 0 < V(deleteVertex H u).ncard := by
          rw [← Hypergraph.order_def]
          omega
        exact (Set.ncard_pos (finite_vertexSet_deleteVertex he.finite u)).mp hpos_u
      refine .avoStep hVu fun x hx ↦ ?_
      rw [deleteVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff] at hx
      obtain ⟨hxV, hxu⟩ := hx
      have hfx : EnforcerWins true (contractVertex H x) := by
        rcases (enforcerWins_false_iff H).mp hf with ⟨h0, _⟩ | ⟨_, hnext⟩
        · exact False.elim (Set.notMem_empty x (h0 ▸ hxV))
        · exact hnext x hxV
      rcases (enforcerWins_true_iff _).mp hfx with ⟨h0, _⟩ | ⟨y, hy, hfy⟩
      · have hord_x : (contractVertex H x).order + 1 = H.order :=
          order_contractVertex_of_mem he.finite hxV
        have hemp_x : (contractVertex H x).order = 0 := by
          rw [Hypergraph.order_def, h0]
          simp
        omega
      · rw [contractVertex_vertexSet, Set.mem_sdiff, Set.mem_singleton_iff] at hy
        obtain ⟨hyV, hyx⟩ := hy
        have hy_contract : y ∈ V(contractVertex H x) := by
          rw [contractVertex_vertexSet]
          exact ⟨hyV, hyx⟩
        have hKx : IsEven (deleteVertex (contractVertex H x) y) := by
          rw [isEven_deleteVertex_iff (finite_vertexSet_contractVertex he.finite x) hy_contract,
            isOdd_contractVertex_iff he.finite hxV]
          exact he
        have hKord : (deleteVertex (contractVertex H x) y).order < n := by
          have h1 := order_contractVertex_of_mem he.finite hxV
          have h2 := order_deleteVertex_of_mem (finite_vertexSet_contractVertex he.finite x)
            hy_contract
          omega
        by_cases hyu : y = u
        · subst hyu
          rw [← contractVertex_deleteVertex_comm H hxu]
          exact (ih _ hKord (Nat.le_refl _) |>.2.1) hKx hfy
        · have huK : u ∈ V(deleteVertex (contractVertex H x) y) := by
            rw [deleteVertex_vertexSet, contractVertex_vertexSet]
            exact ⟨⟨hu, Ne.symm hxu⟩, fun h ↦ hyu h.symm⟩
          have hfu := (ih _ hKord (Nat.le_refl _) |>.1) hKx hfy u huK
          rw [contractVertex_deleteVertex_comm H (Ne.symm hyx)] at hfu
          rw [contractVertex_deleteVertex_comm (deleteVertex H y) hxu] at hfu
          rw [deleteVertex_comm H y u] at hfu
          rw [← contractVertex_deleteVertex_comm (deleteVertex H u) (Ne.symm hyx)] at hfu
          have hy_con : y ∈ V(contractVertex (deleteVertex H u) x) := by
            rw [contractVertex_vertexSet, deleteVertex_vertexSet]
            exact ⟨⟨hyV, hyu⟩, hyx⟩
          exact .enfStep y hy_con hfu
    have hA' : IsEven H → EnforcerWins false H → EnforcerWins true H := by
      intro he hf
      rcases Set.eq_empty_or_nonempty V(H) with h0 | ⟨u, hu⟩
      · refine .base true h0 ?_
        rcases (enforcerWins_false_iff H).mp hf with ⟨_, hemp⟩ | ⟨hne, _⟩
        · exact hemp
        · exact False.elim (hne.ne_empty h0)
      · exact .enfStep u hu (hA he hf u hu)
    refine ⟨hA, hA', fun ho ht ↦ ?_⟩
    have hV : V(H).Nonempty := ho.nonempty_vertexSet
    rcases (enforcerWins_true_iff H).mp ht with ⟨h0, _⟩ | ⟨y, hy, hfy⟩
    · exact False.elim (hV.ne_empty h0)
    · refine .avoStep hV fun u hu ↦ ?_
      by_cases huy : u = y
      · subst huy
        have hKy : IsEven (deleteVertex H u) :=
          (isEven_deleteVertex_iff ho.finite hu).mpr ho
        have hKord : (deleteVertex H u).order < n := by
          have := order_deleteVertex_of_mem ho.finite hu
          omega
        have hft := (ih _ hKord (Nat.le_refl _) |>.2.1) hKy hfy
        exact hft.mono_edges (by simp)
          (deleteVertex_isSubhypergraph_contractVertex H u).2
      · have hu' : u ∈ V(deleteVertex H y) := by
          rw [deleteVertex_vertexSet]
          exact ⟨hu, huy⟩
        have hfu : EnforcerWins true (contractVertex (deleteVertex H y) u) := by
          rcases (enforcerWins_false_iff _).mp hfy with ⟨h0, _⟩ | ⟨_, hnext⟩
          · exact False.elim (Set.notMem_empty u (h0 ▸ hu'))
          · exact hnext u hu'
        have hM_odd : IsOdd (contractVertex (deleteVertex H y) u) := by
          rw [isOdd_contractVertex_iff (finite_vertexSet_deleteVertex ho.finite y) hu',
            isEven_deleteVertex_iff ho.finite hy]
          exact ho
        have hMord : (contractVertex (deleteVertex H y) u).order < n := by
          have h1 := order_deleteVertex_of_mem ho.finite hy
          have h2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex ho.finite y) hu'
          omega
        have hM_f := (ih _ hMord (Nat.le_refl _) |>.2.2) hM_odd hfu
        rw [← contractVertex_deleteVertex_comm H huy] at hM_f
        have hy_con : y ∈ V(contractVertex H u) := by
          rw [contractVertex_vertexSet]
          exact ⟨hy, Ne.symm huy⟩
        exact .enfStep y hy_con hM_f

/-- Theorem `\ref{theo:last}` (Enforcer half): if Enforcer wins on `H` as last player, then
Enforcer also wins on `H` as second-to-last player. -/
theorem theo_last_enforcer {H : Hypergraph V} (h : EnforcerWinsLast H) :
    EnforcerWinsSecondLast H := by
  rcases h with ⟨he, hf⟩ | ⟨ho, ht⟩
  · exact Or.inl ⟨he, (theo_last_enforcer_aux H.order (Nat.le_refl _) |>.2.1) he hf⟩
  · exact Or.inr ⟨ho, (theo_last_enforcer_aux H.order (Nat.le_refl _) |>.2.2) ho ht⟩

/-- Theorem `\ref{theo:last}` (Avoider half): if Avoider wins on `H` as last player, then
Avoider also wins on `H` as second-to-last player. -/
theorem theo_last_avoider {H : Hypergraph V} (h : AvoiderWinsLast H) :
    AvoiderWinsSecondLast H := by
  rw [avoiderWinsLast_def] at h
  rw [obs_dual_avoiderWinsSecondLast_iff]
  apply theo_last_enforcer
  rwa [← obs_dual_avoiderWinsLast_iff]

/-- The three possible outcomes of an Avoider–Enforcer game: Avoider wins in both parity roles
(`avoider`, $\mathcal{A}$), the second-to-last player wins (`secondLast`, $\mathcal{SL}$), or
Enforcer wins in both parity roles (`enforcer`, $\mathcal{E}$). -/
inductive Outcome : Type
  | avoider
  | secondLast
  | enforcer
  deriving DecidableEq, Repr

/-- The outcome $o(H)$ of the Avoider–Enforcer game on a finite hypergraph `H`. -/
noncomputable def outcome (H : Hypergraph V) : Outcome := by
  classical
  exact if AvoiderWinsLast H then .avoider
  else if EnforcerWinsLast H then .enforcer
  else .secondLast

theorem not_avoiderWinsLast_and_enforcerWinsLast {H : Hypergraph V} :
    ¬ (AvoiderWinsLast H ∧ EnforcerWinsLast H) := by
  rintro ⟨hA, hE⟩
  have hV := hA.finite
  exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).mp hE (theo_last_avoider hA)

theorem outcome_eq_avoider_iff {H : Hypergraph V} :
    outcome H = .avoider ↔ AvoiderWinsLast H := by
  classical
  simp only [outcome]
  split_ifs with hA hE <;> simp_all

theorem outcome_eq_enforcer_iff {H : Hypergraph V} :
    outcome H = .enforcer ↔ EnforcerWinsLast H := by
  classical
  simp only [outcome]
  split_ifs with hA hE
  · constructor
    · intro h
      contradiction
    · intro hE
      exact False.elim (not_avoiderWinsLast_and_enforcerWinsLast ⟨hA, hE⟩)
  · simp [hE]
  · simp [hE]

theorem outcome_eq_secondLast_iff {H : Hypergraph V} (hV : V(H).Finite) :
    outcome H = .secondLast ↔ AvoiderWinsSecondLast H ∧ EnforcerWinsSecondLast H := by
  classical
  simp only [outcome]
  split_ifs with hA hE
  · simp only [false_iff, not_and]
    intro _ hEs
    exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast hV).mp hA hEs
  · simp only [false_iff, not_and]
    intro hAs _
    exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).mp hE hAs
  · refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).not_left.mp hE
    · exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast hV).not_left.mp hA

theorem outcome_eq_avoider_iff_first_and_second {H : Hypergraph V} (hV : V(H).Finite) :
    outcome H = .avoider ↔ AvoiderWins true H ∧ AvoiderWins false H := by
  rw [outcome_eq_avoider_iff]
  constructor
  · intro hA
    have hAs := theo_last_avoider hA
    rcases isEven_or_isOdd hV with he | ho
    · have hno : ¬ IsOdd H := fun ho' ↦ not_isEven_and_isOdd ⟨he, ho'⟩
      rw [avoiderWinsLast_def] at hA
      rw [avoiderWinsSecondLast_def] at hAs
      simp only [he, true_and, hno, false_and, or_false] at hA hAs
      exact ⟨hAs, hA⟩
    · have hne : ¬ IsEven H := fun he' ↦ not_isEven_and_isOdd ⟨he', ho⟩
      rw [avoiderWinsLast_def] at hA
      rw [avoiderWinsSecondLast_def] at hAs
      simp only [ho, true_and, hne, false_and, false_or] at hA hAs
      exact ⟨hA, hAs⟩
  · rintro ⟨ht, hf⟩
    rcases isEven_or_isOdd hV with he | ho
    · exact Or.inl ⟨he, hf⟩
    · exact Or.inr ⟨ho, ht⟩

theorem outcome_eq_enforcer_iff_first_and_second {H : Hypergraph V} (hV : V(H).Finite) :
    outcome H = .enforcer ↔ EnforcerWins true H ∧ EnforcerWins false H := by
  rw [outcome_eq_enforcer_iff]
  constructor
  · intro hE
    have hEs := theo_last_enforcer hE
    rcases isEven_or_isOdd hV with he | ho
    · have hno : ¬ IsOdd H := fun ho' ↦ not_isEven_and_isOdd ⟨he, ho'⟩
      rw [enforcerWinsLast_def] at hE
      rw [enforcerWinsSecondLast_def] at hEs
      simp only [he, true_and, hno, false_and, or_false] at hE hEs
      exact ⟨hEs, hE⟩
    · have hne : ¬ IsEven H := fun he' ↦ not_isEven_and_isOdd ⟨he', ho⟩
      rw [enforcerWinsLast_def] at hE
      rw [enforcerWinsSecondLast_def] at hEs
      simp only [ho, true_and, hne, false_and, false_or] at hE hEs
      exact ⟨hE, hEs⟩
  · rintro ⟨ht, hf⟩
    rcases isEven_or_isOdd hV with he | ho
    · exact Or.inl ⟨he, hf⟩
    · exact Or.inr ⟨ho, ht⟩

theorem outcome_dual_eq_avoider_iff {H : Hypergraph V} :
    outcome (hypergraphDual H) = .avoider ↔ outcome H = .enforcer := by
  rw [outcome_eq_avoider_iff, outcome_eq_enforcer_iff]
  constructor
  · intro h
    have hV : V(H).Finite := by simpa [hypergraphDual_vertexSet] using h.finite
    by_contra hne
    have hAs := (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).not_left.mp hne
    rw [obs_dual_avoiderWinsSecondLast_iff] at hAs
    exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast
      (by simpa [hypergraphDual_vertexSet] using hV)).mp h hAs
  · intro h
    have hV : V(H).Finite := h.finite
    have hVd : V(hypergraphDual H).Finite := by simpa [hypergraphDual_vertexSet] using hV
    rw [avoiderWinsLast_iff_not_enforcerWinsSecondLast hVd, ← obs_dual_avoiderWinsSecondLast_iff]
    exact (enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).mp h

theorem outcome_dual_eq_enforcer_iff {H : Hypergraph V} :
    outcome (hypergraphDual H) = .enforcer ↔ outcome H = .avoider := by
  rw [outcome_eq_enforcer_iff, outcome_eq_avoider_iff, ← obs_dual_avoiderWinsLast_iff]

theorem outcome_dual_eq_secondLast_iff {H : Hypergraph V} :
    outcome (hypergraphDual H) = .secondLast ↔ outcome H = .secondLast := by
  have aux : ∀ o₁ o₂ : Outcome, (o₁ = .avoider ↔ o₂ = .enforcer) →
      (o₁ = .enforcer ↔ o₂ = .avoider) → (o₁ = .secondLast ↔ o₂ = .secondLast) := by
    rintro ⟨_ | _ | _⟩ ⟨_ | _ | _⟩ h1 h2 <;> simp_all
  exact aux (outcome (hypergraphDual H)) (outcome H)
    outcome_dual_eq_avoider_iff outcome_dual_eq_enforcer_iff

theorem iso_outcome_eq {H₁ : Hypergraph V} {H₂ : Hypergraph W} (φ : H₁.Iso H₂) :
    outcome H₁ = outcome H₂ := by
  rcases h1 : outcome H₁ with _ | _ | _
  · exact (outcome_eq_avoider_iff.mpr ((iso_avoiderWinsLast_iff φ).mp
      (outcome_eq_avoider_iff.mp h1))).symm
  · have hnoA : outcome H₂ ≠ .avoider := fun h ↦ by
      have hA1 : outcome H₁ = .avoider :=
        outcome_eq_avoider_iff.mpr ((iso_avoiderWinsLast_iff φ).mpr (outcome_eq_avoider_iff.mp h))
      simp [h1] at hA1
    have hnoE : outcome H₂ ≠ .enforcer := fun h ↦ by
      have hE1 : outcome H₁ = .enforcer :=
        outcome_eq_enforcer_iff.mpr
          ((iso_enforcerWinsLast_iff φ).mpr (outcome_eq_enforcer_iff.mp h))
      simp [h1] at hE1
    rcases h2 : outcome H₂ with _ | _ | _
    · exact False.elim (hnoA h2)
    · rfl
    · exact False.elim (hnoE h2)
  · exact (outcome_eq_enforcer_iff.mpr ((iso_enforcerWinsLast_iff φ).mp
      (outcome_eq_enforcer_iff.mp h1))).symm

end LastAndOutcome

section Pairing

variable {V : Type*}

/-- A *pairing* in `H` is a set `P` of pairwise disjoint `2`-element subsets of `V(H)` such that
every edge `e ∈ E(H)` contains some pair `π ∈ P`. -/
def IsPairing (H : Hypergraph V) (P : Set (Set V)) : Prop :=
  (∀ π ∈ P, π ⊆ V(H) ∧ π.ncard = 2) ∧ P.PairwiseDisjoint id ∧ ∀ e ∈ E(H), ∃ π ∈ P, π ⊆ e

/-- Definitional unfolding of `IsPairing`. -/
lemma isPairing_def (H : Hypergraph V) (P : Set (Set V)) :
    IsPairing H P ↔
      (∀ π ∈ P, π ⊆ V(H) ∧ π.ncard = 2) ∧ P.PairwiseDisjoint id ∧ ∀ e ∈ E(H), ∃ π ∈ P, π ⊆ e := by
  exact Iff.rfl

private theorem even_ncard_sdiff_sUnion_finset {R : Set V} (hR : R.Finite) :
    ∀ s : Finset (Set V), (∀ π ∈ s, π ⊆ R ∧ π.ncard = 2) →
      (s : Set (Set V)).PairwiseDisjoint id →
      (Even (R \ ⋃₀ (s : Set (Set V))).ncard ↔ Even R.ncard) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert π s hπs ih =>
    intro hmem hdisj
    have ih' := ih (fun p hp ↦ hmem p (Finset.mem_insert_of_mem hp))
      (hdisj.subset (by simp))
    have hdiff : R \ ⋃₀ ((insert π s : Finset (Set V)) : Set (Set V)) =
        (R \ ⋃₀ (s : Set (Set V))) \ π := by
      ext z
      simp only [Finset.coe_insert, Set.sUnion_insert, Set.mem_sdiff, Set.mem_union]
      tauto
    have hπsub : π ⊆ R \ ⋃₀ (s : Set (Set V)) := by
      intro z hz
      refine ⟨(hmem π (Finset.mem_insert_self π s)).1 hz, ?_⟩
      rintro ⟨p, hp, hzp⟩
      have hne : π ≠ p := fun h ↦ hπs (h ▸ hp)
      have hdp := hdisj (by simp) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp)) hne
      exact Set.disjoint_left.mp hdp hz hzp
    have hcard := Set.ncard_sdiff hπsub (hR.sdiff.subset hπsub)
    have hle := Set.ncard_le_ncard hπsub hR.sdiff
    have hπ2 : π.ncard = 2 := (hmem π (Finset.mem_insert_self π s)).2
    have hadd : ((R \ ⋃₀ (s : Set (Set V))) \ π).ncard + 2 = (R \ ⋃₀ (s : Set (Set V))).ncard := by
      omega
    rw [hdiff, ← ih']
    have hev : Even ((R \ ⋃₀ (s : Set (Set V))) \ π).ncard ↔
        Even (((R \ ⋃₀ (s : Set (Set V))) \ π).ncard + 2) := by
      rw [Nat.even_add]
      simp
    rwa [hadd] at hev

private theorem even_ncard_sdiff_sUnion_pairing {H : Hypergraph V} (hV : V(H).Finite)
    {P : Set (Set V)} (hP : IsPairing H P) :
    Even (V(H) \ ⋃₀ P).ncard ↔ Even H.order := by
  classical
  have hsubP : P ⊆ 𝒫 V(H) := fun π hπ ↦ (hP.1 π hπ).1
  have hPfin : P.Finite := hV.powerset.subset hsubP
  have hco : ((hPfin.toFinset : Finset (Set V)) : Set (Set V)) = P := hPfin.coe_toFinset
  have hev := even_ncard_sdiff_sUnion_finset hV hPfin.toFinset
    (fun π hπ ↦ hP.1 π (hPfin.mem_toFinset.mp hπ))
    (by simpa [hco] using hP.2.1)
  simpa [hco, Hypergraph.order_def] using hev

private theorem prop_pairing_aux : ∀ n : ℕ, ∀ {H : Hypergraph V} {P : Set (Set V)},
    V(H).Finite → H.order ≤ n → IsPairing H P → AvoiderWinsLast H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H P hV hord hP
    have hev := even_ncard_sdiff_sUnion_pairing hV hP
    rcases isEven_or_isOdd hV with he | ho
    · refine Or.inl ⟨he, ?_⟩
      rcases Set.eq_empty_or_nonempty V(H) with h0 | hne
      · refine .base false h0 fun hemp ↦ ?_
        obtain ⟨π, hπ, hπsub⟩ := hP.2.2 ∅ hemp
        have hπ0 : π = ∅ := Set.eq_empty_of_subset hπsub rfl
        have := (hP.1 π hπ).2
        simp [hπ0] at this
      · refine .enfStep hne fun y hy ↦ ?_
        by_cases hyU : y ∈ ⋃₀ P
        · obtain ⟨π₀, hπ₀, hyπ₀⟩ := hyU
          obtain ⟨a, b, hab, hπ₀eq⟩ := Set.ncard_eq_two.mp (hP.1 π₀ hπ₀).2
          have hsub₀ : π₀ ⊆ V(H) := (hP.1 π₀ hπ₀).1
          have hxex : ∃ x ∈ π₀, x ≠ y := by
            rw [hπ₀eq] at hyπ₀ ⊢
            rcases hyπ₀ with rfl | rfl
            · exact ⟨b, Or.inr rfl, hab.symm⟩
            · exact ⟨a, Or.inl rfl, hab⟩
          obtain ⟨x, hxπ₀, hxy⟩ := hxex
          have hxV : x ∈ V(H) := hsub₀ hxπ₀
          have hx_del : x ∈ V(deleteVertex H y) := by
            rw [deleteVertex_vertexSet]
            exact ⟨hxV, hxy⟩
          refine .avoStep x hx_del ?_
          let K := contractVertex (deleteVertex H y) x
          have hKV : V(K).Finite :=
            finite_vertexSet_contractVertex (finite_vertexSet_deleteVertex hV y) x
          have hKeven : IsEven K := by
            rw [isEven_def]
            refine ⟨hKV, ?_⟩
            have h1 := order_deleteVertex_of_mem hV hy
            have h2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex hV y) hx_del
            have hord' := he.even
            rw [← h1, ← h2] at hord'
            rcases hord' with ⟨k, hk⟩
            exact ⟨k - 1, by dsimp only [K]; omega⟩
          have hKord : K.order < n := by
            have h1 := order_deleteVertex_of_mem hV hy
            have h2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex hV y) hx_del
            dsimp only [K]
            omega
          have hP' : IsPairing K (P \ {π₀}) := by
            refine ⟨fun π hπ ↦ ?_, hP.2.1.subset Set.sdiff_subset, fun e heE ↦ ?_⟩
            · have hπP : π ∈ P := hπ.1
              have hne₀ : π ≠ π₀ := fun h ↦ hπ.2 (by simp [h])
              have hdisj := hP.2.1 hπP hπ₀ hne₀
              refine ⟨?_, (hP.1 π hπP).2⟩
              intro z hz
              rw [contractVertex_vertexSet, deleteVertex_vertexSet]
              exact ⟨⟨(hP.1 π hπP).1 hz, fun h ↦ Set.disjoint_left.mp hdisj hz (h ▸ hyπ₀)⟩,
                fun h ↦ Set.disjoint_left.mp hdisj hz (h ▸ hxπ₀)⟩
            · rw [mem_contractVertex_edgeSet_iff] at heE
              rcases heE with ⟨e₁, he₁, rfl⟩
              rw [mem_deleteVertex_edgeSet_iff] at he₁
              obtain ⟨π, hπ, hπsub⟩ := hP.2.2 e₁ he₁.1
              have hne₀ : π ≠ π₀ := fun h ↦ he₁.2 (hπsub (h ▸ hyπ₀))
              refine ⟨π, ⟨hπ, fun h ↦ hne₀ (by simpa using h)⟩, ?_⟩
              have hdisj := hP.2.1 hπ hπ₀ hne₀
              exact Set.subset_sdiff_singleton hπsub
                fun hxπ ↦ Set.disjoint_left.mp hdisj hxπ hxπ₀
          have hAw := ih _ hKord hKV (Nat.le_refl _) hP'
          rcases hAw with ⟨_, hf⟩ | ⟨hoK, _⟩
          · exact hf
          · exact False.elim (not_isEven_and_isOdd ⟨hKeven, hoK⟩)
        · have hyR : y ∈ V(H) \ ⋃₀ P := ⟨hy, hyU⟩
          have hR_pos : 0 < (V(H) \ ⋃₀ P).ncard := (Set.ncard_pos hV.sdiff).mpr ⟨y, hyR⟩
          have hR_even : Even (V(H) \ ⋃₀ P).ncard := hev.mpr he.even
          have hR_ge : 2 ≤ (V(H) \ ⋃₀ P).ncard := by
            rcases hR_even with ⟨k, hk⟩
            omega
          have hdiff_pos : 0 < ((V(H) \ ⋃₀ P) \ {y}).ncard := by
            have hc := Set.ncard_sdiff_singleton_of_mem hyR
            omega
          obtain ⟨x, hx⟩ := (Set.ncard_pos hV.sdiff.sdiff).mp hdiff_pos
          have hxV : x ∈ V(H) := hx.1.1
          have hxU : x ∉ ⋃₀ P := hx.1.2
          have hxy : x ≠ y := hx.2
          have hx_del : x ∈ V(deleteVertex H y) := by
            rw [deleteVertex_vertexSet]
            exact ⟨hxV, hxy⟩
          refine .avoStep x hx_del ?_
          let K := contractVertex (deleteVertex H y) x
          have hKV : V(K).Finite :=
            finite_vertexSet_contractVertex (finite_vertexSet_deleteVertex hV y) x
          have hKeven : IsEven K := by
            rw [isEven_def]
            refine ⟨hKV, ?_⟩
            have h1 := order_deleteVertex_of_mem hV hy
            have h2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex hV y) hx_del
            have hord' := he.even
            rw [← h1, ← h2] at hord'
            rcases hord' with ⟨k, hk⟩
            exact ⟨k - 1, by dsimp only [K]; omega⟩
          have hKord : K.order < n := by
            have h1 := order_deleteVertex_of_mem hV hy
            have h2 := order_contractVertex_of_mem (finite_vertexSet_deleteVertex hV y) hx_del
            dsimp only [K]
            omega
          have hP' : IsPairing K P := by
            refine ⟨fun π hπ ↦ ?_, hP.2.1, fun e heE ↦ ?_⟩
            · refine ⟨?_, (hP.1 π hπ).2⟩
              intro z hz
              rw [contractVertex_vertexSet, deleteVertex_vertexSet]
              exact ⟨⟨(hP.1 π hπ).1 hz, fun h ↦ hyU ⟨π, hπ, h ▸ hz⟩⟩,
                fun h ↦ hxU ⟨π, hπ, h ▸ hz⟩⟩
            · rw [mem_contractVertex_edgeSet_iff] at heE
              rcases heE with ⟨e₁, he₁, rfl⟩
              rw [mem_deleteVertex_edgeSet_iff] at he₁
              obtain ⟨π, hπ, hπsub⟩ := hP.2.2 e₁ he₁.1
              refine ⟨π, hπ, Set.subset_sdiff_singleton hπsub ?_⟩
              intro hxπ
              exact hxU ⟨π, hπ, hxπ⟩
          have hAw := ih _ hKord hKV (Nat.le_refl _) hP'
          rcases hAw with ⟨_, hf⟩ | ⟨hoK, _⟩
          · exact hf
          · exact False.elim (not_isEven_and_isOdd ⟨hKeven, hoK⟩)
    · refine Or.inr ⟨ho, ?_⟩
      have hR_odd : ¬ Even (V(H) \ ⋃₀ P).ncard := by
        rw [hev, Nat.not_even_iff_odd]
        exact ho.odd
      have hR_ne : V(H) \ ⋃₀ P ≠ ∅ := by
        intro h0
        simp [h0] at hR_odd
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hR_ne
      have hxV : x ∈ V(H) := hx.1
      have hxU : x ∉ ⋃₀ P := hx.2
      refine .avoStep x hxV ?_
      let K := contractVertex H x
      have hKV : V(K).Finite := finite_vertexSet_contractVertex hV x
      have hKeven : IsEven K := (isEven_contractVertex_iff hV hxV).mpr ho
      have hKord : K.order < n := by
        have := order_contractVertex_of_mem hV hxV
        dsimp only [K]
        omega
      have hP' : IsPairing K P := by
        refine ⟨fun π hπ ↦ ?_, hP.2.1, fun e heE ↦ ?_⟩
        · refine ⟨?_, (hP.1 π hπ).2⟩
          intro z hz
          rw [contractVertex_vertexSet]
          exact ⟨(hP.1 π hπ).1 hz, fun h ↦ hxU ⟨π, hπ, h ▸ hz⟩⟩
        · rw [mem_contractVertex_edgeSet_iff] at heE
          rcases heE with ⟨e₀, he₀, rfl⟩
          obtain ⟨π, hπ, hπsub⟩ := hP.2.2 e₀ he₀
          refine ⟨π, hπ, Set.subset_sdiff_singleton hπsub ?_⟩
          intro hxπ
          exact hxU ⟨π, hπ, hxπ⟩
      have hAw := ih _ hKord hKV (Nat.le_refl _) hP'
      rcases hAw with ⟨_, hf⟩ | ⟨hoK, _⟩
      · exact hf
      · exact False.elim (not_isEven_and_isOdd ⟨hKeven, hoK⟩)

/-- Proposition `\ref{prop:pairing}` (Pairing Principle): if a finite hypergraph `H` admits a
pairing, then $o(H) = \mathcal{A}$. -/
theorem prop_pairing {H : Hypergraph V} (hV : V(H).Finite) {P : Set (Set V)}
    (hP : IsPairing H P) : outcome H = .avoider :=
  outcome_eq_avoider_iff.mpr (prop_pairing_aux H.order hV (Nat.le_refl _) hP)

end Pairing

end Papers.arxiv_2503_21672
