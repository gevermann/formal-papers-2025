module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Becker, Fabian Frank, "On Minimal
   Achievable Quotas in Multiwinner Voting", arXiv:2510.19620, https://arxiv.org/abs/2510.19620.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19620.Complexity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Party-List Exact Formulas and Braun Max-Heap d'Hondt Algorithm

This module formalizes the structural results and d'Hondt Braun-heap algorithm for Section 6.1
and Theorem 6.2 (`theorem:party_domain_ejr`, `arxiv_v2.tex:685-704, 1717-1759`) of Becker and Frank
(`arXiv:2510.19620`):
- Equivalence of `α`-EJR+ and `α`-EJR on party-list instances
  (`partyList_satisfiesAlphaEJRPlus_iff_ejr`, `partyList_optAlphaEJRPlus_eq_ejr`).
- Exact party-list formulas for `α_EJR+^W(I)` and `α_JR^W(I)`
  (`partyList_alphaValueEJRPlus_eq_max`, `partyList_alphaValueJR_eq_max`).
- General d'Hondt optimality bridge (`partyList_dhondt_optimality_of_inv`).
- Verified Braun binary max-heap implementation of d'Hondt (`dhondtHeapCompute`) with proved
  `O(|P| + k log |P|)` comparison bound (`dhondtHeapCompute_comparisons_le`) and exactness
  (`theorem_party_domain_ejr_plus`).
-/

public section

namespace Papers.arxiv_2510_19620

open PaperLib.ApprovalVoting
open scoped BigOperators

/-! ### Party-List Structural Lemmas and Equivalence of `α`-EJR+ and `α`-EJR -/

/-- On a party-list profile, any two voters approving a common candidate share the exact same
approval ballot. -/
theorem partyList_approvals_eq_of_common {V C : Type*} [Fintype V] [Fintype C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListProfile) {u v : V} {c : C}
    (hu : c ∈ E.approvals u) (hv : c ∈ E.approvals v) :
    E.approvals u = E.approvals v := by
  rw [ApprovalElection.isPartyListProfile_iff] at hPL
  rcases hPL u v with heq | hdisj
  · exact heq
  · exact (Finset.disjoint_left.mp hdisj hu hv).elim

/-- On a party-list instance (`arxiv_v2.tex:1720-1724`), `α`-EJR+ and `α`-EJR coincide for every
committee `W` and every `α > 0`. -/
theorem partyList_satisfiesAlphaEJRPlus_iff_ejr {V C : Type*} [Fintype V] [Fintype C]
    [DecidableEq C] {E : ApprovalElection V C} (hPL : E.IsPartyListInstance)
    {α : ℝ} (hα : 0 < α) (W : Finset C) :
    E.SatisfiesAlphaEJRPlus α W ↔ E.SatisfiesAlphaEJR α W := by
  rw [ApprovalElection.isPartyListInstance_iff] at hPL
  refine ⟨fun h ↦ E.satisfiesAlphaEJR_of_satisfiesAlphaEJRPlus (Or.inl hα) h, fun hEJR ↦ ?_⟩
  rw [ApprovalElection.satisfiesAlphaEJRPlus_iff]
  rintro ⟨c, S, ℓ, hcW, hℓ1, hℓk, hScard, hcS, hSlt⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (mul_pos hα (Nat.cast_pos.mpr (by omega))) E.hareQuota_pos) hScard
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (show 0 < S.card by exact_mod_cast hS_pos)
  have hcoh : E.IsAlphaCohesive α ℓ S := by
    rw [ApprovalElection.isAlphaCohesive_iff]
    refine ⟨hℓ1, hℓk, hScard, ?_⟩
    have hsub : E.approvals v₀ ⊆ E.commonApprovals S := by
      intro c' hc'
      rw [E.mem_commonApprovals_iff]
      intro v hv
      have heq := partyList_approvals_eq_of_common hPL.1
        ((E.mem_commonApprovals_iff.mp hcS) v₀ hv₀) ((E.mem_commonApprovals_iff.mp hcS) v hv)
      rwa [← heq]
    exact le_trans (le_trans hℓk (hPL.2 v₀)) (Finset.card_le_card hsub)
  rw [ApprovalElection.satisfiesAlphaEJR_iff] at hEJR
  obtain ⟨v, hv, hsat⟩ := hEJR ℓ S hcoh
  have := hSlt v hv
  omega

/-- On a party-list instance, `α_EJR+^W(I) = α_EJR^W(I)`. -/
theorem partyList_alphaValueEJRPlus_eq_ejr {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) (W : Finset C) :
    E.alphaValueEJRPlus W = E.alphaValueEJR W := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    obtain ⟨α, hlt1, hlt2⟩ := exists_between hgt
    have hαpos : 0 < α := lt_of_le_of_lt (E.alphaValueEJR_nonneg W) hlt1
    have hEJR : E.SatisfiesAlphaEJR α W := by
      rw [E.satisfiesAlphaEJR_iff_gt_alphaValueEJRRat hαpos, ← E.alphaValueEJR_eq_alphaValueEJRRat]
      exact hlt1
    have hEP := (partyList_satisfiesAlphaEJRPlus_iff_ejr hPL hαpos W).mpr hEJR
    rw [E.satisfiesAlphaEJRPlus_iff_gt_alphaValueEJRPlusRat hαpos,
      ← E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat] at hEP
    linarith
  · exact E.alphaValueEJR_le_alphaValueEJRPlus W

/-- On a party-list instance, `α_EJR+^*(I) = α_EJR^*(I)`. -/
theorem partyList_optAlphaEJRPlus_eq_ejr {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) :
    E.optAlphaEJRPlus = E.optAlphaEJR := by
  have h1 : E.optAlphaEJRPlus ≤ E.optAlphaEJR := by
    obtain ⟨W, hWcard, hWeq⟩ := E.exists_committee_alphaValueEJR_eq_optAlphaEJR
    rw [← hWeq, ← partyList_alphaValueEJRPlus_eq_ejr hPL W]
    exact E.optAlphaEJRPlus_le hWcard
  exact le_antisymm h1 E.optAlphaEJR_le_optAlphaEJRPlus

/-! ### Exact Formula for Party-List Instances -/

/-- The distinct parties (approval sets) of an election `E`. -/
@[expose] def partySet {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) : Finset (Finset C) :=
  Finset.univ.image E.approvals

/-- Membership characterization of `partySet E`. -/
theorem mem_partySet_iff {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} {p : Finset C} :
    p ∈ partySet E ↔ ∃ v : V, E.approvals v = p := by
  simp [partySet]

/-- The support size `s_p = |{v ∈ N | A_v = p}|` of a party `p`. -/
@[expose] def partySupport {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : ApprovalElection V C) (p : Finset C) : ℕ :=
  (Finset.univ.filter (fun v : V ↦ E.approvals v = p)).card

/-- Computing `partySupport E p` via any pointwise equivalent predicate `q` on voters. -/
theorem partySupport_eq_card_of_iff {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} {p : Finset C} {q : V → Prop} [DecidablePred q]
    (hq : ∀ v : V, E.approvals v = p ↔ q v) :
    partySupport E p = (Finset.univ.filter q).card := by
  unfold partySupport
  congr 1
  ext v
  simp [hq v]

/-- Distinct parties in a party-list profile are pairwise disjoint. -/
theorem partySet_pairwise_disjoint {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListProfile) :
    (partySet E : Set (Finset C)).PairwiseDisjoint id := by
  rw [ApprovalElection.isPartyListProfile_iff] at hPL
  intro p₁ hp₁ p₂ hp₂ hne
  rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, rfl⟩
  exact (hPL v₁ v₂).resolve_left hne

/-- The sum of party-committee intersections is bounded by committee cardinality. -/
theorem sum_card_inter_partySet_le {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListProfile) (W : Finset C) :
    ∑ p ∈ partySet E, (p ∩ W).card ≤ W.card := by
  rw [← Finset.card_biUnion (by
      intro p₁ hp₁ p₂ hp₂ hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (partySet_pairwise_disjoint hPL hp₁ hp₂ hne))]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)

/-- Exact party-list formula for `α_EJR+^W(I)` (`= α_EJR^W(I)`):
`α_EJR+^W(I)` is the maximum over parties `p ∈ partySet E` with `|p ∩ W| < k` of
`(s_p / (|p ∩ W| + 1)) * (k / n)` (or `0` if every party holds `≥ k` seats). -/
theorem partyList_alphaValueEJRPlus_eq_max {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) (W : Finset C) :
    (∀ p ∈ partySet E, (p ∩ W).card < E.size →
      ((partySupport E p : ℝ) / (((p ∩ W).card + 1 : ℕ) : ℝ)) *
        ((E.size : ℝ) / (Fintype.card V : ℝ)) ≤ E.alphaValueEJRPlus W) ∧
    (E.alphaValueEJRPlus W = 0 ∨
      ∃ p ∈ partySet E, (p ∩ W).card < E.size ∧
        E.alphaValueEJRPlus W =
          ((partySupport E p : ℝ) / (((p ∩ W).card + 1 : ℕ) : ℝ)) *
            ((E.size : ℝ) / (Fintype.card V : ℝ))) := by
  rw [ApprovalElection.isPartyListInstance_iff] at hPL
  have h1 : ∀ p ∈ partySet E, (p ∩ W).card < E.size →
      ((partySupport E p : ℝ) / (((p ∩ W).card + 1 : ℕ) : ℝ)) *
        ((E.size : ℝ) / (Fintype.card V : ℝ)) ≤ E.alphaValueEJRPlus W := by
    intro p hp hlt
    have hcard_p : E.size ≤ p.card := by
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩; exact hPL.2 v
    have hne_sdiff : (p \ W).Nonempty := by
      have hcard_lt : (p ∩ W).card < p.card := lt_of_lt_of_le hlt hcard_p
      have hpart := Finset.card_sdiff_add_card_inter p W
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hne_sdiff
    rcases Finset.mem_sdiff.mp hc with ⟨hcp, hcW⟩
    have hsub : Finset.univ.filter (fun v : V ↦ E.approvals v = p) ⊆
        Finset.univ.filter (fun v : V ↦ c ∈ E.approvals v ∧ (E.approvals v ∩ W).card <
          (p ∩ W).card + 1) := by
      intro v hv
      have hAv : E.approvals v = p := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter, hAv]
      exact ⟨Finset.mem_univ _, hcp, Nat.lt_succ_self _⟩
    have hle_act : partySupport E p ≤
        (Finset.univ.filter (fun v : V ↦ c ∈ E.approvals v ∧
          (E.approvals v ∩ W).card < (p ∩ W).card + 1)).card :=
      Finset.card_le_card hsub
    have hnonneg : (0 : ℚ) ≤ E.alphaValueEJRPlusRat W := by
      have := E.alphaValueEJRPlus_nonneg W
      rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat] at this
      exact_mod_cast this
    have hq := (E.alphaValueEJRPlusRat_le_iff hnonneg).mp le_rfl c ((p ∩ W).card + 1) hcW
      (Nat.succ_pos _) (by omega)
    rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat]
    have hqr : (((Finset.univ.filter (fun v : V ↦ c ∈ E.approvals v ∧
          (E.approvals v ∩ W).card < (p ∩ W).card + 1)).card : ℚ) *
        ((E.size : ℚ) / ((((p ∩ W).card + 1 : ℕ) : ℚ) * (Fintype.card V : ℚ))) : ℝ) ≤
        (E.alphaValueEJRPlusRat W : ℝ) := by exact_mod_cast hq
    have hmul : ((partySupport E p : ℝ) / (((p ∩ W).card + 1 : ℕ) : ℝ)) *
        ((E.size : ℝ) / (Fintype.card V : ℝ)) =
        (partySupport E p : ℝ) *
          ((E.size : ℝ) / ((((p ∩ W).card + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ))) := by
      have h1' : (((p ∩ W).card + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2' : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
      field_simp [h1', h2']
    have hle_r : (partySupport E p : ℝ) ≤
        ((Finset.univ.filter (fun v : V ↦ c ∈ E.approvals v ∧
          (E.approvals v ∩ W).card < (p ∩ W).card + 1)).card : ℝ) := by exact_mod_cast hle_act
    rw [hmul]
    calc (partySupport E p : ℝ) *
            ((E.size : ℝ) / ((((p ∩ W).card + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ)))
        ≤ ((Finset.univ.filter (fun v : V ↦ c ∈ E.approvals v ∧
              (E.approvals v ∩ W).card < (p ∩ W).card + 1)).card : ℝ) *
            ((E.size : ℝ) / ((((p ∩ W).card + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ))) :=
          mul_le_mul_of_nonneg_right hle_r (by positivity)
      _ ≤ (E.alphaValueEJRPlusRat W : ℝ) := by push_cast at hqr ⊢; exact hqr
  refine ⟨h1, ?_⟩
  by_cases h0 : E.alphaValueEJRPlus W = 0
  · exact Or.inl h0
  · right
    rcases E.exists_pair_alphaValueEJRPlusRat_eq W with hzero | ⟨c, ℓ, hcW, hℓ1, hℓk, hEq⟩
    · exfalso; exact h0 (by rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat, hzero, Rat.cast_zero])
    · have hact_pos : 0 < (Finset.univ.filter (fun v : V ↦
          c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card := by
        by_contra hz
        have hcard0 : (Finset.univ.filter (fun v : V ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card = 0 := by omega
        rw [hcard0, Nat.cast_zero, zero_mul] at hEq
        exact h0 (by rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat, hEq, Rat.cast_zero])
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hact_pos
      let p := E.approvals v₀
      have hp : p ∈ partySet E := Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
      have hsub : Finset.univ.filter (fun v : V ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ) ⊆
          Finset.univ.filter (fun v : V ↦ E.approvals v = p) := by
        intro v hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact partyList_approvals_eq_of_common hPL.1
          (Finset.mem_filter.mp hv).2.1 (Finset.mem_filter.mp hv₀).2.1
      have hcard_le : (Finset.univ.filter (fun v : V ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card ≤ partySupport E p :=
        Finset.card_le_card hsub
      have hlt_ℓ : (p ∩ W).card + 1 ≤ ℓ := (Finset.mem_filter.mp hv₀).2.2
      have hp_lt : (p ∩ W).card < E.size := by omega
      refine ⟨p, hp, hp_lt, le_antisymm ?_ (h1 p hp hp_lt)⟩
      rw [E.alphaValueEJRPlus_eq_alphaValueEJRPlusRat, hEq]
      push_cast
      have hdiv_le : ((Finset.univ.filter (fun v : V ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ) / (ℓ : ℝ) ≤
          (partySupport E p : ℝ) / (((p ∩ W).card + 1 : ℕ) : ℝ) :=
        div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard_le) (by positivity)
          (by exact_mod_cast hlt_ℓ)
      have hrew : ((Finset.univ.filter (fun v : V ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ) *
          ((E.size : ℝ) / ((ℓ : ℝ) * (Fintype.card V : ℝ))) =
          (((Finset.univ.filter (fun v : V ↦
            c ∈ E.approvals v ∧ (E.approvals v ∩ W).card < ℓ)).card : ℝ) / (ℓ : ℝ)) *
            ((E.size : ℝ) / (Fintype.card V : ℝ)) := by
        have hℓr : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnr : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt E.numVoters_pos_real
        field_simp [hℓr, hnr]
      rw [hrew]
      push_cast at hdiv_le ⊢
      exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)

/-- Exact party-list formula for `α_JR^W(I)`: `α_JR^W(I)` is the maximum over uncovered parties
`p ∈ partySet E` (`p ∩ W = ∅`) of `s_p * (k / n)` (or `0` if every party is covered). -/
theorem partyList_alphaValueJR_eq_max {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) (W : Finset C) :
    (∀ p ∈ partySet E, p ∩ W = ∅ →
      (partySupport E p : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) ≤ E.alphaValueJR W) ∧
    (E.alphaValueJR W = 0 ∨
      ∃ p ∈ partySet E, p ∩ W = ∅ ∧
        E.alphaValueJR W = (partySupport E p : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ))) := by
  rw [ApprovalElection.isPartyListInstance_iff] at hPL
  have h1 : ∀ p ∈ partySet E, p ∩ W = ∅ →
      (partySupport E p : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) ≤ E.alphaValueJR W := by
    intro p hp hemp
    have hcard_p : E.size ≤ p.card := by
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩; exact hPL.2 v
    obtain ⟨c, hcp⟩ := Finset.card_pos.mp (lt_of_lt_of_le E.size_pos hcard_p)
    have hcW : c ∉ W := fun h ↦ Finset.notMem_empty c (hemp ▸ Finset.mem_inter.mpr ⟨hcp, h⟩)
    have hsub : Finset.univ.filter (fun v : V ↦ E.approvals v = p) ⊆
        Finset.univ.filter (fun v : V ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v) := by
      intro v hv
      have hAv : E.approvals v = p := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAv ▸ hemp, hAv ▸ hcp⟩
    have hle := (Finset.card_le_card hsub).trans (E.le_maxUncoveredJR_of_notMem hcW)
    rw [E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  refine ⟨h1, ?_⟩
  by_cases h0 : E.maxUncoveredJR W = 0
  · left; rw [E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq, h0]; simp
  · right
    have hpos : 0 < E.maxUncoveredJR W := Nat.pos_of_ne_zero h0
    have hex : ∃ c ∉ W,
        (Finset.univ.filter (fun v : V ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v)).card =
          E.maxUncoveredJR W := by
      by_contra hall; push Not at hall
      have hle : E.maxUncoveredJR W ≤ E.maxUncoveredJR W - 1 := by
        rw [E.maxUncoveredJR_le_iff]
        intro c hcW
        have := lt_of_le_of_ne (E.le_maxUncoveredJR_of_notMem hcW) (hall c hcW)
        omega
      omega
    rcases hex with ⟨c, _, hceq⟩
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (hceq.symm ▸ hpos)
    have hv₀' := (Finset.mem_filter.mp hv₀).2
    let p := E.approvals v₀
    have hp : p ∈ partySet E := Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
    have hsub : Finset.univ.filter (fun v : V ↦ E.approvals v ∩ W = ∅ ∧ c ∈ E.approvals v) ⊆
        Finset.univ.filter (fun v : V ↦ E.approvals v = p) := fun v hv ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        partyList_approvals_eq_of_common hPL.1 (Finset.mem_filter.mp hv).2.2 hv₀'.2⟩
    have hle_p : E.maxUncoveredJR W ≤ partySupport E p := hceq ▸ Finset.card_le_card hsub
    refine ⟨p, hp, hv₀'.1, le_antisymm ?_ (h1 p hp hv₀'.1)⟩
    rw [E.alphaValueJR_eq_alphaValueJRRat, E.alphaValueJRRat_eq]
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_p) (by positivity)

/-! ### Braun Binary Max-Heap for d'Hondt in `O(|P| + k log |P|)` Comparisons -/

/-- Entry in the d'Hondt max-heap: `(partyIdx, support, seats)`. -/
abbrev DHondtEntry := ℕ × ℕ × ℕ

/-- Effective d'Hondt numerator for committee size `k`: `s` while `w < k`, and `0` once `w ≥ k`
(a party holding all `k` seats can no longer cause an `α`-EJR+ violation). -/
@[expose] def dhondtNum (k : ℕ) (a : DHondtEntry) : ℕ :=
  if a.2.2 < k then a.2.1 else 0

/-- Exact rational d'Hondt priority score `(if w < k then s else 0) / (w + 1)`. -/
@[expose] def dhondtScore (k : ℕ) (a : DHondtEntry) : ℚ :=
  (dhondtNum k a : ℚ) / ((a.2.2 + 1 : ℕ) : ℚ)

/-- When `w < k`, the d'Hondt score of `(i, s, w)` is `s / (w + 1)`. -/
theorem dhondtScore_of_lt {k i s w : ℕ} (h : w < k) :
    dhondtScore k (i, s, w) = (s : ℚ) / ((w + 1 : ℕ) : ℚ) := by
  simp [dhondtScore, dhondtNum, h]

/-- Once `k ≤ w`, the d'Hondt score of `(i, s, w)` drops to `0`. -/
theorem dhondtScore_of_ge {k i s w : ℕ} (h : k ≤ w) :
    dhondtScore k (i, s, w) = 0 := by
  simp [dhondtScore, dhondtNum, Nat.not_lt.mpr h]

/-- Adding one seat to `(i, s, w)` yields score at most `s / (w + 1)`. -/
theorem dhondtScore_succ_le (k i s w : ℕ) :
    dhondtScore k (i, s, w + 1) ≤ (s : ℚ) / ((w + 1 : ℕ) : ℚ) := by
  by_cases h : w + 1 < k
  · rw [dhondtScore_of_lt h]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast Nat.le_succ _)
  · rw [dhondtScore_of_ge (Nat.not_lt.mp h)]; positivity

/-- Strict comparison characterization of `dhondtScore` in cross-multiplied integer arithmetic. -/
theorem dhondtScore_lt_iff (k i₁ s₁ w₁ i₂ s₂ w₂ : ℕ) :
    dhondtScore k (i₁, s₁, w₁) < dhondtScore k (i₂, s₂, w₂) ↔
      (if w₁ < k then s₁ else 0) * (w₂ + 1) < (if w₂ < k then s₂ else 0) * (w₁ + 1) := by
  unfold dhondtScore dhondtNum
  have ha : (0 : ℚ) < ((w₁ + 1 : ℕ) : ℚ) := by positivity
  have hb : (0 : ℚ) < ((w₂ + 1 : ℕ) : ℚ) := by positivity
  rw [div_lt_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

/-- d'Hondt priority comparison `dhondtScore k a ≤ dhondtScore k b` in integer arithmetic. -/
def dhondtLE (k : ℕ) (a b : DHondtEntry) : Bool :=
  decide (dhondtNum k a * (b.2.2 + 1) ≤ dhondtNum k b * (a.2.2 + 1))

/-- Characterization of `dhondtLE` in terms of `dhondtScore`. -/
theorem dhondtLE_iff (k : ℕ) (a b : DHondtEntry) :
    dhondtLE k a b = true ↔ dhondtScore k a ≤ dhondtScore k b := by
  simp only [dhondtLE, dhondtScore, decide_eq_true_eq]
  have ha : (0 : ℚ) < ((a.2.2 + 1 : ℕ) : ℚ) := by positivity
  have hb : (0 : ℚ) < ((b.2.2 + 1 : ℕ) : ℚ) := by positivity
  rw [div_le_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

private theorem dhondtLE_trans {k : ℕ} {a b c : DHondtEntry}
    (hab : dhondtLE k a b = true) (hbc : dhondtLE k b c = true) : dhondtLE k a c = true := by
  rw [dhondtLE_iff] at hab hbc ⊢; exact le_trans hab hbc

private theorem dhondtLE_total (k : ℕ) (a b : DHondtEntry) :
    dhondtLE k a b = true ∨ dhondtLE k b a = true := by
  rw [dhondtLE_iff, dhondtLE_iff]; exact le_total _ _

/-- General d'Hondt optimality bridge: any party seat allocation `w` summing to `k` whose positive
entries dominate every party's next-seat score achieves `E.optAlphaEJRPlus`. -/
theorem partyList_dhondt_optimality_of_inv {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) (w : Finset C → ℕ)
    (hsum : ∑ p ∈ partySet E, w p = E.size)
    (hopt : ∀ p ∈ partySet E, 0 < w p → ∀ q ∈ partySet E,
      dhondtScore E.size (0, partySupport E q, w q) ≤ (partySupport E p : ℚ) / (w p : ℚ))
    (best : ℚ)
    (hbest_ge : ∀ p ∈ partySet E, dhondtScore E.size (0, partySupport E p, w p) ≤ best)
    (hbest_att : best = 0 ∨
      ∃ p ∈ partySet E, dhondtScore E.size (0, partySupport E p, w p) = best) :
    E.optAlphaEJRPlus = (best : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) := by
  have hPL' := (ApprovalElection.isPartyListInstance_iff E).mp hPL
  -- Construct a committee `W` of size `k` giving `w p` seats to each party `p`.
  have hex_W : ∃ W : Finset C, W.card = E.size ∧ ∀ p ∈ partySet E, (p ∩ W).card = w p := by
    have hle_p : ∀ p ∈ partySet E, w p ≤ p.card := by
      intro p hp
      have hw_le : w p ≤ E.size := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
      rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
      exact le_trans hw_le (hPL'.2 v)
    have hchoose : ∀ p ∈ partySet E, ∃ Sp : Finset C, Sp ⊆ p ∧ Sp.card = w p :=
      fun p hp ↦ Finset.exists_subset_card_eq (hle_p p hp)
    classical
    let Sfun : Finset C → Finset C := fun p ↦
      if hp : p ∈ partySet E then Classical.choose (hchoose p hp) else ∅
    have hSfun : ∀ p ∈ partySet E, Sfun p ⊆ p ∧ (Sfun p).card = w p := fun p hp ↦ by
      simp only [Sfun, hp, ↓reduceDIte]; exact Classical.choose_spec (hchoose p hp)
    let W := (partySet E).biUnion Sfun
    have hdisj : (partySet E : Set (Finset C)).PairwiseDisjoint Sfun := by
      intro p₁ hp₁ p₂ hp₂ hne
      exact Disjoint.mono (hSfun p₁ hp₁).1 (hSfun p₂ hp₂).1
        (partySet_pairwise_disjoint hPL'.1 hp₁ hp₂ hne)
    refine ⟨W, ?_, fun p hp ↦ ?_⟩
    · rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun p hp ↦ (hSfun p hp).2, hsum]
    · have hEq : p ∩ W = Sfun p := by
        ext c
        simp only [Finset.mem_inter, W, Finset.mem_biUnion]
        refine ⟨fun ⟨hcp, q, hq, hcq⟩ ↦ ?_, fun hc ↦ ⟨(hSfun p hp).1 hc, p, hp, hc⟩⟩
        by_cases hpq : p = q
        · rwa [hpq]
        · exact (Finset.disjoint_left.mp (partySet_pairwise_disjoint hPL'.1 hp hq hpq)
            hcp ((hSfun q hq).1 hcq)).elim
      rw [hEq, (hSfun p hp).2]
  obtain ⟨W, hWcard, hWseats⟩ := hex_W
  have hW_val : E.alphaValueEJRPlus W = (best : ℝ) * ((E.size : ℝ) / (Fintype.card V : ℝ)) := by
    apply le_antisymm
    · rcases (partyList_alphaValueEJRPlus_eq_max hPL W).2 with h0 | ⟨p, hp, hlt, hEq⟩
      · rw [h0]
        have h0' : (0 : ℚ) ≤ best := by
          rcases hbest_att with rfl | ⟨q, _, rfl⟩
          · exact le_rfl
          · unfold dhondtScore; positivity
        exact mul_nonneg (by exact_mod_cast h0') (by positivity)
      · rw [hEq, hWseats p hp]
        have hle := hbest_ge p hp
        have hlt' : w p < E.size := by rw [← hWseats p hp]; exact hlt
        have hsc : (dhondtScore E.size (0, partySupport E p, w p) : ℝ) =
            (partySupport E p : ℝ) / ((w p + 1 : ℕ) : ℝ) := by
          simp [dhondtScore, dhondtNum, hlt']
        rw [← hsc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    · rcases hbest_att with rfl | ⟨p, hp, rfl⟩
      · rw [Rat.cast_zero, zero_mul]; exact E.alphaValueEJRPlus_nonneg W
      · by_cases hlt : w p < E.size
        · have hsc : (dhondtScore E.size (0, partySupport E p, w p) : ℝ) =
              (partySupport E p : ℝ) / (((p ∩ W).card + 1 : ℕ) : ℝ) := by
            rw [hWseats p hp]; simp [dhondtScore, dhondtNum, hlt]
          rw [hsc]
          exact (partyList_alphaValueEJRPlus_eq_max hPL W).1 p hp (by rw [hWseats p hp]; exact hlt)
        · simp only [dhondtScore, dhondtNum, hlt, ↓reduceIte, Nat.cast_zero, zero_div,
            Rat.cast_zero, zero_mul]
          exact E.alphaValueEJRPlus_nonneg W
  rw [← hW_val]
  apply le_antisymm (E.optAlphaEJRPlus_le hWcard)
  obtain ⟨W', hW'card, hW'eq⟩ := E.exists_committee_alphaValueEJRPlus_eq_optAlphaEJRPlus
  rw [← hW'eq, hW_val]
  rcases hbest_att with rfl | ⟨p, hp, rfl⟩
  · rw [Rat.cast_zero, zero_mul]; exact E.alphaValueEJRPlus_nonneg W'
  · by_cases hsum_eq : ∀ q ∈ partySet E, (q ∩ W').card = w q
    · by_cases hlt : w p < E.size
      · have hsc : (dhondtScore E.size (0, partySupport E p, w p) : ℝ) =
            (partySupport E p : ℝ) / (((p ∩ W').card + 1 : ℕ) : ℝ) := by
          rw [hsum_eq p hp]; simp [dhondtScore, dhondtNum, hlt]
        rw [hsc]
        exact (partyList_alphaValueEJRPlus_eq_max hPL W').1 p hp (by rw [hsum_eq p hp]; exact hlt)
      · simp only [dhondtScore, dhondtNum, hlt, ↓reduceIte, Nat.cast_zero, zero_div,
          Rat.cast_zero, zero_mul]
        exact E.alphaValueEJRPlus_nonneg W'
    · push Not at hsum_eq
      have hex_lt : ∃ q ∈ partySet E, (q ∩ W').card < w q := by
        by_contra hall; push Not at hall
        have hge_sum : E.size ≤ ∑ q ∈ partySet E, (q ∩ W').card := by
          rw [← hsum]; exact Finset.sum_le_sum hall
        have hle_sum : ∑ q ∈ partySet E, (q ∩ W').card ≤ E.size := by
          rw [← hW'card]; exact sum_card_inter_partySet_le hPL'.1 W'
        rcases hsum_eq with ⟨q₀, hq₀, hne₀⟩
        have hstrict : w q₀ < (q₀ ∩ W').card := lt_of_le_of_ne (hall q₀ hq₀) hne₀.symm
        have := Finset.sum_lt_sum hall ⟨q₀, hq₀, hstrict⟩
        omega
      rcases hex_lt with ⟨q₀, hq₀, hlt₀⟩
      have hpos₀ : 0 < w q₀ := by omega
      have hw_le_k : w q₀ ≤ E.size := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₀
      have hq₀_lt : (q₀ ∩ W').card < E.size := by omega
      have h1 := hopt q₀ hq₀ hpos₀ p hp
      have h2 : (partySupport E q₀ : ℚ) / (w q₀ : ℚ) ≤
          (partySupport E q₀ : ℚ) / (((q₀ ∩ W').card + 1 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hlt₀)
      have h12 : (dhondtScore E.size (0, partySupport E p, w p) : ℝ) ≤
          (partySupport E q₀ : ℝ) / (((q₀ ∩ W').card + 1 : ℕ) : ℝ) := by
        have hq12 : dhondtScore E.size (0, partySupport E p, w p) ≤
            (partySupport E q₀ : ℚ) / (((q₀ ∩ W').card + 1 : ℕ) : ℚ) := le_trans h1 h2
        have hr12 : (dhondtScore E.size (0, partySupport E p, w p) : ℝ) ≤
            (((partySupport E q₀ : ℚ) / (((q₀ ∩ W').card + 1 : ℕ) : ℚ)) : ℝ) := by
          exact_mod_cast hq12
        simpa using hr12
      exact le_trans (mul_le_mul_of_nonneg_right h12 (by positivity))
        ((partyList_alphaValueEJRPlus_eq_max hPL W').1 q₀ hq₀ hq₀_lt)

/-- Binary max-heap tree for d'Hondt party entries. -/
inductive BraunHeap where
  /-- Empty heap. -/
  | empty : BraunHeap
  /-- Internal node with root entry and left/right subheaps. -/
  | node : DHondtEntry → BraunHeap → BraunHeap → BraunHeap
  deriving Repr, DecidableEq

/-- Number of entries in a `BraunHeap`. -/
def BraunHeap.size : BraunHeap → ℕ
  | .empty => 0
  | .node _ l r => l.size + r.size + 1

/-- Height of a `BraunHeap` (`0` for empty, `1` for a leaf). -/
def BraunHeap.height : BraunHeap → ℕ
  | .empty => 0
  | .node _ l r => max l.height r.height + 1

/-- Floyd build potential `Ψ(T) = ∑_{v ∈ T} (height(v) - 1)`. -/
def BraunHeap.potential : BraunHeap → ℕ
  | .empty => 0
  | .node _ l r => max l.height r.height + l.potential + r.potential

/-- Flatten a `BraunHeap` to the list of its entries. -/
def BraunHeap.toList : BraunHeap → List DHondtEntry
  | .empty => []
  | .node x l r => x :: (l.toList ++ r.toList)

/-- Braun balance condition: `r.size ≤ l.size ≤ r.size + 1` at every node. -/
def BraunHeap.IsBraun : BraunHeap → Prop
  | .empty => True
  | .node _ l r => r.size ≤ l.size ∧ l.size ≤ r.size + 1 ∧ l.IsBraun ∧ r.IsBraun

/-- Max-heap ordering invariant with parameter `k`. -/
def BraunHeap.IsMaxHeap (k : ℕ) : BraunHeap → Prop
  | .empty => True
  | .node x l r =>
      (∀ y ∈ l.toList, dhondtLE k y x = true) ∧
      (∀ y ∈ r.toList, dhondtLE k y x = true) ∧
      l.IsMaxHeap k ∧ r.IsMaxHeap k

private theorem BraunHeap.height_exact (t : BraunHeap) (hb : t.IsBraun) :
    t.height = if t.size = 0 then 0 else Nat.log 2 t.size + 1 := by
  induction t with
  | empty => simp [height, size]
  | node x l r ihl ihr =>
    rcases hb with ⟨hrl, hlr, hbl, hbr⟩
    have hl := ihl hbl
    have hr := ihr hbr
    have hpos : l.size + r.size + 1 ≠ 0 := by omega
    simp only [height, size, hpos, ↓reduceIte]
    by_cases hr0 : r.size = 0
    · simp only [hr0, ↓reduceIte] at hr
      by_cases hl0 : l.size = 0
      · simp only [hl0, ↓reduceIte] at hl; rw [hl, hr, hl0, hr0]; simp
      · have hl1 : l.size = 1 := by omega
        simp only [hl1, Nat.one_ne_zero, ↓reduceIte] at hl; rw [hl, hr, hl1, hr0]; decide
    · have hl0 : l.size ≠ 0 := by omega
      simp only [hl0, hr0, ↓reduceIte] at hl hr
      have hmono : Nat.log 2 r.size ≤ Nat.log 2 l.size := Nat.log_mono_right hrl
      rw [hl, hr, max_eq_left (by omega)]
      have hlo : 2 * l.size ≤ l.size + r.size + 1 := by omega
      have h1 : Nat.log 2 l.size + 1 ≤ Nat.log 2 (l.size + r.size + 1) := by
        rw [← Nat.log_mul_base (by omega) hl0, Nat.mul_comm]
        exact Nat.log_mono_right hlo
      have h2 : Nat.log 2 (l.size + r.size + 1) ≤ Nat.log 2 l.size + 1 := by
        have hpow2 : l.size < 2 ^ (Nat.log 2 l.size + 1) :=
          Nat.lt_pow_succ_log_self (by omega) _
        have hlt : l.size + r.size + 1 < 2 ^ (Nat.log 2 l.size + 2) := by
          rw [Nat.pow_succ]; omega
        have := Nat.log_lt_of_lt_pow (by omega) hlt
        omega
      omega

private theorem BraunHeap.height_braun_bounds (x : DHondtEntry) (l r : BraunHeap)
    (hb : (BraunHeap.node x l r).IsBraun) : r.height ≤ l.height ∧ l.height ≤ r.height + 1 := by
  rcases hb with ⟨hrl, hlr, hbl, hbr⟩
  rw [l.height_exact hbl, r.height_exact hbr]
  by_cases hr0 : r.size = 0
  · by_cases hl0 : l.size = 0
    · simp [hr0, hl0]
    · have hl1 : l.size = 1 := by omega
      simp [hr0, hl1]
  · have hl0 : l.size ≠ 0 := by omega
    simp only [hr0, hl0, ↓reduceIte]
    have h1 : Nat.log 2 r.size ≤ Nat.log 2 l.size := Nat.log_mono_right hrl
    have h2 : Nat.log 2 l.size ≤ Nat.log 2 r.size + 1 := by
      calc Nat.log 2 l.size ≤ Nat.log 2 (2 * r.size) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 r.size + 1 := by rw [Nat.mul_comm, Nat.log_mul_base (by omega) hr0]
    omega

private theorem BraunHeap.potential_add_height_le (h : BraunHeap) (hb : h.IsBraun) :
    h.potential + h.height ≤ 2 * h.size := by
  induction h with
  | empty => simp [potential, height, size]
  | node x l r ihl ihr =>
    have hb_lr := BraunHeap.height_braun_bounds x l r hb
    rcases hb with ⟨_, _, hbl, hbr⟩
    have h1 := ihl hbl
    have h2 := ihr hbr
    dsimp only [potential, height, size]
    omega

/-- Sift an entry `x` down into valid subheaps `l` and `r`, returning `(newHeap, comparisons)`. -/
def BraunHeap.siftDown (k : ℕ) : DHondtEntry → BraunHeap → BraunHeap → BraunHeap × ℕ
  | x, .empty, .empty => (.node x .empty .empty, 0)
  | x, .node xl ll lr, .empty =>
      if dhondtLE k xl x then (.node x (.node xl ll lr) .empty, 1)
      else let (l', c) := siftDown k x ll lr; (.node xl l' .empty, c + 1)
  | x, .empty, .node xr rl rr =>
      if dhondtLE k xr x then (.node x .empty (.node xr rl rr), 1)
      else let (r', c) := siftDown k x rl rr; (.node xr .empty r', c + 1)
  | x, .node xl ll lr, .node xr rl rr =>
      if dhondtLE k xr xl then
        if dhondtLE k xl x then (.node x (.node xl ll lr) (.node xr rl rr), 2)
        else let (l', c) := siftDown k x ll lr; (.node xl l' (.node xr rl rr), c + 2)
      else
        if dhondtLE k xr x then (.node x (.node xl ll lr) (.node xr rl rr), 2)
        else let (r', c) := siftDown k x rl rr; (.node xr (.node xl ll lr) r', c + 2)
termination_by _ l r => l.size + r.size
decreasing_by
  all_goals (dsimp only [BraunHeap.size]; omega)

private theorem BraunHeap.siftDown_spec (k : ℕ) :
    ∀ (n : ℕ) (x : DHondtEntry) (l r : BraunHeap),
      l.size + r.size = n → l.IsMaxHeap k → r.IsMaxHeap k →
      let res := siftDown k x l r
      res.1.size = l.size + r.size + 1 ∧
      res.1.height = max l.height r.height + 1 ∧
      res.1.potential = max l.height r.height + l.potential + r.potential ∧
      (l.IsBraun → r.IsBraun → r.size ≤ l.size → l.size ≤ r.size + 1 → res.1.IsBraun) ∧
      res.1.IsMaxHeap k ∧
      res.1.toList.Perm (x :: (l.toList ++ r.toList)) ∧
      res.2 ≤ 2 * max l.height r.height := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih x l r hsz hl hr
  cases l with
  | empty =>
    cases r with
    | empty =>
      rw [siftDown]
      simp [size, height, potential, IsBraun, IsMaxHeap, toList]
    | node xr rl rr =>
      rw [siftDown]
      split_ifs with hle
      · rcases hr with ⟨h1, h2, h3, h4⟩
        refine ⟨rfl, rfl, rfl, fun _ _ hrl _ ↦ by simp [size] at hrl, ?_, List.Perm.refl _,
          by simp [height]; omega⟩
        refine ⟨by simp [toList], fun y hy ↦ ?_, trivial, ⟨h1, h2, h3, h4⟩⟩
        simp only [toList, List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | hy | hy
        · exact hle
        · exact dhondtLE_trans (h1 y hy) hle
        · exact dhondtLE_trans (h2 y hy) hle
      · have hlt : rl.size + rr.size < n := by simp [size] at hsz; omega
        rcases hr with ⟨h1, h2, h3, h4⟩
        rcases ih _ hlt x rl rr rfl h3 h4 with ⟨hs, hh, hp, _, hmh, hperm, hc⟩
        have hxl : dhondtLE k x xr = true := (dhondtLE_total k xr x).resolve_left hle
        refine ⟨by dsimp [size]; omega, by dsimp [height]; omega,
          by dsimp [potential, height]; omega,
          fun _ _ hrl _ ↦ by simp [size] at hrl, ?_, ?_, by dsimp [height]; omega⟩
        · refine ⟨by simp [toList], fun y hy ↦ ?_, trivial, hmh⟩
          have hy' := hperm.subset hy
          simp only [List.mem_cons, List.mem_append] at hy'
          rcases hy' with rfl | hy' | hy'
          · exact hxl
          · exact h1 y hy'
          · exact h2 y hy'
        · refine List.Perm.trans (List.Perm.cons xr (by simpa [toList] using hperm)) ?_
          simpa [toList] using List.Perm.swap x xr (rl.toList ++ rr.toList)
  | node xl ll lr =>
    cases r with
    | empty =>
      rw [siftDown]
      split_ifs with hle
      · rcases hl with ⟨h1, h2, h3, h4⟩
        refine ⟨rfl, rfl, rfl, fun hbl hbr hrl hlr ↦ ⟨hrl, hlr, hbl, hbr⟩, ?_, List.Perm.refl _,
          by simp [height]; omega⟩
        refine ⟨fun y hy ↦ ?_, by simp [toList], ⟨h1, h2, h3, h4⟩, trivial⟩
        simp only [toList, List.mem_cons, List.mem_append] at hy
        rcases hy with rfl | hy | hy
        · exact hle
        · exact dhondtLE_trans (h1 y hy) hle
        · exact dhondtLE_trans (h2 y hy) hle
      · have hlt : ll.size + lr.size < n := by simp [size] at hsz; omega
        rcases hl with ⟨h1, h2, h3, h4⟩
        rcases ih _ hlt x ll lr rfl h3 h4 with ⟨hs, hh, hp, hbr_ih, hmh, hperm, hc⟩
        have hxl : dhondtLE k x xl = true := (dhondtLE_total k xl x).resolve_left hle
        refine ⟨by dsimp [size]; omega, by dsimp [height]; omega,
          by dsimp [potential, height]; omega,
          fun hbl hbr hrl hlr ↦ ?_, ?_, ?_, by dsimp [height]; omega⟩
        · rcases hbl with ⟨h1b, h2b, h3b, h4b⟩
          refine ⟨by dsimp [size] at hrl ⊢; omega, by dsimp [size] at hlr ⊢; omega,
            hbr_ih h3b h4b h1b h2b, hbr⟩
        · refine ⟨fun y hy ↦ ?_, by simp [toList], hmh, trivial⟩
          have hy' := hperm.subset hy
          simp only [List.mem_cons, List.mem_append] at hy'
          rcases hy' with rfl | hy' | hy'
          · exact hxl
          · exact h1 y hy'
          · exact h2 y hy'
        · refine List.Perm.trans (List.Perm.cons xl (by simpa [toList] using hperm)) ?_
          simpa [toList] using List.Perm.swap x xl (ll.toList ++ lr.toList)
    | node xr rl rr =>
      rw [siftDown]
      split_ifs with hrxl hle hle
      · rcases hl with ⟨hl1, hl2, hl3, hl4⟩
        rcases hr with ⟨hr1, hr2, hr3, hr4⟩
        have hrx : dhondtLE k xr x = true := dhondtLE_trans hrxl hle
        refine ⟨rfl, rfl, rfl, fun hbl hbr hrl hlr ↦ ⟨hrl, hlr, hbl, hbr⟩, ?_, List.Perm.refl _,
          by simp [height]⟩
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ⟨hl1, hl2, hl3, hl4⟩, ⟨hr1, hr2, hr3, hr4⟩⟩
        · simp only [toList, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hle
          · exact dhondtLE_trans (hl1 y hy) hle
          · exact dhondtLE_trans (hl2 y hy) hle
        · simp only [toList, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hrx
          · exact dhondtLE_trans (hr1 y hy) hrx
          · exact dhondtLE_trans (hr2 y hy) hrx
      · have hlt : ll.size + lr.size < n := by simp [size] at hsz; omega
        rcases hl with ⟨hl1, hl2, hl3, hl4⟩
        rcases hr with ⟨hr1, hr2, hr3, hr4⟩
        rcases ih _ hlt x ll lr rfl hl3 hl4 with ⟨hs, hh, hp, hbr_ih, hmh, hperm, hc⟩
        have hxl : dhondtLE k x xl = true := (dhondtLE_total k xl x).resolve_left hle
        refine ⟨by dsimp [size]; omega, by dsimp [height]; omega,
          by dsimp [potential, height]; omega,
          fun hbl hbr hrl hlr ↦ ?_, ?_, ?_, by dsimp [height]; omega⟩
        · rcases hbl with ⟨h1b, h2b, h3b, h4b⟩
          refine ⟨by dsimp [size] at hrl ⊢; omega, by dsimp [size] at hlr ⊢; omega,
            hbr_ih h3b h4b h1b h2b, hbr⟩
        · refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, hmh, ⟨hr1, hr2, hr3, hr4⟩⟩
          · have hy' := hperm.subset hy
            simp only [List.mem_cons, List.mem_append] at hy'
            rcases hy' with rfl | hy' | hy'
            · exact hxl
            · exact hl1 y hy'
            · exact hl2 y hy'
          · simp only [toList, List.mem_cons, List.mem_append] at hy
            rcases hy with rfl | hy | hy
            · exact hrxl
            · exact dhondtLE_trans (hr1 y hy) hrxl
            · exact dhondtLE_trans (hr2 y hy) hrxl
        · refine List.Perm.trans
            (List.Perm.cons xl (List.Perm.append hperm List.Perm.rfl)) ?_
          simp only [toList, List.cons_append]
          exact List.Perm.swap x xl _
      · rcases hl with ⟨hl1, hl2, hl3, hl4⟩
        rcases hr with ⟨hr1, hr2, hr3, hr4⟩
        have hlrx : dhondtLE k xl xr = true := (dhondtLE_total k xr xl).resolve_left hrxl
        have hlx : dhondtLE k xl x = true := dhondtLE_trans hlrx hle
        refine ⟨rfl, rfl, rfl, fun hbl hbr hrl hlr ↦ ⟨hrl, hlr, hbl, hbr⟩, ?_, List.Perm.refl _,
          by simp [height]⟩
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ⟨hl1, hl2, hl3, hl4⟩, ⟨hr1, hr2, hr3, hr4⟩⟩
        · simp only [toList, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hlx
          · exact dhondtLE_trans (hl1 y hy) hlx
          · exact dhondtLE_trans (hl2 y hy) hlx
        · simp only [toList, List.mem_cons, List.mem_append] at hy
          rcases hy with rfl | hy | hy
          · exact hle
          · exact dhondtLE_trans (hr1 y hy) hle
          · exact dhondtLE_trans (hr2 y hy) hle
      · have hlt : rl.size + rr.size < n := by simp [size] at hsz; omega
        rcases hl with ⟨hl1, hl2, hl3, hl4⟩
        rcases hr with ⟨hr1, hr2, hr3, hr4⟩
        rcases ih _ hlt x rl rr rfl hr3 hr4 with ⟨hs, hh, hp, hbr_ih, hmh, hperm, hc⟩
        have hlrx : dhondtLE k xl xr = true := (dhondtLE_total k xr xl).resolve_left hrxl
        have hxr : dhondtLE k x xr = true := (dhondtLE_total k xr x).resolve_left hle
        refine ⟨by dsimp [size]; omega, by dsimp [height]; omega,
          by dsimp [potential, height]; omega,
          fun hbl hbr hrl hlr ↦ ?_, ?_, ?_, by dsimp [height]; omega⟩
        · rcases hbr with ⟨h1b, h2b, h3b, h4b⟩
          refine ⟨by dsimp [size] at hrl ⊢; omega, by dsimp [size] at hlr ⊢; omega,
            hbl, hbr_ih h3b h4b h1b h2b⟩
        · refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, ⟨hl1, hl2, hl3, hl4⟩, hmh⟩
          · simp only [toList, List.mem_cons, List.mem_append] at hy
            rcases hy with rfl | hy | hy
            · exact hlrx
            · exact dhondtLE_trans (hl1 y hy) hlrx
            · exact dhondtLE_trans (hl2 y hy) hlrx
          · have hy' := hperm.subset hy
            simp only [List.mem_cons, List.mem_append] at hy'
            rcases hy' with rfl | hy' | hy'
            · exact hxr
            · exact hr1 y hy'
            · exact hr2 y hy'
        · refine List.Perm.trans
            (List.Perm.cons xr (List.Perm.append List.Perm.rfl hperm)) ?_
          have hmid1 : ((xl :: (ll.toList ++ lr.toList)) ++ x :: (rl.toList ++ rr.toList)).Perm
              (x :: ((xl :: (ll.toList ++ lr.toList)) ++ (rl.toList ++ rr.toList))) :=
            List.perm_middle
          have hmid2 : ((xl :: (ll.toList ++ lr.toList)) ++ xr :: (rl.toList ++ rr.toList)).Perm
              (xr :: ((xl :: (ll.toList ++ lr.toList)) ++ (rl.toList ++ rr.toList))) :=
            List.perm_middle
          exact (List.Perm.cons xr hmid1).trans
            ((List.Perm.swap x xr _).trans (List.Perm.cons x hmid2.symm))

/-- Split a list into alternating sublists `(l, r)` with `|r| ≤ |l| ≤ |r| + 1`. -/
def splitAlt : List DHondtEntry → List DHondtEntry × List DHondtEntry
  | [] => ([], [])
  | x :: xs => let (l, r) := splitAlt xs; (x :: r, l)

private theorem splitAlt_spec (xs : List DHondtEntry) :
    (splitAlt xs).1.length + (splitAlt xs).2.length = xs.length ∧
    (splitAlt xs).2.length ≤ (splitAlt xs).1.length ∧
    (splitAlt xs).1.length ≤ (splitAlt xs).2.length + 1 ∧
    ((splitAlt xs).1 ++ (splitAlt xs).2).Perm xs := by
  induction xs with
  | nil => simp [splitAlt]
  | cons x xs ih =>
    rcases ih with ⟨h1, h2, h3, hperm⟩
    dsimp only [splitAlt]
    refine ⟨by simp; omega, by simp; omega, by simp; omega, ?_⟩
    simp only [List.cons_append]
    exact List.Perm.cons x (List.perm_append_comm.trans hperm)

/-- Floyd-style `O(|P|)` bottom-up Braun max-heap construction returning `(heap, comparisons)`. -/
def buildBraunHeap (k : ℕ) : List DHondtEntry → BraunHeap × ℕ
  | [] => (.empty, 0)
  | x :: xs =>
      let sp := splitAlt xs
      let (l, cl) := buildBraunHeap k sp.1
      let (r, cr) := buildBraunHeap k sp.2
      let (h, cs) := BraunHeap.siftDown k x l r
      (h, cl + cr + cs)
termination_by xs => xs.length
decreasing_by
  all_goals (have := (splitAlt_spec xs).1; simp only [List.length_cons]; omega)

private theorem buildBraunHeap_spec (k : ℕ) (xs : List DHondtEntry) :
    let res := buildBraunHeap k xs
    res.1.size = xs.length ∧
    res.1.IsBraun ∧
    res.1.IsMaxHeap k ∧
    res.1.toList.Perm xs ∧
    res.2 ≤ 2 * res.1.potential ∧
    res.2 ≤ 4 * xs.length := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | _ n ih =>
    cases xs with
    | nil =>
      simp only [List.length_nil] at hn; subst hn
      rw [buildBraunHeap]
      simp [BraunHeap.size, BraunHeap.IsBraun, BraunHeap.IsMaxHeap,
        BraunHeap.toList, BraunHeap.potential]
    | cons x xs =>
      have hsp := splitAlt_spec xs
      have hsp1 := hsp.1; have hsp2 := hsp.2.1; have hsp3 := hsp.2.2.1
      rw [buildBraunHeap]; dsimp only
      set ls := (splitAlt xs).1
      set rs := (splitAlt xs).2
      have hls : ls.length < n := by simp only [List.length_cons] at hn; omega
      have hrs : rs.length < n := by simp only [List.length_cons] at hn; omega
      rcases ih _ hls ls rfl with ⟨hl_sz, hl_br, hl_mh, hl_perm, hl_pot, _⟩
      rcases ih _ hrs rs rfl with ⟨hr_sz, hr_br, hr_mh, hr_perm, hr_pot, _⟩
      rcases BraunHeap.siftDown_spec k ((buildBraunHeap k ls).1.size + (buildBraunHeap k rs).1.size)
        x (buildBraunHeap k ls).1 (buildBraunHeap k rs).1 rfl hl_mh hr_mh with
        ⟨hs_sz, _, hs_pot, hs_br, hs_mh, hs_perm, hs_c⟩
      have hbr' :
          (BraunHeap.siftDown k x (buildBraunHeap k ls).1 (buildBraunHeap k rs).1).1.IsBraun :=
        hs_br hl_br hr_br (by omega) (by omega)
      have hpot_bd := BraunHeap.potential_add_height_le _ hbr'
      simp only [List.length_cons] at hn
      refine ⟨by omega, hbr', hs_mh, ?_, by omega, by omega⟩
      exact hs_perm.trans (List.Perm.cons x ((hl_perm.append hr_perm).trans hsp.2.2.2))

/-- Single d'Hondt round: give one seat to the heap root and sift it down. -/
def dhondtHeapStep (k : ℕ) : BraunHeap → BraunHeap × ℕ
  | .empty => (.empty, 0)
  | .node (idx, s, w) l r => BraunHeap.siftDown k (idx, s, w + 1) l r

/-- Run `t` rounds of the d'Hondt heap, accumulating total comparisons. -/
def dhondtHeapRun (k : ℕ) : ℕ → BraunHeap → BraunHeap × ℕ
  | 0, h => (h, 0)
  | t + 1, h =>
      let (h₁, c₁) := dhondtHeapStep k h
      let (h₂, c₂) := dhondtHeapRun k t h₁
      (h₂, c₁ + c₂)

private theorem dhondtHeapRun_empty (k t : ℕ) :
    dhondtHeapRun k t .empty = (.empty, 0) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [dhondtHeapRun, dhondtHeapStep, ih]

/-- Root d'Hondt score of a `BraunHeap` (`0` for an empty heap). -/
def BraunHeap.rootScore (k : ℕ) : BraunHeap → ℚ
  | .empty => 0
  | .node e _ _ => dhondtScore k e

/-- Complete `O(|P| + k log |P|)` Braun-heap d'Hondt computation: given party support sizes
`partySizes`, committee size `k`, and voter count `n`, returns `(α_EJR+^*(I), comparisons)`. -/
def dhondtHeapCompute (partySizes : List ℕ) (k n : ℕ) : ℚ × ℕ :=
  let init := partySizes.zipIdx.map (fun p ↦ (p.2, p.1, 0))
  let (h₀, c₀) := buildBraunHeap k init
  let (hf, c₁) := dhondtHeapRun k k h₀
  (hf.rootScore k * ((k : ℚ) / (n : ℚ)), c₀ + c₁)

/-- d'Hondt heap optimality invariant after `t` rounds (`t ≤ k`). -/
private def DHondtHeapInv (partySizes : List ℕ) (k t : ℕ) (h : BraunHeap) : Prop :=
  h.size = partySizes.length ∧
  h.IsBraun ∧
  h.IsMaxHeap k ∧
  (h.toList.map (fun e ↦ (e.1, e.2.1))).Perm (partySizes.zipIdx.map (fun p ↦ (p.2, p.1))) ∧
  (h.toList.map (fun e ↦ e.2.2)).sum = t ∧
  (∀ e ∈ h.toList, 0 < e.2.2 → ∀ y ∈ h.toList,
    dhondtScore k y ≤ (e.2.1 : ℚ) / (e.2.2 : ℚ))

private theorem dhondtHeapRun_spec (partySizes : List ℕ) (hne : 0 < partySizes.length) (k : ℕ) :
    ∀ (t : ℕ) (h : BraunHeap),
      t ≤ k → DHondtHeapInv partySizes k (k - t) h →
      let res := dhondtHeapRun k t h
      DHondtHeapInv partySizes k k res.1 ∧
      res.2 ≤ 2 * t * Nat.log 2 partySizes.length := by
  intro t
  induction t with
  | zero =>
    intro h _ hinv
    exact ⟨by simpa [dhondtHeapRun] using hinv, by simp [dhondtHeapRun]⟩
  | succ t ih =>
    intro h htk hinv
    rcases hinv with ⟨hsz, hbr, hmh, hperm_id, hsum, hopt⟩
    cases h with
    | empty =>
      simp only [BraunHeap.size] at hsz; omega
    | node e l r =>
      rcases e with ⟨idx, s, w⟩
      have hpos_sz : 0 < l.size + r.size + 1 := by omega
      have hlt_k : w < k := by
        have hw_le : w ≤ (BraunHeap.toList (.node (idx, s, w) l r) |>.map (fun e ↦ e.2.2)).sum :=
          by simp [BraunHeap.toList]
        omega
      rcases hbr with ⟨hrl, hlr, hbl, hbr'⟩
      rcases hmh with ⟨hml, hmr, hmhl, hmhr⟩
      rcases BraunHeap.siftDown_spec k (l.size + r.size) (idx, s, w + 1) l r rfl hmhl hmhr with
        ⟨hs_sz, hs_h, _, hs_br, hs_mh, hs_perm, hs_c⟩
      have hbr_new : (BraunHeap.siftDown k (idx, s, w + 1) l r).1.IsBraun :=
        hs_br hbl hbr' hrl hlr
      have hstep_cost : (dhondtHeapStep k (.node (idx, s, w) l r)).2 ≤
          2 * Nat.log 2 partySizes.length := by
        dsimp only [dhondtHeapStep]
        have hhe := (BraunHeap.node (idx, s, w) l r).height_exact ⟨hrl, hlr, hbl, hbr'⟩
        simp only [BraunHeap.height, BraunHeap.size, show l.size + r.size + 1 ≠ 0 by omega,
          ↓reduceIte] at hhe
        rw [← hsz, BraunHeap.size]
        omega
      have hinv_next : DHondtHeapInv partySizes k (k - t)
          (BraunHeap.siftDown k (idx, s, w + 1) l r).1 := by
        refine ⟨by dsimp [BraunHeap.size] at hsz ⊢; omega, hbr_new, hs_mh, ?_, ?_, ?_⟩
        · have hmap := (hs_perm.map (fun e : DHondtEntry ↦ (e.1, e.2.1)))
          simpa [BraunHeap.toList] using hmap.trans hperm_id
        · have hmap := (hs_perm.map (fun e : DHondtEntry ↦ e.2.2)).sum_eq
          simp only [BraunHeap.toList, List.map_cons, List.sum_cons] at hsum ⊢
          rw [hmap]; simp only [List.map_cons, List.sum_cons]; omega
        · intro e' he' he'pos y hy
          have he'_mem := hs_perm.subset he'
          have hy_mem := hs_perm.subset hy
          have hsc_step : dhondtScore k (idx, s, w + 1) ≤ (s : ℚ) / ((w + 1 : ℕ) : ℚ) := by
            unfold dhondtScore dhondtNum
            split_ifs
            · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (by exact_mod_cast Nat.le_succ (w + 1))
            · simp only [Nat.cast_zero, zero_div]; positivity
          have hroot_dom : ∀ z ∈ l.toList ++ r.toList,
              dhondtScore k z ≤ (s : ℚ) / ((w + 1 : ℕ) : ℚ) := by
            intro z hz
            have hle_z : dhondtLE k z (idx, s, w) = true := by
              rcases List.mem_append.mp hz with hzl | hzr
              · exact hml z hzl
              · exact hmr z hzr
            rw [dhondtLE_iff] at hle_z
            simpa [dhondtScore, dhondtNum, hlt_k] using hle_z
          simp only [List.mem_cons] at he'_mem hy_mem
          rcases he'_mem with rfl | he'_old
          · rcases hy_mem with rfl | hy_old
            · exact hsc_step
            · exact hroot_dom y hy_old
          · have he'_in : e' ∈ (BraunHeap.node (idx, s, w) l r).toList :=
              List.mem_cons_of_mem _ he'_old
            rcases hy_mem with rfl | hy_old
            · exact le_trans hsc_step
                (by simpa [dhondtScore, dhondtNum, hlt_k] using
                  hopt e' he'_in he'pos (idx, s, w) List.mem_cons_self)
            · exact hopt e' he'_in he'pos y (List.mem_cons_of_mem _ hy_old)
      rcases ih _ (by omega) hinv_next with ⟨hfin, hcost⟩
      dsimp only [dhondtHeapRun]
      refine ⟨hfin, ?_⟩
      calc (dhondtHeapStep k (.node (idx, s, w) l r)).2 +
              (dhondtHeapRun k t (dhondtHeapStep k (.node (idx, s, w) l r)).1).2
          ≤ 2 * Nat.log 2 partySizes.length + 2 * t * Nat.log 2 partySizes.length :=
            add_le_add hstep_cost hcost
        _ = 2 * (t + 1) * Nat.log 2 partySizes.length := by ring

/-- Theorem 6.2 (`O(|P| + k log |P|)` comparison bound): `dhondtHeapCompute` makes at most
`4 * |P| + 2 * k * Nat.log 2 |P|` comparisons. -/
theorem dhondtHeapCompute_comparisons_le (partySizes : List ℕ) (k n : ℕ) :
    (dhondtHeapCompute partySizes k n).2 ≤
      4 * partySizes.length + 2 * k * Nat.log 2 partySizes.length := by
  by_cases hne : 0 < partySizes.length
  · dsimp only [dhondtHeapCompute]
    set init := partySizes.zipIdx.map (fun p ↦ (p.2, p.1, 0))
    have hbuild := buildBraunHeap_spec k init
    have hinit_len : init.length = partySizes.length := by simp [init]
    have hinv0 : DHondtHeapInv partySizes k (k - k) (buildBraunHeap k init).1 := by
      refine ⟨by omega, hbuild.2.1, hbuild.2.2.1, ?_, ?_, ?_⟩
      · have hmap := hbuild.2.2.2.1.map (fun e : DHondtEntry ↦ (e.1, e.2.1))
        simpa [init, List.map_map, Function.comp_def] using hmap
      · rw [(hbuild.2.2.2.1.map (fun e : DHondtEntry ↦ e.2.2)).sum_eq]
        simp [init, List.map_map, Function.comp_def]
      · intro e he hepos
        rcases List.mem_map.mp (hbuild.2.2.2.1.subset he) with ⟨⟨_, _⟩, _, rfl⟩
        dsimp only at hepos; omega
    have hrun := (dhondtHeapRun_spec partySizes hne k k (buildBraunHeap k init).1 le_rfl hinv0).2
    omega
  · have hnil : partySizes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    dsimp only [dhondtHeapCompute]
    simp only [List.zipIdx_nil, List.map_nil]
    rw [buildBraunHeap, dhondtHeapRun_empty]
    simp

/-- Theorem 6.2 (exactness for `α_EJR+^* = α_EJR^*`, `arxiv_v2.tex:697-701, 1717-1755`):
for every party-list instance `E`, running `dhondtHeapCompute` on the party support sizes returns
`E.optAlphaEJRPlus` (`= E.optAlphaEJR`). -/
theorem theorem_party_domain_ejr_plus {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {E : ApprovalElection V C} (hPL : E.IsPartyListInstance) (partyList : List (Finset C))
    (hnd : partyList.Nodup) (hmem : ∀ p, p ∈ partyList ↔ p ∈ partySet E) :
    ((dhondtHeapCompute (partyList.map (partySupport E)) E.size (Fintype.card V)).1 : ℝ) =
      E.optAlphaEJRPlus ∧
    E.optAlphaEJRPlus = E.optAlphaEJR := by
  refine ⟨?_, partyList_optAlphaEJRPlus_eq_ejr hPL⟩
  set partySizes := partyList.map (partySupport E)
  set init := partySizes.zipIdx.map (fun p ↦ (p.2, p.1, 0))
  have hne : 0 < partySizes.length := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp E.numVoters_pos
    have hp0 : E.approvals v₀ ∈ partySet E := Finset.mem_image.mpr ⟨v₀, Finset.mem_univ _, rfl⟩
    have hmem0 : E.approvals v₀ ∈ partyList := (hmem _).mpr hp0
    simpa [partySizes] using List.length_pos_of_mem hmem0
  have hbuild := buildBraunHeap_spec E.size init
  have hinv0 : DHondtHeapInv partySizes E.size (E.size -
    E.size) (buildBraunHeap E.size init).1 := by
    refine ⟨by simp [init, hbuild.1], hbuild.2.1, hbuild.2.2.1, ?_, ?_, ?_⟩
    · have hmap := hbuild.2.2.2.1.map (fun e : DHondtEntry ↦ (e.1, e.2.1))
      simpa [init, List.map_map, Function.comp_def] using hmap
    · rw [(hbuild.2.2.2.1.map (fun e : DHondtEntry ↦ e.2.2)).sum_eq]
      simp [init, List.map_map, Function.comp_def]
    · intro e he hepos
      rcases List.mem_map.mp (hbuild.2.2.2.1.subset he) with ⟨⟨_, _⟩, _, rfl⟩
      dsimp only at hepos; omega
  have hfin := (dhondtHeapRun_spec partySizes hne E.size E.size (buildBraunHeap E.size init).1
    le_rfl hinv0).1
  rcases hfin with ⟨hsz, hbr, hmh, hperm_id, hsum, hopt⟩
  set hf := (dhondtHeapRun E.size E.size (buildBraunHeap E.size init).1).1
  have hidx_uniq : ∀ (i : ℕ), i < partyList.length → ∃! e ∈ hf.toList, e.1 = i := by
    intro i hi
    have hmem_zip : (i, partySizes[i]'(by simpa [partySizes] using hi)) ∈
        partySizes.zipIdx.map (fun p ↦ (p.2, p.1)) := by
      refine List.mem_map.mpr ⟨(partySizes[i]'(by simpa [partySizes] using hi), i), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [partySizes, hi], by simp⟩
    obtain ⟨e, he, hei⟩ := List.mem_map.mp (hperm_id.symm.subset hmem_zip)
    refine ⟨e, ⟨he, (Prod.mk.inj hei).1⟩, fun e' ⟨he', he'i⟩ ↦ ?_⟩
    have hnd_idx : (hf.toList.map (fun e ↦ e.1)).Nodup := by
      have h1 : (hf.toList.map (fun e ↦ e.1)).Perm (List.range partySizes.length) := by
        have h2 := hperm_id.map Prod.fst
        have h3 : (partySizes.zipIdx.map (fun p ↦ (p.2, p.1))).map Prod.fst =
            List.range partySizes.length := by
          apply List.ext_getElem (by simp); intro j hj hj'; simp
        simpa [List.map_map, Function.comp_def, h3] using h2
      exact h1.nodup_iff.mpr List.nodup_range
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp he'
    have hEq_ab : a = b := by
      have : (hf.toList.map (fun e ↦ e.1))[a]'(by simp [ha]) =
          (hf.toList.map (fun e ↦ e.1))[b]'(by simp [hb]) := by
        simp [(Prod.mk.inj hei).1, he'i]
      exact (List.Nodup.getElem_inj_iff hnd_idx).mp this
    subst hEq_ab; rfl
  let entryOf (p : Finset C) : DHondtEntry :=
    (hf.toList.find? (fun e ↦ decide (e.1 = partyList.idxOf p))).getD (0, 0, 0)
  have hentryOf : ∀ p ∈ partySet E,
      entryOf p ∈ hf.toList ∧
      (entryOf p).1 = partyList.idxOf p ∧
      (entryOf p).2.1 = partySupport E p := by
    intro p hp
    have hpL : p ∈ partyList := (hmem p).mpr hp
    have hidx_lt : partyList.idxOf p < partyList.length := List.idxOf_lt_length_iff.mpr hpL
    obtain ⟨e, ⟨he, hei⟩, huniq⟩ := hidx_uniq (partyList.idxOf p) hidx_lt
    have hfind : hf.toList.find? (fun e' ↦ decide (e'.1 = partyList.idxOf p)) = some e := by
      cases h : hf.toList.find? (fun e' ↦ decide (e'.1 = partyList.idxOf p)) with
      | none =>
        exfalso; have := List.find?_eq_none.mp h e he; simp [hei] at this
      | some e' =>
        have hm := List.mem_of_find?_eq_some h
        have hs : e'.1 = partyList.idxOf p := of_decide_eq_true (by simpa using List.find?_some h)
        rw [huniq e' ⟨hm, hs⟩]
    have heq_e : entryOf p = e := by simp [entryOf, hfind]
    rw [heq_e]
    have hpair : (e.1, e.2.1) ∈ partySizes.zipIdx.map (fun q ↦ (q.2, q.1)) :=
      hperm_id.subset (List.mem_map.mpr ⟨e, he, rfl⟩)
    rcases List.mem_map.mp hpair with ⟨⟨s', i'⟩, hmem', hEq'⟩
    have hi'_eq : i' = partyList.idxOf p := (Prod.mk.inj hEq').1.trans hei
    have hs'_eq : e.2.1 = s' := (Prod.mk.inj hEq').2.symm
    obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hmem'
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget_j
    have hj_eq : j = partyList.idxOf p := hget_j.2.trans hi'_eq
    have hs_eq : s' = partySupport E p := by
      rw [← hget_j.1]; simp [partySizes, hj_eq, List.getElem_idxOf]
    exact ⟨he, hei, hs'_eq.trans hs_eq⟩
  have hmem_of_hf : ∀ e ∈ hf.toList, ∃ p ∈ partySet E, entryOf p = e := by
    intro e heL
    have hpair := hperm_id.subset (List.mem_map.mpr ⟨e, heL, rfl⟩)
    rcases List.mem_map.mp hpair with ⟨⟨_, i'⟩, hmem', hEq'⟩
    have hi'_lt : i' < partyList.length := by
      obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hmem'
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hgj
      rw [List.length_zipIdx] at hj
      have : i' = j := hgj.2.symm
      simpa [partySizes, this] using hj
    let p := partyList[i']
    have hp : p ∈ partySet E := (hmem p).mp (List.getElem_mem hi'_lt)
    refine ⟨p, hp, ?_⟩
    have he1 : e.1 = partyList.idxOf p := by
      rw [(Prod.mk.inj hEq').1.symm, List.Nodup.idxOf_getElem hnd i' hi'_lt]
    obtain ⟨_, _, huniq⟩ := hidx_uniq (partyList.idxOf p)
      (List.idxOf_lt_length_iff.mpr ((hmem p).mpr hp))
    exact (huniq (entryOf p) ⟨(hentryOf p hp).1, (hentryOf p hp).2.1⟩).trans
      (huniq e ⟨heL, he1⟩).symm
  have hsum_w : ∑ p ∈ partySet E, (entryOf p).2.2 = E.size := by
    have hbij : (hf.toList.map (fun e ↦ e.2.2)).sum = ∑ p ∈ partySet E, (entryOf p).2.2 := by
      have hnd_hf : hf.toList.Nodup := by
        have h1 : (hf.toList.map (fun e ↦ e.1)).Nodup := by
          have h2 := hperm_id.map Prod.fst
          have h3 : (partySizes.zipIdx.map (fun p ↦ (p.2, p.1))).map Prod.fst =
              List.range partySizes.length := by
            apply List.ext_getElem (by simp); intro j hj hj'; simp
          exact (by simpa [List.map_map, Function.comp_def, h3] using h2 :
            (hf.toList.map (fun e ↦ e.1)).Perm (List.range partySizes.length)).nodup_iff.mpr
            List.nodup_range
        exact List.Nodup.of_map _ h1
      rw [← List.sum_toFinset _ hnd_hf]
      symm
      refine Finset.sum_bij (fun p _ ↦ entryOf p)
        (fun p hp ↦ List.mem_toFinset.mpr (hentryOf p hp).1) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)
      · have h1 := (hentryOf p₁ hp₁).2.1
        have h2 := (hentryOf p₂ hp₂).2.1
        rw [hEq] at h1
        have hidx_eq : partyList.idxOf p₁ = partyList.idxOf p₂ := h1.symm.trans h2
        have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem p₁).mpr hp₁))
        have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem p₂).mpr hp₂))
        rw [← hg1, ← hg2]; simp [hidx_eq]
      · obtain ⟨p, hp, rfl⟩ := hmem_of_hf e (List.mem_toFinset.mp he)
        exact ⟨p, hp, rfl⟩
    rw [← hbij, hsum]
  have hroot_ge : ∀ e ∈ hf.toList, dhondtScore E.size e ≤ hf.rootScore E.size := by
    cases hhf : hf with
    | empty => intro _ h; simp [BraunHeap.toList] at h
    | node e₀ l r =>
      rw [hhf] at hmh
      rcases hmh with ⟨hml, hmr, _, _⟩
      intro e he
      simp only [BraunHeap.toList, List.mem_cons, List.mem_append, BraunHeap.rootScore] at he ⊢
      rcases he with rfl | hel | her
      · exact le_rfl
      · exact (dhondtLE_iff _ _ _).mp (hml e hel)
      · exact (dhondtLE_iff _ _ _).mp (hmr e her)
  have hroot_att : hf.rootScore E.size = 0 ∨
      ∃ p ∈ partySet E,
        dhondtScore E.size (0, partySupport E p, (entryOf p).2.2) = hf.rootScore E.size := by
    cases hhf : hf with
    | empty => exact Or.inl rfl
    | node e₀ l r =>
      obtain ⟨p, hp, hpe⟩ := hmem_of_hf e₀ (by rw [hhf]; exact List.mem_cons_self)
      refine Or.inr ⟨p, hp, ?_⟩
      have hsup_p := (hentryOf p hp).2.2
      rw [hpe] at hsup_p
      simp only [dhondtScore, dhondtNum, hsup_p, hpe, BraunHeap.rootScore]
  have hopt_w : ∀ p ∈ partySet E, 0 < (entryOf p).2.2 → ∀ q ∈ partySet E,
      dhondtScore E.size (0, partySupport E q, (entryOf q).2.2) ≤
        (partySupport E p : ℚ) / ((entryOf p).2.2 : ℚ) := by
    intro p hp hpos q hq
    have h1 := hopt (entryOf p) (hentryOf p hp).1 hpos (entryOf q) (hentryOf q hq).1
    rw [(hentryOf p hp).2.2] at h1
    simpa [dhondtScore, dhondtNum, (hentryOf q hq).2.2] using h1
  have hge_w : ∀ p ∈ partySet E,
      dhondtScore E.size (0, partySupport E p, (entryOf p).2.2) ≤ hf.rootScore E.size :=
    fun p hp ↦ by
      have h1 := hroot_ge (entryOf p) (hentryOf p hp).1
      simpa [dhondtScore, dhondtNum, (hentryOf p hp).2.2] using h1
  have hEq := partyList_dhondt_optimality_of_inv hPL (fun p ↦ (entryOf p).2.2) hsum_w hopt_w
    (hf.rootScore E.size) hge_w hroot_att
  rw [hEq]; dsimp only [dhondtHeapCompute]
  push_cast; rfl

end Papers.arxiv_2510_19620
