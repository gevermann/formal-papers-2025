module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cheval, Florian Horn, Soumyajit
   Paul, Mahsa Shirmohammadi, "On the Complexity of the Optimal Correlated Equilibria in
   Extensive-Form Games", arXiv:2507.11509, https://arxiv.org/abs/2507.11509. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11509.EquilibriumProps
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-!
# Support Compression, Generic Best-Deviation DP, and Real–Rational LP Equivalence

This module formalizes the shared technical machinery behind the `NP` upper bounds for all five
correlated equilibrium notions (`sec_efce_upper_bound.tex`, `app_upper_bound.tex`):

1. **Carathéodory support compression**: `thm_cara` (`thm:cara`), `prop_cara` (`prop:Cara`), and
   `prop_Zvar_best_payoff` (`prop:Zvar-best payoff`).
2. **History-tuple indicators and perfect-recall structural lemmas**: `EFG.HistoryTuple`,
   `EFG.indHistoryTuple`, `EFG.infoSetHistory`, `EFG.playerHistory_nodup_infoSets`, and the five
   deviation history-tuple maps.
3. **Generic best-deviation dynamic programming**: `prop_generic_best_deviation`
   (`prop:generic best deviation`) and the leaf-payoff matching lemmas
   `prop_EFCE_best_deviation_payoff_last`, `prop_EFCCE_best_deviation_payoff_last`,
   `prop_NFCCE_best_deviation_payoff_last`.
4. **Real–rational LP equivalence via Farkas' lemma**:
   `exists_rat_mulVec_le_iff_exists_real_mulVec_le`.
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset BigOperators

/-! ### 1. Carathéodory Support Compression (`thm:cara`, `prop:Cara`) -/

/-- **Carathéodory's theorem** (`thm:cara`): every point in the convex hull of a finite set
`A ⊆ ℝ^d` lies in the convex hull of a subset `A_v ⊆ A` of cardinality at most `d + 1`. -/
theorem thm_cara {d : ℕ} (A : Finset (Fin d → ℝ)) {v : Fin d → ℝ}
    (hv : v ∈ convexHull ℝ (A : Set (Fin d → ℝ))) :
    ∃ A_v ⊆ A, A_v.card ≤ d + 1 ∧ v ∈ convexHull ℝ (A_v : Set (Fin d → ℝ)) := by
  classical
  obtain ⟨ι, hfin, z, w, hz_sub, haff, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv
  let : Fintype ι := hfin
  let A_v : Finset (Fin d → ℝ) := univ.image z
  have hsub : A_v ⊆ A := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact Finset.mem_coe.mp (hz_sub (Set.mem_range_self i))
  have hcard : A_v.card ≤ d + 1 := by
    have h1 : A_v.card ≤ Fintype.card ι := card_image_le
    have h2 : Fintype.card ι ≤ Module.finrank ℝ (Fin d → ℝ) + 1 :=
      haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [Module.finrank_fin_fun] at h2
    exact h1.trans h2
  have hmem : v ∈ convexHull ℝ (A_v : Set (Fin d → ℝ)) := by
    rw [← hcomb]
    exact convex_convexHull ℝ (A_v : Set (Fin d → ℝ)) |>.sum_mem
      (fun i _ => le_of_lt (hw_pos i)) hw_sum
      (fun i _ => subset_convexHull ℝ (A_v : Set (Fin d → ℝ))
        (mem_coe.mpr (mem_image_of_mem z (mem_univ i))))
  exact ⟨A_v, hsub, hcard, hmem⟩

/-- A tuple of player histories `h = (h_1, …, h_n)`, one history per player. -/
abbrev EFG.HistoryTuple (G : EFG) := Fin G.numPlayers → List (ℕ × ℕ)

/-- Whether pure strategy profile `σ` is consistent with every player's history in `h`. -/
@[expose] def EFG.matchesHistoryTuple (G : EFG) (σ : G.PureProfile)
    (h : G.HistoryTuple) : Prop :=
  ∀ i : Fin G.numPlayers, G.matchesHistory (σ i) (h i)

/-- Indicator `1_σ[h] ∈ {0, 1}` for whether pure profile `σ` matches history tuple `h`. -/
noncomputable def EFG.indHistoryTuple (G : EFG) (σ : G.PureProfile)
    (h : G.HistoryTuple) : ℝ := by
  classical exact if G.matchesHistoryTuple σ h then 1 else 0

theorem EFG.indHistoryTuple_eq_ite (G : EFG) (σ : G.PureProfile) (h : G.HistoryTuple)
    [Decidable (G.matchesHistoryTuple σ h)] :
    G.indHistoryTuple σ h = if G.matchesHistoryTuple σ h then 1 else 0 := by
  unfold EFG.indHistoryTuple
  split_ifs <;> simp_all

theorem EFG.indHistoryTuple_of_matches {G : EFG} {σ : G.PureProfile} {h : G.HistoryTuple}
    (hm : G.matchesHistoryTuple σ h) : G.indHistoryTuple σ h = 1 := by
  classical rw [G.indHistoryTuple_eq_ite]; simp [hm]

theorem EFG.indHistoryTuple_of_not_matches {G : EFG} {σ : G.PureProfile} {h : G.HistoryTuple}
    (hm : ¬ G.matchesHistoryTuple σ h) : G.indHistoryTuple σ h = 0 := by
  classical rw [G.indHistoryTuple_eq_ite]; simp [hm]

/-- **Support compression for relevant histories** (`prop:Cara`): for any correlated plan `μ`
and any finite set of history tuples `H`, there exists a correlated plan `μ'` whose support
`S` has cardinality at most `|H| + 1` and which induces the exact same probability of matching
every `h ∈ H`. -/
theorem prop_cara (G : EFG) {μ : G.PureProfile → ℝ} (hμ : IsMixedStrategy μ)
    (H : Finset G.HistoryTuple) :
    ∃ (S : Finset G.PureProfile) (μ' : G.PureProfile → ℝ),
      IsMixedStrategy μ' ∧
      (∀ σ, μ' σ ≠ 0 ↔ σ ∈ S) ∧
      S.card ≤ H.card + 1 ∧
      ∀ h ∈ H, ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h =
        ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h := by
  classical
  let κ : G.PureProfile → (H → ℝ) := fun σ h => G.indHistoryTuple σ h.1
  let A : Set (H → ℝ) := Set.range κ
  let v : H → ℝ := fun h => ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h.1
  have hv_mem : v ∈ convexHull ℝ A := by
    have hsum : ∑ σ : G.PureProfile, μ σ • κ σ = v := by
      ext h
      simp [v, κ, Finset.sum_apply, smul_eq_mul]
    rw [← hsum]
    exact (convex_convexHull ℝ A).sum_mem (fun σ _ => hμ.nonneg σ) hμ.sum_eq_one
      (fun σ _ => subset_convexHull ℝ A ⟨σ, rfl⟩)
  obtain ⟨ι, hfin, z, w, hz_sub, haff, hw_pos, hw_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv_mem
  let : Fintype ι := hfin
  have hchoose : ∀ i : ι, ∃ σ : G.PureProfile, κ σ = z i := fun i => hz_sub (Set.mem_range_self i)
  choose σOf hσOf using hchoose
  have hσ_inj : Function.Injective σOf := by
    intro i j hij
    have hz_eq : z i = z j := by rw [← hσOf i, ← hσOf j, hij]
    exact haff.injective hz_eq
  let S : Finset G.PureProfile := univ.image σOf
  let μ' : G.PureProfile → ℝ := fun σ => ∑ i : ι, if σOf i = σ then w i else 0
  have hμ'_eq : ∀ i : ι, μ' (σOf i) = w i := by
    intro i
    simp only [μ']
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hσ_inj.ne hji]
    · intro hi; exact absurd (mem_univ i) hi
  have hμ'_zero : ∀ σ, σ ∉ S → μ' σ = 0 := by
    intro σ hσ
    simp only [μ']
    apply Finset.sum_eq_zero
    intro i _
    have hne : σOf i ≠ σ := fun heq => hσ (mem_image.mpr ⟨i, mem_univ i, heq⟩)
    simp [hne]
  have hμ'_mixed : IsMixedStrategy μ' := by
    refine isMixedStrategy_iff.mpr ⟨fun σ => ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> linarith [hw_pos i]
    · calc ∑ σ : G.PureProfile, μ' σ
          = ∑ σ ∈ S, μ' σ := by
            symm
            exact Finset.sum_subset (subset_univ S) fun σ _ hσ => hμ'_zero σ hσ
        _ = ∑ i : ι, μ' (σOf i) := Finset.sum_image (fun i _ j _ hij => hσ_inj hij)
        _ = ∑ i : ι, w i := Finset.sum_congr rfl fun i _ => hμ'_eq i
        _ = 1 := hw_sum
  have hsupp : ∀ σ, μ' σ ≠ 0 ↔ σ ∈ S := by
    intro σ
    constructor
    · intro hne
      by_contra hnot
      exact hne (hμ'_zero σ hnot)
    · intro hmem
      obtain ⟨i, _, rfl⟩ := mem_image.mp hmem
      rw [hμ'_eq i]
      exact (hw_pos i).ne'
  have hcard : S.card ≤ H.card + 1 := by
    have h1 : S.card ≤ Fintype.card ι := card_image_le
    have h2 : Fintype.card ι ≤ Module.finrank ℝ (H → ℝ) + 1 :=
      haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [Module.finrank_pi, Fintype.card_coe] at h2
    exact h1.trans h2
  refine ⟨S, μ', hμ'_mixed, hsupp, hcard, fun h hh => ?_⟩
  have hpt := congr_fun hcomb ⟨h, hh⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v] at hpt
  rw [← hpt]
  calc ∑ i : ι, w i * z i ⟨h, hh⟩
      = ∑ i : ι, μ' (σOf i) * G.indHistoryTuple (σOf i) h := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hμ'_eq i, ← hσOf i]
    _ = ∑ σ ∈ S, μ' σ * G.indHistoryTuple σ h := by
        symm
        exact Finset.sum_image (fun i _ j _ hij => hσ_inj hij)
    _ = ∑ σ : G.PureProfile, μ' σ * G.indHistoryTuple σ h :=
        Finset.sum_subset (subset_univ S) fun σ _ hσ => by rw [hμ'_zero σ hσ, zero_mul]

/-- **Equivalence of restricted-support history variables** (`prop:Zvar-best payoff`): when `μ`
is supported on `S`, restricting the sum defining `Z_h` to `σ ∈ S` equals the full sum over
all pure profiles `Σ`. -/
theorem prop_Zvar_best_payoff (G : EFG) {S : Finset G.PureProfile} {μ : G.PureProfile → ℝ}
    (hsupp : ∀ σ, σ ∉ S → μ σ = 0) (H : Finset G.HistoryTuple) (Z : G.HistoryTuple → ℝ) :
    (∀ h ∈ H, Z h = ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h) ↔
      (∀ h ∈ H, Z h = ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h) := by
  have hsum : ∀ h : G.HistoryTuple,
      ∑ σ ∈ S, μ σ * G.indHistoryTuple σ h =
        ∑ σ : G.PureProfile, μ σ * G.indHistoryTuple σ h := fun h =>
    Finset.sum_subset (subset_univ S) fun σ _ hσ => by rw [hsupp σ hσ, zero_mul]
  constructor <;> intro hz h hh <;> [rw [hz h hh, hsum h]; rw [hz h hh, ← hsum h]]

/-! ### 2. Perfect-Recall History Structure and History-Tuple Maps -/

/-- Canonical player-`i` history of an information set `I ∈ I_i`, obtained from its first
decision node (independent of representative by perfect recall). -/
@[expose] def EFG.infoSetHistory (G : EFG) {i : Fin G.numPlayers} (I : G.InfoSet i) :
    List (ℕ × ℕ) :=
  match (List.range G.nodes.length).find? (fun u => G.isDecisionOf u i.1 I.1) with
  | some u => G.playerHistory i.1 u
  | none => []

theorem EFG.exists_node_in_infoSet {G : EFG} {i : Fin G.numPlayers} (I : G.InfoSet i) :
    ∃ u : Fin G.nodes.length, G.isDecisionOf u.1 i.1 I.1 = true := by
  obtain ⟨u, edges, hu⟩ := (G.mem_infoSetsList_iff i.1 I.1).mp I.2
  have hu' : G.nodes[u.1] = .decision i.1 I.1 edges := hu
  exact ⟨u, by simp [EFG.isDecisionOf_eq, hu']⟩

theorem EFG.infoSetHistory_eq_of_isDecisionOf {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    {I : G.InfoSet i} {v : Fin G.nodes.length} (hv : G.isDecisionOf v.1 i.1 I.1 = true) :
    G.infoSetHistory I = G.playerHistory i.1 v.1 := by
  unfold EFG.infoSetHistory
  cases hf : (List.range G.nodes.length).find? (fun u => G.isDecisionOf u i.1 I.1) with
  | none =>
    exfalso
    have h := List.find?_eq_none.mp hf v.1 (List.mem_range.mpr v.2)
    exact h hv
  | some u =>
    have hu_mem : u ∈ List.range G.nodes.length := List.mem_of_find?_eq_some hf
    have hu_lt : u < G.nodes.length := List.mem_range.mp hu_mem
    have hu_dec : G.isDecisionOf u i.1 I.1 = true :=
      List.find?_some (p := fun u => G.isDecisionOf u i.1 I.1) hf
    simp only [EFG.isDecisionOf_eq, List.getElem?_eq_getElem hu_lt] at hu_dec
    simp only [EFG.isDecisionOf_eq, List.getElem?_eq_getElem v.2] at hv
    cases hnu : G.nodes[u] with
    | leaf _ => simp [hnu] at hu_dec
    | chance _ => simp [hnu] at hu_dec
    | decision p₁ I₁ e₁ =>
      rw [hnu] at hu_dec
      simp only [decide_eq_true_eq] at hu_dec
      cases hnv : G.nodes[v.1] with
      | leaf _ => simp [hnv] at hv
      | chance _ => simp [hnv] at hv
      | decision p₂ I₂ e₂ =>
        rw [hnv] at hv
        simp only [decide_eq_true_eq] at hv
        rcases hu_dec with ⟨rfl, rfl⟩
        rcases hv with ⟨hp, hI⟩
        subst hp; subst hI
        exact hG.2.2.2 ⟨u, hu_lt⟩ v i.1 I.1 e₁ e₂ hnu hnv

theorem EFG.playerHistory_append_of_rootPath_prefix {G : EFG} {p u v : ℕ}
    (hpre : G.rootPath u <+: G.rootPath v) :
    G.playerHistory p u <+: G.playerHistory p v := by
  obtain ⟨t, ht⟩ := hpre
  simp only [EFG.playerHistory_eq]
  rw [← ht, List.filterMap_append]
  exact List.prefix_append _ _

theorem EFG.playerHistory_child {G : EFG} (hT : G.TreeValid) {u : Fin G.nodes.length}
    {a : ℕ} (ha : a < G.nodes[u].children.length) (p : ℕ) :
    G.playerHistory p (G.nodes[u].children[a]) =
      G.playerHistory p u.1 ++
        match G.nodes[u] with
        | .decision q I _ => if q = p then [(I, a)] else []
        | _ => [] := by
  set c := G.nodes[u].children[a]
  have hpar : G.parent? c = some (u.1, a) := G.parent?_eq_of_child hT ha
  have hrp : G.rootPath c = G.rootPath u.1 ++ [(u.1, a)] := G.rootPath_eq_of_parent hpar
  simp only [EFG.playerHistory_eq]
  rw [hrp, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  simp only [List.getElem?_eq_getElem u.2]
  cases hnu : G.nodes[u.1] with
  | leaf _ => simp
  | chance _ => simp
  | decision q I edges =>
    dsimp only
    split_ifs <;> simp

theorem EFG.rootPath_eq_of_mem {G : EFG} {u v a : ℕ}
    (hmem : (u, a) ∈ G.rootPath v) :
    ∃ r, G.rootPath v = G.rootPath u ++ (u, a) :: r := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    cases hpar : G.parent? v with
    | none =>
      rw [G.rootPath_eq_nil_of_parent_none hpar] at hmem
      cases hmem
    | some p =>
      rcases p with ⟨w, b⟩
      have hwu : w < v := G.parent?_lt hpar
      rw [G.rootPath_eq_of_parent hpar] at hmem ⊢
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | hpair
      · obtain ⟨r, hr⟩ := ih w hwu hmem
        exact ⟨r ++ [(w, b)], by rw [hr]; simp [List.append_assoc]⟩
      · cases hpair
        exact ⟨[], by simp⟩

/-- In a valid (perfect-recall) game, no information set `I` of player `i` appears twice in
`G.playerHistory i.1 v`. -/
theorem EFG.playerHistory_nodup_infoSets {G : EFG} (hG : G.Valid) (i : Fin G.numPlayers) (v : ℕ) :
    ((G.playerHistory i.1 v).map Prod.fst).Nodup := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    cases hpar : G.parent? v with
    | none =>
      simp [EFG.playerHistory_eq, G.rootPath_eq_nil_of_parent_none hpar]
    | some p =>
      rcases p with ⟨u, a⟩
      have huv : u < v := G.parent?_lt hpar
      obtain ⟨ns, hns, _, _⟩ := G.parent?_edge hpar
      have hult : u < G.nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hns; cases hns
      have hrp : G.rootPath v = G.rootPath u ++ [(u, a)] := G.rootPath_eq_of_parent hpar
      have hph : G.playerHistory i.1 v = G.playerHistory i.1 u ++
          match G.nodes[u] with
          | .decision q I _ => if q = i.1 then [(I, a)] else []
          | _ => [] := by
        simp only [EFG.playerHistory_eq]
        rw [hrp, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        dsimp only
        rw [List.getElem?_eq_getElem hult]
        cases G.nodes[u] <;> simp
        split_ifs <;> rfl
      rw [hph]
      have ih_u := ih u huv
      cases hnu : G.nodes[u] with
      | leaf _ => simpa using ih_u
      | chance _ => simpa using ih_u
      | decision q I edges =>
        dsimp only
        split_ifs with hq
        · subst hq
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨ih_u, List.nodup_singleton I, ?_⟩
          intro J hJ J' hJ' hJeq
          subst hJeq
          simp only [List.mem_singleton] at hJ'
          subst hJ'
          rw [List.mem_map] at hJ
          obtain ⟨⟨I', b⟩, hmem, rfl⟩ := hJ
          simp only [EFG.playerHistory_eq] at hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨⟨w, c⟩, hw_rp, hw_eq⟩ := hmem
          dsimp only at hw_eq
          have hwlt : w < G.nodes.length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hw_eq
            cases hw_eq
          rw [List.getElem?_eq_getElem hwlt] at hw_eq
          cases hnw : G.nodes[w] with
          | leaf _ => simp [hnw] at hw_eq
          | chance _ => simp [hnw] at hw_eq
          | decision q' J' edges' =>
            rw [hnw] at hw_eq
            dsimp only at hw_eq
            split_ifs at hw_eq with hq'
            simp only [Option.some.injEq, Prod.mk.injEq] at hw_eq
            rcases hw_eq with ⟨rfl, rfl⟩
            subst hq'
            obtain ⟨r, hr⟩ := G.rootPath_eq_of_mem hw_rp
            have hlen_lt : (G.playerHistory i.1 w).length < (G.playerHistory i.1 u).length := by
              simp only [EFG.playerHistory_eq]
              rw [hr, List.filterMap_append, List.filterMap_cons]
              dsimp only
              rw [List.getElem?_eq_getElem hwlt, hnw]
              simp
            have hpr := hG.2.2.2 ⟨w, hwlt⟩ ⟨u, hult⟩ i.1 J' edges' edges hnw hnu
            rw [hpr] at hlen_lt
            exact lt_irrefl _ hlen_lt
        · simpa using ih_u

/-- Honest history tuple `h(v) = (h_1(v), …, h_n(v))` of node `v`. -/
@[expose] def EFG.honestHistTuple (G : EFG) (v : ℕ) : G.HistoryTuple :=
  fun i => G.playerHistory i.1 v

/-- EFCE deviation history tuple `h(v)[i ↦ h_i(I)·(I,a)]`. -/
@[expose] def EFG.efceDevHistTuple (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a : G.Actions i I) (v : ℕ) : G.HistoryTuple :=
  fun j => if j = i then G.infoSetHistory I ++ [(I.1, a.1)] else G.playerHistory j.1 v

/-- EFCCE deviation history tuple `h(v)[i ↦ h_i(I)]`. -/
@[expose] def EFG.efcceDevHistTuple (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (v : ℕ) : G.HistoryTuple :=
  fun j => if j = i then G.infoSetHistory I else G.playerHistory j.1 v

/-- NFCCE deviation history tuple `h(v)[i ↦ ε]`. -/
@[expose] def EFG.nfcceDevHistTuple (G : EFG) (i : Fin G.numPlayers) (v : ℕ) :
    G.HistoryTuple :=
  fun j => if j = i then [] else G.playerHistory j.1 v

/-- AFCE deviation history tuple `h(v)[i ↦ replace I by (I,a) in h_i(v)]`. -/
@[expose] def EFG.afceDevHistTuple (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a : G.Actions i I) (v : ℕ) : G.HistoryTuple :=
  fun j =>
    if j = i then (G.playerHistory i.1 v).map fun p => if p.1 = I.1 then (I.1, a.1) else p
    else G.playerHistory j.1 v

/-- AFCCE deviation history tuple `h(v)[i ↦ remove I from h_i(v)]`. -/
@[expose] def EFG.afcceDevHistTuple (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (v : ℕ) : G.HistoryTuple :=
  fun j =>
    if j = i then (G.playerHistory i.1 v).filter fun p => decide (p.1 ≠ I.1)
    else G.playerHistory j.1 v

theorem EFG.indHistoryTuple_honestHistTuple (G : EFG) (σ : G.PureProfile) (v : ℕ) :
    G.indHistoryTuple σ (G.honestHistTuple v) = G.indNode σ v := by
  classical
  rw [G.indHistoryTuple_eq_ite, G.indNode_eq_ite]
  rfl

private theorem mem_playerHistory_exists_decision {G : EFG} {p v J a : ℕ}
    (hmem : (J, a) ∈ G.playerHistory p v) :
    ∃ (u : Fin G.nodes.length) (edges : List ℕ),
      (u.1, a) ∈ G.rootPath v ∧ G.nodes[u.1]? = some (.decision p J edges) := by
  simp only [EFG.playerHistory_eq] at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨⟨u, b⟩, hurp, hueq⟩ := hmem
  cases hnu : G.nodes[u]? with
  | none => simp [hnu] at hueq
  | some ns =>
    cases ns with
    | leaf _ => simp [hnu] at hueq
    | chance _ => simp [hnu] at hueq
    | decision q J' edges =>
      simp only [hnu] at hueq
      split_ifs at hueq with hq
      simp only [Option.some.injEq, Prod.mk.injEq] at hueq
      rcases hueq with ⟨rfl, rfl⟩; subst hq
      have hu_lt : u < G.nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hnu; cases hnu
      exact ⟨⟨u, hu_lt⟩, edges, hurp, hnu⟩

theorem EFG.descendantOfInfoSet_iff_mem_playerHistory {G : EFG}
    {i : Fin G.numPlayers} {I : G.InfoSet i} {v : Fin G.nodes.length}
    (hleaf : G.isLeaf v.1 = true) :
    G.descendantOfInfoSet i.1 I.1 v.1 = true ↔
      ∃ a : ℕ, (I.1, a) ∈ G.playerHistory i.1 v.1 := by
  constructor
  · intro hdesc
    simp only [EFG.descendantOfInfoSet_eq, EFG.rootNodes_eq] at hdesc
    rw [List.any_eq_true] at hdesc
    obtain ⟨u, hu_mem, hudec⟩ := hdesc
    rw [List.mem_append, List.mem_singleton] at hu_mem
    have huv_ne : u ≠ v.1 := by
      intro heq; subst heq
      simp only [EFG.isDecisionOf_eq, EFG.isLeaf_eq, List.getElem?_eq_getElem v.2] at hudec hleaf
      cases hnv : G.nodes[v.1] <;> simp [hnv] at hudec hleaf
    have hu_map : u ∈ (G.rootPath v.1).map Prod.fst := hu_mem.resolve_right huv_ne
    obtain ⟨⟨u', a⟩, hpair, rfl⟩ := List.mem_map.mp hu_map
    refine ⟨a, ?_⟩
    simp only [EFG.playerHistory_eq]
    rw [List.mem_filterMap]
    refine ⟨(u', a), hpair, ?_⟩
    simp only [EFG.isDecisionOf_eq] at hudec
    cases hnu : G.nodes[u']? with
    | none => simp [hnu] at hudec
    | some ns =>
      cases ns with
      | leaf _ => simp [hnu] at hudec
      | chance _ => simp [hnu] at hudec
      | decision q J edges =>
        simp only [hnu, decide_eq_true_eq] at hudec
        rcases hudec with ⟨rfl, rfl⟩
        simp
  · intro ⟨a, hmem⟩
    obtain ⟨u, edges, hurp, hnu⟩ := mem_playerHistory_exists_decision hmem
    simp only [EFG.descendantOfInfoSet_eq, EFG.rootNodes_eq]
    rw [List.any_eq_true]
    refine ⟨u.1, List.mem_append_left _ (List.mem_map.mpr ⟨(u.1, a), hurp, rfl⟩), ?_⟩
    rw [EFG.isDecisionOf_eq, hnu]; simp

theorem EFG.mem_infoSetsList_of_mem_playerHistory {G : EFG} {i : Fin G.numPlayers}
    {v J a : ℕ} (hmem : (J, a) ∈ G.playerHistory i.1 v) :
    J ∈ G.infoSetsList i.1 := by
  obtain ⟨u, edges, _, hnu⟩ := mem_playerHistory_exists_decision hmem
  rw [List.getElem?_eq_getElem u.2] at hnu
  exact (G.mem_infoSetsList_iff i.1 J).mpr ⟨u, edges, Option.some.inj hnu⟩

theorem EFG.action_lt_arity_of_mem_playerHistory {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    {v J a : ℕ} (hmem : (J, a) ∈ G.playerHistory i.1 v) :
    a < G.arity i.1 J := by
  obtain ⟨u, edges, hurp, hnu⟩ := mem_playerHistory_exists_decision hmem
  rw [List.getElem?_eq_getElem u.2] at hnu
  have hgetu : G.nodes[u.1] = .decision i.1 J edges := Option.some.inj hnu
  have har : G.arity i.1 J = edges.length := G.arity_eq_of_decision hG (v := u) hgetu
  rw [har]
  have hlt_a : a < G.nodes[u.1].children.length := by
    have : ∃ c, G.parent? c = some (u.1, a) := by
      clear har hgetu hnu hmem
      induction v using Nat.strongRecOn with
      | ind v ih =>
        cases hpar : G.parent? v with
        | none => rw [G.rootPath_eq_nil_of_parent_none hpar] at hurp; cases hurp
        | some p =>
          rcases p with ⟨w, d⟩
          have hwv : w < v := G.parent?_lt hpar
          rw [G.rootPath_eq_of_parent hpar, List.mem_append, List.mem_singleton] at hurp
          rcases hurp with hurp | heq
          · exact ih w hwv hurp
          · cases heq; exact ⟨v, hpar⟩
    obtain ⟨c, hc⟩ := this
    obtain ⟨ns, hns_eq, hlt, _⟩ := G.parent?_edge hc
    rw [List.getElem?_eq_getElem u.2] at hns_eq
    have : ns = G.nodes[u.1] := (Option.some.inj hns_eq).symm
    rwa [← this]
  simpa [hgetu, NodeSpec.children_decision] using hlt_a

theorem EFG.infoSetHistory_prefix_of_mem_playerHistory {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I : G.InfoSet i} {v a : ℕ}
    (hmem : (I.1, a) ∈ G.playerHistory i.1 v) :
    G.infoSetHistory I ++ [(I.1, a)] <+: G.playerHistory i.1 v := by
  obtain ⟨u, edges, hurp, hnu⟩ := mem_playerHistory_exists_decision hmem
  have hdec : G.isDecisionOf u.1 i.1 I.1 = true := by rw [EFG.isDecisionOf_eq, hnu]; simp
  have hhist : G.infoSetHistory I = G.playerHistory i.1 u.1 :=
    G.infoSetHistory_eq_of_isDecisionOf hG (v := u) hdec
  obtain ⟨r, hr⟩ := G.rootPath_eq_of_mem hurp
  rw [hhist]
  simp only [EFG.playerHistory_eq]
  rw [hr, List.filterMap_append, List.filterMap_cons]
  simp only [hnu, ↓reduceIte]
  exact ⟨_, by rw [List.append_assoc]; rfl⟩

theorem EFG.infoSetLe_iff_eq_or_mem_infoSetHistory {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I J : G.InfoSet i} :
    G.infoSetLe i I J ↔ I = J ∨ ∃ a : ℕ, (I.1, a) ∈ G.infoSetHistory J := by
  constructor
  · intro hle
    by_cases hIJ : I = J
    · exact Or.inl hIJ
    · right
      obtain ⟨w, hw⟩ := G.exists_node_in_infoSet J
      obtain ⟨z, hz_mem, hz_dec⟩ := G.exists_infoSet_ancestor_of_infoSetLe hG hle hw
      rw [G.infoSetHistory_eq_of_isDecisionOf hG hw]
      simp only [EFG.rootNodes_eq] at hz_mem
      rw [List.mem_append, List.mem_singleton] at hz_mem
      have hzw : z ≠ w.1 := by
        intro heq; subst heq
        simp only [EFG.isDecisionOf_eq, List.getElem?_eq_getElem w.2] at hz_dec hw
        cases hnw : G.nodes[w.1] with
        | leaf _ => simp [hnw] at hw
        | chance _ => simp [hnw] at hw
        | decision p K edges =>
          simp only [hnw, decide_eq_true_eq] at hz_dec hw
          exact hIJ (Subtype.ext (by omega))
      have hz_map : z ∈ (G.rootPath w.1).map Prod.fst := hz_mem.resolve_right hzw
      obtain ⟨⟨z', a⟩, hpair, rfl⟩ := List.mem_map.mp hz_map
      refine ⟨a, ?_⟩
      simp only [EFG.playerHistory_eq]
      rw [List.mem_filterMap]
      refine ⟨(z', a), hpair, ?_⟩
      simp only [EFG.isDecisionOf_eq] at hz_dec
      cases hnz : G.nodes[z']? with
      | none => simp [hnz] at hz_dec
      | some ns =>
        cases ns with
        | leaf _ => simp [hnz] at hz_dec
        | chance _ => simp [hnz] at hz_dec
        | decision q K edges =>
          simp only [hnz, decide_eq_true_eq] at hz_dec
          rcases hz_dec with ⟨rfl, rfl⟩
          simp
  · rintro (rfl | ⟨a, hmem⟩)
    · exact G.infoSetLe_refl I
    · obtain ⟨w, hw⟩ := G.exists_node_in_infoSet J
      rw [G.infoSetHistory_eq_of_isDecisionOf hG hw] at hmem
      simp only [EFG.playerHistory_eq] at hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨⟨u, b⟩, hurp, hueq⟩ := hmem
      cases hnu : G.nodes[u]? with
      | none => simp [hnu] at hueq
      | some ns =>
        cases ns with
        | leaf _ => simp [hnu] at hueq
        | chance _ => simp [hnu] at hueq
        | decision q K edges =>
          simp only [hnu] at hueq
          split_ifs at hueq with hq
          simp only [Option.some.injEq, Prod.mk.injEq] at hueq
          rcases hueq with ⟨rfl, rfl⟩; subst hq
          have hu_lt : u < G.nodes.length := by
            by_contra hge
            rw [List.getElem?_eq_none (not_lt.mp hge)] at hnu; cases hnu
          refine ⟨⟨u, hu_lt⟩, w, by simp [EFG.isDecisionOf_eq, hnu], hw, ?_⟩
          simp only [EFG.isAncestor_eq, EFG.rootNodes_eq]
          exact decide_eq_true (List.mem_append_left _ (List.mem_map.mpr ⟨(u, b), hurp, rfl⟩))

theorem EFG.infoSetHistory_prefix_of_infoSetLe {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I J : G.InfoSet i} (hle : G.infoSetLe i I J) :
    G.infoSetHistory I <+: G.infoSetHistory J := by
  rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp hle with rfl | ⟨a, hmem⟩
  · exact List.prefix_refl _
  · obtain ⟨w, hw⟩ := G.exists_node_in_infoSet J
    rw [G.infoSetHistory_eq_of_isDecisionOf hG hw] at hmem ⊢
    exact (List.prefix_append _ _).trans (G.infoSetHistory_prefix_of_mem_playerHistory hG hmem)

theorem EFG.infoSetHistory_length_lt_of_infoSetLe_ne {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I J : G.InfoSet i} (hle : G.infoSetLe i I J) (hne : I ≠ J) :
    (G.infoSetHistory I).length < (G.infoSetHistory J).length := by
  rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp hle with rfl | ⟨a, hmem⟩
  · exact absurd rfl hne
  · obtain ⟨w, hw⟩ := G.exists_node_in_infoSet J
    rw [G.infoSetHistory_eq_of_isDecisionOf hG hw] at hmem ⊢
    obtain ⟨t, ht⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG hmem
    rw [← ht]; simp

theorem EFG.infoSetLe_disjoint_of_same_history {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {J₁ J₂ K : G.InfoSet i}
    (hh : G.infoSetHistory J₁ = G.infoSetHistory J₂) (hne : J₁ ≠ J₂)
    (h1 : G.infoSetLe i J₁ K) (h2 : G.infoSetLe i J₂ K) : False := by
  rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp h1 with rfl | ⟨a₁, hm₁⟩
  · have hlt := G.infoSetHistory_length_lt_of_infoSetLe_ne hG h2 hne.symm
    rw [hh] at hlt; omega
  · rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp h2 with rfl | ⟨a₂, hm₂⟩
    · have hlt := G.infoSetHistory_length_lt_of_infoSetLe_ne hG h1 hne
      rw [hh] at hlt; omega
    · obtain ⟨w, hw⟩ := G.exists_node_in_infoSet K
      rw [G.infoSetHistory_eq_of_isDecisionOf hG hw] at hm₁ hm₂
      obtain ⟨t₁, ht₁⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG hm₁
      obtain ⟨t₂, ht₂⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG hm₂
      rw [hh] at ht₁
      have heq : (J₁.1, a₁) :: t₁ = (J₂.1, a₂) :: t₂ := by
        have h := ht₁.trans ht₂.symm
        simp only [List.append_assoc, List.cons_append, List.nil_append] at h
        exact List.append_cancel_left h
      exact hne (Subtype.ext (Prod.mk.inj (List.cons.inj heq).1).1)

/-- Whether a partial strategy `β` of player `i` is consistent with every action in history `h`
whose information set lies in the domain of `β`. -/
@[expose] def EFG.matchesPartial (G : EFG) {i : Fin G.numPlayers}
    (β : G.PartialStrategy i) (h : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ h, ∀ (hJ : p.1 ∈ G.infoSetsList i.1), ∀ a, β ⟨p.1, hJ⟩ = some a → a.1 = p.2

/-- Precedence relation `I₀ ⪯ J` where `I₀ = none` represents the virtual root `I_root`. -/
@[expose] def EFG.optInfoSetLe (G : EFG) (i : Fin G.numPlayers)
    (I₀ : Option (G.InfoSet i)) (J : G.InfoSet i) : Prop :=
  match I₀ with
  | some I => G.infoSetLe i I J
  | none => True

/-- Partial strategies of player `i` whose domain is `{J ∈ I_i | I₀ ⪯ J}` (full pure strategies
when `I₀ = none`, subgame deviations `Σ_i^{I ⪯}` when `I₀ = some I`). -/
@[expose] def EFG.IsOptSubgameDev (G : EFG) {i : Fin G.numPlayers}
    (I₀ : Option (G.InfoSet i)) (β : G.PartialStrategy i) : Prop :=
  ∀ J : G.InfoSet i, (β J).isSome ↔ G.optInfoSetLe i I₀ J

theorem EFG.matchesHistory_override_iff_of_descendant {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I : G.InfoSet i} {β : G.PartialStrategy i}
    (hβ : G.IsSubgameDev I β) (σi : G.PureStrategy i) {v : Fin G.nodes.length}
    (hleaf : G.isLeaf v.1 = true) (hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true) :
    G.matchesHistory (G.overrideStrategy σi β) (G.playerHistory i.1 v.1) ↔
      G.matchesHistory σi (G.infoSetHistory I) ∧
        G.matchesPartial β (G.playerHistory i.1 v.1) := by
  obtain ⟨aI, haI⟩ := (G.descendantOfInfoSet_iff_mem_playerHistory hleaf).mp hdesc
  obtain ⟨t, ht0⟩ := G.infoSetHistory_prefix_of_mem_playerHistory hG haI
  have ht : G.infoSetHistory I ++ (I.1, aI) :: t = G.playerHistory i.1 v.1 := by
    simpa [List.append_assoc] using ht0
  obtain ⟨uI, huI⟩ := G.exists_node_in_infoSet I
  have hIhist := G.infoSetHistory_eq_of_isDecisionOf hG huI
  have hpre_none : ∀ p ∈ G.infoSetHistory I, ∀ (hJ : p.1 ∈ G.infoSetsList i.1),
      β ⟨p.1, hJ⟩ = none := by
    intro p hp hJ
    rw [hIhist] at hp
    have hnot := G.not_infoSetLe_of_mem_playerHistory hG huI (J := ⟨p.1, hJ⟩) hp
    cases hb : β ⟨p.1, hJ⟩ with
    | none => rfl
    | some a => exact False.elim (hnot ((hβ ⟨p.1, hJ⟩).mp (by simp [hb])))
  have hpost_some : ∀ p ∈ (I.1, aI) :: t, ∀ (hJ : p.1 ∈ G.infoSetsList i.1),
      (β ⟨p.1, hJ⟩).isSome := by
    rintro ⟨J, b⟩ hp hJ
    rw [hβ ⟨J, hJ⟩]
    rcases List.mem_cons.mp hp with heq | hpt
    · rcases Prod.mk.inj heq with ⟨hJI, _⟩
      have hsub : (⟨J, hJ⟩ : G.InfoSet i) = I := Subtype.ext hJI
      rw [hsub]; exact G.infoSetLe_refl I
    · have hp_mem : (J, b) ∈ G.playerHistory i.1 v.1 := by
        rw [← ht]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpt)
      have hlen_lt : (G.infoSetHistory I).length <
          (G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i)).length := by
        obtain ⟨t', ht'⟩ :=
          G.infoSetHistory_prefix_of_mem_playerHistory hG (I := ⟨J, hJ⟩) hp_mem
        have hnodup := G.playerHistory_nodup_infoSets hG i v.1
        by_contra hge
        push Not at hge
        have hpref_cmp : G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i) ++ [(J, b)] <+:
            G.infoSetHistory I ++ (I.1, aI) :: t := by
          rw [ht]; exact ⟨t', ht'⟩
        have hlen_le : (G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i) ++ [(J, b)]).length ≤
            (G.infoSetHistory I).length + 1 := by simp; omega
        have hp_in_prefix : (J, b) ∈ G.infoSetHistory I ++ [(I.1, aI)] := by
          obtain ⟨r, hr⟩ := hpref_cmp
          have htake := congrArg (List.take ((G.infoSetHistory I).length + 1)) hr
          have hmem_l : (J, b) ∈ (G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i) ++ [(J, b)] ++ r).take
              ((G.infoSetHistory I).length + 1) := by
            rw [List.take_append, List.take_of_length_le hlen_le]
            simp
          rw [htake] at hmem_l
          have htake_r : (G.infoSetHistory I ++ (I.1, aI) :: t).take
              ((G.infoSetHistory I).length + 1) = G.infoSetHistory I ++ [(I.1, aI)] := by
            rw [show G.infoSetHistory I ++ (I.1, aI) :: t =
              (G.infoSetHistory I ++ [(I.1, aI)]) ++ t by simp [List.append_assoc],
              List.take_left' (by simp)]
          rwa [htake_r] at hmem_l
        rw [← ht0, List.map_append, List.nodup_append] at hnodup
        have h1 : J ∈ (G.infoSetHistory I ++ [(I.1, aI)]).map Prod.fst :=
          List.mem_map.mpr ⟨(J, b), hp_in_prefix, rfl⟩
        have h2 : J ∈ t.map Prod.fst := List.mem_map.mpr ⟨(J, b), hpt, rfl⟩
        exact hnodup.2.2 J h1 J h2 rfl
      obtain ⟨t', ht'⟩ :=
        G.infoSetHistory_prefix_of_mem_playerHistory hG (I := ⟨J, hJ⟩) hp_mem
      have hmem_IaI : (I.1, aI) ∈ G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i) := by
        have h1 : G.infoSetHistory I ++ [(I.1, aI)] <+: G.playerHistory i.1 v.1 := ⟨t, ht0⟩
        have h2 : G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i) <+: G.playerHistory i.1 v.1 :=
          (List.prefix_append _ _).trans ⟨t', ht'⟩
        have hlen_le : (G.infoSetHistory I ++ [(I.1, aI)]).length ≤
            (G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i)).length := by simp; omega
        obtain ⟨r₁, hr₁⟩ := h1; obtain ⟨r₂, hr₂⟩ := h2
        have htake := congrArg (List.take (G.infoSetHistory (⟨J, hJ⟩ : G.InfoSet i)).length)
          (hr₁.trans hr₂.symm)
        rw [List.take_left' rfl] at htake
        rw [← htake, List.take_append, List.take_of_length_le hlen_le]
        simp
      exact (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mpr (Or.inr ⟨aI, hmem_IaI⟩)
  constructor
  · intro hm
    refine ⟨fun p hp hJ => ?_, fun p hp hJ a ha => ?_⟩
    · have hpv : p ∈ G.playerHistory i.1 v.1 := by
        rw [← ht]; exact List.mem_append_left _ hp
      have h := hm p hpv hJ
      simpa [EFG.overrideStrategy_eq, hpre_none p hp hJ] using h
    · have h := hm p hp hJ
      simpa [EFG.overrideStrategy_eq, ha] using h
  · rintro ⟨hm_pre, hm_part⟩ p hp hJ
    rw [← ht, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [EFG.overrideStrategy_eq, hpre_none p hp hJ]
      exact hm_pre p hp hJ
    · have hsome := hpost_some p hp hJ
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
      simp only [EFG.overrideStrategy_eq, ha]
      exact hm_part p (by rw [← ht]; exact List.mem_append_right _ hp) hJ a ha

/-- **Lemma (`prop:EFCE-best deviation payoff-last`)**: pointwise indicator identity showing that
on leaves `v` with `h_i(v) = h_i(I')·(I',a')` (`I ⪯ I'`) and `1_β^i[h] = 1`, the EFCE deviation
term equals the history-tuple indicator `1_σ[h(v)[i ↦ h_i(I)·(I,a)]]`. -/
theorem prop_EFCE_best_deviation_payoff_last {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I I' : G.InfoSet i} (hle : G.infoSetLe i I I')
    (a : G.Actions i I) (a' : G.Actions i I')
    {β : G.PartialStrategy i} (hβ : G.IsSubgameDev I β)
    (hβ_h : G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)]))
    (μ : G.PureProfile → ℝ) :
    ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
      (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
        G.indHistoryTuple σ (G.efceDevHistTuple I a v.1) =
    ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
      (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
        G.indNode (G.overrideProfile σ β) v.1 * G.indInfoSet I v.1 * G.indAction σ I a := by
  classical
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v hv => ?_
  have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hhv : G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)] :=
    (Finset.mem_filter.mp hv).2
  have hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true := by
    rw [G.descendantOfInfoSet_iff_mem_playerHistory hleaf, hhv]
    rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp hle with rfl | ⟨aI, haI⟩
    · exact ⟨a'.1, by simp⟩
    · exact ⟨aI, List.mem_append_left _ haI⟩
  have hindI : G.indInfoSet I v.1 = 1 := by simp [EFG.indInfoSet_eq, hdesc]
  have hmatch_iff : G.matchesHistoryTuple σ (G.efceDevHistTuple I a v.1) ↔
      G.matchesNode (G.overrideProfile σ β) v.1 ∧ σ i I = a := by
    constructor
    · intro hm
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq, Function.update_self]
          rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc]
          refine ⟨fun p hp hJ => ?_, by rwa [hhv]⟩
          have hmi := hm j
          simp only [EFG.efceDevHistTuple, ↓reduceIte] at hmi
          exact hmi p (List.mem_append_left _ hp) hJ
        · have hmj := hm j
          simp only [EFG.efceDevHistTuple, hji, ↓reduceIte] at hmj
          simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
            Function.update_of_ne hji] using hmj
      · have hmi := hm i
        simp only [EFG.efceDevHistTuple, ↓reduceIte] at hmi
        exact Fin.ext (hmi (I.1, a.1) (by simp) I.2)
    · rintro ⟨hm, ha_eq⟩ j
      by_cases hji : j = i
      · subst hji
        have hmi := hm j
        simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq, Function.update_self] at hmi
        rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc] at hmi
        simp only [EFG.efceDevHistTuple, ↓reduceIte]
        intro p hp hJ
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hmi.1 p hp hJ
        · exact congrArg Fin.val ha_eq
      · have hmj := hm j
        simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
          Function.update_of_ne hji] at hmj
        simpa [EFG.efceDevHistTuple, hji, ↓reduceIte] using hmj
  rw [G.indHistoryTuple_eq_ite, G.indNode_eq_ite, hindI, mul_one, EFG.indAction_eq]
  by_cases h1 : G.matchesNode (G.overrideProfile σ β) v.1 <;> by_cases h2 : σ i I = a
  · have hm : G.matchesHistoryTuple σ (G.efceDevHistTuple I a v.1) := hmatch_iff.mpr ⟨h1, h2⟩
    simp [hm, h1, h2]
  · have hm : ¬ G.matchesHistoryTuple σ (G.efceDevHistTuple I a v.1) :=
      fun h => h2 (hmatch_iff.mp h).2
    simp [hm, h1, h2]
  · have hm : ¬ G.matchesHistoryTuple σ (G.efceDevHistTuple I a v.1) :=
      fun h => h1 (hmatch_iff.mp h).1
    simp [hm, h1, h2]
  · have hm : ¬ G.matchesHistoryTuple σ (G.efceDevHistTuple I a v.1) :=
      fun h => h1 (hmatch_iff.mp h).1
    simp [hm, h1, h2]

/-- **Lemma (`prop:EFCCE-best deviation payoff-last`)**: pointwise indicator identity showing that
on leaves `v` with `h_i(v) = h_i(I')·(I',a')` (`I ⪯ I'`) and `1_β^i[h] = 1`, the EFCCE deviation
term equals the history-tuple indicator `1_σ[h(v)[i ↦ h_i(I)]]`. -/
theorem prop_EFCCE_best_deviation_payoff_last {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I I' : G.InfoSet i} (hle : G.infoSetLe i I I')
    (a' : G.Actions i I')
    {β : G.PartialStrategy i} (hβ : G.IsSubgameDev I β)
    (hβ_h : G.matchesPartial β (G.infoSetHistory I' ++ [(I'.1, a'.1)]))
    (μ : G.PureProfile → ℝ) :
    ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
      (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
        G.indHistoryTuple σ (G.efcceDevHistTuple I v.1) =
    ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v =>
        G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
      (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
        G.indNode (G.overrideProfile σ β) v.1 * G.indInfoSet I v.1 := by
  classical
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v hv => ?_
  have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hhv : G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)] :=
    (Finset.mem_filter.mp hv).2
  have hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true := by
    rw [G.descendantOfInfoSet_iff_mem_playerHistory hleaf, hhv]
    rcases (G.infoSetLe_iff_eq_or_mem_infoSetHistory hG).mp hle with rfl | ⟨aI, haI⟩
    · exact ⟨a'.1, by simp⟩
    · exact ⟨aI, List.mem_append_left _ haI⟩
  have hindI : G.indInfoSet I v.1 = 1 := by simp [EFG.indInfoSet_eq, hdesc]
  have hmatch_iff : G.matchesHistoryTuple σ (G.efcceDevHistTuple I v.1) ↔
      G.matchesNode (G.overrideProfile σ β) v.1 := by
    constructor
    · intro hm j
      by_cases hji : j = i
      · subst hji
        simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq, Function.update_self]
        rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc]
        exact ⟨by simpa [EFG.efcceDevHistTuple] using hm j, by rwa [hhv]⟩
      · have hmj := hm j
        simp only [EFG.efcceDevHistTuple, hji, ↓reduceIte] at hmj
        simpa [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
          Function.update_of_ne hji] using hmj
    · intro hm j
      by_cases hji : j = i
      · subst hji
        have hmi := hm j
        simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq, Function.update_self] at hmi
        rw [G.matchesHistory_override_iff_of_descendant hG hβ (σ j) hleaf hdesc] at hmi
        simpa [EFG.efcceDevHistTuple] using hmi.1
      · have hmj := hm j
        simp only [EFG.matchesNodePlayer_iff, EFG.overrideProfile_eq,
          Function.update_of_ne hji] at hmj
        simpa [EFG.efcceDevHistTuple, hji, ↓reduceIte] using hmj
  rw [G.indHistoryTuple_eq_ite, G.indNode_eq_ite, hindI, mul_one]
  by_cases h1 : G.matchesNode (G.overrideProfile σ β) v.1
  · simp [hmatch_iff.mpr h1, h1]
  · have hm : ¬ G.matchesHistoryTuple σ (G.efcceDevHistTuple I v.1) :=
      fun h => h1 (hmatch_iff.mp h)
    simp [hm, h1]

/-- **Lemma (`prop:NFCCE-best deviation payoff-last`)**: pointwise indicator identity showing that
on leaves `v` with `h_i(v) = h` and `1_β^i[h] = 1`, the NFCCE deviation term equals the
history-tuple indicator `1_σ[h(v)[i ↦ ε]]`. -/
theorem prop_NFCCE_best_deviation_payoff_last {G : EFG}
    {i : Fin G.numPlayers} (h : List (ℕ × ℕ))
    {β : G.PureStrategy i} (hβ_h : G.matchesHistory β h)
    (μ : G.PureProfile → ℝ) :
    ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
      (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
        G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1) =
    ∑ σ : G.PureProfile, ∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
      (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) * μ σ *
        G.indNode (G.updateProfile σ β) v.1 := by
  classical
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v hv => ?_
  have hhv : G.playerHistory i.1 v.1 = h := (Finset.mem_filter.mp hv).2
  have hmatch_iff : G.matchesHistoryTuple σ (G.nfcceDevHistTuple i v.1) ↔
      G.matchesNode (G.updateProfile σ β) v.1 := by
    constructor
    · intro hm j
      by_cases hji : j = i
      · subst hji
        simpa [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq, Function.update_self,
          hhv] using hβ_h
      · have hmj := hm j
        simp only [EFG.nfcceDevHistTuple, hji, ↓reduceIte] at hmj
        simpa [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq, Function.update_of_ne hji] using hmj
    · intro hm j
      by_cases hji : j = i
      · subst hji
        simp [EFG.nfcceDevHistTuple, EFG.matchesHistory_iff]
      · have hmj := hm j
        simp only [EFG.matchesNodePlayer_iff, EFG.updateProfile_eq,
          Function.update_of_ne hji] at hmj
        simpa [EFG.nfcceDevHistTuple, hji, ↓reduceIte] using hmj
  rw [G.indHistoryTuple_eq_ite, G.indNode_eq_ite]
  by_cases h1 : G.matchesNode (G.updateProfile σ β) v.1
  · simp [hmatch_iff.mpr h1, h1]
  · have hm : ¬ G.matchesHistoryTuple σ (G.nfcceDevHistTuple i v.1) :=
      fun h => h1 (hmatch_iff.mp h)
    simp [hm, h1]

/-! ### 3. Real–Rational LP Equivalence via Farkas' Lemma -/

/-- An integer linear system `A x ≤ b` has a real solution if and only if it has a rational
solution. -/
theorem exists_rat_mulVec_le_iff_exists_real_mulVec_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    (∃ x : Fin n → ℚ, Matrix.mulVec (A.map (Int.cast : ℤ → ℚ)) x ≤ fun i => (b i : ℚ)) ↔
      (∃ x : Fin n → ℝ, Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x ≤ fun i => (b i : ℝ)) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => (x j : ℝ), fun i => ?_⟩
    have hi := hx i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hi ⊢
    have hcast : (∑ j : Fin n, ((A i j : ℤ) : ℚ) * x j : ℚ) ≤ (b i : ℚ) := hi
    exact_mod_cast hcast
  · intro hR
    by_contra hnotQ
    obtain ⟨y, hy0, hyA, hyb⟩ :=
      (Matrix.not_exists_mulVec_le_iff (A.map (Int.cast : ℤ → ℚ)) (fun i => (b i : ℚ))).mp hnotQ
    have hnotR : ¬ ∃ x : Fin n → ℝ,
        Matrix.mulVec (A.map (Int.cast : ℤ → ℝ)) x ≤ fun i => (b i : ℝ) := by
      rw [Matrix.not_exists_mulVec_le_iff]
      refine ⟨fun i => (y i : ℝ), fun i => ?_, ?_, ?_⟩
      · change (0 : ℝ) ≤ (y i : ℝ)
        exact_mod_cast (hy0 i)
      · ext j
        have hj := congr_fun hyA j
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      · simp only [dotProduct] at hyb ⊢
        exact_mod_cast hyb
    exact hnotR hR

/-! ### Semantic Characterization Lemmas -/

/-- Characterization of `EFG.matchesHistoryTuple`. -/
theorem EFG.matchesHistoryTuple_iff (G : EFG) (σ : G.PureProfile) (h : G.HistoryTuple) :
    G.matchesHistoryTuple σ h ↔ ∀ i : Fin G.numPlayers, G.matchesHistory (σ i) (h i) := Iff.rfl

/-- Characterization of `EFG.efceDevHistTuple`. -/
theorem EFG.efceDevHistTuple_eq (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a : G.Actions i I) (v : ℕ) :
    G.efceDevHistTuple I a v =
      fun j => if j = i then G.infoSetHistory I ++ [(I.1, a.1)] else G.playerHistory j.1 v := rfl

/-- Characterization of `EFG.efcceDevHistTuple`. -/
theorem EFG.efcceDevHistTuple_eq (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (v : ℕ) :
    G.efcceDevHistTuple I v =
      fun j => if j = i then G.infoSetHistory I else G.playerHistory j.1 v := rfl

/-- Characterization of `EFG.nfcceDevHistTuple`. -/
theorem EFG.nfcceDevHistTuple_eq (G : EFG) (i : Fin G.numPlayers) (v : ℕ) :
    G.nfcceDevHistTuple i v =
      fun j => if j = i then [] else G.playerHistory j.1 v := rfl

/-- Characterization of `EFG.afceDevHistTuple`. -/
theorem EFG.afceDevHistTuple_eq (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a : G.Actions i I) (v : ℕ) :
    G.afceDevHistTuple I a v =
      fun j =>
        if j = i then (G.playerHistory i.1 v).map fun p => if p.1 = I.1 then (I.1, a.1) else p
        else G.playerHistory j.1 v := rfl

/-- Characterization of `EFG.afcceDevHistTuple`. -/
theorem EFG.afcceDevHistTuple_eq (G : EFG) {i : Fin G.numPlayers}
    (I : G.InfoSet i) (v : ℕ) :
    G.afcceDevHistTuple I v =
      fun j =>
        if j = i then (G.playerHistory i.1 v).filter fun p => decide (p.1 ≠ I.1)
        else G.playerHistory j.1 v := rfl

/-- Characterization of `EFG.matchesPartial`. -/
theorem EFG.matchesPartial_iff (G : EFG) {i : Fin G.numPlayers}
    (β : G.PartialStrategy i) (h : List (ℕ × ℕ)) :
    G.matchesPartial β h ↔
      ∀ p ∈ h, ∀ (hJ : p.1 ∈ G.infoSetsList i.1), ∀ a, β ⟨p.1, hJ⟩ = some a → a.1 = p.2 := Iff.rfl

/-- Characterization of `EFG.optInfoSetLe` at `some I`. -/
theorem EFG.optInfoSetLe_some (G : EFG) (i : Fin G.numPlayers) (I J : G.InfoSet i) :
    G.optInfoSetLe i (some I) J ↔ G.infoSetLe i I J := Iff.rfl

/-- Characterization of `EFG.optInfoSetLe` at `none`. -/
theorem EFG.optInfoSetLe_none (G : EFG) (i : Fin G.numPlayers) (J : G.InfoSet i) :
    G.optInfoSetLe i none J ↔ True := Iff.rfl

end Papers.arxiv_2507_11509
