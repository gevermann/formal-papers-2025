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

public import Papers.arxiv_2507_11509.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unnormalized Equilibrium Characterizations and Inclusion Hierarchy

Structural lemmas on perfect-recall game trees, unnormalized reformulations of the
conditional-expectation equilibrium definitions from `sec:equilibria`, and the equilibrium
inclusion hierarchy (`Nash ⊆ NFCE ⊆ EFCE ⊆ EFCCE ⊆ NFCCE`, `NFCE ⊆ AFCE ⊆ AFCCE`).
-/

public section

namespace Papers.arxiv_2507_11509

open Cslib.GameTheory Finset

/-! ### Basic Indicator, Ancestor, and Perfect-Recall Lemmas -/

/-- Node consistency indicator is nonnegative. -/
theorem EFG.indNode_nonneg (G : EFG) (σ : G.PureProfile) (v : ℕ) : 0 ≤ G.indNode σ v := by
  classical
  rw [G.indNode_eq_ite]
  split_ifs <;> norm_num

/-- Action recommendation indicator is nonnegative. -/
theorem EFG.indAction_nonneg (G : EFG) (σ : G.PureProfile)
    {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I) : 0 ≤ G.indAction σ I a := by
  classical
  simp only [EFG.indAction_eq]
  split_ifs <;> norm_num

/-- Information-set descendant indicator is nonnegative. -/
theorem EFG.indInfoSet_nonneg (G : EFG) {i : Fin G.numPlayers} (I : G.InfoSet i) (v : ℕ) :
    0 ≤ G.indInfoSet I v := by
  simp only [EFG.indInfoSet_eq]
  split_ifs <;> norm_num

/-- If `u` lies on the root-to-`v` node list, then `rootPath u` is a prefix of `rootPath v`. -/
theorem EFG.rootPath_prefix_of_mem_rootNodes {G : EFG} {u v : ℕ}
    (hu : u ∈ G.rootNodes v) : G.rootPath u <+: G.rootPath v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    simp only [EFG.rootNodes_eq] at hu
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu
    rcases hu with ⟨⟨w, a⟩, hw, rfl⟩ | rfl
    · cases hp : G.parent? v with
      | none =>
        rw [EFG.rootPath_eq_nil_of_parent_none hp] at hw
        exact False.elim (List.not_mem_nil hw)
      | some pa =>
        rcases pa with ⟨p, b⟩
        have hlt : p < v := G.parent?_lt hp
        rw [EFG.rootPath_eq_of_parent hp] at hw ⊢
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | heq
        · have hmem : w ∈ G.rootNodes p := by
            simp only [EFG.rootNodes_eq]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨(w, a), hw, rfl⟩)
          exact (ih p hlt hmem).trans (List.prefix_append _ _)
        · cases heq
          exact List.prefix_append _ _
    · exact List.prefix_rfl

/-- Every node on `rootPath v` has index strictly smaller than `v`. -/
theorem EFG.lt_of_mem_rootPath {G : EFG} {v : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ G.rootPath v) : x.1 < v := by
  induction v using Nat.strong_induction_on with
  | ind k ih =>
    cases hp : G.parent? k with
    | none =>
      rw [EFG.rootPath_eq_nil_of_parent_none hp] at hx
      exact False.elim (List.not_mem_nil hx)
    | some pa =>
      rcases pa with ⟨p, c⟩
      have hlt : p < k := G.parent?_lt hp
      rw [EFG.rootPath_eq_of_parent hp, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact lt_trans (ih p hlt hx) hlt
      · exact hlt

/-- Every node in `rootNodes v` has index `< G.nodes.length` when `v < G.nodes.length`. -/
theorem EFG.rootNodes_mem_lt {G : EFG} {v : Fin G.nodes.length}
    {u : ℕ} (hu : u ∈ G.rootNodes v.1) : u < G.nodes.length := by
  simp only [EFG.rootNodes_eq] at hu
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu
  rcases hu with ⟨⟨w, a⟩, hw, rfl⟩ | rfl
  · exact lt_trans (G.lt_of_mem_rootPath hw) v.2
  · exact v.2

/-- If `u` is an ancestor of `v` with zero chance reach probability, then `v` also has zero
chance reach probability. -/
theorem EFG.chanceReach_eq_zero_of_ancestor {G : EFG} {u v : ℕ}
    (hu : u ∈ G.rootNodes v) (hzero : G.chanceReach u = 0) : G.chanceReach v = 0 := by
  obtain ⟨rest, hrest⟩ := G.rootPath_prefix_of_mem_rootNodes hu
  simp only [EFG.chanceReach_eq] at hzero ⊢
  rw [← hrest, List.map_append, List.prod_append, hzero, zero_mul]

/-- Consistency with `v` implies consistency with every ancestor `u` of `v`. -/
theorem EFG.matchesNode_of_ancestor {G : EFG} {σ : G.PureProfile} {u v : ℕ}
    (hu : u ∈ G.rootNodes v) (hv : G.matchesNode σ v) : G.matchesNode σ u := by
  obtain ⟨rest, hrest⟩ := G.rootPath_prefix_of_mem_rootNodes hu
  intro i p hp hI
  apply hv i p _ hI
  simp only [EFG.playerHistory_eq] at hp ⊢
  rw [← hrest, List.filterMap_append]
  exact List.mem_append_left _ hp

/-- Reflexivity of the information-set precedence order `I ⪯ I`. -/
theorem EFG.infoSetLe_refl {G : EFG} {i : Fin G.numPlayers} (I : G.InfoSet i) :
    G.infoSetLe i I I := by
  obtain ⟨v, edges, hv⟩ := (G.mem_infoSetsList_iff i.1 I.1).mp I.2
  have hv' : G.nodes[v.1] = .decision i.1 I.1 edges := hv
  refine ⟨v, v, ?_, ?_, ?_⟩
  · simp [EFG.isDecisionOf_eq, hv']
  · simp [EFG.isDecisionOf_eq, hv']
  · simp [EFG.isAncestor_eq, EFG.rootNodes_eq]

private theorem EFG.isDecisionOf_iff_exists {G : EFG} {u : Fin G.nodes.length} {p I : ℕ} :
    G.isDecisionOf u.1 p I = true ↔ ∃ edges, G.nodes[u] = .decision p I edges := by
  simp only [EFG.isDecisionOf_eq]
  rw [List.getElem?_eq_getElem u.2]
  cases hnu : G.nodes[u.1] with
  | leaf _ => simp
  | chance _ => simp
  | decision p' I' edges =>
    simp only [decide_eq_true_eq, NodeSpec.decision.injEq]
    exact ⟨fun ⟨hp, hI⟩ => ⟨edges, hp, hI, rfl⟩, fun ⟨_, hp, hI, _⟩ => ⟨hp, hI⟩⟩

/-- Under perfect recall, no information set `J` appearing strictly before `I` in player `i`'s
history can satisfy `I ⪯ J`. -/
theorem EFG.not_infoSetLe_of_mem_playerHistory {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I J : G.InfoSet i} {u : Fin G.nodes.length}
    (hu : G.isDecisionOf u.1 i.1 I.1 = true)
    {a : ℕ} (hmem : (J.1, a) ∈ G.playerHistory i.1 u.1) :
    ¬ G.infoSetLe i I J := by
  intro ⟨u', v', hu', hv', hanc⟩
  have hlen_lt : (G.playerHistory i.1 v'.1).length < (G.playerHistory i.1 u.1).length := by
    simp only [EFG.playerHistory_eq] at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨⟨w, b⟩, hw, hmatch⟩ := hmem
    cases hnw : G.nodes[w]? with
    | none => simp [hnw] at hmatch
    | some ns =>
      cases ns with
      | leaf _ => simp [hnw] at hmatch
      | chance _ => simp [hnw] at hmatch
      | decision p' J' edges =>
        simp only [hnw] at hmatch
        split_ifs at hmatch with hp
        obtain ⟨hJeq, hbeq⟩ := Prod.mk.inj (Option.some.inj hmatch)
        have hwlt : w < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hw) u.2
        have hgetw : G.nodes[w] = .decision i.1 J.1 edges := by
          rw [List.getElem?_eq_getElem hwlt] at hnw
          have := Option.some.inj hnw
          rw [this, hp, hJeq]
        obtain ⟨e', hnv'⟩ := G.isDecisionOf_iff_exists.mp hv'
        have hpr : G.playerHistory i.1 w = G.playerHistory i.1 v'.1 :=
          hG.2.2.2 ⟨w, hwlt⟩ v' i.1 J.1 edges e' hgetw hnv'
        rw [← hpr]
        have hwmem : w ∈ G.rootNodes u.1 :=
          List.mem_append_left _ (List.mem_map.mpr ⟨(w, b), hw, rfl⟩)
        obtain ⟨rest, hrest⟩ := G.rootPath_prefix_of_mem_rootNodes hwmem
        have hwb_not_in : (w, b) ∉ G.rootPath w := fun hc =>
          Nat.lt_irrefl w (G.lt_of_mem_rootPath hc)
        have hwb_rest : (w, b) ∈ rest := by
          rw [← hrest, List.mem_append] at hw
          exact hw.resolve_left hwb_not_in
        simp only [EFG.playerHistory_eq]
        rw [← hrest, List.filterMap_append, List.length_append]
        have hpos : 0 < (rest.filterMap fun (u_1, a_1) =>
            match G.nodes[u_1]? with
            | some (.decision p'' I_1 _) => if p'' = i.1 then some (I_1, a_1) else none
            | _ => none).length := by
          apply List.length_pos_of_ne_nil
          intro hemp
          have hmem' : (J', b) ∈ rest.filterMap (fun (u_1, a_1) =>
              match G.nodes[u_1]? with
              | some (.decision p'' I_1 _) => if p'' = i.1 then some (I_1, a_1) else none
              | _ => none) :=
            List.mem_filterMap.mpr ⟨(w, b), hwb_rest, by simp [hnw, hp]⟩
          rw [hemp] at hmem'
          exact List.not_mem_nil hmem'
        exact Nat.lt_add_of_pos_right hpos
  have hlen_le : (G.playerHistory i.1 u'.1).length ≤ (G.playerHistory i.1 v'.1).length := by
    have hanc' : u'.1 ∈ G.rootNodes v'.1 := of_decide_eq_true hanc
    obtain ⟨rest, hrest⟩ := G.rootPath_prefix_of_mem_rootNodes hanc'
    simp only [EFG.playerHistory_eq]
    rw [← hrest, List.filterMap_append, List.length_append]
    omega
  obtain ⟨eu, hnu⟩ := G.isDecisionOf_iff_exists.mp hu
  obtain ⟨eu', hnu'⟩ := G.isDecisionOf_iff_exists.mp hu'
  have hu_eq : G.playerHistory i.1 u.1 = G.playerHistory i.1 u'.1 :=
    hG.2.2.2 u u' i.1 I.1 eu eu' hnu hnu'
  rw [hu_eq] at hlen_lt
  omega

/-- Overriding `σ` on information sets `J ⪰ I` does not affect whether `σ` reaches a node
`u ∈ I`. -/
theorem EFG.matchesNode_override_at_infoSet {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I : G.InfoSet i} {β : G.PartialStrategy i}
    (hβ : ∀ J : G.InfoSet i, (β J).isSome → G.infoSetLe i I J)
    {σ : G.PureProfile} {u : Fin G.nodes.length}
    (hu : G.isDecisionOf u.1 i.1 I.1 = true) :
    G.matchesNode (G.overrideProfile σ β) u.1 ↔ G.matchesNode σ u.1 := by
  constructor <;> intro h j p hp hJ
  · by_cases hji : j = i
    · subst hji
      have hnot := G.not_infoSetLe_of_mem_playerHistory hG hu (J := ⟨p.1, hJ⟩) hp
      have hnone : β ⟨p.1, hJ⟩ = none := by
        cases hb : β ⟨p.1, hJ⟩ with
        | none => rfl
        | some a => exact False.elim (hnot (hβ ⟨p.1, hJ⟩ (by simp [hb])))
      have hj := h j p hp hJ
      simpa [EFG.overrideProfile_eq, EFG.overrideStrategy_eq, hnone] using hj
    · simpa [EFG.overrideProfile_eq, Function.update_of_ne hji] using h j p hp hJ
  · by_cases hji : j = i
    · subst hji
      have hnot := G.not_infoSetLe_of_mem_playerHistory hG hu (J := ⟨p.1, hJ⟩) hp
      have hnone : β ⟨p.1, hJ⟩ = none := by
        cases hb : β ⟨p.1, hJ⟩ with
        | none => rfl
        | some a => exact False.elim (hnot (hβ ⟨p.1, hJ⟩ (by simp [hb])))
      have hj := h j p hp hJ
      simpa [EFG.overrideProfile_eq, EFG.overrideStrategy_eq, hnone] using hj
    · simpa [EFG.overrideProfile_eq, Function.update_of_ne hji] using h j p hp hJ

/-- Under perfect recall, if `I ⪯ J` and `w` is a decision node in `J`, then some node in `I`
lies on `rootNodes w`. -/
theorem EFG.exists_infoSet_ancestor_of_infoSetLe {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I J : G.InfoSet i} (hle : G.infoSetLe i I J)
    {w : Fin G.nodes.length} (hw : G.isDecisionOf w.1 i.1 J.1 = true) :
    ∃ z ∈ G.rootNodes w.1, G.isDecisionOf z i.1 I.1 = true := by
  obtain ⟨u', v', hu', hv', hanc⟩ := hle
  obtain ⟨ew, hnw⟩ := G.isDecisionOf_iff_exists.mp hw
  obtain ⟨ev', hnv'⟩ := G.isDecisionOf_iff_exists.mp hv'
  obtain ⟨eu', hnu'⟩ := G.isDecisionOf_iff_exists.mp hu'
  by_cases hIJ : I.1 = J.1
  · exact ⟨w.1, by simp [EFG.rootNodes_eq], by
      rw [G.isDecisionOf_iff_exists]; exact ⟨ew, hIJ ▸ hnw⟩⟩
  · have hu'_ne : u'.1 ≠ v'.1 := by
      intro heq
      have hfin : u' = v' := Fin.ext heq
      rw [hfin, hnv'] at hnu'
      exact hIJ (NodeSpec.decision.inj hnu').2.1.symm
    have hanc' : u'.1 ∈ G.rootNodes v'.1 := of_decide_eq_true hanc
    simp only [EFG.rootNodes_eq] at hanc'
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hanc'
    rcases hanc' with ⟨⟨z, d⟩, hzd, hz_eq⟩ | heq
    · have hmem_hist : (I.1, d) ∈ G.playerHistory i.1 v'.1 := by
        simp only [EFG.playerHistory_eq]
        refine List.mem_filterMap.mpr ⟨(z, d), hzd, ?_⟩
        dsimp only at hz_eq ⊢
        have hnu'' : G.nodes[u'.1] = .decision i.1 I.1 eu' := hnu'
        rw [hz_eq, List.getElem?_eq_getElem u'.2, hnu'']
        simp
      have hpr : G.playerHistory i.1 w.1 = G.playerHistory i.1 v'.1 :=
        hG.2.2.2 w v' i.1 J.1 ew ev' hnw hnv'
      rw [← hpr] at hmem_hist
      simp only [EFG.playerHistory_eq] at hmem_hist
      rw [List.mem_filterMap] at hmem_hist
      obtain ⟨⟨q, e⟩, hqe, hqm⟩ := hmem_hist
      cases hnq : G.nodes[q]? with
      | none => simp [hnq] at hqm
      | some ns =>
        cases ns with
        | leaf _ => simp [hnq] at hqm
        | chance _ => simp [hnq] at hqm
        | decision p'' I'' _ =>
          simp only [hnq] at hqm
          split_ifs at hqm with hp''
          obtain ⟨hIeq, _⟩ := Prod.mk.inj (Option.some.inj hqm)
          exact ⟨q, List.mem_append_left _ (List.mem_map.mpr ⟨(q, e), hqe, rfl⟩), by
            simp [EFG.isDecisionOf_eq, hnq, hp'', hIeq]⟩
    · exact absurd heq hu'_ne

/-- Transitivity of `I ⪯ J` under perfect recall. -/
theorem EFG.infoSetLe_trans {G : EFG} (hG : G.Valid) {i : Fin G.numPlayers}
    {I J K : G.InfoSet i} (h1 : G.infoSetLe i I J) (h2 : G.infoSetLe i J K) :
    G.infoSetLe i I K := by
  obtain ⟨u₂, v₂, hu₂, hv₂, hanc₂⟩ := h2
  obtain ⟨z, hz_u₂, hz_dec⟩ := G.exists_infoSet_ancestor_of_infoSetLe hG h1 hu₂
  have hzlt : z < G.nodes.length := G.rootNodes_mem_lt hz_u₂
  have hu₂_v₂ : u₂.1 ∈ G.rootNodes v₂.1 := of_decide_eq_true hanc₂
  obtain ⟨r, hr⟩ := G.rootPath_prefix_of_mem_rootNodes hu₂_v₂
  have hz_v₂ : z ∈ G.rootNodes v₂.1 := by
    simp only [EFG.rootNodes_eq] at hz_u₂ ⊢
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hz_u₂ ⊢
    rcases hz_u₂ with ⟨⟨q, d⟩, hqd, rfl⟩ | rfl
    · exact Or.inl ⟨(q, d), hr ▸ List.mem_append_left _ hqd, rfl⟩
    · simp only [EFG.rootNodes_eq] at hu₂_v₂
      simpa only [List.mem_append, List.mem_map, List.mem_singleton] using hu₂_v₂
  exact ⟨⟨z, hzlt⟩, v₂, hz_dec, hv₂, decide_eq_true hz_v₂⟩

/-! ### Unnormalized Characterizations of All Correlated Equilibrium Notions -/

/-- Unnormalized characterization of NFCE (`eq:NFCE`). -/
theorem EFG.isNFCE_iff_unnormalized (G : EFG) (μ : G.PureProfile → ℝ) :
    G.IsNFCE μ ↔ IsMixedStrategy μ ∧
      ∀ (i : Fin G.numPlayers) (α β : G.PureStrategy i),
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode σ v.1) ≥
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (G.updateProfile σ β) v.1) := by
  classical
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun i α β => ?_⟩
    have hD_nonneg : 0 ≤ G.nfceDenom μ i α := by
      rw [G.nfceDenom_def]
      apply sum_nonneg
      intro σ _
      split_ifs
      · exact hμ.nonneg σ
      · exact le_rfl
    rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
    · have hzero : ∀ σ : G.PureProfile, (if σ i = α then μ σ else 0) = 0 := by
        intro σ
        have hsum0 : ∑ τ : G.PureProfile, (if τ i = α then μ τ else 0) = 0 := by
          rw [← G.nfceDenom_def]; exact hD0.symm
        exact (sum_eq_zero_iff_of_nonneg fun τ _ => by
          split_ifs
          · exact hμ.nonneg τ
          · exact le_rfl).mp hsum0 σ (mem_univ σ)
      simp [hzero]
    · have hge := h i α β
      rw [G.expNFCE_def, G.expNFCEDev_def] at hge
      exact (div_le_div_iff_of_pos_right hDpos).mp hge
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun i α β => ?_⟩
    have hD_nonneg : 0 ≤ G.nfceDenom μ i α := by
      rw [G.nfceDenom_def]
      apply sum_nonneg
      intro σ _
      split_ifs
      · exact hμ.nonneg σ
      · exact le_rfl
    rw [G.expNFCE_def, G.expNFCEDev_def]
    exact div_le_div_of_nonneg_right (h i α β) hD_nonneg

/-- Nonnegativity of `efcceDenom`. -/
theorem EFG.efcceDenom_nonneg {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (hμ : IsMixedStrategy μ) {i : Fin G.numPlayers} (I : G.InfoSet i) :
    0 ≤ G.efcceDenom μ I :=
  sum_nonneg fun σ _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (hμ.nonneg σ) (by exact_mod_cast G.chanceReach_nonneg hG v.1))
      (G.indNode_nonneg σ v.1)

/-- Nonnegativity of `efceDenom`. -/
theorem EFG.efceDenom_nonneg {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (hμ : IsMixedStrategy μ) {i : Fin G.numPlayers} (I : G.InfoSet i) (a : G.Actions i I) :
    0 ≤ G.efceDenom μ I a :=
  sum_nonneg fun σ _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hμ.nonneg σ)
      (by exact_mod_cast G.chanceReach_nonneg hG v.1)) (G.indNode_nonneg σ v.1))
      (G.indAction_nonneg σ I a)

private theorem EFG.overrideProfile_empty {G : EFG} {i : Fin G.numPlayers} (σ : G.PureProfile) :
    G.overrideProfile (i := i) σ (fun _ => none) = σ := by
  funext j
  by_cases hji : j = i
  · subst hji; funext I; simp [EFG.overrideProfile_eq, EFG.overrideStrategy_eq]
  · simp [EFG.overrideProfile_eq, Function.update_of_ne hji]

private theorem EFG.efcce_num_zero_of_denom_zero {G : EFG} (hG : G.Valid)
    {μ : G.PureProfile → ℝ} (hμ : IsMixedStrategy μ) {i : Fin G.numPlayers}
    {I : G.InfoSet i} (hD0 : G.efcceDenom μ I = 0)
    {β : G.PartialStrategy i} (hβ : ∀ J : G.InfoSet i, (β J).isSome → G.infoSetLe i I J)
    (σ : G.PureProfile) (v : Fin G.nodes.length) :
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
      G.indInfoSet I v.1 = 0 := by
  classical
  by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
  · simp only [EFG.descendantOfInfoSet_eq] at hdesc
    rw [List.any_eq_true] at hdesc
    obtain ⟨u, hu_mem, hu_dec⟩ := hdesc
    have hult : u < G.nodes.length := G.rootNodes_mem_lt hu_mem
    have hu_in : ⟨u, hult⟩ ∈ G.infoSetNodes I := by
      simp [EFG.infoSetNodes_eq, hu_dec]
    have hterm0 : μ σ * (G.chanceReach u : ℝ) * G.indNode σ u = 0 := by
      have houter := (sum_eq_zero_iff_of_nonneg fun τ _ =>
        sum_nonneg fun w _ => mul_nonneg (mul_nonneg (hμ.nonneg τ)
          (by exact_mod_cast G.chanceReach_nonneg hG w.1)) (G.indNode_nonneg τ w.1)).mp hD0
          σ (mem_univ σ)
      exact (sum_eq_zero_iff_of_nonneg fun w _ =>
        mul_nonneg (mul_nonneg (hμ.nonneg σ)
          (by exact_mod_cast G.chanceReach_nonneg hG w.1)) (G.indNode_nonneg σ w.1)).mp houter
          ⟨u, hult⟩ hu_in
    rcases mul_eq_zero.mp hterm0 with h1 | hind0
    · rcases mul_eq_zero.mp h1 with hμ0 | hch0
      · simp [hμ0]
      · have hchQ : G.chanceReach u = 0 := by exact_mod_cast hch0
        have hchv : G.chanceReach v.1 = 0 := G.chanceReach_eq_zero_of_ancestor hu_mem hchQ
        simp [hchv]
    · have hnot_match : ¬ G.matchesNode σ u := by
        intro hm
        rw [G.indNode_of_matches hm] at hind0
        norm_num at hind0
      have hnot_ov_u : ¬ G.matchesNode (G.overrideProfile σ β) u :=
        fun h => hnot_match ((G.matchesNode_override_at_infoSet hG hβ (u := ⟨u, hult⟩) hu_dec).mp h)
      have hnot_ov_v : ¬ G.matchesNode (G.overrideProfile σ β) v.1 :=
        fun h => hnot_ov_u (G.matchesNode_of_ancestor hu_mem h)
      simp [G.indNode_of_not_matches hnot_ov_v]
  · simp [EFG.indInfoSet_eq, hdesc]

private theorem EFG.efce_num_zero_of_denom_zero {G : EFG} (hG : G.Valid)
    {μ : G.PureProfile → ℝ} (hμ : IsMixedStrategy μ) {i : Fin G.numPlayers}
    {I : G.InfoSet i} {a : G.Actions i I} (hD0 : G.efceDenom μ I a = 0)
    {β : G.PartialStrategy i} (hβ : ∀ J : G.InfoSet i, (β J).isSome → G.infoSetLe i I J)
    (σ : G.PureProfile) (v : Fin G.nodes.length) :
    μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
      G.indAction σ I a * G.indInfoSet I v.1 = 0 := by
  classical
  by_cases ha : σ i I = a
  · by_cases hdesc : G.descendantOfInfoSet i.1 I.1 v.1 = true
    · simp only [EFG.descendantOfInfoSet_eq] at hdesc
      rw [List.any_eq_true] at hdesc
      obtain ⟨u, hu_mem, hu_dec⟩ := hdesc
      have hult : u < G.nodes.length := G.rootNodes_mem_lt hu_mem
      have hu_in : ⟨u, hult⟩ ∈ G.infoSetNodes I := by
        simp [EFG.infoSetNodes_eq, hu_dec]
      have hterm0 : μ σ * (G.chanceReach u : ℝ) * G.indNode σ u * G.indAction σ I a = 0 := by
        have houter := (sum_eq_zero_iff_of_nonneg fun τ _ =>
          sum_nonneg fun w _ => mul_nonneg (mul_nonneg (mul_nonneg (hμ.nonneg τ)
            (by exact_mod_cast G.chanceReach_nonneg hG w.1)) (G.indNode_nonneg τ w.1))
            (G.indAction_nonneg τ I a)).mp hD0 σ (mem_univ σ)
        exact (sum_eq_zero_iff_of_nonneg fun w _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hμ.nonneg σ)
            (by exact_mod_cast G.chanceReach_nonneg hG w.1)) (G.indNode_nonneg σ w.1))
            (G.indAction_nonneg σ I a)).mp houter ⟨u, hult⟩ hu_in
      have ha1 : G.indAction σ I a = 1 := by simp [EFG.indAction_eq, ha]
      rw [ha1, mul_one] at hterm0
      rcases mul_eq_zero.mp hterm0 with h1 | hind0
      · rcases mul_eq_zero.mp h1 with hμ0 | hch0
        · simp [hμ0]
        · have hchQ : G.chanceReach u = 0 := by exact_mod_cast hch0
          have hchv : G.chanceReach v.1 = 0 := G.chanceReach_eq_zero_of_ancestor hu_mem hchQ
          simp [hchv]
      · have hnot_match : ¬ G.matchesNode σ u := by
          intro hm
          rw [G.indNode_of_matches hm] at hind0
          norm_num at hind0
        have hnot_ov_u : ¬ G.matchesNode (G.overrideProfile σ β) u :=
          fun h => hnot_match
            ((G.matchesNode_override_at_infoSet hG hβ (u := ⟨u, hult⟩) hu_dec).mp h)
        have hnot_ov_v : ¬ G.matchesNode (G.overrideProfile σ β) v.1 :=
          fun h => hnot_ov_u (G.matchesNode_of_ancestor hu_mem h)
        simp [G.indNode_of_not_matches hnot_ov_v]
    · simp [EFG.indInfoSet_eq, hdesc]
  · simp [EFG.indAction_eq, ha]

private theorem EFG.singleDev_subgame {G : EFG} {i : Fin G.numPlayers}
    (I : G.InfoSet i) (a' : G.Actions i I) (J : G.InfoSet i) :
    (G.singleDev I a' J).isSome → G.infoSetLe i I J := by
  intro h
  simp only [EFG.singleDev_eq] at h
  split_ifs at h with hJI
  · subst hJI; exact G.infoSetLe_refl J
  · simp at h

/-- Unnormalized characterization of EFCE (`eq:EFCE`). -/
theorem EFG.isEFCE_iff_unnormalized {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ) :
    G.IsEFCE μ ↔ IsMixedStrategy μ ∧
      ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I)
        (β : G.PartialStrategy i), G.IsSubgameDev I β →
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≥
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
            G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun i I a β hβ => ?_⟩
    rcases eq_or_lt_of_le (G.efceDenom_nonneg hG hμ I a) with hD0 | hDpos
    · have hzero_dev := G.efce_num_zero_of_denom_zero hG hμ hD0.symm (fun J hJ => (hβ J).mp hJ)
      have hzero_fol : ∀ (σ : G.PureProfile) (v : Fin G.nodes.length),
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
            G.indAction σ I a * G.indInfoSet I v.1 = 0 := fun σ v => by
        simpa [G.overrideProfile_empty] using
          G.efce_num_zero_of_denom_zero hG hμ hD0.symm (β := fun _ => none) (by simp) σ v
      simp_rw [hzero_dev, hzero_fol]; simp
    · exact (div_le_div_iff_of_pos_right hDpos).mp (h i I a β hβ)
  · rintro ⟨hμ, h⟩
    exact ⟨hμ, fun i I a β hβ =>
      div_le_div_of_nonneg_right (h i I a β hβ) (G.efceDenom_nonneg hG hμ I a)⟩

/-- Unnormalized characterization of EFCCE (`eq:EFCCE`). -/
theorem EFG.isEFCCE_iff_unnormalized {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ) :
    G.IsEFCCE μ ↔ IsMixedStrategy μ ∧
      ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (β : G.PartialStrategy i),
        G.IsSubgameDev I β →
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
            (G.payoff v.1 i.1 : ℝ)) ≥
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun i I β hβ => ?_⟩
    rcases eq_or_lt_of_le (G.efcceDenom_nonneg hG hμ I) with hD0 | hDpos
    · have hzero_dev := G.efcce_num_zero_of_denom_zero hG hμ hD0.symm (fun J hJ => (hβ J).mp hJ)
      have hzero_fol : ∀ (σ : G.PureProfile) (v : Fin G.nodes.length),
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 = 0 := fun σ v => by
        simpa [G.overrideProfile_empty] using
          G.efcce_num_zero_of_denom_zero hG hμ hD0.symm (β := fun _ => none) (by simp) σ v
      simp_rw [hzero_dev, hzero_fol]; simp
    · exact (div_le_div_iff_of_pos_right hDpos).mp (h i I β hβ)
  · rintro ⟨hμ, h⟩
    exact ⟨hμ, fun i I β hβ =>
      div_le_div_of_nonneg_right (h i I β hβ) (G.efcceDenom_nonneg hG hμ I)⟩

/-- Unnormalized characterization of AFCE (`eq:AFCE`). -/
theorem EFG.isAFCE_iff_unnormalized {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ) :
    G.IsAFCE μ ↔ IsMixedStrategy μ ∧
      ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a a' : G.Actions i I),
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≥
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
            G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun i I a a' => ?_⟩
    rcases eq_or_lt_of_le (G.efceDenom_nonneg hG hμ I a) with hD0 | hDpos
    · have hzero_dev := G.efce_num_zero_of_denom_zero hG hμ hD0.symm (G.singleDev_subgame I a')
      have hzero_fol : ∀ (σ : G.PureProfile) (v : Fin G.nodes.length),
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 *
            G.indAction σ I a * G.indInfoSet I v.1 = 0 := fun σ v => by
        simpa [G.overrideProfile_empty] using
          G.efce_num_zero_of_denom_zero hG hμ hD0.symm (β := fun _ => none) (by simp) σ v
      simp_rw [hzero_dev, hzero_fol]; simp
    · exact (div_le_div_iff_of_pos_right hDpos).mp (h i I a a')
  · rintro ⟨hμ, h⟩
    exact ⟨hμ, fun i I a a' =>
      div_le_div_of_nonneg_right (h i I a a') (G.efceDenom_nonneg hG hμ I a)⟩

/-- Unnormalized characterization of AFCCE (`eq:AFCCE`). -/
theorem EFG.isAFCCE_iff_unnormalized {G : EFG} (hG : G.Valid) (μ : G.PureProfile → ℝ) :
    G.IsAFCCE μ ↔ IsMixedStrategy μ ∧
      ∀ (i : Fin G.numPlayers) (I : G.InfoSet i) (a' : G.Actions i I),
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
            (G.payoff v.1 i.1 : ℝ)) ≥
        (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
  constructor
  · rintro ⟨hμ, h⟩
    refine ⟨hμ, fun i I a' => ?_⟩
    rcases eq_or_lt_of_le (G.efcceDenom_nonneg hG hμ I) with hD0 | hDpos
    · have hzero_dev := G.efcce_num_zero_of_denom_zero hG hμ hD0.symm (G.singleDev_subgame I a')
      have hzero_fol : ∀ (σ : G.PureProfile) (v : Fin G.nodes.length),
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 = 0 := fun σ v => by
        simpa [G.overrideProfile_empty] using
          G.efcce_num_zero_of_denom_zero hG hμ hD0.symm (β := fun _ => none) (by simp) σ v
      simp_rw [hzero_dev, hzero_fol]; simp
    · exact (div_le_div_iff_of_pos_right hDpos).mp (h i I a')
  · rintro ⟨hμ, h⟩
    exact ⟨hμ, fun i I a' =>
      div_le_div_of_nonneg_right (h i I a') (G.efcceDenom_nonneg hG hμ I)⟩

/-! ### Equilibrium Inclusion Hierarchy -/

private theorem EFG.productPlan_factor {G : EFG}
    {s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ}
    (hs : ∀ i, IsMixedStrategy (s i))
    (i : Fin G.numPlayers) (α τ : G.PureStrategy i) :
    (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      (if σ i = α then G.productPlan s σ else 0) * (G.chanceReach v.1 : ℝ) *
        (G.payoff v.1 i.1 : ℝ) * G.indNode (G.updateProfile σ τ) v.1) =
    s i α * G.expPayoffDev (G.productPlan s) i τ := by
  classical
  have hsplit : ∀ f : G.PureProfile → ℝ,
      ∑ σ : G.PureProfile, f σ =
      ∑ γ : G.PureStrategy i, ∑ σ ∈ univ.filter (fun σ : G.PureProfile => σ i = γ), f σ :=
    fun f => (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) f).symm
  have hconst : ∀ (γ : G.PureStrategy i),
      (∑ σ ∈ univ.filter (fun σ : G.PureProfile => σ i = γ),
        ∑ v ∈ G.leaves, G.productPlan s σ * (G.chanceReach v.1 : ℝ) *
          (G.payoff v.1 i.1 : ℝ) * G.indNode (G.updateProfile σ τ) v.1) =
      s i γ * (∑ σ ∈ univ.filter (fun σ : G.PureProfile => σ i = α),
        ∑ v ∈ G.leaves, (∏ j ∈ univ.erase i, s j (σ j)) * (G.chanceReach v.1 : ℝ) *
          (G.payoff v.1 i.1 : ℝ) * G.indNode (G.updateProfile σ τ) v.1) := by
    intro γ
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun σ _ => G.updateProfile σ α) ?_ ?_ ?_ ?_
    · intro σ _; simp [EFG.updateProfile_eq]
    · intro σ₁ h₁ σ₂ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      funext j
      by_cases hji : j = i
      · subst hji; rw [h₁, h₂]
      · have := congrFun heq j
        simpa [EFG.updateProfile_eq, Function.update_of_ne hji] using this
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨G.updateProfile σ γ, by simp [EFG.updateProfile_eq], ?_⟩
      funext j
      by_cases hji : j = i
      · subst hji; rw [EFG.updateProfile_eq, Function.update_self, hσ]
      · simp [EFG.updateProfile_eq, Function.update_of_ne hji]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hupd : G.updateProfile (G.updateProfile σ α) τ = G.updateProfile σ τ := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [EFG.updateProfile_eq]
        · simp [EFG.updateProfile_eq, Function.update_of_ne hji]
      have hprod : G.productPlan s σ =
          s i γ * ∏ j ∈ univ.erase i, s j (G.updateProfile σ α j) := by
        simp only [EFG.productPlan_eq]
        rw [← Finset.mul_prod_erase univ (fun j => s j (σ j)) (mem_univ i), hσ]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [EFG.updateProfile_eq, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hupd, hprod]
      ring
  have hrhs : G.expPayoffDev (G.productPlan s) i τ =
      ∑ σ ∈ univ.filter (fun σ : G.PureProfile => σ i = α),
        ∑ v ∈ G.leaves, (∏ j ∈ univ.erase i, s j (σ j)) * (G.chanceReach v.1 : ℝ) *
          (G.payoff v.1 i.1 : ℝ) * G.indNode (G.updateProfile σ τ) v.1 := by
    simp only [EFG.expPayoffDev_eq]
    rw [hsplit]
    simp_rw [hconst, ← Finset.sum_mul, (hs i).sum_eq_one, one_mul]
  rw [hrhs, ← hconst α, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

/-- Every Nash equilibrium plan is an NFCE (`Nash ⊆ NFCE`). -/
theorem EFG.isNFCE_of_isNashPlan {G : EFG} {μ : G.PureProfile → ℝ}
    (h : G.IsNashPlan μ) : G.IsNFCE μ := by
  classical
  obtain ⟨s, ⟨hs, hne⟩, rfl⟩ := h
  rw [G.isNFCE_iff_unnormalized]
  refine ⟨G.isMixedStrategy_productPlan hs, fun i α β => ?_⟩
  have hfol : ∀ (γ : G.PureStrategy i),
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        (if σ i = γ then G.productPlan s σ else 0) * (G.chanceReach v.1 : ℝ) *
          (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1) =
      s i γ * G.expPayoffDev (G.productPlan s) i γ := by
    intro γ
    rw [← G.productPlan_factor hs i γ γ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ i = γ
    · have hupd : G.updateProfile σ γ = σ := by
        funext j
        by_cases hji : j = i
        · subst hji; rw [EFG.updateProfile_eq, Function.update_self, hσ]
        · simp [EFG.updateProfile_eq, Function.update_of_ne hji]
      simp [hσ, hupd]
    · simp [hσ]
  have hsum_eq : G.expPayoff (G.productPlan s) i =
      ∑ γ : G.PureStrategy i, s i γ * G.expPayoffDev (G.productPlan s) i γ := by
    symm
    simp_rw [← hfol]
    simp only [EFG.expPayoff_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (s := (univ : Finset (G.PureStrategy i))) (σ i)]
    · simp
    · intro γ _ hne'; simp [Ne.symm hne']
    · intro hnot; exact absurd (mem_univ _) hnot
  have hα_eq : s i α * G.expPayoffDev (G.productPlan s) i α =
      s i α * G.expPayoff (G.productPlan s) i := by
    have hdiff0 : ∑ γ : G.PureStrategy i,
        s i γ * (G.expPayoff (G.productPlan s) i - G.expPayoffDev (G.productPlan s) i γ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hs i).sum_eq_one, one_mul,
        ← hsum_eq, sub_self]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun γ _ =>
      mul_nonneg ((hs i).nonneg γ) (sub_nonneg.mpr (hne i γ))).mp hdiff0 α (mem_univ α)
    linarith
  rw [hfol α, G.productPlan_factor hs i α β, hα_eq]
  exact mul_le_mul_of_nonneg_left (hne i β) ((hs i).nonneg α)

private theorem EFG.indNode_override_eq_of_not_descendant {G : EFG} (hG : G.Valid)
    {i : Fin G.numPlayers} {I : G.InfoSet i} {β : G.PartialStrategy i}
    (hβ : ∀ J : G.InfoSet i, (β J).isSome → G.infoSetLe i I J)
    (σ : G.PureProfile) (v : Fin G.nodes.length)
    (hnd : G.descendantOfInfoSet i.1 I.1 v.1 = false) :
    G.indNode (G.overrideProfile σ β) v.1 = G.indNode σ v.1 := by
  classical
  have hnone_of_hist : ∀ p ∈ G.playerHistory i.1 v.1, ∀ (hJ : p.1 ∈ G.infoSetsList i.1),
      β ⟨p.1, hJ⟩ = none := by
    intro p hp hJ
    cases hb : β ⟨p.1, hJ⟩ with
    | none => rfl
    | some c =>
      exfalso
      have hle : G.infoSetLe i I ⟨p.1, hJ⟩ := hβ ⟨p.1, hJ⟩ (by simp [hb])
      simp only [EFG.playerHistory_eq] at hp
      rw [List.mem_filterMap] at hp
      obtain ⟨⟨w, b⟩, hw, hmatch⟩ := hp
      cases hnw : G.nodes[w]? with
      | none => simp [hnw] at hmatch
      | some ns =>
        cases ns with
        | leaf _ => simp [hnw] at hmatch
        | chance _ => simp [hnw] at hmatch
        | decision p' J' edges =>
          simp only [hnw] at hmatch
          split_ifs at hmatch with hp'
          obtain ⟨hJeq, _⟩ := Prod.mk.inj (Option.some.inj hmatch)
          have hwlt : w < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hw) v.2
          have hw_dec : G.isDecisionOf w i.1 p.1 = true := by
            simp [EFG.isDecisionOf_eq, hnw, hp', hJeq]
          obtain ⟨z, hz_w, hz_dec⟩ :=
            G.exists_infoSet_ancestor_of_infoSetLe hG hle (w := ⟨w, hwlt⟩) hw_dec
          have hw_v : w ∈ G.rootNodes v.1 :=
            List.mem_append_left _ (List.mem_map.mpr ⟨(w, b), hw, rfl⟩)
          obtain ⟨r1, hr1⟩ := G.rootPath_prefix_of_mem_rootNodes hw_v
          have hz_v : z ∈ G.rootNodes v.1 := by
            simp only [EFG.rootNodes_eq] at hz_w ⊢
            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hz_w ⊢
            rcases hz_w with ⟨⟨q, d⟩, hqd, rfl⟩ | rfl
            · exact Or.inl ⟨(q, d), hr1 ▸ List.mem_append_left _ hqd, rfl⟩
            · exact Or.inl ⟨(z, b), hw, rfl⟩
          have htrue : G.descendantOfInfoSet i.1 I.1 v.1 = true :=
            List.any_eq_true.mpr ⟨z, hz_v, hz_dec⟩
          rw [hnd] at htrue
          cases htrue
  have hiff : G.matchesNode (G.overrideProfile σ β) v.1 ↔ G.matchesNode σ v.1 := by
    constructor <;> intro hm j p hp hJ
    · by_cases hji : j = i
      · subst hji
        simpa [EFG.overrideProfile_eq, EFG.overrideStrategy_eq,
          hnone_of_hist p hp hJ] using hm j p hp hJ
      · simpa [EFG.overrideProfile_eq, Function.update_of_ne hji] using hm j p hp hJ
    · by_cases hji : j = i
      · subst hji
        simpa [EFG.overrideProfile_eq, EFG.overrideStrategy_eq,
          hnone_of_hist p hp hJ] using hm j p hp hJ
      · simpa [EFG.overrideProfile_eq, Function.update_of_ne hji] using hm j p hp hJ
  exact G.indNode_congr hiff

private theorem EFG.subgame_ineq_of_isNFCE {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (h : G.IsNFCE μ) (i : Fin G.numPlayers) (I : G.InfoSet i) (a : G.Actions i I)
    (β : G.PartialStrategy i) (hβ : ∀ J : G.InfoSet i, (β J).isSome → G.infoSetLe i I J) :
    (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
        G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) ≥
    (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) := by
  classical
  rw [G.isNFCE_iff_unnormalized] at h
  have hsum_α := Finset.sum_le_sum (s := univ.filter (fun α : G.PureStrategy i => α I = a))
    (fun α _ => h.2 i α (G.overrideStrategy α β))
  have hcollapse : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
      (∑ α ∈ univ.filter (fun α : G.PureStrategy i => α I = a),
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, (if σ i = α then μ σ else 0) * f σ v) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, μ σ * G.indAction σ I a * f σ v := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]
    by_cases hσ : σ i I = a
    · rw [Finset.sum_eq_single (σ i)]
      · simp [EFG.indAction_eq, hσ]
      · intro α _ hne; simp [Ne.symm hne]
      · intro hnot; simp [hσ] at hnot
    · have h0 : ∀ α ∈ univ.filter (fun α : G.PureStrategy i => α I = a), σ i ≠ α := by
        intro α hα heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        exact hσ (heq ▸ hα)
      rw [Finset.sum_eq_zero (fun α hα => by simp [h0 α hα])]
      simp [EFG.indAction_eq, hσ]
  have hlhs : (∑ α ∈ univ.filter (fun α : G.PureStrategy i => α I = a),
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          G.indNode σ v.1) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * G.indAction σ I a *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1) := by
    rw [← hcollapse]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun v _ => by ring
  have hrhs : (∑ α ∈ univ.filter (fun α : G.PureStrategy i => α I = a),
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
          G.indNode (G.updateProfile σ (G.overrideStrategy α β)) v.1) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * G.indAction σ I a *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (G.overrideProfile σ β) v.1) := by
    rw [← hcollapse]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun v _ => ?_
    by_cases hσ : σ i = α
    · subst hσ
      simp only [↓reduceIte]
      have : G.updateProfile σ (G.overrideStrategy (σ i) β) = G.overrideProfile σ β := rfl
      rw [this]; ring
    · simp [hσ]
  have hdiff : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
        G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) -
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * G.indAction σ I a *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1)) -
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * G.indAction σ I a *
          ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (G.overrideProfile σ β) v.1)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v _ => ?_
    cases hd : G.descendantOfInfoSet i.1 I.1 v.1 with
    | true => simp [EFG.indInfoSet_eq, hd]; ring
    | false =>
      simp [EFG.indInfoSet_eq, hd, G.indNode_override_eq_of_not_descendant hG hβ σ v hd]
  linarith

/-- Every NFCE is an EFCE (`NFCE ⊆ EFCE`). -/
theorem EFG.isEFCE_of_isNFCE {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (h : G.IsNFCE μ) : G.IsEFCE μ := by
  rw [G.isEFCE_iff_unnormalized hG]
  exact ⟨h.1, fun i I a β hβ =>
    G.subgame_ineq_of_isNFCE hG h i I a β (fun J hJ => (hβ J).mp hJ)⟩

/-- Every NFCE is an AFCE (`NFCE ⊆ AFCE`). -/
theorem EFG.isAFCE_of_isNFCE {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (h : G.IsNFCE μ) : G.IsAFCE μ := by
  rw [G.isAFCE_iff_unnormalized hG]
  exact ⟨h.1, fun i I a a' =>
    G.subgame_ineq_of_isNFCE hG h i I a (G.singleDev I a') (G.singleDev_subgame I a')⟩

/-- Every EFCE is an EFCCE (`EFCE ⊆ EFCCE`). -/
theorem EFG.isEFCCE_of_isEFCE {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (h : G.IsEFCE μ) : G.IsEFCCE μ := by
  classical
  rw [G.isEFCE_iff_unnormalized hG] at h
  rw [G.isEFCCE_iff_unnormalized hG]
  refine ⟨h.1, fun i I β hβ => ?_⟩
  have hsum := Finset.sum_le_sum (s := (univ : Finset (G.Actions i I)))
    (fun a _ => h.2 i I a β hβ)
  have hact_sum : ∀ σ : G.PureProfile, ∑ a : G.Actions i I, G.indAction σ I a = 1 := by
    intro σ
    rw [Finset.sum_eq_single (σ i I)]
    · simp [EFG.indAction_eq]
    · intro a _ hne; simp [EFG.indAction_eq, hne.symm]
    · intro hnot; exact absurd (mem_univ _) hnot
  have hcol : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
      (∑ a : G.Actions i I, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        f σ v * G.indAction σ I a) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, f σ v := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, hact_sum σ, mul_one]
  have hlhs : (∑ a : G.Actions i I, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
        G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ) := by
    rw [← hcol]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun v _ => by ring
  have hrhs : (∑ a : G.Actions i I, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ β) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) := by
    rw [← hcol]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun v _ => by ring
  linarith

/-- Every AFCE is an AFCCE (`AFCE ⊆ AFCCE`). -/
theorem EFG.isAFCCE_of_isAFCE {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (h : G.IsAFCE μ) : G.IsAFCCE μ := by
  classical
  rw [G.isAFCE_iff_unnormalized hG] at h
  rw [G.isAFCCE_iff_unnormalized hG]
  refine ⟨h.1, fun i I a' => ?_⟩
  have hsum := Finset.sum_le_sum (s := (univ : Finset (G.Actions i I)))
    (fun a _ => h.2 i I a a')
  have hact_sum : ∀ σ : G.PureProfile, ∑ a : G.Actions i I, G.indAction σ I a = 1 := by
    intro σ
    rw [Finset.sum_eq_single (σ i I)]
    · simp [EFG.indAction_eq]
    · intro a _ hne; simp [EFG.indAction_eq, hne.symm]
    · intro hnot; exact absurd (mem_univ _) hnot
  have hcol : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
      (∑ a : G.Actions i I, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        f σ v * G.indAction σ I a) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, f σ v := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, hact_sum σ, mul_one]
  have hlhs : (∑ a : G.Actions i I, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indAction σ I a *
        G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ) := by
    rw [← hcol]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun v _ => by ring
  have hrhs : (∑ a : G.Actions i I, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
        G.indAction σ I a * G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ (G.singleDev I a')) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) := by
    rw [← hcol]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun v _ => by ring
  linarith

/-- Every NFCE is an NFCCE (`NFCE ⊆ NFCCE`). -/
theorem EFG.isNFCCE_of_isNFCE {G : EFG} {μ : G.PureProfile → ℝ}
    (h : G.IsNFCE μ) : G.IsNFCCE μ := by
  classical
  rw [G.isNFCE_iff_unnormalized] at h
  refine ⟨h.1, fun i β => ?_⟩
  have hsum := Finset.sum_le_sum (s := (univ : Finset (G.PureStrategy i)))
    (fun α _ => h.2 i α β)
  have hcol : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
      (∑ α : G.PureStrategy i, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        (if σ i = α then μ σ else 0) * f σ v) =
      ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, μ σ * f σ v := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, Finset.sum_eq_single (s := (univ : Finset (G.PureStrategy i))) (σ i)]
    · simp
    · intro α _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (mem_univ _) hnot
  have hlhs : (∑ α : G.PureStrategy i, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
        G.indNode σ v.1) = G.expPayoff μ i := by
    simp only [EFG.expPayoff_eq]
    have h1 := hcol (fun σ v => (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      G.indNode σ v.1)
    calc _ = ∑ α : G.PureStrategy i, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          (if σ i = α then μ σ else 0) *
            ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1) := h1
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hrhs : (∑ α : G.PureStrategy i, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
      (if σ i = α then μ σ else 0) * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
        G.indNode (G.updateProfile σ β) v.1) = G.expPayoffDev μ i β := by
    simp only [EFG.expPayoffDev_eq]
    have h1 := hcol (fun σ v => (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
      G.indNode (G.updateProfile σ β) v.1)
    calc _ = ∑ α : G.PureStrategy i, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          (if σ i = α then μ σ else 0) *
            ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              G.indNode (G.updateProfile σ β) v.1) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * ((G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (G.updateProfile σ β) v.1) := h1
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Every non-root node in a valid tree has a parent. -/
theorem EFG.parent?_isSome_of_pos {G : EFG} (hT : G.TreeValid) {v : Fin G.nodes.length}
    (hv : 0 < v.1) : ∃ u a, G.parent? v.1 = some (u, a) := by
  have hsum := hT.2.2 v hv
  have hex : ∃ u ∈ List.range G.nodes.length,
      (match G.nodes[u]? with | some ns => ns.children.count v.1 | none => 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ((List.range G.nodes.length).map fun u =>
        match G.nodes[u]? with | some ns => ns.children.count v.1 | none => 0).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact hall u hu
    have hsum' : ((List.range G.nodes.length).map fun u =>
        match G.nodes[u]? with | some ns => ns.children.count v.1 | none => 0).sum = 1 := hsum
    omega
  obtain ⟨u, hu_mem, hne⟩ := hex
  have hult : u < G.nodes.length := List.mem_range.mp hu_mem
  rw [List.getElem?_eq_getElem hult] at hne
  have hv_mem : v.1 ∈ G.nodes[u].children := List.count_pos_iff.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨a, ha, hget⟩ := List.getElem_of_mem hv_mem
  refine ⟨u, a, ?_⟩
  have heq := G.parent?_eq_of_child hT (u := ⟨u, hult⟩) ha
  simpa [hget] using heq

/-- In a valid tree, `rootPath` is injective on valid node indices. -/
theorem EFG.rootPath_inj {G : EFG} (hT : G.TreeValid) {u v : Fin G.nodes.length}
    (h : G.rootPath u.1 = G.rootPath v.1) : u = v := by
  by_cases hu0 : u.1 = 0
  · by_cases hv0 : v.1 = 0
    · exact Fin.ext (hu0.trans hv0.symm)
    · obtain ⟨p, a, hp⟩ := G.parent?_isSome_of_pos hT (Nat.pos_of_ne_zero hv0)
      rw [hu0, G.rootPath_zero, G.rootPath_eq_of_parent hp] at h
      simp at h
  · by_cases hv0 : v.1 = 0
    · obtain ⟨p, a, hp⟩ := G.parent?_isSome_of_pos hT (Nat.pos_of_ne_zero hu0)
      rw [hv0, G.rootPath_zero, G.rootPath_eq_of_parent hp] at h
      simp at h
    · obtain ⟨pu, au, hpu⟩ := G.parent?_isSome_of_pos hT (Nat.pos_of_ne_zero hu0)
      obtain ⟨pv, av, hpv⟩ := G.parent?_isSome_of_pos hT (Nat.pos_of_ne_zero hv0)
      rw [G.rootPath_eq_of_parent hpu, G.rootPath_eq_of_parent hpv] at h
      have hlast : (pu, au) = (pv, av) := by
        have := congrArg List.getLast? h
        simpa using this
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlast
      obtain ⟨nsu, hnsu, _, hcu⟩ := G.parent?_edge hpu
      obtain ⟨nsv, hnsv, _, hcv⟩ := G.parent?_edge hpv
      rw [hnsu] at hnsv
      cases hnsv
      rw [hcu] at hcv
      exact Fin.ext (Option.some.inj hcv)

/-- In a valid tree, `rootPath u <+: rootPath v` iff `u ∈ rootNodes v`. -/
theorem EFG.rootPath_prefix_iff_mem_rootNodes {G : EFG} (hT : G.TreeValid)
    {u v : Fin G.nodes.length} :
    G.rootPath u.1 <+: G.rootPath v.1 ↔ u.1 ∈ G.rootNodes v.1 := by
  constructor
  · intro hpref
    induction hv_val : v.1 using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases hk0 : k = 0
      · have hv0 : v.1 = 0 := hv_val.trans hk0
        have hnil : G.rootPath u.1 = [] := by
          rw [hv0, G.rootPath_zero] at hpref
          exact List.prefix_nil.mp hpref
        have hu0 : u = v := G.rootPath_inj hT (hnil.trans (by rw [hv0, G.rootPath_zero]))
        rw [hu0]
        simp [EFG.rootNodes_eq, hv_val]
      · have hvpos : 0 < v.1 := by omega
        obtain ⟨p, a, hp⟩ := G.parent?_isSome_of_pos hT hvpos
        have hpk : p < k := hv_val ▸ G.parent?_lt hp
        have hpn : p < G.nodes.length := lt_trans (G.parent?_lt hp) v.2
        rw [G.rootPath_eq_of_parent hp] at hpref
        have hlen := List.IsPrefix.length_le hpref
        rw [List.length_append, List.length_singleton] at hlen
        by_cases heq_len : (G.rootPath u.1).length = (G.rootPath p).length + 1
        · obtain ⟨t, ht⟩ := hpref
          have ht0 : t = [] := by
            have := congrArg List.length ht
            rw [List.length_append, List.length_append, List.length_singleton] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          rw [ht0, List.append_nil] at ht
          have huv : u = v := G.rootPath_inj hT (ht.trans (G.rootPath_eq_of_parent hp).symm)
          rw [huv]
          simp [EFG.rootNodes_eq, hv_val]
        · have hpref_p : G.rootPath u.1 <+: G.rootPath p := by
            obtain ⟨t, ht⟩ := hpref
            cases htrev : t.reverse with
            | nil =>
              have ht0 : t = [] := List.reverse_eq_nil_iff.mp htrev
              rw [ht0, List.append_nil] at ht
              have := congrArg List.length ht
              rw [List.length_append, List.length_singleton] at this
              omega
            | cons last init =>
              have htsplit : t = init.reverse ++ [last] := by
                have := congrArg List.reverse htrev
                simpa using this
              rw [htsplit, ← List.append_assoc] at ht
              exact ⟨init.reverse, List.append_inj_left' ht (by simp)⟩
          have hu_p := ih p hpk (v := ⟨p, hpn⟩) hpref_p rfl
          simp only [EFG.rootNodes_eq] at hu_p ⊢
          rw [← hv_val, G.rootPath_eq_of_parent hp, List.map_append, List.map_singleton]
          simp only [List.mem_append, List.mem_singleton] at hu_p ⊢
          rcases hu_p with h1 | rfl
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr rfl)
  · exact G.rootPath_prefix_of_mem_rootNodes

/-- Every node in a valid tree has the root `0` as an ancestor. -/
theorem EFG.zero_mem_rootNodes {G : EFG} (hT : G.TreeValid) (v : Fin G.nodes.length) :
    0 ∈ G.rootNodes v.1 := by
  have h0 : 0 < G.nodes.length := List.length_pos_of_ne_nil hT.1
  rw [← G.rootPath_prefix_iff_mem_rootNodes hT (u := ⟨0, h0⟩)]
  rw [G.rootPath_zero]
  exact List.nil_prefix

/-- Every EFCCE is an NFCCE (`EFCCE ⊆ NFCCE`). -/
theorem EFG.isNFCCE_of_isEFCCE {G : EFG} (hG : G.Valid) {μ : G.PureProfile → ℝ}
    (h : G.IsEFCCE μ) : G.IsNFCCE μ := by
  classical
  rw [G.isEFCCE_iff_unnormalized hG] at h
  refine ⟨h.1, fun i β => ?_⟩
  let roots : Finset (G.InfoSet i) := univ.filter fun I =>
    ∃ u : Fin G.nodes.length, G.isDecisionOf u.1 i.1 I.1 = true ∧ G.playerHistory i.1 u.1 = []
  have hsub : ∀ I ∈ roots,
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ)) ≥
      (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.updateProfile σ β) v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ)) := by
    intro I hI
    let βI : G.PartialStrategy i := fun J => if G.infoSetLe i I J then some (β J) else none
    have hβI : G.IsSubgameDev I βI := fun J => by
      simp only [βI]; split_ifs with hle <;> simp [hle]
    have hineq := h.2 i I βI hβI
    have heq_ind : ∀ (σ : G.PureProfile) (v : Fin G.nodes.length),
        G.descendantOfInfoSet i.1 I.1 v.1 = true →
        G.indNode (G.overrideProfile σ βI) v.1 = G.indNode (G.updateProfile σ β) v.1 := by
      intro σ v hdesc
      simp only [EFG.descendantOfInfoSet_eq] at hdesc
      rw [List.any_eq_true] at hdesc
      obtain ⟨u, hu_v, hu_dec⟩ := hdesc
      have hult : u < G.nodes.length := G.rootNodes_mem_lt hu_v
      have hu_hist : G.playerHistory i.1 u = [] := by
        simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hI
        obtain ⟨u₀, hu₀_dec, hu₀_nil⟩ := hI
        obtain ⟨eu, hnu⟩ := (G.isDecisionOf_iff_exists (u := ⟨u, hult⟩)).mp hu_dec
        obtain ⟨eu₀, hnu₀⟩ := G.isDecisionOf_iff_exists.mp hu₀_dec
        rw [hG.2.2.2 ⟨u, hult⟩ u₀ i.1 I.1 eu eu₀ hnu hnu₀, hu₀_nil]
      have hle_of_hist : ∀ p ∈ G.playerHistory i.1 v.1, ∀ (hJ : p.1 ∈ G.infoSetsList i.1),
          G.infoSetLe i I ⟨p.1, hJ⟩ := by
        intro p hp hJ
        simp only [EFG.playerHistory_eq] at hp
        rw [List.mem_filterMap] at hp
        obtain ⟨⟨w, b⟩, hw, hmatch⟩ := hp
        cases hnw : G.nodes[w]? with
        | none => simp [hnw] at hmatch
        | some ns =>
          cases ns with
          | leaf _ => simp [hnw] at hmatch
          | chance _ => simp [hnw] at hmatch
          | decision p' J' edges =>
            simp only [hnw] at hmatch
            split_ifs at hmatch with hp'
            obtain ⟨hJeq, _⟩ := Prod.mk.inj (Option.some.inj hmatch)
            have hwlt : w < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hw) v.2
            have hw_v : w ∈ G.rootNodes v.1 :=
              List.mem_append_left _ (List.mem_map.mpr ⟨(w, b), hw, rfl⟩)
            have hcomp := List.prefix_or_prefix_of_prefix
              (G.rootPath_prefix_of_mem_rootNodes hu_v)
              (G.rootPath_prefix_of_mem_rootNodes hw_v)
            have hu_le_w : u ∈ G.rootNodes w := by
              rcases hcomp with h1 | h2
              · exact (G.rootPath_prefix_iff_mem_rootNodes hG.1 (u := ⟨u, hult⟩)
                  (v := ⟨w, hwlt⟩)).mp h1
              · have hw_u : w ∈ G.rootNodes u :=
                  (G.rootPath_prefix_iff_mem_rootNodes hG.1 (u := ⟨w, hwlt⟩)
                    (v := ⟨u, hult⟩)).mp h2
                by_cases hwu : w = u
                · subst hwu; simp [EFG.rootNodes_eq]
                · exfalso
                  simp only [EFG.rootNodes_eq] at hw_u
                  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hw_u
                  rcases hw_u with ⟨⟨x, c⟩, hxc, rfl⟩ | heq
                  · have hmem : (J', c) ∈ G.playerHistory i.1 u :=
                      List.mem_filterMap.mpr ⟨(x, c), hxc, by simp [hnw, hp']⟩
                    rw [hu_hist] at hmem
                    exact List.not_mem_nil hmem
                  · exact hwu heq
            exact ⟨⟨u, hult⟩, ⟨w, hwlt⟩, hu_dec,
              by simp [EFG.isDecisionOf_eq, hnw, hp', hJeq], decide_eq_true hu_le_w⟩
      have hiff : G.matchesNode (G.overrideProfile σ βI) v.1 ↔
          G.matchesNode (G.updateProfile σ β) v.1 := by
        constructor <;> intro hm j p hp hJ
        · by_cases hji : j = i
          · subst hji
            simpa [EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.updateProfile_eq, βI,
              hle_of_hist p hp hJ] using hm j p hp hJ
          · simpa [EFG.overrideProfile_eq, EFG.updateProfile_eq, Function.update_of_ne hji] using
              hm j p hp hJ
        · by_cases hji : j = i
          · subst hji
            simpa [EFG.overrideProfile_eq, EFG.overrideStrategy_eq, EFG.updateProfile_eq, βI,
              hle_of_hist p hp hJ] using hm j p hp hJ
          · simpa [EFG.overrideProfile_eq, EFG.updateProfile_eq, Function.update_of_ne hji] using
              hm j p hp hJ
      exact G.indNode_congr hiff
    have hrhs_eq : (∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.overrideProfile σ βI) v.1 *
          G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ)) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.updateProfile σ β) v.1 *
            G.indInfoSet I v.1 * (G.payoff v.1 i.1 : ℝ) := by
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v _ => ?_
      cases hd : G.descendantOfInfoSet i.1 I.1 v.1 with
      | true => simp [EFG.indInfoSet_eq, hd, heq_ind σ v hd]
      | false => simp [EFG.indInfoSet_eq, hd]
    linarith
  have hrootPath_split : ∀ (v : Fin G.nodes.length) (l₁ : List (ℕ × ℕ)) (x : ℕ × ℕ)
      (l₂ : List (ℕ × ℕ)), G.rootPath v.1 = l₁ ++ x :: l₂ → G.rootPath x.1 = l₁ := by
    intro v
    induction hv_val : v.1 using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      intro l₁ x l₂ hsplit
      rw [← hv_val] at hsplit
      by_cases hk0 : k = 0
      · have hv0 : v.1 = 0 := hv_val.trans hk0
        rw [hv0, G.rootPath_zero] at hsplit
        exact False.elim (by cases l₁ <;> simp at hsplit)
      · have hvpos : 0 < v.1 := by omega
        obtain ⟨p, a, hp⟩ := G.parent?_isSome_of_pos hG.1 hvpos
        have hpk : p < k := hv_val ▸ G.parent?_lt hp
        have hpn : p < G.nodes.length := lt_trans (G.parent?_lt hp) v.2
        rw [G.rootPath_eq_of_parent hp] at hsplit
        cases hrev : l₂.reverse with
        | nil =>
          have hl2 : l₂ = [] := List.reverse_eq_nil_iff.mp hrev
          rw [hl2] at hsplit
          have heq := List.append_inj_left' hsplit (by simp)
          have hlast := congrArg List.getLast? hsplit
          simp only [List.getLast?_append_of_ne_nil _ (by simp : [(p, a)] ≠ []),
            List.getLast?_singleton, List.getLast?_append_of_ne_nil _ (by simp : [x] ≠ [])] at hlast
          have hx : x = (p, a) := Option.some.inj hlast.symm
          rw [hx, heq]
        | cons last init =>
          have hl2 : l₂ = init.reverse ++ [last] := by
            have := congrArg List.reverse hrev
            simpa using this
          rw [hl2, show l₁ ++ x :: (init.reverse ++ [last]) =
            (l₁ ++ x :: init.reverse) ++ [last] by simp] at hsplit
          have hpre := List.append_inj_left' hsplit (by simp)
          exact ih p hpk ⟨p, hpn⟩ rfl l₁ x init.reverse hpre
  have hsum_roots_leaf : ∀ v ∈ G.leaves,
      (G.playerHistory i.1 v.1 = [] ∧ ∀ I ∈ roots, G.indInfoSet I v.1 = 0) ∨
      (∑ I ∈ roots, G.indInfoSet I v.1 = 1) := by
    intro v hv
    have hnot_dec : ∀ I : G.InfoSet i, G.isDecisionOf v.1 i.1 I.1 = false := by
      intro I
      have hleaf : G.isLeaf v.1 = true := (Finset.mem_filter.mp hv).2
      simp only [EFG.isLeaf_eq] at hleaf
      rw [List.getElem?_eq_getElem v.2] at hleaf
      simp only [EFG.isDecisionOf_eq]
      rw [List.getElem?_eq_getElem v.2]
      cases hnv : G.nodes[v.1] with
      | leaf _ => rfl
      | chance _ => simp [hnv] at hleaf
      | decision _ _ _ => simp [hnv] at hleaf
    cases hhist : G.playerHistory i.1 v.1 with
    | nil =>
      left
      refine ⟨rfl, fun I _ => ?_⟩
      suffices hfalse : G.descendantOfInfoSet i.1 I.1 v.1 =
        false by simp [EFG.indInfoSet_eq, hfalse]
      by_contra hne
      have htrue : G.descendantOfInfoSet i.1 I.1 v.1 = true := Bool.eq_true_of_not_eq_false hne
      simp only [EFG.descendantOfInfoSet_eq] at htrue
      rw [List.any_eq_true] at htrue
      obtain ⟨u, hu_v, hu_dec⟩ := htrue
      simp only [EFG.rootNodes_eq] at hu_v
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu_v
      rcases hu_v with ⟨⟨w, a⟩, hw, rfl⟩ | rfl
      · have hmem : (I.1, a) ∈ G.playerHistory i.1 v.1 := by
          simp only [EFG.playerHistory_eq]
          refine List.mem_filterMap.mpr ⟨(w, a), hw, ?_⟩
          have hwlt : w < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hw) v.2
          obtain ⟨ew, hnw⟩ := (G.isDecisionOf_iff_exists (u := ⟨w, hwlt⟩)).mp hu_dec
          have hnw' : G.nodes[w] = .decision i.1 I.1 ew := hnw
          dsimp only
          rw [List.getElem?_eq_getElem hwlt, hnw']; simp
        rw [hhist] at hmem
        exact List.not_mem_nil hmem
      · rw [hnot_dec I] at hu_dec
        cases hu_dec
    | cons p ps =>
      right
      -- Obtain the first decision node (w, a) of player i on rootPath v
      have hex_first : ∃ l₁ w a l₂, G.rootPath v.1 = l₁ ++ (w, a) :: l₂ ∧
          (∀ x ∈ l₁, match G.nodes[x.1]? with
            | some (NodeSpec.decision p' _ _) => p' ≠ i.1
            | _ => True) ∧
          ∃ edges, G.nodes[w]? = some (NodeSpec.decision i.1 p.1 edges) := by
        have hf : ∀ (L : List (ℕ × ℕ)),
            (L.filterMap fun (u, a) =>
              match G.nodes[u]? with
              | some (NodeSpec.decision p' I _) => if p' = i.1 then some (I, a) else none
              | _ => none) = p :: ps →
            ∃ l₁ w a l₂, L = l₁ ++ (w, a) :: l₂ ∧
              (∀ x ∈ l₁, match G.nodes[x.1]? with
                | some (NodeSpec.decision p' _ _) => p' ≠ i.1
                | _ => True) ∧
              ∃ edges, G.nodes[w]? = some (NodeSpec.decision i.1 p.1 edges) := by
          intro L
          induction L with
          | nil => intro h; simp at h
          | cons hd tl ih =>
            intro hL
            rcases hd with ⟨u, a⟩
            simp only [List.filterMap_cons] at hL
            cases hnu : G.nodes[u]? with
            | none =>
              simp only [hnu] at hL
              obtain ⟨l₁, w, b, l₂, htl, hnone, hex⟩ := ih hL
              refine ⟨(u, a) :: l₁, w, b, l₂, by simp [htl], fun x hx => ?_, hex⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · dsimp only; simp [hnu]
              · exact hnone x hx'
            | some ns =>
              cases ns with
              | leaf _ =>
                simp only [hnu] at hL
                obtain ⟨l₁, w, b, l₂, htl, hnone, hex⟩ := ih hL
                refine ⟨(u, a) :: l₁, w, b, l₂, by simp [htl], fun x hx => ?_, hex⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · dsimp only; simp [hnu]
                · exact hnone x hx'
              | chance _ =>
                simp only [hnu] at hL
                obtain ⟨l₁, w, b, l₂, htl, hnone, hex⟩ := ih hL
                refine ⟨(u, a) :: l₁, w, b, l₂, by simp [htl], fun x hx => ?_, hex⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · dsimp only; simp [hnu]
                · exact hnone x hx'
              | decision p' I' edges =>
                simp only [hnu] at hL
                by_cases hp' : p' = i.1
                · subst hp'
                  simp only [↓reduceIte, List.cons.injEq] at hL
                  rcases hL with ⟨hp_eq, -⟩
                  refine ⟨[], u, a, tl, rfl, fun _ hx => False.elim (List.not_mem_nil hx),
                    edges, ?_⟩
                  rw [← hp_eq]
                  exact hnu
                · simp only [hp', ↓reduceIte] at hL
                  obtain ⟨l₁, w, b, l₂, htl, hnone, hex⟩ := ih hL
                  refine ⟨(u, a) :: l₁, w, b, l₂, by simp [htl], fun x hx => ?_, hex⟩
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · dsimp only; simp [hnu, hp']
                  · exact hnone x hx'
        exact hf (G.rootPath v.1) hhist
      obtain ⟨l₁, w, a, l₂, hsplit, hnone, edges, hnw⟩ := hex_first
      have hw_mem : (w, a) ∈ G.rootPath v.1 := by rw [hsplit]; simp
      have hwlt : w < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hw_mem) v.2
      have hgetw : G.nodes[w] = .decision i.1 p.1 edges := by
        rw [List.getElem?_eq_getElem hwlt] at hnw
        exact Option.some.inj hnw
      have hI0_mem : p.1 ∈ G.infoSetsList i.1 :=
        (G.mem_infoSetsList_iff i.1 p.1).mpr ⟨⟨w, hwlt⟩, edges, hgetw⟩
      let I0 : G.InfoSet i := ⟨p.1, hI0_mem⟩
      have hw_hist : G.playerHistory i.1 w = [] := by
        simp only [EFG.playerHistory_eq]
        rw [hrootPath_split v l₁ (w, a) l₂ hsplit]
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        have hx' := hnone x hx
        rcases x with ⟨u, b⟩
        dsimp only
        cases hnx : G.nodes[u]? with
        | none => rfl
        | some ns =>
          cases ns with
          | leaf _ => rfl
          | chance _ => rfl
          | decision p' I' _ =>
            simp only [hnx] at hx'
            simp [hx']
      have hI0_root : I0 ∈ roots := by
        simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨w, hwlt⟩, by simp [EFG.isDecisionOf_eq, hnw, I0], hw_hist⟩
      have hI0_desc : G.descendantOfInfoSet i.1 I0.1 v.1 = true := by
        simp only [EFG.descendantOfInfoSet_eq]
        rw [List.any_eq_true]
        exact ⟨w, List.mem_append_left _ (List.mem_map.mpr ⟨(w, a), hw_mem, rfl⟩),
          by simp [EFG.isDecisionOf_eq, hnw, I0]⟩
      rw [Finset.sum_eq_single I0]
      · simp [EFG.indInfoSet_eq, hI0_desc]
      · intro J hJ hJne
        suffices hfalse : G.descendantOfInfoSet i.1 J.1 v.1 =
          false by simp [EFG.indInfoSet_eq, hfalse]
        by_contra hne
        have htrue : G.descendantOfInfoSet i.1 J.1 v.1 = true := Bool.eq_true_of_not_eq_false hne
        simp only [EFG.descendantOfInfoSet_eq] at htrue
        rw [List.any_eq_true] at htrue
        obtain ⟨u, hu_v, hu_dec⟩ := htrue
        simp only [EFG.rootNodes_eq] at hu_v
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hu_v
        rcases hu_v with ⟨⟨u', b⟩, hub, rfl⟩ | rfl
        · have hult : u' < G.nodes.length := lt_trans (G.lt_of_mem_rootPath hub) v.2
          obtain ⟨eu', hnu'⟩ := (G.isDecisionOf_iff_exists (u := ⟨u', hult⟩)).mp hu_dec
          have hnu'' : G.nodes[u'] = .decision i.1 J.1 eu' := hnu'
          have hu'_hist : G.playerHistory i.1 u' = [] := by
            simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
            obtain ⟨u₀, hu₀_dec, hu₀_nil⟩ := hJ
            obtain ⟨eu₀, hnu₀⟩ := G.isDecisionOf_iff_exists.mp hu₀_dec
            rw [hG.2.2.2 ⟨u', hult⟩ u₀ i.1 J.1 eu' eu₀ hnu' hnu₀, hu₀_nil]
          rw [hsplit, List.mem_append, List.mem_cons] at hub
          rcases hub with h_in_l1 | h_eq | h_in_l2
          · have hx' := hnone (u', b) h_in_l1
            rw [List.getElem?_eq_getElem hult, hnu''] at hx'
            exact hx' rfl
          · obtain ⟨rfl, _⟩ := Prod.mk.inj h_eq
            rw [hgetw] at hnu''
            exact hJne (Subtype.ext (NodeSpec.decision.inj hnu'').2.1.symm)
          · obtain ⟨l2a, l2b, hl2⟩ := List.append_of_mem h_in_l2
            have hru' : G.rootPath u' = (l₁ ++ (w, a) :: l2a) :=
              hrootPath_split v (l₁ ++ (w, a) :: l2a) (u', b) l2b (by simp [hsplit, hl2])
            have hw_in_u' : (I0.1, a) ∈ G.playerHistory i.1 u' := by
              simp only [EFG.playerHistory_eq]
              rw [hru']
              exact List.mem_filterMap.mpr ⟨(w, a), by simp, by simp [hnw, I0]⟩
            rw [hu'_hist] at hw_in_u'
            exact List.not_mem_nil hw_in_u'
        · rw [hnot_dec J] at hu_dec
          cases hu_dec
      · intro hnot; exact absurd hI0_root hnot
  have hsum_ineq := Finset.sum_le_sum fun I hI => hsub I hI
  have hdiff_eq : G.expPayoff μ i - G.expPayoffDev μ i β =
      (∑ I ∈ roots, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ)) -
      (∑ I ∈ roots, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.updateProfile σ β) v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ)) := by
    simp only [EFG.expPayoff_eq, EFG.expPayoffDev_eq]
    have hswap : ∀ (f : G.PureProfile → Fin G.nodes.length → ℝ),
        (∑ I ∈ roots, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, f σ v * G.indInfoSet I v.1) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves, f σ v * ∑ I ∈ roots, G.indInfoSet I v.1 := by
      intro f
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hL : (∑ I ∈ roots, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode σ v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ)) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          (μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) * G.indNode σ v.1) *
            ∑ I ∈ roots, G.indInfoSet I v.1 := by
      rw [← hswap]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun v _ => by ring
    have hR : (∑ I ∈ roots, ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
        μ σ * (G.chanceReach v.1 : ℝ) * G.indNode (G.updateProfile σ β) v.1 * G.indInfoSet I v.1 *
          (G.payoff v.1 i.1 : ℝ)) =
        ∑ σ : G.PureProfile, ∑ v ∈ G.leaves,
          (μ σ * (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            G.indNode (G.updateProfile σ β) v.1) *
            ∑ I ∈ roots, G.indInfoSet I v.1 := by
      rw [← hswap]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun v _ => by ring
    rw [hL, hR]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun v hv => ?_
    rcases hsum_roots_leaf v hv with ⟨hhist0, hzeros⟩ | hsum1
    · have hsum0 : ∑ I ∈ roots, G.indInfoSet I v.1 = 0 := Finset.sum_eq_zero hzeros
      have hind_eq : G.indNode (G.updateProfile σ β) v.1 = G.indNode σ v.1 := by
        have hiff : G.matchesNode (G.updateProfile σ β) v.1 ↔ G.matchesNode σ v.1 := by
          constructor <;> intro hm j p hp hJ
          · by_cases hji : j = i
            · subst hji; rw [hhist0] at hp; exact False.elim (List.not_mem_nil hp)
            · simpa [EFG.updateProfile_eq, Function.update_of_ne hji] using hm j p hp hJ
          · by_cases hji : j = i
            · subst hji; rw [hhist0] at hp; exact False.elim (List.not_mem_nil hp)
            · simpa [EFG.updateProfile_eq, Function.update_of_ne hji] using hm j p hp hJ
        exact G.indNode_congr hiff
      rw [hsum0, hind_eq]; ring
    · rw [hsum1]; ring
  linarith

end Papers.arxiv_2507_11509
