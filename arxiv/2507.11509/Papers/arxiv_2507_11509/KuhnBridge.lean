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

public import Papers.arxiv_2507_11509.LPSystemsBase

/-!
# Behavioral Strategies, Kuhn's Theorem, and DP Characterization of Nash Equilibria

This module connects mixed-strategy Nash equilibria in finite perfect-recall extensive-form games
to polynomial-size behavioral-strategy + dynamic-programming (Bellman) systems for Proposition 1
(`theo:Nash-ExistRCom`):

1. **Behavioral strategies and realization weights**: `EFG.BehaviorStrategy`,
   `EFG.IsBehaviorStrategy`, `EFG.behaviorToMixed`, `EFG.behaviorHistReach`, and
   `EFG.behaviorReach`.
2. **Product-plan factorization**: `EFG.sum_behaviorToMixed_matchesHistory` and
   `EFG.sum_productPlan_indHistoryTuple`.
3. **Kuhn's theorem for perfect-recall EFGs**: `EFG.exists_behavior_realization_equiv` shows that
   every mixed strategy of a player in a valid (perfect-recall) EFG is realization-equivalent to a
   behavioral strategy.
4. **Behavioral + DP characterization of Nash equilibria**:
   `EFGInstance.hasNashEquilibrium_iff_exists_behavior_dp` reduces `NashThreshold` to a polynomial
   system of real inequalities in behavioral probabilities `b_{i,I,a}` and Bellman variables
   `θ_{i,I}`.
-/

public section

namespace Papers.arxiv_2507_11509

open Finset Cslib.GameTheory

/-- A behavioral strategy for player `i` assigns a real weight to every action at every
information set of player `i`. -/
abbrev EFG.BehaviorStrategy (G : EFG) (i : Fin G.numPlayers) : Type :=
  ∀ I : G.InfoSet i, G.Actions i I → ℝ

/-- A behavioral strategy is valid if it defines a probability distribution over actions at every
information set of player `i`. -/
@[expose] def EFG.IsBehaviorStrategy (G : EFG) (i : Fin G.numPlayers)
    (b : G.BehaviorStrategy i) : Prop :=
  ∀ I : G.InfoSet i, (∀ a : G.Actions i I, 0 ≤ b I a) ∧ (∑ a : G.Actions i I, b I a = 1)

/-- The mixed strategy induced by a behavioral strategy via independent sampling across information
sets. -/
@[expose] def EFG.behaviorToMixed (G : EFG) {i : Fin G.numPlayers}
    (b : G.BehaviorStrategy i) : G.PureStrategy i → ℝ :=
  fun α => ∏ I : G.InfoSet i, b I (α I)

/-- Product of behavioral action probabilities along a player-`i` history `h`. -/
@[expose] def EFG.behaviorHistReach (G : EFG) {i : Fin G.numPlayers}
    (b : G.BehaviorStrategy i) (h : List (ℕ × ℕ)) : ℝ :=
  (h.map fun ia =>
    if hi : ia.1 ∈ G.infoSetsList i.1 ∧ ia.2 < G.arity i.1 ia.1 then
      b ⟨ia.1, hi.1⟩ ⟨ia.2, hi.2⟩
    else 0).prod

/-- Player `i`'s behavioral realization probability of reaching node `v`. -/
@[expose] def EFG.behaviorReach (G : EFG) {i : Fin G.numPlayers}
    (b : G.BehaviorStrategy i) (v : ℕ) : ℝ :=
  G.behaviorHistReach b (G.playerHistory i.1 v)

/-- Decidable indicator `1` if pure strategy `α` of player `i` matches history `h`, else `0`. -/
@[expose] def EFG.indPlayerHist (G : EFG) {i : Fin G.numPlayers}
    (α : G.PureStrategy i) (h : List (ℕ × ℕ)) : ℝ :=
  if h.all (fun p =>
      if hp : p.1 ∈ G.infoSetsList i.1 then decide ((α ⟨p.1, hp⟩).1 = p.2) else true) then
    1
  else 0

theorem EFG.indPlayerHist_eq_one_iff {G : EFG} {i : Fin G.numPlayers}
    (α : G.PureStrategy i) (h : List (ℕ × ℕ)) :
    G.indPlayerHist α h = 1 ↔ G.matchesHistory α h := by
  unfold EFG.indPlayerHist; simp only [EFG.matchesHistory_iff]
  by_cases hb : h.all (fun p =>
      if hp : p.1 ∈ G.infoSetsList i.1 then decide ((α ⟨p.1, hp⟩).1 = p.2) else true) = true
  · simp only [hb, ↓reduceIte, true_iff]
    intro p hp hJ
    have hmem := List.all_eq_true.mp hb p hp
    simp only [hJ, ↓reduceDIte, decide_eq_true_eq] at hmem
    exact hmem
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_iff]
    intro hm
    apply hb
    rw [List.all_eq_true]
    intro p hp
    by_cases hJ : p.1 ∈ G.infoSetsList i.1
    · simp only [hJ, ↓reduceDIte, decide_eq_true_eq]
      exact hm p hp hJ
    · simp [hJ]

theorem EFG.indPlayerHist_eq_ite {G : EFG} {i : Fin G.numPlayers}
    (α : G.PureStrategy i) (h : List (ℕ × ℕ)) [Decidable (G.matchesHistory α h)] :
    G.indPlayerHist α h = if G.matchesHistory α h then 1 else 0 := by
  by_cases hm : G.matchesHistory α h
  · simp only [hm, ↓reduceIte]
    exact (G.indPlayerHist_eq_one_iff α h).mpr hm
  · simp only [hm, ↓reduceIte]
    have hne : G.indPlayerHist α h ≠ 1 := fun h1 => hm ((G.indPlayerHist_eq_one_iff α h).mp h1)
    unfold EFG.indPlayerHist at hne ⊢
    split_ifs at hne ⊢
    · exact absurd rfl hne
    · rfl

theorem EFG.behaviorHistReach_nil (G : EFG) {i : Fin G.numPlayers} (b : G.BehaviorStrategy i) :
    G.behaviorHistReach b [] = 1 := rfl

theorem EFG.behaviorHistReach_append (G : EFG) {i : Fin G.numPlayers} (b : G.BehaviorStrategy i)
    (h₁ h₂ : List (ℕ × ℕ)) :
    G.behaviorHistReach b (h₁ ++ h₂) = G.behaviorHistReach b h₁ * G.behaviorHistReach b h₂ := by
  simp [EFG.behaviorHistReach]

theorem EFG.behaviorToMixed_isMixed {G : EFG} {i : Fin G.numPlayers}
    {b : G.BehaviorStrategy i} (hb : G.IsBehaviorStrategy i b) :
    IsMixedStrategy (G.behaviorToMixed b) := by
  refine isMixedStrategy_iff.mpr ⟨fun α => Finset.prod_nonneg fun I _ => (hb I).1 (α I), ?_⟩
  unfold EFG.behaviorToMixed
  rw [← Fintype.prod_sum (fun (I : G.InfoSet i) (a : G.Actions i I) => b I a)]
  exact Finset.prod_eq_one fun I _ => (hb I).2

private theorem eq_of_mem_of_nodup_fst {α β : Type*} {l : List (α × β)}
    (hnd : (l.map Prod.fst).Nodup) {a : α} {b₁ b₂ : β}
    (h₁ : (a, b₁) ∈ l) (h₂ : (a, b₂) ∈ l) : b₁ = b₂ := by
  induction l with
  | nil => simp at h₁
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with h2 | h₂'
    · exact (Prod.mk.inj h2).2.symm
    · exact absurd (List.mem_map.mpr ⟨(a, b₂), h₂', rfl⟩) hnd.1
    · cases h2
      exact absurd (List.mem_map.mpr ⟨(a, b₁), h₁', rfl⟩) hnd.1
    · exact ih hnd.2 h₁' h₂'

private theorem EFG.prod_infoSet_ite_eq_behaviorHistReach {G : EFG} {i : Fin G.numPlayers}
    (b : G.BehaviorStrategy i) (h : List (ℕ × ℕ))
    (hnd : (h.map Prod.fst).Nodup)
    (hmem : ∀ p ∈ h, p.1 ∈ G.infoSetsList i.1 ∧ p.2 < G.arity i.1 p.1)
    [∀ I : G.InfoSet i, Decidable (∃ a, (I.1, a) ∈ h)] :
    (∏ I : G.InfoSet i,
      if hI : ∃ a, (I.1, a) ∈ h then
        b I ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩
      else 1) = G.behaviorHistReach b h := by
  classical
  have hdec : (∏ I : G.InfoSet i,
      if hI : ∃ a, (I.1, a) ∈ h then
        b I ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩
      else 1) =
      ∏ I : G.InfoSet i,
        @dite ℝ (∃ a, (I.1, a) ∈ h) (Classical.propDecidable _)
          (fun hI => b I ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩)
          (fun _ => 1) := by
    refine Finset.prod_congr rfl fun I _ => ?_
    by_cases hI : ∃ a, (I.1, a) ∈ h <;> simp [hI]
  rw [hdec]
  clear hdec ‹∀ I : G.InfoSet i, Decidable (∃ a, (I.1, a) ∈ h)›
  induction h with
  | nil =>
    simp [EFG.behaviorHistReach]
  | cons p tl ih =>
    rcases p with ⟨J, a⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have hJa : J ∈ G.infoSetsList i.1 ∧ a < G.arity i.1 J := hmem (J, a) (List.mem_cons_self ..)
    have htl : ∀ q ∈ tl, q.1 ∈ G.infoSetsList i.1 ∧ q.2 < G.arity i.1 q.1 :=
      fun q hq => hmem q (List.mem_cons_of_mem _ hq)
    let J0 : G.InfoSet i := ⟨J, hJa.1⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ J0)]
    have hJ0_ex : ∃ a', (J0.1, a') ∈ (J, a) :: tl := ⟨a, List.mem_cons_self ..⟩
    have hJ0_val : Classical.choose hJ0_ex = a := by
      have hspec := Classical.choose_spec hJ0_ex
      rcases List.mem_cons.mp hspec with heq | hmem_tl
      · exact (Prod.mk.inj heq).2
      · exfalso
        exact hnd.1 (List.mem_map.mpr ⟨(J0.1, Classical.choose hJ0_ex), hmem_tl, rfl⟩)
    have hhead : (@dite ℝ (∃ a', (J0.1, a') ∈ (J, a) :: tl) (Classical.propDecidable _)
        (fun hI => b J0 ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩)
        (fun _ => 1)) = b J0 ⟨a, hJa.2⟩ := by
      simp only [hJ0_ex, ↓reduceDIte]
      congr 1; exact Fin.ext hJ0_val
    have hrest : (∏ I ∈ Finset.univ.erase J0,
        @dite ℝ (∃ a', (I.1, a') ∈ (J, a) :: tl) (Classical.propDecidable _)
          (fun hI => b I ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩)
          (fun _ => 1)) =
        ∏ I : G.InfoSet i,
          @dite ℝ (∃ a', (I.1, a') ∈ tl) (Classical.propDecidable _)
            (fun hI => b I ⟨Classical.choose hI, (htl _ (Classical.choose_spec hI)).2⟩)
            (fun _ => 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ J0)]
      have hnotJ0 : ¬ ∃ a', (J0.1, a') ∈ tl := by
        rintro ⟨a', ha'⟩
        exact hnd.1 (List.mem_map.mpr ⟨(J0.1, a'), ha', rfl⟩)
      simp only [hnotJ0, ↓reduceDIte, one_mul]
      refine Finset.prod_congr rfl fun I hI => ?_
      have hne : I.1 ≠ J := fun heq => (Finset.mem_erase.mp hI).1 (Subtype.ext heq)
      have hiff : (∃ a', (I.1, a') ∈ (J, a) :: tl) ↔ (∃ a', (I.1, a') ∈ tl) := by
        constructor
        · rintro ⟨a', ha'⟩
          rcases List.mem_cons.mp ha' with heq | htl'
          · exact absurd (Prod.mk.inj heq).1 hne
          · exact ⟨a', htl'⟩
        · rintro ⟨a', ha'⟩; exact ⟨a', List.mem_cons_of_mem _ ha'⟩
      by_cases hex : ∃ a', (I.1, a') ∈ tl
      · have hex' : ∃ a', (I.1, a') ∈ (J, a) :: tl := hiff.mpr hex
        simp only [hex', hex, ↓reduceDIte]
        congr 1
        apply Fin.ext
        have h1 : (I.1, Classical.choose hex') ∈ tl := by
          rcases List.mem_cons.mp (Classical.choose_spec hex') with heq | htl'
          · exact absurd (Prod.mk.inj heq).1 hne
          · exact htl'
        exact eq_of_mem_of_nodup_fst hnd.2 h1 (Classical.choose_spec hex)
      · have hex' : ¬ ∃ a', (I.1, a') ∈ (J, a) :: tl := fun h => hex (hiff.mp h)
        simp only [hex', hex, ↓reduceDIte]
    rw [hhead, hrest, ih hnd.2 htl]
    simp [EFG.behaviorHistReach, hJa.1, hJa.2, J0]

/-- Realization probability of a history `h` under `behaviorToMixed b` equals
`behaviorHistReach b h` whenever `h` visits each information set at most once with valid actions. -/
theorem EFG.sum_behaviorToMixed_matchesHistory {G : EFG} {i : Fin G.numPlayers}
    {b : G.BehaviorStrategy i} (hb : G.IsBehaviorStrategy i b) (h : List (ℕ × ℕ))
    (hnd : (h.map Prod.fst).Nodup)
    (hmem : ∀ p ∈ h, p.1 ∈ G.infoSetsList i.1 ∧ p.2 < G.arity i.1 p.1) :
    (∑ α : G.PureStrategy i, G.behaviorToMixed b α * G.indPlayerHist α h) =
      G.behaviorHistReach b h := by
  classical
  let f : ∀ I : G.InfoSet i, G.Actions i I → ℝ := fun I a =>
    if ∀ a', (I.1, a') ∈ h → a.1 = a' then b I a else 0
  have hterm : ∀ α : G.PureStrategy i,
      G.behaviorToMixed b α * G.indPlayerHist α h = ∏ I : G.InfoSet i, f I (α I) := by
    intro α
    rw [G.indPlayerHist_eq_ite]
    by_cases hm : G.matchesHistory α h
    · simp only [hm, ↓reduceIte, mul_one]
      unfold EFG.behaviorToMixed
      refine Finset.prod_congr rfl fun I _ => ?_
      have hall : ∀ a', (I.1, a') ∈ h → (α I).1 = a' := fun a' ha' => hm (I.1, a') ha' I.2
      dsimp only [f]
      split_ifs
      rfl
    · simp only [hm, ↓reduceIte, mul_zero]
      simp only [EFG.matchesHistory_iff] at hm
      push Not at hm
      obtain ⟨⟨J, a'⟩, hpa, hJ, hne⟩ := hm
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨J, hJ⟩ : G.InfoSet i)) ?_
      have hnot : ¬ ∀ a'', (J, a'') ∈ h → (α ⟨J, hJ⟩).1 = a'' := fun hall => hne (hall a' hpa)
      dsimp only [f]
      split_ifs with hc
      · exact absurd hc hnot
      · rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum f]
  have hsumI : ∀ I : G.InfoSet i,
      (∑ a : G.Actions i I, f I a) =
        if hI : ∃ a', (I.1, a') ∈ h then
          b I ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩
        else 1 := by
    intro I
    by_cases hI : ∃ a', (I.1, a') ∈ h
    · simp only [hI, ↓reduceDIte]
      let a0 : G.Actions i I := ⟨Classical.choose hI, (hmem _ (Classical.choose_spec hI)).2⟩
      rw [Finset.sum_eq_single a0]
      · have hall : ∀ a', (I.1, a') ∈ h → a0.1 = a' := fun a' ha' =>
          eq_of_mem_of_nodup_fst hnd (Classical.choose_spec hI) ha'
        dsimp only [f]
        split_ifs
        rfl
      · intro a _ hne
        have hnot : ¬ ∀ a', (I.1, a') ∈ h → a.1 = a' := fun hall =>
          hne (Fin.ext (hall _ (Classical.choose_spec hI)))
        dsimp only [f]
        split_ifs
        rfl
      · intro h0; exact absurd (Finset.mem_univ a0) h0
    · simp only [hI, ↓reduceDIte]
      have hconst : ∀ a : G.Actions i I, f I a = b I a := fun a => by
        have hall : ∀ a', (I.1, a') ∈ h → a.1 = a' := fun a' ha' => absurd ⟨a', ha'⟩ hI
        dsimp only [f]
        split_ifs
        rfl
      simp_rw [hconst]
      exact (hb I).2
  simp_rw [hsumI]
  exact G.prod_infoSet_ite_eq_behaviorHistReach b h hnd hmem

/-- Product plans factorize history-tuple realization probabilities across players. -/
theorem EFG.sum_productPlan_indHistoryTuple {G : EFG}
    (s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ) (ht : G.HistoryTuple) :
    (∑ σ : G.PureProfile, G.productPlan s σ * G.indHistoryTuple σ ht) =
      ∏ i : Fin G.numPlayers,
        ∑ α : G.PureStrategy i, s i α * G.indPlayerHist α (ht i) := by
  classical
  have hterm : ∀ σ : G.PureProfile,
      G.productPlan s σ * G.indHistoryTuple σ ht =
        ∏ i : Fin G.numPlayers, s i (σ i) * G.indPlayerHist (σ i) (ht i) := by
    intro σ
    rw [G.indHistoryTuple_eq_ite]
    by_cases hm : G.matchesHistoryTuple σ ht
    · simp only [hm, ↓reduceIte, mul_one]
      simp only [EFG.productPlan_eq]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [G.indPlayerHist_eq_ite]
      simp only [hm i, ↓reduceIte, mul_one]
    · simp only [hm, ↓reduceIte, mul_zero]
      simp only [EFG.matchesHistoryTuple_iff] at hm
      push Not at hm
      obtain ⟨i, hi⟩ := hm
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [G.indPlayerHist_eq_ite]
      simp only [hi, ↓reduceIte, mul_zero]
  simp_rw [hterm]
  exact (Fintype.prod_sum
    (fun (i : Fin G.numPlayers) (α : G.PureStrategy i) =>
      s i α * G.indPlayerHist α (ht i))).symm

/-- Node realization probability under a behavioral strategy profile. -/
theorem EFG.sum_productPlan_behavior_indNode {G : EFG} (hG : G.Valid)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb : ∀ i, G.IsBehaviorStrategy i (b i)) (v : ℕ) :
    (∑ σ : G.PureProfile,
      G.productPlan (fun i => G.behaviorToMixed (b i)) σ * G.indNode σ v) =
      ∏ j : Fin G.numPlayers, G.behaviorReach (b j) v := by
  rw [show (∑ σ : G.PureProfile,
        G.productPlan (fun i => G.behaviorToMixed (b i)) σ * G.indNode σ v) =
      ∑ σ : G.PureProfile,
        G.productPlan (fun i => G.behaviorToMixed (b i)) σ *
          G.indHistoryTuple σ (G.honestHistTuple v) by
      refine Finset.sum_congr rfl fun σ _ => by rw [G.indHistoryTuple_honestHistTuple]]
  rw [G.sum_productPlan_indHistoryTuple]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact G.sum_behaviorToMixed_matchesHistory (hb j) (G.playerHistory j.1 v)
    (G.playerHistory_nodup_infoSets hG j v)
    (fun p hp => ⟨G.mem_infoSetsList_of_mem_playerHistory hp,
      G.action_lt_arity_of_mem_playerHistory hG hp⟩)

/-- Deviation history-tuple realization probability under a behavioral strategy profile for NFCCE /
Nash deviations of player `i`. -/
theorem EFG.sum_productPlan_behavior_indNfcceDev {G : EFG} (hG : G.Valid)
    (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i)
    (hb : ∀ i, G.IsBehaviorStrategy i (b i)) (i : Fin G.numPlayers) (v : ℕ) :
    (∑ σ : G.PureProfile,
      G.productPlan (fun j => G.behaviorToMixed (b j)) σ *
        G.indHistoryTuple σ (G.nfcceDevHistTuple i v)) =
      ∏ j ∈ Finset.univ.erase i, G.behaviorReach (b j) v := by
  classical
  rw [G.sum_productPlan_indHistoryTuple, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi_one : (∑ α : G.PureStrategy i,
      G.behaviorToMixed (b i) α * G.indPlayerHist α (G.nfcceDevHistTuple i v i)) = 1 := by
    have hnil : G.nfcceDevHistTuple i v i = [] := by simp [EFG.nfcceDevHistTuple_eq]
    rw [hnil]
    have hm : ∀ α : G.PureStrategy i, G.indPlayerHist α [] = 1 := fun α => by
      simp [EFG.indPlayerHist]
    simp_rw [hm, mul_one]
    exact (G.behaviorToMixed_isMixed (hb i)).sum_eq_one
  rw [hi_one, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hhist : G.nfcceDevHistTuple i v j = G.playerHistory j.1 v := by
    simp [EFG.nfcceDevHistTuple_eq, hne]
  rw [hhist]
  exact G.sum_behaviorToMixed_matchesHistory (hb j) (G.playerHistory j.1 v)
    (G.playerHistory_nodup_infoSets hG j v)
    (fun p hp => ⟨G.mem_infoSetsList_of_mem_playerHistory hp,
      G.action_lt_arity_of_mem_playerHistory hG hp⟩)

/-- **Kuhn's theorem** for finite perfect-recall extensive-form games: every mixed strategy `s` of
player `i` is realization-equivalent to a behavioral strategy `b`. -/
theorem EFG.exists_behavior_realization_equiv {G : EFG} (hG : G.Valid)
    (i : Fin G.numPlayers) {s : G.PureStrategy i → ℝ} (hs : IsMixedStrategy s) :
    ∃ b : G.BehaviorStrategy i, G.IsBehaviorStrategy i b ∧
      ∀ v : ℕ, G.behaviorReach b v =
        ∑ α : G.PureStrategy i, s α * G.indPlayerHist α (G.playerHistory i.1 v) := by
  classical
  let reach : List (ℕ × ℕ) → ℝ := fun h =>
    ∑ α : G.PureStrategy i, s α * G.indPlayerHist α h
  have hreach_nonneg : ∀ h, 0 ≤ reach h := fun h =>
    Finset.sum_nonneg fun α _ => by
      rw [G.indPlayerHist_eq_ite]
      split_ifs
      · simpa using hs.nonneg α
      · simp
  let b : G.BehaviorStrategy i := fun I a =>
    if reach (G.infoSetHistory I) = 0 then
      if a.1 = 0 then 1 else 0
    else
      reach (G.infoSetHistory I ++ [(I.1, a.1)]) / reach (G.infoSetHistory I)
  have hsum_step : ∀ I : G.InfoSet i,
      (∑ a : G.Actions i I, reach (G.infoSetHistory I ++ [(I.1, a.1)])) =
        reach (G.infoSetHistory I) := by
    intro I
    dsimp only [reach]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [G.indPlayerHist_eq_ite]
    by_cases hm : G.matchesHistory α (G.infoSetHistory I)
    · simp only [hm, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (α I)]
      · have hm' : G.matchesHistory α (G.infoSetHistory I ++ [(I.1, (α I).1)]) := by
          intro p hp hJ
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hm p hp1 hJ
          · rcases List.mem_singleton.mp hp2 with rfl
            rfl
        rw [G.indPlayerHist_eq_ite]
        simp only [hm', ↓reduceIte, mul_one]
      · intro a _ hne
        have hnot : ¬ G.matchesHistory α (G.infoSetHistory I ++ [(I.1, a.1)]) := fun hm' =>
          hne (Fin.ext (hm' (I.1, a.1)
            (List.mem_append_right _ (List.mem_singleton_self _)) I.2).symm)
        rw [G.indPlayerHist_eq_ite]
        simp only [hnot, ↓reduceIte, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ (α I)) h0
    · simp only [hm, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬ G.matchesHistory α (G.infoSetHistory I ++ [(I.1, a.1)]) := fun hm' =>
        hm fun p hp hJ => hm' p (List.mem_append_left _ hp) hJ
      rw [G.indPlayerHist_eq_ite]
      simp only [hnot, ↓reduceIte, mul_zero]
  have hb : G.IsBehaviorStrategy i b := by
    intro I
    refine ⟨fun a => ?_, ?_⟩
    · dsimp only [b]
      by_cases hz : reach (G.infoSetHistory I) = 0
      · simp only [hz, ↓reduceIte]
        by_cases ha0 : a.1 = 0 <;> simp [ha0]
      · simp only [hz, ↓reduceIte]
        exact div_nonneg (hreach_nonneg _) (hreach_nonneg _)
    · dsimp only [b]
      by_cases hz : reach (G.infoSetHistory I) = 0
      · simp only [hz, ↓reduceIte]
        let a0 : G.Actions i I := ⟨0, G.arity_pos hG I⟩
        rw [Finset.sum_eq_single a0]
        · simp [a0]
        · intro a _ hne
          have ha0 : a.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
          simp only [ha0, ↓reduceIte]
        · intro h0; exact absurd (Finset.mem_univ a0) h0
      · simp only [hz, ↓reduceIte]
        rw [← Finset.sum_div, hsum_step I, div_self hz]
  have hprefix_eq : ∀ (v : ℕ) (h : List (ℕ × ℕ)), h <+: G.playerHistory i.1 v →
      G.behaviorHistReach b h = reach h := by
    intro v h
    induction h using List.reverseRecOn with
    | nil =>
      intro _
      rw [G.behaviorHistReach_nil]
      have hm : ∀ α : G.PureStrategy i, G.indPlayerHist α [] = 1 := fun α => by
        simp [EFG.indPlayerHist]
      simp only [reach, hm, mul_one, hs.sum_eq_one]
    | append_singleton h₀ p ih =>
      intro hpref
      rcases p with ⟨J, a⟩
      have hmem_v : (J, a) ∈ G.playerHistory i.1 v :=
        hpref.subset (List.mem_append_right _ (List.mem_singleton_self _))
      have hJ : J ∈ G.infoSetsList i.1 := G.mem_infoSetsList_of_mem_playerHistory hmem_v
      have ha : a < G.arity i.1 J := G.action_lt_arity_of_mem_playerHistory hG hmem_v
      let I : G.InfoSet i := ⟨J, hJ⟩
      let a' : G.Actions i I := ⟨a, ha⟩
      have hIpref : G.infoSetHistory I ++ [(I.1, a'.1)] <+: G.playerHistory i.1 v :=
        G.infoSetHistory_prefix_of_mem_playerHistory hG hmem_v
      have hh0_eq : h₀ = G.infoSetHistory I := by
        obtain ⟨t₁, ht₁⟩ := hpref
        obtain ⟨t₂, ht₂⟩ := hIpref
        have hnodup := G.playerHistory_nodup_infoSets hG i v
        have hlen_eq : h₀.length = (G.infoSetHistory I).length := by
          have h1 : (G.playerHistory i.1 v).map Prod.fst =
              (h₀.map Prod.fst) ++ J :: (t₁.map Prod.fst) := by
            rw [← ht₁]; simp
          have h2 : (G.playerHistory i.1 v).map Prod.fst =
              ((G.infoSetHistory I).map Prod.fst) ++ J :: (t₂.map Prod.fst) := by
            rw [← ht₂]; simp [I]
          have hlt1 : h₀.length < ((G.playerHistory i.1 v).map Prod.fst).length := by
            rw [h1]; simp
          have hlt2 : (G.infoSetHistory I).length <
              ((G.playerHistory i.1 v).map Prod.fst).length := by
            rw [h2]; simp
          have hidx1 : ((G.playerHistory i.1 v).map Prod.fst)[h₀.length]'hlt1 = J := by
            simp [h1]
          have hidx2 : ((G.playerHistory i.1 v).map Prod.fst)[(G.infoSetHistory I).length]'hlt2 =
              J := by
            simp [h2]
          exact (List.Nodup.getElem_inj_iff hnodup).mp (hidx1.trans hidx2.symm)
        have htake1 : (G.playerHistory i.1 v).take h₀.length = h₀ := by
          rw [← ht₁, List.append_assoc, List.take_left]
        have htake2 : (G.playerHistory i.1 v).take (G.infoSetHistory I).length =
            G.infoSetHistory I := by
          rw [← ht₂, List.append_assoc, List.take_left]
        rw [← htake1, hlen_eq, htake2]
      have h0pref : h₀ <+: G.playerHistory i.1 v :=
        (List.prefix_append h₀ [(J, a)]).trans hpref
      rw [G.behaviorHistReach_append, ih h0pref]
      have hsing : G.behaviorHistReach b [(J, a)] = b I a' := by
        simp [EFG.behaviorHistReach, hJ, ha, I, a']
      rw [hsing, hh0_eq]
      dsimp only [b]
      by_cases hz : reach (G.infoSetHistory I) = 0
      · rw [hz, zero_mul]
        symm
        refine le_antisymm ?_ (hreach_nonneg _)
        rw [← hz]
        refine Finset.sum_le_sum fun α _ => ?_
        rw [G.indPlayerHist_eq_ite, G.indPlayerHist_eq_ite]
        by_cases hm' : G.matchesHistory α (G.infoSetHistory I ++ [(J, a)])
        · have hm0 : G.matchesHistory α (G.infoSetHistory I) :=
            fun q hq hQ => hm' q (List.mem_append_left _ hq) hQ
          simp only [hm', hm0, ↓reduceIte, mul_one, le_refl]
        · simp only [hm', ↓reduceIte, mul_zero]
          split_ifs
          · simpa using hs.nonneg α
          · simp
      · simp only [hz, ↓reduceIte]
        rw [mul_div_cancel₀ _ hz]
  exact ⟨b, hb, fun v => hprefix_eq v (G.playerHistory i.1 v) (List.prefix_refl _)⟩

/-- **Behavioral + DP characterization of `NashThreshold`**: a valid EFG instance admits a Nash
equilibrium achieving objective value at least `inst.threshold` if and only if there exist
behavioral strategies `b` and Bellman values `θ` satisfying the polynomial simplex, Bellman, root,
and objective-threshold inequalities. -/
theorem EFGInstance.hasNashEquilibrium_iff_exists_behavior_dp {inst : EFGInstance}
    (hG : inst.game.Valid) :
    (∃ s, inst.game.IsNashEquilibrium s ∧
      inst.threshold ≤ inst.objValue (inst.game.productPlan s)) ↔
    ∃ (b : ∀ i : Fin inst.game.numPlayers, inst.game.BehaviorStrategy i)
      (θ : ∀ i : Fin inst.game.numPlayers, inst.game.InfoSet i → ℝ),
      (∀ i, inst.game.IsBehaviorStrategy i (b i)) ∧
      (∀ i : Fin inst.game.numPlayers,
        (∀ (I' : inst.game.InfoSet i) (a' : inst.game.Actions i I'),
          (∑ v ∈ inst.game.leaves.filter
              (fun v => inst.game.playerHistory i.1 v.1 =
                inst.game.infoSetHistory I' ++ [(I'.1, a'.1)]),
            (inst.game.payoff v.1 i.1 : ℝ) * (inst.game.chanceReach v.1 : ℝ) *
              (∏ j ∈ Finset.univ.erase i, inst.game.behaviorReach (b j) v.1)) +
          (∑ J ∈ Finset.univ.filter (fun J : inst.game.InfoSet i =>
              inst.game.infoSetHistory J = inst.game.infoSetHistory I' ++ [(I'.1, a'.1)]),
            θ i J) ≤ θ i I') ∧
        (∑ v ∈ inst.game.leaves.filter (fun v => inst.game.playerHistory i.1 v.1 = []),
          (inst.game.payoff v.1 i.1 : ℝ) * (inst.game.chanceReach v.1 : ℝ) *
            (∏ j ∈ Finset.univ.erase i, inst.game.behaviorReach (b j) v.1)) +
        (∑ J ∈ Finset.univ.filter (fun J : inst.game.InfoSet i =>
            inst.game.infoSetHistory J = []), θ i J) ≤
          ∑ v ∈ inst.game.leaves,
            (inst.game.chanceReach v.1 : ℝ) * (inst.game.payoff v.1 i.1 : ℝ) *
              (∏ j : Fin inst.game.numPlayers, inst.game.behaviorReach (b j) v.1)) ∧
      (inst.threshold : ℝ) ≤
        ∑ i : Fin inst.game.numPlayers,
          (inst.objWeights.getD i.1 0 : ℝ) *
            ∑ v ∈ inst.game.leaves,
              (inst.game.chanceReach v.1 : ℝ) * (inst.game.payoff v.1 i.1 : ℝ) *
                (∏ j : Fin inst.game.numPlayers, inst.game.behaviorReach (b j) v.1) := by
  classical
  let G := inst.game
  have hobj_eq : ∀ (b : ∀ i : Fin G.numPlayers, G.BehaviorStrategy i),
      (∀ i, G.IsBehaviorStrategy i (b i)) →
      inst.objValue (G.productPlan fun i => G.behaviorToMixed (b i)) =
        ∑ i : Fin G.numPlayers, (inst.objWeights.getD i.1 0 : ℝ) *
          ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
            (∏ j : Fin G.numPlayers, G.behaviorReach (b j) v.1) := by
    intro b hb
    simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← G.sum_productPlan_behavior_indNode hG b hb v.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  constructor
  · rintro ⟨s, ⟨hs, hdev⟩, hobj⟩
    have hKuhn : ∀ i : Fin G.numPlayers, ∃ b : G.BehaviorStrategy i, G.IsBehaviorStrategy i b ∧
        ∀ v : ℕ, G.behaviorReach b v =
          ∑ α : G.PureStrategy i, s i α * G.indPlayerHist α (G.playerHistory i.1 v) :=
      fun i => G.exists_behavior_realization_equiv hG i (hs i)
    choose b hb hbreach using hKuhn
    have hsame_node : ∀ v : ℕ,
        (∑ σ : G.PureProfile, G.productPlan s σ * G.indNode σ v) =
          ∏ j : Fin G.numPlayers, G.behaviorReach (b j) v := by
      intro v
      have h1 : (∑ σ : G.PureProfile, G.productPlan s σ * G.indNode σ v) =
          ∑ σ : G.PureProfile, G.productPlan s σ * G.indHistoryTuple σ (G.honestHistTuple v) :=
        Finset.sum_congr rfl fun σ _ => by rw [G.indHistoryTuple_honestHistTuple]
      rw [h1, G.sum_productPlan_indHistoryTuple]
      refine Finset.prod_congr rfl fun j _ => (hbreach j v).symm
    have hsame_dev : ∀ (i : Fin G.numPlayers) (v : ℕ),
        (∑ σ : G.PureProfile, G.productPlan s σ * G.indHistoryTuple σ (G.nfcceDevHistTuple i v)) =
          ∏ j ∈ Finset.univ.erase i, G.behaviorReach (b j) v := by
      intro i v
      rw [G.sum_productPlan_indHistoryTuple, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hi1 : (∑ α : G.PureStrategy i,
          s i α * G.indPlayerHist α (G.nfcceDevHistTuple i v i)) = 1 := by
        have hnil : G.nfcceDevHistTuple i v i = [] := by simp [EFG.nfcceDevHistTuple_eq]
        rw [hnil]
        have hm : ∀ α : G.PureStrategy i, G.indPlayerHist α [] = 1 := fun α => by
          simp [EFG.indPlayerHist]
        simp_rw [hm, mul_one]
        exact (hs i).sum_eq_one
      rw [hi1, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hhist : G.nfcceDevHistTuple i v j = G.playerHistory j.1 v := by
        simp [EFG.nfcceDevHistTuple_eq, hne]
      rw [hhist, hbreach j v]
    have hdp_all : ∀ i : Fin G.numPlayers,
        ∃ θ_I : G.InfoSet i → ℝ,
          (∀ (I' : G.InfoSet i) (a' : G.Actions i I'),
            (∑ v ∈ G.leaves.filter
                (fun v => G.playerHistory i.1 v.1 = G.infoSetHistory I' ++ [(I'.1, a'.1)]),
              (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
                (∏ j ∈ Finset.univ.erase i, G.behaviorReach (b j) v.1)) +
            (∑ J ∈ Finset.univ.filter (fun J : G.InfoSet i =>
                G.infoSetHistory J = G.infoSetHistory I' ++ [(I'.1, a'.1)]), θ_I J) ≤ θ_I I') ∧
          (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = []),
            (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
              (∏ j ∈ Finset.univ.erase i, G.behaviorReach (b j) v.1)) +
          (∑ J ∈ Finset.univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = []), θ_I J) ≤
            ∑ v ∈ G.leaves, (G.chanceReach v.1 : ℝ) * (G.payoff v.1 i.1 : ℝ) *
              (∏ j : Fin G.numPlayers, G.behaviorReach (b j) v.1) := by
      intro i
      obtain ⟨θ_h, θ_I, hθh, hbell, hroot⟩ := (G.nfcce_dp_iff hG (G.productPlan s) i).mp (hdev i)
      refine ⟨θ_I, fun I' a' => ?_, ?_⟩
      · have h1 := hbell I' a'
        rw [hθh _ (G.infoSetHistory_append_mem_optHistSet hG (I₀ := none) trivial a')] at h1
        simpa only [hsame_dev i] using h1
      · have hnil : ([] : List (ℕ × ℕ)) ∈ G.optHistSet (i := i) none :=
          G.mem_optHistSet_none_iff.mpr
            ⟨⟨0, List.length_pos_of_ne_nil hG.1.1⟩, by simp [EFG.playerHistory_eq, G.rootPath_zero]⟩
        rw [hθh [] hnil] at hroot
        have hnode' : ∀ v : ℕ,
            (∑ σ : G.PureProfile, G.productPlan s σ * G.indHistoryTuple σ (G.honestHistTuple v)) =
              ∏ j : Fin G.numPlayers, G.behaviorReach (b j) v := fun v => by
          rw [← hsame_node v]
          exact Finset.sum_congr rfl fun σ _ => by rw [G.indHistoryTuple_honestHistTuple]
        simpa only [hsame_dev i, hnode'] using hroot
    choose θ hθ using hdp_all
    refine ⟨b, θ, hb, hθ, ?_⟩
    refine hobj.trans_eq ?_
    simp only [EFGInstance.objValue_eq, EFG.expPayoff_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hsame_node v.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  · rintro ⟨b, θ, hb, hdp, hobj⟩
    let s : ∀ i : Fin G.numPlayers, G.PureStrategy i → ℝ := fun i => G.behaviorToMixed (b i)
    refine ⟨s, ⟨fun i => G.behaviorToMixed_isMixed (hb i), fun i => ?_⟩, ?_⟩
    · rw [G.nfcce_dp_iff hG (G.productPlan s) i]
      let θ_h : List (ℕ × ℕ) → ℝ := fun h =>
        (∑ v ∈ G.leaves.filter (fun v => G.playerHistory i.1 v.1 = h),
          (G.payoff v.1 i.1 : ℝ) * (G.chanceReach v.1 : ℝ) *
            (∑ σ : G.PureProfile,
              G.productPlan s σ * G.indHistoryTuple σ (G.nfcceDevHistTuple i v.1))) +
        ∑ J ∈ Finset.univ.filter (fun J : G.InfoSet i => G.infoSetHistory J = h), θ i J
      refine ⟨θ_h, θ i, fun _ _ => rfl, fun I' a' => ?_, ?_⟩
      · dsimp only [θ_h, s]
        simp_rw [G.sum_productPlan_behavior_indNfcceDev hG b hb i]
        exact (hdp i).1 I' a'
      · dsimp only [θ_h, s]
        simp_rw [G.sum_productPlan_behavior_indNfcceDev hG b hb i]
        have hnode' : ∀ v : ℕ,
            (∑ σ : G.PureProfile,
              G.productPlan (fun j => G.behaviorToMixed (b j)) σ *
                G.indHistoryTuple σ (G.honestHistTuple v)) =
              ∏ j : Fin G.numPlayers, G.behaviorReach (b j) v := fun v => by
          rw [← G.sum_productPlan_behavior_indNode hG b hb v]
          exact Finset.sum_congr rfl fun σ _ => by rw [G.indHistoryTuple_honestHistTuple]
        simp_rw [hnode']
        exact (hdp i).2
    · rw [hobj_eq b hb]
      exact hobj

/-- Characterization of `EFG.behaviorHistReach`. -/
theorem EFG.behaviorHistReach_eq (G : EFG) {i : Fin G.numPlayers}
    (b : G.BehaviorStrategy i) (h : List (ℕ × ℕ)) :
    G.behaviorHistReach b h =
      (h.map fun ia =>
        if hi : ia.1 ∈ G.infoSetsList i.1 ∧ ia.2 < G.arity i.1 ia.1 then
          b ⟨ia.1, hi.1⟩ ⟨ia.2, hi.2⟩
        else 0).prod := rfl

/-- Characterization of `EFG.behaviorReach`. -/
theorem EFG.behaviorReach_eq (G : EFG) {i : Fin G.numPlayers}
    (b : G.BehaviorStrategy i) (v : ℕ) :
    G.behaviorReach b v = G.behaviorHistReach b (G.playerHistory i.1 v) := rfl

end Papers.arxiv_2507_11509
