module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Mahdi JafariRaviz,
   Raimundo Saona, Jakub Svoboda, "Value Iteration with Guessing for Markov Chains and Markov
   Decision Processes", arXiv:2505.06769, https://arxiv.org/abs/2505.06769, DOI:
   https://doi.org/10.1007/978-3-031-90653-4_11. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_06769/README.md.
-/

public import Papers.arxiv_2505_06769.MDPGuessing

/-!
# Section 5 & Appendix B: Practical Guessing Algorithms (`Verify`, `PickState`, `PickVerify`)

This module formalizes Section 5 (`main.tex:877–973`) and Appendix B (`main.tex:1183–1308`) of
`arXiv:2505.06769` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Algorithm 5 (`pickState`)**, **Formalization Note 4 counterexample
  (`verify_literal_branch_order_counterexample`)**, **Algorithm 4 (`verifyGuessReach`,
  `verifyGuessSSP`)**, **Algorithm 6 (`pickVerifyReach`, `pickVerifySSP`)**, and **Lemma 8
  (`\label{Result: Correctness of practical guessing}`, `pickVerifyReach_correct`,
  `pickVerifySSP_correct`)**, plus the multi-action probabilistic witness
  `pickVerifyReach_nonvacuous`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section PracticalGuessingMDP

variable {S : Type*} [Fintype S]

/-- Finite set `S \ T` of non-target states. -/
@[expose] def nonTargetFinset (T : Set S) : Finset S :=
  @Finset.filter S (· ∉ T) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Membership in `nonTargetFinset T` holds iff `s ∉ T`. -/
@[simp] theorem mem_nonTargetFinset {T : Set S} {s : S} :
    s ∈ nonTargetFinset T ↔ s ∉ T := by
  simp [nonTargetFinset]

/-- **Algorithm 5 (`\Call{PickState}{P, l, u, K}`, `main.tex:1224–1248`)**: propagates initial
interval widths `u - l` for `K` uniform/probabilistic random-walk steps and selects a state in
`S \ T` maximizing cumulative incoming weight `η`. -/
@[expose] def pickState (P : MDP S) (T : Set S) (l u : S → ℝ) (K : ℕ)
    (hne : (nonTargetFinset T).Nonempty) : S :=
  let stepW : (S → ℝ) → (S → ℝ) := fun w s' ↦
    ∑ s : S,
      @ite _ (s' ∈ P.edges s) (Classical.propDecidable _)
        (if P.isProb s = true then (P.prob s s').toReal * w s
         else w s / ((@Finset.filter S (· ∈ P.edges s)
           (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ)) 0
  let cumulative : ℕ → (S → ℝ) × (S → ℝ) := fun k ↦
    Nat.rec (fun s ↦ u s - l s, fun _ ↦ 0)
      (fun _ p ↦ let w' := stepW p.1; (w', fun s ↦ p.2 s + w' s)) k
  let η := (cumulative K).2
  (Finset.exists_max_image (nonTargetFinset T) η hne).choose

/-- `pickState` always returns a non-target state `s ∉ T`. -/
theorem pickState_notMem (P : MDP S) (T : Set S) (l u : S → ℝ) (K : ℕ)
    (hne : (nonTargetFinset T).Nonempty) :
    pickState P T l u K hne ∉ T :=
  mem_nonTargetFinset.mp
    (Finset.exists_max_image (nonTargetFinset T) _ hne).choose_spec.1

/-- Outcome of **Algorithm 4 (`\Call{Verify}{}`, `main.tex:941–948, 1195–1218`)**. -/
inductive VerifyOutcome (S : Type*) where
  /-- Verified lower bound `val(s) > γ`. -/
  | lower : VerifyOutcome S
  /-- Verified upper bound `val(s) < γ`. -/
  | upper : VerifyOutcome S
  /-- Verified approximate guess returning certified global `(l_out, u_out)` brackets. -/
  | bounds (lOut uOut : S → ℝ) : VerifyOutcome S

/-- **Formalization Note 4 Counterexample (`main.tex:944–947, 1203–1214`)**: if Algorithm 4 checks
`‖l' - u'‖ ≤ ε δ_min ^ |S| / (2 (1 + δ_min ^ |S|))` *before* checking `Lower` / `Upper`, then on a
2-state deterministic MC `1 → 0` (`T = {0}`, `w(0) = 100`, `ε = 1`) with guess `γ = 50` at `s = 1`,
`M[1 = 50]` has `l' = u' = (100, 50)` (`‖l' - u'‖ = 0`), returning `u_out(1) = 50 + ε/2 = 50.5 <
100 = valReach M obj 1`. -/
theorem verify_literal_branch_order_counterexample :
    ∃ (M : MDP (Fin 2)) (obj : ReachObj M) (γ ε : ℝ) (l' u' : Fin 2 → ℝ),
      M.IsMarkovChain ∧ M.IsContracting obj.target ∧ 0 < ε ∧
      l' = valReach (M.makeAbsorbing 1) (obj.makeAbsorbing 1 γ) ∧
      u' = valReach (M.makeAbsorbing 1) (obj.makeAbsorbing 1 γ) ∧
      ‖l' - u'‖ ≤ ε * M.minTransProb ^ Fintype.card (Fin 2) /
        (2 * (1 + M.minTransProb ^ Fintype.card (Fin 2))) ∧
      u' 1 + ε / 2 < valReach M obj 1 := by
  let M : MDP (Fin 2) :=
    { isProb := fun _ ↦ false
      edges := fun _ ↦ {0}
      prob := fun _ ↦ PMF.pure 0
      edges_nonempty := fun _ ↦ ⟨0, rfl⟩
      edges_prob_iff := fun _ hx ↦ by simp at hx }
  let obj : ReachObj M :=
    { target := {0}
      target_nonempty := ⟨0, rfl⟩
      target_absorbing := fun s hs ↦ by rcases hs with rfl; rfl
      weight := fun x ↦ if x = 0 then 100 else 0
      weight_nonneg := fun x _ ↦ by split_ifs <;> norm_num }
  have hMC : M.IsMarkovChain := fun _ _ ↦ ⟨0, rfl, fun _ hy ↦ hy⟩
  have hC : M.IsContracting obj.target := by
    intro σ x
    fin_cases x
    · exact reachesSet_of_mem rfl
    · have hch : σ.choose 1 = 0 := σ.choose_mem 1 rfl
      exact ⟨0, rfl,
        Relation.ReflTransGen.single (by rw [M.inducedChain_of_not_isProb σ rfl]; simp [hch])⟩
  have hv_true : valReach M obj 1 = 100 := by
    rw [valReach_eq_reachVal_of_isMarkovChain hMC]
    have hreach : AllReachSet M.mcChain obj.target := hC (Classical.arbitrary _)
    have hv0 : affineBellmanVal M.mcChain obj.target obj.weight 0 0 = 100 := by
      simpa [obj] using affineBellmanVal_of_mem hreach obj.weight 0
        (Set.mem_singleton (0 : Fin 2))
    have hstep1 : M.mcChain 1 = PMF.pure 0 := M.mcChain_of_edges_eq_singleton rfl rfl
    have hv1 := affineBellmanVal_of_notMem hreach obj.weight 0 (s := 1) (by simp [obj])
    simpa [expectStep_of_eq_pure hstep1, hv0] using hv1
  have hv_red : valReach (M.makeAbsorbing 1) (obj.makeAbsorbing 1 50) 1 = 50 := by
    rw [valReach_eq_reachVal_of_isMarkovChain (hMC.makeAbsorbing 1)]
    have hreach' : AllReachSet (M.makeAbsorbing 1).mcChain (obj.makeAbsorbing 1 50).target :=
      (hC.makeAbsorbing 1) (Classical.arbitrary _)
    have hmem1 := affineBellmanVal_of_mem hreach' (obj.makeAbsorbing 1 50).weight 0
      (Set.mem_insert (1 : Fin 2) obj.target)
    rw [ReachObj.makeAbsorbing_weight_self] at hmem1
    norm_num at hmem1
    exact hmem1
  refine ⟨M, obj, 50, 1, valReach (M.makeAbsorbing 1) (obj.makeAbsorbing 1 50),
    valReach (M.makeAbsorbing 1) (obj.makeAbsorbing 1 50), hMC, hC, zero_lt_one, rfl, rfl, ?_, ?_⟩
  · rw [sub_self, norm_zero]
    have := M.minTransProb_pos
    positivity
  · rw [hv_red, hv_true]; norm_num

/-- **Algorithm 4 (`verifyGuessReach`, repaired branch order `Lower`/`Upper` before `Bounds`,
`main.tex:941–948, 1280–1300`)**: given `(lSub, uSub)` bracketing `P[s = γ]` within
`ε * δ_min ^ |S| / 8`, applies one Bellman update of `P` at `s` to classify `γ` into `.lower`,
`.upper`, or `.bounds`. -/
@[expose] def verifyGuessReach (P : MDP S) (obj : ReachObj P) (s : S) (γ ε : ℝ) (lSub uSub : S →
  ℝ) :
    VerifyOutcome S :=
  let γLow := reachBellmanMDP P obj.target obj.weight lSub s
  let γHigh := reachBellmanMDP P obj.target obj.weight uSub s
  if γLow > γ then .lower
  else if γHigh < γ then .upper
  else .bounds
    (fun x ↦ @ite _ (x ∈ obj.target) (Classical.propDecidable _) (obj.weight x) (lSub x - ε / 4))
    (fun x ↦ @ite _ (x ∈ obj.target) (Classical.propDecidable _) (obj.weight x) (uSub x + ε / 4))

/-- Binary-search loop inside **Algorithm 6 (`pickVerifyReachAux`, `main.tex:1264–1299`)**. -/
@[expose] def pickVerifyReachLoop (subCall : ℝ → ℝ → (S → ℝ) × (S → ℝ))
    (P : MDP S) (obj : ReachObj P) (s : S) (ε εSub : ℝ) :
    ℕ → ℝ → ℝ → ((S → ℝ) × (S → ℝ)) ⊕ (ℝ × ℝ)
  | 0, a, b => Sum.inr (a, b)
  | r + 1, a, b =>
    if b - a ≤ ε / 2 then Sum.inr (a, b)
    else
      let γ := (a + b) / 2
      let sub := subCall γ εSub
      match verifyGuessReach P obj s γ ε sub.1 sub.2 with
      | .lower => pickVerifyReachLoop subCall P obj s ε εSub r γ b
      | .upper => pickVerifyReachLoop subCall P obj s ε εSub r a γ
      | .bounds lOut uOut => Sum.inl (lOut, uOut)

/-- Recursive **Algorithm 6 (`\Call{PickVerify}{}`, `main.tex:949–967, 1250–1306`, Reachability)**
indexed by non-target state fuel `m = |S \ T|`, parameterized by heuristic parameters `K₁, K₂ : ℕ`.
-/
@[expose] def pickVerifyReachAux (K₁ K₂ : ℕ) :
    ℕ → (P : MDP S) → (obj : ReachObj P) → ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ) × (S → ℝ)
  | 0, P, obj, _, l, u =>
    ((reachBellmanMDP P obj.target obj.weight) l, (reachBellmanMDP P obj.target obj.weight) u)
  | m + 1, P, obj, ε, l, u =>
    let l₁ := (reachBellmanMDP P obj.target obj.weight)^[K₂ + 1] l
    let u₁ := (reachBellmanMDP P obj.target obj.weight)^[K₂ + 1] u
    if ‖u₁ - l₁‖ ≤ ε then (l₁, u₁)
    else if hne : (nonTargetFinset obj.target).Nonempty then
      let s := pickState P obj.target l₁ u₁ K₁ hne
      let εSub := ε * P.minTransProb ^ Fintype.card S / 8
      let subCall := fun γ ε' ↦
        let obj' := obj.makeAbsorbing s γ
        pickVerifyReachAux K₁ K₂ m (P.makeAbsorbing s) obj' ε'
          (initialLowerReach obj') (initialUpperReach obj')
      let a₀ := max 0 (l₁ s)
      let b₀ := min obj.wMax (u₁ s)
      let R := halveRounds (b₀ - a₀) ε
      match pickVerifyReachLoop subCall P obj s ε εSub R a₀ b₀ with
      | Sum.inl (lOut, uOut) =>
        (fun x ↦ max (l₁ x) (lOut x), fun x ↦ min (u₁ x) (uOut x))
      | Sum.inr (a, b) =>
        let subLow := subCall a (ε / 4)
        let subHigh := subCall b (ε / 4)
        (fun x ↦ max (l₁ x) (subLow.1 x), fun x ↦ min (u₁ x) (subHigh.2 x))
    else (l₁, u₁)

/-- Top-level **Algorithm 6 (`pickVerifyReach`,
`main.tex:1250–1306`)** starting from canonical initial vectors `(initialLowerReach obj,
initialUpperReach obj)`. -/
@[expose] def pickVerifyReach (K₁ K₂ : ℕ) (P : MDP S) (obj : ReachObj P) (ε : ℝ) : (S → ℝ) × (S →
  ℝ) :=
  pickVerifyReachAux K₁ K₂ (nonTargetFinset obj.target).card P obj ε
    (initialLowerReach obj) (initialUpperReach obj)

/-- **Algorithm 4 (`verifyGuessSSP`, `main.tex:941–948, 1280–1300`)** for SSP. -/
@[expose] def verifyGuessSSP (P : MDP S) (obj : SSPObj P) (s : S) (γ ε : ℝ) (lSub uSub : S → ℝ) :
    VerifyOutcome S :=
  let γLow := sspBellmanMDP P obj.target obj.weight lSub s
  let γHigh := sspBellmanMDP P obj.target obj.weight uSub s
  if γLow > γ then .lower
  else if γHigh < γ then .upper
  else .bounds
    (fun x ↦ @ite _ (x ∈ obj.target) (Classical.propDecidable _) (obj.weight x) (lSub x - ε / 4))
    (fun x ↦ @ite _ (x ∈ obj.target) (Classical.propDecidable _) (obj.weight x) (uSub x + ε / 4))

/-- Binary-search loop inside **Algorithm 6 (`pickVerifySSPAux`, `main.tex:1264–1299`, SSP)**. -/
@[expose] def pickVerifySSPLoop (subCall : ℝ → ℝ → (S → ℝ) × (S → ℝ))
    (P : MDP S) (obj : SSPObj P) (s : S) (ε εSub : ℝ) :
    ℕ → ℝ → ℝ → ((S → ℝ) × (S → ℝ)) ⊕ (ℝ × ℝ)
  | 0, a, b => Sum.inr (a, b)
  | r + 1, a, b =>
    if b - a ≤ ε / 2 then Sum.inr (a, b)
    else
      let γ := (a + b) / 2
      let sub := subCall γ εSub
      match verifyGuessSSP P obj s γ ε sub.1 sub.2 with
      | .lower => pickVerifySSPLoop subCall P obj s ε εSub r γ b
      | .upper => pickVerifySSPLoop subCall P obj s ε εSub r a γ
      | .bounds lOut uOut => Sum.inl (lOut, uOut)

/-- Recursive **Algorithm 6 (`pickVerifySSPAux`, `main.tex:1250–1306`, SSP)**. -/
@[expose] def pickVerifySSPAux (K₁ K₂ : ℕ) :
    ℕ → (P : MDP S) → (obj : SSPObj P) → ℝ → (S → ℝ) → (S → ℝ) → (S → ℝ) × (S → ℝ)
  | 0, P, obj, _, l, u =>
    ((sspBellmanMDP P obj.target obj.weight) l, (sspBellmanMDP P obj.target obj.weight) u)
  | m + 1, P, obj, ε, l, u =>
    let l₁ := (sspBellmanMDP P obj.target obj.weight)^[K₂ + 1] l
    let u₁ := (sspBellmanMDP P obj.target obj.weight)^[K₂ + 1] u
    if ‖u₁ - l₁‖ ≤ ε then (l₁, u₁)
    else if hne : (nonTargetFinset obj.target).Nonempty then
      let s := pickState P obj.target l₁ u₁ K₁ hne
      let εSub := ε * P.minTransProb ^ Fintype.card S / 8
      let subCall := fun γ ε' ↦
        let obj' := obj.makeAbsorbing s γ
        pickVerifySSPAux K₁ K₂ m (P.makeAbsorbing s) obj' ε'
          (initialLowerSSP obj') (initialUpperSSP (P.makeAbsorbing s) obj' (Fintype.card S))
      let a₀ := max obj.wMin (l₁ s)
      let b₀ := u₁ s
      let R := halveRounds (b₀ - a₀) ε
      match pickVerifySSPLoop subCall P obj s ε εSub R a₀ b₀ with
      | Sum.inl (lOut, uOut) =>
        (fun x ↦ max (l₁ x) (lOut x), fun x ↦ min (u₁ x) (uOut x))
      | Sum.inr (a, b) =>
        let subLow := subCall a (ε / 4)
        let subHigh := subCall b (ε / 4)
        (fun x ↦ max (l₁ x) (subLow.1 x), fun x ↦ min (u₁ x) (subHigh.2 x))
    else (l₁, u₁)

/-- Top-level **Algorithm 6 (`pickVerifySSP`,
`main.tex:1250–1306`)** for SSP. -/
@[expose] def pickVerifySSP (K₁ K₂ : ℕ) (P : MDP S) (obj : SSPObj P) (ε : ℝ) : (S → ℝ) × (S →
  ℝ) :=
  pickVerifySSPAux K₁ K₂ (nonTargetFinset obj.target).card P obj ε
    (initialLowerSSP obj) (initialUpperSSP P obj (Fintype.card S))

/-- **Lemma 8 (`\label{Result: Correctness of practical guessing}`, `main.tex:969–973`,
Reachability)**: for all parameters `K₁, K₂ : ℕ`, contracting MDP `P`, Reachability objective `obj`,
and tolerance `ε > 0`, `pickVerifyReach K₁ K₂ P obj ε` terminates and returns `(l, u)` satisfying
`l ≤ valReach P obj ≤ u` and `‖u - l‖ ≤ ε`. -/
theorem pickVerifyReach_correct (K₁ K₂ : ℕ) {P : MDP S} {obj : ReachObj P}
    (hC : P.IsContracting obj.target) {ε : ℝ} (hε : 0 < ε) :
    let out := pickVerifyReach K₁ K₂ P obj ε
    (∀ s, out.1 s ≤ valReach P obj s ∧ valReach P obj s ≤ out.2 s) ∧
      ‖out.2 - out.1‖ ≤ ε := by
  suffices ∀ (m : ℕ) {P : MDP S} {obj : ReachObj P} (hC : P.IsContracting obj.target),
      (nonTargetFinset obj.target).card ≤ m →
      ∀ {ε : ℝ}, 0 < ε → ∀ {l u : S → ℝ},
        (∀ x, l x ≤ valReach P obj x ∧ valReach P obj x ≤ u x) →
        let out := pickVerifyReachAux K₁ K₂ m P obj ε l u
        (∀ x, out.1 x ≤ valReach P obj x ∧ valReach P obj x ≤ out.2 x) ∧
          ‖out.2 - out.1‖ ≤ ε from
    this _ hC le_rfl hε (fun x ↦ initialReach_brackets_val hC x)
  intro m
  induction m with
  | zero =>
    intro P obj hC hcard0 ε hε l u _
    have hallT : ∀ x : S, x ∈ obj.target := fun x ↦ by
      by_contra hx
      have hpos : 0 < (nonTargetFinset obj.target).card :=
        Finset.card_pos.mpr ⟨x, mem_nonTargetFinset.mpr hx⟩
      omega
    have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
    refine ⟨fun x ↦ ?_, ?_⟩
    · have hvx : valReach P obj x = obj.weight x := by
        rw [← hfix]; simp [hallT x]
      simp [pickVerifyReachAux, hallT x, hvx]
    · rw [pi_norm_le_iff_of_nonneg hε.le]
      intro x
      simp [pickVerifyReachAux, hallT x, hε.le]
  | succ m ih =>
    intro P obj hC hcard ε hε l u hlu
    dsimp only
    rw [pickVerifyReachAux]
    dsimp only
    set l₁ := (reachBellmanMDP P obj.target obj.weight)^[K₂ + 1] l
    set u₁ := (reachBellmanMDP P obj.target obj.weight)^[K₂ + 1] u
    have hfix := (valReach_isFixedPt_and_optimalStrategy hC).1
    have hl₁u₁ : ∀ x, l₁ x ≤ valReach P obj x ∧ valReach P obj x ≤ u₁ x := by
      have hall : ∀ (k : ℕ) (x : S),
          (reachBellmanMDP P obj.target obj.weight)^[k] l x ≤
            (reachBellmanMDP P obj.target obj.weight)^[k] (valReach P obj) x ∧
          (reachBellmanMDP P obj.target obj.weight)^[k] (valReach P obj) x ≤
            (reachBellmanMDP P obj.target obj.weight)^[k] u x := by
        intro k
        induction k with
        | zero => exact hlu
        | succ k ihk =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply']
          exact ⟨reachBellmanMDP_mono (fun y ↦ (ihk y).1) x,
            reachBellmanMDP_mono (fun y ↦ (ihk y).2) x⟩
      intro x
      have hfx := congrFun (Function.IsFixedPt.iterate hfix (K₂ + 1)) x
      exact ⟨(hall (K₂ + 1) x).1.trans_eq hfx, hfx.symm.trans_le (hall (K₂ + 1) x).2⟩
    by_cases hdone : ‖u₁ - l₁‖ ≤ ε
    · rw [ite_eq_left hdone]
      exact ⟨hl₁u₁, hdone⟩
    · rw [ite_eq_right hdone]
      by_cases hne : (nonTargetFinset obj.target).Nonempty
      · rw [dite_eq_left hne]
        set s := pickState P obj.target l₁ u₁ K₁ hne
        have hs_notT : s ∉ obj.target := pickState_notMem P obj.target l₁ u₁ K₁ hne
        have hcard_sub : ∀ γ : ℝ,
            (nonTargetFinset (obj.makeAbsorbing s γ).target).card ≤ m := fun γ ↦ by
          have hss : nonTargetFinset (insert s obj.target) ⊂ nonTargetFinset obj.target := by
            refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
            · exact mem_nonTargetFinset.mpr fun hxT ↦
                (mem_nonTargetFinset.mp hx) (Set.mem_insert_of_mem s hxT)
            · have hs_in : s ∈ nonTargetFinset obj.target := mem_nonTargetFinset.mpr hs_notT
              rw [← heq] at hs_in
              exact (mem_nonTargetFinset.mp hs_in) (Set.mem_insert s _)
          have hlt : (nonTargetFinset (obj.makeAbsorbing s γ).target).card <
              (nonTargetFinset obj.target).card := Finset.card_lt_card hss
          omega
        set εSub := ε * P.minTransProb ^ Fintype.card S / 8
        have hεSub_pos : 0 < εSub :=
          div_pos (mul_pos hε (pow_pos P.minTransProb_pos _)) (by norm_num)
        set subCall := fun γ ε' ↦
          pickVerifyReachAux K₁ K₂ m (P.makeAbsorbing s) (obj.makeAbsorbing s γ) ε'
            (initialLowerReach (obj.makeAbsorbing s γ))
            (initialUpperReach (obj.makeAbsorbing s γ))
        have hsub_spec : ∀ γ ε', 0 < ε' →
            (∀ x, (subCall γ ε').1 x ≤ valReach (P.makeAbsorbing s) (obj.makeAbsorbing s γ) x ∧
              valReach (P.makeAbsorbing s) (obj.makeAbsorbing s γ) x ≤ (subCall γ ε').2 x) ∧
            ‖(subCall γ ε').2 - (subCall γ ε').1‖ ≤ ε' := fun γ ε' hε' ↦
          ih (hC.makeAbsorbing s) (hcard_sub γ) hε'
            (fun x ↦ initialReach_brackets_val (hC.makeAbsorbing s) x)
        set a₀ := max 0 (l₁ s)
        set b₀ := min obj.wMax (u₁ s)
        obtain ⟨hv0, hv_max⟩ := initialReach_brackets_val hC s
        have ha₀_0 : 0 ≤ a₀ := le_max_left _ _
        have ha₀_val : a₀ ≤ valReach P obj s :=
          max_le (by simpa [hs_notT] using hv0) (hl₁u₁ s).1
        have hb₀_val : valReach P obj s ≤ b₀ :=
          le_min (by simpa [hs_notT] using hv_max) (hl₁u₁ s).2
        set R := halveRounds (b₀ - a₀) ε
        have hloop_inv : ∀ (r : ℕ) {a b : ℝ},
            0 ≤ a → a ≤ valReach P obj s → valReach P obj s ≤ b →
            match pickVerifyReachLoop subCall P obj s ε εSub r a b with
            | Sum.inl (lOut, uOut) =>
              (∀ x, lOut x ≤ valReach P obj x ∧ valReach P obj x ≤ uOut x) ∧ ‖uOut - lOut‖ ≤ ε
            | Sum.inr (a', b') =>
              0 ≤ a' ∧ a' ≤ valReach P obj s ∧ valReach P obj s ≤ b' ∧
                b' - a' ≤ max (ε / 2) ((b - a) / (2 : ℝ) ^ r) := by
          intro r
          induction r with
          | zero =>
            intro a b ha0 hav hbv
            exact ⟨ha0, hav, hbv, by simp⟩
          | succ r ihr =>
            intro a b ha0 hav hbv
            rw [pickVerifyReachLoop]
            by_cases hstop : b - a ≤ ε / 2
            · rw [ite_eq_left hstop]
              exact ⟨ha0, hav, hbv, hstop.trans (le_max_left _ _)⟩
            · rw [ite_eq_right hstop]
              dsimp only
              push Not at hstop
              set γ := (a + b) / 2
              have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
              obtain ⟨hsub_br, hsub_err⟩ := hsub_spec γ εSub hεSub_pos
              have hv_red_eq : valReach (P.makeAbsorbing s) (obj.makeAbsorbing s γ) =
                  valReachReduced P hC obj.weight s γ :=
                (valReachReduced_eq_valReach hC s hγ0).symm
              have hlo_red : ∀ x, (subCall γ εSub).1 x ≤ valReachReduced P hC obj.weight s γ x :=
                fun x ↦ hv_red_eq ▸ (hsub_br x).1
              have hhi_red : ∀ x, valReachReduced P hC obj.weight s γ x ≤ (subCall γ εSub).2 x :=
                fun x ↦ hv_red_eq ▸ (hsub_br x).2
              rw [verifyGuessReach]
              set γLow := reachBellmanMDP P obj.target obj.weight (subCall γ εSub).1 s
              set γHigh := reachBellmanMDP P obj.target obj.weight (subCall γ εSub).2 s
              by_cases hlow : γLow > γ
              · rw [ite_eq_left hlow]
                dsimp only
                have hv_gt : valReach P obj s > γ := by
                  simpa using mdp_encompassing_lower_reach hC s γ hlo_red le_rfl
                    (by simpa [γLow] using hlow)
                rcases hlp : pickVerifyReachLoop subCall P obj s ε εSub r γ b with
                  ⟨lOut, uOut⟩ | ⟨a', b'⟩
                · have hres := ihr hγ0 hv_gt.le hbv
                  rw [hlp] at hres
                  exact hres
                · have hres := ihr hγ0 hv_gt.le hbv
                  rw [hlp] at hres
                  obtain ⟨hp0, hp1, hp2, hp3⟩ := hres
                  refine ⟨hp0, hp1, hp2, hp3.trans ?_⟩
                  have hd : b - γ = (b - a) / 2 := by dsimp [γ]; ring
                  rw [hd, div_div, ← pow_succ']
              · rw [ite_eq_right hlow]
                by_cases hhigh : γHigh < γ
                · rw [ite_eq_left hhigh]
                  dsimp only
                  have hv_lt : valReach P obj s < γ := by
                    simpa using mdp_encompassing_upper_reach hC s γ hhi_red le_rfl
                      (by simpa [γHigh] using hhigh)
                  rcases hlp : pickVerifyReachLoop subCall P obj s ε εSub r a γ with
                    ⟨lOut, uOut⟩ | ⟨a', b'⟩
                  · have hres := ihr ha0 hav hv_lt.le
                    rw [hlp] at hres
                    exact hres
                  · have hres := ihr ha0 hav hv_lt.le
                    rw [hlp] at hres
                    obtain ⟨hp0, hp1, hp2, hp3⟩ := hres
                    refine ⟨hp0, hp1, hp2, hp3.trans ?_⟩
                    have hd : γ - a = (b - a) / 2 := by dsimp [γ]; ring
                    rw [hd, div_div, ← pow_succ']
                · rw [ite_eq_right hhigh]
                  dsimp only
                  push Not at hlow hhigh
                  have hgap : γHigh - γLow ≤ εSub := by
                    have hlip := norm_reachBellmanMDP_sub_le P obj.target obj.weight
                      (subCall γ εSub).2 (subCall γ εSub).1
                    have hpt :=
                      (le_abs_self _).trans ((norm_le_pi_norm _ s).trans (hlip.trans hsub_err))
                    rwa [Pi.sub_apply] at hpt
                  have hpow_pos : 0 < P.minTransProb ^ Fintype.card S :=
                    pow_pos P.minTransProb_pos _
                  have hv_lo := mdp_encompassing_lower_reach hC s γ hlo_red
                    (by linarith : 0 ≤ ε / 4) (by dsimp [εSub] at hgap; nlinarith)
                  have hv_hi := mdp_encompassing_upper_reach hC s γ hhi_red
                    (by linarith : 0 ≤ ε / 4) (by dsimp [εSub] at hgap; nlinarith)
                  have habs_val : |γ - valReach P obj s| ≤ ε / 4 :=
                    abs_le.mpr ⟨by linarith, by linarith⟩
                  have hlip_red : ∀ x,
                      |valReachReduced P hC obj.weight s γ x - valReach P obj x| ≤ ε / 4 :=
                    fun x ↦ by
                      have h1 := (norm_le_pi_norm _ x).trans
                        (norm_valReachReduced_sub_le hC obj.weight s γ (valReach P obj s))
                      rw [valReachReduced_self hC s, Pi.sub_apply, Real.norm_eq_abs] at h1
                      exact h1.trans habs_val
                  refine ⟨fun x ↦ ?_, ?_⟩
                  · by_cases hxT : x ∈ obj.target
                    · have hvx : valReach P obj x = obj.weight x := by
                        rw [← hfix]; simp [hxT]
                      simp [hxT, hvx]
                    · simp only [ite_eq_right hxT]
                      have hx_lip := abs_le.mp (hlip_red x)
                      exact ⟨by linarith [hlo_red x], by linarith [hhi_red x]⟩
                  · rw [pi_norm_le_iff_of_nonneg hε.le]
                    intro x
                    by_cases hxT : x ∈ obj.target
                    · simp [hxT, hε.le]
                    · simp only [Pi.sub_apply, ite_eq_right hxT, Real.norm_eq_abs]
                      have he := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hsub_err)
                      rw [Pi.sub_apply] at he
                      have hle1 : P.minTransProb ^ Fintype.card S ≤ 1 :=
                        pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one
                      have hnn : 0 ≤ (subCall γ εSub).2 x - (subCall γ εSub).1 x := by
                        linarith [hlo_red x, hhi_red x]
                      rw [abs_of_nonneg (by linarith)]
                      dsimp [εSub] at he
                      nlinarith
        rcases hlp : pickVerifyReachLoop subCall P obj s ε εSub R a₀ b₀ with
          ⟨lOut, uOut⟩ | ⟨a, b⟩
        · have hres := hloop_inv R ha₀_0 ha₀_val hb₀_val
          rw [hlp] at hres
          dsimp only at hres ⊢
          obtain ⟨hOut_br, hOut_err⟩ := hres
          refine ⟨fun x ↦ ⟨max_le (hl₁u₁ x).1 (hOut_br x).1,
            le_min (hl₁u₁ x).2 (hOut_br x).2⟩, ?_⟩
          rw [pi_norm_le_iff_of_nonneg hε.le]
          intro x
          have he := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hOut_err)
          rw [Pi.sub_apply] at he
          have h1 := max_le (hl₁u₁ x).1 (hOut_br x).1
          have h2 := le_min (hl₁u₁ x).2 (hOut_br x).2
          have h3 := le_max_right (l₁ x) (lOut x)
          have h4 := min_le_right (u₁ x) (uOut x)
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        · have hres := hloop_inv R ha₀_0 ha₀_val hb₀_val
          rw [hlp] at hres
          dsimp only at hres ⊢
          obtain ⟨ha0, hav, hbv, hab_w⟩ := hres
          have hab_le : b - a ≤ ε / 2 :=
            hab_w.trans (max_le le_rfl (halveRounds_spec (by linarith) hε).1)
          obtain ⟨hlow_br, hlow_err⟩ := hsub_spec a (ε / 4) (by linarith)
          obtain ⟨hhigh_br, hhigh_err⟩ := hsub_spec b (ε / 4) (by linarith)
          have hb0 : 0 ≤ b := ha0.trans (hav.trans hbv)
          have hmono_ab : ∀ x,
              valReach (P.makeAbsorbing s) (obj.makeAbsorbing s a) x ≤ valReach P obj x ∧
              valReach P obj x ≤ valReach (P.makeAbsorbing s) (obj.makeAbsorbing s b) x ∧
              valReach (P.makeAbsorbing s) (obj.makeAbsorbing s b) x -
                valReach (P.makeAbsorbing s) (obj.makeAbsorbing s a) x ≤ ε / 2 := by
            intro x
            rw [← valReachReduced_eq_valReach hC s ha0, ← valReachReduced_eq_valReach hC s hb0]
            have hsub_a : valReachReduced P hC obj.weight s a x ≤ valReach P obj x := by
              let w_a := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) a (obj.weight y)
              set B_a := reachBellmanMDP (P.makeAbsorbing s) (insert s obj.target) w_a
              have hstep_le : ∀ z, B_a (valReach P obj) z ≤ valReach P obj z := fun z ↦ by
                have hself := congrFun
                  (valReachReduced_isFixedPt hC obj.weight s (valReach P obj s)) z
                rw [valReachReduced_self hC s] at hself
                by_cases hzs : z = s
                · subst hzs; simpa [B_a, w_a] using hav
                · by_cases hzT : z ∈ obj.target
                  · have hins : z ∈ insert s obj.target := Set.mem_insert_of_mem s hzT
                    simpa [B_a, w_a, hins, hzs] using hself.le
                  · have hnins : z ∉ insert s obj.target := fun h ↦ h.elim hzs hzT
                    dsimp only [B_a]
                    rw [reachBellmanMDP_congr_of_notMem (w₂ := fun y ↦
                      @ite _ (y = s) (Classical.propDecidable _) (valReach P obj s)
                        (obj.weight y)) hnins hnins rfl rfl rfl]
                    exact hself.le
              have hiter_le : ∀ (n : ℕ) (z : S),
                  (B_a^[n] (valReach P obj)) z ≤ valReach P obj z := fun n ↦ by
                induction n with
                | zero => exact fun _ ↦ le_rfl
                | succ k ihk =>
                  intro z
                  rw [Function.iterate_succ_apply']
                  exact (reachBellmanMDP_mono ihk z).trans (hstep_le z)
              set N := Fintype.card S + 1
              have htend := (tendsto_pi_nhds.mp
                ((contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s)
                  w_a).tendsto_iterate_fixedPoint (valReach P obj))) x
              exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ by
                rw [← Function.iterate_mul]; exact hiter_le (N * k) x)
            have hsup_b : valReach P obj x ≤ valReachReduced P hC obj.weight s b x := by
              let w_b := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) b (obj.weight y)
              set B_b := reachBellmanMDP (P.makeAbsorbing s) (insert s obj.target) w_b
              have hstep_ge : ∀ z, valReach P obj z ≤ B_b (valReach P obj) z := fun z ↦ by
                have hself := congrFun
                  (valReachReduced_isFixedPt hC obj.weight s (valReach P obj s)) z
                rw [valReachReduced_self hC s] at hself
                by_cases hzs : z = s
                · subst hzs; simpa [B_b, w_b] using hbv
                · by_cases hzT : z ∈ obj.target
                  · have hins : z ∈ insert s obj.target := Set.mem_insert_of_mem s hzT
                    simpa [B_b, w_b, hins, hzs] using hself.symm.le
                  · have hnins : z ∉ insert s obj.target := fun h ↦ h.elim hzs hzT
                    dsimp only [B_b]
                    rw [reachBellmanMDP_congr_of_notMem (w₂ := fun y ↦
                      @ite _ (y = s) (Classical.propDecidable _) (valReach P obj s)
                        (obj.weight y)) hnins hnins rfl rfl rfl]
                    exact hself.symm.le
              have hiter_ge : ∀ (n : ℕ) (z : S),
                  valReach P obj z ≤ (B_b^[n] (valReach P obj)) z := fun n ↦ by
                induction n with
                | zero => exact fun _ ↦ le_rfl
                | succ k ihk =>
                  intro z
                  rw [Function.iterate_succ_apply']
                  exact (hstep_ge z).trans (reachBellmanMDP_mono ihk z)
              set N := Fintype.card S + 1
              have htend := (tendsto_pi_nhds.mp
                ((contractingWith_reachBellmanMDP_iterate (hC.makeAbsorbing s)
                  w_b).tendsto_iterate_fixedPoint (valReach P obj))) x
              exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ by
                rw [← Function.iterate_mul]; exact hiter_ge (N * k) x)
            have hlip_ba : valReachReduced P hC obj.weight s b x -
                valReachReduced P hC obj.weight s a x ≤ ε / 2 := by
              have h1 := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans
                (norm_valReachReduced_sub_le hC obj.weight s b a))
              rw [Pi.sub_apply, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h1
              exact h1.trans hab_le
            exact ⟨hsub_a, hsup_b, hlip_ba⟩
          refine ⟨fun x ↦ ?_, ?_⟩
          · obtain ⟨h1, h2, _⟩ := hmono_ab x
            exact ⟨max_le (hl₁u₁ x).1 ((hlow_br x).1.trans h1),
              le_min (hl₁u₁ x).2 (h2.trans (hhigh_br x).2)⟩
          · rw [pi_norm_le_iff_of_nonneg hε.le]
            intro x
            obtain ⟨h1, h2, hmid⟩ := hmono_ab x
            have he_low := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hlow_err)
            have he_high := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hhigh_err)
            rw [Pi.sub_apply] at he_low he_high
            have hlo_b := hlow_br x
            have hhi_b := hhigh_br x
            have hmax_r := le_max_right (l₁ x) ((subCall a (ε / 4)).1 x)
            have hmin_r := min_le_right (u₁ x) ((subCall b (ε / 4)).2 x)
            have hc1 := max_le (hl₁u₁ x).1 ((hlow_br x).1.trans h1)
            have hc2 := le_min (hl₁u₁ x).2 (h2.trans (hhigh_br x).2)
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
      · rw [dite_eq_right hne]
        have hallT : ∀ x : S, x ∈ obj.target := fun x ↦ by
          by_contra hx
          exact hne ⟨x, mem_nonTargetFinset.mpr hx⟩
        have heq0 : ‖u₁ - l₁‖ ≤ ε := by
          rw [pi_norm_le_iff_of_nonneg hε.le]
          intro x
          simp [l₁, u₁, Function.iterate_succ_apply', hallT x, hε.le]
        exact absurd heq0 hdone

/-- Initial SSP vectors at level bound `|S|` bracket `valSSP P obj` on every contracting MDP. -/
theorem initialSSP_card_brackets_val {P : MDP S} {obj : SSPObj P}
    (hC : P.IsContracting obj.target) (x : S) :
    initialLowerSSP obj x ≤ valSSP P obj x ∧
      valSSP P obj x ≤ initialUpperSSP P obj (Fintype.card S) x := by
  obtain ⟨_, _, σStar, hσStar⟩ := valSSP_isFixedPt_and_optimalStrategy hC
  let M := P.induceMC σStar
  let objM := obj.induceMC σStar
  have hMC : M.IsMarkovChain := P.isMarkovChain_induceMC σStar
  obtain ⟨hlo, hhi⟩ := initialSSP_brackets_val hMC (obj := objM) (hC.induceMC σStar) x
  have hvM : valSSP M objM x = valSSP P obj x := by
    rw [valSSP_eq_sspVal_of_isMarkovChain hMC, P.mcChain_induceMC σStar]
    exact hσStar x
  rw [hvM] at hlo hhi
  rw [initialLowerSSP_induceMC] at hlo
  rw [initialUpperSSP_induceMC] at hhi
  refine ⟨hlo, hhi.trans ?_⟩
  by_cases hx : x ∈ obj.target
  · simp [hx]
  · rw [initialUpperSSP_of_notMem P obj _ hx, initialUpperSSP_of_notMem P obj _ hx]
    have hk_le : M.mcNumLevels objM.target ≤ Fintype.card S :=
      numLevels_le_card M.mcChain objM.target
    exact div_le_div₀ (mul_nonneg obj.wMax_pos.le (by positivity))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hk_le 1)
        obj.wMax_pos.le)
      (pow_pos P.minTransProb_pos _)
      (pow_le_pow_of_le_one P.minTransProb_pos.le P.minTransProb_le_one hk_le)

/-- **Lemma 8 (`\label{Result: Correctness of practical guessing}`, `main.tex:969–973`, SSP)**:
for all parameters `K₁, K₂ : ℕ`, contracting MDP `P`, SSP objective `obj`, and tolerance `ε > 0`,
`pickVerifySSP K₁ K₂ P obj ε` terminates and returns `(l, u)` satisfying `l ≤ valSSP P obj ≤ u` and
`‖u - l‖ ≤ ε`. -/
theorem pickVerifySSP_correct (K₁ K₂ : ℕ) {P : MDP S} {obj : SSPObj P}
    (hC : P.IsContracting obj.target) {ε : ℝ} (hε : 0 < ε) :
    let out := pickVerifySSP K₁ K₂ P obj ε
    (∀ s, out.1 s ≤ valSSP P obj s ∧ valSSP P obj s ≤ out.2 s) ∧
      ‖out.2 - out.1‖ ≤ ε := by
  suffices ∀ (m : ℕ) {P : MDP S} {obj : SSPObj P} (hC : P.IsContracting obj.target),
      (nonTargetFinset obj.target).card ≤ m →
      ∀ {ε : ℝ}, 0 < ε → ∀ {l u : S → ℝ},
        (∀ x, l x ≤ valSSP P obj x ∧ valSSP P obj x ≤ u x) →
        let out := pickVerifySSPAux K₁ K₂ m P obj ε l u
        (∀ x, out.1 x ≤ valSSP P obj x ∧ valSSP P obj x ≤ out.2 x) ∧
          ‖out.2 - out.1‖ ≤ ε from
    this _ hC le_rfl hε (fun x ↦ initialSSP_card_brackets_val hC x)
  intro m
  induction m with
  | zero =>
    intro P obj hC hcard0 ε hε l u _
    have hallT : ∀ x : S, x ∈ obj.target := fun x ↦ by
      by_contra hx
      have hpos : 0 < (nonTargetFinset obj.target).card :=
        Finset.card_pos.mpr ⟨x, mem_nonTargetFinset.mpr hx⟩
      omega
    have hfix := (valSSP_isFixedPt_and_optimalStrategy hC).1
    refine ⟨fun x ↦ ?_, ?_⟩
    · have hvx : valSSP P obj x = obj.weight x := by
        rw [← hfix]; simp [hallT x]
      simp [pickVerifySSPAux, hallT x, hvx]
    · rw [pi_norm_le_iff_of_nonneg hε.le]
      intro x
      simp [pickVerifySSPAux, hallT x, hε.le]
  | succ m ih =>
    intro P obj hC hcard ε hε l u hlu
    dsimp only
    rw [pickVerifySSPAux]
    dsimp only
    set l₁ := (sspBellmanMDP P obj.target obj.weight)^[K₂ + 1] l
    set u₁ := (sspBellmanMDP P obj.target obj.weight)^[K₂ + 1] u
    have hfix := (valSSP_isFixedPt_and_optimalStrategy hC).1
    have hl₁u₁ : ∀ x, l₁ x ≤ valSSP P obj x ∧ valSSP P obj x ≤ u₁ x := by
      have hall : ∀ (k : ℕ) (x : S),
          (sspBellmanMDP P obj.target obj.weight)^[k] l x ≤
            (sspBellmanMDP P obj.target obj.weight)^[k] (valSSP P obj) x ∧
          (sspBellmanMDP P obj.target obj.weight)^[k] (valSSP P obj) x ≤
            (sspBellmanMDP P obj.target obj.weight)^[k] u x := by
        intro k
        induction k with
        | zero => exact hlu
        | succ k ihk =>
          intro x
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              Function.iterate_succ_apply']
          exact ⟨sspBellmanMDP_mono (fun y ↦ (ihk y).1) x,
            sspBellmanMDP_mono (fun y ↦ (ihk y).2) x⟩
      intro x
      have hfx := congrFun (Function.IsFixedPt.iterate hfix (K₂ + 1)) x
      exact ⟨(hall (K₂ + 1) x).1.trans_eq hfx, hfx.symm.trans_le (hall (K₂ + 1) x).2⟩
    by_cases hdone : ‖u₁ - l₁‖ ≤ ε
    · rw [ite_eq_left hdone]
      exact ⟨hl₁u₁, hdone⟩
    · rw [ite_eq_right hdone]
      by_cases hne : (nonTargetFinset obj.target).Nonempty
      · rw [dite_eq_left hne]
        set s := pickState P obj.target l₁ u₁ K₁ hne
        have hs_notT : s ∉ obj.target := pickState_notMem P obj.target l₁ u₁ K₁ hne
        have hcard_sub : ∀ γ : ℝ,
            (nonTargetFinset (obj.makeAbsorbing s γ).target).card ≤ m := fun γ ↦ by
          have hss : nonTargetFinset (insert s obj.target) ⊂ nonTargetFinset obj.target := by
            refine ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
            · exact mem_nonTargetFinset.mpr fun hxT ↦
                (mem_nonTargetFinset.mp hx) (Set.mem_insert_of_mem s hxT)
            · have hs_in : s ∈ nonTargetFinset obj.target := mem_nonTargetFinset.mpr hs_notT
              rw [← heq] at hs_in
              exact (mem_nonTargetFinset.mp hs_in) (Set.mem_insert s _)
          have hlt : (nonTargetFinset (obj.makeAbsorbing s γ).target).card <
              (nonTargetFinset obj.target).card := Finset.card_lt_card hss
          omega
        set εSub := ε * P.minTransProb ^ Fintype.card S / 8
        have hεSub_pos : 0 < εSub :=
          div_pos (mul_pos hε (pow_pos P.minTransProb_pos _)) (by norm_num)
        set subCall := fun γ ε' ↦
          pickVerifySSPAux K₁ K₂ m (P.makeAbsorbing s) (obj.makeAbsorbing s γ) ε'
            (initialLowerSSP (obj.makeAbsorbing s γ))
            (initialUpperSSP (P.makeAbsorbing s) (obj.makeAbsorbing s γ) (Fintype.card S))
        have hsub_spec : ∀ γ ε', 0 < ε' →
            (∀ x, (subCall γ ε').1 x ≤ valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s γ) x ∧
              valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s γ) x ≤ (subCall γ ε').2 x) ∧
            ‖(subCall γ ε').2 - (subCall γ ε').1‖ ≤ ε' := fun γ ε' hε' ↦
          ih (hC.makeAbsorbing s) (hcard_sub γ) hε'
            (fun x ↦ initialSSP_card_brackets_val (hC.makeAbsorbing s) x)
        set a₀ := max obj.wMin (l₁ s)
        set b₀ := u₁ s
        have ha₀_pos : 0 < a₀ := obj.wMin_pos.trans_le (le_max_left _ _)
        have ha₀_val : a₀ ≤ valSSP P obj s :=
          max_le (by simpa [hs_notT] using (initialSSP_card_brackets_val hC s).1) (hl₁u₁ s).1
        have hb₀_val : valSSP P obj s ≤ b₀ := (hl₁u₁ s).2
        set R := halveRounds (b₀ - a₀) ε
        have hloop_inv : ∀ (r : ℕ) {a b : ℝ},
            0 < a → a ≤ valSSP P obj s → valSSP P obj s ≤ b →
            match pickVerifySSPLoop subCall P obj s ε εSub r a b with
            | Sum.inl (lOut, uOut) =>
              (∀ x, lOut x ≤ valSSP P obj x ∧ valSSP P obj x ≤ uOut x) ∧ ‖uOut - lOut‖ ≤ ε
            | Sum.inr (a', b') =>
              0 < a' ∧ a' ≤ valSSP P obj s ∧ valSSP P obj s ≤ b' ∧
                b' - a' ≤ max (ε / 2) ((b - a) / (2 : ℝ) ^ r) := by
          intro r
          induction r with
          | zero =>
            intro a b ha0 hav hbv
            exact ⟨ha0, hav, hbv, by simp⟩
          | succ r ihr =>
            intro a b ha0 hav hbv
            rw [pickVerifySSPLoop]
            by_cases hstop : b - a ≤ ε / 2
            · rw [ite_eq_left hstop]
              exact ⟨ha0, hav, hbv, hstop.trans (le_max_left _ _)⟩
            · rw [ite_eq_right hstop]
              dsimp only
              push Not at hstop
              set γ := (a + b) / 2
              have hγ0 : 0 < γ := by dsimp [γ]; linarith
              obtain ⟨hsub_br, hsub_err⟩ := hsub_spec γ εSub hεSub_pos
              have hv_red_eq : valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s γ) =
                  valSSPReduced P hC obj.weight s γ :=
                (valSSPReduced_eq_valSSP hC s hγ0).symm
              have hlo_red : ∀ x, (subCall γ εSub).1 x ≤ valSSPReduced P hC obj.weight s γ x :=
                fun x ↦ hv_red_eq ▸ (hsub_br x).1
              have hhi_red : ∀ x, valSSPReduced P hC obj.weight s γ x ≤ (subCall γ εSub).2 x :=
                fun x ↦ hv_red_eq ▸ (hsub_br x).2
              rw [verifyGuessSSP]
              set γLow := sspBellmanMDP P obj.target obj.weight (subCall γ εSub).1 s
              set γHigh := sspBellmanMDP P obj.target obj.weight (subCall γ εSub).2 s
              by_cases hlow : γLow > γ
              · rw [ite_eq_left hlow]
                dsimp only
                have hv_gt : valSSP P obj s > γ := by
                  simpa using mdp_encompassing_lower_ssp hC s γ hlo_red le_rfl
                    (by simpa [γLow] using hlow)
                rcases hlp : pickVerifySSPLoop subCall P obj s ε εSub r γ b with
                  ⟨lOut, uOut⟩ | ⟨a', b'⟩
                · have hres := ihr hγ0 hv_gt.le hbv
                  rw [hlp] at hres
                  exact hres
                · have hres := ihr hγ0 hv_gt.le hbv
                  rw [hlp] at hres
                  obtain ⟨hp0, hp1, hp2, hp3⟩ := hres
                  refine ⟨hp0, hp1, hp2, hp3.trans ?_⟩
                  have hd : b - γ = (b - a) / 2 := by dsimp [γ]; ring
                  rw [hd, div_div, ← pow_succ']
              · rw [ite_eq_right hlow]
                by_cases hhigh : γHigh < γ
                · rw [ite_eq_left hhigh]
                  dsimp only
                  have hv_lt : valSSP P obj s < γ := by
                    simpa using mdp_encompassing_upper_ssp hC s γ hhi_red le_rfl
                      (by simpa [γHigh] using hhigh)
                  rcases hlp : pickVerifySSPLoop subCall P obj s ε εSub r a γ with
                    ⟨lOut, uOut⟩ | ⟨a', b'⟩
                  · have hres := ihr ha0 hav hv_lt.le
                    rw [hlp] at hres
                    exact hres
                  · have hres := ihr ha0 hav hv_lt.le
                    rw [hlp] at hres
                    obtain ⟨hp0, hp1, hp2, hp3⟩ := hres
                    refine ⟨hp0, hp1, hp2, hp3.trans ?_⟩
                    have hd : γ - a = (b - a) / 2 := by dsimp [γ]; ring
                    rw [hd, div_div, ← pow_succ']
                · rw [ite_eq_right hhigh]
                  dsimp only
                  push Not at hlow hhigh
                  have hgap : γHigh - γLow ≤ εSub := by
                    have hlip := norm_sspBellmanMDP_sub_le P obj.target obj.weight
                      (subCall γ εSub).2 (subCall γ εSub).1
                    have hpt :=
                      (le_abs_self _).trans ((norm_le_pi_norm _ s).trans (hlip.trans hsub_err))
                    rwa [Pi.sub_apply] at hpt
                  have hpow_pos : 0 < P.minTransProb ^ Fintype.card S :=
                    pow_pos P.minTransProb_pos _
                  have hv_lo := mdp_encompassing_lower_ssp hC s γ hlo_red
                    (by linarith : 0 ≤ ε / 4) (by dsimp [εSub] at hgap; nlinarith)
                  have hv_hi := mdp_encompassing_upper_ssp hC s γ hhi_red
                    (by linarith : 0 ≤ ε / 4) (by dsimp [εSub] at hgap; nlinarith)
                  have habs_val : |γ - valSSP P obj s| ≤ ε / 4 :=
                    abs_le.mpr ⟨by linarith, by linarith⟩
                  have hlip_red : ∀ x,
                      |valSSPReduced P hC obj.weight s γ x - valSSP P obj x| ≤ ε / 4 :=
                    fun x ↦ by
                      have h1 := (norm_le_pi_norm _ x).trans
                        (norm_valSSPReduced_sub_le hC obj.weight s γ (valSSP P obj s))
                      rw [valSSPReduced_self hC s, Pi.sub_apply, Real.norm_eq_abs] at h1
                      exact h1.trans habs_val
                  refine ⟨fun x ↦ ?_, ?_⟩
                  · by_cases hxT : x ∈ obj.target
                    · have hvx : valSSP P obj x = obj.weight x := by
                        rw [← hfix]; simp [hxT]
                      simp [hxT, hvx]
                    · simp only [ite_eq_right hxT]
                      have hx_lip := abs_le.mp (hlip_red x)
                      exact ⟨by linarith [hlo_red x], by linarith [hhi_red x]⟩
                  · rw [pi_norm_le_iff_of_nonneg hε.le]
                    intro x
                    by_cases hxT : x ∈ obj.target
                    · simp [hxT, hε.le]
                    · simp only [Pi.sub_apply, ite_eq_right hxT, Real.norm_eq_abs]
                      have he := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hsub_err)
                      rw [Pi.sub_apply] at he
                      have hle1 : P.minTransProb ^ Fintype.card S ≤ 1 :=
                        pow_le_one₀ P.minTransProb_pos.le P.minTransProb_le_one
                      have hnn : 0 ≤ (subCall γ εSub).2 x - (subCall γ εSub).1 x := by
                        linarith [hlo_red x, hhi_red x]
                      rw [abs_of_nonneg (by linarith)]
                      dsimp [εSub] at he
                      nlinarith
        rcases hlp : pickVerifySSPLoop subCall P obj s ε εSub R a₀ b₀ with
          ⟨lOut, uOut⟩ | ⟨a, b⟩
        · have hres := hloop_inv R ha₀_pos ha₀_val hb₀_val
          rw [hlp] at hres
          dsimp only at hres ⊢
          obtain ⟨hOut_br, hOut_err⟩ := hres
          refine ⟨fun x ↦ ⟨max_le (hl₁u₁ x).1 (hOut_br x).1,
            le_min (hl₁u₁ x).2 (hOut_br x).2⟩, ?_⟩
          rw [pi_norm_le_iff_of_nonneg hε.le]
          intro x
          have he := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hOut_err)
          rw [Pi.sub_apply] at he
          have h1 := max_le (hl₁u₁ x).1 (hOut_br x).1
          have h2 := le_min (hl₁u₁ x).2 (hOut_br x).2
          have h3 := le_max_right (l₁ x) (lOut x)
          have h4 := min_le_right (u₁ x) (uOut x)
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        · have hres := hloop_inv R ha₀_pos ha₀_val hb₀_val
          rw [hlp] at hres
          dsimp only at hres ⊢
          obtain ⟨ha0, hav, hbv, hab_w⟩ := hres
          have hab_le : b - a ≤ ε / 2 :=
            hab_w.trans (max_le le_rfl (halveRounds_spec (by linarith) hε).1)
          obtain ⟨hlow_br, hlow_err⟩ := hsub_spec a (ε / 4) (by linarith)
          obtain ⟨hhigh_br, hhigh_err⟩ := hsub_spec b (ε / 4) (by linarith)
          have hb0 : 0 < b := ha0.trans_le (hav.trans hbv)
          have hmono_ab : ∀ x,
              valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s a) x ≤ valSSP P obj x ∧
              valSSP P obj x ≤ valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s b) x ∧
              valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s b) x -
                valSSP (P.makeAbsorbing s) (obj.makeAbsorbing s a) x ≤ ε / 2 := by
            intro x
            rw [← valSSPReduced_eq_valSSP hC s ha0, ← valSSPReduced_eq_valSSP hC s hb0]
            have hsub_a : valSSPReduced P hC obj.weight s a x ≤ valSSP P obj x := by
              let w_a := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) a (obj.weight y)
              set B_a := sspBellmanMDP (P.makeAbsorbing s) (insert s obj.target) w_a
              have hstep_le : ∀ z, B_a (valSSP P obj) z ≤ valSSP P obj z := fun z ↦ by
                have hself := congrFun
                  (valSSPReduced_isFixedPt hC obj.weight s (valSSP P obj s)) z
                rw [valSSPReduced_self hC s] at hself
                by_cases hzs : z = s
                · subst hzs; simpa [B_a, w_a] using hav
                · by_cases hzT : z ∈ obj.target
                  · have hins : z ∈ insert s obj.target := Set.mem_insert_of_mem s hzT
                    simpa [B_a, w_a, hins, hzs] using hself.le
                  · have hnins : z ∉ insert s obj.target := fun h ↦ h.elim hzs hzT
                    dsimp only [B_a]
                    rw [sspBellmanMDP_congr_of_notMem (P₁ := P.makeAbsorbing s)
                      (P₂ := P.makeAbsorbing s) (w₁ := w_a) (w₂ := fun y ↦
                        @ite _ (y = s) (Classical.propDecidable _) (valSSP P obj s)
                          (obj.weight y)) hnins hnins (by simp [w_a, hzs]) rfl rfl rfl]
                    exact hself.le
              have hiter_le : ∀ (n : ℕ) (z : S),
                  (B_a^[n] (valSSP P obj)) z ≤ valSSP P obj z := fun n ↦ by
                induction n with
                | zero => exact fun _ ↦ le_rfl
                | succ k ihk =>
                  intro z
                  rw [Function.iterate_succ_apply']
                  exact (sspBellmanMDP_mono ihk z).trans (hstep_le z)
              set N := Fintype.card S + 1
              have htend := (tendsto_pi_nhds.mp
                ((contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s)
                  w_a).tendsto_iterate_fixedPoint (valSSP P obj))) x
              exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ by
                rw [← Function.iterate_mul]; exact hiter_le (N * k) x)
            have hsup_b : valSSP P obj x ≤ valSSPReduced P hC obj.weight s b x := by
              let w_b := fun y ↦ @ite _ (y = s) (Classical.propDecidable _) b (obj.weight y)
              set B_b := sspBellmanMDP (P.makeAbsorbing s) (insert s obj.target) w_b
              have hstep_ge : ∀ z, valSSP P obj z ≤ B_b (valSSP P obj) z := fun z ↦ by
                have hself := congrFun
                  (valSSPReduced_isFixedPt hC obj.weight s (valSSP P obj s)) z
                rw [valSSPReduced_self hC s] at hself
                by_cases hzs : z = s
                · subst hzs; simpa [B_b, w_b] using hbv
                · by_cases hzT : z ∈ obj.target
                  · have hins : z ∈ insert s obj.target := Set.mem_insert_of_mem s hzT
                    simpa [B_b, w_b, hins, hzs] using hself.symm.le
                  · have hnins : z ∉ insert s obj.target := fun h ↦ h.elim hzs hzT
                    dsimp only [B_b]
                    rw [sspBellmanMDP_congr_of_notMem (P₁ := P.makeAbsorbing s)
                      (P₂ := P.makeAbsorbing s) (w₁ := w_b) (w₂ := fun y ↦
                        @ite _ (y = s) (Classical.propDecidable _) (valSSP P obj s)
                          (obj.weight y)) hnins hnins (by simp [w_b, hzs]) rfl rfl rfl]
                    exact hself.symm.le
              have hiter_ge : ∀ (n : ℕ) (z : S),
                  valSSP P obj z ≤ (B_b^[n] (valSSP P obj)) z := fun n ↦ by
                induction n with
                | zero => exact fun _ ↦ le_rfl
                | succ k ihk =>
                  intro z
                  rw [Function.iterate_succ_apply']
                  exact (hstep_ge z).trans (sspBellmanMDP_mono ihk z)
              set N := Fintype.card S + 1
              have htend := (tendsto_pi_nhds.mp
                ((contractingWith_sspBellmanMDP_iterate (hC.makeAbsorbing s)
                  w_b).tendsto_iterate_fixedPoint (valSSP P obj))) x
              exact ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ by
                rw [← Function.iterate_mul]; exact hiter_ge (N * k) x)
            have hlip_ba : valSSPReduced P hC obj.weight s b x -
                valSSPReduced P hC obj.weight s a x ≤ ε / 2 := by
              have h1 := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans
                (norm_valSSPReduced_sub_le hC obj.weight s b a))
              rw [Pi.sub_apply, abs_of_nonneg (by linarith : 0 ≤ b - a)] at h1
              exact h1.trans hab_le
            exact ⟨hsub_a, hsup_b, hlip_ba⟩
          refine ⟨fun x ↦ ?_, ?_⟩
          · obtain ⟨h1, h2, _⟩ := hmono_ab x
            exact ⟨max_le (hl₁u₁ x).1 ((hlow_br x).1.trans h1),
              le_min (hl₁u₁ x).2 (h2.trans (hhigh_br x).2)⟩
          · rw [pi_norm_le_iff_of_nonneg hε.le]
            intro x
            obtain ⟨h1, h2, hmid⟩ := hmono_ab x
            have he_low := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hlow_err)
            have he_high := (le_abs_self _).trans ((norm_le_pi_norm _ x).trans hhigh_err)
            rw [Pi.sub_apply] at he_low he_high
            have hlo_b := hlow_br x
            have hhi_b := hhigh_br x
            have hmax_r := le_max_right (l₁ x) ((subCall a (ε / 4)).1 x)
            have hmin_r := min_le_right (u₁ x) ((subCall b (ε / 4)).2 x)
            have hc1 := max_le (hl₁u₁ x).1 ((hlow_br x).1.trans h1)
            have hc2 := le_min (hl₁u₁ x).2 (h2.trans (hhigh_br x).2)
            rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
      · rw [dite_eq_right hne]
        have hallT : ∀ x : S, x ∈ obj.target := fun x ↦ by
          by_contra hx
          exact hne ⟨x, mem_nonTargetFinset.mpr hx⟩
        have heq0 : ‖u₁ - l₁‖ ≤ ε := by
          rw [pi_norm_le_iff_of_nonneg hε.le]
          intro x
          simp [l₁, u₁, Function.iterate_succ_apply', hallT x, hε.le]
        exact absurd heq0 hdone

private def pracPairPMF {α : Type*} [DecidableEq α] (a b : α) (hne : a ≠ b) : PMF α :=
  ⟨fun x ↦ if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0, by
    have h1 := (hasSum_ite_eq a (1 / 2 : ℝ≥0∞)).add (hasSum_ite_eq b (1 / 2 : ℝ≥0∞))
    rw [ENNReal.add_halves] at h1
    refine h1.congr_fun fun x ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hne]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]⟩

@[simp] private theorem pracPairPMF_apply {α : Type*} [DecidableEq α] (a b : α) (hne : a ≠ b)
    (x : α) :
    pracPairPMF a b hne x = if x = a ∨ x = b then (1 / 2 : ℝ≥0∞) else 0 :=
  rfl

/-- **Non-vacuity witness for Lemma 8 (`pickVerifyReach_nonvacuous`)**: a genuine 3-state MDP (NOT a
Markov chain, with both a 2-action decision state and a probabilistic state) satisfying all
hypotheses of `pickVerifyReach_correct` and `pickVerifySSP_correct`. -/
theorem pickVerifyReach_nonvacuous :
    ∃ (P : MDP (Fin 3)) (objR : ReachObj P) (objS : SSPObj P),
      ¬ P.IsMarkovChain ∧ P.IsContracting objR.target ∧ P.minTransProb < 1 ∧
      ‖(pickVerifyReach 2 2 P objR (1 / 10)).2 - (pickVerifyReach 2 2 P objR (1 / 10)).1‖ ≤
        1 / 10 ∧
      ‖(pickVerifySSP 2 2 P objS (1 / 10)).2 - (pickVerifySSP 2 2 P objS (1 / 10)).1‖ ≤
        1 / 10 := by
  let p1 : PMF (Fin 3) := pracPairPMF 0 2 (by decide)
  let P : MDP (Fin 3) :=
    { isProb := fun x ↦ x == 1
      edges := fun x ↦ match x with
        | 0 => {0}
        | 1 => {0, 2}
        | 2 => {0, 1}
      prob := fun x ↦ if x = 1 then p1 else PMF.pure 0
      edges_nonempty := fun x ↦ by fin_cases x <;> simp
      edges_prob_iff := fun x hx y ↦ by
        have hx1 : x = 1 := by fin_cases x <;> simp at hx ⊢
        subst hx1; fin_cases y <;> simp [p1] }
  let objR : ReachObj P :=
    { target := {0}
      target_nonempty := ⟨0, rfl⟩
      target_absorbing := fun s hs ↦ by rcases hs with rfl; rfl
      weight := fun _ ↦ 1
      weight_nonneg := fun _ _ ↦ zero_le_one }
  let objS : SSPObj P :=
    { target := {0}
      target_nonempty := ⟨0, rfl⟩
      target_absorbing := fun s hs ↦ by rcases hs with rfl; rfl
      weight := fun _ ↦ 1
      weight_pos := fun _ ↦ zero_lt_one }
  have hnotMC : ¬ P.IsMarkovChain := by
    intro hMC
    obtain ⟨u, _, hu⟩ := hMC 2 rfl
    have h0 := hu 0 (by simp [P])
    have h1 := hu 1 (by simp [P])
    omega
  have hC : P.IsContracting {0} := by
    intro σ x
    fin_cases x
    · exact reachesSet_of_mem rfl
    · exact ⟨0, rfl,
        Relation.ReflTransGen.single (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, p1])⟩
    · rcases (by simpa [P] using σ.choose_mem 2 rfl : σ.choose 2 = 0 ∨ σ.choose 2 = 1) with
        h20 | h21
      · exact ⟨0, rfl,
          Relation.ReflTransGen.single (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h20])⟩
      · refine ⟨0, rfl, Relation.ReflTransGen.head (b := 1)
          (by rw [P.inducedChain_of_not_isProb σ rfl]; simp [h21]) ?_⟩
        exact Relation.ReflTransGen.single (by rw [P.inducedChain_of_isProb σ rfl]; simp [P, p1])
  have hmin : P.minTransProb < 1 := by
    have hle := P.minTransProb_le_prob (s := 1) (s' := 0) rfl (by simp [P, p1])
    have hp10 : (P.prob 1 0).toReal = 1 / 2 := by simp [P, p1]
    linarith
  exact ⟨P, objR, objS, hnotMC, hC, hmin,
    (pickVerifyReach_correct 2 2 hC (by norm_num)).2,
    (pickVerifySSP_correct 2 2 hC (by norm_num)).2⟩

end PracticalGuessingMDP

end Papers.arxiv_2505_06769
