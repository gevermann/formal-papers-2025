module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.ORSP
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Grammar-to-ORSP Reduction (`lem:grammar_ORSP`, `main.tex:301-334`)

This module formalizes Lemma `lem:grammar_ORSP`: any single-string context-free grammar `G` of size
`g'` generating the ORSP string `orspString Q` yields a straight-line semigroup circuit solving `Q`
with at most `5 * g'` semigroup operations (via CFG-to-SLP conversion, bottom-up `head`/`tail`
dynamic programming over nonterminals, and splitting-rule extraction across unique delimiters).
-/

namespace Papers.arxiv_2506_20107

open ContextFreeGrammar

public section

/-! ## Non-Delimiter Prefix/Suffix Helpers (`main.tex:307-325`) -/

private def headNonDelim (m : ℕ) (w : List ℕ) : List ℕ :=
  w.takeWhile (fun c ↦ decide (c < m))

private def tailNonDelim (m : ℕ) (w : List ℕ) : List ℕ :=
  (w.reverse.takeWhile (fun c ↦ decide (c < m))).reverse

private def hasDelim (m : ℕ) (w : List ℕ) : Bool :=
  w.any (fun c ↦ decide (m ≤ c))

private theorem hasDelim_eq_true_iff (m : ℕ) (w : List ℕ) :
    hasDelim m w = true ↔ ∃ c ∈ w, m ≤ c := by
  simp only [hasDelim, List.any_eq_true, decide_eq_true_eq]

private theorem hasDelim_eq_false_iff (m : ℕ) (w : List ℕ) :
    hasDelim m w = false ↔ ∀ c ∈ w, c < m := by
  rw [Bool.eq_false_iff, ne_eq, hasDelim_eq_true_iff]
  push Not
  rfl

private theorem mem_takeWhile_pred {α : Type*} {p : α → Bool} {w : List α} {x : α}
    (hx : x ∈ w.takeWhile p) : p x = true := by
  induction w with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    split at hx
    · rename_i hpa
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hpa
      · exact ih hrest
    · simp at hx

private theorem takeWhile_of_forall {α : Type*} {p : α → Bool} {w : List α}
    (h : ∀ x ∈ w, p x = true) : w.takeWhile p = w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    simp only [List.takeWhile_cons, h a List.mem_cons_self, ↓reduceIte,
      ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))]

private theorem mem_headNonDelim_lt (m : ℕ) (w : List ℕ) {c : ℕ}
    (hc : c ∈ headNonDelim m w) : c < m := by
  simpa only [decide_eq_true_eq] using mem_takeWhile_pred hc

private theorem mem_tailNonDelim_lt (m : ℕ) (w : List ℕ) {c : ℕ}
    (hc : c ∈ tailNonDelim m w) : c < m := by
  simp only [tailNonDelim, List.mem_reverse] at hc
  simpa only [decide_eq_true_eq] using mem_takeWhile_pred hc

private theorem headNonDelim_append (m : ℕ) (u v : List ℕ) :
    headNonDelim m (u ++ v) =
      if hasDelim m u then headNonDelim m u else u ++ headNonDelim m v := by
  induction u with
  | nil => simp [headNonDelim, hasDelim]
  | cons a as ih =>
    by_cases ha : a < m
    · have ha_dec : decide (a < m) = true := decide_eq_true ha
      have ha_ge : decide (m ≤ a) = false := decide_eq_false (by omega)
      simp only [List.cons_append, headNonDelim, List.takeWhile_cons, ha_dec, ↓reduceIte,
        hasDelim, List.any_cons, ha_ge, Bool.false_or]
      change a :: headNonDelim m (as ++ v) =
        if hasDelim m as = true then a :: headNonDelim m as else a :: (as ++ headNonDelim m v)
      rw [ih]
      split_ifs <;> rfl
    · have ha_dec : decide (a < m) = false := decide_eq_false ha
      have ha_ge : decide (m ≤ a) = true := decide_eq_true (by omega)
      simp [headNonDelim, hasDelim, ha_dec, ha_ge]

private theorem tailNonDelim_append (m : ℕ) (u v : List ℕ) :
    tailNonDelim m (u ++ v) =
      if hasDelim m v then tailNonDelim m v else tailNonDelim m u ++ v := by
  have hhd := headNonDelim_append m v.reverse u.reverse
  have hdel : hasDelim m v.reverse = hasDelim m v := by
    apply Bool.eq_iff_iff.mpr
    simp only [hasDelim_eq_true_iff, List.mem_reverse]
  simp only [tailNonDelim, List.reverse_append]
  change (headNonDelim m (v.reverse ++ u.reverse)).reverse = _
  rw [hhd, hdel]
  split_ifs
  · rfl
  · simp [headNonDelim, List.reverse_append]

private theorem headNonDelim_of_not_hasDelim (m : ℕ) {w : List ℕ} (h : hasDelim m w = false) :
    headNonDelim m w = w :=
  takeWhile_of_forall fun x hx ↦ decide_eq_true ((hasDelim_eq_false_iff m w).mp h x hx)

private theorem tailNonDelim_of_not_hasDelim (m : ℕ) {w : List ℕ} (h : hasDelim m w = false) :
    tailNonDelim m w = w := by
  have hrev := takeWhile_of_forall (p := fun c ↦ decide (c < m)) (w := w.reverse)
    (fun x hx ↦ decide_eq_true ((hasDelim_eq_false_iff m w).mp h x (List.mem_reverse.mp hx)))
  simp [tailNonDelim, hrev]

/-! ## Distinct-Character Lower Bound on CFG Size (`main.tex:306`) -/

private theorem mem_expand_implies_mem_rule {α : Type*} {G : SingleStringCFG α} {X : G.NT} {c : α}
    (hc : c ∈ G.expand X) : ∃ Y : G.NT, Symbol.terminal c ∈ G.rule Y := by
  refine WellFounded.induction
    (C := fun A : G.NT ↦ c ∈ G.expand A → ∃ Y : G.NT, Symbol.terminal c ∈ G.rule Y)
    G.acyclic X ?_ hc
  intro A ih hmem
  rw [SingleStringCFG.expand_eq] at hmem
  have hsym : ∀ syms : List (Symbol α G.NT), (∀ s ∈ syms, s ∈ G.rule A) →
      c ∈ G.expandSymbols syms → ∃ Y : G.NT, Symbol.terminal c ∈ G.rule Y := by
    intro syms
    induction syms with
    | nil => intro _ h; rw [SingleStringCFG.expandSymbols_nil] at h; exact nomatch h
    | cons s ss ihs =>
      intro hsub h
      cases s with
      | terminal a =>
        rw [SingleStringCFG.expandSymbols_cons_terminal, List.mem_cons] at h
        rcases h with rfl | hrest
        · exact ⟨A, hsub _ List.mem_cons_self⟩
        · exact ihs (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) hrest
      | nonterminal Z =>
        rw [SingleStringCFG.expandSymbols_cons_nonterminal, List.mem_append] at h
        rcases h with hZ | hrest
        · exact ih Z (hsub _ List.mem_cons_self) hZ
        · exact ihs (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) hrest
  exact hsym (G.rule A) (fun _ h ↦ h) hmem

/-- Distinct-character lower bound (`main.tex:306`): every CFG producing `orspString Q` has size
at least `2 * m + 1`. -/
theorem two_mul_add_one_le_cfg_size {m : ℕ} (Q : ORSPInstance m) (G : SingleStringCFG ℕ)
    (hexp : G.expand G.start = orspString Q) : 2 * m + 1 ≤ G.size := by
  classical
  have hall_mem : ∀ c < 2 * m + 1, c ∈ orspString Q := by
    intro c hc
    simp only [orspString_eq, List.mem_append, List.mem_range, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_cons]
    by_cases h1 : c < m
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : c < 2 * m
      · exact Or.inl (Or.inr ⟨⟨c - m, by omega⟩, Or.inl (by dsimp only; omega)⟩)
      · exact Or.inr (Or.inl (by omega))
  let allSyms : List (Symbol ℕ G.NT) := (Finset.univ : Finset G.NT).toList.flatMap G.rule
  let termChars : List ℕ := allSyms.filterMap fun s ↦
    match s with | .terminal c => some c | .nonterminal _ => none
  have hsub : Finset.range (2 * m + 1) ⊆ termChars.toFinset := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hmem : c ∈ G.expand G.start := by rw [hexp]; exact hall_mem c hc
    rcases mem_expand_implies_mem_rule hmem with ⟨Y, hY⟩
    simp only [termChars, List.mem_toFinset, List.mem_filterMap]
    refine ⟨Symbol.terminal c, ?_, rfl⟩
    simp only [allSyms, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨Y, hY⟩
  have hcard : 2 * m + 1 ≤ allSyms.length := by
    calc 2 * m + 1
        = (Finset.range (2 * m + 1)).card := (Finset.card_range _).symm
      _ ≤ termChars.toFinset.card := Finset.card_le_card hsub
      _ ≤ termChars.length := List.toFinset_card_le _
      _ ≤ allSyms.length := List.length_filterMap_le _ _
  have hall_len : allSyms.length = G.size := by
    rw [SingleStringCFG.size_eq_sum]
    simp only [allSyms, List.length_flatMap]
    have h1 := List.sum_toFinset (fun A : G.NT ↦ (G.rule A).length)
      (Finset.nodup_toList (Finset.univ : Finset G.NT))
    simpa only [Finset.toList_toFinset] using h1.symm
  omega

/-! ## Private Incremental Gate Builder for Bottom-Up Circuit Construction -/

private structure CircuitBuilder (n : ℕ) where
  gates : List (ℕ × ℕ)
  valid : ∀ (g : ℕ) (hg : g < gates.length),
    (gates[g]'hg).1 < n + g ∧ (gates[g]'hg).2 < n + g

private def CircuitBuilder.empty (n : ℕ) : CircuitBuilder n where
  gates := []
  valid := fun _ hg ↦ (Nat.not_lt_zero _ hg).elim

private def CircuitBuilder.push {n : ℕ} (B : CircuitBuilder n) (u v : ℕ)
    (hu : u < n + B.gates.length) (hv : v < n + B.gates.length) : CircuitBuilder n where
  gates := B.gates ++ [(u, v)]
  valid := by
    intro g hg
    rw [List.length_append, List.length_singleton] at hg
    by_cases hlt : g < B.gates.length
    · rw [List.getElem_append_left hlt]
      exact B.valid g hlt
    · have heq : g = B.gates.length := by omega
      subst heq
      rw [List.getElem_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using And.intro hu hv

private def CircuitBuilder.toCircuit {n m : ℕ} (B : CircuitBuilder n)
    (outs : Fin m → Fin (n + B.gates.length)) : SemigroupCircuit n m where
  numGates := B.gates.length
  gates := fun g ↦
    (⟨(B.gates[g.1]'g.2).1, (B.valid g.1 g.2).1⟩, ⟨(B.gates[g.1]'g.2).2, (B.valid g.1 g.2).2⟩)
  outputs := outs

private def CircuitBuilder.eval {X : Type*} [Semigroup X] {n : ℕ} (B : CircuitBuilder n)
    (a : Fin n → X) (k : ℕ) (hk : k < n + B.gates.length) : X :=
  if h : k < n then
    a ⟨k, h⟩
  else
    let g := k - n
    have hg : g < B.gates.length := by omega
    let p := B.gates[g]'hg
    B.eval a p.1 (lt_trans (B.valid g hg).1 (by omega)) *
      B.eval a p.2 (lt_trans (B.valid g hg).2 (by omega))
termination_by k
decreasing_by
  · exact lt_of_lt_of_le (B.valid (k - n) (by omega)).1 (by omega)
  · exact lt_of_lt_of_le (B.valid (k - n) (by omega)).2 (by omega)

private theorem CircuitBuilder.eval_input {X : Type*} [Semigroup X] {n : ℕ} (B : CircuitBuilder n)
    (a : Fin n → X) (j : ℕ) (hj : j < n) : B.eval a j (by omega) = a ⟨j, hj⟩ := by
  rw [CircuitBuilder.eval]
  simp only [hj, ↓reduceDIte]

private theorem CircuitBuilder.eval_toCircuit {X : Type*} [Semigroup X] {n m : ℕ}
    (B : CircuitBuilder n) (outs : Fin m → Fin (n + B.gates.length)) (a : Fin n → X)
    (k : Fin (n + B.gates.length)) :
    (B.toCircuit outs).eval a k = B.eval a k.1 k.2 := by
  suffices h : ∀ (t : ℕ) (ht : t < n + B.gates.length),
      (B.toCircuit outs).eval a ⟨t, ht⟩ = B.eval a t ht from h k.1 k.2
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    have hng : (B.toCircuit outs).numGates = B.gates.length := rfl
    by_cases hlt : t < n
    · rw [SemigroupCircuit.eval_input (B.toCircuit outs) a ⟨t, hlt⟩,
        B.eval_input a t hlt]
    · have hg : t - n < B.gates.length := by omega
      have h1lt := (B.valid (t - n) hg).1
      have h2lt := (B.valid (t - n) hg).2
      have hfin : (⟨t, ht⟩ : Fin (n + (B.toCircuit outs).numGates)) =
          ⟨n + (⟨t - n, hg⟩ : Fin (B.toCircuit outs).numGates).1, by dsimp only; omega⟩ := by
        ext; dsimp only; omega
      rw [hfin, SemigroupCircuit.eval_gate (B.toCircuit outs) a ⟨t - n, hg⟩]
      conv_rhs => rw [CircuitBuilder.eval]
      simp only [hlt, ↓reduceDIte]
      have h1 := ih (B.gates[t - n]'hg).1 (by omega) (by omega)
      have h2 := ih (B.gates[t - n]'hg).2 (by omega) (by omega)
      exact congrArg₂ (· * ·) h1 h2

private theorem CircuitBuilder.eval_push_old {X : Type*} [Semigroup X] {n : ℕ}
    (B : CircuitBuilder n) {u v : ℕ} (hu : u < n + B.gates.length) (hv : v < n + B.gates.length)
    (a : Fin n → X) (k : ℕ) (hk : k < n + B.gates.length) :
    (B.push u v hu hv).eval a k (by simp [CircuitBuilder.push]; omega) = B.eval a k hk := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [CircuitBuilder.eval, CircuitBuilder.eval]
    split_ifs with hlt
    · rfl
    · have hg : k - n < B.gates.length := by omega
      have hget : (B.push u v hu hv).gates[k - n]'(by simp [CircuitBuilder.push]; omega) =
          B.gates[k - n]'hg := by
        simp only [CircuitBuilder.push, List.getElem_append_left hg]
      have h1 := (B.valid (k - n) hg).1
      have h2 := (B.valid (k - n) hg).2
      simp only [hget, ih (B.gates[k - n]'hg).1 (by omega) (by omega),
        ih (B.gates[k - n]'hg).2 (by omega) (by omega)]

private theorem CircuitBuilder.eval_push_last {X : Type*} [Semigroup X] {n : ℕ}
    (B : CircuitBuilder n) {u v : ℕ} (hu : u < n + B.gates.length) (hv : v < n + B.gates.length)
    (a : Fin n → X) :
    (B.push u v hu hv).eval a (n + B.gates.length) (by simp [CircuitBuilder.push]) =
      B.eval a u hu * B.eval a v hv := by
  conv_lhs => rw [CircuitBuilder.eval]
  have hnot : ¬ (n + B.gates.length < n) := by omega
  simp only [hnot, ↓reduceDIte]
  have hget : (B.push u v hu hv).gates[n + B.gates.length - n]'(by simp [CircuitBuilder.push]) =
      (u, v) := by
    simp only [Nat.add_sub_cancel_left, CircuitBuilder.push, List.getElem_append_right le_rfl,
      Nat.sub_self, List.getElem_cons_zero]
  simp only [hget]
  rw [B.eval_push_old hu hv a u hu, B.eval_push_old hu hv a v hv]

/-! ## Bottom-Up SLP `head`/`tail` Dynamic Programming (`main.tex:309-325`) -/

private def slpHeight {α : Type*} (S : SLP α) (X : S.NT) : ℕ :=
  S.acyclic.fix
    (fun A rec ↦
      match h : S.rule A with
      | .term _ => 0
      | .bin l r => max (rec l (by simp only [h, true_or])) (rec r (by simp only [h, or_true])) + 1)
    X

private theorem slpHeight_bin {α : Type*} (S : SLP α) {X l r : S.NT} (h : S.rule X = .bin l r) :
    slpHeight S l < slpHeight S X ∧ slpHeight S r < slpHeight S X := by
  have heq : slpHeight S X = max (slpHeight S l) (slpHeight S r) + 1 := by
    conv_lhs => unfold slpHeight; rw [WellFounded.fix_eq]
    split
    · rename_i c hc; rw [h] at hc; exact nomatch hc
    · rename_i l' r' hc; rw [h] at hc; injection hc with h1 h2; subst h1; subst h2; rfl
  omega

private structure SLPDpState (m : ℕ) (S : SLP ℕ) where
  B : CircuitBuilder m
  done : Finset S.NT
  headWire : S.NT → Option ℕ
  tailWire : S.NT → Option ℕ

private def SLPDpState.Valid.{u} {m : ℕ} {S : SLP ℕ} (st : SLPDpState m S) : Prop :=
  ∀ X ∈ st.done,
    (∀ hne : headNonDelim m (S.expand X) ≠ [],
      ∃ w, st.headWire X = some w ∧ ∃ hw : w < m + st.B.gates.length,
        ∀ {Y : Type u} [Semigroup Y] (a : Fin m → Y),
          st.B.eval a w hw = listProd a (headNonDelim m (S.expand X)) hne
            (fun _ hc ↦ mem_headNonDelim_lt m _ hc)) ∧
    (∀ hne : tailNonDelim m (S.expand X) ≠ [],
      ∃ w, st.tailWire X = some w ∧ ∃ hw : w < m + st.B.gates.length,
        ∀ {Y : Type u} [Semigroup Y] (a : Fin m → Y),
          st.B.eval a w hw = listProd a (tailNonDelim m (S.expand X)) hne
            (fun _ hc ↦ mem_tailNonDelim_lt m _ hc))

private def slpDpStep {m : ℕ} (S : SLP ℕ) (st : SLPDpState m S) (X : S.NT) : SLPDpState m S :=
  match S.rule X with
  | .term c =>
    let wOpt := if c < m then some c else none
    { B := st.B
      done := insert X st.done
      headWire := Function.update st.headWire X wOpt
      tailWire := Function.update st.tailWire X wOpt }
  | .bin Y Z =>
    let (B1, hwX) : CircuitBuilder m × Option ℕ :=
      if hasDelim m (S.expand Y) || (headNonDelim m (S.expand Z)).isEmpty then
        (st.B, st.headWire Y)
      else
        match st.headWire Y, st.headWire Z with
        | some wy, some wz =>
          if hvalid : wy < m + st.B.gates.length ∧ wz < m + st.B.gates.length then
            (st.B.push wy wz hvalid.1 hvalid.2, some (m + st.B.gates.length))
          else (st.B, st.headWire Y)
        | _, _ => (st.B, st.headWire Y)
    let (B2, twX) : CircuitBuilder m × Option ℕ :=
      if hasDelim m (S.expand Z) || (tailNonDelim m (S.expand Y)).isEmpty then
        (B1, st.tailWire Z)
      else
        match st.tailWire Y, st.tailWire Z with
        | some wy, some wz =>
          if hvalid : wy < m + B1.gates.length ∧ wz < m + B1.gates.length then
            (B1.push wy wz hvalid.1 hvalid.2, some (m + B1.gates.length))
          else (B1, st.tailWire Z)
        | _, _ => (B1, st.tailWire Z)
    { B := B2
      done := insert X st.done
      headWire := Function.update st.headWire X hwX
      tailWire := Function.update st.tailWire X twX }

private theorem slpDpStep_spec.{u} {m : ℕ} (S : SLP ℕ) (st : SLPDpState m S) (X : S.NT)
    (hv : SLPDpState.Valid.{u} st) (hnot : X ∉ st.done)
    (hdeps : ∀ Y Z, S.rule X = .bin Y Z → Y ∈ st.done ∧ Z ∈ st.done) :
    let st' := slpDpStep S st X
    SLPDpState.Valid.{u} st' ∧ st'.done = insert X st.done ∧
      st'.B.gates.length ≤ st.B.gates.length + 2 := by
  unfold slpDpStep
  cases hrule : S.rule X with
  | term c =>
    dsimp only
    have hexp : S.expand X = [c] := SLP.expand_term S hrule
    refine ⟨?_, rfl, by omega⟩
    intro A hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hAold
    · constructor <;> intro hne
      · have hclt : c < m := by
          by_contra hge; simp [hexp, headNonDelim, hge] at hne
        refine ⟨c, by simp [Function.update_self, hclt], by omega, ?_⟩
        intro α _ a
        rw [st.B.eval_input a c hclt]
        have hhd : headNonDelim m (S.expand A) = [c] := by simp [hexp, headNonDelim, hclt]
        simp only [hhd]
        exact (listProd_singleton a c hclt).symm
      · have hclt : c < m := by
          by_contra hge; simp [hexp, tailNonDelim, hge] at hne
        refine ⟨c, by simp [Function.update_self, hclt], by omega, ?_⟩
        intro α _ a
        rw [st.B.eval_input a c hclt]
        have htl : tailNonDelim m (S.expand A) = [c] := by simp [hexp, tailNonDelim, hclt]
        simp only [htl]
        exact (listProd_singleton a c hclt).symm
    · have hneAX : A ≠ X := fun h ↦ hnot (h ▸ hAold)
      simpa only [Function.update_of_ne hneAX] using hv A hAold
  | bin Y Z =>
    dsimp only
    have hYZ := hdeps Y Z hrule
    have hY_valid := hv Y hYZ.1
    have hZ_valid := hv Z hYZ.2
    have hexp : S.expand X = S.expand Y ++ S.expand Z := SLP.expand_bin S hrule
    set res1 : CircuitBuilder m × Option ℕ :=
      if hasDelim m (S.expand Y) || (headNonDelim m (S.expand Z)).isEmpty then (st.B, st.headWire Y)
      else match st.headWire Y, st.headWire Z with
        | some wy, some wz =>
          if hvalid : wy < m + st.B.gates.length ∧ wz < m + st.B.gates.length then
            (st.B.push wy wz hvalid.1 hvalid.2, some (m + st.B.gates.length))
          else (st.B, st.headWire Y)
        | _, _ => (st.B, st.headWire Y)
    let P1 : CircuitBuilder m × Option ℕ → Prop := fun p ↦
      ∃ (hle1 : st.B.gates.length ≤ p.1.gates.length),
        p.1.gates.length ≤ st.B.gates.length + 1 ∧
        (∀ {α : Type u} [Semigroup α] (a : Fin m → α) (k : ℕ) (hk : k < m + st.B.gates.length),
          p.1.eval a k (by omega) = st.B.eval a k hk) ∧
        (∀ hne : headNonDelim m (S.expand X) ≠ [],
          ∃ w, p.2 = some w ∧ ∃ hw : w < m + p.1.gates.length,
            ∀ {α : Type u} [Semigroup α] (a : Fin m → α),
              p.1.eval a w hw = listProd a (headNonDelim m (S.expand X)) hne
                (fun _ hc ↦ mem_headNonDelim_lt m _ hc))
    have hres1 : P1 res1 := by
      have hhdX : headNonDelim m (S.expand X) =
          if hasDelim m (S.expand Y) then headNonDelim m (S.expand Y)
          else S.expand Y ++ headNonDelim m (S.expand Z) := by
        rw [hexp, headNonDelim_append]
      by_cases hcond : (hasDelim m (S.expand Y) || (headNonDelim m (S.expand Z)).isEmpty) = true
      · have h1 : res1 = (st.B, st.headWire Y) := by simp [res1, hcond]
        rw [h1]
        refine ⟨le_rfl, by dsimp only; omega, fun _ _ _ ↦ rfl, ?_⟩
        intro hne
        have hhd_eq : headNonDelim m (S.expand X) = headNonDelim m (S.expand Y) := by
          rcases Bool.or_eq_true_iff.mp hcond with hdelY | hZemp
          · simp [hhdX, hdelY]
          · have hZnil : headNonDelim m (S.expand Z) = [] := List.isEmpty_iff.mp hZemp
            by_cases hdelY : hasDelim m (S.expand Y) = true
            · simp [hhdX, hdelY]
            · have hdelYf : hasDelim m (S.expand Y) = false := Bool.eq_false_iff.mpr hdelY
              simp [hhdX, hdelYf, hZnil, headNonDelim_of_not_hasDelim m hdelYf]
        rcases hY_valid.1 (hhd_eq ▸ hne) with ⟨w, hw_eq, hw_lt, hw_ev⟩
        exact ⟨w, hw_eq, hw_lt, fun a ↦ by simp only [hhd_eq]; exact hw_ev a⟩
      · have hnot_or := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hcond)
        have hdelYf : hasDelim m (S.expand Y) = false := hnot_or.1
        have hZne : headNonDelim m (S.expand Z) ≠ [] := by
          intro hnil; rw [hnil] at hnot_or; simp at hnot_or
        have hYhd : headNonDelim m (S.expand Y) = S.expand Y :=
          headNonDelim_of_not_hasDelim m hdelYf
        have hYne : headNonDelim m (S.expand Y) ≠ [] := by rw [hYhd]; exact S.expand_ne_nil Y
        rcases hY_valid.1 hYne with ⟨wy, hwy_eq, hwy_lt, hwy_ev⟩
        rcases hZ_valid.1 hZne with ⟨wz, hwz_eq, hwz_lt, hwz_ev⟩
        have h1 : res1 = (st.B.push wy wz hwy_lt hwz_lt, some (m + st.B.gates.length)) := by
          simp [res1, hcond, hwy_eq, hwz_eq, hwy_lt, hwz_lt]
        rw [h1]
        have hlen_push : (st.B.push wy wz hwy_lt hwz_lt).gates.length = st.B.gates.length + 1 := by
          simp [CircuitBuilder.push]
        refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · intro α _ a k hk
          exact st.B.eval_push_old hwy_lt hwz_lt a k hk
        · intro hne
          refine ⟨m + st.B.gates.length, rfl, by dsimp only; omega, ?_⟩
          intro α _ a
          have hhd_eq : headNonDelim m (S.expand X) =
              headNonDelim m (S.expand Y) ++ headNonDelim m (S.expand Z) := by
            simp [hhdX, hdelYf, hYhd]
          dsimp only
          rw [st.B.eval_push_last hwy_lt hwz_lt a, hwy_ev a, hwz_ev a]
          have happ := listProd_append a hYne hZne
            (fun _ hc ↦ mem_headNonDelim_lt m _ hc) (fun _ hc ↦ mem_headNonDelim_lt m _ hc)
          simpa only [hhd_eq] using happ.symm
    rcases hres1 with ⟨hle1, hlen1, hpres1, hhead1⟩
    set res2 : CircuitBuilder m × Option ℕ :=
      if hasDelim m (S.expand Z) || (tailNonDelim m (S.expand Y)).isEmpty then
        (res1.1, st.tailWire Z)
      else match st.tailWire Y, st.tailWire Z with
        | some wy, some wz =>
          if hvalid : wy < m + res1.1.gates.length ∧ wz < m + res1.1.gates.length then
            (res1.1.push wy wz hvalid.1 hvalid.2, some (m + res1.1.gates.length))
          else (res1.1, st.tailWire Z)
        | _, _ => (res1.1, st.tailWire Z)
    let P2 : CircuitBuilder m × Option ℕ → Prop := fun p ↦
      ∃ (hle2 : res1.1.gates.length ≤ p.1.gates.length),
        p.1.gates.length ≤ res1.1.gates.length + 1 ∧
        (∀ {α : Type u} [Semigroup α] (a : Fin m → α) (k : ℕ) (hk : k < m + res1.1.gates.length),
          p.1.eval a k (by omega) = res1.1.eval a k hk) ∧
        (∀ hne : tailNonDelim m (S.expand X) ≠ [],
          ∃ w, p.2 = some w ∧ ∃ hw : w < m + p.1.gates.length,
            ∀ {α : Type u} [Semigroup α] (a : Fin m → α),
              p.1.eval a w hw = listProd a (tailNonDelim m (S.expand X)) hne
                (fun _ hc ↦ mem_tailNonDelim_lt m _ hc))
    have hres2 : P2 res2 := by
      have htlX : tailNonDelim m (S.expand X) =
          if hasDelim m (S.expand Z) then tailNonDelim m (S.expand Z)
          else tailNonDelim m (S.expand Y) ++ S.expand Z := by
        rw [hexp, tailNonDelim_append]
      by_cases hcond : (hasDelim m (S.expand Z) || (tailNonDelim m (S.expand Y)).isEmpty) = true
      · have h2 : res2 = (res1.1, st.tailWire Z) := by simp [res2, hcond]
        rw [h2]
        refine ⟨le_rfl, by dsimp only; omega, fun _ _ _ ↦ rfl, ?_⟩
        intro hne
        have htl_eq : tailNonDelim m (S.expand X) = tailNonDelim m (S.expand Z) := by
          rcases Bool.or_eq_true_iff.mp hcond with hdelZ | hYemp
          · simp [htlX, hdelZ]
          · have hYnil : tailNonDelim m (S.expand Y) = [] := List.isEmpty_iff.mp hYemp
            by_cases hdelZ : hasDelim m (S.expand Z) = true
            · simp [htlX, hdelZ]
            · have hdelZf : hasDelim m (S.expand Z) = false := Bool.eq_false_iff.mpr hdelZ
              simp [htlX, hdelZf, hYnil, tailNonDelim_of_not_hasDelim m hdelZf]
        rcases hZ_valid.2 (htl_eq ▸ hne) with ⟨w, hw_eq, hw_lt, hw_ev⟩
        refine ⟨w, hw_eq, by dsimp only; omega, fun a ↦ ?_⟩
        dsimp only
        rw [hpres1 a w hw_lt]
        simp only [htl_eq]
        exact hw_ev a
      · have hnot_or := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hcond)
        have hdelZf : hasDelim m (S.expand Z) = false := hnot_or.1
        have hYne : tailNonDelim m (S.expand Y) ≠ [] := by
          intro hnil; rw [hnil] at hnot_or; simp at hnot_or
        have hZtl : tailNonDelim m (S.expand Z) = S.expand Z :=
          tailNonDelim_of_not_hasDelim m hdelZf
        have hZne : tailNonDelim m (S.expand Z) ≠ [] := by rw [hZtl]; exact S.expand_ne_nil Z
        rcases hY_valid.2 hYne with ⟨wy, hwy_eq, hwy_lt, hwy_ev⟩
        rcases hZ_valid.2 hZne with ⟨wz, hwz_eq, hwz_lt, hwz_ev⟩
        have hwy_lt1 : wy < m + res1.1.gates.length := by omega
        have hwz_lt1 : wz < m + res1.1.gates.length := by omega
        have h2 : res2 = (res1.1.push wy wz hwy_lt1 hwz_lt1, some (m + res1.1.gates.length)) := by
          simp [res2, hcond, hwy_eq, hwz_eq, hwy_lt1, hwz_lt1]
        rw [h2]
        have hlen_push : (res1.1.push wy wz hwy_lt1 hwz_lt1).gates.length =
            res1.1.gates.length + 1 := by
          simp [CircuitBuilder.push]
        refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
        · intro α _ a k hk
          exact res1.1.eval_push_old hwy_lt1 hwz_lt1 a k hk
        · intro hne
          refine ⟨m + res1.1.gates.length, rfl, by dsimp only; omega, ?_⟩
          intro α _ a
          have htl_eq : tailNonDelim m (S.expand X) =
              tailNonDelim m (S.expand Y) ++ tailNonDelim m (S.expand Z) := by
            simp [htlX, hdelZf, hZtl]
          dsimp only
          rw [res1.1.eval_push_last hwy_lt1 hwz_lt1 a, hpres1 a wy hwy_lt,
            hpres1 a wz hwz_lt, hwy_ev a, hwz_ev a]
          have happ := listProd_append a hYne hZne
            (fun _ hc ↦ mem_tailNonDelim_lt m _ hc) (fun _ hc ↦ mem_tailNonDelim_lt m _ hc)
          simpa only [htl_eq] using happ.symm
    rcases hres2 with ⟨hle2, hlen2, hpres2, htail2⟩
    refine ⟨?_, rfl, by omega⟩
    intro A hA
    rw [Finset.mem_insert] at hA
    rcases hA with rfl | hAold
    · refine ⟨?_, ?_⟩
      · intro hne
        rcases hhead1 hne with ⟨w, hw_eq, hw_lt, hw_ev⟩
        refine ⟨w, by simpa only [Function.update_self] using hw_eq,
          by dsimp only; omega, fun a ↦ ?_⟩
        dsimp only
        rw [hpres2 a w hw_lt]
        exact hw_ev a
      · intro hne
        rcases htail2 hne with ⟨w, hw_eq, hw_lt, hw_ev⟩
        exact ⟨w, by simpa only [Function.update_self] using hw_eq, hw_lt, hw_ev⟩
    · have hneAX : A ≠ X := fun h ↦ hnot (h ▸ hAold)
      rcases hv A hAold with ⟨hAh, hAt⟩
      refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
      · rcases hAh hne with ⟨w, hw_eq, hw_lt, hw_ev⟩
        refine ⟨w, by simpa only [Function.update_of_ne hneAX] using hw_eq,
          by dsimp only; omega, fun a ↦ ?_⟩
        dsimp only
        rw [hpres2 a w (by omega), hpres1 a w hw_lt]
        exact hw_ev a
      · rcases hAt hne with ⟨w, hw_eq, hw_lt, hw_ev⟩
        refine ⟨w, by simpa only [Function.update_of_ne hneAX] using hw_eq,
          by dsimp only; omega, fun a ↦ ?_⟩
        dsimp only
        rw [hpres2 a w (by omega), hpres1 a w hw_lt]
        exact hw_ev a

/-- Run the bottom-up `head`/`tail` DP across all nonterminals of `S` by processing minimum-height
remaining nonterminals (`main.tex:309-325`). -/
private theorem exists_slpDp_complete.{u} (m : ℕ) (S : SLP ℕ) :
    ∃ st : SLPDpState m S, SLPDpState.Valid.{u} st ∧ st.done = Finset.univ ∧
      st.B.gates.length ≤ 2 * Fintype.card S.NT := by
  have hbuild : ∀ k (hk : k ≤ Fintype.card S.NT),
      ∃ st : SLPDpState m S, SLPDpState.Valid.{u} st ∧ st.done.card = k ∧
        st.B.gates.length ≤ 2 * k := by
    intro k
    induction k with
    | zero =>
      intro _
      let st0 : SLPDpState m S :=
        { B := CircuitBuilder.empty m
          done := ∅
          headWire := fun _ ↦ none
          tailWire := fun _ ↦ none }
      exact ⟨st0, fun _ h ↦ (Finset.notMem_empty _ h).elim, rfl,
        by simp [st0, CircuitBuilder.empty]⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨st, hval, hcard, hlen⟩
      let rem : Finset S.NT := Finset.univ \ st.done
      have hrem_ne : rem.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hle := Finset.card_le_card hemp
        rw [Finset.card_univ, hcard] at hle
        omega
      rcases Finset.exists_min_image rem (slpHeight S) hrem_ne with ⟨X, hXrem, hXmin⟩
      have hnot : X ∉ st.done := (Finset.mem_sdiff.mp hXrem).2
      have hdeps : ∀ Y Z, S.rule X = .bin Y Z → Y ∈ st.done ∧ Z ∈ st.done := by
        intro Y Z hrule
        have hlt := slpHeight_bin S hrule
        have hmem_of_lt : ∀ W, slpHeight S W < slpHeight S X → W ∈ st.done := by
          intro W hW
          by_contra hWnot
          have hWrem : W ∈ rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ W, hWnot⟩
          have := hXmin W hWrem
          omega
        exact ⟨hmem_of_lt Y hlt.1, hmem_of_lt Z hlt.2⟩
      have hstep := slpDpStep_spec.{u} S st X hval hnot hdeps
      refine ⟨slpDpStep S st X, hstep.1, ?_, by omega⟩
      rw [hstep.2.1, Finset.card_insert_of_notMem hnot, hcard]
  rcases hbuild (Fintype.card S.NT) le_rfl with ⟨st, hval, hcard, hlen⟩
  refine ⟨st, hval, Finset.eq_univ_of_card st.done hcard, hlen⟩

/-! ## Splitting-Rule Descent and `lem:grammar_ORSP` (`main.tex:326-334`) -/

private theorem orspString_decomp {m : ℕ} (Q : ORSPInstance m) (i : Fin m) :
    ∃ L R : List ℕ,
      orspString Q = L ++ [m + i.1] ++ orspQueryStr Q i ++ [m + i.1 + 1] ++ R ∧
      m + i.1 ∉ L ∧ m + i.1 ∉ R ∧ m + i.1 + 1 ∉ L ∧ m + i.1 + 1 ∉ R := by
  let f : Fin m → List ℕ := fun j ↦ (m + j.1) :: orspQueryStr Q j
  have hfin_split : List.finRange m =
      (List.finRange m).take i.1 ++ [i] ++ (List.finRange m).drop (i.1 + 1) := by
    have hi : i.1 < (List.finRange m).length := by simp
    have h1 := (List.take_append_drop i.1 (List.finRange m)).symm
    have h2 : (List.finRange m).drop i.1 = i :: (List.finRange m).drop (i.1 + 1) := by
      rw [List.drop_eq_getElem_cons hi]; simp
    rw [h2] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1
  let P := List.range m ++ ((List.finRange m).take i.1).flatMap f
  have hmem_f : ∀ j : Fin m, ∀ c ∈ f j, c < m ∨ c = m + j.1 := by
    intro j c hc
    simp only [f, List.mem_cons] at hc
    rcases hc with rfl | hq
    · exact Or.inr rfl
    · exact Or.inl (mem_orspQueryStr_lt Q j hq)
  have hP_lt : ∀ c ∈ P, c < m + i.1 := by
    intro c hc
    simp only [P, List.mem_append, List.mem_range, List.mem_flatMap] at hc
    rcases hc with h1 | ⟨j, hj, hcf⟩
    · omega
    · rw [List.mem_iff_getElem] at hj
      rcases hj with ⟨idx, hidx, hjeq⟩
      have hidx_lt : idx < i.1 := by rw [List.length_take] at hidx; omega
      rw [List.getElem_take, List.getElem_finRange] at hjeq
      have hjv : j.1 = idx := congrArg Fin.val hjeq.symm
      rcases hmem_f j c hcf with hlt | heq <;> omega
  by_cases hlast : i.1 + 1 < m
  · let i1 : Fin m := ⟨i.1 + 1, hlast⟩
    have hdrop : (List.finRange m).drop (i.1 + 1) = i1 :: (List.finRange m).drop (i.1 + 2) := by
      have hlt : i.1 + 1 < (List.finRange m).length := by simp [hlast]
      rw [List.drop_eq_getElem_cons hlt]; simp [i1]
    let R := orspQueryStr Q i1 ++ ((List.finRange m).drop (i.1 + 2)).flatMap f ++ [2 * m]
    have hR_not : ∀ c, c = m + i.1 ∨ c = m + i.1 + 1 → c ∉ R := by
      intro c hc hmem
      simp only [R, List.mem_append, List.mem_flatMap, List.mem_singleton] at hmem
      rcases hmem with (hq | ⟨j, hj, hcf⟩) | h2m
      · have := mem_orspQueryStr_lt Q i1 hq; omega
      · rw [List.mem_iff_getElem] at hj
        rcases hj with ⟨idx, hidx, hjeq⟩
        rw [List.getElem_drop, List.getElem_finRange] at hjeq
        have hjv : j.1 = i.1 + 2 + idx := congrArg Fin.val hjeq.symm
        rcases hmem_f j c hcf with hlt | heq <;> omega
      · omega
    refine ⟨P, R, ?_, fun h ↦ by have := hP_lt _ h; omega, hR_not _ (Or.inl rfl),
      fun h ↦ by have := hP_lt _ h; omega, hR_not _ (Or.inr rfl)⟩
    conv_lhs => simp only [orspString_eq]; rw [hfin_split, hdrop]
    simp only [P, R, f, i1, List.flatMap_append, List.flatMap_cons,
      List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc]
  · have hdrop : (List.finRange m).drop (i.1 + 1) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    have h2m : m + i.1 + 1 = 2 * m := by omega
    refine ⟨P, [], ?_, fun h ↦ by have := hP_lt _ h; omega, List.not_mem_nil,
      fun h ↦ by have := hP_lt _ h; omega, List.not_mem_nil⟩
    conv_lhs => simp only [orspString_eq]; rw [hfin_split, hdrop]
    simp only [P, f, h2m, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append, List.append_assoc]

private theorem split_between_unique {m d₁ d₂ : ℕ} {A M B U V : List ℕ}
    (heq : A ++ [d₁] ++ M ++ [d₂] ++ B = U ++ V)
    (hd₁ : m ≤ d₁) (hd₂ : m ≤ d₂) (hne : d₁ ≠ d₂)
    (hM : ∀ c ∈ M, c < m)
    (h1A : d₁ ∉ A) (h1B : d₁ ∉ B) (h2A : d₂ ∉ A) (h2B : d₂ ∉ B) :
    ¬ (d₂ ∈ U ∧ d₁ ∈ V) ∧
    (d₁ ∈ U → d₂ ∈ V → tailNonDelim m U ++ headNonDelim m V = M) := by
  have h2M : d₂ ∉ M := fun h ↦ by have := hM d₂ h; omega
  set L := A ++ [d₁] ++ M ++ [d₂] ++ B
  have hU : U = L.take U.length := by rw [heq, List.take_left]
  have hV : V = L.drop U.length := by rw [heq, List.drop_left]
  set k := U.length
  by_cases hk1 : k ≤ A.length
  · have hU_sub : ∀ c ∈ U, c ∈ A := fun c hc ↦ by
      rw [hU] at hc
      have htake : L.take k = A.take k := by
        have hL : L = A ++ ([d₁] ++ M ++ [d₂] ++ B) := by simp [L, List.append_assoc]
        rw [hL, List.take_append, show k - A.length = 0 by omega, List.take_zero, List.append_nil]
      rw [htake] at hc
      exact List.mem_of_mem_take hc
    exact ⟨fun ⟨h2U, _⟩ ↦ h2A (hU_sub d₂ h2U), fun h1U _ ↦ (h1A (hU_sub d₁ h1U)).elim⟩
  · by_cases hk2 : A.length + 1 + M.length < k
    · have hV_sub : ∀ c ∈ V, c ∈ B := fun c hc ↦ by
        rw [hV] at hc
        have hlen_pre : (A ++ [d₁] ++ M ++ [d₂]).length ≤ k := by simp; omega
        have hdrop : L.drop k = B.drop (k - (A ++ [d₁] ++ M ++ [d₂]).length) := by
          simp only [L]
          rw [List.drop_append, List.drop_eq_nil_of_le hlen_pre, List.nil_append]
        rw [hdrop] at hc
        exact List.mem_of_mem_drop hc
      exact ⟨fun ⟨_, h1V⟩ ↦ h1B (hV_sub d₁ h1V), fun _ h2V ↦ (h2B (hV_sub d₂ h2V)).elim⟩
    · set r := k - (A.length + 1)
      have hr : r ≤ M.length := by omega
      have hL_grp : L = (A ++ [d₁]) ++ (M ++ ([d₂] ++ B)) := by simp [L, List.append_assoc]
      have hU_eq : U = A ++ [d₁] ++ M.take r := by
        rw [hU, hL_grp, List.take_append,
          List.take_of_length_le (by simp; omega : (A ++ [d₁]).length ≤ k),
          show k - (A ++ [d₁]).length = r by simp [r],
          List.take_append, show r - M.length = 0 by omega, List.take_zero, List.append_nil]
      have hV_eq : V = M.drop r ++ [d₂] ++ B := by
        rw [hV, hL_grp, List.drop_append,
          List.drop_eq_nil_of_le (by simp; omega : (A ++ [d₁]).length ≤ k), List.nil_append,
          show k - (A ++ [d₁]).length = r by simp [r],
          List.drop_append, show r - M.length = 0 by omega, List.drop_zero, List.append_assoc]
      have h2_not_U : d₂ ∉ U := by
        rw [hU_eq]
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨⟨h2A, hne.symm⟩, fun h ↦ h2M (List.mem_of_mem_take h)⟩
      refine ⟨fun ⟨h2U, _⟩ ↦ h2_not_U h2U, fun _ _ ↦ ?_⟩
      have hdel_Mr1 : hasDelim m (M.take r) = false :=
        (hasDelim_eq_false_iff m _).mpr fun c hc ↦ hM c (List.mem_of_mem_take hc)
      have hdel_Mr2 : hasDelim m (M.drop r) = false :=
        (hasDelim_eq_false_iff m _).mpr fun c hc ↦ hM c (List.mem_of_mem_drop hc)
      have hdel_d1 : hasDelim m [d₁] = true := (hasDelim_eq_true_iff m _).mpr ⟨d₁, by simp, hd₁⟩
      have hdel_d2 : hasDelim m [d₂] = true := (hasDelim_eq_true_iff m _).mpr ⟨d₂, by simp, hd₂⟩
      have htlU : tailNonDelim m U = M.take r := by
        rw [hU_eq, tailNonDelim_append, hdel_Mr1]
        simp only [Bool.false_eq_true, ↓reduceIte, tailNonDelim_append, hdel_d1, ↓reduceIte]
        have htl_d1 : tailNonDelim m [d₁] = [] := by
          simp [tailNonDelim, show ¬ (d₁ < m) by omega]
        rw [htl_d1, List.nil_append]
      have hhdV : headNonDelim m V = M.drop r := by
        rw [hV_eq, List.append_assoc, headNonDelim_append, hdel_Mr2]
        simp only [Bool.false_eq_true, ↓reduceIte, headNonDelim_append, hdel_d2, ↓reduceIte]
        have hhd_d2 : headNonDelim m [d₂] = [] := by
          simp [headNonDelim, show ¬ (d₂ < m) by omega]
        rw [hhd_d2, List.append_nil]
      rw [htlU, hhdV, List.take_append_drop]

private theorem exists_split_rule {m : ℕ} (Q : ORSPInstance m) (S : SLP ℕ)
    (hexp : S.expand S.start = orspString Q) (i : Fin m) :
    ∃ Y Z : S.NT,
      tailNonDelim m (S.expand Y) ++ headNonDelim m (S.expand Z) = orspQueryStr Q i := by
  rcases orspString_decomp Q i with ⟨A, B, hdecomp, h1A, h1B, h2A, h2B⟩
  set d₁ := m + i.1
  set d₂ := m + i.1 + 1
  have hrec : ∀ X : S.NT,
      (∃ p s, orspString Q = p ++ S.expand X ++ s) →
      d₁ ∈ S.expand X → d₂ ∈ S.expand X →
      ∃ Y Z : S.NT,
        tailNonDelim m (S.expand Y) ++ headNonDelim m (S.expand Z) = orspQueryStr Q i := by
    intro X
    refine WellFounded.induction
      (C := fun X : S.NT ↦ (∃ p s, orspString Q = p ++ S.expand X ++ s) →
        d₁ ∈ S.expand X → d₂ ∈ S.expand X →
        ∃ Y Z : S.NT,
          tailNonDelim m (S.expand Y) ++ headNonDelim m (S.expand Z) = orspQueryStr Q i)
      S.acyclic X ?_
    intro X ih ⟨p, s, hps⟩ h1X h2X
    cases hrule : S.rule X with
    | term c =>
      rw [SLP.expand_term S hrule, List.mem_singleton] at h1X h2X
      omega
    | bin Y Z =>
      have hXYZ : S.expand X = S.expand Y ++ S.expand Z := SLP.expand_bin S hrule
      rw [hXYZ, List.mem_append] at h1X h2X
      rcases h1X with h1Y | h1Z
      · rcases h2X with h2Y | h2Z
        · exact ih Y (by simp [hrule])
            ⟨p, S.expand Z ++ s, by simpa [hXYZ, List.append_assoc] using hps⟩ h1Y h2Y
        · refine ⟨Y, Z, ?_⟩
          have heq : A ++ [d₁] ++ orspQueryStr Q i ++ [d₂] ++ B =
              (p ++ S.expand Y) ++ (S.expand Z ++ s) := by
            rw [← hdecomp, hps, hXYZ]; simp [List.append_assoc]
          have hsp := (split_between_unique heq (by omega) (by omega) (by omega)
            (fun c hc ↦ mem_orspQueryStr_lt Q i hc) h1A h1B h2A h2B).2
            (List.mem_append_right p h1Y) (List.mem_append_left s h2Z)
          have hdelY : hasDelim m (S.expand Y) = true :=
            (hasDelim_eq_true_iff m _).mpr ⟨d₁, h1Y, by omega⟩
          have hdelZ : hasDelim m (S.expand Z) = true :=
            (hasDelim_eq_true_iff m _).mpr ⟨d₂, h2Z, by omega⟩
          rw [tailNonDelim_append, hdelY, headNonDelim_append, hdelZ] at hsp
          simpa only [↓reduceIte] using hsp
      · rcases h2X with h2Y | h2Z
        · have heq : A ++ [d₁] ++ orspQueryStr Q i ++ [d₂] ++ B =
              (p ++ S.expand Y) ++ (S.expand Z ++ s) := by
            rw [← hdecomp, hps, hXYZ]; simp [List.append_assoc]
          exact ((split_between_unique heq (by omega) (by omega) (by omega)
            (fun c hc ↦ mem_orspQueryStr_lt Q i hc) h1A h1B h2A h2B).1
            ⟨List.mem_append_right p h2Y, List.mem_append_left s h1Z⟩).elim
        · exact ih Z (by simp [hrule])
            ⟨p ++ S.expand Y, s, by simpa [hXYZ, List.append_assoc] using hps⟩ h1Z h2Z
  have h1S : d₁ ∈ S.expand S.start := by rw [hexp, hdecomp]; simp [d₁]
  have h2S : d₂ ∈ S.expand S.start := by rw [hexp, hdecomp]; simp [d₂]
  exact hrec S.start ⟨[], [], by simp [hexp]⟩ h1S h2S

/-- SLP-to-ORSP circuit construction (`main.tex:307-334`): any SLP `S` generating `orspString Q`
yields a universal semigroup circuit solving `Q` with at most `2 * Fintype.card S.NT + m` gates. -/
theorem slpToORSPCircuit.{u} {m : ℕ} (Q : ORSPInstance m) (S : SLP ℕ)
    (hexp : S.expand S.start = orspString Q) :
    ∃ C : SemigroupCircuit m m,
      SemigroupCircuit.SolvesUniv.{u} C Q ∧ C.numGates ≤ 2 * Fintype.card S.NT + m := by
  rcases exists_slpDp_complete.{u} m S with ⟨st, hval, hdone, hlen0⟩
  have hquery_step : ∀ (B : CircuitBuilder m) (i : Fin m)
      (hle : st.B.gates.length ≤ B.gates.length),
      (∀ {X : Type u} [Semigroup X] (a : Fin m → X) (w : ℕ) (hw : w < m + st.B.gates.length),
        B.eval a w (by omega) = st.B.eval a w hw) →
      ∃ (B' : CircuitBuilder m) (w : ℕ) (hw : w < m + B'.gates.length)
        (hle' : B.gates.length ≤ B'.gates.length),
        B'.gates.length ≤ B.gates.length + 1 ∧
        (∀ {X : Type u} [Semigroup X] (a : Fin m → X) (u : ℕ) (hu : u < m + B.gates.length),
          B'.eval a u (by omega) = B.eval a u hu) ∧
        (∀ {X : Type u} [Semigroup X] (a : Fin m → X),
          B'.eval a w hw =
            rangeProd a (Q.queries i).1 (Q.queries i).2 (Q.valid i).1 (Q.valid i).2) := by
    intro B i hle hpres
    rcases exists_split_rule Q S hexp i with ⟨Y, Z, hsplit⟩
    have hY := hval Y (by rw [hdone]; exact Finset.mem_univ Y)
    have hZ := hval Z (by rw [hdone]; exact Finset.mem_univ Z)
    have hqne := orspQueryStr_ne_nil Q i
    by_cases hYt : tailNonDelim m (S.expand Y) = []
    · have hZh_eq : headNonDelim m (S.expand Z) = orspQueryStr Q i := by
        simpa only [hYt, List.nil_append] using hsplit
      rcases hZ.1 (hZh_eq ▸ hqne) with ⟨w, _, hw_lt, hw_ev⟩
      refine ⟨B, w, by omega, le_rfl, by omega, fun _ _ _ ↦ rfl, fun a ↦ ?_⟩
      rw [hpres a w hw_lt, hw_ev a, rangeProd_eq_listProd_orspQueryStr Q a i]
      simp only [hZh_eq]
    · by_cases hZh : headNonDelim m (S.expand Z) = []
      · have hYt_eq : tailNonDelim m (S.expand Y) = orspQueryStr Q i := by
          simpa only [hZh, List.append_nil] using hsplit
        rcases hY.2 (hYt_eq ▸ hqne) with ⟨w, _, hw_lt, hw_ev⟩
        refine ⟨B, w, by omega, le_rfl, by omega, fun _ _ _ ↦ rfl, fun a ↦ ?_⟩
        rw [hpres a w hw_lt, hw_ev a, rangeProd_eq_listProd_orspQueryStr Q a i]
        simp only [hYt_eq]
      · rcases hY.2 hYt with ⟨wy, _, hwy_lt, hwy_ev⟩
        rcases hZ.1 hZh with ⟨wz, _, hwz_lt, hwz_ev⟩
        have hwy' : wy < m + B.gates.length := by omega
        have hwz' : wz < m + B.gates.length := by omega
        let B' := B.push wy wz hwy' hwz'
        have hlen' : B'.gates.length = B.gates.length + 1 := by simp [B', CircuitBuilder.push]
        refine ⟨B', m + B.gates.length, by omega, by omega, by omega,
          fun a u hu ↦ B.eval_push_old hwy' hwz' a u hu, fun a ↦ ?_⟩
        rw [B.eval_push_last hwy' hwz' a, hpres a wy hwy_lt, hpres a wz hwz_lt,
          hwy_ev a, hwz_ev a, rangeProd_eq_listProd_orspQueryStr Q a i]
        have happ := listProd_append a hYt hZh
          (fun _ hc ↦ mem_tailNonDelim_lt m _ hc) (fun _ hc ↦ mem_headNonDelim_lt m _ hc)
        simpa only [hsplit] using happ.symm
  have hbuild : ∀ k (hk : k ≤ m),
      ∃ (B : CircuitBuilder m) (outs : Fin k → Fin (m + B.gates.length))
        (hle : st.B.gates.length ≤ B.gates.length),
        B.gates.length ≤ st.B.gates.length + k ∧
        (∀ {X : Type u} [Semigroup X] (a : Fin m → X) (u : ℕ) (hu : u < m + st.B.gates.length),
          B.eval a u (by omega) = st.B.eval a u hu) ∧
        (∀ {X : Type u} [Semigroup X] (a : Fin m → X) (i : Fin k),
          B.eval a (outs i).1 (outs i).2 =
            rangeProd a (Q.queries ⟨i.1, by omega⟩).1 (Q.queries ⟨i.1, by omega⟩).2
              (Q.valid ⟨i.1, by omega⟩).1 (Q.valid ⟨i.1, by omega⟩).2) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨st.B, fun i ↦ Fin.elim0 i, le_rfl, by omega, fun _ _ _ ↦ rfl, fun _ i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨B1, outs1, hle1, hlen1, hpres1, hev1⟩
      rcases hquery_step B1 ⟨k, by omega⟩ hle1 hpres1 with
        ⟨B2, w, hw, hle2, hlen2, hpres2, hev2⟩
      refine ⟨B2, fun i ↦ if h : i.1 < k then
          ⟨(outs1 ⟨i.1, h⟩).1, lt_of_lt_of_le (outs1 ⟨i.1, h⟩).2 (by omega)⟩
        else ⟨w, hw⟩,
        by omega, by omega, fun a u hu ↦ by rw [hpres2 a u (by omega), hpres1 a u hu], ?_⟩
      intro X _ a i
      by_cases h : i.1 < k
      · simp only [h, ↓reduceDIte]
        rw [hpres2 a (outs1 ⟨i.1, h⟩).1 (outs1 ⟨i.1, h⟩).2]
        exact hev1 a ⟨i.1, h⟩
      · have hik : i.1 = k := by omega
        simp only [h, ↓reduceDIte]
        have hfin : (⟨i.1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext hik
        rw [hfin]
        exact hev2 a
  rcases hbuild m le_rfl with ⟨B, outs, _, hlen, _, hev⟩
  refine ⟨B.toCircuit outs, ?_, ?_⟩
  · intro X _ a i
    change (B.toCircuit outs).eval a (outs i) = _
    rw [B.eval_toCircuit outs a (outs i)]
    exact hev a i
  · dsimp only [CircuitBuilder.toCircuit]; omega

/-- **Lemma `lem:grammar_ORSP` (`main.tex:301-334`)**: if a single-string CFG of size `g'` derives
the ORSP string `orspString Q`, then there is a semigroup circuit solving `Q` in at most `5 * g'`
semigroup operations (in fact at most `4 * g' + m` with `2 * m + 1 ≤ g'`). -/
theorem cfgToORSPCircuit.{u} {m : ℕ} (Q : ORSPInstance m) (G : SingleStringCFG ℕ)
    (hexp : G.expand G.start = orspString Q) :
    ∃ C : SemigroupCircuit m m, SemigroupCircuit.SolvesUniv.{u} C Q ∧ C.numGates ≤ 5 * G.size := by
  have hm_le : 2 * m + 1 ≤ G.size := two_mul_add_one_le_cfg_size Q G hexp
  have hne : orspString Q ≠ [] := by
    intro hnil
    have h1 := length_orspString_ge Q
    rw [hnil, List.length_nil] at h1
    omega
  let S := cfgToSLP G (hexp ▸ hne)
  have hSexp : S.expand S.start = orspString Q := by
    rw [cfgToSLP_expand G (hexp ▸ hne), hexp]
  have hScard : Fintype.card S.NT ≤ 2 * G.size := cfgToSLP_card_nt_le G (hexp ▸ hne)
  rcases slpToORSPCircuit.{u} Q S hSexp with ⟨C, hsol, hgates⟩
  exact ⟨C, hsol, by omega⟩

/-- Corollary of `lem:grammar_ORSP`: `minSemigroupOps Q ≤ 5 * minCFGSize (orspString Q)`. -/
theorem minSemigroupOps_le_five_mul_minCFGSize {m : ℕ} (Q : ORSPInstance m) :
    minSemigroupOps Q ≤ 5 * minCFGSize (orspString Q) := by
  rcases exists_minCFGSize (orspString Q) with ⟨G, hexp, hsz⟩
  rcases cfgToORSPCircuit.{0} Q G hexp with ⟨C, hsol, hgates⟩
  have hle := minSemigroupOps_le C hsol.solves
  omega

end

end Papers.arxiv_2506_20107
