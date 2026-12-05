module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15733.FinNFACore
import Mathlib.Tactic.Linarith

/-!
# Determinization, Complementation, Quotients, and `ε`-Elimination on `FinNFA`

This module extends `FinNFACore` with powerset determinization, complementation, right quotient by
`sym*`, `ε`-transition elimination (`ofEpsNFA`), concatenation (`concat`), and empty-word acceptance
(`acceptsNil`), together with primitive-recursiveness proofs for all constructions.
-/

public section

namespace Papers.arxiv_2507_15733

namespace FinNFA

/-- Initial powerset bitmask for `determinize`. -/
def detInitMask (A : FinNFA) : ℕ :=
  maskOfPred A.numStates (fun q => A.init.any (fun p => decide (p = q)))

/-- One-step powerset bitmask transition for `determinize`. -/
def detNextMask (A : FinNFA) (m a : ℕ) : ℕ :=
  maskOfPred A.numStates (fun q =>
    A.trans.any (fun t =>
      decide (t.1 < A.numStates) && bitAt m t.1 && decide (t.2.1 = a) && decide (t.2.2 = q)))

/-- Powerset determinization of `A` over symbols `< K` using bitmask states `< 2 ^ A.numStates`.
-/
def determinize (K : ℕ) (A : FinNFA) : FinNFA :=
  let N := 2 ^ A.numStates
  ⟨N, [detInitMask A],
    (List.range N).flatMap (fun m => (List.range K).map (fun a => (m, a, detNextMask A m a))),
    (List.range N).filter (fun m =>
      A.accept.any (fun q => decide (q < A.numStates) && bitAt m q))⟩

/-- Complement NFA over symbols `< K`: accepts `{w | (∀ a ∈ w, a < K) ∧ w ∉ A.accepts}`. -/
def compl (K : ℕ) (A : FinNFA) : FinNFA :=
  let D := A.determinize K
  ⟨D.numStates, D.init, D.trans,
    (List.range D.numStates).filter (fun m => !D.accept.any (fun q => decide (q = m)))⟩

/-- Right quotient by `{[sym]}*`: accepts `{w | ∃ m, w ++ List.replicate m sym ∈ A.accepts}`. -/
def rightQuotientSym (sym : ℕ) (A : FinNFA) : FinNFA :=
  let revEdges : List (ℕ × ℕ) :=
    (A.validTrans.filter (fun t => decide (t.2.1 = sym))).map (fun t => (t.2.2, t.1))
  ⟨A.numStates, A.init, A.trans, bfsReach A.numStates revEdges A.validAccept⟩

/-- Convert an `ε`-NFA `(numStates, init, symTrans, epsTrans, accept)` to an equivalent `FinNFA`
via bounded `ε`-closure. -/
def ofEpsNFA (numStates : ℕ) (init : List ℕ) (symTrans : List (ℕ × ℕ × ℕ))
    (epsTrans : List (ℕ × ℕ)) (accept : List ℕ) : FinNFA :=
  let validEps := epsTrans.filter (fun e => decide (e.1 < numStates) && decide (e.2 < numStates))
  let epsClose (S : List ℕ) : List ℕ :=
    bfsReach numStates validEps (S.filter (fun q => decide (q < numStates)))
  let init' := epsClose init
  let trans' := symTrans.flatMap (fun t =>
    if t.1 < numStates ∧ t.2.2 < numStates then
      (epsClose [t.2.2]).map (fun q' => (t.1, t.2.1, q'))
    else [])
  ⟨numStates, init', trans', accept⟩

/-- Concatenation NFA `A · B` accepting `A.accepts * B.accepts`. -/
def concat (A B : FinNFA) : FinNFA :=
  ofEpsNFA (A.numStates + B.numStates)
    A.validInit
    (A.validTrans ++ B.validTrans.map (fun t => (t.1 + A.numStates, t.2.1, t.2.2 + A.numStates)))
    (A.validAccept.flatMap (fun q => B.validInit.map (fun p => (q, p + A.numStates))))
    (B.validAccept.map (· + A.numStates))

/-- Computable decision test for `[] ∈ A.accepts`. -/
def acceptsNil (A : FinNFA) : Bool :=
  A.init.any (fun p => decide (p < A.numStates) && A.accept.any (fun q => decide (p = q)))


private def detEvalMask (A : FinNFA) : ℕ → List ℕ → ℕ
  | m, [] => m
  | m, a :: w => detEvalMask A (detNextMask A m a) w

private theorem detInitMask_lt (A : FinNFA) : detInitMask A < 2 ^ A.numStates :=
  maskOfPred_lt _ _

private theorem detNextMask_lt (A : FinNFA) (m a : ℕ) : detNextMask A m a < 2 ^ A.numStates :=
  maskOfPred_lt _ _

private theorem detEvalMask_lt (A : FinNFA) {m : ℕ} (hm : m < 2 ^ A.numStates) (w : List ℕ) :
    detEvalMask A m w < 2 ^ A.numStates := by
  induction w generalizing m with
  | nil => exact hm
  | cons a ws ih => exact ih (detNextMask_lt A m a)

private theorem bitAt_detInitMask (A : FinNFA) (q : ℕ) :
    bitAt (detInitMask A) q = true ↔ q < A.numStates ∧ q ∈ A.init := by
  rw [detInitMask, bitAt_maskOfPred]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨hq, p, hp, rfl⟩; exact ⟨hq, hp⟩
  · rintro ⟨hq, hmem⟩; exact ⟨hq, q, hmem, rfl⟩

private theorem bitAt_detNextMask (A : FinNFA) (m a q : ℕ) :
    bitAt (detNextMask A m a) q = true ↔ ∃ p, bitAt m p = true ∧ A.Step p a q := by
  rw [detNextMask, bitAt_maskOfPred]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, step_iff]
  constructor
  · rintro ⟨hq, ⟨p, b, r⟩, htr, ⟨⟨hplt, hmp⟩, hba⟩, hrq⟩
    subst hba; subst hrq
    exact ⟨p, hmp, hplt, hq, htr⟩
  · rintro ⟨p, hmp, hplt, hqlt, htr⟩
    exact ⟨hqlt, (p, a, q), htr, ⟨⟨hplt, hmp⟩, rfl⟩, rfl⟩

private theorem bitAt_detEvalMask (A : FinNFA) (m : ℕ) (w : List ℕ) (q : ℕ) :
    bitAt (detEvalMask A m w) q = true ↔
      ∃ p, bitAt m p = true ∧ (w = [] → p = q) ∧ (w ≠ [] → A.Reach p w q) := by
  induction w generalizing m with
  | nil =>
    simp only [detEvalMask, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]
    exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨p, hp, hpe⟩ => hpe ▸ hp⟩
  | cons a ws ih =>
    simp only [detEvalMask, List.cons_ne_nil, false_implies, true_and, ne_eq, not_false_eq_true,
      true_implies]
    rw [ih (detNextMask A m a)]
    cases ws with
    | nil =>
      simp only [true_implies, ne_eq, not_true_eq_false, false_implies, and_true, reach_cons,
        reach_nil]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨p, hmp, hstep⟩ := (bitAt_detNextMask A m a r).mp hr
        exact ⟨p, hmp, r, hstep, (step_iff.mp hstep).2.1, rfl⟩
      · rintro ⟨p, hmp, r, hstep, _, rfl⟩
        exact ⟨r, (bitAt_detNextMask A m a r).mpr ⟨p, hmp, hstep⟩, rfl⟩
    | cons b bs =>
      simp only [List.cons_ne_nil, false_implies, true_and, ne_eq, not_false_eq_true, true_implies,
        reach_cons]
      constructor
      · rintro ⟨r, hr, hrw⟩
        obtain ⟨p, hmp, hstep⟩ := (bitAt_detNextMask A m a r).mp hr
        exact ⟨p, hmp, r, hstep, hrw⟩
      · rintro ⟨p, hmp, r, hstep, hrw⟩
        exact ⟨r, (bitAt_detNextMask A m a r).mpr ⟨p, hmp, hstep⟩, hrw⟩

private theorem bitAt_detEvalMask_init (A : FinNFA) (w : List ℕ) (q : ℕ) :
    q < A.numStates ∧ bitAt (detEvalMask A (detInitMask A) w) q = true ↔
      ∃ p ∈ A.init, A.Reach p w q := by
  cases w with
  | nil =>
    rw [bitAt_detEvalMask]
    simp only [true_implies, ne_eq, not_true_eq_false, false_implies, and_true, reach_nil]
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      exact ⟨p, (bitAt_detInitMask A p).mp hp |>.2, hq, rfl⟩
    · rintro ⟨p, hp, hplt, rfl⟩
      exact ⟨hplt, p, (bitAt_detInitMask A p).mpr ⟨hplt, hp⟩, rfl⟩
  | cons a ws =>
    rw [bitAt_detEvalMask]
    simp only [List.cons_ne_nil, false_implies, true_and, ne_eq, not_false_eq_true, true_implies]
    constructor
    · rintro ⟨_, p, hp, hr⟩
      exact ⟨p, (bitAt_detInitMask A p).mp hp |>.2, hr⟩
    · rintro ⟨p, hp, hr⟩
      exact ⟨hr.lt_right, p, (bitAt_detInitMask A p).mpr ⟨hr.lt_left, hp⟩, hr⟩

private theorem reach_determinize (K : ℕ) (A : FinNFA) {m : ℕ} (hm : m < 2 ^ A.numStates)
    (w : List ℕ) (m' : ℕ) :
    (A.determinize K).Reach m w m' ↔ (∀ a ∈ w, a < K) ∧ m' = detEvalMask A m w := by
  induction w generalizing m with
  | nil =>
    simp only [reach_nil, determinize, List.not_mem_nil, false_implies, implies_true, detEvalMask,
      true_and]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hm, h.symm⟩⟩
  | cons a ws ih =>
    simp only [reach_cons, determinize, step_iff, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_cons, forall_eq_or_imp, detEvalMask]
    constructor
    · rintro ⟨r, ⟨_, _, m₁, hm₁, b, hb, heq⟩, hrw⟩
      have hm_eq : m₁ = m := (Prod.mk.inj heq).1
      have hba : b = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hr_eq : r = detNextMask A m₁ b := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
      subst hm_eq; subst hba; subst hr_eq
      obtain ⟨hws, hm'⟩ := (ih (detNextMask_lt A m₁ b)).mp hrw
      exact ⟨⟨hb, hws⟩, hm'⟩
    · rintro ⟨⟨ha, hws⟩, hm'⟩
      refine ⟨detNextMask A m a, ⟨hm, detNextMask_lt A m a, m, hm, a, ha, rfl⟩,
        (ih (detNextMask_lt A m a)).mpr ⟨hws, hm'⟩⟩

/-- `determinize K A` accepts `{w | (∀ a ∈ w, a < K) ∧ w ∈ A.accepts}`. -/
theorem mem_accepts_determinize (K : ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (A.determinize K).accepts ↔ (∀ a ∈ w, a < K) ∧ w ∈ A.accepts := by
  rw [mem_accepts, mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    simp only [determinize, List.mem_singleton] at hp
    subst hp
    obtain ⟨hw, rfl⟩ := (reach_determinize K A (detInitMask_lt A) w q).mp hr
    simp only [determinize, List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hq
    obtain ⟨r, hracc, hrlt, hbit⟩ := hq.2
    obtain ⟨p₀, hp₀, hreach⟩ := (bitAt_detEvalMask_init A w r).mp ⟨hrlt, hbit⟩
    exact ⟨hw, p₀, hp₀, r, hracc, hreach⟩
  · rintro ⟨hw, p₀, hp₀, r, hracc, hreach⟩
    refine ⟨detInitMask A, by simp [determinize], detEvalMask A (detInitMask A) w, ?_,
      (reach_determinize K A (detInitMask_lt A) w _).mpr ⟨hw, rfl⟩⟩
    simp only [determinize, List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    obtain ⟨hrlt, hbit⟩ := (bitAt_detEvalMask_init A w r).mpr ⟨p₀, hp₀, hreach⟩
    exact ⟨detEvalMask_lt A (detInitMask_lt A) w, r, hracc, hrlt, hbit⟩

/-- `compl K A` accepts `{w | (∀ a ∈ w, a < K) ∧ w ∉ A.accepts}`. -/
theorem mem_accepts_compl (K : ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (A.compl K).accepts ↔ (∀ a ∈ w, a < K) ∧ w ∉ A.accepts := by
  have hreach_eq : ∀ p u q, (A.compl K).Reach p u q ↔ (A.determinize K).Reach p u q := by
    intro p u
    induction u generalizing p with
    | nil => intro q; simp [compl]
    | cons a us ih =>
      intro q
      simp only [reach_cons, compl, step_iff]
      exact exists_congr fun r => and_congr_right fun _ => ih r q
  rw [mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    have hp' : p = detInitMask A := by simpa [compl, determinize] using hp
    subst hp'
    have hr' := (hreach_eq _ w q).mp hr
    obtain ⟨hw, rfl⟩ := (reach_determinize K A (detInitMask_lt A) w q).mp hr'
    refine ⟨hw, fun hmem => ?_⟩
    have hdet := (mem_accepts_determinize K A w).mpr ⟨hw, hmem⟩
    rw [mem_accepts] at hdet
    obtain ⟨p₁, hp₁, q₁, hq₁, hr₁⟩ := hdet
    simp only [determinize, List.mem_singleton] at hp₁
    subst hp₁
    have hq₁_eq := ((reach_determinize K A (detInitMask_lt A) w q₁).mp hr₁).2
    subst hq₁_eq
    simp only [compl, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_false, decide_eq_true_eq] at hq
    exact hq.2 _ hq₁ rfl
  · rintro ⟨hw, hnot⟩
    let q := detEvalMask A (detInitMask A) w
    have hqlt : q < 2 ^ A.numStates := detEvalMask_lt A (detInitMask_lt A) w
    refine ⟨detInitMask A, by simp [compl, determinize], q, ?_,
      (hreach_eq _ w q).mpr ((reach_determinize K A (detInitMask_lt A) w q).mpr ⟨hw, rfl⟩)⟩
    simp only [compl, List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_false, decide_eq_true_eq]
    refine ⟨hqlt, fun x hx hxq => hnot ?_⟩
    exact ((mem_accepts_determinize K A w).mp (mem_accepts.mpr
      ⟨detInitMask A, by simp [determinize], x, hx,
        (reach_determinize K A (detInitMask_lt A) w x).mpr ⟨hw, hxq⟩⟩)).2

/-- `rightQuotientSym sym A` accepts `{w | ∃ m, w ++ List.replicate m sym ∈ A.accepts}`. -/
theorem mem_accepts_rightQuotientSym (sym : ℕ) (A : FinNFA) (w : List ℕ) :
    w ∈ (A.rightQuotientSym sym).accepts ↔ ∃ m, w ++ List.replicate m sym ∈ A.accepts := by
  let revEdges : List (ℕ × ℕ) :=
    (A.validTrans.filter (fun t => decide (t.2.1 = sym))).map (fun t => (t.2.2, t.1))
  have hbound : ∀ u v, (u, v) ∈ revEdges → u < A.numStates ∧ v < A.numStates := by
    intro u v huv
    simp only [revEdges, List.mem_map, List.mem_filter, mem_validTrans, decide_eq_true_eq] at huv
    obtain ⟨t, ⟨⟨_, ht1, ht2⟩, _⟩, heq⟩ := huv
    have hu : t.2.2 = u := (Prod.mk.inj heq).1
    have hv : t.1 = v := (Prod.mk.inj heq).2
    exact ⟨hu ▸ ht2, hv ▸ ht1⟩
  have hpath_iff : ∀ q₂ q₁, q₂ < A.numStates →
      (Relation.ReflTransGen (fun u v => (u, v) ∈ revEdges) q₂ q₁ ↔
        ∃ m, A.Reach q₁ (List.replicate m sym) q₂) := by
    intro q₂ q₁ hq₂
    constructor
    · intro hpath
      induction hpath with
      | refl => exact ⟨0, reach_nil.mpr ⟨hq₂, rfl⟩⟩
      | @tail u v _ huv ih =>
        obtain ⟨m, hm⟩ := ih
        simp only [revEdges, List.mem_map, List.mem_filter, mem_validTrans,
          decide_eq_true_eq] at huv
        obtain ⟨⟨t1, t2, t3⟩, ⟨⟨htr, ht1, ht2⟩, hsym⟩, heq⟩ := huv
        have hu : t3 = u := (Prod.mk.inj heq).1
        have hv : t1 = v := (Prod.mk.inj heq).2
        subst hu; subst hv; subst hsym
        exact ⟨m + 1, reach_cons.mpr ⟨t3, step_iff.mpr ⟨ht1, ht2, htr⟩, hm⟩⟩
    · rintro ⟨m, hm⟩
      induction m generalizing q₁ with
      | zero =>
        simp only [List.replicate_zero, reach_nil] at hm
        rw [hm.2]
      | succ m ih =>
        simp only [List.replicate_succ, reach_cons, step_iff] at hm
        obtain ⟨r, ⟨hq₁, hrlt, htr⟩, hr⟩ := hm
        refine (ih r hr).tail ?_
        simp only [revEdges, List.mem_map, List.mem_filter, mem_validTrans, decide_eq_true_eq]
        exact ⟨(q₁, sym, r), ⟨⟨htr, hq₁, hrlt⟩, rfl⟩, rfl⟩
  have hreach_eq : ∀ p u q, (A.rightQuotientSym sym).Reach p u q ↔ A.Reach p u q := by
    intro p u
    induction u generalizing p with
    | nil => intro q; simp [rightQuotientSym]
    | cons a us ih =>
      intro q
      simp only [reach_cons, rightQuotientSym, step_iff]
      exact exists_congr fun r => and_congr_right fun _ => ih r q
  rw [mem_accepts]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    have hrA := (hreach_eq p w q).mp hr
    change q ∈ bfsReach A.numStates revEdges A.validAccept at hq
    rw [mem_bfsReach_iff hbound] at hq
    obtain ⟨q₂, hq₂, hpath⟩ := hq
    obtain ⟨hq₂acc, hq₂lt⟩ := mem_validAccept.mp hq₂
    obtain ⟨m, hm⟩ := (hpath_iff q₂ q hq₂lt).mp hpath
    exact ⟨m, mem_accepts.mpr ⟨p, hp, q₂, hq₂acc, reach_append.mpr ⟨q, hrA, hm⟩⟩⟩
  · rintro ⟨m, hmem⟩
    obtain ⟨p, hp, q₂, hq₂acc, hr⟩ := mem_accepts.mp hmem
    obtain ⟨q, hrw, hrm⟩ := reach_append.mp hr
    refine ⟨p, hp, q, ?_, (hreach_eq p w q).mpr hrw⟩
    change q ∈ bfsReach A.numStates revEdges A.validAccept
    rw [mem_bfsReach_iff hbound]
    exact ⟨q₂, mem_validAccept.mpr ⟨hq₂acc, hrm.lt_right⟩,
      (hpath_iff q₂ q hrm.lt_right).mpr ⟨m, hrm⟩⟩

/-- `ε`-closure reachability in an `ε`-NFA. -/
def EpsClosure (numStates : ℕ) (epsTrans : List (ℕ × ℕ)) (p q : ℕ) : Prop :=
  p < numStates ∧
    Relation.ReflTransGen (fun u v => u < numStates ∧ v < numStates ∧ (u, v) ∈ epsTrans) p q

/-- Characterization of `EpsClosure`. -/
theorem epsClosure_iff {numStates : ℕ} {epsTrans : List (ℕ × ℕ)} {p q : ℕ} :
    EpsClosure numStates epsTrans p q ↔
      p < numStates ∧
        Relation.ReflTransGen (fun u v => u < numStates ∧ v < numStates ∧ (u, v) ∈ epsTrans) p q :=
  Iff.rfl

/-- Multi-step reachability in an `ε`-NFA `(numStates, symTrans, epsTrans)`. -/
def EpsReach (numStates : ℕ) (symTrans : List (ℕ × ℕ × ℕ)) (epsTrans : List (ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → Prop
  | p, [], q => EpsClosure numStates epsTrans p q
  | p, a :: w, q =>
    ∃ r₁ r₂, EpsClosure numStates epsTrans p r₁ ∧
      r₁ < numStates ∧ r₂ < numStates ∧ (r₁, a, r₂) ∈ symTrans ∧
      EpsReach numStates symTrans epsTrans r₂ w q

/-- `EpsReach` on the empty word. -/
theorem epsReach_nil {numStates : ℕ} {symTrans : List (ℕ × ℕ × ℕ)} {epsTrans : List (ℕ × ℕ)}
    {p q : ℕ} : EpsReach numStates symTrans epsTrans p [] q ↔ EpsClosure numStates epsTrans p q :=
  Iff.rfl

/-- `EpsReach` on `a :: w`. -/
theorem epsReach_cons {numStates : ℕ} {symTrans : List (ℕ × ℕ × ℕ)} {epsTrans : List (ℕ × ℕ)}
    {p a q : ℕ} {w : List ℕ} :
    EpsReach numStates symTrans epsTrans p (a :: w) q ↔
      ∃ r₁ r₂, EpsClosure numStates epsTrans p r₁ ∧
        r₁ < numStates ∧ r₂ < numStates ∧ (r₁, a, r₂) ∈ symTrans ∧
        EpsReach numStates symTrans epsTrans r₂ w q := Iff.rfl

private theorem ofEpsNFA_aux (numStates : ℕ) (init : List ℕ) (symTrans : List (ℕ × ℕ × ℕ))
    (epsTrans : List (ℕ × ℕ)) (accept : List ℕ) :
    (∀ w, w ∈ (ofEpsNFA numStates init symTrans epsTrans accept).accepts ↔
      ∃ p ∈ init, ∃ q ∈ accept, EpsReach numStates symTrans epsTrans p w q) ∧
    (∀ p a ws q, (ofEpsNFA numStates init symTrans epsTrans accept).Reach p (a :: ws) q →
      EpsReach numStates symTrans epsTrans p (a :: ws) q) := by
  let validEps := epsTrans.filter (fun e => decide (e.1 < numStates) && decide (e.2 < numStates))
  let epsClose (S : List ℕ) : List ℕ :=
    bfsReach numStates validEps (S.filter (fun q => decide (q < numStates)))
  have hbound : ∀ u v, (u, v) ∈ validEps → u < numStates ∧ v < numStates := fun u v huv => by
    simp only [validEps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at huv; exact huv.2
  have hrel_eq : (fun u v => (u, v) ∈ validEps) =
      (fun u v => u < numStates ∧ v < numStates ∧ (u, v) ∈ epsTrans) := by
    funext u v; apply propext
    simp only [validEps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]; tauto
  have hmem_epsClose : ∀ S q, q ∈ epsClose S ↔ ∃ p ∈ S, EpsClosure numStates epsTrans p q := by
    intro S q
    change q ∈ bfsReach numStates validEps (S.filter (fun r => decide (r < numStates))) ↔ _
    rw [mem_bfsReach_iff hbound, hrel_eq]
    simp only [List.mem_filter, decide_eq_true_eq, EpsClosure]
    exact ⟨fun ⟨p, ⟨hp, hl⟩, hp'⟩ => ⟨p, hp, hl, hp'⟩, fun ⟨p, hp, hl, hp'⟩ => ⟨p, ⟨hp, hl⟩, hp'⟩⟩
  have hlt_epsClose : ∀ {p q}, EpsClosure numStates epsTrans p q → q < numStates := by
    intro p q ⟨hplt, hpath⟩
    induction hpath with
    | refl => exact hplt
    | @tail _ _ _ hstep _ => exact hstep.2.1
  let A := ofEpsNFA numStates init symTrans epsTrans accept
  have hstep_A : ∀ p a r, A.Step p a r ↔
      ∃ r₂, p < numStates ∧ r₂ < numStates ∧ (p, a, r₂) ∈ symTrans ∧
        EpsClosure numStates epsTrans r₂ r := by
    intro p a r
    simp only [A, ofEpsNFA, step_iff, List.mem_flatMap]
    constructor
    · rintro ⟨hplt, hrlt, ⟨t1, t2, t3⟩, htsym, hmem⟩
      split_ifs at hmem with hcond
      · simp only [List.mem_map] at hmem
        obtain ⟨q', hq', heq⟩ := hmem
        have ht1 : t1 = p := (Prod.mk.inj heq).1
        have hta : t2 = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hq'r : q' = r := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst ht1; subst hta; subst hq'r
        obtain ⟨x, hx, hcl⟩ := (hmem_epsClose [t3] q').mp hq'
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨x, hplt, hcond.2, htsym, hcl⟩
      · simp at hmem
    · rintro ⟨r₂, hplt, hr₂lt, htsym, hcl⟩
      refine ⟨hplt, hlt_epsClose hcl, (p, a, r₂), htsym, ?_⟩
      simp only [hplt, hr₂lt, and_self, ↓reduceIte, List.mem_map]
      exact ⟨r, (hmem_epsClose [r₂] r).mpr ⟨r₂, by simp, hcl⟩, rfl⟩
  have hreach_cons : ∀ p a ws q,
      A.Reach p (a :: ws) q ↔
        ∃ r₂, p < numStates ∧ r₂ < numStates ∧ (p, a, r₂) ∈ symTrans ∧
          EpsReach numStates symTrans epsTrans r₂ ws q := by
    intro p a ws
    induction ws generalizing p a with
    | nil =>
      intro q
      simp only [reach_cons, reach_nil, hstep_A, EpsReach]
      constructor
      · rintro ⟨r, ⟨r₂, hp, hr₂, htr, hcl⟩, _, rfl⟩
        exact ⟨r₂, hp, hr₂, htr, hcl⟩
      · rintro ⟨r₂, hp, hr₂, htr, hcl⟩
        exact ⟨q, ⟨r₂, hp, hr₂, htr, hcl⟩, hlt_epsClose hcl, rfl⟩
    | cons b bs ih =>
      intro q
      rw [reach_cons]
      simp only [hstep_A, EpsReach]
      constructor
      · rintro ⟨r, ⟨r₂, hp, hr₂, htr, hcl⟩, hrw⟩
        obtain ⟨r₃, hrlt, hr₃, htr', heps⟩ := (ih r b q).mp hrw
        exact ⟨r₂, hp, hr₂, htr, r, r₃, hcl, hrlt, hr₃, htr', heps⟩
      · rintro ⟨r₂, hp, hr₂, htr, r, r₃, hcl, hrlt, hr₃, htr', heps⟩
        exact ⟨r, ⟨r₂, hp, hr₂, htr, hcl⟩, (ih r b q).mpr ⟨r₃, hrlt, hr₃, htr', heps⟩⟩
  refine ⟨fun w => ?_, fun p a ws q hr => ?_⟩
  · rw [mem_accepts]
    cases w with
    | nil =>
      simp only [reach_nil, EpsReach]
      constructor
      · rintro ⟨p', hp', q, hq, _, rfl⟩
        obtain ⟨p, hp, hcl⟩ := (hmem_epsClose init p').mp hp'; exact ⟨p, hp, p', hq, hcl⟩
      · rintro ⟨p, hp, q, hq, hcl⟩
        exact ⟨q, (hmem_epsClose init q).mpr ⟨p, hp, hcl⟩, q, hq, hlt_epsClose hcl, rfl⟩
    | cons a ws =>
      simp only [EpsReach]
      exact ⟨fun ⟨p', hp', q, hq, hr⟩ =>
          let ⟨p, hp, hcl⟩ := (hmem_epsClose init p').mp hp'
          let ⟨r₂, hp'lt, hr₂lt, htr, heps⟩ := (hreach_cons p' a ws q).mp hr
          ⟨p, hp, q, hq, p', r₂, hcl, hp'lt, hr₂lt, htr, heps⟩,
        fun ⟨p, hp, q, hq, r₁, r₂, hcl, hr₁lt, hr₂lt, htr, heps⟩ =>
          ⟨r₁, (hmem_epsClose init r₁).mpr ⟨p, hp, hcl⟩, q, hq,
            (hreach_cons r₁ a ws q).mpr ⟨r₂, hr₁lt, hr₂lt, htr, heps⟩⟩⟩
  · obtain ⟨r₂, hplt, hr₂lt, htr, heps⟩ := (hreach_cons p a ws q).mp hr
    exact ⟨p, r₂, ⟨hplt, Relation.ReflTransGen.refl⟩, hplt, hr₂lt, htr, heps⟩

/-- `ofEpsNFA` accepts the exact same language as `EpsReach`. -/
theorem mem_accepts_ofEpsNFA (numStates : ℕ) (init : List ℕ) (symTrans : List (ℕ × ℕ × ℕ))
    (epsTrans : List (ℕ × ℕ)) (accept : List ℕ) (w : List ℕ) :
    w ∈ (ofEpsNFA numStates init symTrans epsTrans accept).accepts ↔
      ∃ p ∈ init, ∃ q ∈ accept, EpsReach numStates symTrans epsTrans p w q :=
  (ofEpsNFA_aux numStates init symTrans epsTrans accept).1 w

/-- Any nonempty run in `ofEpsNFA` corresponds to an `EpsReach` run in the underlying `ε`-NFA. -/
theorem reach_ofEpsNFA_imp_epsReach (numStates : ℕ) (init : List ℕ)
    (symTrans : List (ℕ × ℕ × ℕ)) (epsTrans : List (ℕ × ℕ)) (accept : List ℕ)
    {p a q : ℕ} {ws : List ℕ}
    (h : (ofEpsNFA numStates init symTrans epsTrans accept).Reach p (a :: ws) q) :
    EpsReach numStates symTrans epsTrans p (a :: ws) q :=
  (ofEpsNFA_aux numStates init symTrans epsTrans accept).2 p a ws q h

/-- `concat A B` accepts `A.accepts * B.accepts`. -/
@[simp]
theorem accepts_concat (A B : FinNFA) : (A.concat B).accepts = A.accepts * B.accepts := by
  let N := A.numStates + B.numStates
  let symT := A.validTrans ++
    B.validTrans.map (fun t => (t.1 + A.numStates, t.2.1, t.2.2 + A.numStates))
  let epsT := A.validAccept.flatMap (fun q => B.validInit.map (fun p => (q, p + A.numStates)))
  have heps_iff : ∀ u v, EpsClosure N epsT u v ↔
      (u < N ∧ u = v) ∨
      ∃ q p, q ∈ A.accept ∧ q < A.numStates ∧ p ∈ B.init ∧ p < B.numStates ∧
        u = q ∧ v = p + A.numStates := by
    intro u v
    have hstep_eps : ∀ x y, (x < N ∧ y < N ∧ (x, y) ∈ epsT) ↔
        ∃ q p, q ∈ A.accept ∧ q < A.numStates ∧ p ∈ B.init ∧ p < B.numStates ∧
          x = q ∧ y = p + A.numStates := by
      intro x y
      simp only [epsT, List.mem_flatMap, List.mem_map, mem_validAccept, mem_validInit]
      constructor
      · rintro ⟨_, _, q, ⟨hq, hqlt⟩, p, ⟨hp, hplt⟩, heq⟩
        exact ⟨q, p, hq, hqlt, hp, hplt, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
      · rintro ⟨q, p, hq, hqlt, hp, hplt, hxu, hyv⟩
        exact ⟨hxu ▸ by omega, hyv ▸ by omega, q, ⟨hq, hqlt⟩, p, ⟨hp, hplt⟩,
          Prod.ext hxu.symm hyv.symm⟩
    constructor
    · rintro ⟨hult, hpath⟩
      induction hpath with
      | refl => exact Or.inl ⟨hult, rfl⟩
      | @tail b c hpath' hbc ih =>
        obtain ⟨q, p, hq, hqlt, hp, hplt, hbq, hcp⟩ := (hstep_eps b c).mp hbc
        rcases ih with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, hbad⟩
        · exact Or.inr ⟨q, p, hq, hqlt, hp, hplt, hbq, hcp⟩
        · omega
    · rintro (⟨hult, rfl⟩ | ⟨q, p, hq, hqlt, hp, hplt, rfl, rfl⟩)
      · exact ⟨hult, Relation.ReflTransGen.refl⟩
      · exact ⟨by omega, Relation.ReflTransGen.single
          ((hstep_eps u (p + A.numStates)).mpr ⟨u, p, hq, hqlt, hp, hplt, rfl, rfl⟩)⟩
  have hreachB : ∀ p w q, p < B.numStates →
      (EpsReach N symT epsT (p + A.numStates) w q ↔
        ∃ q', q = q' + A.numStates ∧ B.Reach p w q') := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q hp
      simp only [EpsReach, heps_iff, reach_nil]
      constructor
      · rintro (⟨_, rfl⟩ | ⟨_, _, _, hqlt, _, _, heq, _⟩)
        · exact ⟨p, rfl, hp, rfl⟩
        · omega
      · rintro ⟨q', rfl, _, rfl⟩
        exact Or.inl ⟨by omega, rfl⟩
    | cons a ws ih =>
      intro q hp
      simp only [EpsReach, heps_iff, reach_cons, step_iff]
      constructor
      · rintro ⟨r₁, r₂, (⟨_, rfl⟩ | ⟨_, _, _, hqlt, _, _, heq, _⟩), _, _, hsym, hrest⟩
        · simp only [symT, List.mem_append, List.mem_map, mem_validTrans] at hsym
          rcases hsym with ⟨_, hlt, _⟩ | ⟨⟨t1, t2, t3⟩, ⟨htr, ht1, ht2⟩, heq⟩
          · omega
          · have hp_eq : t1 = p := by have := (Prod.mk.inj heq).1; omega
            have ha_eq : t2 = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
            have hr₂_eq : r₂ = t3 + A.numStates := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
            subst hp_eq; subst ha_eq; subst hr₂_eq
            obtain ⟨q', hq', hrB⟩ := (ih t3 q ht2).mp hrest
            exact ⟨q', hq', t3, ⟨hp, ht2, htr⟩, hrB⟩
        · omega
      · rintro ⟨q', rfl, r, ⟨hpB, hrB, htr⟩, hrrest⟩
        refine ⟨p + A.numStates, r + A.numStates, Or.inl ⟨by omega, rfl⟩, by omega, by omega, ?_,
          (ih r (q' + A.numStates) hrB).mpr ⟨q', rfl, hrrest⟩⟩
        simp only [symT, List.mem_append, List.mem_map, mem_validTrans]
        exact Or.inr ⟨(p, a, r), ⟨htr, hpB, hrB⟩, rfl⟩
  have hreachA : ∀ p w q', p < A.numStates → q' < B.numStates →
      (EpsReach N symT epsT p w (q' + A.numStates) ↔
        ∃ u v qA pB, u ++ v = w ∧ qA ∈ A.accept ∧ pB ∈ B.init ∧
          A.Reach p u qA ∧ B.Reach pB v q') := by
    intro p w
    induction w generalizing p with
    | nil =>
      intro q' hp hq'
      simp only [EpsReach, heps_iff]
      constructor
      · rintro (⟨_, heq⟩ | ⟨qA, pB, hqA, hqAlt, hpB, hpBlt, hpqA, hqeq⟩)
        · omega
        · have hpq : pB = q' := by omega
          subst hpqA; subst hpq
          exact ⟨[], [], p, pB, rfl, hqA, hpB, reach_nil.mpr ⟨hqAlt, rfl⟩,
            reach_nil.mpr ⟨hpBlt, rfl⟩⟩
      · rintro ⟨u, v, qA, pB, huv, hqA, hpB, hrA, hrB⟩
        cases u with
        | nil =>
          cases v with
          | nil =>
            simp only [reach_nil] at hrA hrB
            rcases hrA with ⟨hpA, rfl⟩
            rcases hrB with ⟨hpB', rfl⟩
            exact Or.inr ⟨p, pB, hqA, hpA, hpB, hpB', rfl, rfl⟩
          | cons _ _ => simp at huv
        | cons _ _ => simp at huv
    | cons a ws ih =>
      intro q' hp hq'
      simp only [EpsReach, heps_iff]
      constructor
      · rintro ⟨r₁, r₂, (⟨_, rfl⟩ | ⟨qA, pB, hqA, hqAlt, hpB, hpBlt, hpqA, rfl⟩),
            _, _, hsym, hrest⟩
        · simp only [symT, List.mem_append, List.mem_map, mem_validTrans] at hsym
          rcases hsym with ⟨htr, _, hr₂lt⟩ | ⟨t, _, heq⟩
          · obtain ⟨u, v, qA, pB, huv, hqA, hpB, hrA, hrB⟩ := (ih r₂ q' hr₂lt hq').mp hrest
            exact ⟨a :: u, v, qA, pB, by simp [huv], hqA, hpB,
              reach_cons.mpr ⟨r₂, step_iff.mpr ⟨hp, hr₂lt, htr⟩, hrA⟩, hrB⟩
          · have := (Prod.mk.inj heq).1; omega
        · simp only [symT, List.mem_append, List.mem_map, mem_validTrans] at hsym
          rcases hsym with ⟨_, hlt, _⟩ | ⟨⟨t1, t2, t3⟩, ⟨htr, ht1, ht2⟩, heq⟩
          · omega
          · have hp_eq : t1 = pB := by have := (Prod.mk.inj heq).1; omega
            have ha_eq : t2 = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
            have hr₂_eq : r₂ = t3 + A.numStates := (Prod.mk.inj (Prod.mk.inj heq).2).2.symm
            subst hpqA; subst hp_eq; subst ha_eq; subst hr₂_eq
            obtain ⟨q'', hq'', hrB⟩ := (hreachB t3 ws (q' + A.numStates) ht2).mp hrest
            have : q'' = q' := by omega
            subst this
            exact ⟨[], t2 :: ws, p, t1, rfl, hqA, hpB, reach_nil.mpr ⟨hqAlt, rfl⟩,
              reach_cons.mpr ⟨t3, step_iff.mpr ⟨hpBlt, ht2, htr⟩, hrB⟩⟩
      · rintro ⟨u, v, qA, pB, huv, hqA, hpB, hrA, hrB⟩
        cases u with
        | nil =>
          simp only [List.nil_append] at huv
          subst huv
          simp only [reach_nil] at hrA
          rcases hrA with ⟨_, rfl⟩
          rw [reach_cons] at hrB
          obtain ⟨rB, hstB, hrB'⟩ := hrB
          obtain ⟨hpBlt, hrBlt, htrB⟩ := step_iff.mp hstB
          refine ⟨pB + A.numStates, rB + A.numStates,
            Or.inr ⟨p, pB, hqA, hp, hpB, hpBlt, rfl, rfl⟩, by omega, by omega, ?_,
            (hreachB rB ws (q' + A.numStates) hrBlt).mpr ⟨q', rfl, hrB'⟩⟩
          simp only [symT, List.mem_append, List.mem_map, mem_validTrans]
          exact Or.inr ⟨(pB, a, rB), ⟨htrB, hpBlt, hrBlt⟩, rfl⟩
        | cons b us =>
          simp only [List.cons_append, List.cons.injEq] at huv
          obtain ⟨rfl, rfl⟩ := huv
          rw [reach_cons] at hrA
          obtain ⟨rA, hstA, hrA'⟩ := hrA
          obtain ⟨_, hrAlt, htrA⟩ := step_iff.mp hstA
          refine ⟨p, rA, Or.inl ⟨by omega, rfl⟩, by omega, by omega, ?_,
            (ih rA q' hrAlt hq').mpr ⟨us, v, qA, pB, rfl, hqA, hpB, hrA', hrB⟩⟩
          simp only [symT, List.mem_append, List.mem_map, mem_validTrans]
          exact Or.inl ⟨htrA, hp, hrAlt⟩
  ext w
  rw [concat, mem_accepts_ofEpsNFA, Language.mem_mul]
  constructor
  · rintro ⟨p, hp, q, hq, hr⟩
    obtain ⟨hpA, hpAlt⟩ := mem_validInit.mp hp
    simp only [List.mem_map, mem_validAccept] at hq
    obtain ⟨q', ⟨hq'B, hq'Blt⟩, rfl⟩ := hq
    obtain ⟨u, v, qA, pB, huv, hqA, hpB, hrA, hrB⟩ := (hreachA p w q' hpAlt hq'Blt).mp hr
    exact ⟨u, mem_accepts.mpr ⟨p, hpA, qA, hqA, hrA⟩, v,
      mem_accepts.mpr ⟨pB, hpB, q', hq'B, hrB⟩, huv⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨p, hpA, qA, hqA, hrA⟩ := mem_accepts.mp hu
    obtain ⟨pB, hpB, q', hq'B, hrB⟩ := mem_accepts.mp hv
    refine ⟨p, mem_validInit.mpr ⟨hpA, hrA.lt_left⟩, q' + A.numStates, ?_,
      (hreachA p w q' hrA.lt_left hrB.lt_right).mpr ⟨u, v, qA, pB, huv, hqA, hpB, hrA, hrB⟩⟩
    simp only [List.mem_map, mem_validAccept]
    exact ⟨q', ⟨hq'B, hrB.lt_right⟩, rfl⟩

/-- `acceptsNil A = true ↔ [] ∈ A.accepts`. -/
theorem acceptsNil_eq_true (A : FinNFA) : A.acceptsNil = true ↔ [] ∈ A.accepts := by
  simp only [acceptsNil, mem_accepts, reach_nil, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨(by rintro ⟨p, hp, hplt, q, hq, rfl⟩; exact ⟨p, hp, p, hq, hplt, rfl⟩),
    (by rintro ⟨p, hp, q, hq, hplt, rfl⟩; exact ⟨p, hp, hplt, p, hq, rfl⟩)⟩

/-- `FinNFA` empty-word acceptance is decidable. -/
instance instDecidableMemNil (A : FinNFA) : Decidable ([] ∈ A.accepts) :=
  decidable_of_iff (A.acceptsNil = true) A.acceptsNil_eq_true


/-! ### Primitive Recursiveness of Determinization, Quotients, and `ε`-Elimination -/

/-- `detInitMask` is primitive recursive. -/
theorem primrec_detInitMask : Primrec detInitMask :=
  primrec_maskOfPred primrec_numStates
    (Primrec.list_any (primrec_init.comp Primrec.fst)
      (Primrec.eq.decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

/-- `detNextMask` is primitive recursive. -/
theorem primrec_detNextMask {α : Type*} [Primcodable α]
    {A : α → FinNFA} {m a : α → ℕ} (hA : Primrec A) (hm : Primrec m) (ha : Primrec a) :
    Primrec fun x => detNextMask (A x) (m x) (a x) :=
  primrec_maskOfPred (primrec_numStates.comp hA)
    (Primrec.list_any (primrec_trans.comp (hA.comp Primrec.fst))
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd)
              (primrec_numStates.comp (hA.comp (Primrec.fst.comp Primrec.fst))))
            (primrec₂_bitAt.comp (hm.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd)))
          (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (ha.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))).to₂).to₂

/-- `determinize` is primitive recursive. -/
theorem primrec₂_determinize : Primrec₂ determinize :=
  (primrec_mk
    (primrec₂_nat_pow.comp (Primrec.const 2) (primrec_numStates.comp Primrec.snd))
    (Primrec.list_cons.comp (primrec_detInitMask.comp Primrec.snd) (Primrec.const []))
    (Primrec.list_flatMap
      (Primrec.list_range.comp
        (primrec₂_nat_pow.comp (Primrec.const 2) (primrec_numStates.comp Primrec.snd)))
      (Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.snd.pair
            (primrec_detNextMask
              (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂).to₂)
    (primrec_list_filter
      (Primrec.list_range.comp
        (primrec₂_nat_pow.comp (Primrec.const 2) (primrec_numStates.comp Primrec.snd)))
      (Primrec.list_any (primrec_accept.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.and.comp
          (Primrec.nat_lt.decide.comp Primrec.snd
            (primrec_numStates.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (primrec₂_bitAt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂)).to₂

/-- `compl` is primitive recursive. -/
theorem primrec₂_compl : Primrec₂ compl := by
  have hD : Primrec fun p : ℕ × FinNFA => p.2.determinize p.1 :=
    primrec₂_determinize.comp Primrec.fst Primrec.snd
  exact (primrec_mk (primrec_numStates.comp hD) (primrec_init.comp hD) (primrec_trans.comp hD)
    (primrec_list_filter (Primrec.list_range.comp (primrec_numStates.comp hD))
      (Primrec.not.comp
        (Primrec.list_any (primrec_accept.comp (hD.comp Primrec.fst))
          (Primrec.eq.decide.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)).to₂)).to₂

/-- `rightQuotientSym` is primitive recursive. -/
theorem primrec₂_rightQuotientSym : Primrec₂ rightQuotientSym := by
  have hrev : Primrec fun p : ℕ × FinNFA =>
      (p.2.validTrans.filter (fun t => decide (t.2.1 = p.1))).map (fun t => (t.2.2, t.1)) :=
    Primrec.list_map
      (primrec_list_filter (primrec_validTrans.comp Primrec.snd)
        (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst)).to₂)
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.fst.comp Primrec.snd)).to₂
  exact (primrec_mk (primrec_numStates.comp Primrec.snd) (primrec_init.comp Primrec.snd)
    (primrec_trans.comp Primrec.snd)
    (primrec_bfsReach (primrec_numStates.comp Primrec.snd) hrev
      (primrec_validAccept.comp Primrec.snd))).to₂

/-- `ofEpsNFA` is primitive recursive in all five arguments. -/
theorem primrec_ofEpsNFA {α : Type*} [Primcodable α]
    {numStates : α → ℕ} {init : α → List ℕ} {symTrans : α → List (ℕ × ℕ × ℕ)}
    {epsTrans : α → List (ℕ × ℕ)} {accept : α → List ℕ}
    (hn : Primrec numStates) (hi : Primrec init) (hs : Primrec symTrans)
    (he : Primrec epsTrans) (ha : Primrec accept) :
    Primrec fun a => ofEpsNFA (numStates a) (init a) (symTrans a) (epsTrans a) (accept a) := by
  have hve : Primrec fun a =>
      (epsTrans a).filter (fun e => decide (e.1 < numStates a) && decide (e.2 < numStates a)) :=
    primrec_list_filter he
      (Primrec.and.comp
        (Primrec.nat_lt.decide.comp (Primrec.fst.comp Primrec.snd) (hn.comp Primrec.fst))
        (Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.snd) (hn.comp Primrec.fst))).to₂
  have hinit' : Primrec fun a => bfsReach (numStates a)
      ((epsTrans a).filter (fun e => decide (e.1 < numStates a) && decide (e.2 < numStates a)))
      ((init a).filter (fun q => decide (q < numStates a))) :=
    primrec_bfsReach hn hve
      (primrec_list_filter hi (Primrec.nat_lt.decide.comp Primrec.snd (hn.comp Primrec.fst)).to₂)
  have hstepClose : Primrec fun p : α × ℕ × ℕ × ℕ => bfsReach (numStates p.1)
      ((epsTrans p.1).filter
        (fun e => decide (e.1 < numStates p.1) && decide (e.2 < numStates p.1)))
      ([p.2.2.2].filter (fun q => decide (q < numStates p.1))) :=
    primrec_bfsReach (hn.comp Primrec.fst) (hve.comp Primrec.fst)
      (primrec_list_filter
        (Primrec.list_cons.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))
        (Primrec.nat_lt.decide.comp Primrec.snd (hn.comp (Primrec.fst.comp Primrec.fst))).to₂)
  refine primrec_mk hn hinit' ?_ ha
  refine Primrec.list_flatMap hs ?_
  have hcond : PrimrecPred fun p : α × ℕ × ℕ × ℕ =>
      p.2.1 < numStates p.1 ∧ p.2.2.2 < numStates p.1 :=
    PrimrecPred.and
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (hn.comp Primrec.fst))
      (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (hn.comp Primrec.fst))
  exact (Primrec.ite hcond
    (Primrec.list_map hstepClose
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          Primrec.snd)).to₂)
    (Primrec.const [])).to₂

/-- `concat` is primitive recursive. -/
theorem primrec₂_concat : Primrec₂ concat :=
  (primrec_ofEpsNFA
    (Primrec.nat_add.comp (primrec_numStates.comp Primrec.fst) (primrec_numStates.comp Primrec.snd))
    (primrec_validInit.comp Primrec.fst)
    (Primrec.list_append.comp (primrec_validTrans.comp Primrec.fst)
      (Primrec.list_map (primrec_validTrans.comp Primrec.snd)
        ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
            (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
              (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))))).to₂))
    (Primrec.list_flatMap (primrec_validAccept.comp Primrec.fst)
      (Primrec.list_map (primrec_validInit.comp (Primrec.snd.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair
          (Primrec.nat_add.comp Primrec.snd
            (primrec_numStates.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))).to₂).to₂)
    (Primrec.list_map (primrec_validAccept.comp Primrec.snd)
      (Primrec.nat_add.comp Primrec.snd
        (primrec_numStates.comp (Primrec.fst.comp Primrec.fst))).to₂)).to₂

/-- `acceptsNil` is primitive recursive. -/
theorem primrec_acceptsNil : Primrec acceptsNil :=
  Primrec.list_any primrec_init
    (Primrec.and.comp
      (Primrec.nat_lt.decide.comp Primrec.snd (primrec_numStates.comp Primrec.fst))
      (Primrec.list_any (primrec_accept.comp Primrec.fst)
        (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)).to₂

end FinNFA

end Papers.arxiv_2507_15733
