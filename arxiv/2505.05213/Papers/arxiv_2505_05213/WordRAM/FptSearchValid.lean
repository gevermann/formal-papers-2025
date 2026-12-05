module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.WordRAM.FptSearchProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Nested Odometer Search Programs and `ValidHistory` Certificates (`arXiv:2505.05213`, Section 4)

This module defines the outer/inner Stage-2 bounded-search Word-RAM routines building on
`WordRAM/FptSearchProg.lean`, together with their `Basis.exact` realization certificates,
memory-safety (`ValidHistory`) proofs, and semantic evaluation lemmas:

* `buildSplitStep`, `buildSplitNodesProg`: validates `col` (checking BEOVS one-sided restriction
  and color-`0` total weight `≤ k`) and populates `splitNodes[0..s-1]`.
* `innerSearchStep`, `innerSearchProg`, `outerSearchStep`, `outerSearchProg`: nested
  base-`(s·2k+1)` and base-`(2k+1)` odometer searches realized via `boundedWhile` and
  `whileSafe_of_measure`.
* `validHistory_outerSearchProg`: memory-safety certificate under `Memory.spec w`.
-/

public section

namespace Papers.arxiv_2505_05213

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Coloring Validation and Nested Odometer Search -/

/-- Step scanning CIS `i` to validate `ValidColoring` and append color-`0` indices to
`splitNodes`. -/
@[expose] def buildSplitStep :
    ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | ((((fb, q), k), oneSided), (i, (ok, (wSum, s)))) => do
    let ci ← Memory.read (colBase fb q + i)
    if ci = 0 then
      let si ← Memory.read (cisSideBase fb + i)
      let wi ← Memory.read (cisWeightBase fb q + i)
      if oneSided = 1 ∧ si = 0 then
        pure (i + 1, (0, (wSum, s)))
      else if wi ≤ k + 1 ∧ wSum ≤ k + 1 ∧ s < q then
        if wSum + wi ≤ k then
          Memory.write (splitNodesBase fb q + s) i
          pure (i + 1, (ok, (wSum + wi, s + 1)))
        else
          pure (i + 1, (0, (k + 1, s)))
      else
        pure (i + 1, (0, (k + 1, s)))
    else
      pure (i + 1, (ok, (wSum, s)))

/-- Validate `col[0..q-1]` and populate `splitNodes[0..s-1]`, returning `(ok, s)`. -/
@[expose] def buildSplitNodesProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((fb, q), k), oneSided) => do
    let (_, (ok, (_, s))) ← iterate buildSplitStep (((fb, q), k), oneSided) q (0, (1, (0, 0)))
    pure (ok, s)

/-- One iteration of the inner `guess` odometer loop. -/
@[expose] def innerSearchStep : ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((fb, q), k), s), (_, found)) => do
    let _ ← Memory.read 0
    let found' ←
      if found = 0 then evalCandidateProg (((fb, q), k), s)
      else pure found
    let done' ← incBaseProg ((guessBase fb q, s * (2 * k) + 1), 2 * k)
    pure (done', found')

/-- Enumerate all `(s * 2k + 1)^(2k)` split-assignment tuples `guess` for fixed valid `col`. -/
@[expose] def innerSearchProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (((fb, q), k), s) => do
    fillRange ((guessBase fb q, 0), 2 * k)
    let res ← boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) innerSearchStep
      (((fb, q), k), s) ((s * (2 * k) + 1) ^ (2 * k)) (0, 0)
    pure res.2

/-- One iteration of the outer `col` odometer loop. -/
@[expose] def outerSearchStep : ((((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((((fb, q), k), oneSided), (_, found)) => do
    let _ ← Memory.read 0
    let found' ←
      if found = 0 then
        let (ok, s) ← buildSplitNodesProg (((fb, q), k), oneSided)
        if ok = 1 ∧ s ≤ q ∧ s ≤ k then
          innerSearchProg (((fb, q), k), s)
        else
          pure 0
      else
        pure found
    let done' ← incBaseProg ((colBase fb q, 2 * k + 1), q)
    pure (done', found')

/-- Enumerate all `(2k + 1)^q` colorings `col`, returning `1` iff an FPT witness exists. -/
@[expose] def outerSearchProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (((fb, q), k), oneSided) => do
    fillRange ((colBase fb q, 0), q)
    let res ← boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) outerSearchStep
      (((fb, q), k), oneSided) ((2 * k + 1) ^ q) (0, 0)
    pure res.2

/-! ### Realization Certificates and Frame Lemmas -/

private theorem buildSplitStep_realizes :
    Realizes .exact buildSplitStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      (fun w d _ =>
        let ((((fb, q), k), _), (i, _)) := d
        SearchFit w fb q k ∧ i < q)
      (fun _ _ => 0) := by
  unfold buildSplitStep
  realize
  all_goals
    obtain ⟨⟨h1, _, _, _, _⟩, hi⟩ := h
    try rw [cisSideBase_offset] at *
    try rw [colBase_offset] at *
    try rw [cisWeightBase_offset] at *
    try rw [splitNodesBase_offset] at *
    rw [fptStage2Scratch_offset] at *
    first
    | omega
    | (apply h1.of_le; omega)

/-- First component of `buildSplitStep` always advances by `1`. -/
theorem clientResult_buildSplitStep_fst
    (d : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × (ℕ × (ℕ × ℕ)))) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (buildSplitStep d)).1 = d.2.1 + 1 := by
  rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, oneSided⟩, ⟨i, ⟨ok, ⟨wSum, sLen⟩⟩⟩⟩
  unfold buildSplitStep; dsimp only
  rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
  · rw [clientResult_pure]

/-- Realization certificate for `buildSplitNodesProg`. -/
theorem buildSplitNodesProg_realizes :
    Realizes .exact buildSplitNodesProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let (((fb, q), k), _) := d
        SearchFit w fb q k)
      (fun _ _ => 0) := by
  unfold buildSplitNodesProg
  realize [buildSplitStep_realizes]
  · exact h.1.of_le (by have := h.2.2.1; simp only [fptStage2Scratch_offset]; omega)
  · refine iterationSafe_of_stepInv _ _ _ _
      (fun rem (st : ℕ × (ℕ × (ℕ × ℕ))) _ => st.1 + rem = d.1.1.2) ?_ ?_
    · intro rem ⟨i, st⟩ t hsum
      dsimp only at *
      refine ⟨⟨h, by omega⟩, ?_⟩
      rw [clientResult_buildSplitStep_fst]; dsimp only; omega
    · exact Nat.zero_add _

private theorem innerSearchStep_realizes :
    Realizes .exact innerSearchStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((fb, q), k), s), _) := d
        SearchFit w fb q k ∧ s ≤ q)
      (fun _ _ => 0) := by
  unfold innerSearchStep
  realize [evalCandidateProg_realizes, incBaseProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, sLen⟩, ⟨dn, fd⟩⟩
    first
    | exact h.1
    | exact h.2
    | (obtain ⟨⟨h1, _, _, _, _⟩, hs⟩ := h
       simp only [guessBase_offset, fptStage2Scratch_offset] at *
       first | omega | (apply h1.of_le; nlinarith))

/-- Realization certificate for `innerSearchProg`. -/
theorem innerSearchProg_realizes :
    Realizes .exact innerSearchProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((fb, q), k), s) := d
        SearchFit w fb q k ∧ s ≤ q)
      (fun _ _ => 0) := by
  unfold innerSearchProg
  realize [fillRange_realizes, innerSearchStep_realizes]
  all_goals
    try
      rcases d with ⟨⟨⟨fb, q⟩, k⟩, sLen⟩
      obtain ⟨⟨h1, _, _, _, _⟩, hs⟩ := h
      simp only [guessBase_offset, fptStage2Scratch_offset] at *
      first | omega | (apply h1.of_le; nlinarith)
  rcases d with ⟨⟨⟨fb, q⟩, k⟩, sLen⟩
  dsimp only at *
  intro hv
  set B := sLen * (2 * k) + 1
  have hB : 1 ≤ B := by omega
  refine whileSafe_of_measure _ _ _ w _ (fun (_ : ℕ × ℕ) _ => True)
    (fun (st : ℕ × ℕ) t =>
      if st.1 = 0 then B ^ (2 * k) - baseBAt B t.mem (guessBase fb q) (2 * k) else 0)
    ?_ ?_ trivial ?_ hv
  · intro st t _ hzero hg
    have hlt := baseBAt_lt hB t.mem (guessBase fb q) (2 * k)
    simp only [hg, ↓reduceIte] at hzero
    omega
  · intro st t _ hg _
    refine ⟨h, trivial, ?_⟩
    set t1 := (Memory.spec 0).clientState t
      (if st.2 = 0 then evalCandidateProg (((fb, q), k), sLen) else pure st.2)
    have ht1_eq : ∀ i < 2 * k,
        t1.mem (guessBase fb q + i) = t.mem (guessBase fb q + i) := by
      intro i hi
      dsimp only [t1]
      by_cases hf : st.2 = 0
      · rw [ite_eq_left hf]
        exact evalCandidateProg_preserves_below_inBiq t _
          (by simp only [guessBase_offset, inBiqBase_offset]; omega)
      · rw [ite_eq_right hf, clientState_pure]
    have hbase_t1 : baseBAt B t1.mem (guessBase fb q) (2 * k) =
        baseBAt B t.mem (guessBase fb q) (2 * k) := baseBAt_congr ht1_eq
    have hinc := incBaseProg_spec hB (guessBase fb q) (2 * k) t1
    have hres_fst : ((Memory.spec 0).clientResult t
        (innerSearchStep ((((fb, q), k), sLen), st))).1 =
        (Memory.spec 0).clientResult t1 (incBaseProg ((guessBase fb q, B), 2 * k)) := by
      unfold innerSearchStep; dsimp only [t1]
      rw [clientResult_bind_read]
      by_cases hf : st.2 = 0
      · rw [ite_eq_left hf, ite_eq_left hf, clientResult_bind, clientResult_bind, clientResult_pure]
      · rw [ite_eq_right hf, ite_eq_right hf, clientResult_bind, clientState_pure,
          clientResult_bind, clientResult_pure]
    have hst_eq : (Memory.spec 0).clientState t (innerSearchStep ((((fb, q), k), sLen), st)) =
        (Memory.spec 0).clientState t1 (incBaseProg ((guessBase fb q, B), 2 * k)) := by
      unfold innerSearchStep; dsimp only [t1]
      rw [clientState_bind_read]
      by_cases hf : st.2 = 0
      · rw [ite_eq_left hf, ite_eq_left hf, clientState_bind, clientState_bind, clientState_pure]
      · rw [ite_eq_right hf, ite_eq_right hf, clientState_bind, clientState_pure,
          clientState_bind, clientState_pure]
    rw [hres_fst, hst_eq]
    have hlt := baseBAt_lt hB t.mem (guessBase fb q) (2 * k)
    have hstep := hinc.2.2.1
    rw [hbase_t1] at hstep
    simp only [hg, ↓reduceIte]
    by_cases hd0 : (Memory.spec 0).clientResult t1 (incBaseProg ((guessBase fb q, B), 2 * k)) = 0
    · rw [hd0, zero_mul, add_zero] at hstep
      simp only [hd0, ↓reduceIte]; omega
    · simp only [hd0, ↓reduceIte]; omega
  · simp only [↓reduceIte]
    exact Nat.sub_le _ _

private theorem outerSearchStep_realizes :
    Realizes .exact outerSearchStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((fb, q), k), _), _) := d
        SearchFit w fb q k)
      (fun _ _ => 0) := by
  unfold outerSearchStep
  realize [buildSplitNodesProg_realizes, innerSearchProg_realizes, incBaseProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨fb, q⟩, k⟩, oneSided⟩, ⟨dn, fd⟩⟩
    first
    | exact h
    | omega
    | (obtain ⟨h1, _, _, _, _⟩ := h
       simp only [colBase_offset, fptStage2Scratch_offset] at *
       first | omega | (apply h1.of_le; omega))

/-- Frame lemma: `innerSearchProg` never modifies addresses in
`[qAdjBase fb q k, inBiqBase fb q k)`. -/
theorem innerSearchProg_preserves_qAdj {fb q k sLen : ℕ}
    (s : Memory.State) (a : ℕ) (ha1 : qAdjBase fb q k ≤ a) (ha2 : a < inBiqBase fb q k) :
    ((Memory.spec 0).clientState s (innerSearchProg (((fb, q), k), sLen))).mem a = s.mem a := by
  have hge : guessBase fb q + 2 * k ≤ a := by
    simp only [guessBase_offset, qAdjBase_offset] at ha1 ⊢; omega
  have hwhile : ∀ N st w,
      ((Memory.spec 0).clientState w
        (boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) innerSearchStep
          (((fb, q), k), sLen) N st)).mem a = w.mem a := by
    intro N; induction N with
    | zero => intro _ _; rfl
    | succ N ih =>
      intro ⟨dn, fd⟩ w; dsimp only [boundedWhile]
      split_ifs
      · rw [clientState_bind, ih]
        unfold innerSearchStep; dsimp only
        rw [clientState_bind_read]
        split_ifs
        · rw [clientState_bind, clientState_bind, clientState_pure,
            (incBaseProg_spec (Nat.succ_pos _) (guessBase fb q) (2 * k) _).2.2.2.1 a (Or.inr hge)]
          exact evalCandidateProg_preserves_below_inBiq w a ha2
        · rw [clientState_bind, clientState_pure, clientState_bind, clientState_pure,
            (incBaseProg_spec (Nat.succ_pos _) (guessBase fb q) (2 * k) _).2.2.2.1 a (Or.inr hge)]
      · rw [clientState_pure]
  unfold innerSearchProg; dsimp only
  rw [clientState_bind, clientState_bind, clientState_pure, hwhile,
    (fillRange_spec _ _ _ s).2 a (Or.inr hge)]

/-- Frame lemma: `buildSplitNodesProg` and `innerSearchProg` never modify addresses
`< splitNodesBase fb q` (in particular `cisSide`, `cisWeight`, and `col`). -/
theorem outerBody_preserves_below_splitNodes {fb q k oneSided : ℕ}
    (s : Memory.State) (a : ℕ) (ha : a < splitNodesBase fb q) :
    ((Memory.spec 0).clientState s (do
      let (ok, sLen) ← buildSplitNodesProg (((fb, q), k), oneSided)
      if ok = 1 ∧ sLen ≤ q ∧ sLen ≤ k then
        innerSearchProg (((fb, q), k), sLen)
      else
        pure 0)).mem a = s.mem a := by
  have hp_bs : ∀ m p u,
      ((Memory.spec 0).clientState u
        (iterate buildSplitStep (((fb, q), k), oneSided) m p)).mem a = u.mem a := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro ⟨i, ⟨ok, ⟨wS, sL⟩⟩⟩ u; dsimp only [iterate]; rw [clientState_bind, ih]
      unfold buildSplitStep; dsimp only; rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind_read, clientState_bind_read]
        split_ifs
        · rw [clientState_pure]
        · rw [clientState_bind_write, clientState_pure]; dsimp only
          exact Function.update_of_ne (by omega) _ _
        · rw [clientState_pure]
        · rw [clientState_pure]
      · rw [clientState_pure]
  have hp_inner : ∀ sLen u,
      ((Memory.spec 0).clientState u (innerSearchProg (((fb, q), k), sLen))).mem a = u.mem a := by
    intro sLen u
    have ha_g : a < guessBase fb q := by
      simp only [splitNodesBase_offset, guessBase_offset] at ha ⊢; omega
    have ha_ib : a < inBiqBase fb q k := by
      simp only [splitNodesBase_offset, inBiqBase_offset] at ha ⊢; omega
    have hp_step : ∀ st t,
        ((Memory.spec 0).clientState t
          (innerSearchStep ((((fb, q), k), sLen), st))).mem a = t.mem a := by
      intro ⟨dn, fd⟩ t
      unfold innerSearchStep; dsimp only
      rw [clientState_bind_read]
      split_ifs
      · rw [clientState_bind, clientState_bind, clientState_pure]
        rw [(incBaseProg_spec (Nat.succ_pos _) (guessBase fb q) (2 * k) _).2.2.2.1 a (Or.inl ha_g)]
        exact evalCandidateProg_preserves_below_inBiq t a ha_ib
      · rw [clientState_bind, clientState_pure, clientState_bind, clientState_pure]
        exact (incBaseProg_spec (Nat.succ_pos _) (guessBase fb q) (2 * k) t).2.2.2.1 a (Or.inl ha_g)
    have hp_while : ∀ N st t,
        ((Memory.spec 0).clientState t
          (boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) innerSearchStep
            (((fb, q), k), sLen) N st)).mem a = t.mem a := by
      intro N; induction N with
      | zero => intro _ _; rfl
      | succ N ih =>
        intro st t; dsimp only [boundedWhile]
        split_ifs
        · rw [clientState_bind, ih, hp_step]
        · rw [clientState_pure]
    unfold innerSearchProg; dsimp only
    rw [clientState_bind, clientState_bind, clientState_pure, hp_while,
      (fillRange_spec _ _ _ u).2 a (Or.inl ha_g)]
  rw [clientState_bind]
  dsimp only
  split_ifs
  · rw [hp_inner]
    unfold buildSplitNodesProg; dsimp only
    rw [clientState_bind, clientState_pure]; exact hp_bs q _ s
  · rw [clientState_pure]
    unfold buildSplitNodesProg; dsimp only
    rw [clientState_bind, clientState_pure]; exact hp_bs q _ s

/-- Realization certificate for `outerSearchProg`. -/
theorem outerSearchProg_realizes :
    Realizes .exact outerSearchProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((fb, q), k), _) := d
        SearchFit w fb q k)
      (fun _ _ => 0) := by
  unfold outerSearchProg
  realize [fillRange_realizes, outerSearchStep_realizes]
  all_goals
    try
      rcases d with ⟨⟨⟨fb, q⟩, k⟩, oneSided⟩
      obtain ⟨h1, _, _, _, _⟩ := h
      simp only [colBase_offset, fptStage2Scratch_offset] at *
      first | omega | (apply h1.of_le; omega)
  rcases d with ⟨⟨⟨fb, q⟩, k⟩, oneSided⟩
  dsimp only at *
  intro hv
  set B := 2 * k + 1
  have hB : 1 ≤ B := by omega
  refine whileSafe_of_measure _ _ _ w _ (fun (_ : ℕ × ℕ) _ => True)
    (fun (st : ℕ × ℕ) t =>
      if st.1 = 0 then B ^ q - baseBAt B t.mem (colBase fb q) q else 0)
    ?_ ?_ trivial ?_ hv
  · intro st t _ hzero hg
    have hlt := baseBAt_lt hB t.mem (colBase fb q) q
    simp only [hg, ↓reduceIte] at hzero
    omega
  · intro st t _ hg _
    refine ⟨h, trivial, ?_⟩
    set t1 := (Memory.spec 0).clientState t
      (if st.2 = 0 then do
        let (ok, sLen) ← buildSplitNodesProg (((fb, q), k), oneSided)
        if ok = 1 ∧ sLen ≤ q ∧ sLen ≤ k then innerSearchProg (((fb, q), k), sLen) else pure 0
       else pure st.2)
    have ht1_eq : ∀ i < q, t1.mem (colBase fb q + i) = t.mem (colBase fb q + i) := by
      intro i hi
      dsimp only [t1]
      split_ifs
      · exact outerBody_preserves_below_splitNodes t _
          (by simp only [colBase_offset, splitNodesBase_offset]; omega)
      · rw [clientState_pure]
    have hbase_t1 : baseBAt B t1.mem (colBase fb q) q = baseBAt B t.mem (colBase fb q) q :=
      baseBAt_congr ht1_eq
    have hinc := incBaseProg_spec hB (colBase fb q) q t1
    have hres_fst : ((Memory.spec 0).clientResult t
        (outerSearchStep ((((fb, q), k), oneSided), st))).1 =
        (Memory.spec 0).clientResult t1 (incBaseProg ((colBase fb q, B), q)) := by
      unfold outerSearchStep; dsimp only [t1]
      rw [clientResult_bind_read]
      by_cases hf : st.2 = 0
      · rw [ite_eq_left hf, ite_eq_left hf, clientResult_bind, clientState_bind]
        split_ifs
        · rw [clientResult_bind, clientResult_bind, clientResult_pure]
        · rw [clientResult_bind, clientState_pure, clientResult_bind, clientResult_pure]
      · rw [ite_eq_right hf, ite_eq_right hf, clientResult_bind, clientState_pure,
          clientResult_bind, clientResult_pure]
    have hst_eq : (Memory.spec 0).clientState t (outerSearchStep ((((fb, q), k), oneSided), st)) =
        (Memory.spec 0).clientState t1 (incBaseProg ((colBase fb q, B), q)) := by
      unfold outerSearchStep; dsimp only [t1]
      rw [clientState_bind_read]
      by_cases hf : st.2 = 0
      · rw [ite_eq_left hf, ite_eq_left hf, clientState_bind, clientState_bind]
        split_ifs
        · rw [clientState_bind, clientState_bind, clientState_pure]
        · rw [clientState_bind, clientState_pure, clientState_bind, clientState_pure]
      · rw [ite_eq_right hf, ite_eq_right hf, clientState_bind, clientState_pure,
          clientState_bind, clientState_pure]
    rw [hres_fst, hst_eq]
    have hlt := baseBAt_lt hB t.mem (colBase fb q) q
    have hstep := hinc.2.2.1
    rw [hbase_t1] at hstep
    simp only [hg, ↓reduceIte]
    by_cases hd0 : (Memory.spec 0).clientResult t1 (incBaseProg ((colBase fb q, B), q)) = 0
    · rw [hd0, zero_mul, add_zero] at hstep
      simp only [hd0, ↓reduceIte]; omega
    · simp only [hd0, ↓reduceIte]; omega
  · simp only [↓reduceIte]
    exact Nat.sub_le _ _

/-! ### `ValidHistory` Certificates for Nested Odometer Search -/

private theorem validHistory_buildSplitStep {w fr fb q k oneSided i ok wSum sLen : ℕ}
    {s : Memory.State} (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) (hi : i < q) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen)))))) := by
  unfold buildSplitStep; dsimp only
  have ha1 : colBase fb q + i < s.frontier := by
    have := hs.2; simp only [colBase_offset, fptStage2Scratch_offset] at *; omega
  refine validHistory_read_bind ha1 ?_
  split_ifs
  · have ha2 : cisSideBase fb + i < s.frontier := by
      have := hs.2; rw [cisSideBase_offset]; simp only [fptStage2Scratch_offset] at hfr; omega
    have ha3 : cisWeightBase fb q + i < s.frontier := by
      have := hs.2; simp only [cisWeightBase_offset] at *; omega
    refine validHistory_read_bind ha2 (validHistory_read_bind ha3 ?_)
    split_ifs with h1c h2c h3c
    · exact validHistory_pure _ _ _
    · have ha4 : splitNodesBase fb q + sLen < s.frontier := by
        have := hs.2; simp only [splitNodesBase_offset, fptStage2Scratch_offset] at *; omega
      exact validHistory_write_bind ha4
        (hfit.1.of_le (by simp only [fptStage2Scratch_offset]; omega))
        (validHistory_pure _ _ _)
    · exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _

private theorem validHistory_buildSplitNodesProg {w fr fb q k oneSided : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildSplitNodesProg (((fb, q), k), oneSided))) := by
  unfold buildSplitNodesProg; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_fst (Inv := MemReady w fr) (body := buildSplitStep)
      (d := (((fb, q), k), oneSided)) q 0 (1, (0, 0))
      (fun i hi st t ht => ⟨validHistory_buildSplitStep ht hfit hfr (by omega),
        clientResult_buildSplitStep_fst _ t⟩) hs)
    (validHistory_pure _ _ _)

private theorem validHistory_innerSearchProg {w fr fb q k sLen : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) (hsLen : sLen ≤ q) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (innerSearchProg (((fb, q), k), sLen))) := by
  have hfr1 : 1 ≤ fr := by have := hfit.2.2.1; omega
  have hBfit : Fits w (sLen * (2 * k) + 1) :=
    hfit.1.of_le (by have := hfit.2.2.1; simp only [fptStage2Scratch_offset]; nlinarith)
  have hstep : ∀ st u, MemReady w fr u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (innerSearchStep ((((fb, q), k), sLen), st))) := by
    intro ⟨dn, fd⟩ u hu
    unfold innerSearchStep; dsimp only
    refine validHistory_read_bind (by have := hu.2; omega) ?_
    split_ifs
    · have hev := validHistory_evalCandidateProg (sLen := sLen) hu hfit hfr
      refine validHistory_bind_step hev ?_
      exact validHistory_bind_step
        (validHistory_incBaseProg (MonotoneMemInv.pres hu hev) hfr1
          (by simp only [guessBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) hBfit)
        (validHistory_pure _ _ _)
    · refine validHistory_bind_step (validHistory_pure _ _ _) ?_
      exact validHistory_bind_step
        (validHistory_incBaseProg hu hfr1
          (by simp only [guessBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) hBfit)
        (validHistory_pure _ _ _)
  have hwhile : ∀ N st u, MemReady w fr u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u
          (boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) innerSearchStep
            (((fb, q), k), sLen) N st)) := by
    intro N; induction N with
    | zero => intro _ _ _; exact validHistory_pure _ _ _
    | succ N ih =>
      intro st u hu; dsimp only [boundedWhile]
      split_ifs
      · have hs1 := hstep st u hu
        exact validHistory_bind_step hs1 (ih _ _ (MonotoneMemInv.pres hu hs1))
      · exact validHistory_pure _ _ _
  unfold innerSearchProg; dsimp only
  have hfg := validHistory_fillRange hs (d := ((guessBase fb q, 0), 2 * k))
    (by simp only [guessBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) (fits_zero w)
  refine validHistory_bind_step hfg ?_
  exact validHistory_bind_step (hwhile _ (0, 0) _ (MonotoneMemInv.pres hs hfg))
    (validHistory_pure _ _ _)

/-- `ValidHistory` certificate for `outerSearchProg`. -/
theorem validHistory_outerSearchProg {w fr fb q k oneSided : ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hfit : SearchFit w fb q k)
    (hfr : fb + fptStage2Scratch q k ≤ fr) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (outerSearchProg (((fb, q), k), oneSided))) := by
  have hfr1 : 1 ≤ fr := by have := hfit.2.2.1; omega
  have hB2fit : Fits w (2 * k + 1) :=
    hfit.1.of_le (by have := hfit.2.2.1; simp only [fptStage2Scratch_offset]; omega)
  have hostep : ∀ st u, MemReady w fr u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (outerSearchStep ((((fb, q), k), oneSided), st))) := by
    intro ⟨dn, fd⟩ u hu
    unfold outerSearchStep; dsimp only
    refine validHistory_read_bind (by have := hu.2; omega) ?_
    split_ifs
    · have hb := validHistory_buildSplitNodesProg (oneSided := oneSided) hu hfit hfr
      refine validHistory_bind_step hb ?_
      have hu1 := MonotoneMemInv.pres hu hb
      split_ifs with hok
      · have hi := validHistory_innerSearchProg hu1 hfit hfr hok.2.1
        refine validHistory_bind_step hi ?_
        exact validHistory_bind_step
          (validHistory_incBaseProg (MonotoneMemInv.pres hu1 hi) hfr1
            (by simp only [colBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) hB2fit)
          (validHistory_pure _ _ _)
      · refine validHistory_bind_step (validHistory_pure _ _ _) ?_
        exact validHistory_bind_step
          (validHistory_incBaseProg hu1 hfr1
            (by simp only [colBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) hB2fit)
          (validHistory_pure _ _ _)
    · refine validHistory_bind_step (validHistory_pure _ _ _) ?_
      exact validHistory_bind_step
        (validHistory_incBaseProg hu hfr1
          (by simp only [colBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) hB2fit)
        (validHistory_pure _ _ _)
  have hwhile : ∀ N st u, MemReady w fr u →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u
          (boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) outerSearchStep
            (((fb, q), k), oneSided) N st)) := by
    intro N; induction N with
    | zero => intro _ _ _; exact validHistory_pure _ _ _
    | succ N ih =>
      intro st u hu; dsimp only [boundedWhile]
      split_ifs
      · have hs1 := hostep st u hu
        exact validHistory_bind_step hs1 (ih _ _ (MonotoneMemInv.pres hu hs1))
      · exact validHistory_pure _ _ _
  unfold outerSearchProg; dsimp only
  have hfc := validHistory_fillRange hs (d := ((colBase fb q, 0), q))
    (by simp only [colBase_offset, fptStage2Scratch_offset] at hfr ⊢; omega) (fits_zero w)
  refine validHistory_bind_step hfc ?_
  exact validHistory_bind_step (hwhile _ (0, 0) _ (MonotoneMemInv.pres hs hfc))
    (validHistory_pure _ _ _)

/-! ### Semantic Evaluation and Cost API for Nested Search -/

/-- Every `buildSplitStep` executes at most `4` memory operations. -/
theorem memoryCost_buildSplitStep_le (fb q k oneSided : ℕ)
    (p : ℕ × (ℕ × (ℕ × ℕ))) (s : Memory.State) :
    memoryCost (buildSplitStep ((((fb, q), k), oneSided), p)) s ≤ 4 := by
  unfold buildSplitStep; dsimp only; rw [memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read]
    split_ifs
    · simp [memoryCost_pure]
    · exact le_rfl
    · simp [memoryCost_pure]
    · simp [memoryCost_pure]
  · rw [memoryCost_pure]; omega

/-- `buildSplitNodesProg` executes at most `4 * q` memory operations. -/
theorem memoryCost_buildSplitNodesProg_le (fb q k oneSided : ℕ) (s : Memory.State) :
    memoryCost (buildSplitNodesProg (((fb, q), k), oneSided)) s ≤ 4 * q := by
  unfold buildSplitNodesProg; dsimp only
  rw [memoryCost_bind', memoryCost_pure]
  have := memoryCost_iterate_le_of buildSplitStep 4 (((fb, q), k), oneSided)
    (memoryCost_buildSplitStep_le fb q k oneSided) q (0, (1, (0, 0))) s
  omega

/-- Evaluation of `buildSplitStep` when `col[i] ≠ 0`. -/
theorem buildSplitStep_eval_nonzero {fb q k oneSided i ok wSum sLen : ℕ} {s : Memory.State}
    (hci : s.mem (colBase fb q + i) ≠ 0) :
    (Memory.spec 0).clientResult s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) =
      (i + 1, (ok, (wSum, sLen))) ∧
    (Memory.spec 0).clientState s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) = s := by
  unfold buildSplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, ite_eq_right hci,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `buildSplitStep` when `col[i] = 0` and BEOVS forbids splitting side `0`. -/
theorem buildSplitStep_eval_forb {fb q k oneSided i ok wSum sLen : ℕ} {s : Memory.State}
    (hci : s.mem (colBase fb q + i) = 0)
    (hforb : oneSided = 1 ∧ s.mem (cisSideBase fb + i) = 0) :
    (Memory.spec 0).clientResult s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) =
      (i + 1, (0, (wSum, sLen))) ∧
    (Memory.spec 0).clientState s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) = s := by
  unfold buildSplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hci, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, ite_eq_left hforb,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `buildSplitStep` when `col[i] = 0`, allowed, and within budget (writes `i`). -/
theorem buildSplitStep_eval_write {fb q k oneSided i ok wSum sLen wi : ℕ} {s : Memory.State}
    (hci : s.mem (colBase fb q + i) = 0)
    (hforb : ¬(oneSided = 1 ∧ s.mem (cisSideBase fb + i) = 0))
    (hwi : s.mem (cisWeightBase fb q + i) = wi)
    (hbd : wi ≤ k + 1 ∧ wSum ≤ k + 1 ∧ sLen < q) (hlek : wSum + wi ≤ k) :
    (Memory.spec 0).clientResult s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) =
      (i + 1, (ok, (wSum + wi, sLen + 1))) ∧
    (Memory.spec 0).clientState s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) =
      ⟨Function.update s.mem (splitNodesBase fb q + sLen) i, s.frontier⟩ := by
  unfold buildSplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hci, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, hwi, ite_eq_right hforb,
    ite_eq_left hbd, ite_eq_left hlek, clientResult_bind_write, clientState_bind_write,
    clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Evaluation of `buildSplitStep` when `col[i] = 0`, allowed, but weight/bounds fail. -/
theorem buildSplitStep_eval_overflow {fb q k oneSided i ok wSum sLen wi : ℕ} {s : Memory.State}
    (hci : s.mem (colBase fb q + i) = 0)
    (hforb : ¬(oneSided = 1 ∧ s.mem (cisSideBase fb + i) = 0))
    (hwi : s.mem (cisWeightBase fb q + i) = wi)
    (hnot : ¬(wi ≤ k + 1 ∧ wSum ≤ k + 1 ∧ sLen < q ∧ wSum + wi ≤ k)) :
    (Memory.spec 0).clientResult s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) =
      (i + 1, (0, (k + 1, sLen))) ∧
    (Memory.spec 0).clientState s
      (buildSplitStep ((((fb, q), k), oneSided), (i, (ok, (wSum, sLen))))) = s := by
  unfold buildSplitStep; dsimp only
  rw [clientResult_bind_read, clientState_bind_read, hci, ite_eq_left rfl,
    clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read, hwi, ite_eq_right hforb]
  by_cases hbd : wi ≤ k + 1 ∧ wSum ≤ k + 1 ∧ sLen < q
  · rw [ite_eq_left hbd, ite_eq_right (fun h => hnot ⟨hbd.1, hbd.2.1, hbd.2.2, h⟩),
      clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hbd, clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

/-- Result and state projection for `buildSplitNodesProg`. -/
theorem buildSplitNodesProg_eval (fb q k oneSided : ℕ) (s : Memory.State) :
    let r := (Memory.spec 0).clientResult s
      (iterate buildSplitStep (((fb, q), k), oneSided) q (0, (1, (0, 0))))
    (Memory.spec 0).clientResult s (buildSplitNodesProg (((fb, q), k), oneSided)) =
      (r.2.1, r.2.2.2) ∧
    (Memory.spec 0).clientState s (buildSplitNodesProg (((fb, q), k), oneSided)) =
      (Memory.spec 0).clientState s
        (iterate buildSplitStep (((fb, q), k), oneSided) q (0, (1, (0, 0)))) := by
  unfold buildSplitNodesProg; dsimp only
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

/-- Odometer-step decomposition for `innerSearchStep`. -/
theorem innerSearchStep_eval (fb q k sLen fd : ℕ) (u : Memory.State) :
    let body := evalCandidateProg (((fb, q), k), sLen)
    let B := sLen * (2 * k) + 1
    let fd' := if fd = 0 then (Memory.spec 0).clientResult u body else fd
    let u1 := if fd = 0 then (Memory.spec 0).clientState u body else u
    (Memory.spec 0).clientResult u (innerSearchStep ((((fb, q), k), sLen), (0, fd))) =
      ((Memory.spec 0).clientResult u1 (incBaseProg ((guessBase fb q, B), 2 * k)), fd') ∧
    (Memory.spec 0).clientState u (innerSearchStep ((((fb, q), k), sLen), (0, fd))) =
      (Memory.spec 0).clientState u1 (incBaseProg ((guessBase fb q, B), 2 * k)) ∧
    memoryCost (innerSearchStep ((((fb, q), k), sLen), (0, fd))) u =
      1 + (if fd = 0 then memoryCost body u else 0) +
        memoryCost (incBaseProg ((guessBase fb q, B), 2 * k)) u1 := by
  intro body B fd' u1
  unfold innerSearchStep; dsimp only [body, B, fd', u1]
  by_cases hf : fd = 0
  · simp only [hf, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind, clientResult_bind, clientResult_pure]
    · rw [clientState_bind_read, clientState_bind, clientState_bind, clientState_pure]
    · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_bind', memoryCost_pure]
      omega
  · simp only [hf, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind, clientResult_pure, clientState_pure,
        clientResult_bind, clientResult_pure]
    · rw [clientState_bind_read, clientState_bind, clientState_pure,
        clientState_bind, clientState_pure]
    · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_pure, clientState_pure, memoryCost_bind', memoryCost_pure]
      omega

/-- Result and cost decomposition for `innerSearchProg`. -/
theorem innerSearchProg_eval (fb q k sLen : ℕ) (s : Memory.State) :
    let s0 := (Memory.spec 0).clientState s (fillRange ((guessBase fb q, 0), 2 * k))
    let wProg := boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) innerSearchStep
      (((fb, q), k), sLen) ((sLen * (2 * k) + 1) ^ (2 * k)) (0, 0)
    (Memory.spec 0).clientResult s (innerSearchProg (((fb, q), k), sLen)) =
      ((Memory.spec 0).clientResult s0 wProg).2 ∧
    memoryCost (innerSearchProg (((fb, q), k), sLen)) s =
      memoryCost (fillRange ((guessBase fb q, 0), 2 * k)) s + memoryCost wProg s0 := by
  intro s0 wProg
  unfold innerSearchProg; dsimp only [s0, wProg]
  rw [clientResult_bind, clientResult_bind, clientResult_pure,
    memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact ⟨rfl, rfl⟩

/-- Odometer-step decomposition for `outerSearchStep`. -/
theorem outerSearchStep_eval (fb q k oneSided fd : ℕ) (u : Memory.State) :
    let body : Memory.Prog ℕ := do
      let (ok, sLen) ← buildSplitNodesProg (((fb, q), k), oneSided)
      if ok = 1 ∧ sLen ≤ q ∧ sLen ≤ k then innerSearchProg (((fb, q), k), sLen) else pure 0
    let B := 2 * k + 1
    let fd' := if fd = 0 then (Memory.spec 0).clientResult u body else fd
    let u1 := if fd = 0 then (Memory.spec 0).clientState u body else u
    (Memory.spec 0).clientResult u (outerSearchStep ((((fb, q), k), oneSided), (0, fd))) =
      ((Memory.spec 0).clientResult u1 (incBaseProg ((colBase fb q, B), q)), fd') ∧
    (Memory.spec 0).clientState u (outerSearchStep ((((fb, q), k), oneSided), (0, fd))) =
      (Memory.spec 0).clientState u1 (incBaseProg ((colBase fb q, B), q)) ∧
    memoryCost (outerSearchStep ((((fb, q), k), oneSided), (0, fd))) u =
      1 + (if fd = 0 then memoryCost body u else 0) +
        memoryCost (incBaseProg ((colBase fb q, B), q)) u1 := by
  intro body B fd' u1
  unfold outerSearchStep; dsimp only [body, B, fd', u1]
  by_cases hf : fd = 0
  · simp only [hf, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind, clientResult_bind, clientState_bind]
      set rB := (Memory.spec 0).clientResult u (buildSplitNodesProg (((fb, q), k), oneSided))
      by_cases hc : rB.1 = 1 ∧ rB.2 ≤ q ∧ rB.2 ≤ k
      · rw [ite_eq_left hc, ite_eq_left hc,
          clientResult_bind, clientResult_bind, clientResult_pure]
      · rw [ite_eq_right hc, ite_eq_right hc, clientResult_bind, clientResult_pure,
          clientState_pure, clientResult_bind, clientResult_pure]
    · rw [clientState_bind_read, clientState_bind, clientState_bind]
      set rB := (Memory.spec 0).clientResult u (buildSplitNodesProg (((fb, q), k), oneSided))
      by_cases hc : rB.1 = 1 ∧ rB.2 ≤ q ∧ rB.2 ≤ k
      · rw [ite_eq_left hc, ite_eq_left hc, clientState_bind, clientState_bind, clientState_pure]
      · rw [ite_eq_right hc, ite_eq_right hc, clientState_bind, clientState_pure,
          clientState_bind, clientState_pure]
    · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_bind', clientState_bind]
      set rB := (Memory.spec 0).clientResult u (buildSplitNodesProg (((fb, q), k), oneSided))
      by_cases hc : rB.1 = 1 ∧ rB.2 ≤ q ∧ rB.2 ≤ k
      · rw [ite_eq_left hc, ite_eq_left hc,
          memoryCost_bind', memoryCost_bind', memoryCost_pure]; omega
      · rw [ite_eq_right hc, ite_eq_right hc, memoryCost_bind', memoryCost_pure,
          clientState_pure, memoryCost_bind', memoryCost_pure]; omega
  · simp only [hf, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [clientResult_bind_read, clientResult_bind, clientResult_pure, clientState_pure,
        clientResult_bind, clientResult_pure]
    · rw [clientState_bind_read, clientState_bind, clientState_pure,
        clientState_bind, clientState_pure]
    · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
        memoryCost_pure, clientState_pure, memoryCost_bind', memoryCost_pure]
      omega

/-- Result and cost decomposition for `outerSearchProg`. -/
theorem outerSearchProg_eval (fb q k oneSided : ℕ) (s : Memory.State) :
    let s0 := (Memory.spec 0).clientState s (fillRange ((colBase fb q, 0), q))
    let wProg := boundedWhile (fun _ (st : ℕ × ℕ) => st.1 = 0) outerSearchStep
      (((fb, q), k), oneSided) ((2 * k + 1) ^ q) (0, 0)
    (Memory.spec 0).clientResult s (outerSearchProg (((fb, q), k), oneSided)) =
      ((Memory.spec 0).clientResult s0 wProg).2 ∧
    memoryCost (outerSearchProg (((fb, q), k), oneSided)) s =
      memoryCost (fillRange ((colBase fb q, 0), q)) s + memoryCost wProg s0 := by
  intro s0 wProg
  unfold outerSearchProg; dsimp only [s0, wProg]
  rw [clientResult_bind, clientResult_bind, clientResult_pure,
    memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2505_05213
