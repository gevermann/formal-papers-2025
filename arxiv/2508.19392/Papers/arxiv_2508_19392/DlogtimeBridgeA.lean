module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.DlogtimeSub
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge A: Linear-Time `MultiTapeTM` to `DLOGTIME` Random-Access Turing Machines

Implements `simMultiTapeTM` and composes all four mini-machines (`binSearchLenTM`,
`scanPrefixTM`, `subAndAppendTM`, `simMultiTapeTM`) via `RandomAccessTM.seq` to prove
`decidesInDlogtime_of_computableInDegree`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Turing Turing.MultiTapeTM

/-! ### Mini-Machine 4: Budgeted Simulation of `Cslib` `MultiTapeTM` -/

private inductive SimState (c : ℕ) (StateP : Type)
  | budLoop
  | budWrite (r : Fin (c + 1))
  | budLast (r : Fin (c + 1))
  | budRew2
  | budRew5
  | sim (q : StateP) (wasLeft : Bool) (outBit : Option Bool)
  deriving DecidableEq

private instance instFiniteSimState (c : ℕ) (StateP : Type) [Finite StateP] :
    Finite (SimState c StateP) :=
  Finite.of_equiv (Fin 3 ⊕ Fin (c + 1) ⊕ Fin (c + 1) ⊕ (StateP × Bool × Option Bool))
    { toFun := fun x => match x with
        | .inl i => match i.val with | 0 => .budLoop | 1 => .budRew2 | _ => .budRew5
        | .inr (.inl r) => .budWrite r
        | .inr (.inr (.inl r)) => .budLast r
        | .inr (.inr (.inr (q, b, ob))) => .sim q b ob
      invFun := fun s => match s with
        | .budLoop => .inl ⟨0, by decide⟩ | .budRew2 => .inl ⟨1, by decide⟩
        | .budRew5 => .inl ⟨2, by decide⟩
        | .budWrite r => .inr (.inl r)
        | .budLast r => .inr (.inr (.inl r))
        | .sim q b ob => .inr (.inr (.inr (q, b, ob)))
      left_inv := fun x => by
        rcases x with i | r | r | ⟨q, b, ob⟩
        · fin_cases i <;> rfl
        all_goals rfl
      right_inv := fun s => by cases s <;> rfl }

private def simInputStep (ws2 : Option Bool) (wasLeft : Bool) (dir : SignType) :
    SignType × Bool :=
  match ws2 with
  | some _ =>
    match dir with
    | -1 => (-1, true)
    | 0 => (0, false)
    | 1 => (1, false)
  | none =>
    if wasLeft then
      match dir with
      | -1 => (0, true)
      | 0 => (0, true)
      | 1 => (1, false)
    else
      match dir with
      | -1 => (-1, true)
      | 0 => (0, false)
      | 1 => (0, false)

private noncomputable def simMultiTapeTM {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (c : ℕ) : RandomAccessTM (kP + 5) (SimState c StateP) where
  q₀ := .budLoop
  tr q _ ws :=
    let t2 := baT2 kP; let t5 := baT5 kP
    let stay : Fin (kP + 6) → Option (Option Bool) × SignType := fun _ => (none, 0)
    match q with
    | .budLoop =>
      match ws t2 with
      | some _ => ⟨some (.budWrite ⟨0, by omega⟩), false, singleOp t2 (none, 1)⟩
      | none => ⟨some (.budLast ⟨0, by omega⟩), false, singleOp t2 (none, -1)⟩
    | .budWrite r =>
      if h : r.val + 1 < c + 1 then
        ⟨some (.budWrite ⟨r.val + 1, h⟩), false, singleOp t5 (some (some true), 1)⟩
      else
        ⟨some .budLoop, false, singleOp t5 (some (some true), 1)⟩
    | .budLast r =>
      if h : r.val + 1 < c + 1 then
        ⟨some (.budLast ⟨r.val + 1, h⟩), false, singleOp t5 (some (some true), 1)⟩
      else
        ⟨some .budRew2, false, singleOp t5 (some (some true), 1)⟩
    | .budRew2 =>
      match ws t2 with
      | some _ => ⟨some .budRew2, false, singleOp t2 (none, -1)⟩
      | none => ⟨some .budRew5, false, twoOps t2 (none, 1) t5 (none, -1)⟩
    | .budRew5 =>
      match ws t5 with
      | some _ => ⟨some .budRew5, false, singleOp t5 (none, -1)⟩
      | none => ⟨some (.sim tm.q₀ false none), false, singleOp t5 (none, 1)⟩
    | .sim qP wasLeft outBit =>
      match ws t5 with
      | none => ⟨none, false, stay⟩
      | some _ =>
        let act := tm.tr qP (ws t2) (fun j => ws (baWork j))
        let outBit' := outBit.or act.output
        let (mv2, wl') := simInputStep (ws t2) wasLeft act.inputTape
        let ops : Fin (kP + 6) → Option (Option Bool) × SignType := fun r =>
          if r = t2 then (none, mv2)
          else if r = t5 then (none, 1)
          else if h : 6 ≤ r.val then act.workTapes ⟨r.val - 6, by omega⟩
          else (none, 0)
        match act.state with
        | some qP' => ⟨some (.sim qP' wl' outBit'), false, ops⟩
        | none => ⟨none, outBit'.getD false, ops⟩

private lemma sim_budWrite_run {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (c : ℕ) (w : List Bool) (m : ℕ)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht5 : tapes (baT5 kP) = raListTape (List.replicate m true))
    (hh5 : heads (baT5 kP) = (m : ℤ)) (isLast : Bool) :
    (simMultiTapeTM tm c).runFrom w
      ⟨some (if isLast then .budLast ⟨0, by omega⟩ else .budWrite ⟨0, by omega⟩), false,
        tapes, heads⟩ (c + 1) =
      ⟨some (if isLast then .budRew2 else .budLoop), false,
        Function.update tapes (baT5 kP) (raListTape (List.replicate (m + (c + 1)) true)),
        Function.update heads (baT5 kP) ((m + (c + 1) : ℕ) : ℤ)⟩ := by
  have hgen : ∀ d r (hr : r < c + 1), d + r = c + 1 → d > 0 →
      (simMultiTapeTM tm c).runFrom w
        ⟨some (if isLast then .budLast ⟨r, hr⟩ else .budWrite ⟨r, hr⟩), false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate (m + r) true)),
          Function.update heads (baT5 kP) ((m + r : ℕ) : ℤ)⟩ d =
        ⟨some (if isLast then .budRew2 else .budLoop), false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate (m + (c + 1)) true)),
          Function.update heads (baT5 kP) ((m + (c + 1) : ℕ) : ℤ)⟩ := by
    intro d
    induction d with
    | zero => intro _ _ _ hpos; omega
    | succ d ih =>
      intro r hr hsum _
      have hrep : List.replicate (m + r) true ++ [true] = List.replicate (m + (r + 1)) true := by
        rw [show m + (r + 1) = (m + r) + 1 by omega, List.replicate_succ']
      have hupd : Function.update (raListTape (List.replicate (m + r) true)) ((m + r : ℕ) : ℤ)
          (some true) = raListTape (List.replicate (m + (r + 1)) true) := by
        have h := raListTape_append (List.replicate (m + r) true) true
        rw [List.length_replicate, hrep] at h
        exact h
      cases d with
      | zero =>
        have hnot : ¬(r + 1 < c + 1) := by omega
        have hrc : r + 1 = c + 1 := by omega
        have hst : (simMultiTapeTM tm c).step w
            ⟨some (if isLast then .budLast ⟨r, hr⟩ else .budWrite ⟨r, hr⟩), false,
              Function.update tapes (baT5 kP) (raListTape (List.replicate (m + r) true)),
              Function.update heads (baT5 kP) ((m + r : ℕ) : ℤ)⟩ =
            ⟨some (if isLast then .budRew2 else .budLoop), false,
              Function.update tapes (baT5 kP) (raListTape (List.replicate (m + (c + 1)) true)),
              Function.update heads (baT5 kP) ((m + (c + 1) : ℕ) : ℤ)⟩ := by
          cases isLast <;>
            (refine raStep_eq (act := ⟨some _, false, singleOp (baT5 kP) (some (some true), 1)⟩)
              (by simp only [↓reduceIte, Bool.false_eq_true, simMultiTapeTM, hnot, ↓reduceDIte])
              rfl rfl (fun i => ?_) (fun i => ?_)
             · by_cases hi : i = baT5 kP
               · subst hi; simp only [singleOp_eq_update, Function.update_self]; rw [hupd, hrc]
               · simp [singleOp_eq_update, hi]
             · by_cases hi : i = baT5 kP
               · subst hi; simp [singleOp_eq_update]; omega
               · simp [singleOp_eq_update, hi])
        rw [show (0 : ℕ) + 1 = 1 from rfl, raRunFrom_one]; exact hst
      | succ d =>
        have hlt : r + 1 < c + 1 := by omega
        have hst : (simMultiTapeTM tm c).step w
            ⟨some (if isLast then .budLast ⟨r, hr⟩ else .budWrite ⟨r, hr⟩), false,
              Function.update tapes (baT5 kP) (raListTape (List.replicate (m + r) true)),
              Function.update heads (baT5 kP) ((m + r : ℕ) : ℤ)⟩ =
            ⟨some (if isLast then .budLast ⟨r + 1, hlt⟩ else .budWrite ⟨r + 1, hlt⟩), false,
              Function.update tapes (baT5 kP) (raListTape (List.replicate (m + (r + 1)) true)),
              Function.update heads (baT5 kP) ((m + (r + 1) : ℕ) : ℤ)⟩ := by
          cases isLast <;>
            (refine raStep_eq (act := ⟨some _, false, singleOp (baT5 kP) (some (some true), 1)⟩)
              (by simp only [↓reduceIte, Bool.false_eq_true, simMultiTapeTM, hlt, ↓reduceDIte])
              rfl rfl (fun i => ?_) (fun i => ?_)
             · by_cases hi : i = baT5 kP
               · subst hi; simp only [singleOp_eq_update, Function.update_self]; exact hupd
               · simp [singleOp_eq_update, hi]
             · by_cases hi : i = baT5 kP
               · subst hi; simp [singleOp_eq_update]; omega
               · simp [singleOp_eq_update, hi])
        rw [show d + 1 + 1 = 1 + (d + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
        exact ih (r + 1) hlt (by omega) (by omega)
  have h0 := hgen (c + 1) 0 (Nat.zero_lt_succ c) (by omega) (by omega)
  simp only [add_zero] at h0
  rw [← ht5, Function.update_eq_self, ← hh5, Function.update_eq_self] at h0
  exact h0

private lemma sim_budget_setup {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (c : ℕ) (w simInp : List Bool)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht2 : tapes (baT2 kP) = raListTape simInp) (ht5 : tapes (baT5 kP) = raListTape [])
    (hh2 : heads (baT2 kP) = 0) (hh5 : heads (baT5 kP) = 0) :
    let L := simInp.length
    let bud := (c + 1) * (L + 1)
    let T_bud := L * (c + 2) + 1 + (c + 1) + (L + 1) + (bud + 1)
    (simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩ T_bud =
      ⟨some (.sim tm.q₀ false none), false,
        Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)), heads⟩ := by
  have h25 : baT2 kP ≠ baT5 kP := by intro h; have hv := congrArg Fin.val h; simp at hv
  set L := simInp.length
  set bud := (c + 1) * (L + 1)
  have hloop : ∀ j ≤ L,
      (simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩ (j * (c + 2)) =
        ⟨some .budLoop, false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate (j * (c + 1)) true)),
          Function.update (Function.update heads (baT2 kP) (j : ℤ)) (baT5 kP)
            ((j * (c + 1) : ℕ) : ℤ)⟩ := by
    intro j hj
    induction j with
    | zero =>
      simp only [zero_mul, RandomAccessTM.runFrom_eq_iterate, Function.iterate_zero, id_eq,
        List.replicate_zero, Nat.cast_zero]
      refine RACfg.ext rfl rfl (by rw [← ht5, Function.update_eq_self]) ?_
      funext i
      by_cases h5 : i = baT5 kP
      · subst h5; simp [hh5]
      · by_cases h2 : i = baT2 kP
        · subst h2; simp [hh2, h25]
        · simp [h2, h5]
    | succ j ih =>
      have hprev := ih (by omega)
      have hjlt : j < simInp.length := by omega
      have hws2 : Function.update tapes (baT5 kP) (raListTape (List.replicate (j * (c + 1)) true))
          (baT2 kP) (Function.update (Function.update heads (baT2 kP) (j : ℤ)) (baT5 kP)
            ((j * (c + 1) : ℕ) : ℤ) (baT2 kP)) = some simInp[j] := by
        simp only [Function.update_of_ne h25, Function.update_self, ht2]
        exact raListTape_of_lt simInp hjlt
      have hst : (simMultiTapeTM tm c).step w
          ⟨some .budLoop, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate (j * (c + 1)) true)),
            Function.update (Function.update heads (baT2 kP) (j : ℤ)) (baT5 kP)
              ((j * (c + 1) : ℕ) : ℤ)⟩ =
          ⟨some (.budWrite ⟨0, Nat.zero_lt_succ c⟩), false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate (j * (c + 1)) true)),
            Function.update (Function.update heads (baT2 kP) ((j + 1 : ℕ) : ℤ)) (baT5 kP)
              ((j * (c + 1) : ℕ) : ℤ)⟩ := by
        exact raStep_eq (act := ⟨some (.budWrite ⟨0, Nat.zero_lt_succ c⟩), false,
            singleOp (baT2 kP) (none, 1)⟩)
          (by dsimp only [simMultiTapeTM]; rw [hws2]) rfl rfl (fun _ => by simp)
          (fun i => by
            by_cases h5 : i = baT5 kP
            · subst h5; simp [singleOp_eq_update, h25.symm]
            · by_cases h2 : i = baT2 kP
              · subst h2; simp [singleOp_eq_update, h25]
              · simp [singleOp_eq_update, h2, h5])
      have hwr := sim_budWrite_run tm c w (j * (c + 1))
        (Function.update tapes (baT5 kP) (raListTape (List.replicate (j * (c + 1)) true)))
        (Function.update (Function.update heads (baT2 kP) ((j + 1 : ℕ) : ℤ)) (baT5 kP)
          ((j * (c + 1) : ℕ) : ℤ))
        (Function.update_self _ _ _) (Function.update_self _ _ _) false
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_idem] at hwr
      rw [show (j + 1) * (c + 2) = j * (c + 2) + 1 + (c + 1) by ring,
        raRunFrom_add_one_add, hprev, hst, hwr]
      simp only [show j * (c + 1) + (c + 1) = (j + 1) * (c + 1) by ring]
  have hloop_done := hloop L le_rfl
  have hws_end : Function.update tapes (baT5 kP) (raListTape (List.replicate (L * (c + 1)) true))
      (baT2 kP) (Function.update (Function.update heads (baT2 kP) (L : ℤ)) (baT5 kP)
        ((L * (c + 1) : ℕ) : ℤ) (baT2 kP)) = none := by
    simp only [Function.update_of_ne h25, Function.update_self, ht2]
    exact raListTape_of_ge simInp (show simInp.length ≤ L by omega)
  have hst_end : (simMultiTapeTM tm c).step w
      ⟨some .budLoop, false,
        Function.update tapes (baT5 kP) (raListTape (List.replicate (L * (c + 1)) true)),
        Function.update (Function.update heads (baT2 kP) (L : ℤ)) (baT5 kP)
          ((L * (c + 1) : ℕ) : ℤ)⟩ =
      ⟨some (.budLast ⟨0, Nat.zero_lt_succ c⟩), false,
        Function.update tapes (baT5 kP) (raListTape (List.replicate (L * (c + 1)) true)),
        Function.update (Function.update heads (baT2 kP) ((L : ℤ) - 1)) (baT5 kP)
          ((L * (c + 1) : ℕ) : ℤ)⟩ := by
    exact raStep_eq (act := ⟨some (.budLast ⟨0, Nat.zero_lt_succ c⟩), false,
        singleOp (baT2 kP) (none, -1)⟩)
      (by dsimp only [simMultiTapeTM]; rw [hws_end]) rfl rfl (fun _ => by simp)
      (fun i => by
        by_cases h5 : i = baT5 kP
        · subst h5; simp [singleOp_eq_update, h25.symm]
        · by_cases h2 : i = baT2 kP
          · subst h2; simp [singleOp_eq_update, h25]; omega
          · simp [singleOp_eq_update, h2, h5])
  have hlast := sim_budWrite_run tm c w (L * (c + 1))
    (Function.update tapes (baT5 kP) (raListTape (List.replicate (L * (c + 1)) true)))
    (Function.update (Function.update heads (baT2 kP) ((L : ℤ) - 1)) (baT5 kP)
      ((L * (c + 1) : ℕ) : ℤ))
    (Function.update_self _ _ _) (Function.update_self _ _ _) true
  simp only [↓reduceIte, Function.update_idem,
    show L * (c + 1) + (c + 1) = bud by dsimp only [bud]; ring] at hlast
  have hrew2 : ∀ p ≤ L,
      (simMultiTapeTM tm c).runFrom w
        ⟨some .budRew2, false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
          Function.update (Function.update heads (baT2 kP) ((p : ℤ) - 1)) (baT5 kP)
            (bud : ℤ)⟩ (p + 1) =
        ⟨some .budRew5, false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
          Function.update heads (baT5 kP) ((bud : ℤ) - 1)⟩ := by
    intro p hp
    induction p with
    | zero =>
      have hws : Function.update tapes (baT5 kP) (raListTape (List.replicate bud true))
          (baT2 kP) (-1) = none := by
        simp only [Function.update_of_ne h25, ht2]; exact raListTape_neg simInp (by omega)
      have hst : (simMultiTapeTM tm c).step w
          ⟨some .budRew2, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update (Function.update heads (baT2 kP) (-1)) (baT5 kP) (bud : ℤ)⟩ =
          ⟨some .budRew5, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update heads (baT5 kP) ((bud : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .budRew5, false,
            twoOps (baT2 kP) (none, 1) (baT5 kP) (none, -1)⟩)
          (by simp [simMultiTapeTM, hws, h25]) rfl rfl (fun _ => by simp)
          (fun i => by
            by_cases h5 : i = baT5 kP
            · subst h5; simp [twoOps_eq_update]; omega
            · by_cases h2 : i = baT2 kP
              · subst h2; simp [twoOps_eq_update, singleOp_eq_update, h25, hh2]
              · simp [twoOps_eq_update, singleOp_eq_update, h2, h5])
      simpa [raRunFrom_one] using hst
    | succ p ih =>
      have hplt : p < simInp.length := by omega
      have hws : Function.update tapes (baT5 kP) (raListTape (List.replicate bud true))
          (baT2 kP) (p : ℤ) = some simInp[p] := by
        simp only [Function.update_of_ne h25, ht2]; exact raListTape_of_lt simInp hplt
      have hst : (simMultiTapeTM tm c).step w
          ⟨some .budRew2, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update (Function.update heads (baT2 kP) (((p + 1 : ℕ) : ℤ) - 1))
              (baT5 kP) (bud : ℤ)⟩ =
          ⟨some .budRew2, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update (Function.update heads (baT2 kP) ((p : ℤ) - 1)) (baT5 kP)
              (bud : ℤ)⟩ := by
        exact raStep_eq (act := ⟨some .budRew2, false, singleOp (baT2 kP) (none, -1)⟩)
          (by simp [simMultiTapeTM, hws, h25]) rfl rfl (fun _ => by simp)
          (fun i => by
            by_cases h5 : i = baT5 kP
            · subst h5; simp [singleOp_eq_update, h25.symm]
            · by_cases h2 : i = baT2 kP
              · subst h2; simp [singleOp_eq_update, h25]; omega
              · simp [singleOp_eq_update, h2, h5])
      rw [show p + 1 + 1 = 1 + (p + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
      exact ih (by omega)
  have hrew5 : ∀ p ≤ bud,
      (simMultiTapeTM tm c).runFrom w
        ⟨some .budRew5, false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
          Function.update heads (baT5 kP) ((p : ℤ) - 1)⟩ (p + 1) =
        ⟨some (.sim tm.q₀ false none), false,
          Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)), heads⟩ := by
    intro p hp
    induction p with
    | zero =>
      have hws : raListTape (List.replicate bud true) (-1) = none := raListTape_neg _ (by omega)
      have hst : (simMultiTapeTM tm c).step w
          ⟨some .budRew5, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update heads (baT5 kP) (-1)⟩ =
          ⟨some (.sim tm.q₀ false none), false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)), heads⟩ := by
        exact raStep_eq (act := ⟨some (.sim tm.q₀ false none), false,
            singleOp (baT5 kP) (none, 1)⟩)
          (by simp [simMultiTapeTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases h5 : i = baT5 kP <;> simp [singleOp_eq_update, h5, hh5])
      simpa [raRunFrom_one] using hst
    | succ p ih =>
      have hplt : p < (List.replicate bud true).length := by simp; omega
      have hws : raListTape (List.replicate bud true) (p : ℤ) = some true := by
        rw [raListTape_of_lt _ hplt, List.getElem_replicate]
      have hst : (simMultiTapeTM tm c).step w
          ⟨some .budRew5, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update heads (baT5 kP) (((p + 1 : ℕ) : ℤ) - 1)⟩ =
          ⟨some .budRew5, false,
            Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)),
            Function.update heads (baT5 kP) ((p : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .budRew5, false, singleOp (baT5 kP) (none, -1)⟩)
          (by simp [simMultiTapeTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases h5 : i = baT5 kP <;> simp [singleOp_eq_update, h5]; omega)
      rw [show p + 1 + 1 = 1 + (p + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
      exact ih (by omega)
  dsimp only
  rw [RandomAccessTM.runFrom_add (t₁ := L * (c + 2) + 1 + (c + 1) + (L + 1)) (t₂ := bud + 1),
    RandomAccessTM.runFrom_add (t₁ := L * (c + 2) + 1 + (c + 1)) (t₂ := L + 1),
    raRunFrom_add_one_add, hloop_done, hst_end, hlast, hrew2 L le_rfl, hrew5 bud le_rfl]

/-- Unconditional halting of `simMultiTapeTM` within `(3 * c + 5) * simInp.length + (3 * c + 7)`
steps on any input tape `simInp`. -/
private theorem simMultiTapeTM_halts {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (c : ℕ) (w simInp : List Bool)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht2 : tapes (baT2 kP) = raListTape simInp) (ht5 : tapes (baT5 kP) = raListTape [])
    (hh2 : heads (baT2 kP) = 0) (hh5 : heads (baT5 kP) = 0) :
    ((simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩
      ((3 * c + 5) * simInp.length + (3 * c + 7))).state = none := by
  set L := simInp.length
  set bud := (c + 1) * (L + 1)
  have hsetup := sim_budget_setup tm c w simInp tapes heads ht2 ht5 hh2 hh5
  have h52 : baT5 kP ≠ baT2 kP := by intro h; have hv := congrArg Fin.val h; simp at hv
  have hloop : ∀ rem, ∀ (u : ℕ) (cfg : RACfg (kP + 5) (SimState c StateP)),
      u + rem = bud →
      cfg.tapes (baT5 kP) = raListTape (List.replicate bud true) →
      cfg.heads (baT5 kP) = (u : ℤ) →
      (cfg.state = none ∨ ∃ q wl ob, cfg.state = some (.sim q wl ob)) →
      ((simMultiTapeTM tm c).runFrom w cfg (rem + 1)).state = none := by
    intro rem
    induction rem with
    | zero =>
      intro u cfg hur ht5' hh5' hst
      rcases hst with hnone | ⟨q, wl, ob, hsome⟩
      · rw [(simMultiTapeTM tm c).runFrom_of_halted w hnone]; exact hnone
      · have hueq : u = bud := by omega
        have hws5 : cfg.tapes (baT5 kP) (cfg.heads (baT5 kP)) = none := by
          rw [ht5', hh5', hueq]; exact raListTape_of_ge _ (by simp)
        rw [raRunFrom_one, RandomAccessTM.step_eq, hsome]
        simp [simMultiTapeTM, hws5]
    | succ rem ih =>
      intro u cfg hur ht5' hh5' hst
      rcases hst with hnone | ⟨q, wl, ob, hsome⟩
      · rw [(simMultiTapeTM tm c).runFrom_of_halted w hnone]; exact hnone
      · have hult : u < bud := by omega
        have hws5 : cfg.tapes (baT5 kP) (cfg.heads (baT5 kP)) = some true := by
          rw [ht5', hh5', raListTape_of_lt _ (by simp; omega), List.getElem_replicate]
        rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one]
        apply ih (u + 1) ((simMultiTapeTM tm c).step w cfg) (by omega)
        · rw [RandomAccessTM.step_eq, hsome]
          dsimp only [simMultiTapeTM]
          rw [hws5]
          cases (tm.tr q (cfg.tapes (baT2 kP) (cfg.heads (baT2 kP)))
              (fun j => cfg.tapes (baWork j) (cfg.heads (baWork j)))).state <;>
            simp [ht5', h52]
        · rw [RandomAccessTM.step_eq, hsome]
          dsimp only [simMultiTapeTM]
          rw [hws5]
          cases (tm.tr q (cfg.tapes (baT2 kP) (cfg.heads (baT2 kP)))
              (fun j => cfg.tapes (baWork j) (cfg.heads (baWork j)))).state <;>
            simp [hh5', h52]
        · rw [RandomAccessTM.step_eq, hsome]
          dsimp only [simMultiTapeTM]
          rw [hws5]
          cases hns : (tm.tr q (cfg.tapes (baT2 kP) (cfg.heads (baT2 kP)))
              (fun j => cfg.tapes (baWork j) (cfg.heads (baWork j)))).state with
          | none => left; rfl
          | some q' => right; exact ⟨q', _, _, rfl⟩
  have hrun_halt := hloop bud 0
    ⟨some (.sim tm.q₀ false none), false,
      Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)), heads⟩
    (by omega) (by simp) hh5 (Or.inr ⟨tm.q₀, false, none, rfl⟩)
  set T_bud := L * (c + 2) + 1 + (c + 1) + (L + 1) + (bud + 1)
  have hTle : T_bud + (bud + 1) ≤ (3 * c + 5) * L + (3 * c + 7) := by
    dsimp only [T_bud, bud]; nlinarith
  have hhalt_act : ((simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩
      (T_bud + (bud + 1))).state = none := by
    rw [RandomAccessTM.runFrom_add, hsetup]; exact hrun_halt
  rw [(simMultiTapeTM tm c).runFrom_mono_of_halted w _ hTle hhalt_act]
  exact hhalt_act

private lemma simInputStep_spec (simInp : List Bool) (ip : Fin (simInp.length + 2))
    (wasLeft : Bool) (dir : SignType)
    (hL : ip.val = 0 → wasLeft = true)
    (hR : ip.val = simInp.length + 1 → wasLeft = false) :
    let h2 : ℤ := (ip.val : ℤ) - 1
    let ip' := moveInputPos ip dir
    h2 + ((simInputStep (raListTape simInp h2) wasLeft dir).1.cast : ℤ) = (ip'.val : ℤ) - 1 ∧
    (ip'.val = 0 → (simInputStep (raListTape simInp h2) wasLeft dir).2 = true) ∧
    (ip'.val = simInp.length + 1 →
      (simInputStep (raListTape simInp h2) wasLeft dir).2 = false) := by
  have hip := ip.isLt
  by_cases h0 : ip.val = 0
  · have hwl : wasLeft = true := hL h0
    have hws : raListTape simInp ((ip.val : ℤ) - 1) = none := by
      rw [h0]; exact raListTape_neg simInp (by omega)
    dsimp only
    rw [hws, hwl]
    cases dir <;> simp [simInputStep, moveInputPos, h0]
  · by_cases hend : ip.val = simInp.length + 1
    · have hwl : wasLeft = false := hR hend
      have hws : raListTape simInp ((ip.val : ℤ) - 1) = none := by
        rw [hend, show ((simInp.length + 1 : ℕ) : ℤ) - 1 = (simInp.length : ℤ) by omega]
        exact raListTape_of_ge simInp le_rfl
      dsimp only
      rw [hws, hwl]
      have hzn : (SignType.neg : ℤ) = -1 := rfl
      have hzp : (SignType.pos : ℤ) = 1 := rfl
      have hc0 : ((0 : SignType).cast : ℤ) = 0 := rfl
      have hc1 : ((1 : SignType).cast : ℤ) = 1 := rfl
      have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
      cases dir with
      | zero => simp [simInputStep, moveInputPos, hend]
      | neg =>
        have hto : (((simInp.length + 1 : ℕ) : ℤ) + -1).toNat = simInp.length := by omega
        have hlt : simInp.length < simInp.length + 2 := by omega
        simp only [simInputStep, moveInputPos, hend, hzn, hto, hlt, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte, hcn]
        refine ⟨by omega, by simp, by omega⟩
      | pos =>
        have hto : (((simInp.length + 1 : ℕ) : ℤ) + 1).toNat = simInp.length + 2 := by omega
        have hnot : ¬(simInp.length + 2 < simInp.length + 2) := by omega
        simp only [simInputStep, moveInputPos, hend, hzp, hto, hnot, Bool.false_eq_true,
          ↓reduceIte, ↓reduceDIte, hc0]
        refine ⟨by omega, by omega, by simp⟩
    · have hjlt : ip.val - 1 < simInp.length := by omega
      have hpeq : (ip.val : ℤ) - 1 = ((ip.val - 1 : ℕ) : ℤ) := by omega
      have hws : raListTape simInp ((ip.val : ℤ) - 1) = some simInp[ip.val - 1] := by
        rw [hpeq]; exact raListTape_of_lt simInp hjlt
      dsimp only
      rw [hws]
      have hzn : (SignType.neg : ℤ) = -1 := rfl
      have hzz : (SignType.zero : ℤ) = 0 := rfl
      have hzp : (SignType.pos : ℤ) = 1 := rfl
      have hc0 : ((0 : SignType).cast : ℤ) = 0 := rfl
      have hc1 : ((1 : SignType).cast : ℤ) = 1 := rfl
      have hcn : ((-1 : SignType).cast : ℤ) = -1 := rfl
      cases dir with
      | zero =>
        have hto : ((ip.val : ℤ) + 0).toNat = ip.val := by omega
        simp only [simInputStep, moveInputPos, hzz, hto, ip.isLt, ↓reduceDIte, hc0]
        refine ⟨by omega, by omega, by omega⟩
      | neg =>
        have hto : ((ip.val : ℤ) + -1).toNat = ip.val - 1 := by omega
        have hlt : ip.val - 1 < simInp.length + 2 := by omega
        simp only [simInputStep, moveInputPos, hzn, hto, hlt, ↓reduceDIte, hcn]
        refine ⟨by omega, by simp, by omega⟩
      | pos =>
        have hto : ((ip.val : ℤ) + 1).toNat = ip.val + 1 := by omega
        have hlt : ip.val + 1 < simInp.length + 2 := by omega
        simp only [simInputStep, moveInputPos, hzp, hto, hlt, ↓reduceDIte, hc1]
        refine ⟨by omega, by omega, by simp⟩

private lemma raListTape_eq_inputSymbol {kP : ℕ} {StateP : Type} {simInp : List Bool}
    (cfg : Cfg kP Bool StateP simInp) :
    raListTape simInp ((cfg.inputPos.val : ℤ) - 1) = cfg.inputSymbol := by
  have hip := cfg.inputPos.isLt
  by_cases h0 : cfg.inputPos.val = 0
  · rw [h0, Turing.inputSymbol_eq_none_of_boundary (Or.inl h0)]
    exact raListTape_neg simInp (by omega)
  · by_cases hend : cfg.inputPos.val = simInp.length + 1
    · rw [Turing.inputSymbol_eq_none_of_boundary (Or.inr hend), hend,
        show ((simInp.length + 1 : ℕ) : ℤ) - 1 = (simInp.length : ℤ) by omega]
      exact raListTape_of_ge simInp le_rfl
    · have hjlt : cfg.inputPos.val - 1 < simInp.length := by omega
      have hpeq : (cfg.inputPos.val : ℤ) - 1 = ((cfg.inputPos.val - 1 : ℕ) : ℤ) := by omega
      rw [hpeq, raListTape_of_lt simInp hjlt]
      exact (Turing.inputSymbolInner (cfg.inputPos.val - 1) (by omega) hjlt).symm

/-- Exact step-for-step simulation theorem for `simMultiTapeTM` when `tm` halts within
`c * (simInp.length + 1)` steps producing `[ans]`. -/
private theorem simMultiTapeTM_correct {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (c : ℕ) (w simInp : List Bool) (ans : Bool)
    (hcomp : ∃ T ≤ c * (simInp.length + 1),
      (tm.runFrom (tm.initCfg simInp) T).Halted ∧
      (tm.runFrom (tm.initCfg simInp) T).output = [ans])
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht2 : tapes (baT2 kP) = raListTape simInp) (ht5 : tapes (baT5 kP) = raListTape [])
    (hh2 : heads (baT2 kP) = 0) (hh5 : heads (baT5 kP) = 0)
    (hworkT : ∀ j : Fin kP, tapes (baWork j) = fun _ => none)
    (hworkH : ∀ j : Fin kP, heads (baWork j) = 0) :
    let res := (simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩
      ((3 * c + 5) * simInp.length + (3 * c + 7))
    res.state = none ∧ res.accepted = ans := by
  classical
  have h25 : baT2 kP ≠ baT5 kP := by intro h; have hv := congrArg Fin.val h; simp at hv
  set L := simInp.length
  set bud := (c + 1) * (L + 1)
  obtain ⟨T0, hT0_le, hT0_halt, hT0_out⟩ := hcomp
  have hex : ∃ u, (tm.runFrom (tm.initCfg simInp) u).state = none := ⟨T0, hT0_halt⟩
  set T := Nat.find hex
  have hT_le : T ≤ T0 := Nat.find_min' hex hT0_halt
  have hT_halt : (tm.runFrom (tm.initCfg simInp) T).state = none := Nat.find_spec hex
  have hT_nh : ∀ u < T, (tm.runFrom (tm.initCfg simInp) u).state ≠ none := fun u hu =>
    Nat.find_min hex hu
  have hT_out : (tm.runFrom (tm.initCfg simInp) T).output = [ans] := by
    have heq : tm.runFrom (tm.initCfg simInp) T0 = tm.runFrom (tm.initCfg simInp) T := by
      rw [show T0 = T + (T0 - T) by omega, runFrom_add]
      induction (T0 - T) with
      | zero => rfl
      | succ d ih =>
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, ih,
          MultiTapeTM.step_of_halt hT_halt]
    rw [← heq]; exact hT0_out
  have hT_lt_bud : T < bud := by dsimp only [bud]; nlinarith
  have hT_pos : 0 < T := by
    by_contra h0
    have : T = 0 := by omega
    rw [this] at hT_halt
    simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init] at hT_halt
  have hsetup := sim_budget_setup tm c w simInp tapes heads ht2 ht5 hh2 hh5
  let startCfg : RACfg (kP + 5) (SimState c StateP) :=
    ⟨some (.sim tm.q₀ false none), false,
      Function.update tapes (baT5 kP) (raListTape (List.replicate bud true)), heads⟩
  -- Step-by-step invariant for `u < T` (before halting).
  have hinv : ∀ u < T,
      let cTM := tm.runFrom (tm.initCfg simInp) u
      let cRA := (simMultiTapeTM tm c).runFrom w startCfg u
      ∃ (q : StateP) (wl : Bool),
        cTM.state = some q ∧
        cRA.state = some (.sim q wl cTM.output.head?) ∧
        cRA.tapes (baT2 kP) = raListTape simInp ∧
        cRA.heads (baT2 kP) = (cTM.inputPos.val : ℤ) - 1 ∧
        (cTM.inputPos.val = 0 → wl = true) ∧
        (cTM.inputPos.val = simInp.length + 1 → wl = false) ∧
        cRA.tapes (baT5 kP) = raListTape (List.replicate bud true) ∧
        cRA.heads (baT5 kP) = (u : ℤ) ∧
        (∀ j : Fin kP, cRA.tapes (baWork j) = cTM.workTapes j ∧
          cRA.heads (baWork j) = cTM.workTapePos j) := by
    intro u
    induction u with
    | zero =>
      intro _
      refine ⟨tm.q₀, false, rfl, rfl,
        by simp [startCfg, h25, ht2],
        by simp [startCfg, hh2,
          MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init],
        by simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init], fun _ => rfl,
        by simp [startCfg],
        by simp [startCfg, hh5], fun j => ?_⟩
      have hj5 : baWork j ≠ baT5 kP := by
        intro h; have hv := congrArg Fin.val h; simp only [baWork_val, baT5_val] at hv; omega
      exact ⟨by simp [startCfg, hj5, hworkT j,
          MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init],
        by simp [startCfg, hworkH j,
          MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
    | succ u ih =>
      intro hu
      obtain ⟨q, wl, hqTM, hqRA, ht2', hh2', hL', hR', ht5', hh5', hwk'⟩ := ih (by omega)
      set cTM := tm.runFrom (tm.initCfg simInp) u
      set cRA := (simMultiTapeTM tm c).runFrom w startCfg u
      have hws5 : cRA.tapes (baT5 kP) (cRA.heads (baT5 kP)) = some true := by
        rw [ht5', hh5', raListTape_of_lt _ (by simp; omega), List.getElem_replicate]
      have hws2 : cRA.tapes (baT2 kP) (cRA.heads (baT2 kP)) = cTM.inputSymbol := by
        rw [ht2', hh2']; exact raListTape_eq_inputSymbol cTM
      have hwks : (fun j : Fin kP => cRA.tapes (baWork j) (cRA.heads (baWork j))) =
          cTM.workTapeSymbols := by
        funext j; rw [(hwk' j).1, (hwk' j).2]; rfl
      set act := tm.tr q cTM.inputSymbol cTM.workTapeSymbols
      have hcTM_succ : tm.runFrom (tm.initCfg simInp) (u + 1) = act.apply cTM := by
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
          MultiTapeTM.step_of_state hqTM]
      have hnext_ne : act.state ≠ none := by
        have := hT_nh (u + 1) hu
        rwa [hcTM_succ] at this
      cases hq' : act.state with
      | none => exact absurd hq' hnext_ne
      | some q' =>
        have hstep_in := simInputStep_spec simInp cTM.inputPos wl act.inputTape hL' hR'
        have hout_eq : cTM.output.head?.or act.output = (act.apply cTM).output.head? := by
          cases ho : act.output with
          | none => simp [Action.apply, ho]
          | some b =>
            cases hc : cTM.output <;> simp [Action.apply, ho, hc]
        have hcRA_succ : (simMultiTapeTM tm c).runFrom w startCfg (u + 1) =
            (simMultiTapeTM tm c).step w cRA := by
          rw [RandomAccessTM.runFrom_eq_iterate, Function.iterate_succ_apply',
            ← RandomAccessTM.runFrom_eq_iterate]
        have hstep_eq : (simMultiTapeTM tm c).step w cRA =
            ⟨some (.sim q' (simInputStep cTM.inputSymbol wl act.inputTape).2
                (cTM.output.head?.or act.output)), false,
              fun r =>
                if r = baT2 kP then cRA.tapes r
                else if r = baT5 kP then cRA.tapes r
                else if h : 6 ≤ r.val then
                  match (act.workTapes ⟨r.val - 6, by omega⟩).1 with
                  | none => cRA.tapes r
                  | some v => Function.update (cRA.tapes r) (cRA.heads r) v
                else cRA.tapes r,
              fun r => cRA.heads r +
                (if r = baT2 kP then (simInputStep cTM.inputSymbol wl act.inputTape).1
                 else if r = baT5 kP then 1
                 else if h : 6 ≤ r.val then (act.workTapes ⟨r.val - 6, by omega⟩).2
                 else 0).cast⟩ := by
          rw [RandomAccessTM.step_eq, hqRA]
          dsimp only [simMultiTapeTM]
          rw [hws5, hws2, hwks]
          simp only [act, hq']
          refine RACfg.ext rfl rfl (funext fun r => ?_) (funext fun r => ?_)
          · by_cases h2 : r = baT2 kP
            · simp [h2]
            · by_cases h5 : r = baT5 kP
              · subst h5; simp [h25.symm]
              · by_cases h6 : 6 ≤ r.val
                · simp only [h2, h5, h6, ↓reduceIte, ↓reduceDIte]
                  cases (act.workTapes ⟨r.val - 6, by omega⟩).1 <;> rfl
                · simp [h2, h5, h6]
          · by_cases h2 : r = baT2 kP
            · simp [h2]
            · by_cases h5 : r = baT5 kP
              · subst h5; simp [h25.symm]
              · by_cases h6 : 6 ≤ r.val
                · simp [h2, h5, h6]
                · simp [h2, h5, h6]
        have hsym_eq : raListTape simInp ((cTM.inputPos.val : ℤ) - 1) = cTM.inputSymbol :=
          raListTape_eq_inputSymbol cTM
        refine ⟨q', (simInputStep cTM.inputSymbol wl act.inputTape).2, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, fun j => ?_⟩
        · rw [hcTM_succ]; simp [Action.apply, hq']
        · rw [hcRA_succ, hstep_eq, hcTM_succ, hout_eq]
        · rw [hcRA_succ, hstep_eq]; simp [ht2']
        · rw [hcRA_succ, hstep_eq, hcTM_succ]
          simp only [↓reduceIte, hh2', Action.apply]
          rw [← hsym_eq]; exact hstep_in.1
        · rw [hcTM_succ]; simp only [Action.apply]; rw [← hsym_eq]; exact hstep_in.2.1
        · rw [hcTM_succ]; simp only [Action.apply]; rw [← hsym_eq]; exact hstep_in.2.2
        · rw [hcRA_succ, hstep_eq]; simp [ht5', h25.symm]
        · rw [hcRA_succ, hstep_eq]; simp [hh5', h25.symm]
        · have hj2 : baWork j ≠ baT2 kP := by
            intro h; have hv := congrArg Fin.val h; simp only [baWork_val, baT2_val] at hv; omega
          have hj5 : baWork j ≠ baT5 kP := by
            intro h; have hv := congrArg Fin.val h; simp only [baWork_val, baT5_val] at hv; omega
          have hj6 : 6 ≤ (baWork j).val := by simp only [baWork_val]; omega
          have hjidx : (⟨(baWork j).val - 6, by omega⟩ : Fin kP) = j := by ext; simp
          rw [hcRA_succ, hstep_eq, hcTM_succ]
          simp only [hj2, hj5, hj6, ↓reduceIte, ↓reduceDIte, hjidx, Action.apply]
          constructor
          · cases hwr : (act.workTapes j).1 <;> simp [(hwk' j).1, (hwk' j).2]
          · simp [(hwk' j).2]
  -- Final step `T - 1 → T` where `tm` halts with `output = [ans]`.
  obtain ⟨q, wl, hqTM, hqRA, ht2', hh2', _, _, ht5', hh5', hwk'⟩ := hinv (T - 1) (by omega)
  set cTM := tm.runFrom (tm.initCfg simInp) (T - 1)
  set cRA := (simMultiTapeTM tm c).runFrom w startCfg (T - 1)
  have hws5 : cRA.tapes (baT5 kP) (cRA.heads (baT5 kP)) = some true := by
    rw [ht5', hh5', raListTape_of_lt _ (by simp; omega), List.getElem_replicate]
  have hws2 : cRA.tapes (baT2 kP) (cRA.heads (baT2 kP)) = cTM.inputSymbol := by
    rw [ht2', hh2']; exact raListTape_eq_inputSymbol cTM
  have hwks : (fun j : Fin kP => cRA.tapes (baWork j) (cRA.heads (baWork j))) =
      cTM.workTapeSymbols := by
    funext j; rw [(hwk' j).1, (hwk' j).2]; rfl
  set act := tm.tr q cTM.inputSymbol cTM.workTapeSymbols
  have hcTM_T : tm.runFrom (tm.initCfg simInp) T = act.apply cTM := by
    rw [show T = (T - 1) + 1 by omega, MultiTapeTM.runFrom, Function.iterate_succ_apply',
      ← MultiTapeTM.runFrom, MultiTapeTM.step_of_state hqTM]
  have hact_none : act.state = none := by
    have := hT_halt; rw [hcTM_T] at this; exact this
  have hout_ans : (cTM.output.head?.or act.output).getD false = ans := by
    have hout_eq : cTM.output.head?.or act.output = (act.apply cTM).output.head? := by
      cases ho : act.output with
      | none => simp [Action.apply, ho]
      | some b => cases hc : cTM.output <;> simp [Action.apply, ho, hc]
    rw [hout_eq, ← hcTM_T, hT_out]; rfl
  have hfinal_T : ((simMultiTapeTM tm c).runFrom w startCfg T).state = none ∧
      ((simMultiTapeTM tm c).runFrom w startCfg T).accepted = ans := by
    have hstepT : (simMultiTapeTM tm c).runFrom w startCfg T =
        (simMultiTapeTM tm c).step w cRA := by
      rw [show T = (T - 1) +
        1 by omega, RandomAccessTM.runFrom_eq_iterate, Function.iterate_succ_apply',
        ← RandomAccessTM.runFrom_eq_iterate]
    rw [hstepT, RandomAccessTM.step_eq, hqRA]
    dsimp only [simMultiTapeTM]
    rw [hws5, hws2, hwks]
    change _ ∧ _
    simp [act, hact_none, hout_ans]
  set T_bud := L * (c + 2) + 1 + (c + 1) + (L + 1) + (bud + 1)
  have hTle : T_bud + T ≤ (3 * c + 5) * L + (3 * c + 7) := by
    dsimp only [T_bud, bud]; nlinarith
  have hrun_T : (simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩ (T_bud + T) =
      (simMultiTapeTM tm c).runFrom w startCfg T := by
    rw [RandomAccessTM.runFrom_add, hsetup]
  have hhalt_T : ((simMultiTapeTM tm c).runFrom w ⟨some .budLoop, false, tapes, heads⟩
      (T_bud + T)).state = none := by rw [hrun_T]; exact hfinal_T.1
  dsimp only
  rw [(simMultiTapeTM tm c).runFrom_mono_of_halted w _ hTle hhalt_T, hrun_T]
  exact hfinal_T

/-! ### Bridge A: Composing All Four Mini-Machines -/

private noncomputable def bridgeATM {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (B c : ℕ) :
    RandomAccessTM (kP + 5)
      (((BinSearchState ⊕ ScanPrefixState B) ⊕ SubAppendState) ⊕ SimState c StateP) :=
  (((binSearchLenTM (kP + 4)).seq (scanPrefixTM kP B)).seq (subAndAppendTM kP)).seq
    (simMultiTapeTM tm c)

private abbrev bridgeA_T1 (N : ℕ) : ℕ := 6 * ell N + 5
private abbrev bridgeA_T2 (B N : ℕ) : ℕ := (16 * B + 18) * ell N + (16 * B + 20)
private abbrev bridgeA_T3 (B N : ℕ) : ℕ := (2 * B + 7) * ell N + (2 * B + 12)
private abbrev bridgeA_T4 (B c N : ℕ) : ℕ :=
  (3 * c + 5) * ((2 * B + 3) * ell N + (2 * B + 2)) + (3 * c + 7)
private abbrev bridgeA_Ttot (B c N : ℕ) : ℕ :=
  ((bridgeA_T1 N + bridgeA_T2 B N) + bridgeA_T3 B N) + bridgeA_T4 B c N

private lemma bridgeA_halts {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP)
    (B c : ℕ) (w : List Bool) :
    ((bridgeATM tm B c).run w (bridgeA_Ttot B c w.length)).state = none := by
  let M1 := binSearchLenTM (kP + 4)
  let M2 := scanPrefixTM kP B
  let M3 := subAndAppendTM kP
  let M4 := simMultiTapeTM tm c
  let M12 := M1.seq M2
  let M123 := M12.seq M3
  let M := M123.seq M4
  let T1 := bridgeA_T1
  let T2 := bridgeA_T2 B
  let T3 := bridgeA_T3 B
  let T4 := bridgeA_T4 B c
  change (M.run w (((T1 w.length + T2 w.length) + T3 w.length) + T4 w.length)).state = none
  set N := w.length
  have hinit_eq : (RACfg.init M.q₀ : RACfg (kP + 5) _) =
      (((RACfg.init M1.q₀).mapState .inl).mapState .inl).mapState .inl := rfl
  have h1 : M1.runFrom w (RACfg.init M1.q₀) (T1 N) =
      ⟨none, true, Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits),
        fun _ => 0⟩ :=
    binSearchLenTM_spec (kP + 4) w (fun _ _ => none) (fun _ => 0)
      (by funext z; simp [raListTape_eq_dite]) (by funext z; simp [raListTape_eq_dite]) rfl rfl
  have h1_halt : (M1.runFrom w (RACfg.init M1.q₀) (T1 N)).state = none := by
    rw [h1]
  have h12 := M1.seq_spec M2 w (RACfg.init M1.q₀) (T1 N) (T2 N) (by simp) h1_halt
  have h2 := scanPrefixTM_halts kP B w
    (Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits)) (fun _ => 0)
    (by funext z; simp [raListTape_eq_dite, show baT0 kP ≠ baT1 kP by
      intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    (Function.update_self _ _ _)
    (by funext z; simp [raListTape_eq_dite, show baT2 kP ≠ baT1 kP by
      intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    (by funext z; simp [raListTape_eq_dite, show baT3 kP ≠ baT1 kP by
      intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    rfl rfl rfl rfl
  have h12_eq : M12.runFrom w ((RACfg.init M1.q₀).mapState .inl) (T1 N + T2 N) =
      (M2.runFrom w ⟨some M2.q₀, false,
        Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits),
          fun _ => 0⟩ (T2 N)).mapState .inr := by
    have h := h12.2 (by rw [h1]) (by rw [h1]; exact h2.1)
    rw [h1] at h
    exact h
  have h12_halt : (M12.runFrom w ((RACfg.init M1.q₀).mapState .inl) (T1 N + T2 N)).state =
      none := by
    rw [h12_eq]; simp only [RACfg.mapState_state, Option.map_eq_none_iff]; exact h2.1
  have h123 := M12.seq_spec M3 w ((RACfg.init M1.q₀).mapState .inl) (T1 N + T2 N) (T3 N)
    (by simp) h12_halt
  set end2 := (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false,
    Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits), fun _ => 0⟩ (T2 N)
  cases hacc2 : end2.accepted with
  | false =>
    have h123_eq : M123.runFrom w (((RACfg.init M1.q₀).mapState .inl).mapState .inl)
        (T1 N + T2 N + T3 N) = ⟨none, false, end2.tapes, end2.heads⟩ := by
      have h := h123.1 (by rw [h12_eq]; exact hacc2)
      rw [h12_eq] at h; exact h
    have h1234 := M123.seq_spec M4 w (((RACfg.init M1.q₀).mapState .inl).mapState .inl)
      (T1 N + T2 N + T3 N) (T4 N) (by simp)
      (by rw [h123_eq])
    rw [RandomAccessTM.run_eq_runFrom, hinit_eq, h1234.1 (by rw [h123_eq])]
  | true =>
    obtain ⟨pref, hpref_cap, hpref_N, ht0_2, hh0_2, ht1_2, hh1_2, ht2_2, hh2_2, hpres2⟩ :=
      h2.2 hacc2
    have h3_spec := subAndAppendTM_spec kP w pref hpref_N end2.tapes end2.heads
      ht0_2 hh0_2 ht1_2 hh1_2 ht2_2 hh2_2
      (by rw [(hpres2 (baT4 kP) (by simp)).1]; funext z; simp [raListTape_eq_dite,
        show baT4 kP ≠ baT1 kP by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
      (by rw [(hpres2 (baT4 kP) (by simp)).2])
    have hT3_ge : 5 * ell N + pref.length + 10 ≤ T3 N := by
      dsimp only [T3, bridgeA_T3]; nlinarith
    have h3_mono := M3.runFrom_mono_of_halted w ⟨some (.subLoop false), false, end2.tapes,
      end2.heads⟩ hT3_ge h3_spec.1
    set end3 := (subAndAppendTM kP).runFrom w ⟨some (.subLoop false), false, end2.tapes,
      end2.heads⟩ (T3 N)
    have h3_halt : end3.state = none := by rw [h3_mono]; exact h3_spec.1
    have h3_acc : end3.accepted = true := by rw [h3_mono]; exact h3_spec.2.1
    have h123_eq : M123.runFrom w (((RACfg.init M1.q₀).mapState .inl).mapState .inl)
        (T1 N + T2 N + T3 N) = end3.mapState .inr := by
      have h := h123.2 (by rw [h12_eq]; exact hacc2) (by rw [h12_eq]; exact h3_halt)
      rw [h12_eq] at h; exact h
    set simInp := pref ++ (N - pref.length).bits
    have hsim_len : simInp.length ≤ (2 * B + 3) * ell N + (2 * B + 2) := by
      have hsub_len : (N - pref.length).bits.length ≤ ell N := by
        rw [bits_length_eq_ell]; exact ell_mono (Nat.sub_le N pref.length)
      simp only [simInp, List.length_append]
      nlinarith
    have hT4_ge : (3 * c + 5) * simInp.length + (3 * c + 7) ≤ T4 N := by
      dsimp only [T4, bridgeA_T4]; nlinarith
    have h4_base := simMultiTapeTM_halts tm c w simInp end3.tapes end3.heads
      (by rw [h3_mono]; exact h3_spec.2.2.1)
      (by rw [h3_mono, (h3_spec.2.2.2.2 (baT5 kP) (by simp)).1,
        (hpres2 (baT5 kP) (by simp)).1]; funext z; simp [raListTape_eq_dite,
        show baT5 kP ≠ baT1 kP by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
      (by rw [h3_mono]; exact h3_spec.2.2.2.1)
      (by rw [h3_mono, (h3_spec.2.2.2.2 (baT5 kP) (by simp)).2,
        (hpres2 (baT5 kP) (by simp)).2])
    have h4_halt : (M4.runFrom w ⟨some M4.q₀, false, end3.tapes, end3.heads⟩ (T4 N)).state =
        none := by
      have hm := M4.runFrom_mono_of_halted w ⟨some M4.q₀, false, end3.tapes, end3.heads⟩
        hT4_ge h4_base
      rw [hm]; exact h4_base
    have h1234 := M123.seq_spec M4 w (((RACfg.init M1.q₀).mapState .inl).mapState .inl)
      (T1 N + T2 N + T3 N) (T4 N) (by simp)
      (by rw [h123_eq]; simp only [RACfg.mapState_state, Option.map_eq_none_iff]; exact h3_halt)
    have hfin := h1234.2 (by rw [h123_eq]; exact h3_acc) (by rw [h123_eq]; exact h4_halt)
    rw [h123_eq] at hfin
    rw [RandomAccessTM.run_eq_runFrom, hinit_eq, hfin]
    simp only [RACfg.mapState_state, Option.map_eq_none_iff]; exact h4_halt

private lemma bridgeA_correct {α : Type*} (encA : α ↪ List Bool) (P : α × ℕ → Bool)
    {kP : ℕ} {StateP : Type} (tm : MultiTapeTM kP Bool StateP) (B c : ℕ)
    (htm : tm.ComputesFunInTimeAndSpace (encPair encA encNat) encBool P
      (fun a => c * ((encPair encA encNat a).length + 1))
      (fun a => c * ((encPair encA encNat a).length + 1)))
    (a : α) (n : ℕ) (hlen : (encA a).length ≤ B * (ell n + 1)) :
    ((bridgeATM tm B c).run (dclWord encA a n)
      (bridgeA_Ttot B c (dclWord encA a n).length)).accepted = P (a, n) := by
  let M1 := binSearchLenTM (kP + 4)
  let M2 := scanPrefixTM kP B
  let M3 := subAndAppendTM kP
  let M4 := simMultiTapeTM tm c
  let M12 := M1.seq M2
  let M123 := M12.seq M3
  let M := M123.seq M4
  let T1 := bridgeA_T1
  let T2 := bridgeA_T2 B
  let T3 := bridgeA_T3 B
  let T4 := bridgeA_T4 B c
  set w := dclWord encA a n
  set N := w.length
  change (M.run w (((T1 N + T2 N) + T3 N) + T4 N)).accepted = P (a, n)
  have hinit_eq : (RACfg.init M.q₀ : RACfg (kP + 5) _) =
      (((RACfg.init M1.q₀).mapState .inl).mapState .inl).mapState .inl := rfl
  have h1 : M1.runFrom w (RACfg.init M1.q₀) (T1 N) =
      ⟨none, true, Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits),
        fun _ => 0⟩ :=
    binSearchLenTM_spec (kP + 4) w (fun _ _ => none) (fun _ => 0)
      (by funext z; simp [raListTape_eq_dite]) (by funext z; simp [raListTape_eq_dite]) rfl rfl
  have h1_halt : (M1.runFrom w (RACfg.init M1.q₀) (T1 N)).state = none := by
    rw [h1]
  have h12 := M1.seq_spec M2 w (RACfg.init M1.q₀) (T1 N) (T2 N) (by simp) h1_halt
  have h2 := scanPrefixTM_dclWord encA kP B a n hlen
    (Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits)) (fun _ => 0)
    (by funext z; simp [raListTape_eq_dite, show baT0 kP ≠ baT1 kP by
      intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    (Function.update_self _ _ _)
    (by funext z; simp [raListTape_eq_dite, show baT2 kP ≠ baT1 kP by
      intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    (by funext z; simp [raListTape_eq_dite, show baT3 kP ≠ baT1 kP by
      intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    rfl rfl rfl rfl
  set end2 := (scanPrefixTM kP B).runFrom w ⟨some .capLoop, false,
    Function.update (fun _ _ => none) (baT1 kP) (raListTape N.bits), fun _ => 0⟩ (T2 N)
  have h12_eq : M12.runFrom w ((RACfg.init M1.q₀).mapState .inl) (T1 N + T2 N) =
      end2.mapState .inr := by
    have h := h12.2 (by rw [h1]) (by rw [h1]; exact h2.1)
    rw [h1] at h
    exact h
  have hfr_le_N : (frame (encA a)).length ≤ N := by simp [N, w, dclWord_eq_append]
  have hsub_eq_n : N - (frame (encA a)).length = n := by simp [N, w, dclWord_eq_append]
  have h3_spec := subAndAppendTM_spec kP w (frame (encA a)) hfr_le_N end2.tapes end2.heads
    h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1
    (by rw [(h2.2.2.2.2.2.2.2.2 (baT4 kP) (by simp)).1]; funext z; simp [raListTape_eq_dite,
      show baT4 kP ≠ baT1 kP by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    (by rw [(h2.2.2.2.2.2.2.2.2 (baT4 kP) (by simp)).2])
  have hfr_le_cap : (frame (encA a)).length ≤ (2 * B + 2) * (ell N + 1) := by
    have hn_le : n ≤ N := by simp [N, w, dclWord_eq_append]
    have h1' : ell n ≤ ell N := ell_mono hn_le
    have h2' : (encA a).length ≤ B * (ell N + 1) := hlen.trans (Nat.mul_le_mul_left B (by omega))
    simp only [length_frame]; nlinarith
  have hT3_ge : 5 * ell N + (frame (encA a)).length + 10 ≤ T3 N := by
    dsimp only [T3, bridgeA_T3]; nlinarith
  have h3_mono := M3.runFrom_mono_of_halted w ⟨some (.subLoop false), false, end2.tapes,
    end2.heads⟩ hT3_ge h3_spec.1
  set end3 := (subAndAppendTM kP).runFrom w ⟨some (.subLoop false), false, end2.tapes,
    end2.heads⟩ (T3 N)
  have h123 := M12.seq_spec M3 w ((RACfg.init M1.q₀).mapState .inl) (T1 N + T2 N) (T3 N)
    (by simp)
    (by rw [h12_eq]; simp only [RACfg.mapState_state, Option.map_eq_none_iff]; exact h2.1)
  have h123_eq : M123.runFrom w (((RACfg.init M1.q₀).mapState .inl).mapState .inl)
      (T1 N + T2 N + T3 N) = end3.mapState .inr := by
    have h := h123.2 (by rw [h12_eq]; exact h2.2.1)
      (by rw [h12_eq]; change end3.state = none; rw [h3_mono]; exact h3_spec.1)
    rw [h12_eq] at h; exact h
  set simInp := encPair encA encNat (a, n)
  have hsim_eq : frame (encA a) ++ (N - (frame (encA a)).length).bits = simInp := by
    rw [hsub_eq_n]; rfl
  have hsim_len : simInp.length ≤ (2 * B + 3) * ell N + (2 * B + 2) := by
    have hn_bits : n.bits.length ≤ ell N := by
      rw [bits_length_eq_ell]; exact ell_mono (by simp [N, w, dclWord_eq_append])
    rw [← hsim_eq, hsub_eq_n, List.length_append]
    nlinarith
  have hT4_ge : (3 * c + 5) * simInp.length + (3 * c + 7) ≤ T4 N := by
    dsimp only [T4, bridgeA_T4]; nlinarith
  have hcomp : ∃ T ≤ c * (simInp.length + 1),
      (tm.runFrom (tm.initCfg simInp) T).Halted ∧
      (tm.runFrom (tm.initCfg simInp) T).output = [P (a, n)] := by
    obtain ⟨p, hp_head, hp_halt, hp_out, hp_len, -⟩ :=
      MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath.mp (htm (a, n))
    refine ⟨p.length, hp_len, ?_, ?_⟩
    · rwa [← hp_head, ← MultiTapeTM.runPath_last_eq_runFrom]
    · rwa [← hp_head, ← MultiTapeTM.runPath_last_eq_runFrom]
  have h4_base := simMultiTapeTM_correct tm c w simInp (P (a, n)) hcomp end3.tapes end3.heads
    (by rw [h3_mono, ← hsim_eq]; exact h3_spec.2.2.1)
    (by rw [h3_mono, (h3_spec.2.2.2.2 (baT5 kP) (by simp)).1,
      (h2.2.2.2.2.2.2.2.2 (baT5 kP) (by simp)).1]; funext z; simp [raListTape_eq_dite,
      show baT5 kP ≠ baT1 kP by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv])
    (by rw [h3_mono]; exact h3_spec.2.2.2.1)
    (by rw [h3_mono, (h3_spec.2.2.2.2 (baT5 kP) (by simp)).2,
      (h2.2.2.2.2.2.2.2.2 (baT5 kP) (by simp)).2])
    (fun j => by
      rw [h3_mono, (h3_spec.2.2.2.2 (baWork j) (by simp only [baWork_val]; omega)).1,
        (h2.2.2.2.2.2.2.2.2 (baWork j) (by simp only [baWork_val]; omega)).1]
      simp [baWork_ne_baT1 j])
    (fun j => by
      rw [h3_mono, (h3_spec.2.2.2.2 (baWork j) (by simp only [baWork_val]; omega)).2,
        (h2.2.2.2.2.2.2.2.2 (baWork j) (by simp only [baWork_val]; omega)).2])
  have h4_mono := M4.runFrom_mono_of_halted w ⟨some .budLoop, false, end3.tapes, end3.heads⟩
    hT4_ge h4_base.1
  have h1234 := M123.seq_spec M4 w (((RACfg.init M1.q₀).mapState .inl).mapState .inl)
    (T1 N + T2 N + T3 N) (T4 N) (by simp)
    (by
      rw [h123_eq]; simp only [RACfg.mapState_state, Option.map_eq_none_iff]
      rw [h3_mono]; exact h3_spec.1)
  have hfin := h1234.2
    (by rw [h123_eq]; change end3.accepted = true; rw [h3_mono]; exact h3_spec.2.1)
    (by
      rw [h123_eq]
      change (M4.runFrom w ⟨some .budLoop, false, end3.tapes, end3.heads⟩ (T4 N)).state = none
      rw [h4_mono]; exact h4_base.1)
  rw [h123_eq] at hfin
  rw [RandomAccessTM.run_eq_runFrom, hinit_eq, hfin]
  simp only [RACfg.mapState_accepted]
  change (M4.runFrom w ⟨some .budLoop, false, end3.tapes, end3.heads⟩ (T4 N)).accepted = P (a, n)
  rw [h4_mono, h4_base.2]

/-- **Bridge A**: Every binary predicate `P : α × ℕ → Bool` computable in linear time on a
`Cslib` multi-tape Turing machine (`ComputableInDegree P (encPair encA encNat) encBool 1 1`) is
decided in `DLOGTIME` on direct-connection query words `dclWord encA a n = frame (encA a) ++ 1^n`
for every argument-encoding factor `B`. -/
theorem decidesInDlogtime_of_computableInDegree {α : Type*} (encA : α ↪ List Bool)
    (P : α × ℕ → Bool)
    (hP : ComputableInDegree P (encPair encA encNat) encBool 1 1) (B : ℕ) :
    DecidesInDlogtime encA B P := by
  obtain ⟨c, kP, StateP, hFinP, tm, htm⟩ := ComputableInDegree.one_one_iff.mp hP
  let c₁ : ℕ := 6 + (16 * B + 18) + (2 * B + 7) + (3 * c + 5) * (2 * B + 3)
  let c₂ : ℕ := 5 + (16 * B + 20) + (2 * B + 12) + (3 * c + 5) * (2 * B + 2) + (3 * c + 7)
  have hTtot_eq : ∀ N, bridgeA_Ttot B c N = c₁ * ell N + c₂ := fun N => by
    dsimp only [bridgeA_Ttot, bridgeA_T1, bridgeA_T2, bridgeA_T3, bridgeA_T4, c₁, c₂]; ring
  let L : Set (List Bool) :=
    { w | ((bridgeATM tm B c).run w (c₁ * ell w.length + c₂)).accepted = true }
  refine ⟨L, ⟨kP + 5, _, inferInstance, bridgeATM tm B c, c₁, c₂, fun w => ?_⟩, fun a n hlen => ?_⟩
  · exact ⟨by dsimp only; rw [← hTtot_eq]; exact bridgeA_halts tm B c w, Iff.rfl⟩
  · change ((bridgeATM tm B c).run (dclWord encA a n)
      (c₁ * ell (dclWord encA a n).length + c₂)).accepted = true ↔ P (a, n) = true
    rw [← hTtot_eq, bridgeA_correct encA P tm B c htm a n hlen]

end Papers.arxiv_2508_19392
