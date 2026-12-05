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

public import Papers.arxiv_2508_19392.DlogtimeScan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Subtraction and Input-Tape Reconstruction Mini-Machine for Bridge A

Implements `subAndAppendTM`, computing `n = w.length - offset` in binary, stripping trailing
zeros, appending `n.bits` onto Tape `2`, and rewinding Tape `2` to position `0` in
`O(ell w.length + offset)` steps.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Turing Turing.MultiTapeTM

/-! ### Mini-Machine 3: Binary Subtraction `n = N - offset` and Appending `n.bits` onto Tape `2` -/

/-- Control states for binary subtraction and appending `n.bits`. -/
inductive SubAppendState
  | subLoop (borrow : Bool) | stripTrail | rew4 | append4 | rew2
  deriving DecidableEq

instance instFiniteSubAppendState : Finite SubAppendState :=
  Finite.of_equiv (Fin 6)
    { toFun := fun i => match i.val with
        | 0 => .subLoop false | 1 => .subLoop true | 2 => .stripTrail
        | 3 => .rew4 | 4 => .append4 | _ => .rew2
      invFun := fun s => match s with
        | .subLoop false => ⟨0, by decide⟩ | .subLoop true => ⟨1, by decide⟩
        | .stripTrail => ⟨2, by decide⟩ | .rew4 => ⟨3, by decide⟩
        | .append4 => ⟨4, by decide⟩ | .rew2 => ⟨5, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s with | subLoop b => cases b <;> rfl | _ => rfl }

/-- Random-access TM computing `n = N - offset` and appending `n.bits` onto Tape `2`. -/
@[expose] def subAndAppendTM (kP : ℕ) : RandomAccessTM (kP + 5) SubAppendState where
  q₀ := .subLoop false
  tr q _ ws :=
    let t0 := baT0 kP; let t1 := baT1 kP; let t2 := baT2 kP; let t4 := baT4 kP
    match q with
    | .subLoop borrow =>
      match ws t1, ws t0 with
      | none, none => ⟨some .stripTrail, false, singleOp t4 (none, -1)⟩
      | oa, ob =>
        let a := oa.getD false
        let b := ob.getD false
        let nextBorrow := (!a && (b || borrow)) || (b && borrow)
        ⟨some (.subLoop nextBorrow), false,
          threeOps t0 (none, 1) t1 (none, 1) t4 (some (some (a ^^ (b ^^ borrow))), 1)⟩
    | .stripTrail =>
      match ws t4 with
      | some false => ⟨some .stripTrail, false, singleOp t4 (some none, -1)⟩
      | some true => ⟨some .rew4, false, singleOp t4 (none, -1)⟩
      | none => ⟨some .rew2, false, twoOps t4 (none, 1) t2 (none, -1)⟩
    | .rew4 =>
      match ws t4 with
      | some _ => ⟨some .rew4, false, singleOp t4 (none, -1)⟩
      | none => ⟨some .append4, false, singleOp t4 (none, 1)⟩
    | .append4 =>
      match ws t4 with
      | some b => ⟨some .append4, false, twoOps t4 (none, 1) t2 (some (some b), 1)⟩
      | none => ⟨some .rew2, false, singleOp t2 (none, -1)⟩
    | .rew2 =>
      match ws t2 with
      | some _ => ⟨some .rew2, false, singleOp t2 (none, -1)⟩
      | none => ⟨none, true, singleOp t2 (none, 1)⟩

theorem subAndAppendTM_spec (kP : ℕ) (w : List Bool) (pref : List Bool)
    (hlen_le : pref.length ≤ w.length)
    (tapes : Fin (kP + 6) → ℤ → Option Bool) (heads : Fin (kP + 6) → ℤ)
    (ht0 : tapes (baT0 kP) = raListTape pref.length.bits) (hh0 : heads (baT0 kP) = 0)
    (ht1 : tapes (baT1 kP) = raListTape w.length.bits) (hh1 : heads (baT1 kP) = 0)
    (ht2 : tapes (baT2 kP) = raListTape pref) (hh2 : heads (baT2 kP) = (pref.length : ℤ))
    (ht4 : tapes (baT4 kP) = raListTape []) (hh4 : heads (baT4 kP) = 0) :
    let T₃ := 5 * ell w.length + pref.length + 10
    let res := (subAndAppendTM kP).runFrom w ⟨some (.subLoop false), false, tapes, heads⟩ T₃
    res.state = none ∧ res.accepted = true ∧
    res.tapes (baT2 kP) = raListTape (pref ++ (w.length - pref.length).bits) ∧
    res.heads (baT2 kP) = 0 ∧
    (∀ r : Fin (kP + 6), 5 ≤ r.val → res.tapes r = tapes r ∧ res.heads r = heads r) := by
  let t0 := baT0 kP; let t1 := baT1 kP; let t2 := baT2 kP; let t4 := baT4 kP
  have h01 : t0 ≠ t1 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h02 : t0 ≠ t2 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h04 : t0 ≠ t4 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h12 : t1 ≠ t2 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h14 : t1 ≠ t4 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  have h24 : t2 ≠ t4 := by intro h; have hv := congrArg Fin.val h; simp +zetaDelta at hv
  set N := w.length
  set off := pref.length
  have hoff_len_le : off.bits.length ≤ N.bits.length := by
    rw [bits_length_eq_ell, bits_length_eq_ell]; exact ell_mono hlen_le
  set L := N.bits.length
  have hL : L = ell N := bits_length_eq_ell N
  -- Helper: `subZip.run` step-by-step on prefixes of `N.bits` and `off.bits`.
  have hsub_run : ∀ (u v : List Bool) (borrow : Bool) (pos : ℕ) (acc : List Bool),
      pos + max u.length v.length = L →
      ∀ (tp : Fin (kP + 6) → ℤ → Option Bool) (hd : Fin (kP + 6) → ℤ),
      (∀ z : ℕ, tp t1 ((pos + z : ℕ) : ℤ) = u[z]?) →
      (∀ z : ℕ, tp t0 ((pos + z : ℕ) : ℤ) = v[z]?) →
      tp t4 = raListTape acc → acc.length = pos →
      hd t0 = (pos : ℤ) → hd t1 = (pos : ℤ) → hd t4 = (pos : ℤ) →
      ∃ tp' hd',
        (subAndAppendTM kP).runFrom w ⟨some (.subLoop borrow), false, tp, hd⟩
          (max u.length v.length + 1) = ⟨some .stripTrail, false, tp', hd'⟩ ∧
        tp' t4 = raListTape (acc ++ subZip.run borrow u v) ∧
        hd' t4 = ((acc ++ subZip.run borrow u v).length : ℤ) - 1 ∧
        (∀ r : Fin (kP + 6), r ≠ t0 → r ≠ t1 → r ≠ t4 → tp' r = tp r ∧ hd' r = hd r) := by
    intro u v borrow pos acc hlen tp hd ht1' ht0' ht4' hacc hhd0 hhd1 hhd4
    generalize hm : max u.length v.length = m
    induction m generalizing u v borrow pos acc tp hd with
    | zero =>
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      have hws1 : tp t1 (hd t1) = none := by simpa [hhd1] using ht1' 0
      have hws0 : tp t0 (hd t0) = none := by simpa [hhd0] using ht0' 0
      have hst : (subAndAppendTM kP).step w ⟨some (.subLoop borrow), false, tp, hd⟩ =
          ⟨some .stripTrail, false, tp, Function.update hd t4 ((acc.length : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .stripTrail, false, singleOp t4 (none, -1)⟩)
          (by dsimp only [t0, t1, t4] at hws1 hws0 ⊢; simp [subAndAppendTM, hws1, hws0])
          rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = t4 <;> simp [singleOp_eq_update, hi, hhd4, hacc]; omega)
      refine ⟨tp, Function.update hd t4 ((acc.length : ℤ) - 1), ?_, by simp [ht4', subZip_final],
        by simp [subZip_final], fun r _ _ hr4 => by simp [hr4]⟩
      simpa [raRunFrom_one] using hst
    | succ m ih =>
      have hne : u ≠ [] ∨ v ≠ [] := by
        by_contra h
        push Not at h
        rw [h.1, h.2] at hm; simp at hm
      have hws1 : tp t1 (hd t1) = u[0]? := by simpa [hhd1] using ht1' 0
      have hws0 : tp t0 (hd t0) = v[0]? := by simpa [hhd0] using ht0' 0
      let a := u[0]?.getD false
      let b := v[0]?.getD false
      let nb := (!a && (b || borrow)) || (b && borrow)
      let db := a ^^ (b ^^ borrow)
      have htr : (subAndAppendTM kP).tr (.subLoop borrow) (w[indexAddr (tp 0)]?)
          (fun r => tp r (hd r)) =
          ⟨some (.subLoop nb), false,
            threeOps t0 (none, 1) t1 (none, 1) t4 (some (some db), 1)⟩ := by
        dsimp only [t0, t1, t4] at hws1 hws0 ⊢
        cases u with
        | nil =>
          cases v with
          | nil => rcases hne with h | h <;> exact absurd rfl h
          | cons y ys => simp [subAndAppendTM, hws1, hws0, a, b, nb, db]
        | cons x xs =>
          cases v with
          | nil => simp [subAndAppendTM, hws1, hws0, a, b, nb, db]
          | cons y ys => simp [subAndAppendTM, hws1, hws0, a, b, nb, db]
      have hst : (subAndAppendTM kP).step w ⟨some (.subLoop borrow), false, tp, hd⟩ =
          ⟨some (.subLoop nb), false,
            Function.update tp t4 (raListTape (acc ++ [db])),
            Function.update (Function.update (Function.update hd t0 ((pos + 1 : ℕ) : ℤ))
              t1 ((pos + 1 : ℕ) : ℤ)) t4 ((pos + 1 : ℕ) : ℤ)⟩ := by
        exact raStep_eq htr rfl rfl
          (fun i => by
            by_cases h4 : i = t4
            · subst h4; simp only [threeOps_eq_update, Function.update_self, ht4', hhd4, ← hacc]
              exact raListTape_append acc db
            · by_cases h1 : i = t1
              · subst h1; simp [threeOps_eq_update, twoOps_eq_update, singleOp_eq_update, h14]
              · by_cases h0 : i = t0
                · subst h0; simp [threeOps_eq_update, twoOps_eq_update, singleOp_eq_update, h01,
                  h04]
                · simp [threeOps_eq_update, twoOps_eq_update, singleOp_eq_update, h0, h1, h4])
          (fun i => by
            by_cases h4 : i = t4
            · subst h4; simp [threeOps_eq_update, hhd4]
            · by_cases h1 : i = t1
              · subst h1; simp [threeOps_eq_update, twoOps_eq_update, h14, hhd1]
              · by_cases h0 : i = t0
                · subst h0; simp [threeOps_eq_update, twoOps_eq_update, singleOp_eq_update, h01,
                  h04, hhd0]
                · simp [threeOps_eq_update, twoOps_eq_update, singleOp_eq_update, h0, h1, h4])
      have hzip_step : subZip.run borrow u v = db :: subZip.run nb u.tail v.tail := by
        cases u with
        | nil =>
          cases v with
          | nil => rcases hne with h | h <;> exact absurd rfl h
          | cons y ys =>
            rw [ZipTransducer.run_nil_cons]
            rfl
        | cons x xs =>
          cases v with
          | nil =>
            rw [ZipTransducer.run_cons_nil]
            rfl
          | cons y ys =>
            rw [ZipTransducer.run_cons_cons]
            rfl
      have hmax_tail : max u.tail.length v.tail.length = m := by
        cases u <;> cases v <;> simp at hm ⊢ <;> omega
      obtain ⟨tp', hd', hrun', ht4_fin, hhd4_fin, hpres⟩ := ih u.tail v.tail nb (pos + 1)
        (acc ++ [db]) (by omega)
        (Function.update tp t4 (raListTape (acc ++ [db])))
        (Function.update (Function.update (Function.update hd t0 ((pos + 1 : ℕ) : ℤ))
          t1 ((pos + 1 : ℕ) : ℤ)) t4 ((pos + 1 : ℕ) : ℤ))
        (fun z => by
          rw [Function.update_of_ne h14]
          have := ht1' (z + 1)
          rw [show pos + 1 + z = pos + (z + 1) by omega, this]
          cases u <;> simp)
        (fun z => by
          rw [Function.update_of_ne h04]
          have := ht0' (z + 1)
          rw [show pos + 1 + z = pos + (z + 1) by omega, this]
          cases v <;> simp)
        (Function.update_self _ _ _) (by simp [hacc])
        (by simp [h01, h04]) (by simp [h14]) (by simp) hmax_tail
      refine ⟨tp', hd', ?_, ?_, ?_, fun r hr0 hr1 hr4 => ?_⟩
      · rw [show m + 1 + 1 = 1 + (m + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one,
          hst]
        exact hrun'
      · rwa [hzip_step, ← List.singleton_append, ← List.append_assoc]
      · rwa [hzip_step, ← List.singleton_append, ← List.append_assoc]
      · obtain ⟨h1, h2⟩ := hpres r hr0 hr1 hr4
        exact ⟨by simpa [hr4] using h1, by simpa [hr0, hr1, hr4] using h2⟩
  obtain ⟨tp1, hd1, hsub_done, ht4_raw, hhd4_raw, hpres1⟩ := hsub_run N.bits off.bits false 0 []
    (by simp [L]; omega) tapes heads
    (fun z => by
      simp only [zero_add, t1, ht1]
      by_cases hz : z < N.bits.length
      · rw [raListTape_of_lt _ hz, List.getElem?_eq_getElem hz]
      · rw [raListTape_of_ge _ (by omega), List.getElem?_eq_none (by omega)])
    (fun z => by
      simp only [zero_add, t0, ht0]
      by_cases hz : z < off.bits.length
      · rw [raListTape_of_lt _ hz, List.getElem?_eq_getElem hz]
      · rw [raListTape_of_ge _ (by omega), List.getElem?_eq_none (by omega)])
    ht4 rfl hh0 hh1 hh4
  set raw := subZip.run false N.bits off.bits
  have hraw_eq : stripTrailingZeros raw = (N - off).bits :=
    stripTrailingZeros_subZip N off false (by simpa using hlen_le)
  have hraw_len_le : raw.length ≤ L := by
    have hlen_sub : ∀ (b : Bool) (u v : List Bool), (subZip.run b u v).length =
      max u.length v.length := by
      intro b u
      induction u generalizing b with
      | nil =>
        intro v
        induction v generalizing b with
        | nil => simp [subZip_final]
        | cons y ys ihv =>
          rw [ZipTransducer.run_nil_cons]
          change (_ :: subZip.run _ [] ys).length = _
          rw [List.length_cons, ihv]
          simp
      | cons x xs ihu =>
        intro v
        cases v with
        | nil =>
          rw [ZipTransducer.run_cons_nil]
          change (_ :: subZip.run _ xs []).length = _
          rw [List.length_cons, ihu]
          simp
        | cons y ys =>
          rw [ZipTransducer.run_cons_cons]
          change (_ :: subZip.run _ xs ys).length = _
          rw [List.length_cons, ihu]
          simp
    rw [hlen_sub]; simp [L]; omega
  simp only [List.nil_append, show max N.bits.length off.bits.length =
    L by omega] at hsub_done ht4_raw hhd4_raw
  -- Helper: `rew2` rewinds Tape `2` from `l2.length - 1` to `0` and halts accepting.
  have hrew2 : ∀ (l2 : List Bool) (tp : Fin (kP + 6) → ℤ → Option Bool) (hd : Fin (kP + 6) → ℤ),
      tp t2 = raListTape l2 → ∀ pos ≤ l2.length,
      (subAndAppendTM kP).runFrom w
        ⟨some .rew2, false, tp, Function.update hd t2 ((pos : ℤ) - 1)⟩ (pos + 1) =
        ⟨none, true, tp, Function.update hd t2 0⟩ := by
    intro l2 tp hd ht2' pos hpos
    induction pos with
    | zero =>
      have hws : tp t2 (-1) = none := by rw [ht2']; exact raListTape_neg l2 (by omega)
      have hst : (subAndAppendTM kP).step w
          ⟨some .rew2, false, tp, Function.update hd t2 (-1)⟩ =
          ⟨none, true, tp, Function.update hd t2 0⟩ := by
        exact raStep_eq (act := ⟨none, true, singleOp t2 (none, 1)⟩)
          (by dsimp only [t2] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = t2 <;> simp [singleOp_eq_update, hi])
      simpa [raRunFrom_one] using hst
    | succ pos ih =>
      have hlt : pos < l2.length := by omega
      have hpeq : ((pos + 1 : ℕ) : ℤ) - 1 = (pos : ℤ) := by omega
      have hws : tp t2 (pos : ℤ) = some l2[pos] := by
        rw [ht2']; exact raListTape_of_lt l2 hlt
      have hst : (subAndAppendTM kP).step w
          ⟨some .rew2, false, tp, Function.update hd t2 (((pos + 1 : ℕ) : ℤ) - 1)⟩ =
          ⟨some .rew2, false, tp, Function.update hd t2 ((pos : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .rew2, false, singleOp t2 (none, -1)⟩)
          (by dsimp only [t2] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = t2 <;> simp [singleOp_eq_update, hi]; omega)
      rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
      exact ih (by omega)
  -- Helper: `append4` appends `l4` from Tape `4` onto `pref` on Tape `2`, then calls `rew2`.
  have happend4 : ∀ (l4 : List Bool) (tp : Fin (kP + 6) → ℤ → Option Bool) (hd : Fin (kP + 6) → ℤ),
      tp t4 = raListTape l4 → tp t2 = raListTape pref → hd t2 = (pref.length : ℤ) → hd t4 = 0 →
      ∃ T_app ≤ l4.length + 1 + (pref.length + l4.length + 1),
        let res := (subAndAppendTM kP).runFrom w ⟨some .append4, false, tp, hd⟩ T_app
        res.state = none ∧ res.accepted = true ∧
        res.tapes t2 = raListTape (pref ++ l4) ∧ res.heads t2 = 0 ∧
        (∀ r : Fin (kP + 6), r ≠ t2 → r ≠ t4 → res.tapes r = tp r ∧ res.heads r = hd r) := by
    intro l4 tp hd ht4' ht2' hhd2' hhd4'
    have hcopy : ∀ j ≤ l4.length,
        (subAndAppendTM kP).runFrom w ⟨some .append4, false, tp, hd⟩ j =
          ⟨some .append4, false,
            Function.update tp t2 (raListTape (pref ++ l4.take j)),
            Function.update (Function.update hd t4 (j : ℤ)) t2 ((pref.length + j : ℕ) : ℤ)⟩ := by
      intro j hj
      induction j with
      | zero =>
        simp only [RandomAccessTM.runFrom_eq_iterate, Function.iterate_zero, id_eq, List.take_zero,
          List.append_nil, add_zero, Nat.cast_zero]
        refine RACfg.ext rfl rfl (by rw [← ht2', Function.update_eq_self]) ?_
        funext i
        by_cases h2 : i = t2
        · subst h2; simp [hhd2']
        · by_cases h4 : i = t4
          · subst h4; simp [hhd4', h24.symm]
          · simp [h2, h4]
      | succ j ih =>
        have hprev := ih (by omega)
        have hjlt : j < l4.length := by omega
        have hws4 : Function.update tp t2 (raListTape (pref ++ l4.take j)) t4
            (Function.update (Function.update hd t4 (j : ℤ)) t2
              ((pref.length + j : ℕ) : ℤ) t4) = some l4[j] := by
          simp only [Function.update_of_ne h24.symm, Function.update_self, ht4']
          exact raListTape_of_lt l4 hjlt
        have htake : pref ++ l4.take j ++ [l4[j]] = pref ++ l4.take (j + 1) := by
          rw [List.append_assoc, ← List.take_succ_eq_append_getElem hjlt]
        have hst : (subAndAppendTM kP).step w
            ⟨some .append4, false,
              Function.update tp t2 (raListTape (pref ++ l4.take j)),
              Function.update (Function.update hd t4 (j : ℤ)) t2
                ((pref.length + j : ℕ) : ℤ)⟩ =
            ⟨some .append4, false,
              Function.update tp t2 (raListTape (pref ++ l4.take (j + 1))),
              Function.update (Function.update hd t4 ((j + 1 : ℕ) : ℤ)) t2
                ((pref.length + (j + 1) : ℕ) : ℤ)⟩ := by
          exact raStep_eq
            (act := ⟨some .append4, false, twoOps t4 (none, 1) t2 (some (some l4[j]), 1)⟩)
            (by
              dsimp only [t2, t4] at hws4 ⊢
              rw [Nat.cast_add] at hws4
              simp [subAndAppendTM, hws4]) rfl rfl
            (fun i => by
              by_cases h2 : i = t2
              · subst h2
                simp only [twoOps_eq_update, Function.update_self]
                have hlen : (pref ++ l4.take j).length = pref.length + j := by simp; omega
                rw [← hlen, raListTape_append, htake]
              · by_cases h4 : i = t4
                · subst h4; simp [twoOps_eq_update, singleOp_eq_update, h24.symm]
                · simp [twoOps_eq_update, singleOp_eq_update, h2, h4])
            (fun i => by
              by_cases h2 : i = t2
              · subst h2; simp [twoOps_eq_update]; omega
              · by_cases h4 : i = t4
                · subst h4; simp [twoOps_eq_update, singleOp_eq_update, h24.symm]
                · simp [twoOps_eq_update, singleOp_eq_update, h2, h4])
        rw [RandomAccessTM.runFrom_eq_iterate, Function.iterate_succ_apply',
          ← RandomAccessTM.runFrom_eq_iterate,
          hprev, hst]
    have hcopy_done := hcopy l4.length le_rfl
    rw [List.take_length] at hcopy_done
    have hws4_end : Function.update tp t2 (raListTape (pref ++ l4)) t4
        (Function.update (Function.update hd t4 (l4.length : ℤ)) t2
          ((pref.length + l4.length : ℕ) : ℤ) t4) = none := by
      simp only [Function.update_of_ne h24.symm, Function.update_self, ht4']
      exact raListTape_of_ge l4 le_rfl
    have hst_end : (subAndAppendTM kP).step w
        ⟨some .append4, false,
          Function.update tp t2 (raListTape (pref ++ l4)),
          Function.update (Function.update hd t4 (l4.length : ℤ)) t2
            ((pref.length + l4.length : ℕ) : ℤ)⟩ =
        ⟨some .rew2, false,
          Function.update tp t2 (raListTape (pref ++ l4)),
          Function.update (Function.update hd t4 (l4.length : ℤ)) t2
            (((pref ++ l4).length : ℤ) - 1)⟩ := by
      exact raStep_eq (act := ⟨some .rew2, false, singleOp t2 (none, -1)⟩)
        (by
          dsimp only [t2, t4] at hws4_end ⊢
          rw [Nat.cast_add] at hws4_end
          simp [subAndAppendTM, hws4_end]) rfl rfl
        (fun _ => by simp)
        (fun i => by
          by_cases h2 : i = t2
          · subst h2; simp [singleOp_eq_update]; omega
          · by_cases h4 : i = t4
            · subst h4; simp [singleOp_eq_update, h24.symm]
            · simp [singleOp_eq_update, h2, h4])
    have hr2 := hrew2 (pref ++ l4) (Function.update tp t2 (raListTape (pref ++ l4)))
      (Function.update hd t4 (l4.length : ℤ)) (Function.update_self _ _ _)
        (pref ++ l4).length le_rfl
    refine ⟨l4.length + 1 + ((pref ++ l4).length + 1), by simp, ?_⟩
    dsimp only
    rw [raRunFrom_add_one_add, hcopy_done, hst_end, hr2]
    exact ⟨rfl, rfl, by simp, by simp, fun r hr2' hr4' => by simp [hr2', hr4']⟩
  -- Helper: `rew4` rewinds Tape `4` from `pos - 1` to `0`.
  have hrew4 : ∀ (l4 : List Bool) (tp : Fin (kP + 6) → ℤ → Option Bool) (hd : Fin (kP + 6) → ℤ),
      tp t4 = raListTape l4 → ∀ pos ≤ l4.length,
      (subAndAppendTM kP).runFrom w
        ⟨some .rew4, false, tp, Function.update hd t4 ((pos : ℤ) - 1)⟩ (pos + 1) =
        ⟨some .append4, false, tp, Function.update hd t4 0⟩ := by
    intro l4 tp hd ht4' pos hpos
    induction pos with
    | zero =>
      have hws : tp t4 (-1) = none := by rw [ht4']; exact raListTape_neg l4 (by omega)
      have hst : (subAndAppendTM kP).step w
          ⟨some .rew4, false, tp, Function.update hd t4 (-1)⟩ =
          ⟨some .append4, false, tp, Function.update hd t4 0⟩ := by
        exact raStep_eq (act := ⟨some .append4, false, singleOp t4 (none, 1)⟩)
          (by dsimp only [t4] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = t4 <;> simp [singleOp_eq_update, hi])
      simpa [raRunFrom_one] using hst
    | succ pos ih =>
      have hlt : pos < l4.length := by omega
      have hws : tp t4 (pos : ℤ) = some l4[pos] := by
        rw [ht4']; exact raListTape_of_lt l4 hlt
      have hst : (subAndAppendTM kP).step w
          ⟨some .rew4, false, tp, Function.update hd t4 (((pos + 1 : ℕ) : ℤ) - 1)⟩ =
          ⟨some .rew4, false, tp, Function.update hd t4 ((pos : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .rew4, false, singleOp t4 (none, -1)⟩)
          (by dsimp only [t4] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by by_cases hi : i = t4 <;> simp [singleOp_eq_update, hi]; omega)
      rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, RandomAccessTM.runFrom_add, raRunFrom_one, hst]
      exact ih (by omega)
  -- Phase 3b: `stripTrail` erases trailing `false`s of `raw` leaving `stripTrailingZeros raw`.
  have hstrip : ∀ (l : List Bool) (tp : Fin (kP + 6) → ℤ → Option Bool) (hd : Fin (kP + 6) → ℤ),
      tp t4 = raListTape l → hd t4 = (l.length : ℤ) - 1 →
      tp t2 = raListTape pref → hd t2 = (pref.length : ℤ) →
      ∃ T_st ≤ 3 * l.length + pref.length + 4,
        let res := (subAndAppendTM kP).runFrom w ⟨some .stripTrail, false, tp, hd⟩ T_st
        res.state = none ∧ res.accepted = true ∧
        res.tapes t2 = raListTape (pref ++ stripTrailingZeros l) ∧ res.heads t2 = 0 ∧
        (∀ r : Fin (kP + 6), r ≠ t2 → r ≠ t4 → res.tapes r = tp r ∧ res.heads r = hd r) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro tp hd ht4' hhd4' ht2' hhd2'
      have hws : tp t4 (hd t4) = none := by
        rw [ht4', hhd4']; simp only [List.length_nil, Nat.cast_zero, zero_sub]
        exact raListTape_neg [] (by omega)
      have hst : (subAndAppendTM kP).step w ⟨some .stripTrail, false, tp, hd⟩ =
          ⟨some .rew2, false, tp,
            Function.update (Function.update hd t4 0) t2 ((pref.length : ℤ) - 1)⟩ := by
        exact raStep_eq (act := ⟨some .rew2, false, twoOps t4 (none, 1) t2 (none, -1)⟩)
          (by dsimp only [t2, t4] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl (fun _ => by simp)
          (fun i => by
            by_cases h2 : i = t2
            · subst h2; simp [twoOps_eq_update, hhd2']; omega
            · by_cases h4 : i = t4
              · subst h4; simp [twoOps_eq_update, singleOp_eq_update, h24.symm, hhd4']
              · simp [twoOps_eq_update, singleOp_eq_update, h2, h4])
      have hr2 := hrew2 pref tp (Function.update hd t4 0) ht2' pref.length le_rfl
      refine ⟨1 + (pref.length + 1), by simp; omega, ?_⟩
      dsimp only
      rw [RandomAccessTM.runFrom_add, raRunFrom_one, hst, hr2]
      exact ⟨rfl, rfl, by simp [stripTrailingZeros_eq_rev_drop, ht2'], by simp,
        fun r hr2' hr4' => by simp [hr2', hr4']⟩
    | append_singleton xs b ih =>
      intro tp hd ht4' hhd4' ht2' hhd2'
      have hlen : (xs ++ [b]).length = xs.length + 1 := by simp
      have hpos_eq : ((xs ++ [b]).length : ℤ) - 1 = (xs.length : ℤ) := by omega
      have hws : tp t4 (hd t4) = some b := by
        rw [ht4', hhd4', hpos_eq]
        simpa using raListTape_of_lt (xs ++ [b]) (j := xs.length) (by simp)
      cases b with
      | false =>
        have hst : (subAndAppendTM kP).step w ⟨some .stripTrail, false, tp, hd⟩ =
            ⟨some .stripTrail, false,
              Function.update tp t4 (raListTape xs),
              Function.update hd t4 ((xs.length : ℤ) - 1)⟩ := by
          exact raStep_eq (act := ⟨some .stripTrail, false, singleOp t4 (some none, -1)⟩)
            (by dsimp only [t4] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl
            (fun i => by
              by_cases h4 : i = t4
              · subst h4; simp only [singleOp_eq_update, Function.update_self, ht4', hhd4', hpos_eq]
                exact raListTape_erase_last xs false
              · simp [singleOp_eq_update, h4])
            (fun i => by
              by_cases h4 : i = t4
              · subst h4; simp [singleOp_eq_update, hhd4']; omega
              · simp [singleOp_eq_update, h4])
        obtain ⟨T_xs, hTxs_le, h1, h2, h3, h4, h5⟩ := ih
          (Function.update tp t4 (raListTape xs)) (Function.update hd t4 ((xs.length : ℤ) - 1))
          (Function.update_self _ _ _) (Function.update_self _ _ _)
          (by simp [h24, ht2']) (by simp [h24, hhd2'])
        have hst_eq : stripTrailingZeros (xs ++ [false]) = stripTrailingZeros xs := by
          simp [stripTrailingZeros_eq_rev_drop]
        refine ⟨1 + T_xs, by simp; omega, ?_⟩
        dsimp only
        rw [RandomAccessTM.runFrom_add, raRunFrom_one, hst, hst_eq]
        exact ⟨h1, h2, h3, h4, fun r hr2 hr4 => by
          obtain ⟨a1, a2⟩ := h5 r hr2 hr4; exact ⟨by simpa [hr4] using a1, by simpa [hr4] using a2⟩⟩
      | true =>
        have hst : (subAndAppendTM kP).step w ⟨some .stripTrail, false, tp, hd⟩ =
            ⟨some .rew4, false, tp, Function.update hd t4 ((xs.length : ℤ) - 1)⟩ := by
          exact raStep_eq (act := ⟨some .rew4, false, singleOp t4 (none, -1)⟩)
            (by dsimp only [t4] at hws ⊢; simp [subAndAppendTM, hws]) rfl rfl (fun _ => by simp)
            (fun i => by
              by_cases h4 : i = t4
              · subst h4; simp [singleOp_eq_update, hhd4']; omega
              · simp [singleOp_eq_update, h4])
        have hr4 := hrew4 (xs ++ [true]) tp hd ht4' xs.length (by simp)
        obtain ⟨T_app, hTapp_le, ha1, ha2, ha3, ha4, ha5⟩ := happend4 (xs ++ [true]) tp
          (Function.update hd t4 0) ht4' ht2' (by simp [h24, hhd2']) (Function.update_self _ _ _)
        have hst_eq : stripTrailingZeros (xs ++ [true]) = xs ++ [true] := by
          simp [stripTrailingZeros_eq_rev_drop]
        refine ⟨1 + (xs.length + 1) + T_app, by simp at hTapp_le ⊢; omega, ?_⟩
        dsimp only
        rw [RandomAccessTM.runFrom_add (t₁ := 1 + (xs.length + 1)) (t₂ := T_app),
          RandomAccessTM.runFrom_add (t₁ := 1) (t₂ := xs.length + 1), raRunFrom_one, hst, hr4,
          hst_eq]
        exact ⟨ha1, ha2, ha3, ha4, fun r hr2 hr4' => by
          obtain ⟨a1, a2⟩ := ha5 r hr2 hr4'; exact ⟨a1, by simpa [hr4'] using a2⟩⟩
  obtain ⟨ht2_1, hhd2_1⟩ := hpres1 t2 h02.symm h12.symm h24
  obtain ⟨T_st, hTst_le, hs1, hs2, hs3, hs4, hs5⟩ := hstrip raw tp1 hd1 ht4_raw hhd4_raw
    (by rw [ht2_1, ht2]) (by rw [hhd2_1, hh2])
  have hLw : L = ell w.length := hL
  have hTtot_le : (L + 1) + T_st ≤ 5 * ell w.length + pref.length + 10 := by omega
  have hrun_act : (subAndAppendTM kP).runFrom w ⟨some (.subLoop false), false, tapes, heads⟩
      ((L + 1) + T_st) =
      (subAndAppendTM kP).runFrom w ⟨some .stripTrail, false, tp1, hd1⟩ T_st := by
    rw [RandomAccessTM.runFrom_add, hsub_done]
  have hhalt_act : ((subAndAppendTM kP).runFrom w ⟨some (.subLoop false), false, tapes, heads⟩
      ((L + 1) + T_st)).state = none := by rw [hrun_act]; exact hs1
  dsimp only
  rw [(subAndAppendTM kP).runFrom_mono_of_halted w _ hTtot_le hhalt_act, hrun_act, ← hraw_eq]
  refine ⟨hs1, hs2, hs3, hs4, fun r hr => ?_⟩
  have hr0 : r ≠ t0 := by intro h; subst h; simp [t0] at hr
  have hr1 : r ≠ t1 := by intro h; subst h; simp [t1] at hr
  have hr2 : r ≠ t2 := by intro h; subst h; simp [t2] at hr
  have hr4 : r ≠ t4 := by intro h; subst h; simp [t4] at hr
  obtain ⟨a1, a2⟩ := hs5 r hr2 hr4
  obtain ⟨b1, b2⟩ := hpres1 r hr0 hr1 hr4
  exact ⟨a1.trans b1, a2.trans b2⟩


end Papers.arxiv_2508_19392
