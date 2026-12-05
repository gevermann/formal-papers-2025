module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.BigNTMSimStep
public import Papers.arxiv_2504_04639.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm

/-!
# Turing-Machine Hardness Families for `TFNP` and `TFNP₁`

This module proves **Lemma `le:TFNP_hard_Turing`** (`tfnpHard_tmRunSearch`) and
**Lemma `le:TFNP1_hard_Turing`** (`tfnp1Hard_tmRunSearch1`) of Larrauri (`arXiv:2504.04639`,
Appendix A, `main.tex:3227-3259`):

- The family `{R_M}` over immortal binary-alphabet nondeterministic Turing machines `M` is
  `TFNP`-hard (`tfnpHard_tmRunSearch`).
- The family `{R_M^1}` over binary-alphabet nondeterministic Turing machines `M` with an infinite
  run on the empty input is `TFNP₁`-hard (`tfnp1Hard_tmRunSearch1`).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing Turing.MultiTapeTM Cslib.Complexity

section HardnessTuring

/-! ### Polynomial Domination and Raw Run Decoding Helpers -/

private theorem exists_pow_dom_poly (p : Polynomial ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, p.eval n + 1 < (n + 2) ^ d := by
  have hbound : ∀ n, p.eval n ≤ (p.sum fun _ a => a) * (n + 1) ^ p.natDegree := by
    intro n
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun k hk => by
      have hk_le : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
      have hpow : n ^ k ≤ (n + 1) ^ p.natDegree :=
        (Nat.pow_le_pow_left (Nat.le_succ n) k).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) hk_le)
      exact Nat.mul_le_mul_left _ hpow
  let C := (p.sum fun _ a => a) + 2
  refine ⟨C + p.natDegree + 1, by omega, fun n => ?_⟩
  have h2C : C < 2 ^ C := Nat.lt_two_pow_self
  have hbase : 2 ^ C ≤ (n + 2) ^ C := Nat.pow_le_pow_left (by omega) C
  have hdeg : (n + 1) ^ p.natDegree ≤ (n + 2) ^ p.natDegree := Nat.pow_le_pow_left (by omega) _
  have hpos : 1 ≤ (n + 2) ^ (C + p.natDegree) := Nat.one_le_pow _ _ (by omega)
  have h1 : p.eval n + 1 ≤ C * (n + 1) ^ p.natDegree := by
    have := hbound n
    have hpow1 : 1 ≤ (n + 1) ^ p.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hmul : (p.sum fun _ a => a) * (n + 1) ^ p.natDegree + 1 ≤
        ((p.sum fun _ a => a) + 2) * (n + 1) ^ p.natDegree := by
      rw [Nat.add_mul]; nlinarith
    exact (Nat.add_le_add_right this 1).trans hmul
  have h2 : C * (n + 1) ^ p.natDegree < (n + 2) ^ C * (n + 2) ^ p.natDegree :=
    Nat.mul_lt_mul_of_lt_of_le (lt_of_lt_of_le h2C hbase) hdeg (Nat.pow_pos (by omega))
  have h3 : (n + 2) ^ C * (n + 2) ^ p.natDegree = (n + 2) ^ (C + p.natDegree) :=
    (pow_add (n + 2) C p.natDegree).symm
  have h4 : (n + 2) ^ (C + p.natDegree) ≤ (n + 2) ^ (C + p.natDegree + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (h3 ▸ h2) h4)

private theorem computableInPolyTime_pow_add_const (a d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => (n + a) ^ d) encUnary encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ => (fun m => m ^ d) (n + a)) encUnary encUnary := by
    fun_prop
  exact h

private def lookupBinTrans (M : BinNTM) (tbl : List (List Bool × M.Trans))
    (u : List Bool) : M.Trans :=
  match tbl with
  | [] => (M.q0, none, M.q0, none, .R)
  | (k, v) :: rest => if u = k then v else lookupBinTrans M rest u

private theorem lookupBinTrans_mem (M : BinNTM) {tbl : List (List Bool × M.Trans)}
    (hnodup : ∀ p₁ ∈ tbl, ∀ p₂ ∈ tbl, p₁.1 = p₂.1 → p₁.2 = p₂.2)
    {k : List Bool} {v : M.Trans} (hkv : (k, v) ∈ tbl) :
    lookupBinTrans M tbl k = v := by
  induction tbl with
  | nil => cases hkv
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    simp only [lookupBinTrans]
    by_cases heq : k = k₀
    · subst heq
      simp only [↓reduceIte]
      exact hnodup (k, v₀) List.mem_cons_self (k, v) hkv rfl
    · simp only [heq, ↓reduceIte]
      rcases List.mem_cons.mp hkv with h | h
      · exact (heq (congrArg Prod.fst h)).elim
      · exact ih (fun p₁ h₁ p₂ h₂ =>
          hnodup p₁ (List.mem_cons_of_mem _ h₁) p₂ (List.mem_cons_of_mem _ h₂)) h

private theorem computableInPolyTime_lookupBinTrans (M : BinNTM)
    (tbl : List (List Bool × M.Trans)) :
    ComputableInPolyTime (lookupBinTrans M tbl) encBits M.encTrans := by
  induction tbl with
  | nil => exact ComputableInPolyTime.const _
  | cons hd tl ih =>
    rcases hd with ⟨k₀, v₀⟩
    have heq : ComputableInPolyTime (fun u : List Bool => decide (u = k₀)) encBits encBool := by
      fun_prop
    exact (ComputableInPolyTime.ite' heq (ComputableInPolyTime.const v₀) ih).of_enc_eq fun u =>
      congrArg M.encTrans <| by by_cases h : u = k₀ <;> simp [lookupBinTrans, h]

/-- Decode a raw bitstring back into `List M.Trans` via `frames` and a fixed lookup table. -/
private noncomputable def decodeBinTransList (M : BinNTM) (raw : List Bool) : List M.Trans :=
  let _ := Fintype.ofFinite M.Trans
  let tbl : List (List Bool × M.Trans) :=
    (List.finRange (Fintype.card M.Trans)).map fun i =>
      let tr := (Fintype.equivFin M.Trans).symm i
      (M.encTrans tr, tr)
  (frames raw).map (lookupBinTrans M tbl)

private theorem decodeBinTransList_encList (M : BinNTM) (deltas : List M.Trans) :
    decodeBinTransList M (encList M.encTrans deltas) = deltas := by
  dsimp only [decodeBinTransList]
  rw [frames_encList, List.map_map]
  conv_rhs => rw [← List.map_id deltas]
  refine List.map_congr_left fun tr _ => ?_
  dsimp only [Function.comp_apply, id_eq]
  let _ := Fintype.ofFinite M.Trans
  let tbl : List (List Bool × M.Trans) :=
    (List.finRange (Fintype.card M.Trans)).map fun i =>
      let t := (Fintype.equivFin M.Trans).symm i
      (M.encTrans t, t)
  refine lookupBinTrans_mem M (tbl := tbl) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [tbl, List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
    obtain ⟨i₁, rfl⟩ := hp₁
    obtain ⟨i₂, rfl⟩ := hp₂
    exact M.encTrans.injective heq
  · simp only [tbl, List.mem_map, List.mem_finRange, true_and]
    exact ⟨Fintype.equivFin M.Trans tr, by simp⟩

private theorem computableInPolyTime_decodeBinTransList (M : BinNTM) :
    ComputableInPolyTime (decodeBinTransList M) encBits (encList M.encTrans) := by
  unfold decodeBinTransList
  let _ := Fintype.ofFinite M.Trans
  let tbl : List (List Bool × M.Trans) :=
    (List.finRange (Fintype.card M.Trans)).map fun i =>
      let tr := (Fintype.equivFin M.Trans).symm i
      (M.encTrans tr, tr)
  exact ComputableInPolyTime.mapWithInput computableInPolyTime_frames
    ((computableInPolyTime_lookupBinTrans M tbl).comp (ComputableInPolyTime.snd encBits encBits))

private def chainPref {B : BigNTM} (seg : ℕ → List B.Trans) : ℕ → List B.Trans
  | 0 => []
  | k + 1 => chainPref seg k ++ seg k

/-- Build an infinite `BigNTM` run from an infinite chain of nonempty valid segments. -/
private theorem bigNTM_hasInfiniteRun_of_chain (B : BigNTM) (x : List Bool)
    (cfg : ℕ → BigCfg B) (seg : ℕ → List B.Trans)
    (h0 : cfg 0 = B.initCfg x)
    (hne : ∀ k, 0 < (seg k).length)
    (hval : ∀ k, B.ValidRunFrom (cfg k) (seg k))
    (hexec : ∀ k, B.execCfg (cfg k) (seg k) = cfg (k + 1)) :
    B.HasInfiniteRun x := by
  have hprefSpec : ∀ k,
      B.ValidRun x (chainPref seg k) ∧ B.execCfg (B.initCfg x) (chainPref seg k) = cfg k := by
    intro k; induction k with
    | zero => exact ⟨trivial, h0.symm⟩
    | succ k ih =>
      refine ⟨BigNTM.validRunFrom_append.mpr ⟨ih.1, ih.2.symm ▸ hval k⟩, ?_⟩
      rw [chainPref, bigExecCfg_append, ih.2, hexec k]
  have hprefLen : ∀ k, k ≤ (chainPref seg k).length := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hne k
      simp only [chainPref, List.length_append]; omega
  have hprefLe : ∀ u v, (chainPref seg u).length ≤ (chainPref seg (u + v)).length := fun u v => by
    induction v with
    | zero => exact le_rfl
    | succ v ih => rw [← Nat.add_assoc, chainPref, List.length_append]; omega
  have hprefMono : ∀ a d i (hi : i < (chainPref seg a).length),
      (chainPref seg a)[i]'hi =
        (chainPref seg (a + d))[i]'(lt_of_lt_of_le hi (hprefLe a d)) := by
    intro a d; induction d with
    | zero => intro i _; rfl
    | succ d ih =>
      intro i hi
      have hi' : i < (chainPref seg (a + d)).length := lt_of_lt_of_le hi (hprefLe a d)
      rw [ih i hi]
      exact (List.getElem_append_left hi').symm
  let δ : ℕ → B.Trans := fun i => (chainPref seg (i + 1))[i]'(by have := hprefLen (i + 1); omega)
  refine ⟨δ, fun n => ?_⟩
  have htake : (List.range n).map δ = (chainPref seg n).take n := by
    apply List.ext_getElem
    · have := hprefLen n; simp; omega
    · intro i hi1 _
      have hin : i < n := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, δ]
      have hEq : (i + 1) + (n - (i + 1)) = n := by omega
      have h := hprefMono (i + 1) (n - (i + 1)) i (by have := hprefLen (i + 1); omega)
      simpa [hEq] using h
  rw [htake]
  have hEq : chainPref seg n = (chainPref seg n).take n ++ (chainPref seg n).drop n :=
    (List.take_append_drop n (chainPref seg n)).symm
  have h1 := (hprefSpec n).1
  rw [hEq, BigNTM.validRun_append] at h1
  exact h1.1

/-! ### Phase-2 Forward Witness Choice and Backward Soundness -/

/-- Forward witness-guessing segment: for any `w` with `w.length < (x.length + 2) ^ d`, there is a
valid run from `.p2Choice` to `.simRead tm.q₀ ...` on `frame x ++ w`. -/
private theorem phase2_choose_witness {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x w : List Bool) (hw : w.length < (x.length + 2) ^ d) :
    let B := simBigNTM hd tm loopMode
    let odoW : Fin d → ℕ := fun j => odoDigit (x.length + 2) w.length j.val
    ∃ p : List B.Trans, B.ValidRunFrom ⟨p2Tape x [] (fun _ => 0), 0, .p2Choice⟩ p ∧
      B.execCfg ⟨p2Tape x [] (fun _ => 0), 0, .p2Choice⟩ p =
        ⟨simTape x w odoW (Cfg.init tm.q₀ (frame x ++ w)) ((frame x ++ w).length + 1), 0,
          .simRead tm.q₀ none (fun _ => none) .empty⟩ := by
  intro B odoW
  have hbuild : ∀ m ≤ w.length,
      let odoM : Fin d → ℕ := fun j => odoDigit (x.length + 2) m j.val
      ∃ p : List B.Trans, B.ValidRunFrom ⟨p2Tape x [] (fun _ => 0), 0, .p2Choice⟩ p ∧
        B.execCfg ⟨p2Tape x [] (fun _ => 0), 0, .p2Choice⟩ p =
          ⟨p2Tape x (w.take m) odoM, 0, .p2Choice⟩ := by
    intro m; induction m with
    | zero =>
      intro _
      have h0 : (fun j : Fin d => odoDigit (x.length + 2) 0 j.val) = fun _ => 0 := by
        funext j; exact odoDigit_zero _ _
      exact ⟨[], trivial, by rw [List.take_zero, h0]; rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨p0, hv0, he0⟩ := ih (by omega)
      let b := w[m]'(by omega)
      let odoM : Fin d → ℕ := fun j => odoDigit (x.length + 2) m j.val
      let odoM1 : Fin d → ℕ := fun j => odoDigit (x.length + 2) (m + 1) j.val
      let trChoice : B.Trans := (.p2Choice, p2Tape x (w.take m) odoM 0, .p2OdoFind ⟨0, hd⟩ b,
        p2Tape x (w.take m) odoM 0, .stay)
      have hch : B.ValidRunFrom ⟨p2Tape x (w.take m) odoM, 0, .p2Choice⟩ [trChoice] ∧
          B.execCfg ⟨p2Tape x (w.take m) odoM, 0, .p2Choice⟩ [trChoice] =
            ⟨p2Tape x (w.take m) odoM, 0, .p2OdoFind ⟨0, hd⟩ b⟩ := by
        refine ⟨⟨rfl, rfl, ?_, trivial⟩, bigCfg_eq fun_update_self_sym rfl rfl⟩
        cases b
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨pOdo, _, _, _, hvOdo, heOdo, _⟩ :=
        p2_odo_inc_full hd tm loopMode x (w.take m) m (by omega) b
      obtain ⟨pApp, _, _, _, hvApp, heApp, _⟩ :=
        p2_append_bit hd tm loopMode x (w.take m) odoM1 b
      have htake : w.take (m + 1) = w.take m ++ [b] := List.take_succ_eq_append_getElem (by omega)
      refine ⟨p0 ++ ([trChoice] ++ (pOdo ++ pApp)), ?_, ?_⟩
      · refine BigNTM.validRunFrom_append.mpr ⟨hv0, he0.symm ▸ ?_⟩
        refine BigNTM.validRunFrom_append.mpr ⟨hch.1, hch.2.symm ▸ ?_⟩
        exact BigNTM.validRunFrom_append.mpr ⟨hvOdo, heOdo.symm ▸ hvApp⟩
      · rw [bigExecCfg_append, he0, bigExecCfg_append, hch.2, bigExecCfg_append, heOdo, heApp,
          htake]
  obtain ⟨p1, hv1, he1⟩ := hbuild w.length le_rfl
  rw [List.take_length] at he1
  let trStop : B.Trans := (.p2Choice, p2Tape x w odoW 0, .p2FinishSeek, p2Tape x w odoW 0, .right)
  have hst : B.ValidRunFrom ⟨p2Tape x w odoW, 0, .p2Choice⟩ [trStop] ∧
      B.execCfg ⟨p2Tape x w odoW, 0, .p2Choice⟩ [trStop] = ⟨p2Tape x w odoW, 1, .p2FinishSeek⟩ :=
    ⟨⟨rfl, rfl, List.mem_cons_self .., trivial⟩, bigCfg_eq fun_update_self_sym rfl rfl⟩
  obtain ⟨pFin, _, _, _, hvFin, heFin, _⟩ := p2_finish_det hd tm loopMode x w odoW
  refine ⟨p1 ++ ([trStop] ++ pFin), ?_, ?_⟩
  · refine BigNTM.validRunFrom_append.mpr ⟨hv1, he1.symm ▸ ?_⟩
    exact BigNTM.validRunFrom_append.mpr ⟨hst.1, hst.2.symm ▸ hvFin⟩
  · rw [bigExecCfg_append, he1, bigExecCfg_append, hst.2, heFin]

private def p2StepBudget (d xLen : ℕ) : ℕ :=
  d * (2 * xLen + 5) + 2 * (2 * xLen + 1 + (xLen + 2) ^ d) + 7

private def p2TotalBudget (d xLen : ℕ) : ℕ :=
  ((xLen + 2) ^ d + 1) * p2StepBudget d xLen

/-- Backward soundness of Phase 2: every valid run from `.p2Choice` either has length bounded by
`(rem + 1) * p2StepBudget d x.length`, or finishes Phase 2 with a guessed witness `w0 ++ wTail` of
length `< (x.length + 2) ^ d`, emitting `wTail` in `extGuessBit` and `0` round-done markers. -/
private theorem phase2_any_run_spec {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (x : List Bool) :
    ∀ (rem : ℕ) (w0 : List Bool), w0.length + rem + 1 = (x.length + 2) ^ d →
    let odo0 : Fin d → ℕ := fun j => odoDigit (x.length + 2) w0.length j.val
    ∀ l : List (simBigNTM hd tm loopMode).Trans,
      (simBigNTM hd tm loopMode).ValidRunFrom ⟨p2Tape x w0 odo0, 0, .p2Choice⟩ l →
      l.length ≤ (rem + 1) * p2StepBudget d x.length ∨
      ∃ (p rest : List (simBigNTM hd tm loopMode).Trans) (wTail : List Bool) (odo : Fin d → ℕ),
        l = p ++ rest ∧ (w0 ++ wTail).length < (x.length + 2) ^ d ∧ (∀ j, odo j ≤ x.length + 1) ∧
        p.length ≤ (rem + 1) * p2StepBudget d x.length ∧
        p.filterMap (extGuessBit hd tm loopMode) = wTail ∧
        p.countP (isRoundDoneTrans hd tm loopMode) = 0 ∧
        (simBigNTM hd tm loopMode).ValidRunFrom
          ⟨simTape x (w0 ++ wTail) odo (Cfg.init tm.q₀ (frame x ++ (w0 ++ wTail)))
            ((frame x ++ (w0 ++ wTail)).length + 1), 0,
            .simRead tm.q₀ none (fun _ => none) .empty⟩ rest := by
  let mkTr (q : SimState k d State) (a : SimCell k d) (q' : SimState k d State) (a' : SimCell k d)
      (mv : OneMove) : (simBigNTM hd tm loopMode).Trans := (q, a, q', a', mv)
  intro rem
  induction rem with
  | zero =>
    intro w0 hw0 odo0 l hl
    cases l with
    | nil => exact .inl (Nat.zero_le _)
    | cons tr l1 =>
      rcases tr with ⟨q0, a0, q1, a1, mv1⟩
      obtain ⟨hq, ha, hmem, hl1⟩ := hl
      subst hq ha
      simp only [simBigNTM_trans, simTrans_p2Choice] at hmem
      have hodoBd : ∀ j : Fin d, odo0 j ≤ x.length + 1 := fun j => by
        dsimp only [odo0]
        have := odoDigit_lt (base := x.length + 2) (by omega) w0.length j.val; omega
      have hLle : (frame x ++ w0).length ≤ 2 * x.length + 1 + (x.length + 2) ^ d := by
        simp only [List.length_append, length_frame]; omega
      rcases List.mem_cons.mp hmem with h | hmem
      · cases h
        have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨p2Tape x w0 odo0, 0, .p2Choice⟩
            .p2FinishSeek (p2Tape x w0 odo0 0) .right = ⟨p2Tape x w0 odo0, 1, .p2FinishSeek⟩ :=
          bigCfg_eq fun_update_self_sym rfl rfl
        rw [hstep] at hl1
        obtain ⟨pFin, hpFinLen, hpFinG, hpFinR, _, _, hpFinForce⟩ :=
          p2_finish_det hd tm loopMode x w0 odo0
        rcases hpFinForce l1 hl1 with ⟨hlt, _⟩ | ⟨rest, rfl, hrest⟩
        · exact .inl (by simp [p2StepBudget]; omega)
        · refine .inr ⟨mkTr .p2Choice (p2Tape x w0 odo0 0) .p2FinishSeek (p2Tape x w0 odo0 0)
            .right :: pFin, rest, [], odo0, rfl, by simp; omega, hodoBd,
            by simp [p2StepBudget]; omega, ?_, ?_, ?_⟩
          · rw [List.filterMap_cons, hpFinG]; rfl
          · rw [List.countP_cons, hpFinR]; rfl
          · rw [List.append_nil]; exact hrest
      · rcases List.mem_cons.mp hmem with h | hmem
        · cases h
          have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨p2Tape x w0 odo0, 0, .p2Choice⟩
              (.p2OdoFind ⟨0, hd⟩ false) (p2Tape x w0 odo0 0) .stay =
              ⟨p2Tape x w0 odo0, 0, .p2OdoFind ⟨0, hd⟩ false⟩ :=
            bigCfg_eq fun_update_self_sym rfl rfl
          rw [hstep] at hl1
          obtain ⟨pOv, hpOvLen, hpOvG, hpOvR, _, _, hpOvForce⟩ :=
            p2_odo_overflow hd tm loopMode x w0 w0.length (by omega) false
          rcases hpOvForce l1 hl1 with ⟨hlt, _⟩ | ⟨l2, rfl, hl2⟩
          · exact .inl (by simp [p2StepBudget]; omega)
          · obtain ⟨pFin, hpFinLen, hpFinG, hpFinR, _, _, hpFinForce⟩ :=
              p2_finish_det hd tm loopMode x w0 (fun _ => 0)
            rcases hpFinForce l2 hl2 with ⟨hlt2, _⟩ | ⟨rest, rfl, hrest⟩
            · exact .inl (by simp [p2StepBudget]; omega)
            · refine .inr ⟨mkTr .p2Choice (p2Tape x w0 odo0 0) (.p2OdoFind ⟨0, hd⟩ false)
                (p2Tape x w0 odo0 0) .stay :: (pOv ++ pFin), rest, [], fun _ => 0,
                by simp [mkTr, List.append_assoc], by simp; omega, fun _ => Nat.zero_le _,
                by simp [p2StepBudget]; omega, ?_, ?_, ?_⟩
              · rw [List.filterMap_cons, List.filterMap_append, hpOvG, hpFinG]; rfl
              · rw [List.countP_cons, List.countP_append, hpOvR, hpFinR]; rfl
              · rw [List.append_nil]; exact hrest
        · rcases List.mem_cons.mp hmem with h | hmem
          · cases h
            have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨p2Tape x w0 odo0, 0, .p2Choice⟩
                (.p2OdoFind ⟨0, hd⟩ true) (p2Tape x w0 odo0 0) .stay =
                ⟨p2Tape x w0 odo0, 0, .p2OdoFind ⟨0, hd⟩ true⟩ :=
              bigCfg_eq fun_update_self_sym rfl rfl
            rw [hstep] at hl1
            obtain ⟨pOv, hpOvLen, hpOvG, hpOvR, _, _, hpOvForce⟩ :=
              p2_odo_overflow hd tm loopMode x w0 w0.length (by omega) true
            rcases hpOvForce l1 hl1 with ⟨hlt, _⟩ | ⟨l2, rfl, hl2⟩
            · exact .inl (by simp [p2StepBudget]; omega)
            · obtain ⟨pFin, hpFinLen, hpFinG, hpFinR, _, _, hpFinForce⟩ :=
                p2_finish_det hd tm loopMode x w0 (fun _ => 0)
              rcases hpFinForce l2 hl2 with ⟨hlt2, _⟩ | ⟨rest, rfl, hrest⟩
              · exact .inl (by simp [p2StepBudget]; omega)
              · refine .inr ⟨mkTr .p2Choice (p2Tape x w0 odo0 0) (.p2OdoFind ⟨0, hd⟩ true)
                  (p2Tape x w0 odo0 0) .stay :: (pOv ++ pFin), rest, [], fun _ => 0,
                  by simp [mkTr, List.append_assoc], by simp; omega, fun _ => Nat.zero_le _,
                  by simp [p2StepBudget]; omega, ?_, ?_, ?_⟩
                · rw [List.filterMap_cons, List.filterMap_append, hpOvG, hpFinG]; rfl
                · rw [List.countP_cons, List.countP_append, hpOvR, hpFinR]; rfl
                · rw [List.append_nil]; exact hrest
          · cases hmem
  | succ rem ih =>
    intro w0 hw0 odo0 l hl
    cases l with
    | nil => exact .inl (Nat.zero_le _)
    | cons tr l1 =>
      rcases tr with ⟨q0, a0, q1, a1, mv1⟩
      obtain ⟨hq, ha, hmem, hl1⟩ := hl
      subst hq ha
      simp only [simBigNTM_trans, simTrans_p2Choice] at hmem
      have hodoBd : ∀ j : Fin d, odo0 j ≤ x.length + 1 := fun j => by
        dsimp only [odo0]
        have := odoDigit_lt (base := x.length + 2) (by omega) w0.length j.val; omega
      have hLle : (frame x ++ w0).length ≤ 2 * x.length + 1 + (x.length + 2) ^ d := by
        simp only [List.length_append, length_frame]; omega
      have hbranchBit : ∀ b : Bool,
          (simBigNTM hd tm loopMode).ValidRunFrom
            ⟨p2Tape x w0 odo0, 0, .p2OdoFind ⟨0, hd⟩ b⟩ l1 →
          (mkTr .p2Choice (p2Tape x w0 odo0 0) (.p2OdoFind ⟨0, hd⟩ b) (p2Tape x w0 odo0 0) .stay ::
            l1).length ≤ (rem + 2) * p2StepBudget d x.length ∨
          ∃ (p rest : List (simBigNTM hd tm loopMode).Trans) (wTail : List Bool) (odo : Fin d → ℕ),
            mkTr .p2Choice (p2Tape x w0 odo0 0) (.p2OdoFind ⟨0, hd⟩ b) (p2Tape x w0 odo0 0) .stay ::
              l1 = p ++ rest ∧ (w0 ++ wTail).length < (x.length + 2) ^ d ∧
            (∀ j, odo j ≤ x.length + 1) ∧ p.length ≤ (rem + 2) * p2StepBudget d x.length ∧
            p.filterMap (extGuessBit hd tm loopMode) = wTail ∧
            p.countP (isRoundDoneTrans hd tm loopMode) = 0 ∧
            (simBigNTM hd tm loopMode).ValidRunFrom
              ⟨simTape x (w0 ++ wTail) odo (Cfg.init tm.q₀ (frame x ++ (w0 ++ wTail)))
                ((frame x ++ (w0 ++ wTail)).length + 1), 0,
                .simRead tm.q₀ none (fun _ => none) .empty⟩ rest := by
        intro b hlb
        obtain ⟨pInc, hpIncLen, hpIncG, hpIncR, _, _, hpIncForce⟩ :=
          p2_odo_inc_full hd tm loopMode x w0 w0.length (by omega) b
        rcases hpIncForce l1 hlb with ⟨hlt, _⟩ | ⟨l2, rfl, hl2⟩
        · exact .inl (by
            have h1 : 1 + pInc.length ≤ p2StepBudget d x.length := by
              simp only [p2StepBudget]; omega
            have h2 : p2StepBudget d x.length ≤ (rem + 2) * p2StepBudget d x.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            simp only [List.length_cons]; omega)
        · let odo1 : Fin d → ℕ := fun j => odoDigit (x.length + 2) (w0.length + 1) j.val
          obtain ⟨pApp, hpAppLen, hpAppG, hpAppR, _, _, hpAppForce⟩ :=
            p2_append_bit hd tm loopMode x w0 odo1 b
          rcases hpAppForce l2 hl2 with ⟨hlt2, _⟩ | ⟨l3, rfl, hl3⟩
          · exact .inl (by
              have h1 : 1 + pInc.length + pApp.length ≤ p2StepBudget d x.length := by
                simp only [p2StepBudget]; omega
              have h2 : p2StepBudget d x.length ≤ (rem + 2) * p2StepBudget d x.length :=
                Nat.le_mul_of_pos_left _ (by omega)
              simp only [List.length_cons, List.length_append]; omega)
          · have hlen1 : (w0 ++ [b]).length = w0.length + 1 := by simp
            have hl3' : (simBigNTM hd tm loopMode).ValidRunFrom ⟨p2Tape x (w0 ++ [b])
                (fun j => odoDigit (x.length + 2) (w0 ++ [b]).length j.val), 0, .p2Choice⟩ l3 := by
              simpa [hlen1, odo1] using hl3
            rcases ih (w0 ++ [b]) (by simp; omega) l3 hl3' with hshort |
                ⟨pTail, rest, wTail', odo, rfl, hwLt, hodoW, hpTailLen, hpTailG, hpTailR, hrest⟩
            · exact .inl (by
                have hstep1 : 1 + pInc.length + pApp.length ≤ p2StepBudget d x.length := by
                  simp only [p2StepBudget]; omega
                simp only [List.length_cons, List.length_append]
                nlinarith)
            · have happ : w0 ++ [b] ++ wTail' = w0 ++ (b :: wTail') := by simp
              refine .inr ⟨mkTr .p2Choice (p2Tape x w0 odo0 0) (.p2OdoFind ⟨0, hd⟩ b)
                (p2Tape x w0 odo0 0) .stay :: (pInc ++ pApp ++ pTail), rest, b :: wTail', odo,
                by simp [List.append_assoc], by simpa [happ] using hwLt, hodoW, ?_, ?_, ?_, ?_⟩
              · have hstep1 : 1 + pInc.length + pApp.length ≤ p2StepBudget d x.length := by
                  simp only [p2StepBudget]; omega
                simp only [List.length_cons, List.length_append]
                nlinarith
              · rw [List.filterMap_cons, List.filterMap_append, List.filterMap_append,
                  hpIncG, hpAppG, hpTailG]; rfl
              · rw [List.countP_cons, List.countP_append, List.countP_append,
                  hpIncR, hpAppR, hpTailR]; rfl
              · rwa [happ] at hrest
      rcases List.mem_cons.mp hmem with h | hmem
      · cases h
        have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨p2Tape x w0 odo0, 0, .p2Choice⟩
            .p2FinishSeek (p2Tape x w0 odo0 0) .right = ⟨p2Tape x w0 odo0, 1, .p2FinishSeek⟩ :=
          bigCfg_eq fun_update_self_sym rfl rfl
        rw [hstep] at hl1
        obtain ⟨pFin, hpFinLen, hpFinG, hpFinR, _, _, hpFinForce⟩ :=
          p2_finish_det hd tm loopMode x w0 odo0
        rcases hpFinForce l1 hl1 with ⟨hlt, _⟩ | ⟨rest, rfl, hrest⟩
        · exact .inl (by
            have h1 : 1 + pFin.length ≤ p2StepBudget d x.length := by
              simp only [p2StepBudget]; omega
            have h2 : p2StepBudget d x.length ≤ (rem + 1 + 1) * p2StepBudget d x.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            simp only [List.length_cons]; omega)
        · refine .inr ⟨mkTr .p2Choice (p2Tape x w0 odo0 0) .p2FinishSeek (p2Tape x w0 odo0 0)
            .right :: pFin, rest, [], odo0, rfl, by simp; omega, hodoBd, ?_, ?_, ?_, ?_⟩
          · have h1 : 1 + pFin.length ≤ p2StepBudget d x.length := by
              simp only [p2StepBudget]; omega
            have h2 : p2StepBudget d x.length ≤ (rem + 1 + 1) * p2StepBudget d x.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            simp only [List.length_cons]; omega
          · rw [List.filterMap_cons, hpFinG]; rfl
          · rw [List.countP_cons, hpFinR]; rfl
          · rw [List.append_nil]; exact hrest
      · rcases List.mem_cons.mp hmem with h | hmem
        · cases h
          have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨p2Tape x w0 odo0, 0, .p2Choice⟩
              (.p2OdoFind ⟨0, hd⟩ false) (p2Tape x w0 odo0 0) .stay =
              ⟨p2Tape x w0 odo0, 0, .p2OdoFind ⟨0, hd⟩ false⟩ :=
            bigCfg_eq fun_update_self_sym rfl rfl
          rw [hstep] at hl1
          exact hbranchBit false hl1
        · rcases List.mem_cons.mp hmem with h | hmem
          · cases h
            have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨p2Tape x w0 odo0, 0, .p2Choice⟩
                (.p2OdoFind ⟨0, hd⟩ true) (p2Tape x w0 odo0 0) .stay =
                ⟨p2Tape x w0 odo0, 0, .p2OdoFind ⟨0, hd⟩ true⟩ :=
              bigCfg_eq fun_update_self_sym rfl rfl
            rw [hstep] at hl1
            exact hbranchBit true hl1
          · cases hmem

/-! ### Round Step Budgets and Extraction Lemmas -/

private def simBudget (c d e xLen : ℕ) : ℕ :=
  let Lmax := 2 * xLen + 1 + (xLen + 2) ^ d
  let Tmax := c * (Lmax + 1) ^ e
  Tmax * (4 * (Lmax + 1 + Tmax) + 8)

private def roundBudget (c d e xLen : ℕ) : ℕ :=
  let Lmax := 2 * xLen + 1 + (xLen + 2) ^ d
  let Tmax := c * (Lmax + 1) ^ e
  (4 * (xLen + 1) ^ 2 + 6 * xLen + 10) + p2TotalBudget d xLen + simBudget c d e xLen +
    (2 * (Lmax + 1 + Tmax) + 2 * xLen + 10)

private theorem computableInPolyTime_roundBudget (c d e : ℕ) :
    ComputableInPolyTime (roundBudget c d e) encUnary encUnary := by
  unfold roundBudget simBudget p2TotalBudget p2StepBudget
  fun_prop

private theorem loopForever_filterMap_none {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (tp : ℕ → SimCell k d) (pos : ℕ) (l : List (simBigNTM hd tm loopMode).Trans)
    (hl : (simBigNTM hd tm loopMode).ValidRunFrom ⟨tp, pos, .loopForever⟩ l) :
    l.filterMap (extGuessBit hd tm loopMode) = [] := by
  induction l with
  | nil => rfl
  | cons tr rest ih =>
    rcases tr with ⟨q0, a0, q1, a1, mv1⟩
    obtain ⟨hq, ha, hmem, hrest⟩ := hl
    subst hq ha
    simp only [simBigNTM_trans, simTrans_loopForever] at hmem
    rcases List.mem_cons.mp hmem with h | hmem
    · cases h
      have hstep : (simBigNTM hd tm loopMode).stepCfg ⟨tp, pos, .loopForever⟩ .loopForever
          (tp pos) .stay = ⟨tp, pos, .loopForever⟩ :=
        bigCfg_eq fun_update_self_sym rfl rfl
      rw [hstep] at hrest
      rw [List.filterMap_cons, ih hrest]; rfl
    · cases hmem

private theorem halt_validRunFrom_nil {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (loopMode : Bool)
    (tp : ℕ → SimCell k d) (pos : ℕ) (l : List (simBigNTM hd tm loopMode).Trans)
    (hl : (simBigNTM hd tm loopMode).ValidRunFrom ⟨tp, pos, .halt⟩ l) : l = [] := by
  cases l with
  | nil => rfl
  | cons tr _ =>
    rcases tr with ⟨q0, a0, q1, a1, mv1⟩
    obtain ⟨hq, _, hmem, _⟩ := hl
    subst hq
    cases hmem

/-- Extract the guessed witness bits of round `n` from a `TFNP₁` `BigNTM` run. -/
private def extractRoundWitness {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (n : ℕ)
    (big : List (simBigNTM hd tm true).Trans) : List Bool :=
  (big.zipIdx).flatMap fun p =>
    if (big.take p.2).countP (isRoundDoneTrans hd tm true) == n then
      (extGuessBit hd tm true p.1).toList
    else []

private theorem zipIdx_append_eq {α : Type*} (l₁ l₂ : List α) (k : ℕ) :
    (l₁ ++ l₂).zipIdx k = l₁.zipIdx k ++ l₂.zipIdx (k + l₁.length) := by
  induction l₁ generalizing k with
  | nil => simp
  | cons a t ih => simp [ih, Nat.add_assoc, Nat.add_comm 1]

private theorem flatMap_zipIdx_eq_filterMap {α β : Type*} (l : List α) (f : α → Option β)
    (k : ℕ) :
    (l.zipIdx k).flatMap (fun p => (f p.1).toList) = l.filterMap f := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.filterMap_cons, ih]
    cases f a <;> simp

private theorem extractRoundWitness_eq {k d : ℕ} (hd : 0 < d) {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (n : ℕ)
    (pre mid post : List (simBigNTM hd tm true).Trans) (trRD : (simBigNTM hd tm true).Trans)
    (hpreRD : pre.countP (isRoundDoneTrans hd tm true) = n)
    (hpreExt : ∀ i (hi : i < pre.length),
      (pre.take i).countP (isRoundDoneTrans hd tm true) = n →
      extGuessBit hd tm true (pre[i]'hi) = none)
    (hmidRD : mid.countP (isRoundDoneTrans hd tm true) = 0)
    (htrRD : isRoundDoneTrans hd tm true trRD = true)
    (htrExt : extGuessBit hd tm true trRD = none) :
    extractRoundWitness hd tm n (pre ++ mid ++ trRD :: post) =
      mid.filterMap (extGuessBit hd tm true) := by
  let big := pre ++ mid ++ trRD :: post
  have hzip : big.zipIdx 0 =
      pre.zipIdx 0 ++ mid.zipIdx pre.length ++ [(trRD, pre.length + mid.length)] ++
      post.zipIdx (pre.length + mid.length + 1) := by
    simp only [big, List.append_assoc, zipIdx_append_eq, List.zipIdx_cons, zero_add]
    simp [Nat.add_assoc]
  have hmem_zipIdx : ∀ {α : Type} (l : List α) (k : ℕ) (p : α × ℕ),
      p ∈ l.zipIdx k → k ≤ p.2 ∧ p.2 < k + l.length ∧
        ∃ h : p.2 - k < l.length, l[p.2 - k]'h = p.1 := by
    intro α l; induction l with
    | nil => intro _ _ hp; simp at hp
    | cons a t ih =>
      intro k p hp
      simp only [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · exact ⟨le_rfl, by simp, by simp, by simp⟩
      · obtain ⟨h1, h2, hlt, heq⟩ := ih (k + 1) p htail
        refine ⟨by omega, by simp; omega, by simp; omega, ?_⟩
        have hsub : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
        simpa [hsub] using heq
  dsimp only [extractRoundWitness]
  rw [hzip, List.flatMap_append, List.flatMap_append, List.flatMap_append]
  have h1 : (pre.zipIdx 0).flatMap (fun p =>
      if (big.take p.2).countP (isRoundDoneTrans hd tm true) == n then
        (extGuessBit hd tm true p.1).toList else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    obtain ⟨_, hlt, hlt', heq⟩ := hmem_zipIdx pre 0 p hp
    have htake : big.take p.2 = pre.take p.2 := by
      have hple : p.2 ≤ pre.length := by omega
      simp only [big, List.append_assoc]
      exact List.take_append_of_le_length hple
    rw [htake]
    by_cases hc : (pre.take p.2).countP (isRoundDoneTrans hd tm true) = n
    · have hnone := hpreExt p.2 (by omega) hc
      simp only [Nat.sub_zero] at heq
      rw [heq] at hnone
      simp [hc, hnone]
    · simp [hc]
  have h2 : (mid.zipIdx pre.length).flatMap (fun p =>
      if (big.take p.2).countP (isRoundDoneTrans hd tm true) == n then
        (extGuessBit hd tm true p.1).toList else []) =
      mid.filterMap (extGuessBit hd tm true) := by
    have hcongr : (mid.zipIdx pre.length).flatMap (fun p =>
        if (big.take p.2).countP (isRoundDoneTrans hd tm true) == n then
          (extGuessBit hd tm true p.1).toList else []) =
        (mid.zipIdx pre.length).flatMap (fun p => (extGuessBit hd tm true p.1).toList) := by
      refine List.flatMap_congr fun p hp => ?_
      obtain ⟨hle, hlt, _, _⟩ := hmem_zipIdx mid pre.length p hp
      have htake : big.take p.2 = pre ++ mid.take (p.2 - pre.length) := by
        simp only [big, List.append_assoc]
        rw [List.take_append, List.take_of_length_le hle,
          List.take_append_of_le_length (by omega)]
      have hmidTake0 : (mid.take (p.2 - pre.length)).countP (isRoundDoneTrans hd tm true) = 0 := by
        have hsplit : mid = mid.take (p.2 - pre.length) ++ mid.drop (p.2 - pre.length) :=
          (List.take_append_drop _ _).symm
        rw [hsplit, List.countP_append] at hmidRD; omega
      rw [htake, List.countP_append, hpreRD, hmidTake0, add_zero]; simp
    rw [hcongr, flatMap_zipIdx_eq_filterMap]
  have h3 : ([(trRD, pre.length + mid.length)]).flatMap (fun p =>
      if (big.take p.2).countP (isRoundDoneTrans hd tm true) == n then
        (extGuessBit hd tm true p.1).toList else []) = [] := by
    simp [htrExt]
  have h4 : (post.zipIdx (pre.length + mid.length + 1)).flatMap (fun p =>
      if (big.take p.2).countP (isRoundDoneTrans hd tm true) == n then
        (extGuessBit hd tm true p.1).toList else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    obtain ⟨hle, _, _, _⟩ := hmem_zipIdx post (pre.length + mid.length + 1) p hp
    have htake : big.take p.2 =
        (pre ++ mid ++ [trRD]) ++ post.take (p.2 - (pre.length + mid.length + 1)) := by
      have hbig : big = (pre ++ mid ++ [trRD]) ++ post := by simp [big, List.append_assoc]
      rw [hbig, List.take_append, List.take_of_length_le (by simp; omega)]
      simp [Nat.add_assoc]
    have hgt : (big.take p.2).countP (isRoundDoneTrans hd tm true) ≠ n := by
      rw [htake, List.countP_append, List.countP_append, List.countP_append, hpreRD, hmidRD,
        List.countP_singleton, htrRD]
      simp; omega
    simp [hgt]
  rw [h1, h2, h3, h4]; simp

private theorem computableInPolyTime_extractRoundWitness {k d : ℕ} (hd : 0 < d) {State : Type}
    [Fintype State] [DecidableEq State] (tm : MultiTapeTM k Bool State) :
    let B := simBigNTM hd tm true
    ComputableInPolyTime (fun p : ℕ × List B.Trans => extractRoundWitness hd tm p.1 p.2)
      (encPair encUnary (encList (encFinite B.Trans))) encBits := by
  intro B
  let encIn := encPair encUnary (encList (encFinite B.Trans))
  let encT := encFinite B.Trans
  have hzip : ComputableInPolyTime (fun p : ℕ × List B.Trans => p.2.zipIdx)
      encIn (encList (encPair encT encUnary)) :=
    (ComputableInPolyTime.zipIdx encT).comp (ComputableInPolyTime.snd encUnary (encList encT))
  have hflat : ComputableInPolyTime
      (fun p : ℕ × List B.Trans => extractRoundWitness hd tm p.1 p.2)
      encIn (encList encBool) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    let encCtx := encPair encIn (encPair encT encUnary)
    have hn : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) => q.1.1)
        encCtx encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encT)).comp
        (ComputableInPolyTime.fst encIn (encPair encT encUnary))
    have hbig : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) => q.1.2)
        encCtx (encList encT) :=
      (ComputableInPolyTime.snd encUnary (encList encT)).comp
        (ComputableInPolyTime.fst encIn (encPair encT encUnary))
    have htr : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) => q.2.1)
        encCtx encT :=
      (ComputableInPolyTime.fst encT encUnary).comp
        (ComputableInPolyTime.snd encIn (encPair encT encUnary))
    have hidx : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) => q.2.2)
        encCtx encUnary :=
      (ComputableInPolyTime.snd encT encUnary).comp
        (ComputableInPolyTime.snd encIn (encPair encT encUnary))
    have htake : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) =>
        q.1.2.take q.2.2) encCtx (encList encT) :=
      ComputableInPolyTime.listTakeWithInput hbig hidx
    have hcnt : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) =>
        (q.1.2.take q.2.2).countP (isRoundDoneTrans hd tm true)) encCtx encUnary :=
      ComputableInPolyTime.countPWithInput htake
        ((ComputableInPolyTime.of_finite (isRoundDoneTrans hd tm true)).comp
          (ComputableInPolyTime.snd encCtx encT))
    have hcond : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) =>
        (q.1.2.take q.2.2).countP (isRoundDoneTrans hd tm true) == q.1.1) encCtx encBool :=
      ComputableInPolyTime.unary_beq hcnt hn
    have hthen : ComputableInPolyTime (fun q : (ℕ × List B.Trans) × (B.Trans × ℕ) =>
        (extGuessBit hd tm true q.2.1).toList) encCtx (encList encBool) :=
      (ComputableInPolyTime.of_finite (fun tr : B.Trans => (extGuessBit hd tm true tr).toList)).comp
        htr
    exact hcond.ite hthen (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.listToBits.comp hflat

/-! ### Lemma `le:TFNP_hard_Turing` (`main.tex:3233-3247`) -/

/-- **Lemma `le:TFNP_hard_Turing`** (`main.tex:3233-3247`): the family `{R_M}` over immortal
binary-alphabet nondeterministic Turing machines `M` is `TFNP`-hard. -/
theorem tfnpHard_tmRunSearch :
    TFNPHardFamily
      (ι := {M : BinNTM // M.Immortal})
      (fun _ => List Bool × ℕ)
      (fun _ => encPair encBits encUnary)
      (fun M => tmRunSearch M.val) := by
  intro R hR
  obtain ⟨⟨⟨p, hp⟩, V, hVcomp, hVspec⟩, htot⟩ := hR
  obtain ⟨d, hd, hdom⟩ := exists_pow_dom_poly p
  obtain ⟨c, e, k, State, hfinState, tm, htm⟩ := Internal.NormalForm.polyTime hVcomp
  let _ : Fintype State := Fintype.ofFinite State
  let _ : DecidableEq State := Classical.decEq State
  let B : BigNTM := simBigNTM hd tm false
  let M : BinNTM := B.toBinNTM
  have hBImm : B.Immortal := by
    intro x
    obtain ⟨w, hRw⟩ := htot x
    have hwLen : w.length < (x.length + 2) ^ d :=
      lt_of_le_of_lt (hp x w hRw) (lt_trans (Nat.lt_succ_self _) (hdom x.length))
    have hVtrue : V (x, w) = true := (hVspec x w).mp hRw
    obtain ⟨p1, _, _, _, hv1, he1, _⟩ := phase1_det hd tm false x
    obtain ⟨p2, hv2, he2⟩ := phase2_choose_witness hd tm false x w hwLen
    let odoW : Fin d → ℕ := fun j => odoDigit (x.length + 2) w.length j.val
    let T := c * ((frame x ++ w).length + 1) ^ e
    have hcompW : tm.ComputesTidilyInTimeAndSpace (frame x ++ w) (encBool true) T T := by
      simpa [T, hVtrue] using htm (x, w)
    obtain ⟨τ, _, cfgEnd, _, p3, _, _, _, hv3, he3, _⟩ :=
      sim_full_run hd tm false x w odoW true T T hcompW
    let tpEnd := simTape x w odoW cfgEnd ((frame x ++ w).length + 1 + τ)
    let trLoop : B.Trans := (.loopForever, tpEnd 0, .loopForever, tpEnd 0, .stay)
    let pInit := p1 ++ p2 ++ p3
    have hvInit : B.ValidRun x pInit := by
      refine BigNTM.validRunFrom_append.mpr ⟨BigNTM.validRunFrom_append.mpr ⟨hv1, ?_⟩, ?_⟩
      · rwa [he1]
      · rw [bigExecCfg_append, he1, he2]; exact hv3
    have heInit : B.execCfg (B.initCfg x) pInit = ⟨tpEnd, 0, .loopForever⟩ := by
      rw [bigExecCfg_append, bigExecCfg_append, he1, he2, he3]; rfl
    have hloopVal : ∀ m, B.ValidRunFrom ⟨tpEnd, 0, .loopForever⟩ (List.replicate m trLoop) := by
      intro m; induction m with
      | zero => trivial
      | succ m ih =>
        refine ⟨rfl, rfl, List.mem_cons_self .., ?_⟩
        have hstep : B.stepCfg ⟨tpEnd, 0, .loopForever⟩ .loopForever (tpEnd 0) .stay =
            ⟨tpEnd, 0, .loopForever⟩ := bigCfg_eq fun_update_self_sym rfl rfl
        rwa [hstep]
    refine bigNTM_hasInfiniteRun_of_chain B x
      (fun j => if j = 0 then B.initCfg x else ⟨tpEnd, 0, .loopForever⟩)
      (fun j => if j = 0 then pInit ++ [trLoop] else [trLoop])
      rfl (fun j => by split_ifs <;> simp) ?_ ?_
    · intro j; split_ifs with hj
      · exact BigNTM.validRunFrom_append.mpr ⟨hvInit, heInit.symm ▸ hloopVal 1⟩
      · exact hloopVal 1
    · intro j
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hj
      · rw [bigExecCfg_append, heInit]
        exact bigCfg_eq fun_update_self_sym rfl rfl
      · exact bigCfg_eq fun_update_self_sym rfl rfl
  have hMImm : M.Immortal := B.toBinNTM_immortal hBImm
  refine ⟨⟨M, hMImm⟩, polyPromiseSearchRed_total_iff.mpr ?_⟩
  let N (xLen : ℕ) : ℕ :=
    (2 * B.blockWidth + 6) * (xLen + 1) ^ 2 +
      (5 * B.blockWidth + 4) * (roundBudget c d e xLen + 2) + 1
  let f (x : List Bool) : List Bool × ℕ := (x, N x.length)
  let g (p : List Bool × List Bool) : List Bool :=
    (B.extractBigRun (decodeBinTransList M p.2)).filterMap (extGuessBit hd tm false)
  refine ⟨f, g, ?_, ?_, fun _ => trivial, ?_⟩
  · have hN : ComputableInPolyTime N encUnary encUnary := by
      dsimp only [N]
      have hrb := computableInPolyTime_roundBudget c d e
      fun_prop
    exact ComputableInPolyTime.id'.prod (hN.comp ComputableInPolyTime.length_bits)
  · have hdec : ComputableInPolyTime (fun p : List Bool × List Bool => decodeBinTransList M p.2)
        (encPair encBits encBits) (encList M.encTrans) :=
      (computableInPolyTime_decodeBinTransList M).comp (ComputableInPolyTime.snd encBits encBits)
    have hbig : ComputableInPolyTime
        (fun p : List Bool × List Bool => B.extractBigRun (decodeBinTransList M p.2))
        (encPair encBits encBits) (encList (encFinite B.Trans)) :=
      B.computableInPolyTime_extractBigRun.comp hdec
    have hflat : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          (B.extractBigRun (decodeBinTransList M p.2)).flatMap fun tr =>
            (extGuessBit hd tm false tr).toList)
        (encPair encBits encBits) (encList encBool) :=
      ComputableInPolyTime.flatMapWithInput hbig
        ((ComputableInPolyTime.of_finite (fun tr : B.Trans =>
          (extGuessBit hd tm false tr).toList)).comp
          (ComputableInPolyTime.snd (encPair encBits encBits) (encFinite B.Trans)))
    have hEq : (fun p : List Bool × List Bool =>
        (B.extractBigRun (decodeBinTransList M p.2)).flatMap fun tr =>
          (extGuessBit hd tm false tr).toList) = g := by
      funext p; dsimp only [g]
      induction B.extractBigRun (decodeBinTransList M p.2) with
      | nil => rfl
      | cons tr rest ih =>
        simp only [List.flatMap_cons, List.filterMap_cons]
        cases extGuessBit hd tm false tr <;> simp [ih]
    rw [← hEq]
    exact ComputableInPolyTime.listToBits.comp hflat
  · rintro x raw ⟨deltas, hlen, hval, hraw⟩
    subst hraw
    have hdec : decodeBinTransList M (encList M.encTrans deltas) = deltas :=
      decodeBinTransList_encList M deltas
    dsimp only [g]; rw [hdec]
    obtain ⟨hbigVal, hbinBd⟩ := B.toBinNTM_extractBigRun_spec x deltas hval
    have hbigLong : roundBudget c d e x.length + 1 < (B.extractBigRun deltas).length := by
      rw [hlen] at hbinBd; dsimp only [f, N] at hbinBd; nlinarith
    let l := B.extractBigRun deltas
    change roundBudget c d e x.length + 1 < l.length at hbigLong
    obtain ⟨p1, hp1Len, hp1G, _, _, _, hp1Force⟩ := phase1_det hd tm false x
    rcases hp1Force l hbigVal with ⟨hlt1, _⟩ | ⟨l1, hlEq1, hl1Val⟩
    · dsimp only [roundBudget] at hbigLong; omega
    · have h0eq : (fun j : Fin d => odoDigit (x.length + 2) ([] : List Bool).length j.val) =
          fun _ => 0 := by funext j; exact odoDigit_zero _ _
      have hpowPos : 1 ≤ (x.length + 2) ^ d := Nat.one_le_pow d _ (by omega)
      have hl1Val' : (simBigNTM hd tm false).ValidRunFrom
          ⟨p2Tape x [] (fun j => odoDigit (x.length + 2) 0 j.val), 0, .p2Choice⟩ l1 := by
        rw [show (fun j : Fin d => odoDigit (x.length + 2) 0 j.val) = fun _ => 0 from h0eq]
        exact hl1Val
      rcases phase2_any_run_spec hd tm false x ((x.length + 2) ^ d - 1) [] (by simp; omega) l1
          hl1Val' with hshort2 | ⟨p2, l2, w, odo, rfl, hwLt, _, hp2Len, hp2G, _, hl2Val⟩
      · have hle2 : ((x.length + 2) ^ d - 1 + 1) * p2StepBudget d x.length ≤
            p2TotalBudget d x.length := Nat.mul_le_mul_right _ (by omega)
        have hlenL : l.length = p1.length + l1.length := by rw [hlEq1, List.length_append]
        dsimp only [roundBudget] at hbigLong; omega
      · simp only [List.nil_append] at hwLt hl2Val
        let L := (frame x ++ w).length
        let T := c * (L + 1) ^ e
        obtain ⟨τ, hτle, cfgEnd, _, p3, hp3Len, hp3G, _, _, _, hp3Force⟩ :=
          sim_full_run hd tm false x w odo (V (x, w)) T T (htm (x, w))
        have hLle : L ≤ 2 * x.length + 1 + (x.length + 2) ^ d := by
          simp only [L, List.length_append, length_frame]; omega
        have hTle : T ≤ c * (2 * x.length + 1 + (x.length + 2) ^ d + 1) ^ e :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)
        have hp3Bd : p3.length ≤ simBudget c d e x.length := by
          refine hp3Len.trans ?_
          dsimp only [simBudget]
          exact Nat.mul_le_mul hTle (by omega)
        have hp2Bd : p2.length ≤ p2TotalBudget d x.length :=
          hp2Len.trans (Nat.mul_le_mul_right _ (by omega))
        rcases hp3Force l2 hl2Val with ⟨hlt3, _⟩ | ⟨l3, rfl, hl3Val⟩
        · have hlenL : l.length = p1.length + (p2.length + l2.length) := by
            rw [hlEq1, List.length_append, List.length_append]
          dsimp only [roundBudget] at hbigLong; omega
        · cases hV : V (x, w) with
          | false =>
            simp only [hV, Bool.false_eq_true, ↓reduceIte] at hl3Val
            have hl3Nil := halt_validRunFrom_nil hd tm false _ 0 l3 hl3Val
            subst hl3Nil
            have hlenL : l.length = p1.length + (p2.length + p3.length) := by
              rw [hlEq1]; simp
            dsimp only [roundBudget] at hbigLong; omega
          | true =>
            simp only [hV, ↓reduceIte, Bool.false_eq_true] at hl3Val
            have hl3G := loopForever_filterMap_none hd tm false _ 0 l3 hl3Val
            have hExt : l.filterMap (extGuessBit hd tm false) = w := by
              rw [hlEq1]; simp [hp1G, hp2G, hp3G, hl3G]
            rw [hExt]
            exact (hVspec x w).mpr hV

/-! ### Lemma `le:TFNP1_hard_Turing` (`main.tex:3249-3259`) -/

/-- **Lemma `le:TFNP1_hard_Turing`** (`main.tex:3249-3259`): the family `{R_M^1}` over
binary-alphabet nondeterministic Turing machines `M` that have an infinite run on the empty input
is `TFNP₁`-hard. -/
theorem tfnp1Hard_tmRunSearch1 :
    TFNP1HardFamily
      (ι := {M : BinNTM // M.HasInfiniteRunEmpty})
      (fun _ => ℕ)
      (fun _ => encUnary)
      (fun M => tmRunSearch1 M.val) := by
  intro R hR
  obtain ⟨⟨⟨p, hp⟩, V, hVcomp, hVspec⟩, htot⟩ := hR
  obtain ⟨d, hd, hdom⟩ := exists_pow_dom_poly p
  obtain ⟨c, e, k, State, hfinState, tm, htm⟩ := Internal.NormalForm.polyTime hVcomp
  let _ : Fintype State := Fintype.ofFinite State
  let _ : DecidableEq State := Classical.decEq State
  let B : BigNTM := simBigNTM hd tm true
  let M : BinNTM := B.toBinNTM
  have hBInf : B.HasInfiniteRun [] := by
    have hround : ∀ n : ℕ, ∃ seg : List B.Trans, 0 < seg.length ∧
        B.ValidRunFrom (B.initCfg (List.replicate n true)) seg ∧
        B.execCfg (B.initCfg (List.replicate n true)) seg =
          B.initCfg (List.replicate (n + 1) true) := by
      intro n
      let x := List.replicate n true
      obtain ⟨w, hRw⟩ := htot n
      have hwLen : w.length < (x.length + 2) ^ d := by
        have hlen : (encUnary n).length = n := by simp
        have hxlen : x.length = n := by simp [x]
        have := hp n w hRw
        rw [hlen] at this
        have := hdom n
        rw [hxlen]
        omega
      have hVtrue : V (n, w) = true := (hVspec n w).mp hRw
      obtain ⟨p1, _, _, _, hv1, he1, _⟩ := phase1_det hd tm true x
      obtain ⟨p2, hv2, he2⟩ := phase2_choose_witness hd tm true x w hwLen
      let odoW : Fin d → ℕ := fun j => odoDigit (x.length + 2) w.length j.val
      let T := c * ((frame x ++ w).length + 1) ^ e
      have hcompW : tm.ComputesTidilyInTimeAndSpace (frame x ++ w) (encBool true) T T := by
        simpa [T, x, encPair, encUnary_apply, hVtrue] using htm (n, w)
      obtain ⟨τ, _, cfgEnd, hcfgEnd, p3, _, _, _, hv3, he3, _⟩ :=
        sim_full_run hd tm true x w odoW true T T hcompW
      have hodoBd : ∀ j, odoW j ≤ n + 1 := fun j => by
        dsimp only [odoW]
        have := odoDigit_lt (base := x.length + 2) (by omega) w.length j.val
        simp only [x, List.length_replicate] at this ⊢; omega
      obtain ⟨p4, _, _, hp4R, hv4, he4, _⟩ :=
        phase4_next_round hd tm n w odoW hodoBd cfgEnd hcfgEnd ((frame x ++ w).length + 1 + τ)
          (by dsimp only [x]; omega)
      have hp4Ne : 0 < p4.length := by
        by_contra h0; have : p4 = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this] at hp4R; simp at hp4R
      refine ⟨p1 ++ p2 ++ p3 ++ p4, by simp; omega, ?_, ?_⟩
      · refine BigNTM.validRunFrom_append.mpr ⟨BigNTM.validRunFrom_append.mpr
          ⟨BigNTM.validRunFrom_append.mpr ⟨hv1, he1.symm ▸ hv2⟩, ?_⟩, ?_⟩
        · rw [bigExecCfg_append, he1, he2]; exact hv3
        · rw [bigExecCfg_append, bigExecCfg_append, he1, he2, he3]; simpa using hv4
      · rw [bigExecCfg_append, bigExecCfg_append, bigExecCfg_append, he1, he2, he3]
        simpa using he4
    exact bigNTM_hasInfiniteRun_of_chain B []
      (fun n => B.initCfg (List.replicate n true))
      (fun n => (hround n).choose)
      rfl (fun n => (hround n).choose_spec.1) (fun n => (hround n).choose_spec.2.1)
      (fun n => (hround n).choose_spec.2.2)
  have hMInf : M.HasInfiniteRunEmpty := B.toBinNTM_hasInfiniteRun [] hBInf
  refine ⟨⟨M, hMInf⟩, polyPromiseSearchRed_total_iff.mpr ?_⟩
  let sumBudget (n : ℕ) : ℕ := (n + 1) * (roundBudget c d e n + 1)
  let N1 (n : ℕ) : ℕ :=
    (2 * B.blockWidth + 6) + (5 * B.blockWidth + 4) * (sumBudget n + 2) + 1
  let g (p : ℕ × List Bool) : List Bool :=
    extractRoundWitness hd tm p.1 (B.extractBigRun (decodeBinTransList M p.2))
  refine ⟨N1, g, ?_, ?_, fun _ => trivial, ?_⟩
  · dsimp only [N1, sumBudget]
    have hrb := computableInPolyTime_roundBudget c d e
    fun_prop
  · have hdec : ComputableInPolyTime (fun p : ℕ × List Bool => decodeBinTransList M p.2)
        (encPair encUnary encBits) (encList M.encTrans) :=
      (computableInPolyTime_decodeBinTransList M).comp (ComputableInPolyTime.snd encUnary encBits)
    have hbig : ComputableInPolyTime
        (fun p : ℕ × List Bool => B.extractBigRun (decodeBinTransList M p.2))
        (encPair encUnary encBits) (encList (encFinite B.Trans)) :=
      B.computableInPolyTime_extractBigRun.comp hdec
    exact (computableInPolyTime_extractRoundWitness hd tm).comp
      ((ComputableInPolyTime.fst encUnary encBits).prod hbig)
  · rintro n raw ⟨deltas, hlen, hval, hraw⟩
    subst hraw
    have hdec : decodeBinTransList M (encList M.encTrans deltas) = deltas :=
      decodeBinTransList_encList M deltas
    dsimp only [g]; rw [hdec]
    obtain ⟨hbigVal, hbinBd⟩ := B.toBinNTM_extractBigRun_spec [] deltas hval
    have hbigLong : sumBudget n + 1 < (B.extractBigRun deltas).length := by
      rw [hlen] at hbinBd; dsimp only [N1] at hbinBd; simp only [List.length_nil] at hbinBd
      nlinarith
    have hrbMono : ∀ a b, a ≤ b → roundBudget c d e a ≤ roundBudget c d e b := by
      intro a b hab
      dsimp only [roundBudget, simBudget, p2TotalBudget, p2StepBudget]
      have hpow : (a + 2) ^ d ≤ (b + 2) ^ d := Nat.pow_le_pow_left (by omega) d
      have hL : 2 * a + 1 + (a + 2) ^ d ≤ 2 * b + 1 + (b + 2) ^ d := by omega
      have hT : c * (2 * a + 1 + (a + 2) ^ d + 1) ^ e ≤
          c * (2 * b + 1 + (b + 2) ^ d + 1) ^ e :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)
      have h1 : 4 * (a + 1) ^ 2 ≤ 4 * (b + 1) ^ 2 := by nlinarith
      have h2 : d * (2 * a + 5) + 2 * (2 * a + 1 + (a + 2) ^ d) + 7 ≤
          d * (2 * b + 5) + 2 * (2 * b + 1 + (b + 2) ^ d) + 7 := by nlinarith
      have h3 : ((a + 2) ^ d + 1) * (d * (2 * a + 5) + 2 * (2 * a + 1 + (a + 2) ^ d) + 7) ≤
          ((b + 2) ^ d + 1) * (d * (2 * b + 5) + 2 * (2 * b + 1 + (b + 2) ^ d) + 7) :=
        Nat.mul_le_mul (by omega) h2
      have h4 : c * (2 * a + 1 + (a + 2) ^ d + 1) ^ e *
          (4 * (2 * a + 1 + (a + 2) ^ d + 1 + c * (2 * a + 1 + (a + 2) ^ d + 1) ^ e) + 8) ≤
          c * (2 * b + 1 + (b + 2) ^ d + 1) ^ e *
          (4 * (2 * b + 1 + (b + 2) ^ d + 1 + c * (2 * b + 1 + (b + 2) ^ d + 1) ^ e) + 8) :=
        Nat.mul_le_mul hT (by omega)
      omega
    -- One-round decomposition lemma
    have hroundDecomp : ∀ (m : ℕ) (l : List B.Trans),
        B.ValidRun (List.replicate m true) l → roundBudget c d e m + 1 < l.length →
        ∃ (mid pTail rest : List B.Trans) (trRD : B.Trans) (w : List Bool),
          l = mid ++ trRD :: (pTail ++ rest) ∧
          (mid ++ trRD :: pTail).length ≤ roundBudget c d e m ∧
          mid.filterMap (extGuessBit hd tm true) = w ∧
          mid.countP (isRoundDoneTrans hd tm true) = 0 ∧
          isRoundDoneTrans hd tm true trRD = true ∧
          extGuessBit hd tm true trRD = none ∧
          pTail.countP (isRoundDoneTrans hd tm true) = 0 ∧
          (∀ tr ∈ pTail, extGuessBit hd tm true tr = none) ∧
          V (m, w) = true ∧ B.ValidRun (List.replicate (m + 1) true) rest := by
      intro m l hlVal hlLong
      let x := List.replicate m true
      have hxlen : x.length = m := by simp [x]
      obtain ⟨p1, hp1Len, hp1G, hp1R, _, _, hp1Force⟩ := phase1_det hd tm true x
      rcases hp1Force l hlVal with ⟨hlt1, _⟩ | ⟨l1, rfl, hl1Val⟩
      · dsimp only [roundBudget] at hlLong; rw [hxlen] at hp1Len; omega
      · have h0eq : (fun j : Fin d => odoDigit (x.length + 2) 0 j.val) = fun _ => 0 := by
          funext j; exact odoDigit_zero _ _
        have hpowPos : 1 ≤ (x.length + 2) ^ d := Nat.one_le_pow d _ (by omega)
        have hl1Val' : (simBigNTM hd tm true).ValidRunFrom
            ⟨p2Tape x [] (fun j => odoDigit (x.length + 2) 0 j.val), 0, .p2Choice⟩ l1 := by
          rw [h0eq]; exact hl1Val
        rcases phase2_any_run_spec hd tm true x ((x.length + 2) ^ d - 1) [] (by simp; omega) l1
            hl1Val' with hshort2 | ⟨p2, l2, w, odo, rfl, hwLt, hodoBd, hp2Len, hp2G, hp2R, hl2Val⟩
        · have hle2 : ((x.length + 2) ^ d - 1 + 1) * p2StepBudget d x.length ≤
              p2TotalBudget d x.length := Nat.mul_le_mul_right _ (by omega)
          rw [hxlen] at hp1Len hle2 hshort2
          dsimp only [roundBudget] at hlLong; simp at hlLong; omega
        · simp only [List.nil_append] at hwLt hl2Val
          let L := (frame x ++ w).length
          let T := c * (L + 1) ^ e
          have hcompW : tm.ComputesTidilyInTimeAndSpace (frame x ++ w) (encBool (V (m,
            w))) T T := by
            simpa [T, L, x, encPair, encUnary_apply] using htm (m, w)
          obtain ⟨τ, hτle, cfgEnd, hcfgEnd, p3, hp3Len, hp3G, hp3R, _, _, hp3Force⟩ :=
            sim_full_run hd tm true x w odo (V (m, w)) T T hcompW
          have hLle : L ≤ 2 * m + 1 + (m + 2) ^ d := by
            rw [hxlen] at hwLt
            simp only [L, List.length_append, length_frame, hxlen]; omega
          have hTle : T ≤ c * (2 * m + 1 + (m + 2) ^ d + 1) ^ e :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)
          have hp3Bd : p3.length ≤ simBudget c d e m :=
            hp3Len.trans (by dsimp only [simBudget]; exact Nat.mul_le_mul hTle (by omega))
          have hp2Bd : p2.length ≤ p2TotalBudget d m := by
            rw [hxlen] at hp2Len; exact hp2Len.trans (Nat.mul_le_mul_right _ (by omega))
          rcases hp3Force l2 hl2Val with ⟨hlt3, _⟩ | ⟨l3, rfl, hl3Val⟩
          · rw [hxlen] at hp1Len; dsimp only [roundBudget] at hlLong; simp at hlLong; omega
          · cases hV : V (m, w) with
            | false =>
              simp only [hV, Bool.false_eq_true, ↓reduceIte] at hl3Val
              have hl3Nil := halt_validRunFrom_nil hd tm true _ 0 l3 hl3Val
              subst hl3Nil
              rw [hxlen] at hp1Len; dsimp only [roundBudget] at hlLong; simp at hlLong; omega
            | true =>
              simp only [hV, ↓reduceIte] at hl3Val hcfgEnd
              have hodoBd' : ∀ j, odo j ≤ m + 1 := fun j => by simpa [hxlen] using hodoBd j
              obtain ⟨p4, hp4Len, hp4G, hp4R, hv4, _, hp4Force⟩ :=
                phase4_next_round hd tm m w odo hodoBd' cfgEnd hcfgEnd (L + 1 + τ)
                  (by dsimp only [L, x]; omega)
              have hp4Bd : p4.length ≤ 2 * (2 * m + 1 + (m + 2) ^ d + 1 +
                  c * (2 * m + 1 + (m + 2) ^ d + 1) ^ e) + 2 * m + 10 := by
                have := hp4Len; omega
              rcases hp4Force l3 hl3Val with ⟨hlt4, _⟩ | ⟨rest, rfl, hrestVal⟩
              · rw [hxlen] at hp1Len; dsimp only [roundBudget] at hlLong; simp at hlLong; omega
              · cases p4 with
                | nil => simp at hp4R
                | cons trRD pTail =>
                  rcases trRD with ⟨qRD, aRD, qRD', aRD', mvRD⟩
                  obtain ⟨hqRD, _, _, _⟩ := hv4; subst hqRD
                  have htrRD_is : isRoundDoneTrans hd tm true
                      (.roundDone, aRD, qRD', aRD', mvRD) = true := rfl
                  have htrRD_ext : extGuessBit hd tm true
                      (.roundDone, aRD, qRD', aRD', mvRD) = none := rfl
                  have hpTailR : pTail.countP (isRoundDoneTrans hd tm true) = 0 := by
                    simp only [List.countP_cons, htrRD_is, ↓reduceIte] at hp4R; omega
                  have hpTailG : pTail.filterMap (extGuessBit hd tm true) = [] := by
                    simpa [htrRD_ext] using hp4G
                  have hpTailNone : ∀ tr ∈ pTail, extGuessBit hd tm true tr = none := by
                    intro tr htr
                    by_contra hne
                    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
                    have hmem : b ∈ pTail.filterMap (extGuessBit hd tm true) :=
                      List.mem_filterMap.mpr ⟨tr, htr, hb⟩
                    rw [hpTailG] at hmem; simp at hmem
                  refine ⟨p1 ++ p2 ++ p3, pTail, rest, (.roundDone, aRD, qRD', aRD', mvRD), w,
                    by simp [List.append_assoc], ?_, ?_, ?_, htrRD_is, htrRD_ext, hpTailR,
                    hpTailNone, hV, hrestVal⟩
                  · rw [hxlen] at hp1Len
                    simp only [List.length_append, List.length_cons] at hp4Bd ⊢
                    dsimp only [roundBudget]; omega
                  · simp [hp1G, hp2G, hp3G]
                  · simp [hp1R, hp2R, hp3R]
    -- Chain rounds 0 .. n - 1
    have hprefix : ∀ m ≤ n, ∃ (pre rest : List B.Trans),
        B.extractBigRun deltas = pre ++ rest ∧
        pre.length ≤ m * (roundBudget c d e n + 1) ∧
        pre.countP (isRoundDoneTrans hd tm true) = m ∧
        (∀ i (hi : i < pre.length),
          (pre.take i).countP (isRoundDoneTrans hd tm true) = m →
          extGuessBit hd tm true (pre[i]'hi) = none) ∧
        B.ValidRun (List.replicate m true) rest := by
      intro m; induction m with
      | zero =>
        intro _
        exact ⟨[], B.extractBigRun deltas, rfl, Nat.zero_le _, rfl,
          fun _ hi => by simp at hi, hbigVal⟩
      | succ m ih =>
        intro hmn
        obtain ⟨pre, rest, hEq, hpreLen, hpreRD, hpreExt, hrestVal⟩ := ih (by omega)
        have hrestLong : roundBudget c d e m + 1 < rest.length := by
          have h1 := hrbMono m n (by omega)
          have h2 : (B.extractBigRun deltas).length = pre.length + rest.length := by
            rw [hEq, List.length_append]
          dsimp only [sumBudget] at hbigLong
          have h3 : (m + 1) * (roundBudget c d e n + 1) ≤ (n + 1) * (roundBudget c d e n + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith
        obtain ⟨mid, pTail, rest', trRD, w, rfl, hlenM, _, hmidRD, htrRD, htrExt, hpTailR,
          hpTailNone, _, hrest'Val⟩ := hroundDecomp m rest hrestVal hrestLong
        refine ⟨pre ++ mid ++ trRD :: pTail, rest', by simp [hEq, List.append_assoc], ?_, ?_, ?_,
          hrest'Val⟩
        · have h1 := hrbMono m n (by omega)
          simp only [List.length_append, List.length_cons] at hlenM ⊢
          nlinarith
        · simp [List.countP_append, hpreRD, hmidRD, htrRD, hpTailR]
        · intro i hi hcnt
          by_cases h1 : i < (pre ++ mid).length
          · have htake : (pre ++ mid ++ trRD :: pTail).take i = (pre ++ mid).take i :=
              List.take_append_of_le_length (by omega)
            have hle : ((pre ++ mid).take i).countP (isRoundDoneTrans hd tm true) ≤ m := by
              have hsp : pre ++ mid = (pre ++ mid).take i ++ (pre ++ mid).drop i :=
                (List.take_append_drop _ _).symm
              have htotC : (pre ++ mid).countP (isRoundDoneTrans hd tm true) = m := by
                simp [hpreRD, hmidRD]
              rw [hsp, List.countP_append] at htotC; omega
            rw [htake] at hcnt; omega
          · by_cases h2 : i = (pre ++ mid).length
            · subst h2
              have hget : (pre ++ mid ++ trRD :: pTail)[(pre ++ mid).length]'hi = trRD := by
                rw [List.getElem_append_right le_rfl]; simp
              rw [hget]; exact htrExt
            · have hgt : (pre ++ mid).length < i := by omega
              have hidx : i - (pre ++ mid).length - 1 < pTail.length := by
                simp only [List.length_append, List.length_cons] at hi hgt ⊢; omega
              have hget : (pre ++ mid ++ trRD :: pTail)[i]'hi =
                  pTail[i - (pre ++ mid).length - 1]'hidx := by
                rw [List.getElem_append_right (by omega)]
                have hcons : ∀ (k : ℕ) (hk : k < (trRD :: pTail).length) (hpos : 0 < k),
                    (trRD :: pTail)[k]'hk = pTail[k - 1]'(by simp at hk; omega) :=
                  fun k hk hpos => by
                    cases k with
                    | zero => omega
                    | succ m => rfl
                exact hcons _ _ (by omega)
              rw [hget]
              exact hpTailNone _ (List.getElem_mem hidx)
    obtain ⟨pre, rest, hEq, hpreLen, hpreRD, hpreExt, hrestVal⟩ := hprefix n le_rfl
    have hrestLong : roundBudget c d e n + 1 < rest.length := by
      have h2 : (B.extractBigRun deltas).length = pre.length + rest.length := by
        rw [hEq, List.length_append]
      dsimp only [sumBudget] at hbigLong; nlinarith
    obtain ⟨mid, pTail, rest', trRD, w, rfl, _, hmidG, hmidRD, htrRD, htrExt, _, _, hVtrue, _⟩ :=
      hroundDecomp n rest hrestVal hrestLong
    have hEq' : B.extractBigRun deltas = pre ++ mid ++ trRD :: (pTail ++ rest') := by
      simpa [List.append_assoc] using hEq
    rw [hEq', extractRoundWitness_eq hd tm n pre mid (pTail ++ rest') trRD hpreRD hpreExt hmidRD
      htrRD htrExt, hmidG]
    exact (hVspec n w).mpr hVtrue

end HardnessTuring

end Papers.arxiv_2504_04639
