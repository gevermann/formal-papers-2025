module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Daniel Hausmann, Soumyajit
   Paul, Sven Schewe, Tansholpan Zhanabekova, "Generalised Reachability Games Revisited",
   arXiv:2509.14091, https://arxiv.org/abs/2509.14091. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14091.Encoding
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.STCON
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Header

/-!
# Theorem 5 (Upper Bound): One-Player Adam Generalised Reachability is in NL

This module proves the `NL` membership half of Theorem 5 of Bose et al. (*Generalised Reachability
Games Revisited*, `main.tex:597–607`): when Adam controls all vertices (`G.IsAdamOnly`), both
`GenReach` (`AdamGenReach`) and its single-target restriction (`AdamGenReachOneTarget`) belong to
`NL`. By Remark 1 (`evWinsGenReach_iff_no_avoiding_lasso_of_isAdamOnly`), `AdamGenReach` is the
intersection of the logspace-decidable property `G.IsAdamOnly` with the complement of the set of
games having an avoiding lasso, which reduces in logspace to `STCON`.

## Main definitions

* `Papers.arxiv_2509_14091.avoidLassoSTCON`: logspace reduction from avoiding-lasso existence to
  `STCON`.

## Main results

* `Papers.arxiv_2509_14091.isAdamOnly_mem_L`: `{G | G.IsAdamOnly} ∈ L encGame`.
* `Papers.arxiv_2509_14091.oneTarget_mem_L`: `{G | G.targetFamily.card = 1} ∈ L encGame`.
* `Papers.arxiv_2509_14091.avoidLassoSTCON_mem_iff`: semantic correctness of `avoidLassoSTCON`.
* `Papers.arxiv_2509_14091.computableInLogSpace_avoidLassoSTCON`: `avoidLassoSTCON` is
  logspace-computable.
* `Papers.arxiv_2509_14091.adamGenReach_mem_NL`: `AdamGenReach ∈ NL encGame`.
* `Papers.arxiv_2509_14091.adamGenReachOneTarget_mem_NL`:
  `AdamGenReachOneTarget ∈ NL encGame`.
-/

public section

namespace Papers.arxiv_2509_14091

open Cslib.Complexity
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Instr
  _root_.Turing.CounterProgram.Expr _root_.Turing.MultiTapeTM

/-! ### Shared Counter-Program Helpers -/

section Helpers

/-- Reading the `1^n 0 1^s 0 1^r 0` header of `G.encode` into registers `0`, `1`, `2` using
`STCONInstance.headerCode`. -/
private theorem reachesOut_gameHeader (G : GenReachGame) {P : CounterProgram} {B b : ℕ}
    (hP : P.CodeAt b (STCONInstance.headerCode b)) {rest : List ℕ}
    (hBn : G.numVerts ≤ B) (hBr : G.numTargets ≤ B) (hrest : ∀ r ∈ rest, r ≤ B) :
    P.ReachesOut G.encode (P.Active B) (b, 0 :: 0 :: 0 :: rest)
      (b + 6, G.numVerts :: G.start.val :: G.numTargets :: rest) [] := by
  have hs := G.start.isLt
  have hi (i : ℕ) (h : i < 6) := hP i (by simpa [STCONInstance.headerCode] using h)
  have hbd {x y z : ℕ} (hx : x ≤ G.numVerts) (hy : y ≤ G.numVerts) (hz : z ≤ G.numTargets) :
      ∀ r ∈ x :: y :: z :: rest, r ≤ B := by
    simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, hrest⟩ <;> omega
  have hn := reachesOut_count (w := G.encode) (B := B) (n := G.numVerts) (u := 0) (c := b)
    (fun j => j :: 0 :: 0 :: rest) (hi 0 (by omega)) (hi 1 (by omega)) (fun _ _ => by simp)
    (fun j hj => hbd hj (by omega) (by omega))
    (fun j hj => by simp [G.getElem?_encode_n hj.le, hj])
    (by simp [G.getElem?_encode_n le_rfl]) 0 (Nat.zero_le _)
  have hs' := reachesOut_count (w := G.encode) (B := B) (n := G.start.val) (u := 1) (c := b + 2)
    (fun j => G.numVerts :: j :: 0 :: rest) (hi 2 (by omega)) (hi 3 (by omega))
    (fun _ _ => by simp)
    (fun j hj => hbd le_rfl (by omega) (by omega))
    (fun j hj => by simp [G.getElem?_encode_start hj.le, hj])
    (by simp [G.getElem?_encode_start le_rfl]) 0 (Nat.zero_le _)
  have hr' := reachesOut_count (w := G.encode) (B := B) (n := G.numTargets) (u := 2)
    (c := b + 2 + 2)
    (fun j => G.numVerts :: G.start.val :: j :: rest) (hi 4 (by omega)) (hi 5 (by omega))
    (fun _ _ => by simp)
    (fun j hj => hbd le_rfl (by omega) hj)
    (fun j hj => by
      have hpos : G.numVerts + 1 + G.start.val + 1 + j = G.numVerts + G.start.val + 2 + j := by
        omega
      simp [hpos, G.getElem?_encode_numTargets hj.le, hj])
    (by
      have hpos : G.numVerts + 1 + G.start.val + 1 + G.numTargets =
          G.numVerts + G.start.val + 2 + G.numTargets := by omega
      simp [hpos, G.getElem?_encode_numTargets le_rfl]) 0 (Nat.zero_le _)
  exact (hn.trans (hs'.trans hr')).of_eq rfl

/-- Two consecutive `lt` instructions testing `e₁ = e₂`. -/
private theorem reachesOut_eq_branch {P : CounterProgram} {w : List Bool} {B l neq eq : ℕ}
    {e₁ e₂ : Expr}
    (h₁ : P.instr l = lt e₁ e₂ neq (l + 1))
    (h₂ : P.instr (l + 1) = lt e₂ e₁ neq eq)
    {regs : List ℕ} (hb : ∀ z ∈ regs, z ≤ B) :
    P.ReachesOut w (P.Active B) (l, regs)
      (if e₁.eval regs = e₂.eval regs then eq else neq, regs) [] := by
  refine ReachesOut.lt h₁ hb ?_
  by_cases hlt : e₁.eval regs < e₂.eval regs
  · simp only [hlt, ↓reduceIte, show e₁.eval regs ≠ e₂.eval regs by omega]
    exact ReachesOut.refl _
  · simp only [hlt, ↓reduceIte]
    refine ReachesOut.lt h₂ hb ?_
    by_cases hgt : e₂.eval regs < e₁.eval regs
    · simp only [hgt, ↓reduceIte, show e₁.eval regs ≠ e₂.eval regs by omega]
      exact ReachesOut.refl _
    · simp only [show e₁.eval regs = e₂.eval regs by omega, lt_irrefl, ↓reduceIte]
      exact ReachesOut.refl _

/-- Emitting `List.replicate N val` using `forCode b u bound (b + 3) exit` + `emit val (b + 2)`. -/
private theorem reachesOut_emitRep {P : CounterProgram} {w : List Bool} {B b u exit N : ℕ}
    {bound : Expr} {val : Bool}
    (hfor : P.CodeAt b (forCode b u bound (b + 3) exit))
    (hemit : P.instr (b + 3) = emit val (b + 2))
    (hNB : N ≤ B) (regs : List ℕ) (hu : u < regs.length)
    (hbound : ∀ k ≤ N, bound.eval (regs.set u k) = N)
    (hB : ∀ r ∈ regs, r ≤ B) :
    P.ReachesOut w (P.Active B) (b, regs) (exit, regs.set u N) (List.replicate N val) := by
  have hBset : ∀ k ≤ N, ∀ r ∈ regs.set u k, r ≤ B := by
    intro k hk r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_set]
    split_ifs
    · omega
    · exact hB _ (List.getElem_mem _)
  obtain ⟨regs', hreach, rfl, -⟩ := reachesOut_forCode (w := w) (N := N)
    (o := fun _ => [val]) hfor
    (fun k rs => rs = regs.set u k ∧ k ≤ N) hNB
    (by
      rintro k rs ⟨rfl, hk⟩
      exact ⟨by simp [List.getD_eq_getElem?_getD, hu], hbound k hk,
        by simp [hu], hBset k hk⟩)
    (by
      rintro k hk rs ⟨rfl, -⟩
      refine ⟨regs.set u k, ReachesOut.emit hemit (hBset k hk.le) (ReachesOut.refl _),
        by simp [List.getD_eq_getElem?_getD, hu], hBset k hk.le,
        by simp [List.set_set], by omega⟩)
    regs hB ⟨rfl, Nat.zero_le _⟩
  rw [List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_singleton] at hreach
  exact hreach

end Helpers

/-! ### Part 1: `IsAdamOnly` and `targetFamily.card = 1` in `L` -/

section LogSpaceChecks

/-- Offset expression `n + s + r + 3` for registers `[n, s, r, ...]`. -/
private def gameBodyOffExpr : Expr :=
  add (add (add (reg 0) (reg 1)) (reg 2)) (const 3)

/-- Target-matrix base offset `n + s + r + 3 + n * n + n`. -/
private def gameTargBaseExpr : Expr :=
  add (add gameBodyOffExpr (mul (reg 0) (reg 0))) (reg 0)

/-- Deterministic logspace counter program checking `G.IsAdamOnly`.
Registers: `[n, s, r, u, bad]`. -/
private def isAdamOnlyProg : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    forCode 6 3 (reg 0) 9 11,
    [read (add (add gameBodyOffExpr (mul (reg 0) (reg 0))) (reg 3)) 10 8 8,
     assign 4 (const 1) 8,
     lt (const 0) (reg 4) 12 13,
     halt [false],
     halt [true]]]
  registers := 5

/-- `{G | G.IsAdamOnly} ∈ L encGame`. -/
theorem isAdamOnly_mem_L : {G : GenReachGame | G.IsAdamOnly} ∈ L encGame := by
  refine ⟨isAdamOnlyBool, ?_, fun G => by simp [isAdamOnlyBool_eq_true_iff]⟩
  refine isAdamOnlyProg.computableInLogSpace_of_reachesOut 1 fun G => ?_
  simp only [encGame_apply, pow_one]
  set B := G.encode.length + 1
  have hlen := G.length_encode
  have hs := G.start.isLt
  have hBn : G.numVerts ≤ B := by omega
  have hBr : G.numTargets ≤ B := by omega
  have hreg : ∀ {u bad : ℕ}, u ≤ G.numVerts → bad ≤ 1 →
      ∀ r ∈ [G.numVerts, G.start.val, G.numTargets, u, bad], r ≤ B := by
    intro u bad hu hbad r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
  have hhdr := reachesOut_gameHeader G (P := isAdamOnlyProg) (B := B) (b := 0)
    (codeAt_of_prefix ⟨_, rfl⟩) hBn hBr (rest := [0, 0]) (by simp)
  have hfor : isAdamOnlyProg.CodeAt 6 (forCode 6 3 (reg 0) 9 11) := codeAt_of_prefix ⟨_, rfl⟩
  let hasEve (k : ℕ) : Bool := (List.range k).any fun u => G.isEveBits.getD u false
  obtain ⟨regs₁, hloop, rfl, -⟩ := reachesOut_forCode (w := G.encode) (N := G.numVerts)
    (o := fun _ => []) hfor
    (fun k rs => rs = [G.numVerts, G.start.val, G.numTargets, k, (hasEve k).toNat] ∧
      k ≤ G.numVerts) hBn
    (by
      rintro k rs ⟨rfl, hk⟩
      exact ⟨rfl, rfl, by simp, hreg hk (Bool.toNat_le _)⟩)
    (by
      rintro k hk rs ⟨rfl, -⟩
      have hb := hreg hk.le (Bool.toNat_le (hasEve k))
      have hpos : (add (add gameBodyOffExpr (mul (reg 0) (reg 0))) (reg 3)).eval
          [G.numVerts, G.start.val, G.numTargets, k, (hasEve k).toNat] =
          G.bodyOffset + G.numVerts * G.numVerts + k := by
        simp [gameBodyOffExpr, GenReachGame.bodyOffset_eq]
      have hnext : hasEve (k + 1) = (hasEve k || G.isEve ⟨k, hk⟩) := by
        simp only [hasEve, List.range_succ, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, G.getD_isEveBits ⟨k, hk⟩]
      cases hev : G.isEve ⟨k, hk⟩
      · refine ⟨[G.numVerts, G.start.val, G.numTargets, k, (hasEve k).toNat],
          ReachesOut.read (show isAdamOnlyProg.instr 9 = _ from rfl) hb ?_,
          rfl, hb, ?_, hk⟩
        · rw [hpos, G.getElem?_encode_isEve hk, hev]
          exact ReachesOut.refl _
        · simp [hnext, hev]
      · refine ⟨[G.numVerts, G.start.val, G.numTargets, k, 1],
          ReachesOut.read (show isAdamOnlyProg.instr 9 = _ from rfl) hb ?_,
          rfl, hreg hk.le le_rfl, ?_, hk⟩
        · rw [hpos, G.getElem?_encode_isEve hk, hev]
          exact ReachesOut.assign (show isAdamOnlyProg.instr 10 = _ from rfl) hb
            (ReachesOut.refl _)
        · simp [hnext, hev])
    [G.numVerts, G.start.val, G.numTargets, 0, 0] (hreg (Nat.zero_le _) (Nat.zero_le _))
    ⟨by simp [hasEve], Nat.zero_le _⟩
  have hnil : (List.range G.numVerts).flatMap (fun _ => ([] : List Bool)) = [] := by simp
  rw [hnil] at hloop
  have hhas : hasEve G.numVerts = !isAdamOnlyBool G := by
    apply Bool.eq_iff_iff.mpr
    simp only [hasEve, List.any_eq_true, List.mem_range, Bool.not_eq_true', Bool.eq_false_iff]
    rw [ne_eq, isAdamOnlyBool_eq_true_iff, GenReachGame.isAdamOnly_iff, not_forall]
    constructor
    · rintro ⟨u, hu, hbit⟩
      rw [G.getD_isEveBits ⟨u, hu⟩] at hbit
      exact ⟨⟨u, hu⟩, by simp [hbit]⟩
    · rintro ⟨u, hu⟩
      refine ⟨u.val, u.isLt, ?_⟩
      rw [G.getD_isEveBits u]
      cases h : G.isEve u <;> simp_all
  cases hval : isAdamOnlyBool G
  · have h1 : (hasEve G.numVerts).toNat = 1 := by simp [hhas, hval]
    refine ⟨(12, [G.numVerts, G.start.val, G.numTargets, G.numVerts, 1]), [], [false], ?_,
      rfl, by simp [encBool_apply], hreg le_rfl le_rfl⟩
    rw [h1] at hloop
    exact (hhdr.trans (hloop.trans (ReachesOut.lt (show isAdamOnlyProg.instr 11 = _ from rfl)
      (hreg le_rfl le_rfl) (by simp only [eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ, Nat.zero_lt_one, ↓reduceIte]; exact ReachesOut.refl _)))).of_eq rfl
  · have h0 : (hasEve G.numVerts).toNat = 0 := by simp [hhas, hval]
    refine ⟨(13, [G.numVerts, G.start.val, G.numTargets, G.numVerts, 0]), [], [true], ?_,
      rfl, by simp [encBool_apply], hreg le_rfl (Nat.zero_le _)⟩
    rw [h0] at hloop
    exact (hhdr.trans (hloop.trans (ReachesOut.lt (show isAdamOnlyProg.instr 11 = _ from rfl)
      (hreg le_rfl (Nat.zero_le _)) (by simp only [eval_const, eval_reg, List.getD_cons_zero,
        List.getD_cons_succ, lt_irrefl, ↓reduceIte]; exact ReachesOut.refl _)))).of_eq rfl

/-- Decidable check that `G.targetFamily.card = 1`: `G.numTargets > 0` and every target row agrees
with row `0`. -/
private def oneTargetBool (G : GenReachGame) : Bool :=
  decide (0 < G.numTargets) &&
    (List.range G.numTargets).all fun i =>
      (List.range G.numVerts).all fun v =>
        G.targetBits.getD v false == G.targetBits.getD (i * G.numVerts + v) false

private theorem oneTargetBool_eq_true_iff (G : GenReachGame) :
    oneTargetBool G = true ↔ G.targetFamily.card = 1 := by
  simp only [oneTargetBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨hr, hall⟩
    have hfam : G.targetFamily = {G.targetSet ⟨0, hr⟩} := by
      ext F
      simp only [GenReachGame.mem_targetFamily, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        ext v
        simp only [GenReachGame.mem_targetSet]
        have h0 := hall i.val i.isLt v.val v.isLt
        have hget0 := G.getD_targetBits ⟨0, hr⟩ v
        have hgeti := G.getD_targetBits i v
        simp only [zero_mul, zero_add] at hget0
        rw [hget0, hgeti] at h0
        rw [h0]
      · rintro rfl
        exact ⟨⟨0, hr⟩, rfl⟩
    rw [hfam, Finset.card_singleton]
  · intro hcard
    have hne : G.targetFamily.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨F, hF⟩ := hne
    obtain ⟨i₀, rfl⟩ := G.mem_targetFamily.mp hF
    have hr : 0 < G.numTargets := Fin.pos i₀
    refine ⟨hr, fun i hi v hv => ?_⟩
    have h1 : G.targetSet ⟨0, hr⟩ ∈ G.targetFamily :=
      G.mem_targetFamily.mpr ⟨⟨0, hr⟩, rfl⟩
    have h2 : G.targetSet ⟨i, hi⟩ ∈ G.targetFamily :=
      G.mem_targetFamily.mpr ⟨⟨i, hi⟩, rfl⟩
    have heq : G.targetSet ⟨0, hr⟩ = G.targetSet ⟨i, hi⟩ :=
      Finset.card_le_one.mp hcard.le _ h1 _ h2
    have hget0 := G.getD_targetBits ⟨0, hr⟩ ⟨v, hv⟩
    have hgeti := G.getD_targetBits ⟨i, hi⟩ ⟨v, hv⟩
    simp only [zero_mul, zero_add] at hget0
    rw [hget0, hgeti]
    apply Bool.eq_iff_iff.mpr
    simpa [GenReachGame.mem_targetSet] using congrArg (⟨v, hv⟩ ∈ ·) heq

/-- Deterministic logspace counter program checking `G.targetFamily.card = 1`.
Registers: `[n, s, r, i, v, bad]`. -/
private def oneTargetProg : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    [lt (const 0) (reg 2) 7 19],
    forCode 7 3 (reg 2) 10 17,
    forCode 10 4 (reg 0) 13 9,
    [read (add gameTargBaseExpr (reg 4)) 14 15 15,
     read (add gameTargBaseExpr (add (mul (reg 3) (reg 0)) (reg 4))) 12 16 16,
     read (add gameTargBaseExpr (add (mul (reg 3) (reg 0)) (reg 4))) 16 12 12,
     assign 5 (const 1) 12,
     lt (const 0) (reg 5) 19 18,
     halt [true],
     halt [false]]]
  registers := 6

/-- `{G | G.targetFamily.card = 1} ∈ L encGame`. -/
theorem oneTarget_mem_L : {G : GenReachGame | G.targetFamily.card = 1} ∈ L encGame := by
  refine ⟨oneTargetBool, ?_, fun G => by simp [oneTargetBool_eq_true_iff]⟩
  refine oneTargetProg.computableInLogSpace_of_reachesOut 1 fun G => ?_
  simp only [encGame_apply, pow_one]
  set B := G.encode.length + 1
  have hlen := G.length_encode
  have hs := G.start.isLt
  have hBn : G.numVerts ≤ B := by omega
  have hBr : G.numTargets ≤ B := by omega
  have hreg : ∀ {i v bad : ℕ}, i ≤ G.numTargets → v ≤ G.numVerts → bad ≤ 1 →
      ∀ r ∈ [G.numVerts, G.start.val, G.numTargets, i, v, bad], r ≤ B := by
    intro i v bad hi hv hbad r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hhdr := reachesOut_gameHeader G (P := oneTargetProg) (B := B) (b := 0)
    (codeAt_of_prefix ⟨_, rfl⟩) hBn hBr (rest := [0, 0, 0]) (by simp)
  by_cases hr0 : 0 < G.numTargets
  · have hstep6 : oneTargetProg.ReachesOut G.encode (oneTargetProg.Active B)
        (6, [G.numVerts, G.start.val, G.numTargets, 0, 0, 0])
        (7, [G.numVerts, G.start.val, G.numTargets, 0, 0, 0]) [] := by
      refine ReachesOut.lt (show oneTargetProg.instr 6 = _ from rfl)
        (hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)) ?_
      simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hr0, ↓reduceIte]
      exact ReachesOut.refl _
    let diffRow (i m : ℕ) : Bool :=
      (List.range m).any fun v =>
        G.targetBits.getD v false != G.targetBits.getD (i * G.numVerts + v) false
    let diffUpTo (k : ℕ) : Bool :=
      (List.range k).any fun i => diffRow i G.numVerts
    have hforOuter : oneTargetProg.CodeAt 7 (forCode 7 3 (reg 2) 10 17) :=
      codeAt_of_prefix ⟨_, rfl⟩
    have hforInner : oneTargetProg.CodeAt 10 (forCode 10 4 (reg 0) 13 9) :=
      codeAt_of_prefix ⟨_, rfl⟩
    obtain ⟨regs₁, hloop, vFin, rfl, -, hvFin⟩ := reachesOut_forCode (w := G.encode)
      (N := G.numTargets) (o := fun _ => []) hforOuter
      (fun k rs => ∃ v, rs = [G.numVerts, G.start.val, G.numTargets, k, v, (diffUpTo k).toNat] ∧
        k ≤ G.numTargets ∧ v ≤ G.numVerts) hBr
      (by
        rintro k rs ⟨v, rfl, hk, hv⟩
        exact ⟨rfl, rfl, by simp, hreg hk hv (Bool.toNat_le _)⟩)
      (by
        rintro i hi rs ⟨v0, rfl, -, hv0⟩
        obtain ⟨rs', hinner, rfl, -⟩ := reachesOut_forCode (w := G.encode)
          (N := G.numVerts) (o := fun _ => []) hforInner
          (fun m rs => rs = [G.numVerts, G.start.val, G.numTargets, i, m,
            (diffUpTo i || diffRow i m).toNat] ∧ m ≤ G.numVerts) hBn
          (by
            rintro m rs ⟨rfl, hm⟩
            exact ⟨rfl, rfl, by simp, hreg hi.le hm (Bool.toNat_le _)⟩)
          (by
            rintro m hm rs ⟨rfl, -⟩
            have hb := hreg hi.le hm.le (Bool.toNat_le (diffUpTo i || diffRow i m))
            have hpos0 : (add gameTargBaseExpr (reg 4)).eval
                [G.numVerts, G.start.val, G.numTargets, i, m,
                  (diffUpTo i || diffRow i m).toNat] =
                G.bodyOffset + G.numVerts * G.numVerts + G.numVerts + (0 * G.numVerts + m) := by
              simp [gameTargBaseExpr, gameBodyOffExpr, GenReachGame.bodyOffset_eq]
            have hposi : (add gameTargBaseExpr (add (mul (reg 3) (reg 0)) (reg 4))).eval
                [G.numVerts, G.start.val, G.numTargets, i, m,
                  (diffUpTo i || diffRow i m).toNat] =
                G.bodyOffset + G.numVerts * G.numVerts + G.numVerts + (i * G.numVerts + m) := by
              simp [gameTargBaseExpr, gameBodyOffExpr, GenReachGame.bodyOffset_eq]
            have hnext : (diffUpTo i || diffRow i (m + 1)) =
                (diffUpTo i || diffRow i m ||
                  (G.targets ⟨0, hr0⟩ ⟨m, hm⟩ != G.targets ⟨i, hi⟩ ⟨m, hm⟩)) := by
              have hg0 := G.getD_targetBits ⟨0, hr0⟩ ⟨m, hm⟩
              have hgi := G.getD_targetBits ⟨i, hi⟩ ⟨m, hm⟩
              simp only [zero_mul, zero_add] at hg0
              simp only [diffRow, List.range_succ, List.any_append, List.any_cons, List.any_nil,
                Bool.or_false, hg0, hgi, Bool.or_assoc]
            cases ht0 : G.targets ⟨0, hr0⟩ ⟨m, hm⟩ <;> cases hti : G.targets ⟨i, hi⟩ ⟨m, hm⟩
            · refine ⟨[G.numVerts, G.start.val, G.numTargets, i, m,
                (diffUpTo i || diffRow i m).toNat], ?_, rfl, hb, by simp [hnext, ht0, hti], hm⟩
              refine ReachesOut.read (show oneTargetProg.instr 13 = _ from rfl) hb ?_
              rw [hpos0, G.getElem?_encode_target hr0 hm, ht0]
              refine ReachesOut.read (show oneTargetProg.instr 15 = _ from rfl) hb ?_
              rw [hposi, G.getElem?_encode_target hi hm, hti]
              exact ReachesOut.refl _
            · refine ⟨[G.numVerts, G.start.val, G.numTargets, i, m, 1], ?_, rfl,
                hreg hi.le hm.le le_rfl, by simp [hnext, ht0, hti], hm⟩
              refine ReachesOut.read (show oneTargetProg.instr 13 = _ from rfl) hb ?_
              rw [hpos0, G.getElem?_encode_target hr0 hm, ht0]
              refine ReachesOut.read (show oneTargetProg.instr 15 = _ from rfl) hb ?_
              rw [hposi, G.getElem?_encode_target hi hm, hti]
              exact ReachesOut.assign (show oneTargetProg.instr 16 = _ from rfl) hb
                (ReachesOut.refl _)
            · refine ⟨[G.numVerts, G.start.val, G.numTargets, i, m, 1], ?_, rfl,
                hreg hi.le hm.le le_rfl, by simp [hnext, ht0, hti], hm⟩
              refine ReachesOut.read (show oneTargetProg.instr 13 = _ from rfl) hb ?_
              rw [hpos0, G.getElem?_encode_target hr0 hm, ht0]
              refine ReachesOut.read (show oneTargetProg.instr 14 = _ from rfl) hb ?_
              rw [hposi, G.getElem?_encode_target hi hm, hti]
              exact ReachesOut.assign (show oneTargetProg.instr 16 = _ from rfl) hb
                (ReachesOut.refl _)
            · refine ⟨[G.numVerts, G.start.val, G.numTargets, i, m,
                (diffUpTo i || diffRow i m).toNat], ?_, rfl, hb, by simp [hnext, ht0, hti], hm⟩
              refine ReachesOut.read (show oneTargetProg.instr 13 = _ from rfl) hb ?_
              rw [hpos0, G.getElem?_encode_target hr0 hm, ht0]
              refine ReachesOut.read (show oneTargetProg.instr 14 = _ from rfl) hb ?_
              rw [hposi, G.getElem?_encode_target hi hm, hti]
              exact ReachesOut.refl _)
          [G.numVerts, G.start.val, G.numTargets, i, v0, (diffUpTo i).toNat]
          (hreg hi.le hv0 (Bool.toNat_le _)) ⟨by simp [diffRow], Nat.zero_le _⟩
        have hnil : (List.range G.numVerts).flatMap (fun _ => ([] : List Bool)) = [] := by simp
        rw [hnil] at hinner
        have hstepDiff : diffUpTo (i + 1) = (diffUpTo i || diffRow i G.numVerts) := by
          simp only [diffUpTo, List.range_succ, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false]
        refine ⟨_, hinner, rfl, hreg hi.le le_rfl (Bool.toNat_le _), G.numVerts,
          by simp [hstepDiff], hi, le_rfl⟩)
      [G.numVerts, G.start.val, G.numTargets, 0, 0, 0]
      (hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      ⟨0, by simp [diffUpTo], Nat.zero_le _, Nat.zero_le _⟩
    have hnil : (List.range G.numTargets).flatMap (fun _ => ([] : List Bool)) = [] := by simp
    rw [hnil] at hloop
    have hdiff_eq : diffUpTo G.numTargets = !oneTargetBool G := by
      apply Bool.eq_iff_iff.mpr
      simp only [diffUpTo, diffRow, oneTargetBool, hr0, decide_true, Bool.true_and,
        List.any_eq_true, List.mem_range, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff,
        ne_eq, List.all_eq_true, beq_iff_eq, not_forall]
      constructor
      · rintro ⟨i, hi, v, hv, hne⟩; exact ⟨i, hi, v, hv, hne⟩
      · rintro ⟨i, hi, v, hv, hne⟩; exact ⟨i, hi, v, hv, hne⟩
    cases hval : oneTargetBool G
    · have h1 : (diffUpTo G.numTargets).toNat = 1 := by simp [hdiff_eq, hval]
      rw [h1] at hloop
      refine ⟨(19, [G.numVerts, G.start.val, G.numTargets, G.numTargets, vFin, 1]), [], [false],
        ?_, rfl, by simp [encBool_apply], hreg le_rfl hvFin le_rfl⟩
      exact (hhdr.trans (hstep6.trans (hloop.trans
        (ReachesOut.lt (show oneTargetProg.instr 17 = _ from rfl) (hreg le_rfl hvFin le_rfl)
          (by simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
            Nat.zero_lt_one, ↓reduceIte]; exact ReachesOut.refl _))))).of_eq rfl
    · have h0 : (diffUpTo G.numTargets).toNat = 0 := by simp [hdiff_eq, hval]
      rw [h0] at hloop
      refine ⟨(18, [G.numVerts, G.start.val, G.numTargets, G.numTargets, vFin, 0]), [], [true],
        ?_, rfl, by simp [encBool_apply], hreg le_rfl hvFin (Nat.zero_le _)⟩
      exact (hhdr.trans (hstep6.trans (hloop.trans
        (ReachesOut.lt (show oneTargetProg.instr 17 = _ from rfl)
          (hreg le_rfl hvFin (Nat.zero_le _))
          (by simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ,
            lt_irrefl, ↓reduceIte]; exact ReachesOut.refl _))))).of_eq rfl
  · have hval : oneTargetBool G = false := by simp [oneTargetBool, hr0]
    refine ⟨(19, [G.numVerts, G.start.val, G.numTargets, 0, 0, 0]), [], [false], ?_, rfl,
      by simp [encBool_apply, hval], hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)⟩
    exact (hhdr.trans (ReachesOut.lt (show oneTargetProg.instr 6 = _ from rfl)
      (hreg (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      (by simp only [eval_const, eval_reg, List.getD_cons_zero, List.getD_cons_succ, hr0,
        ↓reduceIte]; exact ReachesOut.refl _))).of_eq rfl

end LogSpaceChecks

/-! ### Part 2: `AdamGenReach ∈ NL` and `AdamGenReachOneTarget ∈ NL` via `STCON` -/

section NLMembership

/-- Directed edge relation restricted to moves whose destination avoids target set `i`. -/
private def AdjAvoid (G : GenReachGame) (i : Fin G.numTargets) (u v : Fin G.numVerts) : Prop :=
  G.adj u v = true ∧ G.targets i v = false

/-- Games possessing a lasso from `G.start` that avoids some target set `F_i`. -/
private def AvoidLassoSet : Set GenReachGame :=
  {G | ∃ (i : Fin G.numTargets) (t : Fin G.numVerts),
    G.targets i G.start = false ∧
    Relation.ReflTransGen (AdjAvoid G i) G.start t ∧
    Relation.TransGen (AdjAvoid G i) t t}

/-- Extract a finite vertex walk from a `Relation.ReflTransGen (AdjAvoid G i)` derivation. -/
private theorem exists_walk_of_reflTransGen (G : GenReachGame) (i : Fin G.numTargets)
    {a b : Fin G.numVerts} (h : Relation.ReflTransGen (AdjAvoid G i) a b) :
    ∃ (k : ℕ) (f : Fin (k + 1) → Fin G.numVerts),
      f ⟨0, Nat.zero_lt_succ k⟩ = a ∧ f ⟨k, Nat.lt_succ_self k⟩ = b ∧
      (∀ j (hj : j < k), G.adj (f ⟨j, by omega⟩) (f ⟨j + 1, by omega⟩) = true ∧
        G.targets i (f ⟨j + 1, by omega⟩) = false) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => a, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | @tail y z _ hyz ih =>
    obtain ⟨k, f, hf0, hfk, hf⟩ := ih
    refine ⟨k + 1, fun j => if hj : j.val ≤ k then f ⟨j.val, by omega⟩ else z, ?_, ?_, ?_⟩
    · simpa using hf0
    · simp
    · intro j hj
      by_cases hjk : j < k
      · simp only [show j ≤ k by omega, show j + 1 ≤ k by omega, ↓reduceDIte]
        exact hf j hjk
      · have hjeq : j = k := by omega
        simp only [hjeq, le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceDIte, hfk]
        exact hyz

private theorem transGen_head_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : ∃ v, r a v ∧ Relation.ReflTransGen r v b := by
  induction h with
  | single h => exact ⟨_, h, .refl⟩
  | tail _ h₂ ih =>
    obtain ⟨v, hv, hr⟩ := ih
    exact ⟨v, hv, hr.tail h₂⟩

private theorem mem_avoidLassoSet_iff_exists_lasso (G : GenReachGame) :
    G ∈ AvoidLassoSet ↔
      ∃ (i : Fin G.numTargets) (L : G.Lasso G.start),
        ∀ j : Fin L.len, G.targets i (L.vert ⟨j.val, by omega⟩) = false := by
  constructor
  · rintro ⟨i, t, hs, hstem, hcyc⟩
    obtain ⟨m₁, f₁, hf₁0, hf₁e, hf₁⟩ := exists_walk_of_reflTransGen G i hstem
    obtain ⟨v₀, hv₀, hrest⟩ := transGen_head_reflTransGen hcyc
    obtain ⟨m₂, f₂, hf₂0, hf₂e, hf₂⟩ := exists_walk_of_reflTransGen G i hrest
    -- Build an infinite periodic path avoiding target `i` and extract a simple lasso
    let cLen := m₂ + 1
    have hcPos : 0 < cLen := Nat.succ_pos m₂
    let cycAt (r : ℕ) (hr : r < cLen) : Fin G.numVerts :=
      if h0 : r = 0 then t else f₂ ⟨r - 1, by omega⟩
    let π : ℕ → Fin G.numVerts := fun step =>
      if h : step < m₁ then f₁ ⟨step, by omega⟩
      else cycAt ((step - m₁) % cLen) (Nat.mod_lt _ hcPos)
    have hπ_avoid : ∀ step, G.targets i (π step) = false := by
      intro step
      dsimp only [π]
      split_ifs with h
      · by_cases h0 : step = 0
        · subst h0; rw [hf₁0]; exact hs
        · have hstep := (hf₁ (step - 1) (by omega)).2
          have heq : (⟨step - 1 + 1, by omega⟩ : Fin (m₁ + 1)) = ⟨step, by omega⟩ := by
            ext; dsimp; omega
          rwa [heq] at hstep
      · dsimp only [cycAt]
        split_ifs with hr0
        · by_cases hm1 : m₁ = 0
          · have hts : t = G.start := hf₁e.symm.trans (by subst hm1; exact hf₁0)
            rw [hts]; exact hs
          · have hstep := (hf₁ (m₁ - 1) (by omega)).2
            have heq : (⟨m₁ - 1 + 1, by omega⟩ : Fin (m₁ + 1)) = ⟨m₁, Nat.lt_succ_self m₁⟩ := by
              ext; dsimp; omega
            rw [heq, hf₁e] at hstep
            exact hstep
        · set r := (step - m₁) % cLen
          have hr_lt : r < cLen := Nat.mod_lt _ hcPos
          by_cases hr1 : r = 1
          · have heq : (⟨r - 1, by omega⟩ : Fin (m₂ + 1)) = ⟨0, Nat.zero_lt_succ m₂⟩ := by
              ext; dsimp; omega
            rw [heq, hf₂0]; exact hv₀.2
          · have hstep := (hf₂ (r - 2) (by omega)).2
            have heq : (⟨r - 2 + 1, by omega⟩ : Fin (m₂ + 1)) = ⟨r - 1, by omega⟩ := by
              ext; dsimp; omega
            rwa [heq] at hstep
    have hπ_path : G.IsPathFrom G.start π := by
      refine ⟨?_, fun step => ?_⟩
      · dsimp only [π]
        split_ifs with h
        · exact hf₁0
        · have hm1 : m₁ = 0 := by omega
          have h0 : (0 - m₁) % cLen = 0 := by simp [hm1]
          dsimp only [cycAt]
          simp only [h0, ↓reduceDIte]
          exact hf₁e.symm.trans (by subst hm1; exact hf₁0)
      · dsimp only [π]
        by_cases h1 : step + 1 < m₁
        · have h0 : step < m₁ := by omega
          simp only [h0, h1, ↓reduceDIte]
          exact (hf₁ step (by omega)).1
        · by_cases h0 : step < m₁
          · have hseq : step + 1 = m₁ := by omega
            have hmod0 : (step + 1 - m₁) % cLen = 0 := by simp [hseq]
            simp only [h0, h1, ↓reduceDIte, cycAt, hmod0]
            have hstep := (hf₁ step (by omega)).1
            have heq : (⟨step + 1, by omega⟩ : Fin (m₁ + 1)) = ⟨m₁, Nat.lt_succ_self m₁⟩ := by
              ext; dsimp; omega
            rwa [heq, hf₁e] at hstep
          · simp only [h0, h1, ↓reduceDIte]
            dsimp only [cycAt]
            set r := (step - m₁) % cLen
            have hr_lt : r < cLen := Nat.mod_lt _ hcPos
            have hsub : step + 1 - m₁ = (step - m₁) + 1 := by omega
            by_cases hwrap : r + 1 < cLen
            · have hnext : (step + 1 - m₁) % cLen = r + 1 := by
                rw [hsub, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < cLen by omega)]
                exact Nat.mod_eq_of_lt hwrap
              simp only [hnext, show r + 1 ≠ 0 by omega, ↓reduceDIte]
              by_cases hr0 : r = 0
              · have h0' : (step - m₁) % cLen = 0 := hr0
                simp only [h0', hr0, ↓reduceDIte]
                have heq : (⟨0 + 1 - 1, by omega⟩ : Fin (m₂ + 1)) = ⟨0, Nat.zero_lt_succ m₂⟩ := by
                  ext; simp
                rw [heq, hf₂0]; exact hv₀.1
              · have h0' : (step - m₁) % cLen ≠ 0 := hr0
                simp only [h0', ↓reduceDIte]
                have hstep := (hf₂ (r - 1) (by omega)).1
                have heq : (⟨r - 1 + 1, by omega⟩ : Fin (m₂ + 1)) = ⟨r + 1 - 1, by omega⟩ := by
                  ext; dsimp; omega
                rwa [heq] at hstep
            · have hreq : r + 1 = cLen := by omega
              have hnext : (step + 1 - m₁) % cLen = 0 := by
                rw [hsub, Nat.add_mod]
                by_cases hc1 : cLen = 1
                · simp [hc1, Nat.mod_one]
                · rw [Nat.mod_eq_of_lt (show 1 < cLen by omega)]
                  change (r + 1) % cLen = 0
                  rw [hreq, Nat.mod_self]
              simp only [hnext, ↓reduceDIte]
              by_cases hr0 : r = 0
              · have h0' : (step - m₁) % cLen = 0 := hr0
                simp only [h0', ↓reduceDIte]
                have hm2 : m₂ = 0 := by omega
                have hvt : v₀ = t := hf₂0.symm.trans (by subst hm2; exact hf₂e)
                exact hvt ▸ hv₀.1
              · have h0' : (step - m₁) % cLen ≠ 0 := hr0
                simp only [h0', ↓reduceDIte]
                have hm2_pos : 0 < m₂ := by omega
                have hstep := (hf₂ (m₂ - 1) (by omega)).1
                have heq1 : (⟨m₂ - 1, by omega⟩ : Fin (m₂ + 1)) = ⟨r - 1, by omega⟩ := by
                  ext; dsimp; omega
                have heq2 : (⟨m₂ - 1 + 1, by omega⟩ : Fin (m₂ + 1)) =
                    ⟨m₂, Nat.lt_succ_self m₂⟩ := by
                  ext; dsimp; omega
                rw [heq1, heq2, hf₂e] at hstep
                exact hstep
    obtain ⟨L, -, hsub⟩ := G.exists_simple_lasso_of_isPathFrom hπ_path
    refine ⟨i, L, fun j => ?_⟩
    obtain ⟨k, hk⟩ := (L.mem_range_unroll_iff (L.vert ⟨j.val, by omega⟩)).mpr ⟨j, rfl⟩
    obtain ⟨s, -, hs_eq⟩ := hsub k
    rw [← hk, hs_eq]
    exact hπ_avoid s
  · rintro ⟨i, L, havoid⟩
    have hlt := L.loopIdx_lt
    have havoid_all : ∀ j : Fin (L.len + 1), G.targets i (L.vert j) = false := by
      intro j
      by_cases hj : j.val < L.len
      · exact havoid ⟨j.val, hj⟩
      · have hjeq : j = ⟨L.len, Nat.lt_succ_self L.len⟩ :=
          Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hjeq, ← L.loop_eq]
        exact havoid ⟨L.loopIdx, hlt⟩
    let t := L.vert ⟨L.loopIdx, by omega⟩
    have hs : G.targets i G.start = false := by
      have h0 := havoid_all ⟨0, Nat.zero_lt_succ L.len⟩
      rwa [L.start_eq] at h0
    have hreach : ∀ k (hk : k ≤ L.loopIdx),
        Relation.ReflTransGen (AdjAvoid G i) G.start (L.vert ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; rw [L.start_eq]
      | succ k ih =>
        intro hk
        exact (ih (by omega)).tail ⟨L.step_adj k (by omega), havoid_all ⟨k + 1, by omega⟩⟩
    have hcyc_reach : ∀ d (hd : L.loopIdx + d ≤ L.len),
        Relation.ReflTransGen (AdjAvoid G i) t (L.vert ⟨L.loopIdx + d, by omega⟩) := by
      intro d
      induction d with
      | zero => intro _; exact .refl
      | succ d ih =>
        intro hd
        exact (ih (by omega)).tail
          ⟨L.step_adj (L.loopIdx + d) (by omega), havoid_all ⟨L.loopIdx + d + 1, by omega⟩⟩
    have hprev : Relation.ReflTransGen (AdjAvoid G i) t (L.vert ⟨L.len - 1, by omega⟩) := by
      have h := hcyc_reach (L.len - 1 - L.loopIdx) (by omega)
      have hidx : (⟨L.loopIdx + (L.len - 1 - L.loopIdx), by omega⟩ : Fin (L.len + 1)) =
          ⟨L.len - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hidx] at h
    have hclose : AdjAvoid G i (L.vert ⟨L.len - 1, by omega⟩) t := by
      have hstep := L.step_adj (L.len - 1) (by omega)
      have heq : (⟨L.len - 1 + 1, by omega⟩ : Fin (L.len + 1)) = ⟨L.len, Nat.lt_succ_self _⟩ := by
        ext; dsimp; omega
      rw [heq, ← L.loop_eq] at hstep
      exact ⟨hstep, havoid_all ⟨L.loopIdx, by omega⟩⟩
    exact ⟨i, t, hs, hreach L.loopIdx le_rfl,
      Relation.TransGen.tail'_iff.mpr ⟨_, hprev, hclose⟩⟩

/-- Adjacency predicate of `avoidLassoSTCON G` on natural-number vertex indices.
Vertices `0 .. M - 1` (`M = 2 * r * n * n`) encode `(i, t, p, u)` via
`((i * n + t) * 2 + p) * n + u`, `M` is the source, and `M + 1` is the sink. -/
private def avoidEntry (G : GenReachGame) (x y : ℕ) : Bool :=
  let n := G.numVerts
  let r := G.numTargets
  let M := 2 * r * n * n
  if x < M then
    if y < M then
      let xi := x / (2 * n * n)
      let xt := (x / (2 * n)) % n
      let xp := (x / n) % 2
      let xu := x % n
      let yi := y / (2 * n * n)
      let yt := (y / (2 * n)) % n
      let yp := (y / n) % 2
      let yv := y % n
      decide (xi = yi) && decide (xt = yt) &&
        (decide (xp = yp) || (decide (xp < yp) && decide (xu = xt))) &&
        G.adjBits.getD (xu * n + yv) false &&
        !(G.targetBits.getD (xi * n + yv) false)
    else if M < y then
      decide (0 < (x / n) % 2) && decide (x % n = (x / (2 * n)) % n)
    else false
  else if x = M then
    decide (y < M) && decide ((y / n) % 2 = 0) && decide (y % n = G.start.val) &&
      !(G.targetBits.getD ((y / (2 * n * n)) * n + G.start.val) false)
  else false

/-- `STCON` instance encoding the existence of an avoiding lasso in `G`. -/
def avoidLassoSTCON (G : GenReachGame) : STCONInstance where
  n := 2 * G.numTargets * G.numVerts * G.numVerts + 2
  adj a b := avoidEntry G a.val b.val
  s := ⟨2 * G.numTargets * G.numVerts * G.numVerts, by omega⟩
  t := ⟨2 * G.numTargets * G.numVerts * G.numVerts + 1, by omega⟩

/-- Encode `(i, t, p, u)` as a state vertex of `avoidLassoSTCON G`. -/
private def avoidState (G : GenReachGame) (i : Fin G.numTargets) (t : Fin G.numVerts)
    (p : Fin 2) (u : Fin G.numVerts) : Fin (avoidLassoSTCON G).n :=
  ⟨((i.val * G.numVerts + t.val) * 2 + p.val) * G.numVerts + u.val, by
    have hi := i.isLt
    have ht := t.isLt
    have hp := p.isLt
    have hu := u.isLt
    dsimp [avoidLassoSTCON]
    have h1 : i.val * G.numVerts + t.val < G.numTargets * G.numVerts := by
      calc i.val * G.numVerts + t.val < i.val * G.numVerts + G.numVerts :=
            Nat.add_lt_add_left ht _
        _ = (i.val + 1) * G.numVerts := by ring
        _ ≤ G.numTargets * G.numVerts := Nat.mul_le_mul_right _ hi
    have h2 : (i.val * G.numVerts + t.val) * 2 + p.val < 2 * G.numTargets * G.numVerts := by
      nlinarith
    have h3 : ((i.val * G.numVerts + t.val) * 2 + p.val) * G.numVerts + u.val <
        2 * G.numTargets * G.numVerts * G.numVerts := by
      calc ((i.val * G.numVerts + t.val) * 2 + p.val) * G.numVerts + u.val
          < ((i.val * G.numVerts + t.val) * 2 + p.val) * G.numVerts + G.numVerts :=
            Nat.add_lt_add_left hu _
        _ = (((i.val * G.numVerts + t.val) * 2 + p.val) + 1) * G.numVerts := by ring
        _ ≤ (2 * G.numTargets * G.numVerts) * G.numVerts := Nat.mul_le_mul_right _ h2
    omega⟩

private theorem avoidState_decode (G : GenReachGame) (i : Fin G.numTargets) (t : Fin G.numVerts)
    (p : Fin 2) (u : Fin G.numVerts) :
    let x := (avoidState G i t p u).val
    let n := G.numVerts
    x < 2 * G.numTargets * n * n ∧
    x % n = u.val ∧
    (x / n) % 2 = p.val ∧
    (x / (2 * n)) % n = t.val ∧
    x / (2 * n * n) = i.val := by
  have hn : 0 < G.numVerts := Fin.pos G.start
  have hi := i.isLt
  have ht := t.isLt
  have hp := p.isLt
  have hu := u.isLt
  let q := (i.val * G.numVerts + t.val) * 2 + p.val
  let x := q * G.numVerts + u.val
  have hx_lt : x < 2 * G.numTargets * G.numVerts * G.numVerts := by
    have h1 : i.val * G.numVerts + t.val < G.numTargets * G.numVerts := by
      calc i.val * G.numVerts + t.val < i.val * G.numVerts + G.numVerts :=
            Nat.add_lt_add_left ht _
        _ = (i.val + 1) * G.numVerts := by ring
        _ ≤ G.numTargets * G.numVerts := Nat.mul_le_mul_right _ hi
    have h2 : q < 2 * G.numTargets * G.numVerts := by dsimp [q]; nlinarith
    calc q * G.numVerts + u.val < q * G.numVerts + G.numVerts := Nat.add_lt_add_left hu _
      _ = (q + 1) * G.numVerts := by ring
      _ ≤ (2 * G.numTargets * G.numVerts) * G.numVerts := Nat.mul_le_mul_right _ h2
  have hmod : x % G.numVerts = u.val := by
    rw [show x = u.val + G.numVerts * q by dsimp [x]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hdiv : x / G.numVerts = q := by
    rw [show x = u.val + G.numVerts * q by dsimp [x]; ring,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hu, Nat.zero_add]
  have hp_eq : (x / G.numVerts) % 2 = p.val := by
    rw [hdiv, show q = p.val + 2 * (i.val * G.numVerts + t.val) by dsimp [q]; ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  have hdiv2n : x / (2 * G.numVerts) = i.val * G.numVerts + t.val := by
    rw [show 2 * G.numVerts = G.numVerts * 2 by ring, ← Nat.div_div_eq_div_mul, hdiv,
      show q = p.val + 2 * (i.val * G.numVerts + t.val) by dsimp [q]; ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]
  have ht_eq : (x / (2 * G.numVerts)) % G.numVerts = t.val := by
    rw [hdiv2n, show i.val * G.numVerts + t.val = t.val + G.numVerts * i.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hi_eq : x / (2 * G.numVerts * G.numVerts) = i.val := by
    rw [← Nat.div_div_eq_div_mul, hdiv2n,
      show i.val * G.numVerts + t.val = t.val + G.numVerts * i.val by ring,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ht, Nat.zero_add]
  exact ⟨hx_lt, hmod, hp_eq, ht_eq, hi_eq⟩

/-- Semantic equivalence: `avoidLassoSTCON G ∈ STCON ↔ G ∈ AvoidLassoSet`. -/
private theorem avoidLassoSTCON_mem_avoidLassoSet_iff (G : GenReachGame) :
    avoidLassoSTCON G ∈ STCON ↔ G ∈ AvoidLassoSet := by
  have hn : 0 < G.numVerts := Fin.pos G.start
  let M := 2 * G.numTargets * G.numVerts * G.numVerts
  constructor
  · intro hpath
    let Inv (v : Fin (avoidLassoSTCON G).n) : Prop :=
      v.val = M ∨
      (v.val < M ∧
        ∃ (hi : v.val / (2 * G.numVerts * G.numVerts) < G.numTargets)
          (ht : (v.val / (2 * G.numVerts)) % G.numVerts < G.numVerts)
          (hu : v.val % G.numVerts < G.numVerts),
          let i : Fin G.numTargets := ⟨v.val / (2 * G.numVerts * G.numVerts), hi⟩
          let t : Fin G.numVerts := ⟨(v.val / (2 * G.numVerts)) % G.numVerts, ht⟩
          let u : Fin G.numVerts := ⟨v.val % G.numVerts, hu⟩
          G.targets i G.start = false ∧
          if (v.val / G.numVerts) % 2 = 0 then
            Relation.ReflTransGen (AdjAvoid G i) G.start u
          else
            Relation.ReflTransGen (AdjAvoid G i) G.start t ∧
            Relation.TransGen (AdjAvoid G i) t u) ∨
      (v.val = M + 1 ∧ G ∈ AvoidLassoSet)
    have hInv : ∀ v, Relation.ReflTransGen (avoidLassoSTCON G).Adj (avoidLassoSTCON G).s v →
        Inv v := by
      intro v hv
      induction hv with
      | refl => exact Or.inl rfl
      | @tail x y _ hxy ih =>
        have hxy' : avoidEntry G x.val y.val = true := hxy
        rcases ih with hxM | ⟨hxlt, hxi, hxt, hxu, hs0, hst⟩ | ⟨hxSnk, _⟩
        · simp only [avoidEntry, hxM, lt_irrefl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', M] at hxy'
          obtain ⟨⟨⟨hylt, hyp0⟩, hys⟩, htar⟩ := hxy'
          have hyi : y.val / (2 * G.numVerts * G.numVerts) < G.numTargets := by
            refine Nat.div_lt_of_lt_mul ?_
            have : 2 * G.numVerts * G.numVerts * G.numTargets =
                2 * G.numTargets * G.numVerts * G.numVerts := by ring
            omega
          have hyt : (y.val / (2 * G.numVerts)) % G.numVerts < G.numVerts := Nat.mod_lt _ hn
          have hyu : y.val % G.numVerts < G.numVerts := Nat.mod_lt _ hn
          have htar' : G.targets ⟨y.val / (2 * G.numVerts * G.numVerts), hyi⟩ G.start = false := by
            have := G.getD_targetBits ⟨y.val / (2 * G.numVerts * G.numVerts), hyi⟩ G.start
            rwa [this] at htar
          refine Or.inr (Or.inl ⟨hylt, hyi, hyt, hyu, htar', ?_⟩)
          simp only [hyp0, ↓reduceIte]
          have hu_eq : (⟨y.val % G.numVerts, hyu⟩ : Fin G.numVerts) = G.start := Fin.ext hys
          rw [hu_eq]
        · simp only [avoidEntry, hxlt, ↓reduceIte, M] at hxy'
          split_ifs at hxy' with hylt hygt
          · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hxy'
            obtain ⟨⟨⟨⟨hi_eq, ht_eq⟩, hphase⟩, hadj⟩, htar⟩ := hxy'
            have hyi : y.val / (2 * G.numVerts * G.numVerts) < G.numTargets := by omega
            have hyt : (y.val / (2 * G.numVerts)) % G.numVerts < G.numVerts := Nat.mod_lt _ hn
            have hyu : y.val % G.numVerts < G.numVerts := Nat.mod_lt _ hn
            have hi_fin : (⟨y.val / (2 * G.numVerts * G.numVerts), hyi⟩ : Fin G.numTargets) =
                ⟨x.val / (2 * G.numVerts * G.numVerts), hxi⟩ := Fin.ext hi_eq.symm
            have ht_fin : (⟨(y.val / (2 * G.numVerts)) % G.numVerts, hyt⟩ : Fin G.numVerts) =
                ⟨(x.val / (2 * G.numVerts)) % G.numVerts, hxt⟩ := Fin.ext ht_eq.symm
            have hadj' : G.adj ⟨x.val % G.numVerts, hxu⟩ ⟨y.val % G.numVerts, hyu⟩ = true := by
              have := G.getD_adjBits ⟨x.val % G.numVerts, hxu⟩ ⟨y.val % G.numVerts, hyu⟩
              rwa [this] at hadj
            have htar' : G.targets ⟨x.val / (2 * G.numVerts * G.numVerts), hxi⟩
                ⟨y.val % G.numVerts, hyu⟩ = false := by
              have := G.getD_targetBits ⟨x.val / (2 * G.numVerts * G.numVerts), hxi⟩
                ⟨y.val % G.numVerts, hyu⟩
              rwa [this] at htar
            have hedge : AdjAvoid G ⟨x.val / (2 * G.numVerts * G.numVerts), hxi⟩
                ⟨x.val % G.numVerts, hxu⟩ ⟨y.val % G.numVerts, hyu⟩ := ⟨hadj', htar'⟩
            refine Or.inr (Or.inl ⟨hylt, hyi, hyt, hyu, by rwa [hi_fin], ?_⟩)
            rw [hi_fin, ht_fin]
            have hxp2 : (x.val / G.numVerts) % 2 < 2 := Nat.mod_lt _ (by omega)
            have hyp2 : (y.val / G.numVerts) % 2 < 2 := Nat.mod_lt _ (by omega)
            rcases hphase with hp_eq | ⟨hp_lt, hxu_eq⟩
            · by_cases hx0 : (x.val / G.numVerts) % 2 = 0
              · have hy0 : (y.val / G.numVerts) % 2 = 0 := by omega
                simp only [hx0, ↓reduceIte] at hst
                simp only [hy0, ↓reduceIte]
                exact hst.tail hedge
              · have hy0 : (y.val / G.numVerts) % 2 ≠ 0 := by omega
                simp only [hx0, ↓reduceIte] at hst
                simp only [hy0, ↓reduceIte]
                exact ⟨hst.1, hst.2.tail hedge⟩
            · have hx0 : (x.val / G.numVerts) % 2 = 0 := by omega
              have hy0 : (y.val / G.numVerts) % 2 ≠ 0 := by omega
              simp only [hx0, ↓reduceIte] at hst
              simp only [hy0, ↓reduceIte]
              have hu_eq : (⟨x.val % G.numVerts, hxu⟩ : Fin G.numVerts) =
                  ⟨(x.val / (2 * G.numVerts)) % G.numVerts, hxt⟩ := Fin.ext hxu_eq
              rw [hu_eq] at hst hedge
              exact ⟨hst, .single hedge⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy'
            obtain ⟨hxp_pos, hxu_eq⟩ := hxy'
            have hxp_ne0 : (x.val / G.numVerts) % 2 ≠ 0 := by omega
            simp only [hxp_ne0, ↓reduceIte] at hst
            have hu_eq : (⟨x.val % G.numVerts, hxu⟩ : Fin G.numVerts) =
                ⟨(x.val / (2 * G.numVerts)) % G.numVerts, hxt⟩ := Fin.ext hxu_eq
            rw [hu_eq] at hst
            have hy_eq : y.val = M + 1 := by
              have := y.isLt; dsimp [avoidLassoSTCON, M] at this ⊢; omega
            exact Or.inr (Or.inr ⟨hy_eq, ⟨⟨x.val / (2 * G.numVerts * G.numVerts), hxi⟩,
              ⟨(x.val / (2 * G.numVerts)) % G.numVerts, hxt⟩, hs0, hst.1, hst.2⟩⟩)
        · simp only [avoidEntry, hxSnk, M,
            show ¬ 2 * G.numTargets * G.numVerts * G.numVerts + 1 <
              2 * G.numTargets * G.numVerts * G.numVerts by omega,
            show ¬ 2 * G.numTargets * G.numVerts * G.numVerts + 1 =
              2 * G.numTargets * G.numVerts * G.numVerts by omega,
            ↓reduceIte, Bool.false_eq_true] at hxy'
    have hfin := hInv (avoidLassoSTCON G).t hpath
    rcases hfin with hM | ⟨hlt, -⟩ | ⟨-, hmem⟩
    · dsimp [avoidLassoSTCON, M] at hM; omega
    · dsimp [avoidLassoSTCON, M] at hlt; omega
    · exact hmem
  · rintro ⟨i, t, hs, hstem, hcyc⟩
    have hstep0 : (avoidLassoSTCON G).Adj (avoidLassoSTCON G).s (avoidState G i t 0 G.start) := by
      obtain ⟨hlt, hmod, hp, _, hi⟩ := avoidState_decode G i t 0 G.start
      change avoidEntry G M (avoidState G i t 0 G.start).val = true
      simp only [avoidEntry, M, lt_irrefl, ↓reduceIte, hlt, decide_true, hp, Fin.val_zero, hmod,
        hi, Bool.true_and, Bool.not_eq_true']
      rw [G.getD_targetBits i G.start]
      exact hs
    have hlift : ∀ (p : Fin 2) {u v : Fin G.numVerts},
        Relation.ReflTransGen (AdjAvoid G i) u v →
        Relation.ReflTransGen (avoidLassoSTCON G).Adj
          (avoidState G i t p u) (avoidState G i t p v) := by
      intro p u v h
      induction h with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        refine ih.tail ?_
        obtain ⟨hx_lt, hxu, hxp, hxt, hxi⟩ := avoidState_decode G i t p a
        obtain ⟨hy_lt, hyv, hyp, hyt, hyi⟩ := avoidState_decode G i t p b
        change avoidEntry G (avoidState G i t p a).val (avoidState G i t p b).val = true
        simp only [avoidEntry, hx_lt, hy_lt, ↓reduceIte, hxi, hyi, hxt, hyt, hxp, hyp, hxu, hyv,
          decide_true, Bool.true_or, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨by rw [G.getD_adjBits a b]; exact hab.1,
          by rw [G.getD_targetBits i b]; exact hab.2⟩
    obtain ⟨v₀, hv₀, hrest⟩ := transGen_head_reflTransGen hcyc
    have hcross : (avoidLassoSTCON G).Adj (avoidState G i t 0 t) (avoidState G i t 1 v₀) := by
      obtain ⟨hx_lt, hxu, hxp, hxt, hxi⟩ := avoidState_decode G i t 0 t
      obtain ⟨hy_lt, hyv, hyp, hyt, hyi⟩ := avoidState_decode G i t 1 v₀
      change avoidEntry G (avoidState G i t 0 t).val (avoidState G i t 1 v₀).val = true
      simp only [avoidEntry, hx_lt, hy_lt, ↓reduceIte, hxi, hyi, hxt, hyt, hxp, hyp, hxu, hyv,
        Fin.val_zero, Fin.val_one, Nat.zero_lt_one, decide_true, Bool.true_and, Bool.or_true,
        Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨by rw [G.getD_adjBits t v₀]; exact hv₀.1,
        by rw [G.getD_targetBits i v₀]; exact hv₀.2⟩
    have hsnk : (avoidLassoSTCON G).Adj (avoidState G i t 1 t) (avoidLassoSTCON G).t := by
      obtain ⟨hx_lt, hxu, hxp, hxt, _⟩ := avoidState_decode G i t 1 t
      change avoidEntry G (avoidState G i t 1 t).val (M + 1) = true
      simp only [avoidEntry, M, hx_lt, ↓reduceIte,
        show ¬ 2 * G.numTargets * G.numVerts * G.numVerts + 1 <
          2 * G.numTargets * G.numVerts * G.numVerts by omega,
        show 2 * G.numTargets * G.numVerts * G.numVerts <
          2 * G.numTargets * G.numVerts * G.numVerts + 1 by omega,
        hxp, hxu, hxt, Fin.val_one, Nat.zero_lt_one, decide_true, Bool.true_and]
    exact (((Relation.ReflTransGen.single hstep0).trans
      (hlift 0 hstem)).tail hcross).trans ((hlift 1 hrest).tail hsnk)

/-- Semantic equivalence: `avoidLassoSTCON G ∈ STCON` iff `G` has a lasso from `G.start`
avoiding some target set. -/
theorem avoidLassoSTCON_mem_iff (G : GenReachGame) :
    avoidLassoSTCON G ∈ STCON ↔
      ∃ (i : Fin G.numTargets) (L : G.Lasso G.start),
        ∀ j : Fin L.len, G.targets i (L.vert ⟨j.val, by omega⟩) = false :=
  (avoidLassoSTCON_mem_avoidLassoSet_iff G).trans (mem_avoidLassoSet_iff_exists_lasso G)

/-! #### Logspace transducer for `avoidLassoSTCON` -/

private def avoidTwoN : Expr := mul (const 2) (reg 0)
private def avoidTwoNN : Expr := mul avoidTwoN (reg 0)
private def avoidXi : Expr := div (reg 4) avoidTwoNN
private def avoidXt : Expr := mod (div (reg 4) avoidTwoN) (reg 0)
private def avoidXp : Expr := mod (div (reg 4) (reg 0)) (const 2)
private def avoidXu : Expr := mod (reg 4) (reg 0)
private def avoidYi : Expr := div (reg 5) avoidTwoNN
private def avoidYt : Expr := mod (div (reg 5) avoidTwoN) (reg 0)
private def avoidYp : Expr := mod (div (reg 5) (reg 0)) (const 2)
private def avoidYv : Expr := mod (reg 5) (reg 0)

/-- Deterministic logspace counter program writing `(avoidLassoSTCON G).encode`.
Registers: `[n, s, r, M, x, y]`, where `M = 2 * r * n * n`. -/
private def avoidWriter : CounterProgram where
  code := List.flatten [
    STCONInstance.headerCode 0,
    [assign 3 (mul (mul (mul (const 2) (reg 2)) (reg 0)) (reg 0)) 7],
    forCode 7 4 (add (reg 3) (const 2)) 10 11, [emit true 9, emit false 12],
    forCode 12 4 (reg 3) 15 16, [emit true 14, emit false 17],
    forCode 17 4 (add (reg 3) (const 1)) 20 21, [emit true 19, emit false 22],
    forCode 22 4 (add (reg 3) (const 2)) 25 52,
    forCode 25 5 (add (reg 3) (const 2)) 28 24,
    [lt (reg 4) (reg 3) 35 29,
     lt (reg 3) (reg 4) 50 30,
     lt (reg 5) (reg 3) 31 50,
     lt (const 0) avoidYp 50 32,
     lt avoidYv (reg 1) 50 33,
     lt (reg 1) avoidYv 50 34,
     read (add gameTargBaseExpr (add (mul avoidYi (reg 0)) (reg 1))) 50 51 50,
     lt (reg 5) (reg 3) 40 36,
     lt (reg 3) (reg 5) 37 50,
     lt (const 0) avoidXp 38 50,
     lt avoidXu avoidXt 50 39,
     lt avoidXt avoidXu 50 51,
     lt avoidXi avoidYi 50 41,
     lt avoidYi avoidXi 50 42,
     lt avoidXt avoidYt 50 43,
     lt avoidYt avoidXt 50 44,
     lt avoidXp avoidYp 46 45,
     lt avoidYp avoidXp 50 48,
     lt avoidXu avoidXt 50 47,
     lt avoidXt avoidXu 50 48,
     read (add gameBodyOffExpr (add (mul avoidXu (reg 0)) avoidYv)) 49 50 50,
     read (add gameTargBaseExpr (add (mul avoidXi (reg 0)) avoidYv)) 50 51 50,
     emit false 27,
     emit true 27,
     halt []]]
  registers := 6

private theorem reachesOut_avoidEntry (G : GenReachGame) {B x y : ℕ}
    (hBn : G.numVerts ≤ B) (hBr : G.numTargets ≤ B)
    (hBM : 2 * G.numTargets * G.numVerts * G.numVerts + 2 ≤ B)
    (hx : x < 2 * G.numTargets * G.numVerts * G.numVerts + 2)
    (hy : y < 2 * G.numTargets * G.numVerts * G.numVerts + 2) :
    avoidWriter.ReachesOut G.encode (avoidWriter.Active B)
      (28, [G.numVerts, G.start.val, G.numTargets,
        2 * G.numTargets * G.numVerts * G.numVerts, x, y])
      (27, [G.numVerts, G.start.val, G.numTargets,
        2 * G.numTargets * G.numVerts * G.numVerts, x, y])
      [avoidEntry G x y] := by
  have hn : 0 < G.numVerts := Fin.pos G.start
  have hs := G.start.isLt
  set M := 2 * G.numTargets * G.numVerts * G.numVerts
  set rs := [G.numVerts, G.start.val, G.numTargets, M, x, y]
  have hb : ∀ z ∈ rs, z ≤ B := by
    intro z hz
    simp only [rs, M, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hEmF : avoidWriter.ReachesOut G.encode (avoidWriter.Active B) (50, rs) (27, rs) [false] :=
    ReachesOut.emit (show avoidWriter.instr 50 = _ from rfl) hb (ReachesOut.refl _)
  have hEmT : avoidWriter.ReachesOut G.encode (avoidWriter.Active B) (51, rs) (27, rs) [true] :=
    ReachesOut.emit (show avoidWriter.instr 51 = _ from rfl) hb (ReachesOut.refl _)
  refine ReachesOut.lt (show avoidWriter.instr 28 = _ from rfl) hb ?_
  simp only [eval_reg, rs, List.getD_cons_zero, List.getD_cons_succ]
  by_cases hxM : x < M
  · simp only [hxM, ↓reduceIte]
    refine ReachesOut.lt (show avoidWriter.instr 35 = _ from rfl) hb ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hyM : y < M
    · simp only [hyM, ↓reduceIte]
      have hxi_lt : x / (2 * G.numVerts * G.numVerts) < G.numTargets := by
        refine Nat.div_lt_of_lt_mul ?_
        have : 2 * G.numVerts * G.numVerts * G.numTargets = M := by dsimp [M]; ring
        omega
      have hxu_lt : x % G.numVerts < G.numVerts := Nat.mod_lt _ hn
      have hyv_lt : y % G.numVerts < G.numVerts := Nat.mod_lt _ hn
      have h40 := reachesOut_eq_branch (P := avoidWriter) (w := G.encode) (B := B)
        (l := 40) (neq := 50) (eq := 42) (e₁ := avoidXi) (e₂ := avoidYi) rfl rfl hb
      have h42 := reachesOut_eq_branch (P := avoidWriter) (w := G.encode) (B := B)
        (l := 42) (neq := 50) (eq := 44) (e₁ := avoidXt) (e₂ := avoidYt) rfl rfl hb
      have h46 := reachesOut_eq_branch (P := avoidWriter) (w := G.encode) (B := B)
        (l := 46) (neq := 50) (eq := 48) (e₁ := avoidXu) (e₂ := avoidXt) rfl rfl hb
      simp only [avoidXi, avoidYi, avoidXt, avoidYt, avoidXu, avoidTwoNN, avoidTwoN,
        eval_div, eval_mod, eval_mul, eval_const, eval_reg, rs,
        List.getD_cons_zero, List.getD_cons_succ] at h40 h42 h46
      have h48 : avoidWriter.ReachesOut G.encode (avoidWriter.Active B) (48, rs) (27, rs)
          [G.adjBits.getD (x % G.numVerts * G.numVerts + y % G.numVerts) false &&
            !(G.targetBits.getD
              (x / (2 * G.numVerts * G.numVerts) * G.numVerts + y % G.numVerts) false)] := by
        refine ReachesOut.read (show avoidWriter.instr 48 = _ from rfl) hb ?_
        have hadj_pos : (add gameBodyOffExpr (add (mul avoidXu (reg 0)) avoidYv)).eval rs =
            G.bodyOffset + (x % G.numVerts * G.numVerts + y % G.numVerts) := by
          simp [gameBodyOffExpr, avoidXu, avoidYv, GenReachGame.bodyOffset_eq, rs]
        rw [hadj_pos, G.getElem?_encode_adj hxu_lt hyv_lt,
          G.getD_adjBits ⟨x % G.numVerts, hxu_lt⟩ ⟨y % G.numVerts, hyv_lt⟩]
        cases hadj : G.adj ⟨x % G.numVerts, hxu_lt⟩ ⟨y % G.numVerts, hyv_lt⟩
        · simpa [readLabel] using hEmF
        · refine ReachesOut.read (show avoidWriter.instr 49 = _ from rfl) hb ?_
          have htar_pos : (add gameTargBaseExpr (add (mul avoidXi (reg 0)) avoidYv)).eval rs =
              G.bodyOffset + G.numVerts * G.numVerts + G.numVerts +
                (x / (2 * G.numVerts * G.numVerts) * G.numVerts + y % G.numVerts) := by
            simp [gameTargBaseExpr, gameBodyOffExpr, avoidXi, avoidYv, avoidTwoNN, avoidTwoN,
              GenReachGame.bodyOffset_eq, rs]
          rw [htar_pos, G.getElem?_encode_target hxi_lt hyv_lt,
            G.getD_targetBits ⟨x / (2 * G.numVerts * G.numVerts), hxi_lt⟩
              ⟨y % G.numVerts, hyv_lt⟩]
          cases htar : G.targets ⟨x / (2 * G.numVerts * G.numVerts), hxi_lt⟩
              ⟨y % G.numVerts, hyv_lt⟩
          · simpa [readLabel] using hEmT
          · simpa [readLabel] using hEmF
      by_cases hi : x / (2 * G.numVerts * G.numVerts) = y / (2 * G.numVerts * G.numVerts)
      · rw [ite_eq_left hi] at h40
        refine h40.trans ?_
        by_cases ht : (x / (2 * G.numVerts)) % G.numVerts = (y / (2 * G.numVerts)) % G.numVerts
        · rw [ite_eq_left ht] at h42
          refine h42.trans (ReachesOut.lt (show avoidWriter.instr 44 = _ from rfl) hb ?_)
          simp only [avoidXp, avoidYp, eval_mod, eval_div, eval_reg, eval_const,
            List.getD_cons_zero, List.getD_cons_succ]
          by_cases hplt : (x / G.numVerts) % 2 < (y / G.numVerts) % 2
          · simp only [hplt, ↓reduceIte]
            by_cases hu : x % G.numVerts = (x / (2 * G.numVerts)) % G.numVerts
            · rw [ite_eq_left hu] at h46
              exact (h46.trans h48).of_eq (by simp [avoidEntry, M, hxM, hyM, hi, ht, hplt, hu])
            · rw [ite_eq_right hu] at h46
              have hne : (x / G.numVerts) % 2 ≠ (y / G.numVerts) % 2 := by omega
              exact (h46.trans hEmF).of_eq (by simp [avoidEntry, M, hxM, hyM, hi, hplt, hu, hne])
          · simp only [hplt, ↓reduceIte]
            refine ReachesOut.lt (show avoidWriter.instr 45 = _ from rfl) hb ?_
            simp only [avoidXp, avoidYp, eval_mod, eval_div, eval_reg, eval_const,
              List.getD_cons_zero, List.getD_cons_succ]
            by_cases hpgt : (y / G.numVerts) % 2 < (x / G.numVerts) % 2
            · have hne : (x / G.numVerts) % 2 ≠ (y / G.numVerts) % 2 := by omega
              simp only [hpgt, ↓reduceIte]
              exact hEmF.of_eq (by simp [avoidEntry, M, hxM, hyM, hi, ht, hplt, hne])
            · have hpeq : (x / G.numVerts) % 2 = (y / G.numVerts) % 2 := by omega
              simp only [hpgt, ↓reduceIte]
              exact h48.of_eq (by simp [avoidEntry, M, hxM, hyM, hi, ht, hpeq])
        · rw [ite_eq_right ht] at h42
          exact (h42.trans hEmF).of_eq (by simp [avoidEntry, M, hxM, hyM, hi, ht])
      · rw [ite_eq_right hi] at h40
        exact (h40.trans hEmF).of_eq (by simp [avoidEntry, M, hxM, hyM, hi])
    · simp only [hyM, ↓reduceIte]
      refine ReachesOut.lt (show avoidWriter.instr 36 = _ from rfl) hb ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hygt : M < y
      · simp only [hygt, ↓reduceIte]
        refine ReachesOut.lt (show avoidWriter.instr 37 = _ from rfl) hb ?_
        simp only [avoidXp, eval_const, eval_mod, eval_div, eval_reg,
          List.getD_cons_zero, List.getD_cons_succ]
        by_cases hp : 0 < (x / G.numVerts) % 2
        · simp only [hp, ↓reduceIte]
          have h38 := reachesOut_eq_branch (P := avoidWriter) (w := G.encode) (B := B)
            (l := 38) (neq := 50) (eq := 51) (e₁ := avoidXu) (e₂ := avoidXt) rfl rfl hb
          simp only [avoidXu, avoidXt, avoidTwoN, eval_mod, eval_div, eval_mul, eval_const,
            eval_reg, rs, List.getD_cons_zero, List.getD_cons_succ] at h38
          by_cases hu : x % G.numVerts = (x / (2 * G.numVerts)) % G.numVerts
          · rw [ite_eq_left hu] at h38
            exact (h38.trans hEmT).of_eq (by simp [avoidEntry, M, hxM, hyM, hygt, hp, hu])
          · rw [ite_eq_right hu] at h38
            exact (h38.trans hEmF).of_eq (by simp [avoidEntry, M, hxM, hyM, hygt, hp, hu])
        · simp only [hp, ↓reduceIte]
          exact hEmF.of_eq (by simp [avoidEntry, M, hxM, hyM, hygt, hp])
      · simp only [hygt, ↓reduceIte]
        exact hEmF.of_eq (by simp [avoidEntry, M, hxM, hyM, hygt])
  · simp only [hxM, ↓reduceIte]
    refine ReachesOut.lt (show avoidWriter.instr 29 = _ from rfl) hb ?_
    simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hxgt : M < x
    · simp only [hxgt, ↓reduceIte]
      have hxne : x ≠ M := by omega
      exact hEmF.of_eq (by simp [avoidEntry, M, hxM, hxne])
    · have hxeq : x = M := by omega
      simp only [hxgt, ↓reduceIte]
      refine ReachesOut.lt (show avoidWriter.instr 30 = _ from rfl) hb ?_
      simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hyM : y < M
      · simp only [hyM, ↓reduceIte]
        have hyi_lt : y / (2 * G.numVerts * G.numVerts) < G.numTargets := by
          refine Nat.div_lt_of_lt_mul ?_
          have : 2 * G.numVerts * G.numVerts * G.numTargets = M := by dsimp [M]; ring
          omega
        refine ReachesOut.lt (show avoidWriter.instr 31 = _ from rfl) hb ?_
        simp only [avoidYp, eval_const, eval_mod, eval_div, eval_reg,
          List.getD_cons_zero, List.getD_cons_succ]
        by_cases hyp_pos : 0 < (y / G.numVerts) % 2
        · have hyp_ne0 : (y / G.numVerts) % 2 ≠ 0 := by omega
          simp only [hyp_pos, ↓reduceIte]
          exact hEmF.of_eq (by simp [avoidEntry, M, hxeq, hyM, hyp_ne0])
        · have hyp0 : (y / G.numVerts) % 2 = 0 := by omega
          simp only [hyp_pos, ↓reduceIte]
          have h32 := reachesOut_eq_branch (P := avoidWriter) (w := G.encode) (B := B)
            (l := 32) (neq := 50) (eq := 34) (e₁ := avoidYv) (e₂ := reg 1) rfl rfl hb
          simp only [avoidYv, eval_mod, eval_reg, rs,
            List.getD_cons_zero, List.getD_cons_succ] at h32
          by_cases hys : y % G.numVerts = G.start.val
          · rw [ite_eq_left hys] at h32
            refine h32.trans (ReachesOut.read (show avoidWriter.instr 34 = _ from rfl) hb ?_)
            have htar_pos : (add gameTargBaseExpr (add (mul avoidYi (reg 0)) (reg 1))).eval rs =
                G.bodyOffset + G.numVerts * G.numVerts + G.numVerts +
                  (y / (2 * G.numVerts * G.numVerts) * G.numVerts + G.start.val) := by
              simp [gameTargBaseExpr, gameBodyOffExpr, avoidYi, avoidTwoNN, avoidTwoN,
                GenReachGame.bodyOffset_eq, rs]
            rw [htar_pos, G.getElem?_encode_target hyi_lt hs]
            have hget : G.targetBits.getD
                (y / (2 * G.numVerts * G.numVerts) * G.numVerts + G.start.val) false =
                G.targets ⟨y / (2 * G.numVerts * G.numVerts), hyi_lt⟩ G.start :=
              G.getD_targetBits ⟨y / (2 * G.numVerts * G.numVerts), hyi_lt⟩ G.start
            cases htar : G.targets ⟨y / (2 * G.numVerts * G.numVerts), hyi_lt⟩ G.start
            · simpa [readLabel] using hEmT.of_eq (by
                simp only [avoidEntry, M, hxeq, lt_irrefl, ↓reduceIte, hyM, hyp0, hys,
                  decide_true, Bool.true_and, hget, htar, Bool.not_false])
            · simpa [readLabel] using hEmF.of_eq (by
                simp only [avoidEntry, M, hxeq, lt_irrefl, ↓reduceIte, hyM, hyp0, hys,
                  decide_true, Bool.true_and, hget, htar, Bool.not_true])
          · rw [ite_eq_right hys] at h32
            exact (h32.trans hEmF).of_eq (by simp [avoidEntry, M, hxeq, hyM, hyp0, hys])
      · simp only [hyM, ↓reduceIte]
        exact hEmF.of_eq (by simp [avoidEntry, M, hxeq, hyM])

/-- `avoidLassoSTCON` is computable in logarithmic space. -/
theorem computableInLogSpace_avoidLassoSTCON :
    ComputableInLogSpace avoidLassoSTCON encGame encSTCON := by
  refine avoidWriter.computableInLogSpace_of_reachesOut 3 fun G => ?_
  simp only [encGame_apply]
  set B := (G.encode.length + 1) ^ 3
  let M := 2 * G.numTargets * G.numVerts * G.numVerts
  let N := M + 2
  have hlen := G.length_encode
  have hn : 0 < G.numVerts := Fin.pos G.start
  have hs := G.start.isLt
  have hBn : G.numVerts ≤ B := by
    have : G.numVerts ≤ G.encode.length + 1 := by omega
    calc G.numVerts ≤ G.encode.length + 1 := this
      _ ≤ (G.encode.length + 1) ^ 3 := Nat.le_self_pow (by omega) _
  have hBr : G.numTargets ≤ B := by
    have : G.numTargets ≤ G.encode.length + 1 := by omega
    calc G.numTargets ≤ G.encode.length + 1 := this
      _ ≤ (G.encode.length + 1) ^ 3 := Nat.le_self_pow (by omega) _
  have hBM : N ≤ B := by
    have hL : 6 ≤ G.encode.length := by nlinarith
    have hrn : G.numTargets * G.numVerts ≤ G.encode.length := by omega
    have hnn : G.numVerts ≤ G.encode.length := by omega
    have hM_le : M ≤ 2 * G.encode.length * G.encode.length := by
      have h1 : G.numTargets * G.numVerts * G.numVerts ≤ G.encode.length * G.encode.length :=
        Nat.mul_le_mul hrn hnn
      have h2 : M = 2 * (G.numTargets * G.numVerts * G.numVerts) := by dsimp [M]; ring
      nlinarith
    have hpow : (G.encode.length + 1) ^ 3 =
        G.encode.length ^ 3 + 3 * G.encode.length ^ 2 + 3 * G.encode.length + 1 := by ring
    dsimp [N, B]
    nlinarith
  have hreg : ∀ {x y : ℕ}, x ≤ N → y ≤ N →
      ∀ z ∈ [G.numVerts, G.start.val, G.numTargets, M, x, y], z ≤ B := by
    intro x y hx hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hhdr := reachesOut_gameHeader G (P := avoidWriter) (B := B) (b := 0)
    (codeAt_of_prefix ⟨_, rfl⟩) hBn hBr (rest := [0, 0, 0]) (by simp)
  have hsetM : avoidWriter.ReachesOut G.encode (avoidWriter.Active B)
      (6, [G.numVerts, G.start.val, G.numTargets, 0, 0, 0])
      (7, [G.numVerts, G.start.val, G.numTargets, M, 0, 0]) [] := by
    refine ReachesOut.assign (show avoidWriter.instr 6 = _ from rfl)
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> omega) ?_
    exact ReachesOut.refl _
  have hrepN := reachesOut_emitRep (P := avoidWriter) (w := G.encode) (B := B) (b := 7) (u := 4)
    (exit := 11) (N := N) (bound := add (reg 3) (const 2)) (val := true)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl hBM [G.numVerts, G.start.val, G.numTargets, M, 0, 0] (by simp)
    (fun k _ => by simp [N, M]) (hreg (Nat.zero_le _) (Nat.zero_le _))
  have hsep1 : avoidWriter.ReachesOut G.encode (avoidWriter.Active B)
      (11, [G.numVerts, G.start.val, G.numTargets, M, N, 0])
      (12, [G.numVerts, G.start.val, G.numTargets, M, N, 0]) [false] :=
    ReachesOut.emit (show avoidWriter.instr 11 = _ from rfl) (hreg le_rfl (Nat.zero_le _))
      (ReachesOut.refl _)
  have hrepS := reachesOut_emitRep (P := avoidWriter) (w := G.encode) (B := B) (b := 12) (u := 4)
    (exit := 16) (N := M) (bound := reg 3) (val := true)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl (by omega) [G.numVerts, G.start.val, G.numTargets, M, N, 0]
    (by simp) (fun k _ => by simp [M]) (hreg le_rfl (Nat.zero_le _))
  have hsep2 : avoidWriter.ReachesOut G.encode (avoidWriter.Active B)
      (16, [G.numVerts, G.start.val, G.numTargets, M, M, 0])
      (17, [G.numVerts, G.start.val, G.numTargets, M, M, 0]) [false] :=
    ReachesOut.emit (show avoidWriter.instr 16 = _ from rfl) (hreg (by omega) (Nat.zero_le _))
      (ReachesOut.refl _)
  have hrepT := reachesOut_emitRep (P := avoidWriter) (w := G.encode) (B := B) (b := 17) (u := 4)
    (exit := 21) (N := M + 1) (bound := add (reg 3) (const 1)) (val := true)
    (codeAt_of_prefix ⟨_, rfl⟩) rfl (by omega) [G.numVerts, G.start.val, G.numTargets, M, M, 0]
    (by simp) (fun k _ => by simp [M]) (hreg (by omega) (Nat.zero_le _))
  have hsep3 : avoidWriter.ReachesOut G.encode (avoidWriter.Active B)
      (21, [G.numVerts, G.start.val, G.numTargets, M, M + 1, 0])
      (22, [G.numVerts, G.start.val, G.numTargets, M, M + 1, 0]) [false] :=
    ReachesOut.emit (show avoidWriter.instr 21 = _ from rfl) (hreg (by omega) (Nat.zero_le _))
      (ReachesOut.refl _)
  have hcode1 : avoidWriter.CodeAt 22 (forCode 22 4 (add (reg 3) (const 2)) 25 52) :=
    codeAt_of_prefix ⟨_, rfl⟩
  have hcode2 : avoidWriter.CodeAt 25 (forCode 25 5 (add (reg 3) (const 2)) 28 24) :=
    codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨regsFin, hmat, yFin, rfl, -, hyFin⟩ := reachesOut_forCode (w := G.encode) (N := N)
    (o := fun x => (List.range N).map (avoidEntry G x)) hcode1
    (fun x rs => ∃ y, rs = [G.numVerts, G.start.val, G.numTargets, M, x, y] ∧ x ≤ N ∧ y ≤ N) hBM
    (by
      rintro x rs ⟨y, rfl, hx, hy⟩
      exact ⟨rfl, rfl, by simp, hreg hx hy⟩)
    (by
      rintro x hx rs ⟨y0, rfl, -, hy0⟩
      obtain ⟨rs', hrow, rfl, -⟩ := reachesOut_forCode (w := G.encode) (N := N)
        (o := fun y => [avoidEntry G x y]) hcode2
        (fun y rs => rs = [G.numVerts, G.start.val, G.numTargets, M, x, y] ∧ y ≤ N) hBM
        (by
          rintro y rs ⟨rfl, hy⟩
          exact ⟨rfl, rfl, by simp, hreg hx.le hy⟩)
        (by
          rintro y hy rs ⟨rfl, -⟩
          exact ⟨_, by simpa [M] using reachesOut_avoidEntry G hBn hBr hBM hx hy, rfl,
            hreg hx.le hy.le, by simp, hy⟩)
        [G.numVerts, G.start.val, G.numTargets, M, x, y0] (hreg hx.le hy0) ⟨by simp, Nat.zero_le _⟩
      refine ⟨_, ?_, rfl, hreg hx.le le_rfl, N, by simp, hx, le_rfl⟩
      rwa [← List.map_eq_flatMap] at hrow)
    [G.numVerts, G.start.val, G.numTargets, M, M + 1, 0] (hreg (by omega) (Nat.zero_le _))
    ⟨0, by simp, Nat.zero_le _, Nat.zero_le _⟩
  have hchain := hhdr.trans (hsetM.trans (hrepN.trans (hsep1.trans
    (hrepS.trans (hsep2.trans (hrepT.trans (hsep3.trans hmat)))))))
  refine ⟨(52, [G.numVerts, G.start.val, G.numTargets, M, N, yFin]), _, [], hchain, rfl, ?_,
    hreg le_rfl hyFin⟩
  rw [encSTCON_apply, STCONInstance.encode,
    STCONInstance.matrix_eq_flatMap _ (avoidEntry G) (fun _ _ => rfl)]
  simp [avoidLassoSTCON, N, M]

/-- Theorem 5 (membership): one-player Adam `GenReach` is in `NL`. -/
theorem adamGenReach_mem_NL : AdamGenReach ∈ NL encGame := by
  have hAvoid_NL : AvoidLassoSet ∈ NL encGame :=
    LogSpaceReducible.mem_NL ⟨avoidLassoSTCON, computableInLogSpace_avoidLassoSTCON,
      fun G => (avoidLassoSTCON_mem_avoidLassoSet_iff G).symm⟩ STCON.mem_NL
  have hNoAvoid_NL : AvoidLassoSetᶜ ∈ NL encGame := compl_mem_NL hAvoid_NL
  have hAdam_NL : {G : GenReachGame | G.IsAdamOnly} ∈ NL encGame := L_subset_NL isAdamOnly_mem_L
  have heq : AdamGenReach = {G : GenReachGame | G.IsAdamOnly} ∩ AvoidLassoSetᶜ := by
    ext G
    simp only [mem_AdamGenReach_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff,
      mem_avoidLassoSet_iff_exists_lasso]
    constructor
    · rintro ⟨hAdam, hWin⟩
      exact ⟨hAdam, (G.evWinsGenReach_iff_no_avoiding_lasso_of_isAdamOnly hAdam G.start).mp hWin⟩
    · rintro ⟨hAdam, hNo⟩
      exact ⟨hAdam, (G.evWinsGenReach_iff_no_avoiding_lasso_of_isAdamOnly hAdam G.start).mpr hNo⟩
  rw [heq]
  exact inter_mem_NL hAdam_NL hNoAvoid_NL

/-- Theorem 5 (membership, single target): one-player Adam `GenReach` with `|F| = 1` is in `NL`. -/
theorem adamGenReachOneTarget_mem_NL : AdamGenReachOneTarget ∈ NL encGame := by
  have heq : AdamGenReachOneTarget =
      AdamGenReach ∩ {G : GenReachGame | G.targetFamily.card = 1} := by
    ext G
    simp only [mem_AdamGenReachOneTarget_iff, mem_AdamGenReach_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    tauto
  rw [heq]
  exact inter_mem_NL adamGenReach_mem_NL (L_subset_NL oneTarget_mem_L)

end NLMembership

end Papers.arxiv_2509_14091
