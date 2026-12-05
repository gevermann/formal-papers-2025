module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Papers.arxiv_2503_11099.DiscreteProductIS
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Randomized Algorithm for Discrete Product Total Variation Distance

Formalization of BFPRT linear-time selection (`selectLinearProg`) and the FGJW randomized
approximation algorithm (`disProdTVRandProg`) for `DisProdTV` in `RealRAMProg` for
`arXiv:2503.11099v1`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 2 (lines 402–431): `\label{prob-dis-prod-tv}`,
  `\label{lem:alg2}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. BFPRT Linear-Time Selection (`selectLinearProg`) and Median-of-Means (`lem:alg2`) -/

section LinearTimeSelectionAndMain
private lemma ac_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).arithCost = 1 + (k (evalBinaryOp o x y)).arithCost := rfl
private lemma dg_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).diagSizes = (k (evalBinaryOp o x y)).diagSizes := rfl
private lemma rd_op2 {α : Type*} (o : BinaryOp) (x y : ℝ) (k : ℝ → RealRAMProg α) :
    (RealRAMProg.op2 o x y k).runDet = (k (evalBinaryOp o x y)).runDet := rfl
private lemma evU_log (x : ℝ) : evalUnaryOp .log x = Real.log x := rfl
private lemma evU_ceil (x : ℝ) : evalUnaryOp .ceil x = (Int.ceil x : ℝ) := rfl
private lemma evB_div (x y : ℝ) : evalBinaryOp .div x y = x / y := rfl
private lemma evB_lt (x y : ℝ) : evalBinaryOp .lt x y = if x < y then 1 else 0 := rfl
private lemma evB_le (x y : ℝ) : evalBinaryOp .le x y = if x ≤ y then 1 else 0 := rfl
private def cntLt (xs : List ℝ) (v : ℝ) : ℕ := by classical exact xs.countP fun x ↦ decide (x < v)
private def cntGt (xs : List ℝ) (v : ℝ) : ℕ := by classical exact xs.countP fun x ↦ decide (v < x)
private def insertSortedProg (x : ℝ) : List ℝ → RealRAMProg (List ℝ)
  | [] => .pure [x]
  | y :: ys => .op2 .le x y fun c ↦
      if c = 1 then .pure (x :: y :: ys) else (insertSortedProg x ys).map (y :: ·)
private lemma insertSortedProg_spec (x : ℝ) :
    ∀ ys : List ℝ, (insertSortedProg x ys).IsDeterministic ∧
      (insertSortedProg x ys).diagSizes = [] ∧ (insertSortedProg x ys).arithCost ≤ ys.length ∧
      ((insertSortedProg x ys).runDet).Perm (x :: ys) ∧
      (ys.Pairwise (· ≤ ·) → ((insertSortedProg x ys).runDet).Pairwise (· ≤ ·))
  | [] => ⟨trivial, rfl, Nat.zero_le _, List.Perm.refl _, fun _ ↦ List.pairwise_singleton _ _⟩
  | y :: ys => by
      obtain ⟨hd, hdg, hc, hp, hs⟩ := insertSortedProg_spec x ys
      dsimp only [insertSortedProg]; rw [det_op2, dg_op2, ac_op2, rd_op2]; simp only [evB_le]
      by_cases hxy : x ≤ y
      · simp only [hxy, ↓reduceIte, RealRAMProg.arithCost_pure, RealRAMProg.runDet_pure,
          List.length_cons]
        refine ⟨trivial, rfl, by omega, List.Perm.refl _, fun hpy ↦ List.pairwise_cons.mpr
          ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hxy) fun h ↦
            hxy.trans ((List.pairwise_cons.mp hpy).1 z h), hpy⟩⟩
      · simp only [hxy, ↓reduceIte, zero_ne_one, List.length_cons]
        have hm := ac_map_le (y :: ·) (insertSortedProg x ys); have hr := rd_map (y :: ·) hd
        refine ⟨RealRAMProg.isDeterministic_bind hd fun _ ↦ trivial, dg_bind_nil hdg fun _ ↦ rfl,
          by omega, hr ▸ (hp.cons y).trans (List.Perm.swap x y ys), fun hpy ↦ ?_⟩
        rw [hr, List.pairwise_cons]; rw [List.pairwise_cons] at hpy
        exact ⟨fun z hz ↦ (List.mem_cons.mp (hp.mem_iff.mp hz)).elim
          (· ▸ le_of_not_ge hxy) (hpy.1 z), hs hpy.2⟩
private def insertionSortProg : List ℝ → RealRAMProg (List ℝ)
  | [] => .pure [] | x :: xs => (insertionSortProg xs).bind (insertSortedProg x)
private lemma insertionSortProg_spec :
    ∀ xs : List ℝ, (insertionSortProg xs).IsDeterministic ∧ (insertionSortProg xs).diagSizes = [] ∧
      2 * (insertionSortProg xs).arithCost + xs.length ≤ xs.length * xs.length ∧
      ((insertionSortProg xs).runDet).Perm xs ∧ ((insertionSortProg xs).runDet).Pairwise (· ≤ ·)
  | [] => ⟨trivial, rfl, Nat.zero_le _, List.Perm.refl _, List.Pairwise.nil⟩
  | x :: xs => by
      obtain ⟨hd, hdg, hc, hp, hs⟩ := insertionSortProg_spec xs
      have hins := fun ys ↦ insertSortedProg_spec x ys
      refine ⟨RealRAMProg.isDeterministic_bind hd fun ys ↦ (hins ys).1,
        dg_bind_nil hdg fun ys ↦ (hins ys).2.1, ?_,
        (RealRAMProg.runDet_bind hd _).symm ▸ ((hins _).2.2.2.1).trans (hp.cons x),
        (RealRAMProg.runDet_bind hd _).symm ▸ (hins _).2.2.2.2 hs⟩
      dsimp only [insertionSortProg]; rw [(det_bind_spec hd _ fun _ ↦ True).2.1]
      have hi := hp.length_eq ▸ (hins (insertionSortProg xs).runDet).2.2.1
      simp only [List.length_cons]; nlinarith
private lemma sorted_headD_drop_spec {s : List ℝ} (hs : s.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k < s.length) :
    let v := (s.drop k).headD 0; v ∈ s ∧ cntLt s v ≤ k ∧ cntGt s v ≤ s.length - 1 - k := by
  classical
  have hdrop : s.drop k = s[k] :: s.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hv_eq : (s.drop k).headD 0 = s[k] := by rw [hdrop]; rfl
  set v : ℝ := s[k]
  have hsplit : s = s.take k ++ v :: s.drop (k + 1) :=
    (List.take_append_drop k s).symm.trans (by rw [hdrop])
  obtain ⟨_, hs_right, hcross⟩ := List.pairwise_append.mp (hsplit ▸ hs)
  obtain ⟨hv_le, _⟩ := List.pairwise_cons.mp hs_right
  have hz1 : (v :: s.drop (k + 1)).countP (fun y ↦ decide (y < v)) = 0 :=
    List.countP_eq_zero.mpr fun y hy ↦ by
      simp only [decide_eq_true_eq, not_lt]; exact (List.mem_cons.mp hy).elim (· ▸ le_rfl) (hv_le y)
  have hz2 : (s.take k ++ [v]).countP (fun y ↦ decide (v < y)) = 0 :=
    List.countP_eq_zero.mpr fun y hy ↦ by
      simp only [decide_eq_true_eq, not_lt]
      exact (List.mem_append.mp hy).elim (fun h ↦ hcross y h v List.mem_cons_self)
        fun h ↦ (List.mem_singleton.mp h) ▸ le_rfl
  refine ⟨hv_eq ▸ by rw [hsplit]; simp, ?_, ?_⟩
  · rw [hv_eq]; dsimp only [cntLt]; conv_lhs => rw [hsplit, List.countP_append, hz1, add_zero]
    exact List.countP_le_length.trans_eq (List.length_take_of_le hk.le)
  · rw [hv_eq]; dsimp only [cntGt]
    conv_lhs => rw [show s = (s.take k ++ [v]) ++ s.drop (k + 1) from
      List.append_assoc _ _ _ ▸ hsplit, List.countP_append, hz2, zero_add]
    have hlen := List.countP_le_length (p := fun y ↦ decide (v < y)) (l := s.drop (k + 1))
    rw [List.length_drop] at hlen; omega
private def mediansOf5Prog : List ℝ → RealRAMProg (List ℝ)
  | x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: rest => (insertionSortProg [x₁, x₂, x₃, x₄, x₅]).bind fun s5 ↦
      (mediansOf5Prog rest).map fun ms ↦ (s5.drop 2).headD 0 :: ms
  | _ => .pure []
private lemma countP_b5_step {b5 s5 rest ms : List ℝ} (hp : s5.Perm b5) (hlen : b5.length = 5)
    {q : ℝ → Bool} {med : ℝ} (h2 : q med = false → s5.countP q ≤ 2)
    (hcR : rest.countP q + 3 * (ms.length - ms.countP q) ≤ rest.length) :
    (b5 ++ rest).countP q + 3 * ((med :: ms).length - (med :: ms).countP q) ≤
      (b5 ++ rest).length := by
  have hle : ms.countP q ≤ ms.length := List.countP_le_length
  have hb : b5.countP q + 3 * (1 - if q med then 1 else 0) ≤ 5 := by
    rw [← hp.countP_eq]; by_cases hq : q med = true
    · simp only [hq, ↓reduceIte]; have := List.countP_le_length (p := q) (l := s5)
      have := hp.length_eq; omega
    · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]
      have := h2 (Bool.eq_false_iff.mpr hq); omega
  rw [List.countP_append, List.countP_cons, List.length_append, List.length_cons, hlen]
  by_cases hq : q med = true <;> simp only [hq, ↓reduceIte] at hb ⊢ <;> omega
private lemma mediansOf5Prog_short_spec (xs : List ℝ) (h : xs.length < 5)
    (hp : mediansOf5Prog xs = .pure []) :
    let ms := (mediansOf5Prog xs).runDet
    (mediansOf5Prog xs).IsDeterministic ∧ (mediansOf5Prog xs).diagSizes = [] ∧
      (mediansOf5Prog xs).arithCost ≤ 2 * xs.length ∧ ms.length = xs.length / 5 ∧
      (∀ m ∈ ms, m ∈ xs) ∧ (∀ piv : ℝ, cntLt xs piv + 3 * (ms.length - cntLt ms piv) ≤ xs.length ∧
        cntGt xs piv + 3 * (ms.length - cntGt ms piv) ≤ xs.length) := by
  rw [hp, RealRAMProg.runDet_pure]
  refine ⟨RealRAMProg.isDeterministic_pure _, RealRAMProg.diagSizes_pure _, Nat.zero_le _,
    by rw [List.length_nil, Nat.div_eq_of_lt h], (fun _ h ↦ nomatch h), fun piv ↦ ?_⟩
  simp only [List.length_nil, cntLt, cntGt, List.countP_nil, Nat.sub_zero, mul_zero, add_zero]
  exact ⟨List.countP_le_length, List.countP_le_length⟩
private lemma mediansOf5Prog_spec :
    ∀ xs : List ℝ, let ms := (mediansOf5Prog xs).runDet
      (mediansOf5Prog xs).IsDeterministic ∧ (mediansOf5Prog xs).diagSizes = [] ∧
        (mediansOf5Prog xs).arithCost ≤ 2 * xs.length ∧ ms.length = xs.length / 5 ∧
        (∀ m ∈ ms, m ∈ xs) ∧
        (∀ piv : ℝ, cntLt xs piv + 3 * (ms.length - cntLt ms piv) ≤ xs.length ∧
          cntGt xs piv + 3 * (ms.length - cntGt ms piv) ≤ xs.length)
  | x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: rest => by
      classical
      let b5 : List ℝ := [x₁, x₂, x₃, x₄, x₅]
      obtain ⟨hd5, hdg5, hc5, hp5, hs5⟩ := insertionSortProg_spec b5
      obtain ⟨hdR, hdgR, hcR, hlenR, hmemR, hcntR⟩ := mediansOf5Prog_spec rest
      have hs5_len : (insertionSortProg b5).runDet.length = 5 := hp5.length_eq
      have hmed := sorted_headD_drop_spec hs5 (by omega : 2 < (insertionSortProg b5).runDet.length)
      set med : ℝ := (((insertionSortProg b5).runDet).drop 2).headD 0
      have hrun : (mediansOf5Prog (x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: rest)).runDet =
          med :: (mediansOf5Prog rest).runDet := by
        dsimp only [mediansOf5Prog]; rw [RealRAMProg.runDet_bind hd5, rd_map _ hdR]
      refine ⟨RealRAMProg.isDeterministic_bind hd5 fun _ ↦
          RealRAMProg.isDeterministic_bind hdR fun _ ↦ trivial,
        dg_bind_nil hdg5 fun _ ↦ dg_bind_nil hdgR fun _ ↦ rfl, ?_,
        by rw [hrun, List.length_cons, hlenR]; change _ = (rest.length + 5) / 5; omega,
        fun m hm ↦ (List.mem_cons.mp (hrun ▸ hm)).elim
          (fun h ↦ by
            change m ∈ b5 ++ rest; exact List.mem_append.mpr (Or.inl (hp5.mem_iff.mp (h ▸ hmed.1))))
          (fun h ↦ by
            change m ∈ b5 ++ rest; exact List.mem_append.mpr (Or.inr (hmemR m h))), fun piv ↦ ?_⟩
      · have hm := ac_map_le (fun ms ↦ med :: ms) (mediansOf5Prog rest)
        dsimp only [mediansOf5Prog]; rw [(det_bind_spec hd5 _ fun _ ↦ True).2.1]
        rw [show b5.length = 5 from rfl] at hc5
        change (insertionSortProg b5).arithCost +
          (RealRAMProg.map (fun ms ↦ med :: ms) (mediansOf5Prog rest)).arithCost ≤
          2 * (rest.length + 5); omega
      · rw [hrun]; obtain ⟨hcR1, hcR2⟩ := hcntR piv
        refine ⟨countP_b5_step hp5 rfl (fun hmp ↦ ?_) hcR1,
          countP_b5_step hp5 rfl (fun hpm ↦ ?_) hcR2⟩
        · simp only [decide_eq_false_iff_not, not_lt] at hmp
          exact (List.countP_mono_left fun x _ hx ↦ decide_eq_true
            ((decide_eq_true_eq.mp hx).trans_le hmp)).trans (by simpa [cntLt] using hmed.2.1)
        · simp only [decide_eq_false_iff_not, not_lt] at hpm
          exact (List.countP_mono_left fun x _ hx ↦ decide_eq_true
            (hpm.trans_lt (decide_eq_true_eq.mp hx))).trans
            (by simpa [cntGt, hs5_len] using hmed.2.2)
  | [] => mediansOf5Prog_short_spec [] (by simp) rfl
  | [a] => mediansOf5Prog_short_spec [a] (by simp) rfl
  | [a, b] => mediansOf5Prog_short_spec [a, b] (by simp) rfl
  | [a, b, c] => mediansOf5Prog_short_spec [a, b, c] (by simp) rfl
  | [a, b, c, d] => mediansOf5Prog_short_spec [a, b, c, d] (by simp) rfl
private def partition3Prog (piv : ℝ) : List ℝ → RealRAMProg (List ℝ × List ℝ × List ℝ)
  | [] => .pure ([], [], [])
  | x :: xs => .op2 .lt x piv fun c1 ↦
      if c1 = 1 then (partition3Prog piv xs).map fun p ↦ (x :: p.1, p.2.1, p.2.2)
      else .op2 .lt piv x fun c2 ↦
        if c2 = 1 then (partition3Prog piv xs).map fun p ↦ (p.1, p.2.1, x :: p.2.2)
        else (partition3Prog piv xs).map fun p ↦ (p.1, x :: p.2.1, p.2.2)
private lemma partition3Prog_spec (piv : ℝ) :
    ∀ xs : List ℝ, let pt := (partition3Prog piv xs).runDet
      (partition3Prog piv xs).IsDeterministic ∧ (partition3Prog piv xs).diagSizes = [] ∧
        (partition3Prog piv xs).arithCost ≤ 2 * xs.length ∧ (pt.1 ++ pt.2.1 ++ pt.2.2).Perm xs ∧
        (∀ x ∈ pt.1, x < piv) ∧ (∀ x ∈ pt.2.1, x = piv) ∧ (∀ x ∈ pt.2.2, piv < x) ∧
        pt.1.length = cntLt xs piv ∧ pt.2.2.length = cntGt xs piv
  | [] => ⟨trivial, rfl, Nat.zero_le _, List.Perm.refl _, (fun _ h ↦ nomatch h),
      (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), rfl, rfl⟩
  | x :: xs => by
      classical
      obtain ⟨hd, hdg, hc, hperm, hlt, heq, hgt, hcnt1, hcnt2⟩ := partition3Prog_spec piv xs
      dsimp only [partition3Prog]; rw [det_op2, dg_op2, ac_op2, rd_op2]; simp only [evB_lt]
      by_cases hxlt : x < piv
      · simp only [hxlt, ↓reduceIte]
        have hm := ac_map_le (fun p : List ℝ × List ℝ × List ℝ ↦ (x :: p.1, p.2.1, p.2.2))
          (partition3Prog piv xs)
        have hr := rd_map (fun p : List ℝ × List ℝ × List ℝ ↦ (x :: p.1, p.2.1, p.2.2)) hd
        refine ⟨RealRAMProg.isDeterministic_bind hd fun _ ↦ trivial,
          dg_bind_nil hdg fun _ ↦ rfl, by simp only [List.length_cons]; omega,
          hr ▸ hperm.cons x, fun y hy ↦ by
            rw [hr] at hy; exact (List.mem_cons.mp hy).elim (· ▸ hxlt) (hlt y),
          hr ▸ heq, hr ▸ hgt, ?_, ?_⟩ <;>
          simp only [hr, cntLt, cntGt, List.length_cons, List.countP_cons, hxlt,
            not_lt.mpr hxlt.le, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            add_zero] at hcnt1 hcnt2 ⊢ <;> omega
      · simp only [hxlt, ↓reduceIte, zero_ne_one]
        rw [det_op2, dg_op2, ac_op2, rd_op2]; simp only [evB_lt]
        by_cases hxgt : piv < x
        · simp only [hxgt, ↓reduceIte]
          have hm := ac_map_le (fun p : List ℝ × List ℝ × List ℝ ↦ (p.1, p.2.1, x :: p.2.2))
            (partition3Prog piv xs)
          have hr := rd_map (fun p : List ℝ × List ℝ × List ℝ ↦ (p.1, p.2.1, x :: p.2.2)) hd
          refine ⟨RealRAMProg.isDeterministic_bind hd fun _ ↦ trivial,
            dg_bind_nil hdg fun _ ↦ rfl, by simp only [List.length_cons]; omega,
            hr ▸ List.perm_middle.trans (hperm.cons x), hr ▸ hlt, hr ▸ heq,
            fun y hy ↦ by rw [hr] at hy; exact (List.mem_cons.mp hy).elim (· ▸ hxgt) (hgt y),
            ?_, ?_⟩ <;>
            simp only [hr, cntLt, cntGt, List.length_cons, List.countP_cons, hxlt, hxgt,
              decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
              add_zero] at hcnt1 hcnt2 ⊢ <;> omega
        · have hxeq : x = piv := le_antisymm (not_lt.mp hxgt) (not_lt.mp hxlt)
          simp only [hxgt, ↓reduceIte, zero_ne_one]
          have hm := ac_map_le (fun p : List ℝ × List ℝ × List ℝ ↦ (p.1, x :: p.2.1, p.2.2))
            (partition3Prog piv xs)
          have hr := rd_map (fun p : List ℝ × List ℝ × List ℝ ↦ (p.1, x :: p.2.1, p.2.2)) hd
          refine ⟨RealRAMProg.isDeterministic_bind hd fun _ ↦ trivial,
            dg_bind_nil hdg fun _ ↦ rfl, by simp only [List.length_cons]; omega, ?_,
            hr ▸ hlt, fun y hy ↦ by
              rw [hr] at hy; exact (List.mem_cons.mp hy).elim (· ▸ hxeq) (heq y),
            hr ▸ hgt, ?_, ?_⟩
          · rw [hr]; change ((partition3Prog piv xs).runDet.1 ++
              (x :: (partition3Prog piv xs).runDet.2.1) ++
              (partition3Prog piv xs).runDet.2.2).Perm (x :: xs)
            rw [List.append_assoc, List.cons_append]
            exact List.perm_middle.trans
              (List.Perm.cons x (by simpa [← List.append_assoc] using hperm))
          · simpa only [hr, cntLt, List.countP_cons, hxlt, decide_false, Bool.false_eq_true,
              ↓reduceIte, add_zero] using hcnt1
          · simpa only [hr, cntGt, List.countP_cons, hxgt, decide_false, Bool.false_eq_true,
              ↓reduceIte, add_zero] using hcnt2
private def selectLinearAux : ℕ → List ℝ → ℕ → RealRAMProg ℝ
  | 0, _, _ => .pure 0
  | fuel + 1, xs, k => if xs.length < 20 then (insertionSortProg xs).map fun s ↦ (s.drop k).headD 0
      else (mediansOf5Prog xs).bind fun ms ↦ (selectLinearAux fuel ms (ms.length / 2)).bind
        fun piv ↦ (partition3Prog piv xs).bind fun pt ↦
          if k < pt.1.length then selectLinearAux fuel pt.1 k
          else if k < pt.1.length + pt.2.1.length then .pure piv
          else selectLinearAux fuel pt.2.2 (k - pt.1.length - pt.2.1.length)
private lemma selectLinearAux_det_diag :
    ∀ (fuel : ℕ) (xs : List ℝ) (k : ℕ),
      (selectLinearAux fuel xs k).IsDeterministic ∧ (selectLinearAux fuel xs k).diagSizes = []
  | 0, _, _ => ⟨trivial, rfl⟩
  | fuel + 1, xs, k => by
      dsimp only [selectLinearAux]; split_ifs
      · exact ⟨RealRAMProg.isDeterministic_bind (insertionSortProg_spec xs).1 fun _ ↦ trivial,
          dg_bind_nil (insertionSortProg_spec xs).2.1 fun _ ↦ rfl⟩
      · exact ⟨RealRAMProg.isDeterministic_bind (mediansOf5Prog_spec xs).1 fun ms ↦
            RealRAMProg.isDeterministic_bind (selectLinearAux_det_diag fuel ms _).1 fun piv ↦
              RealRAMProg.isDeterministic_bind (partition3Prog_spec piv xs).1 fun pt ↦ by
                split_ifs <;> [exact (selectLinearAux_det_diag fuel _ _).1; trivial;
                  exact (selectLinearAux_det_diag fuel _ _).1],
          dg_bind_nil (mediansOf5Prog_spec xs).2.1 fun ms ↦
            dg_bind_nil (selectLinearAux_det_diag fuel ms _).2 fun piv ↦
              dg_bind_nil (partition3Prog_spec piv xs).2.1 fun pt ↦ by
                split_ifs <;> [exact (selectLinearAux_det_diag fuel _ _).2; rfl;
                  exact (selectLinearAux_det_diag fuel _ _).2]⟩
/-- Deterministic BFPRT median-of-fives linear-time `k`-th order statistic in `RealRAMProg`. -/
def selectLinearProg (xs : List ℝ) (k : ℕ) : RealRAMProg ℝ := selectLinearAux xs.length xs k
lemma selectLinearProg_isDeterministic (xs : List ℝ) (k : ℕ) :
    (selectLinearProg xs k).IsDeterministic := (selectLinearAux_det_diag xs.length xs k).1
lemma selectLinearProg_diagSizes (xs : List ℝ) (k : ℕ) :
    (selectLinearProg xs k).diagSizes = [] := (selectLinearAux_det_diag xs.length xs k).2
private lemma partition_cnt_bound {xs l₁ l₂ l₃ : List ℝ} (hp : (l₁ ++ l₂ ++ l₃).Perm xs)
    {v : ℝ} (h2 : ∀ x ∈ l₂, x < v → False) (h3 : ∀ x ∈ l₃, x < v → False) :
    cntLt xs v = cntLt l₁ v ∧ cntGt l₁ v ≤ l₁.length ∧ cntGt l₂ v ≤ l₂.length ∧
      cntGt l₃ v ≤ l₃.length := by
  classical
  have hz : ∀ (l : List ℝ), (∀ x ∈ l, ¬ x < v) → cntLt l v = 0 := fun l h ↦
    List.countP_eq_zero.mpr fun x hx ↦ by simp [h x hx]
  refine ⟨?_, List.countP_le_length, List.countP_le_length, List.countP_le_length⟩
  dsimp only [cntLt]; rw [← hp.countP_eq, List.countP_append, List.countP_append]
  have hz2 : l₂.countP (fun x ↦ decide (x < v)) = 0 := hz l₂ h2
  have hz3 : l₃.countP (fun x ↦ decide (x < v)) = 0 := hz l₃ h3
  omega
private lemma selectLinearAux_spec :
    ∀ (m : ℕ) (xs : List ℝ) (_hlen : xs.length = m) (fuel : ℕ) (_hfuel : m ≤ fuel) (k : ℕ),
      (selectLinearAux fuel xs k).arithCost ≤ 80 * m ∧
      (k < m → let v := (selectLinearAux fuel xs k).runDet
        v ∈ xs ∧ cntLt xs v ≤ k ∧ cntGt xs v ≤ m - 1 - k) := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs hlen fuel hfuel k; cases fuel with
    | zero => exact ⟨Nat.zero_le _, fun hk ↦ by omega⟩
    | succ fuel' =>
      by_cases hsmall : xs.length < 20
      · dsimp only [selectLinearAux]; simp only [hsmall, ↓reduceIte]
        obtain ⟨hd, _, hc, hp, hs⟩ := insertionSortProg_spec xs
        have hm := ac_map_le (fun s : List ℝ ↦ (s.drop k).headD 0) (insertionSortProg xs)
        have hlen_s : ((insertionSortProg xs).runDet).length = m := hp.length_eq.trans hlen
        refine ⟨by rw [hlen] at hc hsmall; nlinarith, fun hk ↦ ?_⟩
        obtain ⟨hmem, hc1, hc2⟩ := sorted_headD_drop_spec hs (hk.trans_eq hlen_s.symm)
        rw [hlen_s] at hc2; rw [rd_map _ hd]
        exact ⟨hp.mem_iff.mp hmem, by simpa [cntLt, hp.countP_eq] using hc1,
          by simpa [cntGt, hp.countP_eq] using hc2⟩
      · obtain ⟨hdM, _, hcM, hlenM, hmemM, hcntM⟩ := mediansOf5Prog_spec xs
        set ms := (mediansOf5Prog xs).runDet
        have hms_len : ms.length = m / 5 := hlenM.trans (by rw [hlen])
        obtain ⟨hcPiv, hspecPiv⟩ :=
          ih (m / 5) (by omega) ms hms_len fuel' (by omega) (ms.length / 2)
        obtain ⟨hpiv_ms, hpiv_c1, hpiv_c2⟩ := hspecPiv (by omega)
        set piv := (selectLinearAux fuel' ms (ms.length / 2)).runDet
        obtain ⟨hdPt, _, hcPt, hpermPt, hltPt, heqPt, hgtPt, hcntPt1, hcntPt2⟩ :=
          partition3Prog_spec piv xs
        set pt := (partition3Prog piv xs).runDet
        have hpt_sum : pt.1.length + pt.2.1.length + pt.2.2.length = m := by
          have h := hpermPt.length_eq; simp only [List.length_append] at h; omega
        obtain ⟨hxs_b1, hxs_b2⟩ := hcntM piv
        have hlt_b : pt.1.length ≤ (3 * m) / 4 := by
          rw [hcntPt1, hlen] at *; rw [hms_len] at hxs_b1 hpiv_c1; omega
        have hgt_b : pt.2.2.length ≤ (3 * m) / 4 := by
          rw [hcntPt2, hlen] at *; rw [hms_len] at hxs_b2 hpiv_c2; omega
        have hrec1 := ih pt.1.length (by omega) pt.1 rfl fuel' (by omega) k
        have hrec2 := ih pt.2.2.length (by omega) pt.2.2 rfl fuel' (by omega)
          (k - pt.1.length - pt.2.1.length)
        have hdPiv := (selectLinearAux_det_diag fuel' ms (ms.length / 2)).1
        dsimp only [selectLinearAux]; simp only [hsmall, ↓reduceIte]
        refine ⟨?_, fun hk ↦ ?_⟩
        · rw [(det_bind_spec hdM _ fun _ ↦ True).2.1, (det_bind_spec hdPiv _ fun _ ↦ True).2.1,
            (det_bind_spec hdPt _ fun _ ↦ True).2.1]; rw [hlen] at hcM hcPt
          set tail : RealRAMProg ℝ := if k < pt.1.length then selectLinearAux fuel' pt.1 k
            else if k < pt.1.length + pt.2.1.length then .pure piv
            else selectLinearAux fuel' pt.2.2 (k - pt.1.length - pt.2.1.length)
          have hbr : tail.arithCost ≤ 60 * m := by
            dsimp only [tail]; split_ifs
            · exact hrec1.1.trans (by omega)
            · rw [RealRAMProg.arithCost_pure]; omega
            · exact hrec2.1.trans (by omega)
          change (mediansOf5Prog xs).arithCost + ((selectLinearAux fuel' ms _).arithCost +
            ((partition3Prog piv xs).arithCost + tail.arithCost)) ≤ 80 * m; omega
        · rw [RealRAMProg.runDet_bind hdM, RealRAMProg.runDet_bind hdPiv,
            RealRAMProg.runDet_bind hdPt]
          have hgt_split : ∀ (v : ℝ), cntGt xs v = cntGt pt.1 v + cntGt pt.2.1 v + cntGt pt.2.2 v :=
            fun v ↦ by dsimp only [cntGt]; rw [← hpermPt.countP_eq, List.countP_append,
              List.countP_append]
          have hlt_split : ∀ (v : ℝ), cntLt xs v = cntLt pt.1 v + cntLt pt.2.1 v + cntLt pt.2.2 v :=
            fun v ↦ by dsimp only [cntLt]; rw [← hpermPt.countP_eq, List.countP_append,
              List.countP_append]
          change (if k < pt.1.length then selectLinearAux fuel' pt.1 k
              else if k < pt.1.length + pt.2.1.length then .pure piv
              else selectLinearAux fuel' pt.2.2 (k - pt.1.length - pt.2.1.length)).runDet ∈ xs ∧ _
          split_ifs with hk1 hk2
          · obtain ⟨hv_in, hv_c1, hv_c2⟩ := hrec1.2 hk1
            set v := (selectLinearAux fuel' pt.1 k).runDet; have hv_lt : v < piv := hltPt v hv_in
            obtain ⟨hlt, _, hc2, hc3⟩ := partition_cnt_bound hpermPt
              (fun x hx h ↦ not_lt.mpr (heqPt x hx ▸ hv_lt.le) h)
              (fun x hx h ↦ not_lt.mpr (hv_lt.trans (hgtPt x hx)).le h)
            refine ⟨hpermPt.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr
              (Or.inl hv_in)))), by omega, ?_⟩; rw [hgt_split]; omega
          · rw [RealRAMProg.runDet_pure]
            have hz1 : cntGt pt.1 piv = 0 := List.countP_eq_zero.mpr fun x hx ↦
              by simp [not_lt.mpr (hltPt x hx).le]
            have hz2 : cntGt pt.2.1 piv = 0 := List.countP_eq_zero.mpr fun x hx ↦
              by simp [heqPt x hx]
            obtain ⟨hlt, _, _, _⟩ := partition_cnt_bound hpermPt
              (fun x hx h ↦ by simp [heqPt x hx] at h) (fun x hx h ↦ not_lt.mpr (hgtPt x hx).le h)
            have hc1 : cntLt pt.1 piv ≤ pt.1.length := List.countP_le_length
            have hc3 : cntGt pt.2.2 piv ≤ pt.2.2.length := List.countP_le_length
            refine ⟨hmemM piv hpiv_ms, by omega, ?_⟩; rw [hgt_split, hz1, hz2]; omega
          · obtain ⟨hv_in, hv_c1, hv_c2⟩ := hrec2.2 (by omega)
            set v := (selectLinearAux fuel' pt.2.2 (k - pt.1.length - pt.2.1.length)).runDet
            have hpiv_lt : piv < v := hgtPt v hv_in
            have hz1 : cntGt pt.1 v = 0 := List.countP_eq_zero.mpr fun x hx ↦
              by simp [not_lt.mpr ((hltPt x hx).trans hpiv_lt).le]
            have hz2 : cntGt pt.2.1 v = 0 := List.countP_eq_zero.mpr fun x hx ↦
              by simp [not_lt.mpr (heqPt x hx ▸ hpiv_lt.le)]
            have hc1 : cntLt pt.1 v ≤ pt.1.length := List.countP_le_length
            have hc2 : cntLt pt.2.1 v ≤ pt.2.1.length := List.countP_le_length
            refine ⟨hpermPt.mem_iff.mp (List.mem_append.mpr (Or.inr hv_in)), ?_, ?_⟩
            · rw [hlt_split]; omega
            · rw [hgt_split, hz1, hz2]; omega
theorem selectLinearProg_arithCost_le (xs : List ℝ) (k : ℕ) :
    (selectLinearProg xs k).arithCost ≤ 80 * xs.length :=
  (selectLinearAux_spec xs.length xs rfl xs.length le_rfl k).1
theorem selectLinearProg_runDet_mem_Icc {xs ys : List ℝ} (hsub : ys.Sublist xs)
    (hmaj : xs.length < 2 * ys.length) {lo hi : ℝ} (hmem : ∀ y ∈ ys, y ∈ Set.Icc lo hi) :
    (selectLinearProg xs (xs.length / 2)).runDet ∈ Set.Icc lo hi := by
  classical
  have hxs_pos : 0 < xs.length := by have := hsub.length_le; omega
  obtain ⟨_, hc_lt, hc_gt⟩ := (selectLinearAux_spec xs.length xs rfl xs.length le_rfl
    (xs.length / 2)).2 (Nat.div_lt_self hxs_pos (by decide))
  dsimp only [selectLinearProg]; set v := (selectLinearAux xs.length xs (xs.length / 2)).runDet
  refine ⟨?_, ?_⟩ <;> by_contra h <;> push Not at h
  · have hys := List.countP_eq_length.mpr fun y hy ↦ decide_eq_true (h.trans_le (hmem y hy).1)
    have := hsub.countP_le (p := fun y ↦ decide (v < y)); dsimp only [cntGt] at hc_gt; omega
  · have hys := List.countP_eq_length.mpr fun y hy ↦ decide_eq_true ((hmem y hy).2.trans_lt h)
    have := hsub.countP_le (p := fun y ↦ decide (y < v)); dsimp only [cntLt] at hc_lt; omega
private lemma int_ceil_toNat_eq_nat_ceil (x : ℝ) : (Int.ceil x).toNat = Nat.ceil x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Nat.ceil_eq_zero.mpr hx, Int.toNat_eq_zero]; exact Int.ceil_le.mpr (by simpa using hx)
  · refine le_antisymm (Int.toNat_le.mpr (Int.ceil_le.mpr (Nat.le_ceil x))) (Nat.ceil_le.mpr ?_)
    have hc : ((Int.ceil x).toNat : ℝ) = (Int.ceil x : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg hx.le)
    rw [hc]; exact Int.le_ceil x
private lemma median_boost_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((11 / 8 : ℝ) ^ (2 * (20 * Nat.ceil (Real.log (1 / δ))) + 1)) /
      (4 : ℝ) ^ (20 * Nat.ceil (Real.log (1 / δ)) + 1) ≤ δ := by
  set L : ℕ := Nat.ceil (Real.log (1 / δ))
  have hbase : (121 / 256 : ℝ) ^ 20 ≤ (Real.exp 1)⁻¹ :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (121 / 256 : ℝ) ≤ 1 / 2) 20).trans
      (by norm_num : (1 / 2 : ℝ) ^ 20 ≤ 1 / 3)).trans
      (by rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9])
  have hpow : ((121 / 256 : ℝ) ^ 20) ^ L ≤ δ := calc
    ((121 / 256 : ℝ) ^ 20) ^ L ≤ ((Real.exp 1)⁻¹) ^ L := pow_le_pow_left₀ (by positivity) hbase L
    _ = Real.exp (-(L : ℝ)) := by rw [inv_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))
    _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]
  rw [pow_succ, pow_succ, mul_div_mul_comm, pow_mul, ← div_pow, pow_mul,
    show ((11 / 8 : ℝ) ^ 2) / 4 = 121 / 256 by norm_num,
    show (11 / 8 : ℝ) / 4 = 11 / 32 by norm_num, mul_comm]
  linarith [mul_le_mul (by norm_num : (11 / 32 : ℝ) ≤ 1) hpow (by positivity) zero_le_one, hδ1]
private def disProdTVCoreProg {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S ε δ : ℝ) : RealRAMProg ℝ :=
  .op2 .le S 0 fun cS ↦ if cS = 1 then .pure 0 else
    .op2 .div 1 ε fun invEps ↦ .op1 .ceil invEps fun ceilInvEps ↦
      .op2 .div 1 δ fun invDel ↦ .op1 .log invDel fun logInvDel ↦
        .op1 .ceil logInvDel fun ceilLogInvDel ↦
          let T := 8 * (n' + 1) * (Int.floor ceilInvEps).toNat ^ 2
          let K_med := 20 * (Int.floor ceilLogInvDel).toNat
          (buildVecProg (2 * K_med + 1) fun _ ↦ meanISProg p q w d S T).bind fun vec ↦
            selectLinearProg (List.ofFn vec) K_med
/-- Feng–Guo–Jerrum–Wang randomized `RealRAMProg ℝ` algorithm for `DisProdTV` (`lem:alg2`). -/
def disProdTVRandProg {n M : ℕ} (p q : Fin n → Fin M → ℝ) (ε δ : ℝ) : RealRAMProg ℝ :=
  match n, M with
  | 0, _ => .pure 0 | _ + 1, 0 => .pure 0
  | n' + 1, M' + 1 =>
      (buildVecProg (n' + 1) fun i ↦
        buildVecProg (M' + 1) fun a ↦ .op2 .sub (p i a) (q i a) fun u ↦ .op2 .max u 0 .pure).bind
      fun w ↦ (buildVecProg (n' + 1) fun i ↦ sumFinProg (M' + 1) fun a ↦ .pure (w i a)).bind
      fun d ↦ (sumFinProg (n' + 1) fun i ↦ .pure (d i)).bind (disProdTVCoreProg p q w d · ε δ)
private lemma precomp_tables_spec {n' M' : ℕ} (p q : Fin (n' + 1) → Fin (M' + 1) → ℝ) :
    let wP := buildVecProg (n' + 1) fun i ↦ buildVecProg (M' + 1) fun a ↦
      RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦ .op2 .max u 0 .pure
    let dP := fun w' : Fin (n' + 1) → Fin (M' + 1) → ℝ ↦
      buildVecProg (n' + 1) fun i ↦ sumFinProg (M' + 1) fun a ↦ .pure (w' i a)
    let SP := fun d' : Fin (n' + 1) → ℝ ↦ sumFinProg (n' + 1) fun i ↦ .pure (d' i)
    (wP.IsDeterministic ∧ wP.diagSizes = [] ∧ wP.arithCost ≤ (n' + 1) * ((M' + 1) * 2) ∧
      wP.runDet = fun i a ↦ max (p i a - q i a) 0) ∧
    (∀ w', (dP w').IsDeterministic ∧ (dP w').diagSizes = [] ∧
      (dP w').arithCost ≤ (n' + 1) * (M' + 1) ∧ (dP w').runDet = fun i ↦ ∑ a, w' i a) ∧
    (∀ d', (SP d').IsDeterministic ∧ (SP d').diagSizes = [] ∧ (SP d').arithCost ≤ n' + 1 ∧
      (SP d').runDet = ∑ i, d' i) := by
  refine ⟨?_, ?_, fun d' ↦ ?_⟩
  · have hr : ∀ i, (buildVecProg (M' + 1) fun a ↦ RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦
        .op2 .max u 0 .pure).IsDeterministic ∧ (buildVecProg (M' + 1) fun a ↦
        RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦ .op2 .max u 0 .pure).diagSizes = [] ∧
        (buildVecProg (M' + 1) fun a ↦ RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦
          .op2 .max u 0 .pure).arithCost ≤ (M' + 1) * 2 ∧
        (buildVecProg (M' + 1) fun a ↦ RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦
          .op2 .max u 0 .pure).runDet = fun a ↦ max (p i a - q i a) 0 := fun i ↦
      ⟨(buildVecProg_det_spec (M' + 1) _ fun _ ↦ by rw [det_op2, det_op2]; trivial).1,
        (buildVecProg_cost_spec (M' + 1) _ 2 0 fun _ ↦ ⟨by rw [dg_op2, dg_op2]; rfl,
          by rw [ac_op2, ac_op2, RealRAMProg.arithCost_pure],
          by rw [rc_op2, rc_op2, RealRAMProg.randomCost_pure]⟩).1,
        (buildVecProg_cost_spec (M' + 1) _ 2 0 fun _ ↦ ⟨by rw [dg_op2, dg_op2]; rfl,
          by rw [ac_op2, ac_op2, RealRAMProg.arithCost_pure],
          by rw [rc_op2, rc_op2, RealRAMProg.randomCost_pure]⟩).2.1,
        (buildVecProg_det_spec (M' + 1) _ fun _ ↦ by rw [det_op2, det_op2]; trivial).2⟩
    obtain ⟨hd, hrun⟩ := buildVecProg_det_spec (n' + 1) _ fun i ↦ (hr i).1
    obtain ⟨hdg, hac, _⟩ := buildVecProg_cost_spec (n' + 1) _ ((M' + 1) * 2) 0 fun i ↦
      ⟨(hr i).2.1, (hr i).2.2.1, ((det_bind_spec (hr i).1 .pure fun _ ↦ True).1).le⟩
    exact ⟨hd, hdg, hac, hrun.trans (funext fun i ↦ (hr i).2.2.2)⟩
  · intro w'
    have hs := fun i ↦ sumFinProg_spec (M' + 1) (fun a ↦ .pure (w' i a)) 0
      fun _ ↦ ⟨trivial, rfl, le_rfl⟩
    obtain ⟨hd, hrun⟩ := buildVecProg_det_spec (n' + 1) _ fun i ↦ (hs i).1
    obtain ⟨hdg, hac, _⟩ := buildVecProg_cost_spec (n' + 1) _ (M' + 1) 0 fun i ↦
      ⟨(hs i).2.1, by simpa using (hs i).2.2.1, ((det_bind_spec (hs i).1 .pure fun _ ↦ True).1).le⟩
    exact ⟨hd, hdg, hac, hrun.trans (funext fun i ↦ by simpa using (hs i).2.2.2)⟩
  · simpa using sumFinProg_spec (n' + 1) (fun i ↦ .pure (d' i)) 0 fun _ ↦ ⟨trivial, rfl, le_rfl⟩
private lemma disProdTVCoreProg_prob {n' M' : ℕ} {p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    (hw : ∀ i a, w i a = max (p i a - q i a) 0)
    {d : Fin (n' + 1) → ℝ} (hd : ∀ i, d i = ∑ a : Fin (M' + 1), w i a)
    {S : ℝ} (hS_eq : S = ∑ i : Fin (n' + 1), d i) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    1 - δ ≤ (disProdTVCoreProg p q w d S ε δ).prob (IsDisProdTVApprox P Q ε) := by
  classical
  set P := fun i ↦ (hp i).toPMF; set Q := fun i ↦ (hq i).toPMF
  set D := probTVDist (discreteProdMeasure P) (discreteProdMeasure Q)
  dsimp only [disProdTVCoreProg]; rw [prob_op2]
  by_cases hS_le : S ≤ 0
  · have hD0 : D = 0 := le_antisymm (((coord_sum_sandwich hp hq (fun i ↦ by
        rw [hd i]; simp_rw [hw i]) hS_eq).1).trans hS_le) (probTVDist_nonneg _ _)
    have h0 : IsDisProdTVApprox P Q ε 0 := by
      simp only [isDisProdTVApprox_iff, D, hD0, mul_zero, le_refl, and_self]
    rw [show evalBinaryOp .le S 0 = 1 from by simp [evB_le, hS_le]]
    simp only [↓reduceIte, prob_pure, h0]; linarith
  · have hS_pos : 0 < S := not_le.mp hS_le
    rw [show evalBinaryOp .le S 0 = 0 from by simp [evB_le, hS_le]]
    simp only [↓reduceIte, zero_ne_one]
    have h_e : (Int.floor (evalUnaryOp .ceil (evalBinaryOp .div 1 ε))).toNat =
        Nat.ceil (1 / ε) := by
      simp [evU_ceil, evB_div, int_ceil_toNat_eq_nat_ceil]
    have h_d : (Int.floor (evalUnaryOp .ceil (evalUnaryOp .log (evalBinaryOp .div 1 δ)))).toNat =
        Nat.ceil (Real.log (1 / δ)) := by
      simp [evU_ceil, evU_log, evB_div, int_ceil_toNat_eq_nat_ceil]
    have hprob_eq : (RealRAMProg.op2 .div 1 ε fun invEps ↦ .op1 .ceil invEps fun ceilInvEps ↦
        .op2 .div 1 δ fun invDel ↦ .op1 .log invDel fun logInvDel ↦
          .op1 .ceil logInvDel fun ceilLogInvDel ↦
            (buildVecProg (2 * (20 * (Int.floor ceilLogInvDel).toNat) + 1) fun _ ↦
              meanISProg p q w d S (8 * (n' + 1) * (Int.floor ceilInvEps).toNat ^ 2)).bind
                fun vec ↦
                selectLinearProg (List.ofFn vec) (20 * (Int.floor ceilLogInvDel).toNat)).prob
        (IsDisProdTVApprox P Q ε) =
        ((buildVecProg (2 * (20 * Nat.ceil (Real.log (1 / δ))) + 1) fun _ ↦
          meanISProg p q w d S (8 * (n' + 1) * (Nat.ceil (1 / ε)) ^ 2)).bind fun vec ↦
            selectLinearProg (List.ofFn vec) (20 * Nat.ceil (Real.log (1 / δ)))).prob
        (IsDisProdTVApprox P Q ε) := by
      change ((buildVecProg _ _).bind _).prob _ = _; rw [h_e, h_d]
    rw [hprob_eq, prob_bind_det_post _ _ fun _ ↦ selectLinearProg_isDeterministic _ _]
    set T : ℕ := 8 * (n' + 1) * (Nat.ceil (1 / ε)) ^ 2
    set K_med : ℕ := 20 * Nat.ceil (Real.log (1 / δ)); set R : ℕ := 2 * K_med + 1
    let Bad : ℝ → Prop := fun z ↦ ¬ IsDisProdTVApprox P Q ε z
    have hexp4 := exp4_badCount_buildVecProg (meanISProg p q w d S T) Bad
      (meanISProg_prob_not_approx_le hp hq hw hd hS_eq hS_pos hε0).1 R
    set vProg := buildVecProg R fun _ ↦ meanISProg p q w d S T
    have himp : ∀ vec : Fin R → ℝ,
        ¬ IsDisProdTVApprox P Q ε (selectLinearProg (List.ofFn vec) K_med).runDet →
          (4 : ℝ) ^ (K_med + 1) ≤ (4 : ℝ) ^ ((List.ofFn vec).countP fun z ↦ decide (Bad z)) :=
      fun vec hnot ↦ pow_le_pow_right₀ (by norm_num) <| by
        by_contra hlt_k; push Not at hlt_k
        set xs := List.ofFn vec
        set ys := xs.filter (fun z ↦ decide (IsDisProdTVApprox P Q ε z))
        have hxs_len : xs.length = 2 * K_med + 1 := List.length_ofFn
        have htot := List.length_eq_countP_add_countP
          (fun z : ℝ ↦ decide (IsDisProdTVApprox P Q ε z)) (l := xs)
        have hcb : xs.countP (fun a ↦ decide ¬decide (IsDisProdTVApprox P Q ε a) = true) =
            xs.countP (fun z ↦ decide (Bad z)) := List.countP_congr fun z _ ↦ by
          rw [Bool.eq_iff_iff]; simp only [Bad, decide_eq_true_eq, iff_true, iff_self]
        have hys_len : ys.length = xs.countP (fun z ↦ decide (IsDisProdTVApprox P Q ε z)) :=
          (List.countP_eq_length_filter
            (p := fun z ↦ decide (IsDisProdTVApprox P Q ε z)) (l := xs)).symm
        have hicc := selectLinearProg_runDet_mem_Icc (xs := xs) (ys := ys) List.filter_sublist
          (by omega) (lo := (1 - ε) * D) (hi := (1 + ε) * D) fun y hy ↦ by
            have hd_y := (List.mem_filter.mp hy).2
            rw [decide_eq_true_eq, isDisProdTVApprox_iff] at hd_y; exact ⟨hd_y.1, hd_y.2⟩
        rw [show xs.length / 2 = K_med by rw [hxs_len]; omega] at hicc
        exact hnot (isDisProdTVApprox_iff.mpr hicc)
    have hmono : vProg.prob (fun vec ↦
        ¬ IsDisProdTVApprox P Q ε (selectLinearProg (List.ofFn vec) K_med).runDet) ≤
        (vProg.map fun vec ↦ (4 : ℝ) ^ ((List.ofFn vec).countP fun z ↦ decide (Bad z))).prob
          (fun u ↦ (4 : ℝ) ^ (K_med + 1) ≤ u) := by
      rw [prob_map]; exact RealRAMProg.prob_mono vProg himp
    have ha4 : (0 : ℝ) < (4 : ℝ) ^ (K_med + 1) := by positivity
    have hmk := RealRAMProg.prob_ge_le_expect_div
      (vProg.map fun vec ↦ (4 : ℝ) ^ ((List.ofFn vec).countP fun z ↦ decide (Bad z))) ha4
    rw [expect_map_map, show (fun vec : Fin R → ℝ ↦
        max ((4 : ℝ) ^ ((List.ofFn vec).countP fun z ↦ decide (Bad z))) 0) =
        fun vec ↦ (4 : ℝ) ^ ((List.ofFn vec).countP fun z ↦ decide (Bad z)) from
      funext fun _ ↦ max_eq_left (by positivity)] at hmk
    have hfail : vProg.prob (fun vec ↦
        ¬ IsDisProdTVApprox P Q ε (selectLinearProg (List.ofFn vec) K_med).runDet) ≤ δ :=
      (hmono.trans hmk).trans
        ((div_le_div_of_nonneg_right hexp4 ha4.le).trans (median_boost_bound hδ0 hδ1))
    linarith [prob_compl vProg
      (fun vec ↦ IsDisProdTVApprox P Q ε (selectLinearProg (List.ofFn vec) K_med).runDet)]
private lemma disProdTVCoreProg_cost {n' M' : ℕ} (p q w : Fin (n' + 1) → Fin (M' + 1) → ℝ)
    (d : Fin (n' + 1) → ℝ) (S : ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L_eps := Nat.ceil (1 / ε); let L_del := Nat.ceil (Real.log (1 / δ))
    let U := (M' + 1) * (n' + 1) ^ 2 * L_eps ^ 2 * L_del
    (∀ w' d' S', (disProdTVCoreProg p q w' d' S' ε δ).diagSizes = []) ∧
    (disProdTVCoreProg p q w d S ε δ).arithCost ≤ 14990 * U ∧
    (disProdTVCoreProg p q w d S ε δ).randomCost ≤ 700 * U := by
  set L_eps := Nat.ceil (1 / ε); set L_del := Nat.ceil (Real.log (1 / δ))
  have hLeps_pos : 0 < L_eps := Nat.ceil_pos.mpr (by positivity)
  have hLdel_pos : 0 < L_del := Nat.ceil_pos.mpr (Real.log_pos (one_lt_one_div hδ0 hδ1))
  set V := (M' + 1) * (n' + 1) ^ 2 * L_eps ^ 2; set U := V * L_del
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  have hU_eq : U = (M' + 1) * (n' + 1) ^ 2 * L_eps ^ 2 * L_del := rfl
  refine ⟨fun w' d' S' ↦ ?_, ?_⟩
  · dsimp only [disProdTVCoreProg]; rw [dg_op2]; split_ifs
    · rfl
    · change ((buildVecProg _ fun _ ↦ meanISProg p q w' d' S' _).bind _).diagSizes = []
      exact dg_bind_nil (buildVecProg_cost_spec _ _ ((meanISProg p q w' d' S' _).arithCost)
        ((meanISProg p q w' d' S' _).randomCost) fun _ ↦
          ⟨(meanISProg_cost_spec p q w' d' S' _).1, le_rfl, le_rfl⟩).1
        fun _ ↦ selectLinearProg_diagSizes _ _
  · dsimp only [disProdTVCoreProg]; rw [ac_op2, rc_op2]
    by_cases hS_le : S ≤ 0
    · rw [show evalBinaryOp .le S 0 = 1 from by simp [evB_le, hS_le]]
      simp only [↓reduceIte, RealRAMProg.arithCost_pure, RealRAMProg.randomCost_pure]
      have hU1 : 1 ≤ U := Nat.mul_pos hV_pos hLdel_pos
      change 1 ≤ 14990 * U ∧ 0 ≤ 700 * U; exact ⟨by omega, by omega⟩
    · rw [show evalBinaryOp .le S 0 = 0 from by simp [evB_le, hS_le]]
      simp only [↓reduceIte, zero_ne_one]
      have h_e : (Int.floor (evalUnaryOp .ceil (evalBinaryOp .div 1 ε))).toNat = L_eps := by
        simp [L_eps, evU_ceil, evB_div, int_ceil_toNat_eq_nat_ceil]
      have h_d : (Int.floor (evalUnaryOp .ceil (evalUnaryOp .log (evalBinaryOp .div 1 δ)))).toNat =
          L_del := by simp [L_del, evU_ceil, evU_log, evB_div, int_ceil_toNat_eq_nat_ceil]
      set T := 8 * (n' + 1) * L_eps ^ 2; set K_med := 20 * L_del; set R := 2 * K_med + 1
      have hac_eq : (RealRAMProg.op2 .div 1 ε fun invEps ↦ .op1 .ceil invEps fun ceilInvEps ↦
          .op2 .div 1 δ fun invDel ↦ .op1 .log invDel fun logInvDel ↦
            .op1 .ceil logInvDel fun ceilLogInvDel ↦
              (buildVecProg (2 * (20 * (Int.floor ceilLogInvDel).toNat) + 1) fun _ ↦
                meanISProg p q w d S (8 * (n' + 1) * (Int.floor ceilInvEps).toNat ^ 2)).bind
                  fun vec ↦ selectLinearProg (List.ofFn vec)
                    (20 * (Int.floor ceilLogInvDel).toNat)).arithCost =
          5 + ((buildVecProg R fun _ ↦ meanISProg p q w d S T).bind
            fun vec ↦ selectLinearProg (List.ofFn vec) K_med).arithCost := by
        change 1 + (1 + (1 + (1 + (1 + ((buildVecProg _ _).bind _).arithCost)))) = _
        rw [h_e, h_d]; ring
      have hrc_eq : (RealRAMProg.op2 .div 1 ε fun invEps ↦ .op1 .ceil invEps fun ceilInvEps ↦
          .op2 .div 1 δ fun invDel ↦ .op1 .log invDel fun logInvDel ↦
            .op1 .ceil logInvDel fun ceilLogInvDel ↦
              (buildVecProg (2 * (20 * (Int.floor ceilLogInvDel).toNat) + 1) fun _ ↦
                meanISProg p q w d S (8 * (n' + 1) * (Int.floor ceilInvEps).toNat ^ 2)).bind
                  fun vec ↦ selectLinearProg (List.ofFn vec)
                    (20 * (Int.floor ceilLogInvDel).toNat)).randomCost =
          ((buildVecProg R fun _ ↦ meanISProg p q w d S T).bind
            fun vec ↦ selectLinearProg (List.ofFn vec) K_med).randomCost := by
        change ((buildVecProg _ _).bind _).randomCost = _; rw [h_e, h_d]
      rw [hac_eq, hrc_eq]
      obtain ⟨hm_dg, hm_ac, hm_rc⟩ := meanISProg_cost_spec p q w d S T
      obtain ⟨_, hv_ac, hv_rc⟩ := buildVecProg_cost_spec R (fun _ ↦ meanISProg p q w d S T)
        (T * (20 * (M' + 1) * (n' + 1) + 1) + 1) (T * (2 * (M' + 1) * (n' + 1)))
        fun _ ↦ ⟨hm_dg, hm_ac, hm_rc⟩
      have hR_le : R ≤ 41 * L_del := by dsimp only [R, K_med]; omega
      have hbind_ac := RealRAMProg.arithCost_bind_const
        (buildVecProg R fun _ ↦ meanISProg p q w d S T)
        (fun vec ↦ selectLinearProg (List.ofFn vec) K_med) (80 * R) fun vec ↦ by
          simpa [List.length_ofFn] using selectLinearProg_arithCost_le (List.ofFn vec) K_med
      have hbind_rc := RealRAMProg.randomCost_bind_const
        (buildVecProg R fun _ ↦ meanISProg p q w d S T)
        (fun vec ↦ selectLinearProg (List.ofFn vec) K_med) 0 fun vec ↦
          ((det_bind_spec (selectLinearProg_isDeterministic (List.ofFn vec) K_med)
            .pure fun _ ↦ True).1).le
      have hT_m : T * (20 * (M' + 1) * (n' + 1) + 1) + 1 ≤ 169 * V := by
        have := Nat.mul_le_mul_left T (by nlinarith :
          20 * (M' + 1) * (n' + 1) + 1 ≤ 21 * ((M' + 1) * (n' + 1)))
        have : T * (21 * ((M' + 1) * (n' + 1))) = 168 * V := by dsimp only [T, V]; ring
        omega
      have hvb : R * (T * (20 * (M' + 1) * (n' + 1) + 1) + 1) ≤ 6929 * U :=
        (Nat.mul_le_mul hR_le hT_m).trans_eq (by dsimp only [U]; ring)
      have h80 : 80 * R ≤ 3280 * U := by
        have := Nat.mul_le_mul_left (3280 * L_del) (Nat.succ_le_of_lt hV_pos)
        have : 3280 * L_del * V = 3280 * U := by dsimp only [U]; ring
        omega
      have hrcb : R * (T * (2 * (M' + 1) * (n' + 1))) ≤ 656 * U :=
        (Nat.mul_le_mul_right _ hR_le).trans_eq (by dsimp only [T, U, V]; ring)
      have h6 : 6 ≤ 6 * U := by
        have : 1 ≤ U := Nat.mul_pos hV_pos hLdel_pos; omega
      exact ⟨by omega, by omega⟩
/-- Complete Real-RAM specification of `disProdTVRandProg`. -/
theorem disProdTVRandProg_spec {n M : ℕ} {p q : Fin n → Fin M → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    {ε δ : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    1 - δ ≤ (disProdTVRandProg p q ε δ).prob (IsDisProdTVApprox P Q ε) ∧
      (disProdTVRandProg p q ε δ).diagSizes = [] ∧
      (disProdTVRandProg p q ε δ).arithCost ≤
        15000 * M * n ^ 2 * (Nat.ceil (1 / ε)) ^ 2 * Nat.ceil (Real.log (1 / δ)) ∧
      (disProdTVRandProg p q ε δ).randomCost ≤
        700 * M * n ^ 2 * (Nat.ceil (1 / ε)) ^ 2 * Nat.ceil (Real.log (1 / δ)) := by
  classical
  cases n with
  | zero =>
      set P := fun i ↦ (hp i).toPMF; set Q := fun i ↦ (hq i).toPMF
      have hPQ : discreteProdMeasure P = discreteProdMeasure Q := by
        rw [discreteProdMeasure_def, discreteProdMeasure_def, Measure.pi_of_empty,
          Measure.pi_of_empty]
      have h0 : IsDisProdTVApprox P Q ε 0 := by
        simp only [isDisProdTVApprox_iff, hPQ, probTVDist_self, mul_zero, le_refl, and_self]
      dsimp only [disProdTVRandProg]; rw [prob_pure]; simp only [h0, ↓reduceIte]
      exact ⟨by linarith, rfl, Nat.zero_le _, Nat.zero_le _⟩
  | succ n' => cases M with
    | zero => exact False.elim (Fin.elim0 (hp 0).nonempty.some)
    | succ M' =>
      set P := fun i ↦ (hp i).toPMF; set Q := fun i ↦ (hq i).toPMF
      obtain ⟨⟨hw_det, hw_dg, hw_ac, hw_run⟩, hdP, hSP⟩ := precomp_tables_spec p q
      set w := (buildVecProg (n' + 1) fun i ↦ buildVecProg (M' + 1) fun a ↦
        RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦ .op2 .max u 0 .pure).runDet
      set d := (buildVecProg (n' + 1) fun i ↦ sumFinProg (M' + 1) fun a ↦ .pure (w i a)).runDet
      set S := (sumFinProg (n' + 1) fun i ↦ .pure (d i)).runDet
      have hw_eq : ∀ i a, w i a = max (p i a - q i a) 0 := fun i a ↦ congrFun (congrFun hw_run i) a
      have hd_eq : ∀ i, d i = ∑ a, w i a := congrFun (hdP w).2.2.2
      have hS_eq : S = ∑ i, d i := (hSP d).2.2.2
      have hprob := disProdTVCoreProg_prob hp hq hw_eq hd_eq hS_eq hε0 hδ0 hδ1
      obtain ⟨hdgC, hacC, hrcC⟩ := disProdTVCoreProg_cost p q w d S hε0 hδ0 hδ1
      dsimp only [disProdTVRandProg]
      refine ⟨?_, dg_bind_nil hw_dg fun w' ↦ dg_bind_nil (hdP w').2.1 fun d' ↦
          dg_bind_nil (hSP d').2.1 fun S' ↦ hdgC w' d' S', ?_, ?_⟩
      · rwa [(det_bind_spec hw_det _ (IsDisProdTVApprox P Q ε)).2.2.2,
          (det_bind_spec (hdP w).1 _ (IsDisProdTVApprox P Q ε)).2.2.2,
          (det_bind_spec (hSP d).1 _ (IsDisProdTVApprox P Q ε)).2.2.2]
      · rw [(det_bind_spec hw_det _ fun _ ↦ True).2.1, (det_bind_spec (hdP w).1 _ fun _ ↦ True).2.1,
          (det_bind_spec (hSP d).1 _ fun _ ↦ True).2.1]
        set L_eps := Nat.ceil (1 / ε); set L_del := Nat.ceil (Real.log (1 / δ))
        set U := (M' + 1) * (n' + 1) ^ 2 * L_eps ^ 2 * L_del
        have h1 : 1 ≤ L_eps ^ 2 * L_del := Nat.mul_pos
          (pow_pos (Nat.ceil_pos.mpr (by positivity)) 2)
          (Nat.ceil_pos.mpr (Real.log_pos (one_lt_one_div hδ0 hδ1)))
        have hpre : (buildVecProg (n' + 1) fun i ↦ buildVecProg (M' + 1) fun a ↦
              RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦ .op2 .max u 0 .pure).arithCost +
            (buildVecProg (n' + 1) fun i ↦ sumFinProg (M' + 1) fun a ↦ .pure (w i a)).arithCost +
            (sumFinProg (n' + 1) fun i ↦ .pure (d i)).arithCost ≤ 10 * U := by
          have hd_ac := (hdP w).2.2.1; have hS_ac := (hSP d).2.2.1
          change _ ≤ (n' + 1) * ((M' + 1) * 2) at hw_ac
          change _ ≤ (n' + 1) * (M' + 1) at hd_ac; change _ ≤ n' + 1 at hS_ac
          calc _ ≤ 10 * ((M' + 1) * (n' + 1) ^ 2) := by nlinarith
            _ ≤ 10 * ((M' + 1) * (n' + 1) ^ 2) * (L_eps ^ 2 * L_del) := by
              nlinarith [Nat.mul_pos (Nat.succ_pos M') (pow_pos (Nat.succ_pos n') 2)]
            _ = 10 * U := by dsimp only [U]; ring
        have hgoal : 15000 * (M' + 1) * (n' + 1) ^ 2 * L_eps ^ 2 * L_del = 15000 * U := by
          dsimp only [U]; ring
        have hac_c : (disProdTVCoreProg p q w d S ε δ).arithCost ≤ 14990 * U := hacC
        rw [hgoal]
        have hpre' : (buildVecProg (n' + 1) fun i ↦ buildVecProg (M' + 1) fun a ↦
              RealRAMProg.op2 .sub (p i a) (q i a) fun u ↦ .op2 .max u 0 .pure).arithCost +
            ((buildVecProg (n' + 1) fun i ↦ sumFinProg (M' + 1) fun a ↦ .pure (w i a)).arithCost +
            ((sumFinProg (n' + 1) fun i ↦ .pure (d i)).arithCost +
            (disProdTVCoreProg p q w d S ε δ).arithCost)) ≤ 15000 * U := by omega
        exact hpre'
      · rw [(det_bind_spec hw_det _ fun _ ↦ True).2.2.1,
          (det_bind_spec (hdP w).1 _ fun _ ↦ True).2.2.1,
          (det_bind_spec (hSP d).1 _ fun _ ↦ True).2.2.1]
        exact hrcC.trans_eq (by ring)
/-- Real-valued `O((M n^2 / ε^2) log(1 / δ))` complexity corollary. -/
theorem disProdTVRandProg_spec_real {n M : ℕ} {p q : Fin n → Fin M → ℝ}
    (hp : ∀ i, ProbabilityTheory.IsProbDist (p i)) (hq : ∀ i, ProbabilityTheory.IsProbDist (q i))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    let P := fun i ↦ (hp i).toPMF; let Q := fun i ↦ (hq i).toPMF
    1 - δ ≤ (disProdTVRandProg p q ε δ).prob (IsDisProdTVApprox P Q ε) ∧
      (disProdTVRandProg p q ε δ).diagSizes = [] ∧
      ((disProdTVRandProg p q ε δ).arithCost : ℝ) ≤
        180000 * ((M : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) * Real.log (1 / δ) ∧
      ((disProdTVRandProg p q ε δ).randomCost : ℝ) ≤
        8400 * ((M : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) * Real.log (1 / δ) := by
  obtain ⟨hprob, hdiag, hac, hrc⟩ := disProdTVRandProg_spec hp hq hε0 hε1 hδ0 (by linarith)
  have hceil_eps : (Nat.ceil (1 / ε) : ℝ) ≤ 2 / ε := by
    have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    linarith [(Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / ε)).le,
      show 1 / ε + 1 / ε = 2 / ε by ring]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := by
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp).trans
      (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
  have hceil_sq : ((Nat.ceil (1 / ε) : ℝ)) ^ 2 ≤ 4 / ε ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hceil_eps 2).trans_eq (by ring)
  have hceil_del : (Nat.ceil (Real.log (1 / δ)) : ℝ) ≤ 3 * Real.log (1 / δ) := by
    linarith [(Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (1 / δ))).le]
  have hfac : ((Nat.ceil (1 / ε) : ℝ)) ^ 2 * (Nat.ceil (Real.log (1 / δ)) : ℝ) ≤
      12 * (1 / ε ^ 2) * Real.log (1 / δ) :=
    (mul_le_mul hceil_sq hceil_del (by positivity) (by positivity)).trans_eq (by ring)
  have hmul : ∀ (c cost : ℕ), cost ≤ c * M * n ^ 2 * (Nat.ceil (1 / ε)) ^ 2 *
      Nat.ceil (Real.log (1 / δ)) → (cost : ℝ) ≤
      ((12 * c : ℕ) : ℝ) * ((M : ℝ) * (n : ℝ) ^ 2 / ε ^ 2) * Real.log (1 / δ) := fun c cost hc ↦ by
    have hcr : (cost : ℝ) ≤ (c : ℝ) * (M : ℝ) * (n : ℝ) ^ 2 *
        (((Nat.ceil (1 / ε) : ℝ)) ^ 2 * (Nat.ceil (Real.log (1 / δ)) : ℝ)) := by
      exact_mod_cast (by simpa [mul_assoc] using hc :
        cost ≤ c * M * n ^ 2 * ((Nat.ceil (1 / ε)) ^ 2 * Nat.ceil (Real.log (1 / δ))))
    refine (hcr.trans (mul_le_mul_of_nonneg_left hfac (by positivity))).trans_eq ?_
    push_cast; ring
  exact ⟨hprob, hdiag, hmul 15000 _ hac, hmul 700 _ hrc⟩
end LinearTimeSelectionAndMain
end Papers.arxiv_2503_11099
