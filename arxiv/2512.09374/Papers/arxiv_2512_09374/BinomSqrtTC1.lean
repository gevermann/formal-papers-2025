module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.BinomSqrtTC1Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Correctness of `binomSqrtBlock`

Proves exact semantic evaluation (`binomSqrtBlock_eval`) for the 10-stage binomial
square-root threshold block defined in `BinomSqrtTC1Defs`.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib.Complexity Polynomial Matrix

section SqrtEval

private theorem binomSqrt_stages1to3 {p D : ℕ} [Fact p.Prime]
    {P : (ZMod p)[X]} (x : Fin (binomSqrtWidth p D) → Bool)
    (hx : EncodesPolyVec (D := D) P x) :
    let b1 := LayeredBlock.oneLayer (fun dst src => sq1WW p D dst.val src.val)
      (fun dst => sq1Th p D dst.val) (fun dst => sq1Neg p D dst.val) 1 (sq1_fanIn p D)
    let b2 := LayeredBlock.oneLayer (fun dst src => sq2WW p D dst.val src.val)
      (fun dst => sq2Th p D dst.val) (fun _ => false) (2 * D + 2) (sq2_fanIn p D)
    let b3 := LayeredBlock.oneLayer (fun dst src => sq3WW p D dst.val src.val)
      (fun dst => sq3Th p D dst.val) (fun _ => false) 3 (sq3_fanIn p D)
    let x3 := b3.eval (b2.eval (b1.eval x))
    let isMinEven : ℕ → Prop := fun d0 => (∀ m < 2 * d0, P.coeff m = 0) ∧ P.coeff (2 * d0) ≠ 0
    (∀ d0 : Fin (D + 1),
      x3 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val)) ∧
    (∀ (d0 : Fin (D + 1)) (c0 : Fin p) (j : Fin (D + 1)) (c : Fin p),
      let w := D + 1 + (((d0.val * p + c0.val) * (D + 1) + j.val) * p + c.val)
      x3 ⟨w, by
        have hQuad_le := sqrtQuad_le_bank p D
        dsimp only [binomSqrtWidth_eq]
        have h1 : d0.val * p + c0.val < (D + 1) * p := by nlinarith only [d0.isLt, c0.isLt]
        have h2 : (d0.val * p + c0.val) * (D + 1) + j.val < (D + 1) * p * (D + 1) := by
          nlinarith only [h1, j.isLt]
        have h3 : ((d0.val * p + c0.val) * (D + 1) + j.val) * p + c.val <
            (D + 1) * p * (D + 1) * p := by nlinarith only [h2, c.isLt]
        omega⟩ =
        decide (1 ≤ c0.val ∧ 1 ≤ j.val ∧ isMinEven d0.val ∧
          (P.coeff (2 * d0.val)).val = c0.val ∧
          (P.coeff (2 * d0.val + j.val)).val = c.val)) := by
  intro b1 b2 b3 x3 isMinEven
  have hpr : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpr.two_le
  have hp0 : 0 < p := hpr.pos
  have hnotp : ¬ p < 2 := by omega
  have hD1 : 0 < D + 1 := Nat.succ_pos D
  have hWP_le := sqrtWP_add_le_bank (D := D) hp2
  have hQuad_le := sqrtQuad_le_bank p D
  let x1 := b1.eval x
  let x2 := b2.eval x1
  have hsingle : ∀ (y : Fin (binomSqrtWidth p D) → Bool) (s0 : ℕ) (hs0 : s0 < binomSqrtWidth p D),
      (∑ src : Fin (binomSqrtWidth p D), (if src.val = s0 then 1 else 0) * (y src).toNat) =
        (y ⟨s0, hs0⟩).toNat := fun y s0 hs0 => by
    rw [Finset.sum_eq_single ⟨s0, hs0⟩]
    · simp
    · intro src _ hne; simp [show src.val ≠ s0 from fun h => hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Stage 1: `x1` preserves `P[m, c]` and sets `nz[m] = decide (P.coeff m ≠ 0)`.
  have hx1_P : ∀ (m : Fin (3 * D + 1)) (c : Fin p),
      x1 ⟨m.val * p + c.val, by
        dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le; nlinarith only [hWP_le,
          m.isLt, c.isLt]⟩ =
        decide ((P.coeff m.val).val = c.val) := by
    intro m c
    have hlt : m.val * p + c.val < sqrtWP p D := by
      dsimp only [sqrtWP_eq]; nlinarith only [m.isLt, c.isLt]
    have hltW : m.val * p + c.val < binomSqrtWidth p D := by dsimp only [binomSqrtWidth_eq]; omega
    dsimp only [x1, b1]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq1WW_eq, sq1Th_eq, sq1Neg_eq]
    have hnot_ge : ¬ sqrtWP p D ≤ m.val * p + c.val := by omega
    simp only [hnotp, hlt, hnot_ge, false_and, ↓reduceIte, ite_self, decide_false, Bool.false_xor]
    rw [hsingle x _ hltW, hx m c hltW]
    cases decide ((P.coeff m.val).val = c.val) <;> rfl
  have hx1_nz : ∀ (m : Fin (3 * D + 1)),
      x1 ⟨sqrtWP p D + m.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ =
        decide (P.coeff m.val ≠ 0) := by
    intro m
    have hge : ¬ sqrtWP p D + m.val < sqrtWP p D := by omega
    have hlt : sqrtWP p D + m.val < sqrtWP p D + (3 * D + 1) := by omega
    have hmp : m.val * p < binomSqrtWidth p D := by
      dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le; nlinarith only [hWP_le, hp0,
        m.isLt]
    dsimp only [x1, b1]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq1WW_eq, sq1Th_eq, sq1Neg_eq]
    simp only [hnotp, hge, hlt, Nat.le_add_right, and_self, decide_true, Nat.add_sub_cancel_left,
      ↓reduceIte, Bool.true_xor]
    rw [hsingle x (m.val * p) hmp]
    have hx0 := hx m ⟨0, hp0⟩ (by simpa using hmp)
    simp only [add_zero] at hx0
    rw [hx0]
    have hiff : (P.coeff m.val).val = 0 ↔ P.coeff m.val = 0 := by
      constructor
      · intro h; rw [← ZMod.natCast_zmod_val (P.coeff m.val), h]; simp
      · intro h; rw [h]; simp
    by_cases h0 : P.coeff m.val = 0 <;> simp [h0, hiff]
  -- Stage 2: `x2` sets `isMinEven[d0]` on `0 .. D` and shifts `P[m, c]` to `D + 1 + m*p + c`.
  have hx2_min : ∀ d0 : Fin (D + 1),
      x2 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) := by
    intro d0
    dsimp only [x2, b2]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq2WW_eq, sq2Th_eq]
    simp only [hnotp, d0.isLt, ↓reduceIte, Bool.false_xor]
    simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]
    have h2d_lt : 2 * d0.val < 3 * D + 1 := by omega
    have hr_w : sqrtWP p D + 2 * d0.val < binomSqrtWidth p D := by
      dsimp only [binomSqrtWidth_eq]; omega
    have hright : (∑ src : Fin (binomSqrtWidth p D),
        (if src.val = sqrtWP p D + 2 * d0.val then 1 else 0) * (x1 src).toNat) =
        (decide (P.coeff (2 * d0.val) ≠ 0)).toNat := by
      rw [hsingle x1 _ hr_w, hx1_nz ⟨2 * d0.val, h2d_lt⟩]
    have hleft : (∑ src : Fin (binomSqrtWidth p D),
        (if src.val < 2 * d0.val * p ∧ src.val % p = 0 then 1 else 0) * (x1 src).toNat) =
        ∑ m : Fin (2 * d0.val), (decide (P.coeff m.val = 0)).toNat := by
      symm
      refine Finset.sum_bij_ne_zero
        (fun m _ _ => ⟨m.val * p, by
          dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le
          nlinarith only [hWP_le, hp0, m.isLt, d0.isLt]⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun a _ _ b _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_right hp0 (congrArg Fin.val h)))
        (fun src _ hnz => by
          have hc : src.val < 2 * d0.val * p ∧ src.val % p = 0 := by
            by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
          have hm_lt : src.val / p < 2 * d0.val :=
            Nat.div_lt_of_lt_mul (mul_comm (2 * d0.val) p ▸ hc.1)
          have hsrc_eq : src.val / p * p = src.val := by
            have hd := Nat.div_add_mod src.val p; rw [hc.2, add_zero, mul_comm] at hd; exact hd
          refine ⟨⟨src.val / p, hm_lt⟩, Finset.mem_univ _, ?_, Fin.ext hsrc_eq⟩
          have hP1 := hx1_P ⟨src.val / p, by omega⟩ ⟨0, hp0⟩
          have hfin : (⟨src.val / p * p + 0, by
              dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le
              nlinarith only [hWP_le, hp0, hm_lt, d0.isLt]⟩ :
              Fin (binomSqrtWidth p D)) = src := Fin.ext (by dsimp; omega)
          rw [hfin] at hP1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc), one_mul, hP1] at hnz
          intro h0; exact hnz (by
            have hne : (P.coeff (src.val / p)).val ≠ 0 := by
              intro hz; have : P.coeff (src.val / p) = 0 := by
                rw [← ZMod.natCast_zmod_val (P.coeff (src.val / p)), hz]; simp
              simp [this] at h0
            simp [hne]))
        (fun m _ _ => by
          have h1 : m.val * p < 2 * d0.val * p := Nat.mul_lt_mul_of_pos_right m.isLt hp0
          have h2 : m.val * p % p = 0 := Nat.mul_mod_left m.val p
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩), one_mul]
          have hP1 := hx1_P ⟨m.val, by omega⟩ ⟨0, hp0⟩
          simp only [add_zero] at hP1
          rw [hP1]
          have hiff : (P.coeff m.val).val = 0 ↔ P.coeff m.val = 0 := by
            constructor
            · intro h; rw [← ZMod.natCast_zmod_val (P.coeff m.val), h]; simp
            · intro h; rw [h]; simp
          by_cases h0 : P.coeff m.val = 0 <;> simp [h0, hiff])
    rw [hleft, hright]
    apply decide_eq_decide.mpr
    have hsum_le : ∑ m : Fin (2 * d0.val), (decide (P.coeff m.val = 0)).toNat ≤ 2 * d0.val := by
      calc _ ≤ ∑ _m : Fin (2 * d0.val), 1 :=
            Finset.sum_le_sum fun m _ => by cases decide (P.coeff m.val = 0) <;> simp
        _ = 2 * d0.val := by simp
    constructor
    · intro hge
      have hnz_eq : (decide (P.coeff (2 * d0.val) ≠ 0)).toNat = 1 := by
        cases h : decide (P.coeff (2 * d0.val) ≠ 0) <;> simp [h] at hge ⊢; omega
      have hsum_eq : ∑ m : Fin (2 * d0.val), (decide (P.coeff m.val = 0)).toNat = 2 * d0.val := by
        omega
      refine ⟨fun m hm => ?_, of_decide_eq_true (by
        cases h : decide (P.coeff (2 * d0.val) ≠ 0) <;> simp [h] at hnz_eq ⊢)⟩
      by_contra hne
      have hlt_sum : ∑ i : Fin (2 * d0.val), (decide (P.coeff i.val = 0)).toNat < 2 * d0.val := by
        have h1 : ∑ i : Fin (2 * d0.val), (decide (P.coeff i.val = 0)).toNat <
            ∑ _i : Fin (2 * d0.val), 1 :=
          Finset.sum_lt_sum (fun i _ => by cases decide (P.coeff i.val = 0) <;> simp)
            ⟨⟨m, hm⟩, Finset.mem_univ _, by simp [hne]⟩
        simpa using h1
      omega
    · rintro ⟨hall, hnz⟩
      have hsum_eq : ∑ m : Fin (2 * d0.val), (decide (P.coeff m.val = 0)).toNat = 2 * d0.val := by
        calc _ = ∑ _m : Fin (2 * d0.val), 1 :=
              Finset.sum_congr rfl fun m _ => by simp [hall m.val m.isLt]
          _ = 2 * d0.val := by simp
      rw [hsum_eq, decide_eq_true hnz]; simp
  have hx2_P : ∀ (m : Fin (3 * D + 1)) (c : Fin p),
      x2 ⟨D + 1 + m.val * p + c.val, by
        dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le; nlinarith only [hWP_le,
          m.isLt, c.isLt]⟩ =
        decide ((P.coeff m.val).val = c.val) := by
    intro m c
    have hlt : m.val * p + c.val < sqrtWP p D := by
      dsimp only [sqrtWP_eq]; nlinarith only [m.isLt, c.isLt]
    have hge : ¬ D + 1 + m.val * p + c.val < D + 1 := by omega
    have hlt2 : D + 1 + m.val * p + c.val < D + 1 + sqrtWP p D := by omega
    have hsub : D + 1 + m.val * p + c.val - (D + 1) = m.val * p + c.val := by omega
    have hsrcW : m.val * p + c.val < binomSqrtWidth p D := by dsimp only [binomSqrtWidth_eq]; omega
    dsimp only [x2, b2]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq2WW_eq, sq2Th_eq]
    simp only [hnotp, hge, hlt2, ↓reduceIte, Bool.false_xor, hsub]
    rw [hsingle x1 _ hsrcW, hx1_P m c]
    cases decide ((P.coeff m.val).val = c.val) <;> rfl
  refine ⟨?_, ?_⟩
  · intro d0; dsimp only [x3, b3]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq3WW_eq, sq3Th_eq]; simp only [hnotp, d0.isLt, ↓reduceIte, Bool.false_xor]
    rw [hsingle x2 d0.val (by dsimp only [binomSqrtWidth_eq]; omega), hx2_min d0]
    cases decide (isMinEven d0.val) <;> rfl
  · intro d0 c0 j c
    have h1 : d0.val * p + c0.val < (D + 1) * p := by nlinarith only [d0.isLt, c0.isLt]
    have h2 : (d0.val * p + c0.val) * (D + 1) + j.val < (D + 1) * p * (D + 1) := by
      nlinarith only [h1, j.isLt]
    have h3 : ((d0.val * p + c0.val) * (D + 1) + j.val) * p + c.val <
        (D + 1) * p * (D + 1) * p := by nlinarith only [h2, c.isLt]
    set rel := ((d0.val * p + c0.val) * (D + 1) + j.val) * p + c.val
    have hc_dec : rel % p = c.val := mul_add_mod_right c.isLt
    have hr1_dec : rel / p = (d0.val * p + c0.val) * (D + 1) + j.val := mul_add_div_right hp0 c.isLt
    have hj_dec : rel / p % (D + 1) = j.val := by rw [hr1_dec]; exact mul_add_mod_right j.isLt
    have hr2_dec : rel / p / (D + 1) = d0.val * p + c0.val := by
      rw [hr1_dec]; exact mul_add_div_right hD1 j.isLt
    have hc0_dec : rel / p / (D + 1) % p = c0.val := by
      rw [hr2_dec]; exact mul_add_mod_right c0.isLt
    have hd0_dec : rel / p / (D + 1) / p = d0.val := by
      rw [hr2_dec]; exact mul_add_div_right hp0 c0.isLt
    dsimp only [x3, b3]
    change (LayeredBlock.oneLayer _ _ _ _ _).eval x2 ⟨D + 1 + rel, by
      dsimp only [binomSqrtWidth_eq]; omega⟩ = _
    rw [LayeredBlock.eval_oneLayer]
    have hge : ¬ D + 1 + rel < D + 1 := by omega
    have hlt : D + 1 + rel < D + 1 + (D + 1) * p * (D + 1) * p := by omega
    have hth3 : sq3Th p D (D + 1 + rel) = 3 := by dsimp only [sq3Th_eq]; simp [hnotp, hge, hlt]
    have hww3 : ∀ src : Fin (binomSqrtWidth p D),
        sq3WW p D (D + 1 + rel) src.val =
          if 1 ≤ c0.val ∧ 1 ≤ j.val then
            (if src.val = d0.val then 1 else 0) +
            (if src.val = D + 1 + 2 * d0.val * p + c0.val then 1 else 0) +
            (if src.val = D + 1 + (2 * d0.val + j.val) * p + c.val then 1 else 0)
          else 0 := fun src => by
      dsimp only [sq3WW_eq]
      simp only [hnotp, hge, hlt, Nat.add_sub_cancel_left, ↓reduceIte, hc_dec, hj_dec, hc0_dec,
        hd0_dec]
    simp only [Bool.false_xor, hth3, hww3]
    by_cases hcj : 1 ≤ c0.val ∧ 1 ≤ j.val
    · simp only [hcj, true_and, ↓reduceIte]
      have hsp : ∀ src : Fin (binomSqrtWidth p D),
          (((if src.val = d0.val then 1 else 0) +
            (if src.val = D + 1 + 2 * d0.val * p + c0.val then 1 else 0)) +
            (if src.val = D + 1 + (2 * d0.val + j.val) * p + c.val then 1 else 0)) *
            (x2 src).toNat =
          (if src.val = d0.val then 1 else 0) * (x2 src).toNat +
          (if src.val = D + 1 + 2 * d0.val * p + c0.val then 1 else 0) * (x2 src).toNat +
          (if src.val = D + 1 + (2 * d0.val + j.val) * p + c.val then 1 else 0) *
            (x2 src).toNat := fun _ => by ring
      simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hw1 : d0.val < binomSqrtWidth p D := by dsimp only [binomSqrtWidth_eq]; omega
      have hw2 : D + 1 + 2 * d0.val * p + c0.val < binomSqrtWidth p D := by
        dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le; nlinarith only [hWP_le,
          d0.isLt, c0.isLt]
      have hw3 : D + 1 + (2 * d0.val + j.val) * p + c.val < binomSqrtWidth p D := by
        dsimp only [binomSqrtWidth_eq]; dsimp only [sqrtWP_eq] at hWP_le
        nlinarith only [hWP_le, d0.isLt, j.isLt, c.isLt]
      rw [hsingle x2 _ hw1, hsingle x2 _ hw2, hsingle x2 _ hw3, hx2_min d0,
        hx2_P ⟨2 * d0.val, by omega⟩ c0, hx2_P ⟨2 * d0.val + j.val, by omega⟩ c]
      by_cases ha : isMinEven d0.val <;>
        by_cases hb : (P.coeff (2 * d0.val)).val = c0.val <;>
        by_cases hc : (P.coeff (2 * d0.val + j.val)).val = c.val <;>
        simp [ha, hb, hc]
    · simp only [hcj, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      have hfalse : ¬ (1 ≤ c0.val ∧ 1 ≤ j.val ∧ isMinEven d0.val ∧
          (P.coeff (2 * d0.val)).val = c0.val ∧ (P.coeff (2 * d0.val + j.val)).val = c.val) :=
        fun h => hcj ⟨h.1, h.2.1⟩
      simp [hfalse]

/-- **Exact Semantic Correctness of `binomSqrtBlock`**: for prime `p > 2 * D` and `f^2 = P` in
`(ZMod p)[X]`, wire `k ≤ D` of `(binomSqrtBlock p D).eval x` equals `decide (f.coeff k ≠ 0)`. -/
theorem binomSqrtBlock_eval {p D : ℕ} [Fact p.Prime] (hp : 2 * D < p)
    {f P : (ZMod p)[X]} (hsq : f ^ 2 = P) (x : Fin (binomSqrtWidth p D) → Bool)
    (hx : EncodesPolyVec (D := D) P x) (k : Fin (D + 1)) :
    (binomSqrtBlock p D).eval x ⟨k.val, by unfold binomSqrtWidth; omega⟩ =
      decide (f.coeff k.val ≠ 0) := by
  have hpr : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hpr.two_le
  have hp0 : 0 < p := hpr.pos
  have hnotp : ¬ p < 2 := by omega
  have hD1 : 0 < D + 1 := Nat.succ_pos D
  have hWimm_pos : 0 < sqrtWimm p D := by dsimp only [sqrtWimm_eq, immWidth_eq]; omega
  have hMs_pos : 0 < sqrtMsum p D := by dsimp only [sqrtMsum_eq]; omega
  have hQuad_le := sqrtQuad_le_bank p D
  have hCmp_le := sqrtCmp_le_bank p D
  let b1 := LayeredBlock.oneLayer (fun dst src => sq1WW p D dst.val src.val)
    (fun dst => sq1Th p D dst.val) (fun dst => sq1Neg p D dst.val) 1 (sq1_fanIn p D)
  let b2 := LayeredBlock.oneLayer (fun dst src => sq2WW p D dst.val src.val)
    (fun dst => sq2Th p D dst.val) (fun _ => false) (2 * D + 2) (sq2_fanIn p D)
  let b3 := LayeredBlock.oneLayer (fun dst src => sq3WW p D dst.val src.val)
    (fun dst => sq3Th p D dst.val) (fun _ => false) 3 (sq3_fanIn p D)
  let b4 := LayeredBlock.oneLayer (fun dst src => sq4WW p D dst.val src.val)
    (fun dst => sq4Th p D dst.val) (fun _ => false) ((D + 1) * p ^ 2 + 1) (sq4_fanIn p D)
  let b5 : LayeredBlock (binomSqrtWidth p D) :=
    (LayeredBlock.parRep (K := D + 1) (W := sqrtWimm p D) (D := sqrtLog D * 4)
      (fun _ => immZModBlock p (D + 1) (sqrtLog D))
      (fun _ => (immZModBlock_depth p (D + 1) (sqrtLog D)).trans (Nat.mul_comm ..))
      (immStepFanIn p (D + 1))
      (fun _ => immZModBlock_fanInBound p (D + 1) (sqrtLog D))).shift (D + 1)
  let b6 := LayeredBlock.oneLayer (fun dst src => sq6WW p D dst.val src.val)
    (fun dst => sq6Th p D dst.val) (fun dst => sq6Neg p D dst.val)
    ((D + 1) * p ^ 2 + 1) (sq6_fanIn p D)
  let b7 := LayeredBlock.oneLayer (fun dst src => sq7WW p D dst.val src.val)
    (fun dst => sq7Th p D dst.val) (fun _ => false) 2 (sq7_fanIn p D)
  let b8 := LayeredBlock.oneLayer (fun dst src => sq8WW p D dst.val src.val)
    (fun _ => 1) (fun _ => false) (sqrtMsum p D + 1) (sq8_fanIn p D)
  let b9 := LayeredBlock.oneLayer (fun dst src => sq9WW p D dst.val src.val)
    (fun dst => sq9Th p D dst.val) (fun _ => false) 2 (sq9_fanIn p D)
  let b10 := LayeredBlock.oneLayer (fun dst src => sq10WW p D dst.val src.val)
    (fun _ => 1) (fun _ => false) (D + 1) (sq10_fanIn p D)
  let x1 := b1.eval x; let x2 := b2.eval x1; let x3 := b3.eval x2; let x4 := b4.eval x3
  let x5 := b5.eval x4; let x6 := b6.eval x5; let x7 := b7.eval x6; let x8 := b8.eval x7
  let x9 := b9.eval x8
  have hsingle : ∀ (y : Fin (binomSqrtWidth p D) → Bool) (s0 : ℕ) (hs0 : s0 < binomSqrtWidth p D),
      (∑ src : Fin (binomSqrtWidth p D), (if src.val = s0 then 1 else 0) * (y src).toNat) =
        (y ⟨s0, hs0⟩).toNat := fun y s0 hs0 => by
    rw [Finset.sum_eq_single ⟨s0, hs0⟩]
    · simp
    · intro src _ hne; simp [show src.val ≠ s0 from fun h => hne (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  let isMinEven (d0 : ℕ) : Prop := (∀ m < 2 * d0, P.coeff m = 0) ∧ P.coeff (2 * d0) ≠ 0
  obtain ⟨hx3_min, hx3_quad⟩ := binomSqrt_stages1to3 x hx
  change ∀ d0 : Fin (D + 1),
    x3 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) at hx3_min
  change ∀ (d0 : Fin (D + 1)) (c0 : Fin p) (j : Fin (D + 1)) (c : Fin p),
    let w := D + 1 + (((d0.val * p + c0.val) * (D + 1) + j.val) * p + c.val)
    x3 ⟨w, by
      dsimp only [binomSqrtWidth_eq]
      have h1 : d0.val * p + c0.val < (D + 1) * p := by nlinarith only [d0.isLt, c0.isLt]
      have h2 : (d0.val * p + c0.val) * (D + 1) + j.val < (D + 1) * p * (D + 1) := by
        nlinarith only [h1, j.isLt]
      have h3 : ((d0.val * p + c0.val) * (D + 1) + j.val) * p + c.val <
          (D + 1) * p * (D + 1) * p := by nlinarith only [h2, c.isLt]
      omega⟩ =
      decide (1 ≤ c0.val ∧ 1 ≤ j.val ∧ isMinEven d0.val ∧
        (P.coeff (2 * d0.val)).val = c0.val ∧
        (P.coeff (2 * d0.val + j.val)).val = c.val) at hx3_quad
  -- Now split on whether ANY `d0 ≤ D` satisfies `isMinEven d0`!
  have hkeep_min : ∀ (d0 : Fin (D + 1)),
      x8 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) := by
    have hx4_m : ∀ d0 : Fin (D + 1),
        x4 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) :=
          fun d0 => by
      dsimp only [x4, b4]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [sq4WW_eq, sq4Th_eq]; simp only [hnotp, d0.isLt, ↓reduceIte, Bool.false_xor]
      rw [hsingle x3 d0.val (by dsimp only [binomSqrtWidth_eq]; omega), hx3_min d0]
      cases decide (isMinEven d0.val) <;> rfl
    have hx5_m : ∀ d0 : Fin (D + 1),
        x5 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) :=
          fun d0 => by
      dsimp only [x5, b5]
      rw [LayeredBlock.eval_shift]
      simp only [d0.isLt, ↓reduceDIte]; exact hx4_m d0
    have hx6_m : ∀ d0 : Fin (D + 1),
        x6 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) :=
          fun d0 => by
      dsimp only [x6, b6]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [sq6WW_eq, sq6Th_eq, sq6Neg_eq]
      have hnot6 : ¬ (D + 1 ≤ d0.val ∧ d0.val < D + 1 + (D + 1) * sqrtMsum p D * 2) := by omega
      simp only [hnotp, d0.isLt, hnot6, ↓reduceIte, Bool.false_xor]
      rw [hsingle x5 d0.val (by dsimp only [binomSqrtWidth_eq]; omega), hx5_m d0]
      cases decide (isMinEven d0.val) <;> rfl
    have hx7_m : ∀ d0 : Fin (D + 1),
        x7 ⟨d0.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ = decide (isMinEven d0.val) :=
          fun d0 => by
      dsimp only [x7, b7]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [sq7WW_eq, sq7Th_eq]; simp only [hnotp, d0.isLt, ↓reduceIte, Bool.false_xor]
      rw [hsingle x6 d0.val (by dsimp only [binomSqrtWidth_eq]; omega), hx6_m d0]
      cases decide (isMinEven d0.val) <;> rfl
    intro d0; dsimp only [x8, b8]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq8WW_eq]; simp only [hnotp, d0.isLt, ↓reduceIte, Bool.false_xor]
    rw [hsingle x7 d0.val (by dsimp only [binomSqrtWidth_eq]; omega), hx7_m d0]
    cases decide (isMinEven d0.val) <;> rfl
  have hD1_le_Wimm : D + 1 ≤ sqrtWimm p D := by
    dsimp only [sqrtWimm_eq, immWidth_eq]
    have hpow : 1 ≤ 2 ^ sqrtLog D := Nat.one_le_two_pow
    have hD3 : D + 1 ≤ (D + 2) ^ 3 := by
      rw [show (D + 2) ^ 3 = (D + 2) * (D + 2) * (D + 2) by ring]; nlinarith
    have hp2 : 1 ≤ (p + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul hD3 hp2
    rw [mul_one] at hmul
    have h2l : 1 ≤ 2 * 2 ^ sqrtLog D := by omega
    have hmul2 := Nat.mul_le_mul_right ((D + 2) ^ 3 * (p + 1) ^ 2) h2l
    rw [one_mul, ← Nat.mul_assoc] at hmul2
    have htot := hmul.trans hmul2
    rw [show D + 1 + 1 = D + 2 by omega]
    omega
  -- Stage 9 & 10 reduction: wire `k` of `binomSqrtBlock` is
  -- `⋁_{d0 ≤ k} (isMinEven d0 ∧ x8[D+1+(k-d0)])`.
  have hx9_pair : ∀ (kk d0 : Fin (D + 1)),
      x9 ⟨kk.val * (D + 1) + d0.val, by
        have : kk.val * (D + 1) + d0.val < (D + 1) * (D + 1) := by
          nlinarith only [kk.isLt, d0.isLt]
        have hle : (D + 1) * (D + 1) ≤ (D + 1) * sqrtWimm p D := Nat.mul_le_mul_left _ hD1_le_Wimm
        dsimp only [binomSqrtWidth_eq]; omega⟩ =
        if d0.val ≤ kk.val then
          decide (isMinEven d0.val) && x8 ⟨D + 1 + (kk.val - d0.val), by
            dsimp only [binomSqrtWidth_eq]
            have := Nat.mul_le_mul_left (D + 1) hWimm_pos; omega⟩
        else false := by
    intro kk d0
    have hlt_sq : kk.val * (D + 1) + d0.val < (D + 1) * (D + 1) := by
      nlinarith only [kk.isLt, d0.isLt]
    have hk_dec : (kk.val * (D + 1) + d0.val) / (D + 1) = kk.val := mul_add_div_right hD1 d0.isLt
    have hd_dec : (kk.val * (D + 1) + d0.val) % (D + 1) = d0.val := mul_add_mod_right d0.isLt
    dsimp only [x9, b9]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq9WW_eq, sq9Th_eq]
    simp only [hnotp, hlt_sq, ↓reduceIte, Bool.false_xor, hk_dec, hd_dec]
    by_cases hdk : d0.val ≤ kk.val
    · simp only [hdk, ↓reduceIte]
      simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]
      have hw1 : d0.val < binomSqrtWidth p D := by dsimp only [binomSqrtWidth_eq]; omega
      have hw2 : D + 1 + (kk.val - d0.val) < binomSqrtWidth p D := by
        dsimp only [binomSqrtWidth_eq]
        have := Nat.mul_le_mul_left (D + 1) hWimm_pos; omega
      rw [hsingle x8 _ hw1, hsingle x8 _ hw2, hkeep_min d0]
      cases decide (isMinEven d0.val) <;> cases x8 ⟨D + 1 + (kk.val - d0.val), hw2⟩ <;> decide
    · simp [hdk]
  have hfinal_or : (binomSqrtBlock p D).eval x ⟨k.val, by dsimp only [binomSqrtWidth_eq]; omega⟩ =
      decide (∃ d0 : Fin (D + 1), d0.val ≤ k.val ∧ isMinEven d0.val ∧
        x8 ⟨D + 1 + (k.val - d0.val), by
          dsimp only [binomSqrtWidth_eq]
          have := Nat.mul_le_mul_left (D + 1) hWimm_pos; omega⟩ =
          true) := by
    have hev : (binomSqrtBlock p D).eval x = b10.eval x9 := by
      dsimp only [binomSqrtBlock_eq, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
        x1, x2, x3, x4, x5, x6, x7, x8, x9]
      simp only [LayeredBlock.eval_seq]
    rw [hev]; dsimp only [b10]; rw [LayeredBlock.eval_oneLayer]
    dsimp only [sq10WW_eq]; simp only [hnotp, k.isLt, ↓reduceIte, Bool.false_xor]
    apply decide_eq_decide.mpr
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (binomSqrtWidth p D),
          (if src.val < (D + 1) * (D + 1) ∧ src.val / (D + 1) = k.val ∧
              src.val % (D + 1) ≤ k.val then 1 else 0) * (x9 src).toNat := by omega
      obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : src.val < (D + 1) * (D + 1) ∧ src.val / (D + 1) = k.val ∧
          src.val % (D + 1) ≤ k.val := by
        by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
      let d0 : Fin (D + 1) := ⟨src.val % (D + 1), Nat.mod_lt _ hD1⟩
      have hsrc_eq : src = ⟨k.val * (D + 1) + d0.val, by
          have : k.val * (D + 1) + d0.val < (D + 1) * (D + 1) := by nlinarith [k.isLt, d0.isLt]
          have hle : (D + 1) * (D + 1) ≤ (D + 1) * sqrtWimm p D :=
            Nat.mul_le_mul_left _ hD1_le_Wimm
          dsimp only [binomSqrtWidth_eq]; omega⟩ := by
        apply Fin.ext; dsimp [d0]; have hd := Nat.div_add_mod src.val (D + 1)
        rw [hc.2.1, mul_comm] at hd; exact hd.symm
      have hx9t : x9 src = true := by
        by_contra hf; have hfl := Bool.eq_false_iff.mpr hf
        exact hnz (by rw [hfl, Bool.toNat_false, mul_zero])
      rw [hsrc_eq, hx9_pair k d0, ite_eq_left_of_eq_true _ _ (eq_true hc.2.2)] at hx9t
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx9t
      exact ⟨d0, hc.2.2, hx9t.1, hx9t.2⟩
    · rintro ⟨d0, hdk, hmin, hx8t⟩
      let w : Fin (binomSqrtWidth p D) := ⟨k.val * (D + 1) + d0.val, by
        have : k.val * (D + 1) + d0.val < (D + 1) * (D + 1) := by nlinarith [k.isLt, d0.isLt]
        have hle : (D + 1) * (D + 1) ≤ (D + 1) * sqrtWimm p D :=
          Nat.mul_le_mul_left _ hD1_le_Wimm
        dsimp only [binomSqrtWidth_eq]; omega⟩
      have hterm : 1 ≤ (if w.val < (D + 1) * (D + 1) ∧ w.val / (D + 1) = k.val ∧
          w.val % (D + 1) ≤ k.val then 1 else 0) * (x9 w).toNat := by
        have hlt_sq : w.val < (D + 1) * (D + 1) := by dsimp [w]; nlinarith [k.isLt, d0.isLt]
        have hd1 : w.val / (D + 1) = k.val := mul_add_div_right hD1 d0.isLt
        have hm1 : w.val % (D + 1) = d0.val := mul_add_mod_right d0.isLt
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt_sq, hd1, hm1 ▸ hdk⟩), one_mul]
        dsimp only [w]; rw [hx9_pair k d0, ite_eq_left_of_eq_true _ _ (eq_true hdk),
          decide_eq_true hmin, hx8t]; rfl
      exact hterm.trans (Finset.single_le_sum
        (f := fun src : Fin (binomSqrtWidth p D) =>
          (if src.val < (D + 1) * (D + 1) ∧ src.val / (D + 1) = k.val ∧
              src.val % (D + 1) ≤ k.val then 1 else 0) * (x9 src).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
  rw [hfinal_or]
  apply decide_eq_decide.mpr
  rw [pfaffian_coeff_ne_zero_iff_exists_minEven hp hsq k.val (Nat.lt_succ_iff.mp k.isLt)]
  -- If no `d0 ≤ D` satisfies `isMinEven`, both sides are `False`; otherwise let `dStar`
  -- be the unique one.
  by_cases hex : ∃ dStar : Fin (D + 1), isMinEven dStar.val
  · obtain ⟨dStar, hdStar⟩ := hex
    have hd_uniq : ∀ d0 : ℕ, isMinEven d0 → d0 = dStar.val := fun d0 hd0 => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hd0.2 (hdStar.1 (2 * d0) (by omega))
      · exact hdStar.2 (hd0.1 (2 * dStar.val) (by omega))
    -- Define `Q` for `dStar`, and prove
    -- `x8[D + 1 + u] = decide ((binomSqrtPoly p D Q).coeff u ≠ 0)`.
    let cStar : ZMod p := P.coeff (2 * dStar.val)
    let Q : (ZMod p)[X] :=
      ∑ j ∈ Finset.Ico 1 (D + 1), C (cStar⁻¹ * P.coeff (2 * dStar.val + j)) * X ^ j
    have hQ0 : Q.coeff 0 = 0 := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      exact Finset.sum_eq_zero fun j hj => by
        have := (Finset.mem_Ico.mp hj).1; simp [show 0 ≠ j by omega]
    have hQ_coeff : ∀ j, 1 ≤ j → j ≤ D → Q.coeff j = cStar⁻¹ * P.coeff (2 * dStar.val + j) :=
      fun j h1 h2 => by
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_Ico.mpr ⟨h1, by omega⟩) h
    let bankQ (r : Fin (D + 1)) : Fin (2 ^ sqrtLog D) →
        Matrix (Fin (D + 1)) (Fin (D + 1)) (ZMod p) :=
      fun q => if q.val < r.val then polyToeplitz D Q else 1
    -- Stage 4 encodes `bankQ r` in copy `r`.
    have hx4_bank : ∀ r : Fin (D + 1),
        EncodesZModBank (bankQ r)
          (fun i : Fin (sqrtWimm p D) => x4 ⟨D + 1 + (r.val * sqrtWimm p D + i.val), by
            dsimp only [binomSqrtWidth_eq]
            have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt i.isLt; omega⟩) := by
      intro r q u v val hr
      dsimp only [x4, b4]; rw [LayeredBlock.eval_oneLayer]
      have hpos : D + 1 + (r.val * sqrtWimm p D + zmodMatWire (D + 1) p q.val u.val v.val val.val) <
          binomSqrtWidth p D := by
        dsimp only [binomSqrtWidth_eq]
        have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt hr; omega
      have hge : ¬ D + 1 + (r.val * sqrtWimm p D +
          zmodMatWire (D + 1) p q.val u.val v.val val.val) < D + 1 := by omega
      have hdivR : (r.val * sqrtWimm p D +
          zmodMatWire (D + 1) p q.val u.val v.val val.val) / sqrtWimm p D = r.val :=
        mul_add_div_right hWimm_pos hr
      have hmodR : (r.val * sqrtWimm p D +
          zmodMatWire (D + 1) p q.val u.val v.val val.val) % sqrtWimm p D =
          zmodMatWire (D + 1) p q.val u.val v.val val.val := mul_add_mod_right hr
      have hzw_eq : zmodMatWire (D + 1) p q.val u.val v.val val.val =
          ((q.val * (D + 1) + u.val) * (D + 1) + v.val) * p + val.val := by
        dsimp only [zmodMatWire_eq]; ring
      have hval_dec : zmodMatWire (D + 1) p q.val u.val v.val val.val % p = val.val := by
        rw [hzw_eq]; exact mul_add_mod_right val.isLt
      have hr1_dec : zmodMatWire (D + 1) p q.val u.val v.val val.val / p =
          (q.val * (D + 1) + u.val) * (D + 1) + v.val := by
        rw [hzw_eq]; exact mul_add_div_right hp0 val.isLt
      have hv_dec : zmodMatWire (D + 1) p q.val u.val v.val val.val / p % (D + 1) = v.val := by
        rw [hr1_dec]; exact mul_add_mod_right v.isLt
      have hr2_dec : zmodMatWire (D + 1) p q.val u.val v.val val.val / p / (D + 1) =
          q.val * (D + 1) + u.val := by rw [hr1_dec]; exact mul_add_div_right hD1 v.isLt
      have hu_dec : zmodMatWire (D + 1) p q.val u.val v.val val.val / p / (D + 1) % (D + 1) =
          u.val := by rw [hr2_dec]; exact mul_add_mod_right u.isLt
      have hq_dec : zmodMatWire (D + 1) p q.val u.val v.val val.val / p / (D + 1) / (D + 1) =
          q.val := by rw [hr2_dec]; exact mul_add_div_right hD1 u.isLt
      dsimp only [sq4WW_eq, sq4Th_eq]
      simp only [hnotp, hge, hpos, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor,
        hdivR, hmodR, hval_dec, hv_dec, hu_dec, hq_dec]
      dsimp only [bankQ]
      by_cases hqr : q.val < r.val
      · simp only [hqr, true_and, ↓reduceIte, polyToeplitz_apply]
        by_cases hvu : v.val < u.val
        · have hvle : v.val ≤ u.val := hvu.le
          simp only [hvu, hvle, ↓reduceIte]
          apply decide_eq_decide.mpr
          have hc0_pos : 1 ≤ cStar.val := by
            have hnz : cStar ≠ 0 := hdStar.2
            by_contra h0; have : cStar.val = 0 := by omega
            exact hnz (by rw [← ZMod.natCast_zmod_val cStar, this]; simp)
          have hQval : (Q.coeff (u.val - v.val)).val =
              (modInvNat p cStar.val * (P.coeff (2 * dStar.val + (u.val - v.val))).val) % p := by
            rw [hQ_coeff (u.val - v.val) (by omega) (by omega)]
            have hcast : ((modInvNat p cStar.val *
                (P.coeff (2 * dStar.val + (u.val - v.val))).val : ℕ) : ZMod p) =
                cStar⁻¹ * P.coeff (2 * dStar.val + (u.val - v.val)) := by
              rw [Nat.cast_mul, modInvNat_cast_eq, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hcast, ZMod.val_natCast]
          constructor
          · intro hge1
            simp only [true_and, ↓reduceIte] at hge1
            have hpos1 : 0 < ∑ src : Fin (binomSqrtWidth p D),
                (if D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p then
                  if 1 ≤ (src.val - (D + 1)) / p / (D + 1) % p ∧
                      (src.val - (D + 1)) / p % (D + 1) = u.val - v.val ∧
                      modInvNat p ((src.val - (D + 1)) / p / (D + 1) % p) *
                        ((src.val - (D + 1)) % p) % p = val.val then 1 else 0
                else 0) * (x3 src).toNat := by omega
            obtain ⟨src, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos1)
            have hrng : D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p := by
              by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
            rw [ite_eq_left_of_eq_true _ _ (eq_true hrng)] at hnz
            have hcond : 1 ≤ (src.val - (D + 1)) / p / (D + 1) % p ∧
                (src.val - (D + 1)) / p % (D + 1) = u.val - v.val ∧
                modInvNat p ((src.val - (D + 1)) / p / (D + 1) % p) *
                  ((src.val - (D + 1)) % p) % p = val.val := by
              by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
            have hx3t : x3 src = true := by
              by_contra hf; have hfl := Bool.eq_false_iff.mpr hf
              exact hnz (by rw [hfl, Bool.toNat_false, mul_zero])
            set srel := src.val - (D + 1)
            have hsrel_lt : srel < (D + 1) * p * (D + 1) * p := by omega
            have hs1_lt : srel / p < (D + 1) * p * (D + 1) :=
              Nat.div_lt_of_lt_mul (mul_comm _ p ▸ hsrel_lt)
            have hs2_lt : srel / p / (D + 1) < (D + 1) * p :=
              Nat.div_lt_of_lt_mul (mul_comm _ (D + 1) ▸ hs1_lt)
            have hd0_lt : srel / p / (D + 1) / p < D + 1 :=
              Nat.div_lt_of_lt_mul (mul_comm _ p ▸ hs2_lt)
            let d0' : Fin (D + 1) := ⟨srel / p / (D + 1) / p, hd0_lt⟩
            let c0' : Fin p := ⟨srel / p / (D + 1) % p, Nat.mod_lt _ hp0⟩
            let j' : Fin (D + 1) := ⟨srel / p % (D + 1), Nat.mod_lt _ hD1⟩
            let c' : Fin p := ⟨srel % p, Nat.mod_lt _ hp0⟩
            have hsrc_eq : src = ⟨D + 1 + (((d0'.val * p + c0'.val) * (D + 1) + j'.val) * p +
                c'.val), by
                  dsimp only [binomSqrtWidth_eq]
                  have h1 : d0'.val * p + c0'.val < (D + 1) * p := by
                    nlinarith only [d0'.isLt, c0'.isLt]
                  have h2 : (d0'.val * p + c0'.val) * (D + 1) + j'.val < (D + 1) * p * (D + 1) :=
                    by nlinarith only [h1, j'.isLt]
                  have h3 : ((d0'.val * p + c0'.val) * (D + 1) + j'.val) * p + c'.val <
                      (D + 1) * p * (D + 1) * p := by nlinarith only [h2, c'.isLt]
                  omega⟩ := by
              apply Fin.ext; dsimp [d0', c0', j', c']
              have e1 := Nat.div_add_mod srel p
              have e2 := Nat.div_add_mod (srel / p) (D + 1)
              have e3 := Nat.div_add_mod (srel / p / (D + 1)) p
              have hs_eq : srel = ((srel / p / (D + 1) / p * p + srel / p / (D + 1) % p) *
                  (D + 1) + srel / p % (D + 1)) * p + srel % p := by
                conv_lhs => rw [← e1, ← e2, ← e3]
                ring
              have hs_def : srel = src.val - (D + 1) := rfl
              omega
            rw [hsrc_eq, hx3_quad d0' c0' j' c', decide_eq_true_eq] at hx3t
            have hd0_eq : d0'.val = dStar.val := hd_uniq d0'.val hx3t.2.2.1
            have hc0_eq : c0'.val = cStar.val := by rw [← hx3t.2.2.2.1, hd0_eq]
            have hc_eq : c'.val = (P.coeff (2 * dStar.val + (u.val - v.val))).val := by
              rw [← hx3t.2.2.2.2, hd0_eq, show j'.val = u.val - v.val from hcond.2.1]
            rw [hQval, ← hc0_eq, ← hc_eq]; exact hcond.2.2
          · intro hval_eq
            let jStar : Fin (D + 1) := ⟨u.val - v.val, by omega⟩
            let c0Star : Fin p := ⟨cStar.val, ZMod.val_lt _⟩
            let cStar' : Fin p := ⟨(P.coeff (2 * dStar.val + (u.val - v.val))).val, ZMod.val_lt _⟩
            let srel := ((dStar.val * p + c0Star.val) * (D + 1) + jStar.val) * p + cStar'.val
            have hsrel_lt : srel < (D + 1) * p * (D + 1) * p := by
              have h1 : dStar.val * p + c0Star.val < (D + 1) * p := by
                nlinarith only [dStar.isLt, c0Star.isLt]
              have h2 : (dStar.val * p + c0Star.val) * (D + 1) + jStar.val <
                  (D + 1) * p * (D + 1) := by nlinarith only [h1, jStar.isLt]
              dsimp only [srel]; nlinarith only [h2, cStar'.isLt]
            let w : Fin (binomSqrtWidth p D) :=
              ⟨D + 1 + srel, by dsimp only [binomSqrtWidth_eq]; omega⟩
            have hterm : 1 ≤ (if D + 1 ≤ w.val ∧ w.val < D + 1 + (D + 1) * p * (D + 1) * p then
                if 1 ≤ (w.val - (D + 1)) / p / (D + 1) % p ∧
                    (w.val - (D + 1)) / p % (D + 1) = u.val - v.val ∧
                    modInvNat p ((w.val - (D + 1)) / p / (D + 1) % p) *
                      ((w.val - (D + 1)) % p) % p = val.val then 1 else 0
                else 0) * (x3 w).toNat := by
              have h1 : D + 1 ≤ w.val ∧ w.val < D + 1 + (D + 1) * p * (D + 1) * p := by
                dsimp [w]; omega
              have hsub : w.val - (D + 1) = srel := Nat.add_sub_cancel_left _ _
              have hm1 : srel % p = cStar'.val := mul_add_mod_right cStar'.isLt
              have hd1 : srel / p = (dStar.val * p + c0Star.val) * (D + 1) + jStar.val :=
                mul_add_div_right hp0 cStar'.isLt
              have hm2 : srel / p % (D + 1) = jStar.val := by
                rw [hd1]; exact mul_add_mod_right jStar.isLt
              have hd2 : srel / p / (D + 1) = dStar.val * p + c0Star.val := by
                rw [hd1]; exact mul_add_div_right hD1 jStar.isLt
              have hm3 : srel / p / (D + 1) % p = c0Star.val := by
                rw [hd2]; exact mul_add_mod_right c0Star.isLt
              have hcond_w : 1 ≤ c0Star.val ∧ jStar.val = u.val - v.val ∧
                  modInvNat p c0Star.val * cStar'.val % p = val.val :=
                ⟨hc0_pos, rfl, hQval.symm.trans hval_eq⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), hsub, hm1, hm2, hm3,
                ite_eq_left_of_eq_true _ _ (eq_true hcond_w), one_mul]
              dsimp only [w, srel]
              rw [hx3_quad dStar c0Star jStar cStar']
              simp [hc0_pos, show 1 ≤ jStar.val by dsimp [jStar]; omega, hdStar, c0Star, cStar',
                jStar, cStar]
            exact hterm.trans (Finset.single_le_sum
              (f := fun src : Fin (binomSqrtWidth p D) =>
                (if D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p then
                  if 1 ≤ (src.val - (D + 1)) / p / (D + 1) % p ∧
                      (src.val - (D + 1)) / p % (D + 1) = u.val - v.val ∧
                      modInvNat p ((src.val - (D + 1)) / p / (D + 1) % p) *
                        ((src.val - (D + 1)) % p) % p = val.val then 1 else 0
                else 0) * (x3 src).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
        · simp only [hvu, ↓reduceIte]
          have h0 : (if v.val ≤ u.val then Q.coeff (u.val - v.val) else 0) = 0 := by
            by_cases hle : v.val ≤ u.val
            · have heq : u.val - v.val = 0 := by omega
              simp [hle, heq, hQ0]
            · simp [hle]
          rw [h0, ZMod.val_zero]
          by_cases hv0 : val.val = 0 <;> simp [hv0, Eq.comm]
      · simp only [hqr, false_and, q.isLt, ↓reduceIte, zero_mul, Finset.sum_const_zero,
          Matrix.one_apply]
        by_cases huv : u = v
        · subst huv; simp [ZMod.val_one'' (by omega : p ≠ 1), Eq.comm]
        · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          by_cases hv0 : val.val = 0 <;> simp [huv, hne, hv0, Eq.comm]
    -- Stage 5 computes `(polyToeplitz D Q) ^ r` in slot `0` of copy `r`.
    have hx5_pow : ∀ (r u : Fin (D + 1)) (v : Fin p),
        x5 ⟨D + 1 + (r.val * sqrtWimm p D + zmodMatWire (D + 1) p 0 u.val 0 v.val), by
          dsimp only [binomSqrtWidth_eq]
          have hzw : zmodMatWire (D + 1) p 0 u.val 0 v.val < sqrtWimm p D :=
            zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 v.isLt
          have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt hzw; omega⟩ =
          decide ((((polyToeplitz D Q) ^ r.val) u 0).val = v.val) := by
      intro r u v
      have hzw : zmodMatWire (D + 1) p 0 u.val 0 v.val < sqrtWimm p D :=
        zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 v.isLt
      have hge : ¬ D + 1 + (r.val * sqrtWimm p D + zmodMatWire (D + 1) p 0 u.val 0 v.val) <
          D + 1 := by omega
      dsimp only [x5, b5]; rw [LayeredBlock.eval_shift]
      simp only [hge, Nat.add_sub_cancel_left, ↓reduceDIte]
      have hev := LayeredBlock.eval_parRep
        (B := fun _ : Fin (D + 1) => immZModBlock p (D + 1) (sqrtLog D))
        (fun _ => (immZModBlock_depth p (D + 1) (sqrtLog D)).trans (Nat.mul_comm ..))
        (immStepFanIn p (D + 1))
        (fun _ => immZModBlock_fanInBound p (D + 1) (sqrtLog D))
        (fun i => x4 ⟨D + 1 + i.val, by
          rw [binomSqrtWidth_eq, sqrtWimm_eq]; have := i.isLt; omega⟩)
        r ⟨zmodMatWire (D + 1) p 0 u.val 0 v.val, hzw⟩
      rw [hev]
      have himm := immZModBlock_eval_prod hp2 hD1 (bankQ r)
        (fun i : Fin (sqrtWimm p D) => x4 ⟨D + 1 + (r.val * sqrtWimm p D + i.val), by
          dsimp only [binomSqrtWidth_eq]
          have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt i.isLt; omega⟩)
        (hx4_bank r) u 0 v
      rw [show (immZModBlock p (D + 1) (sqrtLog D)).eval
          (fun i => x4 ⟨D + 1 + (r.val * immWidth p (D + 1) (sqrtLog D) + i.val), _⟩)
          ⟨zmodMatWire (D + 1) p 0 u.val 0 v.val, hzw⟩ =
          decide (((List.ofFn (bankQ r)).prod u 0).val = v.val) from himm]
      have hprod_eq : (List.ofFn (bankQ r)).prod = (polyToeplitz D Q) ^ r.val := by
        have hlt : r.val < 2 ^ sqrtLog D := lt_trans r.isLt (lt_two_pow_sqrtLog D)
        have hlist : List.ofFn (bankQ r) =
            List.replicate r.val (polyToeplitz D Q) ++
              List.replicate (2 ^ sqrtLog D - r.val) 1 := by
          refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
          rw [List.getElem_ofFn, List.getElem_append]
          by_cases hi : i < r.val <;> simp [hi, bankQ]
        rw [hlist, List.prod_append, List.prod_replicate, List.prod_replicate, one_pow, mul_one]
      rw [hprod_eq]
    -- Stages 6, 7, 8 compute `decide ((binomSqrtPoly p D Q).coeff u ≠ 0)`!
    let rawS (u : Fin (D + 1)) : ℕ :=
      ∑ r : Fin (D + 1), (binomHalfNat p r.val * (((polyToeplitz D Q) ^ r.val) u 0).val) % p
    have hrawS_lt : ∀ u : Fin (D + 1), rawS u < sqrtMsum p D := fun u => by
      have : rawS u ≤ ∑ _r : Fin (D + 1), (p - 1) :=
        Finset.sum_le_sum fun r _ => by have := Nat.mod_lt (binomHalfNat p r.val *
          (((polyToeplitz D Q) ^ r.val) u 0).val) hp0; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      have : (D + 1) * (p - 1) ≤ (D + 1) * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      dsimp only [sqrtMsum_eq]; omega
    have hrawS_mod : ∀ u : Fin (D + 1),
        (rawS u % p = 0) ↔ (binomSqrtPoly p D Q).coeff u.val = 0 := fun u => by
      have hcast : ((rawS u : ℕ) : ZMod p) = (binomSqrtPoly p D Q).coeff u.val := by
        rw [binomSqrtPoly_coeff_eq_toeplitz]
        simp only [rawS, Nat.cast_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [ZMod.natCast_mod, Nat.cast_mul, binomHalfNat_cast_eq, ZMod.natCast_zmod_val]
      rw [← hcast, ← ZMod.natCast_mod, ZMod.natCast_eq_zero_iff]
      constructor
      · intro h0; rw [h0]; exact dvd_zero p
      · intro hdvd; exact Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt _ hp0)
    have hx6_cmp : ∀ (u : Fin (D + 1)) (val : Fin (sqrtMsum p D)) (side : Fin 2),
        x6 ⟨D + 1 + ((u.val * sqrtMsum p D + val.val) * 2 + side.val), by
          dsimp only [binomSqrtWidth_eq]
          have h1 : u.val * sqrtMsum p D + val.val < (D + 1) * sqrtMsum p D := by
            nlinarith only [u.isLt, val.isLt]
          have h2 : (u.val * sqrtMsum p D + val.val) * 2 + side.val <
              (D + 1) * sqrtMsum p D * 2 := by nlinarith only [h1, side.isLt]
          omega⟩ =
          if side.val = 0 then decide (val.val ≤ rawS u) else decide (rawS u ≤ val.val) := by
      intro u val side
      have h1 : u.val * sqrtMsum p D + val.val < (D + 1) * sqrtMsum p D := by
        nlinarith only [u.isLt, val.isLt]
      have h2 : (u.val * sqrtMsum p D + val.val) * 2 + side.val <
          (D + 1) * sqrtMsum p D * 2 := by nlinarith only [h1, side.isLt]
      set rel := (u.val * sqrtMsum p D + val.val) * 2 + side.val
      have hside_d : rel % 2 = side.val := mul_add_mod_right side.isLt
      have hdiv2_d : rel / 2 = u.val * sqrtMsum p D + val.val :=
        mul_add_div_right (by omega) side.isLt
      have hval_d : rel / 2 % sqrtMsum p D = val.val := by
        rw [hdiv2_d]; exact mul_add_mod_right val.isLt
      have hu_d : rel / 2 / sqrtMsum p D = u.val := by
        rw [hdiv2_d]; exact mul_add_div_right hMs_pos val.isLt
      have hge : ¬ D + 1 + rel < D + 1 := by omega
      have hlt : D + 1 + rel < D + 1 + (D + 1) * sqrtMsum p D * 2 := by omega
      dsimp only [x6, b6]
      change (LayeredBlock.oneLayer _ _ _ _ _).eval x5 ⟨D + 1 + rel, by
        dsimp only [binomSqrtWidth_eq]; omega⟩ = _
      rw [LayeredBlock.eval_oneLayer]
      dsimp only [sq6WW_eq, sq6Th_eq, sq6Neg_eq]
      simp only [hnotp, hge, hlt, Nat.le_add_right, and_self, Nat.add_sub_cancel_left, ↓reduceIte,
        hside_d, hval_d, hu_d]
      have hsum : (∑ src : Fin (binomSqrtWidth p D),
          (if D + 1 ≤ src.val ∧ src.val < binomSqrtWidth p D then
            if (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
                (src.val - (D + 1)) % sqrtWimm p D =
                  zmodMatWire (D + 1) p 0 u.val 0 ((src.val - (D + 1)) % sqrtWimm p D % p) then
              binomHalfNat p ((src.val - (D + 1)) / sqrtWimm p D) *
                ((src.val - (D + 1)) % sqrtWimm p D % p) % p
            else 0
          else 0) * (x5 src).toNat) = rawS u := by
        symm
        refine Finset.sum_bij_ne_zero
          (fun r _ _ => ⟨D + 1 + (r.val * sqrtWimm p D +
            zmodMatWire (D + 1) p 0 u.val 0 (((polyToeplitz D Q) ^ r.val) u 0).val), by
              dsimp only [binomSqrtWidth_eq]
              have hzw : zmodMatWire (D + 1) p 0 u.val 0
                  (((polyToeplitz D Q) ^ r.val) u 0).val < sqrtWimm p D :=
                zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 (ZMod.val_lt _)
              have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt hzw; omega⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun r₁ _ _ r₂ _ _ heq => by
            have hv := congrArg Fin.val heq; dsimp only at hv
            have h1' : r₁.val * sqrtWimm p D +
                zmodMatWire (D + 1) p 0 u.val 0 (((polyToeplitz D Q) ^ r₁.val) u 0).val =
                r₂.val * sqrtWimm p D +
                zmodMatWire (D + 1) p 0 u.val 0 (((polyToeplitz D Q) ^ r₂.val) u 0).val := by omega
            have hdiv := congrArg (· / sqrtWimm p D) h1'
            have hzw1 : zmodMatWire (D + 1) p 0 u.val 0
                (((polyToeplitz D Q) ^ r₁.val) u 0).val < sqrtWimm p D :=
              zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 (ZMod.val_lt _)
            have hzw2 : zmodMatWire (D + 1) p 0 u.val 0
                (((polyToeplitz D Q) ^ r₂.val) u 0).val < sqrtWimm p D :=
              zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 (ZMod.val_lt _)
            rw [mul_add_div_right hWimm_pos hzw1, mul_add_div_right hWimm_pos hzw2] at hdiv
            exact Fin.ext hdiv)
          (fun src _ hnz => by
            have hge' : D + 1 ≤ src.val ∧ src.val < binomSqrtWidth p D := by
              by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
            rw [ite_eq_left_of_eq_true _ _ (eq_true hge')] at hnz
            have hc : (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
                (src.val - (D + 1)) % sqrtWimm p D =
                  zmodMatWire (D + 1) p 0 u.val 0 ((src.val - (D + 1)) % sqrtWimm p D % p) := by
              by_contra h; exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
            have hx5t : x5 src = true := by
              by_contra hf; have hfl := Bool.eq_false_iff.mpr hf
              exact hnz (by rw [hfl, Bool.toNat_false, mul_zero])
            let r : Fin (D + 1) := ⟨(src.val - (D + 1)) / sqrtWimm p D, hc.1⟩
            let v : Fin p := ⟨(src.val - (D + 1)) % sqrtWimm p D % p, Nat.mod_lt _ hp0⟩
            have hsrc_eq : src = ⟨D + 1 + (r.val * sqrtWimm p D +
                zmodMatWire (D + 1) p 0 u.val 0 v.val), by
                  dsimp only [binomSqrtWidth_eq]
                  have hzw : zmodMatWire (D + 1) p 0 u.val 0 v.val < sqrtWimm p D :=
                    zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 v.isLt
                  have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt hzw; omega⟩ := by
              apply Fin.ext; dsimp [r, v]
              have hd := Nat.div_add_mod (src.val - (D + 1)) (sqrtWimm p D)
              rw [hc.2, mul_comm] at hd; omega
            rw [hsrc_eq, hx5_pow r u v, decide_eq_true_eq] at hx5t
            refine ⟨r, Finset.mem_univ r, ?_, ?_⟩
            · intro h0; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hnz
              exact hnz (by change (binomHalfNat p r.val * v.val) % p * _ = 0
                            rw [← hx5t, h0, zero_mul])
            · exact Fin.ext (by dsimp [r]; rw [hx5t]; exact (congrArg Fin.val hsrc_eq).symm))
          (fun r _ _ => by
            have hzw : zmodMatWire (D + 1) p 0 u.val 0
                (((polyToeplitz D Q) ^ r.val) u 0).val < sqrtWimm p D :=
              zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) u.isLt hD1 (ZMod.val_lt _)
            have hdiv := mul_add_div_right hWimm_pos hzw (a := r.val)
            have hmod := mul_add_mod_right hzw (a := r.val)
            have hzw_mod : zmodMatWire (D + 1) p 0 u.val 0
                (((polyToeplitz D Q) ^ r.val) u 0).val % p =
                (((polyToeplitz D Q) ^ r.val) u 0).val := by
              have hrew : zmodMatWire (D + 1) p 0 u.val 0
                  (((polyToeplitz D Q) ^ r.val) u 0).val =
                  ((0 * (D + 1) + u.val) * (D + 1) + 0) * p +
                    (((polyToeplitz D Q) ^ r.val) u 0).val := by dsimp only [zmodMatWire_eq]; ring
              rw [hrew]; exact mul_add_mod_right (ZMod.val_lt _)
            have hx5t := hx5_pow r u ⟨(((polyToeplitz D Q) ^ r.val) u 0).val, ZMod.val_lt _⟩
            simp only [decide_true] at hx5t
            have h1' : D + 1 ≤ D + 1 + (r.val * sqrtWimm p D +
                zmodMatWire (D + 1) p 0 u.val 0 (((polyToeplitz D Q) ^ r.val) u 0).val) ∧
                D + 1 + (r.val * sqrtWimm p D +
                  zmodMatWire (D + 1) p 0 u.val 0 (((polyToeplitz D Q) ^ r.val) u 0).val) <
                binomSqrtWidth p D := ⟨Nat.le_add_right _ _, by
                  dsimp only [binomSqrtWidth_eq]
                  have := LayeredBlock.mul_add_lt_mul (W := sqrtWimm p D) r.isLt hzw; omega⟩
            simp only [h1', Nat.add_sub_cancel_left, hdiv, hmod, hzw_mod, r.isLt, and_self,
              ↓reduceIte, hx5t, Bool.toNat_true, mul_one])
      rw [hsum]
      rcases side with ⟨_ | _ | _, hs'⟩
      · simp
      · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_true, Bool.true_xor]
        by_cases hle : rawS u ≤ val.val <;>
          simp [hle, show val.val + 1 ≤ rawS u ↔ ¬ rawS u ≤ val.val by omega]
      · omega
    have hx7_eq : ∀ (u : Fin (D + 1)) (val : Fin (sqrtMsum p D)),
        x7 ⟨D + 1 + (u.val * sqrtMsum p D + val.val), by
          dsimp only [binomSqrtWidth_eq]
          have h1 : u.val * sqrtMsum p D + val.val < (D + 1) * sqrtMsum p D := by
            nlinarith only [u.isLt, val.isLt]
          omega⟩ = decide (rawS u = val.val) := by
      intro u val
      have h1 : u.val * sqrtMsum p D + val.val < (D + 1) * sqrtMsum p D := by
        nlinarith only [u.isLt, val.isLt]
      have hge : ¬ D + 1 + (u.val * sqrtMsum p D + val.val) < D + 1 := by omega
      have hlt : D + 1 + (u.val * sqrtMsum p D + val.val) <
          D + 1 + (D + 1) * sqrtMsum p D := by omega
      dsimp only [x7, b7]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [sq7WW_eq, sq7Th_eq]
      simp only [hnotp, hge, hlt, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor]
      simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]
      have hw0 : D + 1 + 2 * (u.val * sqrtMsum p D + val.val) < binomSqrtWidth p D := by
        dsimp only [binomSqrtWidth_eq]; omega
      have hw1 : D + 1 + 2 * (u.val * sqrtMsum p D + val.val) + 1 < binomSqrtWidth p D := by
        dsimp only [binomSqrtWidth_eq]; omega
      rw [hsingle x6 _ hw0, hsingle x6 _ hw1]
      have h0 := hx6_cmp u val ⟨0, by omega⟩
      have h1' := hx6_cmp u val ⟨1, by omega⟩
      have he0 : (⟨D + 1 + 2 * (u.val * sqrtMsum p D + val.val), hw0⟩ :
          Fin (binomSqrtWidth p D)) =
          ⟨D + 1 + ((u.val * sqrtMsum p D + val.val) * 2 + 0), by
            dsimp only [binomSqrtWidth_eq]; omega⟩ := Fin.ext (by dsimp; omega)
      have he1 : (⟨D + 1 + 2 * (u.val * sqrtMsum p D + val.val) + 1, hw1⟩ :
          Fin (binomSqrtWidth p D)) =
          ⟨D + 1 + ((u.val * sqrtMsum p D + val.val) * 2 + 1), by
            dsimp only [binomSqrtWidth_eq]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [he0, he1, h0, h1']
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
      by_cases ha : val.val ≤ rawS u <;> by_cases hb : rawS u ≤ val.val
      · have heq : rawS u = val.val := by omega
        simp [heq]
      · have hne : rawS u ≠ val.val := by omega
        simp [ha, hb, hne]
      · have hne : rawS u ≠ val.val := by omega
        simp [ha, hb, hne]
      · omega
    have hx8_nz : ∀ u : Fin (D + 1),
        x8 ⟨D + 1 + u.val, by dsimp only [binomSqrtWidth_eq]; nlinarith only [hWimm_pos, u.isLt]⟩ =
          decide ((binomSqrtPoly p D Q).coeff u.val ≠ 0) := by
      intro u
      have hge : ¬ D + 1 + u.val < D + 1 := by omega
      have hlt : D + 1 + u.val < D + 1 + (D + 1) := by omega
      dsimp only [x8, b8]; rw [LayeredBlock.eval_oneLayer]
      dsimp only [sq8WW_eq]
      simp only [hnotp, hge, hlt, Nat.add_sub_cancel_left, ↓reduceIte, Bool.false_xor]
      let v0 : Fin (sqrtMsum p D) := ⟨rawS u, hrawS_lt u⟩
      let w0 : Fin (binomSqrtWidth p D) := ⟨D + 1 + (u.val * sqrtMsum p D + v0.val), by
        dsimp only [binomSqrtWidth_eq]
        have : u.val * sqrtMsum p D + v0.val < (D + 1) * sqrtMsum p D := by
          nlinarith only [u.isLt, v0.isLt]
        omega⟩
      have hsum : (∑ src : Fin (binomSqrtWidth p D),
          (if D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * sqrtMsum p D then
            if (src.val - (D + 1)) / sqrtMsum p D = u.val ∧
                (src.val - (D + 1)) % sqrtMsum p D % p ≠ 0 then 1 else 0
          else 0) * (x7 src).toNat) = if rawS u % p ≠ 0 then 1 else 0 := by
        rw [Finset.sum_eq_single w0]
        · have h1 : D + 1 ≤ w0.val ∧ w0.val < D + 1 + (D + 1) * sqrtMsum p D := by
            have hlt' : u.val * sqrtMsum p D + v0.val < (D + 1) * sqrtMsum p D := by
              nlinarith only [u.isLt, v0.isLt]
            dsimp [w0]; omega
          have hsub : w0.val - (D + 1) = u.val * sqrtMsum p D + v0.val :=
            Nat.add_sub_cancel_left _ _
          have hd1 := mul_add_div_right hMs_pos v0.isLt (a := u.val)
          have hm1 := mul_add_mod_right v0.isLt (a := u.val)
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), hsub, hd1, hm1]
          dsimp only [w0]; rw [hx7_eq u v0]; simp [v0]
        · intro src _ hne
          by_cases h1 : D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * sqrtMsum p D
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
            by_cases h2 : (src.val - (D + 1)) / sqrtMsum p D = u.val ∧
                (src.val - (D + 1)) % sqrtMsum p D % p ≠ 0
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), one_mul]
              let v' : Fin (sqrtMsum p D) :=
                ⟨(src.val - (D + 1)) % sqrtMsum p D, Nat.mod_lt _ hMs_pos⟩
              have hsrc_eq : src = ⟨D + 1 + (u.val * sqrtMsum p D + v'.val), by
                  dsimp only [binomSqrtWidth_eq]; nlinarith only [hCmp_le, u.isLt, v'.isLt]⟩ := by
                apply Fin.ext; dsimp [v']
                have hd := Nat.div_add_mod (src.val - (D + 1)) (sqrtMsum p D)
                rw [h2.1, mul_comm] at hd; omega
              have hvne : v'.val ≠ v0.val := fun he =>
                hne (Fin.ext (by rw [congrArg Fin.val hsrc_eq]; dsimp [w0]; rw [he]))
              rw [hsrc_eq, hx7_eq u v']; simp [show rawS u ≠ v'.val from hvne.symm]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), zero_mul]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
        · intro h; exact absurd (Finset.mem_univ w0) h
      rw [hsum]
      by_cases hmod : rawS u % p = 0
      · simp [hmod, (hrawS_mod u).mp hmod]
      · simp [hmod, mt (hrawS_mod u).mpr hmod]
    constructor
    · rintro ⟨d0, hdk, hmin, hx8t⟩
      have hd_eq : d0.val = dStar.val := hd_uniq d0.val hmin
      rw [hx8_nz ⟨k.val - d0.val, by omega⟩, decide_eq_true_eq] at hx8t
      refine ⟨d0.val, hdk, hmin.1, hmin.2, ?_⟩
      simpa only [hd_eq] using hx8t
    · rintro ⟨d0, hdk, h1, h2, hsqrt⟩
      have hd_eq : d0 = dStar.val := hd_uniq d0 ⟨h1, h2⟩
      refine ⟨⟨d0, by omega⟩, hdk, ⟨h1, h2⟩, ?_⟩
      rw [hx8_nz ⟨k.val - d0, by omega⟩, decide_eq_true_eq]
      dsimp only [Q, cStar]; rw [← hd_eq]; exact hsqrt
  · constructor
    · rintro ⟨d0, _, hmin, _⟩; exact absurd ⟨d0, hmin⟩ hex
    · rintro ⟨d0, hdk, h1, h2, _⟩; exact absurd ⟨⟨d0, by omega⟩, ⟨h1, h2⟩⟩ hex

end SqrtEval

end Papers.arxiv_2512_09374
