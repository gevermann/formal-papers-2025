module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgLinearComb

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.3(1): Linear-Time `O(m + n)` Word-RAM Solver for Degree-`≤ 1` Boolean CSPs

Certifies the deterministic `O(m + n)` `Cslib.WordRAM` program `deg1MaxCSPCode` solving
`maxCSP_k(F)` for any constraint family `F` with `familyDegree F ≤ 1`, its `minCSP_k(F)` dual, its
`O(n)` set-instance corollary when `familyMaxArity F ≤ 1`, and the `O(m + 1)` `k = 0` solver
`maxCSPInLinearPlusRate_zero` for arbitrary `F` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. `O(m + n)` Degree-`≤ 1` Solver (`deg1MaxCSPCode`) and Theorem 4.3(1) -/

/-- Unrolled argument accumulation over `t = 0 .. tLim - 1` for a constraint at `rPtr = 3`. -/
def deg1ArgLoopCode (F : ConstraintFamily) : ℕ → Code .standard 18
  | 0 => .op (.copy 0 0)
  | t + 1 =>
    let stepT : Code .standard 18 :=
      .seq (.op (.const 15 (t + 1))) <|
      .seq (.op (.bin .add 13 3 15)) <|
      .seq (.op (.load 11 13)) <|
      .seq (finLookupCode 9 12 15 (deg1PosFn F t) F.length) <|
      .seq (.op (.bin .add 13 5 11)) <|
      .seq (.op (.load 14 13)) <|
      .seq (.op (.bin .add 14 14 12)) <|
      .seq (.op (.store 13 14)) <|
      .seq (finLookupCode 9 12 15 (deg1NegFn F t) F.length) <|
      .seq (.op (.bin .add 13 6 11)) <|
      .seq (.op (.load 14 13)) <|
      .seq (.op (.bin .add 14 14 12)) <|
      .op (.store 13 14)
    .seq (deg1ArgLoopCode F t) <|
    .seq (.op (.const 15 t)) <|
    .branch (.lt 15 10) stepT (.op (.copy 0 0))

/-- One greedy argmax scan over `u = 0 .. n - 1` picking an unpicked variable of maximum score,
adding its score to `rAns = 17`, and marking `used[bestIdx] := 1`. -/
def deg1OneGreedyCode : Code .standard 18 :=
  let takeCandidate : Code .standard 18 :=
    .seq (.op (.const 3 1)) <|
    .seq (.op (.copy 9 2)) <|
    .op (.copy 10 12)
  let scanBody : Code .standard 18 :=
    .seq (.op (.bin .add 13 8 2)) <|
    .seq (.op (.load 11 13)) <|
    .seq (.op (.const 15 0)) <|
    .seq (.branch (.eq 11 15)
      (.seq (.op (.bin .add 13 7 2)) <|
       .seq (.op (.load 12 13)) <|
       .seq (.op (.const 15 0)) <|
       .branch (.eq 3 15)
         takeCandidate
         (.branch (.lt 10 12) takeCandidate (.op (.copy 0 0))))
      (.op (.copy 0 0))) <|
    .op (.bin .add 2 2 16)
  .seq (.op (.const 2 0)) <|
  .seq (.op (.const 3 0)) <|
  .seq (.op (.const 9 0)) <|
  .seq (.op (.const 10 0)) <|
  .seq (.loop (.lt 2 0) scanBody) <|
  .seq (.op (.bin .add 17 17 10)) <|
  .seq (.op (.bin .add 13 8 9)) <|
  .op (.store 13 16)

/-- Unrolled `s` greedy rounds. -/
def deg1GreedyRoundsCode : ℕ → Code .standard 18
  | 0 => .op (.copy 0 0)
  | s + 1 => .seq (deg1GreedyRoundsCode s) deg1OneGreedyCode

/-- Full `Code .standard 18` solver for `maxCSPVal k Φ` when `familyDegree F ≤ 1`, placing the
exact answer in register `17`. -/
def deg1MaxCSPCode (F : ConstraintFamily) (k : ℕ) : Code .standard 18 :=
  let R_max := familyMaxArity F
  let pass1Body : Code .standard 18 :=
    .seq (.op (.load 9 3)) <|
    .seq (finLookupCode 9 12 15 (deg1ConstFn F) F.length) <|
    .seq (.op (.bin .add 4 4 12)) <|
    .seq (finLookupCode 9 10 15 (deg1ArityFn F) F.length) <|
    .seq (deg1ArgLoopCode F R_max) <|
    .seq (.op (.bin .add 3 3 16)) <|
    .seq (.op (.bin .add 3 3 10)) <|
    .op (.bin .add 2 2 16)
  let pass2Body : Code .standard 18 :=
    .seq (.op (.bin .add 13 5 2)) <|
    .seq (.op (.load 12 13)) <|
    .seq (.op (.bin .add 14 10 12)) <|
    .seq (.op (.bin .add 13 6 2)) <|
    .seq (.op (.load 12 13)) <|
    .seq (.op (.bin .sub 14 14 12)) <|
    .seq (.op (.bin .add 13 7 2)) <|
    .seq (.op (.store 13 14)) <|
    .op (.bin .add 2 2 16)
  let mainBranch : Code .standard 18 :=
    .seq (.op (.const 15 0)) <|
    .seq (.op (.load 5 15)) <|
    .seq (.op (.bin .add 5 5 16)) <|
    .seq (.op (.bin .add 6 5 0)) <|
    .seq (.op (.bin .add 7 6 0)) <|
    .seq (.op (.bin .add 8 7 0)) <|
    .seq (.op (.const 2 0)) <|
    .seq (.op (.const 3 3)) <|
    .seq (.op (.const 4 0)) <|
    .seq (.loop (.lt 2 1) pass1Body) <|
    .seq (.op (.const 15 R_max)) <|
    .seq (.op (.bin .mul 10 15 1)) <|
    .seq (.op (.const 2 0)) <|
    .seq (.loop (.lt 2 0) pass2Body) <|
    .seq (.op (.copy 17 4)) <|
    .seq (deg1GreedyRoundsCode k) <|
    .seq (.op (.const 15 (k * R_max))) <|
    .seq (.op (.bin .mul 15 15 1)) <|
    .op (.bin .sub 17 17 15)
  .seq (.op (.const 16 1)) <|
  .seq (.op (.load 0 16)) <|
  .seq (.op (.const 15 2)) <|
  .seq (.op (.load 1 15)) <|
  .seq (.op (.const 11 k)) <|
  .branch (.lt 0 11)
    (.op (.const 17 0))
    mainBranch

private lemma mul_add_add_one_le {R q t m : ℕ} (hq : q < m) (ht : t < R) :
    R * q + t + 1 ≤ 2 * (R + 1) * (m + 1) := by
  nlinarith

private lemma exec_deg1ArgLoopCode {F : ConstraintFamily} {w : ℕ}
    (Φ : CSPInstance F) {q : ℕ} (hq : q < Φ.constraints.length)
    (basePos baseNeg : ℕ)
    (hbase_gt : (encodeCSPInstance Φ).length + 1 ≤ basePos)
    (hneg_eq : baseNeg = basePos + Φ.n)
    (hfit : Fits w (baseNeg + Φ.n + F.length + 2 * (familyMaxArity F + 1) *
      (Φ.constraints.length + 1) + 10))
    (tLim : ℕ) (htLim : tLim ≤ familyMaxArity F)
    (x : Data 18)
    (hmem_in : ∀ a < basePos, x.mem a = (Data.init (encodeCSPInstance Φ) : Data 18).mem a)
    (hmem_pos : ∀ u < Φ.n, x.mem (basePos + u) = deg1PosAcc (Φ.constraints.take q) u)
    (hmem_neg : ∀ u < Φ.n, x.mem (baseNeg + u) = deg1NegAcc (Φ.constraints.take q) u)
    (hmem_hi : ∀ a, baseNeg + Φ.n ≤ a → x.mem a = 0)
    (hr_ptr : x.regs 3 = constraintPtr Φ q)
    (hr_bp : x.regs 5 = basePos)
    (hr_bn : x.regs 6 = baseNeg)
    (hr_p : x.regs 9 = (Φ.constraints[q]'hq).predIdx.val)
    (hr_ar : x.regs 10 = (F[(Φ.constraints[q]'hq).predIdx]).arity) :
    ∃ y : Data 18,
      ExecWithin w (deg1ArgLoopCode F tLim) x y ((8 * F.length + 20) * tLim + 2) ∧
      (∀ a < basePos, y.mem a = (Data.init (encodeCSPInstance Φ) : Data 18).mem a) ∧
      (∀ u < Φ.n, y.mem (basePos + u) =
        deg1PosAcc (Φ.constraints.take q) u + deg1PosArgSum (Φ.constraints[q]'hq) tLim u) ∧
      (∀ u < Φ.n, y.mem (baseNeg + u) =
        deg1NegAcc (Φ.constraints.take q) u + deg1NegArgSum (Φ.constraints[q]'hq) tLim u) ∧
      (∀ a, baseNeg + Φ.n ≤ a → y.mem a = 0) ∧
      ∀ r : Fin 18, r.val ∉ ({11, 12, 13, 14, 15} : Finset ℕ) → y.regs r = x.regs r := by
  let c := Φ.constraints[q]'hq
  have hc_ptr := constraintPtr_le_length Φ (Nat.le_of_lt hq)
  have hprod_ge : familyMaxArity F + Φ.constraints.length + 2 ≤
      2 * (familyMaxArity F + 1) * (Φ.constraints.length + 1) := by nlinarith
  have hb_fits : ∀ v ≤ baseNeg + Φ.n + F.length + 2 * (familyMaxArity F + 1) *
      (Φ.constraints.length + 1) + 10, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hrec : ∀ s ≤ familyMaxArity F,
      ∃ y : Data 18,
        ExecWithin w (deg1ArgLoopCode F s) x y ((8 * F.length + 20) * s + 2) ∧
        (∀ a < basePos, y.mem a = (Data.init (encodeCSPInstance Φ) : Data 18).mem a) ∧
        (∀ u < Φ.n, y.mem (basePos + u) =
          deg1PosAcc (Φ.constraints.take q) u + deg1PosArgSum c s u) ∧
        (∀ u < Φ.n, y.mem (baseNeg + u) =
          deg1NegAcc (Φ.constraints.take q) u + deg1NegArgSum c s u) ∧
        (∀ a, baseNeg + Φ.n ≤ a → y.mem a = 0) ∧
        ∀ r : Fin 18, r.val ∉ ({11, 12, 13, 14, 15} : Finset ℕ) → y.regs r = x.regs r := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨x.set 0 (x.regs 0), (ExecWithin.copy (B := .standard)).mono (by omega), hmem_in,
        fun u hu ↦ by simp [hmem_pos u hu],
        fun u hu ↦ by simp [hmem_neg u hu],
        hmem_hi, fun r _ ↦ by by_cases h0 : r = 0 <;> simp [h0]⟩
    | succ t ih =>
      intro hs_le
      unfold deg1ArgLoopCode
      obtain ⟨z, ez, hz_in, hz_pos, hz_neg, hz_hi, hz_keep⟩ := ih (Nat.le_of_succ_le hs_le)
      have hkeep : ∀ (idx : ℕ) (hidx : idx < 18),
          idx ∉ ({11, 12, 13, 14, 15} : Finset ℕ) → z.regs ⟨idx, hidx⟩ = x.regs ⟨idx, hidx⟩ :=
        fun idx hidx hnot ↦ hz_keep ⟨idx, hidx⟩ hnot
      have hz_ptr : z.regs 3 = constraintPtr Φ q :=
        (hkeep 3 (by decide) (by decide)).trans hr_ptr
      have hz_bp : z.regs 5 = basePos := (hkeep 5 (by decide) (by decide)).trans hr_bp
      have hz_bn : z.regs 6 = baseNeg := (hkeep 6 (by decide) (by decide)).trans hr_bn
      have hz_p : z.regs 9 = c.predIdx.val := (hkeep 9 (by decide) (by decide)).trans hr_p
      have hz_ar : z.regs 10 = (F[c.predIdx]).arity :=
        (hkeep 10 (by decide) (by decide)).trans hr_ar
      let z1 := z.set 15 t
      have ez1 : ExecWithin (B := .standard) w (.op (.const 15 t)) z z1 1 :=
        ExecWithin.const (hb_fits t (by omega))
      by_cases ht_ar : t < (F[c.predIdx]).arity
      · have hc_lt : Cond.Holds (.lt 15 10) z1 := by
          rw [Cond.holds_lt]
          simp only [z1, Data.set_regs, Function.update_self,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 15), hz_ar]
          exact ht_ar
        let uVar := (c.vars ⟨t, ht_ar⟩).val
        have hu_lt : uVar < Φ.n := (c.vars ⟨t, ht_ar⟩).isLt
        have haddr_lt : constraintPtr Φ q + (t + 1) < basePos := by
          have hc_succ := constraintPtr_succ Φ hq
          have hc_next := constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
          rw [Nat.succ_eq_add_one] at hc_next
          dsimp only [c] at hc_succ ht_ar
          omega
        have hread_u : z1.mem (constraintPtr Φ q + (t + 1)) = uVar := by
          rw [show z1.mem = z.mem from rfl, hz_in _ haddr_lt,
            show constraintPtr Φ q + (t + 1) = constraintPtr Φ q + 1 + t from by omega]
          exact (init_mem_constraintPtr Φ hq).2 ⟨t, ht_ar⟩
        let s1 := z1.set 15 (t + 1)
        let s2 := s1.set 13 (constraintPtr Φ q + (t + 1))
        let s3 := s2.set 11 uVar
        have es1 : ExecWithin (B := .standard) w (.op (.const 15 (t + 1))) z1 s1 1 :=
          ExecWithin.const (hb_fits (t + 1) (by omega))
        have es2 : ExecWithin w (.op (.bin .add 13 3 15)) s1 s2 1 := by
          have hev : BinOp.add.eval (s1.regs 3) (s1.regs 15) = constraintPtr Φ q + (t + 1) := by
            simp [s1, z1, hz_ptr, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (s1.regs 3) (s1.regs 15)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [s2, hev] using (ExecWithin.bin hf : ExecWithin w _ s1 _ 1)
        have es3 : ExecWithin (B := .standard) w (.op (.load 11 13)) s2 s3 1 := by
          have hm : s2.mem (s2.regs 13) = uVar := by simp [s2, s1, hread_u]
          rw [show s3 = s2.set 11 (s2.mem (s2.regs 13)) by rw [hm]]
          exact ExecWithin.load
        have hs3_p : s3.regs 9 = c.predIdx.val := by simp [s3, s2, s1, z1, hz_p]
        obtain ⟨s4, es4, hs4_mem, hs4_val, hs4_f⟩ :=
          exec_finLookupCode (w := w) (9 : Fin 18) 12 15 (deg1PosFn F t) F.length s3
            (by decide) (by decide) (by decide)
            (by rw [hs3_p]; exact c.predIdx.isLt)
            (hb_fits F.length (by omega))
            (fun j _ ↦ by
              have : deg1PosFn F t j ≤ 1 := by
                rw [deg1PosFn_eq]
                by_cases hj' : j < F.length
                · by_cases ht' : t < (F[j]).arity
                  · have hb := deg1PosNeg_bounds_and_diff F ⟨j, hj'⟩ ⟨t, ht'⟩
                    simpa only [deg1PosFn_eq, hj', ht', ↓reduceDIte] using hb.1
                  · simp [hj', ht']
                · simp [hj']
              exact hb_fits _ (by omega))
        rw [hs3_p] at hs4_val
        have hs4_keep : ∀ r : Fin 18, r.val ∉ ({11, 12, 13, 14, 15} : Finset ℕ) →
            s4.regs r = z.regs r := fun r hr ↦ by
          rw [hs4_f r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))]
          simp [s3, s2, s1, z1,
            Function.update_of_ne (fun e : r = 11 ↦ hr (by subst e; decide)),
            Function.update_of_ne (fun e : r = 13 ↦ hr (by subst e; decide)),
            Function.update_of_ne (fun e : r = 15 ↦ hr (by subst e; decide))]
        have hs4_u : s4.regs 11 = uVar := by rw [hs4_f 11 (by decide) (by decide)]; simp [s3]
        have hs4_bp : s4.regs 5 = basePos := (hs4_keep 5 (by decide)).trans hz_bp
        have hs4_bn : s4.regs 6 = baseNeg := (hs4_keep 6 (by decide)).trans hz_bn
        let oldPos := deg1PosAcc (Φ.constraints.take q) uVar + deg1PosArgSum c t uVar
        have holdPos_le : oldPos ≤ familyMaxArity F * q + t := by
          have h1 := (deg1PosNegAcc_le (Φ.constraints.take q) uVar).1
          have h2 := (deg1PosNegArgSum_le c t uVar).1
          rw [List.length_take, Nat.min_eq_left hq.le] at h1
          omega
        have hvp_le : deg1PosFn F t c.predIdx.val ≤ 1 :=
          (deg1PosNeg_bounds_and_diff F c.predIdx ⟨t, ht_ar⟩).1
        let newPos := oldPos + deg1PosFn F t c.predIdx.val
        let s5 := s4.set 13 (basePos + uVar)
        let s6 := s5.set 14 oldPos
        let s7 := s6.set 14 newPos
        let s8 := s7.write (basePos + uVar) newPos
        have es5 : ExecWithin w (.op (.bin .add 13 5 11)) s4 s5 1 := by
          have hev : BinOp.add.eval (s4.regs 5) (s4.regs 11) = basePos + uVar := by
            simp [hs4_bp, hs4_u, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (s4.regs 5) (s4.regs 11)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [s5, hev] using (ExecWithin.bin hf : ExecWithin w _ s4 _ 1)
        have es6 : ExecWithin (B := .standard) w (.op (.load 14 13)) s5 s6 1 := by
          have hm : s5.mem (s5.regs 13) = oldPos := by
            simp [s5, hs4_mem, s3, s2, s1, z1, hz_pos uVar hu_lt, oldPos]
          rw [show s6 = s5.set 14 (s5.mem (s5.regs 13)) by rw [hm]]
          exact ExecWithin.load
        have es7 : ExecWithin w (.op (.bin .add 14 14 12)) s6 s7 1 := by
          have hev : BinOp.add.eval (s6.regs 14) (s6.regs 12) = newPos := by
            simp [s6, s5, hs4_val, newPos, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (s6.regs 14) (s6.regs 12)) := by
            rw [hev]
            have ht_R : t < familyMaxArity F :=
              lt_of_lt_of_le ht_ar (arity_get_le_familyMaxArity F c.predIdx)
            have hle_np : newPos ≤ 2 * (familyMaxArity F + 1) * (Φ.constraints.length + 1) :=
              (Nat.add_le_add holdPos_le hvp_le).trans (mul_add_add_one_le hq ht_R)
            exact hb_fits _ (by omega)
          simpa only [s7, hev] using (ExecWithin.bin hf : ExecWithin w _ s6 _ 1)
        have es8 : ExecWithin (B := .standard) w (.op (.store 13 14)) s7 s8 1 := by
          have ha : s7.regs 13 = basePos + uVar := by simp [s7, s6, s5]
          have hv : s7.regs 14 = newPos := by simp [s7]
          rw [show s8 = s7.write (s7.regs 13) (s7.regs 14) by rw [ha, hv]]
          exact ExecWithin.store
        have hs8_mem_eq : s8.mem = Function.update z.mem (basePos + uVar) newPos := by
          simp [s8, s7, s6, s5, hs4_mem, s3, s2, s1, z1]
        have hs8_keep : ∀ r : Fin 18, r.val ∉ ({11, 12, 13, 14, 15} : Finset ℕ) →
            s8.regs r = z.regs r := fun r hr ↦ by
          simp only [s8, s7, s6, s5, Data.write_regs, Data.set_regs,
            Function.update_of_ne (fun e : r = 13 ↦ hr (by subst e; decide)),
            Function.update_of_ne (fun e : r = 14 ↦ hr (by subst e; decide))]
          exact hs4_keep r hr
        have hs8_u : s8.regs 11 = uVar := by simp [s8, s7, s6, s5, hs4_u]
        have e18 : ∀ {tail : Code .standard 18} {y0 : Data 18} {tm : ℕ},
            ExecWithin w tail s8 y0 tm →
            ExecWithin w
              (.seq (.op (.const 15 (t + 1))) <|
               .seq (.op (.bin .add 13 3 15)) <|
               .seq (.op (.load 11 13)) <|
               .seq (finLookupCode 9 12 15 (deg1PosFn F t) F.length) <|
               .seq (.op (.bin .add 13 5 11)) <|
               .seq (.op (.load 14 13)) <|
               .seq (.op (.bin .add 14 14 12)) <|
               .seq (.op (.store 13 14)) tail) z1 y0 (4 * F.length + 8 + tm) := fun htail ↦
          (es1.seq (es2.seq (es3.seq (es4.seq (es5.seq (es6.seq (es7.seq (es8.seq htail)))))))).mono
            (by omega)
        generalize hq8_eq : s8 = q8 at e18 hs8_mem_eq hs8_keep hs8_u
        clear s8 s7 s6 s5 s4 s3 s2 s1 es1 es2 es3 es4 es5 es6 es7 es8
          hs3_p hs4_mem hs4_val hs4_f hs4_keep hs4_u hs4_bp hs4_bn hq8_eq
        have hq8_p : q8.regs 9 = c.predIdx.val := (hs8_keep 9 (by decide)).trans hz_p
        obtain ⟨s9, es9, hs9_mem, hs9_val, hs9_f⟩ :=
          exec_finLookupCode (w := w) (9 : Fin 18) 12 15 (deg1NegFn F t) F.length q8
            (by decide) (by decide) (by decide)
            (by rw [hq8_p]; exact c.predIdx.isLt)
            (hb_fits F.length (by omega))
            (fun j _ ↦ by
              have : deg1NegFn F t j ≤ 1 := by
                rw [deg1NegFn_eq]
                by_cases hj' : j < F.length
                · by_cases ht' : t < (F[j]).arity
                  · have hb := deg1PosNeg_bounds_and_diff F ⟨j, hj'⟩ ⟨t, ht'⟩
                    simpa only [deg1NegFn_eq, hj', ht', ↓reduceDIte] using hb.2.1
                  · simp [hj', ht']
                · simp [hj']
              exact hb_fits _ (by omega))
        rw [hq8_p] at hs9_val
        have hs9_u : s9.regs 11 = uVar := (hs9_f 11 (by decide) (by decide)).trans hs8_u
        have hs9_bn : s9.regs 6 = baseNeg :=
          (hs9_f 6 (by decide) (by decide)).trans ((hs8_keep 6 (by decide)).trans hz_bn)
        let oldNeg := deg1NegAcc (Φ.constraints.take q) uVar + deg1NegArgSum c t uVar
        have holdNeg_le : oldNeg ≤ familyMaxArity F * q + t := by
          have h1 := (deg1PosNegAcc_le (Φ.constraints.take q) uVar).2
          have h2 := (deg1PosNegArgSum_le c t uVar).2
          rw [List.length_take, Nat.min_eq_left hq.le] at h1
          omega
        have hvn_le : deg1NegFn F t c.predIdx.val ≤ 1 :=
          (deg1PosNeg_bounds_and_diff F c.predIdx ⟨t, ht_ar⟩).2.1
        let newNeg := oldNeg + deg1NegFn F t c.predIdx.val
        let s10 := s9.set 13 (baseNeg + uVar)
        let s11 := s10.set 14 oldNeg
        let s12 := s11.set 14 newNeg
        let y := s12.write (baseNeg + uVar) newNeg
        have es10 : ExecWithin w (.op (.bin .add 13 6 11)) s9 s10 1 := by
          have hev : BinOp.add.eval (s9.regs 6) (s9.regs 11) = baseNeg + uVar := by
            simp [hs9_bn, hs9_u, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (s9.regs 6) (s9.regs 11)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [s10, hev] using (ExecWithin.bin hf : ExecWithin w _ s9 _ 1)
        have es11 : ExecWithin (B := .standard) w (.op (.load 14 13)) s10 s11 1 := by
          have hm : s10.mem (s10.regs 13) = oldNeg := by
            have hne_addr : baseNeg + uVar ≠ basePos + uVar := by omega
            simp [s10, hs9_mem, hs8_mem_eq, Function.update_of_ne hne_addr, hz_neg uVar hu_lt,
              oldNeg]
          rw [show s11 = s10.set 14 (s10.mem (s10.regs 13)) by rw [hm]]
          exact ExecWithin.load
        have es12 : ExecWithin w (.op (.bin .add 14 14 12)) s11 s12 1 := by
          have hev : BinOp.add.eval (s11.regs 14) (s11.regs 12) = newNeg := by
            simp [s11, s10, hs9_val, newNeg, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (s11.regs 14) (s11.regs 12)) := by
            rw [hev]
            have ht_R : t < familyMaxArity F :=
              lt_of_lt_of_le ht_ar (arity_get_le_familyMaxArity F c.predIdx)
            have hle_nn : newNeg ≤ 2 * (familyMaxArity F + 1) * (Φ.constraints.length + 1) :=
              (Nat.add_le_add holdNeg_le hvn_le).trans (mul_add_add_one_le hq ht_R)
            exact hb_fits _ (by omega)
          simpa only [s12, hev] using (ExecWithin.bin hf : ExecWithin w _ s11 _ 1)
        have es13 : ExecWithin (B := .standard) w (.op (.store 13 14)) s12 y 1 := by
          have ha : s12.regs 13 = baseNeg + uVar := by simp [s12, s11, s10]
          have hv : s12.regs 14 = newNeg := by simp [s12]
          rw [show y = s12.write (s12.regs 13) (s12.regs 14) by rw [ha, hv]]
          exact ExecWithin.store
        have eBody := e18 (es9.seq (es10.seq (es11.seq (es12.seq es13))))
        have eBr := alg_branch_pos (c2 := .op (.copy 0 0)) hc_lt eBody
        have hymem : y.mem = Function.update (Function.update z.mem (basePos + uVar) newPos)
            (baseNeg + uVar) newNeg := by
          simp [y, s12, s11, s10, hs9_mem, hs8_mem_eq]
        dsimp only
        refine ⟨y, (ez.seq (ez1.seq eBr)).mono (by rw [Nat.mul_add, Nat.mul_one]; omega),
          fun a ha ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
        · rw [hymem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hz_in a ha
        · rw [hymem, Function.update_of_ne (by omega)]
          conv_rhs => rw [deg1PosArgSum_succ, dite_eq_left ht_ar]
          by_cases hEq : (c.vars ⟨t, ht_ar⟩).val = u
          · have hu_eq : u = uVar := hEq.symm
            subst hu_eq
            rw [Function.update_self, ite_eq_left rfl]
            dsimp only [newPos, oldPos]; omega
          · have hne_a : basePos + u ≠ basePos + uVar := by dsimp [uVar] at *; omega
            rw [Function.update_of_ne hne_a, hz_pos u hu, ite_eq_right hEq]
            omega
        · rw [hymem]
          conv_rhs => rw [deg1NegArgSum_succ, dite_eq_left ht_ar]
          by_cases hEq : (c.vars ⟨t, ht_ar⟩).val = u
          · have hu_eq : u = uVar := hEq.symm
            subst hu_eq
            rw [Function.update_self, ite_eq_left rfl]
            dsimp only [newNeg, oldNeg]; omega
          · have hne_a : baseNeg + u ≠ baseNeg + uVar := by dsimp [uVar] at *; omega
            have hne_b : baseNeg + u ≠ basePos + uVar := by omega
            rw [Function.update_of_ne hne_a, Function.update_of_ne hne_b, hz_neg u hu,
              ite_eq_right hEq]
            omega
        · rw [hymem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hz_hi a ha
        · simp only [y, s12, s11, s10, Data.write_regs, Data.set_regs,
            Function.update_of_ne (fun e : r = 13 ↦ hr (by subst e; decide)),
            Function.update_of_ne (fun e : r = 14 ↦ hr (by subst e; decide))]
          rw [hs9_f r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))]
          exact (hs8_keep r hr).trans (hz_keep r hr)
      · have hc_nlt : ¬Cond.Holds (.lt 15 10) z1 := by
          simp only [Cond.holds_lt, z1, Data.set_regs, Function.update_self,
            Function.update_of_ne (by decide : (10 : Fin 18) ≠ 15), hz_ar]
          exact ht_ar
        let y := z1.set 0 (z1.regs 0)
        dsimp only
        refine ⟨y,
          (ez.seq (ez1.seq (alg_branch_neg hc_nlt
            (ExecWithin.copy : ExecWithin w (.op (.copy 0 0)) z1 y 1)))).mono
            (by rw [Nat.mul_add, Nat.mul_one]; omega),
          hz_in, fun u hu ↦ ?_, fun u hu ↦ ?_, hz_hi, fun r hr ↦ ?_⟩
        · change z.mem (basePos + u) = _
          rw [hz_pos u hu, deg1PosArgSum_succ, dite_eq_right ht_ar, Nat.add_zero]
        · change z.mem (baseNeg + u) = _
          rw [hz_neg u hu, deg1NegArgSum_succ, dite_eq_right ht_ar, Nat.add_zero]
        · by_cases hr0 : r = 0
          · subst hr0; simp [y, z1, hz_keep 0 hr]
          · simp [y, z1, Function.update_of_ne hr0,
              Function.update_of_ne (fun e : r = 15 ↦ hr (by subst e; decide)), hz_keep r hr]
  exact hrec tLim htLim

private lemma exec_deg1OneGreedyCode {n w : ℕ}
    (score : Fin n → ℕ) (picked : Finset (Fin n)) (hcard : picked.card < n)
    (baseScore baseUsed topAcc maxVal : ℕ)
    (hsep : baseScore + n ≤ baseUsed)
    (hscore_le : ∀ u : Fin n, score u ≤ maxVal)
    (hfit : Fits w (baseUsed + n + topAcc + maxVal + 10))
    (x : Data 18)
    (hmem_sc : ∀ u : Fin n, x.mem (baseScore + u.val) = score u)
    (hmem_us : ∀ u : Fin n, x.mem (baseUsed + u.val) = if u ∈ picked then 1 else 0)
    (hr_n : x.regs 0 = n)
    (hr_bs : x.regs 7 = baseScore)
    (hr_bu : x.regs 8 = baseUsed)
    (hr_one : x.regs 16 = 1)
    (hr_ans : x.regs 17 = topAcc) :
    ∃ (uBest : Fin n) (y : Data 18),
      uBest ∉ picked ∧
      (∀ v : Fin n, v ∉ picked → score v ≤ score uBest) ∧
      ExecWithin w deg1OneGreedyCode x y (20 * n + 15) ∧
      (∀ u : Fin n, y.mem (baseScore + u.val) = score u) ∧
      (∀ u : Fin n, y.mem (baseUsed + u.val) = if u ∈ insert uBest picked then 1 else 0) ∧
      y.regs 0 = n ∧ y.regs 1 = x.regs 1 ∧ y.regs 7 = baseScore ∧ y.regs 8 = baseUsed ∧
      y.regs 16 = 1 ∧ y.regs 17 = topAcc + score uBest := by
  have hb_fits : ∀ v ≤ baseUsed + n + topAcc + maxVal + 10, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf1 : Fits w 1 := hb_fits 1 (by omega)
  let x1 := (((x.set 2 0).set 3 0).set 9 0).set 10 0
  have eInit : ∀ {tail : Code .standard 18} {z : Data 18} {tm : ℕ},
      ExecWithin w tail x1 z tm →
      ExecWithin w
        (.seq (.op (.const 2 0)) <|
         .seq (.op (.const 3 0)) <|
         .seq (.op (.const 9 0)) <|
         .seq (.op (.const 10 0)) tail) x z (4 + tm) := fun htail ↦
    ((ExecWithin.const (fits_zero w)).seq ((ExecWithin.const (fits_zero w)).seq
      ((ExecWithin.const (fits_zero w)).seq
        ((ExecWithin.const (fits_zero w)).seq htail)))).mono (by omega)
  let takeCand : Code .standard 18 :=
    .seq (.op (.const 3 1)) (.seq (.op (.copy 9 2)) (.op (.copy 10 12)))
  let P (s : Data 18) : Prop :=
    let idx := s.regs 2
    idx ≤ n ∧
    (∀ u : Fin n, s.mem (baseScore + u.val) = score u) ∧
    (∀ u : Fin n, s.mem (baseUsed + u.val) = if u ∈ picked then 1 else 0) ∧
    s.regs 0 = n ∧ s.regs 1 = x.regs 1 ∧ s.regs 7 = baseScore ∧ s.regs 8 = baseUsed ∧
    s.regs 16 = 1 ∧ s.regs 17 = topAcc ∧
    ((s.regs 3 = 0 ∧ ∀ (v : Fin n), v.val < idx → v ∈ picked) ∨
     (s.regs 3 = 1 ∧ ∃ u₀ : Fin n, u₀.val < idx ∧ u₀ ∉ picked ∧
       s.regs 9 = u₀.val ∧ s.regs 10 = score u₀ ∧
       ∀ v : Fin n, v.val < idx → v ∉ picked → score v ≤ score u₀))
  have hP_init : P x1 :=
    ⟨Nat.zero_le n, hmem_sc, hmem_us, hr_n,
      by simp [x1],
      hr_bs, hr_bu, hr_one, hr_ans,
      Or.inl ⟨by simp [x1], fun _ hv ↦ absurd hv (Nat.not_lt_zero _)⟩⟩
  have hP_step : ∀ s, P s → s.regs 2 < s.regs 0 →
      ∃ t, ExecWithin w
        (.seq (.op (.bin .add 13 8 2)) <|
         .seq (.op (.load 11 13)) <|
         .seq (.op (.const 15 0)) <|
         .seq (.branch (.eq 11 15)
           (.seq (.op (.bin .add 13 7 2)) <|
            .seq (.op (.load 12 13)) <|
            .seq (.op (.const 15 0)) <|
            .branch (.eq 3 15)
              takeCand
              (.branch (.lt 10 12) takeCand (.op (.copy 0 0))))
           (.op (.copy 0 0))) <|
         .op (.bin .add 2 2 16))
        s t 18 ∧ P t ∧ t.regs 2 = s.regs 2 + 1 := by
    intro s ⟨_, hs_sc, hs_us, hs_n, hs_r1, hs_bs, hs_bu, hs_one, hs_ans, hs_inv⟩ hlt_s
    let idx := s.regs 2
    have hidx_lt : idx < n := by rwa [hs_n] at hlt_s
    let curU : Fin n := ⟨idx, hidx_lt⟩
    let s1 := s.set 13 (baseUsed + idx)
    let usedBit := if curU ∈ picked then 1 else 0
    let s2 := s1.set 11 usedBit
    let s3 := s2.set 15 0
    have es1 : ExecWithin w (.op (.bin .add 13 8 2)) s s1 1 := by
      have hev : BinOp.add.eval (s.regs 8) (s.regs 2) = baseUsed + idx := by
        simp [hs_bu, idx, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (s.regs 8) (s.regs 2)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [s1, hev] using (ExecWithin.bin hf : ExecWithin w _ s _ 1)
    have es2 : ExecWithin (B := .standard) w (.op (.load 11 13)) s1 s2 1 := by
      have hm : s1.mem (s1.regs 13) = usedBit := by simp [s1, hs_us curU, usedBit, curU]
      rw [show s2 = s1.set 11 (s1.mem (s1.regs 13)) by rw [hm]]; exact ExecWithin.load
    have es3 : ExecWithin (B := .standard) w (.op (.const 15 0)) s2 s3 1 :=
      ExecWithin.const (fits_zero w)
    by_cases hmem_u : curU ∈ picked
    · have hc_us : ¬Cond.Holds (.eq 11 15) s3 := by
        simp [Cond.holds_eq, s3, s2, usedBit, hmem_u]
      let s4 := s3.set 0 (s3.regs 0)
      have es4 := alg_branch_neg
        (c1 := .seq (.op (.bin .add 13 7 2)) <|
          .seq (.op (.load 12 13)) <|
          .seq (.op (.const 15 0)) <|
          .branch (.eq 3 15) takeCand (.branch (.lt 10 12) takeCand (.op (.copy 0 0))))
        hc_us (ExecWithin.copy : ExecWithin w (.op (.copy 0 0)) s3 s4 1)
      let t := s4.set 2 (idx + 1)
      have et : ExecWithin w (.op (.bin .add 2 2 16)) s4 t 1 := by
        have hev : BinOp.add.eval (s4.regs 2) (s4.regs 16) = idx + 1 := by
          simp [s4, s3, s2, s1, idx, hs_one,
            BinOp.eval]
        have hf : Fits w (BinOp.add.eval (s4.regs 2) (s4.regs 16)) := by
          rw [hev]; exact hb_fits _ (by omega)
        simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ s4 _ 1)
      refine ⟨t, (es1.seq (es2.seq (es3.seq (es4.seq et)))).mono (by omega),
        ⟨Nat.succ_le_of_lt hidx_lt, hs_sc, hs_us,
          by simp [t, s4, s3, s2, s1, hs_n],
          by simp [t, s4, s3, s2, s1, hs_r1],
          by simp [t, s4, s3, s2, s1, hs_bs],
          by simp [t, s4, s3, s2, s1, hs_bu],
          by simp [t, s4, s3, s2, s1, hs_one],
          by simp [t, s4, s3, s2, s1, hs_ans],
          ?_⟩,
        by simp [t, idx]⟩
      rcases hs_inv with ⟨hf0, hall_in⟩ | ⟨hf1', u₀, hu₀_lt, hu₀_not, hr9, hr10, hmax⟩
      · refine Or.inl ⟨by simp [t, s4, s3, s2, s1,
            hf0], fun v hv ↦ ?_⟩
        simp only [t, Data.set_regs, Function.update_self] at hv
        by_cases hvi : v.val = idx
        · have : v = curU := Fin.ext hvi; exact this ▸ hmem_u
        · exact hall_in v (by omega)
      · refine Or.inr ⟨by simp [t, s4, s3, s2, s1,
            hf1'],
          u₀, by simp [t]; omega, hu₀_not,
          by simp [t, s4, s3, s2, s1, hr9],
          by simp [t, s4, s3, s2, s1, hr10],
          fun v hv hv_not ↦ ?_⟩
        simp only [t, Data.set_regs, Function.update_self] at hv
        by_cases hvi : v.val = idx
        · have : v = curU := Fin.ext hvi; exact absurd (this ▸ hmem_u) hv_not
        · exact hmax v (by omega) hv_not
    · have hc_us : Cond.Holds (.eq 11 15) s3 := by
        simp [Cond.holds_eq, s3, s2, usedBit, hmem_u]
      let u1 := s3.set 13 (baseScore + idx)
      let u2 := u1.set 12 (score curU)
      let u3 := u2.set 15 0
      have eu1 : ExecWithin w (.op (.bin .add 13 7 2)) s3 u1 1 := by
        have hev : BinOp.add.eval (s3.regs 7) (s3.regs 2) = baseScore + idx := by
          simp [s3, s2, s1, hs_bs, idx, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (s3.regs 7) (s3.regs 2)) := by
          rw [hev]; exact hb_fits _ (by omega)
        simpa only [u1, hev] using (ExecWithin.bin hf : ExecWithin w _ s3 _ 1)
      have eu2 : ExecWithin (B := .standard) w (.op (.load 12 13)) u1 u2 1 := by
        have hm : u1.mem (u1.regs 13) = score curU := by simp [u1, s3, s2, s1, hs_sc curU, curU]
        rw [show u2 = u1.set 12 (u1.mem (u1.regs 13)) by rw [hm]]; exact ExecWithin.load
      have eu3 : ExecWithin (B := .standard) w (.op (.const 15 0)) u2 u3 1 :=
        ExecWithin.const (fits_zero w)
      have eTake_u3 :
          ExecWithin w takeCand u3 (((u3.set 3 1).set 9 idx).set 10 (score curU)) 3 := by
        have hu3_2 : (u3.set 3 1).regs 2 = idx := by
          simp [u3, u2, u1, s3, s2, s1, idx]
        have hu3_12 : ((u3.set 3 1).set 9 idx).regs 12 = score curU := by
          simp [u3, u2]
        have c1 : ExecWithin (B := .standard) w (.op (.const 3 1)) u3 (u3.set 3 1) 1 :=
          ExecWithin.const hf1
        have c2 : ExecWithin (B := .standard) w (.op (.copy 9 2)) (u3.set 3 1)
            ((u3.set 3 1).set 9 idx) 1 := by rw [← hu3_2]; exact ExecWithin.copy
        have c3 : ExecWithin (B := .standard) w (.op (.copy 10 12)) ((u3.set 3 1).set 9 idx)
            (((u3.set 3 1).set 9 idx).set 10 (score curU)) 1 := by
          rw [← hu3_12]; exact ExecWithin.copy
        exact c1.seq (c2.seq c3)
      rcases hs_inv with ⟨hf0, hall_in⟩ | ⟨hf1', u₀, hu₀_lt, hu₀_not, hr9, hr10, hmax⟩
      · have hc_f0 : Cond.Holds (.eq 3 15) u3 := by
          simp [Cond.holds_eq, u3, u2, u1, s3, s2, s1,
            hf0]
        let u4 := ((u3.set 3 1).set 9 idx).set 10 (score curU)
        have eBr_in := alg_branch_pos (c2 := .branch (.lt 10 12) takeCand (.op (.copy 0 0)))
          hc_f0 eTake_u3
        have es4 := alg_branch_pos (c2 :=
          .op (.copy 0 0)) hc_us (eu1.seq (eu2.seq (eu3.seq eBr_in)))
        let t := u4.set 2 (idx + 1)
        have et : ExecWithin w (.op (.bin .add 2 2 16)) u4 t 1 := by
          have hev : BinOp.add.eval (u4.regs 2) (u4.regs 16) = idx + 1 := by
            simp [u4, u3, u2, u1, s3, s2, s1, idx,
              hs_one, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (u4.regs 2) (u4.regs 16)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ u4 _ 1)
        refine ⟨t, (es1.seq (es2.seq (es3.seq (es4.seq et)))).mono (by omega),
          ⟨Nat.succ_le_of_lt hidx_lt, hs_sc, hs_us,
            by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_n],
            by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_r1],
            by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_bs],
            by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_bu],
            by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_one],
            by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_ans],
            Or.inr ⟨by simp [t, u4], curU, by simp [t, curU], hmem_u,
              by simp [t, u4, curU], by simp [t, u4], fun v hv hv_not ↦ ?_⟩⟩,
          by simp [t, idx]⟩
        simp only [t, Data.set_regs, Function.update_self] at hv
        by_cases hvi : v.val = idx
        · have : v = curU := Fin.ext hvi; subst this; exact le_rfl
        · exact absurd (hall_in v (by omega)) hv_not
      · have hc_nf0 : ¬Cond.Holds (.eq 3 15) u3 := by
          simp [Cond.holds_eq, u3, u2, u1, s3, s2, s1, hf1']
        by_cases hlt_sc : score u₀ < score curU
        · have hc_lt : Cond.Holds (.lt 10 12) u3 := by
            simp [Cond.holds_lt, u3, u2, u1, s3, s2, s1, hr10, hlt_sc]
          let u4 := ((u3.set 3 1).set 9 idx).set 10 (score curU)
          have eBr_lt := alg_branch_pos (c2 := .op (.copy 0 0)) hc_lt eTake_u3
          have eBr_in := alg_branch_neg (c1 := takeCand) hc_nf0 eBr_lt
          have es4 := alg_branch_pos (c2 := .op (.copy 0 0)) hc_us
            (eu1.seq (eu2.seq (eu3.seq eBr_in)))
          let t := u4.set 2 (idx + 1)
          have et : ExecWithin w (.op (.bin .add 2 2 16)) u4 t 1 := by
            have hev : BinOp.add.eval (u4.regs 2) (u4.regs 16) = idx + 1 := by
              simp [u4, u3, u2, u1, s3, s2, s1, idx, hs_one, BinOp.eval]
            have hf : Fits w (BinOp.add.eval (u4.regs 2) (u4.regs 16)) := by
              rw [hev]; exact hb_fits _ (by omega)
            simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ u4 _ 1)
          refine ⟨t, (es1.seq (es2.seq (es3.seq (es4.seq et)))).mono (by omega),
            ⟨Nat.succ_le_of_lt hidx_lt, hs_sc, hs_us,
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_n],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_r1],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_bs],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_bu],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_one],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_ans],
              Or.inr ⟨by simp [t, u4], curU, by simp [t, curU], hmem_u,
                by simp [t, u4, curU], by simp [t, u4], fun v hv hv_not ↦ ?_⟩⟩,
            by simp [t, idx]⟩
          simp only [t, Data.set_regs, Function.update_self] at hv
          by_cases hvi : v.val = idx
          · have : v = curU := Fin.ext hvi; subst this; exact le_rfl
          · exact (hmax v (by omega) hv_not).trans hlt_sc.le
        · have hc_nlt : ¬Cond.Holds (.lt 10 12) u3 := by
            simp [Cond.holds_lt, u3, u2, u1, s3, s2, s1, hr10, hlt_sc]
          let u4 := u3.set 0 (u3.regs 0)
          have eBr_lt := alg_branch_neg (c1 := takeCand) hc_nlt
            (ExecWithin.copy : ExecWithin w (.op (.copy 0 0)) u3 u4 1)
          have eBr_in := alg_branch_neg (c1 := takeCand) hc_nf0 eBr_lt
          have es4 := alg_branch_pos (c2 := .op (.copy 0 0)) hc_us
            (eu1.seq (eu2.seq (eu3.seq eBr_in)))
          let t := u4.set 2 (idx + 1)
          have et : ExecWithin w (.op (.bin .add 2 2 16)) u4 t 1 := by
            have hev : BinOp.add.eval (u4.regs 2) (u4.regs 16) = idx + 1 := by
              simp [u4, u3, u2, u1, s3, s2, s1, idx, hs_one, BinOp.eval]
            have hf : Fits w (BinOp.add.eval (u4.regs 2) (u4.regs 16)) := by
              rw [hev]; exact hb_fits _ (by omega)
            simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ u4 _ 1)
          refine ⟨t, (es1.seq (es2.seq (es3.seq (es4.seq et)))).mono (by omega),
            ⟨Nat.succ_le_of_lt hidx_lt, hs_sc, hs_us,
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_n],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_r1],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_bs],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_bu],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_one],
              by simp [t, u4, u3, u2, u1, s3, s2, s1, hs_ans],
              Or.inr ⟨by simp [t, u4, u3, u2, u1, s3, s2, s1, hf1'],
                u₀, by simp [t]; omega, hu₀_not,
                by simp [t, u4, u3, u2, u1, s3, s2, s1, hr9],
                by simp [t, u4, u3, u2, u1, s3, s2, s1, hr10],
                fun v hv hv_not ↦ ?_⟩⟩,
            by simp [t, idx]⟩
          simp only [t, Data.set_regs, Function.update_self] at hv
          by_cases hvi : v.val = idx
          · have : v = curU := Fin.ext hvi; subst this; omega
          · exact hmax v (by omega) hv_not
  obtain ⟨z, ez, hz_P, hz_ge⟩ := alg_loop_count1 P (fun s hs ↦ hs.2.2.2.1) hP_step
    (by simp [x1]) hP_init
  obtain ⟨hz_le, hz_sc, hz_us, hz_n, hz_r1, hz_bs, hz_bu, hz_one, hz_ans, hz_inv⟩ := hz_P
  have hz_idx : z.regs 2 = n := le_antisymm hz_le (by rwa [hz_n] at hz_ge)
  rw [hz_idx] at hz_inv
  rcases hz_inv with ⟨_, hall_in⟩ | ⟨_, uBest, _, huBest_not, hr9, hr10, hmax⟩
  · exfalso
    have heq_univ : picked = Finset.univ :=
      Finset.eq_univ_of_forall fun v ↦ hall_in v v.isLt
    rw [heq_univ, Finset.card_univ, Fintype.card_fin] at hcard
    exact Nat.lt_irrefl n hcard
  · let z1 := z.set 17 (topAcc + score uBest)
    let z2 := z1.set 13 (baseUsed + uBest.val)
    let y := z2.write (baseUsed + uBest.val) 1
    have ez1 : ExecWithin w (.op (.bin .add 17 17 10)) z z1 1 := by
      have hev : BinOp.add.eval (z.regs 17) (z.regs 10) = topAcc + score uBest := by
        simp [hz_ans, hr10, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z.regs 17) (z.regs 10)) := by
        rw [hev]; have := hscore_le uBest; exact hb_fits _ (by omega)
      simpa only [z1, hev] using (ExecWithin.bin hf : ExecWithin w _ z _ 1)
    have ez2 : ExecWithin w (.op (.bin .add 13 8 9)) z1 z2 1 := by
      have hev : BinOp.add.eval (z1.regs 8) (z1.regs 9) = baseUsed + uBest.val := by
        simp [z1, hz_bu, hr9, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z1.regs 8) (z1.regs 9)) := by
        rw [hev]; exact hb_fits _ (by have := uBest.isLt; omega)
      simpa only [z2, hev] using (ExecWithin.bin hf : ExecWithin w _ z1 _ 1)
    have ey : ExecWithin (B := .standard) w (.op (.store 13 16)) z2 y 1 := by
      have ha : z2.regs 13 = baseUsed + uBest.val := by simp [z2]
      have hv : z2.regs 16 = 1 := by
        simp [z2, z1, hz_one]
      rw [show y = z2.write (z2.regs 13) (z2.regs 16) by rw [ha, hv]]; exact ExecWithin.store
    have hx1_2 : x1.regs 2 = 0 := by simp [x1]
    refine ⟨uBest, y, huBest_not, fun v hv ↦ hmax v v.isLt hv,
      (eInit (ez.seq (ez1.seq (ez2.seq ey)))).mono (by rw [hx1_2, Nat.sub_zero]; omega),
      fun u ↦ ?_, fun u ↦ ?_,
      by simp [y, z2, z1, hz_n],
      by simp [y, z2, z1, hz_r1],
      by simp [y, z2, z1, hz_bs],
      by simp [y, z2, z1, hz_bu],
      by simp [y, z2, z1, hz_one],
      by simp [y, z2, z1]⟩
    · have hne : baseScore + u.val ≠ baseUsed + uBest.val := by have := u.isLt; omega
      simp [y, z2, z1, Data.write_mem, Function.update_of_ne hne, hz_sc u]
    · by_cases hEq : u = uBest
      · subst hEq; simp [y, z2, z1, Data.write_mem]
      · have hne : baseUsed + u.val ≠ baseUsed + uBest.val := fun h ↦ hEq (Fin.ext (by omega))
        simp [y, z2, z1, Data.write_mem, Function.update_of_ne hne, hEq, hz_us u]

private lemma exec_deg1GreedyRoundsCode {n w : ℕ}
    (score : Fin n → ℕ) (baseScore baseUsed constVal maxVal : ℕ)
    (hsep : baseScore + n ≤ baseUsed)
    (hscore_le : ∀ u : Fin n, score u ≤ maxVal)
    (s : ℕ) (hs_le : s ≤ n)
    (hfit : Fits w (baseUsed + n + constVal + s * maxVal + maxVal + 10))
    (x : Data 18)
    (hmem_sc : ∀ u : Fin n, x.mem (baseScore + u.val) = score u)
    (hmem_us : ∀ u : Fin n, x.mem (baseUsed + u.val) = 0)
    (hr_n : x.regs 0 = n)
    (hr_bs : x.regs 7 = baseScore)
    (hr_bu : x.regs 8 = baseUsed)
    (hr_one : x.regs 16 = 1)
    (hr_ans : x.regs 17 = constVal) :
    ∃ (picked : Finset (Fin n)) (y : Data 18),
      picked.card = s ∧
      (∀ u ∈ picked, ∀ v ∉ picked, score v ≤ score u) ∧
      ExecWithin w (deg1GreedyRoundsCode s) x y (s * (20 * n + 15) + 1) ∧
      (∀ u : Fin n, y.mem (baseScore + u.val) = score u) ∧
      (∀ u : Fin n, y.mem (baseUsed + u.val) = if u ∈ picked then 1 else 0) ∧
      y.regs 0 = n ∧ y.regs 1 = x.regs 1 ∧ y.regs 7 = baseScore ∧ y.regs 8 = baseUsed ∧
      y.regs 16 = 1 ∧ y.regs 17 = constVal + ∑ u ∈ picked, score u := by
  induction s with
  | zero =>
    refine ⟨∅, x.set 0 (x.regs 0), Finset.card_empty,
      fun _ hu ↦ absurd hu (Finset.notMem_empty _),
      (ExecWithin.copy (B := .standard)).mono (by simp),
      hmem_sc, fun u ↦ by simp [hmem_us u],
      by simp [hr_n], by simp,
      by simp [hr_bs], by simp [hr_bu], by simp [hr_one], by simp [hr_ans]⟩
  | succ s ih =>
    obtain ⟨picked₀, z, hcard₀, hdom₀, ez, hz_sc, hz_us, hz_n, hz_r1, hz_bs, hz_bu, hz_one,
      hz_ans⟩ := ih (Nat.le_of_succ_le hs_le) (hfit.of_le (by rw [Nat.succ_mul]; omega))
    have hsum_le : ∑ u ∈ picked₀, score u ≤ s * maxVal := by
      calc ∑ u ∈ picked₀, score u ≤ ∑ _u ∈ picked₀, maxVal :=
            Finset.sum_le_sum fun u _ ↦ hscore_le u
        _ = picked₀.card * maxVal := by simp
        _ = s * maxVal := by rw [hcard₀]
    obtain ⟨uBest, y, hu_not, hu_max, ey, hy_sc, hy_us, hy_n, hy_r1, hy_bs, hy_bu, hy_one,
      hy_ans⟩ :=
      exec_deg1OneGreedyCode score picked₀ (by omega) baseScore baseUsed
        (constVal + ∑ u ∈ picked₀, score u) maxVal hsep hscore_le
        (hfit.of_le (by rw [Nat.succ_mul]; omega))
        z hz_sc hz_us hz_n hz_bs hz_bu hz_one hz_ans
    refine ⟨insert uBest picked₀, y,
      by rw [Finset.card_insert_of_notMem hu_not, hcard₀],
      fun u hu v hv ↦ ?_,
      (ez.seq ey).mono (by nlinarith),
      hy_sc, hy_us, hy_n, hy_r1.trans hz_r1, hy_bs, hy_bu, hy_one,
      by rw [hy_ans, Finset.sum_insert hu_not]; omega⟩
    have hv_not₀ : v ∉ picked₀ := fun hm ↦ hv (Finset.mem_insert_of_mem hm)
    rcases Finset.mem_insert.mp hu with rfl | hu₀
    · exact hu_max v hv_not₀
    · exact hdom₀ u hu₀ v hv_not₀

private def deg1Pass1Inv {F : ConstraintFamily} (Φ : CSPInstance F)
    (basePos baseNeg baseScore baseUsed : ℕ) (s : Data 18) : Prop :=
  let q := s.regs 2
  q ≤ Φ.constraints.length ∧
  (∀ a < basePos, s.mem a = (Data.init (encodeCSPInstance Φ) : Data 18).mem a) ∧
  (∀ u < Φ.n, s.mem (basePos + u) = deg1PosAcc (Φ.constraints.take q) u) ∧
  (∀ u < Φ.n, s.mem (baseNeg + u) = deg1NegAcc (Φ.constraints.take q) u) ∧
  (∀ a, baseNeg + Φ.n ≤ a → s.mem a = 0) ∧
  s.regs 0 = Φ.n ∧ s.regs 1 = Φ.constraints.length ∧ s.regs 3 = constraintPtr Φ q ∧
  s.regs 4 = deg1ConstAcc (Φ.constraints.take q) ∧
  s.regs 5 = basePos ∧ s.regs 6 = baseNeg ∧ s.regs 7 = baseScore ∧
  s.regs 8 = baseUsed ∧ s.regs 16 = 1

private lemma exec_deg1Pass1Step {F : ConstraintFamily} {w : ℕ} (Φ : CSPInstance F)
    (basePos baseNeg baseScore baseUsed : ℕ)
    (hbase_eq : basePos = (encodeCSPInstance Φ).length + 1)
    (hneg_eq : baseNeg = basePos + Φ.n)
    (hfit_arg : Fits w (baseNeg + Φ.n + F.length +
      2 * (familyMaxArity F + 1) * (Φ.constraints.length + 1) + 10))
    (s : Data 18) (hP : deg1Pass1Inv Φ basePos baseNeg baseScore baseUsed s)
    (hlt_q : s.regs 2 < s.regs 1) :
    ∃ t : Data 18,
      ExecWithin w
        (.seq (.op (.load 9 3)) <|
         .seq (finLookupCode 9 12 15 (deg1ConstFn F) F.length) <|
         .seq (.op (.bin .add 4 4 12)) <|
         .seq (finLookupCode 9 10 15 (deg1ArityFn F) F.length) <|
         .seq (deg1ArgLoopCode F (familyMaxArity F)) <|
         .seq (.op (.bin .add 3 3 16)) <|
         .seq (.op (.bin .add 3 3 10)) <|
         .op (.bin .add 2 2 16))
        s t (16 * F.length + (8 * F.length + 20) * familyMaxArity F + 15) ∧
      deg1Pass1Inv Φ basePos baseNeg baseScore baseUsed t ∧ t.regs 2 = s.regs 2 + 1 := by
  obtain ⟨_, hs_in, hs_pos, hs_neg, hs_hi, hs_n, hs_m, hs_ptr, hs_c, hs_bp, hs_bn, hs_bs,
    hs_bu, hs_one⟩ := hP
  let m := Φ.constraints.length
  let R_max := familyMaxArity F
  have hprod_ge : R_max + m + 2 ≤ 2 * (R_max + 1) * (m + 1) := by nlinarith
  have hb_fits : ∀ v ≤ baseNeg + Φ.n + F.length + 2 * (R_max + 1) * (m + 1) + 10, Fits w v :=
    fun _ hv ↦ hfit_arg.of_le hv
  have hf1 : Fits w 1 := hb_fits 1 (by omega)
  have hfF : Fits w F.length := hb_fits F.length (by omega)
  have hfR : Fits w R_max := hb_fits R_max (by omega)
  let q := s.regs 2
  have hq : q < m := by rwa [hs_m] at hlt_q
  let c := Φ.constraints[q]'hq
  have hptr_lt : constraintPtr Φ q < basePos := by
    have h1 := constraintPtr_succ Φ hq
    have h2 := constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
    rw [Nat.succ_eq_add_one] at h2
    omega
  let s1 := s.set 9 c.predIdx.val
  have es1 : ExecWithin (B := .standard) w (.op (.load 9 3)) s s1 1 := by
    have hm : s.mem (s.regs 3) = c.predIdx.val := by
      rw [hs_ptr, hs_in _ hptr_lt]; exact (init_mem_constraintPtr Φ hq).1
    rw [show s1 = s.set 9 (s.mem (s.regs 3)) by rw [hm]]; exact ExecWithin.load
  obtain ⟨s2, es2, hs2_mem, hs2_val, hs2_f⟩ :=
    exec_finLookupCode (w := w) (9 : Fin 18) 12 15 (deg1ConstFn F) F.length s1
      (by decide) (by decide) (by decide) (by simp [s1, c.predIdx.isLt]) hfF
      (fun j _ ↦ hf1.of_le (deg1ConstFn_le_one F j))
  have hs1_p : s1.regs 9 = c.predIdx.val := by simp [s1]
  rw [hs1_p] at hs2_val
  have hs2_c : s2.regs 4 = deg1ConstAcc (Φ.constraints.take q) :=
    (hs2_f 4 (by decide) (by decide)).trans
      (by simp only [s1, Data.set_regs, Function.update_of_ne (by decide : (4 : Fin 18) ≠ 9)];
          exact hs_c)
  have hc_le : deg1ConstAcc (Φ.constraints.take q) + deg1ConstFn F c.predIdx.val ≤ m := by
    have h1 : ∀ cs : List (CSPConstraint F Φ.n), deg1ConstAcc cs ≤ cs.length := fun cs ↦ by
      induction cs with
      | nil => simp
      | cons d ds ih =>
        have := deg1ConstFn_le_one F d.predIdx.val
        simp only [deg1ConstAcc_cons, List.length_cons]; omega
    have h2 := h1 (Φ.constraints.take q)
    rw [List.length_take] at h2
    have hmin : min q m ≤ m := Nat.min_le_right q m
    have h3 : deg1ConstFn F c.predIdx.val ≤ 1 := deg1ConstFn_le_one F c.predIdx.val
    dsimp only [m] at hmin ⊢; omega
  let s3 := s2.set 4 (deg1ConstAcc (Φ.constraints.take q) + deg1ConstFn F c.predIdx.val)
  have es3 : ExecWithin w (.op (.bin .add 4 4 12)) s2 s3 1 := by
    have hev : BinOp.add.eval (s2.regs 4) (s2.regs 12) =
        deg1ConstAcc (Φ.constraints.take q) + deg1ConstFn F c.predIdx.val := by
      simp [hs2_c, hs2_val, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (s2.regs 4) (s2.regs 12)) := by
      rw [hev]; exact hb_fits _ (by dsimp only [m, R_max] at hc_le hprod_ge ⊢; omega)
    simpa only [s3, hev] using (ExecWithin.bin hf : ExecWithin w _ s2 _ 1)
  have hs3_p : s3.regs 9 = c.predIdx.val := by
    simp [s3, (hs2_f 9 (by decide) (by decide)).trans hs1_p]
  obtain ⟨s4, es4, hs4_mem, hs4_ar, hs4_f⟩ :=
    exec_finLookupCode (w := w) (9 : Fin 18) 10 15 (deg1ArityFn F) F.length s3
      (by decide) (by decide) (by decide) (by rw [hs3_p]; exact c.predIdx.isLt) hfF
      (fun j _ ↦ hfR.of_le (deg1ArityFn_le F j))
  have har_eq : deg1ArityFn F c.predIdx.val = (F[c.predIdx]).arity :=
    deg1ArityFn_of_lt F c.predIdx.isLt
  rw [hs3_p, har_eq] at hs4_ar
  have hs4_keep : ∀ r : Fin 18, r.val ∉ ({4, 9, 10, 12, 15} : Finset ℕ) →
      s4.regs r = s.regs r := fun r hr ↦ by
    rw [hs4_f r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))]
    simp only [s3, Data.set_regs,
      Function.update_of_ne (fun e : r = 4 ↦ hr (by subst e; decide))]
    rw [hs2_f r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))]
    simp [s1, Function.update_of_ne (fun e : r = 9 ↦ hr (by subst e; decide))]
  have hs4_mem_s : s4.mem = s.mem := by simp [hs4_mem, s3, hs2_mem, s1]
  obtain ⟨s5, es5, hs5_in, hs5_pos, hs5_neg, hs5_hi, hs5_keep⟩ :=
    exec_deg1ArgLoopCode Φ hq basePos baseNeg (by omega) hneg_eq hfit_arg R_max le_rfl s4
      (by rw [hs4_mem_s]; exact hs_in) (by rw [hs4_mem_s]; exact hs_pos)
      (by rw [hs4_mem_s]; exact hs_neg) (by rw [hs4_mem_s]; exact hs_hi)
      ((hs4_keep 3 (by decide)).trans hs_ptr) ((hs4_keep 5 (by decide)).trans hs_bp)
      ((hs4_keep 6 (by decide)).trans hs_bn) ((hs4_f 9 (by decide) (by decide)).trans hs3_p)
      hs4_ar
  have hs5_ptr : s5.regs 3 = constraintPtr Φ q :=
    (hs5_keep 3 (by decide)).trans ((hs4_keep 3 (by decide)).trans hs_ptr)
  have hs5_ar : s5.regs 10 = (F[(Φ.constraints[q]'hq).predIdx]).arity :=
    (hs5_keep 10 (by decide)).trans hs4_ar
  have hs5_one : s5.regs 16 = 1 :=
    (hs5_keep 16 (by decide)).trans ((hs4_keep 16 (by decide)).trans hs_one)
  have hs5_q : s5.regs 2 = q :=
    (hs5_keep 2 (by decide)).trans ((hs4_keep 2 (by decide)).trans rfl)
  let s6 := s5.set 3 (constraintPtr Φ q + 1)
  let s7 := s6.set 3 (constraintPtr Φ (q + 1))
  let t := s7.set 2 (q + 1)
  have hptr_next_le : constraintPtr Φ (q + 1) ≤ (encodeCSPInstance Φ).length + 1 := by
    simpa only [Nat.succ_eq_add_one] using constraintPtr_le_length Φ (Nat.succ_le_of_lt hq)
  have hsucc_ptr := constraintPtr_succ Φ hq
  have es6 : ExecWithin w (.op (.bin .add 3 3 16)) s5 s6 1 := by
    have hev : BinOp.add.eval (s5.regs 3) (s5.regs 16) = constraintPtr Φ q + 1 := by
      simp [hs5_ptr, hs5_one, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (s5.regs 3) (s5.regs 16)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [s6, hev] using (ExecWithin.bin hf : ExecWithin w _ s5 _ 1)
  have es7 : ExecWithin w (.op (.bin .add 3 3 10)) s6 s7 1 := by
    have hev : BinOp.add.eval (s6.regs 3) (s6.regs 10) = constraintPtr Φ (q + 1) := by
      simp [s6, hs5_ar, BinOp.eval, hsucc_ptr]
    have hf : Fits w (BinOp.add.eval (s6.regs 3) (s6.regs 10)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [s7, hev] using (ExecWithin.bin hf : ExecWithin w _ s6 _ 1)
  have et : ExecWithin w (.op (.bin .add 2 2 16)) s7 t 1 := by
    have hev : BinOp.add.eval (s7.regs 2) (s7.regs 16) = q + 1 := by
      simp [s7, s6, hs5_q, hs5_one, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (s7.regs 2) (s7.regs 16)) := by
      rw [hev]; exact hb_fits _ (by dsimp only [m, R_max] at hq hprod_ge ⊢; omega)
    simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ s7 _ 1)
  have htake_succ : Φ.constraints.take (q + 1) = Φ.constraints.take q ++ [c] :=
    List.take_succ_eq_append_getElem hq
  have hkeep_low : ∀ r : Fin 18, r.val ∉ ({2, 3, 4, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) →
      t.regs r = s.regs r := fun r hr ↦ by
    simp only [t, s7, s6, Data.set_regs,
      Function.update_of_ne (fun e : r = 2 ↦ hr (by subst e; decide)),
      Function.update_of_ne (fun e : r = 3 ↦ hr (by subst e; decide))]
    rw [hs5_keep r (by intro hm; exact hr (by revert hm; fin_cases r <;> decide))]
    exact hs4_keep r (by intro hm; exact hr (by revert hm; fin_cases r <;> decide))
  refine ⟨t,
    (es1.seq (es2.seq (es3.seq (es4.seq (es5.seq (es6.seq (es7.seq et))))))).mono
      (by dsimp only [R_max]; omega),
    ⟨Nat.succ_le_of_lt hq, hs5_in,
      fun u hu ↦ by
        have ht2 : t.regs 2 = q + 1 := by simp [t]
        change s5.mem (basePos + u) = deg1PosAcc (Φ.constraints.take (t.regs 2)) u
        rw [ht2, hs5_pos u hu, htake_succ, deg1PosAcc_append, deg1PosAcc_singleton],
      fun u hu ↦ by
        have ht2 : t.regs 2 = q + 1 := by simp [t]
        change s5.mem (baseNeg + u) = deg1NegAcc (Φ.constraints.take (t.regs 2)) u
        rw [ht2, hs5_neg u hu, htake_succ, deg1NegAcc_append, deg1NegAcc_singleton],
      hs5_hi, (hkeep_low 0 (by decide)).trans hs_n, (hkeep_low 1 (by decide)).trans hs_m,
      by simp [t, s7],
      by
        simp only [t, s7, s6, Data.set_regs,
          Function.update_of_ne (by decide : (4 : Fin 18) ≠ 2),
          Function.update_of_ne (by decide : (4 : Fin 18) ≠ 3)]
        rw [hs5_keep 4 (by decide), hs4_f 4 (by decide) (by decide)]
        simp [s3, htake_succ],
      (hkeep_low 5 (by decide)).trans hs_bp, (hkeep_low 6 (by decide)).trans hs_bn,
      (hkeep_low 7 (by decide)).trans hs_bs, (hkeep_low 8 (by decide)).trans hs_bu,
      (hkeep_low 16 (by decide)).trans hs_one⟩,
    by simp [t, q]⟩

private def deg1Pass2Inv {F : ConstraintFamily} (Φ : CSPInstance F)
    (basePos baseNeg baseScore baseUsed : ℕ) (s : Data 18) : Prop :=
  let uIdx := s.regs 2
  uIdx ≤ Φ.n ∧
  (∀ u < Φ.n, s.mem (basePos + u) = deg1PosAcc Φ.constraints u) ∧
  (∀ u < Φ.n, s.mem (baseNeg + u) = deg1NegAcc Φ.constraints u) ∧
  (∀ (u : Fin Φ.n), u.val < uIdx → s.mem (baseScore + u.val) = deg1VarScore Φ u) ∧
  (∀ a, baseUsed ≤ a → s.mem a = 0) ∧
  s.regs 0 = Φ.n ∧ s.regs 1 = Φ.constraints.length ∧ s.regs 4 = deg1ConstAcc Φ.constraints ∧
  s.regs 5 = basePos ∧ s.regs 6 = baseNeg ∧ s.regs 7 = baseScore ∧
  s.regs 8 = baseUsed ∧ s.regs 10 = familyMaxArity F * Φ.constraints.length ∧ s.regs 16 = 1

private lemma exec_deg1Pass2Step {F : ConstraintFamily} {w : ℕ} (Φ : CSPInstance F)
    (basePos baseNeg baseScore baseUsed : ℕ)
    (hneg_eq : baseNeg = basePos + Φ.n)
    (hsc_eq : baseScore = baseNeg + Φ.n)
    (hus_eq : baseUsed = baseScore + Φ.n)
    (hfit_p2 : Fits w (baseUsed + Φ.n + 2 * (familyMaxArity F * Φ.constraints.length) + 10))
    (s : Data 18) (hP : deg1Pass2Inv Φ basePos baseNeg baseScore baseUsed s)
    (hlt_u : s.regs 2 < s.regs 0) :
    ∃ t : Data 18,
      ExecWithin w
        (.seq (.op (.bin .add 13 5 2)) <|
         .seq (.op (.load 12 13)) <|
         .seq (.op (.bin .add 14 10 12)) <|
         .seq (.op (.bin .add 13 6 2)) <|
         .seq (.op (.load 12 13)) <|
         .seq (.op (.bin .sub 14 14 12)) <|
         .seq (.op (.bin .add 13 7 2)) <|
         .seq (.op (.store 13 14)) <|
         .op (.bin .add 2 2 16))
        s t 9 ∧ deg1Pass2Inv Φ basePos baseNeg baseScore baseUsed t ∧ t.regs 2 = s.regs 2 + 1 := by
  obtain ⟨_, hs_pos, hs_neg, hs_sc, hs_us, hs_n, hs_m, hs_c, hs_bp, hs_bn, hs_bs, hs_bu,
    hs_ms, hs_one⟩ := hP
  let M_sh := familyMaxArity F * Φ.constraints.length
  have hb_fits : ∀ v ≤ baseUsed + Φ.n + 2 * M_sh + 10, Fits w v := fun _ hv ↦ hfit_p2.of_le hv
  let u := s.regs 2
  have hu : u < Φ.n := by rwa [hs_n] at hlt_u
  let uFin : Fin Φ.n := ⟨u, hu⟩
  have hp_le : deg1PosAcc Φ.constraints u ≤ M_sh := (deg1PosNegAcc_le Φ.constraints u).1
  let a1 := s.set 13 (basePos + u); let a2 := a1.set 12 (deg1PosAcc Φ.constraints u)
  let a3 := a2.set 14 (M_sh + deg1PosAcc Φ.constraints u); let a4 := a3.set 13 (baseNeg + u)
  let a5 := a4.set 12 (deg1NegAcc Φ.constraints u); let a6 := a5.set 14 (deg1VarScore Φ uFin)
  let a7 := a6.set 13 (baseScore + u); let a8 := a7.write (baseScore + u) (deg1VarScore Φ uFin)
  let t := a8.set 2 (u + 1)
  have c1 : ExecWithin w (.op (.bin .add 13 5 2)) s a1 1 := by
    have hev : BinOp.add.eval (s.regs 5) (s.regs 2) = basePos + u := by simp [hs_bp, u, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (s.regs 5) (s.regs 2)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [a1, hev] using (ExecWithin.bin hf : ExecWithin w _ s _ 1)
  have c2 : ExecWithin (B := .standard) w (.op (.load 12 13)) a1 a2 1 := by
    have hm : a1.mem (a1.regs 13) = deg1PosAcc Φ.constraints u := by simp [a1, hs_pos u hu]
    rw [show a2 = a1.set 12 (a1.mem (a1.regs 13)) by rw [hm]]; exact ExecWithin.load
  have c3 : ExecWithin w (.op (.bin .add 14 10 12)) a2 a3 1 := by
    have hev : BinOp.add.eval (a2.regs 10) (a2.regs 12) = M_sh + deg1PosAcc Φ.constraints u := by
      simp [a2, a1, hs_ms, M_sh, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (a2.regs 10) (a2.regs 12)) := by
      rw [hev]; exact hb_fits _ (by dsimp only [M_sh] at hp_le ⊢; omega)
    simpa only [a3, hev] using (ExecWithin.bin hf : ExecWithin w _ a2 _ 1)
  have c4 : ExecWithin w (.op (.bin .add 13 6 2)) a3 a4 1 := by
    have hev : BinOp.add.eval (a3.regs 6) (a3.regs 2) = baseNeg + u := by
      simp [a3, a2, a1, hs_bn, u, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (a3.regs 6) (a3.regs 2)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [a4, hev] using (ExecWithin.bin hf : ExecWithin w _ a3 _ 1)
  have c5 : ExecWithin (B := .standard) w (.op (.load 12 13)) a4 a5 1 := by
    have hm : a4.mem (a4.regs 13) = deg1NegAcc Φ.constraints u := by
      simp [a4, a3, a2, a1, hs_neg u hu]
    rw [show a5 = a4.set 12 (a4.mem (a4.regs 13)) by rw [hm]]; exact ExecWithin.load
  have c6 : ExecWithin w (.op (.bin .sub 14 14 12)) a5 a6 1 := by
    have hev : BinOp.sub.eval (a5.regs 14) (a5.regs 12) = deg1VarScore Φ uFin := by
      simp [a5, a4, a3, deg1VarScore_eq, M_sh, uFin, BinOp.eval]
    have hvs : deg1VarScore Φ uFin ≤ 2 * M_sh := by
      simpa only [M_sh, Nat.mul_assoc] using deg1VarScore_le Φ uFin
    have hf : Fits w (BinOp.sub.eval (a5.regs 14) (a5.regs 12)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [a6, hev] using (ExecWithin.bin hf : ExecWithin w _ a5 _ 1)
  have c7 : ExecWithin w (.op (.bin .add 13 7 2)) a6 a7 1 := by
    have hev : BinOp.add.eval (a6.regs 7) (a6.regs 2) = baseScore + u := by
      simp [a6, a5, a4, a3, a2, a1, hs_bs, u, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (a6.regs 7) (a6.regs 2)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [a7, hev] using (ExecWithin.bin hf : ExecWithin w _ a6 _ 1)
  have c8 : ExecWithin (B := .standard) w (.op (.store 13 14)) a7 a8 1 := by
    have ha : a7.regs 13 = baseScore + u := by simp [a7]
    have hv : a7.regs 14 = deg1VarScore Φ uFin := by simp [a7, a6]
    rw [show a8 = a7.write (a7.regs 13) (a7.regs 14) by rw [ha, hv]]; exact ExecWithin.store
  have c9 : ExecWithin w (.op (.bin .add 2 2 16)) a8 t 1 := by
    have hev : BinOp.add.eval (a8.regs 2) (a8.regs 16) = u + 1 := by
      simp [a8, a7, a6, a5, a4, a3, a2, a1, u, hs_one, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (a8.regs 2) (a8.regs 16)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [t, hev] using (ExecWithin.bin hf : ExecWithin w _ a8 _ 1)
  have ht_mem : t.mem = Function.update s.mem (baseScore + u) (deg1VarScore Φ uFin) := by
    simp [t, a8, a7, a6, a5, a4, a3, a2, a1]
  have ht_keep : ∀ r : Fin 18, r.val ∉ ({2, 12, 13, 14} : Finset ℕ) → t.regs r = s.regs r :=
    fun r hr ↦ by
      simp [t, a8, a7, a6, a5, a4, a3, a2, a1,
        Function.update_of_ne (fun e : r = 2 ↦ hr (by subst e; decide)),
        Function.update_of_ne (fun e : r = 12 ↦ hr (by subst e; decide)),
        Function.update_of_ne (fun e : r = 13 ↦ hr (by subst e; decide)),
        Function.update_of_ne (fun e : r = 14 ↦ hr (by subst e; decide))]
  refine ⟨t, c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq c9))))))),
    ⟨Nat.succ_le_of_lt hu,
      fun v hv ↦ by rw [ht_mem, Function.update_of_ne (by omega), hs_pos v hv],
      fun v hv ↦ by rw [ht_mem, Function.update_of_ne (by omega), hs_neg v hv],
      fun v hv ↦ by
        simp only [t, Data.set_regs, Function.update_self] at hv
        by_cases hvu : v.val = u
        · have hv_eq : v = uFin := Fin.ext hvu
          subst hv_eq; simp [ht_mem, uFin]
        · rw [ht_mem, Function.update_of_ne (by omega), hs_sc v (by omega)],
      fun a ha ↦ by rw [ht_mem, Function.update_of_ne (by omega), hs_us a ha],
      (ht_keep 0 (by decide)).trans hs_n, (ht_keep 1 (by decide)).trans hs_m,
      (ht_keep 4 (by decide)).trans hs_c, (ht_keep 5 (by decide)).trans hs_bp,
      (ht_keep 6 (by decide)).trans hs_bn, (ht_keep 7 (by decide)).trans hs_bs,
      (ht_keep 8 (by decide)).trans hs_bu, (ht_keep 10 (by decide)).trans hs_ms,
      (ht_keep 16 (by decide)).trans hs_one⟩,
    by simp [t, u]⟩

private lemma exec_deg1MaxCSP_tail {F : ConstraintFamily} {k w : ℕ}
    (hdeg : familyDegree F ≤ 1) (Φ : CSPInstance F) (hkn : k ≤ Φ.n)
    (baseScore baseUsed : ℕ) (hbu : baseUsed = baseScore + Φ.n)
    (hgr_fit : Fits w (baseUsed + Φ.n + deg1ConstAcc Φ.constraints +
      k * (2 * familyMaxArity F * Φ.constraints.length) +
      (2 * familyMaxArity F * Φ.constraints.length) + 10))
    (hfkR : Fits w (k * familyMaxArity F))
    (hfkRm : Fits w (k * familyMaxArity F * Φ.constraints.length))
    (hsub_fit : Fits w (Φ.constraints.length +
      k * (2 * familyMaxArity F * Φ.constraints.length)))
    (hconst_le : deg1ConstAcc Φ.constraints ≤ Φ.constraints.length)
    (w3 : Data 18)
    (hw3_sc : ∀ u : Fin Φ.n, w3.mem (baseScore + u.val) = deg1VarScore Φ u)
    (hw3_us : ∀ u : Fin Φ.n, w3.mem (baseUsed + u.val) = 0)
    (hw3_n : w3.regs 0 = Φ.n) (hw3_m : w3.regs 1 = Φ.constraints.length)
    (hw3_c : w3.regs 4 = deg1ConstAcc Φ.constraints)
    (hw3_bs : w3.regs 7 = baseScore) (hw3_bu : w3.regs 8 = baseUsed)
    (hw3_one : w3.regs 16 = 1) :
    let R_max := familyMaxArity F
    ∃ y : Data 18,
      ExecWithin w
        (.seq (.op (.copy 17 4)) <| .seq (deg1GreedyRoundsCode k) <|
         .seq (.op (.const 15 (k * R_max))) <| .seq (.op (.bin .mul 15 15 1)) <|
         .op (.bin .sub 17 17 15))
        w3 y (k * (20 * Φ.n + 15) + 5) ∧
      y.regs 17 = maxCSPVal k Φ := by
  extract_lets R_max; let m := Φ.constraints.length
  let w4 := w3.set 17 (deg1ConstAcc Φ.constraints)
  have ew4 : ExecWithin (B := .standard) w (.op (.copy 17 4)) w3 w4 1 := by
    rw [show w4 = w3.set 17 (w3.regs 4) by rw [hw3_c]]; exact ExecWithin.copy
  obtain ⟨picked, w5, hcard_p, hdom_p, ew5, _, _, _, hw5_m, _, _, _, hw5_ans⟩ :=
    exec_deg1GreedyRoundsCode (deg1VarScore Φ) baseScore baseUsed (deg1ConstAcc Φ.constraints)
      (2 * R_max * m) hbu.ge (deg1VarScore_le Φ) k hkn hgr_fit w4 hw3_sc hw3_us
      (by simp [w4, hw3_n]) (by simp [w4, hw3_bs]) (by simp [w4, hw3_bu])
      (by simp [w4, hw3_one]) (by simp [w4])
  have hw5_m_eq : w5.regs 1 = m := hw5_m.trans (by simp [w4, hw3_m, m])
  let w6 := w5.set 15 (k * R_max); let w7 := w6.set 15 (k * R_max * m)
  let y := w7.set 17 ((deg1ConstAcc Φ.constraints + ∑ u ∈ picked, deg1VarScore Φ u) -
    k * (R_max * m))
  have ew6 : ExecWithin (B := .standard) w (.op (.const 15 (k * R_max))) w5 w6 1 :=
    ExecWithin.const hfkR
  have ew7 : ExecWithin w (.op (.bin .mul 15 15 1)) w6 w7 1 := by
    have hev : BinOp.mul.eval (w6.regs 15) (w6.regs 1) = k * R_max * m := by
      simp [w6, hw5_m_eq, BinOp.eval]
    have hf : Fits w (BinOp.mul.eval (w6.regs 15) (w6.regs 1)) := by rw [hev]; exact hfkRm
    simpa only [w7, hev] using (ExecWithin.bin (d := 15) hf : ExecWithin w _ w6 _ 1)
  have ey_sub : ExecWithin w (.op (.bin .sub 17 17 15)) w7 y 1 := by
    have hev : BinOp.sub.eval (w7.regs 17) (w7.regs 15) =
        (deg1ConstAcc Φ.constraints + ∑ u ∈ picked, deg1VarScore Φ u) - k * (R_max * m) := by
      simp [w7, w6, hw5_ans, BinOp.eval, Nat.mul_assoc]
    have hsum_p : ∑ u ∈ picked, deg1VarScore Φ u ≤ k * (2 * R_max * m) :=
      (Finset.sum_le_sum fun u _ ↦ deg1VarScore_le Φ u).trans (by simp [hcard_p, R_max, m])
    have hf : Fits w (BinOp.sub.eval (w7.regs 17) (w7.regs 15)) := by
      rw [hev]
      exact hsub_fit.of_le ((Nat.sub_le _ _).trans (Nat.add_le_add hconst_le hsum_p))
    simpa only [y, hev] using (ExecWithin.bin (d := 17) hf : ExecWithin w _ w7 _ 1)
  refine ⟨y, (ew4.seq (ew5.seq (ew6.seq (ew7.seq ey_sub)))).mono (by omega), ?_⟩
  change (deg1ConstAcc Φ.constraints + ∑ u ∈ picked, deg1VarScore Φ u) - k * (R_max * m) =
    maxCSPVal k Φ
  rw [maxCSPVal_eq_sup_powersetCard]
  have hpicked_eval := (eval_eq_deg1Score_sum hdeg Φ picked).2
  rw [hcard_p] at hpicked_eval
  refine le_antisymm (hpicked_eval ▸ Finset.le_sup (f := fun S ↦ Φ.eval (fun u ↦ decide (u ∈ S)))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ picked,
      hcard_p⟩)) (Finset.sup_le fun S hS ↦ ?_)
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hS_eval := (eval_eq_deg1Score_sum hdeg Φ S).2
  have hsum_le := sum_le_of_forall_picked_ge (deg1VarScore Φ) (hScard.trans hcard_p.symm) hdom_p
  dsimp only [R_max, m] at hpicked_eval ⊢; rw [hS_eval, hScard]; omega

private lemma exec_deg1MaxCSPCode {F : ConstraintFamily} {k w : ℕ}
    (hdeg : familyDegree F ≤ 1) (Φ : CSPInstance F)
    (hfit : Fits w ((4 * k + 30) * (familyMaxArity F + 2) * (Φ.scale + 2))) :
    let R_max := familyMaxArity F
    let T_p1 := (16 * F.length + (8 * F.length + 20) * R_max + 20) * (Φ.constraints.length + 1)
    let T_p2 := 12 * (Φ.n + 1)
    let T_gr := k * (20 * Φ.n + 15) + 1
    ∃ y : Data 18,
      ExecWithin w (deg1MaxCSPCode F k) (.init (encodeCSPInstance Φ)) y
        (T_p1 + T_p2 + T_gr + 40) ∧
      y.regs 17 = maxCSPVal k Φ := by
  extract_lets R_max T_p1 T_p2 T_gr
  let inp := encodeCSPInstance Φ; let n := Φ.n; let m := Φ.constraints.length
  have hlen_le : inp.length ≤ 2 + (R_max + 1) * m := length_encodeCSPInstance_le Φ
  have hsc_ge : n + m + F.length + R_max + 3 ≤ Φ.scale := by
    rw [CSPInstance.scale_eq]
  let M_all := 24 + (R_max + 1) * m + 4 * n + F.length + 2 * (R_max + 1) * (m + 1) +
    k * (2 * R_max * m) + 2 * R_max * m + 2 * (R_max * m) + R_max * m + k * R_max * m +
    k * R_max + k + R_max
  have hM_le : M_all ≤ (4 * k + 30) * (R_max + 2) * (Φ.scale + 2) := by
    have hquad : R_max * m + 2 * m + 2 * n + 2 * F.length + 2 * R_max + 10 ≤
        (R_max + 2) * (Φ.scale + 2) := by nlinarith
    have hprod := Nat.mul_le_mul_left (4 * k + 30) hquad
    rw [Nat.mul_assoc (4 * k + 30) (R_max + 2) (Φ.scale + 2)]
    refine le_trans ?_ hprod
    dsimp only [M_all]
    have h1 : k * (2 * R_max * m) = (2 * k) * (R_max * m) := by ring
    have h2 : k * R_max * m = k * (R_max * m) := by ring
    have h3 : 2 * R_max * m = 2 * (R_max * m) := by ring
    have h4 : (R_max + 1) * m = R_max * m + m := by ring
    have h5 : 2 * (R_max + 1) * (m + 1) = 2 * (R_max * m) + 2 * R_max + 2 * m + 2 := by ring
    nlinarith
  have hb_fits : ∀ v ≤ M_all, Fits w v := fun _ hv ↦ hfit.of_le (hv.trans hM_le)
  have hm_le_Rm : m ≤ (R_max + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos R_max)
  have hm2_le : 2 * m + 2 ≤ 2 * (R_max + 1) * (m + 1) := by nlinarith
  have hfkR : Fits w (k * familyMaxArity F) := hb_fits _ (by dsimp only [M_all, R_max]; omega)
  have hfkRm : Fits w (k * familyMaxArity F * Φ.constraints.length) :=
    hb_fits _ (by dsimp only [M_all, R_max, m]; omega)
  have hfSub : Fits w (Φ.constraints.length + k * (2 * familyMaxArity F * Φ.constraints.length)) :=
    hb_fits _ (by dsimp only [M_all, R_max, m] at hm_le_Rm ⊢; omega)
  have hgr_le : inp.length + 1 + 4 * n + m + k * (2 * R_max * m) + 2 * R_max * m + 10 ≤ M_all := by
    dsimp only [M_all]; omega
  let x0 : Data 18 := .init inp
  have hx0_m0 : x0.mem 0 = inp.length := Data.init_mem_zero inp
  have hx0_m1 : x0.mem 1 = n := init_mem_encodeCSPInstance_one Φ
  have hx0_m2 : x0.mem 2 = m := init_mem_encodeCSPInstance_two Φ
  obtain ⟨x1, eSetup, hx1_0, hx1_1, hx1_11, hx1_16, hx1_mem⟩ :
      ∃ x1 : Data 18,
        (∀ {tail : Code .standard 18} {z : Data 18} {tm : ℕ}, ExecWithin w tail x1 z tm →
          ExecWithin w
            (.seq (.op (.const 16 1)) <| .seq (.op (.load 0 16)) <| .seq (.op (.const 15 2)) <|
             .seq (.op (.load 1 15)) <| .seq (.op (.const 11 k)) tail) x0 z (5 + tm)) ∧
        x1.regs 0 = n ∧ x1.regs 1 = m ∧ x1.regs 11 = k ∧ x1.regs 16 = 1 ∧ x1.mem = x0.mem := by
    let a1 := x0.set 16 1; let a2 := a1.set 0 n; let a3 := a2.set 15 2
    let a4 := a3.set 1 m; let a5 := a4.set 11 k
    have c1 : ExecWithin (B := .standard) w (.op (.const 16 1)) x0 a1 1 :=
      ExecWithin.const (hb_fits 1 (by dsimp only [M_all]; omega))
    have c2 : ExecWithin (B := .standard) w (.op (.load 0 16)) a1 a2 1 := by
      rw [show a2 = a1.set 0 (a1.mem (a1.regs 16)) by simp [a2, a1, hx0_m1]]; exact ExecWithin.load
    have c3 : ExecWithin (B := .standard) w (.op (.const 15 2)) a2 a3 1 :=
      ExecWithin.const (hb_fits 2 (by dsimp only [M_all]; omega))
    have c4 : ExecWithin (B := .standard) w (.op (.load 1 15)) a3 a4 1 := by
      rw [show a4 = a3.set 1 (a3.mem (a3.regs 15)) by simp [a4, a3, a2, a1, hx0_m2]]
      exact ExecWithin.load
    have c5 : ExecWithin (B := .standard) w (.op (.const 11 k)) a4 a5 1 :=
      ExecWithin.const (hb_fits k (by dsimp only [M_all]; omega))
    exact ⟨a5, fun htail ↦ (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq htail))))).mono (by omega),
      by simp [a5, a4, a3, a2], by simp [a5, a4], by simp [a5],
      by simp [a5, a4, a3, a2, a1], rfl⟩
  by_cases hnk : n < k
  · have hc_lt : Cond.Holds (.lt 0 11) x1 := by rw [Cond.holds_lt, hx1_0, hx1_11]; exact hnk
    let y := x1.set 17 0
    have hval0 : maxCSPVal k Φ = 0 := (maxCSPVal_and_minCSPVal_eq_zero_of_lt Φ hnk).1
    exact ⟨y,
      (eSetup (alg_branch_pos hc_lt (ExecWithin.const (fits_zero w) : ExecWithin w _ x1 y 1))).mono
        (by omega), by simp [y, hval0]⟩
  · have hkn : k ≤ n := Nat.le_of_not_lt hnk
    have hc_nlt : ¬Cond.Holds (.lt 0 11) x1 := by rw [Cond.holds_lt, hx1_0, hx1_11]; exact hnk
    let basePos := inp.length + 1; let baseNeg := basePos + n
    let baseScore := baseNeg + n; let baseUsed := baseScore + n
    have hzero_ge_bp : ∀ a, basePos ≤ a → x0.mem a = 0 := fun a ha ↦ by
      cases a with
      | zero => omega
      | succ idx =>
        have hge : inp.length ≤ idx := by dsimp [basePos] at ha; omega
        simp [x0, Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    obtain ⟨s0, eInitM, hP1_init, hs0_2⟩ :
        ∃ s0 : Data 18,
          (∀ {tail : Code .standard 18} {z : Data 18} {tm : ℕ}, ExecWithin w tail s0 z tm →
            ExecWithin w
              (.seq (.op (.const 15 0)) <| .seq (.op (.load 5 15)) <|
               .seq (.op (.bin .add 5 5 16)) <| .seq (.op (.bin .add 6 5 0)) <|
               .seq (.op (.bin .add 7 6 0)) <| .seq (.op (.bin .add 8 7 0)) <|
               .seq (.op (.const 2 0)) <| .seq (.op (.const 3 3)) <|
               .seq (.op (.const 4 0)) tail) x1 z (9 + tm)) ∧
          deg1Pass1Inv Φ basePos baseNeg baseScore baseUsed s0 ∧ s0.regs 2 = 0 := by
      let b1 := x1.set 15 0; let b2 := b1.set 5 inp.length; let b3 := b2.set 5 basePos
      let b4 := b3.set 6 baseNeg; let b5 := b4.set 7 baseScore; let b6 := b5.set 8 baseUsed
      let b7 := b6.set 2 0; let b8 := b7.set 3 3; let b9 := b8.set 4 0
      have c1 : ExecWithin (B := .standard) w (.op (.const 15 0)) x1 b1 1 :=
        ExecWithin.const (fits_zero w)
      have c2 : ExecWithin (B := .standard) w (.op (.load 5 15)) b1 b2 1 := by
        rw [show b2 = b1.set 5 (b1.mem (b1.regs 15)) by simp [b2, b1, hx1_mem, hx0_m0]]
        exact ExecWithin.load
      have c3 : ExecWithin w (.op (.bin .add 5 5 16)) b2 b3 1 := by
        have hev : BinOp.add.eval (b2.regs 5) (b2.regs 16) = basePos := by
          simp [b2, b1, hx1_16, basePos, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (b2.regs 5) (b2.regs 16)) := by
          rw [hev]; exact hb_fits _ (by dsimp only [M_all, basePos]; omega)
        simpa only [b3, hev] using (ExecWithin.bin (d := 5) hf : ExecWithin w _ b2 _ 1)
      have c4 : ExecWithin w (.op (.bin .add 6 5 0)) b3 b4 1 := by
        have hev : BinOp.add.eval (b3.regs 5) (b3.regs 0) = baseNeg := by
          simp [b3, b2, b1, hx1_0, baseNeg, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (b3.regs 5) (b3.regs 0)) := by
          rw [hev]; exact hb_fits _ (by dsimp only [M_all, baseNeg, basePos]; omega)
        simpa only [b4, hev] using (ExecWithin.bin (d := 6) hf : ExecWithin w _ b3 _ 1)
      have c5 : ExecWithin w (.op (.bin .add 7 6 0)) b4 b5 1 := by
        have hev : BinOp.add.eval (b4.regs 6) (b4.regs 0) = baseScore := by
          simp [b4, b3, b2, b1, hx1_0, baseScore, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (b4.regs 6) (b4.regs 0)) := by
          rw [hev]; exact hb_fits _ (by dsimp only [M_all, baseScore, baseNeg, basePos]; omega)
        simpa only [b5, hev] using (ExecWithin.bin (d := 7) hf : ExecWithin w _ b4 _ 1)
      have c6 : ExecWithin w (.op (.bin .add 8 7 0)) b5 b6 1 := by
        have hev : BinOp.add.eval (b5.regs 7) (b5.regs 0) = baseUsed := by
          simp [b5, b4, b3, b2, b1, hx1_0, baseUsed, BinOp.eval]
        have hf : Fits w (BinOp.add.eval (b5.regs 7) (b5.regs 0)) := by
          rw [hev]
          exact hb_fits _ (by dsimp only [M_all, baseUsed, baseScore, baseNeg, basePos]; omega)
        simpa only [b6, hev] using (ExecWithin.bin (d := 8) hf : ExecWithin w _ b5 _ 1)
      have c8 : ExecWithin (B := .standard) w (.op (.const 3 3)) b7 b8 1 :=
        ExecWithin.const (hb_fits 3 (by dsimp only [M_all]; omega))
      exact ⟨b9, fun htail ↦ (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq
        ((ExecWithin.const (fits_zero w)).seq (c8.seq
          ((ExecWithin.const (fits_zero w)).seq htail))))))))).mono (by omega),
        ⟨Nat.zero_le m, fun _ _ ↦ hx1_mem ▸ rfl,
          fun u _ ↦ by
            simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hx1_mem,
              hzero_ge_bp (basePos + u) (by omega)],
          fun u _ ↦ by
            simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hx1_mem,
              hzero_ge_bp (baseNeg + u) (by dsimp [baseNeg]; omega)],
          fun a ha ↦ hx1_mem ▸ hzero_ge_bp a (by dsimp [baseNeg] at ha; omega),
          by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hx1_0, n],
          by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hx1_1, m],
          by simp [b9, b8, b7, constraintPtr_zero], by simp [b9, b8, b7],
          by simp [b9, b8, b7, b6, b5, b4, b3], by simp [b9, b8, b7, b6, b5, b4],
          by simp [b9, b8, b7, b6, b5], by simp [b9, b8, b7, b6],
          by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, hx1_16]⟩,
        by simp [b9, b8, b7]⟩
    have hfit_arg : Fits w (baseNeg + n + F.length + 2 * (R_max + 1) * (m + 1) + 10) :=
      hb_fits _ (by dsimp only [M_all, baseNeg, basePos]; omega)
    obtain ⟨w1, ew1, hw1_P1, hw1_ge⟩ := alg_loop_count1
      (deg1Pass1Inv Φ basePos baseNeg baseScore baseUsed) (fun s hs ↦ hs.2.2.2.2.2.2.1)
      (exec_deg1Pass1Step Φ basePos baseNeg baseScore baseUsed rfl rfl hfit_arg)
      (by rw [hs0_2]; exact Nat.zero_le _) hP1_init
    have hw1_q : w1.regs 2 = m := le_antisymm hw1_P1.1 (by rwa [hw1_P1.2.2.2.2.2.2.1] at hw1_ge)
    obtain ⟨_, _, hw1_pos, hw1_neg, hw1_hi, hw1_n, hw1_m, _, hw1_c, hw1_bp, hw1_bn, hw1_bs,
      hw1_bu, hw1_one⟩ := hw1_P1
    rw [hw1_q, List.take_length] at hw1_pos hw1_neg hw1_c
    let M_shift := R_max * m
    obtain ⟨w2, ew2, hP2_init, hw2_2⟩ :
        ∃ w2 : Data 18,
          (∀ {tail : Code .standard 18} {z : Data 18} {tm : ℕ}, ExecWithin w tail w2 z tm →
            ExecWithin w
              (.seq (.op (.const 15 R_max)) <| .seq (.op (.bin .mul 10 15 1)) <|
               .seq (.op (.const 2 0)) tail) w1 z (3 + tm)) ∧
          deg1Pass2Inv Φ basePos baseNeg baseScore baseUsed w2 ∧ w2.regs 2 = 0 := by
      let u1 := w1.set 15 R_max; let u2 := u1.set 10 M_shift; let u3 := u2.set 2 0
      have c1 : ExecWithin (B := .standard) w (.op (.const 15 R_max)) w1 u1 1 :=
        ExecWithin.const (hb_fits R_max (by dsimp only [M_all]; omega))
      have c2 : ExecWithin w (.op (.bin .mul 10 15 1)) u1 u2 1 := by
        have hev : BinOp.mul.eval (u1.regs 15) (u1.regs 1) = M_shift := by
          simp [u1, hw1_m, M_shift, m, BinOp.eval]
        have hf : Fits w (BinOp.mul.eval (u1.regs 15) (u1.regs 1)) := by
          rw [hev]; exact hb_fits (R_max * m) (by dsimp only [M_all]; omega)
        simpa only [u2, hev] using (ExecWithin.bin hf : ExecWithin w _ u1 _ 1)
      exact ⟨u3, fun htail ↦ (c1.seq (c2.seq ((ExecWithin.const (fits_zero w)).seq htail))).mono
        (by omega),
        ⟨Nat.zero_le n, hw1_pos, hw1_neg, fun _ hu ↦ absurd hu (Nat.not_lt_zero _),
          fun a ha ↦ hw1_hi a (by dsimp [baseUsed, baseScore] at ha; omega),
          by simp [u3, u2, u1, hw1_n], by simp [u3, u2, u1, hw1_m], by simp [u3, u2, u1, hw1_c],
          by simp [u3, u2, u1, hw1_bp], by simp [u3, u2, u1, hw1_bn], by simp [u3, u2, u1, hw1_bs],
          by simp [u3, u2, u1, hw1_bu], by simp [u3, u2, M_shift, R_max, m],
          by simp [u3, u2, u1, hw1_one]⟩,
        by simp [u3]⟩
    have hfit_p2 : Fits w (baseUsed + n + 2 * (R_max * m) + 10) :=
      hb_fits _ (by dsimp only [M_all, baseUsed, baseScore, baseNeg, basePos]; omega)
    obtain ⟨w3, ew3, hw3_P2, hw3_ge⟩ := alg_loop_count1
      (deg1Pass2Inv Φ basePos baseNeg baseScore baseUsed) (fun s hs ↦ hs.2.2.2.2.2.1)
      (exec_deg1Pass2Step Φ basePos baseNeg baseScore baseUsed rfl rfl rfl hfit_p2)
      (by rw [hw2_2]; exact Nat.zero_le _) hP2_init
    have hw3_u : w3.regs 2 = n := le_antisymm hw3_P2.1 (by rwa [hw3_P2.2.2.2.2.2.1] at hw3_ge)
    obtain ⟨_, _, _, hw3_sc, hw3_us, hw3_n, hw3_m, hw3_c, _, _, hw3_bs, hw3_bu, _, hw3_one⟩ :=
      hw3_P2
    rw [hw3_u] at hw3_sc
    have hconst_le : deg1ConstAcc Φ.constraints ≤ m := by
      have h1 : ∀ cs : List (CSPConstraint F n), deg1ConstAcc cs ≤ cs.length := fun cs ↦ by
        induction cs with
        | nil => simp
        | cons d ds ih =>
          have := deg1ConstFn_le_one F d.predIdx.val
          simp only [deg1ConstAcc_cons, List.length_cons]; omega
      exact h1 Φ.constraints
    have hfit_gr : Fits w (baseUsed + n + deg1ConstAcc Φ.constraints +
        k * (2 * R_max * m) + (2 * R_max * m) + 10) :=
      hb_fits _ ((by dsimp only [baseUsed, baseScore, baseNeg, basePos]; omega :
        baseUsed + n + deg1ConstAcc Φ.constraints + k * (2 * R_max * m) + (2 * R_max * m) + 10 ≤
        inp.length + 1 + 4 * n + m + k * (2 * R_max * m) + 2 * R_max * m + 10).trans hgr_le)
    obtain ⟨y, eTail, hy17⟩ := exec_deg1MaxCSP_tail hdeg Φ hkn baseScore baseUsed rfl hfit_gr
      hfkR hfkRm hfSub hconst_le
      w3 (fun u ↦ hw3_sc u u.isLt) (fun u ↦ hw3_us (baseUsed + u.val) (by omega))
      hw3_n hw3_m hw3_c hw3_bs hw3_bu hw3_one
    have eBr := alg_branch_neg (c1 := .op (.const 17 0)) hc_nlt
      (eInitM (ew1.seq (ew2 (ew3.seq eTail))))
    have h1_tm : m * (16 * F.length + (8 * F.length + 20) * R_max + 15 + 2) ≤ T_p1 := by
      dsimp only [T_p1, R_max, m]; rw [Nat.mul_comm Φ.constraints.length]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have h2_tm : n * (9 + 2) ≤ T_p2 := by
      dsimp only [T_p2, n]; rw [Nat.mul_comm Φ.n]
      exact (Nat.mul_le_mul_right _ (by decide)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have htm_all : 5 + (9 + ((m - s0.regs 2) *
          (16 * F.length + (8 * F.length + 20) * R_max + 15 + 2) + 2 +
          (3 + ((n - w2.regs 2) * (9 + 2) + 2 + (k * (20 * n + 15) + 5)))) + 2) ≤
        T_p1 + T_p2 + T_gr + 40 := by
      rw [hs0_2, hw2_2, Nat.sub_zero, Nat.sub_zero]; dsimp only [T_gr, n]; linarith
    exact ⟨y, (eSetup eBr).mono htm_all, hy17⟩

/-- **Theorem 4.3(1)** (`article.tex:173, 479`, `maxCSP_k(F)`): for any Boolean constraint family
`F` with `familyDegree F ≤ 1`, `maxCSP_k(F)` is solvable in linear `O(m + n)` Word-RAM time. -/
theorem maxCSPInLinearPlusRate_of_familyDegree_le_one {F : ConstraintFamily} (k : ℕ)
    (hdeg : familyDegree F ≤ 1) :
    MaxCSPInLinearPlusRate F k 1 := by
  let R_max := familyMaxArity F
  let C_mult := (4 * k + 30) * (R_max + 2) * 3
  let kW := Nat.log 2 (C_mult + 1) + 2
  let C_p1 := 16 * F.length + (8 * F.length + 20) * R_max + 20
  let timeFn (Φ : CSPInstance F) (_w : ℕ) : ℕ :=
    C_p1 * (Φ.constraints.length + 1) + 12 * (Φ.n + 1) + (k * (20 * Φ.n + 15) + 1) + 40
  let K_tot := 2 * C_p1 + 20 * k + 35 * k + 70
  refine ⟨kW, 18, (deg1MaxCSPCode F k).program 17, fun Φ w ↦ timeFn Φ w + 1, K_tot,
    by dsimp [kW]; omega, by dsimp [K_tot]; omega,
    Code.computesInTime_program _ 17 fun Φ w hw _ ↦ ?_, fun Φ w hn _ ↦ ?_⟩
  · have hfit_mult : Fits w (C_mult * Φ.scale ^ 1) :=
      fits_const_mul_pow_of_logWidth (by have := Φ.three_le_scale; omega) hw
    refine exec_deg1MaxCSPCode hdeg Φ (hfit_mult.of_le ?_)
    have hsc : Φ.scale + 2 ≤ 3 * Φ.scale := by have := Φ.three_le_scale; omega
    rw [pow_one, show C_mult * Φ.scale = (4 * k + 30) * (R_max + 2) * (3 * Φ.scale) by
      dsimp [C_mult]; ring]
    exact Nat.mul_le_mul_left _ hsc
  · rw [Real.rpow_one]
    have hnat : timeFn Φ w + 1 ≤ K_tot * (Φ.constraints.length + Φ.n) := by
      dsimp only [timeFn, K_tot]; nlinarith
    exact_mod_cast hnat

/-- **Theorem 4.3(1)** (`article.tex:173, 479`, `minCSP_k(F)`): for any Boolean constraint family
`F` with `familyDegree F ≤ 1`, `minCSP_k(F)` is solvable in linear `O(m + n)` Word-RAM time. -/
theorem minCSPInLinearPlusRate_of_familyDegree_le_one {F : ConstraintFamily} (k : ℕ)
    (hdeg : familyDegree F ≤ 1) :
    MinCSPInLinearPlusRate F k 1 := by
  have hdeg_neg : familyDegree (negConstraintFamily F) ≤ 1 := by
    rwa [familyDegree_negConstraintFamily]
  exact (maxCSPInLinearPlusRate_neg_iff_minCSPInLinearPlusRate (by norm_num)).mp
    (maxCSPInLinearPlusRate_of_familyDegree_le_one k hdeg_neg)

/-- Set-instance `O(n)` corollary of Theorem 4.3(1) when `familyMaxArity F ≤ 1`. -/
theorem maxCSPSetAtRate_of_familyDegree_le_one {F : ConstraintFamily} (k : ℕ)
    (hdeg : familyDegree F ≤ 1) (har : familyMaxArity F ≤ 1) :
    MaxCSPSetAtRate F k 1 :=
  maxCSPSetAtRate_of_linearPlusRate (by exact_mod_cast har)
    (maxCSPInLinearPlusRate_of_familyDegree_le_one k hdeg)

/-- Set-instance `O(n)` `minCSP_k(F)` corollary of Theorem 4.3(1) when `familyMaxArity F ≤ 1`. -/
theorem minCSPSetAtRate_of_familyDegree_le_one {F : ConstraintFamily} (k : ℕ)
    (hdeg : familyDegree F ≤ 1) (har : familyMaxArity F ≤ 1) :
    MinCSPSetAtRate F k 1 :=
  (maxCSPSetAtRate_neg_iff_minCSPSetAtRate (by norm_num)).mp
    (maxCSPSetAtRate_of_familyDegree_le_one k
      (by rwa [familyDegree_negConstraintFamily])
      (by rwa [familyMaxArity_negConstraintFamily]))

end Papers.arxiv_2505_17314

end
