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

public import Papers.arxiv_2512_09374.TC1CircuitCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Tree `ZMod p` Iterated Matrix Multiplication in `UniformTC1`

Constructs the 4-layer pairwise one-hot `ZMod p` matrix-multiply halving block `immStepBlock` and
its `L`-fold iteration `immZModBlock` (`4 * L` threshold layers), proving exact semantic
correctness (`immZModBlock_eval_prod`) and logspace uniformity (`budget_immStepWW`,
`budget_immStepTh`, `budget_immStepNeg`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Wire Layout and 4-Layer `ZMod p` Matrix-Multiply Halving Block -/

section ZModIMM

/-- Number of wires for one `s × s` one-hot `ZMod p` matrix. -/
@[expose] def zmodMatSize (s p : ℕ) : ℕ := s * s * p

/-- Wire index of `(q, i, j, c)` in a bank of `s × s` one-hot `ZMod p` matrices. -/
@[expose] def zmodMatWire (s p q i j c : ℕ) : ℕ :=
  q * (s * s * p) + (i * s + j) * p + c

theorem zmodMatWire_eq (s p q i j c : ℕ) :
    zmodMatWire s p q i j c = q * (s * s * p) + (i * s + j) * p + c := rfl

/-- Wire capacity dominating all 4 layers of `immStepBlock p s L`. -/
@[expose] def immWidth (p s L : ℕ) : ℕ :=
  2 * 2 ^ L * (s + 1) ^ 3 * (p + 1) ^ 2 + 1

theorem immWidth_eq (p s L : ℕ) :
    immWidth p s L = 2 * 2 ^ L * (s + 1) ^ 3 * (p + 1) ^ 2 + 1 := rfl

private theorem immWidth_ge (p s L : ℕ) :
    2 * (2 ^ L * ((s + 1) ^ 3 * (p + 1) ^ 2)) < immWidth p s L := by
  unfold immWidth
  have heq : 2 * 2 ^ L * (s + 1) ^ 3 * (p + 1) ^ 2 =
      2 * (2 ^ L * ((s + 1) ^ 3 * (p + 1) ^ 2)) := by ring
  omega

theorem zmodMatWire_lt_immWidth {p s L q i j c : ℕ} (hq : q < 2 ^ L) (hi : i < s)
    (hj : j < s) (hc : c < p) : zmodMatWire s p q i j c < immWidth p s L := by
  unfold zmodMatWire
  have h1 : i * s + j < s * s := by nlinarith
  have h2 : (i * s + j) * p + c < s * s * p := by nlinarith
  have h3 : q * (s * s * p) + ((i * s + j) * p + c) < 2 ^ L * (s * s * p) := by
    have hq1 : (q + 1) * (s * s * p) ≤ 2 ^ L * (s * s * p) := Nat.mul_le_mul_right _ hq
    rw [Nat.add_mul, one_mul] at hq1; omega
  have h4 : s * s * p ≤ (s + 1) ^ 3 * (p + 1) ^ 2 :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have h5 : 2 ^ L * (s * s * p) ≤ 2 ^ L * ((s + 1) ^ 3 * (p + 1) ^ 2) :=
    Nat.mul_le_mul_left _ h4
  have h6 := immWidth_ge p s L
  omega

/-- One-hot encoding predicate for a bank `M : Fin K → Matrix (Fin s) (Fin s) (ZMod p)` on wire
vector `x : Fin W → Bool`. -/
@[expose] def EncodesZModBank {K s p W : ℕ} (M : Fin K → Matrix (Fin s) (Fin s) (ZMod p))
    (x : Fin W → Bool) : Prop :=
  ∀ (q : Fin K) (i j : Fin s) (c : Fin p) (h : zmodMatWire s p q.val i.val j.val c.val < W),
    x ⟨zmodMatWire s p q.val i.val j.val c.val, h⟩ = decide ((M q i j).val = c.val)

/-- Layer-1 wire index for product bit `P[q, i, j, l, a, b] = A[2q, i, l, a] ∧ B[2q+1, l, j, b]`. -/
@[expose] def immProdWire (s p q i j l a b : ℕ) : ℕ :=
  ((((q * s + i) * s + j) * s + l) * p + a) * p + b

/-- Layer-2 wire index for `GE[q, i, j, v]` (`side = 0`) and `LT[q, i, j, v]` (`side = 1`). -/
@[expose] def immCmpWire (s p q i j v side : ℕ) : ℕ :=
  (((q * s + i) * s + j) * (s * p + 1) + v) * 2 + side

/-- Layer-3 wire index for `EQ[q, i, j, v] = GE[q, i, j, v] ∧ LT[q, i, j, v]`. -/
@[expose] def immEqWire (s p q i j v : ℕ) : ℕ :=
  ((q * s + i) * s + j) * (s * p + 1) + v

theorem immProdWire_lt {p s L q i j l a b : ℕ} (hq : q < 2 ^ L) (hi : i < s) (hj : j < s)
    (hl : l < s) (ha : a < p) (hb : b < p) : immProdWire s p q i j l a b < immWidth p s L := by
  unfold immProdWire
  have h1 : q * s + i < 2 ^ L * s := by nlinarith
  have h2 : (q * s + i) * s + j < 2 ^ L * s * s := by nlinarith
  have h3 : ((q * s + i) * s + j) * s + l < 2 ^ L * s * s * s := by nlinarith
  have h4 : (((q * s + i) * s + j) * s + l) * p + a < 2 ^ L * s * s * s * p := by nlinarith
  have h5 : ((((q * s + i) * s + j) * s + l) * p + a) * p + b < 2 ^ L * s * s * s * p * p := by
    nlinarith
  have h6 : 2 ^ L * (s * s * s * (p * p)) ≤ 2 ^ L * ((s + 1) ^ 3 * (p + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by nlinarith) (by nlinarith))
  have h7 : 2 ^ L * s * s * s * p * p = 2 ^ L * (s * s * s * (p * p)) := by ring
  have h8 := immWidth_ge p s L
  omega

theorem immCmpWire_lt {p s L q i j v side : ℕ} (hq : q < 2 ^ L) (hi : i < s) (hj : j < s)
    (hv : v < s * p + 1) (hs : side < 2) : immCmpWire s p q i j v side < immWidth p s L := by
  unfold immCmpWire
  have h1 : q * s + i < 2 ^ L * s := by nlinarith
  have h2 : (q * s + i) * s + j < 2 ^ L * s * s := by nlinarith
  have h3 : ((q * s + i) * s + j) * (s * p + 1) + v < 2 ^ L * s * s * (s * p + 1) := by nlinarith
  have h4 : (((q * s + i) * s + j) * (s * p + 1) + v) * 2 + side <
      2 * (2 ^ L * s * s * (s * p + 1)) := by nlinarith
  have h5 : s * s * (s * p + 1) ≤ (s + 1) ^ 3 * (p + 1) ^ 2 := by
    have ha : s * p + 1 ≤ (s + 1) * (p + 1) := by nlinarith
    have hb : s * s * (s * p + 1) ≤ (s + 1) ^ 2 * ((s + 1) * (p + 1)) :=
      Nat.mul_le_mul (by nlinarith) ha
    have hc : (s + 1) ^ 2 * ((s + 1) * (p + 1)) = (s + 1) ^ 3 * (p + 1) := by ring
    exact hb.trans (hc ▸ Nat.mul_le_mul_left _ (by nlinarith))
  have h6 : 2 * (2 ^ L * (s * s * (s * p + 1))) ≤
      2 * (2 ^ L * ((s + 1) ^ 3 * (p + 1) ^ 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
  have h7 : 2 * (2 ^ L * s * s * (s * p + 1)) = 2 * (2 ^ L * (s * s * (s * p + 1))) := by ring
  have h8 := immWidth_ge p s L
  omega

theorem immEqWire_lt {p s L q i j v : ℕ} (hq : q < 2 ^ L) (hi : i < s) (hj : j < s)
    (hv : v < s * p + 1) : immEqWire s p q i j v < immWidth p s L := by
  have h := immCmpWire_lt (side := 0) hq hi hj hv (by omega)
  unfold immCmpWire at h
  unfold immEqWire
  omega

/-- Closed-form wire weights for the 4-layer pairwise `ZMod p` matrix-multiply halving step. -/
@[expose] def immStepWW (p s L ℓ dst src : ℕ) : ℕ :=
  let half := 2 ^ (L - 1)
  if p < 2 ∨ s = 0 ∨ L = 0 then 0
  else if ℓ = 0 then
    let b := dst % p; let r1 := dst / p; let a := r1 % p; let r2 := r1 / p
    let l := r2 % s; let r3 := r2 / s; let j := r3 % s; let r4 := r3 / s
    let i := r4 % s; let q := r4 / s
    if q < half then
      (if src = zmodMatWire s p (2 * q) i l a then 1 else 0) +
      (if src = zmodMatWire s p (2 * q + 1) l j b then 1 else 0)
    else 0
  else if ℓ = 1 then
    let r0 := dst / 2; let r1 := r0 / (s * p + 1); let j := r1 % s; let r2 := r1 / s
    let i := r2 % s; let q := r2 / s
    let b := src % p; let s1 := src / p; let a := s1 % p; let s2 := s1 / p
    let l := s2 % s; let s3 := s2 / s; let j' := s3 % s; let s4 := s3 / s
    let i' := s4 % s; let q' := s4 / s
    if q < half ∧ q' = q ∧ i' = i ∧ j' = j ∧ l < s ∧ a < p ∧ b < p ∧
        src = immProdWire s p q i j l a b then (a * b) % p
    else 0
  else if ℓ = 2 then
    let v := dst % (s * p + 1); let r1 := dst / (s * p + 1); let j := r1 % s; let r2 := r1 / s
    let i := r2 % s; let q := r2 / s
    if q < half then
      (if src = immCmpWire s p q i j v 0 then 1 else 0) +
      (if src = immCmpWire s p q i j v 1 then 1 else 0)
    else 0
  else if ℓ = 3 then
    let c := dst % p; let r1 := dst / p; let j := r1 % s; let r2 := r1 / s
    let i := r2 % s; let q := r2 / s
    let v := src % (s * p + 1); let s1 := src / (s * p + 1); let j' := s1 % s; let s2 := s1 / s
    let i' := s2 % s; let q' := s2 / s
    if q < half ∧ q' = q ∧ i' = i ∧ j' = j ∧ v % p = c ∧
        src = immEqWire s p q i j v then 1
    else 0
  else 0

/-- Closed-form thresholds for the 4-layer pairwise `ZMod p` matrix-multiply halving step. -/
@[expose] def immStepTh (p s L ℓ dst : ℕ) : ℕ :=
  let half := 2 ^ (L - 1)
  if p < 2 ∨ s = 0 ∨ L = 0 then 1
  else if ℓ = 0 then 2
  else if ℓ = 1 then
    let side := dst % 2
    let v := (dst / 2) % (s * p + 1)
    if side = 0 then v else v + 1
  else if ℓ = 2 then 2
  else if ℓ = 3 then
    let c := dst % p; let r1 := dst / p; let j := r1 % s; let r2 := r1 / s
    let i := r2 % s; let q := r2 / s
    if q < half then 1
    else if q < 2 ^ L then if c = (if i = j then 1 else 0) then 0 else 1
    else 1
  else 1

/-- Closed-form negation flags for the 4-layer pairwise `ZMod p` matrix-multiply halving step. -/
@[expose] def immStepNeg (p s L ℓ dst : ℕ) : Bool :=
  if p < 2 ∨ s = 0 ∨ L = 0 then false
  else if ℓ = 1 then decide (dst % 2 = 1)
  else false

/-- Fan-in bound for `immStepBlock p s L`. -/
@[expose] def immStepFanIn (p s : ℕ) : ℕ :=
  s * p ^ 3 + s * p + 3

theorem immStepFanIn_eq (p s : ℕ) : immStepFanIn p s = s * p ^ 3 + s * p + 3 := rfl

theorem immStepWW_sum_le (p s L : ℕ) (ℓ : Fin 4) (dst : Fin (immWidth p s L)) :
    ∑ src : Fin (immWidth p s L), immStepWW p s L ℓ.val dst.val src.val ≤ immStepFanIn p s := by
  by_cases hdeg : p < 2 ∨ s = 0 ∨ L = 0
  · simp only [immStepWW, hdeg, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
  push Not at hdeg
  obtain ⟨hp2, hs0, hL0⟩ := hdeg
  have hnd : ¬ (p < 2 ∨ s = 0 ∨ L = 0) := by omega
  have hℓ : ℓ.val = 0 ∨ ℓ.val = 1 ∨ ℓ.val = 2 ∨ ℓ.val = 3 := by omega
  rcases hℓ with h0 | h1 | h2 | h3
  · simp only [immStepWW, h0, hnd, ↓reduceIte]
    split_ifs with hq
    · calc ∑ src : Fin (immWidth p s L),
            ((if src.val = _ then 1 else 0) + (if src.val = _ then 1 else 0))
          = (∑ src : Fin (immWidth p s L), if src.val = _ then 1 else 0) +
            (∑ src : Fin (immWidth p s L), if src.val = _ then 1 else 0) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := Nat.add_le_add
            (by rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb =>
              Fin.ext (by simp at ha hb; omega))
            (by rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb =>
              Fin.ext (by simp at ha hb; omega))
        _ ≤ immStepFanIn p s := by unfold immStepFanIn; omega
    · simp
  · simp only [immStepWW, h1, hnd, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    set r0 := dst.val / 2; set r1 := r0 / (s * p + 1); set j := r1 % s
    set r2 := r1 / s; set i := r2 % s; set q := r2 / s
    by_cases hq : q < 2 ^ (L - 1)
    · have hS : (Finset.univ.filter fun src : Fin (immWidth p s L) =>
          let b := src.val % p; let s1 := src.val / p; let a := s1 % p; let s2 := s1 / p
          let l := s2 % s; let s3 := s2 / s; let j' := s3 % s; let s4 := s3 / s
          let i' := s4 % s; let q' := s4 / s
          q < 2 ^ (L - 1) ∧ q' = q ∧ i' = i ∧ j' = j ∧ l < s ∧ a < p ∧ b < p ∧
            src.val = immProdWire s p q i j l a b).card ≤ s * p * p := by
        let f : Fin s × Fin p × Fin p → ℕ :=
          fun t => immProdWire s p q i j t.1.val t.2.1.val t.2.2.val
        have hsub : (Finset.univ.filter fun src : Fin (immWidth p s L) =>
            let b := src.val % p; let s1 := src.val / p; let a := s1 % p; let s2 := s1 / p
            let l := s2 % s; let s3 := s2 / s; let j' := s3 % s; let s4 := s3 / s
            let i' := s4 % s; let q' := s4 / s
            q < 2 ^ (L - 1) ∧ q' = q ∧ i' = i ∧ j' = j ∧ l < s ∧ a < p ∧ b < p ∧
              src.val = immProdWire s p q i j l a b).image Fin.val ⊆ Finset.univ.image f := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨src, hc, rfl⟩ := hx
          refine ⟨(⟨src.val / p / p % s, hc.2.2.2.2.1⟩, ⟨src.val / p % p, hc.2.2.2.2.2.1⟩,
            ⟨src.val % p, hc.2.2.2.2.2.2.1⟩), hc.2.2.2.2.2.2.2.symm⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [mul_assoc]))
      calc ∑ src : Fin (immWidth p s L), _
          ≤ ∑ src ∈ Finset.univ.filter (fun src : Fin (immWidth p s L) =>
              let b := src.val % p; let s1 := src.val / p; let a := s1 % p; let s2 := s1 / p
              let l := s2 % s; let s3 := s2 / s; let j' := s3 % s; let s4 := s3 / s
              let i' := s4 % s; let q' := s4 / s
              q < 2 ^ (L - 1) ∧ q' = q ∧ i' = i ∧ j' = j ∧ l < s ∧ a < p ∧ b < p ∧
                src.val = immProdWire s p q i j l a b), p := by
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum fun src _ => (Nat.mod_lt _ (by omega)).le
        _ ≤ s * p * p * p := by
            rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right p hS
        _ ≤ immStepFanIn p s := by unfold immStepFanIn; nlinarith [show p ^ 3 = p * p * p by ring]
    · simp [hq]
  · simp only [immStepWW, h2, hnd, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    split_ifs with hq
    · calc ∑ src : Fin (immWidth p s L),
            ((if src.val = _ then 1 else 0) + (if src.val = _ then 1 else 0))
          = (∑ src : Fin (immWidth p s L), if src.val = _ then 1 else 0) +
            (∑ src : Fin (immWidth p s L), if src.val = _ then 1 else 0) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := Nat.add_le_add
            (by rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb =>
              Fin.ext (by simp at ha hb; omega))
            (by rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb =>
              Fin.ext (by simp at ha hb; omega))
        _ ≤ immStepFanIn p s := by unfold immStepFanIn; omega
    · simp
  · simp only [immStepWW, h3, hnd, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
    set c := dst.val % p; set r1 := dst.val / p; set j := r1 % s
    set r2 := r1 / s; set i := r2 % s; set q := r2 / s
    by_cases hq : q < 2 ^ (L - 1)
    · have hS : (Finset.univ.filter fun src : Fin (immWidth p s L) =>
          let v := src.val % (s * p + 1); let s1 := src.val / (s * p + 1)
          let j' := s1 % s; let s2 := s1 / s; let i' := s2 % s; let q' := s2 / s
          q < 2 ^ (L - 1) ∧ q' = q ∧ i' = i ∧ j' = j ∧ v % p = c ∧
            src.val = immEqWire s p q i j v).card ≤ s * p + 1 := by
        let f : Fin (s * p + 1) → ℕ := fun v => immEqWire s p q i j v.val
        have hsub : (Finset.univ.filter fun src : Fin (immWidth p s L) =>
            let v := src.val % (s * p + 1); let s1 := src.val / (s * p + 1)
            let j' := s1 % s; let s2 := s1 / s; let i' := s2 % s; let q' := s2 / s
            q < 2 ^ (L - 1) ∧ q' = q ∧ i' = i ∧ j' = j ∧ v % p = c ∧
              src.val = immEqWire s p q i j v).image Fin.val ⊆ Finset.univ.image f := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨src, hc, rfl⟩ := hx
          exact ⟨⟨src.val % (s * p + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, hc.2.2.2.2.2.symm⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      rw [Finset.sum_boole, Nat.cast_id]
      exact hS.trans (by unfold immStepFanIn; omega)
    · simp [hq]

/-- 4-layer pairwise `ZMod p` matrix-multiply halving block. -/
@[expose] def immStepBlock (p s L : ℕ) : LayeredBlock (immWidth p s L) where
  depth := 4
  wireWeight ℓ dst src := immStepWW p s L ℓ.val dst.val src.val
  thresh ℓ dst := immStepTh p s L ℓ.val dst.val
  neg ℓ dst := immStepNeg p s L ℓ.val dst.val
  fanInBound := immStepFanIn p s
  fanIn_le := immStepWW_sum_le p s L

@[simp]
theorem immStepBlock_depth (p s L : ℕ) : (immStepBlock p s L).depth = 4 := rfl

theorem immStepBlock_fanInBound (p s L : ℕ) :
    (immStepBlock p s L).fanInBound = immStepFanIn p s := rfl

theorem immStepBlock_wireWeight (p s L : ℕ) (ℓ : Fin 4) (dst src : Fin (immWidth p s L)) :
    (immStepBlock p s L).wireWeight ℓ dst src = immStepWW p s L ℓ.val dst.val src.val := rfl

theorem immStepBlock_thresh (p s L : ℕ) (ℓ : Fin 4) (dst : Fin (immWidth p s L)) :
    (immStepBlock p s L).thresh ℓ dst = immStepTh p s L ℓ.val dst.val := rfl

theorem immStepBlock_neg (p s L : ℕ) (ℓ : Fin 4) (dst : Fin (immWidth p s L)) :
    (immStepBlock p s L).neg ℓ dst = immStepNeg p s L ℓ.val dst.val := rfl

/-- Binary-tree `ZMod p` iterated matrix multiplication block (`4 * L` layers). -/
@[expose] def immZModBlock (p s L : ℕ) : LayeredBlock (immWidth p s L) :=
  (immStepBlock p s L).iter L

theorem immZModBlock_eq (p s L : ℕ) : immZModBlock p s L = (immStepBlock p s L).iter L := rfl

theorem immZModBlock_depth_eq (p s L : ℕ) : (immZModBlock p s L).depth = L * 4 := rfl

theorem immZModBlock_wireWeight (p s L : ℕ) (ℓ : Fin (immZModBlock p s L).depth)
    (dst src : Fin (immWidth p s L)) :
    (immZModBlock p s L).wireWeight ℓ dst src = immStepWW p s L (ℓ.val % 4) dst.val src.val := rfl

theorem immZModBlock_thresh (p s L : ℕ) (ℓ : Fin (immZModBlock p s L).depth)
    (dst : Fin (immWidth p s L)) :
    (immZModBlock p s L).thresh ℓ dst = immStepTh p s L (ℓ.val % 4) dst.val := rfl

theorem immZModBlock_neg (p s L : ℕ) (ℓ : Fin (immZModBlock p s L).depth)
    (dst : Fin (immWidth p s L)) :
    (immZModBlock p s L).neg ℓ dst = immStepNeg p s L (ℓ.val % 4) dst.val := rfl

@[simp]
theorem immZModBlock_depth (p s L : ℕ) : (immZModBlock p s L).depth = 4 * L := by
  simp only [immZModBlock, LayeredBlock.iter_depth, immStepBlock_depth, Nat.mul_comm]

/-! ### 2. Semantic Correctness of `immZModBlock` -/

/-- Pairwise matrix-product halving map on a bank of `2^L` matrices (padded by `1` in the upper
half). -/
@[expose] def halveBank {R : Type*} [Semiring R] {s L : ℕ}
    (M : Fin (2 ^ L) → Matrix (Fin s) (Fin s) R) : Fin (2 ^ L) → Matrix (Fin s) (Fin s) R :=
  fun q =>
    if h : 2 * q.val + 1 < 2 ^ L then M ⟨2 * q.val, by omega⟩ * M ⟨2 * q.val + 1, h⟩ else 1

private theorem listProd_ofFn_halveBank {R : Type*} [Semiring R] {s L : ℕ} (hL : 0 < L)
    (M : Fin (2 ^ L) → Matrix (Fin s) (Fin s) R) :
    (List.ofFn (halveBank M)).prod = (List.ofFn M).prod := by
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, pow_succ']
  have hgen : ∀ (k : ℕ) (f : Fin (2 * k) → Matrix (Fin s) (Fin s) R),
      (List.ofFn (fun i : Fin k => f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩)).prod =
        (List.ofFn f).prod := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [List.ofFn_succ, List.prod_cons]
      let g : Fin (2 * k) → Matrix (Fin s) (Fin s) R := fun j => f ⟨j.val + 2, by omega⟩
      have hlist : List.ofFn f = f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ :: List.ofFn g := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        cases i with
        | zero => simp
        | succ i' =>
          cases i' with
          | zero => simp
          | succ i'' => simp [g]
      have hsplit : (List.ofFn f).prod = (f ⟨0, by omega⟩ * f ⟨1, by omega⟩) * (List.ofFn g).prod
          := by rw [hlist, List.prod_cons, List.prod_cons, mul_assoc]
      rw [hsplit]
      congr 1
      have htail : (fun i : Fin k =>
          f ⟨2 * i.succ.val, by omega⟩ * f ⟨2 * i.succ.val + 1, by omega⟩) =
          (fun i : Fin k => g ⟨2 * i.val, by omega⟩ * g ⟨2 * i.val + 1, by omega⟩) := by
        funext i; dsimp [g]; congr 2
      rw [htail]
      exact ih g
  have h1 : (List.ofFn (halveBank M)).prod =
      (List.ofFn (fun i : Fin (2 ^ (L - 1)) =>
        M ⟨2 * i.val, by omega⟩ * M ⟨2 * i.val + 1, by omega⟩)).prod := by
    have hsplit : List.ofFn (halveBank M) =
        List.ofFn (fun i : Fin (2 ^ (L - 1)) =>
          M ⟨2 * i.val, by omega⟩ * M ⟨2 * i.val + 1, by omega⟩) ++
        List.replicate (2 ^ (L - 1)) (1 : Matrix (Fin s) (Fin s) R) := by
      refine List.ext_getElem (by simp [h2L]; omega) fun i h1 h2 => ?_
      rw [List.getElem_ofFn, List.getElem_append]
      by_cases hi : i < 2 ^ (L - 1)
      · simp [hi, halveBank, show 2 * i + 1 < 2 ^ L by omega]
      · simp [hi, halveBank, show ¬ 2 * i + 1 < 2 ^ L by omega]
    rw [hsplit, List.prod_append, List.prod_replicate, one_pow, mul_one]
  rw [h1]
  let f : Fin (2 * 2 ^ (L - 1)) → Matrix (Fin s) (Fin s) R := fun i => M ⟨i.val, by omega⟩
  have hM : List.ofFn M = List.ofFn f :=
    List.ext_getElem (by simp [h2L]) fun i h1 h2 => by simp [f]
  rw [hM]
  exact hgen (2 ^ (L - 1)) f

private theorem halveBank_iter_eq_one_of_ge {R : Type*} [Semiring R] {s L : ℕ}
    (M : Fin (2 ^ L) → Matrix (Fin s) (Fin s) R) :
    ∀ t (q : Fin (2 ^ L)), 2 ^ (L - t) ≤ q.val → halveBank^[t] M q = 1 := by
  intro t
  induction t with
  | zero => intro q hq; have := q.isLt; simp at hq; omega
  | succ t ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    by_cases hlt : 2 * q.val + 1 < 2 ^ L
    · simp only [halveBank, hlt, ↓reduceDIte]
      have hge1 : 2 ^ (L - t) ≤ 2 * q.val := by
        by_cases hLt : t < L
        · rw [show L - t = (L - (t + 1)) + 1 by omega, pow_succ']; omega
        · rw [show L - t = 0 by omega, pow_zero]
          rw [show L - (t + 1) = 0 by omega, pow_zero] at hq; omega
      rw [ih ⟨2 * q.val, by omega⟩ hge1, ih ⟨2 * q.val + 1, hlt⟩ (hge1.trans (Nat.le_succ _)),
        one_mul]
    · simp [halveBank, hlt]

theorem halveBank_iter_zero {R : Type*} [Semiring R] {s L : ℕ}
    (M : Fin (2 ^ L) → Matrix (Fin s) (Fin s) R) :
    halveBank^[L] M ⟨0, by positivity⟩ = (List.ofFn M).prod := by
  have hprod : ∀ t ≤ L, (List.ofFn (halveBank^[t] M)).prod = (List.ofFn M).prod := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', listProd_ofFn_halveBank (by omega), ih (by omega)]
  have htail : ∀ q : Fin (2 ^ L), q.val ≠ 0 → halveBank^[L] M q = 1 := fun q hq =>
    halveBank_iter_eq_one_of_ge M L q (by simp; omega)
  have hsplit : List.ofFn (halveBank^[L] M) =
      halveBank^[L] M ⟨0, by positivity⟩ ::
        List.replicate (2 ^ L - 1) (1 : Matrix (Fin s) (Fin s) R) := by
    have hpos : 0 < 2 ^ L := by positivity
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' + 1 < 2 ^ L := by simpa [List.length_ofFn] using h1
      simp [htail ⟨i' + 1, hi'⟩ (Nat.succ_ne_zero i')]
  rw [← hprod L le_rfl, hsplit, List.prod_cons, List.prod_replicate, one_pow, mul_one]

private theorem immProdWire_decode {s p q i j l a b : ℕ} (hi : i < s) (hj : j < s) (hl : l < s)
    (ha : a < p) (hb : b < p) :
    let w := immProdWire s p q i j l a b
    w % p = b ∧ (w / p) % p = a ∧ (w / p / p) % s = l ∧
    (w / p / p / s) % s = j ∧ (w / p / p / s / s) % s = i ∧
    w / p / p / s / s / s = q := by
  have hp : 0 < p := by omega
  have hs : 0 < s := by omega
  have d0 : immProdWire s p q i j l a b % p = b := mul_add_mod_right hb
  have q0 : immProdWire s p q i j l a b / p = (((q * s + i) * s + j) * s + l) * p + a :=
    mul_add_div_right hp hb
  have d1 : (immProdWire s p q i j l a b / p) % p = a := by rw [q0]; exact mul_add_mod_right ha
  have q1 : immProdWire s p q i j l a b / p / p = ((q * s + i) * s + j) * s + l := by
    rw [q0]; exact mul_add_div_right hp ha
  have d2 : (immProdWire s p q i j l a b / p / p) % s = l := by rw [q1]; exact mul_add_mod_right hl
  have q2 : immProdWire s p q i j l a b / p / p / s = (q * s + i) * s + j := by
    rw [q1]; exact mul_add_div_right hs hl
  have d3 : (immProdWire s p q i j l a b / p / p / s) % s = j := by
    rw [q2]; exact mul_add_mod_right hj
  have q3 : immProdWire s p q i j l a b / p / p / s / s = q * s + i := by
    rw [q2]; exact mul_add_div_right hs hj
  have d4 : (immProdWire s p q i j l a b / p / p / s / s) % s = i := by
    rw [q3]; exact mul_add_mod_right hi
  have q4 : immProdWire s p q i j l a b / p / p / s / s / s = q := by
    rw [q3]; exact mul_add_div_right hs hi
  exact ⟨d0, d1, d2, d3, d4, q4⟩

private theorem immEqWire_decode {s p q i j v : ℕ} (hi : i < s) (hj : j < s) (hv : v < s * p + 1) :
    let w := immEqWire s p q i j v
    w % (s * p + 1) = v ∧ (w / (s * p + 1)) % s = j ∧
    (w / (s * p + 1) / s) % s = i ∧ w / (s * p + 1) / s / s = q := by
  have hs : 0 < s := by omega
  have hm : 0 < s * p + 1 := Nat.succ_pos _
  have d0 : immEqWire s p q i j v % (s * p + 1) = v := mul_add_mod_right hv
  have q0 : immEqWire s p q i j v / (s * p + 1) = (q * s + i) * s + j := mul_add_div_right hm hv
  have d1 : (immEqWire s p q i j v / (s * p + 1)) % s = j := by rw [q0]; exact mul_add_mod_right hj
  have q1 : immEqWire s p q i j v / (s * p + 1) / s = q * s + i := by
    rw [q0]; exact mul_add_div_right hs hj
  have d2 : (immEqWire s p q i j v / (s * p + 1) / s) % s = i := by
    rw [q1]; exact mul_add_mod_right hi
  have q2 : immEqWire s p q i j v / (s * p + 1) / s / s = q := by
    rw [q1]; exact mul_add_div_right hs hi
  exact ⟨d0, d1, d2, q2⟩

private theorem zmodMatWire_decode {s p q i j c : ℕ} (hi : i < s) (hj : j < s) (hc : c < p) :
    let w := zmodMatWire s p q i j c
    w % p = c ∧ (w / p) % s = j ∧ (w / p / s) % s = i ∧ w / p / s / s = q := by
  have hs : 0 < s := by omega
  have hp : 0 < p := by omega
  have hrew : zmodMatWire s p q i j c = ((q * s + i) * s + j) * p + c := by
    unfold zmodMatWire; ring
  have d0 : zmodMatWire s p q i j c % p = c := by rw [hrew]; exact mul_add_mod_right hc
  have q0 : zmodMatWire s p q i j c / p = (q * s + i) * s + j := by
    rw [hrew]; exact mul_add_div_right hp hc
  have d1 : (zmodMatWire s p q i j c / p) % s = j := by rw [q0]; exact mul_add_mod_right hj
  have q1 : zmodMatWire s p q i j c / p / s = q * s + i := by
    rw [q0]; exact mul_add_div_right hs hj
  have d2 : (zmodMatWire s p q i j c / p / s) % s = i := by rw [q1]; exact mul_add_mod_right hi
  have q2 : zmodMatWire s p q i j c / p / s / s = q := by rw [q1]; exact mul_add_div_right hs hi
  exact ⟨d0, d1, d2, q2⟩

/-- Exact semantic correctness of one 4-layer halving step `immStepBlock p s L`. -/
theorem immStepBlock_encodes {p s L : ℕ} (hp : 2 ≤ p) (hs : 0 < s) (hL : 0 < L)
    (M : Fin (2 ^ L) → Matrix (Fin s) (Fin s) (ZMod p))
    (x : Fin (immWidth p s L) → Bool) (hx : EncodesZModBank M x) :
    EncodesZModBank (halveBank M) ((immStepBlock p s L).eval x) := by
  have : NeZero p := ⟨by omega⟩
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, pow_succ']
  have hnotdeg : ¬ (p < 2 ∨ s = 0 ∨ L = 0) := by omega
  let B := immStepBlock p s L
  -- Layer 1: product bits `P[q, i, j, l, a, b]`
  have hL1 : ∀ (q : Fin (2 ^ (L - 1))) (i j l : Fin s) (a b : Fin p),
      let w : Fin (immWidth p s L) := ⟨immProdWire s p q.val i.val j.val l.val a.val b.val,
        immProdWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt l.isLt a.isLt b.isLt⟩
      B.evalLayer x 1 w =
        (decide ((M ⟨2 * q.val, by omega⟩ i l).val = a.val) &&
         decide ((M ⟨2 * q.val + 1, by omega⟩ l j).val = b.val)) := by
    intro q i j l a b
    dsimp only
    obtain ⟨d0, d1, d2, d3, d4, q4⟩ :=
      immProdWire_decode (q := q.val) i.isLt j.isLt l.isLt a.isLt b.isLt
    rw [LayeredBlock.evalLayer_succ B x (by dsimp [B, immStepBlock]; omega)]
    change (immStepNeg p s L 0 (immProdWire s p q.val i.val j.val l.val a.val b.val) ^^
      decide (immStepTh p s L 0 (immProdWire s p q.val i.val j.val l.val a.val b.val) ≤
        ∑ src : Fin (immWidth p s L),
          immStepWW p s L 0 (immProdWire s p q.val i.val j.val l.val a.val b.val) src.val *
            (B.evalLayer x 0 src).toNat)) = _
    simp only [immStepNeg, immStepTh, immStepWW, hnotdeg, show (0 : ℕ) ≠ 1 by omega, ↓reduceIte,
      Bool.false_xor]
    rw [d0, d1, d2, d3, d4, q4]
    simp only [q.isLt, ↓reduceIte]
    let wA : Fin (immWidth p s L) := ⟨zmodMatWire s p (2 * q.val) i.val l.val a.val,
      zmodMatWire_lt_immWidth (by omega) i.isLt l.isLt a.isLt⟩
    let wB : Fin (immWidth p s L) := ⟨zmodMatWire s p (2 * q.val + 1) l.val j.val b.val,
      zmodMatWire_lt_immWidth (by omega) l.isLt j.isLt b.isLt⟩
    have hsum : (∑ src : Fin (immWidth p s L),
        ((if src.val = wA.val then 1 else 0) + (if src.val = wB.val then 1 else 0)) *
          (x src).toNat) = (x wA).toNat + (x wB).toNat := by
      simp_rw [Nat.add_mul]
      rw [Finset.sum_add_distrib]
      have hA : (∑ src : Fin (immWidth p s L),
          (if src.val = wA.val then 1 else 0) * (x src).toNat) = (x wA).toNat := by
        rw [Finset.sum_eq_single wA]
        · simp
        · intro src _ hne; simp [show src.val ≠ wA.val from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ wA) h
      have hB : (∑ src : Fin (immWidth p s L),
          (if src.val = wB.val then 1 else 0) * (x src).toNat) = (x wB).toNat := by
        rw [Finset.sum_eq_single wB]
        · simp
        · intro src _ hne; simp [show src.val ≠ wB.val from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ wB) h
      rw [hA, hB]
    rw [LayeredBlock.evalLayer_zero, hsum, hx ⟨2 * q.val, by omega⟩ i l a wA.isLt,
      hx ⟨2 * q.val + 1, by omega⟩ l j b wB.isLt]
    cases decide ((M ⟨2 * q.val, by omega⟩ i l).val = a.val) <;>
      cases decide ((M ⟨2 * q.val + 1, by omega⟩ l j).val = b.val) <;> decide
  let rawSum (q : Fin (2 ^ (L - 1))) (i j : Fin s) : ℕ :=
    ∑ l : Fin s, ((M ⟨2 * q.val, by omega⟩ i l).val * (M ⟨2 * q.val + 1, by omega⟩ l j).val) % p
  have hrawSum_le : ∀ q i j, rawSum q i j < s * p + 1 := fun q i j => by
    have : rawSum q i j ≤ ∑ _l : Fin s, (p - 1) :=
      Finset.sum_le_sum fun l _ => by
        have := Nat.mod_lt ((M ⟨2 * q.val, by omega⟩ i l).val *
          (M ⟨2 * q.val + 1, by omega⟩ l j).val) (by omega : 0 < p)
        omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    have : s * (p - 1) ≤ s * p := Nat.mul_le_mul_left s (Nat.sub_le p 1)
    omega
  -- Layer 2: GE and LT comparisons against `rawSum q i j`
  have hL2 : ∀ (q : Fin (2 ^ (L - 1))) (i j : Fin s) (v : Fin (s * p + 1)) (side : Fin 2),
      let w : Fin (immWidth p s L) := ⟨immCmpWire s p q.val i.val j.val v.val side.val,
        immCmpWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt v.isLt side.isLt⟩
      B.evalLayer x 2 w =
        if side.val = 0 then decide (v.val ≤ rawSum q i j)
        else decide (rawSum q i j ≤ v.val) := by
    intro q i j v side
    dsimp only
    have hdiv2 : immCmpWire s p q.val i.val j.val v.val side.val / 2 =
        immEqWire s p q.val i.val j.val v.val := mul_add_div_right (by omega) side.isLt
    have hmod2 : immCmpWire s p q.val i.val j.val v.val side.val % 2 = side.val :=
      mul_add_mod_right side.isLt
    obtain ⟨e0, e1, e2, eq2⟩ := immEqWire_decode (q := q.val) i.isLt j.isLt v.isLt
    rw [LayeredBlock.evalLayer_succ B x (by dsimp [B, immStepBlock]; omega)]
    change (immStepNeg p s L 1 (immCmpWire s p q.val i.val j.val v.val side.val) ^^
      decide (immStepTh p s L 1 (immCmpWire s p q.val i.val j.val v.val side.val) ≤
        ∑ src : Fin (immWidth p s L),
          immStepWW p s L 1 (immCmpWire s p q.val i.val j.val v.val side.val) src.val *
            (B.evalLayer x 1 src).toNat)) = _
    simp only [immStepNeg, immStepTh, immStepWW, hnotdeg, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    rw [hdiv2, hmod2, e0, e1, e2, eq2]
    have hsum : (∑ src : Fin (immWidth p s L),
        (if q.val < 2 ^ (L - 1) ∧
            src.val / p / p / s / s / s = q.val ∧
            src.val / p / p / s / s % s = i.val ∧
            src.val / p / p / s % s = j.val ∧
            src.val / p / p % s < s ∧ src.val / p % p < p ∧ src.val % p < p ∧
            src.val = immProdWire s p q.val i.val j.val (src.val / p / p % s)
              (src.val / p % p) (src.val % p) then
          (src.val / p % p * (src.val % p)) % p else 0) *
          (B.evalLayer x 1 src).toNat) = rawSum q i j := by
      symm
      refine Finset.sum_bij_ne_zero
        (fun l _ _ =>
          ⟨immProdWire s p q.val i.val j.val l.val
            (M ⟨2 * q.val, by omega⟩ i l).val (M ⟨2 * q.val + 1, by omega⟩ l j).val,
            immProdWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt l.isLt
              (ZMod.val_lt _) (ZMod.val_lt _)⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun l₁ _ _ l₂ _ _ heq => by
          have hv := congrArg Fin.val heq; dsimp only at hv
          have d₁ := immProdWire_decode (q := q.val) i.isLt j.isLt l₁.isLt
            (ZMod.val_lt (M ⟨2 * q.val, by omega⟩ i l₁))
            (ZMod.val_lt (M ⟨2 * q.val + 1, by omega⟩ l₁ j))
          have d₂ := immProdWire_decode (q := q.val) i.isLt j.isLt l₂.isLt
            (ZMod.val_lt (M ⟨2 * q.val, by omega⟩ i l₂))
            (ZMod.val_lt (M ⟨2 * q.val + 1, by omega⟩ l₂ j))
          dsimp only at d₁ d₂
          exact Fin.ext (by rw [← d₁.2.2.1, hv, d₂.2.2.1]))
        (fun src _ hnz => by
          have hc : q.val < 2 ^ (L - 1) ∧
              src.val / p / p / s / s / s = q.val ∧
              src.val / p / p / s / s % s = i.val ∧
              src.val / p / p / s % s = j.val ∧
              src.val / p / p % s < s ∧ src.val / p % p < p ∧ src.val % p < p ∧
              src.val = immProdWire s p q.val i.val j.val (src.val / p / p % s)
                (src.val / p % p) (src.val % p) := by
            by_contra h
            exact hnz (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul])
          let l : Fin s := ⟨src.val / p / p % s, hc.2.2.2.2.1⟩
          let a : Fin p := ⟨src.val / p % p, hc.2.2.2.2.2.1⟩
          let b : Fin p := ⟨src.val % p, hc.2.2.2.2.2.2.1⟩
          have hsrc_eq : src = ⟨immProdWire s p q.val i.val j.val l.val a.val b.val,
              immProdWire_lt (lt_of_lt_of_le q.isLt (by omega))
                i.isLt j.isLt l.isLt a.isLt b.isLt⟩ :=
            Fin.ext hc.2.2.2.2.2.2.2
          have hbit : B.evalLayer x 1 src = true := by
            by_contra hf
            have hfl : B.evalLayer x 1 src = false := Bool.eq_false_iff.mpr hf
            exact hnz (by rw [hfl, Bool.toNat_false, mul_zero])
          rw [hsrc_eq, hL1 q i j l a b] at hbit
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
          have ha_eq : a.val = (M ⟨2 * q.val, by omega⟩ i l).val := hbit.1.symm
          have hb_eq : b.val = (M ⟨2 * q.val + 1, by omega⟩ l j).val := hbit.2.symm
          refine ⟨l, Finset.mem_univ l, ?_, ?_⟩
          · intro h0
            exact hnz (by
              rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              have hprod0 : (src.val / p % p * (src.val % p)) % p = 0 := by
                change (a.val * b.val) % p = 0
                rw [ha_eq, hb_eq]; exact h0
              rw [hprod0, zero_mul])
          · exact Fin.ext (by dsimp; rw [← ha_eq, ← hb_eq]; exact hc.2.2.2.2.2.2.2.symm))
        (fun l _ _ => by
          have dec := immProdWire_decode (q := q.val) i.isLt j.isLt l.isLt
            (ZMod.val_lt (M ⟨2 * q.val, by omega⟩ i l))
            (ZMod.val_lt (M ⟨2 * q.val + 1, by omega⟩ l j))
          dsimp only at dec ⊢
          rw [dec.1, dec.2.1, dec.2.2.1, dec.2.2.2.1, dec.2.2.2.2.1, dec.2.2.2.2.2]
          have hbit := hL1 q i j l
            ⟨(M ⟨2 * q.val, by omega⟩ i l).val, ZMod.val_lt _⟩
            ⟨(M ⟨2 * q.val + 1, by omega⟩ l j).val, ZMod.val_lt _⟩
          dsimp only at hbit
          simp only [q.isLt, l.isLt, ZMod.val_lt, and_self, ↓reduceIte, hbit,
            decide_true, Bool.and_self, Bool.toNat_true, mul_one])
    rw [hsum]
    rcases side with ⟨_ | _ | _, hs'⟩
    · simp
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, decide_true, Bool.true_xor]
      by_cases hle : rawSum q i j ≤ v.val <;>
        simp [hle, show v.val + 1 ≤ rawSum q i j ↔ ¬ rawSum q i j ≤ v.val by omega]
    · omega
  -- Layer 3: EQ bits `EQ[q, i, j, v] = decide (rawSum q i j = v)`
  have hL3 : ∀ (q : Fin (2 ^ (L - 1))) (i j : Fin s) (v : Fin (s * p + 1)),
      let w : Fin (immWidth p s L) := ⟨immEqWire s p q.val i.val j.val v.val,
        immEqWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt v.isLt⟩
      B.evalLayer x 3 w = decide (rawSum q i j = v.val) := by
    intro q i j v
    dsimp only
    obtain ⟨e0, e1, e2, eq2⟩ := immEqWire_decode (q := q.val) i.isLt j.isLt v.isLt
    rw [LayeredBlock.evalLayer_succ B x (by dsimp [B, immStepBlock]; omega)]
    change (immStepNeg p s L 2 (immEqWire s p q.val i.val j.val v.val) ^^
      decide (immStepTh p s L 2 (immEqWire s p q.val i.val j.val v.val) ≤
        ∑ src : Fin (immWidth p s L),
          immStepWW p s L 2 (immEqWire s p q.val i.val j.val v.val) src.val *
            (B.evalLayer x 2 src).toNat)) = _
    simp only [immStepNeg, immStepTh, immStepWW, hnotdeg, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, Bool.false_xor]
    rw [e0, e1, e2, eq2]
    simp only [q.isLt, ↓reduceIte]
    let w0 : Fin (immWidth p s L) := ⟨immCmpWire s p q.val i.val j.val v.val 0,
      immCmpWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt v.isLt (by omega)⟩
    let w1 : Fin (immWidth p s L) := ⟨immCmpWire s p q.val i.val j.val v.val 1,
      immCmpWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt v.isLt (by omega)⟩
    have hsum : (∑ src : Fin (immWidth p s L),
        ((if src.val = w0.val then 1 else 0) + (if src.val = w1.val then 1 else 0)) *
          (B.evalLayer x 2 src).toNat) =
        (B.evalLayer x 2 w0).toNat + (B.evalLayer x 2 w1).toNat := by
      simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]
      have hA : (∑ src : Fin (immWidth p s L),
          (if src.val = w0.val then 1 else 0) * (B.evalLayer x 2 src).toNat) =
          (B.evalLayer x 2 w0).toNat := by
        rw [Finset.sum_eq_single w0]; · simp
        · intro src _ hne; simp [show src.val ≠ w0.val from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ w0) h
      have hB : (∑ src : Fin (immWidth p s L),
          (if src.val = w1.val then 1 else 0) * (B.evalLayer x 2 src).toNat) =
          (B.evalLayer x 2 w1).toNat := by
        rw [Finset.sum_eq_single w1]; · simp
        · intro src _ hne; simp [show src.val ≠ w1.val from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ w1) h
      rw [hA, hB]
    rw [hsum, hL2 q i j v ⟨0, by omega⟩, hL2 q i j v ⟨1, by omega⟩]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
    by_cases h1 : v.val ≤ rawSum q i j <;> by_cases h2 : rawSum q i j ≤ v.val
    · have heq : rawSum q i j = v.val := by omega
      simp [heq]
    · have hne : rawSum q i j ≠ v.val := by omega
      simp [h1, h2, hne]
    · have hne : rawSum q i j ≠ v.val := by omega
      simp [h1, h2, hne]
    · omega
  -- Layer 4: output one-hot `ZMod p` bank
  intro q i j c hw
  obtain ⟨z0, z1, z2, zq⟩ := zmodMatWire_decode (q := q.val) i.isLt j.isLt c.isLt
  change B.evalLayer x (3 + 1) ⟨zmodMatWire s p q.val i.val j.val c.val, hw⟩ = _
  rw [LayeredBlock.evalLayer_succ B x (by dsimp [B, immStepBlock]; omega)]
  change (immStepNeg p s L 3 (zmodMatWire s p q.val i.val j.val c.val) ^^
    decide (immStepTh p s L 3 (zmodMatWire s p q.val i.val j.val c.val) ≤
      ∑ src : Fin (immWidth p s L),
        immStepWW p s L 3 (zmodMatWire s p q.val i.val j.val c.val) src.val *
          (B.evalLayer x 3 src).toNat)) = _
  simp only [immStepNeg, immStepTh, immStepWW, hnotdeg, show (3 : ℕ) ≠ 0 by omega,
    show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, Bool.false_xor]
  rw [z0, z1, z2, zq]
  by_cases hq : q.val < 2 ^ (L - 1)
  · simp only [hq, true_and, ↓reduceIte]
    have hlt2 : 2 * q.val + 1 < 2 ^ L := by omega
    have hmul_val : ((halveBank M q) i j).val = rawSum ⟨q.val, hq⟩ i j % p := by
      simp only [halveBank, hlt2, ↓reduceDIte, Matrix.mul_apply]
      have hcast : ((rawSum ⟨q.val, hq⟩ i j : ℕ) : ZMod p) =
          ∑ l : Fin s, M ⟨2 * q.val, by omega⟩ i l * M ⟨2 * q.val + 1, hlt2⟩ l j := by
        simp only [rawSum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast]
    rw [hmul_val]
    let v0 : Fin (s * p + 1) := ⟨rawSum ⟨q.val, hq⟩ i j, hrawSum_le ⟨q.val, hq⟩ i j⟩
    let w0 : Fin (immWidth p s L) := ⟨immEqWire s p q.val i.val j.val v0.val,
      immEqWire_lt (lt_of_lt_of_le hq (by omega)) i.isLt j.isLt v0.isLt⟩
    have hsum_eq : (∑ src : Fin (immWidth p s L),
        (if src.val / (s * p + 1) / s / s = q.val ∧
            src.val / (s * p + 1) / s % s = i.val ∧
            src.val / (s * p + 1) % s = j.val ∧
            src.val % (s * p + 1) % p = c.val ∧
            src.val = immEqWire s p q.val i.val j.val (src.val % (s * p + 1)) then 1 else 0) *
          (B.evalLayer x 3 src).toNat) = if v0.val % p = c.val then 1 else 0 := by
      rw [Finset.sum_eq_single w0]
      · have dec := immEqWire_decode (q := q.val) i.isLt j.isLt v0.isLt
        dsimp only [w0] at dec ⊢
        rw [dec.1, dec.2.1, dec.2.2.1, dec.2.2.2]
        have hbit := hL3 ⟨q.val, hq⟩ i j v0
        dsimp only at hbit
        rw [hbit]
        by_cases hmod : v0.val % p = c.val <;> simp [hmod, v0]
      · intro src _ hne
        by_cases hc' : src.val / (s * p + 1) / s / s = q.val ∧
            src.val / (s * p + 1) / s % s = i.val ∧
            src.val / (s * p + 1) % s = j.val ∧
            src.val % (s * p + 1) % p = c.val ∧
            src.val = immEqWire s p q.val i.val j.val (src.val % (s * p + 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), one_mul]
          let v' : Fin (s * p + 1) := ⟨src.val % (s * p + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
          have hsrc_eq : src = ⟨immEqWire s p q.val i.val j.val v'.val,
              immEqWire_lt (lt_of_lt_of_le hq (by omega)) i.isLt j.isLt v'.isLt⟩ :=
            Fin.ext hc'.2.2.2.2
          have hvne : v'.val ≠ v0.val := fun he =>
            hne (Fin.ext (by dsimp [w0]; rw [hc'.2.2.2.2, ← he]))
          rw [hsrc_eq, hL3 ⟨q.val, hq⟩ i j v']
          simp [show rawSum ⟨q.val, hq⟩ i j ≠ v'.val from hvne.symm]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), zero_mul]
      · intro h; exact absurd (Finset.mem_univ w0) h
    rw [hsum_eq]
    by_cases hmod : v0.val % p = c.val <;> simp [hmod, v0]
  · simp only [hq, q.isLt, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hnot2 : ¬ 2 * q.val + 1 < 2 ^ L := by omega
    have hval1 : ((halveBank M q) i j).val = if i = j then 1 else 0 := by
      simp only [halveBank, hnot2, ↓reduceDIte, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [ZMod.val_one'' (by omega : p ≠ 1)]
      · simp [hij]
    rw [hval1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hc1 : c.val = 1 <;> simp [hc1, Eq.comm]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, hne, ↓reduceIte]
      by_cases hc0 : c.val = 0 <;> simp [hc0, Eq.comm]

/-- **Binary-tree `ZMod p` Iterated Matrix Multiplication Correctness**:
after `4 * L` threshold layers, slot `0` of `(immZModBlock p s L).eval x` encodes
`(List.ofFn M).prod` in one-hot over `ZMod p`. -/
theorem immZModBlock_eval_prod {p s L : ℕ} (hp : 2 ≤ p) (hs : 0 < s)
    (M : Fin (2 ^ L) → Matrix (Fin s) (Fin s) (ZMod p))
    (x : Fin (immWidth p s L) → Bool) (hx : EncodesZModBank M x)
    (i j : Fin s) (c : Fin p) :
    (immZModBlock p s L).eval x
      ⟨zmodMatWire s p 0 i.val j.val c.val,
        zmodMatWire_lt_immWidth (by positivity) i.isLt j.isLt c.isLt⟩ =
      decide (((List.ofFn M).prod i j).val = c.val) := by
  unfold immZModBlock
  rw [LayeredBlock.eval_iter]
  by_cases hL : L = 0
  · subst hL
    simp only [Function.iterate_zero, id_eq]
    have hprod : (List.ofFn M).prod = M ⟨0, by simp⟩ := by
      have : List.ofFn M = [M ⟨0, by simp⟩] :=
        List.ext_getElem (by simp) fun k hk _ => by
          have hk0 : k = 0 := by simpa [List.length_ofFn] using hk
          subst hk0; simp
      rw [this, List.prod_singleton]
    rw [hprod]
    exact hx ⟨0, by simp⟩ i j c _
  · have hstep : ∀ t, EncodesZModBank (halveBank^[t] M) ((immStepBlock p s L).eval^[t] x) := by
      intro t
      induction t with
      | zero => exact hx
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact immStepBlock_encodes hp hs (Nat.pos_of_ne_zero hL) _ _ ih
    have hres := hstep L ⟨0, by positivity⟩ i j c
      (zmodMatWire_lt_immWidth (by positivity) i.isLt j.isLt c.isLt)
    rw [halveBank_iter_zero] at hres
    exact hres

end ZModIMM

/-! ### 3. Logspace Uniformity (`ComputableInSpace`) for `immStepWW`/`Th`/`Neg` -/

section ZModIMMUniform

open Turing.MultiTapeTM.ComputableInSpace

private theorem immStep_deg_bool (p s L : ℕ) :
    (decide (p < 2) || (decide (s = 0) || decide (L = 0))) = decide (p < 2 ∨ s = 0 ∨ L = 0) := by
  by_cases hd : p < 2 ∨ s = 0 ∨ L = 0
  · rcases hd with h | h | h <;> simp [h]
  · simp only [hd, decide_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

theorem budget_immStepWW {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p s L ℓ dst src : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hLB : L ≼ Bs)
    (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hdst : ComputableInSpace dst encIn encNat Bs)
    (hsrc : ComputableInSpace src encIn encNat Bs) :
    ComputableInSpace (fun x => immStepWW (p x) (s x) (L x) (ℓ x) (dst x) (src x))
      encIn encNat Bs := by
  have hhalf := budget_twoPow (budget_natPred hL) (by
    obtain ⟨c, hc⟩ := hLB; exact ⟨c, fun x => (Nat.sub_le _ 1).trans (hc x)⟩)
  have hdeg := budget_boolOr (budget_natLt hp (budget_const 2))
    (budget_boolOr (budget_natIsZero hs) (budget_natIsZero hL))
  have hb := budget_natMod hdst hp; have hr1 := budget_natDiv hdst hp
  have ha := budget_natMod hr1 hp; have hr2 := budget_natDiv hr1 hp
  have hl := budget_natMod hr2 hs; have hr3 := budget_natDiv hr2 hs
  have hj := budget_natMod hr3 hs; have hr4 := budget_natDiv hr3 hs
  have hi := budget_natMod hr4 hs; have hq := budget_natDiv hr4 hs
  have hmatA := budget_natAdd
    (budget_natAdd
      (budget_natMul (budget_natMul (budget_const 2) hq) (budget_natMul (budget_natMul hs hs) hp))
      (budget_natMul (budget_natAdd (budget_natMul hi hs) hl) hp)) ha
  have hmatB := budget_natAdd
    (budget_natAdd
      (budget_natMul (budget_natSucc (budget_natMul (budget_const 2) hq))
        (budget_natMul (budget_natMul hs hs) hp))
      (budget_natMul (budget_natAdd (budget_natMul hl hs) hj) hp)) hb
  have hbr0 := budget_ite (budget_natLt hq hhalf)
    (budget_natAdd
      (budget_ite (budget_natEq hsrc hmatA) (budget_const 1) (budget_const 0))
      (budget_ite (budget_natEq hsrc hmatB) (budget_const 1) (budget_const 0)))
    (budget_const 0)
  have hsp1 := budget_natSucc (budget_natMul hs hp)
  have h1r0 := budget_natDiv hdst (budget_const 2)
  have h1r1 := budget_natDiv h1r0 hsp1; have h1j := budget_natMod h1r1 hs
  have h1r2 := budget_natDiv h1r1 hs; have h1i := budget_natMod h1r2 hs
  have h1q := budget_natDiv h1r2 hs
  have h1b := budget_natMod hsrc hp; have h1s1 := budget_natDiv hsrc hp
  have h1a := budget_natMod h1s1 hp; have h1s2 := budget_natDiv h1s1 hp
  have h1l := budget_natMod h1s2 hs; have h1s3 := budget_natDiv h1s2 hs
  have h1j' := budget_natMod h1s3 hs; have h1s4 := budget_natDiv h1s3 hs
  have h1i' := budget_natMod h1s4 hs; have h1q' := budget_natDiv h1s4 hs
  have hprodW := budget_natAdd
    (budget_natMul
      (budget_natAdd
        (budget_natMul
          (budget_natAdd
            (budget_natMul
              (budget_natAdd
                (budget_natMul (budget_natAdd (budget_natMul h1q hs) h1i) hs) h1j) hs) h1l) hp)
        h1a) hp) h1b
  have h1cond := budget_boolAnd (budget_natLt h1q hhalf)
    (budget_boolAnd (budget_natEq h1q' h1q)
      (budget_boolAnd (budget_natEq h1i' h1i)
        (budget_boolAnd (budget_natEq h1j' h1j)
          (budget_boolAnd (budget_natLt h1l hs)
            (budget_boolAnd (budget_natLt h1a hp)
              (budget_boolAnd (budget_natLt h1b hp) (budget_natEq hsrc hprodW)))))))
  have hbr1 := budget_ite h1cond (budget_natMod (budget_natMul h1a h1b) hp) (budget_const 0)
  have h2v := budget_natMod hdst hsp1; have h2r1 := budget_natDiv hdst hsp1
  have h2j := budget_natMod h2r1 hs; have h2r2 := budget_natDiv h2r1 hs
  have h2i := budget_natMod h2r2 hs; have h2q := budget_natDiv h2r2 hs
  have h2base := budget_natAdd
    (budget_natMul (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul h2q hs) h2i) hs)
      h2j) hsp1) h2v
  have h2c0 := budget_natAdd (budget_natMul h2base (budget_const 2)) (budget_const 0)
  have h2c1 := budget_natAdd (budget_natMul h2base (budget_const 2)) (budget_const 1)
  have hbr2 := budget_ite (budget_natLt h2q hhalf)
    (budget_natAdd
      (budget_ite (budget_natEq hsrc h2c0) (budget_const 1) (budget_const 0))
      (budget_ite (budget_natEq hsrc h2c1) (budget_const 1) (budget_const 0)))
    (budget_const 0)
  have h3c := budget_natMod hdst hp; have h3r1 := budget_natDiv hdst hp
  have h3j := budget_natMod h3r1 hs; have h3r2 := budget_natDiv h3r1 hs
  have h3i := budget_natMod h3r2 hs; have h3q := budget_natDiv h3r2 hs
  have h3v := budget_natMod hsrc hsp1; have h3s1 := budget_natDiv hsrc hsp1
  have h3j' := budget_natMod h3s1 hs; have h3s2 := budget_natDiv h3s1 hs
  have h3i' := budget_natMod h3s2 hs; have h3q' := budget_natDiv h3s2 hs
  have h3eqW := budget_natAdd
    (budget_natMul (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul h3q hs) h3i) hs)
      h3j) hsp1) h3v
  have h3cond := budget_boolAnd (budget_natLt h3q hhalf)
    (budget_boolAnd (budget_natEq h3q' h3q)
      (budget_boolAnd (budget_natEq h3i' h3i)
        (budget_boolAnd (budget_natEq h3j' h3j)
          (budget_boolAnd (budget_natEq (budget_natMod h3v hp) h3c) (budget_natEq hsrc h3eqW)))))
  have hbr3 := budget_ite h3cond (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
  have hfull := budget_ite hdeg (budget_const 0)
    (budget_ite (budget_natIsZero hℓ) hbr0
      (budget_ite (budget_natEq hℓ (budget_const 1)) hbr1
        (budget_ite (budget_natEq hℓ (budget_const 2)) hbr2
          (budget_ite (budget_natEq hℓ (budget_const 3)) hbr3 (budget_const 0)))))
  refine hfull.of_enc_eq fun x => congrArg encNat ?_
  unfold immStepWW zmodMatWire immProdWire immCmpWire immEqWire
  dsimp only
  rw [immStep_deg_bool]
  by_cases hd : p x < 2 ∨ s x = 0 ∨ L x = 0
  · simp only [hd, decide_true, ↓reduceIte]
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ℓ x = 0
    · simp only [h0, decide_true, ↓reduceIte, decide_eq_true_eq]
    · by_cases h1 : ℓ x = 1
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      · by_cases h2 : ℓ x = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false,
            decide_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        · by_cases h3 : ℓ x = 3
          · simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, decide_false, decide_true, Bool.false_eq_true,
              ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          · simp only [h0, h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem budget_immStepTh {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p s L ℓ dst : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hLB : L ≼ Bs)
    (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hdst : ComputableInSpace dst encIn encNat Bs) :
    ComputableInSpace (fun x => immStepTh (p x) (s x) (L x) (ℓ x) (dst x)) encIn encNat Bs := by
  have h2L := budget_twoPow hL hLB
  have hhalf := budget_twoPow (budget_natPred hL) (by
    obtain ⟨c, hc⟩ := hLB; exact ⟨c, fun x => (Nat.sub_le _ 1).trans (hc x)⟩)
  have hdeg := budget_boolOr (budget_natLt hp (budget_const 2))
    (budget_boolOr (budget_natIsZero hs) (budget_natIsZero hL))
  have hsp1 := budget_natSucc (budget_natMul hs hp)
  have hside := budget_natMod hdst (budget_const 2)
  have hv := budget_natMod (budget_natDiv hdst (budget_const 2)) hsp1
  have hbr1 := budget_ite (budget_natIsZero hside) hv (budget_natSucc hv)
  have hc := budget_natMod hdst hp; have hr1 := budget_natDiv hdst hp
  have hj := budget_natMod hr1 hs; have hr2 := budget_natDiv hr1 hs
  have hi := budget_natMod hr2 hs; have hq := budget_natDiv hr2 hs
  have hbr3 := budget_ite (budget_natLt hq hhalf) (budget_const (encB := encNat) 1)
    (budget_ite (budget_natLt hq h2L)
      (budget_ite
        (budget_natEq hc (budget_ite (budget_natEq hi hj) (budget_const (encB := encNat) 1)
          (budget_const (encB := encNat) 0)))
        (budget_const (encB := encNat) 0) (budget_const (encB := encNat) 1))
      (budget_const (encB := encNat) 1))
  have hfull := budget_ite hdeg (budget_const 1)
    (budget_ite (budget_natIsZero hℓ) (budget_const 2)
      (budget_ite (budget_natEq hℓ (budget_const 1)) hbr1
        (budget_ite (budget_natEq hℓ (budget_const 2)) (budget_const 2)
          (budget_ite (budget_natEq hℓ (budget_const 3)) hbr3 (budget_const 1)))))
  refine hfull.of_enc_eq fun x => congrArg encNat ?_
  unfold immStepTh
  rw [immStep_deg_bool]
  by_cases hd : p x < 2 ∨ s x = 0 ∨ L x = 0
  · simp only [hd, decide_true, ↓reduceIte]
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ℓ x = 0
    · simp only [h0, decide_true, ↓reduceIte]
    · by_cases h1 : ℓ x = 1
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hside0 : dst x % 2 = 0 <;>
          simp only [hside0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · by_cases h2 : ℓ x = 2
        · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, decide_false,
            decide_true, Bool.false_eq_true, ↓reduceIte]
        · by_cases h3 : ℓ x = 3
          · simp only [h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
              show (3 : ℕ) ≠ 2 by omega, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hq1 : dst x / p x / s x / s x < 2 ^ (L x - 1)
            · simp only [hq1, decide_true, ↓reduceIte]
            · simp only [hq1, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hq2 : dst x / p x / s x / s x < 2 ^ L x
              · simp only [hq2, decide_true, ↓reduceIte]
                by_cases hij : dst x / p x / s x % s x = dst x / p x % s x
                · simp only [hij, decide_true, ↓reduceIte]
                  by_cases hc1 : dst x % p x = 1 <;>
                    simp only [hc1, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
                · simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte]
                  by_cases hc0 : dst x % p x = 0 <;>
                    simp only [hc0, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
              · simp only [hq2, decide_false, Bool.false_eq_true, ↓reduceIte]
          · simp only [h0, h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem budget_immStepNeg {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p s L ℓ dst : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) (hs : ComputableInSpace s encIn encNat Bs)
    (hL : ComputableInSpace L encIn encNat Bs) (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hdst : ComputableInSpace dst encIn encNat Bs) :
    ComputableInSpace (fun x => immStepNeg (p x) (s x) (L x) (ℓ x) (dst x)) encIn encBool Bs := by
  have hdeg := budget_boolOr (budget_natLt hp (budget_const 2))
    (budget_boolOr (budget_natIsZero hs) (budget_natIsZero hL))
  have hfull := budget_ite hdeg (budget_const (encB := encBool) false)
    (budget_ite (budget_natEq hℓ (budget_const 1))
      (budget_natEq (budget_natMod hdst (budget_const 2)) (budget_const 1))
      (budget_const (encB := encBool) false))
  refine hfull.of_enc_eq fun x => congrArg encBool ?_
  unfold immStepNeg
  rw [immStep_deg_bool]
  by_cases hd : p x < 2 ∨ s x = 0 ∨ L x = 0
  · simp only [hd, decide_true, ↓reduceIte]
  · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : ℓ x = 1 <;> simp [h1]

end ZModIMMUniform

end Papers.arxiv_2512_09374
