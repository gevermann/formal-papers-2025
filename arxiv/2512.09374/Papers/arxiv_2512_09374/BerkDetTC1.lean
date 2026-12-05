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

public import Papers.arxiv_2512_09374.TC1UniformBlocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace-Uniform `TC¹` Block for Univariate Polynomial Determinants modulo `p`

Implements Berkowitz's Toeplitz determinant algorithm over `(ZMod p)[X] / (X^(D+1))` as a
logspace-uniform `LayeredBlock` (`berkDetBlock`, `berkDetUniformBlock`) of depth
`8 * (Nat.log2 (s + 2) + 1) + 2` and width polynomial in `(p, s, D)`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Polynomial Matrix

/-! ### 1. Wire Layout and Algebraic Block-Toeplitz Embedding -/

section BerkLayout

/-- Logarithmic halving depth `L = Nat.log2 (s + 2) + 1` (satisfies `s + 2 < 2^L`). -/
@[expose] def berkLog (s : ℕ) : ℕ := Nat.log2 (s + 2) + 1

theorem berkLog_pos (s : ℕ) : 0 < berkLog s := Nat.succ_pos _

theorem lt_two_pow_berkLog (s : ℕ) : s + 2 < 2 ^ berkLog s := Nat.lt_log2_self

/-- Input wire index for one-hot polynomial matrix entry `((A i j).coeff d).val = c`. -/
@[expose] def polyMatWire (s D p i j d c : ℕ) : ℕ :=
  (((i * s + j) * (D + 1) + d) * p) + c

/-- Stage-1 matrix dimension `s * (D + 1)`. -/
@[expose] def berkN1 (s D : ℕ) : ℕ := s * (D + 1)

/-- Stage-1 single-IMM width. -/
@[expose] def berkW1 (p s D : ℕ) : ℕ := immWidth p (berkN1 s D) (berkLog s)

/-- Stage-3 matrix dimension `(s + 1) * (D + 1)`. -/
@[expose] def berkN2 (s D : ℕ) : ℕ := (s + 1) * (D + 1)

/-- Stage-3 single-IMM width. -/
@[expose] def berkW2 (p s D : ℕ) : ℕ := immWidth p (berkN2 s D) (berkLog s)

/-- Diagonal carry-through width `s * (D + 1) * p`. -/
@[expose] def berkWdiag (p s D : ℕ) : ℕ := s * (D + 1) * p

/-- Total width of `berkDetBlock p s D`. -/
@[expose] def berkDetWidth (p s D : ℕ) : ℕ :=
  s * s * berkW1 p s D + berkWdiag p s D + berkW2 p s D

/-- Output wire index for one-hot `(((-1)^s * A.det).coeff d).val = c`. -/
@[expose] def berkDetOutWire (p s D d c : ℕ) : ℕ :=
  zmodMatWire (berkN2 s D) p 0 (s * (D + 1) + d) 0 c

theorem berkLog_eq (s : ℕ) : berkLog s = Nat.log2 (s + 2) + 1 := rfl
theorem polyMatWire_eq (s D p i j d c : ℕ) :
    polyMatWire s D p i j d c = (((i * s + j) * (D + 1) + d) * p) + c := rfl
theorem berkN1_eq (s D : ℕ) : berkN1 s D = s * (D + 1) := rfl
theorem berkW1_eq (p s D : ℕ) : berkW1 p s D = immWidth p (berkN1 s D) (berkLog s) := rfl
theorem berkN2_eq (s D : ℕ) : berkN2 s D = (s + 1) * (D + 1) := rfl
theorem berkW2_eq (p s D : ℕ) : berkW2 p s D = immWidth p (berkN2 s D) (berkLog s) := rfl
theorem berkWdiag_eq (p s D : ℕ) : berkWdiag p s D = s * (D + 1) * p := rfl
theorem berkDetWidth_eq (p s D : ℕ) :
    berkDetWidth p s D = s * s * berkW1 p s D + berkWdiag p s D + berkW2 p s D := rfl
theorem berkDetOutWire_eq (p s D d c : ℕ) :
    berkDetOutWire p s D d c = zmodMatWire (berkN2 s D) p 0 (s * (D + 1) + d) 0 c := rfl

/-- Encoding predicate for a polynomial matrix `A : Matrix (Fin s) (Fin s) (ZMod p)[X]` up to
degree `D` on wire vector `x`. -/
@[expose] def EncodesPolyMat {p s D W : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X])
    (x : Fin W → Bool) : Prop :=
  ∀ (i j : Fin s) (d : Fin (D + 1)) (c : Fin p) (h : polyMatWire s D p i.val j.val d.val c.val < W),
    x ⟨polyMatWire s D p i.val j.val d.val c.val, h⟩ = decide (((A i j).coeff d.val).val = c.val)

theorem polyMatWire_lt_berkDetWidth {p s D i j d c : ℕ} (hi : i < s) (hj : j < s) (hd : d < D + 1)
    (hc : c < p) : polyMatWire s D p i j d c < berkDetWidth p s D := by
  have hs : 1 ≤ s := by omega
  have hp : 1 ≤ p := by omega
  have h1 : i * s + j < s * s := by nlinarith
  have h2 : (i * s + j) * (D + 1) + d < s * s * (D + 1) := by nlinarith
  have h3 : (((i * s + j) * (D + 1) + d) * p) + c < s * s * (D + 1) * p := by nlinarith
  have hW1 : (D + 1) * p ≤ berkW1 p s D := by
    unfold berkW1 berkN1
    rw [immWidth_eq]
    have hpow : 1 ≤ 2 ^ berkLog s := Nat.one_le_two_pow
    have hD1 : D + 1 ≤ s * (D + 1) + 1 := by nlinarith
    have hD3 : D + 1 ≤ (s * (D + 1) + 1) ^ 3 :=
      hD1.trans (Nat.le_self_pow (by omega) _)
    have hp2 : p ≤ (p + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul hD3 hp2
    have h2l : 1 ≤ 2 * 2 ^ berkLog s := by omega
    have hmul2 := Nat.mul_le_mul_right ((s * (D + 1) + 1) ^ 3 * (p + 1) ^ 2) h2l
    rw [one_mul, ← Nat.mul_assoc] at hmul2
    omega
  have h4 : s * s * (D + 1) * p ≤ s * s * berkW1 p s D := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hW1
  unfold berkDetWidth polyMatWire; omega

theorem berkDetOutWire_lt_W2 {p s D d c : ℕ} (hd : d < D + 1) (hc : c < p) :
    berkDetOutWire p s D d c < berkW2 p s D := by
  unfold berkDetOutWire berkW2
  have hu : s * (D + 1) + d < berkN2 s D := by unfold berkN2; nlinarith
  have hv : 0 < berkN2 s D := by unfold berkN2; positivity
  exact zmodMatWire_lt_immWidth (Nat.pow_pos (by omega)) hu hv hc

theorem berkDetOutWire_lt_width {p s D d c : ℕ} (hd : d < D + 1) (hc : c < p) :
    berkDetOutWire p s D d c < berkDetWidth p s D :=
  lt_of_lt_of_le (berkDetOutWire_lt_W2 hd hc) (by unfold berkDetWidth; omega)

/-- Negation equivalence for `ZMod p` natural representatives (`2 ≤ p`). -/
theorem zmod_neg_val_eq_iff {p : ℕ} (hp : 2 ≤ p) (z : ZMod p) (c : Fin p) :
    (-z).val = c.val ↔ z.val = (p - c.val) % p := by
  have : NeZero p := ⟨by omega⟩
  by_cases hc0 : c.val = 0
  · rw [hc0, Nat.sub_zero, Nat.mod_self]
    constructor
    · intro h
      have h0 : -z = 0 := by rw [← ZMod.natCast_zmod_val (-z), h]; simp
      have hz0 : z = 0 := neg_eq_zero.mp h0
      rw [hz0]; simp
    · intro h
      have hz0 : z = 0 := by rw [← ZMod.natCast_zmod_val z, h]; simp
      rw [hz0]; simp
  · have hmod : (p - c.val) % p = p - c.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    constructor
    · intro h
      have h1 : (-z : ZMod p) = (c.val : ZMod p) := by rw [← h, ZMod.natCast_zmod_val]
      have hz : z = ((p - c.val : ℕ) : ZMod p) := by
        rw [Nat.cast_sub c.isLt.le, ZMod.natCast_self, zero_sub, ← h1, neg_neg]
      rw [hz, ZMod.val_natCast, hmod]
    · intro h
      have hz : z = ((p - c.val : ℕ) : ZMod p) := by rw [← h, ZMod.natCast_zmod_val]
      have h1 : -z = (c.val : ZMod p) := by
        rw [hz, Nat.cast_sub c.isLt.le, ZMod.natCast_self, zero_sub, neg_neg]
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt]

/-- Stage-1 embedded `R_k` matrix in `Matrix (Fin (s * (D + 1))) (Fin (s * (D + 1))) (ZMod p)`. -/
@[expose] def berkMatR {p s D : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (k : Fin s) :
    Matrix (Fin (berkN1 s D)) (Fin (berkN1 s D)) (ZMod p) :=
  fun u v =>
    let row := u.val / (D + 1); let a := u.val % (D + 1)
    let col := v.val / (D + 1); let b := v.val % (D + 1)
    if h : row = 0 ∧ col < s - k.val - 1 ∧ b ≤ a then
      (A k ⟨k.val + 1 + col, by omega⟩).coeff (a - b)
    else 0

/-- Stage-1 embedded `M_k` matrix in `Matrix (Fin (s * (D + 1))) (Fin (s * (D + 1))) (ZMod p)`. -/
@[expose] def berkMatM {p s D : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (k : Fin s) :
    Matrix (Fin (berkN1 s D)) (Fin (berkN1 s D)) (ZMod p) :=
  fun u v =>
    let row := u.val / (D + 1); let a := u.val % (D + 1)
    let col := v.val / (D + 1); let b := v.val % (D + 1)
    if h : row < s - k.val - 1 ∧ col < s - k.val - 1 ∧ b ≤ a then
      (A ⟨k.val + 1 + row, by omega⟩ ⟨k.val + 1 + col, by omega⟩).coeff (a - b)
    else 0

/-- Stage-1 embedded `C_k` matrix in `Matrix (Fin (s * (D + 1))) (Fin (s * (D + 1))) (ZMod p)`. -/
@[expose] def berkMatC {p s D : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (k : Fin s) :
    Matrix (Fin (berkN1 s D)) (Fin (berkN1 s D)) (ZMod p) :=
  fun u v =>
    let row := u.val / (D + 1); let a := u.val % (D + 1)
    let col := v.val / (D + 1); let b := v.val % (D + 1)
    if h : row < s - k.val - 1 ∧ col = 0 ∧ b ≤ a then
      (A ⟨k.val + 1 + row, by omega⟩ k).coeff (a - b)
    else 0

/-- Stage-1 matrix bank for pair `(k, t)` (`R_k`, `t` copies of `M_k`, `C_k`, padded with `1`). -/
@[expose] def berkStage1Bank {p s D : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (k t : Fin s) :
    Fin (2 ^ berkLog s) → Matrix (Fin (berkN1 s D)) (Fin (berkN1 s D)) (ZMod p) :=
  fun q =>
    if q.val = 0 then berkMatR A k
    else if q.val ≤ t.val then berkMatM A k
    else if q.val = t.val + 1 then berkMatC A k
    else 1

private theorem listProd_berkStage1Bank {p s D : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X])
    (k t : Fin s) :
    (List.ofFn (berkStage1Bank (D := D) A k t)).prod =
      berkMatR A k * (berkMatM A k) ^ t.val * berkMatC A k := by
  have hlt : t.val + 2 < 2 ^ berkLog s := lt_of_le_of_lt (by omega) (lt_two_pow_berkLog s)
  have hlist : List.ofFn (berkStage1Bank (D := D) A k t) =
      berkMatR A k :: List.replicate t.val (berkMatM A k) ++
      [berkMatC A k] ++ List.replicate (2 ^ berkLog s - (t.val + 2)) 1 := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]
    simp only [List.cons_append, List.append_assoc]
    cases i with
    | zero => simp [berkStage1Bank]
    | succ i' =>
      rw [List.getElem_cons_succ, List.getElem_append]
      by_cases hi1 : i' < t.val
      · simp [hi1, berkStage1Bank, show i' + 1 ≤ t.val by omega]
      · have hrep : (List.replicate t.val (berkMatM (D := D) A k)).length = t.val := by simp
        simp only [hi1, hrep, ↓reduceDIte]
        by_cases hi2 : i' = t.val
        · subst hi2; simp [berkStage1Bank]
        · obtain ⟨j, hj⟩ : ∃ j, i' - t.val = j + 1 := ⟨i' - t.val - 1, by omega⟩
          have h1' : ¬ i' + 1 ≤ t.val := by omega
          have h2' : i' + 1 ≠ t.val + 1 := by omega
          simp only [List.nil_append, hj, List.getElem_cons_succ, List.getElem_replicate,
            berkStage1Bank, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1', h2', ↓reduceIte]
  rw [hlist, List.cons_append, List.cons_append, List.prod_cons, List.prod_append,
    List.prod_append, List.prod_replicate, List.prod_singleton, List.prod_replicate, one_pow,
    mul_one, ← mul_assoc]

private theorem mk_idx_lt_berkN1 {s D : ℕ} {k : Fin s} (i : Fin (s - k.val - 1)) (a : Fin (D + 1)) :
    i.val * (D + 1) + a.val < berkN1 s D := by
  unfold berkN1
  have hi : i.val < s := by omega
  nlinarith [a.isLt]

private theorem berkMatM_pow_apply {p s D : ℕ}
    (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (k : Fin s) :
    let mk := s - k.val - 1
    let Ak : Matrix (Fin (mk + 1)) (Fin (mk + 1)) (ZMod p)[X] :=
      fun i j => A ⟨k.val + i.val, by omega⟩ ⟨k.val + j.val, by omega⟩
    ∀ (t : ℕ) (i j : Fin mk) (a b : Fin (D + 1)),
      ((berkMatM (D := D) A k) ^ t)
        ⟨i.val * (D + 1) + a.val, mk_idx_lt_berkN1 i a⟩
        ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩ =
      blockPolyToeplitz D ((tailSubmatrix Ak) ^ t) (i, a) (j, b) := by
  intro mk Ak t
  have hD : 0 < D + 1 := Nat.succ_pos D
  induction t with
  | zero =>
    intro i j a b
    rw [pow_zero, pow_zero, blockPolyToeplitz_one, Matrix.one_apply, Matrix.one_apply]
    refine ite_eq_ite_of_iff ?_ (fun _ => rfl) (fun _ => rfl)
    simp only [Fin.ext_iff, Prod.mk.injEq]
    constructor
    · intro h
      have hdiv := congrArg (· / (D + 1)) h
      have hmod := congrArg (· % (D + 1)) h
      rw [mul_add_div_right hD a.isLt, mul_add_div_right hD b.isLt] at hdiv
      rw [mul_add_mod_right a.isLt, mul_add_mod_right b.isLt] at hmod
      exact ⟨hdiv, hmod⟩
    · rintro ⟨hi, ha⟩; rw [hi, ha]
  | succ t ih =>
    intro i j a b
    rw [pow_succ, pow_succ, blockPolyToeplitz_mul, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type]
    have hsum : (∑ x : Fin (berkN1 s D),
        ((berkMatM (D := D) A k) ^ t)
          ⟨i.val * (D + 1) + a.val, mk_idx_lt_berkN1 i a⟩ x *
          berkMatM (D := D) A k x
            ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩) =
        ∑ r : Fin mk, ∑ c : Fin (D + 1),
          ((berkMatM (D := D) A k) ^ t)
            ⟨i.val * (D + 1) + a.val, mk_idx_lt_berkN1 i a⟩
            ⟨r.val * (D + 1) + c.val, mk_idx_lt_berkN1 r c⟩ *
          berkMatM (D := D) A k
            ⟨r.val * (D + 1) + c.val, mk_idx_lt_berkN1 r c⟩
            ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩ := by
      have hprod : (∑ r : Fin mk, ∑ c : Fin (D + 1),
          ((berkMatM (D := D) A k) ^ t)
            ⟨i.val * (D + 1) + a.val, mk_idx_lt_berkN1 i a⟩
            ⟨r.val * (D + 1) + c.val, mk_idx_lt_berkN1 r c⟩ *
          berkMatM (D := D) A k
            ⟨r.val * (D + 1) + c.val, mk_idx_lt_berkN1 r c⟩
            ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩) =
          ∑ rc : Fin mk × Fin (D + 1),
            ((berkMatM (D := D) A k) ^ t)
              ⟨i.val * (D + 1) + a.val, mk_idx_lt_berkN1 i a⟩
              ⟨rc.1.val * (D + 1) + rc.2.val, mk_idx_lt_berkN1 rc.1 rc.2⟩ *
            berkMatM (D := D) A k
              ⟨rc.1.val * (D + 1) + rc.2.val, mk_idx_lt_berkN1 rc.1 rc.2⟩
              ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩ :=
        (Fintype.sum_prod_type (fun rc : Fin mk × Fin (D + 1) =>
          ((berkMatM (D := D) A k) ^ t)
            ⟨i.val * (D + 1) + a.val, mk_idx_lt_berkN1 i a⟩
            ⟨rc.1.val * (D + 1) + rc.2.val, mk_idx_lt_berkN1 rc.1 rc.2⟩ *
          berkMatM (D := D) A k
            ⟨rc.1.val * (D + 1) + rc.2.val, mk_idx_lt_berkN1 rc.1 rc.2⟩
            ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩)).symm
      rw [hprod]
      symm
      refine Finset.sum_bij_ne_zero
        (fun rc _ _ => ⟨rc.1.val * (D + 1) + rc.2.val, mk_idx_lt_berkN1 rc.1 rc.2⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun rc₁ _ _ rc₂ _ _ heq => by
          have hv := congrArg Fin.val heq; dsimp only at hv
          have h1 := congrArg (· / (D + 1)) hv
          have h2 := congrArg (· % (D + 1)) hv
          rw [mul_add_div_right hD rc₁.2.isLt, mul_add_div_right hD rc₂.2.isLt] at h1
          rw [mul_add_mod_right rc₁.2.isLt, mul_add_mod_right rc₂.2.isLt] at h2
          exact Prod.ext (Fin.ext h1) (Fin.ext h2))
        (fun x _ hnz => by
          have hr : x.val / (D + 1) < mk := by
            by_contra hge
            apply hnz
            have h0 : berkMatM (D := D) A k x
                ⟨j.val * (D + 1) + b.val, mk_idx_lt_berkN1 j b⟩ = 0 := by
              unfold berkMatM; exact dite_eq_right fun hc => hge hc.1
            rw [h0, mul_zero]
          refine ⟨(⟨x.val / (D + 1), hr⟩, ⟨x.val % (D + 1), Nat.mod_lt _ hD⟩),
            Finset.mem_univ _, ?_, ?_⟩
          · have hx : (⟨x.val / (D + 1) * (D + 1) + x.val % (D + 1),
                mk_idx_lt_berkN1 ⟨x.val / (D + 1), hr⟩ ⟨x.val % (D + 1), Nat.mod_lt _ hD⟩⟩ :
                  Fin (berkN1 s D)) = x :=
              Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
            simpa only [hx] using hnz
          · exact Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod]))
        (fun _ _ _ => rfl)
    rw [hsum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [ih i r a c]
    congr 1
    unfold berkMatM
    rw [blockPolyToeplitz_apply, polyToeplitz_apply, tailSubmatrix_apply]
    dsimp only [Ak]
    simp only [mul_add_div_right hD c.isLt, mul_add_mod_right c.isLt,
      mul_add_div_right hD b.isLt, mul_add_mod_right b.isLt]
    by_cases hbc : b.val ≤ c.val
    · have hcnd : r.val < s - k.val - 1 ∧ j.val < s - k.val - 1 ∧ b.val ≤ c.val :=
        ⟨r.isLt, j.isLt, hbc⟩
      rw [dite_eq_left hcnd, ite_eq_left hbc]
      congr 1
      exact congrArg (fun Q : (ZMod p)[X] => Q.coeff)
        (congrArg₂ A (Fin.ext (by dsimp [Fin.succ]; ring))
          (Fin.ext (by dsimp [Fin.succ]; ring)))
    · have hnot : ¬ (r.val < s - k.val - 1 ∧ j.val < s - k.val - 1 ∧ b.val ≤ c.val) :=
        fun hc => hbc hc.2.2
      rw [dite_eq_right hnot, ite_eq_right hbc]

/-- Key algebraic identity: entry `(d, 0)` of `R_k * M_k^t * C_k` equals
`-berkScalar Ak (t + 2).coeff d`. -/
theorem berkStage1_entry_eq_neg_scalar {p s D : ℕ} (A : Matrix (Fin s) (Fin s) (ZMod p)[X])
    (k : Fin s) (t : ℕ) (d : Fin (D + 1)) :
    let mk := s - k.val - 1
    let Ak : Matrix (Fin (mk + 1)) (Fin (mk + 1)) (ZMod p)[X] :=
      fun i j => A ⟨k.val + i.val, by omega⟩ ⟨k.val + j.val, by omega⟩
    (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t * berkMatC (D := D) A k)
      ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩
      ⟨0, by unfold berkN1; nlinarith [k.isLt]⟩ =
      -(berkScalar Ak (t + 2)).coeff d.val := by
  intro mk Ak
  have hD : 0 < D + 1 := Nat.succ_pos D
  rw [berkScalar_succ_succ, Polynomial.coeff_neg, neg_neg]
  have h0d : (⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩ : Fin (berkN1 s D)) =
      ⟨0 * (D + 1) + d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩ := Fin.ext (by simp)
  have h00 : (⟨0, by unfold berkN1; nlinarith [k.isLt]⟩ : Fin (berkN1 s D)) =
      ⟨0 * (D + 1) + 0, by unfold berkN1; nlinarith [k.isLt]⟩ := Fin.ext (by simp)
  rw [Matrix.mul_apply]
  have houter : (∑ y : Fin (berkN1 s D),
      (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t)
        ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩ y *
      berkMatC (D := D) A k y ⟨0, by unfold berkN1; nlinarith [k.isLt]⟩) =
      ∑ r : Fin mk, ∑ a : Fin (D + 1),
        (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t)
          ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩
          ⟨r.val * (D + 1) + a.val, mk_idx_lt_berkN1 r a⟩ *
        (headCol Ak r 0).coeff a.val := by
    have hprod : (∑ r : Fin mk, ∑ a : Fin (D + 1),
        (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t)
          ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩
          ⟨r.val * (D + 1) + a.val, mk_idx_lt_berkN1 r a⟩ *
        (headCol Ak r 0).coeff a.val) =
        ∑ ra : Fin mk × Fin (D + 1),
          (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t)
            ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩
            ⟨ra.1.val * (D + 1) + ra.2.val, mk_idx_lt_berkN1 ra.1 ra.2⟩ *
          (headCol Ak ra.1 0).coeff ra.2.val :=
      (Fintype.sum_prod_type (fun ra : Fin mk × Fin (D + 1) =>
        (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t)
          ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩
          ⟨ra.1.val * (D + 1) + ra.2.val, mk_idx_lt_berkN1 ra.1 ra.2⟩ *
        (headCol Ak ra.1 0).coeff ra.2.val)).symm
    rw [hprod]
    symm
    refine Finset.sum_bij_ne_zero
      (fun ra _ _ => ⟨ra.1.val * (D + 1) + ra.2.val, mk_idx_lt_berkN1 ra.1 ra.2⟩)
      (fun _ _ _ => Finset.mem_univ _)
      (fun ra₁ _ _ ra₂ _ _ heq => by
        have hv := congrArg Fin.val heq; dsimp only at hv
        have h1 := congrArg (· / (D + 1)) hv
        have h2 := congrArg (· % (D + 1)) hv
        rw [mul_add_div_right hD ra₁.2.isLt, mul_add_div_right hD ra₂.2.isLt] at h1
        rw [mul_add_mod_right ra₁.2.isLt, mul_add_mod_right ra₂.2.isLt] at h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun y _ hnz => by
        have hr : y.val / (D + 1) < mk := by
          by_contra hge
          apply hnz
          have h0 : berkMatC (D := D) A k y ⟨0, by unfold berkN1; nlinarith [k.isLt]⟩ = 0 := by
            unfold berkMatC; exact dite_eq_right fun hc => hge hc.1
          rw [h0, mul_zero]
        have hy : (⟨y.val / (D + 1) * (D + 1) + y.val % (D + 1),
            mk_idx_lt_berkN1 ⟨y.val / (D + 1), hr⟩ ⟨y.val % (D + 1), Nat.mod_lt _ hD⟩⟩ :
              Fin (berkN1 s D)) = y :=
          Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
        have hCeq : berkMatC (D := D) A k y ⟨0, by unfold berkN1; nlinarith [k.isLt]⟩ =
            (headCol Ak ⟨y.val / (D + 1), hr⟩ 0).coeff (y.val % (D + 1)) := by
          unfold berkMatC
          rw [headCol_apply]
          dsimp only [Ak]
          have hcnd : y.val / (D + 1) < s - k.val - 1 ∧ 0 / (D + 1) = 0 ∧
              0 % (D + 1) ≤ y.val % (D + 1) := ⟨hr, Nat.zero_div _, Nat.zero_le _⟩
          rw [dite_eq_left hcnd]
          simp only [Nat.zero_mod, Nat.sub_zero]
          congr 1
          exact congrArg (fun Q : (ZMod p)[X] => Q.coeff)
            (congrArg₂ A (Fin.ext (by dsimp [Fin.succ]; ring)) (Fin.ext rfl))
        refine ⟨(⟨y.val / (D + 1), hr⟩, ⟨y.val % (D + 1), Nat.mod_lt _ hD⟩),
          Finset.mem_univ _, ?_, hy⟩
        rw [hy, ← hCeq]; exact hnz)
      (fun ra _ _ => by
        congr 1
        unfold berkMatC
        rw [headCol_apply]
        dsimp only [Ak]
        simp only [mul_add_div_right hD ra.2.isLt, mul_add_mod_right ra.2.isLt]
        have hcnd : ra.1.val < s - k.val - 1 ∧ 0 / (D + 1) = 0 ∧ 0 % (D + 1) ≤ ra.2.val :=
          ⟨ra.1.isLt, Nat.zero_div _, Nat.zero_le _⟩
        rw [dite_eq_left hcnd]
        simp only [Nat.zero_mod, Nat.sub_zero]
        congr 1
        exact congrArg (fun Q : (ZMod p)[X] => Q.coeff)
          (congrArg₂ A (Fin.ext (by dsimp [Fin.succ]; ring)) (Fin.ext rfl)))
  rw [houter]
  have hinner : ∀ (r : Fin mk) (a : Fin (D + 1)),
      (berkMatR (D := D) A k * (berkMatM (D := D) A k) ^ t)
        ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩
        ⟨r.val * (D + 1) + a.val, mk_idx_lt_berkN1 r a⟩ =
      ∑ j : Fin mk, ∑ b : Fin (D + 1),
        polyToeplitz D (headRow Ak 0 j) d b *
          blockPolyToeplitz D ((tailSubmatrix Ak) ^ t) (j, b) (r, a) := by
    intro r a
    rw [Matrix.mul_apply]
    have hprod : (∑ j : Fin mk, ∑ b : Fin (D + 1),
        polyToeplitz D (headRow Ak 0 j) d b *
          blockPolyToeplitz D ((tailSubmatrix Ak) ^ t) (j, b) (r, a)) =
        ∑ jb : Fin mk × Fin (D + 1),
          polyToeplitz D (headRow Ak 0 jb.1) d jb.2 *
            blockPolyToeplitz D ((tailSubmatrix Ak) ^ t) (jb.1, jb.2) (r, a) :=
      (Fintype.sum_prod_type (fun jb : Fin mk × Fin (D + 1) =>
        polyToeplitz D (headRow Ak 0 jb.1) d jb.2 *
          blockPolyToeplitz D ((tailSubmatrix Ak) ^ t) (jb.1, jb.2) (r, a))).symm
    rw [hprod]
    symm
    refine Finset.sum_bij_ne_zero
      (fun jb _ _ => ⟨jb.1.val * (D + 1) + jb.2.val, mk_idx_lt_berkN1 jb.1 jb.2⟩)
      (fun _ _ _ => Finset.mem_univ _)
      (fun jb₁ _ _ jb₂ _ _ heq => by
        have hv := congrArg Fin.val heq; dsimp only at hv
        have h1 := congrArg (· / (D + 1)) hv
        have h2 := congrArg (· % (D + 1)) hv
        rw [mul_add_div_right hD jb₁.2.isLt, mul_add_div_right hD jb₂.2.isLt] at h1
        rw [mul_add_mod_right jb₁.2.isLt, mul_add_mod_right jb₂.2.isLt] at h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2))
      (fun x _ hnz => by
        have hj : x.val / (D + 1) < mk := by
          by_contra hge
          apply hnz
          have h0 : berkMatR (D := D) A k
              ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩ x = 0 := by
            unfold berkMatR; exact dite_eq_right fun hc => hge hc.2.1
          rw [h0, zero_mul]
        have hx : (⟨x.val / (D + 1) * (D + 1) + x.val % (D + 1),
            mk_idx_lt_berkN1 ⟨x.val / (D + 1), hj⟩ ⟨x.val % (D + 1), Nat.mod_lt _ hD⟩⟩ :
              Fin (berkN1 s D)) = x :=
          Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod])
        refine ⟨(⟨x.val / (D + 1), hj⟩, ⟨x.val % (D + 1), Nat.mod_lt _ hD⟩),
          Finset.mem_univ _, ?_, hx⟩
        rw [← berkMatM_pow_apply A k t ⟨x.val / (D + 1), hj⟩ r ⟨x.val % (D + 1), _⟩ a, hx]
        have hReq : polyToeplitz D (headRow Ak 0 ⟨x.val / (D + 1), hj⟩) d
            ⟨x.val % (D + 1), Nat.mod_lt _ hD⟩ =
            berkMatR (D := D) A k ⟨d.val, by unfold berkN1; nlinarith [k.isLt, d.isLt]⟩ x := by
          unfold berkMatR
          rw [polyToeplitz_apply, headRow_apply]
          dsimp only [Ak]
          simp only [Nat.div_eq_of_lt d.isLt, Nat.mod_eq_of_lt d.isLt]
          by_cases hle : x.val % (D + 1) ≤ d.val
          · have hcnd : True ∧ x.val / (D + 1) < s - k.val - 1 ∧ x.val % (D + 1) ≤ d.val :=
              ⟨trivial, hj, hle⟩
            rw [ite_eq_left hle, dite_eq_left hcnd]
            congr 1
            exact congrArg (fun Q : (ZMod p)[X] => Q.coeff)
              (congrArg₂ A (Fin.ext rfl) (Fin.ext (by dsimp [Fin.succ]; ring)))
          · have hnot : ¬ (True ∧ x.val / (D + 1) < s - k.val - 1 ∧
                x.val % (D + 1) ≤ d.val) := fun hc => hle hc.2.2
            rw [ite_eq_right hle, dite_eq_right hnot]
        rw [hReq]; exact hnz)
      (fun jb _ _ => by
        rw [berkMatM_pow_apply A k t jb.1 r jb.2 a]
        congr 1
        unfold berkMatR
        rw [polyToeplitz_apply, headRow_apply]
        dsimp only [Ak]
        simp only [Nat.div_eq_of_lt d.isLt, Nat.mod_eq_of_lt d.isLt,
          mul_add_div_right hD jb.2.isLt, mul_add_mod_right jb.2.isLt]
        by_cases hle : jb.2.val ≤ d.val
        · have hcnd : True ∧ jb.1.val < s - k.val - 1 ∧ jb.2.val ≤ d.val :=
            ⟨trivial, jb.1.isLt, hle⟩
          rw [ite_eq_left hle, dite_eq_left hcnd]
          congr 1
          exact congrArg (fun Q : (ZMod p)[X] => Q.coeff)
            (congrArg₂ A (Fin.ext rfl) (Fin.ext (by dsimp [Fin.succ]; ring)))
        · have hnot : ¬ (True ∧ jb.1.val < s - k.val - 1 ∧ jb.2.val ≤ d.val) :=
            fun hc => hle hc.2.2
          rw [ite_eq_right hle, dite_eq_right hnot])
  simp_rw [hinner]
  have hRHS : ((headRow Ak * (tailSubmatrix Ak) ^ t * headCol Ak) 0 0).coeff d.val =
      ∑ r : Fin mk, ∑ a : Fin (D + 1),
        (∑ j : Fin mk, ∑ b : Fin (D + 1),
          polyToeplitz D (headRow Ak 0 j) d b *
            blockPolyToeplitz D ((tailSubmatrix Ak) ^ t) (j, b) (r, a)) *
        (headCol Ak r 0).coeff a.val := by
    rw [← polyToeplitz_apply_zero D _ d]
    have hmul : polyToeplitz D ((headRow Ak * (tailSubmatrix Ak) ^ t * headCol Ak) 0 0) d 0 =
        ∑ r : Fin mk, (polyToeplitz D ((headRow Ak * (tailSubmatrix Ak) ^ t) 0 r) *
          polyToeplitz D (headCol Ak r 0)) d 0 := by
      rw [Matrix.mul_apply]
      change (polyToeplitzHom D (∑ r : Fin mk, (headRow Ak * (tailSubmatrix Ak) ^ t) 0 r *
        headCol Ak r 0)) d 0 = _
      rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => by rw [map_mul]; rfl
    rw [hmul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [polyToeplitz_apply_zero]
    congr 1
    rw [Matrix.mul_apply]
    change (polyToeplitzHom D (∑ j : Fin mk, headRow Ak 0 j * ((tailSubmatrix Ak) ^ t) j r)) d a = _
    rw [map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; exact Matrix.mul_apply ..
  exact hRHS.symm

end BerkLayout

/-! ### 2. Four-Stage `berkDetBlock` and Semantics -/

section BerkCircuit

/-- Stage-0 source wire map for `berkDetBlock`. -/
@[expose] def berkStage0Src (p s D dst : ℕ) : Option ℕ :=
  let W1 := berkW1 p s D
  let N1 := berkN1 s D
  if p < 2 ∨ s = 0 then none
  else if dst < s * s * W1 then
    let idx := dst / W1; let r := dst % W1
    let k := idx / s; let t := idx % s; let mk := s - k - 1
    let c := r % p; let r1 := r / p; let v := r1 % N1; let r2 := r1 / N1
    let u := r2 % N1; let q := r2 / N1
    let row := u / (D + 1); let a := u % (D + 1)
    let col := v / (D + 1); let b := v % (D + 1)
    if q = 0 then
      if row = 0 ∧ col < mk ∧ b ≤ a then some (polyMatWire s D p k (k + 1 + col) (a - b) c)
      else none
    else if q ≤ t then
      if row < mk ∧ col < mk ∧ b ≤ a then
        some (polyMatWire s D p (k + 1 + row) (k + 1 + col) (a - b) c)
      else none
    else if q = t + 1 then
      if row < mk ∧ col = 0 ∧ b ≤ a then some (polyMatWire s D p (k + 1 + row) k (a - b) c)
      else none
    else none
  else if dst < s * s * W1 + berkWdiag p s D then
    let rel := dst - s * s * W1
    let c := rel % p; let r1 := rel / p; let d := r1 % (D + 1); let k := r1 / (D + 1)
    some (polyMatWire s D p k k d c)
  else none

/-- Stage-0 constant map for `berkDetBlock`. -/
@[expose] def berkStage0Const (p s D dst : ℕ) : Bool :=
  let W1 := berkW1 p s D
  let N1 := berkN1 s D
  if p < 2 ∨ s = 0 then false
  else if dst < s * s * W1 then
    let idx := dst / W1; let r := dst % W1
    let t := idx % s
    let c := r % p; let r1 := r / p; let v := r1 % N1; let r2 := r1 / N1
    let u := r2 % N1; let q := r2 / N1
    if q = 0 ∨ q ≤ t ∨ q = t + 1 then decide (c = 0)
    else decide (c = if u = v then 1 else 0)
  else false

/-- Stage-2 source wire map for `berkDetBlock`. -/
@[expose] def berkStage2Src (p s D dst : ℕ) : Option ℕ :=
  let W1 := berkW1 p s D
  let N1 := berkN1 s D
  let W2 := berkW2 p s D
  let N2 := berkN2 s D
  if p < 2 ∨ s = 0 then none
  else if dst < W2 then
    let c := dst % p; let r1 := dst / p; let v := r1 % N2; let r2 := r1 / N2
    let u := r2 % N2; let q := r2 / N2
    let i := u / (D + 1); let a := u % (D + 1)
    let j := v / (D + 1); let b := v % (D + 1)
    let mk := s - q - 1
    let cNeg := (p - c) % p
    if q < s then
      if j ≤ i ∧ i ≤ mk + 1 ∧ j ≤ mk ∧ b ≤ a then
        if i = j then none
        else if i - j = 1 then some (s * s * W1 + (q * (D + 1) + (a - b)) * p + cNeg)
        else some ((q * s + (i - j - 2)) * W1 + zmodMatWire N1 p 0 (a - b) 0 cNeg)
      else none
    else none
  else none

/-- Stage-2 constant map for `berkDetBlock`. -/
@[expose] def berkStage2Const (p s D dst : ℕ) : Bool :=
  let W2 := berkW2 p s D
  let N2 := berkN2 s D
  if p < 2 ∨ s = 0 then false
  else if dst < W2 then
    let c := dst % p; let r1 := dst / p; let v := r1 % N2; let r2 := r1 / N2
    let u := r2 % N2; let q := r2 / N2
    let i := u / (D + 1); let a := u % (D + 1)
    let j := v / (D + 1); let b := v % (D + 1)
    let mk := s - q - 1
    if q < s then
      if j ≤ i ∧ i ≤ mk + 1 ∧ j ≤ mk ∧ b ≤ a then
        if i = j then decide (c = if a = b then 1 else 0)
        else false
      else decide (c = 0)
    else decide (c = if u = v then 1 else 0)
  else false

/-- Stage 0 block (routing & bank initialization). -/
@[expose] def berkStage0Block (p s D : ℕ) : LayeredBlock (berkDetWidth p s D) :=
  LayeredBlock.routeLayer (berkDetWidth p s D) (berkStage0Src p s D) (berkStage0Const p s D)

/-- Stage 1 block (`s * s` parallel `immZModBlock`s, padded to preserve diagonal entries). -/
@[expose] def berkStage1Block (p s D : ℕ) : LayeredBlock (berkDetWidth p s D) :=
  (LayeredBlock.parRep (K := s * s) (W := berkW1 p s D) (D := berkLog s * 4)
    (fun _ => immZModBlock p (berkN1 s D) (berkLog s)) (fun _ => rfl)
    (immStepFanIn p (berkN1 s D)) (fun _ => le_rfl)).padRight
    (by unfold berkDetWidth; omega)

/-- Stage 2 block (Berkowitz Toeplitz bank assembly with one-hot `ZMod p` negation). -/
@[expose] def berkStage2Block (p s D : ℕ) : LayeredBlock (berkDetWidth p s D) :=
  LayeredBlock.routeLayer (berkDetWidth p s D) (berkStage2Src p s D) (berkStage2Const p s D)

/-- Stage 3 block (single `immZModBlock` multiplying the `s` Berkowitz Toeplitz factors). -/
@[expose] def berkStage3Block (p s D : ℕ) : LayeredBlock (berkDetWidth p s D) :=
  (immZModBlock p (berkN2 s D) (berkLog s)).padRight (by unfold berkDetWidth berkW2; omega)

/-- Complete 4-stage Berkowitz polynomial determinant `LayeredBlock` of depth `8 * berkLog s + 2`.
-/
@[expose] def berkDetBlock (p s D : ℕ) : LayeredBlock (berkDetWidth p s D) :=
  (((berkStage0Block p s D).seq (berkStage1Block p s D)).seq
    (berkStage2Block p s D)).seq (berkStage3Block p s D)

theorem berkStage0Block_eq (p s D : ℕ) :
    berkStage0Block p s D =
      LayeredBlock.routeLayer (berkDetWidth p s D) (berkStage0Src p s D)
        (berkStage0Const p s D) := rfl

theorem berkStage1Block_eq (p s D : ℕ) :
    berkStage1Block p s D =
      (LayeredBlock.parRep (K := s * s) (W := berkW1 p s D) (D := berkLog s * 4)
        (fun _ => immZModBlock p (berkN1 s D) (berkLog s)) (fun _ => rfl)
        (immStepFanIn p (berkN1 s D)) (fun _ => le_rfl)).padRight
        (by unfold berkDetWidth; omega) := rfl

theorem berkStage2Block_eq (p s D : ℕ) :
    berkStage2Block p s D =
      LayeredBlock.routeLayer (berkDetWidth p s D) (berkStage2Src p s D)
        (berkStage2Const p s D) := rfl

theorem berkStage3Block_eq (p s D : ℕ) :
    berkStage3Block p s D =
      (immZModBlock p (berkN2 s D) (berkLog s)).padRight
        (by unfold berkDetWidth berkW2; omega) := rfl

theorem berkDetBlock_eq (p s D : ℕ) :
    berkDetBlock p s D =
      (((berkStage0Block p s D).seq (berkStage1Block p s D)).seq
        (berkStage2Block p s D)).seq (berkStage3Block p s D) := rfl

theorem berkDetBlock_depth (p s D : ℕ) :
    (berkDetBlock p s D).depth = 8 * berkLog s + 2 := by
  have h1 : (berkStage1Block p s D).depth = berkLog s * 4 :=
    (LayeredBlock.padRight_depth _ _).trans (LayeredBlock.parRep_depth _ _ _ _)
  simp only [berkDetBlock, berkStage0Block, berkStage2Block, berkStage3Block,
    LayeredBlock.seq_depth, LayeredBlock.routeLayer_depth, LayeredBlock.padRight_depth,
    immZModBlock_depth, h1]
  omega

/-- **Exact Semantic Correctness of `berkDetBlock`**: given one-hot encoding of `A` up to degree
`D`, output wire `berkDetOutWire p s D d c` evaluates to
`decide ((((-1)^s * A.det).coeff d).val = c)`. -/
theorem berkDetBlock_eval {p s D : ℕ} (hp : 2 ≤ p) (hs : 0 < s)
    (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (x : Fin (berkDetWidth p s D) → Bool)
    (hx : EncodesPolyMat (D := D) A x) (d : Fin (D + 1)) (c : Fin p) :
    (berkDetBlock p s D).eval x ⟨berkDetOutWire p s D d.val c.val,
      berkDetOutWire_lt_width d.isLt c.isLt⟩ =
      decide ((((-1) ^ s * A.det).coeff d.val).val = c.val) := by
  have : NeZero p := ⟨by omega⟩
  have hnotdeg : ¬ (p < 2 ∨ s = 0) := by omega
  have hD : 0 < D + 1 := Nat.succ_pos D
  have hN1 : 0 < berkN1 s D := by unfold berkN1; positivity
  have hN2 : 0 < berkN2 s D := by unfold berkN2; positivity
  have hW1pos : 0 < berkW1 p s D := by unfold berkW1; rw [immWidth_eq]; omega
  have hp0 : 0 < p := by omega
  let x1 := (berkStage0Block p s D).eval x
  let x2 := (berkStage1Block p s D).eval x1
  let x3 := (berkStage2Block p s D).eval x2
  -- Step 1: `x1` encodes `berkStage1Bank A k t` in slot `k * s + t` and diagonal entries.
  have hx1_bank : ∀ (k t : Fin s),
      EncodesZModBank (berkStage1Bank (D := D) A k t)
        (fun i => x1 ⟨(k.val * s + t.val) * berkW1 p s D + i.val, by
          have hkt : k.val * s + t.val < s * s := by nlinarith [k.isLt, t.isLt]
          have h1 := LayeredBlock.mul_add_lt_mul (W := berkW1 p s D) hkt i.isLt
          unfold berkDetWidth; omega⟩) := by
    intro k t q u v cv hr
    dsimp only [x1, berkStage0Block]
    rw [LayeredBlock.eval_routeLayer]
    have hidx_lt : k.val * s + t.val < s * s := by nlinarith [k.isLt, t.isLt]
    have hdst_lt : (k.val * s + t.val) * berkW1 p s D +
        zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val < s * s * berkW1 p s D :=
      LayeredBlock.mul_add_lt_mul hidx_lt hr
    have hdivW : ((k.val * s + t.val) * berkW1 p s D +
        zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val) / berkW1 p s D =
        k.val * s + t.val := mul_add_div_right hW1pos hr
    have hmodW : ((k.val * s + t.val) * berkW1 p s D +
        zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val) % berkW1 p s D =
        zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val := mul_add_mod_right hr
    have hdivK : (k.val * s + t.val) / s = k.val := mul_add_div_right hs t.isLt
    have hmodT : (k.val * s + t.val) % s = t.val := mul_add_mod_right t.isLt
    have hzw_eq : zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val =
        ((q.val * berkN1 s D + u.val) * berkN1 s D + v.val) * p + cv.val := by
      rw [zmodMatWire_eq]; ring
    have hc_dec : zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val % p = cv.val := by
      rw [hzw_eq]; exact mul_add_mod_right cv.isLt
    have hr1_dec : zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val / p =
        (q.val * berkN1 s D + u.val) * berkN1 s D + v.val := by
      rw [hzw_eq]; exact mul_add_div_right hp0 cv.isLt
    have hv_dec : (zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val / p) % berkN1 s D =
        v.val := by rw [hr1_dec]; exact mul_add_mod_right v.isLt
    have hr2_dec : zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val / p / berkN1 s D =
        q.val * berkN1 s D + u.val := by rw [hr1_dec]; exact mul_add_div_right hN1 v.isLt
    have hu_dec : (zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val / p / berkN1 s D) %
        berkN1 s D = u.val := by rw [hr2_dec]; exact mul_add_mod_right u.isLt
    have hq_dec : zmodMatWire (berkN1 s D) p q.val u.val v.val cv.val / p / berkN1 s D /
        berkN1 s D = q.val := by rw [hr2_dec]; exact mul_add_div_right hN1 u.isLt
    unfold berkStage0Src berkStage0Const berkStage1Bank
    simp only [hnotdeg, hdst_lt, ↓reduceIte, hdivW, hmodW, hdivK, hmodT, hc_dec, hv_dec, hu_dec,
      hq_dec]
    by_cases hq0 : q.val = 0
    · simp only [hq0, ↓reduceIte, berkMatR]
      by_cases hcond : u.val / (D + 1) = 0 ∧ v.val / (D + 1) < s - k.val - 1 ∧
          v.val % (D + 1) ≤ u.val % (D + 1)
      · have hlt := polyMatWire_lt_berkDetWidth (p := p) (s := s) (D := D) k.isLt
          (by omega : k.val + 1 + v.val / (D + 1) < s)
          (by have := Nat.mod_lt u.val hD; omega : u.val % (D + 1) - v.val % (D + 1) < D + 1)
          cv.isLt
        rw [ite_eq_left hcond, dite_eq_left hcond]
        dsimp only; rw [dite_eq_left hlt]
        exact hx k ⟨k.val + 1 + v.val / (D + 1), by omega⟩
          ⟨u.val % (D + 1) - v.val % (D + 1), by have := Nat.mod_lt u.val hD; omega⟩ cv hlt
      · rw [ite_eq_right hcond, dite_eq_right hcond]
        simp [ZMod.val_zero, Eq.comm]
    · by_cases hqt : q.val ≤ t.val
      · simp only [hq0, hqt, ↓reduceIte, berkMatM]
        by_cases hcond : u.val / (D + 1) < s - k.val - 1 ∧ v.val / (D + 1) < s - k.val - 1 ∧
            v.val % (D + 1) ≤ u.val % (D + 1)
        · have hlt := polyMatWire_lt_berkDetWidth (p := p) (s := s) (D := D)
            (d := u.val % (D + 1) - v.val % (D + 1))
            (by omega : k.val + 1 + u.val / (D + 1) < s)
            (by omega : k.val + 1 + v.val / (D + 1) < s)
            (by have := Nat.mod_lt u.val hD; omega) cv.isLt
          rw [ite_eq_left hcond, dite_eq_left hcond]
          dsimp only; rw [dite_eq_left hlt]
          exact hx ⟨k.val + 1 + u.val / (D + 1), by omega⟩ ⟨k.val + 1 + v.val / (D + 1), by omega⟩
            ⟨u.val % (D + 1) - v.val % (D + 1), by have := Nat.mod_lt u.val hD; omega⟩ cv hlt
        · rw [ite_eq_right hcond, dite_eq_right hcond]
          simp [ZMod.val_zero, Eq.comm]
      · by_cases hqt1 : q.val = t.val + 1
        · have hne0 : ¬ (t.val + 1 = 0) := by omega
          have hngt : ¬ (t.val + 1 ≤ t.val) := by omega
          simp only [hqt1, hne0, hngt, ↓reduceIte, berkMatC]
          by_cases hcond : u.val / (D + 1) < s - k.val - 1 ∧ v.val / (D + 1) = 0 ∧
              v.val % (D + 1) ≤ u.val % (D + 1)
          · have hlt := polyMatWire_lt_berkDetWidth (p := p) (s := s) (D := D)
              (d := u.val % (D + 1) - v.val % (D + 1))
              (by omega : k.val + 1 + u.val / (D + 1) < s) k.isLt
              (by have := Nat.mod_lt u.val hD; omega) cv.isLt
            rw [ite_eq_left hcond, dite_eq_left hcond]
            dsimp only; rw [dite_eq_left hlt]
            exact hx ⟨k.val + 1 + u.val / (D + 1), by omega⟩ k
              ⟨u.val % (D + 1) - v.val % (D + 1), by have := Nat.mod_lt u.val hD; omega⟩ cv hlt
          · rw [ite_eq_right hcond, dite_eq_right hcond]
            simp [ZMod.val_zero, Eq.comm]
        · simp only [hq0, hqt, hqt1, or_self, ↓reduceIte, Matrix.one_apply]
          by_cases huv : u = v
          · subst huv; simp [ZMod.val_one'' (by omega : p ≠ 1), Eq.comm]
          · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
            simp [huv, hne, Eq.comm]
  have hx1_diag : ∀ (k : Fin s) (dd : Fin (D + 1)) (cv : Fin p),
      let pos := s * s * berkW1 p s D + (k.val * (D + 1) + dd.val) * p + cv.val
      x1 ⟨pos, by
        unfold berkDetWidth berkWdiag
        have h1 : k.val * (D + 1) + dd.val < s * (D + 1) := by nlinarith [k.isLt, dd.isLt]
        have h2 : (k.val * (D + 1) + dd.val) * p + cv.val < s * (D + 1) * p := by
          nlinarith [cv.isLt]
        omega⟩ = decide (((A k k).coeff dd.val).val = cv.val) := by
    intro k dd cv
    dsimp only [x1, berkStage0Block]
    rw [LayeredBlock.eval_routeLayer]
    have hrel_lt : (k.val * (D + 1) + dd.val) * p + cv.val < berkWdiag p s D := by
      unfold berkWdiag
      have h1 : k.val * (D + 1) + dd.val < s * (D + 1) := by nlinarith [k.isLt, dd.isLt]
      nlinarith [cv.isLt]
    have hge : ¬ s * s * berkW1 p s D + (k.val * (D + 1) + dd.val) * p + cv.val <
        s * s * berkW1 p s D := by omega
    have hltD : s * s * berkW1 p s D + (k.val * (D + 1) + dd.val) * p + cv.val <
        s * s * berkW1 p s D + berkWdiag p s D := by omega
    have hsub : s * s * berkW1 p s D + (k.val * (D + 1) + dd.val) * p + cv.val -
        s * s * berkW1 p s D = (k.val * (D + 1) + dd.val) * p + cv.val := by omega
    have hmodp : ((k.val * (D + 1) + dd.val) * p + cv.val) % p = cv.val := mul_add_mod_right cv.isLt
    have hdivp : ((k.val * (D + 1) + dd.val) * p + cv.val) / p = k.val * (D + 1) + dd.val :=
      mul_add_div_right hp0 cv.isLt
    have hmodD : (k.val * (D + 1) + dd.val) % (D + 1) = dd.val := mul_add_mod_right dd.isLt
    have hdivD : (k.val * (D + 1) + dd.val) / (D + 1) = k.val := mul_add_div_right hD dd.isLt
    have hpm := polyMatWire_lt_berkDetWidth (p := p) (s := s) (D := D) k.isLt k.isLt dd.isLt cv.isLt
    unfold berkStage0Src
    simp only [hnotdeg, hge, hltD, ↓reduceIte, hsub, hmodp, hdivp, hmodD, hdivD, hpm, ↓reduceDIte]
    exact hx k k dd cv hpm
  -- Step 2: `x2` holds `R_k * M_k^t * C_k` at `(0, d, 0, c)` and preserves diagonal entries!
  have hx2_prod : ∀ (k t : Fin s) (dd : Fin (D + 1)) (cv : Fin p),
      let mk := s - k.val - 1
      let Ak : Matrix (Fin (mk + 1)) (Fin (mk + 1)) (ZMod p)[X] :=
        fun i j => A ⟨k.val + i.val, by omega⟩ ⟨k.val + j.val, by omega⟩
      let w := (k.val * s + t.val) * berkW1 p s D + zmodMatWire (berkN1 s D) p 0 dd.val 0 cv.val
      x2 ⟨w, by
        have hkt : k.val * s + t.val < s * s := by nlinarith [k.isLt, t.isLt]
        have hzw : zmodMatWire (berkN1 s D) p 0 dd.val 0 cv.val < berkW1 p s D :=
          zmodMatWire_lt_immWidth (Nat.pow_pos (by omega))
            (by unfold berkN1; nlinarith [k.isLt, dd.isLt]) hN1 cv.isLt
        have h1 := LayeredBlock.mul_add_lt_mul (W := berkW1 p s D) hkt hzw
        unfold berkDetWidth; omega⟩ =
      decide ((-(berkScalar Ak (t.val + 2)).coeff dd.val).val = cv.val) := by
    intro k t dd cv
    dsimp only [x2, berkStage1Block]
    have hidx : k.val * s + t.val < s * s := by nlinarith [k.isLt, t.isLt]
    have hzw : zmodMatWire (berkN1 s D) p 0 dd.val 0 cv.val < berkW1 p s D :=
      zmodMatWire_lt_immWidth (Nat.pow_pos (by omega))
        (by unfold berkN1; nlinarith [k.isLt, dd.isLt]) hN1 cv.isLt
    have hlt_par : (k.val * s + t.val) * berkW1 p s D +
        zmodMatWire (berkN1 s D) p 0 dd.val 0 cv.val < s * s * berkW1 p s D :=
      LayeredBlock.mul_add_lt_mul hidx hzw
    rw [LayeredBlock.eval_padRight]
    simp only [hlt_par, ↓reduceDIte]
    have hev := LayeredBlock.eval_parRep
      (W := immWidth p (berkN1 s D) (berkLog s))
      (B := fun _ : Fin (s * s) => immZModBlock p (berkN1 s D) (berkLog s))
      (fun _ => rfl) (immStepFanIn p (berkN1 s D)) (fun _ => le_rfl)
      (fun i => x1 ⟨i.val, lt_of_lt_of_le i.isLt (by unfold berkDetWidth berkW1; omega)⟩)
      ⟨k.val * s + t.val, hidx⟩ ⟨zmodMatWire (berkN1 s D) p 0 dd.val 0 cv.val, hzw⟩
    refine hev.trans ?_
    have himm := immZModBlock_eval_prod hp hN1 (berkStage1Bank (D := D) A k t)
      (fun i => x1 ⟨(k.val * s + t.val) * berkW1 p s D + i.val, by
        have h1 := LayeredBlock.mul_add_lt_mul (W := berkW1 p s D) hidx i.isLt
        unfold berkDetWidth; omega⟩)
      (hx1_bank k t) ⟨dd.val, by unfold berkN1; nlinarith only [k.isLt, dd.isLt]⟩ ⟨0, hN1⟩ cv
    simpa only [berkW1, Fin.val_mk, listProd_berkStage1Bank,
      berkStage1_entry_eq_neg_scalar] using himm
  have hx2_diag : ∀ (k : Fin s) (dd : Fin (D + 1)) (cv : Fin p),
      let pos := s * s * berkW1 p s D + (k.val * (D + 1) + dd.val) * p + cv.val
      x2 ⟨pos, by
        unfold berkDetWidth berkWdiag
        have h1 : k.val * (D + 1) + dd.val < s * (D + 1) := by nlinarith [k.isLt, dd.isLt]
        have h2 : (k.val * (D + 1) + dd.val) * p + cv.val < s * (D + 1) * p := by
          nlinarith [cv.isLt]
        omega⟩ = decide (((A k k).coeff dd.val).val = cv.val) := by
    intro k dd cv
    dsimp only [x2, berkStage1Block]
    rw [LayeredBlock.eval_padRight]
    have hge : ¬ s * s * berkW1 p s D + (k.val * (D + 1) + dd.val) * p + cv.val <
        s * s * berkW1 p s D := by omega
    simp only [hge, ↓reduceDIte]
    exact hx1_diag k dd cv
  -- Step 3: `x3` encodes the padded Berkowitz Toeplitz bank `B2` for Stage 3!
  let B2 : Fin (2 ^ berkLog s) → Matrix (Fin (berkN2 s D)) (Fin (berkN2 s D)) (ZMod p) :=
    fun q =>
      if hq : q.val < s then
        fun u v =>
          blockPolyToeplitz D (berkStepMatrix A ⟨q.val, hq⟩)
            (⟨u.val / (D + 1), by have := u.isLt; unfold berkN2 at this; exact
              LayeredBlock.div_lt_of_lt_mul_right this⟩,
             ⟨u.val % (D + 1), Nat.mod_lt _ hD⟩)
            (⟨v.val / (D + 1), by have := v.isLt; unfold berkN2 at this; exact
              LayeredBlock.div_lt_of_lt_mul_right this⟩,
             ⟨v.val % (D + 1), Nat.mod_lt _ hD⟩)
      else 1
  have hx3_bank : EncodesZModBank B2
      (fun i => x3 ⟨i.val, by
        have hi : i.val < berkW2 p s D := i.isLt
        unfold berkDetWidth; omega⟩) := by
    intro q u v cv hr
    dsimp only [x3, berkStage2Block]
    rw [LayeredBlock.eval_routeLayer]
    have hr' : zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val < berkW2 p s D := hr
    have hzw_eq : zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val =
        ((q.val * berkN2 s D + u.val) * berkN2 s D + v.val) * p + cv.val := by
      rw [zmodMatWire_eq]; ring
    have hc_dec : zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val % p = cv.val := by
      rw [hzw_eq]; exact mul_add_mod_right cv.isLt
    have hr1_dec : zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val / p =
        (q.val * berkN2 s D + u.val) * berkN2 s D + v.val := by
      rw [hzw_eq]; exact mul_add_div_right hp0 cv.isLt
    have hv_dec : (zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val / p) % berkN2 s D =
        v.val := by rw [hr1_dec]; exact mul_add_mod_right v.isLt
    have hr2_dec : zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val / p / berkN2 s D =
        q.val * berkN2 s D + u.val := by rw [hr1_dec]; exact mul_add_div_right hN2 v.isLt
    have hu_dec : (zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val / p / berkN2 s D) %
        berkN2 s D = u.val := by rw [hr2_dec]; exact mul_add_mod_right u.isLt
    have hq_dec : zmodMatWire (berkN2 s D) p q.val u.val v.val cv.val / p / berkN2 s D /
        berkN2 s D = q.val := by rw [hr2_dec]; exact mul_add_div_right hN2 u.isLt
    unfold berkStage2Src berkStage2Const
    simp only [hnotdeg, hr', ↓reduceIte, hc_dec, hv_dec, hu_dec, hq_dec]
    dsimp only [B2]
    by_cases hq : q.val < s
    · simp only [hq, ↓reduceIte, ↓reduceDIte, blockPolyToeplitz_apply, polyToeplitz_apply,
        berkStepMatrix_apply]
      set i := u.val / (D + 1); set a := u.val % (D + 1)
      set j := v.val / (D + 1); set b := v.val % (D + 1)
      set mk := s - q.val - 1
      by_cases hcond : j ≤ i ∧ i ≤ mk + 1 ∧ j ≤ mk ∧ b ≤ a
      · have hcond' : j ≤ i ∧ i ≤ s - q.val - 1 + 1 ∧ j ≤ s - q.val - 1 ∧ b ≤ a := hcond
        simp only [hcond', and_self, ↓reduceIte]
        by_cases hij : i = j
        · simp only [hij, Nat.sub_self, ↓reduceIte]
          refine Eq.trans ?_ (congrArg (fun P : (ZMod p)[X] =>
            decide ((P.coeff (a - b)).val = cv.val)) (berkScalar_zero _).symm)
          by_cases hab : a = b
          · rw [hab, Nat.sub_self]
            simp [ZMod.val_one'' (by omega : p ≠ 1), Eq.comm]
          · have hne0 : a - b ≠ 0 := by omega
            simp [hab, Polynomial.coeff_one, hne0, Eq.comm]
        · simp only [hij, ↓reduceIte]
          by_cases hij1 : i - j = 1
          · simp only [hij1, ↓reduceIte]
            have hdd : a - b < D + 1 := by have := Nat.mod_lt u.val hD; omega
            have hcn : (p - cv.val) % p < p := Nat.mod_lt _ hp0
            have hpos_lt : s * s * berkW1 p s D + (q.val * (D + 1) + (a - b)) * p +
                (p - cv.val) % p < berkDetWidth p s D := by
              unfold berkDetWidth berkWdiag
              have h1 : q.val * (D + 1) + (a - b) < s * (D + 1) := by nlinarith only [hq, hdd]
              have h2 : (q.val * (D + 1) + (a - b)) * p + (p - cv.val) % p < s * (D + 1) * p := by
                nlinarith only [h1, hcn]
              omega
            rw [dite_eq_left hpos_lt, hx2_diag ⟨q.val, hq⟩ ⟨a - b, hdd⟩ ⟨(p - cv.val) % p, hcn⟩]
            refine Eq.trans ?_ (congrArg (fun P : (ZMod p)[X] =>
              decide ((P.coeff (a - b)).val = cv.val)) (berkScalar_one _).symm)
            rw [Polynomial.coeff_neg]
            exact decide_eq_decide.mpr (zmod_neg_val_eq_iff hp _ cv).symm
          · simp only [hij1, ↓reduceIte]
            have hge2 : 2 ≤ i - j := by omega
            have hi_le : i ≤ s := by
              have h1 := hcond'.2.1; have h2 : s - q.val - 1 + 1 ≤ s := by omega
              omega
            have ht_lt : i - j - 2 < s :=
              lt_of_lt_of_le (Nat.sub_lt (by omega) (by decide)) (le_trans (Nat.sub_le i j) hi_le)
            have hdd : a - b < D + 1 := by have := Nat.mod_lt u.val hD; omega
            have hcn : (p - cv.val) % p < p := Nat.mod_lt _ hp0
            have hzw1 : zmodMatWire (berkN1 s D) p 0 (a - b) 0 ((p - cv.val) % p) <
                berkW1 p s D :=
              zmodMatWire_lt_immWidth (Nat.pow_pos (by omega))
                (by unfold berkN1; nlinarith only [hs, hdd]) hN1 hcn
            have hpos_lt : (q.val * s + (i - j - 2)) * berkW1 p s D +
                zmodMatWire (berkN1 s D) p 0 (a - b) 0 ((p - cv.val) % p) <
                berkDetWidth p s D :=
              lt_of_lt_of_le
                (LayeredBlock.mul_add_lt_mul (K := s * s) (W := berkW1 p s D)
                  (by nlinarith only [hq, ht_lt]) hzw1)
                (by unfold berkDetWidth; omega)
            rw [dite_eq_left hpos_lt,
              hx2_prod ⟨q.val, hq⟩ ⟨i - j - 2, ht_lt⟩ ⟨a - b, hdd⟩ ⟨(p - cv.val) % p, hcn⟩]
            have hsub_eq : i - j = (i - j - 2) + 2 := by omega
            conv_rhs => rw [hsub_eq]
            exact decide_eq_decide.mpr (by
              have h1 := (zmod_neg_val_eq_iff hp
                (-(berkScalar (fun i' j' : Fin (mk + 1) =>
                  A ⟨q.val + i'.val, by omega⟩ ⟨q.val + j'.val, by omega⟩)
                    (i - j - 2 + 2)).coeff (a - b)) cv).symm
              simpa only [neg_neg] using h1)
      · have hcond' : ¬ (j ≤ i ∧ i ≤ s - q.val - 1 + 1 ∧ j ≤ s - q.val - 1 ∧ b ≤ a) := hcond
        simp only [hcond', ↓reduceIte]
        have hzero : (if b ≤ a then
            (if j ≤ i ∧ i ≤ mk + 1 ∧ j ≤ mk then
              berkScalar (fun i' j' : Fin (mk + 1) =>
                A ⟨q.val + i'.val, by omega⟩ ⟨q.val + j'.val, by omega⟩) (i - j)
             else 0).coeff (a - b) else 0) = 0 := by
          by_cases h1 : b ≤ a
          · have h2 : ¬ (j ≤ i ∧ i ≤ mk + 1 ∧ j ≤ mk) := fun h => hcond ⟨h.1, h.2.1, h.2.2, h1⟩
            rw [ite_eq_left h1, ite_eq_right h2, Polynomial.coeff_zero]
          · rw [ite_eq_right h1]
        rw [hzero, ZMod.val_zero]; simp [Eq.comm]
    · simp only [hq, ↓reduceIte, ↓reduceDIte, Matrix.one_apply]
      by_cases huv : u = v
      · subst huv; simp [ZMod.val_one'' (by omega : p ≠ 1), Eq.comm]
      · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        simp [huv, hne, Eq.comm]
  -- Step 4: Stage 3 computes `(List.ofFn B2).prod` at `(s*(D+1) + d, 0)`.
  have heval_tot : (berkDetBlock p s D).eval x = (berkStage3Block p s D).eval x3 := by
    simp only [berkDetBlock, LayeredBlock.eval_seq, x1, x2, x3]
  rw [heval_tot]
  dsimp only [berkStage3Block]
  rw [LayeredBlock.eval_padRight]
  have hout2 : berkDetOutWire p s D d.val c.val < immWidth p (berkN2 s D) (berkLog s) :=
    berkDetOutWire_lt_W2 (s := s) d.isLt c.isLt
  rw [dite_eq_left hout2]
  have himm3 := immZModBlock_eval_prod hp hN2 B2
    (fun i => x3 ⟨i.val, by have hi : i.val < berkW2 p s D := i.isLt; unfold berkDetWidth; omega⟩)
    hx3_bank ⟨s * (D + 1) + d.val, by unfold berkN2; nlinarith [d.isLt]⟩ ⟨0, hN2⟩ c
  dsimp only [berkDetOutWire]
  rw [himm3]
  -- Connect `(List.ofFn B2).prod` to `blockPolyToeplitz_berkProdSquare_eq_det_coeff`!
  let e : Fin (s + 1) × Fin (D + 1) ≃ Fin (berkN2 s D) :=
    { toFun := fun p =>
        ⟨p.1.val * (D + 1) + p.2.val, by unfold berkN2; nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun u => (⟨u.val / (D + 1), LayeredBlock.div_lt_of_lt_mul_right u.isLt⟩,
        ⟨u.val % (D + 1), Nat.mod_lt _ hD⟩)
      left_inv := fun p => Prod.ext (Fin.ext (mul_add_div_right hD p.2.isLt))
        (Fin.ext (mul_add_mod_right p.2.isLt))
      right_inv := fun u => Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod]) }
  have hB2_split : (List.ofFn B2).prod =
      (List.ofFn fun q : Fin s =>
        Matrix.reindex e e (blockPolyToeplitz D (berkStepMatrix A q))).prod := by
    have hlt_s : s < 2 ^ berkLog s := lt_of_le_of_lt (by omega) (lt_two_pow_berkLog s)
    have hlist : List.ofFn B2 =
        List.ofFn (fun q : Fin s =>
          Matrix.reindex e e (blockPolyToeplitz D (berkStepMatrix A q))) ++
        List.replicate (2 ^ berkLog s - s) 1 := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      rw [List.getElem_ofFn, List.getElem_append]
      by_cases hi : i < s
      · simp only [hi, List.length_ofFn, ↓reduceDIte, List.getElem_ofFn]
        ext u v; simp [B2, hi, Matrix.reindex_apply, Matrix.submatrix_apply, e]
      · simp only [hi, List.length_ofFn, ↓reduceDIte, List.getElem_replicate]
        ext u v; simp [B2, hi]
    rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one]
  have hreindex_prod : ∀ L : List (Matrix (Fin (s + 1) × Fin (D + 1)) (Fin (s + 1) × Fin (D + 1))
      (ZMod p)), (L.map (Matrix.reindex e e)).prod = Matrix.reindex e e L.prod := by
    intro L; induction L with
    | nil => simp
    | cons M tl ih =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
      ext u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e.symm (fun k => M (e.symm u) k * tl.prod k (e.symm v))
  rw [hB2_split]
  have hmap : List.ofFn (fun q : Fin s =>
      Matrix.reindex e e (blockPolyToeplitz D (berkStepMatrix A q))) =
      (List.ofFn fun q : Fin s => blockPolyToeplitz D (berkStepMatrix A q)).map
        (Matrix.reindex e e) := by rw [List.map_ofFn]; rfl
  rw [hmap, hreindex_prod, Matrix.reindex_apply, Matrix.submatrix_apply]
  have he1 : e.symm ⟨s * (D + 1) + d.val, by unfold berkN2; nlinarith [d.isLt]⟩ =
      (Fin.last s, d) :=
    Prod.ext (Fin.ext (mul_add_div_right hD d.isLt)) (Fin.ext (mul_add_mod_right d.isLt))
  have he0 : e.symm ⟨0, hN2⟩ = (0, 0) :=
    Prod.ext (Fin.ext (Nat.zero_div _)) (Fin.ext (Nat.zero_mod _))
  rw [he1, he0, blockPolyToeplitz_berkProdSquare_eq_det_coeff]

end BerkCircuit

/-! ### 3. Logspace Uniformity (`berkDetUniformBlock`) -/

section BerkUniform

/-- Parameter triple `(p, s, D)` for `berkDetUniformBlock`. -/
abbrev Param3 := ℕ × ℕ × ℕ

/-- Encoding of `Param3 = ℕ × ℕ × ℕ`. -/
@[expose] def encParam3 : Param3 ↪ List Bool := encPair encNat (encPair encNat encNat)

theorem budget_berkLog {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {s : α → ℕ}
    (hs : ComputableInSpace s encIn encNat Bs) :
    ComputableInSpace (fun x => berkLog (s x)) encIn encNat Bs :=
  budget_natSucc (budget_natLog2 (budget_natAdd hs (budget_const (encB := encNat) 2)))

theorem berkLog_inO_encParam3 :
    (fun t : Param3 => berkLog t.2.1) ≼ (fun t => (encParam3 t).length) := by
  refine ⟨4, fun t => ?_⟩
  have h1 := nat_log2_le_of_le_pow_size (t.2.1 + 2)
  have h2 : (encNat (t.2.1 + 2)).length ≤ (encNat t.2.1).length + 2 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    have hlt : t.2.1 + 2 < 2 ^ (t.2.1.size + 2) := by
      have := Nat.lt_size_self t.2.1
      have hpow : 1 ≤ 2 ^ t.2.1.size := Nat.one_le_two_pow
      rw [pow_add]; nlinarith
    exact Nat.size_le.mpr hlt
  have h3 : (encNat t.2.1).length ≤ (encParam3 t).length := by
    simp only [encParam3, length_encPair]; omega
  dsimp only [berkLog]; omega

theorem berkParam_p_inSpace :
    ComputableInSpace (fun t : Param3 => t.1) encParam3 encNat (fun t => (encParam3 t).length) :=
  ComputableInSpace.fst encNat (encPair encNat encNat)

theorem berkParam_s_inSpace :
    ComputableInSpace (fun t : Param3 => t.2.1) encParam3 encNat (fun t => (encParam3 t).length) :=
  budget_comp_linear (ComputableInSpace.fst encNat encNat)
    (ComputableInSpace.snd encNat (encPair encNat encNat))

theorem berkParam_D_inSpace :
    ComputableInSpace (fun t : Param3 => t.2.2) encParam3 encNat (fun t => (encParam3 t).length) :=
  budget_comp_linear (ComputableInSpace.snd encNat encNat)
    (ComputableInSpace.snd encNat (encPair encNat encNat))

theorem berkParam_N1_inSpace :
    ComputableInSpace (fun t : Param3 => berkN1 t.2.1 t.2.2) encParam3 encNat
      (fun t => (encParam3 t).length) :=
  budget_natMul berkParam_s_inSpace (budget_natSucc berkParam_D_inSpace)

theorem berkParam_N2_inSpace :
    ComputableInSpace (fun t : Param3 => berkN2 t.2.1 t.2.2) encParam3 encNat
      (fun t => (encParam3 t).length) :=
  budget_natMul (budget_natSucc berkParam_s_inSpace) (budget_natSucc berkParam_D_inSpace)

theorem berkParam_W1_inSpace :
    ComputableInSpace (fun t : Param3 => berkW1 t.1 t.2.1 t.2.2) encParam3 encNat
      (fun t => (encParam3 t).length) :=
  budget_natSucc (budget_natMul (budget_natMul
    (budget_natMul (budget_const (encB := encNat) 2)
      (budget_twoPow (budget_berkLog berkParam_s_inSpace) berkLog_inO_encParam3))
    (budget_natPow (budget_natSucc berkParam_N1_inSpace) 3))
    (budget_natPow (budget_natSucc berkParam_p_inSpace) 2))

theorem berkParam_W2_inSpace :
    ComputableInSpace (fun t : Param3 => berkW2 t.1 t.2.1 t.2.2) encParam3 encNat
      (fun t => (encParam3 t).length) :=
  budget_natSucc (budget_natMul (budget_natMul
    (budget_natMul (budget_const (encB := encNat) 2)
      (budget_twoPow (budget_berkLog berkParam_s_inSpace) berkLog_inO_encParam3))
    (budget_natPow (budget_natSucc berkParam_N2_inSpace) 3))
    (budget_natPow (budget_natSucc berkParam_p_inSpace) 2))

theorem berkParam_Wdiag_inSpace :
    ComputableInSpace (fun t : Param3 => berkWdiag t.1 t.2.1 t.2.2) encParam3 encNat
      (fun t => (encParam3 t).length) :=
  budget_natMul (budget_natMul berkParam_s_inSpace (budget_natSucc berkParam_D_inSpace))
    berkParam_p_inSpace

theorem berkParam_Wtot_inSpace :
    ComputableInSpace (fun t : Param3 => berkDetWidth t.1 t.2.1 t.2.2) encParam3 encNat
      (fun t => (encParam3 t).length) :=
  budget_natAdd
    (budget_natAdd (budget_natMul (budget_natMul berkParam_s_inSpace berkParam_s_inSpace)
      berkParam_W1_inSpace) berkParam_Wdiag_inSpace) berkParam_W2_inSpace

/-- Uniform `TC^1` block specification for Berkowitz stage 0 (matrix setup). -/
@[expose] def berkStage0Uniform :
    UniformBlockSpec encParam3 (fun t => berkDetWidth t.1 t.2.1 t.2.2) :=
  UniformBlockSpec.routeLayer (encB := encParam3) (fun t : Param3 => berkDetWidth t.1 t.2.1 t.2.2)
    (fun t => berkStage0Src t.1 t.2.1 t.2.2) (fun t => berkStage0Const t.1 t.2.1 t.2.2)
    berkParam_Wtot_inSpace
    (by
      have hP := ComputableInSpace.fst encParam3 encNat
      have hdst := ComputableInSpace.snd encParam3 encNat
      have hp' := budget_comp_linear berkParam_p_inSpace hP
      have hs' := budget_comp_linear berkParam_s_inSpace hP
      have hD' := budget_comp_linear berkParam_D_inSpace hP; have hD1 := budget_natSucc hD'
      have hW1' := budget_comp_linear berkParam_W1_inSpace hP
      have hN1' := budget_comp_linear berkParam_N1_inSpace hP
      have hWd' := budget_comp_linear berkParam_Wdiag_inSpace hP
      have hssW1 := budget_natMul (budget_natMul hs' hs') hW1'
      have hdeg := budget_boolOr (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_natIsZero hs')
      have hidx := budget_natDiv hdst hW1'; have hr := budget_natMod hdst hW1'
      have hk := budget_natDiv hidx hs'; have ht := budget_natMod hidx hs'
      have hmk := budget_natSub (budget_natSub hs' hk) (budget_const (encB := encNat) 1)
      have hc := budget_natMod hr hp'; have hr1 := budget_natDiv hr hp'
      have hv := budget_natMod hr1 hN1'; have hr2 := budget_natDiv hr1 hN1'
      have hu := budget_natMod hr2 hN1'; have hq := budget_natDiv hr2 hN1'
      have hrow := budget_natDiv hu hD1; have ha := budget_natMod hu hD1
      have hcol := budget_natDiv hv hD1; have hb := budget_natMod hv hD1
      have hab := budget_natSub ha hb
      let mkPM {fi fj fd fc : Param3 × ℕ → ℕ}
          (hi' : ComputableInSpace fi (encPair encParam3 encNat) encNat
            (fun p => (encPair encParam3 encNat p).length))
          (hj' : ComputableInSpace fj (encPair encParam3 encNat) encNat
            (fun p => (encPair encParam3 encNat p).length))
          (hd' : ComputableInSpace fd (encPair encParam3 encNat) encNat
            (fun p => (encPair encParam3 encNat p).length))
          (hc' : ComputableInSpace fc (encPair encParam3 encNat) encNat
            (fun p => (encPair encParam3 encNat p).length)) :=
        budget_optionSome (budget_natAdd (budget_natMul
          (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hi' hs') hj') hD1) hd')
          hp') hc')
      have hnone : ComputableInSpace (fun _ : Param3 × ℕ => (none : Option ℕ))
          (encPair encParam3 encNat) (encOption encNat)
          (fun p => (encPair encParam3 encNat p).length) :=
        budget_const (encB := encOption encNat) (none : Option ℕ)
      have hbrQ0 := budget_ite
        (budget_boolAnd (budget_natIsZero hrow)
          (budget_boolAnd (budget_natLt hcol hmk) (budget_natLe hb ha)))
        (mkPM hk (budget_natAdd (budget_natSucc hk) hcol) hab hc) hnone
      have hbrQt := budget_ite
        (budget_boolAnd (budget_natLt hrow hmk)
          (budget_boolAnd (budget_natLt hcol hmk) (budget_natLe hb ha)))
        (mkPM (budget_natAdd (budget_natSucc hk) hrow)
          (budget_natAdd (budget_natSucc hk) hcol) hab hc) hnone
      have hbrQt1 := budget_ite
        (budget_boolAnd (budget_natLt hrow hmk)
          (budget_boolAnd (budget_natIsZero hcol) (budget_natLe hb ha)))
        (mkPM (budget_natAdd (budget_natSucc hk) hrow) hk hab hc) hnone
      have hbr1 := budget_ite (budget_natIsZero hq) hbrQ0
        (budget_ite (budget_natLe hq ht) hbrQt
          (budget_ite (budget_natEq hq (budget_natSucc ht)) hbrQt1 hnone))
      have hrel := budget_natSub hdst hssW1
      have hdc := budget_natMod hrel hp'; have hdr1 := budget_natDiv hrel hp'
      have hdd := budget_natMod hdr1 hD1; have hdk := budget_natDiv hdr1 hD1
      have hbr2 := mkPM hdk hdk hdd hdc
      have hfull := budget_ite hdeg hnone
        (budget_ite (budget_natLt hdst hssW1) hbr1
          (budget_ite (budget_natLt hdst (budget_natAdd hssW1 hWd')) hbr2 hnone))
      refine hfull.of_enc_eq fun x => congrArg (encOption encNat) ?_
      unfold berkStage0Src polyMatWire
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq])
    (by
      have hP := ComputableInSpace.fst encParam3 encNat
      have hdst := ComputableInSpace.snd encParam3 encNat
      have hp' := budget_comp_linear berkParam_p_inSpace hP
      have hs' := budget_comp_linear berkParam_s_inSpace hP
      have hW1' := budget_comp_linear berkParam_W1_inSpace hP
      have hN1' := budget_comp_linear berkParam_N1_inSpace hP
      have hssW1 := budget_natMul (budget_natMul hs' hs') hW1'
      have hdeg := budget_boolOr (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_natIsZero hs')
      have hidx := budget_natDiv hdst hW1'; have hr := budget_natMod hdst hW1'
      have ht := budget_natMod hidx hs'
      have hc := budget_natMod hr hp'; have hr1 := budget_natDiv hr hp'
      have hv := budget_natMod hr1 hN1'; have hr2 := budget_natDiv hr1 hN1'
      have hu := budget_natMod hr2 hN1'; have hq := budget_natDiv hr2 hN1'
      have hcond := budget_boolOr (budget_natIsZero hq)
        (budget_boolOr (budget_natLe hq ht) (budget_natEq hq (budget_natSucc ht)))
      have hbr := budget_ite hcond (budget_natIsZero hc)
        (budget_natEq hc (budget_ite (budget_natEq hu hv)
          (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
      have hfull := budget_ite hdeg (budget_const (encB := encBool) false)
        (budget_ite (budget_natLt hdst hssW1) hbr (budget_const (encB := encBool) false))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      unfold berkStage0Const
      simp only [Bool.or_eq_true, decide_eq_true_eq])

/-- Uniform `TC^1` block specification for Berkowitz stage 1 (matrix powers). -/
@[expose] def berkStage1Uniform :
    UniformBlockSpec encParam3 (fun t => berkDetWidth t.1 t.2.1 t.2.2) :=
  let hImm1 : UniformBlockSpec (encPair encParam3 encNat)
      (fun q => berkW1 q.1.1 q.1.2.1 q.1.2.2) :=
    UniformBlockSpec.immZMod (encB := encPair encParam3 encNat)
      (fun q : Param3 × ℕ => q.1.1) (fun q => berkN1 q.1.2.1 q.1.2.2)
      (fun q => berkLog q.1.2.1)
      (budget_comp_linear berkParam_p_inSpace (ComputableInSpace.fst encParam3 encNat))
      (budget_comp_linear berkParam_N1_inSpace (ComputableInSpace.fst encParam3 encNat))
      (budget_comp_linear (g := fun t : Param3 => berkLog t.2.1)
        (budget_berkLog berkParam_s_inSpace)
        (ComputableInSpace.fst encParam3 encNat))
      (by
        obtain ⟨c, hc⟩ := berkLog_inO_encParam3
        exact ⟨c, fun q => (hc q.1).trans (by simp only [length_encPair]; nlinarith)⟩)
  (UniformBlockSpec.parRep (encB := encParam3) (fun t : Param3 => t.2.1 * t.2.1)
    (fun t => berkW1 t.1 t.2.1 t.2.2)
    (fun t => berkLog t.2.1 * 4) (fun t => immStepFanIn t.1 (berkN1 t.2.1 t.2.2))
    hImm1 (fun _ _ => rfl) (fun _ _ => le_rfl)
    (budget_natMul berkParam_s_inSpace berkParam_s_inSpace) berkParam_W1_inSpace
    (budget_natMul (budget_berkLog berkParam_s_inSpace) (budget_const (encB := encNat) 4))
    (budget_natAdd
      (budget_natAdd (budget_natMul berkParam_N1_inSpace (budget_natPow berkParam_p_inSpace 3))
        (budget_natMul berkParam_N1_inSpace berkParam_p_inSpace))
      (budget_const (encB := encNat) 3))).padRight
    (fun t : Param3 => berkDetWidth t.1 t.2.1 t.2.2)
    (fun t => by unfold berkDetWidth; omega) berkParam_Wtot_inSpace

/-- Uniform `TC^1` block specification for Berkowitz stage 2 (Toeplitz entries). -/
@[expose] def berkStage2Uniform :
    UniformBlockSpec encParam3 (fun t => berkDetWidth t.1 t.2.1 t.2.2) :=
  UniformBlockSpec.routeLayer (encB := encParam3) (fun t : Param3 => berkDetWidth t.1 t.2.1 t.2.2)
    (fun t => berkStage2Src t.1 t.2.1 t.2.2) (fun t => berkStage2Const t.1 t.2.1 t.2.2)
    berkParam_Wtot_inSpace
    (by
      have hP := ComputableInSpace.fst encParam3 encNat
      have hdst := ComputableInSpace.snd encParam3 encNat
      have hp' := budget_comp_linear berkParam_p_inSpace hP
      have hs' := budget_comp_linear berkParam_s_inSpace hP
      have hD' := budget_comp_linear berkParam_D_inSpace hP; have hD1 := budget_natSucc hD'
      have hW1' := budget_comp_linear berkParam_W1_inSpace hP
      have hN1' := budget_comp_linear berkParam_N1_inSpace hP
      have hW2' := budget_comp_linear berkParam_W2_inSpace hP
      have hN2' := budget_comp_linear berkParam_N2_inSpace hP
      have hdeg := budget_boolOr (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_natIsZero hs')
      have hc := budget_natMod hdst hp'; have hr1 := budget_natDiv hdst hp'
      have hv := budget_natMod hr1 hN2'; have hr2 := budget_natDiv hr1 hN2'
      have hu := budget_natMod hr2 hN2'; have hq := budget_natDiv hr2 hN2'
      have hi := budget_natDiv hu hD1; have ha := budget_natMod hu hD1
      have hj := budget_natDiv hv hD1; have hb := budget_natMod hv hD1
      have hmk := budget_natSub (budget_natSub hs' hq) (budget_const (encB := encNat) 1)
      have hcNeg := budget_natMod (budget_natSub hp' hc) hp'
      have hij := budget_natSub hi hj; have hab := budget_natSub ha hb
      have hnone : ComputableInSpace (fun _ : Param3 × ℕ => (none : Option ℕ))
          (encPair encParam3 encNat) (encOption encNat)
          (fun p => (encPair encParam3 encNat p).length) :=
        budget_const (encB := encOption encNat) (none : Option ℕ)
      have hdiagW := budget_optionSome (budget_natAdd (budget_natAdd
        (budget_natMul (budget_natMul hs' hs') hW1')
        (budget_natMul (budget_natAdd (budget_natMul hq hD1) hab) hp')) hcNeg)
      have hprodW := budget_optionSome (budget_natAdd
        (budget_natMul (budget_natAdd (budget_natMul hq hs')
          (budget_natSub hij (budget_const (encB := encNat) 2))) hW1')
        (budget_natAdd (budget_natMul (budget_natMul hab hN1') hp') hcNeg))
      have hcond := budget_boolAnd (budget_natLe hj hi)
        (budget_boolAnd (budget_natLe hi (budget_natSucc hmk))
          (budget_boolAnd (budget_natLe hj hmk) (budget_natLe hb ha)))
      have hinner := budget_ite (budget_natEq hi hj) hnone
        (budget_ite (budget_natEq hij (budget_const (encB := encNat) 1)) hdiagW hprodW)
      have hfull := budget_ite hdeg hnone
        (budget_ite (budget_natLt hdst hW2')
          (budget_ite (budget_natLt hq hs') (budget_ite hcond hinner hnone) hnone) hnone)
      refine hfull.of_enc_eq fun x => congrArg (encOption encNat) ?_
      unfold berkStage2Src
      simp only [zmodMatWire_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, zero_mul,
        zero_add, add_zero])
    (by
      have hP := ComputableInSpace.fst encParam3 encNat
      have hdst := ComputableInSpace.snd encParam3 encNat
      have hp' := budget_comp_linear berkParam_p_inSpace hP
      have hs' := budget_comp_linear berkParam_s_inSpace hP
      have hD' := budget_comp_linear berkParam_D_inSpace hP; have hD1 := budget_natSucc hD'
      have hW2' := budget_comp_linear berkParam_W2_inSpace hP
      have hN2' := budget_comp_linear berkParam_N2_inSpace hP
      have hdeg := budget_boolOr (budget_natLt hp' (budget_const (encB := encNat) 2))
        (budget_natIsZero hs')
      have hc := budget_natMod hdst hp'; have hr1 := budget_natDiv hdst hp'
      have hv := budget_natMod hr1 hN2'; have hr2 := budget_natDiv hr1 hN2'
      have hu := budget_natMod hr2 hN2'; have hq := budget_natDiv hr2 hN2'
      have hi := budget_natDiv hu hD1; have ha := budget_natMod hu hD1
      have hj := budget_natDiv hv hD1; have hb := budget_natMod hv hD1
      have hmk := budget_natSub (budget_natSub hs' hq) (budget_const (encB := encNat) 1)
      have hcond := budget_boolAnd (budget_natLe hj hi)
        (budget_boolAnd (budget_natLe hi (budget_natSucc hmk))
          (budget_boolAnd (budget_natLe hj hmk) (budget_natLe hb ha)))
      have hbrQ := budget_ite hcond
        (budget_ite (budget_natEq hi hj)
          (budget_natEq hc (budget_ite (budget_natEq ha hb)
            (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)))
          (budget_const (encB := encBool) false))
        (budget_natIsZero hc)
      have hbrId := budget_natEq hc (budget_ite (budget_natEq hu hv)
        (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0))
      have hfull := budget_ite hdeg (budget_const (encB := encBool) false)
        (budget_ite (budget_natLt hdst hW2')
          (budget_ite (budget_natLt hq hs') hbrQ hbrId)
          (budget_const (encB := encBool) false))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      unfold berkStage2Const
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq])

/-- Uniform `TC^1` block specification for Berkowitz stage 3 (iterated product). -/
@[expose] def berkStage3Uniform :
    UniformBlockSpec encParam3 (fun t => berkDetWidth t.1 t.2.1 t.2.2) :=
  (UniformBlockSpec.immZMod (encB := encParam3) (fun t : Param3 => t.1)
    (fun t => berkN2 t.2.1 t.2.2)
    (fun t => berkLog t.2.1) berkParam_p_inSpace berkParam_N2_inSpace
    (budget_berkLog berkParam_s_inSpace) berkLog_inO_encParam3).padRight
    (fun t : Param3 => berkDetWidth t.1 t.2.1 t.2.2)
    (fun t => by unfold berkDetWidth berkW2; omega) berkParam_Wtot_inSpace

/-- Complete logspace-uniform `UniformBlockSpec` for `berkDetBlock`. -/
@[expose] def berkDetUniformBlock :
    UniformBlockSpec encParam3 (fun t => berkDetWidth t.1 t.2.1 t.2.2) :=
  ((berkStage0Uniform.seq berkStage1Uniform).seq berkStage2Uniform).seq berkStage3Uniform

theorem berkDetUniformBlock_block (t : Param3) :
    berkDetUniformBlock.block t = berkDetBlock t.1 t.2.1 t.2.2 := rfl

end BerkUniform

end Papers.arxiv_2512_09374
