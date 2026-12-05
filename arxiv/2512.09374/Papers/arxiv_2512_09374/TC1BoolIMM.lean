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
# Binary-Tree Boolean Matrix Multiplication and Reachability in `UniformTC1`

Constructs the 2-layer pairwise Boolean matrix-multiply halving block `boolStepBlock` and its
`L`-fold iteration `boolImmBlock` (`2 * L` threshold layers), proving exact semantic correctness
(`boolImmBlock_eval_prod`), walk-length characterization (`boolMatPow_eq_true_iff`), and logspace
uniformity (`budget_boolStepWW`, `budget_boolStepTh`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Boolean Matrix Semiring and Halving Bank -/

section BoolIMM

/-- Boolean semiring matrix multiplication `(A * B) i j = ∃ l, A i l ∧ B l j`. -/
@[expose] def boolMatMul {s : ℕ} (A B : Fin s → Fin s → Bool) : Fin s → Fin s → Bool :=
  fun i j => decide (∃ l : Fin s, A i l = true ∧ B l j = true)

theorem boolMatMul_apply {s : ℕ} (A B : Fin s → Fin s → Bool) (i j : Fin s) :
    boolMatMul A B i j = decide (∃ l : Fin s, A i l = true ∧ B l j = true) := rfl

/-- Boolean identity matrix `I i j = decide (i = j)`. -/
@[expose] def boolMatOne (s : ℕ) : Fin s → Fin s → Bool :=
  fun i j => decide (i = j)

theorem boolMatOne_apply (s : ℕ) (i j : Fin s) : boolMatOne s i j = decide (i = j) := rfl

/-- Boolean matrix product of a list of matrices. -/
@[expose] def boolMatListProd {s : ℕ} : List (Fin s → Fin s → Bool) → (Fin s → Fin s → Bool)
  | [] => boolMatOne s
  | A :: rest => boolMatMul A (boolMatListProd rest)

theorem boolMatListProd_nil {s : ℕ} : boolMatListProd ([] : List (Fin s → Fin s → Bool)) =
    boolMatOne s := rfl

theorem boolMatListProd_cons {s : ℕ} (A : Fin s → Fin s → Bool)
    (rest : List (Fin s → Fin s → Bool)) :
    boolMatListProd (A :: rest) = boolMatMul A (boolMatListProd rest) := rfl

theorem boolMatMul_one_left {s : ℕ} (A : Fin s → Fin s → Bool) :
    boolMatMul (boolMatOne s) A = A := by
  funext i j; unfold boolMatMul boolMatOne
  by_cases h : A i j = true
  · simp only [h, decide_eq_true_eq]; exact ⟨i, rfl, h⟩
  · have hf : A i j = false := Bool.eq_false_iff.mpr h
    simp only [hf, decide_eq_false_iff_not, not_exists, not_and]
    intro l hl; simp only [decide_eq_true_eq] at hl; subst hl; simp [hf]

theorem boolMatMul_one_right {s : ℕ} (A : Fin s → Fin s → Bool) :
    boolMatMul A (boolMatOne s) = A := by
  funext i j; unfold boolMatMul boolMatOne
  by_cases h : A i j = true
  · simp only [h, decide_eq_true_eq]; exact ⟨j, h, by simp⟩
  · have hf : A i j = false := Bool.eq_false_iff.mpr h
    simp only [hf, decide_eq_false_iff_not, not_exists, not_and]
    intro l hA hl; simp only [decide_eq_true_eq] at hl; subst hl; simp [hf] at hA

theorem boolMatMul_assoc {s : ℕ} (A B C : Fin s → Fin s → Bool) :
    boolMatMul (boolMatMul A B) C = boolMatMul A (boolMatMul B C) := by
  funext i j; unfold boolMatMul
  simp only [decide_eq_true_eq]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨k, ⟨l, h1, h2⟩, h3⟩; exact ⟨l, h1, k, h2, h3⟩
  · rintro ⟨l, h1, k, h2, h3⟩; exact ⟨k, ⟨l, h1, h2⟩, h3⟩

theorem boolMatListProd_append {s : ℕ} (L₁ L₂ : List (Fin s → Fin s → Bool)) :
    boolMatListProd (L₁ ++ L₂) = boolMatMul (boolMatListProd L₁) (boolMatListProd L₂) := by
  induction L₁ with
  | nil => simp [boolMatListProd, boolMatMul_one_left]
  | cons A tl ih => simp [boolMatListProd, ih, boolMatMul_assoc]

theorem boolMatListProd_replicate_one {s : ℕ} (k : ℕ) :
    boolMatListProd (List.replicate k (boolMatOne s)) = boolMatOne s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, boolMatListProd, ih, boolMatMul_one_left]

/-- `k`-th Boolean matrix power `A^k`. -/
@[expose] def boolMatPow {s : ℕ} (A : Fin s → Fin s → Bool) : ℕ → (Fin s → Fin s → Bool)
  | 0 => boolMatOne s
  | k + 1 => boolMatMul A (boolMatPow A k)

theorem boolMatPow_eq_listProd {s : ℕ} (A : Fin s → Fin s → Bool) (k : ℕ) :
    boolMatPow A k = boolMatListProd (List.replicate k A) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [boolMatPow, List.replicate_succ, boolMatListProd, ih]

theorem boolMatPow_eq_listProd_padded {s L k : ℕ} (hk : k ≤ 2 ^ L) (A : Fin s → Fin s → Bool) :
    boolMatListProd (List.ofFn fun q : Fin (2 ^ L) =>
      if q.val < k then A else boolMatOne s) = boolMatPow A k := by
  have hsplit : List.ofFn (fun q : Fin (2 ^ L) => if q.val < k then A else boolMatOne s) =
      List.replicate k A ++ List.replicate (2 ^ L - k) (boolMatOne s) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_append]
    by_cases hi : i < k <;> simp [hi]
  rw [hsplit, boolMatListProd_append, boolMatListProd_replicate_one, boolMatMul_one_right,
    boolMatPow_eq_listProd]

/-- Walk-length characterization of `boolMatPow`: `boolMatPow A k i j = true` iff there exists a
`k`-step path in `A` from `i` to `j`. -/
theorem boolMatPow_eq_true_iff {s : ℕ} (A : Fin s → Fin s → Bool) (k : ℕ) (i j : Fin s) :
    boolMatPow A k i j = true ↔
      ∃ f : Fin (k + 1) → Fin s, f 0 = i ∧ f (Fin.last k) = j ∧
        ∀ t : Fin k, A (f t.castSucc) (f t.succ) = true := by
  induction k generalizing i with
  | zero =>
    simp only [boolMatPow, boolMatOne, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨fun _ => i, rfl, rfl, fun t => Fin.elim0 t⟩
    · rintro ⟨f, h0, h1, _⟩; exact h0.symm.trans h1
  | succ k ih =>
    simp only [boolMatPow, boolMatMul, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl, hpow⟩
      obtain ⟨f, hf0, hfL, hstep⟩ := (ih l).mp hpow
      refine ⟨Fin.cons i f, rfl, ?_, fun t => ?_⟩
      · simpa using hfL
      · refine Fin.cases ?_ (fun t' => ?_) t
        · simpa [hf0] using hl
        · simpa using hstep t'
    · rintro ⟨f, hf0, hfL, hstep⟩
      refine ⟨f 1, ?_, (ih (f 1)).mpr ⟨fun t => f t.succ, rfl, ?_, fun t => ?_⟩⟩
      · have h0 := hstep ⟨0, Nat.succ_pos k⟩
        simpa [hf0] using h0
      · simpa using hfL
      · exact hstep t.succ

/-- Pairwise halving map for a bank of `2^L` Boolean matrices. -/
@[expose] def boolHalveBank {s L : ℕ} (M : Fin (2 ^ L) → Fin s → Fin s → Bool) :
    Fin (2 ^ L) → Fin s → Fin s → Bool :=
  fun q =>
    if h : 2 * q.val + 1 < 2 ^ L then
      boolMatMul (M ⟨2 * q.val, by omega⟩) (M ⟨2 * q.val + 1, h⟩)
    else boolMatOne s

private theorem boolMatListProd_halveBank {s L : ℕ} (hL : 0 < L)
    (M : Fin (2 ^ L) → Fin s → Fin s → Bool) :
    boolMatListProd (List.ofFn (boolHalveBank M)) = boolMatListProd (List.ofFn M) := by
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, pow_succ']
  have hgen : ∀ (k : ℕ) (f : Fin (2 * k) → Fin s → Fin s → Bool),
      boolMatListProd (List.ofFn (fun i : Fin k =>
        boolMatMul (f ⟨2 * i.val, by omega⟩) (f ⟨2 * i.val + 1, by omega⟩))) =
        boolMatListProd (List.ofFn f) := by
    intro k
    induction k with
    | zero => intro f; simp [boolMatListProd]
    | succ k ih =>
      intro f
      rw [List.ofFn_succ, boolMatListProd]
      let g : Fin (2 * k) → Fin s → Fin s → Bool := fun j => f ⟨j.val + 2, by omega⟩
      have hlist : List.ofFn f = f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ :: List.ofFn g := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        cases i with
        | zero => simp
        | succ i' =>
          cases i' with
          | zero => simp
          | succ i'' => simp [g]
      have hsplit : boolMatListProd (List.ofFn f) =
          boolMatMul (boolMatMul (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
            (boolMatListProd (List.ofFn g)) := by
        rw [hlist, boolMatListProd, boolMatListProd, boolMatMul_assoc]
      rw [hsplit]
      congr 1
      have htail : (fun i : Fin k =>
          boolMatMul (f ⟨2 * i.succ.val, by omega⟩) (f ⟨2 * i.succ.val + 1, by omega⟩)) =
          (fun i : Fin k =>
            boolMatMul (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩)) := by
        funext i; dsimp [g]; congr 2
      rw [htail]
      exact ih g
  have h1 : boolMatListProd (List.ofFn (boolHalveBank M)) =
      boolMatListProd (List.ofFn (fun i : Fin (2 ^ (L - 1)) =>
        boolMatMul (M ⟨2 * i.val, by omega⟩) (M ⟨2 * i.val + 1, by omega⟩))) := by
    have hsplit : List.ofFn (boolHalveBank M) =
        List.ofFn (fun i : Fin (2 ^ (L - 1)) =>
          boolMatMul (M ⟨2 * i.val, by omega⟩) (M ⟨2 * i.val + 1, by omega⟩)) ++
        List.replicate (2 ^ (L - 1)) (boolMatOne s) := by
      refine List.ext_getElem (by simp [h2L]; omega) fun i h1 h2 => ?_
      rw [List.getElem_ofFn, List.getElem_append]
      by_cases hi : i < 2 ^ (L - 1)
      · simp [hi, boolHalveBank, show 2 * i + 1 < 2 ^ L by omega]
      · simp [hi, boolHalveBank, show ¬ 2 * i + 1 < 2 ^ L by omega]
    rw [hsplit, boolMatListProd_append, boolMatListProd_replicate_one, boolMatMul_one_right]
  rw [h1]
  let f : Fin (2 * 2 ^ (L - 1)) → Fin s → Fin s → Bool := fun i => M ⟨i.val, by omega⟩
  have hM : List.ofFn M = List.ofFn f :=
    List.ext_getElem (by simp [h2L]) fun i h1 h2 => by simp [f]
  rw [hM]
  exact hgen (2 ^ (L - 1)) f

private theorem boolHalveBank_iter_eq_one_of_ge {s L : ℕ}
    (M : Fin (2 ^ L) → Fin s → Fin s → Bool) :
    ∀ t (q : Fin (2 ^ L)), 2 ^ (L - t) ≤ q.val → boolHalveBank^[t] M q = boolMatOne s := by
  intro t
  induction t with
  | zero => intro q hq; have := q.isLt; simp at hq; omega
  | succ t ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    by_cases hlt : 2 * q.val + 1 < 2 ^ L
    · simp only [boolHalveBank, hlt, ↓reduceDIte]
      have hge1 : 2 ^ (L - t) ≤ 2 * q.val := by
        by_cases hLt : t < L
        · rw [show L - t = (L - (t + 1)) + 1 by omega, pow_succ']; omega
        · rw [show L - t = 0 by omega, pow_zero]
          rw [show L - (t + 1) = 0 by omega, pow_zero] at hq; omega
      rw [ih ⟨2 * q.val, by omega⟩ hge1, ih ⟨2 * q.val + 1, hlt⟩ (hge1.trans (Nat.le_succ _)),
        boolMatMul_one_left]
    · simp [boolHalveBank, hlt]

theorem boolHalveBank_iter_zero {s L : ℕ} (M : Fin (2 ^ L) → Fin s → Fin s → Bool) :
    boolHalveBank^[L] M ⟨0, by positivity⟩ = boolMatListProd (List.ofFn M) := by
  have hprod : ∀ t ≤ L,
      boolMatListProd (List.ofFn (boolHalveBank^[t] M)) = boolMatListProd (List.ofFn M) := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', boolMatListProd_halveBank (by omega), ih (by omega)]
  have htail : ∀ q : Fin (2 ^ L), q.val ≠ 0 → boolHalveBank^[L] M q = boolMatOne s := fun q hq =>
    boolHalveBank_iter_eq_one_of_ge M L q (by simp; omega)
  have hsplit : List.ofFn (boolHalveBank^[L] M) =
      boolHalveBank^[L] M ⟨0, by positivity⟩ :: List.replicate (2 ^ L - 1) (boolMatOne s) := by
    have hpos : 0 < 2 ^ L := by positivity
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' + 1 < 2 ^ L := by simpa [List.length_ofFn] using h1
      simp [htail ⟨i' + 1, hi'⟩ (Nat.succ_ne_zero i')]
  rw [← hprod L le_rfl, hsplit, boolMatListProd, boolMatListProd_replicate_one,
    boolMatMul_one_right]

/-! ### 2. 2-Layer Boolean Matrix-Multiply Block (`boolStepBlock`, `boolImmBlock`) -/

/-- Wire index for Boolean matrix bank entry `(q, i, j)`. -/
@[expose] def boolMatWire (s q i j : ℕ) : ℕ := (q * s + i) * s + j

theorem boolMatWire_eq (s q i j : ℕ) : boolMatWire s q i j = (q * s + i) * s + j := rfl

/-- Layer-1 wire index for Boolean product bit `P[q, i, j, l] = M[2q, i, l] ∧ M[2q+1, l, j]`. -/
@[expose] def boolProdWire (s q i j l : ℕ) : ℕ := ((q * s + i) * s + j) * s + l

/-- Wire capacity for `boolImmBlock s L`. -/
@[expose] def boolImmWidth (s L : ℕ) : ℕ := 2 ^ L * (s + 1) ^ 3 + 1

theorem boolImmWidth_eq (s L : ℕ) : boolImmWidth s L = 2 ^ L * (s + 1) ^ 3 + 1 := rfl

theorem boolMatWire_lt {s L q i j : ℕ} (hq : q < 2 ^ L) (hi : i < s) (hj : j < s) :
    boolMatWire s q i j < boolImmWidth s L := by
  unfold boolMatWire boolImmWidth
  have h1 : q * s + i < 2 ^ L * s := by nlinarith
  have h2 : (q * s + i) * s + j < 2 ^ L * (s * s) := by nlinarith
  have h3 : 2 ^ L * (s * s) ≤ 2 ^ L * (s + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
  omega

theorem boolProdWire_lt {s L q i j l : ℕ} (hq : q < 2 ^ L) (hi : i < s) (hj : j < s)
    (hl : l < s) : boolProdWire s q i j l < boolImmWidth s L := by
  unfold boolProdWire boolImmWidth
  have h1 : q * s + i < 2 ^ L * s := by nlinarith
  have h2 : (q * s + i) * s + j < 2 ^ L * s * s := by nlinarith
  have h3 : ((q * s + i) * s + j) * s + l < 2 ^ L * (s * s * s) := by nlinarith
  have h4 : 2 ^ L * (s * s * s) ≤ 2 ^ L * (s + 1) ^ 3 := Nat.mul_le_mul_left _ (by nlinarith)
  omega

/-- Encoding predicate for a bank of `K` Boolean `s × s` matrices on wire vector `x`. -/
@[expose] def EncodesBoolBank {K s W : ℕ} (M : Fin K → Fin s → Fin s → Bool)
    (x : Fin W → Bool) : Prop :=
  ∀ (q : Fin K) (i j : Fin s) (h : boolMatWire s q.val i.val j.val < W),
    x ⟨boolMatWire s q.val i.val j.val, h⟩ = M q i j

/-- Closed-form wire weights for the 2-layer Boolean matrix-multiply halving step. -/
@[expose] def boolStepWW (s L ℓ dst src : ℕ) : ℕ :=
  let half := 2 ^ (L - 1)
  if s = 0 ∨ L = 0 then 0
  else if ℓ = 0 then
    let l := dst % s; let r1 := dst / s; let j := r1 % s; let r2 := r1 / s
    let i := r2 % s; let q := r2 / s
    if q < half then
      (if src = boolMatWire s (2 * q) i l then 1 else 0) +
      (if src = boolMatWire s (2 * q + 1) l j then 1 else 0)
    else 0
  else if ℓ = 1 then
    let j := dst % s; let r1 := dst / s; let i := r1 % s; let q := r1 / s
    let l := src % s; let s1 := src / s; let j' := s1 % s; let s2 := s1 / s
    let i' := s2 % s; let q' := s2 / s
    if q < half ∧ q' = q ∧ i' = i ∧ j' = j ∧ l < s ∧ src = boolProdWire s q i j l then 1
    else 0
  else 0

/-- Closed-form thresholds for the 2-layer Boolean matrix-multiply halving step. -/
@[expose] def boolStepTh (s L ℓ dst : ℕ) : ℕ :=
  let half := 2 ^ (L - 1)
  if s = 0 ∨ L = 0 then 1
  else if ℓ = 0 then 2
  else if ℓ = 1 then
    let j := dst % s; let r1 := dst / s; let i := r1 % s; let q := r1 / s
    if q < half then 1
    else if q < 2 ^ L then if i = j then 0 else 1
    else 1
  else 1

theorem boolStepWW_sum_le (s L : ℕ) (ℓ : Fin 2) (dst : Fin (boolImmWidth s L)) :
    ∑ src : Fin (boolImmWidth s L), boolStepWW s L ℓ.val dst.val src.val ≤ s + 2 := by
  by_cases hdeg : s = 0 ∨ L = 0
  · simp only [boolStepWW, hdeg, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
  push Not at hdeg
  obtain ⟨hs0, hL0⟩ := hdeg
  have hnd : ¬ (s = 0 ∨ L = 0) := by omega
  rcases ℓ with ⟨_ | _ | _, hℓ⟩
  · simp only [boolStepWW, hnd, ↓reduceIte]
    split_ifs with hq
    · calc ∑ src : Fin (boolImmWidth s L),
            ((if src.val = _ then 1 else 0) + (if src.val = _ then 1 else 0))
          = (∑ src : Fin (boolImmWidth s L), if src.val = _ then 1 else 0) +
            (∑ src : Fin (boolImmWidth s L), if src.val = _ then 1 else 0) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := Nat.add_le_add
            (by rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb =>
              Fin.ext (by simp at ha hb; omega))
            (by rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb =>
              Fin.ext (by simp at ha hb; omega))
        _ ≤ s + 2 := by omega
    · simp
  · simp only [boolStepWW, hnd, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    set j := dst.val % s; set i := (dst.val / s) % s; set q := dst.val / s / s
    by_cases hq : q < 2 ^ (L - 1)
    · have hS : (Finset.univ.filter fun src : Fin (boolImmWidth s L) =>
          q < 2 ^ (L - 1) ∧ src.val / s / s / s = q ∧ src.val / s / s % s = i ∧
            src.val / s % s = j ∧ src.val % s < s ∧
            src.val = boolProdWire s q i j (src.val % s)).card ≤ s := by
        let f : Fin s → ℕ := fun l => boolProdWire s q i j l.val
        have hsub : (Finset.univ.filter fun src : Fin (boolImmWidth s L) =>
            q < 2 ^ (L - 1) ∧ src.val / s / s / s = q ∧ src.val / s / s % s = i ∧
              src.val / s % s = j ∧ src.val % s < s ∧
              src.val = boolProdWire s q i j (src.val % s)).image Fin.val ⊆
            Finset.univ.image f := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨src, hc, rfl⟩ := hx
          exact ⟨⟨src.val % s, hc.2.2.2.2.1⟩, hc.2.2.2.2.2.symm⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      rw [Finset.sum_boole, Nat.cast_id]
      exact hS.trans (by omega)
    · simp [hq]
  · omega

/-- 2-layer Boolean matrix-multiply halving block. -/
@[expose] def boolStepBlock (s L : ℕ) : LayeredBlock (boolImmWidth s L) where
  depth := 2
  wireWeight ℓ dst src := boolStepWW s L ℓ.val dst.val src.val
  thresh ℓ dst := boolStepTh s L ℓ.val dst.val
  neg _ _ := false
  fanInBound := s + 2
  fanIn_le := boolStepWW_sum_le s L

theorem boolStepBlock_depth (s L : ℕ) : (boolStepBlock s L).depth = 2 := rfl

theorem boolStepBlock_fanInBound (s L : ℕ) : (boolStepBlock s L).fanInBound = s + 2 := rfl

theorem boolStepBlock_wireWeight (s L : ℕ) (ℓ : Fin 2) (dst src : Fin (boolImmWidth s L)) :
    (boolStepBlock s L).wireWeight ℓ dst src = boolStepWW s L ℓ.val dst.val src.val := rfl

theorem boolStepBlock_thresh (s L : ℕ) (ℓ : Fin 2) (dst : Fin (boolImmWidth s L)) :
    (boolStepBlock s L).thresh ℓ dst = boolStepTh s L ℓ.val dst.val := rfl

theorem boolStepBlock_neg (s L : ℕ) (ℓ : Fin 2) (dst : Fin (boolImmWidth s L)) :
    (boolStepBlock s L).neg ℓ dst = false := rfl

/-- Binary-tree Boolean iterated matrix multiplication block (`2 * L` layers). -/
@[expose] def boolImmBlock (s L : ℕ) : LayeredBlock (boolImmWidth s L) :=
  (boolStepBlock s L).iter L

theorem boolImmBlock_eq (s L : ℕ) : boolImmBlock s L = (boolStepBlock s L).iter L := rfl

theorem boolImmBlock_depth_eq (s L : ℕ) : (boolImmBlock s L).depth = L * 2 := rfl

theorem boolImmBlock_wireWeight (s L : ℕ) (ℓ : Fin (boolImmBlock s L).depth)
    (dst src : Fin (boolImmWidth s L)) :
    (boolImmBlock s L).wireWeight ℓ dst src = boolStepWW s L (ℓ.val % 2) dst.val src.val := rfl

theorem boolImmBlock_thresh (s L : ℕ) (ℓ : Fin (boolImmBlock s L).depth)
    (dst : Fin (boolImmWidth s L)) :
    (boolImmBlock s L).thresh ℓ dst = boolStepTh s L (ℓ.val % 2) dst.val := rfl

theorem boolImmBlock_neg (s L : ℕ) (ℓ : Fin (boolImmBlock s L).depth)
    (dst : Fin (boolImmWidth s L)) :
    (boolImmBlock s L).neg ℓ dst = false := rfl

private theorem boolMatWire_decode {s q i j : ℕ} (hi : i < s) (hj : j < s) :
    let w := boolMatWire s q i j
    w % s = j ∧ (w / s) % s = i ∧ w / s / s = q := by
  have hs : 0 < s := by omega
  have d0 : boolMatWire s q i j % s = j := mul_add_mod_right hj
  have q0 : boolMatWire s q i j / s = q * s + i := mul_add_div_right hs hj
  have d1 : (boolMatWire s q i j / s) % s = i := by rw [q0]; exact mul_add_mod_right hi
  have q1 : boolMatWire s q i j / s / s = q := by rw [q0]; exact mul_add_div_right hs hi
  exact ⟨d0, d1, q1⟩

private theorem boolProdWire_decode {s q i j l : ℕ} (hi : i < s) (hj : j < s) (hl : l < s) :
    let w := boolProdWire s q i j l
    w % s = l ∧ (w / s) % s = j ∧ (w / s / s) % s = i ∧ w / s / s / s = q := by
  have hs : 0 < s := by omega
  have d0 : boolProdWire s q i j l % s = l := mul_add_mod_right hl
  have q0 : boolProdWire s q i j l / s = boolMatWire s q i j := mul_add_div_right hs hl
  obtain ⟨m0, m1, m2⟩ := boolMatWire_decode (q := q) hi hj
  exact ⟨d0, by rw [q0]; exact m0, by rw [q0]; exact m1, by rw [q0]; exact m2⟩

theorem boolStepBlock_encodes {s L : ℕ} (hs : 0 < s) (hL : 0 < L)
    (M : Fin (2 ^ L) → Fin s → Fin s → Bool) (x : Fin (boolImmWidth s L) → Bool)
    (hx : EncodesBoolBank M x) :
    EncodesBoolBank (boolHalveBank M) ((boolStepBlock s L).eval x) := by
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, pow_succ']
  have hnotdeg : ¬ (s = 0 ∨ L = 0) := by omega
  let B := boolStepBlock s L
  have hL1 : ∀ (q : Fin (2 ^ (L - 1))) (i j l : Fin s),
      let w : Fin (boolImmWidth s L) := ⟨boolProdWire s q.val i.val j.val l.val,
        boolProdWire_lt (lt_of_lt_of_le q.isLt (by omega)) i.isLt j.isLt l.isLt⟩
      B.evalLayer x 1 w = (M ⟨2 * q.val, by omega⟩ i l && M ⟨2 * q.val + 1, by omega⟩ l j) := by
    intro q i j l
    dsimp only
    obtain ⟨d0, d1, d2, d3⟩ := boolProdWire_decode (q := q.val) i.isLt j.isLt l.isLt
    rw [LayeredBlock.evalLayer_succ B x (by dsimp [B, boolStepBlock]; omega)]
    dsimp only [B, boolStepBlock]
    simp only [boolStepTh, boolStepWW, hnotdeg, ↓reduceIte, Bool.false_xor]
    rw [d0, d1, d2, d3]
    simp only [q.isLt, ↓reduceIte]
    let wA : Fin (boolImmWidth s L) := ⟨boolMatWire s (2 * q.val) i.val l.val,
      boolMatWire_lt (by omega) i.isLt l.isLt⟩
    let wB : Fin (boolImmWidth s L) := ⟨boolMatWire s (2 * q.val + 1) l.val j.val,
      boolMatWire_lt (by omega) l.isLt j.isLt⟩
    have hsum : (∑ src : Fin (boolImmWidth s L),
        ((if src.val = wA.val then 1 else 0) + (if src.val = wB.val then 1 else 0)) *
          (x src).toNat) = (x wA).toNat + (x wB).toNat := by
      simp_rw [Nat.add_mul]; rw [Finset.sum_add_distrib]
      have hA : (∑ src : Fin (boolImmWidth s L),
          (if src.val = wA.val then 1 else 0) * (x src).toNat) = (x wA).toNat := by
        rw [Finset.sum_eq_single wA]; · simp
        · intro src _ hne; simp [show src.val ≠ wA.val from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ wA) h
      have hB : (∑ src : Fin (boolImmWidth s L),
          (if src.val = wB.val then 1 else 0) * (x src).toNat) = (x wB).toNat := by
        rw [Finset.sum_eq_single wB]; · simp
        · intro src _ hne; simp [show src.val ≠ wB.val from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ wB) h
      rw [hA, hB]
    rw [LayeredBlock.evalLayer_zero, hsum, hx ⟨2 * q.val, by omega⟩ i l wA.isLt,
      hx ⟨2 * q.val + 1, by omega⟩ l j wB.isLt]
    cases M ⟨2 * q.val, by omega⟩ i l <;> cases M ⟨2 * q.val + 1, by omega⟩ l j <;> decide
  intro q i j hw
  obtain ⟨m0, m1, m2⟩ := boolMatWire_decode (q := q.val) i.isLt j.isLt
  change B.evalLayer x (1 + 1) ⟨boolMatWire s q.val i.val j.val, hw⟩ = _
  rw [LayeredBlock.evalLayer_succ B x (by dsimp [B, boolStepBlock]; omega)]
  change (false ^^ decide (boolStepTh s L 1 (boolMatWire s q.val i.val j.val) ≤
    ∑ src : Fin (boolImmWidth s L),
      boolStepWW s L 1 (boolMatWire s q.val i.val j.val) src.val *
        (B.evalLayer x 1 src).toNat)) = _
  simp only [boolStepTh, boolStepWW, hnotdeg, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Bool.false_xor]
  rw [m0, m1, m2]
  by_cases hq : q.val < 2 ^ (L - 1)
  · simp only [hq, true_and, ↓reduceIte]
    have hlt2 : 2 * q.val + 1 < 2 ^ L := by omega
    simp only [boolHalveBank, hlt2, ↓reduceDIte, boolMatMul]
    apply decide_eq_decide.mpr
    constructor
    · intro hge
      have hpos : 0 < ∑ src : Fin (boolImmWidth s L),
          (if src.val / s / s / s = q.val ∧ src.val / s / s % s = i.val ∧
              src.val / s % s = j.val ∧ src.val % s < s ∧
              src.val = boolProdWire s q.val i.val j.val (src.val % s) then 1 else 0) *
            (B.evalLayer x 1 src).toNat := by omega
      obtain ⟨src, _, hsrc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hc : src.val / s / s / s = q.val ∧ src.val / s / s % s = i.val ∧
          src.val / s % s = j.val ∧ src.val % s < s ∧
          src.val = boolProdWire s q.val i.val j.val (src.val % s) := by
        by_contra h; simp [h] at hsrc
      let l : Fin s := ⟨src.val % s, hc.2.2.2.1⟩
      have hsrc_eq : src = ⟨boolProdWire s q.val i.val j.val l.val,
          boolProdWire_lt (lt_of_lt_of_le hq (by omega)) i.isLt j.isLt l.isLt⟩ :=
        Fin.ext hc.2.2.2.2
      have hbit : B.evalLayer x 1 src = true := by
        by_contra hf; have hfl := Bool.eq_false_iff.mpr hf; simp [hfl] at hsrc
      rw [hsrc_eq, hL1 ⟨q.val, hq⟩ i j l] at hbit
      simp only [Bool.and_eq_true] at hbit
      exact ⟨l, hbit.1, hbit.2⟩
    · rintro ⟨l, h1, h2⟩
      let w : Fin (boolImmWidth s L) := ⟨boolProdWire s q.val i.val j.val l.val,
        boolProdWire_lt (lt_of_lt_of_le hq (by omega)) i.isLt j.isLt l.isLt⟩
      have hterm : 1 ≤ (if w.val / s / s / s = q.val ∧ w.val / s / s % s = i.val ∧
          w.val / s % s = j.val ∧ w.val % s < s ∧
          w.val = boolProdWire s q.val i.val j.val (w.val % s) then 1 else 0) *
          (B.evalLayer x 1 w).toNat := by
        obtain ⟨d0, d1, d2, d3⟩ := boolProdWire_decode (q := q.val) i.isLt j.isLt l.isLt
        dsimp only [w] at d0 d1 d2 d3 ⊢
        rw [d0, d1, d2, d3]
        have hbit := hL1 ⟨q.val, hq⟩ i j l
        dsimp only at hbit
        simp [l.isLt, hbit, h1, h2]
      exact hterm.trans (Finset.single_le_sum
        (f := fun src : Fin (boolImmWidth s L) =>
          (if src.val / s / s / s = q.val ∧ src.val / s / s % s = i.val ∧
              src.val / s % s = j.val ∧ src.val % s < s ∧
              src.val = boolProdWire s q.val i.val j.val (src.val % s) then 1 else 0) *
            (B.evalLayer x 1 src).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
  · simp only [hq, q.isLt, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have hnot2 : ¬ 2 * q.val + 1 < 2 ^ L := by omega
    simp only [boolHalveBank, hnot2, ↓reduceDIte, boolMatOne]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]

/-- **Binary-tree Boolean Iterated Matrix Multiplication Correctness**:
after `2 * L` threshold layers, slot `0` of `(boolImmBlock s L).eval x` equals
`boolMatListProd (List.ofFn M)`. -/
theorem boolImmBlock_eval_prod {s L : ℕ} (hs : 0 < s)
    (M : Fin (2 ^ L) → Fin s → Fin s → Bool) (x : Fin (boolImmWidth s L) → Bool)
    (hx : EncodesBoolBank M x) (i j : Fin s) :
    (boolImmBlock s L).eval x
      ⟨boolMatWire s 0 i.val j.val, boolMatWire_lt (by positivity) i.isLt j.isLt⟩ =
      boolMatListProd (List.ofFn M) i j := by
  unfold boolImmBlock
  rw [LayeredBlock.eval_iter]
  by_cases hL : L = 0
  · subst hL
    simp only [Function.iterate_zero, id_eq]
    have hprod : boolMatListProd (List.ofFn M) = M ⟨0, by simp⟩ := by
      have : List.ofFn M = [M ⟨0, by simp⟩] :=
        List.ext_getElem (by simp) fun k hk _ => by
          have hk0 : k = 0 := by simpa [List.length_ofFn] using hk
          subst hk0; simp
      rw [this, boolMatListProd, boolMatListProd, boolMatMul_one_right]
    rw [hprod]
    exact hx ⟨0, by simp⟩ i j _
  · have hstep : ∀ t, EncodesBoolBank (boolHalveBank^[t] M) ((boolStepBlock s L).eval^[t] x) := by
      intro t
      induction t with
      | zero => exact hx
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact boolStepBlock_encodes hs (Nat.pos_of_ne_zero hL) _ _ ih
    have hres := hstep L ⟨0, by positivity⟩ i j (boolMatWire_lt (by positivity) i.isLt j.isLt)
    rw [boolHalveBank_iter_zero] at hres
    exact hres

end BoolIMM

/-! ### 3. Logspace Uniformity (`ComputableInSpace`) for `boolStepWW`/`Th` -/

section BoolIMMUniform

open Turing.MultiTapeTM.ComputableInSpace

theorem budget_boolStepWW {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {s L ℓ dst src : α → ℕ}
    (hs : ComputableInSpace s encIn encNat Bs) (hL : ComputableInSpace L encIn encNat Bs)
    (hLB : L ≼ Bs) (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hdst : ComputableInSpace dst encIn encNat Bs)
    (hsrc : ComputableInSpace src encIn encNat Bs) :
    ComputableInSpace (fun x => boolStepWW (s x) (L x) (ℓ x) (dst x) (src x)) encIn encNat Bs := by
  have hhalf := budget_twoPow (budget_natPred hL) (by
    obtain ⟨c, hc⟩ := hLB; exact ⟨c, fun x => (Nat.sub_le _ 1).trans (hc x)⟩)
  have hdeg := budget_boolOr (budget_natIsZero hs) (budget_natIsZero hL)
  have hl := budget_natMod hdst hs; have hr1 := budget_natDiv hdst hs
  have hj := budget_natMod hr1 hs; have hr2 := budget_natDiv hr1 hs
  have hi := budget_natMod hr2 hs; have hq := budget_natDiv hr2 hs
  have hA := budget_natAdd
    (budget_natMul (budget_natAdd (budget_natMul (budget_natMul (budget_const 2) hq) hs) hi) hs) hl
  have hB := budget_natAdd
    (budget_natMul
      (budget_natAdd (budget_natMul (budget_natSucc (budget_natMul (budget_const 2) hq)) hs) hl)
      hs) hj
  have hbr0 := budget_ite (budget_natLt hq hhalf)
    (budget_natAdd
      (budget_ite (budget_natEq hsrc hA) (budget_const 1) (budget_const 0))
      (budget_ite (budget_natEq hsrc hB) (budget_const 1) (budget_const 0)))
    (budget_const 0)
  have h1j := budget_natMod hdst hs; have h1r1 := budget_natDiv hdst hs
  have h1i := budget_natMod h1r1 hs; have h1q := budget_natDiv h1r1 hs
  have h1l := budget_natMod hsrc hs; have h1s1 := budget_natDiv hsrc hs
  have h1j' := budget_natMod h1s1 hs; have h1s2 := budget_natDiv h1s1 hs
  have h1i' := budget_natMod h1s2 hs; have h1q' := budget_natDiv h1s2 hs
  have hprodW := budget_natAdd
    (budget_natMul (budget_natAdd (budget_natMul (budget_natAdd (budget_natMul h1q hs) h1i) hs)
      h1j) hs) h1l
  have h1cond := budget_boolAnd (budget_natLt h1q hhalf)
    (budget_boolAnd (budget_natEq h1q' h1q)
      (budget_boolAnd (budget_natEq h1i' h1i)
        (budget_boolAnd (budget_natEq h1j' h1j)
          (budget_boolAnd (budget_natLt h1l hs) (budget_natEq hsrc hprodW)))))
  have hbr1 := budget_ite h1cond (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
  have hfull := budget_ite hdeg (budget_const 0)
    (budget_ite (budget_natIsZero hℓ) hbr0
      (budget_ite (budget_natEq hℓ (budget_const 1)) hbr1 (budget_const 0)))
  refine hfull.of_enc_eq fun x => congrArg encNat ?_
  unfold boolStepWW boolMatWire boolProdWire
  by_cases hd : s x = 0 ∨ L x = 0
  · have hdt : (decide (s x = 0) || decide (L x = 0)) = true := by
      rcases hd with h | h <;> simp [h]
    simp [hd, hdt]
  · have hdf : (decide (s x = 0) || decide (L x = 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hd, hdf, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ℓ x = 0
    · simp only [h0, decide_true, ↓reduceIte, decide_eq_true_eq]
    · by_cases h1 : ℓ x = 1
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      · simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]

theorem budget_boolStepTh {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {s L ℓ dst : α → ℕ}
    (hs : ComputableInSpace s encIn encNat Bs) (hL : ComputableInSpace L encIn encNat Bs)
    (hLB : L ≼ Bs) (hℓ : ComputableInSpace ℓ encIn encNat Bs)
    (hdst : ComputableInSpace dst encIn encNat Bs) :
    ComputableInSpace (fun x => boolStepTh (s x) (L x) (ℓ x) (dst x)) encIn encNat Bs := by
  have h2L := budget_twoPow hL hLB
  have hhalf := budget_twoPow (budget_natPred hL) (by
    obtain ⟨c, hc⟩ := hLB; exact ⟨c, fun x => (Nat.sub_le _ 1).trans (hc x)⟩)
  have hdeg := budget_boolOr (budget_natIsZero hs) (budget_natIsZero hL)
  have hj := budget_natMod hdst hs; have hr1 := budget_natDiv hdst hs
  have hi := budget_natMod hr1 hs; have hq := budget_natDiv hr1 hs
  have hbr1 := budget_ite (budget_natLt hq hhalf) (budget_const (encB := encNat) 1)
    (budget_ite (budget_natLt hq h2L)
      (budget_ite (budget_natEq hi hj) (budget_const (encB := encNat) 0)
        (budget_const (encB := encNat) 1))
      (budget_const (encB := encNat) 1))
  have hfull := budget_ite hdeg (budget_const 1)
    (budget_ite (budget_natIsZero hℓ) (budget_const 2)
      (budget_ite (budget_natEq hℓ (budget_const 1)) hbr1 (budget_const 1)))
  refine hfull.of_enc_eq fun x => congrArg encNat ?_
  unfold boolStepTh
  by_cases hd : s x = 0 ∨ L x = 0
  · have hdt : (decide (s x = 0) || decide (L x = 0)) = true := by
      rcases hd with h | h <;> simp [h]
    simp [hd, hdt]
  · have hdf : (decide (s x = 0) || decide (L x = 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hd, hdf, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : ℓ x = 0
    · simp only [h0, decide_true, ↓reduceIte]
    · by_cases h1 : ℓ x = 1
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hq1 : dst x / s x / s x < 2 ^ (L x - 1)
        · simp only [hq1, decide_true, ↓reduceIte]
        · simp only [hq1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hq2 : dst x / s x / s x < 2 ^ L x
          · simp only [hq2, decide_true, ↓reduceIte]
            by_cases hij : dst x / s x % s x = dst x % s x <;>
              simp only [hij, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
          · simp only [hq2, decide_false, Bool.false_eq_true, ↓reduceIte]
      · simp only [h0, h1, decide_false, Bool.false_eq_true, ↓reduceIte]

end BoolIMMUniform

end Papers.arxiv_2512_09374
