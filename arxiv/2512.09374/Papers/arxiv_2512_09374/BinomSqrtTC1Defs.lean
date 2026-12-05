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
# Logspace-Uniform `TC¹` Block for Pfaffian Coefficient Zero-Testing via Binomial Square Root

Given one-hot coefficients modulo prime `p > 2 * D` of `P(y) = f(y)^2` up to degree `3 * D`,
computes `decide (f.coeff k ≠ 0)` for every `k ≤ D` in a logspace-uniform `LayeredBlock`
(`binomSqrtBlock`, `binomSqrtUniformBlock`) of depth `4 * (Nat.log2 (D + 1) + 1) + 9`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Polynomial Matrix

/-! ### 1. Wire Layout and Algebraic Exactness Lemma -/

section SqrtLayout

/-- Logarithmic halving depth `L = Nat.log2 (D + 1) + 1` (satisfies `D + 1 < 2^L`). -/
@[expose] def sqrtLog (D : ℕ) : ℕ := Nat.log2 (D + 1) + 1

theorem sqrtLog_eq (D : ℕ) : sqrtLog D = Nat.log2 (D + 1) + 1 := rfl

theorem lt_two_pow_sqrtLog (D : ℕ) : D + 1 < 2 ^ sqrtLog D := Nat.lt_log2_self

/-- Single-IMM width for `(D + 1) × (D + 1)` matrices over `ZMod p`. -/
abbrev sqrtWimm (p D : ℕ) : ℕ := immWidth p (D + 1) (sqrtLog D)

theorem sqrtWimm_eq (p D : ℕ) : sqrtWimm p D = immWidth p (D + 1) (sqrtLog D) := rfl

/-- Upper bound `(D + 1) * p + 1` on raw unreduced binomial sums. -/
@[expose] def sqrtMsum (p D : ℕ) : ℕ := (D + 1) * p + 1

theorem sqrtMsum_eq (p D : ℕ) : sqrtMsum p D = (D + 1) * p + 1 := rfl

/-- Input coefficient-vector width `(3 * D + 1) * p`. -/
@[expose] def sqrtWP (p D : ℕ) : ℕ := (3 * D + 1) * p

theorem sqrtWP_eq (p D : ℕ) : sqrtWP p D = (3 * D + 1) * p := rfl

/-- Total width `(D + 1) + (D + 1) * sqrtWimm p D` of `binomSqrtBlock p D`. -/
abbrev binomSqrtWidth (p D : ℕ) : ℕ := (D + 1) + (D + 1) * sqrtWimm p D

theorem binomSqrtWidth_eq (p D : ℕ) : binomSqrtWidth p D = (D + 1) + (D + 1) * sqrtWimm p D := rfl

/-- Encoding predicate for the first `3 * D + 1` coefficients of `P : (ZMod p)[X]` in one-hot. -/
@[expose] def EncodesPolyVec {p D W : ℕ} (P : (ZMod p)[X]) (x : Fin W → Bool) : Prop :=
  ∀ (m : Fin (3 * D + 1)) (c : Fin p) (h : m.val * p + c.val < W),
    x ⟨m.val * p + c.val, h⟩ = decide ((P.coeff m.val).val = c.val)

theorem sqrtWP_add_le_bank {p D : ℕ} (hp : 2 ≤ p) :
    sqrtWP p D + (3 * D + 1) ≤ (D + 1) * sqrtWimm p D := by
  unfold sqrtWP sqrtWimm; dsimp only [immWidth_eq]
  have hL : D + 1 < 2 ^ sqrtLog D := lt_two_pow_sqrtLog D
  have h1 : 3 * D + 1 ≤ (D + 2) ^ 3 := by
    rw [show (D + 2) ^ 3 = (D + 2) * (D + 2) * (D + 2) by ring]; nlinarith
  have h2 : p + 1 ≤ (p + 1) ^ 2 := by nlinarith
  have h3 : (3 * D + 1) * (p + 1) ≤ (D + 2) ^ 3 * (p + 1) ^ 2 := Nat.mul_le_mul h1 h2
  have h4 : 1 ≤ 2 * 2 ^ sqrtLog D := by omega
  have h5 : (D + 2) ^ 3 * (p + 1) ^ 2 ≤
      2 * 2 ^ sqrtLog D * (D + 2) ^ 3 * (p + 1) ^ 2 + 1 := by
    have := Nat.mul_le_mul_right ((D + 2) ^ 3 * (p + 1) ^ 2) h4
    rw [one_mul, ← Nat.mul_assoc] at this
    omega
  have h6 : (3 * D + 1) * (p + 1) ≤
      (D + 1) * (2 * 2 ^ sqrtLog D * (D + 2) ^ 3 * (p + 1) ^ 2 + 1) :=
    (h3.trans h5).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos D))
  nlinarith

theorem sqrtQuad_le_bank (p D : ℕ) :
    (D + 1) * p * (D + 1) * p ≤ (D + 1) * sqrtWimm p D := by
  unfold sqrtWimm; dsimp only [immWidth_eq]
  have h1 : D + 1 ≤ (D + 2) ^ 3 := by
    rw [show (D + 2) ^ 3 = (D + 2) * (D + 2) * (D + 2) by ring]; nlinarith
  have h2 : p * p ≤ (p + 1) ^ 2 := by nlinarith
  have h3 : (D + 1) * (p * p) ≤ (D + 2) ^ 3 * (p + 1) ^ 2 := Nat.mul_le_mul h1 h2
  have h4 : 1 ≤ 2 * 2 ^ sqrtLog D := by have := Nat.one_le_two_pow (n := sqrtLog D); omega
  have h5 : (D + 2) ^ 3 * (p + 1) ^ 2 ≤
      2 * 2 ^ sqrtLog D * (D + 2) ^ 3 * (p + 1) ^ 2 + 1 := by
    have := Nat.mul_le_mul_right ((D + 2) ^ 3 * (p + 1) ^ 2) h4
    rw [one_mul, ← Nat.mul_assoc] at this; omega
  have h6 := Nat.mul_le_mul_left (D + 1) (h3.trans h5)
  have hrew : (D + 1) * p * (D + 1) * p = (D + 1) * ((D + 1) * (p * p)) := by ring
  rw [hrew]; exact h6

theorem sqrtCmp_le_bank (p D : ℕ) :
    (D + 1) * sqrtMsum p D * 2 ≤ (D + 1) * sqrtWimm p D := by
  unfold sqrtMsum sqrtWimm; dsimp only [immWidth_eq]
  have h1 : (D + 1) * p + 1 ≤ (D + 2) ^ 3 * (p + 1) ^ 2 := by
    have ha : D + 2 ≤ (D + 2) ^ 3 := Nat.le_self_pow (by omega) _
    have hb : p + 1 ≤ (p + 1) ^ 2 := Nat.le_self_pow (by omega) _
    have hc : (D + 1) * p + 1 ≤ (D + 2) * (p + 1) := by nlinarith
    exact hc.trans (Nat.mul_le_mul ha hb)
  have h2 : 1 ≤ 2 ^ sqrtLog D := Nat.one_le_two_pow
  have h3 : 2 * ((D + 1) * p + 1) ≤ 2 * 2 ^ sqrtLog D * (D + 2) ^ 3 * (p + 1) ^ 2 + 1 := by
    have hm1 := Nat.mul_le_mul_left 2 h1
    have hm2 := Nat.mul_le_mul_right ((D + 2) ^ 3 * (p + 1) ^ 2) (Nat.mul_le_mul_left 2 h2)
    rw [mul_one] at hm2
    have hm3 : 2 * 2 ^ sqrtLog D * ((D + 2) ^ 3 * (p + 1) ^ 2) =
        2 * 2 ^ sqrtLog D * (D + 2) ^ 3 * (p + 1) ^ 2 := by ring
    rw [hm3] at hm2
    exact (hm1.trans hm2).trans (Nat.le_succ _)
  have h4 := Nat.mul_le_mul_left (D + 1) h3
  have hrew : (D + 1) * ((D + 1) * p + 1) * 2 = (D + 1) * (2 * ((D + 1) * p + 1)) := by ring
  rw [hrew]; exact h4

/-- Complete exactness of the minimum-even-degree binomial square-root test over `ZMod p`
(`p` prime, `2 * D < p`), including the case where `P` vanishes on all degrees `≤ 2 * D`. -/
theorem pfaffian_coeff_ne_zero_iff_exists_minEven {p D : ℕ} [Fact p.Prime] (hp : 2 * D < p)
    {f P : (ZMod p)[X]} (hsq : f ^ 2 = P) (k : ℕ) (hk : k ≤ D) :
    f.coeff k ≠ 0 ↔
      ∃ d0 ≤ k, (∀ m < 2 * d0, P.coeff m = 0) ∧ P.coeff (2 * d0) ≠ 0 ∧
        (binomSqrtPoly p D
          (∑ j ∈ Finset.Ico 1 (D + 1),
            C ((P.coeff (2 * d0))⁻¹ * P.coeff (2 * d0 + j)) * X ^ j)).coeff (k - d0) ≠ 0 := by
  have hf_zero_below : ∀ n : ℕ, (∀ m ≤ 2 * n, P.coeff m = 0) → ∀ j ≤ n, f.coeff j = 0 := by
    intro n hP j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hP2j : (f ^ 2).coeff (2 * j) = 0 := by rw [hsq]; exact hP (2 * j) (by omega)
      rw [sq, Polynomial.coeff_mul] at hP2j
      have hsing : ∑ x ∈ Finset.antidiagonal (2 * j), f.coeff x.1 * f.coeff x.2 =
          f.coeff j * f.coeff j := by
        rw [Finset.sum_eq_single (j, j)]
        · intro x hx hne
          have hsum : x.1 + x.2 = 2 * j := Finset.mem_antidiagonal.mp hx
          by_cases h1 : x.1 < j
          · rw [ih x.1 h1 (by omega), zero_mul]
          · have h2 : x.2 < j := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
            rw [ih x.2 h2 (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
      rw [hsing] at hP2j
      exact mul_self_eq_zero.mp hP2j
  constructor
  · intro hfk
    have hex : ∃ m ≤ 2 * D, P.coeff m ≠ 0 := by
      by_contra hall; push Not at hall
      exact hfk (hf_zero_below D hall k hk)
    have hex0 : ∃ m, P.coeff m ≠ 0 := by obtain ⟨m, _, hm⟩ := hex; exact ⟨m, hm⟩
    let m0 := Nat.find hex0
    have hm0_nz : P.coeff m0 ≠ 0 := Nat.find_spec hex0
    have hm0_min : ∀ m < m0, P.coeff m = 0 := fun m hm => by
      by_contra hne; exact Nat.find_min hex0 hm hne
    have hm0_le : m0 ≤ 2 * D := by
      obtain ⟨m, hm1, hm2⟩ := hex; exact (Nat.find_min' hex0 hm2).trans hm1
    have hm0_even : m0 % 2 = 0 := by
      by_contra hodd
      have h1 : m0 = 2 * (m0 / 2) + 1 := by omega
      have hbelow : ∀ j ≤ m0 / 2, f.coeff j = 0 :=
        hf_zero_below (m0 / 2) (fun m hm => hm0_min m (by omega))
      have hP0 : (f ^ 2).coeff m0 = 0 := by
        rw [sq, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsum : x.1 + x.2 = m0 := Finset.mem_antidiagonal.mp hx
        by_cases h1' : x.1 ≤ m0 / 2
        · rw [hbelow x.1 h1', zero_mul]
        · rw [hbelow x.2 (by omega), mul_zero]
      rw [hsq] at hP0; exact hm0_nz hP0
    let d0 := m0 / 2
    have h2d0 : 2 * d0 = m0 := by omega
    have hmin' : ∀ m < 2 * d0, P.coeff m = 0 := fun m hm => hm0_min m (by omega)
    have hc' : P.coeff (2 * d0) ≠ 0 := h2d0 ▸ hm0_nz
    obtain ⟨hlow, hiff⟩ := pfaffian_coeff_ne_zero_iff_binomSqrt hp hsq hmin' hc'
    have hdk : d0 ≤ k := by by_contra hlt; exact hfk (hlow k (by omega))
    exact ⟨d0, hdk, hmin', hc', (hiff k hk hdk).mp hfk⟩
  · rintro ⟨d0, hdk, hmin, hc, hsqrt⟩
    obtain ⟨_, hiff⟩ := pfaffian_coeff_ne_zero_iff_binomSqrt hp hsq hmin hc
    exact (hiff k hk hdk).mpr hsqrt

end SqrtLayout

/-! ### 2. Ten-Stage `binomSqrtBlock` Construction -/

section SqrtCircuit

-- Stage 1: copy `P[m, c]` (`0 .. W_P - 1`) and compute `nz[m] = ¬ P[m, 0]` (`W_P .. W_P + 3D`).
/-- Stage 1 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq1WW (p D dst src : ℕ) : ℕ :=
  let wp := sqrtWP p D
  if p < 2 then 0
  else if dst < wp then if src = dst then 1 else 0
  else if dst < wp + (3 * D + 1) then if src = (dst - wp) * p then 1 else 0
  else 0

theorem sq1WW_eq (p D dst src : ℕ) :
    sq1WW p D dst src =
      let wp := sqrtWP p D
      if p < 2 then 0
      else if dst < wp then if src = dst then 1 else 0
      else if dst < wp + (3 * D + 1) then if src = (dst - wp) * p then 1 else 0
      else 0 := rfl

/-- Stage 1 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq1Th (p D dst : ℕ) : ℕ :=
  let wp := sqrtWP p D
  if p < 2 then 1 else if dst < wp + (3 * D + 1) then 1 else 1

theorem sq1Th_eq (p D dst : ℕ) :
    sq1Th p D dst =
      let wp := sqrtWP p D
      if p < 2 then 1 else if dst < wp + (3 * D + 1) then 1 else 1 := rfl

/-- Stage 1 gate-negation flag for the `TC^1` binomial-series square-root block. -/
@[expose] def sq1Neg (p D dst : ℕ) : Bool :=
  let wp := sqrtWP p D
  if p < 2 then false else decide (wp ≤ dst ∧ dst < wp + (3 * D + 1))

theorem sq1Neg_eq (p D dst : ℕ) :
    sq1Neg p D dst =
      let wp := sqrtWP p D
      if p < 2 then false else decide (wp ≤ dst ∧ dst < wp + (3 * D + 1)) := rfl

-- Stage 2: compute `isMinEven[d0]` (`0 .. D`) and copy `P[m, c]` (`D + 1 .. D + 1 + W_P - 1`).
/-- Stage 2 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq2WW (p D dst src : ℕ) : ℕ :=
  let wp := sqrtWP p D
  if p < 2 then 0
  else if dst < D + 1 then
    (if src < 2 * dst * p ∧ src % p = 0 then 1 else 0) +
    (if src = wp + 2 * dst then 1 else 0)
  else if dst < D + 1 + wp then if src = dst - (D + 1) then 1 else 0
  else 0

theorem sq2WW_eq (p D dst src : ℕ) :
    sq2WW p D dst src =
      let wp := sqrtWP p D
      if p < 2 then 0
      else if dst < D + 1 then
        (if src < 2 * dst * p ∧ src % p = 0 then 1 else 0) +
        (if src = wp + 2 * dst then 1 else 0)
      else if dst < D + 1 + wp then if src = dst - (D + 1) then 1 else 0
      else 0 := rfl

/-- Stage 2 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq2Th (p D dst : ℕ) : ℕ :=
  if p < 2 then 1 else if dst < D + 1 then 2 * dst + 1 else 1

theorem sq2Th_eq (p D dst : ℕ) :
    sq2Th p D dst = if p < 2 then 1 else if dst < D + 1 then 2 * dst + 1 else 1 := rfl

-- Stage 3: keep `isMinEven[0 .. D]` and compute `quad[d0, c0, j, c]` at offset `D + 1`.
/-- Stage 3 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq3WW (p D dst src : ℕ) : ℕ :=
  if p < 2 then 0
  else if dst < D + 1 then if src = dst then 1 else 0
  else if dst < D + 1 + (D + 1) * p * (D + 1) * p then
    let rel := dst - (D + 1)
    let c := rel % p; let r1 := rel / p; let j := r1 % (D + 1)
    let r2 := r1 / (D + 1); let c0 := r2 % p; let d0 := r2 / p
    if 1 ≤ c0 ∧ 1 ≤ j then
      (if src = d0 then 1 else 0) +
      (if src = D + 1 + 2 * d0 * p + c0 then 1 else 0) +
      (if src = D + 1 + (2 * d0 + j) * p + c then 1 else 0)
    else 0
  else 0

theorem sq3WW_eq (p D dst src : ℕ) :
    sq3WW p D dst src =
      if p < 2 then 0
      else if dst < D + 1 then if src = dst then 1 else 0
      else if dst < D + 1 + (D + 1) * p * (D + 1) * p then
        let rel := dst - (D + 1)
        let c := rel % p; let r1 := rel / p; let j := r1 % (D + 1)
        let r2 := r1 / (D + 1); let c0 := r2 % p; let d0 := r2 / p
        if 1 ≤ c0 ∧ 1 ≤ j then
          (if src = d0 then 1 else 0) +
          (if src = D + 1 + 2 * d0 * p + c0 then 1 else 0) +
          (if src = D + 1 + (2 * d0 + j) * p + c then 1 else 0)
        else 0
      else 0 := rfl

/-- Stage 3 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq3Th (p D dst : ℕ) : ℕ :=
  if p < 2 then 1
  else if dst < D + 1 then 1
  else if dst < D + 1 + (D + 1) * p * (D + 1) * p then 3
  else 1

theorem sq3Th_eq (p D dst : ℕ) :
    sq3Th p D dst =
      if p < 2 then 1
      else if dst < D + 1 then 1
      else if dst < D + 1 + (D + 1) * p * (D + 1) * p then 3
      else 1 := rfl

-- Stage 4: keep `isMinEven[0 .. D]` and populate the `(D + 1)` IMM banks for
-- `(polyToeplitz D Q)^r`.
/-- Stage 4 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq4WW (p D dst src : ℕ) : ℕ :=
  let wimm := sqrtWimm p D
  if p < 2 then 0
  else if dst < D + 1 then if src = dst then 1 else 0
  else if dst < binomSqrtWidth p D then
    let rel := dst - (D + 1); let r := rel / wimm; let w := rel % wimm
    let val := w % p; let r1 := w / p; let v := r1 % (D + 1)
    let r2 := r1 / (D + 1); let u := r2 % (D + 1); let q := r2 / (D + 1)
    if q < r ∧ v < u ∧ w = zmodMatWire (D + 1) p q u v val then
      if D + 1 ≤ src ∧ src < D + 1 + (D + 1) * p * (D + 1) * p then
        let srel := src - (D + 1)
        let c := srel % p; let s1 := srel / p; let j := s1 % (D + 1)
        let s2 := s1 / (D + 1); let c0 := s2 % p
        if 1 ≤ c0 ∧ j = u - v ∧ (modInvNat p c0 * c) % p = val then 1 else 0
      else 0
    else 0
  else 0

theorem sq4WW_eq (p D dst src : ℕ) :
    sq4WW p D dst src =
      let wimm := sqrtWimm p D
      if p < 2 then 0
      else if dst < D + 1 then if src = dst then 1 else 0
      else if dst < binomSqrtWidth p D then
        let rel := dst - (D + 1); let r := rel / wimm; let w := rel % wimm
        let val := w % p; let r1 := w / p; let v := r1 % (D + 1)
        let r2 := r1 / (D + 1); let u := r2 % (D + 1); let q := r2 / (D + 1)
        if q < r ∧ v < u ∧ w = zmodMatWire (D + 1) p q u v val then
          if D + 1 ≤ src ∧ src < D + 1 + (D + 1) * p * (D + 1) * p then
            let srel := src - (D + 1)
            let c := srel % p; let s1 := srel / p; let j := s1 % (D + 1)
            let s2 := s1 / (D + 1); let c0 := s2 % p
            if 1 ≤ c0 ∧ j = u - v ∧ (modInvNat p c0 * c) % p = val then 1 else 0
          else 0
        else 0
      else 0 := rfl

/-- Stage 4 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq4Th (p D dst : ℕ) : ℕ :=
  let wimm := sqrtWimm p D
  if p < 2 then 1
  else if dst < D + 1 then 1
  else if dst < binomSqrtWidth p D then
    let rel := dst - (D + 1); let r := rel / wimm; let w := rel % wimm
    let val := w % p; let r1 := w / p; let v := r1 % (D + 1)
    let r2 := r1 / (D + 1); let u := r2 % (D + 1); let q := r2 / (D + 1)
    if w = zmodMatWire (D + 1) p q u v val then
      if q < r then
        if v < u then 1 else if val = 0 then 0 else 1
      else if q < 2 ^ sqrtLog D then
        if val = (if u = v then 1 else 0) then 0 else 1
      else 1
    else 1
  else 1

theorem sq4Th_eq (p D dst : ℕ) :
    sq4Th p D dst =
      let wimm := sqrtWimm p D
      if p < 2 then 1
      else if dst < D + 1 then 1
      else if dst < binomSqrtWidth p D then
        let rel := dst - (D + 1); let r := rel / wimm; let w := rel % wimm
        let val := w % p; let r1 := w / p; let v := r1 % (D + 1)
        let r2 := r1 / (D + 1); let u := r2 % (D + 1); let q := r2 / (D + 1)
        if w = zmodMatWire (D + 1) p q u v val then
          if q < r then
            if v < u then 1 else if val = 0 then 0 else 1
          else if q < 2 ^ sqrtLog D then
            if val = (if u = v then 1 else 0) then 0 else 1
          else 1
        else 1
      else 1 := rfl

-- Stage 6: keep `isMinEven[0 .. D]` and compute GE/LE comparisons for `S_u` mod `p`.
/-- Stage 6 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq6WW (p D dst src : ℕ) : ℕ :=
  let wimm := sqrtWimm p D
  let ms := sqrtMsum p D
  if p < 2 then 0
  else if dst < D + 1 then if src = dst then 1 else 0
  else if dst < D + 1 + (D + 1) * ms * 2 then
    let u := (dst - (D + 1)) / 2 / ms
    if D + 1 ≤ src ∧ src < binomSqrtWidth p D then
      let srel := src - (D + 1); let r := srel / wimm; let sw := srel % wimm
      let v := sw % p
      if r < D + 1 ∧ sw = zmodMatWire (D + 1) p 0 u 0 v then (binomHalfNat p r * v) % p else 0
    else 0
  else 0

theorem sq6WW_eq (p D dst src : ℕ) :
    sq6WW p D dst src =
      let wimm := sqrtWimm p D
      let ms := sqrtMsum p D
      if p < 2 then 0
      else if dst < D + 1 then if src = dst then 1 else 0
      else if dst < D + 1 + (D + 1) * ms * 2 then
        let u := (dst - (D + 1)) / 2 / ms
        if D + 1 ≤ src ∧ src < binomSqrtWidth p D then
          let srel := src - (D + 1); let r := srel / wimm; let sw := srel % wimm
          let v := sw % p
          if r < D + 1 ∧ sw = zmodMatWire (D + 1) p 0 u 0 v then (binomHalfNat p r * v) % p else 0
        else 0
      else 0 := rfl

/-- Stage 6 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq6Th (p D dst : ℕ) : ℕ :=
  let ms := sqrtMsum p D
  if p < 2 then 1
  else if dst < D + 1 then 1
  else if dst < D + 1 + (D + 1) * ms * 2 then
    let rel := dst - (D + 1); let side := rel % 2; let val := (rel / 2) % ms
    if side = 0 then val else val + 1
  else 1

theorem sq6Th_eq (p D dst : ℕ) :
    sq6Th p D dst =
      let ms := sqrtMsum p D
      if p < 2 then 1
      else if dst < D + 1 then 1
      else if dst < D + 1 + (D + 1) * ms * 2 then
        let rel := dst - (D + 1); let side := rel % 2; let val := (rel / 2) % ms
        if side = 0 then val else val + 1
      else 1 := rfl

/-- Stage 6 gate-negation flag for the `TC^1` binomial-series square-root block. -/
@[expose] def sq6Neg (p D dst : ℕ) : Bool :=
  let ms := sqrtMsum p D
  if p < 2 then false
  else if D + 1 ≤ dst ∧ dst < D + 1 + (D + 1) * ms * 2 then decide ((dst - (D + 1)) % 2 = 1)
  else false

theorem sq6Neg_eq (p D dst : ℕ) :
    sq6Neg p D dst =
      let ms := sqrtMsum p D
      if p < 2 then false
      else if D + 1 ≤ dst ∧ dst < D + 1 + (D + 1) * ms * 2 then decide ((dst - (D + 1)) % 2 = 1)
      else false := rfl

-- Stage 7: keep `isMinEven[0 .. D]` and compute `EQ[u, val] = GE ∧ LE`.
/-- Stage 7 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq7WW (p D dst src : ℕ) : ℕ :=
  let ms := sqrtMsum p D
  if p < 2 then 0
  else if dst < D + 1 then if src = dst then 1 else 0
  else if dst < D + 1 + (D + 1) * ms then
    let rel := dst - (D + 1)
    (if src = D + 1 + 2 * rel then 1 else 0) + (if src = D + 1 + 2 * rel + 1 then 1 else 0)
  else 0

theorem sq7WW_eq (p D dst src : ℕ) :
    sq7WW p D dst src =
      let ms := sqrtMsum p D
      if p < 2 then 0
      else if dst < D + 1 then if src = dst then 1 else 0
      else if dst < D + 1 + (D + 1) * ms then
        let rel := dst - (D + 1)
        (if src = D + 1 + 2 * rel then 1 else 0) + (if src = D + 1 + 2 * rel + 1 then 1 else 0)
      else 0 := rfl

/-- Stage 7 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq7Th (p D dst : ℕ) : ℕ :=
  let ms := sqrtMsum p D
  if p < 2 then 1
  else if dst < D + 1 then 1
  else if dst < D + 1 + (D + 1) * ms then 2
  else 1

theorem sq7Th_eq (p D dst : ℕ) :
    sq7Th p D dst =
      let ms := sqrtMsum p D
      if p < 2 then 1
      else if dst < D + 1 then 1
      else if dst < D + 1 + (D + 1) * ms then 2
      else 1 := rfl

-- Stage 8: keep `isMinEven[0 .. D]` and compute `sqrtNz[u]` (`D + 1 .. 2*D + 1`).
/-- Stage 8 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq8WW (p D dst src : ℕ) : ℕ :=
  let ms := sqrtMsum p D
  if p < 2 then 0
  else if dst < D + 1 then if src = dst then 1 else 0
  else if dst < D + 1 + (D + 1) then
    let u := dst - (D + 1)
    if D + 1 ≤ src ∧ src < D + 1 + (D + 1) * ms then
      let srel := src - (D + 1); let val := srel % ms
      if srel / ms = u ∧ val % p ≠ 0 then 1 else 0
    else 0
  else 0

theorem sq8WW_eq (p D dst src : ℕ) :
    sq8WW p D dst src =
      let ms := sqrtMsum p D
      if p < 2 then 0
      else if dst < D + 1 then if src = dst then 1 else 0
      else if dst < D + 1 + (D + 1) then
        let u := dst - (D + 1)
        if D + 1 ≤ src ∧ src < D + 1 + (D + 1) * ms then
          let srel := src - (D + 1); let val := srel % ms
          if srel / ms = u ∧ val % p ≠ 0 then 1 else 0
        else 0
      else 0 := rfl

-- Stage 9: compute `pair[k, d0] = isMinEven[d0] ∧ sqrtNz[k - d0]` (`0 .. (D + 1)^2 - 1`).
/-- Stage 9 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq9WW (p D dst src : ℕ) : ℕ :=
  if p < 2 then 0
  else if dst < (D + 1) * (D + 1) then
    let k := dst / (D + 1); let d0 := dst % (D + 1)
    if d0 ≤ k then (if src = d0 then 1 else 0) + (if src = D + 1 + (k - d0) then 1 else 0)
    else 0
  else 0

theorem sq9WW_eq (p D dst src : ℕ) :
    sq9WW p D dst src =
      if p < 2 then 0
      else if dst < (D + 1) * (D + 1) then
        let k := dst / (D + 1); let d0 := dst % (D + 1)
        if d0 ≤ k then (if src = d0 then 1 else 0) + (if src = D + 1 + (k - d0) then 1 else 0)
        else 0
      else 0 := rfl

/-- Stage 9 gate-threshold function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq9Th (p D dst : ℕ) : ℕ :=
  if p < 2 then 1 else if dst < (D + 1) * (D + 1) then 2 else 1

theorem sq9Th_eq (p D dst : ℕ) :
    sq9Th p D dst = if p < 2 then 1 else if dst < (D + 1) * (D + 1) then 2 else 1 := rfl

-- Stage 10: compute `pfNz[k] = ⋁_{d0 ≤ k} pair[k, d0]` (`0 .. D`).
/-- Stage 10 wire-weight function for the `TC^1` binomial-series square-root block. -/
@[expose] def sq10WW (p D dst src : ℕ) : ℕ :=
  if p < 2 then 0
  else if dst < D + 1 then
    if src < (D + 1) * (D + 1) ∧ src / (D + 1) = dst ∧ src % (D + 1) ≤ dst then 1 else 0
  else 0

theorem sq10WW_eq (p D dst src : ℕ) :
    sq10WW p D dst src =
      if p < 2 then 0
      else if dst < D + 1 then
        if src < (D + 1) * (D + 1) ∧ src / (D + 1) = dst ∧ src % (D + 1) ≤ dst then 1 else 0
      else 0 := rfl

private theorem card_single_le_one {W : ℕ} (s0 : ℕ) :
    (∑ src : Fin W, if src.val = s0 then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  exact Finset.card_le_one.mpr fun a ha b hb => Fin.ext (by simp at ha hb; omega)

theorem sq1_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq1WW p D dst.val src.val ≤ 1 := by
  unfold sq1WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < sqrtWP p D
    · simp only [h1, ↓reduceIte]; exact card_single_le_one _
    · by_cases h2 : dst.val < sqrtWP p D + (3 * D + 1)
      · simp only [h1, h2, ↓reduceIte]; exact card_single_le_one _
      · simp [h1, h2]

theorem sq2_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq2WW p D dst.val src.val ≤ 2 * D + 2 := by
  unfold sq2WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte, Finset.sum_add_distrib]
      have hleft : (∑ src : Fin (binomSqrtWidth p D),
          if src.val < 2 * dst.val * p ∧ src.val % p = 0 then 1 else 0) ≤ 2 * dst.val := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
            src.val < 2 * dst.val * p ∧ src.val % p = 0).image Fin.val ⊆
            (Finset.range (2 * dst.val)).image (· * p) := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hx ⊢
          obtain ⟨src, ⟨hlt, hmod⟩, rfl⟩ := hx
          refine ⟨src.val / p, Nat.div_lt_of_lt_mul (mul_comm (2 * dst.val) p ▸ hlt), ?_⟩
          have hd := Nat.div_add_mod src.val p; rw [hmod, add_zero, mul_comm] at hd; exact hd
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hright := card_single_le_one (W := binomSqrtWidth p D) (sqrtWP p D + 2 * dst.val)
      omega
    · by_cases h2 : dst.val < D + 1 + sqrtWP p D
      · simp only [h1, h2, ↓reduceIte]
        exact (card_single_le_one _).trans (by omega)
      · simp [h1, h2]

theorem sq3_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq3WW p D dst.val src.val ≤ 3 := by
  unfold sq3WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte]; exact (card_single_le_one _).trans (by omega)
    · by_cases h2 : dst.val < D + 1 + (D + 1) * p * (D + 1) * p
      · simp only [h1, h2, ↓reduceIte]
        split_ifs
        · simp only [Finset.sum_add_distrib]
          have a := card_single_le_one (W := binomSqrtWidth p D)
            ((dst.val - (D + 1)) / p / (D + 1) / p)
          have b := card_single_le_one (W := binomSqrtWidth p D)
            (D + 1 + 2 * ((dst.val - (D + 1)) / p / (D + 1) / p) * p +
              (dst.val - (D + 1)) / p / (D + 1) % p)
          have c := card_single_le_one (W := binomSqrtWidth p D)
            (D + 1 + (2 * ((dst.val - (D + 1)) / p / (D + 1) / p) +
              (dst.val - (D + 1)) / p % (D + 1)) * p + (dst.val - (D + 1)) % p)
          omega
        · simp
      · simp [h1, h2]

theorem sq4_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq4WW p D dst.val src.val ≤ (D + 1) * p ^ 2 + 1 := by
  unfold sq4WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte]; exact (card_single_le_one _).trans (by omega)
    · simp only [h1, dst.isLt, ↓reduceIte]
      set rel := dst.val - (D + 1); set w := rel % sqrtWimm p D
      set u := w / p / (D + 1) % (D + 1); set v := w / p % (D + 1)
      split_ifs with hcond
      · have hle : (∑ src : Fin (binomSqrtWidth p D),
            if D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p then
              if 1 ≤ (src.val - (D + 1)) / p / (D + 1) % p ∧
                  (src.val - (D + 1)) / p % (D + 1) = u - v ∧
                  modInvNat p ((src.val - (D + 1)) / p / (D + 1) % p) *
                    ((src.val - (D + 1)) % p) % p = w % p then 1 else 0
            else 0) ≤
            (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
              D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p ∧
              (src.val - (D + 1)) / p % (D + 1) = u - v).card := by
          rw [Finset.card_filter]
          refine Finset.sum_le_sum fun src _ => ?_
          by_cases hA : D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p
          · rw [ite_eq_left hA]
            by_cases hB : (src.val - (D + 1)) / p % (D + 1) = u - v
            · conv_rhs => rw [ite_eq_left ⟨hA.1, hA.2, hB⟩]
              split_ifs <;> omega
            · have hnot : ¬ (1 ≤ (src.val - (D + 1)) / p / (D + 1) % p ∧
                  (src.val - (D + 1)) / p % (D + 1) = u - v ∧
                  modInvNat p ((src.val - (D + 1)) / p / (D + 1) % p) *
                    ((src.val - (D + 1)) % p) % p = w % p) := fun hc => hB hc.2.1
              rw [ite_eq_right hnot, ite_eq_right (fun hc => hB hc.2.2)]
          · rw [ite_eq_right hA, ite_eq_right (fun hc => hA ⟨hc.1, hc.2.1⟩)]
        refine hle.trans (le_trans ?_ (Nat.le_succ _))
        have hsub : (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
            D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * p * (D + 1) * p ∧
            (src.val - (D + 1)) / p % (D + 1) = u - v).image Fin.val ⊆
            (Finset.univ : Finset (Fin (D + 1) × Fin p × Fin p)).image
              (fun t => D + 1 + (((t.1.val * p + t.2.1.val) * (D + 1) + (u - v)) * p +
                t.2.2.val)) := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          obtain ⟨src, ⟨hge, hlt, hj⟩, rfl⟩ := hx
          set srel := src.val - (D + 1)
          have hsrel_lt : srel < (D + 1) * p * (D + 1) * p := by omega
          have hp0 : 0 < p := by omega
          have hD1 : 0 < D + 1 := Nat.succ_pos D
          have hs1_lt : srel / p < (D + 1) * p * (D + 1) :=
            Nat.div_lt_of_lt_mul (mul_comm _ p ▸ hsrel_lt)
          have hs2_lt : srel / p / (D + 1) < (D + 1) * p :=
            Nat.div_lt_of_lt_mul (mul_comm _ (D + 1) ▸ hs1_lt)
          have hd0_lt : srel / p / (D + 1) / p < D + 1 :=
            Nat.div_lt_of_lt_mul (mul_comm _ p ▸ hs2_lt)
          refine ⟨(⟨srel / p / (D + 1) / p, hd0_lt⟩, ⟨srel / p / (D + 1) % p, Nat.mod_lt _ hp0⟩,
            ⟨srel % p, Nat.mod_lt _ hp0⟩), ?_⟩
          have e1 := Nat.div_add_mod srel p
          have e2 := Nat.div_add_mod (srel / p) (D + 1)
          have e3 := Nat.div_add_mod (srel / p / (D + 1)) p
          rw [hj] at e2
          have hrec : srel = (((srel / p / (D + 1) / p) * p + srel / p / (D + 1) % p) * (D + 1) +
              (u - v)) * p + srel % p := by
            calc srel = p * (srel / p) + srel % p := e1.symm
              _ = p * ((D + 1) * (srel / p / (D + 1)) + (u - v)) + srel % p := by
                    conv_lhs => rw [← e2]
              _ = p * ((D + 1) * (p * (srel / p / (D + 1) / p) + srel / p / (D + 1) % p) +
                    (u - v)) + srel % p := by
                    conv_lhs => rw [← e3]
              _ = _ := by ring
          dsimp only; omega
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
        simp [sq]
      · simp

theorem sq6_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq6WW p D dst.val src.val ≤ (D + 1) * p ^ 2 + 1 := by
  unfold sq6WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte]; exact (card_single_le_one _).trans (by omega)
    · by_cases h2 : dst.val < D + 1 + (D + 1) * sqrtMsum p D * 2
      · simp only [h1, h2, ↓reduceIte]
        set u := (dst.val - (D + 1)) / 2 / sqrtMsum p D
        have hle : (∑ src : Fin (binomSqrtWidth p D),
            if D + 1 ≤ src.val ∧ src.val < binomSqrtWidth p D then
              if (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
                  (src.val - (D + 1)) % sqrtWimm p D =
                    zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p) then
                binomHalfNat p ((src.val - (D + 1)) / sqrtWimm p D) *
                  ((src.val - (D + 1)) % sqrtWimm p D % p) % p
              else 0
            else 0) ≤
            (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
              D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
              (src.val - (D + 1)) % sqrtWimm p D =
                zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p)).card * p := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          calc _ ≤ ∑ src ∈ Finset.univ.filter (fun src : Fin (binomSqrtWidth p D) =>
                  D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
                  (src.val - (D + 1)) % sqrtWimm p D =
                    zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p)),
                (if D + 1 ≤ src.val ∧ src.val < binomSqrtWidth p D then
                  if (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
                      (src.val - (D + 1)) % sqrtWimm p D =
                        zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p) then
                    binomHalfNat p ((src.val - (D + 1)) / sqrtWimm p D) *
                      ((src.val - (D + 1)) % sqrtWimm p D % p) % p
                  else 0
                else 0) := by
                refine le_of_eq (Finset.sum_subset (Finset.filter_subset _ _) fun src _ hnot =>
                  ?_).symm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
                split_ifs with ha hb
                · exact absurd ⟨ha.1, hb.1, hb.2⟩ hnot
                · rfl
                · rfl
            _ ≤ ∑ _src ∈ Finset.univ.filter (fun src : Fin (binomSqrtWidth p D) =>
                  D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
                  (src.val - (D + 1)) % sqrtWimm p D =
                    zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p)), p := by
                refine Finset.sum_le_sum fun src _ => ?_
                split_ifs
                · exact (Nat.mod_lt _ (by omega : 0 < p)).le
                · exact Nat.zero_le p
                · exact Nat.zero_le p
        have hcard : (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
            D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
            (src.val - (D + 1)) % sqrtWimm p D =
              zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p)).card ≤
            (D + 1) * p := by
          have hsub : (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
              D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtWimm p D < D + 1 ∧
              (src.val - (D + 1)) % sqrtWimm p D =
                zmodMatWire (D + 1) p 0 u 0 ((src.val - (D + 1)) % sqrtWimm p D % p)).image
                Fin.val ⊆
              (Finset.univ : Finset (Fin (D + 1) × Fin p)).image
                (fun rv => D + 1 + rv.1.val * sqrtWimm p D +
                  zmodMatWire (D + 1) p 0 u 0 rv.2.val) := by
            intro x hx
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            obtain ⟨src, ⟨hge, hr, hzw⟩, rfl⟩ := hx
            refine ⟨(⟨(src.val - (D + 1)) / sqrtWimm p D, hr⟩,
              ⟨(src.val - (D + 1)) % sqrtWimm p D % p, Nat.mod_lt _ (by omega)⟩), ?_⟩
            have hd := Nat.div_add_mod (src.val - (D + 1)) (sqrtWimm p D)
            rw [hzw] at hd; rw [mul_comm] at hd; dsimp only; omega
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hmul : (D + 1) * p * p = (D + 1) * p ^ 2 := by ring
        calc _ ≤ _ * p := hle
          _ ≤ (D + 1) * p * p := Nat.mul_le_mul_right p hcard
          _ ≤ (D + 1) * p ^ 2 + 1 := by rw [hmul]; omega
      · simp [h1, h2]

theorem sq7_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq7WW p D dst.val src.val ≤ 2 := by
  unfold sq7WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte]; exact (card_single_le_one _).trans (by omega)
    · by_cases h2 : dst.val < D + 1 + (D + 1) * sqrtMsum p D
      · simp only [h1, h2, ↓reduceIte, Finset.sum_add_distrib]
        have a := card_single_le_one (W := binomSqrtWidth p D) (D + 1 + 2 * (dst.val - (D + 1)))
        have b := card_single_le_one (W := binomSqrtWidth p D)
          (D + 1 + 2 * (dst.val - (D + 1)) + 1)
        omega
      · simp [h1, h2]

theorem sq8_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq8WW p D dst.val src.val ≤ sqrtMsum p D + 1 := by
  unfold sq8WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte]; exact (card_single_le_one _).trans (by omega)
    · by_cases h2 : dst.val < D + 1 + (D + 1)
      · simp only [h1, h2, ↓reduceIte]
        set u := dst.val - (D + 1)
        have hle : (∑ src : Fin (binomSqrtWidth p D),
            if D + 1 ≤ src.val ∧ src.val < D + 1 + (D + 1) * sqrtMsum p D then
              if (src.val - (D + 1)) / sqrtMsum p D = u ∧
                  (src.val - (D + 1)) % sqrtMsum p D % p ≠ 0 then 1 else 0
            else 0) ≤
            (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
              D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtMsum p D = u).card := by
          rw [Finset.card_filter]
          refine Finset.sum_le_sum fun src _ => by split_ifs <;> simp_all
        refine hle.trans (le_trans ?_ (Nat.le_succ _))
        have hsub : (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
            D + 1 ≤ src.val ∧ (src.val - (D + 1)) / sqrtMsum p D = u).image Fin.val ⊆
            (Finset.range (sqrtMsum p D)).image (fun val => D + 1 + u * sqrtMsum p D + val) := by
          intro x hx
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range] at hx ⊢
          obtain ⟨src, ⟨hge, hdiv⟩, rfl⟩ := hx
          refine ⟨(src.val - (D + 1)) % sqrtMsum p D, Nat.mod_lt _ (by unfold sqrtMsum; omega), ?_⟩
          have hd := Nat.div_add_mod (src.val - (D + 1)) (sqrtMsum p D)
          rw [hdiv, mul_comm] at hd; omega
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      · simp [h1, h2]

theorem sq9_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq9WW p D dst.val src.val ≤ 2 := by
  unfold sq9WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < (D + 1) * (D + 1)
    · simp only [h1, ↓reduceIte]
      split_ifs
      · simp only [Finset.sum_add_distrib]
        have a := card_single_le_one (W := binomSqrtWidth p D) (dst.val % (D + 1))
        have b := card_single_le_one (W := binomSqrtWidth p D)
          (D + 1 + (dst.val / (D + 1) - dst.val % (D + 1)))
        omega
      · simp
    · simp [h1]

theorem sq10_fanIn (p D : ℕ) (dst : Fin (binomSqrtWidth p D)) :
    ∑ src : Fin (binomSqrtWidth p D), sq10WW p D dst.val src.val ≤ D + 1 := by
  unfold sq10WW
  by_cases hp : p < 2
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    by_cases h1 : dst.val < D + 1
    · simp only [h1, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      have hsub : (Finset.univ.filter fun src : Fin (binomSqrtWidth p D) =>
          src.val < (D + 1) * (D + 1) ∧ src.val / (D + 1) = dst.val ∧
            src.val % (D + 1) ≤ dst.val).image Fin.val ⊆
          (Finset.range (D + 1)).image (fun d0 => dst.val * (D + 1) + d0) := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hx ⊢
        obtain ⟨src, ⟨_, hdiv, _⟩, rfl⟩ := hx
        refine ⟨src.val % (D + 1), Nat.mod_lt _ (Nat.succ_pos D), ?_⟩
        have hd := Nat.div_add_mod src.val (D + 1)
        rw [hdiv, mul_comm] at hd; exact hd
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · simp [h1]

theorem immZModBlock_fanInBound (p s L : ℕ) :
    (immZModBlock p s L).fanInBound ≤ immStepFanIn p s := by
  dsimp only [immZModBlock_eq, LayeredBlock.iter_fanInBound, immStepBlock_fanInBound]
  exact le_rfl

/-- Complete 10-stage binomial square-root `LayeredBlock` (`depth = 4 * sqrtLog D + 9`). -/
@[expose] def binomSqrtBlock (p D : ℕ) : LayeredBlock (binomSqrtWidth p D) :=
  let s1 := LayeredBlock.oneLayer (fun dst src => sq1WW p D dst.val src.val)
    (fun dst => sq1Th p D dst.val) (fun dst => sq1Neg p D dst.val) 1 (sq1_fanIn p D)
  let s2 := LayeredBlock.oneLayer (fun dst src => sq2WW p D dst.val src.val)
    (fun dst => sq2Th p D dst.val) (fun _ => false) (2 * D + 2) (sq2_fanIn p D)
  let s3 := LayeredBlock.oneLayer (fun dst src => sq3WW p D dst.val src.val)
    (fun dst => sq3Th p D dst.val) (fun _ => false) 3 (sq3_fanIn p D)
  let s4 := LayeredBlock.oneLayer (fun dst src => sq4WW p D dst.val src.val)
    (fun dst => sq4Th p D dst.val) (fun _ => false) ((D + 1) * p ^ 2 + 1) (sq4_fanIn p D)
  let s5 := (LayeredBlock.parRep (K := D + 1) (W := sqrtWimm p D) (D := sqrtLog D * 4)
    (fun _ => immZModBlock p (D + 1) (sqrtLog D))
    (fun _ => (immZModBlock_depth p (D + 1) (sqrtLog D)).trans (Nat.mul_comm ..))
    (immStepFanIn p (D + 1)) (fun _ => immZModBlock_fanInBound p (D + 1) (sqrtLog D))).shift
    (D + 1)
  let s6 := LayeredBlock.oneLayer (fun dst src => sq6WW p D dst.val src.val)
    (fun dst => sq6Th p D dst.val) (fun dst => sq6Neg p D dst.val)
    ((D + 1) * p ^ 2 + 1) (sq6_fanIn p D)
  let s7 := LayeredBlock.oneLayer (fun dst src => sq7WW p D dst.val src.val)
    (fun dst => sq7Th p D dst.val) (fun _ => false) 2 (sq7_fanIn p D)
  let s8 := LayeredBlock.oneLayer (fun dst src => sq8WW p D dst.val src.val)
    (fun _ => 1) (fun _ => false) (sqrtMsum p D + 1) (sq8_fanIn p D)
  let s9 := LayeredBlock.oneLayer (fun dst src => sq9WW p D dst.val src.val)
    (fun dst => sq9Th p D dst.val) (fun _ => false) 2 (sq9_fanIn p D)
  let s10 := LayeredBlock.oneLayer (fun dst src => sq10WW p D dst.val src.val)
    (fun _ => 1) (fun _ => false) (D + 1) (sq10_fanIn p D)
  ((((((((s1.seq s2).seq s3).seq s4).seq s5).seq s6).seq s7).seq s8).seq s9).seq s10

theorem binomSqrtBlock_eq (p D : ℕ) :
    binomSqrtBlock p D =
      let s1 := LayeredBlock.oneLayer (fun dst src => sq1WW p D dst.val src.val)
        (fun dst => sq1Th p D dst.val) (fun dst => sq1Neg p D dst.val) 1 (sq1_fanIn p D)
      let s2 := LayeredBlock.oneLayer (fun dst src => sq2WW p D dst.val src.val)
        (fun dst => sq2Th p D dst.val) (fun _ => false) (2 * D + 2) (sq2_fanIn p D)
      let s3 := LayeredBlock.oneLayer (fun dst src => sq3WW p D dst.val src.val)
        (fun dst => sq3Th p D dst.val) (fun _ => false) 3 (sq3_fanIn p D)
      let s4 := LayeredBlock.oneLayer (fun dst src => sq4WW p D dst.val src.val)
        (fun dst => sq4Th p D dst.val) (fun _ => false) ((D + 1) * p ^ 2 + 1) (sq4_fanIn p D)
      let s5 := (LayeredBlock.parRep (K := D + 1) (W := sqrtWimm p D) (D := sqrtLog D * 4)
        (fun _ => immZModBlock p (D + 1) (sqrtLog D))
        (fun _ => (immZModBlock_depth p (D + 1) (sqrtLog D)).trans (Nat.mul_comm ..))
        (immStepFanIn p (D + 1)) (fun _ => immZModBlock_fanInBound p (D + 1) (sqrtLog D))).shift
        (D + 1)
      let s6 := LayeredBlock.oneLayer (fun dst src => sq6WW p D dst.val src.val)
        (fun dst => sq6Th p D dst.val) (fun dst => sq6Neg p D dst.val)
        ((D + 1) * p ^ 2 + 1) (sq6_fanIn p D)
      let s7 := LayeredBlock.oneLayer (fun dst src => sq7WW p D dst.val src.val)
        (fun dst => sq7Th p D dst.val) (fun _ => false) 2 (sq7_fanIn p D)
      let s8 := LayeredBlock.oneLayer (fun dst src => sq8WW p D dst.val src.val)
        (fun _ => 1) (fun _ => false) (sqrtMsum p D + 1) (sq8_fanIn p D)
      let s9 := LayeredBlock.oneLayer (fun dst src => sq9WW p D dst.val src.val)
        (fun dst => sq9Th p D dst.val) (fun _ => false) 2 (sq9_fanIn p D)
      let s10 := LayeredBlock.oneLayer (fun dst src => sq10WW p D dst.val src.val)
        (fun _ => 1) (fun _ => false) (D + 1) (sq10_fanIn p D)
      ((((((((s1.seq s2).seq s3).seq s4).seq s5).seq s6).seq s7).seq s8).seq s9).seq s10 := rfl

theorem binomSqrtBlock_depth (p D : ℕ) :
    (binomSqrtBlock p D).depth = 4 * sqrtLog D + 9 := by
  dsimp only [binomSqrtBlock, LayeredBlock.seq_depth, LayeredBlock.oneLayer_depth,
    LayeredBlock.shift_depth, LayeredBlock.parRep_depth]
  omega


end SqrtCircuit

end Papers.arxiv_2512_09374
