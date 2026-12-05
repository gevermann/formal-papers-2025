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

public import Papers.arxiv_2508_19392.UniformComp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `CRN` Circuit Construction, Subblock Semantics, and Depth/Size Bounds

Constructs the constant-depth polynomial-size circuit family realizing concatenation recursion on
notation (`CRN(g, h₀, h₁)`) over any signature `σ` embedding `Unbounded.signature`, and proves its
exact bitwise closed form (`isCRN_testBit`), subblock trace/depth invariants, constant-depth bound,
and polynomial size/fan-in bounds. Linear-time direct-connection uniformity and final semantic
correctness are proved in `UniformCRNDCL` and `UniformCRN`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Part 1: Bitwise Characterization of `CRN` and `ell` -/

/-- Exact bitwise closed form of a `CRN(g, h₀, h₁)` function: for every `j`, bit `j` of
`f x y` is the `(h₀/h₁)`-step bit at prefix `x / 2^(j + 1)` when `j < ell x`, and bit
`j - ell x` of `g y` when `ell x ≤ j`. -/
theorem isCRN_testBit {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hcrn : IsCRN g h₀ h₁ f) (x : ℕ) (y : Fin p → ℕ) (j : ℕ) :
    (f x y).testBit j =
      if j < ell x then
        if x.testBit j then (h₁ (x / 2 ^ (j + 1)) y).testBit 0
        else (h₀ (x / 2 ^ (j + 1)) y).testBit 0
      else (g y).testBit (j - ell x) := by
  induction x using Nat.strong_induction_on generalizing j with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [hcrn.2.2.1, ell_zero]
    · rcases Nat.even_or_odd' x with ⟨m, rfl | rfl⟩
      · have hm : 0 < m := by omega
        have heq : f (2 * m) y = 2 * f m y + h₀ m y := by
          simpa [binSucc0] using hcrn.2.2.2.1 m y hm.ne'
        have h01 := hcrn.1 m y
        have hell : ell (2 * m) = ell m + 1 := ell_two_mul hm.ne'
        rw [heq, hell]
        cases j with
        | zero =>
          have hbit : (2 * m).testBit 0 = false := by simp [Nat.testBit_zero]
          have htb : (2 * f m y + h₀ m y).testBit 0 = (h₀ m y).testBit 0 := by
            simp only [Nat.testBit_zero]
            have : (2 * f m y + h₀ m y) % 2 = h₀ m y % 2 := by omega
            rw [this]
          simp [hbit, htb]
        | succ j =>
          have htb : (2 * f m y + h₀ m y).testBit (j + 1) = (f m y).testBit j := by
            rw [Nat.testBit_succ, show (2 * f m y + h₀ m y) / 2 = f m y by omega]
          have hxm : (2 * m).testBit (j + 1) = m.testBit j := by
            rw [Nat.testBit_succ, show 2 * m / 2 = m by omega]
          have hdiv : 2 * m / 2 ^ (j + 2) = m / 2 ^ (j + 1) := by
            rw [pow_succ', show 2 * 2 ^ (j + 1) = 2 * 2 ^ (j + 1) from rfl,
              Nat.mul_div_mul_left _ _ (by decide)]
          rw [htb, hxm, hdiv, ih m (by omega) j]
          by_cases hj : j < ell m
          · rw [ite_eq_left (by omega : j + 1 < ell m + 1), ite_eq_left hj]
          · rw [ite_eq_right (by omega : ¬(j + 1 < ell m + 1)), ite_eq_right hj,
              show j + 1 - (ell m + 1) = j - ell m by omega]
      · have heq : f (2 * m + 1) y = 2 * f m y + h₁ m y := by
          simpa [binSucc1] using hcrn.2.2.2.2 m y
        have h01 := hcrn.2.1 m y
        have hell : ell (2 * m + 1) = ell m + 1 := ell_two_mul_add_one m
        rw [heq, hell]
        cases j with
        | zero =>
          have hbit : (2 * m + 1).testBit 0 = true := by simp [Nat.testBit_zero]
          have htb : (2 * f m y + h₁ m y).testBit 0 = (h₁ m y).testBit 0 := by
            simp only [Nat.testBit_zero]
            have : (2 * f m y + h₁ m y) % 2 = h₁ m y % 2 := by omega
            rw [this]
          simp [hbit, htb, show (2 * m + 1) / 2 = m by omega]
        | succ j =>
          have htb : (2 * f m y + h₁ m y).testBit (j + 1) = (f m y).testBit j := by
            rw [Nat.testBit_succ, show (2 * f m y + h₁ m y) / 2 = f m y by omega]
          have hxm : (2 * m + 1).testBit (j + 1) = m.testBit j := by
            rw [Nat.testBit_succ, show (2 * m + 1) / 2 = m by omega]
          have hdiv : (2 * m + 1) / 2 ^ (j + 2) = m / 2 ^ (j + 1) := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * m + 1) / 2 = m by omega]
          rw [htb, hxm, hdiv, ih m (by omega) j]
          by_cases hj : j < ell m
          · rw [ite_eq_left (by omega : j + 1 < ell m + 1), ite_eq_left hj]
          · rw [ite_eq_right (by omega : ¬(j + 1 < ell m + 1)), ite_eq_right hj,
              show j + 1 - (ell m + 1) = j - ell m by omega]

private lemma lt_two_pow_of_forall_testBit_false {x k : ℕ}
    (h : ∀ j ≥ k, x.testBit j = false) : x < 2 ^ k := by
  have heq : x % 2 ^ k = x := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < k
    · simp [hj]
    · simp [hj, h j (by omega)]
  rw [← heq]
  exact Nat.mod_lt x (Nat.two_pow_pos k)

/-- Bit-length bound for a `CRN(g, h₀, h₁)` function: `ell (f x y) ≤ ell x + ell (g y)`. -/
theorem ell_crn_le {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : ℕ → (Fin p → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ} (hcrn : IsCRN g h₀ h₁ f) (x : ℕ) (y : Fin p → ℕ) :
    ell (f x y) ≤ ell x + ell (g y) := by
  rw [ell_le_iff]
  refine lt_two_pow_of_forall_testBit_false fun j hj => ?_
  rw [isCRN_testBit hcrn, ite_eq_right (by omega)]
  exact Nat.testBit_lt_two_pow ((lt_two_pow_ell (g y)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Bitwise characterization of `ell x = L` within a bit-width `n ≥ ell x, L`. -/
theorem ell_eq_iff_bits {x n L : ℕ} (hx : ell x ≤ n) (hL : L ≤ n) :
    ell x = L ↔
      match L with
      | 0 => ∀ i : Fin n, x.testBit i.val = false
      | k + 1 => x.testBit k = true ∧
        ∀ i : Fin (n - (k + 1)), x.testBit (k + 1 + i.val) = false := by
  cases L with
  | zero =>
    constructor
    · intro h0 i
      have hx0 : x = 0 := by
        by_contra hne; have := ell_pos_iff.mpr (Nat.pos_of_ne_zero hne); omega
      subst hx0; simp
    · intro hall
      by_contra hne
      have hpos : 0 < ell x := by omega
      have htop : x.testBit (ell x - 1) = true := by
        rw [← bitFun_eq_one_iff_testBit]
        have hlt := lt_two_pow_ell x
        have hge : 2 ^ (ell x - 1) ≤ x := by
          by_contra hlt'
          have hle := ell_le_iff.mpr (by omega : x < 2 ^ (ell x - 1))
          omega
        have hq : x / 2 ^ (ell x - 1) = 1 := by
          have h2 : 2 ^ ell x = 2 * 2 ^ (ell x - 1) := by
            rw [← pow_succ', show ell x - 1 + 1 = ell x by omega]
          have hge1 : 1 ≤ x / 2 ^ (ell x - 1) :=
            (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          have hlt2 : x / 2 ^ (ell x - 1) < 2 :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
          omega
        simp [bitFun, hq]
      have hf := hall ⟨ell x - 1, by omega⟩
      simp [htop] at hf
  | succ k =>
    constructor
    · intro heq
      have htop : x.testBit k = true := by
        rw [← bitFun_eq_one_iff_testBit]
        have hlt : x < 2 ^ (k + 1) := heq ▸ lt_two_pow_ell x
        have hge : 2 ^ k ≤ x := by
          by_contra hlt'
          have := ell_le_iff.mpr (by omega : x < 2 ^ k); omega
        have hq : x / 2 ^ k = 1 := by
          rw [pow_succ'] at hlt
          have hge1 : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
          have hlt2 : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
          omega
        simp [bitFun, hq]
      refine ⟨htop, fun i => ?_⟩
      exact Nat.testBit_lt_two_pow ((lt_two_pow_ell x).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    · rintro ⟨hk, hhi⟩
      have hge : k + 1 ≤ ell x := by
        by_contra hlt
        have hf := Nat.testBit_lt_two_pow ((lt_two_pow_ell x).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega : ell x ≤ k)))
        rw [hf] at hk; exact Bool.false_ne_true hk
      have hle : ell x ≤ k + 1 := by
        rw [ell_le_iff]
        refine lt_two_pow_of_forall_testBit_false fun j hj => ?_
        by_cases hjn : j < n
        · simpa [show k + 1 + (j - (k + 1)) = j by omega] using hhi ⟨j - (k + 1), by omega⟩
        · exact Nat.testBit_lt_two_pow ((lt_two_pow_ell x).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
      omega

/-! ### Part 2: `CRNCircuitBuilder` Packaging & Gate Layout -/

/-- Bundled component circuit families for the `CRN(g, h₀, h₁)` circuit construction. -/
structure CRNCircuitBuilder (σ : Signature) (I : Interpretation σ Bool) (kindOf : σ.Op → ℕ)
    (p : ℕ) where
  /-- Embedding of unbounded fan-in Boolean gates into `σ`. -/
  φ : Unbounded.signature.Hom σ
  /-- Interpretation preservation along `φ`. -/
  hφ : φ.Preserves Unbounded.interpretation I
  /-- Gate-kind compatibility along `φ`. -/
  hKind : ∀ op, kindOf (φ op) = unboundedOpKind op
  /-- Depth bound for `Cg`. -/
  dg : ℕ
  /-- Size/fan-in exponent for `Cg`. -/
  Kg : ℕ
  /-- Output bit-width for `Cg`. -/
  outLenG : ℕ → ℕ
  /-- Circuit family for the base function `g`. -/
  Cg : ∀ n, Circuit σ (p * n) (outLenG n)
  /-- Linear-time witness for `Cg`. -/
  hWg : LinearCircWitness σ kindOf Cg dg Kg
  /-- Depth bound for `C0`. -/
  d0 : ℕ
  /-- Size/fan-in exponent for `C0`. -/
  K0 : ℕ
  /-- Output bit-width for `C0`. -/
  outLen0 : ℕ → ℕ
  /-- Circuit family for the zero-bit step function `h₀`. -/
  C0 : ∀ n, Circuit σ ((p + 1) * n) (outLen0 n)
  /-- Linear-time witness for `C0`. -/
  hW0 : LinearCircWitness σ kindOf C0 d0 K0
  /-- Depth bound for `C1`. -/
  d1 : ℕ
  /-- Size/fan-in exponent for `C1`. -/
  K1 : ℕ
  /-- Output bit-width for `C1`. -/
  outLen1 : ℕ → ℕ
  /-- Circuit family for the one-bit step function `h₁`. -/
  C1 : ∀ n, Circuit σ ((p + 1) * n) (outLen1 n)
  /-- Linear-time witness for `C1`. -/
  hW1 : LinearCircWitness σ kindOf C1 d1 K1

namespace CRNCircuitBuilder

variable {σ : Signature} {I : Interpretation σ Bool} {kindOf : σ.Op → ℕ} {p : ℕ}

/-- Power-of-two padded stride `2 ^ (ell n + 1) ≥ n + 1` for length-case multiplexers. -/
@[expose] def Sn (_D : CRNCircuitBuilder σ I kindOf p) (n : ℕ) : ℕ := 2 ^ (ell n + 1)

/-- Block-2 offset: start of `ell x = L` indicator gates (`L = 0..n`). -/
@[expose] def b2 (_D : CRNCircuitBuilder σ I kindOf p) (n : ℕ) : ℕ := 1 + n

/-- Block-3 offset: start of the base `Cg n` sub-circuit. -/
@[expose] def b3 (_D : CRNCircuitBuilder σ I kindOf p) (n : ℕ) : ℕ := 2 + 2 * n

/-- Input wire map feeding `(x / 2 ^ (k + 1), y)` into shifted copy `k < n` of `C0 n` / `C1 n`. -/
@[expose] def shiftIn (_D : CRNCircuitBuilder σ I kindOf p) (n k : ℕ)
    (idx : Fin ((p + 1) * n)) : Wire ((p + 1) * n) 1 :=
  if idx.val < n then
    if h : idx.val + k + 1 < n then .input ⟨idx.val + k + 1, by nlinarith⟩
    else .gate ⟨0, Nat.zero_lt_one⟩
  else .input idx

variable (D : CRNCircuitBuilder σ I kindOf p)

/-- Maximum exponent `max K0 K1` governing padded step-circuit blocks. -/
@[expose] def Ks : ℕ := max D.K0 D.K1

/-- Power-of-two padded stride for each shifted copy of `C0 n` and `C1 n`. -/
@[expose] def Sh (n : ℕ) : ℕ := 2 ^ (D.Ks * ell n + D.Ks)

/-- Output bit-width `n + outLenG n` of the `CRN` circuit family. -/
@[expose] def outLen (n : ℕ) : ℕ := n + D.outLenG n

/-- Block-4 offset: start of `n` shifted copies of `C0 n`. -/
@[expose] def b4 (n : ℕ) : ℕ := D.b3 n + (D.Cg n).size

/-- Block-5 offset: start of `n` shifted copies of `C1 n`. -/
@[expose] def b5 (n : ℕ) : ℕ := D.b4 n + n * D.Sh n

/-- Block-6 offset: start of per-bit `(x_j ? h₁ : h₀)` selectors (`4 * n` gates). -/
@[expose] def b6 (n : ℕ) : ℕ := D.b5 n + n * D.Sh n

/-- Block-7 offset: start of `(j, L)` multiplexer gates (`outLen n * Sn n` gates). -/
@[expose] def b7 (n : ℕ) : ℕ := D.b6 n + 4 * n

/-- Block-8 offset: start of final output `OR` gates (`outLen n` gates). -/
@[expose] def b8 (n : ℕ) : ℕ := D.b7 n + D.outLen n * D.Sn n

/-- Total gate count of the `CRN` circuit at input width `n`. -/
@[expose] def S (n : ℕ) : ℕ := D.b8 n + D.outLen n

/-- Intermediate depth ceiling before blocks 6–8. -/
@[expose] def D0 : ℕ := max (max D.dg (max (1 + D.d0) (1 + D.d1))) 2

/-- Polynomial size/fan-in exponent for the `CRN` circuit family. -/
@[expose] def K' : ℕ := D.Kg + 3 * D.Ks + p + 12

theorem sh_pos (n : ℕ) : 0 < D.Sh n := Nat.two_pow_pos _

theorem sn_pos (n : ℕ) : 0 < D.Sn n := Nat.two_pow_pos _

theorem c0_le_sh (n : ℕ) : (D.C0 n).size ≤ D.Sh n := by
  have h1 := D.hW0.size_le n
  have h2 : (n + 2) ^ D.K0 ≤ (n + 2) ^ D.Ks :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h3 := add_two_pow_le_powTwo_ell D.Ks n
  dsimp [Sh]; omega

theorem c1_le_sh (n : ℕ) : (D.C1 n).size ≤ D.Sh n := by
  have h1 := D.hW1.size_le n
  have h2 : (n + 2) ^ D.K1 ≤ (n + 2) ^ D.Ks :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 := add_two_pow_le_powTwo_ell D.Ks n
  dsimp [Sh]; omega

theorem n1_le_sn (n : ℕ) : n + 1 ≤ D.Sn n := by
  have := add_two_pow_le_powTwo_ell 1 n; dsimp [Sn]; simp at this; omega

/-- Output wire 0 of shifted copy `k < n` of `C0 n`, embedded into `Wire _ (D.b6 n)`. -/
@[expose] def out0W (n k : ℕ) (hk : k < n) : Wire ((p + 1) * n) (D.b6 n) :=
  if h0 : 0 < D.outLen0 n then
    match (D.C0 n).outputs ⟨0, h0⟩ with
    | .input idx => wireCastLE (by dsimp [b6, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)
    | .gate m => .gate ⟨D.b4 n + k * D.Sh n + m.val, by
        have hm := m.isLt; have hc := D.c0_le_sh n; dsimp [b6, b5]; nlinarith⟩
  else .gate ⟨0, by dsimp [b6, b5, b4, b3, b2]; omega⟩

/-- Output wire 0 of shifted copy `k < n` of `C1 n`, embedded into `Wire _ (D.b6 n)`. -/
@[expose] def out1W (n k : ℕ) (hk : k < n) : Wire ((p + 1) * n) (D.b6 n) :=
  if h1 : 0 < D.outLen1 n then
    match (D.C1 n).outputs ⟨0, h1⟩ with
    | .input idx => wireCastLE (by dsimp [b6, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)
    | .gate m => .gate ⟨D.b5 n + k * D.Sh n + m.val, by
        have hm := m.isLt; have hc := D.c1_le_sh n; dsimp [b6]; nlinarith⟩
  else .gate ⟨0, by dsimp [b6, b5, b4, b3, b2]; omega⟩

/-- Output wire `r` of `Cg n`, embedded into `Wire _ (D.b7 n)`. -/
@[expose] def outGW (n r : ℕ) (hr : r < D.outLenG n) : Wire ((p + 1) * n) (D.b7 n) :=
  match (D.Cg n).outputs ⟨r, hr⟩ with
  | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
  | .gate m => .gate ⟨D.b3 n + m.val, by have hm := m.isLt; dsimp [b7, b6, b5, b4]; omega⟩

/-- Gate line at index `g` of the `CRN` circuit at input bit-width `n`. -/
@[expose] def linesF (n : ℕ) (g : Fin (D.S n)) : Line σ ((p + 1) * n) g.val :=
  if hg0 : g.val = 0 then
    ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
  else if hg1 : g.val < D.b2 n then
    ⟨D.φ .not, fun _ => .input ⟨g.val - 1, by
      have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
      dsimp [b2] at hg1; omega⟩⟩
  else if hg2 : g.val < D.b3 n then
    let L := g.val - D.b2 n
    if hL0 : L = 0 then
      ⟨D.φ (.and n), fun a =>
        let i := Fin.cast (D.φ.arity_eq (.and n)) a
        .gate ⟨1 + i.val, by have hi : i.val < n := i.isLt; dsimp [b2] at hg1 L hL0; omega⟩⟩
    else
      let k := L - 1
      ⟨D.φ (.and (n - k)), fun a =>
        let i := Fin.cast (D.φ.arity_eq (.and (n - k))) a
        if i.val = 0 then .input ⟨k, by
          have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
          have hb2 : D.b2 n = 1 + n := rfl
          dsimp [b2, b3] at hg1 hg2; dsimp only [L, k]; omega⟩
        else .gate ⟨1 + (k + i.val), by
          have hi : i.val < n - k := i.isLt; dsimp [b2, b3] at hg1 hg2 L k; omega⟩⟩
  else if hg3 : g.val < D.b4 n then
    let r : Fin (D.Cg n).size := ⟨g.val - D.b3 n, by dsimp [b4] at hg3; omega⟩
    let line := (D.Cg n).program.lines r
    ⟨line.op, fun a =>
      match hw : line.wires a with
      | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
      | .gate m => .gate ⟨D.b3 n + m.val, by
          have hlt := program_lines_wire_lt (D.Cg n).program r a m hw; dsimp [r] at hlt; omega⟩⟩
  else if hg4 : g.val < D.b5 n then
    let k := (g.val - D.b4 n) / D.Sh n
    let r := (g.val - D.b4 n) % D.Sh n
    if hr : r < (D.C0 n).size then
      let line := (D.C0 n).program.lines ⟨r, hr⟩
      ⟨line.op, fun a =>
        match hw : line.wires a with
        | .input idx => wireCastLE (by dsimp [b4, b3, b2] at hg3; omega) (D.shiftIn n k idx)
        | .gate m => .gate ⟨D.b4 n + k * D.Sh n + m.val, by
            have hlt := program_lines_wire_lt (D.C0 n).program ⟨r, hr⟩ a m hw
            have hdiv := Nat.div_add_mod (g.val - D.b4 n) (D.Sh n)
            rw [mul_comm] at hdiv; dsimp only [k, r] at hlt ⊢; omega⟩⟩
    else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
  else if hg5 : g.val < D.b6 n then
    let k := (g.val - D.b5 n) / D.Sh n
    let r := (g.val - D.b5 n) % D.Sh n
    if hr : r < (D.C1 n).size then
      let line := (D.C1 n).program.lines ⟨r, hr⟩
      ⟨line.op, fun a =>
        match hw : line.wires a with
        | .input idx => wireCastLE (by dsimp [b5, b4, b3, b2] at hg4; omega) (D.shiftIn n k idx)
        | .gate m => .gate ⟨D.b5 n + k * D.Sh n + m.val, by
            have hlt := program_lines_wire_lt (D.C1 n).program ⟨r, hr⟩ a m hw
            have hdiv := Nat.div_add_mod (g.val - D.b5 n) (D.Sh n)
            rw [mul_comm] at hdiv; dsimp only [k, r] at hlt ⊢; omega⟩⟩
    else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
  else if hg6 : g.val < D.b7 n then
    let j := (g.val - D.b6 n) / 4
    let r := (g.val - D.b6 n) % 4
    have hjlt : j < n := by dsimp [b7] at hg6; omega
    if hr0 : r = 0 then
      ⟨D.φ (.and 2), fun a =>
        if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
          .input ⟨j, by
            have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
        else wireCastLE (by omega) (D.out1W n j hjlt)⟩
    else if hr1 : r = 1 then
      ⟨D.φ (.and 2), fun a =>
        if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
          .gate ⟨1 + j, by dsimp [b6, b5, b4, b3, b2] at hg5; omega⟩
        else wireCastLE (by omega) (D.out0W n j hjlt)⟩
    else if hr2 : r = 2 then
      ⟨D.φ (.or 2), fun a =>
        if (Fin.cast (D.φ.arity_eq (.or 2)) a).val = 0 then
          .gate ⟨D.b6 n + 4 * j, by omega⟩
        else .gate ⟨D.b6 n + 4 * j + 1, by omega⟩⟩
    else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
  else if hg7 : g.val < D.b8 n then
    let j := (g.val - D.b7 n) / D.Sn n
    let L := (g.val - D.b7 n) % D.Sn n
    if hL : L ≤ n then
      ⟨D.φ (.and 2), fun a =>
        if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
          .gate ⟨D.b2 n + L, by dsimp [b7, b6, b5, b4, b3, b2] at hg6 ⊢; omega⟩
        else if hjL : j < L then
          .gate ⟨D.b6 n + 4 * j + 2, by dsimp [b7] at hg6; omega⟩
        else if hjl : j - L < D.outLenG n then
          wireCastLE (by omega) (D.outGW n (j - L) hjl)
        else .gate ⟨0, by omega⟩⟩
    else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
  else
    let j := g.val - D.b8 n
    ⟨D.φ (.or (n + 1)), fun a =>
      let L := Fin.cast (D.φ.arity_eq (.or (n + 1))) a
      .gate ⟨D.b7 n + j * D.Sn n + L.val, by
        have hg := g.isLt
        have hj : j < D.outLen n := by dsimp [S] at hg; omega
        have hLn := D.n1_le_sn n
        have hLlt : L.val < n + 1 := L.isLt
        dsimp [b8] at hg7
        have hmul : (j + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at hmul
        omega⟩⟩

/-- Output wire table for the `CRN` circuit family at input bit-width `n`. -/
@[expose] def outsF (n : ℕ) (j : Fin (D.outLen n)) : Wire ((p + 1) * n) (D.S n) :=
  .gate ⟨D.b8 n + j.val, by dsimp [S]; omega⟩

/-- The constructed `CRN` circuit family at input bit-width `n`. -/
@[expose] def C (n : ℕ) : Circuit σ ((p + 1) * n) (D.outLen n) :=
  ⟨mkProgram (D.S n) (D.linesF n), D.outsF n⟩

/-! ### Part 3: Subblock Depth & Trace Lemmas -/

theorem depAt (n : ℕ) (g : Fin (D.S n)) :
    (mkProgram (D.S n) (D.linesF n)).depths g =
      ((mkProgram (D.S n) (D.linesF n)).lines g).depth
        (mkProgram (D.S n) (D.linesF n)).wireDepths :=
  program_depths_eq (mkProgram (D.S n) (D.linesF n)) g

theorem g0_dep (n : ℕ) :
    (mkProgram (D.S n) (D.linesF n)).depths
      ⟨0, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ ≤ 1 := by
  rw [D.depAt, lines_mkProgram]
  simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires, linesF, ↓reduceDIte]
  have har : σ.Arity (D.φ (.or 0)) = 0 := D.φ.arity_eq (.or 0)
  exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun a => Fin.elim0 (Fin.cast har a)) 1

theorem g0_val (n : ℕ) (inp : BitString ((p + 1) * n)) :
    (mkProgram (D.S n) (D.linesF n)).trace I inp
      (.gate ⟨0, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩) = false := by
  change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨0, _⟩ = false
  rw [← Program.lines_eval, lines_mkProgram, Line.eval]
  dsimp only [Line.mapWires, linesF]
  rw [dite_eq_left rfl]
  dsimp only
  have hv : ∀ v : Fin (σ.Arity (D.φ (.or 0))) → Bool, I (D.φ (.or 0)) v = false := fun v => by
    have h : v = fun a =>
        (Fin.elim0 : Fin (Unbounded.signature.Arity (.or 0)) → Bool)
          (Fin.cast (D.φ.arity_eq (.or 0)) a) :=
      funext fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)
    rw [h]
    exact (D.hφ.interpret_eq (.or 0) Fin.elim0).trans (by simp)
  exact hv _

theorem g1_dep (n : ℕ) (i : ℕ) (hi : i < n) :
    (mkProgram (D.S n) (D.linesF n)).depths
      ⟨1 + i, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ ≤ 1 := by
  rw [D.depAt, lines_mkProgram]
  dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires, linesF]
  rw [dite_eq_right (by omega), dite_eq_left (by dsimp [b2]; omega)]
  exact Nat.add_le_add_right (foldl_max_le _ 0 0 le_rfl fun _ => le_rfl) 1

private theorem lineDepth_congr (n : ℕ) {g : Fin (D.S n)}
    {l₁ l₂ : Line σ ((p + 1) * n) g.val} (h : l₁ = l₂) :
    (l₁.mapWires (wireCastLE (Nat.le_of_lt g.isLt))).depth
      (mkProgram (D.S n) (D.linesF n)).wireDepths =
    (l₂.mapWires (wireCastLE (Nat.le_of_lt g.isLt))).depth
      (mkProgram (D.S n) (D.linesF n)).wireDepths := by
  subst h; rfl

theorem g1_val (n : ℕ) (inp : BitString ((p + 1) * n)) (i : ℕ) (hi : i < n) :
    (mkProgram (D.S n) (D.linesF n)).trace I inp
      (.gate ⟨1 + i, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩) =
      !inp ⟨i, by
        have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩ := by
  change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨1 + i, _⟩ = !inp ⟨i, _⟩
  rw [← Program.lines_eval, lines_mkProgram]
  have hL : D.linesF n ⟨1 + i, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ =
      ⟨D.φ .not, fun _ => .input ⟨i, by
        have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩⟩ := by
    dsimp only [linesF]
    rw [dite_eq_right (by omega), dite_eq_left (by dsimp [b2]; omega)]
    refine Line.ext rfl (funext fun _ => ?_)
    dsimp only
    exact congrArg Wire.input (Fin.ext (Nat.add_sub_cancel_left 1 i))
  have hEval : ∀ {l₁ l₂ : Line σ ((p + 1) * n) (1 + i)}, l₁ = l₂ →
      (l₁.mapWires (wireCastLE (Nat.le_of_lt (show 1 + i < D.S n by
        dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega)))).eval I inp
        ((mkProgram (D.S n) (D.linesF n)).eval I inp) =
      (l₂.mapWires (wireCastLE (Nat.le_of_lt (show 1 + i < D.S n by
        dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega)))).eval I inp
        ((mkProgram (D.S n) (D.linesF n)).eval I inp) := by intro l₁ l₂ h; subst h; rfl
  rw [hEval hL, Line.eval]; dsimp only [Line.mapWires]
  have h1 : (Wire.elim inp ((mkProgram (D.S n) (D.linesF n)).eval I inp) ∘
      wireCastLE (Nat.le_of_lt (show 1 + i < D.S n by
        dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega)) ∘
      fun _ : Fin (σ.Arity (D.φ .not)) =>
        (.input ⟨i, by
          have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩ :
          Wire ((p + 1) * n) (1 + i))) =
      fun a => (fun _ : Fin (Unbounded.signature.Arity .not) =>
        inp ⟨i, by
          have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩)
          (Fin.cast (D.φ.arity_eq .not) a) := rfl
  rw [h1]
  exact (D.hφ.interpret_eq .not (fun _ => inp ⟨i, by
    have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩)).trans
    (by rw [Unbounded.interpretation_not])

theorem g2_dep (n : ℕ) (L : ℕ) (hL : L ≤ n) :
    (mkProgram (D.S n) (D.linesF n)).depths
      ⟨D.b2 n + L, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ ≤ 2 := by
  rw [D.depAt, lines_mkProgram]
  have hne0 : ¬(D.b2 n + L = 0) := by dsimp [b2]; omega
  have hnb2 : ¬(D.b2 n + L < D.b2 n) := by omega
  have hb3 : D.b2 n + L < D.b3 n := by dsimp [b2, b3]; omega
  by_cases hL0 : L = 0
  · have hEq : D.linesF n ⟨D.b2 n + L, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ =
        ⟨D.φ (.and n), fun a =>
          let i := Fin.cast (D.φ.arity_eq (.and n)) a
          .gate ⟨1 + i.val, by have hi : i.val < n := i.isLt; dsimp [b2]; omega⟩⟩ := by
      dsimp only [linesF]
      rw [dite_eq_right hne0, dite_eq_right hnb2, dite_eq_left hb3,
        dite_eq_left (by omega)]
    rw [D.lineDepth_congr n hEq]
    dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
    refine Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun a => ?_) 1
    simpa [Program.wireDepths] using D.g1_dep n
      (Fin.cast (D.φ.arity_eq (.and n)) a).val (Fin.cast (D.φ.arity_eq (.and n)) a).isLt
  · have hEq : D.linesF n ⟨D.b2 n + L, by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega⟩ =
        ⟨D.φ (.and (n - (L - 1))), fun a =>
          let i := Fin.cast (D.φ.arity_eq (.and (n - (L - 1)))) a
          if i.val = 0 then .input ⟨L - 1, by
            have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
          else .gate ⟨1 + (L - 1 + i.val), by
            have hi : i.val < n - (L - 1) := i.isLt; dsimp [b2]; omega⟩⟩ := by
      dsimp only [linesF]
      rw [dite_eq_right hne0, dite_eq_right hnb2, dite_eq_left hb3,
        dite_eq_right (by omega)]
      have hstep : ∀ (Lv : ℕ) (hLv : Lv = L),
          (⟨D.φ (.and (n - (Lv - 1))), fun a =>
            let i := Fin.cast (D.φ.arity_eq (.and (n - (Lv - 1)))) a
            if i.val = 0 then .input ⟨Lv - 1, by
              have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
            else .gate ⟨1 + (Lv - 1 + i.val), by
              have hi : i.val < n - (Lv - 1) := i.isLt; dsimp [b2]; omega⟩⟩ :
            Line σ ((p + 1) * n) (D.b2 n + L)) =
          ⟨D.φ (.and (n - (L - 1))), fun a =>
            let i := Fin.cast (D.φ.arity_eq (.and (n - (L - 1)))) a
            if i.val = 0 then .input ⟨L - 1, by
              have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
            else .gate ⟨1 + (L - 1 + i.val), by
              have hi : i.val < n - (L - 1) := i.isLt; dsimp [b2]; omega⟩⟩ := by
        intro Lv hLv; subst hLv; rfl
      exact hstep _ (Nat.add_sub_cancel_left _ _)
    rw [D.lineDepth_congr n hEq]
    dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
    refine Nat.add_le_add_right (foldl_max_le _ 0 1 (by omega) fun a => ?_) 1
    split_ifs
    · exact Nat.zero_le 1
    · simpa [Program.wireDepths] using
        D.g1_dep n (L - 1 + (Fin.cast (D.φ.arity_eq (.and (n - (L - 1)))) a).val)
          (by have hi : (Fin.cast (D.φ.arity_eq (.and (n - (L - 1)))) a).val < n - (L - 1) :=
                (Fin.cast (D.φ.arity_eq (.and (n - (L - 1)))) a).isLt
              omega)

theorem cg_sub (n : ℕ) (inp : BitString ((p + 1) * n)) :
    (∀ r : Fin (D.Cg n).size,
      (mkProgram (D.S n) (D.linesF n)).trace I inp
        (.gate ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩) =
      (D.Cg n).program.trace I (fun i : Fin (p * n) => inp ⟨n + i.val, by
        have := i.isLt; rw [Nat.succ_mul]; omega⟩) (.gate r)) ∧
    (∀ r : Fin (D.Cg n).size,
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩ ≤
      0 + (D.Cg n).program.depths r) := by
  let inMapG : Fin (p * n) → Wire ((p + 1) * n) (D.b3 n) :=
    fun i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
  have hm : ∀ r : Fin (D.Cg n).size,
      D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩ =
        ⟨((D.Cg n).program.lines r).op, fun a =>
          match hw : ((D.Cg n).program.lines r).wires a with
          | .input i => wireCastLE (by dsimp only; omega) (inMapG i)
          | .gate m => .gate ⟨D.b3 n + m.val, by
              have hlt := program_lines_wire_lt (D.Cg n).program r a m hw; dsimp only; omega⟩⟩ := by
    intro r
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [b3, b2]; omega), dite_eq_right (by dsimp [b2, b3]; omega),
      dite_eq_right (by omega), dite_eq_left (by dsimp [b4]; omega)]
    have hstep : ∀ (rv : ℕ) (hrv : rv < (D.Cg n).size) (heq : rv = r.val),
        (⟨((D.Cg n).program.lines ⟨rv, hrv⟩).op, fun a =>
          match hw : ((D.Cg n).program.lines ⟨rv, hrv⟩).wires a with
          | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
          | .gate m => .gate ⟨D.b3 n + m.val, by
              have hlt := program_lines_wire_lt (D.Cg n).program ⟨rv, hrv⟩ a m hw
              dsimp only at hlt; omega⟩⟩ :
          Line σ ((p + 1) * n) (D.b3 n + r.val)) =
        ⟨((D.Cg n).program.lines r).op, fun a =>
          match hw : ((D.Cg n).program.lines r).wires a with
          | .input i => wireCastLE (by omega) (inMapG i)
          | .gate m => .gate ⟨D.b3 n + m.val, by
              have hlt := program_lines_wire_lt (D.Cg n).program r a m hw; omega⟩⟩ := by
      intro rv hrv heq
      rcases r with ⟨r0, hr0⟩; dsimp only at heq; subst heq
      ext
      · rfl
      · rename_i a; cases ((D.Cg n).program.lines ⟨rv, hr0⟩).wires a <;> rfl
    exact hstep _ (by omega) (Nat.add_sub_cancel_left _ _)
  have hop : ∀ r : Fin (D.Cg n).size,
      (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).op =
        ((D.Cg n).program.lines r).op := fun r => congrArg Line.op (hm r)
  have hIn : ∀ (r : Fin (D.Cg n).size)
      (a : Fin (σ.Arity (D.linesF n ⟨D.b3 n + r.val, by
        dsimp [S, b8, b7, b6, b5, b4]; omega⟩).op)) (i : Fin (p * n)),
      ((D.Cg n).program.lines r).wires (Fin.cast (congrArg σ.Arity (hop r)) a) = .input i →
      (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).wires a =
        wireCastLE (Nat.le_add_right (D.b3 n) r.val) (inMapG i) := fun r a i hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i i' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hGt : ∀ (r : Fin (D.Cg n).size)
      (a : Fin (σ.Arity (D.linesF n ⟨D.b3 n + r.val, by
        dsimp [S, b8, b7, b6, b5, b4]; omega⟩).op)) (m : Fin (D.Cg n).size),
      ((D.Cg n).program.lines r).wires (Fin.cast (congrArg σ.Arity (hop r)) a) = .gate m →
      ∃ hlt : D.b3 n + m.val < D.b3 n + r.val,
        (D.linesF n ⟨D.b3 n + r.val, by dsimp [S, b8, b7, b6, b5, b4]; omega⟩).wires a =
          .gate ⟨D.b3 n + m.val, hlt⟩ := fun r a m hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i i' hw'; rw [hw] at hw'; cases hw'
    · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock I inp (D.linesF n) (D.Cg n).program (D.b3 n)
      (by dsimp [S, b8, b7, b6, b5, b4]; omega) inMapG _ (fun _ => rfl) hop hIn hGt,
    depths_mkProgram_subblock_le (D.linesF n) (D.Cg n).program (D.b3 n) 0
      (by dsimp [S, b8, b7, b6, b5, b4]; omega) inMapG (fun _ => le_rfl) hop hIn hGt⟩

theorem shift_val (n k : ℕ) (x : ℕ) (y : Fin p → ℕ) (idx : Fin ((p + 1) * n))
    (hx : ell x ≤ n) :
    (mkProgram (D.S n) (D.linesF n)).trace I (encodeTupleBits n (Fin.cons x y))
      (wireCastLE (by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)) =
      encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y) idx := by
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0, mul_zero] at idx; exact Fin.elim0 idx
  dsimp only [shiftIn]
  by_cases hlt : idx.val < n
  · rw [ite_eq_left hlt]
    by_cases hk : idx.val + k + 1 < n
    · rw [dite_eq_left hk]
      change encodeTupleBits n (Fin.cons x y) ⟨idx.val + k + 1, _⟩ =
        encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y) idx
      have h1 := encodeTupleBits_mul_add (Fin.cons x y) 0 ⟨idx.val + k + 1, hk⟩
      have h2 := encodeTupleBits_mul_add (Fin.cons (x / 2 ^ (k + 1)) y) 0 ⟨idx.val, hlt⟩
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at h1 h2
      rw [h1, show idx = ⟨idx.val, idx.isLt⟩ from rfl,
        show idx.val + k + 1 = idx.val + (k + 1) by omega]
      rw [Nat.testBit_div_two_pow] at h2
      exact h2.symm
    · rw [dite_eq_right hk]
      have htr := D.g0_val n (encodeTupleBits n (Fin.cons x y))
      have h2 := encodeTupleBits_mul_add (Fin.cons (x / 2 ^ (k + 1)) y) 0 ⟨idx.val, hlt⟩
      simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at h2
      have h0 : (x / 2 ^ (k + 1)).testBit idx.val = false := by
        rw [Nat.testBit_div_two_pow]
        exact Nat.testBit_lt_two_pow ((lt_two_pow_ell x).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0] at h2
      simpa [h2] using htr
  · rw [ite_eq_right hlt]
    change encodeTupleBits n (Fin.cons x y) idx =
      encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y) idx
    rw [encodeTupleBits_eq_dite, encodeTupleBits_eq_dite]
    rw [dite_eq_right hn0, dite_eq_right hn0]
    have hdiv : 1 ≤ idx.val / n :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn0)).mpr (by omega)
    have hne : (⟨idx.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn0)).mpr idx.isLt⟩ :
        Fin (p + 1)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this; omega
    rcases Fin.exists_succ_eq.mpr hne with ⟨j, hj⟩
    rw [← hj]; simp

theorem shift_dep (n k : ℕ) (idx : Fin ((p + 1) * n)) :
    (mkProgram (D.S n) (D.linesF n)).wireDepths
      (wireCastLE (by dsimp [S, b8, b7, b6, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)) ≤ 1 := by
  dsimp only [shiftIn]
  split_ifs
  · exact Nat.zero_le 1
  · exact D.g0_dep n
  · exact Nat.zero_le 1

theorem c0_sub (n k : ℕ) (hk : k < n) (x : ℕ) (y : Fin p → ℕ) (hx : ell x ≤ n) :
    (∀ r : Fin (D.C0 n).size,
      (mkProgram (D.S n) (D.linesF n)).trace I (encodeTupleBits n (Fin.cons x y))
        (.gate ⟨D.b4 n + k * D.Sh n + r.val, by
          have hr := r.isLt; have := D.c0_le_sh n; dsimp [S, b8, b7, b6, b5]; nlinarith⟩) =
      (D.C0 n).program.trace I (encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y)) (.gate r)) ∧
    (∀ r : Fin (D.C0 n).size,
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b4 n + k * D.Sh n + r.val, by
          have hr := r.isLt; have := D.c0_le_sh n; dsimp [S, b8, b7, b6, b5]; nlinarith⟩ ≤
      1 + (D.C0 n).program.depths r) := by
  let baseK := D.b4 n + k * D.Sh n
  have hbaseK_le : baseK + (D.C0 n).size ≤ D.S n := by
    have := D.c0_le_sh n; dsimp [baseK, S, b8, b7, b6, b5]; nlinarith
  let inMapK : Fin ((p + 1) * n) → Wire ((p + 1) * n) baseK :=
    fun idx => wireCastLE (by dsimp [baseK, b4, b3, b2]; omega) (D.shiftIn n k idx)
  have hm : ∀ r : Fin (D.C0 n).size,
      D.linesF n ⟨baseK + r.val, by omega⟩ =
        ⟨((D.C0 n).program.lines r).op, fun a =>
          match hw : ((D.C0 n).program.lines r).wires a with
          | .input idx => wireCastLE (by dsimp only; omega) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val, by
              have hlt := program_lines_wire_lt (D.C0 n).program r a m hw; dsimp only; omega⟩⟩ := by
    intro r
    have hrSh : r.val < D.Sh n := lt_of_lt_of_le r.isLt (D.c0_le_sh n)
    have hdiv : (baseK + r.val - D.b4 n) / D.Sh n = k := by
      dsimp [baseK]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (D.sh_pos n),
        Nat.div_eq_of_lt hrSh, add_zero]
    have hmod : (baseK + r.val - D.b4 n) % D.Sh n = r.val := by
      dsimp [baseK]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hrSh]
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [baseK, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [baseK, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [baseK, b4]; omega),
      dite_eq_right (by dsimp [baseK]; omega),
      dite_eq_left (by dsimp [baseK, b5]; nlinarith),
      dite_eq_left (by rw [hmod]; exact r.isLt)]
    have hstep : ∀ (kv rv : ℕ) (hrv : rv < (D.C0 n).size) (hkeq : kv = k) (hreq : rv = r.val),
        (⟨((D.C0 n).program.lines ⟨rv, hrv⟩).op, fun a =>
          match hw : ((D.C0 n).program.lines ⟨rv, hrv⟩).wires a with
          | .input idx => wireCastLE (by dsimp [baseK, b4, b3, b2]; omega) (D.shiftIn n kv idx)
          | .gate m => .gate ⟨D.b4 n + kv * D.Sh n + m.val, by
              have hlt := program_lines_wire_lt (D.C0 n).program ⟨rv, hrv⟩ a m hw
              dsimp only [baseK] at hlt ⊢; rw [hkeq]; rw [hreq] at hlt; omega⟩⟩ :
          Line σ ((p + 1) * n) (baseK + r.val)) =
        ⟨((D.C0 n).program.lines r).op, fun a =>
          match hw : ((D.C0 n).program.lines r).wires a with
          | .input idx => wireCastLE (by omega) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val, by
              have hlt := program_lines_wire_lt (D.C0 n).program r a m hw; omega⟩⟩ := by
      intro kv rv hrv hkeq hreq
      rcases r with ⟨r0, hr0⟩; dsimp only at hreq; subst hkeq hreq
      refine Line.ext rfl (funext fun a => ?_)
      dsimp only
      split
      · rename_i idx h1
        split
        · rename_i idx' h2
          rw [h1] at h2; cases h2
          simp only [inMapK, wireCastLE_comp]
        · rename_i m' h2; rw [h1] at h2; cases h2
      · rename_i m h1
        split
        · rename_i idx' h2; rw [h1] at h2; cases h2
        · rename_i m' h2; rw [h1] at h2; cases h2; rfl
    exact hstep _ _ (by rw [hmod]; exact r.isLt) hdiv hmod
  have hop : ∀ r : Fin (D.C0 n).size,
      (D.linesF n ⟨baseK + r.val, by omega⟩).op = ((D.C0 n).program.lines r).op := fun r =>
    congrArg Line.op (hm r)
  have hIn : ∀ (r : Fin (D.C0 n).size)
      (a : Fin (σ.Arity (D.linesF n ⟨baseK + r.val, by omega⟩).op)) (idx : Fin ((p + 1) * n)),
      ((D.C0 n).program.lines r).wires (Fin.cast (congrArg σ.Arity (hop r)) a) = .input idx →
      (D.linesF n ⟨baseK + r.val, by omega⟩).wires a =
        wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx) := fun r a idx hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i idx' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hGt : ∀ (r : Fin (D.C0 n).size)
      (a : Fin (σ.Arity (D.linesF n ⟨baseK + r.val, by omega⟩).op)) (m : Fin (D.C0 n).size),
      ((D.C0 n).program.lines r).wires (Fin.cast (congrArg σ.Arity (hop r)) a) = .gate m →
      ∃ hlt : baseK + m.val < baseK + r.val,
        (D.linesF n ⟨baseK + r.val, by omega⟩).wires a = .gate ⟨baseK + m.val, hlt⟩ :=
    fun r a m hw => by
      have h := line_wires_of_eq (hm r) a; dsimp only at h
      split at h
      · rename_i idx' hw'; rw [hw] at hw'; cases hw'
      · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock I (encodeTupleBits n (Fin.cons x y)) (D.linesF n) (D.C0 n).program
      baseK hbaseK_le inMapK (encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y))
      (fun idx => by
        simpa only [inMapK, wireCastLE_comp] using D.shift_val n k x y idx hx) hop hIn hGt,
    depths_mkProgram_subblock_le (D.linesF n) (D.C0 n).program baseK 1 hbaseK_le inMapK
      (fun idx => by simpa only [inMapK, wireCastLE_comp] using D.shift_dep n k idx) hop hIn hGt⟩

theorem c1_sub (n k : ℕ) (hk : k < n) (x : ℕ) (y : Fin p → ℕ) (hx : ell x ≤ n) :
    (∀ r : Fin (D.C1 n).size,
      (mkProgram (D.S n) (D.linesF n)).trace I (encodeTupleBits n (Fin.cons x y))
        (.gate ⟨D.b5 n + k * D.Sh n + r.val, by
          have hr := r.isLt; have := D.c1_le_sh n; dsimp [S, b8, b7, b6]; nlinarith⟩) =
      (D.C1 n).program.trace I (encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y)) (.gate r)) ∧
    (∀ r : Fin (D.C1 n).size,
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b5 n + k * D.Sh n + r.val, by
          have hr := r.isLt; have := D.c1_le_sh n; dsimp [S, b8, b7, b6]; nlinarith⟩ ≤
      1 + (D.C1 n).program.depths r) := by
  let baseK := D.b5 n + k * D.Sh n
  have hbaseK_le : baseK + (D.C1 n).size ≤ D.S n := by
    have := D.c1_le_sh n; dsimp [baseK, S, b8, b7, b6]; nlinarith
  let inMapK : Fin ((p + 1) * n) → Wire ((p + 1) * n) baseK :=
    fun idx => wireCastLE (by dsimp [baseK, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)
  have hm : ∀ r : Fin (D.C1 n).size,
      D.linesF n ⟨baseK + r.val, by omega⟩ =
        ⟨((D.C1 n).program.lines r).op, fun a =>
          match hw : ((D.C1 n).program.lines r).wires a with
          | .input idx => wireCastLE (by dsimp only; omega) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val, by
              have hlt := program_lines_wire_lt (D.C1 n).program r a m hw; dsimp only; omega⟩⟩ := by
    intro r
    have hrSh : r.val < D.Sh n := lt_of_lt_of_le r.isLt (D.c1_le_sh n)
    have hdiv : (baseK + r.val - D.b5 n) / D.Sh n = k := by
      dsimp [baseK]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (D.sh_pos n),
        Nat.div_eq_of_lt hrSh, add_zero]
    have hmod : (baseK + r.val - D.b5 n) % D.Sh n = r.val := by
      dsimp [baseK]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hrSh]
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [baseK, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [baseK, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [baseK, b5, b4]; omega),
      dite_eq_right (by dsimp [baseK, b5]; omega),
      dite_eq_right (by dsimp [baseK]; omega),
      dite_eq_left (by dsimp [baseK, b6]; nlinarith),
      dite_eq_left (by rw [hmod]; exact r.isLt)]
    have hstep : ∀ (kv rv : ℕ) (hrv : rv < (D.C1 n).size) (hkeq : kv = k) (hreq : rv = r.val),
        (⟨((D.C1 n).program.lines ⟨rv, hrv⟩).op, fun a =>
          match hw : ((D.C1 n).program.lines ⟨rv, hrv⟩).wires a with
          | .input idx => wireCastLE (by dsimp [baseK, b5, b4, b3, b2]; omega) (D.shiftIn n kv idx)
          | .gate m => .gate ⟨D.b5 n + kv * D.Sh n + m.val, by
              have hlt := program_lines_wire_lt (D.C1 n).program ⟨rv, hrv⟩ a m hw
              dsimp only [baseK] at hlt ⊢; rw [hkeq]; rw [hreq] at hlt; omega⟩⟩ :
          Line σ ((p + 1) * n) (baseK + r.val)) =
        ⟨((D.C1 n).program.lines r).op, fun a =>
          match hw : ((D.C1 n).program.lines r).wires a with
          | .input idx => wireCastLE (by omega) (inMapK idx)
          | .gate m => .gate ⟨baseK + m.val, by
              have hlt := program_lines_wire_lt (D.C1 n).program r a m hw; omega⟩⟩ := by
      intro kv rv hrv hkeq hreq
      rcases r with ⟨r0, hr0⟩; dsimp only at hreq; subst hkeq hreq
      refine Line.ext rfl (funext fun a => ?_)
      dsimp only
      split
      · rename_i idx h1
        split
        · rename_i idx' h2
          rw [h1] at h2; cases h2
          simp only [inMapK, wireCastLE_comp]
        · rename_i m' h2; rw [h1] at h2; cases h2
      · rename_i m h1
        split
        · rename_i idx' h2; rw [h1] at h2; cases h2
        · rename_i m' h2; rw [h1] at h2; cases h2; rfl
    exact hstep _ _ (by rw [hmod]; exact r.isLt) hdiv hmod
  have hop : ∀ r : Fin (D.C1 n).size,
      (D.linesF n ⟨baseK + r.val, by omega⟩).op = ((D.C1 n).program.lines r).op := fun r =>
    congrArg Line.op (hm r)
  have hIn : ∀ (r : Fin (D.C1 n).size)
      (a : Fin (σ.Arity (D.linesF n ⟨baseK + r.val, by omega⟩).op)) (idx : Fin ((p + 1) * n)),
      ((D.C1 n).program.lines r).wires (Fin.cast (congrArg σ.Arity (hop r)) a) = .input idx →
      (D.linesF n ⟨baseK + r.val, by omega⟩).wires a =
        wireCastLE (Nat.le_add_right baseK r.val) (inMapK idx) := fun r a idx hw => by
    have h := line_wires_of_eq (hm r) a; dsimp only at h
    split at h
    · rename_i idx' hw'; rw [hw] at hw'; cases hw'; exact h
    · rename_i m' hw'; rw [hw] at hw'; cases hw'
  have hGt : ∀ (r : Fin (D.C1 n).size)
      (a : Fin (σ.Arity (D.linesF n ⟨baseK + r.val, by omega⟩).op)) (m : Fin (D.C1 n).size),
      ((D.C1 n).program.lines r).wires (Fin.cast (congrArg σ.Arity (hop r)) a) = .gate m →
      ∃ hlt : baseK + m.val < baseK + r.val,
        (D.linesF n ⟨baseK + r.val, by omega⟩).wires a = .gate ⟨baseK + m.val, hlt⟩ :=
    fun r a m hw => by
      have h := line_wires_of_eq (hm r) a; dsimp only at h
      split at h
      · rename_i idx' hw'; rw [hw] at hw'; cases hw'
      · rename_i m' hw'; rw [hw] at hw'; cases hw'; exact ⟨_, h⟩
  exact ⟨trace_mkProgram_subblock I (encodeTupleBits n (Fin.cons x y)) (D.linesF n) (D.C1 n).program
      baseK hbaseK_le inMapK (encodeTupleBits n (Fin.cons (x / 2 ^ (k + 1)) y))
      (fun idx => by
        simpa only [inMapK, wireCastLE_comp] using D.shift_val n k x y idx hx) hop hIn hGt,
    depths_mkProgram_subblock_le (D.linesF n) (D.C1 n).program baseK 1 hbaseK_le inMapK
      (fun idx => by simpa only [inMapK, wireCastLE_comp] using D.shift_dep n k idx) hop hIn hGt⟩

/-! ### Part 4: Constant-Depth and Polynomial Size / Fan-In Bounds -/

theorem depth_le (n : ℕ) : (D.C n).depth ≤ D.D0 + 4 := by
  have hout0_dep : ∀ k (hk : k < n),
      (mkProgram (D.S n) (D.linesF n)).wireDepths
        (wireCastLE (by dsimp [S, b8, b7]; omega) (D.out0W n k hk)) ≤ D.D0 := by
    intro k hk
    dsimp only [out0W]
    by_cases h0 : 0 < D.outLen0 n
    · rw [dite_eq_left h0]
      cases ho : (D.C0 n).outputs ⟨0, h0⟩ with
      | input idx =>
        simpa only [wireCastLE_comp] using (D.shift_dep n k idx).trans (by dsimp [D0]; omega)
      | gate m =>
        have hsub := (D.c0_sub n k hk 0 (fun _ => 0) (by simp)).2 m
        have houtd := circuit_outputDepth_le_depth (D.C0 n) ⟨0, h0⟩
        have hd0 := D.hW0.depth_le n
        simp only [Program.wireDepths, ho, Wire.elim_gate] at houtd
        change (mkProgram (D.S n) (D.linesF n)).depths ⟨D.b4 n + k * D.Sh n + m.val, _⟩ ≤ D.D0
        dsimp [D0]; omega
    · rw [dite_eq_right h0]; exact (D.g0_dep n).trans (by dsimp [D0]; omega)
  have hout1_dep : ∀ k (hk : k < n),
      (mkProgram (D.S n) (D.linesF n)).wireDepths
        (wireCastLE (by dsimp [S, b8, b7]; omega) (D.out1W n k hk)) ≤ D.D0 := by
    intro k hk
    dsimp only [out1W]
    by_cases h1 : 0 < D.outLen1 n
    · rw [dite_eq_left h1]
      cases ho : (D.C1 n).outputs ⟨0, h1⟩ with
      | input idx =>
        simpa only [wireCastLE_comp] using (D.shift_dep n k idx).trans (by dsimp [D0]; omega)
      | gate m =>
        have hsub := (D.c1_sub n k hk 0 (fun _ => 0) (by simp)).2 m
        have houtd := circuit_outputDepth_le_depth (D.C1 n) ⟨0, h1⟩
        have hd1 := D.hW1.depth_le n
        simp only [Program.wireDepths, ho, Wire.elim_gate] at houtd
        change (mkProgram (D.S n) (D.linesF n)).depths ⟨D.b5 n + k * D.Sh n + m.val, _⟩ ≤ D.D0
        dsimp [D0]; omega
    · rw [dite_eq_right h1]; exact (D.g0_dep n).trans (by dsimp [D0]; omega)
  have houtG_dep : ∀ r (hr : r < D.outLenG n),
      (mkProgram (D.S n) (D.linesF n)).wireDepths
        (wireCastLE (by dsimp [S, b8]; omega) (D.outGW n r hr)) ≤ D.D0 := by
    intro r hr
    dsimp only [outGW]
    cases ho : (D.Cg n).outputs ⟨r, hr⟩ with
    | input _ => exact Nat.zero_le _
    | gate m =>
      have hsub := (D.cg_sub n (fun _ => false)).2 m
      have houtd := circuit_outputDepth_le_depth (D.Cg n) ⟨r, hr⟩
      have hdg := D.hWg.depth_le n
      simp only [Program.wireDepths, ho, Wire.elim_gate] at houtd
      change (mkProgram (D.S n) (D.linesF n)).depths ⟨D.b3 n + m.val, _⟩ ≤ D.D0
      dsimp [D0]; omega
  have hBlk6_01 : ∀ j (hj : j < n),
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b6 n + 4 * j, by dsimp [S, b8, b7]; omega⟩ ≤ D.D0 + 1 ∧
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b6 n + 4 * j + 1, by dsimp [S, b8, b7]; omega⟩ ≤ D.D0 + 1 := by
    intro j hj
    constructor
    · rw [D.depAt, lines_mkProgram]
      have hEq : D.linesF n ⟨D.b6 n + 4 * j, by dsimp [S, b8, b7]; omega⟩ =
          ⟨D.φ (.and 2), fun a =>
            if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
              .input ⟨j, by
                have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
            else wireCastLE (by dsimp only; omega) (D.out1W n j hj)⟩ := by
        dsimp only [linesF]
        rw [dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
          dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
          dite_eq_right (by dsimp [b6, b5, b4]; omega),
          dite_eq_right (by dsimp [b6, b5]; omega),
          dite_eq_right (by dsimp [b6]; omega),
          dite_eq_right (by omega),
          dite_eq_left (by dsimp [b7]; omega),
          dite_eq_left (by omega)]
        simp only [Nat.add_sub_cancel_left, show (4 * j) / 4 = j by omega]
      rw [D.lineDepth_congr n hEq]
      dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
      refine Nat.add_le_add_right (foldl_max_le _ 0 D.D0 (Nat.zero_le _) fun a => ?_) 1
      split_ifs
      · exact Nat.zero_le _
      · simpa only [wireCastLE_comp] using hout1_dep j hj
    · rw [D.depAt, lines_mkProgram]
      have hEq : D.linesF n ⟨D.b6 n + 4 * j + 1, by dsimp [S, b8, b7]; omega⟩ =
          ⟨D.φ (.and 2), fun a =>
            if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
              .gate ⟨1 + j, by dsimp [b6, b5, b4, b3, b2]; omega⟩
            else wireCastLE (by dsimp only; omega) (D.out0W n j hj)⟩ := by
        dsimp only [linesF]
        rw [dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
          dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
          dite_eq_right (by dsimp [b6, b5, b4]; omega),
          dite_eq_right (by dsimp [b6, b5]; omega),
          dite_eq_right (by dsimp [b6]; omega),
          dite_eq_right (by omega),
          dite_eq_left (by dsimp [b7]; omega),
          dite_eq_right (by omega), dite_eq_left (by omega)]
        simp only [show D.b6 n + 4 * j + 1 - D.b6 n = 4 * j + 1 by omega,
          show (4 * j + 1) / 4 = j by omega]
      rw [D.lineDepth_congr n hEq]
      dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
      refine Nat.add_le_add_right (foldl_max_le _ 0 D.D0 (Nat.zero_le _) fun a => ?_) 1
      split_ifs
      · simpa [Program.wireDepths] using (D.g1_dep n j hj).trans (by dsimp [D0]; omega)
      · simpa only [wireCastLE_comp] using hout0_dep j hj
  have hBlk6_2 : ∀ j (hj : j < n),
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b6 n + 4 * j + 2, by dsimp [S, b8, b7]; omega⟩ ≤ D.D0 + 2 := by
    intro j hj
    rw [D.depAt, lines_mkProgram]
    have hEq : D.linesF n ⟨D.b6 n + 4 * j + 2, by dsimp [S, b8, b7]; omega⟩ =
        ⟨D.φ (.or 2), fun a =>
          if (Fin.cast (D.φ.arity_eq (.or 2)) a).val = 0 then
            .gate ⟨D.b6 n + 4 * j, by dsimp only; omega⟩
          else .gate ⟨D.b6 n + 4 * j + 1, by dsimp only; omega⟩⟩ := by
      dsimp only [linesF]
      rw [dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b6, b5, b4]; omega),
        dite_eq_right (by dsimp [b6, b5]; omega),
        dite_eq_right (by dsimp [b6]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b7]; omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [show D.b6 n + 4 * j + 2 - D.b6 n = 4 * j + 2 by omega,
        show (4 * j + 2) / 4 = j by omega]
    rw [D.lineDepth_congr n hEq]
    dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
    refine Nat.add_le_add_right (foldl_max_le _ 0 (D.D0 + 1) (Nat.zero_le _) fun a => ?_) 1
    split_ifs
    · simpa [Program.wireDepths] using (hBlk6_01 j hj).1
    · simpa [Program.wireDepths] using (hBlk6_01 j hj).2
  have hBlk7 : ∀ (j : ℕ) (hj : j < D.outLen n) (L : ℕ) (hL : L ≤ n),
      (mkProgram (D.S n) (D.linesF n)).depths
        ⟨D.b7 n + j * D.Sn n + L, by
          have hLn := D.n1_le_sn n
          have hmul : (j + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at hmul; dsimp [S, b8]; omega⟩ ≤ D.D0 + 3 := by
    intro j hj L hL
    have hLn := D.n1_le_sn n
    have hdiv : (D.b7 n + j * D.Sn n + L - D.b7 n) / D.Sn n = j := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (D.sn_pos n),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (D.b7 n + j * D.Sn n + L - D.b7 n) % D.Sn n = L := by
      rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [D.depAt, lines_mkProgram]
    have hEq : D.linesF n ⟨D.b7 n + j * D.Sn n + L, by
          have hmul : (j + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at hmul; dsimp [S, b8]; omega⟩ =
        ⟨D.φ (.and 2), fun a =>
          if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
            .gate ⟨D.b2 n + L, by dsimp [b7, b6, b5, b4, b3, b2]; omega⟩
          else if hjL : j < L then
            .gate ⟨D.b6 n + 4 * j + 2, by dsimp [b7]; omega⟩
          else if hjl : j - L < D.outLenG n then
            wireCastLE (by dsimp only; omega) (D.outGW n (j - L) hjl)
          else .gate ⟨0, by dsimp [b7, b6, b5, b4, b3, b2]; omega⟩⟩ := by
      dsimp only [linesF]
      rw [dite_eq_right (by dsimp [b7, b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b7, b6, b5, b4, b3, b2]; omega),
        dite_eq_right (by dsimp [b7, b6, b5, b4]; omega),
        dite_eq_right (by dsimp [b7, b6, b5]; omega),
        dite_eq_right (by dsimp [b7, b6]; omega),
        dite_eq_right (by dsimp [b7]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by
          have hmul : (j + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ hj
          rw [Nat.succ_mul] at hmul; dsimp [b8]; omega),
        dite_eq_left (by rw [hmod]; exact hL)]
      simp only [hdiv, hmod]
    rw [D.lineDepth_congr n hEq]
    dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
    refine Nat.add_le_add_right (foldl_max_le _ 0 (D.D0 + 2) (Nat.zero_le _) fun a => ?_) 1
    split_ifs with h0 hjl hgl
    · simpa [Program.wireDepths] using (D.g2_dep n L hL).trans (by dsimp [D0]; omega)
    · simpa [Program.wireDepths] using hBlk6_2 j (by omega)
    · simpa only [wireCastLE_comp] using (houtG_dep (j - L) hgl).trans (by omega)
    · simpa [Program.wireDepths] using (D.g0_dep n).trans (by dsimp [D0]; omega)
  refine circuit_depth_le_of_forall (D.C n) (D.D0 + 4) fun j => ?_
  change (mkProgram (D.S n) (D.linesF n)).depths ⟨D.b8 n + j.val, _⟩ ≤ D.D0 + 4
  rw [D.depAt, lines_mkProgram]
  have hEq : D.linesF n ⟨D.b8 n + j.val, by dsimp [S]; omega⟩ =
      ⟨D.φ (.or (n + 1)), fun a =>
        let L := Fin.cast (D.φ.arity_eq (.or (n + 1))) a
        .gate ⟨D.b7 n + j.val * D.Sn n + L.val, by
          have hLn := D.n1_le_sn n
          have hLlt : L.val < n + 1 := L.isLt
          have hmul : (j.val + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [b8]; omega⟩⟩ := by
    dsimp only [linesF]
    rw [dite_eq_right (by dsimp [b8, b7, b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b8, b7, b6, b5, b4, b3, b2]; omega),
      dite_eq_right (by dsimp [b8, b7, b6, b5, b4]; omega),
      dite_eq_right (by dsimp [b8, b7, b6, b5]; omega),
      dite_eq_right (by dsimp [b8, b7, b6]; omega),
      dite_eq_right (by dsimp [b8, b7]; omega),
      dite_eq_right (by dsimp [b8]; omega),
      dite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  rw [D.lineDepth_congr n hEq]
  dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
  refine Nat.add_le_add_right (foldl_max_le _ 0 (D.D0 + 3) (Nat.zero_le _) fun a => ?_) 1
  simpa [Program.wireDepths] using hBlk7 j.val j.isLt
    (Fin.cast (D.φ.arity_eq (.or (n + 1))) a).val
    (Nat.le_of_lt_succ (Fin.cast (D.φ.arity_eq (.or (n + 1))) a).isLt)

theorem size_poly (n : ℕ) : (p + 1) * n + D.S n + 3 ≤ (n + 2) ^ D.K' := by
  have hSh_le : D.Sh n ≤ (n + 2) ^ (3 * D.Ks) := by
    simpa [Sh, show 2 * D.Ks + D.Ks = 3 * D.Ks by omega] using powTwo_mul_ell_le_pow D.Ks D.Ks n
  have hSn_le : D.Sn n ≤ (n + 2) ^ 3 := by simpa [Sn] using powTwo_mul_ell_le_pow 1 1 n
  have hCg_le : (D.Cg n).size ≤ (n + 2) ^ D.Kg := by have := D.hWg.size_le n; omega
  have hOg_le : D.outLenG n ≤ (n + 2) ^ D.Kg := D.hWg.outLen_le n
  have hOut_le : D.outLen n ≤ (n + 2) ^ (D.Kg + 1) := by
    dsimp [outLen]
    have h1 : 1 ≤ (n + 2) ^ D.Kg := Nat.one_le_pow _ _ (by omega)
    have h2 : n ≤ (n + 2) ^ D.Kg * (n + 1) := by nlinarith
    rw [pow_succ]; nlinarith
  have h1 : (p + 1) * n + D.S n + 3 ≤ (p + 17) * (n + 2) ^ (D.Kg + 3 * D.Ks + 4) := by
    dsimp only [S, b8, b7, b6, b5, b4, b3, b2]
    have hShM : n * D.Sh n ≤ (n + 2) ^ (3 * D.Ks + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul (by omega) hSh_le
    have hSnM : D.outLen n * D.Sn n ≤ (n + 2) ^ (D.Kg + 4) := by
      calc D.outLen n * D.Sn n ≤ (n + 2) ^ (D.Kg + 1) * (n + 2) ^ 3 :=
            Nat.mul_le_mul hOut_le hSn_le
        _ = (n + 2) ^ (D.Kg + 4) := by rw [← pow_add]
    have ha1 : (n + 2) ^ (3 * D.Ks + 1) ≤ (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have ha2 : (n + 2) ^ (D.Kg + 4) ≤ (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have ha3 : (n + 2) ^ (D.Kg + 1) ≤ (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have ha4 : (n + 2) ^ D.Kg ≤ (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have ha5 : n ≤ (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
      (show n ≤ (n + 2) ^ 1 by simp).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have ha6 : 1 ≤ (n + 2) ^ (D.Kg + 3 * D.Ks + 4) := Nat.one_le_pow _ _ (by omega)
    have hpm : (p + 7) * n ≤ (p + 7) * (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
      Nat.mul_le_mul_left _ ha5
    linarith
  have hp17 : ∀ q : ℕ, q + 17 ≤ 2 ^ (q + 8) := fun q => by
    induction q with
    | zero => decide
    | succ m ih =>
      rw [pow_succ']
      have : 1 ≤ 2 ^ (m + 8) := Nat.one_le_pow _ _ (by decide)
      omega
  calc (p + 1) * n + D.S n + 3
      ≤ (p + 17) * (n + 2) ^ (D.Kg + 3 * D.Ks + 4) := h1
    _ ≤ (n + 2) ^ (p + 8) * (n + 2) ^ (D.Kg + 3 * D.Ks + 4) :=
        Nat.mul_le_mul_right _ ((hp17 p).trans (Nat.pow_le_pow_left (by omega) _))
    _ = (n + 2) ^ D.K' := by rw [← pow_add]; congr 1; dsimp [K']; omega

theorem outLen_le (n : ℕ) : D.outLen n ≤ (n + 2) ^ D.K' := by
  have hs := D.size_poly n; dsimp only [S, b8, b7, b6, b5, b4, b3] at hs; omega

theorem arity_le (n : ℕ) (g : Fin (D.C n).size) :
    σ.Arity ((D.C n).program.lines g).op ≤ (n + 2) ^ D.K' := by
  rcases g with ⟨gv, hgv⟩
  change σ.Arity ((mkProgram (D.S n) (D.linesF n)).lines ⟨gv, hgv⟩).op ≤ (n + 2) ^ D.K'
  rw [lines_mkProgram, Line.mapWires_op]
  have hs := D.size_poly n
  have har : ∀ op, σ.Arity (D.φ op) = op.arity := fun op => D.φ.arity_eq op
  dsimp only [linesF]
  by_cases hg0 : gv = 0
  · rw [dite_eq_left hg0]; dsimp only; rw [har]; exact Nat.zero_le _
  · rw [dite_eq_right hg0]
    by_cases hg1 : gv < D.b2 n
    · rw [dite_eq_left hg1]; dsimp only; rw [har]; exact Nat.one_le_pow _ _ (by omega)
    · rw [dite_eq_right hg1]
      by_cases hg2 : gv < D.b3 n
      · rw [dite_eq_left hg2]
        by_cases hL0 : gv - D.b2 n = 0
        · rw [dite_eq_left hL0]; dsimp only; rw [har]
          dsimp [S, b8, b7, b6, b5, b4, b3, b2, Unbounded.Op.arity] at hs ⊢; omega
        · rw [dite_eq_right hL0]; dsimp only; rw [har]
          dsimp [S, b8, b7, b6, b5, b4, b3, b2, Unbounded.Op.arity] at hs ⊢; omega
      · rw [dite_eq_right hg2]
        by_cases hg3 : gv < D.b4 n
        · rw [dite_eq_left hg3]; dsimp only
          exact (D.hWg.arity_le n _).trans (Nat.pow_le_pow_right (by omega) (by dsimp [K']; omega))
        · rw [dite_eq_right hg3]
          by_cases hg4 : gv < D.b5 n
          · rw [dite_eq_left hg4]
            by_cases hr : (gv - D.b4 n) % D.Sh n < (D.C0 n).size
            · rw [dite_eq_left hr]; dsimp only
              exact (D.hW0.arity_le n _).trans
                (Nat.pow_le_pow_right (by omega) (by dsimp [K', Ks]; omega))
            · rw [dite_eq_right hr]; dsimp only; rw [har]; exact Nat.zero_le _
          · rw [dite_eq_right hg4]
            by_cases hg5 : gv < D.b6 n
            · rw [dite_eq_left hg5]
              by_cases hr : (gv - D.b5 n) % D.Sh n < (D.C1 n).size
              · rw [dite_eq_left hr]; dsimp only
                exact (D.hW1.arity_le n _).trans
                  (Nat.pow_le_pow_right (by omega) (by dsimp [K', Ks]; omega))
              · rw [dite_eq_right hr]; dsimp only; rw [har]; exact Nat.zero_le _
            · rw [dite_eq_right hg5]
              by_cases hg6 : gv < D.b7 n
              · rw [dite_eq_left hg6]
                by_cases hr0 : (gv - D.b6 n) % 4 = 0
                · rw [dite_eq_left hr0]; dsimp only; rw [har]; dsimp [Unbounded.Op.arity]; omega
                · rw [dite_eq_right hr0]
                  by_cases hr1 : (gv - D.b6 n) % 4 = 1
                  · rw [dite_eq_left hr1]; dsimp only; rw [har]; dsimp [Unbounded.Op.arity]; omega
                  · rw [dite_eq_right hr1]
                    by_cases hr2 : (gv - D.b6 n) % 4 = 2
                    · rw [dite_eq_left hr2]; dsimp only; rw [har]; dsimp [Unbounded.Op.arity]; omega
                    · rw [dite_eq_right hr2]; dsimp only; rw [har]
                      dsimp [Unbounded.Op.arity]; omega
              · rw [dite_eq_right hg6]
                by_cases hg7 : gv < D.b8 n
                · rw [dite_eq_left hg7]
                  by_cases hL : (gv - D.b7 n) % D.Sn n ≤ n
                  · rw [dite_eq_left hL]; dsimp only; rw [har]; dsimp [Unbounded.Op.arity]; omega
                  · rw [dite_eq_right hL]; dsimp only; rw [har]; dsimp [Unbounded.Op.arity]; omega
                · rw [dite_eq_right hg7]; dsimp only; rw [har]
                  dsimp [S, b8, b7, b6, b5, b4, b3, b2, Unbounded.Op.arity] at hs ⊢; omega

/-! ### Offset and Component Equation Lemmas -/

theorem Sn_eq (n : ℕ) : D.Sn n = 2 ^ (ell n + 1) := rfl

theorem b2_eq (n : ℕ) : D.b2 n = 1 + n := rfl

theorem b3_eq (n : ℕ) : D.b3 n = 2 + 2 * n := rfl

theorem Sh_eq (n : ℕ) : D.Sh n = 2 ^ (D.Ks * ell n + D.Ks) := rfl

theorem outLen_eq (n : ℕ) : D.outLen n = n + D.outLenG n := rfl

theorem b4_eq (n : ℕ) : D.b4 n = D.b3 n + (D.Cg n).size := rfl

theorem b5_eq (n : ℕ) : D.b5 n = D.b4 n + n * D.Sh n := rfl

theorem b6_eq (n : ℕ) : D.b6 n = D.b5 n + n * D.Sh n := rfl

theorem b7_eq (n : ℕ) : D.b7 n = D.b6 n + 4 * n := rfl

theorem b8_eq (n : ℕ) : D.b8 n = D.b7 n + D.outLen n * D.Sn n := rfl

theorem S_eq (n : ℕ) : D.S n = D.b8 n + D.outLen n := rfl

theorem C_eq (n : ℕ) : D.C n = ⟨mkProgram (D.S n) (D.linesF n), D.outsF n⟩ := rfl

theorem C_size (n : ℕ) : (D.C n).size = D.S n := rfl

theorem C_program (n : ℕ) : (D.C n).program = mkProgram (D.S n) (D.linesF n) := rfl

theorem C_outputs (n : ℕ) : (D.C n).outputs = D.outsF n := rfl

theorem outsF_eq (n : ℕ) (j : Fin (D.outLen n)) :
    D.outsF n j = .gate ⟨D.b8 n + j.val, by dsimp [S]; omega⟩ := rfl

theorem shiftIn_eq (n k : ℕ) (idx : Fin ((p + 1) * n)) :
    D.shiftIn n k idx =
      if idx.val < n then
        if hk : idx.val + k + 1 < n then
          .input ⟨idx.val + k + 1, by
            have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
        else .gate ⟨0, Nat.zero_lt_one⟩
      else .input idx := rfl

theorem out0W_eq (n k : ℕ) (hk : k < n) :
    D.out0W n k hk =
      if h0 : 0 < D.outLen0 n then
        match (D.C0 n).outputs ⟨0, h0⟩ with
        | .input idx => wireCastLE (by dsimp [b6, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)
        | .gate m => .gate ⟨D.b4 n + k * D.Sh n + m.val, by
            have hm := m.isLt; have hc := D.c0_le_sh n; dsimp [b6, b5]; nlinarith⟩
      else .gate ⟨0, by dsimp [b6, b5, b4, b3, b2]; omega⟩ := rfl

theorem out1W_eq (n k : ℕ) (hk : k < n) :
    D.out1W n k hk =
      if h1 : 0 < D.outLen1 n then
        match (D.C1 n).outputs ⟨0, h1⟩ with
        | .input idx => wireCastLE (by dsimp [b6, b5, b4, b3, b2]; omega) (D.shiftIn n k idx)
        | .gate m => .gate ⟨D.b5 n + k * D.Sh n + m.val, by
            have hm := m.isLt; have hc := D.c1_le_sh n; dsimp [b6]; nlinarith⟩
      else .gate ⟨0, by dsimp [b6, b5, b4, b3, b2]; omega⟩ := rfl

theorem outGW_eq (n r : ℕ) (hr : r < D.outLenG n) :
    D.outGW n r hr =
      match (D.Cg n).outputs ⟨r, hr⟩ with
      | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
      | .gate m => .gate ⟨D.b3 n + m.val, by
          have hm := m.isLt; dsimp [b7, b6, b5, b4]; omega⟩ := rfl

theorem linesF_zero (n : ℕ) (g : Fin (D.S n)) (hg0 : g.val = 0) :
    D.linesF n g = ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩ := by
  dsimp only [linesF]; rw [dite_eq_left hg0]

theorem linesF_lt_b2 (n : ℕ) (g : Fin (D.S n)) (hg0 : g.val ≠ 0) (hg1 : g.val < D.b2 n) :
    D.linesF n g = ⟨D.φ .not, fun _ => .input ⟨g.val - 1, by
      have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
      dsimp [b2] at hg1; omega⟩⟩ := by
  dsimp only [linesF]; rw [dite_eq_right hg0, dite_eq_left hg1]

theorem linesF_eq_blocks (n : ℕ) (g : Fin (D.S n)) :
    D.linesF n g =
      if hg0 : g.val = 0 then
        ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
      else if hg1 : g.val < D.b2 n then
        ⟨D.φ .not, fun _ => .input ⟨g.val - 1, by
          have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
          dsimp [b2] at hg1; omega⟩⟩
      else if hg2 : g.val < D.b3 n then
        let L := g.val - D.b2 n
        if hL0 : L = 0 then
          ⟨D.φ (.and n), fun a =>
            let i := Fin.cast (D.φ.arity_eq (.and n)) a
            .gate ⟨1 + i.val, by have hi : i.val < n := i.isLt; dsimp [b2] at hg1 L hL0; omega⟩⟩
        else
          let k := L - 1
          ⟨D.φ (.and (n - k)), fun a =>
            let i := Fin.cast (D.φ.arity_eq (.and (n - k))) a
            if i.val = 0 then .input ⟨k, by
              have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p)
              have hb2 : D.b2 n = 1 + n := rfl
              dsimp [b2, b3] at hg1 hg2; dsimp only [L, k]; omega⟩
            else .gate ⟨1 + (k + i.val), by
              have hi : i.val < n - k := i.isLt; dsimp [b2, b3] at hg1 hg2 L k; omega⟩⟩
      else if hg3 : g.val < D.b4 n then
        let r : Fin (D.Cg n).size := ⟨g.val - D.b3 n, by dsimp [b4] at hg3; omega⟩
        let line := (D.Cg n).program.lines r
        ⟨line.op, fun a =>
          match hw : line.wires a with
          | .input i => .input ⟨n + i.val, by have := i.isLt; rw [Nat.succ_mul]; omega⟩
          | .gate m => .gate ⟨D.b3 n + m.val, by
              have hlt := program_lines_wire_lt (D.Cg n).program r a m hw
              dsimp [r] at hlt; omega⟩⟩
      else if hg4 : g.val < D.b5 n then
        let k := (g.val - D.b4 n) / D.Sh n
        let r := (g.val - D.b4 n) % D.Sh n
        if hr : r < (D.C0 n).size then
          let line := (D.C0 n).program.lines ⟨r, hr⟩
          ⟨line.op, fun a =>
            match hw : line.wires a with
            | .input idx =>
                wireCastLE (by dsimp [b4, b3, b2] at hg3; omega) (D.shiftIn n k idx)
            | .gate m => .gate ⟨D.b4 n + k * D.Sh n + m.val, by
                have hlt := program_lines_wire_lt (D.C0 n).program ⟨r, hr⟩ a m hw
                have hdiv := Nat.div_add_mod (g.val - D.b4 n) (D.Sh n)
                rw [mul_comm] at hdiv; dsimp only [k, r] at hlt ⊢; omega⟩⟩
        else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
      else if hg5 : g.val < D.b6 n then
        let k := (g.val - D.b5 n) / D.Sh n
        let r := (g.val - D.b5 n) % D.Sh n
        if hr : r < (D.C1 n).size then
          let line := (D.C1 n).program.lines ⟨r, hr⟩
          ⟨line.op, fun a =>
            match hw : line.wires a with
            | .input idx =>
                wireCastLE (by dsimp [b5, b4, b3, b2] at hg4; omega) (D.shiftIn n k idx)
            | .gate m => .gate ⟨D.b5 n + k * D.Sh n + m.val, by
                have hlt := program_lines_wire_lt (D.C1 n).program ⟨r, hr⟩ a m hw
                have hdiv := Nat.div_add_mod (g.val - D.b5 n) (D.Sh n)
                rw [mul_comm] at hdiv; dsimp only [k, r] at hlt ⊢; omega⟩⟩
        else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
      else if hg6 : g.val < D.b7 n then
        let j := (g.val - D.b6 n) / 4
        let r := (g.val - D.b6 n) % 4
        have hjlt : j < n := by dsimp [b7] at hg6; omega
        if hr0 : r = 0 then
          ⟨D.φ (.and 2), fun a =>
            if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
              .input ⟨j, by
                have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
            else wireCastLE (by omega) (D.out1W n j hjlt)⟩
        else if hr1 : r = 1 then
          ⟨D.φ (.and 2), fun a =>
            if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
              .gate ⟨1 + j, by dsimp [b6, b5, b4, b3, b2] at hg5; omega⟩
            else wireCastLE (by omega) (D.out0W n j hjlt)⟩
        else if hr2 : r = 2 then
          ⟨D.φ (.or 2), fun a =>
            if (Fin.cast (D.φ.arity_eq (.or 2)) a).val = 0 then
              .gate ⟨D.b6 n + 4 * j, by omega⟩
            else .gate ⟨D.b6 n + 4 * j + 1, by omega⟩⟩
        else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
      else if hg7 : g.val < D.b8 n then
        let j := (g.val - D.b7 n) / D.Sn n
        let L := (g.val - D.b7 n) % D.Sn n
        if hL : L ≤ n then
          ⟨D.φ (.and 2), fun a =>
            if (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0 then
              .gate ⟨D.b2 n + L, by dsimp [b7, b6, b5, b4, b3, b2] at hg6 ⊢; omega⟩
            else if hjL : j < L then
              .gate ⟨D.b6 n + 4 * j + 2, by dsimp [b7] at hg6; omega⟩
            else if hjl : j - L < D.outLenG n then
              wireCastLE (by omega) (D.outGW n (j - L) hjl)
            else .gate ⟨0, by omega⟩⟩
        else ⟨D.φ (.or 0), fun a => Fin.elim0 (Fin.cast (D.φ.arity_eq (.or 0)) a)⟩
      else
        let j := g.val - D.b8 n
        ⟨D.φ (.or (n + 1)), fun a =>
          let L := Fin.cast (D.φ.arity_eq (.or (n + 1))) a
          .gate ⟨D.b7 n + j * D.Sn n + L.val, by
            have hg := g.isLt
            have hj : j < D.outLen n := by dsimp [S] at hg; omega
            have hLn := D.n1_le_sn n
            have hLlt : L.val < n + 1 := L.isLt
            dsimp [b8] at hg7
            have hmul : (j + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ hj
            rw [Nat.succ_mul] at hmul
            omega⟩⟩ := rfl

end CRNCircuitBuilder

end Papers.arxiv_2508_19392
