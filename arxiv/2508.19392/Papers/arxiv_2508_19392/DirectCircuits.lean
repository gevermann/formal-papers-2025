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

public import Papers.arxiv_2508_19392.TCDLEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Circuit Completeness (`ACDL_C`, `TCDL_C`) and General-DAG Evaluation

Formalizes Section 3.4 of `arXiv:2508.19392` (`ArXiv_TCS.tex:2318-2508`) and general-DAG
constant-depth circuit evaluation on `Cslib.Circuits.Circuit`:

- Polynomial bit-length growth (`PolyBitBounded`) for `ACDLRel` / `TCDLRel` algebras, yielding
  **Lemma 3.35** (`lemma_min_ACDLRel`, `ArXiv_TCS.tex:2378-2381`) for arbitrary `g, h` in the
  relativized algebra.
- Normal-form alternating `AC` circuits (`NormalFormACCircuitFamily`) and **Proposition 3.34**
  (`prop_dirACDL`, `ArXiv_TCS.tex:2370-2372`): every function computable by a polynomial-size
  constant-depth normal-form `AC` circuit family belongs to `ACDLRel F.circOracles`.
- Normal-form `TC` circuits with majority gates (`NormalFormTCCircuitFamily`) and
  **Proposition 3.37** (`prop_dirTCDL`, `ArXiv_TCS.tex:2482-2484`), together with compiling
  counterexamples for the reversed sign and swapped `if`-branches in `ArXiv_TCS.tex:2499, 2503`.
- General-DAG constant-depth evaluation on `Cslib.Circuits.Circuit Unbounded.signature` (in
  `ACDL`, `eval_unbounded_circuit_mem_ACDL`) and `Cslib.Circuits.Circuit Unbounded.extSignature`
  with `majority` (in `TCDLStar`, `eval_majority_circuit_mem_TCDLStar`), assuming the circuit's
  direct connection functions lie in `ACDL`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset

/-! ### Polynomial bit-length growth and Lemma 3.35 (`lemma:min`) -/

/-- A function `f : ℕ^p → ℕ` has polynomial bit-length growth if `ℓ(f(x)) ≤ (∑ ℓ(x_i) + 2)^c`. -/
@[expose] def PolyBitBounded {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ c : ℕ, ∀ x, ell (f x) ≤ (∑ i : Fin p, ell (x i) + 2) ^ c

/-- Every basic function in `base` has polynomial bit-length growth. -/
@[expose] def BasePolyBitBounded (base : FuncClass) : Prop :=
  ∀ p f, f ∈ base p → PolyBitBounded f

private theorem ell_lenODE2_le {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : ℕ → (Fin p → ℕ) → ℕ}
    (hh : ∀ t y, h t y ≤ 1) (x : ℕ) (y : Fin p → ℕ) :
    ell (lenODE2 g k h x y) ≤ ell (g y) + ell (k y) * ell x + ell x + 2 := by
  by_cases hk0 : k y = 0
  · rw [lenODE2_eq_of_k_zero _ _ _ _ hk0]
    have hsum : ∑ u ∈ range (ell x), h (alpha u) y ≤ ell x := by
      calc ∑ u ∈ range (ell x), h (alpha u) y
          ≤ ∑ _u ∈ range (ell x), 1 := Finset.sum_le_sum fun u _ => hh _ _
        _ = ell x := by simp
    have hlt : g y + ∑ u ∈ range (ell x), h (alpha u) y <
        2 ^ (ell (g y) + ell x + 1) := by
      have hg : g y < 2 ^ ell (g y) := lt_two_pow_ell (g y)
      have hx : ell x < 2 ^ ell x := Nat.lt_two_pow_self
      have h1 : 2 ^ ell (g y) ≤ 2 ^ (ell (g y) + ell x) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ ell x ≤ 2 ^ (ell (g y) + ell x) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ']; omega
    exact (ell_le_iff.mpr hlt).trans (by omega)
  · rw [lenODE2_eq_sum]
    set c := ell (k y)
    set L := ell x
    have hc : 1 ≤ c := ell_pos_iff.mpr (Nat.pos_of_ne_zero hk0)
    have hsum_lt : ∑ u ∈ range L, 2 ^ (c * (L - u - 1)) * h (alpha u) y < 2 ^ (c * L) := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ]
        have hstep : ∑ u ∈ range L, 2 ^ (c * (L + 1 - u - 1)) * h (alpha u) y =
            2 ^ c * ∑ u ∈ range L, 2 ^ (c * (L - u - 1)) * h (alpha u) y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hult : u < L := Finset.mem_range.mp hu
          rw [show c * (L + 1 - u - 1) = c + c * (L - u - 1) by
            have : L + 1 - u - 1 = 1 + (L - u - 1) := by omega
            rw [this, mul_add, mul_one], pow_add]
          ring
        rw [hstep, show L + 1 - L - 1 = 0 by omega, mul_zero, pow_zero, one_mul]
        have hlast : h (alpha L) y ≤ 1 := hh _ _
        have h2c : 2 ≤ 2 ^ c := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hc
        have hpow : 2 ^ (c * (L + 1)) = 2 ^ c * 2 ^ (c * L) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
        rw [hpow]
        nlinarith
    have hlt : 2 ^ (c * L) * g y + ∑ u ∈ range L, 2 ^ (c * (L - u - 1)) * h (alpha u) y <
        2 ^ (ell (g y) + c * L + 1) := by
      have hg : g y < 2 ^ ell (g y) := lt_two_pow_ell (g y)
      have hprod : 2 ^ (c * L) * g y + 2 ^ (c * L) ≤ 2 ^ ell (g y) * 2 ^ (c * L) := by
        have : (g y + 1) * 2 ^ (c * L) ≤ 2 ^ ell (g y) * 2 ^ (c * L) :=
          Nat.mul_le_mul_right _ hg
        linarith
      rw [← pow_add] at hprod
      have hpow : 2 ^ (ell (g y) + c * L) < 2 ^ (ell (g y) + c * L + 1) := by
        rw [pow_succ']; have := Nat.two_pow_pos (ell (g y) + c * L); omega
      omega
    exact (ell_le_iff.mpr hlt).trans (by omega)

theorem polyBitBounded_acdlBase : BasePolyBitBounded acdlBase := by
  intro p f hf
  match p with
  | 0 =>
    rcases hf with rfl | rfl
    · exact ⟨0, fun _ => by simp⟩
    · exact ⟨0, fun _ => by simp⟩
  | 1 =>
    rcases hf with rfl | rfl | rfl
    · refine ⟨1, fun x => ?_⟩
      have h : ell (ell (x 0)) ≤ ell (x 0) := ell_le_iff.mpr Nat.lt_two_pow_self
      simp only [Fin.sum_univ_one, pow_one]; omega
    · refine ⟨0, fun x => ?_⟩
      have : sgNat (x 0) ≤ 1 := by rw [sgNat_eq_ite]; split_ifs <;> omega
      have : ell (sgNat (x 0)) ≤ 1 := ell_le_iff.mpr (by omega)
      simpa using this
    · refine ⟨1, fun x => ?_⟩
      have h : ell (x 0 / 2) ≤ ell (x 0) := ell_mono (Nat.div_le_self _ _)
      simp only [Fin.sum_univ_one, pow_one]; omega
  | 2 =>
    rcases hf with rfl | rfl
    · refine ⟨1, fun x => ?_⟩
      have hlt : x 0 + x 1 < 2 ^ (ell (x 0) + ell (x 1) + 1) := by
        have h0 := lt_two_pow_ell (x 0)
        have h1 := lt_two_pow_ell (x 1)
        have h0' : 2 ^ ell (x 0) ≤ 2 ^ (ell (x 0) + ell (x 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h1' : 2 ^ ell (x 1) ≤ 2 ^ (ell (x 0) + ell (x 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ']; omega
      have hell := ell_le_iff.mpr hlt
      simp only [Fin.sum_univ_two, pow_one]; omega
    · refine ⟨1, fun x => ?_⟩
      have h : ell (x 0 - x 1) ≤ ell (x 0) := ell_mono (Nat.sub_le _ _)
      simp only [Fin.sum_univ_two, pow_one]; omega
  | _ + 3 => exact hf.elim

theorem basePolyBitBounded_union {A B : FuncClass}
    (hA : BasePolyBitBounded A) (hB : BasePolyBitBounded B) :
    BasePolyBitBounded (unionBase A B) := fun p f hf =>
  hf.elim (hA p f) (hB p f)

/-- Every function in `ACDLRel O` or `TCDLRel O` has polynomial bit-length growth whenever every
oracle in `O` does. -/
theorem polyBitBounded_of_generated {base : FuncClass} {S : SchemaFlags}
    (hBase : BasePolyBitBounded base)
    (hNoCRN : S.hasCRN = false) (hNo1 : S.hasODE1 = false) (hNoWk : S.hasWkODE2 = false)
    (hNo4 : S.hasODE4 = false) (hNo1S : S.hasODE1Star = false)
    {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    PolyBitBounded f := by
  induction hf with
  | basic h => exact hBase _ _ h
  | @proj p i =>
    refine ⟨1, fun x => ?_⟩
    dsimp only
    have hle : ell (x i) ≤ ∑ j : Fin p, ell (x j) :=
      Finset.single_le_sum (f := fun j : Fin p => ell (x j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [pow_one]; omega
  | @comp p q f gs _ _ ihf ihg =>
    rcases ihf with ⟨cf, hcf⟩
    choose cgs hcgs using ihg
    let C : ℕ := Finset.univ.sup cgs
    refine ⟨cf * (C + q + 2), fun x => ?_⟩
    set B := ∑ i : Fin p, ell (x i) + 2
    have hB2 : 2 ≤ B := by dsimp only [B]; omega
    have hgs_le : ∀ j : Fin q, ell (gs j x) ≤ B ^ C := fun j =>
      (hcgs j x).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup (Finset.mem_univ j)))
    have hsum : ∑ j : Fin q, ell (gs j x) + 2 ≤ B ^ (C + q + 2) := by
      have h1 : ∑ j : Fin q, ell (gs j x) + 2 ≤ q * B ^ C + 2 := by
        have : ∑ j : Fin q, ell (gs j x) ≤ ∑ _j : Fin q, B ^ C :=
          Finset.sum_le_sum fun j _ => hgs_le j
        simpa using this
      have h2 : q + 2 ≤ B ^ (q + 2) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB2 _)
      have h3 : q * B ^ C + 2 ≤ (q + 2) * B ^ C := by
        have : 1 ≤ B ^ C := Nat.one_le_pow _ _ (by omega)
        nlinarith
      calc ∑ j : Fin q, ell (gs j x) + 2 ≤ (q + 2) * B ^ C := h1.trans h3
        _ ≤ B ^ (q + 2) * B ^ C := Nat.mul_le_mul_right _ h2
        _ = B ^ (C + q + 2) := by rw [← pow_add, show q + 2 + C = C + q + 2 by omega]
    calc ell (f (fun j => gs j x))
        ≤ (∑ j : Fin q, ell (gs j x) + 2) ^ cf := hcf _
      _ ≤ (B ^ (C + q + 2)) ^ cf := Nat.pow_le_pow_left hsum cf
      _ = B ^ (cf * (C + q + 2)) := by rw [← pow_mul, mul_comm]
  | crn h => rw [hNoCRN] at h; cases h
  | ode1 h => rw [hNo1] at h; cases h
  | wkOde2 h => rw [hNoWk] at h; cases h
  | ode4 h => rw [hNo4] at h; cases h
  | ode1Star h => rw [hNo1S] at h; cases h
  | @ode2 p g k h f _ _ _ _ his ihg ihk _ =>
    rcases ihg with ⟨cg, hcg⟩
    rcases ihk with ⟨ck, hck⟩
    refine ⟨cg + ck + 3, fun v => ?_⟩
    set B := ∑ i : Fin (p + 1), ell (v i) + 2
    have hB2 : 2 ≤ B := by dsimp only [B]; omega
    have htail : ∑ i : Fin p, ell (Fin.tail v i) + 2 ≤ B := by
      dsimp only [B, Fin.tail]; rw [Fin.sum_univ_succ]; omega
    have hv0 : ell (v 0) ≤ B := by dsimp only [B]; rw [Fin.sum_univ_succ]; omega
    have hg : ell (g (Fin.tail v)) ≤ B ^ cg :=
      (hcg _).trans (Nat.pow_le_pow_left htail cg)
    have hk : ell (k (Fin.tail v)) ≤ B ^ ck :=
      (hck _).trans (Nat.pow_le_pow_left htail ck)
    dsimp only
    rw [his.eq_lenODE2]
    have hle := ell_lenODE2_le (g := g) (k := k) (h := fun x y => h (Fin.cons x y))
      his.1.1 (v 0) (Fin.tail v)
    have hpow1 : B ^ cg ≤ B ^ (cg + ck + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : B ^ ck * B ≤ B ^ (cg + ck + 1) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : B + 2 ≤ 2 * B ^ (cg + ck + 1) := by
      have : B ≤ B ^ (cg + ck + 1) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (cg + ck + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hprod : ell (k (Fin.tail v)) * ell (v 0) ≤ B ^ ck * B := Nat.mul_le_mul hk hv0
    have h4 : 4 * B ^ (cg + ck + 1) ≤ B ^ (cg + ck + 3) := by
      have : 4 ≤ B ^ 2 := by nlinarith
      calc 4 * B ^ (cg + ck + 1) ≤ B ^ 2 * B ^ (cg + ck + 1) := Nat.mul_le_mul_right _ this
        _ = B ^ (cg + ck + 3) := by rw [← pow_add]; congr 1; omega
    omega
  | @ode2Star p g k h f _ _ _ _ his ihg ihk _ =>
    rcases ihg with ⟨cg, hcg⟩
    rcases ihk with ⟨ck, hck⟩
    refine ⟨cg + ck + 3, fun v => ?_⟩
    set B := ∑ i : Fin (p + 1), ell (v i) + 2
    have hB2 : 2 ≤ B := by dsimp only [B]; omega
    have htail : ∑ i : Fin p, ell (Fin.tail v i) + 2 ≤ B := by
      dsimp only [B, Fin.tail]; rw [Fin.sum_univ_succ]; omega
    have hv0 : ell (v 0) ≤ B := by dsimp only [B]; rw [Fin.sum_univ_succ]; omega
    have hg : ell (g (Fin.tail v)) ≤ B ^ cg :=
      (hcg _).trans (Nat.pow_le_pow_left htail cg)
    have hk : ell (k (Fin.tail v)) ≤ B ^ ck :=
      (hck _).trans (Nat.pow_le_pow_left htail ck)
    dsimp only
    rw [his.eq_lenODE2]
    have hle := ell_lenODE2_le (g := g) (k := k) (h := fun x y => h (Fin.cons x y))
      his.1 (v 0) (Fin.tail v)
    have hpow1 : B ^ cg ≤ B ^ (cg + ck + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : B ^ ck * B ≤ B ^ (cg + ck + 1) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hpow3 : B + 2 ≤ 2 * B ^ (cg + ck + 1) := by
      have : B ≤ B ^ (cg + ck + 1) := by
        calc B = B ^ 1 := (pow_one B).symm
          _ ≤ B ^ (cg + ck + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hprod : ell (k (Fin.tail v)) * ell (v 0) ≤ B ^ ck * B := Nat.mul_le_mul hk hv0
    have h4 : 4 * B ^ (cg + ck + 1) ≤ B ^ (cg + ck + 3) := by
      have : 4 ≤ B ^ 2 := by nlinarith
      calc 4 * B ^ (cg + ck + 1) ≤ B ^ 2 * B ^ (cg + ck + 1) := Nat.mul_le_mul_right _ this
        _ = B ^ (cg + ck + 3) := by rw [← pow_add]; congr 1; omega
    omega
  | @ode3 p g f _ _ his ihg =>
    rcases ihg with ⟨cg, hcg⟩
    refine ⟨cg, fun v => ?_⟩
    dsimp only
    rw [his.eq_lenODE3, lenODE3_eq_div_pow]
    have hle : ell (g (Fin.tail v) / 2 ^ ell (v 0)) ≤ ell (g (Fin.tail v)) :=
      ell_mono (Nat.div_le_self _ _)
    have htail : ∑ i : Fin p, ell (Fin.tail v i) + 2 ≤ ∑ i : Fin (p + 1), ell (v i) + 2 := by
      dsimp only [Fin.tail]; rw [Fin.sum_univ_succ]; omega
    exact hle.trans ((hcg _).trans (Nat.pow_le_pow_left htail cg))

/-- Comparison operator `▷ ∈ {<, ≤, >, ≥, =}` in Lemma 3.35 (`ArXiv_TCS.tex:2380`). -/
inductive RelOp : Type
  | lt | le | gt | ge | eq
  deriving DecidableEq

/-- Semantics of a comparison operator `RelOp` on `ℕ`. -/
@[expose] def RelOp.eval : RelOp → ℕ → ℕ → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => b < a
  | .ge, a, b => b ≤ a
  | .eq, a, b => a = b

instance (op : RelOp) (a b : ℕ) : Decidable (op.eval a b) := by
  cases op <;> dsimp only [RelOp.eval] <;> infer_instance

/-- Indicator `if op.eval (a x) (b x) then 1 else 0` in any `HasACDLCore` algebra. -/
theorem HasACDLCore.relOpInd {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} (op : RelOp) {a b : (Fin p → ℕ) → ℕ}
    (ha : Generated base S a) (hb : Generated base S b) :
    Generated base S (fun x => if op.eval (a x) (b x) then 1 else 0) := by
  cases op with
  | lt => exact H.ltInd ha hb
  | le => exact H.leInd ha hb
  | gt => exact H.ltInd hb ha
  | ge => exact H.leInd hb ha
  | eq => exact H.eqInd ha hb

/-- Sum of `2^(ℓ(x_i))` smash-clock bounding `∑ i, ℓ(x_i) + 2` inside any `HasACDLCore` algebra. -/
theorem tupleClock_gen {base : FuncClass} {S : SchemaFlags}
    (H : HasACDLCore base S) (p : ℕ) :
    ∃ T : (Fin p → ℕ) → ℕ, Generated base S T ∧
      ∀ x, ∑ i : Fin p, ell (x i) + 2 ≤ ell (T x) := by
  induction p with
  | zero =>
    refine ⟨fun _ => 2, H.const 0 2, fun _ => by
      simp only [univ_eq_empty, sum_empty, zero_add]; decide⟩
  | succ p ih =>
    rcases ih with ⟨T, hT, hTge⟩
    let T' : (Fin (p + 1) → ℕ) → ℕ := fun x =>
      smash (2 ^ ell (2 * x 0 + 1)) (2 ^ ell (2 * T (Fin.tail x) + 1))
    refine ⟨T', H.smash (H.twoPowEll (H.binSucc1 (.proj 0)))
        (H.twoPowEll (H.binSucc1 (Generated.reindex hT Fin.succ))), fun x => ?_⟩
    have h1 := hTge (Fin.tail x)
    dsimp only [T']
    rw [smash, ell_two_mul_add_one, ell_two_mul_add_one, ell_two_pow, ell_two_pow, ell_two_pow,
      Fin.sum_univ_succ]
    change ell (x 0) + ∑ i : Fin p, ell (Fin.tail x i) + 2 ≤ _
    nlinarith

/-- Bounded minimum for `{0, 1}`-valued `g` in any `HasACDLCore` algebra. -/
theorem boundedMin01_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {M B d : (Fin p → ℕ) → ℕ} {g P : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hB : Generated base S B)
    (hg : Generated base S g) (hP : Generated base S P) (hd : Generated base S d)
    (hBM : ∀ x, B x ≤ ell (M x)) (hg01 : ∀ i x, g (Fin.cons i x) ≤ 1) :
    Generated base S (fun x =>
      boundedMinVal (B x) (fun i => g (Fin.cons i x)) (fun i => P (Fin.cons i x)) (d x)) :=
  H.boundedMin_gen hM (H.const p 2) hB hd hg hP hBM (fun i x _ _ => by
    have := hg01 i x
    have h2 : ell 2 = 2 := by decide
    rw [h2]; omega)

private theorem pow_le_polyClock_exp (S B cg k : ℕ) (hB : 1 ≤ B) (hS : S ≤ B ^ (k + 2)) :
    S ^ cg ≤ B ^ (cg * (k + 2) + 1) := by
  calc S ^ cg ≤ (B ^ (k + 2)) ^ cg := Nat.pow_le_pow_left hS cg
    _ = B ^ (cg * (k + 2)) := by rw [← pow_mul, mul_comm]
    _ ≤ B ^ (cg * (k + 2) + 1) := Nat.pow_le_pow_right hB (Nat.le_succ _)

/-- **Lemma 3.35** (`lemma:min`, `ArXiv_TCS.tex:2378-2381`): For any `g, h` in `ACDLRel O`
(or `TCDLRel O`, whenever `O` has polynomial bit-length growth), `k ∈ ℕ`, `▷ ∈ {<, ≤, >, ≥, =}`,
and `j ∈ ℕ`, the bounded minimum `min_{i ≤ ℓ(x₀)^k} { g(i, x) : h(i, x) ▷ j }` lies in the
same algebra. -/
theorem lemma_min_rel {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    (hPolyBase : BasePolyBitBounded base)
    (hNoCRN : S.hasCRN = false) (hNo1 : S.hasODE1 = false) (hNoWk : S.hasWkODE2 = false)
    (hNo4 : S.hasODE4 = false) (hNo1S : S.hasODE1Star = false)
    {p : ℕ} (k : ℕ) (op : RelOp) (j : ℕ)
    {g h : (Fin (p + 2) → ℕ) → ℕ} {d : (Fin (p + 1) → ℕ) → ℕ}
    (hg : Generated base S g) (hh : Generated base S h) (hd : Generated base S d) :
    Generated base S (fun x : Fin (p + 1) → ℕ =>
      boundedMinVal (ell (x 0) ^ k) (fun i => g (Fin.cons i x))
        (fun i => if op.eval (h (Fin.cons i x)) j then 1 else 0) (d x)) := by
  obtain ⟨cg, hcg⟩ := polyBitBounded_of_generated hPolyBase hNoCRN hNo1 hNoWk hNo4 hNo1S hg
  obtain ⟨T, hT, hTge⟩ := tupleClock_gen H (p + 1)
  have hM : Generated base S (fun x : Fin (p + 1) → ℕ => polyClock (k + 1) (x 0)) :=
    H.polyClock_gen (k + 1) (.proj 0)
  have hBM : ∀ x : Fin (p + 1) → ℕ, ell (x 0) ^ k ≤ ell (polyClock (k + 1) (x 0)) := fun x => by
    have h1 := ell_polyClock_ge (k + 1) (x 0)
    calc ell (x 0) ^ k ≤ (ell (x 0) + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      _ ≤ (ell (x 0) + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ell (polyClock (k + 1) (x 0)) := h1
  have hN : Generated base S
      (fun x : Fin (p + 1) → ℕ => polyClock (cg * (k + 2) + 1) (2 * T x + 1)) :=
    H.polyClock_gen (cg * (k + 2) + 1) (H.binSucc1 hT)
  have hB : Generated base S (fun x : Fin (p + 1) → ℕ => ell (x 0) ^ k) :=
    H.ellPow_gen k (.proj 0)
  have hP : Generated base S (fun v : Fin (p + 2) → ℕ => if op.eval (h v) j then 1 else 0) :=
    H.relOpInd op hh (H.const (p + 2) j)
  refine H.boundedMin_gen hM hN hB hd hg hP hBM (fun i x hi _ => ?_)
  have h1 := hcg (Fin.cons i x)
  have h2 := hTge x
  have h3 := ell_polyClock_ge (cg * (k + 2) + 1) (2 * T x + 1)
  have h4 : ell (2 * T x + 1) = ell (T x) + 1 := ell_two_mul_add_one _
  have hi_ell : ell i ≤ (ell (T x)) ^ (k + 1) := by
    have hx0 : ell (x 0) ≤ ell (T x) := by
      have : ell (x 0) ≤ ∑ r : Fin (p + 1), ell (x r) :=
        Finset.single_le_sum (f := fun r : Fin (p + 1) => ell (x r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (p + 1)))
      omega
    have hTge2 : 2 ≤ ell (T x) := by omega
    calc ell i ≤ i := ell_le_iff.mpr Nat.lt_two_pow_self
      _ ≤ ell (x 0) ^ k := hi
      _ ≤ ell (T x) ^ k := Nat.pow_le_pow_left hx0 k
      _ ≤ ell (T x) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum_le : ∑ r : Fin (p + 2), ell ((Fin.cons i x : Fin (p + 2) → ℕ) r) + 2 ≤
      (ell (2 * T x + 1) + 1) ^ (k + 2) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hT2 : 2 ≤ ell (T x) := by omega
    have hpow : 2 * ell (T x) ^ (k + 1) ≤ (ell (T x) + 2) ^ (k + 2) := by
      calc 2 * ell (T x) ^ (k + 1) ≤ (ell (T x) + 2) * (ell (T x) + 2) ^ (k + 1) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
        _ = (ell (T x) + 2) ^ (k + 2) := (pow_succ' _ _).symm
    have hle1 : ell (T x) ≤ ell (T x) ^ (k + 1) := by
      calc ell (T x) = ell (T x) ^ 1 := (pow_one _).symm
        _ ≤ ell (T x) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [h4, show ell (T x) + 1 + 1 = ell (T x) + 2 by omega]; omega
  have hge_ell : ell (g (Fin.cons i x)) ≤ ell (polyClock (cg * (k + 2) + 1) (2 * T x + 1)) :=
    h1.trans ((pow_le_polyClock_exp _ _ cg k (Nat.succ_pos _) hsum_le).trans h3)
  exact (lt_two_pow_ell _).trans_le (Nat.pow_le_pow_right (by decide) hge_ell)

/-- `bcount` belongs to `TCDLRel O` for any oracle set `O`. -/
theorem bcount_mem_TCDLRel (O : FuncClass) :
    Generated (unionBase acdlBase O) { hasODE2Star := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => bcount (v 0)) := by
  have H := hasACDLCore_TCDLRel O
  have hh : Generated (unionBase acdlBase O) { hasODE2Star := true, hasODE3 := true }
      (fun w : Fin 2 → ℕ => bitFun (w 1) (ell (w 0))) :=
    H.bitFun_gen (.proj 1) (H.ell (.proj 0))
  have hode := Generated.ode2Star (p := 1) rfl (H.zero 1) (H.zero 1) hh
    (isLenODE2Star_lenODE2 (g := fun _ => 0) (k := fun _ => 0)
      (h := fun t y => bitFun (y 0) (ell t)) (fun _ _ => bitFun_le_one _ _))
  exact (Generated.comp2 hode (.proj 0) (.proj 0)).of_eq fun v => by
    simpa [Fin.tail] using bcount_eq_lenODE2Star (v 0)

/-! ### Section 3.4.1: Normal-Form AC Circuits and Direct Completeness (`prop:dirACDL`) -/

/-- A polynomial-size, even-constant-depth alternating normal-form `AC` circuit family
(`ArXiv_TCS.tex:2332-2358`). For input length `n = ℓ(x)`, gate indices lie in `[0, (n + 1)^k)`:
inputs occupy `[0, n)`, negated inputs `[n, 2n)`, and outputs `[(n + 1)^k - m(n), (n + 1)^k)`.
Level `0` contains input and negated-input gates, odd levels `∨`-gates, and even positive levels
`∧`-gates. -/
@[ext] structure NormalFormACCircuitFamily where
  /-- Polynomial size exponent (`≥ 2`, so `2n ≤ (n + 1)^k` for all `n`). -/
  k : ℕ
  hk : 2 ≤ k
  /-- Half-depth `h`, so total depth is `d = 2h` (even). -/
  halfDepth : ℕ
  /-- Number of output gates `m(n)` for input length `n`. -/
  outCount : ℕ → ℕ
  outCount_le : ∀ n, outCount n ≤ (n + 1) ^ k
  /-- Level assignment `level n a` of gate `a` in `C_n`. -/
  level : ℕ → ℕ → ℕ
  /-- Directed predecessor relation `edge n a b` in `C_n`. -/
  edge : ℕ → ℕ → ℕ → Bool

/-- Recursive gate evaluation `Eval_e(t, x)` for a normal-form `AC` circuit family
(`ArXiv_TCS.tex:2424-2442`). -/
def NormalFormACCircuitFamily.evalGate (F : NormalFormACCircuitFamily) : ℕ → ℕ → ℕ → ℕ
  | 0, t, x =>
    if t < ell x then bitFun x t
    else if ell x ≤ t ∧ t < 2 * ell x then 1 - bitFun x (t - ell x)
    else 0
  | e + 1, t, x =>
    if F.level (ell x) t = e + 1 then
      if (e + 1) % 2 = 0 then
        if ∀ i < (ell x + 1) ^ F.k, F.edge (ell x) i t = true → F.evalGate e i x = 1
          then 1 else 0
      else
        if ∃ i < (ell x + 1) ^ F.k, F.edge (ell x) i t = true ∧ F.evalGate e i x = 1
          then 1 else 0
    else 0

theorem NormalFormACCircuitFamily.evalGate_le_one (F : NormalFormACCircuitFamily)
    (e t x : ℕ) : F.evalGate e t x ≤ 1 := by
  cases e with
  | zero =>
    unfold evalGate
    split_ifs
    · exact bitFun_le_one _ _
    · have := bitFun_le_one x (t - ell x); omega
    · omega
  | succ e =>
    unfold evalGate; split_ifs <;> omega

/-- Integer output of `F` on `x` (`ArXiv_TCS.tex:2398-2405`, big-endian output gates
`N - m .. N - 1` where `N = (ℓ(x) + 1)^k`). -/
def NormalFormACCircuitFamily.eval (F : NormalFormACCircuitFamily) (x : ℕ) : ℕ :=
  let n := ell x
  let N := (n + 1) ^ F.k
  let m := F.outCount n
  ∑ u ∈ range m, F.evalGate (2 * F.halfDepth) (N - m + u) x * 2 ^ (m - 1 - u)

/-- Circuit description oracle set `circ_C = {m, L₀^in, L₀^¬, L₁, ..., L_d, C}`
(`ArXiv_TCS.tex:2339-2358`). -/
@[expose] def NormalFormACCircuitFamily.circOracles (F : NormalFormACCircuitFamily) : FuncClass
  | 1 => {fun v => F.outCount (ell (v 0))}
  | 2 =>
    {fun v => if v 0 < ell (v 1) then 1 else 0,
     fun v => if ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1) then 1 else 0} ∪
    {f | ∃ e, 1 ≤ e ∧ e ≤ 2 * F.halfDepth ∧
      f = fun v => if F.level (ell (v 1)) (v 0) = e then 1 else 0}
  | 3 => {fun v => if F.edge (ell (v 0)) (v 1) (v 2) = true then 1 else 0}
  | _ => ∅

theorem NormalFormACCircuitFamily.basePolyBitBounded_circOracles
    (F : NormalFormACCircuitFamily) : BasePolyBitBounded F.circOracles := by
  intro p f hf
  match p with
  | 0 => exact hf.elim
  | 1 =>
    rcases hf with rfl
    refine ⟨F.k, fun v => ?_⟩
    simp only [Fin.sum_univ_one]
    exact (ell_le_iff.mpr Nat.lt_two_pow_self).trans
      ((F.outCount_le (ell (v 0))).trans (Nat.pow_le_pow_left (by omega) F.k))
  | 2 =>
    rcases hf with (rfl | rfl) | ⟨e, _, _, rfl⟩
    · exact ⟨0, fun v => by dsimp only; split_ifs <;> simp⟩
    · exact ⟨0, fun v => by dsimp only; split_ifs <;> simp⟩
    · exact ⟨0, fun v => by dsimp only; split_ifs <;> simp⟩
  | 3 =>
    rcases hf with rfl
    exact ⟨0, fun v => by dsimp only; split_ifs <;> simp⟩
  | _ + 4 => exact hf.elim

/-- **Proposition 3.34** (`prop:dirACDL`, `ArXiv_TCS.tex:2370-2372`): Every function `F.eval`
computed by a polynomial-size constant-depth normal-form `AC` circuit family `F` belongs to
`ACDLRel F.circOracles`. -/
theorem prop_dirACDL (F : NormalFormACCircuitFamily) :
    (fun v : Fin 1 → ℕ => F.eval (v 0)) ∈ ACDLRel F.circOracles 1 := by
  have H := hasACDLCore_ACDLRel F.circOracles
  let O := F.circOracles
  have hM : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => polyClock (F.k + 1) (2 * v 0 + 1)) :=
    H.polyClock_gen (F.k + 1) (H.binSucc1 (.proj 0))
  have hN_le : ∀ x : ℕ, (ell x + 1) ^ F.k ≤ ell (polyClock (F.k + 1) (2 * x + 1)) := fun x => by
    have h1 := ell_polyClock_ge (F.k + 1) (2 * x + 1)
    have h2 : ell (2 * x + 1) = ell x + 1 := ell_two_mul_add_one x
    rw [h2] at h1
    calc (ell x + 1) ^ F.k ≤ (ell x + 1 + 1) ^ F.k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (ell x + 1 + 1) ^ (F.k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ell (polyClock (F.k + 1) (2 * x + 1)) := h1
  have hN_gen : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => (ell (v 0) + 1) ^ F.k) :=
    (H.ellPow_gen F.k (H.binSucc1 (.proj 0))).of_eq fun v => by
      rw [binSucc1, ell_two_mul_add_one]
  have hL0in : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => if v 0 < ell (v 1) then 1 else 0) :=
    .basic (Or.inr (Or.inl (Or.inl rfl)))
  have hL0neg : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 2 → ℕ => if ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1) then 1 else 0) :=
    .basic (Or.inr (Or.inl (Or.inr rfl)))
  have hC : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 3 → ℕ => if F.edge (ell (v 0)) (v 1) (v 2) = true then 1 else 0) :=
    .basic (Or.inr rfl)
  -- Inductive generation of `Eval_e(t, x)` for `e ≤ 2 * F.halfDepth`.
  have hEval : ∀ e ≤ 2 * F.halfDepth,
      Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
        (fun v : Fin 2 → ℕ => F.evalGate e (v 0) (v 1)) := by
    intro e he
    induction e with
    | zero =>
      have hbit := H.bitFun_gen (.proj (p := 2) 1) (.proj (p := 2) 0)
      have hneg := H.sub (H.one 2) (H.bitFun_gen (.proj (p := 2) 1)
        (H.sub (.proj (p := 2) 0) (H.ell (.proj (p := 2) 1))))
      exact (H.ifNat hL0in (H.ifNat hL0neg (H.zero 2) hneg) hbit).of_eq fun v => by
        dsimp only [NormalFormACCircuitFamily.evalGate, ifNat]
        by_cases h1 : v 0 < ell (v 1)
        · simp [h1]
        · by_cases h2 : ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1)
          · simp [h1, h2]
          · simp [h1, h2]
    | succ e ih =>
      have hPrev := ih (by omega)
      have hLe : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
          (fun v : Fin 2 → ℕ => if F.level (ell (v 1)) (v 0) = e + 1 then 1 else 0) :=
        .basic (Or.inr (Or.inr ⟨e + 1, by omega, he, rfl⟩))
      have hM2 : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
          (fun v : Fin 2 → ℕ => polyClock (F.k + 1) (2 * v 1 + 1)) :=
        Generated.reindex hM (fun _ => 1)
      have hB2 : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
          (fun v : Fin 2 → ℕ => (ell (v 1) + 1) ^ F.k - 1) :=
        H.sub (Generated.reindex hN_gen (fun _ => 1)) (H.one 2)
      have hEdge3 : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
          (fun w : Fin 3 → ℕ => if F.edge (ell (w 2)) (w 0) (w 1) = true then 1 else 0) :=
        Generated.reindex hC ![2, 0, 1]
      have hPrev3 : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
          (fun w : Fin 3 → ℕ => F.evalGate e (w 0) (w 2)) :=
        Generated.reindex hPrev ![0, 2]
      by_cases heven : (e + 1) % 2 = 0
      · -- Even level: `∧`-gate via bounded minimum (`Lemma 3.35`) with default `1`.
        have hMin := boundedMin01_gen H hM2 hB2 hPrev3 hEdge3 (H.one 2)
          (fun v => (Nat.sub_le _ _).trans (hN_le (v 1)))
          (fun i v => F.evalGate_le_one e i (v 1))
        refine (H.ifNat hLe (H.zero 2) hMin).of_eq fun v => ?_
        have hc0 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 0 = i := fun _ => rfl
        have hc1 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 1 = v 0 := fun _ => rfl
        have hc2 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 2 = v 1 := fun _ => rfl
        dsimp only [NormalFormACCircuitFamily.evalGate, ifNat]
        simp only [hc0, hc1, hc2]
        by_cases hlv : F.level (ell (v 1)) (v 0) = e + 1
        · simp only [hlv, heven, ↓reduceIte, Nat.one_ne_zero]
          have hNpos : 1 ≤ (ell (v 1) + 1) ^ F.k := Nat.one_le_pow _ _ (by omega)
          by_cases hex : ∃ i ≤ (ell (v 1) + 1) ^ F.k - 1,
              (if F.edge (ell (v 1)) i (v 0) = true then 1 else 0) = 1
          · obtain ⟨⟨i₀, hi₀, he₀, hval₀⟩, hle⟩ :=
              boundedMinVal_spec (g := fun i => F.evalGate e i (v 1)) (d := 1) hex
            by_cases hall : ∀ i < (ell (v 1) + 1) ^ F.k,
                F.edge (ell (v 1)) i (v 0) = true → F.evalGate e i (v 1) = 1
            · rw [ite_eq_left hall]
              have hge1 : F.evalGate e i₀ (v 1) = 1 :=
                hall i₀ (by omega) (by split_ifs at he₀ with h; exact h)
              omega
            · rw [ite_eq_right hall]
              push Not at hall
              rcases hall with ⟨i₁, hi₁, hed₁, hne₁⟩
              have h0 : F.evalGate e i₁ (v 1) = 0 := by
                have := F.evalGate_le_one e i₁ (v 1); omega
              have hmin0 := hle i₁ (by omega) (by simp [hed₁])
              omega
          · rw [boundedMinVal_eq_default (g := fun i => F.evalGate e i (v 1)) hex, ite_eq_left]
            intro i hi hed
            exact absurd ⟨i, by omega, by simp [hed]⟩ hex
        · simp [hlv]
      · -- Odd level: `∨`-gate via `1 - min {1 - Eval_e : C = 1}` with default `1`.
        have hInv3 : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
            (fun w : Fin 3 → ℕ => 1 - F.evalGate e (w 0) (w 2)) :=
          H.sub (H.one 3) hPrev3
        have hMin := boundedMin01_gen H hM2 hB2 hInv3 hEdge3 (H.one 2)
          (fun v => (Nat.sub_le _ _).trans (hN_le (v 1)))
          (fun i v => by omega)
        refine (H.ifNat hLe (H.zero 2) (H.sub (H.one 2) hMin)).of_eq fun v => ?_
        have hc0 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 0 = i := fun _ => rfl
        have hc1 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 1 = v 0 := fun _ => rfl
        have hc2 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 2 = v 1 := fun _ => rfl
        dsimp only [NormalFormACCircuitFamily.evalGate, ifNat]
        simp only [hc0, hc1, hc2]
        by_cases hlv : F.level (ell (v 1)) (v 0) = e + 1
        · simp only [hlv, heven, ↓reduceIte, Nat.one_ne_zero]
          have hNpos : 1 ≤ (ell (v 1) + 1) ^ F.k := Nat.one_le_pow _ _ (by omega)
          by_cases hex : ∃ i ≤ (ell (v 1) + 1) ^ F.k - 1,
              (if F.edge (ell (v 1)) i (v 0) = true then 1 else 0) = 1
          · obtain ⟨⟨i₀, hi₀, he₀, hval₀⟩, hle⟩ :=
              boundedMinVal_spec (g := fun i => 1 - F.evalGate e i (v 1)) (d := 1) hex
            by_cases hor : ∃ i < (ell (v 1) + 1) ^ F.k,
                F.edge (ell (v 1)) i (v 0) = true ∧ F.evalGate e i (v 1) = 1
            · rw [ite_eq_left hor]
              rcases hor with ⟨i₁, hi₁, hed₁, hev₁⟩
              have hmin0 := hle i₁ (by omega) (by simp [hed₁])
              rw [hev₁] at hmin0; omega
            · rw [ite_eq_right hor]
              push Not at hor
              have h0 : F.evalGate e i₀ (v 1) = 0 := by
                have h1 := hor i₀ (by omega) (by split_ifs at he₀ with h; exact h)
                have := F.evalGate_le_one e i₀ (v 1); omega
              rw [h0] at hval₀; omega
          · rw [boundedMinVal_eq_default (g := fun i => 1 - F.evalGate e i (v 1)) hex, ite_eq_right]
            rintro ⟨i, hi, hed, _⟩
            exact hex ⟨i, by omega, by simp [hed]⟩
        · simp [hlv]
  -- Assemble the `m(ℓ(x))`-bit output via `ℓ-ODE₁` evaluated at `α(m(ℓ(x)))`.
  have hTop := hEval (2 * F.halfDepth) le_rfl
  have hm : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => F.outCount (ell (v 0))) :=
    .basic (Or.inr rfl)
  have hStepH : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun w : Fin 2 → ℕ =>
        F.evalGate (2 * F.halfDepth)
          ((ell (w 1) + 1) ^ F.k - F.outCount (ell (w 1)) + ell (w 0)) (w 1)) :=
    (Generated.comp2 hTop
      (H.add (H.sub (Generated.reindex hN_gen (fun _ => 1)) (Generated.reindex hm (fun _ => 1)))
        (H.ell (.proj 0)))
      (.proj 1)).of_eq fun _ => rfl
  have hODE := H.of_lenODE1 (H.zero 1) hStepH (fun _ _ => F.evalGate_le_one _ _ _)
  have hαm : Generated (unionBase acdlBase O) { hasODE2 := true, hasODE3 := true }
      (fun v : Fin 1 → ℕ => alpha (F.outCount (ell (v 0)))) :=
    (H.sub (H.bexp_gen hM hm) (H.one 1)).of_eq fun v => by
      rw [bexp_eq_of_le ((F.outCount_le (ell (v 0))).trans (hN_le (v 0)))]; rfl
  exact (Generated.comp2 hODE hαm (.proj 0)).of_eq fun v => by
    simp only [lenODE1_eq_sum, Matrix.cons_val_zero, mul_zero, zero_add, ell_alpha,
      NormalFormACCircuitFamily.eval]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h0 : (Fin.cons (alpha u) (Fin.tail ![alpha (F.outCount (ell (v 0))), v 0]) :
        Fin 2 → ℕ) 0 = alpha u := rfl
    have h1 : (Fin.cons (alpha u) (Fin.tail ![alpha (F.outCount (ell (v 0))), v 0]) :
        Fin 2 → ℕ) 1 = v 0 := rfl
    rw [h0, h1, ell_alpha, mul_comm, show F.outCount (ell (v 0)) - u - 1 =
      F.outCount (ell (v 0)) - 1 - u by omega]

/-! ### Section 3.4.2: Normal-Form TC Circuits and Direct Completeness (`TCDL_C`) -/

/-- A polynomial-size constant-depth normal-form `TC` circuit family (`ArXiv_TCS.tex:2468-2476`):
level `0` = inputs & negations, `3e + 1` = `∨`, `3e + 2` = `∧`, `3e + 3` = strict majority
(`2 * ones > total`, `ArXiv_TCS.tex:2504`). -/
@[ext] structure NormalFormTCCircuitFamily where
  /-- Polynomial size exponent (`≥ 2`). -/
  k : ℕ
  hk : 2 ≤ k
  /-- Number of 3-layer `(∨, ∧, maj)` rounds; total depth is `d = 3 * numRounds`. -/
  numRounds : ℕ
  /-- Number of output gates `m(n)`. -/
  outCount : ℕ → ℕ
  outCount_le : ∀ n, outCount n ≤ (n + 1) ^ k
  /-- Level assignment `level n a` of gate `a` in `C_n`. -/
  level : ℕ → ℕ → ℕ
  /-- Directed predecessor relation `edge n a b` in `C_n`. -/
  edge : ℕ → ℕ → ℕ → Bool

/-- Recursive gate evaluation `Eval_e(t, x)` for a normal-form `TC` circuit family. -/
def NormalFormTCCircuitFamily.evalGate (F : NormalFormTCCircuitFamily) : ℕ → ℕ → ℕ → ℕ
  | 0, t, x =>
    if t < ell x then bitFun x t
    else if ell x ≤ t ∧ t < 2 * ell x then 1 - bitFun x (t - ell x)
    else 0
  | e + 1, t, x =>
    if F.level (ell x) t = e + 1 then
      if (e + 1) % 3 = 1 then
        if ∃ i < (ell x + 1) ^ F.k, F.edge (ell x) i t = true ∧ F.evalGate e i x = 1
          then 1 else 0
      else if (e + 1) % 3 = 2 then
        if ∀ i < (ell x + 1) ^ F.k, F.edge (ell x) i t = true → F.evalGate e i x = 1
          then 1 else 0
      else
        let total := ∑ i ∈ range ((ell x + 1) ^ F.k),
          if F.edge (ell x) i t = true then 1 else 0
        let ones := ∑ i ∈ range ((ell x + 1) ^ F.k),
          if F.edge (ell x) i t = true then F.evalGate e i x else 0
        sgNat (2 * ones - total)
    else 0

theorem NormalFormTCCircuitFamily.evalGate_le_one (F : NormalFormTCCircuitFamily)
    (e t x : ℕ) : F.evalGate e t x ≤ 1 := by
  cases e with
  | zero =>
    unfold evalGate
    split_ifs
    · exact bitFun_le_one _ _
    · have := bitFun_le_one x (t - ell x); omega
    · omega
  | succ e =>
    unfold evalGate
    split_ifs
    · omega
    · omega
    · omega
    · omega
    · dsimp only; rw [sgNat_eq_ite]; split_ifs <;> omega
    · omega

/-- Integer output of `F` on `x` (`ArXiv_TCS.tex:2487`). -/
def NormalFormTCCircuitFamily.eval (F : NormalFormTCCircuitFamily) (x : ℕ) : ℕ :=
  let n := ell x
  let N := (n + 1) ^ F.k
  let m := F.outCount n
  ∑ u ∈ range m, F.evalGate (3 * F.numRounds) (N - m + u) x * 2 ^ (m - 1 - u)

/-- Extended circuit description oracle set `circ_C` for `TCDL_C` (`ArXiv_TCS.tex:2474-2476`). -/
@[expose] def NormalFormTCCircuitFamily.circOracles (F : NormalFormTCCircuitFamily) : FuncClass
  | 1 => {fun v => F.outCount (ell (v 0))}
  | 2 =>
    {fun v => if v 0 < ell (v 1) then 1 else 0,
     fun v => if ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1) then 1 else 0} ∪
    {f | ∃ e, 1 ≤ e ∧ e ≤ 3 * F.numRounds ∧
      f = fun v => if F.level (ell (v 1)) (v 0) = e then 1 else 0}
  | 3 => {fun v => if F.edge (ell (v 0)) (v 1) (v 2) = true then 1 else 0}
  | _ => ∅

/-- **Proposition 3.37** (`ArXiv_TCS.tex:2482-2484`): Every function `F.eval` computed by a
polynomial-size constant-depth normal-form `TC` circuit family `F` belongs to
`TCDLRel F.circOracles`. -/
theorem prop_dirTCDL (F : NormalFormTCCircuitFamily) :
    (fun v : Fin 1 → ℕ => F.eval (v 0)) ∈ TCDLRel F.circOracles 1 := by
  have H := hasACDLCore_TCDLRel F.circOracles
  let O := F.circOracles
  let S : SchemaFlags := { hasODE2Star := true, hasODE3 := true }
  have hbcount1 : ∀ {q : ℕ} {a : (Fin q → ℕ) → ℕ},
      Generated (unionBase acdlBase O) S a →
      Generated (unionBase acdlBase O) S (fun x => bcount (a x)) := fun ha =>
    (Generated.comp1 (bcount_mem_TCDLRel O) ha).of_eq fun _ => rfl
  have hM : Generated (unionBase acdlBase O) S
      (fun v : Fin 1 → ℕ => polyClock (F.k + 1) (2 * v 0 + 1)) :=
    H.polyClock_gen (F.k + 1) (H.binSucc1 (.proj 0))
  have hN_le : ∀ x : ℕ, (ell x + 1) ^ F.k ≤ ell (polyClock (F.k + 1) (2 * x + 1)) := fun x => by
    have h1 := ell_polyClock_ge (F.k + 1) (2 * x + 1)
    have h2 : ell (2 * x + 1) = ell x + 1 := ell_two_mul_add_one x
    rw [h2] at h1
    calc (ell x + 1) ^ F.k ≤ (ell x + 1 + 1) ^ F.k := Nat.pow_le_pow_left (by omega) _
      _ ≤ (ell x + 1 + 1) ^ (F.k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ell (polyClock (F.k + 1) (2 * x + 1)) := h1
  have hN_gen : Generated (unionBase acdlBase O) S
      (fun v : Fin 1 → ℕ => (ell (v 0) + 1) ^ F.k) :=
    (H.ellPow_gen F.k (H.binSucc1 (.proj 0))).of_eq fun v => by
      rw [binSucc1, ell_two_mul_add_one]
  have hL0in : Generated (unionBase acdlBase O) S
      (fun v : Fin 2 → ℕ => if v 0 < ell (v 1) then 1 else 0) :=
    .basic (Or.inr (Or.inl (Or.inl rfl)))
  have hL0neg : Generated (unionBase acdlBase O) S
      (fun v : Fin 2 → ℕ => if ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1) then 1 else 0) :=
    .basic (Or.inr (Or.inl (Or.inr rfl)))
  have hC : Generated (unionBase acdlBase O) S
      (fun v : Fin 3 → ℕ => if F.edge (ell (v 0)) (v 1) (v 2) = true then 1 else 0) :=
    .basic (Or.inr rfl)
  -- Helper: `bcount_h(t, x) = ∑_{i < (ℓ(x)+1)^k} h(i, t, x)` for any `{0, 1}`-valued `h`.
  have hBcountSum : ∀ {h : (Fin 3 → ℕ) → ℕ},
      Generated (unionBase acdlBase O) S h →
      (∀ i t x, h ![i, t, x] ≤ 1) →
      Generated (unionBase acdlBase O) S (fun v : Fin 2 → ℕ =>
        ∑ i ∈ range ((ell (v 1) + 1) ^ F.k), h ![i, v 0, v 1]) := by
    intro h hh hh01
    have hM2 : Generated (unionBase acdlBase O) S
        (fun v : Fin 2 → ℕ => polyClock (F.k + 1) (2 * v 1 + 1)) :=
      Generated.reindex hM (fun _ => 1)
    have hN3 : Generated (unionBase acdlBase O) S
        (fun w : Fin 3 → ℕ => (ell (w 2) + 1) ^ F.k) :=
      Generated.reindex hN_gen (fun _ => 2)
    have hMask : Generated (unionBase acdlBase O) S (fun w : Fin 3 → ℕ =>
        if w 0 < (ell (w 2) + 1) ^ F.k then h w else 0) :=
      (H.ifNat (H.ltInd (.proj 0) hN3) (H.zero 3) hh).of_eq fun w => by
        dsimp only [ifNat]; by_cases hlt : w 0 < (ell (w 2) + 1) ^ F.k <;> simp [hlt]
    have hVec := H.bitReconstruct hM2 hMask (fun i v => by
      split_ifs
      · have hceq : (Fin.cons i v : Fin 3 → ℕ) = ![i, v 0, v 1] := by
          funext r; fin_cases r <;> rfl
        rw [hceq]; exact hh01 i (v 0) (v 1)
      · omega)
    refine (hbcount1 hVec).of_eq fun v => ?_
    have hsum_bits : ∀ (L : ℕ) (f : ℕ → ℕ), (∀ j < L, f j ≤ 1) →
        bcount (∑ j ∈ range L, f j * 2 ^ j) = ∑ j ∈ range L, f j := fun L f hf => by
      set V := ∑ j ∈ range L, f j * 2 ^ j
      have hVell : ell V ≤ L := ell_le_iff.mpr (sum_bit_lt_two_pow L f hf)
      have hbitV : ∀ j < L, bitFun V j = f j := fun j hj => by
        have hVeq : V = (∑ i ∈ range j, f i * 2 ^ i) + f j * 2 ^ j +
            ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ (j + 1 + i) := by
          have h1 : L = j + 1 + (L - j - 1) := by omega
          dsimp only [V]
          conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
        have hlow := sum_bit_lt_two_pow j f (fun i hi => hf i (by omega))
        have hhi : ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ (j + 1 + i) =
            2 ^ j * (2 * ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ i) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_add, pow_add, pow_one]; ring
        rw [bitFun, hVeq, hhi]
        set lo := ∑ i ∈ range j, f i * 2 ^ i
        set hi := ∑ i ∈ range (L - j - 1), f (j + 1 + i) * 2 ^ i
        have hrew : lo + f j * 2 ^ j + 2 ^ j * (2 * hi) = lo + 2 ^ j * (f j + 2 * hi) := by ring
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlow,
          zero_add, Nat.add_mul_mod_self_left]
        have := hf j hj; omega
      simp only [bcount_eq_sum]
      rw [Finset.sum_subset (Finset.range_mono hVell) fun u _ hu =>
        bitFun_eq_zero_of_ell_le (by simp only [Finset.mem_range] at hu; omega)]
      exact Finset.sum_congr rfl fun j hj => hbitV j (Finset.mem_range.mp hj)
    have hclean : ∀ j, (Fin.cons j v : Fin 3 → ℕ) = ![j, v 0, v 1] := fun j => by
      funext r; fin_cases r <;> rfl
    simp only [hclean, Matrix.cons_val_zero, Matrix.cons_val_two]
    rw [hsum_bits _ _ (fun j _ => by
      split_ifs
      · exact hh01 j (v 0) (v 1)
      · omega)]
    rw [← Finset.sum_subset (Finset.range_mono (hN_le (v 1)))]
    · exact Finset.sum_congr rfl fun j hj => ite_eq_left (Finset.mem_range.mp hj)
    · intro j _ hj; exact ite_eq_right fun hlt => hj (Finset.mem_range.mpr hlt)
  have hEval : ∀ e ≤ 3 * F.numRounds,
      Generated (unionBase acdlBase O) S (fun v : Fin 2 → ℕ => F.evalGate e (v 0) (v 1)) := by
    intro e he
    induction e with
    | zero =>
      have hbit := H.bitFun_gen (.proj (p := 2) 1) (.proj (p := 2) 0)
      have hneg := H.sub (H.one 2) (H.bitFun_gen (.proj (p := 2) 1)
        (H.sub (.proj (p := 2) 0) (H.ell (.proj (p := 2) 1))))
      exact (H.ifNat hL0in (H.ifNat hL0neg (H.zero 2) hneg) hbit).of_eq fun v => by
        dsimp only [NormalFormTCCircuitFamily.evalGate, ifNat]
        by_cases h1 : v 0 < ell (v 1)
        · simp [h1]
        · by_cases h2 : ell (v 1) ≤ v 0 ∧ v 0 < 2 * ell (v 1)
          · simp [h1, h2]
          · simp [h1, h2]
    | succ e ih =>
      have hPrev := ih (by omega)
      have hLe : Generated (unionBase acdlBase O) S
          (fun v : Fin 2 → ℕ => if F.level (ell (v 1)) (v 0) = e + 1 then 1 else 0) :=
        .basic (Or.inr (Or.inr ⟨e + 1, by omega, he, rfl⟩))
      have hM2 : Generated (unionBase acdlBase O) S
          (fun v : Fin 2 → ℕ => polyClock (F.k + 1) (2 * v 1 + 1)) :=
        Generated.reindex hM (fun _ => 1)
      have hB2 : Generated (unionBase acdlBase O) S
          (fun v : Fin 2 → ℕ => (ell (v 1) + 1) ^ F.k - 1) :=
        H.sub (Generated.reindex hN_gen (fun _ => 1)) (H.one 2)
      have hEdge3 : Generated (unionBase acdlBase O) S
          (fun w : Fin 3 → ℕ => if F.edge (ell (w 2)) (w 0) (w 1) = true then 1 else 0) :=
        Generated.reindex hC ![2, 0, 1]
      have hPrev3 : Generated (unionBase acdlBase O) S
          (fun w : Fin 3 → ℕ => F.evalGate e (w 0) (w 2)) :=
        Generated.reindex hPrev ![0, 2]
      by_cases hm1 : (e + 1) % 3 = 1
      · -- `∨`-gate via `1 - min {1 - Eval_e : C = 1}`.
        have hMin := boundedMin01_gen H hM2 hB2 (H.sub (H.one 3) hPrev3) hEdge3 (H.one 2)
          (fun v => (Nat.sub_le _ _).trans (hN_le (v 1))) (fun _ _ => by omega)
        refine (H.ifNat hLe (H.zero 2) (H.sub (H.one 2) hMin)).of_eq fun v => ?_
        have hc0 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 0 = i := fun _ => rfl
        have hc1 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 1 = v 0 := fun _ => rfl
        have hc2 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 2 = v 1 := fun _ => rfl
        dsimp only [NormalFormTCCircuitFamily.evalGate, ifNat]
        simp only [hc0, hc1, hc2]
        by_cases hlv : F.level (ell (v 1)) (v 0) = e + 1
        · simp only [hlv, hm1, ↓reduceIte, Nat.one_ne_zero]
          have hNpos : 1 ≤ (ell (v 1) + 1) ^ F.k := Nat.one_le_pow _ _ (by omega)
          by_cases hex : ∃ i ≤ (ell (v 1) + 1) ^ F.k - 1,
              (if F.edge (ell (v 1)) i (v 0) = true then 1 else 0) = 1
          · obtain ⟨⟨i₀, hi₀, he₀, hval₀⟩, hle⟩ :=
              boundedMinVal_spec (g := fun i => 1 - F.evalGate e i (v 1)) (d := 1) hex
            by_cases hor : ∃ i < (ell (v 1) + 1) ^ F.k,
                F.edge (ell (v 1)) i (v 0) = true ∧ F.evalGate e i (v 1) = 1
            · rw [ite_eq_left hor]
              rcases hor with ⟨i₁, hi₁, hed₁, hev₁⟩
              have hmin0 := hle i₁ (by omega) (by simp [hed₁])
              rw [hev₁] at hmin0; omega
            · rw [ite_eq_right hor]
              push Not at hor
              have h0 : F.evalGate e i₀ (v 1) = 0 := by
                have h1 := hor i₀ (by omega) (by split_ifs at he₀ with h; exact h)
                have := F.evalGate_le_one e i₀ (v 1); omega
              rw [h0] at hval₀; omega
          · rw [boundedMinVal_eq_default (g := fun i => 1 - F.evalGate e i (v 1)) hex, ite_eq_right]
            rintro ⟨i, hi, hed, _⟩
            exact hex ⟨i, by omega, by simp [hed]⟩
        · simp [hlv]
      · by_cases hm2 : (e + 1) % 3 = 2
        · -- `∧`-gate via `min {Eval_e : C = 1}`.
          have hMin := boundedMin01_gen H hM2 hB2 hPrev3 hEdge3 (H.one 2)
            (fun v => (Nat.sub_le _ _).trans (hN_le (v 1)))
            (fun i v => F.evalGate_le_one e i (v 1))
          refine (H.ifNat hLe (H.zero 2) hMin).of_eq fun v => ?_
          have hc0 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 0 = i := fun _ => rfl
          have hc1 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 1 = v 0 := fun _ => rfl
          have hc2 : ∀ i, (Fin.cons i v : Fin 3 → ℕ) 2 = v 1 := fun _ => rfl
          dsimp only [NormalFormTCCircuitFamily.evalGate, ifNat]
          simp only [hc0, hc1, hc2]
          by_cases hlv : F.level (ell (v 1)) (v 0) = e + 1
          · simp only [hlv, hm2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Nat.one_ne_zero]
            have hNpos : 1 ≤ (ell (v 1) + 1) ^ F.k := Nat.one_le_pow _ _ (by omega)
            by_cases hex : ∃ i ≤ (ell (v 1) + 1) ^ F.k - 1,
                (if F.edge (ell (v 1)) i (v 0) = true then 1 else 0) = 1
            · obtain ⟨⟨i₀, hi₀, he₀, hval₀⟩, hle⟩ :=
                boundedMinVal_spec (g := fun i => F.evalGate e i (v 1)) (d := 1) hex
              by_cases hall : ∀ i < (ell (v 1) + 1) ^ F.k,
                  F.edge (ell (v 1)) i (v 0) = true → F.evalGate e i (v 1) = 1
              · rw [ite_eq_left hall]
                have hge1 : F.evalGate e i₀ (v 1) = 1 :=
                  hall i₀ (by omega) (by split_ifs at he₀ with h; exact h)
                omega
              · rw [ite_eq_right hall]
                push Not at hall
                rcases hall with ⟨i₁, hi₁, hed₁, hne₁⟩
                have h0 : F.evalGate e i₁ (v 1) = 0 := by
                  have := F.evalGate_le_one e i₁ (v 1); omega
                have hmin0 := hle i₁ (by omega) (by simp [hed₁])
                omega
            · rw [boundedMinVal_eq_default (g := fun i => F.evalGate e i (v 1)) hex, ite_eq_left]
              intro i hi hed
              exact absurd ⟨i, by omega, by simp [hed]⟩ hex
          · simp [hlv]
        · -- `maj`-gate: repaired `sg(2 * bcount(v¹) - bcount(v⁰))` with `v¹ = if(C, 0, Eval)`.
          have hv1 : Generated (unionBase acdlBase O) S (fun w : Fin 3 → ℕ =>
              if F.edge (ell (w 2)) (w 0) (w 1) = true then F.evalGate e (w 0) (w 2) else 0) :=
            (H.ifNat hEdge3 (H.zero 3) hPrev3).of_eq fun w => by
              dsimp only [ifNat]
              by_cases hed : F.edge (ell (w 2)) (w 0) (w 1) = true <;> simp [hed]
          have hTot := hBcountSum hEdge3 (fun _ _ _ => by split_ifs <;> omega)
          have hOnes := hBcountSum hv1 (fun i _ x => by
            split_ifs
            · exact F.evalGate_le_one e i x
            · omega)
          have hMaj := H.sg (H.sub (H.twoMul hOnes) hTot)
          refine (H.ifNat hLe (H.zero 2) hMaj).of_eq fun v => ?_
          dsimp only [NormalFormTCCircuitFamily.evalGate, ifNat]
          by_cases hlv : F.level (ell (v 1)) (v 0) = e + 1
          · simp only [hlv, hm1, hm2, ↓reduceIte, Nat.one_ne_zero]
            rfl
          · simp [hlv]
  have hTop := hEval (3 * F.numRounds) le_rfl
  have hm : Generated (unionBase acdlBase O) S (fun v : Fin 1 → ℕ => F.outCount (ell (v 0))) :=
    .basic (Or.inr rfl)
  have hStepH : Generated (unionBase acdlBase O) S
      (fun w : Fin 2 → ℕ =>
        F.evalGate (3 * F.numRounds)
          ((ell (w 1) + 1) ^ F.k - F.outCount (ell (w 1)) + ell (w 0)) (w 1)) :=
    (Generated.comp2 hTop
      (H.add (H.sub (Generated.reindex hN_gen (fun _ => 1)) (Generated.reindex hm (fun _ => 1)))
        (H.ell (.proj 0)))
      (.proj 1)).of_eq fun _ => rfl
  have hODE := H.of_lenODE1 (H.zero 1) hStepH (fun _ _ => F.evalGate_le_one _ _ _)
  have hαm : Generated (unionBase acdlBase O) S
      (fun v : Fin 1 → ℕ => alpha (F.outCount (ell (v 0)))) :=
    (H.sub (H.bexp_gen hM hm) (H.one 1)).of_eq fun v => by
      rw [bexp_eq_of_le ((F.outCount_le (ell (v 0))).trans (hN_le (v 0)))]; rfl
  exact (Generated.comp2 hODE hαm (.proj 0)).of_eq fun v => by
    simp only [lenODE1_eq_sum, Matrix.cons_val_zero, mul_zero, zero_add, ell_alpha,
      NormalFormTCCircuitFamily.eval]
    refine Finset.sum_congr rfl fun u hu => ?_
    have h0 : (Fin.cons (alpha u) (Fin.tail ![alpha (F.outCount (ell (v 0))), v 0]) :
        Fin 2 → ℕ) 0 = alpha u := rfl
    have h1 : (Fin.cons (alpha u) (Fin.tail ![alpha (F.outCount (ell (v 0))), v 0]) :
        Fin 2 → ℕ) 1 = v 0 := rfl
    rw [h0, h1, ell_alpha, mul_comm, show F.outCount (ell (v 0)) - u - 1 =
      F.outCount (ell (v 0)) - 1 - u by omega]

/-- Source-note counterexample (`ArXiv_TCS.tex:2503`): for a 1-input majority gate with 1 true
input (`bcount(v⁰) = 1`, `bcount(v¹) = 1`), the paper's literal `sg(bcount(v⁰) - 2*bcount(v¹))`
evaluates to `0` instead of `1`, while the repaired `sg(2*bcount(v¹) - bcount(v⁰))` gives `1`. -/
theorem counterexample_sec342_maj_sign :
    sgNat (1 - 2 * 1) = 0 ∧ sgNat (2 * 1 - 1) = 1 := by
  decide

/-- Source-note counterexample (`ArXiv_TCS.tex:2499`): because `ifNat 0 y z = y` and
`ifNat 1 y z = z`, the paper's literal `if(C, Eval, 0)` at `C = 1, Eval = 1` evaluates to `0`
instead of `1`, while the repaired `ifNat C 0 Eval` gives `1`. -/
theorem counterexample_sec342_if_branch :
    ifNat 1 1 0 = 0 ∧ ifNat 1 0 1 = 1 := by
  decide

end Papers.arxiv_2508_19392
