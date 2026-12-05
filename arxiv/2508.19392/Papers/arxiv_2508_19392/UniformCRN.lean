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

public import Papers.arxiv_2508_19392.UniformCRNDCL
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Closure of `LinearCircClass` (`LinearFAC0`, `LinearFTC0`) under `CRN`

Completes the semantic correctness proof for `CRNCircuitBuilder.C`, establishing closure of
`LinearCircClass σ I kindOf` — and specifically `LinearFAC0` and `LinearFTC0` — under concatenation
recursion on notation (`CRN`).
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace CRNCircuitBuilder

variable {σ : Signature} {I : Interpretation σ Bool} {kindOf : σ.Op → ℕ} {p : ℕ}
variable (D : CRNCircuitBuilder σ I kindOf p)

/-- Semantic correctness of `CRNCircuitBuilder.C`: evaluating `D.C n` on `encodeTupleBits n v`
decodes to `f (v 0) (Fin.tail v)` whenever `inputMaxEll v ≤ n`. -/
theorem computes {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hCompG : CircuitFamilyComputes I D.Cg g)
    (hComp0 : CircuitFamilyComputes I D.C0 h₀)
    (hComp1 : CircuitFamilyComputes I D.C1 h₁)
    (hcrn : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    CircuitFamilyComputes I D.C (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) := by
  intro n v hv
  let x := v 0
  let y : Fin p → ℕ := Fin.tail v
  have hv_eq : v = Fin.cons x y := (Fin.cons_self_tail v).symm
  have hx_le : ell x ≤ n := (ell_le_inputMaxEll v 0).trans hv
  have hy_le : inputMaxEll y ≤ n := by
    rw [inputMaxEll_eq_sup]
    exact Finset.sup_le fun i _ => (ell_le_inputMaxEll v i.succ).trans hv
  let inp : BitString ((p + 1) * n) := encodeTupleBits n (Fin.cons x y)
  have hEvalOp : ∀ (op : Unbounded.Op)
      (f : Fin (Unbounded.signature.Arity op) → Bool)
      (v : Fin (σ.Arity (D.φ op)) → Bool),
      (∀ a, v a = f (Fin.cast (D.φ.arity_eq op) a)) →
      I (D.φ op) v = Unbounded.interpretation op f := fun op f v hv => by
    rw [funext hv]; exact D.hφ.interpret_eq op f
  have hG2_val : ∀ L (hL : L ≤ n),
      (mkProgram (D.S n) (D.linesF n)).trace I inp
        (.gate ⟨D.b2 n +
          L, by dsimp [S_eq, b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega⟩) =
        decide (ell x = L) := by
    intro L hL
    change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨D.b2 n + L, _⟩ = decide (ell x = L)
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF_eq_blocks]
    rw [dite_eq_right (by dsimp [b2_eq]; omega), dite_eq_right (by omega),
      dite_eq_left (by dsimp [b2_eq, b3_eq]; omega)]
    cases L with
    | zero =>
      rw [dite_eq_left (Nat.add_sub_cancel_left _ _)]
      dsimp only
      rw [hEvalOp (.and n)
          (fun i => (mkProgram (D.S n) (D.linesF n)).trace I inp
            (.gate ⟨1 + i.val, by have hi : i.val < n := i.isLt
                                  dsimp [S_eq, b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq,
                                    b2_eq]; omega⟩))
          _ (fun _ => by dsimp only [Function.comp_apply, wireCastLE_input, wireCastLE_gate,
            Wire.elim, Program.trace]),
        Unbounded.interpretation_and]
      congr 1; apply propext; rw [ell_eq_iff_bits hx_le hL]
      constructor
      · intro hall i
        have h1 := hall i
        rw [D.g1_val n inp i.val i.isLt] at h1
        have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 i
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
        rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit] at h1
        simpa using h1
      · intro hall i
        rw [D.g1_val n inp i.val i.isLt]
        have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 i
        simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
        rw [show inp ⟨i.val, _⟩ = x.testBit i.val from hbit, hall i]; rfl
    | succ k =>
      have hksub : D.b2 n + (k + 1) - D.b2 n - 1 = k := by omega
      have hne : ¬(D.b2 n + (k + 1) - D.b2 n = 0) := by omega
      rw [dite_eq_right hne]
      dsimp only
      rw [hEvalOp (.and (n - (D.b2 n + (k + 1) - D.b2 n - 1)))
          (fun i =>
            if i.val = 0 then
              inp ⟨k, by
                have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩
            else
              (mkProgram (D.S n) (D.linesF n)).trace I inp
                (.gate ⟨1 + (k + i.val), by
                  have hi : i.val < n - (D.b2 n + (k + 1) - D.b2 n - 1) := i.isLt
                  dsimp [S_eq, b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega⟩))
          _ (fun a => by
            dsimp only [Function.comp_apply]
            by_cases ha0 : (Fin.cast (D.φ.arity_eq (.and (n - (D.b2 n + (k + 1) - D.b2 n - 1))))
                a).val = 0
            · rw [ite_eq_left ha0, ite_eq_left ha0]
              simp only [wireCastLE_input,
                Wire.elim]; exact congrArg inp (Fin.ext hksub)
            · rw [ite_eq_right ha0, ite_eq_right ha0]
              simp only [wireCastLE_gate, Wire.elim, Program.trace]
              exact congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
                (Fin.ext (by simp only [hksub]))),
        Unbounded.interpretation_and]
      congr 1; apply propext; rw [ell_eq_iff_bits hx_le hL]
      constructor
      · intro hall
        refine ⟨?_, fun i => ?_⟩
        · have h0 := hall ⟨0, by omega⟩
          simp only [↓reduceIte] at h0
          have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 (⟨k, by omega⟩ : Fin n)
          simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
          simpa [inp, hbit] using h0
        · have hi := hall ⟨i.val + 1, by omega⟩
          simp only [Nat.succ_ne_zero, ↓reduceIte] at hi
          rw [D.g1_val n inp (k + (i.val + 1)) (by omega)] at hi
          have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0
            (⟨k + (i.val + 1), by omega⟩ : Fin n)
          simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
          rw [show inp ⟨k + (i.val + 1), _⟩ = x.testBit (k + (i.val + 1)) from hbit] at hi
          simpa [show k + 1 + i.val = k + (i.val + 1) by omega] using hi
      · rintro ⟨hk, hhi⟩ i
        by_cases hi0 : i.val = 0
        · rw [ite_eq_left hi0]
          have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 (⟨k, by omega⟩ : Fin n)
          simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
          simpa [inp, hbit] using hk
        · rw [ite_eq_right hi0, D.g1_val n inp (k + i.val) (by omega)]
          have hbit := encodeTupleBits_mul_add (Fin.cons x y) 0 (⟨k + i.val, by omega⟩ : Fin n)
          simp only [Fin.val_zero, zero_mul, zero_add, Fin.cons_zero] at hbit
          rw [show inp ⟨k + i.val, _⟩ = x.testBit (k + i.val) from hbit]
          have hhi' := hhi ⟨i.val - 1, by omega⟩
          simp only [show k + 1 + (i.val - 1) = k + i.val by omega] at hhi'
          rw [hhi']; rfl
  have hbit_dec : ∀ {m : ℕ} (w : BitString m) (r : ℕ),
      (decodeBitsNat w).testBit r = if hr : r < m then w ⟨r, hr⟩ else false :=
    fun w r => decodeBitsNat_testBit w r
  have houtG_val : ∀ r (hr : r < D.outLenG n),
      (mkProgram (D.S n) (D.linesF n)).trace I inp
        (wireCastLE (by dsimp [S_eq, b8_eq]; omega) (D.outGW n r hr)) = (g y).testBit r := by
    intro r hr
    have hg_eq : g y = decodeBitsNat ((D.Cg n).eval I (encodeTupleBits n y)) :=
      (hCompG n y hy_le).symm
    have hinpY : (fun i : Fin (p * n) => inp ⟨n + i.val, by
        have := i.isLt; rw [Nat.succ_mul]; omega⟩) = encodeTupleBits n y := by
      funext i
      have hn0 : n ≠ 0 := by intro h0; rw [h0, mul_zero] at i; exact Fin.elim0 i
      dsimp only [inp]; rw [encodeTupleBits_eq_dite, encodeTupleBits_eq_dite]
      rw [dite_eq_right hn0, dite_eq_right hn0]
      have hdiv : (n + i.val) / n = i.val / n + 1 := by
        rw [add_comm, Nat.add_div_right _ (Nat.pos_of_ne_zero hn0)]
      have hmod : (n + i.val) % n = i.val % n := by
        rw [add_comm, Nat.add_mod_right]
      simp only [hdiv, hmod]
      rfl
    rw [hg_eq, hbit_dec, dite_eq_left hr]
    dsimp only [outGW_eq, circuit_eval_apply, Function.comp_apply]
    cases ho : (D.Cg n).outputs ⟨r, hr⟩ with
    | input i => exact congrFun hinpY i
    | gate m =>
      have htr := (D.cg_sub n inp).1 m
      rwa [hinpY] at htr
  have hout0_val : ∀ k (hk : k < n),
      (mkProgram (D.S n) (D.linesF n)).trace I inp
        (wireCastLE (by dsimp [S_eq, b8_eq, b7_eq]; omega) (D.out0W n k hk)) =
        (h₀ (Fin.cons (x / 2 ^ (k + 1)) y)).testBit 0 := by
    intro k hk
    have hmax_sh : inputMaxEll (Fin.cons (x / 2 ^ (k + 1)) y) ≤ n := by
      rw [inputMaxEll_eq_sup]
      refine Finset.sup_le fun i _ => ?_
      cases i using Fin.cases with
      | zero => exact (ell_mono (Nat.div_le_self x _)).trans hx_le
      | succ j => exact (ell_le_inputMaxEll y j).trans hy_le
    have h0_eq := (hComp0 n (Fin.cons (x / 2 ^ (k + 1)) y) hmax_sh).symm
    rw [h0_eq, hbit_dec]
    dsimp only [out0W_eq]
    by_cases ho0 : 0 < D.outLen0 n
    · rw [dite_eq_left ho0, dite_eq_left ho0]
      dsimp only [circuit_eval_apply, Function.comp_apply]
      cases ho : (D.C0 n).outputs ⟨0, ho0⟩ with
      | input idx =>
        simpa only [inp, wireCastLE_comp, Program.trace,
          Wire.elim] using D.shift_val n k x y idx hx_le
      | gate m => exact (D.c0_sub n k hk x y hx_le).1 m
    · rw [dite_eq_right ho0, dite_eq_right ho0]
      exact D.g0_val n inp
  have hout1_val : ∀ k (hk : k < n),
      (mkProgram (D.S n) (D.linesF n)).trace I inp
        (wireCastLE (by dsimp [S_eq, b8_eq, b7_eq]; omega) (D.out1W n k hk)) =
        (h₁ (Fin.cons (x / 2 ^ (k + 1)) y)).testBit 0 := by
    intro k hk
    have hmax_sh : inputMaxEll (Fin.cons (x / 2 ^ (k + 1)) y) ≤ n := by
      rw [inputMaxEll_eq_sup]
      refine Finset.sup_le fun i _ => ?_
      cases i using Fin.cases with
      | zero => exact (ell_mono (Nat.div_le_self x _)).trans hx_le
      | succ j => exact (ell_le_inputMaxEll y j).trans hy_le
    have h1_eq := (hComp1 n (Fin.cons (x / 2 ^ (k + 1)) y) hmax_sh).symm
    rw [h1_eq, hbit_dec]
    dsimp only [out1W_eq]
    by_cases ho1 : 0 < D.outLen1 n
    · rw [dite_eq_left ho1, dite_eq_left ho1]
      dsimp only [circuit_eval_apply, Function.comp_apply]
      cases ho : (D.C1 n).outputs ⟨0, ho1⟩ with
      | input idx =>
        simpa only [inp, wireCastLE_comp, Program.trace,
          Wire.elim] using D.shift_val n k x y idx hx_le
      | gate m => exact (D.c1_sub n k hk x y hx_le).1 m
    · rw [dite_eq_right ho1, dite_eq_right ho1]
      exact D.g0_val n inp
  have hBlk6_val : ∀ j (hj : j < n),
      (mkProgram (D.S n) (D.linesF n)).trace I inp
        (.gate ⟨D.b6 n + 4 * j + 2, by dsimp [S_eq, b8_eq, b7_eq]; omega⟩) =
        if x.testBit j then (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0
        else (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 := by
    intro j hj
    have hxj : inp ⟨j, by
        have hn : n ≤ (p + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos p); omega⟩ =
        x.testBit j := by
      have h := encodeTupleBits_mul_add (Fin.cons x y) 0 ⟨j, hj⟩
      simpa [inp] using h
    have hv0 : (mkProgram (D.S n) (D.linesF n)).trace I inp
        (.gate ⟨D.b6 n + 4 * j, by dsimp [S_eq, b8_eq, b7_eq]; omega⟩) =
        (x.testBit j && (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0) := by
      change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨D.b6 n + 4 * j, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF_eq_blocks]
      rw [dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
        dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
        dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq]; omega),
        dite_eq_right (by dsimp [b6_eq, b5_eq]; omega),
        dite_eq_right (by dsimp [b6_eq]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b7_eq]; omega),
        dite_eq_left (show (D.b6 n + 4 * j - D.b6 n) % 4 = 0 by omega)]
      have hdiv0 : (D.b6 n + 4 * j - D.b6 n) / 4 = j := by omega
      dsimp only
      rw [hEvalOp (.and 2)
          (fun i => if i.val =
            0 then x.testBit j else (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0)
          _ (fun a => by
            dsimp only [Function.comp_apply]
            by_cases ha0 : (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0
            · rw [ite_eq_left ha0, ite_eq_left ha0]
              simp only [wireCastLE_input, Wire.elim]
              rw [← hxj]; exact congrArg inp (Fin.ext hdiv0)
            · rw [ite_eq_right ha0, ite_eq_right ha0, wireCastLE_comp]
              have hstep : ∀ (kv : ℕ) (hkv : kv < n), kv = j →
                  (mkProgram (D.S n) (D.linesF n)).trace I inp
                    (wireCastLE (by dsimp [S_eq, b8_eq, b7_eq]; omega) (D.out1W n kv hkv)) =
                    (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 := by
                intro kv hkv h; subst h; exact hout1_val kv hkv
              exact hstep _ _ hdiv0),
        Unbounded.interpretation_and]
      simp only [Fin.forall_fin_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      cases x.testBit j <;> cases (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;> rfl
    have hv1 : (mkProgram (D.S n) (D.linesF n)).trace I inp
        (.gate ⟨D.b6 n + 4 * j + 1, by dsimp [S_eq, b8_eq, b7_eq]; omega⟩) =
        (!x.testBit j && (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0) := by
      change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨D.b6 n + 4 * j + 1, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF_eq_blocks]
      rw [dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
        dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
        dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq]; omega),
        dite_eq_right (by dsimp [b6_eq, b5_eq]; omega),
        dite_eq_right (by dsimp [b6_eq]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by dsimp [b7_eq]; omega),
        dite_eq_right (show ¬((D.b6 n + 4 * j + 1 - D.b6 n) % 4 = 0) by omega),
        dite_eq_left (show (D.b6 n + 4 * j + 1 - D.b6 n) % 4 = 1 by omega)]
      have hdiv1 : (D.b6 n + 4 * j + 1 - D.b6 n) / 4 = j := by omega
      dsimp only
      rw [hEvalOp (.and 2)
          (fun i => if i.val = 0 then !x.testBit j
            else (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0)
          _ (fun a => by
            dsimp only [Function.comp_apply]
            by_cases ha0 : (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0
            · rw [ite_eq_left ha0, ite_eq_left ha0]
              simp only [wireCastLE_gate, Wire.elim]
              have hstep : (mkProgram (D.S n) (D.linesF n)).eval I inp
                  ⟨1 + (D.b6 n + 4 * j + 1 - D.b6 n) / 4, by
                    dsimp [S_eq, b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega⟩ =
                  (mkProgram (D.S n) (D.linesF n)).trace I inp
                    (.gate ⟨1 + j, by
                      dsimp [S_eq, b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega⟩) :=
                congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
                  (Fin.ext (by dsimp only; rw [hdiv1]))
              rw [hstep, D.g1_val n inp j hj, hxj]
            · rw [ite_eq_right ha0, ite_eq_right ha0, wireCastLE_comp]
              have hstep : ∀ (kv : ℕ) (hkv : kv < n), kv = j →
                  (mkProgram (D.S n) (D.linesF n)).trace I inp
                    (wireCastLE (by dsimp [S_eq, b8_eq, b7_eq]; omega) (D.out0W n kv hkv)) =
                    (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 := by
                intro kv hkv h; subst h; exact hout0_val kv hkv
              exact hstep _ _ hdiv1),
        Unbounded.interpretation_and]
      simp only [Fin.forall_fin_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      cases x.testBit j <;> cases (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;> rfl
    change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨D.b6 n + 4 * j + 2, _⟩ = _
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF_eq_blocks]
    rw [dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
      dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
      dite_eq_right (by dsimp [b6_eq, b5_eq, b4_eq]; omega),
      dite_eq_right (by dsimp [b6_eq, b5_eq]; omega),
      dite_eq_right (by dsimp [b6_eq]; omega),
      dite_eq_right (by omega),
      dite_eq_left (by dsimp [b7_eq]; omega),
      dite_eq_right (show ¬((D.b6 n + 4 * j + 2 - D.b6 n) % 4 = 0) by omega),
      dite_eq_right (show ¬((D.b6 n + 4 * j + 2 - D.b6 n) % 4 = 1) by omega),
      dite_eq_left (show (D.b6 n + 4 * j + 2 - D.b6 n) % 4 = 2 by omega)]
    have hdiv2 : (D.b6 n + 4 * j + 2 - D.b6 n) / 4 = j := by omega
    dsimp only
    rw [hEvalOp (.or 2)
        (fun i =>
          if i.val = 0 then (x.testBit j && (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0)
          else (!x.testBit j && (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0))
        _ (fun a => by
          dsimp only [Function.comp_apply]
          by_cases ha0 : (Fin.cast (D.φ.arity_eq (.or 2)) a).val = 0
          · rw [ite_eq_left ha0, ite_eq_left ha0]
            simp only [wireCastLE_gate, Wire.elim]
            rw [← hv0]
            exact congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
              (Fin.ext (by dsimp only; rw [hdiv2]))
          · rw [ite_eq_right ha0, ite_eq_right ha0]
            simp only [wireCastLE_gate, Wire.elim]
            rw [← hv1]
            exact congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
              (Fin.ext (by dsimp only; rw [hdiv2]))),
      Unbounded.interpretation_or]
    simp only [Fin.exists_fin_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
    cases x.testBit j <;> cases (h₁ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;>
      cases (h₀ (Fin.cons (x / 2 ^ (j + 1)) y)).testBit 0 <;> rfl
  have heval : (D.C n).eval I (encodeTupleBits n v) =
      fun j : Fin (D.outLen n) => (f x y).testBit j.val := by
    rw [hv_eq]
    funext j
    change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨D.b8 n + j.val, _⟩ =
      (f x y).testBit j.val
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    dsimp only [Line.mapWires, linesF_eq_blocks]
    rw [dite_eq_right (by dsimp [b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
      dite_eq_right (by dsimp [b8_eq, b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
      dite_eq_right (by dsimp [b8_eq, b7_eq, b6_eq, b5_eq, b4_eq]; omega),
      dite_eq_right (by dsimp [b8_eq, b7_eq, b6_eq, b5_eq]; omega),
      dite_eq_right (by dsimp [b8_eq, b7_eq, b6_eq]; omega),
      dite_eq_right (by dsimp [b8_eq, b7_eq]; omega),
      dite_eq_right (by dsimp [b8_eq]; omega),
      dite_eq_right (by omega)]
    have hBlk7_val : ∀ L (hL : L ≤ n),
        (mkProgram (D.S n) (D.linesF n)).trace I inp
          (.gate ⟨D.b7 n + j.val * D.Sn n + L, by
            have hLn := D.n1_le_sn n
            have hmul : (j.val + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S_eq, b8_eq]; omega⟩) =
          (decide (ell x = L) &&
            if j.val < L then
              if x.testBit j.val then (h₁ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
              else (h₀ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
            else (g y).testBit (j.val - L)) := by
      intro L hL
      have hLn := D.n1_le_sn n
      have hdiv : (D.b7 n + j.val * D.Sn n + L - D.b7 n) / D.Sn n = j.val := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (D.sn_pos n),
          Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (D.b7 n + j.val * D.Sn n + L - D.b7 n) % D.Sn n = L := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega)]
      change (mkProgram (D.S n) (D.linesF n)).eval I inp ⟨D.b7 n + j.val * D.Sn n + L, _⟩ = _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      dsimp only [Line.mapWires, linesF_eq_blocks]
      rw [dite_eq_right (by dsimp [b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
        dite_eq_right (by dsimp [b7_eq, b6_eq, b5_eq, b4_eq, b3_eq, b2_eq]; omega),
        dite_eq_right (by dsimp [b7_eq, b6_eq, b5_eq, b4_eq]; omega),
        dite_eq_right (by dsimp [b7_eq, b6_eq, b5_eq]; omega),
        dite_eq_right (by dsimp [b7_eq, b6_eq]; omega),
        dite_eq_right (by dsimp [b7_eq]; omega),
        dite_eq_right (by omega),
        dite_eq_left (by
          have hmul : (j.val + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ j.isLt
          rw [Nat.succ_mul] at hmul; dsimp [b8_eq]; omega),
        dite_eq_left (by rw [hmod]; exact hL)]
      dsimp only
      rw [hEvalOp (.and 2)
          (fun i =>
            if i.val = 0 then decide (ell x = L)
            else if j.val < L then
              if x.testBit j.val then (h₁ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
              else (h₀ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
            else (g y).testBit (j.val - L))
          _ (fun a => by
            dsimp only [Function.comp_apply]
            by_cases ha0 : (Fin.cast (D.φ.arity_eq (.and 2)) a).val = 0
            · rw [ite_eq_left ha0, ite_eq_left ha0]
              simp only [wireCastLE_gate, Wire.elim]
              rw [← hG2_val L hL]
              exact congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
                (Fin.ext (by dsimp only; rw [hmod]))
            · rw [ite_eq_right ha0, ite_eq_right ha0]
              by_cases hjl : j.val < L
              · rw [dite_eq_left (by rw [hdiv, hmod]; exact hjl), ite_eq_left hjl]
                simp only [wireCastLE_gate, Wire.elim]
                rw [← hBlk6_val j.val (by omega)]
                exact congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
                  (Fin.ext (by dsimp only; rw [hdiv]))
              · rw [dite_eq_right (by rw [hdiv, hmod]; exact hjl), ite_eq_right hjl]
                by_cases hgl : j.val - L < D.outLenG n
                · rw [dite_eq_left (by rw [hdiv, hmod]; exact hgl), wireCastLE_comp]
                  have hstep : ∀ (rv : ℕ) (hrv : rv < D.outLenG n), rv = j.val - L →
                      (mkProgram (D.S n) (D.linesF n)).trace I inp
                        (wireCastLE (by dsimp [S_eq, b8_eq]; omega) (D.outGW n rv hrv)) =
                        (g y).testBit (j.val - L) := by
                    intro rv hrv h; subst h; exact houtG_val (j.val - L) hrv
                  exact hstep _ _ (by rw [hdiv, hmod])
                · rw [dite_eq_right (by rw [hdiv, hmod]; exact hgl)]
                  have hg0 := D.g0_val n inp
                  have hgy : g y = decodeBitsNat ((D.Cg n).eval I (encodeTupleBits n y)) :=
                    (hCompG n y hy_le).symm
                  rw [hgy, hbit_dec, dite_eq_right hgl]
                  exact hg0),
        Unbounded.interpretation_and]
      simp only [Fin.forall_fin_two, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      cases decide (ell x = L) <;>
        cases (if j.val < L then
            if x.testBit j.val then (h₁ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
            else (h₀ (Fin.cons (x / 2 ^ (j.val + 1)) y)).testBit 0
          else (g y).testBit (j.val - L)) <;> rfl
    dsimp only
    rw [hEvalOp (.or (n + 1))
        (fun L => (mkProgram (D.S n) (D.linesF n)).trace I inp
          (.gate ⟨D.b7 n + j.val * D.Sn n + L.val, by
            have hLn := D.n1_le_sn n
            have hLlt : L.val < n + 1 := L.isLt
            have hmul : (j.val + 1) * D.Sn n ≤ D.outLen n * D.Sn n :=
              Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S_eq, b8_eq]; omega⟩))
        _ (fun a => by
          simp only [Function.comp_apply, wireCastLE_gate, Wire.elim,
            Program.trace]
          exact congrArg ((mkProgram (D.S n) (D.linesF n)).eval I inp)
            (Fin.ext (by simp only [Nat.add_sub_cancel_left]))),
      Unbounded.interpretation_or]
    have hiff : (∃ L : Fin (n + 1),
        (mkProgram (D.S n) (D.linesF n)).trace I inp
          (.gate ⟨D.b7 n + j.val * D.Sn n + L.val, by
            have hLn := D.n1_le_sn n
            have hmul : (j.val + 1) * D.Sn n ≤ D.outLen n * D.Sn n := Nat.mul_le_mul_right _ j.isLt
            rw [Nat.succ_mul] at hmul; dsimp [S_eq, b8_eq]; omega⟩) = true) ↔
        (f x y).testBit j.val = true := by
      constructor
      · rintro ⟨L, hL⟩
        rw [hBlk7_val L.val (Nat.le_of_lt_succ L.isLt)] at hL
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hL
        rw [isCRN_testBit hcrn, hL.1]
        exact hL.2
      · intro htb
        refine ⟨⟨ell x, Nat.lt_succ_of_le hx_le⟩, ?_⟩
        rw [hBlk7_val (ell x) hx_le]
        simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
        rwa [isCRN_testBit hcrn] at htb
    cases hb : (f x y).testBit j.val
    · exact decide_eq_false fun h => by rw [hiff.mp h] at hb; simp at hb
    · exact decide_eq_true (hiff.mpr hb)
  rw [heval]
  have hell_le : ell (f x y) ≤ D.outLen n := by
    have hgy_le : ell (g y) ≤ D.outLenG n := by
      have hgy := (hCompG n y hy_le).symm
      rw [hgy, ell_le_iff, decodeBitsNat_eq_range]
      have haux : ∀ k, (∑ i ∈ range k,
          (if hi : i < D.outLenG n then
            ((D.Cg n).eval I (encodeTupleBits n y) ⟨i, hi⟩).toNat else 0) * 2 ^ i) < 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ']
          have hle1 : (if hi : k < D.outLenG n then
              ((D.Cg n).eval I (encodeTupleBits n y) ⟨k, hi⟩).toNat else 0) ≤ 1 := by
            split_ifs with hi
            · cases ((D.Cg n).eval I (encodeTupleBits n y) ⟨k, hi⟩) <;> decide
            · omega
          have hmul : (if hi : k < D.outLenG n then
              ((D.Cg n).eval I (encodeTupleBits n y) ⟨k, hi⟩).toNat else 0) * 2 ^ k ≤ 1 * 2 ^ k :=
            Nat.mul_le_mul_right _ hle1
          omega
      exact haux (D.outLenG n)
    have hf_le := ell_crn_le hcrn x y
    dsimp [outLen_eq]; omega
  exact decodeBitsNat_testBit_eq hell_le

end CRNCircuitBuilder

/-- `LinearCircClass σ I kindOf` is closed under concatenation recursion on notation (`CRN`). -/
theorem crn_mem_LinearCircClass {σ : Signature} {I : Interpretation σ Bool}
    (φ : Unbounded.signature.Hom σ) [hφ : φ.Preserves Unbounded.interpretation I]
    {kindOf : σ.Op → ℕ} (hKind : ∀ op, kindOf (φ op) = unboundedOpKind op)
    {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ LinearCircClass σ I kindOf p)
    (hh0 : h₀ ∈ LinearCircClass σ I kindOf (p + 1))
    (hh1 : h₁ ∈ LinearCircClass σ I kindOf (p + 1))
    (hcrn : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ LinearCircClass σ I kindOf (p + 1) := by
  classical
  rcases hg with ⟨dg, Kg, outLenG, Cg, hWg, hCompG⟩
  rcases hh0 with ⟨d0, K0, outLen0, C0, hW0, hComp0⟩
  rcases hh1 with ⟨d1, K1, outLen1, C1, hW1, hComp1⟩
  let D : CRNCircuitBuilder σ I kindOf p :=
    { φ := φ, hφ := hφ, hKind := hKind
      dg := dg, Kg := Kg, outLenG := outLenG, Cg := Cg, hWg := hWg
      d0 := d0, K0 := K0, outLen0 := outLen0, C0 := C0, hW0 := hW0
      d1 := d1, K1 := K1, outLen1 := outLen1, C1 := C1, hW1 := hW1 }
  exact ⟨D.D0 + 4, D.K', D.outLen, D.C, D.linearCircWitness, D.computes hCompG hComp0 hComp1 hcrn⟩

/-- `LinearFAC0` is closed under concatenation recursion on notation (`CRN`). -/
theorem crn_mem_LinearFAC0 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ LinearFAC0 p) (hh0 : h₀ ∈ LinearFAC0 (p + 1)) (hh1 : h₁ ∈ LinearFAC0 (p + 1))
    (hcrn : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ LinearFAC0 (p + 1) :=
  crn_mem_LinearCircClass (Signature.Hom.id Unbounded.signature) (fun _ => rfl) hg hh0 hh1 hcrn

/-- `LinearFTC0` is closed under concatenation recursion on notation (`CRN`). -/
theorem crn_mem_LinearFTC0 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ}
    {f : ℕ → (Fin p → ℕ) → ℕ}
    (hg : g ∈ LinearFTC0 p) (hh0 : h₀ ∈ LinearFTC0 (p + 1)) (hh1 : h₁ ∈ LinearFTC0 (p + 1))
    (hcrn : IsCRN g (fun x y => h₀ (Fin.cons x y)) (fun x y => h₁ (Fin.cons x y)) f) :
    (fun v : Fin (p + 1) → ℕ => f (v 0) (Fin.tail v)) ∈ LinearFTC0 (p + 1) :=
  crn_mem_LinearCircClass Unbounded.toExt (fun _ => rfl) hg hh0 hh1 hcrn

end Papers.arxiv_2508_19392
