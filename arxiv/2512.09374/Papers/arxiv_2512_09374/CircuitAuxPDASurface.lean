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

public import Papers.arxiv_2512_09374.CircuitDoubleCountDefs
public import Papers.arxiv_2512_09374.StreamingReaders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transparent Mixed-Radix `AuxPDA` Surface Indexing and `auxPDACircuit`

Provides a computable, fully `@[expose]`d little-endian mixed-radix indexing `surfaceEquivFin` of
`Turing.AuxPDA.BoundedSurfaceCfg` matching `compiledSurfaceCount`, the resulting normal-form
balanced-depth `SAC^1` circuit `auxPDACircuit`, and the dynamic base-3 place-value vector loop
`Pow3VecState`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

/-! ### 1. Little-Endian Base-`B` Tuple Bijection and Base-3 Single-Cell Update -/

section LittleEndianRadix

/-- Replace the base-3 digit at place value `P = 3 ^ j` in `T` by `d < 3`. -/
@[expose] def updateBase3 (T P d : ℕ) : ℕ :=
  (T / (3 * P)) * (3 * P) + d * P + T % P

/-- Constant `k`-digit base-`B` code for `(c, …, c)`. -/
@[expose] def constTupleCode : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, B, c => c + B * constTupleCode k B c

theorem constTupleCode_succ (k B c : ℕ) :
    constTupleCode (k + 1) B c = c + B * constTupleCode k B c := rfl

theorem constTupleCode_zero (k B : ℕ) : constTupleCode k B 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constTupleCode, ih]

theorem constTupleCode_lt (k B c : ℕ) (hc : c < B) : constTupleCode k B c < B ^ k := by
  induction k with
  | zero => simp [constTupleCode]
  | succ k ih =>
    simp only [constTupleCode, pow_succ']
    have h1 : constTupleCode k B c + 1 ≤ B ^ k := ih
    calc c + B * constTupleCode k B c
        < B + B * constTupleCode k B c := Nat.add_lt_add_right hc _
      _ = B * (constTupleCode k B c + 1) := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_left B h1

theorem constTupleCode_ptls (k : ℕ) :
    PolyTimeLinSpace (fun p : ℕ × ℕ => constTupleCode k p.1 p.2)
      (encPair encNat encNat) encNat := by
  induction k with
  | zero => exact .const 0
  | succ k ih =>
    exact (PolyTimeLinSpace.snd.natAdd (PolyTimeLinSpace.fst.natMul ih)).of_fun_eq fun _ => rfl

/-- Explicit little-endian mixed-radix bijection `(Fin k → Fin B) ≃ Fin (B ^ k)`. -/
@[expose] def finFunLittleEquivFin : (k B : ℕ) → 0 < B → (Fin k → Fin B) ≃ Fin (B ^ k)
  | 0, _, _ =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun f => funext fun i => i.elim0
      right_inv := fun x =>
        Fin.ext (by dsimp; have h : x.val < 1 := (by simpa only [pow_zero] using x.isLt); omega) }
  | k + 1, B, hB =>
    { toFun := fun f =>
        let tail := finFunLittleEquivFin k B hB (fun i => f i.succ)
        ⟨(f 0).val + B * tail.val, by
          rw [pow_succ']
          have h0 : (f 0).val < B := (f 0).isLt
          have ht : tail.val + 1 ≤ B ^ k := tail.isLt
          calc (f 0).val + B * tail.val < B + B * tail.val := Nat.add_lt_add_right h0 _
            _ = B * (tail.val + 1) := by ring
            _ ≤ B * B ^ k := Nat.mul_le_mul_left B ht⟩
      invFun := fun x =>
        Fin.cons ⟨x.val % B, Nat.mod_lt _ hB⟩
          ((finFunLittleEquivFin k B hB).symm ⟨x.val / B, by
            rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
            exact x.isLt⟩)
      left_inv := fun f => by
        funext i
        refine Fin.cases ?_ ?_ i
        · ext
          simp only [Fin.cons_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
        · intro j
          simp only [Fin.cons_succ]
          set tail := finFunLittleEquivFin k B hB (fun i => f i.succ)
          have hdiv : ((f 0).val + B * tail.val) / B = tail.val := by
            rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (f 0).isLt, zero_add]
          have hfin : ∀ h, (⟨((f 0).val + B * tail.val) / B, h⟩ : Fin (B ^ k)) = tail :=
            fun _ => Fin.ext hdiv
          have hinv : (finFunLittleEquivFin k B hB).symm tail j = f j.succ :=
            congrArg (fun g => g j) ((finFunLittleEquivFin k B hB).left_inv (fun i => f i.succ))
          rw [hfin]; exact hinv
      right_inv := fun x => by
        ext
        simp only [Fin.cons_zero, Fin.cons_succ, Equiv.apply_symm_apply]
        rw [Nat.add_comm, Nat.div_add_mod] }

theorem finFunLittleEquivFin_symm_val {k B : ℕ} (hB : 0 < B) (x : Fin (B ^ k)) (i : Fin k) :
    ((finFunLittleEquivFin k B hB).symm x i).val = (x.val / B ^ i.val) % B := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · simp [finFunLittleEquivFin]
    · intro j
      have h1 := ih ⟨x.val / B, by rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]; exact x.isLt⟩ j
      simpa [finFunLittleEquivFin, Nat.div_div_eq_div_mul, pow_succ'] using h1

theorem finFunLittleEquivFin_apply_val {k B : ℕ} (hB : 0 < B) (f : Fin k → Fin B) (i : Fin k) :
    ((finFunLittleEquivFin k B hB f).val / B ^ i.val) % B = (f i).val := by
  have h := finFunLittleEquivFin_symm_val hB (finFunLittleEquivFin k B hB f) i
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

theorem finFunLittleEquivFin_apply_const {k B : ℕ} (hB : 0 < B) (c : Fin B) :
    (finFunLittleEquivFin k B hB (fun _ => c)).val = constTupleCode k B c.val := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finFunLittleEquivFin, constTupleCode, ih]

theorem finFunLittleEquivFin_update_base3 {W : ℕ} (f : Fin W → Fin 3) (j : Fin W) (d : Fin 3) :
    (finFunLittleEquivFin W 3 (by decide) (Function.update f j d)).val =
      updateBase3 (finFunLittleEquivFin W 3 (by decide) f).val (3 ^ j.val) d.val := by
  induction W with
  | zero => exact j.elim0
  | succ W ih =>
    refine Fin.cases ?_ ?_ j
    · simp only [finFunLittleEquivFin, Equiv.coe_fn_mk, updateBase3, Fin.val_zero, pow_zero,
        mul_one, Nat.mod_one, add_zero, Function.update_self]
      have htail : (fun i : Fin W => Function.update f 0 d i.succ) = fun i => f i.succ :=
        funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) d f
      rw [htail, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt (f 0).isLt,
        zero_add, mul_comm _ 3, add_comm]
    · intro j'
      have h0 : Function.update f j'.succ d 0 = f 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j').symm d f
      have htail : (fun i : Fin W => Function.update f j'.succ d i.succ) =
          Function.update (fun i => f i.succ) j' d :=
        funext fun i => by
          by_cases h : i = j'
          · subst h; simp
          · simp [Function.update_of_ne, h, Fin.succ_inj]
      have hih := ih (fun i => f i.succ) j'
      set a := (f 0).val
      set T := (finFunLittleEquivFin W 3 (by decide) (fun i => f i.succ)).val
      set P := 3 ^ j'.val
      have ha3 : a < 3 := (f 0).isLt
      have hdiv : (a + 3 * T) / (3 * (3 * P)) = T / (3 * P) := by
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
          Nat.div_eq_of_lt ha3, zero_add]
      have hmod : (a + 3 * T) % (3 * P) = a + 3 * (T % P) := by
        have hP : 0 < P := Nat.pow_pos (by decide)
        have hlt : a + 3 * (T % P) < 3 * P := by
          have := Nat.mod_lt T hP; nlinarith
        have hEq : a + 3 * T = (3 * P) * (T / P) + (a + 3 * (T % P)) := by
          have := Nat.div_add_mod T P; linarith
        rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have h3s : 3 ^ j'.succ.val = 3 * P := by rw [Fin.val_succ, pow_succ']
      rw [h3s]
      simp only [finFunLittleEquivFin, Equiv.coe_fn_mk, h0, htail, hih]
      change a + 3 * updateBase3 T P d.val = updateBase3 (a + 3 * T) (3 * P) d.val
      unfold updateBase3
      rw [hdiv, hmod]
      ring

theorem updateBase3_ptls :
    PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => updateBase3 p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
  let encIn := encPair (encPair encNat encNat) encNat
  have hT : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
  have hP : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst
  have hd : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat := PolyTimeLinSpace.snd
  have h3P := (PolyTimeLinSpace.const 3).natMul hP
  exact (((hT.natDiv h3P).natMul h3P).natAdd (hd.natMul hP) |>.natAdd (hT.natMod hP)).of_fun_eq
    fun _ => rfl

/-! ### 2. Dynamic Base-3 Place-Value Vector Loop (`Pow3VecState`) -/

/-- Packed vector `∑ i < k, 3 ^ ((wpCode / W ^ i) % W) * P3 ^ i`. -/
@[expose] def pow3VecCode : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | k + 1, W, P3, wpCode => 3 ^ (wpCode % W) + P3 * pow3VecCode k W P3 (wpCode / W)

theorem pow3VecCode_zero (W P3 wpCode : ℕ) : pow3VecCode 0 W P3 wpCode = 0 := rfl

theorem pow3VecCode_succ (k W P3 wpCode : ℕ) :
    pow3VecCode (k + 1) W P3 wpCode = 3 ^ (wpCode % W) + P3 * pow3VecCode k W P3 (wpCode / W) := rfl

theorem pow3VecCode_lt {k W P3 wpCode : ℕ} (hW : 0 < W) (hP3 : P3 = 3 ^ W) :
    pow3VecCode k W P3 wpCode < P3 ^ k := by
  induction k generalizing wpCode with
  | zero => simp [pow3VecCode]
  | succ k ih =>
    simp only [pow3VecCode, pow_succ']
    have hlt : 3 ^ (wpCode % W) < P3 := by
      rw [hP3]; exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt wpCode hW)
    have hrest : pow3VecCode k W P3 (wpCode / W) + 1 ≤ P3 ^ k := ih
    calc 3 ^ (wpCode % W) + P3 * pow3VecCode k W P3 (wpCode / W)
        < P3 + P3 * pow3VecCode k W P3 (wpCode / W) := Nat.add_lt_add_right hlt _
      _ = P3 * (pow3VecCode k W P3 (wpCode / W) + 1) := by ring
      _ ≤ P3 * P3 ^ k := Nat.mul_le_mul_left P3 hrest

theorem pow3VecCode_digit {k W P3 wpCode : ℕ} (hW : 0 < W) (hP3 : P3 = 3 ^ W) (i : Fin k) :
    (pow3VecCode k W P3 wpCode / P3 ^ i.val) % P3 = 3 ^ ((wpCode / W ^ i.val) % W) := by
  induction k generalizing wpCode with
  | zero => exact i.elim0
  | succ k ih =>
    have hP3_pos : 0 < P3 := by rw [hP3]; positivity
    have hlt : 3 ^ (wpCode % W) < P3 := by
      rw [hP3]; exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt wpCode hW)
    refine Fin.cases ?_ ?_ i
    · simp only [pow3VecCode, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · intro j
      simp only [pow3VecCode, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hP3_pos, Nat.div_eq_of_lt hlt,
        zero_add, ih j, Nat.div_div_eq_div_mul]

/-- State `((W, P3, idx), (wpRem, rem, curPow), (tapeBase, acc))` computing `pow3VecCode`. -/
abbrev Pow3VecState := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ)

/-- Canonical binary encoding of `Pow3VecState`. -/
@[expose] def encPow3VecState : Pow3VecState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat encNat))
    (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat))

theorem encPow3VecState_apply (s : Pow3VecState) :
    encPow3VecState s =
      encPair (encPair encNat (encPair encNat encNat))
        (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat)) s := rfl

/-- Initial state for iterating base-3 work-tape coordinate decoding. -/
@[expose] def pow3VecStart (W P3 wpCode : ℕ) : Pow3VecState :=
  ((W, P3, 0), (wpCode, wpCode % W, 1), (1, 0))

theorem pow3VecStart_eq (W P3 wpCode : ℕ) :
    pow3VecStart W P3 wpCode = ((W, P3, 0), (wpCode, wpCode % W, 1), (1, 0)) := rfl

/-- Termination predicate for base-3 work-tape coordinate decoding. -/
@[expose] def pow3VecDone (k : ℕ) (s : Pow3VecState) : Bool := decide (k ≤ s.1.2.2)

theorem pow3VecDone_eq (k : ℕ) (s : Pow3VecState) :
    pow3VecDone k s = decide (k ≤ s.1.2.2) := rfl

/-- Extracted accumulator from a finished `Pow3VecState`. -/
@[expose] def pow3VecAns (s : Pow3VecState) : ℕ := s.2.2.2

/-- Single step of the base-3 work-tape coordinate decoder. -/
@[expose] def pow3VecNext (k : ℕ) (s : Pow3VecState) : Pow3VecState :=
  let ((W, P3, idx), (wpRem, rem, curPow), (tapeBase, acc)) := s
  if k ≤ idx then s
  else if 0 < rem then ((W, P3, idx), (wpRem, rem - 1, curPow * 3), (tapeBase, acc))
  else
    let wpNext := wpRem / W
    ((W, P3, idx + 1), (wpNext, wpNext % W, 1), (tapeBase * P3, acc + curPow * tapeBase))

theorem pow3VecNext_eq (k : ℕ) (s : Pow3VecState) :
    pow3VecNext k s =
      let ((W, P3, idx), (wpRem, rem, curPow), (tapeBase, acc)) := s
      if k ≤ idx then s
      else if 0 < rem then ((W, P3, idx), (wpRem, rem - 1, curPow * 3), (tapeBase, acc))
      else
        let wpNext := wpRem / W
        ((W, P3, idx + 1), (wpNext, wpNext % W, 1), (tapeBase * P3, acc + curPow * tapeBase)) := rfl

theorem pow3VecStart_ptls :
    PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => pow3VecStart p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encPow3VecState := by
  let encIn := encPair (encPair encNat encNat) encNat
  have hW : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
  have hP : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encNat :=
    PolyTimeLinSpace.snd.comp PolyTimeLinSpace.fst
  have hwp : PolyTimeLinSpace (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat := PolyTimeLinSpace.snd
  let c (v : ℕ) : PolyTimeLinSpace (fun _ : (ℕ × ℕ) × ℕ => v) encIn encNat := .const v
  have h1 := hW.prod (hP.prod (c 0))
  have h2 := hwp.prod ((hwp.natMod hW).prod (c 1))
  have h3 := (c 1).prod (c 0)
  exact (h1.prod (h2.prod h3)).of_fun_eq fun _ => rfl

theorem pow3VecNext_ptls (k : ℕ) :
    PolyTimeLinSpace (pow3VecNext k) encPow3VecState encPow3VecState := by
  let encIn := encPow3VecState
  let c (v : ℕ) : PolyTimeLinSpace (fun _ : Pow3VecState => v) encIn encNat := .const v
  have hA := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat))
  have hBC := PolyTimeLinSpace.snd (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair (encPair encNat (encPair encNat encNat)) (encPair encNat encNat))
  have hB := PolyTimeLinSpace.fst.comp hBC
  have hC := PolyTimeLinSpace.snd.comp hBC
  have hW := PolyTimeLinSpace.fst.comp hA
  have hP := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA
  have hIdx := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hA
  have hWp := PolyTimeLinSpace.fst.comp hB
  have hRem := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hB
  have hCur := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hB
  have hBase := PolyTimeLinSpace.fst.comp hC
  have hAcc := PolyTimeLinSpace.snd.comp hC
  have hStepIn :=
    (hW.prod (hP.prod hIdx)).prod
      ((hWp.prod (hRem.natPred.prod (hCur.natMul (c 3)))).prod (hBase.prod hAcc))
  have hWpNext := hWp.natDiv hW
  have hStepOut :=
    (hW.prod (hP.prod hIdx.natSucc)).prod
      ((hWpNext.prod ((hWpNext.natMod hW).prod (c 1))).prod
        ((hBase.natMul hP).prod (hAcc.natAdd (hCur.natMul hBase))))
  exact (PolyTimeLinSpace.iteDecide ((c k).natLe hIdx) PolyTimeLinSpace.id
    (PolyTimeLinSpace.iteDecide ((c 0).natLt hRem) hStepIn hStepOut)).of_fun_eq
    fun s => by rcases s with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩⟩; rfl

theorem pow3Vec_run (k W P3 wpCode subMax PosMax B : ℕ) (input : List Bool)
    (hW : 0 < W) (hP3 : P3 = 3 ^ W)
    (hB : 32 * (Nat.log2 B + 1) + 32 ≤ subMax)
    (hBW : W ≤ B) (hBP : P3 ≤ B) (hBk : k ≤ B) (hBwp : wpCode ≤ B) (hBPk : P3 ^ k ≤ B) :
    ∃ s1, DetSubRun encPow3VecState (pow3VecDone k) (fun _ => .nop) (fun p => pow3VecNext k p.1)
        input subMax PosMax (k * W) (pow3VecStart W P3 wpCode) s1 ∧
      pow3VecAns s1 = pow3VecCode k W P3 wpCode := by
  have hEnc : ∀ a b c d e f g h,
      a ≤ B → b ≤ B → c ≤ B → d ≤ B → e ≤ B → f ≤ B → g ≤ B → h ≤ B →
      (encPow3VecState ((a, b, c), (d, e, f), (g, h))).length ≤ subMax := by
    intro a b c d e f g h ha hb hc hd he hf hg hh
    have hL : ∀ z ≤ B, (encNat z).length ≤ Nat.log2 B + 1 := fun z hz =>
      (length_encNat_le_of_le hz).trans (length_encNat_le_log2_succ B)
    have h1 := hL a ha; have h2 := hL b hb; have h3 := hL c hc; have h4 := hL d hd
    have h5 := hL e he; have h6 := hL f hf; have h7 := hL g hg; have h8 := hL h hh
    simp only [encPow3VecState, length_encPair]; omega
  have hP3_pos : 0 < P3 := by rw [hP3]; positivity
  have h1B : 1 ≤ B := hP3_pos.trans_le hBP
  have hInner : ∀ rem j idx wpRem acc,
      idx < k → wpRem ≤ wpCode → j + rem = wpRem % W → acc ≤ P3 ^ idx →
      ∀ sEnd tRem,
        DetSubRun encPow3VecState (pow3VecDone k) (fun _ => .nop) (fun p => pow3VecNext k p.1)
          input subMax PosMax tRem
          ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc)) sEnd →
        DetSubRun encPow3VecState (pow3VecDone k) (fun _ => .nop) (fun p => pow3VecNext k p.1)
          input subMax PosMax (rem + tRem)
          ((W, P3, idx), (wpRem, rem, 3 ^ j), (P3 ^ idx, acc)) sEnd := by
    intro rem
    induction rem with
    | zero =>
      intro j idx wpRem acc _ _ hj _ sEnd tRem hCont
      have hj' : j = wpRem % W := by omega
      subst hj'; simpa using hCont
    | succ r ih =>
      intro j idx wpRem acc hidx hwp hj hacc sEnd tRem hCont
      have hnotk : ¬ k ≤ idx := by omega
      have hcurLe : 3 ^ j ≤ P3 := by
        rw [hP3]; exact Nat.pow_le_pow_right (by decide) (by have := Nat.mod_lt wpRem hW; omega)
      have hPk_i : P3 ^ idx ≤ B := (Nat.pow_le_pow_right hP3_pos hidx.le).trans hBPk
      have hSz := hEnc W P3 idx wpRem (r + 1) (3 ^ j) (P3 ^ idx) acc hBW hBP
        (hidx.le.trans hBk) (hwp.trans hBwp)
        (by have := Nat.mod_lt wpRem hW; omega) (hcurLe.trans hBP) hPk_i (hacc.trans hPk_i)
      have hStep := ih (j + 1) idx wpRem acc hidx hwp (by omega) hacc sEnd tRem hCont
      have hNxt : pow3VecNext k ((W, P3, idx), (wpRem, r + 1, 3 ^ j), (P3 ^ idx, acc)) =
          ((W, P3, idx), (wpRem, r, 3 ^ (j + 1)), (P3 ^ idx, acc)) := by
        simp [pow3VecNext, hnotk, pow_succ]
      rw [show r + 1 + tRem = (r + tRem) + 1 by omega, DetSubRun.succ_iff]
      refine ⟨hSz, ?_⟩
      simp only [pow3VecDone, hnotk, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hNxt]; exact hStep
  have hOuter : ∀ remK idx wpRem acc,
      idx + remK = k → wpRem ≤ wpCode → acc ≤ P3 ^ idx →
      acc + P3 ^ idx * pow3VecCode remK W P3 wpRem = pow3VecCode k W P3 wpCode →
      ∃ s1, DetSubRun encPow3VecState (pow3VecDone k) (fun _ => .nop) (fun p => pow3VecNext k p.1)
          input subMax PosMax (remK * W)
          ((W, P3, idx), (wpRem, wpRem % W, 1), (P3 ^ idx, acc)) s1 ∧
        pow3VecAns s1 = pow3VecCode k W P3 wpCode := by
    intro remK
    induction remK with
    | zero =>
      intro idx wpRem acc hidx hwp hacc hinv
      have hkEq : idx = k := by omega
      subst hkEq
      have haccEq : acc = pow3VecCode idx W P3 wpCode := by simpa [pow3VecCode] using hinv
      have hSz := hEnc W P3 idx wpRem (wpRem % W) 1 (P3 ^ idx) acc hBW hBP hBk
        (hwp.trans hBwp) ((Nat.mod_lt wpRem hW).le.trans hBW) h1B hBPk (hacc.trans hBPk)
      rw [zero_mul]
      exact ⟨((W, P3, idx), (wpRem, wpRem % W, 1), (P3 ^ idx, acc)),
        ⟨by simp [pow3VecDone], rfl, hSz⟩, haccEq⟩
    | succ r ih =>
      intro idx wpRem acc hidx hwp hacc hinv
      have hidxLt : idx < k := by omega
      have hmodLt : wpRem % W < W := Nat.mod_lt wpRem hW
      set wpNext := wpRem / W
      set accNext := acc + 3 ^ (wpRem % W) * P3 ^ idx
      have haccNextLe : accNext ≤ P3 ^ (idx + 1) := by
        rw [pow_succ]
        have h3lt : 3 ^ (wpRem % W) + 1 ≤ P3 := by
          rw [hP3]; exact Nat.pow_lt_pow_right (by decide) hmodLt
        calc acc + 3 ^ (wpRem % W) * P3 ^ idx
            ≤ P3 ^ idx + 3 ^ (wpRem % W) * P3 ^ idx := Nat.add_le_add_right hacc _
          _ = (3 ^ (wpRem % W) + 1) * P3 ^ idx := by ring
          _ ≤ P3 * P3 ^ idx := Nat.mul_le_mul_right _ h3lt
          _ = P3 ^ idx * P3 := by ring
      have hinvNext : accNext + P3 ^ (idx + 1) * pow3VecCode r W P3 wpNext =
          pow3VecCode k W P3 wpCode := by
        rw [← hinv]
        simp only [accNext, pow3VecCode, wpNext, pow_succ]
        ring
      obtain ⟨s1, hRunNext, hAns1⟩ := ih (idx + 1) wpNext accNext (by omega)
        ((Nat.div_le_self wpRem W).trans hwp) haccNextLe hinvNext
      have hPk_i : P3 ^ idx ≤ B := (Nat.pow_le_pow_right hP3_pos hidxLt.le).trans hBPk
      have h3Le : 3 ^ (wpRem % W) ≤ P3 := by
        rw [hP3]; exact Nat.pow_le_pow_right (by decide) hmodLt.le
      have hSz0 := hEnc W P3 idx wpRem 0 (3 ^ (wpRem % W)) (P3 ^ idx) acc hBW hBP
        (hidxLt.le.trans hBk) (hwp.trans hBwp) (Nat.zero_le B) (h3Le.trans hBP) hPk_i
        (hacc.trans hPk_i)
      have hnotk : ¬ k ≤ idx := by omega
      have hNxt : pow3VecNext k ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc)) =
          ((W, P3, idx + 1), (wpNext, wpNext % W, 1), (P3 ^ (idx + 1), accNext)) := by
        simp [pow3VecNext, hnotk, wpNext, accNext, pow_succ]
      have hOutStep : DetSubRun encPow3VecState (pow3VecDone k) (fun _ => .nop)
          (fun p => pow3VecNext k p.1) input subMax PosMax (r * W + 1)
          ((W, P3, idx), (wpRem, 0, 3 ^ (wpRem % W)), (P3 ^ idx, acc)) s1 := by
        rw [DetSubRun.succ_iff]
        refine ⟨hSz0, ?_⟩
        simp only [pow3VecDone, hnotk, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hNxt]; exact hRunNext
      have hFull := hInner (wpRem % W) 0 idx wpRem acc hidxLt hwp (by omega) hacc s1 (r * W + 1)
        hOutStep
      have hFuel : wpRem % W + (r * W + 1) ≤ (r + 1) * W := by
        rw [Nat.add_mul, one_mul]; omega
      exact ⟨s1, DetSubRun.mono hFull hFuel, hAns1⟩
  have hInit := hOuter k 0 wpCode 0 (by omega) le_rfl (by simp) (by simp)
  simpa only [pow3VecStart, pow_zero] using hInit

end LittleEndianRadix

/-! ### 3. Transparent `BoundedSurfaceCfg` Bijection and `auxPDACircuit` -/

section TransparentSurface

/-- Exact cardinality of bounded surface configurations of `M.withEmptyStackHalt`. -/
@[expose] def surfCard (mStack mState k n s : ℕ) : ℕ :=
  3 * ((mStack + 1) * ((mState + 2) * ((n + 2) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k))))

theorem surfCard_eq (mStack mState k n s : ℕ) :
    surfCard mStack mState k n s =
      3 * ((mStack + 1) * ((mState + 2) *
        ((n + 2) * ((2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k)))) := rfl

theorem surfCard_eq_compiledSurfaceCount (mStack mState k n s : ℕ) :
    surfCard mStack mState k n s = compiledSurfaceCount mStack mState k n s := by
  unfold surfCard compiledSurfaceCount boundedSurfaceCard
  ring

theorem surfCard_pos (mStack mState k n s : ℕ) : 0 < surfCard mStack mState k n s := by
  unfold surfCard; positivity

theorem n_add_two_le_surfCard (mStack mState k n s : ℕ) :
    n + 2 ≤ surfCard mStack mState k n s := by
  rw [surfCard_eq_compiledSurfaceCount]
  exact input_length_add_two_le_boundedSurfaceCard mStack (mState + 1) k n s

/-- Bijection indexing `OutputSummary` into `Fin 3`. -/
@[expose] def outSummaryEquivFin : OutputSummary ≃ Fin 3 where
  toFun
    | .empty => ⟨0, by decide⟩
    | .accept => ⟨1, by decide⟩
    | .other => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .empty
    | ⟨1, _⟩ => .accept
    | ⟨2, _⟩ => .other
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem outSummaryEquivFin_empty : outSummaryEquivFin .empty = ⟨0, by decide⟩ := rfl
theorem outSummaryEquivFin_accept : outSummaryEquivFin .accept = ⟨1, by decide⟩ := rfl
theorem outSummaryEquivFin_other : outSummaryEquivFin .other = ⟨2, by decide⟩ := rfl

/-- Bijection indexing `Option α` into `Fin (m + 1)` from `e : α ≃ Fin m`. -/
@[expose] def optEquivFin {α : Type*} {m : ℕ} (e : α ≃ Fin m) :
    Option α ≃ Fin (m + 1) where
  toFun
    | none => ⟨0, Nat.succ_pos m⟩
    | some a => ⟨(e a).val + 1, Nat.succ_lt_succ (e a).isLt⟩
  invFun
    | ⟨0, _⟩ => none
    | ⟨i + 1, hi⟩ => some (e.symm ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
  left_inv x := by cases x <;> simp
  right_inv i := by rcases i with ⟨_ | i, hi⟩ <;> simp

theorem optEquivFin_none {α : Type*} {m : ℕ} (e : α ≃ Fin m) :
    optEquivFin e none = ⟨0, Nat.succ_pos m⟩ := rfl

theorem optEquivFin_some {α : Type*} {m : ℕ} (e : α ≃ Fin m) (a : α) :
    optEquivFin e (some a) = ⟨(e a).val + 1, Nat.succ_lt_succ (e a).isLt⟩ := rfl

/-- Bijection indexing `Option Bool` into `Fin 3`. -/
@[expose] def optBoolEquivFin : Option Bool ≃ Fin 3 where
  toFun
    | none => ⟨0, by decide⟩
    | some false => ⟨1, by decide⟩
    | some true => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some false
    | ⟨2, _⟩ => some true
  left_inv x := by rcases x with _ | _ | _ <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Bijection indexing `Turing.window s` into `Fin (2 * s + 1)`. -/
@[expose] def winEquivFin (s : ℕ) : Turing.window s ≃ Fin (2 * s + 1) where
  toFun z := ⟨(z.val + s).toNat, by have := Turing.mem_window.mp z.2; omega⟩
  invFun i := ⟨(i.val : ℤ) - s, Turing.mem_window.mpr (by omega)⟩
  left_inv z := Subtype.ext (by dsimp; have := Turing.mem_window.mp z.2; omega)
  right_inv i := Fin.ext (by dsimp; omega)

theorem winEquivFin_val (s : ℕ) (z : Turing.window s) :
    (winEquivFin s z).val = (z.val + s).toNat := rfl

/-- Unpacked scalar fields `(out, top, st, ip, wpCode, wtCode)` of a surface code `u`. -/
@[expose] def surfOut (u : ℕ) : ℕ := u % 3
/-- Decode the top-of-stack tag from a packed surface-configuration index. -/
@[expose] def surfTop (mStack u : ℕ) : ℕ := (u / 3) % (mStack + 1)
/-- Decode the control-state index from a packed surface-configuration index. -/
@[expose] def surfSt (mStack mState u : ℕ) : ℕ := ((u / 3) / (mStack + 1)) % (mState + 2)
/-- Decode the input-head position from a packed surface-configuration index. -/
@[expose] def surfIP (mStack mState n u : ℕ) : ℕ :=
  (((u / 3) / (mStack + 1)) / (mState + 2)) % (n + 2)

theorem surfIP_eq (mStack mState n u : ℕ) :
    surfIP mStack mState n u = (((u / 3) / (mStack + 1)) / (mState + 2)) % (n + 2) := rfl

/-- Decode the packed work-head positions from a surface-configuration index. -/
@[expose] def surfWp (mStack mState k n s u : ℕ) : ℕ :=
  ((((u / 3) / (mStack + 1)) / (mState + 2)) / (n + 2)) % (2 * s + 1) ^ k

theorem surfWp_eq (mStack mState k n s u : ℕ) :
    surfWp mStack mState k n s u =
      ((((u / 3) / (mStack + 1)) / (mState + 2)) / (n + 2)) % (2 * s + 1) ^ k := rfl
/-- Decode the packed work-tape contents from a surface-configuration index. -/
@[expose] def surfWt (mStack mState k n s u : ℕ) : ℕ :=
  ((((u / 3) / (mStack + 1)) / (mState + 2)) / (n + 2)) / (2 * s + 1) ^ k

theorem little_pack_lt {a b x y : ℕ} (hx : x < a) (hy : y < b) : x + a * y < a * b := by
  have hy1 : y + 1 ≤ b := hy
  calc x + a * y < a + a * y := Nat.add_lt_add_right hx _
    _ = a * (y + 1) := by ring
    _ ≤ a * b := Nat.mul_le_mul_left a hy1

theorem little_div_mod {a x y : ℕ} (hx : x < a) :
    (x + a * y) % a = x ∧ (x + a * y) / a = y := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by omega)
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx],
    by rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hx, zero_add]⟩

theorem surfWt_lt {mStack mState k n s u : ℕ}
    (hu : u < surfCard mStack mState k n s) :
    surfWt mStack mState k n s u < (3 ^ (2 * s + 1)) ^ k := by
  unfold surfWt
  rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.div_lt_iff_lt_mul (by omega),
    Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul (by omega),
    Nat.div_lt_iff_lt_mul (by decide : 0 < 3)]
  unfold surfCard at hu
  linarith

/-- Computable, fully transparent little-endian mixed-radix bijection indexing `BoundedSurfaceCfg`
of `M.withEmptyStackHalt` into `Fin (surfCard mStack mState k input.length s)`. -/
@[expose] def surfaceEquivFin {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ) :
    BoundedSurfaceCfg k StackSym (Option State) input s ≃
      Fin (surfCard mStack mState k input.length s) where
  toFun b :=
    let n := input.length
    let o := outSummaryEquivFin b.outputSummary
    let top := optEquivFin eStack b.topSym
    let st := optEquivFin (optEquivFin eState) b.state
    let ip := b.inputPos
    let wp := finFunLittleEquivFin k (2 * s + 1) (by omega)
      (fun i => winEquivFin s (b.workTapePos i))
    let wt := finFunLittleEquivFin k (3 ^ (2 * s + 1)) (by positivity)
      (fun i => finFunLittleEquivFin (2 * s + 1) 3 (by decide)
        (fun j => optBoolEquivFin (b.workTapes i ((winEquivFin s).symm j))))
    ⟨o.val + 3 * (top.val + (mStack + 1) * (st.val + (mState + 2) *
      (ip.val + (n + 2) * (wp.val + (2 * s + 1) ^ k * wt.val)))),
      little_pack_lt o.isLt (little_pack_lt top.isLt (little_pack_lt st.isLt
        (little_pack_lt ip.isLt (little_pack_lt wp.isLt wt.isLt))))⟩
  invFun u :=
    let n := input.length
    let wpCode : Fin ((2 * s + 1) ^ k) :=
      ⟨surfWp mStack mState k n s u.val, Nat.mod_lt _ (by positivity)⟩
    let wtCode : Fin ((3 ^ (2 * s + 1)) ^ k) :=
      ⟨surfWt mStack mState k n s u.val, surfWt_lt u.isLt⟩
    { inputPos := ⟨surfIP mStack mState n u.val, Nat.mod_lt _ (by omega)⟩
      state := (optEquivFin (optEquivFin eState)).symm
        ⟨surfSt mStack mState u.val, Nat.mod_lt _ (by omega)⟩
      workTapes := fun i z =>
        optBoolEquivFin.symm
          ((finFunLittleEquivFin (2 * s + 1) 3 (by decide)).symm
            ((finFunLittleEquivFin k (3 ^ (2 * s + 1)) (by positivity)).symm wtCode i)
            (winEquivFin s z))
      workTapePos := fun i =>
        (winEquivFin s).symm ((finFunLittleEquivFin k (2 * s + 1) (by omega)).symm wpCode i)
      topSym := (optEquivFin eStack).symm ⟨surfTop mStack u.val, Nat.mod_lt _ (by omega)⟩
      outputSummary := outSummaryEquivFin.symm ⟨surfOut u.val, Nat.mod_lt _ (by decide)⟩ }
  left_inv b := by
    set o := outSummaryEquivFin b.outputSummary
    set top := optEquivFin eStack b.topSym
    set st := optEquivFin (optEquivFin eState) b.state
    set ip := b.inputPos
    set wp := finFunLittleEquivFin k (2 * s + 1) (by omega)
      (fun i => winEquivFin s (b.workTapePos i))
    set wt := finFunLittleEquivFin k (3 ^ (2 * s + 1)) (by positivity)
      (fun i => finFunLittleEquivFin (2 * s + 1) 3 (by decide)
        (fun j => optBoolEquivFin (b.workTapes i ((winEquivFin s).symm j))))
    set code := o.val + 3 * (top.val + (mStack + 1) * (st.val + (mState + 2) *
      (ip.val + (input.length + 2) * (wp.val + (2 * s + 1) ^ k * wt.val))))
    have d0 := little_div_mod o.isLt (y := top.val + (mStack + 1) * (st.val + (mState + 2) *
      (ip.val + (input.length + 2) * (wp.val + (2 * s + 1) ^ k * wt.val))))
    have d1 := little_div_mod top.isLt (y := st.val + (mState + 2) *
      (ip.val + (input.length + 2) * (wp.val + (2 * s + 1) ^ k * wt.val)))
    have d2 := little_div_mod st.isLt (y := ip.val + (input.length + 2) *
      (wp.val + (2 * s + 1) ^ k * wt.val))
    have d3 := little_div_mod ip.isLt (y := wp.val + (2 * s + 1) ^ k * wt.val)
    have d4 := little_div_mod wp.isLt (y := wt.val)
    have hOut : surfOut code = o.val := d0.1
    have hTop : surfTop mStack code = top.val := by unfold surfTop; rw [d0.2, d1.1]
    have hSt : surfSt mStack mState code = st.val := by unfold surfSt; rw [d0.2, d1.2, d2.1]
    have hIP : surfIP mStack mState input.length code = ip.val := by
      unfold surfIP; rw [d0.2, d1.2, d2.2, d3.1]
    have hWp : surfWp mStack mState k input.length s code = wp.val := by
      unfold surfWp; rw [d0.2, d1.2, d2.2, d3.2, d4.1]
    have hWt : surfWt mStack mState k input.length s code = wt.val := by
      unfold surfWt; rw [d0.2, d1.2, d2.2, d3.2, d4.2]
    refine BoundedSurfaceCfg.ext (Fin.ext hIP) ?_ ?_ ?_ ?_ ?_
    · exact (congrArg (optEquivFin (optEquivFin eState)).symm (Fin.ext hSt)).trans
        ((optEquivFin (optEquivFin eState)).symm_apply_apply b.state)
    · funext i z
      have hwtF : (⟨surfWt mStack mState k input.length s code,
          surfWt_lt (little_pack_lt o.isLt (little_pack_lt top.isLt (little_pack_lt st.isLt
            (little_pack_lt ip.isLt (little_pack_lt wp.isLt wt.isLt)))))⟩ :
          Fin ((3 ^ (2 * s + 1)) ^ k)) = wt := Fin.ext hWt
      change optBoolEquivFin.symm ((finFunLittleEquivFin (2 * s + 1) 3 (by decide)).symm
        ((finFunLittleEquivFin k (3 ^ (2 * s + 1)) (by positivity)).symm
          ⟨surfWt mStack mState k input.length s code, _⟩ i) (winEquivFin s z)) = b.workTapes i z
      rw [hwtF]
      simp only [wt, Equiv.symm_apply_apply]
    · funext i
      have hwpF : (⟨surfWp mStack mState k input.length s code,
          Nat.mod_lt _ (by positivity)⟩ : Fin ((2 * s + 1) ^ k)) = wp := Fin.ext hWp
      change (winEquivFin s).symm ((finFunLittleEquivFin k (2 * s + 1) (by omega)).symm
        ⟨surfWp mStack mState k input.length s code, _⟩ i) = b.workTapePos i
      rw [hwpF]
      simp only [wp, Equiv.symm_apply_apply]
    · exact (congrArg (optEquivFin eStack).symm (Fin.ext hTop)).trans
        ((optEquivFin eStack).symm_apply_apply b.topSym)
    · exact (congrArg outSummaryEquivFin.symm (Fin.ext hOut)).trans
        (outSummaryEquivFin.symm_apply_apply b.outputSummary)
  right_inv u := by
    ext
    simp only [Equiv.apply_symm_apply, surfOut, surfTop, surfSt, surfIP, surfWp, surfWt]
    have h4 := Nat.mod_add_div
      ((((u.val / 3) / (mStack + 1)) / (mState + 2)) / (input.length + 2)) ((2 * s + 1) ^ k)
    have h3 := Nat.mod_add_div (((u.val / 3) / (mStack + 1)) / (mState + 2)) (input.length + 2)
    have h2 := Nat.mod_add_div ((u.val / 3) / (mStack + 1)) (mState + 2)
    have h1 := Nat.mod_add_div (u.val / 3) (mStack + 1)
    have h0 := Nat.mod_add_div u.val 3
    rw [h4, h3, h2, h1, h0]

/-- Initial surface code matching `surfaceEquivFin` on `initBoundedSurface M.withEmptyStackHalt`. -/
@[expose] def initSurfaceCode (mStack mState k n s q0Code : ℕ) : ℕ :=
  let wp0 := constTupleCode k (2 * s + 1) s
  3 * ((mStack + 1) * ((q0Code + 2) + (mState + 2) * (1 + (n + 2) * wp0)))

theorem initSurfaceCode_eq (mStack mState k n s q0Code : ℕ) :
    initSurfaceCode mStack mState k n s q0Code =
      let wp0 := constTupleCode k (2 * s + 1) s
      3 * ((mStack + 1) * ((q0Code + 2) + (mState + 2) * (1 + (n + 2) * wp0))) := rfl

theorem surfaceEquivFin_init {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s : ℕ) :
    (surfaceEquivFin eStack eState input s
      (initBoundedSurface M.withEmptyStackHalt input s)).val =
      initSurfaceCode mStack mState k input.length s (eState M.q₀).val := by
  have hwp : (finFunLittleEquivFin k (2 * s + 1) (by omega)
      (fun _ : Fin k => winEquivFin s ⟨0, Turing.mem_window.mpr (Nat.zero_le s)⟩)).val =
      constTupleCode k (2 * s + 1) s := by
    have hwin : winEquivFin s ⟨0, Turing.mem_window.mpr (Nat.zero_le s)⟩ = ⟨s, by omega⟩ := by
      ext; simp [winEquivFin]
    simp only [hwin, finFunLittleEquivFin_apply_const]
  have hwt : (finFunLittleEquivFin k (3 ^ (2 * s + 1)) (by positivity)
      (fun _ : Fin k => finFunLittleEquivFin (2 * s + 1) 3 (by decide)
        (fun _ => optBoolEquivFin none))).val = 0 := by
    have h1 : finFunLittleEquivFin (2 * s + 1) 3 (by decide) (fun _ => optBoolEquivFin none) =
        ⟨0, by positivity⟩ := Fin.ext (by
      rw [finFunLittleEquivFin_apply_const]; exact constTupleCode_zero _ _)
    simp only [h1, finFunLittleEquivFin_apply_const, constTupleCode_zero]
  simp only [surfaceEquivFin, initBoundedSurface, withEmptyStackHalt, outSummaryEquivFin,
    optEquivFin, Equiv.coe_fn_mk, hwp, hwt, initSurfaceCode, mul_zero, add_zero, zero_add]

theorem surfaceEquivFin_symm_fields {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ) (u : Fin (surfCard mStack mState k input.length s)) :
    let b := (surfaceEquivFin eStack eState input s).symm u
    (outSummaryEquivFin b.outputSummary).val = surfOut u.val ∧
    (optEquivFin eStack b.topSym).val = surfTop mStack u.val ∧
    (optEquivFin (optEquivFin eState) b.state).val = surfSt mStack mState u.val ∧
    b.inputPos.val = surfIP mStack mState input.length u.val ∧
    (∀ i : Fin k, (winEquivFin s (b.workTapePos i)).val =
      (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) % (2 * s + 1)) ∧
    (∀ i : Fin k, ∀ j : Fin (2 * s + 1),
      (optBoolEquivFin (b.workTapes i ((winEquivFin s).symm j))).val =
        (((surfWt mStack mState k input.length s u.val / (3 ^ (2 * s + 1)) ^ i.val) %
          3 ^ (2 * s + 1)) / 3 ^ j.val) % 3) := by
  intro b
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · simp [b, surfaceEquivFin]
  · simp [b, surfaceEquivFin]
  · simp [b, surfaceEquivFin]
  · intro i
    simp only [b, surfaceEquivFin, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    exact finFunLittleEquivFin_symm_val (by omega) _ i
  · intro i j
    simp only [b, surfaceEquivFin, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    rw [finFunLittleEquivFin_symm_val (by decide), finFunLittleEquivFin_symm_val (by positivity)]

/-- Transparent normal-form balanced-depth `SAC^1` circuit compiled from `M` using
`surfaceEquivFin` and `balancedCircuitFin`. -/
@[expose] def auxPDACircuit {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ) :
    LayeredSemiUnboundedCircuit
      (Fin (balancedGateCount (surfCard mStack mState k input.length s) (compiledRounds t))) :=
  let e := surfaceEquivFin (k := k) eStack eState input s
  let M' := M.withEmptyStackHalt
  balancedCircuitFin
    (e (initBoundedSurface M' input s))
    (fun v => (e.symm v).IsAcceptingEmpty)
    (fun u v => M'.BoundedStayStep (e.symm u) (e.symm v))
    (fun u u' v' v => M'.BoundedPushPopStep (e.symm u) (e.symm u') (e.symm v') (e.symm v))
    (compiledRounds t)

/-- Output gate of `auxPDACircuit`. -/
@[expose] def auxPDAOutputGate (mStack mState k n s t : ℕ) :
    Fin (balancedGateCount (surfCard mStack mState k n s) (compiledRounds t)) :=
  balancedOutputGate (surfCard mStack mState k n s) (compiledRounds t)

theorem auxPDACircuit_inNormalForm {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ) :
    (auxPDACircuit M eStack eState input s t).InNormalForm :=
  balancedCircuitFin_inNormalForm _ _ _ _ _

theorem auxPDACircuit_andLevel_le {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ)
    (g : Fin (balancedGateCount (surfCard mStack mState k input.length s) (compiledRounds t))) :
    (auxPDACircuit M eStack eState input s t).andLevel g ≤ compiledRounds t + 2 :=
  balancedCircuitFin_andLevel_le _ _ _ _ _ g

theorem auxPDACircuit_layer_le {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ)
    (g : Fin (balancedGateCount (surfCard mStack mState k input.length s) (compiledRounds t))) :
    (auxPDACircuit M eStack eState input s t).layer g ≤ 2 * compiledRounds t + 4 := by
  unfold auxPDACircuit balancedCircuitFin LayeredSemiUnboundedCircuit.reindex
  dsimp only [balancedCircuit]
  cases (balancedGateEquivFin (surfCard mStack mState k input.length s)
      (compiledRounds t)).symm g with
  | leafTrue => simp [BalancedGate.layer]
  | andTrue => simp [BalancedGate.layer]
  | orP r _ _ => simp only [BalancedGate.layer]; have := r.isLt; omega
  | orQ r _ _ _ _ => simp only [BalancedGate.layer]; have := r.isLt; omega
  | andPPlug r _ _ _ _ => simp only [BalancedGate.layer]; have := r.isLt; omega
  | andQComp r _ _ _ _ _ _ => simp only [BalancedGate.layer]; have := r.isLt; omega
  | andQLeft r _ _ _ _ _ => simp only [BalancedGate.layer]; have := r.isLt; omega
  | andQRight r _ _ _ _ _ => simp only [BalancedGate.layer]; have := r.isLt; omega
  | andAccept _ => simp only [BalancedGate.layer]; omega
  | output => simp [BalancedGate.layer]

private def mapRealTree {V V' : Type*} {st : V → V → Prop} {pp : V → V → V → V → Prop}
    {st' : V' → V' → Prop} {pp' : V' → V' → V' → V' → Prop}
    (f : V → V') (hst : ∀ {u v}, st u v → st' (f u) (f v))
    (hpp : ∀ {u u' v' v}, pp u u' v' v → pp' (f u) (f u') (f v') (f v)) :
    {u v : V} → RealTree st pp u v → RealTree st' pp' (f u) (f v)
  | _, _, .refl u => .refl (f u)
  | _, _, .stay h => .stay (hst h)
  | _, _, .pushPop h sub => .pushPop (hpp h) (mapRealTree f hst hpp sub)
  | _, _, .trans l r => .trans (mapRealTree f hst hpp l) (mapRealTree f hst hpp r)

private lemma mapRealTree_size {V V' : Type*} {st : V → V → Prop} {pp : V → V → V → V → Prop}
    {st' : V' → V' → Prop} {pp' : V' → V' → V' → V' → Prop}
    (f : V → V') (hst : ∀ {u v}, st u v → st' (f u) (f v))
    (hpp : ∀ {u u' v' v}, pp u u' v' v → pp' (f u) (f u') (f v') (f v))
    {u v : V} (T : RealTree st pp u v) : (mapRealTree f hst hpp T).size = T.size := by
  induction T <;> simp_all [mapRealTree, RealTree.size]

theorem auxPDACircuit_eval_iff {k mStack mState : ℕ} {StackSym State : Type*}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) {s t : ℕ}
    (hs : M.RunsInSpace input s) (ht : M.RunsInTime input t) :
    (auxPDACircuit M eStack eState input s t).Eval
      (auxPDAOutputGate mStack mState k input.length s t) ↔ M.Accepts input := by
  let e := surfaceEquivFin (k := k) eStack eState input s
  constructor
  · intro h
    obtain ⟨v, hvAcc, ⟨T⟩⟩ := balancedCircuitFin_eval_output_sound h
    have Tsurf := mapRealTree e.symm id id T
    rw [Equiv.symm_apply_apply] at Tsurf
    obtain ⟨d, hd⟩ := realTree_toRealizable Tsurf
    rw [toSurface_initBoundedSurface] at hd
    exact withEmptyStackHalt_accepts_iff.mp <|
      (accepts_iff_exists_realizable_of_emptyStackHalt withEmptyStackHalt_halted_stack_nil).mpr
        ⟨(e.symm v).toSurface, d, hvAcc.1, hvAcc.2, hd⟩
  · intro hacc
    obtain ⟨v, hvAcc, T, hsz⟩ := (accepts_iff_exists_boundedRealTree hs ht).mp hacc
    exact balancedCircuitFin_eval_output_complete (sz := 4 * t + 3) le_rfl
      (by simpa only [e, Equiv.symm_apply_apply] using hvAcc)
      (mapRealTree e
        (fun h => by simpa only [e, Equiv.symm_apply_apply] using h)
        (fun h => by simpa only [e, Equiv.symm_apply_apply] using h) T)
      (by rwa [mapRealTree_size])

end TransparentSurface


end Papers.arxiv_2512_09374
