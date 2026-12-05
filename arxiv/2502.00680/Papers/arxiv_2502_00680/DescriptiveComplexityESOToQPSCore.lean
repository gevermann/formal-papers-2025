module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_00680.BSSTheorem1
public import Papers.arxiv_2502_00680.DescriptiveComplexityDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Compilation of `FO^0` Number Terms to `QPS⁰`

This module provides the quadratic gadgets, flat witness structure `IsDiscreteExt`, and
variable-slice compilation of `FO^0` number terms into `QuadPoly` equations (together with
soundness, completeness, and polynomial-time computability), supporting the forward direction of
Theorem 3 (`satz:dkt-fuer-exr`) of Meer and Wurm (`arXiv:2502.00680`).

## Main definitions

* `Papers.arxiv_2502_00680.IsDiscreteExt`: extensions of `discreteSig` by real functions.
* `Papers.arxiv_2502_00680.compileNumTerm`: closed-form variable-slice number-term compiler.

## Main results

* `Papers.arxiv_2502_00680.compileNumTerm_sound` and `compileNumTerm_complete`: soundness and
  completeness of `compileNumTerm`.
* `Papers.arxiv_2502_00680.pt_compileNumTerm`: polynomial-time computability.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Pointwise equality congruence for polynomial-time computability. -/
theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-- Polynomial-time decidable-proposition branching. -/
theorem pt_propIte {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hp : ComputableInPolyTime (fun x => decide (P x)) encIn encBool)
    (hf : ComputableInPolyTime f encIn encOut) (hg : ComputableInPolyTime g encIn encOut) :
    ComputableInPolyTime (fun x => if P x then f x else g x) encIn encOut :=
  pt_of_eq (ComputableInPolyTime.ite' hp hf hg) fun x => by by_cases h : P x <;> simp [h]

/-- Polynomial-time unary strict inequality. -/
theorem pt_unary_lt {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x < b x)) enc encBool := by
  have h : ComputableInPolyTime
      (fun x => if (b x - a x == 0) then false else true) enc encBool :=
    ComputableInPolyTime.ite' (unary_beq (unary_sub' hb ha) (.const 0))
      (.const false) (.const true)
  refine pt_of_eq h fun x => ?_
  by_cases hlt : a x < b x
  · have hne : b x - a x ≠ 0 := by omega
    simp [hlt, hne]
  · have h0 : b x - a x = 0 := by omega
    simp [hlt, h0]

/-- Polynomial-time unary equality. -/
theorem pt_unary_eq {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => decide (a x = b x)) enc encBool :=
  pt_of_eq (unary_beq ha hb) fun x => by by_cases h : a x = b x <;> simp [h]

/-- Polynomial-time construction of a `QuadPoly`. -/
theorem pt_mkQuadPoly {α : Type} {enc : α ↪ List Bool}
    {c : α → ℚ} {lin : α → List (ℕ × ℚ)} {quad : α → List ((ℕ × ℕ) × ℚ)}
    (hc : ComputableInPolyTime c enc encRat)
    (hlin : ComputableInPolyTime lin enc (encList (encPair encUnary encRat)))
    (hquad : ComputableInPolyTime quad enc (encList (encPair (encPair encUnary encUnary) encRat))) :
    ComputableInPolyTime (fun x => QuadPoly.mk (c x) (lin x) (quad x)) enc encQuadPoly :=
  (hc.prod (hlin.prod hquad)).of_enc_eq fun x => encQuadPoly_apply ⟨c x, lin x, quad x⟩

/-- Polynomial-time construction of a `QPSInstance`. -/
theorem pt_mkQPS {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} {ps : α → List QuadPoly}
    (hm : ComputableInPolyTime m enc encUnary)
    (hps : ComputableInPolyTime ps enc (encList encQuadPoly)) :
    ComputableInPolyTime (fun x => QPSInstance.mk (m x) (ps x)) enc encQPS :=
  (hm.prod hps).of_enc_eq fun x => encQPS_apply ⟨m x, ps x⟩

/-- Polynomial-time list append. -/
theorem pt_listAppend {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {l₁ l₂ : α → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encB))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encB)) :
    ComputableInPolyTime (fun x => l₁ x ++ l₂ x) encIn (encList encB) :=
  (listAppend encB).comp (h₁.prod h₂)

/-- Polynomial-time list cons. -/
theorem pt_listCons {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} {l : α → List β}
    (ha : ComputableInPolyTime a encIn encB)
    (hl : ComputableInPolyTime l encIn (encList encB)) :
    ComputableInPolyTime (fun x => a x :: l x) encIn (encList encB) :=
  (cons encB).comp (ha.prod hl)

/-- Polynomial-time singleton list construction. -/
theorem pt_listSingleton {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} (ha : ComputableInPolyTime a encIn encB) :
    ComputableInPolyTime (fun x => [a x]) encIn (encList encB) :=
  pt_listCons ha (.const [])

/-- Polynomial-time construction of `qpAssign`. -/
theorem pt_qpAssign {α : Type} {enc : α ↪ List Bool}
    {v : α → ℕ} {c : α → ℚ} {lin : α → List (ℕ × ℚ)} {quad : α → List ((ℕ × ℕ) × ℚ)}
    (hv : ComputableInPolyTime v enc encUnary) (hc : ComputableInPolyTime c enc encRat)
    (hlin : ComputableInPolyTime lin enc (encList (encPair encUnary encRat)))
    (hquad : ComputableInPolyTime quad enc (encList (encPair (encPair encUnary encUnary) encRat))) :
    ComputableInPolyTime (fun x => qpAssign (v x) (c x) (lin x) (quad x)) enc encQuadPoly :=
  pt_mkQuadPoly hc (pt_listCons (hv.prod (.const (-1 : ℚ))) hlin) hquad

/-- Polynomial-time construction of `qpConst`. -/
theorem pt_qpConst {α : Type} {enc : α ↪ List Bool} {v : α → ℕ} {c : α → ℚ}
    (hv : ComputableInPolyTime v enc encUnary) (hc : ComputableInPolyTime c enc encRat) :
    ComputableInPolyTime (fun x => qpConst (v x) (c x)) enc encQuadPoly :=
  pt_mkQuadPoly (rat_neg.comp hc) (pt_listSingleton (hv.prod (.const (1 : ℚ)))) (.const [])

/-- Polynomial-time construction of `qpBool`. -/
theorem pt_qpBool {α : Type} {enc : α ↪ List Bool} {v : α → ℕ}
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => qpBool (v x)) enc encQuadPoly :=
  pt_mkQuadPoly (.const 0) (pt_listSingleton (hv.prod (.const (-1 : ℚ))))
    (pt_listSingleton ((hv.prod hv).prod (.const (1 : ℚ))))

/-- Polynomial-time construction of `qpMulEq`. -/
theorem pt_qpMulEq {α : Type} {enc : α ↪ List Bool} {a b c : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => qpMulEq (a x) (b x) (c x)) enc encQuadPoly :=
  pt_mkQuadPoly (.const 0) (pt_listSingleton (hc.prod (.const (-1 : ℚ))))
    (pt_listSingleton ((ha.prod hb).prod (.const (1 : ℚ))))

/-! ### Quadratic gadget soundness and completeness -/

/-- Soundness of the quadratic sign gadget. -/
theorem sg_gadget_sound {v u inv b : ℝ}
    (hb : b * b - b = 0) (hsq : (2 * b - 1) * v - u * u = 0) (hinv : u * inv + b - 1 = 0) :
    b = realSg v := by
  have hb01 : b = 0 ∨ b = 1 := by
    have : b * (b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hb01 with rfl | rfl
  · have hu1 : u * inv = 1 := by linarith
    have hu_ne : u ≠ 0 := fun h => by rw [h, zero_mul] at hu1; norm_num at hu1
    have hu_pos : 0 < u * u := mul_self_pos.mpr hu_ne
    have hv_neg : v < 0 := by linarith
    exact (realSg_of_neg hv_neg).symm
  · have hv_nn : 0 ≤ v := by nlinarith [mul_self_nonneg u]
    exact (realSg_of_nonneg hv_nn).symm

/-- Completeness of the quadratic sign gadget. -/
theorem sg_gadget_complete (v : ℝ) :
    ∃ u inv : ℝ,
      let b := realSg v
      b * b - b = 0 ∧ (2 * b - 1) * v - u * u = 0 ∧ u * inv + b - 1 = 0 := by
  by_cases hv : 0 ≤ v
  · refine ⟨Real.sqrt v, 0, ?_, ?_, ?_⟩
    · simp [realSg_of_nonneg hv]
    · simp only [realSg_of_nonneg hv, Real.mul_self_sqrt hv]; ring
    · simp [realSg_of_nonneg hv]
  · have hv' : 0 < -v := by linarith
    have hsq : Real.sqrt (-v) * Real.sqrt (-v) = -v := Real.mul_self_sqrt (le_of_lt hv')
    have hne : Real.sqrt (-v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv')
    refine ⟨Real.sqrt (-v), (Real.sqrt (-v))⁻¹, ?_, ?_, ?_⟩
    · simp [realSg_of_not_nonneg hv]
    · simp only [realSg_of_not_nonneg hv, hsq]; ring
    · simp only [realSg_of_not_nonneg hv, mul_inv_cancel₀ hne]; ring

/-- Soundness of the quadratic zero-test gadget. -/
theorem eq_gadget_sound {d inv b : ℝ}
    (hb : b * b - b = 0) (hmul : b * d = 0) (hinv : d * inv + b - 1 = 0) :
    b = if d = 0 then 1 else 0 := by
  have hb01 : b = 0 ∨ b = 1 := by
    have : b * (b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  by_cases hd : d = 0
  · subst hd
    rcases hb01 with rfl | rfl
    · norm_num at hinv
    · simp
  · rcases hb01 with rfl | rfl
    · simp [hd]
    · rw [one_mul] at hmul; exact absurd hmul hd

/-- Completeness of the quadratic zero-test gadget. -/
theorem eq_gadget_complete (d : ℝ) :
    ∃ inv : ℝ,
      let b : ℝ := if d = 0 then 1 else 0
      b * b - b = 0 ∧ b * d = 0 ∧ d * inv + b - 1 = 0 := by
  by_cases hd : d = 0
  · exact ⟨0, by simp [hd]⟩
  · exact ⟨d⁻¹, by simp [hd]⟩

/-- Congruence of `QuadPoly.eval` under agreement below a variable bound. -/
theorem eval_quadPoly_congr_lt {m : ℕ} {x y : Fin m → ℝ} {p : QuadPoly} {bound : ℕ}
    (hlin : ∀ t ∈ p.lin, t.1 < bound)
    (hquad : ∀ t ∈ p.quad, t.1.1 < bound ∧ t.1.2 < bound)
    (hxy : ∀ j < bound, padVal x j = padVal y j) :
    p.eval x = p.eval y := by
  rw [eval_eq_padVal, eval_eq_padVal]
  congr 1
  · congr 1
    exact congrArg List.sum (List.map_congr_left fun t ht => by rw [hxy t.1 (hlin t ht)])
  · exact congrArg List.sum (List.map_congr_left fun t ht => by
      rw [hxy t.1.1 (hquad t ht).1, hxy t.1.2 (hquad t ht).2])

/-! ### Extensions of `discreteSig` and flat witness vectors -/

/-- Inductive witness that a signature extends `discreteSig` solely by new real function symbols. -/
inductive IsDiscreteExt : RSignature → Type
  | base : IsDiscreteExt discreteSig
  | add {σ : RSignature} (k : ℕ) : IsDiscreteExt σ → IsDiscreteExt (σ.addRealFun k)

/-- Total flat witness count for all newly adjoined real functions on universe size `n`. -/
@[expose] def IsDiscreteExt.totalWit : {σ : RSignature} → IsDiscreteExt σ → ℕ → ℕ
  | _, .base, _ => 0
  | _, .add k h, n => h.totalWit n + n ^ k

@[simp] theorem IsDiscreteExt.totalWit_base (n : ℕ) : IsDiscreteExt.base.totalWit n = 0 := rfl

@[simp] theorem IsDiscreteExt.totalWit_add {σ : RSignature} (k : ℕ) (h : IsDiscreteExt σ)
    (n : ℕ) : (IsDiscreteExt.add k h).totalWit n = h.totalWit n + n ^ k := rfl

/-- Polynomial-time computability of `IsDiscreteExt.totalWit`. -/
theorem pt_totalWit {σ : RSignature} (hExt : IsDiscreteExt σ) :
    ComputableInPolyTime (fun n : ℕ => hExt.totalWit n) encUnary encUnary := by
  induction hExt with
  | base => exact .const 0
  | add k h ih => exact unary_add' ih (unary_pow k)

/-- Starting witness offset of real function symbol `g` (`none` for the built-in `real` symbol). -/
@[expose] def IsDiscreteExt.funOffset :
    {σ : RSignature} → IsDiscreteExt σ → Fin σ.numRealFuns → ℕ → Option ℕ
  | _, .base, _, _ => none
  | _, .add (σ := σ₀) _ h, g, n =>
    if hg : g.val < σ₀.numRealFuns then h.funOffset ⟨g.val, hg⟩ n else some (h.totalWit n)

/-- Offset plus block size of an adjoined real function stays within `totalWit`. -/
theorem IsDiscreteExt.funOffset_le {σ : RSignature} (hExt : IsDiscreteExt σ)
    (g : Fin σ.numRealFuns) (n off : ℕ) (h : hExt.funOffset g n = some off) :
    off + n ^ (σ.realFunArity g) ≤ hExt.totalWit n := by
  induction hExt with
  | base => cases h
  | @add σ₀ k hExt₀ ih =>
    by_cases hg : g.val < σ₀.numRealFuns
    · have hprev : hExt₀.funOffset ⟨g.val, hg⟩ n = some off := by
        simpa [funOffset, hg] using h
      have hle := ih ⟨g.val, hg⟩ hprev
      have hcast : g = (⟨g.val, hg⟩ : Fin σ₀.numRealFuns).castSucc := by ext; rfl
      have har : (σ₀.addRealFun k).realFunArity g = σ₀.realFunArity ⟨g.val, hg⟩ := by
        conv_lhs => rw [hcast]
        exact Fin.snoc_castSucc (α := fun _ => ℕ) k σ₀.realFunArity ⟨g.val, hg⟩
      rw [har]; simp only [totalWit]; omega
    · have hlast : hExt₀.totalWit n = off := by simpa [funOffset, hg] using h
      have hval : g.val = σ₀.numRealFuns := by
        have := g.isLt; simp only [RSignature.addRealFun_numRealFuns] at this; omega
      have hcast : g = Fin.last σ₀.numRealFuns := by ext; exact hval
      have har : (σ₀.addRealFun k).realFunArity g = k := by
        conv_lhs => rw [hcast]
        simp
      rw [← hlast, har]; simp [totalWit]

/-- Each real function symbol either always has offset `none` or a poly-time offset function. -/
theorem IsDiscreteExt.funOffset_eq_none_or_some {σ : RSignature} (hExt : IsDiscreteExt σ)
    (g : Fin σ.numRealFuns) :
    (∀ n, hExt.funOffset g n = none) ∨
      ∃ fn : ℕ → ℕ, ComputableInPolyTime fn encUnary encUnary ∧
        ∀ n, hExt.funOffset g n = some (fn n) := by
  induction hExt with
  | base => exact Or.inl fun _ => rfl
  | @add σ₀ k h ih =>
    by_cases hg : g.val < σ₀.numRealFuns
    · rcases ih ⟨g.val, hg⟩ with hnone | ⟨fn, hpt, hfn⟩
      · exact Or.inl fun n => by simp [funOffset, hg, hnone]
      · exact Or.inr ⟨fn, hpt, fun n => by simp [funOffset, hg, hfn]⟩
    · exact Or.inr ⟨h.totalWit, pt_totalWit h, fun n => by simp [funOffset, hg]⟩

/-- Any `IsDiscreteExt` signature has `0` index function symbols. -/
theorem IsDiscreteExt.numIdxFuns_eq {σ : RSignature} (hExt : IsDiscreteExt σ) :
    σ.numIdxFuns = 0 := by
  induction hExt with
  | base => rfl
  | add _ _ ih => exact ih

private theorem IsDiscreteExt.numRels_eq {σ : RSignature} (hExt : IsDiscreteExt σ) :
    σ.numRels = 2 := by
  induction hExt with
  | base => rfl
  | add _ _ ih => exact ih

/-- Relation arities in any `IsDiscreteExt` signature match `discreteSig`. -/
theorem IsDiscreteExt.relArity_eq {σ : RSignature} (hExt : IsDiscreteExt σ)
    (r : Fin σ.numRels) :
    σ.relArity r = if r.val = 0 then 1 else 2 := by
  induction hExt with
  | base => fin_cases r <;> rfl
  | add _ _ ih => exact ih r

/-- Any real function symbol with `funOffset = none` has strictly positive arity. -/
theorem IsDiscreteExt.realFunArity_pos_of_none {σ : RSignature} (hExt : IsDiscreteExt σ)
    (g : Fin σ.numRealFuns) (n : ℕ) (hnone : hExt.funOffset g n = none) :
    0 < σ.realFunArity g := by
  induction hExt with
  | base => fin_cases g; decide
  | @add σ₀ k hExt₀ ih =>
    by_cases hg : g.val < σ₀.numRealFuns
    · have hprev : hExt₀.funOffset ⟨g.val, hg⟩ n = none := by simpa [funOffset, hg] using hnone
      have hcast : g = (⟨g.val, hg⟩ : Fin σ₀.numRealFuns).castSucc := by ext; rfl
      have har : (σ₀.addRealFun k).realFunArity g = σ₀.realFunArity ⟨g.val, hg⟩ := by
        conv_lhs => rw [hcast]
        exact Fin.snoc_castSucc (α := fun _ => ℕ) k σ₀.realFunArity ⟨g.val, hg⟩
      rw [har]; exact ih ⟨g.val, hg⟩ hprev
    · simp [funOffset, hg] at hnone

/-- Extract the underlying variable index of an index term over a function-free extension. -/
@[expose] def IsDiscreteExt.idxTermVar {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ} :
    FO0IdxTerm σ d → Fin d
  | .var v => v
  | .app f _ => Fin.elim0 (Fin.cast hExt.numIdxFuns_eq f)

/-- Evaluation of an index term agrees with looking up `idxTermVar`. -/
theorem IsDiscreteExt.eval_idxTermVar {σ : RSignature} (hExt : IsDiscreteExt σ)
    {d : ℕ} (D : RStructure σ) (ρ : Fin d → Fin D.size) (t : FO0IdxTerm σ d) :
    t.eval D ρ = ρ (hExt.idxTermVar t) := by
  cases t with
  | var v => rfl
  | app f _ => exact Fin.elim0 (Fin.cast hExt.numIdxFuns_eq f)

/-- Base-`n` positional value of a natural-number tuple `Fin k → ℕ`. -/
@[expose] def tupleValNat (n : ℕ) : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, a => tupleValNat n (Fin.tail a) + a 0 * n ^ k

private theorem tupleValNat_eq_tupleVal {n k : ℕ} (a : Fin k → Fin n) :
    tupleValNat n (fun i => (a i).val) = tupleVal a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tupleValNat, tupleVal_succ]
    have htail : Fin.tail (fun i => (a i).val) = fun i => (Fin.tail a i).val := rfl
    rw [htail, ih (Fin.tail a)]

private theorem tupleValNat_lt {n k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, a i < n) :
    tupleValNat n a < n ^ k := by
  change tupleValNat n (fun i => (⟨a i, ha i⟩ : Fin n).val) < n ^ k
  rw [tupleValNat_eq_tupleVal]
  exact tupleVal_lt _

private theorem pt_tupleValNat {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {n : α → ℕ} {a : Fin k → α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (ha : ∀ i, ComputableInPolyTime (a i) enc encUnary) :
    ComputableInPolyTime (fun x => tupleValNat (n x) fun i => a i x) enc encUnary := by
  induction k with
  | zero => exact .const 0
  | succ k ih =>
    have htail := ih (a := fun i => a i.succ) (fun i => ha i.succ)
    exact unary_add' htail (unary_mul' (ha 0) ((unary_pow k).comp hn))

/-- Build an `RStructure σ` from a bitstring `w` and a flat real witness vector `x`. -/
@[expose] def IsDiscreteExt.structOfVec :
    {σ : RSignature} → (hExt : IsDiscreteExt σ) → (w : List Bool) → (ℕ → ℝ) → RStructure σ
  | _, .base, w, _ => DiscreteRStructure w
  | _, .add k h, w, x =>
    (h.structOfVec w x).extendRealFun k fun args => x (h.totalWit w.length + tupleVal args)

@[simp] theorem IsDiscreteExt.structOfVec_base (w : List Bool) (x : ℕ → ℝ) :
    IsDiscreteExt.base.structOfVec w x = DiscreteRStructure w := rfl

@[simp] theorem IsDiscreteExt.structOfVec_add {σ : RSignature} (k : ℕ) (h : IsDiscreteExt σ)
    (w : List Bool) (x : ℕ → ℝ) :
    (IsDiscreteExt.add k h).structOfVec w x =
      (h.structOfVec w x).extendRealFun k fun args =>
        x (h.totalWit w.length + tupleVal args) := rfl

/-- Universe size of `IsDiscreteExt.structOfVec`. -/
theorem IsDiscreteExt.structOfVec_size {σ : RSignature} (hExt : IsDiscreteExt σ)
    (w : List Bool) (x : ℕ → ℝ) :
    (hExt.structOfVec w x).size = w.length := by
  induction hExt with
  | base => rfl
  | add _ _ ih => exact ih

/-- Relation interpretation of `IsDiscreteExt.structOfVec`. -/
theorem IsDiscreteExt.structOfVec_rel {σ : RSignature} (hExt : IsDiscreteExt σ)
    (w : List Bool) (x : ℕ → ℝ) (r : Fin σ.numRels)
    (args : Fin (σ.relArity r) → Fin (hExt.structOfVec w x).size) :
    (hExt.structOfVec w x).relInterp r args ↔
      if hr0 : r.val = 0 then
        w.getD (args ⟨0, by simp [hExt.relArity_eq, hr0]⟩).val false = true
      else
        (args ⟨0, by simp [hExt.relArity_eq, hr0]⟩).val <
        (args ⟨1, by simp [hExt.relArity_eq, hr0]⟩).val := by
  induction hExt with
  | base =>
    rcases r with ⟨_ | _ | m, hr⟩
    · dsimp only [structOfVec] at args ⊢
      let args' : Fin (discreteSig.relArity ⟨0, by decide⟩) → Fin w.length := args
      refine (DiscreteRStructure_relInterp_zero w args').trans ?_
      have hlt : (args' ⟨0, by decide⟩).val < w.length := (args' ⟨0, by decide⟩).isLt
      change w[(args' ⟨0, by decide⟩).val]'hlt = true ↔
        w.getD (args' ⟨0, by decide⟩).val false = true
      simp [List.getD_eq_getElem?_getD]
    · dsimp only [structOfVec] at args ⊢
      rw [DiscreteRStructure_relInterp_one w args]
      simp
    · simp only [discreteSig_numRels] at hr; omega
  | add _ _ ih => exact ih r args

private theorem IsDiscreteExt.structOfVec_realFun {σ : RSignature} (hExt : IsDiscreteExt σ)
    (w : List Bool) (x : ℕ → ℝ) (g : Fin σ.numRealFuns)
    (args : Fin (σ.realFunArity g) → Fin (hExt.structOfVec w x).size) :
    (hExt.structOfVec w x).realFunInterp g args =
      match h : hExt.funOffset g w.length with
      | none =>
        if (args ⟨0, hExt.realFunArity_pos_of_none g w.length h⟩).val = 0 then 0 else 1
      | some off => x (off + tupleValNat w.length fun i => (args i).val) := by
  induction hExt with
  | base =>
    dsimp only [structOfVec] at args ⊢
    rw [DiscreteRStructure_realFunInterp w g args]
    simp [funOffset]
  | @add σ₀ k hExt₀ ih =>
    revert args
    refine Fin.lastCases (motive := fun g =>
      ∀ args : Fin ((σ₀.addRealFun k).realFunArity g) →
          Fin (((IsDiscreteExt.add k hExt₀).structOfVec w x).size),
        ((IsDiscreteExt.add k hExt₀).structOfVec w x).realFunInterp g args =
          match h : (IsDiscreteExt.add k hExt₀).funOffset g w.length with
          | none =>
            if (args ⟨0, (IsDiscreteExt.add k hExt₀).realFunArity_pos_of_none g w.length h⟩).val = 0
            then 0 else 1
          | some off => x (off + tupleValNat w.length fun i => (args i).val)) ?_ (fun g₀ => ?_) g
    · intro args
      dsimp only [structOfVec] at args ⊢
      refine (RStructure.extendRealFun_last (hExt₀.structOfVec w x) k _ args).trans ?_
      have hof : (IsDiscreteExt.add k hExt₀).funOffset (Fin.last σ₀.numRealFuns) w.length =
          some (hExt₀.totalWit w.length) := by simp [funOffset]
      split
      next hnone => rw [hof] at hnone; cases hnone
      next off hoff =>
        rw [hof] at hoff; cases hoff
        congr 1
        have hlen : (hExt₀.structOfVec w x).size = w.length := hExt₀.structOfVec_size w x
        have hcast' : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → Fin (hExt₀.structOfVec w x).size),
            tupleVal (f ∘ Fin.cast hab.symm) = tupleValNat w.length fun i => (f i).val := by
          intro a b hab f; subst hab
          simp only [Fin.cast_refl, Function.comp_id]
          exact (tupleValNat_eq_tupleVal f).symm.trans
            (congrArg (fun N => tupleValNat N fun i => (f i).val) hlen)
        exact congrArg (hExt₀.totalWit w.length + ·)
          (hcast' (Fin.snoc_last (α := fun _ => ℕ) k σ₀.realFunArity) args)
    · intro args
      dsimp only [structOfVec] at args ⊢
      refine (RStructure.extendRealFun_castSucc (hExt₀.structOfVec w x) k _ g₀ args).trans ?_
      refine (ih g₀ _).trans ?_
      have hof : (IsDiscreteExt.add k hExt₀).funOffset g₀.castSucc w.length =
          hExt₀.funOffset g₀ w.length := by simp [funOffset, g₀.isLt]
      split
      · next h1 =>
        have h2 : (IsDiscreteExt.add k hExt₀).funOffset g₀.castSucc w.length = none := hof.trans h1
        have hRHS :
            (match h : (IsDiscreteExt.add k hExt₀).funOffset g₀.castSucc w.length with
              | none =>
                if (args ⟨0, (IsDiscreteExt.add k hExt₀).realFunArity_pos_of_none g₀.castSucc
                    w.length h⟩).val = 0 then (0 : ℝ) else 1
              | some off => x (off + tupleValNat w.length fun i => (args i).val)) =
            if (args ⟨0, (IsDiscreteExt.add k hExt₀).realFunArity_pos_of_none g₀.castSucc
                w.length h2⟩).val = 0 then 0 else 1 := by
          split
          · rfl
          · next off hoff => rw [h2] at hoff; cases hoff
        rw [hRHS]
        refine if_congr (iff_of_eq (congrArg (· = 0) ?_)) rfl rfl
        have hcast' : ∀ {a b : ℕ} (hab : a = b) (ha : 0 < a) (hb : 0 < b)
            (f : Fin a → Fin (hExt₀.structOfVec w x).size),
            (f (Fin.cast hab.symm ⟨0, hb⟩)).val = (f ⟨0, ha⟩).val := by
          intro a b hab _ _ f; subst hab; rfl
        exact hcast' (Fin.snoc_castSucc (α := fun _ => ℕ) k σ₀.realFunArity g₀) _ _ args
      · next off h1 =>
        have h2 : (IsDiscreteExt.add k hExt₀).funOffset g₀.castSucc w.length = some off :=
          hof.trans h1
        have hRHS :
            (match h : (IsDiscreteExt.add k hExt₀).funOffset g₀.castSucc w.length with
              | none =>
                if (args ⟨0, (IsDiscreteExt.add k hExt₀).realFunArity_pos_of_none g₀.castSucc
                    w.length h⟩).val = 0 then (0 : ℝ) else 1
              | some off' => x (off' + tupleValNat w.length fun i => (args i).val)) =
            x (off + tupleValNat w.length fun i => (args i).val) := by
          split
          · next hn => rw [h2] at hn; cases hn
          · next off' hoff' => rw [h2] at hoff'; cases hoff'; rfl
        rw [hRHS]
        congr 2
        have hcast' : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → ℕ),
            tupleValNat w.length (f ∘ Fin.cast hab.symm) = tupleValNat w.length f := by
          intro a b hab f; subst hab; rfl
        exact hcast' (Fin.snoc_castSucc (α := fun _ => ℕ) k σ₀.realFunArity g₀)
          (fun i => (args i).val)

/-- Congruence of `structOfVec` under agreement on witness indices `< totalWit w.length`. -/
theorem IsDiscreteExt.structOfVec_congr {σ : RSignature} (hExt : IsDiscreteExt σ)
    (w : List Bool) {x y : ℕ → ℝ} (hxy : ∀ j < hExt.totalWit w.length, x j = y j) :
    hExt.structOfVec w x = hExt.structOfVec w y := by
  induction hExt with
  | base => rfl
  | @add σ₀ k h ih =>
    have hprev := ih fun j hj => hxy j (by simp only [totalWit]; omega)
    dsimp only [structOfVec]
    have hfun : ∀ (S : RStructure σ₀) (hS : S.size = w.length) (x₁ x₂ : ℕ → ℝ),
        (∀ j < h.totalWit w.length + w.length ^ k, x₁ j = x₂ j) →
        S.extendRealFun k (fun args => x₁ (h.totalWit w.length + tupleVal args)) =
        S.extendRealFun k (fun args => x₂ (h.totalWit w.length + tupleVal args)) := by
      intro S hS x₁ x₂ h12
      congr 1; funext args
      have hlt : tupleVal args < w.length ^ k :=
        calc tupleVal args < S.size ^ k := tupleVal_lt args
          _ = w.length ^ k := by rw [hS]
      exact h12 _ (by omega)
    rw [hprev]
    exact hfun (h.structOfVec w y) (h.structOfVec_size w y) x y hxy


/-! ### Closed-form variable-slice compilation of `FO^0` terms and formulas -/

/-- Number of fresh `QPS⁰` variables allocated for compiling a number term. -/
@[expose] def numTermSize {σ : RSignature} {d : ℕ} : FO0NumTerm σ d → ℕ
  | .rat _ => 1
  | .app _ _ => 1
  | .add t₁ t₂ => numTermSize t₁ + numTermSize t₂ + 1
  | .sub t₁ t₂ => numTermSize t₁ + numTermSize t₂ + 1
  | .mul t₁ t₂ => numTermSize t₁ + numTermSize t₂ + 1
  | .sg t => numTermSize t + 3

/-- Positivity of `numTermSize`. -/
theorem numTermSize_pos {σ : RSignature} {d : ℕ} (t : FO0NumTerm σ d) :
    0 < numTermSize t := by
  cases t <;> simp [numTermSize]

/-- Compile an `FO^0` number term into `QuadPoly` equations starting at variable `base`. -/
@[expose] def compileNumTerm {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t : FO0NumTerm σ d) (n : ℕ) (ρ : List ℕ) (base : ℕ) : List QuadPoly :=
  match t with
  | .rat q => [qpConst base q]
  | .app g args =>
    match h : hExt.funOffset g n with
    | none =>
      let idx := ρ.getD (hExt.idxTermVar (args ⟨0, hExt.realFunArity_pos_of_none g n h⟩)).val 0
      [qpConst base (if idx = 0 then 0 else 1)]
    | some off =>
      let witIdx := off + tupleValNat n fun i => ρ.getD (hExt.idxTermVar (args i)).val 0
      [qpAssign base 0 [(witIdx, 1)] []]
  | .add t₁ t₂ =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    compileNumTerm hExt t₁ n ρ base ++
    compileNumTerm hExt t₂ n ρ (base + s₁) ++
    [qpAssign (base + s₁ + s₂) 0 [(base + s₁ - 1, 1), (base + s₁ + s₂ - 1, 1)] []]
  | .sub t₁ t₂ =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    compileNumTerm hExt t₁ n ρ base ++
    compileNumTerm hExt t₂ n ρ (base + s₁) ++
    [qpAssign (base + s₁ + s₂) 0 [(base + s₁ - 1, 1), (base + s₁ + s₂ - 1, -1)] []]
  | .mul t₁ t₂ =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    compileNumTerm hExt t₁ n ρ base ++
    compileNumTerm hExt t₂ n ρ (base + s₁) ++
    [qpMulEq (base + s₁ - 1) (base + s₁ + s₂ - 1) (base + s₁ + s₂)]
  | .sg t₁ =>
    let s := numTermSize t₁
    let v := base + s - 1
    let u := base + s
    let inv := base + s + 1
    let b := base + s + 2
    compileNumTerm hExt t₁ n ρ base ++
    [ qpBool b,
      ⟨0, [(v, -1)], [((b, v), 2), ((u, u), -1)]⟩,
      ⟨-1, [(b, 1)], [((u, inv), 1)]⟩ ]

/-- Convert a first-order assignment `Fin d → Fin n` into a list of `ℕ` indices. -/
@[expose] def envToList {n d : ℕ} (ρ : Fin d → Fin n) : List ℕ :=
  List.ofFn fun i : Fin d => (ρ i).val

@[simp] theorem envToList_elim0 {n : ℕ} : envToList (Fin.elim0 : Fin 0 → Fin n) = [] := rfl

/-- Lookup lemma for `envToList`. -/
theorem envToList_getD {n d : ℕ} (ρ : Fin d → Fin n) (v : Fin d) :
    (envToList ρ).getD v.val 0 = (ρ v).val := by
  simp [envToList, List.getD_eq_getElem?_getD, v.isLt]

/-- Snoc lemma for `envToList`. -/
theorem envToList_snoc {n d : ℕ} (ρ : Fin d → Fin n) (a : Fin n) :
    envToList (Fin.snoc ρ a) = envToList ρ ++ [a.val] := by
  refine List.ext_getElem (by simp [envToList]) fun i hi₁ hi₂ => ?_
  simp only [envToList, List.getElem_ofFn]
  by_cases hlt : i < d
  · rw [List.getElem_append_left (by simp [hlt])]
    simp only [List.getElem_ofFn]
    have : (⟨i, by omega⟩ : Fin (d + 1)) = (⟨i, hlt⟩ : Fin d).castSucc := by ext; rfl
    rw [this, Fin.snoc_castSucc]
  · have heq : i = d := by simp [envToList] at hi₁; omega
    subst i
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    have : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := by ext; rfl
    rw [this, Fin.snoc_last]

/-- Variable bound for equations emitted by `compileNumTerm`. -/
theorem compileNumTerm_vars_lt {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t : FO0NumTerm σ d) (n : ℕ) (ρ : Fin d → Fin n) (base : ℕ) (hBase : hExt.totalWit n ≤ base) :
    ∀ p ∈ compileNumTerm hExt t n (envToList ρ) base,
      (∀ u ∈ p.lin, u.1 < base + numTermSize t) ∧
      (∀ u ∈ p.quad, u.1.1 < base + numTermSize t ∧ u.1.2 < base + numTermSize t) := by
  induction t generalizing base with
  | rat q =>
    intro p hp; simp only [compileNumTerm, List.mem_singleton] at hp; subst hp
    simp [numTermSize]
  | app g args =>
    intro p hp
    unfold compileNumTerm at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; simp [numTermSize]
    next off hoff =>
      simp only [List.mem_singleton] at hp; subst hp
      have hle := hExt.funOffset_le g n off hoff
      have htv : tupleValNat n (fun i => (envToList ρ).getD (hExt.idxTermVar (args i)).val 0) <
          n ^ σ.realFunArity g :=
        tupleValNat_lt fun i => by rw [envToList_getD]; exact (ρ _).isLt
      simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        numTermSize]
      refine ⟨fun u hu => ?_, fun _ h => by cases h⟩
      rcases hu with rfl | rfl <;> omega
  | add t₁ t₂ ih₁ ih₂ =>
    intro p hp
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    simp only [compileNumTerm, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨h1, h2⟩ := ih₁ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · obtain ⟨h1, h2⟩ := ih₂ (base + numTermSize t₁) (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        numTermSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> omega,
        fun _ h => by cases h⟩
  | sub t₁ t₂ ih₁ ih₂ =>
    intro p hp
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    simp only [compileNumTerm, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨h1, h2⟩ := ih₁ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · obtain ⟨h1, h2⟩ := ih₂ (base + numTermSize t₁) (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · simp only [qpAssign_lin, qpAssign_quad, List.mem_cons, List.not_mem_nil, or_false,
        numTermSize]
      exact ⟨fun u hu => by rcases hu with rfl | rfl | rfl <;> omega,
        fun _ h => by cases h⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    intro p hp
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    simp only [compileNumTerm, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨h1, h2⟩ := ih₁ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · obtain ⟨h1, h2⟩ := ih₂ (base + numTermSize t₁) (by omega) p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · simp only [qpMulEq_lin, qpMulEq_quad, List.mem_singleton, numTermSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
  | sg t₁ ih₁ =>
    intro p hp
    have hs1 := numTermSize_pos t₁
    simp only [compileNumTerm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl
    · obtain ⟨h1, h2⟩ := ih₁ base hBase p hp
      exact ⟨fun u hu => by have := h1 u hu; simp [numTermSize]; omega,
        fun u hu => by have := h2 u hu; simp [numTermSize]; omega⟩
    · simp only [qpBool_lin, qpBool_quad, List.mem_singleton, numTermSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, numTermSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by rcases hu with rfl | rfl <;> dsimp only <;> omega⟩
    · simp only [List.mem_singleton, numTermSize]
      exact ⟨fun u hu => by subst hu; dsimp only; omega,
        fun u hu => by subst hu; dsimp only; omega⟩

/-- Soundness of `compileNumTerm`. -/
theorem compileNumTerm_sound {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t : FO0NumTerm σ d) (w : List Bool) (ρ : Fin d → Fin w.length)
    (base : ℕ) (hBase : hExt.totalWit w.length ≤ base) {m : ℕ} (x : Fin m → ℝ)
    (hSat : ∀ p ∈ compileNumTerm hExt t w.length (envToList ρ) base, p.eval x = 0) :
    padVal x (base + numTermSize t - 1) =
      t.eval (hExt.structOfVec w (padVal x))
        (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i)) := by
  induction t generalizing base with
  | rat q =>
    have hp := hSat (qpConst base q) (by simp [compileNumTerm])
    rw [eval_qpConst_eq_zero] at hp
    simpa [numTermSize] using hp
  | app g args =>
    simp only [numTermSize, Nat.add_sub_cancel, FO0NumTerm.eval_app]
    rw [hExt.structOfVec_realFun]
    unfold compileNumTerm at hSat
    split
    · next hof =>
      split at hSat
      · next hof' =>
        have hp := hSat _ (List.mem_singleton_self _)
        rw [eval_qpConst_eq_zero] at hp
        rw [hp]
        have harg : ((args ⟨0, hExt.realFunArity_pos_of_none g w.length hof⟩).eval
            (hExt.structOfVec w (padVal x))
            (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))).val =
            (envToList ρ).getD (hExt.idxTermVar
              (args ⟨0, hExt.realFunArity_pos_of_none g w.length hof'⟩)).val 0 := by
          rw [hExt.eval_idxTermVar, envToList_getD]; rfl
        simp only [harg]
        split_ifs <;> simp
      · next off' hof' => rw [hof] at hof'; cases hof'
    · next off hof =>
      split at hSat
      · next hof' => rw [hof] at hof'; cases hof'
      · next off' hof' =>
        rw [hof] at hof'; cases hof'
        have hp := hSat _ (List.mem_singleton_self _)
        rw [eval_qpAssign_eq_zero] at hp
        simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Rat.cast_one, one_mul, add_zero, zero_add] at hp
        rw [hp]
        have htv : tupleValNat w.length (fun i =>
            (envToList ρ).getD (hExt.idxTermVar (args i)).val 0) =
            tupleValNat w.length (fun i => ((args i).eval (hExt.structOfVec w (padVal x))
              (fun i => Fin.cast (hExt.structOfVec_size w (padVal x)).symm (ρ i))).val) := by
          congr 1; funext i; rw [hExt.eval_idxTermVar, envToList_getD]; rfl
        rw [htv]
  | add t₁ t₂ ih₁ ih₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    have h1 := ih₁ base hBase fun p hp => hSat p (by simp [compileNumTerm, hp])
    have h2 := ih₂ (base + numTermSize t₁) (by omega) fun p hp =>
      hSat p (by simp [compileNumTerm, hp])
    have hp := hSat (qpAssign (base + numTermSize t₁ + numTermSize t₂) 0
      [(base + numTermSize t₁ - 1, 1), (base + numTermSize t₁ + numTermSize t₂ - 1, 1)] [])
      (by simp [compileNumTerm])
    rw [eval_qpAssign_eq_zero] at hp
    simp only [numTermSize, FO0NumTerm.eval_add]
    rw [show base + (numTermSize t₁ + numTermSize t₂ + 1) - 1 =
      base + numTermSize t₁ + numTermSize t₂ by omega]
    simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.cast_one, one_mul, add_zero, zero_add] at hp
    rw [hp, h1, h2]
  | sub t₁ t₂ ih₁ ih₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    have h1 := ih₁ base hBase fun p hp => hSat p (by simp [compileNumTerm, hp])
    have h2 := ih₂ (base + numTermSize t₁) (by omega) fun p hp =>
      hSat p (by simp [compileNumTerm, hp])
    have hp := hSat (qpAssign (base + numTermSize t₁ + numTermSize t₂) 0
      [(base + numTermSize t₁ - 1, 1), (base + numTermSize t₁ + numTermSize t₂ - 1, -1)] [])
      (by simp [compileNumTerm])
    rw [eval_qpAssign_eq_zero] at hp
    simp only [numTermSize, FO0NumTerm.eval_sub]
    rw [show base + (numTermSize t₁ + numTermSize t₂ + 1) - 1 =
      base + numTermSize t₁ + numTermSize t₂ by omega]
    simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul, add_zero, zero_add] at hp
    rw [hp, h1, h2]; ring
  | mul t₁ t₂ ih₁ ih₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    have h1 := ih₁ base hBase fun p hp => hSat p (by simp [compileNumTerm, hp])
    have h2 := ih₂ (base + numTermSize t₁) (by omega) fun p hp =>
      hSat p (by simp [compileNumTerm, hp])
    have hp := hSat (qpMulEq (base + numTermSize t₁ - 1)
      (base + numTermSize t₁ + numTermSize t₂ - 1) (base + numTermSize t₁ + numTermSize t₂))
      (by simp [compileNumTerm])
    rw [eval_qpMulEq_eq_zero] at hp
    simp only [numTermSize, FO0NumTerm.eval_mul]
    rw [show base + (numTermSize t₁ + numTermSize t₂ + 1) - 1 =
      base + numTermSize t₁ + numTermSize t₂ by omega]
    rw [← hp, h1, h2]
  | sg t₁ ih₁ =>
    have hs1 := numTermSize_pos t₁
    have h1 := ih₁ base hBase fun p hp => hSat p (by simp [compileNumTerm, hp])
    have hpB := hSat (qpBool (base + numTermSize t₁ + 2)) (by simp [compileNumTerm])
    have hpSq := hSat ⟨0, [(base + numTermSize t₁ - 1, -1)],
      [((base + numTermSize t₁ + 2, base + numTermSize t₁ - 1), 2),
       ((base + numTermSize t₁, base + numTermSize t₁), -1)]⟩ (by simp [compileNumTerm])
    have hpInv := hSat ⟨-1, [(base + numTermSize t₁ + 2, 1)],
      [((base + numTermSize t₁, base + numTermSize t₁ + 1), 1)]⟩ (by simp [compileNumTerm])
    rw [eval_eq_padVal] at hpB hpSq hpInv
    simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
      Rat.cast_ofNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      at hpB hpSq hpInv
    have hb : padVal x (base + numTermSize t₁ + 2) * padVal x (base + numTermSize t₁ + 2) -
        padVal x (base + numTermSize t₁ + 2) = 0 := by linarith
    have hsq : (2 * padVal x (base + numTermSize t₁ + 2) - 1) *
        padVal x (base + numTermSize t₁ - 1) -
        padVal x (base + numTermSize t₁) * padVal x (base + numTermSize t₁) = 0 := by linarith
    have hinv : padVal x (base + numTermSize t₁) * padVal x (base + numTermSize t₁ + 1) +
        padVal x (base + numTermSize t₁ + 2) - 1 = 0 := by linarith
    have hsg := sg_gadget_sound hb hsq hinv
    simp only [numTermSize, FO0NumTerm.eval_sg]
    have hidx : base + (numTermSize t₁ + 3) - 1 = base + numTermSize t₁ + 2 := by omega
    rw [hidx, hsg, h1]

/-- Completeness of `compileNumTerm`. -/
theorem compileNumTerm_complete {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t : FO0NumTerm σ d) (w : List Bool) (ρ : Fin d → Fin w.length)
    (base : ℕ) (hBase : hExt.totalWit w.length ≤ base) (x : ℕ → ℝ) :
    ∃ x' : ℕ → ℝ,
      (∀ j, j < base ∨ base + numTermSize t ≤ j → x' j = x j) ∧
      x' (base + numTermSize t - 1) =
        t.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) ∧
      ∀ (m : ℕ) (_ : base + numTermSize t ≤ m)
        (p : QuadPoly), p ∈ compileNumTerm hExt t w.length (envToList ρ) base →
        p.eval (fun i : Fin m => x' i.val) = 0 := by
  induction t generalizing base x with
  | rat q =>
    refine ⟨Function.update x base (q : ℝ),
      fun j hj => Function.update_of_ne (by simp [numTermSize] at hj; omega) _ _,
      by simp [numTermSize], fun m hm p hp => ?_⟩
    simp only [compileNumTerm, List.mem_singleton] at hp; subst hp
    rw [eval_qpConst_eq_zero, padVal_of_lt _ (by simp [numTermSize] at hm; omega)]
    simp
  | app g args =>
    let val := (FO0NumTerm.app g args).eval (hExt.structOfVec w x)
      (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))
    refine ⟨Function.update x base val,
      fun j hj => Function.update_of_ne (by simp [numTermSize] at hj; omega) _ _,
      by simp [numTermSize, val], fun m hm p hp => ?_⟩
    have hblt : base < m := by simp [numTermSize] at hm; omega
    unfold compileNumTerm at hp
    split at hp
    next hnone =>
      simp only [List.mem_singleton] at hp; subst hp
      rw [eval_qpConst_eq_zero, padVal_of_lt _ hblt, Function.update_self]
      simp only [val, FO0NumTerm.eval_app]
      rw [hExt.structOfVec_realFun]
      split
      next hnone' =>
        have harg : ((args ⟨0, hExt.realFunArity_pos_of_none g w.length hnone'⟩).eval
            (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))).val =
            (envToList ρ).getD (hExt.idxTermVar
              (args ⟨0, hExt.realFunArity_pos_of_none g w.length hnone'⟩)).val 0 := by
          rw [hExt.eval_idxTermVar, envToList_getD]; rfl
        rw [harg]; split_ifs <;> simp
      next off hoff => rw [hnone] at hoff; cases hoff
    next off hoff =>
      simp only [List.mem_singleton] at hp; subst hp
      rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Rat.cast_one, one_mul, add_zero, zero_add]
      have hle := hExt.funOffset_le g w.length off hoff
      have htv : tupleValNat w.length
          (fun i => (envToList ρ).getD (hExt.idxTermVar (args i)).val 0) <
          w.length ^ σ.realFunArity g :=
        tupleValNat_lt fun i => by rw [envToList_getD]; exact (ρ _).isLt
      have hwlt : off + tupleValNat w.length
          (fun i => (envToList ρ).getD (hExt.idxTermVar (args i)).val 0) < base := by omega
      rw [padVal_of_lt _ hblt, padVal_of_lt _ (lt_trans hwlt hblt),
        Function.update_self, Function.update_of_ne (ne_of_lt hwlt)]
      simp only [val, FO0NumTerm.eval_app]
      rw [hExt.structOfVec_realFun]
      split
      next hnone => rw [hoff] at hnone; cases hnone
      next off' hoff' =>
        rw [hoff] at hoff'; cases hoff'
        congr 2; congr 1; funext i
        rw [hExt.eval_idxTermVar, envToList_getD]; rfl
  | add t₁ t₂ ih₁ ih₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih₁ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ := ih₂ (base + numTermSize t₁) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have eval_congr : ∀ {S₁ S₂ : RStructure σ} (hS : S₁ = S₂) (h1 : S₁.size = w.length)
        (h2 : S₂.size = w.length),
        t₂.eval S₁ (fun i => Fin.cast h1.symm (ρ i)) =
        t₂.eval S₂ (fun i => Fin.cast h2.symm (ρ i)) := by rintro S _ rfl _ _; rfl
    have hval2 : x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) =
        t₂.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) :=
      hx₂_val.trans (eval_congr hcongr1 (hExt.structOfVec_size w x₁) (hExt.structOfVec_size w x))
    let vOut := base + numTermSize t₁ + numTermSize t₂
    let x' := Function.update x₂ vOut
      (x₁ (base + numTermSize t₁ - 1) + x₂ (base + numTermSize t₁ + numTermSize t₂ - 1))
    have hx'_out : ∀ j, j < base ∨ base + numTermSize (t₁.add t₂) ≤ j → x' j = x j := by
      intro j hj
      simp only [numTermSize] at hj
      dsimp only [x', vOut]
      rw [Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)]
    refine ⟨x', hx'_out, ?_, fun m hm p hp => ?_⟩
    · rw [show base + numTermSize (t₁.add t₂) - 1 = vOut by simp only [numTermSize, vOut]; omega]
      simp only [x', Function.update_self, hx₁_val, hval2, FO0NumTerm.eval_add]
    · simp only [numTermSize] at hm
      simp only [compileNumTerm, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hp | hp) | rfl
      · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
        have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
          (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
          rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
          dsimp only [x', vOut]
          rw [Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
        rw [heq]; exact hx₁_sat m (by omega) p hp
      · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ
          (base + numTermSize t₁) (by omega) p hp
        have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
          (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
          rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
          dsimp only [x', vOut]
          exact Function.update_of_ne (by omega) _ _
        rw [heq]; exact hx₂_sat m (by omega) p hp
      · rw [eval_qpAssign_eq_zero]
        simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Rat.cast_one, one_mul, add_zero, zero_add]
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
        simp only [x', vOut, Function.update_self, Function.update_of_ne (by omega : base +
          numTermSize t₁ - 1 ≠ base + numTermSize t₁ + numTermSize t₂),
          Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂)]
        rw [hx₂_out (base + numTermSize t₁ - 1) (Or.inl (by omega))]
  | sub t₁ t₂ ih₁ ih₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih₁ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ := ih₂ (base + numTermSize t₁) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have eval_congr : ∀ {S₁ S₂ : RStructure σ} (hS : S₁ = S₂) (h1 : S₁.size = w.length)
        (h2 : S₂.size = w.length),
        t₂.eval S₁ (fun i => Fin.cast h1.symm (ρ i)) =
        t₂.eval S₂ (fun i => Fin.cast h2.symm (ρ i)) := by rintro S _ rfl _ _; rfl
    have hval2 : x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) =
        t₂.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) :=
      hx₂_val.trans (eval_congr hcongr1 (hExt.structOfVec_size w x₁) (hExt.structOfVec_size w x))
    let vOut := base + numTermSize t₁ + numTermSize t₂
    let x' := Function.update x₂ vOut
      (x₁ (base + numTermSize t₁ - 1) - x₂ (base + numTermSize t₁ + numTermSize t₂ - 1))
    refine ⟨x', fun j hj => by
        simp only [numTermSize] at hj
        dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)],
      by rw [show base + numTermSize (t₁.sub t₂) - 1 = vOut by simp only [numTermSize, vOut]; omega]
         simp only [x', Function.update_self, hx₁_val, hval2, FO0NumTerm.eval_sub],
      fun m hm p hp => ?_⟩
    simp only [numTermSize] at hm
    simp only [compileNumTerm, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
        dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ
        (base + numTermSize t₁) (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
        dsimp only [x', vOut]
        exact Function.update_of_ne (by omega) _ _
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', vOut, Function.update_self, Function.update_of_ne (by omega : base +
        numTermSize t₁ - 1 ≠ base + numTermSize t₁ + numTermSize t₂),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
        base + numTermSize t₁ + numTermSize t₂)]
      rw [hx₂_out (base + numTermSize t₁ - 1) (Or.inl (by omega))]; ring
  | mul t₁ t₂ ih₁ ih₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih₁ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ := ih₂ (base + numTermSize t₁) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have eval_congr : ∀ {S₁ S₂ : RStructure σ} (hS : S₁ = S₂) (h1 : S₁.size = w.length)
        (h2 : S₂.size = w.length),
        t₂.eval S₁ (fun i => Fin.cast h1.symm (ρ i)) =
        t₂.eval S₂ (fun i => Fin.cast h2.symm (ρ i)) := by rintro S _ rfl _ _; rfl
    have hval2 : x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) =
        t₂.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) :=
      hx₂_val.trans (eval_congr hcongr1 (hExt.structOfVec_size w x₁) (hExt.structOfVec_size w x))
    let vOut := base + numTermSize t₁ + numTermSize t₂
    let x' := Function.update x₂ vOut
      (x₁ (base + numTermSize t₁ - 1) * x₂ (base + numTermSize t₁ + numTermSize t₂ - 1))
    refine ⟨x', fun j hj => by
        simp only [numTermSize] at hj
        dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)],
      by rw [show base + numTermSize (t₁.mul t₂) - 1 = vOut by simp only [numTermSize, vOut]; omega]
         simp only [x', Function.update_self, hx₁_val, hval2, FO0NumTerm.eval_mul],
      fun m hm p hp => ?_⟩
    simp only [numTermSize] at hm
    simp only [compileNumTerm, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
        dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ
        (base + numTermSize t₁) (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
        dsimp only [x', vOut]
        exact Function.update_of_ne (by omega) _ _
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpMulEq_eq_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', vOut, Function.update_self, Function.update_of_ne (by omega : base +
        numTermSize t₁ - 1 ≠ base + numTermSize t₁ + numTermSize t₂),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
        base + numTermSize t₁ + numTermSize t₂)]
      rw [hx₂_out (base + numTermSize t₁ - 1) (Or.inl (by omega))]
  | sg t₁ ih₁ =>
    have hs1 := numTermSize_pos t₁
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih₁ base hBase x
    let v := x₁ (base + numTermSize t₁ - 1)
    obtain ⟨u, inv, hb, hsq, hinv⟩ := sg_gadget_complete v
    let x' := Function.update (Function.update (Function.update x₁ (base + numTermSize t₁) u)
      (base + numTermSize t₁ + 1) inv) (base + numTermSize t₁ + 2) (realSg v)
    refine ⟨x', fun j hj => by
        simp only [numTermSize] at hj
        dsimp only [x']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hx₁_out j (by omega)],
      by
        simp only [numTermSize, FO0NumTerm.eval_sg]
        have hidx : base + (numTermSize t₁ + 3) - 1 = base + numTermSize t₁ + 2 := by omega
        rw [hidx]; simp [x', v, hx₁_val], fun m hm p hp => ?_⟩
    simp only [numTermSize] at hm
    simp only [compileNumTerm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
        dsimp only [x']
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · rw [eval_eq_padVal]
      simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega)]
      simp only [x', Function.update_self]; linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠ base + numTermSize t₁ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠ base + numTermSize t₁ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠ base + numTermSize t₁),
        Function.update_of_ne (by omega : base + numTermSize t₁ ≠ base + numTermSize t₁ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ ≠ base + numTermSize t₁ + 1)]
      dsimp only [v] at hsq; linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_neg, Rat.cast_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ ≠ base + numTermSize t₁ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ ≠ base + numTermSize t₁ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + 1 ≠ base + numTermSize t₁ + 2)]
      linarith

/-- Binary encoding for `compileNumTerm` inputs. -/
abbrev encNumIn : (ℕ × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encUnary (encList encUnary)) encUnary

/-- Polynomial-time computability of `compileNumTerm`. -/
theorem pt_compileNumTerm {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (t : FO0NumTerm σ d) :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => compileNumTerm hExt t x.1.1 x.1.2 x.2)
      encNumIn (encList encQuadPoly) := by
  have hn : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => x.1.1) encNumIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hρ : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => x.1.2) encNumIn (encList encUnary) :=
    (snd _ _).comp (fst _ _)
  have hbase : ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ => x.2) encNumIn encUnary := snd _ _
  induction t with
  | rat q =>
    exact pt_listSingleton (pt_qpConst hbase (.const q))
  | app g args =>
    rcases hExt.funOffset_eq_none_or_some g with hnone | ⟨fn, hfn, hsome⟩
    · have h0 := hExt.realFunArity_pos_of_none g 0 (hnone 0)
      have hidx : ComputableInPolyTime
          (fun x : (ℕ × List ℕ) × ℕ =>
            x.1.2.getD (hExt.idxTermVar (args ⟨0, h0⟩)).val 0) encNumIn encUnary :=
        listGetDWithInput hρ (.const (hExt.idxTermVar (args ⟨0, h0⟩)).val) 0
      refine pt_of_eq (pt_listSingleton (pt_qpConst hbase
        (pt_propIte (pt_unary_eq hidx (.const 0)) (.const (0 : ℚ)) (.const (1 : ℚ))))) fun x => ?_
      unfold compileNumTerm
      split
      next h => rfl
      next off h => rw [hnone] at h; cases h
    · have hargs (i : Fin (σ.realFunArity g)) :
          ComputableInPolyTime (fun x : (ℕ × List ℕ) × ℕ =>
            x.1.2.getD (hExt.idxTermVar (args i)).val 0) encNumIn encUnary :=
        listGetDWithInput hρ (.const (hExt.idxTermVar (args i)).val) 0
      have hwit := unary_add' (hfn.comp hn) (pt_tupleValNat hn hargs)
      refine pt_of_eq (pt_listSingleton (pt_qpAssign hbase (.const 0)
        (pt_listSingleton (hwit.prod (.const (1 : ℚ)))) (.const []))) fun x => ?_
      unfold compileNumTerm
      split
      next h => rw [hsome] at h; cases h
      next off h =>
        rw [hsome] at h; injection h with heq; subst heq; rfl
  | add t₁ t₂ ih₁ ih₂ =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    have hb2 := unary_add' hbase (.const s₁)
    have h2 := ih₂.comp ((fst _ _).prod hb2)
    have hv1 := unary_sub' (unary_add' hbase (.const s₁)) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase (.const s₁)) (.const s₂)) (.const 1)
    have hvOut := unary_add' (unary_add' hbase (.const s₁)) (.const s₂)
    exact pt_listAppend (pt_listAppend ih₁ h2)
      (pt_listSingleton (pt_qpAssign hvOut (.const 0)
        (pt_listCons (hv1.prod (.const (1 : ℚ))) (pt_listSingleton (hv2.prod (.const (1 : ℚ)))))
        (.const [])))
  | sub t₁ t₂ ih₁ ih₂ =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    have hb2 := unary_add' hbase (.const s₁)
    have h2 := ih₂.comp ((fst _ _).prod hb2)
    have hv1 := unary_sub' (unary_add' hbase (.const s₁)) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase (.const s₁)) (.const s₂)) (.const 1)
    have hvOut := unary_add' (unary_add' hbase (.const s₁)) (.const s₂)
    exact pt_listAppend (pt_listAppend ih₁ h2)
      (pt_listSingleton (pt_qpAssign hvOut (.const 0)
        (pt_listCons (hv1.prod (.const (1 : ℚ))) (pt_listSingleton (hv2.prod (.const (-1 : ℚ)))))
        (.const [])))
  | mul t₁ t₂ ih₁ ih₂ =>
    let s₁ := numTermSize t₁
    let s₂ := numTermSize t₂
    have hb2 := unary_add' hbase (.const s₁)
    have h2 := ih₂.comp ((fst _ _).prod hb2)
    have hv1 := unary_sub' (unary_add' hbase (.const s₁)) (.const 1)
    have hv2 := unary_sub' (unary_add' (unary_add' hbase (.const s₁)) (.const s₂)) (.const 1)
    have hvOut := unary_add' (unary_add' hbase (.const s₁)) (.const s₂)
    exact pt_listAppend (pt_listAppend ih₁ h2) (pt_listSingleton (pt_qpMulEq hv1 hv2 hvOut))
  | sg t₁ ih₁ =>
    let s := numTermSize t₁
    have hv := unary_sub' (unary_add' hbase (.const s)) (.const 1)
    have hu := unary_add' hbase (.const s)
    have hinv := unary_add' hu (.const 1)
    have hb := unary_add' hu (.const 2)
    exact pt_listAppend ih₁
      (pt_listCons (pt_qpBool hb)
        (pt_listCons (pt_mkQuadPoly (.const 0)
          (pt_listSingleton (hv.prod (.const (-1 : ℚ))))
          (pt_listCons ((hb.prod hv).prod (.const (2 : ℚ)))
            (pt_listSingleton ((hu.prod hu).prod (.const (-1 : ℚ))))))
          (pt_listSingleton (pt_mkQuadPoly (.const (-1 : ℚ))
            (pt_listSingleton (hb.prod (.const (1 : ℚ))))
            (pt_listSingleton ((hu.prod hinv).prod (.const (1 : ℚ))))))))


end Papers.arxiv_2502_00680
