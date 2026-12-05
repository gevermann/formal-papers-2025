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


public import Papers.arxiv_2502_00680.DescriptiveComplexityESOToQPSSound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Direction of Theorem 3: `DiscreteESO0 ⊆ ExistsR`

This module proves completeness of `compileFormula` and unpacks existential second-order real
function quantifiers to compile any fixed `ESO0Formula discreteSig` in deterministic polynomial
time into an equisolvable `QPS⁰` instance, proving the forward inclusion `DiscreteESO0 ⊆ ExistsR`
of Theorem 3 (`satz:dkt-fuer-exr`) of Meer and Wurm (`arXiv:2502.00680`).

## Main results

* `Papers.arxiv_2502_00680.DiscreteESO0_subset_ExistsR`: every Boolean language definable by an
  `ESO^0` sentence on discrete `ℝ`-structures belongs to `∃ℝ`.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem compileFormula_complete {σ : RSignature} (hExt : IsDiscreteExt σ) {d : ℕ}
    (φ : FO0Formula σ d) (w : List Bool) (ρ : Fin d → Fin w.length)
    (base : ℕ) (hBase : hExt.totalWit w.length ≤ base) (x : ℕ → ℝ) :
    ∃ x' : ℕ → ℝ,
      (∀ j, j < base ∨ base + formulaSize φ w.length ≤ j → x' j = x j) ∧
      x' (base + formulaSize φ w.length - 1) =
        @ite ℝ
          (φ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)))
          (Classical.propDecidable _) 1 0 ∧
      ∀ (m : ℕ), base + formulaSize φ w.length ≤ m →
        ∀ p ∈ compileFormula hExt φ w (envToList ρ) base,
        p.eval (fun i : Fin m => x' i.val) = 0 := by
  classical
  have hNumCongr : ∀ {D₁ D₂ : RStructure σ} (hD : D₁ = D₂) {d' : ℕ} (t : FO0NumTerm σ d')
      (h1 : D₁.size = w.length) (h2 : D₂.size = w.length) (ρ' : Fin d' → Fin w.length),
      t.eval D₁ (fun i => Fin.cast h1.symm (ρ' i)) =
      t.eval D₂ (fun i => Fin.cast h2.symm (ρ' i)) := by
    intro D₁ D₂ hD _ t _ _ _; subst hD; rfl
  have hFrmCongr : ∀ {D₁ D₂ : RStructure σ} (hD : D₁ = D₂) {d' : ℕ} (ψ : FO0Formula σ d')
      (h1 : D₁.size = w.length) (h2 : D₂.size = w.length) (ρ' : Fin d' → Fin w.length),
      ψ.eval D₁ (fun i => Fin.cast h1.symm (ρ' i)) =
      ψ.eval D₂ (fun i => Fin.cast h2.symm (ρ' i)) := by
    intro D₁ D₂ hD _ ψ _ _ _; subst hD; rfl
  induction φ generalizing base x with
  | idxEq h₁ h₂ =>
    let b : ℝ := if (ρ (hExt.idxTermVar h₁)).val = (ρ (hExt.idxTermVar h₂)).val then 1 else 0
    refine ⟨Function.update x base b,
      fun j hj => Function.update_of_ne (by simp at hj; omega) _ _, ?_,
      fun m hm p hp => ?_⟩
    · simp only [formulaSize_idxEq, Nat.add_sub_cancel, Function.update_self, FO0Formula.eval_idxEq,
        hExt.eval_idxTermVar, b]
      have hiff : (ρ (hExt.idxTermVar h₁)).val = (ρ (hExt.idxTermVar h₂)).val ↔
          Fin.cast (hExt.structOfVec_size w x).symm (ρ (hExt.idxTermVar h₁)) =
          Fin.cast (hExt.structOfVec_size w x).symm (ρ (hExt.idxTermVar h₂)) :=
        ⟨fun h => Fin.ext h, fun h => by simpa using congrArg Fin.val h⟩
      by_cases h : (ρ (hExt.idxTermVar h₁)).val = (ρ (hExt.idxTermVar h₂)).val
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    · simp only [compileFormula_idxEq, List.mem_singleton] at hp; subst hp
      rw [eval_qpConst_eq_zero, padVal_of_lt _ (by simp at hm; omega),
        Function.update_self, envToList_getD, envToList_getD]
      dsimp only [b]; split_ifs <;> simp
  | rel r args =>
    let b : ℝ :=
      if (FO0Formula.rel r args).eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) then 1 else 0
    refine ⟨Function.update x base b,
      fun j hj => Function.update_of_ne (by simp at hj; omega) _ _,
      by simp [b], fun m hm p hp => ?_⟩
    simp only [compileFormula_rel, List.mem_singleton] at hp; subst hp
    rw [eval_qpConst_eq_zero, padVal_of_lt _ (by simp at hm; omega),
      Function.update_self]
    dsimp only [b]; simp only [FO0Formula.eval_rel, hExt.structOfVec_rel]
    by_cases hr0 : r.val = 0
    · have h0 : 0 < σ.relArity r := by rw [hExt.relArity_eq]; simp [hr0]
      simp only [hr0, ↓reduceDIte, hExt.eval_idxTermVar, Fin.val_cast, envToList_getD]
      cases w.getD (ρ (hExt.idxTermVar (args ⟨0, h0⟩))).val false <;> simp
    · have h0 : 0 < σ.relArity r := by rw [hExt.relArity_eq]; simp [hr0]
      have h1 : 1 < σ.relArity r := by rw [hExt.relArity_eq]; simp [hr0]
      simp only [hr0, ↓reduceDIte, hExt.eval_idxTermVar, Fin.val_cast, envToList_getD]
      by_cases hlt : (ρ (hExt.idxTermVar (args ⟨0, h0⟩))).val <
          (ρ (hExt.idxTermVar (args ⟨1, h1⟩))).val
      · simp [hlt]
      · simp [hlt]
  | numEq t₁ t₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := compileNumTerm_complete hExt t₁ w ρ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ :=
      compileNumTerm_complete hExt t₂ w ρ (base + numTermSize t₁) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have hval2 : x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) =
        t₂.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) := by
      rw [hx₂_val]; exact hNumCongr hcongr1 t₂ (hExt.structOfVec_size w x₁)
        (hExt.structOfVec_size w x) ρ
    let dVal := x₁ (base + numTermSize t₁ - 1) - x₂ (base + numTermSize t₁ + numTermSize t₂ - 1)
    obtain ⟨inv, hb, hmul, hinv⟩ := eq_gadget_complete dVal
    let bVal : ℝ := if dVal = 0 then 1 else 0
    let p0 := base + numTermSize t₁ + numTermSize t₂
    let x' := Function.update (Function.update (Function.update x₂ p0 dVal) (p0 + 1) inv)
      (p0 + 2) bVal
    refine ⟨x', fun j hj => by
        simp only [formulaSize_numEq] at hj; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)],
      by
        simp only [formulaSize_numEq, FO0Formula.eval_numEq]
        have hidx : base + (numTermSize t₁ + numTermSize t₂ + 3) - 1 = p0 + 2 := by omega
        rw [hidx]; simp only [x', Function.update_self, bVal, dVal, sub_eq_zero, hx₁_val, hval2],
      fun m hm p hp => ?_⟩
    simp only [formulaSize_numEq] at hm
    simp only [compileFormula_numEq, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl | rfl | rfl
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ (base + numTermSize t₁)
        (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂)]
      rw [hx₂_out (base + numTermSize t₁ - 1) (Or.inl (by omega))]; dsimp only [dVal]; ring
    · rw [eval_eq_padVal]
      simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega)]; simp only [x', p0, Function.update_self]; linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_zero, Rat.cast_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, one_mul, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1)]
      exact hmul
    · rw [eval_eq_padVal]
      simp only [Rat.cast_neg, Rat.cast_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, one_mul, add_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2)]
      linarith
  | numLe t₁ t₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := compileNumTerm_complete hExt t₁ w ρ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ :=
      compileNumTerm_complete hExt t₂ w ρ (base + numTermSize t₁) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have hval2 : x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) =
        t₂.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) := by
      rw [hx₂_val]; exact hNumCongr hcongr1 t₂ (hExt.structOfVec_size w x₁)
        (hExt.structOfVec_size w x) ρ
    let dVal := x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) - x₁ (base + numTermSize t₁ - 1)
    obtain ⟨u, inv, hb, hsq, hinv⟩ := sg_gadget_complete dVal
    let p0 := base + numTermSize t₁ + numTermSize t₂
    let x' := Function.update (Function.update (Function.update (Function.update x₂ p0 dVal)
      (p0 + 1) u) (p0 + 2) inv) (p0 + 3) (realSg dVal)
    refine ⟨x', fun j hj => by
        simp only [formulaSize_numLe] at hj; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hx₂_out j (by omega), hx₁_out j (by omega)],
      by
        simp only [formulaSize_numLe, FO0Formula.eval_numLe]
        have hidx : base + (numTermSize t₁ + numTermSize t₂ + 4) - 1 = p0 + 3 := by omega
        rw [hidx]; simp only [x', Function.update_self, dVal, hx₁_val, hval2]
        by_cases h : t₁.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) ≤
            t₂.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))
        · rw [realSg_of_nonneg (sub_nonneg.mpr h)]; simp only [h, ↓reduceIte]
        · rw [realSg_of_not_nonneg (mt sub_nonneg.mp h)]; simp only [h, ↓reduceIte],
      fun m hm p hp => ?_⟩
    simp only [formulaSize_numLe] at hm
    simp only [compileFormula_numLe, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl | rfl | rfl
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ (base + numTermSize t₁)
        (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂)]
      rw [hx₂_out (base + numTermSize t₁ - 1) (Or.inl (by omega))]; dsimp only [dVal]; ring
    · rw [eval_eq_padVal]
      simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega)]; simp only [x', p0, Function.update_self]; linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2)]
      linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_neg, Rat.cast_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, one_mul, add_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 2 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3)]
      linarith
  | numLt t₁ t₂ =>
    have hs1 := numTermSize_pos t₁; have hs2 := numTermSize_pos t₂
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := compileNumTerm_complete hExt t₁ w ρ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ :=
      compileNumTerm_complete hExt t₂ w ρ (base + numTermSize t₁) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have hval2 : x₂ (base + numTermSize t₁ + numTermSize t₂ - 1) =
        t₂.eval (hExt.structOfVec w x)
          (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) := by
      rw [hx₂_val]; exact hNumCongr hcongr1 t₂ (hExt.structOfVec_size w x₁)
        (hExt.structOfVec_size w x) ρ
    let dVal := x₁ (base + numTermSize t₁ - 1) - x₂ (base + numTermSize t₁ + numTermSize t₂ - 1)
    obtain ⟨u, inv, hb, hsq, hinv⟩ := sg_gadget_complete dVal
    let p0 := base + numTermSize t₁ + numTermSize t₂
    let x' := Function.update (Function.update (Function.update (Function.update
      (Function.update x₂ p0 dVal) (p0 + 1) u) (p0 + 2) inv) (p0 + 3) (realSg dVal))
      (p0 + 4) (1 - realSg dVal)
    refine ⟨x', fun j hj => by
        simp only [formulaSize_numLt] at hj; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)],
      by
        simp only [formulaSize_numLt, FO0Formula.eval_numLt]
        have hidx : base + (numTermSize t₁ + numTermSize t₂ + 5) - 1 = p0 + 4 := by omega
        rw [hidx]; simp only [x', Function.update_self, dVal, hx₁_val, hval2]
        by_cases hlt : t₁.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) <
            t₂.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))
        · have : ¬(0 ≤ t₁.eval (hExt.structOfVec w x)
              (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) -
              t₂.eval (hExt.structOfVec w x)
              (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))) := by linarith
          rw [realSg_of_not_nonneg this]; simp [hlt]
        · have : 0 ≤ t₁.eval (hExt.structOfVec w x)
              (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) -
              t₂.eval (hExt.structOfVec w x)
              (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) := by linarith
          rw [realSg_of_nonneg this]; simp [hlt],
      fun m hm p hp => ?_⟩
    simp only [formulaSize_numLt] at hm
    simp only [compileFormula_numLt, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (hp | hp) | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₁ w.length ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileNumTerm_vars_lt hExt t₂ w.length ρ (base + numTermSize t₁)
        (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', p0]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ - 1 ≠
          base + numTermSize t₁ + numTermSize t₂)]
      rw [hx₂_out (base + numTermSize t₁ - 1) (Or.inl (by omega))]; dsimp only [dVal]; ring
    · rw [eval_eq_padVal]
      simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, Rat.cast_neg, Rat.cast_one,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_of_ne
        (by omega : base + numTermSize t₁ + numTermSize t₂ + 3 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4), Function.update_self]; linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ ≠
          base + numTermSize t₁ + numTermSize t₂ + 1),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 3 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4)]
      linarith
    · rw [eval_eq_padVal]
      simp only [Rat.cast_neg, Rat.cast_one, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, one_mul, add_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 1 ≠
          base + numTermSize t₁ + numTermSize t₂ + 2),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 2 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 2 ≠
          base + numTermSize t₁ + numTermSize t₂ + 3),
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 3 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4)]
      linarith
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, neg_one_mul, add_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', p0, Function.update_self,
        Function.update_of_ne (by omega : base + numTermSize t₁ + numTermSize t₂ + 3 ≠
          base + numTermSize t₁ + numTermSize t₂ + 4)]
      ring
  | not φ ih =>
    have hs := formulaSize_pos φ w.length
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih ρ base hBase x
    let x' := Function.update x₁ (base + formulaSize φ w.length)
      (1 - x₁ (base + formulaSize φ w.length - 1))
    refine ⟨x', fun j hj => by
        simp only [formulaSize_not] at hj; dsimp only [x']
        rw [Function.update_of_ne (by omega), hx₁_out j (by omega)],
      by
        have hidx : base + formulaSize (.not φ) w.length - 1 = base + formulaSize φ w.length := by
          simp only [formulaSize_not]; omega
        rw [hidx]; simp only [x', Function.update_self, hx₁_val, FO0Formula.eval_not]
        by_cases h : φ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))
        · simp only [h, not_true_eq_false, ↓reduceIte]; ring
        · simp only [h, not_false_eq_true, ↓reduceIte]; ring,
      fun m hm p hp => ?_⟩
    simp only [formulaSize_not] at hm
    simp only [compileFormula_not, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x']
        exact Function.update_of_ne (by omega) _ _
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, neg_one_mul, add_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', Function.update_self,
        Function.update_of_ne (by omega : base + formulaSize φ w.length - 1 ≠
          base + formulaSize φ w.length)]
      ring
  | and φ ψ ih₁ ih₂ =>
    have hs1 := formulaSize_pos φ w.length; have hs2 := formulaSize_pos ψ w.length
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih₁ ρ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ :=
      ih₂ ρ (base + formulaSize φ w.length) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have hval2 : x₂ (base + formulaSize φ w.length + formulaSize ψ w.length - 1) =
        if ψ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) then 1 else 0 := by
      rw [hx₂_val, hFrmCongr hcongr1 ψ (hExt.structOfVec_size w x₁) (hExt.structOfVec_size w x) ρ]
    let vOut := base + formulaSize φ w.length + formulaSize ψ w.length
    let x' := Function.update x₂ vOut
      (x₁ (base + formulaSize φ w.length - 1) *
        x₂ (base + formulaSize φ w.length + formulaSize ψ w.length - 1))
    refine ⟨x', fun j hj => by
        simp only [formulaSize_and] at hj; dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)],
      by
        have hidx : base + formulaSize (.and φ ψ) w.length - 1 = vOut := by
          simp only [formulaSize_and, vOut]; omega
        rw [hidx]; simp only [x', Function.update_self, hx₁_val, hval2, FO0Formula.eval_and]
        by_cases h1 : φ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) <;>
        by_cases h2 : ψ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))
        · simp only [h1, h2, and_self, ↓reduceIte]; ring
        · simp only [h1, h2, and_false, ↓reduceIte]; ring
        · simp only [h1, h2, false_and, ↓reduceIte]; ring
        · simp only [h1, h2, and_self, ↓reduceIte]; ring,
      fun m hm p hp => ?_⟩
    simp only [formulaSize_and] at hm
    simp only [compileFormula_and, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt ψ w ρ (base + formulaSize φ w.length)
        (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', vOut]
        exact Function.update_of_ne (by omega) _ _
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpMulEq_eq_zero]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', vOut, Function.update_self,
        Function.update_of_ne (by omega : base + formulaSize φ w.length - 1 ≠
          base + formulaSize φ w.length + formulaSize ψ w.length),
        Function.update_of_ne (by omega : base + formulaSize φ w.length + formulaSize ψ w.length - 1
          ≠ base + formulaSize φ w.length + formulaSize ψ w.length)]
      rw [hx₂_out (base + formulaSize φ w.length - 1) (Or.inl (by omega))]
  | or φ ψ ih₁ ih₂ =>
    have hs1 := formulaSize_pos φ w.length; have hs2 := formulaSize_pos ψ w.length
    obtain ⟨x₁, hx₁_out, hx₁_val, hx₁_sat⟩ := ih₁ ρ base hBase x
    obtain ⟨x₂, hx₂_out, hx₂_val, hx₂_sat⟩ :=
      ih₂ ρ (base + formulaSize φ w.length) (by omega) x₁
    have hcongr1 : hExt.structOfVec w x₁ = hExt.structOfVec w x :=
      hExt.structOfVec_congr w fun j hj => hx₁_out j (Or.inl (lt_of_lt_of_le hj hBase))
    have hval2 : x₂ (base + formulaSize φ w.length + formulaSize ψ w.length - 1) =
        if ψ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) then 1 else 0 := by
      rw [hx₂_val, hFrmCongr hcongr1 ψ (hExt.structOfVec_size w x₁) (hExt.structOfVec_size w x) ρ]
    let vOut := base + formulaSize φ w.length + formulaSize ψ w.length
    let a := x₁ (base + formulaSize φ w.length - 1)
    let b := x₂ (base + formulaSize φ w.length + formulaSize ψ w.length - 1)
    let x' := Function.update x₂ vOut (a + b - a * b)
    refine ⟨x', fun j hj => by
        simp only [formulaSize_or] at hj; dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (by omega), hx₁_out j (by omega)],
      by
        have hidx : base + formulaSize (.or φ ψ) w.length - 1 = vOut := by
          simp only [formulaSize_or, vOut]; omega
        rw [hidx]; simp only [x', Function.update_self, a, b, hx₁_val, hval2, FO0Formula.eval_or]
        by_cases h1 : φ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i)) <;>
        by_cases h2 : ψ.eval (hExt.structOfVec w x)
            (fun i => Fin.cast (hExt.structOfVec_size w x).symm (ρ i))
        · simp only [h1, h2, true_or, ↓reduceIte]; ring
        · simp only [h1, h2, true_or, ↓reduceIte]; ring
        · simp only [h1, h2, or_true, ↓reduceIte]; ring
        · simp only [h1, h2, or_self, ↓reduceIte]; ring,
      fun m hm p hp => ?_⟩
    simp only [formulaSize_or] at hm
    simp only [compileFormula_or, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hp | hp) | rfl
    · obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w ρ base hBase p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₁ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', vOut]
        rw [Function.update_of_ne (by omega), hx₂_out j (Or.inl hj)]
      rw [heq]; exact hx₁_sat m (by omega) p hp
    · obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt ψ w ρ (base + formulaSize φ w.length)
        (by omega) p hp
      have heq := eval_quadPoly_congr_lt (x := fun i : Fin m => x' i.val)
        (y := fun i : Fin m => x₂ i.val) hlin hquad fun j hj => by
        rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]; dsimp only [x', vOut]
        exact Function.update_of_ne (by omega) _ _
      rw [heq]; exact hx₂_sat m (by omega) p hp
    · rw [eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add]
      rw [padVal_of_lt _ (by omega), padVal_of_lt _ (by omega), padVal_of_lt _ (by omega)]
      simp only [x', vOut, Function.update_self,
        Function.update_of_ne (by omega : base + formulaSize φ w.length - 1 ≠
          base + formulaSize φ w.length + formulaSize ψ w.length),
        Function.update_of_ne (by omega : base + formulaSize φ w.length + formulaSize ψ w.length - 1
          ≠ base + formulaSize φ w.length + formulaSize ψ w.length)]
      rw [hx₂_out (base + formulaSize φ w.length - 1) (Or.inl (by omega))]
      dsimp only [a, b]; ring
  | existsVar φ ih =>
    let n := w.length
    let s := formulaSize φ n
    have hs := formulaSize_pos φ n
    -- Build slice-by-slice assignment over `k = 0 .. n`
    have hSubs : ∀ k (hk : k ≤ n), ∃ xk : ℕ → ℝ,
        (∀ j, j < base ∨ base + k * s ≤ j → xk j = x j) ∧
        (∀ i (hi : i < k),
          xk (base + (i + 1) * s - 1) =
            if φ.eval (hExt.structOfVec w x)
                (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
                  (Fin.cast (hExt.structOfVec_size w x).symm ⟨i, by omega⟩)) then 1 else 0) ∧
        ∀ (m : ℕ), base + k * s ≤ m → ∀ (i : ℕ) (hi : i < k),
          ∀ p ∈ compileFormula hExt φ w (envToList ρ ++ [i]) (base + i * s),
          p.eval (fun idx : Fin m => xk idx.val) = 0 := by
      intro k
      induction k with
      | zero => intro _; exact ⟨x, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ k ihk =>
        intro hk
        obtain ⟨xk, hxk_out, hxk_val, hxk_sat⟩ := ihk (by omega)
        obtain ⟨xk', hxk'_out, hxk'_val, hxk'_sat⟩ :=
          ih (Fin.snoc ρ ⟨k, by omega⟩) (base + k * s) (by omega) xk
        have hcongr : hExt.structOfVec w xk = hExt.structOfVec w x :=
          hExt.structOfVec_congr w fun j hj => hxk_out j (Or.inl (lt_of_lt_of_le hj hBase))
        have hsnoc : (fun j => Fin.cast (hExt.structOfVec_size w x).symm
              (Fin.snoc (α := fun _ => Fin w.length) ρ ⟨k, by omega⟩ j)) =
            Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w x).symm (⟨k, by omega⟩ : Fin w.length)) := by
          funext j; refine Fin.lastCases ?_ (fun j0 => ?_) j <;> simp
        refine ⟨xk', fun j hj => by
            have hmul : base + (k + 1) * s = base + k * s + s := by ring
            dsimp only [n, s] at *
            rw [hxk'_out j (by omega), hxk_out j (by omega)],
          fun i hi => ?_, fun m hm i hi p hp => ?_⟩
        · by_cases hik : i < k
          · have hmul : (i + 1) * s ≤ k * s := Nat.mul_le_mul_right s hik
            have hpos_is : 0 < (i + 1) * s := Nat.mul_pos (Nat.succ_pos i) hs
            rw [hxk'_out _ (Or.inl (by omega)), hxk_val i hik]
          · have hieq : i = k := by omega
            subst i
            have hbi : base + (k + 1) * s - 1 = base + k * s + s - 1 := by congr 1; ring
            rw [hbi, hxk'_val, hFrmCongr hcongr φ (hExt.structOfVec_size w xk)
              (hExt.structOfVec_size w x)
              (Fin.snoc (α := fun _ => Fin w.length) ρ ⟨k, by omega⟩), hsnoc]
        · by_cases hik : i < k
          · have hmul : (i + 1) * s ≤ k * s := Nat.mul_le_mul_right s hik
            rw [← envToList_snoc ρ ⟨i, by omega⟩] at hp
            obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w (Fin.snoc ρ ⟨i, by omega⟩)
              (base + i * s) (by omega) p hp
            have heq := eval_quadPoly_congr_lt (x := fun idx : Fin m => xk' idx.val)
              (y := fun idx : Fin m => xk idx.val) hlin hquad fun j hj => by
              have hltm : j < m := by nlinarith
              rw [padVal_of_lt _ hltm, padVal_of_lt _ hltm]
              exact hxk'_out j (Or.inl (by nlinarith))
            rw [heq, envToList_snoc ρ ⟨i, by omega⟩] at *
            exact hxk_sat m (by nlinarith) i hik p hp
          · have hieq : i = k := by omega
            subst i
            rw [← envToList_snoc ρ ⟨k, by omega⟩] at hp
            exact hxk'_sat m (by nlinarith) p hp
    obtain ⟨xs, hxs_out, hxs_val, hxs_sat⟩ := hSubs n le_rfl
    let accBase := base + n * s
    let accVal (k : ℕ) : ℝ :=
      if ∃ i : Fin n, i.val < k ∧ φ.eval (hExt.structOfVec w x)
          (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
            (Fin.cast (hExt.structOfVec_size w x).symm i)) then 1 else 0
    let x' : ℕ → ℝ := fun j =>
      if accBase ≤ j ∧ j ≤ accBase + n then accVal (j - accBase) else xs j
    refine ⟨x', fun j hj => by
        simp only [formulaSize_existsVar] at hj
        have hnot : ¬(accBase ≤ j ∧ j ≤ accBase + n) := by dsimp only [accBase, n, s]; omega
        simp only [x', hnot, ↓reduceIte]; exact hxs_out j (by dsimp only [n, s]; omega),
      by
        have hidx : base + formulaSize (.existsVar φ) w.length - 1 = accBase + n := by
          simp only [formulaSize_existsVar, accBase, n, s]; omega
        have hc : accBase ≤ accBase + n ∧ accBase + n ≤ accBase + n := by omega
        rw [hidx]
        simp only [x', hc.1, hc.2, and_self, ↓reduceIte, Nat.add_sub_cancel_left, accVal]
        have hiff : (∃ i : Fin n, i.val < n ∧ φ.eval (hExt.structOfVec w x)
            (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w x).symm i))) ↔
            (FO0Formula.existsVar φ).eval (hExt.structOfVec w x)
              (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j)) := by
          simp only [FO0Formula.eval_existsVar]
          exact ⟨fun ⟨i, _, h⟩ => ⟨Fin.cast _ i, h⟩,
            fun ⟨a, h⟩ => ⟨Fin.cast (hExt.structOfVec_size w x) a,
              (Fin.cast (hExt.structOfVec_size w x) a).isLt, by simpa using h⟩⟩
        by_cases h : (FO0Formula.existsVar φ).eval (hExt.structOfVec w x)
            (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
        · rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true (hiff.mpr h)),
              ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h)]
        · rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false (mt hiff.mp h)),
              ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h)],
      fun m hm p hp => ?_⟩
    simp only [formulaSize_existsVar] at hm
    simp only [compileFormula_existsVar, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.mem_map] at hp
    have hab : base + w.length * formulaSize φ w.length = accBase := rfl
    have hfs : formulaSize φ w.length = s := rfl
    rcases hp with ⟨i, hi, hp⟩ | rfl | ⟨i, hi, rfl⟩
    · rw [← envToList_snoc ρ ⟨i, hi⟩] at hp
      obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w (Fin.snoc ρ ⟨i, hi⟩)
        (base + i * s) (by omega) p hp
      have hmul : (i + 1) * s ≤ n * s := Nat.mul_le_mul_right s hi
      have heq := eval_quadPoly_congr_lt (x := fun idx : Fin m => x' idx.val)
        (y := fun idx : Fin m => xs idx.val) hlin hquad fun j hj => by
        have hdist : i * formulaSize φ w.length + formulaSize φ w.length =
            (i + 1) * formulaSize φ w.length := by ring
        have hltm : j < m := by dsimp only [n, s] at *; omega
        have hnot : ¬(accBase ≤ j ∧ j ≤ accBase + n) := by
          dsimp only [accBase, n, s] at *; omega
        rw [padVal_of_lt _ hltm, padVal_of_lt _ hltm]
        simp only [x', hnot, ↓reduceIte]
      rw [heq]; rw [envToList_snoc ρ ⟨i, hi⟩] at hp
      exact hxs_sat m (by dsimp only [n, s] at *; omega) i hi p hp
    · rw [hab, eval_qpConst_eq_zero, padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega)]
      simp [x', accBase, accVal]
    · rw [hab, hfs, eval_qpAssign_eq_zero]
      simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_neg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, one_mul, neg_one_mul, add_zero, zero_add]
      have hmul : (i + 1) * s ≤ n * s := Nat.mul_le_mul_right s hi
      have hpos_is : 0 < (i + 1) * s := Nat.mul_pos (Nat.succ_pos i) hs
      rw [padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega),
        padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega),
        padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega)]
      have hc1 : accBase ≤ accBase + i + 1 ∧ accBase + i + 1 ≤ accBase + n := by omega
      have hc2 : accBase ≤ accBase + i ∧ accBase + i ≤ accBase + n := by omega
      have hc3 : ¬(accBase ≤ base + (i + 1) * s - 1 ∧ base + (i + 1) * s - 1 ≤ accBase + n) := by
        dsimp only [accBase] at *; omega
      simp only [x', hc1.1, hc1.2, hc2.1, hc2.2, hc3, and_self, ↓reduceIte,
        show accBase + i + 1 - accBase = i + 1 by omega,
        Nat.add_sub_cancel_left, hxs_val i hi, accVal]
      by_cases h1 : ∃ j : Fin n, j.val < i ∧ φ.eval (hExt.structOfVec w x)
          (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
            (Fin.cast (hExt.structOfVec_size w x).symm j))
      · have h2 : ∃ j : Fin n, j.val < i + 1 ∧ φ.eval (hExt.structOfVec w x)
            (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
              (Fin.cast (hExt.structOfVec_size w x).symm j)) := by
          obtain ⟨j, hj, hev⟩ := h1; exact ⟨j, by omega, hev⟩
        rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h2),
          ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h1)]; ring
      · by_cases hi_ev : φ.eval (hExt.structOfVec w x)
            (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
              (Fin.cast (hExt.structOfVec_size w x).symm ⟨i, hi⟩))
        · have h2 : ∃ j : Fin n, j.val < i + 1 ∧ φ.eval (hExt.structOfVec w x)
              (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
                (Fin.cast (hExt.structOfVec_size w x).symm j)) :=
            ⟨⟨i, hi⟩, Nat.lt_succ_self i, hi_ev⟩
          rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h2),
            ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h1),
            ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true hi_ev)]; ring
        · have h2 : ¬∃ j : Fin n, j.val < i + 1 ∧ φ.eval (hExt.structOfVec w x)
              (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
                (Fin.cast (hExt.structOfVec_size w x).symm j)) := by
            rintro ⟨j, hj, hev⟩
            by_cases hji : j.val < i
            · exact h1 ⟨j, hji, hev⟩
            · have hjeq : j = ⟨i, hi⟩ := Fin.ext (show j.val = i by omega)
              subst hjeq; exact hi_ev hev
          rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h2),
            ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h1),
            ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false hi_ev)]; ring
  | forallVar φ ih =>
    let n := w.length
    let s := formulaSize φ n
    have hs := formulaSize_pos φ n
    have hSubs : ∀ k (hk : k ≤ n), ∃ xk : ℕ → ℝ,
        (∀ j, j < base ∨ base + k * s ≤ j → xk j = x j) ∧
        (∀ i (hi : i < k),
          xk (base + (i + 1) * s - 1) =
            if φ.eval (hExt.structOfVec w x)
                (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
                  (Fin.cast (hExt.structOfVec_size w x).symm ⟨i, by omega⟩)) then 1 else 0) ∧
        ∀ (m : ℕ), base + k * s ≤ m → ∀ (i : ℕ) (hi : i < k),
          ∀ p ∈ compileFormula hExt φ w (envToList ρ ++ [i]) (base + i * s),
          p.eval (fun idx : Fin m => xk idx.val) = 0 := by
      intro k
      induction k with
      | zero => intro _; exact ⟨x, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ k ihk =>
        intro hk
        obtain ⟨xk, hxk_out, hxk_val, hxk_sat⟩ := ihk (by omega)
        obtain ⟨xk', hxk'_out, hxk'_val, hxk'_sat⟩ :=
          ih (Fin.snoc ρ ⟨k, by omega⟩) (base + k * s) (by omega) xk
        have hcongr : hExt.structOfVec w xk = hExt.structOfVec w x :=
          hExt.structOfVec_congr w fun j hj => hxk_out j (Or.inl (lt_of_lt_of_le hj hBase))
        have hsnoc : (fun j => Fin.cast (hExt.structOfVec_size w x).symm
              (Fin.snoc (α := fun _ => Fin w.length) ρ ⟨k, by omega⟩ j)) =
            Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w x).symm (⟨k, by omega⟩ : Fin w.length)) := by
          funext j; refine Fin.lastCases ?_ (fun j0 => ?_) j <;> simp
        refine ⟨xk', fun j hj => by
            have hmul : base + (k + 1) * s = base + k * s + s := by ring
            dsimp only [n, s] at *
            rw [hxk'_out j (by omega), hxk_out j (by omega)],
          fun i hi => ?_, fun m hm i hi p hp => ?_⟩
        · by_cases hik : i < k
          · have hmul : (i + 1) * s ≤ k * s := Nat.mul_le_mul_right s hik
            have hpos_is : 0 < (i + 1) * s := Nat.mul_pos (Nat.succ_pos i) hs
            rw [hxk'_out _ (Or.inl (by omega)), hxk_val i hik]
          · have hieq : i = k := by omega
            subst i
            have hbi : base + (k + 1) * s - 1 = base + k * s + s - 1 := by congr 1; ring
            rw [hbi, hxk'_val, hFrmCongr hcongr φ (hExt.structOfVec_size w xk)
              (hExt.structOfVec_size w x)
              (Fin.snoc (α := fun _ => Fin w.length) ρ ⟨k, by omega⟩), hsnoc]
        · by_cases hik : i < k
          · have hmul : (i + 1) * s ≤ k * s := Nat.mul_le_mul_right s hik
            rw [← envToList_snoc ρ ⟨i, by omega⟩] at hp
            obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w (Fin.snoc ρ ⟨i, by omega⟩)
              (base + i * s) (by omega) p hp
            have heq := eval_quadPoly_congr_lt (x := fun idx : Fin m => xk' idx.val)
              (y := fun idx : Fin m => xk idx.val) hlin hquad fun j hj => by
              have hltm : j < m := by nlinarith
              rw [padVal_of_lt _ hltm, padVal_of_lt _ hltm]
              exact hxk'_out j (Or.inl (by nlinarith))
            rw [heq, envToList_snoc ρ ⟨i, by omega⟩] at *
            exact hxk_sat m (by nlinarith) i hik p hp
          · have hieq : i = k := by omega
            subst i
            rw [← envToList_snoc ρ ⟨k, by omega⟩] at hp
            exact hxk'_sat m (by nlinarith) p hp
    obtain ⟨xs, hxs_out, hxs_val, hxs_sat⟩ := hSubs n le_rfl
    let accBase := base + n * s
    let accVal (k : ℕ) : ℝ :=
      if ∀ i : Fin n, i.val < k → φ.eval (hExt.structOfVec w x)
          (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
            (Fin.cast (hExt.structOfVec_size w x).symm i)) then 1 else 0
    let x' : ℕ → ℝ := fun j =>
      if accBase ≤ j ∧ j ≤ accBase + n then accVal (j - accBase) else xs j
    refine ⟨x', fun j hj => by
        simp only [formulaSize_forallVar] at hj
        have hnot : ¬(accBase ≤ j ∧ j ≤ accBase + n) := by dsimp only [accBase, n, s]; omega
        simp only [x', hnot, ↓reduceIte]; exact hxs_out j (by dsimp only [n, s]; omega),
      by
        have hidx : base + formulaSize (.forallVar φ) w.length - 1 = accBase + n := by
          simp only [formulaSize_forallVar, accBase, n, s]; omega
        have hc : accBase ≤ accBase + n ∧ accBase + n ≤ accBase + n := by omega
        rw [hidx]
        simp only [x', hc.1, hc.2, and_self, ↓reduceIte, Nat.add_sub_cancel_left, accVal]
        have hiff : (∀ i : Fin n, i.val < n → φ.eval (hExt.structOfVec w x)
            (Fin.snoc (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
              (Fin.cast (hExt.structOfVec_size w x).symm i))) ↔
            (FO0Formula.forallVar φ).eval (hExt.structOfVec w x)
              (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j)) := by
          simp only [FO0Formula.eval_forallVar]
          exact ⟨fun hall a => by
              have h := hall (Fin.cast (hExt.structOfVec_size w x) a)
                (Fin.cast (hExt.structOfVec_size w x) a).isLt
              simpa using h,
            fun hall i _ => hall (Fin.cast (hExt.structOfVec_size w x).symm i)⟩
        by_cases h : (FO0Formula.forallVar φ).eval (hExt.structOfVec w x)
            (fun j => Fin.cast (hExt.structOfVec_size w x).symm (ρ j))
        · rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true (hiff.mpr h)),
              ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h)]
        · rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false (mt hiff.mp h)),
              ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h)],
      fun m hm p hp => ?_⟩
    simp only [formulaSize_forallVar] at hm
    simp only [compileFormula_forallVar, List.mem_append, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.mem_map] at hp
    have hab : base + w.length * formulaSize φ w.length = accBase := rfl
    have hfs : formulaSize φ w.length = s := rfl
    rcases hp with ⟨i, hi, hp⟩ | rfl | ⟨i, hi, rfl⟩
    · rw [← envToList_snoc ρ ⟨i, hi⟩] at hp
      obtain ⟨hlin, hquad⟩ := compileFormula_vars_lt hExt φ w (Fin.snoc ρ ⟨i, hi⟩)
        (base + i * s) (by omega) p hp
      have hmul : (i + 1) * s ≤ n * s := Nat.mul_le_mul_right s hi
      have heq := eval_quadPoly_congr_lt (x := fun idx : Fin m => x' idx.val)
        (y := fun idx : Fin m => xs idx.val) hlin hquad fun j hj => by
        have hdist : i * formulaSize φ w.length + formulaSize φ w.length =
            (i + 1) * formulaSize φ w.length := by ring
        have hltm : j < m := by dsimp only [n, s] at *; omega
        have hnot : ¬(accBase ≤ j ∧ j ≤ accBase + n) := by
          dsimp only [accBase, n, s] at *; omega
        rw [padVal_of_lt _ hltm, padVal_of_lt _ hltm]
        simp only [x', hnot, ↓reduceIte]
      rw [heq]; rw [envToList_snoc ρ ⟨i, hi⟩] at hp
      exact hxs_sat m (by dsimp only [n, s] at *; omega) i hi p hp
    · rw [hab, eval_qpConst_eq_zero, padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega)]
      simp [x', accBase, accVal]
    · rw [hab, hfs, eval_qpMulEq_eq_zero]
      have hmul : (i + 1) * s ≤ n * s := Nat.mul_le_mul_right s hi
      have hpos_is : 0 < (i + 1) * s := Nat.mul_pos (Nat.succ_pos i) hs
      rw [padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega),
        padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega),
        padVal_of_lt _ (by dsimp only [accBase, n, s] at *; omega)]
      have hc1 : accBase ≤ accBase + i + 1 ∧ accBase + i + 1 ≤ accBase + n := by omega
      have hc2 : accBase ≤ accBase + i ∧ accBase + i ≤ accBase + n := by omega
      have hc3 : ¬(accBase ≤ base + (i + 1) * s - 1 ∧ base + (i + 1) * s - 1 ≤ accBase + n) := by
        dsimp only [accBase] at *; omega
      simp only [x', hc1.1, hc1.2, hc2.1, hc2.2, hc3, and_self, ↓reduceIte,
        show accBase + i + 1 - accBase = i + 1 by omega,
        Nat.add_sub_cancel_left, hxs_val i hi, accVal]
      by_cases h1 : ∀ j : Fin n, j.val < i → φ.eval (hExt.structOfVec w x)
          (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
            (Fin.cast (hExt.structOfVec_size w x).symm j))
      · by_cases hi_ev : φ.eval (hExt.structOfVec w x)
            (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
              (Fin.cast (hExt.structOfVec_size w x).symm ⟨i, hi⟩))
        · have h2 : ∀ j : Fin n, j.val < i + 1 → φ.eval (hExt.structOfVec w x)
              (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
                (Fin.cast (hExt.structOfVec_size w x).symm j)) := by
            intro j hj
            by_cases hji : j.val < i
            · exact h1 j hji
            · have hjeq : j = ⟨i, hi⟩ := Fin.ext (show j.val = i by omega)
              subst hjeq; exact hi_ev
          rw [ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h2),
            ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h1),
            ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true hi_ev)]; ring
        · have h2 : ¬∀ j : Fin n, j.val < i + 1 → φ.eval (hExt.structOfVec w x)
              (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
                (Fin.cast (hExt.structOfVec_size w x).symm j)) :=
            fun hall => hi_ev (hall ⟨i, hi⟩ (Nat.lt_succ_self i))
          rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h2),
            ite_eq_left_of_eq_true (1 : ℝ) 0 (eq_true h1),
            ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false hi_ev)]; ring
      · have h2 : ¬∀ j : Fin n, j.val < i + 1 → φ.eval (hExt.structOfVec w x)
            (Fin.snoc (fun r => Fin.cast (hExt.structOfVec_size w x).symm (ρ r))
              (Fin.cast (hExt.structOfVec_size w x).symm j)) :=
          fun hall => h1 fun j hj => hall j (by omega)
        rw [ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h2),
          ite_eq_right_of_eq_false (1 : ℝ) 0 (eq_false h1)]; ring


private def unpackESO0 :
    {σ : RSignature} → IsDiscreteExt σ → ESO0Formula σ →
      Σ σ' : RSignature, IsDiscreteExt σ' × FO0Formula σ' 0
  | σ, hExt, .fo φ => ⟨σ, hExt, φ⟩
  | _, hExt, .existsFun k ψ => unpackESO0 (.add k hExt) ψ

private theorem eval_unpackESO0 {σ : RSignature} (hExt : IsDiscreteExt σ) (ψ : ESO0Formula σ)
    (w : List Bool) (x₀ : ℕ → ℝ) :
    ψ.eval (hExt.structOfVec w x₀) ↔
      ∃ x : ℕ → ℝ, (∀ j < hExt.totalWit w.length, x j = x₀ j) ∧
        (unpackESO0 hExt ψ).2.2.eval ((unpackESO0 hExt ψ).2.1.structOfVec w x) Fin.elim0 := by
  induction ψ generalizing x₀ with
  | fo φ =>
    simp only [ESO0Formula.eval_fo, unpackESO0]
    constructor
    · intro h; exact ⟨x₀, fun _ _ => rfl, h⟩
    · rintro ⟨x, hx, hev⟩
      rwa [hExt.structOfVec_congr w hx] at hev
  | existsFun k ψ ih =>
    simp only [ESO0Formula.eval_existsFun, unpackESO0]
    constructor
    · rintro ⟨Y, hY⟩
      let x₁ : ℕ → ℝ := fun j =>
        if h : hExt.totalWit w.length ≤ j ∧ j < hExt.totalWit w.length + w.length ^ k then
          match k, Y with
          | 0, Y => Y Fin.elim0
          | k' + 1, Y =>
            if hpos : 0 < w.length then
              Y (fun idx => Fin.cast (hExt.structOfVec_size w x₀).symm
                (tupleOfVal hpos (k' + 1) (j - hExt.totalWit w.length) idx))
            else 0
        else x₀ j
      have hcongr : hExt.structOfVec w x₁ = hExt.structOfVec w x₀ :=
        hExt.structOfVec_congr w fun j hj => by
          simp only [x₁, show ¬(hExt.totalWit w.length ≤ j ∧
            j < hExt.totalWit w.length + w.length ^ k) by omega, ↓reduceDIte]
      have hExtCongr : ∀ {σ₁ : RSignature} {D₁ D₂ : RStructure σ₁} (hD : D₁ = D₂)
          (f₁ : (Fin k → Fin D₁.size) → ℝ) (f₂ : (Fin k → Fin D₂.size) → ℝ),
          (∀ args : Fin k → Fin D₂.size,
            f₁ (fun i => Fin.cast (congrArg RStructure.size hD).symm (args i)) = f₂ args) →
          D₁.extendRealFun k f₁ = D₂.extendRealFun k f₂ := by
        intro σ₁ D₁ D₂ hD f₁ f₂ hf; subst hD; congr 1; funext args; exact hf args
      have hExtEq : (IsDiscreteExt.add k hExt).structOfVec w x₁ =
          (hExt.structOfVec w x₀).extendRealFun k Y := by
        simp only [IsDiscreteExt.structOfVec_add]
        refine hExtCongr hcongr _ Y fun args => ?_
        have hcastTV : ∀ {a b : ℕ} (hab : a = b) (f : Fin k → Fin a),
            tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
          intro a b hab f; subst hab; rfl
        rw [hcastTV]
        have hlt : tupleVal args < w.length ^ k :=
          (tupleVal_lt args).trans_eq (by rw [hExt.structOfVec_size])
        have hbd : hExt.totalWit w.length ≤ hExt.totalWit w.length + tupleVal args ∧
            hExt.totalWit w.length + tupleVal args < hExt.totalWit w.length + w.length ^ k :=
          ⟨Nat.le_add_right _ _, by omega⟩
        cases k with
        | zero =>
          simp only [x₁, hbd.1, hbd.2, and_self, ↓reduceDIte]
          congr 1; funext i; exact Fin.elim0 i
        | succ k' =>
          have hpos : 0 < w.length :=
            lt_of_le_of_lt (Nat.zero_le _) ((args 0).isLt.trans_eq (hExt.structOfVec_size w x₀))
          simp only [x₁, hbd.1, hbd.2, hpos, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
          congr 1; funext idx
          have htv := tupleVal_tupleOfVal hpos (k' + 1) (tupleVal args) hlt
          have heq := tupleVal_injective (x := tupleOfVal hpos (k' + 1) (tupleVal args))
            (y := fun i => Fin.cast (hExt.structOfVec_size w x₀) (args i))
            (by rw [htv, hcastTV])
          have := congrFun heq idx
          simpa using congrArg (Fin.cast (hExt.structOfVec_size w x₀).symm) this
      rw [← hExtEq] at hY
      obtain ⟨x, hx, hev⟩ := (ih (.add k hExt) x₁).mp hY
      refine ⟨x, fun j hj => ?_, hev⟩
      rw [hx j (by simp only [IsDiscreteExt.totalWit_add]; omega)]
      simp only [x₁, show ¬(hExt.totalWit w.length ≤ j ∧
        j < hExt.totalWit w.length + w.length ^ k) by omega, ↓reduceDIte]
    · rintro ⟨x, hx, hev⟩
      have hcongr : hExt.structOfVec w x₀ = hExt.structOfVec w x :=
        (hExt.structOfVec_congr w hx).symm
      have hExtCongr : ∀ {σ₁ : RSignature} {D₁ D₂ : RStructure σ₁} (hD : D₁ = D₂)
          (f₁ : (Fin k → Fin D₁.size) → ℝ) (f₂ : (Fin k → Fin D₂.size) → ℝ),
          (∀ args : Fin k → Fin D₂.size,
            f₁ (fun i => Fin.cast (congrArg RStructure.size hD).symm (args i)) = f₂ args) →
          D₁.extendRealFun k f₁ = D₂.extendRealFun k f₂ := by
        intro σ₁ D₁ D₂ hD f₁ f₂ hf; subst hD; congr 1; funext args; exact hf args
      refine ⟨fun args => x (hExt.totalWit w.length +
          tupleVal (fun i => Fin.cast (hExt.structOfVec_size w x₀) (args i))), ?_⟩
      have hExtEq : (hExt.structOfVec w x₀).extendRealFun k
          (fun args => x (hExt.totalWit w.length +
            tupleVal (fun i => Fin.cast (hExt.structOfVec_size w x₀) (args i)))) =
          (IsDiscreteExt.add k hExt).structOfVec w x := by
        simp only [IsDiscreteExt.structOfVec_add]
        refine hExtCongr hcongr _ _ fun args => ?_
        congr 2
        have hcastTV : ∀ {a b : ℕ} (hab : a = b) (f : Fin k → Fin a),
            tupleVal (fun i => Fin.cast hab (f i)) = tupleVal f := by
          intro a b hab f; subst hab; rfl
        have h1 : (fun i => Fin.cast (hExt.structOfVec_size w x₀)
            (Fin.cast (congrArg RStructure.size hcongr).symm (args i))) =
            fun i => Fin.cast (hExt.structOfVec_size w x) (args i) := by
          funext i; ext; rfl
        rw [h1, hcastTV]
      rw [hExtEq, ih (.add k hExt) x]
      exact ⟨x, fun _ _ => rfl, hev⟩

/-- **Forward direction of Theorem 3 (`DiscreteESO0 ⊆ ExistsR`)**: every Boolean language definable
by an `ESO^0` sentence on discrete `ℝ`-structures reduces in polynomial time to `QPS0`. -/
theorem DiscreteESO0_subset_ExistsR : DiscreteESO0 ⊆ ExistsR := by
  rintro L ⟨ψ, hL⟩
  rw [mem_ExistsR_iff]
  let packed := unpackESO0 .base ψ
  let hExt := packed.2.1
  let φ := packed.2.2
  let compile (w : List Bool) : QPSInstance :=
    let base := hExt.totalWit w.length
    let sz := formulaSize φ w.length
    ⟨base + sz, qpConst (base + sz - 1) 1 :: compileFormula hExt φ w [] base⟩
  have hpt : ComputableInPolyTime compile encBits encQPS := by
    have hn : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
      encoding_length encBits
    have hbase := (pt_totalWit hExt).comp hn
    have hsz := (pt_formulaSize φ).comp hn
    have hnum := unary_add' hbase hsz
    have hout := unary_sub' hnum (.const 1)
    have hfrm := (pt_compileFormula hExt φ).comp
      ((ComputableInPolyTime.id'.prod (.const ([] : List ℕ))).prod hbase)
    exact pt_mkQPS hnum (pt_listCons (pt_qpConst hout (.const (1 : ℚ))) hfrm)
  refine ⟨fun w => encQPS (compile w), encoding_comp hpt, fun w => ?_⟩
  rw [encQPS_mem_QPS0_iff, hL w]
  have hunp := eval_unpackESO0 .base ψ w (fun _ => 0)
  change ψ.eval (DiscreteRStructure w) ↔ (compile w).IsSolvable
  rw [show DiscreteRStructure w = IsDiscreteExt.base.structOfVec w (fun _ => 0) from rfl, hunp]
  simp only [IsDiscreteExt.totalWit_base, Nat.not_lt_zero, false_implies, forall_const, true_and]
  change (∃ x, φ.eval (hExt.structOfVec w x) Fin.elim0) ↔ (compile w).IsSolvable
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨x', hx'_out, hx'_val, hx'_sat⟩ :=
      compileFormula_complete hExt φ w Fin.elim0 (hExt.totalWit w.length) le_rfl x
    refine ⟨fun i : Fin (hExt.totalWit w.length + formulaSize φ w.length) => x' i.val,
      fun p hp => ?_⟩
    simp only [compile, List.mem_cons] at hp
    rcases hp with rfl | hp
    · rw [eval_qpConst_eq_zero,
        padVal_of_lt _ (by dsimp only [compile]; have := formulaSize_pos φ w.length; omega)]
      rw [hx'_val]
      have hfn : (fun i : Fin 0 => Fin.cast (hExt.structOfVec_size w x).symm (Fin.elim0 i)) =
          Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hfn]; simp [hx]
    · exact hx'_sat _ le_rfl p (by simpa [envToList_elim0] using hp)
  · rintro ⟨x, hx⟩
    have hsat : ∀ p ∈ compileFormula hExt φ w (envToList (Fin.elim0 : Fin 0 → Fin w.length))
        (hExt.totalWit w.length), p.eval x = 0 := fun p hp =>
      hx p (by simp only [compile, List.mem_cons]; right; simpa [envToList_elim0] using hp)
    have hsnd := compileFormula_sound hExt φ w Fin.elim0 (hExt.totalWit w.length) le_rfl x hsat
    have hroot := hx (qpConst (hExt.totalWit w.length + formulaSize φ w.length - 1) 1)
      (by simp [compile])
    rw [eval_qpConst_eq_zero] at hroot
    rw [hroot] at hsnd
    refine ⟨padVal x, ?_⟩
    have hfn : (fun i : Fin 0 => Fin.cast (hExt.structOfVec_size w (padVal x)).symm
        (Fin.elim0 i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [hfn] at hsnd
    by_contra hnot
    simp [hnot] at hsnd

end Papers.arxiv_2502_00680
