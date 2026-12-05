module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Castelli, "One-generator skew braces
   and indecomposable set-theoretic solutions to the Yang-Baxter equation", arXiv:2506.12503v1,
   https://arxiv.org/abs/2506.12503v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_12503/README.md.
-/

public import Papers.arxiv_2506_12503.OneGenSkewBrace
public import PaperLib.Algebra.LeftBrace.Ideal

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Rump's Permutation Brace and Finite Left Brace Realization

This module constructs Rump's permutation left brace on the permutation group $\mathcal{G}(X)$ of
any finite non-degenerate cycle set $X$ via the Etingof--Schedler--Soloviev structure
group $(X \to \mathbb{Z}) \rtimes \mathcal{G}(X)$ and proves Lemma 4.1
(`exists_leftBrace_transitiveCycleBase`)
of Marco Castelli, *One-generator skew braces and indecomposable set-theoretic solutions to the
Yang--Baxter equation*, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_12503.permBrace`: Rump's left brace structure on `CycleSet.permGroup X` for
  a finite non-degenerate cycle set $X$.
- `Papers.arxiv_2506_12503.permBrace_mul_eq`,
  `Papers.arxiv_2506_12503.permBrace_lambdaFun_sigmaInv`,
  `Papers.arxiv_2506_12503.permBrace_sigmaHom`,
  `Papers.arxiv_2506_12503.injective_permBrace_sigmaHom`,
  `Papers.arxiv_2506_12503.isTransitiveCycleBase_range_permBrace_sigmaHom`: multiplicative
  coincidence, $\lambda$-action on generators, and canonical cycle set embedding into the
  permutation brace.
- `Papers.arxiv_2506_12503.exists_leftBrace_transitiveCycleBase`: embedding of every finite
  indecomposable non-degenerate cycle set as a transitive cycle base of a finite left brace.
-/

namespace Papers.arxiv_2506_12503

open YangBaxter YangBaxter.QCycleSet SkewLeftBrace

/-! ### 1. Etingof--Schedler--Soloviev Structure Group and Permutation Brace -/

section StructureGroupQuotient

@[expose] public section

/-- Permutation group $\mathcal{G}(X)$ of a cycle set $X$. -/
abbrev ESSPerm (X : Type*) [CycleSet X] := CycleSet.permGroup X

/-- Generator $\sigma_x \in \mathcal{G}(X)$ associated with $x \in X$. -/
def essSigmaHat {X : Type*} [CycleSet X] (x : X) : ESSPerm X :=
  ⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩

/-- Standard basis vector $e_x : X \to \mathbb{Z}$ sending $x$ to $1$ and other elements to $0$. -/
def essUnit {X : Type*} [DecidableEq X] (x : X) : X → ℤ := Pi.single x 1

/-- Left action of $\mathcal{G}(X)$ on $X \to \mathbb{Z}$ given by
$(g \cdot f)(y) = f(g^{-1}(y))$. -/
def essRhoAdd {X : Type*} [CycleSet X] (g : ESSPerm X) (f : X → ℤ) : X → ℤ :=
  fun y ↦ f (g.1⁻¹ y)

private lemma essRhoAdd_mul {X : Type*} [CycleSet X] (g₁ g₂ : ESSPerm X) (f : X → ℤ) :
    essRhoAdd (g₁ * g₂) f = essRhoAdd g₁ (essRhoAdd g₂ f) := by
  ext y
  simp only [essRhoAdd, mul_inv_rev, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply]

private lemma essRhoAdd_unit {X : Type*} [CycleSet X] [DecidableEq X] (g : ESSPerm X) (x : X) :
    essRhoAdd g (essUnit x) = essUnit (g.1 x) := by
  ext y
  simp only [essRhoAdd, essUnit, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

private def essRho {X : Type*} [CycleSet X] :
    ESSPerm X →* MulAut (Multiplicative (X → ℤ)) where
  toFun g :=
    { toFun := fun u ↦ Multiplicative.ofAdd (essRhoAdd g (Multiplicative.toAdd u))
      invFun := fun u ↦ Multiplicative.ofAdd (essRhoAdd g⁻¹ (Multiplicative.toAdd u))
      left_inv := fun _ ↦ by simp only [toAdd_ofAdd, ← essRhoAdd_mul, inv_mul_cancel]; rfl
      right_inv := fun _ ↦ by simp only [toAdd_ofAdd, ← essRhoAdd_mul, mul_inv_cancel]; rfl
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' g₁ g₂ := MulEquiv.ext fun u ↦ by
    change Multiplicative.ofAdd (essRhoAdd (g₁ * g₂) (Multiplicative.toAdd u)) =
      Multiplicative.ofAdd (essRhoAdd g₁ (essRhoAdd g₂ (Multiplicative.toAdd u)))
    rw [essRhoAdd_mul]

private abbrev ESSSemi (X : Type*) [CycleSet X] :=
  SemidirectProduct (Multiplicative (X → ℤ)) (ESSPerm X) essRho

private lemma essSemi_mul {X : Type*} [CycleSet X] (f₁ f₂ : X → ℤ) (g₁ g₂ : ESSPerm X) :
    (⟨Multiplicative.ofAdd f₁, g₁⟩ : ESSSemi X) * ⟨Multiplicative.ofAdd f₂, g₂⟩ =
      ⟨Multiplicative.ofAdd (f₁ + essRhoAdd g₁ f₂), g₁ * g₂⟩ := rfl

private lemma essSemi_inv {X : Type*} [CycleSet X] (f : X → ℤ) (g : ESSPerm X) :
    (⟨Multiplicative.ofAdd f, g⟩ : ESSSemi X)⁻¹ =
      ⟨Multiplicative.ofAdd (essRhoAdd g⁻¹ (-f)), g⁻¹⟩ := rfl

private def essGen {X : Type*} [CycleSet X] [DecidableEq X] (x : X) : ESSSemi X :=
  ⟨Multiplicative.ofAdd (essUnit x), (essSigmaHat x)⁻¹⟩

private lemma essGen_inv {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X] [DecidableEq X]
    (x : X) :
    (essGen x)⁻¹ = ⟨Multiplicative.ofAdd (-essUnit (CycleSet.sqEquiv X x)), essSigmaHat x⟩ := by
  dsimp only [essGen]
  rw [essSemi_inv, inv_inv]
  congr 2
  ext y
  change -essUnit x ((CycleSet.sigma x)⁻¹ y) = -essUnit (CycleSet.sqEquiv X x) y
  simp only [essUnit, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
    CycleSet.sqEquiv_apply]

private def essSubgroup (X : Type*) [CycleSet X] [DecidableEq X] : Subgroup (ESSSemi X) :=
  Subgroup.closure (Set.range essGen)

/-- $\ell^1$-norm $\sum_{x \in X} |f(x)|$ of a function $f : X \to \mathbb{Z}$. -/
def essWeight {X : Type*} [Fintype X] (f : X → ℤ) : ℕ := ∑ x : X, (f x).natAbs

private lemma essWeight_eq_zero_iff {X : Type*} [Fintype X] (f : X → ℤ) :
    essWeight f = 0 ↔ f = 0 := by
  simp only [essWeight, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Int.natAbs_eq_zero, funext_iff, Pi.zero_apply]

private lemma essWeight_add_unit_of_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    {f : X → ℤ} {y : X} (hy : 0 ≤ f y) : essWeight (f + essUnit y) = essWeight f + 1 := by
  simp only [essWeight]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  have hsum : ∑ x ∈ Finset.univ.erase y, ((f + essUnit y) x).natAbs =
      ∑ x ∈ Finset.univ.erase y, (f x).natAbs :=
    Finset.sum_congr rfl fun x hx ↦ by
      simp only [Pi.add_apply, essUnit, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx), add_zero]
  rw [hsum]
  simp only [Pi.add_apply, essUnit, Pi.single_eq_same]
  omega

private lemma essWeight_sub_unit_of_nonpos {X : Type*} [Fintype X] [DecidableEq X]
    {f : X → ℤ} {y : X} (hy : f y ≤ 0) : essWeight (f - essUnit y) = essWeight f + 1 := by
  simp only [essWeight]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
  have hsum : ∑ x ∈ Finset.univ.erase y, ((f - essUnit y) x).natAbs =
      ∑ x ∈ Finset.univ.erase y, (f x).natAbs :=
    Finset.sum_congr rfl fun x hx ↦ by
      simp only [Pi.sub_apply, essUnit, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx), sub_zero]
  rw [hsum]
  simp only [Pi.sub_apply, essUnit, Pi.single_eq_same]
  omega

/-- Positive generator step $g \cdot \sigma_{g^{-1}(y)}^{-1}$ in the structure group quotient. -/
def essStepPlus {X : Type*} [CycleSet X] (g : ESSPerm X) (y : X) : ESSPerm X :=
  g * (essSigmaHat (g.1⁻¹ y))⁻¹

/-- Negative generator step $g \cdot \sigma_{\mathfrak{q}^{-1}(g^{-1}(y))}$ in the structure group
quotient. -/
noncomputable def essStepMinus {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    (g : ESSPerm X) (y : X) : ESSPerm X :=
  g * essSigmaHat ((CycleSet.sqEquiv X).symm (g.1⁻¹ y))

private lemma essStepPlus_comm {X : Type*} [CycleSet X] (g : ESSPerm X) (y₁ y₂ : X) :
    essStepPlus (essStepPlus g y₁) y₂ = essStepPlus (essStepPlus g y₂) y₁ := by
  dsimp only [essStepPlus]
  have h1 : (g * (essSigmaHat (g.1⁻¹ y₁))⁻¹).1⁻¹ y₂ = CycleSet.sigma (g.1⁻¹ y₁) (g.1⁻¹ y₂) := rfl
  have h2 : (g * (essSigmaHat (g.1⁻¹ y₂))⁻¹).1⁻¹ y₁ = CycleSet.sigma (g.1⁻¹ y₂) (g.1⁻¹ y₁) := rfl
  rw [h1, h2, mul_assoc, mul_assoc]
  exact congr_arg (g * ·) (Subtype.ext (CycleSet.inv_mul_inv (g.1⁻¹ y₁) (g.1⁻¹ y₂)))

private lemma essStepPlus_essStepMinus_comm {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    (g : ESSPerm X) (y₁ y₂ : X) :
    essStepMinus (essStepPlus g y₁) y₂ = essStepPlus (essStepMinus g y₂) y₁ := by
  dsimp only [essStepPlus, essStepMinus]
  set a : X := g.1⁻¹ y₁
  set b : X := (CycleSet.sqEquiv X).symm (g.1⁻¹ y₂)
  have hb : g.1⁻¹ y₂ = CycleSet.sqMap X b := ((CycleSet.sqEquiv X).apply_symm_apply _).symm
  have h1 : (CycleSet.sqEquiv X).symm ((g * (essSigmaHat a)⁻¹).1⁻¹ y₂) =
      CycleSet.sigma ((CycleSet.sigma b).symm a) b := by
    apply (CycleSet.sqEquiv X).injective
    rw [(CycleSet.sqEquiv X).apply_symm_apply]
    have hval : (g * (essSigmaHat a)⁻¹).1⁻¹ y₂ = CycleSet.sigma a (g.1⁻¹ y₂) := rfl
    rw [hval, hb, CycleSet.sqEquiv_apply, ← CycleSet.sqMap_apply, CycleSet.sqMap_sigma_symm_self]
  have h2 : (g * essSigmaHat b).1⁻¹ y₁ = (CycleSet.sigma b).symm a := rfl
  rw [h1, h2, mul_assoc, mul_assoc]
  congr 1
  set c : X := (CycleSet.sigma b).symm a
  have ha : a = CycleSet.sigma b c := ((CycleSet.sigma b).apply_symm_apply a).symm
  rw [ha]
  apply mul_left_cancel (a := essSigmaHat (CycleSet.sigma b c))
  apply mul_right_cancel (b := essSigmaHat c)
  simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
  exact Subtype.ext (CycleSet.sigma_mul_sigma c b)

private lemma essStepMinus_comm {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    (g : ESSPerm X) (y₁ y₂ : X) :
    essStepMinus (essStepMinus g y₁) y₂ = essStepMinus (essStepMinus g y₂) y₁ := by
  dsimp only [essStepMinus]
  set a : X := (CycleSet.sqEquiv X).symm (g.1⁻¹ y₁)
  set b : X := (CycleSet.sqEquiv X).symm (g.1⁻¹ y₂)
  have ha : g.1⁻¹ y₁ = CycleSet.sqMap X a := ((CycleSet.sqEquiv X).apply_symm_apply _).symm
  have hb : g.1⁻¹ y₂ = CycleSet.sqMap X b := ((CycleSet.sqEquiv X).apply_symm_apply _).symm
  have h1 : (g * essSigmaHat a).1⁻¹ y₂ = (CycleSet.sigma a).symm (CycleSet.sqMap X b) := by
    rw [← hb]; rfl
  have h2 : (g * essSigmaHat b).1⁻¹ y₁ = (CycleSet.sigma b).symm (CycleSet.sqMap X a) := by
    rw [← ha]; rfl
  rw [h1, h2, mul_assoc, mul_assoc]
  congr 1
  set u : X := (CycleSet.sqEquiv X).symm ((CycleSet.sigma a).symm (CycleSet.sqMap X b))
  set v : X := (CycleSet.sqEquiv X).symm ((CycleSet.sigma b).symm (CycleSet.sqMap X a))
  set w : X := (CycleSet.sigma u).symm a
  have huw : CycleSet.sigma u w = a := (CycleSet.sigma u).apply_symm_apply a
  have hu : CycleSet.sqMap X u = (CycleSet.sigma a).symm (CycleSet.sqMap X b) :=
    (CycleSet.sqEquiv X).apply_symm_apply _
  have hwu : CycleSet.sigma w u = b :=
    CycleSet.IsNondegenerate.bijective_sqMap.1
      (by rw [CycleSet.sqMap_sigma, huw, hu, Equiv.apply_symm_apply])
  have hwv : w = v := by
    apply (CycleSet.sqEquiv X).injective
    rw [(CycleSet.sqEquiv X).apply_symm_apply]
    apply (CycleSet.sigma b).injective
    rw [Equiv.apply_symm_apply, ← hwu, CycleSet.sqEquiv_apply, ← CycleSet.sqMap_apply,
      ← CycleSet.sqMap_sigma, huw]
  rw [← hwv]
  have hinv := CycleSet.inv_mul_inv u w
  rw [huw, hwu] at hinv
  have heq : (CycleSet.sigma a * CycleSet.sigma u)⁻¹ = (CycleSet.sigma b * CycleSet.sigma w)⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, hinv]
  exact Subtype.ext (inv_inj.mp heq)

/-- Bounded-fuel recursion evaluating the structure-group projection on $f : X \to \mathbb{Z}$. -/
noncomputable def essPhiAux {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] : ℕ → (X → ℤ) → ESSPerm X
  | 0, _ => 1
  | n + 1, f =>
    if hpos : ∃ y : X, 0 < f y then
      essStepPlus (essPhiAux n (f - essUnit (Classical.choose hpos))) (Classical.choose hpos)
    else if hneg : ∃ y : X, f y < 0 then
      essStepMinus (essPhiAux n (f + essUnit (Classical.choose hneg))) (Classical.choose hneg)
    else 1

private lemma essPhiAux_spec {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (n : ℕ) :
    (∀ f : X → ℤ, essWeight f ≤ n → essPhiAux n f = essPhiAux (essWeight f) f) ∧
    (∀ (f : X → ℤ) (y : X), essWeight f < n → 0 ≤ f y →
      essPhiAux n (f + essUnit y) = essStepPlus (essPhiAux (essWeight f) f) y) ∧
    (∀ (f : X → ℤ) (y : X), essWeight f < n → f y ≤ 0 →
      essPhiAux n (f - essUnit y) = essStepMinus (essPhiAux (essWeight f) f) y) := by
  induction n with
  | zero =>
    exact ⟨fun f hf ↦ by rw [Nat.eq_zero_of_le_zero hf],
      fun _ _ h _ ↦ absurd h (Nat.not_lt_zero _), fun _ _ h _ ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ih_eq, ih_plus, ih_minus⟩ := ih
    have hplus : ∀ (f : X → ℤ) (y : X), essWeight f < n + 1 → 0 ≤ f y →
        essPhiAux (n + 1) (f + essUnit y) = essStepPlus (essPhiAux (essWeight f) f) y := by
      intro f y hlt hy
      have hpos : ∃ z : X, 0 < (f + essUnit y) z :=
        ⟨y, by simp only [Pi.add_apply, essUnit, Pi.single_eq_same]; omega⟩
      dsimp only [essPhiAux]
      rw [dite_eq_left_of_eq_true (eq_true hpos)]
      set y₁ := Classical.choose hpos
      have hy₁ : 0 < (f + essUnit y) y₁ := Classical.choose_spec hpos
      by_cases hyy₁ : y₁ = y
      · rw [hyy₁, add_sub_cancel_right, ih_eq f (Nat.lt_succ_iff.mp hlt)]
      · have hfy₁ : 0 < f y₁ := by
          simp only [Pi.add_apply, essUnit, Pi.single_eq_of_ne hyy₁, add_zero] at hy₁
          exact hy₁
        let f₀ : X → ℤ := f - essUnit y₁
        have hf_eq : f = f₀ + essUnit y₁ := (sub_add_cancel f _).symm
        have h0y₁ : 0 ≤ f₀ y₁ := by simp only [f₀, Pi.sub_apply, essUnit, Pi.single_eq_same]; omega
        have h0y : 0 ≤ f₀ y := by
          simp only [f₀, Pi.sub_apply, essUnit, Pi.single_eq_of_ne (Ne.symm hyy₁), sub_zero]
          exact hy
        have hw₀ : essWeight f₀ + 1 = essWeight f := by
          rw [hf_eq, essWeight_add_unit_of_nonneg h0y₁]
        have hsub : f + essUnit y - essUnit y₁ = f₀ + essUnit y := by
          ext z; simp only [f₀, Pi.add_apply, Pi.sub_apply]; ring
        have hstep1 :
            essPhiAux n (f₀ + essUnit y₁) = essStepPlus (essPhiAux (essWeight f₀) f₀) y₁ :=
          ih_plus f₀ y₁ (by omega) h0y₁
        rw [hsub, ih_plus f₀ y (by omega) h0y, essStepPlus_comm, ← hstep1, ← hf_eq,
          ih_eq f (Nat.lt_succ_iff.mp hlt)]
    have hminus : ∀ (f : X → ℤ) (y : X), essWeight f < n + 1 → f y ≤ 0 →
        essPhiAux (n + 1) (f - essUnit y) = essStepMinus (essPhiAux (essWeight f) f) y := by
      intro f y hlt hy
      dsimp only [essPhiAux]
      by_cases hpos : ∃ z : X, 0 < (f - essUnit y) z
      · rw [dite_eq_left_of_eq_true (eq_true hpos)]
        set y₁ := Classical.choose hpos
        have hy₁ : 0 < (f - essUnit y) y₁ := Classical.choose_spec hpos
        have hyy₁ : y₁ ≠ y := fun h ↦ by
          rw [h] at hy₁; simp only [Pi.sub_apply, essUnit, Pi.single_eq_same] at hy₁; omega
        have hfy₁ : 0 < f y₁ := by
          simp only [Pi.sub_apply, essUnit, Pi.single_eq_of_ne hyy₁, sub_zero] at hy₁
          exact hy₁
        let f₀ : X → ℤ := f - essUnit y₁
        have hf_eq : f = f₀ + essUnit y₁ := (sub_add_cancel f _).symm
        have h0y₁ : 0 ≤ f₀ y₁ := by simp only [f₀, Pi.sub_apply, essUnit, Pi.single_eq_same]; omega
        have h0y : f₀ y ≤ 0 := by
          simp only [f₀, Pi.sub_apply, essUnit, Pi.single_eq_of_ne (Ne.symm hyy₁), sub_zero]
          exact hy
        have hw₀ : essWeight f₀ + 1 = essWeight f := by
          rw [hf_eq, essWeight_add_unit_of_nonneg h0y₁]
        have hsub : f - essUnit y - essUnit y₁ = f₀ - essUnit y := by
          ext z; simp only [f₀, Pi.sub_apply]; ring
        have hstep1 :
            essPhiAux n (f₀ + essUnit y₁) = essStepPlus (essPhiAux (essWeight f₀) f₀) y₁ :=
          ih_plus f₀ y₁ (by omega) h0y₁
        rw [hsub, ih_minus f₀ y (by omega) h0y, ← essStepPlus_essStepMinus_comm, ← hstep1, ← hf_eq,
          ih_eq f (Nat.lt_succ_iff.mp hlt)]
      · have hneg : ∃ z : X, (f - essUnit y) z < 0 :=
          ⟨y, by simp only [Pi.sub_apply, essUnit, Pi.single_eq_same]; omega⟩
        rw [dite_eq_right_of_eq_false (eq_false hpos), dite_eq_left_of_eq_true (eq_true hneg)]
        set y₁ := Classical.choose hneg
        have hy₁ : (f - essUnit y) y₁ < 0 := Classical.choose_spec hneg
        by_cases hyy₁ : y₁ = y
        · rw [hyy₁, sub_add_cancel, ih_eq f (Nat.lt_succ_iff.mp hlt)]
        · have hfy₁ : f y₁ < 0 := by
            simp only [Pi.sub_apply, essUnit, Pi.single_eq_of_ne hyy₁, sub_zero] at hy₁
            exact hy₁
          let f₀ : X → ℤ := f + essUnit y₁
          have hf_eq : f = f₀ - essUnit y₁ := (add_sub_cancel_right f _).symm
          have h0y₁ : f₀ y₁ ≤ 0 := by
            simp only [f₀, Pi.add_apply, essUnit, Pi.single_eq_same]; omega
          have h0y : f₀ y ≤ 0 := by
            simp only [f₀, Pi.add_apply, essUnit, Pi.single_eq_of_ne (Ne.symm hyy₁), add_zero]
            exact hy
          have hw₀ : essWeight f₀ + 1 = essWeight f := by
            rw [hf_eq, essWeight_sub_unit_of_nonpos h0y₁]
          have hadd : f - essUnit y + essUnit y₁ = f₀ - essUnit y := by
            ext z; simp only [f₀, Pi.add_apply, Pi.sub_apply]; ring
          have hstep1 :
              essPhiAux n (f₀ - essUnit y₁) = essStepMinus (essPhiAux (essWeight f₀) f₀) y₁ :=
            ih_minus f₀ y₁ (by omega) h0y₁
          rw [hadd, ih_minus f₀ y (by omega) h0y, essStepMinus_comm, ← hstep1, ← hf_eq,
            ih_eq f (Nat.lt_succ_iff.mp hlt)]
    refine ⟨fun f hf ↦ ?_, hplus, hminus⟩
    by_cases hzero : f = 0
    · rw [hzero, (essWeight_eq_zero_iff (0 : X → ℤ)).mpr rfl]; dsimp only [essPhiAux]; simp
    · obtain ⟨y, hy⟩ : ∃ y : X, f y ≠ 0 := by
        by_contra hall; push Not at hall; exact hzero (funext hall)
      by_cases hlt : essWeight f < n + 1
      · rcases lt_trichotomy (f y) 0 with hlt0 | heq0 | hgt0
        · let f₀ : X → ℤ := f + essUnit y
          have hf_eq : f = f₀ - essUnit y := (add_sub_cancel_right f _).symm
          have h0y : f₀ y ≤ 0 := by simp only [f₀, Pi.add_apply, essUnit, Pi.single_eq_same]; omega
          have hw : essWeight f = essWeight f₀ + 1 := by
            rw [hf_eq, essWeight_sub_unit_of_nonpos h0y]
          have hstep1 : essPhiAux (n + 1) f = essStepMinus (essPhiAux (essWeight f₀) f₀) y := by
            conv_lhs => rw [hf_eq]
            exact hminus f₀ y (by omega) h0y
          have hstep2 :
              essPhiAux (essWeight f) f = essStepMinus (essPhiAux (essWeight f₀) f₀) y := by
            rw [← ih_eq f (Nat.lt_succ_iff.mp hlt), hf_eq]
            exact ih_minus f₀ y (by omega) h0y
          exact hstep1.trans hstep2.symm
        · exact absurd heq0 hy
        · let f₀ : X → ℤ := f - essUnit y
          have hf_eq : f = f₀ + essUnit y := (sub_add_cancel f _).symm
          have h0y : 0 ≤ f₀ y := by simp only [f₀, Pi.sub_apply, essUnit, Pi.single_eq_same]; omega
          have hw : essWeight f = essWeight f₀ + 1 := by
            rw [hf_eq, essWeight_add_unit_of_nonneg h0y]
          have hstep1 : essPhiAux (n + 1) f = essStepPlus (essPhiAux (essWeight f₀) f₀) y := by
            conv_lhs => rw [hf_eq]
            exact hplus f₀ y (by omega) h0y
          have hstep2 :
              essPhiAux (essWeight f) f = essStepPlus (essPhiAux (essWeight f₀) f₀) y := by
            rw [← ih_eq f (Nat.lt_succ_iff.mp hlt), hf_eq]
            exact ih_plus f₀ y (by omega) h0y
          exact hstep1.trans hstep2.symm
      · have heq_w : n + 1 = essWeight f := by omega
        rw [heq_w]

/-- Structure group projection $\Phi : (X \to \mathbb{Z}) \to \mathcal{G}(X)$ mapping a free
abelian word $f$ to its image in the permutation group of $X$. -/
noncomputable def essPhi {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) : ESSPerm X :=
  essPhiAux (essWeight f) f

/-- The structure group projection sends $0 : X \to \mathbb{Z}$ to $1 \in \mathcal{G}(X)$. -/
theorem essPhi_zero {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] : essPhi (0 : X → ℤ) = 1 := by
  dsimp only [essPhi]; rw [(essWeight_eq_zero_iff (0 : X → ℤ)).mpr rfl]; rfl

private lemma essPhi_add_unit_of_nonneg {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] {f : X → ℤ} {y : X} (hy : 0 ≤ f y) :
    essPhi (f + essUnit y) = essStepPlus (essPhi f) y := by
  dsimp only [essPhi]; rw [essWeight_add_unit_of_nonneg hy]
  exact (essPhiAux_spec (essWeight f + 1)).2.1 f y (Nat.lt_succ_self _) hy

private lemma essPhi_sub_unit_of_nonpos {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] {f : X → ℤ} {y : X} (hy : f y ≤ 0) :
    essPhi (f - essUnit y) = essStepMinus (essPhi f) y := by
  dsimp only [essPhi]; rw [essWeight_sub_unit_of_nonpos hy]
  exact (essPhiAux_spec (essWeight f + 1)).2.2 f y (Nat.lt_succ_self _) hy

private lemma essPhi_add_unit {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) (y : X) :
    essPhi (f + essUnit y) = essStepPlus (essPhi f) y := by
  by_cases hy : 0 ≤ f y
  · exact essPhi_add_unit_of_nonneg hy
  · push Not at hy
    let f' : X → ℤ := f + essUnit y
    have hfy' : f' y ≤ 0 := by simp only [f', Pi.add_apply, essUnit, Pi.single_eq_same]; omega
    have hstep := essPhi_sub_unit_of_nonpos hfy'
    rw [add_sub_cancel_right] at hstep; rw [hstep]; dsimp only [essStepMinus, essStepPlus]
    set x : X := (CycleSet.sqEquiv X).symm ((essPhi f').1⁻¹ y)
    have hx : (essPhi f').1⁻¹ y = CycleSet.sigma x x :=
      ((CycleSet.sqEquiv X).apply_symm_apply _).symm
    have hinv : (essPhi f' * essSigmaHat x).1⁻¹ y = x := by
      simp only [mul_inv_rev, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, hx]
      exact (CycleSet.sigma x).symm_apply_apply x
    rw [hinv, mul_assoc, mul_inv_cancel, mul_one]

private lemma essPhi_sub_unit {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) (y : X) :
    essPhi (f - essUnit y) = essStepMinus (essPhi f) y := by
  by_cases hy : f y ≤ 0
  · exact essPhi_sub_unit_of_nonpos hy
  · push Not at hy
    let f' : X → ℤ := f - essUnit y
    have hfy' : 0 ≤ f' y := by simp only [f', Pi.sub_apply, essUnit, Pi.single_eq_same]; omega
    have hstep := essPhi_add_unit_of_nonneg hfy'
    rw [sub_add_cancel] at hstep; dsimp only [essStepPlus] at hstep
    set x : X := (essPhi f').1⁻¹ y
    have hinv : (essPhi f).1⁻¹ y = CycleSet.sqEquiv X x := by
      rw [hstep]; simp only [mul_inv_rev, Subgroup.coe_mul, Equiv.Perm.coe_mul,
        Function.comp_apply, CycleSet.sqEquiv_apply]; rfl
    have hsq : (CycleSet.sqEquiv X).symm ((essPhi f).1⁻¹ y) = x := by
      rw [hinv, (CycleSet.sqEquiv X).symm_apply_apply]
    dsimp only [essStepMinus]; rw [hsq, hstep, mul_assoc, inv_mul_cancel, mul_one]

private lemma essPhi_mul_essGen {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) (x : X) :
    (⟨Multiplicative.ofAdd f, essPhi f⟩ : ESSSemi X) * essGen x =
      ⟨Multiplicative.ofAdd (f + essRhoAdd (essPhi f) (essUnit x)),
        essPhi (f + essRhoAdd (essPhi f) (essUnit x))⟩ := by
  dsimp only [essGen]; rw [essSemi_mul, essRhoAdd_unit, essPhi_add_unit]; dsimp only [essStepPlus]
  have hinv : (essPhi f).1⁻¹ ((essPhi f).1 x) = x := (essPhi f).1.symm_apply_apply x
  rw [hinv]

private lemma essPhi_mul_essGen_inv {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) (x : X) :
    (⟨Multiplicative.ofAdd f, essPhi f⟩ : ESSSemi X) * (essGen x)⁻¹ =
      ⟨Multiplicative.ofAdd (f - essRhoAdd (essPhi f) (essUnit (CycleSet.sqEquiv X x))),
        essPhi (f - essRhoAdd (essPhi f) (essUnit (CycleSet.sqEquiv X x)))⟩ := by
  rw [essGen_inv, essSemi_mul]
  have hneg : essRhoAdd (essPhi f) (-essUnit (CycleSet.sqEquiv X x)) =
      -essRhoAdd (essPhi f) (essUnit (CycleSet.sqEquiv X x)) := rfl
  rw [hneg, ← sub_eq_add_neg, essRhoAdd_unit, essPhi_sub_unit]; dsimp only [essStepMinus]
  have hinv : (essPhi f).1⁻¹ ((essPhi f).1 (CycleSet.sqEquiv X x)) = CycleSet.sqEquiv X x :=
    (essPhi f).1.symm_apply_apply _
  rw [hinv, (CycleSet.sqEquiv X).symm_apply_apply]

private lemma mem_essSubgroup_essPhi {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) :
    (⟨Multiplicative.ofAdd f, essPhi f⟩ : ESSSemi X) ∈ essSubgroup X := by
  suffices h : ∀ n : ℕ, ∀ g : X → ℤ, essWeight g = n →
      (⟨Multiplicative.ofAdd g, essPhi g⟩ : ESSSemi X) ∈ essSubgroup X from h _ f rfl
  intro n; induction n with
  | zero =>
    intro g hg; rw [(essWeight_eq_zero_iff g).mp hg, essPhi_zero]; exact (essSubgroup X).one_mem
  | succ n ih =>
    intro g hg
    have hne : g ≠ 0 := fun h0 ↦ by rw [h0, (essWeight_eq_zero_iff 0).mpr rfl] at hg; omega
    obtain ⟨y, hy⟩ : ∃ y : X, g y ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases lt_trichotomy (g y) 0 with hlt0 | heq0 | hgt0
    · let g₀ : X → ℤ := g + essUnit y
      have hg_eq : g = g₀ - essUnit y := (add_sub_cancel_right g _).symm
      have h0y : g₀ y ≤ 0 := by simp only [g₀, Pi.add_apply, essUnit, Pi.single_eq_same]; omega
      have hw : essWeight g₀ = n := by
        have hw' := essWeight_sub_unit_of_nonpos h0y; rw [← hg_eq, hg] at hw'; omega
      let x : X := (CycleSet.sqEquiv X).symm ((essPhi g₀).1⁻¹ y)
      have hsingle : essRhoAdd (essPhi g₀) (essUnit (CycleSet.sqEquiv X x)) = essUnit y := by
        rw [essRhoAdd_unit, (CycleSet.sqEquiv X).apply_symm_apply]
        exact congr_arg essUnit ((essPhi g₀).1.apply_symm_apply y)
      have hprod := essPhi_mul_essGen_inv g₀ x; rw [hsingle, ← hg_eq] at hprod; rw [← hprod]
      exact (essSubgroup X).mul_mem (ih g₀ hw)
        ((essSubgroup X).inv_mem (Subgroup.subset_closure ⟨x, rfl⟩))
    · exact absurd heq0 hy
    · let g₀ : X → ℤ := g - essUnit y
      have hg_eq : g = g₀ + essUnit y := (sub_add_cancel g _).symm
      have h0y : 0 ≤ g₀ y := by simp only [g₀, Pi.sub_apply, essUnit, Pi.single_eq_same]; omega
      have hw : essWeight g₀ = n := by
        have hw' := essWeight_add_unit_of_nonneg h0y; rw [← hg_eq, hg] at hw'; omega
      let x : X := (essPhi g₀).1⁻¹ y
      have hsingle : essRhoAdd (essPhi g₀) (essUnit x) = essUnit y := by
        rw [essRhoAdd_unit]; exact congr_arg essUnit ((essPhi g₀).1.apply_symm_apply y)
      have hprod := essPhi_mul_essGen g₀ x; rw [hsingle, ← hg_eq] at hprod; rw [← hprod]
      exact (essSubgroup X).mul_mem (ih g₀ hw) (Subgroup.subset_closure ⟨x, rfl⟩)

private lemma right_eq_essPhi_of_mem_essSubgroup {X : Type*} [CycleSet X]
    [CycleSet.IsNondegenerate X] [Fintype X] [DecidableEq X] {γ : ESSSemi X}
    (hγ : γ ∈ essSubgroup X) : γ.right = essPhi (Multiplicative.toAdd γ.left) := by
  have hact : ∀ δ ∈ essSubgroup X,
      (∀ γ₀ : ESSSemi X, γ₀.right = essPhi (Multiplicative.toAdd γ₀.left) →
        (γ₀ * δ).right = essPhi (Multiplicative.toAdd (γ₀ * δ).left)) ∧
      (∀ γ₀ : ESSSemi X, γ₀.right = essPhi (Multiplicative.toAdd γ₀.left) →
        (γ₀ * δ⁻¹).right = essPhi (Multiplicative.toAdd (γ₀ * δ⁻¹).left)) := by
    intro δ hδ; refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hδ
    · rintro _ ⟨x, rfl⟩; refine ⟨fun γ₀ hγ₀ ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
      · have hγ₀_eq : γ₀ = ⟨Multiplicative.ofAdd (Multiplicative.toAdd γ₀.left),
            essPhi (Multiplicative.toAdd γ₀.left)⟩ := SemidirectProduct.ext rfl hγ₀
        rw [hγ₀_eq, essPhi_mul_essGen]; rfl
      · have hγ₀_eq : γ₀ = ⟨Multiplicative.ofAdd (Multiplicative.toAdd γ₀.left),
            essPhi (Multiplicative.toAdd γ₀.left)⟩ := SemidirectProduct.ext rfl hγ₀
        rw [hγ₀_eq, essPhi_mul_essGen_inv]; rfl
    · exact ⟨fun γ₀ hγ₀ ↦ by rwa [mul_one], fun γ₀ hγ₀ ↦ by rwa [inv_one, mul_one]⟩
    · intro δ₁ δ₂ _ _ ih₁ ih₂
      exact ⟨fun γ₀ hγ₀ ↦ by rw [← mul_assoc]; exact ih₂.1 _ (ih₁.1 _ hγ₀),
        fun γ₀ hγ₀ ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ih₁.2 _ (ih₂.2 _ hγ₀)⟩
    · intro δ₁ _ ih₁; exact ⟨ih₁.2, fun γ₀ hγ₀ ↦ by rw [inv_inv]; exact ih₁.1 _ hγ₀⟩
  simpa only [one_mul] using (hact γ hγ).1 1 essPhi_zero.symm

/-- Cocycle multiplication identity $\Phi(f_1 + \Phi(f_1) \cdot f_2) = \Phi(f_1)\Phi(f_2)$. -/
theorem essPhi_add_essRhoAdd {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f₁ f₂ : X → ℤ) :
    essPhi (f₁ + essRhoAdd (essPhi f₁) f₂) = essPhi f₁ * essPhi f₂ :=
  (right_eq_essPhi_of_mem_essSubgroup
    ((essSubgroup X).mul_mem (mem_essSubgroup_essPhi f₁) (mem_essSubgroup_essPhi f₂))).symm

/-- Surjectivity of $\Phi : (X \to \mathbb{Z}) \to \mathcal{G}(X)$. -/
theorem essPhi_surjective {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] : Function.Surjective (essPhi (X := X)) := by
  intro g
  have hgen : ∀ k : Equiv.Perm X, k ∈ Subgroup.closure (Set.range CycleSet.sigma) →
      ∃ γ ∈ essSubgroup X, (SemidirectProduct.rightHom γ).1 = k := by
    intro k hk
    refine Subgroup.closure_induction ?_ ⟨1, (essSubgroup X).one_mem, rfl⟩ ?_ ?_ hk
    · rintro _ ⟨x, rfl⟩
      refine ⟨(essGen x)⁻¹, (essSubgroup X).inv_mem (Subgroup.subset_closure ⟨x, rfl⟩), ?_⟩
      dsimp only [essGen]
      rw [essSemi_inv, inv_inv]
      rfl
    · rintro _ _ _ _ ⟨γ₁, hγ₁, h1⟩ ⟨γ₂, hγ₂, h2⟩
      refine ⟨γ₁ * γ₂, (essSubgroup X).mul_mem hγ₁ hγ₂, ?_⟩
      exact congr_arg₂ (· * ·) h1 h2
    · rintro _ _ ⟨γ₁, hγ₁, h1⟩
      refine ⟨γ₁⁻¹, (essSubgroup X).inv_mem hγ₁, ?_⟩
      exact congr_arg Inv.inv h1
  obtain ⟨γ, hγ, hγg⟩ := hgen g.1 g.2
  exact ⟨Multiplicative.toAdd γ.left,
    (right_eq_essPhi_of_mem_essSubgroup hγ).symm.trans (Subtype.ext hγg)⟩

/-- Congruence of $\Phi$ under pointwise addition in $X \to \mathbb{Z}$. -/
theorem essPhi_add_congr {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] {f₁ f₁' f₂ f₂' : X → ℤ}
    (h1 : essPhi f₁ = essPhi f₁') (h2 : essPhi f₂ = essPhi f₂') :
    essPhi (f₁ + f₂) = essPhi (f₁' + f₂') := by
  have hinv1 : (⟨Multiplicative.ofAdd f₁, essPhi f₁⟩ : ESSSemi X)⁻¹ =
      ⟨Multiplicative.ofAdd (essRhoAdd (essPhi f₁)⁻¹ (-f₁)), (essPhi f₁)⁻¹⟩ := rfl
  have hker1 : (⟨Multiplicative.ofAdd (f₁' - f₁), 1⟩ : ESSSemi X) ∈ essSubgroup X := by
    have hm := (essSubgroup X).mul_mem (mem_essSubgroup_essPhi f₁')
      ((essSubgroup X).inv_mem (mem_essSubgroup_essPhi f₁))
    rw [hinv1, essSemi_mul, h1, mul_inv_cancel] at hm
    convert hm using 3
    ext y
    dsimp only [Pi.add_apply, essRhoAdd]
    rw [Subgroup.coe_inv, inv_inv, Equiv.Perm.inv_def, (essPhi f₁').1.apply_symm_apply,
      sub_eq_add_neg]
    rfl
  have hinv2 : (⟨Multiplicative.ofAdd f₂, essPhi f₂⟩ : ESSSemi X)⁻¹ =
      ⟨Multiplicative.ofAdd (essRhoAdd (essPhi f₂)⁻¹ (-f₂)), (essPhi f₂)⁻¹⟩ := rfl
  have hker2 : (⟨Multiplicative.ofAdd (f₂' - f₂), 1⟩ : ESSSemi X) ∈ essSubgroup X := by
    have hm := (essSubgroup X).mul_mem (mem_essSubgroup_essPhi f₂')
      ((essSubgroup X).inv_mem (mem_essSubgroup_essPhi f₂))
    rw [hinv2, essSemi_mul, h2, mul_inv_cancel] at hm
    convert hm using 3
    ext y
    dsimp only [Pi.add_apply, essRhoAdd]
    rw [Subgroup.coe_inv, inv_inv, Equiv.Perm.inv_def, (essPhi f₂').1.apply_symm_apply,
      sub_eq_add_neg]
    rfl
  have hm := (essSubgroup X).mul_mem ((essSubgroup X).mul_mem hker1 hker2)
    (mem_essSubgroup_essPhi (f₁ + f₂))
  rw [essSemi_mul, essSemi_mul, one_mul, one_mul] at hm
  have hright := right_eq_essPhi_of_mem_essSubgroup hm
  change essPhi (f₁ + f₂) = essPhi (((f₁' - f₁) + (f₂' - f₂)) + (f₁ + f₂)) at hright
  have hsum : ((f₁' - f₁) + (f₂' - f₂)) + (f₁ + f₂) = f₁' + f₂' := by
    ext y; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rwa [hsum] at hright

/-- Compatibility of $\Phi$ with negation of chosen preimages. -/
theorem essPhi_neg_essPhi {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f : X → ℤ) :
    essPhi (-Classical.choose (essPhi_surjective (essPhi f))) = essPhi (-f) := by
  have h := essPhi_add_congr (Classical.choose_spec (essPhi_surjective (essPhi f)))
    (rfl : essPhi (-f) = essPhi (-f))
  rw [add_neg_cancel, essPhi_zero] at h
  have h0 := essPhi_add_congr
    (rfl : essPhi (-Classical.choose (essPhi_surjective (essPhi f))) =
      essPhi (-Classical.choose (essPhi_surjective (essPhi f))))
    (h.trans essPhi_zero.symm)
  rw [neg_add_cancel_left, add_zero] at h0
  exact h0.symm

/-- Rump's **permutation left brace** on the permutation group $\mathcal{G}(X)$ of a finite
non-degenerate cycle set $X$, whose multiplicative group is the subgroup multiplication in
$\mathrm{Sym}(X)$ and whose additive operation is induced by the structure group quotient. -/
@[instance_reducible]
noncomputable def permBrace (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] : LeftBrace (CycleSet.permGroup X) :=
  let addFn : CycleSet.permGroup X → CycleSet.permGroup X → CycleSet.permGroup X := fun g h ↦
    essPhi (Classical.choose (essPhi_surjective g) + Classical.choose (essPhi_surjective h))
  let negFn : CycleSet.permGroup X → CycleSet.permGroup X := fun g ↦
    essPhi (-Classical.choose (essPhi_surjective g))
  have hadd_essPhi : ∀ f₁ f₂ : X → ℤ, addFn (essPhi f₁) (essPhi f₂) = essPhi (f₁ + f₂) :=
    fun f₁ f₂ ↦ essPhi_add_congr (Classical.choose_spec (essPhi_surjective (essPhi f₁)))
      (Classical.choose_spec (essPhi_surjective (essPhi f₂)))
  have hneg_essPhi : ∀ f : X → ℤ, negFn (essPhi f) = essPhi (-f) := essPhi_neg_essPhi
  { add := addFn
    add_assoc := fun g h k ↦ by
      obtain ⟨f₁, rfl⟩ := essPhi_surjective g
      obtain ⟨f₂, rfl⟩ := essPhi_surjective h
      obtain ⟨f₃, rfl⟩ := essPhi_surjective k
      change addFn (addFn (essPhi f₁) (essPhi f₂)) (essPhi f₃) =
        addFn (essPhi f₁) (addFn (essPhi f₂) (essPhi f₃))
      simp only [hadd_essPhi, add_assoc]
    zero := (1 : CycleSet.permGroup X)
    zero_add := fun g ↦ by
      obtain ⟨f, rfl⟩ := essPhi_surjective g
      change addFn 1 (essPhi f) = essPhi f
      rw [← essPhi_zero, hadd_essPhi, zero_add]
    add_zero := fun g ↦ by
      obtain ⟨f, rfl⟩ := essPhi_surjective g
      change addFn (essPhi f) 1 = essPhi f
      rw [← essPhi_zero, hadd_essPhi, add_zero]
    neg := negFn
    neg_add_cancel := fun g ↦ by
      obtain ⟨f, rfl⟩ := essPhi_surjective g
      change addFn (negFn (essPhi f)) (essPhi f) = 1
      rw [hneg_essPhi, hadd_essPhi, neg_add_cancel, essPhi_zero]
    nsmul := @nsmulRec _ ⟨(1 : CycleSet.permGroup X)⟩ ⟨addFn⟩
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul := @zsmulRec _ ⟨(1 : CycleSet.permGroup X)⟩ ⟨addFn⟩ ⟨negFn⟩
      (@nsmulRec _ ⟨(1 : CycleSet.permGroup X)⟩ ⟨addFn⟩)
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    add_comm := fun g h ↦ by
      obtain ⟨f₁, rfl⟩ := essPhi_surjective g
      obtain ⟨f₂, rfl⟩ := essPhi_surjective h
      change addFn (essPhi f₁) (essPhi f₂) = addFn (essPhi f₂) (essPhi f₁)
      simp only [hadd_essPhi, add_comm]
    toGroup := inferInstance
    mul_add_add_self := fun g h k ↦ by
      obtain ⟨f₁, rfl⟩ := essPhi_surjective g
      obtain ⟨f₂, rfl⟩ := essPhi_surjective h
      obtain ⟨f₃, rfl⟩ := essPhi_surjective k
      change addFn (essPhi f₁ * addFn (essPhi f₂) (essPhi f₃)) (essPhi f₁) =
        addFn (essPhi f₁ * essPhi f₂) (essPhi f₁ * essPhi f₃)
      rw [hadd_essPhi, ← essPhi_add_essRhoAdd, hadd_essPhi,
        ← essPhi_add_essRhoAdd, ← essPhi_add_essRhoAdd, hadd_essPhi]
      congr 1
      ext y
      change (f₁ y + essRhoAdd (essPhi f₁) (f₂ + f₃) y) + f₁ y =
        (f₁ y + essRhoAdd (essPhi f₁) f₂ y) + (f₁ y + essRhoAdd (essPhi f₁) f₃ y)
      dsimp only [essRhoAdd, Pi.add_apply]
      ring }

/-- Multiplication in `permBrace X` coincides with subgroup multiplication in
`CycleSet.permGroup X`. -/
theorem permBrace_mul_eq {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (g h : CycleSet.permGroup X) :
    @Mul.mul (CycleSet.permGroup X) (permBrace X).toMul g h = g * h :=
  Subtype.ext rfl

private lemma essPhi_essUnit {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (x : X) :
    essPhi (essUnit x) = (essSigmaHat x)⁻¹ := by
  have hstep := essPhi_add_unit_of_nonneg (f := (0 : X → ℤ)) (y := x) (le_refl 0)
  rw [zero_add, essPhi_zero] at hstep
  rw [hstep]
  dsimp only [essStepPlus]
  rw [one_mul]
  rfl

private lemma permBrace_lambdaFun_essPhi {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (f₁ f₂ : X → ℤ) :
    @LeftBrace.lambdaFun (CycleSet.permGroup X) (permBrace X) (essPhi f₁) (essPhi f₂) =
      essPhi (essRhoAdd (essPhi f₁) f₂) := by
  let addFn : CycleSet.permGroup X → CycleSet.permGroup X → CycleSet.permGroup X := fun g h ↦
    essPhi (Classical.choose (essPhi_surjective (X := X) g) +
      Classical.choose (essPhi_surjective (X := X) h))
  let negFn : CycleSet.permGroup X → CycleSet.permGroup X := fun g ↦
    essPhi (-Classical.choose (essPhi_surjective (X := X) g))
  change addFn (negFn (essPhi f₁)) (essPhi f₁ * essPhi f₂) = essPhi (essRhoAdd (essPhi f₁) f₂)
  have hneg : negFn (essPhi f₁) = essPhi (-f₁) := essPhi_neg_essPhi f₁
  rw [hneg, ← essPhi_add_essRhoAdd]
  exact (essPhi_add_congr (Classical.choose_spec (essPhi_surjective (X := X) (essPhi (-f₁))))
    (Classical.choose_spec (essPhi_surjective (X := X)
      (essPhi (f₁ + essRhoAdd (essPhi f₁) f₂))))).trans
    (congr_arg essPhi (neg_add_cancel_left f₁ (essRhoAdd (essPhi f₁) f₂)))

/-- On Rump's permutation brace `permBrace X`, $\lambda_g(\sigma_y^{-1}) = \sigma_{g(y)}^{-1}$. -/
theorem permBrace_lambdaFun_sigmaInv {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (g : CycleSet.permGroup X) (y : X) :
    @LeftBrace.lambdaFun (CycleSet.permGroup X) (permBrace X) g
      ⟨(CycleSet.sigma y)⁻¹, inv_mem (CycleSet.sigma_mem_permGroup y)⟩ =
      ⟨(CycleSet.sigma (g.1 y))⁻¹, inv_mem (CycleSet.sigma_mem_permGroup (g.1 y))⟩ := by
  obtain ⟨f, rfl⟩ := essPhi_surjective g
  have hy : (⟨(CycleSet.sigma y)⁻¹, inv_mem (CycleSet.sigma_mem_permGroup y)⟩ :
      CycleSet.permGroup X) = essPhi (essUnit y) := (essPhi_essUnit y).symm
  rw [hy, permBrace_lambdaFun_essPhi, essRhoAdd_unit, essPhi_essUnit]
  rfl

/-- Canonical cycle set homomorphism $x \mapsto \sigma_x^{-1}$ from a finite non-degenerate cycle
set $X$ into Rump's permutation brace `permBrace X`. -/
def permBrace_sigmaHom (X : Type*) [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] :
    @CycleSetHom X (CycleSet.permGroup X) _
      (@LeftBrace.instCycleSet (CycleSet.permGroup X) (permBrace X)) :=
  @CycleSetHom.mk X (CycleSet.permGroup X) _
    (@LeftBrace.instCycleSet (CycleSet.permGroup X) (permBrace X))
    (fun x ↦ ⟨(CycleSet.sigma x)⁻¹, inv_mem (CycleSet.sigma_mem_permGroup x)⟩)
    (fun x y ↦ by
      let _ := permBrace X
      change (⟨(CycleSet.sigma (CycleSet.sigma x y))⁻¹, _⟩ : CycleSet.permGroup X) =
        LeftBrace.lambdaFun (⟨(CycleSet.sigma x)⁻¹, _⟩ : CycleSet.permGroup X)⁻¹
          ⟨(CycleSet.sigma y)⁻¹, _⟩
      have hinv : (⟨(CycleSet.sigma x)⁻¹, inv_mem (CycleSet.sigma_mem_permGroup x)⟩ :
          CycleSet.permGroup X)⁻¹ = ⟨CycleSet.sigma x, CycleSet.sigma_mem_permGroup x⟩ :=
        Subtype.ext (inv_inv _)
      rw [hinv, permBrace_lambdaFun_sigmaInv])

private lemma permBrace_qSigma_sigmaInv {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (a : CycleSet.permGroup X) (y : X) :
    @QCycleSet.sigma (CycleSet.permGroup X)
      (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _ (permBrace X)))
      a (permBrace_sigmaHom X y) = permBrace_sigmaHom X (a.1⁻¹ y) := by
  let _ := permBrace X
  dsimp only [permBrace_sigmaHom]
  rw [← LeftBrace.toQCycleSet_eq_instQCycleSet]
  exact permBrace_lambdaFun_sigmaInv a⁻¹ y

private lemma permBrace_qDelta_sigmaInv {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (a : CycleSet.permGroup X) (y : X) :
    @QCycleSet.delta (CycleSet.permGroup X)
      (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _ (permBrace X)))
      (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _ (permBrace X)))
      a (permBrace_sigmaHom X y) = permBrace_sigmaHom X (a.1⁻¹ y) := by
  let instLB := permBrace X
  have hdel : @QCycleSet.delta (CycleSet.permGroup X)
        (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _ instLB))
        (@SkewLeftBrace.instIsRegular _ (@LeftBrace.toSkewLeftBrace _ instLB))
        a (permBrace_sigmaHom X y) =
      @QCycleSet.sigma (CycleSet.permGroup X)
        (@SkewLeftBrace.instQCycleSet _ (@LeftBrace.toSkewLeftBrace _ instLB))
        a (permBrace_sigmaHom X y) :=
    (@sub_eq_add_neg _ instLB.toAddCommGroup.toSubNegMonoid _ _).trans
      (@add_comm _ instLB.toAddCommGroup.toAddCommMagma _ _)
  exact hdel.trans (permBrace_qSigma_sigmaInv a y)

/-- When $X$ is irretractable, the canonical map `permBrace_sigmaHom X` into the permutation brace
is injective. -/
theorem injective_permBrace_sigmaHom {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X]
    (hirr : ∀ x y : X, CycleSet.sigma x = CycleSet.sigma y → x = y) :
    Function.Injective (permBrace_sigmaHom X) := by
  intro x y hxy
  have h1 : ((permBrace_sigmaHom X x).1) = ((permBrace_sigmaHom X y).1) :=
    congr_arg Subtype.val hxy
  dsimp only [permBrace_sigmaHom] at h1
  exact hirr x y (inv_inj.mp h1)

/-- For every finite indecomposable non-degenerate cycle set $X$, the image of
`permBrace_sigmaHom X` is a transitive cycle base of `permBrace X`. -/
theorem isTransitiveCycleBase_range_permBrace_sigmaHom {X : Type*} [CycleSet X]
    [CycleSet.IsNondegenerate X] [Fintype X] [DecidableEq X]
    (hX : CycleSet.IsIndecomposable X) :
    @IsTransitiveCycleBase (CycleSet.permGroup X) (@LeftBrace.toSkewLeftBrace _ (permBrace X))
      (Set.range (permBrace_sigmaHom X)) := by
  let instLB := permBrace X
  let _ : SkewLeftBrace (CycleSet.permGroup X) := @LeftBrace.toSkewLeftBrace _ instLB
  let GB := @QCycleSet.permGroup (CycleSet.permGroup X) (@SkewLeftBrace.instQCycleSet _ _)
    (@SkewLeftBrace.instIsRegular _ _)
  obtain ⟨x₀⟩ := hX.1
  let ι := permBrace_sigmaHom X
  have horb_sub : MulAction.orbit GB (ι x₀) ⊆ Set.range ι := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    suffices h : ∀ y : X, ∃ z : X, g (ι y) = ι z by
      obtain ⟨z, hz⟩ := h x₀; exact ⟨z, hz.symm⟩
    refine Subgroup.closure_induction ?_ (fun y ↦ ⟨y, rfl⟩) ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) y
      · exact ⟨a.1⁻¹ y, permBrace_qSigma_sigmaInv a y⟩
      · exact ⟨a.1⁻¹ y, permBrace_qDelta_sigmaInv a y⟩
    · intro g₁ g₂ _ _ ih₁ ih₂ y
      obtain ⟨z, hz⟩ := ih₂ y; obtain ⟨w, hw⟩ := ih₁ z
      exact ⟨w, by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hz, hw]⟩
    · intro g₁ _ ih y
      let φ : Set.range ι → Set.range ι := fun a ↦
        ⟨g₁ a.1, by obtain ⟨u, hu⟩ := a.2; obtain ⟨z, hz⟩ := ih u; exact ⟨z, by rw [← hu, hz]⟩⟩
      have hφ_inj : Function.Injective φ := fun a b hab ↦
        Subtype.ext (g₁.injective (congr_arg Subtype.val hab))
      obtain ⟨⟨_, z, rfl⟩, hz⟩ := (Finite.injective_iff_bijective.mp hφ_inj).2 ⟨ι y, y, rfl⟩
      refine ⟨z, ?_⟩
      apply g₁.injective
      rw [Equiv.Perm.inv_def, g₁.apply_symm_apply]
      exact (congr_arg Subtype.val hz).symm
  have hsub_orb : Set.range ι ⊆ MulAction.orbit GB (ι x₀) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := (MulAction.isPretransitive_iff (ESSPerm X) X).mp hX.2 x₀ y
    have hconj : ∀ k ∈ ESSPerm X, ∃ h ∈ GB, ∀ a : X, h (ι a) = ι (k a) := by
      intro k hk
      refine Subgroup.closure_induction ?_ ⟨1, one_mem _, fun _ ↦ rfl⟩ ?_ ?_ hk
      · rintro _ ⟨a, rfl⟩
        exact ⟨@QCycleSet.sigma (CycleSet.permGroup X) (@SkewLeftBrace.instQCycleSet _ _) (ι a),
          @QCycleSet.sigma_mem_permGroup (CycleSet.permGroup X) (@SkewLeftBrace.instQCycleSet _ _)
            (@SkewLeftBrace.instIsRegular _ _) (ι a), fun u ↦ (ι.map_sigma a u).symm⟩
      · rintro _ _ _ _ ⟨g₁, hg₁, eq₁⟩ ⟨g₂, hg₂, eq₂⟩
        exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun a ↦ by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, eq₂, eq₁]⟩
      · rintro k₁ _ ⟨g₁, hg₁, eq₁⟩
        refine ⟨g₁⁻¹, inv_mem hg₁, fun a ↦ ?_⟩; apply g₁.injective
        rw [Equiv.Perm.inv_def, g₁.apply_symm_apply, eq₁, Equiv.Perm.inv_def, k₁.apply_symm_apply]
    obtain ⟨h, hh, hhx⟩ := hconj g.1 g.2
    exact ⟨⟨h, hh⟩, (hhx x₀).trans (congr_arg ι hg)⟩
  have hmul_top : Subgroup.closure (Set.range ι) = ⊤ := by
    refine Subgroup.ext fun g ↦ ?_; simp only [Subgroup.mem_top, iff_true]
    have hg : g.1 ∈ Subgroup.closure (Set.range (CycleSet.sigma : X → Equiv.Perm X)) := g.2
    refine Subgroup.closure_induction
      (p := fun k _ ↦ ∀ hk : k ∈ CycleSet.permGroup X,
        (⟨k, hk⟩ : CycleSet.permGroup X) ∈ Subgroup.closure (Set.range ι))
      ?_ (fun hk ↦ one_mem _)
      (fun _ _ hx₁ hx₂ ha hb _ ↦ mul_mem (ha hx₁) (hb hx₂))
      (fun _ hx₁ ha _ ↦ inv_mem (ha hx₁)) hg g.2
    rintro _ ⟨x, rfl⟩ hx
    have hmem : ι x ∈ Subgroup.closure (Set.range ι) := Subgroup.subset_closure ⟨x, rfl⟩
    have hinv_eq : (ι x)⁻¹ = ⟨CycleSet.sigma x, hx⟩ := Subtype.ext (inv_inv _)
    rw [← hinv_eq]
    exact inv_mem hmem
  have hinv : ∀ g ∈ GB, ∀ z ∈ Set.range ι, g z ∈ Set.range ι := by
    rintro g hg z hz
    obtain ⟨k, hk⟩ := hsub_orb hz
    exact horb_sub ⟨⟨g, hg⟩ * k, by change g (k • ι x₀) = g z; exact congr_arg g hk⟩
  have hcb := (@isCycleBase_iff_subgroup_closure (CycleSet.permGroup X)
    (@LeftBrace.toSkewLeftBrace _ instLB) inferInstance (Set.range ι) hinv).mpr hmul_top
  exact ⟨⟨ι x₀, x₀, rfl⟩, ⟨ι x₀, ⟨x₀, rfl⟩, Set.Subset.antisymm hsub_orb horb_sub⟩, hcb.2⟩

private noncomputable def essModulus (X : Type*) [CycleSet X] : ℕ :=
  2 * (Nat.card (ESSPerm X)).factorial

private lemma two_le_essModulus (X : Type*) [CycleSet X] : 2 ≤ essModulus X := by
  dsimp only [essModulus]; have := Nat.factorial_pos (Nat.card (ESSPerm X)); omega

private lemma essSemi_inl_pow {X : Type*} [CycleSet X] (f : X → ℤ) (m : ℕ) :
    ((⟨Multiplicative.ofAdd f, 1⟩ : ESSSemi X) ^ m) = ⟨Multiplicative.ofAdd ((m : ℤ) • f), 1⟩ := by
  induction m with
  | zero => ext1 <;> simp
  | succ m ih =>
    rw [pow_succ, ih, essSemi_mul, mul_one]; congr 2; ext y
    have h1 : essRhoAdd (1 : ESSPerm X) f y = f y := rfl
    simp only [Pi.add_apply, Pi.smul_apply, h1, smul_eq_mul, Nat.cast_succ]; ring

private lemma inl_essModulus_zsmul_mem {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Finite X] [DecidableEq X] (hX : CycleSet.IsIndecomposable X) (h : X → ℤ) :
    (⟨Multiplicative.ofAdd ((essModulus X : ℤ) • h), 1⟩ : ESSSemi X) ∈ essSubgroup X := by
  let _ := Fintype.ofFinite X
  obtain ⟨y₀⟩ := hX.1
  let _ : Fintype (ESSPerm X) := Fintype.ofFinite (ESSPerm X)
  let N : ℕ := Fintype.card (ESSPerm X)
  have hN_eq : N = Nat.card (ESSPerm X) := Nat.card_eq_fintype_card.symm
  let seq : Fin (N + 1) → ESSPerm X := fun k ↦ essPhi ((k.val : ℤ) • essUnit y₀)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq (by simp [N])
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d ≤ N ∧ ∃ z₀ : X,
      (⟨Multiplicative.ofAdd ((d : ℤ) • essUnit z₀), 1⟩ : ESSSemi X) ∈ essSubgroup X := by
    suffices hstep : ∀ (a b : Fin (N + 1)), a.val < b.val → seq a = seq b →
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ N ∧ ∃ z₀ : X,
          (⟨Multiplicative.ofAdd ((d : ℤ) • essUnit z₀), 1⟩ : ESSSemi X) ∈ essSubgroup X by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
      · exact hstep i j h1 heq
      · exact hstep j i h2 heq.symm
    intro a b hab hseq
    have ha_mem : (⟨Multiplicative.ofAdd ((a.val : ℤ) • essUnit y₀), seq a⟩ : ESSSemi X) ∈
        essSubgroup X := mem_essSubgroup_essPhi _
    have hb_mem : (⟨Multiplicative.ofAdd ((b.val : ℤ) • essUnit y₀), seq a⟩ : ESSSemi X) ∈
        essSubgroup X := by rw [hseq]; exact mem_essSubgroup_essPhi _
    have hprod := (essSubgroup X).mul_mem ((essSubgroup X).inv_mem ha_mem) hb_mem
    refine ⟨b.val - a.val, by omega, by omega, (seq a).1⁻¹ y₀, ?_⟩
    rw [essSemi_inv, essSemi_mul, inv_mul_cancel] at hprod; convert hprod using 3
    have hcast : ((b.val - a.val : ℕ) : ℤ) = (b.val : ℤ) - (a.val : ℤ) := Nat.cast_sub (by omega)
    rw [hcast, sub_smul, sub_eq_neg_add]; ext y
    have hunit : essUnit ((seq a).1⁻¹ y₀) y = essUnit y₀ ((seq a).1 y) := by
      simp only [essUnit, Pi.single_apply, Equiv.Perm.inv_def]
      exact if_congr (Equiv.eq_symm_apply (seq a).1) rfl rfl
    simp only [essRhoAdd, Subgroup.coe_inv, inv_inv, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, hunit]
  obtain ⟨d, hd1, hdN, z₀, hz₀⟩ := hex_d
  have hall_w : ∀ w : X,
      (⟨Multiplicative.ofAdd ((d : ℤ) • essUnit w), 1⟩ : ESSSemi X) ∈ essSubgroup X := by
    intro w
    obtain ⟨k, hk⟩ := (MulAction.isPretransitive_iff (ESSPerm X) X).mp hX.2 z₀ w
    obtain ⟨u, rfl⟩ := essPhi_surjective k
    have hconj := (essSubgroup X).mul_mem
      ((essSubgroup X).mul_mem (mem_essSubgroup_essPhi u) hz₀)
      ((essSubgroup X).inv_mem (mem_essSubgroup_essPhi u))
    rw [essSemi_mul, essSemi_inv, essSemi_mul, mul_one, mul_inv_cancel] at hconj
    convert hconj using 3; ext y
    have hunit : essUnit w y = essUnit z₀ ((essPhi u).1⁻¹ y) := by
      simp only [essUnit, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, ← hk]; rfl
    have hrho1 : essRhoAdd (essPhi u) ((d : ℤ) • essUnit z₀) y =
        (d : ℤ) * essUnit z₀ ((essPhi u).1⁻¹ y) := rfl
    have hrho2 : essRhoAdd (essPhi u) (essRhoAdd (essPhi u)⁻¹ (-u)) y = -u y := by
      change -u ((essPhi u).1 ((essPhi u).1⁻¹ y)) = -u y
      rw [Equiv.Perm.inv_def, (essPhi u).1.apply_symm_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hunit, hrho1, hrho2]; ring
  obtain ⟨q, hq⟩ : d ∣ essModulus X :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hd1 (hN_eq ▸ hdN)) 2
  have hall_M : ∀ w : X, (⟨Multiplicative.ofAdd ((essModulus X : ℤ) • essUnit w), 1⟩ :
      ESSSemi X) ∈ essSubgroup X := fun w ↦ by
    have hpow := (essSubgroup X).pow_mem (hall_w w) q
    rwa [essSemi_inl_pow, ← mul_smul, ← Nat.cast_mul, mul_comm q d, ← hq] at hpow
  have hsum : (essModulus X : ℤ) • h = ∑ w : X, h w • ((essModulus X : ℤ) • essUnit w) := by
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, essUnit, Pi.single_apply]
    rw [Finset.sum_eq_single x
      (fun b _ hb ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hb), MulZeroClass.mul_zero,
          MulZeroClass.mul_zero])
      (fun hx ↦ absurd (Finset.mem_univ x) hx), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      mul_one, mul_comm]
  rw [hsum]
  suffices hfin : ∀ s : Finset X, (⟨Multiplicative.ofAdd
      (∑ w ∈ s, h w • ((essModulus X : ℤ) • essUnit w)), 1⟩ : ESSSemi X) ∈ essSubgroup X from
    hfin Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, ofAdd_zero]; exact (essSubgroup X).one_mem
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hzpow := (essSubgroup X).zpow_mem (hall_M a) (h a)
    have hzpow_eq : (⟨Multiplicative.ofAdd ((essModulus X : ℤ) • essUnit a), 1⟩ :
        ESSSemi X) ^ h a = ⟨Multiplicative.ofAdd (h a • ((essModulus X : ℤ) • essUnit a)), 1⟩ := by
      obtain ⟨m, hm | hm⟩ := (h a).eq_nat_or_neg
      · rw [hm, zpow_natCast, essSemi_inl_pow]
      · rw [hm, zpow_neg, zpow_natCast, essSemi_inl_pow, essSemi_inv, inv_one]
        congr 2
        ext y
        change -(↑m * (↑(essModulus X) * essUnit a y)) = -↑m * (↑(essModulus X) * essUnit a y)
        exact (neg_mul (m : ℤ) _).symm
    rw [hzpow_eq] at hzpow
    have hmul := (essSubgroup X).mul_mem hzpow ih
    rw [essSemi_mul, mul_one] at hmul; exact hmul

private lemma essPhi_add_essModulus_zsmul {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (hX : CycleSet.IsIndecomposable X) (f h : X → ℤ) :
    essPhi (f + (essModulus X : ℤ) • h) = essPhi f := by
  have hmem := (essSubgroup X).mul_mem (inl_essModulus_zsmul_mem hX h) (mem_essSubgroup_essPhi f)
  rw [essSemi_mul, one_mul] at hmem
  have heq := right_eq_essPhi_of_mem_essSubgroup hmem
  change 1 * essPhi f = essPhi (((essModulus X : ℤ) • h) + essRhoAdd 1 f) at heq
  rw [one_mul, add_comm] at heq; exact heq.symm

private noncomputable def essLift {X : Type*} [CycleSet X]
    (a : X → ZMod (essModulus X)) : X → ℤ := fun x ↦ ((a x).val : ℤ)

private noncomputable def essProj {X : Type*} [CycleSet X]
    (f : X → ℤ) : X → ZMod (essModulus X) := fun x ↦ (f x : ZMod (essModulus X))

private noncomputable def essRhoBar {X : Type*} [CycleSet X] (g : ESSPerm X)
    (b : X → ZMod (essModulus X)) : X → ZMod (essModulus X) := fun y ↦ b (g.1⁻¹ y)

private noncomputable def essPhiBar {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (a : X → ZMod (essModulus X)) : ESSPerm X :=
  essPhi (essLift a)

private lemma essPhiBar_essProj {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (hX : CycleSet.IsIndecomposable X) (f : X → ℤ) :
    essPhiBar (essProj f) = essPhi f := by
  have : NeZero (essModulus X) := ⟨by have := two_le_essModulus X; omega⟩
  have hdvd : ∀ x : X, ((essModulus X : ℤ)) ∣ (f x - essLift (essProj f) x) := fun x ↦ by
    dsimp only [essLift, essProj]; rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  let h : X → ℤ := fun x ↦ (f x - essLift (essProj f) x) / (essModulus X : ℤ)
  have hf : f = essLift (essProj f) + (essModulus X : ℤ) • h := by
    ext x; simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [Int.mul_ediv_cancel' (hdvd x)]
  dsimp only [essPhiBar]; conv_rhs => rw [hf]
  exact (essPhi_add_essModulus_zsmul hX (essLift (essProj f)) h).symm

private lemma essPhiBar_zero {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] : essPhiBar (0 : X → ZMod (essModulus X)) = 1 := by
  have : NeZero (essModulus X) := ⟨by have := two_le_essModulus X; omega⟩
  have hlift : essLift (0 : X → ZMod (essModulus X)) = 0 := by ext x; simp [essLift]
  dsimp only [essPhiBar]; rw [hlift, essPhi_zero]

private lemma essPhiBar_cocycle {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (hX : CycleSet.IsIndecomposable X)
    (a b : X → ZMod (essModulus X)) :
    essPhiBar (a + essRhoBar (essPhiBar a) b) = essPhiBar a * essPhiBar b := by
  have : NeZero (essModulus X) := ⟨by have := two_le_essModulus X; omega⟩
  have hsum : essProj (essLift a + essRhoAdd (essPhi (essLift a)) (essLift b)) =
      a + essRhoBar (essPhiBar a) b := by
    ext x; simp only [essProj, essLift, essRhoAdd, essRhoBar, essPhiBar, Pi.add_apply,
      Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hsum, essPhiBar_essProj hX, essPhi_add_essRhoAdd]; rfl

@[instance_reducible]
private noncomputable def essLeftBrace {X : Type*} [CycleSet X] [CycleSet.IsNondegenerate X]
    [Fintype X] [DecidableEq X] (hX : CycleSet.IsIndecomposable X) :
    LeftBrace (X → ZMod (essModulus X)) :=
  let mulFn : (X → ZMod (essModulus X)) → (X → ZMod (essModulus X)) →
      (X → ZMod (essModulus X)) := fun a b ↦ a + essRhoBar (essPhiBar a) b
  let invFn : (X → ZMod (essModulus X)) → (X → ZMod (essModulus X)) := fun a ↦
    essRhoBar (essPhiBar a)⁻¹ (-a)
  have hmul_assoc : ∀ a b c, mulFn (mulFn a b) c = mulFn a (mulFn b c) := fun a b c ↦ by
    dsimp only [mulFn]; rw [essPhiBar_cocycle hX]; ext x
    simp only [Pi.add_apply, essRhoBar, mul_inv_rev, Subgroup.coe_mul, Equiv.Perm.coe_mul,
      Function.comp_apply, add_assoc]
  have hone_mul : ∀ a, mulFn 0 a = a := fun a ↦ by
    dsimp only [mulFn]; rw [essPhiBar_zero]; ext x; simp [essRhoBar]
  have hmul_one : ∀ a, mulFn a 0 = a := fun a ↦ by dsimp only [mulFn]; ext x; simp [essRhoBar]
  have hmul_inv : ∀ a, mulFn a (invFn a) = 0 := fun a ↦ by
    dsimp only [mulFn, invFn]; ext x
    simp only [Pi.add_apply, Pi.neg_apply, essRhoBar, Subgroup.coe_inv,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, Pi.zero_apply]
    exact add_neg_cancel (a x)
  have hinv_mul : ∀ a, mulFn (invFn a) a = 0 := fun a ↦ by
    calc
      mulFn (invFn a) a = mulFn (mulFn (invFn a) a) 0 := (hmul_one _).symm
      _ = mulFn (mulFn (invFn a) a) (mulFn (invFn a) (invFn (invFn a))) := by rw [hmul_inv]
      _ = mulFn (invFn a) (mulFn a (mulFn (invFn a) (invFn (invFn a)))) := hmul_assoc _ _ _
      _ = mulFn (invFn a) (mulFn (mulFn a (invFn a)) (invFn (invFn a))) := by
          congr 1; exact (hmul_assoc _ _ _).symm
      _ = mulFn (invFn a) (invFn (invFn a)) := by rw [hmul_inv, hone_mul]
      _ = 0 := hmul_inv _
  { toAddCommGroup := Pi.addCommGroup
    mul := mulFn
    mul_assoc := hmul_assoc
    one := 0
    one_mul := hone_mul
    mul_one := hmul_one
    inv := invFn
    inv_mul_cancel := hinv_mul
    npow := @npowRec _ ⟨0⟩ ⟨mulFn⟩
    npow_zero := fun _ ↦ rfl
    npow_succ := fun _ _ ↦ rfl
    zpow := @zpowRec _ ⟨0⟩ ⟨mulFn⟩ ⟨invFn⟩ (@npowRec _ ⟨0⟩ ⟨mulFn⟩)
    zpow_zero' := fun _ ↦ rfl
    zpow_succ' := fun _ _ ↦ rfl
    zpow_neg' := fun _ _ ↦ rfl
    mul_add_add_self := fun a b c ↦ by
      ext x
      change (a x + essRhoBar (essPhiBar a) (b + c) x) + a x =
        (a x + essRhoBar (essPhiBar a) b x) + (a x + essRhoBar (essPhiBar a) c x)
      dsimp only [essRhoBar, Pi.add_apply]; abel }

private lemma closure_conj_mem {α β : Type*} (f : α → β)
    {S : Set (Equiv.Perm α)} {G : Subgroup (Equiv.Perm β)}
    (hgen : ∀ s ∈ S, ∃ g ∈ G, ∀ a : α, g (f a) = f (s a))
    {k : Equiv.Perm α} (hk : k ∈ Subgroup.closure S) :
    ∃ g ∈ G, ∀ a : α, g (f a) = f (k a) := by
  refine Subgroup.closure_induction hgen ⟨1, one_mem _, fun _ ↦ rfl⟩ ?_ ?_ hk
  · rintro _ _ _ _ ⟨g₁, hg₁, eq₁⟩ ⟨g₂, hg₂, eq₂⟩
    exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun a ↦ by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, eq₂, eq₁]⟩
  · rintro k₁ _ ⟨g₁, hg₁, eq₁⟩
    refine ⟨g₁⁻¹, inv_mem hg₁, fun a ↦ ?_⟩; apply g₁.injective
    rw [Equiv.Perm.inv_def, g₁.apply_symm_apply, eq₁, Equiv.Perm.inv_def, k₁.apply_symm_apply]

@[instance_reducible]
private def cycleSetOfEquiv {X Y : Type*} [CycleSet X] (e : X ≃ Y) : CycleSet Y where
  sigma y := e.symm.trans ((CycleSet.sigma (e.symm y)).trans e)
  cycle_eq x y z := by
    dsimp only [Equiv.trans_apply]; simp only [Equiv.symm_apply_apply]
    exact congr_arg e (CycleSet.cycle_eq (e.symm x) (e.symm y) (e.symm z))

private lemma exists_leftBrace_tcb_type0 {Y : Type} [CycleSet Y] [CycleSet.IsNondegenerate Y]
    [Finite Y] (hY : CycleSet.IsIndecomposable Y) :
    ∃ (B₀ : Type) (_ : LeftBrace B₀) (_ : Finite B₀) (ι₀ : CycleSetHom Y B₀),
      Function.Injective ι₀ ∧ IsTransitiveCycleBase (Set.range ι₀) := by
  classical
  let _ := Fintype.ofFinite Y
  let M := essModulus Y
  have hM2 : 2 ≤ M := two_le_essModulus Y
  have : NeZero M := ⟨by omega⟩
  have hfact : Fact (1 < M) := ⟨by omega⟩
  let B₀ := Y → ZMod M
  let instLB : LeftBrace B₀ := essLeftBrace hY
  have hlam : ∀ a b : B₀, @LeftBrace.lambdaFun B₀ instLB a b = essRhoBar (essPhiBar a) b := by
    intro a b
    change -a + (a + essRhoBar (essPhiBar a) b) = essRhoBar (essPhiBar a) b
    exact neg_add_cancel_left a _
  have hphi_hom : ∀ a b : B₀,
      essPhiBar (@Mul.mul B₀ instLB.toMul a b) = essPhiBar a * essPhiBar b :=
    fun a b ↦ essPhiBar_cocycle hY a b
  have hphi_inv : ∀ a : B₀, essPhiBar (@Inv.inv B₀ instLB.toInv a) = (essPhiBar a)⁻¹ := by
    intro a; apply mul_left_cancel (a := essPhiBar a)
    have hmul1 : @Mul.mul B₀ instLB.toMul a (@Inv.inv B₀ instLB.toInv a) = 0 :=
      @mul_inv_cancel B₀ instLB.toGroup a
    rw [← hphi_hom, hmul1, essPhiBar_zero, mul_inv_cancel]
  let fι : Y → B₀ := fun y ↦ Pi.single y (1 : ZMod M)
  have hphi_fι : ∀ y : Y, essPhiBar (fι y) = (essSigmaHat y)⁻¹ := by
    intro y
    have hlift : essLift (fι y) = essUnit y := by
      ext z; simp only [essLift, fι, essUnit, Pi.single_apply]; split_ifs <;> simp [ZMod.val_one]
    have hstep := essPhi_add_unit_of_nonneg (f := (0 : Y → ℤ)) (y := y) (le_refl 0)
    rw [zero_add, essPhi_zero] at hstep
    dsimp only [essPhiBar]; rw [hlift, hstep]; dsimp only [essStepPlus]; rw [one_mul]; rfl
  let ι₀ : @CycleSetHom Y B₀ _ (@LeftBrace.instCycleSet B₀ instLB) :=
    { toFun := fι
      map_sigma' := fun x y ↦ by
        change fι (CycleSet.sigma x y) =
          @LeftBrace.lambdaFun B₀ instLB (@Inv.inv B₀ instLB.toInv (fι x)) (fι y)
        rw [hlam, hphi_inv, hphi_fι, inv_inv]; ext z
        simp only [essRhoBar, fι, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]; rfl }
  have hinj : Function.Injective ι₀ := by
    intro x y hxy
    change fι x = fι y at hxy
    have hx : fι x x = fι y x := congr_fun hxy x
    dsimp only [fι] at hx
    rw [Pi.single_eq_same, Pi.single_apply] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd hx one_ne_zero
  obtain ⟨y₀⟩ := hY.1
  let _ : SkewLeftBrace B₀ := @LeftBrace.toSkewLeftBrace B₀ instLB
  have hsig_B : ∀ a : B₀, ∀ y : Y,
      @QCycleSet.sigma B₀ (@SkewLeftBrace.instQCycleSet B₀ _) a (ι₀ y) =
        ι₀ ((essPhiBar (@Inv.inv B₀ instLB.toInv a)).1 y) := by
    intro a y; change @LeftBrace.lambdaFun B₀ instLB (@Inv.inv B₀ instLB.toInv a) (fι y) = _
    rw [hlam]; ext z
    change essRhoBar (essPhiBar (@Inv.inv B₀ instLB.toInv a)) (fι y) z =
      fι ((essPhiBar (@Inv.inv B₀ instLB.toInv a)).1 y) z
    simp only [essRhoBar, fι, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  let GB := @QCycleSet.permGroup B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
    (@SkewLeftBrace.instIsRegular B₀ _)
  have horb_sub : MulAction.orbit GB (ι₀ y₀) ⊆ Set.range ι₀ := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    suffices h : ∀ y : Y, ∃ z : Y, g (ι₀ y) = ι₀ z by obtain ⟨z, hz⟩ := h y₀; exact ⟨z, hz.symm⟩
    refine Subgroup.closure_induction ?_ (fun y ↦ ⟨y, rfl⟩) ?_ ?_ hg
    · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) y
      · exact ⟨_, hsig_B a y⟩
      · have hdel : @QCycleSet.delta B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
            (@SkewLeftBrace.instIsRegular B₀ _) a (ι₀ y) =
            @QCycleSet.sigma B₀ (@SkewLeftBrace.instQCycleSet B₀ _) a (ι₀ y) :=
          (@sub_eq_add_neg B₀ instLB.toAddCommGroup.toSubNegMonoid _ _).trans
            (@add_comm B₀ instLB.toAddCommGroup.toAddCommMagma _ _)
        exact ⟨_, hdel.trans (hsig_B a y)⟩
    · intro g₁ g₂ _ _ ih₁ ih₂ y
      obtain ⟨z, hz⟩ := ih₂ y; obtain ⟨w, hw⟩ := ih₁ z
      exact ⟨w, by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hz, hw]⟩
    · intro g₁ _ ih y
      let f : Y → Y := fun u ↦ Classical.choose (ih u)
      have hf : ∀ u : Y, g₁ (ι₀ u) = ι₀ (f u) := fun u ↦ Classical.choose_spec (ih u)
      have hfinj : Function.Injective f := fun u v huv ↦
        hinj (g₁.injective ((hf u).trans ((congr_arg ι₀ huv).trans (hf v).symm)))
      obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hfinj).2 y
      refine ⟨z, ?_⟩; apply g₁.injective
      rw [Equiv.Perm.inv_def, g₁.apply_symm_apply, hf z, hz]
  have hsub_orb : Set.range ι₀ ⊆ MulAction.orbit GB (ι₀ y₀) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := (MulAction.isPretransitive_iff (ESSPerm Y) Y).mp hY.2 y₀ y
    obtain ⟨h, hh, hhx⟩ := closure_conj_mem ι₀ (G := GB) (by
      rintro _ ⟨a, rfl⟩
      exact ⟨@QCycleSet.sigma (B₀) (@SkewLeftBrace.instQCycleSet B₀ _) (ι₀ a),
        @QCycleSet.sigma_mem_permGroup B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
          (@SkewLeftBrace.instIsRegular B₀ _) (ι₀ a), fun u ↦ (ι₀.map_sigma a u).symm⟩) g.2
    exact ⟨⟨h, hh⟩, (hhx y₀).trans (congr_arg ι₀ hg)⟩
  have hadd_top : @AddSubgroup.closure B₀ (@LeftBrace.toSkewLeftBrace B₀ instLB).toAddGroup
      (Set.range ι₀) = ⊤ := by
    refine AddSubgroup.ext fun b ↦ ?_; simp only [AddSubgroup.mem_top, iff_true]
    have hb : b = ∑ y : Y, ((b y).val : ℤ) • ι₀ y := by
      ext z
      change b z = (∑ y : Y, ((b y).val : ℤ) • fι y) z
      rw [Finset.sum_apply,
        Finset.sum_eq_single z
          (fun y _ hy ↦ by
            change ((b y).val : ℤ) • (Pi.single y (1 : ZMod M) : Y → ZMod M) z = 0
            rw [Pi.single_eq_of_ne (Ne.symm hy), smul_zero])
          (fun hz ↦ absurd (Finset.mem_univ z) hz)]
      change b z = ((b z).val : ℤ) • (Pi.single z (1 : ZMod M) : Y → ZMod M) z
      rw [Pi.single_eq_same, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hb]; refine sum_mem fun y _ ↦ ?_
    have hy : ι₀ y ∈ @AddSubgroup.closure B₀ (@LeftBrace.toSkewLeftBrace B₀ instLB).toAddGroup
        (Set.range ι₀) := AddSubgroup.subset_closure ⟨y, rfl⟩
    exact zsmul_mem hy ((b y).val : ℤ)
  exact ⟨B₀, instLB, Pi.finite, ι₀, hinj,
    ⟨⟨ι₀ y₀, y₀, rfl⟩, ⟨ι₀ y₀, ⟨y₀, rfl⟩, Set.Subset.antisymm hsub_orb horb_sub⟩, hadd_top⟩⟩

@[instance_reducible]
private def uliftLeftBrace {A : Type*} (inst : LeftBrace A) : LeftBrace (ULift A) :=
  let _ : AddCommGroup A := inst.toAddCommGroup
  { toAddCommGroup := inferInstance
    toGroup :=
      { mul := fun a b ↦ ULift.up (@Mul.mul A inst.toMul a.down b.down)
        mul_assoc := fun a b c ↦ congr_arg ULift.up (inst.mul_assoc a.down b.down c.down)
        one := ULift.up 1
        one_mul := fun a ↦ congr_arg ULift.up (inst.one_mul a.down)
        mul_one := fun a ↦ congr_arg ULift.up (inst.mul_one a.down)
        inv := fun a ↦ ULift.up (@Inv.inv A inst.toInv a.down)
        inv_mul_cancel := fun a ↦ congr_arg ULift.up (inst.inv_mul_cancel a.down)
        npow := npowRec, zpow := zpowRec
        div := fun a b ↦ ULift.up (@Mul.mul A inst.toMul a.down (@Inv.inv A inst.toInv b.down)) }
    mul_add_add_self := fun a b c ↦
      congr_arg ULift.up (inst.mul_add_add_self a.down b.down c.down) }

/-- Every finite indecomposable cycle set embeds as a transitive cycle base of a
finite left brace. -/
theorem exists_leftBrace_transitiveCycleBase {X : Type*} [CycleSet X]
    [Finite X] (hX : CycleSet.IsIndecomposable X) :
    ∃ (B : Type _) (_ : LeftBrace B) (_ : Finite B) (ι : CycleSetHom X B),
      Function.Injective ι ∧ IsTransitiveCycleBase (Set.range ι) := by
  have : CycleSet.IsNondegenerate X := cycleSet_isNondegenerate_of_finite X
  let n := Nat.card X; let e : X ≃ Fin n := Finite.equivFin X
  let instCY : CycleSet (Fin n) := cycleSetOfEquiv e
  have hY_nd : @CycleSet.IsNondegenerate (Fin n) instCY := by
    rw [@CycleSet.isNondegenerate_iff (Fin n) instCY]
    have hsq : @CycleSet.sqMap (Fin n) instCY = e ∘ CycleSet.sqMap X ∘ e.symm := by
      ext y
      rw [@CycleSet.sqMap_apply (Fin n) instCY y, Function.comp_apply, Function.comp_apply,
        CycleSet.sqMap_apply]
      rfl
    rw [hsq]
    exact e.bijective.comp (CycleSet.IsNondegenerate.bijective_sqMap.comp e.symm.bijective)
  obtain ⟨x₀⟩ := hX.1
  have hY_ind : @CycleSet.IsIndecomposable (Fin n) instCY := by
    refine ⟨⟨e x₀⟩, ⟨fun a b ↦ ?_⟩⟩
    obtain ⟨⟨g, hg⟩, hgab⟩ :=
      (MulAction.isPretransitive_iff (ESSPerm X) X).mp hX.2 (e.symm a) (e.symm b)
    obtain ⟨h, hh, hhy⟩ := closure_conj_mem e
      (G := @CycleSet.permGroup (Fin n) instCY) (by
        rintro _ ⟨x, rfl⟩
        exact ⟨@CycleSet.sigma (Fin n) instCY (e x),
          @CycleSet.sigma_mem_permGroup (Fin n) instCY (e x),
          fun y ↦ by change e (CycleSet.sigma (e.symm (e x)) (e.symm (e y))) = _; simp⟩) hg
    refine ⟨⟨h, hh⟩, ?_⟩
    change h a = b
    rw [← e.apply_symm_apply a, hhy]
    exact (congr_arg e hgab).trans (e.apply_symm_apply b)
  obtain ⟨B₀, instLB₀, _, ι₀, hinj₀, htcb₀⟩ :=
    @exists_leftBrace_tcb_type0 (Fin n) instCY hY_nd _ hY_ind
  obtain ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁, horb₀⟩, hadd₀⟩ := htcb₀
  let B : Type _ := ULift B₀; let instLB : LeftBrace B := uliftLeftBrace instLB₀
  let upB : B₀ → B := ULift.up
  let ι : @CycleSetHom X B _ (@LeftBrace.instCycleSet B instLB) :=
    { toFun := fun x ↦ upB (ι₀ (e x))
      map_sigma' := fun x₁ x₂ ↦ by
        have hmap := ι₀.map_sigma (e x₁) (e x₂)
        have hsig : @CycleSet.sigma (Fin n) instCY (e x₁) (e x₂) = e (CycleSet.sigma x₁ x₂) := by
          change e (CycleSet.sigma (e.symm (e x₁)) (e.symm (e x₂))) = _
          rw [e.symm_apply_apply, e.symm_apply_apply]
        rw [hsig] at hmap; exact congr_arg upB hmap }
  have hinj : Function.Injective ι := fun x₁ x₂ h ↦ e.injective (hinj₀ (ULift.up_injective h))
  have hrange : Set.range ι = upB '' Set.range ι₀ := by
    ext z; constructor
    · rintro ⟨x, rfl⟩; exact ⟨ι₀ (e x), ⟨e x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; refine ⟨e.symm y, ?_⟩
      change upB (ι₀ (e (e.symm y))) = upB (ι₀ y); rw [e.apply_symm_apply]
  let _ : SkewLeftBrace B := @LeftBrace.toSkewLeftBrace B instLB
  let _ : SkewLeftBrace B₀ := @LeftBrace.toSkewLeftBrace B₀ instLB₀
  let GB := @QCycleSet.permGroup B (@SkewLeftBrace.instQCycleSet B _)
    (@SkewLeftBrace.instIsRegular B _)
  let GB₀ := @QCycleSet.permGroup B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
    (@SkewLeftBrace.instIsRegular B₀ _)
  have horb : Set.range ι = MulAction.orbit GB (upB b₁) := by
    rw [hrange, horb₀]; ext z; constructor
    · rintro ⟨_, ⟨⟨g₀, hg₀⟩, rfl⟩, rfl⟩
      obtain ⟨g, hg, hgeq⟩ := closure_conj_mem upB (G := GB) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨@QCycleSet.sigma B (@SkewLeftBrace.instQCycleSet B _) (upB a),
            @QCycleSet.sigma_mem_permGroup B (@SkewLeftBrace.instQCycleSet B _)
              (@SkewLeftBrace.instIsRegular B _) (upB a), fun _ ↦ rfl⟩
        · exact ⟨@QCycleSet.delta B (@SkewLeftBrace.instQCycleSet B _)
              (@SkewLeftBrace.instIsRegular B _) (upB a),
            @QCycleSet.delta_mem_permGroup B (@SkewLeftBrace.instQCycleSet B _)
              (@SkewLeftBrace.instIsRegular B _) (upB a), fun _ ↦ rfl⟩) hg₀
      exact ⟨⟨g, hg⟩, hgeq b₁⟩
    · rintro ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨g₀, hg₀, hgeq⟩ := closure_conj_mem ULift.down (G := GB₀) (by
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨@QCycleSet.sigma B₀ (@SkewLeftBrace.instQCycleSet B₀ _) a.down,
            @QCycleSet.sigma_mem_permGroup B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
              (@SkewLeftBrace.instIsRegular B₀ _) a.down, fun _ ↦ rfl⟩
        · exact ⟨@QCycleSet.delta B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
              (@SkewLeftBrace.instIsRegular B₀ _) a.down,
            @QCycleSet.delta_mem_permGroup B₀ (@SkewLeftBrace.instQCycleSet B₀ _)
              (@SkewLeftBrace.instIsRegular B₀ _) a.down, fun _ ↦ rfl⟩) hg
      exact ⟨g₀ b₁, ⟨⟨g₀, hg₀⟩, rfl⟩, congr_arg ULift.up (hgeq (upB b₁))⟩
  let _ : AddCommGroup B := instLB.toAddCommGroup
  let _ : AddCommGroup B₀ := instLB₀.toAddCommGroup
  have hadd : @AddSubgroup.closure B (@LeftBrace.toSkewLeftBrace B instLB).toAddGroup
      (Set.range ι) = ⊤ := by
    refine AddSubgroup.ext fun z ↦ ?_; simp only [AddSubgroup.mem_top, iff_true]
    have hz₀ : z.down ∈ @AddSubgroup.closure B₀
        (@LeftBrace.toSkewLeftBrace B₀ instLB₀).toAddGroup (Set.range ι₀) :=
      hadd₀ ▸ AddSubgroup.mem_top _
    refine AddSubgroup.closure_induction (p := fun w _ ↦ upB w ∈
      @AddSubgroup.closure B (@LeftBrace.toSkewLeftBrace B instLB).toAddGroup (Set.range ι))
      ?_ (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ ha ↦ neg_mem ha) hz₀
    rintro _ ⟨y, rfl⟩; refine AddSubgroup.subset_closure ⟨e.symm y, ?_⟩
    change upB (ι₀ (e (e.symm y))) = upB (ι₀ y); rw [e.apply_symm_apply]
  exact ⟨B, instLB, inferInstance, ι, hinj,
    ⟨⟨upB b₀, hrange ▸ ⟨b₀, hb₀, rfl⟩⟩, ⟨upB b₁, hrange ▸ ⟨b₁, hb₁, rfl⟩, horb⟩, hadd⟩⟩

end

end StructureGroupQuotient
end Papers.arxiv_2506_12503
