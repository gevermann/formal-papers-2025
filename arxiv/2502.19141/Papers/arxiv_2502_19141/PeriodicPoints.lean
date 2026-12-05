module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2502_19141.Basic
public import Papers.arxiv_2502_19141.LinearDynamics
public import Papers.arxiv_2502_19141.MainTheoremCore

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Periodic Points of Additive Polynomial Maps Over Finite Field Extensions

This module formalizes Theorem 4.2 (`\label{thm:dyn}`) and Theorem 1.7 (`\label{thm:main3}`) of
Reis (arXiv:2502.19141) under standard Lean axioms.

## Main declarations

* `periodicPointMap`, `periodicPointCount`, `periodicPointRatio`: the polynomial evaluation map
  $z \mapsto A(z)$ on `extField K n`, its periodic-point count $\pi_A(n)$, and the periodic-point
  proportion $\pi_A(n) / |K|^n$.
* `eventuallyZeroExtAddSubgroup`, `periodicExtAddSubgroup`: the eventually-zero and periodic
  additive subgroups of `extField K n` for an additive polynomial $A \in K[X]$.
* `isCompl_eventuallyZeroSubmodule_periodicSubmodule_extField`,
  `isCompl_eventuallyZeroExtAddSubgroup_periodicExtAddSubgroup`,
  `periodicPointCount_mul_natCard_eventuallyZero`, `natCard_eventuallyZeroExtAddSubgroup_dvd`,
  `periodicPointCount_eq_div`, `periodicPointRatio_eq_inv_natCard_eventuallyZero`: Theorem 4.2
  (`\label{thm:dyn}`), decomposing `extField K n` as the direct sum of eventually-zero and periodic
  subspaces and relating $\pi_A(n)$ to the size of the eventually-zero subgroup.
* `tendsto_periodicPointRatio_zero`, `tendsto_periodicPointRatio_of_isExceptionalAdditive_ne_zero`,
  `not_exists_tendsto_periodicPointRatio`, `theorem_main3`: Theorem 1.7 (`\label{thm:main3}`),
  showing that $\lim_{n \to \infty} \pi_A(n) / |K|^n$ exists if and only if $A$ is exceptional
  ($A(X) = a X^{p^h}$), with limit $0$ when $a = 0$ and $1$ when $a \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial
open scoped IntermediateField

/-! ### 1. Periodic-Point Map, Counts, and Additive Subgroups on `extField K n` -/

section PeriodicMapAndSubgroups

/-- The evaluation map $x \mapsto A(x)$ on `extField K n`. -/
noncomputable def periodicPointMap (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n : ℕ) : extField K n → extField K n :=
  fun x ↦ ⟨aeval (x : AlgebraicClosure K) A, aeval_mem_extField x A⟩

/-- Definitional unfolding of `periodicPointMap`. -/
theorem periodicPointMap_def (K : Type*) [Field K] [Finite K] (A : K[X]) (n : ℕ) :
    periodicPointMap K A n =
      fun x : extField K n ↦ ⟨aeval (x : AlgebraicClosure K) A, aeval_mem_extField x A⟩ :=
  rfl

/-- Application formula for `periodicPointMap`. -/
theorem periodicPointMap_apply (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n : ℕ) (x : extField K n) :
    periodicPointMap K A n x = ⟨aeval (x : AlgebraicClosure K) A, aeval_mem_extField x A⟩ :=
  rfl

/-- Coercion of `periodicPointMap K A n x` to `AlgebraicClosure K`. -/
@[simp, grind =]
theorem coe_periodicPointMap_apply (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n : ℕ) (x : extField K n) :
    (periodicPointMap K A n x : AlgebraicClosure K) = aeval (x : AlgebraicClosure K) A :=
  rfl

/-- Iterating `periodicPointMap K A n` $k$ times corresponds to `A.polyIterate k`. -/
theorem periodicPointMap_iterate_apply (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n k : ℕ) (x : extField K n) :
    (periodicPointMap K A n)^[k] x =
      ⟨aeval (x : AlgebraicClosure K) (A.polyIterate k),
        aeval_mem_extField x (A.polyIterate k)⟩ := by
  induction k with
  | zero => exact Subtype.ext (by simp [polyIterate_zero])
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, periodicPointMap_apply]
    exact Subtype.ext (by simp [polyIterate_succ, aeval_comp])

/-- Coercion of `(periodicPointMap K A n)^[k] x` to `AlgebraicClosure K`. -/
@[simp, grind =]
theorem coe_periodicPointMap_iterate_apply (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n k : ℕ) (x : extField K n) :
    ((periodicPointMap K A n)^[k] x : AlgebraicClosure K) =
      aeval (x : AlgebraicClosure K) (A.polyIterate k) := by
  rw [periodicPointMap_iterate_apply]

/-- Number $\pi_A(n)$ of periodic points of $z \mapsto A(z)$ in `extField K n`. -/
noncomputable def periodicPointCount (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n : ℕ) : ℕ :=
  Nat.card (Function.periodicPts (periodicPointMap K A n))

/-- Definitional unfolding of `periodicPointCount`. -/
theorem periodicPointCount_def (K : Type*) [Field K] [Finite K] (A : K[X]) (n : ℕ) :
    periodicPointCount K A n = Nat.card (Function.periodicPts (periodicPointMap K A n)) :=
  rfl

/-- Proportion $\pi_A(n) / |K|^n$ of periodic points of $z \mapsto A(z)$ in `extField K n`. -/
noncomputable def periodicPointRatio (K : Type*) [Field K] [Finite K]
    (A : K[X]) (n : ℕ) : ℝ :=
  (periodicPointCount K A n : ℝ) / (Nat.card K : ℝ) ^ n

/-- Definitional unfolding of `periodicPointRatio`. -/
theorem periodicPointRatio_def (K : Type*) [Field K] [Finite K] (A : K[X]) (n : ℕ) :
    periodicPointRatio K A n = (periodicPointCount K A n : ℝ) / (Nat.card K : ℝ) ^ n :=
  rfl

/-- Coercion of `additiveEvalAddEnd K hA n` as a function equals `periodicPointMap K A n`. -/
theorem coe_additiveEvalAddEnd_eq_periodicPointMap (K : Type*) [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) :
    (additiveEvalAddEnd K hA n : extField K n → extField K n) = periodicPointMap K A n :=
  rfl

/-- The additive subgroup of `extField K n` consisting of elements annihilated by some iterate of
an additive polynomial $A \in K[X]$. -/
noncomputable def eventuallyZeroExtAddSubgroup (K : Type*) [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) : AddSubgroup (extField K n) where
  carrier := {x : extField K n | ∃ t : ℕ, (additiveEvalAddEnd K hA n ^ t) x = 0}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' {x y} := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have hpow : ∀ (a : extField K n) {s t : ℕ}, s ≤ t →
        (additiveEvalAddEnd K hA n ^ s) a = 0 → (additiveEvalAddEnd K hA n ^ t) a = 0 := by
      intro a s t hst hsa
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
      rw [add_comm, pow_add]
      change (additiveEvalAddEnd K hA n ^ k) ((additiveEvalAddEnd K hA n ^ s) a) = 0
      rw [hsa, map_zero]
    refine ⟨max t₁ t₂, ?_⟩
    rw [map_add, hpow x (le_max_left t₁ t₂) ht₁, hpow y (le_max_right t₁ t₂) ht₂, add_zero]
  neg_mem' {x} := by
    rintro ⟨t, ht⟩
    exact ⟨t, by rw [map_neg, ht, neg_zero]⟩

/-- Definitional characterization of the carrier of `eventuallyZeroExtAddSubgroup`. -/
theorem eventuallyZeroExtAddSubgroup_def (K : Type*) [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) :
    (eventuallyZeroExtAddSubgroup K hA n : Set (extField K n)) =
      {x : extField K n | ∃ t : ℕ, (additiveEvalAddEnd K hA n ^ t) x = 0} :=
  rfl

/-- Membership characterization for `eventuallyZeroExtAddSubgroup`. -/
@[simp, grind =]
theorem mem_eventuallyZeroExtAddSubgroup {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) {n : ℕ} {x : extField K n} :
    x ∈ eventuallyZeroExtAddSubgroup K hA n ↔ ∃ t : ℕ, (additiveEvalAddEnd K hA n ^ t) x = 0 :=
  Iff.rfl

/-- Membership characterization of `eventuallyZeroExtAddSubgroup` in terms of `aeval` of
polynomial iterates. -/
theorem mem_eventuallyZeroExtAddSubgroup_iff_aeval {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) {n : ℕ} {x : extField K n} :
    x ∈ eventuallyZeroExtAddSubgroup K hA n ↔
      ∃ t : ℕ, aeval (x : AlgebraicClosure K) (A.polyIterate t) = 0 := by
  simp only [mem_eventuallyZeroExtAddSubgroup, Subtype.ext_iff, IntermediateField.coe_zero,
    coe_additiveEvalAddEnd_pow_apply]

/-- The additive subgroup of `extField K n` consisting of periodic points of $z \mapsto A(z)$
for an additive polynomial $A \in K[X]$. -/
noncomputable def periodicExtAddSubgroup (K : Type*) [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) : AddSubgroup (extField K n) where
  carrier := Function.periodicPts (periodicPointMap K A n)
  zero_mem' := ⟨1, Nat.one_pos, Subtype.ext (by
    simp only [Function.iterate_one, coe_periodicPointMap_apply, IntermediateField.coe_zero,
      aeval_def, eval₂_at_zero, hA.coeff_zero_eq_zero, map_zero])⟩
  add_mem' {x y} hx hy := by
    obtain ⟨m, hm, hmx⟩ := Function.mem_periodicPts.mp hx
    obtain ⟨k, hk, hky⟩ := Function.mem_periodicPts.mp hy
    refine ⟨m * k, Nat.mul_pos hm hk, ?_⟩
    have hadd : ∀ (r : ℕ) (u v : extField K n),
        (periodicPointMap K A n)^[r] (u + v) =
          (periodicPointMap K A n)^[r] u + (periodicPointMap K A n)^[r] v := fun r u v ↦
      Subtype.ext (by
        simp only [coe_periodicPointMap_iterate_apply, IntermediateField.coe_add,
          (hA.polyIterate r).aeval_add])
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hadd, (hmx.mul_const k).eq,
      (hky.const_mul m).eq]
  neg_mem' {x} hx := by
    obtain ⟨m, hm, hmx⟩ := Function.mem_periodicPts.mp hx
    refine ⟨m, hm, ?_⟩
    have hneg : ∀ (r : ℕ) (u : extField K n),
        (periodicPointMap K A n)^[r] (-u) = -((periodicPointMap K A n)^[r] u) := fun r u ↦
      Subtype.ext (by
        have h0 : aeval (-(u : AlgebraicClosure K)) (A.polyIterate r) +
            aeval (u : AlgebraicClosure K) (A.polyIterate r) = 0 := by
          rw [← (hA.polyIterate r).aeval_add, neg_add_cancel, aeval_def, eval₂_at_zero,
            (hA.polyIterate r).coeff_zero_eq_zero, map_zero]
        simpa only [coe_periodicPointMap_iterate_apply, IntermediateField.coe_neg] using
          eq_neg_of_add_eq_zero_left h0)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hneg, hmx.eq]

/-- Definitional characterization of the carrier of `periodicExtAddSubgroup`. -/
theorem periodicExtAddSubgroup_def (K : Type*) [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) :
    (periodicExtAddSubgroup K hA n : Set (extField K n)) =
      Function.periodicPts (periodicPointMap K A n) :=
  rfl

/-- Membership characterization for `periodicExtAddSubgroup`. -/
@[simp, grind =]
theorem mem_periodicExtAddSubgroup {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) {n : ℕ} {x : extField K n} :
    x ∈ periodicExtAddSubgroup K hA n ↔ x ∈ Function.periodicPts (periodicPointMap K A n) :=
  Iff.rfl

end PeriodicMapAndSubgroups

/-! ### 2. Structural Decomposition and Periodic-Point Count (`\label{thm:dyn}`) -/

section LinearStructureTheorem

private lemma ringChar_nsmul_eq_zero_extField {K : Type*} [Field K] [Finite K]
    (n : ℕ) (x : extField K n) : ringChar K • x = 0 := by
  have h0 : ((ringChar K : ℕ) : K) = 0 := (ringChar.spec K (ringChar K)).mpr dvd_rfl
  rw [nsmul_eq_mul, show ((ringChar K : ℕ) : extField K n) = 0 by
    rw [← map_natCast (algebraMap K (extField K n)), h0, map_zero], zero_mul]

private lemma zmodLinearMap_additiveEvalAddEnd_pow_apply {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) [Module (ZMod (ringChar K)) (extField K n)]
    (k : ℕ) (x : extField K n) :
    (((additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K) :
        Module.End (ZMod (ringChar K)) (extField K n)) ^ k) x =
      (additiveEvalAddEnd K hA n ^ k) x := by
  rw [pow_apply_eq_iterate]
  have hcoe : ⇑((additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K) :
      Module.End (ZMod (ringChar K)) (extField K n)) = periodicPointMap K A n := rfl
  rw [hcoe]
  exact Subtype.ext (by rw [coe_periodicPointMap_iterate_apply, coe_additiveEvalAddEnd_pow_apply])

private lemma coe_zmodLinearMap_pow_apply {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) [Module (ZMod (ringChar K)) (extField K n)]
    (k : ℕ) (x : extField K n) :
    ((((additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K) :
        Module.End (ZMod (ringChar K)) (extField K n)) ^ k) x : AlgebraicClosure K) =
      aeval (x : AlgebraicClosure K) (A.polyIterate k) := by
  rw [zmodLinearMap_additiveEvalAddEnd_pow_apply, coe_additiveEvalAddEnd_pow_apply]

private lemma exists_pos_mem_extField_of_algebraicClosure {K : Type*} [Field K] [Finite K]
    (a : AlgebraicClosure K) : ∃ m : ℕ, 1 ≤ m ∧ a ∈ extField K m := by
  let E : IntermediateField K (AlgebraicClosure K) := K⟮a⟯
  have _ : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have _ : Finite E := Module.finite_of_finite K
  let m : ℕ := Module.finrank K E
  have hm : 1 ≤ m := Module.finrank_pos
  have haE : a ∈ E := IntermediateField.mem_adjoin_simple_self K a
  have hpow : (⟨a, haE⟩ : E) ^ Nat.card E = ⟨a, haE⟩ := by
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  have ha_pow : a ^ Nat.card K ^ m = a := by
    simpa only [SubmonoidClass.coe_pow, Module.natCard_eq_pow_finrank (K := K) (V := E)] using
      congrArg Subtype.val hpow
  exact ⟨m, hm, mem_extField.mpr ha_pow⟩

private lemma exists_add_eq_of_pos_with_module {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) {m : ℕ} (hm : 1 ≤ m)
    [Module (ZMod (ringChar K)) (extField K m)] (x : extField K m) :
    ∃ u v : extField K m, (∃ t : ℕ, (additiveEvalAddEnd K hA m ^ t) u = 0) ∧
      v ∈ Function.periodicPts (periodicPointMap K A m) ∧ u + v = x := by
  have _ : Finite (extField K m) := finite_extField K hm
  let Tm : Module.End (ZMod (ringChar K)) (extField K m) :=
    (additiveEvalAddEnd K hA m).toZModLinearMap (ringChar K)
  have hcod := (isCompl_eventuallyZeroSubmodule_periodicSubmodule Tm).codisjoint
  rw [Submodule.codisjoint_iff_exists_add_eq] at hcod
  obtain ⟨u, v, hu, hv, huv⟩ := hcod x
  refine ⟨u, v, ?_, hv, huv⟩
  obtain ⟨t, ht⟩ := mem_eventuallyZeroSubmodule.mp hu
  exact ⟨t, by rwa [← zmodLinearMap_additiveEvalAddEnd_pow_apply]⟩

/-- Fitting direct-sum decomposition of `extField K n` as a $\mathbb{Z}/p\mathbb{Z}$-module into
eventually-zero and periodic submodules under an additive polynomial $A \in K[X]$. -/
theorem isCompl_eventuallyZeroSubmodule_periodicSubmodule_extField
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ)
    [Module (ZMod (ringChar K)) (extField K n)] :
    IsCompl
      (eventuallyZeroSubmodule ((additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K)))
      (periodicSubmodule ((additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let T : Module.End (ZMod (ringChar K)) (extField K 0) :=
      (additiveEvalAddEnd K hA 0).toZModLinearMap (ringChar K)
    refine ⟨disjoint_eventuallyZeroSubmodule_periodicSubmodule T, ?_⟩
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    obtain ⟨m, hm, hxm⟩ := exists_pos_mem_extField_of_algebraicClosure (K := K) (x : _)
    obtain ⟨u, v, hu, hv, huv⟩ := @exists_add_eq_of_pos_with_module K _ _ A hA m hm
      (AddCommGroup.zmodModule (ringChar_nsmul_eq_zero_extField (K := K) m))
      ⟨(x : AlgebraicClosure K), hxm⟩
    have hmem0 (z : AlgebraicClosure K) : z ∈ extField K 0 :=
      mem_extField.mpr (by rw [pow_zero, pow_one])
    refine ⟨⟨(u : AlgebraicClosure K), hmem0 _⟩, ⟨(v : AlgebraicClosure K), hmem0 _⟩, ?_, ?_, ?_⟩
    · rw [mem_eventuallyZeroSubmodule]
      obtain ⟨t, ht⟩ := hu
      refine ⟨t, Subtype.ext ?_⟩
      have htu : aeval (u : AlgebraicClosure K) (A.polyIterate t) = 0 := by
        simpa only [coe_additiveEvalAddEnd_pow_apply, IntermediateField.coe_zero] using
          congrArg Subtype.val ht
      simpa only [coe_zmodLinearMap_pow_apply, IntermediateField.coe_zero] using htu
    · rw [mem_periodicSubmodule, Function.mem_periodicPts]
      obtain ⟨r, hr, hvr⟩ := Function.mem_periodicPts.mp hv
      refine ⟨r, hr, Subtype.ext ?_⟩
      have hTv : (T^[r] ⟨(v : AlgebraicClosure K), hmem0 _⟩ : AlgebraicClosure K) =
          ((periodicPointMap K A m)^[r] v : AlgebraicClosure K) := by
        have hT_eq : (T : extField K 0 → extField K 0) = periodicPointMap K A 0 := rfl
        rw [hT_eq, coe_periodicPointMap_iterate_apply, coe_periodicPointMap_iterate_apply]
      rw [hTv]
      exact congrArg Subtype.val hvr.eq
    · exact Subtype.ext (by simpa only [IntermediateField.coe_add] using congrArg Subtype.val huv)
  · have _ : Finite (extField K n) := finite_extField K hn
    exact isCompl_eventuallyZeroSubmodule_periodicSubmodule _

private lemma isCompl_eventuallyZeroExtAddSubgroup_of_module
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ)
    [Module (ZMod (ringChar K)) (extField K n)] :
    IsCompl (eventuallyZeroExtAddSubgroup K hA n) (periodicExtAddSubgroup K hA n) := by
  let T : Module.End (ZMod (ringChar K)) (extField K n) :=
    (additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K)
  have hc := isCompl_eventuallyZeroSubmodule_periodicSubmodule_extField K hA n
  have hW0 : (eventuallyZeroSubmodule T).toAddSubgroup = eventuallyZeroExtAddSubgroup K hA n := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_eventuallyZeroSubmodule, mem_eventuallyZeroExtAddSubgroup]
    dsimp only [T]
    simp only [Subtype.ext_iff, IntermediateField.coe_zero, coe_zmodLinearMap_pow_apply,
      coe_additiveEvalAddEnd_pow_apply]
  have hW1 : (periodicSubmodule T).toAddSubgroup = periodicExtAddSubgroup K hA n := by
    ext x
    rw [Submodule.mem_toAddSubgroup, mem_periodicSubmodule, mem_periodicExtAddSubgroup]
    rfl
  rw [← hW0, ← hW1]
  refine ⟨?_, ?_⟩
  · rw [AddSubgroup.disjoint_def]
    intro x hx0 hx1
    exact (Submodule.disjoint_def.mp hc.disjoint) x hx0 hx1
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨u, v, hu, hv, huv⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint x
    exact AddSubgroup.mem_sup.mpr ⟨u, hu, v, hv, huv⟩

/-- Direct-sum decomposition of `extField K n` into the additive subgroups of eventually-zero and
periodic points under an additive polynomial $A \in K[X]$. -/
theorem isCompl_eventuallyZeroExtAddSubgroup_periodicExtAddSubgroup
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) :
    IsCompl (eventuallyZeroExtAddSubgroup K hA n) (periodicExtAddSubgroup K hA n) :=
  @isCompl_eventuallyZeroExtAddSubgroup_of_module K _ _ A hA n
    (AddCommGroup.zmodModule (ringChar_nsmul_eq_zero_extField (K := K) n))

private lemma periodicPointCount_mul_natCard_of_module
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) [Module (ZMod (ringChar K)) (extField K n)] :
    periodicPointCount K A n * Nat.card (eventuallyZeroExtAddSubgroup K hA n) = Nat.card K ^ n := by
  have _ : Finite (extField K n) := finite_extField K hn
  let T : Module.End (ZMod (ringChar K)) (extField K n) :=
    (additiveEvalAddEnd K hA n).toZModLinearMap (ringChar K)
  have hmul := natCard_periodicSubmodule_mul_eventuallyZeroSubmodule T
  have hW0 : Nat.card (eventuallyZeroSubmodule T) =
      Nat.card (eventuallyZeroExtAddSubgroup K hA n) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rw [mem_eventuallyZeroSubmodule, mem_eventuallyZeroExtAddSubgroup]
    dsimp only [T]
    simp only [Subtype.ext_iff, IntermediateField.coe_zero, coe_zmodLinearMap_pow_apply,
      coe_additiveEvalAddEnd_pow_apply]
  have hW1 : Nat.card (periodicSubmodule T) = periodicPointCount K A n := rfl
  rwa [hW1, hW0, natCard_extField K hn] at hmul

/-- Product identity relating the periodic-point count and the cardinality of the eventually-zero
subgroup of `extField K n` for $n \ge 1$. -/
theorem periodicPointCount_mul_natCard_eventuallyZero
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) :
    periodicPointCount K A n * Nat.card (eventuallyZeroExtAddSubgroup K hA n) = Nat.card K ^ n :=
  @periodicPointCount_mul_natCard_of_module K _ _ A hA n hn
    (AddCommGroup.zmodModule (ringChar_nsmul_eq_zero_extField (K := K) n))

/-- The cardinality of `eventuallyZeroExtAddSubgroup K hA n` divides $|K|^n$ for $n \ge 1$. -/
theorem natCard_eventuallyZeroExtAddSubgroup_dvd
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (eventuallyZeroExtAddSubgroup K hA n) ∣ Nat.card K ^ n :=
  ⟨periodicPointCount K A n,
    by rw [mul_comm, periodicPointCount_mul_natCard_eventuallyZero K hA hn]⟩

/-- The cardinality of `eventuallyZeroExtAddSubgroup K hA n` is strictly positive for $n \ge 1$. -/
theorem natCard_eventuallyZeroExtAddSubgroup_pos
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < Nat.card (eventuallyZeroExtAddSubgroup K hA n) := by
  have _ : Finite (extField K n) := finite_extField K hn
  have _ : Nonempty (eventuallyZeroExtAddSubgroup K hA n) := ⟨0⟩
  exact Nat.card_pos

/-- Division formula for the periodic-point count $\pi_A(n)$ for $n \ge 1$. -/
theorem periodicPointCount_eq_div
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) :
    periodicPointCount K A n = Nat.card K ^ n / Nat.card (eventuallyZeroExtAddSubgroup K hA n) := by
  rw [← periodicPointCount_mul_natCard_eventuallyZero K hA hn,
    Nat.mul_div_cancel _ (natCard_eventuallyZeroExtAddSubgroup_pos K hA hn)]

/-- Reciprocal formula expressing `periodicPointRatio K A n` as the inverse cardinality of the
eventually-zero subgroup for $n \ge 1$. -/
theorem periodicPointRatio_eq_inv_natCard_eventuallyZero
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) :
    periodicPointRatio K A n = (Nat.card (eventuallyZeroExtAddSubgroup K hA n) : ℝ)⁻¹ := by
  have hmul : (periodicPointCount K A n : ℝ) *
      (Nat.card (eventuallyZeroExtAddSubgroup K hA n) : ℝ) = (Nat.card K : ℝ) ^ n := by
    exact_mod_cast periodicPointCount_mul_natCard_eventuallyZero K hA hn
  have hcard_ne : (Nat.card K : ℝ) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  have hw0_ne : (Nat.card (eventuallyZeroExtAddSubgroup K hA n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (natCard_eventuallyZeroExtAddSubgroup_pos K hA hn).ne'
  rw [periodicPointRatio_def, div_eq_iff hcard_ne, ← hmul,
    mul_comm (periodicPointCount K A n : ℝ), ← mul_assoc, inv_mul_cancel₀ hw0_ne, one_mul]

/-- Reciprocal formula for $\pi_A(n) / |K|^n$ in terms of the eventually-zero subgroup. -/
theorem periodicPointCount_div_eq_inv_natCard_eventuallyZero
    (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A)
    {n : ℕ} (hn : 1 ≤ n) :
    (periodicPointCount K A n : ℝ) / (Nat.card K : ℝ) ^ n =
      (Nat.card (eventuallyZeroExtAddSubgroup K hA n) : ℝ)⁻¹ :=
  periodicPointRatio_eq_inv_natCard_eventuallyZero K hA hn

end LinearStructureTheorem

/-! ### 3. Asymptotics of the Periodic-Point Proportion (`\label{thm:main3}`) -/

section MainTheoremThree

open Filter
open scoped Topology

/-- For the zero polynomial, $0$ is the unique periodic point in `extField K n`. -/
theorem periodicPointCount_zero (K : Type*) [Field K] [Finite K] (n : ℕ) :
    periodicPointCount K (0 : K[X]) n = 1 := by
  have hset : Function.periodicPts (periodicPointMap K (0 : K[X]) n) = ({0} : Set _) := by
    ext x
    constructor
    · rintro ⟨k, hk, hkx⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [Set.mem_singleton_iff, ← hkx.eq, Function.iterate_succ_apply']
      exact Subtype.ext (by simp [coe_periodicPointMap_apply])
    · intro hx
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨1, Nat.one_pos, Subtype.ext (by simp [coe_periodicPointMap_apply])⟩
  rw [periodicPointCount_def, hset]
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨0, rfl⟩, fun y ↦ Subtype.ext y.2⟩

/-- For the zero polynomial, the periodic-point proportion converges to $0$. -/
theorem tendsto_periodicPointRatio_zero (K : Type*) [Field K] [Finite K] :
    Tendsto (periodicPointRatio K (0 : K[X])) atTop (nhds 0) := by
  have h_eq : periodicPointRatio K (0 : K[X]) = fun n ↦ ((Nat.card K : ℝ)⁻¹) ^ n := by
    ext n
    rw [periodicPointRatio_def, periodicPointCount_zero, Nat.cast_one, one_div, inv_pow]
  rw [h_eq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast Finite.one_lt_card))

/-- For a nonzero exceptional additive polynomial $A = C\,a \cdot X^{\mathrm{ringChar}(K)^h}$,
every element of `extField K n` ($n \ge 1$) is periodic. -/
theorem periodicPointCount_eq_of_isExceptionalAdditive_ne_zero
    (K : Type*) [Field K] [Finite K] {A : K[X]} {a : K} {h : ℕ}
    (ha : a ≠ 0) (hA : A = C a * X ^ (ringChar K ^ h)) {n : ℕ} (hn : 1 ≤ n) :
    periodicPointCount K A n = Nat.card K ^ n := by
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  have _ : Fact (ringChar K).Prime := ⟨hp⟩
  have _ : CharP (AlgebraicClosure K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective (ringChar K)
  have _ : Finite (extField K n) := finite_extField K hn
  have hinj : Function.Injective (periodicPointMap K A n) := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    simp only [coe_periodicPointMap_apply, hA, map_mul, aeval_C, map_pow, aeval_X] at hval
    have ha' : algebraMap K (AlgebraicClosure K) a ≠ 0 :=
      (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr ha
    have hpow : (x : AlgebraicClosure K) ^ ringChar K ^ h =
        (y : AlgebraicClosure K) ^ ringChar K ^ h :=
      mul_left_cancel₀ ha' hval
    have hsub : ((x : AlgebraicClosure K) - (y : AlgebraicClosure K)) ^ ringChar K ^ h = 0 := by
      rw [sub_pow_char_pow, hpow, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
  have huniv : Function.periodicPts (periodicPointMap K A n) = Set.univ :=
    Set.eq_univ_iff_forall.mpr hinj.mem_periodicPts
  rw [periodicPointCount_def, huniv, Nat.card_congr (Equiv.Set.univ _), natCard_extField K hn]

/-- For a nonzero exceptional additive polynomial $A = C\,a \cdot X^{\mathrm{ringChar}(K)^h}$,
the periodic-point proportion converges to $1$. -/
theorem tendsto_periodicPointRatio_of_isExceptionalAdditive_ne_zero
    (K : Type*) [Field K] [Finite K] {A : K[X]} {a : K} {h : ℕ}
    (ha : a ≠ 0) (hA : A = C a * X ^ (ringChar K ^ h)) :
    Tendsto (periodicPointRatio K A) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard_ne : (Nat.card K : ℝ) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  rw [periodicPointRatio_def, periodicPointCount_eq_of_isExceptionalAdditive_ne_zero K ha hA hn,
    Nat.cast_pow, div_self hcard_ne]

private lemma natCard_rootSet_polyIterate_eq {K : Type*} [Field K] [Finite K]
    {A : K[X]}
    {h d : ℕ} (hsep : ∀ j : ℕ, ∃ Aⱼ : K[X], IsAdditivePoly K Aⱼ ∧ Aⱼ.Separable ∧
      Aⱼ.natDegree = ringChar K ^ (d * j) ∧ A.polyIterate j = Aⱼ ^ (ringChar K ^ (h * j)))
    (j : ℕ) :
    Nat.card ((A.polyIterate j).rootSet (AlgebraicClosure K)) = ringChar K ^ (d * j) := by
  have hp := CharP.prime_ringChar K
  obtain ⟨Aⱼ, _, hAⱼ_sep, hAⱼ_deg, hAj⟩ := hsep j
  have hpow_ne : ringChar K ^ (h * j) ≠ 0 := (pow_pos hp.pos _).ne'
  have hset : (A.polyIterate j).rootSet (AlgebraicClosure K) =
      Aⱼ.rootSet (AlgebraicClosure K) := by
    ext z
    simp only [mem_rootSet, ne_eq, not_false_eq_true, hAⱼ_sep.ne_zero, true_and, hAj,
      map_pow, pow_eq_zero_iff hpow_ne]
  rw [hset, Nat.card_eq_fintype_card,
    Polynomial.card_rootSet_eq_natDegree hAⱼ_sep (IsAlgClosed.splits _), hAⱼ_deg]

private lemma ker_pow_ascent_of_module {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) {M : ℕ} (hM : 1 ≤ M)
    [Module (ZMod (ringChar K)) (extField K M)] :
    ∃ N : ℕ, ∀ y : extField K M, (∃ t : ℕ, (additiveEvalAddEnd K hA M ^ t) y = 0) →
      aeval (y : AlgebraicClosure K) (A.polyIterate N) = 0 := by
  have _ : Finite (extField K M) := finite_extField K hM
  let TM : Module.End (ZMod (ringChar K)) (extField K M) :=
    (additiveEvalAddEnd K hA M).toZModLinearMap (ringChar K)
  refine ⟨(Module.End.ascent TM).toNat, fun y ⟨t, ht⟩ ↦ ?_⟩
  have hy_ez : y ∈ eventuallyZeroSubmodule TM := mem_eventuallyZeroSubmodule.mpr ⟨t, by
    simpa only [TM, zmodLinearMap_additiveEvalAddEnd_pow_apply] using ht⟩
  rw [eventuallyZeroSubmodule_eq_ker_pow_ascent TM, LinearMap.mem_ker] at hy_ez
  have hy_coe := congrArg Subtype.val hy_ez
  simpa only [TM, coe_zmodLinearMap_pow_apply, IntermediateField.coe_zero] using hy_coe

/-- For a non-exceptional additive polynomial $A \in K[X]$, the periodic-point proportion
$\pi_A(n) / |K|^n$ does not converge as $n \to \infty$. -/
theorem not_exists_tendsto_periodicPointRatio
    (K : Type*) [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    ¬ ∃ L : ℝ, Tendsto (periodicPointRatio K A) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  set p := ringChar K
  have hA0 : A ≠ 0 := ne_zero_of_not_exceptionalAdditive hne
  obtain ⟨h, d, hd, hsep⟩ := exists_separable_additive_polyIterate hA hne
  set M := splittingDegIter K A 1
  have hM_pos : 1 ≤ M := splittingDeg_pos K (A.polyIterate 1)
  have hroot_card := natCard_rootSet_polyIterate_eq hsep
  -- Subsequence 1: `n_i = M * p ^ i` gives `periodicPointRatio K A (M * p ^ i) → 0`
  let nseq : ℕ → ℕ := fun i ↦ M * p ^ i
  have hnseq_pos : ∀ i : ℕ, 1 ≤ nseq i := fun i ↦ Nat.mul_pos hM_pos (pow_pos hp.pos i)
  have hnseq_dvd : ∀ i : ℕ, splittingDegIter K A (p ^ i) ∣ nseq i := by
    intro i
    obtain ⟨k, _, hk⟩ := exists_splittingDegIter_eq_mul_char_pow hA hA0 (Nat.one_le_pow i p hp.pos)
    have hle : splittingDegIter K A (p ^ i) ≤ M * p ^ i := splittingDegIter_char_pow_le hA hA0 i
    rw [hk] at hle ⊢
    have hki : k ≤ i :=
      (Nat.pow_le_pow_iff_right hp.one_lt).mp (Nat.le_of_mul_le_mul_left hle hM_pos)
    exact Nat.mul_dvd_mul_left M (pow_dvd_pow p hki)
  have hnseq_bound : ∀ i : ℕ,
      periodicPointRatio K A (nseq i) ≤ ((p : ℝ)⁻¹) ^ (d * p ^ i) := by
    intro i
    have hsplit : ((A.polyIterate (p ^ i)).map (algebraMap K (extField K (nseq i)))).Splits :=
      (splittingDeg_dvd_iff (hnseq_pos i)).mp (hnseq_dvd i)
    have hmem : ∀ z ∈ (A.polyIterate (p ^ i)).rootSet (AlgebraicClosure K),
        z ∈ extField K (nseq i) :=
      (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp hsplit
    let ι : (A.polyIterate (p ^ i)).rootSet (AlgebraicClosure K) →
        eventuallyZeroExtAddSubgroup K hA (nseq i) := fun z ↦
      ⟨⟨z.1, hmem z.1 z.2⟩,
        (mem_eventuallyZeroExtAddSubgroup_iff_aeval hA).mpr ⟨p ^ i, (mem_rootSet.mp z.2).2⟩⟩
    have hι_inj : Function.Injective ι := fun z₁ z₂ hz ↦
      Subtype.ext (congrArg (fun u : extField K (nseq i) ↦ (u : AlgebraicClosure K))
        (congrArg Subtype.val hz))
    have _ : Finite (extField K (nseq i)) := finite_extField K (hnseq_pos i)
    have hcard_le : p ^ (d * p ^ i) ≤ Nat.card (eventuallyZeroExtAddSubgroup K hA (nseq i)) := by
      rw [← hroot_card (p ^ i)]
      exact Nat.card_le_card_of_injective ι hι_inj
    have hcard_real : (p : ℝ) ^ (d * p ^ i) ≤
        Nat.card (eventuallyZeroExtAddSubgroup K hA (nseq i)) := by
      exact_mod_cast hcard_le
    have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [periodicPointRatio_eq_inv_natCard_eventuallyZero K hA (hnseq_pos i), inv_pow]
    exact inv_anti₀ (pow_pos hp_real _) hcard_real
  have h_tend_zero : Tendsto (fun i ↦ periodicPointRatio K A (nseq i)) atTop (nhds 0) := by
    have h_zero : Tendsto (fun i : ℕ ↦ ((p : ℝ)⁻¹) ^ i) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_zero
      (fun i ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) fun i ↦ ?_
    refine (hnseq_bound i).trans (pow_le_pow_of_le_one (by positivity) ?_ ?_)
    · exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)).le
    · exact (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_mul_of_pos_left (p ^ i) hd)
  have hnseq_atTop : Tendsto nseq atTop atTop :=
    tendsto_atTop_mono (fun i ↦
      (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_mul_of_pos_left (p ^ i) hM_pos)) tendsto_id
  have hL0 : L = 0 := tendsto_nhds_unique (hL.comp hnseq_atTop) h_tend_zero
  -- Subsequence 2: `m_k = M * (k * p + 1)` gives `periodicPointRatio K A m_k ≥ p ^ (-(d * N)) > 0`
  obtain ⟨N, hN_kill⟩ := @ker_pow_ascent_of_module K _ _ A hA M hM_pos
    (AddCommGroup.zmodModule (ringChar_nsmul_eq_zero_extField (K := K) M))
  let mseq : ℕ → ℕ := fun k ↦ M * (k * p + 1)
  have hmseq_pos : ∀ k : ℕ, 1 ≤ mseq k := fun k ↦ Nat.mul_pos hM_pos (Nat.succ_pos _)
  have hmseq_cop : ∀ k : ℕ, Nat.Coprime (k * p + 1) p := fun k ↦
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left p k)).mp hdvd)).symm
  have hmseq_bound : ∀ k : ℕ,
      ((p : ℝ) ^ (d * N))⁻¹ ≤ periodicPointRatio K A (mseq k) := by
    intro k
    have hmem_M : ∀ x : eventuallyZeroExtAddSubgroup K hA (mseq k),
        (x.1 : AlgebraicClosure K) ∈ extField K M := by
      rintro ⟨x, hx⟩
      obtain ⟨t, ht⟩ := (mem_eventuallyZeroExtAddSubgroup_iff_aeval hA).mp hx
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rw [polyIterate_zero, aeval_X] at ht
        exact ht ▸ (extField K M).zero_mem
      · obtain ⟨s, _, hs⟩ := exists_splittingDegIter_eq_mul_char_pow hA hA0 ht_pos
        have hsplit : ((A.polyIterate t).map (algebraMap K (extField K (M * p ^ s)))).Splits :=
          hs ▸ splits_extField_splittingDeg K (A.polyIterate t)
        have hAt_ne : A.polyIterate t ≠ 0 := by
          obtain ⟨At, _, hAt_sep, _, hAt_eq⟩ := hsep t
          rw [hAt_eq]
          exact pow_ne_zero _ hAt_sep.ne_zero
        have hx_s : (x : AlgebraicClosure K) ∈ extField K (M * p ^ s) :=
          (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp hsplit _
            (mem_rootSet.mpr ⟨hAt_ne, ht⟩)
        have hgcd : Nat.gcd (M * p ^ s) (mseq k) = M := by
          dsimp only [mseq]
          rw [Nat.gcd_mul_left, ((hmseq_cop k).symm.pow_left s).gcd_eq_one, mul_one]
        have hinf : (x : AlgebraicClosure K) ∈ extField K (M * p ^ s) ⊓ extField K (mseq k) :=
          ⟨hx_s, x.2⟩
        rwa [extField_inf (Nat.mul_pos hM_pos (pow_pos hp.pos s)) (hmseq_pos k), hgcd] at hinf
    have hroot_N : ∀ x : eventuallyZeroExtAddSubgroup K hA (mseq k),
        (x.1 : AlgebraicClosure K) ∈ (A.polyIterate N).rootSet (AlgebraicClosure K) := by
      intro x
      obtain ⟨t, ht⟩ := (mem_eventuallyZeroExtAddSubgroup_iff_aeval hA).mp x.2
      have hy_N : aeval (x.1 : AlgebraicClosure K) (A.polyIterate N) = 0 :=
        hN_kill ⟨(x.1 : AlgebraicClosure K), hmem_M x⟩ ⟨t, Subtype.ext (by
          simpa only [coe_additiveEvalAddEnd_pow_apply, IntermediateField.coe_zero] using ht)⟩
      have hAN_ne : A.polyIterate N ≠ 0 := by
        obtain ⟨AN, _, hAN_sep, _, hAN_eq⟩ := hsep N
        rw [hAN_eq]
        exact pow_ne_zero _ hAN_sep.ne_zero
      exact mem_rootSet.mpr ⟨hAN_ne, hy_N⟩
    let j : eventuallyZeroExtAddSubgroup K hA (mseq k) →
        (A.polyIterate N).rootSet (AlgebraicClosure K) := fun x ↦ ⟨(x.1 : _), hroot_N x⟩
    have hj_inj : Function.Injective j := fun x₁ x₂ hx ↦ by
      have hval := congrArg
        (fun z : (A.polyIterate N).rootSet (AlgebraicClosure K) ↦ (z : AlgebraicClosure K)) hx
      exact Subtype.ext (Subtype.ext hval)
    have _ : Finite ((A.polyIterate N).rootSet (AlgebraicClosure K)) :=
      ((A.polyIterate N).rootSet_finite (AlgebraicClosure K)).to_subtype
    have hcard_le : Nat.card (eventuallyZeroExtAddSubgroup K hA (mseq k)) ≤ p ^ (d * N) := by
      rw [← hroot_card N]
      exact Nat.card_le_card_of_injective j hj_inj
    rw [periodicPointRatio_eq_inv_natCard_eventuallyZero K hA (hmseq_pos k), ← Nat.cast_pow]
    have hpos_w0 : (0 : ℝ) < Nat.card (eventuallyZeroExtAddSubgroup K hA (mseq k)) :=
      Nat.cast_pos.mpr (natCard_eventuallyZeroExtAddSubgroup_pos K hA (hmseq_pos k))
    exact inv_anti₀ hpos_w0 (by exact_mod_cast hcard_le)
  have hmseq_atTop : Tendsto mseq atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    calc k ≤ k * p := Nat.le_mul_of_pos_right k hp.pos
      _ ≤ k * p + 1 := Nat.le_succ _
      _ ≤ M * (k * p + 1) := Nat.le_mul_of_pos_left _ hM_pos
  have hL_ge : ((p : ℝ) ^ (d * N))⁻¹ ≤ L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hL.comp hmseq_atTop)
      (Eventually.of_forall hmseq_bound)
  have hpos_low : (0 : ℝ) < ((p : ℝ) ^ (d * N))⁻¹ := by
    have : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    positivity
  linarith

/-- Characterization of convergence of the periodic-point proportion $\pi_A(n) / |K|^n$ for
additive polynomials $A \in K[X]$ over a finite field $K$. -/
theorem theorem_main3 (K : Type*) [Field K] [Finite K] {A : K[X]} (hA : IsAdditivePoly K A) :
    ((∃ L : ℝ, Tendsto (periodicPointRatio K A) atTop (nhds L)) ↔
      IsExceptionalAdditive K A) ∧
    (A = 0 → Tendsto (periodicPointRatio K A) atTop (nhds 0)) ∧
    (∀ (a : K) (h : ℕ), a ≠ 0 → A = C a * X ^ (ringChar K ^ h) →
      Tendsto (periodicPointRatio K A) atTop (nhds 1)) := by
  refine ⟨⟨fun hex ↦ ?_, ?_⟩, ?_, ?_⟩
  · by_contra hne
    exact not_exists_tendsto_periodicPointRatio K hA hne hex
  · rintro ⟨a, h, rfl⟩
    rcases eq_or_ne a 0 with rfl | ha
    · rw [C_0, zero_mul]
      exact ⟨0, tendsto_periodicPointRatio_zero K⟩
    · exact ⟨1, tendsto_periodicPointRatio_of_isExceptionalAdditive_ne_zero K ha rfl⟩
  · rintro rfl
    exact tendsto_periodicPointRatio_zero K
  · exact fun _ _ ha hAeq ↦ tendsto_periodicPointRatio_of_isExceptionalAdditive_ne_zero K ha hAeq

end MainTheoremThree

end Papers.arxiv_2502_19141
