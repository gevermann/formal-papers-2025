module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.BiasedFriedgut
public import Papers.toc_v021a010.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 1): Biased Kneser Projections, Threshold Juntas, and Extended Juntas

This module formalizes the analytic core of Appendix A of Khot–Minzer–Safra (Theory of Computing
2025, `toc-v021a010`): Lemmas A.3 and A.4 (biased `2`-to-`1` projections), Claim A.7 (average
sensitivity bound via Russo–Margulis), Claims A.10 and A.11 (`3/4`-thresholded juntas), Definition
A.12 (extended juntas `EJ(x)`), and Lemma A.13 (consistency of extended juntas across `2`-to-`2`
constraints).

## Main definitions

* `Papers.«toc-v021a010».projSet`, `Papers.«toc-v021a010».kneserProjFamily`.
* `Papers.«toc-v021a010».juntaThreshold`, `Papers.«toc-v021a010».extendedJunta` (Definition A.12).

## Main results

* `Papers.«toc-v021a010».biasedMeasure_proj_ge` (Lemma A.3).
* `Papers.«toc-v021a010».exists_disjoint_proj_of_gt_half` (Lemma A.4).
* `Papers.«toc-v021a010».exists_bias_avgSens_le` (Claim A.7).
* `Papers.«toc-v021a010».juntaThreshold_three_fourths_close` (Claim A.10) and
  `Papers.«toc-v021a010».juntaThreshold_three_fourths_nonempty` (Claim A.11).
* `Papers.«toc-v021a010».extendedJunta_satisfies_twoToTwo` (Lemma A.13).
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.BitString Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators

/-! ### Auxiliary lemmas on `p`-biased set-family measure and projections (Lemmas A.3 & A.4) -/

private theorem bernoulliAverage_nonneg {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {h : (α → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) :
    0 ≤ bernoulliAverage p h := by
  simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0 hp1 (f := fun _ => 0) hh

private theorem biasedInfluence_nonneg {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : α) (f : (α → Bool) → Bool) :
    0 ≤ biasedInfluence p i f := by
  rw [biasedInfluence_eq_bernoulliAverage]
  refine bernoulliAverage_nonneg hp0 hp1 fun _ => ?_
  split_ifs <;> norm_num

/-- Project a subset `A : α → Bool` along `π : α → Γ`:
`(projSet π A) γ = true ↔ ∃ σ, π σ = γ ∧ A σ`. -/
def projSet {α Γ : Type*} [Fintype α] [DecidableEq Γ] (π : α → Γ) (A : α → Bool) (γ : Γ) : Bool :=
  decide (∃ σ : α, π σ = γ ∧ A σ = true)

/-- The projected Boolean family `π(ℱ) : (Γ → Bool) → Bool` (§A.4). -/
noncomputable def kneserProjFamily {α Γ : Type*} [Fintype α] [DecidableEq Γ] (π : α → Γ)
    (f : (α → Bool) → Bool) (H : Γ → Bool) : Bool :=
  @decide (∃ A : α → Bool, f A = true ∧ projSet π A = H) (Classical.propDecidable _)

/-- Helper: under a `2`-to-`1` map `π : α → Γ`, the `μ_q`-weight of `{A | projSet π A = H}` equals
the `μ_{1 - (1 - q)^2}`-weight of `H`. -/
private theorem sum_bernoulliWeight_projSet_eq {α Γ : Type*} [Fintype α] [Fintype Γ]
    [DecidableEq α] [DecidableEq Γ] {π : α → Γ}
    (hπ : ∀ γ : Γ, (Finset.univ.filter fun σ : α => π σ = γ).card = 2)
    (q : ℝ) (H : Γ → Bool) :
    ∑ A ∈ Finset.univ.filter (fun A : α → Bool => projSet π A = H), bernoulliWeight q A =
      bernoulliWeight (1 - (1 - q) ^ 2) H := by
  -- Factor `bernoulliWeight q A` over fibers `π⁻¹(γ)`!
  have hfiber_prod (A : α → Bool) :
      bernoulliWeight q A =
        ∏ γ : Γ, ∏ σ ∈ Finset.univ.filter (fun σ : α => π σ = γ),
          if A σ = true then q else 1 - q := by
    unfold bernoulliWeight
    rw [← Finset.prod_fiberwise_of_maps_to (g := π) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  -- For each fiber `γ`, pick its two distinct elements `σ₁, σ₂` via `Finset.card_eq_two`.
  have hfib_sum (γ : Γ) :
      ∑ u : {σ : α // π σ = γ} → Bool,
        (if decide (∃ σ : {σ : α // π σ = γ}, u σ = true) = H γ then
          ∏ σ : {σ : α // π σ = γ}, (if u σ = true then q else 1 - q)
        else 0) =
      if H γ = true then 1 - (1 - q) ^ 2 else 1 - (1 - (1 - q) ^ 2) := by
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.1 (hπ γ)
    have ha : π a = γ := by
      have hm : a ∈ Finset.univ.filter fun σ : α => π σ = γ := by rw [hset]; simp
      exact (Finset.mem_filter.1 hm).2
    have hb : π b = γ := by
      have hm : b ∈ Finset.univ.filter fun σ : α => π σ = γ := by rw [hset]; simp
      exact (Finset.mem_filter.1 hm).2
    let e : Bool ≃ {σ : α // π σ = γ} :=
      { toFun := fun t => if t then ⟨a, ha⟩ else ⟨b, hb⟩
        invFun := fun x => decide (x.1 = a)
        left_inv := fun t => by cases t <;> simp [hab.symm]
        right_inv := fun ⟨x, hx⟩ => by
          have hxab : x = a ∨ x = b := by
            have : x ∈ ({a, b} : Finset α) := hset ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
            simpa using this
          rcases hxab with rfl | rfl <;> simp [hab.symm] }
    let eFun : (Bool × Bool) ≃ ({σ : α // π σ = γ} → Bool) :=
      { toFun := fun p x => if x.1 = a then p.1 else p.2
        invFun := fun u => (u ⟨a, ha⟩, u ⟨b, hb⟩)
        left_inv := fun ⟨x, y⟩ => by simp [hab.symm]
        right_inv := fun u => funext fun ⟨x, hx⟩ => by
          have hxab : x = a ∨ x = b := by
            have : x ∈ ({a, b} : Finset α) := hset ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
            simpa using this
          rcases hxab with rfl | rfl <;> simp [hab.symm] }
    rw [← Equiv.sum_comp eFun]
    have hprod_eq (p : Bool × Bool) :
        ∏ σ : {σ : α // π σ = γ}, (if eFun p σ = true then q else 1 - q) =
          (if p.1 = true then q else 1 - q) * (if p.2 = true then q else 1 - q) := by
      rw [← Equiv.prod_comp e]
      simp [e, eFun, hab.symm]
    have hex_eq (p : Bool × Bool) :
        decide (∃ σ : {σ : α // π σ = γ}, eFun p σ = true) = (p.1 || p.2) := by
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨⟨x, hx⟩, hx1⟩
        have hxab : x = a ∨ x = b := by
          have : x ∈ ({a, b} : Finset α) := hset ▸ Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
          simpa using this
        rcases hxab with rfl | rfl
        · left; simpa [eFun] using hx1
        · right; simpa [eFun, hab.symm] using hx1
      · rintro (h1 | h2)
        · exact ⟨⟨a, ha⟩, by simpa [eFun] using h1⟩
        · exact ⟨⟨b, hb⟩, by simpa [eFun, hab.symm] using h2⟩
    simp_rw [hprod_eq, hex_eq]
    rw [Fintype.sum_prod_type]
    cases H γ <;> simp <;> ring
  -- Reassemble product over `γ : Γ` into a sum over `A : α → Bool` via `splitEquiv`!
  let splitEquiv : (α → Bool) ≃ (∀ γ : Γ, {σ : α // π σ = γ} → Bool) :=
    { toFun := fun A γ x => A x.1
      invFun := fun f σ => f (π σ) ⟨σ, rfl⟩
      left_inv := fun A => rfl
      right_inv := fun f => funext fun γ => funext fun ⟨σ, hσ⟩ => by subst hσ; rfl }
  unfold bernoulliWeight
  simp_rw [← hfib_sum]
  rw [Fintype.prod_sum]
  rw [← Equiv.sum_comp splitEquiv]
  have hpt (A : α → Bool) :
      (∏ γ : Γ,
        if decide (∃ σ : {σ : α // π σ = γ}, splitEquiv A γ σ = true) = H γ then
          ∏ σ : {σ : α // π σ = γ}, (if splitEquiv A γ σ = true then q else 1 - q)
        else 0) =
      if projSet π A = H then bernoulliWeight q A else 0 := by
    by_cases hH : projSet π A = H
    · rw [ite_eq_left hH, hfiber_prod A]
      refine Finset.prod_congr rfl fun γ _ => ?_
      have hγ : decide (∃ σ : {σ : α // π σ = γ}, splitEquiv A γ σ = true) = H γ := by
        rw [← hH]
        apply Bool.eq_iff_iff.2
        simp [projSet, splitEquiv]
      rw [ite_eq_left hγ]
      refine Finset.prod_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun σ hσ => ⟨⟨σ, (Finset.mem_filter.1 hσ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    · rw [ite_eq_right hH]
      have hex : ∃ γ : Γ, projSet π A γ ≠ H γ := by
        by_contra hall; push Not at hall; exact hH (funext hall)
      obtain ⟨γ, hγ⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ γ) (ite_eq_right ?_)
      intro heq
      apply hγ
      rw [← heq]
      apply Bool.eq_iff_iff.2
      simp [projSet, splitEquiv]
  simp_rw [hpt]
  rw [Finset.sum_filter]
  rfl

/-- **Lemma A.3**: for a `2`-to-`1` map `π : α → Γ` and `q ∈ [0, 1]`,
`μ_{1 - (1 - q)^2}(π(ℱ)) ≥ μ_q(ℱ)`. -/
theorem biasedMeasure_proj_ge {α Γ : Type*} [Fintype α] [Fintype Γ]
    [DecidableEq α] [DecidableEq Γ] {π : α → Γ}
    (hπ : ∀ γ : Γ, (Finset.univ.filter fun σ : α => π σ = γ).card = 2)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : (α → Bool) → Bool) :
    biasedMeasure q f ≤ biasedMeasure (1 - (1 - q) ^ 2) (kneserProjFamily π f) := by
  have hwt_nn (A : α → Bool) : 0 ≤ bernoulliWeight q A :=
    Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  have hbit (b : Bool) : bitVal ℝ b = if b = true then 1 else 0 := by cases b <;> simp [bitVal]
  have h1 : biasedMeasure (1 - (1 - q) ^ 2) (kneserProjFamily π f) =
      ∑ H ∈ Finset.univ.filter (fun H : Γ → Bool => kneserProjFamily π f H = true),
        bernoulliWeight (1 - (1 - q) ^ 2) H := by
    rw [biasedMeasure_eq_bernoulliAverage]
    unfold bernoulliAverage
    simp_rw [hbit, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  have h2 : biasedMeasure q f =
      ∑ A ∈ Finset.univ.filter (fun A : α → Bool => f A = true), bernoulliWeight q A := by
    rw [biasedMeasure_eq_bernoulliAverage]
    unfold bernoulliAverage
    simp_rw [hbit, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  rw [h1, h2]
  simp_rw [← sum_bernoulliWeight_projSet_eq hπ q]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun A _ _ => hwt_nn A)
    intro A hA
    have hfA : f A = true := (Finset.mem_filter.1 hA).2
    refine Finset.mem_biUnion.2 ⟨projSet π A, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    simp only [kneserProjFamily, decide_eq_true_eq]
    exact ⟨A, hfA, rfl⟩
  · intro H₁ _ H₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro A h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)

/-- **Lemma A.4**: if `f, f'` are set families of `μ_{1 - 1 / √2}`-measure strictly greater than
`1 / 2` and `π, π' : α → Γ` are `2`-to-`1` maps, then there exist `A ∈ f, A' ∈ f'` whose
projections `π(A)` and `π'(A')` are disjoint. -/
theorem exists_disjoint_proj_of_gt_half {α₁ α₂ Γ : Type*} [Fintype α₁] [Fintype α₂] [Finite Γ]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq Γ]
    {π₁ : α₁ → Γ} {π₂ : α₂ → Γ}
    (hπ₁ : ∀ γ : Γ, (Finset.univ.filter fun σ : α₁ => π₁ σ = γ).card = 2)
    (hπ₂ : ∀ γ : Γ, (Finset.univ.filter fun σ : α₂ => π₂ σ = γ).card = 2)
    (f₁ : (α₁ → Bool) → Bool) (f₂ : (α₂ → Bool) → Bool)
    (hf₁ : 1 / 2 < biasedMeasure (1 - 1 / Real.sqrt 2) f₁)
    (hf₂ : 1 / 2 < biasedMeasure (1 - 1 / Real.sqrt 2) f₂) :
    ∃ A₁ A₂, f₁ A₁ = true ∧ f₂ A₂ = true ∧
      ∀ γ : Γ, ¬(projSet π₁ A₁ γ = true ∧ projSet π₂ A₂ γ = true) := by
  let _ := Fintype.ofFinite Γ
  set q : ℝ := 1 - 1 / Real.sqrt 2
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq0 : 0 ≤ q := by
    dsimp only [q]
    have : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsqrt2_gt1.le (by positivity)
    linarith
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith
  have hq_sq : 1 - (1 - q) ^ 2 = 1 / 2 := by
    dsimp only [q]
    have : (1 - (1 - 1 / Real.sqrt 2)) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by ring
    rw [this, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hm₁ : 1 / 2 < biasedMeasure (1 / 2) (kneserProjFamily π₁ f₁) := by
    conv_rhs => rw [← hq_sq]
    exact hf₁.trans_le (biasedMeasure_proj_ge hπ₁ hq0 hq1 f₁)
  have hm₂ : 1 / 2 < biasedMeasure (1 / 2) (kneserProjFamily π₂ f₂) := by
    conv_rhs => rw [← hq_sq]
    exact hf₂.trans_le (biasedMeasure_proj_ge hπ₂ hq0 hq1 f₂)
  -- At bias `1 / 2`, `biasedMeasure (1/2) g = |{H | g H}| / 2 ^ |Γ|`, so both sets have
  -- size `> 2^|Γ| / 2`. Hence some `H` has `π₁(f₁) H = true` and `π₂(f₂) (!H) = true`.
  have hhalf' (g : (Γ → Bool) → Bool) :
      biasedMeasure (1 / 2) g =
        ((Finset.univ.filter fun H : Γ → Bool => g H = true).card : ℝ) /
          (Fintype.card (Γ → Bool) : ℝ) := by
    rw [biasedMeasure_eq_bernoulliAverage]
    unfold bernoulliAverage bernoulliWeight
    have hwt (H : Γ → Bool) : (∏ γ : Γ, if H γ = true then (1 / 2 : ℝ) else 1 - 1 / 2) =
        1 / (Fintype.card (Γ → Bool) : ℝ) := by
      have h1 : ∀ γ : Γ, (if H γ = true then (1 / 2 : ℝ) else 1 - 1 / 2) = (2 : ℝ)⁻¹ := fun γ => by
        cases H γ <;> norm_num
      simp_rw [h1, Finset.prod_const, Finset.card_univ, inv_pow, one_div, Fintype.card_fun,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hwt, ← Finset.mul_sum, one_div, inv_mul_eq_div]
    congr 1
    have hbit (b : Bool) : bitVal ℝ b = if b = true then 1 else 0 := by cases b <;> simp [bitVal]
    simp_rw [hbit, Finset.sum_boole]
  rw [hhalf'] at hm₁ hm₂
  set N := Fintype.card (Γ → Bool)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos (α := Γ → Bool)
  let S₁ := Finset.univ.filter fun H : Γ → Bool => kneserProjFamily π₁ f₁ H = true
  let S₂ := Finset.univ.filter fun H : Γ → Bool => kneserProjFamily π₂ f₂ (fun γ => !(H γ)) = true
  have hS₁ : (N : ℝ) / 2 < (S₁.card : ℝ) := by
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNpos).1 hm₁; linarith
  have hS₂_card : S₂.card =
      (Finset.univ.filter fun H : Γ → Bool => kneserProjFamily π₂ f₂ H = true).card := by
    let neg : (Γ → Bool) ≃ (Γ → Bool) :=
      { toFun := fun H γ => !(H γ), invFun := fun H γ => !(H γ),
        left_inv := fun H => funext fun γ => Bool.not_not _,
        right_inv := fun H => funext fun γ => Bool.not_not _ }
    refine Finset.card_bij (fun H _ => neg H)
      (fun H hH => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hH).2⟩)
      (fun _ _ _ _ h => neg.injective h)
      (fun H hH => ⟨neg H, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have : neg (neg H) = H := neg.apply_symm_apply H
        simpa [neg, this] using (Finset.mem_filter.1 hH).2⟩, neg.apply_symm_apply H⟩)
  have hS₂ : (N : ℝ) / 2 < (S₂.card : ℝ) := by
    rw [hS₂_card]
    have := (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hNpos).1 hm₂; linarith
  have hinter : (S₁ ∩ S₂).Nonempty := by
    refine Finset.card_pos.1 ?_
    have hu := Finset.card_union_add_card_inter S₁ S₂
    have hle : (S₁ ∪ S₂).card ≤ N := Finset.card_le_univ _
    have hgt : N < S₁.card + S₂.card := by
      have : (N : ℝ) < (S₁.card : ℝ) + (S₂.card : ℝ) := by linarith
      exact_mod_cast this
    omega
  obtain ⟨H, hH⟩ := hinter
  have hH₁ : kneserProjFamily π₁ f₁ H = true := (Finset.mem_filter.1 (Finset.mem_inter.1 hH).1).2
  have hH₂ : kneserProjFamily π₂ f₂ (fun γ => !(H γ)) = true :=
    (Finset.mem_filter.1 (Finset.mem_inter.1 hH).2).2
  obtain ⟨A₁, hfA₁, hproj₁⟩ := of_decide_eq_true (by simpa [kneserProjFamily] using hH₁)
  obtain ⟨A₂, hfA₂, hproj₂⟩ := of_decide_eq_true (by simpa [kneserProjFamily] using hH₂)
  refine ⟨A₁, A₂, hfA₁, hfA₂, fun γ ⟨h1, h2⟩ => ?_⟩
  rw [hproj₁] at h1
  rw [hproj₂] at h2
  simp [h1] at h2

/-! ### Claims A.7, A.10, A.11, Definition A.12, and Lemma A.13 -/

/-- **Claim A.7**: for any nonempty family `{f_x}_{x ∈ X}` of monotone Boolean functions and any
`p ∈ (0, 1)`, `δ > 0` with `p + δ < 1`, there exists `p' ∈ (p, p + δ)` such that
`𝔼_{x ∈ X}[as_{p'}(f_x)] ≤ 1 / δ`. -/
theorem exists_bias_avgSens_le {ι V : Type*} [Fintype ι] [DecidableEq ι]
    {X : Finset V} (hX : X.Nonempty) (f : V → (ι → Bool) → Bool) (hmono : ∀ x ∈ X, Monotone (f x))
    {p δ : ℝ} (hp0 : 0 ≤ p) (hδ : 0 < δ) (hpδ1 : p + δ ≤ 1) :
    ∃ p' : ℝ, p < p' ∧ p' < p + δ ∧
      (∑ x ∈ X, biasedAvgSens p' (f x)) / (X.card : ℝ) ≤ 1 / δ := by
  let g : ℝ → ℝ := fun q => (∑ x ∈ X, biasedMeasure q (f x)) / (X.card : ℝ)
  let g' : ℝ → ℝ := fun q => (∑ x ∈ X, biasedAvgSens q (f x)) / (X.card : ℝ)
  have hderiv (q : ℝ) : HasDerivAt g (g' q) q := by
    have hsum : HasDerivAt (fun r => ∑ x ∈ X, biasedMeasure r (f x))
        (∑ x ∈ X, biasedAvgSens q (f x)) q :=
      HasDerivAt.fun_sum fun x hx => hasDerivAt_biasedMeasure_of_monotone (hmono x hx) q
    exact hsum.div_const (X.card : ℝ)
  have hlt : p < p + δ := by linarith
  have hcont : ContinuousOn g (Set.Icc p (p + δ)) :=
    fun q _ => (hderiv q).continuousAt.continuousWithinAt
  have hdiff : ∀ q ∈ Set.Ioo p (p + δ), HasDerivAt g (g' q) q := fun q _ => hderiv q
  obtain ⟨p', ⟨hp'1, hp'2⟩, hmvt⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hdiff
  refine ⟨p', hp'1, hp'2, ?_⟩
  change g' p' ≤ 1 / δ
  rw [hmvt, add_sub_cancel_left]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.2 hX
  have hg_le1 : g (p + δ) ≤ 1 := by
    dsimp only [g]
    rw [div_le_one hXpos]
    calc ∑ x ∈ X, biasedMeasure (p + δ) (f x)
        ≤ ∑ _x ∈ X, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
            rw [biasedMeasure_eq_bernoulliAverage]
            simpa only [bernoulliAverage_const] using
              bernoulliAverage_mono (by linarith) hpδ1 (g := fun _ => (1 : ℝ))
                fun y => by cases f x y <;> norm_num
      _ = (X.card : ℝ) := by simp
  have hg_nn : 0 ≤ g p := by
    dsimp only [g]
    refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) hXpos.le
    exact bernoulliAverage_nonneg hp0 (by linarith) fun y => by cases f x y <;> norm_num
  linarith

/-- Conditional `p`-biased measure of `f` after fixing coordinates on `J : Finset ι` to
`A : ι → Bool`: `Pr_{R ⊆ ι \ J}[f (merge J A R) = true]`. -/
@[expose] noncomputable def condBiasedMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → Bool) (J : Finset ι) (A : ι → Bool) : ℝ :=
  bernoulliAverage p fun R => bitVal ℝ (f fun i => if i ∈ J then A i else R i)

/-- Expansion of `condBiasedMeasure` as a `bernoulliAverage`. -/
theorem condBiasedMeasure_eq_bernoulliAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → Bool) (J : Finset ι) (A : ι → Bool) :
    condBiasedMeasure p f J A =
      bernoulliAverage p fun R => bitVal ℝ (f fun i => if i ∈ J then A i else R i) :=
  rfl

/-- The thresholded junta family `[f]_θ` on coordinate set `J` (§A.4). -/
noncomputable def juntaThreshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p θ : ℝ) (f : (ι → Bool) → Bool) (J : Finset ι) (x : ι → Bool) : Bool :=
  decide (θ < condBiasedMeasure p f J x)

/-- Product factorization identity for `bernoulliAverage`: averaging over `x` equals averaging over
`A` (used on `J`) and `R` (used on `Jᶜ`) independently! -/
private theorem bernoulliAverage_split_J {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (J : Finset ι) (h : (ι → Bool) → ℝ) :
    bernoulliAverage p h =
      bernoulliAverage p fun A => bernoulliAverage p fun R =>
        h (fun i => if i ∈ J then A i else R i) := by
  -- Use independence of coordinates `J` and `Jᶜ`: `w(x) = w_J(x|_J) * w_{Jᶜ}(x|_{Jᶜ})`.
  have hsum_w (S : Finset ι) :
      ∑ x : {i : ι // i ∈ S} → Bool,
        ∏ i : {i : ι // i ∈ S}, (if x i = true then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum
      (fun (_ : {i : ι // i ∈ S}) (b : Bool) => if b = true then p else 1 - p)]
    refine Finset.prod_eq_one fun _ _ => by simp
  let split : (ι → Bool) ≃ ({i : ι // i ∈ J} → Bool) × ({i : ι // i ∉ J} → Bool) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun u i => if h : i ∈ J then u.1 ⟨i, h⟩ else u.2 ⟨i, h⟩
      left_inv := fun x => funext fun i => by by_cases h : i ∈ J <;> simp [h]
      right_inv := fun ⟨u₁, u₂⟩ => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  have hw_split (x : ι → Bool) :
      bernoulliWeight p x =
        (∏ i : {i : ι // i ∈ J}, (if x i.1 = true then p else 1 - p)) *
        (∏ i : {i : ι // i ∉ J}, (if x i.1 = true then p else 1 - p)) := by
    unfold bernoulliWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
    congr 1
    · exact (Finset.prod_coe_sort (Finset.univ.filter (· ∈ J)) _).symm.trans
        (Finset.prod_congr rfl fun _ _ => rfl) |> fun h' => by
          convert h' using 1
          refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp) _ _ fun _ => rfl
    · refine (Finset.prod_coe_sort (Finset.univ.filter (· ∉ J)) _).symm.trans ?_
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => by simp) _ _ fun _ => rfl
  -- Expand RHS via `split` on both `A` and `R`: the unused halves sum to `1`!
  have hmerge (A R : ι → Bool) :
      (fun i => if i ∈ J then A i else R i) = split.symm ((split A).1, (split R).2) := by
    funext i; by_cases h : i ∈ J <;> simp [split, h]
  have hRHS :
      bernoulliAverage p
        (fun A => bernoulliAverage p fun R => h (fun i => if i ∈ J then A i else R i)) =
      ∑ u₁ : {i : ι // i ∈ J} → Bool, ∑ u₂ : {i : ι // i ∉ J} → Bool,
        (∏ i : {i : ι // i ∈ J}, (if u₁ i = true then p else 1 - p)) *
        (∏ i : {i : ι // i ∉ J}, (if u₂ i = true then p else 1 - p)) *
        h (split.symm (u₁, u₂)) := by
    unfold bernoulliAverage
    simp_rw [hmerge]
    rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
    have hinner (a₁ : {i : ι // i ∈ J} → Bool) :
        ∑ R : ι → Bool, bernoulliWeight p R * h (split.symm (a₁, (split R).2)) =
          ∑ u₂ : {i : ι // i ∉ J} → Bool,
            (∏ i : {i : ι // i ∉ J}, (if u₂ i = true then p else 1 - p)) *
              h (split.symm (a₁, u₂)) := by
      rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      have hws (r₁ : {i : ι // i ∈ J} → Bool) (r₂ : {i : ι // i ∉ J} → Bool) :
          bernoulliWeight p (split.symm (r₁, r₂)) =
            (∏ i : {i : ι // i ∈ J}, (if r₁ i = true then p else 1 - p)) *
            (∏ i : {i : ι // i ∉ J}, (if r₂ i = true then p else 1 - p)) := by
        rw [hw_split]; congr 1 <;> refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [split, hi]
      simp_rw [hws]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      have hf : ∑ r₁ : {i : ι // i ∈ J} → Bool,
          (∏ i : {i : ι // i ∈ J}, (if r₁ i = true then p else 1 - p)) *
          (∏ i : {i : ι // i ∉ J}, (if u₂ i = true then p else 1 - p)) *
            h (split.symm (a₁, u₂)) =
          (∑ r₁ : {i : ι // i ∈ J} → Bool,
            ∏ i : {i : ι // i ∈ J}, (if r₁ i = true then p else 1 - p)) *
          ((∏ i : {i : ι // i ∉ J}, (if u₂ i = true then p else 1 - p)) *
            h (split.symm (a₁, u₂))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hf, hsum_w J, one_mul]
    simp_rw [Equiv.apply_symm_apply, hinner]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    have hws (a₂ : {i : ι // i ∉ J} → Bool) :
        bernoulliWeight p (split.symm (u₁, a₂)) =
          (∏ i : {i : ι // i ∈ J}, (if u₁ i = true then p else 1 - p)) *
          (∏ i : {i : ι // i ∉ J}, (if a₂ i = true then p else 1 - p)) := by
      rw [hw_split]; congr 1 <;> refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [split, hi]
    simp_rw [hws, ← Finset.sum_mul]
    have hsum2 : ∑ a₂ : {i : ι // i ∉ J} → Bool,
        (∏ i : {i : ι // i ∈ J}, (if u₁ i = true then p else 1 - p)) *
        (∏ i : {i : ι // i ∉ J}, (if a₂ i = true then p else 1 - p)) =
        ∏ i : {i : ι // i ∈ J}, (if u₁ i = true then p else 1 - p) := by
      rw [← Finset.mul_sum]
      have hnot : ∑ a₂ : {i : ι // i ∉ J} → Bool,
          ∏ i : {i : ι // i ∉ J}, (if a₂ i = true then p else 1 - p) = 1 := by
        rw [← Fintype.prod_sum
          (fun (_ : {i : ι // i ∉ J}) (b : Bool) => if b = true then p else 1 - p)]
        refine Finset.prod_eq_one fun _ _ => by simp
      rw [hnot, mul_one]
    rw [hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hRHS]
  unfold bernoulliAverage
  rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
  rw [hw_split]
  congr 1; congr 1 <;> refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [split, hi]

/-- The majority junta `[f]_{1/2}` on `J` minimizes `p`-biased disagreement with `f` among all
functions depending only on `J`. -/
theorem juntaThreshold_half_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : (ι → Bool) → Bool) (J : Finset ι)
    (hg : DependsOn g (J : Set ι)) :
    bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (1 / 2) f J x then 1 else 0) ≤
      bernoulliAverage p (fun x => if f x ≠ g x then 1 else 0) := by
  conv_lhs => rw [bernoulliAverage_split_J p J]
  conv_rhs => rw [bernoulliAverage_split_J p J]
  refine bernoulliAverage_mono hp0 hp1 fun A => ?_
  have hmerge_g (R : ι → Bool) : g (fun i => if i ∈ J then A i else R i) = g A :=
    hg fun i hi => by simp [Finset.mem_coe.1 hi]
  have hmerge_j (R : ι → Bool) :
      juntaThreshold p (1 / 2) f J (fun i => if i ∈ J then A i else R i) =
        juntaThreshold p (1 / 2) f J A := by
    have hcb : condBiasedMeasure p f J (fun i => if i ∈ J then A i else R i) =
        condBiasedMeasure p f J A := by
      unfold condBiasedMeasure
      congr 1; funext R'; congr 2; funext i; by_cases hi : i ∈ J <;> simp [hi]
    rw [juntaThreshold, juntaThreshold, hcb]
  simp_rw [hmerge_g, hmerge_j]
  set μ := condBiasedMeasure p f J A
  have hμ_eq : bernoulliAverage p
      (fun R => if f (fun i => if i ∈ J then A i else R i) ≠ false then (1 : ℝ) else 0) = μ := by
    unfold μ condBiasedMeasure
    congr 1; funext R
    cases f (fun i => if i ∈ J then A i else R i) <;> simp [bitVal]
  have h1μ_eq : bernoulliAverage p
      (fun R => if f (fun i => if i ∈ J then A i else R i) ≠ true then (1 : ℝ) else 0) =
      1 - μ := by
    have hadd : bernoulliAverage p
          (fun R => if f (fun i => if i ∈ J then A i else R i) ≠ true then (1 : ℝ) else 0) +
        bernoulliAverage p
          (fun R => if f (fun i => if i ∈ J then A i else R i) ≠ false then (1 : ℝ) else 0) =
          1 := by
      rw [← bernoulliAverage_add]
      have h1 : ∀ R : ι → Bool,
          (if f (fun i => if i ∈ J then A i else R i) ≠ true then (1 : ℝ) else 0) +
          (if f (fun i => if i ∈ J then A i else R i) ≠ false then (1 : ℝ) else 0) = 1 :=
        fun R => by cases f _ <;> norm_num
      simp_rw [h1, bernoulliAverage_const]
    linarith [hμ_eq]
  unfold juntaThreshold
  change bernoulliAverage p
    (fun R => if f (fun i => if i ∈ J then A i else R i) ≠ decide (1 / 2 < μ) then (1 : ℝ) else 0) ≤
    _
  by_cases hgt : 1 / 2 < μ
  · rw [decide_eq_true hgt, h1μ_eq]
    cases g A
    · rw [hμ_eq]; linarith
    · rw [h1μ_eq]
  · rw [decide_eq_false hgt, hμ_eq]
    cases g A
    · rw [hμ_eq]
    · rw [h1μ_eq]; linarith

/-- **Claim A.10**: if `f` is `η`-close to a junta on `J`, then `μ_p(f Δ [f]_{3/4}) ≤ 5 η`. -/
theorem juntaThreshold_three_fourths_close {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p η : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f g : (ι → Bool) → Bool) (J : Finset ι)
    (hg : DependsOn g (J : Set ι))
    (hclose : bernoulliAverage p (fun x => if f x ≠ g x then 1 else 0) ≤ η) :
    bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (3 / 4) f J x then 1 else 0) ≤
      5 * η := by
  have hhalf :
      bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (1 / 2) f J x then 1 else 0) ≤ η :=
    (juntaThreshold_half_optimal hp0 hp1 f g J hg).trans hclose
  -- Bound `Pr[juntaThreshold (1/2) ≠ juntaThreshold (3/4)] ≤ 4 * η`!
  have hmid :
      bernoulliAverage p (fun x =>
        if juntaThreshold p (1 / 2) f J x ≠ juntaThreshold p (3 / 4) f J x then 1 else 0) ≤
        4 * η := by
    have h4 :
        bernoulliAverage p (fun A =>
          (1 / 4 : ℝ) *
            (if juntaThreshold p (1 / 2) f J A ≠ juntaThreshold p (3 / 4) f J A then 1 else 0)) ≤
        bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (1 / 2) f J x then 1 else 0) := by
      conv_rhs => rw [bernoulliAverage_split_J p J]
      refine bernoulliAverage_mono hp0 hp1 fun A => ?_
      have hmerge_j (R : ι → Bool) :
          juntaThreshold p (1 / 2) f J (fun i => if i ∈ J then A i else R i) =
            juntaThreshold p (1 / 2) f J A := by
        have hcb : condBiasedMeasure p f J (fun i => if i ∈ J then A i else R i) =
            condBiasedMeasure p f J A := by
          unfold condBiasedMeasure
          congr 1; funext R'; congr 2; funext i; by_cases hi : i ∈ J <;> simp [hi]
        rw [juntaThreshold, juntaThreshold, hcb]
      simp_rw [hmerge_j]
      by_cases hne : juntaThreshold p (1 / 2) f J A ≠ juntaThreshold p (3 / 4) f J A
      · rw [ite_eq_left hne, mul_one]
        set μ := condBiasedMeasure p f J A
        have hgt12 : 1 / 2 < μ := by
          by_contra hle; apply hne
          have hle34 : ¬(3 / 4 < μ) := by linarith
          rw [juntaThreshold, juntaThreshold]
          change decide (1 / 2 < μ) = decide (3 / 4 < μ)
          rw [decide_eq_false hle, decide_eq_false hle34]
        have hle34 : μ ≤ 3 / 4 := by
          by_contra hgt34; push Not at hgt34; apply hne
          rw [juntaThreshold, juntaThreshold]
          change decide (1 / 2 < μ) = decide (3 / 4 < μ)
          rw [decide_eq_true hgt12, decide_eq_true hgt34]
        have h1μ : bernoulliAverage p (fun R =>
            if f (fun i => if i ∈ J then A i else R i) ≠ true then (1 : ℝ) else 0) = 1 - μ := by
          have hμ' : bernoulliAverage p (fun R =>
              if f (fun i => if i ∈ J then A i else R i) ≠ false then (1 : ℝ) else 0) = μ := by
            unfold μ condBiasedMeasure; congr 1; funext R; cases f _ <;> simp [bitVal]
          have hadd : bernoulliAverage p (fun R =>
              if f (fun i => if i ∈ J then A i else R i) ≠ true then (1 : ℝ) else 0) +
              bernoulliAverage p (fun R =>
                if f (fun i => if i ∈ J then A i else R i) ≠ false then (1 : ℝ) else 0) = 1 := by
            rw [← bernoulliAverage_add]
            have h1 : ∀ R : ι → Bool,
                (if f (fun i => if i ∈ J then A i else R i) ≠ true then (1 : ℝ) else 0) +
                (if f (fun i => if i ∈ J then A i else R i) ≠ false then (1 : ℝ) else 0) = 1 :=
              fun R => by cases f _ <;> norm_num
            simp_rw [h1, bernoulliAverage_const]
          linarith
        have hj12 : juntaThreshold p (1 / 2) f J A = true := decide_eq_true hgt12
        rw [hj12, h1μ]
        linarith
      · rw [ite_eq_right hne, mul_zero]
        refine bernoulliAverage_nonneg hp0 hp1 fun _ => ?_
        split_ifs <;> norm_num
    rw [bernoulliAverage_const_mul] at h4
    linarith
  -- Triangle inequality: `1[f ≠ j34] ≤ 1[f ≠ j12] + 1[j12 ≠ j34]`.
  have htri :
      bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (3 / 4) f J x then 1 else 0) ≤
        bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (1 / 2) f J x then 1 else 0) +
        bernoulliAverage p (fun x =>
          if juntaThreshold p (1 / 2) f J x ≠ juntaThreshold p (3 / 4) f J x then 1 else 0) := by
    rw [← bernoulliAverage_add]
    refine bernoulliAverage_mono hp0 hp1 fun x => ?_
    cases f x <;> cases juntaThreshold p (1 / 2) f J x <;>
      cases juntaThreshold p (3 / 4) f J x <;> norm_num
  linarith

/-- **Claim A.11**: if `μ_p(f) ≥ ε / 2` and `μ_p(f Δ [f]_{3/4}) ≤ 5 η` with `5 η < ε / 2`, then
there exists `A : ι → Bool` with `condBiasedMeasure p f J A > 3 / 4`. -/
theorem juntaThreshold_three_fourths_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ε η : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (f : (ι → Bool) → Bool) (J : Finset ι)
    (hmeas : ε / 2 ≤ biasedMeasure p f) (h5η : 5 * η < ε / 2)
    (hclose : bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (3 / 4) f J x then 1 else 0) ≤
      5 * η) :
    ∃ A : ι → Bool, 3 / 4 < condBiasedMeasure p f J A := by
  by_contra hall
  push Not at hall
  have hfalse (x : ι → Bool) : juntaThreshold p (3 / 4) f J x = false :=
    decide_eq_false (not_lt.2 (hall x))
  have heq : bernoulliAverage p (fun x => if f x ≠ juntaThreshold p (3 / 4) f J x then 1 else 0) =
      biasedMeasure p f := by
    rw [biasedMeasure_eq_bernoulliAverage]
    congr 1; funext x; rw [hfalse x]; cases f x <;> simp [bitVal]
  rw [heq] at hclose
  linarith

/-- **Definition A.12**: the extended junta `EJ(f) = J ∪ {σ | Infl_σ(f) ≥ 2 ^ (-10 k)}`. -/
@[expose] noncomputable def extendedJunta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → Bool) (J : Finset ι) (k : ℕ) : Finset ι :=
  J ∪ Finset.univ.filter fun i => (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f

/-- Size upper bound on `extendedJunta`: `|EJ| ≤ |J| + as_p(f) * 2 ^ (10 k)`. -/
theorem card_extendedJunta_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : (ι → Bool) → Bool) (J : Finset ι) (k : ℕ) :
    ((extendedJunta p f J k).card : ℝ) ≤ (J.card : ℝ) + biasedAvgSens p f * (2 : ℝ) ^ (10 * k) := by
  have hcard : (extendedJunta p f J k).card ≤
      J.card + (Finset.univ.filter fun i =>
        (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f).card :=
    Finset.card_union_le _ _
  have hmarkov :
      ((Finset.univ.filter fun i =>
          (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f).card : ℝ) *
        (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedAvgSens p f := by
    rw [biasedAvgSens_eq_sum]
    calc _ = ∑ _i ∈ Finset.univ.filter (fun i =>
              (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f),
              (2 : ℝ) ^ (-(10 * (k : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i =>
            (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f),
            biasedInfluence p i f :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i : ι, biasedInfluence p i f :=
            Finset.sum_le_univ_sum_of_nonneg fun i => biasedInfluence_nonneg hp0 hp1 i f
  have hinv : (2 : ℝ) ^ (-(10 * (k : ℤ))) = ((2 : ℝ) ^ (10 * k))⁻¹ := by
    rw [zpow_neg, show (10 * (k : ℤ)) = ((10 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  have hfilt_le :
      ((Finset.univ.filter fun i =>
          (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f).card : ℝ) ≤
        biasedAvgSens p f * (2 : ℝ) ^ (10 * k) := by
    have hmarkov' :
        ((Finset.univ.filter fun i =>
            (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f).card : ℝ) *
          ((2 : ℝ) ^ (10 * k))⁻¹ ≤ biasedAvgSens p f := by
      rwa [← hinv]
    exact (mul_inv_le_iff₀ (by positivity)).1 hmarkov'
  have hcast : ((extendedJunta p f J k).card : ℝ) ≤
      (J.card : ℝ) + ((Finset.univ.filter fun i =>
        (2 : ℝ) ^ (-(10 * (k : ℤ))) ≤ biasedInfluence p i f).card : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Clean exact telescoping bound: forcing coordinates in `W` (disjoint from `U`) to `false` drops
`condBiasedMeasure` by at most `(∑ σ ∈ W, Infl_σ(f)) / ((min p (1 - p)) ^ |U| * (1 - p) ^ |W|)`. -/
private theorem condBiasedMeasure_force_false_ge_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → Bool)
    (U W : Finset ι) (hUW : Disjoint U W) (B : ι → Bool) (hBW : ∀ i ∈ W, B i = false) :
    condBiasedMeasure p f U B -
        (∑ σ ∈ W, biasedInfluence p σ f) / ((min p (1 - p)) ^ U.card * (1 - p) ^ W.card) ≤
      condBiasedMeasure p f (U ∪ W) B := by
  -- Induction on `W`! At each `insert σ W'`, the current fixed set `U ∪ W'` has `U`-part `B|_U` and
  -- `W'`-part ALL `false`, so its weight is `≥ (min p (1-p))^|U| * (1-p)^|W'| ≥ (min p (1-p))^|U| *
  -- (1-p)^|insert σ W'|`!
  induction W using Finset.induction_on with
  | empty => simp
  | @insert σ W' hσW' ih =>
    have hUW' : Disjoint U W' := hUW.mono_right (Finset.subset_insert σ W')
    have hσU : σ ∉ U := Finset.disjoint_right.1 hUW (Finset.mem_insert_self σ W')
    have hBW' : ∀ i ∈ W', B i = false := fun i hi => hBW i (Finset.mem_insert_of_mem hi)
    have hBσ : B σ = false := hBW σ (Finset.mem_insert_self σ W')
    have hih := ih hUW' hBW'
    -- One-step drop from `U ∪ W'` to `insert σ (U ∪ W') = U ∪ insert σ W'`.
    set U₀ := U ∪ W'
    have hσU₀ : σ ∉ U₀ := by simp [U₀, hσU, hσW']
    have hdiff : condBiasedMeasure p f U₀ B - condBiasedMeasure p f (insert σ U₀) B ≤
        bernoulliAverage p fun R =>
          if f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ true) ≠
             f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ false)
          then (1 : ℝ) else 0 := by
      unfold condBiasedMeasure
      rw [← bernoulliAverage_sub]
      refine bernoulliAverage_mono hp0.le hp1.le fun R => ?_
      set x : ι → Bool := fun i => if i ∈ U₀ then B i else R i
      have hsame_false : (fun i => if i ∈ insert σ U₀ then B i else R i) =
          Function.update x σ false := by
        funext i; by_cases hiσ : i = σ <;> simp [x, hiσ, hBσ]
      rw [hsame_false]
      by_cases hRσ : R σ = true
      · have hsame_true : x = Function.update x σ true := by
          funext i; by_cases hiσ : i = σ <;> simp [x, hiσ, hσU₀, hRσ]
        conv_lhs => arg 1; arg 2; rw [hsame_true]
        cases f (Function.update x σ true) <;> cases f (Function.update x σ false) <;>
          simp [bitVal]
      · have hRσf : R σ = false := Bool.eq_false_iff.2 hRσ
        have hsame_f : x = Function.update x σ false := by
          funext i; by_cases hiσ : i = σ <;> simp [x, hiσ, hσU₀, hRσf]
        conv_lhs => arg 1; arg 2; rw [hsame_f]
        rw [sub_self]; split_ifs <;> norm_num
    have hlow_wt : (min p (1 - p)) ^ U.card * (1 - p) ^ W'.card ≤
        bernoulliAverage p (fun A => if ∀ i ∈ U₀, A i = B i then (1 : ℝ) else 0) := by
      have hexact :
          bernoulliAverage p (fun A => if ∀ i ∈ U₀, A i = B i then (1 : ℝ) else 0) =
            ∏ i ∈ U₀, (if B i = true then p else 1 - p) := by
        unfold bernoulliAverage bernoulliWeight
        have hpt (A : ι → Bool) :
            (∏ i : ι, (if A i = true then p else 1 - p)) *
              (if ∀ i ∈ U₀, A i = B i then (1 : ℝ) else 0) =
            ∏ i : ι, (if i ∈ U₀ then (if A i = B i then (if B i = true then p else 1 - p) else 0)
                      else (if A i = true then p else 1 - p)) := by
          by_cases hall : ∀ i ∈ U₀, A i = B i
          · rw [ite_eq_left hall, mul_one]
            refine Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ U₀ <;> simp [hi, hall]
          · rw [ite_eq_right hall, mul_zero]
            push Not at hall; obtain ⟨i, hiU, hine⟩ := hall
            exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiU, hine])).symm
        simp_rw [hpt]
        rw [← Fintype.prod_sum
          (fun (i : ι) (b : Bool) =>
            if i ∈ U₀ then (if b = B i then (if B i = true then p else 1 - p) else 0)
            else (if b = true then p else 1 - p))]
        have hfac (i : ι) :
            ∑ b : Bool, (if i ∈ U₀ then (if b = B i then (if B i = true then p else 1 - p) else 0)
                         else (if b = true then p else 1 - p)) =
            if i ∈ U₀ then (if B i = true then p else 1 - p) else 1 := by
          by_cases hi : i ∈ U₀
          · cases B i <;> simp [hi]
          · simp [hi]
        simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]
      rw [hexact, Finset.prod_union hUW']
      refine mul_le_mul ?_ ?_ (pow_nonneg (by linarith) _)
        (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
      · calc (min p (1 - p)) ^ U.card = ∏ _i ∈ U, min p (1 - p) := (Finset.prod_const _).symm
          _ ≤ ∏ i ∈ U, (if B i = true then p else 1 - p) :=
              Finset.prod_le_prod₀ (fun _ _ => le_min hp0.le (by linarith))
                (fun i _ => by split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _])
      · have hW'eq : ∏ i ∈ W', (if B i = true then p else 1 - p) = (1 - p) ^ W'.card := by
          calc _ = ∏ _i ∈ W', (1 - p) := Finset.prod_congr rfl fun i hi => by simp [hBW' i hi]
            _ = (1 - p) ^ W'.card := Finset.prod_const _
        rw [hW'eq]
    have hpiv_le :
        (bernoulliAverage p fun A => if ∀ i ∈ U₀, A i = B i then (1 : ℝ) else 0) *
          (bernoulliAverage p fun R =>
            if f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ true) ≠
               f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ false)
            then (1 : ℝ) else 0) ≤ biasedInfluence p σ f := by
      rw [biasedInfluence_eq_bernoulliAverage]
      conv_rhs => rw [bernoulliAverage_split_J p U₀]
      have hrew :
          (bernoulliAverage p fun A => if ∀ i ∈ U₀, A i = B i then (1 : ℝ) else 0) *
            (bernoulliAverage p fun R =>
              if f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ true) ≠
                 f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ false)
              then (1 : ℝ) else 0) =
          bernoulliAverage p fun A =>
            if ∀ i ∈ U₀, A i = B i then
              bernoulliAverage p fun R =>
                if f (Function.update (fun i => if i ∈ U₀ then A i else R i) σ true) ≠
                   f (Function.update (fun i => if i ∈ U₀ then A i else R i) σ false)
                then (1 : ℝ) else 0
            else 0 := by
        rw [mul_comm, ← bernoulliAverage_const_mul]
        congr 1; funext A
        by_cases hall : ∀ i ∈ U₀, A i = B i
        · rw [ite_eq_left hall, mul_one, ite_eq_left hall]
          congr 1; funext R
          have heq : (fun i => if i ∈ U₀ then A i else R i) =
              (fun i => if i ∈ U₀ then B i else R i) := by
            funext i; by_cases hi : i ∈ U₀ <;> simp [hi, hall]
          rw [heq]
        · rw [ite_eq_right hall, mul_zero, ite_eq_right hall]
      rw [hrew]
      refine bernoulliAverage_mono hp0.le hp1.le fun A => ?_
      by_cases hall : ∀ i ∈ U₀, A i = B i
      · rw [ite_eq_left hall]
      · rw [ite_eq_right hall]
        refine bernoulliAverage_nonneg hp0.le hp1.le fun _ => ?_
        split_ifs <;> norm_num
    set D₁ := (min p (1 - p)) ^ U.card * (1 - p) ^ W'.card
    set D₂ := (min p (1 - p)) ^ U.card * (1 - p) ^ (insert σ W').card
    have hD₁_pos : 0 < D₁ :=
      mul_pos (pow_pos (lt_min hp0 (by linarith)) _) (pow_pos (by linarith) _)
    have hD₂_pos : 0 < D₂ :=
      mul_pos (pow_pos (lt_min hp0 (by linarith)) _) (pow_pos (by linarith) _)
    have hD₂_le : D₂ ≤ D₁ := by
      dsimp only [D₁, D₂]
      rw [Finset.card_insert_of_notMem hσW', pow_succ]
      have h1 : (1 - p) ^ W'.card * (1 - p) ≤ (1 - p) ^ W'.card := by
        simpa using mul_le_mul_of_nonneg_left (by linarith : 1 - p ≤ 1)
          (pow_nonneg (by linarith : 0 ≤ 1 - p) W'.card)
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_min hp0.le (by linarith)) _)
    have hpiv_nn : 0 ≤ bernoulliAverage p (fun R =>
        if f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ true) ≠
           f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ false)
        then (1 : ℝ) else 0) := by
      refine bernoulliAverage_nonneg hp0.le hp1.le fun _ => ?_
      split_ifs <;> norm_num
    have hstep_bound :
        condBiasedMeasure p f U₀ B - biasedInfluence p σ f / D₁ ≤
          condBiasedMeasure p f (insert σ U₀) B := by
      have h1 : bernoulliAverage p (fun R =>
          if f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ true) ≠
             f (Function.update (fun i => if i ∈ U₀ then B i else R i) σ false)
          then (1 : ℝ) else 0) ≤ biasedInfluence p σ f / D₁ := by
        rw [le_div_iff₀ hD₁_pos]
        exact (mul_le_mul_of_nonneg_right hlow_wt hpiv_nn).trans hpiv_le |> fun h => by linarith
      linarith
    have hU_eq : U ∪ insert σ W' = insert σ U₀ := by simp [U₀]
    rw [hU_eq, Finset.sum_insert hσW', add_div]
    have hinf_nn : ∀ τ : ι, 0 ≤ biasedInfluence p τ f := fun τ =>
      biasedInfluence_nonneg hp0.le hp1.le τ f
    have h1 : biasedInfluence p σ f / D₁ ≤ biasedInfluence p σ f / D₂ :=
      div_le_div_of_nonneg_left (hinf_nn σ) hD₂_pos hD₂_le
    have h2 : (∑ τ ∈ W', biasedInfluence p τ f) / D₁ ≤
        (∑ τ ∈ W', biasedInfluence p τ f) / D₂ :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg fun τ _ => hinf_nn τ) hD₂_pos hD₂_le
    linarith

/-- **Lemma A.13**: let `f₁, f₂ : (α → Bool) → Bool` be monotone families, `p' ∈ [1/4, 1 - 1/√2]`,
`J₁, J₂` sets of size `≤ k` with non-empty `3/4`-thresholded juntas, and `Φ` a `2`-to-`2` constraint
between `f₁` and `f₂` such that NO pair `(A₁, A₂) ∈ f₁ × f₂` is disjoint under `Φ` (i.e.,
`f₁, f₂` come from an independent set across a `2`-to-`2` edge). Then `EJ(f₁)` and `EJ(f₂)`
contain a consistent pair `(σ₁, σ₂)` satisfying `Φ σ₁ σ₂ = true`! -/
theorem extendedJunta_satisfies_twoToTwo {α : Type*} [Fintype α] [DecidableEq α]
    {p' : ℝ} (hp'_lo : 1 / 4 ≤ p') (hp'_hi : p' ≤ 1 - 1 / Real.sqrt 2)
    {Φ : α → α → Bool} (hΦ : IsDToDRel 2 Φ)
    (f₁ f₂ : (α → Bool) → Bool) (hm₁ : Monotone f₁) (hm₂ : Monotone f₂)
    (hIS : ∀ A₁ A₂, f₁ A₁ = true → f₂ A₂ = true →
      ∃ σ₁ σ₂, A₁ σ₁ = true ∧ A₂ σ₂ = true ∧ Φ σ₁ σ₂ = true)
    (J₁ J₂ : Finset α) {k : ℕ} (hJ₁ : J₁.card ≤ k) (hJ₂ : J₂.card ≤ k)
    (hA₁ : ∃ A₁ : α → Bool, 3 / 4 < condBiasedMeasure p' f₁ J₁ A₁)
    (hA₂ : ∃ A₂ : α → Bool, 3 / 4 < condBiasedMeasure p' f₂ J₂ A₂) :
    ∃ σ₁ ∈ extendedJunta p' f₁ J₁ k, ∃ σ₂ ∈ extendedJunta p' f₂ J₂ k, Φ σ₁ σ₂ = true := by
  classical
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp'_pos : 0 < p' := by linarith
  have hp'_le_half : p' ≤ 1 / 2 := by
    have h2 : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    linarith
  have hp'_lt1 : p' < 1 := by linarith
  obtain ⟨_, r, π₁, π₂, hπ₁, hπ₂, hπ_iff⟩ := hΦ
  by_contra hno
  push Not at hno
  -- `π₁(EJ₁)` and `π₂(EJ₂)` are disjoint in `Fin r`!
  have hEJ_disj :
      Disjoint ((extendedJunta p' f₁ J₁ k).image π₁) ((extendedJunta p' f₂ J₂ k).image π₂) := by
    rw [Finset.disjoint_left]
    intro γ hγ₁ hγ₂
    obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.1 hγ₁
    obtain ⟨σ₂, hσ₂, hπeq⟩ := Finset.mem_image.1 hγ₂
    have htrue : Φ σ₁ σ₂ = true := (hπ_iff σ₁ σ₂).2 hπeq.symm
    exact hno σ₁ hσ₁ σ₂ hσ₂ htrue
  -- Construct `B₁` on `D₁ = π₁⁻¹(π₁(J₁) ∪ π₂(J₂))` and `B₂` on `D₂ = π₂⁻¹(π₁(J₁) ∪ π₂(J₂))`
  -- with conditional measure `≥ 5 / 8` and disjoint projections `π₁(B₁) ∩ π₂(B₂) = ∅`!
  let Γ_bad : Finset (Fin r) := J₁.image π₁ ∪ J₂.image π₂
  let U₁ : Finset α := Finset.univ.filter fun σ => π₁ σ ∈ J₁.image π₁
  let W₁ : Finset α := Finset.univ.filter fun σ => π₁ σ ∈ J₂.image π₂
  let U₂ : Finset α := Finset.univ.filter fun σ => π₂ σ ∈ J₂.image π₂
  let W₂ : Finset α := Finset.univ.filter fun σ => π₂ σ ∈ J₁.image π₁
  have hU₁W₁_disj : Disjoint U₁ W₁ := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have h1' : π₁ σ ∈ (extendedJunta p' f₁ J₁ k).image π₁ :=
      Finset.image_subset_image Finset.subset_union_left (Finset.mem_filter.1 h1).2
    have h2' : π₁ σ ∈ (extendedJunta p' f₂ J₂ k).image π₂ :=
      Finset.image_subset_image Finset.subset_union_left (Finset.mem_filter.1 h2).2
    exact Finset.disjoint_left.1 hEJ_disj h1' h2'
  have hU₂W₂_disj : Disjoint U₂ W₂ := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have h1' : π₂ σ ∈ (extendedJunta p' f₂ J₂ k).image π₂ :=
      Finset.image_subset_image Finset.subset_union_left (Finset.mem_filter.1 h1).2
    have h2' : π₂ σ ∈ (extendedJunta p' f₁ J₁ k).image π₁ :=
      Finset.image_subset_image Finset.subset_union_left (Finset.mem_filter.1 h2).2
    exact Finset.disjoint_left.1 hEJ_disj h2' h1'
  have hcard_pre (π : α → Fin r) (hπ : ∀ γ, (Finset.univ.filter fun σ => π σ = γ).card = 2)
      (T : Finset (Fin r)) :
      (Finset.univ.filter fun σ => π σ ∈ T).card = 2 * T.card := by
    have hmap : Set.MapsTo π (Finset.univ.filter fun σ => π σ ∈ T : Finset α) (T : Set (Fin r)) :=
      fun σ hσ => Finset.mem_coe.2 (Finset.mem_filter.1 hσ).2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib (γ : Fin r) (hγ : γ ∈ T) :
        ((Finset.univ.filter fun σ => π σ ∈ T).filter fun σ => π σ = γ).card = 2 := by
      have : (Finset.univ.filter fun σ => π σ ∈ T).filter (fun σ => π σ = γ) =
          Finset.univ.filter fun σ => π σ = γ := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h; exact h ▸ hγ
      rw [this, hπ γ]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU₁_card : U₁.card ≤ 2 * k :=
    (hcard_pre π₁ hπ₁ (J₁.image π₁)).le.trans
      (Nat.mul_le_mul_left 2 (Finset.card_image_le.trans hJ₁))
  have hW₁_card : W₁.card ≤ 2 * k :=
    (hcard_pre π₁ hπ₁ (J₂.image π₂)).le.trans
      (Nat.mul_le_mul_left 2 (Finset.card_image_le.trans hJ₂))
  have hU₂_card : U₂.card ≤ 2 * k :=
    (hcard_pre π₂ hπ₂ (J₂.image π₂)).le.trans
      (Nat.mul_le_mul_left 2 (Finset.card_image_le.trans hJ₂))
  have hW₂_card : W₂.card ≤ 2 * k :=
    (hcard_pre π₂ hπ₂ (J₁.image π₁)).le.trans
      (Nat.mul_le_mul_left 2 (Finset.card_image_le.trans hJ₁))
  -- Helper: given `(f, hm, J, A, U, W, ...)` produce `B` with `B|_W = false`, `B|_{α \ U} = false`,
  -- and `condBiasedMeasure p' f (U ∪ W) B ≥ 5 / 8`!
  have hbuild_B (f : (α → Bool) → Bool) (hm : Monotone f) (J U W : Finset α)
      (hJU : J ⊆ U) (hUW : Disjoint U W) (hU : U.card ≤ 2 * k) (hW : W.card ≤ 2 * k)
      (hW_low : ∀ σ ∈ W, biasedInfluence p' σ f < (2 : ℝ) ^ (-(10 * (k : ℤ))))
      (hA : ∃ A : α → Bool, 3 / 4 < condBiasedMeasure p' f J A) :
      ∃ B : α → Bool, (∀ σ ∉ U, B σ = false) ∧ 5 / 8 ≤ condBiasedMeasure p' f (U ∪ W) B := by
    obtain ⟨A, hA_gt⟩ := hA
    let B : α → Bool := fun σ => if σ ∈ J then A σ else if σ ∈ U then true else false
    have hB_out : ∀ σ ∉ U, B σ = false := fun σ hσ => by
      have hσJ : σ ∉ J := fun h => hσ (hJU h)
      simp [B, hσJ, hσ]
    have hB_W : ∀ σ ∈ W, B σ = false := fun σ hσ => hB_out σ (Finset.disjoint_right.1 hUW hσ)
    -- Step 1: monotonicity gives `condBiasedMeasure p' f U B ≥ condBiasedMeasure p' f J A > 3 / 4`.
    have hBU : 3 / 4 < condBiasedMeasure p' f U B := by
      refine hA_gt.trans_le ?_
      unfold condBiasedMeasure
      refine bernoulliAverage_mono hp'_pos.le hp'_lt1.le fun R => ?_
      have hle : (fun i => if i ∈ J then A i else R i) ≤ (fun i => if i ∈ U then B i else R i) := by
        intro i
        by_cases hiJ : i ∈ J
        · simp [hiJ, hJU hiJ, B]
        · by_cases hiU : i ∈ U
          · simp [hiJ, hiU, B]
          · simp [hiJ, hiU]
      have hfm := hm hle
      cases h1 : f (fun i => if i ∈ J then A i else R i) <;>
        cases h2 : f (fun i => if i ∈ U then B i else R i)
      · simp [bitVal]
      · simp [bitVal]
      · rw [h1, h2] at hfm; exact Bool.noConfusion (hfm rfl)
      · simp [bitVal]
    -- Step 2: apply `condBiasedMeasure_force_false_ge_sharp`!
    have hforce := condBiasedMeasure_force_false_ge_sharp hp'_pos hp'_lt1 f U W hUW B hB_W
    -- Bound `(∑ σ ∈ W, Infl_σ) / ((min p' (1-p'))^|U| * (1-p')^|W|) ≤ 1 / 8`!
    have hdrop_le : (∑ σ ∈ W, biasedInfluence p' σ f) /
        ((min p' (1 - p')) ^ U.card * (1 - p') ^ W.card) ≤ 1 / 8 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hW0 : W = ∅ := Finset.card_eq_zero.1 (by omega)
        simp [hW0]
      · have hmin_ge : (1 / 4 : ℝ) ≤ min p' (1 - p') := le_min hp'_lo (by linarith)
        have h1p_ge : (1 / 2 : ℝ) ≤ 1 - p' := by linarith
        have hden_ge :
            (2 : ℝ) ^ (-(6 * (k : ℤ))) ≤ (min p' (1 - p')) ^ U.card * (1 - p') ^ W.card := by
          have h1 : (1 / 4 : ℝ) ^ (2 * k) ≤ (min p' (1 - p')) ^ U.card := by
            calc (1 / 4 : ℝ) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ U.card :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hU
              _ ≤ (min p' (1 - p')) ^ U.card := pow_le_pow_left₀ (by norm_num) hmin_ge _
          have h2 : (1 / 2 : ℝ) ^ (2 * k) ≤ (1 - p') ^ W.card := by
            calc (1 / 2 : ℝ) ^ (2 * k) ≤ (1 / 2 : ℝ) ^ W.card :=
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) hW
              _ ≤ (1 - p') ^ W.card := pow_le_pow_left₀ (by norm_num) h1p_ge _
          have heq : (2 : ℝ) ^ (-(6 * (k : ℤ))) =
            (1 / 4 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * k) := by
            have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
            rw [h4, one_div, inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← pow_add, ← zpow_natCast,
              ← zpow_neg]
            congr 1; omega
          rw [heq]
          exact mul_le_mul h1 h2 (by positivity) (pow_nonneg (le_trans (by norm_num) hmin_ge) _)
        have hnum_le :
            ∑ σ ∈ W, biasedInfluence p' σ f ≤ (2 * k : ℝ) * (2 : ℝ) ^ (-(10 * (k : ℤ))) := by
          calc ∑ σ ∈ W, biasedInfluence p' σ f
              ≤ ∑ _σ ∈ W, (2 : ℝ) ^ (-(10 * (k : ℤ))) :=
                  Finset.sum_le_sum fun σ hσ => (hW_low σ hσ).le
            _ = (W.card : ℝ) * (2 : ℝ) ^ (-(10 * (k : ℤ))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * k : ℝ) * (2 : ℝ) ^ (-(10 * (k : ℤ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by positivity)
        have hsum_nn : 0 ≤ ∑ σ ∈ W, biasedInfluence p' σ f :=
          Finset.sum_nonneg fun σ _ => biasedInfluence_nonneg hp'_pos.le hp'_lt1.le σ f
        calc (∑ σ ∈ W, biasedInfluence p' σ f) / ((min p' (1 - p')) ^ U.card * (1 - p') ^ W.card)
            ≤ ((2 * k : ℝ) * (2 : ℝ) ^ (-(10 * (k : ℤ)))) / (2 : ℝ) ^ (-(6 * (k : ℤ))) :=
                (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
          _ = (2 * k : ℝ) * (2 : ℝ) ^ (-(4 * (k : ℤ))) := by
                rw [mul_div_assoc, ← zpow_sub₀ (by norm_num)]; congr 2; omega
          _ ≤ 1 / 8 := by
                -- `2 * k ≤ 2 ^ (4 * k - 3)` for every `k ≥ 1`: equivalently `16 * k ≤ 16 ^ k`!
                have h16k : ∀ m : ℕ, 1 ≤ m → 16 * m ≤ 16 ^ m := by
                  intro m hm
                  induction m with
                  | zero => omega
                  | succ r ih =>
                    cases r with
                    | zero => norm_num
                    | succ r' =>
                      have h1 := ih (Nat.succ_pos r')
                      have h2 : 16 ≤ 16 ^ (r' + 1) := le_self_pow₀ (by norm_num) (by omega)
                      have h3 : 16 ^ (r' + 2) = 16 * 16 ^ (r' + 1) := by rw [pow_succ']
                      omega
                have hpow : (2 : ℝ) ^ (-(4 * (k : ℤ))) = ((16 : ℝ) ^ k)⁻¹ := by
                  rw [zpow_neg, show (4 * (k : ℤ)) = ((4 * k : ℕ) : ℤ) by push_cast; ring,
                    zpow_natCast, pow_mul]; norm_num
                rw [hpow, mul_inv_le_iff₀ (by positivity)]
                have h16k' : (16 : ℝ) * k ≤ (16 : ℝ) ^ k := by exact_mod_cast h16k k hkpos
                linarith
    exact ⟨B, hB_out, by linarith⟩
  -- Apply `hbuild_B` to both `f₁` and `f₂`!
  have hW₁_low : ∀ σ ∈ W₁, biasedInfluence p' σ f₁ < (2 : ℝ) ^ (-(10 * (k : ℤ))) := by
    intro σ hσ
    by_contra hge; push Not at hge
    have hmem : σ ∈ extendedJunta p' f₁ J₁ k :=
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
    exact Finset.disjoint_left.1 hEJ_disj (Finset.mem_image_of_mem π₁ hmem)
      (Finset.image_subset_image Finset.subset_union_left (Finset.mem_filter.1 hσ).2)
  have hW₂_low : ∀ σ ∈ W₂, biasedInfluence p' σ f₂ < (2 : ℝ) ^ (-(10 * (k : ℤ))) := by
    intro σ hσ
    by_contra hge; push Not at hge
    have hmem : σ ∈ extendedJunta p' f₂ J₂ k :=
      Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
    exact Finset.disjoint_left.1 hEJ_disj
      (Finset.image_subset_image Finset.subset_union_left (Finset.mem_filter.1 hσ).2)
      (Finset.mem_image_of_mem π₂ hmem)
  obtain ⟨B₁, hB₁_out, hB₁_ge⟩ := hbuild_B f₁ hm₁ J₁ U₁ W₁
    (fun σ hσ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem π₁ hσ⟩)
    hU₁W₁_disj hU₁_card hW₁_card hW₁_low hA₁
  obtain ⟨B₂, hB₂_out, hB₂_ge⟩ := hbuild_B f₂ hm₂ J₂ U₂ W₂
    (fun σ hσ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem π₂ hσ⟩)
    hU₂W₂_disj hU₂_card hW₂_card hW₂_low hA₂
  -- Restrict to the remaining coordinates `D₁ᶜ = π₁⁻¹(Γ_badᶜ)` and `D₂ᶜ = π₂⁻¹(Γ_badᶜ)`, and apply
  -- Lemma A.4!
  let D₁ := U₁ ∪ W₁
  let D₂ := U₂ ∪ W₂
  let α₁' := {σ : α // σ ∉ D₁}
  let α₂' := {σ : α // σ ∉ D₂}
  let Γ' := {γ : Fin r // γ ∉ Γ_bad}
  have hD₁_iff (σ : α) : σ ∈ D₁ ↔ π₁ σ ∈ Γ_bad := by simp [D₁, U₁, W₁, Γ_bad]
  have hD₂_iff (σ : α) : σ ∈ D₂ ↔ π₂ σ ∈ Γ_bad := by simp [D₂, U₂, W₂, Γ_bad, or_comm]
  let π₁' : α₁' → Γ' := fun σ => ⟨π₁ σ.1, fun h => σ.2 ((hD₁_iff σ.1).2 h)⟩
  let π₂' : α₂' → Γ' := fun σ => ⟨π₂ σ.1, fun h => σ.2 ((hD₂_iff σ.1).2 h)⟩
  have hπ₁' : ∀ γ : Γ', (Finset.univ.filter fun σ : α₁' => π₁' σ = γ).card = 2 := fun γ => by
    rw [← hπ₁ γ.1]
    refine Finset.card_bij (fun σ _ => σ.1)
      (fun σ hσ => Finset.mem_filter.2
        ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.1 hσ).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun σ hσ => ⟨⟨σ, fun h => γ.2 ((Finset.mem_filter.1 hσ).2 ▸ (hD₁_iff σ).1 h)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.1 hσ).2⟩, rfl⟩)
  have hπ₂' : ∀ γ : Γ', (Finset.univ.filter fun σ : α₂' => π₂' σ = γ).card = 2 := fun γ => by
    rw [← hπ₂ γ.1]
    refine Finset.card_bij (fun σ _ => σ.1)
      (fun σ hσ => Finset.mem_filter.2
        ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.1 hσ).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun σ hσ => ⟨⟨σ, fun h => γ.2 ((Finset.mem_filter.1 hσ).2 ▸ (hD₂_iff σ).1 h)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.1 hσ).2⟩, rfl⟩)
  let ext₁ (S : α₁' → Bool) : α → Bool := fun σ => if h : σ ∈ D₁ then B₁ σ else S ⟨σ, h⟩
  let ext₂ (S : α₂' → Bool) : α → Bool := fun σ => if h : σ ∈ D₂ then B₂ σ else S ⟨σ, h⟩
  let f₁' : (α₁' → Bool) → Bool := fun S => f₁ (ext₁ S)
  let f₂' : (α₂' → Bool) → Bool := fun S => f₂ (ext₂ S)
  have hm₁' : Monotone f₁' := fun S T hST => hm₁ fun σ => by
    dsimp only [ext₁]; split_ifs with h
    · exact le_rfl
    · exact hST ⟨σ, h⟩
  have hm₂' : Monotone f₂' := fun S T hST => hm₂ fun σ => by
    dsimp only [ext₂]; split_ifs with h
    · exact le_rfl
    · exact hST ⟨σ, h⟩
  -- Show `biasedMeasure p' f₁' = condBiasedMeasure p' f₁ D₁ B₁ ≥ 5 / 8`!
  have hmeas_eq (f : (α → Bool) → Bool) (D : Finset α) (B : α → Bool) :
      biasedMeasure p' (fun S : {σ : α // σ ∉ D} → Bool =>
          f fun σ => if h : σ ∈ D then B σ else S ⟨σ, h⟩) =
        condBiasedMeasure p' f D B := by
    rw [biasedMeasure_eq_bernoulliAverage]
    unfold condBiasedMeasure
    let split : (α → Bool) ≃ ({σ : α // σ ∈ D} → Bool) × ({σ : α // σ ∉ D} → Bool) :=
      { toFun := fun R => (fun σ => R σ.1, fun σ => R σ.1)
        invFun := fun u σ => if h : σ ∈ D then u.1 ⟨σ, h⟩ else u.2 ⟨σ, h⟩
        left_inv := fun R => funext fun σ => by by_cases h : σ ∈ D <;> simp [h]
        right_inv := fun ⟨u₁, u₂⟩ => Prod.ext (funext fun ⟨σ, h⟩ => by simp [h])
          (funext fun ⟨σ, h⟩ => by simp [h]) }
    have hw_split (R : α → Bool) :
        bernoulliWeight p' R =
          (∏ σ : {σ : α // σ ∈ D}, (if R σ.1 = true then p' else 1 - p')) *
          bernoulliWeight p' (fun σ : {σ : α // σ ∉ D} => R σ.1) := by
      unfold bernoulliWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ D)]
      congr 1
      · refine (Finset.prod_coe_sort (Finset.univ.filter (· ∈ D)) _).symm.trans ?_
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
      · refine (Finset.prod_coe_sort (Finset.univ.filter (· ∉ D)) _).symm.trans ?_
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
    symm
    unfold bernoulliAverage
    rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hpt (u₁ : {σ : α // σ ∈ D} → Bool) :
        bernoulliWeight p' (split.symm (u₁, S)) *
          bitVal ℝ (f fun σ => if σ ∈ D then B σ else split.symm (u₁, S) σ) =
        (∏ σ : {σ : α // σ ∈ D}, (if u₁ σ = true then p' else 1 - p')) *
          (bernoulliWeight p' S * bitVal ℝ (f fun σ => if h : σ ∈ D then B σ else S ⟨σ, h⟩)) := by
      rw [hw_split]
      have h1 : (∏ σ : {σ : α // σ ∈ D}, (if split.symm (u₁, S) σ.1 = true then p' else 1 - p')) =
          ∏ σ : {σ : α // σ ∈ D}, (if u₁ σ = true then p' else 1 - p') :=
        Finset.prod_congr rfl fun ⟨σ, hσ⟩ _ => by simp [split, hσ]
      have h2 : (fun σ : {σ : α // σ ∉ D} => split.symm (u₁, S) σ.1) = S :=
        funext fun ⟨σ, hσ⟩ => by simp [split, hσ]
      have h3 : (fun σ => if σ ∈ D then B σ else split.symm (u₁, S) σ) =
          (fun σ => if h : σ ∈ D then B σ else S ⟨σ, h⟩) :=
        funext fun σ => by by_cases hσ : σ ∈ D <;> simp [split, hσ]
      rw [h1, h2, h3]; ring
    simp_rw [hpt, ← Finset.sum_mul]
    have hsum1 : ∑ u₁ : {σ : α // σ ∈ D} → Bool,
        ∏ σ : {σ : α // σ ∈ D}, (if u₁ σ = true then p' else 1 - p') = 1 := by
      rw [← Fintype.prod_sum
        (fun (_ : {σ : α // σ ∈ D}) (b : Bool) => if b = true then p' else 1 - p')]
      refine Finset.prod_eq_one fun _ _ => by simp
    rw [hsum1, one_mul]
  -- By monotonicity of `f₁', f₂'`, `μ_{1 - 1/√2}(fᵢ') ≥ μ_{p'}(fᵢ') ≥ 5 / 8 > 1 / 2`!
  have hmono_meas {β : Type _} [Fintype β] [DecidableEq β] (g : (β → Bool) → Bool)
      (hg : Monotone g) :
      biasedMeasure p' g ≤ biasedMeasure (1 - 1 / Real.sqrt 2) g := by
    have hd : ∀ q : ℝ, HasDerivAt (fun r => biasedMeasure r g) (biasedAvgSens q g) q :=
      fun q => hasDerivAt_biasedMeasure_of_monotone hg q
    have hnn : ∀ q ∈ Set.Icc p' (1 - 1 / Real.sqrt 2), 0 ≤ biasedAvgSens q g := fun q hq => by
      have hq0 : 0 ≤ q := le_trans hp'_pos.le hq.1
      have hq1 : q ≤ 1 := by
        have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
        linarith [hq.2]
      exact Finset.sum_nonneg fun i _ => biasedInfluence_nonneg hq0 hq1 i g
    exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun q _ => (hd q).continuousAt.continuousWithinAt)
      (fun q _ => (hd q).differentiableAt.differentiableWithinAt)
      (fun q hq => by rw [(hd q).deriv]; exact hnn q (interior_subset hq))
      (Set.left_mem_Icc.2 hp'_hi) (Set.right_mem_Icc.2 hp'_hi) hp'_hi
  have hf₁'_gt : 1 / 2 < biasedMeasure (1 - 1 / Real.sqrt 2) f₁' := by
    have h1 := hmeas_eq f₁ D₁ B₁
    have h2 := hmono_meas f₁' hm₁'
    linarith [hB₁_ge]
  have hf₂'_gt : 1 / 2 < biasedMeasure (1 - 1 / Real.sqrt 2) f₂' := by
    have h1 := hmeas_eq f₂ D₂ B₂
    have h2 := hmono_meas f₂' hm₂'
    linarith [hB₂_ge]
  obtain ⟨S₁, S₂, hS₁, hS₂, hdisj⟩ :=
    exists_disjoint_proj_of_gt_half hπ₁' hπ₂' f₁' f₂' hf₁'_gt hf₂'_gt
  obtain ⟨σ₁, σ₂, hσ₁, hσ₂, hΦ12⟩ := hIS (ext₁ S₁) (ext₂ S₂) hS₁ hS₂
  have hπeq : π₁ σ₁ = π₂ σ₂ := (hπ_iff σ₁ σ₂).1 hΦ12
  by_cases h1D : σ₁ ∈ D₁
  · -- `B₁ σ₁ = true` implies `σ₁ ∈ U₁`, `π₁ σ₁ ∈ J₁.image π₁`, `σ₂ ∈ W₂ ⊆ D₂`, `B₂ σ₂ = false`.
    have hB1t : B₁ σ₁ = true := by simpa [ext₁, h1D] using hσ₁
    have hσ₁U : σ₁ ∈ U₁ := by by_contra h; exact Bool.false_ne_true ((hB₁_out σ₁ h).symm.trans hB1t)
    have hσ₂W : σ₂ ∈ W₂ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hπeq ▸ (Finset.mem_filter.1 hσ₁U).2⟩
    have hσ₂D : σ₂ ∈ D₂ := Finset.mem_union_right _ hσ₂W
    have hB2f : B₂ σ₂ = false := hB₂_out σ₂ (Finset.disjoint_right.1 hU₂W₂_disj hσ₂W)
    simp [ext₂, hσ₂D, hB2f] at hσ₂
  · -- Then `π₁ σ₁ = π₂ σ₂ ∉ Γ_bad`, so `σ₂ ∉ D₂`, contradicting `hdisj`!
    have hγ_out : π₁ σ₁ ∉ Γ_bad := fun h => h1D ((hD₁_iff σ₁).2 h)
    have h2D : σ₂ ∉ D₂ := fun h => hγ_out (hπeq ▸ (hD₂_iff σ₂).1 h)
    have hS1t : S₁ ⟨σ₁, h1D⟩ = true := by simpa [ext₁, h1D] using hσ₁
    have hS2t : S₂ ⟨σ₂, h2D⟩ = true := by simpa [ext₂, h2D] using hσ₂
    exact hdisj ⟨π₁ σ₁, hγ_out⟩
      ⟨decide_eq_true ⟨⟨σ₁, h1D⟩, rfl, hS1t⟩, decide_eq_true ⟨⟨σ₂, h2D⟩, Subtype.ext hπeq.symm,
        hS2t⟩⟩


end Papers.toc_v021a010
