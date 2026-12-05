module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilai Liu, Yuxuan Tian, Xiangyuan Wang,
   Yuhan Wu, Wenhao Wu, Tong Yang, Gaogang Xie, "ResidualSketch: Enhancing Layer Efficiency and
   Error Reduction in Hierarchical Heavy Hitter Detection with ResNet Innovations",
   arXiv:2505.12445, https://arxiv.org/abs/2505.12445. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Support `PMF` Expectation and Variance Helpers

This module provides expectation (`pmfExpect`) and variance (`pmfVar`) for discrete probability
distributions (`PMF α`) with finite support, reusing `Cslib.Probability.PMF` and
`Cslib.Probability.PMF.coin`.

## Main definitions

* `Papers.arxiv_2505_12445.pmfExpect`: expectation `∑' x, (μ x).toReal * f x`.
* `Papers.arxiv_2505_12445.pmfVar`: variance `pmfExpect μ (fun x ↦ (f x - pmfExpect μ f) ^ 2)`.

## Main results

* `Papers.arxiv_2505_12445.finite_support_coin`: finite-support preservation for
  `Cslib.Probability.PMF.coin`.
* `Papers.arxiv_2505_12445.pmfExpect_bind`: tower property for finite-support kernels.
* `Papers.arxiv_2505_12445.pmfExpect_coin_ite`: exact expectation of a two-branch coin update.
* `Papers.arxiv_2505_12445.pmfVar_coin_ite`: exact variance of a two-branch coin update.
* `Papers.arxiv_2505_12445.pmfVar_bind_of_const_drift`: law of total variance under constant
  conditional expectation drift.
-/

public section

namespace Papers.arxiv_2505_12445

open Cslib.Probability.PMF
open scoped unitInterval

/-- Expectation of a real-valued observable `f` under a discrete distribution `μ : PMF α`. -/
public noncomputable def pmfExpect {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' x, (μ x).toReal * f x

/-- Variance of a real-valued observable `f` under a discrete distribution `μ : PMF α`. -/
public noncomputable def pmfVar {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  pmfExpect μ (fun x => (f x - pmfExpect μ f) ^ 2)

/-- Support of `PMF.pure a` is finite. -/
public theorem finite_support_pure {α : Type*} (a : α) :
    (PMF.pure a).support.Finite := by
  rw [PMF.support_pure]
  exact Set.finite_singleton a

/-- Support of `Cslib.Probability.PMF.coin p` is finite. -/
public theorem finite_support_coin (p : I) :
    (coin p).support.Finite :=
  Set.toFinite _

/-- Support of `μ.map g` is finite whenever `μ` has finite support. -/
public theorem finite_support_map {α β : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (g : α → β) : (μ.map g).support.Finite := by
  rw [PMF.support_map]
  exact hμ.image g

/-- Support of `μ.bind κ` is finite whenever `μ` and every `κ a` (for `a ∈ μ.support`) have
finite support. -/
public theorem finite_support_bind {α β : Type*} {μ : PMF α} {κ : α → PMF β}
    (hμ : μ.support.Finite) (hκ : ∀ a ∈ μ.support, (κ a).support.Finite) :
    (μ.bind κ).support.Finite := by
  rw [PMF.support_bind]
  exact hμ.biUnion hκ

/-- A finite-support `PMF` has `pmfExpect` equal to a finite sum over any `Finset` containing
its support. -/
public theorem pmfExpect_eq_sum {α : Type*} {μ : PMF α} (s : Finset α)
    (hs : μ.support ⊆ (s : Set α)) (f : α → ℝ) :
    pmfExpect μ f = ∑ x ∈ s, (μ x).toReal * f x := by
  unfold pmfExpect
  apply tsum_eq_sum
  intro x hx
  have hnot : x ∉ μ.support := fun hmem => hx (hs hmem)
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

/-- A finite-support `PMF` has `∑ x ∈ s, (μ x).toReal = 1` for any `s ⊇ μ.support`. -/
public theorem sum_toReal_eq_one {α : Type*} {μ : PMF α} (s : Finset α)
    (hs : μ.support ⊆ (s : Set α)) :
    ∑ x ∈ s, (μ x).toReal = 1 := by
  have h := Cslib.Probability.PMF.tsum_toReal μ
  rw [← h]
  symm
  apply tsum_eq_sum
  intro x hx
  have hnot : x ∉ μ.support := fun hmem => hx (hs hmem)
  rw [PMF.mem_support_iff, not_not] at hnot
  simp [hnot]

/-- Expectation under a point mass `PMF.pure a`. -/
@[simp]
public theorem pmfExpect_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfExpect (PMF.pure a) f = f a := by
  classical
  rw [pmfExpect_eq_sum ({a} : Finset α) (by simp)]
  simp

/-- Expectation of a constant function is that constant. -/
public theorem pmfExpect_const {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (c : ℝ) :
    pmfExpect μ (fun _ => c) = c := by
  rw [pmfExpect_eq_sum hμ.toFinset (by intro x hx; exact hμ.mem_toFinset.mpr hx)]
  rw [← Finset.sum_mul, sum_toReal_eq_one hμ.toFinset (by intro x hx; exact hμ.mem_toFinset.mpr hx),
    one_mul]

/-- Linearity of `pmfExpect` under addition. -/
public theorem pmfExpect_add {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (f g : α → ℝ) :
    pmfExpect μ (fun x => f x + g x) = pmfExpect μ f + pmfExpect μ g := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- Linearity of `pmfExpect` under subtraction. -/
public theorem pmfExpect_sub {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (f g : α → ℝ) :
    pmfExpect μ (fun x => f x - g x) = pmfExpect μ f - pmfExpect μ g := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- Linearity of `pmfExpect` under scalar multiplication. -/
public theorem pmfExpect_const_mul {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun x => c * f x) = c * pmfExpect μ f := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- Linearity of `pmfExpect` under finite sums. -/
public theorem pmfExpect_finset_sum {α ι : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (t : Finset ι) (f : ι → α → ℝ) :
    pmfExpect μ (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, pmfExpect μ (f i) := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs]
  simp_rw [pmfExpect_eq_sum s hs, Finset.mul_sum]
  exact Finset.sum_comm

/-- Congruence of `pmfExpect` on `μ.support`. -/
public theorem pmfExpect_congr {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    {f g : α → ℝ} (hfg : ∀ x ∈ μ.support, f x = g x) :
    pmfExpect μ f = pmfExpect μ g := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [hfg x (hμ.mem_toFinset.mp hx)]

/-- Nonnegativity of `pmfExpect` for nonnegative observables. -/
public theorem pmfExpect_nonneg {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    {f : α → ℝ} (hf : ∀ x ∈ μ.support, 0 ≤ f x) :
    0 ≤ pmfExpect μ f := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs]
  exact Finset.sum_nonneg (fun x hx =>
    mul_nonneg ENNReal.toReal_nonneg (hf x (hμ.mem_toFinset.mp hx)))

/-- Monotonicity of `pmfExpect` on `μ.support`. -/
public theorem pmfExpect_mono {α : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    {f g : α → ℝ} (hfg : ∀ x ∈ μ.support, f x ≤ g x) :
    pmfExpect μ f ≤ pmfExpect μ g := by
  let s := hμ.toFinset
  have hs : μ.support ⊆ (s : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  rw [pmfExpect_eq_sum s hs, pmfExpect_eq_sum s hs]
  exact Finset.sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_left (hfg x (hμ.mem_toFinset.mp hx)) ENNReal.toReal_nonneg)

/-- Tower property of expectation for `PMF.bind` on finite-support distributions. -/
public theorem pmfExpect_bind {α β : Type*} {μ : PMF α} {κ : α → PMF β}
    (hμ : μ.support.Finite) (hκ : ∀ a ∈ μ.support, (κ a).support.Finite) (f : β → ℝ) :
    pmfExpect (μ.bind κ) f = pmfExpect μ (fun a => pmfExpect (κ a) f) := by
  classical
  have hbind : (μ.bind κ).support.Finite := finite_support_bind hμ hκ
  let sA := hμ.toFinset
  have hsA : μ.support ⊆ (sA : Set α) := fun x hx => hμ.mem_toFinset.mpr hx
  let sB := hbind.toFinset
  have hsB : (μ.bind κ).support ⊆ (sB : Set β) := fun y hy => hbind.mem_toFinset.mpr hy
  rw [pmfExpect_eq_sum sB hsB, pmfExpect_eq_sum sA hsA]
  have hB_each : ∀ b ∈ sB,
      ((μ.bind κ) b).toReal * f b = ∑ a ∈ sA, (μ a).toReal * ((κ a b).toReal * f b) := by
    intro b _
    rw [Cslib.Probability.PMF.bind_apply_toReal_tsum]
    have hts : (∑' a, (μ a).toReal * (κ a b).toReal) = ∑ a ∈ sA, (μ a).toReal * (κ a b).toReal := by
      apply tsum_eq_sum
      intro a ha
      have hnot : a ∉ μ.support := fun hmem => ha (hsA hmem)
      rw [PMF.mem_support_iff, not_not] at hnot
      simp [hnot]
    rw [hts, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [Finset.sum_congr rfl hB_each, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha_supp : a ∈ μ.support := hμ.mem_toFinset.mp ha
  have hκa_sub : (κ a).support ⊆ (sB : Set β) := by
    intro b hb
    apply hsB
    rw [PMF.mem_support_bind_iff]
    exact ⟨a, ha_supp, hb⟩
  rw [pmfExpect_eq_sum sB hκa_sub, Finset.mul_sum]

/-- Pushforward expectation for `PMF.map` on finite-support distributions. -/
public theorem pmfExpect_map {α β : Type*} {μ : PMF α} (hμ : μ.support.Finite)
    (g : α → β) (f : β → ℝ) :
    pmfExpect (μ.map g) f = pmfExpect μ (fun a => f (g a)) := by
  have hmap : μ.map g = μ.bind (fun a => PMF.pure (g a)) := rfl
  rw [hmap, pmfExpect_bind hμ (fun a _ => finite_support_pure (g a))]
  exact pmfExpect_congr hμ (fun a _ => pmfExpect_pure (g a) f)

/-- Exact expectation of a two-branch coin update `(coin p).map (if · then a₁ else a₂)`. -/
public theorem pmfExpect_coin_ite {α : Type*} (p : I) (a₁ a₂ : α) (f : α → ℝ) :
    pmfExpect ((coin p).map (fun b => if b then a₁ else a₂)) f =
      (p : ℝ) * f a₁ + (1 - (p : ℝ)) * f a₂ := by
  rw [pmfExpect_map (finite_support_coin p)]
  rw [pmfExpect_eq_sum (Finset.univ : Finset Bool) (by intro x _; simp)]
  simp [Cslib.Probability.PMF.coin_apply_toReal]

/-- Variance under a point mass is zero. -/
@[simp]
public theorem pmfVar_pure {α : Type*} (a : α) (f : α → ℝ) :
    pmfVar (PMF.pure a) f = 0 := by
  simp [pmfVar]

/-- Variance is always nonnegative on finite-support distributions. -/
public theorem pmfVar_nonneg {α : Type*} {μ : PMF α} (hμ : μ.support.Finite) (f : α → ℝ) :
    0 ≤ pmfVar μ f :=
  pmfExpect_nonneg hμ (fun _ _ => sq_nonneg _)

/-- Exact variance of a two-branch coin update. -/
public theorem pmfVar_coin_ite {α : Type*} (p : I) (a₁ a₂ : α) (f : α → ℝ) :
    pmfVar ((coin p).map (fun b => if b then a₁ else a₂)) f =
      (p : ℝ) * (1 - (p : ℝ)) * (f a₁ - f a₂) ^ 2 := by
  unfold pmfVar
  rw [pmfExpect_coin_ite, pmfExpect_coin_ite]
  ring

/-- Law of total variance under constant conditional expectation drift:
if `pmfExpect (κ a) f = f a + c` for every `a ∈ μ.support`, then
`pmfVar (μ.bind κ) f = pmfVar μ f + pmfExpect μ (fun a ↦ pmfVar (κ a) f)`. -/
public theorem pmfVar_bind_of_const_drift {α : Type*} {μ : PMF α} {κ : α → PMF α}
    (hμ : μ.support.Finite) (hκ : ∀ a ∈ μ.support, (κ a).support.Finite)
    (f : α → ℝ) (c : ℝ) (hdrift : ∀ a ∈ μ.support, pmfExpect (κ a) f = f a + c) :
    pmfVar (μ.bind κ) f = pmfVar μ f + pmfExpect μ (fun a => pmfVar (κ a) f) := by
  set m := pmfExpect μ f
  have hmean : pmfExpect (μ.bind κ) f = m + c := by
    rw [pmfExpect_bind hμ hκ, pmfExpect_congr hμ hdrift, pmfExpect_add hμ, pmfExpect_const hμ]
  change pmfExpect (μ.bind κ) (fun x => (f x - pmfExpect (μ.bind κ) f) ^ 2) =
    pmfExpect μ (fun x => (f x - m) ^ 2) + pmfExpect μ (fun a => pmfVar (κ a) f)
  rw [hmean, pmfExpect_bind hμ hκ]
  have hinner : ∀ a ∈ μ.support,
      pmfExpect (κ a) (fun x => (f x - (m + c)) ^ 2) =
        (f a - m) ^ 2 + pmfVar (κ a) f := by
    intro a ha
    have hκa := hκ a ha
    have hda := hdrift a ha
    have hexp : ∀ x, (f x - (m + c)) ^ 2 =
        (f x - (f a + c)) ^ 2 + (2 * (f a - m)) * (f x - (f a + c)) + (f a - m) ^ 2 := by
      intro x; ring
    simp_rw [hexp]
    rw [pmfExpect_add hκa, pmfExpect_add hκa, pmfExpect_const hκa, pmfExpect_const_mul hκa,
      pmfExpect_sub hκa, pmfExpect_const hκa, hda, sub_self, mul_zero, add_zero]
    unfold pmfVar
    rw [hda, add_comm]
  rw [pmfExpect_congr hμ hinner, pmfExpect_add hμ]

end Papers.arxiv_2505_12445
