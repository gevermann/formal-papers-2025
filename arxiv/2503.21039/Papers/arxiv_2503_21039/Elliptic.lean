module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.Beckmann
public import Papers.arxiv_2503_21039.Smirnov
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_21039.Poincare
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Discrete Elliptic Equations and Legendre–Fenchel Duality

Formalization of Section 3.6 (`sec:ellip_eqns`) of Chang-Lara and Zapeta-Tzul, "A dynamic model
of congestion" (`arXiv:2503.21039v1`, lines 1250–1445):

* Legendre–Fenchel duality on the nonnegative edge orthant (`edgeDot`, `orthantExt`,
  `edgeConjugate`), Fenchel–Moreau biconjugacy, and the constitutive–subdifferential equivalence
  (`constitutive_iff_mem_subdifferential_edgeConjugate`, `lem:cons_rel`).
* Boundary counterexample (`lem_cons_rel_boundary_counterexample`) and interior `C^1` regularity
  (`contDiffOn_one_edgeConjugate_interior`,
  `constitutive_iff_eq_grad_edgeConjugate_of_mem_interior`).
* Existence, uniqueness, and elliptic PDE characterization of Beckmann minimizers for strictly
  convex monotone `C^1` potentials (`elliptic_beckmann_unique_minimizer`, `eq:ellip`).
* Concrete models in Sections 3.6.1–3.6.6: separable strictly convex potentials
  (`localPotential`, `localCutoffInverse`), the discrete `p`-Laplacian (`discretePLaplacian`),
  the `∞`-Laplacian (`discreteInfLaplacian`) and `1`-Laplacian (`discreteOneLaplacian`) limit,
  degenerate threshold operators (`veryDegenerateOperator`), non-local opposite-flow exclusion, and
  the quadratic non-local potential (`quadNonlocalPotential`).

## Standing conventions

* Section 3.6 (`eq:ellip`, line 1305) invokes `thm:equiv_opt` (`beckmann_equiv_opt`), carrying the
  standing monotonicity assumption `0 ≤ gradWithin H` on the orthant.

## Formalization Notes

* `lem:cons_rel` (lines 1274–1277): `H^* ∈ C^1(\mathrm{Dom}\,H^*)` and `i = ∇H^*(ξ)` can fail at
  boundary points of `\mathrm{Dom}\,H^*`, where `∂H^*(ξ)` may be empty and `H^*` fails to be
  differentiable within `\mathrm{Dom}\,H^*` (`lem_cons_rel_boundary_counterexample`). Both hold on
  `interior (\mathrm{Dom}\,H^*)`.
* Section 3.6.4 (line 1405): on an undirected graph with even `ξ`, the literal formula
  `div(1_{|Du| > ξ} |Du - ξ|^{p - 2} (Du - ξ))` does not agree with
  `div(max(Du - ξ, 0)^{p - 1})` (`veryDegenerate_literal_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function MeasureTheory Set TauCeti
open scoped ContDiff Topology Papers.arxiv_2503_21039

/-! ### 1. Dual Pairing and Orthant-Extended Legendre–Fenchel Conjugate -/

section DualPairing

/-- Standard bilinear dot pairing `∑ e : Edge G, i e * ξ e` on edge flows and dual metrics. -/
noncomputable def edgeDot {V : Type*} [Fintype V] (G : Digraph V) :
    (Edge G → ℝ) →ₗ[ℝ] (Edge G → ℝ) →ₗ[ℝ] ℝ where
  toFun i := { toFun := fun ξ ↦ ∑ e : Edge G, i e * ξ e
               map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
               map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
  map_add' _ _ := by ext ξ; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext ξ; simp [Finset.mul_sum, mul_assoc]

theorem edgeDot_def {V : Type*} [Fintype V] (G : Digraph V) (i ξ : Edge G → ℝ) :
    edgeDot G i ξ = ∑ e : Edge G, i e * ξ e := rfl
@[simp, grind =] theorem edgeDot_apply {V : Type*} [Fintype V] (G : Digraph V)
    (i ξ : Edge G → ℝ) : edgeDot G i ξ = ∑ e : Edge G, i e * ξ e := rfl
theorem edgeDot_flip {V : Type*} [Fintype V] (G : Digraph V) :
    (edgeDot G).flip = edgeDot G := by ext i ξ; simp [mul_comm]
theorem edgeDot_comm {V : Type*} [Fintype V] (G : Digraph V) (i ξ : Edge G → ℝ) :
    edgeDot G i ξ = edgeDot G ξ i := by simp [mul_comm]

theorem edgeDot_basisVec_left {V : Type*} [Fintype V] (G : Digraph V)
    (e : Edge G) (ξ : Edge G → ℝ) : edgeDot G (basisVec e) ξ = ξ e := by
  classical rw [edgeDot_apply, Finset.sum_eq_single e
    (fun _ _ he ↦ by rw [basisVec_apply_of_ne he, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ e) h), basisVec_apply_self, one_mul]
theorem edgeDot_basisVec_right {V : Type*} [Fintype V] (G : Digraph V)
    (i : Edge G → ℝ) (e : Edge G) : edgeDot G i (basisVec e) = i e := by
  rw [edgeDot_comm, edgeDot_basisVec_left]
theorem continuous_edgeDot_left {V : Type*} [Fintype V] (G : Digraph V) (ξ : Edge G → ℝ) :
    Continuous fun i : Edge G → ℝ ↦ edgeDot G i ξ := by simp_rw [edgeDot_apply]; fun_prop
theorem continuous_edgeDot_right {V : Type*} [Fintype V] (G : Digraph V) (i : Edge G → ℝ) :
    Continuous (edgeDot G i) := by
  change Continuous fun ξ : Edge G → ℝ ↦ ∑ e : Edge G, i e * ξ e; fun_prop

/-- Every continuous linear functional on `Edge G → ℝ` is represented by `edgeDot G`. -/
theorem exists_edgeDot_eq {V : Type*} [Fintype V] (G : Digraph V) (ℓ : (Edge G → ℝ) →L[ℝ] ℝ) :
    ∃ ξ : Edge G → ℝ, ∀ i : Edge G → ℝ, edgeDot G i ξ = ℓ i := by
  refine ⟨fun e ↦ ℓ (basisVec e), fun i ↦ ?_⟩; classical
  have hi : i = ∑ e : Edge G, i e • basisVec e := (pi_eq_sum_univ i).trans
    (Finset.sum_congr rfl fun e _ ↦ by ext e'; by_cases h : e = e' <;> simp [h, basisVec_def])
  conv_rhs => rw [hi, map_sum]
  simp [edgeDot_apply, smul_eq_mul]

/-- Extended-real potential equal to `(H i : EReal)` on `orthant (Edge G)` and `⊤` off it. -/
noncomputable def orthantExt {V : Type*} {G : Digraph V} (H : (Edge G → ℝ) → ℝ)
    (i : Edge G → ℝ) : EReal := by
  classical exact if i ∈ orthant (Edge G) then (H i : EReal) else ⊤
theorem orthantExt_def {V : Type*} {G : Digraph V} (H : (Edge G → ℝ) → ℝ) (i : Edge G → ℝ) :
    orthantExt H i = by classical exact if i ∈ orthant (Edge G) then (H i : EReal) else ⊤ := rfl
@[simp] theorem orthantExt_of_mem {V : Type*} {G : Digraph V} (H : (Edge G → ℝ) → ℝ)
    {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) : orthantExt H i = (H i : EReal) := by
  classical simp [orthantExt_def, hi]
@[simp] theorem orthantExt_of_notMem {V : Type*} {G : Digraph V} (H : (Edge G → ℝ) → ℝ)
    {i : Edge G → ℝ} (hi : i ∉ orthant (Edge G)) : orthantExt H i = ⊤ := by
  classical simp [orthantExt_def, hi]
@[simp] theorem orthantExt_ne_bot {V : Type*} {G : Digraph V} (H : (Edge G → ℝ) → ℝ)
    (i : Edge G → ℝ) : orthantExt H i ≠ ⊥ := by classical rw [orthantExt_def]; split_ifs <;> simp
@[simp] theorem setOf_orthantExt_ne_top {V : Type*} {G : Digraph V} (H : (Edge G → ℝ) → ℝ) :
    {i : Edge G → ℝ | orthantExt H i ≠ ⊤} = orthant (Edge G) := by
  ext i; by_cases hi : i ∈ orthant (Edge G) <;> simp [hi]

/-- Convexity of the real epigraph of `orthantExt H` from convexity of `H` on the orthant. -/
theorem convex_epigraph_orthantExt {V : Type*} {G : Digraph V} {H : (Edge G → ℝ) → ℝ}
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) :
    Convex ℝ {p : (Edge G → ℝ) × ℝ | orthantExt H p.1 ≤ (p.2 : EReal)} := by
  classical simpa only [orthantExt_def] using
    (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := orthant (Edge G))).1 hconv

/-- Lower semicontinuity of `orthantExt H` when `H` is continuous on `orthant (Edge G)`. -/
theorem lowerSemicontinuous_orthantExt {V : Type*} {G : Digraph V} {H : (Edge G → ℝ) → ℝ}
    (hcont : ContinuousOn H (orthant (Edge G))) : LowerSemicontinuous (orthantExt H) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a; induction a using EReal.rec with
  | bot => rw [show orthantExt H ⁻¹' Set.Iic ⊥ = ∅ by ext i; simp]; exact isClosed_empty
  | top => rw [show orthantExt H ⁻¹' Set.Iic ⊤ = Set.univ by ext i; simp]; exact isClosed_univ
  | coe r =>
    rw [show orthantExt H ⁻¹' Set.Iic (r : EReal) = orthant (Edge G) ∩ H ⁻¹' Set.Iic r by
      ext i; by_cases hi : i ∈ orthant (Edge G) <;> simp [hi]]
    exact hcont.preimage_isClosed_of_isClosed (isClosed_orthant (Edge G)) isClosed_Iic

/-- Legendre–Fenchel conjugate `H*(ξ) = sup_{i ≥ 0} (ξ · i - H(i))` on `Edge G → ℝ`. -/
noncomputable def edgeConjugate {V : Type*} [Fintype V] {G : Digraph V}
    (H : (Edge G → ℝ) → ℝ) : (Edge G → ℝ) → EReal :=
  TauCeti.fenchelConjugate (edgeDot G) (orthantExt H)
theorem edgeConjugate_def {V : Type*} [Fintype V] {G : Digraph V} (H : (Edge G → ℝ) → ℝ) :
    edgeConjugate H = TauCeti.fenchelConjugate (edgeDot G) (orthantExt H) := rfl
@[simp, grind =] theorem edgeConjugate_apply {V : Type*} [Fintype V] {G : Digraph V}
    (H : (Edge G → ℝ) → ℝ) (ξ : Edge G → ℝ) :
    edgeConjugate H ξ = TauCeti.fenchelConjugate (edgeDot G) (orthantExt H) ξ := rfl
theorem edgeConjugate_ne_bot {V : Type*} [Fintype V] {G : Digraph V}
    (H : (Edge G → ℝ) → ℝ) (ξ : Edge G → ℝ) : edgeConjugate H ξ ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (edgeDot G) (x := (0 : Edge G → ℝ))
    (by simp [show (0 : Edge G → ℝ) ∈ orthant (Edge G) from fun _ ↦ le_rfl]) ξ

/-- Fenchel–Moreau biconjugacy `(H*)* = orthantExt H` for convex `C^1` potentials. -/
theorem orthantExt_biconjugate_eq {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) :
    TauCeti.fenchelConjugate (edgeDot G).flip (edgeConjugate H) = orthantExt H :=
  TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (exists_edgeDot_eq G)
    (convex_epigraph_orthantExt hconv) (lowerSemicontinuous_orthantExt hH.continuousOn)
    (orthantExt_ne_bot H)

end DualPairing

/-! ### 2. Constitutive Relation, Boundary Counterexample, and Interior Regularity -/

section ConstitutiveAndConjugate

private lemma mul_sub_nonneg_of_min {a b c : ℝ} (hc : 0 ≤ c) (hmin : min a b = 0) :
    0 ≤ b * (c - a) := by
  rcases min_cases a b with ⟨h, hle⟩ | ⟨h, _⟩ <;> rw [h] at hmin
  · rw [hmin, sub_zero]; exact mul_nonneg (hmin ▸ hle) hc
  · rw [hmin, zero_mul]

private lemma mem_subdifferential_orthantExt_iff {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} {i ξ : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) :
    ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H) i ↔
      ∀ j ∈ orthant (Edge G), H i + edgeDot G (j - i) ξ ≤ H j := by
  simp only [TauCeti.mem_subdifferential_iff, orthantExt_of_mem H hi, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine ⟨fun h j hj ↦ by simpa only [orthantExt_of_mem H hj, ← EReal.coe_add,
    EReal.coe_le_coe_iff] using h j, fun h j ↦ ?_⟩
  by_cases hj : j ∈ orthant (Edge G)
  · simpa only [orthantExt_of_mem H hj, ← EReal.coe_add, EReal.coe_le_coe_iff] using h j hj
  · simp [hj]

/-- Characterization of the constitutive relation `min i (∇H(i) - ξ) = 0` via the
subdifferential of `orthantExt H`. -/
theorem constitutive_iff_mem_subdifferential_orthantExt {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G))
    (ξ : Edge G → ℝ) : (∀ e : Edge G, min (i e) (gradWithin H i e - ξ e) = 0) ↔
      ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H) i := by
  rw [mem_subdifferential_orthantExt_iff hi]; constructor
  · intro hmin j hj
    have htan := sub_ge_fderivWithin_of_convexOn_orthant (orthant_def (Edge G) ▸ hconv) hi
      (by rw [← orthant_def (Edge G)]; exact hH.differentiableOn one_ne_zero i hi) hj
    rw [← orthant_def (Edge G), fderivWithin_orthant_apply] at htan
    have hsum : edgeDot G (j - i) ξ ≤ ∑ e : Edge G, gradWithin H i e * (j e - i e) :=
      (edgeDot_apply G (j - i) ξ).symm ▸ Finset.sum_le_sum fun e _ ↦ by
        have hne := mul_sub_nonneg_of_min (hj e) (hmin e); simp only [Pi.sub_apply]; linarith
    simp only [Pi.sub_apply] at htan; linarith
  · intro hsub e₀
    let γ : ℝ → Edge G → ℝ := fun t ↦ i + t • basisVec e₀
    have hmaps : MapsTo γ (Set.Ici (-i e₀)) (orthant (Edge G)) := fun t ht e ↦ by
      dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases he : e = e₀
      · subst he; rw [basisVec_apply_self, mul_one]; linarith [Set.mem_Ici.1 ht]
      · rw [basisVec_apply_of_ne he, mul_zero, add_zero]; exact hi e
    have hdw : HasDerivWithinAt (H ∘ γ) (gradWithin H i e₀) (Set.Ici (-i e₀)) 0 := by
      rw [gradWithin_apply, partialDerivWithin_def]
      exact (by simpa [γ] using (hH.differentiableOn one_ne_zero i hi).hasFDerivWithinAt
          : HasFDerivWithinAt H (fderivWithin ℝ H (orthant (Edge G)) i) (orthant (Edge G)) (γ 0)
        ).comp_hasDerivWithinAt 0 (by simpa [γ] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec e₀)).const_add i |>.hasDerivWithinAt)
        hmaps
    have hslope_le {t : ℝ} (ht : -i e₀ ≤ t) : t * ξ e₀ ≤ H (γ t) - H i := by
      have hj := hsub (γ t) (hmaps ht); dsimp only [γ] at hj
      rw [add_sub_cancel_left, map_smul, LinearMap.smul_apply, smul_eq_mul,
        edgeDot_basisVec_left] at hj; linarith
    have hle_slope : ξ e₀ ≤ gradWithin H i e₀ := by
      have hsubI : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {(0 : ℝ)} := fun _ ht ↦ ⟨le_of_lt ht, ht.ne'⟩
      refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.1 (hdw.mono fun _ ht ↦
        (neg_nonpos.2 (hi e₀)).trans ht)).mono_left (nhdsWithin_mono 0 hsubI)) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hj := hslope_le ((neg_nonpos.2 (hi e₀)).trans ht.le)
      simp only [slope_def_field, Function.comp_apply, show γ 0 = i by simp [γ], sub_zero]
      rw [le_div_iff₀ ht]; linarith
    by_cases he : i e₀ = 0
    · rw [he, min_eq_left (sub_nonneg.2 hle_slope)]
    · have hi_pos : 0 < i e₀ := lt_of_le_of_ne (hi e₀) (Ne.symm he)
      have hsubI' : Set.Iio (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ) := fun _ ht ↦ ne_of_lt ht
      have hge_slope : gradWithin H i e₀ ≤ ξ e₀ := by
        refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hdw.hasDerivAt
          (Ici_mem_nhds (neg_lt_zero.2 hi_pos)))).mono_left (nhdsWithin_mono 0 hsubI')) ?_
        filter_upwards [mem_nhdsWithin.2 ⟨Set.Ioi (-i e₀), isOpen_Ioi, neg_lt_zero.2 hi_pos,
          fun _ h ↦ h⟩] with t ⟨ht1, ht2⟩
        have hj := hslope_le ht1.le
        simp only [slope_def_field, Function.comp_apply, show γ 0 = i by simp [γ], sub_zero]
        rw [div_le_iff_of_neg ht2]; linarith
      rw [le_antisymm hle_slope hge_slope, sub_self, min_eq_right (hi e₀)]

/-- Constitutive–subdifferential equivalence (`lem:cons_rel`, part 1): for convex `C^1` `H` on
`orthant (Edge G)` and `i ∈ orthant (Edge G)`, `min i (∇H(i) - ξ) = 0` holds iff
`i ∈ ∂H*(ξ)`. -/
theorem constitutive_iff_mem_subdifferential_edgeConjugate {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G))
    (ξ : Edge G → ℝ) : (∀ e : Edge G, min (i e) (gradWithin H i e - ξ e) = 0) ↔
      i ∈ TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) ξ := by
  rw [constitutive_iff_mem_subdifferential_orthantExt hH hconv hi ξ, edgeConjugate_def,
    ← TauCeti.mem_subdifferential_fenchelConjugate_iff (B := edgeDot G)
      (congrFun (orthantExt_biconjugate_eq hH hconv) i)]

private lemma mem_orthant_and_subdifferential_of_conjugate {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hconv : ConvexOn ℝ (orthant (Edge G)) H) {i ξ : Edge G → ℝ}
    (hi : i ∈ TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) ξ) :
    i ∈ orthant (Edge G) ∧ ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H) i := by
  have hsub' : ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H) i := by
    rwa [← TauCeti.mem_subdifferential_fenchelConjugate_iff (B := edgeDot G)
      (congrFun (orthantExt_biconjugate_eq hH hconv) i)]
  have hnt := TauCeti.ne_top_of_mem_subdifferential (edgeDot G) hsub'
  rw [← Set.mem_ofPred_eq (p := fun z ↦ orthantExt H z ≠ ⊤), setOf_orthantExt_ne_top] at hnt
  exact ⟨hnt, hsub'⟩

/-- Boundary counterexample to literal `lem:cons_rel` (`main.tex` line 1274): on a single-edge
`Fin 2` digraph with `H(i) = i e₀ + (1 + i e₀)⁻¹`, the potential `H` is `C^1` and strictly convex
on the orthant, yet `ξ₀ ≡ 1` lies in `{ξ | edgeConjugate H ξ ≠ ⊤}` (with `edgeConjugate H ξ₀ = 0`)
while `∂H*(ξ₀) = ∅`, no `i ∈ orthant (Edge G)` solves `min i (∇H(i) - ξ₀) = 0`, and
`(edgeConjugate H ·).toReal` is not differentiable at `ξ₀` within `{ξ | edgeConjugate H ξ ≠ ⊤}`. -/
theorem lem_cons_rel_boundary_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (H : (Edge G → ℝ) → ℝ) (ξ₀ : Edge G → ℝ),
      ContDiffOn ℝ 1 H (orthant (Edge G)) ∧ StrictConvexOn ℝ (orthant (Edge G)) H ∧
      edgeConjugate H ξ₀ ≠ ⊤ ∧ TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) ξ₀ = ∅ ∧
      (¬ ∃ i ∈ orthant (Edge G), ∀ e : Edge G, min (i e) (gradWithin H i e - ξ₀ e) = 0) ∧
      ¬ DifferentiableWithinAt ℝ (fun ξ ↦ (edgeConjugate H ξ).toReal)
        {ξ : Edge G → ℝ | edgeConjugate H ξ ≠ ⊤} ξ₀ := by
  let G : Digraph (Fin 2) := ⟨fun x y ↦ x = 0 ∧ y = 1⟩; let e₀ : Edge G := Edge.mk' ⟨rfl, rfl⟩
  have hsum (f : Edge G → ℝ) : (∑ e : Edge G, f e) = f e₀ := Finset.sum_eq_single e₀
    (fun e _ he ↦ absurd (Edge.ext e.adj.1 e.adj.2) he) fun h ↦ absurd (Finset.mem_univ e₀) h
  let H : (Edge G → ℝ) → ℝ := fun i ↦ i e₀ + (1 + i e₀)⁻¹
  let ξ₀ : Edge G → ℝ := fun _ ↦ (1 : ℝ)
  let p : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e₀
  have hH_cd : ContDiffOn ℝ 1 H (orthant (Edge G)) := p.contDiff.contDiffOn.add
    (ContDiffOn.inv (contDiffOn_const.add p.contDiff.contDiffOn) fun i hi ↦ by linarith [hi e₀])
  let φ : ℝ → ℝ := fun x ↦ x + (1 + x)⁻¹
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := continuousOn_id.fun_add
    ((continuousOn_const.fun_add continuousOn_id).inv₀ fun _ hx ↦ by
      dsimp; linarith [Set.mem_Ici.1 hx])
  have hd (z : ℝ) (hz : z ∈ Set.Ioi (0 : ℝ)) : deriv φ z = 1 - ((1 + z) ^ 2)⁻¹ := (by
    convert (hasDerivAt_id' z).fun_add (((hasDerivAt_id' z).const_add 1).inv (by
      dsimp; linarith [Set.mem_Ioi.1 hz])) using 1; ring :
    HasDerivAt φ (1 - ((1 + z) ^ 2)⁻¹) z).deriv
  have hφ_strict : StrictConvexOn ℝ (Set.Ici 0) φ :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hφ_cont (by
      rw [interior_Ici]; intro x hx y hy hxy; rw [hd x hx, hd y hy]
      linarith [inv_strictAnti₀ (sq_pos_of_pos (by linarith [Set.mem_Ioi.1 hx]))
        (by nlinarith [Set.mem_Ioi.1 hx] : (1 + x) ^ 2 < (1 + y) ^ 2)])
  have hH_strict : StrictConvexOn ℝ (orthant (Edge G)) H := ⟨convex_orthant (Edge G),
    fun i hi j hj hij a b ha hb hab ↦ by
      simpa [H, φ, smul_eq_mul] using hφ_strict.2 (hi e₀) (hj e₀)
        (fun h ↦ hij (funext fun e ↦ by rw [Edge.ext (e₂ := e₀) e.adj.1 e.adj.2, h])) ha hb hab⟩
  have hconj_eq : edgeConjugate H ξ₀ = (0 : EReal) := by
    refine le_antisymm (TauCeti.fenchelConjugate_le (edgeDot G) fun i ↦ ?_) ?_
    · by_cases hi : i ∈ orthant (Edge G)
      · rw [orthantExt_of_mem H hi, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
          edgeDot_apply, hsum]; dsimp only [ξ₀, H]
        linarith [(inv_pos.2 (by linarith [hi e₀] : 0 < 1 + i e₀)).le]
      · rw [orthantExt_of_notMem H hi, EReal.sub_top]; exact bot_le
    · by_contra! hlt; have htop := ne_top_of_lt hlt
      have hr : (edgeConjugate H ξ₀).toReal < 0 := by rwa [← EReal.coe_lt_coe_iff,
        EReal.coe_toReal htop (edgeConjugate_ne_bot H ξ₀), EReal.coe_zero]
      let y : ℝ := (-(edgeConjugate H ξ₀).toReal)⁻¹; have hy0 : 0 < y := inv_pos.2 (neg_pos.2 hr)
      have hsub := TauCeti.sub_le_fenchelConjugate (edgeDot G) (orthantExt H) (fun _ ↦ y) ξ₀
      rw [← edgeConjugate_apply, orthantExt_of_mem H (fun _ ↦ hy0.le), ← EReal.coe_sub,
        ← EReal.coe_toReal htop (edgeConjugate_ne_bot H ξ₀), EReal.coe_le_coe_iff,
        edgeDot_apply, hsum] at hsub; dsimp only [ξ₀, H] at hsub
      linarith [inv_strictAnti₀ hy0 (lt_one_add y), inv_inv (-(edgeConjugate H ξ₀).toReal)]
  have hno_sol : ¬ ∃ i ∈ orthant (Edge G),
      ∀ e : Edge G, min (i e) (gradWithin H i e - ξ₀ e) = 0 := by
    rintro ⟨i, hi, hmin⟩
    have hfd_inv : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-((1 + i e₀) ^ 2)⁻¹) (p i) := by
      convert ((hasDerivAt_id' (p i)).const_add 1).inv (by dsimp [p]; linarith [hi e₀]) using 1
      dsimp [p]; ring
    have hfd : HasFDerivAt H ((1 - ((1 + i e₀) ^ 2)⁻¹) • p) i := (p.hasFDerivAt.fun_add
      (hfd_inv.comp_hasFDerivAt i p.hasFDerivAt)).congr_fderiv (by ext v; simp [p]; ring)
    have hgrad : gradWithin H i e₀ = 1 - ((1 + i e₀) ^ 2)⁻¹ := by
      rw [gradWithin_apply, partialDerivWithin_def,
        hfd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant (Edge G) i hi)]; simp [p]
    have hpos : 0 < ((1 + i e₀) ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos (by linarith [hi e₀]))
    have hneg : gradWithin H i e₀ - ξ₀ e₀ < 0 := by rw [hgrad]; dsimp only [ξ₀]; linarith
    linarith [hmin e₀, min_le_right (i e₀) (gradWithin H i e₀ - ξ₀ e₀), hneg]
  have hsub_empty : TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) ξ₀ = ∅ := by
    ext i; simp only [Set.mem_empty_iff_false, iff_false]; intro hi_sub
    obtain ⟨hi_orth, hi_sub'⟩ :=
      mem_orthant_and_subdifferential_of_conjugate hH_cd hH_strict.convexOn hi_sub
    exact hno_sol ⟨i, hi_orth,
      (constitutive_iff_mem_subdifferential_orthantExt hH_cd hH_strict.convexOn hi_orth ξ₀).2
        hi_sub'⟩
  refine ⟨Fin 2, inferInstance, G, H, ξ₀, hH_cd, hH_strict,
    by rw [hconj_eq]; exact EReal.zero_ne_top, hsub_empty, hno_sol, fun hdiff ↦ ?_⟩
  let D : Set (Edge G → ℝ) := {ξ | edgeConjugate H ξ ≠ ⊤}
  let ψ : (Edge G → ℝ) → ℝ := fun ξ ↦ (edgeConjugate H ξ).toReal
  set L : (Edge G → ℝ) →L[ℝ] ℝ := fderivWithin ℝ ψ D ξ₀
  obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 (by
    simpa only [one_mul, Real.norm_eq_abs] using (hdiff.hasFDerivWithinAt.isLittleO).bound
      (zero_lt_one' ℝ) : ∀ᶠ ζ in 𝓝[D] ξ₀, |ψ ζ - ψ ξ₀ - L (ζ - ξ₀)| ≤ ‖ζ - ξ₀‖)
  let M : ℝ := |L (basisVec e₀)| + ‖basisVec e₀‖ + 2
  let r : ℝ := min (1 / 2 : ℝ) (min (δ / (2 * (‖basisVec e₀‖ + 1))) (1 / M))
  have hr0 : 0 < r := by positivity
  let ζ : Edge G → ℝ := ξ₀ - (r ^ 2) • basisVec e₀
  have hupper : edgeConjugate H ζ ≤ ((r ^ 2 - 2 * r : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le (edgeDot G) fun i ↦ ?_; by_cases hi : i ∈ orthant (Edge G)
    · rw [orthantExt_of_mem H hi, ← EReal.coe_sub, EReal.coe_le_coe_iff, edgeDot_apply, hsum]
      have hpos : 0 < 1 + i e₀ := by linarith [hi e₀]
      have hsq : 0 ≤ (r * (1 + i e₀) - 1) ^ 2 / (1 + i e₀) := by positivity
      have halg : (r * (1 + i e₀) - 1) ^ 2 / (1 + i e₀) = (r ^ 2 - 2 * r) -
          (i e₀ * (1 - r ^ 2) - (i e₀ + (1 + i e₀)⁻¹)) := by field_simp; ring
      simp only [ζ, ξ₀, H, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, basisVec_apply_self,
        mul_one] at *; linarith
    · rw [orthantExt_of_notMem H hi, EReal.sub_top]; exact bot_le
  have hψ_le : ψ ζ ≤ r ^ 2 - 2 * r := (EReal.toReal_le_toReal hupper (edgeConjugate_ne_bot H ζ)
    (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  have hnorm : ‖ζ - ξ₀‖ = r ^ 2 * ‖basisVec e₀‖ := by simp [ζ, norm_smul]
  have hrδ : ‖ζ - ξ₀‖ < δ := by
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h2 : r * (‖basisVec e₀‖ + 1) ≤ δ / 2 := (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)).trans_eq (by field_simp)
    rw [hnorm]; nlinarith [norm_nonneg (basisVec e₀)]
  have hbe := hball ⟨(dist_eq_norm ζ ξ₀).trans_lt hrδ, ne_top_of_le_ne_top (EReal.coe_ne_top _)
    hupper⟩
  rw [hnorm, show ζ - ξ₀ = -(r ^ 2 • basisVec e₀) by simp [ζ], map_neg, map_smul, smul_eq_mul,
    show ψ ξ₀ = 0 by dsimp only [ψ]; rw [hconj_eq]; rfl] at hbe
  have hmul_le : r * M ≤ 1 := (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
    (min_le_right _ _)) (by positivity)).trans_eq (one_div_mul_cancel (by positivity))
  have h2_le : 2 ≤ r * M := le_of_mul_le_mul_left (by
    dsimp only [M]; nlinarith [le_abs_self (L (basisVec e₀)), (abs_le.1 hbe).1] :
    r * 2 ≤ r * (r * M)) hr0
  linarith

section InteriorRegularity

private lemma inner_euclideanSpace_eq_edgeDot {V : Type*} [Fintype V] {G : Digraph V}
    (x y : EuclideanSpace ℝ (Edge G)) : inner ℝ x y =
      edgeDot G (EuclideanSpace.equiv (Edge G) ℝ x) (EuclideanSpace.equiv (Edge G) ℝ y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, edgeDot_apply]
  change y.ofLp ⬝ᵥ x.ofLp = ∑ e : Edge G, x.ofLp e * y.ofLp e; simp only [dotProduct, mul_comm]

private lemma eq_of_mem_subdifferential_orthantExt {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H)
    {i₁ i₂ ξ : Edge G → ℝ} (hi₁ : i₁ ∈ orthant (Edge G)) (hi₂ : i₂ ∈ orthant (Edge G))
    (h₁ : ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H) i₁)
    (h₂ : ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H) i₂) : i₁ = i₂ :=
  (hstrict.sub_concaveOn (((edgeDot G).flip ξ).concaveOn (convex_orthant _))).eq_of_isMinOn
    (fun j hj ↦ by have hs := (mem_subdifferential_orthantExt_iff hi₁).1 h₁ j hj
                   rw [map_sub, LinearMap.sub_apply] at hs
                   change H i₁ - edgeDot G i₁ ξ ≤ H j - edgeDot G j ξ; linarith)
    (fun j hj ↦ by have hs := (mem_subdifferential_orthantExt_iff hi₂).1 h₂ j hj
                   rw [map_sub, LinearMap.sub_apply] at hs
                   change H i₂ - edgeDot G i₂ ξ ≤ H j - edgeDot G j ξ; linarith) hi₁ hi₂

private lemma mem_subdifferential_euclid_iff {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (x ξ : EuclideanSpace ℝ (Edge G)) :
    x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Edge G)))
        (edgeConjugate H ∘ EuclideanSpace.equiv (Edge G) ℝ) ξ ↔
      EuclideanSpace.equiv (Edge G) ℝ x ∈ TauCeti.subdifferential (edgeDot G).flip
        (edgeConjugate H) (EuclideanSpace.equiv (Edge G) ℝ ξ) := by
  let Φ := EuclideanSpace.equiv (Edge G) ℝ
  simp only [TauCeti.mem_subdifferential_iff, Function.comp_apply, LinearMap.flip_apply,
    innerₗ_apply_apply]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h ζ' ↦ ?_, fun h ξ' ↦ ?_⟩)
  · have h' := h (Φ.symm ζ')
    rw [show Φ.symm ζ' - ξ = Φ.symm (ζ' - Φ ξ) by rw [map_sub, Φ.symm_apply_apply],
      inner_euclideanSpace_eq_edgeDot] at h'
    dsimp only [Φ] at h' ⊢; rwa [Φ.apply_symm_apply, edgeDot_comm] at h'
  · have h' := h (Φ ξ'); rwa [← map_sub, ← inner_euclideanSpace_eq_edgeDot, real_inner_comm] at h'

private lemma edgeConjugate_comp_euclid_eq {V : Type*} [Fintype V] {G : Digraph V}
    (H : (Edge G → ℝ) → ℝ) : (edgeConjugate H ∘ EuclideanSpace.equiv (Edge G) ℝ) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Edge G)))
        (orthantExt H ∘ EuclideanSpace.equiv (Edge G) ℝ) := by
  let Φ := EuclideanSpace.equiv (Edge G) ℝ; ext ξ; simp only [Function.comp_apply,
    edgeConjugate_apply, TauCeti.fenchelConjugate_apply, innerₗ_apply_apply]
  exact le_antisymm (iSup_le fun i ↦ le_iSup_of_le (Φ.symm i) (by
    rw [inner_euclideanSpace_eq_edgeDot, Φ.apply_symm_apply]))
    (iSup_le fun x ↦ le_iSup_of_le (Φ x) (by rw [inner_euclideanSpace_eq_edgeDot]))

private lemma interior_dom_euclid_eq {V : Type*} [Fintype V] {G : Digraph V}
    (H : (Edge G → ℝ) → ℝ) :
    interior {ξ : EuclideanSpace ℝ (Edge G) |
        (edgeConjugate H ∘ EuclideanSpace.equiv (Edge G) ℝ) ξ ≠ ⊤} =
      EuclideanSpace.equiv (Edge G) ℝ ⁻¹' interior {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤} :=
  ((EuclideanSpace.equiv (Edge G) ℝ).toHomeomorph.preimage_interior
    {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤}).symm

private lemma grad_selection_euclid {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) : let E := EuclideanSpace ℝ (Edge G)
    let g := edgeConjugate H ∘ EuclideanSpace.equiv (Edge G) ℝ; let D := interior {ξ : E | g ξ ≠ ⊤}
    ∃ T : E → E, ContinuousOn T D ∧ ∀ ξ ∈ D, T ξ ∈ TauCeti.subdifferential (innerₗ E) g ξ ∧
      HasGradientAt (fun z ↦ (g z).toReal) (T ξ) ξ := by
  intro E g D
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    dsimp only [g]; rw [edgeConjugate_comp_euclid_eq]
    exact TauCeti.convex_epigraph_fenchelConjugate _ _
  have hg_bot : ∀ ξ : E, g ξ ≠ ⊥ := fun ξ ↦ edgeConjugate_ne_bot H _
  have hlift {ξ x : E} (hx : x ∈ TauCeti.subdifferential (innerₗ E) g ξ) :
      EuclideanSpace.equiv (Edge G) ℝ x ∈ orthant (Edge G) ∧
      EuclideanSpace.equiv (Edge G) ℝ ξ ∈ TauCeti.subdifferential (edgeDot G) (orthantExt H)
        (EuclideanSpace.equiv (Edge G) ℝ x) :=
    mem_orthant_and_subdifferential_of_conjugate hH hstrict.convexOn
      ((mem_subdifferential_euclid_iff x ξ).1 hx)
  have huniq {ξ x₁ x₂ : E} (hx₁ : x₁ ∈ TauCeti.subdifferential (innerₗ E) g ξ)
      (hx₂ : x₂ ∈ TauCeti.subdifferential (innerₗ E) g ξ) : x₁ = x₂ :=
    (EuclideanSpace.equiv (Edge G) ℝ).injective (eq_of_mem_subdifferential_orthantExt hstrict
      (hlift hx₁).1 (hlift hx₂).1 (hlift hx₁).2 (hlift hx₂).2)
  classical
  let T : E → E := fun ξ ↦ if h : ξ ∈ D then
    (TauCeti.nonempty_subdifferential_of_mem_interior hg_conv hg_bot h).choose else 0
  have hT_mem {ξ : E} (hξ : ξ ∈ D) : T ξ ∈ TauCeti.subdifferential (innerₗ E) g ξ := by
    dsimp only [T]; rw [dite_eq_left hξ]
    exact (TauCeti.nonempty_subdifferential_of_mem_interior hg_conv hg_bot hξ).choose_spec
  have hT_cont : ContinuousOn T D := fun ξ₀ hξ₀ ↦ ContinuousAt.continuousWithinAt <| by
    by_contra hnc; rw [Metric.continuousAt_iff] at hnc; push Not at hnc; obtain ⟨ε, hε, hbad⟩ := hnc
    obtain ⟨r, hr, hrD⟩ : ∃ r > 0, Metric.closedBall ξ₀ r ⊆ D :=
      Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hξ₀)
    have hK := TauCeti.isCompact_setOf_mem_subdifferential hg_conv hg_bot
      (isCompact_closedBall ξ₀ r) hrD
    choose seq hseq_dist hseq_eps using
      fun n : ℕ ↦ hbad (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))
    have hseq_K : ∀ n : ℕ, (seq n, T (seq n)) ∈ {z : E × E | z.1 ∈ Metric.closedBall ξ₀ r ∧
        z.2 ∈ TauCeti.subdifferential (innerₗ E) g z.1} := fun n ↦
      ⟨(lt_of_lt_of_le (hseq_dist n) (min_le_left _ _)).le,
        hT_mem (hrD (lt_of_lt_of_le (hseq_dist n) (min_le_left _ _)).le)⟩
    obtain ⟨⟨ξ', y'⟩, hy'K, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hseq_K
    have hseq_lim : Tendsto seq atTop (𝓝 ξ₀) := by
      rw [Metric.tendsto_atTop]; intro η hη; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      exact ⟨N, fun n hn ↦ (hseq_dist n).trans_le ((min_le_right _ _).trans
        ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
          hN.le))⟩
    have hξ'_eq : ξ' = ξ₀ := tendsto_nhds_unique
      ((continuous_fst.tendsto (ξ', y')).comp hφ_lim) (hseq_lim.comp hφ_mono.tendsto_atTop)
    rw [hξ'_eq] at hy'K hφ_lim
    have hy'_eq : y' = T ξ₀ := huniq hy'K.2 (hT_mem hξ₀)
    rw [hy'_eq] at hφ_lim
    have hsnd : Tendsto (fun n ↦ T (seq (φ n))) atTop (𝓝 (T ξ₀)) :=
      (continuous_snd.tendsto (ξ₀, T ξ₀)).comp hφ_lim
    have hdist_lim : Tendsto (fun n ↦ dist (T (seq (φ n))) (T ξ₀)) atTop (𝓝 0) := by
      simpa [dist_self] using hsnd.dist (tendsto_const_nhds (x := T ξ₀))
    linarith [ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hseq_eps (φ n))]
  exact ⟨T, hT_cont, fun ξ hξ ↦ ⟨hT_mem hξ, TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient
    ((hT_cont ξ hξ).continuousAt (isOpen_interior.mem_nhds hξ))
    (Filter.eventually_of_mem (isOpen_interior.mem_nhds hξ) fun _ h ↦ hT_mem h)⟩⟩

private lemma exists_grad_subdifferential_of_mem_interior {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) {ξ : Edge G → ℝ}
    (hξ : ξ ∈ interior {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤}) :
    let i₀ : Edge G → ℝ := fun e ↦ fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal) ξ (basisVec e)
    i₀ ∈ orthant (Edge G) ∧ i₀ ∈ TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) ξ := by
  let Φ := EuclideanSpace.equiv (Edge G) ℝ; let E := EuclideanSpace ℝ (Edge G)
  obtain ⟨T, _, hT⟩ := grad_selection_euclid hH hstrict
  obtain ⟨hT_mem, hgrad⟩ := hT (Φ.symm ξ) (by
    rw [interior_dom_euclid_eq]; dsimp only [Φ]; rwa [Set.mem_preimage, Φ.apply_symm_apply])
  have hfderiv : HasFDerivAt (fun ζ ↦ (edgeConjugate H ζ).toReal)
      ((InnerProductSpace.toDual ℝ E (T (Φ.symm ξ))).comp (Φ.symm : (Edge G → ℝ) →L[ℝ] E)) ξ :=
    ((hasGradientAt_iff_hasFDerivAt.1 hgrad).comp ξ
      (Φ.symm : (Edge G → ℝ) →L[ℝ] E).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall
        fun ζ ↦ by dsimp only [Function.comp_apply, Φ]; rw [Φ.apply_symm_apply])
  have hi₀_sub : Φ (T (Φ.symm ξ)) ∈
      TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) ξ := by
    have h := (mem_subdifferential_euclid_iff (H := H) (T (Φ.symm ξ)) (Φ.symm ξ)).1 hT_mem
    dsimp only [Φ] at h; rwa [Φ.apply_symm_apply] at h
  rw [show (fun e : Edge G ↦ fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal) ξ (basisVec e)) =
    Φ (T (Φ.symm ξ)) by ext e; rw [hfderiv.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, InnerProductSpace.toDual_apply_apply,
      inner_euclideanSpace_eq_edgeDot, Φ.apply_symm_apply, edgeDot_basisVec_right]]
  exact ⟨(mem_orthant_and_subdifferential_of_conjugate hH hstrict.convexOn hi₀_sub).1, hi₀_sub⟩

end InteriorRegularity

/-- Interior `C^1` regularity of the Legendre–Fenchel conjugate (`lem:cons_rel`, part 2): when
`H` is `C^1` and strictly convex on `orthant (Edge G)`, `(edgeConjugate H ·).toReal` is `C^1` on
`interior {ξ | edgeConjugate H ξ ≠ ⊤}`. -/
theorem contDiffOn_one_edgeConjugate_interior {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) :
    ContDiffOn ℝ 1 (fun ξ : Edge G → ℝ ↦ (edgeConjugate H ξ).toReal)
      (interior {ξ : Edge G → ℝ | edgeConjugate H ξ ≠ ⊤}) := by
  let Φ := EuclideanSpace.equiv (Edge G) ℝ; let E := EuclideanSpace ℝ (Edge G)
  let g := edgeConjugate H ∘ Φ; let D := interior {ξ : E | g ξ ≠ ⊤}
  obtain ⟨T, hT_cont, hT⟩ := grad_selection_euclid hH hstrict
  have hcd_euclid : ContDiffOn ℝ 1 (fun z : E ↦ (g z).toReal) D := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun ξ hξ ↦ (hT ξ hξ).2.differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.2
        (((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hT_cont).congr
          fun ξ hξ ↦ (hasGradientAt_iff_hasFDerivAt.1 (hT ξ hξ).2).fderiv)⟩
  refine (hcd_euclid.comp (Φ.symm : (Edge G → ℝ) →L[ℝ] E).contDiff.contDiffOn fun ζ hζ ↦ by
    dsimp only [D, Φ]; rw [ContinuousLinearEquiv.coe_coe, interior_dom_euclid_eq,
      Set.mem_preimage, Φ.apply_symm_apply]; exact hζ).congr fun ζ _ ↦ by
    dsimp only [g, Function.comp_apply]; rw [ContinuousLinearEquiv.coe_coe, Φ.apply_symm_apply]

/-- The gradient of `(edgeConjugate H ·).toReal` on `interior (Dom H*)` lies in `orthant`. -/
theorem grad_edgeConjugate_mem_orthant {V : Type*} [Fintype V] {G : Digraph V}
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) {ξ : Edge G → ℝ}
    (hξ : ξ ∈ interior {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤}) :
    (fun e : Edge G ↦ fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal) ξ (basisVec e)) ∈
      orthant (Edge G) :=
  (exists_grad_subdifferential_of_mem_interior hH hstrict hξ).1

/-- Exact constitutive–gradient equivalence on `interior (Dom H*)` (`lem:cons_rel`, part 2):
for `C^1` strictly convex `H` and `ξ ∈ interior (Dom H*)`, `min i (∇H(i) - ξ) = 0` holds iff
`i e = ∂_e H*(ξ)` for every edge `e`. -/
theorem constitutive_iff_eq_grad_edgeConjugate_of_mem_interior {V : Type*} [Fintype V]
    {G : Digraph V} {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) {ξ : Edge G → ℝ}
    (hξ : ξ ∈ interior {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤}) (i : Edge G → ℝ) :
    (∀ e : Edge G, min (i e) (gradWithin H i e - ξ e) = 0) ↔
      i = fun e : Edge G ↦ fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal) ξ (basisVec e) := by
  obtain ⟨hi₀_orth, hi₀_sub⟩ := exists_grad_subdifferential_of_mem_interior hH hstrict hξ
  refine ⟨fun hmin ↦ ?_, fun heq ↦ heq ▸ (constitutive_iff_mem_subdifferential_edgeConjugate hH
    hstrict.convexOn hi₀_orth ξ).2 hi₀_sub⟩
  have hi_orth : i ∈ orthant (Edge G) := fun e ↦ (hmin e) ▸ min_le_left _ _
  exact eq_of_mem_subdifferential_orthantExt hstrict hi_orth hi₀_orth
    (constitutive_iff_mem_subdifferential_orthantExt hH hstrict.convexOn hi_orth ξ |>.1 hmin)
    (mem_orthant_and_subdifferential_of_conjugate hH hstrict.convexOn hi₀_sub).2

end ConstitutiveAndConjugate

/-! ### 3. Elliptic Characterization of Beckmann Minimizers (`eq:ellip`) -/

section EllipticCorollary

/-- Uniqueness of Beckmann minimizers for a strictly convex potential over any convex `M`. -/
theorem beckmannMinimizers_subsingleton_of_strictConvexOn {V : Type*} [Fintype V] {G : Digraph V}
    {M : Set (V → ℝ)} (hM : Convex ℝ M) {H : (Edge G → ℝ) → ℝ}
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) :
    (BeckmannMinimizers G M H).Subsingleton := by
  intro i₁ hi₁ i₂ hi₂; rw [mem_beckmannMinimizers_iff] at hi₁ hi₂
  let C : Set (Edge G → ℝ) := {j ∈ orthant (Edge G) | divFlow j ∈ M}
  have hC_sub : C ⊆ orthant (Edge G) := fun _ hj ↦ hj.1
  have hC_conv : Convex ℝ C := fun _ hx _ hy a b ha hb hab ↦
    ⟨convex_orthant (Edge G) hx.1 hy.1 ha hb hab,
      by simpa only [divFlow_add, divFlow_smul] using hM hx.2 hy.2 ha hb hab⟩
  exact (hstrict.subset hC_sub hC_conv).eq_of_isMinOn hi₁.2.2 hi₂.2.2
    ⟨hi₁.1, hi₁.2.1⟩ ⟨hi₂.1, hi₂.2.1⟩

/-- Complete KKT–subdifferential characterization of Beckmann minimizers for affine-constrained
problems `{f | A₁ f = b₁ ∧ b₂ ≤ A₂ f}` and convex `C^1` potentials. -/
theorem beckmannMinimizers_affine_kkt_iff {V ι₁ ι₂ : Type*} [Fintype V] [Fintype ι₁] [Fintype ι₂]
    {G : Digraph V} (A₁ : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ)) (A₂ : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ))
    (b₁ : ι₁ → ℝ) (b₂ : ι₂ → ℝ) {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G))) (hconv : ConvexOn ℝ (orthant (Edge G)) H)
    (iStar : Edge G → ℝ) : iStar ∈ BeckmannMinimizers G {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} H ↔
      ∃ (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ), let u : V → ℝ := linAdjoint A₁ u₁ - linAdjoint A₂ u₂
        iStar ∈ orthant (Edge G) ∧
          iStar ∈ TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) (gradNode u) ∧
          A₁ (divFlow iStar) = b₁ ∧ ∀ j : ι₂, min (A₂ (divFlow iStar) j - b₂ j) (u₂ j) = 0 := by
  refine ⟨fun hi ↦ ?_, fun ⟨u₁, u₂, hi_orth, hsub, heq, hcomp⟩ ↦
    beckmann_kkt_sufficiency_of_convex A₁ A₂ b₁ b₂ hH hconv u₁ u₂
      ((constitutive_iff_mem_subdifferential_edgeConjugate hH hconv hi_orth _).2 hsub) hcomp heq⟩
  obtain ⟨u₁, u₂, hconst, hcomp, heq⟩ := beckmann_kkt_necessity A₁ A₂ b₁ b₂ hH hi
  have hi_orth : iStar ∈ orthant (Edge G) := (mem_beckmannMinimizers_iff.1 hi).1
  exact ⟨u₁, u₂, hi_orth,
    (constitutive_iff_mem_subdifferential_edgeConjugate hH hconv hi_orth _).1 hconst, heq, hcomp⟩

/-- Existence, uniqueness, and discrete elliptic characterization (`eq:ellip`, Corollary in §3.6):
under the mass-normalization and feasibility hypotheses of `beckmann_equiv_opt` and the standing
monotonicity `0 ≤ gradWithin H` on the orthant, a `C^1` strictly convex potential `H` admits a
unique Beckmann minimizer `iStar`, characterized via Lagrange multipliers `u = A₁ᵀ u₁ - A₂ᵀ u₂`
satisfying `iStar ∈ ∂H*(Du)` (and `iStar = ∇H*(Du)` wherever `Du ∈ interior (Dom H*)`). -/
theorem elliptic_beckmann_unique_minimizer {V ι₁ ι₂ : Type*} [Fintype V] [Fintype ι₁]
    [Fintype ι₂] {G : Digraph V} (A₁ : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ))
    (A₂ : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₁ : ι₁ → ℝ) (b₂ : ι₂ → ℝ)
    (hMsub : {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} ⊆
      {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V}) (hne : {i ∈ orthant (Edge G) |
      divFlow i ∈ {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f}}.Nonempty)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H)
    (hgrad : ∀ i ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H i e) : (∃! iStar : Edge G → ℝ,
      iStar ∈ BeckmannMinimizers G {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} H) ∧ ∀ iStar : Edge G → ℝ,
        iStar ∈ BeckmannMinimizers G {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} H →
          ∃ (u₁ : ι₁ → ℝ) (u₂ : ι₂ → ℝ), let u : V → ℝ := linAdjoint A₁ u₁ - linAdjoint A₂ u₂
            iStar ∈ TauCeti.subdifferential (edgeDot G).flip (edgeConjugate H) (gradNode u) ∧
              A₁ (divFlow iStar) = b₁ ∧ (∀ j : ι₂, min (A₂ (divFlow iStar) j - b₂ j) (u₂ j) = 0) ∧
              (gradNode u ∈ interior {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤} →
                iStar = fun e : Edge G ↦
                  fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal) (gradNode u) (basisVec e)) := by
  let M : Set (V → ℝ) := {f | A₁ f = b₁ ∧ b₂ ≤ A₂ f}
  have hM_closed : IsClosed M := (show M = (A₁ ⁻¹' {b₁}) ∩ ⋂ j : ι₂, {f : V → ℝ | b₂ j ≤ A₂ f j}
      by ext f; simp [M, Pi.le_def]) ▸ (isClosed_singleton.preimage
    A₁.continuous_of_finiteDimensional).inter (isClosed_iInter fun j ↦ isClosed_le continuous_const
      ((continuous_apply j).comp A₂.continuous_of_finiteDimensional))
  have hM_conv : Convex ℝ M := fun f₁ ⟨h11, h12⟩ f₂ ⟨h21, h22⟩ a b ha hb hab ↦
    ⟨by rw [map_add, map_smul, map_smul, h11, h21, ← add_smul, hab, one_smul], fun j ↦ by
      simpa [map_add, map_smul, smul_eq_mul, ← add_mul, hab] using add_le_add
        (mul_le_mul_of_nonneg_left (h12 j) ha) (mul_le_mul_of_nonneg_left (h22 j) hb)⟩
  obtain ⟨⟨i₀, hi₀⟩, _⟩ := beckmann_equiv_opt hM_closed hMsub hne hH hgrad
  have hsub := beckmannMinimizers_subsingleton_of_strictConvexOn hM_conv hstrict
  refine ⟨⟨i₀, hi₀, fun j hj ↦ hsub hj hi₀⟩, fun iStar hiStar ↦ ?_⟩
  obtain ⟨u₁, u₂, hi_orth, hsub_star, heq, hcomp⟩ :=
    (beckmannMinimizers_affine_kkt_iff A₁ A₂ b₁ b₂ hH hstrict.convexOn iStar).1 hiStar
  exact ⟨u₁, u₂, hsub_star, heq, hcomp, fun hint ↦
    (constitutive_iff_eq_grad_edgeConjugate_of_mem_interior hH hstrict hint iStar).1
      ((constitutive_iff_mem_subdifferential_edgeConjugate hH hstrict.convexOn hi_orth _).2
        hsub_star)⟩

/-- Sufficiency of the discrete elliptic PDE (`eq:ellip`) whenever `gradNode u` lies in the
interior of `{ζ | edgeConjugate H ζ ≠ ⊤}`. -/
theorem elliptic_eq_implies_beckmannMinimizer {V ι₁ ι₂ : Type*} [Fintype V] [Fintype ι₁]
    [Fintype ι₂] {G : Digraph V} (A₁ : (V → ℝ) →ₗ[ℝ] (ι₁ → ℝ))
    (A₂ : (V → ℝ) →ₗ[ℝ] (ι₂ → ℝ)) (b₁ : ι₁ → ℝ) (b₂ : ι₂ → ℝ)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hstrict : StrictConvexOn ℝ (orthant (Edge G)) H) {u₁ : ι₁ → ℝ} {u₂ : ι₂ → ℝ}
    (hint : gradNode (linAdjoint A₁ u₁ - linAdjoint A₂ u₂) ∈
      interior {ζ : Edge G → ℝ | edgeConjugate H ζ ≠ ⊤}) (h1 : A₁ (divFlow (fun e : Edge G ↦
      fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal)
        (gradNode (linAdjoint A₁ u₁ - linAdjoint A₂ u₂)) (basisVec e))) = b₁)
    (h2 : ∀ j : ι₂, min (A₂ (divFlow (fun e : Edge G ↦
      fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal)
        (gradNode (linAdjoint A₁ u₁ - linAdjoint A₂ u₂)) (basisVec e))) j - b₂ j) (u₂ j) = 0) :
    (fun e : Edge G ↦ fderiv ℝ (fun ζ ↦ (edgeConjugate H ζ).toReal)
        (gradNode (linAdjoint A₁ u₁ - linAdjoint A₂ u₂)) (basisVec e)) ∈
      BeckmannMinimizers G {f : V → ℝ | A₁ f = b₁ ∧ b₂ ≤ A₂ f} H :=
  beckmann_kkt_sufficiency_of_convex A₁ A₂ b₁ b₂ hH hstrict.convexOn u₁ u₂
    ((constitutive_iff_eq_grad_edgeConjugate_of_mem_interior hH hstrict hint _).2 rfl) h2 h1

end EllipticCorollary

/-! ### 4. Concrete Elliptic Examples (Sections 3.6.1–3.6.6) -/

section ConcreteEllipticExamples

/-! #### 4.1 Local and Strictly Convex Potentials (Section 3.6.1) -/

/-- Separable local convex potential `H(i) = ∑ e, ∫ 0..(i e), g e y dy`. -/
noncomputable def localPotential {V : Type*} [Fintype V] {G : Digraph V}
    (g : Edge G → ℝ → ℝ) (i : Edge G → ℝ) : ℝ := ∑ e : Edge G, ∫ y in (0 : ℝ)..(i e), g e y
theorem localPotential_def {V : Type*} [Fintype V] {G : Digraph V} (g : Edge G → ℝ → ℝ)
    (i : Edge G → ℝ) : localPotential g i = ∑ e : Edge G, ∫ y in (0 : ℝ)..(i e), g e y := rfl

/-- Cutoff inverse `h_e^+(x)`: equals the unique `y ≥ 0` with `g_e(y) = x` when such `y`
exists, and `0` otherwise (in particular for `x < g_e(0)`). -/
noncomputable def localCutoffInverse (ge : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical exact if h : ∃ y : ℝ, 0 ≤ y ∧ ge y = x then h.choose else 0
theorem localCutoffInverse_def (ge : ℝ → ℝ) (x : ℝ) : localCutoffInverse ge x =
    (by classical exact if h : ∃ y : ℝ, 0 ≤ y ∧ ge y = x then h.choose else 0) := rfl

/-- On `(−∞, g_e(0))`, a monotone function's cutoff inverse vanishes. -/
theorem localCutoffInverse_of_lt {ge : ℝ → ℝ} (hmono : MonotoneOn ge (Set.Ici 0))
    {x : ℝ} (hx : x < ge 0) : localCutoffInverse ge x = 0 := by
  classical simp [localCutoffInverse_def, show ¬ ∃ y : ℝ, 0 ≤ y ∧ ge y = x from
    fun ⟨y, hy, hyx⟩ ↦ absurd (hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy)
      (not_le.2 (hyx ▸ hx))]

/-- The cutoff inverse is always nonnegative. -/
theorem localCutoffInverse_nonneg (ge : ℝ → ℝ) (x : ℝ) : 0 ≤ localCutoffInverse ge x := by
  classical rw [localCutoffInverse_def]; split_ifs with h <;> [exact h.choose_spec.1; exact le_rfl]

/-- Uniqueness of `localCutoffInverse` on the range of a strictly monotone function on `[0, ∞)`. -/
theorem localCutoffInverse_eq_of_eq {ge : ℝ → ℝ} (hstrict : StrictMonoOn ge (Set.Ici 0))
    {y : ℝ} (hy : 0 ≤ y) : localCutoffInverse ge (ge y) = y := by
  classical have hex : ∃ z : ℝ, 0 ≤ z ∧ ge z = ge y := ⟨y, hy, rfl⟩
  rw [localCutoffInverse_def, dite_eq_left hex]
  exact hstrict.injOn hex.choose_spec.1 hy hex.choose_spec.2

/-- Exact right-inverse property of `localCutoffInverse` on `[g_e(0), g_e(∞))`. -/
theorem apply_localCutoffInverse_eq {ge : ℝ → ℝ} (hcont : ContinuousOn ge (Set.Ici 0))
    {x y : ℝ} (hx0 : ge 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ ge y) :
    ge (localCutoffInverse ge x) = x := by
  classical
  obtain ⟨z, hz, hzx⟩ := intermediate_value_Icc hy (hcont.mono Set.Icc_subset_Ici_self) ⟨hx0, hxy⟩
  have hex : ∃ z' : ℝ, 0 ≤ z' ∧ ge z' = x := ⟨z, hz.1, hzx⟩
  rw [localCutoffInverse_def, dite_eq_left hex]; exact hex.choose_spec.2

private lemma integral_Ici_aux {ge : ℝ → ℝ} (hcont : ContinuousOn ge (Set.Ici 0)) :
    ContDiffOn ℝ 1 (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, ge y) (Set.Ici 0) ∧ ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, ge y) (ge x) (Set.Ici 0) x := by
  let gtilde : ℝ → ℝ := fun y ↦ ge (max y 0)
  have hgt : Continuous gtilde :=
    hcont.comp_continuous (continuous_id.max continuous_const) fun y ↦ le_max_right y 0
  let Ftilde : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, gtilde y
  have hFt x : HasDerivAt Ftilde (gtilde x) x := (hgt.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hcongr : EqOn Ftilde (fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, ge y) (Set.Ici 0) := fun x hx ↦
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le (Set.mem_Ici.1 hx)] at hy; simp [gtilde, max_eq_left hy.1]
  refine ⟨(contDiff_one_iff_deriv.2 ⟨fun x ↦ (hFt x).differentiableAt,
    by simpa [funext fun x ↦ (hFt x).deriv] using hgt⟩).contDiffOn.congr
      fun _ hx ↦ (hcongr hx).symm, fun x hx ↦ (show HasDerivWithinAt Ftilde (ge x) (Set.Ici 0) x by
    simpa [gtilde, max_eq_left (Set.mem_Ici.1 hx)] using (hFt x).hasDerivWithinAt).congr
    (fun _ ht ↦ (hcongr ht).symm) (hcongr hx).symm⟩

/-- `C^1` regularity of `localPotential g` on `orthant (Edge G)`. -/
theorem contDiffOn_localPotential {V : Type*} [Fintype V] {G : Digraph V} {g : Edge G → ℝ → ℝ}
    (hg : ∀ e : Edge G, ContinuousOn (g e) (Set.Ici 0)) :
    ContDiffOn ℝ 1 (localPotential g) (orthant (Edge G)) :=
  ContDiffOn.sum fun e _ ↦ (integral_Ici_aux (hg e)).1.comp
    (ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn fun _ hi ↦ hi e

/-- Fréchet derivative of `localPotential g` within `orthant (Edge G)`. -/
theorem fderivWithin_localPotential {V : Type*} [Fintype V] {G : Digraph V} {g : Edge G → ℝ → ℝ}
    (hg : ∀ e : Edge G, ContinuousOn (g e) (Set.Ici 0)) {i : Edge G → ℝ}
    (hi : i ∈ orthant (Edge G)) (v : Edge G → ℝ) :
    fderivWithin ℝ (localPotential g) (orthant (Edge G)) i v = ∑ e : Edge G, g e (i e) * v e := by
  let pe (e : Edge G) : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  have hfd_sum : HasFDerivWithinAt (localPotential g) (∑ e : Edge G, g e (i e) • pe e)
      (orthant (Edge G)) i := HasFDerivWithinAt.fun_sum fun e _ ↦
    ((integral_Ici_aux (hg e)).2 (i e) (hi e)).comp_hasFDerivWithinAt
      (h₂ := fun t : ℝ ↦ ∫ y in (0 : ℝ)..t, g e y) (f := fun j : Edge G → ℝ ↦ j e) i
      ((pe e).hasFDerivWithinAt (s := orthant (Edge G))) (fun _ hj ↦ hj e)
  rw [hfd_sum.fderivWithin (uniqueDiffOn_orthant (Edge G) i hi), FunLike.coe_sum]
  simp [pe, smul_eq_mul]

/-- Coordinate gradient `gradWithin (localPotential g) i e = g e (i e)` on the orthant. -/
theorem gradWithin_localPotential {V : Type*} [Fintype V] {G : Digraph V}
    {g : Edge G → ℝ → ℝ} (hg : ∀ e : Edge G, ContinuousOn (g e) (Set.Ici 0))
    {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) (e : Edge G) :
    gradWithin (localPotential g) i e = g e (i e) := by
  classical rw [gradWithin_apply, partialDerivWithin_def, fderivWithin_localPotential hg hi,
    Finset.sum_eq_single e (fun _ _ he ↦ by rw [basisVec_apply_of_ne he, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ e) h), basisVec_apply_self, mul_one]

/-- Strict convexity of `localPotential g` on `orthant (Edge G)` when each `g_e` is continuous
and strictly increasing on `[0, ∞)`. -/
theorem strictConvexOn_localPotential {V : Type*} [Fintype V] {G : Digraph V}
    {g : Edge G → ℝ → ℝ} (hg_cont : ∀ e : Edge G, ContinuousOn (g e) (Set.Ici 0))
    (hg_mono : ∀ e : Edge G, StrictMonoOn (g e) (Set.Ici 0)) :
    StrictConvexOn ℝ (orthant (Edge G)) (localPotential g) := by
  have h1d (e : Edge G) : StrictConvexOn ℝ (Set.Ici 0) fun x : ℝ ↦ ∫ y in (0 : ℝ)..x, g e y := by
    obtain ⟨hcd, hdw⟩ := integral_Ici_aux (hg_cont e)
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcd.continuousOn fun x hx y hy ↦ ?_
    rw [interior_Ici] at hx hy; rw [((hdw x hx.le).hasDerivAt (Ici_mem_nhds hx)).deriv,
      ((hdw y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv]; exact hg_mono e hx.le hy.le
  refine ⟨convex_orthant (Edge G), fun i hi j hj hij a b ha hb hab ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : Edge G, i e₀ ≠ j e₀ := by by_contra! hall; exact hij (funext hall)
  simp only [localPotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun e _ ↦ by
      simpa [smul_eq_mul] using (h1d e).convexOn.2 (hi e) (hj e) ha.le hb.le hab)
    ⟨e₀, Finset.mem_univ e₀, by simpa [smul_eq_mul] using (h1d e₀).2 (hi e₀) (hj e₀) he₀ ha hb hab⟩

/-- Interior domain membership for `edgeConjugate (localPotential g)` whenever `ξ < g(∞)`. -/
theorem mem_interior_dom_edgeConjugate_localPotential {V : Type*} [Fintype V] {G : Digraph V}
    {g : Edge G → ℝ → ℝ} (hg_nonneg : ∀ e : Edge G, ∀ x : ℝ, 0 ≤ x → 0 ≤ g e x)
    (hg_mono : ∀ e : Edge G, StrictMonoOn (g e) (Set.Ici 0)) {ξ : Edge G → ℝ}
    (hξ : ∀ e : Edge G, ∃ y : ℝ, 0 ≤ y ∧ ξ e < g e y) :
    ξ ∈ interior {ζ : Edge G → ℝ | edgeConjugate (localPotential g) ζ ≠ ⊤} := by
  choose y hy0 hy_lt using hξ
  refine mem_interior.2 ⟨{ζ : Edge G → ℝ | ∀ e : Edge G, ζ e < g e (y e)}, fun ζ hζ ↦
      ne_top_of_le_ne_top (EReal.coe_ne_top (∑ e : Edge G,
        max (max (ζ e) 0 * y e) (ζ e * y e - ∫ t in (0 : ℝ)..(y e), g e t)))
        (TauCeti.fenchelConjugate_le (edgeDot G) fun i ↦ ?_),
    by rw [show {ζ : Edge G → ℝ | ∀ e : Edge G, ζ e < g e (y e)} =
        ⋂ e : Edge G, {ζ : Edge G → ℝ | ζ e < g e (y e)} by ext ζ; simp]
       exact isOpen_iInter_of_finite fun e ↦ isOpen_lt (continuous_apply e) continuous_const, hy_lt⟩
  by_cases hi : i ∈ orthant (Edge G)
  · rw [orthantExt_of_mem _ hi, ← EReal.coe_sub, EReal.coe_le_coe_iff, edgeDot_apply,
      localPotential_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases hie : i e ≤ y e
    · have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..(i e), g e t :=
        intervalIntegral.integral_nonneg (hi e) fun t ht ↦ hg_nonneg e t ht.1
      have h1 : i e * ζ e ≤ max (ζ e) 0 * y e := (mul_comm (i e) (ζ e)).symm ▸
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hi e)).trans
          (mul_le_mul_of_nonneg_left hie (le_max_right _ _))
      linarith [le_max_left (max (ζ e) 0 * y e) (ζ e * y e - ∫ t in (0 : ℝ)..(y e), g e t)]
    · have hy_le : y e ≤ i e := le_of_not_ge hie
      have hI2 : IntervalIntegrable (g e) volume (y e) (i e) := ((hg_mono e).monotoneOn.mono
        (by rw [Set.uIcc_of_le hy_le]; exact fun _ ht ↦ (hy0 e).trans ht.1)).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (((hg_mono e).monotoneOn.mono
        (by rw [Set.uIcc_of_le (hy0 e)]; exact Set.Icc_subset_Ici_self)).intervalIntegrable) hI2
      have hmono_int : g e (y e) * (i e - y e) ≤ ∫ t in (y e)..(i e), g e t := by
        simpa [smul_eq_mul, mul_comm] using intervalIntegral.integral_mono_on hy_le
          intervalIntegrable_const hI2 fun _ ht ↦ (hg_mono e).monotoneOn (hy0 e)
          ((hy0 e).trans ht.1) ht.1
      have hdiff_neg : (ζ e - g e (y e)) * (i e - y e) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hζ e).le) (sub_nonneg.2 hy_le)
      exact le_trans (by rw [mul_comm (i e) (ζ e)]; linarith) (le_max_right _ _)
  · rw [orthantExt_of_notMem _ hi, EReal.sub_top]; exact bot_le

/-- Exact gradient formula for the conjugate of `localPotential g` (§3.6.1): for `ξ < g(∞)`
componentwise, `ξ ∈ interior (Dom H*)` and `∂_e H*(ξ) = h_e^+(ξ_e)`. -/
theorem grad_edgeConjugate_localPotential {V : Type*} [Fintype V] {G : Digraph V}
    {g : Edge G → ℝ → ℝ} (hg_cont : ∀ e : Edge G, ContinuousOn (g e) (Set.Ici 0))
    (hg_mono : ∀ e : Edge G, StrictMonoOn (g e) (Set.Ici 0))
    (hg_nonneg : ∀ e : Edge G, ∀ x : ℝ, 0 ≤ x → 0 ≤ g e x) {ξ : Edge G → ℝ}
    (hξ : ∀ e : Edge G, ∃ y : ℝ, 0 ≤ y ∧ ξ e < g e y) :
    ξ ∈ interior {ζ : Edge G → ℝ | edgeConjugate (localPotential g) ζ ≠ ⊤} ∧ ∀ e : Edge G,
      fderiv ℝ (fun ζ ↦ (edgeConjugate (localPotential g) ζ).toReal) ξ (basisVec e) =
        localCutoffInverse (g e) (ξ e) := by
  let i₀ : Edge G → ℝ := fun e' ↦ localCutoffInverse (g e') (ξ e')
  have hi₀_orth : i₀ ∈ orthant (Edge G) := fun e' ↦ localCutoffInverse_nonneg (g e') (ξ e')
  have hmin : ∀ e' : Edge G, min (i₀ e') (gradWithin (localPotential g) i₀ e' - ξ e') = 0 := by
    intro e'; rw [gradWithin_localPotential hg_cont hi₀_orth e']; by_cases hlt : ξ e' < g e' 0
    · rw [show i₀ e' = 0 from localCutoffInverse_of_lt (hg_mono e').monotoneOn hlt]
      exact min_eq_left (sub_nonneg.2 hlt.le)
    · obtain ⟨y, hy0, hylt⟩ := hξ e'
      rw [show g e' (i₀ e') = ξ e' from apply_localCutoffInverse_eq (hg_cont e') (not_lt.1 hlt)
        hy0 hylt.le, sub_self, min_eq_right (hi₀_orth e')]
  have hint := mem_interior_dom_edgeConjugate_localPotential hg_nonneg hg_mono hξ
  exact ⟨hint, fun e ↦ (congrFun ((constitutive_iff_eq_grad_edgeConjugate_of_mem_interior
    (contDiffOn_localPotential hg_cont) (strictConvexOn_localPotential hg_cont hg_mono)
    hint i₀).1 hmin) e).symm⟩

/-! #### 4.2 The Discrete `p`-Laplacian (Section 3.6.2) -/

/-- Discrete `p`-Laplacian `Δ_p u (x) = div (max(Du, 0)^{p-1})(x)` (`§3.6.2`). -/
noncomputable def discretePLaplacian {V : Type*} [Fintype V] (G : Digraph V) (p : ℝ)
    (u : V → ℝ) (x : V) : ℝ := divFlow (fun e : Edge G ↦ (max (gradNode u e) 0) ^ (p - 1)) x
theorem discretePLaplacian_def {V : Type*} [Fintype V] (G : Digraph V) (p : ℝ) (u : V → ℝ)
    (x : V) : discretePLaplacian G p u x =
      divFlow (fun e : Edge G ↦ (max (gradNode u e) 0) ^ (p - 1)) x := rfl

private lemma grad_edgeConjugate_shift_pPower {V : Type*} [Fintype V] {G : Digraph V}
    {ξ : Edge G → ℝ} (hξ : ∀ e : Edge G, 0 ≤ ξ e) {q : ℝ} (hq : 1 < q) :
    let p : ℝ := q / (q - 1); let g : Edge G → ℝ → ℝ := fun e x ↦ ξ e + x ^ (q - 1)
    (∀ ζ : Edge G → ℝ, ζ ∈ interior {η : Edge G → ℝ | edgeConjugate (localPotential g) η ≠ ⊤}) ∧
      ∀ (ζ : Edge G → ℝ) (e : Edge G),
        fderiv ℝ (fun η ↦ (edgeConjugate (localPotential g) η).toReal) ζ (basisVec e) =
          (max (ζ e - ξ e) 0) ^ (p - 1) := by
  intro p g; have hq1 : 0 < q - 1 := sub_pos.2 hq
  have hp1 : p - 1 = (q - 1)⁻¹ := by dsimp only [p]; field_simp; ring
  have hg_mono : ∀ e : Edge G, StrictMonoOn (g e) (Set.Ici 0) := fun _ _ hx _ _ hxy ↦ by
    dsimp only [g]; linarith [Real.rpow_lt_rpow hx hxy hq1]
  have hinv_eq (e : Edge G) (y : ℝ) : localCutoffInverse (g e) y = (max (y - ξ e) 0) ^ (p - 1) := by
    by_cases hy : ξ e ≤ y
    · have hy0 : 0 ≤ y - ξ e := sub_nonneg.2 hy
      have hminv := localCutoffInverse_eq_of_eq (hg_mono e) (Real.rpow_nonneg hy0 (p - 1))
      rw [show g e ((y - ξ e) ^ (p - 1)) = y by dsimp only [g]; rw [← Real.rpow_mul hy0, hp1,
        inv_mul_cancel₀ hq1.ne', Real.rpow_one]; ring] at hminv; rw [hminv, max_eq_left hy0]
    · have hy_lt : y < g e 0 := by
        dsimp only [g]; rw [Real.zero_rpow hq1.ne', add_zero]; exact lt_of_not_ge hy
      rw [localCutoffInverse_of_lt (hg_mono e).monotoneOn hy_lt,
        max_eq_right (sub_nonpos.2 (not_le.1 hy).le), Real.zero_rpow (by rw [hp1]; positivity)]
  have hmain (ζ : Edge G → ℝ) := grad_edgeConjugate_localPotential (g := g) (ξ := ζ)
    (fun _ ↦ ContinuousOn.fun_add continuousOn_const
      (Real.continuous_rpow_const hq1.le).continuousOn)
    hg_mono (fun e _ hx ↦ add_nonneg (hξ e) (Real.rpow_nonneg hx _)) fun e ↦
      ⟨(max (ζ e - ξ e) 0 + 1) ^ (p - 1), Real.rpow_nonneg (by positivity) _, by
        dsimp only [g]; rw [← Real.rpow_mul (by positivity), hp1, inv_mul_cancel₀ hq1.ne',
          Real.rpow_one]; linarith [le_max_left (ζ e - ξ e) 0]⟩
  exact ⟨fun ζ ↦ (hmain ζ).1, fun ζ e ↦ ((hmain ζ).2 e).trans (hinv_eq e (ζ e))⟩

/-- Gradient of the conjugate for `g_e(x) = x^{q-1}` (`1 < q`, `p = q / (q - 1)`):
`∂_e H*(ξ) = (max (ξ e) 0)^{p-1}` everywhere on `Edge G → ℝ`, yielding `discretePLaplacian G p`. -/
theorem grad_edgeConjugate_pPower {V : Type*} [Fintype V] {G : Digraph V} {q : ℝ} (hq : 1 < q) :
    let p : ℝ := q / (q - 1); let g : Edge G → ℝ → ℝ := fun _ x ↦ x ^ (q - 1)
    (∀ ξ : Edge G → ℝ, ξ ∈ interior {ζ : Edge G → ℝ | edgeConjugate (localPotential g) ζ ≠ ⊤}) ∧
      (∀ (ξ : Edge G → ℝ) (e : Edge G), fderiv ℝ (fun ζ ↦
        (edgeConjugate (localPotential g) ζ).toReal) ξ (basisVec e) = (max (ξ e) 0) ^ (p - 1)) ∧
      ∀ (u : V → ℝ) (x : V), divFlow (fun e : Edge G ↦ fderiv ℝ (fun ζ ↦
        (edgeConjugate (localPotential g) ζ).toReal) (gradNode u) (basisVec e)) x =
        discretePLaplacian G p u x := by
  intro p g
  obtain ⟨h1, h2⟩ := grad_edgeConjugate_shift_pPower (G := G) (ξ := 0) (fun _ ↦ le_rfl) hq
  simp only [Pi.zero_apply, zero_add, sub_zero] at h1 h2
  refine ⟨h1, h2, fun u x ↦ ?_⟩; dsimp only [g]; simp_rw [h2 (gradNode u)]; rfl

private lemma divFlow_eq_sum_sub_rev {V : Type*} [Fintype V] {G : Digraph V} (hG : IsUndirected G)
    (i : Edge G → ℝ) (x : V) : divFlow i x =
      (by classical exact ∑ e : Edge G, if e.src = x then i e - i (e.rev hG) else 0) := by
  classical
  rw [divFlow_def, show (∑ e : Edge G, if e.dst = x then i e else 0) =
      ∑ e : Edge G, if e.src = x then i (e.rev hG) else 0 by
    rw [← (Edge.revEquiv hG).sum_comp]; exact Finset.sum_congr rfl fun e _ ↦ by
      simp only [Edge.revEquiv_apply, Edge.dst_rev]; by_cases hs : e.src = x <;> simp [hs],
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases hs : e.src = x <;> simp [hs]

private noncomputable def outEdgeVertexEquiv {V : Type*} (G : Digraph V) (x : V) :
    {e : Edge G // e.src = x} ≃ {y : V // G.Adj x y} where
  toFun e := ⟨e.1.dst, by simpa only [e.2] using e.1.adj⟩
  invFun y := ⟨Edge.mk' y.2, rfl⟩
  left_inv e := Subtype.ext (Edge.ext e.2.symm rfl)
  right_inv _ := rfl

private lemma sum_ite_eq_sum_subtype {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) : (∑ a : α, if P a then f a else 0) = ∑ a : {a : α // P a}, f a.1 := by
  rw [← (Equiv.sumCompl P).sum_comp, Fintype.sum_sum_type]
  have h2 : (∑ a : {a : α // ¬ P a},
      if P ((Equiv.sumCompl P) (.inr a)) then f ((Equiv.sumCompl P) (.inr a)) else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp [a.2]
  rw [h2, add_zero]; exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]

private lemma sum_src_eq_sum_adj {V : Type*} [Fintype V] {G : Digraph V} (x : V) (f : V → ℝ) :
    (by classical exact ∑ e : Edge G, if e.src = x then f e.dst else 0) =
      (by classical exact ∑ y : V, if G.Adj x y then f y else 0) := by
  classical
  exact (sum_ite_eq_sum_subtype (fun e : Edge G ↦ e.src = x) (fun e ↦ f e.dst)).trans
    (((outEdgeVertexEquiv G x).sum_comp fun y ↦ f y.1).trans
      (sum_ite_eq_sum_subtype (fun y : V ↦ G.Adj x y) f).symm)

/-- Undirected simplification of the discrete `p`-Laplacian (`§3.6.2`, line 1374):
`Δ_p u (x) = ∑_{y ∼ x} |u y - u x|^{p-2} (u y - u x)` for `1 < p`. -/
theorem discretePLaplacian_eq_sum_of_isUndirected {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) {p : ℝ} (hp : 1 < p) (u : V → ℝ) (x : V) :
    discretePLaplacian G p u x = (by
      classical
      exact ∑ y : V, if G.Adj x y then |u y - u x| ^ (p - 2) * (u y - u x) else 0) := by
  classical
  rw [discretePLaplacian_def, divFlow_eq_sum_sub_rev hG]
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
  have hterm (e : Edge G) :
      (max (gradNode u e) 0) ^ (p - 1) - (max (gradNode u (e.rev hG)) 0) ^ (p - 1) =
        |u e.dst - u e.src| ^ (p - 2) * (u e.dst - u e.src) := by
    rw [gradNode_def, show gradNode u (e.rev hG) = -(u e.dst - u e.src) by simp [gradNode_def]]
    rcases lt_trichotomy (u e.dst) (u e.src) with hlt | heq | hgt
    · have hd : u e.dst - u e.src < 0 := sub_neg.2 hlt
      rw [max_eq_right hd.le, max_eq_left (neg_nonneg.2 hd.le), Real.zero_rpow hp1, zero_sub,
        abs_of_neg hd, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (neg_pos.2 hd).ne']; ring
    · rw [heq, sub_self, neg_zero, max_self, Real.zero_rpow hp1, sub_self, mul_zero]
    · have hd : 0 < u e.dst - u e.src := sub_pos.2 hgt
      rw [max_eq_left hd.le, max_eq_right (neg_nonpos.2 hd.le), Real.zero_rpow hp1, sub_zero,
        abs_of_pos hd, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hd.ne']
  exact (Finset.sum_congr rfl (fun e _ ↦ by by_cases hs : e.src = x <;> simp [hs, hterm e] :
    ∀ e ∈ Finset.univ, _ = if e.src = x then
      |u e.dst - u x| ^ (p - 2) * (u e.dst - u x) else 0)).trans
    (sum_src_eq_sum_adj x fun y ↦ |u y - u x| ^ (p - 2) * (u y - u x))

/-- Classical discrete Laplacian `Δ_2 u (x) = ∑_{y ∼ x} (u y - u x)` on an undirected
digraph (`§3.6.2`, line 1378). -/
theorem discreteLaplacian_eq_sum {V : Type*} [Fintype V] {G : Digraph V} (hG : IsUndirected G)
    (u : V → ℝ) (x : V) :
    discretePLaplacian G 2 u x =
      (by classical exact ∑ y : V, if G.Adj x y then u y - u x else 0) := by
  classical rw [discretePLaplacian_eq_sum_of_isUndirected hG (by norm_num)]
  exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : G.Adj x y <;> simp [h]

/-! #### 4.3 The `∞`-Laplacian and `1`-Laplacian (Section 3.6.3) -/

/-- Set-valued discrete `∞`-Laplacian `{div i | ∀ e, min (i e) (1 - gradNode u e) = 0}`
(`§3.6.3`, line 1387). -/
noncomputable def discreteInfLaplacian {V : Type*} [Fintype V] (G : Digraph V) (u : V → ℝ) :
    Set (V → ℝ) :=
  {f : V → ℝ | ∃ i : Edge G → ℝ, (∀ e : Edge G, min (i e) (1 - gradNode u e) = 0) ∧ divFlow i = f}
theorem discreteInfLaplacian_def {V : Type*} [Fintype V] (G : Digraph V) (u : V → ℝ) :
    discreteInfLaplacian G u =
      {f : V → ℝ | ∃ i : Edge G → ℝ,
        (∀ e : Edge G, min (i e) (1 - gradNode u e) = 0) ∧ divFlow i = f} := rfl
@[simp, grind =] theorem mem_discreteInfLaplacian_iff {V : Type*} [Fintype V] {G : Digraph V}
    {u f : V → ℝ} :
    f ∈ discreteInfLaplacian G u ↔
      ∃ i : Edge G → ℝ, (∀ e : Edge G, min (i e) (1 - gradNode u e) = 0) ∧ divFlow i = f :=
  Iff.rfl

/-- Conjugate of the linear unit-cost potential `H₁(i) = ∑ e, i e`: `0` when `ξ ≤ 1`
componentwise and `⊤` otherwise. -/
theorem edgeConjugate_sum_eq {V : Type*} [Fintype V] {G : Digraph V} (ξ : Edge G → ℝ) :
    edgeConjugate (fun i : Edge G → ℝ ↦ ∑ e : Edge G, i e) ξ =
      (by classical exact if ∀ e : Edge G, ξ e ≤ 1 then (0 : EReal) else ⊤) := by
  classical
  let H₁ : (Edge G → ℝ) → ℝ := fun i ↦ ∑ e : Edge G, i e
  split_ifs with hle
  · refine le_antisymm (TauCeti.fenchelConjugate_le (edgeDot G) fun i ↦ ?_)
      (by simpa [H₁, show (0 : Edge G → ℝ) ∈ orthant (Edge G) from fun _ ↦ le_rfl] using
        TauCeti.sub_le_fenchelConjugate (edgeDot G) (orthantExt H₁) 0 ξ)
    by_cases hi : i ∈ orthant (Edge G)
    · rw [orthantExt_of_mem H₁ hi, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff,
        edgeDot_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonpos fun e _ ↦ by nlinarith [hi e, hle e]
    · rw [orthantExt_of_notMem H₁ hi, EReal.sub_top]; exact bot_le
  · push Not at hle; obtain ⟨e₀, he₀⟩ := hle
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
    let t : ℝ := max (r / (ξ e₀ - 1)) 0; let j : Edge G → ℝ := t • basisVec e₀
    have hsub := TauCeti.sub_le_fenchelConjugate (edgeDot G) (orthantExt H₁) j ξ
    rw [orthantExt_of_mem H₁ (i := j) fun e ↦ mul_nonneg (le_max_right _ _) (basisVec_nonneg e₀ e),
      ← EReal.coe_sub, edgeDot_apply] at hsub
    have hsum_j (w : Edge G → ℝ) : (∑ e : Edge G, j e * w e) = t * w e₀ := by
      rw [← edgeDot_apply, show j = t • basisVec e₀ from rfl, map_smul, LinearMap.smul_apply,
        smul_eq_mul, edgeDot_basisVec_left]
    have hpos : 0 < ξ e₀ - 1 := sub_pos.2 he₀
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    rw [show (∑ e : Edge G, j e * ξ e) - H₁ j = t * (ξ e₀ - 1) by
      rw [hsum_j ξ, show H₁ j = t by simpa [H₁] using hsum_j 1]; ring]
    exact (div_mul_cancel₀ _ hpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)

/-- Subdifferential characterization of `discreteInfLaplacian` via `H₁(i) = ∑ e, i e`. -/
theorem mem_discreteInfLaplacian_iff_subdifferential {V : Type*} [Fintype V] {G : Digraph V}
    {u f : V → ℝ} :
    f ∈ discreteInfLaplacian G u ↔
      ∃ i : Edge G → ℝ,
        i ∈ TauCeti.subdifferential (edgeDot G).flip
          (edgeConjugate (fun j : Edge G → ℝ ↦ ∑ e : Edge G, j e)) (gradNode u) ∧
        divFlow i = f := by
  let H₁ : (Edge G → ℝ) → ℝ := fun j ↦ ∑ e : Edge G, j e
  have hH₁_cd : ContDiffOn ℝ 1 H₁ (orthant (Edge G)) := (ContDiff.sum fun e _ ↦
    (ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).contDiff).contDiffOn
  have hH₁_conv : ConvexOn ℝ (orthant (Edge G)) H₁ := ⟨convex_orthant (Edge G),
    fun _ _ _ _ _ _ _ _ _ ↦ by simp [H₁, Finset.mul_sum, ← Finset.sum_add_distrib]⟩
  have hgrad_H₁ (i : Edge G → ℝ) (hi : i ∈ orthant (Edge G)) (e : Edge G) :
      gradWithin H₁ i e = 1 := by
    classical
    let L : (Edge G → ℝ) →L[ℝ] ℝ := ∑ e' : Edge G, ContinuousLinearMap.proj e'
    have hfd : HasFDerivAt H₁ L i := (show (L : (Edge G → ℝ) → ℝ) = H₁ by ext; simp [L, H₁]) ▸
      L.hasFDerivAt
    rw [gradWithin_apply, partialDerivWithin_def, hfd.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_orthant (Edge G) i hi), FunLike.coe_sum, Finset.sum_apply]
    simp only [ContinuousLinearMap.proj_apply]
    rw [Finset.sum_eq_single e (fun _ _ he ↦ basisVec_apply_of_ne he)
      (fun h ↦ absurd (Finset.mem_univ e) h), basisVec_apply_self]
  rw [mem_discreteInfLaplacian_iff]; refine ⟨fun ⟨i, hmin, hf⟩ ↦ ?_, fun ⟨i, hsub, hf⟩ ↦ ?_⟩
  · have hi_orth : i ∈ orthant (Edge G) := fun e ↦ (hmin e) ▸ min_le_left _ _
    exact ⟨i, (constitutive_iff_mem_subdifferential_edgeConjugate hH₁_cd hH₁_conv hi_orth
      (gradNode u)).1 fun e ↦ by rw [hgrad_H₁ i hi_orth e]; exact hmin e, hf⟩
  · have hi_orth := (mem_orthant_and_subdifferential_of_conjugate hH₁_cd hH₁_conv hsub).1
    refine ⟨i, fun e ↦ ?_, hf⟩; rw [← hgrad_H₁ i hi_orth e]
    exact (constitutive_iff_mem_subdifferential_edgeConjugate hH₁_cd hH₁_conv hi_orth
      (gradNode u)).2 hsub e

/-- Discrete `1`-Laplacian `Δ_1 u (x) = div (1_{Du > 0})(x)` (`§3.6.3`, line 1393). -/
noncomputable def discreteOneLaplacian {V : Type*} [Fintype V] (G : Digraph V)
    (u : V → ℝ) (x : V) : ℝ := by
  classical exact divFlow (fun e : Edge G ↦ if 0 < gradNode u e then 1 else 0) x
theorem discreteOneLaplacian_def {V : Type*} [Fintype V] (G : Digraph V) (u : V → ℝ) (x : V) :
    discreteOneLaplacian G u x =
      (by classical exact divFlow (fun e : Edge G ↦ if 0 < gradNode u e then 1 else 0) x) := rfl

/-- Limit of the discrete `p`-Laplacian as `p → 1⁺` (`§3.6.3`, line 1391):
`Δ_p u (x) → Δ_1 u (x)`. -/
theorem tendsto_discretePLaplacian_one {V : Type*} [Fintype V] {G : Digraph V}
    (u : V → ℝ) (x : V) :
    Tendsto (fun p : ℝ ↦ discretePLaplacian G p u x) (𝓝[>] (1 : ℝ))
      (𝓝 (discreteOneLaplacian G u x)) := by
  classical
  have hedge (e : Edge G) : Tendsto (fun p : ℝ ↦ (max (gradNode u e) 0) ^ (p - 1)) (𝓝[>] (1 : ℝ))
      (𝓝 (if 0 < gradNode u e then 1 else 0)) := by
    by_cases he : 0 < gradNode u e
    · simp only [he, ↓reduceIte, max_eq_left he.le]
      have ht : Tendsto (fun p : ℝ ↦ (gradNode u e) ^ (p - 1)) (𝓝 (1 : ℝ)) (𝓝 1) := by
        simpa using ((continuousAt_const (y := gradNode u e)).rpow
          ((continuousAt_id (x := (1 : ℝ))).sub (continuousAt_const (y := (1 : ℝ))))
          (Or.inl he.ne')).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · simp only [he, ↓reduceIte, max_eq_right (not_lt.1 he)]
      exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun p hp ↦
        (Real.zero_rpow (sub_ne_zero.2 (Set.mem_Ioi.1 hp).ne')).symm)
  simp only [discretePLaplacian_def, discreteOneLaplacian_def, divFlow_def]
  exact (tendsto_finsetSum Finset.univ fun e _ ↦ if hs : e.src = x then by
      simpa [hs] using hedge e else by simp [hs]).sub
    (tendsto_finsetSum Finset.univ fun e _ ↦ if hd : e.dst = x then by
      simpa [hd] using hedge e else by simp [hd])

/-- Conjugate-exponent form of the `1`-Laplacian limit: as `q → ∞`, `p = q / (q - 1) → 1⁺`, so
`Δ_{q/(q-1)} u (x) → Δ_1 u (x)`. -/
theorem tendsto_discretePLaplacian_conj_atTop {V : Type*} [Fintype V] {G : Digraph V}
    (u : V → ℝ) (x : V) :
    Tendsto (fun q : ℝ ↦ discretePLaplacian G (q / (q - 1)) u x) atTop
      (𝓝 (discreteOneLaplacian G u x)) := by
  refine (tendsto_discretePLaplacian_one u x).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have hinv : Tendsto (fun q : ℝ ↦ 1 + (q - 1)⁻¹) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id))
    rw [add_zero] at hinv; refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq1
    have hne : q - 1 ≠ 0 := sub_ne_zero.2 hq1.ne'; field_simp; ring
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq1
    rw [Set.mem_Ioi, lt_div_iff₀ (sub_pos.2 hq1)]; linarith

/-! #### 4.4 Very Degenerate Operators (Section 3.6.4) -/

/-- Very degenerate threshold `p`-Laplacian `div (max(Du - ξ, 0)^{p-1})` (`§3.6.4`, line 1400). -/
noncomputable def veryDegenerateOperator {V : Type*} [Fintype V] {G : Digraph V} (p : ℝ)
    (ξ : Edge G → ℝ) (u : V → ℝ) (x : V) : ℝ :=
  divFlow (fun e : Edge G ↦ (max (gradNode u e - ξ e) 0) ^ (p - 1)) x
theorem veryDegenerateOperator_def {V : Type*} [Fintype V] {G : Digraph V} (p : ℝ)
    (ξ : Edge G → ℝ) (u : V → ℝ) (x : V) :
    veryDegenerateOperator p ξ u x =
      divFlow (fun e : Edge G ↦ (max (gradNode u e - ξ e) 0) ^ (p - 1)) x := rfl

/-- Gradient of the conjugate for `g_e(x) = ξ_e + x^{q-1}` (`0 ≤ ξ_e`, `1 < q`,
`p = q / (q - 1)`): `∂_e H*(ζ) = (max (ζ_e - ξ_e) 0)^{p-1}`, yielding
`veryDegenerateOperator p ξ`. -/
theorem grad_edgeConjugate_veryDegenerate {V : Type*} [Fintype V] {G : Digraph V}
    {ξ : Edge G → ℝ} (hξ : ∀ e : Edge G, 0 ≤ ξ e) {q : ℝ} (hq : 1 < q) :
    let p : ℝ := q / (q - 1)
    let g : Edge G → ℝ → ℝ := fun e x ↦ ξ e + x ^ (q - 1)
    (∀ ζ : Edge G → ℝ, ζ ∈ interior {η : Edge G → ℝ | edgeConjugate (localPotential g) η ≠ ⊤}) ∧
      (∀ (ζ : Edge G → ℝ) (e : Edge G),
        fderiv ℝ (fun η ↦ (edgeConjugate (localPotential g) η).toReal) ζ (basisVec e) =
          (max (ζ e - ξ e) 0) ^ (p - 1)) ∧
      ∀ (u : V → ℝ) (x : V),
        divFlow (fun e : Edge G ↦ fderiv ℝ (fun η ↦ (edgeConjugate (localPotential g) η).toReal)
          (gradNode u) (basisVec e)) x = veryDegenerateOperator p ξ u x := by
  intro p g; obtain ⟨h1, h2⟩ := grad_edgeConjugate_shift_pPower hξ hq
  refine ⟨h1, h2, fun u x ↦ ?_⟩; dsimp only [g]; simp_rw [h2 (gradNode u)]; rfl

private noncomputable def oddThresholdFlow {V : Type*} {G : Digraph V} (p : ℝ)
    (ξ : Edge G → ℝ) (u : V → ℝ) (e : Edge G) : ℝ := by
  classical exact if ξ e < |gradNode u e| then
    (|gradNode u e| - ξ e) ^ (p - 2) * (gradNode u e - if 0 ≤ gradNode u e then ξ e else -ξ e)
  else 0

private lemma oddThresholdFlow_rev {V : Type*} {G : Digraph V} (hG : IsUndirected G)
    {p : ℝ} (hp : 1 < p) {ξ : Edge G → ℝ} (hξ_nn : ∀ e : Edge G, 0 ≤ ξ e)
    (hξ_even : ∀ e : Edge G, ξ (e.rev hG) = ξ e) (u : V → ℝ) (e : Edge G) :
    oddThresholdFlow p ξ u (e.rev hG) = -oddThresholdFlow p ξ u e ∧
      (max (gradNode u e - ξ e) 0) ^ (p - 1) -
        (max (gradNode u (e.rev hG) - ξ (e.rev hG)) 0) ^ (p - 1) =
        oddThresholdFlow p ξ u e := by
  classical have hp1 : p - 1 ≠ 0 := sub_ne_zero.2 hp.ne'
  have hgrad_rev : gradNode u (e.rev hG) = -gradNode u e := by simp [gradNode_def]
  have hodd : oddThresholdFlow p ξ u (e.rev hG) = -oddThresholdFlow p ξ u e := by
    dsimp only [oddThresholdFlow]; rw [hgrad_rev, hξ_even e, abs_neg]
    by_cases hlt : ξ e < |gradNode u e|
    · rcases lt_trichotomy (gradNode u e) 0 with hneg | hz | hpos
      · simp only [hlt, neg_nonneg.2 hneg.le, hneg.not_ge, ↓reduceIte]; ring
      · rw [hz, abs_zero] at hlt; exact absurd hlt (not_lt.2 (hξ_nn e))
      · simp only [hlt, (neg_lt_zero.2 hpos).not_ge, hpos.le, ↓reduceIte]; ring
    · simp only [hlt, ↓reduceIte, neg_zero]
  refine ⟨hodd, ?_⟩; rw [hgrad_rev, hξ_even e]; dsimp only [oddThresholdFlow]
  by_cases hgt : ξ e < gradNode u e
  · have hpos : 0 < gradNode u e := (hξ_nn e).trans_lt hgt
    rw [max_eq_left (sub_nonneg.2 hgt.le), max_eq_right (by linarith [hξ_nn e]), Real.zero_rpow hp1,
      sub_zero, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (sub_pos.2 hgt).ne',
      abs_of_pos hpos]; simp only [hgt, hpos.le, ↓reduceIte]
  · by_cases hlt : gradNode u e < -ξ e
    · have hneg : gradNode u e < 0 := lt_of_lt_of_le hlt (neg_nonpos.2 (hξ_nn e))
      have hpos_opp : 0 < -gradNode u e - ξ e := by linarith
      rw [max_eq_right (by linarith [hξ_nn e]), max_eq_left hpos_opp.le, Real.zero_rpow hp1,
        zero_sub, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hpos_opp.ne', abs_of_neg hneg]
      simp only [show ξ e < -gradNode u e by linarith, hneg.not_ge, ↓reduceIte]; ring
    · have hle_abs : |gradNode u e| ≤ ξ e := abs_le.2 ⟨not_lt.1 hlt, not_lt.1 hgt⟩
      rw [max_eq_right (sub_nonpos.2 (not_lt.1 hgt)), max_eq_right (by linarith),
        Real.zero_rpow hp1, sub_self]; simp only [not_lt.2 hle_abs, ↓reduceIte]

/-- Repaired symmetric `divFlow` form of `veryDegenerateOperator` on an undirected graph with
even threshold `ξ`: half the divergence of the odd thresholded vector field. -/
theorem veryDegenerateOperator_eq_half_divFlow_of_isUndirected {V : Type*} [Fintype V]
    {G : Digraph V} (hG : IsUndirected G) {ξ : Edge G → ℝ} (hξ_nn : ∀ e : Edge G, 0 ≤ ξ e)
    (hξ_even : ∀ e : Edge G, ξ (e.rev hG) = ξ e) {p : ℝ} (hp : 1 < p)
    (u : V → ℝ) (x : V) :
    veryDegenerateOperator p ξ u x = (1 / 2 : ℝ) * (by
      classical
      exact divFlow (fun e : Edge G ↦ if ξ e < |gradNode u e| then
        (|gradNode u e| - ξ e) ^ (p - 2) * (gradNode u e - if 0 ≤ gradNode u e then ξ e else -ξ e)
        else 0) x) := by
  classical change _ = (1 / 2 : ℝ) * divFlow (oddThresholdFlow p ξ u) x
  rw [veryDegenerateOperator_def, divFlow_eq_sum_sub_rev hG, divFlow_eq_sum_sub_rev hG,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hs : e.src = x
  · obtain ⟨hodd, hdiff⟩ := oddThresholdFlow_rev hG hp hξ_nn hξ_even u e
    simp only [hs, ↓reduceIte]; rw [hdiff, hodd]; ring
  · simp [hs]

/-- Vertex-sum representation of `veryDegenerateOperator` on an undirected graph with even
`ξ`. -/
theorem veryDegenerateOperator_eq_sum_of_isUndirected {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) {ξ : Edge G → ℝ} (hξ_nn : ∀ e : Edge G, 0 ≤ ξ e)
    (hξ_even : ∀ e : Edge G, ξ (e.rev hG) = ξ e) {p : ℝ} (hp : 1 < p)
    (u : V → ℝ) (x : V) :
    veryDegenerateOperator p ξ u x = (by
      classical
      exact ∑ e : Edge G, if e.src = x then
        if ξ e < |u e.dst - u x| then (|u e.dst - u x| - ξ e) ^ (p - 2) *
          (u e.dst - u x - if 0 ≤ u e.dst - u x then ξ e else -ξ e) else 0 else 0) := by
  classical rw [veryDegenerateOperator_def, divFlow_eq_sum_sub_rev hG]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hs : e.src = x
  · simp only [hs, ↓reduceIte]
    simpa only [oddThresholdFlow, gradNode_def, hs] using
      (oddThresholdFlow_rev hG hp hξ_nn hξ_even u e).2
  · simp [hs]

/-- Counterexample to the literal undirected formula in §3.6.4 (`main.tex` line 1405):
on a 2-vertex undirected graph with `p = 2`, `ξ ≡ 1`, and `u = (3, 0)`,
`veryDegenerateOperator 2 ξ u 0 = -2` whereas the literal expression
`div(1_{|Du| > ξ} |Du - ξ|^{p-2} (Du - ξ))` evaluates to `-6` at `0`. -/
theorem veryDegenerate_literal_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (ξ : Edge G → ℝ) (u : V → ℝ) (x : V),
      IsUndirected G ∧ (∀ e : Edge G, 0 < ξ e) ∧
        (∀ hG : IsUndirected G, ∀ e : Edge G, ξ (e.rev hG) = ξ e) ∧
        veryDegenerateOperator 2 ξ u x ≠ (by
          classical
          exact divFlow (fun e : Edge G ↦ if ξ e < |gradNode u e| then
            |gradNode u e - ξ e| ^ ((2 : ℝ) - 2) * (gradNode u e - ξ e) else 0) x) := by
  classical
  let G : Digraph (Fin 2) := ⟨fun x y ↦ x ≠ y⟩; let ξ : Edge G → ℝ := fun _ ↦ (1 : ℝ)
  let u : Fin 2 → ℝ := fun x ↦ if x = 0 then 3 else 0
  let e₀₁ : Edge G := Edge.mk' (by decide : (0 : Fin 2) ≠ 1)
  let e₁₀ : Edge G := Edge.mk' (by decide : (1 : Fin 2) ≠ 0)
  have hne : e₀₁ ≠ e₁₀ := fun h ↦ by simpa [e₀₁, e₁₀] using congrArg Edge.src h
  have hcases (e : Edge G) : e = e₀₁ ∨ e = e₁₀ := by
    rcases Fin.exists_fin_two.1 ⟨e.src, rfl⟩ with h | h <;>
      rcases Fin.exists_fin_two.1 ⟨e.dst, rfl⟩ with d | d <;> first
      | exact absurd (h.trans d.symm) e.adj | exact .inl (Edge.ext h d) | exact .inr (Edge.ext h d)
  have hsum (f : Edge G → ℝ) : (∑ e : Edge G, f e) = f e₀₁ + f e₁₀ := by
    rw [show (Finset.univ : Finset (Edge G)) = {e₀₁, e₁₀} by ext e; simp [hcases e],
      Finset.sum_pair hne]
  refine ⟨Fin 2, inferInstance, G, ξ, u, 0, fun _ _ h ↦ h.symm, fun _ ↦ zero_lt_one,
    fun _ _ ↦ rfl, fun heq ↦ ?_⟩
  rw [veryDegenerateOperator_def, divFlow_def, divFlow_def, hsum, hsum, hsum, hsum] at heq
  simp [e₀₁, e₁₀, gradNode_def, u, ξ] at heq; norm_num at heq

/-- Every `u` satisfying `|gradNode u e| ≤ ξ e` solves the homogeneous very degenerate equation. -/
theorem veryDegenerateOperator_eq_zero_of_abs_le {V : Type*} [Fintype V] {G : Digraph V} {p : ℝ}
    (hp : 1 < p) {ξ : Edge G → ℝ} {u : V → ℝ} (hbd : ∀ e : Edge G, |gradNode u e| ≤ ξ e) :
    veryDegenerateOperator p ξ u = 0 := by
  have hflow : (fun e : Edge G ↦ (max (gradNode u e - ξ e) 0) ^ (p - 1)) = 0 := by
    ext e; rw [max_eq_right (sub_nonpos.2 ((le_abs_self _).trans (hbd e))),
      Real.zero_rpow (sub_ne_zero.2 hp.ne')]; rfl
  ext x; rw [veryDegenerateOperator_def, hflow, divFlow_zero]

/-- Non-uniqueness modulo constants for the homogeneous very degenerate equation (`§3.6.4`, line
1407): when `1 < Fintype.card V` and `0 < ξ`, a nonconstant `u` satisfies `Δ_p^ξ u = 0`. -/
theorem veryDegenerateOperator_nonunique {V : Type*} [Fintype V] {G : Digraph V} {p : ℝ}
    (hp : 1 < p) {ξ : Edge G → ℝ} (hξ : ∀ e : Edge G, 0 < ξ e) (hV : 1 < Fintype.card V) :
    ∃ u : V → ℝ, (∃ x y : V, u x ≠ u y) ∧
      veryDegenerateOperator p ξ u = veryDegenerateOperator p ξ 0 := by
  classical
  obtain ⟨x₀, y₀, hxy⟩ := Fintype.one_lt_card_iff.1 hV
  by_cases hE : (Finset.univ : Finset (Edge G)).Nonempty
  · have hc_inf : 0 < Finset.univ.inf' hE ξ := (Finset.lt_inf'_iff hE).2 fun e _ ↦ hξ e
    let c := Finset.univ.inf' hE ξ / 2; have hc_pos : 0 < c := half_pos hc_inf
    let u : V → ℝ := fun x ↦ if x = x₀ then c else 0
    have hbd (e : Edge G) : |gradNode u e| ≤ c := by
      dsimp only [gradNode_def, u]; rw [abs_le]; split_ifs <;> constructor <;> linarith
    refine ⟨u, ⟨x₀, y₀, by simp [u, hxy.symm, hc_pos.ne']⟩, ?_⟩
    rw [veryDegenerateOperator_eq_zero_of_abs_le hp fun e ↦ (hbd e).trans (by
        dsimp only [c]; linarith [Finset.inf'_le ξ (Finset.mem_univ e)]),
      veryDegenerateOperator_eq_zero_of_abs_le hp fun e ↦ by simp [gradNode_def, (hξ e).le]]
  · refine ⟨fun x ↦ if x = x₀ then 1 else 0, ⟨x₀, y₀, by simp [hxy.symm]⟩, ?_⟩
    rw [veryDegenerateOperator_eq_zero_of_abs_le hp fun e ↦ absurd ⟨e, Finset.mem_univ e⟩ hE,
      veryDegenerateOperator_eq_zero_of_abs_le hp fun e ↦ absurd ⟨e, Finset.mem_univ e⟩ hE]

/-! #### 4.5 Non-local Operators and Opposite-Flow Exclusion (Section 3.6.5) -/

private lemma nonlocal_eq_of_pos {V : Type*} {G : Digraph V} (hG : IsUndirected G)
    {g : Edge G → ℝ → ℝ → ℝ} {i : Edge G → ℝ} {u : V → ℝ}
    (hconst : ∀ e : Edge G, min (i e) (g e (i e) (i (e.rev hG)) - gradNode u e) = 0)
    {e : Edge G} (he : 0 < i e) : g e (i e) (i (e.rev hG)) = gradNode u e := by
  rcases min_cases (i e) (g e (i e) (i (e.rev hG)) - gradNode u e) with ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd (h ▸ hconst e) he.ne'
  · linarith [h ▸ hconst e]

/-- Non-local opposite-flow exclusion (`§3.6.5`, lines 1417–1426): on an undirected digraph `G`,
if `0 < g e a b` whenever `0 < a` and `0 < b`, then `0 ≤ i e` and `i e * i (e.rev hG) = 0`. -/
theorem nonlocal_opposite_flow_exclusion {V : Type*} {G : Digraph V} (hG : IsUndirected G)
    {g : Edge G → ℝ → ℝ → ℝ} (hg : ∀ e : Edge G, ∀ a b : ℝ, 0 < a → 0 < b → 0 < g e a b)
    {i : Edge G → ℝ} {u : V → ℝ}
    (hconst : ∀ e : Edge G, min (i e) (g e (i e) (i (e.rev hG)) - gradNode u e) = 0) :
    (∀ e : Edge G, 0 ≤ i e) ∧ ∀ e : Edge G, i e * i (e.rev hG) = 0 := by
  have hi_nn (e : Edge G) : 0 ≤ i e := (hconst e) ▸ min_le_left _ _
  refine ⟨hi_nn, fun e ↦ ?_⟩; by_cases he : 0 < i e
  · by_cases hrev : 0 < i (e.rev hG)
    · have h1 := nonlocal_eq_of_pos hG hconst he; have h2 := nonlocal_eq_of_pos hG hconst hrev
      rw [e.rev_rev hG, show gradNode u (e.rev hG) = -gradNode u e by simp [gradNode_def]] at h2
      linarith [hg e (i e) (i (e.rev hG)) he hrev, hg (e.rev hG) (i (e.rev hG)) (i e) hrev he]
    · rw [le_antisymm (not_lt.1 hrev) (hi_nn _), mul_zero]
  · rw [le_antisymm (not_lt.1 he) (hi_nn e), zero_mul]

/-- The three constitutive regimes on an undirected edge pair `(e, e.rev hG)` (`§3.6.5`, line
1427): active on `e`, active on `e.rev hG`, or simultaneously inactive. -/
theorem nonlocal_three_regimes {V : Type*} {G : Digraph V} (hG : IsUndirected G)
    {g : Edge G → ℝ → ℝ → ℝ} (hg : ∀ e : Edge G, ∀ a b : ℝ, 0 < a → 0 < b → 0 < g e a b)
    {i : Edge G → ℝ} {u : V → ℝ}
    (hconst : ∀ e : Edge G, min (i e) (g e (i e) (i (e.rev hG)) - gradNode u e) = 0)
    (e : Edge G) :
    (0 < i e → i (e.rev hG) = 0 ∧ g e (i e) 0 = gradNode u e) ∧
      (0 < i (e.rev hG) → i e = 0 ∧ gradNode u e = -g (e.rev hG) (i (e.rev hG)) 0) ∧
      (i e = 0 → i (e.rev hG) = 0 →
        -g (e.rev hG) 0 0 ≤ gradNode u e ∧ gradNode u e ≤ g e 0 0) := by
  obtain ⟨_, hexcl⟩ := nonlocal_opposite_flow_exclusion hG hg hconst
  refine ⟨fun he ↦ ?_, fun hrev ↦ ?_, fun he0 hrev0 ↦ ?_⟩
  · have hrev0 := (mul_eq_zero.1 (hexcl e)).resolve_left he.ne'
    exact ⟨hrev0, hrev0 ▸ nonlocal_eq_of_pos hG hconst he⟩
  · have he0 := (mul_eq_zero.1 (hexcl e)).resolve_right hrev.ne'
    have h2 := nonlocal_eq_of_pos hG hconst hrev
    rw [e.rev_rev hG, he0, show gradNode u (e.rev hG) = -gradNode u e by simp [gradNode_def]] at h2
    exact ⟨he0, by linarith⟩
  · have h1 := (hconst e) ▸ min_le_right (i e) (g e (i e) (i (e.rev hG)) - gradNode u e)
    have h2 := (hconst (e.rev hG)) ▸ min_le_right (i (e.rev hG))
      (g (e.rev hG) (i (e.rev hG)) (i ((e.rev hG).rev hG)) - gradNode u (e.rev hG))
    rw [he0, hrev0] at h1; rw [e.rev_rev hG, he0, hrev0, show gradNode u (e.rev hG) = -gradNode u e
      by simp [gradNode_def]] at h2
    exact ⟨by linarith, by linarith⟩

/-! #### 4.6 Quadratic Non-local Potential (Section 3.6.6) -/

/-- Quadratic non-local potential `H(i) = ∑ e, (α_e / 2 * i_e^2 + γ_e / 2 * i_e * i_{-e} +
ξ_e * i_e)` on an undirected graph (`§3.6.6`, line 1437). -/
noncomputable def quadNonlocalPotential {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) (α γ ξ : Edge G → ℝ) (i : Edge G → ℝ) : ℝ :=
  ∑ e : Edge G, ((α e / 2) * (i e) ^ 2 + (γ e / 2) * (i e * i (e.rev hG)) + ξ e * i e)
theorem quadNonlocalPotential_def {V : Type*} [Fintype V] {G : Digraph V} (hG : IsUndirected G)
    (α γ ξ : Edge G → ℝ) (i : Edge G → ℝ) :
    quadNonlocalPotential hG α γ ξ i =
      ∑ e : Edge G, ((α e / 2) * (i e) ^ 2 + (γ e / 2) * (i e * i (e.rev hG)) + ξ e * i e) := rfl

/-- Smoothness of `quadNonlocalPotential`. -/
theorem contDiffOn_quadNonlocalPotential {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) (α γ ξ : Edge G → ℝ) :
    ContDiffOn ℝ 1 (quadNonlocalPotential hG α γ ξ) (orthant (Edge G)) :=
  ContDiffOn.sum fun e _ ↦ (((contDiff_const.mul ((ContinuousLinearMap.proj e :
    (Edge G → ℝ) →L[ℝ] ℝ).contDiff.pow 2)).add (contDiff_const.mul
      ((ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).contDiff.mul
        (ContinuousLinearMap.proj (e.rev hG) : (Edge G → ℝ) →L[ℝ] ℝ).contDiff))).add
    (contDiff_const.mul (ContinuousLinearMap.proj e : (Edge G → ℝ) →L[ℝ] ℝ).contDiff)).contDiffOn

/-- Gradient of `quadNonlocalPotential` within the orthant when `γ` is even:
`∇H(i)_e = α_e i_e + γ_e i_{-e} + ξ_e` (`§3.6.6`, line 1433). -/
theorem gradWithin_quadNonlocalPotential {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) {α γ ξ : Edge G → ℝ} (heven : ∀ e : Edge G, γ (e.rev hG) = γ e)
    {i : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) (e : Edge G) :
    gradWithin (quadNonlocalPotential hG α γ ξ) i e =
      α e * i e + γ e * i (e.rev hG) + ξ e := by
  classical
  let pe (e' : Edge G) : (Edge G → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e'
  have hfd : HasFDerivAt (quadNonlocalPotential hG α γ ξ)
      (∑ e' : Edge G, (((α e' * i e' + (γ e' / 2) * i (e'.rev hG) + ξ e') • pe e') +
        ((γ e' / 2) * i e') • pe (e'.rev hG))) i := HasFDerivAt.fun_sum fun e' _ ↦ by
    have hsq : HasFDerivAt (fun j : Edge G → ℝ ↦ (j e') ^ 2) ((2 * i e') • pe e') i :=
      (((pe e').hasFDerivAt (x := i)).pow 2).congr_fderiv (by
        congr 1; dsimp only [pe]
        rw [ContinuousLinearMap.proj_apply, nsmul_eq_mul, Nat.cast_ofNat]; norm_num)
    exact (((hsq.const_mul (α e' / 2)).add
      (((pe e').hasFDerivAt.fun_mul (pe (e'.rev hG)).hasFDerivAt).const_mul (γ e' / 2))).add
      ((pe e').hasFDerivAt.const_mul (ξ e'))).congr_fderiv (by ext v; simp [pe]; ring)
  rw [gradWithin_apply, partialDerivWithin_def, hfd.hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_orthant (Edge G) i hi), FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, pe]
  rw [Finset.sum_eq_single e (fun _ _ he' ↦ by rw [basisVec_apply_of_ne he', mul_zero])
      (fun h ↦ absurd (Finset.mem_univ e) h), Finset.sum_eq_single (e.rev hG) (fun e' _ he' ↦ by
      rw [basisVec_apply_of_ne fun h ↦ he' (by rw [← h, e'.rev_rev hG]), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), e.rev_rev hG, basisVec_apply_self, mul_one,
    heven e]; ring

/-- Local decoupling of the quadratic non-local constitutive equation (`§3.6.6`, line 1441):
under `0 < α`, `0 ≤ γ`, `0 ≤ ξ` with `γ` even, `i e = max (gradNode u e - ξ e) 0 / α e`. -/
theorem constitutive_quadNonlocalPotential_eq {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) {α γ ξ : Edge G → ℝ} (hα : ∀ e : Edge G, 0 < α e)
    (hγ : ∀ e : Edge G, 0 ≤ γ e) (hξ : ∀ e : Edge G, 0 ≤ ξ e)
    (heven : ∀ e : Edge G, γ (e.rev hG) = γ e) {i : Edge G → ℝ} {u : V → ℝ}
    (hmin : ∀ e : Edge G,
      min (i e) (gradWithin (quadNonlocalPotential hG α γ ξ) i e - gradNode u e) = 0) :
    ∀ e : Edge G, i e = max (gradNode u e - ξ e) 0 / α e := by
  have hi_orth : i ∈ orthant (Edge G) := fun e ↦ (hmin e) ▸ min_le_left _ _
  let g : Edge G → ℝ → ℝ → ℝ := fun e a b ↦ α e * a + γ e * b + ξ e
  have hreg := nonlocal_three_regimes hG (g := g) (fun e a b ha hb ↦ by
      dsimp only [g]; linarith [mul_pos (hα e) ha, mul_nonneg (hγ e) hb.le, hξ e])
    (fun e ↦ by simpa only [g, gradWithin_quadNonlocalPotential hG heven hi_orth e] using hmin e)
  intro e; rcases (hi_orth e).eq_or_lt with hi0 | hi_pos
  · rw [← hi0, eq_comm, div_eq_zero_iff]; refine Or.inl (max_eq_right (sub_nonpos.2 ?_))
    rcases (hi_orth (e.rev hG)).eq_or_lt with hrev0 | hrev_pos
    · simpa [g] using ((hreg e).2.2 hi0.symm hrev0.symm).2
    · have heq := ((hreg e).2.1 hrev_pos).2; dsimp only [g] at heq
      linarith [mul_pos (hα (e.rev hG)) hrev_pos, hξ (e.rev hG), hξ e]
  · obtain ⟨_, heq⟩ := (hreg e).1 hi_pos; dsimp only [g] at heq
    rw [show gradNode u e - ξ e = α e * i e by linarith,
      max_eq_left (mul_pos (hα e) hi_pos).le, mul_div_cancel_left₀ _ (hα e).ne']

/-- Specialization of `constitutive_quadNonlocalPotential_eq` to `α = 1`, `ξ = 0`, recovering
`discretePLaplacian G 2` (`§3.6.6`, line 1443). -/
theorem constitutive_quadNonlocalPotential_laplacian {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsUndirected G) {γ : Edge G → ℝ} (hγ : ∀ e : Edge G, 0 ≤ γ e)
    (heven : ∀ e : Edge G, γ (e.rev hG) = γ e) {i : Edge G → ℝ} {u : V → ℝ}
    (hmin : ∀ e : Edge G,
      min (i e) (gradWithin (quadNonlocalPotential hG (fun _ ↦ 1) γ 0) i e -
        gradNode u e) = 0) :
    ∀ x : V, divFlow i x = discretePLaplacian G 2 u x := by
  have hi_eq := constitutive_quadNonlocalPotential_eq hG (fun _ ↦ zero_lt_one) hγ
    (fun _ ↦ le_rfl) heven hmin
  intro x; rw [discretePLaplacian_def]; congr 1; ext e
  rw [hi_eq e, sub_zero, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

end ConcreteEllipticExamples

end Papers.arxiv_2503_21039
