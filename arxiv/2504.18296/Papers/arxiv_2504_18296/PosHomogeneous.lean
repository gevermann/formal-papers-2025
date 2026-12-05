/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Positively Homogeneous Legendre Functions (Section 3 of arXiv:2504.18296)

Formalization of Section 3 (`sections/3_Positively_Homogeneous_Functions.tex`) of Max Nilsson
and Pontus Giselsson, *The Symmetry Coefficient of Positively Homogeneous Functions*
(`arXiv:2504.18296`):

1. Lemma 3.1 (`gradient_and_bregmanDiv_isPosHomOn`): positive homogeneity of `∇h` and `D_h`.
2. Lemma 3.2 (`effDom_eq_univ_of_isLegendre_isPosHomOn`): Legendre functions positively
   homogeneous of degree `p > 1` on `interior (dom h)` have full effective domain.
3. Proposition 3.3 (`posHom_legendre_full_domain`): full domain, differentiability, and
   global positive homogeneity of `h`, `∇h`, and `D_h`.
4. Proposition 3.4 (`posHom_legendre_cases`): dichotomy on `p > 0` (`p ≠ 1`, `p ∈ (0, 1) → α = 0`,
   and conjugation reduction from `p ∈ (1, 2)` to `q > 2`).
5. Theorem 3.5 (`converse_euler_posHom`): converse of Euler's theorem on `interior (dom h)`.
6. Proposition 3.6 (`perfect_symmetry_iff_quadratic_general`,
   `perfect_symmetry_iff_posDef_quadratic`): `α(h) = 1` iff `h` is a strictly convex quadratic.
7. Proposition 3.7 (`sum_posHom_symmetry_bounds`): symmetry bounds for finite sums of positively
   homogeneous Legendre functions with strict endpoint degrees.
8. Corollary 3.8 (`sum_two_posHom_symmetry`): exact `min` formula for two distinct degrees.
9. Remark 3.9 (`inGamma0_and_isLegendre_piecewiseQuad`, `bregmanSymmetryCoeff_piecewiseQuad_eq`,
   `remark_necessity_of_strict_degrees`): asymmetric piecewise-quadratic potential `h_{a,b}`.
-/

public section

namespace Papers.arxiv_2504_18296

open Filter Metric Set Topology
open PaperLib
open PaperLib.Optimization (bregmanSymmetryCoeff bregmanSymmetryCoeff_def erealBregmanDiv
  erealBregmanDiv_def)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsEssentiallySmooth IsEssentiallyStrictlyConvex IsLegendre
  IsRockafellarEssentiallySmooth)
open scoped InnerProductSpace Matrix

/-! ### Private Helpers -/

section PrivateHelpers

private lemma coe_mul_iSup_of_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (g : ι → EReal) :
    (c : EReal) * (⨆ i, g i) = ⨆ i, ((c : EReal) * g i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦
    mul_le_mul_of_nonneg_left (le_iSup g i) (EReal.coe_nonneg.2 hc.le))
  have h2 := mul_le_mul_of_nonneg_left (iSup_le fun i ↦ show g i ≤ ((c⁻¹ : ℝ) : EReal) *
      (⨆ j, ((c : EReal) * g j)) by
    rw [← EReal.coe_mul_le_coe_mul_iff hc, ← mul_assoc, ← EReal.coe_mul,
      mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul]
    exact le_iSup (fun j ↦ (c : EReal) * g j) i) (EReal.coe_nonneg.2 hc.le)
  rwa [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc.ne', EReal.coe_one, one_mul] at h2

private lemma coe_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_ereal_toReal_aux {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : ∀ i ∈ s, a i ≠ ⊤) :
    (∑ i ∈ s, a i).toReal = ∑ i ∈ s, (a i).toReal := by
  rw [← EReal.toReal_coe (∑ i ∈ s, (a i).toReal), coe_finset_sum_aux]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (EReal.coe_toReal (htop i hi) (hbot i hi)).symm

private lemma ereal_lsc_le_of_tendsto {E ι : Type*} [TopologicalSpace E] {l : Filter ι}
    [l.NeBot] {h : E → EReal} (hlsc : LowerSemicontinuous h) {u : ι → E} {a : ι → ℝ}
    {x₀ : E} {a₀ : ℝ} (hu : Tendsto u l (𝓝 x₀)) (ha : Tendsto a l (𝓝 a₀))
    (hle : ∀ᶠ k in l, h (u k) ≤ (a k : EReal)) : h x₀ ≤ (a₀ : EReal) := by
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℝ, a₀ < b ∧ (b : EReal) < h x₀ := by
    cases hfx : h x₀ with
    | bot => rw [hfx] at hlt; exact absurd hlt (not_lt_of_ge bot_le)
    | top => exact ⟨a₀ + 1, lt_add_one a₀, EReal.coe_lt_top _⟩
    | coe r =>
      rw [hfx, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(a₀ + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := ((hu.eventually (hlsc x₀ (b : EReal) hb2)).and
    ((ha.eventually (gt_mem_nhds hb1)).and hle)).exists
  exact not_lt_of_ge hk3 (hk1.trans' (EReal.coe_lt_coe_iff.2 hk2))

private lemma exists_ne_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {S : Set E} (hS : IsOpen S) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS x₀ hx₀
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨x₀ + (δ / (2 * ‖v‖)) • v, hball ?_, x₀, hx₀, fun h0 ↦
    hv ((by simpa using congrArg (· - x₀) h0 : δ = 0 ∨ v = 0).resolve_left hδ.ne')⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    show δ / (2 * ‖v‖) * ‖v‖ = δ / 2 by field_simp [hvn.ne']]
  linarith

private lemma gradient_and_bregmanDiv_isPosHomOn_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℝ} {S : Set E} {h : E → EReal}
    (hS_open : IsOpen S) (hS_diff : ∀ x ∈ S, DifferentiableAt ℝ (fun z ↦ (h z).toReal) x)
    (hS_hom : IsERealPosHomOn p S h) :
    IsPosHomOn (p - 1) S (gradient (fun z ↦ (h z).toReal)) ∧
      IsPosHomOn p (S ×ˢ S) (fun z : E × E ↦ erealBregmanDiv h z.1 z.2) := by
  have hgrad_hom : IsPosHomOn (p - 1) S (gradient (fun z ↦ (h z).toReal)) := by
    rw [isPosHomOn_iff]
    intro lam hlam x hx hlamx
    have hsmul_cont : Continuous (fun z : E ↦ lam • z) := continuous_const.smul continuous_id
    have hU : S ∩ (fun z : E ↦ lam • z) ⁻¹' S ∈ 𝓝 x :=
      (hS_open.inter (hS_open.preimage hsmul_cont)).mem_nhds ⟨hx, hlamx⟩
    have hev : (fun z ↦ (h (lam • z)).toReal) =ᶠ[𝓝 x] fun z ↦ lam ^ p * (h z).toReal := by
      filter_upwards [hU] with z hz
      rw [(isERealPosHomOn_iff.mp hS_hom) hlam hz.1 hz.2, EReal.toReal_mul, EReal.toReal_coe]
    have hlhs : HasFDerivAt (fun z ↦ (h (lam • z)).toReal)
        ((InnerProductSpace.toDual ℝ E
          (gradient (fun u ↦ (h u).toReal) (lam • x))).comp
          (lam • ContinuousLinearMap.id ℝ E)) x := by
      have h1 := (hS_diff (lam • x) hlamx).hasGradientAt.hasFDerivAt
      have h2 : HasFDerivAt (fun z : E ↦ lam • z) (lam • ContinuousLinearMap.id ℝ E) x :=
        ContinuousLinearMap.hasFDerivAt (lam • ContinuousLinearMap.id ℝ E)
      simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply] using h1.comp x h2
    have hlhs_grad : HasGradientAt (fun z ↦ (h (lam • z)).toReal)
        (lam • gradient (fun u ↦ (h u).toReal) (lam • x)) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hlhs using 1; ext v; simp
    have hrhs_grad : HasGradientAt (fun z ↦ lam ^ p * (h z).toReal)
        ((lam ^ p) • gradient (fun u ↦ (h u).toReal) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert ((hS_diff x hx).hasGradientAt.hasFDerivAt.const_smul (lam ^ p)) using 1
      ext v; simp
    have huniq := (hlhs_grad.congr_of_eventuallyEq hev.symm).unique hrhs_grad
    have hscal := congrArg (lam⁻¹ • ·) huniq
    rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, smul_smul,
      ← Real.rpow_neg_one lam, ← Real.rpow_add hlam, neg_add_eq_sub] at hscal
    exact hscal
  refine ⟨hgrad_hom, ?_⟩
  rw [isPosHomOn_iff]
  intro lam hlam z hz hlamz
  rcases hz with ⟨hx, hy⟩; rcases hlamz with ⟨hlamx, hlamy⟩
  change erealBregmanDiv h (lam • z.1) (lam • z.2) = lam ^ p • erealBregmanDiv h z.1 z.2
  rw [Optimization.erealBregmanDiv_eq_inner (hS_diff (lam • z.2) hlamy) (lam • z.1),
    Optimization.erealBregmanDiv_eq_inner (hS_diff z.2 hy) z.1]
  rw [(isERealPosHomOn_iff.mp hS_hom) hlam hx hlamx,
    (isERealPosHomOn_iff.mp hS_hom) hlam hy hlamy, EReal.toReal_mul, EReal.toReal_coe,
    EReal.toReal_mul, EReal.toReal_coe, (isPosHomOn_iff.mp hgrad_hom) hlam hy hlamy,
    ← smul_sub, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    mul_comm (lam ^ (p - 1)) lam,
    show lam * lam ^ (p - 1) = lam ^ p by
      nth_rw 1 [← Real.rpow_one lam]; rw [← Real.rpow_add hlam, add_sub_cancel],
    smul_eq_mul]
  ring

private lemma ray_frontier_absurd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ} {h : E → EReal} (hRS : IsRockafellarEssentiallySmooth h)
    (hgrad_hom : IsPosHomOn (p - 1) (interior {z : E | h z ≠ ⊤})
      (gradient (fun z ↦ (h z).toReal)))
    {x : E} (hx : x ∈ interior {z : E | h z ≠ ⊤}) {t : ℝ} (ht_pos : 0 < t)
    (ht_not : t • x ∉ interior {z : E | h z ≠ ⊤}) {s : ℕ → ℝ} (hs_pos : ∀ k, 0 < s k)
    (hs_mem : ∀ k, s k • x ∈ interior {z : E | h z ≠ ⊤}) (hs_tend : Tendsto s atTop (𝓝 t)) :
    False := by
  have hu_tend : Tendsto (fun k : ℕ ↦ s k • x) atTop (𝓝 (t • x)) := hs_tend.smul_const x
  have hfront : t • x ∈ frontier (interior {z : E | h z ≠ ⊤}) := by
    rw [frontier_eq_closure_inter_closure, mem_inter_iff]
    refine ⟨mem_closure_of_tendsto hu_tend (Eventually.of_forall hs_mem), ?_⟩
    simpa [isOpen_interior.interior_eq, closure_compl] using ht_not
  have hg_atTop := hRS.tendsto_norm_gradient_atTop hfront hs_mem hu_tend
  have hg_eq (k : ℕ) : ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖ =
      (s k) ^ (p - 1) * ‖gradient (fun z ↦ (h z).toReal) x‖ := by
    rw [(isPosHomOn_iff.mp hgrad_hom) (hs_pos k) hx (hs_mem k), norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hs_pos k).le _)]
  have hg_lim : Tendsto (fun k : ℕ ↦ ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖)
      atTop (𝓝 (t ^ (p - 1) * ‖gradient (fun z ↦ (h z).toReal) x‖)) := by
    simp_rw [hg_eq]
    exact ((continuousAt_id.rpow_const (Or.inl ht_pos.ne')).tendsto.comp hs_tend).mul
      tendsto_const_nhds
  exact not_tendsto_atTop_of_tendsto_nhds hg_lim hg_atTop

private lemma smul_mem_interior_effDom_of_isLegendre_isPosHomOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℝ}
    {h : E → EReal} (hG : InGamma0 h) (hL : IsLegendre h)
    (hhom : IsERealPosHomOn p (interior {x : E | h x ≠ ⊤}) h)
    {x : E} (hx : x ∈ interior {z : E | h z ≠ ⊤}) {lam : ℝ} (hlam : 0 < lam) :
    lam • x ∈ interior {z : E | h z ≠ ⊤} := by
  let D : Set E := interior {z : E | h z ≠ ⊤}
  let C : Set ℝ := {t : ℝ | 0 < t ∧ t • x ∈ D}
  have hD_conv : Convex ℝ D := (TauCeti.convex_setOf_ne_top hG.convex_epigraph).interior
  have hC_conv : Convex ℝ C := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have hpos : 0 < a * t₁ + b * t₂ := by
      rcases eq_or_lt_of_le ha with rfl | _
      · simp only [zero_add] at hab; subst hab; simp [ht₂.1]
      · nlinarith [ht₁.1, ht₂.1]
    refine ⟨hpos, ?_⟩
    simp only [smul_eq_mul, add_smul, mul_smul]
    exact hD_conv ht₁.2 ht₂.2 ha hb hab
  have hC_open : IsOpen C :=
    isOpen_Ioi.inter (isOpen_interior.preimage (continuous_id.smul continuous_const))
  have h1_mem : (1 : ℝ) ∈ C := ⟨zero_lt_one, by simpa using hx⟩
  have hC_ne : C.Nonempty := ⟨1, h1_mem⟩
  have hC_bdd : BddBelow C := ⟨0, fun t (ht : t ∈ C) ↦ ht.1.le⟩
  have hgrad_hom := (gradient_and_bregmanDiv_isPosHomOn_aux isOpen_interior
    (fun z hz ↦ Optimization.differentiableAt_toReal_of_isLegendre hG hL z hz) hhom).1
  have hRS : IsRockafellarEssentiallySmooth h :=
    (hG.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth).mp hL.isEssentiallySmooth
  have hmem_left {t : ℝ} (ht : t ∈ C) : ∃ t' ∈ C, t' < t := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC_open t ht
    have hmin_pos : 0 < min (t / 2) (r / 2) := lt_min (half_pos ht.1) (half_pos hr)
    refine ⟨t - min (t / 2) (r / 2), hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hmin_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  have hmem_right {t : ℝ} (ht : t ∈ C) : ∃ t' ∈ C, t < t' := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC_open t ht
    refine ⟨t + r / 2, hball ?_, lt_add_of_pos_right t (half_pos hr)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith
  let t₀ : ℝ := sInf C
  have ht₀_nonneg : 0 ≤ t₀ := le_csInf hC_ne fun t (ht : t ∈ C) ↦ ht.1.le
  have ht₀_lt_one : t₀ < 1 := by
    obtain ⟨t', ht', hlt⟩ := hmem_left h1_mem
    exact (csInf_le hC_bdd ht').trans_lt hlt
  have ht₀_zero : t₀ = 0 := by
    by_contra ht₀_ne
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nonneg (Ne.symm ht₀_ne)
    have ht₀_not : t₀ • x ∉ D := fun hmem ↦ by
      obtain ⟨t', ht', hlt⟩ := hmem_left ⟨ht₀_pos, hmem⟩
      exact (csInf_le hC_bdd ht').not_gt hlt
    let s : ℕ → ℝ := fun k ↦ t₀ + (1 - t₀) / ((k : ℝ) + 2)
    have hs_mem (k : ℕ) : s k ∈ C := by
      have hs_gt : t₀ < s k := by
        dsimp only [s]
        linarith [div_pos (sub_pos.mpr ht₀_lt_one) (by positivity : (0 : ℝ) < k + 2)]
      have hs_lt : s k < 1 := by
        have : (1 - t₀) / ((k : ℝ) + 2) < 1 - t₀ :=
          div_lt_self (sub_pos.mpr ht₀_lt_one) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp only [s]; linarith
      obtain ⟨a, ha_mem, ha_lt⟩ := (csInf_lt_iff hC_bdd hC_ne).mp hs_gt
      exact hC_conv.ordConnected.out ha_mem h1_mem ⟨ha_lt.le, hs_lt.le⟩
    have hs_tend : Tendsto s atTop (𝓝 t₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 - t₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [s] using tendsto_const_nhds.add h0
    exact ray_frontier_absurd hRS hgrad_hom hx ht₀_pos ht₀_not (fun k ↦ (hs_mem k).1)
      (fun k ↦ (hs_mem k).2) hs_tend
  have hC_unbdd : ¬ BddAbove C := by
    intro hbdd
    let t₁ : ℝ := sSup C
    have ht₁_gt_one : 1 < t₁ := by
      obtain ⟨t', ht', hgt⟩ := hmem_right h1_mem
      exact hgt.trans_le (le_csSup hbdd ht')
    have ht₁_pos : 0 < t₁ := zero_lt_one.trans ht₁_gt_one
    have ht₁_not : t₁ • x ∉ D := fun hmem ↦ by
      obtain ⟨t', ht', hgt⟩ := hmem_right ⟨ht₁_pos, hmem⟩
      exact (le_csSup hbdd ht').not_gt hgt
    let s : ℕ → ℝ := fun k ↦ t₁ - (t₁ - 1) / ((k : ℝ) + 2)
    have hs_mem (k : ℕ) : s k ∈ C := by
      have hs_lt : s k < t₁ := by
        dsimp only [s]
        linarith [div_pos (sub_pos.mpr ht₁_gt_one) (by positivity : (0 : ℝ) < k + 2)]
      have hs_gt : 1 < s k := by
        have : (t₁ - 1) / ((k : ℝ) + 2) < t₁ - 1 :=
          div_lt_self (sub_pos.mpr ht₁_gt_one) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        dsimp only [s]; linarith
      obtain ⟨b, hb_mem, hb_gt⟩ := (lt_csSup_iff hbdd hC_ne).mp hs_lt
      exact hC_conv.ordConnected.out h1_mem hb_mem ⟨hs_gt.le, hb_gt.le⟩
    have hs_tend : Tendsto s atTop (𝓝 t₁) := by
      have h0 : Tendsto (fun k : ℕ ↦ (t₁ - 1) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [s] using tendsto_const_nhds.sub h0
    exact ray_frontier_absurd hRS hgrad_hom hx ht₁_pos ht₁_not (fun k ↦ (hs_mem k).1)
      (fun k ↦ (hs_mem k).2) hs_tend
  obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := (csInf_lt_iff hC_bdd hC_ne).mp (ht₀_zero.symm ▸ hlam)
  obtain ⟨s₂, hs₂_mem, hs₂_gt⟩ := not_bddAbove_iff.mp hC_unbdd lam
  exact (hC_conv.ordConnected.out hs₁_mem hs₂_mem ⟨hs₁_lt.le, hs₂_gt.le⟩).2

private lemma erealBregmanDiv_finset_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {h : Fin m → E → EReal}
    (hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i)) {u v : E}
    (hu : u ∈ interior {z : E | (∑ i, h i z) ≠ ⊤})
    (hv : v ∈ interior {z : E | (∑ i, h i z) ≠ ⊤}) :
    erealBregmanDiv (fun z ↦ ∑ i, h i z) u v = ∑ i, erealBregmanDiv (h i) u v := by
  let H : E → EReal := fun z ↦ ∑ i, h i z
  have hG_i : ∀ i, InGamma0 (h i) := fun i ↦ (hh i).1
  have hL_i : ∀ i, IsLegendre (h i) := fun i ↦ (hh i).2
  have hdom_H : {z : E | H z ≠ ⊤} = ⋂ i, {z : E | h i z ≠ ⊤} := by
    ext z; simp only [H, mem_ofPred_eq, mem_iInter]; constructor
    · intro hz i htop; apply hz
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop]
      exact EReal.top_add_of_ne_bot (Finset.sum_induction (fun j ↦ h j z) (· ≠ ⊥)
        (fun _ _ h₁ h₂ ↦ EReal.add_ne_bot_iff.2 ⟨h₁, h₂⟩) (by simp)
        fun j _ ↦ (hG_i j).ne_bot z)
    · intro hz
      exact Finset.sum_induction (fun j ↦ h j z) (· ≠ ⊤)
        (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (EReal.coe_ne_top 0) fun i _ ↦ hz i
  have hint_H : interior {z : E | H z ≠ ⊤} = ⋂ i, interior {z : E | h i z ≠ ⊤} := by
    rw [hdom_H, interior_iInter_of_finite]
  have htoReal (z : E) (hz : z ∈ interior {w : E | H w ≠ ⊤}) :
      (H z).toReal = ∑ i, (h i z).toReal :=
    sum_ereal_toReal_aux Finset.univ (fun i ↦ h i z) (fun i _ ↦ (hG_i i).ne_bot z)
      fun i _ ↦ interior_subset ((mem_iInter.mp (hint_H ▸ hz)) i)
  have hH_grad : HasGradientAt (fun z ↦ (H z).toReal)
      (∑ i, gradient (fun z ↦ (h i z).toReal) v) v := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    exact (HasFDerivAt.fun_sum fun i _ ↦ (Optimization.differentiableAt_toReal_of_isLegendre
      (hG_i i) (hL_i i) v ((mem_iInter.mp (hint_H ▸ hv)) i)).hasGradientAt.hasFDerivAt
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hv) htoReal)
  rw [Optimization.erealBregmanDiv_eq_inner hH_grad.differentiableAt u, htoReal u hu, htoReal v hv,
    hH_grad.gradient, sum_inner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Optimization.erealBregmanDiv_eq_inner
    (Optimization.differentiableAt_toReal_of_isLegendre (hG_i i) (hL_i i) v
      ((mem_iInter.mp (hint_H ▸ hv)) i)) u).symm

private lemma hasDerivAt_piecewiseQuad_toReal (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (piecewiseQuad a b z).toReal)
      (if 0 ≤ x then 2 * a * x else 2 * b * x) x := by
  simp only [piecewiseQuad_apply, EReal.toReal_coe]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [not_le.mpr hx, ↓reduceIte]
    refine (((hasDerivAt_pow 2 x).const_mul b).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with z hz
    simp [not_le.mpr hz]
  · simp only [le_refl, ↓reduceIte, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    let M : ℝ := max |a| |b| + 1
    have hM : 0 < M := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hM)] with h hh
    simp only [zero_add, le_refl, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sub_zero, smul_zero, Real.norm_eq_abs]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hcoeff : |if 0 ≤ h then a * h ^ 2 else b * h ^ 2| ≤ M * |h| ^ 2 := by
      split_ifs with h0
      · rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (by linarith)) (sq_nonneg _)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (sq_nonneg _)
    refine hcoeff.trans ?_
    calc M * |h| ^ 2 = (M * |h|) * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right ((le_div_iff₀' hM).mp hh.le) (abs_nonneg h)
  · simp only [hx.le, ↓reduceIte]
    refine (((hasDerivAt_pow 2 x).const_mul a).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz
    simp [hz.le]

end PrivateHelpers

/-! ### 1. Lemma 3.1: Positive Homogeneity of Gradient and Bregman Divergence -/

section PosHomProperties

/-- **Lemma 3.1 (`lem::nabla h and D_h pos hom`)**: if `p > 1`, `S` is open in `dom h`,
`(h ·).toReal` is differentiable on `S`, `h` avoids `⊥` on `S`, and `h` is positively
homogeneous of degree `p` on `S`, then `∇h` is positively homogeneous of degree `p - 1` on `S`
and `D_h` is positively homogeneous of degree `p` on `S ×ˢ S`. -/
theorem gradient_and_bregmanDiv_isPosHomOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℝ} (_hp : 1 < p) {S : Set E}
    {h : E → EReal} (hS_open : IsOpen S) (_hS_top : S ⊆ {x : E | h x ≠ ⊤})
    (hS_diff : ∀ x ∈ S, DifferentiableAt ℝ (fun z ↦ (h z).toReal) x)
    (_hS_bot : ∀ x ∈ S, h x ≠ ⊥) (hS_hom : IsERealPosHomOn p S h) :
    IsPosHomOn (p - 1) S (gradient (fun z ↦ (h z).toReal)) ∧
      IsPosHomOn p (S ×ˢ S) (fun z : E × E ↦ erealBregmanDiv h z.1 z.2) :=
  gradient_and_bregmanDiv_isPosHomOn_aux hS_open hS_diff hS_hom

end PosHomProperties

/-! ### 2. Lemma 3.2 & Proposition 3.3: Full Domain of Positively Homogeneous Legendre Functions -/

section FullDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Lemma 3.2 (`pos hom implies domain`)**: if `p > 1`, `h ∈ Γ₀(E)` is Legendre, and `h` is
positively homogeneous of degree `p` on `interior (dom h)`, then `dom h = Set.univ`. -/
theorem effDom_eq_univ_of_isLegendre_isPosHomOn {p : ℝ} (hp : 1 < p) {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h)
    (hhom : IsERealPosHomOn p (interior {x : E | h x ≠ ⊤}) h) :
    {x : E | h x ≠ ⊤} = Set.univ := by
  let D : Set E := interior {x : E | h x ≠ ⊤}
  obtain ⟨x, hx⟩ := hL.isEssentiallySmooth.nonempty_interior_effDom
  have hgrad_hom := (gradient_and_bregmanDiv_isPosHomOn hp isOpen_interior interior_subset
    (fun z hz ↦ Optimization.differentiableAt_toReal_of_isLegendre hG hL z hz)
    (fun z _ ↦ hG.ne_bot z) hhom).1
  have hRS : IsRockafellarEssentiallySmooth h :=
    (hG.isEssentiallySmooth_iff_isRockafellarEssentiallySmooth).mp hL.isEssentiallySmooth
  have hzero_mem : (0 : E) ∈ D := by
    by_contra hnot
    let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hs_pos (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
    have hu_mem (k : ℕ) : s k • x ∈ D :=
      smul_mem_interior_effDom_of_isLegendre_isPosHomOn hG hL hhom hx (hs_pos k)
    have hs_tend : Tendsto s atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_tend : Tendsto (fun k : ℕ ↦ s k • x) atTop (𝓝 (0 : E)) := by
      simpa using hs_tend.smul_const x
    have hfront : (0 : E) ∈ frontier D := by
      rw [frontier_eq_closure_inter_closure, mem_inter_iff]
      refine ⟨mem_closure_of_tendsto hu_tend (Eventually.of_forall hu_mem), ?_⟩
      simpa [D, isOpen_interior.interior_eq, closure_compl] using hnot
    have hg_atTop := hRS.tendsto_norm_gradient_atTop hfront hu_mem hu_tend
    have hg_eq (k : ℕ) : ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖ =
        (s k) ^ (p - 1) * ‖gradient (fun z ↦ (h z).toReal) x‖ := by
      rw [(isPosHomOn_iff.mp hgrad_hom) (hs_pos k) hx (hu_mem k), norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (hs_pos k).le _)]
    have hg_lim : Tendsto (fun k : ℕ ↦ ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖)
        atTop (𝓝 0) := by
      simp_rw [hg_eq]
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hpow : Tendsto (fun k : ℕ ↦ (s k) ^ (p - 1)) atTop (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        (continuous_id.rpow_const (p := p - 1) fun _ ↦ Or.inr hp1.le).continuousAt.tendsto.comp
          hs_tend
      rw [Real.zero_rpow hp1.ne'] at hpow
      simpa using hpow.mul tendsto_const_nhds
    exact not_tendsto_atTop_of_tendsto_nhds hg_lim hg_atTop
  have hD_univ : D = Set.univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_interior.preimage
        (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • y))
      0 (by simpa using hzero_mem)
    have hmem : (δ / 2) • y ∈ D := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    have hy_mem := smul_mem_interior_effDom_of_isLegendre_isPosHomOn hG hL hhom hmem
      (inv_pos.mpr (half_pos hδ))
    rw [smul_smul, inv_mul_cancel₀ (half_pos hδ).ne', one_smul] at hy_mem
    exact hy_mem
  exact eq_univ_of_subset interior_subset (by simpa [D] using hD_univ)

/-- **Proposition 3.3 (`cor::domains`)**: if `p > 1`, `h ∈ Γ₀(E)` is Legendre, and `h` is
positively homogeneous of degree `p` on `interior (dom h)`, then `dom h = Set.univ`,
`(h ·).toReal` is everywhere differentiable, `h` is globally positively homogeneous of degree `p`,
`∇h` is globally positively homogeneous of degree `p - 1`, and `D_h` is globally positively
homogeneous of degree `p`. -/
theorem posHom_legendre_full_domain {p : ℝ} (hp : 1 < p) {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h)
    (hhom : IsERealPosHomOn p (interior {x : E | h x ≠ ⊤}) h) :
    {x : E | h x ≠ ⊤} = Set.univ ∧
      Differentiable ℝ (fun z ↦ (h z).toReal) ∧
      IsERealPosHomOn p Set.univ h ∧
      IsPosHomOn (p - 1) Set.univ (gradient (fun z ↦ (h z).toReal)) ∧
      IsPosHomOn p Set.univ (fun z : E × E ↦ erealBregmanDiv h z.1 z.2) := by
  have hdom : {x : E | h x ≠ ⊤} = Set.univ :=
    effDom_eq_univ_of_isLegendre_isPosHomOn hp hG hL hhom
  have hint : interior {x : E | h x ≠ ⊤} = Set.univ := by rw [hdom, interior_univ]
  have hhom_univ : IsERealPosHomOn p Set.univ h := hint ▸ hhom
  have hdiff : Differentiable ℝ (fun z ↦ (h z).toReal) := fun x ↦
    Optimization.differentiableAt_toReal_of_isLegendre hG hL x (by rw [hint]; trivial)
  have hgrad_div := gradient_and_bregmanDiv_isPosHomOn hp isOpen_univ (by rw [hdom])
    (fun x _ ↦ hdiff x) (fun x _ ↦ hG.ne_bot x) hhom_univ
  rw [Set.univ_prod_univ] at hgrad_div
  exact ⟨hdom, hdiff, hhom_univ, hgrad_div.1, hgrad_div.2⟩

end FullDomain

/-! ### 3. Proposition 3.4: Cases for the Degree of Positive Homogeneity -/

section DegreeCases

/-- **Proposition 3.4 (`prp::covering cases of p`)**: on a finite-dimensional nontrivial real
Hilbert space, if `p > 0`, `h ∈ Γ₀(E)` is Legendre, and `h` is positively homogeneous of degree `p`
on `interior (dom h)`, then `p ≠ 1`; if `0 < p < 1` then `bregmanSymmetryCoeff h = 0`; and if
`1 < p < 2` then `h*` is Legendre, globally positively homogeneous of degree `q = p / (p - 1) > 2`,
and has the same symmetry coefficient as `h`. -/
theorem posHom_legendre_cases {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {p : ℝ} (_hp : 0 < p) {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h)
    (hhom : IsERealPosHomOn p (interior {x : E | h x ≠ ⊤}) h) :
    p ≠ 1 ∧
      ((0 < p ∧ p < 1) → bregmanSymmetryCoeff h = 0) ∧
      ((1 < p ∧ p < 2) → ∃ (q : ℝ) (hHat : E → EReal),
        2 < q ∧ InGamma0 hHat ∧ IsLegendre hHat ∧ IsERealPosHomOn q Set.univ hHat ∧
          bregmanSymmetryCoeff h = bregmanSymmetryCoeff hHat) := by
  let D : Set E := interior {x : E | h x ≠ ⊤}
  have hD_conv : Convex ℝ D := (TauCeti.convex_setOf_ne_top hG.convex_epigraph).interior
  have hstrict : StrictConvexOn ℝ D (fun z ↦ (h z).toReal) :=
    (inGamma0_and_isLegendre_iff.mp ⟨hG, hL⟩).2.2
  refine ⟨?_, ?_, ?_⟩
  · intro hp1; subst hp1
    obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ :=
      exists_ne_mem_interior isOpen_interior hL.isEssentiallySmooth.nonempty_interior_effDom
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ D, x ≠ 0 := by
      rcases ne_or_eq x₁ 0 with h | rfl
      · exact ⟨x₁, hx₁, h⟩
      · exact ⟨x₂, hx₂, hne12.symm⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_interior.preimage
        (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • x))
      1 (by simpa using hx)
    let lam : ℝ := 1 + min (1 / 2) (δ / 2)
    have hlam_gt : 1 < lam := by
      dsimp only [lam]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ)]
    have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
    have hlamx_mem : lam • x ∈ D := hball (by
      rw [Metric.mem_ball, Real.dist_eq,
        show lam - 1 = min (1 / 2) (δ / 2) by dsimp only [lam]; ring,
        abs_of_nonneg (by positivity)]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    have hne : x ≠ lam • x := fun heq ↦ by
      have h0 : (1 - lam) • x = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact heq
      exact hx0 ((smul_eq_zero.mp h0).resolve_left (by linarith))
    have hmid_mem : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (lam • x)) ∈ D :=
      hD_conv hx hlamx_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (lam • x) = ((1 + lam) / 2) • x := by
      rw [smul_smul, ← add_smul]; congr 1; ring
    have hlt := hstrict.2 hx hlamx_mem hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have h1 : (h (((1 + lam) / 2) • x)).toReal = ((1 + lam) / 2) * (h x).toReal := by
      rw [(isERealPosHomOn_iff.mp hhom) (by linarith) hx (hmid_eq ▸ hmid_mem), Real.rpow_one,
        EReal.toReal_mul, EReal.toReal_coe]
    have h2 : (h (lam • x)).toReal = lam * (h x).toReal := by
      rw [(isERealPosHomOn_iff.mp hhom) hlam_pos hx hlamx_mem, Real.rpow_one,
        EReal.toReal_mul, EReal.toReal_coe]
    simp only [smul_eq_mul, hmid_eq, h1, h2] at hlt; linarith
  · rintro ⟨hp_pos, hp_lt⟩
    have hzero_not_int : (0 : E) ∉ D := by
      intro hzero
      obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := exists_ne_mem_interior isOpen_interior ⟨0, hzero⟩
      obtain ⟨x, hx_mem, hx0⟩ : ∃ x ∈ D, x ≠ 0 := by
        rcases ne_or_eq x₁ 0 with h | rfl
        · exact ⟨x₁, hx₁, h⟩
        · exact ⟨x₂, hx₂, hne12.symm⟩
      have hray : ∀ {t : ℝ}, 0 < t → t • x ∈ D := fun ht ↦
        smul_mem_interior_effDom_of_isLegendre_isPosHomOn hG hL hhom hx_mem ht
      have hgrad_hom := (gradient_and_bregmanDiv_isPosHomOn_aux isOpen_interior
        (fun z hz ↦ Optimization.differentiableAt_toReal_of_isLegendre hG hL z hz) hhom).1
      have hgx_ne : gradient (fun z ↦ (h z).toReal) x ≠ 0 := by
        intro hgx0
        have hx2 : (2 : ℝ) • x ∈ D := hray (by norm_num)
        have hgx2 : gradient (fun z ↦ (h z).toReal) ((2 : ℝ) • x) = 0 := by
          rw [(isPosHomOn_iff.mp hgrad_hom) (by norm_num : (0 : ℝ) < 2) hx_mem hx2, hgx0,
            smul_zero]
        have h2ne : (2 : ℝ) • x ≠ x := fun h0 ↦ hx0 <| by
          have : (2 - 1 : ℝ) • x = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact h0
          exact (smul_eq_zero.mp this).resolve_left (by norm_num)
        have hd1 : 0 < erealBregmanDiv h ((2 : ℝ) • x) x :=
          erealBregmanDiv_pos_of_isLegendre hG hL (interior_subset hx2) hx_mem h2ne
        have hd2 : 0 < erealBregmanDiv h x ((2 : ℝ) • x) :=
          erealBregmanDiv_pos_of_isLegendre hG hL (interior_subset hx_mem) hx2 h2ne.symm
        rw [Optimization.erealBregmanDiv_eq_inner
            (Optimization.differentiableAt_toReal_of_isLegendre hG hL x hx_mem) _,
          hgx0, inner_zero_left, sub_zero] at hd1
        rw [Optimization.erealBregmanDiv_eq_inner
            (Optimization.differentiableAt_toReal_of_isLegendre hG hL _ hx2) _,
          hgx2, inner_zero_left, sub_zero] at hd2
        linarith
      let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
      have hs_pos (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
      have hs_tend : Tendsto s atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hu_tend : Tendsto (fun k : ℕ ↦ s k • x) atTop (𝓝 (0 : E)) := by
        simpa using hs_tend.smul_const x
      have hcont : Tendsto (fun k : ℕ ↦ ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖)
          atTop (𝓝 ‖gradient (fun z ↦ (h z).toReal) 0‖) := by
        have hcg := (Optimization.continuousOn_gradient_toReal_of_isLegendre hG hL 0 hzero).tendsto
        have hev_mem : Tendsto (fun k : ℕ ↦ s k • x) atTop (𝓝[D] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun k ↦ hray (hs_pos k))
        exact (continuous_norm.continuousAt.tendsto.comp hcg).comp hev_mem
      have hblow : Tendsto (fun k : ℕ ↦ ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖)
          atTop atTop := by
        have hg_eq (k : ℕ) : ‖gradient (fun z ↦ (h z).toReal) (s k • x)‖ =
            ((k : ℝ) + 1) ^ (1 - p) * ‖gradient (fun z ↦ (h z).toReal) x‖ := by
          rw [(isPosHomOn_iff.mp hgrad_hom) (hs_pos k) hx_mem (hray (hs_pos k)), norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg (hs_pos k).le _)]
          congr 1; dsimp only [s]
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub]
        simp_rw [hg_eq]
        exact ((tendsto_rpow_atTop (sub_pos.mpr hp_lt)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const
          (norm_pos_iff.mpr hgx_ne)
      exact not_tendsto_atTop_of_tendsto_nhds hcont hblow
    obtain ⟨x₀, hx₀⟩ := hL.isEssentiallySmooth.nonempty_interior_effDom
    have hray : ∀ {t : ℝ}, 0 < t → t • x₀ ∈ D := fun ht ↦
      smul_mem_interior_effDom_of_isLegendre_isPosHomOn hG hL hhom hx₀ ht
    let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hs_pos (k : ℕ) : 0 < s k := inv_pos.mpr (by positivity)
    have hs_tend : Tendsto s atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_tend : Tendsto (fun k : ℕ ↦ s k • x₀) atTop (𝓝 (0 : E)) := by
      simpa using hs_tend.smul_const x₀
    have ha_tend : Tendsto (fun k : ℕ ↦ (s k) ^ p * (h x₀).toReal) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k : ℕ ↦ (s k) ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
        (continuous_id.rpow_const (p := p) fun _ ↦ Or.inr hp_pos.le).continuousAt.tendsto.comp
          hs_tend
      rw [Real.zero_rpow hp_pos.ne'] at hpow
      simpa using hpow.mul tendsto_const_nhds
    have hle_val (k : ℕ) : h (s k • x₀) ≤ (((s k) ^ p * (h x₀).toReal : ℝ) : EReal) := by
      rw [(isERealPosHomOn_iff.mp hhom) (hs_pos k) hx₀ (hray (hs_pos k)),
        ← EReal.coe_toReal (interior_subset hx₀) (hG.ne_bot x₀), ← EReal.coe_mul,
        EReal.toReal_coe]
    have hzero_le : h 0 ≤ (0 : EReal) :=
      ereal_lsc_le_of_tendsto hG.lowerSemicontinuous hu_tend ha_tend (Eventually.of_forall hle_val)
    have hzero_dom : (0 : E) ∈ {z : E | h z ≠ ⊤} :=
      ne_top_of_le_ne_top (EReal.coe_ne_top 0) hzero_le
    have hnot_open : ¬ IsOpen {z : E | h z ≠ ⊤} := fun hopen ↦
      hzero_not_int (by dsimp only [D]; rwa [hopen.interior_eq])
    exact bregmanSymmetryCoeff_eq_zero_of_not_isOpen_effDom hG hL hnot_open
  · rintro ⟨hp_gt, hp_lt⟩
    let q : ℝ := p / (p - 1)
    let hHat : E → EReal := fenchelConjugate (innerₗ E) h
    have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt
    have hq_gt : 2 < q := by dsimp only [q]; rw [lt_div_iff₀ hp1_pos]; linarith
    have hfull := posHom_legendre_full_domain hp_gt hG hL hhom
    have hdom : ∀ x : E, h x ≠ ⊤ := Set.eq_univ_iff_forall.mp hfull.1
    have hHat_hom : IsERealPosHomOn q Set.univ hHat := by
      rw [isERealPosHomOn_iff]
      intro lam hlam y _ _
      let μ : ℝ := lam ^ (1 / (p - 1))
      have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hlam _
      let e : E ≃ E :=
        { toFun := (μ • ·), invFun := (μ⁻¹ • ·)
          left_inv := fun z ↦ by simp [smul_smul, inv_mul_cancel₀ hμ_pos.ne']
          right_inv := fun z ↦ by simp [smul_smul, mul_inv_cancel₀ hμ_pos.ne'] }
      have hμ_pow : μ ^ p = lam ^ q := by
        dsimp only [μ, q]; rw [← Real.rpow_mul hlam.le]; congr 1; ring
      have hμ_lam : μ * lam = lam ^ q := by
        dsimp only [μ, q]; nth_rw 2 [← Real.rpow_one lam]; rw [← Real.rpow_add hlam]
        congr 1; field_simp [hp1_pos.ne']; ring
      change fenchelConjugate (innerₗ E) h (lam • y) =
        ((lam ^ q : ℝ) : EReal) * fenchelConjugate (innerₗ E) h y
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply,
        coe_mul_iSup_of_pos (Real.rpow_pos_of_pos hlam q), ← e.iSup_comp]
      refine iSup_congr fun z ↦ ?_
      change ((innerₗ E (μ • z) (lam • y) : ℝ) : EReal) - h (μ • z) =
        ((lam ^ q : ℝ) : EReal) * (((innerₗ E z y : ℝ) : EReal) - h z)
      rw [(isERealPosHomOn_iff.mp hfull.2.2.1) hμ_pos (mem_univ z) (mem_univ _), hμ_pow,
        ← EReal.coe_toReal (hdom z) (hG.ne_bot z), ← EReal.coe_mul, innerₗ_apply_apply,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hμ_lam,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      ring
    exact ⟨q, hHat, hq_gt, hG.fenchelConjugate, hG.isLegendre_fenchelConjugate_iff.mpr hL,
      hHat_hom, (bregmanSymmetryCoeff_fenchelConjugate hG hL).symm⟩

end DegreeCases

/-! ### 4. Theorem 3.5: Converse of Euler's Homogeneous Function Theorem -/

section ConverseEuler

/-- **Theorem 3.5 (`thm::converse of Euler`)**: if `p > 1`, `interior (dom h)` is convex,
`h ≠ ⊥` and `(h ·).toReal` is differentiable on `interior (dom h)`, and Euler's identity
`p * (h x).toReal = ⟪∇h(x), x⟫_ℝ` holds for all `x ∈ interior (dom h)`, then `h` is positively
homogeneous of degree `p` on `interior (dom h)`. -/
theorem converse_euler_posHom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (_hp : 1 < p) {h : E → EReal}
    (hbot : ∀ x ∈ interior {z : E | h z ≠ ⊤}, h x ≠ ⊥)
    (hdiff : ∀ x ∈ interior {z : E | h z ≠ ⊤}, DifferentiableAt ℝ (fun z ↦ (h z).toReal) x)
    (hconv : Convex ℝ (interior {z : E | h z ≠ ⊤}))
    (heuler : ∀ x ∈ interior {z : E | h z ≠ ⊤},
      p * (h x).toReal = ⟪gradient (fun z ↦ (h z).toReal) x, x⟫_ℝ) :
    IsERealPosHomOn p (interior {z : E | h z ≠ ⊤}) h := by
  rw [isERealPosHomOn_iff]
  intro lam hlam x hx hlamx
  let D : Set E := interior {z : E | h z ≠ ⊤}
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-p) * (h (t • x)).toReal
  have hmem_Icc (t : ℝ) (ht : t ∈ Icc (min 1 lam) (max 1 lam)) : t • x ∈ D := by
    have hsub : segment ℝ (1 : ℝ) lam ⊆ {s : ℝ | s • x ∈ D} := by
      rintro s ⟨a, b, ha, hb, hab, rfl⟩
      simp only [mem_ofPred_eq, smul_eq_mul, add_smul, mul_smul]
      exact hconv (by simpa using hx) hlamx ha hb hab
    rw [← segment_eq_Icc'] at ht; exact hsub ht
  have hderiv : ∀ t ∈ Icc (min 1 lam) (max 1 lam),
      HasDerivWithinAt ψ 0 (Icc (min 1 lam) (max 1 lam)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (lt_min zero_lt_one hlam) ht.1
    have ht_mem : t • x ∈ D := hmem_Icc t ht
    have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ (-p)) (-p * t ^ (-p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
    have hp2 : HasDerivAt (fun s : ℝ ↦ (h (s • x)).toReal)
        ⟪gradient (fun z ↦ (h z).toReal) (t • x), x⟫_ℝ t := by
      have hf := (hdiff (t • x) ht_mem).hasGradientAt.hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ ↦ s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt t hl
    have hinner : t * ⟪gradient (fun z ↦ (h z).toReal) (t • x), x⟫_ℝ = p * (h (t • x)).toReal := by
      rw [← real_inner_smul_right, heuler (t • x) ht_mem]
    have hinner' : ⟪gradient (fun z ↦ (h z).toReal) (t • x), x⟫_ℝ =
        t⁻¹ * (p * (h (t • x)).toReal) := by
      rw [← hinner, inv_mul_cancel_left₀ ht_pos.ne']
    have hzero_deriv : -p * t ^ (-p - 1) * (h (t • x)).toReal +
        t ^ (-p) * ⟪gradient (fun z ↦ (h z).toReal) (t • x), x⟫_ℝ = 0 := by
      rw [hinner', ← mul_assoc, mul_comm (t ^ (-p)) t⁻¹,
        ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos, show -1 + -p = -p - 1 by ring]
      ring
    exact ((hp1.mul hp2).congr_deriv hzero_deriv).hasDerivWithinAt
  have hnorm_le := (convex_Icc (min 1 lam) (max 1 lam)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hderiv (fun _ _ ↦ by simp) ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm_le
  have hval : (h (lam • x)).toReal = lam ^ p * (h x).toReal := by
    have h1 : ψ 1 = (h x).toReal := by simp [ψ]
    have h2 : ψ lam = lam ^ (-p) * (h (lam • x)).toReal := rfl
    rw [h1, h2] at hnorm_le
    have hmul := congrArg (lam ^ p * ·) hnorm_le
    rw [← mul_assoc, ← Real.rpow_add hlam, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    exact hmul
  rw [← EReal.coe_toReal (interior_subset hlamx) (hbot _ hlamx), hval, EReal.coe_mul,
    EReal.coe_toReal (interior_subset hx) (hbot x hx)]

end ConverseEuler

/-! ### 5. Proposition 3.6: Perfect Symmetry Characterization -/

section PerfectSymmetry

/-- **Proposition 3.6 (`prop::perfect_symmetry`, general Hilbert space version)**: on a
finite-dimensional nontrivial real Hilbert space `E`, a Legendre function `h ∈ Γ₀(E)` satisfies
`bregmanSymmetryCoeff h = 1` if and only if `h` is a strictly convex quadratic function with
`dom h = Set.univ`. -/
theorem perfect_symmetry_iff_quadratic_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {h : E → EReal}
    (hG : InGamma0 h) (hL : IsLegendre h) :
    bregmanSymmetryCoeff h = 1 ↔
      ∃ (Q : E →ₗ[ℝ] E) (b : E) (c : ℝ),
        (∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧
        (∀ x ≠ 0, 0 < ⟪x, Q x⟫_ℝ) ∧
        ∀ x, h x = (((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪b, x⟫_ℝ + c : ℝ) : EReal) := by
  constructor
  · intro halpha
    obtain ⟨x₀, hx₀⟩ := hL.isEssentiallySmooth.nonempty_interior_effDom
    let g₀ : E := gradient (fun z ↦ (h z).toReal) x₀
    let c₀ : ℝ := (h x₀).toReal
    let h₁ : E → EReal := fun x ↦ h (x - (-x₀))
    let hT : E → EReal := fun x ↦ h₁ x + ((⟪-g₀, x⟫_ℝ + (-c₀) : ℝ) : EReal)
    have h₁GL := inGamma0_and_isLegendre_comp_sub hG hL (-x₀)
    have hTGL := inGamma0_and_isLegendre_add_inner_const h₁GL.1 h₁GL.2 (-g₀) (-c₀)
    have hT_alpha : bregmanSymmetryCoeff hT = 1 := by
      dsimp only [hT, h₁]
      rw [bregmanSymmetryCoeff_add_inner_const h₁GL.1 h₁GL.2 (-g₀) (-c₀),
        bregmanSymmetryCoeff_comp_sub hG hL (-x₀), halpha]
    have hT_dom_eq : {z : E | hT z ≠ ⊤} = (Homeomorph.addRight x₀) ⁻¹' {z : E | h z ≠ ⊤} := by
      ext z; simp [hT, h₁, sub_neg_eq_add, EReal.add_eq_top_iff, EReal.coe_ne_top]
    have hT_int_eq : interior {z : E | hT z ≠ ⊤} =
        (Homeomorph.addRight x₀) ⁻¹' interior {z : E | h z ≠ ⊤} := by
      rw [hT_dom_eq, ← (Homeomorph.addRight x₀).preimage_interior]
    have h0_mem : (0 : E) ∈ interior {z : E | hT z ≠ ⊤} := by rw [hT_int_eq]; simpa using hx₀
    have hT_toReal (z : E) (hz : z ∈ interior {w : E | hT w ≠ ⊤}) :
        (hT z).toReal = (h (z + x₀)).toReal - ⟪g₀, z⟫_ℝ - c₀ := by
      have hz_top : h (z + x₀) ≠ ⊤ := by
        have := interior_subset hz; rw [hT_dom_eq] at this; exact this
      simp only [hT, h₁, sub_neg_eq_add]
      rw [EReal.toReal_add hz_top (hG.ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
        EReal.toReal_coe, inner_neg_left]
      ring
    have hT_zero_val : (hT 0).toReal = 0 := by
      rw [hT_toReal 0 h0_mem, zero_add, inner_zero_right, sub_zero, sub_self]
    have hT_grad_zero : gradient (fun z ↦ (hT z).toReal) 0 = 0 := by
      have hev : (fun z ↦ (hT z).toReal) =ᶠ[𝓝 (0 : E)]
          fun z ↦ (h (z + x₀)).toReal - ⟪g₀, z⟫_ℝ - c₀ :=
        Filter.eventually_of_mem (isOpen_interior.mem_nhds h0_mem) hT_toReal
      have h1 : HasFDerivAt (fun z : E ↦ (h (z + x₀)).toReal)
          (InnerProductSpace.toDual ℝ E g₀) 0 := by
        have hf : HasFDerivAt (fun z : E ↦ (h z).toReal)
            (InnerProductSpace.toDual ℝ E g₀) (0 + x₀) := by
          rw [zero_add]
          exact (Optimization.differentiableAt_toReal_of_isLegendre hG hL x₀ hx₀
            ).hasGradientAt.hasFDerivAt
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
          hf.comp 0 ((hasFDerivAt_id (0 : E)).add_const x₀)
      have h2 : HasFDerivAt (fun z : E ↦ ⟪g₀, z⟫_ℝ) (InnerProductSpace.toDual ℝ E g₀) 0 :=
        (innerSL ℝ g₀).hasFDerivAt
      have hsub : HasGradientAt (fun z ↦ (h (z + x₀)).toReal - ⟪g₀, z⟫_ℝ - c₀) 0 0 := by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]; simpa using (h1.sub h2).sub_const c₀
      exact (hsub.congr_of_eventuallyEq hev).gradient
    have hdiv_symm (x y : E) (hx : x ∈ interior {z : E | hT z ≠ ⊤})
        (hy : y ∈ interior {z : E | hT z ≠ ⊤}) :
        erealBregmanDiv hT x y = erealBregmanDiv hT y x := by
      have h1 := Optimization.bregmanSymmetryCoeff_mul_le hTGL.1 hTGL.2 hx hy
      have h2 := Optimization.bregmanSymmetryCoeff_mul_le hTGL.1 hTGL.2 hy hx
      rw [hT_alpha, one_mul] at h1 h2; exact le_antisymm h2 h1
    have heuler : ∀ x ∈ interior {z : E | hT z ≠ ⊤},
        2 * (hT x).toReal = ⟪gradient (fun z ↦ (hT z).toReal) x, x⟫_ℝ := by
      intro x hx
      have hsymm := hdiv_symm x 0 hx h0_mem
      rw [Optimization.erealBregmanDiv_eq_inner
          (Optimization.differentiableAt_toReal_of_isLegendre hTGL.1 hTGL.2 0 h0_mem) x,
        Optimization.erealBregmanDiv_eq_inner
          (Optimization.differentiableAt_toReal_of_isLegendre hTGL.1 hTGL.2 x hx) 0,
        hT_zero_val, hT_grad_zero, inner_zero_left, sub_zero, sub_zero, zero_sub, zero_sub,
        inner_neg_right] at hsymm
      linarith
    have hT_hom : IsERealPosHomOn 2 (interior {z : E | hT z ≠ ⊤}) hT :=
      converse_euler_posHom (by norm_num) (fun z _ ↦ hTGL.1.ne_bot z)
        (fun z hz ↦ Optimization.differentiableAt_toReal_of_isLegendre hTGL.1 hTGL.2 z hz)
        (TauCeti.convex_setOf_ne_top hTGL.1.convex_epigraph).interior heuler
    have hT_full := posHom_legendre_full_domain (by norm_num) hTGL.1 hTGL.2 hT_hom
    have hT_int_univ : interior {z : E | hT z ≠ ⊤} = Set.univ := by rw [hT_full.1, interior_univ]
    have hT_half (x : E) :
        (hT x).toReal = (1 / 2 : ℝ) * ⟪gradient (fun z ↦ (hT z).toReal) x, x⟫_ℝ := by
      linarith [heuler x (by rw [hT_int_univ]; trivial)]
    have hgrad_symm (x y : E) :
        ⟪gradient (fun z ↦ (hT z).toReal) x, y⟫_ℝ = ⟪gradient (fun z ↦ (hT z).toReal) y, x⟫_ℝ := by
      have hsymm := hdiv_symm x y (by rw [hT_int_univ]; trivial) (by rw [hT_int_univ]; trivial)
      rw [Optimization.erealBregmanDiv_eq_inner (hT_full.2.1 y) x,
        Optimization.erealBregmanDiv_eq_inner (hT_full.2.1 x) y, hT_half x, hT_half y,
        inner_sub_right, inner_sub_right] at hsymm
      linarith
    let G : E → E := gradient (fun z ↦ (hT z).toReal)
    have hG_add (x₁ x₂ : E) : G (x₁ + x₂) = G x₁ + G x₂ := by
      let y : E := G (x₁ + x₂) - (G x₁ + G x₂)
      have hy0 : ⟪y, y⟫_ℝ = 0 := by
        calc ⟪y, y⟫_ℝ
            = ⟪G (x₁ + x₂), y⟫_ℝ - ⟪G x₁, y⟫_ℝ - ⟪G x₂, y⟫_ℝ := by
              simp only [y, inner_sub_left, inner_add_left]; ring
          _ = ⟪G y, x₁ + x₂⟫_ℝ - ⟪G y, x₁⟫_ℝ - ⟪G y, x₂⟫_ℝ := by
              rw [hgrad_symm (x₁ + x₂) y, hgrad_symm x₁ y, hgrad_symm x₂ y]
          _ = 0 := by rw [inner_add_right]; ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hy0)
    have hG_smul (r : ℝ) (x : E) : G (r • x) = r • G x := by
      let y : E := G (r • x) - r • G x
      have hy0 : ⟪y, y⟫_ℝ = 0 := by
        calc ⟪y, y⟫_ℝ
            = ⟪G (r • x), y⟫_ℝ - r * ⟪G x, y⟫_ℝ := by
              simp only [y, inner_sub_left, real_inner_smul_left]
          _ = ⟪G y, r • x⟫_ℝ - r * ⟪G y, x⟫_ℝ := by
              rw [hgrad_symm (r • x) y, hgrad_symm x y]
          _ = 0 := by rw [real_inner_smul_right]; ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hy0)
    let Q : E →ₗ[ℝ] E := { toFun := G, map_add' := hG_add, map_smul' := hG_smul }
    have hQ_symm : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ := fun x y ↦
      (hgrad_symm x y).trans (real_inner_comm x (Q y))
    have hQ_pos : ∀ x ≠ 0, 0 < ⟪x, Q x⟫_ℝ := by
      intro x hx
      have hdiv_pos : 0 < erealBregmanDiv hT x 0 :=
        erealBregmanDiv_pos_of_isLegendre hTGL.1 hTGL.2
          (Set.eq_univ_iff_forall.mp hT_full.1 x) h0_mem hx
      rw [Optimization.erealBregmanDiv_eq_inner (hT_full.2.1 0) x, hT_zero_val, hT_grad_zero,
        inner_zero_left, sub_zero, sub_zero, hT_half x] at hdiv_pos
      change 0 < (1 / 2 : ℝ) * ⟪Q x, x⟫_ℝ at hdiv_pos
      rw [real_inner_comm]; linarith
    have h_eq (x : E) :
        h x = (((1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪g₀ - Q x₀, x⟫_ℝ +
          ((1 / 2 : ℝ) * ⟪x₀, Q x₀⟫_ℝ - ⟪g₀, x₀⟫_ℝ + c₀) : ℝ) : EReal) := by
      have hT_dom : hT (x - x₀) ≠ ⊤ := by
        change x - x₀ ∈ {z : E | hT z ≠ ⊤}; rw [hT_full.1]; trivial
      have hx_top : h x ≠ ⊤ := fun htop ↦ by
        apply hT_dom
        simp only [hT, h₁, sub_neg_eq_add, sub_add_cancel, htop]
        exact EReal.top_add_coe _
      have hx_eq : (h x).toReal = (hT (x - x₀)).toReal + ⟪g₀, x - x₀⟫_ℝ + c₀ := by
        have h1 := hT_toReal (x - x₀) (by rw [hT_int_univ]; trivial)
        rw [sub_add_cancel] at h1; linarith
      rw [← EReal.coe_toReal hx_top (hG.ne_bot x), hx_eq, hT_half (x - x₀),
        EReal.coe_eq_coe_iff]
      change (1 / 2 : ℝ) * ⟪Q (x - x₀), x - x₀⟫_ℝ + ⟪g₀, x - x₀⟫_ℝ + c₀ =
        (1 / 2 : ℝ) * ⟪x, Q x⟫_ℝ + ⟪g₀ - Q x₀, x⟫_ℝ +
          ((1 / 2 : ℝ) * ⟪x₀, Q x₀⟫_ℝ - ⟪g₀, x₀⟫_ℝ + c₀)
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right,
        inner_sub_left, real_inner_comm (Q x) x, real_inner_comm (Q x₀) x₀,
        (hQ_symm x x₀).trans (real_inner_comm (Q x₀) x)]
      ring
    exact ⟨Q, g₀ - Q x₀, (1 / 2 : ℝ) * ⟪x₀, Q x₀⟫_ℝ - ⟪g₀, x₀⟫_ℝ + c₀, hQ_symm, hQ_pos, h_eq⟩
  · rintro ⟨Q, b, c, hsymm, hpos, heq⟩
    let Qc : E →L[ℝ] E := { toLinearMap := Q, cont := Q.continuous_of_finiteDimensional }
    have hdom : {z : E | h z ≠ ⊤} = Set.univ :=
      eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, heq z]; exact EReal.coe_ne_top _
    have hint : interior {z : E | h z ≠ ⊤} = Set.univ := by rw [hdom, interior_univ]
    have htoReal (z : E) : (h z).toReal = (1 / 2 : ℝ) * ⟪z, Q z⟫_ℝ + ⟪b, z⟫_ℝ + c := by
      rw [heq z, EReal.toReal_coe]
    have hgrad (y : E) : HasGradientAt (fun z : E ↦ (h z).toReal) (Q y + b) y := by
      rw [show (fun z : E ↦ (h z).toReal) =
          fun z : E ↦ (1 / 2 : ℝ) * ⟪z, Qc z⟫_ℝ + ⟪b, z⟫_ℝ + c from funext htoReal,
        hasGradientAt_iff_hasFDerivAt]
      have hinner_eq : (fderivInnerCLM ℝ (y, Qc y)).comp
          ((ContinuousLinearMap.id ℝ E).prod Qc) =
          (2 : ℝ) • InnerProductSpace.toDual ℝ E (Q y) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
          InnerProductSpace.toDual_apply_apply, smul_eq_mul]
        change ⟪y, Q v⟫_ℝ + ⟪v, Q y⟫_ℝ = 2 * ⟪Q y, v⟫_ℝ
        rw [← hsymm y v, real_inner_comm v (Q y)]; ring
      have hinner : HasFDerivAt (fun z : E ↦ ⟪z, Qc z⟫_ℝ)
          ((2 : ℝ) • InnerProductSpace.toDual ℝ E (Q y)) y := by
        rw [← hinner_eq]; exact (hasFDerivAt_id y).inner ℝ Qc.hasFDerivAt
      have hhalf_eq : (1 / 2 : ℝ) • ((2 : ℝ) • InnerProductSpace.toDual ℝ E (Q y)) =
          InnerProductSpace.toDual ℝ E (Q y) := by
        ext v; simp
      have hhalf : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, Qc z⟫_ℝ)
          (InnerProductSpace.toDual ℝ E (Q y)) y := by
        rw [← hhalf_eq]; exact hinner.const_smul (1 / 2 : ℝ)
      have hsum_eq : InnerProductSpace.toDual ℝ E (Q y) + innerSL ℝ b =
          InnerProductSpace.toDual ℝ E (Q y + b) := by
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      rw [← hsum_eq]
      exact (hhalf.add (innerSL ℝ b).hasFDerivAt).add_const c
    have hdiv (x y : E) : erealBregmanDiv h x y = (1 / 2 : ℝ) * ⟪x - y, Q (x - y)⟫_ℝ := by
      rw [Optimization.erealBregmanDiv_eq_inner (hgrad y).differentiableAt x, (hgrad y).gradient]
      simp only [htoReal]
      have hqyx : ⟪Q y, x⟫_ℝ = ⟪y, Q x⟫_ℝ := hsymm y x
      have hqyy : ⟪Q y, y⟫_ℝ = ⟪y, Q y⟫_ℝ := real_inner_comm _ _
      have hcross : ⟪y, Q x⟫_ℝ = ⟪x, Q y⟫_ℝ := (real_inner_comm _ _).trans (hsymm x y)
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_add_left,
        inner_add_left, inner_sub_right, hqyx, hqyy, hcross]
      ring
    have hratio (x y : E) (hxy : x ≠ y) :
        erealBregmanDiv h x y / erealBregmanDiv h y x = 1 := by
      rw [hdiv x y, hdiv y x, show y - x = -(x - y) by abel, map_neg, inner_neg_left,
        inner_neg_right, neg_neg]
      exact div_self (mul_pos (by norm_num) (hpos (x - y) (sub_ne_zero.mpr hxy))).ne'
    have hset : {erealBregmanDiv h x y / erealBregmanDiv h y x |
        (x ∈ interior {z : E | h z ≠ ⊤}) (y ∈ interior {z : E | h z ≠ ⊤}) (_ : x ≠ y)} = {1} := by
      ext r; simp only [hint, mem_univ, true_and, mem_ofPred_eq, mem_singleton_iff]
      exact ⟨by rintro ⟨x, y, hxy, rfl⟩; exact hratio x y hxy,
        by rintro rfl; obtain ⟨x, y, hxy⟩ := exists_pair_ne E; exact ⟨x, y, hxy, hratio x y hxy⟩⟩
    rw [bregmanSymmetryCoeff_def, hset, csInf_singleton]

/-- **Proposition 3.6 (`prop::perfect_symmetry`, Euclidean `Matrix.PosDef` version)**: on
`EuclideanSpace ℝ (Fin n)` with `[NeZero n]`, a Legendre function `h ∈ Γ₀` satisfies
`bregmanSymmetryCoeff h = 1` if and only if there exist a positive-definite symmetric matrix `Q`,
`b`, and `c` such that `h(x) = (1/2) ⟪x, Q x⟫ + ⟪b, x⟫ + c`. -/
theorem perfect_symmetry_iff_posDef_quadratic {n : ℕ} [NeZero n]
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hG : InGamma0 h) (hL : IsLegendre h) :
    bregmanSymmetryCoeff h = 1 ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        Q.PosDef ∧
        ∀ x, h x =
          (((1 / 2 : ℝ) * ⟪x, WithLp.toLp 2 (Q *ᵥ x.ofLp)⟫_ℝ + ⟪b, x⟫_ℝ + c : ℝ) : EReal) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin n ↦ 0), WithLp.toLp 2 (fun _ : Fin n ↦ 1), fun h0 ↦
      one_ne_zero (congrFun (congrArg WithLp.ofLp h0) ⟨0, NeZero.pos n⟩).symm⟩⟩
  rw [perfect_symmetry_iff_quadratic_general hG hL]
  constructor
  · rintro ⟨L, b, c, hsymm, hpos, heq⟩
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (L (e j)) i
    have hx_decomp (x : EuclideanSpace ℝ (Fin n)) : x = ∑ j : Fin n, x j • e j := by
      ext i; simp [e, Pi.single_apply]
    have hL_eq (x : EuclideanSpace ℝ (Fin n)) : L x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := by
      ext i; nth_rw 1 [hx_decomp x]; rw [map_sum]
      simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hinner_single (j : Fin n) (v : EuclideanSpace ℝ (Fin n)) : ⟪e j, v⟫_ℝ = v j := by
      rw [PiLp.inner_apply]; simp [e, Pi.single_apply]
    have hQ_herm : Q.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext i j
      simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
      rw [← hinner_single j (L (e i)), real_inner_comm, hsymm (e i) (e j),
        hinner_single i (L (e j))]
    have hQ_posDef : Q.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hQ_herm, fun v hv ↦ ?_⟩
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
      have hx_ne : x ≠ 0 := fun h0 ↦ hv (by simpa [x] using congrArg WithLp.ofLp h0)
      have hdot : star v ⬝ᵥ Q *ᵥ v = ⟪x, L x⟫_ℝ := by
        rw [hL_eq x, PiLp.inner_apply]
        simp only [star_trivial, dotProduct, x, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hdot]; exact hpos x hx_ne
    exact ⟨Q, b, c, hQ_posDef, fun x ↦ by rw [heq x, hL_eq x]⟩
  · rintro ⟨Q, b, c, hQ, heq⟩
    let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q
    have hL_apply (x : EuclideanSpace ℝ (Fin n)) : L x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := by
      simp [L, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hsymm : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪L x, y⟫_ℝ = ⟪x, L y⟫_ℝ := by
      intro x y
      rw [hL_apply x, hL_apply y, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : Q i j = Q j i := by
        simpa [Matrix.conjTranspose_apply, star_trivial] using
          congrFun (congrFun hQ.isHermitian.eq j) i
      rw [hij]; ring
    have hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪x, L x⟫_ℝ := by
      intro x hx
      have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective _ h0)
      have hdot : ⟪x, L x⟫_ℝ = star x.ofLp ⬝ᵥ Q *ᵥ x.ofLp := by
        rw [hL_apply x, PiLp.inner_apply]
        simp only [star_trivial, dotProduct, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hdot]; exact hQ.dotProduct_mulVec_pos hx_ne
    exact ⟨L, b, c, hsymm, hpos, fun x ↦ by rw [heq x, hL_apply x]⟩

end PerfectSymmetry

/-! ### 6. Proposition 3.7 & Corollary 3.8: Sums of Positively Homogeneous Functions -/

section SummationPosHom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma le_of_limit_ratio_posHom {m : ℕ} {h : Fin m → E → EReal}
    {p : Fin m → ℝ} {H : E → EReal}
    (hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i)) (hH_G : InGamma0 H) (hH_L : IsLegendre H)
    (hdom_i : ∀ i, {x : E | h i x ≠ ⊤} = Set.univ)
    (hdiv_scale : ∀ i, ∀ {lam : ℝ}, 0 < lam → ∀ u v : E,
      erealBregmanDiv (h i) (lam • u) (lam • v) = lam ^ (p i) * erealBregmanDiv (h i) u v)
    (hint_H : interior {x : E | H x ≠ ⊤} = Set.univ)
    (hdiv_sum : ∀ u v : E, erealBregmanDiv H u v = ∑ i, erealBregmanDiv (h i) u v)
    [Nontrivial E] (k : Fin m) {l : Filter ℝ} [l.NeBot] (hl_pos : ∀ᶠ lam in l, 0 < lam)
    (hl_exp : ∀ i ∈ Finset.univ.erase k, Tendsto (fun lam : ℝ ↦ lam ^ (p i - p k)) l (𝓝 0)) :
    bregmanSymmetryCoeff H ≤ bregmanSymmetryCoeff (h k) := by
  rw [bregmanSymmetryCoeff_def]
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ :=
    exists_ne_mem_interior isOpen_interior (hh k).2.isEssentiallySmooth.nonempty_interior_effDom
  refine le_csInf ⟨_, x₁, hx₁, x₂, hx₂, hxne, rfl⟩ ?_
  rintro r ⟨x, _, y, _, hxy, rfl⟩
  have hden_ne : erealBregmanDiv (h k) y x ≠ 0 :=
    (erealBregmanDiv_pos_of_isLegendre (hh k).1 (hh k).2 (by rw [hdom_i k]; trivial)
      (by rw [hdom_i k, interior_univ]; trivial) hxy.symm).ne'
  have hbound : ∀ᶠ lam in l, bregmanSymmetryCoeff H ≤
      erealBregmanDiv H (lam • x) (lam • y) / erealBregmanDiv H (lam • y) (lam • x) :=
    hl_pos.mono fun lam hlam ↦ bregmanSymmetryCoeff_le_div hH_G hH_L (by rw [hint_H]; trivial)
      (by rw [hint_H]; trivial) (fun h0 ↦ hxy (smul_right_injective E hlam.ne' h0))
  have heq_ratio : (fun lam : ℝ ↦ erealBregmanDiv H (lam • x) (lam • y) /
        erealBregmanDiv H (lam • y) (lam • x)) =ᶠ[l]
      fun lam : ℝ ↦ (erealBregmanDiv (h k) x y +
        ∑ i ∈ Finset.univ.erase k, lam ^ (p i - p k) * erealBregmanDiv (h i) x y) /
      (erealBregmanDiv (h k) y x +
        ∑ i ∈ Finset.univ.erase k, lam ^ (p i - p k) * erealBregmanDiv (h i) y x) := by
    refine hl_pos.mono fun lam hlam ↦ ?_
    dsimp only
    have hpk : lam ^ p k ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    rw [hdiv_sum, hdiv_sum]
    simp_rw [hdiv_scale _ hlam]
    have hfac (u v : E) : (∑ i : Fin m, lam ^ p i * erealBregmanDiv (h i) u v) =
        lam ^ p k * (erealBregmanDiv (h k) u v +
          ∑ i ∈ Finset.univ.erase k, lam ^ (p i - p k) * erealBregmanDiv (h i) u v) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← Real.rpow_add hlam, add_sub_cancel]
    rw [hfac x y, hfac y x, mul_div_mul_left _ _ hpk]
  have hnum : Tendsto (fun lam : ℝ ↦ erealBregmanDiv (h k) x y +
      ∑ i ∈ Finset.univ.erase k, lam ^ (p i - p k) * erealBregmanDiv (h i) x y)
      l (𝓝 (erealBregmanDiv (h k) x y)) := by
    simpa only [zero_mul, Finset.sum_const_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_finsetSum _ fun i hi ↦ (hl_exp i hi).mul tendsto_const_nhds)
  have hden : Tendsto (fun lam : ℝ ↦ erealBregmanDiv (h k) y x +
      ∑ i ∈ Finset.univ.erase k, lam ^ (p i - p k) * erealBregmanDiv (h i) y x)
      l (𝓝 (erealBregmanDiv (h k) y x)) := by
    simpa only [zero_mul, Finset.sum_const_zero, add_zero] using tendsto_const_nhds.add
      (tendsto_finsetSum _ fun i hi ↦ (hl_exp i hi).mul tendsto_const_nhds)
  exact ge_of_tendsto ((hnum.div hden hden_ne).congr' heq_ratio.symm) hbound

/-- Helper for **Proposition 3.7** and **Corollary 3.8**: if a finite family of Legendre
functions `h i` is positively homogeneous of degrees `p i > 1` with a unique strictly smallest
degree at `i₀` and a unique strictly largest degree at `i₁`, then `H := ∑ i, h i` is Legendre in
`Γ₀(E)` and `min_i α(h_i) ≤ α(H) ≤ min(α(h_{i₀}), α(h_{i₁}))`. -/
theorem sum_posHom_symmetry_bounds_of_strict_ends {m : ℕ} [NeZero m]
    {h : Fin m → E → EReal} {p : Fin m → ℝ} {i₀ i₁ : Fin m}
    (hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i)) (hp : ∀ i, 1 < p i)
    (hhom : ∀ i, IsERealPosHomOn (p i) (interior {x : E | h i x ≠ ⊤}) (h i))
    (hmin : ∀ i, i ≠ i₀ → p i₀ < p i) (hmax : ∀ i, i ≠ i₁ → p i < p i₁) :
    (InGamma0 (fun x ↦ ∑ i, h i x) ∧ IsLegendre (fun x ↦ ∑ i, h i x)) ∧
      bregmanSymmetryCoeff (fun x ↦ ∑ i, h i x) ∈
        Icc (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ bregmanSymmetryCoeff (h i)))
          (min (bregmanSymmetryCoeff (h i₀)) (bregmanSymmetryCoeff (h i₁))) := by
  let H : E → EReal := fun x ↦ ∑ i, h i x
  have hfull : ∀ i, {x : E | h i x ≠ ⊤} = Set.univ ∧
      Differentiable ℝ (fun z ↦ (h i z).toReal) ∧
      IsERealPosHomOn (p i) Set.univ (h i) ∧
      IsPosHomOn (p i - 1) Set.univ (gradient (fun z ↦ (h i z).toReal)) ∧
      IsPosHomOn (p i) Set.univ (fun z : E × E ↦ erealBregmanDiv (h i) z.1 z.2) :=
    fun i ↦ posHom_legendre_full_domain (hp i) (hh i).1 (hh i).2 (hhom i)
  have hint_i (i : Fin m) : interior {x : E | h i x ≠ ⊤} = Set.univ := by
    rw [(hfull i).1, interior_univ]
  have hinter : (⋂ i, interior {x : E | h i x ≠ ⊤}).Nonempty :=
    ⟨0, mem_iInter.mpr fun i ↦ by rw [hint_i i]; trivial⟩
  have hlow := general_symmetry_lower_bound hh hinter
  refine ⟨hlow.1, hlow.2.1, ?_⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [Optimization.bregmanSymmetryCoeff_of_subsingleton]
  · have hH_G : InGamma0 H := hlow.1.1
    have hH_L : IsLegendre H := hlow.1.2
    have hint_H : interior {x : E | H x ≠ ⊤} = Set.univ := by
      have hdom_H : {x : E | H x ≠ ⊤} = Set.univ := by
        ext x; simp only [H, mem_ofPred_eq, mem_univ, iff_true]
        exact Finset.sum_induction (fun i ↦ h i x) (· ≠ ⊤)
          (fun _ _ h₁ h₂ ↦ EReal.add_ne_top h₁ h₂) (EReal.coe_ne_top 0)
          (fun i _ ↦ Set.eq_univ_iff_forall.mp (hfull i).1 x)
      rw [hdom_H, interior_univ]
    have hdiv_sum (u v : E) :
        erealBregmanDiv H u v = ∑ i, erealBregmanDiv (h i) u v :=
      erealBregmanDiv_finset_sum hh (by rw [hint_H]; trivial) (by rw [hint_H]; trivial)
    have hdiv_scale (i : Fin m) {lam : ℝ} (hlam : 0 < lam) (u v : E) :
        erealBregmanDiv (h i) (lam • u) (lam • v) = lam ^ (p i) * erealBregmanDiv (h i) u v :=
      (isPosHomOn_iff.mp (hfull i).2.2.2.2) hlam (mem_univ (u, v)) (mem_univ _)
    have hle_i₀ : bregmanSymmetryCoeff H ≤ bregmanSymmetryCoeff (h i₀) := by
      refine le_of_limit_ratio_posHom hh hH_G hH_L (fun i ↦ (hfull i).1) hdiv_scale hint_H
        hdiv_sum i₀ (l := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin fun i hi ↦ ?_
      have hpos_exp : 0 < p i - p i₀ := sub_pos.mpr (hmin i (Finset.ne_of_mem_erase hi))
      have hpow : Tendsto (fun lam : ℝ ↦ lam ^ (p i - p i₀)) (𝓝[>] (0 : ℝ))
          (𝓝 ((0 : ℝ) ^ (p i - p i₀))) :=
        ((continuous_id.rpow_const (p := p i - p i₀) fun _ ↦ Or.inr hpos_exp.le
          ).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow hpos_exp.ne'] at hpow
    have hle_i₁ : bregmanSymmetryCoeff H ≤ bregmanSymmetryCoeff (h i₁) := by
      refine le_of_limit_ratio_posHom hh hH_G hH_L (fun i ↦ (hfull i).1) hdiv_scale hint_H
        hdiv_sum i₁ (l := atTop) (eventually_atTop.mpr ⟨1, fun _ h ↦ zero_lt_one.trans_le h⟩)
        fun i hi ↦ ?_
      have hneg_exp : 0 < -(p i - p i₁) :=
        neg_pos.mpr (sub_neg.mpr (hmax i (Finset.ne_of_mem_erase hi)))
      have hinv : Tendsto (fun lam : ℝ ↦ (lam ^ (-(p i - p i₁)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hneg_exp)
      refine Tendsto.congr' (eventually_atTop.mpr ⟨0, fun lam hlam ↦ ?_⟩) hinv
      rw [← Real.rpow_neg hlam, neg_neg]
    exact le_min hle_i₀ hle_i₁

/-- **Proposition 3.7 (`Summation of Positively Hom`)**: for `m ≥ 2` Legendre functions
`h i ∈ Γ₀(E)` positively homogeneous of degrees `p i > 1` satisfying
`p 0 < p 1 ≤ ... ≤ p (m - 2) < p (m - 1)`, the sum `H x := ∑ i, h i x` is Legendre in `Γ₀(E)`
and satisfies `min_i α(h_i) ≤ α(H) ≤ min(α(h_0), α(h_{m-1}))`. -/
theorem sum_posHom_symmetry_bounds {m : ℕ} (hm : 2 ≤ m)
    {h : Fin m → E → EReal} {p : Fin m → ℝ}
    (hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i)) (hp : ∀ i, 1 < p i)
    (hhom : ∀ i, IsERealPosHomOn (p i) (interior {x : E | h i x ≠ ⊤}) (h i))
    (hmono : Monotone p) (hlow : p ⟨0, by omega⟩ < p ⟨1, by omega⟩)
    (hhigh : p ⟨m - 2, by omega⟩ < p ⟨m - 1, by omega⟩) :
    (InGamma0 (fun x ↦ ∑ i, h i x) ∧ IsLegendre (fun x ↦ ∑ i, h i x)) ∧
      bregmanSymmetryCoeff (fun x ↦ ∑ i, h i x) ∈
        Icc (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun i ↦ bregmanSymmetryCoeff (h i)))
          (min (bregmanSymmetryCoeff (h ⟨0, by omega⟩))
            (bregmanSymmetryCoeff (h ⟨m - 1, by omega⟩))) := by
  have : NeZero m := ⟨by omega⟩
  refine sum_posHom_symmetry_bounds_of_strict_ends hh hp hhom ?_ ?_
  · intro i hi
    have hi1 : (⟨1, by omega⟩ : Fin m) ≤ i := Fin.mk_le_mk.mpr <| by
      have : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0); omega
    exact hlow.trans_le (hmono hi1)
  · intro i hi
    have hi2 : i ≤ (⟨m - 2, by omega⟩ : Fin m) := Fin.mk_le_mk.mpr <| by
      have : i.1 ≠ m - 1 := fun hm1 ↦ hi (Fin.ext hm1); omega
    exact (hmono hi2).trans_lt hhigh

/-- **Corollary 3.8 (`cor::2 functions`)**: if `h₁, h₂ ∈ Γ₀(E)` are Legendre and positively
homogeneous of distinct degrees `p₁, p₂ > 1` on `interior (dom h_i)`, then `h₁ + h₂` is Legendre
in `Γ₀(E)` and `α(h₁ + h₂) = min(α(h₁), α(h₂))`. -/
theorem sum_two_posHom_symmetry {h₁ h₂ : E → EReal} {p₁ p₂ : ℝ}
    (hh₁ : InGamma0 h₁ ∧ IsLegendre h₁) (hh₂ : InGamma0 h₂ ∧ IsLegendre h₂)
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂)
    (hhom₁ : IsERealPosHomOn p₁ (interior {x : E | h₁ x ≠ ⊤}) h₁)
    (hhom₂ : IsERealPosHomOn p₂ (interior {x : E | h₂ x ≠ ⊤}) h₂) (hne : p₁ ≠ p₂) :
    (InGamma0 (h₁ + h₂) ∧ IsLegendre (h₁ + h₂)) ∧
      bregmanSymmetryCoeff (fun x ↦ h₁ x + h₂ x) =
        min (bregmanSymmetryCoeff h₁) (bregmanSymmetryCoeff h₂) := by
  let h : Fin 2 → E → EReal := ![h₁, h₂]
  let p : Fin 2 → ℝ := ![p₁, p₂]
  have hh : ∀ i, InGamma0 (h i) ∧ IsLegendre (h i) := Fin.forall_fin_two.mpr ⟨hh₁, hh₂⟩
  have hp : ∀ i, 1 < p i := Fin.forall_fin_two.mpr ⟨hp₁, hp₂⟩
  have hhom : ∀ i, IsERealPosHomOn (p i) (interior {x : E | h i x ≠ ⊤}) (h i) :=
    Fin.forall_fin_two.mpr ⟨hhom₁, hhom₂⟩
  have hsum_eq : (fun x ↦ ∑ i : Fin 2, h i x) = fun x ↦ h₁ x + h₂ x :=
    funext fun x ↦ Fin.sum_univ_two fun i ↦ h i x
  have hinf_eq :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ bregmanSymmetryCoeff (h i)) =
        min (bregmanSymmetryCoeff h₁) (bregmanSymmetryCoeff h₂) :=
    le_antisymm
      (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1)))
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ match i with
        | ⟨0, _⟩ => min_le_left _ _ | ⟨1, _⟩ => min_le_right _ _ | ⟨_ + 2, hk⟩ => by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hres := sum_posHom_symmetry_bounds_of_strict_ends (i₀ := 0) (i₁ := 1) hh hp hhom
      (Fin.forall_fin_two.mpr ⟨fun h0 ↦ absurd rfl h0, fun _ ↦ hlt⟩)
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ hlt, fun h0 ↦ absurd rfl h0⟩)
    rw [hsum_eq, hinf_eq] at hres
    refine ⟨hres.1, le_antisymm ?_ hres.2.1⟩
    simpa [h] using hres.2.2
  · have hres := sum_posHom_symmetry_bounds_of_strict_ends (i₀ := 1) (i₁ := 0) hh hp hhom
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ hgt, fun h0 ↦ absurd rfl h0⟩)
      (Fin.forall_fin_two.mpr ⟨fun h0 ↦ absurd rfl h0, fun _ ↦ hgt⟩)
    rw [hsum_eq, hinf_eq] at hres
    refine ⟨hres.1, le_antisymm ?_ hres.2.1⟩
    simpa [h, min_comm] using hres.2.2

end SummationPosHom

/-! ### 7. Remark 3.9: Necessity of Strict Degree Separation (`piecewiseQuad`) -/

section RemarkPiecewiseQuad

/-- **Remark 3.9 (Legendre and 2-homogeneity of `piecewiseQuad a b`)**: for `a > 0` and `b > 0`,
`piecewiseQuad a b ∈ Γ₀(ℝ)` is Legendre and globally positively homogeneous of degree `2`. -/
theorem inGamma0_and_isLegendre_piecewiseQuad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (InGamma0 (piecewiseQuad a b) ∧ IsLegendre (piecewiseQuad a b)) ∧
      IsERealPosHomOn 2 Set.univ (piecewiseQuad a b) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ (piecewiseQuad a b z).toReal)
      (if 0 ≤ x then 2 * a * x else 2 * b * x) x :=
    hasDerivAt_piecewiseQuad_toReal a b
  have hstrict_deriv : StrictMono (fun x : ℝ ↦ if 0 ≤ x then 2 * a * x else 2 * b * x) := by
    intro x y hxy; dsimp only
    rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
    · simp only [not_le.mpr hx, not_le.mpr hy, ↓reduceIte]; nlinarith
    · simp only [not_le.mpr hx, hy, ↓reduceIte]; nlinarith
    · linarith
    · simp only [hx, hy, ↓reduceIte]; nlinarith
  have hstrict : StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ (piecewiseQuad a b z).toReal) := by
    rw [strictConvexOn_iff_fderiv_strictMono_of_hasFDerivWithinAt convex_univ
      (fun z _ ↦ (hderiv z).hasFDerivAt.hasFDerivWithinAt)]
    intro x _ y _ hxy
    simp only [sub_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hxy with hlt | hgt <;>
      [have := hstrict_deriv hlt; have := hstrict_deriv hgt] <;> nlinarith
  have hcoe (z : ℝ) : piecewiseQuad a b z = ((piecewiseQuad a b z).toReal : EReal) := by
    rw [piecewiseQuad_apply, EReal.toReal_coe]
  have hcont : Continuous (fun z : ℝ ↦ (piecewiseQuad a b z).toReal) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hderiv z).continuousAt
  have hG : InGamma0 (piecewiseQuad a b) :=
    ⟨⟨fun z ↦ hcoe z ▸ EReal.coe_ne_bot _, 0, hcoe 0 ▸ EReal.coe_ne_top _⟩,
      (show piecewiseQuad a b = Real.toEReal ∘ fun z ↦ (piecewiseQuad a b z).toReal from
        funext hcoe) ▸ (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, by
      convert hstrict.convexOn.convex_epigraph using 1; ext ⟨z, r⟩
      simp only [mem_ofPred_eq, mem_univ, true_and]; rw [← EReal.coe_le_coe_iff, ← hcoe z]⟩
  have hdom : {z : ℝ | piecewiseQuad a b z ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, hcoe z]; exact EReal.coe_ne_top _
  have hL : IsLegendre (piecewiseQuad a b) :=
    (inGamma0_and_isLegendre_iff.mpr ⟨hG, ⟨by rw [hdom, interior_univ]; exact ⟨0, mem_univ 0⟩,
      fun z _ ↦ (hderiv z).differentiableAt, fun z hz ↦
        absurd (by rwa [hdom, interior_univ, frontier_univ] at hz) (notMem_empty z)⟩,
      by simpa [hdom] using hstrict⟩).2
  have hhom : IsERealPosHomOn 2 Set.univ (piecewiseQuad a b) := by
    rw [isERealPosHomOn_iff]
    intro lam hlam x _ _
    simp only [piecewiseQuad_apply, smul_eq_mul, Real.rpow_two, ← EReal.coe_mul,
      EReal.coe_eq_coe_iff]
    by_cases hx : 0 ≤ x
    · simp only [mul_nonneg hlam.le hx, hx, ↓reduceIte]; ring
    · have hnot : ¬ 0 ≤ lam * x := fun h0 ↦ hx (nonneg_of_mul_nonneg_right h0 hlam)
      simp only [hnot, hx, ↓reduceIte]; ring
  exact ⟨⟨hG, hL⟩, hhom⟩

/-- **Remark 3.9 (`eq::alpha h_ab`)**: exact symmetry coefficient of `piecewiseQuad a b` for
`a > 0` and `b > 0`:
`α(h_{a,b}) = min ((1 + √(a/b)) / (1 + √(b/a))) ((1 + √(b/a)) / (1 + √(a/b)))`. -/
theorem bregmanSymmetryCoeff_piecewiseQuad_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bregmanSymmetryCoeff (piecewiseQuad a b) =
      min ((1 + Real.sqrt (a / b)) / (1 + Real.sqrt (b / a)))
        ((1 + Real.sqrt (b / a)) / (1 + Real.sqrt (a / b))) := by
  let k : ℝ := Real.sqrt (a / b)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos ha hb)
  have hk_sq : k ^ 2 = a / b := Real.sq_sqrt (div_pos ha hb).le
  have ha_eq : a = k ^ 2 * b := by rw [hk_sq, div_mul_cancel₀ _ hb.ne']
  have hsqrt_ba : Real.sqrt (b / a) = k⁻¹ := by
    dsimp only [k]; rw [← inv_div a b, Real.sqrt_inv]
  have hfrac1 : (1 + Real.sqrt (a / b)) / (1 + Real.sqrt (b / a)) = k := by
    rw [hsqrt_ba]; change (1 + k) / (1 + k⁻¹) = k; field_simp [hk_pos.ne']; ring
  have hfrac2 : (1 + Real.sqrt (b / a)) / (1 + Real.sqrt (a / b)) = k⁻¹ := by
    rw [hsqrt_ba]; change (1 + k⁻¹) / (1 + k) = k⁻¹; field_simp [hk_pos.ne']; ring
  rw [hfrac1, hfrac2]
  have hdom : {z : ℝ | piecewiseQuad a b z ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun z ↦ by rw [mem_ofPred_eq, piecewiseQuad_apply]; exact EReal.coe_ne_top _
  have hint : interior {z : ℝ | piecewiseQuad a b z ≠ ⊤} = Set.univ := by rw [hdom, interior_univ]
  have hdiv_formula (x y : ℝ) :
      erealBregmanDiv (piecewiseQuad a b) x y =
        (if 0 ≤ x then a * x ^ 2 else b * x ^ 2) -
          (if 0 ≤ y then a * y ^ 2 else b * y ^ 2) -
          (if 0 ≤ y then 2 * a * y else 2 * b * y) * (x - y) := by
    have hd := hasDerivAt_piecewiseQuad_toReal a b y
    rw [Optimization.erealBregmanDiv_eq_inner hd.differentiableAt x]
    have hgrad : gradient (fun z : ℝ ↦ (piecewiseQuad a b z).toReal) y =
        (if 0 ≤ y then 2 * a * y else 2 * b * y) := by
      have h1 : HasGradientAt (fun z : ℝ ↦ (piecewiseQuad a b z).toReal)
          (if 0 ≤ y then 2 * a * y else 2 * b * y) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hd.hasFDerivAt using 1; ext; simp [smul_eq_mul, mul_comm]
      exact h1.gradient
    rw [hgrad]
    simp [piecewiseQuad_apply, mul_comm (x - y)]
  have hGL := (inGamma0_and_isLegendre_piecewiseQuad ha hb).1
  have hk_inv_le (hk1 : 1 ≤ k) : k⁻¹ ≤ k := (inv_le_one_of_one_le₀ hk1).trans hk1
  have hk_le_inv (hk1 : k ≤ 1) : k ≤ k⁻¹ := by
    calc k = k * k * k⁻¹ := by field_simp [hk_pos.ne']
      _ ≤ 1 * k⁻¹ := mul_le_mul_of_nonneg_right (by nlinarith) (inv_pos.mpr hk_pos).le
      _ = k⁻¹ := one_mul _
  have hmin_le : min k k⁻¹ ≤ 1 := by
    rcases le_total k 1 with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ h)
  have hle : min k k⁻¹ ≤ bregmanSymmetryCoeff (piecewiseQuad a b) := by
    rw [bregmanSymmetryCoeff_def]
    refine le_csInf ⟨_, 1, by rw [hint]; trivial, 0, by rw [hint]; trivial, one_ne_zero, rfl⟩ ?_
    rintro r ⟨x, _, y, _, hxy, rfl⟩
    have hyx_pos : 0 < erealBregmanDiv (piecewiseQuad a b) y x :=
      erealBregmanDiv_pos_of_isLegendre hGL.1 hGL.2 (by rw [hdom]; trivial)
        (by rw [hint]; trivial) hxy.symm
    rw [le_div_iff₀ hyx_pos, hdiv_formula x y, hdiv_formula y x, ha_eq]
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · simp only [hx, hy, ↓reduceIte]
      have hp : 0 ≤ k ^ 2 * b * (y - x) ^ 2 :=
        mul_nonneg (mul_nonneg (sq_nonneg k) hb.le) (sq_nonneg _)
      have hnonneg :
          0 ≤ k ^ 2 * b * x ^ 2 - k ^ 2 * b * y ^ 2 - 2 * (k ^ 2 * b) * y * (x - y) := by
        linarith [show k ^ 2 * b * x ^ 2 - k ^ 2 * b * y ^ 2 - 2 * (k ^ 2 * b) * y * (x - y) =
          k ^ 2 * b * (y - x) ^ 2 by ring]
      have hsame : k ^ 2 * b * x ^ 2 - k ^ 2 * b * y ^ 2 - 2 * (k ^ 2 * b) * y * (x - y) =
          k ^ 2 * b * y ^ 2 - k ^ 2 * b * x ^ 2 - 2 * (k ^ 2 * b) * x * (y - x) := by ring
      rw [← hsame]; exact mul_le_of_le_one_left hnonneg hmin_le
    · simp only [hx, not_le.mpr hy, ↓reduceIte]
      rcases le_total 1 k with hk1 | hk1
      · rw [min_eq_right (hk_inv_le hk1), inv_mul_le_iff₀ hk_pos]
        have hsq : 0 ≤ b * (k - 1) * (y + k * x) ^ 2 :=
          mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hk1)) (sq_nonneg _)
        linarith
      · rw [min_eq_left (hk_le_inv hk1)]
        have hpos_den : 0 ≤ b * y ^ 2 - k ^ 2 * b * x ^ 2 - 2 * (k ^ 2 * b) * x * (y - x) := by
          have hprod : 0 ≤ k ^ 2 * x * (-y) :=
            mul_nonneg (mul_nonneg (sq_nonneg k) hx) (neg_pos.mpr hy).le
          have hnonneg : 0 ≤ b * (k ^ 2 * x ^ 2 + y ^ 2 + 2 * k ^ 2 * x * (-y)) :=
            mul_nonneg hb.le (by nlinarith [sq_nonneg y, sq_nonneg (k * x), hprod])
          linarith [show b * y ^ 2 - k ^ 2 * b * x ^ 2 - 2 * (k ^ 2 * b) * x * (y - x) =
            b * (k ^ 2 * x ^ 2 + y ^ 2 + 2 * k ^ 2 * x * (-y)) by ring]
        have hdiff_ge : b * y ^ 2 - k ^ 2 * b * x ^ 2 - 2 * (k ^ 2 * b) * x * (y - x) ≤
            k ^ 2 * b * x ^ 2 - b * y ^ 2 - 2 * b * y * (x - y) := by
          have hnonneg : 0 ≤ 2 * b * (1 - k ^ 2) * (-y) * x :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
              (sub_nonneg.mpr (by nlinarith : k ^ 2 ≤ 1))) (neg_pos.mpr hy).le) hx
          linarith [show (k ^ 2 * b * x ^ 2 - b * y ^ 2 - 2 * b * y * (x - y)) -
              (b * y ^ 2 - k ^ 2 * b * x ^ 2 - 2 * (k ^ 2 * b) * x * (y - x)) =
              2 * b * (1 - k ^ 2) * (-y) * x by ring]
        exact (mul_le_of_le_one_left hpos_den hk1).trans hdiff_ge
    · simp only [not_le.mpr hx, hy, ↓reduceIte]
      rcases le_total 1 k with hk1 | hk1
      · rw [min_eq_right (hk_inv_le hk1)]
        have hpos_den : 0 ≤ k ^ 2 * b * y ^ 2 - b * x ^ 2 - 2 * b * x * (y - x) := by
          have hprod : 0 ≤ (-x) * y := mul_nonneg (neg_pos.mpr hx).le hy
          have hnonneg : 0 ≤ b * (k ^ 2 * y ^ 2 + x ^ 2 + 2 * (-x) * y) :=
            mul_nonneg hb.le (by nlinarith [sq_nonneg x, sq_nonneg (k * y), hprod])
          linarith [show k ^ 2 * b * y ^ 2 - b * x ^ 2 - 2 * b * x * (y - x) =
            b * (k ^ 2 * y ^ 2 + x ^ 2 + 2 * (-x) * y) by ring]
        have hdiff_ge : k ^ 2 * b * y ^ 2 - b * x ^ 2 - 2 * b * x * (y - x) ≤
            b * x ^ 2 - k ^ 2 * b * y ^ 2 - 2 * (k ^ 2 * b) * y * (x - y) := by
          have hnonneg : 0 ≤ 2 * b * (k ^ 2 - 1) * (-x) * y :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
              (sub_nonneg.mpr (by nlinarith : 1 ≤ k ^ 2))) (neg_pos.mpr hx).le) hy
          linarith [show (b * x ^ 2 - k ^ 2 * b * y ^ 2 - 2 * (k ^ 2 * b) * y * (x - y)) -
              (k ^ 2 * b * y ^ 2 - b * x ^ 2 - 2 * b * x * (y - x)) =
              2 * b * (k ^ 2 - 1) * (-x) * y by ring]
        exact (mul_le_of_le_one_left hpos_den (inv_le_one_of_one_le₀ hk1)).trans hdiff_ge
      · rw [min_eq_left (hk_le_inv hk1)]
        have hsq : 0 ≤ b * (1 - k) * (x + k * y) ^ 2 :=
          mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hk1)) (sq_nonneg _)
        linarith
    · simp only [not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
      have hp : 0 ≤ b * (y - x) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
      have hnonneg : 0 ≤ b * x ^ 2 - b * y ^ 2 - 2 * b * y * (x - y) := by
        linarith [show b * x ^ 2 - b * y ^ 2 - 2 * b * y * (x - y) = b * (y - x) ^ 2 by ring]
      have hsame : b * x ^ 2 - b * y ^ 2 - 2 * b * y * (x - y) =
          b * y ^ 2 - b * x ^ 2 - 2 * b * x * (y - x) := by ring
      rw [← hsame]; exact mul_le_of_le_one_left hnonneg hmin_le
  have hge : bregmanSymmetryCoeff (piecewiseQuad a b) ≤ min k k⁻¹ := by
    rw [bregmanSymmetryCoeff_def]
    have hnn (u v : ℝ) : 0 ≤ erealBregmanDiv (piecewiseQuad a b) u v :=
      Optimization.erealBregmanDiv_nonneg_of_isLegendre hGL.1 hGL.2
        (by rw [hdom]; trivial) (by rw [hint]; trivial)
    have hbdd : BddBelow {erealBregmanDiv (piecewiseQuad a b) x y /
        erealBregmanDiv (piecewiseQuad a b) y x |
        (x ∈ interior {z : ℝ | piecewiseQuad a b z ≠ ⊤})
        (y ∈ interior {z : ℝ | piecewiseQuad a b z ≠ ⊤}) (_ : x ≠ y)} :=
      ⟨0, by rintro r ⟨x, _, y, _, _, rfl⟩; exact div_nonneg (hnn x y) (hnn y x)⟩
    have hnum1 : k ^ 2 * b * 1 ^ 2 - b * (-k) ^ 2 - 2 * b * (-k) * (1 - -k) =
        2 * b * k * (1 + k) := by ring
    have hden1 : b * (-k) ^ 2 - k ^ 2 * b * 1 ^ 2 - 2 * (k ^ 2 * b) * 1 * (-k - 1) =
        2 * b * k ^ 2 * (1 + k) := by ring
    rcases le_total 1 k with hk1 | hk1
    · rw [min_eq_right (hk_inv_le hk1)]
      refine (csInf_le hbdd ⟨1, by rw [hint]; trivial, -k, by rw [hint]; trivial, by linarith, rfl⟩
        ).trans_eq ?_
      rw [hdiv_formula 1 (-k), hdiv_formula (-k) 1, ha_eq]
      simp only [zero_le_one, ↓reduceIte, not_le.mpr (neg_lt_zero.mpr hk_pos)]
      rw [hnum1, hden1]; field_simp [hb.ne', hk_pos.ne', (by linarith : 1 + k ≠ 0)]
    · rw [min_eq_left (hk_le_inv hk1)]
      refine (csInf_le hbdd ⟨-k, by rw [hint]; trivial, 1, by rw [hint]; trivial, by linarith, rfl⟩
        ).trans_eq ?_
      rw [hdiv_formula (-k) 1, hdiv_formula 1 (-k), ha_eq]
      simp only [zero_le_one, ↓reduceIte, not_le.mpr (neg_lt_zero.mpr hk_pos)]
      rw [hden1, hnum1]; field_simp [hb.ne', hk_pos.ne', (by linarith : 1 + k ≠ 0)]
  exact le_antisymm hge hle

/-- **Remark 3.9 (`rem::necessity of strict degrees`)**: for `a > 0`, `b > 0`, and `a ≠ b`,
`h_{a,b}` and `h_{b,a}` are both positively homogeneous of degree `2`, yet their sum has
symmetry coefficient `1 > min(α(h_{a,b}), α(h_{b,a}))`, showing that strict inequality of
degrees in Corollary 3.8 cannot be dropped. -/
theorem remark_necessity_of_strict_degrees {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    bregmanSymmetryCoeff (fun x ↦ piecewiseQuad a b x + piecewiseQuad b a x) = 1 ∧
      bregmanSymmetryCoeff (fun x ↦ piecewiseQuad a b x + piecewiseQuad b a x) >
        min (bregmanSymmetryCoeff (piecewiseQuad a b))
          (bregmanSymmetryCoeff (piecewiseQuad b a)) := by
  have hsum_eq : (fun x ↦ piecewiseQuad a b x + piecewiseQuad b a x) =
      fun x : ℝ ↦ ((2 * (a + b) : ℝ) : EReal) * ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    funext x
    simp only [piecewiseQuad_apply, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff,
      Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  have halpha_sum :
      bregmanSymmetryCoeff (fun x ↦ piecewiseQuad a b x + piecewiseQuad b a x) = 1 := by
    rw [hsum_eq, bregmanSymmetryCoeff_smul_pos (by positivity),
      Optimization.bregmanSymmetryCoeff_halfNormSq]
  have hcoeff_ab := bregmanSymmetryCoeff_piecewiseQuad_eq ha hb
  let k : ℝ := Real.sqrt (a / b)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos ha hb)
  have hk_ne : k ≠ 1 := by
    intro hk1
    have hsq : a / b = 1 := by
      have := congrArg (· ^ 2) hk1
      rwa [Real.sq_sqrt (div_pos ha hb).le, one_pow] at this
    exact hab (div_eq_one_iff_eq hb.ne' |>.mp hsq)
  have hlt_one : bregmanSymmetryCoeff (piecewiseQuad a b) < 1 := by
    rw [hcoeff_ab]
    have hsqrt_ba : Real.sqrt (b / a) = k⁻¹ := by
      dsimp only [k]; rw [← inv_div a b, Real.sqrt_inv]
    rw [hsqrt_ba,
      show (1 + k) / (1 + k⁻¹) = k by field_simp [hk_pos.ne']; ring,
      show (1 + k⁻¹) / (1 + k) = k⁻¹ by field_simp [hk_pos.ne']; ring]
    rcases lt_or_gt_of_ne hk_ne with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt ((inv_lt_one_iff₀).mpr (Or.inr h))
  refine ⟨halpha_sum, ?_⟩
  rw [halpha_sum]
  exact (min_le_left _ _).trans_lt hlt_one

end RemarkPiecewiseQuad

end Papers.arxiv_2504_18296
