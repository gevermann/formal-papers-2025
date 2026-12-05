module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09139.MultiplierBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Optimal Recovery of Weighted Multiplier Operators and Extremal Duality

This module proves the upper bound for linear multiplier recovery methods, constructs the
explicit Borel-measurable canonical optimal multiplier family `optimalMultiplierWitness`, and
establishes the main optimal recovery theorem and primal-dual extremal operator-norm identities
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_09139.methodError_linearWeightMethod_le`: upper bound
  $e(\Lambda_0, W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta}), \delta, \Phi) \le e^{-S(\alpha^0)}$
  for linear multiplier methods satisfying `IsMultiplierConsistency` and `IsMultiplierBound`.
* `Papers.arxiv_2504_09139.optimalMultiplierWitness`,
  `Papers.arxiv_2504_09139.measurable_optimalMultiplierWitness`,
  `Papers.arxiv_2504_09139.isMultiplierConsistency_optimalMultiplierWitness`, and
  `Papers.arxiv_2504_09139.isMultiplierBound_optimalMultiplierWitness`: canonical
  Borel-measurable optimal multiplier family on the active simplex.
* `Papers.arxiv_2504_09139.optimalError_weightedClass_eq`,
  `Papers.arxiv_2504_09139.isOptimalMethod_linearWeightMethod`,
  `Papers.arxiv_2504_09139.exists_optimal_multiplier_family`, and
  `Papers.arxiv_2504_09139.isOptimalMethod_zero_of_activeObsIndices_empty`: optimal recovery error
  and optimality of linear multiplier methods and the zero method.
* `Papers.arxiv_2504_09139.supTargetNorm_weightOp_eq_exp_neg_upperEnvelope`,
  `Papers.arxiv_2504_09139.iSup_weightedClass_eq_exp_neg_upperEnvelope`,
  `Papers.arxiv_2504_09139.supTargetNorm_weightOp_eq_simplex_prod`, and
  `Papers.arxiv_2504_09139.supTargetNorm_weightOp_eq_sInf_convexComboProds`: primal-dual
  characterizations of the extremal target operator norm.

## Source correspondence

* Section 2 (upper bound for linear multiplier methods): `methodError_linearWeightMethod_le`.
* Section 2 (canonical optimal multiplier family construction): `optimalMultiplierWitness`,
  `measurable_optimalMultiplierWitness`, `isMultiplierConsistency_optimalMultiplierWitness`,
  `isMultiplierBound_optimalMultiplierWitness`.
* Section 2 (optimal recovery error formula and extremal operator-norm identities):
  `optimalError_weightedClass_eq`, `isOptimalMethod_linearWeightMethod`,
  `exists_optimal_multiplier_family`, `isOptimalMethod_zero_of_activeObsIndices_empty`,
  `supTargetNorm_weightOp_eq_exp_neg_upperEnvelope`, `supTargetNorm_weightOp_eq_simplex_prod`,
  `supTargetNorm_weightOp_eq_sInf_convexComboProds`, `iSup_weightedClass_eq_exp_neg_upperEnvelope`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_09139

/-! ### Upper Bound for Linear Multiplier Recovery Methods -/

section UpperBound

private lemma ae_norm_le_norm_top {d : ℕ} (f : LpRd ∞ d) :
    ∀ᵐ ξ ∂volume, ‖f ξ‖ ≤ ‖f‖ := by
  have h1 : eLpNorm f ∞ volume = eLpNormEssSup f volume :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  have hfin : eLpNormEssSup f volume ≠ ∞ := h1 ▸ Lp.eLpNorm_ne_top f
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with ξ hξ
  rw [Lp.norm_def, h1]
  have h2 : ENNReal.ofReal ‖f ξ‖ ≤ eLpNormEssSup f volume := by rwa [ofReal_norm]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2

private lemma norm_lp_le_exp_of_ae_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {k d N l : ℕ} {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j)
    {α₀ η : Fin k → ℝ} {a_hyp : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    (w_diff : LpRd p d) (u : Fin l → LpRd p d) (hu_norm : ∀ s, ‖u s‖ ≤ δ (idx s))
    (h_ae : ∀ᵐ ξ ∂volume,
      ‖w_diff ξ‖ ^ p.toReal ≤
        ∑ s : Fin l,
          supportLambda δ (upperEnvelope α δ α₀) p.toReal idx θ s * ‖u s ξ‖ ^ p.toReal) :
    ‖w_diff‖ ≤ Real.exp (-upperEnvelope α δ α₀) := by
  have hp_ge : 1 ≤ p := Fact.out
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp_ge).ne'
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hp_ne_zero hp_top
  set S₀ : ℝ := upperEnvelope α δ α₀
  set lam : Fin l → ℝ := supportLambda δ S₀ q idx θ
  have hlam_pos : ∀ s : Fin l, 0 < lam s := fun s ↦ hsimp.supportLambda_pos hδ s
  have hu_lint : ∀ s : Fin l,
      ∫⁻ ξ, ‖u s ξ‖ₑ ^ q ∂volume ≤ ENNReal.ofReal (δ (idx s) ^ q) := by
    intro s
    have heLp : (∫⁻ ξ, ‖u s ξ‖ₑ ^ q ∂volume) ^ (1 / q) = ENNReal.ofReal ‖u s‖ := by
      rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top
        (Lp.aestronglyMeasurable (u s)), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    have hle2 := ENNReal.rpow_le_rpow
      (heLp.trans_le (ENNReal.ofReal_le_ofReal (hu_norm s))) hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (hδ (idx s)).le hq_pos.le] at hle2
  have h_ae_enn : ∀ᵐ ξ ∂volume,
      ‖w_diff ξ‖ₑ ^ q ≤ ∑ s : Fin l, ENNReal.ofReal (lam s) * ‖u s ξ‖ₑ ^ q := by
    filter_upwards [h_ae] with ξ hξ
    have h1 := ENNReal.ofReal_le_ofReal hξ
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm] at h1
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦
      mul_nonneg (hlam_pos s).le (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ENNReal.ofReal_mul (hlam_pos s).le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le, ofReal_norm]
  have h_aem : ∀ s : Fin l, AEMeasurable (fun ξ ↦ ‖u s ξ‖ₑ ^ q) volume := fun s ↦
    ((Lp.aestronglyMeasurable (u s)).eNorm).pow_const q
  have h_lint_le : ∫⁻ ξ, ‖w_diff ξ‖ₑ ^ q ∂volume ≤ (ENNReal.ofReal (Real.exp (-S₀))) ^ q := by
    calc
      ∫⁻ ξ, ‖w_diff ξ‖ₑ ^ q ∂volume
          ≤ ∫⁻ ξ, ∑ s : Fin l, ENNReal.ofReal (lam s) * ‖u s ξ‖ₑ ^ q ∂volume :=
            lintegral_mono_ae h_ae_enn
      _ = ∑ s : Fin l, ∫⁻ ξ, ENNReal.ofReal (lam s) * ‖u s ξ‖ₑ ^ q ∂volume :=
            lintegral_finsetSum' Finset.univ fun s _ ↦ (h_aem s).const_mul _
      _ = ∑ s : Fin l, ENNReal.ofReal (lam s) * ∫⁻ ξ, ‖u s ξ‖ₑ ^ q ∂volume :=
            Finset.sum_congr rfl fun s _ ↦ lintegral_const_mul'' _ (h_aem s)
      _ ≤ ∑ s : Fin l, ENNReal.ofReal (lam s) * ENNReal.ofReal (δ (idx s) ^ q) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_right (hu_lint s) _
      _ = ENNReal.ofReal (∑ s : Fin l, lam s * δ (idx s) ^ q) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦
              mul_nonneg (hlam_pos s).le (Real.rpow_nonneg (hδ (idx s)).le _)]
            exact Finset.sum_congr rfl fun s _ ↦ (ENNReal.ofReal_mul (hlam_pos s).le).symm
      _ = ENNReal.ofReal (Real.exp (-q * S₀)) := by
            rw [hsimp.sum_supportLambda_mul_rpow hδ]
      _ = (ENNReal.ofReal (Real.exp (-S₀))) ^ q := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hq_pos.le, ← Real.exp_mul]
            ring_nf
  have heLp_w : ENNReal.ofReal ‖w_diff‖ ≤ ENNReal.ofReal (Real.exp (-S₀)) := by
    calc
      ENNReal.ofReal ‖w_diff‖
          = eLpNorm w_diff p volume := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w_diff)]
      _ = (∫⁻ ξ, ‖w_diff ξ‖ₑ ^ q ∂volume) ^ (1 / q) :=
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top
              (Lp.aestronglyMeasurable w_diff)
      _ ≤ ((ENNReal.ofReal (Real.exp (-S₀))) ^ q) ^ (1 / q) :=
            ENNReal.rpow_le_rpow h_lint_le (one_div_nonneg.mpr hq_pos.le)
      _ = ENNReal.ofReal (Real.exp (-S₀)) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp heLp_w

/-- Upper bound $e(\Lambda_0, W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta}), \delta, \Phi) \le
e^{-S(\alpha^0)}$ for any linear multiplier recovery method on `activeObsIndices hm idx`. -/
theorem methodError_linearWeightMethod_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N m l : ℕ}
    (hm : m ≤ N) {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r) {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j)
    {α₀ η : Fin k → ℝ} {a_hyp : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcons : IsMultiplierConsistency φ α α₀ idx a_simp)
    (hbound : IsMultiplierBound p δ (upperEnvelope α δ α₀) idx θ a_simp)
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s)
    (ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume) :
    methodError (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
      (obsOp hm (weightOp p φ α)) (obsDelta hm δ)
      (linearWeightMethod p (activeObsIndices hm idx) a ha_top) ≤
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  set S₀ : ℝ := upperEnvelope α δ α₀
  set M : Finset (Fin m) := activeObsIndices hm idx
  set Φ := linearWeightMethod p M a ha_top
  refine methodError_le_ofReal fun x hx y hy ↦ ?_
  set w_diff : LpRd p d := weightTargetOp p hφ_cont hα hα₀ x - Φ y
  let u : Fin l → LpRd p d := fun s ↦
    if hs : (idx s).1 < m then weightOp p φ α (idx s) x - y ⟨(idx s).1, hs⟩
    else weightOp p φ α (idx s) x
  have hu_norm : ∀ s : Fin l, ‖u s‖ ≤ δ (idx s) := by
    intro s
    dsimp only [u]
    split_ifs with hs
    · have hcast : Fin.castLE hm ⟨(idx s).1, hs⟩ = idx s := by ext; rfl
      have hy_i := hy ⟨(idx s).1, hs⟩
      rwa [obsOp_apply, obsDelta_apply, hcast] at hy_i
    · exact mem_weightedClass_iff.mp hx (idx s) (Nat.le_of_not_lt hs)
  have hu_ae : ∀ s : Fin l, ∀ᵐ ξ ∂volume,
      u s ξ = if hs : (idx s).1 < m then
        weightProd φ (α (idx s)) ξ * (x : LpRd p d) ξ - y ⟨(idx s).1, hs⟩ ξ
      else
        weightProd φ (α (idx s)) ξ * (x : LpRd p d) ξ := by
    intro s
    dsimp only [u]
    split_ifs with hs
    · filter_upwards [Lp.coeFn_sub (weightOp p φ α (idx s) x) (y ⟨(idx s).1, hs⟩),
        coeFn_weightOp p φ α (idx s) x] with ξ hsub hop
      rw [hsub, Pi.sub_apply, hop]
    · exact coeFn_weightOp p φ α (idx s) x
  have ha_agree_all : ∀ᵐ ξ ∂volume, ∀ (s : Fin l) (i : Fin m),
      Fin.castLE hm i = idx s → a i ξ = a_simp s ξ := by
    rw [eventually_all]; intro s; rw [eventually_all]; intro i
    by_cases hcast : Fin.castLE hm i = idx s
    · filter_upwards [ha_agree s i hcast] with ξ hξ _; exact hξ
    · exact Eventually.of_forall fun _ h ↦ False.elim (hcast h)
  have hobs_sum : ∀ (ξ : EuclideanSpace ℝ (Fin d)),
      (∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i ξ = a_simp s ξ) →
      ∑ i ∈ M, a i ξ * y i ξ =
        ∑ s ∈ simplexObsIndices m idx,
          if hs : (idx s).1 < m then a_simp s ξ * y ⟨(idx s).1, hs⟩ ξ else 0 := by
    intro ξ ha_ξ
    refine sum_activeObsIndices_eq_sum_simplexObsIndices hm idx (fun i ↦ a i ξ * y i ξ)
      (fun s ↦ if hs : (idx s).1 < m then a_simp s ξ * y ⟨(idx s).1, hs⟩ ξ else 0) ?_
    intro s i hcast
    have hlt : (idx s).1 < m := hcast ▸ i.2
    have hi_eq : (⟨(idx s).1, hlt⟩ : Fin m) = i := Fin.ext (by simp [← hcast])
    rw [dite_eq_left hlt, ha_ξ s i hcast, hi_eq]
  have hw_ae : ∀ᵐ ξ ∂volume, w_diff ξ = ∑ s : Fin l, a_simp s ξ * u s ξ := by
    filter_upwards [Lp.coeFn_sub (weightTargetOp p hφ_cont hα hα₀ x) (Φ y),
      coeFn_weightTargetOp p hφ_cont hα hα₀ x, coeFn_linearWeightMethod p M a ha_top y,
      isMultiplierConsistency_iff.mp hcons, eventually_all.mpr hu_ae, ha_agree_all]
      with ξ hsub htarget hlin hcons_ξ hu_ξ ha_ξ
    rw [show w_diff ξ = ((weightTargetOp p hφ_cont hα hα₀ x - Φ y : LpRd p d) : LpRd p d) ξ from
      rfl, hsub, Pi.sub_apply, htarget, hlin, hobs_sum ξ ha_ξ]
    have h_target_split : weightProd φ α₀ ξ * (x : LpRd p d) ξ =
        (∑ s ∈ simplexObsIndices m idx,
          weightProd φ (α (idx s)) ξ * a_simp s ξ * (x : LpRd p d) ξ) +
        (∑ s ∈ simplexTailIndices m idx,
          weightProd φ (α (idx s)) ξ * a_simp s ξ * (x : LpRd p d) ξ) := by
      rw [← hcons_ξ, Finset.sum_mul, sum_simplexObsIndices_add_tail m idx]
    have h_rhs_split : ∑ s : Fin l, a_simp s ξ * u s ξ =
        (∑ s ∈ simplexObsIndices m idx, a_simp s ξ * u s ξ) +
        (∑ s ∈ simplexTailIndices m idx, a_simp s ξ * u s ξ) :=
      (sum_simplexObsIndices_add_tail m idx fun s ↦ a_simp s ξ * u s ξ).symm
    have h_obs_terms :
        (∑ s ∈ simplexObsIndices m idx,
          weightProd φ (α (idx s)) ξ * a_simp s ξ * (x : LpRd p d) ξ) -
        (∑ s ∈ simplexObsIndices m idx,
          if hs : (idx s).1 < m then a_simp s ξ * y ⟨(idx s).1, hs⟩ ξ else 0) =
        ∑ s ∈ simplexObsIndices m idx, a_simp s ξ * u s ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : (idx s).1 < m := mem_simplexObsIndices_iff.mp hs
      rw [dite_eq_left hs_lt, hu_ξ s, dite_eq_left hs_lt]
      ring
    have h_tail_terms :
        ∑ s ∈ simplexTailIndices m idx,
          weightProd φ (α (idx s)) ξ * a_simp s ξ * (x : LpRd p d) ξ =
        ∑ s ∈ simplexTailIndices m idx, a_simp s ξ * u s ξ := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hu_ξ s, dite_eq_right (Nat.not_lt.mpr (mem_simplexTailIndices_iff.mp hs))]
      ring
    rw [h_target_split, h_rhs_split, ← h_obs_terms, ← h_tail_terms]
    ring
  have hp_ge : 1 ≤ p := Fact.out
  rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
  · have h_ae_rpow : ∀ᵐ ξ ∂volume,
        ‖w_diff ξ‖ ^ (1 : ℝ≥0∞).toReal ≤
          ∑ s : Fin l,
            supportLambda δ S₀ (1 : ℝ≥0∞).toReal idx θ s *
              ‖u s ξ‖ ^ (1 : ℝ≥0∞).toReal := by
      filter_upwards [hw_ae, isMultiplierBound_one_iff.mp hbound] with ξ hξ hb_ξ
      simp only [ENNReal.toReal_one, Real.rpow_one]
      calc
        ‖w_diff ξ‖ = ‖∑ s : Fin l, a_simp s ξ * u s ξ‖ := by rw [hξ]
        _ ≤ ∑ s : Fin l, ‖a_simp s ξ * u s ξ‖ := norm_sum_le _ _
        _ = ∑ s : Fin l, ‖a_simp s ξ‖ * ‖u s ξ‖ := by simp_rw [norm_mul]
        _ ≤ ∑ s : Fin l, supportLambda δ S₀ 1 idx θ s * ‖u s ξ‖ := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h2 : ‖a_simp s ξ‖ * δ (idx s) ≤ θ s * Real.exp (-S₀) := by
              linarith [(div_le_iff₀ (hsimp.theta_pos s)).mp (hb_ξ s)]
            refine ((le_div_iff₀ (hδ (idx s))).mpr h2).trans_eq ?_
            simp [supportLambda_def, mul_div_right_comm]
    exact norm_lp_le_exp_of_ae_rpow_le ENNReal.one_ne_top hδ hsimp w_diff u hu_norm h_ae_rpow
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · have h_u_ae : ∀ᵐ ξ ∂volume, ∀ s : Fin l, ‖u s ξ‖ ≤ δ (idx s) := by
        rw [eventually_all]; intro s
        filter_upwards [ae_norm_le_norm_top (u s)] with ξ hξ
        exact hξ.trans (hu_norm s)
      have h_top_ae : ∀ᵐ ξ ∂volume, ‖w_diff ξ‖ ≤ Real.exp (-S₀) := by
        filter_upwards [hw_ae, isMultiplierBound_top_iff.mp hbound, h_u_ae]
          with ξ hξ hb_ξ hu_ξ
        calc
          ‖w_diff ξ‖ = ‖∑ s : Fin l, a_simp s ξ * u s ξ‖ := by rw [hξ]
          _ ≤ ∑ s : Fin l, ‖a_simp s ξ * u s ξ‖ := norm_sum_le _ _
          _ = ∑ s : Fin l, ‖a_simp s ξ‖ * ‖u s ξ‖ := by simp_rw [norm_mul]
          _ ≤ ∑ s : Fin l, ‖a_simp s ξ‖ * δ (idx s) :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hu_ξ s) (norm_nonneg _)
          _ ≤ Real.exp (-S₀) := hb_ξ
      have heLp : eLpNorm w_diff ∞ volume ≤ ENNReal.ofReal (Real.exp (-S₀)) := by
        rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable w_diff)]
        exact eLpNormEssSup_le_of_ae_bound h_top_ae
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) heLp
    · have hp_real : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt
      let q : ℝ := p.toReal.conjExponent
      have hpq : p.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hp_real
      have hp_pos : 0 < p.toReal := hpq.pos
      have hq_pos : 0 < q := hpq.symm.pos
      let lam : Fin l → ℝ := supportLambda δ S₀ p.toReal idx θ
      have hlam_pos : ∀ s : Fin l, 0 < lam s := fun s ↦ hsimp.supportLambda_pos hδ s
      have h_ae_rpow : ∀ᵐ ξ ∂volume,
          ‖w_diff ξ‖ ^ p.toReal ≤ ∑ s : Fin l, lam s * ‖u s ξ‖ ^ p.toReal := by
        filter_upwards [hw_ae,
          (isMultiplierBound_of_one_lt_of_lt_top hp_gt hp_top hpq).mp hbound]
          with ξ hξ hb_ξ
        let f : Fin l → ℝ := fun s ↦ ‖a_simp s ξ‖ / lam s ^ (1 / p.toReal)
        let g : Fin l → ℝ := fun s ↦ lam s ^ (1 / p.toReal) * ‖u s ξ‖
        have hf_nn : ∀ s ∈ (Finset.univ : Finset (Fin l)), 0 ≤ f s := fun s _ ↦
          div_nonneg (norm_nonneg _) (Real.rpow_nonneg (hlam_pos s).le _)
        have hg_nn : ∀ s ∈ (Finset.univ : Finset (Fin l)), 0 ≤ g s := fun s _ ↦
          mul_nonneg (Real.rpow_nonneg (hlam_pos s).le _) (norm_nonneg _)
        have h_sum_eq : ∑ s : Fin l, ‖a_simp s ξ‖ * ‖u s ξ‖ = ∑ s : Fin l, f s * g s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hlam_rpow_ne : lam s ^ (1 / p.toReal) ≠ 0 :=
            (Real.rpow_pos_of_pos (hlam_pos s) _).ne'
          simp only [f, g]
          field_simp [hlam_rpow_ne]
        have hf_sum_le : ∑ s : Fin l, f s ^ q ≤ 1 := by
          have h_each : ∀ s : Fin l,
              f s ^ q =
                Real.exp (q * S₀) *
                  (δ (idx s) ^ q * ‖a_simp s ξ‖ ^ q / θ s ^ (q / p.toReal)) := by
            intro s
            have hpow_lam : (lam s ^ (1 / p.toReal)) ^ q =
                θ s ^ (q / p.toReal) / δ (idx s) ^ q * Real.exp (-q * S₀) := by
              rw [← Real.rpow_mul (hlam_pos s).le, one_div_mul_eq_div]
              dsimp only [lam]
              rw [supportLambda_def,
                Real.mul_rpow (div_nonneg (hsimp.theta_nonneg s)
                  (Real.rpow_nonneg (hδ (idx s)).le _)) (Real.exp_nonneg _),
                Real.div_rpow (hsimp.theta_nonneg s) (Real.rpow_nonneg (hδ (idx s)).le _),
                ← Real.rpow_mul (hδ (idx s)).le,
                show p.toReal * (q / p.toReal) = q by field_simp [hp_pos.ne'],
                ← Real.exp_mul,
                show -p.toReal * S₀ * (q / p.toReal) = -q * S₀ by field_simp [hp_pos.ne']]
            rw [Real.div_rpow (norm_nonneg _) (Real.rpow_nonneg (hlam_pos s).le _), hpow_lam]
            have hexp_eq : Real.exp (-q * S₀) = (Real.exp (q * S₀))⁻¹ := by
              rw [← Real.exp_neg]
              ring_nf
            rw [hexp_eq]
            field_simp [(Real.rpow_pos_of_pos (hsimp.theta_pos s) _).ne',
              (Real.rpow_pos_of_pos (hδ (idx s)) _).ne', (Real.exp_pos (q * S₀)).ne']
          simp_rw [h_each, ← Finset.mul_sum]
          calc
            Real.exp (q * S₀) *
                ∑ s : Fin l, δ (idx s) ^ q * ‖a_simp s ξ‖ ^ q / θ s ^ (q / p.toReal)
                ≤ Real.exp (q * S₀) * Real.exp (-q * S₀) :=
                  mul_le_mul_of_nonneg_left hb_ξ (Real.exp_nonneg _)
            _ = 1 := by
                  rw [← Real.exp_add, show q * S₀ + -q * S₀ = 0 by ring, Real.exp_zero]
        have hf_rpow_le : (∑ s : Fin l, f s ^ q) ^ (1 / q) ≤ 1 :=
          Real.rpow_le_one
            (Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (hf_nn s (Finset.mem_univ s)) _)
            hf_sum_le (one_div_nonneg.mpr hq_pos.le)
        have hg_sum_eq : ∑ s : Fin l, g s ^ p.toReal =
            ∑ s : Fin l, lam s * ‖u s ξ‖ ^ p.toReal := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [g]
          rw [Real.mul_rpow (Real.rpow_nonneg (hlam_pos s).le _) (norm_nonneg _),
            ← Real.rpow_mul (hlam_pos s).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hg_sum_nn : 0 ≤ ∑ s : Fin l, g s ^ p.toReal :=
          Finset.sum_nonneg fun s _ ↦ Real.rpow_nonneg (hg_nn s (Finset.mem_univ s)) _
        have h_norm_le : ‖w_diff ξ‖ ≤
            (∑ s : Fin l, lam s * ‖u s ξ‖ ^ p.toReal) ^ (1 / p.toReal) := by
          calc
            ‖w_diff ξ‖ = ‖∑ s : Fin l, a_simp s ξ * u s ξ‖ := by rw [hξ]
            _ ≤ ∑ s : Fin l, ‖a_simp s ξ * u s ξ‖ := norm_sum_le _ _
            _ = ∑ s : Fin l, ‖a_simp s ξ‖ * ‖u s ξ‖ := by simp_rw [norm_mul]
            _ = ∑ s : Fin l, f s * g s := h_sum_eq
            _ ≤ (∑ s : Fin l, f s ^ q) ^ (1 / q) *
                  (∑ s : Fin l, g s ^ p.toReal) ^ (1 / p.toReal) :=
                Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq.symm hf_nn hg_nn
            _ ≤ 1 * (∑ s : Fin l, g s ^ p.toReal) ^ (1 / p.toReal) :=
                mul_le_mul_of_nonneg_right hf_rpow_le (Real.rpow_nonneg hg_sum_nn _)
            _ = (∑ s : Fin l, lam s * ‖u s ξ‖ ^ p.toReal) ^ (1 / p.toReal) := by
                rw [one_mul, hg_sum_eq]
        have h_final := Real.rpow_le_rpow (norm_nonneg _) h_norm_le hp_pos.le
        rwa [← Real.rpow_mul (Finset.sum_nonneg fun s _ ↦
          mul_nonneg (hlam_pos s).le (Real.rpow_nonneg (norm_nonneg _) _)),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h_final
      exact norm_lp_le_exp_of_ae_rpow_le hp_top hδ hsimp w_diff u hu_norm h_ae_rpow

end UpperBound

/-! ### Explicit Canonical Optimal Multiplier Witness -/

section OptimalWitness

/-- Explicit canonical Borel-measurable multiplier weight on the active simplex. -/
def optimalMultiplierWitness (p : ℝ≥0∞) {k d N l : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ)
    (α₀ : Fin k → ℝ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ) (s : Fin l)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  let q : ℝ := if p = ∞ then 1 else p.toReal
  let w : ℂ := weightProd φ (α (idx s)) ξ
  let lam : ℝ := supportLambda δ (upperEnvelope α δ α₀) q idx θ s
  let denom : ℝ :=
    ∑ t : Fin l, supportLambda δ (upperEnvelope α δ α₀) q idx θ t *
      weightAbsProd φ (α (idx t)) ξ ^ q
  if w = 0 then 0 else
    weightProd φ α₀ ξ * (((lam : ℂ) * star w * ((‖w‖ ^ (q - 2) : ℝ) : ℂ)) / (denom : ℂ))

/-- Definitional expansion of `optimalMultiplierWitness`. -/
theorem optimalMultiplierWitness_def (p : ℝ≥0∞) {k d N l : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ)
    (α₀ : Fin k → ℝ) (idx : Fin l ↪ Fin N) (θ : Fin l → ℝ) (s : Fin l)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    optimalMultiplierWitness p φ α δ α₀ idx θ s ξ =
      let q : ℝ := if p = ∞ then 1 else p.toReal
      let w : ℂ := weightProd φ (α (idx s)) ξ
      let lam : ℝ := supportLambda δ (upperEnvelope α δ α₀) q idx θ s
      let denom : ℝ :=
        ∑ t : Fin l, supportLambda δ (upperEnvelope α δ α₀) q idx θ t *
          weightAbsProd φ (α (idx t)) ξ ^ q
      if w = 0 then 0 else
        weightProd φ α₀ ξ *
          (((lam : ℂ) * star w * ((‖w‖ ^ (q - 2) : ℝ) : ℂ)) / (denom : ℂ)) := by rfl

/-- Borel measurability of `optimalMultiplierWitness` when all weight functions $\varphi_r$ are
continuous. -/
theorem measurable_optimalMultiplierWitness (p : ℝ≥0∞) {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ : Fin k → ℝ) (idx : Fin l ↪ Fin N)
    (θ : Fin l → ℝ) (s : Fin l) :
    Measurable (optimalMultiplierWitness p φ α δ α₀ idx θ s) := by
  let q : ℝ := if p = ∞ then 1 else p.toReal
  have hmeas_w : Measurable (fun ξ ↦ weightProd φ (α (idx s)) ξ) :=
    measurable_weightProd (fun r ↦ (hφ_cont r).measurable) _
  have hmeas_α₀ : Measurable (fun ξ ↦ weightProd φ α₀ ξ) :=
    measurable_weightProd (fun r ↦ (hφ_cont r).measurable) _
  have hmeas_denom : Measurable (fun ξ ↦
      ∑ t : Fin l, supportLambda δ (upperEnvelope α δ α₀) q idx θ t *
        weightAbsProd φ (α (idx t)) ξ ^ q) := by
    refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
    have hw_t : Measurable (fun ξ ↦ weightAbsProd φ (α (idx t)) ξ) := by
      simp_rw [← norm_weightProd]
      exact (measurable_weightProd (fun r ↦ (hφ_cont r).measurable) _).norm
    exact (hw_t.pow_const q).const_mul _
  have hmeas_num : Measurable (fun ξ ↦
      weightProd φ α₀ ξ *
        (((supportLambda δ (upperEnvelope α δ α₀) q idx θ s : ℂ) *
          star (weightProd φ (α (idx s)) ξ) *
          ((‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) : ℝ) : ℂ)) /
          ((∑ t : Fin l, supportLambda δ (upperEnvelope α δ α₀) q idx θ t *
            weightAbsProd φ (α (idx t)) ξ ^ q : ℝ) : ℂ))) := by
    refine hmeas_α₀.mul (Measurable.div ?_ (Complex.measurable_ofReal.comp hmeas_denom))
    refine ((measurable_const.mul (continuous_star.measurable.comp hmeas_w)).mul ?_)
    exact Complex.measurable_ofReal.comp ((hmeas_w.norm).pow_const (q - 2))
  exact Measurable.ite (measurableSet_eq_fun hmeas_w measurable_const) measurable_const hmeas_num

/-- Almost-everywhere strong measurability of `optimalMultiplierWitness` under Lebesgue measure. -/
theorem aestronglyMeasurable_optimalMultiplierWitness (p : ℝ≥0∞) {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) (α₀ : Fin k → ℝ) (idx : Fin l ↪ Fin N)
    (θ : Fin l → ℝ) (s : Fin l) :
    AEStronglyMeasurable (optimalMultiplierWitness p φ α δ α₀ idx θ s) volume :=
  (measurable_optimalMultiplierWitness p hφ_cont α δ α₀ idx θ s).aestronglyMeasurable

private lemma mul_star_mul_norm_rpow_sub_two {w : ℂ} (hw : w ≠ 0) (q : ℝ) :
    w * (star w * ((‖w‖ ^ (q - 2) : ℝ) : ℂ)) = ((‖w‖ ^ q : ℝ) : ℂ) := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmul : w * star w = ((‖w‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
    have h1 : w * star w = ((‖w‖ : ℂ) ^ 2) := by
      change w * starRingEnd ℂ w = _
      exact Complex.mul_conj' w
    rw [h1, ← Complex.ofReal_pow, ← Real.rpow_two]
  calc
    w * (star w * ((‖w‖ ^ (q - 2) : ℝ) : ℂ))
        = (w * star w) * ((‖w‖ ^ (q - 2) : ℝ) : ℂ) := by ring
    _ = ((‖w‖ ^ (2 : ℝ) * ‖w‖ ^ (q - 2) : ℝ) : ℂ) := by rw [hmul, Complex.ofReal_mul]
    _ = ((‖w‖ ^ q : ℝ) : ℂ) := by rw [← Real.rpow_add hnorm_pos, add_sub_cancel]

/-- Pointwise simplex consistency of `optimalMultiplierWitness` at EVERY $\xi \in \mathbb{R}^d$. -/
theorem optimalMultiplierWitness_sum_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N l : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ} (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ s : Fin l, weightProd φ (α (idx s)) ξ *
      optimalMultiplierWitness p φ α δ α₀ idx θ s ξ = weightProd φ α₀ ξ := by
  set q : ℝ := if p = ∞ then 1 else p.toReal
  have hq_pos : 0 < q := by
    have hp_ge : 1 ≤ p := Fact.out
    by_cases hp_top : p = ∞
    · simp [q, hp_top]
    · simp only [q, hp_top, ↓reduceIte]
      exact ENNReal.toReal_pos (zero_lt_one.trans_le hp_ge).ne' hp_top
  set lam : Fin l → ℝ := supportLambda δ (upperEnvelope α δ α₀) q idx θ
  have hlam_pos : ∀ s, 0 < lam s := fun s ↦ hsimp.supportLambda_pos hδ s
  set denom : ℝ := ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q
  by_cases h_all : ∀ s : Fin l, weightProd φ (α (idx s)) ξ = 0
  · have h_lhs : ∑ s : Fin l, weightProd φ (α (idx s)) ξ *
        optimalMultiplierWitness p φ α δ α₀ idx θ s ξ = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by rw [h_all s, zero_mul]
    let s0 : Fin l := ⟨0, hsimp.pos⟩
    have h_prod0 : ∏ r : Fin k, φ r ξ ^ (α (idx s0) r : ℂ) = 0 := h_all s0
    obtain ⟨r₀, -, hr₀⟩ := Finset.prod_eq_zero_iff.mp h_prod0
    have hφ_r0 : φ r₀ ξ = 0 := by
      by_contra hne
      exact (Complex.cpow_ne_zero_iff.mpr (Or.inl hne)) hr₀
    have hα_pos : α (idx s0) r₀ ≠ 0 := by intro h0; simp [h0] at hr₀
    have hα₀_pos : 0 < α₀ r₀ := by
      rw [← hsimp.combo_alpha_apply r₀]
      refine lt_of_lt_of_le (mul_pos (hsimp.theta_pos s0)
        (lt_of_le_of_ne (hα _ _) hα_pos.symm)) ?_
      exact Finset.single_le_sum (fun s _ ↦ mul_nonneg (hsimp.theta_nonneg s) (hα _ _))
        (Finset.mem_univ s0)
    have h_rhs : weightProd φ α₀ ξ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀)
        (by rw [hφ_r0, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀_pos.ne')])
    rw [h_lhs, h_rhs]
  · push Not at h_all
    obtain ⟨s₀, hs₀⟩ := h_all
    have h_term_pos : 0 < lam s₀ * weightAbsProd φ (α (idx s₀)) ξ ^ q :=
      mul_pos (hlam_pos s₀) (Real.rpow_pos_of_pos ((norm_weightProd _ _ _).symm ▸
        norm_pos_iff.mpr hs₀) q)
    have hdenom_pos : 0 < denom :=
      lt_of_lt_of_le h_term_pos
        (Finset.single_le_sum (f := fun t : Fin l ↦ lam t * weightAbsProd φ (α (idx t)) ξ ^ q)
          (fun t _ ↦
            mul_nonneg (hlam_pos t).le (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) q))
          (Finset.mem_univ s₀))
    have h_term : ∀ s : Fin l, weightProd φ (α (idx s)) ξ *
        optimalMultiplierWitness p φ α δ α₀ idx θ s ξ =
      weightProd φ α₀ ξ *
        (((lam s * weightAbsProd φ (α (idx s)) ξ ^ q : ℝ) : ℂ) / (denom : ℂ)) := by
      intro s
      change weightProd φ (α (idx s)) ξ *
          (if weightProd φ (α (idx s)) ξ = 0 then 0 else
            weightProd φ α₀ ξ *
              (((lam s : ℂ) * star (weightProd φ (α (idx s)) ξ) *
                ((‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) : ℝ) : ℂ)) / (denom : ℂ))) = _
      by_cases hw : weightProd φ (α (idx s)) ξ = 0
      · have hnorm0 : weightAbsProd φ (α (idx s)) ξ = 0 := by
          rw [← norm_weightProd, hw, norm_zero]
        rw [ite_eq_left hw, mul_zero, hnorm0, Real.zero_rpow hq_pos.ne', mul_zero,
          Complex.ofReal_zero, zero_div, mul_zero]
      · rw [ite_eq_right hw]
        have h_eq :
            weightProd φ (α (idx s)) ξ *
              (weightProd φ α₀ ξ *
                (((lam s : ℂ) * star (weightProd φ (α (idx s)) ξ) *
                  ((‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) : ℝ) : ℂ)) / (denom : ℂ))) =
            weightProd φ α₀ ξ *
              (((lam s : ℂ) *
                (weightProd φ (α (idx s)) ξ *
                  (star (weightProd φ (α (idx s)) ξ) *
                    ((‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) : ℝ) : ℂ)))) /
                (denom : ℂ)) := by ring
        rw [h_eq, mul_star_mul_norm_rpow_sub_two hw q, norm_weightProd, Complex.ofReal_mul]
    calc
      ∑ s : Fin l, weightProd φ (α (idx s)) ξ *
          optimalMultiplierWitness p φ α δ α₀ idx θ s ξ
          = ∑ s : Fin l, weightProd φ α₀ ξ *
              (((lam s * weightAbsProd φ (α (idx s)) ξ ^ q : ℝ) : ℂ) / (denom : ℂ)) :=
            Finset.sum_congr rfl fun s _ ↦ h_term s
      _ = weightProd φ α₀ ξ *
            ∑ s : Fin l, (((lam s * weightAbsProd φ (α (idx s)) ξ ^ q : ℝ) : ℂ) / (denom : ℂ)) :=
            (Finset.mul_sum _ _ _).symm
      _ = weightProd φ α₀ ξ *
            (((∑ s : Fin l, lam s * weightAbsProd φ (α (idx s)) ξ ^ q : ℝ) : ℂ) / (denom : ℂ)) := by
            rw [← Finset.sum_div, Complex.ofReal_sum]
      _ = weightProd φ α₀ ξ := by
            change weightProd φ α₀ ξ * ((denom : ℂ) / (denom : ℂ)) = weightProd φ α₀ ξ
            rw [div_self (Complex.ofReal_ne_zero.mpr hdenom_pos.ne'), mul_one]

/-- Almost-everywhere `IsMultiplierConsistency` for `optimalMultiplierWitness`. -/
theorem isMultiplierConsistency_optimalMultiplierWitness (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k d N l : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) {α : Fin N → Fin k → ℝ}
    (hα : ∀ j r, 0 ≤ α j r) {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ}
    {a_hyp : ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    IsMultiplierConsistency φ α α₀ idx (optimalMultiplierWitness p φ α δ α₀ idx θ) := by
  rw [isMultiplierConsistency_iff]
  exact Eventually.of_forall fun ξ ↦
    optimalMultiplierWitness_sum_eq p φ hα hδ hsimp ξ

/-- Pointwise multiplier norm bound for `optimalMultiplierWitness` at EVERY $\xi \in \mathbb{R}^d$.
-/
theorem isMultiplierBound_optimalMultiplierWitness (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {k d N l : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) {α : Fin N → Fin k → ℝ}
    (hα : ∀ j r, 0 ≤ α j r) {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ}
    {a_hyp : ℝ} (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ} (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    IsMultiplierBound p δ (upperEnvelope α δ α₀) idx θ
      (optimalMultiplierWitness p φ α δ α₀ idx θ) := by
  set S₀ : ℝ := upperEnvelope α δ α₀
  set q : ℝ := if p = ∞ then 1 else p.toReal
  have hq_pos : 0 < q := by
    have hp_ge : 1 ≤ p := Fact.out
    by_cases hp_top : p = ∞
    · simp [q, hp_top]
    · simp only [q, hp_top, ↓reduceIte]
      exact ENNReal.toReal_pos (zero_lt_one.trans_le hp_ge).ne' hp_top
  set lam : Fin l → ℝ := supportLambda δ S₀ q idx θ
  have hlam_pos : ∀ s, 0 < lam s := fun s ↦ hsimp.supportLambda_pos hδ s
  have h_conv : ∀ ξ : EuclideanSpace ℝ (Fin d),
      weightAbsProd φ α₀ ξ ^ q ≤
        ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q := fun ξ ↦ by
    simpa [weightAbsProd_def, lam, S₀] using
      hsimp.rpow_prod_le_sum_supportLambda_mul hsupp hδ hα hq_pos
        (u := fun r ↦ ‖φ r ξ‖) (fun r ↦ norm_nonneg _)
  have h_norm_witness : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (s : Fin l),
      ‖optimalMultiplierWitness p φ α δ α₀ idx θ s ξ‖ =
        let denom := ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q
        if weightProd φ (α (idx s)) ξ = 0 then 0 else
          weightAbsProd φ α₀ ξ * (lam s * weightAbsProd φ (α (idx s)) ξ ^ (q - 1) / denom) := by
    intro ξ s
    dsimp only
    change ‖if weightProd φ (α (idx s)) ξ = 0 then 0 else
        weightProd φ α₀ ξ *
          (((lam s : ℂ) * star (weightProd φ (α (idx s)) ξ) *
            ((‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) : ℝ) : ℂ)) /
            ((∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q : ℝ) : ℂ))‖ = _
    by_cases hw : weightProd φ (α (idx s)) ξ = 0
    · simp [hw]
    · rw [ite_eq_right hw, ite_eq_right hw]
      have hterm_pos : 0 < lam s * weightAbsProd φ (α (idx s)) ξ ^ q :=
        mul_pos (hlam_pos s) (Real.rpow_pos_of_pos ((norm_weightProd _ _ _).symm ▸
          norm_pos_iff.mpr hw) q)
      have hdenom_pos : 0 < ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun t : Fin l ↦ lam t * weightAbsProd φ (α (idx t)) ξ ^ q)
            (fun t _ ↦
              mul_nonneg (hlam_pos t).le (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) q))
            (Finset.mem_univ s))
      have hnw : ‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) * ‖weightProd φ (α (idx s)) ξ‖ =
          weightAbsProd φ (α (idx s)) ξ ^ (q - 1) := by
        have hpos : 0 < ‖weightProd φ (α (idx s)) ξ‖ := norm_pos_iff.mpr hw
        calc
          ‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) * ‖weightProd φ (α (idx s)) ξ‖
              = ‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) *
                  ‖weightProd φ (α (idx s)) ξ‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = ‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2 + 1) := (Real.rpow_add hpos _ _).symm
          _ = weightAbsProd φ (α (idx s)) ξ ^ (q - 1) := by rw [norm_weightProd]; ring_nf
      rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, norm_star, Real.norm_of_nonneg (hlam_pos s).le,
        Real.norm_of_nonneg hdenom_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_weightProd]
      congr 1
      have hmul : lam s * ‖weightProd φ (α (idx s)) ξ‖ *
            ‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) =
          lam s * (‖weightProd φ (α (idx s)) ξ‖ ^ (q - 2) *
            ‖weightProd φ (α (idx s)) ξ‖) := by ring
      rw [hmul, hnw]
  have hp_ge : 1 ≤ p := Fact.out
  rcases eq_or_lt_of_le hp_ge with rfl | hp_gt
  · rw [isMultiplierBound_one_iff]
    refine Eventually.of_forall fun ξ s ↦ ?_
    have hq1 : q = 1 := by simp [q]
    set denom : ℝ := ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q
    rw [h_norm_witness ξ s]
    by_cases hw : weightProd φ (α (idx s)) ξ = 0
    · rw [ite_eq_left hw, mul_zero, zero_div]
      exact (Real.exp_pos _).le
    · rw [ite_eq_right hw]
      have hterm_pos : 0 < lam s * weightAbsProd φ (α (idx s)) ξ ^ q :=
        mul_pos (hlam_pos s) (Real.rpow_pos_of_pos ((norm_weightProd _ _ _).symm ▸
          norm_pos_iff.mpr hw) q)
      have hdenom_pos : 0 < denom :=
        lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (f := fun t : Fin l ↦ lam t * weightAbsProd φ (α (idx t)) ξ ^ q)
            (fun t _ ↦
              mul_nonneg (hlam_pos t).le (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) q))
            (Finset.mem_univ s))
      have hconv_1 : weightAbsProd φ α₀ ξ ≤ denom := by
        have hc := h_conv ξ
        simpa only [denom, hq1, Real.rpow_one] using hc
      have hlam_eq : lam s = (θ s / δ (idx s)) * Real.exp (-S₀) := by
        simp [lam, supportLambda_def, hq1]
      have hpow0 : weightAbsProd φ (α (idx s)) ξ ^ (q - 1) = 1 := by simp [hq1]
      rw [hpow0, mul_one]
      have h_eq :
          δ (idx s) * (weightAbsProd φ α₀ ξ * (lam s / denom)) / θ s =
            Real.exp (-S₀) * (weightAbsProd φ α₀ ξ / denom) := by
        rw [hlam_eq]
        field_simp [(hsimp.theta_pos s).ne', (hδ (idx s)).ne']
      rw [h_eq]
      exact (mul_le_mul_of_nonneg_left ((div_le_one hdenom_pos).mpr hconv_1)
        (Real.exp_nonneg _)).trans_eq (mul_one _)
  · rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [isMultiplierBound_top_iff]
      refine Eventually.of_forall fun ξ ↦ ?_
      have hq1 : q = 1 := by simp [q]
      set denom : ℝ := ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q
      by_cases h_all : ∀ s : Fin l, weightProd φ (α (idx s)) ξ = 0
      · have hzero : ∑ s : Fin l, ‖optimalMultiplierWitness ∞ φ α δ α₀ idx θ s ξ‖ * δ (idx s) =
            0 := Finset.sum_eq_zero fun s _ ↦ by
          rw [h_norm_witness ξ s]
          dsimp only
          rw [ite_eq_left (h_all s), zero_mul]
        rw [hzero]
        exact (Real.exp_pos _).le
      · push Not at h_all
        obtain ⟨s₀, hs₀⟩ := h_all
        have hterm_pos : 0 < lam s₀ * weightAbsProd φ (α (idx s₀)) ξ ^ q :=
          mul_pos (hlam_pos s₀) (Real.rpow_pos_of_pos ((norm_weightProd _ _ _).symm ▸
            norm_pos_iff.mpr hs₀) q)
        have hdenom_pos : 0 < denom :=
          lt_of_lt_of_le hterm_pos
            (Finset.single_le_sum (f := fun t : Fin l ↦ lam t * weightAbsProd φ (α (idx t)) ξ ^ q)
              (fun t _ ↦
                mul_nonneg (hlam_pos t).le (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) q))
              (Finset.mem_univ s₀))
        have hconv_1 : weightAbsProd φ α₀ ξ ≤ denom := by
          have hc := h_conv ξ
          simpa only [denom, hq1, Real.rpow_one] using hc
        have hlam_eq : ∀ s : Fin l, lam s * δ (idx s) = θ s * Real.exp (-S₀) := by
          intro s
          simp only [lam, supportLambda_def, hq1, Real.rpow_one, neg_mul, one_mul]
          field_simp [(hδ (idx s)).ne']
        calc
          ∑ s : Fin l, ‖optimalMultiplierWitness ∞ φ α δ α₀ idx θ s ξ‖ * δ (idx s)
              ≤ ∑ s : Fin l, θ s * Real.exp (-S₀) * (weightAbsProd φ α₀ ξ / denom) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [h_norm_witness ξ s]
                dsimp only
                by_cases hw : weightProd φ (α (idx s)) ξ = 0
                · rw [ite_eq_left hw, zero_mul]
                  exact mul_nonneg (mul_nonneg (hsimp.theta_nonneg s) (Real.exp_nonneg _))
                    (div_nonneg (weightAbsProd_nonneg _ _ _) hdenom_pos.le)
                · rw [ite_eq_right hw, hq1, sub_self, Real.rpow_zero, mul_one]
                  refine le_of_eq ?_
                  calc
                    weightAbsProd φ α₀ ξ * (lam s / denom) * δ (idx s)
                        = (lam s * δ (idx s)) * (weightAbsProd φ α₀ ξ / denom) := by ring
                    _ = θ s * Real.exp (-S₀) * (weightAbsProd φ α₀ ξ / denom) := by rw [hlam_eq s]
          _ = (∑ s : Fin l, θ s) * Real.exp (-S₀) * (weightAbsProd φ α₀ ξ / denom) := by
                simp_rw [← Finset.sum_mul]
          _ = Real.exp (-S₀) * (weightAbsProd φ α₀ ξ / denom) := by rw [hsimp.sum_theta, one_mul]
          _ ≤ Real.exp (-S₀) * 1 :=
                mul_le_mul_of_nonneg_left ((div_le_one hdenom_pos).mpr hconv_1) (Real.exp_nonneg _)
          _ = Real.exp (-S₀) := mul_one _
    · have hp_real : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp_gt
      let p' : ℝ := p.toReal.conjExponent
      have hpq : p.toReal.HolderConjugate p' := Real.HolderConjugate.conjExponent hp_real
      have hq_eq : q = p.toReal := by simp [q, hp_top]
      rw [isMultiplierBound_of_one_lt_of_lt_top hp_gt hp_top hpq]
      refine Eventually.of_forall fun ξ ↦ ?_
      set denom : ℝ := ∑ t : Fin l, lam t * weightAbsProd φ (α (idx t)) ξ ^ q
      by_cases h_all : ∀ s : Fin l, weightProd φ (α (idx s)) ξ = 0
      · have hzero : ∑ s : Fin l,
            δ (idx s) ^ p' * ‖optimalMultiplierWitness p φ α δ α₀ idx θ s ξ‖ ^ p' /
              θ s ^ (p' / p.toReal) = 0 := Finset.sum_eq_zero fun s _ ↦ by
          rw [h_norm_witness ξ s]
          dsimp only
          rw [ite_eq_left (h_all s), Real.zero_rpow hpq.symm.ne_zero, mul_zero, zero_div]
        rw [hzero]
        exact (Real.exp_pos _).le
      · push Not at h_all
        obtain ⟨s₀, hs₀⟩ := h_all
        have hterm_pos : 0 < lam s₀ * weightAbsProd φ (α (idx s₀)) ξ ^ q :=
          mul_pos (hlam_pos s₀) (Real.rpow_pos_of_pos ((norm_weightProd _ _ _).symm ▸
            norm_pos_iff.mpr hs₀) q)
        have hdenom_pos : 0 < denom :=
          lt_of_lt_of_le hterm_pos
            (Finset.single_le_sum (f := fun t : Fin l ↦ lam t * weightAbsProd φ (α (idx t)) ξ ^ q)
              (fun t _ ↦
                mul_nonneg (hlam_pos t).le (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) q))
              (Finset.mem_univ s₀))
        have h_term_le : ∀ s : Fin l,
            δ (idx s) ^ p' * ‖optimalMultiplierWitness p φ α δ α₀ idx θ s ξ‖ ^ p' /
              θ s ^ (p' / p.toReal) ≤
            Real.exp (-p' * S₀) *
              ((weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) / denom ^ p' *
                (lam s * weightAbsProd φ (α (idx s)) ξ ^ q)) := by
          intro s
          rw [h_norm_witness ξ s]
          dsimp only
          by_cases hw : weightProd φ (α (idx s)) ξ = 0
          · rw [ite_eq_left hw, Real.zero_rpow hpq.symm.ne_zero, mul_zero, zero_div]
            exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg
              (div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) _) _)
                (Real.rpow_nonneg hdenom_pos.le _))
              (mul_nonneg (hlam_pos s).le (Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) _)))
          · rw [ite_eq_right hw]
            have hw_abs_pos : 0 < weightAbsProd φ (α (idx s)) ξ := by
              rw [← norm_weightProd]; exact norm_pos_iff.mpr hw
            have h1 : (weightAbsProd φ α₀ ξ *
                  (lam s * weightAbsProd φ (α (idx s)) ξ ^ (q - 1) / denom)) ^ p' =
                (weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) * lam s ^ p' *
                  weightAbsProd φ (α (idx s)) ξ ^ q / denom ^ p' := by
              have h_a0 : weightAbsProd φ α₀ ξ ^ p' = (weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) := by
                rw [← Real.rpow_mul (weightAbsProd_nonneg _ _ _), mul_div_cancel₀ _ hq_pos.ne']
              have h_as : (weightAbsProd φ (α (idx s)) ξ ^ (q - 1)) ^ p' =
                  weightAbsProd φ (α (idx s)) ξ ^ q := by
                rw [← Real.rpow_mul hw_abs_pos.le, hq_eq, show (p.toReal - 1) * p' = p.toReal from
                  hpq.sub_one_mul_conj]
              rw [Real.mul_rpow (weightAbsProd_nonneg _ _ _) (div_nonneg
                (mul_nonneg (hlam_pos s).le (Real.rpow_nonneg hw_abs_pos.le _))
                hdenom_pos.le),
                Real.div_rpow (mul_nonneg (hlam_pos s).le (Real.rpow_nonneg hw_abs_pos.le _))
                  hdenom_pos.le,
                Real.mul_rpow (hlam_pos s).le (Real.rpow_nonneg hw_abs_pos.le _),
                h_a0, h_as]
              ring
            have h_lam_coeff : δ (idx s) ^ p' * lam s ^ p' / θ s ^ (p' / p.toReal) =
                Real.exp (-p' * S₀) * lam s := by
              have hlam_def : lam s = (θ s / δ (idx s) ^ p.toReal) * Real.exp (-p.toReal * S₀) := by
                simp [lam, supportLambda_def, hq_eq]
              have hlam_p' : lam s ^ p' =
                  (θ s ^ p' / δ (idx s) ^ (p.toReal * p')) * Real.exp (-p.toReal * S₀ * p') := by
                rw [hlam_def, Real.mul_rpow (div_nonneg (hsimp.theta_nonneg s)
                    (Real.rpow_nonneg (hδ (idx s)).le _)) (Real.exp_nonneg _),
                  Real.div_rpow (hsimp.theta_nonneg s) (Real.rpow_nonneg (hδ (idx s)).le _),
                  ← Real.rpow_mul (hδ (idx s)).le, ← Real.exp_mul]
              have h_sub_pow_θ : θ s ^ p' / θ s ^ (p' / p.toReal) = θ s := by
                have hθp : θ s ^ p' = θ s ^ (1 : ℝ) * θ s ^ (p' / p.toReal) := by
                  rw [← Real.rpow_add (hsimp.theta_pos s)]
                  congr 1; field_simp [hpq.ne_zero]; linarith [hpq.mul_eq_add]
                rw [hθp, Real.rpow_one]
                field_simp [(Real.rpow_pos_of_pos (hsimp.theta_pos s) _).ne']
              have h_sub_pow_δ : δ (idx s) ^ p' / δ (idx s) ^ (p.toReal * p') =
                  (δ (idx s) ^ p.toReal)⁻¹ := by
                have hδ_mul : δ (idx s) ^ (p.toReal * p') =
                    δ (idx s) ^ p' * δ (idx s) ^ p.toReal := by
                  rw [← Real.rpow_add (hδ (idx s)), add_comm, hpq.mul_eq_add]
                rw [hδ_mul]
                field_simp [(Real.rpow_pos_of_pos (hδ (idx s)) _).ne']
              have h_exp_split : Real.exp (-p.toReal * S₀ * p') =
                  Real.exp (-p' * S₀) * Real.exp (-p.toReal * S₀) := by
                rw [← Real.exp_add]
                congr 1
                have h1 : p.toReal * p' = p' + p.toReal := by linarith [hpq.mul_eq_add]
                calc
                  -p.toReal * S₀ * p' = -(p.toReal * p') * S₀ := by ring
                  _ = -(p' + p.toReal) * S₀ := by rw [h1]
                  _ = -p' * S₀ + -p.toReal * S₀ := by ring
              rw [hlam_p']
              have h_rearr :
                  δ (idx s) ^ p' * (θ s ^ p' / δ (idx s) ^ (p.toReal * p') *
                      Real.exp (-p.toReal * S₀ * p')) / θ s ^ (p' / p.toReal) =
                    (δ (idx s) ^ p' / δ (idx s) ^ (p.toReal * p')) *
                      (θ s ^ p' / θ s ^ (p' / p.toReal)) * Real.exp (-p.toReal * S₀ * p') := by
                ring
              rw [h_rearr, h_sub_pow_δ, h_sub_pow_θ, h_exp_split, hlam_def]
              ring
            refine le_of_eq ?_
            calc
              δ (idx s) ^ p' *
                  (weightAbsProd φ α₀ ξ *
                    (lam s * weightAbsProd φ (α (idx s)) ξ ^ (q - 1) / denom)) ^ p' /
                  θ s ^ (p' / p.toReal)
                  = (δ (idx s) ^ p' * lam s ^ p' / θ s ^ (p' / p.toReal)) *
                      ((weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) / denom ^ p' *
                        weightAbsProd φ (α (idx s)) ξ ^ q) := by rw [h1]; ring
              _ = Real.exp (-p' * S₀) * lam s *
                    ((weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) / denom ^ p' *
                      weightAbsProd φ (α (idx s)) ξ ^ q) := by rw [h_lam_coeff]
              _ = Real.exp (-p' * S₀) *
                    ((weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) / denom ^ p' *
                      (lam s * weightAbsProd φ (α (idx s)) ξ ^ q)) := by ring
        calc
          ∑ s : Fin l,
              δ (idx s) ^ p' * ‖optimalMultiplierWitness p φ α δ α₀ idx θ s ξ‖ ^ p' /
                θ s ^ (p' / p.toReal)
              ≤ ∑ s : Fin l,
                  Real.exp (-p' * S₀) *
                    ((weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) / denom ^ p' *
                      (lam s * weightAbsProd φ (α (idx s)) ξ ^ q)) :=
                Finset.sum_le_sum fun s _ ↦ h_term_le s
          _ = Real.exp (-p' * S₀) *
                ((weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) / denom ^ p' * denom) := by
                simp_rw [← Finset.mul_sum]; rfl
          _ ≤ Real.exp (-p' * S₀) * (denom ^ (p' / q) / denom ^ p' * denom) := by
                have h_nonneg_pow : 0 ≤ weightAbsProd φ α₀ ξ ^ q :=
                  Real.rpow_nonneg (weightAbsProd_nonneg _ _ _) _
                have h_rpow : (weightAbsProd φ α₀ ξ ^ q) ^ (p' / q) ≤ denom ^ (p' / q) :=
                  Real.rpow_le_rpow h_nonneg_pow (h_conv ξ) (div_nonneg hpq.symm.nonneg hq_pos.le)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right h_rpow (Real.rpow_nonneg hdenom_pos.le _))
                    hdenom_pos.le)
                  (Real.exp_nonneg _)
          _ = Real.exp (-p' * S₀) * 1 := by
                congr 1
                have h_p'_sub : p' / q + 1 = p' := by
                  rw [hq_eq]; field_simp [hpq.ne_zero]; linarith [hpq.mul_eq_add]
                have hdenom_pow : denom ^ (p' / q) * denom = denom ^ p' := by
                  conv_lhs => rhs; rw [← Real.rpow_one denom]
                  rw [← Real.rpow_add hdenom_pos, h_p'_sub]
                calc
                  denom ^ (p' / q) / denom ^ p' * denom
                      = (denom ^ (p' / q) * denom) / denom ^ p' := by ring
                  _ = denom ^ p' / denom ^ p' := by rw [hdenom_pow]
                  _ = 1 := div_self (Real.rpow_pos_of_pos hdenom_pos _).ne'
          _ = Real.exp (-p' * S₀) := mul_one _

end OptimalWitness

/-! ### Theorem 1: Optimal Recovery Error, Optimal Multiplier Methods, and Equation (15) -/

section MainTheoremAndExtremalIdentity

/-- Optimal recovery error formula:
$E(\Lambda_0, W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta}), \delta) = e^{-S(\alpha^0)}$. -/
theorem optimalError_weightedClass_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    optimalError (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
      (obsOp hm (weightOp p φ α)) (obsDelta hm δ) =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  obtain ⟨η, a_hyp, l, idx, θ, hsupp, hsimp⟩ := exists_supportHyperplane_and_simplex (δ := δ) hα₀
  let a_simp := optimalMultiplierWitness p φ α δ α₀ idx θ
  have hcons := isMultiplierConsistency_optimalMultiplierWitness p φ hα hδ hsimp
  have hbound := isMultiplierBound_optimalMultiplierWitness p φ hα hδ hsupp hsimp
  let a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ := fun i ξ ↦
    if h : ∃ s : Fin l, Fin.castLE hm i = idx s then a_simp h.choose ξ else 0
  have ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s := by
    intro s i hcast
    have hex : ∃ t : Fin l, Fin.castLE hm i = idx t := ⟨s, hcast⟩
    have hchoose : hex.choose = s := idx.injective (hex.choose_spec.symm.trans hcast)
    exact Eventually.of_forall fun ξ ↦ by simp [a, hex, hchoose]
  have ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume := by
    intro i hi
    obtain ⟨s, hs⟩ := mem_activeObsIndices_iff.mp hi
    have hex : ∃ t : Fin l, Fin.castLE hm i = idx t := ⟨s, hs.symm⟩
    have hfun : a i = a_simp hex.choose := by ext ξ; simp [a, hex]
    rw [hfun]
    exact aestronglyMeasurable_optimalMultiplierWitness p hφ_cont α δ α₀ idx θ hex.choose
  have ha_top := memLp_top_obs_of_isMultiplierBound hδ hsimp.theta_pos hbound ha_meas ha_agree
  have hlow : ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) ≤
      optimalError (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
        (obsOp hm (weightOp p φ α)) (obsDelta hm δ) :=
    (le_supTargetNorm_weightOp_exp_neg_upperEnvelope p hφ_cont hφ_range hα hδ hα₀).trans
      (supTargetNorm_le_optimalError_constraintSet hm (weightTargetOp p hφ_cont hα hα₀)
        (weightOp p φ α) δ)
  have hup := methodError_linearWeightMethod_le p hm hφ_cont hα hδ hα₀ hsimp hcons hbound
    ha_agree ha_top
  exact (optimalError_eq_and_isOptimalMethod_of_bounds hlow hup).1

/-- Any linear multiplier recovery method on `activeObsIndices hm idx` induced by measurable
functions `a` agreeing a.e. with `a_simp` satisfying `IsMultiplierConsistency` and
`IsMultiplierBound` is optimal. -/
theorem isOptimalMethod_linearWeightMethod (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N m l : ℕ}
    (hm : m ≤ N) {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcons : IsMultiplierConsistency φ α α₀ idx a_simp)
    (hbound : IsMultiplierBound p δ (upperEnvelope α δ α₀) idx θ a_simp)
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s)
    (ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume) :
    IsOptimalMethod (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
      (obsOp hm (weightOp p φ α)) (obsDelta hm δ)
      (linearWeightMethod p (activeObsIndices hm idx) a ha_top) := by
  have hlow : ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) ≤
      optimalError (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
        (obsOp hm (weightOp p φ α)) (obsDelta hm δ) := by
    rw [optimalError_weightedClass_eq p hm hφ_cont hφ_range hα hδ hα₀]
  have hup := methodError_linearWeightMethod_le p hm hφ_cont hα hδ hα₀ hsimp hcons hbound
    ha_agree ha_top
  exact (optimalError_eq_and_isOptimalMethod_of_bounds hlow hup).2

/-- Existence of a Borel-measurable optimal multiplier family `(a_simp, a)`. -/
theorem exists_optimal_multiplier_family (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N m l : ℕ}
    (hm : m ≤ N) {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    ∃ (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ)
      (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ s, Measurable (a_simp s)) ∧
      (∀ i, Measurable (a i)) ∧
      IsMultiplierConsistency φ α α₀ idx a_simp ∧
      IsMultiplierBound p δ (upperEnvelope α δ α₀) idx θ a_simp ∧
      (∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) ∧
      ∃ ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume,
        IsOptimalMethod (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
          (obsOp hm (weightOp p φ α)) (obsDelta hm δ)
          (linearWeightMethod p (activeObsIndices hm idx) a ha_top) := by
  let a_simp := optimalMultiplierWitness p φ α δ α₀ idx θ
  let a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ := fun i ξ ↦
    if h : ∃ s : Fin l, Fin.castLE hm i = idx s then a_simp h.choose ξ else 0
  have hcons := isMultiplierConsistency_optimalMultiplierWitness p φ hα hδ hsimp
  have hbound := isMultiplierBound_optimalMultiplierWitness p φ hα hδ hsupp hsimp
  have ha_simp_meas : ∀ s, Measurable (a_simp s) := fun s ↦
    measurable_optimalMultiplierWitness p hφ_cont α δ α₀ idx θ s
  have ha_meas : ∀ i, Measurable (a i) := by
    intro i
    by_cases h : ∃ s : Fin l, Fin.castLE hm i = idx s
    · have hfun : a i = a_simp h.choose := by ext ξ; simp [a, h]
      rw [hfun]; exact ha_simp_meas h.choose
    · have hfun : a i = 0 := by ext ξ; simp [a, h]
      rw [hfun]; exact measurable_const
  have ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s := by
    intro s i hcast
    have hex : ∃ t : Fin l, Fin.castLE hm i = idx t := ⟨s, hcast⟩
    have hchoose : hex.choose = s := idx.injective (hex.choose_spec.symm.trans hcast)
    exact Eventually.of_forall fun ξ ↦ by simp [a, hex, hchoose]
  have ha_top := memLp_top_obs_of_isMultiplierBound hδ hsimp.theta_pos hbound
    (fun i _ ↦ (ha_meas i).aestronglyMeasurable) ha_agree
  refine ⟨a_simp, a, ha_simp_meas, ha_meas, hcons, hbound, ha_agree, ha_top, ?_⟩
  exact isOptimalMethod_linearWeightMethod p hm hφ_cont hφ_range hα hδ hα₀ hsimp
    hcons hbound ha_agree ha_top

/-- When $M = \emptyset$, the zero recovery method $\Phi(y) = 0$ is optimal. -/
theorem isOptimalMethod_zero_of_activeObsIndices_empty (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N m l : ℕ}
    (hm : m ≤ N) {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    (hempty : activeObsIndices hm idx = ∅) :
    IsOptimalMethod (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α m δ)
      (obsOp hm (weightOp p φ α)) (obsDelta hm δ)
      (0 : (Fin m → LpRd p d) → LpRd p d) := by
  obtain ⟨a_simp, a, -, -, hcons, hbound, ha_agree, ha_top, hopt⟩ :=
    exists_optimal_multiplier_family p hm hφ_cont hφ_range hα hδ hα₀ hsupp hsimp
  have hzero : linearWeightMethod p (activeObsIndices hm idx) a ha_top = 0 := by
    ext1 y
    apply Lp.ext
    filter_upwards [coeFn_linearWeightMethod p (activeObsIndices hm idx) a ha_top y,
      Lp.coeFn_zero ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ h1 h0
    rw [h1, Pi.zero_apply, h0, Pi.zero_apply, hempty, Finset.sum_empty]
  rwa [hzero] at hopt

/-- Extremal operator-norm evaluation:
$\sup_{\|\Lambda_j x\| \le \delta_j} \|\Lambda_0 x\| = e^{-S(\alpha^0)}$. -/
theorem supTargetNorm_weightOp_eq_exp_neg_upperEnvelope (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α) δ =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  refine le_antisymm ?_
    (le_supTargetNorm_weightOp_exp_neg_upperEnvelope p hφ_cont hφ_range hα hδ hα₀)
  calc
    supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α) δ
        ≤ optimalError (weightTargetOp p hφ_cont hα hα₀) (WeightedClass p φ α N δ)
            (obsOp le_rfl (weightOp p φ α)) (obsDelta le_rfl δ) :=
          supTargetNorm_le_optimalError_constraintSet le_rfl (weightTargetOp p hφ_cont hα hα₀)
            (weightOp p φ α) δ
    _ = ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) :=
          optimalError_weightedClass_eq p le_rfl hφ_cont hφ_range hα hδ hα₀

/-- Constrained-class supremum equality: for any $m \le N$,
$\sup_{x \in W_p^{\mathcal{A}}(\mathbb{R}^d, \bar{\delta}),\ \|\Lambda_i x\| \le \delta_i}
\|\Lambda_0 x\| = e^{-S(\alpha^0)}$. -/
theorem iSup_weightedClass_eq_exp_neg_upperEnvelope (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N m : ℕ}
    (hm : m ≤ N) {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    (⨆ (x ∈ WeightedClass p φ α m δ)
      (_ : ∀ i : Fin m, ‖obsOp hm (weightOp p φ α) i x‖ ≤ obsDelta hm δ i),
        ENNReal.ofReal ‖weightTargetOp p hφ_cont hα hα₀ x‖) =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  have heq : (⨆ (x ∈ WeightedClass p φ α m δ)
      (_ : ∀ i : Fin m, ‖obsOp hm (weightOp p φ α) i x‖ ≤ obsDelta hm δ i),
        ENNReal.ofReal ‖weightTargetOp p hφ_cont hα hα₀ x‖) =
      supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α) δ := by
    apply le_antisymm
    · refine iSup₂_le fun x hxW ↦ iSup_le fun hobs ↦ ?_
      exact le_supTargetNorm_of_le _ _ ((mem_constraintSet_and_obs_iff hm).mp ⟨hxW, hobs⟩)
    · refine iSup₂_le fun x hall ↦ ?_
      obtain ⟨hxW, hobs⟩ := (mem_constraintSet_and_obs_iff hm).mpr hall
      exact le_iSup₂_of_le x hxW (le_iSup_of_le hobs le_rfl)
  rw [heq]
  exact supTargetNorm_weightOp_eq_exp_neg_upperEnvelope p hφ_cont hφ_range hα hδ hα₀

/-- Simplex-product evaluation of the extremal operator-norm problem. -/
theorem supTargetNorm_weightOp_eq_simplex_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α) δ =
      ENNReal.ofReal (∏ s : Fin l, δ (idx s) ^ θ s) := by
  rw [supTargetNorm_weightOp_eq_exp_neg_upperEnvelope p hφ_cont hφ_range hα hδ hα₀,
    hsimp.exp_neg_upperEnvelope_eq_prod hδ hsupp]

/-- Primal-dual convex-combination minimum characterization of the extremal operator-norm problem.
-/
theorem supTargetNorm_weightOp_eq_sInf_convexComboProds (p : ℝ≥0∞) [Fact (1 ≤ p)] {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    supTargetNorm (weightTargetOp p hφ_cont hα hα₀) (weightOp p φ α) δ =
      ENNReal.ofReal (sInf (convexComboProds α δ α₀)) := by
  rw [supTargetNorm_weightOp_eq_exp_neg_upperEnvelope p hφ_cont hφ_range hα hδ hα₀,
    sInf_convexComboProds_eq_exp_neg_upperEnvelope hδ hα₀]

end MainTheoremAndExtremalIdentity

end Papers.arxiv_2504_09139
