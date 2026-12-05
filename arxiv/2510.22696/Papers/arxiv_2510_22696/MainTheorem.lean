module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan N. Mikhailov, "Lipschitz distance
   between clouds", arXiv:2510.22696, https://arxiv.org/abs/2510.22696. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22696.Preliminaries
public import Papers.arxiv_2510_22696.GeodesicPair

/-!
# Strict Positivity and Explicit Lower Bounds for the Lipschitz Distance Between $[\mathbb{R}]$
and $[\Delta_1]$

This module formalizes Section 3 of Ivan N. Mikhailov, *Lipschitz distance between clouds*
(`arXiv:2510.22696`):

1. Lemma `\ref{LipDefinition}` (`isEpsBijection_iff`, `lipschitzEDist_eq_zero_iff_eps_equiv`,
   `lipschitzEDist_ghCloud_eq_zero_iff`): characterization of zero extended Lipschitz distance
   in terms of $(1 \pm \varepsilon)$-bi-Lipschitz bijections for every $\varepsilon \in (0, 1)$.
2. Theorem `\ref{theorem: nonzeroLip}` (`case1_eps_lower_bound`, `case2_eps_lower_bound`,
   `exists_epsBijection_eps_lower_bound`, `lipschitzEDist_realCloud_boundedCloud_pos`): proof that
   $d_L([\mathbb{R}], [\Delta_1]) > 0$ via the two-case dichotomy on $f(\Delta_1) \neq \mathbb{R}$
   (giving $\varepsilon \ge 3 - 2\sqrt{2}$) and $f(\Delta_1) = \mathbb{R}$ (giving
   $\varepsilon \ge 1 / 3$).
3. Quantitative lower bounds (`log_four_sub_two_sqrt_two_le_lipschitzEDist`,
   `log_four_sub_two_sqrt_two_le_lipschitzEDist_symm`, sharp `half_log_two_le_lipschitzEDist`,
   `half_log_two_le_lipschitzEDist_symm`, and the paper's exact Corollary statement
   `log_four_thirds_le_lipschitzEDist`, `log_four_thirds_le_lipschitzEDist_symm`):
   $d_L([\Delta_1], [\mathbb{R}]) = d_L([\mathbb{R}], [\Delta_1]) \ge \frac{1}{2}\ln 2 \ge
   \ln(4 / 3) > \ln(4 - 2\sqrt{2}) > 0$.
4. Errata counterexamples (`errata_boundedCloud_half_max_counterexample` for the spurious factor
   of $\frac{1}{2}$ in the bounded-cloud diameter bound at `Lipschitz_ArXiv.tex` lines 310 and
   316, and `errata_min_exp_bound_counterexample` for the $\min$/$\max$ distortion slip at
   `Lipschitz_ArXiv.tex` line 323).

## Main declarations

* `Papers.arxiv_2510_22696.IsEpsBijection`, `Papers.arxiv_2510_22696.isEpsBijection_iff`:
  $(1 \pm \varepsilon)$-bi-Lipschitz distortion predicate on bijections.
* `Papers.arxiv_2510_22696.lipschitzEDist_eq_zero_iff_eps_equiv`,
  `Papers.arxiv_2510_22696.lipschitzEDist_ghCloud_eq_zero_iff`: Lemma `\ref{LipDefinition}`.
* `Papers.arxiv_2510_22696.case1_eps_lower_bound`,
  `Papers.arxiv_2510_22696.case2_eps_lower_bound`,
  `Papers.arxiv_2510_22696.exists_epsBijection_eps_lower_bound`,
  `Papers.arxiv_2510_22696.lipschitzEDist_realCloud_boundedCloud_pos`:
  Theorem `\ref{theorem: nonzeroLip}`.
* `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist`,
  `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist_symm`: repaired
  $(1 \pm \varepsilon)$-distortion lower bounds.
* `Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist`,
  `Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist_symm`: sharp scaled geodesic-pair
  lower bounds $d_L([\Delta_1], [\mathbb{R}]) = d_L([\mathbb{R}], [\Delta_1]) \ge \frac{1}{2}\ln 2$.
* `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist`,
  `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist_symm`: exact Corollary lower
  bounds $d_L([\Delta_1], [\mathbb{R}]) = d_L([\mathbb{R}], [\Delta_1]) \ge \ln(4 / 3)$.
* `Papers.arxiv_2510_22696.errata_boundedCloud_half_max_counterexample`: counterexample to the
  spurious factor of $1 / 2$ in the bounded-cloud diameter bound.
* `Papers.arxiv_2510_22696.errata_min_exp_bound_counterexample`: counterexample to the
  $\min(e^\delta - 1, 1 - e^{-\delta}) \ge 1 / 3$ distortion inequality at $\delta = \ln(4 / 3)$.

## Source correspondence

* `\label{LipDefinition}` —
  `Papers.arxiv_2510_22696.lipschitzEDist_eq_zero_iff_eps_equiv`,
  `Papers.arxiv_2510_22696.lipschitzEDist_ghCloud_eq_zero_iff`.
* `\label{theorem: nonzeroLip}` —
  `Papers.arxiv_2510_22696.case1_eps_lower_bound`,
  `Papers.arxiv_2510_22696.case2_eps_lower_bound`,
  `Papers.arxiv_2510_22696.exists_epsBijection_eps_lower_bound`,
  `Papers.arxiv_2510_22696.lipschitzEDist_realCloud_boundedCloud_pos`.
* Corollary following `\label{theorem: nonzeroLip}` —
  `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist`,
  `Papers.arxiv_2510_22696.log_four_thirds_le_lipschitzEDist_symm` (proved via the sharp bound
  `Papers.arxiv_2510_22696.half_log_two_le_lipschitzEDist`), alongside
  `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist`,
  `Papers.arxiv_2510_22696.log_four_sub_two_sqrt_two_le_lipschitzEDist_symm`.

## Formalization Notes

See `README.md#formalization-notes`,
`Papers.arxiv_2510_22696.errata_boundedCloud_half_max_counterexample`, and
`Papers.arxiv_2510_22696.errata_min_exp_bound_counterexample`.
-/

universe u

public section

namespace Papers.arxiv_2510_22696

open scoped ENNReal NNReal
open Set

/-! ### Lemma `\ref{LipDefinition}`: Zero Extended Lipschitz Distance Characterization -/

/-- The $(1 \pm \varepsilon)$ metric distortion condition for a bijection `f : X ≃ Y`
(`\eqref{LipIneq}`). -/
def IsEpsBijection {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (f : X ≃ Y) : Prop :=
  ∀ x x' : X,
    (1 - ε) * dist x x' ≤ dist (f x) (f x') ∧
      dist (f x) (f x') ≤ (1 + ε) * dist x x'

@[simp]
theorem isEpsBijection_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (f : X ≃ Y) :
    IsEpsBijection ε f ↔
      ∀ x x' : X,
        (1 - ε) * dist x x' ≤ dist (f x) (f x') ∧
          dist (f x) (f x') ≤ (1 + ε) * dist x x' :=
  Iff.rfl

/-- Lemma `\ref{LipDefinition}` for arbitrary metric spaces: `Metric.lipschitzEDist X Y = 0` if
and only if for every $\varepsilon \in (0, 1)$, there exists a bijection `f : X ≃ Y` satisfying
both two-sided $(1 \pm \varepsilon)$ distortion inequalities. -/
theorem lipschitzEDist_eq_zero_iff_eps_equiv (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Metric.lipschitzEDist X Y = 0 ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ f : X ≃ Y,
        ∀ x x' : X,
          (1 - ε) * dist x x' ≤ dist (f x) (f x') ∧
          dist (f x) (f x') ≤ (1 + ε) * dist x x' ∧
          (1 - ε) * dist (f x) (f x') ≤ dist x x' ∧
          dist x x' ≤ (1 + ε) * dist (f x) (f x') := by
  constructor
  · intro h0 ε hε0 hε1
    set δ := min (Real.log (1 + ε)) (-Real.log (1 - ε))
    have h1ε_gt : 1 < 1 + ε := by linarith
    have h1mε_pos : 0 < 1 - ε := by linarith
    have h1mε_lt : 1 - ε < 1 := by linarith
    have hδ_pos : 0 < δ :=
      lt_min (Real.log_pos h1ε_gt) (neg_pos.mpr (Real.log_neg h1mε_pos h1mε_lt))
    have hlt : Metric.lipschitzEDist X Y < ENNReal.ofReal δ := by
      rw [h0]; exact ENNReal.ofReal_pos.mpr hδ_pos
    rw [Metric.lipschitzEDist_def, iInf_lt_iff] at hlt
    obtain ⟨f, hflt⟩ := hlt
    rw [Metric.bilipLogDist_def, iInf_lt_iff] at hflt
    obtain ⟨δ', hflt⟩ := hflt
    rw [iInf_lt_iff] at hflt
    obtain ⟨hδ'_nn, hflt⟩ := hflt
    rw [iInf_lt_iff] at hflt
    obtain ⟨hf_bounds, hδ'_lt⟩ := hflt
    have hδ'_lt_real : δ' < δ :=
      (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hδ'_lt
    have hexp_hi : Real.exp δ' ≤ 1 + ε := by
      calc Real.exp δ' ≤ Real.exp δ := Real.exp_le_exp.mpr hδ'_lt_real.le
        _ ≤ Real.exp (Real.log (1 + ε)) := Real.exp_le_exp.mpr (min_le_left _ _)
        _ = 1 + ε := Real.exp_log (by linarith)
    have hexp_lo : 1 - ε ≤ Real.exp (-δ') := by
      have hneg : -δ ≤ -δ' := neg_le_neg hδ'_lt_real.le
      have hlog : Real.log (1 - ε) ≤ -δ := by
        have hmin : δ ≤ -Real.log (1 - ε) := min_le_right _ _
        linarith
      calc 1 - ε = Real.exp (Real.log (1 - ε)) := (Real.exp_log h1mε_pos).symm
        _ ≤ Real.exp (-δ) := Real.exp_le_exp.mpr hlog
        _ ≤ Real.exp (-δ') := Real.exp_le_exp.mpr hneg
    refine ⟨f, fun x x' ↦ ?_⟩
    have h1 : (1 - ε) * dist x x' ≤ dist (f x) (f x') := by
      calc (1 - ε) * dist x x' ≤ Real.exp (-δ') * dist x x' :=
            mul_le_mul_of_nonneg_right hexp_lo dist_nonneg
        _ ≤ dist (f x) (f x') := (hf_bounds x x').1
    have h2 : dist (f x) (f x') ≤ (1 + ε) * dist x x' := by
      calc dist (f x) (f x') ≤ Real.exp δ' * dist x x' := (hf_bounds x x').2
        _ ≤ (1 + ε) * dist x x' := mul_le_mul_of_nonneg_right hexp_hi dist_nonneg
    have h3 : (1 - ε) * dist (f x) (f x') ≤ dist x x' := by
      calc (1 - ε) * dist (f x) (f x') ≤ Real.exp (-δ') * dist (f x) (f x') :=
            mul_le_mul_of_nonneg_right hexp_lo dist_nonneg
        _ ≤ Real.exp (-δ') * (Real.exp δ' * dist x x') :=
            mul_le_mul_of_nonneg_left (hf_bounds x x').2 (Real.exp_pos _).le
        _ = (Real.exp (-δ') * Real.exp δ') * dist x x' := by ring
        _ = dist x x' := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h4 : dist x x' ≤ (1 + ε) * dist (f x) (f x') := by
      calc dist x x' = (Real.exp δ' * Real.exp (-δ')) * dist x x' := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp δ' * (Real.exp (-δ') * dist x x') := by ring
        _ ≤ Real.exp δ' * dist (f x) (f x') :=
            mul_le_mul_of_nonneg_left (hf_bounds x x').1 (Real.exp_pos _).le
        _ ≤ (1 + ε) * dist (f x) (f x') :=
            mul_le_mul_of_nonneg_right hexp_hi dist_nonneg
    exact ⟨h1, h2, h3, h4⟩
  · intro h
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun r hr _ ↦ ?_
    rw [zero_add]
    have hr_real : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
    set ε := min (min (1 - Real.exp (-(r : ℝ))) (Real.exp (r : ℝ) - 1)) (1 / 2)
    have hexp_neg_lt : Real.exp (-(r : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr_real)
    have hexp_pos_gt : 1 < Real.exp (r : ℝ) := Real.one_lt_exp_iff.mpr hr_real
    have hε0 : 0 < ε :=
      lt_min (lt_min (sub_pos.mpr hexp_neg_lt) (sub_pos.mpr hexp_pos_gt)) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨f, hf⟩ := h ε hε0 hε1
    calc Metric.lipschitzEDist X Y ≤ Metric.bilipLogDist f :=
          Metric.lipschitzEDist_le_bilipLogDist f
      _ ≤ ENNReal.ofReal (r : ℝ) := by
          refine Metric.bilipLogDist_le_ofReal hr_real.le fun x x' ↦ ?_
          have hlo : Real.exp (-(r : ℝ)) ≤ 1 - ε := by
            have : ε ≤ 1 - Real.exp (-(r : ℝ)) := (min_le_left _ _).trans (min_le_left _ _)
            linarith
          have hhi : 1 + ε ≤ Real.exp (r : ℝ) := by
            have : ε ≤ Real.exp (r : ℝ) - 1 := (min_le_left _ _).trans (min_le_right _ _)
            linarith
          refine ⟨?_, ?_⟩
          · calc Real.exp (-(r : ℝ)) * dist x x' ≤ (1 - ε) * dist x x' :=
                  mul_le_mul_of_nonneg_right hlo dist_nonneg
              _ ≤ dist (f x) (f x') := (hf x x').1
          · calc dist (f x) (f x') ≤ (1 + ε) * dist x x' := (hf x x').2.1
              _ ≤ Real.exp (r : ℝ) * dist x x' := mul_le_mul_of_nonneg_right hhi dist_nonneg
      _ = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal

/-- Lemma `\ref{LipDefinition}` instantiated on Gromov–Hausdorff clouds
`Metric.GHCloud.{u} X₀` and `Metric.GHCloud.{u} Y₀`. -/
theorem lipschitzEDist_ghCloud_eq_zero_iff (X₀ Y₀ : Type u)
    [MetricSpace X₀] [MetricSpace Y₀] :
    Metric.lipschitzEDist (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀) = 0 ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ f : Metric.GHCloud.{u} X₀ ≃ Metric.GHCloud.{u} Y₀,
        ∀ x x' : Metric.GHCloud.{u} X₀,
          (1 - ε) * dist x x' ≤ dist (f x) (f x') ∧
          dist (f x) (f x') ≤ (1 + ε) * dist x x' ∧
          (1 - ε) * dist (f x) (f x') ≤ dist x x' ∧
          dist x x' ≤ (1 + ε) * dist (f x) (f x') :=
  lipschitzEDist_eq_zero_iff_eps_equiv (Metric.GHCloud.{u} X₀) (Metric.GHCloud.{u} Y₀)

/-! ### Scaling on `Metric.GHCloud.{u} (ULift.{u} ℝ)` and Theorem `\ref{theorem: nonzeroLip}` -/

section NonzeroLip

private noncomputable def scaledULiftRealIsometryEquiv (c : ℝ≥0) (hc : 0 < c) :
    Metric.ScaledMetric c (ULift.{u} ℝ) ≃ᵢ ULift.{u} ℝ where
  toFun p := ⟨(c : ℝ) * p.val.down⟩
  invFun y := ⟨⟨y.down / (c : ℝ)⟩⟩
  left_inv p := by
    ext
    exact mul_div_cancel_left₀ p.val.down (NNReal.coe_ne_zero.mpr hc.ne')
  right_inv y := by
    ext
    exact mul_div_cancel₀ y.down (NNReal.coe_ne_zero.mpr hc.ne')
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [Metric.ScaledMetric.dist_mk, ULift.dist_eq, ULift.dist_eq, Real.dist_eq, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg]

private noncomputable def scaleRealCloud (c : ℝ≥0) (hc : 0 < c)
    (Y : Metric.GHCloud.{u} (ULift.{u} ℝ)) : Metric.GHCloud.{u} (ULift.{u} ℝ) :=
  have : NeZero c := ⟨hc.ne'⟩
  have hfin : Metric.correspondenceEGHDist
      (Metric.ScaledMetric c (Quotient.out Y).1.Carrier) (ULift.{u} ℝ) < ⊤ := by
    rw [Metric.correspondenceEGHDist_congr_right (scaledULiftRealIsometryEquiv c hc).symm,
      Metric.correspondenceEGHDist_scaledMetric]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (Quotient.out Y).2
  Metric.GHCloud.mkOfFinite (Metric.ScaledMetric c (Quotient.out Y).1.Carrier) hfin

private lemma dist_scaleRealCloud_basepoint (c : ℝ≥0) (hc : 0 < c)
    (Y : Metric.GHCloud.{u} (ULift.{u} ℝ)) :
    dist (scaleRealCloud c hc Y) Metric.GHCloud.basepoint =
      (c : ℝ) * dist Y Metric.GHCloud.basepoint := by
  have : NeZero c := ⟨hc.ne'⟩
  have hY : dist Y Metric.GHCloud.basepoint =
      (Metric.correspondenceEGHDist (Quotient.out Y).1.Carrier (ULift.{u} ℝ)).toReal := by
    have hout : Y = Quotient.mk (Metric.ghCloudSetoid (ULift.{u} ℝ)) (Quotient.out Y) :=
      (Quotient.out_eq Y).symm
    conv_lhs => rw [hout]
    rw [Metric.GHCloud.basepoint_def]
    rfl
  rw [hY]
  dsimp only [scaleRealCloud]
  rw [Metric.GHCloud.basepoint_def, Metric.GHCloud.dist_mkOfFinite,
    Metric.correspondenceEGHDist_congr_right (scaledULiftRealIsometryEquiv c hc).symm,
    Metric.correspondenceEGHDist_scaledMetric, ENNReal.toReal_mul, ENNReal.coe_toReal]

private lemma dist_scaleRealCloud (c : ℝ≥0) (hc : 0 < c)
    (Y₁ Y₂ : Metric.GHCloud.{u} (ULift.{u} ℝ)) :
    dist (scaleRealCloud c hc Y₁) (scaleRealCloud c hc Y₂) =
      (c : ℝ) * dist Y₁ Y₂ := by
  have : NeZero c := ⟨hc.ne'⟩
  dsimp only [scaleRealCloud]
  rw [Metric.GHCloud.dist_mkOfFinite, Metric.correspondenceEGHDist_scaledMetric,
    ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hY : dist Y₁ Y₂ =
      (Metric.correspondenceEGHDist
        (Quotient.out Y₁).1.Carrier (Quotient.out Y₂).1.Carrier).toReal := by
    have h1 : Y₁ = Quotient.mk (Metric.ghCloudSetoid (ULift.{u} ℝ)) (Quotient.out Y₁) :=
      (Quotient.out_eq Y₁).symm
    have h2 : Y₂ = Quotient.mk (Metric.ghCloudSetoid (ULift.{u} ℝ)) (Quotient.out Y₂) :=
      (Quotient.out_eq Y₂).symm
    conv_lhs => rw [h1, h2]
    rfl
  rw [hY]

/-- **Case 1** of Theorem `\ref{theorem: nonzeroLip}`: if a bijection
`f : Metric.BoundedGHCloud.{u} ≃ Metric.GHCloud.{u} (ULift.{u} ℝ)` has $(1 \pm \varepsilon)$
metric distortion ($0 < \varepsilon < 1$) and $f([\Delta_1]) \neq [\mathbb{R}]$, then
$\varepsilon \ge 3 - 2\sqrt{2} > 0$. -/
theorem case1_eps_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Metric.BoundedGHCloud.{u} ≃ Metric.GHCloud.{u} (ULift.{u} ℝ))
    (hf : IsEpsBijection ε f)
    (hfp : f Metric.GHCloud.basepoint ≠ Metric.GHCloud.basepoint) :
    3 - 2 * Real.sqrt 2 ≤ ε := by
  set Y : Metric.GHCloud.{u} (ULift.{u} ℝ) := f Metric.GHCloud.basepoint
  have hY_pos : 0 < dist Y Metric.GHCloud.basepoint := dist_pos.mpr hfp
  let two : ℝ≥0 := 2
  let half : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have htwo_pos : (0 : ℝ≥0) < two := by norm_num
  have hhalf_pos : (0 : ℝ≥0) < half := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have : NeZero two := ⟨htwo_pos.ne'⟩
  have : NeZero half := ⟨hhalf_pos.ne'⟩
  set Y₂ : Metric.GHCloud.{u} (ULift.{u} ℝ) := scaleRealCloud two htwo_pos Y
  have hY₂_ne : Y₂ ≠ Y := by
    intro heq
    have hd := congrArg (fun Z ↦ dist Z Metric.GHCloud.basepoint) heq
    rw [dist_scaleRealCloud_basepoint] at hd
    have htwo_coe : (two : ℝ) = 2 := rfl
    rw [htwo_coe] at hd
    linarith
  set X : Metric.BoundedGHCloud.{u} := f.symm Y₂
  have hX_ne : X ≠ Metric.GHCloud.basepoint := by
    intro hXeq
    have : f X = Y := congrArg f hXeq
    rw [f.apply_symm_apply] at this
    exact hY₂_ne this
  have hX_pos : 0 < dist X Metric.GHCloud.basepoint := dist_pos.mpr hX_ne
  set ρ : ℝ := dist X Metric.GHCloud.basepoint / 2
  have hρ_pos : 0 < ρ := half_pos hX_pos
  have hX_bp : dist X Metric.GHCloud.basepoint = 2 * ρ := by ring
  let X₁' : Metric.BoundedGHCloud.{u} :=
    Metric.BoundedGHCloud.homothety (X, ⟨1 / 2, by norm_num⟩)
  let X₂' : Metric.BoundedGHCloud.{u} :=
    Metric.BoundedGHCloud.homothety (X, ⟨3 / 2, by norm_num⟩)
  have hd_X_X₁' : dist X X₁' = ρ := by
    have h := Metric.BoundedGHCloud.dist_homothety_eq X 1 ⟨1 / 2, by norm_num⟩
    rw [Metric.BoundedGHCloud.homothety_one] at h
    rw [h, hX_bp]
    change |1 - (1 / 2 : ℝ)| * (2 * ρ) = ρ
    norm_num
    ring
  have hd_X_X₂' : dist X X₂' = ρ := by
    have h := Metric.BoundedGHCloud.dist_homothety_eq X 1 ⟨3 / 2, by norm_num⟩
    rw [Metric.BoundedGHCloud.homothety_one] at h
    rw [h, hX_bp]
    change |1 - (3 / 2 : ℝ)| * (2 * ρ) = ρ
    norm_num
    ring
  have hd_X₁'_X₂' : dist X₁' X₂' = 2 * ρ := by
    have h := Metric.BoundedGHCloud.dist_homothety_eq X
      ⟨1 / 2, by norm_num⟩ ⟨3 / 2, by norm_num⟩
    rw [h, hX_bp]
    change |(1 / 2 : ℝ) - (3 / 2 : ℝ)| * (2 * ρ) = 2 * ρ
    norm_num
  set W₁ : Metric.GHCloud.{u} (ULift.{u} ℝ) := f X₁'
  set W₂ : Metric.GHCloud.{u} (ULift.{u} ℝ) := f X₂'
  have hW₁_le : dist Y₂ W₁ ≤ (1 + ε) * ρ := by
    have h := (hf X X₁').2
    rw [f.apply_symm_apply, hd_X_X₁'] at h
    exact h
  have hW₂_le : dist Y₂ W₂ ≤ (1 + ε) * ρ := by
    have h := (hf X X₂').2
    rw [f.apply_symm_apply, hd_X_X₂'] at h
    exact h
  have hW₁₂_ge : (1 - ε) * (2 * ρ) ≤ dist W₁ W₂ := by
    have h := (hf X₁' X₂').1
    rwa [hd_X₁'_X₂'] at h
  set Y₁ : Metric.GHCloud.{u} (ULift.{u} ℝ) := scaleRealCloud half hhalf_pos W₁
  set Y₂' : Metric.GHCloud.{u} (ULift.{u} ℝ) := scaleRealCloud half hhalf_pos W₂
  have hhalf_coe : (half : ℝ) = 1 / 2 := rfl
  have hhalf_Y₂ : scaleRealCloud half hhalf_pos Y₂ = Y := by
    dsimp only [Y₂, scaleRealCloud]
    set M := (Quotient.out Y).1.Carrier
    set Q₂ : {N : Metric.NonemptyMetricSpace.{u} //
        Metric.correspondenceEGHDist N.Carrier (ULift.{u} ℝ) < ⊤} :=
      Quotient.out (@Metric.GHCloud.mkOfFinite (ULift.{u} ℝ) _ (Metric.ScaledMetric two M) _ _ _)
    have hq₂ : Metric.correspondenceEGHDist Q₂.1.Carrier (Metric.ScaledMetric two M) = 0 := by
      have hmk : Quotient.mk (Metric.ghCloudSetoid (ULift.{u} ℝ)) Q₂ =
          Metric.GHCloud.mkOfFinite (Metric.ScaledMetric two M) _ := Quotient.out_eq _
      exact Quotient.eq (r := Metric.ghCloudSetoid (ULift.{u} ℝ)) |>.mp hmk
    have hstep1 : Metric.correspondenceEGHDist (Metric.ScaledMetric half Q₂.1.Carrier)
        (Metric.ScaledMetric half (Metric.ScaledMetric two M)) = 0 := by
      rw [Metric.correspondenceEGHDist_scaledMetric, hq₂, mul_zero]
    let iso₂ : Metric.ScaledMetric half (Metric.ScaledMetric two M) ≃ᵢ M :=
      ⟨{ toFun := fun p ↦ p.val.val
         invFun := fun x ↦ ⟨⟨x⟩⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl },
       Isometry.of_dist_eq fun p q ↦ by
         rw [Metric.ScaledMetric.dist_mk, Metric.ScaledMetric.dist_mk, ← mul_assoc]
         have h1 : (half : ℝ) * (two : ℝ) = 1 := by norm_num [hhalf_coe]
         rw [h1, one_mul]⟩
    have hstep2 : Metric.correspondenceEGHDist
        (Metric.ScaledMetric half (Metric.ScaledMetric two M)) M = 0 :=
      Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv iso₂
    have hzero : Metric.correspondenceEGHDist (Metric.ScaledMetric half Q₂.1.Carrier)
        (Quotient.out Y).1.Carrier = 0 :=
      le_antisymm ((Metric.correspondenceEGHDist_triangle _ _ _).trans
        (by rw [hstep1, hstep2, zero_add])) zero_le
    have hfin_half :
        Metric.correspondenceEGHDist (Metric.ScaledMetric half Q₂.1.Carrier) (ULift.{u} ℝ) < ⊤ :=
      (Metric.correspondenceEGHDist_triangle _ _ _).trans_lt
        (by rw [hzero, zero_add]; exact (Quotient.out Y).2)
    have hsound : Metric.GHCloud.mkOfFinite (Metric.ScaledMetric half Q₂.1.Carrier) hfin_half =
        Quotient.mk (Metric.ghCloudSetoid (ULift.{u} ℝ)) (Quotient.out Y) :=
      Quotient.sound (s := Metric.ghCloudSetoid (ULift.{u} ℝ)) hzero
    exact hsound.trans (Quotient.out_eq Y)
  have hY₁_dist : dist Y Y₁ ≤ ((1 + ε) / 2) * ρ := by
    rw [← hhalf_Y₂]
    dsimp only [Y₁]
    rw [dist_scaleRealCloud, hhalf_coe]
    linarith
  have hY₂'_dist : dist Y Y₂' ≤ ((1 + ε) / 2) * ρ := by
    rw [← hhalf_Y₂]
    dsimp only [Y₂']
    rw [dist_scaleRealCloud, hhalf_coe]
    linarith
  have hY₁₂'_dist : (1 - ε) * ρ ≤ dist Y₁ Y₂' := by
    dsimp only [Y₁, Y₂']
    rw [dist_scaleRealCloud, hhalf_coe]
    linarith
  set X₁ : Metric.BoundedGHCloud.{u} := f.symm Y₁
  set X₂ : Metric.BoundedGHCloud.{u} := f.symm Y₂'
  have hX₁_bp : (1 - ε) * dist X₁ Metric.GHCloud.basepoint ≤ ((1 + ε) / 2) * ρ := by
    have h := (hf X₁ Metric.GHCloud.basepoint).1
    rw [f.apply_symm_apply, dist_comm Y₁ Y] at h
    exact h.trans hY₁_dist
  have hX₂_bp : (1 - ε) * dist X₂ Metric.GHCloud.basepoint ≤ ((1 + ε) / 2) * ρ := by
    have h := (hf X₂ Metric.GHCloud.basepoint).1
    rw [f.apply_symm_apply, dist_comm Y₂' Y] at h
    exact h.trans hY₂'_dist
  have hX₁₂_ge : (1 - ε) * ρ ≤ (1 + ε) * dist X₁ X₂ := by
    have h := (hf X₁ X₂).2
    dsimp only [X₁, X₂] at h
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    exact hY₁₂'_dist.trans h
  have h_bdd : dist X₁ X₂ ≤
      max (dist X₁ Metric.GHCloud.basepoint) (dist X₂ Metric.GHCloud.basepoint) :=
    Metric.BoundedGHCloud.dist_le_max_dist_basepoint X₁ X₂
  have h_scaled_bdd : (1 - ε) * dist X₁ X₂ ≤ ((1 + ε) / 2) * ρ := by
    have h1mε_pos : 0 < 1 - ε := by linarith
    calc (1 - ε) * dist X₁ X₂
      _ ≤ (1 - ε) * max (dist X₁ Metric.GHCloud.basepoint) (dist X₂ Metric.GHCloud.basepoint) :=
            mul_le_mul_of_nonneg_left h_bdd h1mε_pos.le
      _ = max ((1 - ε) * dist X₁ Metric.GHCloud.basepoint)
            ((1 - ε) * dist X₂ Metric.GHCloud.basepoint) :=
            mul_max_of_nonneg _ _ h1mε_pos.le
      _ ≤ ((1 + ε) / 2) * ρ := max_le hX₁_bp hX₂_bp
  have h1pε_pos : 0 < 1 + ε := by linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hquad_ρ : (1 - ε) ^ 2 * ρ ≤ ((1 + ε) ^ 2 / 2) * ρ := by
    calc (1 - ε) ^ 2 * ρ = (1 - ε) * ((1 - ε) * ρ) := by ring
      _ ≤ (1 - ε) * ((1 + ε) * dist X₁ X₂) := mul_le_mul_of_nonneg_left hX₁₂_ge h1mε_pos.le
      _ = (1 + ε) * ((1 - ε) * dist X₁ X₂) := by ring
      _ ≤ (1 + ε) * (((1 + ε) / 2) * ρ) := mul_le_mul_of_nonneg_left h_scaled_bdd h1pε_pos.le
      _ = ((1 + ε) ^ 2 / 2) * ρ := by ring
  have hquad : ε ^ 2 - 6 * ε + 1 ≤ 0 := by
    have h2 : (1 - ε) ^ 2 ≤ (1 + ε) ^ 2 / 2 := le_of_mul_le_mul_right hquad_ρ hρ_pos
    linarith
  have hsq : (3 - ε) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (3 - ε) ^ 2 = (ε ^ 2 - 6 * ε + 1) + 8 := by ring
      _ ≤ 0 + 8 := by linarith
      _ = 4 * (Real.sqrt 2) ^ 2 := by rw [hsqrt]; norm_num
      _ = (2 * Real.sqrt 2) ^ 2 := by ring
  have habs : |3 - ε| ≤ |2 * Real.sqrt 2| := sq_le_sq.mp hsq
  rw [abs_of_pos (by linarith), abs_of_pos (by positivity)] at habs
  linarith

/-- **Case 2** of Theorem `\ref{theorem: nonzeroLip}`: if a bijection
`f : Metric.BoundedGHCloud.{u} ≃ Metric.GHCloud.{u} (ULift.{u} ℝ)` has $(1 \pm \varepsilon)$
metric distortion ($0 < \varepsilon < 1$) and $f([\Delta_1]) = [\mathbb{R}]$, then
$\varepsilon \ge 1 / 3$. -/
theorem case2_eps_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Metric.BoundedGHCloud.{u} ≃ Metric.GHCloud.{u} (ULift.{u} ℝ))
    (hf : IsEpsBijection ε f)
    (hfp : f Metric.GHCloud.basepoint = Metric.GHCloud.basepoint) :
    1 / 3 ≤ ε := by
  obtain ⟨X, Y, hXr, hYr, hXY⟩ := exists_symmetric_realCloud_geodesic_pair.{u}
  set X₁ : Metric.BoundedGHCloud.{u} := f.symm X
  set X₂ : Metric.BoundedGHCloud.{u} := f.symm Y
  have hX₁_bp : (1 - ε) * dist X₁ Metric.GHCloud.basepoint ≤ 1 / 2 := by
    have h := (hf X₁ Metric.GHCloud.basepoint).1
    rw [f.apply_symm_apply, hfp, hXr] at h
    exact h
  have hX₂_bp : (1 - ε) * dist X₂ Metric.GHCloud.basepoint ≤ 1 / 2 := by
    have h := (hf X₂ Metric.GHCloud.basepoint).1
    rw [f.apply_symm_apply, hfp, hYr] at h
    exact h
  have hX₁₂_ge : 1 ≤ (1 + ε) * dist X₁ X₂ := by
    have h := (hf X₁ X₂).2
    rw [f.apply_symm_apply, f.apply_symm_apply, hXY] at h
    exact h
  have h_bdd : dist X₁ X₂ ≤
      max (dist X₁ Metric.GHCloud.basepoint) (dist X₂ Metric.GHCloud.basepoint) :=
    Metric.BoundedGHCloud.dist_le_max_dist_basepoint X₁ X₂
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1pε_pos : 0 < 1 + ε := by linarith
  have h_scaled_bdd : (1 - ε) * dist X₁ X₂ ≤ 1 / 2 := by
    calc (1 - ε) * dist X₁ X₂
      _ ≤ (1 - ε) * max (dist X₁ Metric.GHCloud.basepoint) (dist X₂ Metric.GHCloud.basepoint) :=
            mul_le_mul_of_nonneg_left h_bdd h1mε_pos.le
      _ = max ((1 - ε) * dist X₁ Metric.GHCloud.basepoint)
            ((1 - ε) * dist X₂ Metric.GHCloud.basepoint) :=
            mul_max_of_nonneg _ _ h1mε_pos.le
      _ ≤ 1 / 2 := max_le hX₁_bp hX₂_bp
  nlinarith

/-- Unified distortion bound across Cases 1 and 2: any $(1 \pm \varepsilon)$-bi-Lipschitz
bijection `Metric.BoundedGHCloud.{u} ≃ Metric.GHCloud.{u} (ULift.{u} ℝ)` with
$0 < \varepsilon < 1$ satisfies $3 - 2\sqrt{2} \le \varepsilon$. -/
theorem exists_epsBijection_eps_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Metric.BoundedGHCloud.{u} ≃ Metric.GHCloud.{u} (ULift.{u} ℝ))
    (hf : IsEpsBijection ε f) :
    3 - 2 * Real.sqrt 2 ≤ ε := by
  by_cases hfp : f Metric.GHCloud.basepoint = Metric.GHCloud.basepoint
  · have h13 : 1 / 3 ≤ ε := case2_eps_lower_bound hε0 hε1 f hf hfp
    have hsqrt : 8 / 3 ≤ 2 * Real.sqrt 2 := by
      have hsq : (8 / 3 : ℝ) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (8 / 3 : ℝ) ^ 2 = 64 / 9 := by norm_num
          _ ≤ 4 * (Real.sqrt 2) ^ 2 := by rw [hs]; norm_num
          _ = (2 * Real.sqrt 2) ^ 2 := by ring
      have habs := sq_le_sq.mp hsq
      rw [abs_of_pos (by norm_num), abs_of_pos (by positivity)] at habs
      exact habs
    linarith
  · exact case1_eps_lower_bound hε0 hε1 f hf hfp

/-- Repaired Corollary to Theorem `\ref{theorem: nonzeroLip}`:
$d_L([\Delta_1], [\mathbb{R}]) \ge \ln(4 - 2\sqrt{2}) > 0$. -/
theorem log_four_sub_two_sqrt_two_le_lipschitzEDist :
    ENNReal.ofReal (Real.log (4 - 2 * Real.sqrt 2)) ≤
      Metric.lipschitzEDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} (ULift.{u} ℝ)) := by
  by_contra! hlt
  have hsqrt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at habs
    exact habs
  have hlog_pos : 0 < Real.log (4 - 2 * Real.sqrt 2) := Real.log_pos (by linarith)
  rw [Metric.lipschitzEDist_def, iInf_lt_iff] at hlt
  obtain ⟨f, hflt⟩ := hlt
  rw [Metric.bilipLogDist_def, iInf_lt_iff] at hflt
  obtain ⟨δ', hflt⟩ := hflt
  rw [iInf_lt_iff] at hflt
  obtain ⟨hδ'_nn, hflt⟩ := hflt
  rw [iInf_lt_iff] at hflt
  obtain ⟨hf_bounds, hδ'_lt⟩ := hflt
  have hδ'_lt_real : δ' < Real.log (4 - 2 * Real.sqrt 2) :=
    (ENNReal.ofReal_lt_ofReal_iff hlog_pos).mp hδ'_lt
  set δ : ℝ := max δ' (Real.log (4 - 2 * Real.sqrt 2) / 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (half_pos hlog_pos) (le_max_right _ _)
  have hδ'_le : δ' ≤ δ := le_max_left _ _
  have hδ_lt : δ < Real.log (4 - 2 * Real.sqrt 2) := max_lt hδ'_lt_real (half_lt_self hlog_pos)
  set ε : ℝ := max (1 - Real.exp (-δ)) (Real.exp δ - 1)
  have hε0 : 0 < ε := lt_of_lt_of_le
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ_pos)) (le_max_right _ _)
  have hexp_lt : Real.exp δ < 4 - 2 * Real.sqrt 2 := by
    calc Real.exp δ < Real.exp (Real.log (4 - 2 * Real.sqrt 2)) :=
          Real.exp_lt_exp.mpr hδ_lt
      _ = 4 - 2 * Real.sqrt 2 := Real.exp_log (by linarith)
  have hexp_neg_gt : 2 * Real.sqrt 2 - 2 < Real.exp (-δ) := by
    rw [Real.exp_neg]
    have hprod : (4 - 2 * Real.sqrt 2) * ((2 + Real.sqrt 2) / 4) = 1 := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (4 - 2 * Real.sqrt 2) * ((2 + Real.sqrt 2) / 4) = 2 - (Real.sqrt 2) ^ 2 / 2 := by ring
        _ = 1 := by linarith
    have hsqrt7 : 7 * Real.sqrt 2 < 10 := by
      have hsq : (7 * Real.sqrt 2) ^ 2 < (10 : ℝ) ^ 2 := by
        have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (7 * Real.sqrt 2) ^ 2 = 49 * (Real.sqrt 2) ^ 2 := by ring
          _ < 100 := by rw [hs]; norm_num
          _ = (10 : ℝ) ^ 2 := by norm_num
      have habs := sq_lt_sq.mp hsq
      rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at habs
      exact habs
    calc 2 * Real.sqrt 2 - 2 < (2 + Real.sqrt 2) / 4 := by linarith
      _ = (4 - 2 * Real.sqrt 2)⁻¹ := by
          rw [inv_eq_one_div, eq_div_iff (by linarith), mul_comm]; exact hprod
      _ < (Real.exp δ)⁻¹ := inv_strictAnti₀ (Real.exp_pos δ) hexp_lt
  have hε_lt_bound : ε < 3 - 2 * Real.sqrt 2 := by
    refine max_lt ?_ ?_ <;> linarith
  have hε1 : ε < 1 := by
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    linarith
  have hf_eps : IsEpsBijection ε f := fun x x' ↦ by
    have hlo : 1 - ε ≤ Real.exp (-δ') := by
      have h1 : 1 - Real.exp (-δ) ≤ ε := le_max_left _ _
      have h1' : 1 - ε ≤ Real.exp (-δ) := by linarith
      exact h1'.trans (Real.exp_le_exp.mpr (neg_le_neg hδ'_le))
    have hhi : Real.exp δ' ≤ 1 + ε := by
      have h1 : Real.exp δ - 1 ≤ ε := le_max_right _ _
      have h1' : Real.exp δ ≤ 1 + ε := by linarith
      exact (Real.exp_le_exp.mpr hδ'_le).trans h1'
    refine ⟨?_, ?_⟩
    · calc (1 - ε) * dist x x' ≤ Real.exp (-δ') * dist x x' :=
            mul_le_mul_of_nonneg_right hlo dist_nonneg
        _ ≤ dist (f x) (f x') := (hf_bounds x x').1
    · calc dist (f x) (f x') ≤ Real.exp δ' * dist x x' := (hf_bounds x x').2
        _ ≤ (1 + ε) * dist x x' := mul_le_mul_of_nonneg_right hhi dist_nonneg
  have hge := exists_epsBijection_eps_lower_bound hε0 hε1 f hf_eps
  linarith

/-- Symmetric lower bound $d_L([\mathbb{R}], [\Delta_1]) \ge \ln(4 - 2\sqrt{2}) > 0$. -/
theorem log_four_sub_two_sqrt_two_le_lipschitzEDist_symm :
    ENNReal.ofReal (Real.log (4 - 2 * Real.sqrt 2)) ≤
      Metric.lipschitzEDist (Metric.GHCloud.{u} (ULift.{u} ℝ)) Metric.BoundedGHCloud.{u} := by
  rw [Metric.lipschitzEDist_comm]
  exact log_four_sub_two_sqrt_two_le_lipschitzEDist

/-- **Theorem `\ref{theorem: nonzeroLip}`**: the extended Lipschitz distance between the
Gromov–Hausdorff cloud of the real line $[\mathbb{R}]$ and the bounded cloud $[\Delta_1]$ is
strictly positive: $d_L([\mathbb{R}], [\Delta_1]) > 0$. -/
theorem lipschitzEDist_realCloud_boundedCloud_pos :
    0 < Metric.lipschitzEDist (Metric.GHCloud.{u} (ULift.{u} ℝ)) Metric.BoundedGHCloud.{u} := by
  have hsqrt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have habs := sq_lt_sq.mp hsq
    rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at habs
    exact habs
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log (4 - 2 * Real.sqrt 2)) :=
    ENNReal.ofReal_pos.mpr (Real.log_pos (by linarith))
  exact lt_of_lt_of_le hpos log_four_sub_two_sqrt_two_le_lipschitzEDist_symm

/-- Sharp lower bound on the extended Lipschitz distance between the bounded cloud and the real
line cloud: $d_L([\Delta_1], [\mathbb{R}]) \ge \frac{1}{2} \ln 2$. -/
theorem half_log_two_le_lipschitzEDist :
    ENNReal.ofReal (Real.log 2 / 2) ≤
      Metric.lipschitzEDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} (ULift.{u} ℝ)) := by
  simp only [Metric.lipschitzEDist_def, Metric.bilipLogDist_def]
  refine le_iInf fun f ↦ le_iInf fun δ ↦ le_iInf fun _ ↦ le_iInf fun hf ↦
    ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  have hexp : Real.exp (2 * δ) < 2 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (by norm_num))
  set Y : Metric.GHCloud.{u} (ULift.{u} ℝ) := f Metric.GHCloud.basepoint
  set d : ℝ := dist Y Metric.GHCloud.basepoint
  obtain ⟨Z, W, hZ, hW, hZW⟩ := exists_symmetric_realCloud_geodesic_pair.{u}
  have hden_pos : 0 < 1 - Real.exp (2 * δ) / 2 := by linarith
  set r : ℝ := Real.exp (2 * δ) * d / (1 - Real.exp (2 * δ) / 2) + 1
  have hr_pos : 0 < r := by positivity
  have h_strict : Real.exp (2 * δ) * (r / 2 + d) < r := by
    have hr_mul : r * (1 - Real.exp (2 * δ) / 2) =
        Real.exp (2 * δ) * d + (1 - Real.exp (2 * δ) / 2) := by
      dsimp only [r]; rw [add_mul, div_mul_cancel₀ _ hden_pos.ne', one_mul]
    linarith [show Real.exp (2 * δ) * (r / 2 + d) = r - (1 - Real.exp (2 * δ) / 2) by
      linear_combination -hr_mul]
  let R : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hR_pos : (0 : ℝ≥0) < R := hr_pos
  set Y₁ : Metric.GHCloud.{u} (ULift.{u} ℝ) := scaleRealCloud R hR_pos Z
  set Y₂ : Metric.GHCloud.{u} (ULift.{u} ℝ) := scaleRealCloud R hR_pos W
  have hY₁_bp : dist Y₁ Metric.GHCloud.basepoint = r / 2 := by
    dsimp only [Y₁]; rw [dist_scaleRealCloud_basepoint, hZ]; change r * (1 / 2) = r / 2; ring
  have hY₂_bp : dist Y₂ Metric.GHCloud.basepoint = r / 2 := by
    dsimp only [Y₂]; rw [dist_scaleRealCloud_basepoint, hW]; change r * (1 / 2) = r / 2; ring
  have hY₁₂ : dist Y₁ Y₂ = r := by
    dsimp only [Y₁, Y₂]; rw [dist_scaleRealCloud, hZW]; change r * 1 = r; ring
  have hY₁_Y : dist Y₁ Y ≤ r / 2 + d :=
    (dist_triangle _ Metric.GHCloud.basepoint _).trans_eq (by rw [hY₁_bp, dist_comm _ Y])
  have hY₂_Y : dist Y₂ Y ≤ r / 2 + d :=
    (dist_triangle _ Metric.GHCloud.basepoint _).trans_eq (by rw [hY₂_bp, dist_comm _ Y])
  set X₁ : Metric.BoundedGHCloud.{u} := f.symm Y₁
  set X₂ : Metric.BoundedGHCloud.{u} := f.symm Y₂
  have hX₁_bp : Real.exp (-δ) * dist X₁ Metric.GHCloud.basepoint ≤ r / 2 + d := by
    have h := (hf X₁ Metric.GHCloud.basepoint).1; rw [f.apply_symm_apply] at h; exact h.trans hY₁_Y
  have hX₂_bp : Real.exp (-δ) * dist X₂ Metric.GHCloud.basepoint ≤ r / 2 + d := by
    have h := (hf X₂ Metric.GHCloud.basepoint).1; rw [f.apply_symm_apply] at h; exact h.trans hY₂_Y
  have hX₁₂_ge : r ≤ Real.exp δ * dist X₁ X₂ := by
    have h := (hf X₁ X₂).2; rw [f.apply_symm_apply, f.apply_symm_apply, hY₁₂] at h; exact h
  have h_scaled_bdd : Real.exp (-δ) * dist X₁ X₂ ≤ r / 2 + d := by
    have hexp_pos : 0 < Real.exp (-δ) := Real.exp_pos (-δ)
    calc Real.exp (-δ) * dist X₁ X₂
      _ ≤ Real.exp (-δ) * max (dist X₁ Metric.GHCloud.basepoint)
            (dist X₂ Metric.GHCloud.basepoint) :=
            mul_le_mul_of_nonneg_left (Metric.BoundedGHCloud.dist_le_max_dist_basepoint X₁ X₂)
              hexp_pos.le
      _ = max (Real.exp (-δ) * dist X₁ Metric.GHCloud.basepoint)
            (Real.exp (-δ) * dist X₂ Metric.GHCloud.basepoint) :=
            mul_max_of_nonneg _ _ hexp_pos.le
      _ ≤ r / 2 + d := max_le hX₁_bp hX₂_bp
  exact lt_irrefl r <| calc
    r ≤ Real.exp δ * dist X₁ X₂ := hX₁₂_ge
    _ = Real.exp (2 * δ) * (Real.exp (-δ) * dist X₁ X₂) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 * δ) * (r / 2 + d) :=
        mul_le_mul_of_nonneg_left h_scaled_bdd (Real.exp_pos (2 * δ)).le
    _ < r := h_strict

/-- Symmetric sharp lower bound $d_L([\mathbb{R}], [\Delta_1]) \ge \frac{1}{2} \ln 2$. -/
theorem half_log_two_le_lipschitzEDist_symm :
    ENNReal.ofReal (Real.log 2 / 2) ≤
      Metric.lipschitzEDist (Metric.GHCloud.{u} (ULift.{u} ℝ)) Metric.BoundedGHCloud.{u} := by
  rw [Metric.lipschitzEDist_comm]
  exact half_log_two_le_lipschitzEDist

private lemma log_four_thirds_le_half_log_two : Real.log (4 / 3) ≤ Real.log 2 / 2 := by
  have h2 : Real.log (4 / 3) + Real.log (4 / 3) ≤ Real.log 2 :=
    (Real.log_mul (by norm_num) (by norm_num)).symm.trans_le
      (Real.log_le_log (by norm_num) (by norm_num))
  linarith

/-- Lower bound on the extended Lipschitz distance between the bounded cloud and the real line
cloud: $d_L([\Delta_1], [\mathbb{R}]) \ge \ln(4 / 3)$. -/
theorem log_four_thirds_le_lipschitzEDist :
    ENNReal.ofReal (Real.log (4 / 3)) ≤
      Metric.lipschitzEDist Metric.BoundedGHCloud.{u} (Metric.GHCloud.{u} (ULift.{u} ℝ)) :=
  (ENNReal.ofReal_le_ofReal log_four_thirds_le_half_log_two).trans half_log_two_le_lipschitzEDist

/-- Symmetric lower bound $d_L([\mathbb{R}], [\Delta_1]) \ge \ln(4 / 3)$. -/
theorem log_four_thirds_le_lipschitzEDist_symm :
    ENNReal.ofReal (Real.log (4 / 3)) ≤
      Metric.lipschitzEDist (Metric.GHCloud.{u} (ULift.{u} ℝ)) Metric.BoundedGHCloud.{u} :=
  (ENNReal.ofReal_le_ofReal log_four_thirds_le_half_log_two).trans
    half_log_two_le_lipschitzEDist_symm

/-! ### Errata Counterexamples (`Lipschitz_ArXiv.tex`, lines 310, 316 & 323) -/

/-- Explicit bounded metric space counterexample to the spurious factor of $\frac{1}{2}$ in
`Lipschitz_ArXiv.tex` lines 310 and 316: for $X_1 = [0, 2]$ and $X_2 = \Delta_1$ (`PUnit`),
$d_{\mathrm{GH}}(X_1, X_2) = 1 > \frac{1}{2} = \frac{1}{2}\max\{d_{\mathrm{GH}}(X_1, \Delta_1),
d_{\mathrm{GH}}(X_2, \Delta_1)\}$. -/
theorem errata_boundedCloud_half_max_counterexample :
    Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) 2) PUnit.{1} = 1 ∧
      ENNReal.ofReal (1 / 2) *
        max (Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) 2) PUnit.{1})
          (Metric.correspondenceEGHDist PUnit.{1} PUnit.{1}) <
        Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) 2) PUnit.{1} := by
  have : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num⟩⟩
  have hdiam : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 2)) = 2 := by
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x _ y _ ↦ ?_
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      have hx := x.2
      have hy := y.2
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · have hle := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _)
        (Set.mem_univ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 2))
        (Set.mem_univ (⟨2, by norm_num⟩ : Set.Icc (0 : ℝ) 2))
      rw [Subtype.dist_eq, Real.dist_eq] at hle
      norm_num at hle
      exact hle
  have hd1 : Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) 2) PUnit.{1} = 1 := by
    rw [Metric.correspondenceEGHDist_punit_eq, hdiam]
    norm_num
  have hd2 : Metric.correspondenceEGHDist PUnit.{1} PUnit.{1} = 0 :=
    Metric.correspondenceEGHDist_self PUnit.{1}
  refine ⟨hd1, ?_⟩
  rw [hd1, hd2, max_eq_left zero_le_one, mul_one]
  exact ENNReal.ofReal_lt_one.mpr (by norm_num)

/-- Counterexample at $\delta = \ln(4 / 3)$ showing
$\min(e^\delta - 1, 1 - e^{-\delta}) = 1 / 4 < 1 / 3$. -/
theorem errata_min_exp_bound_counterexample :
    let δ := Real.log (4 / 3)
    min (Real.exp δ - 1) (1 - Real.exp (-δ)) = 1 / 4 ∧
      min (Real.exp δ - 1) (1 - Real.exp (-δ)) < 1 / 3 := by
  intro δ
  have hexp : Real.exp δ = 4 / 3 := Real.exp_log (by norm_num)
  have hexp_neg : Real.exp (-δ) = 3 / 4 := by rw [Real.exp_neg, hexp]; norm_num
  have hmin : min (Real.exp δ - 1) (1 - Real.exp (-δ)) = 1 / 4 := by
    rw [hexp, hexp_neg]; norm_num
  exact ⟨hmin, by rw [hmin]; norm_num⟩

end NonzeroLip

end Papers.arxiv_2510_22696
