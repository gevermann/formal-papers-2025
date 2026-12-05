module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Adhikary, Md Abu Talhamainuddin
   Ansary, Savin Treanta, "Global Descent Method for Non-convex Multi-objective Optimization
   Problems", arXiv:2507.22390 (v1), https://arxiv.org/abs/2507.22390v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22390.StandingBenchmarks

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Standing-Assumption Counterexamples for Section 3 Statement Repairs

This module establishes smooth standing-assumption counterexamples on `EuclideanSpace ℝ (Fin 2)`
(`n = 2`, `m = 2`) satisfying `IsStandingMOGDMSetup` for each repaired statement in Section 3 of
*Global Descent Method for Non-convex Multi-objective Optimization Problems* (`arXiv:2507.22390v1`),
under standard Lean axioms.

## Main declarations

- Anchor evaluation counterexample: `counterexample_theorem_c1_second_claim_at_anchor`.
- Non-critical directional descent counterexample: `counterexample_theorem_3_4_missing_P2_bound`.
- Pairwise norm-gap vs. coordinatewise-gap counterexample:
  `counterexample_eq2_2_norm_gap_standing`.
- Non-strict plateau superior-basin counterexample: `counterexample_theorem_3_6_nonstrict_plateau`.
- Local vs. global weak efficiency escape counterexample:
  `counterexample_theorem_3_6_not_global_weaklyEfficient`.

## Source correspondence

Anchored to `MOGDM.tex` (`arXiv:2507.22390v1`):
- Second claim of `\label{theorem_c1}` (line 382):
  `counterexample_theorem_c1_second_claim_at_anchor`.
- Non-critical directional descent `\label{Lemma3.4}` (lines 701–740):
  `counterexample_theorem_3_4_missing_P2_bound`.
- Norm gap Eq. (9) (`\label{eq2.2}`, lines 331–335, 980–983):
  `counterexample_eq2_2_norm_gap_standing`.
- Superior-basin escape `\label{theorem_3.6}` (lines 967–1050) and Definition 1 `(C3)`
  (`\label{def_mogdf}`, line 311): `counterexample_theorem_3_6_nonstrict_plateau`,
  `counterexample_theorem_3_6_not_global_weaklyEfficient`.

## Formalization Notes

All counterexamples satisfy `IsStandingMOGDMSetup θ z0 ℓ` on `EuclideanSpace ℝ (Fin 2)` (`m = 2`):
1. `counterexample_theorem_c1_second_claim_at_anchor` refutes `mogdf ... zDag < 0` at `z = zDag`
   in `\label{theorem_c1}` (repaired by `exists_mogdf_lt_zero_of_isWeaklyEfficient`).
2. `counterexample_theorem_3_4_missing_P2_bound` refutes `\label{Lemma3.4}` for both `c' = 0` and
   `c' > 0` without the `dirPos (idxEq ...)` bound (repaired by
   `isDescentDirection_mogdf_on_basinHat_of_dirPos`).
3. `counterexample_eq2_2_norm_gap_standing` refutes sufficiency of Eq. (9) for
   coordinatewise `τ`-progress (repaired by `IsCoordGapTau`).
4. `counterexample_theorem_3_6_nonstrict_plateau` and
   `counterexample_theorem_3_6_not_global_weaklyEfficient` refute arbitrary-radius superior-basin
   escape (and `IsMOGDF`) without strictness of `zDag2` and refute global weak efficiency of `z'`
   in `\label{theorem_3.6}` (repaired by `exists_localWeaklyEfficient_mogdf_near_better`).
-/

@[expose] public section

namespace Papers.arxiv_2507_22390

open Filter Topology
open scoped RealInnerProductSpace

/-! ### Private planar separable-potential infrastructure -/

section PlanarInfrastructure

private noncomputable def mkVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
@[simp] private lemma mkVec_zero (x y : ℝ) : mkVec x y 0 = x := rfl
@[simp] private lemma mkVec_one (x y : ℝ) : mkVec x y 1 = y := rfl
private lemma mkVec_eta (z : EuclideanSpace ℝ (Fin 2)) : mkVec (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl
private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]
private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma sq_sub_lt_of_mem_ball {z c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hz : z ∈ Metric.ball c r) : (z 0 - c 0) ^ 2 + (z 1 - c 1) ^ 2 < r ^ 2 := by
  have hd : ‖z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hn := norm_sq_fin2 (z - c); simp only [PiLp.sub_apply] at hn; nlinarith [norm_nonneg (z - c)]
private lemma mem_ball_of_norm_sq_eq {w c : EuclideanSpace ℝ (Fin 2)} {t r : ℝ}
    (ht : 0 ≤ t) (htr : t < r) (hsq : (w 0 - c 0) ^ 2 + (w 1 - c 1) ^ 2 = t ^ 2) :
    w ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hn := norm_sq_fin2 (w - c); simp only [PiLp.sub_apply] at hn
  have heq : ‖w - c‖ = t := by nlinarith [norm_nonneg (w - c)]
  rwa [heq]
private lemma abs_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  rw [← sq_abs] at h; nlinarith [abs_nonneg a]
private lemma abs_lt_of_sq_lt {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : |a| < b := by
  rw [← sq_abs] at h; nlinarith [abs_nonneg a]
private lemma contDiff_sq : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ 2) := contDiff_id.pow 2
private lemma hasDerivAt_sq (y : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * y) y :=
  ((hasDerivAt_id y).fun_pow 2).congr_deriv (by simp)
private lemma deriv_sq (y : ℝ) : deriv (fun u : ℝ ↦ u ^ 2) y = 2 * y := (hasDerivAt_sq y).deriv

private lemma star_of_antitone_monotone {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) {a b B : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hanti_d : ∀ s < a, deriv P s ≤ 0)
    (hmid : ∀ u ∈ Set.Icc a b, P u ≤ B) (hmono_d : ∀ s > b, 0 ≤ deriv P s) (x : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, P (t * x) ≤ max B (P x) := by
  rintro t ⟨ht0, ht1⟩; let u := t * x
  rcases lt_or_ge u a with hu_lt | hu_ge
  · have hx_le : x ≤ u := by
      have : x < 0 := by by_contra hnn; linarith [mul_nonneg ht0 (not_lt.mp hnn)]
      nlinarith
    have hanti : AntitoneOn P (Set.Iic a) :=
      antitoneOn_of_deriv_nonpos (convex_Iic a) hP.continuous.continuousOn
        (hP.differentiable one_ne_zero).differentiableOn fun s hs ↦ by
          rw [interior_Iic] at hs; exact hanti_d s hs
    exact (hanti (hx_le.trans hu_lt.le) hu_lt.le hx_le).trans (le_max_right _ _)
  · rcases le_or_gt u b with hu_leb | hu_gtb
    · exact (hmid u ⟨hu_ge, hu_leb⟩).trans (le_max_left _ _)
    · have hu_le_x : u ≤ x := by
        have : 0 < x := by
          by_contra hnp; linarith [mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.mp hnp)]
        nlinarith
      have hmono : MonotoneOn P (Set.Ici b) :=
        monotoneOn_of_deriv_nonneg (convex_Ici b) hP.continuous.continuousOn
          (hP.differentiable one_ne_zero).differentiableOn fun s hs ↦ by
            rw [interior_Ici] at hs; exact hmono_d s hs
      exact (hmono hu_gtb.le (hu_gtb.le.trans hu_le_x) hu_le_x).trans (le_max_right _ _)

private lemma continuous_mkVec {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t ↦ mkVec (f t) (g t)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> assumption)
private lemma contDiff_sep {P Q : ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ P (z 0) + Q (z 1)) :=
  (hP.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
    (hQ.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)
private lemma hasGradientAt_sep {P Q : ℝ → ℝ} {p' q' : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hP : HasDerivAt P p' (z 0)) (hQ : HasDerivAt Q q' (z 1)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ P (w 0) + Q (w 1)) (mkVec p' q') z := by
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ P (w 0))
      (p' • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z :=
    (hP.comp_hasFDerivAt z
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
      |>.congr_fderiv (by ext v; simp)
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ Q (w 1))
      (q' • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z :=
    (hQ.comp_hasFDerivAt z
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
      |>.congr_fderiv (by ext v; simp)
  rw [hasGradientAt_iff_hasFDerivAt]; refine (h0.add h1).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    inner_fin2, mkVec_zero, mkVec_one]; rfl

private def scaledObj (a₀ a₁ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ := ![a₀ * F z, a₁ * F z]
private lemma scaledObj_coeff_pos {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (j : Fin 2) :
    0 < (![a₀, a₁] : Fin 2 → ℝ) j := by fin_cases j <;> assumption
private lemma scaledObj_apply_eq (a₀ a₁ : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    scaledObj a₀ a₁ F z j = (![a₀, a₁] : Fin 2 → ℝ) j * F z := by fin_cases j <;> rfl
private lemma scaledObj_le_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} :
    scaledObj a₀ a₁ F z₁ ≤ scaledObj a₀ a₁ F z₂ ↔ F z₁ ≤ F z₂ :=
  ⟨fun h ↦ le_of_mul_le_mul_left (h 0) ha₀, fun h j ↦ by
    rw [scaledObj_apply_eq, scaledObj_apply_eq]
    exact mul_le_mul_of_nonneg_left h (scaledObj_coeff_pos ha₀ ha₁ j).le⟩
private lemma stronglyDominates_scaledObj_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} :
    Multiobjective.StronglyDominates (scaledObj a₀ a₁ F z₁) (scaledObj a₀ a₁ F z₂) ↔
      F z₁ < F z₂ := by
  rw [Multiobjective.stronglyDominates_iff]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (h 0) ha₀.le, fun h j ↦ by
    rw [scaledObj_apply_eq, scaledObj_apply_eq]
    exact mul_lt_mul_of_pos_left h (scaledObj_coeff_pos ha₀ ha₁ j)⟩
private lemma mem_sublevelSet_scaledObj_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z0 z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ sublevelSet (scaledObj a₀ a₁ F) z0 ↔ F z ≤ F z0 := by
  rw [mem_sublevelSet_iff, scaledObj_le_iff ha₀ ha₁]
private lemma contDiff_scaledObj {a₀ a₁ : ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ 1 F) (j : Fin 2) : ContDiff ℝ 1 (fun z ↦ scaledObj a₀ a₁ F z j) := by
  have hfun : (fun z ↦ scaledObj a₀ a₁ F z j) = fun z ↦ (![a₀, a₁] : Fin 2 → ℝ) j * F z :=
    funext fun z ↦ scaledObj_apply_eq a₀ a₁ F z j
  rw [hfun]; exact contDiff_const.mul hF
private lemma gradient_scaledObj {a₀ a₁ : ℝ} {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hF : DifferentiableAt ℝ F z) (j : Fin 2) :
    gradient (fun w ↦ scaledObj a₀ a₁ F w j) z = ((![a₀, a₁] : Fin 2 → ℝ) j) • gradient F z := by
  have hfun : (fun w ↦ scaledObj a₀ a₁ F w j) = fun w ↦ (![a₀, a₁] : Fin 2 → ℝ) j * F w :=
    funext fun w ↦ scaledObj_apply_eq a₀ a₁ F w j
  rw [hfun]; refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hF.hasGradientAt.hasFDerivAt.const_mul ((![a₀, a₁] : Fin 2 → ℝ) j)
private lemma isFritzJohnCritical_scaledObj_iff {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hF : DifferentiableAt ℝ F z) :
    IsFritzJohnCritical (scaledObj a₀ a₁ F) z ↔ gradient F z = 0 := by
  rw [isFritzJohnCritical_iff]; constructor
  · rintro ⟨η, hη_nn, hη_ne, hsum⟩
    rw [Fin.sum_univ_two, gradient_scaledObj hF 0, gradient_scaledObj hF 1,
      smul_smul, smul_smul, ← add_smul] at hsum
    have hpos : 0 < η 0 * (![a₀, a₁] : Fin 2 → ℝ) 0 + η 1 * (![a₀, a₁] : Fin 2 → ℝ) 1 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hη_ne; fin_cases k
      · have : 0 < η 0 := lt_of_le_of_ne (hη_nn 0) (Ne.symm hk)
        change 0 < η 0 * a₀ + η 1 * a₁; nlinarith [hη_nn 1]
      · have : 0 < η 1 := lt_of_le_of_ne (hη_nn 1) (Ne.symm hk)
        change 0 < η 0 * a₀ + η 1 * a₁; nlinarith [hη_nn 0]
    exact (smul_eq_zero.mp hsum).resolve_left hpos.ne'
  · intro h0
    refine ⟨![1, 0], fun k ↦ by fin_cases k <;> norm_num,
      fun h ↦ by have hc := congrFun h 0; norm_num at hc, ?_⟩
    rw [Fin.sum_univ_two, gradient_scaledObj hF 0, gradient_scaledObj hF 1, h0]; simp
private lemma mem_interior_sublevelSet_scaledObj_of_lt {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous F)
    {z0 z : EuclideanSpace ℝ (Fin 2)} (hlt : F z < F z0) :
    z ∈ interior (sublevelSet (scaledObj a₀ a₁ F) z0) :=
  interior_maximal (fun _ hw ↦ (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr (le_of_lt hw))
    (isOpen_lt hcont continuous_const) hlt

private lemma not_isLocallyWeaklyEfficient_of_eq_level_of_grad_ne_zero
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z0 z : EuclideanSpace ℝ (Fin 2)} (heq : F z = F z0) (hdiff : DifferentiableAt ℝ F z)
    (hg_ne : gradient F z ≠ 0) :
    ¬ Multiobjective.IsLocallyWeaklyEfficient
      (sublevelSet (scaledObj a₀ a₁ F) z0) (scaledObj a₀ a₁ F) z := by
  intro hloc
  obtain ⟨-, r, hr, hW⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  let g : EuclideanSpace ℝ (Fin 2) := gradient F z; have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hγ : HasDerivAt (fun t : ℝ ↦ z - t • g) (-g) 0 := by
    convert (hasDerivAt_const (0 : ℝ) z).sub ((hasDerivAt_id (0 : ℝ)).smul_const g) using 2
    · rfl
    · rw [one_smul, zero_sub]
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (z - t • g)) (-‖g‖ ^ 2) 0 :=
    (hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)).congr_deriv
      (by rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq])
  have hneg : -‖g‖ ^ 2 < 0 := neg_neg_of_pos (sq_pos_of_pos hg_pos)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (F (z - (0 + t) • g) - F (z - (0 : ℝ) • g)) < 0 ∧ 0 < t ∧ t < r / (2 * ‖g‖) := by
    filter_upwards [hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg),
      Ioo_mem_nhdsGT (div_pos hr (mul_pos two_pos hg_pos))] with t hs hb; exact ⟨hs, hb.1, hb.2⟩
  obtain ⟨t, hslope, ht_pos, ht_lt⟩ := hev.exists
  simp only [zero_add, zero_smul, sub_zero, smul_eq_mul] at hslope
  have hF_lt : F (z - t • g) < F z := by
    by_contra hge
    linarith [mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (by linarith [not_lt.mp hge] : 0 ≤ F (z - t • g) - F z)]
  have hw_sub : z - t • g ∈ sublevelSet (scaledObj a₀ a₁ F) z0 :=
    (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr (by linarith)
  have hw_ball : z - t • g ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - t • g - z = -(t • g) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have h1 : t * ‖g‖ < r / (2 * ‖g‖) * ‖g‖ := mul_lt_mul_of_pos_right ht_lt hg_pos
    have h2 : r / (2 * ‖g‖) * ‖g‖ = r / 2 := by field_simp
    linarith [half_lt_self hr]
  exact hW.not_stronglyDominates ⟨hw_sub, hw_ball⟩
    ((stronglyDominates_scaledObj_iff ha₀ ha₁).mpr hF_lt)

private lemma exists_lip_on_subset_closedBall {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hsub : Ω ⊆ Metric.closedBall 0 R)
    {θ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hC1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j)) :
    ∃ ℓ > 0, ∀ j, ∀ z₁ ∈ Ω, ∀ z₂ ∈ Ω, |θ z₁ j - θ z₂ j| ≤ ℓ * ‖z₁ - z₂‖ := by
  obtain ⟨ℓ, hℓ_pos, hgrad⟩ :=
    exists_grad_bound_of_compact_contDiff
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) hC1
  refine ⟨ℓ, hℓ_pos, fun j z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun z ↦ θ z j) := (hC1 j).differentiable one_ne_zero
  have hfderiv : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖fderiv ℝ (fun w ↦ θ w j) z‖ ≤ ℓ := fun z hz ↦ by
    rw [← toDual_gradient, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map]
    exact hgrad j z hz
  simpa only [Real.norm_eq_abs] using
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdiff z) hfderiv (hsub hz₂) (hsub hz₁)

private lemma exists_standing_scaledObj_sep {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {P Q : ℝ → ℝ} (hP : ContDiff ℝ 1 P) (hQ : ContDiff ℝ 1 Q)
    (hdp : ∀ x, HasDerivAt P (deriv P x) x) (hdq : ∀ y, HasDerivAt Q (deriv Q y) y)
    {x0 y0 : ℝ} (hQ0 : Q 0 = 0) (hQ_nn : ∀ y, 0 ≤ Q y)
    (hQ_star : ∀ y, ∀ t ∈ Set.Icc (0 : ℝ) 1, Q (t * y) ≤ Q y) {pMin R : ℝ} (hpMin : ∀ x, pMin ≤ P x)
    (hP_coerc : ∀ x, R < |x| → P x0 + Q y0 < P x)
    (hQ_coerc : ∀ y, R < |y| → P x0 + Q y0 - pMin < Q y) (hP0 : P 0 ≤ P x0 + Q y0)
    (hP_star : ∀ x, P x ≤ P x0 + Q y0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, P (t * x) ≤ P x0 + Q y0)
    (h_int : ∃ zIn : EuclideanSpace ℝ (Fin 2), P (zIn 0) + Q (zIn 1) < P x0 + Q y0)
    (Svals : Finset ℝ) (hS_lt : ∀ v ∈ Svals, v < P x0 + Q y0)
    (hS_crit : ∀ x y, deriv P x = 0 → deriv Q y = 0 → P x + Q y ∈ Svals) :
    ∃ ℓ > 0, IsStandingMOGDMSetup
        (scaledObj a₀ a₁ (fun z ↦ P (z 0) + Q (z 1))) (mkVec x0 y0) ℓ ∧
      ∀ z, Multiobjective.IsLocallyWeaklyEfficient
        (sublevelSet (scaledObj a₀ a₁ (fun w ↦ P (w 0) + Q (w 1))) (mkVec x0 y0))
        (scaledObj a₀ a₁ (fun w ↦ P (w 0) + Q (w 1))) z →
        P (z 0) + Q (z 1) < P x0 + Q y0 ∧ deriv P (z 0) = 0 ∧ deriv Q (z 1) = 0 := by
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec x0 y0
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ P (z 0) + Q (z 1)
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj a₀ a₁ F
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet θ z0
  have hF_C1 : ContDiff ℝ 1 F := contDiff_sep hP hQ; have hF_cont : Continuous F := hF_C1.continuous
  have hθ_C1 : ∀ j, ContDiff ℝ 1 (fun z ↦ θ z j) := contDiff_scaledObj hF_C1
  have hF_grad : ∀ z, gradient F z = mkVec (deriv P (z 0)) (deriv Q (z 1)) :=
    fun z ↦ (hasGradientAt_sep (hdp (z 0)) (hdq (z 1))).gradient
  have hF_diff : ∀ z, DifferentiableAt ℝ F z := fun z ↦ hF_C1.differentiable one_ne_zero z
  have hsub_ball : Ω ⊆ Metric.closedBall 0 (2 * R) := fun z hz ↦ by
    have hFz : P (z 0) + Q (z 1) ≤ P x0 + Q y0 := (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mp hz
    have hx_le : |z 0| ≤ R := by
      by_contra hgt; linarith [hP_coerc (z 0) (not_le.mp hgt), hQ_nn (z 1)]
    have hy_le : |z 1| ≤ R := by
      by_contra hgt; linarith [hQ_coerc (z 1) (not_le.mp hgt), hpMin (z 0)]
    have hR_nn : 0 ≤ R := (abs_nonneg (z 0)).trans hx_le
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ (2 * R) ^ 2 := by
      rw [norm_sq_fin2, ← sq_abs (z 0), ← sq_abs (z 1)]
      nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    nlinarith [norm_nonneg z]
  have hcomp : IsCompact Ω :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).of_isClosed_subset
      (isClosed_sublevelSet (fun j ↦ (hθ_C1 j).continuous) z0) hsub_ball
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω :=
    (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr (by change P 0 + Q 0 ≤ P x0 + Q y0; linarith [hQ0])
  have hconn : IsConnected Ω := by
    refine ⟨⟨0, h0_mem⟩, ?_⟩
    let segs : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (fun t : ℝ ↦ mkVec (t * z 0) 0) '' Set.Icc 0 1 ∪
          (fun t : ℝ ↦ mkVec (z 0) (t * z 1)) '' Set.Icc 0 1) '' Ω
    have hunion : ⋃₀ segs = Ω := by
      ext w; simp only [segs, Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]; constructor
      · rintro ⟨z, hz, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩ <;>
          have hFz : P (z 0) + Q (z 1) ≤ P x0 + Q y0 :=
            (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mp hz <;>
          refine (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr ?_
        · change P (t * z 0) + Q 0 ≤ P x0 + Q y0
          linarith [hP_star (z 0) (by linarith [hQ_nn (z 1)]) t ht, hQ0]
        · change P (z 0) + Q (t * z 1) ≤ P x0 + Q y0; linarith [hQ_star (z 1) t ht]
      · exact fun hw ↦ ⟨w, hw, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using mkVec_eta w⟩⟩
    rw [← hunion]; refine isPreconnected_sUnion 0 segs ?_ ?_
    · rintro _ ⟨z, -, rfl⟩
      exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i <;> simp [mkVec]⟩
    · rintro _ ⟨z, -, rfl⟩
      have hc1 : IsPreconnected ((fun t : ℝ ↦ mkVec (t * z 0) 0) '' Set.Icc 0 1) :=
        isPreconnected_Icc.image _
          (continuous_mkVec (continuous_id.mul continuous_const) continuous_const).continuousOn
      have hc2 : IsPreconnected ((fun t : ℝ ↦ mkVec (z 0) (t * z 1)) '' Set.Icc 0 1) :=
        isPreconnected_Icc.image _
          (continuous_mkVec continuous_const (continuous_id.mul continuous_const)).continuousOn
      exact hc1.union (mkVec (z 0) 0) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hc2
  obtain ⟨zIn, hzIn_lt⟩ := h_int
  have hzIn_int : zIn ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt ha₀ ha₁ hF_cont (z0 := z0) hzIn_lt
  obtain ⟨ℓ, hℓ_pos, hℓ_bound⟩ := exists_lip_on_subset_closedBall hsub_ball hθ_C1
  have hloc_crit : ∀ z, Multiobjective.IsLocallyWeaklyEfficient Ω θ z →
      F z < F z0 ∧ deriv P (z 0) = 0 ∧ deriv Q (z 1) = 0 := fun z hz_loc ↦ by
    have hFz_lt : F z < F z0 := by
      rcases ((mem_sublevelSet_scaledObj_iff ha₀ ha₁).mp hz_loc.mem).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hg_ne : gradient F z ≠ 0 := fun hg0 ↦ by
          rw [hF_grad z] at hg0
          exact (hS_lt (F z) (hS_crit (z 0) (z 1) (by simpa using congrArg (fun v ↦ v 0) hg0)
            (by simpa using congrArg (fun v ↦ v 1) hg0))).ne heq
        exact not_isLocallyWeaklyEfficient_of_eq_level_of_grad_ne_zero
          ha₀ ha₁ heq (hF_diff z) hg_ne hz_loc
    have hz_int := mem_interior_sublevelSet_scaledObj_of_lt ha₀ ha₁ hF_cont hFz_lt
    have hg0 : gradient F z = 0 := (isFritzJohnCritical_scaledObj_iff ha₀ ha₁ (hF_diff z)).mp
      (isFritzJohnCritical_of_isLocallyWeaklyEfficient hz_int hz_loc
        (fun k ↦ (hθ_C1 k).differentiable one_ne_zero z))
    rw [hF_grad z] at hg0
    exact ⟨hFz_lt, by simpa using congrArg (fun v ↦ v 0) hg0,
      by simpa using congrArg (fun v ↦ v 1) hg0⟩
  have hval_sub : localWeakEffValues Ω θ ⊆
      (fun v ↦ (![a₀ * v, a₁ * v] : Fin 2 → ℝ)) '' (Svals : Set ℝ) := by
    rintro _ ⟨z, hz_loc, rfl⟩; obtain ⟨-, hp0, hq0⟩ := hloc_crit z hz_loc
    exact ⟨F z, hS_crit (z 0) (z 1) hp0 hq0, rfl⟩
  obtain ⟨zMin, hzMin_Ω, hzMin⟩ := hcomp.exists_isMinOn ⟨0, h0_mem⟩ hF_cont.continuousOn
  have hzMin_eff : zMin ∈ Multiobjective.paretoSet Ω θ := by
    rw [Multiobjective.mem_paretoSet_iff]
    refine (isIdealSolution_iff.mpr ⟨hzMin_Ω, fun j w hw ↦ ?_⟩).isEfficient
    change θ zMin j ≤ θ w j; dsimp only [θ]; rw [scaledObj_apply_eq, scaledObj_apply_eq]
    exact mul_le_mul_of_nonneg_left (hzMin hw) (scaledObj_coeff_pos ha₀ ha₁ j).le
  have hpareto_int : Multiobjective.paretoSet Ω θ ⊆ interior Ω := fun z hz ↦ by
    rw [Multiobjective.mem_paretoSet_iff] at hz
    have hFz_le : F z ≤ F zIn := by
      by_contra hgt; exact hz.not_lt (interior_subset hzIn_int)
        ((stronglyDominates_scaledObj_iff ha₀ ha₁).mpr (not_le.mp hgt)).lt
    exact mem_interior_sublevelSet_scaledObj_of_lt ha₀ ha₁ hF_cont (z0 := z0)
      (hFz_le.trans_lt hzIn_lt)
  exact ⟨ℓ, hℓ_pos, isStandingMOGDMSetup_iff.mpr
    ⟨⟨by omega, by omega⟩, ⟨hcomp, hconn, ⟨zIn, hzIn_int⟩⟩, ⟨hθ_C1, hℓ_pos, hℓ_bound⟩,
      (Svals.finite_toSet.image _).subset hval_sub, ⟨zMin, hzMin_eff⟩, hpareto_int⟩, hloc_crit⟩

private lemma sq_star (y : ℝ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t * y) ^ 2 ≤ y ^ 2 := fun t ht ↦ by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  calc (t * y) ^ 2 = t ^ 2 * y ^ 2 := by ring
    _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg y)
    _ = y ^ 2 := one_mul _
private lemma isStrictLocallyWeaklyEfficient_scaledObj_of_local_min
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {zDag : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hzDag_int : zDag ∈ interior Ω) (hr : 0 < r)
    (hstrict : ∀ z ∈ Metric.ball zDag r, z ≠ zDag → F zDag < F z) :
    IsStrictLocallyWeaklyEfficient Ω (scaledObj a₀ a₁ F) zDag := by
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior zDag hzDag_int
  let ρ := min r r₂; have hρ : 0 < ρ := lt_min hr hr₂
  rw [isStrictLocallyWeaklyEfficient_interior_iff hzDag_int]
  refine ⟨ρ, hρ, (Metric.ball_subset_ball (min_le_right r r₂)).trans (hball₂.trans interior_subset),
    isStrictWeaklyEfficient_iff.mpr ⟨Metric.mem_ball_self hρ, fun z hz hne ↦ ⟨0, ?_⟩⟩⟩
  change a₀ * F zDag < a₀ * F z
  exact mul_lt_mul_of_pos_left (hstrict z (Metric.ball_subset_ball (min_le_left r r₂) hz) hne) ha₀
private lemma isEfficient_scaledObj_of_forall_le
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {zStar : EuclideanSpace ℝ (Fin 2)}
    (hzStar : zStar ∈ Ω) (hmin : ∀ z ∈ Ω, F zStar ≤ F z) :
    Multiobjective.IsEfficient Ω (scaledObj a₀ a₁ F) zStar := by
  refine (isIdealSolution_iff.mpr ⟨hzStar, fun j z hz ↦ ?_⟩).isEfficient
  change scaledObj a₀ a₁ F zStar j ≤ scaledObj a₀ a₁ F z j
  rw [scaledObj_apply_eq, scaledObj_apply_eq]
  exact mul_le_mul_of_nonneg_left (hmin z hz) (scaledObj_coeff_pos ha₀ ha₁ j).le
private lemma isCoordGapTau_scaledObj_one_two {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (Svals : Finset ℝ)
    (hmem : ∀ z, Multiobjective.IsLocallyWeaklyEfficient Ω (scaledObj 1 2 F) z → F z ∈ Svals)
    (hgap : ∀ u ∈ Svals, ∀ v ∈ Svals, v < u → 1 < u - v) :
    IsCoordGapTau Ω (scaledObj 1 2 F) 1 := by
  refine isCoordGapTau_iff.mpr ⟨one_pos, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ j hlt
  have hc := scaledObj_coeff_pos zero_lt_one two_pos j
  rw [scaledObj_apply_eq, scaledObj_apply_eq] at hlt ⊢
  have hg := hgap (F u) (hmem u hu) (F v) (hmem v hv) (lt_of_mul_lt_mul_left hlt hc.le)
  have hc1 : (1 : ℝ) ≤ (![1, 2] : Fin 2 → ℝ) j := by fin_cases j <;> norm_num
  nlinarith

private noncomputable def dwPoly (x : ℝ) : ℝ := x ^ 4 / 4 - x ^ 3 / 3 - x ^ 2
private noncomputable def dwPot (z : EuclideanSpace ℝ (Fin 2)) : ℝ := dwPoly (z 0) + z 1 ^ 2
private lemma contDiff_dwPoly : ContDiff ℝ 1 dwPoly :=
  (((contDiff_id.pow 4).div_const 4).sub ((contDiff_id.pow 3).div_const 3)).sub (contDiff_id.pow 2)
private lemma contDiff_dwPot : ContDiff ℝ 1 dwPot := contDiff_sep contDiff_dwPoly contDiff_sq
private lemma hasDerivAt_dwPoly (x : ℝ) : HasDerivAt dwPoly (x * (x + 1) * (x - 2)) x :=
  (((((hasDerivAt_id x).fun_pow 4).div_const 4).sub (((hasDerivAt_id x).fun_pow 3).div_const 3)).sub
    ((hasDerivAt_id x).fun_pow 2)).congr_deriv (by simp; ring)
private lemma deriv_dwPoly (x : ℝ) : deriv dwPoly x = x * (x + 1) * (x - 2) :=
  (hasDerivAt_dwPoly x).deriv
private lemma gradient_dwPot (z : EuclideanSpace ℝ (Fin 2)) :
    gradient dwPot z = mkVec (z 0 * (z 0 + 1) * (z 0 - 2)) (2 * z 1) :=
  (hasGradientAt_sep (hasDerivAt_dwPoly (z 0)) (hasDerivAt_sq (z 1))).gradient
private lemma dwPoly_sub_at_two (x : ℝ) :
    dwPoly x - (-8 / 3 : ℝ) = (x - 2) ^ 2 * (3 * (x + 4 / 3) ^ 2 + 8 / 3) / 12 := by
  dsimp [dwPoly]; ring
private lemma dwPoly_ge_min (x : ℝ) : (-8 / 3 : ℝ) ≤ dwPoly x := by
  have h := dwPoly_sub_at_two x
  have hp : 0 ≤ (x - 2) ^ 2 * (3 * (x + 4 / 3) ^ 2 + 8 / 3) / 12 := by positivity
  linarith
private lemma dwPoly_sub_at_neg_one (x : ℝ) :
    dwPoly x - (-5 / 12 : ℝ) = (x + 1) ^ 2 * (3 * x ^ 2 - 10 * x + 5) / 12 := by
  dsimp [dwPoly]; ring
private lemma dwPot_strict_min_at_two (z : EuclideanSpace ℝ (Fin 2)) (hne : z ≠ mkVec 2 0) :
    dwPot (mkVec 2 0) < dwPot z := by
  have hval : dwPot (mkVec 2 0) = -8 / 3 := by dsimp [dwPot, dwPoly]; norm_num
  rw [hval]; have h := dwPoly_sub_at_two (z 0)
  have hnz : (z 0 - 2) ^ 2 + z 1 ^ 2 ≠ 0 := fun h0 ↦ hne (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1)])
  have hpos_sum : 0 < (z 0 - 2) ^ 2 + z 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  have hge : (2 / 9 : ℝ) * (z 0 - 2) ^ 2 ≤
      (z 0 - 2) ^ 2 * (3 * (z 0 + 4 / 3) ^ 2 + 8 / 3) / 12 := by
    nlinarith [sq_nonneg (z 0 - 2), sq_nonneg (z 0 + 4 / 3)]
  dsimp [dwPot]; nlinarith [sq_nonneg (z 1)]
private lemma dwPoly_le_of_mem_ball_neg_one {z : EuclideanSpace ℝ (Fin 2)}
    (hball : z ∈ Metric.ball (mkVec (-1) 0) (1 / 2)) : dwPoly (-1) ≤ dwPoly (z 0) := by
  have hval : dwPoly (-1) = -5 / 12 := by dsimp [dwPoly]; norm_num
  have hsq := sq_sub_lt_of_mem_ball hball
  simp only [mkVec_zero, mkVec_one, sub_neg_eq_add, sub_zero] at hsq
  have hx_lt : z 0 < -1 / 2 := by nlinarith [sq_nonneg (z 1)]
  have hquad_pos : 0 ≤ 3 * z 0 ^ 2 - 10 * z 0 + 5 := by nlinarith [sq_nonneg (z 0)]
  have hsub := dwPoly_sub_at_neg_one (z 0)
  have hprod : 0 ≤ (z 0 + 1) ^ 2 * (3 * z 0 ^ 2 - 10 * z 0 + 5) / 12 := by positivity
  linarith
private lemma dwPot_local_min_at_neg_one (z : EuclideanSpace ℝ (Fin 2))
    (hball : z ∈ Metric.ball (mkVec (-1) 0) (1 / 2)) (hne : z ≠ mkVec (-1) 0) :
    dwPot (mkVec (-1) 0) < dwPot z := by
  have hval : dwPot (mkVec (-1) 0) = -5 / 12 := by dsimp [dwPot, dwPoly]; norm_num
  rw [hval]; have hsq := sq_sub_lt_of_mem_ball hball
  simp only [mkVec_zero, mkVec_one, sub_neg_eq_add, sub_zero] at hsq
  have hx_lt : z 0 < -1 / 2 := by nlinarith [sq_nonneg (z 1)]
  have hquad_pos : 10 < 3 * z 0 ^ 2 - 10 * z 0 + 5 := by nlinarith [sq_nonneg (z 0)]
  have hnz : (z 0 + 1) ^ 2 + z 1 ^ 2 ≠ 0 := fun h0 ↦ hne (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0 + 1), sq_nonneg (z 1)])
  have hpos_sum : 0 < (z 0 + 1) ^ 2 + z 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  have hsub := dwPoly_sub_at_neg_one (z 0); dsimp [dwPot]
  nlinarith [sq_nonneg (z 0 + 1), sq_nonneg (z 1)]
private lemma dwPoly_star (x : ℝ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, dwPoly (t * x) ≤ max 0 (dwPoly x) :=
  star_of_antitone_monotone contDiff_dwPoly (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2)
    (fun s hs ↦ by
      rw [deriv_dwPoly]
      nlinarith [mul_pos_of_neg_of_neg (by linarith : s < 0) (by linarith : s + 1 < 0)])
    (fun u ⟨hu1, hu2⟩ ↦ by
      have hfac : dwPoly u = u ^ 2 * ((u + 1) * (3 * u - 7) - 5) / 12 := by dsimp [dwPoly]; ring
      rw [hfac]; exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) (by nlinarith)) (by norm_num))
    (fun s hs ↦ by
      rw [deriv_dwPoly]
      have : 0 < s := by linarith
      have : 0 < s + 1 := by linarith
      have : 0 < s - 2 := by linarith
      positivity) x
private lemma dwPoly_gt_of_abs_gt_five {x : ℝ} (hx : 5 < |x|) : 25 < dwPoly x := by
  have hx_sq : 25 < x ^ 2 := by rw [← sq_abs]; nlinarith
  have h1 : |x| ^ 3 ≤ |x| * x ^ 2 := by rw [← sq_abs]; ring_nf; exact le_rfl
  have hcube : x ^ 3 ≤ |x| * x ^ 2 := (le_abs_self _).trans ((abs_pow x 3).le.trans h1)
  have hquad : 3 < |x| ^ 2 / 4 - |x| / 3 - 1 := by nlinarith
  rw [sq_abs] at hquad; dsimp [dwPoly]; nlinarith
private lemma not_loc_weak_at_zero_x {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {Q : ℝ → ℝ} {z0 z : EuclideanSpace ℝ (Fin 2)} (hx0 : z 0 = 0)
    (hz : Multiobjective.IsLocallyWeaklyEfficient
      (sublevelSet (scaledObj a₀ a₁ (fun w ↦ dwPoly (w 0) + Q (w 1))) z0)
      (scaledObj a₀ a₁ (fun w ↦ dwPoly (w 0) + Q (w 1))) z) : False := by
  obtain ⟨-, r, hr, hW⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hz
  let t : ℝ := min 1 (r / 2); have ht_pos : 0 < t := lt_min one_pos (half_pos hr)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_lt_r : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let w : EuclideanSpace ℝ (Fin 2) := mkVec t (z 1)
  have hw_lt : dwPoly (w 0) + Q (w 1) < dwPoly (z 0) + Q (z 1) := by
    have ht_poly : dwPoly t < dwPoly 0 := by
      dsimp [dwPoly]; have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith [sq_pos_of_pos ht_pos, pow_pos ht_pos 3]
    dsimp [w]; rw [hx0]; linarith
  have hw_Ω : w ∈ sublevelSet (scaledObj a₀ a₁ (fun u ↦ dwPoly (u 0) + Q (u 1))) z0 :=
    (mem_sublevelSet_scaledObj_iff ha₀ ha₁).mpr
      (hw_lt.le.trans ((mem_sublevelSet_scaledObj_iff ha₀ ha₁).mp hz.mem))
  exact hW.not_stronglyDominates
    ⟨hw_Ω, mem_ball_of_norm_sq_eq ht_pos.le ht_lt_r (by simp [w, hx0])⟩
    ((stronglyDominates_scaledObj_iff ha₀ ha₁).mpr hw_lt)
private lemma dw_deriv_roots {x : ℝ} (h : x * (x + 1) * (x - 2) = 0) : x = 0 ∨ x = -1 ∨ x = 2 := by
  rcases mul_eq_zero.mp h with h12 | hx2
  · rcases mul_eq_zero.mp h12 with hx0 | hx1
    · exact Or.inl hx0
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma exists_standing_dw_sep {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {Q : ℝ → ℝ} (hQ : ContDiff ℝ 1 Q) (hdq : ∀ y, HasDerivAt Q (deriv Q y) y)
    (hQ0 : Q 0 = 0) (hQ_nn : ∀ y, 0 ≤ Q y)
    (hQ_star : ∀ y, ∀ t ∈ Set.Icc (0 : ℝ) 1, Q (t * y) ≤ Q y)
    (hQ2_le : Q 2 ≤ 20) (hQ_coerc : ∀ y, 5 < |y| → 9 / 4 + Q 2 - (-8 / 3) < Q y)
    (hQ_crit0 : ∀ y, deriv Q y = 0 → Q y = 0) :
    ∃ ℓ > 0, IsStandingMOGDMSetup
        (scaledObj a₀ a₁ (fun z ↦ dwPoly (z 0) + Q (z 1))) (mkVec 3 2) ℓ ∧
      ∀ z, Multiobjective.IsLocallyWeaklyEfficient
        (sublevelSet (scaledObj a₀ a₁ (fun w ↦ dwPoly (w 0) + Q (w 1))) (mkVec 3 2))
        (scaledObj a₀ a₁ (fun w ↦ dwPoly (w 0) + Q (w 1))) z →
        (z 0 = -1 ∨ z 0 = 2) ∧ deriv Q (z 1) = 0 ∧ Q (z 1) = 0 := by
  have hd3 : dwPoly 3 = 9 / 4 := by dsimp [dwPoly]; norm_num
  have hQ2_nn : 0 ≤ Q 2 := hQ_nn 2
  let Svals : Finset ℝ := {0, -5 / 12, -8 / 3}
  obtain ⟨ℓ, hℓ_pos, hstand, hcrit⟩ := exists_standing_scaledObj_sep ha₀ ha₁ contDiff_dwPoly hQ
    (fun x ↦ by rw [deriv_dwPoly]; exact hasDerivAt_dwPoly x) hdq
    (x0 := 3) (y0 := 2) hQ0 hQ_nn hQ_star dwPoly_ge_min (R := 5)
    (fun x hx ↦ by rw [hd3]; linarith [dwPoly_gt_of_abs_gt_five hx])
    (fun y hy ↦ by rw [hd3]; exact hQ_coerc y hy)
    (by rw [hd3]; dsimp [dwPoly]; linarith)
    (fun x hx t ht ↦ (dwPoly_star x t ht).trans (max_le (by rw [hd3]; linarith) hx))
    ⟨mkVec 0 0, by rw [mkVec_zero, mkVec_one, hQ0, hd3]; dsimp [dwPoly]; linarith⟩ Svals
    (fun v hv ↦ by
      rw [hd3]; simp only [Svals, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> linarith)
    (fun x y hpx hqy ↦ by
      rw [hQ_crit0 y hqy, add_zero]; rw [deriv_dwPoly] at hpx
      simp only [Svals, Finset.mem_insert, Finset.mem_singleton]
      rcases dw_deriv_roots hpx with rfl | rfl | rfl <;> dsimp [dwPoly] <;> norm_num)
  refine ⟨ℓ, hℓ_pos, hstand, fun z hz_loc ↦ ?_⟩
  obtain ⟨-, hpx, hqy⟩ := hcrit z hz_loc; rw [deriv_dwPoly] at hpx
  rcases dw_deriv_roots hpx with hx0 | hx1 | hx2
  · exact False.elim (not_loc_weak_at_zero_x ha₀ ha₁ (Q := Q) hx0 hz_loc)
  · exact ⟨Or.inl hx1, hqy, hQ_crit0 (z 1) hqy⟩
  · exact ⟨Or.inr hx2, hqy, hQ_crit0 (z 1) hqy⟩

private lemma exists_standing_dw {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    ∃ ℓ > 0, IsStandingMOGDMSetup (scaledObj a₀ a₁ dwPot) (mkVec 3 2) ℓ ∧
      ∀ z, Multiobjective.IsLocallyWeaklyEfficient
        (sublevelSet (scaledObj a₀ a₁ dwPot) (mkVec 3 2)) (scaledObj a₀ a₁ dwPot) z →
        z = mkVec (-1) 0 ∨ z = mkVec 2 0 := by
  obtain ⟨ℓ, hℓ_pos, hstand, hcrit⟩ := exists_standing_dw_sep ha₀ ha₁ contDiff_sq
    (fun y ↦ by rw [deriv_sq]; exact hasDerivAt_sq y) (by norm_num) sq_nonneg sq_star
    (by norm_num) (fun y hy ↦ by have : 25 < y ^ 2 := by rw [← sq_abs]; nlinarith
                                 linarith)
    (fun y hqy ↦ by rw [deriv_sq] at hqy; have : y = 0 := by linarith
                    rw [this]; norm_num)
  refine ⟨ℓ, hℓ_pos, hstand, fun z hz ↦ ?_⟩
  obtain ⟨hx, hqy, -⟩ := hcrit z hz; rw [deriv_sq] at hqy; have hy0 : z 1 = 0 := by linarith
  rcases hx with hx1 | hx2
  · left; ext i; fin_cases i <;> simp [hx1, hy0]
  · right; ext i; fin_cases i <;> simp [hx2, hy0]

private lemma dw_basin_props {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    let θ := scaledObj a₀ a₁ dwPot
    let Ω := sublevelSet θ (mkVec 3 2)
    mkVec (-1) 0 ∈ interior Ω ∧ IsStrictLocallyWeaklyEfficient Ω θ (mkVec (-1) 0) ∧
      mkVec 2 0 ∈ interior Ω ∧ Multiobjective.IsEfficient Ω θ (mkVec 2 0) ∧
      IsStrictLocallyWeaklyEfficient Ω θ (mkVec 2 0) ∧
      Multiobjective.StronglyDominates (θ (mkVec 2 0)) (θ (mkVec (-1) 0)) := by
  intro θ Ω
  have hC : dwPot (mkVec 3 2) = 25 / 4 := by dsimp [dwPot, dwPoly]; norm_num
  have hv1 : dwPot (mkVec (-1) 0) = -5 / 12 := by dsimp [dwPot, dwPoly]; norm_num
  have hv2 : dwPot (mkVec 2 0) = -8 / 3 := by dsimp [dwPot, dwPoly]; norm_num
  have hz1_int : mkVec (-1) 0 ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt ha₀ ha₁ contDiff_dwPot.continuous (by linarith)
  have hz2_int : mkVec 2 0 ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt ha₀ ha₁ contDiff_dwPot.continuous (by linarith)
  refine ⟨hz1_int, isStrictLocallyWeaklyEfficient_scaledObj_of_local_min ha₀ hz1_int
      (by norm_num) dwPot_local_min_at_neg_one, hz2_int,
    isEfficient_scaledObj_of_forall_le ha₀ ha₁ (interior_subset hz2_int) fun z _ ↦
      if hne : z = mkVec 2 0 then hne ▸ le_rfl else (dwPot_strict_min_at_two z hne).le,
    isStrictLocallyWeaklyEfficient_scaledObj_of_local_min ha₀ hz2_int one_pos
      (fun z _ hne ↦ dwPot_strict_min_at_two z hne),
    (stronglyDominates_scaledObj_iff ha₀ ha₁).mpr (by linarith)⟩

private lemma isCoordGapTau_dw_one_two :
    IsCoordGapTau (sublevelSet (scaledObj 1 2 dwPot) (mkVec 3 2)) (scaledObj 1 2 dwPot) 1 := by
  obtain ⟨-, -, -, hclass⟩ := exists_standing_dw zero_lt_one two_pos
  refine isCoordGapTau_scaledObj_one_two ({-5 / 12, -8 / 3} : Finset ℝ) (fun z hz ↦ ?_) ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hclass z hz with rfl | rfl <;> [ left ; right ] <;> (dsimp [dwPot, dwPoly]; norm_num)
  · intro u hu v hv hlt; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> linarith

end PlanarInfrastructure

/-! ### Counterexamples for anchor evaluation, missing `dirPos` bound, and norm gap -/

section FirstThreeCounterexamples

/-- Standing-assumption counterexample on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 2`) showing
that at an interior global (and strict local) weak efficient anchor `zDag`, every coordinate of
`mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag zDag` equals `0`, so `∃ j, mogdf ... zDag j < 0` fails. -/
theorem counterexample_theorem_c1_second_claim_at_anchor :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (z0 zDag : EuclideanSpace ℝ (Fin 2)) (ℓ τ ϑ ς : ℝ),
      IsStandingMOGDMSetup θ z0 ℓ ∧ zDag ∈ interior (sublevelSet θ z0) ∧
      Multiobjective.IsEfficient (sublevelSet θ z0) θ zDag ∧
      Multiobjective.IsWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      0 < τ ∧ IsCoordGapTau (sublevelSet θ z0) θ τ ∧
      IsShapingFunction (expShaping (1 / 2) τ ς) ς τ (1 / 2) (expShapingCPrime (1 / 2) τ ς) ∧
      0 < ϑ ∧ 0 < ς ∧ ς < min 1 (ϑ / ℓ) ∧
      (∀ j, mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag zDag j = 0) ∧
      ¬ ∃ j, mogdf (expShaping (1 / 2) τ ς) ϑ θ zDag zDag j < 0 := by
  obtain ⟨θ, z0, -, zDag, ℓ, τ, -, -, -, hstand, -, -, -, hzDag_int, hzDag_eff, hzDag_strict,
    -, hτ_pos, htau, -⟩ := exists_nonconvex_two_basin_standing_mogdf
  have hℓ_pos : 0 < ℓ := hstand.lip_pos
  have hς_lt : (1 / 2 : ℝ) < min 1 ((2 * ℓ) / ℓ) := by
    have hdiv : (2 * ℓ) / ℓ = 2 := by field_simp [hℓ_pos.ne']
    rw [hdiv]; norm_num
  have hV : IsShapingFunction (expShaping (1 / 2) τ (1 / 2)) (1 / 2) τ (1 / 2)
      (expShapingCPrime (1 / 2) τ (1 / 2)) :=
    isShapingFunction_expShaping (by norm_num) (by norm_num) hτ_pos (by norm_num) (by norm_num)
  refine ⟨θ, z0, zDag, ℓ, τ, 2 * ℓ, 1 / 2, hstand, hzDag_int, hzDag_eff,
    hzDag_eff.isWeaklyEfficient, hzDag_strict, hτ_pos, htau, hV, mul_pos two_pos hℓ_pos,
    by norm_num, hς_lt, fun j ↦ mogdf_self _ _ _ _ j, ?_⟩
  rintro ⟨j, hj⟩; rw [mogdf_self] at hj; exact lt_irrefl 0 hj

/-- Standing-assumption counterexample on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 2`) showing
that at a non-critical point `zBar ∈ basinHat (sublevelSet θ z0) θ zDag` with `θ zBar = θ zDag`
(`idxGt = ∅` and `idxLt = ∅`), all printed conditions on `s`, `ϑ`, and `ς` for non-critical
directional descent hold simultaneously for both `flatRightShaping 1 ς` (`c' = 0`) and
`expShaping (1 / 2) 1 ς` (`c' > 0`), yet `s` fails to be a descent direction when the
`dirPos (idxEq θ zDag zBar)` bound on `ς` is omitted. -/
theorem counterexample_theorem_3_4_missing_P2_bound :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (z0 zDag zBar s : EuclideanSpace ℝ (Fin 2))
      (ℓ M ϑ ς : ℝ),
      IsStandingMOGDMSetup θ z0 ℓ ∧ zDag ∈ interior (sublevelSet θ z0) ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      IsCoordGapTau (sublevelSet θ z0) θ 1 ∧
      0 < M ∧ (∀ j, ∀ z ∈ sublevelSet θ z0, ‖gradient (fun w ↦ θ w j) z‖ ≤ M) ∧
      zBar ∈ basinHat (sublevelSet θ z0) θ zDag ∧ ¬ IsFritzJohnCritical θ zBar ∧
      idxEq θ zDag zBar = Finset.univ ∧ idxGt θ zDag zBar = ∅ ∧ idxLt θ zDag zBar = ∅ ∧
      0 < ⟪s, zBar - zDag⟫ ∧ (dirPos (idxEq θ zDag zBar) θ zBar s).Nonempty ∧
      0 < ϑ ∧ 0 < ς ∧ ς < min 1 (ϑ / M) ∧
      IsShapingFunction (flatRightShaping 1 ς) ς 1 1 0 ∧
      IsShapingFunction (expShaping (1 / 2) 1 ς) ς 1 (1 / 2) (expShapingCPrime (1 / 2) 1 ς) ∧
      ¬ IsDescentDirection (mogdf (flatRightShaping 1 ς) ϑ θ zDag) zBar s ∧
      ¬ IsDescentDirection (mogdf (expShaping (1 / 2) 1 ς) ϑ θ zDag) zBar s := by
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj 1 2 dwPot
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec 3 2
  let zDag : EuclideanSpace ℝ (Fin 2) := mkVec (-1) 0
  let zBar : EuclideanSpace ℝ (Fin 2) := mkVec 2 (3 / 2)
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet θ z0
  obtain ⟨ℓ, -, hstand, -⟩ := exists_standing_dw zero_lt_one two_pos
  obtain ⟨hzDag_int, hzDag_strict, -⟩ := dw_basin_props zero_lt_one two_pos
  have hval_zDag : dwPot zDag = -5 / 12 := by dsimp [zDag, dwPot, dwPoly]; norm_num
  have hval_zBar : dwPot zBar = -5 / 12 := by dsimp [zBar, dwPot, dwPoly]; norm_num
  have hC_val : dwPot z0 = 25 / 4 := by dsimp [z0, dwPot, dwPoly]; norm_num
  have hzBar_int : zBar ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos
      contDiff_dwPot.continuous (by linarith)
  obtain ⟨M, hM_pos, hM⟩ := exists_grad_bound_of_compact_contDiff hstand.isCompact hstand.contDiff
  have hθ_eq : ∀ j, θ zBar j = θ zDag j := fun j ↦ by
    dsimp only [θ]; rw [scaledObj_apply_eq, scaledObj_apply_eq, hval_zBar, hval_zDag]
  have hne : zBar ≠ zDag := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [zBar, zDag] at h0; norm_num at h0
  have hzBar_basin : zBar ∈ basinHat Ω θ zDag :=
    mem_basinHat_iff.mpr ⟨hzBar_int, hne, 0, (hθ_eq 0).ge⟩
  have hgrad_zBar : gradient dwPot zBar = mkVec 0 3 := by
    rw [gradient_dwPot]; ext i; fin_cases i
    · simp [zBar]
    · simp [zBar]; norm_num
  have hncrit : ¬ IsFritzJohnCritical θ zBar := by
    rw [isFritzJohnCritical_scaledObj_iff zero_lt_one two_pos
      (contDiff_dwPot.differentiable one_ne_zero zBar), hgrad_zBar]
    intro h0; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp at h1
  have hidxEq : idxEq θ zDag zBar = Finset.univ := by ext j; simp [hθ_eq j]
  have hidxGt : idxGt θ zDag zBar = ∅ := by ext j; simp [hθ_eq j]
  have hidxLt : idxLt θ zDag zBar = ∅ := by ext j; simp [hθ_eq j]
  let s : EuclideanSpace ℝ (Fin 2) := mkVec (-M) (2 * M + 1); let ϑ : ℝ := M / 2; let ς : ℝ := 1 / 3
  have hs_inner : ⟪s, zBar - zDag⟫ = 3 / 2 := by rw [inner_fin2]; simp [s, zBar, zDag]; ring
  have hgrad0_zBar : gradient (fun w ↦ θ w 0) zBar = mkVec 0 3 := by
    dsimp only [θ]
    rw [gradient_scaledObj (contDiff_dwPot.differentiable one_ne_zero zBar) 0, hgrad_zBar]
    ext i; fin_cases i <;> simp [mkVec]
  have hs_grad0 : ⟪s, gradient (fun w ↦ θ w 0) zBar⟫ = 6 * M + 3 := by
    rw [hgrad0_zBar, inner_fin2]; simp [s]; ring
  have hdirPos_ne : (dirPos (idxEq θ zDag zBar) θ zBar s).Nonempty :=
    ⟨0, mem_dirPos_iff.mpr ⟨by rw [hidxEq]; exact Finset.mem_univ 0, by linarith⟩⟩
  have hς_lt : ς < min 1 (ϑ / M) := by
    have hdiv : ϑ / M = 1 / 2 := by dsimp [ϑ]; field_simp [hM_pos.ne']
    rw [hdiv]; norm_num
  have hV_flat : IsShapingFunction (flatRightShaping 1 ς) ς 1 1 0 :=
    isShapingFunction_flatRightShaping (by norm_num) (by norm_num) one_pos
  have hV_exp : IsShapingFunction (expShaping (1 / 2) 1 ς) ς 1 (1 / 2)
      (expShapingCPrime (1 / 2) 1 ς) :=
    isShapingFunction_expShaping (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
  have hnorm_gt3 : 3 < ‖zBar - zDag‖ := by
    have hsq : ‖zBar - zDag‖ ^ 2 = 45 / 4 := by rw [norm_sq_fin2]; simp [zBar, zDag]; norm_num
    nlinarith [norm_nonneg (zBar - zDag)]
  have hnot_desc : ∀ {V : ℝ → ℝ} {c c' : ℝ}, IsShapingFunction V ς 1 c c' →
      ¬ IsDescentDirection (mogdf V ϑ θ zDag) zBar s := fun hV hdesc ↦ by
    have h0 := (isDescentDirection_iff.mp hdesc) 0
    rw [inner_gradient_mogdf_of_ne hne (hV.differentiableAt _)
      ((hstand.contDiff 0).differentiable one_ne_zero zBar) s,
      sub_eq_zero.mpr (hθ_eq 0), hV.deriv_auxA_zero, hs_grad0, hs_inner] at h0
    have hpen_lt : ϑ * (3 / 2) / ‖zBar - zDag‖ < ϑ * (3 / 2) / 3 :=
      div_lt_div_of_pos_left (by positivity) (by norm_num) hnorm_gt3
    dsimp [ς, ϑ] at h0 hpen_lt; linarith
  exact ⟨θ, z0, zDag, zBar, s, ℓ, M, ϑ, ς, hstand, hzDag_int, hzDag_strict,
    isCoordGapTau_dw_one_two, hM_pos, hM, hzBar_basin, hncrit, hidxEq, hidxGt, hidxLt,
    by rw [hs_inner]; norm_num, hdirPos_ne, half_pos hM_pos, by norm_num, hς_lt, hV_flat, hV_exp,
    hnot_desc hV_flat, hnot_desc hV_exp⟩

/-- Standing-assumption counterexample on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 2`) showing
that `τ = 1` strictly underbounds every pairwise distance among distinct elements of
`localWeakEffValues (sublevelSet θ z0) θ` in both sup-norm and Euclidean `ℓ₂`-norm, yet no feasible
point `z' ∈ sublevelSet θ z0` satisfies `∀ j, θ z' j < θ zDag j - τ`. -/
theorem counterexample_eq2_2_norm_gap_standing :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (z0 zDag zDag2 : EuclideanSpace ℝ (Fin 2))
      (ℓ : ℝ),
      IsStandingMOGDMSetup θ z0 ℓ ∧ zDag ∈ interior (sublevelSet θ z0) ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      zDag2 ∈ interior (sublevelSet θ z0) ∧
      Multiobjective.IsEfficient (sublevelSet θ z0) θ zDag2 ∧
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) ∧
      (∀ y₁ ∈ localWeakEffValues (sublevelSet θ z0) θ,
        ∀ y₂ ∈ localWeakEffValues (sublevelSet θ z0) θ,
          y₁ ≠ y₂ → (1 : ℝ) < ‖y₁ - y₂‖ ∧ (1 : ℝ) < ‖WithLp.toLp 2 (y₁ - y₂)‖) ∧
      ¬ (θ zDag2 0 < θ zDag 0 - 1) ∧ ¬ ∃ z' ∈ sublevelSet θ z0, ∀ j, θ z' j < θ zDag j - 1 := by
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj (1 / 9) 4 dwPot
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec 3 2
  let zDag : EuclideanSpace ℝ (Fin 2) := mkVec (-1) 0
  let zDag2 : EuclideanSpace ℝ (Fin 2) := mkVec 2 0
  obtain ⟨ℓ, -, hstand, hclass⟩ :=
    exists_standing_dw (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num : (0 : ℝ) < 4)
  obtain ⟨hzDag_int, hzDag_strict, hzDag2_int, hzDag2_eff, -, hdom⟩ :=
    dw_basin_props (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num : (0 : ℝ) < 4)
  have hval_zDag : dwPot zDag = -5 / 12 := by dsimp [zDag, dwPot, dwPoly]; norm_num
  have hval_zDag2 : dwPot zDag2 = -8 / 3 := by dsimp [zDag2, dwPot, dwPoly]; norm_num
  refine ⟨θ, z0, zDag, zDag2, ℓ, hstand, hzDag_int, hzDag_strict, hzDag2_int, hzDag2_eff, hdom,
    ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have hpair : ∀ a b : EuclideanSpace ℝ (Fin 2),
        (a = zDag ∧ b = zDag2) ∨ (a = zDag2 ∧ b = zDag) →
        (1 : ℝ) < ‖θ a - θ b‖ ∧ (1 : ℝ) < ‖WithLp.toLp 2 (θ a - θ b)‖ := fun a b hab ↦ by
      have habs1 : |θ a 1 - θ b 1| = 9 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp only [θ, scaledObj, Matrix.cons_val_one, hval_zDag, hval_zDag2]; norm_num)
      have hsup : (1 : ℝ) < ‖θ a - θ b‖ := by
        have hle : |θ a 1 - θ b 1| ≤ ‖θ a - θ b‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ a - θ b) (1 : Fin 2)
        linarith
      have hl2 : (1 : ℝ) < ‖WithLp.toLp 2 (θ a - θ b)‖ := by
        have hsq := norm_sq_fin2 (WithLp.toLp 2 (θ a - θ b))
        have h1 : (WithLp.toLp 2 (θ a - θ b) 1) ^ 2 = 81 := by
          change (θ a 1 - θ b 1) ^ 2 = 81; rw [← sq_abs, habs1]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 (θ a - θ b)), sq_nonneg (WithLp.toLp 2 (θ a - θ b) 0)]
      exact ⟨hsup, hl2⟩
    rcases hclass u hu with rfl | rfl <;> rcases hclass v hv with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hpair zDag zDag2 (Or.inl ⟨rfl, rfl⟩)
    · exact hpair zDag2 zDag (Or.inr ⟨rfl, rfl⟩)
    · exact False.elim (hne rfl)
  · simp only [θ, scaledObj, Matrix.cons_val_zero, hval_zDag, hval_zDag2]; norm_num
  · rintro ⟨z', -, hz'⟩; have h0 := hz' 0
    have hge : (-8 / 3 : ℝ) ≤ dwPot z' := by
      dsimp [dwPot]; linarith [dwPoly_ge_min (z' 0), sq_nonneg (z' 1)]
    simp only [θ, scaledObj, Matrix.cons_val_zero, hval_zDag] at h0; linarith

end FirstThreeCounterexamples

/-! ### Smooth plateau and three-basin counterexamples for superior-basin escape -/

section SuperiorBasinCounterexamples

private noncomputable def posSq (t : ℝ) : ℝ := if 0 < t then t ^ 2 else 0

private lemma hasDerivAt_posSq (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]; refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with x hx; have hx_lt : x < 0 := hx
    dsimp [posSq]; split_ifs with hpos <;> [ (exfalso; linarith) ; rfl ]
  · rw [max_self, mul_zero]
    have hleft : HasDerivWithinAt posSq 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun x hx ↦ by
          dsimp [posSq]; split_ifs with hpos <;> [ (exfalso; linarith [Set.mem_Iic.mp hx]) ; rfl ])
        (by simp [posSq])
    have hright : HasDerivWithinAt posSq 0 (Set.Ici 0) 0 := by
      refine (hasDerivAt_sq 0 |>.congr_deriv (by ring)).hasDerivWithinAt.congr
        (fun x hx ↦ ?_) (by simp [posSq])
      dsimp [posSq]; split_ifs with hpos
      · rfl
      · have hx0 : x = 0 := le_antisymm (not_lt.mp hpos) hx; subst hx0; norm_num
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion; exact hunion.hasDerivAt Filter.univ_mem
  · rw [max_eq_left ht.le]; refine (hasDerivAt_sq t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    dsimp [posSq]; split_ifs with hpos <;> [ rfl ; exact False.elim (hpos hx) ]

private lemma contDiff_posSq : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun t ↦ (hasDerivAt_posSq t).differentiableAt, ?_⟩
  have hderiv : deriv posSq = fun t ↦ 2 * max t 0 := funext fun t ↦ (hasDerivAt_posSq t).deriv
  rw [hderiv]; exact continuous_const.mul (continuous_id.max continuous_const)
private noncomputable def platY (y : ℝ) : ℝ := posSq (y ^ 2 - 1)
private lemma hasDerivAt_platY (y : ℝ) : HasDerivAt platY (4 * y * max (y ^ 2 - 1) 0) y :=
  ((hasDerivAt_posSq (y ^ 2 - 1)).comp y ((hasDerivAt_sq y).sub_const 1)).congr_deriv (by ring)
private lemma contDiff_platY : ContDiff ℝ 1 platY :=
  contDiff_posSq.comp (contDiff_sq.sub contDiff_const)
private lemma platY_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) : platY y = 0 := by
  dsimp [platY, posSq]; split_ifs with hpos
  · exfalso; have : y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    linarith
  · rfl
private lemma platY_nonneg (y : ℝ) : 0 ≤ platY y := by
  dsimp [platY, posSq]; split_ifs <;> [ exact sq_nonneg _ ; exact le_rfl ]

private noncomputable def platPot (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dwPoly (z 0) + platY (z 1)

private lemma platPot_ball_one_subset :
    Metric.ball (mkVec 2 0) 1 ⊆ sublevelSet (scaledObj 1 2 platPot) (mkVec 3 2) := fun z hz ↦ by
  have hpy2 : platY 2 = 9 := by
    dsimp [platY, posSq]; split_ifs with h <;> [ norm_num ; (exfalso; norm_num at h) ]
  have hC_val : dwPoly 3 + platY 2 = 45 / 4 := by rw [hpy2]; dsimp [dwPoly]; norm_num
  have hsq := sq_sub_lt_of_mem_ball hz
  simp only [mkVec_zero, mkVec_one, sub_zero] at hsq
  have hy1 : |z 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (z 0 - 2)])
  have hx_lo : 1 ≤ z 0 := by nlinarith [sq_nonneg (z 1)]
  have hx_hi : z 0 ≤ 3 := by nlinarith [sq_nonneg (z 1)]
  have hfac : dwPoly (z 0) - 9 / 4 =
      (z 0 - 3) * (3 * z 0 ^ 3 + 5 * z 0 ^ 2 + 3 * z 0 + 9) / 12 := by dsimp [dwPoly]; ring
  have hnp : (z 0 - 3) * (3 * z 0 ^ 3 + 5 * z 0 ^ 2 + 3 * z 0 + 9) / 12 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by norm_num)
  refine (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr ?_
  change dwPoly (z 0) + platY (z 1) ≤ dwPoly 3 + platY 2
  rw [platY_of_abs_le_one hy1, hC_val]; linarith

private lemma not_locWeakEff_mogdf_on_platBall (V : ℝ → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ)
    {z' : EuclideanSpace ℝ (Fin 2)} (hz'_ball : z' ∈ Metric.ball (mkVec 2 0) 1) :
    ¬ Multiobjective.IsLocallyWeaklyEfficient
      (sublevelSet (scaledObj 1 2 platPot) (mkVec 3 2))
      (mogdf V ϑ (scaledObj 1 2 platPot) (mkVec (-1) 0)) z' := fun hloc ↦ by
  let θ := scaledObj 1 2 platPot
  let Ω := sublevelSet θ (mkVec 3 2)
  obtain ⟨-, r, hr, hW⟩ := Multiobjective.isLocallyWeaklyEfficient_iff_exists_ball_pos.mp hloc
  have hy'_lt1 : |z' 1| < 1 := by
    have hsq := sq_sub_lt_of_mem_ball hz'_ball
    simp only [mkVec_zero, mkVec_one, sub_zero] at hsq
    exact abs_lt_of_sq_lt zero_le_one (by nlinarith [sq_nonneg (z' 0 - 2)])
  let δ : ℝ := min ((1 - |z' 1|) / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hy'_lt1)) (half_pos hr)
  have hδ_lt_rem : δ < 1 - |z' 1| :=
    (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hy'_lt1))
  have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let yNew : ℝ := if 0 ≤ z' 1 then z' 1 + δ else z' 1 - δ
  have hyNew_abs : |yNew| = |z' 1| + δ := by
    dsimp [yNew]; split_ifs with hnn
    · rw [abs_of_nonneg hnn, abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (not_le.mp hnn), abs_of_neg (by linarith)]; ring
  let w : EuclideanSpace ℝ (Fin 2) := mkVec (z' 0) yNew
  have hpot_eq : platPot w = platPot z' := by
    dsimp [platPot, w]; rw [platY_of_abs_le_one (by linarith), platY_of_abs_le_one hy'_lt1.le]
  have hθ_eq : scaledObj 1 2 platPot w = scaledObj 1 2 platPot z' := by
    ext j; rw [scaledObj_apply_eq, scaledObj_apply_eq, hpot_eq]
  have hw_Ω : w ∈ Ω := (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr
    (hpot_eq ▸ (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mp
      (platPot_ball_one_subset hz'_ball))
  have hw_ball : w ∈ Metric.ball z' r :=
    mem_ball_of_norm_sq_eq hδ_pos.le hδ_lt_r (by simp [w, yNew]; split_ifs <;> ring)
  have hnorm_gt : ‖z' - mkVec (-1) 0‖ < ‖w - mkVec (-1) 0‖ := by
    have hsq1 : ‖z' - mkVec (-1) 0‖ ^ 2 = (z' 0 + 1) ^ 2 + |z' 1| ^ 2 := by
      rw [norm_sq_fin2, sq_abs]; simp
    have hsq2 : ‖w - mkVec (-1) 0‖ ^ 2 = (z' 0 + 1) ^ 2 + (|z' 1| + δ) ^ 2 := by
      rw [norm_sq_fin2, ← hyNew_abs, sq_abs]; simp [w]
    nlinarith [norm_nonneg (z' - mkVec (-1) 0), norm_nonneg (w - mkVec (-1) 0),
      abs_nonneg (z' 1), hδ_pos]
  refine hW.not_stronglyDominates ⟨hw_Ω, hw_ball⟩
    (Multiobjective.stronglyDominates_iff.mpr fun j ↦ ?_)
  rw [mogdf_apply, mogdf_apply, hθ_eq]; linarith [mul_lt_mul_of_pos_left hnorm_gt hϑ]

/-- Standing-assumption counterexample on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 2`) showing
that when `zDag2 ∈ interior (sublevelSet θ z0)` is a globally Pareto-efficient (hence locally weakly
efficient) but non-strict locally weakly efficient solution on a smooth plateau strongly dominating
`θ zDag`, for every function `V : ℝ → ℝ` (in particular, every shaping function) and every `ϑ > 0`,
`mogdf V ϑ θ zDag` admits no locally weakly efficient point in `Metric.ball zDag2 1`, admits no
dominating ball `Metric.ball zDag2 ε ⊆ sublevelSet θ z0` containing a locally weakly efficient
point, and fails `IsMOGDF`. -/
theorem counterexample_theorem_3_6_nonstrict_plateau :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (z0 zDag zDag2 : EuclideanSpace ℝ (Fin 2))
      (ℓ : ℝ),
      IsStandingMOGDMSetup θ z0 ℓ ∧ zDag ∈ interior (sublevelSet θ z0) ∧
      Multiobjective.IsLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      zDag2 ∈ interior (sublevelSet θ z0) ∧
      Multiobjective.IsEfficient (sublevelSet θ z0) θ zDag2 ∧
      Multiobjective.IsLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag2 ∧
      ¬ IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag2 ∧
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) ∧
      IsCoordGapTau (sublevelSet θ z0) θ 1 ∧ Metric.ball zDag2 1 ⊆ sublevelSet θ z0 ∧
      ∀ (V : ℝ → ℝ) {ϑ : ℝ}, 0 < ϑ →
        (∀ z' ∈ Metric.ball zDag2 1,
          ¬ Multiobjective.IsLocallyWeaklyEfficient (sublevelSet θ z0) (mogdf V ϑ θ zDag) z') ∧
        (¬ ∃ ε > 0, Metric.ball zDag2 ε ⊆ sublevelSet θ z0 ∧
          (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
          ∃ z' ∈ Metric.ball zDag2 ε,
            Multiobjective.IsLocallyWeaklyEfficient (sublevelSet θ z0) (mogdf V ϑ θ zDag) z') ∧
        ¬ IsMOGDF (sublevelSet θ z0) θ zDag (mogdf V ϑ θ zDag) := by
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj 1 2 platPot
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec 3 2
  let zDag : EuclideanSpace ℝ (Fin 2) := mkVec (-1) 0
  let zDag2 : EuclideanSpace ℝ (Fin 2) := mkVec 2 0
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet θ z0
  have hdq_val : ∀ y : ℝ, deriv platY y = 4 * y * max (y ^ 2 - 1) 0 :=
    fun y ↦ (hasDerivAt_platY y).deriv
  have hpy_zero_of_deriv : ∀ y : ℝ, deriv platY y = 0 → platY y = 0 := fun y hqy ↦ by
    rw [hdq_val] at hqy; rcases mul_eq_zero.mp hqy with h4y | hmax
    · have hy0 : y = 0 := by linarith
      rw [hy0]; exact platY_of_abs_le_one (by norm_num)
    · have hle : y ^ 2 - 1 ≤ 0 := max_eq_right_iff.mp hmax
      dsimp [platY, posSq]; split_ifs with hpos <;> [ (exfalso; linarith) ; rfl ]
  have hpy2 : platY 2 = 9 := by
    dsimp [platY, posSq]; split_ifs with h <;> [ norm_num ; (exfalso; norm_num at h) ]
  have hC_val : dwPoly 3 + platY 2 = 45 / 4 := by rw [hpy2]; dsimp [dwPoly]; norm_num
  obtain ⟨ℓ, -, hstand, hcrit⟩ := exists_standing_dw_sep zero_lt_one two_pos contDiff_platY
    (fun y ↦ by rw [hdq_val]; exact hasDerivAt_platY y)
    (platY_of_abs_le_one (by norm_num)) platY_nonneg
    (fun y t ht ↦ by
      dsimp [platY, posSq]; have hsq := sq_star y t ht
      split_ifs with h1 h2
      · nlinarith
      · exfalso; linarith
      · exact sq_nonneg _
      · exact le_rfl)
    (by linarith)
    (fun y hy ↦ by
      rw [hpy2]; have hy2 : 25 < y ^ 2 := by rw [← sq_abs]; nlinarith
      dsimp [platY, posSq]; split_ifs with hpos <;> [ nlinarith ; (exfalso; linarith) ])
    hpy_zero_of_deriv
  have hC1_pot : ContDiff ℝ 1 platPot := contDiff_sep contDiff_dwPoly contDiff_platY
  have hval_zDag : platPot zDag = -5 / 12 := by
    dsimp [platPot, zDag, dwPoly]; rw [platY_of_abs_le_one (by norm_num)]; norm_num
  have hval_zDag2 : platPot zDag2 = -8 / 3 := by
    dsimp [platPot, zDag2, dwPoly]; rw [platY_of_abs_le_one (by norm_num)]; norm_num
  have hzDag_int : zDag ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos hC1_pot.continuous
      (by change platPot zDag < dwPoly 3 + platY 2; linarith)
  have hzDag2_int : zDag2 ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos hC1_pot.continuous
      (by change platPot zDag2 < dwPoly 3 + platY 2; linarith)
  have hzDag_loc : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag := by
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior zDag hzDag_int
    let ρ := min (1 / 2) r₂; have hρ : 0 < ρ := lt_min (by norm_num) hr₂
    rw [isLocallyWeaklyEfficient_interior_iff hzDag_int]
    refine ⟨ρ, hρ, (Metric.ball_subset_ball (min_le_right _ _)).trans
      (hball₂.trans interior_subset),
      Multiobjective.isWeaklyEfficient_of_isMinOn_coord 0 (Metric.mem_ball_self hρ) fun z hz ↦ ?_⟩
    have hle := dwPoly_le_of_mem_ball_neg_one (Metric.ball_subset_ball (min_le_left _ _) hz)
    change θ zDag 0 ≤ θ z 0; simp only [θ, scaledObj, Matrix.cons_val_zero, one_mul, hval_zDag]
    have hval1 : dwPoly (-1) = -5 / 12 := by dsimp [dwPoly]; norm_num
    dsimp [platPot]; linarith [platY_nonneg (z 1)]
  have hzDag2_eff : Multiobjective.IsEfficient Ω θ zDag2 :=
    isEfficient_scaledObj_of_forall_le zero_lt_one two_pos (interior_subset hzDag2_int)
      fun z _ ↦ by
        rw [hval_zDag2]; dsimp [platPot]; linarith [dwPoly_ge_min (z 0), platY_nonneg (z 1)]
  have hzDag2_loc : Multiobjective.IsLocallyWeaklyEfficient Ω θ zDag2 :=
    hzDag2_eff.isWeaklyEfficient.isLocallyWeaklyEfficient
  have hnot_strict : ¬ IsStrictLocallyWeaklyEfficient Ω θ zDag2 := fun hstrict ↦ by
    obtain ⟨-, r, hr, hS⟩ := isStrictLocallyWeaklyEfficient_iff.mp hstrict
    let t : ℝ := min (1 / 2) (r / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt_r : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    let w : EuclideanSpace ℝ (Fin 2) := mkVec 2 t
    have hw_eq : platPot w = platPot zDag2 := by
      rw [hval_zDag2]; dsimp [platPot, w, dwPoly]
      rw [platY_of_abs_le_one (by rw [abs_of_pos ht_pos]; linarith)]; norm_num
    have hw_Ω : w ∈ Ω := (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr
      (by change platPot w ≤ dwPoly 3 + platY 2; linarith)
    have hw_ne : w ≠ zDag2 := fun h ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      simp [w, zDag2] at h1; linarith
    obtain ⟨j, hj⟩ := hS.exists_lt ⟨hw_Ω, mem_ball_of_norm_sq_eq ht_pos.le ht_lt_r
      (by simp [w, zDag2])⟩ hw_ne
    dsimp only [θ] at hj; rw [scaledObj_apply_eq, scaledObj_apply_eq, hw_eq] at hj
    exact lt_irrefl _ hj
  have htau : IsCoordGapTau Ω θ 1 := by
    refine isCoordGapTau_scaledObj_one_two ({-5 / 12, -8 / 3} : Finset ℝ) (fun z hz ↦ ?_) ?_
    · obtain ⟨hx1 | hx2, -, hpy0⟩ := hcrit z hz <;>
        simp only [Finset.mem_insert, Finset.mem_singleton]
      · left; dsimp [platPot]; rw [hx1, hpy0]; dsimp [dwPoly]; norm_num
      · right; dsimp [platPot]; rw [hx2, hpy0]; dsimp [dwPoly]; norm_num
    · intro u hu v hv hlt; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> linarith
  have hdom : Multiobjective.StronglyDominates (θ zDag2) (θ zDag) :=
    (stronglyDominates_scaledObj_iff zero_lt_one two_pos).mpr (by linarith)
  refine ⟨θ, z0, zDag, zDag2, ℓ, hstand, hzDag_int, hzDag_loc, hzDag2_int, hzDag2_eff,
    hzDag2_loc, hnot_strict, hdom, htau, platPot_ball_one_subset, fun V {ϑ} hϑ ↦ ?_⟩
  have hno_ball1 : ∀ z' ∈ Metric.ball zDag2 1,
      ¬ Multiobjective.IsLocallyWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' :=
    fun z' hz' ↦ not_locWeakEff_mogdf_on_platBall V hϑ hz'
  have hno_eps : ¬ ∃ ε > 0, Metric.ball zDag2 ε ⊆ Ω ∧
      (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
      ∃ z' ∈ Metric.ball zDag2 ε, Multiobjective.IsLocallyWeaklyEfficient Ω
        (mogdf V ϑ θ zDag) z' := by
    rintro ⟨ε, -, -, hdom_ε, z', hz'_ε, hz'_loc⟩
    have hε_le : ε ≤ 4 / 5 := by
      by_contra hgt
      let zTest : EuclideanSpace ℝ (Fin 2) := mkVec (14 / 5) 0
      have hzTest_ball : zTest ∈ Metric.ball zDag2 ε :=
        mem_ball_of_norm_sq_eq (by norm_num : (0 : ℝ) ≤ 4 / 5) (not_le.mp hgt)
          (by simp [zTest, zDag2]; norm_num)
      have hlt0 := (hdom_ε zTest hzTest_ball) 0
      have hTest_val : platPot zTest = 392 / 1875 := by
        dsimp [platPot, zTest, dwPoly]; rw [platY_of_abs_le_one (by norm_num)]; norm_num
      simp only [θ, scaledObj, Matrix.cons_val_zero, one_mul, hTest_val, hval_zDag] at hlt0
      norm_num at hlt0
    exact hno_ball1 z' (Metric.ball_subset_ball (by linarith : ε ≤ 1) hz'_ε) hz'_loc
  exact ⟨hno_ball1, hno_eps, fun hM ↦ hno_eps (hM.c3 zDag2 hzDag2_int hzDag2_loc hdom)⟩

private noncomputable def tbPoly (x : ℝ) : ℝ :=
  10 * x ^ 6 - 12 * x ^ 5 - 105 * x ^ 4 + 20 * x ^ 3 + 180 * x ^ 2
private noncomputable def tbPot (z : EuclideanSpace ℝ (Fin 2)) : ℝ := tbPoly (z 0) + z 1 ^ 2
private lemma contDiff_tbPoly : ContDiff ℝ 1 tbPoly :=
  ((((contDiff_const.mul (contDiff_id.pow 6)).sub (contDiff_const.mul (contDiff_id.pow 5))).sub
    (contDiff_const.mul (contDiff_id.pow 4))).add (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul (contDiff_id.pow 2))
private lemma hasDerivAt_tbPoly (x : ℝ) :
    HasDerivAt tbPoly (60 * x * (x + 2) * (x + 1) * (x - 1) * (x - 3)) x :=
  (((((((hasDerivAt_id x).fun_pow 6).const_mul 10).sub
    (((hasDerivAt_id x).fun_pow 5).const_mul 12)).sub
    (((hasDerivAt_id x).fun_pow 4).const_mul 105)).add
    (((hasDerivAt_id x).fun_pow 3).const_mul 20)).add
    (((hasDerivAt_id x).fun_pow 2).const_mul 180)).congr_deriv (by simp; ring)
private lemma deriv_tbPoly (x : ℝ) :
    deriv tbPoly x = 60 * x * (x + 2) * (x + 1) * (x - 1) * (x - 3) := (hasDerivAt_tbPoly x).deriv
private lemma tb_deriv_roots {x : ℝ} (h : 60 * x * (x + 2) * (x + 1) * (x - 1) * (x - 3) = 0) :
    x = 0 ∨ x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 3 := by
  rcases mul_eq_zero.mp h with h4 | hx3
  · rcases mul_eq_zero.mp h4 with h3 | hx1
    · rcases mul_eq_zero.mp h3 with h2 | hxm1
      · rcases mul_eq_zero.mp h2 with h1 | hxm2
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))
private lemma tbPoly_sub_at_three (x : ℝ) :
    tbPoly x - (-1971 : ℝ) = (x - 3) ^ 2 *
      (10 * (x ^ 2 + 12 / 5 * x) ^ 2 + 35 * (x + 2) ^ 2 + 2 / 5 * (x + 15 / 2) ^ 2 + 113 / 2) := by
  dsimp [tbPoly]; ring
private lemma tbPoly_ge_min (x : ℝ) : (-1971 : ℝ) ≤ tbPoly x := by
  have h := tbPoly_sub_at_three x
  have hp : 0 ≤ (x - 3) ^ 2 * (10 * (x ^ 2 + 12 / 5 * x) ^ 2 + 35 * (x + 2) ^ 2 +
    2 / 5 * (x + 15 / 2) ^ 2 + 113 / 2) := by positivity
  linarith
private lemma tbPoly_sub_at_neg_two (x : ℝ) :
    tbPoly x - (-96 : ℝ) =
      (x + 2) ^ 2 * (10 * x ^ 4 - 52 * x ^ 3 + 63 * x ^ 2 - 24 * x + 24) := by dsimp [tbPoly]; ring
private lemma tbPoly_ge_neg_96_of_nonpos {x : ℝ} (hx : x ≤ 0) : (-96 : ℝ) ≤ tbPoly x := by
  have h := tbPoly_sub_at_neg_two x; have hx3 : x ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx
  have hq : 0 ≤ 10 * x ^ 4 - 52 * x ^ 3 + 63 * x ^ 2 - 24 * x + 24 := by
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  linarith [mul_nonneg (sq_nonneg (x + 2)) hq]
private lemma tbPoly_star (x : ℝ) : ∀ t ∈ Set.Icc (0 : ℝ) 1, tbPoly (t * x) ≤ max 5100 (tbPoly x) :=
  star_of_antitone_monotone contDiff_tbPoly (by norm_num : (-2 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 3)
    (fun s hs ↦ by
      rw [deriv_tbPoly]
      have h1 : 0 < (60 * s) * (s + 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have h2 : 0 < (s + 1) * (s - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hfac : 60 * s * (s + 2) * (s + 1) * (s - 1) * (s - 3) =
          ((60 * s) * (s + 2)) * ((s + 1) * (s - 1)) * (s - 3) := by ring
      rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (mul_pos h1 h2).le (by linarith))
    (fun u ⟨hu1, hu2⟩ ↦ by
      have habs : |u| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hu2_le : u ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      have hu3_le : |u ^ 3| ≤ 27 := by rw [abs_pow]; nlinarith [abs_nonneg u, sq_abs u]
      have hu5_le : |u ^ 5| ≤ 243 := by
        have heq : |u ^ 5| = |u| * (u ^ 2) ^ 2 := by rw [abs_pow, ← sq_abs u]; ring
        rw [heq]; nlinarith [abs_nonneg u, sq_nonneg (u ^ 2)]
      have h64 : 10 * u ^ 6 - 105 * u ^ 4 ≤ 0 := by nlinarith [sq_nonneg (u ^ 2)]
      dsimp [tbPoly]; linarith [neg_abs_le (u ^ 5), le_abs_self (u ^ 3)])
    (fun s hs ↦ by
      rw [deriv_tbPoly]
      have hpos : 0 < s := by linarith
      have h2 : 0 < s + 2 := by linarith
      have h3 : 0 < s + 1 := by linarith
      have h4 : 0 < s - 1 := by linarith
      have h5 : 0 < s - 3 := by linarith
      positivity) x

private lemma tbPot_strict_min_origin {z : EuclideanSpace ℝ (Fin 2)}
    (hball : z ∈ Metric.ball (mkVec 0 0) (1 / 2)) (hne : z ≠ mkVec 0 0) :
    tbPot (mkVec 0 0) < tbPot z := by
  have hval : tbPot (mkVec 0 0) = 0 := by dsimp [tbPot, tbPoly]; norm_num
  rw [hval]; have hsq := sq_sub_lt_of_mem_ball hball
  simp only [mkVec_zero, mkVec_one, sub_zero] at hsq
  have hx2 : z 0 ^ 2 < 1 / 4 := by nlinarith [sq_nonneg (z 1)]
  have habs0 : |z 0| ≤ 1 / 2 := abs_le_of_sq_le (by norm_num) (by linarith)
  have h3_abs : |z 0 ^ 3| ≤ 1 / 8 := by
    rw [abs_pow]; nlinarith [abs_nonneg (z 0), sq_abs (z 0)]
  have hlo : -(1 / 2 : ℝ) ≤ z 0 := (abs_le.mp habs0).1
  have hq : 100 < 10 * z 0 ^ 4 - 12 * z 0 ^ 3 - 105 * z 0 ^ 2 + 20 * z 0 + 180 := by
    linarith [sq_nonneg (z 0 ^ 2), le_abs_self (z 0 ^ 3)]
  have hnz : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := fun h0 ↦ hne (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])
  have hpos_sum : 0 < z 0 ^ 2 + z 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  have hfac : tbPoly (z 0) =
      z 0 ^ 2 * (10 * z 0 ^ 4 - 12 * z 0 ^ 3 - 105 * z 0 ^ 2 + 20 * z 0 + 180) := by
    dsimp [tbPoly]; ring
  dsimp [tbPot]; rw [hfac]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

private lemma tbPot_strict_min_neg_two {z : EuclideanSpace ℝ (Fin 2)}
    (hball : z ∈ Metric.ball (mkVec (-2) 0) 1) (hne : z ≠ mkVec (-2) 0) :
    tbPot (mkVec (-2) 0) < tbPot z := by
  have hval : tbPot (mkVec (-2) 0) = -96 := by dsimp [tbPot, tbPoly]; norm_num
  rw [hval]; have hsq := sq_sub_lt_of_mem_ball hball
  simp only [mkVec_zero, mkVec_one, sub_neg_eq_add, sub_zero] at hsq
  have hx_le : z 0 ≤ 0 := by nlinarith [sq_nonneg (z 1)]
  have hx3 : z 0 ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hx_le
  have hq : 24 ≤ 10 * z 0 ^ 4 - 52 * z 0 ^ 3 + 63 * z 0 ^ 2 - 24 * z 0 + 24 := by
    nlinarith [sq_nonneg (z 0 ^ 2), sq_nonneg (z 0)]
  have hnz : (z 0 + 2) ^ 2 + z 1 ^ 2 ≠ 0 := fun h0 ↦ hne (by
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0 + 2), sq_nonneg (z 1)])
  have hpos_sum : 0 < (z 0 + 2) ^ 2 + z 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
  have hsub := tbPoly_sub_at_neg_two (z 0)
  dsimp [tbPot]; nlinarith [sq_nonneg (z 0 + 2), sq_nonneg (z 1)]

/-- Standing-assumption three-basin counterexample on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 2`)
showing that at interior strict locally weakly efficient solutions `zDag` and `zDag2` with `θ zDag2`
strongly dominating `θ zDag`, a locally weakly efficient escape point `z'` exists near `zDag2` for
small `ϑ > 0`, yet for every shaping function `IsShapingFunction V ς τ c c'` and every `ϑ > 0`, no
point in `Metric.ball zDag2 1` and no point in any dominating ball
`Metric.ball zDag2 ε ⊆ sublevelSet θ z0` is globally weakly efficient for `mogdf V ϑ θ zDag` on
`sublevelSet θ z0`. -/
theorem counterexample_theorem_3_6_not_global_weaklyEfficient :
    ∃ (θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (z0 zDag zDag2 : EuclideanSpace ℝ (Fin 2))
      (ℓ : ℝ),
      IsStandingMOGDMSetup θ z0 ℓ ∧ zDag ∈ interior (sublevelSet θ z0) ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag ∧
      zDag2 ∈ interior (sublevelSet θ z0) ∧
      IsStrictLocallyWeaklyEfficient (sublevelSet θ z0) θ zDag2 ∧
      Multiobjective.StronglyDominates (θ zDag2) (θ zDag) ∧
      IsCoordGapTau (sublevelSet θ z0) θ 1 ∧
      (∀ {V : ℝ → ℝ} {ς c c' : ℝ}, IsShapingFunction V ς 1 c c' →
        ∃ ε > 0, ∃ ϑ₀ > 0, Metric.ball zDag2 ε ⊆ sublevelSet θ z0 ∧
          (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
          ∀ ϑ, 0 < ϑ → ϑ < ϑ₀ →
            ∃ z' ∈ Metric.ball zDag2 ε,
              Multiobjective.IsLocallyWeaklyEfficient (sublevelSet θ z0) (mogdf V ϑ θ zDag) z' ∧
              ∀ j, θ z' j < θ zDag j - 1) ∧
      ∀ {V : ℝ → ℝ} {ς τ c c' ϑ : ℝ}, IsShapingFunction V ς τ c c' → 0 < ϑ →
        (∀ z' ∈ Metric.ball zDag2 1,
          ¬ Multiobjective.IsWeaklyEfficient (sublevelSet θ z0) (mogdf V ϑ θ zDag) z') ∧
        ¬ ∃ ε > 0, Metric.ball zDag2 ε ⊆ sublevelSet θ z0 ∧
          (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
          ∃ z' ∈ Metric.ball zDag2 ε,
            Multiobjective.IsWeaklyEfficient (sublevelSet θ z0) (mogdf V ϑ θ zDag) z' := by
  let θ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := scaledObj 1 2 tbPot
  let z0 : EuclideanSpace ℝ (Fin 2) := mkVec 4 0; let zDag : EuclideanSpace ℝ (Fin 2) := mkVec 0 0
  let zDag2 : EuclideanSpace ℝ (Fin 2) := mkVec (-2) 0
  let zGlob : EuclideanSpace ℝ (Fin 2) := mkVec 3 0
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := sublevelSet θ z0
  have hC_val : tbPoly 4 + (0 : ℝ) ^ 2 = 5952 := by dsimp [tbPoly]; norm_num
  let Svals : Finset ℝ := {0, -96, 77, 93, -1971}
  have hcrit_mem : ∀ x : ℝ, deriv tbPoly x = 0 → tbPoly x ∈ Svals := fun x hpx ↦ by
    rw [deriv_tbPoly] at hpx; simp only [Svals, Finset.mem_insert, Finset.mem_singleton]
    rcases tb_deriv_roots hpx with rfl | rfl | rfl | rfl | rfl <;> dsimp [tbPoly] <;> norm_num
  obtain ⟨ℓ, -, hstand, hcrit⟩ := exists_standing_scaledObj_sep zero_lt_one two_pos
    contDiff_tbPoly contDiff_sq (fun x ↦ by rw [deriv_tbPoly]; exact hasDerivAt_tbPoly x)
    (fun y ↦ by rw [deriv_sq]; exact hasDerivAt_sq y) (x0 := 4) (y0 := 0) (by norm_num)
    sq_nonneg sq_star tbPoly_ge_min (R := 90)
    (fun x hx ↦ by
      rw [hC_val]; have h := tbPoly_sub_at_three x
      have hsq3 : 7569 < (x - 3) ^ 2 := by rcases lt_abs.mp hx with hgt | hlt <;> nlinarith
      have hq : 56 ≤ 10 * (x ^ 2 + 12 / 5 * x) ^ 2 + 35 * (x + 2) ^ 2 +
          2 / 5 * (x + 15 / 2) ^ 2 + 113 / 2 := by
        nlinarith [sq_nonneg (x ^ 2 + 12 / 5 * x), sq_nonneg (x + 2), sq_nonneg (x + 15 / 2)]
      nlinarith)
    (fun y hy ↦ by rw [hC_val]; have : 8100 < y ^ 2 := by rw [← sq_abs y]; nlinarith
                   linarith)
    (by rw [hC_val]; dsimp [tbPoly]; norm_num)
    (fun x hx t ht ↦ by
      rw [hC_val] at hx ⊢; exact (tbPoly_star x t ht).trans (max_le (by norm_num) hx))
    ⟨zDag, by rw [mkVec_zero, mkVec_one, hC_val]; dsimp [tbPoly]; norm_num⟩ Svals
    (fun v hv ↦ by
      rw [hC_val]; simp only [Svals, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (fun x y hpx hqy ↦ by
      rw [deriv_sq] at hqy; have hy0 : y = 0 := by linarith
      subst hy0; simpa using hcrit_mem x hpx)
  have hC1_pot : ContDiff ℝ 1 tbPot := contDiff_sep contDiff_tbPoly contDiff_sq
  have hval_zDag : tbPot zDag = 0 := by dsimp [tbPot, zDag, tbPoly]; norm_num
  have hval_zDag2 : tbPot zDag2 = -96 := by dsimp [tbPot, zDag2, tbPoly]; norm_num
  have hval_zGlob : tbPot zGlob = -1971 := by dsimp [tbPot, zGlob, tbPoly]; norm_num
  have hzDag_int : zDag ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos hC1_pot.continuous
      (by change tbPot zDag < tbPoly 4 + 0 ^ 2; linarith)
  have hzDag2_int : zDag2 ∈ interior Ω :=
    mem_interior_sublevelSet_scaledObj_of_lt zero_lt_one two_pos hC1_pot.continuous
      (by change tbPot zDag2 < tbPoly 4 + 0 ^ 2; linarith)
  have hzGlob_Ω : zGlob ∈ Ω := (mem_sublevelSet_scaledObj_iff zero_lt_one two_pos).mpr
    (by change tbPot zGlob ≤ tbPoly 4 + 0 ^ 2; linarith)
  have hzDag_strict : IsStrictLocallyWeaklyEfficient Ω θ zDag :=
    isStrictLocallyWeaklyEfficient_scaledObj_of_local_min zero_lt_one hzDag_int
      (by norm_num : (0 : ℝ) < 1 / 2) fun _ hball hne ↦ tbPot_strict_min_origin hball hne
  have hzDag2_strict : IsStrictLocallyWeaklyEfficient Ω θ zDag2 :=
    isStrictLocallyWeaklyEfficient_scaledObj_of_local_min zero_lt_one hzDag2_int one_pos
      fun _ hball hne ↦ tbPot_strict_min_neg_two hball hne
  have hdom : Multiobjective.StronglyDominates (θ zDag2) (θ zDag) :=
    (stronglyDominates_scaledObj_iff zero_lt_one two_pos).mpr (by linarith)
  have htau : IsCoordGapTau Ω θ 1 := by
    refine isCoordGapTau_scaledObj_one_two Svals (fun z hz ↦ ?_) ?_
    · obtain ⟨-, zp, zq⟩ := hcrit z hz; rw [deriv_sq] at zq; have hy0 : z 1 = 0 := by linarith
      dsimp [tbPot]; rw [hy0, zero_pow two_ne_zero, add_zero]; exact hcrit_mem (z 0) zp
    · intro u hu v hv hlt; simp only [Svals, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hloc_escape : ∀ {V : ℝ → ℝ} {ς c c' : ℝ}, IsShapingFunction V ς 1 c c' →
      ∃ ε > 0, ∃ ϑ₀ > 0, Metric.ball zDag2 ε ⊆ Ω ∧
        (∀ z ∈ Metric.ball zDag2 ε, Multiobjective.StronglyDominates (θ z) (θ zDag)) ∧
        ∀ ϑ, 0 < ϑ → ϑ < ϑ₀ →
          ∃ z' ∈ Metric.ball zDag2 ε,
            Multiobjective.IsLocallyWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' ∧
            ∀ j, θ z' j < θ zDag j - 1 := fun hV ↦
    exists_localWeaklyEfficient_mogdf_near_better hstand.isCompact hstand.interior_nonempty
      (fun j ↦ (hstand.contDiff j).continuous.continuousOn)
      hV htau hzDag_strict.isLocallyWeaklyEfficient hzDag2_int hzDag2_strict hdom
  refine ⟨θ, z0, zDag, zDag2, ℓ, hstand, hzDag_int, hzDag_strict, hzDag2_int, hzDag2_strict,
    hdom, htau, hloc_escape, fun {V _ _ _ _ ϑ} hV hϑ ↦ ?_⟩
  have hno_glob1 : ∀ z' ∈ Metric.ball zDag2 1,
      ¬ Multiobjective.IsWeaklyEfficient Ω (mogdf V ϑ θ zDag) z' :=
    fun z' hz'_ball hW_glob ↦ by
      have hd : ‖z' - zDag2‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'_ball
      have hx_nonpos : z' 0 ≤ 0 := by
        have hsq := sq_sub_lt_of_mem_ball hz'_ball
        simp only [zDag2, mkVec_zero, mkVec_one, sub_neg_eq_add, sub_zero] at hsq
        nlinarith [sq_nonneg (z' 1)]
      have hpot_ge : (-96 : ℝ) ≤ tbPot z' := by
        dsimp [tbPot]; linarith [tbPoly_ge_neg_96_of_nonpos hx_nonpos, sq_nonneg (z' 1)]
      have hnorm_zDag2 : ‖zDag2 - zDag‖ = 2 := by
        have : ‖zDag2 - zDag‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp [zDag2, zDag]; norm_num
        nlinarith [norm_nonneg (zDag2 - zDag)]
      have hnorm_zGlob : ‖zGlob - zDag‖ = 3 := by
        have : ‖zGlob - zDag‖ ^ 2 = 9 := by rw [norm_sq_fin2]; simp [zGlob, zDag]; norm_num
        nlinarith [norm_nonneg (zGlob - zDag)]
      have htri : ‖z' - zDag‖ ≤ ‖z' - zDag2‖ + ‖zDag2 - zDag‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z' - zDag2) (zDag2 - zDag)
      have hnorm_lt3 : ‖z' - zDag‖ < ‖zGlob - zDag‖ := by linarith
      refine hW_glob.not_stronglyDominates hzGlob_Ω
        (Multiobjective.stronglyDominates_iff.mpr fun j ↦ ?_)
      rw [mogdf_apply, mogdf_apply]
      have hc_pos := scaledObj_coeff_pos zero_lt_one two_pos j
      have hy1_neg : θ zGlob j - θ zDag j < 0 := by
        dsimp only [θ]; rw [scaledObj_apply_eq, scaledObj_apply_eq, hval_zGlob, hval_zDag]
        nlinarith
      have hy12 : θ zGlob j - θ zDag j < θ z' j - θ zDag j := by
        dsimp only [θ]; rw [scaledObj_apply_eq, scaledObj_apply_eq, scaledObj_apply_eq, hval_zGlob]
        nlinarith
      have hA_lt : auxA V (θ zGlob j - θ zDag j) < auxA V (θ z' j - θ zDag j) := by
        rcases le_or_gt (θ z' j - θ zDag j) 0 with hle0 | hgt0
        · exact hV.strictMonoOn_auxA_Iic_zero hy1_neg.le hle0 hy12
        · exact (hV.auxA_neg_iff.mpr hy1_neg).trans (hV.auxA_pos_iff.mpr hgt0)
      linarith [mul_lt_mul_of_pos_left hnorm_lt3 hϑ]
  refine ⟨hno_glob1, ?_⟩
  rintro ⟨ε, -, -, hdom_ε, z', hz'_ε, hz'_glob⟩
  have hε_le : ε ≤ 1 / 2 := by
    by_contra hgt
    let zTest : EuclideanSpace ℝ (Fin 2) := mkVec (-3 / 2) 0
    have hzTest_ball : zTest ∈ Metric.ball zDag2 ε :=
      mem_ball_of_norm_sq_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) (not_le.mp hgt)
        (by simp [zTest, zDag2]; norm_num)
    have hlt0 := (hdom_ε zTest hzTest_ball) 0
    have hTest_val : tbPot zTest = 351 / 32 := by dsimp [tbPot, zTest, tbPoly]; norm_num
    simp only [θ, scaledObj, Matrix.cons_val_zero, one_mul, hTest_val, hval_zDag] at hlt0
    norm_num at hlt0
  exact hno_glob1 z' (Metric.ball_subset_ball (by linarith : ε ≤ 1) hz'_ε) hz'_glob

end SuperiorBasinCounterexamples

end Papers.arxiv_2507_22390
