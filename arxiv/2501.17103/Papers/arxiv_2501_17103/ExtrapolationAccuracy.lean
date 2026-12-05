module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Boundary Extrapolation Technique for Finite Difference Methods on Complex Domains
   with Cartesian Meshes", arXiv:2501.17103, https://arxiv.org/abs/2501.17103v1, DOI:
   https://doi.org/10.1007/s10915-015-0043-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Papers.arxiv_2501_17103.ConservationSchemes

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Local Accuracy of Conservative Schemes with Polynomial Ghost-Cell Extrapolation

Formalization under standard Lean axioms of local Taylor jet equivalence, vectorial Faà di Bruno
expansion, first-order consistency characterization, and polynomial ghost-cell extrapolation
accuracy for conservative finite-difference schemes from Antonio Baeza, Pep Mulet, and David Zorío,
*High order boundary extrapolation technique for finite difference methods on complex domains with
Cartesian meshes* (`arXiv:2501.17103v1`, `BMZ16a.tex`).

## Main declarations

* `sub_smul_isBigO_pow_succ_nhds_iff`, `sub_smul_isBigO_pow_succ_nhdsGT_iff`,
  `diffFlux_sub_smul_isBigO_iff_iteratedDeriv`.
* `iteratedDeriv_diffFlux_vcomp_eq`, `iteratedDeriv_diffFlux_zero_coord_eq`,
  `firstOrder_consistency_iff`, `sum_stencilOffset_partialSlotCLM_diffFlux`.
* `extrapolatedStencilPath_eq_extrapWeightCLM`, `extrapolated_diffFlux_sub_smul_isBigO`,
  `extrapolated_diffFlux_iteratedDeriv_zero`, `extrapolated_quotient_isBigO_of_reducedStencil`,
  `extrapolated_quotient_isBigO_of_convex_open`, `lagrange_extrapolated_order_drop_sharp`.

## Source correspondence

`BMZ16a.tex` (`arXiv:2501.17103v1`, Appendix C `\label{ap:accuracy}`,
lines 1629–1748):
* Lines 1632–1645 (`\eqref{eq:39}`, `\eqref{eq:38}`): `stencilOffset`, `combinedStencilPath`,
  `diffFlux`, `diffFlux_combinedStencilPath`, `inv_smul_diffFlux_eq_fluxDiffQuot1D`,
  `fluxDiffQuot1D_sub_isBigO_iff_diffFlux_sub_isBigO`, `sub_smul_isBigO_pow_succ_nhds_iff`,
  `sub_smul_isBigO_pow_succ_nhdsGT_iff`, `diffFlux_sub_smul_isBigO_iff_iteratedDeriv`.
* Lines 1650–1674 (`\eqref{eq:371}`, `\eqref{eq:37}`): `iteratedDeriv_affine_ray`,
  `iteratedDeriv_stencil_component_zero`, `orderedFinpartition_bounds`, `partialMultiSlot`,
  `iteratedDeriv_diffFlux_vcomp_eq`, `iteratedDeriv_diffFlux_coord_eq`,
  `iteratedDeriv_diffFlux_zero_coord_eq`.
* Lines 1675–1697: `partialSlotCLM`, `deriv_diffFlux_combinedStencilPath_zero`,
  `firstOrder_consistency_iff`, `firstOrder_consistency_comp_iff`,
  `sum_stencilOffset_partialSlotCLM_diffFlux`, `sum_stencilOffset_partialSlotCLM_eq_fderiv_of_diag`.
* Lines 1699–1748 (`\eqref{eq:40}`, `\eqref{eq:41}`): `extrapRefNodes`, `extrapPhysNodes`,
  `extrapWeight`, `sum_extrapWeight`, `extrapolatedGhostVal`, `extrapolatedGhostVal_eval_poly`,
  `extrapolatedStencilPath`, `qBar`, `extrapWeightCLM`,
  `extrapolatedStencilPath_eq_extrapWeightCLM`, `norm_sub_extrapolatedGhostVal_le`,
  `sub_extrapolatedGhostVal_isBigO`, `diffFlux_sub_extrapolated_isBigO`,
  `extrapolated_diffFlux_sub_smul_isBigO`, `extrapolated_diffFlux_iteratedDeriv_zero`,
  `extrapolated_quotient_isBigO_of_reducedStencil`, `extrapolated_quotient_isBigO_of_convex_open`,
  `lagrange_extrapolated_order_drop_sharp`.

## Formalization Notes

None.
-/

public section
open scoped ContDiff Topology Nat Polynomial
open Papers.arxiv_2501_17103.ConservationLaw

namespace Papers.arxiv_2501_17103.ExtrapolationAccuracy

/-! ### 1. Difference Flux, Combined Stencil Path, and Quotient Bridge -/

/-- Integer grid offset `(m : ℤ) - p - 1` indexing the `(p + q + 2)`-point combined stencil. -/
def stencilOffset (p q : ℕ) (m : Fin (p + q + 2)) : ℤ := (m.val : ℤ) - (p : ℤ) - 1
theorem stencilOffset_def (p q : ℕ) : stencilOffset p q = fun m ↦ (m.val : ℤ) - (p : ℤ) - 1 := by
  unfold stencilOffset; rfl
@[simp, grind =] theorem stencilOffset_apply (p q : ℕ) (m : Fin (p + q + 2)) :
    stencilOffset p q m = (m.val : ℤ) - (p : ℤ) - 1 := by unfold stencilOffset; rfl
theorem stencilOffset_zero (p q : ℕ) : stencilOffset p q 0 = -(p : ℤ) - 1 := by simp
theorem stencilOffset_succ (p q : ℕ) (k : Fin (p + q + 1)) :
    stencilOffset p q k.succ = (k.val : ℤ) - (p : ℤ) := by
  simp only [stencilOffset_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]; omega
theorem stencilOffset_castSucc (p q : ℕ) (k : Fin (p + q + 1)) :
    stencilOffset p q k.castSucc = (k.val : ℤ) - (p : ℤ) - 1 := by simp [stencilOffset_apply]
theorem stencilOffset_strictMono (p q : ℕ) : StrictMono (stencilOffset p q) := fun _ _ hij ↦ by
  simp only [stencilOffset_apply]; omega

/-- Combined `(p + q + 2)`-point stencil path `h ↦ (u(x - (p + 1) h), ..., u(x + q h))`. -/
def combinedStencilPath {E : Type*} (p q : ℕ) (u : ℝ → E) (x h : ℝ) (m : Fin (p + q + 2)) : E :=
  u (x + (stencilOffset p q m : ℝ) * h)
theorem combinedStencilPath_def {E : Type*} (p q : ℕ) (u : ℝ → E) (x h : ℝ) :
    combinedStencilPath p q u x h = fun m ↦ u (x + (stencilOffset p q m : ℝ) * h) := by
  unfold combinedStencilPath; rfl
@[simp, grind =] theorem combinedStencilPath_apply {E : Type*} (p q : ℕ) (u : ℝ → E) (x h : ℝ)
    (m : Fin (p + q + 2)) :
    combinedStencilPath p q u x h m = u (x + (stencilOffset p q m : ℝ) * h) := by
  unfold combinedStencilPath; rfl
@[simp] theorem combinedStencilPath_zero {E : Type*} (p q : ℕ) (u : ℝ → E) (x : ℝ) :
    combinedStencilPath p q u x 0 = fun _ ↦ u x := by ext m; simp

/-- Numerical flux difference `fHat (a_1, ..., a_{p+q+1}) - fHat (a_0, ..., a_{p+q})`. -/
def diffFlux {E : Type*} [AddCommGroup E] {p q : ℕ} (fHat : (Fin (p + q + 1) → E) → E)
    (a : Fin (p + q + 2) → E) : E := fHat (fun k ↦ a k.succ) - fHat (fun k ↦ a k.castSucc)
theorem diffFlux_def {E : Type*} [AddCommGroup E] {p q : ℕ} (fHat : (Fin (p + q + 1) → E) → E) :
    diffFlux fHat = fun a ↦ fHat (fun k ↦ a k.succ) - fHat (fun k ↦ a k.castSucc) := by
  unfold diffFlux; rfl
@[simp, grind =] theorem diffFlux_apply {E : Type*} [AddCommGroup E] {p q : ℕ}
    (fHat : (Fin (p + q + 1) → E) → E) (a : Fin (p + q + 2) → E) :
    diffFlux fHat a = fHat (fun k ↦ a k.succ) - fHat (fun k ↦ a k.castSucc) := by
  unfold diffFlux; rfl
theorem diffFlux_const {E : Type*} [AddCommGroup E] {p q : ℕ}
    (fHat : (Fin (p + q + 1) → E) → E) (c : E) : diffFlux fHat (fun _ ↦ c) = 0 := by simp

/-- Bridge from `diffFlux` on `combinedStencilPath` to `stencilRight` and `stencilLeft`. -/
theorem diffFlux_combinedStencilPath {E : Type*} [AddCommGroup E] {p q : ℕ}
    (fHat : (Fin (p + q + 1) → E) → E) (u : ℝ → E) (x h : ℝ) :
    diffFlux fHat (combinedStencilPath p q u x h) =
      fHat (stencilRight p q u x h) - fHat (stencilLeft p q u x h) := by
  rw [diffFlux_apply]; congr 1 <;> (congr 1; ext k)
  · rw [combinedStencilPath_apply, stencilRight_apply, stencilOffset_succ]; push_cast; rfl
  · rw [combinedStencilPath_apply, stencilLeft_apply, stencilOffset_castSucc]; push_cast; rfl

theorem diffFlux_combinedStencilPath_zero {E : Type*} [AddCommGroup E] {p q : ℕ}
    (fHat : (Fin (p + q + 1) → E) → E) (u : ℝ → E) (x : ℝ) :
    diffFlux fHat (combinedStencilPath p q u x 0) = 0 := by simp

/-- Scaling `diffFlux` on `combinedStencilPath` by `h⁻¹` recovers `fluxDiffQuot1D`. -/
theorem inv_smul_diffFlux_eq_fluxDiffQuot1D {E : Type*} [AddCommGroup E] [Module ℝ E] {p q : ℕ}
    (fHat : (Fin (p + q + 1) → E) → E) (u : ℝ → E) (x h : ℝ) :
    h⁻¹ • diffFlux fHat (combinedStencilPath p q u x h) =
      fluxDiffQuot1D h (fHat (stencilRight p q u x h)) (fHat (stencilLeft p q u x h)) := by
  rw [diffFlux_combinedStencilPath, fluxDiffQuot1D_apply, one_div]

section NormedCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def shiftSuccCLM (p q : ℕ) : (Fin (p + q + 2) → E) →L[ℝ] (Fin (p + q + 1) → E) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj k.succ
private def shiftCastSuccCLM (p q : ℕ) : (Fin (p + q + 2) → E) →L[ℝ] (Fin (p + q + 1) → E) :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj k.castSucc

/-- Pointwise `C^α` regularity and differentiability of `diffFlux fHat` inherited from `fHat`. -/
theorem contDiffAt_diffFlux {p q : ℕ} {α : ℕ∞ω} {fHat : (Fin (p + q + 1) → E) → E}
    {a : Fin (p + q + 2) → E} (hR : ContDiffAt ℝ α fHat (fun k ↦ a k.succ))
    (hL : ContDiffAt ℝ α fHat (fun k ↦ a k.castSucc)) : ContDiffAt ℝ α (diffFlux fHat) a := by
  rw [diffFlux_def]; exact (hR.comp a (shiftSuccCLM (E := E) p q).contDiff.contDiffAt).sub
    (hL.comp a (shiftCastSuccCLM (E := E) p q).contDiff.contDiffAt)

theorem differentiableAt_diffFlux {p q : ℕ} {fHat : (Fin (p + q + 1) → E) → E}
    {a : Fin (p + q + 2) → E} (hR : DifferentiableAt ℝ fHat (fun k ↦ a k.succ))
    (hL : DifferentiableAt ℝ fHat (fun k ↦ a k.castSucc)) :
    DifferentiableAt ℝ (diffFlux fHat) a := by
  rw [diffFlux_def]; exact (hR.comp a (shiftSuccCLM (E := E) p q).differentiableAt).sub
    (hL.comp a (shiftCastSuccCLM (E := E) p q).differentiableAt)

private lemma quotient_sub_isBigO_iff_smul {r : ℕ} (G : ℝ → E) (w : E) :
    ((fun h : ℝ ↦ h⁻¹ • G h - w) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ r)) ↔
    ((fun h : ℝ ↦ G h - h • w) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1))) := by
  constructor <;> intro hO <;> obtain ⟨C, _, hCw⟩ := hO.exists_nonneg <;>
    refine Asymptotics.IsBigO.of_bound C ?_ <;>
    filter_upwards [hCw.bound, self_mem_nhdsWithin] with h hB hh
  · rw [show G h - h • w = h • (h⁻¹ • G h - w) by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hh.ne', one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_pos hh, Real.norm_eq_abs, abs_of_pos (pow_pos hh (r + 1)), pow_succ']
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hh r)] at hB
    exact (mul_le_mul_of_nonneg_left hB hh.le).trans_eq (by ring)
  · rw [show h⁻¹ • G h - w = h⁻¹ • (G h - h • w) by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hh.ne', one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hh), Real.norm_eq_abs, abs_of_pos (pow_pos hh r)]
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hh (r + 1)), pow_succ'] at hB
    exact (mul_le_mul_of_nonneg_left hB (inv_pos.mpr hh).le).trans_eq (by field_simp [hh.ne'])

/-- Equivalence between `O(h^r)` accuracy of `fluxDiffQuot1D` and `O(h^{r+1})` accuracy of
`diffFlux` as `h → 0⁺`. -/
theorem fluxDiffQuot1D_sub_isBigO_iff_diffFlux_sub_isBigO {p q r : ℕ}
    (fHat : (Fin (p + q + 1) → E) → E) (u : ℝ → E) (x : ℝ) (w : E) :
    ((fun h : ℝ ↦
        fluxDiffQuot1D h (fHat (stencilRight p q u x h)) (fHat (stencilLeft p q u x h)) - w)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ r)) ↔
    ((fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q u x h) - h • w)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1))) := by
  simp_rw [← inv_smul_diffFlux_eq_fluxDiffQuot1D]; exact quotient_sub_isBigO_iff_smul _ w

/-! ### 2. Bidirectional Taylor Jet Characterization -/

private lemma isBigO_pow_le_nhdsGT {a b : ℕ} (hab : a ≤ b) :
    (fun h : ℝ ↦ h ^ b) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ a) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [one_mul, norm_pow, norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_of_le_one (abs_nonneg h) hh.le hab

private lemma isBigO_smul_pow {l : Filter ℝ} (c : ℝ) (v : E) (g : ℝ → ℝ) (m : ℕ) :
    (fun x : ℝ ↦ (c * g x ^ m) • v) =O[l] (fun x : ℝ ↦ g x ^ m) := by
  refine Asymptotics.IsBigO.of_bound (|c| * ‖v‖) ?_
  filter_upwards with x; rw [norm_smul, norm_mul, Real.norm_eq_abs c]; exact le_of_eq (by ring)

private lemma eq_zero_of_pow_smul_isBigO_succ {m : ℕ} {v : E}
    (hv : (fun h : ℝ ↦ h ^ m • v) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (m + 1))) :
    v = 0 := by
  obtain ⟨C, _, hCw⟩ := hv.exists_nonneg
  have hle : ∀ᶠ h in nhdsWithin 0 (Set.Ioi (0 : ℝ)), ‖v‖ ≤ C * h := by
    filter_upwards [hCw.bound, self_mem_nhdsWithin] with h hB hh
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh m), Real.norm_eq_abs,
      abs_of_pos (pow_pos hh (m + 1)), pow_succ] at hB
    exact le_of_mul_le_mul_left (hB.trans_eq (by ring)) (pow_pos hh m)
  have ht : Filter.Tendsto (fun h : ℝ ↦ C * h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun h : ℝ ↦ C * h) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds ht hle)

private lemma sub_taylor_sum_zero_isBigO (m : ℕ) {P : ℝ → E} (hP : ContDiffAt ℝ (m + 1 : ℕ) P 0) :
    (fun h : ℝ ↦ P h - ∑ k ∈ Finset.range (m + 1), ((k ! : ℝ)⁻¹ * h ^ k) • iteratedDeriv k P 0)
      =O[nhds 0] (fun h : ℝ ↦ h ^ (m + 1)) := by
  obtain ⟨U, hU, hPU⟩ := hP.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU; let B : Set ℝ := Metric.ball 0 δ
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδ) (hPU.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)] at hlo
  have ht : (fun h : ℝ ↦ P h - taylorWithinEval P (m + 1) B 0 h) =O[nhds 0] (fun h ↦ h ^ (m + 1)) :=
    by simpa only [sub_zero] using hlo.isBigO
  have htop := isBigO_smul_pow (l := nhds 0) (((m : ℝ) + 1) * (m ! : ℝ))⁻¹
    (iteratedDerivWithin (m + 1) P B 0) id (m + 1)
  refine (ht.add htop).congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [taylorWithinEval_succ, taylor_within_apply]; simp only [sub_zero, id_eq]
  rw [Finset.sum_congr rfl fun k hk ↦ by
    have hkm : k ≤ m + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ m)
    rw [iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
      (hP.of_le (Nat.cast_le.mpr hkm)) (Metric.mem_ball_self hδ)]]; abel

private lemma iteratedDeriv_zero_of_isBigO_nhdsGT {r : ℕ} {P : ℝ → E}
    (hP0 : P 0 = 0) (hP : ContDiffAt ℝ (r + 1 : ℕ) P 0)
    (hO : P =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1))) :
    ∀ k ≤ r, iteratedDeriv k P 0 = 0 := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hP0
    · have hT := (sub_taylor_sum_zero_isBigO m
        (hP.of_le (Nat.cast_le.mpr (Nat.add_le_add_right hk 1)))).mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hpre : ∀ h : ℝ, ∑ j ∈ Finset.range m, ((j ! : ℝ)⁻¹ * h ^ j) • iteratedDeriv j P 0 = 0 :=
        fun h ↦ Finset.sum_eq_zero fun j hj ↦ by
          have hjm := Finset.mem_range.mp hj; rw [ih j hjm (hjm.le.trans hk), smul_zero]
      have hO' := hO.trans (isBigO_pow_le_nhdsGT (Nat.add_le_add_right hk 1))
      have hz := eq_zero_of_pow_smul_isBigO_succ ((hO'.sub hT).congr'
        (Filter.Eventually.of_forall fun h ↦ by
          dsimp only; rw [Finset.sum_range_succ, hpre h, zero_add, smul_smul, mul_comm]; abel)
        Filter.EventuallyEq.rfl)
      simp only [smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at hz
      exact hz.resolve_left (Nat.factorial_ne_zero m)

private lemma jet_iff_of_sub_smul {r : ℕ} {F : ℝ → E} {w : E} (hr : 1 ≤ r)
    (hF : ContDiffAt ℝ (r + 1 : ℕ) F 0) :
    (∀ k ∈ Finset.Icc 1 r, iteratedDeriv k (fun h : ℝ ↦ F h - h • w) 0 = 0) ↔
      (deriv F 0 = w ∧ ∀ n ∈ Finset.Icc 2 r, iteratedDeriv n F 0 = 0) := by
  let L : ℝ → E := fun h ↦ h • w
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) L := contDiff_id.smul contDiff_const
  have hF1 : DifferentiableAt ℝ F 0 :=
    hF.differentiableAt (by positivity : ((r + 1 : ℕ) : ℕ∞ω) ≠ 0)
  have hd1 : deriv (F - L) 0 = deriv F 0 - w := by
    simpa [L, one_smul] using (hF1.hasDerivAt.sub ((hasDerivAt_id (0 : ℝ)).smul_const w)).deriv
  have hdL : ∀ m : ℕ, iteratedDeriv (m + 2) L 0 = 0 := fun m ↦ by
    have h1 : deriv L = fun _ ↦ w := funext fun t ↦ by
      simpa [L, one_smul] using ((hasDerivAt_id t).smul_const w).deriv
    rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ', h1, deriv_const']
    simp
  change (∀ k ∈ Finset.Icc 1 r, iteratedDeriv k (F - L) 0 = 0) ↔ _
  refine ⟨fun h ↦ ⟨sub_eq_zero.mp (by simpa [hd1] using h 1 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)),
    fun n hn ↦ ?_⟩, fun ⟨hd, hhi⟩ k hk ↦ ?_⟩
  · rw [Finset.mem_Icc] at hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hz := h (m + 2) (Finset.mem_Icc.mpr ⟨by omega, hn.2⟩)
    rwa [iteratedDeriv_sub (hF.of_le (Nat.cast_le.mpr (hn.2.trans (Nat.le_succ r))))
      (hL_cd.contDiffAt.of_le (by simp)), hdL m, sub_zero] at hz
  · rw [Finset.mem_Icc] at hk; rcases eq_or_ne k 1 with rfl | hk1
    · simp [hd1, hd]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [iteratedDeriv_sub (hF.of_le (Nat.cast_le.mpr (hk.2.trans (Nat.le_succ r))))
        (hL_cd.contDiffAt.of_le (by simp)), hdL m, sub_zero]
      exact hhi (m + 2) (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)

/-- Two-sided bidirectional Taylor jet characterization: for `F 0 = 0`, `1 ≤ r`, and
`ContDiffAt ℝ (r + 1) F 0`, `F(h) = h • w + O(h^{r+1})` on `nhds 0` holds if and only if
`F'(0) = w` and `F^{(n)}(0) = 0` for `2 ≤ n ≤ r`. -/
theorem sub_smul_isBigO_pow_succ_nhds_iff {r : ℕ} {F : ℝ → E} {w : E}
    (hF0 : F 0 = 0) (hr : 1 ≤ r) (hF : ContDiffAt ℝ (r + 1 : ℕ) F 0) :
    ((fun h : ℝ ↦ F h - h • w) =O[nhds 0] (fun h : ℝ ↦ h ^ (r + 1))) ↔
      (deriv F 0 = w ∧ ∀ n ∈ Finset.Icc 2 r, iteratedDeriv n F 0 = 0) := by
  rw [← jet_iff_of_sub_smul hr hF]
  have hP : ContDiffAt ℝ (r + 1 : ℕ) (fun h : ℝ ↦ F h - h • w) 0 :=
    hF.sub ((contDiff_id.smul contDiff_const).contDiffAt)
  refine ⟨fun hO k hk ↦ iteratedDeriv_zero_of_isBigO_nhdsGT (by simp [hF0]) hP
    (hO.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))) k (Finset.mem_Icc.mp hk).2, fun hall ↦ ?_⟩
  refine (sub_taylor_sum_zero_isBigO r hP).congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; rw [Finset.sum_eq_zero fun k hk ↦ ?_, sub_zero]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hF0]
  · rw [hall k (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩), smul_zero]

/-- Right-sided `h → 0⁺` bidirectional Taylor jet characterization. -/
theorem sub_smul_isBigO_pow_succ_nhdsGT_iff {r : ℕ} {F : ℝ → E} {w : E}
    (hF0 : F 0 = 0) (hr : 1 ≤ r) (hF : ContDiffAt ℝ (r + 1 : ℕ) F 0) :
    ((fun h : ℝ ↦ F h - h • w) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1))) ↔
      (deriv F 0 = w ∧ ∀ n ∈ Finset.Icc 2 r, iteratedDeriv n F 0 = 0) := by
  refine ⟨fun hO ↦ (jet_iff_of_sub_smul hr hF).mp fun k hk ↦
    iteratedDeriv_zero_of_isBigO_nhdsGT (by simp [hF0])
      (hF.sub ((contDiff_id.smul contDiff_const).contDiffAt)) hO k (Finset.mem_Icc.mp hk).2,
    fun hcond ↦ ((sub_smul_isBigO_pow_succ_nhds_iff hF0 hr hF).mpr hcond).mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))⟩

/-- Specialization of `sub_smul_isBigO_pow_succ_nhds_iff` to `diffFlux` on `combinedStencilPath`. -/
theorem diffFlux_sub_smul_isBigO_iff_iteratedDeriv {p q r : ℕ} {f : E → E}
    {fHat : (Fin (p + q + 1) → E) → E} {u : ℝ → E} {x : ℝ} (hr : 1 ≤ r)
    (hfHat : ContDiffAt ℝ (r + 1 : ℕ) fHat (fun _ ↦ u x)) (hu : ContDiffAt ℝ (r + 1 : ℕ) u x) :
    ((fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q u x h) - h • deriv (f ∘ u) x)
      =O[nhds 0] (fun h : ℝ ↦ h ^ (r + 1))) ↔
    (deriv (fun h ↦ diffFlux fHat (combinedStencilPath p q u x h)) 0 = deriv (f ∘ u) x ∧
      ∀ n ∈ Finset.Icc 2 r,
        iteratedDeriv n (fun h ↦ diffFlux fHat (combinedStencilPath p q u x h)) 0 = 0) := by
  have hU : ContDiffAt ℝ (r + 1 : ℕ) (combinedStencilPath p q u x) 0 :=
    contDiffAt_pi.mpr fun m ↦ (by simpa using hu : ContDiffAt ℝ (r + 1 : ℕ) u
      (x + (stencilOffset p q m : ℝ) * 0)).comp 0 (by fun_prop)
  have hΦ : ContDiffAt ℝ (r + 1 : ℕ) (diffFlux fHat) (combinedStencilPath p q u x 0) := by
    rw [combinedStencilPath_zero]; exact contDiffAt_diffFlux hfHat hfHat
  exact sub_smul_isBigO_pow_succ_nhds_iff (diffFlux_combinedStencilPath_zero fHat u x) hr
    (hΦ.comp 0 hU)

/-! ### 3. Vectorial Faà di Bruno Expansion Along Combined Stencils -/

/-- Iterated derivative of a function restricted to an affine ray `τ ↦ u (x + c * τ)`. -/
theorem iteratedDeriv_affine_ray (ν : ℕ) (u : ℝ → E) (x c h : ℝ) :
    iteratedDeriv ν (fun τ : ℝ ↦ u (x + c * τ)) h = (c ^ ν) • iteratedDeriv ν u (x + c * h) := by
  have hscale : ∀ (k : ℕ) (g : ℝ → E) (t : ℝ),
      iteratedDeriv k (fun τ : ℝ ↦ g (c * τ)) t = (c ^ k) • iteratedDeriv k g (c * t) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro g t; rw [iteratedDeriv_succ, (funext (ih g) : iteratedDeriv k (fun τ ↦ g (c * τ)) = _),
        deriv_fun_const_smul_field, deriv_comp_mul_left, iteratedDeriv_succ, smul_smul, pow_succ]
  simpa only [congrFun (iteratedDeriv_comp_const_add ν u x) (c * h)] using
    hscale ν (fun z ↦ u (x + z)) h

theorem iteratedDeriv_stencil_component_zero (p q ν : ℕ) (u : ℝ → E) (x : ℝ)
    (m : Fin (p + q + 2)) : iteratedDeriv ν (fun τ ↦ combinedStencilPath p q u x τ m) 0 =
      ((stencilOffset p q m : ℝ) ^ ν) • iteratedDeriv ν u x := by
  simpa using iteratedDeriv_affine_ray ν u x (stencilOffset p q m : ℝ) 0

/-- Every `c : OrderedFinpartition n` for `1 ≤ n` has `1 ≤ c.length ≤ n` and
`1 ≤ c.partSize l ≤ n - c.length + 1`. -/
theorem orderedFinpartition_bounds {n : ℕ} (hn : 1 ≤ n) (c : OrderedFinpartition n) :
    1 ≤ c.length ∧ c.length ≤ n ∧
      ∀ l : Fin c.length, 1 ≤ c.partSize l ∧ c.partSize l ≤ n - c.length + 1 := by
  refine ⟨c.length_pos hn, c.length_le, fun l ↦ ⟨c.partSize_pos l, ?_⟩⟩
  have hsum : ∑ i : Fin c.length, c.partSize i = n := by
    simpa [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hsplit := Finset.add_sum_erase Finset.univ c.partSize (Finset.mem_univ l)
  have herase : c.length - 1 ≤ ∑ i ∈ Finset.univ.erase l, c.partSize i :=
    (show c.length - 1 = ∑ _i ∈ Finset.univ.erase l, 1 by simp).trans_le
      (Finset.sum_le_sum fun i _ ↦ c.partSize_pos i)
  have hlen : c.length ≤ n := c.length_le; omega

/-- Coordinate-projected `k`-th partial Fréchet derivative of `Φ : (Fin N → E) → E` at `a`. -/
noncomputable def partialMultiSlot {N k : ℕ} (Φ : (Fin N → E) → E) (a : Fin N → E)
    (J : Fin k → Fin N) : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) E :=
  (iteratedFDeriv ℝ k Φ a).compContinuousLinearMap
    (fun l ↦ ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) (J l))
theorem partialMultiSlot_def {N k : ℕ} (Φ : (Fin N → E) → E) (a : Fin N → E) (J : Fin k → Fin N) :
    partialMultiSlot Φ a J = (iteratedFDeriv ℝ k Φ a).compContinuousLinearMap
      (fun l ↦ ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) (J l)) := by
  unfold partialMultiSlot; rfl
@[simp, grind =] theorem partialMultiSlot_apply {N k : ℕ} (Φ : (Fin N → E) → E) (a : Fin N → E)
    (J : Fin k → Fin N) (v : Fin k → E) :
    partialMultiSlot Φ a J v = iteratedFDeriv ℝ k Φ a (fun l ↦ Pi.single (J l) (v l)) := by
  unfold partialMultiSlot; rfl

private lemma iteratedDeriv_pi_apply {N : ℕ} (ν : ℕ) {U : ℝ → Fin N → E} {h : ℝ}
    (hU : ContDiffAt ℝ ν U h) (m : Fin N) :
    iteratedDeriv ν U h m = iteratedDeriv ν (fun τ ↦ U τ m) h := by
  let pr : (Fin N → E) →L[ℝ] E := ContinuousLinearMap.proj m
  have hcomp := pr.iteratedFDeriv_comp_left hU (le_rfl : (ν : ℕ∞ω) ≤ ν)
  change pr (iteratedFDeriv ℝ ν U h (fun _ ↦ 1)) = iteratedFDeriv ℝ ν (pr ∘ U) h (fun _ ↦ 1)
  rw [hcomp]; rfl

/-- Vectorial Faà di Bruno expansion of `F^{(n)}(h)` over `OrderedFinpartition n`. -/
theorem iteratedDeriv_diffFlux_vcomp_eq {p q n : ℕ} {fHat : (Fin (p + q + 1) → E) → E}
    {u : ℝ → E} {x h : ℝ}
    (hfHat : ContDiffAt ℝ n (diffFlux fHat) (combinedStencilPath p q u x h))
    (hu : ∀ m : Fin (p + q + 2), ContDiffAt ℝ n u (x + (stencilOffset p q m : ℝ) * h)) :
    iteratedDeriv n (fun τ ↦ diffFlux fHat (combinedStencilPath p q u x τ)) h =
      ∑ c : OrderedFinpartition n,
        iteratedFDeriv ℝ c.length (diffFlux fHat) (combinedStencilPath p q u x h)
          (fun l m ↦ ((stencilOffset p q m : ℝ) ^ c.partSize l) •
            iteratedDeriv (c.partSize l) u (x + (stencilOffset p q m : ℝ) * h)) := by
  have hU : ContDiffAt ℝ n (combinedStencilPath p q u x) h :=
    contDiffAt_pi.mpr fun m ↦ (hu m).comp h (by fun_prop)
  rw [show (fun τ ↦ diffFlux fHat (combinedStencilPath p q u x τ)) =
      diffFlux fHat ∘ combinedStencilPath p q u x from rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hfHat hU (le_rfl : (n : ℕ∞ω) ≤ n)]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg _ (funext fun l ↦ funext fun m ↦ ?_)
  rw [iteratedDeriv_pi_apply (c.partSize l) (hU.of_le (Nat.cast_le.mpr (c.partSize_le l))) m]
  exact iteratedDeriv_affine_ray (c.partSize l) u x (stencilOffset p q m : ℝ) h

/-- Coordinate-expanded vectorial Faà di Bruno formula at step `h` and at `h = 0`. -/
theorem iteratedDeriv_diffFlux_coord_eq {p q n : ℕ} {fHat : (Fin (p + q + 1) → E) → E}
    {u : ℝ → E} {x h : ℝ}
    (hfHat : ContDiffAt ℝ n (diffFlux fHat) (combinedStencilPath p q u x h))
    (hu : ∀ m : Fin (p + q + 2), ContDiffAt ℝ n u (x + (stencilOffset p q m : ℝ) * h)) :
    iteratedDeriv n (fun τ ↦ diffFlux fHat (combinedStencilPath p q u x τ)) h =
      ∑ c : OrderedFinpartition n, ∑ J : Fin c.length → Fin (p + q + 2),
        partialMultiSlot (diffFlux fHat) (combinedStencilPath p q u x h) J
          (fun l ↦ iteratedDeriv (c.partSize l)
            (fun τ ↦ combinedStencilPath p q u x τ (J l)) h) := by
  rw [iteratedDeriv_diffFlux_vcomp_eq hfHat hu]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  let W : Fin c.length → Fin (p + q + 2) → E := fun l m ↦
    iteratedDeriv (c.partSize l) (fun τ ↦ combinedStencilPath p q u x τ m) h
  have hW : (fun l m ↦ ((stencilOffset p q m : ℝ) ^ c.partSize l) •
      iteratedDeriv (c.partSize l) u (x + (stencilOffset p q m : ℝ) * h)) = W :=
    funext fun l ↦ funext fun m ↦
      (iteratedDeriv_affine_ray (c.partSize l) u x (stencilOffset p q m : ℝ) h).symm
  rw [hW, show W = fun l ↦ ∑ j : Fin (p + q + 2), Pi.single j (W l j) by
    ext l m; simp [Pi.single_apply], ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun J _ ↦ (partialMultiSlot_apply _ _ J _).symm

theorem iteratedDeriv_diffFlux_zero_coord_eq {p q n : ℕ} {fHat : (Fin (p + q + 1) → E) → E}
    {u : ℝ → E} {x : ℝ} (hfHat : ContDiffAt ℝ n fHat (fun _ ↦ u x)) (hu : ContDiffAt ℝ n u x) :
    iteratedDeriv n (fun τ ↦ diffFlux fHat (combinedStencilPath p q u x τ)) 0 =
      ∑ c : OrderedFinpartition n, ∑ J : Fin c.length → Fin (p + q + 2),
        (∏ l : Fin c.length, (stencilOffset p q (J l) : ℝ) ^ c.partSize l) •
          partialMultiSlot (diffFlux fHat) (fun _ ↦ u x) J
            (fun l ↦ iteratedDeriv (c.partSize l) u x) := by
  have hΦ : ContDiffAt ℝ n (diffFlux fHat) (combinedStencilPath p q u x 0) := by
    rw [combinedStencilPath_zero]; exact contDiffAt_diffFlux hfHat hfHat
  rw [iteratedDeriv_diffFlux_coord_eq hΦ (fun _ ↦ by simpa using hu), combinedStencilPath_zero]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  rw [show (fun l ↦ iteratedDeriv (c.partSize l)
      (fun τ ↦ combinedStencilPath p q u x τ (J l)) 0) =
    fun l ↦ ((stencilOffset p q (J l) : ℝ) ^ c.partSize l) • iteratedDeriv (c.partSize l) u x from
      funext fun l ↦ iteratedDeriv_stencil_component_zero p q (c.partSize l) u x (J l),
    ContinuousMultilinearMap.map_smul_univ]

/-! ### 4. First-Order Consistency Characterization and Telescopic Shu–Osher Identity -/

/-- Slot partial Fréchet derivative of `Ψ : (Fin N → E) → E` at `a` along coordinate `m`. -/
noncomputable def partialSlotCLM {N : ℕ} (Ψ : (Fin N → E) → E) (a : Fin N → E)
    (m : Fin N) : E →L[ℝ] E :=
  (fderiv ℝ Ψ a).comp (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) m)
theorem partialSlotCLM_def {N : ℕ} (Ψ : (Fin N → E) → E) (a : Fin N → E) (m : Fin N) :
    partialSlotCLM Ψ a m =
      (fderiv ℝ Ψ a).comp (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) m) := by
  unfold partialSlotCLM; rfl
@[simp, grind =] theorem partialSlotCLM_apply {N : ℕ} (Ψ : (Fin N → E) → E) (a : Fin N → E)
    (m : Fin N) (v : E) : partialSlotCLM Ψ a m v = fderiv ℝ Ψ a (Pi.single m v) := by
  unfold partialSlotCLM; rfl

/-- First derivative at `h = 0` of `h ↦ diffFlux fHat (combinedStencilPath p q u x h)`. -/
theorem deriv_diffFlux_combinedStencilPath_zero {p q : ℕ} {fHat : (Fin (p + q + 1) → E) → E}
    {u : ℝ → E} {x : ℝ}
    (hΦ : DifferentiableAt ℝ (diffFlux fHat) (fun _ ↦ u x)) (hu : DifferentiableAt ℝ u x) :
    deriv (fun h ↦ diffFlux fHat (combinedStencilPath p q u x h)) 0 =
      (∑ m : Fin (p + q + 2),
        (stencilOffset p q m : ℝ) • partialSlotCLM (diffFlux fHat) (fun _ ↦ u x) m)
        (deriv u x) := by
  have hU_deriv : HasDerivAt (combinedStencilPath p q u x)
      (fun m ↦ (stencilOffset p q m : ℝ) • deriv u x) 0 :=
    hasDerivAt_pi.mpr fun m ↦ HasDerivAt.scomp 0 (by simpa using hu.hasDerivAt)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (stencilOffset p q m : ℝ)).const_add x)
  have hΦ0 : HasFDerivAt (diffFlux fHat) (fderiv ℝ (diffFlux fHat) (fun _ ↦ u x))
      (combinedStencilPath p q u x 0) := by rw [combinedStencilPath_zero]; exact hΦ.hasFDerivAt
  rw [show (fun h ↦ diffFlux fHat (combinedStencilPath p q u x h)) =
      diffFlux fHat ∘ combinedStencilPath p q u x from rfl, (hΦ0.comp_hasDerivAt 0 hU_deriv).deriv,
    show (fun m : Fin (p + q + 2) ↦ (stencilOffset p q m : ℝ) • deriv u x) =
      ∑ m : Fin (p + q + 2), Pi.single m ((stencilOffset p q m : ℝ) • deriv u x) by
        ext m; simp [Pi.single_apply], map_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [smul_apply, partialSlotCLM_apply, Pi.single_smul, map_smul]

/-- Necessary and sufficient condition for first-order consistency at state `u₀`. -/
theorem firstOrder_consistency_iff {p q : ℕ} {f : E → E} {fHat : (Fin (p + q + 1) → E) → E}
    (x : ℝ) (u₀ : E) (hΦ : DifferentiableAt ℝ (diffFlux fHat) (fun _ ↦ u₀)) :
    (∀ u : ℝ → E, DifferentiableAt ℝ u x → u x = u₀ →
        deriv (fun h ↦ diffFlux fHat (combinedStencilPath p q u x h)) 0 =
          fderiv ℝ f u₀ (deriv u x)) ↔
      (∑ m : Fin (p + q + 2),
        (stencilOffset p q m : ℝ) • partialSlotCLM (diffFlux fHat) (fun _ ↦ u₀) m) =
        fderiv ℝ f u₀ := by
  refine ⟨fun hall ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun hsum u hu hux ↦ ?_⟩
  · let u : ℝ → E := fun τ ↦ u₀ + (τ - x) • v
    have hu_diff : HasDerivAt u v x := by
      simpa [u, one_smul] using (((hasDerivAt_id x).sub_const x).smul_const v).const_add u₀
    have hu_val : u x = u₀ := by simp [u]
    have h1 := hall u hu_diff.differentiableAt hu_val
    rwa [deriv_diffFlux_combinedStencilPath_zero (hu_val.symm ▸ hΦ) hu_diff.differentiableAt,
      hu_val, hu_diff.deriv] at h1
  · rw [deriv_diffFlux_combinedStencilPath_zero (hux.symm ▸ hΦ) hu, hux, hsum]

theorem firstOrder_consistency_comp_iff {p q : ℕ} {f : E → E} {fHat : (Fin (p + q + 1) → E) → E}
    (x : ℝ) (u₀ : E) (hf : DifferentiableAt ℝ f u₀) (hfHat : DifferentiableAt ℝ fHat (fun _ ↦ u₀)) :
    (∀ u : ℝ → E, DifferentiableAt ℝ u x → u x = u₀ →
        deriv (fun h ↦ diffFlux fHat (combinedStencilPath p q u x h)) 0 = deriv (f ∘ u) x) ↔
      (∑ m : Fin (p + q + 2),
        (stencilOffset p q m : ℝ) • partialSlotCLM (diffFlux fHat) (fun _ ↦ u₀) m) =
        fderiv ℝ f u₀ := by
  rw [← firstOrder_consistency_iff x u₀ (differentiableAt_diffFlux hfHat hfHat)]
  refine forall_congr' fun u ↦ imp_congr_right fun hu ↦ imp_congr_right fun hux ↦ ?_
  rw [((hux.symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f u₀) (u x)).comp_hasDerivAt x
    hu.hasDerivAt).deriv]

/-- Telescopic Shu–Osher slot-derivative identity and diagonal-consistency corollary. -/
theorem sum_stencilOffset_partialSlotCLM_diffFlux {p q : ℕ} {fHat : (Fin (p + q + 1) → E) → E}
    {u₀ : E} (hfHat : DifferentiableAt ℝ fHat (fun _ ↦ u₀)) :
    (∑ m : Fin (p + q + 2),
      (stencilOffset p q m : ℝ) • partialSlotCLM (diffFlux fHat) (fun _ ↦ u₀) m) =
      ∑ k : Fin (p + q + 1), partialSlotCLM fHat (fun _ ↦ u₀) k := by
  ext v; have hΦ : fderiv ℝ (diffFlux fHat) (fun _ ↦ u₀) =
      (fderiv ℝ fHat (fun _ ↦ u₀)).comp (shiftSuccCLM p q) -
        (fderiv ℝ fHat (fun _ ↦ u₀)).comp (shiftCastSuccCLM p q) := by
    rw [diffFlux_def]
    exact ((hfHat.hasFDerivAt.comp (fun _ ↦ u₀) (shiftSuccCLM (E := E) p q).hasFDerivAt).sub
      (hfHat.hasFDerivAt.comp (fun _ ↦ u₀) (shiftCastSuccCLM (E := E) p q).hasFDerivAt)).fderiv
  let w : Fin (p + q + 2) → E := fun m ↦ (stencilOffset p q m : ℝ) • v
  have hLHS : (∑ m : Fin (p + q + 2),
      (stencilOffset p q m : ℝ) • partialSlotCLM (diffFlux fHat) (fun _ ↦ u₀) m) v =
      fderiv ℝ (diffFlux fHat) (fun _ ↦ u₀) w := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp_rw [smul_apply, partialSlotCLM_apply, ← map_smul, ← Pi.single_smul]
    rw [← map_sum, show (∑ m : Fin (p + q + 2), Pi.single m (w m)) = w by
      ext m; simp [Pi.single_apply]]
  have hdiff_w : shiftSuccCLM p q w - shiftCastSuccCLM p q w = fun _ : Fin (p + q + 1) ↦ v := by
    ext k; change w k.succ - w k.castSucc = v
    simp only [w, ← sub_smul, stencilOffset_succ, stencilOffset_castSucc]
    rw [show (((k.val : ℤ) - (p : ℤ) : ℤ) : ℝ) - (((k.val : ℤ) - (p : ℤ) - 1 : ℤ) : ℝ) = 1
      by push_cast; ring, one_smul]
  rw [hLHS, hΦ, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_sub, hdiff_w, show (fun _ : Fin (p + q + 1) ↦ v) = ∑ k : Fin (p + q + 1), Pi.single k v
      by ext k; simp [Pi.single_apply], map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [partialSlotCLM_apply]

theorem sum_stencilOffset_partialSlotCLM_eq_fderiv_of_diag {p q : ℕ} {f : E → E}
    {fHat : (Fin (p + q + 1) → E) → E} {u₀ : E}
    (hdiag : ∀ v : E, fHat (fun _ ↦ v) = f v) (hfHat : DifferentiableAt ℝ fHat (fun _ ↦ u₀)) :
    (∑ m : Fin (p + q + 2),
      (stencilOffset p q m : ℝ) • partialSlotCLM (diffFlux fHat) (fun _ ↦ u₀) m) =
      fderiv ℝ f u₀ := by
  rw [sum_stencilOffset_partialSlotCLM_diffFlux hfHat]
  let diagCLM : E →L[ℝ] (Fin (p + q + 1) → E) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ E
  have hf_fderiv : HasFDerivAt f ((fderiv ℝ fHat (fun _ ↦ u₀)).comp diagCLM) u₀ := by
    rw [show f = fun v ↦ fHat (diagCLM v) from funext fun v ↦ (hdiag v).symm]
    exact hfHat.hasFDerivAt.comp u₀ diagCLM.hasFDerivAt
  rw [hf_fderiv.fderiv]; ext v
  rw [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    show diagCLM v = ∑ k : Fin (p + q + 1), Pi.single k v by
      ext k; simp [diagCLM, Pi.single_apply], map_sum]
  simp only [partialSlotCLM_apply]

/-! ### 5. Lagrange Ghost-Cell Extrapolation and Reduced-Stencil Boundary Accuracy -/

/-- Reference unit-spaced extrapolation nodes `l ↦ p' + l` for `(d + 1)`-node interpolation. -/
def extrapRefNodes (p' : ℤ) (d : ℕ) (l : Fin (d + 1)) : ℝ := (p' : ℝ) + (l.val : ℝ)
theorem extrapRefNodes_def (p' : ℤ) (d : ℕ) :
    extrapRefNodes p' d = fun l : Fin (d + 1) ↦ (p' : ℝ) + (l.val : ℝ) := by
  unfold extrapRefNodes; rfl
@[simp, grind =] theorem extrapRefNodes_apply (p' : ℤ) (d : ℕ) (l : Fin (d + 1)) :
    extrapRefNodes p' d l = (p' : ℝ) + (l.val : ℝ) := by unfold extrapRefNodes; rfl
theorem extrapRefNodes_strictMono (p' : ℤ) (d : ℕ) : StrictMono (extrapRefNodes p' d) :=
  fun _ _ hij ↦ by simp [extrapRefNodes_apply, hij]
theorem extrapRefNodes_injective (p' : ℤ) (d : ℕ) : Function.Injective (extrapRefNodes p' d) :=
  (extrapRefNodes_strictMono p' d).injective

/-- Physical `(d + 1)`-point extrapolation nodes `x + (p' + l) * h`. -/
def extrapPhysNodes (p' : ℤ) (d : ℕ) (x h : ℝ) (l : Fin (d + 1)) : ℝ :=
  x + ((p' : ℝ) + (l.val : ℝ)) * h
theorem extrapPhysNodes_def (p' : ℤ) (d : ℕ) (x h : ℝ) :
    extrapPhysNodes p' d x h = fun l : Fin (d + 1) ↦ x + ((p' : ℝ) + (l.val : ℝ)) * h := by
  unfold extrapPhysNodes; rfl
@[simp, grind =] theorem extrapPhysNodes_apply (p' : ℤ) (d : ℕ) (x h : ℝ) (l : Fin (d + 1)) :
    extrapPhysNodes p' d x h l = x + ((p' : ℝ) + (l.val : ℝ)) * h := by unfold extrapPhysNodes; rfl

/-- Constant scale-free Lagrange extrapolation weight `w_l = ℓ_l(-p - 1)`. -/
noncomputable def extrapWeight (p : ℕ) (p' : ℤ) (d : ℕ) (l : Fin (d + 1)) : ℝ :=
  (Lagrange.basis Finset.univ (extrapRefNodes p' d) l).eval (-(p : ℝ) - 1)
theorem extrapWeight_def (p : ℕ) (p' : ℤ) (d : ℕ) (l : Fin (d + 1)) :
    extrapWeight p p' d l =
      (Lagrange.basis Finset.univ (extrapRefNodes p' d) l).eval (-(p : ℝ) - 1) := by
  unfold extrapWeight; rfl
@[simp, grind =] theorem extrapWeight_apply (p : ℕ) (p' : ℤ) (d : ℕ) (l : Fin (d + 1)) :
    extrapWeight p p' d l =
      (Lagrange.basis Finset.univ (extrapRefNodes p' d) l).eval (-(p : ℝ) - 1) := by
  unfold extrapWeight; rfl
theorem sum_extrapWeight (p : ℕ) (p' : ℤ) (d : ℕ) :
    ∑ l : Fin (d + 1), extrapWeight p p' d l = 1 := by
  simpa [Lagrange.nodalReconstruct_apply] using
    Lagrange.nodalReconstruct_const (extrapRefNodes_injective p' d) (1 : ℝ) (-(p : ℝ) - 1)

/-- Scale-invariant `(d + 1)`-node Lagrange-extrapolated ghost value at `x - (p + 1) * h`. -/
noncomputable def extrapolatedGhostVal (p : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E) (x h : ℝ) : E :=
  Lagrange.nodalReconstruct (extrapRefNodes p' d)
    (fun l ↦ u (extrapPhysNodes p' d x h l)) (-(p : ℝ) - 1)
theorem extrapolatedGhostVal_def (p : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E) (x h : ℝ) :
    extrapolatedGhostVal p p' d u x h = Lagrange.nodalReconstruct (extrapRefNodes p' d)
      (fun l ↦ u (extrapPhysNodes p' d x h l)) (-(p : ℝ) - 1) := by unfold extrapolatedGhostVal; rfl
@[simp, grind =] theorem extrapolatedGhostVal_apply (p : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E)
    (x h : ℝ) : extrapolatedGhostVal p p' d u x h = Lagrange.nodalReconstruct (extrapRefNodes p' d)
      (fun l ↦ u (extrapPhysNodes p' d x h l)) (-(p : ℝ) - 1) := by unfold extrapolatedGhostVal; rfl

theorem extrapolatedGhostVal_eq_phys_nodalReconstruct (p : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E)
    (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    extrapolatedGhostVal p p' d u x h = Lagrange.nodalReconstruct (extrapPhysNodes p' d x h)
      (fun l ↦ u (extrapPhysNodes p' d x h l)) (x - ((p : ℝ) + 1) * h) := by
  have hnodes : extrapPhysNodes p' d x h = fun l ↦ x + h * extrapRefNodes p' d l := by
    ext l; simp only [extrapPhysNodes_apply, extrapRefNodes_apply]; ring
  rw [hnodes, show x - ((p : ℝ) + 1) * h = x + h * (-(p : ℝ) - 1) by ring,
    Lagrange.nodalReconstruct_affine hh, extrapolatedGhostVal_apply, hnodes]

theorem extrapolatedGhostVal_zero (p : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E) (x : ℝ) :
    extrapolatedGhostVal p p' d u x 0 = u x := by
  rw [extrapolatedGhostVal_apply]; simpa only [extrapPhysNodes_apply, mul_zero, add_zero] using
    Lagrange.nodalReconstruct_const (extrapRefNodes_injective p' d) (u x) (-(p : ℝ) - 1)

/-- Polynomial exactness of `(d + 1)`-node ghost-cell extrapolation up to degree `d`. -/
theorem extrapolatedGhostVal_eval_poly (p : ℕ) (p' : ℤ) (d : ℕ) {qP : ℝ[X]}
    (hq : qP.natDegree ≤ d) (x h : ℝ) :
    extrapolatedGhostVal p p' d (fun ξ ↦ qP.eval ξ) x h = qP.eval (x - ((p : ℝ) + 1) * h) := by
  by_cases hh : h = 0
  · subst hh; rw [extrapolatedGhostVal_zero]; simp
  · have hξ : Function.Injective (extrapPhysNodes p' d x h) := fun i j hij ↦ by
      simp only [extrapPhysNodes_apply] at hij
      exact extrapRefNodes_injective p' d (mul_right_cancel₀ hh (add_left_cancel hij))
    rw [extrapolatedGhostVal_eq_phys_nodalReconstruct p p' d _ x hh,
      Lagrange.nodalReconstruct_eval_poly hξ hq]

/-- Extrapolated `(p + q + 2)`-point boundary stencil path `V(h)`. -/
noncomputable def extrapolatedStencilPath (p q : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E) (x h : ℝ) :
    Fin (p + q + 2) → E :=
  Function.update (combinedStencilPath p q u x h) 0 (extrapolatedGhostVal p p' d u x h)
theorem extrapolatedStencilPath_def (p q : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E) (x h : ℝ) :
    extrapolatedStencilPath p q p' d u x h =
      Function.update (combinedStencilPath p q u x h) 0 (extrapolatedGhostVal p p' d u x h) := by
  unfold extrapolatedStencilPath; rfl
@[simp, grind =] theorem extrapolatedStencilPath_zero_slot (p q : ℕ) (p' : ℤ) (d : ℕ)
    (u : ℝ → E) (x h : ℝ) :
    extrapolatedStencilPath p q p' d u x h 0 = extrapolatedGhostVal p p' d u x h := by
  rw [extrapolatedStencilPath_def]; simp
@[simp, grind =] theorem extrapolatedStencilPath_of_ne_zero (p q : ℕ) (p' : ℤ) (d : ℕ)
    (u : ℝ → E) (x h : ℝ) {m : Fin (p + q + 2)} (hm : m ≠ 0) :
    extrapolatedStencilPath p q p' d u x h m = combinedStencilPath p q u x h m := by
  rw [extrapolatedStencilPath_def]; simp [hm]
@[simp] theorem extrapolatedStencilPath_at_zero (p q : ℕ) (p' : ℤ) (d : ℕ) (u : ℝ → E) (x : ℝ) :
    extrapolatedStencilPath p q p' d u x 0 = fun _ ↦ u x := by
  ext m; by_cases hm : m = 0
  · subst hm; rw [extrapolatedStencilPath_zero_slot, extrapolatedGhostVal_zero]
  · rw [extrapolatedStencilPath_of_ne_zero p q p' d u x 0 hm, combinedStencilPath_zero]

/-- Bridge from `diffFlux` on `extrapolatedStencilPath` to `stencilRight` and `stencilLeftGhost`. -/
theorem diffFlux_extrapolatedStencilPath_eq {p q : ℕ} (fHat : (Fin (p + q + 1) → E) → E)
    (p' : ℤ) (d : ℕ) (u : ℝ → E) (x h : ℝ) :
    diffFlux fHat (extrapolatedStencilPath p q p' d u x h) = fHat (stencilRight p q u x h) -
      fHat (stencilLeftGhost p q u (extrapolatedGhostVal p p' d u x) x h) := by
  rw [diffFlux_apply]; congr 1
  · congr 1; ext k; rw [extrapolatedStencilPath_of_ne_zero p q p' d u x h (Fin.succ_ne_zero k),
      combinedStencilPath_apply, stencilRight_apply, stencilOffset_succ]; push_cast; rfl
  · congr 1; ext k; by_cases hk : k = 0
    · subst hk; simp
    · have hkc : (k.castSucc : Fin (p + q + 2)) ≠ 0 := fun h0 ↦
        hk (Fin.ext (by simpa using congrArg Fin.val h0))
      rw [extrapolatedStencilPath_of_ne_zero p q p' d u x h hkc,
        stencilLeftGhost_of_ne_zero _ _ _ _ _ _ hk, combinedStencilPath_apply, stencilLeft_apply,
        stencilOffset_castSucc]; push_cast; rfl

/-- Rightmost combined stencil index `max q q'` as a natural number (since `0 ≤ q`). -/
def qBar (q : ℕ) (q' : ℤ) : ℕ := max q q'.toNat
theorem qBar_def (q : ℕ) (q' : ℤ) : qBar q q' = max q q'.toNat := by unfold qBar; rfl
@[simp, grind =] theorem qBar_apply (q : ℕ) (q' : ℤ) : qBar q q' = max q q'.toNat := by
  unfold qBar; rfl
theorem coe_qBar (q : ℕ) (q' : ℤ) : (qBar q q' : ℤ) = max (q : ℤ) q' := by
  simp only [qBar_apply, Nat.cast_max]; omega

lemma extrapIdx_lt (p q : ℕ) (p' : ℤ) (d : ℕ) (hp' : -(p : ℤ) ≤ p') (l : Fin (d + 1)) :
    (p' + (l.val : ℤ) + (p : ℤ)).toNat < p + qBar q (p' + d) + 1 := by
  have := hp'; have := coe_qBar q (p' + d); omega
lemma interiorIdx_lt (p q : ℕ) (p' : ℤ) (d : ℕ) {m : Fin (p + q + 2)} (hm : m ≠ 0) :
    m.val - 1 < p + qBar q (p' + d) + 1 := by
  have hm0 : 0 < m.val := Nat.pos_of_ne_zero fun h0 ↦ hm (Fin.ext h0)
  have hlt := m.isLt; have hle : q ≤ qBar q (p' + d) := Nat.le_max_left _ _; omega

/-- Fixed continuous linear weight operator `W` expressing `V(h)` solely in terms of the interior
stencil `(u(x - p h), ..., u(x + qBar h))` when `-(p : ℤ) ≤ p'`. -/
noncomputable def extrapWeightCLM (p q : ℕ) (p' : ℤ) (d : ℕ) (hp' : -(p : ℤ) ≤ p') :
    (Fin (p + qBar q (p' + d) + 1) → E) →L[ℝ] (Fin (p + q + 2) → E) :=
  ContinuousLinearMap.pi fun m ↦ if hm : m = 0 then
      ∑ l : Fin (d + 1), extrapWeight p p' d l •
        ContinuousLinearMap.proj ⟨(p' + (l.val : ℤ) + (p : ℤ)).toNat, extrapIdx_lt p q p' d hp' l⟩
    else ContinuousLinearMap.proj ⟨m.val - 1, interiorIdx_lt p q p' d hm⟩
theorem extrapWeightCLM_def (p q : ℕ) (p' : ℤ) (d : ℕ) (hp' : -(p : ℤ) ≤ p') :
    extrapWeightCLM (E := E) p q p' d hp' = ContinuousLinearMap.pi fun m ↦ if hm : m = 0 then
        ∑ l : Fin (d + 1), extrapWeight p p' d l • ContinuousLinearMap.proj
          ⟨(p' + (l.val : ℤ) + (p : ℤ)).toNat, extrapIdx_lt p q p' d hp' l⟩
      else ContinuousLinearMap.proj ⟨m.val - 1, interiorIdx_lt p q p' d hm⟩ := by
  unfold extrapWeightCLM; rfl
@[simp, grind =] theorem extrapWeightCLM_apply (p q : ℕ) (p' : ℤ) (d : ℕ) (hp' : -(p : ℤ) ≤ p')
    (v : Fin (p + qBar q (p' + d) + 1) → E) (m : Fin (p + q + 2)) :
    extrapWeightCLM p q p' d hp' v m = if hm : m = 0 then
        ∑ l : Fin (d + 1), extrapWeight p p' d l •
          v ⟨(p' + (l.val : ℤ) + (p : ℤ)).toNat, extrapIdx_lt p q p' d hp' l⟩
      else v ⟨m.val - 1, interiorIdx_lt p q p' d hm⟩ := by
  rw [extrapWeightCLM_def, ContinuousLinearMap.pi_apply]; split_ifs with hm
  · rw [FunLike.coe_sum, Finset.sum_apply]; rfl
  · rfl
@[simp] theorem extrapWeightCLM_const (p q : ℕ) (p' : ℤ) (d : ℕ) (hp' : -(p : ℤ) ≤ p') (c : E) :
    extrapWeightCLM p q p' d hp' (fun _ ↦ c) = fun _ ↦ c := by
  ext m; rw [extrapWeightCLM_apply]; split_ifs with hm
  · simp only [extrapWeight_apply, ← Lagrange.nodalReconstruct_apply]
    exact Lagrange.nodalReconstruct_const (extrapRefNodes_injective p' d) c (-(p : ℝ) - 1)
  · rfl

/-- Exact structural representation `V(h) = W(u(x - p h), ..., u(x + qBar h))` for all `h : ℝ`. -/
theorem extrapolatedStencilPath_eq_extrapWeightCLM (p q : ℕ) (p' : ℤ) (d : ℕ)
    (hp' : -(p : ℤ) ≤ p') (u : ℝ → E) (x h : ℝ) :
    extrapolatedStencilPath p q p' d u x h =
      extrapWeightCLM p q p' d hp' (stencilRight p (qBar q (p' + d)) u x h) := by
  ext m; rw [extrapWeightCLM_apply]; split_ifs with hm
  · subst hm; rw [extrapolatedStencilPath_zero_slot, extrapolatedGhostVal_apply,
      Lagrange.nodalReconstruct_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [extrapWeight_apply, stencilRight_apply, extrapPhysNodes_apply]; congr 1
    have hidx : (((p' + (l.val : ℤ) + (p : ℤ)).toNat : ℤ) - (p : ℤ)) = p' + (l.val : ℤ) := by omega
    have hcast : ((((p' + (l.val : ℤ) + (p : ℤ)).toNat : ℕ) : ℤ) - (p : ℤ) : ℝ) =
        (p' : ℝ) + (l.val : ℝ) := by exact_mod_cast hidx
    rw [hcast]
  · rw [extrapolatedStencilPath_of_ne_zero p q p' d u x h hm,
      combinedStencilPath_apply, stencilRight_apply, stencilOffset_apply]
    have hm0 : 1 ≤ m.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hm (Fin.ext h0)
    congr 2; simp only [Int.ofNat_sub hm0]; push_cast; ring

/-- Quantitative Cauchy–Rolle remainder bound for `(d + 1)`-node Lagrange ghost-cell extrapolation
on `[x - (p + 1) * h, x + qBar * h]`. -/
theorem norm_sub_extrapolatedGhostVal_le {p q : ℕ} {p' : ℤ} {d : ℕ} (hp' : -(p : ℤ) ≤ p')
    {u : ℝ → E} {x h B : ℝ} (hh : 0 < h)
    (hu : ContDiffOn ℝ (d + 1) u
      (Set.Icc (x - ((p : ℝ) + 1) * h) (x + (qBar q (p' + d) : ℝ) * h)))
    (hB : ∀ ξ ∈ Set.Icc (x - ((p : ℝ) + 1) * h) (x + (qBar q (p' + d) : ℝ) * h),
      ‖iteratedDerivWithin (d + 1) u
        (Set.Icc (x - ((p : ℝ) + 1) * h) (x + (qBar q (p' + d) : ℝ) * h)) ξ‖ ≤ B) :
    ‖u (x - ((p : ℝ) + 1) * h) - extrapolatedGhostVal p p' d u x h‖ ≤
      B / ((d + 1).factorial : ℝ) *
        (((p : ℝ) + 1 + (qBar q (p' + d) : ℝ)) ^ (d + 1)) * h ^ (d + 1) := by
  let a : ℝ := x - ((p : ℝ) + 1) * h; let b : ℝ := x + (qBar q (p' + d) : ℝ) * h
  have hab : a < b := by
    have : (0 : ℝ) < (p : ℝ) + 1 + (qBar q (p' + d) : ℝ) := by positivity
    dsimp [a, b]; nlinarith
  have hξ_inj : Function.Injective (extrapPhysNodes p' d x h) := fun i j hij ↦ by
    simp only [extrapPhysNodes_apply] at hij
    exact extrapRefNodes_injective p' d (mul_right_cancel₀ hh.ne' (add_left_cancel hij))
  have hξ_mem : ∀ l : Fin (d + 1), extrapPhysNodes p' d x h l ∈ Set.Icc a b := fun l ↦ by
    have hlo : -(p : ℝ) ≤ (p' : ℝ) + (l.val : ℝ) :=
      by exact_mod_cast (show -(p : ℤ) ≤ p' + (l.val : ℤ) by omega)
    have hhi : (p' : ℝ) + (l.val : ℝ) ≤ (qBar q (p' + d) : ℝ) :=
      by exact_mod_cast (show p' + (l.val : ℤ) ≤ (qBar q (p' + d) : ℤ) by rw [coe_qBar]; omega)
    exact ⟨by dsimp [a]; rw [extrapPhysNodes_apply]; nlinarith,
      by dsimp [b]; rw [extrapPhysNodes_apply]; nlinarith⟩
  rw [extrapolatedGhostVal_eq_phys_nodalReconstruct p p' d u x hh.ne']
  have hba : b - a = ((p : ℝ) + 1 + (qBar q (p' + d) : ℝ)) * h := by dsimp [a, b]; ring
  exact (Lagrange.norm_sub_nodalReconstruct_le_pow hab hξ_inj hξ_mem hu hB
    (Set.left_mem_Icc.mpr hab.le)).trans_eq (by rw [hba, mul_pow]; ring)

/-- Asymptotic `O(h^{d+1})` accuracy of `(d + 1)`-node Lagrange ghost-cell extrapolation. -/
theorem sub_extrapolatedGhostVal_isBigO {p q : ℕ} {p' : ℤ} {d : ℕ} (hp' : -(p : ℤ) ≤ p')
    {u : ℝ → E} {U : Set ℝ} {x : ℝ} (hU_open : IsOpen U) (hxU : x ∈ U)
    (hu : ContDiffOn ℝ (d + 1) u U) :
    (fun h : ℝ ↦ u (x - ((p : ℝ) + 1) * h) - extrapolatedGhostVal p p' d u x h)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (d + 1)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
  let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hIcc : Set.Icc (x - δ) (x + δ) ⊆ U := fun ξ hξ ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq]; exact abs_lt.mpr
      ⟨by linarith [hξ.1, show δ = ε / 2 from rfl], by linarith [hξ.2, show δ = ε / 2 from rfl]⟩)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hu.mono hIcc).continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc (by linarith))).norm)
  let R : ℝ := (p : ℝ) + 1 + (qBar q (p' + d) : ℝ); have hR : 0 < R := by dsimp [R]; positivity
  refine Asymptotics.IsBigO.of_bound (B / ((d + 1).factorial : ℝ) * (R ^ (d + 1))) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with h hh
  have hRh : R * h < δ := by linarith [(lt_div_iff₀ hR).mp hh.2]
  have hsub : Set.Icc (x - ((p : ℝ) + 1) * h) (x + (qBar q (p' + d) : ℝ) * h) ⊆
      Set.Icc (x - δ) (x + δ) := Set.Icc_subset_Icc
    (by dsimp [R] at hRh; nlinarith [hh.1, Nat.cast_nonneg (α := ℝ) (qBar q (p' + d))])
    (by dsimp [R] at hRh; nlinarith [hh.1, Nat.cast_nonneg (α := ℝ) p])
  have hab : x - ((p : ℝ) + 1) * h < x + (qBar q (p' + d) : ℝ) * h :=
    by nlinarith [hh.1, Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) (qBar q (p' + d))]
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 (d + 1))]
  refine norm_sub_extrapolatedGhostVal_le hp' hh.1 ((hu.mono hIcc).mono hsub) fun ξ hξ ↦ ?_
  have hcd := hu.contDiffAt (hU_open.mem_nhds (hIcc (hsub hξ)))
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hcd hξ,
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith)) hcd (hsub hξ)]
  simpa only [Real.norm_eq_abs, abs_norm] using hB ξ (hsub hξ)

private lemma tendsto_affine_ray_nhdsGT (x a : ℝ) :
    Filter.Tendsto (fun h : ℝ ↦ x + a * h) (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
  have hc : ContinuousAt (fun h : ℝ ↦ x + a * h) 0 := by fun_prop
  simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private lemma comp_isBigO_of_contDiffAt_one {N : ℕ} {l : Filter ℝ}
    {Ψ : (Fin N → E) → E} {a₀ : Fin N → E} {V₁ V₂ : ℝ → Fin N → E} {w : ℝ → ℝ}
    (hΨ : ContDiffAt ℝ 1 Ψ a₀) (h1 : Filter.Tendsto V₁ l (nhds a₀))
    (h2 : Filter.Tendsto V₂ l (nhds a₀)) (hdiff : (fun h ↦ V₁ h - V₂ h) =O[l] w) :
    (fun h ↦ Ψ (V₁ h) - Ψ (V₂ h)) =O[l] w := by
  obtain ⟨K, W, hW, hLip⟩ := hΨ.exists_lipschitzOnWith; obtain ⟨C, _, hCw⟩ := hdiff.exists_nonneg
  refine Asymptotics.IsBigO.of_bound ((K : ℝ) * C) ?_
  filter_upwards [h1.eventually hW, h2.eventually hW, hCw.bound] with h hm1 hm2 hB
  have hd := lipschitzOnWith_iff_dist_le_mul.mp hLip _ hm1 _ hm2
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact (hd.trans (mul_le_mul_of_nonneg_left hB K.coe_nonneg)).trans_eq (by ring)

/-- Flux perturbation bound `F(h) - G(h) = O(h^{d+1})` and extrapolated order `min r d + 1`. -/
theorem diffFlux_sub_extrapolated_isBigO {p q : ℕ} {p' : ℤ} {d : ℕ} (hp' : -(p : ℤ) ≤ p')
    {fHat : (Fin (p + q + 1) → E) → E} {u : ℝ → E} {U : Set ℝ} {x : ℝ}
    (hU_open : IsOpen U) (hxU : x ∈ U) (hu : ContDiffOn ℝ (d + 1) u U)
    (hfHat : ContDiffAt ℝ 1 fHat (fun _ ↦ u x)) :
    (fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q u x h) -
        diffFlux fHat (extrapolatedStencilPath p q p' d u x h))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (d + 1)) := by
  have hu_cont : ContinuousAt u x := hu.continuousOn.continuousAt (hU_open.mem_nhds hxU)
  have htendU : Filter.Tendsto (combinedStencilPath p q u x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ ↦ u x)) :=
    tendsto_pi_nhds.mpr fun m ↦ hu_cont.tendsto.comp (tendsto_affine_ray_nhdsGT x _)
  have htendS : Filter.Tendsto (stencilRight p (qBar q (p' + d)) u x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ ↦ u x)) := tendsto_pi_nhds.mpr fun k ↦ by
    simp only [stencilRight_apply]; exact hu_cont.tendsto.comp (tendsto_affine_ray_nhdsGT x _)
  have htendV : Filter.Tendsto (extrapolatedStencilPath p q p' d u x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ ↦ u x)) := by
    rw [funext (extrapolatedStencilPath_eq_extrapWeightCLM p q p' d hp' u x),
      ← extrapWeightCLM_const p q p' d hp' (u x)]
    exact ((extrapWeightCLM (E := E) p q p' d hp').continuous.tendsto _).comp htendS
  obtain ⟨C, _, hCw⟩ := (sub_extrapolatedGhostVal_isBigO (q := q) hp' hU_open hxU hu).exists_nonneg
  have hUV : (fun h ↦ combinedStencilPath p q u x h - extrapolatedStencilPath p q p' d u x h)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (d + 1)) := by
    refine Asymptotics.IsBigO.of_bound C ?_; filter_upwards [hCw.bound] with h hB
    refine ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m ↦ ?_).trans hB
    by_cases hm : m = 0
    · subst hm; simp only [Pi.sub_apply, combinedStencilPath_apply, stencilOffset_zero,
        extrapolatedStencilPath_zero_slot]
      rw [show x + ((-(p : ℤ) - 1 : ℤ) : ℝ) * h = x - ((p : ℝ) + 1) * h by push_cast; ring]
    · simp [hm]
  exact comp_isBigO_of_contDiffAt_one
    (contDiffAt_diffFlux (a := fun _ : Fin (p + q + 2) ↦ u x) hfHat hfHat) htendU htendV hUV

theorem extrapolated_diffFlux_sub_smul_isBigO {p q r : ℕ} {p' : ℤ} {d : ℕ}
    (hp' : -(p : ℤ) ≤ p') {f : E → E} {fHat : (Fin (p + q + 1) → E) → E}
    {u : ℝ → E} {U : Set ℝ} {x : ℝ} (hU_open : IsOpen U) (hxU : x ∈ U)
    (hu : ContDiffOn ℝ (d + 1) u U) (hfHat : ContDiffAt ℝ 1 fHat (fun _ ↦ u x))
    (hexact : (fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q u x h) - h • deriv (f ∘ u) x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1))) :
    (fun h : ℝ ↦ diffFlux fHat (extrapolatedStencilPath p q p' d u x h) - h • deriv (f ∘ u) x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (min r d + 1)) := by
  have h1 := hexact.trans (isBigO_pow_le_nhdsGT (Nat.add_le_add_right (Nat.min_le_left r d) 1))
  have h2 := (diffFlux_sub_extrapolated_isBigO hp' hU_open hxU hu hfHat).trans
    (isBigO_pow_le_nhdsGT (Nat.add_le_add_right (Nat.min_le_right r d) 1))
  exact (h1.sub h2).congr' (Filter.Eventually.of_forall fun h ↦ by dsimp only; abel)
    Filter.EventuallyEq.rfl

private lemma contDiffAt_diffFlux_comp_weight {p q : ℕ} {p' : ℤ} {d : ℕ} (hp' : -(p : ℤ) ≤ p')
    {α : ℕ∞ω} {fHat : (Fin (p + q + 1) → E) → E} {u₀ : E}
    (hfHat : ContDiffAt ℝ α fHat (fun _ ↦ u₀)) :
    ContDiffAt ℝ α (fun v ↦ diffFlux fHat (extrapWeightCLM p q p' d hp' v)) (fun _ ↦ u₀) := by
  have h1 : ContDiffAt ℝ α (diffFlux fHat) (extrapWeightCLM (E := E) p q p' d hp' (fun _ ↦ u₀)) :=
    by rw [extrapWeightCLM_const]; exact contDiffAt_diffFlux hfHat hfHat
  exact h1.comp (fun _ ↦ u₀) (extrapWeightCLM (E := E) p q p' d hp').contDiff.contDiffAt

/-- Derivative jet characterization for the extrapolated flux difference `G(h)` at `h = 0`:
`G'(0) = (f ∘ u)'(x)` and `G^{(n)}(0) = 0` for `2 ≤ n ≤ min r d`. -/
theorem extrapolated_diffFlux_iteratedDeriv_zero {p q r : ℕ} {p' : ℤ} {d : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hp' : -(p : ℤ) ≤ p')
    {f : E → E} {fHat : (Fin (p + q + 1) → E) → E} {u : ℝ → E} {U : Set ℝ} {x : ℝ}
    (hU_open : IsOpen U) (hxU : x ∈ U) (hu : ContDiffOn ℝ (max (r + 1) (d + 1) : ℕ) u U)
    (hfHat : ContDiffAt ℝ (min r d + 1 : ℕ) fHat (fun _ ↦ u x))
    (hexact : (fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q u x h) - h • deriv (f ∘ u) x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1))) :
    deriv (fun h ↦ diffFlux fHat (extrapolatedStencilPath p q p' d u x h)) 0 = deriv (f ∘ u) x ∧
      ∀ n ∈ Finset.Icc 2 (min r d),
        iteratedDeriv n (fun h ↦ diffFlux fHat (extrapolatedStencilPath p q p' d u x h)) 0 = 0 := by
  have hu_at : ContDiffAt ℝ (min r d + 1 : ℕ) u x :=
    (hu.of_le (Nat.cast_le.mpr ((Nat.add_le_add_right (Nat.min_le_left r d) 1).trans
      (Nat.le_max_left _ _)))).contDiffAt (hU_open.mem_nhds hxU)
  have hGO := extrapolated_diffFlux_sub_smul_isBigO hp' hU_open hxU
    (hu.of_le (Nat.cast_le.mpr (Nat.le_max_right _ _))) (hfHat.of_le (by norm_cast; omega)) hexact
  have hS : ContDiffAt ℝ (min r d + 1 : ℕ) (stencilRight p (qBar q (p' + d)) u x) 0 :=
    contDiffAt_pi.mpr fun k ↦ by
      simp only [stencilRight_apply]
      exact (by simpa using hu_at : ContDiffAt ℝ (min r d + 1 : ℕ) u
        (x + ((k : ℤ) - (p : ℤ)) * 0)).comp 0 (by fun_prop)
  have hS0 : stencilRight p (qBar q (p' + d)) u x 0 = fun _ ↦ u x := by
    ext k; simp [stencilRight_apply]
  have hG : ContDiffAt ℝ (min r d + 1 : ℕ)
      (fun h ↦ diffFlux fHat (extrapolatedStencilPath p q p' d u x h)) 0 := by
    simp_rw [extrapolatedStencilPath_eq_extrapWeightCLM p q p' d hp' u x]
    exact (hS0.symm ▸ contDiffAt_diffFlux_comp_weight (q := q) (d := d) hp' hfHat).comp 0 hS
  exact (sub_smul_isBigO_pow_succ_nhdsGT_iff (by simp) (le_min hr hd) hG).mp hGO

omit [NormedSpace ℝ E] in
private lemma isBigO_pi_of_forall {N : ℕ} {l : Filter ℝ} {g : ℝ → Fin N → E} {w : ℝ → ℝ}
    (h : ∀ k : Fin N, (fun t ↦ g t k) =O[l] w) : g =O[l] w := by
  choose C hC hCw using fun k ↦ (h k).exists_nonneg
  refine Asymptotics.IsBigO.of_bound (∑ k : Fin N, C k) ?_
  filter_upwards [Filter.eventually_all.mpr fun k ↦ (hCw k).bound] with t hB
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hC k)
    (norm_nonneg (w t)))).mpr fun k ↦ (hB k).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ k))
    (norm_nonneg _)

/-- Reduced-stencil regularity theorem: `C^{min r d + 1}` regularity solely on the interior span
`[x - p h₀, x + qBar h₀]` (`0 < h₀`) suffices for `O(h ^ min r d)` accuracy. -/
theorem extrapolated_quotient_isBigO_of_reducedStencil {p q r : ℕ} {p' : ℤ} {d : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hp' : -(p : ℤ) ≤ p')
    {f : E → E} {fHat : (Fin (p + q + 1) → E) → E} {u : ℝ → E} {x h₀ : ℝ} (hh₀ : 0 < h₀)
    (hf : DifferentiableAt ℝ f (u x)) (hfHat : ContDiffAt ℝ 1 fHat (fun _ ↦ u x))
    (hscheme : ∀ P : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) P → P x = u x →
      (fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q P x h) - h • deriv (f ∘ P) x)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1)))
    (hu : ContDiffOn ℝ (min r d + 1 : ℕ) u
      (Set.Icc (x - (p : ℝ) * h₀) (x + (qBar q (p' + d) : ℝ) * h₀))) :
    (fun h : ℝ ↦ h⁻¹ • diffFlux fHat (extrapolatedStencilPath p q p' d u x h) -
        fderiv ℝ f (u x) (iteratedDerivWithin 1 u
          (Set.Icc (x - (p : ℝ) * h₀) (x + (qBar q (p' + d) : ℝ) * h₀)) x))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ min r d) := by
  let r' : ℕ := min r d
  let I : Set ℝ := Set.Icc (x - (p : ℝ) * h₀) (x + (qBar q (p' + d) : ℝ) * h₀)
  have hxI : x ∈ I := ⟨by nlinarith, by nlinarith⟩; let P : ℝ → E := taylorWithinEval u r' I x
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun ξ ↦ taylorWithinEval u r' I x ξ); simp_rw [taylor_within_apply]
    exact ContDiff.sum fun k _ ↦
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow k)).smul contDiff_const)
  have hPx : P x = u x := taylorWithinEval_self u r' I x
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := le_min hr hd; omega : r' ≠ 0)
  have hderivP : deriv P x = iteratedDerivWithin 1 u I x := by
    rw [(show HasDerivAt P (taylorWithinEval (derivWithin u I) m I x x) x by
      dsimp [P]; rw [hm]; exact hasDerivAt_taylorWithinEval_succ u m).deriv,
      taylorWithinEval_self, iteratedDerivWithin_one]
  have hGP : (fun h : ℝ ↦ diffFlux fHat (extrapolatedStencilPath p q p' d P x h) -
      h • fderiv ℝ f (u x) (iteratedDerivWithin 1 u I x))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r' + 1)) := by
    rw [← hderivP, ← ((hPx.symm ▸ hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f (u x)) (P x)
      ).comp_hasDerivAt x (hP_smooth.differentiable (by simp) x).hasDerivAt).deriv]
    exact extrapolated_diffFlux_sub_smul_isBigO hp' isOpen_univ (Set.mem_univ x)
      (hP_smooth.of_le (by simp)).contDiffOn (hPx.symm ▸ hfHat) (hscheme P hP_smooth hPx)
  have hTaylorO : (fun ξ ↦ u ξ - P ξ) =O[nhdsWithin x I] (fun ξ ↦ (ξ - x) ^ (r' + 1)) :=
    ((taylor_isLittleO (convex_Icc _ _) hxI hu).isBigO.add
      (isBigO_smul_pow (l := nhdsWithin x I) (((r' : ℝ) + 1) * (r' ! : ℝ))⁻¹
        (iteratedDerivWithin (r' + 1) u I x) (fun ξ ↦ ξ - x) (r' + 1))).congr'
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [P]; rw [taylorWithinEval_succ]; abel)
      Filter.EventuallyEq.rfl
  have hray : ∀ k : Fin (p + qBar q (p' + d) + 1),
      Filter.Tendsto (fun h : ℝ ↦ x + ((k.val : ℝ) - (p : ℝ)) * h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin x I) := fun k ↦
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_affine_ray_nhdsGT x _, by
      filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh
      have hlo : -(p : ℝ) ≤ (k.val : ℝ) - (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
      have hhi : (k.val : ℝ) - (p : ℝ) ≤ (qBar q (p' + d) : ℝ) := by
        have hklt : (k.val : ℝ) ≤ (p : ℝ) + (qBar q (p' + d) : ℝ) :=
          by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
        linarith
      exact ⟨by nlinarith [hh.1, hh.2], by nlinarith [hh.1, hh.2]⟩⟩
  have hpi : (fun h : ℝ ↦ stencilRight p (qBar q (p' + d)) u x h -
      stencilRight p (qBar q (p' + d)) P x h)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r' + 1)) :=
    isBigO_pi_of_forall fun k ↦ ((hTaylorO.comp_tendsto (hray k)).trans
      (by
        have hpow := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (r' + 1))
          (nhdsWithin 0 (Set.Ioi 0))).const_mul_left (((k.val : ℝ) - (p : ℝ)) ^ (r' + 1))
        exact hpow.congr' (Filter.Eventually.of_forall fun h ↦ by
          dsimp only [Function.comp_apply]; rw [add_sub_cancel_left, mul_pow])
          Filter.EventuallyEq.rfl)).congr'
      (Filter.Eventually.of_forall fun h ↦ by simp [stencilRight_apply]) Filter.EventuallyEq.rfl
  have htend : ∀ {g : ℝ → E}, ContinuousWithinAt g I x → g x = u x →
      Filter.Tendsto (stencilRight p (qBar q (p' + d)) g x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun _ ↦ u x)) := fun hg hgx ↦
    tendsto_pi_nhds.mpr fun k ↦ by
      simpa only [Function.comp_def, stencilRight_apply, Int.cast_natCast, ← hgx] using
        hg.tendsto.comp (hray k)
  have hGu_GP : (fun h : ℝ ↦ diffFlux fHat (extrapolatedStencilPath p q p' d u x h) -
      diffFlux fHat (extrapolatedStencilPath p q p' d P x h))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r' + 1)) := by
    simpa only [← extrapolatedStencilPath_eq_extrapWeightCLM] using
      comp_isBigO_of_contDiffAt_one (contDiffAt_diffFlux_comp_weight hp' hfHat)
        (htend (hu.continuousOn.continuousWithinAt hxI) rfl)
        (htend hP_smooth.continuous.continuousWithinAt hPx) hpi
  exact (quotient_sub_isBigO_iff_smul _ _).mpr ((hGu_GP.add hGP).congr'
    (Filter.Eventually.of_forall fun h ↦ sub_add_sub_cancel _ _ _) Filter.EventuallyEq.rfl)

/-- Open-set corollary on `U` containing `[x - p h₀, x + qBar h₀]` (`0 < h₀`). -/
theorem extrapolated_quotient_isBigO_of_convex_open {p q r : ℕ} {p' : ℤ} {d : ℕ}
    (hr : 1 ≤ r) (hd : 1 ≤ d) (hp' : -(p : ℤ) ≤ p')
    {f : E → E} {fHat : (Fin (p + q + 1) → E) → E} {u : ℝ → E} {U : Set ℝ} {x h₀ : ℝ}
    (hh₀ : 0 < h₀) (hU_open : IsOpen U)
    (hIcc_sub : Set.Icc (x - (p : ℝ) * h₀) (x + (qBar q (p' + d) : ℝ) * h₀) ⊆ U)
    (hf : DifferentiableAt ℝ f (u x)) (hfHat : ContDiffAt ℝ 1 fHat (fun _ ↦ u x))
    (hscheme : ∀ P : ℝ → E, ContDiff ℝ (⊤ : ℕ∞) P → P x = u x →
      (fun h : ℝ ↦ diffFlux fHat (combinedStencilPath p q P x h) - h • deriv (f ∘ P) x)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ (r + 1)))
    (hu : ContDiffOn ℝ (min r d + 1 : ℕ) u U) :
    (fun h : ℝ ↦ h⁻¹ • diffFlux fHat (extrapolatedStencilPath p q p' d u x h) - deriv (f ∘ u) x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ min r d) := by
  let I : Set ℝ := Set.Icc (x - (p : ℝ) * h₀) (x + (qBar q (p' + d) : ℝ) * h₀)
  have hspan : 0 < p + qBar q (p' + d) := by have := coe_qBar q (p' + d); omega
  have hI_lt : x - (p : ℝ) * h₀ < x + (qBar q (p' + d) : ℝ) * h₀ := by
    have : (0 : ℝ) < (p : ℝ) + (qBar q (p' + d) : ℝ) := by exact_mod_cast hspan
    nlinarith
  have hxI : x ∈ I := ⟨by nlinarith, by nlinarith⟩
  have hu_at : ContDiffAt ℝ (min r d + 1 : ℕ) u x := hu.contDiffAt (hU_open.mem_nhds (hIcc_sub hxI))
  have hu_diff : DifferentiableAt ℝ u x :=
    hu_at.differentiableAt (by positivity : ((min r d + 1 : ℕ) : ℕ∞ω) ≠ 0)
  rw [(hf.hasFDerivAt.comp_hasDerivAt x hu_diff.hasDerivAt).deriv, ← iteratedDeriv_one (f := u),
    ← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hI_lt)
      (hu_at.of_le (by norm_cast; omega)) hxI]
  exact extrapolated_quotient_isBigO_of_reducedStencil hr hd hp' hh₀ hf hfHat hscheme
    (hu.mono hIcc_sub)

/-- Sharpness of the order drop `r' = min r (s - 1)` on actual polynomial Lagrange extrapolation:
for `fHat(a_0, a_1) = (a_0 + a_1) / 2` (`r = 2`, `p = 0`, `q = 1`) on `f = id`, 2-node linear
Lagrange extrapolation (`d = 1`, `s = 2`, `p' = 0`) on `u(ξ) = ξ ^ 2` at `x = 0` has error `h`. -/
theorem lagrange_extrapolated_order_drop_sharp :
    let fHat : (Fin 2 → ℝ) → ℝ := fun v ↦ (1 / 2) * (v 0 + v 1)
    let u : ℝ → ℝ := fun ξ ↦ ξ ^ 2
    ((fun h : ℝ ↦ diffFlux (p := 0) (q := 1) fHat (combinedStencilPath 0 1 u 0 h) -
        h • deriv (id ∘ u) 0) =O[nhds 0] (fun h : ℝ ↦ h ^ (2 + 1))) ∧
    ((fun h : ℝ ↦ h⁻¹ • diffFlux (p := 0) (q := 1) fHat (extrapolatedStencilPath 0 1 0 1 u 0 h) -
        deriv (id ∘ u) 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ min 2 1)) ∧
    ¬ ((fun h : ℝ ↦ h⁻¹ • diffFlux (p := 0) (q := 1) fHat (extrapolatedStencilPath 0 1 0 1 u 0 h) -
        deriv (id ∘ u) 0) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h : ℝ ↦ h ^ 2)) := by
  intro fHat u
  have hdu : deriv (id ∘ u) 0 = 0 := by
    change deriv (fun ξ : ℝ ↦ ξ ^ 2) 0 = 0
    rw [(hasDerivAt_pow 2 (0 : ℝ)).deriv]; norm_num
  have hexact : (fun h : ℝ ↦ diffFlux (p := 0) (q := 1) fHat (combinedStencilPath 0 1 u 0 h) -
      h • deriv (id ∘ u) 0) =O[nhds 0] (fun h : ℝ ↦ h ^ (2 + 1)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_; filter_upwards with h
    have hv : diffFlux (p := 0) (q := 1) fHat (combinedStencilPath 0 1 u 0 h) -
        h • deriv (id ∘ u) 0 = 0 := by
      rw [hdu, smul_zero, sub_zero]
      simp [diffFlux_apply, fHat, combinedStencilPath_apply, u]
    rw [hv, norm_zero, zero_mul]
  have hghost : ∀ h : ℝ, extrapolatedGhostVal 0 0 1 u 0 h = -h ^ 2 := fun h ↦ by
    let qP : ℝ[X] := Polynomial.C (h ^ 2) * Polynomial.X
    have hdeg : qP.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hm : (fun l : Fin 2 ↦ u (extrapPhysNodes 0 1 0 h l)) =
        fun l ↦ qP.eval (extrapRefNodes 0 1 l) := by ext l; fin_cases l <;> simp [u, qP]
    rw [extrapolatedGhostVal_apply, hm,
      Lagrange.nodalReconstruct_eval_poly (extrapRefNodes_injective 0 1) hdeg]; simp [qP]
  have hquot : ∀ h : ℝ, h ≠ 0 →
      h⁻¹ • diffFlux (p := 0) (q := 1) fHat (extrapolatedStencilPath 0 1 0 1 u 0 h) -
        deriv (id ∘ u) 0 = h := fun h hh ↦ by
    simp only [diffFlux_apply, fHat, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.castSucc_zero, Fin.castSucc_one, extrapolatedStencilPath_zero_slot,
      extrapolatedStencilPath_of_ne_zero 0 1 0 1 u 0 h (by decide : (1 : Fin 3) ≠ 0),
      extrapolatedStencilPath_of_ne_zero 0 1 0 1 u 0 h (by decide : (2 : Fin 3) ≠ 0),
      combinedStencilPath_apply, stencilOffset_apply, Fin.val_one, Fin.val_two,
      CharP.cast_eq_zero, Nat.cast_one, Nat.cast_ofNat, hghost h, u, hdu, smul_eq_mul]
    push_cast; field_simp [hh]; ring
  refine ⟨hexact, (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 1) _).congr'
    (by filter_upwards [self_mem_nhdsWithin] with h hh; rw [pow_one, hquot h hh.ne'])
    Filter.EventuallyEq.rfl, fun hbad ↦ one_ne_zero (eq_zero_of_pow_smul_isBigO_succ
    (hbad.congr' (by filter_upwards [self_mem_nhdsWithin] with h hh
                     rw [hquot h hh.ne', pow_one, smul_eq_mul, mul_one]) Filter.EventuallyEq.rfl))⟩

end NormedCalculus

end Papers.arxiv_2501_17103.ExtrapolationAccuracy
