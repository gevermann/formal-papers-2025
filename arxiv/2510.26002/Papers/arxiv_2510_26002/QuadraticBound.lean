module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.TsallisDivergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quadratic Regime and Lorentz-Tail Quantities for Linear CKP Bounds

Admissibility predicate `IsRenyiLinearConst` for the linear Rényi–Tsallis inequality
$|\int u\,d\nu| \le K \sqrt{T_\alpha(\nu \Vert \mu)}$, the Lorentz-tail quantities
`eLorentzTailPow`, `eLorentzTail`, and `lorentzTail`, Lebesgue-norm comparison
$K_p \le \|u\|_{2p-2}$ and $L^p / L^2$ truncation bounds, the $L^2(\mu)$ necessity and lower
bound $\int u^2\,d\mu \le K^2 \alpha / 2$ for $\alpha > 1$, the two-sided sharp constant bounds
$\sqrt{2 / \alpha} \|u\|_2 \le K_{\mathrm{opt}} \le \|u\|_2$ for $\alpha \ge 2$, and the
quadratic-variational linearization equivalence.

## Main declarations

* `Papers.arxiv_2510_26002.IsRenyiLinearConst`: admissibility of $K \ge 0$ in
  $|\int u\,d\nu| \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ over probability measures $\nu \ll \mu$.
* `Papers.arxiv_2510_26002.eLorentzTailPow`, `Papers.arxiv_2510_26002.eLorentzTail`,
  `Papers.arxiv_2510_26002.lorentzTail`: Lorentz-tail quantities $K_p(u)^{2p-2}$ and $K_p(u)$,
  specialization $K_2 = \|u\|_2$, $K_p(u) \le \|u\|_{2p-2}$, and $L^p / L^2$ moment bounds.
* `Papers.arxiv_2510_26002.memLp_two_and_integral_sq_le_of_isRenyiLinearConst`,
  `Papers.arxiv_2510_26002.sqrt_two_div_mul_toReal_eLpNorm_two_le_of_isRenyiLinearConst`:
  necessary $L^2(\mu)$ integrability and lower bound for $\alpha > 1$.
* `Papers.arxiv_2510_26002.isRenyiLinearConst_toReal_eLpNorm_two`,
  `Papers.arxiv_2510_26002.exists_isRenyiLinearConst_iff_memLp_two_of_two_le`,
  `Papers.arxiv_2510_26002.sInf_isRenyiLinearConst_bounds_of_two_le`: $\alpha \ge 2$
  characterization and two-sided optimal-constant bounds.
* `Papers.arxiv_2510_26002.isRenyiLinearConst_iff_forall_isTsallisLinearBound`: quadratic
  variational equivalence between $|\int u\,d\nu| \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ and
  $\int ((4 / K)\lambda u - 4\lambda^2)\,d\nu \le T_\alpha(\nu \Vert \mu)$.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 2 (equations `(2.5)`, `(2.6)`, `(2.8)` and Theorem 2.3(b)), Section 9 (Lemma 9.1 and
  Corollary 9.2), and Section 10 (Lemma 10.1 and equation `(10.9)`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### Linear Rényi–Tsallis admissibility predicate -/

section RenyiLinearConst

variable {E : Type*} [MeasurableSpace E]

/-- Admissibility of $K \ge 0$ in the linear CKP inequality
$|\int u\,d\nu| \le K \sqrt{T_\alpha(\nu \Vert \mu)}$ across all probability measures $\nu \ll \mu$
for which $u$ admits a semi-bounded extended-real integral under $\nu$. -/
def IsRenyiLinearConst (α : ℝ) (μ : Measure E) (u : E → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral u ν →
    max (erealIntegral u ν) (-erealIntegral u ν) ≤
      ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `IsRenyiLinearConst`. -/
theorem isRenyiLinearConst_def (α : ℝ) (μ : Measure E) (u : E → ℝ) (K : ℝ) :
    IsRenyiLinearConst α μ u K ↔
      0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral u ν →
        max (erealIntegral u ν) (-erealIntegral u ν) ≤
          ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) := by rfl

/-- Simplification characterization of `IsRenyiLinearConst`. -/
@[simp, grind =]
theorem isRenyiLinearConst_iff {α : ℝ} {μ : Measure E} {u : E → ℝ} {K : ℝ} :
    IsRenyiLinearConst α μ u K ↔
      0 ≤ K ∧ ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ → HasERealIntegral u ν →
        max (erealIntegral u ν) (-erealIntegral u ν) ≤
          ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) := by rfl

/-- Nonnegativity of any admissible constant in `IsRenyiLinearConst`. -/
theorem IsRenyiLinearConst.nonneg {α : ℝ} {μ : Measure E} {u : E → ℝ} {K : ℝ}
    (hK : IsRenyiLinearConst α μ u K) : 0 ≤ K := hK.1

/-- Monotonicity of `IsRenyiLinearConst` in the constant $K$. -/
theorem IsRenyiLinearConst.mono {α : ℝ} {μ : Measure E} {u : E → ℝ} {K₁ K₂ : ℝ}
    (hK : IsRenyiLinearConst α μ u K₁) (hK₁₂ : K₁ ≤ K₂) : IsRenyiLinearConst α μ u K₂ :=
  ⟨hK.1.trans hK₁₂, fun ν hν hνμ huν ↦ (hK.2 ν hν hνμ huν).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hK₁₂) zero_le))⟩

private lemma tsallisDiv_self_eq_zero_all (α : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    tsallisDiv α μ μ = 0 := by
  rcases le_or_gt α 1 with hα | hα
  · rw [tsallisDiv_def, ENNReal.ofReal_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hα)), zero_mul]
  · exact tsallisDiv_self α μ (by linarith)

/-- Testing the linear Rényi–Tsallis bound at $\nu = \mu$ forces $\int u\,d\mu = 0$. -/
theorem IsRenyiLinearConst.integral_eq_zero {α : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    {u : E → ℝ} {K : ℝ} (hu : Integrable u μ) (hK : IsRenyiLinearConst α μ u K) :
    ∫ x, u x ∂μ = 0 := by
  have hineq := hK.2 μ inferInstance Measure.AbsolutelyContinuous.rfl
    (hasERealIntegral_of_integrable hu)
  rw [erealIntegral_of_integrable hu, tsallisDiv_self_eq_zero_all,
    ENNReal.zero_rpow_of_pos (by norm_num), mul_zero, EReal.coe_ennreal_zero] at hineq
  have h1 : (∫ x, u x ∂μ : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hineq)
  have h2 : -(∫ x, u x ∂μ : ℝ) ≤ 0 :=
    EReal.coe_le_coe_iff.mp (by simpa using (le_max_right _ _).trans hineq)
  linarith

end RenyiLinearConst

/-! ### Lorentz-tail quantities and Lebesgue-norm bounds -/

section LorentzTail

variable {E : Type*} [MeasurableSpace E]

/-- Extended-nonnegative Lorentz tail power
$K_p(u)^{2p - 2} = \sup_{r > 0} r^{p - 2} \int_{|u| \ge r} |u|^p\,d\mu$. -/
noncomputable def eLorentzTailPow (p : ℝ) (μ : Measure E) (u : E → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r),
    ENNReal.ofReal (r ^ (p - 2)) * ∫⁻ x in {x | r ≤ |u x|}, ENNReal.ofReal (|u x| ^ p) ∂μ

/-- Definitional unfolding of `eLorentzTailPow`. -/
theorem eLorentzTailPow_def (p : ℝ) (μ : Measure E) (u : E → ℝ) :
    eLorentzTailPow p μ u = ⨆ (r : ℝ) (_ : 0 < r),
      ENNReal.ofReal (r ^ (p - 2)) * ∫⁻ x in {x | r ≤ |u x|}, ENNReal.ofReal (|u x| ^ p) ∂μ := by
  rfl

/-- Extended-nonnegative Lorentz tail quantity $K_p(u) = (K_p(u)^{2p-2})^{1/(2p-2)}$. -/
noncomputable def eLorentzTail (p : ℝ) (μ : Measure E) (u : E → ℝ) : ℝ≥0∞ :=
  (eLorentzTailPow p μ u) ^ (1 / (2 * p - 2))

/-- Definitional unfolding of `eLorentzTail`. -/
theorem eLorentzTail_def (p : ℝ) (μ : Measure E) (u : E → ℝ) :
    eLorentzTail p μ u = (eLorentzTailPow p μ u) ^ (1 / (2 * p - 2)) := by rfl

/-- Real-valued Lorentz tail quantity $K_p(u) \in \mathbb{R}$. -/
noncomputable def lorentzTail (p : ℝ) (μ : Measure E) (u : E → ℝ) : ℝ :=
  (eLorentzTail p μ u).toReal

/-- Definitional unfolding of `lorentzTail`. -/
theorem lorentzTail_def (p : ℝ) (μ : Measure E) (u : E → ℝ) :
    lorentzTail p μ u = (eLorentzTail p μ u).toReal := by rfl

/-- Each level-$r$ truncated $p$-moment is bounded by `eLorentzTailPow p μ u`. -/
theorem setLIntegral_rpow_le_eLorentzTailPow (p : ℝ) (μ : Measure E) (u : E → ℝ) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ (p - 2)) * ∫⁻ x in {x | r ≤ |u x|}, ENNReal.ofReal (|u x| ^ p) ∂μ ≤
      eLorentzTailPow p μ u :=
  le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
    ENNReal.ofReal (r ^ (p - 2)) * ∫⁻ x in {x | r ≤ |u x|}, ENNReal.ofReal (|u x| ^ p) ∂μ) r hr

/-- Symmetry under negation: `eLorentzTail p μ (-u) = eLorentzTail p μ u`. -/
@[simp]
theorem eLorentzTail_neg (p : ℝ) (μ : Measure E) (u : E → ℝ) :
    eLorentzTail p μ (-u) = eLorentzTail p μ u := by
  simp [eLorentzTail_def, eLorentzTailPow_def]

/-- At order $p = 2$, `eLorentzTail 2 μ u` agrees with the $L^2(\mu)$-norm `eLpNorm u 2 μ`. -/
theorem eLorentzTail_two_eq_eLpNorm {μ : Measure E} {u : E → ℝ} (hu : AEMeasurable u μ) :
    eLorentzTail 2 μ u = eLpNorm u 2 μ := by
  have hpow_eq : eLorentzTailPow 2 μ u = ∫⁻ x, ENNReal.ofReal (|u x| ^ (2 : ℝ)) ∂μ := by
    refine le_antisymm (iSup₂_le fun r _ ↦ ?_) ?_
    · simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      exact setLIntegral_le_lintegral _ _
    · let S : ℕ → Set E := fun n ↦ {x | ((n : ℝ) + 1)⁻¹ ≤ |u x|}
      let g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|u x| ^ (2 : ℝ))
      have hS_null : ∀ n : ℕ, NullMeasurableSet (S n) μ := fun n ↦
        nullMeasurableSet_le aemeasurable_const hu.norm
      have hg_meas : AEMeasurable g μ :=
        ((continuous_abs.measurable.comp_aemeasurable hu).pow_const (2 : ℝ)).ennreal_ofReal
      have h_sup : g = fun x ↦ ⨆ n : ℕ, (S n).indicator g x := by
        ext x; refine le_antisymm ?_ (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
        rcases eq_or_lt_of_le (abs_nonneg (u x)) with h0 | hpos
        · simp [g, abs_eq_zero.mp h0.symm]
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          rw [one_div] at hn
          exact (by rw [Set.indicator_of_mem hn.le] : g x ≤ (S n).indicator g x).trans
            (le_iSup (fun m : ℕ ↦ (S m).indicator g x) n)
      have h_mono : ∀ᵐ x ∂μ, Monotone (fun n : ℕ ↦ (S n).indicator g x) :=
        Filter.Eventually.of_forall fun x m n hmn ↦ by
          dsimp only
          by_cases hxm : x ∈ S m
          · have hxn : x ∈ S n := le_trans
              (inv_anti₀ (by positivity) (by gcongr : (m : ℝ) + 1 ≤ (n : ℝ) + 1)) hxm
            rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxn]
          · rw [Set.indicator_of_notMem hxm]; exact zero_le
      change ∫⁻ x, g x ∂μ ≤ eLorentzTailPow 2 μ u
      rw [congrArg (fun h : E → ℝ≥0∞ ↦ ∫⁻ x, h x ∂μ) h_sup,
        lintegral_iSup' (fun n ↦ hg_meas.indicator₀ (hS_null n)) h_mono]
      refine iSup_le fun n ↦ ?_
      rw [lintegral_indicator₀ (hS_null n)]
      simpa [S, g] using setLIntegral_rpow_le_eLorentzTailPow 2 μ u (by positivity : (0 : ℝ) < _)
  rw [eLorentzTail_def, hpow_eq,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num) hu.aestronglyMeasurable,
    ENNReal.toReal_ofNat, show (2 * (2 : ℝ) - 2) = 2 by norm_num]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]

/-- Comparison with $L^{2p - 2}(\mu)$: for $p \ge 2$ and $\mu$-measurable $u$,
$K_p(u) \le \|u\|_{2p - 2}$. -/
theorem eLorentzTail_le_eLpNorm {μ : Measure E} {p : ℝ} (hp : 2 ≤ p) {u : E → ℝ}
    (hu : AEMeasurable u μ) :
    eLorentzTail p μ u ≤ eLpNorm u (ENNReal.ofReal (2 * p - 2)) μ := by
  have h2p : 0 < 2 * p - 2 := by linarith
  have hpow_le : eLorentzTailPow p μ u ≤ ∫⁻ x, ‖u x‖ₑ ^ (2 * p - 2) ∂μ := by
    refine iSup₂_le fun r hr ↦ ?_
    let S : Set E := {x | r ≤ |u x|}
    have hS_null : NullMeasurableSet S μ := nullMeasurableSet_le aemeasurable_const hu.norm
    have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (|u x| ^ p)) μ :=
      ((continuous_abs.measurable.comp_aemeasurable hu).pow_const p).ennreal_ofReal
    rw [← lintegral_const_mul'' _ hmeas.restrict, ← lintegral_indicator₀ hS_null]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) h2p.le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        r ^ (p - 2) * |u x| ^ p ≤ |u x| ^ (p - 2) * |u x| ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hr.le hx (sub_nonneg.mpr hp)) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = |u x| ^ (2 * p - 2) := by
          rw [← Real.rpow_add (hr.trans_le hx)]; congr 1; ring
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  rw [eLorentzTail_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h2p).ne'
      ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal h2p.le]
  exact ENNReal.rpow_le_rpow hpow_le (by positivity)

/-- Real-valued comparison $K_p(u) \le \|u\|_{2p - 2}$ when $u \in L^{2p - 2}(\mu)$. -/
theorem lorentzTail_le_toReal_eLpNorm {μ : Measure E} {p : ℝ} (hp : 2 ≤ p) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (2 * p - 2)) μ) :
    lorentzTail p μ u ≤ (eLpNorm u (ENNReal.ofReal (2 * p - 2)) μ).toReal :=
  ENNReal.toReal_mono hu.eLpNorm_ne_top (eLorentzTail_le_eLpNorm hp hu.aemeasurable)

private lemma lintegral_abs_rpow_le_two_mul_lorentzTail {μ : Measure E} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 2 ≤ p) {u : E → ℝ} (hu : AEMeasurable u μ) (hfin : eLorentzTail p μ u ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (|u x| ^ p) ∂μ ≤ ENNReal.ofReal (2 * lorentzTail p μ u ^ p) := by
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 * p - 2 := by linarith
  set L := lorentzTail p μ u
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hpow_eq : eLorentzTailPow p μ u = ENNReal.ofReal (L ^ (2 * p - 2)) := by
    have hrw : eLorentzTailPow p μ u = (eLorentzTail p μ u) ^ (2 * p - 2) := by
      rw [eLorentzTail_def, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h2p.ne', ENNReal.rpow_one]
    rw [hrw, ← ENNReal.ofReal_toReal hfin, ← lorentzTail_def,
      ENNReal.ofReal_rpow_of_nonneg hL_nn h2p.le]
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hpow0 : eLorentzTailPow p μ u = 0 := by
      rw [hpow_eq, ← hL0, Real.zero_rpow h2p.ne', ENNReal.ofReal_zero]
    have hnull : ∀ n : ℕ, μ {x | ((n : ℝ) + 1)⁻¹ ≤ |u x|} = 0 := fun n ↦ by
      have hr : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have hle := (setLIntegral_rpow_le_eLorentzTailPow p μ u hr).trans_eq hpow0
      rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
      have hset0 := hle.resolve_left (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
      let Sn : Set E := {x | ((n : ℝ) + 1)⁻¹ ≤ |u x|}
      have hSn_null : NullMeasurableSet Sn μ := nullMeasurableSet_le aemeasurable_const hu.norm
      have hmul_le : ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ p) * μ Sn ≤ 0 := by
        rw [← lintegral_indicator_const₀ hSn_null]
        rw [← lintegral_indicator₀ hSn_null] at hset0
        refine (lintegral_mono fun x ↦ ?_).trans_eq hset0
        by_cases hx : x ∈ Sn
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hx hp0.le)
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      rw [nonpos_iff_eq_zero, mul_eq_zero] at hmul_le
      exact hmul_le.resolve_left (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    have hu0 : u =ᵐ[μ] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hnull)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
      exact Set.mem_iUnion.mpr ⟨n, (one_div ((n : ℝ) + 1) ▸ hn).le⟩
    have heq0 : (fun x ↦ ENNReal.ofReal (|u x| ^ p)) =ᵐ[μ] 0 :=
      hu0.mono fun _ hx ↦ by
        simp only [Pi.zero_apply] at hx ⊢
        simp [hx, Real.zero_rpow hp0.ne']
    rw [lintegral_congr_ae heq0, Pi.zero_def, lintegral_zero]
    exact zero_le
  · let S : Set E := {x | L ≤ |u x|}
    have hS_null : NullMeasurableSet S μ := nullMeasurableSet_le aemeasurable_const hu.norm
    let f : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|u x| ^ p)
    have hf_meas : AEMeasurable f μ :=
      ((continuous_abs.measurable.comp_aemeasurable hu).pow_const p).ennreal_ofReal
    have hsplit : ∫⁻ x, f x ∂μ = (∫⁻ x in Sᶜ, f x ∂μ) + ∫⁻ x in S, f x ∂μ := by
      rw [← lintegral_indicator₀ hS_null.compl, ← lintegral_indicator₀ hS_null,
        ← lintegral_add_left' (hf_meas.indicator₀ hS_null.compl)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    have hSc_le : ∫⁻ x in Sᶜ, f x ∂μ ≤ ENNReal.ofReal (L ^ p) := by
      rw [← lintegral_indicator₀ hS_null.compl]
      have h1 : ∫⁻ x, Sᶜ.indicator f x ∂μ ≤
          ∫⁻ x, Sᶜ.indicator (fun _ ↦ ENNReal.ofReal (L ^ p)) x ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Sᶜ
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (abs_nonneg _) (not_le.mp hx).le hp0.le)
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      rw [lintegral_indicator_const₀ hS_null.compl] at h1
      exact h1.trans (mul_le_of_le_one_right zero_le prob_le_one)
    have hS_le : ∫⁻ x in S, f x ∂μ ≤ ENNReal.ofReal (L ^ p) := by
      have hmul := (setLIntegral_rpow_le_eLorentzTailPow p μ u hL_pos).trans_eq hpow_eq
      rw [show L ^ (2 * p - 2) = L ^ (p - 2) * L ^ p by
        rw [← Real.rpow_add hL_pos]; congr 1; ring,
        ENNReal.ofReal_mul (Real.rpow_nonneg hL_pos.le _)] at hmul
      exact (ENNReal.mul_le_mul_iff_right
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hL_pos _)).ne' ENNReal.ofReal_ne_top).mp hmul
    rw [hsplit, two_mul, ENNReal.ofReal_add (Real.rpow_nonneg hL_pos.le _)
      (Real.rpow_nonneg hL_pos.le _)]
    exact add_le_add hSc_le hS_le

/-- If $p \ge 2$ and $K_p(u) < \infty$ on a probability space, then $u \in L^p(\mu)$. -/
theorem memLp_of_eLorentzTail_ne_top {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 ≤ p)
    {u : E → ℝ} (hu : AEMeasurable u μ) (hfin : eLorentzTail p μ u ≠ ∞) :
    MemLp u (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top hu.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hae : (fun x ↦ ‖u x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (|u x| ^ p) := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [hae]
  exact (lintegral_abs_rpow_le_two_mul_lorentzTail hp hu hfin).trans_lt ENNReal.ofReal_lt_top

/-- If $p \ge 2$ and $K_p(u) < \infty$ on a probability space, then $u \in L^2(\mu)$. -/
theorem memLp_two_of_eLorentzTail_ne_top {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 2 ≤ p) {u : E → ℝ} (hu : AEMeasurable u μ) (hfin : eLorentzTail p μ u ≠ ∞) :
    MemLp u 2 μ :=
  (memLp_of_eLorentzTail_ne_top hp hu hfin).mono_exponent
    (ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal hp)

/-- For $p \ge 2$ and $K_p(u) < \infty$ on a probability space,
$\int |u|^p\,d\mu \le 2 K_p(u)^p$. -/
theorem integral_rpow_le_two_mul_lorentzTail {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 2 ≤ p) {u : E → ℝ} (hu : AEMeasurable u μ) (hfin : eLorentzTail p μ u ≠ ∞) :
    ∫ x, |u x| ^ p ∂μ ≤ 2 * lorentzTail p μ u ^ p := by
  have hp0 : 0 < p := by linarith
  have hle := lintegral_abs_rpow_le_two_mul_lorentzTail hp hu hfin
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_abs_rpow_of_memLp hp0 (memLp_of_eLorentzTail_ne_top hp hu hfin))
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg zero_le_two (Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp hle

/-- For $p \ge 2$ and $K_p(u) < \infty$ on a probability space,
$\int u^2\,d\mu \le 2 K_p(u)^2$. -/
theorem integral_sq_le_two_mul_lorentzTail {μ : Measure E} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 2 ≤ p) {u : E → ℝ} (hu : AEMeasurable u μ) (hfin : eLorentzTail p μ u ≠ ∞) :
    ∫ x, u x ^ 2 ∂μ ≤ 2 * lorentzTail p μ u ^ 2 := by
  have hp0 : 0 < p := by linarith
  set L := lorentzTail p μ u
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hlp_p := memLp_of_eLorentzTail_ne_top hp hu hfin
  have hlp_2 := memLp_two_of_eLorentzTail_ne_top hp hu hfin
  have hnorm_le : (eLpNorm u 2 μ).toReal ≤ (eLpNorm u (ENNReal.ofReal p) μ).toReal :=
    ENNReal.toReal_mono hlp_p.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal hp))
  have hsq_eq : ∫ x, u x ^ 2 ∂μ = (eLpNorm u 2 μ).toReal ^ 2 := by
    have hr := eLpNorm_toReal_rpow_eq_integral_abs_rpow zero_lt_two
      (ENNReal.ofReal_ofNat 2 ▸ hlp_2)
    rw [ENNReal.ofReal_ofNat 2] at hr
    simpa [Real.rpow_two, sq_abs] using hr.symm
  have hp_eq : (eLpNorm u (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, |u x| ^ p ∂μ :=
    eLpNorm_toReal_rpow_eq_integral_abs_rpow hp0 hlp_p
  have hnorm_p_le : (eLpNorm u (ENNReal.ofReal p) μ).toReal ≤ (2 * L ^ p) ^ (1 / p) := by
    have h1 : (eLpNorm u (ENNReal.ofReal p) μ).toReal ^ p ≤ 2 * L ^ p :=
      hp_eq ▸ integral_rpow_le_two_mul_lorentzTail hp hu hfin
    calc
      (eLpNorm u (ENNReal.ofReal p) μ).toReal
        = ((eLpNorm u (ENNReal.ofReal p) μ).toReal ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div, mul_inv_cancel₀ hp0.ne',
            Real.rpow_one]
      _ ≤ (2 * L ^ p) ^ (1 / p) := Real.rpow_le_rpow
          (Real.rpow_nonneg ENNReal.toReal_nonneg _) h1 (by positivity)
  have hpow2 : (eLpNorm u 2 μ).toReal ^ (2 : ℝ) ≤ (2 * L ^ p) ^ (2 / p) := by
    calc
      (eLpNorm u 2 μ).toReal ^ (2 : ℝ) ≤ ((2 * L ^ p) ^ (1 / p)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (hnorm_le.trans hnorm_p_le) zero_le_two
      _ = (2 * L ^ p) ^ (2 / p) := by
        rw [← Real.rpow_mul (by positivity), one_div, inv_mul_eq_div]
  have hrhs : (2 * L ^ p) ^ (2 / p) ≤ 2 * L ^ 2 := by
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hL_nn _), ← Real.rpow_mul hL_nn,
      mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hp0).mpr hp)).trans_eq
        (Real.rpow_one 2)) (sq_nonneg L)
  rw [hsq_eq, ← Real.rpow_two]; exact hpow2.trans hrhs

end LorentzTail

/-! ### Necessary $L^2(\mu)$ integrability and lower bound for $\alpha > 1$ -/

section Lemma91

variable {E : Type*} [MeasurableSpace E]

private lemma rpow_one_add_sub_le {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ ∀ t : ℝ, |t| ≤ δ₀ →
      (1 + t) ^ α - 1 - α * t ≤ (α * (α - 1) / 2) * (1 + δ) * t ^ 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (α - 2)) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
  obtain ⟨d, hd_pos, hd⟩ := Metric.mem_nhds_iff.mp
    (hcont.tendsto.eventually (Iio_mem_nhds (by simp [hδ] : (1 + (0 : ℝ)) ^ (α - 2) < 1 + δ)))
  refine ⟨min (d / 2) (1 / 2), lt_min (half_pos hd_pos) (by norm_num), min_le_right _ _,
    fun t ht ↦ ?_⟩
  have hbound : ∀ c : ℝ, |c| ≤ min (d / 2) (1 / 2) → (1 + c) ^ (α - 2) ≤ 1 + δ := fun c hc ↦
    (hd (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero]
      exact (hc.trans (min_le_left _ _)).trans_lt (half_lt_self hd_pos)))).le
  let φ : ℝ → ℝ := fun s ↦ (1 + s) ^ α - 1 - α * s - (α * (α - 1) / 2) * (1 + δ) * s ^ 2
  let φ' : ℝ → ℝ := fun s ↦ α * ((1 + s) ^ (α - 1) - 1) - α * (α - 1) * (1 + δ) * s
  have hφ_cont : ContinuousOn φ (Icc (-(1 / 2)) (1 / 2)) :=
    (((continuous_const.add continuous_id).rpow_const (fun _ ↦ Or.inr hα0.le)).sub
      continuous_const).sub (continuous_const.mul continuous_id) |>.sub
        (continuous_const.mul (continuous_id.pow 2)) |>.continuousOn
  have hφ_deriv : ∀ s ∈ Ioo (-(1 / 2)) (1 / 2), HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ α) (α * (1 + s) ^ (α - 1)) s := by
      simpa [mul_comm] using
        ((hasDerivAt_id s).const_add 1).rpow_const (Or.inl (by linarith [hs.1] : 1 + s ≠ 0))
    have hd_all := (((hd1.sub_const 1).sub ((hasDerivAt_id s).const_mul α)).sub
      (((hasDerivAt_pow 2 s).const_mul ((α * (α - 1) / 2) * (1 + δ)))))
    refine hd_all.congr_deriv ?_
    dsimp only [φ']
    have : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [this]
    ring
  have hψ_cont : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ (α - 1)) (Icc (-(1 / 2)) (1 / 2)) :=
    fun x hx ↦ (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [hx.1] : 1 + x ≠ 0)))).continuousWithinAt
  have hδ₀_pos : 0 < min (d / 2) (1 / 2) := lt_min (half_pos hd_pos) (by norm_num)
  have hψ_deriv : ∀ x ∈ Ioo (-(1 / 2)) (1 / 2),
      HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (α - 1)) ((α - 1) * (1 + x) ^ (α - 2)) x := fun x hx ↦ by
    have hd_psi := ((hasDerivAt_id x).const_add 1).rpow_const (p := α - 1)
      (Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
    refine hd_psi.congr_deriv ?_
    dsimp only [id]
    rw [show α - 1 - 1 = α - 2 by ring]; ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have ht_ge : -(1 / 2 : ℝ) ≤ t := by linarith [(abs_le.mp (ht.trans (min_le_right _ _))).1]
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht_neg
      (hφ_cont.mono (Icc_subset_Icc ht_ge (by norm_num)))
      (fun x hx ↦ hφ_deriv x ⟨ht_ge.trans_lt hx.1, hx.2.trans (by norm_num)⟩)
    have hs_abs : |s| ≤ min (d / 2) (1 / 2) := abs_le.mpr
      ⟨by linarith [hs.1, (abs_le.mp ht).1], by linarith [hs.2, hδ₀_pos]⟩
    have hs_ge : -(1 / 2 : ℝ) ≤ s := by linarith [hs.1]
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (1 + y) ^ (α - 1))
      (fun y ↦ (α - 1) * (1 + y) ^ (α - 2)) hs.2
      (hψ_cont.mono (Icc_subset_Icc hs_ge (by norm_num)))
      (fun x hx ↦ hψ_deriv x ⟨hs_ge.trans_lt hx.1, hx.2.trans (by norm_num)⟩)
    have hc_abs : |c| ≤ min (d / 2) (1 / 2) := abs_le.mpr
      ⟨by linarith [hc.1, (abs_le.mp hs_abs).1], by linarith [hc.2, hδ₀_pos]⟩
    have hslope_ψ : 1 - (1 + s) ^ (α - 1) ≤ (α - 1) * (1 + δ) * (-s) := by
      have h1 : 1 - (1 + s) ^ (α - 1) = (α - 1) * (1 + c) ^ (α - 2) * (-s) := by
        have h0 : (1 + (0 : ℝ)) ^ (α - 1) = 1 := by simp
        rw [h0, zero_sub] at hc_eq; rw [hc_eq, div_mul_cancel₀ _ (neg_pos.mpr hs.2).ne']
      rw [h1]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound c hc_abs) hα1.le) (neg_pos.mpr hs.2).le
    have hφ'_nn : 0 ≤ φ' s := by dsimp only [φ']; nlinarith
    have hφ_eq : φ t = t * φ' s := by
      have h0 : φ 0 = 0 := by dsimp only [φ]; simp
      rw [h0, zero_sub, zero_sub] at hs_eq
      rw [hs_eq, neg_div_neg_eq, mul_div_cancel₀ _ ht_neg.ne]
    have hle0 : φ t ≤ 0 := hφ_eq ▸ mul_nonpos_of_nonpos_of_nonneg ht_neg.le hφ'_nn
    dsimp only [φ] at hle0; linarith
  · simp
  · have ht_le : t ≤ 1 / 2 := (abs_le.mp (ht.trans (min_le_right _ _))).2
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
      (hφ_cont.mono (Icc_subset_Icc (by norm_num) ht_le))
      (fun x hx ↦ hφ_deriv x ⟨(by norm_num : -(1 / 2 : ℝ) < 0).trans hx.1, hx.2.trans_le ht_le⟩)
    have hs_abs : |s| ≤ min (d / 2) (1 / 2) := abs_le.mpr
      ⟨by linarith [hs.1, hδ₀_pos], by linarith [hs.2, (abs_le.mp ht).2]⟩
    have hs_le : s ≤ 1 / 2 := (abs_le.mp (hs_abs.trans (min_le_right _ _))).2
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (1 + y) ^ (α - 1))
      (fun y ↦ (α - 1) * (1 + y) ^ (α - 2)) hs.1
      (hψ_cont.mono (Icc_subset_Icc (by norm_num) hs_le))
      (fun x hx ↦ hψ_deriv x ⟨(by norm_num : -(1 / 2 : ℝ) < 0).trans hx.1, hx.2.trans_le hs_le⟩)
    have hc_abs : |c| ≤ min (d / 2) (1 / 2) := abs_le.mpr
      ⟨by linarith [hc.1, hδ₀_pos], by linarith [hc.2, (abs_le.mp hs_abs).2]⟩
    have hslope_ψ : (1 + s) ^ (α - 1) - 1 ≤ (α - 1) * (1 + δ) * s := by
      have h1 : (1 + s) ^ (α - 1) - 1 = (α - 1) * (1 + c) ^ (α - 2) * s := by
        have h0 : (1 + (0 : ℝ)) ^ (α - 1) = 1 := by simp
        rw [h0, sub_zero] at hc_eq; rw [hc_eq, div_mul_cancel₀ _ hs.1.ne']
      rw [h1]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound c hc_abs) hα1.le) hs.1.le
    have hφ'_np : φ' s ≤ 0 := by dsimp only [φ']; nlinarith
    have hφ_eq : φ t = t * φ' s := by
      have h0 : φ 0 = 0 := by dsimp only [φ]; simp
      rw [h0, sub_zero, sub_zero] at hs_eq
      rw [hs_eq, mul_div_cancel₀ _ ht_pos.ne']
    have hle0 : φ t ≤ 0 := hφ_eq ▸ mul_nonpos_of_nonneg_of_nonpos ht_pos.le hφ'_np
    dsimp only [φ] at hle0; linarith

private lemma abs_integral_mul_le_of_isRenyiLinearConst_of_centered {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_int : Integrable u μ)
    {K : ℝ} (hK : IsRenyiLinearConst α μ u K) {h : E → ℝ} (hh_meas : AEMeasurable h μ)
    {M : ℝ} (hh_bdd : ∀ x : E, |h x| ≤ M) (hh_mean : ∫ x, h x ∂μ = 0) :
    |∫ x, u x * h x ∂μ| ≤ K * Real.sqrt ((α / 2) * ∫ x, h x ^ 2 ∂μ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hu_mean : ∫ x, u x ∂μ = 0 := hK.integral_eq_zero hu_int
  have hne_E : Nonempty E := Measure.nonempty_of_neZero μ
  have hM_nn : 0 ≤ M := (abs_nonneg (h (Classical.arbitrary E))).trans (hh_bdd _)
  have hh_int : Integrable h μ := Integrable.of_mem_Icc (-M) M hh_meas
    (Filter.Eventually.of_forall fun x ↦ by simpa [abs_le] using hh_bdd x)
  have hh2_int : Integrable (fun x ↦ h x ^ 2) μ :=
    Integrable.of_mem_Icc 0 (M ^ 2) (hh_meas.pow_const 2) (Filter.Eventually.of_forall fun x ↦
      ⟨sq_nonneg _, by nlinarith [abs_le.mp (hh_bdd x), sq_abs (h x)]⟩)
  have huh_int : Integrable (fun x ↦ u x * h x) μ :=
    (hu_int.norm.const_mul M).mono' (hu_int.aemeasurable.mul hh_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hh_bdd x) (abs_nonneg _))
  have hstep : ∀ δ : ℝ, 0 < δ →
      |∫ x, u x * h x ∂μ| ≤ K * Real.sqrt ((α / 2) * (1 + δ) * ∫ x, h x ^ 2 ∂μ) := by
    intro δ hδ
    obtain ⟨δ₀, hδ₀_pos, hδ₀_le, htaylor⟩ := rpow_one_add_sub_le hα hδ
    let ε : ℝ := δ₀ / max M 1
    have hε_pos : 0 < ε := div_pos hδ₀_pos (lt_max_of_lt_right zero_lt_one)
    let f : E → ℝ := fun x ↦ 1 + ε * h x
    have hf_meas : AEMeasurable f μ := aemeasurable_const.add (hh_meas.const_mul ε)
    have hεh_bdd : ∀ x : E, |ε * h x| ≤ δ₀ := fun x ↦ by
      rw [abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul_of_nonneg_left (hh_bdd x) hε_pos.le).trans
        (by dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (lt_max_of_lt_right zero_lt_one)]
            exact mul_le_mul_of_nonneg_left (le_max_left M 1) hδ₀_pos.le)
    have hf_nn : ∀ x : E, 0 ≤ f x := fun x ↦ by linarith [(abs_le.mp ((hεh_bdd x).trans hδ₀_le)).1]
    have hf_int : Integrable f μ := (integrable_const 1).add (hh_int.const_mul ε)
    have hf_mean : ∫ x, f x ∂μ = 1 := by
      rw [integral_add (integrable_const 1) (hh_int.const_mul ε), integral_const_mul, hh_mean,
        mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, mul_one]
    have hf_prob : IsProbDensity μ f :=
      isProbDensity_iff.mpr ⟨hf_meas, Filter.Eventually.of_forall hf_nn, hf_int, hf_mean⟩
    have hf_lp : MemLp f (ENNReal.ofReal α) μ :=
      MemLp.of_bound hf_meas.aestronglyMeasurable (3 / 2) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hf_nn x)]
        linarith [(abs_le.mp ((hεh_bdd x).trans hδ₀_le)).2])
    let ν : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    have hfu_eq : (fun x ↦ f x * u x) = fun x ↦ u x + ε * (u x * h x) := funext fun x ↦ by
      dsimp only [f]; ring
    have hfu_int : Integrable (fun x ↦ f x * u x) μ :=
      hfu_eq ▸ hu_int.add (huh_int.const_mul ε)
    have hfu_eval : ∫ x, f x * u x ∂μ = ε * ∫ x, u x * h x ∂μ := by
      rw [hfu_eq, integral_add hu_int (huh_int.const_mul ε), integral_const_mul, hu_mean, zero_add]
    have hT_le : tsallisDiv α ν μ ≤
        ENNReal.ofReal ((α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ) := by
      rw [tsallisDiv_withDensity_of_memLp hα hf_prob hf_lp]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfa_int := integrable_rpow_of_ae_nonneg_memLp hα0 hf_prob.ae_nonneg hf_lp
      have hlin_int : Integrable (fun x ↦ 1 + α * (ε * h x)) μ :=
        (integrable_const 1).add ((hh_int.const_mul ε).const_mul α)
      have hlin_eval : ∫ x, (1 + α * (ε * h x)) ∂μ = 1 := by
        rw [integral_add (integrable_const 1) ((hh_int.const_mul ε).const_mul α),
          integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
          integral_const_mul, hh_mean, mul_zero, mul_zero, add_zero]
      have hsub_int : ∫ x, f x ^ α ∂μ - 1 ≤
          (α * (α - 1) / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ := by
        conv_lhs => rw [← hlin_eval, ← integral_sub hfa_int hlin_int]
        rw [← integral_const_mul]
        refine integral_mono (hfa_int.sub hlin_int)
          (hh2_int.const_mul ((α * (α - 1) / 2) * (1 + δ) * ε ^ 2)) fun x ↦ ?_
        have hpt := htaylor (ε * h x) (hεh_bdd x)
        dsimp only [f]
        linarith [show (α * (α - 1) / 2) * (1 + δ) * (ε * h x) ^ 2 =
          (α * (α - 1) / 2) * (1 + δ) * ε ^ 2 * h x ^ 2 by ring]
      calc
        (α - 1)⁻¹ * (∫ x, f x ^ α ∂μ - 1)
          ≤ (α - 1)⁻¹ * ((α * (α - 1) / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left hsub_int (inv_nonneg.mpr hα1.le)
        _ = (α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ := by field_simp [hα1.ne']
    have hineq := hK.2 ν hf_prob.isProbabilityMeasure_withDensity
      (withDensity_absolutelyContinuous _ _)
      ((hasERealIntegral_withDensity_iff hf_prob hu_int.aemeasurable).mpr
        (hasERealIntegral_of_integrable hfu_int))
    rw [erealIntegral_withDensity hf_prob hu_int.aemeasurable, erealIntegral_of_integrable hfu_int,
      hfu_eval] at hineq
    have hquad_nn : 0 ≤ (α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg ε))
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hrhs_le : ((ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) ≤
        ((K * Real.sqrt ((α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ) : ℝ) : EReal) := by
      have h1 : ENNReal.ofReal K * tsallisDiv α ν μ ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (K * Real.sqrt ((α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ)) := by
        rw [ENNReal.ofReal_mul hK.nonneg, Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg hquad_nn (by positivity)]
        exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hT_le (by positivity)) zero_le
      simpa only [EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hK.nonneg (Real.sqrt_nonneg _))] using
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr h1
    have hcomb := hineq.trans hrhs_le
    have hreal : |ε * ∫ x, u x * h x ∂μ| ≤
        K * Real.sqrt ((α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ) := abs_le.mpr
      ⟨by linarith [EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hcomb)],
       EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hcomb)⟩
    rw [abs_mul, abs_of_pos hε_pos,
      show (α / 2) * (1 + δ) * ε ^ 2 * ∫ x, h x ^ 2 ∂μ =
        ε ^ 2 * ((α / 2) * (1 + δ) * ∫ x, h x ^ 2 ∂μ) by ring,
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le,
      show K * (ε * Real.sqrt ((α / 2) * (1 + δ) * ∫ x, h x ^ 2 ∂μ)) =
        ε * (K * Real.sqrt ((α / 2) * (1 + δ) * ∫ x, h x ^ 2 ∂μ)) by ring] at hreal
    exact le_of_mul_le_mul_left hreal hε_pos
  have htend : Tendsto (fun n : ℕ ↦ K * Real.sqrt ((α / 2) * (1 + ((n : ℝ) + 1)⁻¹) *
      ∫ x, h x ^ 2 ∂μ)) atTop (𝓝 (K * Real.sqrt ((α / 2) * ∫ x, h x ^ 2 ∂μ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds))
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ hstep _ (by positivity))

private lemma abs_integral_mul_le_of_isRenyiLinearConst {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_int : Integrable u μ)
    {K : ℝ} (hK : IsRenyiLinearConst α μ u K) {h : E → ℝ} (hh_meas : AEMeasurable h μ)
    {M : ℝ} (hh_bdd : ∀ x : E, |h x| ≤ M) :
    |∫ x, u x * h x ∂μ| ≤ K * Real.sqrt ((α / 2) * ∫ x, h x ^ 2 ∂μ) := by
  let c : ℝ := ∫ x, h x ∂μ
  let h₀ : E → ℝ := fun x ↦ h x - c
  have hh_int : Integrable h μ := Integrable.of_mem_Icc (-M) M hh_meas
    (Filter.Eventually.of_forall fun x ↦ by simpa [abs_le] using hh_bdd x)
  have hh₀_mean : ∫ x, h₀ x ∂μ = 0 := by
    dsimp only [h₀, c]
    rw [integral_sub hh_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have huh₀_eq : ∫ x, u x * h x ∂μ = ∫ x, u x * h₀ x ∂μ := by
    have heq : (fun x ↦ u x * h x) = fun x ↦ u x * h₀ x + c * u x := funext fun x ↦ by
      dsimp only [h₀]; ring
    have huh_int : Integrable (fun x ↦ u x * h x) μ :=
      (hu_int.norm.const_mul M).mono' (hu_int.aemeasurable.mul hh_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hh_bdd x) (abs_nonneg _))
    have huh₀_int : Integrable (fun x ↦ u x * h₀ x) μ := by
      have h_eq : (fun x ↦ u x * h₀ x) = fun x ↦ u x * h x - c * u x := funext fun x ↦ by
        dsimp only [h₀]; ring
      rw [h_eq]; exact huh_int.sub (hu_int.const_mul c)
    rw [heq, integral_add huh₀_int (hu_int.const_mul c), integral_const_mul,
      hK.integral_eq_zero hu_int, mul_zero, add_zero]
  have hh2_int : Integrable (fun x ↦ h x ^ 2) μ :=
    Integrable.of_mem_Icc 0 (M ^ 2) (hh_meas.pow_const 2) (Filter.Eventually.of_forall fun x ↦
      ⟨sq_nonneg _, by nlinarith [abs_le.mp (hh_bdd x), sq_abs (h x)]⟩)
  have hh₀2_le : ∫ x, h₀ x ^ 2 ∂μ ≤ ∫ x, h x ^ 2 ∂μ := by
    have h_eq : (fun x ↦ h₀ x ^ 2) =
        fun x ↦ (h x ^ 2 - 2 * c * h x) + c ^ 2 := funext fun x ↦ by
      dsimp only [h₀]; ring
    have hsub_int : Integrable (fun x ↦ h x ^ 2 - 2 * c * h x) μ :=
      hh2_int.sub (hh_int.const_mul (2 * c))
    rw [h_eq, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hh2_int (hh_int.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ x, h x ^ 2 ∂μ - 2 * c * c) + c ^ 2 ≤ ∫ x, h x ^ 2 ∂μ
    linarith [sq_nonneg c]
  have hbase := abs_integral_mul_le_of_isRenyiLinearConst_of_centered hα hu_int hK
    (hh_meas.sub_const c) (M := M + |c|) (fun x ↦
      (abs_sub (h x) c).trans (add_le_add_left (hh_bdd x) _)) hh₀_mean
  refine (huh₀_eq ▸ hbase).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hh₀2_le (by positivity))) hK.nonneg)

/-- For $\alpha > 1$, any $\mu$-integrable $u$ satisfying `IsRenyiLinearConst α μ u K` belongs to
$L^2(\mu)$ and satisfies $\int u^2\,d\mu \le K^2 \alpha / 2$. -/
theorem memLp_two_and_integral_sq_le_of_isRenyiLinearConst {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_int : Integrable u μ) {K : ℝ}
    (hK : IsRenyiLinearConst α μ u K) :
    MemLp u 2 μ ∧ ∫ x, u x ^ 2 ∂μ ≤ K ^ 2 * α / 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  let uN : ℕ → E → ℝ := fun N x ↦ max (-(N : ℝ)) (min (u x) (N : ℝ))
  have huN_bdd : ∀ N : ℕ, ∀ x : E, |uN N x| ≤ (N : ℝ) := fun N x ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N]) (min_le_right _ _)⟩
  have huN_meas : ∀ N : ℕ, AEMeasurable (uN N) μ := fun N ↦
    aemeasurable_const.max (hu_int.aemeasurable.min aemeasurable_const)
  have huN_int2 : ∀ N : ℕ, Integrable (fun x ↦ uN N x ^ 2) μ := fun N ↦
    Integrable.of_mem_Icc 0 ((N : ℝ) ^ 2) ((huN_meas N).pow_const 2)
      (Filter.Eventually.of_forall fun x ↦
        ⟨sq_nonneg _, by nlinarith [abs_le.mp (huN_bdd N x), sq_abs (uN N x)]⟩)
  have huN_sq_le : ∀ N : ℕ, ∫ x, uN N x ^ 2 ∂μ ≤ K ^ 2 * α / 2 := fun N ↦ by
    have hpt : ∀ x : E, uN N x ^ 2 ≤ u x * uN N x := fun x ↦ by
      dsimp only [uN]
      rcases le_total (u x) (-(N : ℝ)) with h1 | h1
      · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1]
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      · rcases le_total (u x) (N : ℝ) with h2 | h2
        · rw [min_eq_left h2, max_eq_right h1]; ring_nf; exact le_rfl
        · rw [min_eq_right h2, max_eq_right (by linarith : -(N : ℝ) ≤ N)]
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have huuN_int : Integrable (fun x ↦ u x * uN N x) μ :=
      (hu_int.norm.const_mul (N : ℝ)).mono'
        (hu_int.aemeasurable.mul (huN_meas N)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (huN_bdd N x) (abs_nonneg _))
    set I := ∫ x, uN N x ^ 2 ∂μ
    have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
    have hI_le : I ≤ K * Real.sqrt ((α / 2) * I) :=
      (integral_mono (huN_int2 N) huuN_int hpt).trans
        ((le_abs_self _).trans (abs_integral_mul_le_of_isRenyiLinearConst hα hu_int hK
          (huN_meas N) (huN_bdd N)))
    have hsq : I ^ 2 ≤ K ^ 2 * ((α / 2) * I) := by
      calc
        I ^ 2 ≤ (K * Real.sqrt ((α / 2) * I)) ^ 2 := pow_le_pow_left₀ hI_nn hI_le 2
        _ = K ^ 2 * ((α / 2) * I) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hI_nn)]
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · rw [← hI0]; positivity
    · exact le_of_mul_le_mul_right (by linarith : I * I ≤ (K ^ 2 * α / 2) * I) hI_pos
  have huN_abs_eq : ∀ N : ℕ, ∀ x : E, |uN N x| = min |u x| (N : ℝ) := fun N x ↦ by
    dsimp only [uN]
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rcases le_total 0 (u x) with hx | hx
    · rw [abs_of_nonneg hx, max_eq_right ((neg_nonpos.mpr hN_nn).trans (le_min hx hN_nn)),
        abs_of_nonneg (le_min hx hN_nn)]
    · rw [abs_of_nonpos hx, min_eq_left (hx.trans hN_nn)]
      by_cases h : -(N : ℝ) ≤ u x
      · rw [max_eq_right h, abs_of_nonpos hx, min_eq_left (by linarith)]
      · rw [max_eq_left (not_le.mp h).le, abs_of_nonpos (neg_nonpos.mpr hN_nn), neg_neg,
          min_eq_right (by linarith)]
  have hlint_le : ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ ≤ ENNReal.ofReal (K ^ 2 * α / 2) := by
    have hsup : (fun x ↦ ENNReal.ofReal (u x ^ 2)) =
        fun x ↦ ⨆ N : ℕ, ENNReal.ofReal (uN N x ^ 2) := by
      ext x; refine le_antisymm ?_ (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs (uN N x), ← sq_abs (u x), huN_abs_eq N x]
        exact pow_le_pow_left₀ (le_min (abs_nonneg _) (Nat.cast_nonneg N)) (min_le_left _ _) 2))
      obtain ⟨N, hN⟩ := exists_nat_ge |u x|
      have heq : uN N x ^ 2 = u x ^ 2 := by
        rw [← sq_abs (uN N x), huN_abs_eq N x, min_eq_left hN, sq_abs]
      exact (by rw [heq] : ENNReal.ofReal (u x ^ 2) ≤ ENNReal.ofReal (uN N x ^ 2)).trans
        (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (uN n x ^ 2)) N)
    have hmono : ∀ᵐ x ∂μ, Monotone (fun N : ℕ ↦ ENNReal.ofReal (uN N x ^ 2)) :=
      Filter.Eventually.of_forall fun x m n hmn ↦ ENNReal.ofReal_le_ofReal (by
        rw [← sq_abs (uN m x), ← sq_abs (uN n x), huN_abs_eq m x, huN_abs_eq n x]
        exact pow_le_pow_left₀ (le_min (abs_nonneg _) (Nat.cast_nonneg m))
          (min_le_min_left |u x| (Nat.cast_le.mpr hmn)) 2)
    rw [hsup, lintegral_iSup' (fun N ↦ ((huN_meas N).pow_const 2).ennreal_ofReal) hmono]
    refine iSup_le fun N ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (huN_int2 N)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (huN_sq_le N)
  have hu_lp : MemLp u 2 μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero (by norm_num)
      hu_int.aemeasurable.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hae : (fun x ↦ ‖u x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (u x ^ 2) := funext fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
        Real.rpow_two, sq_abs]
    rw [hae]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hu_lp, ?_⟩
  have hu2_int : Integrable (fun x ↦ u x ^ 2) μ := by
    simpa [Real.rpow_two, sq_abs] using
      integrable_abs_rpow_of_memLp zero_lt_two (ENNReal.ofReal_ofNat 2 ▸ hu_lp)
  rw [← ofReal_integral_eq_lintegral_ofReal hu2_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_le

/-- Lower bound $\sqrt{2 / \alpha} \|u\|_2 \le K$ for $\alpha > 1$ and any admissible $K$. -/
theorem sqrt_two_div_mul_toReal_eLpNorm_two_le_of_isRenyiLinearConst {μ : Measure E}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {u : E → ℝ} (hu_int : Integrable u μ)
    {K : ℝ} (hK : IsRenyiLinearConst α μ u K) :
    Real.sqrt (2 / α) * (eLpNorm u 2 μ).toReal ≤ K := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨hu_lp, hsq⟩ := memLp_two_and_integral_sq_le_of_isRenyiLinearConst hα hu_int hK
  have hnorm_sq : (eLpNorm u 2 μ).toReal ^ 2 = ∫ x, u x ^ 2 ∂μ := by
    have hr := eLpNorm_toReal_rpow_eq_integral_abs_rpow zero_lt_two
      (ENNReal.ofReal_ofNat 2 ▸ hu_lp)
    rw [ENNReal.ofReal_ofNat 2] at hr; simpa [Real.rpow_two, sq_abs] using hr
  have hprod_sq : (Real.sqrt (2 / α) * (eLpNorm u 2 μ).toReal) ^ 2 ≤ K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
    calc
      (2 / α) * ∫ x, u x ^ 2 ∂μ ≤ (2 / α) * (K ^ 2 * α / 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K ^ 2 := by field_simp [hα0.ne']
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg),
    ← Real.sqrt_sq hK.nonneg]
  exact Real.sqrt_le_sqrt hprod_sq

end Lemma91

/-! ### Characterization and optimal constant bounds for $\alpha \ge 2$ -/

section Corollary92

variable {E : Type*} [MeasurableSpace E]

/-- For $\alpha \ge 2$ and centered $u \in L^2(\mu)$, $K = \|u\|_2$ satisfies
`IsRenyiLinearConst α μ u K`. -/
theorem isRenyiLinearConst_toReal_eLpNorm_two {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 2 ≤ α) {u : E → ℝ} (hu_int : Integrable u μ) (hu_mean : ∫ x, u x ∂μ = 0)
    (hu_lp : MemLp u 2 μ) :
    IsRenyiLinearConst α μ u (eLpNorm u 2 μ).toReal := by
  refine ⟨ENNReal.toReal_nonneg, fun ν _ hνμ _ ↦ ?_⟩
  by_cases hnorm0 : eLpNorm u 2 μ = 0
  · rw [erealIntegral_congr_ae (hνμ.ae_eq ((eLpNorm_eq_zero_iff two_ne_zero).mp hnorm0)),
      erealIntegral_of_integrable (integrable_zero _ _ _)]
    simp [hnorm0]
  by_cases hT_top : tsallisDiv α ν μ = ∞
  · rw [hT_top, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (ENNReal.toReal_pos hnorm0 hu_lp.eLpNorm_ne_top)).ne',
      EReal.coe_ennreal_top]
    exact le_top
  have hT2_le : tsallisDiv 2 ν μ ≤ tsallisDiv α ν μ :=
    tsallisDiv_le_tsallisDiv one_lt_two hα ν μ
  have hT2_fin : tsallisDiv 2 ν μ ≠ ∞ := (hT2_le.trans_lt (lt_top_iff_ne_top.mpr hT_top)).ne
  let f : E → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hf_prob : IsProbDensity μ f := isProbDensity_toReal_rnDeriv_of_ac hνμ
  have hf_lp : MemLp f 2 μ := by
    simpa [ENNReal.ofReal_ofNat] using memLp_toReal_rnDeriv_of_tsallisDiv_ne_top one_lt_two hT2_fin
  have hf1_lp : MemLp (fun x ↦ f x - 1) 2 μ := hf_lp.sub (memLp_const 1)
  have hfu_int : Integrable (fun x ↦ f x * u x) μ := by
    have hconj2 : renyiConj 2 = 2 := by rw [renyiConj_def]; norm_num
    refine integrable_mul_of_memLp one_lt_two ?_ ?_
    · rwa [ENNReal.ofReal_ofNat 2]
    · rwa [hconj2, ENNReal.ofReal_ofNat 2]
  have hprod_eq : (fun x ↦ (f x - 1) * u x) = fun x ↦ f x * u x - u x := funext fun x ↦ by ring
  have hprod_int : Integrable (fun x ↦ (f x - 1) * u x) μ := hprod_eq ▸ hfu_int.sub hu_int
  have h_eval : erealIntegral u ν = ((∫ x, (f x - 1) * u x ∂μ : ℝ) : EReal) := by
    rw [← withDensity_toReal_rnDeriv_eq hνμ, erealIntegral_withDensity hf_prob hu_int.aemeasurable,
      erealIntegral_of_integrable hfu_int]
    congr 1; rw [hprod_eq, integral_sub hfu_int hu_int, hu_mean, sub_zero]
  have hcs_enn : eLpNorm (fun x ↦ (f x - 1) * u x) 1 μ ≤
      eLpNorm (fun x ↦ f x - 1) 2 μ * eLpNorm u 2 μ := by
    have htriple : ENNReal.HolderConjugate 2 2 :=
      ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (· * ·) 1 continuous_mul
      hf1_lp.aestronglyMeasurable hu_lp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hcs_real : |∫ x, (f x - 1) * u x ∂μ| ≤
      (eLpNorm (fun x ↦ f x - 1) 2 μ).toReal * (eLpNorm u 2 μ).toReal := by
    have h2 : ∫ x, |(f x - 1) * u x| ∂μ = (eLpNorm (fun x ↦ (f x - 1) * u x) 1 μ).toReal := by
      have hnn : ∀ᵐ x ∂μ, 0 ≤ |(f x - 1) * u x| := Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
      have heq : (fun x ↦ ‖(f x - 1) * u x‖ₑ) = fun x ↦ ENNReal.ofReal |(f x - 1) * u x| :=
        funext fun _ ↦ Real.eNorm_eq_ofReal_abs _
      rw [eLpNorm_one_eq_lintegral_eNorm hprod_int.aestronglyMeasurable, heq,
        ← ofReal_integral_eq_lintegral_ofReal hprod_int.abs hnn,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
    exact abs_integral_le_integral_abs.trans ((h2.symm ▸ ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf1_lp.eLpNorm_ne_top hu_lp.eLpNorm_ne_top) hcs_enn).trans_eq
      ENNReal.toReal_mul)
  have hf1_norm_sq : (eLpNorm (fun x ↦ f x - 1) 2 μ).toReal ^ 2 = (tsallisDiv 2 ν μ).toReal := by
    have hr := eLpNorm_toReal_rpow_eq_integral_abs_rpow zero_lt_two
      (ENNReal.ofReal_ofNat 2 ▸ hf1_lp)
    rw [ENNReal.ofReal_ofNat 2] at hr
    have h2_int : Integrable (fun x ↦ (f x - 1) ^ 2) μ := by
      simpa [Real.rpow_two, sq_abs] using
        integrable_abs_rpow_of_memLp zero_lt_two (ENNReal.ofReal_ofNat 2 ▸ hf1_lp)
    have hchi : tsallisDiv 2 ν μ = ENNReal.ofReal (∫ x, (f x - 1) ^ 2 ∂μ) := by
      rw [tsallisDiv_two, chiSqDiv_of_ac hνμ, ← ofReal_integral_eq_lintegral_ofReal h2_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hsq_eq : (eLpNorm (fun x ↦ f x - 1) 2 μ).toReal ^ 2 = ∫ x, (f x - 1) ^ 2 ∂μ := by
      simpa [Real.rpow_two, sq_abs] using hr
    rw [hsq_eq, hchi, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hf1_le : (eLpNorm (fun x ↦ f x - 1) 2 μ).toReal ≤ Real.sqrt (tsallisDiv α ν μ).toReal := by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hf1_norm_sq]
    exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hT_top hT2_le)
  have hreal_bound : |∫ x, (f x - 1) * u x ∂μ| ≤
      (eLpNorm u 2 μ).toReal * Real.sqrt (tsallisDiv α ν μ).toReal := by
    calc
      |∫ x, (f x - 1) * u x ∂μ|
        ≤ (eLpNorm (fun x ↦ f x - 1) 2 μ).toReal * (eLpNorm u 2 μ).toReal := hcs_real
      _ ≤ Real.sqrt (tsallisDiv α ν μ).toReal * (eLpNorm u 2 μ).toReal :=
        mul_le_mul_of_nonneg_right hf1_le ENNReal.toReal_nonneg
      _ = (eLpNorm u 2 μ).toReal * Real.sqrt (tsallisDiv α ν μ).toReal := mul_comm _ _
  have hrhs_eq : ((ENNReal.ofReal (eLpNorm u 2 μ).toReal *
      tsallisDiv α ν μ ^ (1 / 2 : ℝ) : ℝ≥0∞) : EReal) =
      (((eLpNorm u 2 μ).toReal * Real.sqrt (tsallisDiv α ν μ).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hT_top]
    rw [Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
  rw [h_eval, hrhs_eq]
  exact max_le (EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans hreal_bound))
    (EReal.coe_le_coe_iff.mpr (by simpa using (neg_le_abs _).trans hreal_bound))

/-- Qualitative characterization for $\alpha \ge 2$: for centered $u \in L^1(\mu)$, an admissible
constant exists iff $u \in L^2(\mu)$. -/
theorem exists_isRenyiLinearConst_iff_memLp_two_of_two_le {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 2 ≤ α) {u : E → ℝ} (hu_int : Integrable u μ) (hu_mean : ∫ x, u x ∂μ = 0) :
    (∃ K : ℝ, IsRenyiLinearConst α μ u K) ↔ MemLp u 2 μ :=
  ⟨fun ⟨_, hK⟩ ↦ (memLp_two_and_integral_sq_le_of_isRenyiLinearConst (by linarith) hu_int hK).1,
   fun hu_lp ↦ ⟨_, isRenyiLinearConst_toReal_eLpNorm_two hα hu_int hu_mean hu_lp⟩⟩

/-- Two-sided optimal-constant bounds for $\alpha \ge 2$:
$\sqrt{2 / \alpha} \|u\|_2 \le K_{\mathrm{opt}} \le \|u\|_2$. -/
theorem sInf_isRenyiLinearConst_bounds_of_two_le {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 2 ≤ α) {u : E → ℝ} (hu_int : Integrable u μ) (hu_mean : ∫ x, u x ∂μ = 0)
    (hu_lp : MemLp u 2 μ) :
    {K : ℝ | IsRenyiLinearConst α μ u K}.Nonempty ∧
      BddBelow {K : ℝ | IsRenyiLinearConst α μ u K} ∧
      Real.sqrt (2 / α) * (eLpNorm u 2 μ).toReal ≤ sInf {K : ℝ | IsRenyiLinearConst α μ u K} ∧
      sInf {K : ℝ | IsRenyiLinearConst α μ u K} ≤ (eLpNorm u 2 μ).toReal := by
  have hmem := isRenyiLinearConst_toReal_eLpNorm_two hα hu_int hu_mean hu_lp
  have hlow : ∀ K ∈ {K : ℝ | IsRenyiLinearConst α μ u K},
      Real.sqrt (2 / α) * (eLpNorm u 2 μ).toReal ≤ K := fun _ hK ↦
    sqrt_two_div_mul_toReal_eLpNorm_two_le_of_isRenyiLinearConst (by linarith) hu_int hK
  exact ⟨⟨_, hmem⟩, ⟨_, hlow⟩, le_csInf ⟨_, hmem⟩ hlow, csInf_le ⟨_, hlow⟩ hmem⟩

end Corollary92

/-! ### Quadratic variational linearization -/

section Lemma101

variable {E : Type*} [MeasurableSpace E]

/-- Equivalence between `IsRenyiLinearConst α μ u K` ($K > 0$) and the family of quadratic
variational inequalities $\int ((4/K)\lambda u - 4\lambda^2)\,d\nu \le T_\alpha(\nu \Vert \mu)$
over all $\lambda \in \mathbb{R}$ and probability measures $\nu \ll \mu$. -/
theorem isRenyiLinearConst_iff_forall_isTsallisLinearBound {μ : Measure E} {α K : ℝ}
    (hK : 0 < K) {u : E → ℝ} :
    IsRenyiLinearConst α μ u K ↔
      ∀ lam : ℝ, ∀ ν : Measure E, IsProbabilityMeasure ν → ν ≪ μ →
        HasERealIntegral (fun x ↦ (4 / K) * lam * u x - 4 * lam ^ 2) ν →
          erealIntegral (fun x ↦ (4 / K) * lam * u x - 4 * lam ^ 2) ν ≤
            ((tsallisDiv α ν μ : ℝ≥0∞) : EReal) := by
  refine ⟨fun hlin lam ν hν_prob hνμ haff ↦ ?_, fun hquad ↦ ⟨hK.le, fun ν hν_prob hνμ huν ↦ ?_⟩⟩
  · by_cases hT_top : tsallisDiv α ν μ = ∞
    · rw [hT_top, EReal.coe_ennreal_top]; exact le_top
    rcases eq_or_ne lam 0 with rfl | hlam
    · simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_self]
      rw [show (fun _ : E ↦ (0 : ℝ)) = (0 : E → ℝ) from rfl,
        erealIntegral_of_integrable (integrable_zero _ _ _)]
      simp only [Pi.zero_apply, integral_zero, EReal.coe_zero]
      exact EReal.coe_ennreal_nonneg _
    have hc_ne : (4 / K) * lam ≠ 0 := mul_ne_zero (div_pos (by norm_num) hK).ne' hlam
    have haff_eq : (fun x ↦ (4 / K) * lam * u x - 4 * lam ^ 2) =
        fun x ↦ ((4 / K) * lam) * u x + (-(4 * lam ^ 2)) := funext fun _ ↦ by ring
    rw [haff_eq] at haff ⊢
    have huν : HasERealIntegral u ν := (hasERealIntegral_affine_iff hc_ne _).mp haff
    have hineq := hlin.2 ν hν_prob hνμ huν
    rw [← ENNReal.ofReal_toReal hT_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul hK.le, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hK.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
      ← Real.sqrt_eq_rpow] at hineq
    have hne_top : erealIntegral u ν ≠ ⊤ := fun ht ↦ by
      have h1 := (le_max_left _ _).trans hineq
      rw [ht, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    have hne_bot : erealIntegral u ν ≠ ⊥ := fun hb ↦ by
      have h1 := (le_max_right _ _).trans hineq
      rw [hb, EReal.neg_bot, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    have hint := integrable_of_hasERealIntegral_of_ne_bot_of_ne_top huν hne_bot hne_top
    rw [erealIntegral_affine huν, erealIntegral_of_integrable hint, ← EReal.coe_mul,
      ← EReal.coe_add, ← ENNReal.ofReal_toReal hT_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff]
    rw [erealIntegral_of_integrable hint] at hineq
    set I := ∫ x, u x ∂ν
    have hI_abs : |I| ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal := abs_le.mpr
      ⟨by linarith [EReal.coe_le_coe_iff.mp ((le_max_right _ _).trans hineq)],
       EReal.coe_le_coe_iff.mp ((le_max_left _ _).trans hineq)⟩
    have hI_sq : (I / K) ^ 2 ≤ (tsallisDiv α ν μ).toReal := by
      have h1 : I ^ 2 ≤ K ^ 2 * (tsallisDiv α ν μ).toReal := by
        calc
          I ^ 2 ≤ (K * Real.sqrt (tsallisDiv α ν μ).toReal) ^ 2 := by
            rw [← sq_abs I]; exact pow_le_pow_left₀ (abs_nonneg I) hI_abs 2
          _ = K ^ 2 * (tsallisDiv α ν μ).toReal := by
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hK)]; linarith
    have hcomplete : (4 / K) * lam * I + -(4 * lam ^ 2) =
        (I / K) ^ 2 - (2 * lam - I / K) ^ 2 := by field_simp [hK.ne']; ring
    rw [hcomplete]; linarith [sq_nonneg (2 * lam - I / K)]
  · by_cases hT_top : tsallisDiv α ν μ = ∞
    · rw [hT_top, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne', EReal.coe_ennreal_top]
      exact le_top
    have hquad_aff : ∀ lam : ℝ, lam ≠ 0 →
        ((4 / K * lam : ℝ) : EReal) * erealIntegral u ν + ((-(4 * lam ^ 2) : ℝ) : EReal) ≤
          (((tsallisDiv α ν μ).toReal : ℝ) : EReal) := fun lam hlam ↦ by
      have hc_ne : (4 / K) * lam ≠ 0 := mul_ne_zero (div_pos (by norm_num) hK).ne' hlam
      have h_eq : (fun x ↦ (4 / K) * lam * u x - 4 * lam ^ 2) =
          fun x ↦ ((4 / K) * lam) * u x + (-(4 * lam ^ 2)) := funext fun _ ↦ by ring
      have haff := (hasERealIntegral_affine_iff hc_ne (-(4 * lam ^ 2))).mpr huν
      rw [← h_eq] at haff
      have hle := hquad lam ν hν_prob hνμ haff
      rw [h_eq, erealIntegral_affine huν, ← ENNReal.ofReal_toReal hT_top,
        EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg] at hle
      exact hle
    have hne_top : erealIntegral u ν ≠ ⊤ := fun ht ↦ by
      have h1 := hquad_aff 1 one_ne_zero
      rw [ht, EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)), EReal.top_add_coe] at h1
      simp at h1
    have hne_bot : erealIntegral u ν ≠ ⊥ := fun hb ↦ by
      have h1 := hquad_aff (-1) (by norm_num)
      have hneg : ((4 / K * (-1) : ℝ) : EReal) < 0 := EReal.coe_neg'.mpr (by
        have : 0 < 4 / K := div_pos (by norm_num) hK; linarith)
      rw [hb, EReal.mul_bot_of_neg hneg, EReal.top_add_coe] at h1
      simp at h1
    have hint := integrable_of_hasERealIntegral_of_ne_bot_of_ne_top huν hne_bot hne_top
    set I := ∫ x, u x ∂ν
    have hI_sq : (I / K) ^ 2 ≤ (tsallisDiv α ν μ).toReal := by
      rcases eq_or_ne I 0 with hI0 | hI_ne
      · simp [hI0, ENNReal.toReal_nonneg]
      have h1 := hquad_aff (I / (2 * K)) (div_ne_zero hI_ne (mul_pos two_pos hK).ne')
      rw [erealIntegral_of_integrable hint, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      refine le_trans (le_of_eq ?_) h1
      field_simp [hK.ne']; ring
    have hI_abs : |I| ≤ K * Real.sqrt (tsallisDiv α ν μ).toReal := by
      have h1 : I ^ 2 ≤ K ^ 2 * (tsallisDiv α ν μ).toReal := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hK)] at hI_sq; linarith
      rw [← Real.sqrt_sq_eq_abs,
        ← Real.sqrt_sq (mul_nonneg hK.le (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt ENNReal.toReal_nonneg]
      exact Real.sqrt_le_sqrt h1
    rw [erealIntegral_of_integrable hint, ← ENNReal.ofReal_toReal hT_top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul hK.le, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hK.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
      ← Real.sqrt_eq_rpow]
    exact max_le (EReal.coe_le_coe_iff.mpr ((le_abs_self _).trans hI_abs))
      (EReal.coe_le_coe_iff.mpr (by simpa using (neg_le_abs _).trans hI_abs))

end Lemma101

end Papers.arxiv_2510_26002
