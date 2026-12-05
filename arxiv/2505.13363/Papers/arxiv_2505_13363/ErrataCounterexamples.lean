module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Pacheco-Pozo, Igor M. Sokolov, Ralf
   Metzler, Diego Krapf, "Heterogeneous diffusion in an harmonic potential: the role of the
   interpretation", arXiv:2505.13363 (v1), https://arxiv.org/abs/2505.13363. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13363.ConstantTemperatureOU

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples for Source Discrepancies in `arXiv:2505.13363v1`

Formalizes compiling counterexamples on canonical real analysis carriers for all four mathematical
and typographic errata identified in `adrian_ou.tex`
(`arXiv:2505.13363v1`), evaluated under the standing positivity assumptions ($D_\pm > 0$,
$\tau > 0$, $k > 0$, $k_B T > 0$, $D^*\tau^* > 0$, $t > 0$) and benchmark parameter values used in
the paper:

1. **Section 5, Eq. (28) (line 519)**: prints $D(x)$ instead of
   $D^\alpha(x)$ before $\partial_x[D^{1-\alpha}(x) p(x,t)]$.
   `erratum_fp_case2_prefactor_counterexample` proves at $D_+ = 2, D_- = 1, k = 1, k_B T = 1,
   \alpha = 0, x = 1$ that the stationary density Eq. (29) fails zero flux with prefactor $D(x)$,
   whereas `constTempFokkerPlanckFlux` (with $D^\alpha(x)$) vanishes identically.
2. **Section 5, Eq. (33) (lines 581–602)**: states that the two-piece
   ansatz $p^{\mathrm{T}}_{x_0=0}(x,t)$ solves the constant-temperature Fokker–Planck PDE Eq. (28)
   for $t > 0$. Because $\eta(\alpha, t)$ depends on $t$ whenever $D_- \neq D_+$, the exact PDE
   residual established in `constTempTimePdf_fokkerPlanck_residual_neg` and
   `constTempTimePdf_fokkerPlanck_residual_pos` is proportional to $\dot{\eta}(\alpha, t)$.
   `deriv_constTempTimeWeight_ne_zero` proves $\dot{\eta}(\alpha, t) \neq 0$ for every $t > 0$,
   $\alpha \in \mathbb{R}$, and $0 < D_- \neq D_+ > 0$, and
   `erratum_constTempTimePdf_pde_counterexample` demonstrates that `constTempTimePdf` has strictly
   nonzero Fokker–Planck PDE residual on both $x < 0$ and $x > 0$ at the paper's Figure 6 benchmark
   parameters ($D_- = 2, D_+ = 1, D^*\tau^* = 100, t = 100$).
3. **Appendix A(i) (line 782)**: prints $D_-$ instead of $D_+$ in $p(0_+, t) = 2[1 - \beta(\alpha)]
   / \sqrt{2\pi D_- \tau S(t)}$. `erratum_appendixA_pos_limit_counterexample` proves at the paper's
   Figure 1 benchmark parameters ($D_- = 2, D_+ = 1, \alpha = 0, \tau = 25, t = 25$) that the
   printed expression violates the jump condition Eq. (A.9), whereas $D_+$ satisfies it.
4. **Appendix A(ii) (lines 792 & 796)**: prints the constant-$\tau$ weight $\beta(\alpha)$ instead
   of the time-dependent weight $\eta(\alpha, t)$ in $p(0_\pm, t)$.
   `erratum_appendixA_const_temp_weight_counterexample` proves at the Figure 6 benchmark parameters
   ($D_- = 2, D_+ = 1, \alpha = 0, D^*\tau^* = 100, t = 100$) that $\beta(\alpha)$ violates
   Eq. (A.9), whereas $\eta(\alpha, t)$ satisfies it.

## Source correspondence

- `adrian_ou.tex` Section 5 line 519 (Eq. (28)), lines 581–602
  (Eqs. (33)–(34)), and Appendix A(i)–(ii) lines 775–803
  (Eqs. (A.9)–(A.15)).
-/

public section

namespace Papers.arxiv_2505_13363

noncomputable section

open Filter Topology Set Real

/-- **Note 1 (Eq. (28), line 519)**: Eq. (28) prints the diffusion prefactor as
$D(x)$ instead of $D^\alpha(x)$ in
$\partial_t p = \partial_x(\frac{kxD(x)}{k_B T} p + D^\alpha(x)\partial_x[D^{1-\alpha}(x) p])$.
At $D_+ = 2, D_- = 1, k = 1, k_B T = 1, \alpha = 0, x = 1$, the stationary density
`constTempGeneralStationaryPdf` of Eq. (29) fails the zero-flux condition when $D(x)$ replaces
$D^\alpha(x)$, whereas `constTempFokkerPlanckFlux` (using $D^\alpha(x)$) vanishes. -/
theorem erratum_fp_case2_prefactor_counterexample :
    let D : ℝ → ℝ := piecewiseDiffusivity 1 2
    let p : ℝ → ℝ := constTempGeneralStationaryPdf D 1 1 0 1
    (1 * 1 * D 1 / 1) * p 1 + D 1 * deriv (fun y ↦ (D y) ^ (1 - (0 : ℝ)) * p y) 1 ≠ 0 ∧
      constTempFokkerPlanckFlux D 1 1 0 p 1 = 0 := by
  intro D p
  have hD_pos : ∀ y, 0 < D y := by
    intro y
    by_cases hy : 0 ≤ y
    · simp [D, hy]
    · simp [D, lt_of_not_ge hy]
  refine ⟨?_, constTempGeneralStationaryPdf_zero_flux hD_pos 1 one_ne_zero 0 1 1⟩
  have hev : (fun y ↦ (D y) ^ (1 - (0 : ℝ)) * p y) =ᶠ[𝓝 (1 : ℝ)]
      fun y : ℝ ↦ Real.exp (-y ^ 2 / 2) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with y hy
    have hDy : D y = 2 := piecewiseDiffusivity_of_nonneg (le_of_lt hy)
    dsimp [p]
    rw [constTempGeneralStationaryPdf_apply, hDy]
    norm_num
    ring_nf
  have hderiv : deriv (fun y ↦ (D y) ^ (1 - (0 : ℝ)) * p y) 1 = -Real.exp (-(1 / 2)) := by
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-1) 1 := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * 1) 1 := by
        simpa using hasDerivAt_pow 2 (1 : ℝ)
      convert hsq.neg.div_const 2 using 1
      norm_num
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2))
        (Real.exp (-(1 : ℝ) ^ 2 / 2) * (-1)) 1 :=
      (Real.hasDerivAt_exp _).comp 1 h1
    rw [h2.deriv]
    ring_nf
  have hD1 : D 1 = 2 := piecewiseDiffusivity_of_nonneg zero_le_one
  have hp1 : p 1 = (1 / 2) * Real.exp (-(1 / 2)) := by
    dsimp [p]
    rw [constTempGeneralStationaryPdf_apply, hD1]
    norm_num
  rw [hderiv, hp1, hD1]
  have hexp : Real.exp (-(1 / 2)) ≠ 0 := Real.exp_ne_zero _
  intro hzero
  apply hexp
  linarith

/-- Auxiliary strict positivity $(e^a - 1) - (a / b)(e^b - 1) \neq 0$ for $0 < a \neq b > 0$,
expressing the strict convexity of $u \mapsto (e^u - 1) / u$ on $(0, \infty)$. -/
private lemma exp_sub_one_div_ne_of_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    b * (Real.exp a - 1) - a * (Real.exp b - 1) ≠ 0 := by
  have hstrict : ∀ {u v : ℝ}, 0 < u → u < v → v * (Real.exp u - 1) < u * (Real.exp v - 1) := by
    intro u v hu huv
    set g : ℝ → ℝ := fun z ↦ (Real.exp z - 1) / z
    have hg_deriv : ∀ z > 0, HasDerivAt g (((z - 1) * Real.exp z + 1) / z ^ 2) z := by
      intro z hz
      have hnum : HasDerivAt (fun w ↦ Real.exp w - 1) (Real.exp z) z :=
        (Real.hasDerivAt_exp z).sub_const 1
      have hquot := hnum.div (hasDerivAt_id z) hz.ne'
      refine hquot.congr_deriv ?_
      dsimp [id]
      ring
    have hg_pos : ∀ z > 0, 0 < ((z - 1) * Real.exp z + 1) / z ^ 2 := by
      intro z hz
      have hexp_gt : 1 - z < Real.exp (-z) := by
        have hle := Real.add_one_lt_exp (by linarith : -z ≠ 0)
        linarith
      have hmul := mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos z)
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hnum_pos : 0 < (z - 1) * Real.exp z + 1 := by linarith
      exact div_pos hnum_pos (sq_pos_of_pos hz)
    have hmono : StrictMonoOn g (Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      · intro z hz
        exact (hg_deriv z hz).continuousAt.continuousWithinAt
      · intro z hz
        rw [interior_Ioi] at hz
        rw [(hg_deriv z hz).deriv]
        exact hg_pos z hz
    have hlt : g u < g v := hmono hu (lt_trans hu huv) huv
    dsimp [g] at hlt
    rw [div_lt_div_iff₀ hu (lt_trans hu huv)] at hlt
    linarith
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have := hstrict ha hlt
    linarith
  · have := hstrict hb hgt
    linarith

/-- Non-vanishing time derivative $\dot{\eta}(\alpha, t) \neq 0$ for every $t > 0$, $\alpha \in
\mathbb{R}$, and $0 < D_- \neq D_+ > 0$: the negative half-line weight $\eta(\alpha, t)$ in Eq. (33)
is genuinely time-dependent whenever the two diffusivities differ. -/
theorem deriv_constTempTimeWeight_ne_zero {DMinus DPlus DStarTauStar t : ℝ}
    (hDm : 0 < DMinus) (hDp : 0 < DPlus) (hDT : 0 < DStarTauStar) (ht : 0 < t)
    (hNe : DMinus ≠ DPlus) (α : ℝ) :
    deriv (constTempTimeWeight DMinus DPlus DStarTauStar α) t ≠ 0 := by
  set Sm := constTempTimeScale DMinus DStarTauStar
  set Sp := constTempTimeScale DPlus DStarTauStar
  have hSm_pos : 0 < Sm t := constTempTimeScale_pos hDm hDT ht
  have hSp_pos : 0 < Sp t := constTempTimeScale_pos hDp hDT ht
  have hSm_deriv := hasDerivAt_constTempTimeScale DMinus DStarTauStar t
  have hSp_deriv := hasDerivAt_constTempTimeScale DPlus DStarTauStar t
  set q : ℝ → ℝ := fun s ↦ Sm s / Sp s
  have hq_pos : 0 < q t := div_pos hSm_pos hSp_pos
  have hq_deriv : HasDerivAt q
      (((2 * DMinus / DStarTauStar * Real.exp (-2 * DMinus * t / DStarTauStar)) * Sp t -
        Sm t * (2 * DPlus / DStarTauStar * Real.exp (-2 * DPlus * t / DStarTauStar))) /
        (Sp t) ^ 2) t :=
    hSm_deriv.div hSp_deriv hSp_pos.ne'
  have hq_num_ne :
      (2 * DMinus / DStarTauStar * Real.exp (-2 * DMinus * t / DStarTauStar)) * Sp t -
        Sm t * (2 * DPlus / DStarTauStar * Real.exp (-2 * DPlus * t / DStarTauStar)) ≠ 0 := by
    set a := 2 * DMinus * t / DStarTauStar
    set b := 2 * DPlus * t / DStarTauStar
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : a ≠ b := by
      intro heq
      have h1 : 2 * DMinus * t = 2 * DPlus * t := (div_left_inj₀ hDT.ne').mp heq
      have h2 : 2 * DMinus = 2 * DPlus := mul_right_cancel₀ ht.ne' h1
      exact hNe (by linarith)
    have hSm_eq : Sm t = (Real.exp a - 1) * Real.exp (-a) := by
      have ha_neg : -2 * DMinus * t / DStarTauStar = -a := by ring
      dsimp [Sm]
      rw [constTempTimeScale_apply, ha_neg]
      have hexp : Real.exp a * Real.exp (-a) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hSp_eq : Sp t = (Real.exp b - 1) * Real.exp (-b) := by
      have hb_neg : -2 * DPlus * t / DStarTauStar = -b := by ring
      dsimp [Sp]
      rw [constTempTimeScale_apply, hb_neg]
      have hexp : Real.exp b * Real.exp (-b) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hrew :
        (2 * DMinus / DStarTauStar * Real.exp (-2 * DMinus * t / DStarTauStar)) * Sp t -
          Sm t * (2 * DPlus / DStarTauStar * Real.exp (-2 * DPlus * t / DStarTauStar)) =
        (1 / t) * Real.exp (-a) * Real.exp (-b) *
          (a * (Real.exp b - 1) - b * (Real.exp a - 1)) := by
      have ha_neg : -2 * DMinus * t / DStarTauStar = -a := by ring
      have hb_neg : -2 * DPlus * t / DStarTauStar = -b := by ring
      rw [hSm_eq, hSp_eq, ha_neg, hb_neg]
      have ht0 : t ≠ 0 := ht.ne'
      dsimp [a, b]
      field_simp [ht0, hDT.ne']
    rw [hrew]
    have hfac1 : (1 / t) * Real.exp (-a) * Real.exp (-b) ≠ 0 := by positivity
    have hfac2 : a * (Real.exp b - 1) - b * (Real.exp a - 1) ≠ 0 := by
      intro hz
      exact exp_sub_one_div_ne_of_ne ha hb hab (by linarith)
    exact mul_ne_zero hfac1 hfac2
  have hq'_ne : deriv q t ≠ 0 := by
    rw [hq_deriv.deriv]
    exact div_ne_zero hq_num_ne (pow_ne_zero 2 hSp_pos.ne')
  set c := (DMinus / DPlus) ^ (1 - α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hDm hDp) _
  have hrpow_deriv : HasDerivAt (fun s ↦ (q s) ^ (-(1 / 2 : ℝ)))
      (deriv q t * (-(1 / 2 : ℝ)) * (q t) ^ (-(1 / 2 : ℝ) - 1)) t :=
    hq_deriv.differentiableAt.hasDerivAt.rpow_const (Or.inl hq_pos.ne')
  have hden_deriv : HasDerivAt (fun s ↦ 1 + c * (q s) ^ (-(1 / 2 : ℝ)))
      (c * (deriv q t * (-(1 / 2 : ℝ)) * (q t) ^ (-(1 / 2 : ℝ) - 1))) t := by
    simpa using (hrpow_deriv.const_mul c).const_add 1
  have hden_pos : 0 < 1 + c * (q t) ^ (-(1 / 2 : ℝ)) := by
    have hr_pos : 0 < (q t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hq_pos _
    positivity
  have hη_deriv : HasDerivAt (constTempTimeWeight DMinus DPlus DStarTauStar α)
      (-(c * (deriv q t * (-(1 / 2 : ℝ)) * (q t) ^ (-(1 / 2 : ℝ) - 1))) /
        (1 + c * (q t) ^ (-(1 / 2 : ℝ))) ^ 2) t := by
    rw [constTempTimeWeight_def]
    exact hden_deriv.inv hden_pos.ne'
  rw [hη_deriv.deriv]
  have hqp_pos : 0 < (q t) ^ (-(1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hq_pos _
  have hnum_ne : -(c * (deriv q t * (-(1 / 2 : ℝ)) * (q t) ^ (-(1 / 2 : ℝ) - 1))) ≠ 0 := by
    apply neg_ne_zero.mpr
    apply mul_ne_zero hc_pos.ne'
    apply mul_ne_zero _ hqp_pos.ne'
    exact mul_ne_zero hq'_ne (by norm_num)
  exact div_ne_zero hnum_ne (pow_ne_zero 2 hden_pos.ne')

/-- **Note 2 (Eq. (33), lines 581–602)**: At the paper's Figure 6 benchmark
parameters ($D_- = 2, D_+ = 1, D^*\tau^* = 100, t = 100$) and for every stochastic interpretation
$\alpha \in \mathbb{R}$, the two-piece Gaussian ansatz `constTempTimePdf` of Eq. (33) has strictly
nonzero Fokker–Planck PDE residual at both $x = -1$ and $x = 1$. -/
theorem erratum_constTempTimePdf_pde_counterexample (α : ℝ) :
    let DMinus : ℝ := 2
    let DPlus : ℝ := 1
    let DStarTauStar : ℝ := 100
    let t : ℝ := 100
    deriv (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s (-1)) t -
        ((DMinus / DStarTauStar) *
            deriv (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) (-1) +
          DMinus * deriv (deriv (constTempTimePdf DMinus DPlus DStarTauStar α t)) (-1)) ≠ 0 ∧
      deriv (fun s ↦ constTempTimePdf DMinus DPlus DStarTauStar α s 1) t -
        ((DPlus / DStarTauStar) *
            deriv (fun y ↦ y * constTempTimePdf DMinus DPlus DStarTauStar α t y) 1 +
          DPlus * deriv (deriv (constTempTimePdf DMinus DPlus DStarTauStar α t)) 1) ≠ 0 := by
  intro DMinus DPlus DStarTauStar t
  have hDm : 0 < DMinus := by norm_num
  have hDp : 0 < DPlus := by norm_num
  have hDT : 0 < DStarTauStar := by norm_num
  have ht : 0 < t := by norm_num
  have hNe : DMinus ≠ DPlus := by norm_num
  have hη'_ne := deriv_constTempTimeWeight_ne_zero hDm hDp hDT ht hNe α
  have hη_mem := constTempTimeWeight_mem_Ioo hDm hDp hDT ht α
  have hSm := constTempTimeScale_pos hDm hDT ht
  have hSp := constTempTimeScale_pos hDp hDT ht
  refine ⟨?_, ?_⟩
  · rw [constTempTimePdf_fokkerPlanck_residual_neg hDm hDp hDT ht (by norm_num : (-1 : ℝ) < 0) α]
    apply mul_ne_zero (div_ne_zero hη'_ne hη_mem.1.ne')
    rw [constTempTimePdf_of_neg (by norm_num : (-1 : ℝ) < 0)]
    have hη_pos : 0 < constTempTimeWeight DMinus DPlus DStarTauStar α t := hη_mem.1
    positivity
  · rw [constTempTimePdf_fokkerPlanck_residual_pos hDm hDp hDT ht (by norm_num : (0 : ℝ) < 1) α]
    have h1η_pos : 0 < 1 - constTempTimeWeight DMinus DPlus DStarTauStar α t := by
      linarith [hη_mem.2]
    apply mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hη'_ne h1η_pos.ne'))
    rw [constTempTimePdf_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    positivity

/-- **Note 3 (Appendix A(i), line 782)**: The right-hand interface limit formula prints $D_-$
instead of $D_+$ in $p(0_+, t) = 2[1 - \beta(\alpha)] / \sqrt{2\pi D_- \tau S(t)}$. At the
benchmark values $D_- = 2, D_+ = 1, \alpha = 0, \tau = 25, t = 25$, the printed formula violates
the interface jump condition $D_+^{1-\alpha} p(0_+, t) = D_-^{1-\alpha} p(0_-, t)$, whereas
replacing $D_-$ by $D_+$ satisfies it identically. -/
theorem erratum_appendixA_pos_limit_counterexample :
    let DMinus : ℝ := 2
    let DPlus : ℝ := 1
    let α : ℝ := 0
    let τ : ℝ := 25
    let t : ℝ := 25
    let S : ℝ := ouTimeScale τ t
    let β : ℝ := negHalfLineProbConstTau DMinus DPlus α
    let pMinus : ℝ := 2 * β / Real.sqrt (2 * Real.pi * DMinus * τ * S)
    let pPlusPrinted : ℝ := 2 * (1 - β) / Real.sqrt (2 * Real.pi * DMinus * τ * S)
    let pPlusCorrected : ℝ := 2 * (1 - β) / Real.sqrt (2 * Real.pi * DPlus * τ * S)
    DPlus ^ (1 - α) * pPlusPrinted ≠ DMinus ^ (1 - α) * pMinus ∧
      DPlus ^ (1 - α) * pPlusCorrected = DMinus ^ (1 - α) * pMinus := by
  intro DMinus DPlus α τ t S β pMinus pPlusPrinted pPlusCorrected
  have hS : 0 < S := ouTimeScale_pos (by norm_num) (by norm_num)
  have hβ : β = (1 + Real.sqrt 2)⁻¹ := by
    dsimp [β, DMinus, DPlus, α]
    rw [negHalfLineProbConstTau_apply]
    norm_num [← Real.sqrt_eq_rpow]
  have h1β : 1 - β = Real.sqrt 2 * (1 + Real.sqrt 2)⁻¹ := by
    rw [hβ]
    have hpos : 1 + Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    ring
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_pos : 0 < Real.sqrt (2 * Real.pi * 1 * 25 * S) :=
    Real.sqrt_pos.mpr (by positivity)
  have hden_split : Real.sqrt (2 * Real.pi * 2 * 25 * S) =
      Real.sqrt 2 * Real.sqrt (2 * Real.pi * 1 * 25 * S) := by
    have hmul : 2 * Real.pi * 2 * 25 * S = 2 * (2 * Real.pi * 1 * 25 * S) := by ring
    rw [hmul, Real.sqrt_mul (by norm_num)]
  refine ⟨?_, ?_⟩
  · dsimp [pPlusPrinted, pMinus, DMinus, DPlus, α, τ]
    rw [sub_zero, Real.rpow_one, Real.rpow_one, h1β, hβ, ← mul_div_assoc, ← mul_div_assoc]
    intro heq
    have hden_ne : Real.sqrt (2 * Real.pi * 2 * 25 * S) ≠ 0 := by
      rw [hden_split]
      positivity
    have hnum : 1 * (2 * (Real.sqrt 2 * (1 + Real.sqrt 2)⁻¹)) =
        2 * (2 * (1 + Real.sqrt 2)⁻¹) :=
      (div_left_inj₀ hden_ne).mp heq
    have hinv_ne : (1 + Real.sqrt 2)⁻¹ ≠ 0 := by positivity
    have h2 : Real.sqrt 2 = 2 := by
      have := mul_right_cancel₀ hinv_ne (by linarith :
        2 * Real.sqrt 2 * (1 + Real.sqrt 2)⁻¹ = 4 * (1 + Real.sqrt 2)⁻¹)
      linarith
    nlinarith [Real.sqrt_nonneg 2]
  · dsimp [pPlusCorrected, pMinus, DMinus, DPlus, α, τ]
    rw [sub_zero, Real.rpow_one, Real.rpow_one, h1β, hβ, hden_split]
    have hden_ne : Real.sqrt (2 * Real.pi * 1 * 25 * S) ≠ 0 := hden_pos.ne'
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith [hsq2]

/-- **Note 4 (Appendix A(ii), lines 792 & 796)**: For constant-temperature
fluctuation–dissipation (Eq. (33)), Appendix A(ii) prints the constant-$\tau$ weight $\beta(\alpha)$
instead of the time-dependent weight $\eta(\alpha, t)$ in $p(0_\pm, t)$. At the benchmark values
$D_- = 2, D_+ = 1, \alpha = 0, D^*\tau^* = 100, t = 100$, using $\beta(\alpha)$ violates the
interface jump condition $D_+^{1-\alpha} p(0_+, t) = D_-^{1-\alpha} p(0_-, t)$, whereas using
$\eta(\alpha, t)$ satisfies it identically. -/
theorem erratum_appendixA_const_temp_weight_counterexample :
    let DMinus : ℝ := 2
    let DPlus : ℝ := 1
    let α : ℝ := 0
    let DStarTauStar : ℝ := 100
    let t : ℝ := 100
    let sMinus : ℝ := constTempTimeScale DMinus DStarTauStar t
    let sPlus : ℝ := constTempTimeScale DPlus DStarTauStar t
    let β : ℝ := negHalfLineProbConstTau DMinus DPlus α
    let η : ℝ := constTempTimeWeight DMinus DPlus DStarTauStar α t
    let pMinusPrinted : ℝ := 2 * β / Real.sqrt (2 * Real.pi * DStarTauStar * sMinus)
    let pPlusPrinted : ℝ := 2 * (1 - β) / Real.sqrt (2 * Real.pi * DStarTauStar * sPlus)
    let pMinusCorrected : ℝ := 2 * η / Real.sqrt (2 * Real.pi * DStarTauStar * sMinus)
    let pPlusCorrected : ℝ :=
      2 * (1 - η) / Real.sqrt (2 * Real.pi * DStarTauStar * sPlus)
    DPlus ^ (1 - α) * pPlusPrinted ≠ DMinus ^ (1 - α) * pMinusPrinted ∧
      DPlus ^ (1 - α) * pPlusCorrected = DMinus ^ (1 - α) * pMinusCorrected := by
  intro DMinus DPlus α DStarTauStar t sMinus sPlus β η
    pMinusPrinted pPlusPrinted pMinusCorrected pPlusCorrected
  have he2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have he2_lt_one : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsPlus_eq : sPlus = 1 - Real.exp (-2) := by
    dsimp [sPlus, DPlus, t, DStarTauStar]
    rw [constTempTimeScale_apply]
    norm_num
  have hsMinus_eq : sMinus = 1 - Real.exp (-4) := by
    dsimp [sMinus, DMinus, t, DStarTauStar]
    rw [constTempTimeScale_apply]
    norm_num
  have he4 : Real.exp (-4) = (Real.exp (-2)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hsPlus_pos : 0 < sPlus := by linarith
  have hsMinus_pos : 0 < sMinus := by nlinarith
  have hdenPlus_pos : 0 < Real.sqrt (2 * Real.pi * 100 * sPlus) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdenMinus_pos : 0 < Real.sqrt (2 * Real.pi * 100 * sMinus) :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_⟩
  · have hβ : β = (1 + Real.sqrt 2)⁻¹ := by
      dsimp [β, DMinus, DPlus, α]
      rw [negHalfLineProbConstTau_apply]
      norm_num [← Real.sqrt_eq_rpow]
    have h1β : 1 - β = Real.sqrt 2 * (1 + Real.sqrt 2)⁻¹ := by
      rw [hβ]
      have hpos : 1 + Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      ring
    dsimp [pPlusPrinted, pMinusPrinted, DMinus, DPlus, α, DStarTauStar]
    rw [sub_zero, Real.rpow_one, Real.rpow_one, h1β, hβ, ← mul_div_assoc, ← mul_div_assoc]
    intro heq
    have hdP : Real.sqrt (2 * Real.pi * 100 * sPlus) ≠ 0 := hdenPlus_pos.ne'
    have hdM : Real.sqrt (2 * Real.pi * 100 * sMinus) ≠ 0 := hdenMinus_pos.ne'
    have hcross : 1 * (2 * (Real.sqrt 2 * (1 + Real.sqrt 2)⁻¹)) *
        Real.sqrt (2 * Real.pi * 100 * sMinus) =
        2 * (2 * (1 + Real.sqrt 2)⁻¹) * Real.sqrt (2 * Real.pi * 100 * sPlus) := by
      rwa [div_eq_div_iff hdP hdM] at heq
    have hinv_ne : (1 + Real.sqrt 2)⁻¹ ≠ 0 := by positivity
    have hrad : Real.sqrt 2 * Real.sqrt (2 * Real.pi * 100 * sMinus) =
        2 * Real.sqrt (2 * Real.pi * 100 * sPlus) := by
      apply mul_right_cancel₀ hinv_ne
      linarith
    have hsq := congr_arg (fun z : ℝ ↦ z ^ 2) hrad
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hs_rel : sMinus = 2 * sPlus := by nlinarith [Real.pi_pos]
    nlinarith
  · dsimp [pPlusCorrected, pMinusCorrected, η, sMinus, sPlus, DMinus, DPlus, α, DStarTauStar, t]
    exact constTempTimePdf_interface_jump (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0

end

end Papers.arxiv_2505_13363
