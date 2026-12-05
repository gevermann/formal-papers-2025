module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2506_11372.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regularizer Properties: Coercivity, Weak Lower Semi-Continuity, and Radon-Riesz

Formalization of the Section 2 analytical properties of the nonconvex regularization penalties
$\mathcal{R}_\eta(x) = \|x\|_{\ell_1}^2 - \eta \|x\|_{\ell_2}^2$ and
$\mathcal{R}_{\alpha,\beta}(x) = \alpha \|x\|_{\ell_1}^2 - \beta \|x\|_{\ell_2}^2$ on
$\ell_2(\mathbb{N}, \mathbb{R})$ from Long Li and Liang Ding,
"$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery" (`arXiv:2506.11372`),
proved under standard Lean axioms.

## Main declarations

* Coercivity and non-coercivity at $\eta = 1$:
  `one_sub_mul_norm_sq_le_toReal_regEta`, `one_sub_mul_l1Norm_sq_le_regEta`, `regEta_coercive`,
  `regEta_coercive_of_div`, `regAlphaBeta_coercive`, `norm_sq_le_of_regEta_le`,
  `toReal_l1Norm_sq_le_of_regEta_le`, `not_coercive_regEta_one`.
* Extended Fatou's lemma:
  `extended_fatou_lintegral`, `integrable_liminf_of_extended_fatou`, `extended_fatou_integral`,
  `extended_fatou_tsum`, `extended_fatou_tsum_of_tendsto`.
* Weak convergence and weak lower semi-continuity:
  `tendsto_apply_of_tendsto_toWeakSpace`, `exists_norm_le_of_tendsto_toWeakSpace`,
  `norm_le_liminf_of_tendsto_toWeakSpace`, `l1Norm_le_liminf_of_tendsto_toWeakSpace`,
  `l1Norm_ne_top_of_weak_limit_regEta_le`, `toReal_regEta_weak_lsc`, `regEta_weak_lsc`,
  `regEta_weak_lsc_ennreal`, `regEta_one_weak_lsc`, `regAlphaBeta_weak_lsc`.
* Radon-Riesz property and failure at $\eta = 1$:
  `tendsto_of_tendsto_toWeakSpace_of_tendsto_norm`, `radon_riesz_regEta`,
  `radon_riesz_regAlphaBeta`, `tendsto_stdBasis_toWeakSpace_zero`,
  `not_radon_riesz_regEta_one`.

## Source correspondence

Compiled source `l12-l22.tex` (`arXiv:2506.11372`):
* Lemma `\label{lem2.5}` (coercivity) and boundary discussion at $\eta = 1$:
  `regEta_coercive`, `regEta_coercive_of_div`, `regAlphaBeta_coercive`,
  `not_coercive_regEta_one`.
* Lemma `\label{lem2.6}` (extended Fatou's lemma):
  `extended_fatou_lintegral`, `extended_fatou_integral`, `extended_fatou_tsum`.
* Lemma `\label{lem2.7}` and Remark `\label{rem2.8}` (weak lower semi-continuity for
  $0 \le \eta \le 1$):
  `toReal_regEta_weak_lsc`, `regEta_weak_lsc`, `regEta_weak_lsc_ennreal`,
  `regEta_one_weak_lsc`, `regAlphaBeta_weak_lsc`.
* Lemma `\label{lem2.9}` and Remark `\label{rem2.10}` (Radon-Riesz property for
  $0 \le \eta < 1$ and failure at $\eta = 1$):
  `radon_riesz_regEta`, `radon_riesz_regAlphaBeta`, `not_radon_riesz_regEta_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

/-! ### Coercivity and non-coercivity at $\eta = 1$ (Lemma 2.5) -/

/-- Monotonicity of `regEta` in the parameter $\eta$: larger $\eta$ gives a smaller penalty. -/
theorem regEta_antitone {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    regEta η₂ x ≤ regEta η₁ x := by
  rw [regEta_def, regEta_def]
  exact tsub_le_tsub_left (by gcongr) _

/-- Real-valued coercivity lower bound $(1 - \eta)\|x\|_{\ell_2}^2 \le \mathcal{R}_\eta(x)$
when $\|x\|_{\ell_1} < \infty$. -/
theorem one_sub_mul_norm_sq_le_toReal_regEta {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) :
    (1 - η) * ‖x‖ ^ 2 ≤ (regEta η x).toReal := by
  rw [toReal_regEta hη0 hη1 hx]
  have hnorm : ‖x‖ ^ 2 ≤ (l1Norm x).toReal ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) (norm_le_toReal_l1Norm hx) 2
  nlinarith

/-- Extended $\ell_1$-coercivity bound $(1 - \eta)\|x\|_{\ell_1}^2 \le \mathcal{R}_\eta(x)$
in $[0, \infty]$. -/
theorem one_sub_mul_l1Norm_sq_le_regEta {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ENNReal.ofReal (1 - η) * (l1Norm x) ^ 2 ≤ regEta η x := by
  have h := sub_mul_l1Norm_sq_le_regAlphaBeta hη0 hη1 x
  rw [regAlphaBeta_eq_mul_regEta zero_lt_one η x, ENNReal.ofReal_one, one_mul, div_one] at h
  exact h

/-- Coercivity of $\mathcal{R}_\eta$ for $0 \le \eta < 1$: as $\|x\|_{\ell_2} \to \infty$,
$\mathcal{R}_\eta(x) \to \infty$ in $[0, \infty]$. -/
theorem regEta_coercive {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    Tendsto (regEta η) (comap norm atTop) (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  have hpos : 0 < 1 - η := sub_pos.mpr hη1
  have hmem : ∀ᶠ x : lp (fun _ : ℕ ↦ ℝ) 2 in comap norm atTop,
      Real.sqrt ((M + 1 : ℝ) / (1 - η)) ≤ ‖x‖ :=
    tendsto_comap.eventually (eventually_ge_atTop _)
  refine hmem.mono fun x hx ↦ ?_
  have hM1 : 0 ≤ (M + 1 : ℝ) / (1 - η) := div_nonneg (by positivity) hpos.le
  have hsq : (M + 1 : ℝ) / (1 - η) ≤ ‖x‖ ^ 2 := by
    calc (M + 1 : ℝ) / (1 - η)
        = (Real.sqrt ((M + 1 : ℝ) / (1 - η))) ^ 2 := (Real.sq_sqrt hM1).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  have hmul : (M : ℝ) < (1 - η) * ‖x‖ ^ 2 := by
    have hmul' : (M + 1 : ℝ) ≤ (1 - η) * ‖x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  have hlt : (M : ℝ≥0∞) < ENNReal.ofReal ((1 - η) * ‖x‖ ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (NNReal.coe_nonneg M) hmul)).mpr hmul
  refine hlt.trans_le ?_
  rw [ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]
  exact one_sub_mul_norm_sq_le_regEta hη0 hη1.le x

/-- Coercivity of $\mathcal{R}_{\beta/\alpha}$ for $\alpha > \beta \ge 0$. -/
theorem regEta_coercive_of_div {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    Tendsto (regEta (β / α)) (comap norm atTop) (𝓝 ⊤) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  exact regEta_coercive (div_nonneg hβ hα.le) ((div_lt_one hα).mpr hβα)

/-- Coercivity of $\mathcal{R}_{\alpha,\beta}$ for $\alpha > \beta \ge 0$. -/
theorem regAlphaBeta_coercive {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α) :
    Tendsto (regAlphaBeta α β) (comap norm atTop) (𝓝 ⊤) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  have heq : regAlphaBeta α β = fun x ↦ ENNReal.ofReal α * regEta (β / α) x := by
    ext x; exact regAlphaBeta_eq_mul_regEta hα β x
  rw [heq]
  have htop : ENNReal.ofReal α * (⊤ : ℝ≥0∞) = ⊤ :=
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne'
  rw [← htop]
  exact ENNReal.Tendsto.const_mul (regEta_coercive_of_div hβ hβα)
    (Or.inr ENNReal.ofReal_ne_top)

/-- Any finite upper bound on $\mathcal{R}_\eta(x)$ implies $\|x\|_{\ell_1} < \infty$. -/
theorem l1Norm_ne_top_of_regEta_le {η M : ℝ} {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : regEta η x ≤ ENNReal.ofReal M) : l1Norm x ≠ ⊤ :=
  (regEta_ne_top_iff η x).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM)

/-- Sublevel bound on $\|x\|_{\ell_2}^2$ from $\mathcal{R}_\eta(x) \le M$ when
$0 \le \eta < 1$. -/
theorem norm_sq_le_of_regEta_le {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hM0 : 0 ≤ M)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hM : regEta η x ≤ ENNReal.ofReal M) :
    ‖x‖ ^ 2 ≤ M / (1 - η) := by
  have hx : l1Norm x ≠ ⊤ := l1Norm_ne_top_of_regEta_le hM
  have hpos : 0 < 1 - η := sub_pos.mpr hη1
  have h1 : (1 - η) * ‖x‖ ^ 2 ≤ (regEta η x).toReal :=
    one_sub_mul_norm_sq_le_toReal_regEta hη0 hη1.le hx
  have h2 : (regEta η x).toReal ≤ M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
    rwa [ENNReal.toReal_ofReal hM0] at this
  rw [le_div_iff₀' hpos]
  exact h1.trans h2

/-- Sublevel bound on $\|x\|_{\ell_1}^2$ from $\mathcal{R}_\eta(x) \le M$ when
$0 \le \eta < 1$. -/
theorem toReal_l1Norm_sq_le_of_regEta_le {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (hM0 : 0 ≤ M)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hM : regEta η x ≤ ENNReal.ofReal M) :
    (l1Norm x).toReal ^ 2 ≤ M / (1 - η) := by
  have hx : l1Norm x ≠ ⊤ := l1Norm_ne_top_of_regEta_le hM
  have hpos : 0 < 1 - η := sub_pos.mpr hη1
  have hle : ENNReal.ofReal (1 - η) * (l1Norm x) ^ 2 ≤ ENNReal.ofReal M :=
    (one_sub_mul_l1Norm_sq_le_regEta hη0 hη1.le x).trans hM
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hM0] at htoReal
  rw [le_div_iff₀' hpos]
  exact htoReal

/-- Combined $\ell_1$-$\ell_2$ bound for all $0 \le \eta \le 1$: if $\mathcal{R}_\eta(x) \le M$,
then $\|x\|_{\ell_1}^2 \le \max(M, 0) + \eta \|x\|_{\ell_2}^2$. -/
theorem toReal_l1Norm_sq_le_add_of_regEta_le {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hM : regEta η x ≤ ENNReal.ofReal M) :
    (l1Norm x).toReal ^ 2 ≤ max M 0 + η * ‖x‖ ^ 2 := by
  have hx : l1Norm x ≠ ⊤ := l1Norm_ne_top_of_regEta_le hM
  have h1 : (regEta η x).toReal ≤ max M 0 := by
    have hM' : regEta η x ≤ ENNReal.ofReal (max M 0) :=
      hM.trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM'
    rwa [ENNReal.toReal_ofReal (le_max_right M 0)] at this
  rw [toReal_regEta hη0 hη1 hx] at h1
  linarith

/-- Norm of a scalar multiple of a standard basis vector. -/
theorem norm_smul_stdBasis (i : ℕ) (t : ℝ) : ‖t • stdBasis i‖ = |t| := by
  rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs]

/-- At $\eta = 1$, $\mathcal{R}_1$ vanishes identically along every coordinate axis. -/
theorem regEta_one_smul_stdBasis (i : ℕ) (t : ℝ) : regEta 1 (t • stdBasis i) = 0 := by
  rw [regEta_def, l1Norm_smul, l1Norm_stdBasis, mul_one, eNorm_smul, enorm_stdBasis, mul_one,
    ENNReal.ofReal_one, one_mul, tsub_self]

/-- At $\eta = 1$, every standard basis vector satisfies $\mathcal{R}_1(e_i) = 0$. -/
@[simp]
theorem regEta_one_stdBasis (i : ℕ) : regEta 1 (stdBasis i) = 0 := by
  simpa using regEta_one_smul_stdBasis i 1

/-- Non-coercivity at $\eta = 1$: $\mathcal{R}_1$ does not tend to $\infty$ as
$\|x\|_{\ell_2} \to \infty$. -/
theorem not_coercive_regEta_one :
    ¬ Tendsto (regEta 1) (comap norm atTop) (𝓝 ⊤) := by
  intro hcoerc
  have hseq : Tendsto (fun n : ℕ ↦ (n : ℝ) • stdBasis 0) atTop (comap norm atTop) := by
    rw [tendsto_comap_iff]
    have hnorm : (fun n : ℕ ↦ ‖(n : ℝ) • stdBasis 0‖) = fun n : ℕ ↦ (n : ℝ) := by
      ext n
      rw [norm_smul_stdBasis, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [Function.comp_def, hnorm]
    exact tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ ↦ regEta 1 ((n : ℝ) • stdBasis 0)) atTop (𝓝 ⊤) :=
    hcoerc.comp hseq
  have hzero : Tendsto (fun n : ℕ ↦ regEta 1 ((n : ℝ) • stdBasis 0)) atTop (𝓝 0) := by
    simp_rw [regEta_one_smul_stdBasis]
    exact tendsto_const_nhds
  exact ENNReal.zero_ne_top (tendsto_nhds_unique hzero htop)

/-! ### Extended Fatou's Lemma (Lemma 2.6) -/

/-- If a real sequence is not cobounded below for `≥`, it diverges to $+\infty$. -/
private theorem tendsto_atTop_of_not_isCoboundedUnder_ge {u : ℕ → ℝ}
    (h : ¬ IsCoboundedUnder (· ≥ ·) atTop u) : Tendsto u atTop atTop := by
  rw [tendsto_atTop]
  intro b
  rw [IsCoboundedUnder, IsCobounded] at h
  push Not at h
  obtain ⟨x, hx, hbx⟩ := h b
  exact hx.mono fun n hn ↦ hbx.le.trans hn

/-- Pointwise comparison between `ENNReal.ofReal (liminf u + c)` and
`liminf (fun n ↦ ENNReal.ofReal (u n + c))` for any real sequence bounded below by `-c`. -/
private theorem ofReal_liminf_add_le {u : ℕ → ℝ} {c : ℝ} (h : ∀ n, -c ≤ u n) :
    ENNReal.ofReal (liminf u atTop + c) ≤ liminf (fun n ↦ ENNReal.ofReal (u n + c)) atTop := by
  by_cases hco : IsCoboundedUnder (· ≥ ·) atTop u
  · have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
      ⟨-c, eventually_map.mpr (Filter.Eventually.of_forall h)⟩
    have hmono : Monotone fun x : ℝ ↦ ENNReal.ofReal (x + c) :=
      fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (add_le_add_left hxy c)
    have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (x + c) :=
      ENNReal.continuous_ofReal.comp (continuous_id.add continuous_const)
    exact (hmono.map_liminf_of_continuousAt u hcont.continuousAt hco hbdd).le
  · have htop : Tendsto (fun n ↦ u n + c) atTop atTop :=
      (tendsto_atTop_of_not_isCoboundedUnder_ge hco).atTop_add tendsto_const_nhds
    have henn : Tendsto (fun n ↦ ENNReal.ofReal (u n + c)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_nhds_top.mpr htop
    rw [henn.liminf_eq]
    exact le_top

/-- Extended Fatou's lemma in `ℝ≥0∞`: for a.e.-measurable real functions $f_n \ge -g$,
$\int^- \mathrm{ofReal}(\liminf_n f_n + g) \, d\mu \le
\liminf_n \int^- \mathrm{ofReal}(f_n + g) \, d\mu$. -/
theorem extended_fatou_lintegral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → ℝ} {g : S → ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : AEMeasurable g μ)
    (hfg : ∀ n, ∀ᵐ s ∂μ, -g s ≤ f n s) :
    ∫⁻ s, ENNReal.ofReal (liminf (fun n ↦ f n s) atTop + g s) ∂μ ≤
      liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (f n s + g s) ∂μ) atTop := by
  have hae : ∀ᵐ s ∂μ, ∀ n, -g s ≤ f n s := ae_all_iff.mpr hfg
  have hle : (fun s ↦ ENNReal.ofReal (liminf (fun n ↦ f n s) atTop + g s)) ≤ᵐ[μ]
      fun s ↦ liminf (fun n ↦ ENNReal.ofReal (f n s + g s)) atTop :=
    hae.mono fun s hs ↦ ofReal_liminf_add_le hs
  refine (lintegral_mono_ae hle).trans ?_
  refine lintegral_liminf_le' fun n ↦ ?_
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((hf n).add hg)

/-- Joint integrability and integral inequality for the extended Fatou's lemma. -/
private theorem extended_fatou_core {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → ℝ} {g : S → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfg : ∀ n, ∀ᵐ s ∂μ, -g s ≤ f n s)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∫ s, f n s ∂μ)) :
    Integrable (fun s ↦ liminf (fun n ↦ f n s) atTop) μ ∧
      ∫ s, liminf (fun n ↦ f n s) atTop ∂μ ≤ liminf (fun n ↦ ∫ s, f n s ∂μ) atTop := by
  let I : ℕ → ℝ := fun n ↦ ∫ s, f n s ∂μ
  let G : ℝ := ∫ s, g s ∂μ
  let H : S → ℝ≥0∞ := fun s ↦ liminf (fun n ↦ ENNReal.ofReal (f n s + g s)) atTop
  have hnonneg : ∀ n, 0 ≤ᵐ[μ] fun s ↦ f n s + g s := fun n ↦
    (hfg n).mono fun s hs ↦ show (0 : ℝ) ≤ f n s + g s by linarith
  have hIG : ∀ n, -G ≤ I n := fun n ↦ by
    have h0 : 0 ≤ ∫ s, (f n s + g s) ∂μ := integral_nonneg_of_ae (hnonneg n)
    rw [integral_add (hf n) hg] at h0
    linarith
  have hbdd_I : IsBoundedUnder (· ≥ ·) atTop I :=
    ⟨-G, eventually_map.mpr (Filter.Eventually.of_forall hIG)⟩
  have hlint_eq : ∀ n, ∫⁻ s, ENNReal.ofReal (f n s + g s) ∂μ = ENNReal.ofReal (I n + G) := by
    intro n
    have hadd : Integrable (fun s ↦ f n s + g s) μ := (hf n).add hg
    rw [← ofReal_integral_eq_lintegral_ofReal hadd (hnonneg n), integral_add (hf n) hg]
  have hH_meas : AEMeasurable H μ := by
    have hmeas_n : ∀ n, AEMeasurable (fun s ↦ ENNReal.ofReal (f n s + g s)) μ := fun n ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hf n).aemeasurable.add hg.aemeasurable)
    have hH_eq : H = fun s ↦ ⨆ n : ℕ, ⨅ m ≥ n, ENNReal.ofReal (f m s + g s) := by
      ext s; exact Filter.liminf_eq_iSup_iInf_of_nat
    rw [hH_eq]
    exact AEMeasurable.iSup fun n ↦
      AEMeasurable.biInf {m : ℕ | m ≥ n} (Set.to_countable _) fun m _ ↦ hmeas_n m
  have hrhs : liminf (fun n ↦ ENNReal.ofReal (I n + G)) atTop =
      ENNReal.ofReal (liminf I atTop + G) := by
    have hmono : Monotone fun x : ℝ ↦ ENNReal.ofReal (x + G) :=
      fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (add_le_add_left hxy G)
    have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (x + G) :=
      ENNReal.continuous_ofReal.comp (continuous_id.add continuous_const)
    exact (hmono.map_liminf_of_continuousAt I hcont.continuousAt hcobdd hbdd_I).symm
  have hH_int_le : ∫⁻ s, H s ∂μ ≤ ENNReal.ofReal (liminf I atTop + G) := by
    calc ∫⁻ s, H s ∂μ
        ≤ liminf (fun n ↦ ∫⁻ s, ENNReal.ofReal (f n s + g s) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              ((hf n).aemeasurable.add hg.aemeasurable)
      _ = liminf (fun n ↦ ENNReal.ofReal (I n + G)) atTop := by simp_rw [hlint_eq]
      _ = ENNReal.ofReal (liminf I atTop + G) := hrhs
  have hH_lt_top : ∫⁻ s, H s ∂μ < ⊤ := hH_int_le.trans_lt ENNReal.ofReal_lt_top
  have hH_ae_lt : ∀ᵐ s ∂μ, H s < ⊤ := ae_lt_top' hH_meas hH_lt_top.ne
  have hae_fg : ∀ᵐ s ∂μ, ∀ n, -g s ≤ f n s := ae_all_iff.mpr hfg
  have hae_eq : (fun s ↦ liminf (fun n ↦ f n s) atTop + g s) =ᵐ[μ] fun s ↦ (H s).toReal := by
    filter_upwards [hae_fg, hH_ae_lt] with s hs hHfin
    have hco : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ f n s) := by
      by_contra hnot
      have htop : Tendsto (fun n ↦ f n s + g s) atTop atTop :=
        (tendsto_atTop_of_not_isCoboundedUnder_ge hnot).atTop_add tendsto_const_nhds
      exact hHfin.ne (ENNReal.tendsto_ofReal_nhds_top.mpr htop).liminf_eq
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f n s) :=
      ⟨-g s, eventually_map.mpr (Filter.Eventually.of_forall hs)⟩
    have hmono : Monotone fun x : ℝ ↦ ENNReal.ofReal (x + g s) :=
      fun _ _ hxy ↦ ENNReal.ofReal_le_ofReal (add_le_add_left hxy (g s))
    have hcont : Continuous fun x : ℝ ↦ ENNReal.ofReal (x + g s) :=
      ENNReal.continuous_ofReal.comp (continuous_id.add continuous_const)
    have heq : ENNReal.ofReal (liminf (fun n ↦ f n s) atTop + g s) = H s :=
      hmono.map_liminf_of_continuousAt (fun n ↦ f n s) hcont.continuousAt hco hbdd
    have hle : -g s ≤ liminf (fun n ↦ f n s) atTop :=
      le_liminf_of_le hco (Filter.Eventually.of_forall hs)
    rw [← heq, ENNReal.toReal_ofReal (by linarith)]
  have hL_nonneg : 0 ≤ᵐ[μ] fun s ↦ liminf (fun n ↦ f n s) atTop + g s :=
    hae_eq.mono fun s hs ↦ show (0 : ℝ) ≤ liminf (fun n ↦ f n s) atTop + g s by
      dsimp only at hs; rw [hs]; exact ENNReal.toReal_nonneg
  have hsum_int : Integrable (fun s ↦ liminf (fun n ↦ f n s) atTop + g s) μ := by
    refine ⟨(hH_meas.ennreal_toReal.aestronglyMeasurable).congr hae_eq.symm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : (fun s ↦ ‖liminf (fun n ↦ f n s) atTop + g s‖ₑ) =ᵐ[μ] H := by
      filter_upwards [hae_eq, hH_ae_lt] with s hs hHfin
      rw [hs, ← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hHfin.ne]
    rw [lintegral_congr_ae henorm]
    exact hH_lt_top
  have hlim_int : Integrable (fun s ↦ liminf (fun n ↦ f n s) atTop) μ := by
    have hsub : (fun s ↦ liminf (fun n ↦ f n s) atTop) =
        fun s ↦ (liminf (fun n ↦ f n s) atTop + g s) - g s := by
      ext s; ring
    rw [hsub]
    exact hsum_int.sub hg
  refine ⟨hlim_int, ?_⟩
  have hfatou : ENNReal.ofReal (∫ s, (liminf (fun n ↦ f n s) atTop + g s) ∂μ) ≤
      ENNReal.ofReal (liminf I atTop + G) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum_int hL_nonneg]
    have hfatou' := extended_fatou_lintegral (fun n ↦ (hf n).aemeasurable) hg.aemeasurable hfg
    simp_rw [hlint_eq] at hfatou'
    rwa [hrhs] at hfatou'
  rw [integral_add hlim_int hg] at hfatou
  have hlim_ge : 0 ≤ liminf I atTop + G := by
    have : -G ≤ liminf I atTop := le_liminf_of_le hcobdd (Filter.Eventually.of_forall hIG)
    linarith
  have hineq := (ENNReal.ofReal_le_ofReal_iff hlim_ge).mp hfatou
  linarith

/-- Under the hypotheses of the extended Fatou's lemma with cobounded integrals, the pointwise
$\liminf_n f_n$ is automatically integrable. -/
theorem integrable_liminf_of_extended_fatou {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → ℝ} {g : S → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfg : ∀ n, ∀ᵐ s ∂μ, -g s ≤ f n s)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∫ s, f n s ∂μ)) :
    Integrable (fun s ↦ liminf (fun n ↦ f n s) atTop) μ :=
  (extended_fatou_core hf hg hfg hcobdd).1

/-- Extended Fatou's lemma for Bochner integrals of real-valued functions bounded below by an
integrable function $-g$. -/
theorem extended_fatou_integral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : ℕ → S → ℝ} {g : S → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hfg : ∀ n, ∀ᵐ s ∂μ, -g s ≤ f n s)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∫ s, f n s ∂μ)) :
    ∫ s, liminf (fun n ↦ f n s) atTop ∂μ ≤ liminf (fun n ↦ ∫ s, f n s ∂μ) atTop :=
  (extended_fatou_core hf hg hfg hcobdd).2

/-- Discrete extended Fatou's lemma for series over $\mathbb{N}$. -/
theorem extended_fatou_tsum {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ n, Summable (f n)) (hg : Summable g) (hfg : ∀ n i, -g i ≤ f n i)
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∑' i, f n i)) :
    Summable (fun i ↦ liminf (fun n ↦ f n i) atTop) ∧
      ∑' i, liminf (fun n ↦ f n i) atTop ≤ liminf (fun n ↦ ∑' i, f n i) atTop := by
  have hf_int : ∀ n, Integrable (f n) Measure.count := fun n ↦
    integrable_count_iff.mpr (hf n).norm
  have hg_int : Integrable g Measure.count := integrable_count_iff.mpr hg.norm
  have hfg_ae : ∀ n, ∀ᵐ i ∂Measure.count, -g i ≤ f n i := fun n ↦
    Filter.Eventually.of_forall (hfg n)
  have hint_eq : ∀ {h : ℕ → ℝ}, Integrable h Measure.count →
      ∫ i, h i ∂Measure.count = ∑' i, h i := by
    intro h hh
    rw [integral_countable hh]
    refine tsum_congr fun i ↦ ?_
    simp [measureReal_def]
  have hcobdd' : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∫ i, f n i ∂Measure.count) := by
    simpa only [hint_eq (hf_int _)] using hcobdd
  have hlim_int : Integrable (fun i ↦ liminf (fun n ↦ f n i) atTop) Measure.count :=
    integrable_liminf_of_extended_fatou hf_int hg_int hfg_ae hcobdd'
  have hineq := extended_fatou_integral hf_int hg_int hfg_ae hcobdd'
  rw [hint_eq hlim_int] at hineq
  simp_rw [hint_eq (hf_int _)] at hineq
  exact ⟨(integrable_count_iff.mp hlim_int).of_norm, hineq⟩

/-- Discrete extended Fatou's lemma specialized to pointwise convergent series over
$\mathbb{N}$. -/
theorem extended_fatou_tsum_of_tendsto {f : ℕ → ℕ → ℝ} {g L : ℕ → ℝ}
    (hf : ∀ n, Summable (f n)) (hg : Summable g) (hfg : ∀ n i, -g i ≤ f n i)
    (hL : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 (L i)))
    (hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∑' i, f n i)) :
    Summable L ∧ ∑' i, L i ≤ liminf (fun n ↦ ∑' i, f n i) atTop := by
  have h := extended_fatou_tsum hf hg hfg hcobdd
  have hEq : (fun i ↦ liminf (fun n ↦ f n i) atTop) = L := by
    ext i; exact (hL i).liminf_eq
  rwa [hEq] at h

/-! ### Weak convergence helpers and weak lower semi-continuity (Lemma 2.7 & Remark 2.8) -/

/-- Weak convergence in $\ell_2(\mathbb{N}, \mathbb{R})$ implies coordinatewise convergence. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) (i : ℕ) :
    Tendsto (fun n ↦ x n i) atTop (𝓝 (x₀ i)) := by
  have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) (innerSL ℝ (stdBasis i))
  simpa only [innerSL_apply_apply, inner_stdBasis_left] using h

/-- Every weakly convergent sequence in a real seminormed space is norm-bounded. -/
theorem exists_norm_le_of_tendsto_toWeakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u₀ : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖u n‖ ≤ B := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  exact ⟨max B 0, le_max_right _ _, fun n ↦ (hB (u n) ⟨n, rfl⟩).trans (le_max_left _ _)⟩

/-- Weak lower semi-continuity of the norm in any real inner product space. -/
theorem norm_le_liminf_of_tendsto_toWeakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ℕ → H} {u₀ : H}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀))) :
    ‖u₀‖ ≤ liminf (fun n ↦ ‖u n‖) atTop := by
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_tendsto_toWeakSpace hu
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖) :=
    ⟨B, eventually_map.mpr (Filter.Eventually.of_forall hB)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ norm_nonneg (u n))⟩
  have hco : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) := hbdd_le.isCoboundedUnder_ge
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    rw [norm_zero]
    exact le_liminf_of_le hco (Filter.Eventually.of_forall fun n ↦ norm_nonneg (u n))
  · have hpos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
    have hinner : Tendsto (fun n ↦ ⟪u₀, u n⟫) atTop (𝓝 (‖u₀‖ ^ 2)) := by
      have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu) (innerSL ℝ u₀)
      simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using h
    have hle : ‖u₀‖ ^ 2 ≤ liminf (fun n ↦ ‖u₀‖ * ‖u n‖) atTop := by
      rw [← hinner.liminf_eq]
      refine liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ real_inner_le_norm u₀ (u n))
        hinner.isBoundedUnder_ge ?_
      have hbdd_mul : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u₀‖ * ‖u n‖) :=
        ⟨‖u₀‖ * B, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (hB n) hpos.le)⟩
      exact hbdd_mul.isCoboundedUnder_ge
    have hmap : ‖u₀‖ * liminf (fun n ↦ ‖u n‖) atTop = liminf (fun n ↦ ‖u₀‖ * ‖u n‖) atTop := by
      have hmono : Monotone fun r : ℝ ↦ ‖u₀‖ * r := fun _ _ hr ↦
        mul_le_mul_of_nonneg_left hr hpos.le
      have hcont : Continuous fun r : ℝ ↦ ‖u₀‖ * r := continuous_const.mul continuous_id
      exact hmono.map_liminf_of_continuousAt (fun n ↦ ‖u n‖) hcont.continuousAt hco hbdd_ge
    rw [← hmap, sq] at hle
    exact le_of_mul_le_mul_left hle hpos

/-- Weak lower semi-continuity of the extended $\ell_1$-norm on
$\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem l1Norm_le_liminf_of_tendsto_toWeakSpace {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    l1Norm x₀ ≤ liminf (fun n ↦ l1Norm (x n)) atTop := by
  have hlim : ∀ i : ℕ, liminf (fun n ↦ ‖x n i‖ₑ) atTop = ‖x₀ i‖ₑ := fun i ↦
    ((continuous_eNorm.tendsto (x₀ i)).comp
      (tendsto_apply_of_tendsto_toWeakSpace hx i)).liminf_eq
  calc l1Norm x₀
      = ∫⁻ i : ℕ, ‖x₀ i‖ₑ ∂Measure.count := by rw [l1Norm_def, lintegral_count]
    _ = ∫⁻ i : ℕ, liminf (fun n ↦ ‖x n i‖ₑ) atTop ∂Measure.count := by simp_rw [hlim]
    _ ≤ liminf (fun n ↦ ∫⁻ i : ℕ, ‖x n i‖ₑ ∂Measure.count) atTop :=
        lintegral_liminf_le fun n ↦ measurable_of_countable _
    _ = liminf (fun n ↦ l1Norm (x n)) atTop := by
        simp_rw [lintegral_count, ← l1Norm_def]

/-- Uniform finite $\ell_1$-bound along a weakly convergent sequence with bounded
$\mathcal{R}_\eta$-values and for its weak limit. -/
private theorem exists_l1Norm_bound_of_weak_limit_regEta_le {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : ∀ n, regEta η (x n) ≤ ENNReal.ofReal M)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ n, (l1Norm (x n)).toReal ≤ K) ∧
      l1Norm x₀ ≠ ⊤ ∧ (l1Norm x₀).toReal ≤ K := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_tendsto_toWeakSpace hx
  let K : ℝ := Real.sqrt (max M 0 + B ^ 2)
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hK_n : ∀ n, (l1Norm (x n)).toReal ≤ K := fun n ↦ by
    have hsq : (l1Norm (x n)).toReal ^ 2 ≤ max M 0 + B ^ 2 := by
      have h1 := toReal_l1Norm_sq_le_add_of_regEta_le hη0 hη1 (hM n)
      have h2 : ‖x n‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB n) 2
      have h3 : η * ‖x n‖ ^ 2 ≤ 1 * B ^ 2 :=
        mul_le_mul hη1 h2 (sq_nonneg _) zero_le_one
      linarith
    have hKsq : K ^ 2 = max M 0 + B ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [ENNReal.toReal_nonneg (a := l1Norm (x n))]
  have hle_0 : l1Norm x₀ ≤ ENNReal.ofReal K := by
    refine (l1Norm_le_liminf_of_tendsto_toWeakSpace hx).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ENNReal.ofReal_toReal (l1Norm_ne_top_of_regEta_le (hM n))]
    exact ENNReal.ofReal_le_ofReal (hK_n n)
  have hx₀ : l1Norm x₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_0
  have hK_0 : (l1Norm x₀).toReal ≤ K := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_0
    rwa [ENNReal.toReal_ofReal hK0] at h
  exact ⟨K, hK0, hK_n, hx₀, hK_0⟩

/-- If $0 \le \eta \le 1$, $\mathcal{R}_\eta(x_n) \le M$ for all $n$, and
$x_n \rightharpoonup x_0$ weakly in $\ell_2$, then the weak limit satisfies
$\|x_0\|_{\ell_1} < \infty$. -/
theorem l1Norm_ne_top_of_weak_limit_regEta_le {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : ∀ n, regEta η (x n) ≤ ENNReal.ofReal M)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    l1Norm x₀ ≠ ⊤ :=
  let ⟨_, _, _, hx₀, _⟩ := exists_l1Norm_bound_of_weak_limit_regEta_le hη0 hη1 hM hx
  hx₀

/-- Real-valued weak lower semi-continuity of $\mathcal{R}_\eta$ for all $0 \le \eta \le 1$ on
sequences satisfying a uniform bound $\mathcal{R}_\eta(x_n) \le M$. -/
theorem toReal_regEta_weak_lsc {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : ∀ n, regEta η (x n) ≤ ENNReal.ofReal M)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    (regEta η x₀).toReal ≤ liminf (fun n ↦ (regEta η (x n)).toReal) atTop := by
  have hxn : ∀ n, l1Norm (x n) ≠ ⊤ := fun n ↦ l1Norm_ne_top_of_regEta_le (hM n)
  obtain ⟨K, -, hK_n, hx₀, hK_0⟩ := exists_l1Norm_bound_of_weak_limit_regEta_le hη0 hη1 hM hx
  let a : ℕ → ℝ := fun n ↦ (l1Norm (x n)).toReal
  let a₀ : ℝ := (l1Norm x₀).toReal
  let d : ℕ → ℕ → ℝ := fun n i ↦ (a n + a₀) - η * (|x n i| + |x₀ i|)
  let f : ℕ → ℕ → ℝ := fun n i ↦ d n i * (|x n i| - |x₀ i|)
  let g : ℕ → ℝ := fun i ↦ 2 * K * |x₀ i|
  have hsum_x₀ : Summable fun i : ℕ ↦ |x₀ i| := (l1Norm_ne_top_iff_summable x₀).mp hx₀
  have hsum_xn : ∀ n, Summable fun i : ℕ ↦ |x n i| := fun n ↦
    (l1Norm_ne_top_iff_summable (x n)).mp (hxn n)
  have hd_nonneg : ∀ n i, 0 ≤ d n i := fun n i ↦ by
    have h1 : |x n i| ≤ a n := abs_apply_le_toReal_l1Norm (hxn n) i
    have h2 : |x₀ i| ≤ a₀ := abs_apply_le_toReal_l1Norm hx₀ i
    have h3 : η * (|x n i| + |x₀ i|) ≤ 1 * (a n + a₀) :=
      mul_le_mul hη1 (add_le_add h1 h2) (by positivity) zero_le_one
    dsimp only [d]
    linarith
  have hd_le : ∀ n i, d n i ≤ 2 * K := fun n i ↦ by
    have h1 : 0 ≤ η * (|x n i| + |x₀ i|) := by positivity
    have h2 : a n ≤ K := hK_n n
    have h3 : a₀ ≤ K := hK_0
    dsimp only [d]
    linarith
  have hf_eq : ∀ n i,
      f n i = (a n + a₀) * (|x n i| - |x₀ i|) - η * ((x n i) ^ 2 - (x₀ i) ^ 2) := fun n i ↦ by
    dsimp only [f, d]
    have hsq1 : |x n i| ^ 2 = (x n i) ^ 2 := sq_abs (x n i)
    have hsq0 : |x₀ i| ^ 2 = (x₀ i) ^ 2 := sq_abs (x₀ i)
    nlinarith
  have hf_sum : ∀ n, Summable (f n) := fun n ↦ by
    have h1 : Summable fun i ↦ (a n + a₀) * (|x n i| - |x₀ i|) :=
      ((hsum_xn n).sub hsum_x₀).mul_left (a n + a₀)
    have h2 : Summable fun i ↦ η * ((x n i) ^ 2 - (x₀ i) ^ 2) :=
      ((summable_sq (x n)).sub (summable_sq x₀)).mul_left η
    simpa only [← hf_eq n] using h1.sub h2
  have hf_tsum : ∀ n, ∑' i, f n i = (regEta η (x n)).toReal - (regEta η x₀).toReal := fun n ↦ by
    have h1 : Summable fun i ↦ (a n + a₀) * (|x n i| - |x₀ i|) :=
      ((hsum_xn n).sub hsum_x₀).mul_left (a n + a₀)
    have h2 : Summable fun i ↦ η * ((x n i) ^ 2 - (x₀ i) ^ 2) :=
      ((summable_sq (x n)).sub (summable_sq x₀)).mul_left η
    calc ∑' i, f n i
        = ∑' i, ((a n + a₀) * (|x n i| - |x₀ i|) - η * ((x n i) ^ 2 - (x₀ i) ^ 2)) :=
          tsum_congr (hf_eq n)
      _ = (∑' i, (a n + a₀) * (|x n i| - |x₀ i|)) -
            ∑' i, η * ((x n i) ^ 2 - (x₀ i) ^ 2) := h1.tsum_sub h2
      _ = (a n + a₀) * (∑' i, (|x n i| - |x₀ i|)) -
            η * (∑' i, ((x n i) ^ 2 - (x₀ i) ^ 2)) := by rw [tsum_mul_left, tsum_mul_left]
      _ = (a n + a₀) * ((∑' i, |x n i|) - ∑' i, |x₀ i|) -
            η * ((∑' i, (x n i) ^ 2) - ∑' i, (x₀ i) ^ 2) := by
          rw [(hsum_xn n).tsum_sub hsum_x₀, (summable_sq (x n)).tsum_sub (summable_sq x₀)]
      _ = (a n + a₀) * (a n - a₀) - η * (‖x n‖ ^ 2 - ‖x₀‖ ^ 2) := by
          rw [← toReal_l1Norm_eq_tsum (x n), ← toReal_l1Norm_eq_tsum x₀,
            tsum_sq_eq_norm_sq (x n), tsum_sq_eq_norm_sq x₀]
      _ = (regEta η (x n)).toReal - (regEta η x₀).toReal := by
          rw [toReal_regEta hη0 hη1 (hxn n), toReal_regEta hη0 hη1 hx₀]
          ring
  have hg_sum : Summable g := hsum_x₀.mul_left (2 * K)
  have hfg : ∀ n i, -g i ≤ f n i := fun n i ↦ by
    dsimp only [f, g]
    have h1 : 0 ≤ d n i * |x n i| := mul_nonneg (hd_nonneg n i) (abs_nonneg _)
    have h2 : d n i * |x₀ i| ≤ 2 * K * |x₀ i| :=
      mul_le_mul_of_nonneg_right (hd_le n i) (abs_nonneg _)
    linarith
  have hpt : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 0) := fun i ↦ by
    have hdiff : Tendsto (fun n ↦ |x n i| - |x₀ i|) atTop (𝓝 0) := by
      have habs : Tendsto (fun n ↦ |x n i|) atTop (𝓝 |x₀ i|) :=
        (continuous_abs.tendsto (x₀ i)).comp (tendsto_apply_of_tendsto_toWeakSpace hx i)
      simpa only [sub_self] using habs.sub (tendsto_const_nhds (x := |x₀ i|))
    have hbound : Tendsto (fun n ↦ 2 * K * |(|x n i| - |x₀ i|)|) atTop (𝓝 0) := by
      have habs := (continuous_abs.tendsto (0 : ℝ)).comp hdiff
      simpa only [Function.comp_def, abs_zero, mul_zero] using habs.const_mul (2 * K)
    refine squeeze_zero_norm (fun n ↦ ?_) hbound
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd_nonneg n i)]
    exact mul_le_mul_of_nonneg_right (hd_le n i) (abs_nonneg _)
  have hreg_le : ∀ n, (regEta η (x n)).toReal ≤ max M 0 := fun n ↦ by
    have hM' : regEta η (x n) ≤ ENNReal.ofReal (max M 0) :=
      (hM n).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM'
    rwa [ENNReal.toReal_ofReal (le_max_right M 0)] at this
  have hbdd_reg_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (regEta η (x n)).toReal) :=
    ⟨max M 0, eventually_map.mpr (Filter.Eventually.of_forall hreg_le)⟩
  have hbdd_reg_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (regEta η (x n)).toReal) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
  have hcobdd_f : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∑' i, f n i) := by
    have hbdd_f : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∑' i, f n i) := by
      refine ⟨max M 0 - (regEta η x₀).toReal, eventually_map.mpr (Filter.Eventually.of_forall ?_)⟩
      intro n
      rw [hf_tsum n]
      exact sub_le_sub_right (hreg_le n) _
    exact hbdd_f.isCoboundedUnder_ge
  have hfatou := (extended_fatou_tsum_of_tendsto hf_sum hg_sum hfg hpt hcobdd_f).2
  simp_rw [tsum_zero, hf_tsum] at hfatou
  have hshift :
      liminf (fun n ↦ (regEta η (x n)).toReal - (regEta η x₀).toReal) atTop =
        liminf (fun n ↦ (regEta η (x n)).toReal) atTop - (regEta η x₀).toReal := by
    have hmono : Monotone fun r : ℝ ↦ r - (regEta η x₀).toReal :=
      fun _ _ hr ↦ sub_le_sub_right hr _
    have hcont : Continuous fun r : ℝ ↦ r - (regEta η x₀).toReal :=
      continuous_id.sub continuous_const
    exact (hmono.map_liminf_of_continuousAt (fun n ↦ (regEta η (x n)).toReal)
      hcont.continuousAt hbdd_reg_le.isCoboundedUnder_ge hbdd_reg_ge).symm
  rw [hshift] at hfatou
  linarith

/-- Weak lower semi-continuity of $\mathcal{R}_\eta$ in $[0, \infty]$ for all $0 \le \eta \le 1$
on sequences with $\mathcal{R}_\eta(x_n) \le M$. -/
theorem regEta_weak_lsc {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : ∀ n, regEta η (x n) ≤ ENNReal.ofReal M)
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    regEta η x₀ ≤ liminf (fun n ↦ regEta η (x n)) atTop := by
  have hx₀ : regEta η x₀ ≠ ⊤ :=
    (regEta_ne_top_iff η x₀).mpr (l1Norm_ne_top_of_weak_limit_regEta_le hη0 hη1 hM hx)
  have hxn : ∀ n, regEta η (x n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM n)
  have hreg_le : ∀ n, (regEta η (x n)).toReal ≤ max M 0 := fun n ↦ by
    have hM' : regEta η (x n) ≤ ENNReal.ofReal (max M 0) :=
      (hM n).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0))
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM'
    rwa [ENNReal.toReal_ofReal (le_max_right M 0)] at this
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (regEta η (x n)).toReal) :=
    ⟨max M 0, eventually_map.mpr (Filter.Eventually.of_forall hreg_le)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (regEta η (x n)).toReal) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
  have hreal := toReal_regEta_weak_lsc hη0 hη1 hM hx
  have hofReal_mono : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  calc regEta η x₀
      = ENNReal.ofReal (regEta η x₀).toReal := (ENNReal.ofReal_toReal hx₀).symm
    _ ≤ ENNReal.ofReal (liminf (fun n ↦ (regEta η (x n)).toReal) atTop) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = liminf (fun n ↦ ENNReal.ofReal (regEta η (x n)).toReal) atTop :=
        hofReal_mono.map_liminf_of_continuousAt
          (fun n ↦ (regEta η (x n)).toReal) ENNReal.continuous_ofReal.continuousAt
          hbdd_le.isCoboundedUnder_ge hbdd_ge
    _ = liminf (fun n ↦ regEta η (x n)) atTop := by
        simp_rw [ENNReal.ofReal_toReal (hxn _)]

/-- Unconditional weak lower semi-continuity of $\mathcal{R}_\eta$ in $[0, \infty]$ for all
$0 \le \eta \le 1$, without requiring an a priori upper bound $M$. -/
theorem regEta_weak_lsc_ennreal {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    regEta η x₀ ≤ liminf (fun n ↦ regEta η (x n)) atTop := by
  set L : ℝ≥0∞ := liminf (fun n ↦ regEta η (x n)) atTop
  by_cases hL : L = ⊤
  · rw [hL]; exact le_top
  · obtain ⟨φ, hφ_lim, hφ_top⟩ :=
      exists_seq_tendsto_liminf (f := atTop) (u := fun n ↦ regEta η (x n))
    have hlt : L < L + 1 := ENNReal.lt_add_right hL one_ne_zero
    have hev : ∀ᶠ k in atTop, regEta η (x (φ k)) < L + 1 :=
      hφ_lim.eventually (Iio_mem_nhds hlt)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let y : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ x (φ (k + N))
    have hshift : Tendsto (fun k : ℕ ↦ k + N) atTop atTop :=
      tendsto_add_atTop_nat N
    have hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (y k)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀)) :=
      hx.comp (hφ_top.comp hshift)
    have hL1_ne_top : L + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hL, ENNReal.one_ne_top⟩
    have hy_bdd : ∀ k, regEta η (y k) ≤ ENNReal.ofReal (L + 1).toReal := fun k ↦ by
      rw [ENNReal.ofReal_toReal hL1_ne_top]
      exact (hN (k + N) (Nat.le_add_left N k)).le
    have hy_lim : Tendsto (fun k ↦ regEta η (y k)) atTop (𝓝 L) :=
      hφ_lim.comp hshift
    calc regEta η x₀
        ≤ liminf (fun k ↦ regEta η (y k)) atTop := regEta_weak_lsc hη0 hη1 hy_bdd hy_weak
      _ = L := hy_lim.liminf_eq

/-- Weak lower semi-continuity of the boundary functional $\mathcal{R}_1(x) =
\|x\|_{\ell_1}^2 - \|x\|_{\ell_2}^2$ in $[0, \infty]$. -/
theorem regEta_one_weak_lsc {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    regEta 1 x₀ ≤ liminf (fun n ↦ regEta 1 (x n)) atTop :=
  regEta_weak_lsc_ennreal zero_le_one le_rfl hx

/-- Weak lower semi-continuity of the two-parameter penalty $\mathcal{R}_{\alpha,\beta}$ for all
$\alpha > 0$ and $0 \le \beta \le \alpha$. -/
theorem regAlphaBeta_weak_lsc {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀))) :
    regAlphaBeta α β x₀ ≤ liminf (fun n ↦ regAlphaBeta α β (x n)) atTop := by
  have hη0 : 0 ≤ β / α := div_nonneg hβ hα.le
  have hη1 : β / α ≤ 1 := (div_le_one hα).mpr hβα
  have hlsc := regEta_weak_lsc_ennreal hη0 hη1 hx
  calc regAlphaBeta α β x₀
      = ENNReal.ofReal α * regEta (β / α) x₀ := regAlphaBeta_eq_mul_regEta hα β x₀
    _ ≤ ENNReal.ofReal α * liminf (fun n ↦ regEta (β / α) (x n)) atTop := by
        gcongr
    _ = liminf (fun n ↦ ENNReal.ofReal α * regEta (β / α) (x n)) atTop := by
        have hmono : Monotone fun r : ℝ≥0∞ ↦ ENNReal.ofReal α * r :=
          fun _ _ hr ↦ by dsimp only; gcongr
        have hcont : Continuous fun r : ℝ≥0∞ ↦ ENNReal.ofReal α * r :=
          ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
        exact hmono.map_liminf_of_continuousAt (fun n ↦ regEta (β / α) (x n))
          hcont.continuousAt
    _ = liminf (fun n ↦ regAlphaBeta α β (x n)) atTop := by
        simp_rw [← regAlphaBeta_eq_mul_regEta hα β]

/-! ### Radon-Riesz Property and Failure at $\eta = 1$ (Lemma 2.9 & Remark 2.10) -/

/-- Classical Hilbert-space Radon-Riesz property: weak convergence together with norm convergence
implies strong convergence in any real inner product space. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ℕ → H} {u₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀)))
    (hnorm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u₀‖)) :
    Tendsto u atTop (𝓝 u₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinner : Tendsto (fun n ↦ ⟪u n, u₀⟫) atTop (𝓝 (‖u₀‖ ^ 2)) := by
    have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ u₀)
    have h' : Tendsto (fun n ↦ ⟪u₀, u n⟫) atTop (𝓝 (‖u₀‖ ^ 2)) := by
      simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using h
    simpa only [real_inner_comm] using h'
  have hsq : Tendsto (fun n ↦ ‖u n - u₀‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ‖u n‖ ^ 2 - 2 * ⟪u n, u₀⟫ + ‖u₀‖ ^ 2) atTop
        (𝓝 (‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2)) :=
      ((hnorm.pow 2).sub (hinner.const_mul 2)).add tendsto_const_nhds
    have hlim : ‖u₀‖ ^ 2 - 2 * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2 = 0 := by ring
    rw [hlim] at h1
    simpa only [norm_sub_sq_real] using h1
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Radon-Riesz property for $\mathcal{R}_\eta$ when $0 \le \eta < 1$: if
$\mathcal{R}_\eta(x_n) \le M$, $x_n \rightharpoonup x_0$ weakly in $\ell_2$, and
$\mathcal{R}_\eta(x_n) \to \mathcal{R}_\eta(x_0)$, then $x_n \to x_0$ strongly in $\ell_2$. -/
theorem radon_riesz_regEta {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : ∀ n, regEta η (x n) ≤ ENNReal.ofReal M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀)))
    (hreg : Tendsto (fun n ↦ regEta η (x n)) atTop (𝓝 (regEta η x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  have hx₀ : l1Norm x₀ ≠ ⊤ := l1Norm_ne_top_of_weak_limit_regEta_le hη0 hη1.le hM hw
  have hxn : ∀ n, l1Norm (x n) ≠ ⊤ := fun n ↦ l1Norm_ne_top_of_regEta_le (hM n)
  have hreg₀_fin : regEta η x₀ ≠ ⊤ := (regEta_ne_top_iff η x₀).mpr hx₀
  have hreg_real : Tendsto (fun n ↦ (regEta η (x n)).toReal) atTop (𝓝 (regEta η x₀).toReal) :=
    (ENNReal.continuousAt_toReal hreg₀_fin).tendsto.comp hreg
  have hdecomp : ∀ {z : lp (fun _ : ℕ ↦ ℝ) 2}, l1Norm z ≠ ⊤ →
      (regEta η z).toReal = (regEta 1 z).toReal + (1 - η) * ‖z‖ ^ 2 := by
    intro z hz
    rw [toReal_regEta hη0 hη1.le hz, toReal_regEta zero_le_one le_rfl hz]
    ring
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_tendsto_toWeakSpace hw
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖) :=
    ⟨B, eventually_map.mpr (Filter.Eventually.of_forall hB)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n‖) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ norm_nonneg (x n))⟩
  have hliminf : ‖x₀‖ ≤ liminf (fun n ↦ ‖x n‖) atTop :=
    norm_le_liminf_of_tendsto_toWeakSpace hw
  have hlimsup : limsup (fun n ↦ ‖x n‖) atTop ≤ ‖x₀‖ := by
    by_contra hlt
    push Not at hlt
    set c : ℝ := limsup (fun n ↦ ‖x n‖) atTop
    obtain ⟨φ, hφ_norm, hφ_top⟩ :=
      exists_seq_tendsto_limsup (f := atTop) (u := fun n ↦ ‖x n‖)
        hbdd_ge.isCoboundedUnder_le hbdd_le
    have hφ_weak : Tendsto (fun m ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x (φ m))) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀)) := hw.comp hφ_top
    have hφ_M1 : ∀ m, regEta 1 (x (φ m)) ≤ ENNReal.ofReal M := fun m ↦
      (regEta_antitone hη1.le (x (φ m))).trans (hM (φ m))
    have hφ_reg : Tendsto (fun m ↦ (regEta η (x (φ m))).toReal) atTop
        (𝓝 (regEta η x₀).toReal) := hreg_real.comp hφ_top
    have hφ_sq : Tendsto (fun m ↦ (1 - η) * ‖x (φ m)‖ ^ 2) atTop (𝓝 ((1 - η) * c ^ 2)) :=
      (hφ_norm.pow 2).const_mul (1 - η)
    have hφ_reg1 : Tendsto (fun m ↦ (regEta 1 (x (φ m))).toReal) atTop
        (𝓝 ((regEta η x₀).toReal - (1 - η) * c ^ 2)) := by
      have hsub := hφ_reg.sub hφ_sq
      have heq : (fun m ↦ (regEta η (x (φ m))).toReal - (1 - η) * ‖x (φ m)‖ ^ 2) =
          fun m ↦ (regEta 1 (x (φ m))).toReal := by
        ext m; linarith [hdecomp (hxn (φ m))]
      rwa [heq] at hsub
    have hlsc1 := toReal_regEta_weak_lsc zero_le_one le_rfl hφ_M1 hφ_weak
    rw [hφ_reg1.liminf_eq, hdecomp hx₀] at hlsc1
    have hpos : 0 < 1 - η := sub_pos.mpr hη1
    have hcsq : c ^ 2 ≤ ‖x₀‖ ^ 2 := by nlinarith
    have hnorm0 : 0 ≤ ‖x₀‖ := norm_nonneg x₀
    nlinarith
  have hnorm : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 ‖x₀‖) :=
    tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_le hbdd_ge
  exact tendsto_of_tendsto_toWeakSpace_of_tendsto_norm hw hnorm

/-- Radon-Riesz property for $\mathcal{R}_{\alpha,\beta}$ when $\alpha > \beta \ge 0$. -/
theorem radon_riesz_regAlphaBeta {α β M : ℝ} (hβ : 0 ≤ β) (hβα : β < α)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {x₀ : lp (fun _ : ℕ ↦ ℝ) 2}
    (hM : ∀ n, regAlphaBeta α β (x n) ≤ ENNReal.ofReal M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀)))
    (hreg : Tendsto (fun n ↦ regAlphaBeta α β (x n)) atTop (𝓝 (regAlphaBeta α β x₀))) :
    Tendsto x atTop (𝓝 x₀) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  have hα_pos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  have hinv_mul : ∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
      (ENNReal.ofReal α)⁻¹ * regAlphaBeta α β z = regEta (β / α) z := fun z ↦ by
    rw [regAlphaBeta_eq_mul_regEta hα β z, ← mul_assoc,
      ENNReal.inv_mul_cancel hα_pos ENNReal.ofReal_ne_top, one_mul]
  have hM' : ∀ n, regEta (β / α) (x n) ≤ ENNReal.ofReal (M / α) := fun n ↦ by
    rw [← hinv_mul (x n)]
    calc (ENNReal.ofReal α)⁻¹ * regAlphaBeta α β (x n)
        ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal M := by gcongr; exact hM n
      _ = ENNReal.ofReal (M / α) := by
          rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hα]
  have hreg' : Tendsto (fun n ↦ regEta (β / α) (x n)) atTop (𝓝 (regEta (β / α) x₀)) := by
    have h := ENNReal.Tendsto.const_mul hreg (Or.inr (ENNReal.inv_ne_top.mpr hα_pos))
    simpa only [hinv_mul] using h
  exact radon_riesz_regEta (div_nonneg hβ hα.le) ((div_lt_one hα).mpr hβα) hM' hw hreg'

/-- The sequence of standard basis vectors $e_n$ converges weakly to $0$ in
$\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem tendsto_stdBasis_toWeakSpace_zero :
    Tendsto (fun n : ℕ ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (stdBasis n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
    (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm f
  have hfeq : ∀ n : ℕ, f (stdBasis n) = y n := fun n ↦ by
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 2)
      (y := f) (x := stdBasis n)
    rw [← h, inner_stdBasis_right]
  simp_rw [hfeq, map_zero]
  have hsq : Tendsto (fun n : ℕ ↦ (y n) ^ 2) atTop (𝓝 0) :=
    (summable_sq y).tendsto_atTop_zero
  have habs : Tendsto (fun n : ℕ ↦ |y n|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

/-- Failure of the Radon-Riesz property at $\eta = 1$: the standard basis sequence $e_n$
converges weakly to $0$ and satisfies $\mathcal{R}_1(e_n) = 0 = \mathcal{R}_1(0)$, yet
$\|e_n - 0\|_{\ell_2} = 1$ for all $n$ so $e_n$ does not converge strongly to $0$. -/
theorem not_radon_riesz_regEta_one :
    ∃ (x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (x₀ : lp (fun _ : ℕ ↦ ℝ) 2),
      Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x₀)) ∧
      (∀ n, regEta 1 (x n) = 0) ∧
      regEta 1 x₀ = 0 ∧
      Tendsto (fun n ↦ regEta 1 (x n)) atTop (𝓝 (regEta 1 x₀)) ∧
      (∀ n, ‖x n - x₀‖ = 1) ∧
      ¬ Tendsto x atTop (𝓝 x₀) := by
  refine ⟨stdBasis, 0, tendsto_stdBasis_toWeakSpace_zero, regEta_one_stdBasis, regEta_zero 1,
    ?_, fun n ↦ by rw [sub_zero, norm_stdBasis], ?_⟩
  · simp_rw [regEta_one_stdBasis, regEta_zero]
    exact tendsto_const_nhds
  · intro hstrong
    have hnorm : Tendsto (fun n ↦ ‖stdBasis n‖) atTop (𝓝 ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) :=
      (continuous_norm.tendsto 0).comp hstrong
    simp_rw [norm_stdBasis, norm_zero] at hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end Papers.arxiv_2506_11372
