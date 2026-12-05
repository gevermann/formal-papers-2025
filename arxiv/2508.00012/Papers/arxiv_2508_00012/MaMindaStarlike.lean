module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00012.Janowski
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Bohr Inequalities for Ma–Minda Starlike Subordination (`arXiv:2508.00012`)

Formalization of the Ma–Minda starlike background lemmas and Bohr-radius results from Section 3 of
Ahamed–Rahman (`arXiv:2508.00012`, `Aha-Rah-P3-21-07-2025.tex`, lines 519–568 and 716–850),
inside `namespace Papers.arxiv_2508_00012` under standard Lean axioms:

- **Section 3 background lemmas**: `lemma_3_1_starlike` (existence, ODE, uniqueness, real Taylor
  coefficients of `maMindaStarlikeExtremal Φ`), `bohrTailSum_one_maMindaStarlikeExtremal_eq_add`,
  `bohrTailSum_one_maMindaStarlikeExtremal_eq_re_of_nonneg`, `lemma_3_3`, and `lemma_3_4`.
- **Theorem 3.2 & Problem 3.2**: `maMindaStarlikeBohrFn`,
  `maMindaStarlikeBohrRadius`, `not_tendsto_maMindaStarlikeBohrFn_zero` (Case I never occurs),
  `theorem_3_2`, `theorem_3_2_dichotomy`, `theorem_3_2_sharp`, `remark_L809` ($K = 1$), and
  `problem_3_2_resolution`.
- **Corollary 3.1**: `janowskiStarlikeBohrFn`,
  `janowskiStarlikeBohrRadius`, `corollary_3_1_starlike`, `corollary_3_1_starlike_dichotomy`,
  `corollary_3_1_starlike_sharp`, and `remark_L759` ($K = 1$, $f = h$, $g = 0$).
- **Corollary 3.2**: `orderAlphaStarlikeBohrFn`,
  `orderAlphaStarlikeBohrRadius`, `corollary_3_2_starlike`, `corollary_3_2_starlike_sharp`,
  `remark_L784_threshold` ($\alpha \le \frac{1}{2}\log_3(3 + 3k)$ threshold), `remark_L786`, and
  `remark_L789` ($K = 1$, $\alpha \in [0, 1/2]$).
- **Corollary 3.3**: `starlikeBohrRadius`, `corollary_3_3_starlike`,
  `corollary_3_3_maMinda`, `corollary_3_3_starlike_sharp` (via `koebeFun`), and `remark_L806`.

## Source notes

In `\label{thm-3.2}` (L723) and `\label{Cor-3.1}` (L752), Case I
($\lim_{r \to 1^-} Q_{k,\phi}(r) = 0$) never occurs for any Ma–Minda function
(`not_tendsto_maMindaStarlikeBohrFn_zero`). Moreover, `theorem_3_2_sharp` and
`corollary_3_1_starlike_sharp` hold without assuming nonnegativity of the Taylor coefficients of
$h_\phi$ because `bohrTailSum` sums coefficient norms `‖d_n‖` (while
`bohrTailSum_one_maMindaStarlikeExtremal_eq_re_of_nonneg` recovers $\hat{h}_\phi = h_\phi$ when
$d_n \ge 0$).
-/

public section

open Complex Filter Metric Set Topology
open PaperLib.Complex (IsStarlikeUnivalent)

namespace Papers.arxiv_2508_00012

/-! ### Private helpers -/

private lemma ofReal_mem_ball_ms {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact hx

private lemma bohrTailSum_congr_eqOn {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (N : ℕ) (r : ℝ) :
    bohrTailSum f₁ N r = bohrTailSum f₂ N r := by
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ :=
    heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  simp only [bohrTailSum_apply, taylorCoeffZero_def, hev.iteratedDeriv_eq]

private lemma harmonicBohrSum_congr_eqOn {f₁ f₂ g₁ g₂ : ℂ → ℂ}
    (hf : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (hg : Set.EqOn g₁ g₂ (Metric.ball 0 1)) (r : ℝ) :
    harmonicBohrSum f₁ g₁ r = harmonicBohrSum f₂ g₂ r := by
  rw [harmonicBohrSum_apply, harmonicBohrSum_apply,
    bohrTailSum_congr_eqOn hf 1 r, bohrTailSum_congr_eqOn hg 1 r]

private lemma harmonicBohrSum_eq_mul_bohrTailSum {K : ℝ} (hK : 1 ≤ K) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {lam : ℂ} (hlam : ‖lam‖ = 1) (r : ℝ) :
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    harmonicBohrSum h g r = (2 * K / (K + 1)) * bohrTailSum h 1 r := by
  intro g
  have hk_nn : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hc_norm : ‖(((K - 1) / (K + 1) : ℝ) : ℂ) * lam‖ = (K - 1) / (K + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk_nn, hlam, mul_one]
  have hg_sum : bohrTailSum g 1 r = ((K - 1) / (K + 1)) * bohrTailSum h 1 r := by
    have hmul := bohrTailSum_const_mul (c := (((K - 1) / (K + 1) : ℝ) : ℂ) * lam)
      one_pos hh 1 r
    simpa only [g, mul_assoc, hc_norm] using hmul
  have hcoeff : 1 + (K - 1) / (K + 1) = 2 * K / (K + 1) := by
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]; ring
  rw [harmonicBohrSum_apply, hg_sum, ← hcoeff]; ring

private lemma isQuasiconformalHarmonicOn_zero_conj {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1)) :
    IsQuasiconformalHarmonicOn 1 (fun z ↦ h z + starRingEnd ℂ (0 : ℂ)) (Metric.ball 0 1)
      ((fun z ↦ h z + starRingEnd ℂ (0 : ℂ)) '' Metric.ball 0 1) := by
  have hqc := isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh hinj le_rfl (lam := 1)
    norm_one
  have heq : (fun z ↦ h z + starRingEnd ℂ (((((1 - 1) / (1 + 1) : ℝ) : ℂ) * 1) * h z)) =
      fun z ↦ h z + starRingEnd ℂ (0 : ℂ) := by
    ext z; simp only [sub_self, zero_div, ofReal_zero, zero_mul]
  rwa [heq] at hqc

/-! ### Section 3 Background Lemmas (`lem-3.1`, `lem-3.3`, `lem-3.4`) -/

section BackgroundLemmas

/-- **Lemma 3.1 (Starlike extremal $h_\Phi$)**: for every Ma–Minda function `Φ`,
`h_Φ := maMindaStarlikeExtremal Φ` is the unique normalized schlicht function on
`Metric.ball (0 : ℂ) 1` solving $z h_\Phi'(z) / h_\Phi(z) = \Phi(z)$ (`logDerivNormalized`),
belongs to `IsMaMindaStarlike Φ`, and has real Taylor coefficients (`im = 0`) with
`a_0 = 0`, `a_1 = 1`. -/
theorem lemma_3_1_starlike {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    IsSchlicht (maMindaStarlikeExtremal Φ) ∧
      IsMaMindaStarlike Φ (maMindaStarlikeExtremal Φ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (maMindaStarlikeExtremal Φ) z = Φ z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        z * deriv (maMindaStarlikeExtremal Φ) z / maMindaStarlikeExtremal Φ z = Φ z) ∧
      (∀ h : ℂ → ℂ, IsSchlicht h →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → z * deriv h z / h z = Φ z) →
        Set.EqOn h (maMindaStarlikeExtremal Φ) (Metric.ball 0 1)) ∧
      (∀ n : ℕ, (taylorCoeffZero (maMindaStarlikeExtremal Φ) n).im = 0) ∧
      taylorCoeffZero (maMindaStarlikeExtremal Φ) 0 = 0 ∧
      taylorCoeffZero (maMindaStarlikeExtremal Φ) 1 = 1 := by
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  refine ⟨hS, hΦ.isMaMindaStarlike_maMindaStarlikeExtremal,
    fun z hz ↦ hΦ.logDerivNormalized_maMindaStarlikeExtremal hz,
    fun z hz hz0 ↦ ?_, fun h hh hode ↦ ?_,
    hΦ.taylorCoeffZero_maMindaStarlikeExtremal_im_eq_zero,
    by rw [taylorCoeffZero_zero, maMindaStarlikeExtremal_zero],
    by rw [taylorCoeffZero_one, hS.deriv_zero]⟩
  · rw [← hS.logDerivNormalized_eq_mul_deriv_div hz hz0]
    exact hΦ.logDerivNormalized_maMindaStarlikeExtremal hz
  · refine hΦ.eqOn_maMindaStarlikeExtremal_of_logDerivNormalized_eq hh.isNormalizedAnalytic
      (fun z hz ↦ hh.dslope_ne_zero hz) fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0; rw [logDerivNormalized_zero, hΦ.map_zero]
    · rw [hh.logDerivNormalized_eq_mul_deriv_div hz hz0]; exact hode z hz hz0

/-- Series identity $\hat{h}_\Phi(r) = r + \sum_{n=0}^\infty |d_{n+2}| r^{n+2}$ on `[0, 1)`
matching equations (3.1)–(3.2). -/
theorem bohrTailSum_one_maMindaStarlikeExtremal_eq_add {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaStarlikeExtremal Φ) 1 r =
      r + ∑' n : ℕ, ‖taylorCoeffZero (maMindaStarlikeExtremal Φ) (n + 2)‖ * r ^ (n + 2) := by
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  have hs := summable_bohrTailSum_of_ball hS.differentiableOn 1 hr.1 hr.2
  rw [bohrTailSum_apply, hs.tsum_eq_zero_add]
  have h1 : ‖taylorCoeffZero (maMindaStarlikeExtremal Φ) (0 + 1)‖ * r ^ (0 + 1) = r := by
    rw [zero_add, taylorCoeffZero_one, hS.deriv_zero, norm_one, one_mul, pow_one]
  rw [h1]

/-- When all Taylor coefficients of `maMindaStarlikeExtremal Φ` are nonnegative,
`bohrTailSum (maMindaStarlikeExtremal Φ) 1 r = (maMindaStarlikeExtremal Φ r).re` on `[0, 1)`. -/
theorem bohrTailSum_one_maMindaStarlikeExtremal_eq_re_of_nonneg {Φ : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ)
    (hnn : ∀ n : ℕ, 1 ≤ n → 0 ≤ (taylorCoeffZero (maMindaStarlikeExtremal Φ) n).re)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bohrTailSum (maMindaStarlikeExtremal Φ) 1 r = (maMindaStarlikeExtremal Φ r).re := by
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  have hfull := hasSum_taylorCoeffZero_mul_pow hS.differentiableOn
    (ofReal_mem_ball_ms ⟨by linarith [hr.1], hr.2⟩)
  have hshift : HasSum (fun n : ℕ ↦ taylorCoeffZero (maMindaStarlikeExtremal Φ) (n + 1) *
      (r : ℂ) ^ (n + 1)) (maMindaStarlikeExtremal Φ r) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
      taylorCoeffZero (maMindaStarlikeExtremal Φ) n * (r : ℂ) ^ n) 1).mpr hfull
    simpa [Finset.sum_range_one, taylorCoeffZero_zero, maMindaStarlikeExtremal_zero] using h1
  have hnorm : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero (maMindaStarlikeExtremal Φ) (n + 1)‖ *
      r ^ (n + 1)) (maMindaStarlikeExtremal Φ r).re := by
    refine (Complex.reCLM.hasSum hshift).congr_fun fun n ↦ ?_
    have hc : taylorCoeffZero (maMindaStarlikeExtremal Φ) (n + 1) =
        ((taylorCoeffZero (maMindaStarlikeExtremal Φ) (n + 1)).re : ℂ) :=
      Complex.ext rfl (hΦ.taylorCoeffZero_maMindaStarlikeExtremal_im_eq_zero (n + 1))
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (hnn (n + 1) (Nat.succ_pos n)),
      Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [bohrTailSum_apply, hnorm.tsum_eq]

/-- **Lemma 3.3 (Ma–Minda starlike subordination, growth, and rotation rigidity)**: for every
`f ∈ IsMaMindaStarlike Φ`, `dslope f 0` is subordinate to `dslope (maMindaStarlikeExtremal Φ) 0`,
`-h_Φ(-r) ≤ ‖f z‖ ≤ h_Φ(r)` on `‖z‖ = r ∈ (0, 1)`, and equality holds at some nonzero
`z ∈ Metric.ball 0 1` iff `f` is a rotation of `maMindaStarlikeExtremal Φ`. -/
theorem lemma_3_3 {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) (hf : IsMaMindaStarlike Φ f) :
    IsSubordinate (dslope f 0) (dslope (maMindaStarlikeExtremal Φ) 0) ∧
      (∀ {r : ℝ} {z : ℂ}, r ∈ Set.Ioo (0 : ℝ) 1 → ‖z‖ = r →
        -(maMindaStarlikeExtremal Φ (-r)).re ≤ ‖f z‖ ∧
          ‖f z‖ ≤ (maMindaStarlikeExtremal Φ r).re) ∧
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        ‖f z‖ = -(maMindaStarlikeExtremal Φ (-‖z‖)).re ∨
          ‖f z‖ = (maMindaStarlikeExtremal Φ ‖z‖).re) ↔
        ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
          maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1)) :=
  ⟨hf.dslope_isSubordinate_dslope_maMindaStarlikeExtremal hΦ,
    fun hr hz ↦ hf.norm_bounds hΦ hr.2 hz, hf.norm_eq_iff_rotation hΦ⟩

/-- **Lemma 3.4 (Ma–Minda starlike distortion and rotation rigidity)**: under the circle-extremal
condition `min_{|w|=r} |Φ w| = Φ(-r)` and `max_{|w|=r} |Φ w| = Φ(r)`, every
`f ∈ IsMaMindaStarlike Φ` satisfies `h_Φ'(-r) ≤ ‖deriv f z‖ ≤ h_Φ'(r)` on `‖z‖ = r ∈ (0, 1)`,
with equality at a nonzero point iff `f` is a rotation of `maMindaStarlikeExtremal Φ`. -/
theorem lemma_3_4 {Φ f : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ)
    (hΦ_ext : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = r →
      ‖Φ (-r)‖ ≤ ‖Φ w‖ ∧ ‖Φ w‖ ≤ ‖Φ r‖)
    (hf : IsMaMindaStarlike Φ f) :
    (∀ {r : ℝ} {z : ℂ}, r ∈ Set.Ioo (0 : ℝ) 1 → ‖z‖ = r →
      (deriv (maMindaStarlikeExtremal Φ) (-r)).re ≤ ‖deriv f z‖ ∧
        ‖deriv f z‖ ≤ (deriv (maMindaStarlikeExtremal Φ) r).re) ∧
      ((∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        ‖deriv f z‖ = (deriv (maMindaStarlikeExtremal Φ) (-‖z‖)).re ∨
          ‖deriv f z‖ = (deriv (maMindaStarlikeExtremal Φ) ‖z‖).re) ↔
        ∃ θ : ℝ, Set.EqOn f (fun w ↦ Complex.exp (-(θ : ℂ) * I) *
          maMindaStarlikeExtremal Φ (Complex.exp ((θ : ℂ) * I) * w)) (Metric.ball 0 1)) :=
  ⟨fun hr hz ↦ hf.norm_deriv_bounds hΦ hΦ_ext hr.2 hz,
    hf.norm_deriv_eq_iff_rotation hΦ hΦ_ext⟩

end BackgroundLemmas

/-! ### Theorem 3.2: Ma–Minda Starlike Harmonic Bohr Inequality -/

section Theorem3_2

/-- The Ma–Minda starlike Bohr equation function
$Q_{k,\Phi}(r) = \frac{2K}{K+1} \hat{h}_\Phi(r) + h_\Phi(-1)$ from Theorem 3.2. -/
noncomputable def maMindaStarlikeBohrFn (K : ℝ) (Φ : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * K / (K + 1)) * bohrTailSum (maMindaStarlikeExtremal Φ) 1 r -
    negOneExtremalLimit (maMindaStarlikeExtremal Φ)

/-- Explicit formula for `maMindaStarlikeBohrFn`. -/
theorem maMindaStarlikeBohrFn_def (K : ℝ) (Φ : ℂ → ℂ) :
    maMindaStarlikeBohrFn K Φ = fun r ↦
      (2 * K / (K + 1)) * bohrTailSum (maMindaStarlikeExtremal Φ) 1 r -
        negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by rfl

/-- Pointwise evaluation formula for `maMindaStarlikeBohrFn`. -/
@[simp]
theorem maMindaStarlikeBohrFn_apply (K : ℝ) (Φ : ℂ → ℂ) (r : ℝ) :
    maMindaStarlikeBohrFn K Φ r =
      (2 * K / (K + 1)) * bohrTailSum (maMindaStarlikeExtremal Φ) 1 r -
        negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by rfl

private lemma existsUnique_maMindaStarlikeBohrFn_root {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ maMindaStarlikeBohrFn K Φ r = 0 := by
  let L : ℝ := negOneExtremalLimit (maMindaStarlikeExtremal Φ)
  have hL_bd := hΦ.negOneExtremalLimit_maMindaStarlikeExtremal_bounds
  let c : ℝ := ((K + 1) / (2 * K)) * L
  have hc_ratio_le : (K + 1) / (2 * K) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hc0 : 0 < c := mul_pos (div_pos (by linarith) (by linarith)) hL_bd.1
  have hc1 : c ≤ 1 :=
    (mul_le_mul hc_ratio_le hL_bd.2.1 hL_bd.1.le zero_le_one).trans_eq (one_mul 1)
  have heq_iff : ∀ r : ℝ,
      maMindaStarlikeBohrFn K Φ r = 0 ↔ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r = c := by
    intro r
    rw [maMindaStarlikeBohrFn_apply, sub_eq_zero]
    have hK1 : K + 1 ≠ 0 := by linarith
    have hK0 : 2 * K ≠ 0 := by linarith
    constructor
    · intro h
      have h1 := congrArg (· * ((K + 1) / (2 * K))) h
      dsimp only [c, L] at h1 ⊢
      field_simp [hK1, hK0] at h1 ⊢; linarith
    · intro h; rw [h]; dsimp only [c, L]; field_simp [hK1, hK0]
  obtain ⟨r, hr, hu⟩ := hΦ.existsUnique_bohrTailSum_maMindaStarlikeExtremal_eq hc0 hc1
  exact ⟨r, ⟨hr.1, (heq_iff r).mpr hr.2⟩,
    fun r' hr' ↦ hu r' ⟨hr'.1, (heq_iff r').mp hr'.2⟩⟩

/-- Sharp Ma–Minda starlike Bohr radius $r^*_{k,\Phi} \in (0, 1)$ from Theorem 3.2
(`0` outside `1 ≤ K ∧ IsMaMindaFunction Φ`). -/
noncomputable def maMindaStarlikeBohrRadius (K : ℝ) (Φ : ℂ → ℂ) : ℝ := by
  classical
  exact if h : 1 ≤ K ∧ IsMaMindaFunction Φ then
    Classical.choose (existsUnique_maMindaStarlikeBohrFn_root h.1 h.2)
  else 0

/-- Specification of `maMindaStarlikeBohrRadius K Φ` for `1 ≤ K` and `IsMaMindaFunction Φ`. -/
theorem maMindaStarlikeBohrRadius_spec {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) :
    maMindaStarlikeBohrRadius K Φ ∈ Set.Ioo (0 : ℝ) 1 ∧
      maMindaStarlikeBohrFn K Φ (maMindaStarlikeBohrRadius K Φ) = 0 := by
  have hspec := (Classical.choose_spec (existsUnique_maMindaStarlikeBohrFn_root hK hΦ)).1
  have heq : maMindaStarlikeBohrRadius K Φ =
      Classical.choose (existsUnique_maMindaStarlikeBohrFn_root hK hΦ) := by
    rw [maMindaStarlikeBohrRadius]; exact dite_eq_left ⟨hK, hΦ⟩
  rwa [heq]

/-- Uniqueness of the root in `(0, 1)` for `maMindaStarlikeBohrFn K Φ`. -/
theorem maMindaStarlikeBohrRadius_unique {K r : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : maMindaStarlikeBohrFn K Φ r = 0) :
    r = maMindaStarlikeBohrRadius K Φ := by
  have hu := (Classical.choose_spec (existsUnique_maMindaStarlikeBohrFn_root hK hΦ)).2
  have heq : maMindaStarlikeBohrRadius K Φ =
      Classical.choose (existsUnique_maMindaStarlikeBohrFn_root hK hΦ) := by
    rw [maMindaStarlikeBohrRadius]; exact dite_eq_left ⟨hK, hΦ⟩
  rw [heq]; exact hu r ⟨hr, hroot⟩

/-- Strict monotonicity of `maMindaStarlikeBohrFn K Φ` on `[0, 1)`. -/
theorem strictMonoOn_maMindaStarlikeBohrFn {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) :
    StrictMonoOn (maMindaStarlikeBohrFn K Φ) (Set.Ico (0 : ℝ) 1) := by
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  have hmono := strictMonoOn_bohrTailSum_one hS.differentiableOn
    ⟨1, le_rfl, by rw [taylorCoeffZero_one, hS.deriv_zero]; exact one_ne_zero⟩
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [maMindaStarlikeBohrFn_apply]
  exact sub_lt_sub_right
    (mul_lt_mul_of_pos_left (hmono hr₁ hr₂ hlt) (div_pos (by linarith) (by linarith))) _

/-- Monotonicity equivalence on `[0, 1)`:
`maMindaStarlikeBohrFn K Φ r ≤ 0 ↔ r ≤ maMindaStarlikeBohrRadius K Φ`. -/
theorem maMindaStarlikeBohrFn_le_zero_iff {K r : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    maMindaStarlikeBohrFn K Φ r ≤ 0 ↔ r ≤ maMindaStarlikeBohrRadius K Φ := by
  obtain ⟨hmem, hroot⟩ := maMindaStarlikeBohrRadius_spec hK hΦ
  have hmono := strictMonoOn_maMindaStarlikeBohrFn hK hΦ
  refine ⟨fun hle ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · push Not at hgt; linarith [hmono ⟨hmem.1.le, hmem.2⟩ hr hgt]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hroot.le
    · exact (hmono hr ⟨hmem.1.le, hmem.2⟩ hlt).le.trans hroot.le

/-- Strict inequality equivalence on `[0, 1)`:
`0 < maMindaStarlikeBohrFn K Φ r ↔ maMindaStarlikeBohrRadius K Φ < r`. -/
theorem maMindaStarlikeBohrFn_pos_iff {K r : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < maMindaStarlikeBohrFn K Φ r ↔ maMindaStarlikeBohrRadius K Φ < r := by
  rw [← not_le, maMindaStarlikeBohrFn_le_zero_iff hK hΦ hr, not_le]

/-- Case I of Theorem 3.2 never occurs: `maMindaStarlikeBohrFn K Φ` cannot converge to `0` as
`r → 1⁻`, because it vanishes at `maMindaStarlikeBohrRadius K Φ ∈ (0, 1)` and is strictly
increasing on `[0, 1)`. -/
theorem not_tendsto_maMindaStarlikeBohrFn_zero {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) :
    ¬ Tendsto (maMindaStarlikeBohrFn K Φ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  intro ht
  obtain ⟨hmem, _⟩ := maMindaStarlikeBohrRadius_spec hK hΦ
  let r₁ : ℝ := (maMindaStarlikeBohrRadius K Φ + 1) / 2
  have hr₁_mem : r₁ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by dsimp [r₁]; linarith [hmem.1], by dsimp [r₁]; linarith [hmem.2]⟩
  have hpos : 0 < maMindaStarlikeBohrFn K Φ r₁ :=
    (maMindaStarlikeBohrFn_pos_iff hK hΦ hr₁_mem).mpr (by dsimp [r₁]; linarith [hmem.2])
  have hmono := strictMonoOn_maMindaStarlikeBohrFn hK hΦ
  have hle : maMindaStarlikeBohrFn K Φ r₁ ≤ 0 :=
    ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsLT hr₁_mem.2) fun r hr ↦
      (hmono hr₁_mem ⟨hr₁_mem.1.trans hr.1.le, hr.2⟩ hr.1).le)
  linarith

/-- **Theorem 3.2 (`\label{thm-3.2,eq-3.7}`, unconditional bound)**: for a sense-preserving
$K$-quasiregular harmonic mapping $F = f + \overline{g}$ on `Metric.ball 0 1` with `f ≺ h`
and `h ∈ IsMaMindaStarlike Φ`, `harmonicBohrSum f g r ≤ infDist (h 0) (frontier (h '' ball 0 1))`
for all `r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaStarlikeBohrRadius K Φ))`. -/
theorem theorem_3_2 {K r : ℝ} {Φ f g h : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hh_star : IsMaMindaStarlike Φ h)
    (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaStarlikeBohrRadius K Φ))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hF).1
  have hr13 : r ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hrad := (maMindaStarlikeBohrRadius_spec hK hΦ).1
  have hr1 : r < 1 := (hr.2.trans (min_le_right _ _)).trans_lt hrad.2
  have hhar := harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hF hf_diff hg_diff
    hr.1 (by linarith [hr13.2])
  have hsub_tail := hsub.bohrTailSum_one_le hf_diff hh_star.isNormalizedAnalytic.differentiableOn
    hr13
  have hmaj_tail := hh_star.bohrTailSum_one_le_maMindaStarlikeExtremal hΦ hr13
  have h2K_nn : 0 ≤ 2 * K / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hfn_le : maMindaStarlikeBohrFn K Φ r ≤ 0 :=
    (maMindaStarlikeBohrFn_le_zero_iff hK hΦ ⟨hr.1, hr1⟩).mpr (hr.2.trans (min_le_right _ _))
  rw [maMindaStarlikeBohrFn_apply] at hfn_le
  calc harmonicBohrSum f g r
      ≤ (2 * K / (K + 1)) * bohrTailSum f 1 r := hhar
    _ ≤ (2 * K / (K + 1)) * bohrTailSum h 1 r := mul_le_mul_of_nonneg_left hsub_tail h2K_nn
    _ ≤ (2 * K / (K + 1)) * bohrTailSum (maMindaStarlikeExtremal Φ) 1 r :=
        mul_le_mul_of_nonneg_left hmaj_tail h2K_nn
    _ ≤ negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by linarith
    _ ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
        hh_star.negOneExtremalLimit_le_infDist_frontier hΦ

/-- Literal Case I / Case II dichotomy wrapper for **Theorem 3.2**. -/
theorem theorem_3_2_dichotomy {K : ℝ} {Φ f g h : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hh_star : IsMaMindaStarlike Φ h)
    (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    (Tendsto (maMindaStarlikeBohrFn K Φ) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
    (¬ Tendsto (maMindaStarlikeBohrFn K Φ) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaStarlikeBohrRadius K Φ)),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hF).1
  exact ⟨fun htend ↦ absurd htend (not_tendsto_maMindaStarlikeBohrFn_zero hK hΦ),
    fun _ _ hr ↦ theorem_3_2 hΦ hh_star hsub hf_diff hg_diff hF hr⟩

/-- **Theorem 3.2 (sharpness)**: when `maMindaStarlikeBohrRadius K Φ ≤ 1 / 3`, the radius
`min (1 / 3) (maMindaStarlikeBohrRadius K Φ)` is sharp on `h = f = maMindaStarlikeExtremal Φ`
and `g z = k * lam * h z` (`k = (K - 1) / (K + 1)`, `‖lam‖ = 1`). -/
theorem theorem_3_2_sharp {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K) (hΦ : IsMaMindaFunction Φ)
    (hr3 : maMindaStarlikeBohrRadius K Φ ≤ 1 / 3) {lam : ℂ} (hlam : ‖lam‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (min (1 / 3) (maMindaStarlikeBohrRadius K Φ)) 1) :
    let h : ℂ → ℂ := maMindaStarlikeExtremal Φ
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    IsMaMindaStarlike Φ h ∧ IsSubordinate h h ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      g 0 = 0 ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r := by
  dsimp only
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  refine ⟨hΦ.isMaMindaStarlike_maMindaStarlikeExtremal, IsSubordinate.refl _, hS.differentiableOn,
    (differentiableOn_const _).mul hS.differentiableOn,
    by rw [maMindaStarlikeExtremal_zero, mul_zero],
    isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hS.differentiableOn hS.injOn hK hlam, ?_⟩
  rw [min_eq_right hr3] at hr
  have hrad := (maMindaStarlikeBohrRadius_spec hK hΦ).1
  have hpos := (maMindaStarlikeBohrFn_pos_iff hK hΦ ⟨(hrad.1.trans hr.1).le, hr.2⟩).mpr hr.1
  rw [maMindaStarlikeBohrFn_apply] at hpos
  rw [hΦ.infDist_frontier_maMindaStarlikeExtremal,
    harmonicBohrSum_eq_mul_bohrTailSum hK hS.differentiableOn hlam r]
  linarith

private lemma sharp_of_eqOn_maMindaStarlikeExtremal {K r : ℝ} (hK : 1 ≤ K) {Φ h : ℂ → ℂ}
    (hΦ : IsMaMindaFunction Φ) (hr3 : maMindaStarlikeBohrRadius K Φ ≤ 1 / 3)
    {lam : ℂ} (hlam : ‖lam‖ = 1)
    (hr : r ∈ Set.Ioo (min (1 / 3) (maMindaStarlikeBohrRadius K Φ)) 1)
    (heq : Set.EqOn (maMindaStarlikeExtremal Φ) h (Metric.ball 0 1)) :
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    IsMaMindaStarlike Φ h ∧ IsSubordinate h h ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      g 0 = 0 ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r := by
  dsimp only
  obtain ⟨hh0_star, _, hh0_diff, _, _, _, hgt⟩ := theorem_3_2_sharp hK hΦ hr3 hlam hr
  have hh_star : IsMaMindaStarlike Φ h := hh0_star.congr heq
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := hh0_diff.congr heq.symm
  have hh_S : IsSchlicht h := hh_star.isSchlicht hΦ.isNormalizedCaratheodory
  have hqc := isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hh_diff hh_S.injOn hK hlam
  have h0 : maMindaStarlikeExtremal Φ 0 = h 0 := heq (mem_ball_self one_pos)
  have hg_eq : Set.EqOn (fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam *
      maMindaStarlikeExtremal Φ z)
      (fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z) (Metric.ball 0 1) :=
    fun z hz ↦ by dsimp only; rw [heq hz]
  rw [h0, Set.image_congr heq, harmonicBohrSum_congr_eqOn heq hg_eq r] at hgt
  refine ⟨hh_star, IsSubordinate.refl h, hh_diff, (differentiableOn_const _).mul hh_diff,
    ?_, hqc, hgt⟩
  rw [← h0, maMindaStarlikeExtremal_zero, mul_zero]

/-- Joint non-vacuity witness for `theorem_3_2`: for all `1 ≤ K` and `IsMaMindaFunction Φ`,
`maMindaStarlikeExtremal Φ` and `g z = ((K - 1)/(K + 1)) * h z` jointly satisfy all hypotheses. -/
theorem exists_harmonicMaMindaStarlikeSubordinate_witness {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K)
    (hΦ : IsMaMindaFunction Φ) :
    ∃ (f g h : ℂ → ℂ) (Ω' : Set ℂ),
      IsMaMindaStarlike Φ h ∧ IsSubordinate f h ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsQuasiconformalHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) Ω' := by
  let h : ℂ → ℂ := maMindaStarlikeExtremal Φ
  let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * (1 : ℂ) * h z
  let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
  have hS := hΦ.isSchlicht_maMindaStarlikeExtremal
  exact ⟨h, g, h, F '' Metric.ball 0 1, hΦ.isMaMindaStarlike_maMindaStarlikeExtremal,
    IsSubordinate.refl h, hS.differentiableOn, (differentiableOn_const _).mul hS.differentiableOn,
    isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball hS.differentiableOn hS.injOn hK norm_one⟩

/-- **Remark (line 809, $K = 1$)**: at $K = 1$, `maMindaStarlikeBohrFn 1 Φ` reduces to
$\hat{h}_\Phi(r) + h_\Phi(-1)$, `maMindaStarlikeBohrRadius 1 Φ` is its unique root in `(0, 1)`,
and Theorem 3.2 recovers Hamada (2021, Theorem 3.1) for holomorphic subordinations `f ≺ h`. -/
theorem remark_L809 {Φ : ℂ → ℂ} (hΦ : IsMaMindaFunction Φ) :
    (∀ r : ℝ, maMindaStarlikeBohrFn 1 Φ r =
      bohrTailSum (maMindaStarlikeExtremal Φ) 1 r -
        negOneExtremalLimit (maMindaStarlikeExtremal Φ)) ∧
    maMindaStarlikeBohrRadius 1 Φ ∈ Set.Ioo (0 : ℝ) 1 ∧
    bohrTailSum (maMindaStarlikeExtremal Φ) 1 (maMindaStarlikeBohrRadius 1 Φ) -
      negOneExtremalLimit (maMindaStarlikeExtremal Φ) = 0 ∧
    (∀ {f h : ℂ → ℂ}, IsMaMindaStarlike Φ h → IsSubordinate f h →
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaStarlikeBohrRadius 1 Φ)),
        bohrTailSum f 1 r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) := by
  have hspec := maMindaStarlikeBohrRadius_spec le_rfl hΦ
  have hk1 : (2 * (1 : ℝ) / ((1 : ℝ) + 1)) = 1 := by norm_num
  refine ⟨fun r ↦ by rw [maMindaStarlikeBohrFn_apply, hk1, one_mul], hspec.1,
    by have h := hspec.2; rwa [maMindaStarlikeBohrFn_apply, hk1, one_mul] at h,
    fun {f h} hh_star hsub hf_diff r hr ↦ ?_⟩
  have hr13 : r ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
  have hr1 : r < 1 := (hr.2.trans (min_le_right _ _)).trans_lt hspec.1.2
  have hfn := (maMindaStarlikeBohrFn_le_zero_iff le_rfl hΦ ⟨hr.1, hr1⟩).mpr
    (hr.2.trans (min_le_right _ _))
  rw [maMindaStarlikeBohrFn_apply, hk1, one_mul] at hfn
  calc bohrTailSum f 1 r
      ≤ bohrTailSum h 1 r :=
        hsub.bohrTailSum_one_le hf_diff hh_star.isNormalizedAnalytic.differentiableOn hr13
    _ ≤ bohrTailSum (maMindaStarlikeExtremal Φ) 1 r :=
        hh_star.bohrTailSum_one_le_maMindaStarlikeExtremal hΦ hr13
    _ ≤ negOneExtremalLimit (maMindaStarlikeExtremal Φ) := by linarith
    _ ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
        hh_star.negOneExtremalLimit_le_infDist_frontier hΦ

/-- Affirmative resolution of **Problem 3.2**: for `1 ≤ K` and
`IsMaMindaFunction Φ`, `r₀ = maMindaStarlikeBohrRadius K Φ ∈ (0, 1)` uniquely solves
`maMindaStarlikeBohrFn K Φ r₀ = 0`, bounds every $K$-QC harmonic mapping with `f ≺ h ∈ S*(Φ)`
on `[0, min (1/3) r₀]`, and is sharp whenever `r₀ ≤ 1 / 3`. -/
theorem problem_3_2_resolution {K : ℝ} {Φ : ℂ → ℂ} (hK : 1 ≤ K) (hΦ : IsMaMindaFunction Φ) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, maMindaStarlikeBohrFn K Φ r₀ = 0 ∧
      (∀ {f g h : ℂ → ℂ},
        IsMaMindaStarlike Φ h → IsSubordinate f h →
        DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
        IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1) →
        ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) r₀),
          harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
      (r₀ ≤ 1 / 3 → ∀ r ∈ Set.Ioo (min (1 / 3) r₀) 1, ∀ lam : ℂ, ‖lam‖ = 1 →
        let h : ℂ → ℂ := maMindaStarlikeExtremal Φ
        let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
        let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
        IsMaMindaStarlike Φ h ∧ IsSubordinate h h ∧
          DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
          g 0 = 0 ∧
          IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
          Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r) :=
  ⟨maMindaStarlikeBohrRadius K Φ, (maMindaStarlikeBohrRadius_spec hK hΦ).1,
    (maMindaStarlikeBohrRadius_spec hK hΦ).2,
    fun hh hsub hf hg hF _ hr ↦ theorem_3_2 hΦ hh hsub hf hg hF hr,
    fun hr3 _ hr _ hlam ↦ theorem_3_2_sharp hK hΦ hr3 hlam hr⟩

end Theorem3_2

/-! ### Corollary 3.1: Janowski Starlike Harmonic Bohr Inequality (`Cor-3.1`) -/

section Corollary3_1

/-- The Janowski starlike Bohr equation function $Q_{A,B,k}(r)$ from Corollary 3.1. -/
noncomputable def janowskiStarlikeBohrFn (A B K r : ℝ) : ℝ :=
  if B = 0 then (2 * K / (K + 1)) * (r * Real.exp (A * r)) - Real.exp (-A)
  else (2 * K / (K + 1)) * (r + ∑' n : ℕ,
    (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ (n + 2)) -
    (1 - B) ^ ((A - B) / B)

/-- Definitional formula for `janowskiStarlikeBohrFn`. -/
theorem janowskiStarlikeBohrFn_def (A B K : ℝ) :
    janowskiStarlikeBohrFn A B K = fun r ↦
      if B = 0 then (2 * K / (K + 1)) * (r * Real.exp (A * r)) - Real.exp (-A)
      else (2 * K / (K + 1)) * (r + ∑' n : ℕ,
        (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ (n + 2)) -
        (1 - B) ^ ((A - B) / B) := by rfl

/-- Pointwise evaluation formula for `janowskiStarlikeBohrFn`. -/
@[simp]
theorem janowskiStarlikeBohrFn_apply (A B K r : ℝ) :
    janowskiStarlikeBohrFn A B K r =
      if B = 0 then (2 * K / (K + 1)) * (r * Real.exp (A * r)) - Real.exp (-A)
      else (2 * K / (K + 1)) * (r + ∑' n : ℕ,
        (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ (n + 2)) -
        (1 - B) ^ ((A - B) / B) := by rfl

/-- On `[0, 1)`, `janowskiStarlikeBohrFn A B K r` coincides with
`maMindaStarlikeBohrFn K (janowskiPhi A B) r` for `-1 ≤ B < A ≤ 1`. -/
theorem janowskiStarlikeBohrFn_eq_maMindaStarlikeBohrFn {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) (K : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    janowskiStarlikeBohrFn A B K r = maMindaStarlikeBohrFn K (janowskiPhi A B) r := by
  rw [maMindaStarlikeBohrFn_apply, bohrTailSum_maMindaStarlikeExtremal_janowskiPhi hB hBA hA hr,
    negOneExtremalLimit_maMindaStarlikeExtremal_janowskiPhi hB hBA hA, janowskiStarlikeBohrFn_apply]
  split_ifs <;> rfl

/-- The `B ≠ 0` infinite series in `janowskiStarlikeBohrFn` matches the `n ≥ 2` indexed sum
with `∏ m ∈ Finset.range (n - 1), |(B - A) + B * m| / (m + 1)`. -/
theorem janowskiStarlikeBohrFn_tsum_from_two (A B r : ℝ) :
    (∑' n : ℕ, (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) *
      r ^ (n + 2)) =
      ∑' n : ℕ, if 2 ≤ n then
        (∏ m ∈ Finset.range (n - 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ n
      else 0 := by
  symm
  refine tsum_eq_tsum_of_ne_zero_bij (i := fun n ↦ (n : ℕ) + 2)
    (fun _ _ h ↦ Subtype.ext (by dsimp only at h; omega)) (fun n hn ↦ ?_) (fun n ↦ ?_)
  · simp only [Function.mem_support, ne_eq] at hn
    by_cases h2 : 2 ≤ n
    · have hn' : (∏ m ∈ Finset.range (n - 2 + 1),
          |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * r ^ (n - 2 + 2) ≠ 0 := by
        rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega]
        simpa [h2] using hn
      exact ⟨⟨n - 2, hn'⟩, by dsimp; omega⟩
    · simp [h2] at hn
  · simp

/-- Sharp Janowski starlike Bohr radius $R^*_{A,B,k}$ from Corollary 3.1. -/
noncomputable def janowskiStarlikeBohrRadius (A B K : ℝ) : ℝ :=
  maMindaStarlikeBohrRadius K (janowskiPhi A B)

/-- Definitional formula `janowskiStarlikeBohrRadius A B K =
maMindaStarlikeBohrRadius K (janowskiPhi A B)`. -/
theorem janowskiStarlikeBohrRadius_def (A B K : ℝ) :
    janowskiStarlikeBohrRadius A B K = maMindaStarlikeBohrRadius K (janowskiPhi A B) := by rfl

/-- Specification of `janowskiStarlikeBohrRadius A B K` for `-1 ≤ B < A ≤ 1` and `1 ≤ K`. -/
theorem janowskiStarlikeBohrRadius_spec {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hK : 1 ≤ K) :
    janowskiStarlikeBohrRadius A B K ∈ Set.Ioo (0 : ℝ) 1 ∧
      janowskiStarlikeBohrFn A B K (janowskiStarlikeBohrRadius A B K) = 0 := by
  have hspec := maMindaStarlikeBohrRadius_spec hK (isMaMindaFunction_janowskiPhi hB hBA hA)
  rw [janowskiStarlikeBohrRadius_def,
    janowskiStarlikeBohrFn_eq_maMindaStarlikeBohrFn hB hBA hA K ⟨hspec.1.1.le, hspec.1.2⟩]
  exact hspec

/-- Case I never occurs for `janowskiStarlikeBohrFn A B K`. -/
theorem not_tendsto_janowskiStarlikeBohrFn_zero {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A)
    (hA : A ≤ 1) (hK : 1 ≤ K) :
    ¬ Tendsto (janowskiStarlikeBohrFn A B K) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  intro ht
  refine not_tendsto_maMindaStarlikeBohrFn_zero hK (isMaMindaFunction_janowskiPhi hB hBA hA)
    (ht.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact janowskiStarlikeBohrFn_eq_maMindaStarlikeBohrFn hB hBA hA K ⟨hr.1.le, hr.2⟩

/-- **Corollary 3.1**: sharp Bohr inequality for $K$-quasiregular
harmonic mappings $F = f + \overline{g}$ with `f ≺ h` and `h ∈ IsMaMindaStarlike (janowskiPhi A B)`.
-/
theorem corollary_3_1_starlike {A B K r : ℝ} {f g h : ℂ → ℂ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hh_star : IsMaMindaStarlike (janowskiPhi A B) h) (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (janowskiStarlikeBohrRadius A B K))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
  theorem_3_2 (isMaMindaFunction_janowskiPhi hB hBA hA) hh_star hsub hf_diff hg_diff hF hr

/-- Literal Case I / Case II dichotomy wrapper for **Corollary 3.1**. -/
theorem corollary_3_1_starlike_dichotomy {A B K : ℝ} {f g h : ℂ → ℂ}
    (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hh_star : IsMaMindaStarlike (janowskiPhi A B) h) (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1)) :
    (Tendsto (janowskiStarlikeBohrFn A B K) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (1 / 3),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
    (¬ Tendsto (janowskiStarlikeBohrFn A B K) (𝓝[<] (1 : ℝ)) (𝓝 0) →
      ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (janowskiStarlikeBohrRadius A B K)),
        harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) :=
  ⟨fun htend ↦ absurd htend (not_tendsto_janowskiStarlikeBohrFn_zero hB hBA hA
      (isQuasiregularHarmonicOn_iff.mp hF).1),
    fun _ _ hr ↦ corollary_3_1_starlike hB hBA hA hh_star hsub hf_diff hg_diff hF hr⟩

/-- **Corollary 3.1 (sharpness)**: when `janowskiStarlikeBohrRadius A B K ≤ 1 / 3`, the radius is
sharp on `h = janowskiStarlikeExtremal A B` and `g z = k * lam * h z` (`‖lam‖ = 1`). (When
`B ≤ 0`, `taylorCoeffZero_maMindaStarlikeExtremal_janowskiPhi_re_pos` also gives positivity of
all Taylor coefficients.) -/
theorem corollary_3_1_starlike_sharp {A B K : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1)
    (hK : 1 ≤ K) (hr3 : janowskiStarlikeBohrRadius A B K ≤ 1 / 3) {lam : ℂ} (hlam : ‖lam‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (min (1 / 3) (janowskiStarlikeBohrRadius A B K)) 1) :
    let h : ℂ → ℂ := janowskiStarlikeExtremal A B
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    IsMaMindaStarlike (janowskiPhi A B) h ∧ IsSubordinate h h ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      g 0 = 0 ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r :=
  sharp_of_eqOn_maMindaStarlikeExtremal hK (isMaMindaFunction_janowskiPhi hB hBA hA) hr3 hlam hr
    (eqOn_maMindaStarlikeExtremal_janowskiStarlikeExtremal hB hBA hA)

/-- **Remark (line 759)**: setting $K = 1$ and $f = h$ ($g = 0$) in Corollary 3.1 simplifies
$Q_{A,B,1}$ and recovers the analytic Janowski starlike Bohr inequality of Anand–Jain–Kumar (2021,
Theorem 1). -/
theorem remark_L759 {A B : ℝ} (hB : -1 ≤ B) (hBA : B < A) (hA : A ≤ 1) :
    (∀ s : ℝ, janowskiStarlikeBohrFn A B 1 s =
      if B = 0 then s * Real.exp (A * s) - Real.exp (-A)
      else (s + ∑' n : ℕ,
        (∏ m ∈ Finset.range (n + 1), |(B - A) + B * (m : ℝ)| / ((m : ℝ) + 1)) * s ^ (n + 2)) -
        (1 - B) ^ ((A - B) / B)) ∧
    (∀ {h : ℂ → ℂ}, IsMaMindaStarlike (janowskiPhi A B) h →
      ∀ r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (janowskiStarlikeBohrRadius A B 1)),
        bohrTailSum h 1 r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) := by
  refine ⟨fun s ↦ ?_, fun {h} hh_star r hr ↦ ?_⟩
  · simp only [janowskiStarlikeBohrFn_apply, show (2 * (1 : ℝ) / ((1 : ℝ) + 1)) = 1 by norm_num,
      one_mul]
  · have hΦ := isMaMindaFunction_janowskiPhi hB hBA hA
    have hS := hh_star.isSchlicht hΦ.isNormalizedCaratheodory
    have hqc := isQuasiconformalHarmonicOn_zero_conj hS.differentiableOn hS.injOn
    have hbound := corollary_3_1_starlike hB hBA hA hh_star (IsSubordinate.refl h)
      hS.differentiableOn (differentiableOn_const 0) hqc.1 hr
    rwa [harmonicBohrSum_apply,
      show bohrTailSum (fun _ : ℂ ↦ (0 : ℂ)) 1 r = 0 from bohrTailSum_zero_left 1 r,
      add_zero] at hbound

end Corollary3_1

/-! ### Corollary 3.2: Starlike Functions of Order $\alpha$ and Threshold L784 (`Cor-3.2`) -/

section Corollary3_2

/-- The order-$\alpha$ starlike Bohr equation function
$\frac{2K}{K+1} \frac{r}{(1-r)^{2(1-\alpha)}} - 2^{-2(1-\alpha)}$ from Corollary 3.2. -/
noncomputable def orderAlphaStarlikeBohrFn (α K r : ℝ) : ℝ :=
  (2 * K / (K + 1)) * (r / (1 - r) ^ (2 * (1 - α))) - (2 : ℝ) ^ (-(2 * (1 - α)))

/-- Definitional formula for `orderAlphaStarlikeBohrFn`. -/
theorem orderAlphaStarlikeBohrFn_def (α K : ℝ) :
    orderAlphaStarlikeBohrFn α K = fun r ↦
      (2 * K / (K + 1)) * (r / (1 - r) ^ (2 * (1 - α))) - (2 : ℝ) ^ (-(2 * (1 - α))) := by rfl

/-- Pointwise evaluation formula for `orderAlphaStarlikeBohrFn`. -/
@[simp]
theorem orderAlphaStarlikeBohrFn_apply (α K r : ℝ) :
    orderAlphaStarlikeBohrFn α K r =
      (2 * K / (K + 1)) * (r / (1 - r) ^ (2 * (1 - α))) - (2 : ℝ) ^ (-(2 * (1 - α))) := by rfl

/-- On `[0, 1)`, `orderAlphaStarlikeBohrFn α K r = maMindaStarlikeBohrFn K (orderAlphaPhi α) r`
for `0 ≤ α < 1`. -/
theorem orderAlphaStarlikeBohrFn_eq_maMindaStarlikeBohrFn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (K : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    orderAlphaStarlikeBohrFn α K r = maMindaStarlikeBohrFn K (orderAlphaPhi α) r := by
  rw [maMindaStarlikeBohrFn_apply, bohrTailSum_maMindaStarlikeExtremal_orderAlphaPhi hα0 hα1 hr,
    negOneExtremalLimit_maMindaStarlikeExtremal_orderAlphaPhi hα0 hα1,
    orderAlphaStarlikeBohrFn_apply, one_div, Real.rpow_neg (by norm_num)]

/-- Sharp order-$\alpha$ starlike Bohr radius $R^*_{k,\alpha}$ from Corollary 3.2. -/
noncomputable def orderAlphaStarlikeBohrRadius (α K : ℝ) : ℝ :=
  maMindaStarlikeBohrRadius K (orderAlphaPhi α)

/-- Definitional formula `orderAlphaStarlikeBohrRadius α K =
maMindaStarlikeBohrRadius K (orderAlphaPhi α)`. -/
theorem orderAlphaStarlikeBohrRadius_def (α K : ℝ) :
    orderAlphaStarlikeBohrRadius α K = maMindaStarlikeBohrRadius K (orderAlphaPhi α) := by rfl

/-- Specification of `orderAlphaStarlikeBohrRadius α K` for `0 ≤ α < 1` and `1 ≤ K`. -/
theorem orderAlphaStarlikeBohrRadius_spec {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 1 ≤ K) :
    orderAlphaStarlikeBohrRadius α K ∈ Set.Ioo (0 : ℝ) 1 ∧
      orderAlphaStarlikeBohrFn α K (orderAlphaStarlikeBohrRadius α K) = 0 := by
  have hspec := maMindaStarlikeBohrRadius_spec hK (isMaMindaFunction_orderAlphaPhi hα0 hα1)
  rw [orderAlphaStarlikeBohrRadius_def,
    orderAlphaStarlikeBohrFn_eq_maMindaStarlikeBohrFn hα0 hα1 K ⟨hspec.1.1.le, hspec.1.2⟩]
  exact hspec

/-- Uniqueness of the root in `(0, 1)` for `orderAlphaStarlikeBohrFn α K`. -/
theorem orderAlphaStarlikeBohrRadius_unique {α K r : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 1 ≤ K)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hroot : orderAlphaStarlikeBohrFn α K r = 0) :
    r = orderAlphaStarlikeBohrRadius α K := by
  rw [orderAlphaStarlikeBohrFn_eq_maMindaStarlikeBohrFn hα0 hα1 K ⟨hr.1.le, hr.2⟩] at hroot
  exact maMindaStarlikeBohrRadius_unique hK (isMaMindaFunction_orderAlphaPhi hα0 hα1) hr hroot

/-- Monotonicity equivalence on `[0, 1)`:
`orderAlphaStarlikeBohrRadius α K ≤ r ↔ 0 ≤ orderAlphaStarlikeBohrFn α K r`. -/
theorem orderAlphaStarlikeBohrRadius_le_iff {α K r : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hK : 1 ≤ K) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    orderAlphaStarlikeBohrRadius α K ≤ r ↔ 0 ≤ orderAlphaStarlikeBohrFn α K r := by
  have hΦ := isMaMindaFunction_orderAlphaPhi hα0 hα1
  have hspec := maMindaStarlikeBohrRadius_spec hK hΦ
  have hmono := strictMonoOn_maMindaStarlikeBohrFn hK hΦ
  rw [orderAlphaStarlikeBohrRadius_def,
    orderAlphaStarlikeBohrFn_eq_maMindaStarlikeBohrFn hα0 hα1 K hr]
  refine ⟨fun hle ↦ ?_, fun hnn ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hspec.2.ge
    · exact hspec.2.ge.trans (hmono ⟨hspec.1.1.le, hspec.1.2⟩ hr hlt).le
  · by_contra hgt; push Not at hgt
    linarith [hmono hr ⟨hspec.1.1.le, hspec.1.2⟩ hgt]

/-- **Corollary 3.2**: sharp Bohr inequality for $K$-quasiregular harmonic
mappings $F = f + \overline{g}$ with `f ≺ h` and `h ∈ IsStarlikeOfOrder α` (`0 ≤ α`). -/
theorem corollary_3_2_starlike {α K r : ℝ} {f g h : ℂ → ℂ}
    (hα0 : 0 ≤ α) (hh : IsStarlikeOfOrder α h) (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (orderAlphaStarlikeBohrRadius α K))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
  theorem_3_2 (isMaMindaFunction_orderAlphaPhi hα0 hh.lt_one)
    (IsStarlikeOfOrder.isMaMindaStarlike_orderAlphaPhi hh) hsub hf_diff hg_diff hF hr

/-- **Corollary 3.2 (sharpness)**: when `orderAlphaStarlikeBohrRadius α K ≤ 1 / 3`, the radius is
sharp on `h z = z / (1 - z) ^ (2 * (1 - α))` and `g z = k * lam * h z` (`‖lam‖ = 1`). -/
theorem corollary_3_2_starlike_sharp {α K : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hK : 1 ≤ K)
    (hr3 : orderAlphaStarlikeBohrRadius α K ≤ 1 / 3) {lam : ℂ} (hlam : ‖lam‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (orderAlphaStarlikeBohrRadius α K) 1) :
    let h : ℂ → ℂ := fun z ↦ z / (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ)
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    IsStarlikeOfOrder α h ∧ IsMaMindaStarlike (orderAlphaPhi α) h ∧ IsSubordinate h h ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      g 0 = 0 ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r := by
  dsimp only
  have hr' : r ∈ Set.Ioo (min (1 / 3) (maMindaStarlikeBohrRadius K (orderAlphaPhi α))) 1 := by
    rwa [← orderAlphaStarlikeBohrRadius_def, min_eq_right hr3]
  obtain ⟨hh_star, hsub, hh_diff, hg_diff, hg0, hqc, hgt⟩ :=
    sharp_of_eqOn_maMindaStarlikeExtremal hK (isMaMindaFunction_orderAlphaPhi hα0 hα1) hr3 hlam
      hr' (eqOn_maMindaStarlikeExtremal_orderAlphaPhi hα0 hα1)
  exact ⟨(isMaMindaStarlike_orderAlphaPhi_iff_isStarlikeOfOrder hα1).mp hh_star,
    hh_star, hsub, hh_diff, hg_diff, hg0, hqc, hgt⟩

/-- **Threshold characterization (line 784)**: for $1 \le K$, $k = (K-1)/(K+1)$, and
$0 \le \alpha < 1$, the threshold $\alpha_*(K) = \frac{1}{2}\log_3(3+3k)$ satisfies
$1/2 \le \alpha_*(K) < 1$, $R^*_{k,\alpha} \le 1/3 \iff \alpha \le \alpha_*(K)$, and
$1/3 < R^*_{k,\alpha} \iff \alpha_*(K) < \alpha$. -/
theorem remark_L784_threshold {α K : ℝ} (hK : 1 ≤ K) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let k : ℝ := (K - 1) / (K + 1)
    let threshold : ℝ := (1 / 2) * Real.logb 3 (3 + 3 * k)
    (1 / 2 ≤ threshold ∧ threshold < 1) ∧
      (orderAlphaStarlikeBohrRadius α K ≤ 1 / 3 ↔ α ≤ threshold) ∧
      (1 / 3 < orderAlphaStarlikeBohrRadius α K ↔ threshold < α) := by
  dsimp only
  let k : ℝ := (K - 1) / (K + 1)
  let threshold : ℝ := (1 / 2) * Real.logb 3 (3 + 3 * k)
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk1 : k < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h3k_pos : 0 < 3 + 3 * k := by linarith
  have hlog_ge : 1 ≤ Real.logb 3 (3 + 3 * k) := by
    rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) h3k_pos]
    linarith
  have hlog_lt : Real.logb 3 (3 + 3 * k) < 2 := by
    rw [← Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3),
      Real.rpow_logb (by norm_num) (by norm_num) h3k_pos]
    calc 3 + 3 * k < 9 := by linarith
      _ = (3 : ℝ) ^ (2 : ℝ) := by norm_num
  have hiff : orderAlphaStarlikeBohrRadius α K ≤ 1 / 3 ↔ α ≤ threshold := by
    rw [orderAlphaStarlikeBohrRadius_le_iff hα0 hα1 hK ⟨by norm_num, by norm_num⟩,
      orderAlphaStarlikeBohrFn_apply]
    let p : ℝ := 2 * (1 - α)
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have h3p_pos : 0 < (3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have h3a_pos : 0 < (3 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos (by norm_num) (2 * α)
    have h23 : (1 - (1 / 3 : ℝ)) ^ p = (2 : ℝ) ^ p / (3 : ℝ) ^ p := by
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num, Real.div_rpow (by norm_num) (by norm_num)]
    have h2neg : (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ := Real.rpow_neg (by norm_num) p
    have h3sub : (3 : ℝ) ^ p = 9 / (3 : ℝ) ^ (2 * α) := by
      rw [show p = 2 - 2 * α by dsimp [p]; ring,
        Real.rpow_sub (by norm_num : (0 : ℝ) < 3) 2 (2 * α)]
      norm_num
    have hk_eq : 3 * (2 * K / (K + 1)) = 3 + 3 * k := by
      have hK1 : K + 1 ≠ 0 := by linarith
      dsimp only [k]; field_simp [hK1]; ring
    have hfac : (2 * K / (K + 1)) * ((1 / 3 : ℝ) / (1 - (1 / 3 : ℝ)) ^ p) - (2 : ℝ) ^ (-p) =
        ((2 : ℝ) ^ p)⁻¹ * ((3 + 3 * k) / (3 : ℝ) ^ (2 * α) - 1) := by
      rw [h23, h2neg, h3sub, ← hk_eq]
      field_simp [h2p_pos.ne', h3p_pos.ne', h3a_pos.ne']; ring
    rw [show -(2 * (1 - α)) = -p by ring, show (2 * (1 - α)) = p by ring, hfac,
      mul_nonneg_iff_of_pos_left (inv_pos.mpr h2p_pos), sub_nonneg, one_le_div h3a_pos,
      ← Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) h3k_pos,
      Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3)]
    dsimp only [threshold]; constructor <;> intro h <;> linarith
  exact ⟨⟨by linarith, by linarith⟩, hiff,
    by rw [← not_le, hiff, not_le]⟩

/-- **Remark (line 786)**: setting $K = 1$ and $f = h$ ($g = 0$) in Corollary 3.2 recovers
Hamada (2021, Corollary 3.4) and Anand–Jain–Kumar (2021, Corollary 1). -/
theorem remark_L786 {α r : ℝ} {h : ℂ → ℂ} (hα0 : 0 ≤ α) (hh : IsStarlikeOfOrder α h)
    (hr : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (orderAlphaStarlikeBohrRadius α 1))) :
    (∀ s : ℝ, orderAlphaStarlikeBohrFn α 1 s =
      s / (1 - s) ^ (2 * (1 - α)) - (2 : ℝ) ^ (-(2 * (1 - α)))) ∧
    bohrTailSum h 1 r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) := by
  refine ⟨fun s ↦ by
      rw [orderAlphaStarlikeBohrFn_apply, show (2 * (1 : ℝ) / ((1 : ℝ) + 1)) = 1 by norm_num,
        one_mul],
    ?_⟩
  have hS := PaperLib.Complex.IsStarlikeOfOrder.isSchlicht_of_nonneg hα0 hh
  have hqc := isQuasiconformalHarmonicOn_zero_conj hS.differentiableOn hS.injOn
  have hbound := corollary_3_2_starlike hα0 hh (IsSubordinate.refl h) hS.differentiableOn
    (differentiableOn_const 0) hqc.1 hr
  rwa [harmonicBohrSum_apply,
    show bohrTailSum (fun _ : ℂ ↦ (0 : ℂ)) 1 r = 0 from bohrTailSum_zero_left 1 r,
    add_zero] at hbound

/-- **Remark (line 789)**: for $K = 1$ and $\alpha \in [0, 1/2]$, we have
$R^*_{0,\alpha} \le 1/3$, so the sharp Bohr radius of Corollary 3.2 is $R^*_{0,\alpha}$ itself,
matching Bhowmik–Das (2018, Theorem 3). -/
theorem remark_L789 {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    orderAlphaStarlikeBohrRadius α 1 ≤ 1 / 3 ∧
      (∀ {f h : ℂ → ℂ}, IsStarlikeOfOrder α h → IsSubordinate f h →
        DifferentiableOn ℂ f (Metric.ball 0 1) →
        ∀ r ∈ Set.Icc (0 : ℝ) (orderAlphaStarlikeBohrRadius α 1),
          bohrTailSum f 1 r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
      (∀ r ∈ Set.Ioo (orderAlphaStarlikeBohrRadius α 1) 1,
        let h : ℂ → ℂ := fun z ↦ z / (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ)
        IsStarlikeOfOrder α h ∧
          Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < bohrTailSum h 1 r) := by
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α < 1 := by linarith [hα.2]
  have hthresh := (remark_L784_threshold (K := 1) le_rfl hα0 hα1).2.1
  have hval : (1 / 2 : ℝ) * Real.logb 3 (3 + 3 * ((1 - 1) / (1 + 1) : ℝ)) = 1 / 2 := by
    norm_num [Real.logb_self_eq_one]
  rw [hval] at hthresh
  have hr3 : orderAlphaStarlikeBohrRadius α 1 ≤ 1 / 3 := hthresh.mpr hα.2
  refine ⟨hr3, fun {f h} hh hsub hf_diff r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr' : r ∈ Set.Icc (0 : ℝ) (min (1 / 3) (maMindaStarlikeBohrRadius 1 (orderAlphaPhi α))) :=
      by rwa [← orderAlphaStarlikeBohrRadius_def, min_eq_right hr3]
    exact (remark_L809 (isMaMindaFunction_orderAlphaPhi hα0 hα1)).2.2.2
      (IsStarlikeOfOrder.isMaMindaStarlike_orderAlphaPhi hh) hsub hf_diff r hr'
  · obtain ⟨hh_ord, _, _, _, _, _, _, hgt⟩ :=
      corollary_3_2_starlike_sharp hα0 hα1 le_rfl hr3 (lam := 1) norm_one hr
    have hg0 : (fun z ↦ (((1 - 1) / (1 + 1) : ℝ) : ℂ) * (1 : ℂ) *
        (z / (1 - z) ^ ((2 * (1 - α) : ℝ) : ℂ))) = 0 := by
      ext z; simp only [sub_self, zero_div, ofReal_zero, zero_mul, Pi.zero_apply]
    rw [harmonicBohrSum_apply, hg0, bohrTailSum_zero_left, add_zero] at hgt
    exact ⟨hh_ord, hgt⟩

end Corollary3_2

/-! ### Corollary 3.3: Classical Starlike Harmonic Bohr Inequality (`Cor-3.3`) -/

section Corollary3_3

/-- Closed-form sharp Bohr radius $R_k = \frac{5K + 1 - 2\sqrt{6K^2 + 2K}}{K + 1}$ from
Corollary 3.3. -/
noncomputable def starlikeBohrRadius (K : ℝ) : ℝ :=
  (5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1)

/-- Definitional formula for `starlikeBohrRadius`. -/
theorem starlikeBohrRadius_def (K : ℝ) :
    starlikeBohrRadius K = (5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1) := by rfl

/-- Identification of `starlikeBohrRadius K` with
`maMindaStarlikeBohrRadius K cayleyCaratheodoryKernel` and `orderAlphaStarlikeBohrRadius 0 K`,
together with `0 < starlikeBohrRadius K < 1 / 3`. -/
theorem starlikeBohrRadius_spec {K : ℝ} (hK : 1 ≤ K) :
    starlikeBohrRadius K ∈ Set.Ioo (0 : ℝ) (1 / 3) ∧
      starlikeBohrRadius K = maMindaStarlikeBohrRadius K cayleyCaratheodoryKernel ∧
      starlikeBohrRadius K = orderAlphaStarlikeBohrRadius 0 K := by
  let r : ℝ := starlikeBohrRadius K
  have hS_pos : 0 < 6 * K ^ 2 + 2 * K := by positivity
  have hsq : Real.sqrt (6 * K ^ 2 + 2 * K) ^ 2 = 6 * K ^ 2 + 2 * K := Real.sq_sqrt hS_pos.le
  have hr_pos : 0 < r := by
    have hlt : 2 * Real.sqrt (6 * K ^ 2 + 2 * K) < 5 * K + 1 := by
      nlinarith [Real.sqrt_nonneg (6 * K ^ 2 + 2 * K)]
    exact div_pos (by linarith) (by linarith)
  have hr_lt3 : r < 1 / 3 := by
    have hlt : 14 * K + 2 < 6 * Real.sqrt (6 * K ^ 2 + 2 * K) := by
      nlinarith [Real.sqrt_nonneg (6 * K ^ 2 + 2 * K)]
    dsimp only [r, starlikeBohrRadius]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hr_mem1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr_lt3.trans (by norm_num)⟩
  have hK1 : K + 1 ≠ 0 := by linarith
  have hquad : (K + 1) * r ^ 2 - 2 * (5 * K + 1) * r + (K + 1) = 0 := by
    have h1 : (K + 1) * r - (5 * K + 1) = -(2 * Real.sqrt (6 * K ^ 2 + 2 * K)) := by
      dsimp only [r, starlikeBohrRadius]; field_simp [hK1]; ring
    have h2 : ((K + 1) * r - (5 * K + 1)) ^ 2 = 4 * (6 * K ^ 2 + 2 * K) := by
      rw [h1]; linear_combination 4 * hsq
    have h3 : (K + 1) * ((K + 1) * r ^ 2 - 2 * (5 * K + 1) * r + (K + 1)) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left hK1
  have hroot : maMindaStarlikeBohrFn K cayleyCaratheodoryKernel r = 0 := by
    rw [maMindaStarlikeBohrFn_apply,
      bohrTailSum_maMindaStarlikeExtremal_cayleyCaratheodoryKernel ⟨hr_pos.le, hr_mem1.2⟩,
      negOneExtremalLimit_maMindaStarlikeExtremal_cayleyCaratheodoryKernel]
    have h1r : 1 - r ≠ 0 := by linarith [hr_mem1.2]
    field_simp [hK1, h1r]
    linear_combination -1 * hquad
  have heq_mm : r = maMindaStarlikeBohrRadius K cayleyCaratheodoryKernel :=
    maMindaStarlikeBohrRadius_unique hK isMaMindaFunction_cayleyCaratheodoryKernel hr_mem1 hroot
  have heq_oa : r = orderAlphaStarlikeBohrRadius 0 K := by
    rw [orderAlphaStarlikeBohrRadius_def, ← cayleyCaratheodoryKernel_eq_orderAlphaPhi_zero]
    exact heq_mm
  exact ⟨⟨hr_pos, hr_lt3⟩, heq_mm, heq_oa⟩

/-- **Corollary 3.3 (`\label{Cor-3.3}`, geometric $\mathcal{S}^*$)**: for a sense-preserving
$K$-quasiregular harmonic mapping $F = f + \overline{g}$ with `f ≺ h` and
`h ∈ IsStarlikeUnivalent`, `harmonicBohrSum f g r ≤ infDist (h 0) (frontier (h '' ball 0 1))`
for `r ∈ Set.Icc (0 : ℝ) ((5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1))`. -/
theorem corollary_3_3_starlike {K r : ℝ} {f g h : ℂ → ℂ}
    (hh : IsStarlikeUnivalent h) (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) ((5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hF).1
  obtain ⟨hr_mem, heq_mm, _⟩ := starlikeBohrRadius_spec hK
  have hmin : min (1 / 3) (maMindaStarlikeBohrRadius K cayleyCaratheodoryKernel) =
      (5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1) := by
    rw [← heq_mm, min_eq_right hr_mem.2.le, starlikeBohrRadius_def]
  exact theorem_3_2 isMaMindaFunction_cayleyCaratheodoryKernel
    (IsStarlikeUnivalent.isMaMindaStarlike_cayleyCaratheodoryKernel hh)
    hsub hf_diff hg_diff hF (by rwa [hmin])

/-- **Corollary 3.3 (Ma–Minda formulation)**: for `IsMaMindaStarlike cayleyCaratheodoryKernel h`. -/
theorem corollary_3_3_maMinda {K r : ℝ} {f g h : ℂ → ℂ}
    (hh : IsMaMindaStarlike cayleyCaratheodoryKernel h) (hsub : IsSubordinate f h)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hF : IsQuasiregularHarmonicOn K (fun z ↦ f z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) ((5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1))) :
    harmonicBohrSum f g r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) :=
  corollary_3_3_starlike (isMaMindaStarlike_cayleyCaratheodoryKernel_iff.mp hh) hsub hf_diff hg_diff
    hF hr

/-- **Corollary 3.3 (sharpness via `koebeFun`)**: for `1 ≤ K`, `‖lam‖ = 1`, and
`r ∈ Set.Ioo ((5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1)) 1`, the extremal
harmonic mapping `F z = koebeFun z + conj (k * lam * koebeFun z)` exceeds
`Metric.infDist (koebeFun 0) (frontier (koebeFun '' Metric.ball 0 1)) = 1 / 4`. -/
theorem corollary_3_3_starlike_sharp {K : ℝ} (hK : 1 ≤ K) {lam : ℂ} (hlam : ‖lam‖ = 1)
    {r : ℝ}
    (hr : r ∈ Set.Ioo ((5 * K + 1 - 2 * Real.sqrt (6 * K ^ 2 + 2 * K)) / (K + 1)) 1) :
    let h : ℂ → ℂ := koebeFun
    let g : ℂ → ℂ := fun z ↦ (((K - 1) / (K + 1) : ℝ) : ℂ) * lam * h z
    let F : ℂ → ℂ := fun z ↦ h z + starRingEnd ℂ (g z)
    IsStarlikeUnivalent h ∧ IsMaMindaStarlike cayleyCaratheodoryKernel h ∧ IsSubordinate h h ∧
      DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      g 0 = 0 ∧
      IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) ∧
      Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1)) < harmonicBohrSum h g r := by
  dsimp only
  obtain ⟨hr_mem, heq_mm, _⟩ := starlikeBohrRadius_spec hK
  have hr3 : maMindaStarlikeBohrRadius K cayleyCaratheodoryKernel ≤ 1 / 3 :=
    heq_mm ▸ hr_mem.2.le
  have hr' : r ∈
      Set.Ioo (min (1 / 3) (maMindaStarlikeBohrRadius K cayleyCaratheodoryKernel)) 1 := by
    rwa [min_eq_right hr3, ← heq_mm, starlikeBohrRadius_def]
  obtain ⟨hh_star, hsub, hh_diff, hg_diff, hg0, hqc, hgt⟩ :=
    sharp_of_eqOn_maMindaStarlikeExtremal hK isMaMindaFunction_cayleyCaratheodoryKernel hr3 hlam
      hr' eqOn_maMindaStarlikeExtremal_cayleyCaratheodoryKernel
  exact ⟨isMaMindaStarlike_cayleyCaratheodoryKernel_iff.mp hh_star,
    hh_star, hsub, hh_diff, hg_diff, hg0, hqc, hgt⟩

/-- **Remark (line 806, $K = 1$)**: at $K = 1$ and $f = h$ ($g = 0$),
$R_0 = 3 - 2\sqrt{2}$ is the sharp Bohr radius for the classical starlike class $\mathcal{S}^*$. -/
theorem remark_L806 :
    ((5 * (1 : ℝ) + 1 - 2 * Real.sqrt (6 * (1 : ℝ) ^ 2 + 2 * 1)) / (1 + 1) =
      3 - 2 * Real.sqrt 2) ∧
    (∀ {h : ℂ → ℂ}, IsStarlikeUnivalent h →
      ∀ r ∈ Set.Icc (0 : ℝ) (3 - 2 * Real.sqrt 2),
        bohrTailSum h 1 r ≤ Metric.infDist (h 0) (frontier (h '' Metric.ball 0 1))) ∧
    (∀ r ∈ Set.Ioo (3 - 2 * Real.sqrt 2) 1,
      Metric.infDist (koebeFun 0) (frontier (koebeFun '' Metric.ball 0 1)) <
        bohrTailSum koebeFun 1 r) := by
  have hval : (5 * (1 : ℝ) + 1 - 2 * Real.sqrt (6 * (1 : ℝ) ^ 2 + 2 * 1)) / (1 + 1) =
      3 - 2 * Real.sqrt 2 := by
    have h8 : Real.sqrt (6 * (1 : ℝ) ^ 2 + 2 * 1) = 2 * Real.sqrt 2 := by
      rw [show (6 * (1 : ℝ) ^ 2 + 2 * 1 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]; ring
  refine ⟨hval, fun {h} hh r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hS := hh.isSchlicht
    have hqc := isQuasiconformalHarmonicOn_zero_conj hS.differentiableOn hS.injOn
    have hbound := corollary_3_3_starlike hh (IsSubordinate.refl h) hS.differentiableOn
      (differentiableOn_const 0) hqc.1 (hval ▸ hr)
    rwa [harmonicBohrSum_apply,
      show bohrTailSum (fun _ : ℂ ↦ (0 : ℂ)) 1 r = 0 from bohrTailSum_zero_left 1 r,
      add_zero] at hbound
  · obtain ⟨_, _, _, _, _, _, _, hgt⟩ :=
      corollary_3_3_starlike_sharp le_rfl (lam := 1) norm_one (hval ▸ hr)
    have hg0 : (fun z ↦ (((1 - 1) / (1 + 1) : ℝ) : ℂ) * (1 : ℂ) * koebeFun z) = 0 := by
      ext z; simp only [sub_self, zero_div, ofReal_zero, zero_mul, Pi.zero_apply]
    rwa [harmonicBohrSum_apply, hg0, bohrTailSum_zero_left, add_zero] at hgt

end Corollary3_3

end Papers.arxiv_2508_00012
