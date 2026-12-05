module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Hasanuzzaman, Abhishikta Das, Sumit Som,
   "Relation-Theoretic Banach Contraction Principle in Topological Spaces with an Application",
   arXiv:2509.10497 (v1), https://arxiv.org/abs/2509.10497, DOI:
   https://doi.org/10.1007/s40995-026-02013-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10497.FractionalBVP

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Numerical Illustration of the Caputo Fractional BVP Application

Formalizes Subsection 4.1 of `Manuscript_RTTBCP.tex`
(`arXiv:2509.10497v1`): verification of all hypotheses of Theorem 4.1 for the nonlinear reaction
term $h(t, x) = x / 16 + \sin t$ with contraction parameter $\alpha = 1 / 2$, together with
unconditional classical Caputo BVP solvability for $1 < \zeta \le 2$ and uniform Picard
convergence from $u_0 = 0$ at $\zeta = 9 / 10$.

## Main declarations

- `Papers.arxiv_2509_10497.ex41H`, `Papers.arxiv_2509_10497.ex41H_def`,
  `Papers.arxiv_2509_10497.continuous_ex41H`, `Papers.arxiv_2509_10497.continuousOn_ex41H`,
  `Papers.arxiv_2509_10497.contDiff_ex41H`, `Papers.arxiv_2509_10497.ex41H_mono`,
  `Papers.arxiv_2509_10497.ex41H_lip_const_lt`, `Papers.arxiv_2509_10497.ex41H_lip`:
  regularity, monotonicity, and Lipschitz verification for $h(t, x) = x / 16 + \sin t$.
- `Papers.arxiv_2509_10497.ex41H_unique_bvp_solution`: unique fixed point and uniform Picard
  convergence of `fvpOp ζ ex41H` for all $\zeta > 1$.
- `Papers.arxiv_2509_10497.ex41H_caputo_bvp_solution`: unconditional $C^1$ solution with
  $v' \in C^1([0, 1])$ solving the classical Caputo BVP for $1 < \zeta \le 2$.
- `Papers.arxiv_2509_10497.nine_tenths_le_gamma`,
  `Papers.arxiv_2509_10497.ex41H_zeta_nine_tenths_unique_fixedPoint`: convexity bound
  $9 / 10 \le \Gamma(9 / 10 + 1)$ and uniform Picard convergence from $u_0 = 0$ at
  $\zeta = 9 / 10$.
- `Papers.arxiv_2509_10497.ex41H_fixedPoint_ne_zero`,
  `Papers.arxiv_2509_10497.fvpOp_fixedPoint_of_caputo_bvp_solution_witness`: unconditional
  nontriviality and converse fixed-point witnesses for Section 4.

## Source correspondence

- `Manuscript_RTTBCP.tex` (`arXiv:2509.10497v1`):
  - Section 4, Subsection 4.1: `ex41H`, `continuous_ex41H`, `continuousOn_ex41H`, `ex41H_mono`,
    `ex41H_lip_const_lt`, `ex41H_lip`, `ex41H_unique_bvp_solution`, `ex41H_caputo_bvp_solution`,
    `nine_tenths_le_gamma`, `ex41H_zeta_nine_tenths_unique_fixedPoint`,
    `ex41H_fixedPoint_ne_zero`, `fvpOp_fixedPoint_of_caputo_bvp_solution_witness`.
-/

public section

namespace Papers.arxiv_2509_10497

open Filter MeasureTheory Set Topology

section Subsection41

/-- Nonlinear reaction term $h(t, x) = x / 16 + \sin t$ from Subsection 4.1. -/
@[expose] noncomputable def ex41H (t x : ℝ) : ℝ :=
  x / 16 + Real.sin t

/-- Definitional unfolding of `ex41H`. -/
lemma ex41H_def (t x : ℝ) : ex41H t x = x / 16 + Real.sin t := rfl

/-- `ex41H` is jointly continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_ex41H : Continuous (fun p : ℝ × ℝ ↦ ex41H p.1 p.2) :=
  (continuous_snd.div_const 16).add (Real.continuous_sin.comp continuous_fst)

/-- `ex41H` is jointly continuous on $[0, 1] \times \mathbb{R}$. -/
theorem continuousOn_ex41H :
    ContinuousOn (fun p : ℝ × ℝ ↦ ex41H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
  continuous_ex41H.continuousOn

/-- `ex41H` is continuously differentiable of order $1$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_ex41H : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ex41H p.1 p.2) :=
  (contDiff_snd.div_const 16).add (Real.contDiff_sin.comp contDiff_fst)

/-- `ex41H` is non-decreasing in its second variable. -/
theorem ex41H_mono (t : ℝ) {x y : ℝ} (hxy : x ≤ y) : ex41H t x ≤ ex41H t y := by
  rw [ex41H_def, ex41H_def]
  linarith

/-- Strict constant comparison $\frac{1}{16} < \frac{\alpha \Gamma(\alpha + 1)}{4}$ at
$\alpha = \frac{1}{2}$ from Subsection 4.1. -/
theorem ex41H_lip_const_lt :
    (1 / 16 : ℝ) < ((1 / 2 : ℝ) * Real.Gamma ((1 / 2 : ℝ) + 1)) / 4 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsqrt : 1 < Real.sqrt Real.pi :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.two_le_pi])
  linarith

/-- `ex41H` satisfies the Lipschitz condition of Theorem 4.1 with $\alpha = \frac{1}{2}$. -/
theorem ex41H_lip (t x y : ℝ) :
    |ex41H t x - ex41H t y| ≤ (((1 / 2 : ℝ) * Real.Gamma ((1 / 2 : ℝ) + 1)) / 4) * |x - y| := by
  have heq : |ex41H t x - ex41H t y| = (1 / 16 : ℝ) * |x - y| := by
    rw [ex41H_def, ex41H_def,
      show x / 16 + Real.sin t - (y / 16 + Real.sin t) = (x - y) / 16 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right ex41H_lip_const_lt.le (abs_nonneg _)

/-- **Subsection 4.1 operator fixed-point existence, uniqueness, and Picard convergence**: for
$h(t, x) = x / 16 + \sin t$ and any $\zeta > 1$, the fractional integral operator
`fvpOp ζ ex41H` admits a unique fixed point $u^* \in C([0, 1], \mathbb{R})$, and every Picard
sequence starting from $u_0 \in \Omega(T; \le)$ converges uniformly to $u^*$. -/
theorem ex41H_unique_bvp_solution {ζ : ℝ} (hζ1 : 1 < ζ) :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp ζ ex41H (by linarith) continuous_ex41H.continuousOn uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ),
        fvpOp ζ ex41H (by linarith) continuous_ex41H.continuousOn u = u → u = uStar) ∧
      ∀ u₀ ∈ relSelfSet (fvpOp ζ ex41H (by linarith) continuous_ex41H.continuousOn) (· ≤ ·),
        Tendsto
          (fun n : ℕ ↦ (fvpOp ζ ex41H (by linarith) continuous_ex41H.continuousOn)^[n] u₀)
          atTop (nhds uStar) :=
  caputo_bvp_unique_fixedPoint hζ1 (by norm_num) (by norm_num) continuous_ex41H.continuousOn
    (fun t _ _ _ hxy ↦ ex41H_mono t hxy)
    (fun t _ x y _ ↦ ex41H_lip t x y)

/-- **Subsection 4.1 classical Caputo BVP solution ($1 < \zeta \le 2$)**: for
$h(t, x) = x / 16 + \sin t$ and $1 < \zeta \le 2$, the Caputo fractional boundary value problem
admits a $C^1$ solution $v : \mathbb{R} \to \mathbb{R}$ with $v' \in C^1([0, 1])$ agreeing with
the unique fixed point of `fvpOp ζ ex41H` on $[0, 1]$ and satisfying the classical Caputo
differential equation $({}^C D_{0^+}^{2, \zeta} v)(t) = h(t, v(t))$ on $(0, 1)$ for
$1 < \zeta < 2$ (and $v''(t) = h(t, v(t))$ for $\zeta = 2$). -/
theorem ex41H_caputo_bvp_solution {ζ : ℝ} (hζ1 : 1 < ζ) (hζ2 : ζ ≤ 2) :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp ζ ex41H (by linarith) continuous_ex41H.continuousOn uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ),
        fvpOp ζ ex41H (by linarith) continuous_ex41H.continuousOn u = u → u = uStar) ∧
      ∃ v : ℝ → ℝ,
        ContDiff ℝ 1 v ∧
        ContDiffOn ℝ 1 (deriv v) (Icc 0 1) ∧
        (∀ t : Icc (0 : ℝ) 1, v t.1 = uStar t) ∧
        v 0 = 0 ∧
        (∫ s in (0 : ℝ)..1, v s) = deriv v 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) 1,
          (ζ < 2 ∧ caputoDerivOrder 2 ζ 0 v t = ex41H t (v t)) ∨
          (ζ = 2 ∧ deriv (deriv v) t = ex41H t (v t))) :=
  caputo_bvp_solution_contDiff2_of_c1 hζ1 hζ2 (by norm_num) (by norm_num)
    continuous_ex41H.continuousOn contDiff_ex41H (by simp [ex41H_def])
    (fun t _ _ _ hxy ↦ ex41H_mono t hxy)
    (fun t _ x y _ ↦ ex41H_lip t x y)

/-- Lower bound $\frac{9}{10} \le \Gamma(9 / 10 + 1)$ used for the numerical operator at
$\zeta = 0.9$ in Subsection 4.1. -/
theorem nine_tenths_le_gamma : (9 / 10 : ℝ) ≤ Real.Gamma ((9 / 10 : ℝ) + 1) := by
  have h1 : (9 / 10 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have h2 : (2 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hconv := Real.convexOn_Gamma.2 h1 h2
    (by norm_num : (0 : ℝ) ≤ 10 / 11) (by norm_num : (0 : ℝ) ≤ 1 / 11) (by norm_num)
  have hcomb : (10 / 11 : ℝ) * (9 / 10 : ℝ) + (1 / 11 : ℝ) * (2 : ℝ) = 1 := by norm_num
  simp only [smul_eq_mul] at hconv
  rw [hcomb, Real.Gamma_one, Real.Gamma_two] at hconv
  have hge1 : 1 ≤ Real.Gamma (9 / 10 : ℝ) := by linarith
  rw [Real.Gamma_add_one (by norm_num)]
  linarith

/-- **Subsection 4.1 numerical iteration ($\zeta = 0.9$, $u_0 = 0$)**: the fractional integral
operator `fvpOp (9 / 10) ex41H` has a unique fixed point $u^* \in C([0, 1], \mathbb{R})$ and the
Picard iterates $u_{n+1} = T u_n$ starting from $u_0 = 0$ converge uniformly to $u^*$. -/
theorem ex41H_zeta_nine_tenths_unique_fixedPoint :
    ∃ uStar : C(Icc (0 : ℝ) 1, ℝ),
      fvpOp (9 / 10) ex41H (by norm_num) continuous_ex41H.continuousOn uStar = uStar ∧
      (∀ u : C(Icc (0 : ℝ) 1, ℝ),
        fvpOp (9 / 10) ex41H (by norm_num) continuous_ex41H.continuousOn u = u → u = uStar) ∧
      Tendsto
        (fun n : ℕ ↦ (fvpOp (9 / 10) ex41H (by norm_num) continuous_ex41H.continuousOn)^[n] 0)
        atTop (nhds uStar) := by
  let T := fvpOp (9 / 10) ex41H (by norm_num) continuous_ex41H.continuousOn
  have hlip16 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ, x ≤ y →
      |ex41H t x - ex41H t y| ≤ (1 / 16 : ℝ) * |x - y| := by
    intro t _ x y _
    rw [ex41H_def, ex41H_def,
      show x / 16 + Real.sin t - (y / 16 + Real.sin t) = (x - y) / 16 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith [abs_nonneg (x - y)]
  have hrate : 3 * (1 / 16 : ℝ) / Real.Gamma ((9 / 10 : ℝ) + 1) ≤ 1 / 2 := by
    have hdiv : 3 * (1 / 16 : ℝ) / Real.Gamma ((9 / 10 : ℝ) + 1) ≤
        3 * (1 / 16 : ℝ) / (9 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) nine_tenths_le_gamma
    linarith
  have hcontr : IsTopRelContraction (· ≤ ·)
      (fun p : C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ) ↦ dist p.1 p.2) T := by
    refine ⟨1 / 2, by norm_num, by norm_num, fun u v _ ↦ ?_⟩
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
    exact (dist_fvpOp_le (by norm_num) continuous_ex41H.continuousOn (by norm_num) hlip16 u v).trans
      (mul_le_mul_of_nonneg_right hrate dist_nonneg)
  have h0_mem : (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ relSelfSet T (· ≤ ·) := by
    refine zero_mem_fvpOp_relSelfSet (by norm_num) continuous_ex41H.continuousOn fun t ht ↦ ?_
    rw [ex41H_def, zero_div, zero_add]
    exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.two_le_pi]))
  have hconn : IsRelConnected (relSymmClosure (· ≤ ·)) (Set.range T) := by
    rw [isRelConnected_iff_transGen]
    rintro u v _ _
    exact Relation.TransGen.tail
      (Relation.TransGen.single (Or.inr (inf_le_left (a := u) (b := v))))
      (Or.inl (inf_le_right (a := u) (b := v)))
  have hlip_cont : Continuous T :=
    LipschitzWith.continuous
      (K := ⟨3 * (1 / 16 : ℝ) / Real.Gamma ((9 / 10 : ℝ) + 1), by positivity⟩)
      (lipschitzWith_iff_dist_le_mul.mpr fun u v ↦
        dist_fvpOp_le (by norm_num) continuous_ex41H.continuousOn (by norm_num) hlip16 u v)
  obtain ⟨⟨uStar, hfix, huniq⟩, hpicard⟩ := ran_reurings_order_rel_fixedPoint_unique
    (Ω := C(Icc (0 : ℝ) 1, ℝ)) (S := T)
    ((isGComplete_dist_iff.mpr inferInstance).isGRelComplete _)
    (fvpOp_isMapClosed (by norm_num) continuous_ex41H.continuousOn
      (fun t _ _ _ hxy ↦ ex41H_mono t hxy))
    ⟨0, h0_mem⟩
    (Or.inl (isGRelContinuous_dist_of_continuous hlip_cont))
    hcontr hconn
  refine ⟨uStar, hfix, huniq, ?_⟩
  obtain ⟨w, hw_fix, hw_conv⟩ := hpicard 0 h0_mem
  have hwu : w = uStar := huniq w hw_fix
  rw [← hwu]
  exact hw_conv

/-- Any fixed point of `fvpOp ζ ex41H` for `ζ > 0` is nonzero (in fact strictly positive at
$r = 1$). -/
theorem ex41H_fixedPoint_ne_zero {ζ : ℝ} (hζ : 0 < ζ)
    {uStar : C(Icc (0 : ℝ) 1, ℝ)}
    (hfix : fvpOp ζ ex41H hζ continuous_ex41H.continuousOn uStar = uStar) :
    uStar ≠ 0 := by
  intro hzero
  subst hzero
  have h1 := DFunLike.congr_fun hfix ⟨1, zero_le_one, le_rfl⟩
  rw [fvpOp_apply, ContinuousMap.zero_apply] at h1
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ liftFun ex41H 0 t := fun t ht ↦ by
    rw [liftFun_def, clamp01_of_mem_Icc (Ioo_subset_Icc_self ht), ContinuousMap.zero_apply,
      ex41H_def, zero_div, zero_add]
    exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans (by linarith [Real.two_le_pi]))
  have hrl_nn : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ riemannLiouvilleIntegral ζ 0 (liftFun ex41H 0) s := fun s hs ↦
    riemannLiouvilleIntegral_nonneg hζ fun t ht ↦ hnonneg t ⟨ht.1, ht.2.trans_le hs.2⟩
  have hbdry_nn : 0 ≤ fvpBdryConst ζ ex41H 0 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one hrl_nn)
  have hrl_pos : 0 < riemannLiouvilleIntegral ζ 0 (liftFun ex41H 0) 1 := by
    let δ : ℝ := Real.sin (1 / 4) * min ((1 / 2 : ℝ) ^ (ζ - 1)) ((3 / 4 : ℝ) ^ (ζ - 1)) /
      Real.Gamma ζ
    have hsin_pos : 0 < Real.sin (1 / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hΓ : 0 < Real.Gamma ζ := Real.Gamma_pos_of_pos hζ
    have hδ : 0 < δ := by positivity
    let g : ℝ → ℝ := fun t ↦ if t ∈ Icc (1 / 4 : ℝ) (1 / 2) then δ else 0
    have hint_g : IntegrableOn g (Ioo 0 1) := by
      have hg_eq : EqOn g (Set.indicator (Icc (1 / 4 : ℝ) (1 / 2)) (fun _ ↦ δ)) (Ioo 0 1) :=
        fun t _ ↦ by simp [g, Set.indicator]
      refine IntegrableOn.congr_fun ?_ hg_eq.symm measurableSet_Ioo
      exact ((integrableOn_const (by simp : volume (Icc (1 / 4 : ℝ) (1 / 2)) ≠
        ⊤)).integrable_indicator
        measurableSet_Icc).integrableOn
    have hint_rl : IntegrableOn
        (fun t ↦ ((1 - t) ^ (ζ - 1) / Real.Gamma ζ) • liftFun ex41H 0 t) (Ioo 0 1) :=
      riemannLiouvilleIntegrable_iff.mp <| ContinuousOn.riemannLiouvilleIntegrable (a := 0) (x := 1)
        hζ (continuous_liftFun continuous_ex41H.continuousOn 0).continuousOn
    have hle : ∀ t ∈ Ioo (0 : ℝ) 1,
        g t ≤ ((1 - t) ^ (ζ - 1) / Real.Gamma ζ) • liftFun ex41H 0 t := by
      intro t ht
      rw [smul_eq_mul]
      by_cases ht_mem : t ∈ Icc (1 / 4 : ℝ) (1 / 2)
      · simp only [g, ht_mem, ↓reduceIte]
        have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        rw [liftFun_def, clamp01_of_mem_Icc ht_icc, ContinuousMap.zero_apply, ex41H_def,
          zero_div, zero_add]
        have hsin_le : Real.sin (1 / 4) ≤ Real.sin t :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
            ⟨by linarith [Real.two_le_pi, ht_mem.1],
              ht_mem.2.trans (by linarith [Real.two_le_pi])⟩
            ht_mem.1
        have hker_le : min ((1 / 2 : ℝ) ^ (ζ - 1)) ((3 / 4 : ℝ) ^ (ζ - 1)) ≤
            (1 - t) ^ (ζ - 1) := by
          rcases le_or_gt (ζ - 1) 0 with hneg | hpos
          · refine (min_le_right _ _).trans ?_
            exact Real.rpow_le_rpow_of_nonpos (by linarith [ht_mem.2])
              (by linarith [ht_mem.1]) hneg
          · refine (min_le_left _ _).trans ?_
            exact Real.rpow_le_rpow (by norm_num) (by linarith [ht_mem.2]) hpos.le
        have h1 : (min ((1 / 2 : ℝ) ^ (ζ - 1)) ((3 / 4 : ℝ) ^ (ζ - 1)) / Real.Gamma ζ) *
            Real.sin (1 / 4) ≤ ((1 - t) ^ (ζ - 1) / Real.Gamma ζ) * Real.sin t := by
          refine mul_le_mul (div_le_div_of_nonneg_right hker_le hΓ.le) hsin_le
            hsin_pos.le (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hΓ.le)
        linarith [show δ = (min ((1 / 2 : ℝ) ^ (ζ - 1)) ((3 / 4 : ℝ) ^ (ζ - 1)) / Real.Gamma ζ) *
          Real.sin (1 / 4) by dsimp [δ]; ring]
      · simp only [g, ht_mem, ↓reduceIte]
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hΓ.le)
          (hnonneg t ht)
    have hint_pos : 0 < ∫ t in Ioo (0 : ℝ) 1, g t := by
      have hg_ind : ∀ t : ℝ, g t = Set.indicator (Icc (1 / 4 : ℝ) (1 / 2)) (fun _ ↦ δ) t :=
        fun t ↦ by simp [g, Set.indicator]
      rw [setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ hg_ind t),
        MeasureTheory.setIntegral_indicator measurableSet_Icc,
        (inter_eq_right (s := Ioo (0 : ℝ) 1) (t := Icc (1 / 4 : ℝ) (1 / 2))).mpr
          (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by norm_num),
        smul_eq_mul]
      norm_num
      linarith
    rw [riemannLiouvilleIntegral_def]
    exact hint_pos.trans_le (MeasureTheory.setIntegral_mono_on hint_g hint_rl measurableSet_Ioo hle)
  linarith

/-- Unconditional nontrivial $C^2$ converse witness for `fvpOp_fixedPoint_of_caputo_bvp_solution`
at $\zeta = 2$, $h(t, x) = 1$, and $v(t) = t^2 / 2 + t / 3$ (satisfying $v(0) = 0$,
$\int_0^1 v(s)\, \mathrm{d}s = 1 / 3 = v'(0)$, $v''(t) = 1$, and $v(1) = 5 / 6 \ne 0$). -/
theorem fvpOp_fixedPoint_of_caputo_bvp_solution_witness :
    let h : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let v : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t / 3
    let u : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ v t.1, (by fun_prop : Continuous v).comp
      continuous_subtype_val⟩
    fvpOp 2 h (by norm_num) continuousOn_const u = u ∧ u ≠ 0 := by
  intro h v u
  have hv_c2 : ContDiff ℝ 2 v := ((contDiff_id.pow 2).div_const 2).add (contDiff_id.div_const 3)
  have hv0 : v 0 = 0 := by norm_num [v]
  have hdv_at : ∀ t : ℝ, HasDerivAt v (t + 1 / 3) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).div_const 2).add ((hasDerivAt_id' t).div_const 3)
    convert hd using 1
    ring
  have hdv_eq : deriv v = fun t : ℝ ↦ t + 1 / 3 := funext fun t ↦ (hdv_at t).deriv
  have hdv0 : deriv v 0 = 1 / 3 := by rw [hdv_eq]; norm_num
  have hv_int : (∫ s in (0 : ℝ)..1, v s) = deriv v 0 := by
    have h1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 / 2) volume 0 1 :=
      ((continuous_pow 2).div_const 2).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun s : ℝ ↦ s / 3) volume 0 1 :=
      (continuous_id.div_const 3).intervalIntegrable 0 1
    rw [show (∫ s in (0 : ℝ)..1, v s) =
        (∫ s in (0 : ℝ)..1, s ^ 2 / 2) + ∫ s in (0 : ℝ)..1, s / 3 from
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow, integral_id,
      hdv0]
    norm_num
  have hode : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((2 : ℝ) < 2 ∧ caputoDerivOrder 2 2 0 v t = h t (v t)) ∨
        ((2 : ℝ) = 2 ∧ deriv (deriv v) t = h t (v t)) := fun t _ ↦ by
    right
    refine ⟨rfl, ?_⟩
    rw [hdv_eq]
    have hd2 : HasDerivAt (fun s : ℝ ↦ s + 1 / 3) 1 t := (hasDerivAt_id' t).add_const (1 / 3)
    exact hd2.deriv
  refine ⟨fvpOp_fixedPoint_of_caputo_bvp_solution one_lt_two le_rfl continuousOn_const
    hv_c2 hv0 hv_int hode, ?_⟩
  intro hzero
  have hu1 := DFunLike.congr_fun hzero ⟨1, zero_le_one, le_rfl⟩
  simp only [u, v, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at hu1
  norm_num at hu1

end Subsection41

end Papers.arxiv_2509_10497
