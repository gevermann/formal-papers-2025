module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.BlackScholesTacklind
public import Papers.arxiv_2501_18721.CEVConvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sublinear Uniqueness ($\alpha \ge 1$) and Identity Payoff Solution

Formalization of Ekström--Tysk sublinear uniqueness for $\alpha \ge 1$, put-call parity and
bounded-difference uniqueness, and the closed-form identity payoff solution $x\,P(\nu, y(x)/(2t))$
for $\alpha > 1$ from Section 5.3 of Ekaterina A. Ladykova and Olga S. Rozanova, *On non-uniqueness
in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- `Papers.arxiv_2501_18721.cev_eq_zero_of_sublinear_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_of_sublinear_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_of_sublinear_closed_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_of_bounded_of_one_le`: Ekström--Tysk uniqueness
  ($\alpha \ge 1$).
- `Papers.arxiv_2501_18721.putPayoff`,
  `Papers.arxiv_2501_18721.callPayoff_eq_sub_add_putPayoff`: put payoff and put-call parity.
- `Papers.arxiv_2501_18721.cevIdSol`,
  `Papers.arxiv_2501_18721.cevIdSol_eq_cevConvolutionSol`,
  `Papers.arxiv_2501_18721.cevIdSol_lt_self`,
  `Papers.arxiv_2501_18721.cevIdSol_solvesCEVPDEOn`,
  `Papers.arxiv_2501_18721.cevIdSol_isCEVClosedCauchySol`: identity payoff solution
  ($\alpha > 1$).

## Source correspondence

- Theorems 4.1 and 4.3 (Section 5.3 sublinear growth bound,
  `main.tex` L380--411):
  `Papers.arxiv_2501_18721.cevIdSol`,
  `Papers.arxiv_2501_18721.cevIdSol_isCEVClosedCauchySol`,
  `Papers.arxiv_2501_18721.cev_eq_zero_of_sublinear_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_of_sublinear_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_of_sublinear_closed_of_one_le`,
  `Papers.arxiv_2501_18721.cev_eq_of_bounded_of_one_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set

/-! ### 1. Ekström--Tysk Sublinear Uniqueness ($\alpha \ge 1$) and Put Payoff -/

private def sublinearBarrier (lam δ eps s y : ℝ) : ℝ :=
  δ * Real.exp (lam * s) * y ^ (-(1 / 2 : ℝ)) + eps * y

private lemma hasDerivAt_sublinearBarrier_time (lam δ eps s y : ℝ) :
    HasDerivAt (fun τ ↦ sublinearBarrier lam δ eps τ y)
      (lam * δ * Real.exp (lam * s) * y ^ (-(1 / 2 : ℝ))) s :=
  (((((hasDerivAt_id' s).const_mul lam).exp.const_mul δ).mul_const
    (y ^ (-(1 / 2 : ℝ)))).add_const (eps * y)).congr_deriv (by ring)

private lemma hasDerivAt_sublinearBarrier_space {y : ℝ} (lam δ eps s : ℝ) (hy : 0 < y) :
    HasDerivAt (sublinearBarrier lam δ eps s)
      (δ * Real.exp (lam * s) * (-(1 / 2 : ℝ) * y ^ (-(3 / 2 : ℝ))) + eps) y :=
  ((((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy.ne')).congr_deriv
    (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num])).const_mul
      (δ * Real.exp (lam * s))).add ((hasDerivAt_id' y).const_mul eps)).congr_deriv (by ring)

private lemma hasDerivAt_deriv_sublinearBarrier_space {y : ℝ} (lam δ eps s : ℝ) (hy : 0 < y) :
    HasDerivAt (deriv (sublinearBarrier lam δ eps s))
      (δ * Real.exp (lam * s) * ((3 / 4 : ℝ) * y ^ (-(5 / 2 : ℝ)))) y := by
  have heq : deriv (sublinearBarrier lam δ eps s) =ᶠ[𝓝 y]
      fun u ↦ δ * Real.exp (lam * s) * (-(1 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ)) + eps := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    rw [(hasDerivAt_sublinearBarrier_space lam δ eps s hu).deriv]; ring
  exact ((((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hy.ne')).const_mul
    (δ * Real.exp (lam * s) * (-(1 / 2 : ℝ)))).add_const eps).congr_deriv
      (by rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring)).congr_of_eventuallyEq heq

private lemma sublinearBarrier_pde_le {σ α R δ eps s y : ℝ}
    (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hy : 0 < y) (hyR : y ≤ R) :
    let lam := (3 / 8 : ℝ) * σ ^ 2 * R ^ (2 * α - 2)
    (1 / 2 : ℝ) * σ ^ 2 * y ^ (2 * α) * deriv (deriv (sublinearBarrier lam δ eps s)) y ≤
      deriv (fun τ ↦ sublinearBarrier lam δ eps τ y) s := by
  intro lam
  rw [(hasDerivAt_deriv_sublinearBarrier_space lam δ eps s hy).deriv,
    (hasDerivAt_sublinearBarrier_time lam δ eps s y).deriv]
  have hpow : y ^ (2 * α) * y ^ (-(5 / 2 : ℝ)) = y ^ (2 * α - 2) * y ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
  have hmon : y ^ (2 * α - 2) ≤ R ^ (2 * α - 2) := Real.rpow_le_rpow hy.le hyR (by linarith)
  calc _ = (3 / 8 : ℝ) * σ ^ 2 * (y ^ (2 * α) * y ^ (-(5 / 2 : ℝ))) *
          (δ * Real.exp (lam * s)) := by ring
    _ = (3 / 8 : ℝ) * σ ^ 2 * y ^ (2 * α - 2) *
          (δ * Real.exp (lam * s) * y ^ (-(1 / 2 : ℝ))) := by rw [hpow]; ring
    _ ≤ (3 / 8 : ℝ) * σ ^ 2 * R ^ (2 * α - 2) *
          (δ * Real.exp (lam * s) * y ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- For $\sigma > 0$ and $\alpha \ge 1$, any classical CEV Cauchy solution with zero initial data
that is uniformly bounded on $(0, x_0)$ and uniformly sublinear at infinity ($|w(t, x)| \le f(x)$
with $f(x)/x \to 0$) vanishes identically on $[0, T] \times (0, \infty)$. -/
theorem cev_eq_zero_of_sublinear_of_one_le {σ α T : ℝ} {w : ℝ → ℝ → ℝ}
    (_hσ : 0 < σ) (hα : 1 ≤ α) (hw : IsCEVCauchySol σ α T (fun _ ↦ 0) w)
    (hw0 : ∃ M₀ x₀, 0 < x₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 x₀, |w t x| ≤ M₀)
    (hwf : ∃ f : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |w t x| ≤ f x) ∧
      Tendsto (fun x ↦ f x / x) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, w t x = 0 := by
  obtain ⟨hw_cont, hw_pde, hw_init⟩ := isCEVCauchySol_iff.mp hw
  obtain ⟨M₀, x₀, hx₀, hM₀⟩ := hw0; obtain ⟨f, hf_bd, hf_lim⟩ := hwf
  have hlt : ∀ t ∈ Set.Ico 0 T, ∀ x > 0, w t x = 0 := by
    intro t₀ ht₀ x hx
    rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
    · exact hw_init x hx
    have hR_bound : ∀ R > max x (max x₀ 1), |w t₀ x| ≤ (max (f R) 0 / R) * x := by
      intro R hR
      have hRx : x < R := (le_max_left _ _).trans_lt hR
      have hR_pos : 0 < R :=
        ((zero_lt_one.trans_le (le_max_right x₀ 1)).trans_le (le_max_right x _)).trans hR
      set lam := (3 / 8 : ℝ) * σ ^ 2 * R ^ (2 * α - 2); set eps := max (f R) 0 / R
      have heps_nn : 0 ≤ eps := div_nonneg (le_max_right _ _) hR_pos.le
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set K_bar := Real.exp (lam * t₀) * x ^ (-(1 / 2 : ℝ))
      set δ := ε / K_bar; set M₁ := max M₀ 1
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hM₁ : 0 < M₁ := zero_lt_one.trans_le (le_max_right M₀ 1)
      set a := min (min x x₀ / 2) ((δ / M₁) ^ 2)
      have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
      have ha_lt_min : a < min x x₀ := (min_le_left _ _).trans_lt (half_lt_self (lt_min hx hx₀))
      have ha_lt_x : a < x := ha_lt_min.trans_le (min_le_left _ _)
      have ha_M₀ : M₀ ≤ δ * a ^ (-(1 / 2 : ℝ)) := by
        have hsq : Real.sqrt a ≤ δ / M₁ := Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩
        have hdiv : M₀ ≤ δ / Real.sqrt a := (le_max_left M₀ 1).trans
          ((le_div_iff₀ (Real.sqrt_pos.mpr ha_pos)).mpr
            ((mul_le_mul_of_nonneg_left hsq hM₁.le).trans_eq (mul_div_cancel₀ _ hM₁.ne')))
        rwa [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ha_pos.le] at hdiv
      have hb_cont : ContinuousOn (Function.uncurry (sublinearBarrier lam δ eps))
          (Set.Icc 0 t₀ ×ˢ Set.Icc a R) :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_fst))).continuousOn.mul
          ((continuousOn_snd (s := Set.Icc 0 t₀ ×ˢ Set.Icc a R)).rpow_const
            fun p hp ↦ Or.inl (ha_pos.trans_le hp.2.1).ne')).add
          (continuousOn_const.mul continuousOn_snd)
      have hbar := cev_abs_le_barrier (w := w) (B_bar := sublinearBarrier lam δ eps)
        ht₀_pos (ha_lt_x.trans hRx) ha_pos.le zero_le_one le_rfl (by linarith [ht₀.2])
        (hw_cont.mono (Set.prod_mono le_rfl fun _ hy ↦ ha_pos.trans_le hy.1)) hw_pde hb_cont
        (fun s _ y _ ↦ (hasDerivAt_sublinearBarrier_time lam δ eps s y).differentiableAt)
        (fun s _ y hy ↦
          (hasDerivAt_sublinearBarrier_space lam δ eps s (ha_pos.trans hy.1)).differentiableAt)
        (fun s _ y hy ↦ (hasDerivAt_deriv_sublinearBarrier_space
          lam δ eps s (ha_pos.trans hy.1)).differentiableAt)
        (fun s _ y hy ↦ sublinearBarrier_pde_le hα hδ.le (ha_pos.trans hy.1) hy.2.le)
        (fun y hy ↦ by rw [hw_init y (ha_pos.trans_le hy.1), abs_zero])
        (fun y hy ↦ by
          rw [sublinearBarrier, mul_zero, Real.exp_zero, mul_one]
          exact add_nonneg (mul_nonneg hδ.le (Real.rpow_nonneg (ha_pos.trans_le hy.1).le _))
            (mul_nonneg heps_nn (ha_pos.trans_le hy.1).le))
        (fun s hs ↦ by
          rw [zero_add, one_mul, add_zero, sublinearBarrier]
          have h1 : δ * a ^ (-(1 / 2 : ℝ)) ≤ δ * Real.exp (lam * s) * a ^ (-(1 / 2 : ℝ)) := by
            have := Real.one_le_exp (mul_nonneg (by positivity : 0 ≤ lam) hs.1)
            calc _ = δ * 1 * a ^ (-(1 / 2 : ℝ)) := by ring
              _ ≤ _ := by gcongr
          linarith [hM₀ s ⟨hs.1, hs.2.trans ht₀.2.le⟩ a
            ⟨ha_pos, ha_lt_min.trans_le (min_le_right _ _)⟩, ha_M₀,
            mul_nonneg heps_nn ha_pos.le])
        (fun s hs ↦ by
          rw [zero_add, one_mul, add_zero, sublinearBarrier]
          have hfx : |w s R| ≤ eps * R := (hf_bd s ⟨hs.1, hs.2.trans ht₀.2.le⟩ R hR_pos).trans
            ((le_max_left (f R) 0).trans_eq (div_mul_cancel₀ _ hR_pos.ne').symm)
          linarith [mul_nonneg (mul_nonneg hδ.le (Real.exp_pos (lam * s)).le)
            (Real.rpow_nonneg hR_pos.le (-(1 / 2 : ℝ)))])
        t₀ ⟨ht₀_pos.le, le_rfl⟩ x ⟨ha_lt_x.le, hRx.le⟩
      rw [zero_add, one_mul, add_zero, sublinearBarrier] at hbar
      have hδK : δ * Real.exp (lam * t₀) * x ^ (-(1 / 2 : ℝ)) = ε := by
        simp only [δ, K_bar, mul_assoc]; exact div_mul_cancel₀ _ (by positivity)
      linarith
    have hlim : Tendsto (fun R ↦ (max (f R) 0 / R) * x) atTop (𝓝 0) := by
      have hmax : Tendsto (fun R ↦ max (f R / R) 0) atTop (𝓝 0) := by
        simpa using hf_lim.max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using (hmax.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
        rcases le_total (f R) 0 with hf | hf
        · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hf hR.le), max_eq_right hf, zero_div]
        · rw [max_eq_left (div_nonneg hf hR.le), max_eq_left hf])).mul_const x
    exact abs_eq_zero.mp (le_antisymm
      (ge_of_tendsto hlim ((eventually_gt_atTop _).mono fun R hR ↦ hR_bound R hR))
      (abs_nonneg _))
  intro t ht x hx
  rcases ht.2.lt_or_eq with ht_lt | rfl
  · exact hlt t ⟨ht.1, ht_lt⟩ x hx
  · rcases ht.1.eq_or_lt with h0 | hT
    · rw [← h0]; exact hw_init x hx
    have hcw : ContinuousWithinAt (fun s ↦ |w s x|) (Set.Ico 0 t) t :=
      (((hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, hx⟩) t ht).mono Ico_subset_Icc_self).abs
    exact abs_eq_zero.mp (le_antisymm (hcw.closure_le (by rw [closure_Ico hT.ne]; exact ht)
      continuousWithinAt_const fun s hs ↦ by rw [hlt s hs x hx, abs_zero]) (abs_nonneg _))

/-- For $\sigma > 0$ and $\alpha \ge 1$, two classical CEV Cauchy solutions sharing initial data
$\Phi$ that are each bounded near $0^+$ and uniformly sublinear at infinity coincide everywhere on
$[0, T] \times (0, \infty)$. -/
theorem cev_eq_of_sublinear_of_one_le {σ α T : ℝ} {Φ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 ≤ α)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hU0 : ∃ M₁ x₁, 0 < x₁ ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 x₁, |U t x| ≤ M₁)
    (hV0 : ∃ M₂ x₂, 0 < x₂ ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 x₂, |V t x| ≤ M₂)
    (hUf : ∃ f₁ : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |U t x| ≤ f₁ x) ∧
      Tendsto (fun x ↦ f₁ x / x) atTop (𝓝 0))
    (hVf : ∃ f₂ : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |V t x| ≤ f₂ x) ∧
      Tendsto (fun x ↦ f₂ x / x) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  obtain ⟨M₁, x₁, hx₁, hM₁⟩ := hU0; obtain ⟨M₂, x₂, hx₂, hM₂⟩ := hV0
  obtain ⟨f₁, hf₁_bd, hf₁_lim⟩ := hUf; obtain ⟨f₂, hf₂_bd, hf₂_lim⟩ := hVf
  refine fun t ht x hx ↦ sub_eq_zero.mp (cev_eq_zero_of_sublinear_of_one_le hσ hα
    (by simpa only [sub_self] using hU.sub hV)
    ⟨M₁ + M₂, min x₁ x₂, lt_min hx₁ hx₂, fun s hs y hy ↦ (abs_sub _ _).trans
      (add_le_add (hM₁ s hs y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩)
        (hM₂ s hs y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩))⟩
    ⟨fun y ↦ f₁ y + f₂ y,
      fun s hs y hy ↦ (abs_sub _ _).trans (add_le_add (hf₁_bd s hs y hy) (hf₂_bd s hs y hy)),
      by simpa [add_div] using hf₁_lim.add hf₂_lim⟩ t ht x hx)

private lemma isCEVClosedCauchySol_bdd_near_zero {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hU : IsCEVClosedCauchySol σ α T Φ U) :
    ∃ M₀ x₀, 0 < x₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ioo 0 x₀, |U t x| ≤ M₀ := by
  rcases lt_or_ge T 0 with hT | _
  · exact ⟨0, 1, one_pos, fun _ ht ↦ by linarith [ht.1, ht.2]⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (((isCEVClosedCauchySol_iff.mp hU).1.mono (Set.prod_mono le_rfl Set.Icc_subset_Ici_self)).abs)
  exact ⟨M₀, 1, one_pos, fun t ht x hx ↦ hM₀ ⟨(t, x), ⟨ht, ⟨hx.1.le, hx.2.le⟩⟩, rfl⟩⟩

/-- For $\sigma > 0$ and $\alpha \ge 1$, two closed-half-line CEV Cauchy solutions
`IsCEVClosedCauchySol σ α T Φ` with uniformly sublinear growth at infinity coincide everywhere on
$[0, T] \times [0, \infty)$. -/
theorem cev_eq_of_sublinear_closed_of_one_le {σ α T : ℝ} {Φ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 ≤ α)
    (hU : IsCEVClosedCauchySol σ α T Φ U) (hV : IsCEVClosedCauchySol σ α T Φ V)
    (hUf : ∃ f₁ : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |U t x| ≤ f₁ x) ∧
      Tendsto (fun x ↦ f₁ x / x) atTop (𝓝 0))
    (hVf : ∃ f₂ : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |V t x| ≤ f₂ x) ∧
      Tendsto (fun x ↦ f₂ x / x) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ≥ 0, U t x = V t x := by
  have heq := cev_eq_of_sublinear_of_one_le hσ hα hU.toIsCEVCauchySol hV.toIsCEVCauchySol
    (isCEVClosedCauchySol_bdd_near_zero hU) (isCEVClosedCauchySol_bdd_near_zero hV) hUf hVf
  intro t ht x hx
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hlim {W : ℝ → ℝ → ℝ} (hW : IsCEVClosedCauchySol σ α T Φ W) :
        Tendsto (W t) (𝓝[>] 0) (𝓝 (W t 0)) :=
      (((isCEVClosedCauchySol_iff.mp hW).1.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨ht, hy⟩) 0 le_rfl).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    exact tendsto_nhds_unique (hlim hU)
      ((hlim hV).congr'
        (Eventually.mono self_mem_nhdsWithin fun y (hy : 0 < y) ↦ (heq t ht y hy).symm))
  · exact heq t ht x hx_pos

/-- European put option payoff $\max(0, K - x)$ at strike $K$ and asset price $x$. -/
def putPayoff (K x : ℝ) : ℝ := max 0 (K - x)

/-- Unfolding formula for `putPayoff`. -/
theorem putPayoff_def (K x : ℝ) : putPayoff K x = max 0 (K - x) := by rfl

/-- Simp/grind unfolding formula for `putPayoff`. -/
@[simp, grind =]
theorem putPayoff_apply (K x : ℝ) : putPayoff K x = max 0 (K - x) := by rfl

/-- The put option payoff is everywhere nonnegative. -/
theorem putPayoff_nonneg (K x : ℝ) : 0 ≤ putPayoff K x := le_max_left 0 (K - x)

/-- For $x \ge 0$, the put option payoff is bounded above by the constant $\max(0, K)$. -/
theorem putPayoff_le_const {K x : ℝ} (hx : 0 ≤ x) : putPayoff K x ≤ max 0 K :=
  max_le (le_max_left 0 K) ((sub_le_self K hx).trans (le_max_right 0 K))

/-- Continuity of the put option payoff $x \mapsto \max(0, K - x)$ on $\mathbb{R}$. -/
theorem continuous_putPayoff (K : ℝ) : Continuous (putPayoff K) :=
  continuous_const.max (continuous_const.sub continuous_id)

/-- European put-call parity identity: $\max(0, x - K) = (x - K) + \max(0, K - x)$. -/
theorem callPayoff_eq_sub_add_putPayoff (K x : ℝ) :
    callPayoff K x = (x - K) + putPayoff K x := by
  rw [callPayoff_def, putPayoff_def]
  rcases le_total x K with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]; ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring

/-- For $\sigma > 0$ and $\alpha \ge 1$, two classical CEV Cauchy solutions sharing initial data
$\Phi$ whose difference is uniformly bounded on $[0, T] \times (0, \infty)$ coincide everywhere on
$[0, T] \times (0, \infty)$. -/
theorem cev_eq_of_bounded_of_one_le {σ α T M : ℝ} {Φ : ℝ → ℝ} {U V : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : 1 ≤ α)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hbd : ∀ t ∈ Set.Icc 0 T, ∀ x > 0, |U t x - V t x| ≤ M) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x :=
  fun t ht x hx ↦ sub_eq_zero.mp (cev_eq_zero_of_sublinear_of_one_le hσ hα
    (by simpa only [sub_self] using hU.sub hV) ⟨M, 1, one_pos, fun s hs y hy ↦ hbd s hs y hy.1⟩
    ⟨fun _ ↦ M, fun s hs y hy ↦ hbd s hs y hy,
      (tendsto_const_nhds (x := M)).div_atTop tendsto_id⟩ t ht x hx)

private lemma continuousAt_fellerCoord {σ α x : ℝ} (hx : 0 < x) :
    ContinuousAt (fellerCoord σ α) x := by
  rw [show fellerCoord σ α = fun z ↦ z ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
    funext fun z ↦ fellerCoord_def σ α z]
  exact (continuousAt_id.rpow_const (Or.inl hx.ne')).div_const _

private lemma continuousWithinAt_inter_eq {f : ℝ × ℝ → ℝ} {S₁ S₂ U : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hU : U ∈ 𝓝 p) (hEq : S₂ ∩ U = S₁) :
    ContinuousWithinAt f S₁ p ↔ ContinuousWithinAt f S₂ p := by
  rw [← hEq]; exact continuousWithinAt_inter hU

private lemma ici_prod_ioi_eq_union :
    Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) =
      ({(0 : ℝ)} ×ˢ Set.Ioi 0) ∪ (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  ext ⟨s, z⟩
  exact ⟨fun ⟨hs, hz⟩ ↦ (Set.mem_Ici.mp hs).eq_or_lt.elim
    (fun h ↦ Or.inl ⟨h.symm, hz⟩) (fun h ↦ Or.inr ⟨h, hz⟩),
    fun h ↦ h.elim (fun ⟨hs, hz⟩ ↦ ⟨hs.ge, hz⟩) fun ⟨hs, hz⟩ ↦ ⟨hs.le, hz⟩⟩

/-! ### 2. Closed-Form Identity Payoff Convolution `cevIdSol` ($\alpha > 1$) -/

/-- Closed-form CEV convolution solution for the identity payoff $\Phi(x) = x$ in the
supercritical regime $\alpha > 1$, given for $t > 0$ and $x > 0$ by
$x\,P(\nu, y(x)/(2t))$ with $\nu = 1 / (2(\alpha - 1)) > 0$. -/
def cevIdSol (σ α t x : ℝ) : ℝ :=
  if t ≤ 0 then x
  else if x ≤ 0 then 0
  else x * TauCeti.regularizedGamma (fellerNu α) (fellerCoord σ α x / (2 * t))

/-- Unfolding formula for `cevIdSol`. -/
theorem cevIdSol_def (σ α t x : ℝ) :
    cevIdSol σ α t x =
      if t ≤ 0 then x
      else if x ≤ 0 then 0
      else x * TauCeti.regularizedGamma (fellerNu α) (fellerCoord σ α x / (2 * t)) := by rfl

/-- Simp/grind unfolding formula for `cevIdSol`. -/
@[simp, grind =]
theorem cevIdSol_apply (σ α t x : ℝ) :
    cevIdSol σ α t x =
      if t ≤ 0 then x
      else if x ≤ 0 then 0
      else x * TauCeti.regularizedGamma (fellerNu α) (fellerCoord σ α x / (2 * t)) := by rfl

/-- Evaluation of `cevIdSol` for $t \le 0$. -/
theorem cevIdSol_of_nonpos_time (σ α : ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    cevIdSol σ α t x = x := by simp [ht]

/-- Evaluation of `cevIdSol` for $t > 0$ and $x \le 0$. -/
theorem cevIdSol_of_pos_of_nonpos (σ α : ℝ) {t x : ℝ} (ht : 0 < t) (hx : x ≤ 0) :
    cevIdSol σ α t x = 0 := by simp [not_le.mpr ht, hx]

/-- Evaluation of `cevIdSol` for $t > 0$ and $x > 0$. -/
theorem cevIdSol_of_pos_of_pos (σ α : ℝ) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    cevIdSol σ α t x =
      x * TauCeti.regularizedGamma (fellerNu α) (fellerCoord σ α x / (2 * t)) := by
  simp [not_le.mpr ht, not_le.mpr hx]

/-- At $x = 0$, `cevIdSol σ α t 0 = 0` for every $t \in \mathbb{R}$. -/
theorem cevIdSol_zero_right (σ α t : ℝ) : cevIdSol σ α t 0 = 0 := by
  by_cases ht : t ≤ 0 <;> simp [ht]

/-- For $\sigma > 0$, $\alpha > 1$, $t > 0$, and $x > 0$, `cevIdSol σ α t x` equals the
fundamental-solution convolution `cevConvolutionSol σ α id t x`. -/
theorem cevIdSol_eq_cevConvolutionSol {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    cevIdSol σ α t x = cevConvolutionSol σ α id t x := by
  rw [cevIdSol_of_pos_of_pos σ α ht hx]
  exact (cevConvolutionSol_id_eq_of_one_lt hσ hα ht hx).symm

/-- For $\alpha > 1$, $t > 0$, and $x > 0$, `cevIdSol σ α t x < x`, showing it is a second
solution distinct from the stationary solution $U_{\mathrm{st}}(t, x) = x$. -/
theorem cevIdSol_lt_self {σ α t x : ℝ} (_hα : 1 < α) (ht : 0 < t) (hx : 0 < x) :
    cevIdSol σ α t x < x := by
  rw [cevIdSol_of_pos_of_pos σ α ht hx]
  exact mul_lt_of_lt_one_right hx (TauCeti.regularizedGamma_lt_one _ _)

private noncomputable def fellerIdSol (α t y : ℝ) : ℝ :=
  y ^ (-fellerNu α) * TauCeti.regularizedGamma (fellerNu α) (y / (2 * t))

private lemma fellerIdSol_solvesFellerEqOn {α : ℝ} (hα : 1 < α) :
    SolvesFellerEqOn 2 0 (fellerBackwardC α) (Set.Ioi 0) (fellerIdSol α) := by
  set ν := fellerNu α
  have hν : 0 < ν := fellerNu_pos hα
  have hgam : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  intro t (ht : 0 < t) y (hy : 0 < y)
  have ht2 : 0 < 2 * t := by positivity
  have hgam_x {u : ℝ} (hu : 0 < u) :
      HasDerivAt (fun w ↦ TauCeti.regularizedGamma ν (w / (2 * t)))
        (u ^ (ν - 1) * (2 * t) ^ (-ν) * Real.exp (-u / (2 * t)) / Real.Gamma ν) u := by
    refine ((TauCeti.hasDerivAt_regularizedGamma hν (by positivity : 0 < u / (2 * t))).comp u
      ((hasDerivAt_id' u).div_const (2 * t))).congr_deriv ?_
    rw [Real.div_rpow hu.le ht2.le, div_eq_mul_inv (u ^ (ν - 1)), ← Real.rpow_neg ht2.le,
      show -(u / (2 * t)) = -u / (2 * t) by ring,
      show (2 * t) ^ (-(ν - 1)) = (2 * t) ^ (-ν) * (2 * t) by
        rw [show -(ν - 1) = -ν + 1 by ring, Real.rpow_add ht2, Real.rpow_one]]
    field_simp [ht.ne', hgam]
  have hdt : HasDerivAt (fun s ↦ fellerIdSol α s y)
      (-((2 * t) ^ (-ν) * Real.exp (-y / (2 * t)) / Real.Gamma ν) / t) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ y / (2 * s)) (-y / (2 * t ^ 2)) t :=
      (((hasDerivAt_inv ht.ne').const_mul (y / 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by field_simp [ht.ne'])
    refine (((TauCeti.hasDerivAt_regularizedGamma hν (by positivity)).comp t harg).const_mul
      (y ^ (-ν))).congr_deriv ?_
    have hy1 : y ^ (-ν) * y ^ (ν - 1) * y = 1 := by
      nth_rw 3 [← Real.rpow_one y]
      rw [← Real.rpow_add hy, ← Real.rpow_add hy, show -ν + (ν - 1) + 1 = 0 by ring, Real.rpow_zero]
    rw [Real.div_rpow hy.le ht2.le, div_eq_mul_inv (y ^ (ν - 1)), ← Real.rpow_neg ht2.le,
      show -(y / (2 * t)) = -y / (2 * t) by ring,
      show (2 * t) ^ (-(ν - 1)) = (2 * t) ^ (-ν) * (2 * t) by
        rw [show -(ν - 1) = -ν + 1 by ring, Real.rpow_add ht2, Real.rpow_one]]
    calc y ^ (-ν) * (y ^ (ν - 1) * ((2 * t) ^ (-ν) * (2 * t)) * Real.exp (-y / (2 * t)) /
          Real.Gamma ν * (-y / (2 * t ^ 2)))
        = -(y ^ (-ν) * y ^ (ν - 1) * y) * ((2 * t) ^ (-ν) * (2 * t)) *
            Real.exp (-y / (2 * t)) / Real.Gamma ν / (2 * t ^ 2) := by ring
      _ = _ := by rw [hy1]; field_simp [ht.ne', hgam]
  have hdy_fn {u : ℝ} (hu : 0 < u) : HasDerivAt (fellerIdSol α t)
      (-ν * u ^ (-ν - 1) * TauCeti.regularizedGamma ν (u / (2 * t)) +
        u⁻¹ * ((2 * t) ^ (-ν) * Real.exp (-u / (2 * t)) / Real.Gamma ν)) u := by
    refine ((Real.hasDerivAt_rpow_const (p := -ν) (Or.inl hu.ne')).mul
      (hgam_x hu)).congr_deriv ?_
    have hu1 : u ^ (-ν) * u ^ (ν - 1) = u⁻¹ := by
      rw [← Real.rpow_add hu, show -ν + (ν - 1) = -1 by ring, Real.rpow_neg_one]
    calc _ = -ν * u ^ (-ν - 1) * TauCeti.regularizedGamma ν (u / (2 * t)) +
          (u ^ (-ν) * u ^ (ν - 1)) *
            ((2 * t) ^ (-ν) * Real.exp (-u / (2 * t)) / Real.Gamma ν) := by ring
      _ = _ := by rw [hu1]
  have hdy := hdy_fn hy
  have hd2y : HasDerivAt (deriv (fellerIdSol α t))
      (ν * (ν + 1) * y ^ (-ν - 2) * TauCeti.regularizedGamma ν (y / (2 * t)) -
        (ν + 1) * (y ^ 2)⁻¹ * ((2 * t) ^ (-ν) * Real.exp (-y / (2 * t)) / Real.Gamma ν) -
        (2 * t * y)⁻¹ * ((2 * t) ^ (-ν) * Real.exp (-y / (2 * t)) / Real.Gamma ν)) y := by
    have hp1 : HasDerivAt (fun u : ℝ ↦ -ν * u ^ (-ν - 1)) (ν * (ν + 1) * y ^ (-ν - 2)) y :=
      ((Real.hasDerivAt_rpow_const (p := -ν - 1) (Or.inl hy.ne')).const_mul (-ν)).congr_deriv
        (by rw [show -ν - 1 - 1 = -ν - 2 by ring]; ring)
    have hexp : HasDerivAt (fun u : ℝ ↦ (2 * t) ^ (-ν) * Real.exp (-u / (2 * t)) / Real.Gamma ν)
        ((2 * t) ^ (-ν) * (Real.exp (-y / (2 * t)) * (-(1 / (2 * t)))) / Real.Gamma ν) y :=
      ((((hasDerivAt_id' y).neg.div_const (2 * t)).congr_deriv (by ring)).exp.const_mul
        ((2 * t) ^ (-ν))).div_const (Real.Gamma ν)
    refine (((hp1.mul (hgam_x hy)).add ((hasDerivAt_inv hy.ne').mul hexp)).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hy) fun u hu ↦ (hdy_fn hu).deriv)
    have hy2 : y ^ (-ν - 1) * y ^ (ν - 1) = (y ^ 2)⁻¹ := by
      rw [← Real.rpow_add hy, show (-ν - 1) + (ν - 1) = -((2 : ℕ) : ℝ) by ring,
        Real.rpow_neg hy.le, Real.rpow_natCast]
    set E := (2 * t) ^ (-ν) * Real.exp (-y / (2 * t)) / Real.Gamma ν
    calc _ = ν * (ν + 1) * y ^ (-ν - 2) * TauCeti.regularizedGamma ν (y / (2 * t)) +
          (-ν * (y ^ (-ν - 1) * y ^ (ν - 1)) * E) +
          (-(y ^ 2)⁻¹ * E + y⁻¹ * ((2 * t) ^ (-ν) *
            (Real.exp (-y / (2 * t)) * (-(1 / (2 * t)))) / Real.Gamma ν)) := by dsimp only [E]; ring
      _ = _ := by rw [hy2]; dsimp only [E]; field_simp [hy.ne', ht.ne', hgam]; ring
  refine ⟨hdt.differentiableAt, hdy.differentiableAt, hd2y.differentiableAt, ?_⟩
  rw [hdt.deriv, hdy.deriv, hd2y.deriv, fellerBackwardC_eq_two_mul hα.ne']
  have hrel : y * y ^ (-ν - 2) = y ^ (-ν - 1) := by
    nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_add hy]; congr 1; ring
  set E := (2 * t) ^ (-ν) * Real.exp (-y / (2 * t)) / Real.Gamma ν
  have hkill : (2 * ν * (ν + 1) * (y * y ^ (-ν - 2) - y ^ (-ν - 1))) *
      TauCeti.regularizedGamma ν (y / (2 * t)) = 0 := by rw [hrel, sub_self, mul_zero, zero_mul]
  calc -E / t = 0 - E / t := by ring
    _ = (2 * ν * (ν + 1) * (y * y ^ (-ν - 2) - y ^ (-ν - 1))) *
          TauCeti.regularizedGamma ν (y / (2 * t)) - E / t := by rw [hkill]
    _ = _ := by field_simp [hy.ne', ht.ne']; ring

/-- For $\sigma > 0$ and $\alpha > 1$, `cevIdSol σ α` solves the forward zero-rate CEV PDE on
$(0, \infty) \times (0, \infty)$. -/
theorem cevIdSol_solvesCEVPDEOn {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    SolvesCEVPDEOn σ α (Set.Ioi 0) (cevIdSol σ α) := by
  have hA : 0 < σ ^ 2 * (1 - α) ^ 2 :=
    mul_pos (sq_pos_of_pos hσ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.ne))
  set C_inv := (σ ^ 2 * (1 - α) ^ 2) ^ (-fellerNu α)
  have hcomp := ((solvesCEVPDEOn_comp_fellerCoord_iff hσ hα.ne').mpr
    (fellerIdSol_solvesFellerEqOn hα)).const_mul C_inv
  have hEq : ∀ t > 0, ∀ x > 0, cevIdSol σ α t x = C_inv * fellerIdSol α t (fellerCoord σ α x) := by
    intro t ht x hx
    have hinv : x = C_inv * fellerCoord σ α x ^ (-fellerNu α) := by
      calc x = fellerInvCoord σ α (fellerCoord σ α x) :=
            (fellerInvCoord_fellerCoord hσ hα.ne' hx).symm
        _ = (σ ^ 2 * (1 - α) ^ 2 * fellerCoord σ α x) ^ (-fellerNu α) := by
            rw [fellerInvCoord_def, show 1 / (2 * (1 - α)) = -fellerNu α by rw [fellerNu_def]; ring]
        _ = _ := Real.mul_rpow hA.le (fellerCoord_pos hσ hα.ne' hx).le
    rw [cevIdSol_of_pos_of_pos σ α ht hx, fellerIdSol]; nth_rw 1 [hinv]; ring
  rw [solvesCEVPDEOn_iff] at hcomp ⊢
  intro t ht x hx
  obtain ⟨hdt, hdx, hdxx, hpde⟩ := hcomp t ht x hx
  have ht_nhds : (fun s ↦ cevIdSol σ α s x) =ᶠ[𝓝 t]
      fun s ↦ C_inv * fellerIdSol α s (fellerCoord σ α x) :=
    Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ hEq s hs x hx
  have hx_nhds : cevIdSol σ α t =ᶠ[𝓝 x] fun z ↦ C_inv * fellerIdSol α t (fellerCoord σ α z) :=
    Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ hEq t ht z hz
  refine ⟨hdt.congr_of_eventuallyEq ht_nhds, hdx.congr_of_eventuallyEq hx_nhds,
    hdxx.congr_of_eventuallyEq hx_nhds.deriv, ?_⟩
  rw [ht_nhds.deriv_eq, hpde, cevOp_def, cevOp_def, hx_nhds.deriv.deriv_eq]

private lemma continuousOn_cevIdSol_Ici {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) :
    ContinuousOn (Function.uncurry (cevIdSol σ α)) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  set ν := fellerNu α
  have hν : 0 < ν := fellerNu_pos hα
  intro ⟨t, x⟩ ⟨ht, hx⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [ContinuousWithinAt]; dsimp only [Function.uncurry]; rw [cevIdSol_zero_right]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (continuousAt_snd.continuousWithinAt.tendsto :
        Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (t, 0)) (𝓝 0))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall ?_))
    rintro ⟨s, z⟩ ⟨_, (hz : 0 ≤ z)⟩
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry]
    rcases le_or_gt s 0 with hs | hs
    · rw [cevIdSol_of_nonpos_time σ α hs, abs_of_nonneg hz]
    · rcases hz.eq_or_lt with rfl | hz_pos
      · simp
      · rw [cevIdSol_of_pos_of_pos σ α hs hz_pos,
          abs_of_nonneg (mul_nonneg hz_pos.le (TauCeti.regularizedGamma_nonneg _ _))]
        exact mul_le_of_le_one_right hz_pos.le (TauCeti.regularizedGamma_le_one _ _)
  · have hinter : ContinuousWithinAt (Function.uncurry (cevIdSol σ α))
        (Set.Ici 0 ×ˢ Set.Ioi 0) (t, x) ↔
        ContinuousWithinAt (Function.uncurry (cevIdSol σ α)) (Set.Ici 0 ×ˢ Set.Ici 0) (t, x) :=
      continuousWithinAt_inter_eq ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hx_pos⟩)
        (by ext ⟨s, z⟩; exact ⟨fun ⟨⟨hs, _⟩, _, hz⟩ ↦ ⟨hs, hz⟩,
          fun ⟨hs, hz⟩ ↦ ⟨⟨hs, hz.le⟩, trivial, hz⟩⟩)
    rw [← hinter]
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · let G : ℝ × ℝ → ℝ := fun p ↦
        if p.1 ≤ 0 then 1 else TauCeti.regularizedGamma ν (fellerCoord σ α p.2 / (2 * p.1))
      have hG0 : ContinuousWithinAt G ({(0 : ℝ)} ×ˢ Set.Ioi 0) (0, x) := by
        rw [ContinuousWithinAt, show G (0, x) = 1 by simp [G]]
        exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ⟨s, _⟩ ⟨hs, _⟩ ↦
          by simp [G, (Set.mem_singleton_iff.mp hs).le])
      have hGpos : ContinuousWithinAt G (Set.Ioi 0 ×ˢ Set.Ioi 0) (0, x) := by
        have hden : Tendsto (fun p : ℝ × ℝ ↦ (2 * p.1)⁻¹)
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using ((continuousAt_fst (p := ((0, x) : ℝ × ℝ))).const_mul
                (2 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds,
             eventually_nhdsWithin_of_forall fun _ hp ↦ mul_pos two_pos hp.1⟩)
        have harg : Tendsto (fun p : ℝ × ℝ ↦ fellerCoord σ α p.2 / (2 * p.1))
            (𝓝[Set.Ioi 0 ×ˢ Set.Ioi 0] (0, x)) atTop :=
          (((continuousAt_fellerCoord hx_pos).comp
              continuousAt_snd).continuousWithinAt.tendsto.pos_mul_atTop
            (fellerCoord_pos hσ hα.ne' hx_pos) hden).congr fun p ↦ (div_eq_mul_inv _ _).symm
        rw [ContinuousWithinAt, show G (0, x) = 1 by simp [G]]
        exact ((TauCeti.tendsto_regularizedGamma_atTop hν).comp harg).congr'
          (eventually_nhdsWithin_of_forall fun ⟨s, _⟩ ⟨hs, _⟩ ↦ by simp [G, not_le.mpr hs])
      have hG_cont : ContinuousWithinAt G (Set.Ici 0 ×ˢ Set.Ioi 0) (0, x) := by
        rw [ici_prod_ioi_eq_union]; exact hG0.union hGpos
      rw [ContinuousWithinAt]; dsimp only [Function.uncurry]
      rw [cevIdSol_of_nonpos_time σ α le_rfl]
      refine ((continuousAt_snd.continuousWithinAt.tendsto.mul hG_cont.tendsto).congr'
        (eventually_nhdsWithin_of_forall fun ⟨s, z⟩ ⟨_, hz⟩ ↦ by
          dsimp only [Function.uncurry, G]; split_ifs with hs
          · rw [cevIdSol_of_nonpos_time σ α hs, mul_one]
          · rw [cevIdSol_of_pos_of_pos σ α (not_le.mp hs) hz])).trans_eq (by simp [G])
    · have harg : ContinuousAt (fun p : ℝ × ℝ ↦ fellerCoord σ α p.2 / (2 * p.1)) (t, x) :=
        ((continuousAt_fellerCoord hx_pos).comp continuousAt_snd).div
          (continuousAt_const.mul continuousAt_fst) (by positivity)
      have hcont :=
        continuousAt_snd.mul ((TauCeti.continuous_regularizedGamma ν).continuousAt.comp harg)
      have heq : Function.uncurry (cevIdSol σ α) =ᶠ[𝓝 (t, x)]
          fun p : ℝ × ℝ ↦ p.2 * TauCeti.regularizedGamma ν (fellerCoord σ α p.2 / (2 * p.1)) := by
        filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨ht_pos, hx_pos⟩] with ⟨s, z⟩ ⟨hs, hz⟩
        exact cevIdSol_of_pos_of_pos σ α hs hz
      exact (hcont.congr heq.symm).continuousWithinAt

/-- For $\sigma > 0$ and $\alpha > 1$, `cevIdSol σ α` is a closed-half-line classical CEV Cauchy
solution with identity initial data $\Phi(x) = x$ on $[0, T] \times [0, \infty)$. -/
theorem cevIdSol_isCEVClosedCauchySol {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) (T : ℝ) :
    IsCEVClosedCauchySol σ α T id (cevIdSol σ α) :=
  isCEVClosedCauchySol_iff.mpr
    ⟨(continuousOn_cevIdSol_Ici hσ hα).mono (Set.prod_mono Set.Icc_subset_Ici_self le_rfl),
     (cevIdSol_solvesCEVPDEOn hσ hα).mono Set.Ioo_subset_Ioi_self,
     fun x _ ↦ cevIdSol_of_nonpos_time σ α le_rfl x⟩

end Papers.arxiv_2501_18721

end
