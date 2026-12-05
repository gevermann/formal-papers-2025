module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18772.DiscreteInverseScaling
public import Papers.arxiv_2510_18772.HyperviscosityConsistency
public import Papers.arxiv_2510_18772.PropositionOneCounterexamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# End-to-End Discrete RBF-FD Hyperviscosity Consistency and Order Preservation

Formalization under standard Lean axioms of the wired discrete polyharmonic spline RBF-FD
hyperviscosity consistency and order-preservation bounds (`\label{eq:hyperviscScaling}`) for
Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun, and Gregor Kosec, *Adaptive hyperviscosity
stabilisation for the RBF-FD method in solving advection-dominated transport equations*
(`arXiv:2510.18772`, Subsection 3.2, lines 414–438).

## Main declarations

- `abs_iteratedLaplacian_le_wkp_iteratedGradient`: pointwise $W^{2\alpha,\infty}(\Omega)$ control
  $|\Delta^\alpha f(x)| \le d^\alpha \|\nabla^{2\alpha} u\|_{L^\infty(\Omega)}$ on open $\Omega$.
- `discreteL2Norm_hyperviscosityGamma_split_le`: three-way triangle splitting of
  $\|\gamma(c) D_h^{\mathrm{hip}} u_h\|_h$.
- `rbffd_hyperviscosity_stabilisation_le_of_lt`, `rbffd_hyperviscosity_stabilisation_le_of_le`:
  end-to-end discrete RBF-FD hyperviscosity $O(h^p + h^{m+1} + h^{2\alpha})$ consistency bounds on
  $u_h \in V_h$ under reduced ($m < 2\alpha < k$) and full ($2\alpha \le m, 2\alpha < k$)
  polynomial augmentation.
- `order_preservation_conditions_iff`, `hyperviscosity_scaling_le_pow_of_le`,
  `rbffd_hyperviscosity_order_preservation_of_lt`: equivalence of $\alpha \ge p / 2$,
  $m \ge p - 1$ with $O(h^p)$ accuracy preservation.
- `not_exists_hyperviscosity_order_of_two_mul_lt`: sharpness of the $2\alpha$ accuracy ceiling.
- `rbffd_hyperviscosity_reducedAugmentation_witness`: joint non-vacuity witness on quintic PHS
  ($k = 5$), biharmonic hyperviscosity ($\alpha = 2$), and reduced quadratic augmentation ($m = 2$).

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`):
  Subsection 3.2 three-way triangle splitting (lines 415–421), hyperviscosity consistency bound
  `\label{eq:hyperviscScaling}` (lines 427–434), and order-preservation criteria
  $\alpha \ge p / 2$, $m \ge p - 1$ and $2\alpha$ accuracy ceiling (lines 434–436).
-/

public section

namespace Papers.arxiv_2510_18772

open Filter Function InnerProductSpace Laplacian MeasureTheory RadialBasis Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Pointwise Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma even_pow_nonneg (a : ℝ) (α : ℕ) : 0 ≤ a ^ (2 * α) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg a) α

/-! ### 1. Pointwise $W^{2\alpha,\infty}(\Omega)$ Control and End-to-End Consistency Bounds -/

private lemma le_of_continuousOn_of_ae_le {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    {g : Euc d → ℝ} (hg : ContinuousOn g Ω) {M : ℝ} (hae : ∀ᵐ y ∂volume.restrict Ω, g y ≤ M)
    {x : Euc d} (hx : x ∈ Ω) : g x ≤ M := by
  by_contra hlt; push Not at hlt
  have hcont_at : ContinuousAt g x := hg.continuousAt (hΩ.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem (hΩ.mem_nhds hx) (hcont_at.eventually (isOpen_Ioi.mem_nhds hlt)))
  have hsub : Metric.ball x r ⊆ {y | ¬ g y ≤ M} := fun y hy hle ↦ not_lt_of_ge hle (hball y hy).2
  have hzero : (volume.restrict Ω) (Metric.ball x r) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left (fun y hy ↦ (hball y hy).1)] at hzero
  exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne' hzero

/-- **Pointwise $W^{2\alpha,\infty}(\Omega)$ control of $\Delta^\alpha f$** ($1 \le \alpha$,
$2\alpha \le s$): for $u \in W^{s,\infty}(\Omega)$ represented a.e. on open $\Omega$ by
$f \in C^{2\alpha}(\Omega)$, every $x \in \Omega$ satisfies
$|\Delta^\alpha f(x)| \le d^\alpha \|\nabla^{2\alpha} u\|_{L^\infty(\Omega)}$. -/
theorem abs_iteratedLaplacian_le_wkp_iteratedGradient {d α s : ℕ} (hα : 1 ≤ α) (hs : 2 * α ≤ s)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : TauCeti.Wkp volume Ω ⊤ s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ (2 * α : ℕ) f Ω)
    (hu : (TauCeti.Wkp.value s u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    |iteratedLaplacian α f x| ≤
      (d : ℝ) ^ α *
        ‖TauCeti.Wkp.iteratedGradient (2 * α - 1)
          (wkpDropOrder (by omega : (2 * α - 1) + 1 ≤ s) u)‖ := by
  have hk0 : (2 * α - 1) + 1 = 2 * α := by omega
  let u_lap := wkpDropOrder (by omega : (2 * α - 1) + 1 ≤ s) u
  have hu_lap :
      (TauCeti.Wkp.value ((2 * α - 1) + 1) u_lap : Euc d → ℝ) =ᵐ[volume.restrict Ω] f := by
    rw [value_wkpDropOrder]; exact hu
  have hf_lap : ContDiffOn ℝ (((2 * α - 1) + 1 : ℕ) : WithTop ℕ∞) f Ω := by rwa [hk0]
  have hae_eq := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn (2 * α - 1) u_lap hf_lap hu_lap
  have hae_le : ∀ᵐ y ∂volume.restrict Ω,
      ‖iteratedFDeriv ℝ (2 * α) f y‖ ≤ ‖TauCeti.Wkp.iteratedGradient (2 * α - 1) u_lap‖ := by
    filter_upwards [hae_eq,
      MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.Wkp.iteratedGradient (2 * α - 1) u_lap)]
      with y hy hnorm
    have hchain : ‖TauCeti.iteratedGradientChain f (2 * α - 1) y‖ =
        ‖iteratedFDeriv ℝ (2 * α) f y‖ :=
      (TauCeti.norm_iteratedGradientChain f (2 * α - 1) y).trans
        (congrArg (fun j ↦ ‖iteratedFDeriv ℝ j f y‖) hk0)
    rwa [← hchain, ← hy]
  have hcont_it : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ (2 * α) f y‖) Ω := by
    have hcongr : EqOn (fun y ↦ ‖iteratedFDeriv ℝ (2 * α) f y‖)
        (fun y ↦ ‖iteratedFDerivWithin ℝ (2 * α) f Ω y‖) Ω :=
      fun y hy ↦ congrArg norm (iteratedFDerivWithin_of_isOpen (2 * α) Ω.isOpen hy).symm
    exact (continuous_norm.comp_continuousOn
      (hf.continuousOn_iteratedFDerivWithin le_rfl Ω.isOpen.uniqueDiffOn)).congr hcongr
  exact (abs_iteratedLaplacian_le_norm_iteratedFDeriv (hf.contDiffAt (Ω.isOpen.mem_nhds hx))).trans
    (mul_le_mul_of_nonneg_left (le_of_continuousOn_of_ae_le Ω.isOpen hcont_it hae_le hx)
      (by positivity))

private lemma closedBall_zero_regular (d : ℕ) {r : ℝ} (hr : 0 < r) :
    IsCompact (Metric.closedBall (0 : Euc d) r) ∧
      (Metric.closedBall (0 : Euc d) r).Nonempty ∧
      Metric.closedBall (0 : Euc d) r ⊆ closure (interior (Metric.closedBall (0 : Euc d) r)) := by
  refine ⟨isCompact_closedBall 0 r, ⟨0, Metric.mem_closedBall_self hr.le⟩, fun y hy ↦ ?_⟩
  have hy_norm : ‖y‖ ≤ r := by simpa using hy
  refine mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • y, fun n ↦ ?_, ?_⟩
  · refine interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hy_norm (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_right hlt1 hr).trans_eq (one_mul r))
  · have hcoef : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) :=
        funext fun n ↦ by
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [heq]; simpa using hsub
    simpa using hcoef.smul (tendsto_const_nhds (x := y))

/-- **Three-way triangle splitting of the discrete hyperviscosity stabilisation term**
(`arXiv:2510.18772`, Subsection 3.2, lines 417–421). -/
theorem discreteL2Norm_hyperviscosityGamma_split_le {ν : Type*} [Fintype ν] {volΩ : ℝ}
    (hvol : 0 ≤ volΩ) (α : ℕ) (c h : ℝ) (D_hip : Matrix ν ν ℝ) (u_h v_interp w_exact : ν → ℝ) :
    discreteL2Norm volΩ (hyperviscosityGamma α c h • (D_hip *ᵥ u_h)) ≤
      |c| * h ^ (2 * α) *
        (discreteL2Norm volΩ (D_hip *ᵥ u_h - D_hip *ᵥ v_interp) +
          discreteL2Norm volΩ (D_hip *ᵥ v_interp - w_exact) + discreteL2Norm volΩ w_exact) := by
  have hgamma : |hyperviscosityGamma α c h| = |c| * h ^ (2 * α) := by
    rw [hyperviscosityGamma_def, abs_mul, abs_of_nonneg (even_pow_nonneg h α)]
  have htel : D_hip *ᵥ u_h =
      (D_hip *ᵥ u_h - D_hip *ᵥ v_interp) + (D_hip *ᵥ v_interp - w_exact) + w_exact := by ext; simp
  have htri : discreteL2Norm volΩ (D_hip *ᵥ u_h) ≤
      discreteL2Norm volΩ (D_hip *ᵥ u_h - D_hip *ᵥ v_interp) +
        discreteL2Norm volΩ (D_hip *ᵥ v_interp - w_exact) + discreteL2Norm volΩ w_exact := by
    conv_lhs => rw [htel]
    exact (discreteL2Norm_add_le hvol _ _).trans
      (add_le_add (discreteL2Norm_add_le hvol _ _) le_rfl)
  rw [discreteL2Norm_smul, hgamma]
  exact mul_le_mul_of_nonneg_left htri (mul_nonneg (abs_nonneg c) (even_pow_nonneg h α))

private lemma discreteL2Norm_hyperviscosityGamma_stabilisation_le_aux {ν : Type*} [Fintype ν]
    {volΩ : ℝ} (hvol : 0 ≤ volΩ) {α p m : ℕ} {c h C_inv C_sol C₁ C₂ G_m G_aux M_lap : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hC_inv : 0 ≤ C_inv) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hG_m : 0 ≤ G_m) (hG_aux : 0 ≤ G_aux) (hM_lap : 0 ≤ M_lap) (D_hip : Matrix ν ν ℝ)
    (u_h v_interp w_exact : ν → ℝ)
    (hinv : discreteL2Norm volΩ (D_hip *ᵥ u_h - D_hip *ᵥ v_interp) ≤
      C_inv * (h⁻¹) ^ (2 * α) * discreteL2Norm volΩ (u_h - v_interp))
    (hsol : discreteL2Norm volΩ (u_h - v_interp) ≤ C_sol * h ^ p)
    (herr : ∀ j, |(D_hip *ᵥ v_interp) j - w_exact j| ≤
      C₁ * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * G_m + C₂ * h * G_aux)
    (hlap : ∀ j, |w_exact j| ≤ M_lap) :
    discreteL2Norm volΩ (hyperviscosityGamma α c h • (D_hip *ᵥ u_h)) ≤
      (|c| * C_inv * C_sol) * h ^ p + (|c| * Real.sqrt volΩ * C₁ * G_m) * h ^ (m + 1) +
        (|c| * Real.sqrt volΩ * (C₂ * G_aux + M_lap)) * h ^ (2 * α) := by
  have ht1 : discreteL2Norm volΩ (D_hip *ᵥ u_h - D_hip *ᵥ v_interp) ≤
      C_inv * C_sol * ((h⁻¹) ^ (2 * α) * h ^ p) :=
    hinv.trans ((mul_le_mul_of_nonneg_left hsol
      (mul_nonneg hC_inv (even_pow_nonneg h⁻¹ α))).trans_eq (by ring))
  let M_err : ℝ := C₁ * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * G_m + C₂ * h * G_aux
  have hM_err : 0 ≤ M_err := add_nonneg (mul_nonneg (mul_nonneg hC₁ (zpow_nonneg hh.le _)) hG_m)
    (mul_nonneg (mul_nonneg hC₂ hh.le) hG_aux)
  have ht2 : discreteL2Norm volΩ (D_hip *ᵥ v_interp - w_exact) ≤
      Real.sqrt volΩ * (C₁ * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * G_m + C₂ * G_aux) :=
    (discreteL2Norm_le_sqrt_vol_mul hvol hM_err herr).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (by nlinarith [mul_nonneg hC₂ hG_aux]))
        (Real.sqrt_nonneg _))
  have ht3 := discreteL2Norm_le_sqrt_vol_mul hvol hM_lap hlap
  have hcancel1 : h ^ (2 * α) * ((h⁻¹) ^ (2 * α) * h ^ p) = h ^ p := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul]
  have hcancel2 : h ^ (2 * α) * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) = h ^ (m + 1) := by
    rw [← zpow_natCast h (2 * α), ← zpow_add₀ hh.ne',
      show ((2 * α : ℕ) : ℤ) + ((m : ℤ) + 1 - (2 * α : ℤ)) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  refine (discreteL2Norm_hyperviscosityGamma_split_le hvol α c h D_hip u_h v_interp
    w_exact).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3)
    (mul_nonneg (abs_nonneg c) (even_pow_nonneg h α))).trans_eq ?_
  linear_combination |c| * C_inv * C_sol * hcancel1 + |c| * Real.sqrt volΩ * C₁ * G_m * hcancel2

/-- **End-to-end discrete RBF-FD hyperviscosity consistency under reduced augmentation**
($m < 2\alpha < k$ odd, $1 \le \alpha$; `arXiv:2510.18772`, Subsection 3.2,
`\label{eq:hyperviscScaling}`): for any finite catalog of unisolvent reference stencils
`xHat : ∀ t : τ, ι t → ℝ^d` inside $B(0, R)$ and overlap bound `M_col`, there exist
$(h, N, u, u_h)$-independent constants $K_{\mathrm{inv}}, K_1, K_2 \ge 0$ such that on every
scattered node set $X_h \subset \Omega$ ($0 < h \le 1$) matching the template catalog, every
$u \in W^{2\alpha+1,\infty}(\Omega) \cap C^{2\alpha}(\Omega)$ and every RBF-FD trial approximation
$u_h \in V_h$ with $\|u_h - I_h u\|_h \le C_{\mathrm{sol}} h^p$ satisfy both the matrix-vector
identity $(\gamma \Delta^\alpha u_h)(X_j) = (\gamma D_h^{\mathrm{hip}} \mathbf{u}_h)_j$ and the
$O(h^p + h^{m+1} + h^{2\alpha})$ stabilisation bound. -/
theorem rbffd_hyperviscosity_stabilisation_le_of_lt {d k m α p : ℕ} {τ : Type*} [Finite τ]
    {ι : τ → Type*} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (hk : Odd k) (hα : 1 ≤ α) (hαk : 2 * α < k) (hm : m < 2 * α)
    {xHat : ∀ t : τ, ι t → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ t : τ, IsUnit (phsSaddleMatrix d k m (xHat t)))
    {R : ℝ} (hR : 0 < R) (M_col : ℕ)
    (hxR : ∀ (t : τ) (i : ι t), ‖xHat t i‖ < R) :
    ∃ K_inv K₁ K₂ : ℝ, 0 ≤ K_inv ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {volΩ : ℝ}, 0 ≤ volΩ →
        ∀ {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]
          {X_h : ν → EuclideanSpace ℝ (Fin d)}, Function.Injective X_h →
          ∀ (S_h : ν → Finset ν), (∀ j : ν, j ∈ S_h j) →
            ∀ (tpl : ν → τ) (e : ∀ j : ν, S_h j ≃ ι (tpl j)) (c : ℝ) {h C_sol : ℝ},
              0 < h → h ≤ 1 →
              (∀ (j : ν) (r : S_h j), X_h r.1 = X_h j + h • xHat (tpl j) (e j r)) →
              (∀ j : ν, Metric.ball (X_h j) (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
              (∀ i : ν, (Finset.univ.filter fun j : ν ↦ i ∈ S_h j).card ≤ M_col) →
              ∀ (u : TauCeti.Wkp volume Ω ⊤ (2 * α + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
                ContDiffOn ℝ (2 * α : ℕ) f Ω →
                (TauCeti.Wkp.value (2 * α + 1) u :
                  EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
                ∀ {u_h : EuclideanSpace ℝ (Fin d) → ℝ},
                  u_h ∈ rbffdTrialSpace d k m X_h S_h (nearestNode X_h) →
                  discreteL2Norm volΩ
                    (fun j ↦ u_h (X_h j) -
                      globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j)) ≤
                    C_sol * h ^ p →
                  let D_hip := rbffdMatrix d k m X_h S_h (nearestNode X_h) (iteratedLaplacian α)
                  let G_m := ‖TauCeti.Wkp.iteratedGradient m
                    (wkpDropOrder (by omega : m + 1 ≤ 2 * α + 1) u)‖
                  let G_high := ‖TauCeti.Wkp.iteratedGradient (2 * α) u‖
                  let G_lap := ‖TauCeti.Wkp.iteratedGradient (2 * α - 1)
                    (wkpDropOrder (by omega : (2 * α - 1) + 1 ≤ 2 * α + 1) u)‖
                  (fun j ↦ hyperviscosityGamma α c h * iteratedLaplacian α u_h (X_h j)) =
                      hyperviscosityGamma α c h • (D_hip *ᵥ fun i ↦ u_h (X_h i)) ∧
                    discreteL2Norm volΩ
                        (fun j ↦ hyperviscosityGamma α c h * iteratedLaplacian α u_h (X_h j)) ≤
                      (|c| * K_inv * C_sol) * h ^ p +
                        (|c| * Real.sqrt volΩ * K₁ * G_m) * h ^ (m + 1) +
                        (|c| * Real.sqrt volΩ * (K₂ * G_high + (d : ℝ) ^ α * G_lap)) *
                          h ^ (2 * α) := by
  classical
  cases nonempty_fintype τ
  let KHat : Set (Euc d) := Metric.closedBall 0 (R / 2)
  obtain ⟨hK_comp, hK_ne, hK_reg⟩ := closedBall_zero_regular d (half_pos hR)
  have hKR : ∀ y ∈ KHat, ‖y‖ < R := fun y hy ↦
    (by simpa [KHat] using hy : ‖y‖ ≤ R / 2).trans_lt (half_lt_self hR)
  have hloc := fun t : τ ↦ abs_iteratedLaplacian_globalPhsInterp_sub_le_of_lt hk hαk hm
    hK_comp hK_ne hK_reg (hunit t) hR hKR (hxR t)
  let c₁_of : τ → ℝ := fun t ↦ (hloc t).choose
  let c₂_of : τ → ℝ := fun t ↦ (hloc t).choose_spec.choose
  have hc₁_spec := fun t : τ ↦ (hloc t).choose_spec.choose_spec
  let M_row : ℝ :=
    ∑ t : τ, ∑ i : ι t, |iteratedLaplacian α (phsCardinalBasis d k m (xHat t) i) 0|
  let K_inv : ℝ := Real.sqrt (M_col : ℝ) * M_row
  let K₁ : ℝ := ∑ t : τ, c₁_of t
  let K₂ : ℝ := ∑ t : τ, c₂_of t
  have hM_row_nn : 0 ≤ M_row := Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK_inv_nn : 0 ≤ K_inv := mul_nonneg (Real.sqrt_nonneg _) hM_row_nn
  have hK₁_nn : 0 ≤ K₁ := Finset.sum_nonneg fun t _ ↦ (hc₁_spec t).1
  have hK₂_nn : 0 ≤ K₂ := Finset.sum_nonneg fun t _ ↦ (hc₁_spec t).2.1
  refine ⟨K_inv, K₁, K₂, hK_inv_nn, hK₁_nn, hK₂_nn,
    fun {Ω volΩ} hvol {ν} _ _ _ {X_h} hX S_h hcenter tpl e c {h C_sol}
      hh hh1 hsten hball hcol u {f} hf hu {u_h} hu_h hsol ↦ ?_⟩
  intro D_hip G_m G_high G_lap
  have hσ : ∀ j : ν, nearestNode X_h (X_h j) = j := fun j ↦
    nearestNode_eq_of_mem_openVoronoiCell hX (Metric.self_mem_openVoronoiCell (Set.range X_h) _)
  have hunit_loc : ∀ j : ν, IsUnit (phsSaddleMatrix d k m (fun r : S_h j ↦ xHat (tpl j) (e j r))) :=
    fun j ↦ (isUnit_phsSaddleMatrix_comp_equiv (e j) (xHat (tpl j))).mpr (hunit (tpl j))
  have hunit_Xh : ∀ j : ν, IsUnit (phsSaddleMatrix d k m (fun r : S_h j ↦ X_h r.1)) := fun j ↦ by
    rw [show (fun r : S_h j ↦ X_h r.1) = fun r : S_h j ↦ X_h j + h • xHat (tpl j) (e j r)
      from funext (hsten j)]
    exact (isUnit_phsSaddleMatrix_homothety_iff hk hh.ne' (X_h j) _).mpr (hunit_loc j)
  obtain ⟨v_raw, rfl⟩ :=
    (mem_rbffdTrialSpace_iff_exists_rbffdTrialFunction d k m X_h S_h (nearestNode X_h)).mp hu_h
  let u_vec : ν → ℝ := fun i ↦
    rbffdTrialFunction d k m X_h S_h (nearestNode X_h) v_raw (X_h i)
  have hv_eq : v_raw = u_vec := funext fun i ↦
    (rbffdTrialFunction_node (hσ i) (hcenter i) (hunit_Xh i) v_raw).symm
  let v_interp : ν → ℝ := fun i ↦ f (X_h i)
  let w_exact : ν → ℝ := fun i ↦ iteratedLaplacian α f (X_h i)
  have hI_node : ∀ j : ν, globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j) = f (X_h j) :=
    fun j ↦ by
      rw [globalPhsInterp_eq_rbffdTrialFunction]
      exact rbffdTrialFunction_node (hσ j) (hcenter j) (hunit_Xh j) v_interp
  have hmat_eq : (fun j ↦ hyperviscosityGamma α c h *
      iteratedLaplacian α (rbffdTrialFunction d k m X_h S_h (nearestNode X_h) v_raw) (X_h j)) =
      hyperviscosityGamma α c h • (D_hip *ᵥ u_vec) := by
    ext j; rw [hv_eq, iteratedLaplacian_rbffdTrialFunction_node_eq_mulVec hk hαk hX S_h u_vec j,
      Pi.smul_apply, smul_eq_mul]
  refine ⟨hmat_eq, ?_⟩
  rw [hmat_eq]
  have hrow_card : ∀ j : ν, ∑ r : S_h j,
      |iteratedLaplacian α (phsCardinalBasis d k m (fun r : S_h j ↦ xHat (tpl j) (e j r)) r) 0| ≤
      M_row := fun j ↦ by
    have hcomp : ∀ r : S_h j,
        phsCardinalBasis d k m (fun s : S_h j ↦ xHat (tpl j) (e j s)) r =
          phsCardinalBasis d k m (xHat (tpl j)) (e j r) :=
      phsCardinalBasis_comp_equiv (e j) (hunit (tpl j))
    simp_rw [hcomp]
    rw [Equiv.sum_comp (e j) fun i ↦
      |iteratedLaplacian α (phsCardinalBasis d k m (xHat (tpl j)) i) 0|]
    exact Finset.single_le_sum
      (f := fun t : τ ↦ ∑ i : ι t, |iteratedLaplacian α (phsCardinalBasis d k m (xHat t) i) 0|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (tpl j))
  have hinv := discreteL2Norm_rbffdMatrix_iteratedLaplacian_sub_le (α := α) hvol hk hX S_h hh.ne'
    hunit_loc hsten hrow_card (fun i ↦ Nat.cast_le.mpr (hcol i)) u_vec v_interp
  have hsol' : discreteL2Norm volΩ (u_vec - v_interp) ≤ C_sol * h ^ p := by
    have hu_sub : u_vec - v_interp =
        fun j ↦ rbffdTrialFunction d k m X_h S_h (nearestNode X_h) v_raw (X_h j) -
          globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j) :=
      funext fun j ↦ by simp only [Pi.sub_apply, u_vec, v_interp, hI_node]
    rw [hu_sub]; exact hsol
  have herr : ∀ j : ν, |(D_hip *ᵥ v_interp) j - w_exact j| ≤
      K₁ * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * G_m + K₂ * h * G_high := fun j ↦ by
    have hXΩ : X_h j ∈ Ω := hball j (Metric.mem_ball_self (mul_pos hh hR))
    have hopen : X_h j ∈ Metric.openVoronoiCell (Set.range X_h) (X_h j) :=
      Metric.self_mem_openVoronoiCell (Set.range X_h) (X_h j)
    have hcd_I : ContDiffAt ℝ (2 * α : ℕ)
        (globalPhsInterp d k m X_h S_h (nearestNode X_h) f) (X_h j) :=
      (contDiffAt_globalPhsInterp_of_mem_openVoronoiCell hk hX S_h f hopen).of_le
        (by exact_mod_cast (by omega : 2 * α ≤ k - 1))
    have hcd_f : ContDiffAt ℝ (2 * α : ℕ) f (X_h j) := hf.contDiffAt (Ω.isOpen.mem_nhds hXΩ)
    have hsub_eq : (D_hip *ᵥ v_interp) j - w_exact j =
        iteratedLaplacian α (globalPhsInterp d k m X_h S_h (nearestNode X_h) f - f) (X_h j) := by
      rw [← iteratedLaplacian_globalPhsInterp_node_eq_mulVec hk hαk hX S_h f j,
        (iteratedLaplacian_sub_nhds (m := α) hcd_I hcd_f).eq_of_nhds, Pi.sub_apply]
    have hx_mem : X_h j ∈ ((fun y ↦ X_h j + h • y) '' KHat) ∩
        Metric.openVoronoiCell (Set.range X_h) (X_h j) :=
      ⟨⟨0, Metric.mem_closedBall_self (half_pos hR).le, by simp⟩, hopen⟩
    have hbound_j := (hc₁_spec (tpl j)).2.2 hX S_h j (e j) hh (hsten j) (hball j) u hf hu
      (X_h j) hx_mem
    have hc₁_le : c₁_of (tpl j) ≤ K₁ :=
      Finset.single_le_sum (fun t _ ↦ (hc₁_spec t).1) (Finset.mem_univ (tpl j))
    have hc₂_le : c₂_of (tpl j) ≤ K₂ :=
      Finset.single_le_sum (fun t _ ↦ (hc₁_spec t).2.1) (Finset.mem_univ (tpl j))
    rw [hsub_eq]
    refine hbound_j.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₁_le (zpow_nonneg hh.le _)) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc₂_le hh.le) (norm_nonneg _)
  have hlap : ∀ j : ν, |w_exact j| ≤ (d : ℝ) ^ α * G_lap := fun j ↦
    abs_iteratedLaplacian_le_wkp_iteratedGradient hα (by omega : 2 * α ≤ 2 * α + 1) u hf hu
      (hball j (Metric.mem_ball_self (mul_pos hh hR)))
  exact discreteL2Norm_hyperviscosityGamma_stabilisation_le_aux hvol hh hh1 hK_inv_nn hK₁_nn hK₂_nn
    (norm_nonneg _) (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)) D_hip
    u_vec v_interp w_exact hinv hsol' herr hlap

/-- **End-to-end discrete RBF-FD hyperviscosity consistency under full augmentation**
($2\alpha \le m$, $2\alpha < k$ odd, $1 \le \alpha$): requires only
$u \in W^{m+1,\infty}(\Omega) \cap C^m(\Omega)$, with zero companion $W^{2\alpha+1,\infty}$ term. -/
theorem rbffd_hyperviscosity_stabilisation_le_of_le {d k m α p : ℕ} {τ : Type*} [Finite τ]
    {ι : τ → Type*} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (hk : Odd k) (hα : 1 ≤ α) (hαk : 2 * α < k) (hαm : 2 * α ≤ m)
    {xHat : ∀ t : τ, ι t → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ t : τ, IsUnit (phsSaddleMatrix d k m (xHat t)))
    {R : ℝ} (hR : 0 < R) (M_col : ℕ)
    (hxR : ∀ (t : τ) (i : ι t), ‖xHat t i‖ < R) :
    ∃ K_inv K_high : ℝ, 0 ≤ K_inv ∧ 0 ≤ K_high ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {volΩ : ℝ}, 0 ≤ volΩ →
        ∀ {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]
          {X_h : ν → EuclideanSpace ℝ (Fin d)}, Function.Injective X_h →
          ∀ (S_h : ν → Finset ν), (∀ j : ν, j ∈ S_h j) →
            ∀ (tpl : ν → τ) (e : ∀ j : ν, S_h j ≃ ι (tpl j)) (c : ℝ) {h C_sol : ℝ},
              0 < h → h ≤ 1 →
              (∀ (j : ν) (r : S_h j), X_h r.1 = X_h j + h • xHat (tpl j) (e j r)) →
              (∀ j : ν, Metric.ball (X_h j) (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
              (∀ i : ν, (Finset.univ.filter fun j : ν ↦ i ∈ S_h j).card ≤ M_col) →
              ∀ (u : TauCeti.Wkp volume Ω ⊤ (m + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
                ContDiffOn ℝ (m : ℕ) f Ω →
                (TauCeti.Wkp.value (m + 1) u :
                  EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
                ∀ {u_h : EuclideanSpace ℝ (Fin d) → ℝ},
                  u_h ∈ rbffdTrialSpace d k m X_h S_h (nearestNode X_h) →
                  discreteL2Norm volΩ
                    (fun j ↦ u_h (X_h j) -
                      globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j)) ≤
                    C_sol * h ^ p →
                  let D_hip := rbffdMatrix d k m X_h S_h (nearestNode X_h) (iteratedLaplacian α)
                  let G_m := ‖TauCeti.Wkp.iteratedGradient m u‖
                  let G_lap := ‖TauCeti.Wkp.iteratedGradient (2 * α - 1)
                    (wkpDropOrder (by omega : (2 * α - 1) + 1 ≤ m + 1) u)‖
                  (fun j ↦ hyperviscosityGamma α c h * iteratedLaplacian α u_h (X_h j)) =
                      hyperviscosityGamma α c h • (D_hip *ᵥ fun i ↦ u_h (X_h i)) ∧
                    discreteL2Norm volΩ
                        (fun j ↦ hyperviscosityGamma α c h * iteratedLaplacian α u_h (X_h j)) ≤
                      (|c| * K_inv * C_sol) * h ^ p +
                        (|c| * Real.sqrt volΩ * K_high * G_m) * h ^ (m + 1) +
                        (|c| * Real.sqrt volΩ * ((d : ℝ) ^ α * G_lap)) * h ^ (2 * α) := by
  classical
  cases nonempty_fintype τ
  let KHat : Set (Euc d) := {(0 : Euc d)}
  have hKR : ∀ y ∈ KHat, ‖y‖ < R := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy, norm_zero]; exact hR
  have hloc := fun t : τ ↦ abs_iteratedLaplacian_globalPhsInterp_sub_le_of_le hk hαk hαm
    (hunit t) isCompact_singleton hR hKR (hxR t)
  let ch_of : τ → ℝ := fun t ↦ (hloc t).choose
  have hch_spec := fun t : τ ↦ (hloc t).choose_spec
  let M_row : ℝ :=
    ∑ t : τ, ∑ i : ι t, |iteratedLaplacian α (phsCardinalBasis d k m (xHat t) i) 0|
  let K_inv : ℝ := Real.sqrt (M_col : ℝ) * M_row
  let K_high : ℝ := ∑ t : τ, ch_of t
  have hM_row_nn : 0 ≤ M_row := Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK_inv_nn : 0 ≤ K_inv := mul_nonneg (Real.sqrt_nonneg _) hM_row_nn
  have hK_high_nn : 0 ≤ K_high := Finset.sum_nonneg fun t _ ↦ (hch_spec t).1
  refine ⟨K_inv, K_high, hK_inv_nn, hK_high_nn,
    fun {Ω volΩ} hvol {ν} _ _ _ {X_h} hX S_h hcenter tpl e c {h C_sol}
      hh hh1 hsten hball hcol u {f} hf hu {u_h} hu_h hsol ↦ ?_⟩
  intro D_hip G_m G_lap
  have hσ : ∀ j : ν, nearestNode X_h (X_h j) = j := fun j ↦
    nearestNode_eq_of_mem_openVoronoiCell hX (Metric.self_mem_openVoronoiCell (Set.range X_h) _)
  have hunit_loc : ∀ j : ν, IsUnit (phsSaddleMatrix d k m (fun r : S_h j ↦ xHat (tpl j) (e j r))) :=
    fun j ↦ (isUnit_phsSaddleMatrix_comp_equiv (e j) (xHat (tpl j))).mpr (hunit (tpl j))
  have hunit_Xh : ∀ j : ν, IsUnit (phsSaddleMatrix d k m (fun r : S_h j ↦ X_h r.1)) := fun j ↦ by
    rw [show (fun r : S_h j ↦ X_h r.1) = fun r : S_h j ↦ X_h j + h • xHat (tpl j) (e j r)
      from funext (hsten j)]
    exact (isUnit_phsSaddleMatrix_homothety_iff hk hh.ne' (X_h j) _).mpr (hunit_loc j)
  obtain ⟨v_raw, rfl⟩ :=
    (mem_rbffdTrialSpace_iff_exists_rbffdTrialFunction d k m X_h S_h (nearestNode X_h)).mp hu_h
  let u_vec : ν → ℝ := fun i ↦
    rbffdTrialFunction d k m X_h S_h (nearestNode X_h) v_raw (X_h i)
  have hv_eq : v_raw = u_vec := funext fun i ↦
    (rbffdTrialFunction_node (hσ i) (hcenter i) (hunit_Xh i) v_raw).symm
  let v_interp : ν → ℝ := fun i ↦ f (X_h i)
  let w_exact : ν → ℝ := fun i ↦ iteratedLaplacian α f (X_h i)
  have hI_node : ∀ j : ν, globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j) = f (X_h j) :=
    fun j ↦ by
      rw [globalPhsInterp_eq_rbffdTrialFunction]
      exact rbffdTrialFunction_node (hσ j) (hcenter j) (hunit_Xh j) v_interp
  have hmat_eq : (fun j ↦ hyperviscosityGamma α c h *
      iteratedLaplacian α (rbffdTrialFunction d k m X_h S_h (nearestNode X_h) v_raw) (X_h j)) =
      hyperviscosityGamma α c h • (D_hip *ᵥ u_vec) := by
    ext j; rw [hv_eq, iteratedLaplacian_rbffdTrialFunction_node_eq_mulVec hk hαk hX S_h u_vec j,
      Pi.smul_apply, smul_eq_mul]
  refine ⟨hmat_eq, ?_⟩
  rw [hmat_eq]
  have hrow_card : ∀ j : ν, ∑ r : S_h j,
      |iteratedLaplacian α (phsCardinalBasis d k m (fun r : S_h j ↦ xHat (tpl j) (e j r)) r) 0| ≤
      M_row := fun j ↦ by
    have hcomp : ∀ r : S_h j,
        phsCardinalBasis d k m (fun s : S_h j ↦ xHat (tpl j) (e j s)) r =
          phsCardinalBasis d k m (xHat (tpl j)) (e j r) :=
      phsCardinalBasis_comp_equiv (e j) (hunit (tpl j))
    simp_rw [hcomp]
    rw [Equiv.sum_comp (e j) fun i ↦
      |iteratedLaplacian α (phsCardinalBasis d k m (xHat (tpl j)) i) 0|]
    exact Finset.single_le_sum
      (f := fun t : τ ↦ ∑ i : ι t, |iteratedLaplacian α (phsCardinalBasis d k m (xHat t) i) 0|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (tpl j))
  have hinv := discreteL2Norm_rbffdMatrix_iteratedLaplacian_sub_le (α := α) hvol hk hX S_h hh.ne'
    hunit_loc hsten hrow_card (fun i ↦ Nat.cast_le.mpr (hcol i)) u_vec v_interp
  have hsol' : discreteL2Norm volΩ (u_vec - v_interp) ≤ C_sol * h ^ p := by
    have hu_sub : u_vec - v_interp =
        fun j ↦ rbffdTrialFunction d k m X_h S_h (nearestNode X_h) v_raw (X_h j) -
          globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j) :=
      funext fun j ↦ by simp only [Pi.sub_apply, u_vec, v_interp, hI_node]
    rw [hu_sub]; exact hsol
  have hf_2α : ContDiffOn ℝ (2 * α : ℕ) f Ω := hf.of_le (by exact_mod_cast hαm)
  have herr : ∀ j : ν, |(D_hip *ᵥ v_interp) j - w_exact j| ≤
      K_high * h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) * G_m + 0 * h * 0 := fun j ↦ by
    have hXΩ : X_h j ∈ Ω := hball j (Metric.mem_ball_self (mul_pos hh hR))
    have hopen : X_h j ∈ Metric.openVoronoiCell (Set.range X_h) (X_h j) :=
      Metric.self_mem_openVoronoiCell (Set.range X_h) (X_h j)
    have hcd_I : ContDiffAt ℝ (2 * α : ℕ)
        (globalPhsInterp d k m X_h S_h (nearestNode X_h) f) (X_h j) :=
      (contDiffAt_globalPhsInterp_of_mem_openVoronoiCell hk hX S_h f hopen).of_le
        (by exact_mod_cast (by omega : 2 * α ≤ k - 1))
    have hcd_f : ContDiffAt ℝ (2 * α : ℕ) f (X_h j) := hf_2α.contDiffAt (Ω.isOpen.mem_nhds hXΩ)
    have hsub_eq : (D_hip *ᵥ v_interp) j - w_exact j =
        iteratedLaplacian α (globalPhsInterp d k m X_h S_h (nearestNode X_h) f - f) (X_h j) := by
      rw [← iteratedLaplacian_globalPhsInterp_node_eq_mulVec hk hαk hX S_h f j,
        (iteratedLaplacian_sub_nhds (m := α) hcd_I hcd_f).eq_of_nhds, Pi.sub_apply]
    have hx_mem : X_h j ∈ ((fun y ↦ X_h j + h • y) '' KHat) ∩
        Metric.openVoronoiCell (Set.range X_h) (X_h j) := ⟨⟨0, rfl, by simp⟩, hopen⟩
    have hbound_j := (hch_spec (tpl j)).2 hX S_h j (e j) hh (hsten j) (hball j) u hf hu
      (X_h j) hx_mem
    have hpow_eq : h ^ (m + 1 - 2 * α) = h ^ ((m : ℤ) + 1 - (2 * α : ℤ)) := by
      rw [← zpow_natCast, show ((m + 1 - 2 * α : ℕ) : ℤ) = (m : ℤ) + 1 - (2 * α : ℤ) by omega]
    have hch_le : ch_of (tpl j) ≤ K_high :=
      Finset.single_le_sum (fun t _ ↦ (hch_spec t).1) (Finset.mem_univ (tpl j))
    rw [hsub_eq, mul_zero, add_zero, ← hpow_eq]
    exact hbound_j.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hch_le (pow_nonneg hh.le _)) (norm_nonneg _))
  have hlap : ∀ j : ν, |w_exact j| ≤ (d : ℝ) ^ α * G_lap := fun j ↦
    abs_iteratedLaplacian_le_wkp_iteratedGradient hα (by omega : 2 * α ≤ m + 1) u hf_2α hu
      (hball j (Metric.mem_ball_self (mul_pos hh hR)))
  simpa using discreteL2Norm_hyperviscosityGamma_stabilisation_le_aux hvol hh hh1 hK_inv_nn
    hK_high_nn le_rfl (norm_nonneg _) le_rfl (mul_nonneg (by positivity) (norm_nonneg _))
    D_hip u_vec v_interp w_exact hinv hsol' herr hlap

/-! ### 2. Order-Preservation Conditions, Accuracy Ceiling, and Reduced-Augmentation Witness -/

/-- **Order-preservation parameter equivalence** ($1 \le p$; `arXiv:2510.18772`, line 435). -/
theorem order_preservation_conditions_iff {p α m : ℕ} (hp : 1 ≤ p) :
    (p ≤ 2 * α ∧ p ≤ m + 1) ↔ ((p : ℝ) / 2 ≤ (α : ℝ) ∧ p - 1 ≤ m) := by
  have hpm : (p ≤ m + 1) ↔ (p - 1 ≤ m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    exact Nat.add_le_add_iff_right
  refine and_congr ⟨fun hpα ↦ ?_, fun hpα ↦ ?_⟩ hpm
  · rw [div_le_iff₀ two_pos]
    have hcast : (p : ℝ) ≤ ((2 * α : ℕ) : ℝ) := Nat.cast_le.mpr hpα
    push_cast at hcast; linarith
  · rw [div_le_iff₀ two_pos] at hpα
    exact Nat.cast_le.mp (show (p : ℝ) ≤ ((2 * α : ℕ) : ℝ) by push_cast; linarith)

/-- **$O(h^p)$ order-preservation bound** ($p \le 2\alpha$, $p \le m + 1$, $0 \le h \le 1$). -/
theorem hyperviscosity_scaling_le_pow_of_le {p m α : ℕ} {C₁ C₂ C₃ h : ℝ}
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hpα : p ≤ 2 * α) (hpm : p ≤ m + 1)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    C₁ * h ^ p + C₂ * h ^ (m + 1) + C₃ * h ^ (2 * α) ≤ (C₁ + C₂ + C₃) * h ^ p := by
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 hpm) hC₂,
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 hpα) hC₃]

/-- **End-to-end $O(h^p)$ order preservation under reduced augmentation** ($m < 2\alpha < k$ odd,
$1 \le p$, $\alpha \ge p / 2$, $m \ge p - 1$). -/
theorem rbffd_hyperviscosity_order_preservation_of_lt {d k m α p : ℕ} {τ : Type*} [Finite τ]
    {ι : τ → Type*} [∀ t, Fintype (ι t)] [∀ t, DecidableEq (ι t)]
    (hk : Odd k) (hp : 1 ≤ p) (hαk : 2 * α < k) (hm : m < 2 * α)
    (hord_α : (p : ℝ) / 2 ≤ (α : ℝ)) (hord_m : p - 1 ≤ m)
    {xHat : ∀ t : τ, ι t → EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ t : τ, IsUnit (phsSaddleMatrix d k m (xHat t)))
    {R : ℝ} (hR : 0 < R) (M_col : ℕ)
    (hxR : ∀ (t : τ) (i : ι t), ‖xHat t i‖ < R) :
    ∃ K_inv K₁ K₂ : ℝ, 0 ≤ K_inv ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} {volΩ : ℝ}, 0 ≤ volΩ →
        ∀ {ν : Type*} [Fintype ν] [Nonempty ν] [DecidableEq ν]
          {X_h : ν → EuclideanSpace ℝ (Fin d)}, Function.Injective X_h →
          ∀ (S_h : ν → Finset ν), (∀ j : ν, j ∈ S_h j) →
            ∀ (tpl : ν → τ) (e : ∀ j : ν, S_h j ≃ ι (tpl j)) (c : ℝ) {h C_sol : ℝ},
              0 < h → h ≤ 1 →
              (∀ (j : ν) (r : S_h j), X_h r.1 = X_h j + h • xHat (tpl j) (e j r)) →
              (∀ j : ν, Metric.ball (X_h j) (h * R) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
              (∀ i : ν, (Finset.univ.filter fun j : ν ↦ i ∈ S_h j).card ≤ M_col) →
              ∀ (u : TauCeti.Wkp volume Ω ⊤ (2 * α + 1)) {f : EuclideanSpace ℝ (Fin d) → ℝ},
                ContDiffOn ℝ (2 * α : ℕ) f Ω →
                (TauCeti.Wkp.value (2 * α + 1) u :
                  EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] f →
                ∀ {u_h : EuclideanSpace ℝ (Fin d) → ℝ},
                  u_h ∈ rbffdTrialSpace d k m X_h S_h (nearestNode X_h) →
                  discreteL2Norm volΩ
                    (fun j ↦ u_h (X_h j) -
                      globalPhsInterp d k m X_h S_h (nearestNode X_h) f (X_h j)) ≤
                    C_sol * h ^ p →
                  let G_m := ‖TauCeti.Wkp.iteratedGradient m
                    (wkpDropOrder (by omega : m + 1 ≤ 2 * α + 1) u)‖
                  let G_high := ‖TauCeti.Wkp.iteratedGradient (2 * α) u‖
                  let G_lap := ‖TauCeti.Wkp.iteratedGradient (2 * α - 1)
                    (wkpDropOrder (by omega : (2 * α - 1) + 1 ≤ 2 * α + 1) u)‖
                  discreteL2Norm volΩ
                      (fun j ↦ hyperviscosityGamma α c h * iteratedLaplacian α u_h (X_h j)) ≤
                    (|c| * K_inv * C_sol + |c| * Real.sqrt volΩ * K₁ * G_m +
                      |c| * Real.sqrt volΩ * (K₂ * G_high + (d : ℝ) ^ α * G_lap)) * h ^ p := by
  obtain ⟨hpα, hpm⟩ := (order_preservation_conditions_iff hp).mpr ⟨hord_α, hord_m⟩
  have hα : 1 ≤ α := by omega
  obtain ⟨K_inv, K₁, K₂, hK_inv, hK₁, hK₂, hmain⟩ :=
    rbffd_hyperviscosity_stabilisation_le_of_lt (p := p) hk hα hαk hm hunit hR M_col hxR
  refine ⟨K_inv, K₁, K₂, hK_inv, hK₁, hK₂,
    fun {Ω volΩ} hvol {ν} _ _ _ {X_h} hX S_h hcenter tpl e c {h C_sol}
      hh hh1 hsten hball hcol u {f} hf hu {u_h} hu_h hsol ↦ ?_⟩
  have hstep := (hmain hvol hX S_h hcenter tpl e c hh hh1 hsten hball hcol u hf hu hu_h hsol).2
  exact hstep.trans (hyperviscosity_scaling_le_pow_of_le (by positivity) (by positivity)
    hpα hpm hh.le hh1)

/-- **Sharpness of the $2\alpha$ accuracy ceiling** when $2\alpha < p$ and $C_3 > 0$. -/
theorem not_exists_hyperviscosity_order_of_two_mul_lt {p m α : ℕ} {C₁ C₂ C₃ : ℝ}
    (hαp : 2 * α < p) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 < C₃) :
    ¬ ∃ K h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Set.Ioc 0 h₀,
      C₁ * h ^ p + C₂ * h ^ (m + 1) + C₃ * h ^ (2 * α) ≤ K * h ^ p := by
  rintro ⟨K, h₀, hh₀, hbound⟩
  have hK_pos : 0 < K := pos_of_mul_pos_left ((add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg hC₁ (pow_nonneg hh₀.le p))
      (mul_nonneg hC₂ (pow_nonneg hh₀.le (m + 1))))
    (mul_pos hC₃ (pow_pos hh₀ (2 * α)))).trans_le (hbound h₀ ⟨hh₀, le_rfl⟩)) (pow_nonneg hh₀.le p)
  let h : ℝ := min h₀ (min 1 (C₃ / (2 * K)))
  have hh_pos : 0 < h := lt_min hh₀ (lt_min zero_lt_one (div_pos hC₃ (mul_pos two_pos hK_pos)))
  have hh_le_one : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_div : h ≤ C₃ / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hlow : C₃ * h ^ (2 * α) ≤ K * h ^ (p - 2 * α) * h ^ (2 * α) := by
    have h1 := (le_add_of_nonneg_left (add_nonneg (mul_nonneg hC₁ (pow_nonneg hh_pos.le p))
      (mul_nonneg hC₂ (pow_nonneg hh_pos.le (m + 1))))).trans (hbound h ⟨hh_pos, min_le_left _ _⟩)
    rwa [show h ^ p = h ^ (2 * α) * h ^ (p - 2 * α) by rw [← pow_add, Nat.add_sub_of_le hαp.le],
      show K * (h ^ (2 * α) * h ^ (p - 2 * α)) = K * h ^ (p - 2 * α) * h ^ (2 * α) by ring] at h1
  have hC3_le_Kh : C₃ ≤ K * h := (le_of_mul_le_mul_right hlow (pow_pos hh_pos (2 * α))).trans
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one hh_pos.le hh_le_one (by omega)) hK_pos.le)
  have hKh_le : K * h ≤ C₃ / 2 := by
    simpa [show K * (C₃ / (2 * K)) = C₃ / 2 by field_simp [hK_pos.ne']] using
      mul_le_mul_of_nonneg_left hh_le_div hK_pos.le
  linarith

/-- **Joint non-vacuity witness for reduced-augmentation biharmonic RBF-FD hyperviscosity**
($d = 1, \alpha = 2, k = 5, m = 2, p = 2$ on $\Omega = B(0, 4)$, with $m = 2 < 2\alpha = 4 < k = 5$
and $\alpha = 2 \ge p / 2$, $m = 2 \ge p - 1$): verifies all hypotheses of
`rbffd_hyperviscosity_stabilisation_le_of_lt` and `rbffd_hyperviscosity_order_preservation_of_lt`
jointly on the non-polynomial smooth mode $f(z) = \cos(z_0)$ and the nontrivial $O(h^2)$-perturbed
trial function $u_h = I_h f + h^2 \Psi_0 \in V_h$ ($u_h \ne I_h f$,
$C_{\mathrm{sol}} = \sqrt{8/3}$). -/
theorem rbffd_hyperviscosity_reducedAugmentation_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩
    let X₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![-e₀, 0, e₀]
    let xHat : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun t i ↦ X₀ i - X₀ t
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.cos (z 0)
    (∀ t : Fin 3, IsUnit (phsSaddleMatrix 1 5 2 (xHat t))) ∧
      (∀ (t i : Fin 3), ‖xHat t i‖ < (3 : ℝ)) ∧
      ∃ (u : TauCeti.Wkp volume Ω ⊤ 5) (K : ℝ), 0 ≤ K ∧
        ContDiff ℝ (⊤ : ℕ∞) f ∧
        (TauCeti.Wkp.value 5 u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] f ∧
        ∀ {h : ℝ}, 0 < h → h ≤ 1 →
          let X_h : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun i ↦ h • X₀ i
          let S_h : Fin 3 → Finset (Fin 3) := fun _ ↦ Finset.univ
          let u_h := globalPhsInterp 1 5 2 X_h S_h (nearestNode X_h) f +
            h ^ 2 • globalPhsCardinal 1 5 2 X_h S_h (nearestNode X_h) 0
          u_h ≠ globalPhsInterp 1 5 2 X_h S_h (nearestNode X_h) f ∧
            u_h ∈ rbffdTrialSpace 1 5 2 X_h S_h (nearestNode X_h) ∧
            discreteL2Norm 8
              (fun j ↦ hyperviscosityGamma 2 1 h * iteratedLaplacian 2 u_h (X_h j)) ≤
              K * h ^ 2 := by
  intro e₀ Ω X₀ xHat f
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> decide
  have hnorm1 : ∀ w : Euc 1, ‖w‖ = |w 0| := fun w ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  obtain ⟨hX₀_inj1, _, _, _, hunit_1, _⟩ :=
    prop1_uniform_single_seminorm_counterexample zero_lt_one le_rfl
  have hX₀_inj : Function.Injective X₀ := by
    convert hX₀_inj1 using 1; ext i j; fin_cases j; rcases hfin3 i with rfl | rfl | rfl <;>
      simp [X₀, e₀]
  have hunit_X₀ : IsUnit (phsSaddleMatrix 1 5 2 X₀) := by
    convert hunit_1 using 2; ext i j; fin_cases j; rcases hfin3 i with rfl | rfl | rfl <;>
      simp [X₀, e₀]
  have hunit : ∀ t : Fin 3, IsUnit (phsSaddleMatrix 1 5 2 (xHat t)) := fun t ↦ by
    have hshift : (fun i : Fin 3 ↦ X₀ t + (1 : ℝ) • xHat t i) = X₀ := by
      ext i; simp [xHat]
    exact (isUnit_phsSaddleMatrix_homothety_iff (by decide : Odd 5) one_ne_zero (X₀ t)
      (xHat t)).mp (hshift.symm ▸ hunit_X₀)
  have hxR : ∀ t i : Fin 3, ‖xHat t i‖ < (3 : ℝ) := fun t i ↦ by
    rcases hfin3 t with rfl | rfl | rfl <;> rcases hfin3 i with rfl | rfl | rfl <;>
      rw [hnorm1] <;> simp [xHat, X₀, e₀] <;> norm_num
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hf_le : ∀ n : ℕ, ContDiff ℝ (n : ℕ) f := fun _ ↦ hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Ω) (p := ⊤) 5 isOpen_univ (hf_le 5).contDiffOn
    (isCompact_closedBall (0 : Euc 1) 4) Metric.ball_subset_closedBall (subset_univ _)
  obtain ⟨K_inv, K₁, K₂, hK_inv, hK₁, hK₂, hord⟩ :=
    rbffd_hyperviscosity_order_preservation_of_lt (d := 1) (k := 5) (m := 2) (α := 2) (p := 2)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by decide) hunit
      (by norm_num : (0 : ℝ) < 3) 3 hxR
  let G_m := ‖TauCeti.Wkp.iteratedGradient 2 (wkpDropOrder (by omega : 2 + 1 ≤ 2 * 2 + 1) u)‖
  let G_high := ‖TauCeti.Wkp.iteratedGradient (2 * 2) u‖
  let G_lap := ‖TauCeti.Wkp.iteratedGradient (2 * 2 - 1)
    (wkpDropOrder (by omega : (2 * 2 - 1) + 1 ≤ 2 * 2 + 1) u)‖
  let K : ℝ := |(1 : ℝ)| * K_inv * Real.sqrt (8 / 3) + |(1 : ℝ)| * Real.sqrt 8 * K₁ * G_m +
    |(1 : ℝ)| * Real.sqrt 8 * (K₂ * G_high + ((1 : ℕ) : ℝ) ^ 2 * G_lap)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨hunit, hxR, u, K, hK_nn, hf_cd, hu, fun {h} hh hh1 ↦ ?_⟩
  intro X_h S_h u_h
  have hXh_inj : Function.Injective X_h := fun a b hab ↦
    hX₀_inj (smul_right_injective _ hh.ne' hab)
  let e_univ : ∀ j : Fin 3, S_h j ≃ Fin 3 := fun _ ↦
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have hsten : ∀ (j : Fin 3) (r : S_h j), X_h r.1 = X_h j + h • xHat j (e_univ j r) :=
    fun j r ↦ by dsimp [X_h, xHat, e_univ]; rw [smul_sub, add_sub_cancel]
  have hunit_loc : ∀ j : Fin 3, IsUnit (phsSaddleMatrix 1 5 2 (fun r : S_h j ↦ X_h r.1)) :=
    fun j ↦ by
      rw [show (fun r : S_h j ↦ X_h r.1) = (fun i ↦ X_h j + h • xHat j i) ∘ e_univ j from
        funext (hsten j)]
      exact (isUnit_phsSaddleMatrix_comp_equiv (e_univ j) _).mpr
        ((isUnit_phsSaddleMatrix_homothety_iff (by decide : Odd 5) hh.ne' (X_h j) (xHat j)).mpr
          (hunit j))
  have hcard0_node : ∀ j : Fin 3,
      globalPhsCardinal 1 5 2 X_h S_h (nearestNode X_h) 0 (X_h j) = if j = 0 then 1 else 0 :=
    fun j ↦ globalPhsCardinal_node (nearestNode_node_of_injective hXh_inj j)
      (Finset.mem_univ j) (hunit_loc j) 0
  have hu_ne : u_h ≠ globalPhsInterp 1 5 2 X_h S_h (nearestNode X_h) f := fun heq ↦ by
    have h0 := congrFun heq (X_h 0)
    simp only [u_h, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcard0_node 0, ↓reduceIte, mul_one,
      add_eq_left] at h0
    exact (pow_ne_zero 2 hh.ne') h0
  have hX₀_norm : ∀ j : Fin 3, ‖X₀ j‖ ≤ 1 := fun j ↦ by
    rcases hfin3 j with rfl | rfl | rfl <;> rw [hnorm1] <;> simp [X₀, e₀]
  have hball : ∀ j : Fin 3, Metric.ball (X_h j) (h * 3) ⊆ (Ω : Set (Euc 1)) := fun j y hy ↦ by
    change ‖y - 0‖ < 4; rw [sub_zero]
    have hyj : ‖y - X_h j‖ < h * 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hXj : ‖X_h j‖ ≤ h * 1 := by
      dsimp [X_h]; rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left (hX₀_norm j) hh.le
    calc ‖y‖ = ‖(y - X_h j) + X_h j‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - X_h j‖ + ‖X_h j‖ := norm_add_le _ _
      _ < h * 3 + h * 1 := add_lt_add_of_lt_of_le hyj hXj
      _ ≤ 4 := by linarith
  have hcol : ∀ i : Fin 3, (Finset.univ.filter fun j : Fin 3 ↦ i ∈ S_h j).card ≤ 3 :=
    fun _ ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  have hu_h_mem : u_h ∈ rbffdTrialSpace 1 5 2 X_h S_h (nearestNode X_h) :=
    Submodule.add_mem _ (globalPhsInterp_mem_rbffdTrialSpace 1 5 2 X_h S_h (nearestNode X_h) f)
      (Submodule.smul_mem _ (h ^ 2)
        (globalPhsCardinal_mem_rbffdTrialSpace 1 5 2 X_h S_h (nearestNode X_h) 0))
  have hsol : discreteL2Norm 8 (fun j ↦ u_h (X_h j) -
      globalPhsInterp 1 5 2 X_h S_h (nearestNode X_h) f (X_h j)) ≤ Real.sqrt (8 / 3) * h ^ 2 := by
    have hdiff : (fun j ↦ u_h (X_h j) -
        globalPhsInterp 1 5 2 X_h S_h (nearestNode X_h) f (X_h j)) =
        fun j : Fin 3 ↦ if j = 0 then h ^ 2 else 0 := funext fun j ↦ by
      simp [u_h, hcard0_node j]
    rw [hdiff, discreteL2Norm_def, Fintype.card_fin, Fin.sum_univ_three]
    norm_num
    rw [Real.sqrt_sq (sq_nonneg h)]
  have hres := hord (by norm_num : (0 : ℝ) ≤ 8) hXh_inj S_h (fun _ ↦ Finset.mem_univ _)
    id e_univ 1 hh hh1 hsten hball hcol u (hf_le 4).contDiffOn hu hu_h_mem hsol
  exact ⟨hu_ne, hu_h_mem, hres⟩

end Papers.arxiv_2510_18772
