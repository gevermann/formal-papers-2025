module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BihariOsgood
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Papers.arxiv_2509_05039.SamplingEstimator

import Mathlib.Analysis.Calculus.Deriv.Prod
import PaperLib.Analysis.ODE.PeanoLinearGrowth

/-!
# Characteristic Error Estimate and Transport PDE Analysis

Formalization of the a priori characteristic and transport PDE error estimate (,
lines 501–531 of Section 4) of Qian Huang and Christian Rohde, *Numerical approximations to
statistical conservation laws for scalar hyperbolic equations* (`arXiv:2509.05039`,
`SPP_scalar.tex`).

## Main declarations

* **Characteristic velocity fields**:
  * `Papers.arxiv_2509_05039.charFieldProd`, `charFieldProd_def`, `charFieldProd_apply`:
    characteristic vector field $(g'(v), m(\tau, x, v))$ on $X \times \mathbb{R}$.
  * `Papers.arxiv_2509_05039.charFieldEuclid`, `charFieldEuclid_def`, `charFieldEuclid_apply`:
    characteristic vector field on `EuclideanSpace ℝ (Fin (d + 1))`.
* **Backward characteristic stability and domain-restricted estimates**:
  * `Papers.arxiv_2509_05039.norm_backward_trajectory_sub_le`: normed-space backward Grönwall
    comparison estimate along characteristic trajectories.
  * `Papers.arxiv_2509_05039.charError_prod_le`, `charError_prod_le_of_secondDeriv`,
    `charError_euclid_le`, `charError_euclidTwo_le`: backward trajectory and CDF error bounds on
    $[0, T] \times D_{x,v}$.
* **Classical transport PDE solutions, uniqueness, and **:
  * `Papers.arxiv_2509_05039.IsScalarCDFTransportOn`,
    `Papers.arxiv_2509_05039.isScalarCDFTransportOn_def`,
    `Papers.arxiv_2509_05039.isScalarCDFTransportOn_iff`,
    `Papers.arxiv_2509_05039.IsScalarCDFTransportOn.pde_eq_zero`: jointly continuous and
    interior-differentiable classical solution predicate for  and
    .
  * `Papers.arxiv_2509_05039.nonautTransportSol`,
    `Papers.arxiv_2509_05039.isScalarCDFTransportOn_nonautTransportSol`,
    `Papers.arxiv_2509_05039.eq_nonautTransportSol_of_isScalarCDFTransportOn`: explicit
    `ODE.nonautFlow` characteristic solution, joint regularity proof, and PDE uniqueness.
  * `Papers.arxiv_2509_05039.error_estimate_isScalarCDFTransportOn`,
    `Papers.arxiv_2509_05039.error_estimate_nonautTransportSol`: full  bound
    for arbitrary classical PDE solutions on $[0, T] \times \mathbb{R}^2$.
  * `Papers.arxiv_2509_05039.error_estimate_burgers_gaussian_witness`: non-vacuity
    instantiation on Burgers flux $g(v) = v^2 / 2$ and Gaussian initial CDF
    $G(x, v) = \Phi((v - \sin x) / \sigma)$.

## Source correspondence

* `SPP_scalar.tex`, Section 4 (, lines
  501–531): , , , ,
  and .

  On bounded $D_{x,v}$, rigorizing  uses backward characteristics remaining
  inside $D_{x,v}$ for $\tau \in [0, t]$ (automatic on global space $[0, T] \times \mathbb{R}^2$,
  where PDE uniqueness identifies every classical solution with `nonautTransportSol`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology

/-! ### 1. Characteristic velocity fields (`eq:charc_de`, `eq:charc_de_p`) -/

section CharacteristicFields

/-- Characteristic velocity field $(g'(v), m(\tau, x, v))$ on $X \times \mathbb{R}$
(`eq:charc_de`, `eq:charc_de_p`). -/
@[expose] def charFieldProd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (m : ℝ → X × ℝ → ℝ) (τ : ℝ) (p : X × ℝ) : X × ℝ :=
  (deriv g p.2, m τ p)

lemma charFieldProd_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (m : ℝ → X × ℝ → ℝ) :
    charFieldProd g m = fun τ p ↦ (deriv g p.2, m τ p) := rfl

@[grind =]
lemma charFieldProd_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (m : ℝ → X × ℝ → ℝ) (τ : ℝ) (p : X × ℝ) :
    charFieldProd g m τ p = (deriv g p.2, m τ p) := rfl

/-- Characteristic velocity field $(g'(v), m(\tau, x, v))$ on `EuclideanSpace ℝ (Fin (d + 1))`
(`eq:charc_de`, `eq:charc_de_p`). -/
@[expose] def charFieldEuclid {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (τ : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (deriv g (p (Fin.last d))).ofLp (m τ p))

lemma charFieldEuclid_def {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    charFieldEuclid g m =
      fun τ p ↦ WithLp.toLp 2 (Fin.snoc (deriv g (p (Fin.last d))).ofLp (m τ p)) := rfl

@[grind =]
lemma charFieldEuclid_apply {d : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin d))
    (m : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (τ : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    charFieldEuclid g m τ p =
      WithLp.toLp 2 (Fin.snoc (deriv g (p (Fin.last d))).ofLp (m τ p)) := rfl

private lemma norm_deriv_sub_le_of_norm_secondDeriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {C : ℝ} (hg' : Differentiable ℝ (deriv g))
    (hC : ∀ v, ‖deriv (deriv g) v‖ ≤ C) (v₁ v₂ : ℝ) :
    ‖deriv g v₁ - deriv g v₂‖ ≤ C * |v₁ - v₂| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun v _ ↦ hg' v) (fun v _ ↦ by simpa only [← norm_deriv_eq_norm_fderiv] using hC v)
    (mem_univ v₂) (mem_univ v₁)

private lemma norm_snoc_le {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) u.ofLp a)‖ ≤ ‖u‖ + |a| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg u) (abs_nonneg a)),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin d,
      (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) u.ofLp a)) i.castSucc ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hlast : (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) u.ofLp a)) (Fin.last d) ^ 2 = |a| ^ 2 := by
    simp [sq_abs]
  rw [hsum, hlast]; nlinarith [norm_nonneg u, abs_nonneg a]

end CharacteristicFields

/-! ### 2. Backward trajectory stability and domain-restricted  -/

section CharacteristicErrorBounds

private lemma norm_backward_trajectory_sub_le' {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V₁ V₂ : ℝ → P → P} {D₁ D₂ : Set P} {ψ ψHat : ℝ → P} {t K E_m : ℝ}
    (_ht : 0 ≤ t) (hK : 0 ≤ K) (hEm : 0 ≤ E_m)
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψ (V₁ τ (ψ τ)) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (V₂ τ (ψHat τ)) τ)
    (hψ_mem : ∀ τ ∈ Ioo 0 t, ψ τ ∈ D₁) (hψHat_mem : ∀ τ ∈ Ioo 0 t, ψHat τ ∈ D₂)
    (hterm : ψ t = ψHat t)
    (hvel : ∀ τ ∈ Ioo 0 t, ∀ p ∈ D₁, ∀ q ∈ D₂, ‖V₁ τ p - V₂ τ q‖ ≤ K * ‖p - q‖ + E_m) :
    ∀ s ∈ Icc 0 t, ‖ψ s - ψHat s‖ ≤ E_m * (t - s) * Real.exp (K * (t - s)) := by
  intro s hs
  let r₀ : ℝ := t - s
  rcases eq_or_lt_of_le (sub_nonneg.mpr hs.2) with hr₀0 | hr₀_pos
  · have hst : s = t := by linarith
    subst hst; simp [hterm]
  let d : ℝ → P := fun r ↦ ψ (t - r) - ψHat (t - r)
  let u : ℝ → ℝ := fun r ↦ ‖d r‖
  have hmap_Icc : MapsTo (fun r : ℝ ↦ t - r) (Icc 0 r₀) (Icc 0 t) := fun r hr ↦
    ⟨by dsimp [r₀] at hr; linarith [hr.2, hs.1], by linarith [hr.1]⟩
  have hmap_Ioo : MapsTo (fun r : ℝ ↦ t - r) (Ioo 0 r₀) (Ioo 0 t) := fun r hr ↦
    ⟨by dsimp [r₀] at hr; linarith [hr.2, hs.1], by linarith [hr.1]⟩
  have hd_cont : ContinuousOn d (Icc 0 r₀) :=
    (hψ_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_Icc).sub
      (hψHat_cont.comp (continuous_const.sub continuous_id).continuousOn hmap_Icc)
  have hu_cont : ContinuousOn u (Icc 0 r₀) := hd_cont.norm
  let g : ℝ → ℝ := fun σ ↦ K * u σ + E_m
  have hg_cont : ContinuousOn g (Icc 0 r₀) :=
    (continuousOn_const.mul hu_cont).add continuousOn_const
  let B : ℝ → ℝ := fun r ↦ ∫ σ in 0..r, g σ
  have hB_cont : ContinuousOn B (Icc 0 r₀) :=
    uIcc_of_le hr₀_pos.le ▸ intervalIntegral.continuousOn_primitive_interval
      (uIcc_of_le hr₀_pos.le ▸ hg_cont.integrableOn_Icc)
  have hd_deriv : ∀ r ∈ Ioo 0 r₀,
      HasDerivAt d (-(V₁ (t - r) (ψ (t - r)) - V₂ (t - r) (ψHat (t - r)))) r := fun r hr ↦ by
    have htr := hmap_Ioo hr
    have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub t
    have h1 : HasDerivAt (fun x : ℝ ↦ ψ (t - x)) (-V₁ (t - r) (ψ (t - r))) r := by
      simpa [Function.comp_def, neg_one_smul] using (hψ_deriv (t - r) htr).scomp r hsub
    have h2 : HasDerivAt (fun x : ℝ ↦ ψHat (t - x)) (-V₂ (t - r) (ψHat (t - r))) r := by
      simpa [Function.comp_def, neg_one_smul] using (hψHat_deriv (t - r) htr).scomp r hsub
    exact (h1.sub h2).congr_deriv (by abel)
  have hB_deriv : ∀ r ∈ Ioo 0 r₀, HasDerivAt B (g r) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (uIcc_of_le hr.1.le ▸ Icc_subset_Icc_right hr.2.le)).intervalIntegrable)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      ((hg_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))
  have hu_le_B_oo : ∀ r ∈ Ioo 0 r₀, u r ≤ B r := fun r hr ↦ by
    have h_ev : ∀ ε ∈ Ioo 0 r, u r ≤ u ε + (B r - B ε) := fun ε hε ↦ by
      have hsub_εr : Icc ε r ⊆ Ioo 0 r₀ := fun σ hσ ↦ ⟨hε.1.trans_le hσ.1, hσ.2.trans_lt hr.2⟩
      have hsub_Icc := hsub_εr.trans Ioo_subset_Icc_self
      let B_ε : ℝ → ℝ := fun y ↦ u ε + (B y - B ε)
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := ε) (b := r) (B := B_ε)
        (hd_cont.mono hsub_Icc)
        (fun σ hσ ↦ (hd_deriv σ (hsub_εr (Ico_subset_Icc_self hσ))).hasDerivWithinAt)
        (by dsimp only [B_ε, u]; simp)
        (continuousOn_const.add ((hB_cont.mono hsub_Icc).sub continuousOn_const))
        (fun σ hσ ↦ (((hB_deriv σ (hsub_εr (Ico_subset_Icc_self hσ))).sub_const (B ε)).const_add
          (u ε)).hasDerivWithinAt)
        (fun σ hσ ↦ by
          have htr := hmap_Ioo (hsub_εr (Ico_subset_Icc_self hσ)); rw [norm_neg]
          exact hvel (t - σ) htr (ψ (t - σ)) (hψ_mem _ htr) (ψHat (t - σ)) (hψHat_mem _ htr))
        ⟨hε.2.le, le_rfl⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 r₀ := ⟨le_rfl, hr₀_pos.le⟩
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 r₀] 0 :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨le_rfl, hr₀_pos⟩)
    have hu_t : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      simpa only [show u 0 = 0 by simp [u, d, hterm]] using
        (hu_cont 0 h0_mem).tendsto.mono_left hle_nhds
    have hB_t : Tendsto B (𝓝[>] 0) (𝓝 0) := by
      simpa only [show B 0 = 0 by simp [B]] using (hB_cont 0 h0_mem).tendsto.mono_left hle_nhds
    exact ge_of_tendsto
      (by simpa only [zero_add, sub_zero] using hu_t.add (tendsto_const_nhds.sub hB_t))
      (Eventually.mono (Ioo_mem_nhdsGT hr.1) h_ev)
  have hle : ∀ r ∈ Icc 0 r₀, u r ≤ E_m * r₀ + ∫ σ in 0..r, K * u σ := fun r hr ↦ by
    have huB := ContinuousWithinAt.closure_le (by rwa [closure_Ioo hr₀_pos.ne])
      ((hu_cont r hr).mono Ioo_subset_Icc_self) ((hB_cont r hr).mono Ioo_subset_Icc_self)
      hu_le_B_oo
    have hint1 : IntervalIntegrable (fun σ ↦ K * u σ) volume 0 r :=
      ((continuousOn_const.mul hu_cont).mono
        (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable
    have hB_eq : B r = (∫ σ in 0..r, K * u σ) + E_m * r := by
      dsimp only [B, g]
      rw [intervalIntegral.integral_add hint1 continuousOn_const.intervalIntegrable,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r E_m]
    linarith [huB, hB_eq, mul_le_mul_of_nonneg_left hr.2 hEm]
  have hgron := ODE.le_mul_exp_integral_of_le_const_add_integral_mul hu_cont continuousOn_const
    (fun _ _ ↦ hK) hle r₀ ⟨hr₀_pos.le, le_rfl⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r₀ K] at hgron
  simpa only [u, d, r₀, sub_sub_cancel] using hgron

/-- General normed-space backward trajectory comparison bound proved via
`ODE.le_mul_exp_integral_of_le_const_add_integral_mul`. -/
theorem norm_backward_trajectory_sub_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V₁ V₂ : ℝ → P → P} {D : Set P} {ψ ψHat : ℝ → P} {t K E_m : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hEm : 0 ≤ E_m)
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψ (V₁ τ (ψ τ)) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (V₂ τ (ψHat τ)) τ)
    (hψ_mem : ∀ τ ∈ Ioo 0 t, ψ τ ∈ D) (hψHat_mem : ∀ τ ∈ Ioo 0 t, ψHat τ ∈ D)
    (hterm : ψ t = ψHat t)
    (hvel : ∀ τ ∈ Ioo 0 t, ∀ p ∈ D, ∀ q ∈ D, ‖V₁ τ p - V₂ τ q‖ ≤ K * ‖p - q‖ + E_m) :
    ∀ s ∈ Icc 0 t, ‖ψ s - ψHat s‖ ≤ E_m * (t - s) * Real.exp (K * (t - s)) :=
  norm_backward_trajectory_sub_le' ht hK hEm hψ_cont hψHat_cont hψ_deriv hψHat_deriv hψ_mem
    hψHat_mem hterm hvel

private lemma charError_of_vel {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {V₁ V₂ : ℝ → P → P} {G : P → ℝ} {D : Set P} {xv : P} {t C L_m L_G E_m : ℝ}
    (ht0 : 0 ≤ t) (hC : 0 ≤ C) (hLm : 0 ≤ L_m) (hLG : 0 ≤ L_G) (hEm : 0 ≤ E_m)
    (hG_lip : ∀ p ∈ D, ∀ q ∈ D, |G p - G q| ≤ L_G * ‖p - q‖)
    {ψ ψHat : ℝ → P}
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψ (V₁ τ (ψ τ)) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (V₂ τ (ψHat τ)) τ)
    (hψ_mem : ∀ τ ∈ Icc 0 t, ψ τ ∈ D) (hψHat_mem : ∀ τ ∈ Icc 0 t, ψHat τ ∈ D)
    (hψ_term : ψ t = xv) (hψHat_term : ψHat t = xv)
    (hvel : ∀ τ ∈ Ioo 0 t, ∀ p ∈ D, ∀ q ∈ D, ‖V₁ τ p - V₂ τ q‖ ≤ (C + L_m) * ‖p - q‖ + E_m) :
    ‖ψ 0 - ψHat 0‖ ≤ E_m * t * Real.exp ((C + L_m) * t) ∧
      |G (ψ 0) - G (ψHat 0)| ≤ Real.exp ((C + L_m) * t) * L_G * E_m * t := by
  have htraj := norm_backward_trajectory_sub_le ht0 (add_nonneg hC hLm) hEm hψ_cont hψHat_cont
    hψ_deriv hψHat_deriv (fun τ hτ ↦ hψ_mem τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ ↦ hψHat_mem τ (Ioo_subset_Icc_self hτ)) (hψ_term.trans hψHat_term.symm) hvel 0
    ⟨le_rfl, ht0⟩
  rw [sub_zero] at htraj
  have hG0 := hG_lip (ψ 0) (hψ_mem 0 ⟨le_rfl, ht0⟩) (ψHat 0) (hψHat_mem 0 ⟨le_rfl, ht0⟩)
  exact ⟨htraj, (hG0.trans (mul_le_mul_of_nonneg_left htraj hLG)).trans_eq (by ring)⟩

private lemma drift_sub_le {P : Type*} [NormedAddCommGroup P] {m mHat : ℝ → P → ℝ}
    {D : Set P} {T t L_m E_m : ℝ} (htT : t ≤ T)
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, ∀ q ∈ D, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, |m τ p - mHat τ p| ≤ E_m)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 t) {p q : P} (hp : p ∈ D) (hq : q ∈ D) :
    |m τ p - mHat τ q| ≤ L_m * ‖p - q‖ + E_m := by
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans htT⟩
  have htri : |m τ p - mHat τ q| ≤ |m τ p - m τ q| + |m τ q - mHat τ q| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (m τ p - m τ q) (m τ q - mHat τ q)
  linarith [hm_lip τ hτT p hp q hq, herr τ hτT q hq]

/-- Backward characteristic trajectory and CDF error estimate on
`[0, T] × D_{x,v}` for `D_{x,v} ⊆ X × ℝ`, covering both 1D (`ℝ × ℝ`) and $d$-dimensional
(`EuclideanSpace ℝ (Fin d) × ℝ`) spatial domains. -/
theorem charError_prod_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} {m mHat : ℝ → X × ℝ → ℝ} {G : X × ℝ → ℝ} {D : Set (X × ℝ)}
    {x : X} {T t v C L_m L_G E_m : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hC : 0 ≤ C) (hLm : 0 ≤ L_m) (hLG : 0 ≤ L_G) (hEm : 0 ≤ E_m)
    (hg : ∀ v₁ v₂ : ℝ, ‖deriv g v₁ - deriv g v₂‖ ≤ C * |v₁ - v₂|)
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, ∀ q ∈ D, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (hG_lip : ∀ p ∈ D, ∀ q ∈ D, |G p - G q| ≤ L_G * ‖p - q‖)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, |m τ p - mHat τ p| ≤ E_m)
    {ψ ψHat : ℝ → X × ℝ}
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψ (charFieldProd g m τ (ψ τ)) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (charFieldProd g mHat τ (ψHat τ)) τ)
    (hψ_mem : ∀ τ ∈ Icc 0 t, ψ τ ∈ D) (hψHat_mem : ∀ τ ∈ Icc 0 t, ψHat τ ∈ D)
    (hψ_term : ψ t = (x, v)) (hψHat_term : ψHat t = (x, v)) :
    ‖ψ 0 - ψHat 0‖ ≤ E_m * t * Real.exp ((C + L_m) * t) ∧
      |G (ψ 0) - G (ψHat 0)| ≤ Real.exp ((C + L_m) * t) * L_G * E_m * t := by
  refine charError_of_vel ht0 hC hLm hLG hEm hG_lip hψ_cont hψHat_cont hψ_deriv hψHat_deriv
    hψ_mem hψHat_mem hψ_term hψHat_term fun τ hτ p hp q hq ↦ ?_
  have hv_le : |p.2 - q.2| ≤ ‖p - q‖ := by
    simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
  rw [Prod.norm_def]
  exact max_le
    (by change ‖deriv g p.2 - deriv g q.2‖ ≤ (C + L_m) * ‖p - q‖ + E_m
        nlinarith [hg p.2 q.2, mul_le_mul_of_nonneg_left hv_le hC, norm_nonneg (p - q)])
    (by change |m τ p - mHat τ q| ≤ (C + L_m) * ‖p - q‖ + E_m
        nlinarith [drift_sub_le htT hm_lip herr hτ hp hq, norm_nonneg (p - q)])

/-- Second-derivative specialization of `charError_prod_le` assuming
`Differentiable ℝ (deriv g)` and `∀ v, ‖deriv (deriv g) v‖ ≤ C`. -/
theorem charError_prod_le_of_secondDeriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℝ → X} {m mHat : ℝ → X × ℝ → ℝ} {G : X × ℝ → ℝ} {D : Set (X × ℝ)}
    {x : X} {T t v C L_m L_G E_m : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hLm : 0 ≤ L_m) (hLG : 0 ≤ L_G) (hEm : 0 ≤ E_m)
    (hg' : Differentiable ℝ (deriv g)) (hg_bound : ∀ u : ℝ, ‖deriv (deriv g) u‖ ≤ C)
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, ∀ q ∈ D, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (hG_lip : ∀ p ∈ D, ∀ q ∈ D, |G p - G q| ≤ L_G * ‖p - q‖)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, |m τ p - mHat τ p| ≤ E_m)
    {ψ ψHat : ℝ → X × ℝ}
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψ (charFieldProd g m τ (ψ τ)) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (charFieldProd g mHat τ (ψHat τ)) τ)
    (hψ_mem : ∀ τ ∈ Icc 0 t, ψ τ ∈ D) (hψHat_mem : ∀ τ ∈ Icc 0 t, ψHat τ ∈ D)
    (hψ_term : ψ t = (x, v)) (hψHat_term : ψHat t = (x, v)) :
    ‖ψ 0 - ψHat 0‖ ≤ E_m * t * Real.exp ((C + L_m) * t) ∧
      |G (ψ 0) - G (ψHat 0)| ≤ Real.exp ((C + L_m) * t) * L_G * E_m * t :=
  charError_prod_le ht0 htT ((norm_nonneg (deriv (deriv g) 0)).trans (hg_bound 0))
    hLm hLG hEm (norm_deriv_sub_le_of_norm_secondDeriv_le hg' hg_bound) hm_lip hG_lip herr
    hψ_cont hψHat_cont hψ_deriv hψHat_deriv hψ_mem hψHat_mem hψ_term hψHat_term

/-- Backward characteristic trajectory and CDF error estimate on
`[0, T] × D_{x,v}` for `D_{x,v} ⊆ EuclideanSpace ℝ (Fin (d + 1))` with Euclidean norm. -/
theorem charError_euclid_le {d : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin d)} {m mHat : ℝ → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {D : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    {T t C L_m L_G E_m : ℝ} {xv : EuclideanSpace ℝ (Fin (d + 1))}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hC : 0 ≤ C) (hLm : 0 ≤ L_m) (hLG : 0 ≤ L_G) (hEm : 0 ≤ E_m)
    (hg : ∀ v₁ v₂ : ℝ, ‖deriv g v₁ - deriv g v₂‖ ≤ C * |v₁ - v₂|)
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, ∀ q ∈ D, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (hG_lip : ∀ p ∈ D, ∀ q ∈ D, |G p - G q| ≤ L_G * ‖p - q‖)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, |m τ p - mHat τ p| ≤ E_m)
    {ψ ψHat : ℝ → EuclideanSpace ℝ (Fin (d + 1))}
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψ (charFieldEuclid g m τ (ψ τ)) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (charFieldEuclid g mHat τ (ψHat τ)) τ)
    (hψ_mem : ∀ τ ∈ Icc 0 t, ψ τ ∈ D) (hψHat_mem : ∀ τ ∈ Icc 0 t, ψHat τ ∈ D)
    (hψ_term : ψ t = xv) (hψHat_term : ψHat t = xv) :
    ‖ψ 0 - ψHat 0‖ ≤ E_m * t * Real.exp ((C + L_m) * t) ∧
      |G (ψ 0) - G (ψHat 0)| ≤ Real.exp ((C + L_m) * t) * L_G * E_m * t := by
  refine charError_of_vel ht0 hC hLm hLG hEm hG_lip hψ_cont hψHat_cont hψ_deriv hψHat_deriv
    hψ_mem hψHat_mem hψ_term hψHat_term fun τ hτ p hp q hq ↦ ?_
  have hdiff : charFieldEuclid g m τ p - charFieldEuclid g mHat τ q =
      WithLp.toLp 2 (Fin.snoc (deriv g (p (Fin.last d)) - deriv g (q (Fin.last d))).ofLp
        (m τ p - mHat τ q)) := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [charFieldEuclid_apply]
  have hv_le : |p (Fin.last d) - q (Fin.last d)| ≤ ‖p - q‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) (Fin.last d)
  rw [hdiff]
  exact (norm_snoc_le (deriv g (p (Fin.last d)) - deriv g (q (Fin.last d)))
    (m τ p - mHat τ q)).trans (by
      linarith [(hg _ _).trans (mul_le_mul_of_nonneg_left hv_le hC),
        drift_sub_le htT hm_lip herr hτ hp hq])

/-- One-dimensional specialization of `charError_euclid_le` on `EuclideanSpace ℝ (Fin 2)` for
scalar flux `g : ℝ → ℝ`. -/
theorem charError_euclidTwo_le {g : ℝ → ℝ} {m mHat : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {T t C L_m L_G E_m : ℝ} {xv : EuclideanSpace ℝ (Fin 2)}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hC : 0 ≤ C) (hLm : 0 ≤ L_m) (hLG : 0 ≤ L_G) (hEm : 0 ≤ E_m)
    (hg : ∀ v₁ v₂ : ℝ, |deriv g v₁ - deriv g v₂| ≤ C * |v₁ - v₂|)
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, ∀ q ∈ D, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (hG_lip : ∀ p ∈ D, ∀ q ∈ D, |G p - G q| ≤ L_G * ‖p - q‖)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p ∈ D, |m τ p - mHat τ p| ≤ E_m)
    {ψ ψHat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hψ_cont : ContinuousOn ψ (Icc 0 t)) (hψHat_cont : ContinuousOn ψHat (Icc 0 t))
    (hψ_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt ψ (WithLp.toLp 2 ![deriv g (ψ τ 1), m τ (ψ τ)]) τ)
    (hψHat_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt ψHat (WithLp.toLp 2 ![deriv g (ψHat τ 1), mHat τ (ψHat τ)]) τ)
    (hψ_mem : ∀ τ ∈ Icc 0 t, ψ τ ∈ D) (hψHat_mem : ∀ τ ∈ Icc 0 t, ψHat τ ∈ D)
    (hψ_term : ψ t = xv) (hψHat_term : ψHat t = xv) :
    ‖ψ 0 - ψHat 0‖ ≤ E_m * t * Real.exp ((C + L_m) * t) ∧
      |G (ψ 0) - G (ψHat 0)| ≤ Real.exp ((C + L_m) * t) * L_G * E_m * t := by
  refine charError_of_vel
    (V₁ := fun τ p ↦ WithLp.toLp 2 ![deriv g (p 1), m τ p])
    (V₂ := fun τ p ↦ WithLp.toLp 2 ![deriv g (p 1), mHat τ p])
    ht0 hC hLm hLG hEm hG_lip hψ_cont hψHat_cont hψ_deriv hψHat_deriv
    hψ_mem hψHat_mem hψ_term hψHat_term fun τ hτ p hp q hq ↦ ?_
  have hdiff : WithLp.toLp 2 ![deriv g (p 1), m τ p] - WithLp.toLp 2 ![deriv g (q 1), mHat τ q] =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ deriv g (p 1) - deriv g (q 1))).ofLp
        (m τ p - mHat τ q)) := by
    ext i; fin_cases i <;> simp [Fin.snoc]
  have hnorm1 : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ deriv g (p 1) - deriv g (q 1)) :
      EuclideanSpace ℝ (Fin 1))‖ = |deriv g (p 1) - deriv g (q 1)| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq]; simp [sq_abs]
  have hv_le : |p 1 - q 1| ≤ ‖p - q‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (p - q) 1
  rw [hdiff]
  exact (norm_snoc_le (WithLp.toLp 2 (fun _ : Fin 1 ↦ deriv g (p 1) - deriv g (q 1)))
    (m τ p - mHat τ q)).trans (by
      rw [hnorm1]
      linarith [(hg (p 1) (q 1)).trans (mul_le_mul_of_nonneg_left hv_le hC),
        drift_sub_le htT hm_lip herr hτ hp hq])

end CharacteristicErrorBounds

/-! ### 3. Classical transport PDE solutions, uniqueness, and  -/

section NonautTransportPDE

/-- Jointly continuous and interior-differentiable classical solution predicate for the scalar
CDF transport equation $\partial_t F + g'(v) \partial_x F + m(t, x, v) \partial_v F = 0$ on
$[0, T] \times \mathbb{R}^2$ with initial datum $F(0, x, v) = G(x, v)$ (`eq:F_eq`, `eq:Fappr`). -/
@[expose] def IsScalarCDFTransportOn (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ) (T : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x v, F 0 x v = G (x, v)) ∧
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Ioo 0 T, ∀ x v : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) ∧
      deriv (fun u ↦ F u x v) t + deriv g v * deriv (fun y ↦ F t y v) x +
        m t (x, v) * deriv (fun w ↦ F t x w) v = 0

lemma isScalarCDFTransportOn_def (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ) (T : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) :
    IsScalarCDFTransportOn g m G T F = ((∀ x v, F 0 x v = G (x, v)) ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x v : ℝ,
        DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) ∧
        deriv (fun u ↦ F u x v) t + deriv g v * deriv (fun y ↦ F t y v) x +
          m t (x, v) * deriv (fun w ↦ F t x w) v = 0) := rfl

@[grind =]
lemma isScalarCDFTransportOn_iff (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ) (T : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) :
    IsScalarCDFTransportOn g m G T F ↔ (∀ x v, F 0 x v = G (x, v)) ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x v : ℝ,
        DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (t, (x, v)) ∧
        deriv (fun u ↦ F u x v) t + deriv g v * deriv (fun y ↦ F t y v) x +
          m t (x, v) * deriv (fun w ↦ F t x w) v = 0 := Iff.rfl

/-- At interior times $t \in (0, T)$, a solution satisfying `IsScalarCDFTransportOn` obeys the
pointwise transport equation $\partial_t F + g'(v) \partial_x F + m(t, x, v) \partial_v F = 0$. -/
theorem IsScalarCDFTransportOn.pde_eq_zero {g : ℝ → ℝ} {m : ℝ → ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ} (hF : IsScalarCDFTransportOn g m G T F)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x v : ℝ) :
    deriv (fun u ↦ F u x v) t + deriv g v * deriv (fun y ↦ F t y v) x +
      m t (x, v) * deriv (fun w ↦ F t x w) v = 0 :=
  (hF.2.2 t ht x v).2

/-- Characteristic transport solution $F(t, x, v) = G(\psi(0; t, x, v))$ (`eq:F_char_sol`,
`eq:Fhat_char_sol`) constructed via `ODE.nonautFlow`. -/
@[expose] def nonautTransportSol (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    (T t x v : ℝ) : ℝ :=
  G (ODE.nonautFlow (charFieldProd g m) 0 T t (x, v) 0)

lemma nonautTransportSol_def (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ) (T : ℝ) :
    nonautTransportSol g m G T =
      fun t x v ↦ G (ODE.nonautFlow (charFieldProd g m) 0 T t (x, v) 0) := rfl

@[grind =]
lemma nonautTransportSol_apply (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ) (T t x v : ℝ) :
    nonautTransportSol g m G T t x v =
      G (ODE.nonautFlow (charFieldProd g m) 0 T t (x, v) 0) := rfl

/-- Initial condition $F(0, x, v) = G(x, v)$ for `nonautTransportSol` when $0 \le T$. -/
lemma nonautTransportSol_zero (g : ℝ → ℝ) (m : ℝ → ℝ × ℝ → ℝ) (G : ℝ × ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (x v : ℝ) :
    nonautTransportSol g m G T 0 x v = G (x, v) := by
  rw [nonautTransportSol_apply, ODE.nonautFlow_init _ ⟨le_rfl, hT⟩]

private lemma contDiff_one_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) := by
  have hg' : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) g := by
    simpa only [Nat.cast_one, one_add_one_eq_two] using hg
  exact (contDiff_succ_iff_deriv.mp hg').2.2

private lemma charFieldProd_regularity {g : ℝ → ℝ} {m : ℝ → ℝ × ℝ → ℝ} {T C L_m : ℝ}
    (hT : 0 ≤ T) (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ L_m) :
    ContinuousOn (Function.uncurry (charFieldProd g m)) (Icc 0 T ×ˢ univ) ∧
    (∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (charFieldProd g m τ)) ∧
    (∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (charFieldProd g m q.1) q.2)
        (Icc 0 T ×ˢ univ)) ∧
    (∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ,
      ‖charFieldProd g m τ p - charFieldProd g m τ q‖ ≤ (C + L_m) * ‖p - q‖) := by
  have hC : 0 ≤ C := (norm_nonneg (deriv (deriv g) 0)).trans (hg_bound 0)
  have hLm : 0 ≤ L_m := (norm_nonneg (fderiv ℝ (m 0) (0, 0))).trans (hm_lip 0 ⟨le_rfl, hT⟩ (0, 0))
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv hg
  have hV_cont : ContinuousOn (Function.uncurry (charFieldProd g m)) (Icc 0 T ×ˢ univ) :=
    ContinuousOn.prodMk
      ((hg'_cd.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn) hm_cont
  have hV_cd : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (charFieldProd g m τ) := fun τ hτ ↦
    (hg'_cd.comp contDiff_snd).prodMk (hm_smooth τ hτ)
  have hV_fderiv_eq : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ,
      fderiv ℝ (charFieldProd g m τ) p =
        (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
            ((fderiv ℝ (deriv g) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (fderiv ℝ (m τ) p) := fun τ hτ p ↦ by
    have hprod : HasFDerivAt (charFieldProd g m τ)
        (((fderiv ℝ (deriv g) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          (fderiv ℝ (m τ) p)) p :=
      ((hg'_cd.differentiable (by simp) p.2).hasFDerivAt.comp p
        (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
        ((hm_smooth τ hτ).differentiable (by simp) p).hasFDerivAt
    rw [hprod.fderiv]; exact ContinuousLinearMap.ext fun w ↦ Prod.ext (by simp) (by simp)
  have hV_fderiv_cont : ContinuousOn
      (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (charFieldProd g m q.1) q.2) (Icc 0 T ×ˢ univ) := by
    have hc1 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
        ((fderiv ℝ (deriv g) q.2.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
      (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ))
        (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous.comp
        (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ ℝ).flip
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.comp
          (hg'_cd.continuous_fderiv (by simp)))).comp (continuous_snd.comp continuous_snd)
    have hc2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (fderiv ℝ (m q.1) q.2)) (Icc 0 T ×ˢ univ) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ))
        (ContinuousLinearMap.inr ℝ ℝ ℝ)).continuous.comp_continuousOn hm_fderiv_cont
    exact (hc1.continuousOn.add hc2).congr fun q hq ↦ hV_fderiv_eq q.1 hq.1 q.2
  have hV_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (charFieldProd g m q.1) q.2)
        (Icc 0 T ×ˢ univ) := fun k hk ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by exact_mod_cast hk : k ≤ 1) with rfl | rfl
    · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ 0 (charFieldProd g m q.1) q.2) =
          (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
            Function.uncurry (charFieldProd g m) from funext fun _ ↦ rfl]
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
        hV_cont
    · rw [show (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ 1 (charFieldProd g m q.1) q.2) =
          (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm ∘
            (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (charFieldProd g m q.1) q.2) from
          funext fun _ ↦ ContinuousMultilinearMap.ext fun _ ↦ by simp [iteratedFDeriv_one_apply]]
      exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
        hV_fderiv_cont
  have hV_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ,
      ‖charFieldProd g m τ p - charFieldProd g m τ q‖ ≤ (C + L_m) * ‖p - q‖ := fun τ hτ p q ↦ by
    have hg_lip := norm_deriv_sub_le_of_norm_secondDeriv_le (hg'_cd.differentiable (by simp))
      hg_bound p.2 q.2
    have hm_diff : |m τ p - m τ q| ≤ L_m * ‖p - q‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hm_smooth τ hτ).differentiable (by simp) z) (fun z _ ↦ hm_lip τ hτ z)
        (mem_univ q) (mem_univ p)
    have hv : |p.2 - q.2| ≤ ‖p - q‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
    rw [Prod.norm_def]
    exact max_le
      (by change ‖deriv g p.2 - deriv g q.2‖ ≤ (C + L_m) * ‖p - q‖
          nlinarith [hg_lip, mul_le_mul_of_nonneg_left hv hC, norm_nonneg (p - q)])
      (hm_diff.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  exact ⟨hV_cont, hV_cd, hV_iter, hV_lip⟩

private lemma norm_nonautFlow_sub_init_le {V : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {T K : ℝ}
    (hT : 0 ≤ T) (hV_cont : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, ‖V τ p - V τ q‖ ≤ K * ‖p - q‖)
    (x₀ : ℝ × ℝ) :
    ∃ B₀ ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ q ∈ Metric.closedBall x₀ 1,
      ‖ODE.nonautFlow V 0 T t q r - q‖ ≤ B₀ * |t - r| := by
  have hcomp_t : IsCompact (Icc 0 T) := isCompact_Icc
  have hne_t : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  have hcont_V0 : ContinuousOn (fun τ : ℝ ↦ ‖V τ x₀‖) (Icc 0 T) :=
    (hV_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).norm
  obtain ⟨M₀, hM₀_mem, hM₀⟩ := hcomp_t.exists_isMaxOn hne_t hcont_V0
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  let C₀ : ℝ := ‖V M₀ x₀‖ + K'
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨C₀ * Real.exp (K' * T), by positivity, fun t ht r hr q hq ↦ ?_⟩
  have hvel_bd : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖V τ p‖ ≤ K' * ‖p - q‖ + C₀ := fun τ hτ p ↦ by
    have hV0 : ‖V τ x₀‖ ≤ ‖V M₀ x₀‖ := hM₀ hτ
    have hq_norm : ‖q - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
    have hlip : ‖V τ p - V τ x₀‖ ≤ K' * ‖p - x₀‖ :=
      (hV_lip τ hτ p x₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have htri : ‖V τ p‖ ≤ ‖V τ p - V τ x₀‖ + ‖V τ x₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (V τ p - V τ x₀) (V τ x₀)
    have hpx : ‖p - x₀‖ ≤ ‖p - q‖ + 1 := by
      have h1 : ‖p - x₀‖ ≤ ‖p - q‖ + ‖q - x₀‖ := norm_sub_le_norm_sub_add_norm_sub p q x₀
      linarith
    have hmul : K' * ‖p - x₀‖ ≤ K' * ‖p - q‖ + K' := by
      nlinarith [mul_le_mul_of_nonneg_left hpx hK']
    dsimp only [C₀]; linarith
  rcases le_total r t with hrt | htr
  · have htraj := norm_backward_trajectory_sub_le' (V₁ := V) (V₂ := fun _ _ ↦ 0)
      (D₁ := univ) (D₂ := {q}) ht.1 hK' hC₀
      ((ODE.continuousOn_nonautFlow ht hV_cont hV_lip q).mono (Icc_subset_Icc_right ht.2))
      continuousOn_const
      (fun τ hτ ↦ ODE.hasDerivAt_nonautFlow ht hV_cont hV_lip q ⟨hτ.1, hτ.2.trans_le ht.2⟩)
      (fun _ _ ↦ hasDerivAt_const _ _)
      (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
      (ODE.nonautFlow_init V ht q)
      (fun τ hτ p _ q' hq' ↦ by
        rcases hq' with rfl
        rw [sub_zero]
        exact hvel_bd τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ p)
      r ⟨hr.1, hrt⟩
    have hexp : Real.exp (K' * (t - r)) ≤ Real.exp (K' * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.1, ht.2]) hK')
    rw [abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact (htraj.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)
  · let γ : ℝ → ℝ × ℝ := fun s ↦ ODE.nonautFlow V 0 T t q (T - s)
    let V_rev : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun s p ↦ -V (T - s) p
    have hmap : MapsTo (fun s : ℝ ↦ T - s) (Icc 0 (T - t)) (Icc 0 T) := fun s hs ↦
      ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
    have hγ_cont : ContinuousOn γ (Icc 0 (T - t)) :=
      (ODE.continuousOn_nonautFlow ht hV_cont hV_lip q).comp
        (continuous_const.sub continuous_id).continuousOn hmap
    have hγ_deriv : ∀ s ∈ Ioo 0 (T - t), HasDerivAt γ (V_rev s (γ s)) s := fun s hs ↦ by
      have hTs : T - s ∈ Ioo 0 T := ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩
      have hsub : HasDerivAt (fun x : ℝ ↦ T - x) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub T
      simpa [γ, V_rev, Function.comp_def, neg_one_smul] using
        (ODE.hasDerivAt_nonautFlow ht hV_cont hV_lip q hTs).scomp s hsub
    have htraj := norm_backward_trajectory_sub_le' (V₁ := V_rev) (V₂ := fun _ _ ↦ 0)
      (D₁ := univ) (D₂ := {q}) (sub_nonneg.mpr ht.2) hK' hC₀ hγ_cont continuousOn_const hγ_deriv
      (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ mem_univ _) (fun _ _ ↦ rfl)
      (by simp [γ, ODE.nonautFlow_init V ht q])
      (fun s hs p _ q' hq' ↦ by
        rcases hq' with rfl
        rw [sub_zero]; dsimp only [V_rev]; rw [norm_neg]
        exact hvel_bd (T - s) ⟨by linarith [hs.2, ht.1], by linarith [hs.1]⟩ p)
      (T - r) ⟨sub_nonneg.mpr hr.2, sub_le_sub_left htr T⟩
    have hsub_eq : T - t - (T - r) = r - t := by ring
    have hexp : Real.exp (K' * (r - t)) ≤ Real.exp (K' * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1, hr.2]) hK')
    rw [hsub_eq] at htraj
    have hγr : γ (T - r) = ODE.nonautFlow V 0 T t q r := by simp [γ]
    rw [hγr] at htraj
    rw [abs_of_nonpos (sub_nonpos.mpr htr), neg_sub]
    exact (htraj.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by ring)

private lemma continuousOn_and_hasFDerivAt_nonautFlow_init {V : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {T K : ℝ} (hT : 0 ≤ T)
    (hV_cont : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ))
    (hV_cd : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (V τ))
    (hV_iter : ∀ k : ℕ, (k : ℕ∞) ≤ 1 →
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ iteratedFDeriv ℝ k (V q.1) q.2) (Icc 0 T ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, ‖V τ p - V τ q‖ ≤ K * ‖p - q‖) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ ODE.nonautFlow V 0 T q.1 q.2 0)
        (Icc 0 T ×ˢ univ) ∧
      ∀ t₀ ∈ Ioo 0 T, ∀ x₀ : ℝ × ℝ,
        DifferentiableAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ ODE.nonautFlow V 0 T q.1 q.2 0) (t₀, x₀) := by
  let Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t q ↦ ODE.nonautFlow V 0 T t q 0
  have hΨ_cont_and_diff : ∀ t₀ ∈ Icc 0 T, ∀ x₀ : ℝ × ℝ,
      ContinuousWithinAt (fun q : ℝ × (ℝ × ℝ) ↦ ODE.nonautFlow V 0 T q.1 q.2 t₀)
        (Icc 0 T ×ˢ univ) (t₀, x₀) ∧
      (t₀ ∈ Ioo 0 T → HasFDerivAt (fun q : ℝ × (ℝ × ℝ) ↦ ODE.nonautFlow V 0 T q.1 q.2 t₀)
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V t₀ x₀)) (t₀, x₀)) := by
    intro t₀ ht₀ x₀
    obtain ⟨B₀, hB₀_nn, hB₀⟩ := norm_nonautFlow_sub_init_le hT hV_cont hV_lip x₀
    have hcomp_prod : IsCompact (Icc 0 T ×ˢ Metric.closedBall x₀ 1) :=
      isCompact_Icc.prod (isCompact_closedBall x₀ 1)
    have hne_prod : (Icc 0 T ×ˢ Metric.closedBall x₀ 1).Nonempty :=
      ⟨(0, x₀), ⟨le_rfl, hT⟩, Metric.mem_closedBall_self zero_le_one⟩
    have hV_norm_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ ‖V q.1 q.2‖)
        (Icc 0 T ×ˢ Metric.closedBall x₀ 1) :=
      (hV_cont.mono (prod_mono Subset.rfl (subset_univ _))).norm
    obtain ⟨pM, hpM_mem, hpM_max⟩ := hcomp_prod.exists_isMaxOn hne_prod hV_norm_cont
    let M_V : ℝ := ‖V pM.1 pM.2‖
    have hMV_nn : 0 ≤ M_V := norm_nonneg _
    have htraj_in : ∀ t ∈ Icc 0 T, ∀ q ∈ Metric.closedBall x₀ (1 / 2),
        B₀ * |t - t₀| ≤ 1 / 2 → ∀ r ∈ uIcc t t₀,
        ODE.nonautFlow V 0 T t q r ∈ Metric.closedBall x₀ 1 := by
      intro t ht q hq hBt r hr
      have hr_icc : r ∈ Icc 0 T := uIcc_subset_Icc ht ht₀ hr
      have hq1 : q ∈ Metric.closedBall x₀ 1 :=
        Metric.closedBall_subset_closedBall (by norm_num) hq
      have hbr := hB₀ t ht r hr_icc q hq1
      have hrt : |t - r| ≤ |t - t₀| := by
        rcases le_total t t₀ with htt₀ | ht₀t
        · rw [uIcc_of_le htt₀] at hr
          rw [abs_of_nonpos (sub_nonpos.mpr hr.1), abs_of_nonpos (sub_nonpos.mpr htt₀)]
          linarith [hr.2]
        · rw [uIcc_of_ge ht₀t] at hr
          rw [abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg (sub_nonneg.mpr ht₀t)]
          linarith [hr.1]
      have htri : ‖ODE.nonautFlow V 0 T t q r - x₀‖ ≤
          ‖ODE.nonautFlow V 0 T t q r - q‖ + ‖q - x₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ q x₀
      have hq_le : ‖q - x₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq
      have hmul : B₀ * |t - r| ≤ B₀ * |t - t₀| := mul_le_mul_of_nonneg_left hrt hB₀_nn
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    have hΨ_bd : ∀ t ∈ Icc 0 T, ∀ q ∈ Metric.closedBall x₀ (1 / 2),
        B₀ * |t - t₀| ≤ 1 / 2 →
        ‖ODE.nonautFlow V 0 T t q t₀ - x₀‖ ≤ ‖q - x₀‖ + M_V * |t - t₀| := by
      intro t ht q hq hBt
      rw [ODE.nonautFlow_eq_integral ht hV_cont hV_lip q ht₀]
      have hint_bd : ∀ r ∈ uIoc t t₀, ‖V r (ODE.nonautFlow V 0 T t q r)‖ ≤ M_V := fun r hr ↦
        hpM_max (a := (r, ODE.nonautFlow V 0 T t q r))
          ⟨uIcc_subset_Icc ht ht₀ (uIoc_subset_uIcc hr),
            htraj_in t ht q hq hBt r (uIoc_subset_uIcc hr)⟩
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hint_bd
      have htri := norm_add_le (q - x₀) (∫ r in t..t₀, V r (ODE.nonautFlow V 0 T t q r))
      have hrew : q + (∫ r in t..t₀, V r (ODE.nonautFlow V 0 T t q r)) - x₀ =
          (q - x₀) + ∫ r in t..t₀, V r (ODE.nonautFlow V 0 T t q r) := by abel
      rw [abs_sub_comm] at hint
      rw [hrew]; linarith
    refine ⟨?_, ?_⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let δ₀ : ℝ := min (1 / 2) (min (1 / (2 * (B₀ + 1))) (ε / (2 * (M_V + 1))))
      have hδ₀_pos : 0 < δ₀ := by positivity
      refine ⟨δ₀, hδ₀_pos, fun ⟨t, q⟩ ⟨ht_icc, _⟩ hdist ↦ ?_⟩
      have hdt : |t - t₀| < δ₀ := by
        simpa only [Real.dist_eq] using (lt_of_le_of_lt (le_max_left _ _) hdist)
      have hdq : ‖q - x₀‖ < δ₀ := by
        simpa only [dist_eq_norm] using (lt_of_le_of_lt (le_max_right _ _) hdist)
      have hq_mem : q ∈ Metric.closedBall x₀ (1 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact (hdq.le.trans (min_le_left _ _))
      have hBt : B₀ * |t - t₀| ≤ 1 / 2 := by
        have h1 : |t - t₀| ≤ 1 / (2 * (B₀ + 1)) :=
          hdt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : B₀ * |t - t₀| ≤ B₀ * (1 / (2 * (B₀ + 1))) :=
          mul_le_mul_of_nonneg_left h1 hB₀_nn
        have h3 : B₀ / (2 * (B₀ + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [show B₀ * (1 / (2 * (B₀ + 1))) = B₀ / (2 * (B₀ + 1)) by ring]
      have hbd := hΨ_bd t ht_icc q hq_mem hBt
      have hmv : M_V * |t - t₀| < ε / 2 := by
        have h1 : |t - t₀| < ε / (2 * (M_V + 1)) :=
          hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have h2 : M_V * |t - t₀| ≤ M_V * (ε / (2 * (M_V + 1))) :=
          mul_le_mul_of_nonneg_left h1.le hMV_nn
        have h3 : M_V * (ε / (2 * (M_V + 1))) < ε / 2 := by
          rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith [h2, h3]
      have hqε : ‖q - x₀‖ < ε / 2 := by
        have h1 : δ₀ ≤ ε / (2 * (M_V + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h2 : ε / (2 * (M_V + 1)) ≤ ε / 2 :=
          div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
        linarith
      rw [ODE.nonautFlow_init V ht₀ x₀, dist_eq_norm]; linarith
    · intro ht₀_oo
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      have hnhds : Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)) ∈ 𝓝 (t₀, x₀) :=
        Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀_oo, mem_univ x₀⟩)
          (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
      have hV_cat : ContinuousAt (Function.uncurry V) (t₀, x₀) := hV_cont.continuousAt hnhds
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hV_cat c hc
      let δ₂ : ℝ := min (min t₀ (T - t₀))
        (min (1 / 2) (min (1 / (2 * (B₀ + 1))) (δ₁ / (2 * (B₀ + 1)))))
      have hδ₂_pos : 0 < δ₂ := by
        have ht₀_p : 0 < t₀ := ht₀_oo.1
        have hTt₀_p : 0 < T - t₀ := sub_pos.mpr ht₀_oo.2
        positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × (ℝ × ℝ)) hδ₂_pos] with ⟨h, k⟩ hhk
      rw [Metric.mem_ball, dist_zero_right] at hhk
      have hh_abs : |h| < δ₂ := by
        simpa only [Real.norm_eq_abs] using lt_of_le_of_lt (norm_fst_le (h, k)) hhk
      have hk_norm : ‖k‖ < δ₂ := lt_of_le_of_lt (norm_snd_le (h, k)) hhk
      have ht_mem : t₀ + h ∈ Icc 0 T := by
        have h1 : |h| < t₀ := hh_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        have h2 : |h| < T - t₀ := hh_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        rw [abs_lt] at h1 h2; exact ⟨by linarith, by linarith⟩
      have hk_half : x₀ + k ∈ Metric.closedBall x₀ (1 / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hk_norm.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hBh : B₀ * |t₀ + h - t₀| ≤ 1 / 2 := by
        rw [add_sub_cancel_left]
        have h1 : |h| ≤ 1 / (2 * (B₀ + 1)) :=
          hh_abs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        have h2 : B₀ * |h| ≤ B₀ * (1 / (2 * (B₀ + 1))) := mul_le_mul_of_nonneg_left h1 hB₀_nn
        have h3 : B₀ / (2 * (B₀ + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [show B₀ * (1 / (2 * (B₀ + 1))) = B₀ / (2 * (B₀ + 1)) by ring]
      have hV_diff : ∀ r ∈ uIcc (t₀ + h) t₀,
          ‖V r (ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r) - V t₀ x₀‖ ≤ c := fun r hr ↦ by
        have hr_icc : r ∈ Icc 0 T := uIcc_subset_Icc ht_mem ht₀ hr
        have hrt : |r - t₀| ≤ |h| := by
          rcases le_total (t₀ + h) t₀ with hh0 | hh0
          · rw [uIcc_of_le hh0] at hr
            rw [abs_of_nonpos (sub_nonpos.mpr hr.2), abs_of_nonpos (by linarith)]; linarith [hr.1]
          · rw [uIcc_of_ge hh0] at hr
            rw [abs_of_nonneg (sub_nonneg.mpr hr.1), abs_of_nonneg (by linarith)]; linarith [hr.2]
        have hδr : |r - t₀| < δ₁ := by
          have h1 : |h| < δ₁ / (2 * (B₀ + 1)) :=
            hh_abs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          have h2 : δ₁ / (2 * (B₀ + 1)) ≤ δ₁ :=
            div_le_self hδ₁_pos.le (by linarith)
          linarith
        have hx_dist : ‖ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r - x₀‖ < δ₁ := by
          have hq1 : x₀ + k ∈ Metric.closedBall x₀ 1 :=
            Metric.closedBall_subset_closedBall (by norm_num) hk_half
          have hbr := hB₀ (t₀ + h) ht_mem r hr_icc (x₀ + k) hq1
          have hrt2 : |t₀ + h - r| ≤ |h| := by
            rcases le_total (t₀ + h) t₀ with hh0 | hh0
            · rw [uIcc_of_le hh0] at hr
              rw [abs_of_nonpos (sub_nonpos.mpr hr.1), abs_of_nonpos (by linarith)]; linarith [hr.2]
            · rw [uIcc_of_ge hh0] at hr
              rw [abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg (by linarith)]; linarith [hr.1]
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r) (x₀ + k) x₀
          have h1 : ‖(x₀ + k) - x₀‖ < δ₁ / 2 := by
            rw [add_sub_cancel_left]
            have ha := hk_norm.trans_le
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            have hb : δ₁ / (2 * (B₀ + 1)) ≤ δ₁ / 2 :=
              div_le_div_of_nonneg_left hδ₁_pos.le (by norm_num) (by linarith)
            linarith
          have h2 : B₀ * |h| < δ₁ / 2 := by
            have ha : |h| < δ₁ / (2 * (B₀ + 1)) :=
              hh_abs.trans_le
                ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            have hb : B₀ * |h| ≤ B₀ * (δ₁ / (2 * (B₀ + 1))) :=
              mul_le_mul_of_nonneg_left ha.le hB₀_nn
            have hc2 : B₀ * (δ₁ / (2 * (B₀ + 1))) < δ₁ / 2 := by
              rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            linarith
          have h3 : B₀ * |t₀ + h - r| ≤ B₀ * |h| := mul_le_mul_of_nonneg_left hrt2 hB₀_nn
          linarith
        have hdist_pair : dist (r, ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r) (t₀, x₀) < δ₁ := by
          rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using hδr)
            (by simpa [dist_eq_norm] using hx_dist)
        exact (hδ₁ hdist_pair).le
      have hint_eq : ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) t₀ -
          ODE.nonautFlow V 0 T t₀ x₀ t₀ -
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V t₀ x₀)) (h, k) =
          ∫ r in (t₀ + h)..t₀,
            (V r (ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r) - V t₀ x₀) := by
        rw [ODE.nonautFlow_eq_integral ht_mem hV_cont hV_lip (x₀ + k) ht₀,
          ODE.nonautFlow_init V ht₀ x₀]
        simp only [sub_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst']
        have hint_c : IntervalIntegrable (fun _ : ℝ ↦ V t₀ x₀) volume (t₀ + h) t₀ :=
          continuousOn_const.intervalIntegrable
        have hint_V : IntervalIntegrable (fun r ↦ V r (ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r))
            volume (t₀ + h) t₀ := by
          refine ContinuousOn.intervalIntegrable ?_
          have hcomp : ContinuousOn (fun r ↦ (r, ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) r))
              (uIcc (t₀ + h) t₀) :=
            (continuousOn_id).prodMk ((ODE.continuousOn_nonautFlow ht_mem hV_cont hV_lip _).mono
              (uIcc_subset_Icc ht_mem ht₀))
          exact hV_cont.comp hcomp fun r hr ↦ ⟨uIcc_subset_Icc ht_mem ht₀ hr, mem_univ _⟩
        rw [intervalIntegral.integral_sub hint_V hint_c, intervalIntegral.integral_const,
          show t₀ - (t₀ + h) = -h by ring, neg_smul]
        abel
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r hr ↦ hV_diff r (uIoc_subset_uIcc hr))
      rw [show |t₀ - (t₀ + h)| = |h| by rw [sub_add_cancel_left, abs_neg]] at hint_norm
      have hhn : |h| ≤ ‖(h, k)‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (h, k)
      change ‖ODE.nonautFlow V 0 T (t₀ + h) (x₀ + k) t₀ -
          ODE.nonautFlow V 0 T t₀ x₀ t₀ - _‖ ≤ c * ‖(h, k)‖
      rw [hint_eq]
      exact hint_norm.trans (mul_le_mul_of_nonneg_left hhn hc.le)
  refine ⟨fun ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ↦ ?_, fun t₀ ht₀ x₀ ↦ ?_⟩
  · have hΦ₀ : Continuous (fun q : ℝ × ℝ ↦ ODE.nonautFlow V 0 T t₀ q 0) :=
      (ODE.contDiff_nonautFlow (n := 0) ht₀ ⟨le_rfl, hT⟩
        (by simpa using hV_cd) (by simpa using hV_iter) hV_lip).continuous
    have hcomp : ContinuousWithinAt
        (fun q : ℝ × (ℝ × ℝ) ↦ ODE.nonautFlow V 0 T t₀ (ODE.nonautFlow V 0 T q.1 q.2 t₀) 0)
        (Icc 0 T ×ˢ univ) (t₀, x₀) :=
      (hΦ₀.continuousAt).comp_continuousWithinAt (hΨ_cont_and_diff t₀ ht₀ x₀).1
    refine hcomp.congr (fun ⟨t, q⟩ ⟨ht, _⟩ ↦ ?_) ?_
    · exact (ODE.nonautFlow_comp ht ht₀ ⟨le_rfl, hT⟩ hV_cont hV_lip q).symm
    · exact (ODE.nonautFlow_comp ht₀ ht₀ ⟨le_rfl, hT⟩ hV_cont hV_lip x₀).symm
  · have hΦ₀ : Differentiable ℝ (fun q : ℝ × ℝ ↦ ODE.nonautFlow V 0 T t₀ q 0) :=
      (ODE.contDiff_nonautFlow (n := 0) (Ioo_subset_Icc_self ht₀) ⟨le_rfl, hT⟩
        (by simpa using hV_cd) (by simpa using hV_iter) hV_lip).differentiable (by simp)
    have hΦ₀_at : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ODE.nonautFlow V 0 T t₀ q 0)
        (ODE.nonautFlow V 0 T t₀ x₀ t₀) := by
      rw [ODE.nonautFlow_init V (Ioo_subset_Icc_self ht₀) x₀]; exact hΦ₀ x₀
    have hdiff := hΦ₀_at.comp (t₀, x₀)
      ((hΨ_cont_and_diff t₀ (Ioo_subset_Icc_self ht₀) x₀).2 ht₀).differentiableAt
    have hev : (fun q : ℝ × (ℝ × ℝ) ↦ ODE.nonautFlow V 0 T q.1 q.2 0) =ᶠ[𝓝 (t₀, x₀)]
        fun q ↦ ODE.nonautFlow V 0 T t₀ (ODE.nonautFlow V 0 T q.1 q.2 t₀) 0 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩] with ⟨t, q⟩ hq
      exact (ODE.nonautFlow_comp (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self ht₀)
        ⟨le_rfl, hT⟩ hV_cont hV_lip q).symm
    exact hdiff.congr_of_eventuallyEq hev

/-- `nonautTransportSol` is a classical solution of the transport equation (`eq:F_eq`, `eq:Fappr`)
on `[0, T] × ℝ²`. -/
theorem isScalarCDFTransportOn_nonautTransportSol {g : ℝ → ℝ} {m : ℝ → ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} {T C L_m : ℝ} (hT : 0 ≤ T)
    (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ L_m)
    (hG : Differentiable ℝ G) :
    IsScalarCDFTransportOn g m G T (nonautTransportSol g m G T) := by
  obtain ⟨hV_cont, hV_cd, hV_iter, hV_lip⟩ :=
    charFieldProd_regularity hT hg hg_bound hm_cont hm_smooth hm_fderiv_cont hm_lip
  obtain ⟨hflow_cont, hflow_diff⟩ :=
    continuousOn_and_hasFDerivAt_nonautFlow_init hT hV_cont hV_cd hV_iter hV_lip
  refine ⟨fun x v ↦ nonautTransportSol_zero g m G hT x v,
    hG.continuous.comp_continuousOn hflow_cont, fun t ht x v ↦ ?_⟩
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ ODE.nonautFlow (charFieldProd g m) 0 T t q 0
  have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hΦ_diff : DifferentiableAt ℝ Φ (x, v) :=
    ((ODE.contDiff_nonautFlow (n := 0) ht_icc ⟨le_rfl, hT⟩
      (by simpa using hV_cd) (by simpa using hV_iter) hV_lip).differentiable (by simp)) (x, v)
  have hH_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ G (Φ q)) (x, v) :=
    (hG (Φ (x, v))).comp (x, v) hΦ_diff
  have hF_deriv : HasDerivWithinAt (fun u : ℝ ↦ nonautTransportSol g m G T u x v)
      (fderiv ℝ G (Φ (x, v)) (fderiv ℝ Φ (x, v) (-charFieldProd g m t (x, v)))) (Icc 0 T) t :=
    (hG (Φ (x, v))).hasFDerivAt.comp_hasDerivWithinAt t
      (ODE.hasDerivWithinAt_nonautFlow_initTime ht_icc ⟨le_rfl, hT⟩ hV_cont hV_lip hΦ_diff)
  have hx_eq : deriv (fun y ↦ nonautTransportSol g m G T t y v) x =
      fderiv ℝ (fun q : ℝ × ℝ ↦ G (Φ q)) (x, v) (1, 0) := by
    simpa only [nonautTransportSol_apply, Function.comp_def] using
      ((hH_diff.hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x v))).deriv
  have hv_eq : deriv (fun w ↦ nonautTransportSol g m G T t x w) v =
      fderiv ℝ (fun q : ℝ × ℝ ↦ G (Φ q)) (x, v) (0, 1) := by
    simpa only [nonautTransportSol_apply, Function.comp_def] using
      ((hH_diff.hasFDerivAt).comp_hasDerivAt v
        ((hasDerivAt_const v x).prodMk (hasDerivAt_id' v))).deriv
  have hvec : -(charFieldProd g m t (x, v)) =
      -(deriv g v • ((1 : ℝ), (0 : ℝ)) + m t (x, v) • ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp [charFieldProd_apply]
  have hslope : fderiv ℝ G (Φ (x, v)) (fderiv ℝ Φ (x, v) (-charFieldProd g m t (x, v))) =
      -(deriv g v * deriv (fun y ↦ nonautTransportSol g m G T t y v) x +
        m t (x, v) * deriv (fun w ↦ nonautTransportSol g m G T t x w) v) := by
    have hchain : fderiv ℝ (fun q : ℝ × ℝ ↦ G (Φ q)) (x, v) =
        (fderiv ℝ G (Φ (x, v))).comp (fderiv ℝ Φ (x, v)) :=
      fderiv_comp (x, v) (hG (Φ (x, v))) hΦ_diff
    rw [← ContinuousLinearMap.comp_apply, ← hchain, hvec, map_neg, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← hx_eq, ← hv_eq]
  rw [hslope] at hF_deriv
  have hpde : deriv (fun u ↦ nonautTransportSol g m G T u x v) t +
      deriv g v * deriv (fun y ↦ nonautTransportSol g m G T t y v) x +
      m t (x, v) * deriv (fun w ↦ nonautTransportSol g m G T t x w) v = 0 := by
    linarith [(hF_deriv.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
  exact ⟨(hG _).comp (t, (x, v)) (hflow_diff t ht (x, v)), hpde⟩

private lemma charFieldProd_cont_and_lip {g : ℝ → ℝ} {m : ℝ → ℝ × ℝ → ℝ} {T C L_m : ℝ}
    (hT : 0 ≤ T) (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, |m τ p - m τ q| ≤ L_m * ‖p - q‖) :
    ContinuousOn (Function.uncurry (charFieldProd g m)) (Icc 0 T ×ˢ univ) ∧
    (∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ,
      ‖charFieldProd g m τ p - charFieldProd g m τ q‖ ≤ (C + L_m) * ‖p - q‖) := by
  have hC : 0 ≤ C := (norm_nonneg (deriv (deriv g) 0)).trans (hg_bound 0)
  have hLm : 0 ≤ L_m := by
    have h1 := hm_lip 0 ⟨le_rfl, hT⟩ (0, 0) (1, 0)
    have hnorm : ‖((0, 0) : ℝ × ℝ) - (1, 0)‖ = 1 := by
      rw [Prod.norm_def]; simp
    rw [hnorm, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv hg
  have hV_cont : ContinuousOn (Function.uncurry (charFieldProd g m)) (Icc 0 T ×ˢ univ) :=
    ContinuousOn.prodMk
      ((hg'_cd.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn) hm_cont
  have hV_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ,
      ‖charFieldProd g m τ p - charFieldProd g m τ q‖ ≤ (C + L_m) * ‖p - q‖ := fun τ hτ p q ↦ by
    have hg_lip := norm_deriv_sub_le_of_norm_secondDeriv_le (hg'_cd.differentiable (by simp))
      hg_bound p.2 q.2
    have hv : |p.2 - q.2| ≤ ‖p - q‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - q)
    rw [Prod.norm_def]
    exact max_le
      (by change ‖deriv g p.2 - deriv g q.2‖ ≤ (C + L_m) * ‖p - q‖
          nlinarith [hg_lip, mul_le_mul_of_nonneg_left hv hC, norm_nonneg (p - q)])
      ((hm_lip τ hτ p q).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  exact ⟨hV_cont, hV_lip⟩

private lemma isScalarCDFTransportOn_eq_init_of_char {g : ℝ → ℝ} {m : ℝ → ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ} (hF : IsScalarCDFTransportOn g m G T F)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) {x v : ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ_cont : ContinuousOn γ (Icc 0 t))
    (hγ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt γ (charFieldProd g m τ (γ τ)) τ)
    (hγ_term : γ t = (x, v)) :
    F t x v = G (γ 0) := by
  let φ : ℝ → ℝ := fun τ ↦ F τ (γ τ).1 (γ τ).2
  have hφ_cont : ContinuousOn φ (Icc 0 t) :=
    hF.2.1.comp (continuousOn_id.prodMk hγ_cont) fun τ hτ ↦
      ⟨⟨hτ.1, hτ.2.trans htT⟩, mem_univ _⟩
  have hφ_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt φ 0 τ := fun τ hτ ↦ by
    have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, hτ.2.trans_le htT⟩
    obtain ⟨hH_diff, hpde⟩ := hF.2.2 τ hτT (γ τ).1 (γ τ).2
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, γ s))
        ((1 : ℝ), charFieldProd g m τ (γ τ)) τ := (hasDerivAt_id τ).prodMk (hγ_deriv τ hτ)
    have hcomp := hH_diff.hasFDerivAt.comp_hasDerivAt τ hpair
    have hfd_t : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (τ, γ τ) (1, (0, 0)) =
        deriv (fun u ↦ F u (γ τ).1 (γ τ).2) τ := by
      have ht_d : HasDerivAt (fun u : ℝ ↦ (u, γ τ)) (1, (0, 0)) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (γ τ))
      simpa [Function.comp_def] using (hH_diff.hasFDerivAt.comp_hasDerivAt τ ht_d).deriv.symm
    have hfd_x : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (τ, γ τ) (0, (1, 0)) =
        deriv (fun y ↦ F τ y (γ τ).2) (γ τ).1 := by
      have hx_d : HasDerivAt (fun y : ℝ ↦ (τ, (y, (γ τ).2))) (0, (1, 0)) (γ τ).1 :=
        (hasDerivAt_const (γ τ).1 τ).prodMk
          ((hasDerivAt_id (γ τ).1).prodMk (hasDerivAt_const (γ τ).1 (γ τ).2))
      simpa [Function.comp_def] using (hH_diff.hasFDerivAt.comp_hasDerivAt (γ τ).1 hx_d).deriv.symm
    have hfd_v : fderiv ℝ (fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2.1 q.2.2) (τ, γ τ) (0, (0, 1)) =
        deriv (fun w ↦ F τ (γ τ).1 w) (γ τ).2 := by
      have hv_d : HasDerivAt (fun w : ℝ ↦ (τ, ((γ τ).1, w))) (0, (0, 1)) (γ τ).2 :=
        (hasDerivAt_const (γ τ).2 τ).prodMk
          ((hasDerivAt_const (γ τ).2 (γ τ).1).prodMk (hasDerivAt_id (γ τ).2))
      simpa [Function.comp_def] using (hH_diff.hasFDerivAt.comp_hasDerivAt (γ τ).2 hv_d).deriv.symm
    have hvec : ((1 : ℝ), charFieldProd g m τ (γ τ)) =
        ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
          deriv g (γ τ).2 • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          m τ (γ τ) • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp [charFieldProd_apply]
    refine hcomp.congr_deriv ?_
    rw [hvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfd_t, hfd_x, hfd_v]
    exact hpde
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) ht0 hφ_cont hφ_deriv
  have hzero : (φ t - φ 0) / (t - 0) = 0 := hslope.symm
  rw [div_eq_zero_iff] at hzero
  have heq : φ t = φ 0 := by linarith [hzero.resolve_right (sub_ne_zero.mpr ht0.ne')]
  dsimp only [φ] at heq
  rwa [hγ_term, hF.1 (γ 0).1 (γ 0).2] at heq

private lemma exists_backward_char_peano {g : ℝ → ℝ} {m mHat : ℝ → ℝ × ℝ → ℝ}
    {T t C L_m E_m : ℝ} (hT : 0 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hC : 0 ≤ C) (hLm : 0 ≤ L_m) (hEm : 0 ≤ E_m)
    (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (hmHat_cont : ContinuousOn (Function.uncurry mHat) (Icc 0 T ×ˢ univ))
    (herr : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, |m τ p - mHat τ p| ≤ E_m)
    (xv : ℝ × ℝ) :
    ∃ ψHat : ℝ → ℝ × ℝ, ContinuousOn ψHat (Icc 0 t) ∧
      (∀ τ ∈ Ioo 0 t, HasDerivAt ψHat (charFieldProd g mHat τ (ψHat τ)) τ) ∧
      ψHat t = xv := by
  have hcont_m0 : ContinuousOn (fun τ : ℝ ↦ |m τ (0, 0)|) (Icc 0 T) :=
    (hm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ ↦ ⟨hτ, mem_univ _⟩).abs
  obtain ⟨τ₀, hτ₀_mem, hτ₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hcont_m0
  let M₀ : ℝ := |m τ₀ (0, 0)|
  have hM₀_nn : 0 ≤ M₀ := abs_nonneg _
  let K : ℝ := C + L_m + |deriv g 0| + E_m + M₀
  have hK_nn : 0 ≤ K := by positivity
  have hg'_cd : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv hg
  have hg_lip := norm_deriv_sub_le_of_norm_secondDeriv_le (hg'_cd.differentiable (by simp)) hg_bound
  let V_rev : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun s p ↦ -charFieldProd g mHat (t - s) p
  have hV_rev_cont : ContinuousOn (Function.uncurry V_rev) (Icc 0 t ×ˢ univ) := by
    have hmap : MapsTo (fun q : ℝ × (ℝ × ℝ) ↦ (t - q.1, q.2))
        (Icc 0 t ×ˢ univ) (Icc 0 T ×ˢ univ) := fun q hq ↦
      ⟨⟨sub_nonneg.mpr hq.1.2, (sub_le_self t hq.1.1).trans htT⟩, mem_univ _⟩
    have hmHat_rev : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ mHat (t - q.1) q.2)
        (Icc 0 t ×ˢ univ) :=
      hmHat_cont.comp
        ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn hmap
    have hg'_rev : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ deriv g q.2.2) (Icc 0 t ×ˢ univ) :=
      (hg'_cd.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
    exact (hg'_rev.prodMk hmHat_rev).neg
  have hV_rev_bd : ∀ s ∈ Icc 0 t, ∀ p : ℝ × ℝ, ‖V_rev s p‖ ≤ K * (1 + ‖p‖) := fun s hs p ↦ by
    have hτ_mem : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans htT⟩
    have hv_le : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
    have h1 : |deriv g p.2| ≤ K * (1 + ‖p‖) := by
      have htri : |deriv g p.2| ≤ |deriv g p.2 - deriv g 0| + |deriv g 0| := by
        simpa only [sub_add_cancel] using abs_add_le (deriv g p.2 - deriv g 0) (deriv g 0)
      have hdg : |deriv g p.2 - deriv g 0| ≤ C * |p.2| := by
        simpa only [sub_zero, Real.norm_eq_abs] using hg_lip p.2 0
      have hc1 : C * |p.2| ≤ C * ‖p‖ := mul_le_mul_of_nonneg_left hv_le hC
      have hdg0 : 0 ≤ |deriv g 0| := abs_nonneg _
      have hK1 : C * ‖p‖ + |deriv g 0| ≤ K * ‖p‖ + K :=
        add_le_add (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg p))
          (by dsimp [K]; linarith)
      linarith [show K * (1 + ‖p‖) = K * ‖p‖ + K by ring]
    have h2 : |mHat (t - s) p| ≤ K * (1 + ‖p‖) := by
      have htri1 : |mHat (t - s) p| ≤ |mHat (t - s) p - m (t - s) p| + |m (t - s) p| := by
        simpa only [sub_add_cancel] using abs_add_le (mHat (t - s) p - m (t - s) p) (m (t - s) p)
      have htri2 : |m (t - s) p| ≤ |m (t - s) p - m (t - s) (0, 0)| + |m (t - s) (0, 0)| := by
        simpa only [sub_add_cancel] using
          abs_add_le (m (t - s) p - m (t - s) (0, 0)) (m (t - s) (0, 0))
      have herr_ts : |mHat (t - s) p - m (t - s) p| ≤ E_m := by
        rw [abs_sub_comm]; exact herr (t - s) hτ_mem p
      have hmlip_ts : |m (t - s) p - m (t - s) (0, 0)| ≤ L_m * ‖p‖ := by
        simpa only [show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero] using
          hm_lip (t - s) hτ_mem p (0, 0)
      have hm0_ts : |m (t - s) (0, 0)| ≤ M₀ := hτ₀_max hτ_mem
      have hdg0 : 0 ≤ |deriv g 0| := abs_nonneg _
      have hK2 : E_m + L_m * ‖p‖ + M₀ ≤ K * ‖p‖ + K := by
        have hL : L_m * ‖p‖ ≤ K * ‖p‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg p)
        dsimp [K] at *; linarith
      linarith [show K * (1 + ‖p‖) = K * ‖p‖ + K by ring]
    dsimp only [V_rev]
    rw [norm_neg, charFieldProd_apply, Prod.norm_def]
    exact max_le h1 h2
  obtain ⟨z, hz_cont, hz_init, hz_deriv, _⟩ :=
    ODE.exists_global_hasDerivWithinAt_of_linearGrowth ht0 hK_nn hV_rev_cont hV_rev_bd xv
  refine ⟨fun τ ↦ z (t - τ),
    (hz_cont.comp (continuous_const.sub continuous_id)).continuousOn, fun τ hτ ↦ ?_, ?_⟩
  · have hsub_mem : t - τ ∈ Ioo 0 t := ⟨sub_pos.mpr hτ.2, sub_lt_self t hτ.1⟩
    have hz_d := (hz_deriv (t - τ) (Ioo_subset_Icc_self hsub_mem)).hasDerivAt
      (Icc_mem_nhds hsub_mem.1 hsub_mem.2)
    have hcomp := hz_d.scomp τ ((hasDerivAt_id τ).const_sub t)
    simpa [V_rev, Function.comp_def, sub_sub_cancel, neg_one_smul] using hcomp
  · simp [hz_init]

/-- Uniqueness for classical solutions of  and  on
`[0, T] × ℝ²` (`line 171`): every `F` satisfying `IsScalarCDFTransportOn g m G T F` coincides
on `[0, T] × ℝ²` with the characteristic solution `nonautTransportSol g m G T`. -/
theorem eq_nonautTransportSol_of_isScalarCDFTransportOn {g : ℝ → ℝ} {m : ℝ → ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} {T C L_m : ℝ} (hT : 0 ≤ T)
    (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    {F : ℝ → ℝ → ℝ → ℝ} (hF : IsScalarCDFTransportOn g m G T F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : ℝ) :
    F t x v = nonautTransportSol g m G T t x v := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hF.1 x v, nonautTransportSol_zero g m G hT x v]
  obtain ⟨hV_cont, hV_lip⟩ := charFieldProd_cont_and_lip hT hg hg_bound hm_cont hm_lip
  let γ : ℝ → ℝ × ℝ := ODE.nonautFlow (charFieldProd g m) 0 T t (x, v)
  exact isScalarCDFTransportOn_eq_init_of_char hF ht_pos ht.2
    ((ODE.continuousOn_nonautFlow ht hV_cont hV_lip (x, v)).mono (Icc_subset_Icc_right ht.2))
    (fun τ hτ ↦ ODE.hasDerivAt_nonautFlow ht hV_cont hV_lip (x, v) ⟨hτ.1, hτ.2.trans_le ht.2⟩)
    (ODE.nonautFlow_init _ ht (x, v))

/-- Full transport PDE formulation of  on `[0, T] × ℝ²` (`lines 503–528`) for
**arbitrary** classical solutions `F` and `FHat` of (`eq:F_eq`) and (`eq:Fappr`):
for every $t \in [0, T]$, $\|(F - \hat{F})(t, \cdot)\|_{L^\infty_{x, v}} \le
e^{(C + L_m) t} L_G E_m t$. -/
theorem error_estimate_isScalarCDFTransportOn {g : ℝ → ℝ} {m mHat : ℝ → ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} {T C L_m L_G E_m : ℝ} (hT : 0 ≤ T)
    (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, |m τ p - m τ q| ≤ L_m * ‖p - q‖)
    (hmHat_cont : ContinuousOn (Function.uncurry mHat) (Icc 0 T ×ˢ univ))
    (hG : Differentiable ℝ G) (hG_bound : ∀ p : ℝ × ℝ, ‖fderiv ℝ G p‖ ≤ L_G)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, |m τ p - mHat τ p| ≤ E_m)
    {F FHat : ℝ → ℝ → ℝ → ℝ}
    (hF : IsScalarCDFTransportOn g m G T F) (hFHat : IsScalarCDFTransportOn g mHat G T FHat) :
    ∀ t ∈ Icc 0 T,
      BddAbove (Set.range fun p : ℝ × ℝ ↦ |F t p.1 p.2 - FHat t p.1 p.2|) ∧
      (⨆ p : ℝ × ℝ, |F t p.1 p.2 - FHat t p.1 p.2|) ≤
        Real.exp ((C + L_m) * t) * L_G * E_m * t ∧
      (∀ x : ℝ, BddAbove (Set.range fun v : ℝ ↦ |F t x v - FHat t x v|)) ∧
      (⨆ x : ℝ, ⨆ v : ℝ, |F t x v - FHat t x v|) ≤
        Real.exp ((C + L_m) * t) * L_G * E_m * t := by
  obtain ⟨hV_cont, hV_lip⟩ := charFieldProd_cont_and_lip hT hg hg_bound hm_cont hm_lip
  have hC : 0 ≤ C := (norm_nonneg (deriv (deriv g) 0)).trans (hg_bound 0)
  have hLm : 0 ≤ L_m := by
    have h1 := hm_lip 0 ⟨le_rfl, hT⟩ (0, 0) (1, 0)
    have hnorm : ‖((0, 0) : ℝ × ℝ) - (1, 0)‖ = 1 := by
      rw [Prod.norm_def]; simp
    rw [hnorm, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hLG : 0 ≤ L_G := (norm_nonneg (fderiv ℝ G (0, 0))).trans (hG_bound (0, 0))
  have hEm : 0 ≤ E_m := (abs_nonneg _).trans (herr 0 ⟨le_rfl, hT⟩ (0, 0))
  have hG_lip : ∀ p ∈ (univ : Set (ℝ × ℝ)), ∀ q ∈ (univ : Set (ℝ × ℝ)),
      |G p - G q| ≤ L_G * ‖p - q‖ := fun p _ q _ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hG z) (fun z _ ↦ hG_bound z)
      (mem_univ q) (mem_univ p)
  intro t ht
  have hpt : ∀ p : ℝ × ℝ, |F t p.1 p.2 - FHat t p.1 p.2| ≤
      Real.exp ((C + L_m) * t) * L_G * E_m * t := fun p ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hF.1 p.1 p.2, hFHat.1 p.1 p.2, sub_self, abs_zero]
      simp
    obtain ⟨ψHat, hψHat_cont, hψHat_deriv, hψHat_term⟩ := exists_backward_char_peano hT ht_pos.le
      ht.2 hC hLm hEm hg hg_bound hm_cont hm_lip hmHat_cont herr p
    rw [eq_nonautTransportSol_of_isScalarCDFTransportOn hT hg hg_bound hm_cont hm_lip hF ht p.1 p.2,
      isScalarCDFTransportOn_eq_init_of_char hFHat ht_pos ht.2 hψHat_cont hψHat_deriv hψHat_term]
    exact (charError_prod_le ht.1 ht.2 hC hLm hLG hEm
      (norm_deriv_sub_le_of_norm_secondDeriv_le
        ((contDiff_one_deriv hg).differentiable (by simp)) hg_bound)
      (fun τ hτ q₁ _ q₂ _ ↦ hm_lip τ hτ q₁ q₂) hG_lip (fun τ hτ q _ ↦ herr τ hτ q)
      (ψ := ODE.nonautFlow (charFieldProd g m) 0 T t p)
      (ψHat := ψHat)
      ((ODE.continuousOn_nonautFlow ht hV_cont hV_lip p).mono (Icc_subset_Icc_right ht.2))
      hψHat_cont
      (fun τ hτ ↦ ODE.hasDerivAt_nonautFlow ht hV_cont hV_lip p ⟨hτ.1, hτ.2.trans_le ht.2⟩)
      hψHat_deriv (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
      (ODE.nonautFlow_init _ ht p) hψHat_term).2
  exact ⟨⟨_, by rintro _ ⟨p, rfl⟩; exact hpt p⟩, ciSup_le hpt,
    fun x ↦ ⟨_, by rintro _ ⟨v, rfl⟩; exact hpt (x, v)⟩,
    ciSup_le fun x ↦ ciSup_le fun v ↦ hpt (x, v)⟩

/-- Constructive `nonautTransportSol` instantiation of  on `[0, T] × ℝ²`
(`lines 503–528`). -/
theorem error_estimate_nonautTransportSol {g : ℝ → ℝ} {m mHat : ℝ → ℝ × ℝ → ℝ}
    {G : ℝ × ℝ → ℝ} {T C L_m L_mHat L_G E_m : ℝ} (hT : 0 ≤ T)
    (hg : ContDiff ℝ 2 g) (hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ C)
    (hm_cont : ContinuousOn (Function.uncurry m) (Icc 0 T ×ˢ univ))
    (hm_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (m τ))
    (hm_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ L_m)
    (hmHat_cont : ContinuousOn (Function.uncurry mHat) (Icc 0 T ×ˢ univ))
    (hmHat_smooth : ∀ τ ∈ Icc 0 T, ContDiff ℝ 1 (mHat τ))
    (hmHat_fderiv_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (mHat q.1) q.2)
      (Icc 0 T ×ˢ univ))
    (hmHat_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (mHat τ) p‖ ≤ L_mHat)
    (hG : Differentiable ℝ G) (hG_bound : ∀ p : ℝ × ℝ, ‖fderiv ℝ G p‖ ≤ L_G)
    (herr : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, |m τ p - mHat τ p| ≤ E_m) :
    let F := nonautTransportSol g m G T
    let FHat := nonautTransportSol g mHat G T
    IsScalarCDFTransportOn g m G T F ∧
      IsScalarCDFTransportOn g mHat G T FHat ∧
      ∀ t ∈ Icc 0 T,
        BddAbove (Set.range fun p : ℝ × ℝ ↦ |F t p.1 p.2 - FHat t p.1 p.2|) ∧
        (⨆ p : ℝ × ℝ, |F t p.1 p.2 - FHat t p.1 p.2|) ≤
          Real.exp ((C + L_m) * t) * L_G * E_m * t ∧
        (∀ x : ℝ, BddAbove (Set.range fun v : ℝ ↦ |F t x v - FHat t x v|)) ∧
        (⨆ x : ℝ, ⨆ v : ℝ, |F t x v - FHat t x v|) ≤
          Real.exp ((C + L_m) * t) * L_G * E_m * t := by
  intro F FHat
  have hF := isScalarCDFTransportOn_nonautTransportSol hT hg hg_bound hm_cont hm_smooth
    hm_fderiv_cont hm_lip hG
  have hFHat := isScalarCDFTransportOn_nonautTransportSol hT hg hg_bound hmHat_cont hmHat_smooth
    hmHat_fderiv_cont hmHat_lip hG
  have hm_lip_dist : ∀ τ ∈ Icc 0 T, ∀ p q : ℝ × ℝ, |m τ p - m τ q| ≤ L_m * ‖p - q‖ :=
    fun τ hτ p q ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hm_smooth τ hτ).differentiable (by simp) z) (fun z _ ↦ hm_lip τ hτ z)
      (mem_univ q) (mem_univ p)
  exact ⟨hF, hFHat, error_estimate_isScalarCDFTransportOn hT hg hg_bound hm_cont hm_lip_dist
    hmHat_cont hG hG_bound herr hF hFHat⟩

private lemma contDiff_and_continuous_fderiv_of_uncurry {m : ℝ → ℝ × ℝ → ℝ}
    (hm : ContDiff ℝ 1 (Function.uncurry m)) :
    (∀ τ : ℝ, ContDiff ℝ 1 (m τ)) ∧
      Continuous (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2) := by
  refine ⟨fun τ ↦ hm.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  have hfd_eq : (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (m q.1) q.2) =
      fun q ↦ (fderiv ℝ (Function.uncurry m) q).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    funext q
    have hcomp : HasFDerivAt (Function.uncurry m ∘ fun p : ℝ × ℝ ↦ (q.1, p))
        ((fderiv ℝ (Function.uncurry m) q).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q.2 :=
      (hm.differentiable (by simp) q).hasFDerivAt.comp q.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
    simpa [Function.comp_def, Function.uncurry] using hcomp.fderiv
  rw [hfd_eq]
  exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) ℝ).flip
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.comp (hm.continuous_fderiv (by simp))

private lemma opNorm_smul_fst_add_smul_snd_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw1 : |w.1| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le w
  have hw2 : |w.2| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le w
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Real.norm_eq_abs]
  calc |a * w.1 + b * w.2| ≤ |a * w.1| + |b * w.2| := abs_add_le _ _
    _ = |a| * |w.1| + |b| * |w.2| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ‖w‖ + |b| * ‖w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hw1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _))
    _ = (|a| + |b|) * ‖w‖ := by ring

/-- Concrete non-vacuity instantiation of  on non-trivial smooth data:
quadratic Burgers flux $g(v) = v^2 / 2$ ($C = 1$), Gaussian initial CDF
$G(x, v) = \Phi((v - \sin x) / \sigma)$ (`eq:G1`, $L_G = 2 / (\sigma \sqrt{2\pi}) > 0$),
and non-zero bounded Lipschitz drifts $m(\tau, x, v) = \cos \tau \sin x \cos v$ ($L_m = 2$) and
$\hat{m}(\tau, x, v) = m(\tau, x, v) + \delta \cos x$ ($E_m = \delta > 0$). -/
theorem error_estimate_burgers_gaussian_witness {T σ δ : ℝ} (hT : 0 ≤ T) (hσ : 0 < σ)
    (hδ : 0 < δ) :
    let g : ℝ → ℝ := fun v ↦ v ^ 2 / 2
    let G : ℝ × ℝ → ℝ :=
      fun p ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((p.2 - Real.sin p.1) / σ)
    let m : ℝ → ℝ × ℝ → ℝ := fun τ p ↦ Real.cos τ * (Real.sin p.1 * Real.cos p.2)
    let mHat : ℝ → ℝ × ℝ → ℝ := fun τ p ↦ m τ p + δ * Real.cos p.1
    let L_G : ℝ := 2 / (σ * Real.sqrt (2 * Real.pi))
    let F := nonautTransportSol g m G T
    let FHat := nonautTransportSol g mHat G T
    0 < L_G ∧
      IsScalarCDFTransportOn g m G T F ∧
      IsScalarCDFTransportOn g mHat G T FHat ∧
      ∀ t ∈ Icc 0 T,
        BddAbove (Set.range fun p : ℝ × ℝ ↦ |F t p.1 p.2 - FHat t p.1 p.2|) ∧
        (⨆ p : ℝ × ℝ, |F t p.1 p.2 - FHat t p.1 p.2|) ≤
          Real.exp ((1 + 2) * t) * L_G * δ * t := by
  intro g G m mHat L_G F FHat
  have hLG_pos : 0 < L_G := by dsimp [L_G]; positivity
  have hg_cd : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hg_bound : ∀ v : ℝ, ‖deriv (deriv g) v‖ ≤ 1 := fun v ↦ by
    rw [show deriv g = fun y ↦ y from funext fun y ↦
      (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)).deriv]; simp
  have hm_un : ContDiff ℝ 1 (Function.uncurry m) := by dsimp [m, Function.uncurry]; fun_prop
  have hmHat_un : ContDiff ℝ 1 (Function.uncurry mHat) := by
    dsimp [mHat, m, Function.uncurry]; fun_prop
  obtain ⟨hm_smooth, hm_fderiv_cont⟩ := contDiff_and_continuous_fderiv_of_uncurry hm_un
  obtain ⟨hmHat_smooth, hmHat_fderiv_cont⟩ := contDiff_and_continuous_fderiv_of_uncurry hmHat_un
  have hm_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (m τ) p‖ ≤ 2 := fun τ _ p ↦ by
    have hm_fd := (((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))).mul
      ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ)))).const_mul
      (Real.cos τ)
    change HasFDerivAt (m τ) _ p at hm_fd; rw [hm_fd.fderiv]
    have heq : Real.cos τ • ((Real.sin ∘ Prod.fst) p • (-Real.sin p.2 •
        ContinuousLinearMap.snd ℝ ℝ ℝ) + (Real.cos ∘ Prod.snd) p •
          (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
        (Real.cos τ * Real.cos p.2 * Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (Real.cos τ * Real.sin p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun w ↦ by simp; ring
    rw [heq]
    refine (opNorm_smul_fst_add_smul_snd_le _ _).trans ?_
    simp only [abs_mul, abs_neg]
    have ht1 := mul_le_mul (mul_le_mul (Real.abs_cos_le_one τ) (Real.abs_cos_le_one p.2)
      (abs_nonneg _) zero_le_one) (Real.abs_cos_le_one p.1) (abs_nonneg _) (by norm_num)
    have ht2 := mul_le_mul (mul_le_mul (Real.abs_cos_le_one τ) (Real.abs_sin_le_one p.1)
      (abs_nonneg _) zero_le_one) (Real.abs_sin_le_one p.2) (abs_nonneg _) (by norm_num)
    linarith
  have hmHat_lip : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, ‖fderiv ℝ (mHat τ) p‖ ≤ 2 + δ := fun τ hτ p ↦ by
    have h0 := (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
    have hcos : HasFDerivAt (fun q : ℝ × ℝ ↦ δ * Real.cos q.1)
        ((δ * (-Real.sin p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      simpa only [Function.comp_def, smul_smul] using h0.const_mul δ
    have hmHat_fd : fderiv ℝ (mHat τ) p = fderiv ℝ (m τ) p +
        (δ * (-Real.sin p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (((hm_smooth τ).differentiable (by simp) p).hasFDerivAt.add hcos).fderiv
    rw [hmHat_fd]
    refine (norm_add_le _ _).trans (add_le_add (hm_lip τ hτ p) ?_)
    have heq : (δ * (-Real.sin p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (δ * (-Real.sin p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by simp
    rw [heq]
    refine (opNorm_smul_fst_add_smul_snd_le _ _).trans ?_
    simp only [abs_zero, add_zero, abs_mul, abs_neg, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _)
  let arg : ℝ × ℝ → ℝ := fun p ↦ (p.2 - Real.sin p.1) / σ
  have harg_fd : ∀ p : ℝ × ℝ, HasFDerivAt arg
      (σ⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
        Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun p ↦ by
    simpa [arg, div_eq_inv_mul] using ((hasFDerivAt_snd (𝕜 := ℝ)).sub
      ((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ)))).const_mul σ⁻¹
  have hG_fd : ∀ p : ℝ × ℝ, HasFDerivAt G ((ProbabilityTheory.gaussianPDFReal 0 1 (arg p)) •
      (σ⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
        Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) p := fun p ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (arg p)).comp_hasFDerivAt
      p (harg_fd p)
  have hG_bound : ∀ p : ℝ × ℝ, ‖fderiv ℝ G p‖ ≤ L_G := fun p ↦ by
    rw [(hG_fd p).fderiv]
    have hpdf_le : ProbabilityTheory.gaussianPDFReal 0 1 (arg p) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (arg p)]))
    have hlin : ‖σ⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
        Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)‖ ≤ 2 / σ := by
      have heq : σ⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
          Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (-(σ⁻¹ * Real.cos p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            σ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ :=
        ContinuousLinearMap.ext fun w ↦ by simp; ring
      rw [heq]
      refine (opNorm_smul_fst_add_smul_snd_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
      have h1 : σ⁻¹ * |Real.cos p.1| ≤ σ⁻¹ :=
        mul_le_of_le_one_right (inv_pos.mpr hσ).le (Real.abs_cos_le_one _)
      linarith [show 2 / σ = σ⁻¹ + σ⁻¹ by ring]
    rw [norm_smul, Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (arg p))]
    exact (mul_le_mul hpdf_le hlin (norm_nonneg _) (by positivity)).trans_eq (by dsimp [L_G]; ring)
  have herr : ∀ τ ∈ Icc 0 T, ∀ p : ℝ × ℝ, |m τ p - mHat τ p| ≤ δ := fun τ _ p ↦ by
    dsimp [mHat]; rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one p.1)
  obtain ⟨hF_pde, hFHat_pde, hbound⟩ := error_estimate_nonautTransportSol hT hg_cd hg_bound
    hm_un.continuous.continuousOn (fun τ _ ↦ hm_smooth τ) hm_fderiv_cont.continuousOn hm_lip
    hmHat_un.continuous.continuousOn (fun τ _ ↦ hmHat_smooth τ) hmHat_fderiv_cont.continuousOn
    hmHat_lip (fun p ↦ (hG_fd p).differentiableAt) hG_bound herr
  exact ⟨hLG_pos, hF_pde, hFHat_pde, fun t ht ↦ ⟨(hbound t ht).1, (hbound t ht).2.1⟩⟩

end NonautTransportPDE

end Papers.arxiv_2509_05039

end
