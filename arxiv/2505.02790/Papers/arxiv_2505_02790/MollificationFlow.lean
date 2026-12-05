module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.SmoothExactness

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Mollification Flow and `C¹` Calibration Chart Existence

This module completes the repaired Appendix A proof of `Lemma \ref{lem_esistenzacalibrazione}` for
`arXiv:2505.02790` under standard Lean axioms. Given a `C^{1,1}` frame `X` normalized at `0`, it
constructs a `C¹` calibration chart `(r, f, Y, Λtilde)` on `ball 0 r` by cutoff, shrinking-bump
mollification, cutoff Hamiltonian flows, uniform Grönwall approximation, smooth exactness, and
uniform limit passing.

## Main declarations

- `Papers.arxiv_2505_02790.exists_c1_calibration_chart`

## Source correspondence

- `QUINQUIES.tex:275-320` (`Appendix A`, repair of `Lemma \ref{lem_esistenzacalibrazione}`)
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2505_02790

section MainTheorem

private theorem tendstoUniformly_cutoff_hamVF {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {m : ℕ}
    {X_k : ℕ → Fin m → (ℝ × E') → (ℝ × E')} {Xhat : Fin m → (ℝ × E') → (ℝ × E')}
    {η : ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) → ℝ}
    {z₀ : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)} {Rη M₀ M₁ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hη_range : range η ⊆ Icc 0 1) (hη_supp : tsupport η ⊆ ball z₀ Rη)
    (hz_ball : ∀ z ∈ ball z₀ Rη, ‖z.2‖ ≤ 2)
    (hXk_M₀ : ∀ k i q, ‖X_k k i q‖ ≤ M₀) (hXhat_M₀ : ∀ i q, ‖Xhat i q‖ ≤ M₀)
    (hXk_M₁ : ∀ k i q, ‖fderiv ℝ (X_k k i) q‖ ≤ M₁)
    (hXk_unif : ∀ i, TendstoUniformly (fun k ↦ X_k k i) (Xhat i) atTop)
    (hdXk_unif : ∀ i, TendstoUniformly (fun k ↦ fderiv ℝ (X_k k i)) (fderiv ℝ (Xhat i)) atTop) :
    TendstoUniformly (fun k z ↦ η z • hamVF (X_k k) z) (fun z ↦ η z • hamVF Xhat z) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C_err : ℝ := (m : ℝ) * (4 * M₀ + 4 * M₁ + 4 * M₀) + 1
  have hC_pos : 0 < C_err := by positivity
  have hεC_pos : 0 < ε / C_err := div_pos hε hC_pos
  have h0_ev : ∀ᶠ k in atTop, ∀ i : Fin m, ∀ q, ‖X_k k i q - Xhat i q‖ < ε / C_err := by
    rw [eventually_all]; intro i
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hXk_unif i)) (ε / C_err) hεC_pos]
      with k hk q
    simpa only [dist_eq_norm, norm_sub_rev] using hk q
  have h1_ev : ∀ᶠ k in atTop, ∀ i : Fin m, ∀ q,
      ‖fderiv ℝ (X_k k i) q - fderiv ℝ (Xhat i) q‖ < ε / C_err := by
    rw [eventually_all]; intro i
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hdXk_unif i)) (ε / C_err) hεC_pos]
      with k hk q
    simpa only [dist_eq_norm, norm_sub_rev] using hk q
  filter_upwards [h0_ev, h1_ev] with k hk0 hk1 z
  rw [dist_comm, dist_eq_norm]
  by_cases hz : z ∈ ball z₀ Rη
  · have hη_le : |η z| ≤ 1 := by
      have hm := hη_range ⟨z, rfl⟩; exact abs_le.mpr ⟨by linarith [hm.1], hm.2⟩
    have hdiff := norm_hamVF_frame_sub_le hM₀ hM₁ hεC_pos.le hεC_pos.le
      (hXk_M₀ k) hXhat_M₀ (hXk_M₁ k) (fun i q ↦ (hk0 i q).le) (fun i q ↦ (hk1 i q).le)
      (hz_ball z hz)
    have hmax : max (4 * M₀ * (ε / C_err)) (4 * M₁ * (ε / C_err) + 4 * M₀ * (ε / C_err)) ≤
        (4 * M₀ + 4 * M₁ + 4 * M₀) * (ε / C_err) := by
      have h1 : 0 ≤ (4 * M₁ + 4 * M₀) * (ε / C_err) := by positivity
      have h2 : 0 ≤ 4 * M₀ * (ε / C_err) := by positivity
      exact max_le (by linarith) (by linarith)
    calc ‖η z • hamVF (X_k k) z - η z • hamVF Xhat z‖
        = |η z| * ‖hamVF (X_k k) z - hamVF Xhat z‖ := by
          simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
      _ ≤ (m : ℝ) * ((4 * M₀ + 4 * M₁ + 4 * M₀) * (ε / C_err)) :=
          (mul_le_mul hη_le hdiff (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg m))
      _ < C_err * (ε / C_err) := by
          have hlt : (m : ℝ) * (4 * M₀ + 4 * M₁ + 4 * M₀) < C_err := by dsimp only [C_err]; linarith
          nlinarith
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  · have h0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hη_supp hm)
    simpa [h0] using hε

private theorem tendstoUniformly_sum_fst_sq {E' : Type*} [NormedAddCommGroup E'] {m : ℕ}
    {X_k : ℕ → Fin m → (ℝ × E') → (ℝ × E')} {Xhat : Fin m → (ℝ × E') → (ℝ × E')}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hXk_M₀ : ∀ k i q, ‖X_k k i q‖ ≤ M₀) (hXhat_M₀ : ∀ i q, ‖Xhat i q‖ ≤ M₀)
    (hXk_unif : ∀ i, TendstoUniformly (fun k ↦ X_k k i) (Xhat i) atTop) :
    TendstoUniformly (fun k (x' : E') ↦ ∑ i : Fin m, (X_k k i (0, x')).1 ^ 2)
      (fun x' : E' ↦ ∑ i : Fin m, (Xhat i (0, x')).1 ^ 2) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C_s : ℝ := 2 * (m : ℝ) * M₀ + 1
  have hCs : 0 < C_s := by positivity
  have h_ev : ∀ᶠ k in atTop, ∀ i : Fin m, ∀ q, ‖X_k k i q - Xhat i q‖ < ε / C_s := by
    rw [eventually_all]; intro i
    filter_upwards [(Metric.tendstoUniformly_iff.mp (hXk_unif i)) (ε / C_s) (div_pos hε hCs)]
      with k hk q
    simpa only [dist_eq_norm, norm_sub_rev] using hk q
  filter_upwards [h_ev] with k hk x'
  rw [dist_comm, Real.dist_eq]
  calc |∑ i : Fin m, (X_k k i (0, x')).1 ^ 2 - ∑ i : Fin m, (Xhat i (0, x')).1 ^ 2|
      ≤ ∑ i : Fin m, |(X_k k i (0, x')).1 ^ 2 - (Xhat i (0, x')).1 ^ 2| := by
          rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, 2 * M₀ * (ε / C_s) := Finset.sum_le_sum fun i _ ↦ by
        have hf : (X_k k i (0, x')).1 ^ 2 - (Xhat i (0, x')).1 ^ 2 =
            ((X_k k i (0, x')).1 + (Xhat i (0, x')).1) *
              ((X_k k i (0, x')).1 - (Xhat i (0, x')).1) := by ring
        rw [hf, abs_mul]
        have ha : |(X_k k i (0, x')).1| ≤ M₀ := by
          rw [← Real.norm_eq_abs]; exact (norm_fst_le (X_k k i (0, x'))).trans (hXk_M₀ k i _)
        have hb : |(Xhat i (0, x')).1| ≤ M₀ := by
          rw [← Real.norm_eq_abs]; exact (norm_fst_le (Xhat i (0, x'))).trans (hXhat_M₀ i _)
        have hd : |(X_k k i (0, x')).1 - (Xhat i (0, x')).1| ≤ ε / C_s := by
          rw [← Real.norm_eq_abs]
          exact (norm_fst_le (X_k k i (0, x') - Xhat i (0, x'))).trans (hk i (0, x')).le
        exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd (abs_nonneg _) (by positivity)
    _ = 2 * (m : ℝ) * M₀ * (ε / C_s) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ < C_s * (ε / C_s) := by
        have hlt : 2 * (m : ℝ) * M₀ < C_s := by dsimp only [C_s]; linarith
        nlinarith [div_pos hε hCs]
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hCs)

private theorem smooth_hamFlow_ode_and_chart {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {m : ℕ}
    {Y : Fin m → (ℝ × E') → (ℝ × E')} (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    {η : ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) → ℝ} (hη : ContDiff ℝ ∞ η)
    {K_V : ℝ≥0} (hV_lip : LipschitzWith K_V (fun z ↦ η z • hamVF Y z))
    {σ₀ r_s : ℝ} (hσ₀ : 0 < σ₀) (hσ₀_rs : σ₀ ≤ r_s)
    (hs_pos : ∀ x' ∈ closedBall (0 : E') r_s, 0 < ∑ i : Fin m, (Y i (0, x')).1 ^ 2)
    (hZ_eta : ∀ u ∈ closedBall (0 : ℝ × E') σ₀,
      let c := fun x' : E' ↦ (Real.sqrt (∑ i : Fin m, (Y i (0, x')).1 ^ 2))⁻¹
      η (ODE.globalSolution (fun z ↦ η z • hamVF Y z) hV_lip
        ((0, u.2), c u.2 • fst ℝ ℝ E') u.1) = 1) :
    let V := fun z ↦ η z • hamVF Y z
    let c := fun x' : E' ↦ (Real.sqrt (∑ i : Fin m, (Y i (0, x')).1 ^ 2))⁻¹
    let Z := fun u : ℝ × E' ↦ ODE.globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') u.1
    (∀ u ∈ ball (0 : ℝ × E') σ₀,
      subRiemannianHamiltonian Y (Z u).1 (Z u).2 = 1 / 2) ∧
    (∀ hApprox : ApproximatesLinearOn (fun u ↦ (Z u).1)
        ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ₀) (1 / 2),
      ∀ x ∈ ball (0 : ℝ × E') (σ₀ / 4),
        let e := hApprox.toOpenPartialHomeomorph (fun u ↦ (Z u).1) (ball 0 σ₀)
          hc_half_lt_refl_nnnorm_inv isOpen_ball
        HasFDerivAt (fun y ↦ (e.symm y).1) (Z (e.symm x)).2 x) := by
  intro V c Z
  have hQd : ∀ u ∈ ball (0 : ℝ × E') σ₀,
      HasDerivAt (fun s ↦ (Z (s, u.2)).1)
        (∑ i : Fin m, (Z u).2 (Y i (Z u).1) • Y i (Z u).1) u.1 := fun u hu ↦ by
    have h1 : HasDerivAt (fun s ↦ (Z (s, u.2)).1) (V (Z (u.1, u.2))).1 u.1 :=
      (fst ℝ (ℝ × E') ((ℝ × E') →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt u.1
        (ODE.hasDerivAt_globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') u.1)
    have hV1 : (V (Z (u.1, u.2))).1 = ∑ i : Fin m, (Z u).2 (Y i (Z u).1) • Y i (Z u).1 := by
      change (η (Z u) • hamVF Y (Z u)).1 = _
      rw [hZ_eta u (ball_subset_closedBall hu), one_smul, hamVF_apply]
    exact hV1 ▸ h1
  have hΛd : ∀ u ∈ ball (0 : ℝ × E') σ₀,
      HasDerivAt (fun s ↦ (Z (s, u.2)).2)
        (-∑ i : Fin m, (Z u).2 (Y i (Z u).1) • (Z u).2.comp (fderiv ℝ (Y i) (Z u).1)) u.1 :=
    fun u hu ↦ by
      have h1 : HasDerivAt (fun s ↦ (Z (s, u.2)).2) (V (Z (u.1, u.2))).2 u.1 :=
        (snd ℝ (ℝ × E') ((ℝ × E') →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt u.1
          (ODE.hasDerivAt_globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') u.1)
      have hV2 : (V (Z (u.1, u.2))).2 =
          -∑ i : Fin m, (Z u).2 (Y i (Z u).1) • (Z u).2.comp (fderiv ℝ (Y i) (Z u).1) := by
        change (η (Z u) • hamVF Y (Z u)).2 = _
        rw [hZ_eta u (ball_subset_closedBall hu), one_smul, hamVF_apply]
      exact hV2 ▸ h1
  have hH0 : ∀ x' ∈ ball (0 : E') σ₀,
      subRiemannianHamiltonian Y (Z (0, x')).1 (Z (0, x')).2 = 1 / 2 := fun x' hx' ↦ by
    have hs : 0 < ∑ i : Fin m, (Y i (0, x')).1 ^ 2 :=
      hs_pos x' (ball_subset_closedBall (ball_subset_ball hσ₀_rs hx'))
    simp only [Z, ODE.globalSolution_zero, subRiemannianHamiltonian_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, mul_pow, ← Finset.mul_sum]
    change (1 / 2 : ℝ) * (c x' ^ 2 * ∑ i : Fin m, (Y i (0, x')).1 ^ 2) = 1 / 2
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ (ne_of_gt hs), mul_one]
  have hH := hamiltonian_eq_half_of_flow (Q := fun u ↦ (Z u).1) (Λ := fun u ↦ (Z u).2)
    (fun i ↦ (hY i).of_le (by norm_num)) hσ₀ hQd hΛd hH0
  refine ⟨hH, fun hApprox ↦ ?_⟩
  have hZ_smooth : ContDiffOn ℝ ∞ Z (ball (0 : ℝ × E') σ₀) := by
    have hflow : ContDiff ℝ ∞ (fun p : ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) × ℝ ↦
        ODE.globalSolution V hV_lip p.1 p.2) := by
      have htop : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ∞ := by
        rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
      have hVsm : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) V := by
        rw [htop]
        exact hη.smul (contDiff_hamVF hY)
      have hg := ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) V hV_lip hVsm
      rwa [htop] at hg
    have hc_smooth : ContDiffOn ℝ ∞ c (ball (0 : E') r_s) := fun x' hx' ↦ by
      have hs : 0 < ∑ i : Fin m, (Y i (0, x')).1 ^ 2 := hs_pos x' (ball_subset_closedBall hx')
      have hs_sm : ContDiff ℝ ∞ (fun x' : E' ↦ ∑ i : Fin m, (Y i (0, x')).1 ^ 2) :=
        ContDiff.sum fun i _ ↦
          (contDiff_fst.comp ((hY i).comp (contDiff_const.prodMk contDiff_id))).pow 2
      exact (((Real.contDiffAt_sqrt (ne_of_gt hs)).comp x' hs_sm.contDiffAt).inv
        (ne_of_gt (Real.sqrt_pos.mpr hs))).contDiffWithinAt
    have hsnd : MapsTo Prod.snd (ball (0 : ℝ × E') σ₀) (ball (0 : E') r_s) := fun u hu ↦
      mem_ball_zero_iff.mpr ((norm_snd_le u).trans_lt ((mem_ball_zero_iff.mp hu).trans_le hσ₀_rs))
    exact hflow.comp_contDiffOn
      (((contDiffOn_const.prodMk contDiffOn_snd).prodMk
        ((hc_smooth.comp contDiffOn_snd hsnd).smul contDiffOn_const)).prodMk contDiffOn_fst)
  have hQ2 : ContDiffOn ℝ 2 (fun u ↦ (Z u).1) (ball 0 σ₀) :=
    (contDiff_fst.comp_contDiffOn hZ_smooth).of_le (by norm_num)
  have hΛ1 : ContDiffOn ℝ 1 (fun u ↦ (Z u).2) (ball 0 σ₀) :=
    (contDiff_snd.comp_contDiffOn hZ_smooth).of_le (by norm_num)
  have hExact := smooth_exactness_identity (Q := fun u ↦ (Z u).1) (Λ := fun u ↦ (Z u).2)
    (fun i ↦ (hY i).of_le (by norm_num)) hσ₀ hQ2 hΛ1
    hQd hΛd hH (fun x' _ ↦ by simp [Z, ODE.globalSolution_zero])
    (fun x' _ w ↦ by simp [Z, ODE.globalSolution_zero])
  exact hasFDerivAt_smooth_chart (Q := fun u ↦ (Z u).1) (Λ := fun u ↦ (Z u).2) hσ₀
    (fun u hu ↦ (hQ2.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hu))
    (by simp [Z, ODE.globalSolution_zero]) hApprox hExact

/-- **Local `C¹` calibration chart from a `C^{1,1}` frame** (repaired Appendix A of
`arXiv:2505.02790`): given a `C^{1,1}` frame `X : Fin m → (ℝ × E') → (ℝ × E')` on `ball 0 R₀`
normalized at `0` (`X 0 0 = (1, 0)` and `(X i 0).1 = 0` for `i ≠ 0`), there exist `r > 0`
(`ball 0 r ⊆ ball 0 R₀`), a `C¹` function `f`, a locally Lipschitz bounded vector field `Y`, and a
continuous covector field `Λtilde = df` on `ball 0 r` such that at every `x ∈ ball 0 r`,
`Y x = ∑ i, Λtilde x (X i x) • X i x` with `∑ i, (Λtilde x (X i x)) ^ 2 = 1`. -/
theorem exists_c1_calibration_chart
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {m : ℕ} (hm : 0 < m) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {X : Fin m → (ℝ × E') → (ℝ × E')}
    (hX_c11 : ∀ i, IsC11On (X i) (ball 0 R₀))
    (hX0 : X ⟨0, hm⟩ 0 = (1, 0))
    (hX_fst : ∀ i : Fin m, i ≠ ⟨0, hm⟩ → (X i 0).1 = 0) :
    ∃ (r : ℝ) (_ : 0 < r) (f : (ℝ × E') → ℝ) (Y : (ℝ × E') → (ℝ × E'))
      (Λtilde : (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ)),
      ball (0 : ℝ × E') r ⊆ ball 0 R₀ ∧
      ContDiffOn ℝ 1 f (ball 0 r) ∧
      LocallyLipschitzOn (ball 0 r) Y ∧
      (∃ M : ℝ, ∀ x ∈ ball (0 : ℝ × E') r, ‖Y x‖ ≤ M) ∧
      ContinuousOn Λtilde (ball 0 r) ∧
      (∀ x ∈ ball (0 : ℝ × E') r, HasFDerivAt f (Λtilde x) x) ∧
      (∀ x ∈ ball (0 : ℝ × E') r,
        ∃ h : Fin m → ℝ,
          (∑ i : Fin m, h i ^ 2 = 1) ∧
          Y x = ∑ i : Fin m, h i • X i x ∧
          (∀ i : Fin m, h i = Λtilde x (X i x))) := by
  let _ : MeasurableSpace (ℝ × E') := borel (ℝ × E')
  have _ : BorelSpace (ℝ × E') := ⟨rfl⟩
  let μ : Measure (ℝ × E') := Measure.addHaar
  let i₀ : Fin m := ⟨0, hm⟩
  -- Step 1: Compactly supported `C^{1,1}` cutoffs `Xhat i` and uniform bounds across `Fin m`.
  choose Xhat L₀_i L₁_i hXhat_cpt hXhat_c1 hXhat_lip hXhat_dlip hXhat_eq _ using
    fun i : Fin m ↦ exists_compactSupport_c11_eqOn_closedBall hR₀ (hX_c11 i)
  choose M₀_i hM₀_i using fun i : Fin m ↦
    (hXhat_cpt i).exists_bound_of_continuous (hXhat_c1 i).continuous
  choose M₁_i hM₁_i using fun i : Fin m ↦
    ((hXhat_cpt i).fderiv ℝ).exists_bound_of_continuous ((hXhat_c1 i).continuous_fderiv one_ne_zero)
  let M₀ : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ max (M₀_i i) 0)
  let M₁ : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ (fun i ↦ max (M₁_i i) 0)
  let L₀ : ℝ≥0 := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ L₀_i
  let L₁ : ℝ≥0 := Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ L₁_i
  have hM₀_nonneg : 0 ≤ M₀ := le_trans (le_max_right (M₀_i i₀) 0)
    (Finset.le_sup' (f := fun i ↦ max (M₀_i i) 0) (Finset.mem_univ i₀))
  have hM₁_nonneg : 0 ≤ M₁ := le_trans (le_max_right (M₁_i i₀) 0)
    (Finset.le_sup' (f := fun i ↦ max (M₁_i i) 0) (Finset.mem_univ i₀))
  have hXhat_M₀ : ∀ i q, ‖Xhat i q‖ ≤ M₀ := fun i q ↦
    (hM₀_i i q).trans ((le_max_left _ 0).trans
      (Finset.le_sup' (f := fun j ↦ max (M₀_i j) 0) (Finset.mem_univ i)))
  have hXhat_M₁ : ∀ i q, ‖fderiv ℝ (Xhat i) q‖ ≤ M₁ := fun i q ↦
    (hM₁_i i q).trans ((le_max_left _ 0).trans
      (Finset.le_sup' (f := fun j ↦ max (M₁_i j) 0) (Finset.mem_univ i)))
  have hXhat_L₀ : ∀ i, LipschitzWith L₀ (Xhat i) := fun i ↦
    (hXhat_lip i).weaken (Finset.le_sup' (f := L₀_i) (Finset.mem_univ i))
  have hXhat_L₁ : ∀ i, LipschitzWith L₁ (fderiv ℝ (Xhat i)) := fun i ↦
    (hXhat_dlip i).weaken (Finset.le_sup' (f := L₁_i) (Finset.mem_univ i))
  -- Step 2: Mollified smooth frames `X_k`.
  let X_k : ℕ → Fin m → (ℝ × E') → (ℝ × E') := fun k i ↦ mollify μ k (Xhat i)
  have hXk_smooth : ∀ k i, ContDiff ℝ ∞ (X_k k i) := fun k i ↦
    contDiff_mollify k (hXhat_c1 i).continuous.locallyIntegrable
  have hXk_M₀ : ∀ k i q, ‖X_k k i q‖ ≤ M₀ := fun k i q ↦ norm_mollify_le k (hXhat_M₀ i) q
  have hXk_M₁ : ∀ k i q, ‖fderiv ℝ (X_k k i) q‖ ≤ M₁ := fun k i q ↦ by
    rw [fderiv_mollify k (hXhat_cpt i) (hXhat_c1 i)]; exact norm_mollify_le k (hXhat_M₁ i) q
  have hXk_L₀ : ∀ k i, LipschitzWith L₀ (X_k k i) := fun k i ↦
    lipschitzWith_mollify k (hXhat_L₀ i)
  have hXk_L₁ : ∀ k i, LipschitzWith L₁ (fderiv ℝ (X_k k i)) := fun k i ↦
    lipschitzWith_fderiv_mollify k (hXhat_cpt i) (hXhat_c1 i) (hXhat_L₁ i)
  have hXk_unif : ∀ i, TendstoUniformly (fun k ↦ X_k k i) (Xhat i) atTop := fun i ↦
    tendstoUniformly_mollify (hXhat_L₀ i).uniformContinuous
  have hdXk_unif : ∀ i, TendstoUniformly (fun k ↦ fderiv ℝ (X_k k i)) (fderiv ℝ (Xhat i)) atTop :=
    fun i ↦
      tendstoUniformly_fderiv_mollify (hXhat_cpt i) (hXhat_c1 i) (hXhat_L₁ i).uniformContinuous
  -- Step 3: Phase-space cutoff `η` and cutoff Hamiltonian vector fields `V_k`, `V_lim`.
  let fstL : (ℝ × E') →L[ℝ] ℝ := fst ℝ ℝ E'
  have hfstL_norm : ‖fstL‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact norm_fst_le v
  let z₀ : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ) := (0, fstL)
  let δ₀ : ℝ := min (R₀ / 4) (1 / 4)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨η, hη_smooth, hη_range, hη_one, hη_cpt, hη_supp⟩ :=
    (isCompact_closedBall z₀ δ₀).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : δ₀ < 2 * δ₀))
  obtain ⟨Lη, hη_lip⟩ : ∃ Lη : ℝ≥0, LipschitzWith Lη η := by
    obtain ⟨Mη, hMη⟩ := (hη_cpt.fderiv ℝ).exists_bound_of_continuous
      ((hη_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).continuous_fderiv one_ne_zero)
    refine ⟨⟨max Mη 0, le_max_right _ _⟩,
      lipschitzWith_of_nnNorm_fderiv_le (hη_smooth.of_le (by norm_num)).differentiable_one
        fun z ↦ ?_⟩
    exact_mod_cast (hMη z).trans (le_max_left Mη 0)
  have hz_ball_p : ∀ z ∈ ball z₀ (2 * δ₀), ‖z.2‖ ≤ 2 := fun z hz ↦ by
    have hp : ‖z.2 - fstL‖ ≤ 2 * δ₀ :=
      (norm_snd_le (z - z₀)).trans (by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hz).le)
    have h2δ : 2 * δ₀ ≤ 1 := by have : δ₀ ≤ 1 / 4 := min_le_right _ _; linarith
    calc ‖z.2‖ = ‖(z.2 - fstL) + fstL‖ := by abel_nf
      _ ≤ ‖z.2 - fstL‖ + ‖fstL‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  let V_k := fun k z ↦ η z • hamVF (X_k k) z
  let V_lim := fun z ↦ η z • hamVF Xhat z
  let M_H : ℝ := (m : ℝ) * max (2 * M₀ ^ 2) (4 * M₀ * M₁)
  let L_H : ℝ := (m : ℝ) * max ((M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ))
    ((M₀ + 2 * (L₀ : ℝ)) * (2 * M₁) + 2 * M₀ * (M₁ + 2 * (L₁ : ℝ)))
  let K_V : ℝ≥0 := ⟨(Lη : ℝ) * M_H + L_H, by positivity⟩
  have hVk_props : ∀ k, (∀ z, ‖V_k k z‖ ≤ M_H) ∧ LipschitzWith K_V (V_k k) := fun k ↦
    cutoff_hamVF_bound_and_lip hM₀_nonneg hM₁_nonneg hη_range hη_lip hη_supp hz_ball_p
      (hXk_M₀ k) (hXk_M₁ k) (hXk_L₀ k) (hXk_L₁ k)
  have hVlim_props : (∀ z, ‖V_lim z‖ ≤ M_H) ∧ LipschitzWith K_V V_lim :=
    cutoff_hamVF_bound_and_lip hM₀_nonneg hM₁_nonneg hη_range hη_lip hη_supp hz_ball_p
      hXhat_M₀ hXhat_M₁ hXhat_L₀ hXhat_L₁
  have hVk_unif : TendstoUniformly V_k V_lim atTop :=
    tendstoUniformly_cutoff_hamVF hM₀_nonneg hM₁_nonneg hη_range hη_supp hz_ball_p
      hXk_M₀ hXhat_M₀ hXk_M₁ hXk_unif hdXk_unif
  -- Step 4: Initial covector normalization `c_k`, `c_lim`.
  let s_k : ℕ → E' → ℝ := fun k x' ↦ ∑ i : Fin m, (X_k k i (0, x')).1 ^ 2
  let s_lim : E' → ℝ := fun x' ↦ ∑ i : Fin m, (Xhat i (0, x')).1 ^ 2
  have hs_lim0 : s_lim 0 = 1 := by
    have h0eq : ∀ i, Xhat i (0, (0 : E')) = X i 0 := fun i ↦
      hXhat_eq i 0 (mem_closedBall_self (by linarith))
    simp only [s_lim, h0eq]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hX0]
    · intro i _ hi; rw [hX_fst i hi, zero_pow two_ne_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let L_s_nn : ℝ≥0 := ⟨2 * (m : ℝ) * M₀ * (L₀ : ℝ), by positivity⟩
  have hs_lip : ∀ k, LipschitzWith L_s_nn (s_k k) := fun k ↦
    lipschitzWith_sum_fst_sq hM₀_nonneg (hXk_M₀ k) (hXk_L₀ k)
  have hs_lim_lip : LipschitzWith L_s_nn s_lim :=
    lipschitzWith_sum_fst_sq hM₀_nonneg hXhat_M₀ hXhat_L₀
  have hs_unif : TendstoUniformly s_k s_lim atTop :=
    tendstoUniformly_sum_fst_sq hM₀_nonneg hXk_M₀ hXhat_M₀ hXk_unif
  let L_s : ℝ := (L_s_nn : ℝ)
  let r_s : ℝ := min (δ₀ / 4) (1 / (4 * (L_s + 1)))
  have hr_s_pos : 0 < r_s := lt_min (by positivity) (by positivity)
  have hs_lim_ge : ∀ x' ∈ closedBall (0 : E') r_s, 1 / 2 ≤ s_lim x' := fun x' hx' ↦ by
    have hdist : |s_lim x' - s_lim 0| ≤ L_s * ‖x'‖ := by
      simpa only [Real.dist_eq, dist_zero_right] using hs_lim_lip.dist_le_mul x' 0
    have hprod : L_s * ‖x'‖ ≤ 1 / 4 := by
      have hL1 : L_s + 1 ≠ 0 := by positivity
      calc L_s * ‖x'‖ ≤ (L_s + 1) * (1 / (4 * (L_s + 1))) :=
            mul_le_mul (by linarith) ((mem_closedBall_zero_iff.mp hx').trans (min_le_right _ _))
              (norm_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp
    rw [hs_lim0] at hdist; linarith [(abs_le.mp hdist).1]
  obtain ⟨k_s, hk_s⟩ : ∃ k_s, ∀ k ≥ k_s, ∀ x' ∈ closedBall (0 : E') r_s, 1 / 4 ≤ s_k k x' := by
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [(Metric.tendstoUniformly_iff.mp hs_unif) (1 / 4) (by norm_num)] with k hk x' hx'
    have h2 : |s_lim x' - s_k k x'| < 1 / 4 := by simpa only [Real.dist_eq] using hk x'
    linarith [hs_lim_ge x' hx', (abs_lt.mp h2).2]
  let c_k : ℕ → E' → ℝ := fun k x' ↦ (Real.sqrt (s_k k x'))⁻¹
  let c_lim : E' → ℝ := fun x' ↦ (Real.sqrt (s_lim x'))⁻¹
  let L_c : ℝ := 4 * L_s
  have hc_k_lip : ∀ k ≥ k_s, ∀ x₁' ∈ closedBall (0 : E') r_s, ∀ x₂' ∈ closedBall (0 : E') r_s,
      |c_k k x₁' - c_k k x₂'| ≤ L_c * dist x₁' x₂' := fun k hk x₁' hx₁' x₂' hx₂' ↦
    (abs_inv_sqrt_sub_le (hk_s k hk x₁' hx₁') (hk_s k hk x₂' hx₂')).trans <| by
      have hlip : |s_k k x₁' - s_k k x₂'| ≤ L_s * dist x₁' x₂' := by
        simpa only [Real.dist_eq] using (hs_lip k).dist_le_mul x₁' x₂'
      dsimp only [L_c]; linarith
  have hc_unif : TendstoUniformlyOn c_k c_lim atTop (closedBall (0 : E') r_s) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Filter.eventually_ge_atTop k_s,
      (Metric.tendstoUniformly_iff.mp hs_unif) (ε / 4) (by linarith)] with k hk hsk x' hx'
    rw [dist_comm, Real.dist_eq]
    calc |c_k k x' - c_lim x'| ≤ 4 * |s_k k x' - s_lim x'| :=
          abs_inv_sqrt_sub_le (hk_s k hk x' hx') (by linarith [hs_lim_ge x' hx'])
      _ < 4 * (ε / 4) := by gcongr; simpa only [Real.dist_eq, abs_sub_comm] using hsk x'
      _ = ε := by ring
  -- Step 5: Choose uniform scale `(k₁, σ₀)` and pass to the `C¹` limit chart.
  have hhamVF_z0 : (V_lim z₀).1 = (1, (0 : E')) := by
    have hη1 : η z₀ = 1 := interior_subset (hη_one (mem_closedBall_self hδ₀_pos.le))
    have h0eq : ∀ i, Xhat i 0 = X i 0 := fun i ↦ hXhat_eq i 0 (mem_closedBall_self (by linarith))
    simp only [V_lim, hη1, one_smul, hamVF_apply, z₀, h0eq]
    rw [Finset.sum_eq_single i₀]
    · simp [fstL, i₀, hX0]
    · intro i _ hi; simp [fstL, hX_fst i hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let ρ_t : ℝ := min (δ₀ / 2) (1 / (8 * ((K_V : ℝ) + 1)))
  have hρ_t_pos : 0 < ρ_t := lt_min (by positivity) (by positivity)
  obtain ⟨k₁, hk₁_s, hk₁_V, hk₁_c⟩ :
      ∃ k₁ : ℕ, k_s ≤ k₁ ∧ (∀ k ≥ k₁, ‖V_k k z₀ - V_lim z₀‖ ≤ 1 / 8) ∧
        (∀ k ≥ k₁, |c_k k 0 - 1| ≤ ρ_t / 4) := by
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (show ∀ᶠ k in atTop, ‖V_k k z₀ - V_lim z₀‖ ≤ 1 / 8
      from by
        filter_upwards [(Metric.tendstoUniformly_iff.mp hVk_unif) (1 / 8) (by norm_num)] with k hk
        simpa only [dist_eq_norm, norm_sub_rev] using (hk z₀).le)
    obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (show ∀ᶠ k in atTop, |c_k k 0 - 1| ≤ ρ_t / 4
      from by
        filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hc_unif) (ρ_t / 4) (by positivity)]
          with k hk
        have hc0 : c_lim 0 = 1 := by simp [c_lim, hs_lim0]
        simpa only [hc0, Real.dist_eq, abs_sub_comm] using
          (hk 0 (mem_closedBall_self hr_s_pos.le)).le)
    exact ⟨max k_s (max a b), le_max_left _ _,
      fun k hk ↦ ha k ((le_max_left a b).trans ((le_max_right k_s _).trans hk)),
      fun k hk ↦ hb k ((le_max_right a b).trans ((le_max_right k_s _).trans hk))⟩
  let A_lip : ℝ := (K_V : ℝ) * max 1 L_c * Real.exp ((K_V : ℝ) * r_s)
  let σ₀ : ℝ := min (min r_s (ρ_t / (4 * (L_c + 1))))
    (min (ρ_t / (2 * (M_H + 1))) (1 / (4 * (A_lip + 1))))
  have hσ₀_pos : 0 < σ₀ := lt_min (lt_min hr_s_pos (by positivity))
    (lt_min (by positivity) (by positivity))
  have hσ₀_rs : σ₀ ≤ r_s := (min_le_left _ _).trans (min_le_left _ _)
  have hσ₀_R₀ : σ₀ ≤ R₀ / 2 := hσ₀_rs.trans ((min_le_left _ _).trans (by
    have : δ₀ ≤ R₀ / 4 := min_le_left _ _; linarith))
  let Z_n : ℕ → (ℝ × E') → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) := fun n u ↦
    ODE.globalSolution (V_k (n + k₁)) (hVk_props (n + k₁)).2 ((0, u.2), c_k (n + k₁) u.2 • fstL) u.1
  let Z_lim : (ℝ × E') → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) := fun u ↦
    ODE.globalSolution V_lim hVlim_props.2 ((0, u.2), c_lim u.2 • fstL) u.1
  have hZn_ball : ∀ n, ∀ u ∈ closedBall (0 : ℝ × E') σ₀, Z_n n u ∈ ball z₀ ρ_t := by
    intro n u hu
    have hk : n + k₁ ≥ k₁ := Nat.le_add_left k₁ n
    have hu_norm : ‖u‖ ≤ σ₀ := mem_closedBall_zero_iff.mp hu
    have hx'_rs : u.2 ∈ closedBall (0 : E') r_s :=
      mem_closedBall_zero_iff.mpr ((norm_snd_le u).trans (hu_norm.trans hσ₀_rs))
    have hinit : dist ((0, u.2), c_k (n + k₁) u.2 • fstL) z₀ ≤ ρ_t / 2 := by
      rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
      refine max_le ?_ ?_
      · rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        calc ‖u.2‖ ≤ ρ_t / (4 * (L_c + 1)) :=
              (norm_snd_le u).trans (hu_norm.trans ((min_le_left _ _).trans (min_le_right _ _)))
          _ ≤ ρ_t / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : 0 ≤ L_c := by positivity
              nlinarith
      · dsimp only [z₀]
        have hsub : c_k (n + k₁) u.2 • fstL - fstL = (c_k (n + k₁) u.2 - 1) • fstL := by
          rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have hcdiff : |c_k (n + k₁) u.2 - 1| ≤ ρ_t / 2 := by
          have htri : |c_k (n + k₁) u.2 - 1| ≤
              |c_k (n + k₁) u.2 - c_k (n + k₁) 0| + |c_k (n + k₁) 0 - 1| := by
            simpa only [sub_add_sub_cancel] using
              abs_add_le (c_k (n + k₁) u.2 - c_k (n + k₁) 0) (c_k (n + k₁) 0 - 1)
          have hlip_u : |c_k (n + k₁) u.2 - c_k (n + k₁) 0| ≤ ρ_t / 4 := by
            have hL1 : L_c + 1 ≠ 0 := by positivity
            calc |c_k (n + k₁) u.2 - c_k (n + k₁) 0| ≤ L_c * ‖u.2‖ := by
                  simpa only [dist_zero_right] using hc_k_lip (n + k₁) (hk₁_s.trans hk) u.2 hx'_rs
                    0 (mem_closedBall_self hr_s_pos.le)
              _ ≤ (L_c + 1) * (ρ_t / (4 * (L_c + 1))) :=
                  mul_le_mul (by linarith) ((norm_snd_le u).trans
                    (hu_norm.trans ((min_le_left _ _).trans (min_le_right _ _))))
                    (norm_nonneg _) (by positivity)
              _ = ρ_t / 4 := by field_simp
          linarith [hk₁_c (n + k₁) hk]
        exact (mul_le_mul hcdiff hfstL_norm (norm_nonneg _) (by positivity)).trans (by linarith)
    have hmove : dist (Z_n n u) ((0, u.2), c_k (n + k₁) u.2 • fstL) < ρ_t / 2 := by
      have h0 := ODE.globalSolution_zero (V_k (n + k₁)) (hVk_props (n + k₁)).2
        ((0, u.2), c_k (n + k₁) u.2 • fstL)
      have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ODE.globalSolution (V_k (n + k₁)) (hVk_props (n + k₁)).2
          ((0, u.2), c_k (n + k₁) u.2 • fstL))
        (f' := fun s ↦ V_k (n + k₁) (ODE.globalSolution (V_k (n + k₁)) (hVk_props (n + k₁)).2
          ((0, u.2), c_k (n + k₁) u.2 • fstL) s))
        (C := M_H) (fun s _ ↦ (ODE.hasDerivAt_globalSolution _ _ _ s).hasDerivWithinAt)
        (fun s _ ↦ (hVk_props (n + k₁)).1 _) (mem_univ 0) (mem_univ u.1)
      rw [h0, sub_zero, Real.norm_eq_abs] at hmv
      have ht_le : |u.1| ≤ ρ_t / (2 * (M_H + 1)) := by
        have hfu : |u.1| ≤ σ₀ := by rw [← Real.norm_eq_abs]; exact (norm_fst_le u).trans hu_norm
        exact hfu.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hM1 : M_H + 1 ≠ 0 := by positivity
      rw [dist_eq_norm]
      calc ‖Z_n n u - ((0, u.2), c_k (n + k₁) u.2 • fstL)‖ ≤ M_H * |u.1| := hmv
        _ < (M_H + 1) * (ρ_t / (2 * (M_H + 1))) := by
            have : M_H * |u.1| ≤ M_H * (ρ_t / (2 * (M_H + 1))) :=
              mul_le_mul_of_nonneg_left ht_le (by positivity)
            have : 0 < ρ_t / (2 * (M_H + 1)) := by positivity
            nlinarith
        _ = ρ_t / 2 := by field_simp
    rw [mem_ball]
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hZn_eta : ∀ n, ∀ u ∈ closedBall (0 : ℝ × E') σ₀, η (Z_n n u) = 1 := fun n u hu ↦
    interior_subset (hη_one (ball_subset_closedBall
      (ball_subset_ball ((min_le_left _ _).trans (by linarith)) (hZn_ball n u hu))))
  have hZn_approx_lip : ∀ n,
      ApproximatesLinearOn (fun u ↦ (Z_n n u).1)
        ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ₀) (1 / 2) ∧
      ∀ u ∈ ball (0 : ℝ × E') σ₀, ∀ v ∈ ball (0 : ℝ × E') σ₀,
        dist (Z_n n u) (Z_n n v) ≤ (M_H + max 1 L_c * Real.exp ((K_V : ℝ) * r_s)) * dist u v :=
    fun n ↦ approx_and_lip_of_hamFlow (hVk_props (n + k₁)).1 (hVk_props (n + k₁)).2 hσ₀_pos
      hσ₀_rs (by positivity) (hc_k_lip (n + k₁) (hk₁_s.trans (Nat.le_add_left k₁ n)))
      (by
        rw [← hhamVF_z0]
        exact (norm_fst_le (V_k (n + k₁) z₀ - V_lim z₀)).trans
          (hk₁_V (n + k₁) (Nat.le_add_left k₁ n)))
      (by
        have hK1 : (K_V : ℝ) + 1 ≠ 0 := by positivity
        calc (K_V : ℝ) * ρ_t ≤ ((K_V : ℝ) + 1) * (1 / (8 * ((K_V : ℝ) + 1))) :=
              mul_le_mul (by linarith) (min_le_right _ _) hρ_t_pos.le (by positivity)
          _ = 1 / 8 := by field_simp)
      (by
        have hA1 : A_lip + 1 ≠ 0 := by positivity
        calc A_lip * σ₀ ≤ (A_lip + 1) * (1 / (4 * (A_lip + 1))) :=
              mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _)) hσ₀_pos.le
                (by positivity)
          _ = 1 / 4 := by field_simp)
      (hZn_ball n)
  have hZ_unif : TendstoUniformlyOn Z_n Z_lim atTop (closedBall (0 : ℝ × E') σ₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let E_gron : ℝ := Real.exp (((K_V : ℝ) + 1) * σ₀)
    have hE_pos : 0 < E_gron := Real.exp_pos _
    have hδ_ev := (tendsto_add_atTop_nat k₁).eventually
      ((Metric.tendstoUniformlyOn_iff.mp hc_unif) (ε / (2 * E_gron)) (by positivity))
    have hV_ev := (tendsto_add_atTop_nat k₁).eventually
      ((Metric.tendstoUniformly_iff.mp hVk_unif) (ε / (2 * E_gron)) (by positivity))
    filter_upwards [hδ_ev, hV_ev] with n hn_c hn_V u hu
    rw [dist_comm]
    have hu_norm : ‖u‖ ≤ σ₀ := mem_closedBall_zero_iff.mp hu
    have ht_le : |u.1| ≤ σ₀ := by rw [← Real.norm_eq_abs]; exact (norm_fst_le u).trans hu_norm
    have hx'_rs : u.2 ∈ closedBall (0 : E') r_s :=
      mem_closedBall_zero_iff.mpr ((norm_snd_le u).trans (hu_norm.trans hσ₀_rs))
    have hinit : dist (((0 : ℝ), u.2), c_k (n + k₁) u.2 • fstL)
        (((0 : ℝ), u.2), c_lim u.2 • fstL) ≤ ε / (2 * E_gron) := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      have hc_le : |c_k (n + k₁) u.2 - c_lim u.2| ≤ ε / (2 * E_gron) := by
        simpa only [Real.dist_eq, abs_sub_comm] using (hn_c u.2 hx'_rs).le
      exact (mul_le_mul hc_le hfstL_norm (norm_nonneg _) (by positivity)).trans (by linarith)
    have hgron := dist_globalSolution_approx_le (hVk_props (n + k₁)).2
      (hVlim_props.2.weaken (le_add_of_nonneg_right zero_le_one : K_V ≤ K_V + 1))
      (fun z ↦ by rw [dist_comm]; exact (hn_V z).le)
      (((0 : ℝ), u.2), c_k (n + k₁) u.2 • fstL) (((0 : ℝ), u.2), c_lim u.2 • fstL) u.1
    rw [congrFun (ODE.globalSolution_congr V_lim _ hVlim_props.2 _) u.1] at hgron
    have hK_ne : ((K_V + 1 : ℝ≥0) : ℝ) ≠ 0 := by positivity
    refine hgron.trans_lt ?_
    rw [gronwallBound_of_K_ne_0 hK_ne]
    dsimp only
    have hexp_le : Real.exp (((K_V + 1 : ℝ≥0) : ℝ) * |u.1|) ≤ E_gron :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le (by positivity))
    have ht1 : dist (((0 : ℝ), u.2), c_k (n + k₁) u.2 • fstL)
        (((0 : ℝ), u.2), c_lim u.2 • fstL) *
        Real.exp (((K_V + 1 : ℝ≥0) : ℝ) * |u.1|) ≤ ε / 2 := by
      calc dist (((0 : ℝ), u.2), c_k (n + k₁) u.2 • fstL)
            (((0 : ℝ), u.2), c_lim u.2 • fstL) *
            Real.exp (((K_V + 1 : ℝ≥0) : ℝ) * |u.1|)
          ≤ (ε / (2 * E_gron)) * E_gron :=
            mul_le_mul hinit hexp_le (Real.exp_pos _).le (by positivity)
        _ = (ε / 2) * (E_gron / E_gron) := by ring
        _ = ε / 2 := by rw [div_self hE_pos.ne', mul_one]
    have ht2 : ε / (2 * E_gron) / ((K_V + 1 : ℝ≥0) : ℝ) *
        (Real.exp (((K_V + 1 : ℝ≥0) : ℝ) * |u.1|) - 1) < ε / 2 := by
      have h1 : Real.exp (((K_V + 1 : ℝ≥0) : ℝ) * |u.1|) - 1 < E_gron := by linarith
      have h2 : ε / (2 * E_gron) / ((K_V + 1 : ℝ≥0) : ℝ) ≤ ε / (2 * E_gron) :=
        div_le_self (by positivity) (by simp : (1 : ℝ) ≤ ((K_V + 1 : ℝ≥0) : ℝ))
      have h3 : 0 ≤ Real.exp (((K_V + 1 : ℝ≥0) : ℝ) * |u.1|) - 1 := by
        linarith [Real.one_le_exp (mul_nonneg (by positivity : (0 : ℝ) ≤ (K_V + 1 : ℝ≥0))
          (abs_nonneg u.1))]
      exact ((mul_le_mul_of_nonneg_right h2 h3).trans_lt
        (mul_lt_mul_of_pos_left h1 (by positivity))).trans_eq (by field_simp)
    exact (add_lt_add_of_le_of_lt ht1 ht2).trans_eq (add_halves ε)
  have hΛ_bdd : ∀ u ∈ closedBall (0 : ℝ × E') σ₀, ‖(Z_lim u).2‖ ≤ 2 := fun u hu ↦ by
    have hdist : dist (Z_lim u) z₀ ≤ ρ_t :=
      le_of_tendsto ((hZ_unif.tendsto_at hu).dist tendsto_const_nhds)
        (Filter.Eventually.of_forall fun n ↦ (mem_ball.mp (hZn_ball n u hu)).le)
    have hp : ‖(Z_lim u).2 - fstL‖ ≤ 1 := by
      have hδ4 : δ₀ ≤ 1 / 4 := min_le_right _ _
      calc ‖(Z_lim u).2 - fstL‖
          ≤ ‖Z_lim u - z₀‖ := norm_snd_le (Z_lim u - z₀)
        _ ≤ ρ_t := by simpa only [dist_eq_norm] using hdist
        _ ≤ δ₀ / 2 := min_le_left _ _
        _ ≤ 1 := by linarith
    calc ‖(Z_lim u).2‖ = ‖((Z_lim u).2 - fstL) + fstL‖ := by abel_nf
      _ ≤ ‖(Z_lim u).2 - fstL‖ + ‖fstL‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hZn_ode_chart : ∀ n,
      (∀ u ∈ ball (0 : ℝ × E') σ₀,
        subRiemannianHamiltonian (X_k (n + k₁)) (Z_n n u).1 (Z_n n u).2 = 1 / 2) ∧
      (∀ x ∈ ball (0 : ℝ × E') (σ₀ / 4),
        let en := (hZn_approx_lip n).1.toOpenPartialHomeomorph (fun u ↦ (Z_n n u).1) (ball 0 σ₀)
          hc_half_lt_refl_nnnorm_inv isOpen_ball
        HasFDerivAt (fun y ↦ (en.symm y).1) (Z_n n (en.symm x)).2 x) := fun n ↦ by
    have hs_pos : ∀ x' ∈ closedBall (0 : E') r_s, 0 < s_k (n + k₁) x' := fun x' hx' ↦ by
      linarith [hk_s (n + k₁) (hk₁_s.trans (Nat.le_add_left k₁ n)) x' hx']
    have hres := smooth_hamFlow_ode_and_chart (hXk_smooth (n + k₁)) hη_smooth
      (hVk_props (n + k₁)).2 hσ₀_pos hσ₀_rs hs_pos (hZn_eta n)
    exact ⟨hres.1, hres.2 (hZn_approx_lip n).1⟩
  have hXk_shift : ∀ i, TendstoUniformly (fun k ↦ X_k (k + k₁) i) (Xhat i) atTop := fun i ↦
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      (tendsto_add_atTop_nat k₁).eventually (Metric.tendstoUniformly_iff.mp (hXk_unif i) ε hε)
  exact c1_calibration_chart_of_approx_flows hσ₀_pos hσ₀_R₀ hM₀_nonneg (by positivity)
    hXhat_eq hXhat_M₀ hXhat_L₀ hXk_shift
    hZ_unif (fun n ↦ (hZn_approx_lip n).2) (fun n ↦ (hZn_approx_lip n).1)
    (fun n ↦ by simp [Z_n, ODE.globalSolution_zero])
    (by simp [Z_lim, ODE.globalSolution_zero]) hΛ_bdd
    (fun n ↦ (hZn_ode_chart n).1) (fun n ↦ (hZn_ode_chart n).2)

end MainTheorem

end Papers.arxiv_2505_02790
