module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaokai Chang, Junfeng Yang, Jianchao Bai,
   Jianxiong Cao, "A primal-dual splitting algorithm with convex combination and larger step
   sizes for composite monotone inclusion problems", arXiv:2510.00437,
   https://arxiv.org/abs/2510.00437. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00437.Convergence

import PaperLib.Analysis.FormalizedPaper.XuRecurrence

/-!
# Section 5.1: Limiting Case Under Uniform Monotonicity of $A$

Formalizes Section 5.1 (Theorem 5.1, `th:limit-case`) of Chang–Yang–Bai–Cao (`arXiv:2510.00437`)
under standard Lean axioms, using the canonical `VariationalAnalysis.{IsIncreasingModulus,
IsMonotoneWithModulus}` carriers (which generalize the paper's strictly increasing modulus
assumption $\phi(0) = 0$, $\phi$ strictly increasing on $[0, \infty)$):
- Strong convergence of $v_n \to v^\star \in \mathrm{zer}(A + K^* B K)$ and weak convergence of
  $\mathbf{z}_n \rightharpoonup \mathbf{z}^\star \in \mathrm{Fix}\,T_P$ when
  $\theta, \eta \in (0, 2)$ and $\tau\sigma \|K\|^2 = (2 - \theta)(2 - \eta)$.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2510_00437

section LimitingCase

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Explicit formula for the inverse of the diagonal metric operator
$P = \mathrm{Diag}(\theta I_{\mathcal{H}}, \eta\gamma I_{\mathcal{G}})$. -/
private lemma metricInv_diagP_apply {θ η γ : ℝ} (hθ : 0 < θ) (hη : 0 < η) (hγ : 0 < γ)
    (w : WithLp 2 (H × G)) :
    MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ) w =
      WithLp.toLp 2 (θ⁻¹ • w.ofLp.1, (η * γ)⁻¹ • w.ofLp.2) := by
  set u : WithLp 2 (H × G) := WithLp.toLp 2 (θ⁻¹ • w.ofLp.1, (η * γ)⁻¹ • w.ofLp.2)
  have hPu : diagP θ η γ u = w := by
    apply WithLp.ofLp_injective
    rw [diagP_apply]
    ext
    · exact smul_inv_smul₀ hθ.ne' w.ofLp.1
    · exact smul_inv_smul₀ (mul_pos hη hγ).ne' w.ofLp.2
  calc MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ) w
      = MonotoneOperator.metricInv (isMetricOperator_diagP (H := H) (G := G) hθ hη hγ)
          (diagP θ η γ u) := by
        rw [hPu]
    _ = u := MonotoneOperator.metricInv_apply_metric (isMetricOperator_diagP hθ hη hγ) u

/-- **Theorem 5.1 (`th:limit-case`)**: let $P = \mathrm{Diag}(\theta I_{\mathcal{H}},
\eta\gamma I_{\mathcal{G}})$ with $\gamma = \tau\sigma$, $\theta, \eta \in (0, 2)$, and
$\gamma \|K\|^2 = (2 - \theta)(2 - \eta)$. Assume $A$ is maximally monotone and monotone with
increasing modulus $\phi$ (`VariationalAnalysis.IsIncreasingModulus`), $B$ is maximally monotone,
$\mathrm{Fix}\,T_P \ne \varnothing$, and $\mathbf{z}_{n+1} = T_P(\mathbf{z}_n)$ from any
$\mathbf{z}_0 \in \mathcal{H} \times \mathcal{G}$. Then there exists
$\mathbf{z}^\star \in \mathrm{Fix}\,T_P$ such that:
- $v^\star \in \mathrm{zer}(A + K^* B K)$;
- (a) $v_n \to v^\star$ strongly in $\mathcal{H}$;
- (b) $\mathbf{z}_n \rightharpoonup \mathbf{z}^\star$ weakly in $\mathcal{H} \times \mathcal{G}$.
-/
theorem theorem_limit_case_convergence {A : H → Set H} {B : G → Set G}
    {φ : ℝ → ℝ≥0∞} (hA : MonotoneOperator.IsMaximalMonotone A)
    (hφ : VariationalAnalysis.IsIncreasingModulus φ)
    (hA_unif : VariationalAnalysis.IsMonotoneWithModulus φ A)
    (hB : MonotoneOperator.IsMaximalMonotone B)
    (K : H →L[ℝ] G) {τ σ θ η : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    (hθ : θ ∈ Ioo (0 : ℝ) 2) (hη : η ∈ Ioo (0 : ℝ) 2)
    (hlim : (τ * σ) * ‖K‖ ^ 2 = (2 - θ) * (2 - η))
    (hFix : (Function.fixedPoints (pdsaOp A B K τ σ (diagP θ η (τ * σ)))).Nonempty)
    (z₀ : WithLp 2 (H × G)) :
    let P := diagP (H := H) (G := G) θ η (τ * σ)
    let z : ℕ → WithLp 2 (H × G) := fun n ↦ (pdsaOp A B K τ σ P)^[n] z₀
    ∃ zStar ∈ Function.fixedPoints (pdsaOp A B K τ σ P),
      zStar.ofLp.1 ∈ primalSolutions A B K ∧
      Tendsto (fun n ↦ (z n).ofLp.1) atTop (𝓝 zStar.ofLp.1) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (z n)) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) zStar)) := by
  intro P z
  set γ := τ * σ
  have hγ : 0 < γ := mul_pos hτ hσ
  have hP := isMetricOperator_diagP (H := H) (G := G) hθ.1 hη.1 hγ
  set M := MonotoneOperator.metricInv hP
  set Q := qOp K γ P M
  set T := pdsaOp A B K τ σ P
  obtain ⟨lM, uM, hM⟩ := exists_isMetricOperator_metricInv hP
  have hMadj : M.adjoint = M := adjoint_eq_self_of_isSymmetric hM.isSymmetric
  have hD_symm : (phiK K γ - P).toLinearMap.IsSymmetric := by
    intro a b
    have h1 := isSymmetric_phiK K γ a b
    have h2 := hP.isSymmetric a b
    simp only [ContinuousLinearMap.coe_coe, sub_apply, inner_sub_left, inner_sub_right] at h1 h2 ⊢
    linarith
  have hD_psd : ∀ w : WithLp 2 (H × G), 0 ≤ quadForm (phiK K γ - P) w :=
    quadForm_phiK_sub_diagP_nonneg hθ.2 hη.2 hγ hlim.le
  have hQ_eq : ∀ w : WithLp 2 (H × G), quadForm Q w = quadForm (phiK K γ - P) (M w) := by
    intro w
    simp only [quadForm_apply, Q, qOp_apply, hMadj]
    exact (hM.inner_symm w _).symm
  have hQ_psd : ∀ w : WithLp 2 (H × G), 0 ≤ quadForm Q w := fun w ↦ by
    rw [hQ_eq w]; exact hD_psd (M w)
  have hz_succ : ∀ n : ℕ, z (n + 1) = T (z n) := fun n ↦ Function.iterate_succ_apply' T n z₀
  have hFix' : (Function.fixedPoints T).Nonempty := hFix
  obtain ⟨p₀, hp₀⟩ := hFix
  have hp₀_eq : T p₀ = p₀ := hp₀
  have hp₀_x : pdsaX A K τ σ p₀ = p₀.ofLp.1 := pdsaX_eq_of_mem_fixedPoints K hP hp₀
  have hstep : ∀ n : ℕ,
      φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖ ≠ ⊤ ∧
      quadForm M (z (n + 1) - p₀) + quadForm Q (z (n + 1) - z n) +
          2 * τ * (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal ≤
        quadForm M (z n - p₀) := by
    intro n
    obtain ⟨hne, hineq⟩ :=
      pdsaOp_quadForm_le_of_uniformlyMonotone hA hA_unif hB K hτ hσ hP (z n) p₀
    rw [hp₀_x] at hne hineq
    have hneg : quadForm Q (z n - z (n + 1)) = quadForm Q (z (n + 1) - z n) := by
      rw [← quadForm_neg Q (z (n + 1) - z n), neg_sub]
    change quadForm M (T (z n) - T p₀) + quadForm Q ((z n - T (z n)) - (p₀ - T p₀)) +
        2 * τ * (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal ≤ quadForm M (z n - p₀) at hineq
    rw [hp₀_eq, sub_self, sub_zero, ← hz_succ n, hneg] at hineq
    exact ⟨hne, hineq⟩
  set d : ℕ → ℝ := fun n ↦ quadForm M (z n - p₀)
  have hd_nn : ∀ n : ℕ, 0 ≤ d n := fun n ↦ by
    dsimp only [d]; rw [quadForm_apply]; exact hM.inner_nonneg (z n - p₀)
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 := (hstep n).2
    have h2 : 0 ≤ quadForm Q (z (n + 1) - z n) := hQ_psd _
    have h3 : 0 ≤ 2 * τ * (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal :=
      mul_nonneg (mul_nonneg (by norm_num) hτ.le) ENNReal.toReal_nonneg
    dsimp only [d]; linarith
  have hd_conv : ∃ L : ℝ, Tendsto d atTop (𝓝 L) :=
    ⟨_, tendsto_atTop_ciInf hd_anti ⟨0, fun _ ⟨_, hn⟩ ↦ hn ▸ hd_nn _⟩⟩
  obtain ⟨L, hL⟩ := hd_conv
  have hd_diff : Tendsto (fun n ↦ d n - d (n + 1)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ d (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    simpa only [sub_self] using hL.sub hshift
  have hφ_lim : Tendsto (fun n ↦ (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal) atTop (𝓝 0) := by
    have h2τ : 0 < 2 * τ := by positivity
    have hmul : Tendsto (fun n ↦ 2 * τ * (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ mul_nonneg h2τ.le ENNReal.toReal_nonneg) (fun n ↦ ?_) hd_diff
      have h1 := (hstep n).2
      have h2 := hQ_psd (z (n + 1) - z n)
      dsimp only [d]; linarith
    have hinv := hmul.const_mul (2 * τ)⁻¹
    rw [mul_zero] at hinv
    exact hinv.congr fun n ↦ by rw [← mul_assoc, inv_mul_cancel₀ h2τ.ne', one_mul]
  have hQ_lim : Tendsto (fun n ↦ quadForm Q (z (n + 1) - z n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ hQ_psd _) (fun n ↦ ?_) hd_diff
    have h1 := (hstep n).2
    have h3 : 0 ≤ 2 * τ * (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal :=
      mul_nonneg (mul_nonneg (by norm_num) hτ.le) ENNReal.toReal_nonneg
    dsimp only [d]; linarith
  -- Strong convergence of x_n to p₀.ofLp.1
  have hx_lim : Tendsto (fun n ↦ pdsaX A K τ σ (z n)) atTop (𝓝 p₀.ofLp.1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨hφ_mod, hφ_mono⟩ := VariationalAnalysis.isIncreasingModulus_iff.mp hφ
    by_cases htop : φ ε = ⊤
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [dist_eq_norm]
      by_contra hge
      push Not at hge
      have htop_le : ⊤ ≤ φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖ := by
        rw [← htop]
        exact hφ_mono hε.le (norm_nonneg _) hge
      exact (hstep n).1 (top_le_iff.mp htop_le)
    · have hpos_real : 0 < (φ ε).toReal := ENNReal.toReal_pos (hφ_mod.2 ε hε).ne' htop
      rw [Metric.tendsto_atTop] at hφ_lim
      obtain ⟨N, hN⟩ := hφ_lim (φ ε).toReal hpos_real
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hlt : (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal < (φ ε).toReal := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1
        exact h1
      by_contra hge
      push Not at hge
      have hle_real : (φ ε).toReal ≤ (φ ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖).toReal :=
        ENNReal.toReal_mono (hstep n).1 (hφ_mono hε.le (norm_nonneg _) hge)
      linarith
  -- Strong convergence of v_n = (z n).ofLp.1 to p₀.ofLp.1
  have hv_lim : Tendsto (fun n ↦ (z n).ofLp.1) atTop (𝓝 p₀.ofLp.1) := by
    have hv_norm : Tendsto (fun n ↦ ‖(z n).ofLp.1 - p₀.ofLp.1‖) atTop (𝓝 0) := by
      set α : ℝ := 1 - |1 - θ|
      have hα_pos : 0 < α := sub_pos.mpr (abs_lt.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
      have hα_le : α ≤ 1 := sub_le_self 1 (abs_nonneg _)
      have hsum_div : Tendsto (fun n : ℕ ↦ ∑ _k ∈ Finset.range n, α) atTop atTop := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          tendsto_natCast_atTop_atTop.atTop_mul_const hα_pos
      have hζ_lim :
          Tendsto (fun n ↦ θ * ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖ / α) atTop (𝓝 0) := by
        have hx0 := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hx_lim)
        simpa [mul_zero, zero_div] using (hx0.const_mul θ).div_const α
      refine xu_tendsto_zero_of_eventually_div_tendsto
        (U := fun n ↦ ‖(z n).ofLp.1 - p₀.ofLp.1‖)
        (θ := fun _ ↦ α)
        (ζ := fun n ↦ θ * ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ hα_pos)
        (Eventually.of_forall fun _ ↦ hα_le)
        (Eventually.of_forall fun n ↦ ?_) hsum_div hζ_lim
      have hv_step : (z (n + 1)).ofLp.1 - p₀.ofLp.1 =
          (1 - θ) • ((z n).ofLp.1 - p₀.ofLp.1) + θ • (pdsaX A K τ σ (z n) - p₀.ofLp.1) := by
        have h1 : (z (n + 1)).ofLp.1 =
            (z n).ofLp.1 + θ • (pdsaX A K τ σ (z n) - (z n).ofLp.1) := by
          rw [hz_succ n]
          change (pdsaOp A B K τ σ (diagP θ η γ) (z n)).ofLp.1 = _
          rw [pdsaOp_def, diagP_apply]
          rfl
        rw [h1]
        module
      rw [show (1 - α) = |1 - θ| by dsimp only [α]; ring, hv_step]
      calc ‖(1 - θ) • ((z n).ofLp.1 - p₀.ofLp.1) + θ • (pdsaX A K τ σ (z n) - p₀.ofLp.1)‖
          ≤ ‖(1 - θ) • ((z n).ofLp.1 - p₀.ofLp.1)‖ + ‖θ • (pdsaX A K τ σ (z n) - p₀.ofLp.1)‖ :=
            norm_add_le _ _
        _ = |1 - θ| * ‖(z n).ofLp.1 - p₀.ofLp.1‖ + θ * ‖pdsaX A K τ σ (z n) - p₀.ofLp.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hθ.1]
    exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm)
  -- Strong convergence of (phiK - P)(M(z (n+1) - z n)) to 0
  have hDM_lim : Tendsto (fun n ↦ (phiK K γ - P) (M (z (n + 1) - z n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_lim : Tendsto (fun n ↦ ‖(phiK K γ - P) (M (z (n + 1) - z n))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hQ_lim.const_mul ‖phiK K γ - P‖)
      rw [hQ_eq]
      exact norm_apply_sq_le_opNorm_mul_quadForm hD_symm hD_psd (M (z (n + 1) - z n))
    have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  -- Extract second coordinate to show u_{n+1} - u_n → 0
  have hDM_snd : Tendsto (fun n ↦ ((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hDM_lim)
    have hsq : ‖((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.2‖ ^ 2 ≤
        ‖(phiK K γ - P) (M (z (n + 1) - z n))‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.2‖ ^ 2 ≤
        ‖((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.1‖ ^ 2 +
          ‖((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.2‖ ^ 2
      linarith [sq_nonneg ‖((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.1‖]
    nlinarith [norm_nonneg ((phiK K γ - P) (M (z (n + 1) - z n))).ofLp.2,
      norm_nonneg ((phiK K γ - P) (M (z (n + 1) - z n)))]
  have hDM_snd_eq : ∀ w : WithLp 2 (H × G),
      ((phiK K γ - P) (M w)).ofLp.2 =
        (γ / θ) • K w.ofLp.1 + ((2 - η) / η) • w.ofLp.2 := by
    intro w
    have hMw := metricInv_diagP_apply (H := H) (G := G) hθ.1 hη.1 hγ w
    change (phiK K γ (M w) - diagP θ η γ (M w)).ofLp.2 = _
    rw [phiK_apply, diagP_apply]
    change (γ • K (M w).ofLp.1 + (2 * γ) • (M w).ofLp.2) - (η * γ) • (M w).ofLp.2 = _
    rw [hMw]
    change (γ • K (θ⁻¹ • w.ofLp.1) + (2 * γ) • ((η * γ)⁻¹ • w.ofLp.2)) -
        (η * γ) • ((η * γ)⁻¹ • w.ofLp.2) = _
    rw [map_smul, smul_smul, smul_smul, smul_smul, add_sub_assoc, ← sub_smul]
    have h1 : γ * θ⁻¹ = γ / θ := (div_eq_mul_inv γ θ).symm
    have h2 : 2 * γ * (η * γ)⁻¹ - η * γ * (η * γ)⁻¹ = (2 - η) / η := by
      field_simp [hη.1.ne', hγ.ne']
    rw [h1, h2]
  have hv_diff : Tendsto (fun n ↦ (z (n + 1)).ofLp.1 - (z n).ofLp.1) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ (z (n + 1)).ofLp.1) atTop (𝓝 p₀.ofLp.1) :=
      (tendsto_add_atTop_iff_nat 1).mpr hv_lim
    simpa only [sub_self] using hshift.sub hv_lim
  have hu_diff : Tendsto (fun n ↦ (z (n + 1)).ofLp.2 - (z n).ofLp.2) atTop (𝓝 0) := by
    have hK_diff : Tendsto (fun n ↦ (γ / θ) • K ((z (n + 1)).ofLp.1 - (z n).ofLp.1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ K ((z (n + 1)).ofLp.1 - (z n).ofLp.1)) atTop (𝓝 (K 0)) :=
        K.continuous.continuousAt.tendsto.comp hv_diff
      rw [map_zero] at h1
      simpa only [smul_zero] using h1.const_smul (γ / θ)
    have hscaled : Tendsto (fun n ↦ ((2 - η) / η) • ((z (n + 1)).ofLp.2 - (z n).ofLp.2))
        atTop (𝓝 0) := by
      have hsub := hDM_snd.sub hK_diff
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      rw [hDM_snd_eq]
      change ((γ / θ) • K ((z (n + 1)).ofLp.1 - (z n).ofLp.1) +
          ((2 - η) / η) • ((z (n + 1)).ofLp.2 - (z n).ofLp.2)) -
        (γ / θ) • K ((z (n + 1)).ofLp.1 - (z n).ofLp.1) = _
      abel
    have hc_ne : (2 - η) / η ≠ 0 := div_ne_zero (sub_pos.mpr hη.2).ne' hη.1.ne'
    have hinv := hscaled.const_smul ((2 - η) / η)⁻¹
    rw [smul_zero] at hinv
    exact hinv.congr fun n ↦ inv_smul_smul₀ hc_ne _
  -- Strong convergence of z n - T (z n) to 0
  have hres : Tendsto (fun n ↦ z n - T (z n)) atTop (𝓝 0) := by
    have hstep_zero : Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖z (n + 1) - z n‖ ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ‖(z (n + 1)).ofLp.1 - (z n).ofLp.1‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hv_diff).pow 2
        have h2 : Tendsto (fun n ↦ ‖(z (n + 1)).ofLp.2 - (z n).ofLp.2‖ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hu_diff).pow 2
        simpa only [add_zero] using (h1.add h2).congr fun n ↦
          (WithLp.prod_norm_sq_eq_of_L2 (z (n + 1) - z n)).symm
      have hrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      rw [Real.sqrt_zero] at hrt
      exact hrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hneg := hstep_zero.neg
    rw [neg_zero] at hneg
    exact hneg.congr fun n ↦ by rw [hz_succ n, neg_sub]
  -- Apply Metric Browder demiclosedness and Metric Opial weak convergence
  have hlim_M : ∀ p ∈ Function.fixedPoints T,
      ∃ l : ℝ, Tendsto (fun n ↦ MonotoneOperator.metricNorm M (z n - p)) atTop (𝓝 l) := by
    intro p hp
    have hT_ne : ∀ w wBar : WithLp 2 (H × G),
        MonotoneOperator.metricNorm M (T w - T wBar) ≤ MonotoneOperator.metricNorm M (w - wBar) :=
      metricNorm_pdsaOp_sub_le hA hB K hτ hσ hP hD_psd
    have hanti : Antitone (fun n ↦ MonotoneOperator.metricNorm M (z n - p) ^ 2) :=
      antitone_nat_of_succ_le fun n ↦ by
        have hp_eq : T p = p := hp
        have h1 := hT_ne (z n) p
        rw [← hz_succ n, hp_eq] at h1
        exact pow_le_pow_left₀ (MonotoneOperator.metricNorm_nonneg M _) h1 2
    have hL := tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ sq_nonneg _⟩
    refine ⟨Real.sqrt (⨅ n, MonotoneOperator.metricNorm M (z n - p) ^ 2), ?_⟩
    exact ((Real.continuous_sqrt.tendsto _).comp hL).congr fun n ↦
      Real.sqrt_sq (MonotoneOperator.metricNorm_nonneg M _)
  have hdemi : MonotoneOperator.IsWeaklyDemiclosedAtZero T :=
    isWeaklyDemiclosedAtZero_pdsaOp hA hB K hτ hσ hP hD_psd
  have hcluster : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ (w : WithLp 2 (H × G)),
      Tendsto (fun k ↦ toWeakSpace ℝ (WithLp 2 (H × G)) (z (ψ k))) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (H × G)) w)) →
      w ∈ Function.fixedPoints T :=
    fun ψ hψ w hw ↦ hdemi (fun k ↦ z (ψ k)) w hw (hres.comp hψ.tendsto_atTop)
  obtain ⟨zStar, ⟨hzStar_fix, hzStar_weak⟩, _⟩ :=
    MonotoneOperator.opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub hM hFix' hlim_M hcluster
  have hzStar_fst_eq : zStar.ofLp.1 = p₀.ofLp.1 := by
    have hw1 : Tendsto (fun n ↦ toWeakSpace ℝ H (z n).ofLp.1) atTop
        (𝓝 (toWeakSpace ℝ H zStar.ofLp.1)) := tendsto_toWeakSpace_fst hzStar_weak
    refine ext_inner_left ℝ fun y ↦ ?_
    have hi1 : Tendsto (fun n ↦ ⟪y, (z n).ofLp.1⟫_ℝ) atTop (𝓝 ⟪y, zStar.ofLp.1⟫_ℝ) := by
      simpa only [innerSL_apply_apply] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw1) (innerSL ℝ y)
    have hi2 : Tendsto (fun n ↦ ⟪y, (z n).ofLp.1⟫_ℝ) atTop (𝓝 ⟪y, p₀.ofLp.1⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hv_lim
    exact tendsto_nhds_unique hi1 hi2
  refine ⟨zStar, hzStar_fix,
    mem_primalSolutions_of_mem_fixedPoints_pdsaOp hA hB K hτ hσ hP hzStar_fix,
    hzStar_fst_eq ▸ hv_lim, hzStar_weak⟩

end LimitingCase

end Papers.arxiv_2510_00437
