module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12513.Algorithms

/-!
# Local-Error-Bound Convergence of Safeguarded AALM

Formalizes trajectory-level superlinear and quadratic convergence of adaptive
$\gamma$-safeguarded Levenberg–Marquardt ($\gamma\mathrm{AALM}$) under a local error bound
and closed solution set $X^*$ from Matt Dallas, *Anderson Acceleration For Perturbed Newton
Methods* (`arXiv:2508.12513`) under standard Lean axioms, together with a 2D non-isolated
manifold joint witness.

## Main declarations

- `gammaAALMPowIter`, `gammaAALMPowIter_two_eq_gammaAALMIter`: power-$p$ adaptive
  $\gamma$-safeguarded Levenberg–Marquardt iteration with quadratic damping
  $\mu_k = \mu_0 \|f(x_k)\|^2$ and its $p = 2$ equivalence with `gammaAALMIter`.
- `gammaAALM_superlinear_convergence_under_localErrorBound`: local superlinear convergence of
  order $\mu \in (1, 2)$ for `gammaAALMIter f μ₀ 2 r x₀` under `IsLocalErrorBoundOn`.
- `gammaAALM_quadratic_preservation_under_localErrorBound`: local quadratic convergence
  preservation for power-$p$ safeguarding (`p ≥ 3`) under `IsLocalErrorBoundOn`.
- `manifold_gammaAALM_euclid2_witness`: concrete 2D non-isolated singular manifold witness
  jointly exercising both convergence theorems at an off-manifold initial point.

## Source correspondence

- Section 4.2 remark on nonisolated solution sets (`p ≥ μ + 1`) and Section 4.3
  Levenberg–Marquardt under local error bounds (`[KaYaFu04, Theorem 2.6]`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2508_12513

open Filter Topology FixedPoint PaperLib
open scoped Asymptotics InnerProductSpace

section LocalErrorBoundTrajectory

variable {n : ℕ}

/-- Power-$p$ adaptive $\gamma$-safeguarded Levenberg–Marquardt iterate sequence with quadratic
damping $\mu_k = \mu_0 \|f(x_k)\|^2$ and safeguarding step `gammaAApNMStepPow p r`. -/
@[expose] noncomputable def gammaAALMPowIter
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | 1 => x₀ + lmStepPaper f (μ₀ * ‖f x₀‖ ^ 2) x₀
  | k + 2 =>
      let xPrev := gammaAALMPowIter f μ₀ p r x₀ k
      let xCurr := gammaAALMPowIter f μ₀ p r x₀ (k + 1)
      let wPrev := lmStepPaper f (μ₀ * ‖f xPrev‖ ^ 2) xPrev
      let wCurr := lmStepPaper f (μ₀ * ‖f xCurr‖ ^ 2) xCurr
      gammaAApNMStepPow p r xCurr xPrev wCurr wPrev

@[simp]
theorem gammaAALMPowIter_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAALMPowIter f μ₀ p r x₀ 0 = x₀ := rfl

@[simp]
theorem gammaAALMPowIter_one (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAALMPowIter f μ₀ p r x₀ 1 = x₀ + lmStepPaper f (μ₀ * ‖f x₀‖ ^ 2) x₀ := rfl

theorem gammaAALMPowIter_succ_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ p r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gammaAALMPowIter f μ₀ p r x₀ (k + 2) =
      gammaAApNMStepPow p r
        (gammaAALMPowIter f μ₀ p r x₀ (k + 1))
        (gammaAALMPowIter f μ₀ p r x₀ k)
        (lmStepPaper f (μ₀ * ‖f (gammaAALMPowIter f μ₀ p r x₀ (k + 1))‖ ^ 2)
          (gammaAALMPowIter f μ₀ p r x₀ (k + 1)))
        (lmStepPaper f (μ₀ * ‖f (gammaAALMPowIter f μ₀ p r x₀ k)‖ ^ 2)
          (gammaAALMPowIter f μ₀ p r x₀ k)) := rfl

/-- At safeguarding exponent $p = 2$, `gammaAALMPowIter` coincides with `gammaAALMIter`. -/
theorem gammaAALMPowIter_two_eq_gammaAALMIter
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ₀ r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    gammaAALMPowIter f μ₀ 2 r x₀ = gammaAALMIter f μ₀ 2 r x₀ := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · simp only [Nat.zero_add, gammaAALMPowIter_one, gammaAALMIter_one, Real.rpow_two]
      · rw [gammaAALMPowIter_succ_succ, gammaAALMIter_succ_succ, ih k (by omega),
          ih (k + 1) (by omega)]
        simp only [gammaAApNMStepPow_eq_adaptiveGammaStepPow,
          gammaAApNMStep_eq_adaptiveGammaStep, adaptiveGammaStep_def, Real.rpow_two]

private lemma mul_rpow_le_of_le_inv {B M α ρ : ℝ} (hB : 0 < B) (hM : 0 < M) (hα : 0 < α)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ (M / B) ^ α⁻¹) : B * ρ ^ α ≤ M := by
  have h1 : ρ ^ α ≤ ((M / B) ^ α⁻¹) ^ α := Real.rpow_le_rpow hρ0.le hρ hα.le
  rw [Real.rpow_inv_rpow (div_nonneg hM.le hB.le) hα.ne'] at h1
  exact (mul_le_mul_of_nonneg_left h1 hB.le).trans_eq (mul_div_cancel₀ M hB.ne')

private lemma aalm_tail_dist_le {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {xLim : E}
    {δ : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hxLim : Tendsto x atTop (𝓝 xLim))
    (hstep : ∀ j : ℕ, ‖x (j + 1) - x j‖ ≤ K * δ j) (hδ0 : ∀ j : ℕ, 0 ≤ δ j)
    (hδ_half : ∀ j : ℕ, δ (j + 1) ≤ (1 / 2 : ℝ) * δ j) (k : ℕ) :
    ‖x (k + 1) - xLim‖ ≤ 2 * K * δ (k + 1) := by
  have hδ_shift : ∀ m : ℕ, δ (k + 1 + m) ≤ (1 / 2 : ℝ) ^ m * δ (k + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [← Nat.add_assoc]
        exact (hδ_half _).trans ((mul_le_mul_of_nonneg_left ihm (by norm_num)).trans_eq
          (by rw [pow_succ]; ring))
  have hsum : ∀ m : ℕ, ‖x (k + 1) - x (k + 1 + m)‖ ≤ 2 * K * δ (k + 1) := fun m ↦ by
    have htri : ‖x (k + 1) - x (k + 1 + m)‖ ≤
        ∑ i ∈ Finset.range m, ‖x (k + 1 + i + 1) - x (k + 1 + i)‖ := by
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [Finset.sum_range_succ, ← Nat.add_assoc]
          exact ((by congr 1; abel : ‖x (k + 1) - x (k + 1 + m + 1)‖ =
            ‖(x (k + 1) - x (k + 1 + m)) - (x (k + 1 + m + 1) - x (k + 1 + m))‖).trans_le
            (norm_sub_le _ _)).trans (by gcongr)
    have hgeom : (∑ i ∈ Finset.range m, ‖x (k + 1 + i + 1) - x (k + 1 + i)‖) ≤
        ∑ i ∈ Finset.range m, (K * δ (k + 1)) * (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i _ ↦
        (hstep _).trans <| (mul_le_mul_of_nonneg_left (hδ_shift i) hK).trans_eq (by ring)
    have hgs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n :=
      fun n ↦ by
        induction n with
        | zero => norm_num
        | succ n ihn => rw [Finset.sum_range_succ, ihn, pow_succ]; ring
    have hgeom_sum : (∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i) ≤ 2 := by
      rw [hgs m]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m by positivity]
    calc ‖x (k + 1) - x (k + 1 + m)‖
        ≤ (K * δ (k + 1)) * ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; exact htri.trans hgeom
      _ ≤ (K * δ (k + 1)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg hK (hδ0 (k + 1)))
      _ = 2 * K * δ (k + 1) := by ring
  have hshift : Tendsto (fun m ↦ x (k + 1 + m)) atTop (𝓝 xLim) :=
    ((tendsto_add_atTop_iff_nat (k + 1)).mpr hxLim).congr fun m ↦ congrArg x (Nat.add_comm m _)
  exact le_of_tendsto (by simpa only [dist_eq_norm] using
    (tendsto_const_nhds (x := x (k + 1))).dist hshift) (Eventually.of_forall hsum)

private lemma gammaAALMPow_localErrorBound_aux
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {R c μ₀ p r μ : ℝ} (hxStar : xStar ∈ XStar) (hclosed : IsClosed XStar)
    (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c)
    (hμ₀ : 0 < μ₀) (hr0 : 0 < r) (hr1 : r < 1)
    (hp2 : 2 ≤ p) (hμ1 : 1 < μ) (hμ2 : μ ≤ 2) (hμp : μ < p) :
    ∃ r₀ > 0, r₀ ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r₀,
      let x := gammaAALMPowIter f μ₀ p r x₀
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      ∃ xLim ∈ XStar ∩ Metric.ball xStar R,
        f xLim = 0 ∧
        Tendsto x atTop (𝓝 xLim) ∧
        (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ μ) ∧
        (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ μ) := by
  obtain ⟨C₂, hC₂, Kq, hKq, c_d, hc_d, r_δ, hr_δ, hStep⟩ :=
    Optimization.exists_lm_oneStep_bounds hxStar hXStar hR hf heb hμ₀
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hμ0 : 0 < μ := by linarith
  have h1mrp : 0 < 1 - r ^ p := sub_pos.mpr (Real.rpow_lt_one hr0.le hr1 hp0)
  let Q₀ : ℝ := Kq + 1
  have hQ₀ : 0 < Q₀ := by positivity
  let A₀ : ℝ := (C₂ / c_d) ^ p / (1 - r ^ p)
  have hA₀ : 0 < A₀ := by positivity
  let E : ℝ := (p - μ) * (μ - 1)
  have hE : 0 < E := mul_pos (by linarith) (by linarith)
  let B₁ : ℝ := 2 * Q₀
  let B₂ : ℝ := C₂ * Q₀ / c_d
  let B₃ : ℝ := A₀ * Q₀ ^ (p - μ) * (C₂ * Q₀ + 1)
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hB₃ : 0 < B₃ := by positivity
  let ρ : ℝ := min r_δ (min 1
    (min ((1 / B₁) ^ (μ - 1)⁻¹) (min ((r / B₂) ^ (μ - 1)⁻¹) ((1 / B₃) ^ E⁻¹))))
  have hρ : 0 < ρ := lt_min hr_δ (lt_min one_pos (lt_min
    (Real.rpow_pos_of_pos (by positivity) _)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))))
  have hρ_rδ : ρ ≤ r_δ := min_le_left _ _
  have hρ_1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Q₀ : Q₀ * ρ ^ (μ - 1) ≤ 1 / 2 := by
    have h1 := mul_rpow_le_of_le_inv hB₁ one_pos (by linarith) hρ
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp [B₁] at h1; linarith
  have hρ_ratio : B₂ * ρ ^ (μ - 1) ≤ r := mul_rpow_le_of_le_inv hB₂ hr0 (by linarith) hρ
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hρ_E : B₃ * ρ ^ E ≤ 1 := mul_rpow_le_of_le_inv hB₃ one_pos hE hρ
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  let r₀ : ℝ := min (ρ / 2) (R / (8 * (2 * (C₂ + 1) + 1)))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_R : r₀ ≤ R := (min_le_right _ _).trans (div_le_self hR.le (by nlinarith))
  let Q : ℝ := 2 * (C₂ + 1) * Q₀
  have hQ : 0 < Q := by positivity
  refine ⟨r₀, hr₀, hr₀_R, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  let x : ℕ → EuclideanSpace ℝ (Fin n) := gammaAALMPowIter f μ₀ p r x₀
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ z + lmStepPaper f (μ₀ * ‖f z‖ ^ 2) z
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ lmStepPaper f (μ₀ * ‖f (x k)‖ ^ 2) (x k)
  let δ : ℕ → ℝ := fun k ↦ Metric.infDist (x k) XStar
  have hδ0_lt : δ 0 < r₀ := (Metric.infDist_le_dist_of_mem hxStar).trans_lt (Metric.mem_ball.mp hx₀)
  have hδ_nn : ∀ k, 0 ≤ δ k := fun _ ↦ Metric.infDist_nonneg
  have hsq_le_rpow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ (2 : ℕ) ≤ t ^ μ := fun t ht0 ht1 ↦ by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · rw [zero_pow two_ne_zero, Real.zero_rpow hμ0.ne']
    · rw [← Real.rpow_natCast t 2]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by exact_mod_cast hμ2)
  have hrpow_le_self : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ μ ≤ t := fun t ht0 ht1 ↦ by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · rw [Real.zero_rpow hμ0.ne']
    · conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hμ1.le
  have hmem_of : ∀ k, ‖x k - x₀‖ ≤ 2 * (C₂ + 1) * (1 - (1 / 2 : ℝ) ^ k) * δ 0 →
      δ k ≤ (1 / 2 : ℝ) ^ k * δ 0 →
      x k ∈ Metric.ball xStar (R / 4) ∧ δ k ≤ ρ := fun k hdisp hpow ↦ by
    have hδ_le_r0 : δ k ≤ r₀ := hpow.trans <|
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num))
        (hδ_nn 0)).trans_eq (one_mul _)).trans hδ0_lt.le
    have hδ_le_ρ : δ k ≤ ρ := hδ_le_r0.trans ((min_le_left _ _).trans (by linarith))
    have hdisp_le : ‖x k - x₀‖ ≤ 2 * (C₂ + 1) * r₀ := hdisp.trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (by positivity))
        hδ0_lt.le (hδ_nn 0) (by positivity)).trans_eq (by ring)
    have hr0_R : (2 * (C₂ + 1) + 1) * r₀ ≤ R / 8 := by
      have hden : 0 < 8 * (2 * (C₂ + 1) + 1) := by positivity
      have h1 : r₀ * (8 * (2 * (C₂ + 1) + 1)) ≤ R := (le_div_iff₀ hden).mp (min_le_right _ _)
      linarith
    refine ⟨Metric.mem_ball.mpr ?_, hδ_le_ρ⟩
    calc dist (x k) xStar ≤ ‖x k - x₀‖ + dist x₀ xStar := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
      _ < 2 * (C₂ + 1) * r₀ + r₀ := add_lt_add_of_le_of_lt hdisp_le (Metric.mem_ball.mp hx₀)
      _ = (2 * (C₂ + 1) + 1) * r₀ := by ring
      _ ≤ R / 8 := hr0_R
      _ < R / 4 := by linarith
  have hinv : ∀ k : ℕ,
      ‖x k - x₀‖ ≤ 2 * (C₂ + 1) * (1 - (1 / 2 : ℝ) ^ k) * δ 0 ∧
      δ k ≤ (1 / 2 : ℝ) ^ k * δ 0 ∧
      δ (k + 1) ≤ Q₀ * δ k ^ μ ∧
      ‖x (k + 1) - g (x k)‖ ≤ 1 * δ k ^ μ ∧
      ‖x (k + 1) - x k‖ ≤ (C₂ + 1) * δ k := by
    intro k
    induction k with
    | zero =>
        have h0_mem := hmem_of 0 (by simp [x]) (by simp)
        obtain ⟨-, h0_w_le, -, h0_g⟩ := hStep x₀ h0_mem.1 (h0_mem.2.trans hρ_rδ)
        have h0_w_le' : ‖w 0‖ ≤ C₂ * δ 0 := by simpa [w, x, δ, lmStepPaper_def] using h0_w_le
        have h0_g' : δ 1 ≤ Kq * δ 0 ^ 2 := by simpa [δ, x, lmStepPaper_def] using h0_g
        have hδ0_1 : δ 0 ≤ 1 := h0_mem.2.trans hρ_1
        have hδ1_bd : δ 1 ≤ Q₀ * δ 0 ^ μ := by
          calc δ 1 ≤ Kq * δ 0 ^ 2 := h0_g'
            _ ≤ Kq * δ 0 ^ μ := mul_le_mul_of_nonneg_left (hsq_le_rpow (δ 0) (hδ_nn 0) hδ0_1)
                hKq.le
            _ ≤ Q₀ * δ 0 ^ μ := mul_le_mul_of_nonneg_right (by dsimp [Q₀]; linarith)
                (Real.rpow_nonneg (hδ_nn 0) _)
        have hx1_g0 : ‖x 1 - g (x 0)‖ ≤ 1 * δ 0 ^ μ := by
          have heq : x 1 = g (x 0) := rfl
          rw [heq, sub_self, norm_zero, one_mul]; exact Real.rpow_nonneg (hδ_nn 0) _
        have hx1_step : ‖x 1 - x 0‖ ≤ (C₂ + 1) * δ 0 := by
          have heq : x 1 - x 0 = w 0 := by simp [x, w]
          rw [heq]; exact h0_w_le'.trans (by nlinarith [hδ_nn 0])
        exact ⟨by simp [x], by simp, hδ1_bd, hx1_g0, hx1_step⟩
    | succ k ih =>
        rcases ih with ⟨ih_disp, ih_pow, ih_δ1, ih_g1, ih_step⟩
        have hmem_k := hmem_of k ih_disp ih_pow
        have hδk1_half : δ (k + 1) ≤ (1 / 2 : ℝ) * δ k := by
          have hpow_split : δ k ^ μ ≤ ρ ^ (μ - 1) * δ k := by
            rcases (hδ_nn k).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hμ0.ne', mul_zero]
            · conv_lhs => rw [show μ = (μ - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (hδ_nn k) hmem_k.2 (sub_nonneg.mpr hμ1.le)) (hδ_nn k)
          calc δ (k + 1) ≤ Q₀ * δ k ^ μ := ih_δ1
            _ ≤ Q₀ * (ρ ^ (μ - 1) * δ k) := mul_le_mul_of_nonneg_left hpow_split hQ₀.le
            _ = (Q₀ * ρ ^ (μ - 1)) * δ k := by ring
            _ ≤ (1 / 2 : ℝ) * δ k := mul_le_mul_of_nonneg_right hρ_Q₀ (hδ_nn k)
        have hδpow_k1 : δ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) * δ 0 :=
          (hδk1_half.trans (mul_le_mul_of_nonneg_left ih_pow (by norm_num))).trans_eq
            (by rw [pow_succ]; ring)
        have hdisp_k1 : ‖x (k + 1) - x₀‖ ≤ 2 * (C₂ + 1) * (1 - (1 / 2 : ℝ) ^ (k + 1)) * δ 0 := by
          have htri : ‖x (k + 1) - x₀‖ ≤ ‖x (k + 1) - x k‖ + ‖x k - x₀‖ := by
            rw [show x (k + 1) - x₀ = (x (k + 1) - x k) + (x k - x₀) by abel]
            exact norm_add_le _ _
          exact (htri.trans (add_le_add ih_step ih_disp)).trans <|
            (add_le_add (mul_le_mul_of_nonneg_left ih_pow (by positivity)) le_rfl).trans_eq
              (by rw [pow_succ]; ring)
        have hmem_k1 := hmem_of (k + 1) hdisp_k1 hδpow_k1
        obtain ⟨hwk_ge, hwk_le, -, -⟩ := hStep (x k) hmem_k.1 (hmem_k.2.trans hρ_rδ)
        obtain ⟨-, hwk1_le, -, hgk1_inf⟩ := hStep (x (k + 1)) hmem_k1.1 (hmem_k1.2.trans hρ_rδ)
        have hwk_ge' : c_d * δ k ≤ ‖w k‖ := by simpa [w, δ, lmStepPaper_def] using hwk_ge
        have hwk1_le' : ‖w (k + 1)‖ ≤ C₂ * δ (k + 1) := by
          simpa [w, δ, lmStepPaper_def] using hwk1_le
        have hgk1_inf' : Metric.infDist (g (x (k + 1))) XStar ≤ Kq * δ (k + 1) ^ 2 := by
          simpa [g, δ, lmStepPaper_def] using hgk1_inf
        have hxk2_g : ‖x (k + 2) - g (x (k + 1))‖ ≤ 1 * δ (k + 1) ^ μ := by
          rcases (hδ_nn (k + 1)).eq_or_lt with hδk1_0 | hδk1_pos
          · have hmem_cl : x (k + 1) ∈ closure XStar :=
              (Metric.mem_closure_iff_infDist_zero heb.nonempty).mpr hδk1_0.symm
            rw [hclosed.closure_eq] at hmem_cl
            have hfx0 : f (x (k + 1)) = 0 := hXStar _ hmem_cl
            have hwk1_0 : w (k + 1) = 0 := by
              simp [w, lmStepPaper_def, Optimization.levenbergMarquardtStep_of_eq_zero hfx0]
            have hxk2_eq : x (k + 2) = x (k + 1) := by
              dsimp [x]; rw [gammaAALMPowIter_succ_succ, gammaAApNMStepPow_eq_adaptiveGammaStepPow]
              change adaptiveGammaStepPow (innerₗ (EuclideanSpace ℝ (Fin n))) p r
                (x (k + 1)) (x k) (w (k + 1)) (w k) = _
              rw [hwk1_0, adaptiveGammaStepPow_zero_curr]
            have hgk1_eq : g (x (k + 1)) = x (k + 1) := by
              dsimp [g]; change x (k + 1) + w (k + 1) = _; rw [hwk1_0, add_zero]
            rw [hxk2_eq, hgk1_eq, sub_self, norm_zero, one_mul]
            exact Real.rpow_nonneg (hδ_nn (k + 1)) _
          · have hδk_pos : 0 < δ k := by
              by_contra hle
              have h0 := le_antisymm (not_lt.mp hle) (hδ_nn k)
              rw [h0, Real.zero_rpow hμ0.ne', mul_zero] at ih_δ1
              linarith
            have hwk_pos : 0 < ‖w k‖ := lt_of_lt_of_le (mul_pos hc_d hδk_pos) hwk_ge'
            set η : ℝ := ‖w (k + 1)‖ / ‖w k‖
            set γ : ℝ := gammaDepthOne (w (k + 1)) (w k)
            set lam : ℝ := adaptiveGammaSafeguardingPow p r (w (k + 1)) (w k) γ
            have hη_nn : 0 ≤ η := div_nonneg (norm_nonneg _) hwk_pos.le
            have hη_le_div : η ≤ (C₂ / c_d) * (δ (k + 1) / δ k) := by
              have h1 : ‖w (k + 1)‖ / ‖w k‖ ≤ (C₂ * δ (k + 1)) / (c_d * δ k) :=
                div_le_div₀ (by positivity) hwk1_le' (mul_pos hc_d hδk_pos) hwk_ge'
              exact h1.trans_eq (by ring)
            have hδ_ratio : δ (k + 1) / δ k ≤ Q₀ * δ k ^ (μ - 1) := by
              rw [div_le_iff₀ hδk_pos]
              refine ih_δ1.trans_eq ?_
              rw [show μ = (μ - 1) + 1 by ring, Real.rpow_add hδk_pos, Real.rpow_one]; ring
            have hη_le_r : η ≤ r := by
              calc η ≤ (C₂ / c_d) * (Q₀ * δ k ^ (μ - 1)) :=
                    hη_le_div.trans (mul_le_mul_of_nonneg_left hδ_ratio (by positivity))
                _ = B₂ * δ k ^ (μ - 1) := by dsimp [B₂]; ring
                _ ≤ B₂ * ρ ^ (μ - 1) := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (hδ_nn k) hmem_k.2 (by linarith)) hB₂.le
                _ ≤ r := hρ_ratio
            have hlam_bd : |lam * γ| ≤ η ^ p / (1 - r ^ p) := by
              dsimp only [lam, γ, η]
              rw [adaptiveGammaSafeguardingPow_def, gammaDepthOne_eq_andersonOneWeight,
                ← formNorm_innerₗ (w (k + 1)), ← formNorm_innerₗ (w k)]
              exact abs_adaptiveGammaPow_mul_le_rpow hp1 hr1
                (by simpa [formNorm_innerₗ] using hη_nn)
                (by simpa [formNorm_innerₗ] using hη_le_r) _
            have hlam_A₀ : |lam * γ| ≤ A₀ * (δ (k + 1) / δ k) ^ p := by
              have h1 : η ^ p ≤ ((C₂ / c_d) * (δ (k + 1) / δ k)) ^ p :=
                Real.rpow_le_rpow hη_nn hη_le_div hp0.le
              rw [Real.mul_rpow (by positivity) (div_nonneg hδk1_pos.le hδk_pos.le)] at h1
              exact hlam_bd.trans ((div_le_div_of_nonneg_right h1 h1mrp.le).trans_eq
                (by dsimp [A₀]; ring))
            have hstep_sub :
                x (k + 2) - g (x (k + 1)) = -((lam * γ) • (g (x (k + 1)) - g (x k))) := by
              have hx2 :
                  x (k + 2) = gammaAApNMStepPow p r (x (k + 1)) (x k) (w (k + 1)) (w k) := rfl
              rw [hx2, gammaAApNMStepPow_def]
              dsimp only [g, w, lam, γ]
              rw [show x (k + 1) - x k + lmStepPaper f (μ₀ * ‖f (x (k + 1))‖ ^ 2) (x (k + 1)) -
                lmStepPaper f (μ₀ * ‖f (x k)‖ ^ 2) (x k) =
                (x (k + 1) + lmStepPaper f (μ₀ * ‖f (x (k + 1))‖ ^ 2) (x (k + 1))) -
                  (x k + lmStepPaper f (μ₀ * ‖f (x k)‖ ^ 2) (x k)) by abel]
              abel
            have hgap : ‖g (x (k + 1)) - g (x k)‖ ≤ C₂ * δ (k + 1) + 1 * δ k ^ μ := by
              have hdec : g (x (k + 1)) - g (x k) = w (k + 1) + (x (k + 1) - g (x k)) := by
                dsimp only [g, w]; abel
              rw [hdec]
              exact (norm_add_le _ _).trans (add_le_add hwk1_le' ih_g1)
            have hterm1 : (δ (k + 1) / δ k) ^ p * (C₂ * δ (k + 1)) ≤
                Q₀ ^ (p - μ) * (C₂ * Q₀) * δ k ^ E * δ (k + 1) ^ μ := by
              have hpow_split : (δ (k + 1) / δ k) ^ p * δ (k + 1) =
                  (δ (k + 1) ^ (p + 1 - μ) / δ k ^ p) * δ (k + 1) ^ μ := by
                rw [Real.div_rpow hδk1_pos.le hδk_pos.le]
                have hexp :
                    δ (k + 1) ^ p * δ (k + 1) = δ (k + 1) ^ (p + 1 - μ) * δ (k + 1) ^ μ := by
                  rw [← Real.rpow_add hδk1_pos, show p + 1 - μ + μ = p + 1 by ring,
                    Real.rpow_add_one hδk1_pos.ne']
                calc (δ (k + 1) ^ p / δ k ^ p) * δ (k + 1)
                    = (δ (k + 1) ^ p * δ (k + 1)) / δ k ^ p := by ring
                  _ = (δ (k + 1) ^ (p + 1 - μ) * δ (k + 1) ^ μ) / δ k ^ p := by rw [hexp]
                  _ = (δ (k + 1) ^ (p + 1 - μ) / δ k ^ p) * δ (k + 1) ^ μ := by ring
              have hδk1_bd : δ (k + 1) ^ (p + 1 - μ) ≤
                  Q₀ ^ (p + 1 - μ) * δ k ^ (μ * (p + 1 - μ)) := by
                have h1 := Real.rpow_le_rpow hδk1_pos.le ih_δ1 (by linarith : 0 ≤ p + 1 - μ)
                rwa [Real.mul_rpow hQ₀.le (Real.rpow_nonneg hδk_pos.le _),
                  ← Real.rpow_mul hδk_pos.le] at h1
              have hδk_exp : δ k ^ (μ * (p + 1 - μ)) / δ k ^ p = δ k ^ E := by
                rw [← Real.rpow_sub hδk_pos]
                congr 1; dsimp [E]; ring
              have hQ₀_exp : Q₀ ^ (p + 1 - μ) = Q₀ ^ (p - μ) * Q₀ := by
                rw [show p + 1 - μ = (p - μ) + 1 by ring, Real.rpow_add hQ₀, Real.rpow_one]
              calc (δ (k + 1) / δ k) ^ p * (C₂ * δ (k + 1))
                  = C₂ * ((δ (k + 1) / δ k) ^ p * δ (k + 1)) := by ring
                _ = C₂ * ((δ (k + 1) ^ (p + 1 - μ) / δ k ^ p) * δ (k + 1) ^ μ) := by
                    rw [hpow_split]
                _ ≤ C₂ * (((Q₀ ^ (p + 1 - μ) * δ k ^ (μ * (p + 1 - μ))) / δ k ^ p) *
                      δ (k + 1) ^ μ) := by gcongr
                _ = C₂ * (Q₀ ^ (p + 1 - μ) * δ k ^ E * δ (k + 1) ^ μ) := by
                    rw [mul_div_assoc, hδk_exp]
                _ = Q₀ ^ (p - μ) * (C₂ * Q₀) * δ k ^ E * δ (k + 1) ^ μ := by
                    rw [hQ₀_exp]; ring
            have hterm2 : (δ (k + 1) / δ k) ^ p * (1 * δ k ^ μ) ≤
                Q₀ ^ (p - μ) * 1 * δ k ^ E * δ (k + 1) ^ μ := by
              have hsplit : (δ (k + 1) / δ k) ^ p =
                  (δ (k + 1) / δ k) ^ (p - μ) * (δ (k + 1) / δ k) ^ μ := by
                rw [← Real.rpow_add (div_pos hδk1_pos hδk_pos), sub_add_cancel]
              have hcancel : (δ (k + 1) / δ k) ^ μ * δ k ^ μ = δ (k + 1) ^ μ := by
                rw [Real.div_rpow hδk1_pos.le hδk_pos.le,
                  div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδk_pos _).ne']
              have hquot : (δ (k + 1) / δ k) ^ (p - μ) ≤ Q₀ ^ (p - μ) * δ k ^ E := by
                have h1 := Real.rpow_le_rpow (div_nonneg hδk1_pos.le hδk_pos.le) hδ_ratio
                  (by linarith : 0 ≤ p - μ)
                rw [Real.mul_rpow hQ₀.le (Real.rpow_nonneg hδk_pos.le _),
                  ← Real.rpow_mul hδk_pos.le,
                  show (μ - 1) * (p - μ) = E by dsimp [E]; ring] at h1
                exact h1
              calc (δ (k + 1) / δ k) ^ p * (1 * δ k ^ μ)
                  = (δ (k + 1) / δ k) ^ (p - μ) * ((δ (k + 1) / δ k) ^ μ * δ k ^ μ) := by
                    rw [hsplit]; ring
                _ = (δ (k + 1) / δ k) ^ (p - μ) * δ (k + 1) ^ μ := by rw [hcancel]
                _ ≤ (Q₀ ^ (p - μ) * δ k ^ E) * δ (k + 1) ^ μ := by gcongr
                _ = Q₀ ^ (p - μ) * 1 * δ k ^ E * δ (k + 1) ^ μ := by ring
            calc ‖x (k + 2) - g (x (k + 1))‖
                = |lam * γ| * ‖g (x (k + 1)) - g (x k)‖ := by
                  rw [hstep_sub, norm_neg, norm_smul, Real.norm_eq_abs]
              _ ≤ (A₀ * (δ (k + 1) / δ k) ^ p) * (C₂ * δ (k + 1) + 1 * δ k ^ μ) :=
                  mul_le_mul hlam_A₀ hgap (norm_nonneg _) (by positivity)
              _ = A₀ * ((δ (k + 1) / δ k) ^ p * (C₂ * δ (k + 1)) +
                    (δ (k + 1) / δ k) ^ p * (1 * δ k ^ μ)) := by ring
              _ ≤ A₀ * (Q₀ ^ (p - μ) * (C₂ * Q₀) * δ k ^ E * δ (k + 1) ^ μ +
                    Q₀ ^ (p - μ) * 1 * δ k ^ E * δ (k + 1) ^ μ) :=
                  mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hA₀.le
              _ = (B₃ * δ k ^ E) * δ (k + 1) ^ μ := by dsimp [B₃]; ring
              _ ≤ (B₃ * ρ ^ E) * δ (k + 1) ^ μ := by gcongr; exact hmem_k.2
              _ ≤ 1 * δ (k + 1) ^ μ := by gcongr
        have hδk2_bd : δ (k + 2) ≤ Q₀ * δ (k + 1) ^ μ := by
          have htri := (Metric.infDist_le_infDist_add_dist (s := XStar)
            (x := x (k + 2)) (y := g (x (k + 1)))).trans_eq
            (by rw [add_comm, dist_eq_norm])
          have hsq' : δ (k + 1) ^ 2 ≤ δ (k + 1) ^ μ :=
            hsq_le_rpow (δ (k + 1)) (hδ_nn (k + 1)) (hmem_k1.2.trans hρ_1)
          calc δ (k + 2) ≤
                ‖x (k + 2) - g (x (k + 1))‖ + Metric.infDist (g (x (k + 1))) XStar := htri
            _ ≤ 1 * δ (k + 1) ^ μ + Kq * δ (k + 1) ^ 2 := add_le_add hxk2_g hgk1_inf'
            _ ≤ 1 * δ (k + 1) ^ μ + Kq * δ (k + 1) ^ μ := by gcongr
            _ = Q₀ * δ (k + 1) ^ μ := by dsimp [Q₀]; ring
        have hxk2_step : ‖x (k + 2) - x (k + 1)‖ ≤ (C₂ + 1) * δ (k + 1) := by
          have htri : ‖x (k + 2) - x (k + 1)‖ ≤
              ‖x (k + 2) - g (x (k + 1))‖ + ‖w (k + 1)‖ := by
            rw [show x (k + 2) - x (k + 1) = (x (k + 2) - g (x (k + 1))) + w (k + 1) by
              dsimp [g, w]; abel]
            exact norm_add_le _ _
          have hrpow1 : δ (k + 1) ^ μ ≤ δ (k + 1) :=
            hrpow_le_self (δ (k + 1)) (hδ_nn (k + 1)) (hmem_k1.2.trans hρ_1)
          calc ‖x (k + 2) - x (k + 1)‖ ≤ 1 * δ (k + 1) ^ μ + C₂ * δ (k + 1) :=
                htri.trans (add_le_add hxk2_g hwk1_le')
            _ ≤ 1 * δ (k + 1) + C₂ * δ (k + 1) := by gcongr
            _ = (C₂ + 1) * δ (k + 1) := by ring
        exact ⟨hdisp_k1, hδpow_k1, hδk2_bd, hxk2_g, hxk2_step⟩
  have hmem_all : ∀ k, x k ∈ Metric.ball xStar (R / 4) := fun k ↦
    (hmem_of k (hinv k).1 (hinv k).2.1).1
  have hball_R : ∀ k, x k ∈ Metric.ball xStar R := fun k ↦
    Metric.ball_subset_ball (by linarith) (hmem_all k)
  have hcauchy : CauchySeq x := cauchySeq_of_le_geometric (1 / 2 : ℝ) ((C₂ + 1) * δ 0)
    (by norm_num) fun k ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      exact (hinv k).2.2.2.2.trans
        ((mul_le_mul_of_nonneg_left (hinv k).2.1 (by positivity)).trans_eq (by ring))
  obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxLim_R : xLim ∈ Metric.ball xStar R := by
    have hR4 := le_of_tendsto (hxLim.dist tendsto_const_nhds)
      (Eventually.of_forall fun k ↦ (Metric.mem_ball.mp (hmem_all k)).le)
    rw [Metric.mem_ball]; linarith
  have hxLim_cl : xLim ∈ closure XStar := (Metric.mem_closure_iff_infDist_zero heb.nonempty).mpr <|
    tendsto_nhds_unique ((Metric.continuous_infDist_pt XStar).continuousAt.tendsto.comp hxLim) <|
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ (hinv k).2.1) <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (δ 0)
  rw [hclosed.closure_eq] at hxLim_cl
  have hfxLim : f xLim = 0 := hXStar _ hxLim_cl
  have hδ_half : ∀ j, δ (j + 1) ≤ (1 / 2 : ℝ) * δ j := fun j ↦ by
    have hmem_j := (hmem_of j (hinv j).1 (hinv j).2.1).2
    have hpow_split : δ j ^ μ ≤ ρ ^ (μ - 1) * δ j := by
      rcases (hδ_nn j).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hμ0.ne', mul_zero]
      · conv_lhs => rw [show μ = (μ - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hδ_nn j) hmem_j (sub_nonneg.mpr hμ1.le)) (hδ_nn j)
    calc δ (j + 1) ≤ Q₀ * δ j ^ μ := (hinv j).2.2.1
      _ ≤ (Q₀ * ρ ^ (μ - 1)) * δ j :=
          (mul_le_mul_of_nonneg_left hpow_split hQ₀.le).trans_eq (by ring)
      _ ≤ (1 / 2 : ℝ) * δ j := mul_le_mul_of_nonneg_right hρ_Q₀ (hδ_nn j)
  have htail := aalm_tail_dist_le (by positivity) hxLim (fun j ↦ (hinv j).2.2.2.2) hδ_nn hδ_half
  have hQ₀_le_Q : Q₀ ≤ Q := by dsimp [Q]; nlinarith [hC₂, hQ₀]
  refine ⟨hball_R, xLim, ⟨hxLim_cl, hxLim_R⟩, hfxLim, hxLim, fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (hinv k).2.2.1.trans
      (mul_le_mul_of_nonneg_right hQ₀_le_Q (Real.rpow_nonneg (hδ_nn k) _))
  · have hδ_le_norm : δ k ≤ ‖x k - xLim‖ :=
      (Metric.infDist_le_dist_of_mem hxLim_cl).trans_eq (dist_eq_norm _ _)
    calc ‖x (k + 1) - xLim‖ ≤ 2 * (C₂ + 1) * δ (k + 1) := htail k
      _ ≤ 2 * (C₂ + 1) * (Q₀ * δ k ^ μ) :=
          mul_le_mul_of_nonneg_left (hinv k).2.2.1 (by positivity)
      _ = Q * δ k ^ μ := by dsimp [Q]; ring
      _ ≤ Q * ‖x k - xLim‖ ^ μ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hδ_nn k) hδ_le_norm hμ0.le) hQ.le

/-- Superlinear convergence of $\gamma$-safeguarded AALM under a local error bound: for closed
$X^*$ with $x^* \in X^*$, $f|_{X^*} = 0$, $C^2$ regularity and `IsLocalErrorBoundOn` on
$B_R(x^*)$, $\mu_0 > 0$, $r \in (0, 1)$, and any order $\mu \in (1, 2)$, the depth-1 quadratic
safeguarded iteration `gammaAALMIter f μ₀ 2 r x₀` converges locally to a zero
$x^{\lim} \in X^* \cap B_R(x^*)$ with $\mathrm{dist}(x_{k+1}, X^*) \le Q\,\mathrm{dist}(x_k,
X^*)^\mu$ and $\|x_{k+1} - x^{\lim}\| \le Q \|x_k - x^{\lim}\|^\mu$. -/
theorem gammaAALM_superlinear_convergence_under_localErrorBound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {R c μ₀ r μ : ℝ} (hxStar : xStar ∈ XStar) (hclosed : IsClosed XStar)
    (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c)
    (hμ₀ : 0 < μ₀) (hr0 : 0 < r) (hr1 : r < 1) (hμ : μ ∈ Set.Ioo (1 : ℝ) 2) :
    ∃ r₀ > 0, r₀ ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r₀,
      let x := gammaAALMIter f μ₀ 2 r x₀
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      ∃ xLim ∈ XStar ∩ Metric.ball xStar R,
        f xLim = 0 ∧
        Tendsto x atTop (𝓝 xLim) ∧
        (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ μ) ∧
        (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ μ) := by
  obtain ⟨r₀, hr₀, hr₀_R, Q, hQ, hconv⟩ :=
    gammaAALMPow_localErrorBound_aux hxStar hclosed hXStar hR hf heb hμ₀ hr0 hr1
      (p := 2) (μ := μ) le_rfl hμ.1 hμ.2.le hμ.2
  refine ⟨r₀, hr₀, hr₀_R, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  simpa only [gammaAALMPowIter_two_eq_gammaAALMIter] using hconv x₀ hx₀

/-- Quadratic convergence preservation of power-$p$ $\gamma$-safeguarded AALM under a local error
bound: for closed $X^*$ with $x^* \in X^*$, $f|_{X^*} = 0$, $C^2$ regularity and
`IsLocalErrorBoundOn` on $B_R(x^*)$, $\mu_0 > 0$, $r \in (0, 1)$, and safeguarding exponent
$p \ge 3$, `gammaAALMPowIter f μ₀ p r x₀` converges locally quadratically to a zero
$x^{\lim} \in X^* \cap B_R(x^*)$ with $\mathrm{dist}(x_{k+1}, X^*) \le Q\,\mathrm{dist}(x_k,
X^*)^2$ and $\|x_{k+1} - x^{\lim}\| \le Q \|x_k - x^{\lim}\|^2$. -/
theorem gammaAALM_quadratic_preservation_under_localErrorBound
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {R c μ₀ p r : ℝ} (hxStar : xStar ∈ XStar) (hclosed : IsClosed XStar)
    (hXStar : ∀ z ∈ XStar, f z = 0) (hR : 0 < R)
    (hf : ContDiffOn ℝ 2 f (Metric.ball xStar R))
    (heb : Optimization.IsLocalErrorBoundOn f XStar (Metric.ball xStar R) c)
    (hμ₀ : 0 < μ₀) (hr0 : 0 < r) (hr1 : r < 1) (hp : 3 ≤ p) :
    ∃ r₀ > 0, r₀ ≤ R ∧ ∃ Q > 0, ∀ x₀ ∈ Metric.ball xStar r₀,
      let x := gammaAALMPowIter f μ₀ p r x₀
      (∀ k : ℕ, x k ∈ Metric.ball xStar R) ∧
      ∃ xLim ∈ XStar ∩ Metric.ball xStar R,
        f xLim = 0 ∧
        Tendsto x atTop (𝓝 xLim) ∧
        (∀ k : ℕ, Metric.infDist (x (k + 1)) XStar ≤ Q * Metric.infDist (x k) XStar ^ 2) ∧
        (∀ k : ℕ, ‖x (k + 1) - xLim‖ ≤ Q * ‖x k - xLim‖ ^ 2) := by
  obtain ⟨r₀, hr₀, hr₀_R, Q, hQ, hconv⟩ :=
    gammaAALMPow_localErrorBound_aux hxStar hclosed hXStar hR hf heb hμ₀ hr0 hr1
      (p := p) (μ := 2) (by linarith) one_lt_two le_rfl (by linarith)
  refine ⟨r₀, hr₀, hr₀_R, Q, hQ, fun x₀ hx₀ ↦ ?_⟩
  simpa only [Real.rpow_two] using hconv x₀ hx₀

/-- **Joint intended-domain non-vacuity witness for non-isolated manifold $\gamma\mathrm{AALM}$**:
on $f(x_1, x_2) = (x_2 - x_1^2,\, 0)$ near $x^* = 0$ with singular Jacobian $f'(0)$, non-isolated
closed zero manifold $X^* = \{x \mid x_2 = x_1^2\}$, and `IsLocalErrorBoundOn f XStar (B_1(0)) 1`,
there is an explicit off-manifold point $x_0 \notin X^*$ ($f(x_0) \ne 0$) at which both the
quadratic-damping $p = 2$ trajectory `gammaAALMIter f 1 2 (1 / 2) x₀` converges superlinearly of
order $3/2$ and the power-$3$ safeguarded trajectory `gammaAALMPowIter f 1 3 (1 / 2) x₀` converges
quadratically to points in $X^* \cap B_1(0)$. -/
theorem manifold_gammaAALM_euclid2_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (XStar : Set (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ XStar ∧
      IsClosed XStar ∧
      (∀ ε > 0, ∃ z ∈ XStar, z ≠ 0 ∧ ‖z‖ < ε) ∧
      (∀ z ∈ XStar, f z = 0) ∧
      ¬ (fderiv ℝ f 0).IsInvertible ∧
      Optimization.IsLocalErrorBoundOn f XStar (Metric.ball 0 1) 1 ∧
      x₀ ∉ XStar ∧
      f x₀ ≠ 0 ∧
      (∃ Q₂ > 0,
        let x₂ := gammaAALMIter f 1 2 (1 / 2) x₀
        (∀ k : ℕ, x₂ k ∈ Metric.ball 0 1) ∧
        ∃ xLim₂ ∈ XStar ∩ Metric.ball 0 1,
          f xLim₂ = 0 ∧
          Tendsto x₂ atTop (𝓝 xLim₂) ∧
          (∀ k : ℕ, Metric.infDist (x₂ (k + 1)) XStar ≤
            Q₂ * Metric.infDist (x₂ k) XStar ^ (3 / 2 : ℝ)) ∧
          (∀ k : ℕ, ‖x₂ (k + 1) - xLim₂‖ ≤ Q₂ * ‖x₂ k - xLim₂‖ ^ (3 / 2 : ℝ))) ∧
      (∃ Q₃ > 0,
        let x₃ := gammaAALMPowIter f 1 3 (1 / 2) x₀
        (∀ k : ℕ, x₃ k ∈ Metric.ball 0 1) ∧
        ∃ xLim₃ ∈ XStar ∩ Metric.ball 0 1,
          f xLim₃ = 0 ∧
          Tendsto x₃ atTop (𝓝 xLim₃) ∧
          (∀ k : ℕ, Metric.infDist (x₃ (k + 1)) XStar ≤ Q₃ * Metric.infDist (x₃ k) XStar ^ 2) ∧
          (∀ k : ℕ, ‖x₃ (k + 1) - xLim₃‖ ≤ Q₃ * ‖x₃ k - xLim₃‖ ^ 2)) := by
  obtain ⟨f, XStar, hcoord, h0_mem, hclosed, hnoniso, hXStar_zero, hnot_inv, heb, -⟩ :=
    Optimization.exists_manifold_finTwo_localErrorBound_and_lm_quadratic_convergence
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hf_eq : f = fun x ↦ (p₁ x - p₀ x ^ 2) • e₀ := by
    ext x i; fin_cases i <;> simp [hcoord x, e₀, p₀, p₁]
  have hcd : ContDiff ℝ 2 f := by
    rw [hf_eq]
    exact (p₁.contDiff.sub (p₀.contDiff.pow 2)).smul contDiff_const
  obtain ⟨r₂, hr₂, -, Q₂, hQ₂, hconv₂⟩ :=
    gammaAALM_superlinear_convergence_under_localErrorBound h0_mem hclosed hXStar_zero one_pos
      hcd.contDiffOn heb one_pos (r := 1 / 2) (by norm_num) (by norm_num)
      (μ := 3 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨r₃, hr₃, -, Q₃, hQ₃, hconv₃⟩ :=
    gammaAALM_quadratic_preservation_under_localErrorBound h0_mem hclosed hXStar_zero one_pos
      hcd.contDiffOn heb one_pos (r := 1 / 2) (by norm_num) (by norm_num) (p := 3) le_rfl
  let r_ball : ℝ := min r₂ r₃
  have hr_ball : 0 < r_ball := lt_min hr₂ hr₃
  let x₀ : EuclideanSpace ℝ (Fin 2) := (r_ball / 2) • e₁
  have hx₀_norm : ‖x₀‖ = r_ball / 2 := by
    rw [show x₀ = (r_ball / 2) • e₁ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_ball), he₁_norm, mul_one]
  have hx₀_ball₂ : x₀ ∈ Metric.ball 0 r₂ := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    exact (half_lt_self hr_ball).trans_le (min_le_left _ _)
  have hx₀_ball₃ : x₀ ∈ Metric.ball 0 r₃ := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    exact (half_lt_self hr_ball).trans_le (min_le_right _ _)
  have hfx₀_zero : f x₀ 0 = r_ball / 2 := by
    have hx₀_0 : x₀ 0 = 0 := by simp [x₀, e₁]
    have hx₀_1 : x₀ 1 = r_ball / 2 := by simp [x₀, e₁]
    rw [(hcoord x₀).1, hx₀_0, hx₀_1]; norm_num
  have hfx₀_ne : f x₀ ≠ 0 := fun h0 ↦ by
    have h0' : f x₀ 0 = 0 := by rw [h0]; simp
    linarith
  have hx₀_not_mem : x₀ ∉ XStar := fun hx ↦ hfx₀_ne (hXStar_zero x₀ hx)
  exact ⟨f, XStar, x₀, h0_mem, hclosed, hnoniso, hXStar_zero, hnot_inv, heb,
    hx₀_not_mem, hfx₀_ne, ⟨Q₂, hQ₂, hconv₂ x₀ hx₀_ball₂⟩, ⟨Q₃, hQ₃, hconv₃ x₀ hx₀_ball₃⟩⟩

end LocalErrorBoundTrajectory

end Papers.arxiv_2508_12513

end
