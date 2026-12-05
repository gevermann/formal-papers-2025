module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.QuadraticStrongLawPrep

/-!
# Polylogarithmic Bounds, Abel Summation, and Truncated Martingale Kronecker Limits

This module provides the analytic and truncated-martingale ingredients for the quadratic strong
law of the innovation martingale $M_n$ (Appendix D, Equation (109), `\label{hsna_th_qsl_eq5}`) in
Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for
logistic regression"* (`arXiv:2512.01790v1`):

1. **Polylogarithmic decay and Abel summation (`PolylogAbel`)**:
   - Growth bounds $\log x \le 10 x^{1/10}$ (`log_le_ten_rpow_one_tenth`),
     $\log^3 x \le 1000 x^{3/10}$ (`log_cube_le_thousand_rpow`), and
     $\log^4 x \le 10000 x^{2/5}$ (`log_four_le_ten_thousand_rpow`),
   - Iterated logarithm ratio $\frac{\log(\log n + 2)}{\log n} \to 0$
     (`tendsto_log_log_add_two_div_log_atTop`) and $\frac{\log(n+1)}{\log n} \to 1$
     (`tendsto_log_add_one_div_log_atTop`),
   - Exact Abel summation identity for squared-weight outer products
     (`abel_sq_weight_identity`).
2. **Truncated martingale Kronecker limits (`truncMartingaleM_entry_kronecker`)**:
   - Truncated inverse Hessian average `truncAvgSInv` and truncated innovation martingale
     `truncMartingaleM`,
   - Entrywise Kronecker limits for the martingale cross-terms and squared-increment
     compensator residuals.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

/-! ### 1. Polylogarithmic and Abel-Summation Helpers -/

section PolylogAbel

lemma log_le_ten_rpow_one_tenth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 10 * x ^ (1 / 10 : ℝ) := by
  have hpos : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ (1 / 10 : ℝ)) ≤ x ^ (1 / 10 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  have h2 : Real.log x = 10 * Real.log (x ^ (1 / 10 : ℝ)) := by
    rw [Real.log_rpow hx]
    ring
  linarith

lemma log_cube_le_thousand_rpow {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 1000 * x ^ (3 / 10 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := log_le_ten_rpow_one_tenth hx_pos
  calc (Real.log x) ^ 3
      ≤ (10 * x ^ (1 / 10 : ℝ)) ^ 3 := pow_le_pow_left₀ hlog_nn h1 3
    _ = 1000 * (x ^ (1 / 10 : ℝ)) ^ 3 := by ring
    _ = 1000 * x ^ (3 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num

lemma log_four_le_ten_thousand_rpow {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 4 ≤ 10000 * x ^ (2 / 5 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := log_le_ten_rpow_one_tenth hx_pos
  calc (Real.log x) ^ 4
      ≤ (10 * x ^ (1 / 10 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_nn h1 4
    _ = 10000 * (x ^ (1 / 10 : ℝ)) ^ 4 := by ring
    _ = 10000 * x ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num

lemma tendsto_log_log_add_two_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) + 2) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      Real.log 5 / Real.log (n : ℝ) + 2 / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := Real.log 5)).div_atTop hlog_top).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp hlog_top))
    rw [add_zero] at h1
    refine h1.congr fun n ↦ ?_
    simp
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog2_nn : 0 ≤ Real.log (Real.log (n : ℝ) + 2) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog2_nn hlog_nn⟩)
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) hlim
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h
      linarith
    have h2 : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have harg_le : Real.log (n : ℝ) + 2 ≤ 5 * Real.log (n : ℝ) := by linarith
  have hnum_le : Real.log (Real.log (n : ℝ) + 2) ≤
      Real.log 5 + 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_log (by linarith) harg_le
    rw [Real.log_mul (by norm_num) hlog_pos.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h3 : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
      rw [Real.log_sqrt hlog_pos.le]
      ring
    linarith
  rw [div_le_iff₀ hlog_pos]
  calc Real.log (Real.log (n : ℝ) + 2)
      ≤ Real.log 5 + 2 * Real.sqrt (Real.log (n : ℝ)) := hnum_le
    _ = (Real.log 5 / Real.log (n : ℝ) + 2 / Real.sqrt (Real.log (n : ℝ))) *
          Real.log (n : ℝ) := by
        have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) =
            Real.log (n : ℝ) := Real.mul_self_sqrt hlog_pos.le
        field_simp [hlog_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]

lemma tendsto_log_add_one_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (one_le_div hlog_pos).mpr (Real.log_le_log hn_pos (by linarith))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_diff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) =
        Real.log (1 + ((n : ℝ))⁻¹) := by
      rw [← Real.log_div (by linarith) hn_pos.ne']
      congr 1
      field_simp [hn_pos.ne']
    have hlog_inv_le : Real.log (1 + ((n : ℝ))⁻¹) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((n : ℝ))⁻¹)
      have hinv : ((n : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_iff₀.mpr (Or.inr (by exact_mod_cast (by omega : 1 ≤ n)))
      linarith
    rw [div_le_iff₀ hlog_pos]
    have hrhs : (1 + (1 : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) = Real.log (n : ℝ) + 1 := by
      field_simp [hlog_pos.ne']
    linarith

lemma abel_sq_weight_identity (a : ℕ → ℝ) (ha0 : a 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, a (j + 1) / ((j : ℝ) + 1) ^ 2 =
      ∑ j ∈ Finset.range n, a (j + 1) / (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2)) +
        ∑ j ∈ Finset.range n, (a (j + 1) - a j) / ((j : ℝ) + 1) -
        a n / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [ha0]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    field_simp [hk1, hk2]
    ring

lemma tendsto_finset_sum_real {ι : Type*} (S : Finset ι) {f : ℕ → ι → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (fun n ↦ f n i) atTop (𝓝 (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ S, f n i) atTop (𝓝 (∑ i ∈ S, c i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end PolylogAbel

/-! ### 2. Truncated Martingale Quadratic Strong Law Helpers -/

namespace LogisticRegressionModel

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : LogisticRegressionModel d Ω)

lemma martingale_of_condExp_step_zero {X : ℕ → Ω → ℝ}
    (hX_adapt : StronglyAdapted M.ℱ X) (hX_int : ∀ n, Integrable (X n) M.μ)
    (hstep : ∀ k, M.μ[fun ω ↦ X (k + 1) ω - X k ω | M.ℱ k] =ᵐ[M.μ] 0) :
    Martingale X M.ℱ M.μ := by
  refine ⟨hX_adapt, fun i j hij ↦ ?_⟩
  induction j, hij using Nat.le_induction with
  | base =>
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (M.ℱ.le i) (hX_adapt i) (hX_int i))
  | @succ k hik ih =>
    have htower : M.μ[X (k + 1) | M.ℱ i] =ᵐ[M.μ] M.μ[M.μ[X (k + 1) | M.ℱ k] | M.ℱ i] :=
      (condExp_condExp_of_le (M.ℱ.mono hik) (M.ℱ.le k)).symm
    have hstep_k : M.μ[X (k + 1) | M.ℱ k] =ᵐ[M.μ] X k := by
      have hsub := condExp_sub (hX_int (k + 1)) (hX_int k) (M.ℱ k)
      have hself := condExp_of_stronglyMeasurable (M.ℱ.le k) (hX_adapt k) (hX_int k)
      filter_upwards [hsub, hstep k] with ω hs hz
      change M.μ[fun ω' ↦ X (k + 1) ω' - X k ω' | M.ℱ k] ω = _ at hs
      rw [hs] at hz
      simp only [Pi.sub_apply, Pi.zero_apply] at hz
      rw [hself] at hz
      linarith
    exact htower.trans ((condExp_congr_ae (m := M.ℱ i) hstep_k).trans ih)

/-- Stopped/truncated scaled inverse matrix
$\overline{S}_k^{-1} \mathbf{1}_{\{\|\overline{S}_k^{-1}\| \le L + 1\}}$
used to localize the quadratic strong law martingale (Appendix D, p. 17). -/
def truncAvgSInv (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (L k : ℕ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  if ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ) then avgSInv M α β θ₀ k ω else 0

theorem truncAvgSInv_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (L k : ℕ) (ω : Ω) :
    truncAvgSInv M α β θ₀ L k ω =
      if ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ) then avgSInv M α β θ₀ k ω else 0 := by rfl

/-- Localized martingale with uniformly bounded increments
$\sum_{k=0}^{n-1} \mathrm{truncAvgSInv}_{L,k} \varepsilon_{k+1}$ (Appendix D, p. 17). -/
def truncMartingaleM (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (L n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range n,
    (truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)

theorem truncMartingaleM_def (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (L n : ℕ) (ω : Ω) :
    truncMartingaleM M α β θ₀ L n ω =
      ∑ k ∈ Finset.range n,
        (truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω) := by rfl

lemma stronglyMeasurable_truncAvgSInv (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L k : ℕ) : StronglyMeasurable[M.ℱ k] (truncAvgSInv M α β θ₀ L k) := by
  have hS_sm : StronglyMeasurable[M.ℱ k] (avgSInv M α β θ₀ k) := by
    have heq : avgSInv M α β θ₀ k = fun ω ↦ (k : ℝ) • matSInv M α β θ₀ k ω :=
      funext fun ω ↦ avgSInv_def M θ₀ k ω
    rw [heq]
    exact ((stronglyAdapted_iterates M θ₀ α β).2.2.1 k).const_smul (k : ℝ)
  have hset : MeasurableSet[M.ℱ k] {ω | ‖avgSInv M α β θ₀ k ω‖ ≤ (L + 1 : ℝ)} :=
    measurableSet_le hS_sm.norm.measurable measurable_const
  exact hS_sm.ite hset stronglyMeasurable_const

lemma norm_truncAvgSInv_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L k : ℕ) (ω : Ω) : ‖truncAvgSInv M α β θ₀ L k ω‖ ≤ (L + 1 : ℝ) := by
  dsimp only [truncAvgSInv]
  split_ifs with hle
  · exact hle
  · simp only [norm_zero]; positivity

lemma stronglyMeasurable_truncStep_coord (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L : ℕ) (r : Fin d) (k : ℕ) :
    StronglyMeasurable[M.ℱ (k + 1)]
      (fun ω ↦ ((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin
        (martingaleEps M α β θ₀ k ω)).ofLp r) := by
  have hW_fin : StronglyMeasurable[M.ℱ (k + 1)]
      (fun ω ↦ (truncAvgSInv M α β θ₀ L k ω : Fin d → Fin d → ℝ)) :=
    (M.stronglyMeasurable_truncAvgSInv α β θ₀ L k).mono (M.ℱ.mono (Nat.le_succ k))
  have heps_sm : StronglyMeasurable[M.ℱ (k + 1)] (martingaleEps M α β θ₀ k) := by
    have heq : martingaleEps M α β θ₀ k = fun ω ↦
        (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) •
          M.Φ (k + 1) ω - M.gradG (thetaHat M α β θ₀ k ω) := by
      funext ω
      rw [martingaleEps_def, stochGradZ_def]
    rw [heq]
    have h1 : StronglyMeasurable[M.ℱ (k + 1)]
        (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
      (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
        ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.mono (Nat.le_succ k))).inner
          (M.stronglyMeasurable_Φ k))
    exact ((h1.sub (M.stronglyMeasurable_Y k)).smul (M.stronglyMeasurable_Φ k)).sub
      ((M.continuous_gradG.comp_stronglyMeasurable
        ((stronglyAdapted_iterates M θ₀ α β).1 k)).mono (M.ℱ.mono (Nat.le_succ k)))
  have heq : (fun ω ↦ ((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin
      (martingaleEps M α β θ₀ k ω)).ofLp r) =
      fun ω ↦ ∑ j : Fin d,
        truncAvgSInv M α β θ₀ L k ω r j * (martingaleEps M α β θ₀ k ω).ofLp j := by
    ext ω
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ ↦ ?_
  have hW_r : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ truncAvgSInv M α β θ₀ L k ω r) :=
    (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r).comp_stronglyMeasurable hW_fin
  have hW_rj : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ truncAvgSInv M α β θ₀ L k ω r j) :=
    (continuous_apply j : Continuous fun row : Fin d → ℝ ↦ row j).comp_stronglyMeasurable hW_r
  have he_j : StronglyMeasurable[M.ℱ (k + 1)] (fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable heps_sm
  exact hW_rj.mul he_j

lemma abs_truncStep_coord_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L : ℕ) (r : Fin d) (k : ℕ) (ω : Ω) (hφ : ‖M.Φ (k + 1) ω‖ ≤ M.d_Φ) :
    |((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin
      (martingaleEps M α β θ₀ k ω)).ofLp r| ≤ 4 * ((L + 1 : ℝ)) * M.d_Φ := by
  have hop : ‖(truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)‖ ≤
      ‖truncAvgSInv M α β θ₀ L k ω‖ * ‖martingaleEps M α β θ₀ k ω‖ := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAvgSInv M α β θ₀ L k ω)
      (martingaleEps M α β θ₀ k ω)‖ ≤ _
    exact ContinuousLinearMap.le_opNorm _ _
  have hc := PiLp.norm_apply_le ((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin
    (martingaleEps M α β θ₀ k ω)) r
  rw [Real.norm_eq_abs] at hc
  calc |((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp r|
      ≤ ‖(truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)‖ := hc
    _ ≤ ((L + 1 : ℝ)) * (4 * M.d_Φ) :=
        hop.trans (mul_le_mul (M.norm_truncAvgSInv_le α β θ₀ L k ω)
          (norm_martingaleEps_le M α β θ₀ k ω hφ) (norm_nonneg _) (by positivity))
    _ = 4 * ((L + 1 : ℝ)) * M.d_Φ := by ring

lemma ae_abs_truncStep_coord_le (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L : ℕ) (r : Fin d) (k : ℕ) :
    ∀ᵐ ω ∂M.μ, |((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin
      (martingaleEps M α β θ₀ k ω)).ofLp r| ≤ 4 * ((L + 1 : ℝ)) * M.d_Φ := by
  filter_upwards [M.norm_Φ_le_at k] with ω hφ
  exact M.abs_truncStep_coord_le α β θ₀ L r k ω hφ

lemma martingale_truncMartingaleM_coord (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L : ℕ) (r : Fin d) :
    Martingale (fun n ω ↦ (truncMartingaleM M α β θ₀ L n ω).ofLp r) M.ℱ M.μ := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ (truncMartingaleM M α β θ₀ L n ω).ofLp r
  have hX_adapt : StronglyAdapted M.ℱ X := fun n ↦ by
    induction n with
    | zero =>
      have h0 : X 0 = fun _ ↦ 0 := by ext ω; simp [X, truncMartingaleM]
      rw [h0]; exact stronglyMeasurable_const
    | succ k ih =>
      have hrec : X (k + 1) = fun ω ↦ X k ω +
          ((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp r := by
        ext ω; simp [X, truncMartingaleM, Finset.sum_range_succ]
      rw [hrec]
      exact (ih.mono (M.ℱ.mono (Nat.le_succ k))).add
        (M.stronglyMeasurable_truncStep_coord α β θ₀ L r k)
  have hX_int : ∀ n, Integrable (X n) M.μ := fun n ↦ by
    induction n with
    | zero =>
      have h0 : X 0 = fun _ ↦ 0 := by ext ω; simp [X, truncMartingaleM]
      rw [h0]; exact integrable_zero _ _ _
    | succ k ih =>
      have hrec : X (k + 1) = fun ω ↦ X k ω +
          ((truncAvgSInv M α β θ₀ L k ω).toEuclideanLin (martingaleEps M α β θ₀ k ω)).ofLp r := by
        ext ω; simp [X, truncMartingaleM, Finset.sum_range_succ]
      rw [hrec]
      refine ih.add (Integrable.of_bound
        ((M.stronglyMeasurable_truncStep_coord α β θ₀ L r k).mono
          (M.ℱ.le (k + 1))).aestronglyMeasurable
        (4 * ((L + 1 : ℝ)) * M.d_Φ) ?_)
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r k] with ω hω
      rw [Real.norm_eq_abs]; exact hω
  refine M.martingale_of_condExp_step_zero hX_adapt hX_int fun k ↦ ?_
  have hdiff : (fun ω ↦ X (k + 1) ω - X k ω) =
      ∑ j : Fin d, fun ω ↦
        truncAvgSInv M α β θ₀ L k ω r j * (martingaleEps M α β θ₀ k ω).ofLp j := by
    ext ω
    simp [X, truncMartingaleM, Finset.sum_range_succ, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hdiff]
  have hWj_sm : ∀ j : Fin d,
      StronglyMeasurable[M.ℱ k] (fun ω ↦ truncAvgSInv M α β θ₀ L k ω r j) :=
    fun j ↦ by
      have hW_r : StronglyMeasurable[M.ℱ k] (fun ω ↦ truncAvgSInv M α β θ₀ L k ω r) :=
        (continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r).comp_stronglyMeasurable
          (M.stronglyMeasurable_truncAvgSInv α β θ₀ L k :
            StronglyMeasurable[M.ℱ k]
              (fun ω ↦ (truncAvgSInv M α β θ₀ L k ω : Fin d → Fin d → ℝ)))
      exact
        (continuous_apply j : Continuous fun row : Fin d → ℝ ↦ row j).comp_stronglyMeasurable hW_r
  have hej_int : ∀ j : Fin d, Integrable (fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp j) M.μ :=
    fun j ↦ Integrable.of_bound
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (by
          have heq : martingaleEps M α β θ₀ k = fun ω ↦
              (Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫ - M.Y (k + 1) ω) •
                M.Φ (k + 1) ω - M.gradG (thetaHat M α β θ₀ k ω) := by
            funext ω
            rw [martingaleEps_def, stochGradZ_def]
          rw [heq]
          have h1 : StronglyMeasurable
              (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ k ω, M.Φ (k + 1) ω⟫) :=
            (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
              ((((stronglyAdapted_iterates M θ₀ α β).1 k).mono (M.ℱ.le k)).inner
                (M.stronglyMeasurable_Φ_ambient k))
          exact ((h1.sub (M.stronglyMeasurable_Y_ambient k)).smul
            (M.stronglyMeasurable_Φ_ambient k)).sub
            (M.continuous_gradG.comp_stronglyMeasurable
              (((stronglyAdapted_iterates M θ₀ α β).1 k).mono
                (M.ℱ.le k))))).aestronglyMeasurable
      (4 * M.d_Φ) (by
        filter_upwards [ae_norm_martingaleEps_le M α β θ₀ k] with ω hω
        exact (PiLp.norm_apply_le (martingaleEps M α β θ₀ k ω) j).trans hω)
  have hprod_int : ∀ j : Fin d,
      Integrable (fun ω ↦ truncAvgSInv M α β θ₀ L k ω r j * (martingaleEps M α β θ₀ k ω).ofLp j)
        M.μ :=
    fun j ↦ (hej_int j).bdd_mul ((hWj_sm j).mono (M.ℱ.le k)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_matrix_apply_le_opNorm (truncAvgSInv M α β θ₀ L k ω) r j).trans
          (M.norm_truncAvgSInv_le α β θ₀ L k ω))
  suffices hsum : ∀ s : Finset (Fin d),
      Integrable (∑ j ∈ s, fun ω ↦ truncAvgSInv M α β θ₀ L k ω r j *
        (martingaleEps M α β θ₀ k ω).ofLp j) M.μ ∧
      M.μ[∑ j ∈ s, fun ω ↦ truncAvgSInv M α β θ₀ L k ω r j *
        (martingaleEps M α β θ₀ k ω).ofLp j | M.ℱ k] =ᵐ[M.μ] 0
    from (hsum Finset.univ).2
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp only [Finset.sum_empty, condExp_zero]
    rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨(hprod_int a).add ih.1, ?_⟩
    have hp_ce := condExp_mul_of_stronglyMeasurable_left (hWj_sm a) (hprod_int a) (hej_int a)
    filter_upwards [condExp_add (hprod_int a) ih.1 (M.ℱ k), hp_ce,
      condExp_martingaleEps_coord_ae_eq M α β θ₀ k a, ih.2] with ω hadd hp hz hih
    change M.μ[(fun ω' ↦ truncAvgSInv M α β θ₀ L k ω' r a * (martingaleEps M α β θ₀ k ω').ofLp a) +
      (∑ j ∈ s, fun ω' ↦ truncAvgSInv M α β θ₀ L k ω' r j *
        (martingaleEps M α β θ₀ k ω').ofLp j) | M.ℱ k] ω = _ at hadd
    have hp' : M.μ[fun ω ↦ truncAvgSInv M α β θ₀ L k ω r a *
        (martingaleEps M α β θ₀ k ω).ofLp a | M.ℱ k] ω =
        truncAvgSInv M α β θ₀ L k ω r a *
          M.μ[fun ω ↦ (martingaleEps M α β θ₀ k ω).ofLp a | M.ℱ k] ω := hp
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hp', hz, hih]
    simp

lemma truncMartingaleM_entry_kronecker (α β : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (L : ℕ) (r s : Fin d) :
    ∀ᵐ ω ∂M.μ,
      (∀ᶠ n : ℕ in atTop, |(truncMartingaleM M α β θ₀ L n ω).ofLp r| ≤
        8 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) ∧
      (∀ᶠ n : ℕ in atTop, |(truncMartingaleM M α β θ₀ L n ω).ofLp s| ≤
        8 * (4 * ((L + 1 : ℝ)) * M.d_Φ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ) + 2))) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
        ∑ j ∈ Finset.range n,
          ((truncMartingaleM M α β θ₀ L j ω).ofLp r *
            ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s +
           (truncMartingaleM M α β θ₀ L j ω).ofLp s *
            ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r) /
            ((j : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹ *
        ∑ j ∈ Finset.range n,
          (((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r *
           ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s -
           ∑ p : Fin d, ∑ q : Fin d,
             truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
               truncAvgSInv M α β θ₀ L j ω s q) /
            ((j : ℝ) + 1)) atTop (𝓝 0) := by
  have hd_pos : 0 < M.d_Φ := M.d_Φ_pos
  let b : ℝ := 4 * ((L + 1 : ℝ)) * M.d_Φ
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  let X : ℕ → Ω → ℝ := fun n ω ↦ (truncMartingaleM M α β θ₀ L n ω).ofLp r
  let Y : ℕ → Ω → ℝ := fun n ω ↦ (truncMartingaleM M α β θ₀ L n ω).ofLp s
  let ξ : ℕ → Ω → ℝ := fun j ω ↦
    ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp r
  let η : ℕ → Ω → ℝ := fun j ω ↦
    ((truncAvgSInv M α β θ₀ L j ω).toEuclideanLin (martingaleEps M α β θ₀ j ω)).ofLp s
  have hX_mart : Martingale X M.ℱ M.μ := M.martingale_truncMartingaleM_coord α β θ₀ L r
  have hY_mart : Martingale Y M.ℱ M.μ := M.martingale_truncMartingaleM_coord α β θ₀ L s
  have hX0 : ∀ ω, X 0 ω = 0 := fun ω ↦ by simp [X, truncMartingaleM]
  have hY0 : ∀ ω, Y 0 ω = 0 := fun ω ↦ by simp [Y, truncMartingaleM]
  have hX_step : ∀ k ω, X (k + 1) ω - X k ω = ξ k ω := fun k ω ↦ by
    simp [X, ξ, truncMartingaleM, Finset.sum_range_succ]
  have hY_step : ∀ k ω, Y (k + 1) ω - Y k ω = η k ω := fun k ω ↦ by
    simp [Y, η, truncMartingaleM, Finset.sum_range_succ]
  have hX_bdd : ∀ n, ∀ᵐ ω ∂M.μ, |X n ω| ≤ (n : ℝ) * b := fun n ↦ by
    induction n with
    | zero => exact .of_forall fun ω ↦ by simp [hX0]
    | succ k ih =>
      filter_upwards [ih, M.ae_abs_truncStep_coord_le α β θ₀ L r k] with ω hxk hξ
      have htri : |X (k + 1) ω| ≤ |X k ω| + |ξ k ω| := by
        have : X (k + 1) ω = X k ω + ξ k ω := by linarith [hX_step k ω]
        rw [this]
        exact abs_add_le _ _
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [htri, hxk, hξ]
  have hY_bdd : ∀ n, ∀ᵐ ω ∂M.μ, |Y n ω| ≤ (n : ℝ) * b := fun n ↦ by
    induction n with
    | zero => exact .of_forall fun ω ↦ by simp [hY0]
    | succ k ih =>
      filter_upwards [ih, M.ae_abs_truncStep_coord_le α β θ₀ L s k] with ω hyk hη
      have htri : |Y (k + 1) ω| ≤ |Y k ω| + |η k ω| := by
        have : Y (k + 1) ω = Y k ω + η k ω := by linarith [hY_step k ω]
        rw [this]
        exact abs_add_le _ _
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [htri, hyk, hη]
  have hX_lil := martingale_eventually_abs_le_const_mul_sqrt_log_log M hX_mart (.of_forall hX0)
    hb_pos fun k ↦ by
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r k] with ω hω
      dsimp only [X]; rw [hX_step]; exact hω
  have hY_lil := martingale_eventually_abs_le_const_mul_sqrt_log_log M hY_mart (.of_forall hY0)
    hb_pos fun k ↦ by
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L s k] with ω hω
      dsimp only [Y]; rw [hY_step]; exact hω
  have hX_sq := martingale_sq_integral_le M hX_mart (.of_forall hX0) hb_pos.le
    fun k ↦ by
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r k] with ω hω
      dsimp only [X]; rw [hX_step]; exact hω
  have hY_sq := martingale_sq_integral_le M hY_mart (.of_forall hY0) hb_pos.le
    fun k ↦ by
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L s k] with ω hω
      dsimp only [Y]; rw [hY_step]; exact hω
  have hX_sq_int : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) M.μ := fun n ↦ (hX_sq n).1
  have hY_sq_int : ∀ n, Integrable (fun ω ↦ Y n ω ^ 2) M.μ := fun n ↦ (hY_sq n).1
  have hX_sq_le : ∀ n : ℕ, ∫ ω, X n ω ^ 2 ∂M.μ ≤ b ^ 2 * (n : ℝ) := fun n ↦ (hX_sq n).2
  have hY_sq_le : ∀ n : ℕ, ∫ ω, Y n ω ^ 2 ∂M.μ ≤ b ^ 2 * (n : ℝ) := fun n ↦ (hY_sq n).2
  -- Cross-term martingale U_n
  let uRaw : ℕ → Ω → ℝ := fun j ω ↦ (X j ω * η j ω + Y j ω * ξ j ω) / ((j : ℝ) + 1)
  let uCross : ℕ → Ω → ℝ := fun j ω ↦
    (X j ω * η j ω + Y j ω * ξ j ω) / (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))
  let U : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, uCross j ω
  have hu_sm : ∀ j, StronglyMeasurable[M.ℱ (j + 1)] (uCross j) := fun j ↦ by
    have heq : uCross j =
        (fun ω ↦ X j ω * η j ω + Y j ω * ξ j ω) *
          fun _ ↦ (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))⁻¹ := by
      ext ω; simp [uCross, div_eq_mul_inv]
    rw [heq]
    exact (((((hX_mart.stronglyAdapted j).mono (M.ℱ.mono (Nat.le_succ j))).mul
          (M.stronglyMeasurable_truncStep_coord α β θ₀ L s j)).add
        (((hY_mart.stronglyAdapted j).mono (M.ℱ.mono (Nat.le_succ j))).mul
          (M.stronglyMeasurable_truncStep_coord α β θ₀ L r j))).mul stronglyMeasurable_const)
  have hu_bdd : ∀ j, ∀ᵐ ω ∂M.μ,
      |uCross j ω| ≤ 2 * (j : ℝ) * b ^ 2 / (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2)) :=
    fun j ↦ by
      filter_upwards [hX_bdd j, hY_bdd j, M.ae_abs_truncStep_coord_le α β θ₀ L r j,
        M.ae_abs_truncStep_coord_le α β θ₀ L s j] with ω hx hy hξ hη
      dsimp only [uCross]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hden_pos : 0 < ((j : ℝ) + 1) * Real.log ((j : ℝ) + 2) := by
        have : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
        positivity
      rw [abs_div, abs_of_pos hden_pos]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc |X j ω * η j ω + Y j ω * ξ j ω|
          ≤ |X j ω * η j ω| + |Y j ω * ξ j ω| := abs_add_le _ _
        _ = |X j ω| * |η j ω| + |Y j ω| * |ξ j ω| := by rw [abs_mul, abs_mul]
        _ ≤ ((j : ℝ) * b) * b + ((j : ℝ) * b) * b :=
            add_le_add
              (mul_le_mul hx hη (abs_nonneg _) (by positivity))
              (mul_le_mul hy hξ (abs_nonneg _) (by positivity))
        _ = 2 * (j : ℝ) * b ^ 2 := by ring
  have hu_ce : ∀ j, M.μ[uCross j | M.ℱ j] =ᵐ[M.μ] 0 := fun j ↦ by
    have hξ_int : Integrable (ξ j) M.μ := Integrable.of_bound
      ((M.stronglyMeasurable_truncStep_coord α β θ₀ L r j).mono
        (M.ℱ.le (j + 1))).aestronglyMeasurable b
      (by
        filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r j] with ω hω
        rw [Real.norm_eq_abs]; exact hω)
    have hη_int : Integrable (η j) M.μ := Integrable.of_bound
      ((M.stronglyMeasurable_truncStep_coord α β θ₀ L s j).mono
        (M.ℱ.le (j + 1))).aestronglyMeasurable b
      (by
        filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L s j] with ω hω
        rw [Real.norm_eq_abs]; exact hω)
    have hXη_int : Integrable (fun ω ↦ X j ω * η j ω) M.μ :=
      hη_int.bdd_mul ((hX_mart.stronglyAdapted j).mono (M.ℱ.le j)).aestronglyMeasurable
        (by filter_upwards [hX_bdd j] with ω hx; rw [Real.norm_eq_abs]; exact hx)
    have hYξ_int : Integrable (fun ω ↦ Y j ω * ξ j ω) M.μ :=
      hξ_int.bdd_mul ((hY_mart.stronglyAdapted j).mono (M.ℱ.le j)).aestronglyMeasurable
        (by filter_upwards [hY_bdd j] with ω hy; rw [Real.norm_eq_abs]; exact hy)
    have hξ0 : M.μ[ξ j | M.ℱ j] =ᵐ[M.μ] 0 := by
      have hsub := condExp_sub (hX_mart.integrable (j + 1)) (hX_mart.integrable j) (M.ℱ j)
      have hmart := hX_mart.condExp_ae_eq (Nat.le_succ j)
      have hself :=
        condExp_of_stronglyMeasurable (M.ℱ.le j) (hX_mart.stronglyAdapted j) (hX_mart.integrable j)
      filter_upwards [hsub, hmart] with ω hs hm
      have heq : ξ j = fun ω' ↦ X (j + 1) ω' - X j ω' := funext fun ω' ↦ (hX_step j ω').symm
      rw [heq]
      change M.μ[fun ω' ↦ X (j + 1) ω' - X j ω' | M.ℱ j] ω = _ at hs
      rw [hs]
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hm, hself, sub_self]
    have hη0 : M.μ[η j | M.ℱ j] =ᵐ[M.μ] 0 := by
      have hsub := condExp_sub (hY_mart.integrable (j + 1)) (hY_mart.integrable j) (M.ℱ j)
      have hmart := hY_mart.condExp_ae_eq (Nat.le_succ j)
      have hself :=
        condExp_of_stronglyMeasurable (M.ℱ.le j) (hY_mart.stronglyAdapted j) (hY_mart.integrable j)
      filter_upwards [hsub, hmart] with ω hs hm
      have heq : η j = fun ω' ↦ Y (j + 1) ω' - Y j ω' := funext fun ω' ↦ (hY_step j ω').symm
      rw [heq]
      change M.μ[fun ω' ↦ Y (j + 1) ω' - Y j ω' | M.ℱ j] ω = _ at hs
      rw [hs]
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [hm, hself, sub_self]
    have hp1 := condExp_mul_of_stronglyMeasurable_left (hX_mart.stronglyAdapted j) hXη_int hη_int
    have hp2 := condExp_mul_of_stronglyMeasurable_left (hY_mart.stronglyAdapted j) hYξ_int hξ_int
    have hdiv_eq : uCross j = (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))⁻¹ •
        ((fun ω ↦ X j ω * η j ω) + fun ω ↦ Y j ω * ξ j ω) := by
      ext ω; simp [uCross, div_eq_inv_mul]
    rw [hdiv_eq]
    filter_upwards [condExp_smul (μ := M.μ) (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))⁻¹
      ((fun ω ↦ X j ω * η j ω) + fun ω ↦ Y j ω * ξ j ω) (M.ℱ j),
      condExp_add hXη_int hYξ_int (M.ℱ j), hp1, hp2, hη0, hξ0] with ω hsm hadd h1 h2 hz1 hz2
    rw [hsm]
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    change M.μ[(fun ω' ↦ X j ω' * η j ω') + (fun ω' ↦ Y j ω' * ξ j ω') | M.ℱ j] ω = _ at hadd
    rw [hadd]
    simp only [Pi.add_apply]
    have h1' : M.μ[fun ω' ↦ X j ω' * η j ω' | M.ℱ j] ω = X j ω * M.μ[η j | M.ℱ j] ω := h1
    have h2' : M.μ[fun ω' ↦ Y j ω' * ξ j ω' | M.ℱ j] ω = Y j ω * M.μ[ξ j | M.ℱ j] ω := h2
    rw [h1', h2', hz1, hz2]
    simp
  have hU_adapt : StronglyAdapted M.ℱ U := fun n ↦ by
    induction n with
    | zero => simp [U, stronglyMeasurable_const]
    | succ k ih =>
      have : U (k + 1) = fun ω ↦ U k ω + uCross k ω := by ext ω; simp [U, Finset.sum_range_succ]
      rw [this]
      exact (ih.mono (M.ℱ.mono (Nat.le_succ k))).add (hu_sm k)
  have hU_int : ∀ n, Integrable (U n) M.μ := fun n ↦ by
    induction n with
    | zero => simp [U]
    | succ k ih =>
      have : U (k + 1) = fun ω ↦ U k ω + uCross k ω := by ext ω; simp [U, Finset.sum_range_succ]
      rw [this]
      refine ih.add (Integrable.of_bound
        ((hu_sm k).mono (M.ℱ.le (k + 1))).aestronglyMeasurable
        (2 * (k : ℝ) * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)))
        (by
          filter_upwards [hu_bdd k] with ω hω
          rw [Real.norm_eq_abs]; exact hω))
  have hU_mart : Martingale U M.ℱ M.μ := by
    refine M.martingale_of_condExp_step_zero hU_adapt hU_int fun k ↦ ?_
    have : (fun ω ↦ U (k + 1) ω - U k ω) = uCross k := by ext ω; simp [U, Finset.sum_range_succ]
    rw [this]
    exact hu_ce k
  have hU_sq_int : ∀ n, Integrable (fun ω ↦ U n ω ^ 2) M.μ := fun n ↦ by
    let B_n : ℝ := ∑ k ∈ Finset.range n,
      2 * (k : ℝ) * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))
    have hall_u : ∀ᵐ ω ∂M.μ, ∀ k : Fin n,
        |uCross k.1 ω| ≤ 2 * (k.1 : ℝ) * b ^ 2 / (((k.1 : ℝ) + 1) * Real.log ((k.1 : ℝ) + 2)) :=
      ae_all_iff.mpr fun k ↦ hu_bdd k.1
    refine Integrable.of_bound
      ((((hU_adapt n).mono (M.ℱ.le n)).pow 2).aestronglyMeasurable) (B_n ^ 2) ?_
    filter_upwards [hall_u] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp only [U, B_n]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩)
  have hU_step_var : ∀ k : ℕ,
      ∫ ω, (U (k + 1) ω - U k ω) ^ 2 ∂M.μ ≤
        4 * b ^ 4 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := fun k ↦ by
    have heq : (fun ω ↦ (U (k + 1) ω - U k ω) ^ 2) = fun ω ↦ uCross k ω ^ 2 := by
      ext ω; simp [U, Finset.sum_range_succ]
    rw [heq]
    have hden_pos : 0 < ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) := by
      have : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
      positivity
    have hpt : ∀ᵐ ω ∂M.μ, uCross k ω ^ 2 ≤
        (2 * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2) *
          (X k ω ^ 2 + Y k ω ^ 2) := by
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r k,
        M.ae_abs_truncStep_coord_le α β θ₀ L s k] with ω hξ hη
      dsimp only [uCross]
      rw [div_pow]
      have hnum : (X k ω * η k ω + Y k ω * ξ k ω) ^ 2 ≤ 2 * b ^ 2 * (X k ω ^ 2 + Y k ω ^ 2) := by
        have h1 : (X k ω * η k ω + Y k ω * ξ k ω) ^ 2 ≤
            2 * ((X k ω * η k ω) ^ 2 + (Y k ω * ξ k ω) ^ 2) := by
          nlinarith [sq_nonneg (X k ω * η k ω - Y k ω * ξ k ω)]
        have h2 : (X k ω * η k ω) ^ 2 ≤ X k ω ^ 2 * b ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hη 2
        have h3 : (Y k ω * ξ k ω) ^ 2 ≤ Y k ω ^ 2 * b ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hξ 2
        linarith
      calc (X k ω * η k ω + Y k ω * ξ k ω) ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2
          ≤ (2 * b ^ 2 * (X k ω ^ 2 + Y k ω ^ 2)) /
              (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (2 * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2) *
              (X k ω ^ 2 + Y k ω ^ 2) := by ring
    have hint_lhs : Integrable (fun ω ↦ uCross k ω ^ 2) M.μ :=
      Integrable.of_bound
        ((((hu_sm k).mono (M.ℱ.le (k + 1))).pow 2).aestronglyMeasurable)
        ((2 * (k : ℝ) * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) ^ 2)
        (by
          filter_upwards [hu_bdd k] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    calc ∫ ω, uCross k ω ^ 2 ∂M.μ
        ≤ ∫ ω, (2 * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2) *
            (X k ω ^ 2 + Y k ω ^ 2) ∂M.μ :=
          integral_mono_ae hint_lhs (((hX_sq_int k).add (hY_sq_int k)).const_mul _) hpt
      _ = (2 * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2) *
            (∫ ω, X k ω ^ 2 ∂M.μ + ∫ ω, Y k ω ^ 2 ∂M.μ) := by
          rw [integral_const_mul, integral_add (hX_sq_int k) (hY_sq_int k)]
      _ ≤ (2 * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2) *
            (b ^ 2 * (k : ℝ) + b ^ 2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hX_sq_le k) (hY_sq_le k)) (by positivity)
      _ ≤ 4 * b ^ 4 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by
          have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
          have hlog_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          calc (2 * b ^ 2 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) ^ 2) *
                (b ^ 2 * (k : ℝ) + b ^ 2 * (k : ℝ))
              = 4 * b ^ 4 * ((k : ℝ) / (((k : ℝ) + 1) ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 2)) := by
                ring
            _ ≤ 4 * b ^ 4 *
                  (((k : ℝ) + 1) / (((k : ℝ) + 1) ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hk_le (by positivity)) (by positivity)
            _ = 4 * b ^ 4 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by
                field_simp [hk1_pos.ne', hlog_pos.ne']
  have hU_conv := martingale_exists_ae_tendsto_of_sq_summable M hU_mart
    (fun ω ↦ by simp [U]) hU_sq_int hU_step_var fun n ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left
        (summable_one_div_add_one_mul_log_sq.sum_le_tsum (Finset.range n) fun j _ ↦ ?_)
        (by positivity)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
      positivity
  -- Squared-increment martingale V_n
  let cPred : ℕ → Ω → ℝ := fun j ω ↦
    ∑ p : Fin d, ∑ q : Fin d,
      truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
        truncAvgSInv M α β θ₀ L j ω s q
  have hcPred_sm : ∀ j, StronglyMeasurable[M.ℱ j] (cPred j) := fun j ↦ by
    dsimp only [cPred]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun p _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun q _ ↦ ?_
    have hW_fin : StronglyMeasurable[M.ℱ j]
        (fun ω ↦ (truncAvgSInv M α β θ₀ L j ω : Fin d → Fin d → ℝ)) :=
      M.stronglyMeasurable_truncAvgSInv α β θ₀ L j
    have hWrp : StronglyMeasurable[M.ℱ j] (fun ω ↦ truncAvgSInv M α β θ₀ L j ω r p) :=
      (continuous_apply p : Continuous fun row : Fin d → ℝ ↦ row p).comp_stronglyMeasurable
        ((continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r).comp_stronglyMeasurable
          hW_fin)
    have hWsq : StronglyMeasurable[M.ℱ j] (fun ω ↦ truncAvgSInv M α β θ₀ L j ω s q) :=
      (continuous_apply q : Continuous fun row : Fin d → ℝ ↦ row q).comp_stronglyMeasurable
        ((continuous_apply s : Continuous fun A : Fin d → Fin d → ℝ ↦ A s).comp_stronglyMeasurable
          hW_fin)
    have hcov : StronglyMeasurable[M.ℱ j]
        (fun ω ↦ epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q) :=
      (continuous_epsCondCovKernel M p q).comp_stronglyMeasurable
        ((stronglyAdapted_iterates M θ₀ α β).1 j)
    exact (hWrp.mul hcov).mul hWsq
  have hce_ξη : ∀ j, M.μ[fun ω ↦ ξ j ω * η j ω | M.ℱ j] =ᵐ[M.μ] cPred j := fun j ↦ by
    have hWr_sm : ∀ p : Fin d,
        StronglyMeasurable[M.ℱ j] (fun ω ↦ truncAvgSInv M α β θ₀ L j ω r p) :=
      fun p ↦
        (continuous_apply p : Continuous fun row : Fin d → ℝ ↦ row p).comp_stronglyMeasurable
          ((continuous_apply r : Continuous fun A : Fin d → Fin d → ℝ ↦ A r).comp_stronglyMeasurable
            (M.stronglyMeasurable_truncAvgSInv α β θ₀ L j :
              StronglyMeasurable[M.ℱ j]
                (fun ω ↦ (truncAvgSInv M α β θ₀ L j ω : Fin d → Fin d → ℝ))))
    have hWs_sm : ∀ q : Fin d,
        StronglyMeasurable[M.ℱ j] (fun ω ↦ truncAvgSInv M α β θ₀ L j ω s q) :=
      fun q ↦
        (continuous_apply q : Continuous fun row : Fin d → ℝ ↦ row q).comp_stronglyMeasurable
          ((continuous_apply s : Continuous fun A : Fin d → Fin d → ℝ ↦ A s).comp_stronglyMeasurable
            (M.stronglyMeasurable_truncAvgSInv α β θ₀ L j :
              StronglyMeasurable[M.ℱ j]
                (fun ω ↦ (truncAvgSInv M α β θ₀ L j ω : Fin d → Fin d → ℝ))))
    have he2_int : ∀ p q : Fin d,
        Integrable (fun ω ↦ (martingaleEps M α β θ₀ j ω).ofLp p *
          (martingaleEps M α β θ₀ j ω).ofLp q) M.μ := fun p q ↦ by
      have heps_sm : StronglyMeasurable[M.ℱ (j + 1)] (martingaleEps M α β θ₀ j) := by
        have heq : martingaleEps M α β θ₀ j = fun ω ↦
            (Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫ - M.Y (j + 1) ω) •
              M.Φ (j + 1) ω - M.gradG (thetaHat M α β θ₀ j ω) := by
          funext ω
          rw [martingaleEps_def, stochGradZ_def]
        rw [heq]
        have h1 : StronglyMeasurable[M.ℱ (j + 1)]
            (fun ω ↦ Real.sigmoid ⟪thetaHat M α β θ₀ j ω, M.Φ (j + 1) ω⟫) :=
          (by fun_prop : Continuous Real.sigmoid).comp_stronglyMeasurable
            ((((stronglyAdapted_iterates M θ₀ α β).1 j).mono (M.ℱ.mono (Nat.le_succ j))).inner
              (M.stronglyMeasurable_Φ j))
        exact ((h1.sub (M.stronglyMeasurable_Y j)).smul (M.stronglyMeasurable_Φ j)).sub
          ((M.continuous_gradG.comp_stronglyMeasurable
            ((stronglyAdapted_iterates M θ₀ α β).1 j)).mono (M.ℱ.mono (Nat.le_succ j)))
      refine Integrable.of_bound
        ((((((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
            (heps_sm.mono (M.ℱ.le (j + 1)))).mul
          (((continuous_apply q).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
            (heps_sm.mono (M.ℱ.le (j + 1)))))).aestronglyMeasurable)
        (16 * M.d_Φ ^ 2) ?_
      filter_upwards [ae_norm_martingaleEps_le M α β θ₀ j] with ω hω
      rw [Real.norm_eq_abs, abs_mul]
      calc |(martingaleEps M α β θ₀ j ω).ofLp p| * |(martingaleEps M α β θ₀ j ω).ofLp q|
          ≤ (4 * M.d_Φ) * (4 * M.d_Φ) :=
            mul_le_mul
              ((PiLp.norm_apply_le (martingaleEps M α β θ₀ j ω) p).trans hω)
              ((PiLp.norm_apply_le (martingaleEps M α β θ₀ j ω) q).trans hω)
              (abs_nonneg _) (by positivity)
        _ = 16 * M.d_Φ ^ 2 := by ring
    have hterm_sm : ∀ p q : Fin d,
        StronglyMeasurable[M.ℱ j]
          (fun ω ↦ truncAvgSInv M α β θ₀ L j ω r p * truncAvgSInv M α β θ₀ L j ω s q) :=
      fun p q ↦ (hWr_sm p).mul (hWs_sm q)
    have hterm_int : ∀ p q : Fin d,
        Integrable (fun ω ↦ (truncAvgSInv M α β θ₀ L j ω r p * truncAvgSInv M α β θ₀ L j ω s q) *
          ((martingaleEps M α β θ₀ j ω).ofLp p *
            (martingaleEps M α β θ₀ j ω).ofLp q)) M.μ := fun p q ↦
      (he2_int p q).bdd_mul ((hterm_sm p q).mono (M.ℱ.le j)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul
            ((abs_matrix_apply_le_opNorm (truncAvgSInv M α β θ₀ L j ω) r p).trans
              (M.norm_truncAvgSInv_le α β θ₀ L j ω))
            ((abs_matrix_apply_le_opNorm (truncAvgSInv M α β θ₀ L j ω) s q).trans
              (M.norm_truncAvgSInv_le α β θ₀ L j ω))
            (abs_nonneg _) (by positivity))
    have heq_sum : (fun ω ↦ ξ j ω * η j ω) =
        ∑ p : Fin d, ∑ q : Fin d,
          fun ω ↦ (truncAvgSInv M α β θ₀ L j ω r p * truncAvgSInv M α β θ₀ L j ω s q) *
            ((martingaleEps M α β θ₀ j ω).ofLp p *
              (martingaleEps M α β θ₀ j ω).ofLp q) := by
      ext ω
      simp only [ξ, η, Finset.sum_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [heq_sum]
    suffices hdouble : ∀ (S₁ S₂ : Finset (Fin d)),
        Integrable (∑ p ∈ S₁, ∑ q ∈ S₂,
          fun ω ↦ (truncAvgSInv M α β θ₀ L j ω r p * truncAvgSInv M α β θ₀ L j ω s q) *
            ((martingaleEps M α β θ₀ j ω).ofLp p *
              (martingaleEps M α β θ₀ j ω).ofLp q)) M.μ ∧
        M.μ[∑ p ∈ S₁, ∑ q ∈ S₂,
          fun ω ↦ (truncAvgSInv M α β θ₀ L j ω r p * truncAvgSInv M α β θ₀ L j ω s q) *
            ((martingaleEps M α β θ₀ j ω).ofLp p *
              (martingaleEps M α β θ₀ j ω).ofLp q) | M.ℱ j] =ᵐ[M.μ]
          fun ω ↦ ∑ p ∈ S₁, ∑ q ∈ S₂,
            truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
              truncAvgSInv M α β θ₀ L j ω s q by
      exact (hdouble Finset.univ Finset.univ).2
    intro S₁ S₂
    classical
    induction S₁ using Finset.induction_on with
    | empty =>
      refine ⟨integrable_zero _ _ _, ?_⟩
      simp only [Finset.sum_empty, condExp_zero]
      rfl
    | @insert a₁ S₁ ha₁ ih₁ =>
      simp only [Finset.sum_insert ha₁]
      suffices hinner : ∀ T : Finset (Fin d),
          Integrable (∑ q ∈ T,
            fun ω ↦ (truncAvgSInv M α β θ₀ L j ω r a₁ * truncAvgSInv M α β θ₀ L j ω s q) *
              ((martingaleEps M α β θ₀ j ω).ofLp a₁ *
                (martingaleEps M α β θ₀ j ω).ofLp q)) M.μ ∧
          M.μ[∑ q ∈ T,
            fun ω ↦ (truncAvgSInv M α β θ₀ L j ω r a₁ * truncAvgSInv M α β θ₀ L j ω s q) *
              ((martingaleEps M α β θ₀ j ω).ofLp a₁ *
                (martingaleEps M α β θ₀ j ω).ofLp q) | M.ℱ j] =ᵐ[M.μ]
            fun ω ↦ ∑ q ∈ T,
              truncAvgSInv M α β θ₀ L j ω r a₁ * epsCondCovKernel M (thetaHat M α β θ₀ j ω) a₁ q *
                truncAvgSInv M α β θ₀ L j ω s q by
        refine ⟨(hinner S₂).1.add ih₁.1, ?_⟩
        filter_upwards [condExp_add (hinner S₂).1 ih₁.1 (M.ℱ j), (hinner S₂).2, ih₁.2]
          with ω hadd h1 h2
        change M.μ[(∑ q ∈ S₂, fun ω' ↦
          (truncAvgSInv M α β θ₀ L j ω' r a₁ * truncAvgSInv M α β θ₀ L j ω' s q) *
          ((martingaleEps M α β θ₀ j ω').ofLp a₁ * (martingaleEps M α β θ₀ j ω').ofLp q)) +
          (∑ p ∈ S₁, ∑ q ∈ S₂, fun ω' ↦
            (truncAvgSInv M α β θ₀ L j ω' r p * truncAvgSInv M α β θ₀ L j ω' s q) *
            ((martingaleEps M α β θ₀ j ω').ofLp p * (martingaleEps M α β θ₀ j ω').ofLp q)) |
          M.ℱ j] ω = _ at hadd
        rw [hadd]
        simp only [Pi.add_apply]
        rw [h1, h2]
      intro T
      induction T using Finset.induction_on with
      | empty =>
        refine ⟨integrable_zero _ _ _, ?_⟩
        simp only [Finset.sum_empty, condExp_zero]
        rfl
      | @insert a₂ T ha₂ ih₂ =>
        simp only [Finset.sum_insert ha₂]
        refine ⟨(hterm_int a₁ a₂).add ih₂.1, ?_⟩
        have hp := condExp_mul_of_stronglyMeasurable_left (hterm_sm a₁ a₂) (hterm_int a₁ a₂)
          (he2_int a₁ a₂)
        filter_upwards [condExp_add (hterm_int a₁ a₂) ih₂.1 (M.ℱ j), hp,
          condExp_martingaleEps_mul_ae_eq M α β θ₀ j a₁ a₂, ih₂.2] with ω hadd hpull hcov hih
        change M.μ[(fun ω' ↦
          (truncAvgSInv M α β θ₀ L j ω' r a₁ * truncAvgSInv M α β θ₀ L j ω' s a₂) *
          ((martingaleEps M α β θ₀ j ω').ofLp a₁ * (martingaleEps M α β θ₀ j ω').ofLp a₂)) +
          (∑ q ∈ T, fun ω' ↦
            (truncAvgSInv M α β θ₀ L j ω' r a₁ * truncAvgSInv M α β θ₀ L j ω' s q) *
            ((martingaleEps M α β θ₀ j ω').ofLp a₁ * (martingaleEps M α β θ₀ j ω').ofLp q)) |
          M.ℱ j] ω = _ at hadd
        rw [hadd]
        simp only [Pi.add_apply]
        have hpull' : M.μ[fun ω' ↦
            (truncAvgSInv M α β θ₀ L j ω' r a₁ * truncAvgSInv M α β θ₀ L j ω' s a₂) *
            ((martingaleEps M α β θ₀ j ω').ofLp a₁ *
              (martingaleEps M α β θ₀ j ω').ofLp a₂) | M.ℱ j] ω =
            (truncAvgSInv M α β θ₀ L j ω r a₁ * truncAvgSInv M α β θ₀ L j ω s a₂) *
            M.μ[fun ω' ↦ (martingaleEps M α β θ₀ j ω').ofLp a₁ *
              (martingaleEps M α β θ₀ j ω').ofLp a₂ | M.ℱ j] ω := hpull
        rw [hpull', hcov, hih]
        ring
  let vRaw : ℕ → Ω → ℝ := fun j ω ↦ (ξ j ω * η j ω - cPred j ω) / ((j : ℝ) + 1)
  let vQuad : ℕ → Ω → ℝ := fun j ω ↦
    (ξ j ω * η j ω - cPred j ω) / (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))
  let V : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, vQuad j ω
  have hv_sm : ∀ j, StronglyMeasurable[M.ℱ (j + 1)] (vQuad j) := fun j ↦ by
    have heq : vQuad j =
        (fun ω ↦ ξ j ω * η j ω - cPred j ω) *
          fun _ ↦ (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))⁻¹ := by
      ext ω; simp [vQuad, div_eq_mul_inv]
    rw [heq]
    exact ((((M.stronglyMeasurable_truncStep_coord α β θ₀ L r j).mul
        (M.stronglyMeasurable_truncStep_coord α β θ₀ L s j)).sub
      ((hcPred_sm j).mono (M.ℱ.mono (Nat.le_succ j)))).mul stronglyMeasurable_const)
  have hcPred_bdd : ∀ j ω, |cPred j ω| ≤ (d : ℝ) ^ 2 * b ^ 2 := fun j ω ↦ by
    dsimp only [cPred]
    calc |∑ p : Fin d, ∑ q : Fin d,
            truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
              truncAvgSInv M α β θ₀ L j ω s q|
        ≤ ∑ p : Fin d, |∑ q : Fin d,
            truncAvgSInv M α β θ₀ L j ω r p * epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
              truncAvgSInv M α β θ₀ L j ω s q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, (d : ℝ) * b ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          calc |∑ q : Fin d,
                  truncAvgSInv M α β θ₀ L j ω r p *
                    epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
                    truncAvgSInv M α β θ₀ L j ω s q|
              ≤ ∑ q : Fin d,
                  |truncAvgSInv M α β θ₀ L j ω r p *
                    epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q *
                    truncAvgSInv M α β θ₀ L j ω s q| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin d, b ^ 2 := Finset.sum_le_sum fun q _ ↦ by
                rw [abs_mul, abs_mul]
                calc |truncAvgSInv M α β θ₀ L j ω r p| *
                        |epsCondCovKernel M (thetaHat M α β θ₀ j ω) p q| *
                        |truncAvgSInv M α β θ₀ L j ω s q|
                    ≤ ((L + 1 : ℝ)) * (16 * M.d_Φ ^ 2) * ((L + 1 : ℝ)) :=
                      mul_le_mul
                        (mul_le_mul
                          ((abs_matrix_apply_le_opNorm (truncAvgSInv M α β θ₀ L j ω) r p).trans
                            (M.norm_truncAvgSInv_le α β θ₀ L j ω))
                          (abs_epsCondCovKernel_le M (thetaHat M α β θ₀ j ω) p q)
                          (abs_nonneg _) (by positivity))
                        ((abs_matrix_apply_le_opNorm (truncAvgSInv M α β θ₀ L j ω) s q).trans
                          (M.norm_truncAvgSInv_le α β θ₀ L j ω))
                        (abs_nonneg _) (by positivity)
                  _ = b ^ 2 := by dsimp only [b]; ring
            _ = (d : ℝ) * b ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) ^ 2 * b ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  let B_v : ℝ := ((d : ℝ) ^ 2 + 1) * b ^ 2
  have hv_bdd : ∀ j, ∀ᵐ ω ∂M.μ, |vQuad j ω| ≤ B_v / (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2)) :=
    fun j ↦ by
      filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r j,
        M.ae_abs_truncStep_coord_le α β θ₀ L s j] with ω hξ hη
      dsimp only [vQuad, B_v]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hden_pos : 0 < ((j : ℝ) + 1) * Real.log ((j : ℝ) + 2) := by
        have : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
        positivity
      rw [abs_div, abs_of_pos hden_pos]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc |ξ j ω * η j ω - cPred j ω|
          ≤ |ξ j ω * η j ω| + |cPred j ω| := abs_sub _ _
        _ = |ξ j ω| * |η j ω| + |cPred j ω| := by rw [abs_mul]
        _ ≤ b * b + (d : ℝ) ^ 2 * b ^ 2 :=
            add_le_add (mul_le_mul hξ hη (abs_nonneg _) hb_pos.le) (hcPred_bdd j ω)
        _ = ((d : ℝ) ^ 2 + 1) * b ^ 2 := by ring
  have hv_ce : ∀ j, M.μ[vQuad j | M.ℱ j] =ᵐ[M.μ] 0 := fun j ↦ by
    have hξη_int : Integrable (fun ω ↦ ξ j ω * η j ω) M.μ :=
      Integrable.of_bound
        ((((M.stronglyMeasurable_truncStep_coord α β θ₀ L r j).mono (M.ℱ.le (j + 1))).mul
          ((M.stronglyMeasurable_truncStep_coord α β θ₀ L s j).mono
            (M.ℱ.le (j + 1)))).aestronglyMeasurable)
        (b ^ 2) (by
          filter_upwards [M.ae_abs_truncStep_coord_le α β θ₀ L r j,
            M.ae_abs_truncStep_coord_le α β θ₀ L s j] with ω hξ hη
          rw [Real.norm_eq_abs, abs_mul]
          calc |ξ j ω| * |η j ω| ≤ b * b :=
                mul_le_mul hξ hη (abs_nonneg _) hb_pos.le
            _ = b ^ 2 := by ring)
    have hc_int : Integrable (cPred j) M.μ :=
      Integrable.of_bound ((hcPred_sm j).mono (M.ℱ.le j)).aestronglyMeasurable
        ((d : ℝ) ^ 2 * b ^ 2)
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hcPred_bdd j ω)
    have hdiv_eq : vQuad j = (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))⁻¹ •
        ((fun ω ↦ ξ j ω * η j ω) - cPred j) := by
      ext ω; simp [vQuad, div_eq_inv_mul]
    rw [hdiv_eq]
    have hself := condExp_of_stronglyMeasurable (M.ℱ.le j) (hcPred_sm j) hc_int
    filter_upwards [condExp_smul (μ := M.μ) (((j : ℝ) + 1) * Real.log ((j : ℝ) + 2))⁻¹
      ((fun ω ↦ ξ j ω * η j ω) - cPred j) (M.ℱ j),
      condExp_sub hξη_int hc_int (M.ℱ j), hce_ξη j] with ω hsm hsub hce
    rw [hsm]
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    change M.μ[(fun ω' ↦ ξ j ω' * η j ω') - cPred j | M.ℱ j] ω = _ at hsub
    rw [hsub, hself]
    simp only [Pi.sub_apply]
    rw [hce, sub_self, mul_zero]
  have hV_adapt : StronglyAdapted M.ℱ V := fun n ↦ by
    induction n with
    | zero => simp [V, stronglyMeasurable_const]
    | succ k ih =>
      have : V (k + 1) = fun ω ↦ V k ω + vQuad k ω := by ext ω; simp [V, Finset.sum_range_succ]
      rw [this]
      exact (ih.mono (M.ℱ.mono (Nat.le_succ k))).add (hv_sm k)
  have hV_int : ∀ n, Integrable (V n) M.μ := fun n ↦ by
    induction n with
    | zero => simp [V]
    | succ k ih =>
      have : V (k + 1) = fun ω ↦ V k ω + vQuad k ω := by ext ω; simp [V, Finset.sum_range_succ]
      rw [this]
      refine ih.add (Integrable.of_bound
        ((hv_sm k).mono (M.ℱ.le (k + 1))).aestronglyMeasurable
        (B_v / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)))
        (by
          filter_upwards [hv_bdd k] with ω hω
          rw [Real.norm_eq_abs]; exact hω))
  have hV_mart : Martingale V M.ℱ M.μ := by
    refine M.martingale_of_condExp_step_zero hV_adapt hV_int fun k ↦ ?_
    have : (fun ω ↦ V (k + 1) ω - V k ω) = vQuad k := by ext ω; simp [V, Finset.sum_range_succ]
    rw [this]
    exact hv_ce k
  have hV_sq_int : ∀ n, Integrable (fun ω ↦ V n ω ^ 2) M.μ := fun n ↦ by
    let B_n : ℝ := ∑ k ∈ Finset.range n, B_v / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))
    have hall_v : ∀ᵐ ω ∂M.μ, ∀ k : Fin n,
        |vQuad k.1 ω| ≤ B_v / (((k.1 : ℝ) + 1) * Real.log ((k.1 : ℝ) + 2)) :=
      ae_all_iff.mpr fun k ↦ hv_bdd k.1
    refine Integrable.of_bound
      ((((hV_adapt n).mono (M.ℱ.le n)).pow 2).aestronglyMeasurable) (B_n ^ 2) ?_
    filter_upwards [hall_v] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    dsimp only [V, B_n]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ hω ⟨k, Finset.mem_range.mp hk⟩)
  have hV_step_var : ∀ k : ℕ,
      ∫ ω, (V (k + 1) ω - V k ω) ^ 2 ∂M.μ ≤
        B_v ^ 2 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := fun k ↦ by
    have heq : (fun ω ↦ (V (k + 1) ω - V k ω) ^ 2) = fun ω ↦ vQuad k ω ^ 2 := by
      ext ω; simp [V, Finset.sum_range_succ]
    rw [heq]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hlog_pos : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by linarith)
    have hden_pos : 0 < ((k : ℝ) + 1) * Real.log ((k : ℝ) + 2) := by positivity
    have hbound : ∀ᵐ ω ∂M.μ, vQuad k ω ^ 2 ≤
        B_v ^ 2 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by
      filter_upwards [hv_bdd k] with ω hω
      rw [← sq_abs]
      have h1 : |vQuad k ω| ^ 2 ≤ (B_v / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hω 2
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      calc |vQuad k ω| ^ 2
          ≤ (B_v / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) ^ 2 := h1
        _ = B_v ^ 2 / (((k : ℝ) + 1) ^ 2 * (Real.log ((k : ℝ) + 2)) ^ 2) := by
            rw [div_pow]
            congr 1
            exact mul_pow _ _ 2
        _ ≤ B_v ^ 2 / (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_right hk_sq (sq_nonneg _))
        _ = B_v ^ 2 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]
    have hint_lhs : Integrable (fun ω ↦ vQuad k ω ^ 2) M.μ :=
      Integrable.of_bound
        ((((hv_sm k).mono (M.ℱ.le (k + 1))).pow 2).aestronglyMeasurable)
        ((B_v / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) ^ 2)
        (by
          filter_upwards [hv_bdd k] with ω hω
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    calc ∫ ω, vQuad k ω ^ 2 ∂M.μ
        ≤ ∫ _ : Ω, (B_v ^ 2 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹) ∂M.μ :=
          integral_mono_ae hint_lhs (integrable_const _) hbound
      _ = B_v ^ 2 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2)) ^ 2)⁻¹ := by
          simp [integral_const]
  have hV_conv := martingale_exists_ae_tendsto_of_sq_summable M hV_mart
    (fun ω ↦ by simp [V]) hV_sq_int hV_step_var fun n ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left
        (summable_one_div_add_one_mul_log_sq.sum_le_tsum (Finset.range n) fun j _ ↦ ?_)
        (sq_nonneg _)
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have : 0 < Real.log ((j : ℝ) + 2) := Real.log_pos (by linarith)
      positivity
  -- Apply Kronecker's lemma with weight b_j = log(j + 2)
  have hb_weight_pos : ∀ j : ℕ, 0 < Real.log ((j : ℝ) + 2) := fun j ↦
    Real.log_pos (by linarith)
  have hb_weight_mono : Monotone (fun j : ℕ ↦ Real.log ((j : ℝ) + 2)) := fun i j hij ↦
    Real.log_le_log (by linarith) (by exact_mod_cast (by omega : i + 2 ≤ j + 2))
  have hb_weight_top : Tendsto (fun j : ℕ ↦ Real.log ((j : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
  have hlog21 :
      Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr tendsto_log_add_one_div_log_atTop
    refine h1.congr fun n ↦ ?_
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    ring_nf
  filter_upwards [hX_lil, hY_lil, hU_conv, hV_conv] with ω hXl hYl ⟨LU, hLU⟩ ⟨LV, hLV⟩
  refine ⟨hXl, hYl, ?_, ?_⟩
  · have hLU' : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        uRaw j ω / Real.log ((j : ℝ) + 2)) atTop (𝓝 LU) := by
      refine hLU.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [uRaw, uCross]
      rw [div_div]
    have hkron := kronecker_lemma_of_tendsto hb_weight_pos hb_weight_mono hb_weight_top hLU'
    have hprod := hlog21.mul hkron
    rw [one_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog2_ne : Real.log ((n : ℝ) + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hlog2_ne, one_mul, div_eq_inv_mul]
  · have hLV' : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
        vRaw j ω / Real.log ((j : ℝ) + 2)) atTop (𝓝 LV) := by
      refine hLV.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [vRaw, vQuad]
      rw [div_div]
    have hkron := kronecker_lemma_of_tendsto hb_weight_pos hb_weight_mono hb_weight_top hLV'
    have hprod := hlog21.mul hkron
    rw [one_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog2_ne : Real.log ((n : ℝ) + 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    dsimp only
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hlog2_ne, one_mul, div_eq_inv_mul]

end LogisticRegressionModel

end Papers.arxiv_2512_01790

end
