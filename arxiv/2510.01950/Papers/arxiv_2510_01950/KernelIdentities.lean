module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.Model

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Heat Kernel Eigenfunction Expansions and Operator Kernel Identities

Formalizes the Jacobi-theta and eigenfunction series expansions for `\tilde{ρ}(x, y)`, the
integral kernel representation of `Q_ρ^{1/2}`, and the covariance kernel formulas
`\mathcal{K}_ρ(x, y) = \tilde{ρ}_{2ρ}(x, y)` from Section 2.2 of Kaiyuan Cui and Fuzhou Gong
(`arXiv:2510.01950v1`).

## Main declarations

* `summable_exp_neg_dirichletEig`, `rhoTilde_eq_theta_diff`, `rhoTilde_eq_tsum_sine`
* `qHalfOp_basis_integral`, `qHalfOp_eq_integral_rhoTilde`
* `kKernel_eq_tsum_sine`, `kKernel_eq_rhoTilde_two_mul`, `kKernel_eq_theta_sum`
-/

open MeasureTheory Filter Set Real
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2510_01950

public section

/-- Summability of the Dirichlet heat-kernel eigenvalues `exp(-((k+1)π)² ρ)` for `0 < ρ`. -/
theorem summable_exp_neg_dirichletEig {ρ : ℝ} (hρ : 0 < ρ) :
    Summable fun k : ℕ ↦ Real.exp (-dirichletEig k * ρ) := by
  have h0 : 0 < π ^ 2 * ρ := mul_pos (sq_pos_of_pos pi_pos) hρ
  have hg : Summable fun k : ℕ ↦ (Real.exp (-(π ^ 2 * ρ))) ^ k :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) hg
  rw [← Real.exp_nat_mul, Real.exp_le_exp, dirichletEig_apply]
  have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  nlinarith [sq_nonneg π]

/-- Identity `\tilde{ρ}(x, y) = \frac{1}{2}(\theta_2^{\cos}(\pi\rho, \frac{y-x}{2}) -
\theta_2^{\cos}(\pi\rho, \frac{y+x}{2}))`. -/
theorem rhoTilde_eq_theta_diff {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    rhoTilde ρ x y = (Real.jacobiTheta₂Cos (π * ρ) ((y - x) / 2) -
      Real.jacobiTheta₂Cos (π * ρ) ((y + x) / 2)) / 2 := by
  have hpiρ : 0 < π * ρ := mul_pos pi_pos hρ
  rw [Real.jacobiTheta₂Cos_eq_poisson hpiρ ((y - x) / 2),
    Real.jacobiTheta₂Cos_eq_poisson hpiρ ((y + x) / 2), rhoTilde_apply]
  have hcoef : (π * ρ) ^ (-(1 / 2 : ℝ)) = 2 * (4 * π * ρ) ^ (-(1 / 2 : ℝ)) := by
    rw [show (4 * π * ρ : ℝ) = 4 * (π * ρ) by ring,
      Real.mul_rpow (by norm_num) hpiρ.le,
      show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = (2 ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num; ring
  have hsum1 : ∑' n : ℤ, Real.exp (-π * ((n : ℝ) - (y - x) / 2) ^ 2 / (π * ρ)) =
      ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) := by
    calc ∑' n : ℤ, Real.exp (-π * ((n : ℝ) - (y - x) / 2) ^ 2 / (π * ρ))
        = ∑' n : ℤ, Real.exp (-(2 * ((-n : ℤ) : ℝ) + y - x) ^ 2 / (4 * ρ)) := by
          refine tsum_congr fun n ↦ ?_
          simp only [Int.cast_neg]
          congr 1
          have hpi_ne : π ≠ 0 := pi_ne_zero
          field_simp; ring
      _ = ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) :=
          (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)))
  have hsum2 : ∑' n : ℤ, Real.exp (-π * ((n : ℝ) - (y + x) / 2) ^ 2 / (π * ρ)) =
      ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)) := by
    calc ∑' n : ℤ, Real.exp (-π * ((n : ℝ) - (y + x) / 2) ^ 2 / (π * ρ))
        = ∑' n : ℤ, Real.exp (-(2 * ((-n : ℤ) : ℝ) + y + x) ^ 2 / (4 * ρ)) := by
          refine tsum_congr fun n ↦ ?_
          simp only [Int.cast_neg]
          congr 1
          have hpi_ne : π ≠ 0 := pi_ne_zero
          field_simp; ring
      _ = ∑' n : ℤ, Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)) :=
          (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)))
  have hs1 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (4 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-((y - x) / 2)) hρ
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  have hs2 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (4 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-((y + x) / 2)) hρ
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  rw [hcoef, hsum1, hsum2, hs1.tsum_sub hs2]
  ring

/-- Eigenfunction expansion `\tilde{ρ}(x, y) = ∑_{k≥0} 2 sin((k+1)πy) sin((k+1)πx)
exp(-((k+1)π)² ρ)` (`\label{eq:kerneleq}`, L313). -/
theorem rhoTilde_eq_tsum_sine {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    rhoTilde ρ x y = ∑' k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * y) *
      Real.sin (((k : ℝ) + 1) * π * x) * Real.exp (-dirichletEig k * ρ) := by
  have hpiρ : 0 < π * ρ := mul_pos pi_pos hρ
  rw [rhoTilde_eq_theta_diff hρ x y,
    Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hpiρ ((y - x) / 2),
    Real.jacobiTheta₂Cos_eq_one_add_two_mul_tsum hpiρ ((y + x) / 2)]
  have hbd_cos : ∀ z : ℝ, Summable fun k : ℕ ↦
      Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) *
        Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * z) := fun z ↦ by
    refine Summable.of_norm_bounded (summable_exp_neg_dirichletEig hρ) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) *
          |Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * z)|
        ≤ Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-dirichletEig k * ρ) := by
          rw [mul_one, dirichletEig_apply]; push_cast; congr 1; ring
  have hdiff : (1 + 2 * ∑' k : ℕ, Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) *
        Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * ((y - x) / 2))) -
      (1 + 2 * ∑' k : ℕ, Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) *
        Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * ((y + x) / 2))) =
      2 * ∑' k : ℕ, (Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) *
          Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * ((y - x) / 2)) -
        Real.exp (-π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ)) *
          Real.cos (2 * π * ((k + 1 : ℕ) : ℝ) * ((y + x) / 2))) := by
    rw [(hbd_cos _).tsum_sub (hbd_cos _)]; ring
  rw [hdiff, mul_div_cancel_left₀ _ (by norm_num)]
  refine tsum_congr fun k ↦ ?_
  have harg1 : 2 * π * ((k + 1 : ℕ) : ℝ) * ((y - x) / 2) =
      ((k : ℝ) + 1) * π * y - ((k : ℝ) + 1) * π * x := by push_cast; ring
  have harg2 : 2 * π * ((k + 1 : ℕ) : ℝ) * ((y + x) / 2) =
      ((k : ℝ) + 1) * π * y + ((k : ℝ) + 1) * π * x := by push_cast; ring
  have hexp : -π * ((k + 1 : ℕ) : ℝ) ^ 2 * (π * ρ) = -dirichletEig k * ρ := by
    rw [dirichletEig_apply]; push_cast; ring
  rw [harg1, harg2, hexp, Real.cos_sub, Real.cos_add]
  ring

private lemma rhoTilde_abs_le_const {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    |rhoTilde ρ x y| ≤ 2 * ∑' k : ℕ, Real.exp (-dirichletEig k * ρ) := by
  rw [rhoTilde_eq_tsum_sine hρ x y]
  have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * y) *
      Real.sin (((k : ℝ) + 1) * π * x) * Real.exp (-dirichletEig k * ρ) := by
    refine Summable.of_norm_bounded ((summable_exp_neg_dirichletEig hρ).mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |Real.sin (((k : ℝ) + 1) * π * y)| * |Real.sin (((k : ℝ) + 1) * π * x)| *
          Real.exp (-dirichletEig k * ρ)
        ≤ 2 * 1 * 1 * Real.exp (-dirichletEig k * ρ) := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = 2 * Real.exp (-dirichletEig k * ρ) := by ring
  calc |∑' k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * y) *
        Real.sin (((k : ℝ) + 1) * π * x) * Real.exp (-dirichletEig k * ρ)|
      ≤ ∑' k : ℕ, ‖2 * Real.sin (((k : ℝ) + 1) * π * y) *
          Real.sin (((k : ℝ) + 1) * π * x) * Real.exp (-dirichletEig k * ρ)‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k : ℕ, 2 * Real.exp (-dirichletEig k * ρ) := by
        refine hs.norm.tsum_le_tsum (fun k ↦ ?_) ((summable_exp_neg_dirichletEig hρ).mul_left 2)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.exp_pos _)]
        calc 2 * |Real.sin (((k : ℝ) + 1) * π * y)| * |Real.sin (((k : ℝ) + 1) * π * x)| *
              Real.exp (-dirichletEig k * ρ)
            ≤ 2 * 1 * 1 * Real.exp (-dirichletEig k * ρ) := by
              gcongr <;> exact Real.abs_sin_le_one _
          _ = 2 * Real.exp (-dirichletEig k * ρ) := by ring
    _ = 2 * ∑' k : ℕ, Real.exp (-dirichletEig k * ρ) := tsum_mul_left

private lemma continuous_rhoTilde {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (Function.uncurry (rhoTilde ρ)) := by
  have heq : Function.uncurry (rhoTilde ρ) =
      fun p : ℝ × ℝ ↦ ∑' k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * p.2) *
        Real.sin (((k : ℝ) + 1) * π * p.1) * Real.exp (-dirichletEig k * ρ) := by
    ext ⟨x, y⟩; exact rhoTilde_eq_tsum_sine hρ x y
  rw [heq]
  refine continuous_tsum (fun k ↦ by fun_prop)
    ((summable_exp_neg_dirichletEig hρ).mul_left 2) fun k ⟨x, y⟩ ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (Real.exp_pos _)]
  calc 2 * |Real.sin (((k : ℝ) + 1) * π * y)| * |Real.sin (((k : ℝ) + 1) * π * x)| *
        Real.exp (-dirichletEig k * ρ)
      ≤ 2 * 1 * 1 * Real.exp (-dirichletEig k * ρ) := by gcongr <;> exact Real.abs_sin_le_one _
    _ = 2 * Real.exp (-dirichletEig k * ρ) := by ring

/-- Orthogonality relation `∫₀¹ sin((m+1)πy) sin((k+1)πy) dy = (1/2) δ_{mk}`. -/
theorem integral_dirichletSineMode_mul (m k : ℕ) :
    ∫ y in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode m y *
      TauCeti.PDE.dirichletSineMode k y = if m = k then 1 / 2 else 0 := by
  have hrepr : sineBasis.repr (sineBasis m) k =
      Real.sqrt 2 * ∫ u in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k u *
        ((sineBasis m : ℝ → ℝ) u) :=
    TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral (sineBasis m) k
  have horth : (sineBasis.repr (sineBasis m) : ℕ → ℝ) k = if k = m then 1 else 0 := by
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
  have hae : (fun u ↦ TauCeti.PDE.dirichletSineMode k u * ((sineBasis m : ℝ → ℝ) u)) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)]
      fun u ↦ TauCeti.PDE.dirichletSineMode k u *
        (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode m u) := by
    have h0 : ((sineBasis m : ℝ → ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun u ↦ Real.sqrt 2 * TauCeti.PDE.dirichletSineMode m u :=
      TauCeti.PDE.coeFn_unitIntervalSineHilbertBasis m
    have h1 : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [h1]
    filter_upwards [h0] with u hu
    rw [hu]
  have hint_eq : ∫ u in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k u * ((sineBasis m : ℝ → ℝ) u) =
      Real.sqrt 2 * ∫ u in (0 : ℝ)..1,
        TauCeti.PDE.dirichletSineMode m u * TauCeti.PDE.dirichletSineMode k u := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_congr_ae hae, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    ring
  rw [hint_eq, ← mul_assoc, Real.mul_self_sqrt (by norm_num)] at hrepr
  rw [horth] at hrepr
  split_ifs with hmk
  · subst hmk; simp only [↓reduceIte] at hrepr; linarith
  · have hkm : k ≠ m := fun h ↦ hmk h.symm
    simp only [hkm, ↓reduceIte] at hrepr; linarith

private lemma tsum_lintegral_norm_ne_top_Ioc {F : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hu : Summable u) (hbd : ∀ k y, ‖F k y‖ ≤ u k) :
    (∑' k : ℕ, ∫⁻ y in Ioc (0 : ℝ) 1, ‖F k y‖ₑ) ≠ ⊤ := by
  let uNN : ℕ → NNReal := fun k ↦ ⟨u k, hu_nn k⟩
  have hle : ∑' k : ℕ, ∫⁻ y in Ioc (0 : ℝ) 1, ‖F k y‖ₑ ≤ ∑' k : ℕ, (uNN k : ENNReal) := by
    refine tsum_le_tsum fun k ↦ ?_
    calc ∫⁻ y in Ioc (0 : ℝ) 1, ‖F k y‖ₑ
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (u k) := by
          refine lintegral_mono fun y ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hbd k y)
      _ = ENNReal.ofReal (u k) * volume (Ioc (0 : ℝ) 1) := setLIntegral_const _ _
      _ = (uNN k : ENNReal) := by
          rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
            ENNReal.ofReal_eq_coe_nnreal (hu_nn k)]
          rfl
  refine ne_top_of_le_ne_top ?_ hle
  rw [ENNReal.tsum_coe_ne_top_iff_summable]
  exact NNReal.summable_coe.mp hu

/-- Eigenfunction relation `∫₀¹ \tilde{ρ}(x, y) (√2 sin((k+1)πy)) dy =
exp(-((k+1)π)² ρ) √2 sin((k+1)πx)` (`\label{eq:ope}`, L428). -/
theorem qHalfOp_basis_integral {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) (x : ℝ) :
    ∫ y in (0 : ℝ)..1, rhoTilde ρ x y * (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k y) =
      Real.exp (-dirichletEig k * ρ) * (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k x) := by
  have heq : (fun y ↦ rhoTilde ρ x y * (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k y)) =
      fun y ↦ ∑' m : ℕ, 2 * Real.sqrt 2 * TauCeti.PDE.dirichletSineMode m x *
        Real.exp (-dirichletEig m * ρ) *
        (TauCeti.PDE.dirichletSineMode m y * TauCeti.PDE.dirichletSineMode k y) := by
    ext y
    rw [rhoTilde_eq_tsum_sine hρ x y, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    simp only [TauCeti.PDE.dirichletSineMode_apply]; ring
  rw [heq]
  let F : ℕ → ℝ → ℝ := fun m y ↦ 2 * Real.sqrt 2 * TauCeti.PDE.dirichletSineMode m x *
    Real.exp (-dirichletEig m * ρ) *
    (TauCeti.PDE.dirichletSineMode m y * TauCeti.PDE.dirichletSineMode k y)
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) (volume.restrict (Ioc 0 1)) := fun m ↦ by
    have hcont : Continuous (F m) := by
      simp only [F, TauCeti.PDE.dirichletSineMode_apply]; fun_prop
    exact hcont.aestronglyMeasurable
  let u : ℕ → ℝ := fun m ↦ 2 * Real.sqrt 2 * Real.exp (-dirichletEig m * ρ)
  have hu : Summable u := (summable_exp_neg_dirichletEig hρ).mul_left _
  have hbd : ∀ m y, ‖F m y‖ ≤ u m := fun m y ↦ by
    simp only [F, u, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      TauCeti.PDE.dirichletSineMode_apply]
    calc |2| * Real.sqrt 2 * |Real.sin (((m : ℝ) + 1) * π * x)| *
          Real.exp (-dirichletEig m * ρ) *
          (|Real.sin (((m : ℝ) + 1) * π * y)| * |Real.sin (((k : ℝ) + 1) * π * y)|)
        ≤ 2 * Real.sqrt 2 * 1 * Real.exp (-dirichletEig m * ρ) * (1 * 1) := by
          gcongr
          · norm_num
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = 2 * Real.sqrt 2 * Real.exp (-dirichletEig m * ρ) := by ring
  have hlin := tsum_lintegral_norm_ne_top_Ioc (fun m ↦ by positivity) hu hbd
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_tsum hF_meas hlin]
  have hterm : (fun m : ℕ ↦ ∫ y in Ioc (0 : ℝ) 1, F m y) =
      fun m : ℕ ↦ if m = k then
        Real.exp (-dirichletEig k * ρ) * (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k x)
      else 0 := by
    ext m
    simp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_dirichletSineMode_mul m k]
    split_ifs with hmk
    · subst hmk; ring
    · rw [mul_zero]
  rw [hterm, tsum_ite_eq]

/-- Kernel representation of `qHalfOp`: `(Q_ρ^{1/2} φ)(x) = ∫₀¹ \tilde{ρ}(x, y) φ(y) dy` a.e. on
`(0, 1)` for `0 < ρ` (`\label{eq:ope}`, L424). -/
theorem qHalfOp_eq_integral_rhoTilde {ρ : ℝ} (hρ : 0 < ρ) (φ : StateSpace) :
    (qHalfOp ρ φ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∫ y in (0 : ℝ)..1, rhoTilde ρ x y * (φ : ℝ → ℝ) y := by
  let C : ℝ := 2 * ∑' k : ℕ, Real.exp (-dirichletEig k * ρ)
  have hC : ∀ x y : ℝ, |rhoTilde ρ x y| ≤ C := rhoTilde_abs_le_const hρ
  have hrho_cont : Continuous (Function.uncurry (rhoTilde ρ)) := continuous_rhoTilde hρ
  have hφ_iInt : Integrable (fun y ↦ (φ : ℝ → ℝ) y) (volume.restrict (Ioc 0 1)) := by
    have h1 : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [h1]
    exact (Lp.memLp φ).integrable (by norm_num)
  let gFun : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..1, rhoTilde ρ x y * (φ : ℝ → ℝ) y
  have hg_cont : Continuous gFun := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    have h1 : ContinuousAt (fun x ↦ ∫ y in Ioc (0 : ℝ) 1, rhoTilde ρ x y * (φ : ℝ → ℝ) y) x₀ := by
      refine MeasureTheory.continuousAt_of_dominated (bound := fun y ↦ C * |(φ : ℝ → ℝ) y|)
        ?_ ?_ (hφ_iInt.abs.const_mul C) ?_
      · filter_upwards with x
        refine AEStronglyMeasurable.mul ?_ hφ_iInt.aestronglyMeasurable
        exact (hrho_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards with x
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hC x y) (abs_nonneg _)
      · filter_upwards with y
        exact ((hrho_cont.comp (continuous_id.prodMk continuous_const)).mul
          continuous_const).continuousAt
    simpa only [gFun, intervalIntegral.integral_of_le zero_le_one] using h1
  have hg_memLp : MemLp gFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hbd : ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖gFun x‖ ≤ C * ∫ y in Ioc (0 : ℝ) 1, |(φ : ℝ → ℝ) y| := fun x _ ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [gFun]
      rw [intervalIntegral.integral_of_le zero_le_one]
      calc |∫ y in Ioc (0 : ℝ) 1, rhoTilde ρ x y * (φ : ℝ → ℝ) y|
          ≤ ∫ y in Ioc (0 : ℝ) 1, |rhoTilde ρ x y * (φ : ℝ → ℝ) y| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y in Ioc (0 : ℝ) 1, C * |(φ : ℝ → ℝ) y| := by
            refine integral_mono ?_ (hφ_iInt.abs.const_mul C) fun y ↦ ?_
            · refine Integrable.abs ?_
              refine hφ_iInt.bdd_mul ?_ (Filter.Eventually.of_forall fun y ↦ hC x y)
              exact (hrho_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC x y) (abs_nonneg _)
        _ = C * ∫ y in Ioc (0 : ℝ) 1, |(φ : ℝ → ℝ) y| := integral_const_mul _ _
    refine MemLp.of_bound hg_cont.aestronglyMeasurable
      (C * ∫ y in Ioc (0 : ℝ) 1, |(φ : ℝ → ℝ) y|) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hbd x hx
  let g : StateSpace := hg_memLp.toLp gFun
  have hg_coe : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] gFun :=
    MemLp.coeFn_toLp hg_memLp
  have hrepr : ∀ k : ℕ, sineBasis.repr g k = sineBasis.repr (qHalfOp ρ φ) k := fun k ↦ by
    have hrhs : sineBasis.repr (qHalfOp ρ φ) k =
        Real.exp (-dirichletEig k * ρ) * sineBasis.repr φ k := by
      rw [qHalfOp_def, HilbertBasis.repr_spectralMultiplier, max_eq_left hρ.le]
    have hlhs : sineBasis.repr g k =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * gFun x := by
      rw [TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral g k]
      congr 1
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      have h1 : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hg_coe] with x hx
      rw [hx]
    rw [hrhs, hlhs]
    have hprod_int : Integrable (Function.uncurry fun x y ↦
        TauCeti.PDE.dirichletSineMode k x * (rhoTilde ρ x y * (φ : ℝ → ℝ) y))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      let μ := volume.restrict (Ioc (0 : ℝ) 1)
      have hc : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := integrableOn_const (by simp)
      have hφ_prod : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * (C * |(φ : ℝ → ℝ) p.2|))
          (μ.prod μ) :=
        hc.mul_prod (hφ_iInt.abs.const_mul C)
      refine Integrable.mono' hφ_prod ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ ?_
        · exact ((by simp only [TauCeti.PDE.dirichletSineMode_apply]; fun_prop :
            Continuous fun p : ℝ × ℝ ↦ TauCeti.PDE.dirichletSineMode k p.1)).aestronglyMeasurable
        · exact AEStronglyMeasurable.mul hrho_cont.aestronglyMeasurable
            (hφ_iInt.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
      · filter_upwards with ⟨x, y⟩
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, one_mul]
        calc |TauCeti.PDE.dirichletSineMode k x| * (|rhoTilde ρ x y| * |(φ : ℝ → ℝ) y|)
            ≤ 1 * (C * |(φ : ℝ → ℝ) y|) := by
              gcongr
              · rw [TauCeti.PDE.dirichletSineMode_apply]; exact Real.abs_sin_le_one _
              · exact hC x y
          _ = C * |(φ : ℝ → ℝ) y| := one_mul _
    calc Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * gFun x
        = Real.sqrt 2 * ∫ x in Ioc (0 : ℝ) 1,
            ∫ y in Ioc (0 : ℝ) 1,
              TauCeti.PDE.dirichletSineMode k x * (rhoTilde ρ x y * (φ : ℝ → ℝ) y) := by
            congr 1
            rw [intervalIntegral.integral_of_le zero_le_one]
            refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            simp only [gFun, intervalIntegral.integral_of_le zero_le_one, integral_const_mul]
      _ = Real.sqrt 2 * ∫ y in Ioc (0 : ℝ) 1,
            ∫ x in Ioc (0 : ℝ) 1,
              TauCeti.PDE.dirichletSineMode k x * (rhoTilde ρ x y * (φ : ℝ → ℝ) y) := by
            congr 1; exact integral_integral_swap hprod_int
      _ = ∫ y in (0 : ℝ)..1,
            (∫ x in (0 : ℝ)..1, rhoTilde ρ y x *
              (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k x)) * (φ : ℝ → ℝ) y := by
            rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
            rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const,
              ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            rw [rhoTilde_symm ρ y x]; ring
      _ = ∫ y in (0 : ℝ)..1,
            (Real.exp (-dirichletEig k * ρ) *
              (Real.sqrt 2 * TauCeti.PDE.dirichletSineMode k y)) * (φ : ℝ → ℝ) y := by
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            rw [qHalfOp_basis_integral hρ k y]
      _ = Real.exp (-dirichletEig k * ρ) * sineBasis.repr φ k := by
            rw [TauCeti.PDE.unitIntervalSineHilbertBasis_repr_eq_intervalIntegral φ k,
              ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            ring
  have hsq_eq : qHalfOp ρ φ = g := sineBasis.repr.injective (by ext k; exact (hrepr k).symm)
  rw [hsq_eq]
  exact hg_coe

/-- Eigenfunction series for covariance kernel `\mathcal{K}(x, y)` (`\label{eq:cova}`, L382). -/
theorem kKernel_eq_tsum_sine {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    kKernel ρ x y = ∑' k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * x) *
      Real.sin (((k : ℝ) + 1) * π * y) * Real.exp (-2 * dirichletEig k * ρ) := by
  rw [kKernel_apply]
  have heq : (fun z ↦ rhoTilde ρ x z * rhoTilde ρ z y) =
      fun z ↦ ∑' k : ℕ, 2 * Real.sin (((k : ℝ) + 1) * π * x) *
        Real.exp (-dirichletEig k * ρ) *
        (Real.sin (((k : ℝ) + 1) * π * z) * rhoTilde ρ z y) := by
    ext z
    rw [rhoTilde_eq_tsum_sine hρ x z, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    ring
  rw [heq]
  let C : ℝ := 2 * ∑' k : ℕ, Real.exp (-dirichletEig k * ρ)
  have hC : ∀ z, |rhoTilde ρ z y| ≤ C := fun z ↦ rhoTilde_abs_le_const hρ z y
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  let F : ℕ → ℝ → ℝ := fun k z ↦ 2 * Real.sin (((k : ℝ) + 1) * π * x) *
    Real.exp (-dirichletEig k * ρ) * (Real.sin (((k : ℝ) + 1) * π * z) * rhoTilde ρ z y)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Ioc 0 1)) := fun k ↦ by
    have hcont2 : Continuous fun z : ℝ ↦ rhoTilde ρ z y :=
      (continuous_rhoTilde hρ).comp (continuous_id.prodMk continuous_const)
    have hcont : Continuous (F k) := by
      refine Continuous.mul (by fun_prop)
        ((by fun_prop : Continuous fun z : ℝ ↦ Real.sin (((k : ℝ) + 1) * π * z)).mul hcont2)
    exact hcont.aestronglyMeasurable
  let u : ℕ → ℝ := fun k ↦ (2 * C) * Real.exp (-dirichletEig k * ρ)
  have hu : Summable u := (summable_exp_neg_dirichletEig hρ).mul_left _
  have hbd : ∀ k z, ‖F k z‖ ≤ u k := fun k z ↦ by
    simp only [F, u, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |Real.sin (((k : ℝ) + 1) * π * x)| * Real.exp (-dirichletEig k * ρ) *
          (|Real.sin (((k : ℝ) + 1) * π * z)| * |rhoTilde ρ z y|)
        ≤ 2 * 1 * Real.exp (-dirichletEig k * ρ) * (1 * C) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
          · exact hC z
      _ = 2 * C * Real.exp (-dirichletEig k * ρ) := by ring
  have hlin := tsum_lintegral_norm_ne_top_Ioc (fun k ↦ by positivity) hu hbd
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_tsum hF_meas hlin]
  refine tsum_congr fun k ↦ ?_
  have hk_int : ∫ z in Ioc (0 : ℝ) 1, Real.sin (((k : ℝ) + 1) * π * z) * rhoTilde ρ z y =
      Real.exp (-dirichletEig k * ρ) * Real.sin (((k : ℝ) + 1) * π * y) := by
    have hbas := qHalfOp_basis_integral hρ k y
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : Real.sqrt 2 * ∫ z in (0 : ℝ)..1, rhoTilde ρ y z *
          TauCeti.PDE.dirichletSineMode k z =
        Real.sqrt 2 * (Real.exp (-dirichletEig k * ρ) *
          TauCeti.PDE.dirichletSineMode k y) := by
      rw [← intervalIntegral.integral_const_mul]
      simpa [mul_left_comm, mul_assoc] using hbas
    have h2 := mul_left_cancel₀ hsqrt_ne h1
    rw [intervalIntegral.integral_of_le zero_le_one] at h2
    refine Eq.trans ?_ h2
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [rhoTilde_symm ρ z y, TauCeti.PDE.dirichletSineMode_apply, mul_comm]
  simp only [F, integral_const_mul, hk_int]
  calc 2 * Real.sin (((k : ℝ) + 1) * π * x) * Real.exp (-dirichletEig k * ρ) *
        (Real.exp (-dirichletEig k * ρ) * Real.sin (((k : ℝ) + 1) * π * y))
      = 2 * Real.sin (((k : ℝ) + 1) * π * x) * Real.sin (((k : ℝ) + 1) * π * y) *
          (Real.exp (-dirichletEig k * ρ) * Real.exp (-dirichletEig k * ρ)) := by ring
    _ = 2 * Real.sin (((k : ℝ) + 1) * π * x) * Real.sin (((k : ℝ) + 1) * π * y) *
          Real.exp (-2 * dirichletEig k * ρ) := by
        rw [← Real.exp_add]
        congr 2; ring

/-- Semigroup identity `\mathcal{K}_ρ(x, y) = \tilde{ρ}_{2ρ}(x, y)` (`\label{eq:cova}`, L383). -/
theorem kKernel_eq_rhoTilde_two_mul {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    kKernel ρ x y = rhoTilde (2 * ρ) x y := by
  rw [kKernel_eq_tsum_sine hρ x y, rhoTilde_eq_tsum_sine (by positivity : 0 < 2 * ρ) x y]
  refine tsum_congr fun k ↦ ?_
  calc 2 * Real.sin (((k : ℝ) + 1) * π * x) * Real.sin (((k : ℝ) + 1) * π * y) *
        Real.exp (-2 * dirichletEig k * ρ)
      = 2 * Real.sin (((k : ℝ) + 1) * π * y) * Real.sin (((k : ℝ) + 1) * π * x) *
          Real.exp (-dirichletEig k * (2 * ρ)) := by
        rw [show (-2 * dirichletEig k * ρ : ℝ) = -dirichletEig k * (2 * ρ) by ring]
        ring

/-- Gaussian series representation of `\mathcal{K}(x, y)` (`\label{eq:cova}`, L383). -/
theorem kKernel_eq_theta_sum {ρ : ℝ} (hρ : 0 < ρ) (x y : ℝ) :
    kKernel ρ x y = (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
      ∑' n : ℤ, (Real.exp (-(2 * (n : ℝ) + y - x) ^ 2 / (8 * ρ)) -
        Real.exp (-(2 * (n : ℝ) + y + x) ^ 2 / (8 * ρ))) := by
  rw [kKernel_eq_rhoTilde_two_mul hρ x y, rhoTilde_apply,
    show (4 * π * (2 * ρ) : ℝ) = 8 * π * ρ by ring]
  simp only [show (4 * (2 * ρ) : ℝ) = 8 * ρ by ring]

end

end Papers.arxiv_2510_01950
