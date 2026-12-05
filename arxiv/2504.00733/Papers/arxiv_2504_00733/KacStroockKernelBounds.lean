module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Exponential Kernel and Multi-Coordinate Induction Bounds

Supporting kernel measurability, boundedness, $1$-dimensional exponential-kernel $L^1$ estimates,
Cauchy–Schwarz pairing bounds, and multi-coordinate Fubini/Minkowski induction bounds for
Section 3.2 (, lines 494–636) of Xavier Bardina and Salim Boukfal,
*Weak convergence of stochastic integrals* (`arXiv:2504.00733`).

## Main declarations

* `Papers.arxiv_2504_00733.kacStroockKernel_jointly_measurable`,
  `Papers.arxiv_2504_00733.kacStroockKernel_bdd_on_box`:
  Joint measurability and uniform box bound for the $d$-parameter Kac–Stroock kernel.
* `Papers.arxiv_2504_00733.symmExpKernel1D`,
  `Papers.arxiv_2504_00733.integral_symmExpKernel1D_le`,
  `Papers.arxiv_2504_00733.lintegral_symmExpKernel1D_le_of_integral_le`:
  $1$-dimensional symmetric exponential kernel $(x y)^{(d-1)/2} e^{-2 n S_i |y - x|}$ and its
  row-integral upper bound.
* `Papers.arxiv_2504_00733.lintegral_mFold_multiCoord_le`:
  Multi-coordinate $2r$-fold product integral bound over $(s, t]^{2r}$ via coordinate-wise
  Fubini–Tonelli, Minkowski's integral inequality, and Cauchy–Schwarz pairing.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Section 3.2, Propositions 3.2 & 3.3 (lines 494–636): `symmExpKernel1D`,
    `integral_symmExpKernel1D_le`, `lintegral_mFold_multiCoord_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_00733

section KacStroockKernelBounds

variable {d : ℕ}

lemma kacStroockKernel_jointly_measurable {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ → (Fin d → ℝ) → Ω → ℕ}
    (hN_meas : ∀ n : ℕ, 1 ≤ n → Measurable (Function.uncurry (N n)))
    {n : ℕ} (hn : 1 ≤ n) :
    Measurable (Function.uncurry (kacStroockKernel N n)) := by
  have h1 : Measurable (fun p : (Fin d → ℝ) × Ω ↦
      (n : ℝ) ^ ((d : ℝ) / 2) * (∏ i : Fin d, p.1 i) ^ (((d : ℝ) - 1) / 2)) :=
    measurable_const.mul ((Finset.measurable_prod _ fun i _ ↦
      (continuous_apply i).measurable.comp measurable_fst).pow_const _)
  exact h1.mul (Measurable.const_pow (hN_meas n hn) (-1 : ℝ))

lemma kacStroockKernel_bdd_on_box {Ω : Type*}
    (hd : 1 ≤ d) (T : Fin d → ℝ) (N : ℕ → (Fin d → ℝ) → Ω → ℕ) (n : ℕ) :
    ∃ B : ℝ, ∀ u ∈ paramBox T, ∀ ω : Ω, |kacStroockKernel N n u ω| ≤ B := by
  let B : ℝ := (n : ℝ) ^ ((d : ℝ) / 2) *
    (∏ i : Fin d, max 1 (T i)) ^ (((d : ℝ) - 1) / 2)
  refine ⟨B, fun u hu ω ↦ ?_⟩
  have hu_nn : ∀ i : Fin d, 0 ≤ u i := fun i ↦ ((mem_paramBox_iff.mp hu) i).1
  have hu_le : ∀ i : Fin d, u i ≤ max 1 (T i) := fun i ↦
    ((mem_paramBox_iff.mp hu) i).2.trans (le_max_right _ _)
  have hexp_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith
  rw [kacStroockKernel_def]
  dsimp only [B]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    abs_of_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hu_nn i) _),
    abs_pow, abs_neg, abs_one, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Finset.prod_nonneg fun i _ ↦ hu_nn i)
    (Finset.prod_le_prod₀ (fun i _ ↦ hu_nn i) fun i _ ↦ hu_le i)
    hexp_nn) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- The $1$-dimensional symmetric exponential kernel
$K_{n, S_i, d}(x, y) = (x y)^{(d - 1)/2} \exp(-2 n S_i |y - x|)$ appearing after pairing
sorted coordinates in Proposition 3.2 of `arXiv:2504.00733`. -/
def symmExpKernel1D (n : ℕ) (S_i : ℝ) (d : ℕ) (x y : ℝ) : ℝ :=
  (x * y) ^ (((d : ℝ) - 1) / 2) * Real.exp (-2 * (n : ℝ) * S_i * |y - x|)

/-- Definitional expansion of `symmExpKernel1D`. -/
theorem symmExpKernel1D_def (n : ℕ) (S_i : ℝ) (d : ℕ) (x y : ℝ) :
    symmExpKernel1D n S_i d x y =
      (x * y) ^ (((d : ℝ) - 1) / 2) * Real.exp (-2 * (n : ℝ) * S_i * |y - x|) := rfl

lemma symmExpKernel1D_nonneg {n d : ℕ} {S_i x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ symmExpKernel1D n S_i d x y :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg hx hy) _) (Real.exp_pos _).le

private lemma symmExpKernel1D_comm (n : ℕ) (S_i : ℝ) (d : ℕ) (x y : ℝ) :
    symmExpKernel1D n S_i d x y = symmExpKernel1D n S_i d y x := by
  simp only [symmExpKernel1D, mul_comm x y, abs_sub_comm]

lemma measurable_symmExpKernel1D {α : Type*} [MeasurableSpace α]
    (n : ℕ) (S_i : ℝ) (d : ℕ) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ symmExpKernel1D n S_i d (f a) (g a)) :=
  ((hf.mul hg).pow_const _).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul (hg.sub hf).norm))

lemma integral_symmExpKernel1D_le {n d : ℕ} (hn : 1 ≤ n)
    {s_i t_i S_i M_pow x : ℝ} (hs : 0 ≤ s_i) (hst : s_i ≤ t_i)
    (hS : 0 < S_i) (hM_nn : 0 ≤ M_pow) (hx : x ∈ Set.Ioc s_i t_i)
    (hM_pow : ∀ y ∈ Set.Ioc s_i t_i, (x * y) ^ (((d : ℝ) - 1) / 2) ≤ M_pow) :
    ∫ y in Set.Ioc s_i t_i, symmExpKernel1D n S_i d x y ≤ M_pow / ((n : ℝ) * S_i) := by
  let c : ℝ := 2 * (n : ℝ) * S_i
  have hc_pos : 0 < c := by have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  have hpow_le : ∀ y ∈ Set.Ioc s_i t_i,
      symmExpKernel1D n S_i d x y ≤ M_pow * Real.exp (-c * |y - x|) := fun y hy ↦ by
    have hexp_eq : Real.exp (-2 * (n : ℝ) * S_i * |y - x|) = Real.exp (-c * |y - x|) := by
      congr 1; dsimp [c]; ring
    rw [symmExpKernel1D, hexp_eq]
    exact mul_le_mul_of_nonneg_right (hM_pow y hy) (Real.exp_pos _).le
  have hint_exp : IntegrableOn (fun y ↦ Real.exp (-c * |y - x|)) (Set.Ioc s_i t_i) volume :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const).abs)).integrableOn_Ioc
  have hint_ker : IntegrableOn (fun y ↦ symmExpKernel1D n S_i d x y) (Set.Ioc s_i t_i) volume :=
    ((hint_exp.const_mul M_pow).mono'
      (measurable_symmExpKernel1D n S_i d measurable_const measurable_id).aestronglyMeasurable
      (by rw [ae_restrict_iff' measurableSet_Ioc]
          exact Filter.Eventually.of_forall fun y hy ↦ by
            rw [Real.norm_of_nonneg (symmExpKernel1D_nonneg (hs.trans hx.1.le) (hs.trans hy.1.le))]
            exact hpow_le y hy))
  rw [← intervalIntegral.integral_of_le hst]
  have hmono_int : ∫ y in s_i..t_i, symmExpKernel1D n S_i d x y ≤
      M_pow * ∫ y in s_i..t_i, Real.exp (-c * |y - x|) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_of_le hst]
    exact setIntegral_mono_on hint_ker (hint_exp.const_mul _) measurableSet_Ioc hpow_le
  have hsplit : ∫ y in s_i..t_i, Real.exp (-c * |y - x|) =
      (∫ y in s_i..x, Real.exp (-c * |y - x|)) + ∫ y in x..t_i, Real.exp (-c * |y - x|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const).abs)).intervalIntegrable _ _)
      ((Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_id.sub continuous_const).abs)).intervalIntegrable _ _)).symm
  have hleft : ∫ y in s_i..x, Real.exp (-c * |y - x|) ≤ 1 / c := by
    have hcongr :
        ∫ y in s_i..x, Real.exp (-c * |y - x|) = ∫ y in s_i..x, Real.exp (c * y - c * x) := by
      rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]; congr 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := s_i) (b := x) (f := fun y ↦ Real.exp (c * y - c * x) / c)
      (f' := fun y ↦ Real.exp (c * y - c * x))
      (fun y _ ↦ by
        have hd1 : HasDerivAt (fun z ↦ c * z - c * x) c y := by
          simpa using ((hasDerivAt_id y).const_mul c).sub_const (c * x)
        simpa [mul_comm, div_eq_mul_inv, hc_pos.ne'] using
          ((Real.hasDerivAt_exp (c * y - c * x)).comp y hd1).div_const c)
      ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _)
    rw [hcongr, hftc]
    have hnn : 0 ≤ Real.exp (c * s_i - c * x) / c := div_nonneg (Real.exp_pos _).le hc_pos.le
    simp only [sub_self, Real.exp_zero]; linarith
  have hright : ∫ y in x..t_i, Real.exp (-c * |y - x|) ≤ 1 / c := by
    have hcongr :
        ∫ y in x..t_i, Real.exp (-c * |y - x|) = ∫ y in x..t_i, Real.exp (c * x - c * y) := by
      rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]; congr 1; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := x) (b := t_i) (f := fun y ↦ -(Real.exp (c * x - c * y) / c))
      (f' := fun y ↦ Real.exp (c * x - c * y))
      (fun y _ ↦ by
        have hd1 : HasDerivAt (fun z ↦ c * x - c * z) (-c) y := by
          simpa using (((hasDerivAt_id y).const_mul c).const_sub (c * x))
        have hd3 := ((Real.hasDerivAt_exp (c * x - c * y)).comp y hd1).neg.div_const c
        simpa [mul_comm, div_eq_mul_inv, hc_pos.ne'] using hd3)
      ((Real.continuous_exp.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [hcongr, hftc]
    have hnn : 0 ≤ Real.exp (c * x - c * t_i) / c := div_nonneg (Real.exp_pos _).le hc_pos.le
    simp only [sub_self, Real.exp_zero]; linarith
  have hsum_le : ∫ y in s_i..t_i, Real.exp (-c * |y - x|) ≤ 1 / ((n : ℝ) * S_i) := by
    rw [hsplit]
    calc (∫ y in s_i..x, Real.exp (-c * |y - x|)) + ∫ y in x..t_i, Real.exp (-c * |y - x|)
        ≤ 1 / c + 1 / c := add_le_add hleft hright
      _ = 1 / ((n : ℝ) * S_i) := by dsimp [c]; field_simp [hc_pos.ne']; ring
  calc ∫ y in s_i..t_i, symmExpKernel1D n S_i d x y
      ≤ M_pow * ∫ y in s_i..t_i, Real.exp (-c * |y - x|) := hmono_int
    _ ≤ M_pow * (1 / ((n : ℝ) * S_i)) := mul_le_mul_of_nonneg_left hsum_le hM_nn
    _ = M_pow / ((n : ℝ) * S_i) := by ring

lemma lintegral_symmExpKernel1D_le_of_integral_le {n d_dim : ℕ}
    {s_i t_i S_i C₁ : ℝ} (hs : 0 ≤ s_i)
    (hint_on : ∀ x ∈ Set.Ioc s_i t_i,
      IntegrableOn (fun y ↦ symmExpKernel1D n S_i d_dim x y) (Set.Ioc s_i t_i) volume)
    (hker_int : ∀ x ∈ Set.Ioc s_i t_i,
      ∫ y in Set.Ioc s_i t_i, symmExpKernel1D n S_i d_dim x y ≤ C₁) :
    ∀ x ∈ Set.Ioc s_i t_i,
      ∫⁻ y in Set.Ioc s_i t_i, ENNReal.ofReal (symmExpKernel1D n S_i d_dim x y) ≤
        ENNReal.ofReal C₁ := by
  intro x hx
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_on x hx) (by
    change ∀ᵐ y ∂(volume.restrict (Set.Ioc s_i t_i)), 0 ≤ symmExpKernel1D n S_i d_dim x y
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun y hy ↦
      symmExpKernel1D_nonneg (hs.trans hx.1.le) (hs.trans hy.1.le))]
  exact ENNReal.ofReal_le_ofReal (hker_int x hx)

private lemma ae_prod_mem_Ioc {s_i t_i : ℝ} :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc s_i t_i)).prod (volume.restrict (Set.Ioc s_i t_i))),
      p.1 ∈ Set.Ioc s_i t_i ∧ p.2 ∈ Set.Ioc s_i t_i := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioc s_i t_i ∧ p.2 ∈ Set.Ioc s_i t_i} :=
    (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_Ioc.preimage measurable_snd)
  have hae1 : ∀ᵐ x ∂(volume.restrict (Set.Ioc s_i t_i)), x ∈ Set.Ioc s_i t_i :=
    ae_restrict_mem measurableSet_Ioc
  exact (Measure.ae_prod_iff_ae_ae hm).mpr (hae1.mono fun x hx ↦ hae1.mono fun y hy ↦ ⟨hx, hy⟩)

private lemma lintegral_pair_symmExpKernel1D_cs_le {n d_dim : ℕ}
    {s_i t_i S_i C₁ : ℝ} (hs : 0 ≤ s_i)
    (hker_lint : ∀ x ∈ Set.Ioc s_i t_i,
      ∫⁻ y in Set.Ioc s_i t_i, ENNReal.ofReal (symmExpKernel1D n S_i d_dim x y) ≤
        ENNReal.ofReal C₁)
    {f₁ f₂ : ℝ → ℝ} (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x) :
    let μ_i := volume.restrict (Set.Ioc s_i t_i)
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f₁ p.1 * symmExpKernel1D n S_i d_dim p.1 p.2 * f₂ p.2)
      ∂(μ_i.prod μ_i) ≤
      ENNReal.ofReal C₁ *
        (∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) *
        (∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by
  intro μ_i
  let K := symmExpKernel1D n S_i d_dim
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) :=
    measurable_symmExpKernel1D n S_i d_dim measurable_fst measurable_snd
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f₁ p.1 * Real.sqrt (K p.1 p.2))
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f₂ p.2 * Real.sqrt (K p.1 p.2))
  have hFG_eq : ∀ᵐ p ∂(μ_i.prod μ_i),
      ENNReal.ofReal (f₁ p.1 * K p.1 p.2 * f₂ p.2) = F p * G p := by
    filter_upwards [ae_prod_mem_Ioc] with p ⟨hp1, hp2⟩
    have hK_nn : 0 ≤ K p.1 p.2 :=
      symmExpKernel1D_nonneg (hs.trans hp1.1.le) (hs.trans hp2.1.le)
    rw [← ENNReal.ofReal_mul (mul_nonneg (hf₁_nn p.1) (Real.sqrt_nonneg _))]
    congr 1
    calc f₁ p.1 * K p.1 p.2 * f₂ p.2
        = f₁ p.1 * (Real.sqrt (K p.1 p.2) * Real.sqrt (K p.1 p.2)) * f₂ p.2 := by
          rw [Real.mul_self_sqrt hK_nn]
      _ = (f₁ p.1 * Real.sqrt (K p.1 p.2)) * (f₂ p.2 * Real.sqrt (K p.1 p.2)) := by ring
  have hF_meas : AEMeasurable F (μ_i.prod μ_i) :=
    ((hf₁_meas.comp measurable_fst).mul hK_meas.sqrt).ennreal_ofReal.aemeasurable
  have hG_meas : AEMeasurable G (μ_i.prod μ_i) :=
    ((hf₂_meas.comp measurable_snd).mul hK_meas.sqrt).ennreal_ofReal.aemeasurable
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ_i.prod μ_i)
    Real.HolderConjugate.two_two hF_meas hG_meas
  have hF_sq : ∫⁻ p : ℝ × ℝ, F p ^ (2 : ℝ) ∂(μ_i.prod μ_i) ≤
      ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i := by
    have hcongr : ∫⁻ p : ℝ × ℝ, F p ^ (2 : ℝ) ∂(μ_i.prod μ_i) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f₁ p.1 ^ 2 * K p.1 p.2) ∂(μ_i.prod μ_i) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_prod_mem_Ioc] with p ⟨hp1, hp2⟩
      have hK_nn : 0 ≤ K p.1 p.2 :=
        symmExpKernel1D_nonneg (hs.trans hp1.1.le) (hs.trans hp2.1.le)
      dsimp only [F]
      rw [ENNReal.rpow_two, sq,
        ← ENNReal.ofReal_mul (mul_nonneg (hf₁_nn p.1) (Real.sqrt_nonneg _))]
      congr 1
      calc (f₁ p.1 * Real.sqrt (K p.1 p.2)) * (f₁ p.1 * Real.sqrt (K p.1 p.2))
          = f₁ p.1 ^ 2 * (Real.sqrt (K p.1 p.2) * Real.sqrt (K p.1 p.2)) := by ring
        _ = f₁ p.1 ^ 2 * K p.1 p.2 := by rw [Real.mul_self_sqrt hK_nn]
    rw [hcongr,
      lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f₁ p.1 ^ 2 * K p.1 p.2))
        (((hf₁_meas.comp measurable_fst).pow_const 2).mul hK_meas).ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp_rw [ENNReal.ofReal_mul (sq_nonneg (f₁ x))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (ENNReal.ofReal C₁)]
    exact mul_le_mul_of_nonneg_left (hker_lint x hx) bot_le
  have hG_sq : ∫⁻ p : ℝ × ℝ, G p ^ (2 : ℝ) ∂(μ_i.prod μ_i) ≤
      ENNReal.ofReal C₁ * ∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i := by
    have hcongr : ∫⁻ p : ℝ × ℝ, G p ^ (2 : ℝ) ∂(μ_i.prod μ_i) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f₂ p.2 ^ 2 * K p.2 p.1) ∂(μ_i.prod μ_i) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_prod_mem_Ioc] with p ⟨hp1, hp2⟩
      have hK_nn : 0 ≤ K p.1 p.2 :=
        symmExpKernel1D_nonneg (hs.trans hp1.1.le) (hs.trans hp2.1.le)
      dsimp only [G, K]
      rw [ENNReal.rpow_two, sq,
        ← ENNReal.ofReal_mul (mul_nonneg (hf₂_nn p.2) (Real.sqrt_nonneg _))]
      congr 1
      calc (f₂ p.2 * Real.sqrt (symmExpKernel1D n S_i d_dim p.1 p.2)) *
              (f₂ p.2 * Real.sqrt (symmExpKernel1D n S_i d_dim p.1 p.2))
          = f₂ p.2 ^ 2 * (Real.sqrt (symmExpKernel1D n S_i d_dim p.1 p.2) *
              Real.sqrt (symmExpKernel1D n S_i d_dim p.1 p.2)) := by ring
        _ = f₂ p.2 ^ 2 * symmExpKernel1D n S_i d_dim p.2 p.1 := by
            rw [Real.mul_self_sqrt hK_nn, symmExpKernel1D_comm]
    rw [hcongr,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f₂ p.2 ^ 2 * K p.2 p.1))
        (((hf₂_meas.comp measurable_snd).pow_const 2).mul
          (measurable_symmExpKernel1D n S_i d_dim measurable_snd
            measurable_fst)).ennreal_ofReal.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simp_rw [ENNReal.ofReal_mul (sq_nonneg (f₂ y))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm (ENNReal.ofReal C₁)]
    exact mul_le_mul_of_nonneg_left (hker_lint y hy) bot_le
  rw [lintegral_congr_ae hFG_eq]
  calc ∫⁻ p : ℝ × ℝ, F p * G p ∂(μ_i.prod μ_i)
      ≤ (∫⁻ p, F p ^ (2 : ℝ) ∂(μ_i.prod μ_i)) ^ ((1 : ℝ) / 2) *
          (∫⁻ p, G p ^ (2 : ℝ) ∂(μ_i.prod μ_i)) ^ ((1 : ℝ) / 2) := hcs
    _ ≤ (ENNReal.ofReal C₁ * ∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) *
          (ENNReal.ofReal C₁ * ∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hF_sq (by norm_num))
          (ENNReal.rpow_le_rpow hG_sq (by norm_num))
    _ = ENNReal.ofReal C₁ *
          (∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) *
          (∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        calc ((ENNReal.ofReal C₁) ^ ((1 : ℝ) / 2) *
                (∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2)) *
              ((ENNReal.ofReal C₁) ^ ((1 : ℝ) / 2) *
                (∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2))
            = ((ENNReal.ofReal C₁) ^ ((1 : ℝ) / 2) * (ENNReal.ofReal C₁) ^ ((1 : ℝ) / 2)) *
                (∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) *
                (∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by ring
          _ = ENNReal.ofReal C₁ *
                (∫⁻ x, ENNReal.ofReal (f₁ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) *
                (∫⁻ y, ENNReal.ofReal (f₂ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num

private def finPairSumEquiv (r : ℕ) : Fin (2 * r) ⊕ Fin 2 ≃ Fin (2 * (r + 1)) where
  toFun
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr b => ⟨2 * r + b.1, by omega⟩
  invFun k := if hk : k.1 < 2 * r then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 2 * r, by omega⟩
  left_inv x := by cases x with | inl k => simp [k.2] | inr b => have := b.2; simp
  right_inv k := by
    by_cases hk : k.1 < 2 * r
    · simp [hk]
    · simp only [hk, ↓reduceDIte, Fin.ext_iff]; omega

private lemma ae_pi_mem_Ioc {m : ℕ} {s_i t_i : ℝ} :
    ∀ᵐ x : Fin m → ℝ ∂(Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Ioc s_i t_i)),
      ∀ j : Fin m, x j ∈ Set.Ioc s_i t_i := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff, show {x : Fin m → ℝ | x j ∉ Set.Ioc s_i t_i} =
      Set.univ.pi (Function.update (fun _ ↦ Set.univ) j (Set.Ioc s_i t_i)ᶜ) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun hx i ↦ by by_cases hi : i = j <;> simp_all, fun h ↦ by simpa using h j⟩]
  rw [Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ j)]; simp

private lemma lintegral_mFold_symmExpKernel1D_le {n d_dim : ℕ}
    {s_i t_i S_i C₁ : ℝ} (hs : 0 ≤ s_i)
    (hker_lint : ∀ x ∈ Set.Ioc s_i t_i,
      ∫⁻ y in Set.Ioc s_i t_i, ENNReal.ofReal (symmExpKernel1D n S_i d_dim x y) ≤
        ENNReal.ofReal C₁)
    (r : ℕ) (h : Fin (2 * r) → ℝ → ℝ)
    (hh_meas : ∀ j : Fin (2 * r), Measurable (h j))
    (hh_nn : ∀ (j : Fin (2 * r)) (x : ℝ), 0 ≤ h j x) :
    let μ_i := volume.restrict (Set.Ioc s_i t_i)
    ∫⁻ w : Fin (2 * r) → ℝ,
      ENNReal.ofReal ((∏ j : Fin (2 * r), h j (w j)) *
        ∏ k : Fin r,
          symmExpKernel1D n S_i d_dim (w ⟨2 * k.1, by omega⟩) (w ⟨2 * k.1 + 1, by omega⟩))
      ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i) ≤
      (ENNReal.ofReal C₁) ^ r *
        ∏ j : Fin (2 * r), (∫⁻ x, ENNReal.ofReal (h j x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by
  intro μ_i
  induction r with
  | zero => simp
  | succ r ih =>
    let mp1 := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (2 * (r + 1)) ↦ μ_i) (finPairSumEquiv r)
    let mp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin (2 * r) ⊕ Fin 2 ↦ μ_i)
    let mp3 := MeasureTheory.measurePreserving_finTwoArrow (μ := μ_i)
    have hmp := mp1.comp (mp2.comp ((MeasurePreserving.id _).prod mp3.symm))
    have hemb : MeasurableEmbedding
        (⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finPairSumEquiv r)) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm ∘
          Prod.map id ⇑MeasurableEquiv.finTwoArrow.symm) :=
      (MeasurableEquiv.piCongrLeft _ _).measurableEmbedding.comp
        ((MeasurableEquiv.sumPiEquivProdPi _).symm.measurableEmbedding.comp
          (MeasurableEmbedding.id.prodMap MeasurableEquiv.finTwoArrow.symm.measurableEmbedding))
    rw [← hmp.lintegral_comp_emb hemb]
    have hIoc : MeasurableSet (Set.Ioc s_i t_i) := measurableSet_Ioc
    have hm_prod : MeasurableSet {p : (Fin (2 * r) → ℝ) × (ℝ × ℝ) |
        (∀ j : Fin (2 * r), p.1 j ∈ Set.Ioc s_i t_i) ∧
        p.2.1 ∈ Set.Ioc s_i t_i ∧ p.2.2 ∈ Set.Ioc s_i t_i} := by
      have hm1 : MeasurableSet ((Prod.fst ⁻¹' Set.univ.pi fun _ : Fin (2 * r) ↦ Set.Ioc s_i t_i) ∩
          (Prod.snd ⁻¹' ((Prod.fst ⁻¹' Set.Ioc s_i t_i) ∩ (Prod.snd ⁻¹' Set.Ioc s_i t_i)))) :=
        ((MeasurableSet.univ_pi fun _ : Fin (2 * r) ↦ hIoc).preimage measurable_fst).inter
          (((hIoc.preimage measurable_fst).inter (hIoc.preimage measurable_snd)).preimage
            measurable_snd)
      convert hm1 using 1
      ext p; simp
    have hae_prod : ∀ᵐ p : (Fin (2 * r) → ℝ) × (ℝ × ℝ)
        ∂((Measure.pi fun _ : Fin (2 * r) ↦ volume.restrict (Set.Ioc s_i t_i)).prod
          ((volume.restrict (Set.Ioc s_i t_i)).prod (volume.restrict (Set.Ioc s_i t_i)))),
        (∀ j : Fin (2 * r), p.1 j ∈ Set.Ioc s_i t_i) ∧
        p.2.1 ∈ Set.Ioc s_i t_i ∧ p.2.2 ∈ Set.Ioc s_i t_i :=
      (Measure.ae_prod_iff_ae_ae hm_prod).mpr (ae_pi_mem_Ioc.mono fun x hx ↦
        ae_prod_mem_Ioc.mono fun y hy ↦ ⟨hx, hy⟩)
    let F1 : (Fin (2 * r) → ℝ) → ℝ := fun x ↦
      (∏ j : Fin (2 * r), h ⟨j.1, by omega⟩ (x j)) *
        ∏ k : Fin r,
          symmExpKernel1D n S_i d_dim (x ⟨2 * k.1, by omega⟩) (x ⟨2 * k.1 + 1, by omega⟩)
    let F2 : ℝ × ℝ → ℝ := fun q ↦
      h ⟨2 * r, by omega⟩ q.1 * symmExpKernel1D n S_i d_dim q.1 q.2 *
        h ⟨2 * r + 1, by omega⟩ q.2
    have hcongr : ∀ᵐ p : (Fin (2 * r) → ℝ) × (ℝ × ℝ)
        ∂((Measure.pi fun _ : Fin (2 * r) ↦ μ_i).prod (μ_i.prod μ_i)),
        let w := (⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finPairSumEquiv r)) ∘
          ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm ∘
          Prod.map id ⇑MeasurableEquiv.finTwoArrow.symm) p
        ENNReal.ofReal ((∏ j : Fin (2 * (r + 1)), h j (w j)) *
          ∏ k : Fin (r + 1),
            symmExpKernel1D n S_i d_dim (w ⟨2 * k.1, by omega⟩) (w ⟨2 * k.1 + 1, by omega⟩)) =
        ENNReal.ofReal (F1 p.1) * ENNReal.ofReal (F2 p.2) := by
      filter_upwards [hae_prod] with p ⟨hp1, _, _⟩
      intro w
      have hw_inl (j : Fin (2 * r)) : w ⟨j.1, by omega⟩ = p.1 j := by
        dsimp [w, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
          MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
        simp [finPairSumEquiv, Equiv.sumPiEquivProdPi_symm_apply]
      have hw_inr0 : w ⟨2 * r, by omega⟩ = p.2.1 := by
        dsimp [w, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
          MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
        simp [finPairSumEquiv, Equiv.sumPiEquivProdPi_symm_apply]
      have hw_inr1 : w ⟨2 * r + 1, by omega⟩ = p.2.2 := by
        dsimp [w, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi,
          MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo]
        simp [finPairSumEquiv, Equiv.sumPiEquivProdPi_symm_apply]
      have hprod_h : ∏ j : Fin (2 * (r + 1)), h j (w j) =
          (∏ j : Fin (2 * r), h ⟨j.1, by omega⟩ (p.1 j)) *
            (h ⟨2 * r, by omega⟩ p.2.1 * h ⟨2 * r + 1, by omega⟩ p.2.2) := by
        rw [← Fintype.prod_equiv (finPairSumEquiv r)
          (fun x ↦ h (finPairSumEquiv r x) (w (finPairSumEquiv r x)))
          (fun j ↦ h j (w j)) (fun _ ↦ rfl), Fintype.prod_sum_type, Fin.prod_univ_two]
        simp only [finPairSumEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, add_zero,
          hw_inl, hw_inr0, hw_inr1]
      have hprod_K : ∏ k : Fin (r + 1),
          symmExpKernel1D n S_i d_dim (w ⟨2 * k.1, by omega⟩) (w ⟨2 * k.1 + 1, by omega⟩) =
          (∏ k : Fin r,
            symmExpKernel1D n S_i d_dim
              (p.1 ⟨2 * k.1, by omega⟩) (p.1 ⟨2 * k.1 + 1, by omega⟩)) *
          symmExpKernel1D n S_i d_dim p.2.1 p.2.2 := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hw_inr0, hw_inr1]
        congr 1
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [hw_inl ⟨2 * k.1, by omega⟩, hw_inl ⟨2 * k.1 + 1, by omega⟩]
      have hnn1 : 0 ≤ F1 p.1 :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ hh_nn _ _)
          (Finset.prod_nonneg fun k _ ↦ symmExpKernel1D_nonneg
            (hs.trans (hp1 _).1.le) (hs.trans (hp1 _).1.le))
      rw [← ENNReal.ofReal_mul hnn1]
      congr 1; dsimp only [F1, F2]; rw [hprod_h, hprod_K]; ring
    have hF1_meas : Measurable F1 :=
      (Finset.measurable_prod _ fun j _ ↦
        (hh_meas ⟨j.1, by omega⟩).comp (measurable_pi_apply j)).mul
        (Finset.measurable_prod _ fun k _ ↦
          measurable_symmExpKernel1D n S_i d_dim (measurable_pi_apply _) (measurable_pi_apply _))
    have hF2_meas : Measurable F2 :=
      (((hh_meas ⟨2 * r, by omega⟩).comp measurable_fst).mul
        (measurable_symmExpKernel1D n S_i d_dim measurable_fst measurable_snd)).mul
        ((hh_meas ⟨2 * r + 1, by omega⟩).comp measurable_snd)
    rw [lintegral_congr_ae hcongr,
      lintegral_prod_mul (f := fun x ↦ ENNReal.ofReal (F1 x)) (g := fun q ↦ ENNReal.ofReal (F2 q))
        hF1_meas.ennreal_ofReal.aemeasurable hF2_meas.ennreal_ofReal.aemeasurable]
    have h1 := ih (fun j ↦ h ⟨j.1, by omega⟩) (fun j ↦ hh_meas _) (fun j x ↦ hh_nn _ x)
    have h2 := lintegral_pair_symmExpKernel1D_cs_le (n := n) (d_dim := d_dim) hs hker_lint
      (hh_meas ⟨2 * r, by omega⟩) (hh_meas ⟨2 * r + 1, by omega⟩) (hh_nn _) (hh_nn _)
    refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
    have hprod_rhs : ∏ j : Fin (2 * (r + 1)),
        (∫⁻ x, ENNReal.ofReal (h j x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) =
        (∏ j : Fin (2 * r), (∫⁻ x, ENNReal.ofReal (h ⟨j.1, by omega⟩ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2)) *
        ((∫⁻ x, ENNReal.ofReal (h ⟨2 * r, by omega⟩ x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) *
          (∫⁻ y, ENNReal.ofReal (h ⟨2 * r + 1, by omega⟩ y ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2)) := by
      rw [← Fintype.prod_equiv (finPairSumEquiv r)
        (fun x ↦ (∫⁻ z, ENNReal.ofReal (h (finPairSumEquiv r x) z ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2))
        (fun j ↦ (∫⁻ z, ENNReal.ofReal (h j z ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2)) (fun _ ↦ rfl),
        Fintype.prod_sum_type, Fin.prod_univ_two]
      rfl
    rw [hprod_rhs, pow_succ]; ring

private lemma lintegral_finset_sum_of_measurable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma lintegral_mFold_sorted_symmExpKernel1D_le {n d_dim : ℕ}
    {s_i t_i S_i C₁ : ℝ} (hs : 0 ≤ s_i)
    (hker_lint : ∀ x ∈ Set.Ioc s_i t_i,
      ∫⁻ y in Set.Ioc s_i t_i, ENNReal.ofReal (symmExpKernel1D n S_i d_dim x y) ≤
        ENNReal.ofReal C₁)
    (r : ℕ) (h : Fin (2 * r) → ℝ → ℝ)
    (hh_meas : ∀ j : Fin (2 * r), Measurable (h j))
    (hh_nn : ∀ (j : Fin (2 * r)) (x : ℝ), 0 ≤ h j x) :
    let μ_i := volume.restrict (Set.Ioc s_i t_i)
    ∫⁻ w : Fin (2 * r) → ℝ,
      ENNReal.ofReal ((∏ j : Fin (2 * r), h j (w j)) *
        ∏ k : Fin r,
          symmExpKernel1D n S_i d_dim
            (w (Tuple.sort w ⟨2 * k.1, by omega⟩))
            (w (Tuple.sort w ⟨2 * k.1 + 1, by omega⟩)))
      ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i) ≤
      (((2 * r).factorial : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C₁) ^ r *
        ∏ j : Fin (2 * r), (∫⁻ x, ENNReal.ofReal (h j x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by
  intro μ_i
  let term (τ : Equiv.Perm (Fin (2 * r))) (w : Fin (2 * r) → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal ((∏ j : Fin (2 * r), h j (w j)) *
      ∏ k : Fin r,
        symmExpKernel1D n S_i d_dim (w (τ ⟨2 * k.1, by omega⟩)) (w (τ ⟨2 * k.1 + 1, by omega⟩)))
  have hterm_meas (τ : Equiv.Perm (Fin (2 * r))) : Measurable (term τ) :=
    ((Finset.measurable_prod _ fun j _ ↦ (hh_meas j).comp (measurable_pi_apply j)).mul
      (Finset.measurable_prod _ fun k _ ↦
        measurable_symmExpKernel1D n S_i d_dim (measurable_pi_apply _)
          (measurable_pi_apply _))).ennreal_ofReal
  have hsum_bound :
      (∫⁻ w : Fin (2 * r) → ℝ, term (Tuple.sort w) w ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i)) ≤
      ∑ τ : Equiv.Perm (Fin (2 * r)),
        ∫⁻ w : Fin (2 * r) → ℝ, term τ w ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i) := by
    rw [← lintegral_finset_sum_of_measurable Finset.univ term fun τ _ ↦ hterm_meas τ]
    exact lintegral_mono fun w ↦ Finset.single_le_sum (f := fun τ ↦ term τ w)
      (fun _ _ ↦ bot_le) (Finset.mem_univ (Tuple.sort w))
  refine hsum_bound.trans ?_
  have hperm_bound (τ : Equiv.Perm (Fin (2 * r))) :
      (∫⁻ w : Fin (2 * r) → ℝ, term τ w ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i)) ≤
      (ENNReal.ofReal C₁) ^ r *
        ∏ j : Fin (2 * r), (∫⁻ x, ENNReal.ofReal (h j x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2) := by
    let mp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (2 * r) ↦ μ_i) τ
    have hemb : MeasurableEmbedding (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * r) ↦ ℝ) τ) :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * r) ↦ ℝ) τ).measurableEmbedding
    have hmp_eq :
        (∫⁻ w : Fin (2 * r) → ℝ, term τ w ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i)) =
        ∫⁻ v : Fin (2 * r) → ℝ,
          ENNReal.ofReal ((∏ j : Fin (2 * r), h (τ j) (v j)) *
            ∏ k : Fin r,
              symmExpKernel1D n S_i d_dim
                (v ⟨2 * k.1, by omega⟩) (v ⟨2 * k.1 + 1, by omega⟩))
          ∂(Measure.pi fun _ : Fin (2 * r) ↦ μ_i) := by
      rw [← mp.lintegral_comp_emb hemb]
      refine lintegral_congr fun v ↦ ?_
      dsimp only [Function.comp_apply, term]
      set w := (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) τ) v
      have hw_app (idx : Fin (2 * r)) : w idx = v (τ.symm idx) := by
        simp [w, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      have h1 : ∏ j : Fin (2 * r), h j (w j) = ∏ j : Fin (2 * r), h (τ j) (v j) := by
        simp_rw [hw_app]
        exact Fintype.prod_equiv τ.symm (fun j ↦ h j (v (τ.symm j)))
          (fun j ↦ h (τ j) (v j)) fun j ↦ by simp
      have h2 : ∏ k : Fin r,
            symmExpKernel1D n S_i d_dim
              (w (τ ⟨2 * k.1, by omega⟩)) (w (τ ⟨2 * k.1 + 1, by omega⟩)) =
          ∏ k : Fin r,
            symmExpKernel1D n S_i d_dim (v ⟨2 * k.1, by omega⟩) (v ⟨2 * k.1 + 1, by omega⟩) :=
        Finset.prod_congr rfl fun k _ ↦ by simp only [hw_app, Equiv.symm_apply_apply]
      rw [h1, h2]
    rw [hmp_eq]
    refine (lintegral_mFold_symmExpKernel1D_le (n := n) (d_dim := d_dim) hs hker_lint r
      (fun j ↦ h (τ j)) (fun j ↦ hh_meas (τ j)) (fun j x ↦ hh_nn (τ j) x)).trans (le_of_eq ?_)
    congr 1
    exact Fintype.prod_equiv τ
      (fun j ↦ (∫⁻ x, ENNReal.ofReal (h (τ j) x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2))
      (fun j ↦ (∫⁻ x, ENNReal.ofReal (h j x ^ 2) ∂μ_i) ^ ((1 : ℝ) / 2)) fun _ ↦ rfl
  refine (Finset.sum_le_sum fun τ _ ↦ hperm_bound τ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

private lemma pi_restrict_Ioc_eq_restrict_openClosedRect {d : ℕ} (s t : Fin d → ℝ) :
    Measure.pi (fun i : Fin d ↦ volume.restrict (Set.Ioc (s i) (t i))) =
      volume.restrict (openClosedRect s t) := by
  have : ∀ i : Fin d, IsFiniteMeasure (volume.restrict (Set.Ioc (s i) (t i))) := fun _ ↦
    inferInstance
  refine Measure.pi_eq (μ := fun i : Fin d ↦ volume.restrict (Set.Ioc (s i) (t i)))
    (μ' := volume.restrict (openClosedRect s t)) fun E hE ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hE)]
  have hinter : Set.univ.pi E ∩ openClosedRect s t =
      Set.univ.pi fun i : Fin d ↦ E i ∩ Set.Ioc (s i) (t i) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, mem_openClosedRect_iff]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hinter]
  change (Measure.pi fun i : Fin d ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hE i)).symm

private def piHeadTailEquiv (m d : ℕ) :
    (Fin m → Fin (d + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin m → Fin d → ℝ) where
  toFun u := (fun j ↦ u j 0, fun j i ↦ u j i.succ)
  invFun p := fun j ↦ Fin.cons (p.1 j) (p.2 j)
  left_inv u := by ext j i; cases i using Fin.cases <;> rfl
  right_inv p := by ext <;> rfl
  measurable_toFun :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply 0).comp (measurable_pi_apply j)).prodMk
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (measurable_pi_apply i.succ).comp (measurable_pi_apply j))
  measurable_invFun :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ by
      cases i using Fin.cases with
      | zero => exact (measurable_pi_apply j).comp measurable_fst
      | succ i => exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)

private lemma map_pi_prod_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₀ : Measure α) (ν₁ : Measure β) [IsFiniteMeasure ν₀] [IsFiniteMeasure ν₁] (m : ℕ) :
    Measure.map (fun w : Fin m → α × β ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2))
      (Measure.pi fun _ : Fin m ↦ ν₀.prod ν₁) =
      (Measure.pi fun _ : Fin m ↦ ν₀).prod (Measure.pi fun _ : Fin m ↦ ν₁) := by
  refine (Measure.prod_eq fun E₁ E₂ hE₁ hE₂ ↦ ?_).symm
  have hproj : Measurable (fun w : Fin m → α × β ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)) :=
    (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
      (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
  rw [Measure.map_apply hproj (hE₁.prod hE₂)]
  induction m with
  | zero =>
    have h0 : ∀ s : Set (Fin 0 → α), s = ∅ ∨ s = Set.univ := fun s ↦ by
      by_cases h : (fun i : Fin 0 ↦ Fin.elim0 i) ∈ s
      · right; ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        rw [Subsingleton.elim x (fun i : Fin 0 ↦ Fin.elim0 i)]; exact h
      · left; ext x; refine ⟨fun hx ↦ h ?_, False.elim⟩
        rw [Subsingleton.elim x (fun i : Fin 0 ↦ Fin.elim0 i)] at hx; exact hx
    have h1 : ∀ s : Set (Fin 0 → β), s = ∅ ∨ s = Set.univ := fun s ↦ by
      by_cases h : (fun i : Fin 0 ↦ Fin.elim0 i) ∈ s
      · right; ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        rw [Subsingleton.elim x (fun i : Fin 0 ↦ Fin.elim0 i)]; exact h
      · left; ext x; refine ⟨fun hx ↦ h ?_, False.elim⟩
        rw [Subsingleton.elim x (fun i : Fin 0 ↦ Fin.elim0 i)] at hx; exact hx
    rcases h0 E₁ with rfl | rfl <;> rcases h1 E₂ with rfl | rfl <;> simp
  | succ m ih =>
    let mp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ν₀.prod ν₁) 0
    let mp₀ := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν₀) 0
    let mp₁ := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν₁) 0
    have hproj' : Measurable
        (fun w : Fin (m + 1) → α × β ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)) :=
      (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
    rw [← mp.symm.measure_preimage (hproj' (hE₁.prod hE₂)).nullMeasurableSet,
      ← mp₀.symm.measure_preimage hE₁.nullMeasurableSet,
      ← mp₁.symm.measure_preimage hE₂.nullMeasurableSet]
    let S₁ : Set (α × (Fin m → α)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0).symm ⁻¹' E₁
    let S₂ : Set (β × (Fin m → β)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ ↦ β) 0).symm ⁻¹' E₂
    have hS₁ : MeasurableSet S₁ := (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable hE₁
    have hS₂ : MeasurableSet S₂ := (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable hE₂
    let M_set : Set ((α × β) × (Fin m → α × β)) :=
      {p : (α × β) × (Fin m → α × β) |
        (p.1.1, fun j ↦ (p.2 j).1) ∈ S₁ ∧ (p.1.2, fun j ↦ (p.2 j).2) ∈ S₂}
    have hpre_eq :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α × β) 0).symm ⁻¹'
          ((fun w : Fin (m + 1) → α × β ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)) ⁻¹' (E₁ ×ˢ E₂)) =
        M_set := by
      ext ⟨⟨x₀, y₀⟩, w⟩
      simp only [M_set, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, S₁, S₂,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.consEquiv_apply]
      have h1 : (fun j : Fin (m + 1) ↦ (Fin.cons (α := fun _ ↦ α × β) (x₀, y₀) w j).1) =
          Fin.cons x₀ (fun j ↦ (w j).1) := by ext j; cases j using Fin.cases <;> rfl
      have h2 : (fun j : Fin (m + 1) ↦ (Fin.cons (α := fun _ ↦ α × β) (x₀, y₀) w j).2) =
          Fin.cons y₀ (fun j ↦ (w j).2) := by ext j; cases j using Fin.cases <;> rfl
      rw [h1, h2]
    have hm_set : MeasurableSet M_set :=
      (hS₁.preimage ((measurable_fst.comp measurable_fst).prodMk
        (Measurable.of_eval fun j ↦ measurable_fst.comp
          ((measurable_pi_apply j).comp measurable_snd)))).inter
      (hS₂.preimage ((measurable_snd.comp measurable_fst).prodMk
        (Measurable.of_eval fun j ↦ measurable_snd.comp
          ((measurable_pi_apply j).comp measurable_snd))))
    rw [hpre_eq, ← lintegral_indicator_one hm_set,
      lintegral_prod (f := M_set.indicator (1 : (α × β) × (Fin m → α × β) → ℝ≥0∞))
        (measurable_const.indicator hm_set).aemeasurable]
    have hinner (p : α × β) :
        (∫⁻ w : Fin m → α × β,
          M_set.indicator (1 : (α × β) × (Fin m → α × β) → ℝ≥0∞) (p, w)
          ∂(Measure.pi fun _ : Fin m ↦ ν₀.prod ν₁)) =
        (∫⁻ x : Fin m → α, S₁.indicator 1 (p.1, x) ∂(Measure.pi fun _ : Fin m ↦ ν₀)) *
        (∫⁻ y : Fin m → β, S₂.indicator 1 (p.2, y) ∂(Measure.pi fun _ : Fin m ↦ ν₁)) := by
      have hsec₁ : MeasurableSet {x : Fin m → α | (p.1, x) ∈ S₁} :=
        hS₁.preimage (measurable_const.prodMk measurable_id)
      have hsec₂ : MeasurableSet {y : Fin m → β | (p.2, y) ∈ S₂} :=
        hS₂.preimage (measurable_const.prodMk measurable_id)
      have hind_eq : (fun w : Fin m → α × β ↦
            M_set.indicator (1 : (α × β) × (Fin m → α × β) → ℝ≥0∞) (p, w)) =
          ((fun w : Fin m → α × β ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2)) ⁻¹'
            ({x | (p.1, x) ∈ S₁} ×ˢ {y | (p.2, y) ∈ S₂})).indicator
            (1 : (Fin m → α × β) → ℝ≥0∞) := by
        ext w
        simp [M_set, Set.indicator]
        rfl
      have hind₁ : (fun x : Fin m → α ↦ S₁.indicator (1 : α × (Fin m → α) → ℝ≥0∞) (p.1, x)) =
          {x : Fin m → α | (p.1, x) ∈ S₁}.indicator (1 : (Fin m → α) → ℝ≥0∞) := by
        ext x; simp [Set.indicator]
      have hind₂ : (fun y : Fin m → β ↦ S₂.indicator (1 : β × (Fin m → β) → ℝ≥0∞) (p.2, y)) =
          {y : Fin m → β | (p.2, y) ∈ S₂}.indicator (1 : (Fin m → β) → ℝ≥0∞) := by
        ext y; simp [Set.indicator]
      have hproj_m : Measurable fun w : Fin m → α × β ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2) :=
        Measurable.prodMk
          (Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))
      erw [hind_eq, hind₁, hind₂, lintegral_indicator_one (hproj_m (hsec₁.prod hsec₂)),
        lintegral_indicator_one hsec₁, lintegral_indicator_one hsec₂,
        ih _ _ hsec₁ hsec₂ hproj_m]
    simp_rw [hinner]
    rw [lintegral_prod_mul
      (f := fun x : α ↦
        ∫⁻ x_1 : Fin m → α, S₁.indicator 1 (x, x_1) ∂(Measure.pi fun _ : Fin m ↦ ν₀))
      (g := fun y : β ↦
        ∫⁻ y_1 : Fin m → β, S₂.indicator 1 (y, y_1) ∂(Measure.pi fun _ : Fin m ↦ ν₁))
      (Measurable.lintegral_prod_right' (measurable_const.indicator hS₁)).aemeasurable
      (Measurable.lintegral_prod_right' (measurable_const.indicator hS₂)).aemeasurable,
      ← lintegral_prod (S₁.indicator 1) (measurable_const.indicator hS₁).aemeasurable,
      ← lintegral_prod (S₂.indicator 1) (measurable_const.indicator hS₂).aemeasurable,
      lintegral_indicator_one hS₁, lintegral_indicator_one hS₂]

private lemma map_piHeadTailEquiv_pi_restrict (m d : ℕ) (s t : Fin (d + 1) → ℝ) :
    Measure.map (piHeadTailEquiv m d)
      (Measure.pi fun _ : Fin m ↦ volume.restrict (openClosedRect s t)) =
      (Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Ioc (s 0) (t 0))).prod
        (Measure.pi fun _ : Fin m ↦
          volume.restrict (openClosedRect (Fin.tail s) (Fin.tail t))) := by
  let μ₀ := volume.restrict (Set.Ioc (s 0) (t 0))
  let μ₁ := volume.restrict (openClosedRect (Fin.tail s) (Fin.tail t))
  have : IsFiniteMeasure μ₁ := by
    dsimp only [μ₁]; rw [← pi_restrict_Ioc_eq_restrict_openClosedRect]; infer_instance
  have hcons_meas : Measurable
      (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
    Measurable.of_eval fun i ↦ by
      cases i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd
  have h1d : volume.restrict (openClosedRect s t) =
      Measure.map (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) (μ₀.prod μ₁) := by
    rw [← pi_restrict_Ioc_eq_restrict_openClosedRect]
    refine Measure.pi_eq (μ := fun i : Fin (d + 1) ↦ volume.restrict (Set.Ioc (s i) (t i)))
      (μ' := Measure.map (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
        (μ₀.prod μ₁)) fun E hE ↦ ?_
    rw [Measure.map_apply hcons_meas (MeasurableSet.univ_pi hE)]
    have hpre : (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) ⁻¹'
        (Set.univ.pi E) = E 0 ×ˢ Set.univ.pi (Fin.tail E) := by
      ext ⟨x₀, x'⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_iff_succ,
        Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [hpre, Measure.prod_prod, Fin.prod_univ_succ]
    congr 1
    dsimp only [μ₁]
    rw [← pi_restrict_Ioc_eq_restrict_openClosedRect, Measure.pi_pi]
    rfl
  have hfw_meas : Measurable
      (fun w : Fin m → ℝ × (Fin d → ℝ) ↦ fun j ↦ Fin.cons (α := fun _ ↦ ℝ) (w j).1 (w j).2) :=
    Measurable.of_eval fun j ↦ hcons_meas.comp (measurable_pi_apply j)
  have hmap_prod : Measure.map
      (fun w : Fin m → ℝ × (Fin d → ℝ) ↦ fun j ↦ Fin.cons (α := fun _ ↦ ℝ) (w j).1 (w j).2)
      (Measure.pi fun _ : Fin m ↦ μ₀.prod μ₁) =
      Measure.pi fun _ : Fin m ↦ volume.restrict (openClosedRect s t) := by
    refine (Measure.pi_eq (μ := fun _ : Fin m ↦ volume.restrict (openClosedRect s t))
      (μ' := Measure.map
        (fun w : Fin m → ℝ × (Fin d → ℝ) ↦ fun j ↦ Fin.cons (α := fun _ ↦ ℝ) (w j).1 (w j).2)
        (Measure.pi fun _ : Fin m ↦ μ₀.prod μ₁)) fun E hE ↦ ?_).symm
    rw [Measure.map_apply hfw_meas (MeasurableSet.univ_pi hE)]
    have hpre : (fun w : Fin m → ℝ × (Fin d → ℝ) ↦
          fun j ↦ Fin.cons (α := fun _ ↦ ℝ) (w j).1 (w j).2) ⁻¹'
        (Set.univ.pi E) = Set.univ.pi fun j : Fin m ↦
          (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) ⁻¹' (E j) := by
      ext w; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.map_apply hcons_meas (hE j), ← h1d]
  have hcomp : (piHeadTailEquiv m d) ∘
      (fun w : Fin m → ℝ × (Fin d → ℝ) ↦ fun j ↦ Fin.cons (α := fun _ ↦ ℝ) (w j).1 (w j).2) =
      fun w : Fin m → ℝ × (Fin d → ℝ) ↦ (fun j ↦ (w j).1, fun j ↦ (w j).2) := by
    ext w <;> rfl
  rw [← hmap_prod, Measure.map_map (piHeadTailEquiv m d).measurable hfw_meas,
    hcomp, map_pi_prod_split μ₀ μ₁ m]

lemma measurable_tuple_sort_apply (m : ℕ) (k : Fin m) :
    Measurable (fun x : Fin m → ℝ ↦ x (Tuple.sort x k)) := by
  refine measurable_of_Iic fun c ↦ ?_
  have heq : (fun x : Fin m → ℝ ↦ x (Tuple.sort x k)) ⁻¹' Set.Iic c =
      ⋃ σ : Equiv.Perm (Fin m),
        (⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≤ j),
          {x : Fin m → ℝ | x (σ i) ≤ x (σ j)}) ∩
        {x : Fin m → ℝ | x (σ k) ≤ c} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ⟨Tuple.sort x, fun i j hij ↦ Tuple.monotone_sort x hij, hx⟩, ?_⟩
    rintro ⟨σ, hmono, hxk⟩
    have huniq : x ∘ Tuple.sort x = x ∘ σ :=
      Tuple.unique_monotone (Tuple.monotone_sort x) fun i j hij ↦ hmono i j hij
    have hval : x (Tuple.sort x k) = x (σ k) := congrFun huniq k
    linarith
  rw [heq]
  refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
  · exact measurableSet_Iic.preimage (measurable_pi_apply (σ k))

lemma lintegral_mFold_multiCoord_le {n d_dim k : ℕ}
    {s t : Fin k → ℝ} (hs : 0 ≤ s) {S_vec C₁ : Fin k → ℝ}
    (hker_lint : ∀ (i : Fin k) (x : ℝ), x ∈ Set.Ioc (s i) (t i) →
      ∫⁻ y in Set.Ioc (s i) (t i), ENNReal.ofReal (symmExpKernel1D n (S_vec i) d_dim x y) ≤
        ENNReal.ofReal (C₁ i))
    (r : ℕ) (g : Fin (2 * r) → (Fin k → ℝ) → ℝ)
    (hg_meas : ∀ j : Fin (2 * r), Measurable (g j))
    (hg_nn : ∀ (j : Fin (2 * r)) (u : Fin k → ℝ), 0 ≤ g j u)
    (hg_bdd : ∃ M : ℝ, ∀ (j : Fin (2 * r)) (u : Fin k → ℝ), g j u ≤ M) :
    ∫⁻ u : Fin (2 * r) → Fin k → ℝ,
      ENNReal.ofReal ((∏ j : Fin (2 * r), g j (u j)) *
        ∏ i : Fin k, ∏ q : Fin r,
          symmExpKernel1D n (S_vec i) d_dim
            (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
            (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i))
      ∂(Measure.pi fun _ : Fin (2 * r) ↦ volume.restrict (openClosedRect s t)) ≤
      (((2 * r).factorial : ℕ) : ℝ≥0∞) ^ k * (∏ i : Fin k, ENNReal.ofReal (C₁ i)) ^ r *
        ∏ j : Fin (2 * r),
          (∫⁻ x in openClosedRect s t, ENNReal.ofReal (g j x ^ 2)) ^ ((1 : ℝ) / 2) := by
  induction k with
  | zero =>
    have huniv0 : openClosedRect s t = Set.univ := by
      ext x; simp [mem_openClosedRect_iff]
    have hvol0 : volume (openClosedRect s t) = 1 := by
      rw [huniv0]
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [← Set.pi_univ, Measure.pi_pi]; simp
    have hvol1 :
        (Measure.pi fun _ : Fin (2 * r) ↦ volume.restrict (openClosedRect s t)) Set.univ = 1 := by
      rw [← Set.pi_univ, Measure.pi_pi]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Measure.restrict_apply_univ, hvol0]
    have hconst_fn : (fun u : Fin (2 * r) → Fin 0 → ℝ ↦
        ENNReal.ofReal ((∏ j : Fin (2 * r), g j (u j)) *
          ∏ i : Fin 0, ∏ q : Fin r,
            symmExpKernel1D n (S_vec i) d_dim
              (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1, by omega⟩) i)
              (u (Tuple.sort (fun j ↦ u j i) ⟨2 * q.1 + 1, by omega⟩) i))) =
        fun _ ↦ ENNReal.ofReal ((∏ j : Fin (2 * r), g j 0) * 1) := by
      ext u
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ congrArg (g j) (Subsingleton.elim (u j) (0 : Fin 0 → ℝ))
    rw [hconst_fn, lintegral_const, hvol1, mul_one]
    simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, one_pow, one_mul, mul_one]
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hg_nn j (0 : Fin 0 → ℝ)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ bot_le) fun j _ ↦ ?_
    have hconst_g :
        ∫⁻ x : Fin 0 → ℝ in openClosedRect s t, ENNReal.ofReal (g j x ^ 2) =
          ∫⁻ _ : Fin 0 → ℝ in openClosedRect s t, ENNReal.ofReal (g j 0 ^ 2) :=
      setLIntegral_congr_fun (measurableSet_openClosedRect s t)
        fun x _ ↦ by rw [Subsingleton.elim x (0 : Fin 0 → ℝ)]
    rw [hconst_g, setLIntegral_const, hvol0, mul_one,
      ENNReal.ofReal_pow (hg_nn j (0 : Fin 0 → ℝ)) 2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  | succ k ih =>
    let μ₀ := volume.restrict (Set.Ioc (s 0) (t 0))
    let μ_tail := volume.restrict (openClosedRect (Fin.tail s) (Fin.tail t))
    let P₀ := Measure.pi fun _ : Fin (2 * r) ↦ μ₀
    let P_tail := Measure.pi fun _ : Fin (2 * r) ↦ μ_tail
    have hmp : MeasurePreserving (piHeadTailEquiv (2 * r) k)
        (Measure.pi fun _ : Fin (2 * r) ↦ volume.restrict (openClosedRect s t))
        (P₀.prod P_tail) :=
      ⟨(piHeadTailEquiv (2 * r) k).measurable, map_piHeadTailEquiv_pi_restrict (2 * r) k s t⟩
    rw [← hmp.symm.lintegral_comp_emb (piHeadTailEquiv (2 * r) k).symm.measurableEmbedding]
    let K₀ (x : Fin (2 * r) → ℝ) : ℝ :=
      ∏ q : Fin r, symmExpKernel1D n (S_vec 0) d_dim
        (x (Tuple.sort x ⟨2 * q.1, by omega⟩)) (x (Tuple.sort x ⟨2 * q.1 + 1, by omega⟩))
    let K_tail (y : Fin (2 * r) → Fin k → ℝ) : ℝ :=
      ∏ i : Fin k, ∏ q : Fin r, symmExpKernel1D n (S_vec i.succ) d_dim
        (y (Tuple.sort (fun j ↦ y j i) ⟨2 * q.1, by omega⟩) i)
        (y (Tuple.sort (fun j ↦ y j i) ⟨2 * q.1 + 1, by omega⟩) i)
    have hK₀_meas : Measurable K₀ :=
      Finset.measurable_prod _ fun q _ ↦
        measurable_symmExpKernel1D n (S_vec 0) d_dim
          (measurable_tuple_sort_apply (2 * r) ⟨2 * q.1, by omega⟩)
          (measurable_tuple_sort_apply (2 * r) ⟨2 * q.1 + 1, by omega⟩)
    have hK_tail_meas : Measurable K_tail :=
      Finset.measurable_prod _ fun i _ ↦
        let proj_i : (Fin (2 * r) → Fin k → ℝ) → Fin (2 * r) → ℝ := fun y j ↦ y j i
        have hproj_i : Measurable proj_i :=
          Measurable.of_eval fun j ↦ (measurable_pi_apply i).comp (measurable_pi_apply j)
        Finset.measurable_prod _ fun q _ ↦
          measurable_symmExpKernel1D n (S_vec i.succ) d_dim
            ((measurable_tuple_sort_apply (2 * r) ⟨2 * q.1, by omega⟩).comp hproj_i)
            ((measurable_tuple_sort_apply (2 * r) ⟨2 * q.1 + 1, by omega⟩).comp hproj_i)
    have hprod_meas : Measurable (fun p : (Fin (2 * r) → ℝ) × (Fin (2 * r) → Fin k → ℝ) ↦
        ENNReal.ofReal (((∏ j : Fin (2 * r), g j (Fin.cons (p.1 j) (p.2 j))) * K₀ p.1) *
          K_tail p.2)) :=
      (((Finset.measurable_prod _ fun j _ ↦ (hg_meas j).comp
        (Measurable.of_eval fun i ↦ by
          cases i using Fin.cases with
          | zero => exact (measurable_pi_apply j).comp measurable_fst
          | succ l =>
            exact (measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_snd))).mul
        (hK₀_meas.comp measurable_fst)).mul (hK_tail_meas.comp measurable_snd)).ennreal_ofReal
    have hae_y : ∀ᵐ y ∂P_tail,
        ∀ j : Fin (2 * r), y j ∈ openClosedRect (Fin.tail s) (Fin.tail t) := by
      rw [ae_all_iff]; intro j
      rw [ae_iff, show {y : Fin (2 * r) → Fin k → ℝ |
            y j ∉ openClosedRect (Fin.tail s) (Fin.tail t)} =
          Set.univ.pi (Function.update (fun _ ↦ Set.univ) j
            (openClosedRect (Fin.tail s) (Fin.tail t))ᶜ) by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
        exact ⟨fun hy l ↦ by by_cases hl : l = j <;> simp_all, fun h ↦ by simpa using h j⟩]
      rw [Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ j)]
      simp only [Function.update_self]
      dsimp only [μ_tail]
      rw [Measure.restrict_apply (measurableSet_openClosedRect _ _).compl,
        Set.compl_inter_self, measure_empty]
    have hcongr_prod : (∫⁻ p : (Fin (2 * r) → ℝ) × (Fin (2 * r) → Fin k → ℝ),
        ENNReal.ofReal ((∏ j : Fin (2 * r), g j ((piHeadTailEquiv (2 * r) k).symm p j)) *
          ∏ i : Fin (k + 1), ∏ q : Fin r,
            symmExpKernel1D n (S_vec i) d_dim
              ((piHeadTailEquiv (2 * r) k).symm p
                (Tuple.sort (fun j ↦ (piHeadTailEquiv (2 * r) k).symm p j i) ⟨2 * q.1, by omega⟩) i)
              ((piHeadTailEquiv (2 * r) k).symm p
                (Tuple.sort (fun j ↦ (piHeadTailEquiv (2 * r) k).symm p j i)
                  ⟨2 * q.1 + 1, by omega⟩) i))
        ∂(P₀.prod P_tail)) =
        (∫⁻ y,
          (∫⁻ x, ENNReal.ofReal ((∏ j : Fin (2 * r), g j (Fin.cons (x j) (y j))) * K₀ x) ∂P₀) *
          ENNReal.ofReal (K_tail y) ∂P_tail) := by
      have hintegrand_eq : (fun p : (Fin (2 * r) → ℝ) × (Fin (2 * r) → Fin k → ℝ) ↦
          ENNReal.ofReal ((∏ j : Fin (2 * r), g j ((piHeadTailEquiv (2 * r) k).symm p j)) *
            ∏ i : Fin (k + 1), ∏ q : Fin r,
              symmExpKernel1D n (S_vec i) d_dim
                ((piHeadTailEquiv (2 * r) k).symm p
                  (Tuple.sort (fun j ↦ (piHeadTailEquiv (2 * r) k).symm p j i)
                    ⟨2 * q.1, by omega⟩) i)
                ((piHeadTailEquiv (2 * r) k).symm p
                  (Tuple.sort (fun j ↦ (piHeadTailEquiv (2 * r) k).symm p j i)
                    ⟨2 * q.1 + 1, by omega⟩) i))) =
          fun p ↦ ENNReal.ofReal (((∏ j : Fin (2 * r), g j (Fin.cons (p.1 j) (p.2 j))) * K₀ p.1) *
            K_tail p.2) := by
        ext p; congr 1
        have hsymm : (piHeadTailEquiv (2 * r) k).symm p =
            fun j ↦ Fin.cons (p.1 j) (p.2 j) := rfl
        rw [hsymm, Fin.prod_univ_succ]
        dsimp only [K₀, K_tail]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      rw [hintegrand_eq, lintegral_prod_symm _ hprod_meas.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_y] with y hy
      have hK_tail_nn : 0 ≤ K_tail y :=
        Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun q _ ↦
          symmExpKernel1D_nonneg ((hs i.succ).trans ((mem_openClosedRect_iff.mp (hy _)) i).1.le)
            ((hs i.succ).trans ((mem_openClosedRect_iff.mp (hy _)) i).1.le)
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_pi_mem_Ioc] with x hx
      have hK₀_nn : 0 ≤ K₀ x :=
        Finset.prod_nonneg fun q _ ↦
          symmExpKernel1D_nonneg ((hs 0).trans (hx _).1.le) ((hs 0).trans (hx _).1.le)
      have hnn1 : 0 ≤ (∏ j : Fin (2 * r), g j (Fin.cons (x j) (y j))) * K₀ x :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ hg_nn j _) hK₀_nn
      rw [← ENNReal.ofReal_mul hnn1]
    rw [hcongr_prod]
    let H (j : Fin (2 * r)) (y : Fin k → ℝ) : ℝ :=
      ((∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀) ^ ((1 : ℝ) / 2)).toReal
    have hH_meas (j : Fin (2 * r)) : Measurable (H j) := by
      have hm : Measurable (fun p : (Fin k → ℝ) × ℝ ↦
          ENNReal.ofReal (g j (Fin.cons p.2 p.1) ^ 2)) :=
        (((hg_meas j).comp (Measurable.of_eval fun i ↦ by
          cases i using Fin.cases with
          | zero => exact measurable_snd
          | succ l =>
            exact (measurable_pi_apply l).comp measurable_fst)).pow_const 2).ennreal_ofReal
      exact ENNReal.measurable_toReal.comp ((Measurable.lintegral_prod_right' hm).pow_const _)
    have hH_nn (j : Fin (2 * r)) (y : Fin k → ℝ) : 0 ≤ H j y := ENNReal.toReal_nonneg
    obtain ⟨M_g, hM_g⟩ := hg_bdd
    let M_max := max M_g 0
    have hA_lt_top (j : Fin (2 * r)) (y : Fin k → ℝ) :
        (∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀) < ∞ := by
      have hle : (∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀) ≤
          ∫⁻ _x₀, ENNReal.ofReal (M_max ^ 2) ∂μ₀ :=
        lintegral_mono fun x₀ ↦ ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
          rw [abs_of_nonneg (hg_nn j _), abs_of_nonneg (le_max_right M_g 0)]
          exact (hM_g j _).trans (le_max_left M_g 0)))
      exact lt_of_le_of_lt hle (by
        rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    have hH_bdd : ∃ M : ℝ, ∀ (j : Fin (2 * r)) (y : Fin k → ℝ), H j y ≤ M := by
      refine ⟨((ENNReal.ofReal (M_max ^ 2) * μ₀ Set.univ) ^ ((1 : ℝ) / 2)).toReal, fun j y ↦ ?_⟩
      have hle : (∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀) ^ ((1 : ℝ) / 2) ≤
          (ENNReal.ofReal (M_max ^ 2) * μ₀ Set.univ) ^ ((1 : ℝ) / 2) := by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀
            ≤ ∫⁻ _x₀, ENNReal.ofReal (M_max ^ 2) ∂μ₀ :=
              lintegral_mono fun x₀ ↦ ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
                rw [abs_of_nonneg (hg_nn j _), abs_of_nonneg (le_max_right M_g 0)]
                exact (hM_g j _).trans (le_max_left M_g 0)))
          _ = ENNReal.ofReal (M_max ^ 2) * μ₀ Set.univ := lintegral_const _
      exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))) hle
    have hH_ofReal (j : Fin (2 * r)) (y : Fin k → ℝ) :
        ENNReal.ofReal (H j y) =
          (∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀) ^ ((1 : ℝ) / 2) :=
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA_lt_top j y).ne)
    let C₀ : ℝ≥0∞ := (((2 * r).factorial : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (C₁ 0)) ^ r
    have hstep_y : (∫⁻ y,
        (∫⁻ x, ENNReal.ofReal ((∏ j : Fin (2 * r), g j (Fin.cons (x j) (y j))) * K₀ x) ∂P₀) *
        ENNReal.ofReal (K_tail y) ∂P_tail) ≤
        C₀ * ∫⁻ y, ENNReal.ofReal ((∏ j : Fin (2 * r), H j (y j)) * K_tail y) ∂P_tail := by
      rw [← lintegral_const_mul' C₀ _ (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_y] with y hy
      have hK_tail_nn : 0 ≤ K_tail y :=
        Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun q _ ↦
          symmExpKernel1D_nonneg ((hs i.succ).trans ((mem_openClosedRect_iff.mp (hy _)) i).1.le)
            ((hs i.succ).trans ((mem_openClosedRect_iff.mp (hy _)) i).1.le)
      have h1d := lintegral_mFold_sorted_symmExpKernel1D_le (n := n) (d_dim := d_dim)
        (hs 0) (hker_lint 0) r (fun j x₀ ↦ g j (Fin.cons x₀ (y j)))
        (fun j ↦ (hg_meas j).comp (Measurable.of_eval fun i ↦ by
          cases i using Fin.cases with
          | zero => exact measurable_id
          | succ l => exact measurable_const))
        (fun j x₀ ↦ hg_nn j _)
      have hprod_H : ENNReal.ofReal ((∏ j : Fin (2 * r), H j (y j)) * K_tail y) =
          (∏ j : Fin (2 * r),
            (∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ (y j)) ^ 2) ∂μ₀) ^ ((1 : ℝ) / 2)) *
          ENNReal.ofReal (K_tail y) := by
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ hH_nn j _),
          ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hH_nn j _]
        simp_rw [hH_ofReal]
      rw [hprod_H, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1d bot_le
    refine hstep_y.trans ?_
    have htail_ih :=
      ih (fun i ↦ hs i.succ) (fun i x hx ↦ hker_lint i.succ x hx) H hH_meas hH_nn hH_bdd
    refine (mul_le_mul_of_nonneg_left htail_ih bot_le).trans (le_of_eq ?_)
    have hH_sq_eq (j : Fin (2 * r)) :
        (∫⁻ y in openClosedRect (Fin.tail s) (Fin.tail t), ENNReal.ofReal (H j y ^ 2)) =
        ∫⁻ u in openClosedRect s t, ENNReal.ofReal (g j u ^ 2) := by
      have hH2 (y : Fin k → ℝ) :
          ENNReal.ofReal (H j y ^ 2) = ∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀ := by
        rw [ENNReal.ofReal_pow (hH_nn j y) 2, ← ENNReal.rpow_natCast, hH_ofReal,
          ← ENNReal.rpow_mul]
        norm_num
      simp_rw [hH2]
      have hm2 : Measurable (fun p : ℝ × (Fin k → ℝ) ↦
          ENNReal.ofReal (g j (Fin.cons p.1 p.2) ^ 2)) :=
        (((hg_meas j).comp (Measurable.of_eval fun i ↦ by
          cases i using Fin.cases with
          | zero => exact measurable_fst
          | succ l =>
            exact (measurable_pi_apply l).comp measurable_snd)).pow_const 2).ennreal_ofReal
      change (∫⁻ y, (∫⁻ x₀, ENNReal.ofReal (g j (Fin.cons x₀ y) ^ 2) ∂μ₀) ∂μ_tail) = _
      rw [← lintegral_prod_symm _ hm2.aemeasurable]
      have h1d : volume.restrict (openClosedRect s t) =
          Measure.map (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
            (μ₀.prod μ_tail) := by
        rw [← pi_restrict_Ioc_eq_restrict_openClosedRect]
        refine Measure.pi_eq (μ := fun i : Fin (k + 1) ↦ volume.restrict (Set.Ioc (s i) (t i)))
          (μ' := Measure.map (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2)
            (μ₀.prod μ_tail)) fun E hE ↦ ?_
        have hcons_meas : Measurable
            (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
          Measurable.of_eval fun i ↦ by
            cases i using Fin.cases with
            | zero => exact measurable_fst
            | succ j => exact (measurable_pi_apply j).comp measurable_snd
        rw [Measure.map_apply hcons_meas (MeasurableSet.univ_pi hE)]
        have hpre : (fun p : ℝ × (Fin k → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) ⁻¹'
            (Set.univ.pi E) = E 0 ×ˢ Set.univ.pi (Fin.tail E) := by
          ext ⟨x₀, x'⟩
          simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_iff_succ,
            Fin.cons_zero, Fin.cons_succ, Fin.tail]
        rw [hpre, Measure.prod_prod, Fin.prod_univ_succ]
        congr 1
        dsimp only [μ_tail]
        rw [← pi_restrict_Ioc_eq_restrict_openClosedRect, Measure.pi_pi]
        rfl
      rw [h1d, lintegral_map (((hg_meas j).pow_const 2).ennreal_ofReal)
        (Measurable.of_eval fun i ↦ by
          cases i using Fin.cases with
          | zero => exact measurable_fst
          | succ l => exact (measurable_pi_apply l).comp measurable_snd)]
    change C₀ * ((((2 * r).factorial : ℕ) : ℝ≥0∞) ^ k *
      (∏ i : Fin k, ENNReal.ofReal (C₁ i.succ)) ^ r *
      ∏ j : Fin (2 * r),
        (∫⁻ y in openClosedRect (Fin.tail s) (Fin.tail t), ENNReal.ofReal (H j y ^ 2)) ^
          ((1 : ℝ) / 2)) = _
    simp_rw [hH_sq_eq]
    dsimp only [C₀]
    rw [pow_succ', Fin.prod_univ_succ (f := fun i : Fin (k + 1) ↦ ENNReal.ofReal (C₁ i)), mul_pow]
    ring

end KacStroockKernelBounds

end Papers.arxiv_2504_00733
