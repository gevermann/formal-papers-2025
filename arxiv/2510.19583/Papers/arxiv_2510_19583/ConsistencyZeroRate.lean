module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath
   Basu, "Robust Rank Estimation for Noisy Matrices", arXiv:2510.19583 (v1),
   https://arxiv.org/abs/2510.19583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19583.ConsistencyZeroScale

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scale-Ratio Concentration Rate and Rank-One Scale Consistency Under Pure Noise

Establishes the second-order Taylor rate $|r_0 - 1| = O_P((np)^{-5/12})$ for the rank-zero scale
ratio $r_0 = \sigma_0 / \widehat{\sigma}_\alpha^{(0)}$ and box-uniform rank-one scale consistency
$\widehat{\sigma}_\alpha^{(1)} / \sigma_0 \xrightarrow{P} 1$ under pure i.i.d. standard Gaussian
noise for Roy, Ghosh, and Basu, *"Robust Rank Estimation for Noisy Matrices"*, arXiv:2510.19583v1,
under standard Lean axioms.

## Main declarations

* `taylor_two_of_hasDerivAt`: second-order mean-value Taylor remainder via Rolle's theorem.
* `gaussEmpObjD1`, `gaussEmpObjD2`, `hasDerivAt_gaussEmpObj`, `hasDerivAt_gaussEmpObjD1`,
  `exists_lipschitz_gaussEmpObjD2`: first and second $r$-derivatives of `gaussEmpObj` and uniform
  Lipschitz bound for `gaussEmpObjD2` on $[1/2, 2]$.
* `integral_gaussTermD1_one`, `integral_gaussTermD2_one`, `exists_bound_gaussTermD2_one`: exact
  standard normal moments of `gaussTermD1 α 1` and `gaussTermD2 α 1`, proving
  $\mathbb{E}[\Psi_0'(1)] = 0$ and $\mathbb{E}[\Psi_0''(1)] = \frac{2+\alpha^2}{1+\alpha} d > 0$.
* `tendsto_rank_zero_box_scale_rate`: high-probability rate $|r_0 - 1| \le (np)^{-5/12}$ and
  consistency $\widehat{\sigma}_\alpha^{(0)} / \sigma_0 \xrightarrow{P} 1$.
* `abs_gaussianPDFReal_rpow_sub_le`, `exists_abs_rescaled_dpdObjective_one_sub_gaussEmpObj_le`,
  `tendsto_rank_one_box_scale_consistency`: global Lipschitz bound on $\phi^\alpha$, deterministic
  $(np)^{-1/8}$ rank-one perturbation bound, and $\widehat{\sigma}_\alpha^{(1)} / \sigma_0
  \xrightarrow{P} 1$.
-/

public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2510_19583

/-! ## Second-Order Taylor Formula and Empirical Scale Derivatives -/

/-- Second-order Taylor expansion with Lagrange remainder from two pointwise `HasDerivAt`
assumptions on `[min a b, max a b]`. -/
theorem taylor_two_of_hasDerivAt {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf' : ∀ x ∈ Icc (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Icc (min a b) (max a b), HasDerivAt f' (f'' x) x) :
    ∃ ξ ∈ Icc (min a b) (max a b),
      f b - f a = f' a * (b - a) + (f'' ξ / 2) * (b - a) ^ 2 := by
  let K : ℝ := (f b - f a - f' a * (b - a)) / (b - a) ^ 2
  let g : ℝ → ℝ := fun x ↦ f x - f a - f' a * (x - a) - K * (x - a) ^ 2
  let g' : ℝ → ℝ := fun x ↦ f' x - f' a - 2 * K * (x - a)
  have hg' : ∀ x ∈ Icc (min a b) (max a b), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ f' a * (u - a)) (f' a) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (f' a)
    have hq : HasDerivAt (fun u : ℝ ↦ K * (u - a) ^ 2) (2 * K * (x - a)) x := by
      have hsq := (((hasDerivAt_id x).sub_const a).pow 2).const_mul K
      refine hsq.congr_deriv ?_
      simp only [id_eq]; ring
    have hc := (((hf' x hx).sub_const (f a)).sub hp).sub hq
    exact hc.congr_deriv (by dsimp [g'])
  have hg'' : ∀ x ∈ Icc (min a b) (max a b), HasDerivAt g' (f'' x - 2 * K) x := fun x hx ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * K * (u - a)) (2 * K) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (2 * K)
    exact ((hf'' x hx).sub_const (f' a)).sub hlin
  have hga : g a = 0 := by simp [g]
  have hg'a : g' a = 0 := by simp [g']
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hmin : min a b = a := min_eq_left hab.le
    have hmax : max a b = b := max_eq_right hab.le
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hgb : g b = 0 := by
      dsimp only [g, K]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hba0)]; ring
    have hgc : ContinuousOn g (Icc a b) := fun x hx ↦
      (hg' x (by rw [hmin, hmax]; exact hx)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hgc0⟩ := exists_hasDerivAt_eq_zero hab hgc (hga.trans hgb.symm)
      fun x hx ↦ hg' x (by rw [hmin, hmax]; exact Ioo_subset_Icc_self hx)
    have hgc' : ContinuousOn g' (Icc a c) := fun x hx ↦
      (hg'' x (by rw [hmin, hmax]; exact ⟨hx.1, hx.2.trans hc.2.le⟩)
        ).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hc.1 hgc' (hg'a.trans hgc0.symm)
      fun x hx ↦ hg'' x (by rw [hmin, hmax]; exact ⟨hx.1.le, hx.2.le.trans hc.2.le⟩)
    refine ⟨ξ, by rw [hmin, hmax]; exact ⟨hξ.1.le, hξ.2.le.trans hc.2.le⟩, ?_⟩
    have hK : K = f'' ξ / 2 := by linarith
    calc f b - f a = f' a * (b - a) + K * (b - a) ^ 2 := by
          dsimp [K]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hba0)]; ring
      _ = _ := by rw [hK]
  · exact ⟨a, by simp, by ring⟩
  · have hmin : min a b = b := min_eq_right hba.le
    have hmax : max a b = a := max_eq_left hba.le
    have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hba.ne
    have hgb : g b = 0 := by
      dsimp only [g, K]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hba0)]; ring
    have hgc : ContinuousOn g (Icc b a) := fun x hx ↦
      (hg' x (by rw [hmin, hmax]; exact hx)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hgc0⟩ := exists_hasDerivAt_eq_zero hba hgc (hgb.trans hga.symm)
      fun x hx ↦ hg' x (by rw [hmin, hmax]; exact Ioo_subset_Icc_self hx)
    have hgc' : ContinuousOn g' (Icc c a) := fun x hx ↦
      (hg'' x (by rw [hmin, hmax]; exact ⟨hc.1.le.trans hx.1, hx.2⟩)
        ).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ0⟩ := exists_hasDerivAt_eq_zero hc.2 hgc' (hgc0.trans hg'a.symm)
      fun x hx ↦ hg'' x (by rw [hmin, hmax]; exact ⟨hc.1.le.trans hx.1.le, hx.2.le⟩)
    refine ⟨ξ, by rw [hmin, hmax]; exact ⟨hc.1.le.trans hξ.1.le, hξ.2.le⟩, ?_⟩
    have hK : K = f'' ξ / 2 := by linarith
    calc f b - f a = f' a * (b - a) + K * (b - a) ^ 2 := by
          dsimp [K]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hba0)]; ring
      _ = _ := by rw [hK]

/-- First $r$-derivative of `gaussEmpObj`. -/
noncomputable def gaussEmpObjD1 {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (r : ℝ) : ℝ :=
  α * r ^ (α - 1) * densityPowerIntegral (gaussianPDFReal 0 1) α -
    (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
      ∑ i : Fin n, ∑ j : Fin p, gaussTermD1 α r (E i j))

/-- Definitional unfolding of `gaussEmpObjD1`. -/
theorem gaussEmpObjD1_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (r : ℝ) :
    gaussEmpObjD1 α E r = α * r ^ (α - 1) * densityPowerIntegral (gaussianPDFReal 0 1) α -
      (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, gaussTermD1 α r (E i j)) := by rfl

/-- Second $r$-derivative of `gaussEmpObj`. -/
noncomputable def gaussEmpObjD2 {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (r : ℝ) : ℝ :=
  α * (α - 1) * r ^ (α - 2) * densityPowerIntegral (gaussianPDFReal 0 1) α -
    (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
      ∑ i : Fin n, ∑ j : Fin p, gaussTermD2 α r (E i j))

/-- Definitional unfolding of `gaussEmpObjD2`. -/
theorem gaussEmpObjD2_def {n p : ℕ} (α : ℝ) (E : Fin n → Fin p → ℝ) (r : ℝ) :
    gaussEmpObjD2 α E r =
      α * (α - 1) * r ^ (α - 2) * densityPowerIntegral (gaussianPDFReal 0 1) α -
        (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p, gaussTermD2 α r (E i j)) := by rfl

/-- `HasDerivAt` of `gaussEmpObj` is `gaussEmpObjD1` for $r > 0$. -/
theorem hasDerivAt_gaussEmpObj {n p : ℕ} {α r : ℝ} (hr : 0 < r) (E : Fin n → Fin p → ℝ) :
    HasDerivAt (gaussEmpObj α E) (gaussEmpObjD1 α E r) r := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α)
      (α * r ^ (α - 1) * densityPowerIntegral (gaussianPDFReal 0 1) α) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).mul_const _
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ i : Fin n, ∑ j : Fin p, gaussTerm α u (E i j))
      (∑ i : Fin n, ∑ j : Fin p, gaussTermD1 α r (E i j)) r :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_gaussTerm hr
  have h2 := hsum.const_mul (1 / ((n : ℝ) * (p : ℝ))) |>.const_mul (1 + 1 / α)
  exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.sub_apply]; exact gaussEmpObj_def α E u)).congr_deriv
    (gaussEmpObjD1_def α E r).symm

/-- `HasDerivAt` of `gaussEmpObjD1` is `gaussEmpObjD2` for $r > 0$. -/
theorem hasDerivAt_gaussEmpObjD1 {n p : ℕ} {α r : ℝ} (hr : 0 < r) (E : Fin n → Fin p → ℝ) :
    HasDerivAt (gaussEmpObjD1 α E) (gaussEmpObjD2 α E r) r := by
  have h1 : HasDerivAt
      (fun u : ℝ ↦ α * u ^ (α - 1) * densityPowerIntegral (gaussianPDFReal 0 1) α)
      (α * (α - 1) * r ^ (α - 2) * densityPowerIntegral (gaussianPDFReal 0 1) α) r := by
    have hd := ((Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := α - 1)).const_mul α).mul_const
      (densityPowerIntegral (gaussianPDFReal 0 1) α)
    refine hd.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]; ring
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ i : Fin n, ∑ j : Fin p, gaussTermD1 α u (E i j))
      (∑ i : Fin n, ∑ j : Fin p, gaussTermD2 α r (E i j)) r :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_gaussTermD1 hr
  have h2 := hsum.const_mul (1 / ((n : ℝ) * (p : ℝ))) |>.const_mul (1 + 1 / α)
  exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.sub_apply]; exact gaussEmpObjD1_def α E u)).congr_deriv
    (gaussEmpObjD2_def α E r).symm

/-- Uniform Lipschitz bound on `gaussEmpObjD2` over $r \in [1/2, 2]$, independent of $(n, p, E)$. -/
theorem exists_lipschitz_gaussEmpObjD2 {α : ℝ} (hα : 0 < α) :
    ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ (n p : ℕ), n ≠ 0 → p ≠ 0 → ∀ (E : Fin n → Fin p → ℝ) (r₁ r₂ : ℝ),
      r₁ ∈ Icc (1 / 2 : ℝ) 2 → r₂ ∈ Icc (1 / 2 : ℝ) 2 →
      |gaussEmpObjD2 α E r₁ - gaussEmpObjD2 α E r₂| ≤ M₂ * |r₁ - r₂| := by
  obtain ⟨M₃, hM₃, hD3⟩ := exists_bound_gaussTermD3 hα
  let d := densityPowerIntegral (gaussianPDFReal 0 1) α
  have hd_pos : 0 < d := by
    dsimp [d]; rw [densityPowerIntegral_gaussianPDFReal (by linarith)]; positivity
  let R := max ((1 / 2 : ℝ) ^ (α - 3)) ((2 : ℝ) ^ (α - 3))
  let M₂ := |α * (α - 1) * (α - 2)| * d * R + (1 + 1 / α) * M₃
  refine ⟨M₂, by positivity, fun n p hn hp E r₁ r₂ hr₁ hr₂ ↦ ?_⟩
  let empD3 (r : ℝ) : ℝ :=
    α * (α - 1) * (α - 2) * r ^ (α - 3) * d -
      (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, gaussTermD3 α r (E i j))
  refine @abs_sub_le_of_hasDerivAt_Icc (gaussEmpObjD2 α E) empD3 M₂ r₁ r₂ hr₁ hr₂
    (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · have hr_pos : 0 < r := by linarith [hr.1]
    have h1 : HasDerivAt (fun u : ℝ ↦ α * (α - 1) * u ^ (α - 2) * d)
        (α * (α - 1) * (α - 2) * r ^ (α - 3) * d) r := by
      have hd := ((Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')
        (p := α - 2)).const_mul (α * (α - 1))).mul_const d
      refine hd.congr_deriv ?_
      rw [show α - 2 - 1 = α - 3 by ring]; ring
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ i : Fin n, ∑ j : Fin p, gaussTermD2 α u (E i j))
        (∑ i : Fin n, ∑ j : Fin p, gaussTermD3 α r (E i j)) r :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_gaussTermD2 hr_pos
    have h2 := hsum.const_mul (1 / ((n : ℝ) * (p : ℝ))) |>.const_mul (1 + 1 / α)
    exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
        dsimp only [Pi.sub_apply]; exact gaussEmpObjD2_def α E u)).congr_deriv
      (by dsimp [empD3])
  · have hnp : (0 : ℝ) < (n : ℝ) * (p : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
    have hterm1 : |α * (α - 1) * (α - 2) * r ^ (α - 3) * d| ≤
        |α * (α - 1) * (α - 2)| * d * R := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hr.1]) _),
        abs_of_pos hd_pos, show |α * (α - 1) * (α - 2)| * r ^ (α - 3) * d =
          |α * (α - 1) * (α - 2)| * d * r ^ (α - 3) by ring]
      exact mul_le_mul_of_nonneg_left (rpow_le_on_half_two hr.1 hr.2) (by positivity)
    have hterm2 : |(1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, gaussTermD3 α r (E i j))| ≤ (1 + 1 / α) * M₃ := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + 1 / α),
        abs_of_pos (one_div_pos.mpr hnp)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hD3 r hr (E i j))) (by positivity)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnp.ne']
    exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)

/-! ## Gaussian Expectations and Bounds at $r = 1$ -/

/-- Exact standard normal expectation $\mathbb{E}[D_1(\alpha, 1, Z)] = \frac{\alpha^2}{1+\alpha}
\| \phi \|_{1+\alpha}^{1+\alpha}$, yielding $\mathbb{E}[\Psi_0'(1)] = 0$. -/
theorem integral_gaussTermD1_one {α : ℝ} (hα : 0 < α) :
    (∫ z : ℝ, gaussTermD1 α 1 z * gaussianPDFReal 0 1 z) =
      (α ^ 2 / (1 + α)) * densityPowerIntegral (gaussianPDFReal 0 1) α := by
  have h1a : 0 < 1 + α := by linarith
  have hcongr : (fun z : ℝ ↦ gaussTermD1 α 1 z * gaussianPDFReal 0 1 z) =
      fun z : ℝ ↦ α * (gaussianPDFReal 0 1 z) ^ (1 + α) -
        α * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α)) := funext fun z ↦ by
    rw [gaussTermD1_def, Real.one_rpow, one_mul, one_mul]
    have hadd : (gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z =
        (gaussianPDFReal 0 1 z) ^ (1 + α) := by
      rw [add_comm, Real.rpow_add_one (gaussianPDFReal_zero_one_pos z).ne']
    calc α * (1 - z ^ 2) * (gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z
        = α * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z) -
            α * (z ^ 2 * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z)) := by ring
      _ = _ := by rw [hadd]
  have h0b : Integrable (fun z : ℝ ↦ (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 0 (by linarith : -1 < α)
  have h2b : Integrable (fun z : ℝ ↦ z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 1 (by linarith : -1 < α)
  have h0 := h0b.const_mul α
  have h2 := h2b.const_mul α
  rw [hcongr, integral_sub h0 h2, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_rpow (by linarith), integral_sq_mul_gaussianPDFReal_rpow (by linarith),
    densityPowerIntegral_gaussianPDFReal (by linarith)]
  have hrp : (1 + α) ^ (-(1 : ℝ) / 2) = (1 + α) * (1 + α) ^ (-(3 : ℝ) / 2) := by
    conv_lhs => rw [show (-(1 : ℝ) / 2 : ℝ) = 1 + (-(3 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' h1a.le (by norm_num)]
  rw [hrp]; field_simp [h1a.ne']; ring

/-- Exact standard normal expectation of `gaussTermD2 α 1`, giving
$\mathbb{E}[\Psi_0''(1)] = \frac{2+\alpha^2}{1+\alpha} \|\phi\|_{1+\alpha}^{1+\alpha} > 0$. -/
theorem integral_gaussTermD2_one {α : ℝ} (hα : 0 < α) :
    (∫ z : ℝ, gaussTermD2 α 1 z * gaussianPDFReal 0 1 z) =
      (α * (α - 1) - α * (2 * α + 1) / (1 + α) + 3 * α ^ 2 / (1 + α) ^ 2) *
        densityPowerIntegral (gaussianPDFReal 0 1) α := by
  have h1a : 0 < 1 + α := by linarith
  have hcongr : (fun z : ℝ ↦ gaussTermD2 α 1 z * gaussianPDFReal 0 1 z) =
      fun z : ℝ ↦ (α * (α - 1) * (gaussianPDFReal 0 1 z) ^ (1 + α) -
        α * (2 * α + 1) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α))) +
        α ^ 2 * (z ^ 4 * (gaussianPDFReal 0 1 z) ^ (1 + α)) := funext fun z ↦ by
    rw [gaussTermD2_def, Real.one_rpow, one_mul, one_mul]
    have hadd : (gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z =
        (gaussianPDFReal 0 1 z) ^ (1 + α) := by
      rw [add_comm, Real.rpow_add_one (gaussianPDFReal_zero_one_pos z).ne']
    calc (α * (α - 1) - α * (2 * α + 1) * z ^ 2 + α ^ 2 * z ^ 4) *
          (gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z
        = α * (α - 1) * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z) -
            α * (2 * α + 1) * (z ^ 2 * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z)) +
            α ^ 2 * (z ^ 4 * ((gaussianPDFReal 0 1 z) ^ α * gaussianPDFReal 0 1 z)) := by ring
      _ = _ := by rw [hadd]
  have h0b : Integrable (fun z : ℝ ↦ (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 0 (by linarith : -1 < α)
  have h2b : Integrable (fun z : ℝ ↦ z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 1 (by linarith : -1 < α)
  have h4b : Integrable (fun z : ℝ ↦ z ^ 4 * (gaussianPDFReal 0 1 z) ^ (1 + α)) := by
    simpa using integrable_even_pow_mul_gaussianPDFReal_rpow 2 (by linarith : -1 < α)
  have h0 := h0b.const_mul (α * (α - 1))
  have h2 := h2b.const_mul (α * (2 * α + 1))
  have h4 := h4b.const_mul (α ^ 2)
  have h02 : Integrable (fun z : ℝ ↦ α * (α - 1) * (gaussianPDFReal 0 1 z) ^ (1 + α) -
      α * (2 * α + 1) * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ (1 + α))) := h0.sub h2
  rw [hcongr, integral_add h02 h4, integral_sub h0 h2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_gaussianPDFReal_rpow (by linarith),
    integral_sq_mul_gaussianPDFReal_rpow (by linarith),
    integral_pow_four_mul_gaussianPDFReal_rpow (by linarith),
    densityPowerIntegral_gaussianPDFReal (by linarith)]
  have hrp1 : (1 + α) ^ (-(1 : ℝ) / 2) = (1 + α) ^ 2 * (1 + α) ^ (-(5 : ℝ) / 2) := by
    conv_lhs => rw [show (-(1 : ℝ) / 2 : ℝ) = 2 + (-(5 : ℝ) / 2) by norm_num,
      Real.rpow_add h1a, Real.rpow_two]
  have hrp2 : (1 + α) ^ (-(3 : ℝ) / 2) = (1 + α) * (1 + α) ^ (-(5 : ℝ) / 2) := by
    conv_lhs => rw [show (-(3 : ℝ) / 2 : ℝ) = 1 + (-(5 : ℝ) / 2) by norm_num,
      Real.rpow_one_add' h1a.le (by norm_num)]
  rw [hrp1, hrp2]; field_simp [h1a.ne']

/-- Uniform bound on $|D_2(\alpha, 1, z)|$ over $z \in \mathbb{R}$. -/
theorem exists_bound_gaussTermD2_one {α : ℝ} (hα : 0 < α) :
    ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ z : ℝ, |gaussTermD2 α 1 z| ≤ M₂ := by
  let P := (2 * Real.pi) ^ (-α / 2)
  let B₀ := |α * (α - 1)|
  let B₂ := α * (2 * α + 1)
  let B₄ := α ^ 2
  let M₂ := (B₀ + B₂ * (2 / α) + B₄ * (4 / α) ^ 2 + 1) * P
  refine ⟨M₂, by positivity, fun z ↦ ?_⟩
  have hy := abs_pow_mul_gaussianPDFReal_rpow_le hα z
  have hphi_le : (gaussianPDFReal 0 1 z) ^ α ≤ P :=
    (Real.rpow_le_rpow (gaussianPDFReal_zero_one_pos _).le (gaussianPDFReal_zero_one_le_zero _)
      hα.le).trans_eq (by
        rw [gaussianPDFReal_zero_one_zero, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        congr 1; ring)
  have hphi_nn : 0 ≤ (gaussianPDFReal 0 1 z) ^ α :=
    Real.rpow_nonneg (gaussianPDFReal_zero_one_pos _).le _
  rw [gaussTermD2_def, Real.one_rpow, one_mul, one_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (gaussianPDFReal_zero_one_pos _) _)]
  have habs_p : |α * (α - 1) - α * (2 * α + 1) * z ^ 2 + α ^ 2 * z ^ 4| ≤
      B₀ + B₂ * z ^ 2 + B₄ * z ^ 4 := by
    have h1 : |α * (α - 1) - α * (2 * α + 1) * z ^ 2| ≤ B₀ + B₂ * z ^ 2 := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
    exact ((abs_add_le _ _).trans (add_le_add h1
      (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ α ^ 2 * z ^ 4))))).trans_eq (by ring)
  calc |α * (α - 1) - α * (2 * α + 1) * z ^ 2 + α ^ 2 * z ^ 4| * (gaussianPDFReal 0 1 z) ^ α
      ≤ (B₀ + B₂ * z ^ 2 + B₄ * z ^ 4) * (gaussianPDFReal 0 1 z) ^ α :=
        mul_le_mul_of_nonneg_right habs_p hphi_nn
    _ = B₀ * (gaussianPDFReal 0 1 z) ^ α + B₂ * (z ^ 2 * (gaussianPDFReal 0 1 z) ^ α) +
          B₄ * (z ^ 4 * (gaussianPDFReal 0 1 z) ^ α) := by ring
    _ ≤ B₀ * P + B₂ * ((2 / α) * P) + B₄ * ((4 / α) ^ 2 * P) := by
        have hB₀ : 0 ≤ B₀ := abs_nonneg _
        have hB₂ : 0 ≤ B₂ := by positivity
        have hB₄ : 0 ≤ B₄ := by positivity
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hphi_le hB₀)
            (mul_le_mul_of_nonneg_left hy.1 hB₂))
          (mul_le_mul_of_nonneg_left hy.2.2.1 hB₄)
    _ ≤ M₂ := by dsimp [M₂]; nlinarith [show 0 ≤ P by positivity]

private lemma rescaled_dpdObjective_zero_eval_eq_gaussEmpObj {n p r : ℕ} (hn : n ≠ 0) (hp : p ≠ 0)
    (α : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (θ : NoisyCompactSVD n p r) (hθ : 0 < θ.sigma)
    (heval : θ.eval = 0) (E : Fin n → Fin p → ℝ) :
    σ₀ ^ α * dpdObjective (gaussianPDFReal 0 1) α θ (Matrix.of fun i j ↦ σ₀ * E i j) =
      gaussEmpObj α E (σ₀ / θ.sigma) := by
  rw [dpdObjective_eq_sub_avg hn hp, gaussEmpObj_def, mul_sub]
  have hpow : σ₀ ^ α * θ.sigma ^ (-α) = (σ₀ / θ.sigma) ^ α := by
    rw [Real.rpow_neg hθ.le, ← div_eq_mul_inv, Real.div_rpow hσ₀.le hθ.le]
  congr 1
  · rw [← mul_assoc, hpow]
  · have hterm (i : Fin n) (j : Fin p) :
        σ₀ ^ α * (θ.sigma ^ (-α) *
          (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
            θ.eval i j) / θ.sigma|)) ^ α) =
        gaussTerm α (σ₀ / θ.sigma) (E i j) := by
      rw [heval, Matrix.zero_apply, sub_zero, Matrix.of_apply, gaussianPDFReal_zero_one_abs,
        show σ₀ * E i j / θ.sigma = (σ₀ / θ.sigma) * E i j by ring, ← mul_assoc, hpow,
        gaussTerm_def]
    have hsum_eq :
        σ₀ ^ α * ∑ i : Fin n, ∑ j : Fin p, θ.sigma ^ (-α) *
          (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
            θ.eval i j) / θ.sigma|)) ^ α =
        ∑ i : Fin n, ∑ j : Fin p, gaussTerm α (σ₀ / θ.sigma) (E i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hterm i j
    calc σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p, θ.sigma ^ (-α) *
            (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
              θ.eval i j) / θ.sigma|)) ^ α)
        = (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * (σ₀ ^ α * ∑ i : Fin n, ∑ j : Fin p,
            θ.sigma ^ (-α) * (gaussianPDFReal 0 1 (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j -
              θ.eval i j) / θ.sigma|)) ^ α) := by ring
      _ = (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
            ∑ i : Fin n, ∑ j : Fin p, gaussTerm α (σ₀ / θ.sigma) (E i j)) := by
          rw [hsum_eq]; ring

/-! ## Rank-Zero Scale-Ratio Rate $|r_0 - 1| \le (np)^{-5/12}$ -/

/-- Under pure i.i.d. standard Gaussian noise, any rank-zero box-bounded estimator `θ₀` with
$\theta_0.\sigma \in [\sigma_0 / 2, 2\sigma_0]$ and $H_\alpha^{(0)}(\theta_0) \le
H_\alpha^{(0)}(0, \sigma_0)$ satisfies $|\sigma_0 / \theta_0.\sigma - 1| \le (np)^{-5/12}$
with probability tending to $1$ and $\theta_0.\sigma / \sigma_0 \xrightarrow{P} 1$. -/
theorem tendsto_rank_zero_box_scale_rate
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {σ₀ : ι → ℝ} {α : ℝ} (hα : 0 < α)
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop) (hp : Tendsto (fun m ↦ (p m : ℝ)) l atTop)
    (hσ₀ : ∀ m, 0 < σ₀ m) {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (gaussianReal 0 1) (P m))
    (θ₀ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 0)
    (hθ₀_box : ∀ m ω, (1 / 2 : ℝ) * σ₀ m ≤ (θ₀ m ω).sigma ∧ (θ₀ m ω).sigma ≤ 2 * σ₀ m)
    (hθ₀_opt : ∀ m ω, dpdObjective (gaussianPDFReal 0 1) α (θ₀ m ω)
        (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤
      dpdObjective (gaussianPDFReal 0 1) α
        (⟨⟨0, 0, 0⟩, σ₀ m⟩ : NoisyCompactSVD (n m) (p m) 0)
        (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)) :
    Tendsto (fun m ↦ (P m).real {ω |
      ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) < |σ₀ m / (θ₀ m ω).sigma - 1|}) l (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ |(θ₀ m ω).sigma / σ₀ m - 1|}) l (𝓝 0) := by
  obtain ⟨M_lip2, hM_lip2, hL_d2⟩ := exists_lipschitz_gaussEmpObjD2 hα
  obtain ⟨M₁, hM₁, hD1⟩ := exists_bound_gaussTermD1 hα
  obtain ⟨M₂, hM₂, hD2⟩ := exists_bound_gaussTermD2_one hα
  let d := densityPowerIntegral (gaussianPDFReal 0 1) α
  have hd_pos : 0 < d := by
    dsimp [d]; rw [densityPowerIntegral_gaussianPDFReal (by linarith)]; positivity
  let c₂ : ℝ := ((2 + α ^ 2) / (1 + α)) * d
  have hc₂_pos : 0 < c₂ := by positivity
  let η : ℝ := min (1 / 4 : ℝ) (c₂ / (4 * M_lip2))
  have hη₀ : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Δ, hΔ, hgap⟩ := exists_gap_gaussRankZeroPopObj hα hη₀ hη₁
  have h1a : 0 < 1 + 1 / α := by positivity
  have ht_unif := tendsto_unif_gaussEmpObj hα hn hp hindep hlaw (half_pos hΔ)
  let B_d2 : ℝ := M₂ ^ 2 / (c₂ / (4 * (1 + 1 / α))) ^ 2
  have ht_d2 : Tendsto (fun m ↦ (P m).real {ω | c₂ / 4 ≤
      |gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) 1 - c₂|}) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := B_d2)).mul
          (tendsto_inv_atTop_zero.comp (hn.atTop_mul_atTop₀ hp)))
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    have hn_ne : n m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)
    have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
    have _ := (hlaw m (⟨0, Nat.pos_of_ne_zero hn_ne⟩,
      ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
    let μ₂ : ℝ := (α * (α - 1) - α * (2 * α + 1) / (1 + α) + 3 * α ^ 2 / (1 + α) ^ 2) * d
    have heq_mean : α * (α - 1) * (1 : ℝ) ^ (α - 2) * d - (1 + 1 / α) * μ₂ = c₂ := by
      dsimp [μ₂, c₂]; rw [Real.one_rpow]; field_simp [hα.ne', (by linarith : 1 + α ≠ 0)]; ring
    have hset : {ω | c₂ / 4 ≤ |gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) 1 - c₂|} =
        {ω | c₂ / (4 * (1 + 1 / α)) ≤ |(1 / ((n m : ℝ) * (p m : ℝ))) *
          (∑ i : Fin (n m), ∑ j : Fin (p m), gaussTermD2 α 1 (E m (i, j) ω)) - μ₂|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      have hdiff : gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) 1 - c₂ = -(1 + 1 / α) *
          ((1 / ((n m : ℝ) * (p m : ℝ))) *
            (∑ i : Fin (n m), ∑ j : Fin (p m), gaussTermD2 α 1 (E m (i, j) ω)) - μ₂) := by
        rw [gaussEmpObjD2_def, ← heq_mean]; dsimp only [d]; ring
      rw [hdiff, abs_mul, abs_neg, abs_of_pos h1a,
        show c₂ / 4 = (1 + 1 / α) * (c₂ / (4 * (1 + 1 / α))) by field_simp [h1a.ne']]
      exact mul_le_mul_iff_right₀ h1a
    rw [hset]
    refine (avg_iid_chebyshev_bound (n m) (p m) hn_ne hp_ne (hindep m) (hlaw m)
      (by
        rw [funext fun z ↦ gaussTermD2_def α 1 z]
        simp only [Real.one_rpow, one_mul]
        exact (((continuous_const.sub ((continuous_pow 2).const_mul (α * (2 * α + 1)))).add
          ((continuous_pow 4).const_mul (α ^ 2))).mul
          (continuous_gaussianPDFReal_zero_one.rpow_const fun _ ↦
            Or.inl (gaussianPDFReal_zero_one_pos _).ne')).measurable)
      hD2 (integral_gaussTermD2_one hα) (ε := c₂ / (4 * (1 + 1 / α))) (by positivity)).trans_eq ?_
    dsimp [B_d2]; field_simp [hnm.ne', hpm.ne', hc₂_pos.ne', h1a.ne']
  let B_d1 : ℝ := M₁ ^ 2 / (c₂ / (4 * (1 + 1 / α))) ^ 2
  have ht_d1 : Tendsto (fun m ↦ (P m).real {ω |
      (c₂ / 4) * ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) ≤
      |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1|}) l (𝓝 0) := by
    have hpow_t : Tendsto (fun m ↦ B_d1 * ((n m : ℝ) * (p m : ℝ)) ^ (-(1 / 6 : ℝ))) l (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := B_d1)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp (hn.atTop_mul_atTop₀ hp))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hpow_t
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    have hn_ne : n m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)
    have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
    have _ := (hlaw m (⟨0, Nat.pos_of_ne_zero hn_ne⟩,
      ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
    let np : ℝ := (n m : ℝ) * (p m : ℝ)
    have hnp : 0 < np := mul_pos hnm hpm
    let μ₁ : ℝ := (α ^ 2 / (1 + α)) * d
    have heq_mean : α * (1 : ℝ) ^ (α - 1) * d - (1 + 1 / α) * μ₁ = 0 := by
      dsimp [μ₁]; rw [Real.one_rpow]; field_simp [hα.ne', (by linarith : 1 + α ≠ 0)]; ring
    have hset : {ω | (c₂ / 4) * np ^ (-(5 / 12 : ℝ)) ≤
        |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1|} =
        {ω | (c₂ / (4 * (1 + 1 / α))) * np ^ (-(5 / 12 : ℝ)) ≤
          |(1 / np) * (∑ i : Fin (n m), ∑ j : Fin (p m), gaussTermD1 α 1 (E m (i, j) ω)) -
            μ₁|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      have hdiff : gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1 = -(1 + 1 / α) *
          ((1 / np) * (∑ i : Fin (n m), ∑ j : Fin (p m), gaussTermD1 α 1 (E m (i, j) ω)) -
            μ₁) := by
        rw [gaussEmpObjD1_def, show α * (1 : ℝ) ^ (α - 1) * d = (1 + 1 / α) * μ₁ by linarith]
        dsimp only [d, np]; ring
      rw [hdiff, abs_mul, abs_neg, abs_of_pos h1a,
        show (c₂ / 4) * np ^ (-(5 / 12 : ℝ)) =
          (1 + 1 / α) * ((c₂ / (4 * (1 + 1 / α))) * np ^ (-(5 / 12 : ℝ))) by
          field_simp [h1a.ne']]
      exact mul_le_mul_iff_right₀ h1a
    rw [hset]
    have hcheb := avg_iid_chebyshev_bound (n m) (p m) hn_ne hp_ne (hindep m) (hlaw m)
      (by
        rw [funext fun z ↦ gaussTermD1_def α 1 z]
        simp only [Real.one_rpow, one_mul]
        exact (((continuous_const.sub (continuous_pow 2)).const_mul α).mul
          (continuous_gaussianPDFReal_zero_one.rpow_const fun _ ↦
            Or.inl (gaussianPDFReal_zero_one_pos _).ne')).measurable)
      (fun z ↦ hD1 1 ⟨by norm_num, by norm_num⟩ z) (integral_gaussTermD1_one hα)
      (ε := (c₂ / (4 * (1 + 1 / α))) * np ^ (-(5 / 12 : ℝ))) (by positivity)
    have hexp_np : (np * (np ^ (-(5 / 12 : ℝ))) ^ 2)⁻¹ = np ^ (-(1 / 6 : ℝ)) := by
      rw [← Real.rpow_natCast (np ^ _) 2, ← Real.rpow_mul hnp.le,
        ← Real.rpow_one_add' hnp.le (by norm_num : (1 : ℝ) + -(5 / 12 : ℝ) * (2 : ℕ) ≠ 0),
        ← Real.rpow_neg hnp.le]
      congr 1; norm_num
    refine hcheb.trans_eq ?_
    calc M₁ ^ 2 / ((n m : ℝ) * (p m : ℝ) *
          (c₂ / (4 * (1 + 1 / α)) * np ^ (-(5 / 12 : ℝ))) ^ 2)
        = (M₁ ^ 2 / (c₂ / (4 * (1 + 1 / α))) ^ 2) * (np * (np ^ (-(5 / 12 : ℝ))) ^ 2)⁻¹ := by
          dsimp [np]; ring
      _ = B_d1 * ((n m : ℝ) * (p m : ℝ)) ^ (-(1 / 6 : ℝ)) := by rw [hexp_np]
  have hrate : Tendsto (fun m ↦ (P m).real {ω |
      ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) < |σ₀ m / (θ₀ m ω).sigma - 1|}) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (by simpa only [add_zero] using (ht_unif.add ht_d2).add ht_d1)
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)]
      with m hnm hpm
    have hn_ne : n m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)
    have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
    have _ := (hlaw m (⟨0, Nat.pos_of_ne_zero hn_ne⟩,
      ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
    let U₁ : Set (Ω m) := {ω | ∃ r ∈ Icc (1 / 2 : ℝ) 2,
      Δ / 2 ≤ |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r - gaussRankZeroPopObj α r|}
    let U₂ : Set (Ω m) := {ω | c₂ / 4 ≤ |gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) 1 - c₂|}
    let U₃ : Set (Ω m) := {ω | (c₂ / 4) * ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) ≤
      |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1|}
    have hsub : {ω | ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) < |σ₀ m / (θ₀ m ω).sigma - 1|} ⊆
        U₁ ∪ U₂ ∪ U₃ := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
      dsimp only [U₁] at h1; simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at h1
      dsimp only [U₂] at h2; simp only [Set.mem_ofPred_eq, not_le] at h2
      dsimp only [U₃] at h3; simp only [Set.mem_ofPred_eq, not_le] at h3
      let r₀ := σ₀ m / (θ₀ m ω).sigma
      have hθ₀_pos : 0 < (θ₀ m ω).sigma := lt_of_lt_of_le (mul_pos (by norm_num) (hσ₀ m))
        (hθ₀_box m ω).1
      have hr₀_mem : r₀ ∈ Icc (1 / 2 : ℝ) 2 := ⟨(le_div_iff₀ hθ₀_pos).mpr (by
          linarith [(hθ₀_box m ω).2]), (div_le_iff₀ hθ₀_pos).mpr (by linarith [(hθ₀_box m ω).1])⟩
      have h1_mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
      have hopt : gaussEmpObj α (fun i j ↦ E m (i, j) ω) r₀ ≤
          gaussEmpObj α (fun i j ↦ E m (i, j) ω) 1 := by
        have hL := rescaled_dpdObjective_zero_eq_gaussEmpObj hn_ne hp_ne α (hσ₀ m) (θ₀ m ω)
          hθ₀_pos (fun i j ↦ E m (i, j) ω)
        have hR := rescaled_dpdObjective_zero_eval_eq_gaussEmpObj hn_ne hp_ne α (hσ₀ m)
          (⟨⟨0, 0, 0⟩, σ₀ m⟩ : NoisyCompactSVD (n m) (p m) 0) (hσ₀ m) (by ext i j; simp)
          (fun i j ↦ E m (i, j) ω)
        rw [div_self (hσ₀ m).ne'] at hR
        rw [← hL, ← hR]
        exact mul_le_mul_of_nonneg_left (hθ₀_opt m ω) (Real.rpow_nonneg (hσ₀ m).le _)
      have hpop_r : |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r₀ - gaussRankZeroPopObj α r₀| <
          Δ / 2 := h1 r₀ hr₀_mem
      have hpop_1 : |gaussEmpObj α (fun i j ↦ E m (i, j) ω) 1 - gaussRankZeroPopObj α 1| <
          Δ / 2 := h1 1 h1_mem
      have hpop_lt : gaussRankZeroPopObj α r₀ < gaussRankZeroPopObj α 1 + Δ := by
        linarith [(abs_lt.mp hpop_r).1, (abs_lt.mp hpop_1).2]
      have hr₀_eta : |r₀ - 1| < η := by
        by_contra! hge
        exact absurd hpop_lt (not_lt_of_ge (hgap r₀ hr₀_mem hge))
      have hsub_icc : Icc (min 1 r₀) (max 1 r₀) ⊆ Icc (1 / 2 : ℝ) 2 := by
        intro x hx; exact ⟨(le_min (by norm_num) hr₀_mem.1).trans hx.1,
          hx.2.trans (max_le (by norm_num) hr₀_mem.2)⟩
      obtain ⟨ξ, hξ_mem, htaylor⟩ := taylor_two_of_hasDerivAt
        (fun x hx ↦ hasDerivAt_gaussEmpObj (by linarith [(hsub_icc hx).1]) _)
        (fun x hx ↦ hasDerivAt_gaussEmpObjD1 (by linarith [(hsub_icc hx).1]) _)
      have hξ_eta : |ξ - 1| ≤ |r₀ - 1| := by
        rcases min_cases 1 r₀ with ⟨hm1, hle⟩ | ⟨hm1, hle⟩
        · have hM := max_eq_right hle; rw [hm1] at hξ_mem; rw [hM] at hξ_mem
          rw [abs_of_nonneg (sub_nonneg.mpr hξ_mem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hξ_mem.2]
        · have hM := max_eq_left hle.le; rw [hm1] at hξ_mem; rw [hM] at hξ_mem
          rw [abs_of_nonpos (sub_nonpos.mpr hξ_mem.2), abs_of_nonpos (sub_nonpos.mpr hle.le)]
          linarith [hξ_mem.1]
      have hlip_d2 : |gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) ξ -
          gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) 1| ≤ M_lip2 * |ξ - 1| :=
        hL_d2 (n m) (p m) hn_ne hp_ne _ ξ 1 (hsub_icc hξ_mem) h1_mem
      have hξ_d2 : c₂ / 2 ≤ gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) ξ := by
        have hM_step : M_lip2 * |ξ - 1| ≤ c₂ / 4 := by
          have hle1 : M_lip2 * |ξ - 1| ≤ M_lip2 * η :=
            mul_le_mul_of_nonneg_left (hξ_eta.trans hr₀_eta.le) hM_lip2.le
          have hle2 : η ≤ c₂ / (4 * M_lip2) := min_le_right _ _
          calc M_lip2 * |ξ - 1| ≤ M_lip2 * η := hle1
            _ ≤ M_lip2 * (c₂ / (4 * M_lip2)) := mul_le_mul_of_nonneg_left hle2 hM_lip2.le
            _ = c₂ / 4 := by field_simp [hM_lip2.ne']
        linarith [(abs_lt.mp h2).1, (abs_le.mp hlip_d2).1]
      have hquad : (gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) ξ / 2) * (r₀ - 1) ^ 2 ≤
          |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1| * |r₀ - 1| := by
        have hle_neg : (gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) ξ / 2) * (r₀ - 1) ^ 2 ≤
            -gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1 * (r₀ - 1) := by linarith
        exact hle_neg.trans ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg]))
      have hr₀_pos : 0 < |r₀ - 1| := lt_of_le_of_ne (abs_nonneg _) (fun hzero ↦ by
        have hlt : ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) < 0 := hzero ▸ hω
        exact absurd hlt (not_lt_of_ge (Real.rpow_nonneg (mul_pos hnm hpm).le _)))
      have hquad2 : (c₂ / 4) * |r₀ - 1| ^ 2 ≤
          |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1| * |r₀ - 1| := by
        rw [sq_abs]
        exact (mul_le_mul_of_nonneg_right (by linarith : c₂ / 4 ≤
          gaussEmpObjD2 α (fun i j ↦ E m (i, j) ω) ξ / 2) (sq_nonneg _)).trans hquad
      have hquad3 : (c₂ / 4) * |r₀ - 1| ≤ |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1| :=
        le_of_mul_le_mul_right (by linarith : (c₂ / 4) * |r₀ - 1| * |r₀ - 1| ≤
          |gaussEmpObjD1 α (fun i j ↦ E m (i, j) ω) 1| * |r₀ - 1|) hr₀_pos
      have h_contra : (c₂ / 4) * ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ)) <
          (c₂ / 4) * |r₀ - 1| := mul_lt_mul_of_pos_left hω (by positivity)
      linarith
    exact (measureReal_mono hsub (measure_ne_top (P m) _)).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  refine ⟨hrate, fun ε hε ↦ ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrate
  have hpow0 : Tendsto (fun m ↦ 2 * ((n m : ℝ) * (p m : ℝ)) ^ (-(5 / 12 : ℝ))) l (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 12)).comp (hn.atTop_mul_atTop₀ hp))
  filter_upwards [hpow0.eventually (gt_mem_nhds hε),
    hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0)] with m hm hnm hpm
  have hn_ne : n m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)
  have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
  have _ := (hlaw m (⟨0, Nat.pos_of_ne_zero hn_ne⟩,
    ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P m) _)
  rw [Set.mem_ofPred_eq] at hω ⊢
  have hθ₀_pos : 0 < (θ₀ m ω).sigma := lt_of_lt_of_le (mul_pos (by norm_num) (hσ₀ m))
    (hθ₀_box m ω).1
  have hr₀_pos : 0 < σ₀ m / (θ₀ m ω).sigma := div_pos (hσ₀ m) hθ₀_pos
  have hr₀_ge : (1 / 2 : ℝ) ≤ σ₀ m / (θ₀ m ω).sigma :=
    (le_div_iff₀ hθ₀_pos).mpr (by linarith [(hθ₀_box m ω).2])
  have heq : |(θ₀ m ω).sigma / σ₀ m - 1| = |σ₀ m / (θ₀ m ω).sigma - 1| /
      (σ₀ m / (θ₀ m ω).sigma) := by
    have hdiv : (θ₀ m ω).sigma / σ₀ m - 1 = -(σ₀ m / (θ₀ m ω).sigma - 1) /
        (σ₀ m / (θ₀ m ω).sigma) := by
      field_simp [(hσ₀ m).ne', hθ₀_pos.ne']; ring
    rw [hdiv, abs_div, abs_neg, abs_of_pos hr₀_pos]
  have hle : |(θ₀ m ω).sigma / σ₀ m - 1| ≤ 2 * |σ₀ m / (θ₀ m ω).sigma - 1| := by
    rw [heq, div_le_iff₀ hr₀_pos]
    calc |σ₀ m / (θ₀ m ω).sigma - 1| = 2 * |σ₀ m / (θ₀ m ω).sigma - 1| * (1 / 2) := by ring
      _ ≤ 2 * |σ₀ m / (θ₀ m ω).sigma - 1| * (σ₀ m / (θ₀ m ω).sigma) :=
          mul_le_mul_of_nonneg_left hr₀_ge (by positivity)
  linarith

/-! ## Rank-One Lipschitz Perturbation and Scale Consistency -/

/-- Global Lipschitz bound on $x \mapsto \phi(x)^\alpha$ for $\alpha > 0$:
$|\phi(a)^\alpha - \phi(b)^\alpha| \le \alpha (1 + 2/\alpha) (2\pi)^{-\alpha/2} |a - b|$. -/
theorem abs_gaussianPDFReal_rpow_sub_le {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    |(gaussianPDFReal 0 1 a) ^ α - (gaussianPDFReal 0 1 b) ^ α| ≤
      α * (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2) * |a - b| := by
  let L := α * (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (gaussianPDFReal 0 1 y) ^ α)
      (-α * (x * (gaussianPDFReal 0 1 x) ^ α)) x := by
    have hrp := (Real.hasDerivAt_rpow_const
      (Or.inl (gaussianPDFReal_zero_one_pos x).ne') (p := α)).comp x
      (hasDerivAt_gaussianPDFReal_zero_one x)
    refine hrp.congr_deriv ?_
    have heq : (gaussianPDFReal 0 1 x) ^ (α - 1) * gaussianPDFReal 0 1 x =
        (gaussianPDFReal 0 1 x) ^ α := by
      conv_rhs => rw [show α = (α - 1) + 1 by ring,
        Real.rpow_add_one (gaussianPDFReal_zero_one_pos x).ne']
    rw [show α * (gaussianPDFReal 0 1 x) ^ (α - 1) * (-x * gaussianPDFReal 0 1 x) =
        -α * (x * ((gaussianPDFReal 0 1 x) ^ (α - 1) * gaussianPDFReal 0 1 x)) by ring, heq]
  have hbd (x : ℝ) : |-α * (x * (gaussianPDFReal 0 1 x) ^ α)| ≤ L := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα,
      abs_of_pos (Real.rpow_pos_of_pos (gaussianPDFReal_zero_one_pos x) _)]
    exact (mul_le_mul_of_nonneg_left (abs_pow_mul_gaussianPDFReal_rpow_le hα x).2.1
      hα.le).trans_eq (by dsimp [L]; ring)
  have hseg {u v : ℝ} (huv : u ≤ v) :
      |(gaussianPDFReal 0 1 v) ^ α - (gaussianPDFReal 0 1 u) ^ α| ≤ L * (v - u) := by
    simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun x _ ↦ (hd x).hasDerivWithinAt) (fun x _ ↦ by rw [Real.norm_eq_abs]; exact hbd x) v
      ⟨huv, le_rfl⟩
  rcases le_total a b with h | h
  · rw [abs_sub_comm ((gaussianPDFReal 0 1 a) ^ α), abs_sub_comm a,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hseg h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hseg h

/-- Each column of an orthonormal-column matrix has squared Euclidean norm equal to $1$. -/
theorem orthonormal_col_sum_sq_eq_one {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (k : Fin r) : ∑ i : Fin n, (U i k) ^ 2 = 1 := by
  have h := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa only [Matrix.transpose_apply, sq] using h

/-- Cauchy–Schwarz $\ell_1$-to-$\ell_2$ bound on $\mathbb{R}^n$. -/
theorem sum_abs_le_sqrt_mul_sum_sq {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt (n : ℝ) * Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
    (fun i ↦ |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _)] at hrt

/-- Uniform $(np)^{-1/8}$ bound between the rescaled rank-one objective and `gaussEmpObj`
over the parameter box $\theta_1.\sigma \in [\sigma_0/2, 2\sigma_0]$ and
$|\theta_1.s\; 0| \le (np)^{3/8} \sigma_0$. -/
theorem exists_abs_rescaled_dpdObjective_one_sub_gaussEmpObj_le {α : ℝ} (hα : 0 < α) :
    ∃ C_pert : ℝ, 0 < C_pert ∧ ∀ {n p : ℕ}, n ≠ 0 → p ≠ 0 → ∀ {σ₀ : ℝ}, 0 < σ₀ →
      ∀ (θ₁ : NoisyCompactSVD n p 1) (E : Fin n → Fin p → ℝ),
        θ₁.U.IsOrthonormalCols → θ₁.V.IsOrthonormalCols →
        (1 / 2 : ℝ) * σ₀ ≤ θ₁.sigma → θ₁.sigma ≤ 2 * σ₀ →
        |θ₁.s 0| ≤ ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ →
        |σ₀ ^ α * dpdObjective (gaussianPDFReal 0 1) α θ₁ (Matrix.of fun i j ↦ σ₀ * E i j) -
          gaussEmpObj α E (σ₀ / θ₁.sigma)| ≤ C_pert * ((n : ℝ) * (p : ℝ)) ^ (-(1 / 8 : ℝ)) := by
  let L := α * (1 + 2 / α) * (2 * Real.pi) ^ (-α / 2)
  let C_pert : ℝ := 2 * (1 + 1 / α) * (2 : ℝ) ^ α * L
  refine ⟨C_pert, by positivity, fun {n p} hn hp {σ₀} hσ₀ θ₁ E hU hV hσ₁ hσ₂ hs0 ↦ ?_⟩
  have hθ₁_pos : 0 < θ₁.sigma := lt_of_lt_of_le (mul_pos (by norm_num) hσ₀) hσ₁
  have hnp_pos : (0 : ℝ) < (n : ℝ) * (p : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))
  let r := σ₀ / θ₁.sigma
  have hr_pos : 0 < r := div_pos hσ₀ hθ₁_pos
  have hr_le : r ≤ 2 := (div_le_iff₀ hθ₁_pos).mpr (by linarith)
  have hpow : σ₀ ^ α * θ₁.sigma ^ (-α) = r ^ α := by
    rw [Real.rpow_neg hθ₁_pos.le, ← div_eq_mul_inv, Real.div_rpow hσ₀.le hθ₁_pos.le]
  rw [dpdObjective_eq_sub_avg hn hp, gaussEmpObj_def, mul_sub]
  have h1 : σ₀ ^ α * (θ₁.sigma ^ (-α) * densityPowerIntegral (gaussianPDFReal 0 1) α) =
      r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α := by rw [← mul_assoc, hpow]
  have h2 : σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, θ₁.sigma ^ (-α) * (gaussianPDFReal 0 1
          (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) =
      (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α * ∑ i : Fin n, ∑ j : Fin p,
        (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α := by
    have hterm (i : Fin n) (j : Fin p) :
        σ₀ ^ α * (θ₁.sigma ^ (-α) * (gaussianPDFReal 0 1
          (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) =
        r ^ α * (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α := by
      rw [Matrix.of_apply, gaussianPDFReal_zero_one_abs, ← mul_assoc, hpow,
        show (σ₀ * E i j - θ₁.eval i j) / θ₁.sigma = r * E i j - θ₁.eval i j / θ₁.sigma by
          dsimp [r]; ring]
    have hsum_eq :
        σ₀ ^ α * ∑ i : Fin n, ∑ j : Fin p, θ₁.sigma ^ (-α) * (gaussianPDFReal 0 1
          (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j - θ₁.eval i j) / θ₁.sigma|)) ^ α =
        r ^ α * ∑ i : Fin n, ∑ j : Fin p,
          (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hterm i j
    calc σ₀ ^ α * ((1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) *
          ∑ i : Fin n, ∑ j : Fin p, θ₁.sigma ^ (-α) * (gaussianPDFReal 0 1
            (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j - θ₁.eval i j) / θ₁.sigma|)) ^ α)
        = (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * (σ₀ ^ α * ∑ i : Fin n, ∑ j : Fin p,
            θ₁.sigma ^ (-α) * (gaussianPDFReal 0 1
              (|(Matrix.of (fun i j ↦ σ₀ * E i j) i j - θ₁.eval i j) / θ₁.sigma|)) ^ α) := by
          ring
      _ = (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α * ∑ i : Fin n, ∑ j : Fin p,
            (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α := by
          rw [hsum_eq]; ring
  have h3 : (1 + 1 / α) * ((1 / ((n : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin p, gaussTerm α r (E i j)) =
      (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α *
        ∑ i : Fin n, ∑ j : Fin p, (gaussianPDFReal 0 1 (r * E i j)) ^ α := by
    simp_rw [gaussTerm_def, ← Finset.mul_sum]; ring
  rw [h1, h2, h3, show r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α -
      (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α *
        ∑ i : Fin n, ∑ j : Fin p, (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α -
      (r ^ α * densityPowerIntegral (gaussianPDFReal 0 1) α -
      (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α *
        ∑ i : Fin n, ∑ j : Fin p, (gaussianPDFReal 0 1 (r * E i j)) ^ α) =
      (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α * ∑ i : Fin n, ∑ j : Fin p,
        ((gaussianPDFReal 0 1 (r * E i j)) ^ α -
          (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α) by
      simp_rw [Finset.sum_sub_distrib]; ring]
  have hsum_eval : ∑ i : Fin n, ∑ j : Fin p, |θ₁.eval i j| ≤
      |θ₁.s 0| * Real.sqrt ((n : ℝ) * (p : ℝ)) := by
    have hU1 := sum_abs_le_sqrt_mul_sum_sq (fun i ↦ θ₁.U i 0)
    rw [orthonormal_col_sum_sq_eq_one hU 0, Real.sqrt_one, mul_one] at hU1
    have hV1 := sum_abs_le_sqrt_mul_sum_sq (fun j ↦ θ₁.V j 0)
    rw [orthonormal_col_sum_sq_eq_one hV 0, Real.sqrt_one, mul_one] at hV1
    have hfact : ∑ i : Fin n, ∑ j : Fin p, |θ₁.eval i j| =
        |θ₁.s 0| * ((∑ i : Fin n, |θ₁.U i 0|) * (∑ j : Fin p, |θ₁.V j 0|)) := by
      simp_rw [NoisyCompactSVD.eval_one_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]; ring
    rw [hfact, Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hU1 hV1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Real.sqrt_nonneg _)) (abs_nonneg _)
  have hsum_lip : ∑ i : Fin n, ∑ j : Fin p, |(gaussianPDFReal 0 1 (r * E i j)) ^ α -
      (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α| ≤
      L * (|θ₁.s 0| / θ₁.sigma) * Real.sqrt ((n : ℝ) * (p : ℝ)) := by
    calc ∑ i : Fin n, ∑ j : Fin p, |(gaussianPDFReal 0 1 (r * E i j)) ^ α -
          (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α|
        ≤ ∑ i : Fin n, ∑ j : Fin p, L * |θ₁.eval i j / θ₁.sigma| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have h := abs_gaussianPDFReal_rpow_sub_le hα (r * E i j)
              (r * E i j - θ₁.eval i j / θ₁.sigma)
            rwa [show r * E i j - (r * E i j - θ₁.eval i j / θ₁.sigma) =
              θ₁.eval i j / θ₁.sigma by ring] at h
      _ = (L / θ₁.sigma) * ∑ i : Fin n, ∑ j : Fin p, |θ₁.eval i j| := by
          simp_rw [abs_div, abs_of_pos hθ₁_pos, show ∀ x : ℝ, L * (x / θ₁.sigma) =
            (L / θ₁.sigma) * x from fun _ ↦ by ring, ← Finset.mul_sum]
      _ ≤ (L / θ₁.sigma) * (|θ₁.s 0| * Real.sqrt ((n : ℝ) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_eval (by positivity)
      _ = L * (|θ₁.s 0| / θ₁.sigma) * Real.sqrt ((n : ℝ) * (p : ℝ)) := by ring
  have hs_div : |θ₁.s 0| / θ₁.sigma ≤ 2 * ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) := by
    rw [div_le_iff₀ hθ₁_pos]
    calc |θ₁.s 0| ≤ ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ := hs0
      _ = 2 * ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * ((1 / 2 : ℝ) * σ₀) := by ring
      _ ≤ 2 * ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) * θ₁.sigma :=
          mul_le_mul_of_nonneg_left hσ₁ (by positivity)
  have hsqrt_div : ((n : ℝ) * (p : ℝ))⁻¹ * ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) *
      Real.sqrt ((n : ℝ) * (p : ℝ)) = ((n : ℝ) * (p : ℝ)) ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_neg_one, Real.sqrt_eq_rpow, ← Real.rpow_add hnp_pos, ← Real.rpow_add hnp_pos]
    congr 1; norm_num
  have hrα : r ^ α ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow hr_pos.le hr_le hα.le
  have hc0 : 0 ≤ (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α := by positivity
  rw [abs_mul, abs_of_nonneg hc0]
  calc (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α *
        |∑ i : Fin n, ∑ j : Fin p, ((gaussianPDFReal 0 1 (r * E i j)) ^ α -
          (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α)|
      ≤ (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α *
        ∑ i : Fin n, ∑ j : Fin p, |(gaussianPDFReal 0 1 (r * E i j)) ^ α -
          (gaussianPDFReal 0 1 (r * E i j - θ₁.eval i j / θ₁.sigma)) ^ α| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)) hc0
    _ ≤ (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * r ^ α *
        (L * (|θ₁.s 0| / θ₁.sigma) * Real.sqrt ((n : ℝ) * (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_lip hc0
    _ ≤ (1 + 1 / α) * (1 / ((n : ℝ) * (p : ℝ))) * (2 : ℝ) ^ α *
        (L * (2 * ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8)) * Real.sqrt ((n : ℝ) * (p : ℝ))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hrα (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_div (by positivity))
            (Real.sqrt_nonneg _)) (by positivity) (by positivity)
    _ = C_pert * (((n : ℝ) * (p : ℝ))⁻¹ * ((n : ℝ) * (p : ℝ)) ^ ((3 : ℝ) / 8) *
          Real.sqrt ((n : ℝ) * (p : ℝ))) := by dsimp [C_pert]; ring
    _ = C_pert * ((n : ℝ) * (p : ℝ)) ^ (-(1 / 8 : ℝ)) := by rw [hsqrt_div]

/-- Under pure i.i.d. standard Gaussian noise, any rank-one box-bounded estimator `θ₁` with
$\theta_1.\sigma \in [\sigma_0/2, 2\sigma_0]$, $|\theta_1.s\; 0| \le (np)^{3/8}\sigma_0$, and
$H_\alpha^{(1)}(\theta_1) \le H_\alpha^{(1)}(0, \sigma_0)$ satisfies
$\theta_1.\sigma / \sigma_0 \xrightarrow{P} 1$. -/
theorem tendsto_rank_one_box_scale_consistency
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : ∀ m, Measure (Ω m)} {n p : ι → ℕ} {σ₀ : ι → ℝ} {α : ℝ} (hα : 0 < α)
    (hn : Tendsto (fun m ↦ (n m : ℝ)) l atTop) (hp : Tendsto (fun m ↦ (p m : ℝ)) l atTop)
    (hσ₀ : ∀ m, 0 < σ₀ m) {E : ∀ m, Fin (n m) × Fin (p m) → Ω m → ℝ}
    (hindep : ∀ m, iIndepFun (E m) (P m))
    (hlaw : ∀ m idx, HasLaw (E m idx) (gaussianReal 0 1) (P m))
    (θ₁ : ∀ m, Ω m → NoisyCompactSVD (n m) (p m) 1)
    (hθ₁_orth : ∀ m ω, (θ₁ m ω).U.IsOrthonormalCols ∧ (θ₁ m ω).V.IsOrthonormalCols)
    (hθ₁_box : ∀ m ω, (1 / 2 : ℝ) * σ₀ m ≤ (θ₁ m ω).sigma ∧ (θ₁ m ω).sigma ≤ 2 * σ₀ m ∧
      |(θ₁ m ω).s 0| ≤ ((n m : ℝ) * (p m : ℝ)) ^ ((3 : ℝ) / 8) * σ₀ m)
    (hθ₁_opt : ∀ m ω, dpdObjective (gaussianPDFReal 0 1) α (θ₁ m ω)
        (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤
      dpdObjective (gaussianPDFReal 0 1) α
        (⟨⟨0, 0, 0⟩, σ₀ m⟩ : NoisyCompactSVD (n m) (p m) 0)
        (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P m).real
      {ω | ε ≤ |(θ₁ m ω).sigma / σ₀ m - 1|}) l (𝓝 0) := by
  intro ε hε
  obtain ⟨C_pert, hC_pert, hpert⟩ := exists_abs_rescaled_dpdObjective_one_sub_gaussEmpObj_le hα
  let η : ℝ := min (1 / 4 : ℝ) (ε / 2)
  have hη₀ : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hη₁ : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Δ, hΔ, hgap⟩ := exists_gap_gaussRankZeroPopObj hα hη₀ hη₁
  have ht_unif := tendsto_unif_gaussEmpObj hα hn hp hindep hlaw (show 0 < Δ / 4 by positivity)
  have ht_pert : Tendsto (fun m ↦ C_pert * ((n m : ℝ) * (p m : ℝ)) ^ (-(1 / 8 : ℝ))) l
      (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C_pert)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp (hn.atTop_mul_atTop₀ hp))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ ht_unif
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hp.eventually (eventually_gt_atTop 0),
    ht_pert.eventually (gt_mem_nhds (show 0 < Δ / 4 by positivity))] with m hnm hpm hC_lt
  have hn_ne : n m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hnm)
  have hp_ne : p m ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hpm)
  have _ := (hlaw m (⟨0, Nat.pos_of_ne_zero hn_ne⟩,
    ⟨0, Nat.pos_of_ne_zero hp_ne⟩)).isProbabilityMeasure
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P m) _)
  rw [Set.mem_ofPred_eq] at hω ⊢
  by_contra hnot
  push Not at hnot
  have hbox := hθ₁_box m ω
  have hθ₁_pos : 0 < (θ₁ m ω).sigma := lt_of_lt_of_le (mul_pos (by norm_num) (hσ₀ m)) hbox.1
  let r₁ := σ₀ m / (θ₁ m ω).sigma
  have hr₁_pos : 0 < r₁ := div_pos (hσ₀ m) hθ₁_pos
  have hr₁_mem : r₁ ∈ Icc (1 / 2 : ℝ) 2 := ⟨(le_div_iff₀ hθ₁_pos).mpr (by linarith [hbox.2.1]),
    (div_le_iff₀ hθ₁_pos).mpr (by linarith [hbox.1])⟩
  have h1_mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hpert_ω := (hpert hn_ne hp_ne (hσ₀ m) (θ₁ m ω) (fun i j ↦ E m (i, j) ω)
    (hθ₁_orth m ω).1 (hθ₁_orth m ω).2 hbox.1 hbox.2.1 hbox.2.2).trans_lt hC_lt
  have hopt_emp : gaussEmpObj α (fun i j ↦ E m (i, j) ω) r₁ <
      gaussEmpObj α (fun i j ↦ E m (i, j) ω) 1 + Δ / 4 := by
    have hR := rescaled_dpdObjective_zero_eval_eq_gaussEmpObj hn_ne hp_ne α (hσ₀ m)
      (⟨⟨0, 0, 0⟩, σ₀ m⟩ : NoisyCompactSVD (n m) (p m) 0) (hσ₀ m) (by ext i j; simp)
      (fun i j ↦ E m (i, j) ω)
    rw [div_self (hσ₀ m).ne'] at hR
    have hdpd : σ₀ m ^ α * dpdObjective (gaussianPDFReal 0 1) α (θ₁ m ω)
        (Matrix.of fun i j ↦ σ₀ m * E m (i, j) ω) ≤ gaussEmpObj α (fun i j ↦ E m (i, j) ω) 1 :=
      hR ▸ mul_le_mul_of_nonneg_left (hθ₁_opt m ω) (Real.rpow_nonneg (hσ₀ m).le _)
    linarith [(abs_lt.mp hpert_ω).1]
  have hpop_r : |gaussEmpObj α (fun i j ↦ E m (i, j) ω) r₁ - gaussRankZeroPopObj α r₁| <
      Δ / 4 := hnot r₁ hr₁_mem
  have hpop_1 : |gaussEmpObj α (fun i j ↦ E m (i, j) ω) 1 - gaussRankZeroPopObj α 1| <
      Δ / 4 := hnot 1 h1_mem
  have hpop_lt : gaussRankZeroPopObj α r₁ < gaussRankZeroPopObj α 1 + Δ := by
    linarith [(abs_lt.mp hpop_r).1, (abs_lt.mp hpop_1).2]
  have hr₁_lt : |r₁ - 1| < η := by
    by_contra! hge
    exact absurd hpop_lt (not_lt_of_ge (hgap r₁ hr₁_mem hge))
  have heq : |(θ₁ m ω).sigma / σ₀ m - 1| = |r₁ - 1| / r₁ := by
    have hdiv : (θ₁ m ω).sigma / σ₀ m - 1 = -(r₁ - 1) / r₁ := by
      dsimp [r₁]; field_simp [(hσ₀ m).ne', hθ₁_pos.ne']; ring
    rw [hdiv, abs_div, abs_neg, abs_of_pos hr₁_pos]
  have hle_eps : |(θ₁ m ω).sigma / σ₀ m - 1| < ε := by
    have h2 : |r₁ - 1| / r₁ ≤ 2 * |r₁ - 1| := by
      rw [div_le_iff₀ hr₁_pos]
      calc |r₁ - 1| = 2 * |r₁ - 1| * (1 / 2) := by ring
        _ ≤ 2 * |r₁ - 1| * r₁ := mul_le_mul_of_nonneg_left hr₁_mem.1 (by positivity)
    linarith [hr₁_lt, min_le_right (1 / 4 : ℝ) (ε / 2)]
  linarith

end Papers.arxiv_2510_19583
