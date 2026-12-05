module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, "Relativistic
   one-dimensional billiards", arXiv:2504.00166v1, https://arxiv.org/abs/2504.00166v1, DOI:
   https://doi.org/10.1007/s10955-024-03364-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00166.MirrorSystem

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonnegative-Discriminant Mirror Systems: Escape, Zero-Energy Limit, and Inverse-Square Law

Formalization of Section 4.2 of Alfonso Artigue, *Relativistic one-dimensional billiards*
(`arXiv:2504.00166v1`), under standard Lean axioms.

For a bilateral $4$-particle relativistic mirror orbit $M$
(`Papers.arxiv_2504_00166.MirrorOrbit`) with nonnegative discriminant
$\Delta = \mathcal{E}^2 - \mu \ge 0$, we establish closed-form bilateral iterates and convergence
$\sigma_1^n \to \sigma_{\mathrm{at}}$ ($n \to +\infty$) and $\sigma_1^n \to \sigma_{\mathrm{re}}$
($n \to -\infty$), discrete and continuous-time escape of the outer massive particles
($x_1 \to -\infty$, $x_4 \to +\infty$) and decay of the inner massless particle energies
($E_2 = E_3 \to 0$), asymptotic velocity limits and eventual velocity signs, and both the discrete
and continuous-time inverse-square-law asymptotics of $E_2 x_1$.

## Main declarations

- `Papers.arxiv_2504_00166.MirrorOrbit.sigma₁_ne_mirrorAttractingPt_of_nonneg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sigma₁_ne_mirrorRepellingPt_of_nonneg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.mirrorMobius_sigma₁_zpow`,
  `Papers.arxiv_2504_00166.MirrorOrbit.parabolic_energy_div_sub_sigma₁`,
  `Papers.arxiv_2504_00166.MirrorOrbit.parabolic_energy_div_sub_notMem_range_intCast`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_sigma₁_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_sigma₁_atBot`: closed-form bilateral iterates and
  forward/backward convergence of $\sigma_1^n$.
- `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_E₂_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_E₂_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_E₁_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_E₁_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_v₁_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_v₁_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_v₁_atTop_of_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_v₁_atBot_of_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_v₁_neg_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_v₁_pos_atBot`: discrete energy and velocity limits
  and eventual strict velocity signs.
- `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_x₁_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_x₁_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_x₄_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_x₄_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_pos_zero_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_pos_zero_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_pos_three_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_pos_three_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_particle_one_E_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_particle_one_E_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_particle_two_E_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_particle_two_E_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEGtoZero`: discrete and continuous-time escape and
  inner-energy decay.
- `Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_discrete`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_continuous_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_energy₂_mul_pos₁_mem_Icc_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_energy₂_mul_pos₁_mem_Icc_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atTop_iff`,
  `Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atBot_iff`: discrete and
  continuous-time inverse-square-law asymptotics and sharp $\Delta = 0$ convergence
  characterization.
- `Papers.arxiv_2504_00166.isRegularMirrorInitial_posDiscrCounterexample`,
  `Papers.arxiv_2504_00166.posDiscrCounterexample`,
  `Papers.arxiv_2504_00166.posDiscrCounterexample_not_convergent`: explicit rational $\Delta > 0$
  billiard trajectory ($\mu = 1$, $\mathcal{E} = 5 / 4$, $\sigma_0 = 1 / 4$, $E_1^0 = 17 / 8 > 0$,
  $E_2^0 = -7 / 8 < 0$) along which $E_2(t) x_1(t)$ fails to converge as $t \to \pm\infty$.

## Source correspondence

From `main.tex` (`arXiv:2504.00166v1`), Section 4.2 (lines 589–755):
- Bilateral convergence of $f^n(\sigma_1^0)$ (lines 634–636):
  `Papers.arxiv_2504_00166.MirrorOrbit.mirrorMobius_sigma₁_zpow`,
  `Papers.arxiv_2504_00166.MirrorOrbit.parabolic_energy_div_sub_sigma₁`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_sigma₁_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_sigma₁_atBot`.
- Proposition 13 (`\label{propEGtoZero}`, `\eqref{ecuE1(Sigma1)}`, `\eqref{ecuVdeSigma}`,
  `\eqref{ecuVelLim}`, lines 629–688) and Remarks 14–15 (lines 690–702):
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_E₂_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_v₁_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_v₁_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_v₁_neg_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_v₁_pos_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propEGtoZero`.
- Proposition 16 (`\label{propSquareLaw}`, lines 729–751):
  `Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_discrete`,
  `Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_continuous_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.eventually_energy₂_mul_pos₁_mem_Icc_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atTop_iff`,
  `Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atBot_iff`,
  `Papers.arxiv_2504_00166.posDiscrCounterexample_not_convergent`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2504_00166

/-! ### Private filter and convex-interpolation helpers -/

private lemma tendsto_zpow_atTop_nhds_zero {r : ℝ} (hpos : 0 < r) (hlt : r < 1) :
    Tendsto (fun n : ℤ ↦ r ^ n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt) ε hε
  refine ⟨(N : ℤ), fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg N) hn)
  have hk : N ≤ k := by exact_mod_cast hn
  simpa [zpow_natCast] using hN k hk

private lemma tendsto_div_atTop_of_pos_of_tendsto_zero {α : Type*} {l : Filter α}
    {num den : α → ℝ} {c : ℝ} (hnum : Tendsto num l (𝓝 c)) (hc : 0 < c)
    (hden : Tendsto den l (𝓝 0)) (hden_pos : ∀ x, 0 < den x) :
    Tendsto (fun x ↦ num x / den x) l atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hBM : B ≤ M := le_max_left B 1
  filter_upwards [(tendsto_order.mp hnum).1 (c / 2) (half_lt_self hc),
    (tendsto_order.mp hden).2 ((c / 2) / M) (div_pos (half_pos hc) hM)] with x hx_num hx_den
  have hmul : M * den x < num x := by
    calc
      M * den x < M * ((c / 2) / M) := mul_lt_mul_of_pos_left hx_den hM
      _ = c / 2 := mul_div_cancel₀ _ hM.ne'
      _ < num x := hx_num
  exact hBM.trans ((lt_div_iff₀ (hden_pos x)).mpr hmul).le

private lemma convex_mem_Icc {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min a b ≤ (1 - θ) * a + θ * b ∧ (1 - θ) * a + θ * b ≤ max a b := by
  have h10 : 0 ≤ 1 - θ := sub_nonneg.mpr h1
  refine ⟨?_, ?_⟩
  · calc
      min a b = (1 - θ) * min a b + θ * min a b := by ring
      _ ≤ (1 - θ) * a + θ * b :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) h10)
          (mul_le_mul_of_nonneg_left (min_le_right a b) h0)
  · calc
      (1 - θ) * a + θ * b ≤ (1 - θ) * max a b + θ * max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) h10)
          (mul_le_mul_of_nonneg_left (le_max_right a b) h0)
      _ = max a b := by ring

namespace MirrorOrbit

/-! ### Closed-form bilateral iterates and convergence of $\sigma_1^n$ for $\Delta \ge 0$ -/

/-- When $\Delta \ge 0$, the half-system energy $\mathcal{E}$ of a bilateral mirror orbit is
nonzero. -/
theorem halfEnergy_ne_zero_of_nonneg (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    M.ℰ ≠ 0 :=
  energy_ne_zero_of_discriminant_nonneg M.sqMass_pos (M.discriminant_def ▸ hΔ)

/-- When $\Delta = 0$, the half-system energy $\mathcal{E}$ is nonzero. -/
theorem halfEnergy_ne_zero_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    M.ℰ ≠ 0 :=
  M.halfEnergy_ne_zero_of_nonneg hΔ.symm.le

/-- When $\Delta \ge 0$, every bilateral iterate $\sigma_1^n$ avoids `mirrorAttractingPt M.μ M.ℰ`.
-/
theorem sigma₁_ne_mirrorAttractingPt_of_nonneg (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant)
    (n : ℤ) : M.sigma₁ n ≠ mirrorAttractingPt M.μ M.ℰ := by
  intro heq
  have hq := M.quadratic_ne_zero n
  rw [← sub_sq_sub_mirrorDiscriminant, sub_sq_sub_mirrorDiscriminant_eq_mul
    (M.discriminant_def ▸ hΔ), heq, sub_self, zero_mul] at hq
  exact hq rfl

/-- When $\Delta \ge 0$, every bilateral iterate $\sigma_1^n$ avoids `mirrorRepellingPt M.μ M.ℰ`.
-/
theorem sigma₁_ne_mirrorRepellingPt_of_nonneg (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant)
    (n : ℤ) : M.sigma₁ n ≠ mirrorRepellingPt M.μ M.ℰ := by
  intro heq
  have hq := M.quadratic_ne_zero n
  rw [← sub_sq_sub_mirrorDiscriminant, sub_sq_sub_mirrorDiscriminant_eq_mul
    (M.discriminant_def ▸ hΔ), heq, sub_self, mul_zero] at hq
  exact hq rfl

/-- In the hyperbolic regime $\Delta > 0$, the Möbius coordinate
$h_{\sigma_{\mathrm{at}}, \sigma_{\mathrm{re}}}(\sigma_1^n)$ evolves geometrically across all
$n \in \mathbb{Z}$ with multiplier $\sigma_{\mathrm{at}} / \sigma_{\mathrm{re}}$. -/
theorem mirrorMobius_sigma₁_zpow (M : MirrorOrbit) (hΔ : 0 < M.discriminant) (n : ℤ) :
    mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ n) =
      (mirrorAttractingPt M.μ M.ℰ / mirrorRepellingPt M.μ M.ℰ) ^ n *
        mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ 0) := by
  have hΔ' : 0 < mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  set r := mirrorAttractingPt M.μ M.ℰ / mirrorRepellingPt M.μ M.ℰ
  have hr : r ≠ 0 := (mirrorAttractingPt_div_mirrorRepellingPt_pos M.sqMass_pos hΔ').ne'
  have hstep : ∀ m : ℤ,
      mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ (m + 1)) =
        r * mirrorMobius (mirrorAttractingPt M.μ M.ℰ) (mirrorRepellingPt M.μ M.ℰ) (M.sigma₁ m) :=
    fun m ↦ by rw [M.sigma₁_succ m]; exact mirrorMobius_mirrorMap hΔ'.le (M.sigma₁_ne_two_mul m)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [hstep k, ih, ← mul_assoc, mul_comm r, ← zpow_add_one₀ hr]
  | pred k ih =>
    have hs := hstep (-k - 1)
    rw [sub_add_cancel, ih] at hs
    apply mul_left_cancel₀ hr
    rw [← hs, ← mul_assoc, mul_comm r, ← zpow_add_one₀ hr (-k - 1), sub_add_cancel]

private lemma mirrorMobius_swap_inv (a b σ : ℝ) :
    mirrorMobius b a σ = (mirrorMobius a b σ)⁻¹ := by
  rw [mirrorMobius_def, mirrorMobius_def, inv_div, ← neg_sub σ b, ← neg_sub a σ, neg_div_neg_eq]

private lemma mirrorMobius_swap_sigma₁_zpow (M : MirrorOrbit) (hΔ : 0 < M.discriminant) (n : ℤ) :
    mirrorMobius (mirrorRepellingPt M.μ M.ℰ) (mirrorAttractingPt M.μ M.ℰ) (M.sigma₁ n) =
      (mirrorAttractingPt M.μ M.ℰ / mirrorRepellingPt M.μ M.ℰ) ^ (-n) *
        mirrorMobius (mirrorRepellingPt M.μ M.ℰ) (mirrorAttractingPt M.μ M.ℰ) (M.sigma₁ 0) := by
  rw [mirrorMobius_swap_inv _ _ (M.sigma₁ n), mirrorMobius_swap_inv _ _ (M.sigma₁ 0),
    M.mirrorMobius_sigma₁_zpow hΔ n, mul_inv, zpow_neg]

private lemma tendsto_mirrorMobiusInv_of_zero {l : Filter ℤ} {a b : ℝ} {z : ℤ → ℝ}
    (hz : Tendsto z l (𝓝 0)) : Tendsto (fun n ↦ mirrorMobiusInv a b (z n)) l (𝓝 a) := by
  have hq := ((tendsto_const_nhds (x := a)).add (hz.mul_const b)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hz) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [zero_mul, add_zero, add_zero, div_one] at hq
  exact hq.congr fun _ ↦ (mirrorMobiusInv_def a b _).symm

/-- When $\Delta > 0$, $\sigma_1^n \to \sigma_{\mathrm{at}}$ as $n \to +\infty$. -/
theorem tendsto_sigma₁_atTop_of_discriminant_pos (M : MirrorOrbit) (hΔ : 0 < M.discriminant) :
    Tendsto M.sigma₁ atTop (𝓝 (mirrorAttractingPt M.μ M.ℰ)) := by
  have hΔ' : 0 < mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  set a := mirrorAttractingPt M.μ M.ℰ; set b := mirrorRepellingPt M.μ M.ℰ
  have hz : Tendsto (fun n : ℤ ↦ (a / b) ^ n * mirrorMobius a b (M.sigma₁ 0)) atTop (𝓝 0) := by
    simpa using (tendsto_zpow_atTop_nhds_zero
      (mirrorAttractingPt_div_mirrorRepellingPt_pos M.sqMass_pos hΔ')
      (mirrorAttractingPt_div_mirrorRepellingPt_lt_one M.sqMass_pos hΔ')).mul_const _
  refine (tendsto_mirrorMobiusInv_of_zero (b := b) hz).congr fun n ↦ ?_
  rw [← M.mirrorMobius_sigma₁_zpow hΔ n, mirrorMobiusInv_mirrorMobius
    (mirrorAttractingPt_ne_mirrorRepellingPt hΔ')
    (M.sigma₁_ne_mirrorRepellingPt_of_nonneg hΔ.le n)]

/-- When $\Delta > 0$, $\sigma_1^n \to \sigma_{\mathrm{re}}$ as $n \to -\infty$. -/
theorem tendsto_sigma₁_atBot_of_discriminant_pos (M : MirrorOrbit) (hΔ : 0 < M.discriminant) :
    Tendsto M.sigma₁ atBot (𝓝 (mirrorRepellingPt M.μ M.ℰ)) := by
  have hΔ' : 0 < mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  set a := mirrorAttractingPt M.μ M.ℰ; set b := mirrorRepellingPt M.μ M.ℰ
  have hz : Tendsto (fun n : ℤ ↦ (a / b) ^ (-n) * mirrorMobius b a (M.sigma₁ 0)) atBot (𝓝 0) := by
    simpa using ((tendsto_zpow_atTop_nhds_zero
      (mirrorAttractingPt_div_mirrorRepellingPt_pos M.sqMass_pos hΔ')
      (mirrorAttractingPt_div_mirrorRepellingPt_lt_one M.sqMass_pos hΔ')).comp
      tendsto_neg_atBot_atTop).mul_const _
  refine (tendsto_mirrorMobiusInv_of_zero (b := a) hz).congr fun n ↦ ?_
  rw [← M.mirrorMobius_swap_sigma₁_zpow hΔ n, mirrorMobiusInv_mirrorMobius
    (mirrorAttractingPt_ne_mirrorRepellingPt hΔ').symm
    (M.sigma₁_ne_mirrorAttractingPt_of_nonneg hΔ.le n)]

/-- When $\Delta = 0$, every bilateral iterate $\sigma_1^n$ avoids the parabolic fixed point
$\mathcal{E}$. -/
theorem sigma₁_ne_halfEnergy_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0)
    (n : ℤ) : M.sigma₁ n ≠ M.ℰ := by
  have hne := M.sigma₁_ne_mirrorAttractingPt_of_nonneg hΔ.symm.le n
  rwa [mirrorAttractingPt_of_discriminant_eq_zero (M.discriminant_def ▸ hΔ)] at hne

/-- In the parabolic regime $\Delta = 0$, the normalized reciprocal coordinate satisfies
$\mathcal{E} / (\sigma_1^n - \mathcal{E}) = \mathcal{E} / (\sigma_1^0 - \mathcal{E}) - n$ for all
$n \in \mathbb{Z}$. -/
theorem parabolic_energy_div_sub_sigma₁ (M : MirrorOrbit) (hΔ : M.discriminant = 0) (n : ℤ) :
    M.ℰ / (M.sigma₁ n - M.ℰ) = M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ) := by
  have hΔ' : mirrorDiscriminant M.μ M.ℰ = 0 := M.discriminant_def ▸ hΔ
  have hstep : ∀ m : ℤ, M.ℰ / (M.sigma₁ (m + 1) - M.ℰ) = M.ℰ / (M.sigma₁ m - M.ℰ) - 1 := fun m ↦ by
    rw [M.sigma₁_succ m]
    exact mirrorMap_parabolic_energy_div_sub M.sqMass_pos hΔ'
      (M.sigma₁_ne_halfEnergy_of_discriminant_eq_zero hΔ m) (M.sigma₁_ne_two_mul m)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hs := hstep k
    push_cast at ih ⊢
    linarith [hs, ih]
  | pred k ih =>
    have hs := hstep (-k - 1)
    rw [sub_add_cancel] at hs
    push_cast at ih ⊢
    linarith [hs, ih]

/-- In the parabolic regime $\Delta = 0$, the initial normalized reciprocal coordinate
$\mathcal{E} / (\sigma_1^0 - \mathcal{E})$ is not an integer. -/
theorem parabolic_energy_div_sub_notMem_range_intCast (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    M.ℰ / (M.sigma₁ 0 - M.ℰ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨n, hn⟩
  have hne : M.ℰ / (M.sigma₁ n - M.ℰ) ≠ 0 :=
    div_ne_zero (M.halfEnergy_ne_zero_of_discriminant_eq_zero hΔ)
      (sub_ne_zero.mpr (M.sigma₁_ne_halfEnergy_of_discriminant_eq_zero hΔ n))
  exact hne (by rw [M.parabolic_energy_div_sub_sigma₁ hΔ n, ← hn, sub_self])

private lemma sigma₁_eq_parabolic_of_discriminant_eq_zero (M : MirrorOrbit)
    (hΔ : M.discriminant = 0) (n : ℤ) :
    M.sigma₁ n = M.ℰ + M.ℰ / (M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ)) := by
  rw [← M.parabolic_energy_div_sub_sigma₁ hΔ n,
    div_div_cancel₀ (M.halfEnergy_ne_zero_of_discriminant_eq_zero hΔ)]
  ring

private lemma tendsto_sigma₁_parabolic_of_inv (M : MirrorOrbit) {l : Filter ℤ}
    (hΔ : M.discriminant = 0)
    (hinv0 : Tendsto (fun n : ℤ ↦ (M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ))⁻¹) l (𝓝 0)) :
    Tendsto M.sigma₁ l (𝓝 M.ℰ) := by
  have hinv := (tendsto_const_nhds (x := M.ℰ)).add (hinv0.const_mul M.ℰ)
  rw [mul_zero, add_zero] at hinv
  exact hinv.congr fun n ↦ by
    rw [M.sigma₁_eq_parabolic_of_discriminant_eq_zero hΔ n, ← div_eq_mul_inv]

/-- When $\Delta = 0$, $\sigma_1^n \to \mathcal{E}$ as $n \to +\infty$. -/
theorem tendsto_sigma₁_atTop_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    Tendsto M.sigma₁ atTop (𝓝 M.ℰ) := by
  refine M.tendsto_sigma₁_parabolic_of_inv hΔ ((tendsto_inv_atBot_zero (𝕜 := ℝ)).comp ?_)
  refine tendsto_atTop_atBot.mpr fun (b : ℝ) ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (M.ℰ / (M.sigma₁ 0 - M.ℰ) - b)
  exact ⟨(N : ℤ), fun n hn ↦ by have : (N : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith⟩

/-- When $\Delta = 0$, $\sigma_1^n \to \mathcal{E}$ as $n \to -\infty$. -/
theorem tendsto_sigma₁_atBot_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    Tendsto M.sigma₁ atBot (𝓝 M.ℰ) := by
  refine M.tendsto_sigma₁_parabolic_of_inv hΔ ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp ?_)
  refine tendsto_atBot_atTop.mpr fun (b : ℝ) ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (b - M.ℰ / (M.sigma₁ 0 - M.ℰ))
  exact ⟨-(N : ℤ), fun n hn ↦ by have : (n : ℝ) ≤ -(N : ℝ) := (by exact_mod_cast hn); linarith⟩

/-- Unified forward limit: whenever $\Delta \ge 0$, $\sigma_1^n \to \sigma_{\mathrm{at}}$ as
$n \to +\infty$. -/
theorem tendsto_sigma₁_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.sigma₁ atTop (𝓝 (mirrorAttractingPt M.μ M.ℰ)) := by
  rcases hΔ.eq_or_lt with h0 | hpos
  · rw [mirrorAttractingPt_of_discriminant_eq_zero (M.discriminant_def ▸ h0.symm)]
    exact M.tendsto_sigma₁_atTop_of_discriminant_eq_zero h0.symm
  · exact M.tendsto_sigma₁_atTop_of_discriminant_pos hpos

/-- Unified backward limit: whenever $\Delta \ge 0$, $\sigma_1^n \to \sigma_{\mathrm{re}}$ as
$n \to -\infty$. -/
theorem tendsto_sigma₁_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.sigma₁ atBot (𝓝 (mirrorRepellingPt M.μ M.ℰ)) := by
  rcases hΔ.eq_or_lt with h0 | hpos
  · rw [mirrorRepellingPt_of_discriminant_eq_zero (M.discriminant_def ▸ h0.symm)]
    exact M.tendsto_sigma₁_atBot_of_discriminant_eq_zero h0.symm
  · exact M.tendsto_sigma₁_atBot_of_discriminant_pos hpos

/-! ### Discrete energy, velocity, and spatial limits for $\Delta \ge 0$ -/

private lemma tendsto_E₂_of_limit (M : MirrorOrbit) {l : Filter ℤ} {s : ℝ}
    (hs : s ≠ 0) (hq : s ^ 2 - 2 * M.ℰ * s + M.μ = 0) (hσ : Tendsto M.sigma₁ l (𝓝 s)) :
    Tendsto M.E₂ l (𝓝 0) := by
  have hzero : (2 * M.ℰ - s - M.μ / s) / 2 = 0 := by
    rw [show 2 * M.ℰ - s - M.μ / s = -(s ^ 2 - 2 * M.ℰ * s + M.μ) / s by field_simp; ring,
      hq, neg_zero, zero_div, zero_div]
  have hlim : Tendsto (fun n : ℤ ↦ (2 * M.ℰ - M.sigma₁ n - M.μ / M.sigma₁ n) / 2) l
      (𝓝 ((2 * M.ℰ - s - M.μ / s) / 2)) :=
    ((tendsto_const_nhds.sub hσ).sub (tendsto_const_nhds.div hσ hs)).div_const 2
  rw [hzero] at hlim
  exact hlim.congr fun n ↦ (M.E₂_def n).symm

/-- Whenever $\Delta \ge 0$, the inner massless particle energy $E_2^n$ tends to $0$ as
$n \to +\infty$. -/
theorem tendsto_E₂_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.E₂ atTop (𝓝 0) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  exact M.tendsto_E₂_of_limit (mirrorAttractingPt_ne_zero M.sqMass_pos hΔ')
    ((isFixedPt_mirrorMap_iff M.sqMass_pos hΔ').mp (isFixedPt_mirrorAttractingPt M.sqMass_pos hΔ'))
    (M.tendsto_sigma₁_atTop hΔ)

/-- Whenever $\Delta \ge 0$, the inner massless particle energy $E_2^n$ tends to $0$ as
$n \to -\infty$. -/
theorem tendsto_E₂_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.E₂ atBot (𝓝 0) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  exact M.tendsto_E₂_of_limit (mirrorRepellingPt_ne_zero M.sqMass_pos hΔ')
    ((isFixedPt_mirrorMap_iff M.sqMass_pos hΔ').mp (isFixedPt_mirrorRepellingPt M.sqMass_pos hΔ'))
    (M.tendsto_sigma₁_atBot hΔ)

private lemma tendsto_E₁_of_E₂ (M : MirrorOrbit) {l : Filter ℤ} (hE₂ : Tendsto M.E₂ l (𝓝 0)) :
    Tendsto M.E₁ l (𝓝 M.ℰ) := by
  have h : Tendsto (fun n : ℤ ↦ M.ℰ - M.E₂ n) l (𝓝 (M.ℰ - 0)) := tendsto_const_nhds.sub hE₂
  rw [sub_zero] at h
  exact h.congr fun n ↦ by linarith [M.E₁_add_E₂ n]

/-- Whenever $\Delta \ge 0$, the outer massive particle energy $E_1^n$ tends to $\mathcal{E}$ as
$n \to +\infty$. -/
theorem tendsto_E₁_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.E₁ atTop (𝓝 M.ℰ) :=
  M.tendsto_E₁_of_E₂ (M.tendsto_E₂_atTop hΔ)

/-- Whenever $\Delta \ge 0$, the outer massive particle energy $E_1^n$ tends to $\mathcal{E}$ as
$n \to -\infty$. -/
theorem tendsto_E₁_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.E₁ atBot (𝓝 M.ℰ) :=
  M.tendsto_E₁_of_E₂ (M.tendsto_E₂_atBot hΔ)

private lemma fixedPt_velocity_eq {μ ℰ σ : ℝ} (hσ : σ ≠ 0)
    (hq : σ ^ 2 - 2 * ℰ * σ + μ = 0) : (σ ^ 2 - μ) / (σ ^ 2 + μ) = (σ - ℰ) / ℰ := by
  rw [show σ ^ 2 - μ = (2 * σ) * (σ - ℰ) by linarith, show σ ^ 2 + μ = (2 * σ) * ℰ by linarith,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hσ)]

private lemma attracting_velocity_eq {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    (mirrorAttractingPt μ ℰ ^ 2 - μ) / (mirrorAttractingPt μ ℰ ^ 2 + μ) =
      -√(mirrorDiscriminant μ ℰ) / |ℰ| := by
  rw [fixedPt_velocity_eq (mirrorAttractingPt_ne_zero hμ hΔ)
    ((isFixedPt_mirrorMap_iff hμ hΔ).mp (isFixedPt_mirrorAttractingPt hμ hΔ))]
  rcases lt_or_gt_of_ne (energy_ne_zero_of_discriminant_nonneg hμ hΔ) with hneg | hpos
  · rw [mirrorAttractingPt_of_neg hneg, abs_of_neg hneg]; field_simp; ring
  · rw [mirrorAttractingPt_of_pos hpos, abs_of_pos hpos]; ring

private lemma repelling_velocity_eq {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    (mirrorRepellingPt μ ℰ ^ 2 - μ) / (mirrorRepellingPt μ ℰ ^ 2 + μ) =
      √(mirrorDiscriminant μ ℰ) / |ℰ| := by
  rw [fixedPt_velocity_eq (mirrorRepellingPt_ne_zero hμ hΔ)
    ((isFixedPt_mirrorMap_iff hμ hΔ).mp (isFixedPt_mirrorRepellingPt hμ hΔ))]
  rcases lt_or_gt_of_ne (energy_ne_zero_of_discriminant_nonneg hμ hΔ) with hneg | hpos
  · rw [mirrorRepellingPt_of_neg hneg, abs_of_neg hneg]; field_simp; ring
  · rw [mirrorRepellingPt_of_pos hpos, abs_of_pos hpos]; ring

private lemma tendsto_v₁_of_limit (M : MirrorOrbit) {l : Filter ℤ} {s : ℝ}
    (hσ : Tendsto M.sigma₁ l (𝓝 s)) : Tendsto M.v₁ l (𝓝 ((s ^ 2 - M.μ) / (s ^ 2 + M.μ))) :=
  ((((hσ.pow 2).sub tendsto_const_nhds).div ((hσ.pow 2).add tendsto_const_nhds)
    (add_pos_of_nonneg_of_pos (sq_nonneg s) M.sqMass_pos).ne').congr fun n ↦ (M.v₁_def n).symm)

/-- Whenever $\Delta \ge 0$, the velocity $v_1^n$ of particle $1$ converges to
$-\sqrt{\Delta} / |\mathcal{E}|$ as $n \to +\infty$. -/
theorem tendsto_v₁_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.v₁ atTop (𝓝 (-√M.discriminant / |M.ℰ|)) := by
  have hlim := M.tendsto_v₁_of_limit (M.tendsto_sigma₁_atTop hΔ)
  rwa [attracting_velocity_eq M.sqMass_pos (M.discriminant_def ▸ hΔ), ← M.discriminant_def] at hlim

/-- Whenever $\Delta \ge 0$, the velocity $v_1^n$ of particle $1$ converges to
$\sqrt{\Delta} / |\mathcal{E}|$ as $n \to -\infty$. -/
theorem tendsto_v₁_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.v₁ atBot (𝓝 (√M.discriminant / |M.ℰ|)) := by
  have hlim := M.tendsto_v₁_of_limit (M.tendsto_sigma₁_atBot hΔ)
  rwa [repelling_velocity_eq M.sqMass_pos (M.discriminant_def ▸ hΔ), ← M.discriminant_def] at hlim

/-- Whenever $\Delta \ge 0$ and $\mathcal{E} > 0$, $v_1^n \to -\sqrt{\Delta} / \mathcal{E}$ as
$n \to +\infty$. -/
theorem tendsto_v₁_atTop_of_pos (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) (hℰ : 0 < M.ℰ) :
    Tendsto M.v₁ atTop (𝓝 (-√M.discriminant / M.ℰ)) := by
  simpa [abs_of_pos hℰ] using M.tendsto_v₁_atTop hΔ

/-- Whenever $\Delta \ge 0$ and $\mathcal{E} > 0$, $v_1^n \to \sqrt{\Delta} / \mathcal{E}$ as
$n \to -\infty$. -/
theorem tendsto_v₁_atBot_of_pos (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) (hℰ : 0 < M.ℰ) :
    Tendsto M.v₁ atBot (𝓝 (√M.discriminant / M.ℰ)) := by
  simpa [abs_of_pos hℰ] using M.tendsto_v₁_atBot hΔ

private lemma sigma₁_sq_sub_sqMass_parabolic (M : MirrorOrbit) (hΔ : M.discriminant = 0) (n : ℤ) :
    M.sigma₁ n ^ 2 - M.μ =
      M.ℰ ^ 2 * (2 * (M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ)) + 1) /
        (M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ)) ^ 2 := by
  set c := M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ) with hc_def
  have hc : c ≠ 0 := by
    rw [hc_def, ← M.parabolic_energy_div_sub_sigma₁ hΔ n]
    exact div_ne_zero (M.halfEnergy_ne_zero_of_discriminant_eq_zero hΔ)
      (sub_ne_zero.mpr (M.sigma₁_ne_halfEnergy_of_discriminant_eq_zero hΔ n))
  have hμ_eq : M.μ = M.ℰ ^ 2 := by
    have hd := M.discriminant_def; rw [hΔ, mirrorDiscriminant_def] at hd; linarith
  rw [M.sigma₁_eq_parabolic_of_discriminant_eq_zero hΔ n, ← hc_def, hμ_eq]
  field_simp; ring

/-- When $\Delta = 0$, $v_1^n$ converges to $0$ from below ($v_1^n \to 0^-$) as $n \to +\infty$. -/
theorem tendsto_v₁_atTop_nhdsLT_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    Tendsto M.v₁ atTop (𝓝[<] 0) := by
  have hv₀ : Tendsto M.v₁ atTop (𝓝 0) := by simpa [hΔ] using M.tendsto_v₁_atTop hΔ.symm.le
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within M.v₁ hv₀ ?_
  set c₀ := M.ℰ / (M.sigma₁ 0 - M.ℰ)
  obtain ⟨N, hN⟩ := exists_nat_gt (c₀ + 1)
  filter_upwards [ eventually_ge_atTop (N : ℤ) ] with n hn
  rw [Set.mem_Iio, M.v₁_def, M.sigma₁_sq_sub_sqMass_parabolic hΔ n]
  have hNr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc_neg : 2 * (c₀ - (n : ℝ)) + 1 < 0 := by linarith
  have hc_ne : c₀ - (n : ℝ) ≠ 0 := by linarith
  have hℰ_pos : 0 < M.ℰ ^ 2 := sq_pos_of_ne_zero (M.halfEnergy_ne_zero_of_discriminant_eq_zero hΔ)
  have hnum : M.ℰ ^ 2 * (2 * (c₀ - (n : ℝ)) + 1) / (c₀ - (n : ℝ)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hℰ_pos hc_neg) (sq_pos_of_ne_zero hc_ne)
  exact div_neg_of_neg_of_pos hnum (add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos)

/-- When $\Delta = 0$, $v_1^n$ converges to $0$ from above ($v_1^n \to 0^+$) as $n \to -\infty$. -/
theorem tendsto_v₁_atBot_nhdsGT_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    Tendsto M.v₁ atBot (𝓝[>] 0) := by
  have hv₀ : Tendsto M.v₁ atBot (𝓝 0) := by simpa [hΔ] using M.tendsto_v₁_atBot hΔ.symm.le
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within M.v₁ hv₀ ?_
  set c₀ := M.ℰ / (M.sigma₁ 0 - M.ℰ)
  obtain ⟨N, hN⟩ := exists_nat_gt (-c₀)
  filter_upwards [ eventually_le_atBot (-(N : ℤ)) ] with n hn
  rw [Set.mem_Ioi, M.v₁_def, M.sigma₁_sq_sub_sqMass_parabolic hΔ n]
  have hNr : (n : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hn
  have hc_pos : 0 < c₀ - (n : ℝ) := by linarith
  have hℰ_pos : 0 < M.ℰ ^ 2 := sq_pos_of_ne_zero (M.halfEnergy_ne_zero_of_discriminant_eq_zero hΔ)
  have hnum : 0 < M.ℰ ^ 2 * (2 * (c₀ - (n : ℝ)) + 1) / (c₀ - (n : ℝ)) ^ 2 :=
    div_pos (mul_pos hℰ_pos (by linarith)) (sq_pos_of_pos hc_pos)
  exact div_pos hnum (add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos)

/-- For every $\Delta \ge 0$, particle $1$ eventually moves strictly to the left ($v_1^n < 0$) as
$n \to +\infty$. -/
theorem eventually_v₁_neg_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    ∀ᶠ n in atTop, M.v₁ n < 0 := by
  rcases hΔ.eq_or_lt with h0 | hpos
  · exact (tendsto_nhdsWithin_iff.mp (M.tendsto_v₁_atTop_nhdsLT_zero h0.symm)).2
  · have hlim_neg : -√M.discriminant / |M.ℰ| < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr hpos))
        (abs_pos.mpr (M.halfEnergy_ne_zero_of_nonneg hΔ))
    exact (tendsto_order.mp (M.tendsto_v₁_atTop hΔ)).2 0 hlim_neg

/-- For every $\Delta \ge 0$, particle $1$ eventually moves strictly to the right ($0 < v_1^n$) as
$n \to -\infty$. -/
theorem eventually_v₁_pos_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    ∀ᶠ n in atBot, 0 < M.v₁ n := by
  rcases hΔ.eq_or_lt with h0 | hpos
  · exact (tendsto_nhdsWithin_iff.mp (M.tendsto_v₁_atBot_nhdsGT_zero h0.symm)).2
  · have hlim_pos : 0 < √M.discriminant / |M.ℰ| :=
      div_pos (Real.sqrt_pos.mpr hpos) (abs_pos.mpr (M.halfEnergy_ne_zero_of_nonneg hΔ))
    exact (tendsto_order.mp (M.tendsto_v₁_atBot hΔ)).1 0 hlim_pos

/-- When $\Delta = 0$, the discrete constant of motion $k = x_1^0 E_2^0 / \sigma_1^0$ is strictly
positive. -/
theorem constOfMotion_pos_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0) :
    0 < M.constOfMotion := by
  have hx := M.x₁_neg 0
  rw [M.x₁_eq_mirrorPosFun 0, mirrorPosFun_def, ← M.discriminant_def, hΔ, sub_zero] at hx
  have hsq : 0 < (M.sigma₁ 0 - M.ℰ) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr (M.sigma₁_ne_halfEnergy_of_discriminant_eq_zero hΔ 0))
  have hnum : -2 * M.constOfMotion * M.sigma₁ 0 ^ 2 < 0 := (div_neg_iff.mp hx).resolve_left
    (fun h ↦ absurd h.2 (not_lt_of_gt hsq)) |>.1
  have hσ_pos : 0 < M.sigma₁ 0 ^ 2 := sq_pos_of_ne_zero (M.sigma₁_ne_zero 0)
  nlinarith

/-- In the parabolic regime $\Delta = 0$, the collision positions grow quadratically according to
$x_1^n = -2 k (1 + \mathcal{E} / (\sigma_1^0 - \mathcal{E}) - n)^2$. -/
theorem x₁_eq_parabolic_sq_of_discriminant_eq_zero (M : MirrorOrbit) (hΔ : M.discriminant = 0)
    (n : ℤ) :
    M.x₁ n = -2 * M.constOfMotion * (1 + M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ)) ^ 2 := by
  have hsub : M.sigma₁ n - M.ℰ ≠ 0 :=
    sub_ne_zero.mpr (M.sigma₁_ne_halfEnergy_of_discriminant_eq_zero hΔ n)
  have hquot : M.sigma₁ n / (M.sigma₁ n - M.ℰ) = 1 + M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ) := by
    rw [add_sub_assoc, ← M.parabolic_energy_div_sub_sigma₁ hΔ n]
    field_simp; ring
  calc
    M.x₁ n = -2 * M.constOfMotion * M.sigma₁ n ^ 2 / (M.sigma₁ n - M.ℰ) ^ 2 := by
      rw [M.x₁_eq_mirrorPosFun n, mirrorPosFun_def, ← M.discriminant_def, hΔ, sub_zero]
    _ = -2 * M.constOfMotion * (M.sigma₁ n / (M.sigma₁ n - M.ℰ)) ^ 2 := by
      rw [div_pow, mul_div_assoc]
    _ = -2 * M.constOfMotion * (1 + M.ℰ / (M.sigma₁ 0 - M.ℰ) - (n : ℝ)) ^ 2 := by rw [hquot]

private lemma tendsto_x₁_of_limits (M : MirrorOrbit) {l : Filter ℤ} {s : ℝ}
    (hs : s ≠ 0) (hσ : Tendsto M.sigma₁ l (𝓝 s)) (hE₂ : Tendsto M.E₂ l (𝓝 0)) :
    Tendsto M.x₁ l atBot := by
  have hc : 0 < |M.constOfMotion| * |s| :=
    mul_pos (abs_pos.mpr M.constOfMotion_ne_zero) (abs_pos.mpr hs)
  have hnum := hσ.abs.const_mul |M.constOfMotion|
  have hden : Tendsto (fun n : ℤ ↦ |M.E₂ n|) l (𝓝 0) := by simpa using hE₂.abs
  have habs : Tendsto (fun n : ℤ ↦ |M.x₁ n|) l atTop :=
    (tendsto_div_atTop_of_pos_of_tendsto_zero hnum hc hden
      fun n ↦ abs_pos.mpr (M.E₂_ne_zero n)).congr
      fun n ↦ by rw [M.x₁_eq_constOfMotion_mul_sigma₁_div_E₂ n, abs_div, abs_mul]
  exact (tendsto_neg_atTop_atBot.comp habs).congr fun n ↦ by
    dsimp; rw [abs_of_neg (M.x₁_neg n), neg_neg]

/-- Whenever $\Delta \ge 0$, $x_1^n \to -\infty$ as $n \to +\infty$. -/
theorem tendsto_x₁_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.x₁ atTop atBot :=
  M.tendsto_x₁_of_limits (mirrorAttractingPt_ne_zero M.sqMass_pos (M.discriminant_def ▸ hΔ))
    (M.tendsto_sigma₁_atTop hΔ) (M.tendsto_E₂_atTop hΔ)

/-- Whenever $\Delta \ge 0$, $x_1^n \to -\infty$ as $n \to -\infty$. -/
theorem tendsto_x₁_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.x₁ atBot atBot :=
  M.tendsto_x₁_of_limits (mirrorRepellingPt_ne_zero M.sqMass_pos (M.discriminant_def ▸ hΔ))
    (M.tendsto_sigma₁_atBot hΔ) (M.tendsto_E₂_atBot hΔ)

/-- Whenever $\Delta \ge 0$, $x_4^n \to +\infty$ as $n \to +\infty$. -/
theorem tendsto_x₄_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.x₄ atTop atTop :=
  (tendsto_neg_atBot_atTop.comp (M.tendsto_x₁_atTop hΔ)).congr fun n ↦ (M.x₄_def n).symm

/-- Whenever $\Delta \ge 0$, $x_4^n \to +\infty$ as $n \to -\infty$. -/
theorem tendsto_x₄_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.x₄ atBot atTop :=
  (tendsto_neg_atBot_atTop.comp (M.tendsto_x₁_atBot hΔ)).congr fun n ↦ (M.x₄_def n).symm

/-! ### Continuous-time escape and inner-particle zero-energy limits -/

private lemma pos_zero_convex (M : MirrorOrbit) (t : ℝ) :
    let n := M.stepIndex t
    let θ := (t - M.tCol n) / M.tau n
    0 ≤ θ ∧ θ ≤ 1 ∧ M.pos t 0 = (1 - θ) * M.x₁ n + θ * M.x₁ (n + 1) := by
  intro n θ
  have hτ : 0 < M.tau n := M.tau_pos n
  refine ⟨div_nonneg (sub_nonneg.mpr (M.tCol_stepIndex_le t)) hτ.le,
    (div_le_one hτ).mpr (by rw [← M.tCol_sub_eq_tau n]; linarith [M.lt_tCol_stepIndex_succ t]), ?_⟩
  rw [M.pos_zero t, M.x₁_succ_eq_add_v₁_mul_tau n, ← div_mul_cancel₀ (t - M.tCol n) hτ.ne']
  ring

private lemma pos_zero_mem_Icc_step (M : MirrorOrbit) (t : ℝ) :
    min (M.x₁ (M.stepIndex t)) (M.x₁ (M.stepIndex t + 1)) ≤ M.pos t 0 ∧
      M.pos t 0 ≤ max (M.x₁ (M.stepIndex t)) (M.x₁ (M.stepIndex t + 1)) := by
  obtain ⟨h0, h1, heq⟩ := M.pos_zero_convex t; rw [heq]; exact convex_mem_Icc h0 h1

private lemma particle_one_E_eq_step (M : MirrorOrbit) (t : ℝ) :
    (M.particle t 1).E = M.E₂ (M.stepIndex t) := by
  rw [M.particle_one t]; split_ifs <;> rfl

private lemma tendsto_pos_zero_of_x₁ (M : MirrorOrbit) {l : Filter ℝ} {l' : Filter ℤ}
    (hx : Tendsto M.x₁ l' atBot) (hx_succ : Tendsto (fun n : ℤ ↦ M.x₁ (n + 1)) l' atBot)
    (hstep : Tendsto M.stepIndex l l') : Tendsto (fun t ↦ M.pos t 0) l atBot := by
  have hmax : Tendsto (fun n : ℤ ↦ max (M.x₁ n) (M.x₁ (n + 1))) l' atBot :=
    tendsto_atBot.mpr fun B ↦ by
      filter_upwards [tendsto_atBot.mp hx B, tendsto_atBot.mp hx_succ B] with n h1 h2
      exact max_le h1 h2
  exact tendsto_atBot_mono (fun t ↦ (M.pos_zero_mem_Icc_step t).2) (hmax.comp hstep)

/-- Whenever $\Delta \ge 0$, the continuous-time position $x_1(t)$ of particle $1$ tends to
$-\infty$ as $t \to +\infty$. -/
theorem tendsto_pos_zero_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ M.pos t 0) atTop atBot :=
  M.tendsto_pos_zero_of_x₁ (M.tendsto_x₁_atTop hΔ)
    ((M.tendsto_x₁_atTop hΔ).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id))
    M.tendsto_stepIndex_atTop

/-- Whenever $\Delta \ge 0$, the continuous-time position $x_1(t)$ of particle $1$ tends to
$-\infty$ as $t \to -\infty$. -/
theorem tendsto_pos_zero_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ M.pos t 0) atBot atBot :=
  M.tendsto_pos_zero_of_x₁ (M.tendsto_x₁_atBot hΔ)
    ((M.tendsto_x₁_atBot hΔ).comp (tendsto_atBot_add_const_right atBot 1 tendsto_id))
    M.tendsto_stepIndex_atBot

/-- Whenever $\Delta \ge 0$, the continuous-time position $x_4(t)$ of particle $4$ tends to
$+\infty$ as $t \to +\infty$. -/
theorem tendsto_pos_three_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ M.pos t 3) atTop atTop :=
  (tendsto_neg_atBot_atTop.comp (M.tendsto_pos_zero_atTop hΔ)).congr
    fun t ↦ by dsimp; linarith [M.pos_zero_eq_neg_pos_three t]

/-- Whenever $\Delta \ge 0$, the continuous-time position $x_4(t)$ of particle $4$ tends to
$+\infty$ as $t \to -\infty$. -/
theorem tendsto_pos_three_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ M.pos t 3) atBot atTop :=
  (tendsto_neg_atBot_atTop.comp (M.tendsto_pos_zero_atBot hΔ)).congr
    fun t ↦ by dsimp; linarith [M.pos_zero_eq_neg_pos_three t]

/-- Whenever $\Delta \ge 0$, the continuous-time energy $E_2(t)$ of particle $2$ tends to $0$ as
$t \to +\infty$. -/
theorem tendsto_particle_one_E_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ (M.particle t 1).E) atTop (𝓝 0) :=
  ((M.tendsto_E₂_atTop hΔ).comp M.tendsto_stepIndex_atTop).congr
    fun t ↦ (M.particle_one_E_eq_step t).symm

/-- Whenever $\Delta \ge 0$, the continuous-time energy $E_2(t)$ of particle $2$ tends to $0$ as
$t \to -\infty$. -/
theorem tendsto_particle_one_E_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ (M.particle t 1).E) atBot (𝓝 0) :=
  ((M.tendsto_E₂_atBot hΔ).comp M.tendsto_stepIndex_atBot).congr
    fun t ↦ (M.particle_one_E_eq_step t).symm

/-- Whenever $\Delta \ge 0$, the continuous-time energy $E_3(t)$ of particle $3$ tends to $0$ as
$t \to +\infty$. -/
theorem tendsto_particle_two_E_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ (M.particle t 2).E) atTop (𝓝 0) :=
  (M.tendsto_particle_one_E_atTop hΔ).congr fun t ↦ M.particle_one_E_eq_particle_two_E t

/-- Whenever $\Delta \ge 0$, the continuous-time energy $E_3(t)$ of particle $3$ tends to $0$ as
$t \to -\infty$. -/
theorem tendsto_particle_two_E_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun t ↦ (M.particle t 2).E) atBot (𝓝 0) :=
  (M.tendsto_particle_one_E_atBot hΔ).congr fun t ↦ M.particle_one_E_eq_particle_two_E t

/-- Complete asymptotic escape and zero-graviton-energy package for nonnegative discriminant
$\Delta \ge 0$: the outer collision sequences $x_1^n$ and $x_4^n$ and continuous trajectories
$x_1(t)$ and $x_4(t)$ diverge to $-\infty$ and $+\infty$ in both time directions, while the inner
massless particle energies $E_2(t)$ and $E_3(t)$ converge to $0$ as $t \to \pm\infty$. -/
theorem propEGtoZero (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto M.x₁ atTop atBot ∧
      Tendsto M.x₁ atBot atBot ∧
      Tendsto M.x₄ atTop atTop ∧
      Tendsto M.x₄ atBot atTop ∧
      Tendsto (fun t ↦ M.pos t 0) atTop atBot ∧
      Tendsto (fun t ↦ M.pos t 0) atBot atBot ∧
      Tendsto (fun t ↦ M.pos t 3) atTop atTop ∧
      Tendsto (fun t ↦ M.pos t 3) atBot atTop ∧
      Tendsto (fun t ↦ (M.particle t 1).E) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (M.particle t 1).E) atBot (𝓝 0) ∧
      Tendsto (fun t ↦ (M.particle t 2).E) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (M.particle t 2).E) atBot (𝓝 0) :=
  ⟨M.tendsto_x₁_atTop hΔ, M.tendsto_x₁_atBot hΔ, M.tendsto_x₄_atTop hΔ, M.tendsto_x₄_atBot hΔ,
    M.tendsto_pos_zero_atTop hΔ, M.tendsto_pos_zero_atBot hΔ,
    M.tendsto_pos_three_atTop hΔ, M.tendsto_pos_three_atBot hΔ,
    M.tendsto_particle_one_E_atTop hΔ, M.tendsto_particle_one_E_atBot hΔ,
    M.tendsto_particle_two_E_atTop hΔ, M.tendsto_particle_two_E_atBot hΔ⟩

/-! ### Inverse-square-law asymptotics and continuous-time $\Delta = 0$ characterization -/

/-- Discrete forward inverse-square limit: for $\Delta \ge 0$,
$x_1^n E_2^n \to k \sigma_{\mathrm{at}}$ as $n \to +\infty$. -/
theorem tendsto_x₁_mul_E₂_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ M.x₁ n * M.E₂ n) atTop
      (𝓝 (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)) :=
  ((M.tendsto_sigma₁_atTop hΔ).const_mul M.constOfMotion).congr fun n ↦ (M.x₁_mul_E₂ n).symm

/-- Discrete backward inverse-square limit: for $\Delta \ge 0$,
$x_1^n E_2^n \to k \sigma_{\mathrm{re}}$ as $n \to -\infty$. -/
theorem tendsto_x₁_mul_E₂_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ M.x₁ n * M.E₂ n) atBot
      (𝓝 (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ)) :=
  ((M.tendsto_sigma₁_atBot hΔ).const_mul M.constOfMotion).congr fun n ↦ (M.x₁_mul_E₂ n).symm

/-- Discrete collision-step inverse-square law for $\Delta \ge 0$: $x_1^n E_2^n$ converges to
$k \sigma_{\mathrm{at}}$ as $n \to +\infty$ and to $k \sigma_{\mathrm{re}}$ as $n \to -\infty$,
and when $\Delta = 0$ both limits coincide with $k \mathcal{E}$. -/
theorem propSquareLaw_discrete (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ M.x₁ n * M.E₂ n) atTop
        (𝓝 (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)) ∧
      Tendsto (fun n ↦ M.x₁ n * M.E₂ n) atBot
        (𝓝 (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ)) ∧
      (M.discriminant = 0 →
        M.constOfMotion * mirrorAttractingPt M.μ M.ℰ = M.constOfMotion * M.ℰ ∧
          M.constOfMotion * mirrorRepellingPt M.μ M.ℰ = M.constOfMotion * M.ℰ) :=
  ⟨M.tendsto_x₁_mul_E₂_atTop hΔ, M.tendsto_x₁_mul_E₂_atBot hΔ, fun h0 ↦
    ⟨by rw [mirrorAttractingPt_of_discriminant_eq_zero (M.discriminant_def ▸ h0)],
     by rw [mirrorRepellingPt_of_discriminant_eq_zero (M.discriminant_def ▸ h0)]⟩⟩

private lemma energy₂_mul_pos₁_mem_Icc_step (M : MirrorOrbit) (t : ℝ) :
    let n := M.stepIndex t
    min (M.constOfMotion * M.sigma₁ n) (M.constOfMotion * M.μ / M.sigma₁ n) ≤
        (M.particle t 1).E * M.pos t 0 ∧
      (M.particle t 1).E * M.pos t 0 ≤
        max (M.constOfMotion * M.sigma₁ n) (M.constOfMotion * M.μ / M.sigma₁ n) := by
  intro n
  obtain ⟨h0, h1, hpos⟩ := M.pos_zero_convex t
  have hexpand :
      (M.particle t 1).E * M.pos t 0 =
        (1 - (t - M.tCol n) / M.tau n) * (M.constOfMotion * M.sigma₁ n) +
          ((t - M.tCol n) / M.tau n) * (M.constOfMotion * M.μ / M.sigma₁ n) := by
    rw [M.particle_one_E_eq_step t, hpos]
    calc
      M.E₂ n * ((1 - (t - M.tCol n) / M.tau n) * M.x₁ n +
          ((t - M.tCol n) / M.tau n) * M.x₁ (n + 1)) =
          (1 - (t - M.tCol n) / M.tau n) * (M.x₁ n * M.E₂ n) +
            ((t - M.tCol n) / M.tau n) * (M.E₂ n * M.x₁ (n + 1)) := by ring
      _ = (1 - (t - M.tCol n) / M.tau n) * (M.constOfMotion * M.sigma₁ n) +
            ((t - M.tCol n) / M.tau n) * (M.constOfMotion * M.μ / M.sigma₁ n) := by
        rw [M.x₁_mul_E₂ n, M.E₂_mul_x₁_succ n]
  rw [hexpand]
  exact convex_mem_Icc h0 h1

private lemma tendsto_step_bounds (M : MirrorOrbit) {l : Filter ℝ} {l' : Filter ℤ} {s r : ℝ}
    (hstep : Tendsto M.stepIndex l l') (hσ : Tendsto M.sigma₁ l' (𝓝 s))
    (hs : s ≠ 0) (hr : M.μ / s = r) :
    Tendsto (fun t ↦ min (M.constOfMotion * M.sigma₁ (M.stepIndex t))
        (M.constOfMotion * M.μ / M.sigma₁ (M.stepIndex t))) l
        (𝓝 (min (M.constOfMotion * s) (M.constOfMotion * r))) ∧
      Tendsto (fun t ↦ max (M.constOfMotion * M.sigma₁ (M.stepIndex t))
        (M.constOfMotion * M.μ / M.sigma₁ (M.stepIndex t))) l
        (𝓝 (max (M.constOfMotion * s) (M.constOfMotion * r))) := by
  have hA : Tendsto (fun n : ℤ ↦ M.constOfMotion * M.sigma₁ n) l' (𝓝 (M.constOfMotion * s)) :=
    hσ.const_mul M.constOfMotion
  have hB : Tendsto (fun n : ℤ ↦ M.constOfMotion * M.μ / M.sigma₁ n) l'
      (𝓝 (M.constOfMotion * r)) := by
    have hd : Tendsto (fun n : ℤ ↦ M.constOfMotion * M.μ / M.sigma₁ n) l'
        (𝓝 (M.constOfMotion * M.μ / s)) :=
      ((tendsto_const_nhds (x := M.constOfMotion * M.μ)).div hσ hs).congr fun _ ↦ rfl
    have hval : M.constOfMotion * M.μ / s = M.constOfMotion * r := by rw [mul_div_assoc, hr]
    rwa [hval] at hd
  exact ⟨((hA.min hB).comp hstep).congr fun _ ↦ rfl, ((hA.max hB).comp hstep).congr fun _ ↦ rfl⟩

private lemma tendsto_energy₂_mul_pos₁_of_discriminant_eq_zero_aux (M : MirrorOrbit)
    {l : Filter ℝ} {l' : Filter ℤ} (hΔ : M.discriminant = 0)
    (hstep : Tendsto M.stepIndex l l') (hσ : Tendsto M.sigma₁ l' (𝓝 M.ℰ)) :
    Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) l (𝓝 (M.constOfMotion * M.ℰ)) := by
  have hℰ : M.ℰ ≠ 0 := M.halfEnergy_ne_zero_of_discriminant_eq_zero hΔ
  have hquot : M.μ / M.ℰ = M.ℰ := by
    have hμ_eq : M.μ = M.ℰ ^ 2 := by
      have hd := M.discriminant_def; rw [hΔ, mirrorDiscriminant_def] at hd; linarith
    rw [hμ_eq, sq, mul_div_cancel_right₀ _ hℰ]
  obtain ⟨hmin, hmax⟩ := M.tendsto_step_bounds hstep hσ hℰ hquot
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
    (fun t ↦ (M.energy₂_mul_pos₁_mem_Icc_step t).1)
    (fun t ↦ (M.energy₂_mul_pos₁_mem_Icc_step t).2)

/-- When $\Delta = 0$, the continuous-time product $E_2(t) x_1(t)$ converges to $k \mathcal{E}$ as
$t \to +\infty$. -/
theorem tendsto_energy₂_mul_pos₁_atTop_of_discriminant_eq_zero (M : MirrorOrbit)
    (hΔ : M.discriminant = 0) :
    Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) atTop (𝓝 (M.constOfMotion * M.ℰ)) :=
  M.tendsto_energy₂_mul_pos₁_of_discriminant_eq_zero_aux hΔ M.tendsto_stepIndex_atTop
    (M.tendsto_sigma₁_atTop_of_discriminant_eq_zero hΔ)

/-- When $\Delta = 0$, the continuous-time product $E_2(t) x_1(t)$ converges to $k \mathcal{E}$ as
$t \to -\infty$. -/
theorem tendsto_energy₂_mul_pos₁_atBot_of_discriminant_eq_zero (M : MirrorOrbit)
    (hΔ : M.discriminant = 0) :
    Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) atBot (𝓝 (M.constOfMotion * M.ℰ)) :=
  M.tendsto_energy₂_mul_pos₁_of_discriminant_eq_zero_aux hΔ M.tendsto_stepIndex_atBot
    (M.tendsto_sigma₁_atBot_of_discriminant_eq_zero hΔ)

/-- Continuous-time inverse-square law in the parabolic regime $\Delta = 0$: $E_2(t) x_1(t)$
converges to the common limit $k \mathcal{E}$ both as $t \to +\infty$ and as $t \to -\infty$. -/
theorem propSquareLaw_continuous_of_discriminant_eq_zero (M : MirrorOrbit)
    (hΔ : M.discriminant = 0) :
    Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) atTop (𝓝 (M.constOfMotion * M.ℰ)) ∧
      Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) atBot (𝓝 (M.constOfMotion * M.ℰ)) :=
  ⟨M.tendsto_energy₂_mul_pos₁_atTop_of_discriminant_eq_zero hΔ,
    M.tendsto_energy₂_mul_pos₁_atBot_of_discriminant_eq_zero hΔ⟩

/-- Asymptotic forward interval bound for $\Delta \ge 0$: for every $\varepsilon > 0$, eventually
as $t \to +\infty$, $E_2(t) x_1(t)$ lies within $\varepsilon$ of the closed interval between
$k \sigma_{\mathrm{at}}$ and $k \sigma_{\mathrm{re}}$. -/
theorem eventually_energy₂_mul_pos₁_mem_Icc_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      (M.particle t 1).E * M.pos t 0 ∈
        Set.Icc
          (min (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)
            (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ) - ε)
          (max (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)
            (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ) + ε) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  set a := mirrorAttractingPt M.μ M.ℰ
  set b := mirrorRepellingPt M.μ M.ℰ
  have ha : a ≠ 0 := mirrorAttractingPt_ne_zero M.sqMass_pos hΔ'
  have hquot : M.μ / a = b :=
    (div_eq_iff ha).mpr ((mirrorAttractingPt_mul_mirrorRepellingPt hΔ').symm.trans (mul_comm a b))
  obtain ⟨hmin, hmax⟩ := M.tendsto_step_bounds M.tendsto_stepIndex_atTop
    (M.tendsto_sigma₁_atTop hΔ) ha hquot
  filter_upwards [(tendsto_order.mp hmin).1 (min (M.constOfMotion * a) (M.constOfMotion * b) - ε)
      (by linarith),
    (tendsto_order.mp hmax).2 (max (M.constOfMotion * a) (M.constOfMotion * b) + ε)
      (by linarith)] with t hlo hhi
  obtain ⟨hstep_lo, hstep_hi⟩ := M.energy₂_mul_pos₁_mem_Icc_step t
  exact ⟨hlo.le.trans hstep_lo, hstep_hi.trans hhi.le⟩

/-- Asymptotic backward interval bound for $\Delta \ge 0$: for every $\varepsilon > 0$, eventually
as $t \to -\infty$, $E_2(t) x_1(t)$ lies within $\varepsilon$ of the closed interval between
$k \sigma_{\mathrm{at}}$ and $k \sigma_{\mathrm{re}}$. -/
theorem eventually_energy₂_mul_pos₁_mem_Icc_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atBot,
      (M.particle t 1).E * M.pos t 0 ∈
        Set.Icc
          (min (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)
            (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ) - ε)
          (max (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)
            (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ) + ε) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  set a := mirrorAttractingPt M.μ M.ℰ
  set b := mirrorRepellingPt M.μ M.ℰ
  have hb : b ≠ 0 := mirrorRepellingPt_ne_zero M.sqMass_pos hΔ'
  have hquot : M.μ / b = a :=
    (div_eq_iff hb).mpr (mirrorAttractingPt_mul_mirrorRepellingPt hΔ').symm
  obtain ⟨hmin, hmax⟩ := M.tendsto_step_bounds M.tendsto_stepIndex_atBot
    (M.tendsto_sigma₁_atBot hΔ) hb hquot
  rw [min_comm] at hmin
  rw [max_comm] at hmax
  filter_upwards [(tendsto_order.mp hmin).1 (min (M.constOfMotion * a) (M.constOfMotion * b) - ε)
      (by linarith),
    (tendsto_order.mp hmax).2 (max (M.constOfMotion * a) (M.constOfMotion * b) + ε)
      (by linarith)] with t hlo hhi
  obtain ⟨hstep_lo, hstep_hi⟩ := M.energy₂_mul_pos₁_mem_Icc_step t
  exact ⟨hlo.le.trans hstep_lo, hstep_hi.trans hhi.le⟩

/-- At each outer collision time $t_n$, $E_2(t_n) x_1(t_n) = k \sigma_1^n$. -/
theorem energy₂_mul_pos₁_tCol (M : MirrorOrbit) (n : ℤ) :
    (M.particle (M.tCol n) 1).E * M.pos (M.tCol n) 0 = M.constOfMotion * M.sigma₁ n := by
  rw [M.particle_one_E_eq_step, M.stepIndex_tCol, M.pos_tCol_zero, mul_comm, M.x₁_mul_E₂]

/-- At each central $2$-$3$ collision time $t_{\mathrm{mid}, n}$,
$E_2(t_{\mathrm{mid}, n}) x_1(t_{\mathrm{mid}, n}) =
k (2 \mu \sigma_1^n / ((\sigma_1^n)^2 + \mu))$. -/
theorem energy₂_mul_pos₁_tMid (M : MirrorOrbit) (n : ℤ) :
    (M.particle (M.tMid n) 1).E * M.pos (M.tMid n) 0 =
      M.constOfMotion * (2 * M.μ * M.sigma₁ n / (M.sigma₁ n ^ 2 + M.μ)) := by
  have hden : M.sigma₁ n ^ 2 + M.μ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos).ne'
  have hpos_mid : M.pos (M.tMid n) 0 = M.x₁ n * (1 - M.v₁ n) := by
    rw [M.pos_zero, M.stepIndex_tMid, M.tMid_def]
    ring
  have hv_sub : 1 - M.v₁ n = 2 * M.μ / (M.sigma₁ n ^ 2 + M.μ) := by
    rw [M.v₁_def]; field_simp; ring
  calc
    (M.particle (M.tMid n) 1).E * M.pos (M.tMid n) 0 =
        (M.x₁ n * M.E₂ n) * (1 - M.v₁ n) := by
      rw [M.particle_one_E_eq_step, M.stepIndex_tMid, hpos_mid]; ring
    _ = (M.constOfMotion * M.sigma₁ n) * (2 * M.μ / (M.sigma₁ n ^ 2 + M.μ)) := by
      rw [M.x₁_mul_E₂ n, hv_sub]
    _ = M.constOfMotion * (2 * M.μ * M.sigma₁ n / (M.sigma₁ n ^ 2 + M.μ)) := by ring

/-- Along $t_n$ ($n \to +\infty$) for $\Delta \ge 0$, $E_2(t_n) x_1(t_n) \to
k \sigma_{\mathrm{at}}$. -/
theorem tendsto_energy₂_mul_pos₁_tCol_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ (M.particle (M.tCol n) 1).E * M.pos (M.tCol n) 0) atTop
      (𝓝 (M.constOfMotion * mirrorAttractingPt M.μ M.ℰ)) :=
  ((M.tendsto_sigma₁_atTop hΔ).const_mul M.constOfMotion).congr
    fun n ↦ (M.energy₂_mul_pos₁_tCol n).symm

/-- Along $t_n$ ($n \to -\infty$) for $\Delta \ge 0$, $E_2(t_n) x_1(t_n) \to
k \sigma_{\mathrm{re}}$. -/
theorem tendsto_energy₂_mul_pos₁_tCol_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ (M.particle (M.tCol n) 1).E * M.pos (M.tCol n) 0) atBot
      (𝓝 (M.constOfMotion * mirrorRepellingPt M.μ M.ℰ)) :=
  ((M.tendsto_sigma₁_atBot hΔ).const_mul M.constOfMotion).congr
    fun n ↦ (M.energy₂_mul_pos₁_tCol n).symm

private lemma tendsto_energy₂_mul_pos₁_tMid_of_limit (M : MirrorOrbit) {l : Filter ℤ} {s : ℝ}
    (hs : s ≠ 0) (hq : s ^ 2 - 2 * M.ℰ * s + M.μ = 0) (hσ : Tendsto M.sigma₁ l (𝓝 s)) :
    Tendsto (fun n ↦ (M.particle (M.tMid n) 1).E * M.pos (M.tMid n) 0) l
      (𝓝 (M.constOfMotion * (M.μ / M.ℰ))) := by
  have hden_ne : s ^ 2 + M.μ ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg s) M.sqMass_pos).ne'
  have hlim : Tendsto (fun n : ℤ ↦ M.constOfMotion *
      (2 * M.μ * M.sigma₁ n / (M.sigma₁ n ^ 2 + M.μ))) l
      (𝓝 (M.constOfMotion * (2 * M.μ * s / (s ^ 2 + M.μ)))) :=
    (((hσ.const_mul (2 * M.μ)).div ((hσ.pow 2).add tendsto_const_nhds) hden_ne).const_mul
      M.constOfMotion)
  have hval : 2 * M.μ * s / (s ^ 2 + M.μ) = M.μ / M.ℰ := by
    rw [show s ^ 2 + M.μ = (2 * s) * M.ℰ by linarith, show 2 * M.μ * s = (2 * s) * M.μ by ring,
      mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hs)]
  rw [hval] at hlim
  exact hlim.congr fun n ↦ (M.energy₂_mul_pos₁_tMid n).symm

/-- Along $t_{\mathrm{mid}, n}$ ($n \to +\infty$) for $\Delta \ge 0$,
$E_2(t_{\mathrm{mid}, n}) x_1(t_{\mathrm{mid}, n}) \to k (\mu / \mathcal{E})$. -/
theorem tendsto_energy₂_mul_pos₁_tMid_atTop (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ (M.particle (M.tMid n) 1).E * M.pos (M.tMid n) 0) atTop
      (𝓝 (M.constOfMotion * (M.μ / M.ℰ))) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  exact M.tendsto_energy₂_mul_pos₁_tMid_of_limit (mirrorAttractingPt_ne_zero M.sqMass_pos hΔ')
    ((isFixedPt_mirrorMap_iff M.sqMass_pos hΔ').mp (isFixedPt_mirrorAttractingPt M.sqMass_pos hΔ'))
    (M.tendsto_sigma₁_atTop hΔ)

/-- Along $t_{\mathrm{mid}, n}$ ($n \to -\infty$) for $\Delta \ge 0$,
$E_2(t_{\mathrm{mid}, n}) x_1(t_{\mathrm{mid}, n}) \to k (\mu / \mathcal{E})$. -/
theorem tendsto_energy₂_mul_pos₁_tMid_atBot (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    Tendsto (fun n ↦ (M.particle (M.tMid n) 1).E * M.pos (M.tMid n) 0) atBot
      (𝓝 (M.constOfMotion * (M.μ / M.ℰ))) := by
  have hΔ' : 0 ≤ mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  exact M.tendsto_energy₂_mul_pos₁_tMid_of_limit (mirrorRepellingPt_ne_zero M.sqMass_pos hΔ')
    ((isFixedPt_mirrorMap_iff M.sqMass_pos hΔ').mp (isFixedPt_mirrorRepellingPt M.sqMass_pos hΔ'))
    (M.tendsto_sigma₁_atBot hΔ)

private lemma sqMass_div_energy_ne_fixedPt {μ ℰ σ : ℝ} (hμ : 0 < μ)
    (hΔ : 0 < mirrorDiscriminant μ ℰ) (hσ : σ ≠ 0) (hq : σ ^ 2 - 2 * ℰ * σ + μ = 0) :
    μ / ℰ ≠ σ := by
  have hℰ : ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg hμ hΔ.le
  intro heq
  have hμ_eq : μ = σ * ℰ := (div_eq_iff hℰ).mp heq
  have hfac : σ * (σ - ℰ) = 0 := by linarith
  have hσℰ : σ = ℰ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hσ)
  exact hΔ.ne' (by rw [mirrorDiscriminant_def, hμ_eq, hσℰ]; ring)

/-- When $\Delta > 0$, $\mu / \mathcal{E} \neq \sigma_{\mathrm{at}}$. -/
theorem sqMass_div_energy_ne_mirrorAttractingPt (M : MirrorOrbit) (hΔ : 0 < M.discriminant) :
    M.μ / M.ℰ ≠ mirrorAttractingPt M.μ M.ℰ := by
  have hΔ' : 0 < mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  exact sqMass_div_energy_ne_fixedPt M.sqMass_pos hΔ'
    (mirrorAttractingPt_ne_zero M.sqMass_pos hΔ'.le)
    ((isFixedPt_mirrorMap_iff M.sqMass_pos hΔ'.le).mp
      (isFixedPt_mirrorAttractingPt M.sqMass_pos hΔ'.le))

/-- When $\Delta > 0$, $\mu / \mathcal{E} \neq \sigma_{\mathrm{re}}$. -/
theorem sqMass_div_energy_ne_mirrorRepellingPt (M : MirrorOrbit) (hΔ : 0 < M.discriminant) :
    M.μ / M.ℰ ≠ mirrorRepellingPt M.μ M.ℰ := by
  have hΔ' : 0 < mirrorDiscriminant M.μ M.ℰ := M.discriminant_def ▸ hΔ
  exact sqMass_div_energy_ne_fixedPt M.sqMass_pos hΔ'
    (mirrorRepellingPt_ne_zero M.sqMass_pos hΔ'.le)
    ((isFixedPt_mirrorMap_iff M.sqMass_pos hΔ'.le).mp
      (isFixedPt_mirrorRepellingPt M.sqMass_pos hΔ'.le))

private lemma exists_tendsto_energy₂_mul_pos₁_iff_aux (M : MirrorOrbit)
    {l : Filter ℝ} {l' : Filter ℤ} [l'.NeBot] {s : ℝ} (hΔ : 0 ≤ M.discriminant)
    (hzero : M.discriminant = 0 →
      Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) l (𝓝 (M.constOfMotion * M.ℰ)))
    (htCol : Tendsto M.tCol l' l) (htMid : Tendsto M.tMid l' l)
    (hcol_lim : Tendsto (fun n ↦ (M.particle (M.tCol n) 1).E * M.pos (M.tCol n) 0) l'
      (𝓝 (M.constOfMotion * s)))
    (hmid_lim : Tendsto (fun n ↦ (M.particle (M.tMid n) 1).E * M.pos (M.tMid n) 0) l'
      (𝓝 (M.constOfMotion * (M.μ / M.ℰ))))
    (hne : 0 < M.discriminant → M.μ / M.ℰ ≠ s) :
    (∃ L : ℝ, Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) l (𝓝 L)) ↔
      M.discriminant = 0 := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun h0 ↦ ⟨M.constOfMotion * M.ℰ, hzero h0⟩⟩
  rcases hΔ.eq_or_lt with h0 | hpos
  · exact h0.symm
  · have hcol : L = M.constOfMotion * s := tendsto_nhds_unique (hL.comp htCol) hcol_lim
    have hmid : L = M.constOfMotion * (M.μ / M.ℰ) := tendsto_nhds_unique (hL.comp htMid) hmid_lim
    exact absurd (mul_left_cancel₀ M.constOfMotion_ne_zero (hmid.symm.trans hcol)) (hne hpos)

/-- Sharp forward continuous-time characterization for $\Delta \ge 0$: the continuous-time product
$E_2(t) x_1(t)$ converges as $t \to +\infty$ if and only if $\Delta = 0$. -/
theorem exists_tendsto_energy₂_mul_pos₁_atTop_iff (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    (∃ L : ℝ, Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) atTop (𝓝 L)) ↔
      M.discriminant = 0 :=
  M.exists_tendsto_energy₂_mul_pos₁_iff_aux hΔ
    M.tendsto_energy₂_mul_pos₁_atTop_of_discriminant_eq_zero
    M.tendsto_tCol_atTop M.tendsto_tMid_atTop
    (M.tendsto_energy₂_mul_pos₁_tCol_atTop hΔ) (M.tendsto_energy₂_mul_pos₁_tMid_atTop hΔ)
    M.sqMass_div_energy_ne_mirrorAttractingPt

/-- Sharp backward continuous-time characterization for $\Delta \ge 0$: the continuous-time product
$E_2(t) x_1(t)$ converges as $t \to -\infty$ if and only if $\Delta = 0$. -/
theorem exists_tendsto_energy₂_mul_pos₁_atBot_iff (M : MirrorOrbit) (hΔ : 0 ≤ M.discriminant) :
    (∃ L : ℝ, Tendsto (fun t ↦ (M.particle t 1).E * M.pos t 0) atBot (𝓝 L)) ↔
      M.discriminant = 0 :=
  M.exists_tendsto_energy₂_mul_pos₁_iff_aux hΔ
    M.tendsto_energy₂_mul_pos₁_atBot_of_discriminant_eq_zero
    M.tendsto_tCol_atBot M.tendsto_tMid_atBot
    (M.tendsto_energy₂_mul_pos₁_tCol_atBot hΔ) (M.tendsto_energy₂_mul_pos₁_tMid_atBot hΔ)
    M.sqMass_div_energy_ne_mirrorRepellingPt

end MirrorOrbit

/-! ### Explicit rational positive-discriminant counterexample ($\Delta = 9 / 16 > 0$) -/

/-- Bilateral regularity of $\sigma_0 = 1 / 4$ for $\mu = 1$ and $\mathcal{E} = 5 / 4$
($\Delta = 9 / 16 > 0$). -/
theorem isRegularMirrorInitial_posDiscrCounterexample :
    IsRegularMirrorInitial 1 (5 / 4) (1 / 4) := by
  have hfwd : ∀ k : ℕ,
      0 < (mirrorMap 1 (5 / 4))^[k] (1 / 4) ∧ (mirrorMap 1 (5 / 4))^[k] (1 / 4) < 1 / 2 :=
    fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Function.iterate_succ_apply', mirrorMap_def]
        exact ⟨div_pos one_pos (by linarith [ih.2]),
          (div_lt_iff₀ (by linarith [ih.2])).mpr (by linarith [ih.2])⟩
  have hbwd_tail : ∀ m : ℕ,
      2 < (mirrorInvMap 1 (5 / 4))^[m + 3] (1 / 4) ∧
        (mirrorInvMap 1 (5 / 4))^[m + 3] (1 / 4) < 5 / 2 := fun m ↦ by
    induction m with
    | zero =>
      simp only [zero_add, Function.iterate_succ_apply', Function.iterate_zero_apply,
        mirrorInvMap_def]
      norm_num
    | succ m ih =>
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Function.iterate_succ_apply', mirrorInvMap_def]
      have hpos : 0 < 1 / (mirrorInvMap 1 (5 / 4))^[m + 3] (1 / 4) :=
        div_pos one_pos (by linarith [ih.1])
      have hlt : 1 / (mirrorInvMap 1 (5 / 4))^[m + 3] (1 / 4) < 1 / 2 :=
        (div_lt_div_iff₀ (by linarith [ih.1]) two_pos).mpr (by linarith [ih.1])
      exact ⟨by linarith, by linarith⟩
  refine isRegularMirrorInitial_iff.mpr ⟨fun n ↦ ?_, by norm_num⟩
  cases n with
  | ofNat k => rw [mirrorIter_ofNat]; exact ⟨(hfwd k).1.ne', by linarith [(hfwd k).2]⟩
  | negSucc k =>
    rw [mirrorIter_negSucc]
    match k with
    | 0 => simp only [zero_add, Function.iterate_one, mirrorInvMap_def]; norm_num
    | 1 =>
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, mirrorInvMap_def]
      norm_num
    | m + 2 => exact ⟨by linarith [(hbwd_tail m).1], by linarith [(hbwd_tail m).2]⟩

/-- Explicit rational positive-discriminant `MirrorOrbit` with $\mu = 1$, $\mathcal{E} = 5 / 4$,
$\sigma_0 = 1 / 4$, $x_0 = -1$, and $t_0 = 0$ ($\Delta = 9 / 16 > 0$, $E_1^0 = 17 / 8 > 0$,
$E_2^0 = -7 / 8 < 0$). -/
noncomputable def posDiscrCounterexample : MirrorOrbit :=
  MirrorOrbit.ofInitial 0 one_pos (by norm_num : (-1 : ℝ) < 0)
    isRegularMirrorInitial_posDiscrCounterexample

theorem posDiscrCounterexample_def :
    posDiscrCounterexample =
      MirrorOrbit.ofInitial 0 one_pos (by norm_num : (-1 : ℝ) < 0)
        isRegularMirrorInitial_posDiscrCounterexample := rfl

@[simp, grind =] theorem posDiscrCounterexample_μ : posDiscrCounterexample.μ = 1 := rfl
@[simp, grind =] theorem posDiscrCounterexample_ℰ : posDiscrCounterexample.ℰ = 5 / 4 := rfl
@[simp, grind =]
theorem posDiscrCounterexample_sigma₁_zero : posDiscrCounterexample.sigma₁ 0 = 1 / 4 := rfl
@[simp, grind =] theorem posDiscrCounterexample_x₁_zero : posDiscrCounterexample.x₁ 0 = -1 := by
  simp [posDiscrCounterexample_def]
@[simp, grind =] theorem posDiscrCounterexample_tCol_zero : posDiscrCounterexample.tCol 0 = 0 := by
  simp [posDiscrCounterexample_def]

@[simp, grind =]
theorem posDiscrCounterexample_discriminant : posDiscrCounterexample.discriminant = 9 / 16 := by
  rw [MirrorOrbit.discriminant_def, posDiscrCounterexample_μ, posDiscrCounterexample_ℰ,
    mirrorDiscriminant_def]; norm_num

/-- Attracting fixed point $\sigma_{\mathrm{at}} = 1 / 2$ of `posDiscrCounterexample`. -/
theorem posDiscrCounterexample_attractingPt :
    mirrorAttractingPt posDiscrCounterexample.μ posDiscrCounterexample.ℰ = 1 / 2 := by
  rw [posDiscrCounterexample_μ, posDiscrCounterexample_ℰ,
    mirrorAttractingPt_of_pos (by norm_num), mirrorDiscriminant_def,
    show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- Repelling fixed point $\sigma_{\mathrm{re}} = 2$ of `posDiscrCounterexample`. -/
theorem posDiscrCounterexample_repellingPt :
    mirrorRepellingPt posDiscrCounterexample.μ posDiscrCounterexample.ℰ = 2 := by
  rw [posDiscrCounterexample_μ, posDiscrCounterexample_ℰ,
    mirrorRepellingPt_of_pos (by norm_num), mirrorDiscriminant_def,
    show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

@[simp, grind =]
theorem posDiscrCounterexample_E₁_zero : posDiscrCounterexample.E₁ 0 = 17 / 8 := by
  rw [MirrorOrbit.E₁_def, MirrorOrbit.rho₁_def, posDiscrCounterexample_μ,
    posDiscrCounterexample_sigma₁_zero]; norm_num

@[simp, grind =]
theorem posDiscrCounterexample_E₂_zero : posDiscrCounterexample.E₂ 0 = -7 / 8 := by
  rw [MirrorOrbit.E₂_def, posDiscrCounterexample_μ, posDiscrCounterexample_ℰ,
    posDiscrCounterexample_sigma₁_zero]; norm_num

@[simp, grind =]
theorem posDiscrCounterexample_constOfMotion : posDiscrCounterexample.constOfMotion = 7 / 2 := by
  rw [MirrorOrbit.constOfMotion_def, posDiscrCounterexample_x₁_zero,
    posDiscrCounterexample_E₂_zero, posDiscrCounterexample_sigma₁_zero]; norm_num

/-- On the genuine global $4$-particle relativistic billiard trajectory `posDiscrCounterexample`
with positive-energy massive outer bradyons ($E_1^0 = 17 / 8 > 0$), negative-energy massless inner
particles ($E_2^0 = -7 / 8 < 0$), and positive discriminant ($\Delta = 9 / 16 > 0$), the
continuous-time product $E_2(t) x_1(t)$ fails to converge both as $t \to +\infty$ and as
$t \to -\infty$. -/
theorem posDiscrCounterexample_not_convergent :
    IsFullRelativisticBilliardTrajectory 4 posDiscrCounterexample.collisionSet
        posDiscrCounterexample.pos posDiscrCounterexample.particle ∧
      0 < posDiscrCounterexample.discriminant ∧
      0 < posDiscrCounterexample.E₁ 0 ∧
      posDiscrCounterexample.E₂ 0 < 0 ∧
      (¬ ∃ L : ℝ, Tendsto (fun t ↦ (posDiscrCounterexample.particle t 1).E *
        posDiscrCounterexample.pos t 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ, Tendsto (fun t ↦ (posDiscrCounterexample.particle t 1).E *
        posDiscrCounterexample.pos t 0) atBot (𝓝 L)) := by
  have hΔ : 0 < posDiscrCounterexample.discriminant := by
    rw [posDiscrCounterexample_discriminant]; norm_num
  refine ⟨posDiscrCounterexample.isFullRelativisticBilliardTrajectory, hΔ,
    by rw [posDiscrCounterexample_E₁_zero]; norm_num,
    by rw [posDiscrCounterexample_E₂_zero]; norm_num, ?_, ?_⟩
  · rw [posDiscrCounterexample.exists_tendsto_energy₂_mul_pos₁_atTop_iff hΔ.le]; exact hΔ.ne'
  · rw [posDiscrCounterexample.exists_tendsto_energy₂_mul_pos₁_atBot_iff hΔ.le]; exact hΔ.ne'

end Papers.arxiv_2504_00166

end
