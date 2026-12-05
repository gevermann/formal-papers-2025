/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thanh Tung, Le Xuan Truong, Tan Duc
   Do, Nguyen Ngoc Trong, "Blow-up and blow-up-time estimates for a singular pseudo-parabolic
   equation with a space-time variable exponent", arXiv:2506.04498 (v3),
   https://arxiv.org/abs/2506.04498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_04498.LocalWellPosedness
public import Papers.arxiv_2506_04498.UpperBounds
public import Papers.arxiv_2506_04498.LowerBounds

/-!
# Singular Pseudo-Parabolic Equation: Main Theorems Wired to Maximal Weak Solutions

Top-level formalization connecting Definition 1.1 (`IsWeakSolutionOn`), Definition 1.2
(`IsMaximalWeakSolution`, `BlowsUpAt`), and Proposition 2.3 (`exists_maximalWeakSolution`) to the
main analytical results of `manuscript_v1.3.tex`
(`arXiv:2506.04498v3`) under standard Lean axioms:

- Hardy finiteness note following Definition 1.1 (`\eqref{eq:weak-form}`):
  `Papers.arxiv_2506_04498.integrable_hardyL_norm_sq_of_isWeakSolutionOn`.
- Lemma 2.4 on Definition 1.1 weak solutions:
  `Papers.arxiv_2506_04498.energy_identity_of_isWeakSolutionOn`,
  `Papers.arxiv_2506_04498.nehari_identity_of_isWeakSolutionOn`,
  `Papers.arxiv_2506_04498.energy_identity_of_isWeakSolutionIco`.
- Initial datum non-vanishing from negative modified energy:
  `Papers.arxiv_2506_04498.ne_zero_of_modifiedEnergy_neg`.
- Theorem 1.3:
  `Papers.arxiv_2506_04498.maximal_blowup_upper_bound_neg_energy`,
  `Papers.arxiv_2506_04498.exists_maximalWeakSolution_blowup_neg_energy`.
- Theorem 1.4:
  `Papers.arxiv_2506_04498.maximal_blowup_upper_bound_pos_energy`,
  `Papers.arxiv_2506_04498.exists_maximalWeakSolution_blowup_pos_energy`.
- Theorem 1.5:
  `Papers.arxiv_2506_04498.maximal_blowup_lower_bound_of_mem_Ico`,
  `Papers.arxiv_2506_04498.maximal_blowup_lower_bound`.
- Global vs. finite-time blow-up dichotomy (Definition 1.2 & Theorems 1.3--1.4):
  `Papers.arxiv_2506_04498.blowsUpAt_of_not_isGlobalSolution`,
  `Papers.arxiv_2506_04498.not_isGlobalSolution_of_neg_energy`,
  `Papers.arxiv_2506_04498.not_isGlobalSolution_of_pos_energy`.

## Main declarations

- `Papers.arxiv_2506_04498.integrable_hardyL_norm_sq_of_isWeakSolutionOn`
- `Papers.arxiv_2506_04498.energy_identity_of_isWeakSolutionOn`
- `Papers.arxiv_2506_04498.nehari_identity_of_isWeakSolutionOn`
- `Papers.arxiv_2506_04498.energy_identity_of_isWeakSolutionIco`
- `Papers.arxiv_2506_04498.ne_zero_of_modifiedEnergy_neg`
- `Papers.arxiv_2506_04498.maximal_blowup_upper_bound_neg_energy`
- `Papers.arxiv_2506_04498.exists_maximalWeakSolution_blowup_neg_energy`
- `Papers.arxiv_2506_04498.maximal_blowup_upper_bound_pos_energy`
- `Papers.arxiv_2506_04498.exists_maximalWeakSolution_blowup_pos_energy`
- `Papers.arxiv_2506_04498.maximal_blowup_lower_bound_of_mem_Ico`
- `Papers.arxiv_2506_04498.maximal_blowup_lower_bound`
- `Papers.arxiv_2506_04498.blowsUpAt_of_not_isGlobalSolution`
- `Papers.arxiv_2506_04498.not_isGlobalSolution_of_neg_energy`
- `Papers.arxiv_2506_04498.not_isGlobalSolution_of_pos_energy`
-/

public section

noncomputable section

namespace Papers.arxiv_2506_04498

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Hardy integrability and Lemma 2.4 for weak solutions -/

/-- Hardy finiteness (`\eqref{eq:weak-form}`): for any weak solution `(u, u_t)` on `[0, T]` with
$u_t \in L^2(0, T; W^{1,2}_0(\Omega))$ and $n \ge 3$, $s \mapsto u_t(s)/|x|$ belongs to
$L^2(0, T; L^2(\Omega))$ and $\int_0^T \|u_t(s)/|x|\|_{L^2(\Omega)}^2\,ds < \infty$. -/
theorem integrable_hardyL_norm_sq_of_isWeakSolutionOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : ℝ → ℝ}
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {T : ℝ}
    (hu : IsWeakSolutionOn Ω p k u₀ u u_t T) :
    MemLp (fun s ↦ hardyL hn Ω (u_t s)) 2 (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s ↦ ‖hardyL hn Ω (u_t s)‖ ^ 2) (Ioo 0 T) := by
  have haesm : AEStronglyMeasurable (fun s ↦ hardyL hn Ω (u_t s)) (volume.restrict (Ioo 0 T)) :=
    (hardyL hn Ω).continuous.comp_aestronglyMeasurable hu.2.2.1.aestronglyMeasurable
  have hbound : MemLp (fun s ↦ ‖hardyL hn Ω‖ * ‖u_t s‖) 2 (volume.restrict (Ioo 0 T)) :=
    hu.2.2.1.norm.const_mul ‖hardyL hn Ω‖
  have hmem : MemLp (fun s ↦ hardyL hn Ω (u_t s)) 2 (volume.restrict (Ioo 0 T)) :=
    hbound.mono' haesm (.of_forall fun s ↦ (hardyL hn Ω).le_opNorm (u_t s))
  exact ⟨hmem, hmem.norm.integrable_sq⟩

private lemma pTerm_eq_of_val_eq {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {u v : ℝ → W1p0 volume Ω 2} {t : ℝ}
    (huv : u t = v t) :
    pTerm Ω p u t = pTerm Ω p v t := by
  simp only [pTerm_def, huv]

private lemma energy_dissipation_integral_eq {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k : ℝ → ℝ)
    {u ũ u_t ũ_t : ℝ → W1p0 volume Ω 2} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hu_eq : ∀ s ∈ Ioc 0 t₀, ũ s = u s)
    (hut_ae : ũ_t =ᵐ[volume.restrict (Ioc 0 t₀)] u_t) :
    (∫ s in (0 : ℝ)..t₀,
      (‖hardyL hn Ω (ũ_t s)‖ ^ 2 +
        ‖W1p.gradient (ũ_t s : W1p volume Ω 2)‖ ^ 2 +
        deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (ũ s : W1p volume Ω 2) x| ^ p x s) +
        k s * pTerm Ω p ũ s)) =
    ∫ s in (0 : ℝ)..t₀,
      (‖hardyL hn Ω (u_t s)‖ ^ 2 +
        ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
        deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
        k s * pTerm Ω p u s) := by
  rw [intervalIntegral.integral_of_le ht₀, intervalIntegral.integral_of_le ht₀]
  refine integral_congr_ae ?_
  filter_upwards [hut_ae, ae_restrict_mem measurableSet_Ioc] with s hs_ut hs
  have hus : ũ s = u s := hu_eq s hs
  have h1 : ‖hardyL hn Ω (ũ_t s)‖ ^ 2 = ‖hardyL hn Ω (u_t s)‖ ^ 2 :=
    congrArg (fun v ↦ ‖hardyL hn Ω v‖ ^ 2) hs_ut
  have h2 :
      ‖W1p.gradient (ũ_t s : W1p volume Ω 2)‖ ^ 2 =
        ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 :=
    congrArg (fun v : W1p0 volume Ω 2 ↦ ‖W1p.gradient (v : W1p volume Ω 2)‖ ^ 2) hs_ut
  have h3 :
      deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x s) * |W1p.value (ũ s : W1p volume Ω 2) x| ^ p x s) =
      deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) :=
    congrArg (fun v : W1p0 volume Ω 2 ↦ deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 / p x s) * |W1p.value (v : W1p volume Ω 2) x| ^ p x s)) hus
  have h4 : k s * pTerm Ω p ũ s = k s * pTerm Ω p u s :=
    congrArg (k s * ·) (pTerm_eq_of_val_eq p hus)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4

/-- Energy dissipation identity for Definition 1.1 weak solutions `IsWeakSolutionOn` on $[0, T)$
(Lemma 2.4(1), `\eqref{eq:energy-identity}`). -/
theorem energy_identity_of_isWeakSolutionOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {T : ℝ}
    (hu : IsWeakSolutionOn Ω p k u₀ u u_t T) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) :
    energyFunctional p k (u t₀) t₀ +
      ∫ s in (0 : ℝ)..t₀,
        (‖hardyL hn Ω (u_t s)‖ ^ 2 +
          ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
          deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
          k s * pTerm Ω p u s) =
      energyFunctional p k u₀ 0 := by
  obtain ⟨ũ, ũ_t, hũ_eq, hũt_ae, hũ⟩ :=
    weakSolutionOn_exists_c1_representative hn hΩ hp hk hu
  have hid := energy_identity hn hΩ hp hk hũ ht₀
  have hũ_t₀ : ũ t₀ = u t₀ := hũ_eq ⟨ht₀.1, ht₀.2.le⟩
  have hae_ut : ũ_t =ᵐ[volume.restrict (Ioc 0 t₀)] u_t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₀.2.le) hũt_ae
  have hint := energy_dissipation_integral_eq hn p k ht₀.1
    (fun s hs ↦ hũ_eq ⟨hs.1.le, hs.2.trans ht₀.2.le⟩) hae_ut
  have hterm : energyFunctional p k (ũ t₀) t₀ = energyFunctional p k (u t₀) t₀ := by
    rw [hũ_t₀]
  linarith

/-- Nehari identity for Definition 1.1 weak solutions `IsWeakSolutionOn` (Lemma 2.4(2),
`\eqref{eq:L-identity}`): there exists a $C^1([0, T); W^{1,2}_0(\Omega))$
representative `(ũ, ũ_t)` agreeing with `u` on `[0, T]` and a.e. with `u_t` on `(0, T)` such
that $\frac{d}{dt} L(\tilde{u}(t)) = -I(u(t), t)$ on $[0, T)$. -/
theorem nehari_identity_of_isWeakSolutionOn {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u u_t : ℝ → W1p0 volume Ω 2} {T : ℝ}
    (hu : IsWeakSolutionOn Ω p k u₀ u u_t T) :
    ∃ ũ ũ_t : ℝ → W1p0 volume Ω 2,
      EqOn ũ u (Icc 0 T) ∧
      ũ_t =ᵐ[volume.restrict (Ioo 0 T)] u_t ∧
      ∀ t ∈ Ico 0 T,
        HasDerivAt (fun s ↦ normEnergyFunctional hn (ũ s)) (-nehariFunctional p k (u t) t) t := by
  obtain ⟨ũ, ũ_t, hũ_eq, hũt_ae, hũ⟩ :=
    weakSolutionOn_exists_c1_representative hn hΩ hp hk hu
  refine ⟨ũ, ũ_t, hũ_eq, hũt_ae, fun t ht ↦ ?_⟩
  have hũt : ũ t = u t := hũ_eq ⟨ht.1, ht.2.le⟩
  simpa only [hũt] using normEnergyFunctional_hasDerivAt hn hp hũ ht

private lemma exists_real_gt_of_ofReal_lt {a : ℝ} {Tstar : ℝ≥0∞}
    (hpos : 0 < Tstar) (ha : 0 ≤ a) (hlt : ENNReal.ofReal a < Tstar) :
    ∃ T : ℝ, a < T ∧ 0 < T ∧ ENNReal.ofReal T < Tstar := by
  by_cases htop : Tstar = ⊤
  · subst htop
    exact ⟨a + 1, by linarith, by linarith, ENNReal.ofReal_lt_top⟩
  · have hT_pos : 0 < Tstar.toReal := ENNReal.toReal_pos hpos.ne' htop
    have ha_lt : a < Tstar.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hT_pos).mp
        (lt_of_lt_of_eq hlt (ENNReal.ofReal_toReal htop).symm)
    refine ⟨(a + Tstar.toReal) / 2, by linarith, by linarith, ?_⟩
    exact lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (by linarith))
      (ENNReal.ofReal_toReal htop)

/-- Energy dissipation identity for half-open weak solutions `IsWeakSolutionIco` on `[0, T^*)`
(Lemma 2.4(1), `\eqref{eq:energy-identity}`). -/
theorem energy_identity_of_isWeakSolutionIco {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hu : IsWeakSolutionIco Ω p k u₀ u Tstar)
    {t₀ : ℝ} (ht₀_nonneg : 0 ≤ t₀) (ht₀_lt : ENNReal.ofReal t₀ < Tstar) :
    ∃ (T : ℝ) (u_t : ℝ → W1p0 volume Ω 2),
      t₀ < T ∧ ENNReal.ofReal T < Tstar ∧
      IsWeakSolutionOn Ω p k u₀ u u_t T ∧
      energyFunctional p k (u t₀) t₀ +
        ∫ s in (0 : ℝ)..t₀,
          (‖hardyL hn Ω (u_t s)‖ ^ 2 +
            ‖W1p.gradient (u_t s : W1p volume Ω 2)‖ ^ 2 +
            deriv k s * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
              (1 / p x s) * |W1p.value (u s : W1p volume Ω 2) x| ^ p x s) +
            k s * pTerm Ω p u s) =
        energyFunctional p k u₀ 0 := by
  obtain ⟨T, ht₀_T, hT_pos, hT_lt⟩ := exists_real_gt_of_ofReal_lt hu.1 ht₀_nonneg ht₀_lt
  obtain ⟨u_t, huT⟩ := hu.2 T hT_pos hT_lt
  exact ⟨T, u_t, ht₀_T, hT_lt, huT,
    energy_identity_of_isWeakSolutionOn hn hΩ hp hk huT ⟨ht₀_nonneg, ht₀_T⟩⟩

/-! ### Theorem 1.3: negative initial modified energy -/

private lemma coeff_kInf_nonneg {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf) :
    0 ≤ kInf := by
  obtain ⟨hk_diff, _, hk0, hk_deriv, hk_tend⟩ := hk
  have hmono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hk_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hk_diff s (interior_subset hs)).differentiableWithinAt)
      (fun s hs ↦ hk_deriv s (interior_subset hs))
  have hle : k 0 ≤ kInf := by
    refine ge_of_tendsto hk_tend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  linarith

/-- Any initial datum with negative modified energy $E(u_0, 0) < 0$ is automatically nonzero. -/
theorem ne_zero_of_modifiedEnergy_neg {n : ℕ} (_hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2}
    (hE0 : modifiedEnergy p k kInf u₀ 0 < 0) :
    u₀ ≠ 0 := by
  intro hu₀
  subst hu₀
  have hval_zero : W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    change W1p.value (0 : W1p volume Ω 2) = 0
    rw [← W1p.valueL_apply, map_zero]
  have hgrad_zero : W1p.gradient ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) = 0 := by
    change W1p.gradient (0 : W1p volume Ω 2) = 0
    rw [← W1p.gradientL_apply, map_zero]
  have hgrad_int :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) x‖ ^ 2) = 0 := by
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hgrad_zero, norm_zero,
      zero_pow two_ne_zero]
  have hval_ae :
      (W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    rw [hval_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have hval_int :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 / p x 0) * |W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) x| ^ p x 0) = 0 := by
    have hzero_ae :
        (fun x ↦
          (1 / p x 0) * |W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) x| ^ p x 0) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
      filter_upwards [hval_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx_ae hx
      have hpx : p x 0 ≠ 0 := by linarith [hp.1, (hp.2.2.2.1 x (subset_closure hx) 0 le_rfl).1]
      have hx0 : W1p.value ((0 : W1p0 volume Ω 2) : W1p volume Ω 2) x = 0 := by
        simpa using hx_ae
      rw [hx0, abs_zero, Real.zero_rpow hpx, mul_zero]
      rfl
    rw [integral_congr_ae hzero_ae]
    simp
  have hJ0 : energyFunctional p k (0 : W1p0 volume Ω 2) 0 = 0 := by
    rw [energyFunctional_def, hgrad_int, hval_int]
    ring
  have hp_int_nn : 0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), 1 / p x 0 := by
    refine setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_
    have : 2 < p x 0 := by linarith [hp.1, (hp.2.2.2.1 x (subset_closure hx) 0 le_rfl).1]
    positivity
  have hE_nn : 0 ≤ modifiedEnergy p k kInf (0 : W1p0 volume Ω 2) 0 := by
    rw [modifiedEnergy_def, hJ0, zero_add]
    exact mul_nonneg (coeff_kInf_nonneg hk) hp_int_nn
  linarith

/-- **Theorem 1.3** for maximal weak solutions: if $E(u_0, 0) < 0$ and
$u$ is a maximal weak solution to `(P)` on $[0, T^*)$, then $T^* < \infty$, $u$ blows up at $T^*$
in the sense of `\eqref{eq:blowup}`, and
$$T^* \le \frac{\|u_0/|x|\|_{L^2(\Omega)}^2 + \|\nabla u_0\|_{L^2(\Omega)}^2}
  {p^- (p^- - 2) [-E(u_0, 0)]}.$$ -/
theorem maximal_blowup_upper_bound_neg_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hE0 : modifiedEnergy p k kInf u₀ 0 < 0)
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar) :
    Tstar < ⊤ ∧ BlowsUpAt hn u Tstar.toReal ∧
      Tstar.toReal ≤
        (‖hardyL hn Ω u₀‖ ^ 2 + ‖W1p.gradient (u₀ : W1p volume Ω 2)‖ ^ 2) /
          (pMin * (pMin - 2) * (-modifiedEnergy p k kInf u₀ 0)) := by
  have hu₀ : u₀ ≠ 0 := ne_zero_of_modifiedEnergy_neg hn hp hk hE0
  let B : ℝ :=
    (‖hardyL hn Ω u₀‖ ^ 2 + ‖W1p.gradient (u₀ : W1p volume Ω 2)‖ ^ 2) /
      (pMin * (pMin - 2) * (-modifiedEnergy p k kInf u₀ 0))
  have hpMin2 : 2 < pMin := hp.1
  have hL0_pos : 0 < normEnergyFunctional hn u₀ :=
    normEnergyFunctional_pos_of_ne_zero hn hΩ hu₀
  have hnum_pos : 0 < ‖hardyL hn Ω u₀‖ ^ 2 + ‖W1p.gradient (u₀ : W1p volume Ω 2)‖ ^ 2 := by
    rw [normEnergyFunctional_def] at hL0_pos
    linarith
  have hB_pos : 0 < B :=
    div_pos hnum_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  have hTle : Tstar ≤ ENNReal.ofReal B := by
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hBT, hT_pos, hT_lt⟩ := exists_real_gt_of_ofReal_lt hmax.1.1 hB_pos.le hlt
    obtain ⟨u_t, huT⟩ := hmax.1.2 T hT_pos hT_lt
    obtain ⟨ũ, ũ_t, _, _, hũ⟩ := weakSolutionOn_exists_c1_representative hn hΩ hp hk huT
    have hTB : T ≤ B := blowup_upper_bound_neg_energy_eq_norm_sq hn hΩ hp hk hu₀ hE0 hũ
    linarith
  have hfin : Tstar < ⊤ := lt_of_le_of_lt hTle ENNReal.ofReal_lt_top
  refine ⟨hfin, maximalWeakSolution_blowsUp_of_lt_top hn hΩ hp hk hmax hfin, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTle).trans_eq (ENNReal.toReal_ofReal hB_pos.le)

/-- **Theorem 1.3** combined with Proposition 2.3:
for every initial datum $u_0 \in W^{1,2}_0(\Omega)$ with $E(u_0, 0) < 0$, there exists a maximal
weak solution $u$ on $[0, T^*)$ blowing up in finite time $T^*$ satisfying the negative-energy
upper bound. -/
theorem exists_maximalWeakSolution_blowup_neg_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2}
    (hE0 : modifiedEnergy p k kInf u₀ 0 < 0) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume Ω 2),
      IsMaximalWeakSolution Ω p k u₀ u Tstar ∧
      Tstar < ⊤ ∧ BlowsUpAt hn u Tstar.toReal ∧
      Tstar.toReal ≤
        (‖hardyL hn Ω u₀‖ ^ 2 + ‖W1p.gradient (u₀ : W1p volume Ω 2)‖ ^ 2) /
          (pMin * (pMin - 2) * (-modifiedEnergy p k kInf u₀ 0)) := by
  obtain ⟨Tstar, u, hmax⟩ := exists_maximalWeakSolution hn hΩ hp hk u₀
  exact ⟨Tstar, u, hmax, maximal_blowup_upper_bound_neg_energy hn hΩ hp hk hE0 hmax⟩

/-! ### Theorem 1.4: nonnegative subcritical initial modified energy -/

/-- **Theorem 1.4** for maximal weak solutions: if
$0 \le C_1 E(u_0, 0) < L(0)$ (with $E(u_0, 0) \ge 0$) and $u$ is a maximal weak solution to `(P)`
on $[0, T^*)$, then $T^* < \infty$, $u$ blows up at $T^*$ in the sense of `\eqref{eq:blowup}`, and
$$T^* \le \frac{8 C_1 (p^- - 1) L(0)}{p^- (p^- - 2)^2 (L(0) - C_1 E(u_0, 0))}.$$ -/
theorem maximal_blowup_upper_bound_pos_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hE0_nonneg : 0 ≤ modifiedEnergy p k kInf u₀ 0)
    (hE0_lt : posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0 < normEnergyFunctional hn u₀)
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar) :
    Tstar < ⊤ ∧ BlowsUpAt hn u Tstar.toReal ∧
      Tstar.toReal ≤
        8 * (pMin - 1) * posEnergyC1 n pMin * normEnergyFunctional hn u₀ /
          (pMin * (pMin - 2) ^ 2 *
            (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0)) := by
  have hpMin2 : 2 < pMin := hp.1
  have hC1_pos : 0 < posEnergyC1 n pMin := posEnergyC1_pos hn hpMin2
  have hC1E0_nn : 0 ≤ posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0 :=
    mul_nonneg hC1_pos.le hE0_nonneg
  have hL0_pos : 0 < normEnergyFunctional hn u₀ := hC1E0_nn.trans_lt hE0_lt
  let B : ℝ :=
    8 * (pMin - 1) * posEnergyC1 n pMin * normEnergyFunctional hn u₀ /
      (pMin * (pMin - 2) ^ 2 *
        (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0))
  have hB_pos : 0 < B :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hC1_pos) hL0_pos)
      (mul_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (sub_pos.mpr hE0_lt))
  have hTle : Tstar ≤ ENNReal.ofReal B := by
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hBT, hT_pos, hT_lt⟩ := exists_real_gt_of_ofReal_lt hmax.1.1 hB_pos.le hlt
    obtain ⟨u_t, huT⟩ := hmax.1.2 T hT_pos hT_lt
    obtain ⟨ũ, ũ_t, _, _, hũ⟩ := weakSolutionOn_exists_c1_representative hn hΩ hp hk huT
    have hTB : T ≤ B := blowup_upper_bound_pos_energy hn hΩ hp hk hC1E0_nn hE0_lt hũ
    linarith
  have hfin : Tstar < ⊤ := lt_of_le_of_lt hTle ENNReal.ofReal_lt_top
  refine ⟨hfin, maximalWeakSolution_blowsUp_of_lt_top hn hΩ hp hk hmax hfin, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTle).trans_eq (ENNReal.toReal_ofReal hB_pos.le)

/-- **Theorem 1.4** combined with Proposition 2.3:
for every initial datum $u_0 \in W^{1,2}_0(\Omega)$ with $0 \le C_1 E(u_0, 0) < L(0)$ (and
$E(u_0, 0) \ge 0$), there exists a maximal weak solution $u$ on $[0, T^*)$ blowing up in finite time
$T^*$ satisfying the positive-energy upper bound. -/
theorem exists_maximalWeakSolution_blowup_pos_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2}
    (hE0_nonneg : 0 ≤ modifiedEnergy p k kInf u₀ 0)
    (hE0_lt : posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0 < normEnergyFunctional hn u₀) :
    ∃ (Tstar : ℝ≥0∞) (u : ℝ → W1p0 volume Ω 2),
      IsMaximalWeakSolution Ω p k u₀ u Tstar ∧
      Tstar < ⊤ ∧ BlowsUpAt hn u Tstar.toReal ∧
      Tstar.toReal ≤
        8 * (pMin - 1) * posEnergyC1 n pMin * normEnergyFunctional hn u₀ /
          (pMin * (pMin - 2) ^ 2 *
            (normEnergyFunctional hn u₀ - posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0)) := by
  obtain ⟨Tstar, u, hmax⟩ := exists_maximalWeakSolution hn hΩ hp hk u₀
  exact ⟨Tstar, u, hmax,
    maximal_blowup_upper_bound_pos_energy hn hΩ hp hk hE0_nonneg hE0_lt hmax⟩

/-! ### Theorem 1.5: blow-up time lower bounds -/

/-- **Theorem 1.5** for maximal weak solutions, from every intermediate time
$t_0 \in [0, T^*)$: there exists $C^* > 0$ depending only on $(n, \Omega, p^-, p^+, k_\infty)$ such
that every maximal weak solution $u$ on $[0, T^*)$ with $T^* < \infty$ blows up at $T^*$ and
satisfies both the improper-integral lower bound and the algebraic lower bound for $L(u(t_0)) \ge 1$
at every $t_0 \in [0, T^*)$. -/
theorem maximal_blowup_lower_bound_of_mem_Ico {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (pMin pMax kInf : ℝ) :
    ∃ Cstar > 0,
      ∀ {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : ℝ → ℝ}
        {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞},
        IsAdmissibleExponent Ω p pMin pMax →
        IsAdmissibleCoeff k kInf →
        IsMaximalWeakSolution Ω p k u₀ u Tstar →
        Tstar < ⊤ →
        BlowsUpAt hn u Tstar.toReal ∧
        ∀ t₀ ∈ Ico 0 Tstar.toReal,
          (t₀ + (1 / Cstar) *
            (∫ s in Ioi (normEnergyFunctional hn (u t₀)),
              (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤ Tstar.toReal) ∧
          (1 ≤ normEnergyFunctional hn (u t₀) →
            t₀ + normEnergyFunctional hn (u t₀) ^ (1 - lowerBoundGamma pMax) /
              (2 * Cstar * (lowerBoundGamma pMax - 1)) ≤ Tstar.toReal) := by
  obtain ⟨Cstar, hCstar_pos, hlb⟩ := blowup_lower_bound_of_mem_Ico hn hΩ pMin pMax kInf
  refine ⟨Cstar, hCstar_pos, fun {p k u₀ u Tstar} hp hk hmax hfin ↦ ?_⟩
  have hblow : BlowsUpAt hn u Tstar.toReal :=
    maximalWeakSolution_blowsUp_of_lt_top hn hΩ hp hk hmax hfin
  obtain ⟨ũ, u_t, hũ_eq, hũ⟩ := weakSolutionIco_exists_c1_on_Ico hn hΩ hp hk hmax.1 hfin
  have hblow_ũ : BlowsUpAt hn ũ Tstar.toReal := by
    refine ⟨hblow.1, ?_⟩
    rw [← hblow.2]
    refine Filter.limsup_congr ?_
    have hmem : Ioo 0 Tstar.toReal ∈ nhdsWithin Tstar.toReal (Iio Tstar.toReal) :=
      mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hblow.1, fun s hs ↦ ⟨hs.1, hs.2⟩⟩
    filter_upwards [hmem] with t ht
    rw [hũ_eq ⟨ht.1.le, ht.2⟩]
  refine ⟨hblow, fun t₀ ht₀ ↦ ?_⟩
  have h_res := hlb hp hk hũ hblow_ũ t₀ ht₀
  rwa [hũ_eq ht₀] at h_res

/-- **Theorem 1.5** for maximal weak solutions at initial time $t_0 = 0$:
there exists $C^* > 0$ depending only on $(n, \Omega, p^-, p^+, k_\infty)$ such that every maximal
weak solution $u$ on $[0, T^*)$ with $T^* < \infty$ blows up at $T^*$ and satisfies
$$\frac{1}{C^*} \int_{L(u_0)}^\infty \frac{ds}{s^{\gamma^-} + s^{\gamma^+}} \le T^*,$$
and if $L(u_0) \ge 1$,
$$\frac{L(u_0)^{1 - \gamma^+}}{2 C^* (\gamma^+ - 1)} \le T^*.$$ -/
theorem maximal_blowup_lower_bound {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (pMin pMax kInf : ℝ) :
    ∃ Cstar > 0,
      ∀ {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {k : ℝ → ℝ}
        {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞},
        IsAdmissibleExponent Ω p pMin pMax →
        IsAdmissibleCoeff k kInf →
        IsMaximalWeakSolution Ω p k u₀ u Tstar →
        Tstar < ⊤ →
        BlowsUpAt hn u Tstar.toReal ∧
        ((1 / Cstar) *
          (∫ s in Ioi (normEnergyFunctional hn u₀),
            (s ^ lowerBoundGamma pMin + s ^ lowerBoundGamma pMax)⁻¹) ≤ Tstar.toReal) ∧
        (1 ≤ normEnergyFunctional hn u₀ →
          normEnergyFunctional hn u₀ ^ (1 - lowerBoundGamma pMax) /
            (2 * Cstar * (lowerBoundGamma pMax - 1)) ≤ Tstar.toReal) := by
  obtain ⟨Cstar, hCstar_pos, hall⟩ :=
    maximal_blowup_lower_bound_of_mem_Ico hn hΩ pMin pMax kInf
  refine ⟨Cstar, hCstar_pos, fun {p k u₀ u Tstar} hp hk hmax hfin ↦ ?_⟩
  obtain ⟨hblow, hIco⟩ := hall hp hk hmax hfin
  have hT_pos : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.1.1.ne' hfin.ne
  have hhalf_pos : 0 < Tstar.toReal / 2 := half_pos hT_pos
  have hhalf_lt : ENNReal.ofReal (Tstar.toReal / 2) < Tstar :=
    lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr (half_lt_self hT_pos))
      (ENNReal.ofReal_toReal hfin.ne)
  obtain ⟨_, huT⟩ := hmax.1.2 (Tstar.toReal / 2) hhalf_pos hhalf_lt
  have hu0 : u 0 = u₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      huT.2.2.2.1 0 ⟨le_rfl, hhalf_pos.le⟩
  have h0 := hIco 0 ⟨le_rfl, hT_pos⟩
  simp only [zero_add, hu0] at h0
  exact ⟨hblow, h0⟩

/-! ### Global-solution vs. finite-time blow-up dichotomy (Definition 1.2) -/

/-- Any non-global maximal weak solution (`¬ IsGlobalSolution Tstar`) blows up in finite time
$T^* \in (0, \infty)$ (Definition 1.2 & Proposition 2.3). -/
theorem blowsUpAt_of_not_isGlobalSolution {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar)
    (hnot : ¬ IsGlobalSolution Tstar) :
    BlowsUpAt hn u Tstar.toReal :=
  maximalWeakSolution_blowsUp_of_lt_top hn hΩ hp hk hmax
    (lt_top_iff_ne_top.mpr fun htop ↦ hnot (isGlobalSolution_def Tstar ▸ htop))

/-- Under $E(u_0, 0) < 0$, no maximal weak solution is global (Theorem 1.3 & Definition 1.2). -/
theorem not_isGlobalSolution_of_neg_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hE0 : modifiedEnergy p k kInf u₀ 0 < 0)
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar) :
    ¬ IsGlobalSolution Tstar := by
  have hfin := (maximal_blowup_upper_bound_neg_energy hn hΩ hp hk hE0 hmax).1
  rw [isGlobalSolution_def]
  exact hfin.ne

/-- Under $0 \le C_1 E(u_0, 0) < L(0)$ (with $E(u_0, 0) \ge 0$), no maximal weak solution is
global (Theorem 1.4 & Definition 1.2). -/
theorem not_isGlobalSolution_of_pos_energy {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {p : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {pMin pMax : ℝ}
    (hp : IsAdmissibleExponent Ω p pMin pMax)
    {k : ℝ → ℝ} {kInf : ℝ} (hk : IsAdmissibleCoeff k kInf)
    {u₀ : W1p0 volume Ω 2} {u : ℝ → W1p0 volume Ω 2} {Tstar : ℝ≥0∞}
    (hE0_nonneg : 0 ≤ modifiedEnergy p k kInf u₀ 0)
    (hE0_lt : posEnergyC1 n pMin * modifiedEnergy p k kInf u₀ 0 < normEnergyFunctional hn u₀)
    (hmax : IsMaximalWeakSolution Ω p k u₀ u Tstar) :
    ¬ IsGlobalSolution Tstar := by
  have hfin := (maximal_blowup_upper_bound_pos_energy hn hΩ hp hk hE0_nonneg hE0_lt hmax).1
  rw [isGlobalSolution_def]
  exact hfin.ne

end Papers.arxiv_2506_04498
