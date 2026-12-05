module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, Humberto Rafeiro, "Integral
   Operators on Generalized Weighted Central Morrey Spaces over Local Fields",
   arXiv:2506.11494 (v1), https://arxiv.org/abs/2506.11494. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11494.LocalFieldHaar
public import Papers.arxiv_2506_11494.IntegralKernels
public import Papers.arxiv_2506_11494.CentralMorrey
public import Papers.arxiv_2506_11494.MorreyWeights
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Quantitative Boundedness of Hardy--Hilbert Operators on Local-Field Central Morrey Spaces

This module formalizes Sections 4 and 5 of Salman Ashraf and Humberto Rafeiro,
*"Integral Operators on Generalized Weighted Central Morrey Spaces over Local Fields"*
(`arXiv:2506.11494v1`):

1. **Radial reduction on $M_{r,\phi}(\omega_\alpha)$ (Section 4, Proposition 4.1)**:
   For $1 \le r < \infty$, the spherical average $\bar{f}$ is a contraction on
   $M_{r,\phi}(\omega_\alpha)$ (`centralMorreyNorm_sphericalAvg_le`), while
   $\lvert \mathscr{T}f \rvert \le \lvert \mathscr{T}\bar{f} \rvert$ everywhere
   (`abs_hardyHilbertOp_le_abs_hardyHilbertOp_sphericalAvg`,
   `eCentralMorreyNorm_hardyHilbertOp_le_sphericalAvg`) and $\mathscr{T}\bar{f} = \mathscr{T}f$
   whenever the defining integral converges, so the operator norm on $M_{r,\phi}(\omega_\alpha)$
   equals the norm on radial functions (`hardyHilbertOp_centralMorreyNorm_ratio_le_sphericalAvg`,
   `sSup_hardyHilbertOp_eCentralMorreyNorm_eq_radial`,
   `sSup_hardyHilbertOp_centralMorreyNorm_eq_radial`,
   `sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial`).
2. **Quantitative boundedness theorem (Section 5, Theorem 5.1, `\label{Main_Thm}`)**:
   For $1 \le r < \infty$, $\alpha \in \mathbb{R}$, $\phi \in \Phi_{r, q}^{\mathrm{sm}}$ with
   constants $C_\phi, C_{\mathrm{sm}} > 0$, and a degree-$-1$ homogeneous kernel $K_{\mathrm{ker}}$
   with $C_{r, q} < \infty$, the defining integral of $\mathscr{T}f(x)$ converges for every
   $x \ne 0$ (`integrableOn_hardyHilbert_of_memCentralMorrey`),
   $\mathscr{T}\bar{f} = \mathscr{T}f$ everywhere
   (`hardyHilbertOp_sphericalAvg_eq_of_summable`), and $\mathscr{T}$ is bounded on
   $M_{r,\phi}(\omega_\alpha)$ with
   $$\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}
     \le C_{\mathrm{sm}} C_\phi C_{r, q} \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}$$
   (`hardyHilbertOp_centralMorreyNorm_le`, `hardyHilbertOp_centralMorreyNorm_le_of_normalized`,
   `exists_hardyHilbertOp_centralMorreyNorm_le`).

## Main declarations

* `Papers.arxiv_2506_11494.eBallWeightedAvg_sphericalAvg_le`,
  `Papers.arxiv_2506_11494.eCentralMorreyNorm_sphericalAvg_le`,
  `Papers.arxiv_2506_11494.MemCentralMorrey.sphericalAvg`,
  `Papers.arxiv_2506_11494.centralMorreyNorm_sphericalAvg_le`: spherical-average contraction
  on $M_{r,\phi}(\omega_\alpha)$.
* `Papers.arxiv_2506_11494.hardyHilbertOp_eCentralMorreyNorm_sphericalAvg_eq`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_centralMorreyNorm_sphericalAvg_eq`,
  `Papers.arxiv_2506_11494.abs_hardyHilbertOp_le_abs_hardyHilbertOp_sphericalAvg`,
  `Papers.arxiv_2506_11494.eCentralMorreyNorm_hardyHilbertOp_le_sphericalAvg`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_centralMorreyNorm_ratio_le_sphericalAvg`,
  `Papers.arxiv_2506_11494.sSup_hardyHilbertOp_eCentralMorreyNorm_eq_radial`,
  `Papers.arxiv_2506_11494.sSup_hardyHilbertOp_centralMorreyNorm_eq_radial`,
  `Papers.arxiv_2506_11494.eq_zero_ae_of_eCentralMorreyNorm_eq_zero`,
  `Papers.arxiv_2506_11494.MemCentralMorrey.ae_eq_zero_of_norm_eq_zero`,
  `Papers.arxiv_2506_11494.sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial`: definite-norm
  a.e.-zero lemmas and radial operator-norm equivalences (Proposition 4.1).
* `Papers.arxiv_2506_11494.eHardyHilbertOp_lintegral_morrey_le`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_eCentralMorreyNorm_le`,
  `Papers.arxiv_2506_11494.integrableOn_hardyHilbert_ae_of_memCentralMorrey`,
  `Papers.arxiv_2506_11494.integrableOn_hardyHilbert_of_memCentralMorrey`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_sphericalAvg_eq_of_summable`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_memCentralMorrey`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_centralMorreyNorm_le`,
  `Papers.arxiv_2506_11494.hardyHilbertOp_centralMorreyNorm_le_of_normalized`,
  `Papers.arxiv_2506_11494.exists_hardyHilbertOp_centralMorreyNorm_le`:
  quantitative boundedness theorem (Theorem 5.1).
-/

public section

namespace Papers.arxiv_2506_11494

open MeasureTheory Set Filter Function ValuativeRel
open scoped ENNReal NNReal Pointwise Topology Papers.arxiv_2506_11494

section OperatorBounds

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma sigmaFinite_powerWeightMeasure_all (α : ℝ) :
    SigmaFinite (powerWeightMeasure K α) := by
  rw [powerWeightMeasure_def]
  refine ⟨⟨{ set := fun
               | 0 => ({0} : Set K)
               | n + 1 => TauCeti.valuationSphere K (Equiv.intEquivNat.symm n)
             set_mem := fun _ ↦ trivial
             finite := fun
               | 0 => by
                 rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr
                   (TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
                     (TauCeti.localAddHaar K) 0)]
                 simp
               | n + 1 => by
                 set m : ℤ := Equiv.intEquivNat.symm n
                 rw [withDensity_apply _ (measurableSet_valuationSphere m)]
                 have hbound : ∀ x ∈ TauCeti.valuationSphere K m,
                     ENNReal.ofReal (powerWeight K α x) ≤
                       ENNReal.ofReal (((Nat.card 𝓀[K] : ℝ) ^ (-m)) ^ α) := fun x hx ↦
                   ENNReal.ofReal_le_ofReal (by
                     rw [powerWeight_def,
                       mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hx])
                 refine (setLIntegral_mono' (measurableSet_valuationSphere m) hbound).trans_lt ?_
                 rw [setLIntegral_const]
                 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                   (isCompact_valuationSphere (K := K) m).measure_lt_top
             spanning := by
               ext x; simp only [mem_iUnion, mem_univ, iff_true]
               rcases eq_or_ne x 0 with rfl | hx
               · exact ⟨0, rfl⟩
               · obtain ⟨k, hk⟩ := exists_zpow_normalizedAbsoluteValue_of_ne_zero hx
                 refine ⟨Equiv.intEquivNat (-k) + 1, ?_⟩
                 dsimp only
                 rw [Equiv.symm_apply_apply, mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq,
                   neg_neg]
                 exact hk }⟩⟩

private lemma lintegral_valuationBall_withDensity_all (α : ℝ) (k : ℤ) {g : K → ℝ≥0∞}
    (hg : AEMeasurable g ((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k))) :
    ∫⁻ y in TauCeti.valuationBall K k,
      g y * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) =
    ∫⁻ y, g y ∂((powerWeightMeasure K α).restrict (TauCeti.valuationBall K k)) := by
  rw [powerWeightMeasure_def, restrict_withDensity (measurableSet_valuationBall k),
    lintegral_withDensity_eq_lintegral_mul₀
      (μ := (TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k))
      ((measurable_powerWeight α).ennreal_ofReal.aemeasurable.restrict) hg]
  congr 1; ext y; simp only [Pi.mul_apply, mul_comm]

private lemma tsum_int_eq_split (f : ℤ → ℝ≥0∞) :
    ∑' l : ℤ, f l = (∑' m : ℕ, f (-(m : ℤ))) + ∑' m : ℕ, f ((m + 1 : ℕ) : ℤ) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := fun | Sum.inl m => -(m : ℤ) | Sum.inr m => ((m + 1 : ℕ) : ℤ)
      invFun := fun l ↦ if l ≤ 0 then Sum.inl (-l).toNat else Sum.inr (l - 1).toNat
      left_inv := fun | Sum.inl m => by simp [show (-(m : ℤ)) ≤ 0 by omega] | Sum.inr m => by simp
      right_inv := fun l ↦ by by_cases hl : l ≤ 0 <;> simp only [hl, ↓reduceIte] <;> omega }
  rw [← e.tsum_eq f, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]; rfl

private lemma localAddHaar_valuationSphere_eq_ofReal (l : ℤ) :
    TauCeti.localAddHaar K (TauCeti.valuationSphere K l) =
      ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (-l)) := by
  rw [mul_comm, ← localAddHaar_real_valuationSphere, Measure.real,
    ENNReal.ofReal_toReal (isCompact_valuationSphere (K := K) l).measure_lt_top.ne]

private lemma localAddHaar_valuationBall_ne_zero (k : ℤ) :
    TauCeti.localAddHaar K (TauCeti.valuationBall K k) ≠ 0 :=
  ((isOpen_valuationBall k).measure_pos (TauCeti.localAddHaar K)
    ⟨0, TauCeti.zero_mem_valuationBall k⟩).ne'

private lemma ae_ne_zero : ∀ᵐ x ∂(TauCeti.localAddHaar K), x ≠ 0 := by
  rw [ae_iff, show {a : K | ¬ a ≠ 0} = {0} by ext; simp]
  exact TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) 0

/-! ### 1. Radial Reduction on $M_{r,\phi}(\omega_\alpha)$ (Section 4, Proposition 4.1) -/

/-- Ball-wise $L^r(\omega_\alpha)$ contraction of the spherical average $\bar{f}$ for
$1 \le r < \infty$. -/
theorem eBallWeightedAvg_sphericalAvg_le {r : ℝ} (hr : 1 ≤ r) (α : ℝ) {f : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) (k : ℤ) :
    eBallWeightedAvg K r α (sphericalAvg K f) k ≤ eBallWeightedAvg K r α f k := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real
  have h1_pos : (0 : ℝ) < 1 - (Nat.card 𝓀[K] : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq1)
  have : SigmaFinite (powerWeightMeasure K α) := sigmaFinite_powerWeightMeasure_all α
  set μ_w : Measure K := (powerWeightMeasure K α).restrict (TauCeti.valuationBall K k)
  have : SFinite μ_w := by dsimp only [μ_w]; infer_instance
  set ν_s : Measure K := (TauCeti.localAddHaar K).restrict (TauCeti.valuationSphere K 0)
  have : IsFiniteMeasure ν_s :=
    ⟨by dsimp only [ν_s]; rw [Measure.restrict_apply_univ]
        exact (isCompact_valuationSphere (K := K) 0).measure_lt_top⟩
  let g : K → ℝ := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[TauCeti.localAddHaar K] g := hf.ae_eq_mk
  have hpt : ∀ x : K, x ≠ 0 → ‖sphericalAvg K f x‖ₑ ≤
      ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹) * ∫⁻ u, ‖g (u * x)‖ₑ ∂ν_s := by
    intro x hx
    rw [sphericalAvg_eq_setIntegral_valuationSphere_zero f x,
      Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr h1_pos.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr h1_pos.le), ← Real.eNorm_eq_ofReal_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    dsimp only [ν_s]
    have hfg_mul : (fun u : K ↦ f (u * x)) =ᵐ[TauCeti.localAddHaar K] fun u : K ↦ g (u * x) := by
      have h := (quasiMeasurePreserving_mulLeft_localAddHaar hx).ae_eq_comp hfg
      simpa only [Function.comp_def, mul_comm x] using h
    exact lintegral_congr_ae
      (ae_restrict_of_ae (hfg_mul.mono fun u (hu : f (u * x) = g (u * x)) ↦ by dsimp; rw [hu]))
  have hmeas_prod : AEMeasurable (uncurry fun (x u : K) ↦ ‖g (u * x)‖ₑ) (μ_w.prod ν_s) :=
    (hg_meas.comp (continuous_snd.mul continuous_fst).measurable).eNorm.aemeasurable
  have hmink : (∫⁻ x, (∫⁻ u, ‖g (u * x)‖ₑ ∂ν_s) ^ r ∂μ_w) ^ (1 / r) ≤
      ∫⁻ u, (∫⁻ x, ‖g (u * x)‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂ν_s :=
    TauCeti.lintegral_Lp_lintegral_le hmeas_prod hr
  have havg_g : eBallWeightedAvg K r α g k = eBallWeightedAvg K r α f k := by
    rw [eBallWeightedAvg_def, eBallWeightedAvg_def]; congr 2
    exact lintegral_congr_ae (ae_restrict_of_ae (hfg.mono fun y hy ↦ by dsimp; rw [hy]))
  have hshell_const : ∫⁻ u, (∫⁻ x, ‖g (u * x)‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂ν_s =
      ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (∫⁻ y, ‖g y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
    have hcongr : ∀ u ∈ TauCeti.valuationSphere K 0,
        (∫⁻ x, ‖g (u * x)‖ₑ ^ r ∂μ_w) ^ (1 / r) = (∫⁻ y, ‖g y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
      intro u hu
      have hdil := eBallWeightedAvg_dilationOp_of_mem_valuationSphere
        (K := K) (r := r) hr0 α hu g k
      have hu_val : (TauCeti.normalizedAbsoluteValue K u : ℝ) = 1 := by
        simpa using mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hu
      rw [hu_val, Real.one_rpow, ENNReal.ofReal_one, one_mul, add_zero,
        eBallWeightedAvg_def, eBallWeightedAvg_def] at hdil
      simp only [dilationOp_def] at hdil
      rw [lintegral_valuationBall_withDensity_all α k (g := fun y ↦ ‖g y‖ₑ ^ r)
          (hg_meas.eNorm.pow_const r).aemeasurable.restrict,
        lintegral_valuationBall_withDensity_all α k (g := fun y ↦ ‖g (u * y)‖ₑ ^ r)
          ((hg_meas.comp (continuous_const_mul u).measurable).eNorm.pow_const r
            ).aemeasurable.restrict,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le)] at hdil
      dsimp only [μ_w]
      exact (ENNReal.mul_right_inj
        (ENNReal.rpow_pos
          (ENNReal.inv_pos.mpr (isCompact_valuationBall (K := K) k).measure_lt_top.ne)
          (ENNReal.inv_ne_top.mpr (localAddHaar_valuationBall_ne_zero k))).ne'
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr0.le)
          (ENNReal.inv_ne_top.mpr (localAddHaar_valuationBall_ne_zero k)))).mp hdil
    dsimp only [ν_s]
    rw [setLIntegral_congr_fun (measurableSet_valuationSphere 0) hcongr,
      setLIntegral_const, localAddHaar_valuationSphere_eq_ofReal 0, neg_zero, zpow_zero, mul_one,
      mul_comm]
  have hae0 : ∀ᵐ x ∂μ_w, x ≠ 0 := by
    rw [ae_iff, show {a : K | ¬ a ≠ 0} = {0} by ext; simp]
    dsimp only [μ_w]
    rw [Measure.restrict_apply (measurableSet_singleton 0),
      singleton_inter_of_mem (TauCeti.zero_mem_valuationBall k), powerWeightMeasure_def,
      withDensity_apply _ (measurableSet_singleton 0)]
    simp [TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField
      (TauCeti.localAddHaar K) 0]
  rw [← havg_g, eBallWeightedAvg_def, eBallWeightedAvg_def,
    lintegral_valuationBall_withDensity_all α k
      ((measurable_sphericalAvg f).eNorm.pow_const r).aemeasurable.restrict,
    lintegral_valuationBall_withDensity_all α k (hg_meas.eNorm.pow_const r).aemeasurable.restrict,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (∫⁻ x, ‖sphericalAvg K f x‖ₑ ^ r ∂μ_w) ^ (1 / r)
      ≤ (∫⁻ x, (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹) *
            ∫⁻ u, ‖g (u * x)‖ₑ ∂ν_s) ^ r ∂μ_w) ^ (1 / r) :=
          ENNReal.rpow_le_rpow
            (lintegral_mono_ae (hae0.mono fun x hx ↦ ENNReal.rpow_le_rpow (hpt x hx) hr0.le))
            (one_div_nonneg.mpr hr0.le)
    _ = ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹) *
          (∫⁻ x, (∫⁻ u, ‖g (u * x)‖ₑ ∂ν_s) ^ r ∂μ_w) ^ (1 / r) := by
          have hpull : (fun x ↦ (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹) *
                ∫⁻ u, ‖g (u * x)‖ₑ ∂ν_s) ^ r) =
              fun x ↦ ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹) ^ r *
                (∫⁻ u, ‖g (u * x)‖ₑ ∂ν_s) ^ r := by
            ext x; rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
          rw [hpull, lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
            ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹)⁻¹) *
          (ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            (∫⁻ y, ‖g y‖ₑ ^ r ∂μ_w) ^ (1 / r)) :=
          mul_le_mul_of_nonneg_left (hmink.trans_eq hshell_const) (by positivity)
    _ = (∫⁻ y, ‖g y‖ₑ ^ r ∂μ_w) ^ (1 / r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1_pos.le),
            inv_mul_cancel₀ h1_pos.ne', ENNReal.ofReal_one, one_mul]

/-- The spherical average $\bar{f}$ is a contraction in `eCentralMorreyNorm` for
$1 \le r < \infty$. -/
theorem eCentralMorreyNorm_sphericalAvg_le {r : ℝ} (hr : 1 ≤ r) (φ : ℤ → ℝ) (α : ℝ)
    {f : K → ℝ} (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) :
    eCentralMorreyNorm K r φ α (sphericalAvg K f) ≤ eCentralMorreyNorm K r φ α f := by
  rw [eCentralMorreyNorm_def, eCentralMorreyNorm_def]
  refine iSup_le fun k ↦ ?_
  exact (mul_le_mul_of_nonneg_left (eBallWeightedAvg_sphericalAvg_le hr α hf k)
    (by positivity)).trans
      (le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) k)

/-- Membership in $M_{r,\phi}(\omega_\alpha)$ is preserved by spherical averaging $\bar{f}$ for
$1 \le r < \infty$. -/
theorem MemCentralMorrey.sphericalAvg {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) :
    MemCentralMorrey K r φ α (sphericalAvg K f) :=
  ⟨aestronglyMeasurable_sphericalAvg f,
    (eCentralMorreyNorm_sphericalAvg_le hr φ α hf.1).trans_lt hf.2⟩

/-- Contraction inequality $\lVert \bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)} \le
\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}$ for $1 \le r < \infty$ (Section 4, line 494). -/
theorem centralMorreyNorm_sphericalAvg_le {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ} {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α (sphericalAvg K f) ≤ centralMorreyNorm K r φ α f := by
  rw [centralMorreyNorm_def, centralMorreyNorm_def]
  exact ENNReal.toReal_mono hf.2.ne (eCentralMorreyNorm_sphericalAvg_le hr φ α hf.1)

/-- Invariance of `eCentralMorreyNorm` of $\mathscr{T}f$ under spherical averaging:
$\lVert \mathscr{T}\bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}} =
\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}}$ (from \eqref{samegandf}). -/
theorem hardyHilbertOp_eCentralMorreyNorm_sphericalAvg_eq {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    (hint : ∀ x : K, x ≠ 0 → IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t) ({0}ᶜ : Set K) (TauCeti.localAddHaar K)) :
    eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) =
      eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) := by
  refine eCentralMorreyNorm_congr_ae r φ α ?_
  filter_upwards [ae_ne_zero] with x hx
  exact hardyHilbertOp_sphericalAvg_eq hK hf_loc hx (hint x hx)

/-- Invariance of `centralMorreyNorm` of $\mathscr{T}f$ under spherical averaging:
$\lVert \mathscr{T}\bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)} =
\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}$. -/
theorem hardyHilbertOp_centralMorreyNorm_sphericalAvg_eq {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) (r : ℝ) (φ : ℤ → ℝ) (α : ℝ) {f : K → ℝ}
    (hf_loc : ∀ k : ℤ, IntegrableOn f (TauCeti.valuationSphere K k) (TauCeti.localAddHaar K))
    (hint : ∀ x : K, x ≠ 0 → IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t) ({0}ᶜ : Set K) (TauCeti.localAddHaar K)) :
    centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) =
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) := by
  rw [centralMorreyNorm_def, centralMorreyNorm_def,
    hardyHilbertOp_eCentralMorreyNorm_sphericalAvg_eq hK r φ α hf_loc hint]

/-- Pointwise domination $\lvert \mathscr{T}f(x) \rvert \le \lvert \mathscr{T}\bar{f}(x) \rvert$
for every $f \in M_{r,\phi}(\omega_\alpha)$ with $1 \le r < \infty$ and $\phi > 0$. -/
theorem abs_hardyHilbertOp_le_abs_hardyHilbertOp_sphericalAvg {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) {α : ℝ} {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) (x : K) :
    |hardyHilbertOp K K_ker f x| ≤ |hardyHilbertOp K K_ker (sphericalAvg K f) x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · by_cases hint : IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t)
        ({0}ᶜ : Set K) (TauCeti.localAddHaar K)
    · rw [hardyHilbertOp_sphericalAvg_eq hK
        (fun k ↦ hf.integrableOn_valuationSphere hr (hφ k)) hx hint]
    · rw [hardyHilbertOp_of_ne_zero _ _ hx, integral_undef hint, abs_zero]
      exact abs_nonneg _

/-- Extended-nonnegative Morrey bound
$\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}} \le
\lVert \mathscr{T}\bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}}$
for every $f \in M_{r,\phi}(\omega_\alpha)$ with $1 \le r < \infty$ and $\phi > 0$. -/
theorem eCentralMorreyNorm_hardyHilbertOp_le_sphericalAvg {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) {α : ℝ} {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
      eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) :=
  eCentralMorreyNorm_mono (zero_lt_one.trans_le hr) φ α
    (ae_of_all _ (abs_hardyHilbertOp_le_abs_hardyHilbertOp_sphericalAvg hK hr hφ hf))

/-- Exact norm-ratio inequality of Section 4 (line 498):
$\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)} /
\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)} \le
\lVert \mathscr{T}\bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)} /
\lVert \bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)}$ for every $f \in M_{r,\phi}(\omega_\alpha)$
with $\mathscr{T}\bar{f} \in M_{r,\phi}(\omega_\alpha)$ and
$\lVert \bar{f} \rVert_{M_{r,\phi}(\omega_\alpha)} > 0$. -/
theorem hardyHilbertOp_centralMorreyNorm_ratio_le_sphericalAvg {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f)
    (hTf_avg : MemCentralMorrey K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)))
    (havg_pos : 0 < centralMorreyNorm K r φ α (sphericalAvg K f)) :
    centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) /
        centralMorreyNorm K r φ α f ≤
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) /
        centralMorreyNorm K r φ α (sphericalAvg K f) := by
  have hTf_le : centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) := by
    rw [centralMorreyNorm_def, centralMorreyNorm_def]
    exact ENNReal.toReal_mono hTf_avg.2.ne
      (eCentralMorreyNorm_hardyHilbertOp_le_sphericalAvg hK hr hφ hf)
  calc centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) / centralMorreyNorm K r φ α f
      ≤ centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) /
          centralMorreyNorm K r φ α f :=
        div_le_div_of_nonneg_right hTf_le (centralMorreyNorm_nonneg r φ α f)
    _ ≤ centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) /
          centralMorreyNorm K r φ α (sphericalAvg K f) :=
        div_le_div_of_nonneg_left (centralMorreyNorm_nonneg r φ α _) havg_pos
          (centralMorreyNorm_sphericalAvg_le hr hf)

/-- Operator-norm equivalence to the radial subspace in `ℝ≥0∞` (Section 4, Proposition 4.1):
for $1 \le r < \infty$ and $\phi > 0$, the `eCentralMorreyNorm` operator norm of $\mathscr{T}$
on $M_{r,\phi}(\omega_\alpha)$ equals its supremum restricted to radial functions
(`IsRadial K f`). Outside the integrable/summable regime, this statement applies to the totalized
Bochner operator `hardyHilbertOp` relying on `MeasureTheory.integral_undef = 0`; in the summable
regime (`SummableKernelSeries`), the `*_of_summable` variants in `Applications.lean` prove
unconditional everywhere integrability. -/
theorem sSup_hardyHilbertOp_eCentralMorreyNorm_eq_radial {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) (α : ℝ) :
    sSup {c : ℝ≥0∞ | ∃ f : K → ℝ,
      MemCentralMorrey K r φ α f ∧
      eCentralMorreyNorm K r φ α f ≤ 1 ∧
      c = eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} =
    sSup {c : ℝ≥0∞ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      eCentralMorreyNorm K r φ α f ≤ 1 ∧
      c = eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨f, hf, hnorm, rfl⟩
    exact (eCentralMorreyNorm_hardyHilbertOp_le_sphericalAvg hK hr hφ hf).trans
      (le_sSup ⟨sphericalAvg K f, isRadial_sphericalAvg f, hf.sphericalAvg hr,
        (eCentralMorreyNorm_sphericalAvg_le hr φ α hf.1).trans hnorm, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨f, _, hf, hnorm, rfl⟩
    exact le_sSup ⟨f, hf, hnorm, rfl⟩

/-- Real-valued operator-norm equivalence to the radial subspace (Section 4, Proposition 4.1)
whenever $\mathscr{T}$ maps radial functions in $M_{r,\phi}(\omega_\alpha)$ into
$M_{r,\phi}(\omega_\alpha)$ and the radial operator-norm set is bounded above. Outside the
integrable/summable regime, this statement applies to the totalized Bochner operator
`hardyHilbertOp` relying on `MeasureTheory.integral_undef = 0`; in the summable regime
(`SummableKernelSeries`), `sSup_hardyHilbertOp_centralMorreyNorm_eq_radial_of_summable` and
`sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial_of_summable` in `Applications.lean` prove
unconditional everywhere integrability. -/
theorem sSup_hardyHilbertOp_centralMorreyNorm_eq_radial {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) (α : ℝ)
    (hT_rad : ∀ f : K → ℝ, IsRadial K f → MemCentralMorrey K r φ α f →
      MemCentralMorrey K r φ α (hardyHilbertOp K K_ker f))
    (hbdd : BddAbove {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)}) :
    sSup {c : ℝ | ∃ f : K → ℝ,
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} =
    sSup {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hne_rad : {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)}.Nonempty := by
    have hT0 : hardyHilbertOp K K_ker (0 : K → ℝ) = 0 := by ext x; simp [hardyHilbertOp_def]
    refine ⟨0, 0, IsRadial.const 0, memCentralMorrey_zero hr0 φ α, by simp [hr0], ?_⟩
    rw [hT0, centralMorreyNorm_zero hr0]
  have hne_all : {c : ℝ | ∃ f : K → ℝ,
      MemCentralMorrey K r φ α f ∧
      centralMorreyNorm K r φ α f ≤ 1 ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)}.Nonempty :=
    hne_rad.imp fun _ ⟨f, _, hf, hnorm, hc⟩ ↦ ⟨f, hf, hnorm, hc⟩
  have hle_avg : ∀ {f : K → ℝ}, MemCentralMorrey K r φ α f →
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
        centralMorreyNorm K r φ α (hardyHilbertOp K K_ker (sphericalAvg K f)) := by
    intro f hf
    have hT_avg := hT_rad (sphericalAvg K f) (isRadial_sphericalAvg f) (hf.sphericalAvg hr)
    rw [centralMorreyNorm_def, centralMorreyNorm_def]
    exact ENNReal.toReal_mono hT_avg.2.ne
      (eCentralMorreyNorm_hardyHilbertOp_le_sphericalAvg hK hr hφ hf)
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_all ?_
    rintro _ ⟨f, hf, hnorm, rfl⟩
    exact (hle_avg hf).trans (le_csSup hbdd ⟨sphericalAvg K f, isRadial_sphericalAvg f,
      hf.sphericalAvg hr, (centralMorreyNorm_sphericalAvg_le hr hf).trans hnorm, rfl⟩)
  · refine csSup_le hne_rad ?_
    rintro _ ⟨f, _, hf, hnorm, rfl⟩
    have hbdd_all : BddAbove {c : ℝ | ∃ f : K → ℝ,
        MemCentralMorrey K r φ α f ∧
        centralMorreyNorm K r φ α f ≤ 1 ∧
        c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f)} := by
      obtain ⟨B, hB⟩ := hbdd
      refine ⟨B, ?_⟩
      rintro _ ⟨g, hg, hg_norm, rfl⟩
      exact (hle_avg hg).trans (hB ⟨sphericalAvg K g, isRadial_sphericalAvg g,
        hg.sphericalAvg hr, (centralMorreyNorm_sphericalAvg_le hr hg).trans hg_norm, rfl⟩)
    exact le_csSup hbdd_all ⟨f, hf, hnorm, rfl⟩

/-- Definiteness of `eCentralMorreyNorm`: for $r > 0$, $\phi > 0$, and $\alpha \in \mathbb{R}$,
any a.e. strongly measurable function $f : K \to \mathbb{R}$ with
$\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}} = 0$ vanishes almost everywhere
with respect to $\mu_K$. -/
theorem eq_zero_ae_of_eCentralMorreyNorm_eq_zero {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) (α : ℝ) {f : K → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K))
    (h0 : eCentralMorreyNorm K r φ α f = 0) :
    f =ᵐ[TauCeti.localAddHaar K] 0 := by
  have hball_ae : ∀ k : ℤ,
      ∀ᵐ y ∂(TauCeti.localAddHaar K), y ∈ TauCeti.valuationBall K k → f y = 0 := by
    intro k
    rw [← ae_restrict_iff' (measurableSet_valuationBall k)]
    have hterm0 : ENNReal.ofReal (φ k) * eBallWeightedAvg K r α f k = 0 := by
      rw [eCentralMorreyNorm_def] at h0
      exact nonpos_iff_eq_zero.mp
        ((le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α f j) k).trans_eq h0)
    have havg0 : eBallWeightedAvg K r α f k = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (ENNReal.ofReal_pos.mpr (hφ k)).ne'
    rw [eBallWeightedAvg_def, ENNReal.rpow_eq_zero_iff] at havg0
    have hprod0 : (TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
        ∫⁻ y in TauCeti.valuationBall K k,
          ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) = 0 := by
      rcases havg0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_lt.mpr (one_div_pos.mpr hr).le)
    have hlint0 : ∫⁻ y in TauCeti.valuationBall K k,
        ‖f y‖ₑ ^ r * ENNReal.ofReal (powerWeight K α y) ∂(TauCeti.localAddHaar K) = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left
        (ENNReal.inv_ne_zero.mpr (isCompact_valuationBall (K := K) k).measure_lt_top.ne)
    have hae_prod := (lintegral_eq_zero_iff'
      (((hf.eNorm.pow_const r).mul
        (measurable_powerWeight α).ennreal_ofReal.aemeasurable).restrict)).mp hlint0
    filter_upwards [hae_prod, ae_restrict_of_ae (ae_ne_zero (K := K))] with y hy hy0
    have hw_ne : ENNReal.ofReal (powerWeight K α y) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (powerWeight_pos_of_ne_zero α hy0)).ne'
    have hrpow0 : ‖f y‖ₑ ^ r = 0 := (mul_eq_zero.mp hy).resolve_right hw_ne
    rw [ENNReal.rpow_eq_zero_iff] at hrpow0
    rcases hrpow0 with ⟨hfy0, _⟩ | ⟨_, hneg⟩
    · exact eNorm_eq_zero.mp hfy0
    · exact absurd hneg (not_lt.mpr hr.le)
  rw [Filter.EventuallyEq, ae_iff]
  change (TauCeti.localAddHaar K) {y : K | ¬ f y = 0} = 0
  rw [← inter_univ {y : K | ¬ f y = 0}, ← iUnion_valuationBall_neg_nat_eq_univ, inter_iUnion]
  refine measure_iUnion_null fun n ↦ ?_
  have h := hball_ae (-(n : ℤ))
  rw [ae_iff] at h
  simpa only [Set.compl_ofPred, Set.ofPred_and, Set.ofPred_mem_eq, Set.inter_comm,
    Classical.not_imp] using h

/-- Definiteness of `centralMorreyNorm` on $M_{r,\phi}(\omega_\alpha)$: for $r > 0$, $\phi > 0$,
and $\alpha \in \mathbb{R}$, any $f \in M_{r,\phi}(\omega_\alpha)$ with
$\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)} = 0$ vanishes almost everywhere with respect to
$\mu_K$. -/
theorem MemCentralMorrey.ae_eq_zero_of_norm_eq_zero {r : ℝ} (hr : 0 < r) {φ : ℤ → ℝ}
    (hφ : ∀ k : ℤ, 0 < φ k) {α : ℝ} {f : K → ℝ}
    (hf : MemCentralMorrey K r φ α f) (h0 : centralMorreyNorm K r φ α f = 0) :
    f =ᵐ[TauCeti.localAddHaar K] 0 := by
  refine eq_zero_ae_of_eCentralMorreyNorm_eq_zero hr hφ α hf.1 ?_
  rw [← ofReal_centralMorreyNorm hf.2, h0, ENNReal.ofReal_zero]

/-- Quotient-supremum radial norm equivalence (Section 4, Proposition 4.1):
for $1 \le r < \infty$, $\alpha > 0$, and $\phi \in \Phi_{r, q}$, whenever $\mathscr{T}$ maps
radial functions in $M_{r,\phi}(\omega_\alpha)$ into $M_{r,\phi}(\omega_\alpha)$ and the
radial operator-norm quotient set is bounded above,
$$\sup_{0 \ne f \in M_{r,\phi}(\omega_\alpha)}
    \frac{\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}}
         {\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}}
  = \sup_{\substack{0 \ne f \in M_{r,\phi}(\omega_\alpha) \\ f\text{ radial}}}
    \frac{\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}}
         {\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}}.$$ -/
theorem sSup_hardyHilbertOp_centralMorreyNorm_div_eq_radial {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {φ : ℤ → ℝ} (hφ : IsMorreyWeightClass r (Nat.card 𝓀[K]) φ)
    (hT_rad : ∀ f : K → ℝ, IsRadial K f → MemCentralMorrey K r φ α f →
      MemCentralMorrey K r φ α (hardyHilbertOp K K_ker f))
    (hbdd : BddAbove {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      0 < centralMorreyNorm K r φ α f ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) /
        centralMorreyNorm K r φ α f}) :
    sSup {c : ℝ | ∃ f : K → ℝ,
      MemCentralMorrey K r φ α f ∧
      0 < centralMorreyNorm K r φ α f ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) /
        centralMorreyNorm K r φ α f} =
    sSup {c : ℝ | ∃ f : K → ℝ,
      IsRadial K f ∧
      MemCentralMorrey K r φ α f ∧
      0 < centralMorreyNorm K r φ α f ∧
      c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) /
        centralMorreyNorm K r φ α f} := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let f₀ : K → ℝ := (TauCeti.valuationBall K 0).indicator (fun _ ↦ (1 : ℝ))
  have hf₀_rad : IsRadial K f₀ := by
    intro x y hxy
    have hiff : x ∈ TauCeti.valuationBall K 0 ↔ y ∈ TauCeti.valuationBall K 0 := by
      rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le,
        TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, hxy]
    by_cases hx : x ∈ TauCeti.valuationBall K 0
    · dsimp only [f₀]
      rw [indicator_of_mem hx, indicator_of_mem (hiff.mp hx)]
    · dsimp only [f₀]
      rw [indicator_of_notMem hx, indicator_of_notMem (mt hiff.mpr hx)]
  have hf₀_mem : MemCentralMorrey K r φ α f₀ :=
    memCentralMorrey_indicator_valuationBall hr hα hφ 0
  have hf₀_pos : 0 < centralMorreyNorm K r φ α f₀ := by
    have hterm := ball_term_le_centralMorreyNorm hr0 hf₀_mem (hφ.pos 0)
    have hint_eq : ∫ y in TauCeti.valuationBall K 0, |f₀ y| ^ r * powerWeight K α y
        ∂(TauCeti.localAddHaar K) =
        weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K 0) := by
      rw [weightMeasureReal_def]
      refine setIntegral_congr_fun (measurableSet_valuationBall 0) fun y hy ↦ ?_
      dsimp only [f₀]
      rw [indicator_of_mem hy, abs_one, Real.one_rpow, one_mul]
    rw [hint_eq] at hterm
    have hω_pos : 0 < weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K 0) := by
      rw [weightMeasureReal_valuationBall_powerWeight hα 0]
      have hq1 : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real
      have hden : 0 < (Nat.card 𝓀[K] : ℝ) ^ (α + 1) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow hq1 (by linarith))
      exact div_pos (mul_pos (sub_pos.mpr hq1)
        (Real.rpow_pos_of_pos zero_lt_residueCard_real _)) hden
    have hterm_pos : 0 < φ 0 * (((TauCeti.localAddHaar K).real (TauCeti.valuationBall K 0))⁻¹ *
        weightMeasureReal K (powerWeight K α) (TauCeti.valuationBall K 0)) ^ (1 / r) :=
      mul_pos (hφ.pos 0) (Real.rpow_pos_of_pos
        (mul_pos (inv_pos.mpr (localAddHaar_real_valuationBall_pos (K := K) 0)) hω_pos) _)
    exact hterm_pos.trans_le hterm
  set S_all : Set ℝ := {c : ℝ | ∃ f : K → ℝ,
    MemCentralMorrey K r φ α f ∧
    0 < centralMorreyNorm K r φ α f ∧
    c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) / centralMorreyNorm K r φ α f}
  set S_rad : Set ℝ := {c : ℝ | ∃ f : K → ℝ,
    IsRadial K f ∧
    MemCentralMorrey K r φ α f ∧
    0 < centralMorreyNorm K r φ α f ∧
    c = centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) / centralMorreyNorm K r φ α f}
  let c₀ : ℝ :=
    centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f₀) / centralMorreyNorm K r φ α f₀
  have hc₀_nn : 0 ≤ c₀ := div_nonneg (centralMorreyNorm_nonneg _ _ _ _) hf₀_pos.le
  have hc₀_mem : c₀ ∈ S_rad := ⟨f₀, hf₀_rad, hf₀_mem, hf₀_pos, rfl⟩
  have hne_rad : S_rad.Nonempty := ⟨c₀, hc₀_mem⟩
  have hne_all : S_all.Nonempty := ⟨c₀, f₀, hf₀_mem, hf₀_pos, rfl⟩
  have hle_sSup_rad : ∀ {f : K → ℝ}, MemCentralMorrey K r φ α f →
      0 < centralMorreyNorm K r φ α f →
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) / centralMorreyNorm K r φ α f ≤
        sSup S_rad := by
    intro f hf _
    by_cases havg_pos : 0 < centralMorreyNorm K r φ α (sphericalAvg K f)
    · have hT_avg := hT_rad (sphericalAvg K f) (isRadial_sphericalAvg f) (hf.sphericalAvg hr)
      exact (hardyHilbertOp_centralMorreyNorm_ratio_le_sphericalAvg
          hK hr hφ.pos hf hT_avg havg_pos).trans
        (le_csSup hbdd ⟨sphericalAvg K f, isRadial_sphericalAvg f, hf.sphericalAvg hr,
          havg_pos, rfl⟩)
    · have havg0 : centralMorreyNorm K r φ α (sphericalAvg K f) = 0 :=
        le_antisymm (not_lt.mp havg_pos) (centralMorreyNorm_nonneg _ _ _ _)
      have hae0 : sphericalAvg K f =ᵐ[TauCeti.localAddHaar K] 0 :=
        (hf.sphericalAvg hr).ae_eq_zero_of_norm_eq_zero hr0 hφ.pos havg0
      have hT_avg0 : hardyHilbertOp K K_ker (sphericalAvg K f) = 0 := by
        rw [hardyHilbertOp_congr_ae K_ker hae0]
        ext x; simp [hardyHilbertOp_def]
      have hTf0 : hardyHilbertOp K K_ker f = 0 := by
        ext x
        have hle := abs_hardyHilbertOp_le_abs_hardyHilbertOp_sphericalAvg hK hr hφ.pos hf x
        rw [hT_avg0, Pi.zero_apply, abs_zero] at hle
        exact abs_nonpos_iff.mp hle
      rw [hTf0, centralMorreyNorm_zero hr0, zero_div]
      exact hc₀_nn.trans (le_csSup hbdd hc₀_mem)
  refine le_antisymm ?_ ?_
  · refine csSup_le hne_all ?_
    rintro _ ⟨f, hf, hf_pos, rfl⟩
    exact hle_sSup_rad hf hf_pos
  · have hbdd_all : BddAbove S_all := by
      refine ⟨sSup S_rad, ?_⟩
      rintro _ ⟨f, hf, hf_pos, rfl⟩
      exact hle_sSup_rad hf hf_pos
    refine csSup_le hne_rad ?_
    rintro _ ⟨f, _, hf, hf_pos, rfl⟩
    exact le_csSup hbdd_all ⟨f, hf, hf_pos, rfl⟩

/-! ### 2. Quantitative Boundedness Theorem (Section 5, Theorem 5.1 `\label{Main_Thm}`) -/

private lemma eHardyHilbertOp_ball_lintegral_le {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {g : K → ℝ} (hg_meas : Measurable g) (k : ℤ) :
    ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
      ∫⁻ x in TauCeti.valuationBall K k,
        (eHardyHilbertOp K K_ker g x) ^ r * ENNReal.ofReal (powerWeight K α x)
          ∂(TauCeti.localAddHaar K)) ^ (1 / r) ≤
      ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
        ∫⁻ τ in TauCeti.valuationSphere K l,
          eBallWeightedAvg K r α (dilationOp τ g) k ∂(TauCeti.localAddHaar K) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have : SigmaFinite (powerWeightMeasure K α) := sigmaFinite_powerWeightMeasure_all α
  set μ_w : Measure K := (powerWeightMeasure K α).restrict (TauCeti.valuationBall K k)
  have : SFinite μ_w := by dsimp only [μ_w]; infer_instance
  let eZ : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let a_n : ℕ → K → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
      ∫⁻ τ in TauCeti.valuationSphere K (eZ n), ‖g (τ * x)‖ₑ ∂(TauCeti.localAddHaar K)
  have ha_meas : ∀ n : ℕ, Measurable (a_n n) := fun n ↦
    Measurable.const_mul
      (hg_meas.comp (continuous_snd.mul continuous_fst).measurable).eNorm.lintegral_prod_right' _
  have hsum_meas : ∀ M : ℕ, Measurable (fun x : K ↦ ∑ n ∈ Finset.range M, a_n n x) :=
    fun M ↦ Finset.measurable_sum (Finset.range M) fun n _ ↦ ha_meas n
  have hshell_mink (l : ℤ) :
      (∫⁻ x, (∫⁻ τ in TauCeti.valuationSphere K l, ‖g (τ * x)‖ₑ ∂(TauCeti.localAddHaar K)) ^ r
        ∂μ_w) ^ (1 / r) ≤
      ∫⁻ τ in TauCeti.valuationSphere K l,
        (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K) := by
    set ν_l : Measure K := (TauCeti.localAddHaar K).restrict (TauCeti.valuationSphere K l)
    have : IsFiniteMeasure ν_l :=
      ⟨by
        dsimp only [ν_l]
        rw [Measure.restrict_apply_univ]
        exact (isCompact_valuationSphere (K := K) l).measure_lt_top⟩
    exact TauCeti.lintegral_Lp_lintegral_le
      (hg_meas.comp (continuous_snd.mul continuous_fst).measurable).eNorm.aemeasurable hr
  have hpartial : ∀ M : ℕ,
      (∫⁻ x, (∑ n ∈ Finset.range M, a_n n x) ^ r ∂μ_w) ^ (1 / r) ≤
        ∑ n ∈ Finset.range M,
          ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
            ∫⁻ τ in TauCeti.valuationSphere K (eZ n),
              (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos hr0,
        lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0), le_refl]
    | succ M ih =>
      have hstep := ENNReal.lintegral_Lp_add_le (μ := μ_w)
        (hsum_meas M).aemeasurable (ha_meas M).aemeasurable hr
      have htermM : (∫⁻ x, (a_n M x) ^ r ∂μ_w) ^ (1 / r) ≤
          ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ M))) *
            ∫⁻ τ in TauCeti.valuationSphere K (eZ M),
              (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K) := by
        have hcongr : (fun x ↦ (a_n M x) ^ r) =
            fun x ↦ ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ M))) ^ r *
              (∫⁻ τ in TauCeti.valuationSphere K (eZ M),
                ‖g (τ * x)‖ₑ ∂(TauCeti.localAddHaar K)) ^ r := by
          ext x; dsimp only [a_n]; rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
        rw [hcongr, lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
        exact mul_le_mul_of_nonneg_left (hshell_mink (eZ M)) (by positivity)
      have hlhs_congr : (fun x : K ↦ (∑ n ∈ Finset.range (M + 1), a_n n x) ^ r) =
          fun x : K ↦ (((fun z : K ↦ ∑ n ∈ Finset.range M, a_n n z) + a_n M) x) ^ r := by
        ext x; simp [Finset.sum_range_succ]
      rw [hlhs_congr, Finset.sum_range_succ]
      exact hstep.trans (add_le_add ih htermM)
  have hmon_sum : ∀ x : K, Monotone fun M : ℕ ↦ (∑ n ∈ Finset.range M, a_n n x) ^ r :=
    fun x _ _ hM ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hM)) hr0.le
  have hlim_sum : (⨆ M : ℕ, fun x : K ↦ (∑ n ∈ Finset.range M, a_n n x) ^ r) =
      fun x : K ↦ (∑' n : ℕ, a_n n x) ^ r := by
    ext x; simp_rw [iSup_apply]; rw [ENNReal.tsum_eq_iSup_nat]
    refine le_antisymm (iSup_le fun M ↦ ENNReal.rpow_le_rpow
        (le_iSup (fun n : ℕ ↦ ∑ m ∈ Finset.range n, a_n m x) M) hr0.le) ?_
    have hsub : (⨆ M : ℕ, ∑ m ∈ Finset.range M, a_n m x) ≤
        (⨆ n : ℕ, (∑ m ∈ Finset.range n, a_n m x) ^ r) ^ (1 / r) := by
      refine iSup_le fun M ↦ ?_
      calc ∑ m ∈ Finset.range M, a_n m x
            = ((∑ m ∈ Finset.range M, a_n m x) ^ r) ^ (1 / r) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
          _ ≤ (⨆ n : ℕ, (∑ m ∈ Finset.range n, a_n m x) ^ r) ^ (1 / r) :=
              ENNReal.rpow_le_rpow
                (le_iSup (fun n : ℕ ↦ (∑ m ∈ Finset.range n, a_n m x) ^ r) M)
                (one_div_nonneg.mpr hr0.le)
    calc (⨆ M : ℕ, ∑ m ∈ Finset.range M, a_n m x) ^ r
        ≤ ((⨆ n : ℕ, (∑ m ∈ Finset.range n, a_n m x) ^ r) ^ (1 / r)) ^ r :=
          ENNReal.rpow_le_rpow hsub hr0.le
      _ = ⨆ n : ℕ, (∑ m ∈ Finset.range n, a_n m x) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have hfull : (∫⁻ x, (∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
        ∫⁻ τ in TauCeti.valuationSphere K l, ‖g (τ * x)‖ₑ ∂(TauCeti.localAddHaar K)) ^ r
        ∂μ_w) ^ (1 / r) ≤
      ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
        ∫⁻ τ in TauCeti.valuationSphere K l,
          (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K) := by
    have hreind : ∀ x : K,
        (∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
          ∫⁻ τ in TauCeti.valuationSphere K l, ‖g (τ * x)‖ₑ ∂(TauCeti.localAddHaar K)) =
        ∑' n : ℕ, a_n n x := fun x ↦ (eZ.tsum_eq _).symm
    simp_rw [hreind]
    have hlint_iSup :
        lintegral μ_w (⨆ M : ℕ, fun x : K ↦ (∑ n ∈ Finset.range M, a_n n x) ^ r) =
          ⨆ M : ℕ, ∫⁻ x, (∑ n ∈ Finset.range M, a_n n x) ^ r ∂μ_w := by
      change ∫⁻ x, (⨆ M : ℕ, fun x' : K ↦ (∑ n ∈ Finset.range M, a_n n x') ^ r) x ∂μ_w = _
      simp_rw [iSup_apply]
      exact lintegral_iSup' (fun M ↦ ((hsum_meas M).pow_const r).aemeasurable)
        (Filter.Eventually.of_forall hmon_sum)
    rw [← hlim_sum, hlint_iSup, (eZ.tsum_eq _).symm]
    have hsup_rpow : (⨆ M : ℕ, ∫⁻ x, (∑ n ∈ Finset.range M, a_n n x) ^ r ∂μ_w) ≤
        (∑' n : ℕ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
          ∫⁻ τ in TauCeti.valuationSphere K (eZ n),
            (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K)) ^ r := by
      refine iSup_le fun M ↦ ?_
      calc ∫⁻ x, (∑ n ∈ Finset.range M, a_n n x) ^ r ∂μ_w
          = ((∫⁻ x, (∑ n ∈ Finset.range M, a_n n x) ^ r ∂μ_w) ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
        _ ≤ (∑ n ∈ Finset.range M,
              ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
                ∫⁻ τ in TauCeti.valuationSphere K (eZ n),
                  (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K)) ^ r :=
            ENNReal.rpow_le_rpow (hpartial M) hr0.le
        _ ≤ (∑' n : ℕ,
              ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
                ∫⁻ τ in TauCeti.valuationSphere K (eZ n),
                  (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K)) ^ r :=
            ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range M)) hr0.le
    calc (⨆ M : ℕ, ∫⁻ x, (∑ n ∈ Finset.range M, a_n n x) ^ r ∂μ_w) ^ (1 / r)
        ≤ ((∑' n : ℕ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
            ∫⁻ τ in TauCeti.valuationSphere K (eZ n),
              (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K)) ^ r) ^
            (1 / r) :=
          ENNReal.rpow_le_rpow hsup_rpow (one_div_nonneg.mpr hr0.le)
      _ = ∑' n : ℕ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-eZ n))) *
            ∫⁻ τ in TauCeti.valuationSphere K (eZ n),
              (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have hae_ne0 : ∀ᵐ x ∂μ_w, x ≠ 0 := by
    have hac : μ_w ≪ TauCeti.localAddHaar K := by
      dsimp only [μ_w]; rw [powerWeightMeasure_def]
      exact ((withDensity_absolutelyContinuous _ _).restrict _).trans
        Measure.restrict_le_self.absolutelyContinuous
    exact hac ae_ne_zero
  rw [lintegral_valuationBall_withDensity_all α k
      ((measurable_eHardyHilbertOp K_ker g).pow_const r).aemeasurable.restrict,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le)]
  calc ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
          (∫⁻ x, (eHardyHilbertOp K K_ker g x) ^ r ∂μ_w) ^ (1 / r)
      ≤ ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
          (∫⁻ x, (∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
            ∫⁻ τ in TauCeti.valuationSphere K l, ‖g (τ * x)‖ₑ ∂(TauCeti.localAddHaar K)) ^ r
            ∂μ_w) ^ (1 / r) :=
        mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow
          (lintegral_mono_ae (hae_ne0.mono fun x hx ↦
            ENNReal.rpow_le_rpow (eHardyHilbertOp_eq_tsum_valuationSphere hK g hx).le hr0.le))
          (one_div_nonneg.mpr hr0.le)) (by positivity)
    _ ≤ ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹) ^ (1 / r) *
          ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
            ∫⁻ τ in TauCeti.valuationSphere K l,
              (∫⁻ x, ‖dilationOp τ g x‖ₑ ^ r ∂μ_w) ^ (1 / r) ∂(TauCeti.localAddHaar K) :=
        mul_le_mul_of_nonneg_left hfull (by positivity)
    _ = ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
          ∫⁻ τ in TauCeti.valuationSphere K l,
            eBallWeightedAvg K r α (dilationOp τ g) k ∂(TauCeti.localAddHaar K) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun l ↦ ?_
        rw [mul_left_comm, ← lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr0.le)
            (ENNReal.inv_ne_top.mpr (localAddHaar_valuationBall_ne_zero k)))]
        congr 2; ext τ
        rw [eBallWeightedAvg_def]
        simp only [dilationOp_def]
        rw [lintegral_valuationBall_withDensity_all α k (g := fun y ↦ ‖g (τ * y)‖ₑ ^ r)
            ((hg_meas.comp (continuous_const_mul τ).measurable).eNorm.pow_const
              r).aemeasurable.restrict,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr0.le)]

/-- Extended-nonnegative quantitative Morrey bound for the majorant `eHardyHilbertOp` on
$M_{r,\phi}(\omega_\alpha)$: for $1 \le r < \infty$, $\alpha \in \mathbb{R}$,
$\phi \in \Phi_{r, q}^{\mathrm{sm}}$ with constants $C_\phi, C_{\mathrm{sm}} > 0$, and
`IsHardyHilbertKernel K_ker`,
$$\sup_{k \in \mathbb{Z}} \mathrm{ofReal}(\phi(k))
  \left(\mu_K(B^k)^{-1} \int_{B^k} (\mathscr{T}_{\mathrm{enn}} f(x))^r
  \omega_\alpha(x)\,d\mu_K(x)\right)^{1/r} \le \mathrm{ofReal}(C_{\mathrm{sm}} C_\phi)
  \cdot \mathrm{eKernelConst}_{q, r, \alpha}(K_{\mathrm{ker}})
  \cdot \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}}.$$ -/
theorem eHardyHilbertOp_lintegral_morrey_le {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {f : K → ℝ} (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) :
    (⨆ k : ℤ, ENNReal.ofReal (φ k) *
      ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
        ∫⁻ x in TauCeti.valuationBall K k,
          (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
            ∂(TauCeti.localAddHaar K)) ^ (1 / r)) ≤
      ENNReal.ofReal (C_sm * C_φ) *
        eKernelConst (Nat.card 𝓀[K]) r α K_ker * eCentralMorreyNorm K r φ α f := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq1 : (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) := one_lt_residueCard_real
  have hq0 : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := zero_lt_residueCard_real
  have h1_nn : (0 : ℝ) ≤ 1 - (Nat.card 𝓀[K] : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq1.le)
  let g : K → ℝ := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[TauCeti.localAddHaar K] g := hf.ae_eq_mk
  have hnorm_g : eCentralMorreyNorm K r φ α g = eCentralMorreyNorm K r φ α f :=
    eCentralMorreyNorm_congr_ae r φ α hfg.symm
  have hTf_eq : eHardyHilbertOp K K_ker f = eHardyHilbertOp K K_ker g :=
    eHardyHilbertOp_congr_ae K_ker hfg
  rw [hTf_eq]
  -- Take supremum over balls `B^k` and apply Lemma 3.2 on `S^{-m}` and `S^{m+1}`.
  have hsup_shells :
      (⨆ k : ℤ, ENNReal.ofReal (φ k) *
        ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
          ∫⁻ x in TauCeti.valuationBall K k,
            (eHardyHilbertOp K K_ker g x) ^ r * ENNReal.ofReal (powerWeight K α x)
              ∂(TauCeti.localAddHaar K)) ^ (1 / r)) ≤
        ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
          ∫⁻ τ in TauCeti.valuationSphere K l,
            eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K) := by
    refine iSup_le fun k ↦ ?_
    calc ENNReal.ofReal (φ k) *
            ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
              ∫⁻ x in TauCeti.valuationBall K k,
                (eHardyHilbertOp K K_ker g x) ^ r * ENNReal.ofReal (powerWeight K α x)
                  ∂(TauCeti.localAddHaar K)) ^ (1 / r)
        ≤ ENNReal.ofReal (φ k) *
            ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
              ∫⁻ τ in TauCeti.valuationSphere K l,
                eBallWeightedAvg K r α (dilationOp τ g) k ∂(TauCeti.localAddHaar K) :=
          mul_le_mul_of_nonneg_left (eHardyHilbertOp_ball_lintegral_le hK hr α hg_meas k)
            (by positivity)
      _ = ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
            ∫⁻ τ in TauCeti.valuationSphere K l,
              ENNReal.ofReal (φ k) * eBallWeightedAvg K r α (dilationOp τ g) k
                ∂(TauCeti.localAddHaar K) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun l ↦ ?_
          rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∑' l : ℤ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-l))) *
            ∫⁻ τ in TauCeti.valuationSphere K l,
              eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K) := by
          refine tsum_le_tsum fun l ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setLIntegral_mono' (measurableSet_valuationSphere l) fun τ _ ↦ ?_
          exact le_iSup
            (fun j : ℤ ↦ ENNReal.ofReal (φ j) * eBallWeightedAvg K r α (dilationOp τ g) j) k
  have hneg_shell (m : ℕ) :
      ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(-(m : ℤ))))) *
        ∫⁻ τ in TauCeti.valuationSphere K (-(m : ℤ)),
          eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K) ≤
      ENNReal.ofReal (C_sm * C_φ) *
        ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
          K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
          (Nat.card 𝓀[K] : ℝ) ^ ((m : ℝ) * (1 - α / r))) *
        eCentralMorreyNorm K r φ α g := by
    have hm_ge : (1 : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (m : ℕ) := one_le_pow₀ hq1.le
    have hK_nn : 0 ≤ K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) :=
      hK.nonneg zero_lt_one (pow_pos hq0 m)
    have hshell_bound : ∀ τ ∈ TauCeti.valuationSphere K (-(m : ℤ)),
        eCentralMorreyNorm K r φ α (dilationOp τ g) ≤
          ENNReal.ofReal (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r))) *
            eCentralMorreyNorm K r φ α g := by
      intro τ hτ
      have hτ0 : τ ≠ 0 := ne_zero_of_mem_valuationSphere hτ
      have hτ_val : (TauCeti.normalizedAbsoluteValue K τ : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (m : ℕ) := by
        simpa using mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hτ
      have hτ1 : 1 ≤ (TauCeti.normalizedAbsoluteValue K τ : ℝ) := hτ_val.symm ▸ hm_ge
      refine (dilationOp_eCentralMorreyNorm_le_of_one_le hr0 α hφ_pos hC_φ hC_sm hC₁ hsm
        hτ0 hτ1 g).trans_eq ?_
      congr 2; rw [hτ_val, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 2; ring
    calc ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(-(m : ℤ))))) *
            ∫⁻ τ in TauCeti.valuationSphere K (-(m : ℤ)),
              eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K)
        ≤ ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ))) *
            ∫⁻ _ in TauCeti.valuationSphere K (-(m : ℤ)),
              ENNReal.ofReal (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r))) *
                eCentralMorreyNorm K r φ α g ∂(TauCeti.localAddHaar K) := by
          simp only [neg_neg, zpow_natCast]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setLIntegral_mono' (measurableSet_valuationSphere _) hshell_bound
      _ = ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ))) *
            (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
              (ENNReal.ofReal (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r))) *
                eCentralMorreyNorm K r φ α g)) := by
          rw [setLIntegral_const, localAddHaar_valuationSphere_eq_ofReal, neg_neg, zpow_natCast]
          ring
      _ = ENNReal.ofReal (C_sm * C_φ) *
            ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
              K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
              (Nat.card 𝓀[K] : ℝ) ^ ((m : ℝ) * (1 - α / r))) *
            eCentralMorreyNorm K r φ α g := by
          have hassoc :
              ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ))) *
                (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
                  (ENNReal.ofReal (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r))) *
                    eCentralMorreyNorm K r φ α g)) =
              (ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ))) *
                ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
                ENNReal.ofReal (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r)))) *
                eCentralMorreyNorm K r φ α g := by ring
          rw [hassoc, ← ENNReal.ofReal_mul hK_nn,
            ← ENNReal.ofReal_mul (mul_nonneg hK_nn (mul_nonneg h1_nn (pow_nonneg hq0.le m))),
            ← ENNReal.ofReal_mul (mul_nonneg hC_sm.le hC_φ.le)]
          congr 2
          calc K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
                  ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
                  (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r)))
              = C_sm * C_φ * ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                  K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
                  ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ) *
                    (Nat.card 𝓀[K] : ℝ) ^ (-((m : ℝ) * α / r)))) := by ring
            _ = C_sm * C_φ * ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                  K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (m : ℕ)) *
                  (Nat.card 𝓀[K] : ℝ) ^ ((m : ℝ) * (1 - α / r))) := by
                congr 2
                rw [← Real.rpow_natCast, ← Real.rpow_add hq0]; congr 1; ring
  have hpos_shell (m : ℕ) :
      ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
        ∫⁻ τ in TauCeti.valuationSphere K ((m + 1 : ℕ) : ℤ),
          eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K) ≤
      ENNReal.ofReal (C_sm * C_φ) *
        ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
          K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
          (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1))) *
        eCentralMorreyNorm K r φ α g := by
    have hK_nn : 0 ≤ K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) :=
      hK.nonneg zero_lt_one (zpow_pos hq0 _)
    have hshell_bound : ∀ τ ∈ TauCeti.valuationSphere K ((m + 1 : ℕ) : ℤ),
        eCentralMorreyNorm K r φ α (dilationOp τ g) ≤
          ENNReal.ofReal (C_sm * C_φ *
              (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r))) *
            eCentralMorreyNorm K r φ α g := by
      intro τ hτ
      have hτ0 : τ ≠ 0 := ne_zero_of_mem_valuationSphere hτ
      have hτ_val : (TauCeti.normalizedAbsoluteValue K τ : ℝ) =
          (Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) :=
        mem_valuationSphere_iff_coe_normalizedAbsoluteValue_eq.mp hτ
      have hτ1 : (TauCeti.normalizedAbsoluteValue K τ : ℝ) < 1 := by
        rw [hτ_val]
        exact zpow_lt_one_of_neg₀ hq1 (by omega)
      refine (dilationOp_eCentralMorreyNorm_le_of_lt_one hr0 α hφ_pos hC_φ hC_sm hC₂ hsm
        hτ0 hτ1 g).trans_eq ?_
      congr 2
      rw [hτ_val, ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast,
        ← Real.rpow_mul hq0.le]
      congr 2
      ring
    calc ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
            ∫⁻ τ in TauCeti.valuationSphere K ((m + 1 : ℕ) : ℤ),
              eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K)
        ≤ ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
            ∫⁻ _ in TauCeti.valuationSphere K ((m + 1 : ℕ) : ℤ),
              ENNReal.ofReal (C_sm * C_φ *
                  (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r))) *
                eCentralMorreyNorm K r φ α g ∂(TauCeti.localAddHaar K) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setLIntegral_mono' (measurableSet_valuationSphere _) hshell_bound
      _ = ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
            (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                (Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
              (ENNReal.ofReal (C_sm * C_φ *
                  (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r))) *
                eCentralMorreyNorm K r φ α g)) := by
          rw [setLIntegral_const, localAddHaar_valuationSphere_eq_ofReal]
          ring
      _ = ENNReal.ofReal (C_sm * C_φ) *
            ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
              K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
              (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1))) *
            eCentralMorreyNorm K r φ α g := by
          have hassoc :
              ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
                (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                    (Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
                  (ENNReal.ofReal (C_sm * C_φ *
                      (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r))) *
                    eCentralMorreyNorm K r φ α g)) =
              (ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
                ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                  (Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
                ENNReal.ofReal (C_sm * C_φ *
                  (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r)))) *
                eCentralMorreyNorm K r φ α g := by ring
          rw [hassoc, ← ENNReal.ofReal_mul hK_nn,
            ← ENNReal.ofReal_mul (mul_nonneg hK_nn (mul_nonneg h1_nn (zpow_nonneg hq0.le _))),
            ← ENNReal.ofReal_mul (mul_nonneg hC_sm.le hC_φ.le)]
          congr 2
          calc K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
                  ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                    (Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
                  (C_sm * C_φ * (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r)))
              = C_sm * C_φ * ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                  K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
                  ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) *
                    (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * ((1 + α) / r)))) := by ring
            _ = C_sm * C_φ * ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                  K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) *
                  (Nat.card 𝓀[K] : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1))) := by
                congr 2
                rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, ← Real.rpow_add hq0]
                congr 1; ring
  -- Step 3: Reassemble the `m = 0` term and `l ∈ ℕ` series into `eKernelConst`.
  refine hsup_shells.trans ?_
  rw [tsum_int_eq_split]
  have hneg_split :
      (∑' m : ℕ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(-(m : ℤ))))) *
        ∫⁻ τ in TauCeti.valuationSphere K (-(m : ℤ)),
          eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K)) ≤
      ENNReal.ofReal (C_sm * C_φ) *
        (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * K_ker 1 1) +
          ∑' l : ℕ, ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) *
            (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (1 - α / r)))) *
        eCentralMorreyNorm K r φ α g := by
    let e0 : ℕ ⊕ Unit ≃ ℕ :=
      { toFun := fun s ↦ match s with | Sum.inl l => l + 1 | Sum.inr () => 0
        invFun := fun m ↦ match m with | 0 => Sum.inr () | l + 1 => Sum.inl l
        left_inv := fun s ↦ by cases s <;> rfl
        right_inv := fun m ↦ by cases m <;> rfl }
    rw [← e0.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
      add_comm, tsum_fintype, Fintype.sum_unique]
    have h0_le :
        ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(-(0 : ℕ) : ℤ)))) *
          ∫⁻ τ in TauCeti.valuationSphere K (-((0 : ℕ) : ℤ)),
            eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K) ≤
        ENNReal.ofReal (C_sm * C_φ) *
          ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * K_ker 1 1) *
          eCentralMorreyNorm K r φ α g := by
      refine (hneg_shell 0).trans_eq ?_
      simp
    have htail_le :
        (∑' l : ℕ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-(-((l + 1 : ℕ) : ℤ))))) *
          ∫⁻ τ in TauCeti.valuationSphere K (-((l + 1 : ℕ) : ℤ)),
            eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K)) ≤
        ENNReal.ofReal (C_sm * C_φ) *
          (∑' l : ℕ, ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) *
            (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (1 - α / r)))) *
          eCentralMorreyNorm K r φ α g := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum fun l ↦ hneg_shell (l + 1)
    calc _ ≤ ENNReal.ofReal (C_sm * C_φ) *
              ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * K_ker 1 1) *
              eCentralMorreyNorm K r φ α g +
            ENNReal.ofReal (C_sm * C_φ) *
              (∑' l : ℕ, ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) *
                (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (1 - α / r)))) *
              eCentralMorreyNorm K r φ α g := add_le_add h0_le htail_le
      _ = _ := by ring
  have hpos_split :
      (∑' m : ℕ, ENNReal.ofReal (K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
        ∫⁻ τ in TauCeti.valuationSphere K ((m + 1 : ℕ) : ℤ),
          eCentralMorreyNorm K r φ α (dilationOp τ g) ∂(TauCeti.localAddHaar K)) ≤
      ENNReal.ofReal (C_sm * C_φ) *
        (∑' l : ℕ, ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
          K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) *
          (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1)))) *
        eCentralMorreyNorm K r φ α g := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum hpos_shell
  calc _ ≤ ENNReal.ofReal (C_sm * C_φ) *
            (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * K_ker 1 1) +
              ∑' l : ℕ, ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) *
                (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (1 - α / r)))) *
            eCentralMorreyNorm K r φ α g +
          ENNReal.ofReal (C_sm * C_φ) *
            (∑' l : ℕ, ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
              K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) *
              (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1)))) *
            eCentralMorreyNorm K r φ α g := add_le_add hneg_split hpos_split
    _ = ENNReal.ofReal (C_sm * C_φ) *
          (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * K_ker 1 1) +
            ∑' l : ℕ, (ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
              K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) *
              (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (1 - α / r))) +
              ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
                K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) *
                (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1))))) *
          eCentralMorreyNorm K r φ α g := by
        rw [tsum_add]
        ring
    _ = ENNReal.ofReal (C_sm * C_φ) *
          eKernelConst (Nat.card 𝓀[K]) r α K_ker * eCentralMorreyNorm K r φ α f := by
        rw [hnorm_g, eKernelConst_def]
        congr 2
        have h1_coe : (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) =
            ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_sub _ (inv_nonneg.mpr hq0.le), ENNReal.ofReal_one,
            ENNReal.ofReal_inv_of_pos hq0, ENNReal.ofReal_natCast]
        rw [h1_coe, mul_add, ← ENNReal.ofReal_mul h1_nn, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun l ↦ ?_
        have hK1 : 0 ≤ K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) :=
          hK.nonneg zero_lt_one (pow_pos hq0 _)
        have hK2 : 0 ≤ K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) :=
          hK.nonneg zero_lt_one (zpow_pos hq0 _)
        have ht1 : 0 ≤ (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) *
            (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (1 - α / r)) :=
          mul_nonneg (mul_nonneg h1_nn hK1) (Real.rpow_nonneg hq0.le _)
        have ht2 : 0 ≤ (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (-((l + 1 : ℕ) : ℤ))) *
            (Nat.card 𝓀[K] : ℝ) ^ (((l + 1 : ℕ) : ℝ) * (α / r + 1 / r - 1)) :=
          mul_nonneg (mul_nonneg h1_nn hK2) (Real.rpow_nonneg hq0.le _)
        rw [← ENNReal.ofReal_add ht1 ht2, ← ENNReal.ofReal_mul h1_nn, kernelSeriesTerm_def,
          zpow_neg, zpow_natCast]
        congr 1
        generalize K_ker 1 ((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ)) = k1
        generalize K_ker 1 (((Nat.card 𝓀[K] : ℝ) ^ (l + 1 : ℕ))⁻¹) = k2
        push_cast
        ring

/-- Extended-nonnegative quantitative bound for `hardyHilbertOp` on $M_{r,\phi}(\omega_\alpha)$:
$$\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}}
  \le \mathrm{ofReal}(C_{\mathrm{sm}} C_\phi)
  \cdot \mathrm{eKernelConst}_{q, r, \alpha}(K_{\mathrm{ker}})
  \cdot \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}^{\mathrm{enn}}.$$ -/
theorem hardyHilbertOp_eCentralMorreyNorm_le {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    {f : K → ℝ} (hf : AEStronglyMeasurable f (TauCeti.localAddHaar K)) :
    eCentralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
      ENNReal.ofReal (C_sm * C_φ) *
        eKernelConst (Nat.card 𝓀[K]) r α K_ker * eCentralMorreyNorm K r φ α f := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  refine le_trans ?_ (eHardyHilbertOp_lintegral_morrey_le hK hr α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hf)
  rw [eCentralMorreyNorm_def]
  refine iSup_le fun k ↦ ?_
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (le_iSup (fun j : ℤ ↦ ENNReal.ofReal (φ j) *
      ((TauCeti.localAddHaar K (TauCeti.valuationBall K j))⁻¹ *
        ∫⁻ x in TauCeti.valuationBall K j,
          (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
            ∂(TauCeti.localAddHaar K)) ^ (1 / r)) k)
  rw [eBallWeightedAvg_def]
  refine ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (one_div_nonneg.mpr hr0.le)
  refine setLIntegral_mono' (measurableSet_valuationBall k) fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_rpow (enorm_hardyHilbertOp_le_eHardyHilbertOp hK f x) hr0.le)
    (by positivity)

/-- Almost-everywhere kernel integrability on $K \setminus \{0\}$ for
$f \in M_{r,\phi}(\omega_\alpha)$ when $C_{r, q} < \infty$: for a.e. $x \in K$,
$t \mapsto K_{\mathrm{ker}}(\lvert x \rvert_K, \lvert t \rvert_K) f(t)$ is integrable on
$K \setminus \{0\}$. -/
theorem integrableOn_hardyHilbert_ae_of_memCentralMorrey {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    ∀ᵐ x ∂(TauCeti.localAddHaar K),
      IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t)
        ({0}ᶜ : Set K) (TauCeti.localAddHaar K) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩ := hφ
  have hsup_lt : (⨆ k : ℤ, ENNReal.ofReal (φ k) *
      ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
        ∫⁻ x in TauCeti.valuationBall K k,
          (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
            ∂(TauCeti.localAddHaar K)) ^ (1 / r)) < ∞ :=
    (eHardyHilbertOp_lintegral_morrey_le hK hr α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hf.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((eKernelConst_lt_top_iff_summable (one_lt_residueCard (K := K)) hK).mpr hsum)) hf.2)
  have hball_ae : ∀ k : ℤ, ∀ᵐ x ∂((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)),
      IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t)
        ({0}ᶜ : Set K) (TauCeti.localAddHaar K) := by
    intro k
    have hterm_lt : ENNReal.ofReal (φ k) *
        ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
          ∫⁻ x in TauCeti.valuationBall K k,
            (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
              ∂(TauCeti.localAddHaar K)) ^ (1 / r) < ∞ :=
      lt_of_le_of_lt (le_iSup (fun j ↦ ENNReal.ofReal (φ j) *
        ((TauCeti.localAddHaar K (TauCeti.valuationBall K j))⁻¹ *
          ∫⁻ x in TauCeti.valuationBall K j,
            (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
              ∂(TauCeti.localAddHaar K)) ^ (1 / r)) k) hsup_lt
    have havg_lt : ((TauCeti.localAddHaar K (TauCeti.valuationBall K k))⁻¹ *
        ∫⁻ x in TauCeti.valuationBall K k,
          (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
            ∂(TauCeti.localAddHaar K)) ^ (1 / r) < ∞ := by
      rw [ENNReal.mul_lt_top_iff] at hterm_lt
      rcases hterm_lt with ⟨_, h2⟩ | h0 | h0
      · exact h2
      · exact absurd h0 (ENNReal.ofReal_pos.mpr (hφ_pos k)).ne'
      · rw [one_div] at h0 ⊢; exact h0.trans_lt ENNReal.zero_lt_top
    rw [ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr0), ENNReal.mul_lt_top_iff] at havg_lt
    have hint_lt : ∫⁻ x in TauCeti.valuationBall K k,
        (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x)
          ∂(TauCeti.localAddHaar K) < ∞ := by
      rcases havg_lt with ⟨_, h2⟩ | h0 | h0
      · exact h2
      · rw [TauCeti.localAddHaar_valuationBall] at h0
        exact absurd h0 (ENNReal.inv_ne_zero.mpr (ENNReal.zpow_ne_top
          (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _) (-k)))
      · exact h0.trans_lt ENNReal.zero_lt_top
    have hae_fin : ∀ᵐ x ∂((TauCeti.localAddHaar K).restrict (TauCeti.valuationBall K k)),
        (eHardyHilbertOp K K_ker f x) ^ r * ENNReal.ofReal (powerWeight K α x) ≠ ∞ :=
      (ae_lt_top' (((measurable_eHardyHilbertOp K_ker f).pow_const r).mul
        (measurable_powerWeight α).ennreal_ofReal).aemeasurable.restrict hint_lt.ne).mono
        fun _ hx ↦ hx.ne
    filter_upwards [hae_fin, ae_restrict_of_ae (ae_ne_zero (K := K))] with x hx_fin hx0
    rw [integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top hK hf.1 hx0]
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have hw_pos := (ENNReal.ofReal_pos.mpr (powerWeight_pos_of_ne_zero α hx0)).ne'
    exact hx_fin (by rw [htop, ENNReal.top_rpow_of_pos hr0, ENNReal.top_mul hw_pos])
  set S : Set K := {x | IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t) ({0}ᶜ : Set K) (TauCeti.localAddHaar K)}
  rw [ae_iff]; change (TauCeti.localAddHaar K) Sᶜ = 0
  rw [← inter_univ Sᶜ, ← iUnion_valuationBall_neg_nat_eq_univ, inter_iUnion]
  refine measure_iUnion_null fun n ↦ ?_
  have h := hball_ae (-(n : ℤ))
  rw [ae_restrict_iff' (measurableSet_valuationBall _), ae_iff] at h
  simpa only [S, Set.compl_ofPred, Set.ofPred_and, Set.ofPred_mem_eq, Set.inter_comm,
    Classical.not_imp] using h

/-- Everywhere kernel integrability on $K \setminus \{0\}$ away from $0$ for
$f \in M_{r,\phi}(\omega_\alpha)$ when $C_{r, q} < \infty$: for every $x \ne 0$,
$t \mapsto K_{\mathrm{ker}}(\lvert x \rvert_K, \lvert t \rvert_K) f(t)$ is integrable on
$K \setminus \{0\}$. -/
theorem integrableOn_hardyHilbert_of_memCentralMorrey {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) {x : K} (hx : x ≠ 0) :
    IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x : ℝ)
      (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t)
      ({0}ᶜ : Set K) (TauCeti.localAddHaar K) := by
  obtain ⟨k, hxk⟩ := exists_mem_valuationSphere_of_ne_zero hx
  have hae := integrableOn_hardyHilbert_ae_of_memCentralMorrey hK hr α hφ hsum hf
  have hex : ∃ x₀ ∈ TauCeti.valuationSphere K k,
      IntegrableOn (fun t ↦ K_ker (TauCeti.normalizedAbsoluteValue K x₀ : ℝ)
        (TauCeti.normalizedAbsoluteValue K t : ℝ) * f t)
        ({0}ᶜ : Set K) (TauCeti.localAddHaar K) := by
    by_contra hnot
    push Not at hnot
    rw [ae_iff] at hae
    have hnull : TauCeti.localAddHaar K (TauCeti.valuationSphere K k) = 0 :=
      measure_mono_null (fun y hy ↦ hnot y hy) hae
    have hpos := localAddHaar_real_valuationSphere_pos (K := K) k
    rw [Measure.real, hnull, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x₀, hx₀k, hx₀_int⟩ := hex
  have hx₀ : x₀ ≠ 0 := ne_zero_of_mem_valuationSphere hx₀k
  have he_lt := (integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top hK hf.1 hx₀).mp hx₀_int
  have hxy : TauCeti.normalizedAbsoluteValue K x = TauCeti.normalizedAbsoluteValue K x₀ := by
    rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hxk,
      TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp hx₀k]
  rw [integrableOn_hardyHilbert_iff_eHardyHilbertOp_lt_top hK hf.1 hx,
    isRadial_eHardyHilbertOp K_ker f x x₀ hxy]
  exact he_lt

/-- Global spherical-average invariance $\mathscr{T}\bar{f} = \mathscr{T}f$ on $K$ for every
$f \in M_{r,\phi}(\omega_\alpha)$ when $\phi \in \Phi_{r, q}^{\mathrm{sm}}$ and
$C_{r, q} < \infty$. -/
theorem hardyHilbertOp_sphericalAvg_eq_of_summable {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    hardyHilbertOp K K_ker (sphericalAvg K f) = hardyHilbertOp K K_ker f := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact hardyHilbertOp_sphericalAvg_eq hK
      (fun k ↦ hf.integrableOn_valuationSphere hr (hφ.1.pos k)) hx
      (integrableOn_hardyHilbert_of_memCentralMorrey hK hr α hφ hsum hf hx)

/-- Boundedness membership: for $1 \le r < \infty$, $\alpha \in \mathbb{R}$,
$\phi \in \Phi_{r, q}^{\mathrm{sm}}$, `IsHardyHilbertKernel K_ker`, and
`SummableKernelSeries q r α K_ker`, the operator $\mathscr{T}$ maps $M_{r,\phi}(\omega_\alpha)$
into itself. -/
theorem hardyHilbertOp_memCentralMorrey {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    MemCentralMorrey K r φ α (hardyHilbertOp K K_ker f) := by
  obtain ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩ := hφ
  exact ⟨(measurable_hardyHilbertOp K_ker f).aestronglyMeasurable,
    (hardyHilbertOp_eCentralMorreyNorm_le hK hr α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hf.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((eKernelConst_lt_top_iff_summable (one_lt_residueCard (K := K)) hK).mpr hsum)) hf.2)⟩

/-- Quantitative boundedness theorem (Section 5, Theorem 5.1, `\label{Main_Thm}`, with explicit
dilation constants $C_{\mathrm{sm}} C_\phi$):
for $1 \le r < \infty$, $\alpha \in \mathbb{R}$, $\phi \in \Phi_{r, q}^{\mathrm{sm}}$ with
constants $C_\phi, C_{\mathrm{sm}} > 0$, `IsHardyHilbertKernel K_ker`, and
`SummableKernelSeries q r α K_ker`, every $f \in M_{r,\phi}(\omega_\alpha)$ satisfies
$$\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C_{\mathrm{sm}} C_\phi C_{r, q} \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}.$$ -/
theorem hardyHilbertOp_centralMorreyNorm_le {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k) {C_φ C_sm : ℝ} (hC_φ : 0 < C_φ) (hC_sm : 0 < C_sm)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ C_φ)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ C_φ * (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ C_sm * φ s * φ t)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
      C_sm * C_φ * kernelConst (Nat.card 𝓀[K]) r α K_ker * centralMorreyNorm K r φ α f := by
  have hle := hardyHilbertOp_eCentralMorreyNorm_le hK hr α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hf.1
  have hkc_lt := (eKernelConst_lt_top_iff_summable (one_lt_residueCard (K := K)) hK).mpr hsum
  have hne : ENNReal.ofReal (C_sm * C_φ) *
      eKernelConst (Nat.card 𝓀[K]) r α K_ker * eCentralMorreyNorm K r φ α f ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkc_lt.ne) hf.2.ne
  rw [centralMorreyNorm_def, centralMorreyNorm_def]
  refine (ENNReal.toReal_mono hne hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hC_sm.le hC_φ.le),
    toReal_eKernelConst (one_lt_residueCard (K := K)) hK hsum]

/-- Exact sharp bound $\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)} \le C_{r, q}
\lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}$ when $\phi$ has normalized constants
$C_{\mathrm{sm}} = C_\phi = 1$ (e.g., $\phi(k) = \mu_K(B^k)^{1/t}$ with $t \ge r$). -/
theorem hardyHilbertOp_centralMorreyNorm_le_of_normalized {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 ≤ r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ_pos : ∀ k : ℤ, 0 < φ k)
    (hC₁ : ∀ k : ℤ, 0 ≤ k → φ k ≤ 1)
    (hC₂ : ∀ k : ℤ, k < 0 → φ k ≤ (Nat.card 𝓀[K] : ℝ) ^ (-(k : ℝ) / r))
    (hsm : ∀ s t : ℤ, φ (s + t) ≤ φ s * φ t)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker)
    {f : K → ℝ} (hf : MemCentralMorrey K r φ α f) :
    centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
      kernelConst (Nat.card 𝓀[K]) r α K_ker * centralMorreyNorm K r φ α f := by
  have hle := hardyHilbertOp_centralMorreyNorm_le hK hr α hφ_pos zero_lt_one zero_lt_one hC₁
    (fun k hk ↦ by simpa only [one_mul] using hC₂ k hk)
    (fun s t ↦ by simpa only [one_mul] using hsm s t) hsum hf
  simpa only [mul_one, one_mul] using hle

/-- Existential-constant quantitative boundedness theorem (Section 5, Theorem 5.1,
`\label{Main_Thm}`): for $1 < r < \infty$, $\alpha \in \mathbb{R}$,
$\phi \in \Phi_{r, q}^{\mathrm{sm}}$, and $C_{r, q} < \infty$, there exists $C > 0$ (depending
only on $\phi$) such that for every $f \in M_{r,\phi}(\omega_\alpha)$,
$$\lVert \mathscr{T}f \rVert_{M_{r,\phi}(\omega_\alpha)}
  \le C\, C_{r, q} \lVert f \rVert_{M_{r,\phi}(\omega_\alpha)}.$$ -/
theorem exists_hardyHilbertOp_centralMorreyNorm_le {K_ker : ℝ → ℝ → ℝ}
    (hK : IsHardyHilbertKernel K_ker) {r : ℝ} (hr : 1 < r) (α : ℝ)
    {φ : ℤ → ℝ} (hφ : IsSubmultiplicativeMorreyWeight r (Nat.card 𝓀[K]) φ)
    (hsum : SummableKernelSeries (Nat.card 𝓀[K]) r α K_ker) :
    ∃ C > 0, ∀ {f : K → ℝ}, MemCentralMorrey K r φ α f →
      MemCentralMorrey K r φ α (hardyHilbertOp K K_ker f) ∧
      centralMorreyNorm K r φ α (hardyHilbertOp K K_ker f) ≤
        C * kernelConst (Nat.card 𝓀[K]) r α K_ker * centralMorreyNorm K r φ α f := by
  obtain ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩ := hφ
  refine ⟨C_sm * C_φ, mul_pos hC_sm hC_φ, fun {f} hf ↦ ?_⟩
  exact ⟨hardyHilbertOp_memCentralMorrey hK hr.le α
      ⟨⟨hφ_pos, C_φ, hC_φ, hC₁, hC₂⟩, C_sm, hC_sm, hsm⟩ hsum hf,
    hardyHilbertOp_centralMorreyNorm_le hK hr.le α hφ_pos hC_φ hC_sm hC₁ hC₂ hsm hsum hf⟩

end OperatorBounds
end Papers.arxiv_2506_11494
