module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
   "A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
   https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2511_21447.FrechetCalculus
public import Papers.arxiv_2511_21447.NemytskiiCalculus
public import Papers.arxiv_2511_21447.SobolevFramework

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
import Mathlib.Analysis.MeanInequalities

/-!
# Operator-Norm and Poincaré Bounds for Nehari Palais–Smale Sequences

This module provides the uniform operator-norm bounds on $J_{\lambda,\mu}$ and $\psi'_{\lambda,\mu}$
together with the Poincaré norm estimate $\|(u, v)\|_W \le C \|(u, v)\|_{\nabla,p}$ on
$W^{1,p}_0(\Omega, m)^2$ used in the Ekeland variational argument of Lemma 2.5 (`PalaisSmale.lean`)
for Kazemipoor and Ebrahimi (`arXiv:2511.21447v1`).

## Main declarations

* `Papers.arxiv_2511_21447.energyJ_zero_eq`
* `Papers.arxiv_2511_21447.continuous_nehariDerivSelf`
* `Papers.arxiv_2511_21447.exists_bound_norm_fderiv_nehariPsi`
* `Papers.arxiv_2511_21447.norm_le_of_pGradNorm_le`

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 2 (preliminaries to Lemma 2.5):
  `Papers.arxiv_2511_21447.energyJ_zero_eq`,
  `Papers.arxiv_2511_21447.continuous_nehariDerivSelf`,
  `Papers.arxiv_2511_21447.exists_bound_norm_fderiv_nehariPsi`,
  `Papers.arxiv_2511_21447.norm_le_of_pGradNorm_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

section PalaisSmaleBounds

variable {N : ℕ} [NeZero N]

private noncomputable local instance instNormedAddCommGroupW1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedAddCommGroup (W1p0 m Ω (ENNReal.ofReal p)) := inferInstance

private noncomputable local instance instNormedSpaceW1p0
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace ℝ (W1p0 m Ω (ENNReal.ofReal p)) := inferInstance

private noncomputable local instance instNormedAddCommGroupSystemSobolevSpace
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedAddCommGroup (SystemSobolevSpace m Ω p) := inferInstance

private noncomputable local instance instNormedSpaceSystemSobolevSpace
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    NormedSpace ℝ (SystemSobolevSpace m Ω p) := inferInstance

omit [NeZero N] in
/-- Energy at the origin: `energyJ f g h p q r s lam mu 0 = 0` for `1 < p, q, r, s`. -/
theorem energyJ_zero_eq
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (f g h : EuclideanSpace ℝ (Fin N) → ℝ) {p q r s lam mu : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s) :
    energyJ f g h p q r s lam mu (0 : SystemSobolevSpace m Ω p) = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hv0 : W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 = 0 := by
    rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
  have hsing0 : singlePowerTerm f g p q lam mu (0 : SystemSobolevSpace m Ω p) = 0 := by
    rw [singlePowerTerm_def, Prod.fst_zero, Prod.snd_zero]
    have hae1 : (fun x ↦ f x *
        |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ q) =ᵐ[m.restrict Ω]
        fun _ ↦ (0 : ℝ) := by
      rw [hv0]
      exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
        dsimp only
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hq0.ne', mul_zero]
    have hae2 : (fun x ↦ g x *
        |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ q) =ᵐ[m.restrict Ω]
        fun _ ↦ (0 : ℝ) := by
      rw [hv0]
      exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
        dsimp only
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hq0.ne', mul_zero]
    rw [integral_congr_ae hae1, integral_congr_ae hae2, integral_zero, mul_zero, mul_zero,
      add_zero]
  have hcoup0 : coupledPowerTerm h p r s (0 : SystemSobolevSpace m Ω p) = 0 := by
    rw [coupledPowerTerm_def, Prod.fst_zero, Prod.snd_zero]
    have hae : (fun x ↦ h x * |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ r *
        |W1p.value (mu := m) (0 : W1p0 m Ω (ENNReal.ofReal p)).1 x| ^ s) =ᵐ[m.restrict Ω]
        fun _ ↦ (0 : ℝ) := by
      rw [hv0]
      exact (Lp.coeFn_zero ℝ (ENNReal.ofReal p)
        (m.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).mono fun x hx ↦ by
        dsimp only
        rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hr0.ne', Real.zero_rpow hs0.ne',
          mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [energyJ_def, pGradNormPow_zero hp, hsing0, hcoup0, mul_zero, mul_zero, mul_zero, sub_self,
    sub_zero]

/-- Continuity of the radial derivative `uv ↦ ⟨ψ'_{λ,μ}(uv), uv⟩` on `SystemSobolevSpace m Ω p`.
-/
theorem continuous_nehariDerivSelf
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) :
    Continuous (nehariDerivSelf (m := m) (Ω := Ω) f g h p q r s lam mu) := by
  have hc1 := contDiff_one_nehariPsi (m := m) hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
  have hfd : Continuous (fun uv : SystemSobolevSpace m Ω p ↦
      fderiv ℝ (nehariPsi f g h p q r s lam mu) uv uv) :=
    (hc1.continuous_fderiv one_ne_zero).clm_apply continuous_id
  refine hfd.congr fun uv ↦ ?_
  exact fderiv_nehariPsi_self hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv

omit [NeZero N] in
private lemma norm_lpPairing_apply_le
    {α E F G : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (B : E →L[ℝ] F →L[ℝ] G) (f : Lp E p ν) (g : Lp F q ν) :
    ‖B.lpPairing ν p q f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  have hint : Integrable (fun x ↦ B (f x) (g x)) ν :=
    memLp_one_iff_integrable.mp <| B.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp g)
  have h1 : ‖∫ x, B (f x) (g x) ∂ν‖ ≤ ∫ x, ‖B (f x) (g x)‖ ∂ν :=
    norm_integral_le_integral_norm _
  have hhr := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm
    (p := p) (q := q) (r := 1) (B := B)
    (Lp.aestronglyMeasurable f) (Lp.aestronglyMeasurable g)
  have h_eq1 : ∫ x, ‖B (f x) (g x)‖ ∂ν = (eLpNorm (fun x ↦ B (f x) (g x)) 1 ν).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ofReal_integral_norm_eq_lintegral_eNorm hint]
  have h_ne_top : ‖B‖ₑ * eLpNorm f p ν * eLpNorm g q ν ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top f))
      (Lp.eLpNorm_ne_top g)
  have htr := ENNReal.toReal_mono h_ne_top hhr
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm,
    ← Lp.norm_def, ← Lp.norm_def, ← h_eq1] at htr
  exact h1.trans htr

omit [NeZero N] in
private lemma norm_mul_clm_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg x)) fun y ↦ by
      rw [ContinuousLinearMap.mul_apply', norm_mul, one_mul]

omit [NeZero N] in
private lemma norm_pLaplacePairingW1p0L_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p B₁ : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hB₁ : 0 ≤ B₁)
    (u : W1p0 m Ω (ENNReal.ofReal p)) (hu : ‖u‖ ≤ B₁) :
    ‖pLaplacePairingW1p0L hp u‖ ≤ B₁ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_enn : 1 < ENNReal.ofReal p := by rwa [ENNReal.one_lt_ofReal]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let p' := ENNReal.conjExponent (ENNReal.ofReal p)
  let _ : Fact (1 ≤ p') := ⟨ENNReal.HolderConjugate.one_le p' (ENNReal.ofReal p)⟩
  let uflux := (memLp_pLaplaceVec_gradient hp1_enn ENNReal.ofReal_ne_top u.1).toLp _
  have hpair : pLaplacePairingW1p0L hp u v =
      (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ]
        EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
        (m.restrict Ω) p' (ENNReal.ofReal p) uflux (W1p.gradient v.1) := by
    simp only [pLaplacePairingW1p0L_apply, pLaplacePairing_def,
      ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae
      ((memLp_pLaplaceVec_gradient hp1_enn ENNReal.ofReal_ne_top u.1).coeFn_toLp.mono
        fun x hx ↦ by dsimp only; rw [hx, innerSL_apply_apply])
  rw [hpair]
  have hnorm_inner : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg x)) fun y ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
        exact abs_real_inner_le_norm x y
  have hlp := norm_lpPairing_apply_le (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ]
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) uflux (W1p.gradient v.1)
  have huflux : ‖uflux‖ = ‖W1p.gradient u.1‖ ^ (p - 1) := by
    dsimp only [uflux]
    rw [norm_toLp_pLaplaceVec_gradient hp1_enn ENNReal.ofReal_ne_top u.1,
      ENNReal.toReal_ofReal hp0.le]
  rw [huflux] at hlp
  have hg_u : ‖W1p.gradient u.1‖ ≤ B₁ := (W1p.norm_gradient_le u.1).trans hu
  have hg_v : ‖W1p.gradient v.1‖ ≤ ‖v‖ := W1p.norm_gradient_le v.1
  calc ‖(innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ]
          EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
          (m.restrict Ω) p' (ENNReal.ofReal p) uflux (W1p.gradient v.1)‖
      ≤ ‖(innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ]
          EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)‖ *
          ‖W1p.gradient u.1‖ ^ (p - 1) * ‖W1p.gradient v.1‖ := hlp
    _ ≤ 1 * B₁ ^ (p - 1) * ‖v‖ := by gcongr
    _ = B₁ ^ (p - 1) * ‖v‖ := by ring

omit [NeZero N] in
private lemma norm_weightedPowerDerivL_le
    {m : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_meas : AEStronglyMeasurable a (m.restrict Ω))
    {Ma : ℝ} (hMa_nn : 0 ≤ Ma) (hMa : ∀ᵐ x ∂m.restrict Ω, |a x| ≤ Ma)
    {q M : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) (hM : 0 ≤ M)
    (z : Lp ℝ (ENNReal.ofReal q) (m.restrict Ω)) (hz : ‖z‖ ≤ M) :
    let q' := ENNReal.conjExponent (ENNReal.ofReal q)
    let _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' (ENNReal.ofReal q)⟩
    let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    let aLp : Lp ℝ ∞ (m.restrict Ω) :=
      (memLp_top_of_bound ha_meas Ma (hMa.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).toLp a
    ‖weightedPowerDerivL ha_meas ⟨Ma, hMa_nn, hMa⟩ hq z‖ ≤
      q * ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp‖ *
        M ^ (q - 1) := by
  intro q' _ _ aLp
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let zflux := (memLp_pLaplaceVec hq z).toLp (fun x ↦ pLaplaceVec q (z x))
  have heq_flux : (memLp_weightedPowerDeriv ha_meas ⟨Ma, hMa_nn, hMa⟩ hq z).toLp _ =
      (ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp zflux := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := q') aLp zflux,
      (memLp_top_of_bound ha_meas Ma
        (hMa.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).coeFn_toLp,
      (memLp_pLaplaceVec hq z).coeFn_toLp,
      (memLp_weightedPowerDeriv ha_meas ⟨Ma, hMa_nn, hMa⟩ hq z).coeFn_toLp] with
      x hh1 ha_ae hu_ae hw_ae
    simp only [ContinuousLinearMap.holderL_apply_apply]
    rw [hh1, hw_ae, ContinuousLinearMap.mul_apply', ha_ae, hu_ae, pLaplaceVec_real_eq]
  rw [weightedPowerDerivL_def, smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos hq0, heq_flux]
  have hlp := norm_lpPairing_apply_le (ContinuousLinearMap.mul ℝ ℝ)
    ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp zflux) v
  have hh_op :=
    ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp).le_opNorm zflux
  have hzflux : ‖zflux‖ = ‖z‖ ^ (q - 1) := norm_toLp_pLaplaceVec hq z
  rw [hzflux] at hh_op
  have hzp : ‖z‖ ^ (q - 1) ≤ M ^ (q - 1) :=
    Real.rpow_le_rpow (norm_nonneg z) hz (sub_pos.mpr hq).le
  have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := norm_mul_clm_le_one
  have hzflux_le :
      ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp zflux‖ ≤
        ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp‖ * M ^ (q - 1) :=
    hh_op.trans (mul_le_mul_of_nonneg_left hzp (norm_nonneg _))
  calc q * ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing (m.restrict Ω) q' (ENNReal.ofReal q)
            ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp zflux) v‖
      ≤ q * (‖ContinuousLinearMap.mul ℝ ℝ‖ *
          ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp zflux‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hlp hq0.le
    _ ≤ q * (1 * (‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp‖ *
          M ^ (q - 1)) * ‖v‖) := by gcongr
    _ = q * ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp‖ *
          M ^ (q - 1) * ‖v‖ := by ring

omit [NeZero N] in
private lemma exists_norm_weightedPowerDerivL_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha_meas : AEStronglyMeasurable a (m.restrict Ω))
    (ha_bdd : ∃ C ≥ 0, ∀ᵐ x ∂m.restrict Ω, |a x| ≤ C)
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] (hq : 1 < q) :
    ∃ Ca ≥ 0, ∀ {M : ℝ} (_hM : 0 ≤ M) (z : Lp ℝ (ENNReal.ofReal q) (m.restrict Ω)),
      ‖z‖ ≤ M → ‖weightedPowerDerivL ha_meas ha_bdd hq z‖ ≤ Ca * M ^ (q - 1) := by
  obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bdd
  let q' := ENNReal.conjExponent (ENNReal.ofReal q)
  let _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' (ENNReal.ofReal q)⟩
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let aLp : Lp ℝ ∞ (m.restrict Ω) :=
    (memLp_top_of_bound ha_meas Ma (hMa.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).toLp a
  refine ⟨q * ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ q' q' aLp‖,
    mul_nonneg (zero_lt_one.trans hq).le (norm_nonneg _), fun hM z hz ↦ ?_⟩
  exact norm_weightedPowerDerivL_le ha_meas hMa_nn hMa hq hM z hz

omit [NeZero N] in
private lemma unit_coupledPowerDeriv_pt_le
    {r s : ℝ} (hr : 1 < r) (hs : 1 < s) (u v : ℝ) :
    ‖(1 : ℝ) * (|u| ^ (r - 2) * u) * |v| ^ s‖ ≤
      ‖pLaplaceVec (r + s) u‖ + ‖pLaplaceVec (r + s) v‖ := by
  have hrs1 : 0 < r + s - 1 := by linarith
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [Real.norm_eq_abs, one_mul, abs_mul, ← pLaplaceVec_real_eq,
    ← Real.norm_eq_abs (pLaplaceVec r _), norm_pLaplaceVec hr, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s),
    norm_pLaplaceVec (by linarith : 1 < r + s),
    norm_pLaplaceVec (by linarith : 1 < r + s), Real.norm_eq_abs, Real.norm_eq_abs]
  set a : ℝ := |u| ^ (r + s - 1)
  set b : ℝ := |v| ^ (r + s - 1)
  have ha : 0 ≤ a := Real.rpow_nonneg (abs_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
  have ha1 : a ^ ((r - 1) / (r + s - 1)) = |u| ^ (r - 1) := by
    dsimp only [a]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrs1.ne']
  have hb1 : b ^ (s / (r + s - 1)) = |v| ^ s := by
    dsimp only [b]; rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hrs1.ne']
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ (r - 1) / (r + s - 1))
    (by positivity : 0 ≤ s / (r + s - 1)) ha hb (by field_simp [hrs1.ne']; ring)
  rw [ha1, hb1] at hgm
  have hw1 : (r - 1) / (r + s - 1) ≤ 1 := (div_le_one hrs1).mpr (by linarith)
  have hw2 : s / (r + s - 1) ≤ 1 := (div_le_one hrs1).mpr (by linarith)
  have ha_le : ((r - 1) / (r + s - 1)) * a ≤ a := mul_le_of_le_one_left ha hw1
  have hb_le : (s / (r + s - 1)) * b ≤ b := mul_le_of_le_one_left hb hw2
  dsimp only [a, b] at ha_le hb_le
  linarith

omit [NeZero N] in
private lemma unit_coupledPowerDeriv_fst_norm_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r s M : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))] (hr : 1 < r) (hs : 1 < s) (_hM : 0 ≤ M)
    (z : Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω) ×
      Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω))
    (hz1 : ‖z.1‖ ≤ M) (hz2 : ‖z.2‖ ≤ M) :
    let oneMeas : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ))
        (m.restrict Ω) := aestronglyMeasurable_const
    let oneBdd : ∃ C ≥ 0, ∀ᵐ _ ∂m.restrict Ω, |(1 : ℝ)| ≤ C :=
      ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
    ‖(memLp_coupledPowerDeriv_fst oneMeas oneBdd hr hs z).toLp _‖ ≤ 2 * M ^ (r + s - 1) := by
  intro oneMeas oneBdd
  have hrs_gt : 1 < r + s := by linarith
  have hhrs1 : 0 < r + s - 1 := by linarith
  let P' : ℝ≥0∞ := ENNReal.ofReal ((r + s) / (r + s - 1))
  have hP'_ge1 : (1 : ℝ≥0∞) ≤ P' := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ hhrs1]; linarith
  have hhc : ENNReal.HolderConjugate (ENNReal.ofReal (r + s)) P' :=
    Real.HolderConjugate.ennrealOfReal
      ⟨by field_simp [hhrs1.ne']; ring, by linarith, div_pos (by linarith) hhrs1⟩
  have hP'_eq : P' = ENNReal.conjExponent (ENNReal.ofReal (r + s)) :=
    hhc.conjExponent_eq.symm
  have hf1 : MemLp (fun x ↦ pLaplaceVec (r + s) (z.1 x))
      (ENNReal.conjExponent (ENNReal.ofReal (r + s))) (m.restrict Ω) :=
    memLp_pLaplaceVec hrs_gt z.1
  have hf2 : MemLp (fun x ↦ pLaplaceVec (r + s) (z.2 x))
      (ENNReal.conjExponent (ENNReal.ofReal (r + s))) (m.restrict Ω) :=
    memLp_pLaplaceVec hrs_gt z.2
  have hne1 : eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω) ≠ ⊤ := by
    rw [hP'_eq]; exact hf1.eLpNorm_ne_top
  have hne2 : eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω) ≠ ⊤ := by
    rw [hP'_eq]; exact hf2.eLpNorm_ne_top
  have hnorm1 : (eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω)).toReal =
      ‖z.1‖ ^ (r + s - 1) := by
    rw [hP'_eq, ← Lp.norm_toLp _ hf1, norm_toLp_pLaplaceVec hrs_gt z.1]
  have hnorm2 : (eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω)).toReal =
      ‖z.2‖ ^ (r + s - 1) := by
    rw [hP'_eq, ← Lp.norm_toLp _ hf2, norm_toLp_pLaplaceVec hrs_gt z.2]
  have he1 : eLpNorm (fun x ↦ (1 : ℝ) * (|z.1 x| ^ (r - 2) * z.1 x) * |z.2 x| ^ s) P'
        (m.restrict Ω) ≤
      eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω) +
        eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω) := by
    calc eLpNorm (fun x ↦ (1 : ℝ) * (|z.1 x| ^ (r - 2) * z.1 x) * |z.2 x| ^ s) P'
            (m.restrict Ω)
        ≤ eLpNorm (fun x ↦ ‖pLaplaceVec (r + s) (z.1 x)‖ + ‖pLaplaceVec (r + s) (z.2 x)‖) P'
            (m.restrict Ω) := by
          refine eLpNorm_mono_ae
            (memLp_coupledPowerDeriv_fst oneMeas oneBdd hr hs z).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact unit_coupledPowerDeriv_pt_le hr hs (z.1 x) (z.2 x)
      _ ≤ eLpNorm (fun x ↦ ‖pLaplaceVec (r + s) (z.1 x)‖) P' (m.restrict Ω) +
            eLpNorm (fun x ↦ ‖pLaplaceVec (r + s) (z.2 x)‖) P' (m.restrict Ω) :=
          eLpNorm_add_le hP'_ge1
      _ = eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω) +
            eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω) := by
          rw [eLpNorm_norm _ hf1.aestronglyMeasurable, eLpNorm_norm _ hf2.aestronglyMeasurable]
  have hle_sum : ‖(memLp_coupledPowerDeriv_fst oneMeas oneBdd hr hs z).toLp _‖ ≤
      ‖z.1‖ ^ (r + s - 1) + ‖z.2‖ ^ (r + s - 1) := by
    rw [Lp.norm_toLp]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) he1
    rwa [ENNReal.toReal_add hne1 hne2, hnorm1, hnorm2] at htr
  calc ‖(memLp_coupledPowerDeriv_fst oneMeas oneBdd hr hs z).toLp _‖
      ≤ ‖z.1‖ ^ (r + s - 1) + ‖z.2‖ ^ (r + s - 1) := hle_sum
    _ ≤ M ^ (r + s - 1) + M ^ (r + s - 1) :=
        add_le_add (Real.rpow_le_rpow (norm_nonneg z.1) hz1 hhrs1.le)
          (Real.rpow_le_rpow (norm_nonneg z.2) hz2 hhrs1.le)
    _ = 2 * M ^ (r + s - 1) := by ring

omit [NeZero N] in
private lemma unit_coupledPowerDeriv_snd_norm_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r s M : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))] (hr : 1 < r) (hs : 1 < s) (_hM : 0 ≤ M)
    (z : Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω) ×
      Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω))
    (hz1 : ‖z.1‖ ≤ M) (hz2 : ‖z.2‖ ≤ M) :
    let oneMeas : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ))
        (m.restrict Ω) := aestronglyMeasurable_const
    let oneBdd : ∃ C ≥ 0, ∀ᵐ _ ∂m.restrict Ω, |(1 : ℝ)| ≤ C :=
      ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
    ‖(memLp_coupledPowerDeriv_snd oneMeas oneBdd hr hs z).toLp _‖ ≤ 2 * M ^ (r + s - 1) := by
  intro oneMeas oneBdd
  have hrs_gt : 1 < r + s := by linarith
  have hhrs1 : 0 < r + s - 1 := by linarith
  let P' : ℝ≥0∞ := ENNReal.ofReal ((r + s) / (r + s - 1))
  have hP'_ge1 : (1 : ℝ≥0∞) ≤ P' := by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ hhrs1]; linarith
  have hhc : ENNReal.HolderConjugate (ENNReal.ofReal (r + s)) P' :=
    Real.HolderConjugate.ennrealOfReal
      ⟨by field_simp [hhrs1.ne']; ring, by linarith, div_pos (by linarith) hhrs1⟩
  have hP'_eq : P' = ENNReal.conjExponent (ENNReal.ofReal (r + s)) :=
    hhc.conjExponent_eq.symm
  have hf1 : MemLp (fun x ↦ pLaplaceVec (r + s) (z.1 x))
      (ENNReal.conjExponent (ENNReal.ofReal (r + s))) (m.restrict Ω) :=
    memLp_pLaplaceVec hrs_gt z.1
  have hf2 : MemLp (fun x ↦ pLaplaceVec (r + s) (z.2 x))
      (ENNReal.conjExponent (ENNReal.ofReal (r + s))) (m.restrict Ω) :=
    memLp_pLaplaceVec hrs_gt z.2
  have hne1 : eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω) ≠ ⊤ := by
    rw [hP'_eq]; exact hf1.eLpNorm_ne_top
  have hne2 : eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω) ≠ ⊤ := by
    rw [hP'_eq]; exact hf2.eLpNorm_ne_top
  have hnorm1 : (eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω)).toReal =
      ‖z.1‖ ^ (r + s - 1) := by
    rw [hP'_eq, ← Lp.norm_toLp _ hf1, norm_toLp_pLaplaceVec hrs_gt z.1]
  have hnorm2 : (eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω)).toReal =
      ‖z.2‖ ^ (r + s - 1) := by
    rw [hP'_eq, ← Lp.norm_toLp _ hf2, norm_toLp_pLaplaceVec hrs_gt z.2]
  have he1 : eLpNorm (fun x ↦ (1 : ℝ) * |z.1 x| ^ r * (|z.2 x| ^ (s - 2) * z.2 x)) P'
        (m.restrict Ω) ≤
      eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω) +
        eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω) := by
    calc eLpNorm (fun x ↦ (1 : ℝ) * |z.1 x| ^ r * (|z.2 x| ^ (s - 2) * z.2 x)) P' (m.restrict Ω)
        ≤ eLpNorm (fun x ↦ ‖pLaplaceVec (r + s) (z.1 x)‖ + ‖pLaplaceVec (r + s) (z.2 x)‖) P'
            (m.restrict Ω) := by
          refine eLpNorm_mono_ae
            (memLp_coupledPowerDeriv_snd oneMeas oneBdd hr hs z).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ ?_)
          have hpt : ‖(1 : ℝ) * |z.1 x| ^ r * (|z.2 x| ^ (s - 2) * z.2 x)‖ =
              ‖(1 : ℝ) * (|z.2 x| ^ (s - 2) * z.2 x) * |z.1 x| ^ r‖ := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring_nf
          rw [hpt, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have hle := unit_coupledPowerDeriv_pt_le hs hr (z.2 x) (z.1 x)
          rw [add_comm s r] at hle
          exact hle.trans (add_comm _ _).le
      _ ≤ eLpNorm (fun x ↦ ‖pLaplaceVec (r + s) (z.1 x)‖) P' (m.restrict Ω) +
            eLpNorm (fun x ↦ ‖pLaplaceVec (r + s) (z.2 x)‖) P' (m.restrict Ω) :=
          eLpNorm_add_le hP'_ge1
      _ = eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.1 x)) P' (m.restrict Ω) +
            eLpNorm (fun x ↦ pLaplaceVec (r + s) (z.2 x)) P' (m.restrict Ω) := by
          rw [eLpNorm_norm _ hf1.aestronglyMeasurable, eLpNorm_norm _ hf2.aestronglyMeasurable]
  have hle_sum : ‖(memLp_coupledPowerDeriv_snd oneMeas oneBdd hr hs z).toLp _‖ ≤
      ‖z.1‖ ^ (r + s - 1) + ‖z.2‖ ^ (r + s - 1) := by
    rw [Lp.norm_toLp]
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) he1
    rwa [ENNReal.toReal_add hne1 hne2, hnorm1, hnorm2] at htr
  calc ‖(memLp_coupledPowerDeriv_snd oneMeas oneBdd hr hs z).toLp _‖
      ≤ ‖z.1‖ ^ (r + s - 1) + ‖z.2‖ ^ (r + s - 1) := hle_sum
    _ ≤ M ^ (r + s - 1) + M ^ (r + s - 1) :=
        add_le_add (Real.rpow_le_rpow (norm_nonneg z.1) hz1 hhrs1.le)
          (Real.rpow_le_rpow (norm_nonneg z.2) hz2 hhrs1.le)
    _ = 2 * M ^ (r + s - 1) := by ring

omit [NeZero N] in
private lemma norm_coupledPowerDerivL_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_meas : AEStronglyMeasurable h (m.restrict Ω))
    {Mh : ℝ} (hMh_nn : 0 ≤ Mh) (hMh : ∀ᵐ x ∂m.restrict Ω, |h x| ≤ Mh)
    {r s M : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))] (hr : 1 < r) (hs : 1 < s) (hM : 0 ≤ M)
    (z : Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω) ×
      Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω))
    (hz1 : ‖z.1‖ ≤ M) (hz2 : ‖z.2‖ ≤ M) :
    let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
    let _ : Fact (1 ≤ P') := ⟨by
      rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith : 0 < r + s - 1)]; linarith⟩
    let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    let hLp : Lp ℝ ∞ (m.restrict Ω) :=
      (memLp_top_of_bound hh_meas Mh (hMh.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).toLp h
    ‖coupledPowerDerivL hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs z‖ ≤
      (r + s) * ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖ *
        (2 * M ^ (r + s - 1)) := by
  intro P' _ _ hLp
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  let oneMeas : AEStronglyMeasurable (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ))
      (m.restrict Ω) := aestronglyMeasurable_const
  let oneBdd : ∃ C ≥ 0, ∀ᵐ _ ∂m.restrict Ω, |(1 : ℝ)| ≤ C :=
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
  let u1 := (memLp_coupledPowerDeriv_fst oneMeas oneBdd hr hs z).toLp _
  let u2 := (memLp_coupledPowerDeriv_snd oneMeas oneBdd hr hs z).toLp _
  have _ : ENNReal.HolderConjugate P' (ENNReal.ofReal (r + s)) := by
    have : 0 < r + s - 1 := by linarith
    exact Real.HolderConjugate.ennrealOfReal ⟨by field_simp; ring, by positivity, by positivity⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h1_eq : (memLp_coupledPowerDeriv_fst hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs z).toLp _ =
      (ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u1 := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := P') hLp u1,
      (memLp_top_of_bound hh_meas Mh
        (hMh.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).coeFn_toLp,
      (memLp_coupledPowerDeriv_fst oneMeas oneBdd hr hs z).coeFn_toLp,
      (memLp_coupledPowerDeriv_fst hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs z).coeFn_toLp] with
      x hh1 hh_ae h1_ae hw_ae
    simp only [ContinuousLinearMap.holderL_apply_apply]
    rw [hh1, hw_ae, ContinuousLinearMap.mul_apply', hh_ae, h1_ae]
    ring
  have h2_eq : (memLp_coupledPowerDeriv_snd hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs z).toLp _ =
      (ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u2 := by
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := P') hLp u2,
      (memLp_top_of_bound hh_meas Mh
        (hMh.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).coeFn_toLp,
      (memLp_coupledPowerDeriv_snd oneMeas oneBdd hr hs z).coeFn_toLp,
      (memLp_coupledPowerDeriv_snd hh_meas ⟨Mh, hMh_nn, hMh⟩ hr hs z).coeFn_toLp] with
      x hh1 hh_ae h2_ae hw_ae
    simp only [ContinuousLinearMap.holderL_apply_apply]
    rw [hh1, hw_ae, ContinuousLinearMap.mul_apply', hh_ae, h2_ae]
    ring
  have hunit1_norm : ‖u1‖ ≤ 2 * M ^ (r + s - 1) :=
    unit_coupledPowerDeriv_fst_norm_le hr hs hM z hz1 hz2
  have hunit2_norm : ‖u2‖ ≤ 2 * M ^ (r + s - 1) :=
    unit_coupledPowerDeriv_snd_norm_le hr hs hM z hz1 hz2
  rw [coupledPowerDerivL_def, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', h1_eq, h2_eq]
  have hlp1 := norm_lpPairing_apply_le (ContinuousLinearMap.mul ℝ ℝ)
    ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u1) w.1
  have hlp2 := norm_lpPairing_apply_le (ContinuousLinearMap.mul ℝ ℝ)
    ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u2) w.2
  have hh1 := ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp).le_opNorm u1
  have hh2 := ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp).le_opNorm u2
  have hu1_le : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u1‖ ≤
      ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖ *
        (2 * M ^ (r + s - 1)) :=
    hh1.trans (mul_le_mul_of_nonneg_left hunit1_norm (norm_nonneg _))
  have hu2_le : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u2‖ ≤
      ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖ *
        (2 * M ^ (r + s - 1)) :=
    hh2.trans (mul_le_mul_of_nonneg_left hunit2_norm (norm_nonneg _))
  have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hw2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := norm_mul_clm_le_one
  calc ‖r • (ContinuousLinearMap.mul ℝ ℝ).lpPairing (m.restrict Ω) P'
            (ENNReal.ofReal (r + s))
            ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u1) w.1 +
          s • (ContinuousLinearMap.mul ℝ ℝ).lpPairing (m.restrict Ω) P'
            (ENNReal.ofReal (r + s))
            ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u2) w.2‖
      ≤ r * ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing (m.restrict Ω) P'
            (ENNReal.ofReal (r + s))
            ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u1) w.1‖ +
          s * ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing (m.restrict Ω) P'
            (ENNReal.ofReal (r + s))
            ((ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp u2) w.2‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg hr0.le]
        · rw [norm_smul, Real.norm_of_nonneg hs0.le]
    _ ≤ r * (1 * (‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖ *
          (2 * M ^ (r + s - 1))) * ‖w‖) +
          s * (1 * (‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖ *
          (2 * M ^ (r + s - 1))) * ‖w‖) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hlp1.trans ?_) hr0.le)
          (mul_le_mul_of_nonneg_left (hlp2.trans ?_) hs0.le)
        · gcongr
        · gcongr
    _ = (r + s) * ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖ *
          (2 * M ^ (r + s - 1)) * ‖w‖ := by ring

omit [NeZero N] in
private lemma exists_norm_coupledPowerDerivL_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hh_meas : AEStronglyMeasurable h (m.restrict Ω))
    (hh_bdd : ∃ C ≥ 0, ∀ᵐ x ∂m.restrict Ω, |h x| ≤ C)
    {r s : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))] (hr : 1 < r) (hs : 1 < s) :
    ∃ Ch ≥ 0, ∀ {M : ℝ} (_hM : 0 ≤ M)
      (z : Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω) ×
        Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω)),
      ‖z.1‖ ≤ M → ‖z.2‖ ≤ M →
        ‖coupledPowerDerivL hh_meas hh_bdd hr hs z‖ ≤ Ch * M ^ (r + s - 1) := by
  obtain ⟨Mh, hMh_nn, hMh⟩ := hh_bdd
  let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
  let _ : Fact (1 ≤ P') := ⟨by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith only [hr, hs] : 0 < r + s - 1)]
    linarith only [hr, hs]⟩
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let hLp : Lp ℝ ∞ (m.restrict Ω) :=
    (memLp_top_of_bound hh_meas Mh (hMh.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])).toLp h
  refine ⟨2 * ((r + s) * ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (m.restrict Ω) ∞ P' P' hLp‖),
    mul_nonneg zero_le_two (mul_nonneg (by linarith only [hr, hs]) (norm_nonneg _)),
    fun hM z hz1 hz2 ↦ ?_⟩
  exact (norm_coupledPowerDerivL_le hh_meas hMh_nn hMh hr hs hM z hz1 hz2).trans_eq (by ring)

omit [NeZero N] in
private lemma abs_sub_add_sub_le_of_bounds
    {p lam mu a1 a2 b1 b2 c A1 A2 B1 B2 C : ℝ} (hp : 0 ≤ p)
    (ha1 : |a1| ≤ A1) (ha2 : |a2| ≤ A2)
    (hb1 : |b1| ≤ B1) (hb2 : |b2| ≤ B2) (hc : |c| ≤ C) :
    |p * (a1 + a2) - (lam * b1 + mu * b2) - c| ≤
      p * (A1 + A2) + (|lam| * B1 + |mu| * B2) + C := by
  have h1 : |p * (a1 + a2) - (lam * b1 + mu * b2) - c| ≤
      p * (|a1| + |a2|) + (|lam| * |b1| + |mu| * |b2|) + |c| :=
    calc |p * (a1 + a2) - (lam * b1 + mu * b2) - c|
        ≤ |p * (a1 + a2) - (lam * b1 + mu * b2)| + |c| := abs_sub _ _
      _ ≤ (|p * (a1 + a2)| + |lam * b1 + mu * b2|) + |c| :=
          add_le_add (abs_sub _ _) le_rfl
      _ ≤ p * (|a1| + |a2|) + (|lam| * |b1| + |mu| * |b2|) + |c| := by
          rw [abs_mul, abs_of_nonneg hp]
          refine add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (abs_add_le a1 a2) hp)
            ((abs_add_le (lam * b1) (mu * b2)).trans (by rw [abs_mul, abs_mul]))) le_rfl
  exact h1.trans (by gcongr)

private lemma norm_nehariPsiDerivL_apply_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ)
    [hFactQ : Fact (1 ≤ ENNReal.ofReal q)]
    [hFactRS : Fact (1 ≤ ENNReal.ofReal (r + s))]
    {B₁ Eq Ers Cf Cg Ch : ℝ} (hB₁ : 0 < B₁) (hEq_nn : 0 ≤ Eq) (hErs_nn : 0 ≤ Ers)
    (hCf_nn : 0 ≤ Cf) (hCg_nn : 0 ≤ Cg) (hCh_nn : 0 ≤ Ch)
    (hEq : ∀ u : W1p0 m Ω (ENNReal.ofReal p),
      ‖subcriticalEmb m hΩ p q (IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs) u‖ ≤
        Eq * ‖u‖)
    (hErs : ∀ u : W1p0 m Ω (ENNReal.ofReal p),
      ‖subcriticalEmb m hΩ p (r + s) hsub_rs u‖ ≤ Ers * ‖u‖)
    (hCf : ∀ {M : ℝ}, 0 ≤ M →
      ∀ z : Lp ℝ (ENNReal.ofReal q) (m.restrict Ω), ‖z‖ ≤ M →
        ‖weightedPowerDerivL
          (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf).1
          (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf).2 hq z‖ ≤
          Cf * M ^ (q - 1))
    (hCg : ∀ {M : ℝ}, 0 ≤ M →
      ∀ z : Lp ℝ (ENNReal.ofReal q) (m.restrict Ω), ‖z‖ ≤ M →
        ‖weightedPowerDerivL
          (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg).1
          (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg).2 hq z‖ ≤
          Cg * M ^ (q - 1))
    (hCh : ∀ {M : ℝ}, 0 ≤ M →
      ∀ z : Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω) ×
            Lp ℝ (ENNReal.ofReal (r + s)) (m.restrict Ω),
        ‖z.1‖ ≤ M → ‖z.2‖ ≤ M →
        ‖coupledPowerDerivL
          (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh).1
          (aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh).2 hr hs z‖ ≤
          Ch * M ^ (r + s - 1))
    {uv : SystemSobolevSpace m Ω p} (huv : ‖uv‖ ≤ B₁) (w : SystemSobolevSpace m Ω p) :
    ‖nehariPsiDerivL hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv w‖ ≤
      (2 * p * B₁ ^ (p - 1) +
        (|lam| * (Cf * (Eq * B₁) ^ (q - 1)) + |mu| * (Cg * (Eq * B₁) ^ (q - 1))) * Eq +
        Ch * (Ers * B₁) ^ (r + s - 1) * (2 * Ers)) * ‖w‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub_q : IsSubcriticalExponent N p q :=
    IsSubcriticalExponent.mono (by linarith : q ≤ r + s) hsub_rs
  let embQ := subcriticalEmb m hΩ p q hsub_q
  let embRS := subcriticalEmb m hΩ p (r + s) hsub_rs
  let hf_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  let hg_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  let hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  have hu1 : ‖uv.1‖ ≤ B₁ := (norm_fst_le uv).trans huv
  have hu2 : ‖uv.2‖ ≤ B₁ := (norm_snd_le uv).trans huv
  have hw1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have hw2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have h1 : |pLaplacePairingW1p0L hp uv.1 w.1| ≤ B₁ ^ (p - 1) * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖pLaplacePairingW1p0L hp uv.1 w.1‖
        ≤ ‖pLaplacePairingW1p0L hp uv.1‖ * ‖w.1‖ := (pLaplacePairingW1p0L hp uv.1).le_opNorm w.1
      _ ≤ B₁ ^ (p - 1) * ‖w‖ :=
          mul_le_mul (norm_pLaplacePairingW1p0L_le hp hB₁.le uv.1 hu1) hw1
            (norm_nonneg _) (Real.rpow_nonneg hB₁.le _)
  have h2 : |pLaplacePairingW1p0L hp uv.2 w.2| ≤ B₁ ^ (p - 1) * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖pLaplacePairingW1p0L hp uv.2 w.2‖
        ≤ ‖pLaplacePairingW1p0L hp uv.2‖ * ‖w.2‖ := (pLaplacePairingW1p0L hp uv.2).le_opNorm w.2
      _ ≤ B₁ ^ (p - 1) * ‖w‖ :=
          mul_le_mul (norm_pLaplacePairingW1p0L_le hp hB₁.le uv.2 hu2) hw2
            (norm_nonneg _) (Real.rpow_nonneg hB₁.le _)
  have h3 : |weightedPowerDerivL hf_b.1 hf_b.2 hq (embQ uv.1) (embQ w.1)| ≤
      Cf * (Eq * B₁) ^ (q - 1) * (Eq * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    have hq_nn : 0 ≤ Cf * (Eq * B₁) ^ (q - 1) :=
      mul_nonneg hCf_nn (Real.rpow_nonneg (mul_nonneg hEq_nn hB₁.le) _)
    have he1 : ‖embQ uv.1‖ ≤ Eq * B₁ :=
      (hEq uv.1).trans (mul_le_mul_of_nonneg_left hu1 hEq_nn)
    have hew : ‖embQ w.1‖ ≤ Eq * ‖w‖ :=
      (hEq w.1).trans (mul_le_mul_of_nonneg_left hw1 hEq_nn)
    calc ‖weightedPowerDerivL hf_b.1 hf_b.2 hq (embQ uv.1) (embQ w.1)‖
        ≤ ‖weightedPowerDerivL hf_b.1 hf_b.2 hq (embQ uv.1)‖ * ‖embQ w.1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Cf * (Eq * B₁) ^ (q - 1)) * (Eq * ‖w‖) :=
          mul_le_mul (hCf (mul_nonneg hEq_nn hB₁.le) _ he1) hew (norm_nonneg _) hq_nn
  have h4 : |weightedPowerDerivL hg_b.1 hg_b.2 hq (embQ uv.2) (embQ w.2)| ≤
      Cg * (Eq * B₁) ^ (q - 1) * (Eq * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    have hq_nn : 0 ≤ Cg * (Eq * B₁) ^ (q - 1) :=
      mul_nonneg hCg_nn (Real.rpow_nonneg (mul_nonneg hEq_nn hB₁.le) _)
    have he2 : ‖embQ uv.2‖ ≤ Eq * B₁ :=
      (hEq uv.2).trans (mul_le_mul_of_nonneg_left hu2 hEq_nn)
    have hew : ‖embQ w.2‖ ≤ Eq * ‖w‖ :=
      (hEq w.2).trans (mul_le_mul_of_nonneg_left hw2 hEq_nn)
    calc ‖weightedPowerDerivL hg_b.1 hg_b.2 hq (embQ uv.2) (embQ w.2)‖
        ≤ ‖weightedPowerDerivL hg_b.1 hg_b.2 hq (embQ uv.2)‖ * ‖embQ w.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Cg * (Eq * B₁) ^ (q - 1)) * (Eq * ‖w‖) :=
          mul_le_mul (hCg (mul_nonneg hEq_nn hB₁.le) _ he2) hew (norm_nonneg _) hq_nn
  have h5 : |coupledPowerDerivL hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2)
        (embRS w.1, embRS w.2)| ≤
      Ch * (Ers * B₁) ^ (r + s - 1) * (2 * Ers) * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    have hrs_nn : 0 ≤ Ch * (Ers * B₁) ^ (r + s - 1) :=
      mul_nonneg hCh_nn (Real.rpow_nonneg (mul_nonneg hErs_nn hB₁.le) _)
    have hers1 : ‖embRS uv.1‖ ≤ Ers * B₁ :=
      (hErs uv.1).trans (mul_le_mul_of_nonneg_left hu1 hErs_nn)
    have hers2 : ‖embRS uv.2‖ ≤ Ers * B₁ :=
      (hErs uv.2).trans (mul_le_mul_of_nonneg_left hu2 hErs_nn)
    have hersw : ‖(embRS w.1, embRS w.2)‖ ≤ 2 * Ers * ‖w‖ := by
      have hprod : ‖(embRS w.1, embRS w.2)‖ ≤ ‖embRS w.1‖ + ‖embRS w.2‖ :=
        (Prod.norm_def _).trans_le (max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _)))
      have ha := (hErs w.1).trans (mul_le_mul_of_nonneg_left hw1 hErs_nn)
      have hb := (hErs w.2).trans (mul_le_mul_of_nonneg_left hw2 hErs_nn)
      linarith only [hprod, ha, hb]
    calc ‖coupledPowerDerivL hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2) (embRS w.1, embRS w.2)‖
        ≤ ‖coupledPowerDerivL hh_b.1 hh_b.2 hr hs (embRS uv.1, embRS uv.2)‖ *
            ‖(embRS w.1, embRS w.2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Ch * (Ers * B₁) ^ (r + s - 1)) * (2 * Ers * ‖w‖) :=
          mul_le_mul (hCh (mul_nonneg hErs_nn hB₁.le) _ hers1 hers2) hersw
            (norm_nonneg _) hrs_nn
      _ = Ch * (Ers * B₁) ^ (r + s - 1) * (2 * Ers) * ‖w‖ := by ring
  rw [nehariPsiDerivL_apply (hFactQ := hFactQ) (hFactRS := hFactRS), Real.norm_eq_abs]
  exact (abs_sub_add_sub_le_of_bounds hp0.le h1 h2 h3 h4 h5).trans_eq (by ring)

/-- Uniform operator-norm bound on `fderiv ℝ (nehariPsi ...)` over norm-bounded sets in
`W^{1,p}_0(Ω, m)^2`. -/
theorem exists_bound_norm_fderiv_nehariPsi
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g h : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hg : ContinuousOn g (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (hh : ContinuousOn h (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {p q r s : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) (hq : 1 < q) (hqp : q < p)
    (hr : 1 < r) (hs : 1 < s) (hprs : p < r + s)
    (hsub_rs : IsSubcriticalExponent N p (r + s)) (lam mu : ℝ) (B : ℝ) :
    ∃ Mψ > 0, ∀ uv : SystemSobolevSpace m Ω p,
      ‖uv‖ ≤ B → ‖fderiv ℝ (nehariPsi f g h p q r s lam mu) uv‖ ≤ Mψ := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [ENNReal.one_le_ofReal]; exact hq.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (r + s)) :=
    ⟨by rw [ENNReal.one_le_ofReal]; linarith only [hr, hs]⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub_q : IsSubcriticalExponent N p q :=
    IsSubcriticalExponent.mono (by linarith only [hqp, hprs]) hsub_rs
  have hf_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hf
  have hg_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hg
  have hh_b := aeMeasurable_and_bdd_of_continuousOn_closure (m := m) hΩ hh
  rcases exists_norm_weightedPowerDerivL_le hf_b.1 hf_b.2 hq with ⟨Cf, hCf_nn, hCf⟩
  rcases exists_norm_weightedPowerDerivL_le hg_b.1 hg_b.2 hq with ⟨Cg, hCg_nn, hCg⟩
  rcases exists_norm_coupledPowerDerivL_le hh_b.1 hh_b.2 hr hs with ⟨Ch, hCh_nn, hCh⟩
  let B₁ : ℝ := max B 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hB_le : B ≤ B₁ := le_max_left B 1
  let Eq : ℝ := ‖subcriticalEmb m hΩ p q hsub_q‖
  have hEq_nn : 0 ≤ Eq := norm_nonneg _
  have hEq : ∀ u : W1p0 m Ω (ENNReal.ofReal p),
      ‖subcriticalEmb m hΩ p q hsub_q u‖ ≤ Eq * ‖u‖ :=
    fun u ↦ (subcriticalEmb m hΩ p q hsub_q).le_opNorm u
  let Ers : ℝ := ‖subcriticalEmb m hΩ p (r + s) hsub_rs‖
  have hErs_nn : 0 ≤ Ers := norm_nonneg _
  have hErs : ∀ u : W1p0 m Ω (ENNReal.ofReal p),
      ‖subcriticalEmb m hΩ p (r + s) hsub_rs u‖ ≤ Ers * ‖u‖ :=
    fun u ↦ (subcriticalEmb m hΩ p (r + s) hsub_rs).le_opNorm u
  have h1 : 0 ≤ 2 * p * B₁ ^ (p - 1) :=
    mul_nonneg (mul_nonneg zero_le_two hp0.le) (Real.rpow_nonneg hB₁_pos.le _)
  have h2 : 0 ≤ (|lam| * (Cf * (Eq * B₁) ^ (q - 1)) +
      |mu| * (Cg * (Eq * B₁) ^ (q - 1))) * Eq :=
    mul_nonneg (add_nonneg
      (mul_nonneg (abs_nonneg _) (mul_nonneg hCf_nn (Real.rpow_nonneg
        (mul_nonneg hEq_nn hB₁_pos.le) _)))
      (mul_nonneg (abs_nonneg _) (mul_nonneg hCg_nn (Real.rpow_nonneg
        (mul_nonneg hEq_nn hB₁_pos.le) _)))) hEq_nn
  have h3 : 0 ≤ Ch * (Ers * B₁) ^ (r + s - 1) * (2 * Ers) :=
    mul_nonneg (mul_nonneg hCh_nn (Real.rpow_nonneg (mul_nonneg hErs_nn hB₁_pos.le) _))
      (mul_nonneg zero_le_two hErs_nn)
  let Mψ₀ : ℝ := 2 * p * B₁ ^ (p - 1) +
      (|lam| * (Cf * (Eq * B₁) ^ (q - 1)) + |mu| * (Cg * (Eq * B₁) ^ (q - 1))) * Eq +
      Ch * (Ers * B₁) ^ (r + s - 1) * (2 * Ers)
  have hMψ₀_nn : 0 ≤ Mψ₀ := add_nonneg (add_nonneg h1 h2) h3
  refine ⟨Mψ₀ + 1, add_pos_of_nonneg_of_pos hMψ₀_nn zero_lt_one, fun uv huv ↦ ?_⟩
  rw [(hasFDerivAt_nehariPsi hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu uv).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hMψ₀_nn zero_le_one) fun w ↦ ?_
  have hw_le := norm_nehariPsiDerivL_apply_le hΩ hf hg hh hp hq hqp hr hs hprs hsub_rs lam mu
    hB₁_pos hEq_nn hErs_nn hCf_nn hCg_nn hCh_nn hEq hErs hCf hCg hCh (huv.trans hB_le) w
  exact hw_le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg w))

/-- Poincaré norm bound on `SystemSobolevSpace m Ω p`: there exists `C > 0` depending only on `Ω`
and `p` such that `‖uv‖ ≤ C * pGradNorm p uv` for all `uv : SystemSobolevSpace m Ω p`. -/
theorem norm_le_of_pGradNorm_le
    {m : Measure (EuclideanSpace ℝ (Fin N))} [m.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p) :
    ∃ C > 0, ∀ uv : SystemSobolevSpace m Ω p,
      ‖uv‖ ≤ C * pGradNorm p uv := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    have hp0 : 0 < p := zero_lt_one.trans hp
    obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
    have hR1 : 0 ≤ max R 1 := zero_le_one.trans (le_max_right R 1)
    have hball := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
    refine ⟨1 + 2 * max R 1, by positivity, fun uv ↦ ?_⟩
    have hn_nn : 0 ≤ pGradNorm p uv := pGradNorm_nonneg p uv
    have hpow_p : pGradNormPow p uv = (pGradNorm p uv) ^ p := by
      rw [pGradNorm_def, ← Real.rpow_mul (pGradNormPow_nonneg p uv), one_div_mul_cancel hp0.ne',
        Real.rpow_one]
    have hcomp (u : W1p0 m Ω (ENNReal.ofReal p))
        (hg : ‖W1p.gradient u.1‖ ^ p ≤ (pGradNorm p uv) ^ p) :
        ‖u‖ ≤ (1 + 2 * max R 1) * pGradNorm p uv := by
      have hg_le : ‖W1p.gradient u.1‖ ≤ pGradNorm p uv := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hg (one_div_pos.mpr hp0).le
        rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hn_nn,
          mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h
      have hpoin : ‖W1p.value (mu := m) u.1‖ ≤ 2 * max R 1 * ‖W1p.gradient u.1‖ := by
        have hm : m = Measure.addHaarScalarFactor m volume • volume :=
          Measure.isAddLeftInvariant_eq_smul m volume
        set c : ℝ≥0 := Measure.addHaarScalarFactor m volume
        have hc_pos : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume
        have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_pos.ne'
        have hp_ne_zero : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
        have hclosedL : IsClosed {v : W1p m Ω (ENNReal.ofReal p) |
            ‖W1p.valueL v‖ ≤ 2 * max R 1 * ‖W1p.gradientL v‖} :=
          isClosed_le (W1p.valueL (mu := m) (Omega := Ω) (p := ENNReal.ofReal p)).continuous.norm
            ((W1p.gradientL (mu := m) (Omega := Ω)
              (p := ENNReal.ofReal p)).continuous.norm.const_mul _)
        have hclosed : IsClosed {v : W1p m Ω (ENNReal.ofReal p) |
            ‖W1p.value (mu := m) v‖ ≤ 2 * max R 1 * ‖W1p.gradient v‖} := by
          simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosedL
        refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
        have hvol : ‖testFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ ≤
            2 * max R 1 * ‖gradientTestFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ := by
          simpa only [W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ] using
            (supportsPPoincare_iff.mp
              (supportsPPoincare_of_subset_ball (p := ENNReal.ofReal p) hR1 hball)).2
              (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
        have hscale_val : ‖testFunctionLp (mu := m) (ENNReal.ofReal p) φ‖ =
            (c : ℝ) ^ (1 / p) * ‖testFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ := by
          have hsmul := eLpNorm_smul_measure_of_ne_zero (p := ENNReal.ofReal p) hc_enn
            (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            (f := (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          rw [Lp.norm_def, Lp.norm_def,
            eLpNorm_congr_ae (testFunctionLp_apply_ae (mu := m) (ENNReal.ofReal p) φ),
            eLpNorm_congr_ae (testFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ),
            hm, Measure.restrict_smul, ENNReal.smul_def, hsmul, smul_eq_mul,
            ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
          congr 4
          simp [ENNReal.toReal_ofReal hp0.le]
        have hscale_grad : ‖gradientTestFunctionLp (mu := m) (ENNReal.ofReal p) φ‖ =
            (c : ℝ) ^ (1 / p) * ‖gradientTestFunctionLp (mu := volume) (ENNReal.ofReal p) φ‖ := by
          have hsmul := eLpNorm_smul_measure_of_ne_zero (p := ENNReal.ofReal p) hc_enn
            (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            (f := _root_.gradient (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
          rw [Lp.norm_def, Lp.norm_def,
            eLpNorm_congr_ae (gradientTestFunctionLp_apply_ae (mu := m) (ENNReal.ofReal p) φ),
            eLpNorm_congr_ae (gradientTestFunctionLp_apply_ae (mu := volume) (ENNReal.ofReal p) φ),
            hm, Measure.restrict_smul, ENNReal.smul_def, hsmul, smul_eq_mul,
            ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
          congr 4
          simp [ENNReal.toReal_ofReal hp0.le]
        change ‖W1p.value (W1p.ofTestFunctionₗ m Ω (ENNReal.ofReal p) φ)‖ ≤
          2 * max R 1 * ‖W1p.gradient (W1p.ofTestFunctionₗ m Ω (ENNReal.ofReal p) φ)‖
        rw [W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ, hscale_val, hscale_grad]
        linarith [mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg c.coe_nonneg (1 / p))]
      have hnorm_eq : ‖u‖ = ‖u.1‖ := rfl
      rw [hnorm_eq]
      have h1 : ‖u.1‖ ≤ (1 + 2 * max R 1) * ‖W1p.gradient u.1‖ := by
        linarith [W1p.norm_le_norm_value_add_norm_gradient u.1]
      exact h1.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
    have hg1 : ‖W1p.gradient uv.1.1‖ ^ p ≤ (pGradNorm p uv) ^ p := by
      rw [← hpow_p, pGradNormPow_def]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    have hg2 : ‖W1p.gradient uv.2.1‖ ^ p ≤ (pGradNorm p uv) ^ p := by
      rw [← hpow_p, pGradNormPow_def]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Prod.norm_def]
    exact max_le (hcomp uv.1 hg1) (hcomp uv.2 hg2)

end PalaisSmaleBounds

end Papers.arxiv_2511_21447
