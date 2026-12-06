module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.BoundedVariationDiff

import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cube Averages and Lebesgue Differentiation for Integrable Functions

This module defines the cube integral average `cubeAvg`, establishes $L^1$ convergence of cube
averages via translation continuity in $L^1(\mathbb{R}^n)$ and Fubini's theorem, and deduces the
multivariate Lebesgue differentiation theorem for integrable functions.

## Main declarations

* `Papers.arxiv_2505_01300.cubeAvg`,
  `Papers.arxiv_2505_01300.cubeAvg_def`,
  `Papers.arxiv_2505_01300.cubeAvg_zero`,
  `Papers.arxiv_2505_01300.integrableOn_cubeAvg`.
* `Papers.arxiv_2505_01300.tendsto_integral_abs_cubeAvg_sub`,
  `Papers.arxiv_2505_01300.tendsto_integral_abs_cubeAvg_indicator_sub`.
* `Papers.arxiv_2505_01300.ae_hasJointDerivAt_integral`,
  `Papers.arxiv_2505_01300.ae_jointDeriv_integral_eq`.

## Source correspondence

Formalized from `main.tex` (Section 1, Corollary 1.8 at
lines 187–192; Appendix A.1, Lemma A.1 and Proof of Corollary 1.8 at lines 908–982).
-/

public section

open Filter Set MeasureTheory
open scoped Topology ENNReal Function DomAddAct

namespace Papers.arxiv_2505_01300

section CubeAverage

variable {n : ℕ}

/-! ### Cube averages and $L^1$ convergence -/

/-- Normalized integral average of `f : (Fin n → ℝ) → ℝ` over the closed cube
`Icc x (x + fun _ ↦ h)` of side length `h`. -/
noncomputable def cubeAvg (f : (Fin n → ℝ) → ℝ) (h : ℝ) (x : Fin n → ℝ) : ℝ :=
  (h ^ n)⁻¹ * ∫ u in Icc x (x + fun _ ↦ h), f u

theorem cubeAvg_def (f : (Fin n → ℝ) → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    cubeAvg f h x = (h ^ n)⁻¹ * ∫ u in Icc x (x + fun _ ↦ h), f u := by
  rw [cubeAvg]

@[simp, grind =]
theorem cubeAvg_zero (h : ℝ) (x : Fin n → ℝ) :
    cubeAvg (0 : (Fin n → ℝ) → ℝ) h x = 0 := by
  simp [cubeAvg_def]

private lemma tendsto_integral_abs_add_sub {g : (Fin n → ℝ) → ℝ} (hg : Integrable g volume) :
    Tendsto (fun v : Fin n → ℝ ↦ ∫ x, |g (x + v) - g x|) (𝓝 0) (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hmem : MemLp g 1 (volume : Measure (Fin n → ℝ)) := memLp_one_iff_integrable.mpr hg
  let G : Lp ℝ 1 (volume : Measure (Fin n → ℝ)) := hmem.toLp g
  have hcont : Continuous (fun v : Fin n → ℝ ↦ DomAddAct.mk v +ᵥ G) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have htend_dist : Tendsto (fun v : Fin n → ℝ ↦ dist (DomAddAct.mk v +ᵥ G) G) (𝓝 0) (𝓝 0) := by
    have h0 : DomAddAct.mk (0 : Fin n → ℝ) +ᵥ G = G := by simp
    simpa only [h0, dist_self] using (hcont.tendsto 0).dist (tendsto_const_nhds (x := G))
  refine htend_dist.congr fun v ↦ ?_
  rw [L1.dist_eq_integral_dist]
  have hae₁ : (↑(DomAddAct.mk v +ᵥ G) : (Fin n → ℝ) → ℝ) =ᵐ[volume] fun x ↦ g (x + v) := by
    filter_upwards [DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk v) G,
      (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp]
      with x hx₁ hx₂
    have hsym : (DomAddAct.mk.symm (DomAddAct.mk v) +ᵥ x) = x + v := by
      simp [vadd_eq_add, add_comm]
    rw [hx₁, hsym]
    exact hx₂
  refine integral_congr_ae ?_
  filter_upwards [hae₁, hmem.coeFn_toLp] with x hx₁ hx₂
  rw [hx₁, hx₂, Real.dist_eq]

private lemma volume_Icc_zero_const {h : ℝ} (hh : 0 ≤ h) :
    volume (Icc (0 : Fin n → ℝ) (fun _ ↦ h)) = ENNReal.ofReal (h ^ n) := by
  rw [Real.volume_Icc_pi]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow hh]

private lemma volume_real_Icc_zero_const {h : ℝ} (hh : 0 ≤ h) :
    volume.real (Icc (0 : Fin n → ℝ) (fun _ ↦ h)) = h ^ n := by
  rw [measureReal_def, volume_Icc_zero_const hh, ENNReal.toReal_ofReal (pow_nonneg hh n)]

private lemma setIntegral_Icc_add_const_eq (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (h : ℝ) :
    ∫ u in Icc x (x + fun _ ↦ h), g u =
      ∫ v in Icc (0 : Fin n → ℝ) (fun _ ↦ h), g (x + v) := by
  have hpt : (fun v : Fin n → ℝ ↦ (Icc (0 : Fin n → ℝ) (fun _ ↦ h)).indicator
        (fun w ↦ g (x + w)) v) =
      fun v ↦ (Icc x (x + fun _ ↦ h)).indicator g (x + v) := by
    ext v
    have hmem_iff : v ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ h) ↔ x + v ∈ Icc x (x + fun _ ↦ h) := by
      simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.add_apply]
      constructor <;> rintro ⟨h1, h2⟩ <;>
        exact ⟨fun i ↦ by linarith [h1 i], fun i ↦ by linarith [h2 i]⟩
    by_cases hv : v ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ h)
    · rw [indicator_of_mem hv, indicator_of_mem (hmem_iff.mp hv)]
    · rw [indicator_of_notMem hv, indicator_of_notMem (hmem_iff.not.mp hv)]
  calc
    ∫ u in Icc x (x + fun _ ↦ h), g u
        = ∫ u, (Icc x (x + fun _ ↦ h)).indicator g u := (integral_indicator measurableSet_Icc).symm
    _ = ∫ v, (Icc x (x + fun _ ↦ h)).indicator g (x + v) :=
      (integral_add_left_eq_self (fun u ↦ (Icc x (x + fun _ ↦ h)).indicator g u) x).symm
    _ = ∫ v, (Icc (0 : Fin n → ℝ) (fun _ ↦ h)).indicator (fun w ↦ g (x + w)) v := by rw [← hpt]
    _ = ∫ v in Icc (0 : Fin n → ℝ) (fun _ ↦ h), g (x + v) := integral_indicator measurableSet_Icc

private lemma integrable_add_prod_restrict {g : (Fin n → ℝ) → ℝ} (hg : Integrable g volume)
    (a b : Fin n → ℝ) (h : ℝ) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g (p.1 + p.2))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0 : Fin n → ℝ) (fun _ ↦ h)))) := by
  let Q : Set (Fin n → ℝ) := Icc (0 : Fin n → ℝ) (fun _ ↦ h)
  have hQ_lt : volume Q < ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have : Fact (volume Q < ⊤) := ⟨hQ_lt⟩
  let μ₂ := volume.restrict Q
  have hcomp : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g (p.1 + p.2))
      (μ₂.prod volume) := by
    have hmp := measurePreserving_prod_add μ₂ (volume : Measure (Fin n → ℝ))
    exact (hmp.integrable_comp_emb
      (MeasurableEquiv.shearAddRight (Fin n → ℝ)).measurableEmbedding).mpr (hg.comp_snd μ₂)
  have hswap : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ g (p.1 + p.2))
      (volume.prod μ₂) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, add_comm] using hcomp.swap
  exact hswap.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

/-- If `g` is globally integrable on `Fin n → ℝ`, then `cubeAvg g h` is integrable on every
closed rectangle `Icc a b`. -/
theorem integrableOn_cubeAvg {g : (Fin n → ℝ) → ℝ} (hg : Integrable g volume)
    (a b : Fin n → ℝ) (h : ℝ) :
    IntegrableOn (cubeAvg g h) (Icc a b) volume := by
  have hprod := integrable_add_prod_restrict hg a b h
  have hint := hprod.integral_prod_left.const_mul (h ^ n)⁻¹
  refine hint.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [cubeAvg_def, setIntegral_Icc_add_const_eq]

/-- **$L^1$ convergence of cube averages** for globally integrable functions: as $h \to 0^+$,
`∫ x in Icc a b, |cubeAvg g h x - g x|` tends to `0`. -/
theorem tendsto_integral_abs_cubeAvg_sub {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g volume) (a b : Fin n → ℝ) :
    Tendsto (fun h : ℝ ↦ ∫ x in Icc a b, |cubeAvg g h x - g x|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_l1 := Metric.tendsto_nhds.mp (tendsto_integral_abs_add_sub hg) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp h_l1
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨hh_pos, hh_lt⟩
  let Q : Set (Fin n → ℝ) := Icc (0 : Fin n → ℝ) (fun _ ↦ h)
  have hQ_lt : volume Q < ⊤ := by
    rw [volume_Icc_zero_const hh_pos.le]
    exact ENNReal.ofReal_lt_top
  have hIcc_lt : volume (Icc a b) < ⊤ := by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  have : Fact (volume Q < ⊤) := ⟨hQ_lt⟩
  have : Fact (volume (Icc a b) < ⊤) := ⟨hIcc_lt⟩
  let μ₁ := volume.restrict (Icc a b)
  let μ₂ := volume.restrict Q
  have hpow_pos : 0 < h ^ n := pow_pos hh_pos n
  have hpt_le : ∀ x : Fin n → ℝ,
      |cubeAvg g h x - g x| ≤ (h ^ n)⁻¹ * ∫ v in Q, |g (x + v) - g x| := by
    intro x
    have hsub_eq : cubeAvg g h x - g x = (h ^ n)⁻¹ * ∫ v in Q, (g (x + v) - g x) := by
      have hx_int : IntegrableOn (fun v ↦ g (x + v)) Q volume :=
        (hg.comp_add_left x).integrableOn
      have hc_int : IntegrableOn (fun _ : Fin n → ℝ ↦ g x) Q volume := integrableOn_const
      rw [cubeAvg_def, setIntegral_Icc_add_const_eq, integral_sub hx_int hc_int,
        setIntegral_const, smul_eq_mul, volume_real_Icc_zero_const hh_pos.le, mul_sub,
        inv_mul_cancel_left₀ hpow_pos.ne']
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hpow_pos)]
    gcongr
    exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
  have hdiff_prod : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ |g (p.1 + p.2) - g p.1|)
      (μ₁.prod μ₂) :=
    ((integrable_add_prod_restrict hg a b h).sub (hg.integrableOn.comp_fst μ₂)).abs
  have hlhs_int : Integrable (fun x ↦ |cubeAvg g h x - g x|) μ₁ :=
    ((integrableOn_cubeAvg hg a b h).sub hg.integrableOn).abs
  have hrhs_int : Integrable (fun x ↦ (h ^ n)⁻¹ * ∫ v in Q, |g (x + v) - g x|) μ₁ :=
    hdiff_prod.integral_prod_left.const_mul _
  have hslice_le : ∀ v ∈ Q, ∫ x in Icc a b, |g (x + v) - g x| ≤ ε / 2 := by
    intro v hv
    have hv_dist : dist v 0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      rw [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg (hv.1 i)]
      exact (hv.2 i).trans_lt hh_lt
    have hv_glob : ∫ x, |g (x + v) - g x| < ε / 2 := by
      have hd := hδ_spec hv_dist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
      exact hd
    have hv_int : Integrable (fun x ↦ |g (x + v) - g x|) volume :=
      ((hg.comp_add_right v).sub hg).abs
    exact (setIntegral_le_integral hv_int (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hv_glob.le
  have hnonneg : 0 ≤ ∫ x in Icc a b, |cubeAvg g h x - g x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hub : ∫ x in Icc a b, |cubeAvg g h x - g x| ≤ ε / 2 := by
    calc
      ∫ x in Icc a b, |cubeAvg g h x - g x|
          ≤ ∫ x in Icc a b, (h ^ n)⁻¹ * ∫ v in Q, |g (x + v) - g x| :=
        integral_mono hlhs_int hrhs_int hpt_le
      _ = (h ^ n)⁻¹ * ∫ x in Icc a b, ∫ v in Q, |g (x + v) - g x| := integral_const_mul _ _
      _ = (h ^ n)⁻¹ * ∫ v in Q, ∫ x in Icc a b, |g (x + v) - g x| := by
        rw [integral_integral_swap hdiff_prod]
      _ ≤ (h ^ n)⁻¹ * ∫ _ in Q, (ε / 2) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hdiff_prod.integral_prod_right integrableOn_const
            measurableSet_Icc hslice_le)
          (inv_nonneg.mpr hpow_pos.le)
      _ = ε / 2 := by
        rw [setIntegral_const, smul_eq_mul, volume_real_Icc_zero_const hh_pos.le,
          inv_mul_cancel_left₀ hpow_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hub.trans_lt (half_lt_self hε)

/-- **$L^1$ convergence of cube averages** on `Icc a b`: for `f` integrable on `Icc a b` extended
by zero outside `Icc a b`, `∫ x in Icc a b, |cubeAvg ((Icc a b).indicator f) h x - f x|` tends to
`0` as $h \to 0^+$. -/
theorem tendsto_integral_abs_cubeAvg_indicator_sub {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : IntegrableOn f (Icc a b) volume) :
    Tendsto (fun h : ℝ ↦ ∫ x in Icc a b, |cubeAvg ((Icc a b).indicator f) h x - f x|)
      (𝓝[>] 0) (𝓝 0) := by
  have hg : Integrable ((Icc a b).indicator f) volume := hf.integrable_indicator measurableSet_Icc
  refine (tendsto_integral_abs_cubeAvg_sub hg a b).congr fun h ↦ ?_
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  rw [indicator_of_mem hx]

end CubeAverage

section L1Differentiation

variable {n : ℕ}

/-! ### Lebesgue differentiation theorem for integrable functions -/

private lemma tendsto_inv_add_one :
    Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun k ↦ div_pos one_pos (by positivity)⟩
  have hnat : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat

/-- **Lebesgue differentiation theorem for integrable functions**: for any function
`f : (Fin n → ℝ) → ℝ` integrable on `Icc a b`, the indefinite rectangle integral
`y ↦ ∫ u in Icc a y, f u` has joint derivative `f x` at almost every `x ∈ Icc a b`. -/
theorem ae_hasJointDerivAt_integral {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      HasJointDerivAt (fun y ↦ ∫ u in Icc a y, f u) (f x) x := by
  by_cases hab : a ≤ b
  · let g : (Fin n → ℝ) → ℝ := (Icc a b).indicator f
    have hg : Integrable g volume := hf.integrable_indicator measurableSet_Icc
    let gPos : (Fin n → ℝ) → ℝ := fun u ↦ max (g u) 0
    let gNeg : (Fin n → ℝ) → ℝ := fun u ↦ max (-g u) 0
    have hgPos : Integrable gPos volume := hg.pos_part
    have hgNeg : Integrable gNeg volume := hg.neg_part
    have hg_decomp : ∀ u, g u = gPos u - gNeg u := fun u ↦ by
      dsimp only [gPos, gNeg]
      rcases le_total 0 (g u) with hu | hu
      · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), sub_zero]
      · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), zero_sub, neg_neg]
    let GPos : (Fin n → ℝ) → ℝ := fun y ↦ ∫ u in Icc a y, gPos u
    let GNeg : (Fin n → ℝ) → ℝ := fun y ↦ ∫ u in Icc a y, gNeg u
    let G : (Fin n → ℝ) → ℝ := fun y ↦ ∫ u in Icc a y, g u
    have hGPos_mono : IsJointMonotoneOn GPos (Icc a b) :=
      isJointMonotoneOn_setIntegral_Icc hgPos (ae_of_all _ fun _ ↦ le_max_right _ _) a b
    have hGNeg_mono : IsJointMonotoneOn GNeg (Icc a b) :=
      isJointMonotoneOn_setIntegral_Icc hgNeg (ae_of_all _ fun _ ↦ le_max_right _ _) a b
    have hG_eq_sub : G = GPos - GNeg := by
      ext y
      dsimp only [G, GPos, GNeg, Pi.sub_apply]
      have hfn : g = gPos - gNeg := funext hg_decomp
      rw [hfn]
      exact integral_sub hgPos.integrableOn hgNeg.integrableOn
    have hG_diff : ∀ᵐ x ∂(volume.restrict (Icc a b)), JointDifferentiableAt G x := by
      filter_upwards [hGPos_mono.ae_jointDifferentiableAt,
        hGNeg_mono.ae_jointDifferentiableAt] with x hx₁ hx₂
      rw [hG_eq_sub]
      exact hx₁.sub hx₂
    let μ := volume.restrict (Icc a b)
    let hSeq : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
    have hhSeq_pos : ∀ k, 0 < hSeq k := fun k ↦ div_pos one_pos (by positivity)
    have hl1_seq : Tendsto (fun k : ℕ ↦ ∫ x, |cubeAvg g (hSeq k) x - g x| ∂μ) atTop (𝓝 0) :=
      (tendsto_integral_abs_cubeAvg_sub hg a b).comp tendsto_inv_add_one
    have hel1_seq :
        Tendsto (fun k : ℕ ↦ eLpNorm (cubeAvg g (hSeq k) - g) 1 μ) atTop (𝓝 0) := by
      have hconv : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (∫ x, |cubeAvg g (hSeq k) x - g x| ∂μ))
          atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl1_seq
      refine hconv.congr fun k ↦ ?_
      have hd_int : Integrable (cubeAvg g (hSeq k) - g) μ :=
        (integrableOn_cubeAvg hg a b (hSeq k)).sub hg.integrableOn
      rw [eLpNorm_one_eq_lintegral_eNorm hd_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hd_int]
      rfl
    have hin_meas : TendstoInMeasure μ (fun k ↦ cubeAvg g (hSeq k)) atTop g :=
      tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hel1_seq
    obtain ⟨ns, hns_mono, hns_ae⟩ := hin_meas.exists_seq_tendsto_ae
    have hG_eqOn : EqOn G (fun y ↦ ∫ u in Icc a y, f u) (Icc a b) := by
      intro y hy
      dsimp only [G, g]
      rw [setIntegral_indicator measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc_right hy.2)]
    filter_upwards [ae_restrict_interior_Icc a b, hG_diff, hns_ae] with x hx_int hx_diff hx_lim
    have hx_mem : x ∈ Icc a b := interior_subset hx_int
    have hsub_tend : Tendsto (fun l ↦ hSeq (ns l)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_inv_add_one.comp hns_mono.tendsto_atTop
    have hG_seq :
        Tendsto (fun l : ℕ ↦ jointIncrement G x (x + fun _ ↦ hSeq (ns l)) / (hSeq (ns l)) ^ n)
          atTop (𝓝 (jointDeriv G x)) :=
      ((hasJointDerivAt_iff G (jointDeriv G x) x).mp hx_diff.hasJointDerivAt).comp hsub_tend
    have hseq_eq :
        (fun l : ℕ ↦ jointIncrement G x (x + fun _ ↦ hSeq (ns l)) / (hSeq (ns l)) ^ n) =
          fun l : ℕ ↦ cubeAvg g (hSeq (ns l)) x := by
      ext l
      have hle : x ≤ x + fun _ ↦ hSeq (ns l) := fun i ↦ by
        rw [Pi.add_apply]; exact le_add_of_nonneg_right (hhSeq_pos (ns l)).le
      dsimp only [Function.comp_apply, G]
      rw [jointIncrement_setIntegral_Icc hg hx_mem.1 hle, cubeAvg_def, div_eq_inv_mul]
    rw [hseq_eq] at hG_seq
    have hd_eq : jointDeriv G x = f x := by
      rw [tendsto_nhds_unique hG_seq hx_lim]
      dsimp only [g]
      rw [indicator_of_mem hx_mem]
    have hhasG : HasJointDerivAt G (f x) x := hd_eq ▸ hx_diff.hasJointDerivAt
    exact hhasG.congr_of_eqOn hG_eqOn hx_int
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- **Lebesgue differentiation theorem for integrable functions** (`jointDeriv` form): for any
`f : (Fin n → ℝ) → ℝ` integrable on `Icc a b`, `jointDeriv (fun y ↦ ∫ u in Icc a y, f u) x = f x`
for almost every `x ∈ Icc a b`. -/
theorem ae_jointDeriv_integral_eq {f : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      jointDeriv (fun y ↦ ∫ u in Icc a y, f u) x = f x := by
  filter_upwards [ae_hasJointDerivAt_integral hf] with x hx
  exact hx.jointDeriv_eq

end L1Differentiation

end Papers.arxiv_2505_01300
