module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.GlobalDissipative
public import Papers.arxiv_2509_01519.LevyDecomposition

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Well-Posedness, Interlacing Before First Large Jump, and Deterministic Stability `(A1-1)`

This module establishes global existence and uniqueness of càdlàg integral solutions
`forcedDelaySol` to `(1.1)`, `(2.2)`, and `(2.3)` under `(H1)`, `(H2)`, and the stability
balance conditions of Proposition 3.1, proves pathwise agreement $x^\xi_t = X^{\epsilon,\xi}_t$
for all $t < \tau^1_\epsilon$, and establishes global asymptotic stability `(A1-1)`
($\lim_{t \to \infty} \|X^\xi_t\|_r = 0$) under the equilibrium condition $f(0) = 0$
(`arXiv:2509.01519`, Section 3, Proposition 3.1).
-/

@[expose] public section

namespace Papers.arxiv_2509_01519

attribute [local instance] WeakDissipativeData.isProb_μ1 WeakDissipativeData.isProb_μ2

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section GlobalSolutions

variable {n : ℕ} {r : ℝ}

private lemma stronglyMeasurable_of_rightContinuous_real {g : ℝ → Euc n}
    (hg : IsRightContinuous g) : StronglyMeasurable g := by
  let approx : ℕ → ℝ → ℝ := fun m u ↦ ((⌊u * (2 : ℝ) ^ m⌋ : ℤ) + 1 : ℝ) / (2 : ℝ) ^ m
  refine stronglyMeasurable_of_tendsto atTop (f := fun m u ↦ g (approx m u)) (fun m ↦ ?_)
    (tendsto_pi_nhds.mpr fun u ↦ (hg u).tendsto.comp ?_)
  · have hd : Measurable fun k : ℤ ↦ g (((k : ℝ) + 1) / (2 : ℝ) ^ m) := Measurable.of_discrete
    exact hd.stronglyMeasurable.comp_measurable
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  · have hgt : ∀ m, u < approx m u := fun m ↦ by
      dsimp only [approx]; rw [lt_div_iff₀ (by positivity)]; exact Int.lt_floor_add_one _
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) (Eventually.of_forall hgt)
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
    have hdiv : (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m ≤ u :=
      (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
    have hpow := pow_le_pow_of_le_one (by positivity) (by norm_num : (1 / 2 : ℝ) ≤ 1) hm
    have h2 : approx m u = (⌊u * (2 : ℝ) ^ m⌋ : ℝ) / (2 : ℝ) ^ m + (1 / 2 : ℝ) ^ m := by
      dsimp only [approx]; rw [add_div, one_div_pow]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hgt m).le)]; linarith

private lemma stronglyMeasurable_nnreal_of_isCadlag {x : ℝ≥0 → Euc n} (hx : IsCadlag x) :
    StronglyMeasurable x := by
  let ξ₀ : ExpCadlagPath n 1 := ⟨fun _ ↦ x 0, IsCadlag.const, ⟨0, by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_atBot]
    let B : ℝ := Real.log (ε / (‖x 0‖ + 1))
    refine ⟨⟨min B 0, Set.mem_Iic.mpr (min_le_right _ _)⟩, fun θ hθ ↦ ?_⟩
    rw [dist_zero_right, norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hθB : (θ : ℝ) ≤ B := le_trans hθ (min_le_left _ _)
    have hexp : Real.exp (θ : ℝ) ≤ ε / (‖x 0‖ + 1) :=
      (Real.exp_le_exp.mpr hθB).trans_eq (Real.exp_log (div_pos hε (by positivity)))
    calc Real.exp (θ : ℝ) * ‖x 0‖ ≤ (ε / (‖x 0‖ + 1)) * ‖x 0‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ < (ε / (‖x 0‖ + 1)) * (‖x 0‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)⟩⟩
  have hcad := isCadlag_splicePath ξ₀ hx rfl
  have heq : x = fun s : ℝ≥0 ↦ splicePath ξ₀ x (s : ℝ) :=
    funext fun s ↦ (splicePath_of_nonneg ξ₀ rfl s.2).symm
  rw [heq]
  exact (stronglyMeasurable_of_rightContinuous_real hcad.isRightContinuous).comp_measurable
    measurable_subtype_coe

/-- The weighted radial retraction `pathRetract R hR` is measurable with respect to the
cylindrical $\sigma$-algebra on $D_r$. -/
theorem measurable_pathRetract {R : ℝ} (hR : 0 ≤ R) :
    Measurable[cylindricalMeasurableSpace n r, cylindricalMeasurableSpace n r]
      (pathRetract (n := n) (r := r) R hR) := by
  rw [measurable_iff_comap_le]
  refine (MeasurableSpace.comap_iSup (g := pathRetract R hR)
    (m := fun θ : NonposReal ↦
      MeasurableSpace.comap (fun φ : ExpCadlagPath n r ↦ φ θ) inferInstance)).trans_le
    (iSup_le fun θ ↦ ?_)
  rw [MeasurableSpace.comap_comp]
  refine Measurable.comap_le ?_
  have hcoord : Measurable[cylindricalMeasurableSpace n r] (fun φ : ExpCadlagPath n r ↦ φ θ) :=
    measurable_iff_comap_le.mpr
      (le_iSup (fun θ' : NonposReal ↦
        MeasurableSpace.comap (fun φ : ExpCadlagPath n r ↦ φ θ') inferInstance) θ)
  change Measurable[cylindricalMeasurableSpace n r]
    (fun φ : ExpCadlagPath n r ↦
      Real.exp (-r * (θ : ℝ)) • radialRetract R (Real.exp (r * (θ : ℝ)) • φ θ))
  exact ((((continuous_const (y := Real.exp (-r * (θ : ℝ)))).smul
    ((continuous_radialRetract R hR).comp
      ((continuous_const (y := Real.exp (r * (θ : ℝ)))).smul
        continuous_id)))).measurable).comp hcoord

/-- Cylindrical Borel measurability of the truncated drift $f_R(\varphi) = f(\Pi_R(\varphi))$. -/
theorem measurable_truncDrift {f : ExpCadlagPath n r → Euc n}
    (hf_meas : Measurable[cylindricalMeasurableSpace n r] f) {R : ℝ} (hR : 0 ≤ R) :
    Measurable[cylindricalMeasurableSpace n r] (truncDrift f R hR) :=
  hf_meas.comp (measurable_pathRetract hR)

theorem aprioriSegmentRadius_mono (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (ξ : ExpCadlagPath n r)
    {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) :
    aprioriSegmentRadius r hd ξ w T₁ ≤ aprioriSegmentRadius r hd ξ w T₂ := by
  rw [aprioriSegmentRadius_def, aprioriSegmentRadius_def]
  have hB2 := dissipativeEnergyBound_nonneg hr hd ξ w T₂
  have hB := dissipativeEnergyBound_mono hr hf hf_meas hd ξ hw hw0 hT
  have hexp : 1 + Real.exp (2 * r * (T₁ : ℝ)) ≤ 1 + Real.exp (2 * r * (T₂ : ℝ)) := by
    gcongr
  have hbdd2 : BddAbove ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T₂) :=
    (isBounded_image_of_isCadlag_of_isCompact
      (f := fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖)
      (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).isCadlag).mul
        (hw.continuous_comp continuous_norm)) isCompact_Icc).bddAbove
  have hsup : sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T₁) ≤
      sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T₂) :=
    csSup_le_csSup hbdd2 ⟨_, ⟨0, ⟨le_rfl, T₁.2⟩, rfl⟩⟩
      (Set.image_mono (Set.Icc_subset_Icc_right hT))
  have hsqrt : Real.sqrt (2 * dissipativeEnergyBound r hd ξ w T₁ *
      (1 + Real.exp (2 * r * (T₁ : ℝ)))) ≤
      Real.sqrt (2 * dissipativeEnergyBound r hd ξ w T₂ *
        (1 + Real.exp (2 * r * (T₂ : ℝ)))) :=
    Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hB zero_le_two) hexp
      (add_nonneg zero_le_one (Real.exp_pos _).le) (mul_nonneg zero_le_two hB2))
  linarith [mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg 2)]

/-- **Global well-posedness under weak dissipativity** (`arXiv:2509.01519`, Proposition 3.1):
under `(H1)`, `(H2)`, and `hd.IsStable`, for every initial datum $\xi \in D_r$ and every
càdlàg forcing path $w : [0, \infty) \to \mathbb{R}^n$ with $w(0) = 0$, there exists a unique
global càdlàg integral solution $y$ to $y(t) = \xi(0) + \int_0^t f(y_s)\,ds + w(t)$. -/
theorem exists_unique_forcedDelaySol_of_weakDissipative (hr : 0 < r)
    {f : ExpCadlagPath n r → Euc n} (hf : IsLocalLipschitzDrift r f)
    (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r)
    {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) :
    ∃! y : ℝ≥0 → Euc n, IsForcedDelaySol f ξ w y := by
  let R : ℕ → ℝ := fun k ↦ aprioriSegmentRadius r hd ξ w (k : ℝ≥0) + 1
  have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦ by
    dsimp only [R]; linarith [aprioriSegmentRadius_nonneg hd ξ w (k : ℝ≥0)]
  have hex_k : ∀ k : ℕ, ∃ yk : ℝ≥0 → Euc n,
      IsForcedDelaySol (truncDrift f (R k) (hR_pos k).le) ξ w yk := fun k ↦ by
    obtain ⟨Lk, hLk⟩ := exists_lipschitz_truncDrift hf (hR_pos k)
    exact exists_forcedDelaySol_of_lipschitz hr
      (measurable_truncDrift hf_meas (hR_pos k).le) hLk ξ hw hw0
  choose yk hyk using hex_k
  have hyk_strict : ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0), ‖segment ξ (yk k) t‖ < R k := by
    intro k
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ ((k : ℝ≥0) : ℝ) ∧ R k ≤ ‖segment ξ (yk k) t.toNNReal‖}
    obtain ⟨t_wit, ht_wit_le, ht_wit_ge⟩ := hnot
    have hS_ne : S.Nonempty := ⟨(t_wit : ℝ), t_wit.2, NNReal.coe_le_coe.mpr ht_wit_le,
      by rwa [Real.toNNReal_coe]⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
    let t0 : ℝ := sInf S
    have ht0_nn : 0 ≤ t0 := le_csInf hS_ne fun _ hx ↦ hx.1
    have ht0_le : t0 ≤ ((k : ℝ≥0) : ℝ) := by
      obtain ⟨x_mem, hx_mem⟩ := hS_ne
      exact (csInf_le hS_bdd hx_mem).trans hx_mem.2.1
    have hlt_t0 : ∀ s : ℝ≥0, (s : ℝ) < t0 → ‖segment ξ (yk k) s‖ < R k := by
      intro s hs
      by_contra hge
      push Not at hge
      have hmem : (s : ℝ) ∈ S := ⟨s.2, (hs.le.trans ht0_le), by rwa [Real.toNNReal_coe]⟩
      exact hs.not_ge (csInf_le hS_bdd hmem)
    have hsol_t0 : ∀ u ≤ t0.toNNReal,
        yk k u = ξ ⟨0, le_rfl⟩ +
          (∫ s in (0 : ℝ)..(u : ℝ), f (segment ξ (yk k) s.toNNReal)) + w u := by
      intro u hu
      rw [(hyk k).2 u]
      congr 2
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.2
      rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0]
      have hae : Set.Ioo (0 : ℝ) (u : ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) (u : ℝ) := Ioo_ae_eq_Ioc
      refine setIntegral_congr_ae measurableSet_Ioc (hae.mono fun s hs hsu ↦ ?_)
      have hsoo : s ∈ Set.Ioo (0 : ℝ) (u : ℝ) := hs.mpr hsu
      have hs_lt : (s.toNNReal : ℝ) < t0 := by
        rw [Real.coe_toNNReal s hsoo.1.le]
        exact hsoo.2.trans_le ((Real.le_toNNReal_iff_coe_le ht0_nn).mp hu)
      rw [truncDrift_apply, pathRetract_eq_self (hR_pos k).le (hlt_t0 s.toNNReal hs_lt).le]
    have hapr := (apriori_forcedDelaySol_le hr hf hf_meas hd hstab ξ hw hw0 (hyk k).1 hsol_t0).2
      t0.toNNReal le_rfl
    have ht0_seg_lt : ‖segment ξ (yk k) t0.toNNReal‖ < R k := by
      calc ‖segment ξ (yk k) t0.toNNReal‖
          ≤ aprioriSegmentRadius r hd ξ w t0.toNNReal := hapr
        _ ≤ aprioriSegmentRadius r hd ξ w (k : ℝ≥0) :=
            aprioriSegmentRadius_mono hr hf hf_meas hd ξ hw hw0
              (Real.toNNReal_le_iff_le_coe.mpr ht0_le)
        _ < R k := by dsimp only [R]; linarith
    let m : ℝ := (‖segment ξ (yk k) t0.toNNReal‖ + R k) / 2
    have hm_gt : ‖segment ξ (yk k) t0.toNNReal‖ < m := by dsimp only [m]; linarith
    have hm_lt : m < R k := by dsimp only [m]; linarith
    have hm_pos : 0 < m := lt_of_le_of_lt (norm_nonneg _) hm_gt
    have hyk0 : yk k 0 = ξ ⟨0, le_rfl⟩ := (hyk k).at_zero hw0
    have hy_t0_le : ‖yk k t0.toNNReal‖ ≤ ‖segment ξ (yk k) t0.toNNReal‖ := by
      have h0 := ExpCadlagPath.exp_mul_norm_le_norm (segment ξ (yk k) t0.toNNReal) ⟨0, le_rfl⟩
      rw [segment_apply (hyk k).1 hyk0 t0.toNNReal ⟨0, le_rfl⟩, add_zero,
        splicePath_of_nonneg ξ hyk0 (show (0 : ℝ) ≤ (t0.toNNReal : ℝ) from t0.toNNReal.2)] at h0
      have h0' : Real.exp (r * (0 : ℝ)) * ‖yk k t0.toNNReal‖ ≤ ‖segment ξ (yk k) t0.toNNReal‖ := h0
      simpa using h0'
    obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hyk k).1.isRightContinuous t0.toNNReal) (m - ‖yk k t0.toNNReal‖) (by linarith)
    have h_right : ∀ v : ℝ≥0, t0 ≤ (v : ℝ) → (v : ℝ) ≤ t0 + δ₂ / 2 →
        ‖segment ξ (yk k) v‖ ≤ m := by
      intro v hv_ge hv_le
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      dsimp only [ExpCadlagPath.coe_mk]
      rw [segment_apply (hyk k).1 hyk0 v θ]
      by_cases hle : (v : ℝ) + (θ : ℝ) ≤ t0
      · have hθ'_le : ((v : ℝ) - t0) + (θ : ℝ) ≤ 0 := by linarith
        let θ' : NonposReal := ⟨((v : ℝ) - t0) + (θ : ℝ), hθ'_le⟩
        have hseg_eq : splicePath ξ (yk k) ((v : ℝ) + (θ : ℝ)) =
            segment ξ (yk k) t0.toNNReal θ' := by
          rw [segment_apply (hyk k).1 hyk0 t0.toNNReal θ', Real.coe_toNNReal t0 ht0_nn]
          congr 1; dsimp only [θ']; ring
        rw [hseg_eq]
        have hexp_eq : Real.exp (r * (θ : ℝ)) =
            Real.exp (-r * ((v : ℝ) - t0)) * Real.exp (r * (θ' : ℝ)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [θ']; ring
        have hexp_le1 : Real.exp (-r * ((v : ℝ) - t0)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (r * (θ : ℝ)) * ‖segment ξ (yk k) t0.toNNReal θ'‖
            = Real.exp (-r * ((v : ℝ) - t0)) *
                (Real.exp (r * (θ' : ℝ)) * ‖segment ξ (yk k) t0.toNNReal θ'‖) := by
              rw [hexp_eq, mul_assoc]
          _ ≤ 1 * ‖segment ξ (yk k) t0.toNNReal‖ :=
              mul_le_mul hexp_le1
                (ExpCadlagPath.exp_mul_norm_le_norm (segment ξ (yk k) t0.toNNReal) θ')
                (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) zero_le_one
          _ ≤ m := by linarith
      · have hgt : t0 < (v : ℝ) + (θ : ℝ) := not_le.mp hle
        have hpos : 0 < (v : ℝ) + (θ : ℝ) := lt_of_le_of_lt ht0_nn hgt
        rw [splicePath_of_pos _ _ hpos]
        let u_pt : ℝ≥0 := ⟨(v : ℝ) + (θ : ℝ), hpos.le⟩
        have hu_gt : t0.toNNReal < u_pt := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t0 ht0_nn]; exact hgt
        have hu_dist : dist u_pt t0.toNNReal < δ₂ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal t0 ht0_nn]
          change |(v : ℝ) + (θ : ℝ) - t0| < δ₂
          rw [abs_of_pos (sub_pos.mpr hgt)]
          linarith [show (θ : ℝ) ≤ 0 from θ.2]
        have hy_u : ‖yk k u_pt‖ < m := by
          have hd := hδ₂_lt hu_gt hu_dist
          rw [dist_eq_norm] at hd
          have := norm_sub_norm_le (yk k u_pt) (yk k t0.toNNReal)
          linarith
        have hexp_le1 : Real.exp (r * (θ : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le θ.2)
        calc Real.exp (r * (θ : ℝ)) * ‖yk k u_pt‖ ≤ 1 * m :=
              mul_le_mul hexp_le1 hy_u.le (norm_nonneg _) zero_le_one
          _ = m := one_mul m
    have hlb : t0 + δ₂ / 2 ≤ t0 := by
      refine le_csInf hS_ne fun x hx ↦ ?_
      by_contra hlt
      push Not at hlt
      have hx_ge : t0 ≤ x := csInf_le hS_bdd hx
      have hseg_x := h_right x.toNNReal (by rwa [Real.coe_toNNReal x hx.1])
        (by rw [Real.coe_toNNReal x hx.1]; exact hlt.le)
      linarith [hx.2.2]
    linarith
  have hsol_k : ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0),
      yk k t = ξ ⟨0, le_rfl⟩ +
        (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ (yk k) s.toNNReal)) + w t := by
    intro k t ht
    rw [(hyk k).2 t]
    congr 2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_le : s.toNNReal ≤ (k : ℝ≥0) :=
      (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
    rw [truncDrift_apply, pathRetract_eq_self (hR_pos k).le (hyk_strict k s.toNNReal hs_le).le]
  have hagree : ∀ k m : ℕ, k ≤ m → ∀ t ≤ (k : ℝ≥0), yk k t = yk m t := by
    intro k m hkm t ht
    have hkm' : (k : ℝ≥0) ≤ (m : ℝ≥0) := Nat.cast_le.mpr hkm
    have hRk_le_Rm : R k ≤ R m := by
      dsimp only [R]
      linarith [aprioriSegmentRadius_mono hr hf hf_meas hd ξ hw hw0 hkm']
    let f_tr := truncDrift f (R m) (hR_pos m).le
    have hLk := exists_lipschitz_truncDrift hf (hR_pos m)
    obtain ⟨Lm, hLm⟩ := hLk
    have hsol1 : ∀ u ≤ (k : ℝ≥0),
        yk k u = ξ ⟨0, le_rfl⟩ +
          (∫ s in (0 : ℝ)..(u : ℝ), f_tr (segment ξ (yk k) s.toNNReal)) + w u := by
      intro u hu
      rw [hsol_k k u hu]
      congr 2
      have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.2
      rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_le : s.toNNReal ≤ (k : ℝ≥0) :=
        (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hu
      dsimp only [f_tr]
      rw [truncDrift_apply, pathRetract_eq_self (hR_pos m).le
        ((hyk_strict k s.toNNReal hs_le).le.trans hRk_le_Rm)]
    let yk' : ℝ≥0 → Euc n := fun u ↦ if u ≤ (k : ℝ≥0) then yk k u else yk m u
    -- Direct uniqueness on `[0, k]` for the globally Lipschitz drift `f_tr`:
    have hf_tr_lip : IsLocalLipschitzDrift r f_tr := fun R' _ ↦
      ⟨(Lm : ℝ) ^ 2, sq_nonneg _, fun φ ψ _ _ ↦ by
        calc ‖f_tr φ - f_tr ψ‖ ^ 2 ≤ ((Lm : ℝ) * ‖φ - ψ‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hLm φ ψ) 2
          _ = (Lm : ℝ) ^ 2 * ‖φ - ψ‖ ^ 2 := by ring⟩
    let w' : ℝ≥0 → Euc n := fun u ↦
      yk k u - ξ ⟨0, le_rfl⟩ - (∫ s in (0 : ℝ)..(u : ℝ), f_tr (segment ξ (yk k) s.toNNReal))
    have hw'_eq : ∀ u ≤ (k : ℝ≥0), w' u = w u := fun u hu ↦ by
      dsimp only [w']; rw [hsol1 u hu]; abel
    have hw'0 : w' 0 = 0 := by rw [hw'_eq 0 zero_le, hw0]
    have hyk_f_tr : IsForcedDelaySol f_tr ξ w' (yk k) :=
      ⟨(hyk k).1, fun u ↦ by dsimp only [w']; abel⟩
    exact hyk_f_tr.eq_on_Iic hr hf_tr_lip (measurable_truncDrift hf_meas (hR_pos m).le)
      hw'0 hw0 hw'_eq (hyk m) t ht
  let idx : ℝ≥0 → ℕ := fun t ↦ Nat.floor (t : ℝ) + 1
  have hlt_idx : ∀ t : ℝ≥0, t < (idx t : ℝ≥0) := fun t ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_natCast]
    dsimp only [idx]; push_cast; exact Nat.lt_floor_add_one _
  let y : ℝ≥0 → Euc n := fun t ↦ yk (idx t) t
  have hy_agree : ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0), y t = yk k t := fun k t ht ↦ by
    dsimp only [y]
    rcases le_total (idx t) k with hle | hge
    · exact hagree (idx t) k hle t (hlt_idx t).le
    · exact (hagree k (idx t) hge t ht).symm
  have hy0 : y 0 = ξ ⟨0, le_rfl⟩ := by
    rw [hy_agree 0 0 zero_le]; exact (hyk 0).at_zero hw0
  have hy_cad : IsCadlag y := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · let k := idx t
      have hopen : Set.Iio (k : ℝ≥0) ∈ 𝓝 t := Iio_mem_nhds (hlt_idx t)
      exact ((hyk k).1.isRightContinuous t).congr'
        (Eventually.mono (nhdsWithin_le_nhds hopen) fun s hs ↦ (hy_agree k s hs.le).symm)
    · let k := idx t
      have hopen : Set.Iio (k : ℝ≥0) ∈ 𝓝 t := Iio_mem_nhds (hlt_idx t)
      obtain ⟨l, hl⟩ := (hyk k).1.tendsto_nhdsLT t
      refine ⟨l, hl.congr' (Eventually.mono (nhdsWithin_le_nhds hopen) fun s hs ↦
        (hy_agree k s hs.le).symm)⟩
  refine ⟨y, ⟨hy_cad, fun t ↦ ?_⟩, fun y' hy' ↦ hy'.unique hr hf hf_meas hw0 ⟨hy_cad, fun t ↦ ?_⟩⟩
  · let k := idx t
    have htk : t ≤ (k : ℝ≥0) := (hlt_idx t).le
    rw [hy_agree k t htk, hsol_k k t htk]
    congr 2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_le : s.toNNReal ≤ (k : ℝ≥0) := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans htk
    have hseg_eq : segment ξ y s.toNNReal = segment ξ (yk k) s.toNNReal := by
      have hyk0 : yk k 0 = ξ ⟨0, le_rfl⟩ := (hyk k).at_zero hw0
      refine ExpCadlagPath.ext fun θ ↦ ?_
      rw [segment_apply hy_cad hy0 s.toNNReal θ, segment_apply (hyk k).1 hyk0 s.toNNReal θ]
      by_cases hle : (s.toNNReal : ℝ) + (θ : ℝ) ≤ 0
      · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
      · have hpos := not_le.mp hle
        rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
        refine hy_agree k _ (Subtype.coe_le_coe.mp ?_)
        change (s.toNNReal : ℝ) + (θ : ℝ) ≤ ((k : ℝ≥0) : ℝ)
        have hθ0 : (θ : ℝ) ≤ 0 := θ.2
        exact (by linarith : (s.toNNReal : ℝ) + (θ : ℝ) ≤ (s.toNNReal : ℝ)).trans
          (NNReal.coe_le_coe.mpr hs_le)
    rw [hseg_eq]
  · let k := idx t
    have htk : t ≤ (k : ℝ≥0) := (hlt_idx t).le
    rw [hy_agree k t htk, hsol_k k t htk]
    congr 2
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_le : s.toNNReal ≤ (k : ℝ≥0) := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans htk
    have hseg_eq : segment ξ y s.toNNReal = segment ξ (yk k) s.toNNReal := by
      have hyk0 : yk k 0 = ξ ⟨0, le_rfl⟩ := (hyk k).at_zero hw0
      refine ExpCadlagPath.ext fun θ ↦ ?_
      rw [segment_apply hy_cad hy0 s.toNNReal θ, segment_apply (hyk k).1 hyk0 s.toNNReal θ]
      by_cases hle : (s.toNNReal : ℝ) + (θ : ℝ) ≤ 0
      · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
      · have hpos := not_le.mp hle
        rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
        refine hy_agree k _ (Subtype.coe_le_coe.mp ?_)
        change (s.toNNReal : ℝ) + (θ : ℝ) ≤ ((k : ℝ≥0) : ℝ)
        have hθ0 : (θ : ℝ) ≤ 0 := θ.2
        exact (by linarith : (s.toNNReal : ℝ) + (θ : ℝ) ≤ (s.toNNReal : ℝ)).trans
          (NNReal.coe_le_coe.mpr hs_le)
    rw [hseg_eq]

/-- Canonical global càdlàg solution $y : [0, \infty) \to \mathbb{R}^n$ to
$y(t) = \xi(0) + \int_0^t f(y_s)\,ds + w(t)$. -/
noncomputable def forcedDelaySol (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (ξ : ExpCadlagPath n r) (w : ℝ≥0 → Euc n) : ℝ≥0 → Euc n :=
  Classical.epsilon fun y ↦ IsForcedDelaySol f ξ w y

theorem forcedDelaySol_spec (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r)
    {w : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) :
    IsForcedDelaySol f ξ w (forcedDelaySol r f ξ w) :=
  Classical.epsilon_spec
    (exists_unique_forcedDelaySol_of_weakDissipative hr hf hf_meas hd hstab ξ hw hw0).exists

theorem eq_forcedDelaySol (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r)
    {w y : ℝ≥0 → Euc n} (hw : IsCadlag w) (hw0 : w 0 = 0) (hy : IsForcedDelaySol f ξ w y) :
    y = forcedDelaySol r f ξ w :=
  hy.unique hr hf hf_meas hw0 (forcedDelaySol_spec hr hf hf_meas hd hstab ξ hw hw0)

/-- Segment-valued deterministic delay solution $X^\xi_t \in D_r$
(`(2.2)` in `arXiv:2509.01519`). -/
noncomputable def detSolution (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) : ExpCadlagPath n r :=
  segment ξ (forcedDelaySol r f ξ 0) t

@[simp]
theorem detSolution_apply (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) :
    detSolution r f ξ t = segment ξ (forcedDelaySol r f ξ 0) t := rfl

/-- Segment-valued small-jump SDDE solution $X^{\epsilon, \xi}_t(\omega) \in D_r$
(`(2.3)` in `arXiv:2509.01519`). -/
noncomputable def smallJumpSolution {Ω : Type*} (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (ε : ℝ)
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) (ω : Ω) : ExpCadlagPath n r :=
  segment ξ (forcedDelaySol r f ξ fun s ↦ smallJumpLevy N ν ε s ω) t

@[simp]
theorem smallJumpSolution_apply {Ω : Type*} (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (ε : ℝ)
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) (ω : Ω) :
    smallJumpSolution r f N ν ε ξ t ω =
      segment ξ (forcedDelaySol r f ξ fun s ↦ smallJumpLevy N ν ε s ω) t := rfl

/-- Segment-valued full pure-jump SDDE solution $x^\xi_t(\omega) \in D_r$
(`(1.1)` in `arXiv:2509.01519`). -/
noncomputable def fullSolution {Ω : Type*} (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) (ω : Ω) : ExpCadlagPath n r :=
  segment ξ (forcedDelaySol r f ξ fun s ↦ levyProcess N ν s ω) t

@[simp]
theorem fullSolution_apply {Ω : Type*} (r : ℝ) (f : ExpCadlagPath n r → Euc n)
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) (ω : Ω) :
    fullSolution r f N ν ξ t ω =
      segment ξ (forcedDelaySol r f ξ fun s ↦ levyProcess N ν s ω) t := rfl

end GlobalSolutions

/-! ### Global asymptotic stability `(A1-1)` under $f(0) = 0$ -/

section DeterministicStability

variable {n : ℕ} {r : ℝ}

private lemma integral_exp_mul_delay_H_zero_sharp_le {q₁ q₂ K t : ℝ} (hr : 0 < r)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hK : 0 ≤ K)
    {μ₁ : Measure NonposReal} [IsProbabilityMeasure μ₁]
    (hμ₁ : HasExpMoment μ₁ (max (2 * r) (q₁ * r)))
    {H : Euc n → Euc n → ℝ} (hH_cont : Continuous (Function.uncurry H))
    (hH_nonneg : ∀ a b, 0 ≤ H a b) (hH_bdd : ∀ a b, H a b ≤ K * (‖a‖ ^ q₁ + ‖b‖ ^ q₂))
    {ξ : ExpCadlagPath n r} {y : ℝ≥0 → Euc n} (hy : IsCadlag y) (hy0 : y 0 = ξ ⟨0, le_rfl⟩)
    (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, H (segment ξ y s.toNNReal θ) 0 ∂μ₁) ≤
      K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r) * (∫ s in (0 : ℝ)..t, Real.exp ((2 - q₁) * r * s)) +
        expMoment μ₁ (2 * r) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal) 0 := by
  have hμ2 : HasExpMoment μ₁ (2 * r) := hasExpMoment_mono (le_max_left _ _) hμ₁
  have hμq : HasExpMoment μ₁ (q₁ * r) := hasExpMoment_mono (le_max_right _ _) hμ₁
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ → NonposReal → ℝ := fun s θ ↦ H (splicePath ξ y (s + (θ : ℝ))) 0
  have hsm_y : StronglyMeasurable (fun p : ℝ × NonposReal ↦ splicePath ξ y (p.1 + (p.2 : ℝ))) :=
    (stronglyMeasurable_of_rightContinuous_real
      (isCadlag_splicePath ξ hy hy0).isRightContinuous).comp_measurable
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd)).measurable
  have hF_sm : StronglyMeasurable (Function.uncurry F) :=
    (hH_cont.measurable.comp (hsm_y.measurable.prodMk measurable_const)).stronglyMeasurable
  obtain ⟨My, hMy⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (f := fun x : ℝ≥0 ↦ ‖y x‖) (hy.continuous_comp continuous_norm) isCompact_Icc).bddAbove
  let M_pos : ℝ := K * (max My 0) ^ q₁
  have hM_pos : 0 ≤ M_pos := mul_nonneg hK (Real.rpow_nonneg (le_max_right _ _) _)
  let P : ℝ → NonposReal → ℝ := fun s θ ↦
    if 0 < s + (θ : ℝ) then Real.exp (2 * r * s) * F s θ else 0
  have hP_sm : StronglyMeasurable (Function.uncurry P) :=
    StronglyMeasurable.ite (measurableSet_lt measurable_const
      (measurable_fst.add (continuous_subtype_val.measurable.comp measurable_snd)))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
        hF_sm)
      stronglyMeasurable_const
  let Mexp : ℝ := Real.exp (2 * r * t)
  have hexp_le : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) ≤ Mexp := fun s hs ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
  have hP_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal, ‖P s θ‖ ≤ Mexp * M_pos := fun s hs θ ↦ by
    dsimp only [P]; split_ifs with hpos
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH_nonneg _ _))]
      have hst : (s + (θ : ℝ)).toNNReal ≤ t.toNNReal :=
        Real.toNNReal_le_toNNReal (by linarith [show (θ : ℝ) ≤ 0 from θ.2, hs.2])
      have hy_le : ‖y (s + (θ : ℝ)).toNNReal‖ ≤ max My 0 :=
        (hMy ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)
      have hF_le : F s θ ≤ M_pos := by
        dsimp only [F, M_pos]
        have hnn : (⟨s + (θ : ℝ), hpos.le⟩ : ℝ≥0) = (s + (θ : ℝ)).toNNReal :=
          Subtype.ext (Real.coe_toNNReal _ hpos.le).symm
        rw [splicePath_of_pos _ _ hpos, hnn]
        have h0q : ‖(0 : Euc n)‖ ^ q₂ = 0 := by simp [Real.zero_rpow hq₂.ne']
        have h1 := hH_bdd (y (s + (θ : ℝ)).toNNReal) 0
        have h2 : ‖y (s + (θ : ℝ)).toNNReal‖ ^ q₁ ≤ max My 0 ^ q₁ :=
          Real.rpow_le_rpow (norm_nonneg _) hy_le hq₁.le
        nlinarith
      exact mul_le_mul (hexp_le s hs) hF_le (hH_nonneg _ _) (by positivity)
    · rw [norm_zero]; positivity
  have hP_int : Integrable (Function.uncurry P) (ν.prod μ₁) :=
    (integrable_const (Mexp * M_pos)).mono' hP_sm.aestronglyMeasurable
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc) |>.mono
        fun p hp ↦ hP_bdd p.1 hp p.2)
  have h_neg : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal, s + (θ : ℝ) ≤ 0 →
      Real.exp (2 * r * s) * F s θ ≤
        (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) := by
    intro s _ θ hle
    dsimp only [F]; rw [splicePath_of_nonpos _ _ hle]
    have hH0 : H (ξ ⟨s + (θ : ℝ), hle⟩) 0 ≤ K * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ := by
      simpa [Real.zero_rpow hq₂.ne'] using hH_bdd (ξ ⟨s + (θ : ℝ), hle⟩) 0
    have hnorm_xi : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ := by
      have h1 := ExpCadlagPath.exp_mul_norm_le_norm ξ ⟨s + (θ : ℝ), hle⟩
      change Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ ‖ξ‖ at h1
      calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖
          = Real.exp (-r * (s + (θ : ℝ))) *
              (Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hrp : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ ≤
        Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁ := by
      calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ q₁ ≤ (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ q₁ :=
            Real.rpow_le_rpow (norm_nonneg _) hnorm_xi hq₁.le
        _ = Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁ := by
            rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]; congr 2; ring
    have hexp_split : Real.exp (2 * r * s) * Real.exp (-(q₁ * r) * (s + (θ : ℝ))) =
        Real.exp ((2 - q₁) * r * s) * Real.exp (-(q₁ * r) * (θ : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (2 * r * s) * H (ξ ⟨s + (θ : ℝ), hle⟩) 0
        ≤ Real.exp (2 * r * s) * (K * (Real.exp (-(q₁ * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ q₁)) :=
          mul_le_mul_of_nonneg_left (hH0.trans (mul_le_mul_of_nonneg_left hrp hK))
            (Real.exp_pos _).le
      _ = K * ‖ξ‖ ^ q₁ * (Real.exp (2 * r * s) * Real.exp (-(q₁ * r) * (s + (θ : ℝ)))) := by
          ring
      _ = K * ‖ξ‖ ^ q₁ * (Real.exp ((2 - q₁) * r * s) * Real.exp (-(q₁ * r) * (θ : ℝ))) := by
          rw [hexp_split]
      _ = (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) := by
          ring
  have hP_fub : (∫ s, ∫ θ : NonposReal, P s θ ∂μ₁ ∂ν) ≤
      expMoment μ₁ (2 * r) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal) 0 := by
    rw [integral_integral_swap hP_int]
    have hθ_le : ∀ θ : NonposReal, (∫ s, P s θ ∂ν) ≤
        Real.exp (-(2 * r) * (θ : ℝ)) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal) 0 := by
      intro θ
      have hset : Set.Ioc 0 t ∩ Set.Ioi (-(θ : ℝ)) = Set.Ioc (min t (-(θ : ℝ))) t := by
        ext s; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi, min_lt_iff]
        have hθ0 : 0 ≤ -(θ : ℝ) := neg_nonneg.mpr θ.2
        exact ⟨fun h ↦ ⟨Or.inr h.2, h.1.2⟩,
          fun h ↦ ⟨⟨hθ0.trans_lt (h.1.resolve_left h.2.not_gt), h.2⟩, h.1.resolve_left h.2.not_gt⟩⟩
      have hrew : ∀ s : ℝ, P s θ =
          (Set.Ioi (-(θ : ℝ))).indicator (fun s ↦ Real.exp (2 * r * s) * F s θ) s := fun s ↦ by
        dsimp only [P, Set.indicator]; simp only [Set.mem_Ioi]
        split_ifs with h1 h2
        · rfl
        · exact absurd (by linarith) h2
        · exact absurd (by linarith) h1
        · rfl
      simp_rw [hrew]
      change (∫ s in Set.Ioc 0 t, (Set.Ioi (-(θ : ℝ))).indicator _ s) ≤ _
      rw [setIntegral_indicator measurableSet_Ioi, hset]
      have hmin_le : min t (-(θ : ℝ)) ≤ t := min_le_left _ _
      have hshift := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.exp (2 * r * (u - (θ : ℝ))) * H (y u.toNNReal) 0) (θ : ℝ)
        (a := min t (-(θ : ℝ))) (b := t)
      simp_rw [add_sub_cancel_right] at hshift
      have hcongr_s : (∫ s in Set.Ioc (min t (-(θ : ℝ))) t, Real.exp (2 * r * s) * F s θ) =
          ∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
            Real.exp (2 * r * (u - (θ : ℝ))) * H (y u.toNNReal) 0 := by
        rw [← intervalIntegral.integral_of_le hmin_le, ← hshift,
          intervalIntegral.integral_of_le hmin_le, intervalIntegral.integral_of_le hmin_le]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hpos : 0 < s + (θ : ℝ) := by
          rcases le_total t (-(θ : ℝ)) with h | h
          · rw [min_eq_left h] at hs; linarith [hs.1, hs.2]
          · rw [min_eq_right h] at hs; linarith [hs.1]
        have hnn : (⟨s + (θ : ℝ), hpos.le⟩ : ℝ≥0) = (s + (θ : ℝ)).toNNReal :=
          Subtype.ext (Real.coe_toNNReal _ hpos.le).symm
        dsimp only [F]; rw [splicePath_of_pos _ _ hpos, hnn]
      rw [hcongr_s]
      have hsub_eq : (∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
          Real.exp (2 * r * (u - (θ : ℝ))) * H (y u.toNNReal) 0) =
          Real.exp (-(2 * r) * (θ : ℝ)) *
            ∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
              Real.exp (2 * r * u) * H (y u.toNNReal) 0 := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hsub_eq]
      have hint_rhs : IntervalIntegrable
          (fun u : ℝ ↦ Real.exp (2 * r * u) * H (y u.toNNReal) 0) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht]
        have hsm_rhs : StronglyMeasurable
            (fun u : ℝ ↦ Real.exp (2 * r * u) * H (y u.toNNReal) 0) :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable).mul
            (hH_cont.measurable.comp ((stronglyMeasurable_nnreal_of_isCadlag hy).measurable.comp
              continuous_real_toNNReal.measurable |>.prodMk
              measurable_const)).stronglyMeasurable
        refine (integrableOn_const (C := Mexp * M_pos) (hs := measure_Ioc_lt_top.ne)
          (hC := ENNReal.coe_ne_top)).mono' hsm_rhs.aestronglyMeasurable
          (ae_restrict_mem measurableSet_Ioc |>.mono fun u hu ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH_nonneg _ _))]
        have hut : u.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hu.2
        have hF_le : H (y u.toNNReal) 0 ≤ M_pos := by
          dsimp only [M_pos]
          have h0q : ‖(0 : Euc n)‖ ^ q₂ = 0 := by simp [Real.zero_rpow hq₂.ne']
          have h1 := hH_bdd (y u.toNNReal) 0
          have h2 : ‖y u.toNNReal‖ ^ q₁ ≤ max My 0 ^ q₁ :=
            Real.rpow_le_rpow (norm_nonneg _)
              ((hMy ⟨_, ⟨zero_le, hut⟩, rfl⟩).trans (le_max_left _ _)) hq₁.le
          nlinarith
        exact mul_le_mul (hexp_le u hu) hF_le (hH_nonneg _ _) (by positivity)
      have hmono_int : (∫ u in (min t (-(θ : ℝ)) + (θ : ℝ))..(t + (θ : ℝ)),
          Real.exp (2 * r * u) * H (y u.toNNReal) 0) ≤
          ∫ u in (0 : ℝ)..t, Real.exp (2 * r * u) * H (y u.toNNReal) 0 := by
        rcases le_total t (-(θ : ℝ)) with hle_t | hge_t
        · rw [min_eq_left hle_t, intervalIntegral.integral_same]
          exact intervalIntegral.integral_nonneg ht fun u _ ↦
            mul_nonneg (Real.exp_pos _).le (hH_nonneg _ _)
        · have hlo : min t (-(θ : ℝ)) + (θ : ℝ) = 0 := by rw [min_eq_right hge_t]; ring
          rw [hlo]
          exact intervalIntegral.integral_mono_interval le_rfl (by linarith)
            (by linarith [show (θ : ℝ) ≤ 0 from θ.2])
            (Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hH_nonneg _ _)) hint_rhs
      exact mul_le_mul_of_nonneg_left hmono_int (Real.exp_pos _).le
    calc (∫ θ : NonposReal, ∫ s, P s θ ∂ν ∂μ₁)
        ≤ ∫ θ : NonposReal, Real.exp (-(2 * r) * (θ : ℝ)) *
            (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal) 0) ∂μ₁ :=
          integral_mono (hP_int.integral_prod_right) (hμ2.mul_const _) hθ_le
      _ = expMoment μ₁ (2 * r) *
            ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) * H (y s.toNNReal) 0 := by
          rw [integral_mul_const]; rfl
  have h_pt : ∀ s ∈ Set.Ioc 0 t, Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ₁) ≤
      (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r) +
        ∫ θ : NonposReal, P s θ ∂μ₁ := fun s hs ↦ by
    have hint_P : Integrable (fun θ : NonposReal ↦ P s θ) μ₁ :=
      (integrable_const (Mexp * M_pos)).mono'
        (hP_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ hP_bdd s hs θ)
    have hint_neg : Integrable (fun θ : NonposReal ↦
        (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ))) μ₁ :=
      hμq.const_mul _
    have h_ub : ∀ θ : NonposReal, Real.exp (2 * r * s) * F s θ ≤
        (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * Real.exp (-(q₁ * r) * (θ : ℝ)) + P s θ :=
      fun θ ↦ by
        by_cases hle : s + (θ : ℝ) ≤ 0
        · have hP0 : 0 ≤ P s θ := by
            dsimp only [P]; split_ifs
            exacts [mul_nonneg (Real.exp_pos _).le (hH_nonneg _ _), le_rfl]
          linarith [h_neg s hs θ hle]
        · have hpos := not_le.mp hle
          have hPeq : P s θ = Real.exp (2 * r * s) * F s θ := by
            dsimp only [P]; simp only [hpos, ↓reduceIte]
          have hnn : 0 ≤ (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) *
              Real.exp (-(q₁ * r) * (θ : ℝ)) :=
            mul_nonneg (mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
              (Real.exp_pos _).le) (Real.exp_pos _).le
          linarith
    have hint_F : Integrable (fun θ : NonposReal ↦ Real.exp (2 * r * s) * F s θ) μ₁ :=
      (hint_neg.add hint_P).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
          hF_sm).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hH_nonneg _ _))]; exact h_ub θ)
    rw [← integral_const_mul]
    calc ∫ θ : NonposReal, Real.exp (2 * r * s) * F s θ ∂μ₁
        ≤ ∫ θ : NonposReal,
            ((K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) *
              Real.exp (-(q₁ * r) * (θ : ℝ)) + P s θ) ∂μ₁ :=
          integral_mono hint_F (hint_neg.add hint_P) h_ub
      _ = (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r) +
            ∫ θ : NonposReal, P s θ ∂μ₁ := by
          rw [integral_add hint_neg hint_P, integral_const_mul]; rfl
  have hb_int : IntervalIntegrable
      (fun s : ℝ ↦ (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r))
      volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hb_ν : Integrable (fun s : ℝ ↦
      (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hb_int
  have hP_l : Integrable (fun s : ℝ ↦ ∫ θ : NonposReal, P s θ ∂μ₁) ν := hP_int.integral_prod_left
  have hint_rhs : Integrable (fun s : ℝ ↦
      (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r) +
        ∫ θ : NonposReal, P s θ ∂μ₁) ν :=
    hb_ν.add hP_l
  have hint_lhs : Integrable
      (fun s : ℝ ↦ Real.exp (2 * r * s) * (∫ θ : NonposReal, F s θ ∂μ₁)) ν :=
    hint_rhs.mono'
      ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable.mul
        hF_sm).integral_prod_right (ν := μ₁)).aestronglyMeasurable.congr
        (Eventually.of_forall fun s ↦ integral_const_mul (Real.exp (2 * r * s)) (F s)))
      (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (integral_nonneg fun θ ↦ hH_nonneg _ _))]
        exact h_pt s hs)
  have h_mono : (∫ s, Real.exp (2 * r * s) * ∫ θ : NonposReal, F s θ ∂μ₁ ∂ν) ≤
      (∫ s in (0 : ℝ)..t, (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r)) +
        ∫ s, ∫ θ : NonposReal, P s θ ∂μ₁ ∂ν := by
    have hm := integral_mono_ae hint_lhs hint_rhs (ae_restrict_mem measurableSet_Ioc |>.mono h_pt)
    rw [integral_add hb_ν hP_l] at hm
    rw [intervalIntegral.integral_of_le ht]
    exact hm
  have hexp_int : (∫ s in (0 : ℝ)..t,
      (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r)) =
      K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r) * (∫ s in (0 : ℝ)..t, Real.exp ((2 - q₁) * r * s)) := by
    have hrew : (fun s : ℝ ↦ (K * ‖ξ‖ ^ q₁ * Real.exp ((2 - q₁) * r * s)) * expMoment μ₁ (q₁ * r)) =
        fun s : ℝ ↦ (K * ‖ξ‖ ^ q₁ * expMoment μ₁ (q₁ * r)) • Real.exp ((2 - q₁) * r * s) := by
      ext s; simp [smul_eq_mul]; ring
    rw [hrew, intervalIntegral.integral_smul, smul_eq_mul]
  have hcongr_lhs : (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
      (∫ θ : NonposReal, H (segment ξ y s.toNNReal θ) 0 ∂μ₁)) =
      ∫ s, Real.exp (2 * r * s) * ∫ θ : NonposReal, F s θ ∂μ₁ ∂ν := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    congr 1; refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [F]; rw [segment_apply hy hy0 s.toNNReal θ, Real.coe_toNNReal s hs.1.le]
  rw [hcongr_lhs]
  linarith [h_mono, hP_fub, hexp_int]

/-- **Condition `(A1-1)`** (`arXiv:2509.01519`, Proposition 3.1, Eqs. `(3.3)`–`(3.7)`):
under `(H1)`, `(H2)`, `hd.IsStable`, and $f(0) = 0$, the deterministic delay solution $X^\xi_t$
converges exponentially to $0 \in D_r$ as $t \to \infty$ for every $\xi \in D_r$. -/
theorem detSolution_tendsto_zero (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hf0 : f 0 = 0) (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    (ξ : ExpCadlagPath n r) :
    Tendsto (fun t : ℝ≥0 ↦ ‖detSolution r f ξ t‖) atTop (𝓝 0) := by
  let y := forcedDelaySol r f ξ 0
  have hy_spec := forcedDelaySol_spec hr hf hf_meas hd hstab ξ IsCadlag.const rfl
  have hy0 : y 0 = ξ ⟨0, le_rfl⟩ := hy_spec.at_zero rfl
  let M : ℝ → ℝ := fun t ↦
    ‖ξ ⟨0, le_rfl⟩‖ ^ 2 + hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) +
      hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)
  have hM_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ M t := fun t ht ↦ by
    dsimp only [M]
    have h1 : 0 ≤ hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) :=
      mul_nonneg (mul_nonneg (mul_nonneg hd.lam1_nonneg ht) (sq_nonneg _))
        (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    have h2 : 0 ≤ hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
        (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
        (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le)
    linarith [sq_nonneg ‖ξ ⟨0, le_rfl⟩‖]
  have hM_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → M s ≤ M t := fun s t hs hst ↦ by
    dsimp only [M]
    have h1 : hd.lam1 * s * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) ≤
        hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) := by
      gcongr
      · exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
      · exact hd.lam1_nonneg
    have h2 : hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ∫ v in (0 : ℝ)..s, Real.exp ((2 - hd.q1) * r * v) ≤
        hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          ∫ v in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * v) := by
      gcongr
      · exact mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
          (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      · exact intervalIntegral.integral_mono_interval le_rfl hs hst
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
    linarith
  have h_energy : ∀ t : ℝ, 0 ≤ t → Real.exp (2 * r * t) * ‖y t.toNNReal‖ ^ 2 ≤ M t := by
    intro t ht
    obtain ⟨_, Cg, _, hCg_nn, _, hCg⟩ :=
      bddAbove_norm_drift_segment hr hf ξ hy_spec.1 hy0 t.toNNReal
    let g : ℝ → Euc n := fun s ↦ if 0 ≤ s ∧ s ≤ t then f (segment ξ y s.toNNReal) else 0
    have hg_sm : StronglyMeasurable g :=
      StronglyMeasurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := t))
        (hf_meas.comp ((measurable_segment_nnreal ξ hy_spec.1 hy0).comp
          continuous_real_toNNReal.measurable)).stronglyMeasurable
        stronglyMeasurable_const
    have hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ Cg := fun s ↦ by
      dsimp only [g]; split_ifs with hs
      · exact hCg s.toNNReal (Real.toNNReal_le_toNNReal hs.2)
      · rw [norm_zero]; exact hCg_nn
    let utilde : ℝ → Euc n := fun u ↦ ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩ + ∫ s in (0 : ℝ)..u, g s
    have hutilde_eq : ∀ u : ℝ, 0 ≤ u → u ≤ t → utilde u = y u.toNNReal := fun u hu0 hut ↦ by
      dsimp only [utilde]
      have hsol_u := hy_spec.2 u.toNNReal
      simp only [add_zero, Real.coe_toNNReal u hu0, ← Pi.zero_def] at hsol_u
      change y u.toNNReal =
        ξ ⟨0, le_rfl⟩ + ∫ s in (0 : ℝ)..u, f (segment ξ y s.toNNReal) at hsol_u
      rw [hsol_u]
      congr 1
      rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp only [g, hs.1.le, hs.2.trans hut, and_self, ↓reduceIte]
    have hcr := exp_mul_norm_sq_eq_integral hg_sm hg_bdd
      (ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩) (fun _ _ ↦ rfl) r t ht
    change Real.exp (2 * r * t) * ‖utilde t‖ ^ 2 - ‖ξ ⟨0, le_rfl⟩‖ ^ 2 =
      ∫ s in (0 : ℝ)..t,
        Real.exp (2 * r * s) * (2 * r * ‖utilde s‖ ^ 2 + 2 * inner ℝ (utilde s) (g s)) at hcr
    rw [hutilde_eq t ht le_rfl] at hcr
    have hcr_congr : (∫ s in (0 : ℝ)..t,
        Real.exp (2 * r * s) * (2 * r * ‖utilde s‖ ^ 2 + 2 * inner ℝ (utilde s) (g s))) =
        ∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
          (2 * r * ‖y s.toNNReal‖ ^ 2 +
            2 * inner ℝ (y s.toNNReal) (f (segment ξ y s.toNNReal))) := by
      simp_rw [intervalIntegral.integral_of_le ht]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [hutilde_eq s hs.1.le hs.2]
      simp only [g, hs.1.le, hs.2, and_self, ↓reduceIte]
    rw [hcr_congr] at hcr
    let rhs : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
      (hd.K1 * (∫ θ : NonposReal, hd.H (segment ξ y s.toNNReal θ) 0 ∂hd.μ1) -
        hd.K2 * hd.H (y s.toNNReal) 0 +
        hd.lam1 * (∫ θ : NonposReal, ‖segment ξ y s.toNNReal θ‖ ^ 2 ∂hd.μ2) -
        (hd.lam2 - 2 * r) * ‖y s.toNNReal‖ ^ 2)
    have h_pt : ∀ s ∈ Set.Ioc 0 t,
        Real.exp (2 * r * s) * (2 * r * ‖y s.toNNReal‖ ^ 2 +
          2 * inner ℝ (y s.toNNReal) (f (segment ξ y s.toNNReal))) ≤ rhs s := fun s _ ↦ by
      let φ := segment ξ y s.toNNReal
      have hφ0 : φ ⟨0, le_rfl⟩ = y s.toNNReal := by
        have hy_cad : IsCadlag y := hy_spec.1
        have hy0' : y 0 = ξ ⟨0, le_rfl⟩ := hy0
        dsimp only [φ]
        rw [segment_apply hy_cad hy0' s.toNNReal ⟨0, le_rfl⟩, add_zero,
          splicePath_of_nonneg ξ hy0' (show (0 : ℝ) ≤ (s.toNNReal : ℝ) from s.toNNReal.2)]
        rfl
      have hdiss := hd.dissipative φ 0
      simp only [hf0, sub_zero, ExpCadlagPath.coe_zero, Pi.zero_apply] at hdiss
      rw [hφ0] at hdiss
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      dsimp only [rhs, φ] at hdiss ⊢
      linarith
    have hint_lhs : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (2 * r * s) * (2 * r * ‖y s.toNNReal‖ ^ 2 +
          2 * inner ℝ (y s.toNNReal) (f (segment ξ y s.toNNReal)))) volume 0 t := by
      have hcongr : EqOn
          (fun s : ℝ ↦ Real.exp (2 * r * s) *
            (2 * r * ‖utilde s‖ ^ 2 + 2 * inner ℝ (utilde s) (g s)))
          (fun s : ℝ ↦ Real.exp (2 * r * s) * (2 * r * ‖y s.toNNReal‖ ^ 2 +
            2 * inner ℝ (y s.toNNReal) (f (segment ξ y s.toNNReal)))) (Set.Ioc 0 t) :=
        fun s hs ↦ by
          dsimp only; rw [hutilde_eq s hs.1.le hs.2]
          simp only [g, hs.1.le, hs.2, and_self, ↓reduceIte]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht]
      exact IntegrableOn.congr_fun
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp
          (intervalIntegrable_exp_mul_inner_primitive hr hg_sm hg_bdd
            (ξ ⟨0, Set.mem_Iic.mpr le_rfl⟩) ht))
        hcongr measurableSet_Ioc
    have hH_sharp := integral_exp_mul_delay_H_zero_sharp_le hr hd.q1_pos hd.q2_pos hd.K_nonneg
      hd.expMoment_μ1 hd.continuous_H (fun a b ↦ hd.H_nonneg a b) hd.H_growth hy_spec.1 hy0 ht
    have hy_sq := integral_exp_mul_delay_sq_le hr hd.expMoment_μ2 hy_spec.1 hy0 ht
    let f1 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
      (∫ θ : NonposReal, hd.H (segment ξ y s.toNNReal θ) 0 ∂hd.μ1)
    let f2 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) * hd.H (y s.toNNReal) 0
    let f3 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) *
      (∫ θ : NonposReal, ‖segment ξ y s.toNNReal θ‖ ^ 2 ∂hd.μ2)
    let f4 : ℝ → ℝ := fun s ↦ Real.exp (2 * r * s) * ‖y s.toNNReal‖ ^ 2
    have h_rhs_eq : rhs = fun s ↦
        hd.K1 * f1 s - hd.K2 * f2 s + hd.lam1 * f3 s - (hd.lam2 - 2 * r) * f4 s := by
      ext s; dsimp only [rhs, f1, f2, f3, f4]; ring
    obtain ⟨My, hMy⟩ := (isBounded_image_of_isCadlag_of_isCompact
      (f := fun x : ℝ≥0 ↦ ‖y x‖) (hy_spec.1.continuous_comp continuous_norm) isCompact_Icc).bddAbove
    have hf2_int : IntervalIntegrable f2 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht]
      have hm : Measurable f2 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((hd.continuous_H.comp (continuous_id.prodMk continuous_const)).measurable.comp
            ((stronglyMeasurable_nnreal_of_isCadlag hy_spec.1).measurable.comp
              continuous_real_toNNReal.measurable))
      refine (integrableOn_const (C := Real.exp (2 * r * t) * (hd.K * (max My 0) ^ hd.q1))
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _))]
      have hst : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs.2
      have hH0 : hd.H (y s.toNNReal) 0 ≤ hd.K * (max My 0) ^ hd.q1 := by
        have h0q : ‖(0 : Euc n)‖ ^ hd.q2 = 0 := by simp [Real.zero_rpow hd.q2_pos.ne']
        have h1 := hd.H_growth (y s.toNNReal) 0
        have h2 : ‖y s.toNNReal‖ ^ hd.q1 ≤ (max My 0) ^ hd.q1 :=
          Real.rpow_le_rpow (norm_nonneg _)
            ((hMy ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)) hd.q1_pos.le
        nlinarith [hd.K_nonneg]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
        hH0 (hd.H_nonneg _ _) (Real.exp_pos _).le
    have hf4_int : IntervalIntegrable f4 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht]
      have hm : Measurable f4 :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((continuous_norm.pow 2).measurable.comp
            ((stronglyMeasurable_nnreal_of_isCadlag hy_spec.1).measurable.comp
              continuous_real_toNNReal.measurable))
      refine (integrableOn_const (C := Real.exp (2 * r * t) * (max My 0) ^ 2)
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hst : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs.2
      have hy_le : ‖y s.toNNReal‖ ≤ max My 0 :=
        (hMy ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) hy_le 2) (sq_nonneg _) (Real.exp_pos _).le
    have hf1_int : IntervalIntegrable f1 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht]
      have hsm_y := stronglyMeasurable_of_rightContinuous_real
        (isCadlag_splicePath ξ hy_spec.1 hy0).isRightContinuous
      let G : ℝ × NonposReal → ℝ := fun p ↦
        Real.exp (2 * r * p.1) * hd.H (splicePath ξ y (p.1 + (p.2 : ℝ))) 0
      have hG_sm : StronglyMeasurable G :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
          ((hd.continuous_H.comp (continuous_id.prodMk continuous_const)).measurable.comp
            (hsm_y.measurable.comp (continuous_fst.add
              (continuous_subtype_val.comp continuous_snd)).measurable)).stronglyMeasurable
      let CG : ℝ := Real.exp (2 * r * t) * hd.K * (‖ξ‖ ^ hd.q1 + (max My 0) ^ hd.q1)
      have hCG_nn : 0 ≤ CG :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le hd.K_nonneg)
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (le_max_right _ _) _))
      have hμq := hasExpMoment_mono (le_max_right _ _) hd.expMoment_μ1
      have hG_bdd : ∀ s ∈ Set.Ioc 0 t, ∀ θ : NonposReal,
          ‖G (s, θ)‖ ≤ CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) := fun s hs θ ↦ by
        dsimp only [G]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _))]
        have hexp_s : Real.exp (2 * r * s) ≤ Real.exp (2 * r * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity))
        by_cases hle : s + (θ : ℝ) ≤ 0
        · rw [splicePath_of_nonpos _ _ hle]
          have hH0 : hd.H (ξ ⟨s + (θ : ℝ), hle⟩) 0 ≤ hd.K * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ hd.q1 := by
            simpa [Real.zero_rpow hd.q2_pos.ne'] using
              hd.H_growth (ξ ⟨s + (θ : ℝ), hle⟩) 0
          have hnorm_xi : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ := by
            have h1 := ExpCadlagPath.exp_mul_norm_le_norm ξ ⟨s + (θ : ℝ), hle⟩
            change Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ≤ ‖ξ‖ at h1
            calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖
                = Real.exp (-r * (s + (θ : ℝ))) *
                    (Real.exp (r * (s + (θ : ℝ))) * ‖ξ ⟨s + (θ : ℝ), hle⟩‖) := by
                  rw [← mul_assoc, ← Real.exp_add]; simp
              _ ≤ Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖ :=
                  mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          have hrp : ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ hd.q1 ≤
              Real.exp (-(hd.q1 * r) * (θ : ℝ)) * ‖ξ‖ ^ hd.q1 := by
            calc ‖ξ ⟨s + (θ : ℝ), hle⟩‖ ^ hd.q1
                ≤ (Real.exp (-r * (s + (θ : ℝ))) * ‖ξ‖) ^ hd.q1 :=
                  Real.rpow_le_rpow (norm_nonneg _) hnorm_xi hd.q1_pos.le
              _ = Real.exp (-(hd.q1 * r) * (s + (θ : ℝ))) * ‖ξ‖ ^ hd.q1 := by
                  rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
                  congr 2; ring
              _ ≤ Real.exp (-(hd.q1 * r) * (θ : ℝ)) * ‖ξ‖ ^ hd.q1 :=
                  mul_le_mul_of_nonneg_right
                    (Real.exp_le_exp.mpr
                      (by linarith [mul_nonneg (mul_nonneg hd.q1_pos.le hr.le) hs.1.le]))
                    (Real.rpow_nonneg (norm_nonneg _) _)
          calc Real.exp (2 * r * s) * hd.H (ξ ⟨s + (θ : ℝ), hle⟩) 0
              ≤ Real.exp (2 * r * t) * (hd.K * (Real.exp (-(hd.q1 * r) * (θ : ℝ)) * ‖ξ‖ ^ hd.q1)) :=
                mul_le_mul hexp_s (hH0.trans (mul_le_mul_of_nonneg_left hrp hd.K_nonneg))
                  (hd.H_nonneg _ _) (Real.exp_pos _).le
            _ ≤ CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) := by
                dsimp only [CG]
                have : ‖ξ‖ ^ hd.q1 ≤ ‖ξ‖ ^ hd.q1 + (max My 0) ^ hd.q1 := by
                  linarith [Real.rpow_nonneg (le_max_right My 0) hd.q1]
                have hnn : 0 ≤ Real.exp (2 * r * t) * hd.K * Real.exp (-(hd.q1 * r) * (θ : ℝ)) :=
                  mul_nonneg (mul_nonneg (Real.exp_pos _).le hd.K_nonneg) (Real.exp_pos _).le
                nlinarith
        · have hpos := not_le.mp hle
          have hst : (s + (θ : ℝ)).toNNReal ≤ t.toNNReal :=
            Real.toNNReal_le_toNNReal (by linarith [show (θ : ℝ) ≤ 0 from θ.2, hs.2])
          have hnn : (⟨s + (θ : ℝ), hpos.le⟩ : ℝ≥0) = (s + (θ : ℝ)).toNNReal :=
            Subtype.ext (Real.coe_toNNReal _ hpos.le).symm
          rw [splicePath_of_pos _ _ hpos, hnn]
          have hH_le : hd.H (y (s + (θ : ℝ)).toNNReal) 0 ≤ hd.K * (max My 0) ^ hd.q1 := by
            have h0q : ‖(0 : Euc n)‖ ^ hd.q2 = 0 := by simp [Real.zero_rpow hd.q2_pos.ne']
            have h1 := hd.H_growth (y (s + (θ : ℝ)).toNNReal) 0
            have h2 : ‖y (s + (θ : ℝ)).toNNReal‖ ^ hd.q1 ≤ (max My 0) ^ hd.q1 :=
              Real.rpow_le_rpow (norm_nonneg _)
                ((hMy ⟨_, ⟨zero_le, hst⟩, rfl⟩).trans (le_max_left _ _)) hd.q1_pos.le
            nlinarith [hd.K_nonneg]
          have hexp1 : 1 ≤ Real.exp (-(hd.q1 * r) * (θ : ℝ)) :=
            Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
              (neg_nonpos.mpr (mul_nonneg hd.q1_pos.le hr.le)) θ.2)
          calc Real.exp (2 * r * s) * hd.H (y (s + (θ : ℝ)).toNNReal) 0
              ≤ Real.exp (2 * r * t) * (hd.K * (max My 0) ^ hd.q1) :=
                mul_le_mul hexp_s hH_le (hd.H_nonneg _ _) (Real.exp_pos _).le
            _ ≤ CG := by
                dsimp only [CG]
                have : 0 ≤ Real.exp (2 * r * t) * hd.K * ‖ξ‖ ^ hd.q1 :=
                  mul_nonneg (mul_nonneg (Real.exp_pos _).le hd.K_nonneg)
                    (Real.rpow_nonneg (norm_nonneg _) _)
                linarith
            _ ≤ CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) := le_mul_of_one_le_right hCG_nn hexp1
      have hcongr : EqOn (fun s : ℝ ↦ ∫ θ : NonposReal, G (s, θ) ∂hd.μ1) f1 (Set.Ioc 0 t) :=
        fun s hs ↦ by
          dsimp only [f1, G]; rw [integral_const_mul]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          have hy_cad : IsCadlag y := hy_spec.1
          have hy0' : y 0 = ξ ⟨0, le_rfl⟩ := hy0
          dsimp only
          rw [segment_apply hy_cad hy0' s.toNNReal θ, Real.coe_toNNReal s hs.1.le]
      refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioc
      refine (integrableOn_const (C := CG * expMoment hd.μ1 (hd.q1 * r))
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
        (hG_sm.integral_prod_right (ν := hd.μ1)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      have hint_s : Integrable (fun θ : NonposReal ↦ G (s, θ)) hd.μ1 :=
        (hμq.const_mul CG).mono'
          (hG_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall (hG_bdd s hs))
      rw [Real.norm_of_nonneg
        (integral_nonneg fun θ ↦ mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _))]
      calc ∫ θ : NonposReal, G (s, θ) ∂hd.μ1
          ≤ ∫ θ : NonposReal, CG * Real.exp (-(hd.q1 * r) * (θ : ℝ)) ∂hd.μ1 :=
            integral_mono hint_s (hμq.const_mul CG) (fun θ ↦ (le_abs_self _).trans (hG_bdd s hs θ))
        _ = CG * expMoment hd.μ1 (hd.q1 * r) := by rw [integral_const_mul]; rfl
    have hf3_int : IntervalIntegrable f3 volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht]
      obtain ⟨Ru, _, hRu_pos, _, hRu, _⟩ :=
        bddAbove_norm_drift_segment hr hf ξ hy_spec.1 hy0 t.toNNReal
      let G3 : ℝ × NonposReal → ℝ := fun p ↦
        Real.exp (2 * r * p.1) * ‖splicePath ξ y (p.1 + (p.2 : ℝ))‖ ^ 2
      have hsm_y := stronglyMeasurable_of_rightContinuous_real
        (isCadlag_splicePath ξ hy_spec.1 hy0).isRightContinuous
      have hG3_sm : StronglyMeasurable G3 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
          ((continuous_norm.pow 2).measurable.comp (hsm_y.measurable.comp
            (continuous_fst.add
              (continuous_subtype_val.comp continuous_snd)).measurable)).stronglyMeasurable
      have hcongr : EqOn (fun s : ℝ ↦ ∫ θ : NonposReal, G3 (s, θ) ∂hd.μ2) f3 (Set.Ioc 0 t) :=
        fun s hs ↦ by
          dsimp only [f3, G3]; rw [integral_const_mul]; congr 1
          refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
          have hy_cad : IsCadlag y := hy_spec.1
          have hy0' : y 0 = ξ ⟨0, le_rfl⟩ := hy0
          dsimp only
          rw [segment_apply hy_cad hy0' s.toNNReal θ, Real.coe_toNNReal s hs.1.le]
      refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ioc
      refine (integrableOn_const (C := Real.exp (2 * r * t) * Ru ^ 2 * expMoment hd.μ2 (2 * r))
        (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono'
        (hG3_sm.integral_prod_right (ν := hd.μ2)).aestronglyMeasurable
        (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
      have hG3_bdd : ∀ θ : NonposReal,
          ‖G3 (s, θ)‖ ≤
            (Real.exp (2 * r * t) * Ru ^ 2) * Real.exp (-(2 * r) * (θ : ℝ)) := fun θ ↦ by
        dsimp only [G3]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        have hseg_eq : splicePath ξ y (s + (θ : ℝ)) = segment ξ y s.toNNReal θ := by
          have hy_cad : IsCadlag y := hy_spec.1
          have hy0' : y 0 = ξ ⟨0, le_rfl⟩ := hy0
          rw [segment_apply hy_cad hy0' s.toNNReal θ, Real.coe_toNNReal s hs.1.le]
        rw [hseg_eq]
        have hnorm1 : ‖segment ξ y s.toNNReal θ‖ ≤ Ru * Real.exp (-r * (θ : ℝ)) := by
          have h1 := ExpCadlagPath.exp_mul_norm_le_norm (segment ξ y s.toNNReal) θ
          change Real.exp (r * (θ : ℝ)) *
            ‖segment ξ y s.toNNReal θ‖ ≤ ‖segment ξ y s.toNNReal‖ at h1
          have h2 := h1.trans (hRu s.toNNReal (Real.toNNReal_le_toNNReal hs.2))
          calc ‖segment ξ y s.toNNReal θ‖
              = Real.exp (-r * (θ : ℝ)) *
                  (Real.exp (r * (θ : ℝ)) * ‖segment ξ y s.toNNReal θ‖) := by
                rw [← mul_assoc, ← Real.exp_add]; simp
            _ ≤ Real.exp (-r * (θ : ℝ)) * Ru := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = Ru * Real.exp (-r * (θ : ℝ)) := mul_comm _ _
        have hsq : ‖segment ξ y s.toNNReal θ‖ ^ 2 ≤ Ru ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
          calc ‖segment ξ y s.toNNReal θ‖ ^ 2 ≤ (Ru * Real.exp (-r * (θ : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
            _ = Ru ^ 2 * Real.exp (-(2 * r) * (θ : ℝ)) := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        calc Real.exp (2 * r * s) * ‖segment ξ y s.toNNReal θ‖ ^ 2
            ≤ Real.exp (2 * r * t) * (Ru ^ 2 * Real.exp (-(2 * r) * (θ : ℝ))) :=
              mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
                hsq (sq_nonneg _) (Real.exp_pos _).le
          _ = (Real.exp (2 * r * t) * Ru ^ 2) * Real.exp (-(2 * r) * (θ : ℝ)) := by ring
      have hint_s : Integrable (fun θ : NonposReal ↦ G3 (s, θ)) hd.μ2 :=
        (hd.expMoment_μ2.const_mul (Real.exp (2 * r * t) * Ru ^ 2)).mono'
          (hG3_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall hG3_bdd)
      rw [Real.norm_of_nonneg
        (integral_nonneg fun θ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      calc ∫ θ : NonposReal, G3 (s, θ) ∂hd.μ2
          ≤ ∫ θ : NonposReal,
              (Real.exp (2 * r * t) * Ru ^ 2) * Real.exp (-(2 * r) * (θ : ℝ)) ∂hd.μ2 :=
            integral_mono hint_s (hd.expMoment_μ2.const_mul _)
              (fun θ ↦ (le_abs_self _).trans (hG3_bdd θ))
        _ = Real.exp (2 * r * t) * Ru ^ 2 * expMoment hd.μ2 (2 * r) := by
            rw [integral_const_mul]; rfl
    have hint_rhs : IntervalIntegrable rhs volume 0 t := by
      rw [h_rhs_eq]
      exact ((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2)).add
        (hf3_int.const_mul hd.lam1) |>.sub (hf4_int.const_mul (hd.lam2 - 2 * r))
    have h_int_lhs : (∫ s in (0 : ℝ)..t, Real.exp (2 * r * s) *
          (2 * r * ‖y s.toNNReal‖ ^ 2 +
            2 * inner ℝ (y s.toNNReal) (f (segment ξ y s.toNNReal)))) ≤
        ∫ s in (0 : ℝ)..t, rhs s := by
      simp_rw [intervalIntegral.integral_of_le ht]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hint_lhs)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) ht).mp hint_rhs)
        (ae_restrict_mem measurableSet_Ioc |>.mono h_pt)
    have h_rhs_val : (∫ s in (0 : ℝ)..t, rhs s) =
        hd.K1 * (∫ s in (0 : ℝ)..t, f1 s) - hd.K2 * (∫ s in (0 : ℝ)..t, f2 s) +
          hd.lam1 * (∫ s in (0 : ℝ)..t, f3 s) -
          (hd.lam2 - 2 * r) * (∫ s in (0 : ℝ)..t, f4 s) := by
      rw [h_rhs_eq,
        intervalIntegral.integral_sub
          (((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2)).add
            (hf3_int.const_mul hd.lam1))
          (hf4_int.const_mul (hd.lam2 - 2 * r)),
        intervalIntegral.integral_add
          ((hf1_int.const_mul hd.K1).sub (hf2_int.const_mul hd.K2))
          (hf3_int.const_mul hd.lam1),
        intervalIntegral.integral_sub (hf1_int.const_mul hd.K1) (hf2_int.const_mul hd.K2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hf2_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, f2 s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le (hd.H_nonneg _ _)
    have hf4_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, f4 s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    obtain ⟨hstab1, hstab2⟩ := hstab
    have hK_term : hd.K1 * (∫ s in (0 : ℝ)..t, f1 s) - hd.K2 * (∫ s in (0 : ℝ)..t, f2 s) ≤
        hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
          (∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)) := by
      have h1 : hd.K1 * (∫ s in (0 : ℝ)..t, f1 s) ≤
          hd.K1 * (hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
            (∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)) +
            expMoment hd.μ1 (2 * r) * (∫ s in (0 : ℝ)..t, f2 s)) :=
        mul_le_mul_of_nonneg_left hH_sharp hd.K1_nonneg
      nlinarith
    have hlam_term : hd.lam1 * (∫ s in (0 : ℝ)..t, f3 s) -
        (hd.lam2 - 2 * r) * (∫ s in (0 : ℝ)..t, f4 s) ≤
        hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) := by
      have h1 : hd.lam1 * (∫ s in (0 : ℝ)..t, f3 s) ≤
          hd.lam1 * (t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) +
            expMoment hd.μ2 (2 * r) * (∫ s in (0 : ℝ)..t, f4 s)) :=
        mul_le_mul_of_nonneg_left hy_sq hd.lam1_nonneg
      nlinarith
    dsimp only [M]; linarith
  have hnorm_det_le : ∀ t : ℝ≥0, ‖detSolution r f ξ t‖ ≤
      Real.exp (-r * (t : ℝ)) * ‖ξ‖ + Real.sqrt (Real.exp (-2 * r * (t : ℝ)) * M (t : ℝ)) := by
    intro t
    have hns := norm_segment_le hr hy_spec.1 hy0 t
    have hsup_le : sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖) '' Set.Icc 0 t) ≤
        Real.sqrt (M (t : ℝ)) := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, t.2⟩, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_coe : (u : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hu.2
      have hsq : (Real.exp (r * (u : ℝ)) * ‖y u‖) ^ 2 ≤ M (t : ℝ) := by
        calc (Real.exp (r * (u : ℝ)) * ‖y u‖) ^ 2
            = Real.exp (2 * r * (u : ℝ)) * ‖y u‖ ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
          _ ≤ M (u : ℝ) := by simpa using h_energy (u : ℝ) u.2
          _ ≤ M (t : ℝ) := hM_mono (u : ℝ) (t : ℝ) u.2 hu_coe
      exact Real.le_sqrt_of_sq_le hsq
    have hmul : Real.exp (-r * (t : ℝ)) *
        sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖) '' Set.Icc 0 t) ≤
        Real.sqrt (Real.exp (-2 * r * (t : ℝ)) * M (t : ℝ)) := by
      calc Real.exp (-r * (t : ℝ)) *
            sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖) '' Set.Icc 0 t)
          ≤ Real.exp (-r * (t : ℝ)) * Real.sqrt (M (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hsup_le (Real.exp_pos _).le
        _ = Real.sqrt ((Real.exp (-r * (t : ℝ))) ^ 2) * Real.sqrt (M (t : ℝ)) := by
            rw [Real.sqrt_sq (Real.exp_pos _).le]
        _ = Real.sqrt (Real.exp (-2 * r * (t : ℝ)) * M (t : ℝ)) := by
            rw [← Real.sqrt_mul (sq_nonneg _), ← Real.exp_nat_mul]; congr 3; ring
    dsimp only [detSolution]
    have hns' : ‖segment ξ y t‖ ≤
        Real.exp (-r * (t : ℝ)) * ‖ξ‖ +
          Real.exp (-r * (t : ℝ)) *
            sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖y u‖) '' Set.Icc 0 t) := hns
    dsimp only [y] at hns'
    linarith
  -- Show `Real.exp (-2 * r * t) * M t → 0` as `t → atTop` for all `q₁ > 0`
  let α : ℝ := min (2 * r) (hd.q1 * r)
  have hα : 0 < α := lt_min (by positivity) (mul_pos hd.q1_pos hr)
  have hint_exp_bound : ∀ t : ℝ, 0 ≤ t →
      Real.exp (-2 * r * t) * (∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)) ≤
        t * Real.exp (-α * t) := by
    intro t ht
    have hpt : ∀ s ∈ Set.Icc 0 t,
        Real.exp ((2 - hd.q1) * r * s) ≤ Real.exp ((2 * r - α) * t) := fun s hs ↦ by
      refine Real.exp_le_exp.mpr ?_
      rcases le_total hd.q1 2 with hq2 | hq2
      · have hα_eq : α = hd.q1 * r := min_eq_right (by nlinarith [hr])
        have h1 : (2 - hd.q1) * r * s ≤ (2 - hd.q1) * r * t :=
          mul_le_mul_of_nonneg_left hs.2 (by nlinarith [hr])
        have h2 : (2 - hd.q1) * r * t = (2 * r - α) * t := by rw [hα_eq]; ring
        linarith
      · have hα_eq : α = 2 * r := min_eq_left (by nlinarith [hr])
        have h1 : (2 - hd.q1) * r * s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hr]) hs.1
        have h2 : (2 * r - α) * t = 0 := by rw [hα_eq]; ring
        linarith
    have hint_le : (∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)) ≤
        t * Real.exp ((2 * r - α) * t) := by
      calc (∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s))
          ≤ ∫ _ in (0 : ℝ)..t, Real.exp ((2 * r - α) * t) :=
            intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) 0 t)
              intervalIntegrable_const hpt
        _ = t * Real.exp ((2 * r - α) * t) := by simp [smul_eq_mul]
    calc Real.exp (-2 * r * t) * (∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s))
        ≤ Real.exp (-2 * r * t) * (t * Real.exp ((2 * r - α) * t)) :=
          mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ = t * (Real.exp (-2 * r * t) * Real.exp ((2 * r - α) * t)) := by ring
      _ = t * Real.exp (-α * t) := by rw [← Real.exp_add]; congr 2; ring
  have h_lim1 : Tendsto (fun t : ℝ ↦ Real.exp (-r * t) * ‖ξ‖) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 r hr).mul_const ‖ξ‖
    simpa [Real.rpow_zero] using h0
  have h_lim2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * r * t) * M t) atTop (𝓝 0) := by
    have h0_const :
        Tendsto (fun t : ℝ ↦ Real.exp (-2 * r * t) * ‖ξ ⟨0, le_rfl⟩‖ ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (2 * r) (by positivity)).mul_const
        (‖ξ ⟨0, le_rfl⟩‖ ^ 2)
      have heq : (fun t : ℝ ↦ Real.exp (-2 * r * t) * ‖ξ ⟨0, le_rfl⟩‖ ^ 2) =
          fun t : ℝ ↦ t ^ (0 : ℝ) * Real.exp (-(2 * r) * t) * ‖ξ ⟨0, le_rfl⟩‖ ^ 2 := by
        ext t; simp [Real.rpow_zero]
      rw [heq]; simpa using h
    have h0_lin : Tendsto (fun t : ℝ ↦
        Real.exp (-2 * r * t) * (hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * r) (by positivity)).mul_const
        (hd.lam1 * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r))
      have heq : (fun t : ℝ ↦
          Real.exp (-2 * r * t) * (hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r))) =
          fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-(2 * r) * t) *
            (hd.lam1 * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) := by
        ext t; simp [Real.rpow_one]; ring_nf
      rw [heq]; simpa using h
    let C3 : ℝ := hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r)
    have hC3 : 0 ≤ C3 := mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
      (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    have h0_int : Tendsto (fun t : ℝ ↦
        Real.exp (-2 * r * t) * (C3 * ∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (h := fun t : ℝ ↦ C3 * (t * Real.exp (-α * t))) tendsto_const_nhds
        (by
          have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 α hα).mul_const C3
          have heq : (fun t : ℝ ↦ C3 * (t * Real.exp (-α * t))) =
              fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-α * t) * C3 := by
            ext t; simp [Real.rpow_one]; ring
          rw [heq]; simpa using h)
        (eventually_atTop.mpr ⟨0, fun t ht ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg hC3
            (intervalIntegral.integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le))⟩)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ by
          have h1 := mul_le_mul_of_nonneg_left (hint_exp_bound t ht) hC3
          calc Real.exp (-2 * r * t) *
                (C3 * ∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s))
              = C3 * (Real.exp (-2 * r * t) *
                  ∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)) := by ring
            _ ≤ C3 * (t * Real.exp (-α * t)) := h1⟩)
    have hsum := (h0_const.add h0_lin).add h0_int
    simp only [add_zero] at hsum
    have heq : (fun t : ℝ ↦ Real.exp (-2 * r * t) * M t) = fun t : ℝ ↦
        Real.exp (-2 * r * t) * ‖ξ ⟨0, le_rfl⟩‖ ^ 2 +
          Real.exp (-2 * r * t) * (hd.lam1 * t * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r)) +
          Real.exp (-2 * r * t) * (C3 * ∫ s in (0 : ℝ)..t, Real.exp ((2 - hd.q1) * r * s)) := by
      ext t; dsimp only [M, C3]; ring
    rwa [heq]
  have h_upper : Tendsto (fun t : ℝ≥0 ↦
      Real.exp (-r * (t : ℝ)) * ‖ξ‖ + Real.sqrt (Real.exp (-2 * r * (t : ℝ)) * M (t : ℝ)))
      atTop (𝓝 0) := by
    have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    have h1 := h_lim1.comp hcoe
    have h2 := (Real.continuous_sqrt.tendsto 0).comp (h_lim2.comp hcoe)
    rw [Real.sqrt_zero] at h2
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall hnorm_det_le)

end DeterministicStability

end Papers.arxiv_2509_01519
