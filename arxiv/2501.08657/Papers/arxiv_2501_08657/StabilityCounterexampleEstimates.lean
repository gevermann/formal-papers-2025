module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus
public import Papers.arxiv_2501_08657.StabilityCounterexampleProfiles

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2501_08657.StabilityCounterexampleMobius

/-!
# Fractional Estimates and Uniform Right-Hand Side Decay (`Lemma \ref{stability}`)

Establishes the fractional operator bounds for `stabilityCeApprox` (`gScaled` and `hBump`),
verifies that `stabilityCeApprox ε` is a classical viscosity supersolution of
$\mathcal{I}^+_2 v_\varepsilon + v_\varepsilon^2 \le g_\varepsilon$ in $\mathbb{R}^2_+$, and
proves that `stabilityCeRhs ε x → 0` uniformly on $\mathbb{R}^2_+$ as $\varepsilon \to 0^+$.

## Main declarations

* `Papers.«arxiv-2501.08657».stabilityCeApprox_isViscositySupersol`: supersolution property of
  `stabilityCeApprox ε` with right-hand side `stabilityCeRhs ε`.
* `Papers.«arxiv-2501.08657».stabilityCeRhs_tendsto_zero`: uniform convergence
  `stabilityCeRhs ε x → 0` on $\mathbb{R}^2_+$ as $\varepsilon \to 0^+$.

## Source correspondence

Supports the erratum counterexample for `arXiv:2501.08657` (`main.tex`): Appendix A
(`Lemma \ref{stability}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Estimates for `stabilityCeApprox` and uniform decay of `stabilityCeRhs` -/

section CounterexampleEstimates

private lemma lastCoord_fin2 (x : EuclideanSpace ℝ (Fin 2)) : lastCoord x = x 1 := by
  rw [lastCoord_apply (by norm_num)]; rfl

private def gScaled (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  g1D (x 0 / etaScale ε)

private def hBump (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bump1D (x 0 / etaScale ε) * chi1D (x 1)

private lemma contDiff_gScaled (ε : ℝ) : ContDiff ℝ 2 (gScaled ε) :=
  contDiff_g1D.comp ((contDiff_coord2 0).div_const _)

private lemma contDiff_hBump (ε : ℝ) : ContDiff ℝ 2 (hBump ε) :=
  (contDiff_bump1D.comp ((contDiff_coord2 0).div_const _)).mul
    (contDiff_chi1D.comp (contDiff_coord2 1))

private lemma memGrowthSpace_gScaled (ε : ℝ) : MemGrowthSpace (1 / 4) (gScaled ε) :=
  MemGrowthSpaceOn.of_bounded (by norm_num) (halfSpacePos 2)
    (contDiff_gScaled ε).continuous.measurable (M := 1) fun x ↦ by
    dsimp only [gScaled]; rw [abs_of_pos (g1D_pos _)]; exact g1D_le_one _

private lemma memGrowthSpace_hBump (ε : ℝ) : MemGrowthSpace (1 / 4) (hBump ε) :=
  MemGrowthSpaceOn.of_bounded (by norm_num) (halfSpacePos 2)
    (contDiff_hBump ε).continuous.measurable (M := 1) fun x ↦ by
    dsimp only [hBump]
    rw [abs_of_nonneg (mul_nonneg (bump1D_nonneg _) (chi1D_nonneg _))]
    exact unit_mul_le_one (bump1D_le_one _) (chi1D_nonneg _) (chi1D_le_one _)

private lemma dirFracOp_gScaled {ε : ℝ} (hε : 0 < ε) (e : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    dirFracOp (1 / 4) e (gScaled ε) x =
      -c0Val * fracConst (1 / 4) * (|e 0| / etaScale ε) ^ (1 / 2 : ℝ) *
        (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) := by
  have heta : 0 < etaScale ε := etaScale_pos hε
  by_cases he0 : e 0 = 0
  · have hzero : ∀ τ : ℝ, secondDiffIntegrand (1 / 4) e (gScaled ε) x τ = 0 := fun τ ↦ by
      simp only [secondDiffIntegrand_def, gScaled, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, he0, mul_zero, add_zero, sub_zero]
      rw [show g1D (x 0 / etaScale ε) + g1D (x 0 / etaScale ε) -
        2 * g1D (x 0 / etaScale ε) = 0 by ring, zero_div]
    rw [dirFracOp_def, setIntegral_eq_zero_of_forall_eq_zero fun τ _ ↦ hzero τ, mul_zero,
      he0, abs_zero, zero_div, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
  · set a : ℝ := |e 0| / etaScale ε
    have ha : 0 < a := div_pos (abs_pos.mpr he0) heta
    set t : ℝ := x 0 / etaScale ε
    have heq_int : ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand (1 / 4) e (gScaled ε) x τ =
        a ^ (1 / 2 : ℝ) * g1DIntegral t := by
      have hcongr : Set.EqOn (secondDiffIntegrand (1 / 4) e (gScaled ε) x)
          (fun τ : ℝ ↦ a ^ (3 / 2 : ℝ) * g1DIntegrand t (a * τ)) (Set.Ioi 0) := by
        intro τ (hτ : 0 < τ)
        simp only [secondDiffIntegrand_def, gScaled, g1DIntegrand_def, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show 1 + 2 * (1 / 4 : ℝ) = 3 / 2 by norm_num, Real.mul_rpow ha.le hτ.le]
        have hpair : g1D ((x 0 + τ * e 0) / etaScale ε) + g1D ((x 0 - τ * e 0) / etaScale ε) =
            g1D (t + a * τ) + g1D (t - a * τ) := by
          rcases lt_or_gt_of_ne he0 with hneg | hpos
          · rw [add_comm (g1D ((x 0 + τ * e 0) / etaScale ε))]
            have hab : a = -e 0 / etaScale ε := by dsimp only [a]; rw [abs_of_neg hneg]
            congr 1 <;> congr 1 <;> dsimp only [t] <;> rw [hab] <;> ring
          · have hab : a = e 0 / etaScale ε := by dsimp only [a]; rw [abs_of_pos hpos]
            congr 1 <;> congr 1 <;> dsimp only [t] <;> rw [hab] <;> ring
        have hap : a ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
        rw [hpair, show g1D (x 0 / etaScale ε) = g1D t from rfl]
        field_simp [hap]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi (g1DIntegrand t) 0 ha
      simp only [mul_zero] at hsub
      rw [hsub, smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ha,
        show (3 / 2 : ℝ) + -1 = 1 / 2 by norm_num, ← g1DIntegral_def]
    rw [dirFracOp_def, heq_int, g1DIntegral_eq t]; ring

private lemma frame_first_coord_sq_sum (ξ : TauCeti.finiteOrthonormalFrame ℝ 2 2) :
    (frameVec ξ 0 0) ^ 2 + (frameVec ξ 1 0) ^ 2 = 1 := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Fintype.card (Fin 2) := by simp
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard
    ((frameVec_orthonormal ξ).comp _ Subtype.val_injective :
      Orthonormal ℝ (Set.univ.domRestrict (frameVec ξ)))
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hsum := b.sum_sq_inner_left e0
  have he0_norm : ‖e0‖ ^ 2 = 1 := by simp [e0]
  rw [he0_norm, Fin.sum_univ_two] at hsum
  have h0 : ⟪e0, b 0⟫_ℝ = frameVec ξ 0 0 := by
    rw [hb 0 (Set.mem_univ _)]; simp [e0, EuclideanSpace.inner_single_left]
  have h1 : ⟪e0, b 1⟫_ℝ = frameVec ξ 1 0 := by
    rw [hb 1 (Set.mem_univ _)]; simp [e0, EuclideanSpace.inner_single_left]
  rwa [h0, h1] at hsum

private def cFrame : ℝ := (1 / Real.sqrt 2) ^ (1 / 2 : ℝ)

private lemma cFrame_pos : 0 < cFrame := by dsimp only [cFrame]; positivity

private lemma frame_sum_sqrt_ge (ξ : TauCeti.finiteOrthonormalFrame ℝ 2 2) :
    cFrame ≤ ∑ i : Fin 2, |frameVec ξ i 0| ^ (1 / 2 : ℝ) := by
  have hsq := frame_first_coord_sq_sum ξ
  have hge : 1 / 2 ≤ max ((frameVec ξ 0 0) ^ 2) ((frameVec ξ 1 0) ^ 2) := by
    by_cases h : (frameVec ξ 0 0) ^ 2 ≤ (frameVec ξ 1 0) ^ 2
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (not_le.mp h).le]; linarith
  have hmax : 1 / Real.sqrt 2 ≤ max |frameVec ξ 0 0| |frameVec ξ 1 0| := by
    have hsq_r : (1 / Real.sqrt 2) ^ 2 ≤ (max |frameVec ξ 0 0| |frameVec ξ 1 0|) ^ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      have h2 : (max |frameVec ξ 0 0| |frameVec ξ 1 0|) ^ 2 =
          max ((frameVec ξ 0 0) ^ 2) ((frameVec ξ 1 0) ^ 2) := by
        rcases le_total |frameVec ξ 0 0| |frameVec ξ 1 0| with hab | hba
        · rw [max_eq_right hab, max_eq_right (sq_le_sq.mpr hab), sq_abs]
        · rw [max_eq_left hba, max_eq_left (sq_le_sq.mpr hba), sq_abs]
      linarith
    exact le_of_sq_le_sq hsq_r (by positivity)
  rw [Fin.sum_univ_two]
  have hp0 : 0 ≤ |frameVec ξ 0 0| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hp1 : 0 ≤ |frameVec ξ 1 0| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_max_iff.mp hmax with h0 | h1
  · have := Real.rpow_le_rpow (by positivity) h0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [cFrame]; linarith
  · have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [cFrame]; linarith

private lemma frameSumOp_gScaled_le {ε : ℝ} (hε : 0 < ε) (ξ : TauCeti.finiteOrthonormalFrame ℝ 2 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    frameSumOp (1 / 4) ξ (fun y ↦ ε * gScaled ε y) x ≤
      -(c0Val * fracConst (1 / 4) * cFrame) * (ε * (etaScale ε) ^ (-(1 / 2 : ℝ))) *
        (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) := by
  have heta : 0 < etaScale ε := etaScale_pos hε
  have hfc : 0 < fracConst (1 / 4) := fracConst_pos (by norm_num) (by norm_num)
  have hc0 : 0 < c0Val := c0Val_pos
  have hsum : frameSumOp (1 / 4) ξ (fun y ↦ ε * gScaled ε y) x =
      -(c0Val * fracConst (1 / 4)) * (ε * (etaScale ε) ^ (-(1 / 2 : ℝ))) *
        (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) *
        ∑ i : Fin 2, |frameVec ξ i 0| ^ (1 / 2 : ℝ) := by
    rw [frameSumOp_def]
    have hterm : ∀ i : Fin 2, dirFracOp (1 / 4) (frameVec ξ i) (fun y ↦ ε * gScaled ε y) x =
        -(c0Val * fracConst (1 / 4)) * (ε * (etaScale ε) ^ (-(1 / 2 : ℝ))) *
          (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) *
          |frameVec ξ i 0| ^ (1 / 2 : ℝ) := fun i ↦ by
      rw [dirFracOp_smul, dirFracOp_gScaled hε, Real.div_rpow (abs_nonneg _) heta.le,
        Real.rpow_neg heta.le, div_eq_mul_inv]; ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hsum]
  have hcoeff : 0 ≤ c0Val * fracConst (1 / 4) * (ε * (etaScale ε) ^ (-(1 / 2 : ℝ))) *
      (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) := by positivity
  linarith [mul_le_mul_of_nonneg_left (frame_sum_sqrt_ge ξ) hcoeff]

private lemma dirFracOp_hBump_le_four {ε : ℝ} (_hε : 0 < ε)
    {x e : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfSpacePos 2) (he : ‖e‖ = 1) :
    dirFracOp (1 / 4) e (hBump ε) x ≤ 4 * fracConst (1 / 4) := by
  have hx_mem := hx
  rw [mem_halfSpacePos_iff, lastCoord_fin2] at hx
  have hx_neg1 : -1 ≤ x 1 := by linarith
  have hx0 : hBump ε x = 0 := by
    dsimp only [hBump]; rw [chi1D_eq_zero_of_ge_neg_one hx_neg1, mul_zero]
  have hvanish : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, secondDiffIntegrand (1 / 4) e (hBump ε) x τ = 0 := by
    intro τ hτ
    have he1 : |e 1| ≤ 1 := by simpa [Real.norm_eq_abs, he] using PiLp.norm_apply_le e 1
    have hp : -1 ≤ x 1 + τ * e 1 := by nlinarith [(abs_le.mp he1).1, hτ.1, hτ.2]
    have hm : -1 ≤ x 1 - τ * e 1 := by nlinarith [(abs_le.mp he1).2, hτ.1, hτ.2]
    simp only [secondDiffIntegrand_def, hBump, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, chi1D_eq_zero_of_ge_neg_one hp, chi1D_eq_zero_of_ge_neg_one hm,
      chi1D_eq_zero_of_ge_neg_one hx_neg1]
    norm_num
  have hle_two : ∀ τ ∈ Set.Ioi (1 : ℝ),
      secondDiffIntegrand (1 / 4) e (hBump ε) x τ ≤ 2 * τ ^ (-(3 / 2 : ℝ)) := by
    intro τ (hτ : 1 < τ)
    have hτ0 : 0 < τ := zero_lt_one.trans hτ
    simp only [secondDiffIntegrand_def, hx0, mul_zero, sub_zero]
    rw [show 1 + 2 * (1 / 4 : ℝ) = 3 / 2 by norm_num, Real.rpow_neg hτ0.le, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hτ0.le _)
    have hb1 : hBump ε (x + τ • e) ≤ 1 :=
      unit_mul_le_one (bump1D_le_one _) (chi1D_nonneg _) (chi1D_le_one _)
    have hb2 : hBump ε (x - τ • e) ≤ 1 :=
      unit_mul_le_one (bump1D_le_one _) (chi1D_nonneg _) (chi1D_le_one _)
    linarith
  obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt ((contDiff_hBump ε).contDiffAt (x := x))
  have hint_sd := integrableOn_secondDiffIntegrand (by norm_num) (by norm_num)
    (memGrowthSpace_hBump ε) hx_mem hq he
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand (1 / 4) e (hBump ε) x τ =
      ∫ τ in Set.Ioi (1 : ℝ), secondDiffIntegrand (1 / 4) e (hBump ε) x τ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_sd.mono_set Set.Ioc_subset_Ioi_self)
        (hint_sd.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      setIntegral_eq_zero_of_forall_eq_zero hvanish, zero_add]
  have hmono : ∫ τ in Set.Ioi (1 : ℝ), secondDiffIntegrand (1 / 4) e (hBump ε) x τ ≤
      ∫ τ in Set.Ioi (1 : ℝ), 2 * τ ^ (-(3 / 2 : ℝ)) :=
    setIntegral_mono_on (hint_sd.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _)
      measurableSet_Ioi hle_two
  have hpow_val : ∫ τ in Set.Ioi (1 : ℝ), 2 * τ ^ (-(3 / 2 : ℝ)) = 4 := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  rw [dirFracOp_def, hsplit]
  linarith [mul_le_mul_of_nonneg_left (hmono.trans_eq hpow_val)
    (fracConst_pos (s := 1 / 4) (by norm_num) (by norm_num)).le]

private lemma integral_hBump_shift_le {ε : ℝ} (hε : 0 < ε)
    {x e : EuclideanSpace ℝ (Fin 2)} (hx : 0 < x 1) (he : ‖e‖ = 1)
    (hR : 2 < |x 0| / etaScale ε) :
    ∫ τ in Set.Ioi (0 : ℝ), hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ) ≤
      4 / (|x 0| / etaScale ε) := by
  set η := etaScale ε
  have heta : 0 < η := etaScale_pos hε
  set R := |x 0| / η
  have hR_pos : 0 < R := by linarith
  by_cases he0 : e 0 = 0
  · have hzero : ∀ τ : ℝ, hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ) = 0 := fun τ ↦ by
      have hratio : 1 ≤ |(x + τ • e) 0 / η| := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, mul_zero, add_zero,
          abs_div, abs_of_pos heta]
        change 1 ≤ R; linarith
      dsimp only [hBump]; rw [bump1D_eq_zero_of_abs_ge hratio, zero_mul, zero_div]
    simp only [hzero, integral_zero]; positivity
  · set A := R * η / (2 * |e 0|)
    have he0_abs : 0 < |e 0| := abs_pos.mpr he0
    have hA_pos : 0 < A := by positivity
    set M := max 1 A
    have hM1 : 1 ≤ M := le_max_left 1 A
    let a1 := (-η - x 0) / e 0
    let a2 := (η - x 0) / e 0
    let J := Set.Ioo (min a1 a2) (max a1 a2)
    let S := Set.Ioi 0 ∩ J ∩ Set.Ioi M
    have hvanish : ∀ τ ∈ Set.Ioi (0 : ℝ) \ S, hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ) = 0 := by
      intro τ ⟨hτ0, hτnS⟩
      by_contra hne
      have hhb : hBump ε (x + τ • e) ≠ 0 := fun h ↦ hne (by simp [h])
      dsimp only [hBump] at hhb; rw [mul_ne_zero_iff] at hhb
      have hb_abs : |x 0 + τ * e 0| < η := by
        have hlt := abs_lt_one_of_bump1D_ne_zero hhb.1
        rw [abs_div, abs_of_pos heta, div_lt_one heta] at hlt; simpa using hlt
      have hc_lt : x 1 + τ * e 1 < -1 := (chi1D_mem_Ioo_of_ne_zero hhb.2).2
      have hτ_gt1 : 1 < τ := by
        have he1 : |e 1| ≤ 1 := by simpa [Real.norm_eq_abs, he] using PiLp.norm_apply_le e 1
        nlinarith [(abs_le.mp he1).1, mem_Ioi.mp hτ0]
      have hτ_gtA : A < τ := by
        have hx0_eq : |x 0| = R * η := by dsimp only [R]; field_simp [heta.ne']
        have htri : |x 0| - |x 0 + τ * e 0| ≤ |τ * e 0| := by
          have := abs_sub_abs_le_abs_sub (x 0) (x 0 + τ * e 0)
          rwa [show x 0 - (x 0 + τ * e 0) = -(τ * e 0) by ring, abs_neg] at this
        rw [abs_mul, abs_of_pos (mem_Ioi.mp hτ0)] at htri
        dsimp only [A]; rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hτ_memJ : τ ∈ J := by
        have h_in := abs_lt.mp hb_abs
        rcases lt_or_gt_of_ne he0 with hneg | hpos
        · exact ⟨lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff_of_neg hneg).mpr (by linarith)),
            lt_of_lt_of_le ((lt_div_iff_of_neg hneg).mpr (by linarith)) (le_max_left _ _)⟩
        · exact ⟨lt_of_le_of_lt (min_le_left _ _) ((div_lt_iff₀ hpos).mpr (by linarith)),
            lt_of_lt_of_le ((lt_div_iff₀ hpos).mpr (by linarith)) (le_max_right _ _)⟩
      exact hτnS ⟨⟨hτ0, hτ_memJ⟩, max_lt hτ_gt1 hτ_gtA⟩
    have hvol_J : volume J = ENNReal.ofReal (2 * η / |e 0|) := by
      rw [Real.volume_Ioo, max_sub_min_eq_abs]
      dsimp only [a1, a2]
      rw [show (η - x 0) / e 0 - (-η - x 0) / e 0 = (2 * η) / e 0 by ring, abs_div,
        abs_mul, abs_two, abs_of_pos heta]
    have hvol_S_lt : volume S < ⊤ :=
      lt_of_le_of_lt (measure_mono fun _ hτ ↦ hτ.1.2)
        (by rw [hvol_J]; exact ENNReal.ofReal_lt_top)
    have hvol_S_le : volume.real S ≤ 2 * η / |e 0| := by
      rw [Measure.real_def]
      have h := ENNReal.toReal_mono (by rw [hvol_J]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun _ hτ ↦ hτ.1.2 : volume S ≤ volume J)
      rwa [hvol_J, ENNReal.toReal_ofReal (by positivity)] at h
    have hbd_S : ∀ τ ∈ S, ‖hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ)‖ ≤ M ^ (-(3 / 2 : ℝ)) := by
      intro τ hτ
      have hτM : M < τ := hτ.2
      have hτ0 : 0 < τ := lt_of_lt_of_le (zero_lt_one.trans_le hM1) hτM.le
      have hhb_nn : 0 ≤ hBump ε (x + τ • e) := mul_nonneg (bump1D_nonneg _) (chi1D_nonneg _)
      have hhb_le : hBump ε (x + τ • e) ≤ 1 :=
        unit_mul_le_one (bump1D_le_one _) (chi1D_nonneg _) (chi1D_le_one _)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hhb_nn,
        abs_of_pos (Real.rpow_pos_of_pos hτ0 _)]
      calc hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ) ≤ 1 / τ ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hhb_le (Real.rpow_nonneg hτ0.le _)
        _ = τ ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_neg hτ0.le, inv_eq_one_div]
        _ ≤ M ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hM1) hτM.le (by norm_num)
    have hni := norm_setIntegral_le_of_norm_le_const hvol_S_lt hbd_S
    have hreal_nn : 0 ≤ ∫ τ in S, hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ) :=
      setIntegral_nonneg ((measurableSet_Ioi.inter measurableSet_Ioo).inter measurableSet_Ioi)
        fun τ hτ ↦ div_nonneg (mul_nonneg (bump1D_nonneg _) (chi1D_nonneg _))
          (Real.rpow_nonneg (mem_Ioi.mp hτ.1.1).le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hreal_nn] at hni
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := S) measurableSet_Ioi
      (fun _ hτ ↦ hτ.1.1) hvanish]
    refine hni.trans ?_
    calc M ^ (-(3 / 2 : ℝ)) * volume.real S ≤ M ^ (-(3 / 2 : ℝ)) * (2 * η / |e 0|) :=
          mul_le_mul_of_nonneg_left hvol_S_le (Real.rpow_nonneg (by positivity) _)
      _ ≤ 4 / R := by
          rcases le_or_gt A 1 with hA1 | hA1
          · have hM_eq : M = 1 := max_eq_left hA1
            rw [hM_eq, Real.one_rpow, one_mul, div_le_div_iff₀ he0_abs hR_pos]
            have : R * η ≤ 2 * |e 0| := (div_le_one (by positivity)).mp hA1
            linarith
          · have hM_eq : M = A := max_eq_right hA1.le
            have hlen_eq : 2 * η / |e 0| = 4 * A / R := by
              dsimp only [A]; field_simp [he0_abs.ne', hR_pos.ne']; ring
            have hApow : A ^ (-(3 / 2 : ℝ)) * A = A ^ (-(1 / 2 : ℝ)) := by
              conv_lhs => rhs; rw [← Real.rpow_one A]
              rw [← Real.rpow_add hA_pos]; congr 1; norm_num
            rw [hM_eq, hlen_eq, show A ^ (-(3 / 2 : ℝ)) * (4 * A / R) =
              (A ^ (-(3 / 2 : ℝ)) * A) * (4 / R) by ring, hApow]
            exact mul_le_of_le_one_left (by positivity)
              (Real.rpow_le_one_of_one_le_of_nonpos hA1.le (by norm_num))

private lemma dirFracOp_hBump_le_div {ε : ℝ} (hε : 0 < ε)
    {x e : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ halfSpacePos 2) (he : ‖e‖ = 1)
    (hR : 2 < |x 0| / etaScale ε) :
    dirFracOp (1 / 4) e (hBump ε) x ≤ 8 * fracConst (1 / 4) / (|x 0| / etaScale ε) := by
  have hx_mem := hx
  rw [mem_halfSpacePos_iff, lastCoord_fin2] at hx
  have hx0 : hBump ε x = 0 := by
    dsimp only [hBump]; rw [chi1D_eq_zero_of_ge_neg_one (by linarith), mul_zero]
  have hp1 := integral_hBump_shift_le hε hx he hR
  have hm1 := integral_hBump_shift_le hε hx ((by simpa [norm_neg] using he) : ‖-e‖ = 1) hR
  have hint_dir : ∀ {v : EuclideanSpace ℝ (Fin 2)}, ‖v‖ = 1 →
      IntegrableOn (fun τ : ℝ ↦ hBump ε (x + τ • v) / τ ^ (3 / 2 : ℝ)) (Set.Ioi 0) := by
    intro v hv
    obtain ⟨r, M, hq⟩ := hasQuadDiffAt_of_contDiffAt ((contDiff_hBump ε).contDiffAt (x := x))
    refine (integrableOn_secondDiffIntegrand (by norm_num) (by norm_num)
      (memGrowthSpace_hBump ε) hx_mem hq hv).mono' ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (ContinuousOn.div
        ((contDiff_hBump ε).continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))).continuousOn
        (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (mem_Ioi.mp hτ).ne')
        fun τ hτ ↦ (Real.rpow_pos_of_pos (mem_Ioi.mp hτ) _).ne') measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
      simp only [secondDiffIntegrand_def, hx0, mul_zero, sub_zero, Real.norm_eq_abs]
      have h1 : 0 ≤ hBump ε (x + τ • v) := mul_nonneg (bump1D_nonneg _) (chi1D_nonneg _)
      have h2 : 0 ≤ hBump ε (x - τ • v) := mul_nonneg (bump1D_nonneg _) (chi1D_nonneg _)
      have hpow : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτ _
      rw [show 1 + 2 * (1 / 4 : ℝ) = 3 / 2 by norm_num, abs_of_nonneg (div_nonneg h1 hpow.le)]
      exact div_le_div_of_nonneg_right (by linarith) hpow.le
  have hint_m :
      IntegrableOn (fun τ : ℝ ↦ hBump ε (x + τ • (-e)) / τ ^ (3 / 2 : ℝ)) (Set.Ioi 0) :=
    hint_dir (by simpa [norm_neg] using he)
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand (1 / 4) e (hBump ε) x τ =
      (∫ τ in Set.Ioi (0 : ℝ), hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ)) +
      ∫ τ in Set.Ioi (0 : ℝ), hBump ε (x + τ • (-e)) / τ ^ (3 / 2 : ℝ) := by
    rw [← integral_add (hint_dir he) hint_m]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    simp only [secondDiffIntegrand_def, hx0, mul_zero, sub_zero,
      show 1 + 2 * (1 / 4 : ℝ) = 3 / 2 by norm_num, smul_neg, ← sub_eq_add_neg]; ring
  rw [dirFracOp_def, hsplit]
  have hfc := (fracConst_pos (s := 1 / 4) (by norm_num) (by norm_num)).le
  calc fracConst (1 / 4) *
        ((∫ τ in Set.Ioi (0 : ℝ), hBump ε (x + τ • e) / τ ^ (3 / 2 : ℝ)) +
          ∫ τ in Set.Ioi (0 : ℝ), hBump ε (x + τ • (-e)) / τ ^ (3 / 2 : ℝ))
      ≤ fracConst (1 / 4) * (4 / (|x 0| / etaScale ε) + 4 / (|x 0| / etaScale ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add hp1 hm1) hfc
    _ = 8 * fracConst (1 / 4) / (|x 0| / etaScale ε) := by ring

private lemma frameSumOp_stabilityCeApprox {ε : ℝ} (_hε : 0 < ε)
    (ξ : TauCeti.finiteOrthonormalFrame ℝ 2 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ halfSpacePos 2) :
    frameSumOp (1 / 4) ξ (stabilityCeApprox ε) x =
      frameSumOp (1 / 4) ξ (fun y ↦ ε * gScaled ε y) x +
        frameSumOp (1 / 4) ξ (hBump ε) x := by
  obtain ⟨r1, M1, hq1⟩ := hasQuadDiffAt_of_contDiffAt
    (((contDiff_gScaled ε).const_smul ε).contDiffAt (x := x))
  obtain ⟨r2, M2, hq2⟩ := hasQuadDiffAt_of_contDiffAt ((contDiff_hBump ε).contDiffAt (x := x))
  rw [frameSumOp_def, frameSumOp_def, frameSumOp_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : stabilityCeApprox ε = fun y ↦ (ε * gScaled ε y + hBump ε y) + ε := by
    ext y; rw [stabilityCeApprox_apply]; dsimp only [gScaled, hBump]; ring
  rw [heq, dirFracOp_add_const]
  exact dirFracOp_add (by norm_num) (by norm_num) ((memGrowthSpace_gScaled ε).smul ε)
    (memGrowthSpace_hBump ε) hx hq1 hq2 (norm_frameVec ξ i)

/-- Viscosity supersolution property of `stabilityCeApprox ε` in $\mathbb{R}^2_+$ for
$\mathcal{I}^+_2 v_\varepsilon + v_\varepsilon^2 \le g_\varepsilon$. -/
theorem stabilityCeApprox_isViscositySupersol {ε : ℝ} (hε : 0 < ε) :
    IsViscositySupersol (.max 2) (1 / 4) (halfSpacePos 2)
      (fun x y ↦ y ^ (2 : ℝ) - stabilityCeRhs ε x) (stabilityCeApprox ε) := by
  refine isViscositySupersol_of_classical (N := 2) (.max 2) le_rfl (by norm_num) (by norm_num)
    (memGrowthSpace_stabilityCeApprox hε)
    ((contDiff_stabilityCeApprox ε).continuous.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun x _ ↦ (contDiff_stabilityCeApprox ε).contDiffAt) fun x _ ↦ ?_
  rw [stabilityCeRhs_apply]
  linarith [le_max_right (0 : ℝ)
    (truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x + (stabilityCeApprox ε x) ^ (2 : ℝ))]

/-- Uniform convergence `stabilityCeRhs ε x → 0` on $\mathbb{R}^2_+$ as $\varepsilon \to 0^+$. -/
theorem stabilityCeRhs_tendsto_zero :
    ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ halfSpacePos 2, |stabilityCeRhs ε x| < η := by
  intro η hη
  have hfc : 0 < fracConst (1 / 4) := fracConst_pos (by norm_num) (by norm_num)
  have hc0 : 0 < c0Val := c0Val_pos
  have hcf : 0 < cFrame := cFrame_pos
  set c2 : ℝ := c0Val * fracConst (1 / 4) * cFrame * (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hc2 : 0 < c2 := by positivity
  set M0 : ℝ := 8 * fracConst (1 / 4) + 4
  have hM0 : 0 < M0 := by positivity
  set M3 : ℝ := 16 * fracConst (1 / 4) + 4
  have hM3 : 0 < M3 := by positivity
  set δ := min (1 / 4) (min ((c2 / M0) ^ 2) (η / M3))
  refine ⟨δ, by positivity, fun ε ⟨hε0, hεδ⟩ x hx ↦ ?_⟩
  have hε1 : ε ≤ 1 := hεδ.le.trans ((min_le_left _ _).trans (by norm_num))
  have hεq : ε ≤ 1 / 4 := hεδ.le.trans (min_le_left _ _)
  have hε_d2 : ε < (c2 / M0) ^ 2 :=
    lt_of_lt_of_le hεδ ((min_le_right _ _).trans (min_le_left _ _))
  have hε_d3 : ε < η / M3 :=
    lt_of_lt_of_le hεδ ((min_le_right _ _).trans (min_le_right _ _))
  have heta : etaScale ε = ε ^ 8 := etaScale_eq_of_le_one hε1
  have heta_pos : 0 < etaScale ε := etaScale_pos hε0
  have heps_scale : ε * (etaScale ε) ^ (-(1 / 2 : ℝ)) = ε ^ (-3 : ℝ) := by
    rw [heta, ← Real.rpow_natCast ε 8, ← Real.rpow_mul hε0.le]
    nth_rw 1 [← Real.rpow_one ε]
    rw [← Real.rpow_add hε0]; congr 1; norm_num
  set R : ℝ := |x 0| / etaScale ε
  have hR_nn : 0 ≤ R := by positivity
  have hsq_approx : (stabilityCeApprox ε x) ^ (2 : ℝ) ≤ 4 * ε ^ 2 := by
    have hlo : 0 ≤ stabilityCeApprox ε x := (stabilityCeApprox_pos hε0 x).le
    have hhi : stabilityCeApprox ε x ≤ 2 * ε := stabilityCeApprox_le_two_mul_of_mem hε0 hx
    rw [Real.rpow_two]; nlinarith
  have happrox_le_4 : (stabilityCeApprox ε x) ^ (2 : ℝ) ≤ 4 := by nlinarith
  have hrhs_nn : 0 ≤ stabilityCeRhs ε x := by rw [stabilityCeRhs_apply]; exact le_max_left _ _
  rw [abs_of_nonneg hrhs_nn]
  have hframe_bd : ∀ (A : ℝ),
      (∀ ξ : TauCeti.finiteOrthonormalFrame ℝ 2 2,
        frameSumOp (1 / 4) ξ (stabilityCeApprox ε) x ≤ A) →
      truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x ≤ A := fun A hA ↦ by
    rw [truncFracOp_max]; exact truncFracOpMax_le (k := 2) (N := 2) le_rfl hA
  by_cases hR3 : R ≤ ε ^ (-(3 / 2 : ℝ))
  · have hop : truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x +
        (stabilityCeApprox ε x) ^ (2 : ℝ) ≤ 0 := by
      refine (add_le_add (hframe_bd (-c2 * ε ^ (-(3 / 4 : ℝ)) + 8 * fracConst (1 / 4))
        fun ξ ↦ ?_) happrox_le_4).trans ?_
      · rw [frameSumOp_stabilityCeApprox hε0 ξ hx]
        have hg_le := frameSumOp_gScaled_le hε0 ξ x
        rw [heps_scale] at hg_le
        have h1R : 1 + (x 0 / etaScale ε) ^ 2 ≤ 2 * ε ^ (-3 : ℝ) := by
          have hRx : (x 0 / etaScale ε) ^ 2 = R ^ 2 := by
            dsimp only [R]; rw [← sq_abs (x 0 / etaScale ε), abs_div, abs_of_pos heta_pos]
          have hR2_le : R ^ 2 ≤ ε ^ (-3 : ℝ) := by
            have hsq : R ^ 2 ≤ (ε ^ (-(3 / 2 : ℝ))) ^ 2 := by nlinarith
            have he2 : (ε ^ (-(3 / 2 : ℝ))) ^ 2 = ε ^ (-3 : ℝ) := by
              rw [← Real.rpow_natCast (ε ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hε0.le]
              congr 1; norm_num
            linarith
          have h1_le : 1 ≤ ε ^ (-3 : ℝ) :=
            Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by norm_num)
          linarith
        have hpow_ge : (2 : ℝ) ^ (-(3 / 4 : ℝ)) * ε ^ (9 / 4 : ℝ) ≤
            (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) := by
          have h1 :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1R (by norm_num : -(3 / 4 : ℝ) ≤ 0)
          have h2 : (2 * ε ^ (-3 : ℝ)) ^ (-(3 / 4 : ℝ)) =
              (2 : ℝ) ^ (-(3 / 4 : ℝ)) * ε ^ (9 / 4 : ℝ) := by
            rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le]
            congr 1; ring_nf
          linarith
        have hg_le2 :
            frameSumOp (1 / 4) ξ (fun y ↦ ε * gScaled ε y) x ≤ -c2 * ε ^ (-(3 / 4 : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hpow_ge
            (by positivity : 0 ≤ c0Val * fracConst (1 / 4) * cFrame * ε ^ (-3 : ℝ))
          have heps_c : ε ^ (-3 : ℝ) * ε ^ (9 / 4 : ℝ) = ε ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hε0]; congr 1; norm_num
          have heq_r : c0Val * fracConst (1 / 4) * cFrame * ε ^ (-3 : ℝ) *
              ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * ε ^ (9 / 4 : ℝ)) = c2 * ε ^ (-(3 / 4 : ℝ)) := by
            calc _ = c0Val * fracConst (1 / 4) * cFrame * (2 : ℝ) ^ (-(3 / 4 : ℝ)) *
                  (ε ^ (-3 : ℝ) * ε ^ (9 / 4 : ℝ)) := by ring
              _ = c2 * ε ^ (-(3 / 4 : ℝ)) := by rw [heps_c]
          linarith
        have hb_le : frameSumOp (1 / 4) ξ (hBump ε) x ≤ 8 * fracConst (1 / 4) := by
          rw [frameSumOp_def, Fin.sum_univ_two]
          linarith [dirFracOp_hBump_le_four hε0 hx (norm_frameVec ξ 0),
            dirFracOp_hBump_le_four hε0 hx (norm_frameVec ξ 1)]
        linarith
      · have h_sqrt_lt : ε ^ (1 / 2 : ℝ) ≤ c2 / M0 := by
          have h1 := Real.rpow_le_rpow hε0.le hε_d2.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h2 : ((c2 / M0) ^ 2) ^ (1 / 2 : ℝ) = c2 / M0 := by
            rw [← Real.rpow_natCast (c2 / M0) 2, ← Real.rpow_mul (by positivity)]; norm_num
          linarith
        have hM0_le : M0 ≤ c2 * ε ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hε0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε0 _)]
          have h := mul_le_mul_of_nonneg_left h_sqrt_lt hM0.le
          rw [mul_div_cancel₀ _ hM0.ne'] at h; linarith
        have hc2_ge : M0 ≤ c2 * ε ^ (-(3 / 4 : ℝ)) := hM0_le.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)) hc2.le)
        dsimp only [M0] at hc2_ge; linarith
    have hzero : stabilityCeRhs ε x = 0 := by rw [stabilityCeRhs_apply]; exact max_eq_left hop
    rwa [hzero]
  · push Not at hR3
    have hR2 : 2 < R := by
      have h8 : (2 : ℝ) ≤ ε ^ (-(3 / 2 : ℝ)) := by
        have h1 : (1 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ε ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hε0 hεq (by norm_num)
        have h2 : (1 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) = 8 := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          have : (4 : ℝ) ^ (3 / 2 : ℝ) = (2 ^ 2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
          rw [this, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      linarith
    have hop : truncFracOp (.max 2) (1 / 4) (stabilityCeApprox ε) x +
        (stabilityCeApprox ε x) ^ (2 : ℝ) ≤
          16 * fracConst (1 / 4) * ε ^ (3 / 2 : ℝ) + 4 * ε ^ 2 := by
      refine add_le_add (hframe_bd (16 * fracConst (1 / 4) * ε ^ (3 / 2 : ℝ)) fun ξ ↦ ?_)
        hsq_approx
      rw [frameSumOp_stabilityCeApprox hε0 ξ hx]
      have hg_nonpos : frameSumOp (1 / 4) ξ (fun y ↦ ε * gScaled ε y) x ≤ 0 := by
        refine (frameSumOp_gScaled_le hε0 ξ x).trans ?_
        have : 0 ≤ c0Val * fracConst (1 / 4) * cFrame * (ε * (etaScale ε) ^ (-(1 / 2 : ℝ))) *
            (1 + (x 0 / etaScale ε) ^ 2) ^ (-(3 / 4 : ℝ)) := by positivity
        linarith
      have hR_inv : 1 / R ≤ ε ^ (3 / 2 : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        have : ε ^ (3 / 2 : ℝ) * ε ^ (-(3 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hε0]; norm_num
        nlinarith [Real.rpow_pos_of_pos hε0 (3 / 2 : ℝ)]
      have h0 := dirFracOp_hBump_le_div hε0 hx (norm_frameVec ξ 0) hR2
      have h1 := dirFracOp_hBump_le_div hε0 hx (norm_frameVec ξ 1) hR2
      change dirFracOp (1 / 4) (frameVec ξ 0) (hBump ε) x ≤ 8 * fracConst (1 / 4) / R at h0
      change dirFracOp (1 / 4) (frameVec ξ 1) (hBump ε) x ≤ 8 * fracConst (1 / 4) / R at h1
      have hle : 8 * fracConst (1 / 4) / R ≤ 8 * fracConst (1 / 4) * ε ^ (3 / 2 : ℝ) := by
        rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hR_inv (by positivity)
      have hb_le : frameSumOp (1 / 4) ξ (hBump ε) x ≤
          16 * fracConst (1 / 4) * ε ^ (3 / 2 : ℝ) := by
        rw [frameSumOp_def, Fin.sum_univ_two]; linarith
      linarith
    have he32 : ε ^ (3 / 2 : ℝ) ≤ ε := by
      nth_rw 2 [← Real.rpow_one ε]; exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
    have htot : 16 * fracConst (1 / 4) * ε ^ (3 / 2 : ℝ) + 4 * ε ^ 2 < η := by
      calc 16 * fracConst (1 / 4) * ε ^ (3 / 2 : ℝ) + 4 * ε ^ 2
          ≤ 16 * fracConst (1 / 4) * ε + 4 * ε := by gcongr; nlinarith
        _ = M3 * ε := by dsimp only [M3]; ring
        _ < M3 * (η / M3) := mul_lt_mul_of_pos_left hε_d3 hM3
        _ = η := mul_div_cancel₀ _ hM3.ne'
    rw [stabilityCeRhs_apply]; exact max_lt hη (hop.trans_lt htot)

end CounterexampleEstimates

end Papers.arxiv_2501_08657

end
