module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Continuous Functions by a Modified Meyer-König and
   Zeller-Type Operator", arXiv:2506.14392, https://arxiv.org/abs/2506.14392. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14392.Defs
import Papers.arxiv_2506_14392.MKZOperators
import Papers.arxiv_2506_14392.DirectTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample on Necessity of `InW2Phi (wD (wD f))` in Lemma 6.1

Constructs a function `f ∈ CB01` satisfying `f, \widetilde{D} f ∈ W^2_0(\varphi)[0, 1)` and
`\widetilde{D}^3 f ∈ L_\infty[0, 1)` (the literal hypotheses written in the statement of
Lemma 6.1, `2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:757-764`) for which `\widetilde{D}^2 f` has a
jump discontinuity at `1 / 4` (hence `\widetilde{D}^2 f ∉ W^2(\varphi)[0, 1)`) and eq. (6.1) fails
for every `n ≥ 1`.
-/

namespace Papers.arxiv_2506_14392

public section

open Filter MeasureTheory Topology

/-- Necessity of `InW2Phi (wD (wD f))` in Lemma 6.1
(`2025-06-17-ArXiv-MKZ-GS-IG-PP-RU.tex:757-784`): if `InW2Phi (wD (wD f))` is omitted and one
assumes only `f, \widetilde{D} f ∈ W^2_0(\varphi)[0, 1)` and `\widetilde{D}^3 f ∈ L_\infty[0, 1)`
(the literal hypotheses stated in Lemma 6.1), then eq. (6.1) can fail for every `n ≥ 1`. -/
theorem voronovskaya_counterexample_without_inW2Phi :
    ∃ f : CB01,
      InW2PhiZero (extendIco f) ∧
      InW2PhiZero (wD (extendIco f)) ∧
      MemLp (wD (wD (wD (extendIco f)))) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ ∀ x ∈ Set.Ico (0 : ℝ) 1,
          |modMKZGSOp n (extendIco f) x - extendIco f x +
              lambdaSeq n * wD (wD (extendIco f)) x| ≤
            thetaSeq n * essSupIco (wD (wD (wD (extendIco f)))) := by
  let clamp : ℝ → ℝ := fun u => min (max u (1 / 4)) (3 / 4)
  have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun u =>
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hclamp_eq : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), clamp u = u := fun u hu => by
    dsimp only [clamp]; rw [max_eq_left hu.1, min_eq_left hu.2]
  have hphi_pos : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), 0 < phiWeight u := fun u hu => by
    rw [phiWeight_apply]
    have h1 : 0 < u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    positivity
  have hphi_ge : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), (1 / 64 : ℝ) ≤ phiWeight u := fun u hu => by
    rw [phiWeight_apply]
    have h1 : (1 / 4 : ℝ) ≤ u := hu.1
    have h2 : (1 / 4 : ℝ) ≤ 1 - u := by linarith [hu.2]
    nlinarith
  have hphi_cont : Continuous phiWeight := by
    rw [show phiWeight = fun x : ℝ => x * (1 - x) ^ 2 from funext phiWeight_apply]
    fun_prop
  let phiInv : ℝ → ℝ := fun u => (phiWeight (clamp u))⁻¹
  have hphiInv_pos : ∀ u : ℝ, 0 < phiInv u := fun u =>
    inv_pos.mpr (hphi_pos _ (hclamp_mem u))
  have hphiInv_le : ∀ u : ℝ, |phiInv u| ≤ 64 := fun u => by
    rw [abs_of_pos (hphiInv_pos u)]
    exact inv_le_of_inv_le₀ (by positivity) (by linarith [hphi_ge _ (hclamp_mem u)])
  have hphiInv_cont : Continuous phiInv := by
    refine Continuous.inv₀ ?_ fun u => (hphi_pos _ (hclamp_mem u)).ne'
    have hclamp_cont : Continuous clamp :=
      (continuous_id.max continuous_const).min continuous_const
    exact hphi_cont.comp hclamp_cont
  have hphiInv_eq_inv : ∀ u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), phiInv u = (phiWeight u)⁻¹ :=
    fun u hu => by dsimp only [phiInv]; rw [hclamp_eq u hu]
  let I1 : ℝ := ∫ u in (1 / 4 : ℝ)..(3 / 8), phiInv u
  let I2 : ℝ := ∫ u in (3 / 8 : ℝ)..(1 / 2), phiInv u
  let I3 : ℝ := ∫ u in (1 / 2 : ℝ)..(3 / 4), phiInv u
  let J1 : ℝ := ∫ u in (1 / 4 : ℝ)..(3 / 8), u * phiInv u
  let J2 : ℝ := ∫ u in (3 / 8 : ℝ)..(1 / 2), u * phiInv u
  let J3 : ℝ := ∫ u in (1 / 2 : ℝ)..(3 / 4), u * phiInv u
  have hI2_pos : 0 < I2 := intervalIntegral.integral_pos (by norm_num)
    hphiInv_cont.continuousOn (fun u _ => (hphiInv_pos u).le) ⟨7 / 16, by norm_num, hphiInv_pos _⟩
  have hI3_pos : 0 < I3 := intervalIntegral.integral_pos (by norm_num)
    hphiInv_cont.continuousOn (fun u _ => (hphiInv_pos u).le) ⟨5 / 8, by norm_num, hphiInv_pos _⟩
  have hJ2_lt : J2 < (1 / 2 : ℝ) * I2 := by
    have hpos : 0 < ∫ u in (3 / 8 : ℝ)..(1 / 2), ((1 / 2 : ℝ) - u) * phiInv u :=
      intervalIntegral.integral_pos (by norm_num) (by fun_prop)
        (fun u hu => mul_nonneg (by linarith [hu.2]) (hphiInv_pos u).le)
        ⟨7 / 16, by norm_num, mul_pos (by norm_num) (hphiInv_pos _)⟩
    have hsub : (fun u : ℝ => ((1 / 2 : ℝ) - u) * phiInv u) =
        fun u => (1 / 2 : ℝ) * phiInv u - u * phiInv u := by ext u; ring
    have heq : ∫ u in (3 / 8 : ℝ)..(1 / 2), ((1 / 2 : ℝ) - u) * phiInv u =
        (1 / 2 : ℝ) * I2 - J2 := by
      rw [hsub, intervalIntegral.integral_sub (f := fun u => (1 / 2 : ℝ) * phiInv u)
        (g := fun u => u * phiInv u) ((hphiInv_cont.intervalIntegrable _ _).const_mul _)
        ((continuous_id.mul hphiInv_cont).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
    linarith
  have hJ3_gt : (1 / 2 : ℝ) * I3 < J3 := by
    have hpos : 0 < ∫ u in (1 / 2 : ℝ)..(3 / 4), (u - (1 / 2 : ℝ)) * phiInv u :=
      intervalIntegral.integral_pos (by norm_num) (by fun_prop)
        (fun u hu => mul_nonneg (by linarith [hu.1]) (hphiInv_pos u).le)
        ⟨5 / 8, by norm_num, mul_pos (by norm_num) (hphiInv_pos _)⟩
    have hsub : (fun u : ℝ => (u - (1 / 2 : ℝ)) * phiInv u) =
        fun u => u * phiInv u - (1 / 2 : ℝ) * phiInv u := by ext u; ring
    have heq : ∫ u in (1 / 2 : ℝ)..(3 / 4), (u - (1 / 2 : ℝ)) * phiInv u =
        J3 - (1 / 2 : ℝ) * I3 := by
      rw [hsub, intervalIntegral.integral_sub (f := fun u => u * phiInv u)
        (g := fun u => (1 / 2 : ℝ) * phiInv u)
        ((continuous_id.mul hphiInv_cont).intervalIntegrable _ _)
        ((hphiInv_cont.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_const_mul]
    linarith
  let c1 : ℝ := I2 * J3 - I3 * J2
  let c2 : ℝ := I3 * J1 - I1 * J3
  let c3 : ℝ := I1 * J2 - I2 * J1
  have hc1_pos : 0 < c1 := by
    dsimp only [c1]
    have h1 : I3 * J2 < I3 * ((1 / 2 : ℝ) * I2) := mul_lt_mul_of_pos_left hJ2_lt hI3_pos
    have h2 : I2 * ((1 / 2 : ℝ) * I3) < I2 * J3 := mul_lt_mul_of_pos_left hJ3_gt hI2_pos
    linarith
  have hsumI : c1 * I1 + c2 * I2 + c3 * I3 = 0 := by dsimp only [c1, c2, c3]; ring
  have hsumJ : c1 * J1 + c2 * J2 + c3 * J3 = 0 := by dsimp only [c1, c2, c3]; ring
  let g : ℝ → ℝ := fun u =>
    Set.indicator (Set.Ioo (1 / 4 : ℝ) (3 / 8)) (fun _ => c1) u +
    Set.indicator (Set.Ioo (3 / 8 : ℝ) (1 / 2)) (fun _ => c2) u +
    Set.indicator (Set.Ioo (1 / 2 : ℝ) (3 / 4)) (fun _ => c3) u
  let gDivPhi : ℝ → ℝ := fun u => g u * phiInv u
  let Cg : ℝ := |c1| + |c2| + |c3|
  have hg_bdd : ∀ u : ℝ, |g u| ≤ Cg := fun u => by
    dsimp only [g, Cg]
    have hind : ∀ (s : Set ℝ) (c : ℝ), |Set.indicator s (fun _ => c) u| ≤ |c| := fun s c => by
      by_cases hu : u ∈ s <;> simp [hu]
    linarith [abs_add_le (Set.indicator (Set.Ioo (1 / 4 : ℝ) (3 / 8)) (fun _ => c1) u +
      Set.indicator (Set.Ioo (3 / 8 : ℝ) (1 / 2)) (fun _ => c2) u)
      (Set.indicator (Set.Ioo (1 / 2 : ℝ) (3 / 4)) (fun _ => c3) u),
      abs_add_le (Set.indicator (Set.Ioo (1 / 4 : ℝ) (3 / 8)) (fun _ => c1) u)
      (Set.indicator (Set.Ioo (3 / 8 : ℝ) (1 / 2)) (fun _ => c2) u),
      hind (Set.Ioo (1 / 4 : ℝ) (3 / 8)) c1, hind (Set.Ioo (3 / 8 : ℝ) (1 / 2)) c2,
      hind (Set.Ioo (1 / 2 : ℝ) (3 / 4)) c3]
  let B : ℝ := Cg * 64
  have hB_nn : 0 ≤ B := by dsimp only [B, Cg]; positivity
  have hgDivPhi_bdd : ∀ u : ℝ, |gDivPhi u| ≤ B := fun u => by
    dsimp only [gDivPhi, B]; rw [abs_mul]
    exact mul_le_mul (hg_bdd u) (hphiInv_le u) (abs_nonneg _) (by dsimp only [Cg]; positivity)
  have hg_meas : Measurable g :=
    ((measurable_const.indicator measurableSet_Ioo).add
      (measurable_const.indicator measurableSet_Ioo)).add
      (measurable_const.indicator measurableSet_Ioo)
  have hgDivPhi_int : ∀ a b : ℝ, IntervalIntegrable gDivPhi volume a b := fun a b => by
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hm : Measurable gDivPhi := hg_meas.mul hphiInv_cont.measurable
    exact intervalIntegrable_iff.mpr ((memLp_top_of_bound hm.aestronglyMeasurable B
      (Filter.Eventually.of_forall hgDivPhi_bdd)).integrable le_top)
  let h1 : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, gDivPhi u
  let h : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h1 s
  let Bn : NNReal := Real.toNNReal B
  have hBn : (Bn : ℝ) = B := Real.coe_toNNReal B hB_nn
  have hh1_lip : LipschitzWith Bn h1 := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y; rw [Real.dist_eq, Real.dist_eq, hBn]
    wlog hxy : x ≤ y generalizing x y
    · simpa [abs_sub_comm] using this y x (le_of_not_ge hxy)
    have hsub : h1 y - h1 x = ∫ u in x..y, gDivPhi u := by
      dsimp only [h1]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hgDivPhi_int 0 x) (hgDivPhi_int x y)]
    rw [abs_sub_comm, hsub]
    calc |∫ u in x..y, gDivPhi u| ≤ ∫ u in x..y, |gDivPhi u| :=
          intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ u in x..y, B := intervalIntegral.integral_mono_on hxy (hgDivPhi_int x y).abs
          intervalIntegrable_const fun u _ => hgDivPhi_bdd u
      _ = B * |x - y| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]
  have hh1_cont : Continuous h1 := hh1_lip.continuous
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h1 t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hh1_cont.intervalIntegrable 0 t)
      hh1_cont.stronglyMeasurable.stronglyMeasurableAtFilter hh1_cont.continuousAt
  have hg_zero_le : ∀ u ≤ (1 / 4 : ℝ), g u = 0 := fun u hu => by
    dsimp only [g]
    rw [Set.indicator_of_notMem (fun h => by linarith [h.1]),
      Set.indicator_of_notMem (fun h => by linarith [h.1]),
      Set.indicator_of_notMem (fun h => by linarith [h.1])]
    norm_num
  have hg_zero_ge : ∀ u ≥ (3 / 4 : ℝ), g u = 0 := fun u hu => by
    dsimp only [g]
    rw [Set.indicator_of_notMem (fun h => by linarith [h.2]),
      Set.indicator_of_notMem (fun h => by linarith [h.2]),
      Set.indicator_of_notMem (fun h => by linarith [h.2])]
    norm_num
  have hg_p1 : ∀ u ∈ Set.Ioo (1 / 4 : ℝ) (3 / 8), g u = c1 := fun u hu => by
    dsimp only [g]
    rw [Set.indicator_of_mem hu,
      Set.indicator_of_notMem (fun h => by linarith [hu.2, h.1]),
      Set.indicator_of_notMem (fun h => by linarith [hu.2, h.1])]
    ring
  have hg_p2 : ∀ u ∈ Set.Ioo (3 / 8 : ℝ) (1 / 2), g u = c2 := fun u hu => by
    dsimp only [g]
    rw [Set.indicator_of_notMem (fun h => by linarith [hu.1, h.2]),
      Set.indicator_of_mem hu,
      Set.indicator_of_notMem (fun h => by linarith [hu.2, h.1])]
    ring
  have hg_p3 : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4), g u = c3 := fun u hu => by
    dsimp only [g]
    rw [Set.indicator_of_notMem (fun h => by linarith [hu.1, h.2]),
      Set.indicator_of_notMem (fun h => by linarith [hu.1, h.2]),
      Set.indicator_of_mem hu]
    ring
  have hh1_le_quarter : ∀ t ≤ (1 / 4 : ℝ), h1 t = 0 := fun t ht => by
    dsimp only [h1]
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) t, gDivPhi u = 0 := fun u hu => by
      have hu_le : u ≤ 1 / 4 := by rcases le_max_iff.mp hu.2 with h2 | h2 <;> linarith
      dsimp only [gDivPhi]; rw [hg_zero_le u hu_le, zero_mul]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hint_piece : ∀ (a b c : ℝ), a ≤ b → (∀ u ∈ Set.Ioo a b, g u = c) →
      ∫ u in a..b, gDivPhi u = c * ∫ u in a..b, phiInv u := fun a b c hab heq => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hub hIoc
    rw [Set.uIoc_of_le hab] at hIoc
    dsimp only [gDivPhi]; rw [heq u ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hub⟩]
  have hh1_p1 : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 8),
      h1 s = c1 * ∫ u in (1 / 4 : ℝ)..s, phiInv u := fun s hs => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgDivPhi_int 0 (1 / 4)) (hgDivPhi_int (1 / 4) s)
    have h0 := hh1_le_quarter (1 / 4) le_rfl
    have hsub := hint_piece (1 / 4) s c1 hs.1 fun u hu => hg_p1 u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩
    dsimp only [h1] at *; linarith
  have hh1_p2 : ∀ s ∈ Set.Icc (3 / 8 : ℝ) (1 / 2),
      h1 s = c1 * I1 + c2 * ∫ u in (3 / 8 : ℝ)..s, phiInv u := fun s hs => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgDivPhi_int 0 (3 / 8)) (hgDivPhi_int (3 / 8) s)
    have h38 : h1 (3 / 8) = c1 * I1 := hh1_p1 (3 / 8) (by norm_num)
    have hsub := hint_piece (3 / 8) s c2 hs.1 fun u hu => hg_p2 u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩
    dsimp only [h1] at *; linarith
  have hh1_p3 : ∀ s ∈ Set.Icc (1 / 2 : ℝ) (3 / 4),
      h1 s = c1 * I1 + c2 * I2 + c3 * ∫ u in (1 / 2 : ℝ)..s, phiInv u := fun s hs => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgDivPhi_int 0 (1 / 2)) (hgDivPhi_int (1 / 2) s)
    have h12 : h1 (1 / 2) = c1 * I1 + c2 * I2 := hh1_p2 (1 / 2) (by norm_num)
    have hsub := hint_piece (1 / 2) s c3 hs.1 fun u hu => hg_p3 u ⟨hu.1, lt_of_lt_of_le hu.2 hs.2⟩
    dsimp only [h1] at *; linarith
  have hh1_ge_34 : ∀ t ≥ (3 / 4 : ℝ), h1 t = 0 := fun t ht => by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hgDivPhi_int 0 (3 / 4)) (hgDivPhi_int (3 / 4) t)
    have h34 : h1 (3 / 4) = 0 := by
      have := hh1_p3 (3 / 4) (by norm_num); dsimp only [I3] at *; linarith
    have hcongr : ∀ u ∈ Set.uIcc (3 / 4 : ℝ) t, gDivPhi u = 0 := fun u hu => by
      rw [Set.uIcc_of_le ht] at hu
      dsimp only [gDivPhi]; rw [hg_zero_ge u hu.1, zero_mul]
    have h0 : ∫ u in (3 / 4 : ℝ)..t, gDivPhi u = 0 := by
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    dsimp only [h1] at *; linarith
  have hh_le_quarter : ∀ t ≤ (1 / 4 : ℝ), h t = 0 := fun t ht => by
    dsimp only [h]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) t, h1 s = 0 := fun s hs => by
      have hs_le : s ≤ 1 / 4 := by rcases le_max_iff.mp hs.2 with h2 | h2 <;> linarith
      exact hh1_le_quarter s hs_le
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hibp_piece : ∀ a b c base : ℝ, a ≤ b →
      ∫ s in a..b, (base + c * ∫ u in a..s, phiInv u) =
        (b - (3 / 4 : ℝ)) * (base + c * ∫ u in a..b, phiInv u) - (a - (3 / 4 : ℝ)) * base -
          c * ∫ u in a..b, (u - (3 / 4 : ℝ)) * phiInv u := fun a b c base hab => by
    let F : ℝ → ℝ := fun s => (s - (3 / 4 : ℝ)) * (base + c * ∫ u in a..s, phiInv u) -
      c * ∫ u in a..s, (u - (3 / 4 : ℝ)) * phiInv u
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt F (base + c * ∫ u in a..s, phiInv u) s := fun s _ => by
      have hd1 : HasDerivAt (fun t => ∫ u in a..t, phiInv u) (phiInv s) s :=
        intervalIntegral.integral_hasDerivAt_right (hphiInv_cont.intervalIntegrable a s)
          hphiInv_cont.stronglyMeasurable.stronglyMeasurableAtFilter hphiInv_cont.continuousAt
      have hd2 : HasDerivAt (fun t => ∫ u in a..t, (u - (3 / 4 : ℝ)) * phiInv u)
          ((s - (3 / 4 : ℝ)) * phiInv s) s :=
        intervalIntegral.integral_hasDerivAt_right
          ((continuous_id.sub continuous_const |>.mul hphiInv_cont).intervalIntegrable a s)
          (continuous_id.sub continuous_const |>.mul hphiInv_cont
            |>.stronglyMeasurable.stronglyMeasurableAtFilter)
          ((continuousAt_id.sub continuousAt_const).mul hphiInv_cont.continuousAt)
      have hs1 : HasDerivAt (fun t : ℝ => t - (3 / 4 : ℝ)) 1 s := by
        simpa using (hasDerivAt_id s).sub_const (3 / 4 : ℝ)
      have hs2 : HasDerivAt (fun t : ℝ => base + c * ∫ u in a..t, phiInv u)
          (c * phiInv s) s := by
        simpa using (hd1.const_mul c).const_add base
      exact ((hs1.mul hs2).sub (hd2.const_mul c)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s => base + c * ∫ u in a..s, phiInv u) volume a b := by
      refine Continuous.intervalIntegrable (continuous_const.add (continuous_const.mul ?_)) a b
      exact intervalIntegral.continuous_primitive
        (fun x y => hphiInv_cont.intervalIntegrable x y) a
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    dsimp only [F] at hsub
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, sub_zero] at hsub
    linarith [hsub]
  have hh_34 : h (3 / 4) = 0 := by
    have hadd0 := intervalIntegral.integral_add_adjacent_intervals
      (hh1_cont.intervalIntegrable (μ := volume) 0 (1 / 4))
      (hh1_cont.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hh1_cont.intervalIntegrable (μ := volume) (1 / 4) (3 / 8))
      (hh1_cont.intervalIntegrable (μ := volume) (3 / 8) (3 / 4))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hh1_cont.intervalIntegrable (μ := volume) (3 / 8) (1 / 2))
      (hh1_cont.intervalIntegrable (μ := volume) (1 / 2) (3 / 4))
    have h0 := hh_le_quarter (1 / 4) le_rfl
    have heq1 : ∫ s in (1 / 4 : ℝ)..(3 / 8), h1 s =
        ∫ s in (1 / 4 : ℝ)..(3 / 8), (0 + c1 * ∫ u in (1 / 4 : ℝ)..s, phiInv u) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le (by norm_num)] at hs; rw [zero_add, hh1_p1 s hs]
    have heq2 : ∫ s in (3 / 8 : ℝ)..(1 / 2), h1 s =
        ∫ s in (3 / 8 : ℝ)..(1 / 2), (c1 * I1 + c2 * ∫ u in (3 / 8 : ℝ)..s, phiInv u) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le (by norm_num)] at hs; exact hh1_p2 s hs
    have heq3 : ∫ s in (1 / 2 : ℝ)..(3 / 4), h1 s =
        ∫ s in (1 / 2 : ℝ)..(3 / 4),
          (c1 * I1 + c2 * I2 + c3 * ∫ u in (1 / 2 : ℝ)..s, phiInv u) :=
      intervalIntegral.integral_congr fun s hs => by
        rw [Set.uIcc_of_le (by norm_num)] at hs; exact hh1_p3 s hs
    rw [heq1, hibp_piece (1 / 4) (3 / 8) c1 0 (by norm_num)] at hadd1
    rw [heq2, hibp_piece (3 / 8) (1 / 2) c2 (c1 * I1) (by norm_num)] at hadd2
    rw [heq3, hibp_piece (1 / 2) (3 / 4) c3 (c1 * I1 + c2 * I2) (by norm_num)] at hadd2
    have hJ_split : ∀ (a b : ℝ),
        ∫ u in a..b, (u - (3 / 4 : ℝ)) * phiInv u =
          (∫ u in a..b, u * phiInv u) - (3 / 4 : ℝ) * ∫ u in a..b, phiInv u := fun a b => by
      have hsub : (fun u : ℝ => (u - (3 / 4 : ℝ)) * phiInv u) =
          fun u => u * phiInv u - (3 / 4 : ℝ) * phiInv u := by ext u; ring
      rw [hsub, intervalIntegral.integral_sub (f := fun u => u * phiInv u)
        (g := fun u => (3 / 4 : ℝ) * phiInv u)
        ((continuous_id.mul hphiInv_cont).intervalIntegrable a b)
        ((hphiInv_cont.intervalIntegrable a b).const_mul _),
        intervalIntegral.integral_const_mul]
    simp_rw [hJ_split] at hadd1 hadd2
    dsimp only [h, I1, I2, I3, J1, J2, J3] at *
    linarith [hsumI, hsumJ]
  have hh_ge_34 : ∀ t ≥ (3 / 4 : ℝ), h t = 0 := fun t ht =>
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hh1_cont.intervalIntegrable (μ := volume) (0 : ℝ) (3 / 4))
      (hh1_cont.intervalIntegrable (μ := volume) (3 / 4 : ℝ) t)
    have hcongr : ∀ s ∈ Set.uIcc (3 / 4 : ℝ) t, h1 s = 0 := fun s hs => by
      rw [Set.uIcc_of_le ht] at hs; exact hh1_ge_34 s hs.1
    have h0 : ∫ s in (3 / 4 : ℝ)..t, h1 s = 0 := by
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    hadd.symm.trans (by
      rw [show (∫ s in (0 : ℝ)..(3 / 4 : ℝ), h1 s) = 0 from hh_34, h0, zero_add])
  let hDivPhi : ℝ → ℝ := fun t => h t * phiInv t
  have hhDivPhi_cont : Continuous hDivPhi := (continuous_iff_continuousAt.mpr fun t =>
    (hh_deriv t).continuousAt).mul hphiInv_cont
  let f1 : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, hDivPhi t
  let f_fn : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, f1 s
  have hf1_deriv : ∀ x : ℝ, HasDerivAt f1 (hDivPhi x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hhDivPhi_cont.intervalIntegrable 0 x)
      hhDivPhi_cont.stronglyMeasurable.stronglyMeasurableAtFilter hhDivPhi_cont.continuousAt
  have hf1_cont : Continuous f1 :=
    continuous_iff_continuousAt.mpr fun x => (hf1_deriv x).continuousAt
  have hf_deriv : ∀ x : ℝ, HasDerivAt f_fn (f1 x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf1_cont.intervalIntegrable 0 x)
      hf1_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf1_cont.continuousAt
  have hf_cont : Continuous f_fn :=
    continuous_iff_continuousAt.mpr fun x => (hf_deriv x).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let f_cm : C(Set.Ico (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Set.Ico (0 : ℝ) 1 => f_fn x.1, hf_cont.comp continuous_subtype_val⟩
  let f_cb : CB01 := BoundedContinuousFunction.mkOfBound f_cm (2 * max M 0) (fun x y => by
    rw [Real.dist_eq]
    change |f_fn x.1 - f_fn y.1| ≤ 2 * max M 0
    have hx : |f_fn x.1| ≤ max M 0 := by
      rw [← Real.norm_eq_abs]; exact (hM x.1 ⟨x.2.1, x.2.2.le⟩).trans (le_max_left _ _)
    have hy : |f_fn y.1| ≤ max M 0 := by
      rw [← Real.norm_eq_abs]; exact (hM y.1 ⟨y.2.1, y.2.2.le⟩).trans (le_max_left _ _)
    linarith [abs_sub (f_fn x.1) (f_fn y.1)])
  have hf_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, extendIco f_cb x = f_fn x := fun x hx => by
    rw [extendIco_of_mem f_cb hx]; rfl
  have hwD_f_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, wD (extendIco f_cb) x = h x := fun x hx => by
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp [wD_apply, phiWeight_apply, hh_le_quarter 0 (by norm_num)]
    · have hev : extendIco f_cb =ᶠ[𝓝 x] f_fn := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hxpos, hx.2⟩] with t ht
        exact hf_eq t (Set.Ioo_subset_Ico_self ht)
      have hd1 : deriv (extendIco f_cb) =ᶠ[𝓝 x] f1 := by
        filter_upwards [hev.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, (hf_deriv t).deriv]
      rw [wD_apply, hd1.deriv_eq, (hf1_deriv x).deriv]
      dsimp only [hDivPhi]
      by_cases hxIcc : x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)
      · rw [hphiInv_eq_inv x hxIcc, mul_left_comm, mul_inv_cancel₀ (hphi_pos x hxIcc).ne', mul_one]
      · rcases not_and_or.mp hxIcc with hxlt | hxgt
        · simp [hh_le_quarter x (le_of_not_ge hxlt)]
        · simp [hh_ge_34 x (le_of_not_ge hxgt)]
  have hcont_h : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt
  have hf_w20 : InW2PhiZero (extendIco f_cb) := by
    refine inW2PhiZero_congr_Ico (fun x hx => (hf_eq x hx).symm) ?_
    refine (inW2PhiZero_iff _).mpr ⟨(inW2Phi_iff _).mpr ⟨hf_cont.continuousOn, ?_, ?_, ?_⟩, ?_⟩
    · rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab _
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hf1_cont.continuousOn (s := Set.uIcc a b))
      let Kn : NNReal := Real.toNNReal (max K 0)
      have hlip : LipschitzOnWith Kn f_fn (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ => (hf_deriv z).hasDerivWithinAt)
          (fun z (hz : z ∈ Set.Icc a b) =>
            (hK z ⟨min_le_of_left_le hz.1, le_max_of_le_right hz.2⟩).trans (le_max_left _ _))
          (convex_Icc a b) hy hx
      exact hlip.absolutelyContinuousOnInterval
    · rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab _
      have hd_eq : deriv f_fn = f1 := funext fun x => (hf_deriv x).deriv
      rw [hd_eq]
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hhDivPhi_cont.continuousOn (s := Set.uIcc a b))
      let Kn : NNReal := Real.toNNReal (max K 0)
      have hlip : LipschitzOnWith Kn f1 (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ => (hf1_deriv z).hasDerivWithinAt)
          (fun z (hz : z ∈ Set.Icc a b) =>
            (hK z ⟨min_le_of_left_le hz.1, le_max_of_le_right hz.2⟩).trans (le_max_left _ _))
          (convex_Icc a b) hy hx
      exact hlip.absolutelyContinuousOnInterval
    · have hwD_fn : wD f_fn = fun x => phiWeight x * hDivPhi x := funext fun x => by
        have hd_eq : deriv f_fn = f1 := funext fun t => (hf_deriv t).deriv
        rw [wD_apply, hd_eq, (hf1_deriv x).deriv]
      have hwDc : Continuous (wD f_fn) := by
        rw [hwD_fn]; exact hphi_cont.mul hhDivPhi_cont
      obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hwDc.continuousOn (s := Set.Icc (0 : ℝ) 1))
      exact memLp_top_of_bound (hwDc.continuousOn.aestronglyMeasurable measurableSet_Ico) Mw
        (ae_restrict_of_forall_mem measurableSet_Ico fun x hx => hMw x ⟨hx.1, hx.2.le⟩)
    · have ht0 : wD f_fn 0 = 0 := by simp [wD_apply, phiWeight_apply]
      have hwDc : Continuous (wD f_fn) := by
        have : wD f_fn = fun x => phiWeight x * hDivPhi x := funext fun x => by
          have hd_eq : deriv f_fn = f1 := funext fun t => (hf_deriv t).deriv
          rw [wD_apply, hd_eq, (hf1_deriv x).deriv]
        rw [this]; exact hphi_cont.mul hhDivPhi_cont
      simpa [ht0] using (hwDc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  let S : Set ℝ := {1 / 4, 3 / 8, 1 / 2, 3 / 4}
  have hS_null : volume S = 0 := by
    simp only [S, Set.Finite.measure_zero (Set.toFinite _)]
  have hwD_h_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ S → wD h x = g x := fun x hx hxS => by
    have hxne : x ≠ 1 / 4 ∧ x ≠ 3 / 8 ∧ x ≠ 1 / 2 ∧ x ≠ 3 / 4 := by
      simpa [S, not_or] using hxS
    have hd1 : deriv h = h1 := funext fun t => (hh_deriv t).deriv
    rw [wD_apply, hd1]
    have hg_cont_at : ContinuousAt gDivPhi x := by
      rcases lt_or_gt_of_ne hxne.1 with h14 | h14
      · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr ?_
        filter_upwards [Iio_mem_nhds h14] with y hy
        dsimp only [gDivPhi]; rw [hg_zero_le y hy.le, zero_mul]
      · rcases lt_or_gt_of_ne hxne.2.1 with h38 | h38
        · refine (hphiInv_cont.continuousAt.const_mul c1).congr ?_
          filter_upwards [Ioo_mem_nhds h14 h38] with y hy
          dsimp only [gDivPhi]; rw [hg_p1 y hy]
        · rcases lt_or_gt_of_ne hxne.2.2.1 with h12 | h12
          · refine (hphiInv_cont.continuousAt.const_mul c2).congr ?_
            filter_upwards [Ioo_mem_nhds h38 h12] with y hy
            dsimp only [gDivPhi]; rw [hg_p2 y hy]
          · rcases lt_or_gt_of_ne hxne.2.2.2 with h34 | h34
            · refine (hphiInv_cont.continuousAt.const_mul c3).congr ?_
              filter_upwards [Ioo_mem_nhds h12 h34] with y hy
              dsimp only [gDivPhi]; rw [hg_p3 y hy]
            · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr ?_
              filter_upwards [Ioi_mem_nhds h34] with y hy
              dsimp only [gDivPhi]; rw [hg_zero_ge y hy.le, zero_mul]
    have hd2 : HasDerivAt h1 (gDivPhi x) x := intervalIntegral.integral_hasDerivAt_right
      (hgDivPhi_int 0 x)
      (hg_meas.mul hphiInv_cont.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont_at
    rw [hd2.deriv]
    dsimp only [gDivPhi]
    rcases lt_or_gt_of_ne hxne.1 with h14 | h14
    · simp [hg_zero_le x h14.le]
    · rcases lt_or_gt_of_ne hxne.2.2.2 with h34 | h34
      · rw [hphiInv_eq_inv x ⟨h14.le, h34.le⟩, mul_left_comm,
          mul_inv_cancel₀ (hphi_pos x ⟨h14.le, h34.le⟩).ne', mul_one]
      · simp [hg_zero_ge x h34.le]
  have hwd_w20 : InW2PhiZero (wD (extendIco f_cb)) := by
    refine inW2PhiZero_congr_Ico (fun x hx => (hwD_f_eq x hx).symm) ?_
    refine (inW2PhiZero_iff _).mpr ⟨(inW2Phi_iff _).mpr ⟨hcont_h.continuousOn, ?_, ?_, ?_⟩, ?_⟩
    · rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab _
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hh1_cont.continuousOn (s := Set.uIcc a b))
      let Kn : NNReal := Real.toNNReal (max K 0)
      have hlip : LipschitzOnWith Kn h (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab, lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z _ => (hh_deriv z).hasDerivWithinAt)
          (fun z (hz : z ∈ Set.Icc a b) =>
            (hK z ⟨min_le_of_left_le hz.1, le_max_of_le_right hz.2⟩).trans (le_max_left _ _))
          (convex_Icc a b) hy hx
      exact hlip.absolutelyContinuousOnInterval
    · rw [locallyAbsolutelyContinuousOn_iff]; intro a b _ _
      rw [show deriv h = h1 from funext fun t => (hh_deriv t).deriv]
      exact (hh1_lip.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
    · have hae : wD h =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] g := by
        rw [Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
          ae_restrict_iff' measurableSet_Ioo]
        have hnotS : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using hS_null)
        filter_upwards [hnotS] with x hxS hxIoo
        exact hwD_h_eq x hxIoo hxS
      have hmem_g : MemLp g ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
        memLp_top_of_bound hg_meas.aestronglyMeasurable Cg (Filter.Eventually.of_forall hg_bdd)
      exact hmem_g.ae_eq hae.symm
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx.2) fun y hy => hh_le_quarter y hy.le
      rw [wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with y hy; exact hy.deriv_eq)]
      simp
  have hwD2_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ S → wD (wD (extendIco f_cb)) x = g x :=
    fun x hx hxS => by
      have hev : wD (extendIco f_cb) =ᶠ[𝓝 x] h := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hwD_f_eq t (Set.Ioo_subset_Ico_self ht)
      rw [wD_apply, Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hev.eventuallyEq_nhds] with t ht; exact ht.deriv_eq), ← wD_apply]
      exact hwD_h_eq x hx hxS
  have hwD3_ae : wD (wD (wD (extendIco f_cb))) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 := by
    rw [Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm,
      ae_restrict_iff' measurableSet_Ioo]
    have hnotS : ∀ᵐ x ∂volume, x ∉ S := ae_iff.mpr (by simpa using hS_null)
    filter_upwards [hnotS] with x hxS hxIoo
    have hxne : x ≠ 1 / 4 ∧ x ≠ 3 / 8 ∧ x ≠ 1 / 2 ∧ x ≠ 3 / 4 := by
      simpa [S, not_or] using hxS
    have hnhds : ∃ U ∈ 𝓝 x, ∀ y ∈ U, wD (wD (extendIco f_cb)) y = g x := by
      rcases lt_or_gt_of_ne hxne.1 with h14 | h14
      · refine ⟨Set.Ioo 0 (1 / 4), Ioo_mem_nhds hxIoo.1 h14, fun y hy => ?_⟩
        have hyS : y ∉ S := by
          simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
          rintro (rfl | rfl | rfl | rfl) <;> linarith [hy.1, hy.2]
        rw [hwD2_eq y ⟨hy.1, by linarith [hy.2]⟩ hyS, hg_zero_le y hy.2.le, hg_zero_le x h14.le]
      · rcases lt_or_gt_of_ne hxne.2.1 with h38 | h38
        · refine ⟨Set.Ioo (1 / 4) (3 / 8), Ioo_mem_nhds h14 h38, fun y hy => ?_⟩
          have hyS : y ∉ S := by
            simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
            rintro (rfl | rfl | rfl | rfl) <;> linarith [hy.1, hy.2]
          rw [hwD2_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hyS,
            hg_p1 y hy, hg_p1 x ⟨h14, h38⟩]
        · rcases lt_or_gt_of_ne hxne.2.2.1 with h12 | h12
          · refine ⟨Set.Ioo (3 / 8) (1 / 2), Ioo_mem_nhds h38 h12, fun y hy => ?_⟩
            have hyS : y ∉ S := by
              simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
              rintro (rfl | rfl | rfl | rfl) <;> linarith [hy.1, hy.2]
            rw [hwD2_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hyS,
              hg_p2 y hy, hg_p2 x ⟨h38, h12⟩]
          · rcases lt_or_gt_of_ne hxne.2.2.2 with h34 | h34
            · refine ⟨Set.Ioo (1 / 2) (3 / 4), Ioo_mem_nhds h12 h34, fun y hy => ?_⟩
              have hyS : y ∉ S := by
                simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
                rintro (rfl | rfl | rfl | rfl) <;> linarith [hy.1, hy.2]
              rw [hwD2_eq y ⟨by linarith [hy.1], by linarith [hy.2]⟩ hyS,
                hg_p3 y hy, hg_p3 x ⟨h12, h34⟩]
            · refine ⟨Set.Ioo (3 / 4) 1, Ioo_mem_nhds h34 hxIoo.2, fun y hy => ?_⟩
              have hyS : y ∉ S := by
                simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
                rintro (rfl | rfl | rfl | rfl) <;> linarith [hy.1, hy.2]
              rw [hwD2_eq y ⟨by linarith [hy.1], hy.2⟩ hyS,
                hg_zero_ge y hy.1.le, hg_zero_ge x h34.le]
    obtain ⟨U, hU, hUeq⟩ := hnhds
    have hev : wD (wD (extendIco f_cb)) =ᶠ[𝓝 x] fun _ => g x := Filter.eventually_of_mem hU hUeq
    rw [wD_apply, Filter.EventuallyEq.deriv_eq (by
      filter_upwards [hev.eventuallyEq_nhds] with y hy; exact hy.deriv_eq)]
    simp
  have hwD3_mem : MemLp (wD (wD (wD (extendIco f_cb)))) ⊤ (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    (MemLp.zero : MemLp (0 : ℝ → ℝ) ⊤ _).ae_eq hwD3_ae.symm
  have hwD3_ess : essSupIco (wD (wD (wD (extendIco f_cb)))) = 0 := by
    rw [essSupIco_def, eLpNorm_congr_ae hwD3_ae, eLpNorm_zero]; simp
  refine ⟨f_cb, hf_w20, hwd_w20, hwD3_mem, fun n hn hbound => ?_⟩
  have hlam : 0 < lambdaSeq n := by
    have hn_pos : (0 : ℝ) < 3 * (n : ℝ) ^ 2 := by positivity
    exact lt_of_lt_of_le (div_pos one_pos hn_pos) (inv_three_mul_sq_le_lambdaSeq hn)
  let d : CB01 := modMKZGSCLM n hn f_cb - f_cb
  have hd_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      extendIco d x = modMKZGSOp n (extendIco f_cb) x - extendIco f_cb x := fun x hx => by
    rw [extendIco_of_mem d hx]; change modMKZGSCLM n hn f_cb ⟨x, hx⟩ - f_cb ⟨x, hx⟩ = _
    rw [modMKZGSCLM_apply, extendIco_of_mem f_cb hx]
  have hd_cont : ContinuousAt (extendIco d) (1 / 4) :=
    (extendIco_continuousOn d).continuousAt (Ico_mem_nhds (by norm_num) (by norm_num))
  have hlim_left : Tendsto (fun x => extendIco d x) (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have hxS : x ∉ S := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl | rfl) <;> linarith [hx.1, hx.2]
    have h0 := hbound x hxIco
    rw [hwD3_ess, mul_zero, abs_nonpos_iff, ← hd_eq x hxIco, hwD2_eq x hxIoo hxS,
      hg_zero_le x hx.2.le, mul_zero, add_zero] at h0
    exact h0.symm
  have hlim_right : Tendsto (fun x => extendIco d x)
      (𝓝[>] (1 / 4 : ℝ)) (𝓝 (-(lambdaSeq n * c1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 4 : ℝ) < 3 / 8)] with x hx
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxS : x ∉ S := by
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl | rfl) <;> linarith [hx.1, hx.2]
    have h0 := hbound x hxIco
    rw [hwD3_ess, mul_zero, abs_nonpos_iff, ← hd_eq x hxIco, hwD2_eq x hxIoo hxS,
      hg_p1 x hx] at h0
    linarith
  have hval_left : extendIco d (1 / 4) = 0 :=
    tendsto_nhds_unique (hd_cont.tendsto.mono_left nhdsWithin_le_nhds) hlim_left
  have hval_right : extendIco d (1 / 4) = -(lambdaSeq n * c1) :=
    tendsto_nhds_unique (hd_cont.tendsto.mono_left nhdsWithin_le_nhds) hlim_right
  linarith [mul_pos hlam hc1_pos]

end

end Papers.arxiv_2506_14392
