module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Geometry-preserving
   Numerical Scheme for Riemannian Stochastic Differential Equations", arXiv:2504.12631v1,
   https://arxiv.org/abs/2504.12631v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12631.StepErrorDecomposition
public import Papers.arxiv_2504_12631.StepErrorMartingale

import Mathlib.Algebra.Order.Chebyshev

/-!
# Stepwise Discretization Error and Lemma 2 (`expEMPath` vs. `auxProcess`)

Formalizes the maximal $L^2$ bound for `stepErrA`, strong measurability and $L^2$ integrability of
the pathwise supremum `sup_{0 ≤ t ≤ T} ‖x̂(t) - x_δ(t)‖`, and **Lemma 2** (`lem:2`), proving the
uniform $L^2$ discretization error bound `O(δ^{1 - ε})` between `expEMPath` and `auxProcess` on
`[0, T]` under standard Lean axioms. Re-exports `StepErrorDecomposition` and `StepErrorMartingale`.

## Main declarations

* `integral_sq_partialSups_stepErrA_le`: maximal $L^2$ bound (`eq:c3`) for `stepErrA`.
* `aestronglyMeasurable_sSup_expEMPath_sub_auxProcess`,
  `memLp_sSup_expEMPath_sub_auxProcess`: measurability and `L^2` integrability of
  `sup_{0 ≤ t ≤ T} ‖x̂(t) - x_δ(t)‖`.
* `stepDiscretizationConst`, `stepDiscretizationConst_pos`,
  `integral_sq_sSup_expEMPath_sub_auxProcess_le`,
  `integral_sq_sSup_expEMPath_sub_auxProcess_le_of_one`: **Lemma 2** (`lem:2`) and its
  codimension-`1` specialization.

## Source correspondence

* Section 5 (`lem:2`) and Appendix C (`eq:c3`) of Wang and Solo (arXiv:2504.12631v1).

## Formalization Notes

* Repairs Appendix C (`main.tex:620`), where `E[‖E_k‖]²` and `C_3` appear in place of
  `E[‖E_k^a‖²]` and `C_3²` (`approxConstC3 m L₁ L₂ L₃ ^ 2`), and requires `HasNormalCoercivity`
  for `m ≥ 2` while retaining literal `HasGradLowerBound` at `m = 1` (see
  `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2504_12631

/-! ### 1. Maximal $L^2$ bound for `stepErrA` -/
section StepErrABound
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

private lemma partialSups_sq_le_card_mul_sum (E_seq : ℕ → Ω → EuclideanSpace ℝ (Fin (n + m)))
    (M : ℕ) (ω₀ : Ω) :
    (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) M ω₀) ^ 2 ≤
      (M : ℝ) * ∑ k ∈ Finset.range M, ‖E_seq k ω₀‖ ^ 2 := by
  have hps_le : partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) M ω₀ ≤
      ∑ k ∈ Finset.range M, ‖E_seq k ω₀‖ := by
    rw [Pi.partialSups_apply]; exact partialSups_le _ M _ fun m' hm' ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm') fun _ _ _ ↦ norm_nonneg _)
  have hps_nn := (norm_nonneg _).trans
    (le_partialSups_of_le (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', E_seq k ω'‖) (Nat.zero_le M) ω₀)
  exact ((sq_le_sq₀ hps_nn (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 hps_le).trans (by
    simpa only [Finset.card_range] using sq_sum_le_card_mul_sum_sq
      (s := Finset.range M) (f := fun k ↦ ‖E_seq k ω₀‖))

/-- Maximal $L^2$ bound (`eq:c3`) for `stepErrA`: `Δ_a ≤ 32 C₃² C⁶ T² (64 T³ + 15 d⁶) δ`. -/
theorem integral_sq_partialSups_stepErrA_le (hr : IsRegularZeroLocus h) {L₁ L₂ L₃ L C : ℝ}
    (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    Integrable (fun ω₀ ↦
        (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖)
          M ω₀) ^ 2) P ∧
      ∫ ω₀, (partialSups (fun m' ω' ↦
          ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖) M ω₀) ^ 2 ∂P ≤
        32 * approxConstC3 m L₁ L₂ L₃ ^ 2 * C ^ 6 * (T : ℝ) ^ 2 *
          (64 * (T : ℝ) ^ 3 + 15 * (d : ℝ) ^ 6) * (gridStep T M : ℝ) := by
  have := hW.isProbabilityMeasure; let δ := (gridStep T M : ℝ); let C3 := approxConstC3 m L₁ L₂ L₃
  have hC3_nn : 0 ≤ C3 := approxConstC3_nonneg m L₁ L₂ L₃
  have hM_δ := mul_gridStep_eq T hM
  have hδ_le_T : δ ≤ (T : ℝ) :=
    hM_δ ▸ le_mul_of_one_le_left (NNReal.coe_nonneg _) (by exact_mod_cast hM)
  let maj ω₀ := (M : ℝ) * ∑ k ∈ Finset.range M, 32 * C3 ^ 2 * C ^ 6 *
    (64 * δ ^ 6 + (d : ℝ) ^ 5 * ∑ j : Fin d,
      (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 6)
  have hmaj_int : Integrable maj P := (integrable_finsetSum (Finset.range M) fun k _ ↦
    ((integrable_const (64 * δ ^ 6)).add ((integrable_finsetSum Finset.univ fun j _ ↦
      (gaussian_gridSub_moments hW T M k j).2.2.1).const_mul _)).const_mul _).const_mul _
  have hpt : ∀ ω₀, (partialSups (fun m' ω' ↦
      ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖) M ω₀) ^ 2 ≤ maj ω₀ := fun ω₀ ↦ by
    refine (partialSups_sq_le_card_mul_sum _ M ω₀).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg M))
    set xHat := expEMIterate h αs α W T M x₀ k ω₀
    set ΔW : Fin d → ℝ := fun j ↦ W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀
    set v := expEMTanVec h αs (stratToItoDrift α) α δ ΔW xHat
    have hx := expEMIterate_mem_zeroLocus (αs := αs) (α := α) (W := W) T M (hx₀_mem ω₀) k
    have hv_le : ‖v‖ ≤ 2 * C * δ + C * ∑ j : Fin d, |ΔW j| := by
      refine (by dsimp only [v]; rw [expEMTanVec_def]; exact norm_tangentProj_le h xHat _ :
        ‖v‖ ≤ ‖expEMEulerVec αs (stratToItoDrift α) α δ ΔW xHat‖).trans ?_
      exact norm_eulerVec_le hC (NNReal.coe_nonneg _) ΔW hx
    have hpow6 : (∑ j : Fin d, |ΔW j|) ^ 6 ≤ (d : ℝ) ^ 5 * ∑ j : Fin d, (ΔW j) ^ 6 := by
      have h6 : (∑ j : Fin d, ΔW j ^ 2) ^ 3 ≤ (d : ℝ) ^ 2 * ∑ j : Fin d, ΔW j ^ 6 := by
        simpa [Finset.card_univ, Fintype.card_fin, ← pow_mul] using
          pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun j : Fin d ↦ ΔW j ^ 2)
            (fun _ _ ↦ sq_nonneg _) 2
      calc (∑ j : Fin d, |ΔW j|) ^ 6 = ((∑ j : Fin d, |ΔW j|) ^ 2) ^ 3 := by ring
        _ ≤ ((d : ℝ) * ∑ j : Fin d, ΔW j ^ 2) ^ 3 :=
            pow_le_pow_left₀ (sq_nonneg _) (sq_sum_abs_le_card_mul_sum_sq ΔW) 3
        _ ≤ (d : ℝ) ^ 5 * ∑ j : Fin d, ΔW j ^ 6 := by
            nlinarith [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3]
    have hv6 : ‖v‖ ^ 6 ≤ 32 * C ^ 6 * (64 * δ ^ 6 + (d : ℝ) ^ 5 * ∑ j : Fin d, (ΔW j) ^ 6) := by
      have hab : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := fun a b ha hb ↦ by
        have h2 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
        have h3 : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * (a ^ 6 + b ^ 6) := by
          nlinarith [show 0 ≤ (a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) by positivity]
        exact ((pow_le_pow_left₀ (sq_nonneg _) h2 3).trans_eq' (by ring)).trans (by linarith)
      exact (pow_le_pow_left₀ (norm_nonneg v) hv_le 6).trans ((hab _ _ (by positivity [hC.pos])
        (mul_nonneg hC.pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).trans
        (by rw [show (2 * C * δ) ^ 6 + (C * ∑ j : Fin d, |ΔW j|) ^ 6 =
              C ^ 6 * (64 * δ ^ 6 + (∑ j : Fin d, |ΔW j|) ^ 6) by ring, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left (add_le_add_right hpow6 _) (by positivity [hC.pos])))
    rw [stepErrA_apply]; dsimp only
    calc ‖geoExp h xHat v - xHat - v - (1 / 2 : ℝ) • secondFundamentalForm h xHat v v‖ ^ 2
        ≤ (C3 * ‖v‖ ^ 3) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
            (norm_geoExp_sub_taylor_le_of_normalCoercivity hr hc hb hx
              (expEMTanVec_mem_tangentSpace h αs (stratToItoDrift α) α δ ΔW xHat))
      _ = C3 ^ 2 * ‖v‖ ^ 6 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hv6 (sq_nonneg _)).trans_eq (by ring)
  have hint := integrable_partialSups_sq_of_bound
    (fun k ↦ (stronglyMeasurable_stepErr_ABCD hr hL hW T M hx₀_mem hx₀ k).1) hmaj_int hpt
  refine ⟨hint, (integral_mono hint hmaj_int hpt).trans ?_⟩
  dsimp only [maj]
  rw [integral_const_mul, integral_finsetSum (f := fun k a ↦ 32 * C3 ^ 2 * C ^ 6 * (64 * δ ^ 6 +
      (d : ℝ) ^ 5 * ∑ j : Fin d, (W j (gridPt T M (k + 1)) a - W j (gridPt T M k) a) ^ 6))
    (Finset.range M) fun k _ ↦ ((integrable_const (64 * δ ^ 6)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦
        (gaussian_gridSub_moments hW T M k j).2.2.1).const_mul _)).const_mul _]
  have hterm_int : ∀ k, ∫ ω₀, 32 * C3 ^ 2 * C ^ 6 * (64 * δ ^ 6 + (d : ℝ) ^ 5 *
      ∑ j : Fin d, (W j (gridPt T M (k + 1)) ω₀ - W j (gridPt T M k) ω₀) ^ 6) ∂P =
      32 * C3 ^ 2 * C ^ 6 * (64 * δ ^ 6 + 15 * (d : ℝ) ^ 6 * δ ^ 3) := fun k ↦ by
    rw [integral_const_mul, integral_add (integrable_const _) ((integrable_finsetSum Finset.univ
        fun j _ ↦ (gaussian_gridSub_moments hW T M k j).2.2.1).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (gaussian_gridSub_moments hW T M k j).2.2.1,
      (Finset.sum_congr rfl fun j _ ↦ (gaussian_gridSub_moments hW T M k j).2.2.2.2.2.2.2).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])]; ring
  simp only [hterm_int, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hδ3 : δ ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ (NNReal.coe_nonneg _) hδ_le_T 3
  calc (M : ℝ) * ((M : ℝ) * (32 * C3 ^ 2 * C ^ 6 * (64 * δ ^ 6 + 15 * (d : ℝ) ^ 6 * δ ^ 3)))
      = 32 * C3 ^ 2 * C ^ 6 * ((M : ℝ) * δ) ^ 2 * (64 * δ ^ 3 + 15 * (d : ℝ) ^ 6) * δ := by ring
    _ = 32 * C3 ^ 2 * C ^ 6 * (T : ℝ) ^ 2 * (64 * δ ^ 3 + 15 * (d : ℝ) ^ 6) * δ := by rw [hM_δ]
    _ ≤ _ := by gcongr
end StepErrABound

/-! ### 2. Measurability, $L^2$ integrability, and Lemma 2 (`lem:2`) -/
section Lemma2
variable {n m d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {αs : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
    {α : Fin d → EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))}
  {x₀ : Ω → EuclideanSpace ℝ (Fin (n + m))}

private lemma sSup_Icc_eq_max_rat {f : ℝ≥0 → ℝ} {T : ℝ≥0} {M : ℕ} (hT : 0 < T) (hM : 0 < M)
    (hcont : ∀ k : Fin M, ContinuousOn f (Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1))))
    (hbdd : BddAbove (f '' Set.Icc 0 T)) :
    sSup (f '' Set.Icc 0 T) = max (f T) (⨆ p : {t : ℝ≥0 // t ∈ ratGridIcc 0 T ∪
      (Set.range (fun k : Fin M ↦ gridPt T M k.1))}, f p.1) := by
  let S : Set ℝ≥0 := ratGridIcc 0 T ∪ Set.range (fun k : Fin M ↦ gridPt T M k.1)
  have hS_sub : S ⊆ Set.Icc 0 T := by
    rintro t (ht | ⟨k, rfl⟩); exacts [(mem_ratGridIcc_iff.1 ht).2,
      ⟨zero_le, gridPt_le_of_le hM.ne' k.2.le⟩]
  have _ : Nonempty S := ⟨⟨0, Or.inl (mem_ratGridIcc_iff.2 ⟨Or.inl rfl, le_rfl, zero_le⟩)⟩⟩
  have hbdd_S : BddAbove (Set.range fun p : S ↦ f p.1) :=
    let ⟨B, hB⟩ := hbdd; ⟨B, by rintro _ ⟨p, rfl⟩; exact hB ⟨p.1, hS_sub p.2, rfl⟩⟩
  refine le_antisymm (csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_)
    (max_le (le_csSup hbdd ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩)
      (ciSup_le fun p ↦ le_csSup hbdd ⟨p.1, hS_sub p.2, rfl⟩))
  rintro _ ⟨t, ht, rfl⟩; obtain h_eq | ht_lt := ht.2.eq_or_lt
  · rw [h_eq]; exact le_max_left _ _
  · obtain ⟨hk, ht_Ico⟩ := gridIndex_lt_and_mem_Ico hT hM ht_lt
    let k : Fin M := ⟨gridIndex T M t, hk⟩
    refine le_trans ?_ (le_max_right _ _); by_contra hgt; push Not at hgt
    obtain ⟨ε, _, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont k t ht_Ico).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgt))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (lt_min (by linarith : (t : ℝ) < (t : ℝ) + ε) (NNReal.coe_lt_coe.2 ht_Ico.2))
    let s : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hsc : (s : ℝ) = (q : ℝ) := Real.coe_toNNReal _ ((NNReal.coe_nonneg t).trans hq1.le)
    have hs_Ico : s ∈ Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1)) :=
      ⟨ht_Ico.1.trans (NNReal.coe_le_coe.1 (hsc ▸ hq1.le)),
       NNReal.coe_lt_coe.1 (hsc ▸ hq2.trans_le (min_le_right _ _))⟩
    have hs_ball : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, NNReal.dist_eq, hsc, abs_of_nonneg (by linarith)]
      linarith [hq2.trans_le (min_le_left _ _)]
    exact (hball ⟨hs_ball, hs_Ico⟩).not_ge (le_ciSup hbdd_S ⟨s, Or.inl (mem_ratGridIcc_iff.2
      ⟨Or.inr (Or.inr ⟨q, rfl⟩), zero_le, hs_Ico.2.le.trans (gridPt_le_of_le hM.ne' k.2)⟩)⟩)

/-- Almost-sure strong measurability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖x̂(t) - x_δ(t)‖`. -/
theorem aestronglyMeasurable_sSup_expEMPath_sub_auxProcess (hr : IsRegularZeroLocus h)
    (htan : IsTangentCoeff h αs α) (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    {L C : ℝ} (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    AEStronglyMeasurable (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀‖) ''
      Set.Icc 0 T)) P := by
  have := hW.isProbabilityMeasure; let hWf := hW.coord_isFilteredPreBrownianReal
  let S : Set ℝ≥0 := ratGridIcc 0 T ∪ Set.range (fun k : Fin M ↦ gridPt T M k.1)
  have _ : Countable S := ((countable_ratGridIcc 0 T).union (Set.countable_range _)).to_subtype
  have hsm_err : ∀ k, StronglyMeasurable (fun ω₀ ↦ stepErrA h αs α W T M x₀ k ω₀ +
      stepErrB h αs α W T M x₀ k ω₀ + stepErrC h αs α W T M x₀ k ω₀ +
      stepErrD h αs α W T M x₀ k ω₀) := fun k ↦ by
    obtain ⟨hA, hB, hC', hD⟩ := stronglyMeasurable_stepErr_ABCD hr hL hW T M hx₀_mem hx₀ k
    exact ((hA.add hB).add hC').add hD
  have hdiff_aem : ∀ t : ℝ≥0, t ≤ T → AEMeasurable (fun ω₀ ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) P := fun t ht ↦ by
    obtain h_eq | ht_lt := ht.eq_or_lt
    · rw [h_eq]; refine (Finset.stronglyMeasurable_fun_sum (Finset.range M) fun k _ ↦
        hsm_err k).norm.aestronglyMeasurable.aemeasurable.congr ?_
      filter_upwards [expEMIterate_sub_auxProcess_gridPt (hW := hWf) hr htan hα_diff hL hC
        T M hx₀_mem hx₀ hW_cont] with ω₀ htel
      have hM_eq := htel M le_rfl; rw [gridPt_self hM.ne'] at hM_eq
      rw [expEMPath_self_eq hT hM ω₀, hM_eq]
    · obtain ⟨hk, ht_Ico⟩ := gridIndex_lt_and_mem_Ico hT hM ht_lt; set k := gridIndex T M t
      have hc : ∀ {f : EuclideanSpace ℝ (Fin (n + m)) → EuclideanSpace ℝ (Fin (n + m))},
        ContinuousOn f (zeroLocus h) →
          StronglyMeasurable (fun ω₀ ↦ f (expEMIterate h αs α W T M x₀ k ω₀)) :=
        fun hf ↦ (stronglyMeasurable_comp_expEMIterate_on hr hL T M hx₀_mem hx₀ hW.2.2.1 hf k).mono
          (ℱ.le _)
      have hsm_t : StronglyMeasurable (fun ω₀ ↦ (∑ k' ∈ Finset.range k,
          (stepErrA h αs α W T M x₀ k' ω₀ + stepErrB h αs α W T M x₀ k' ω₀ +
            stepErrC h αs α W T M x₀ k' ω₀ + stepErrD h αs α W T M x₀ k' ω₀)) -
          ((t : ℝ) - (gridPt T M k : ℝ)) • (αs (expEMIterate h αs α W T M x₀ k ω₀) +
            stratToItoDrift α (expEMIterate h αs α W T M x₀ k ω₀)) -
          ∑ j : Fin d, (W j t ω₀ - W j (gridPt T M k) ω₀) •
            α j (expEMIterate h αs α W T M x₀ k ω₀)) :=
        ((Finset.stronglyMeasurable_fun_sum _ fun k' _ ↦ hsm_err k').fun_sub
          (((hc hL.continuousOn_αs).fun_add (hc hL.continuousOn_αd)).fun_const_smul _)).fun_sub
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            (((hW.2.2.1 j t).mono (ℱ.le _) le_rfl).sub
              ((hW.2.2.1 j _).mono (ℱ.le _) le_rfl)).stronglyMeasurable.fun_smul
              (hc (hL.continuousOn_α j)))
      refine hsm_t.norm.aestronglyMeasurable.aemeasurable.congr ?_
      filter_upwards [expEMIterate_sub_auxProcess_gridPt (hW := hWf) hr htan hα_diff hL hC
          T M hx₀_mem hx₀ hW_cont,
        ae_all_iff.mpr fun j : Fin M ↦ auxProcess_step_formula_of_lipschitz
          (hW := hWf) hr hL hC T j.2 hx₀_mem hx₀ hW_cont] with ω₀ htel hstep
      have hre : ∀ a b c e : EuclideanSpace ℝ (Fin (n + m)), a - (b + c + e) = (a - b) - c - e :=
        fun _ _ _ _ ↦ by abel
      rw [expEMPath_eq_iterate_of_mem_Ico hT hM hk ht_Ico ω₀,
        hstep ⟨k, hk⟩ t ⟨ht_Ico.1, ht_Ico.2.le⟩, hre, htel k hk.le]
  have hcont_ae : ∀ᵐ ω₀ ∂P, ∀ k : Fin M, ContinuousOn (fun t : ℝ≥0 ↦
      ‖expEMPath h αs α W T M x₀ t ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖)
      (Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1))) := by
    filter_upwards [ae_all_iff.mpr hW_cont,
      ae_all_iff.mpr fun k : Fin M ↦ auxProcess_step_formula_of_lipschitz
        (hW := hWf) hr hL hC T k.2 hx₀_mem hx₀ hW_cont] with ω₀ hcont hstep k
    have heq : Set.EqOn
        (fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
          auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖)
        (fun t : ℝ≥0 ↦ ‖expEMIterate h αs α W T M x₀ k.1 ω₀ -
          (auxProcess h αs α ℱ W P hWf T M x₀ (gridPt T M k.1) ω₀ +
            ((t : ℝ) - (gridPt T M k.1 : ℝ)) •
              (αs (expEMIterate h αs α W T M x₀ k.1 ω₀) +
                stratToItoDrift α (expEMIterate h αs α W T M x₀ k.1 ω₀)) +
            ∑ j : Fin d, (W j t ω₀ - W j (gridPt T M k.1) ω₀) •
              α j (expEMIterate h αs α W T M x₀ k.1 ω₀))‖)
        (Set.Ico (gridPt T M k.1) (gridPt T M (k.1 + 1))) := fun t ht ↦ by
      dsimp only
      rw [expEMPath_eq_iterate_of_mem_Ico hT hM k.2 ht ω₀, hstep k t ⟨ht.1, ht.2.le⟩]
    refine ContinuousOn.congr (Continuous.continuousOn
      ((continuous_const.sub ((continuous_const.add
        ((NNReal.continuous_coe.sub continuous_const).smul continuous_const)).add
        (continuous_finsetSum Finset.univ fun j _ ↦
          ((hcont j).sub continuous_const).smul continuous_const))).norm)) heq
  have hae_eq : (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hWf T M x₀ t ω₀‖) '' Set.Icc 0 T)) =ᵐ[P]
      fun ω₀ ↦ max ‖expEMPath h αs α W T M x₀ T ω₀ - auxProcess h αs α ℱ W P hWf T M x₀ T ω₀‖
        (⨆ p : S, ‖expEMPath h αs α W T M x₀ p.1 ω₀ -
          auxProcess h αs α ℱ W P hWf T M x₀ p.1 ω₀‖) := by
    filter_upwards [hcont_ae, bddAbove_norm_expEMPath_sub_auxProcess_ae (hW := hWf) hr htan
      hα_diff hL hC hT hM hx₀_mem hx₀ hW_cont] with ω₀ hcont hbdd
    exact sSup_Icc_eq_max_rat hT hM hcont hbdd
  exact ((hdiff_aem T le_rfl).sup (AEMeasurable.iSup fun p : S ↦
    hdiff_aem p.1 (p.2.elim (fun hp ↦ (mem_ratGridIcc_iff.1 hp).2.2) fun ⟨k, hk⟩ ↦
      hk ▸ gridPt_le_of_le hM.ne' k.2.le))).aestronglyMeasurable.congr hae_eq.symm

/-- $L^2(P)$ integrability of `ω₀ ↦ sup_{0 ≤ t ≤ T} ‖x̂(t) - x_δ(t)‖`. -/
theorem memLp_sSup_expEMPath_sub_auxProcess (hr : IsRegularZeroLocus h)
    (htan : IsTangentCoeff h αs α) (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h) (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    MemLp (fun ω₀ ↦ sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀‖) ''
      Set.Icc 0 T)) 2 P := by
  have := hW.isProbabilityMeasure; let hWf := hW.coord_isFilteredPreBrownianReal
  have haesm := aestronglyMeasurable_sSup_expEMPath_sub_auxProcess hr htan hα_diff hL hC hW
    hW_cont hT hM hx₀_mem hx₀
  have hrhs_int : Integrable (fun ω₀ ↦
      6 * ((partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖)
            M ω₀) ^ 2 +
          (2 * C * (gridStep T M : ℝ)) ^ 2 + C ^ 2 * (∑ j : Fin d, gridOsc (W j) T M ω₀) ^ 2)) P :=
    ((((((integral_sq_partialSups_stepErrA_le hr hc hb hL hC hW T hM hx₀_mem hx₀).1.add
      (integral_sq_partialSups_stepErrB_le hr hc hb hL hC hW T hM hx₀_mem hx₀).1).add
      (integral_sq_partialSups_stepErrC_le hr hc hb hL hC hW T hM hx₀_mem hx₀).1).add
      (integral_sq_partialSups_stepErrD_le hr hc hb hL hC hW T hM hx₀_mem hx₀).1).add
      (integrable_const _)).add
      ((integrable_sq_sum_gridOsc (fun j ↦ ⟨hW.2.1 j, hW_cont j⟩) T M).const_mul _)).const_mul _
  refine (memLp_two_iff_integrable_sq haesm).2 (hrhs_int.mono (haesm.pow 2) ?_)
  filter_upwards [sq_sSup_norm_expEMPath_sub_auxProcess_le_ae (hW := hWf) hr htan hα_diff hL hC
    hT hM hx₀_mem hx₀ hW_cont] with ω₀ hω
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]; exact hω

/-- Explicit `M`-independent constant for Lemma 2 (`lem:2`). -/
def stepDiscretizationConst (m d : ℕ) (L₁ L₂ L₃ C : ℝ) (T : ℝ≥0) (ε : ℝ) : ℝ :=
  6 * (32 * approxConstC3 m L₁ L₂ L₃ ^ 2 * C ^ 6 * (T : ℝ) ^ 2 *
      (64 * (T : ℝ) ^ 3 + 15 * (d : ℝ) ^ 6) * (T : ℝ) ^ ε +
    2 * (d : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
    (d : ℝ) ^ 4 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
    (32 * (d : ℝ) ^ 2 * (T : ℝ) + 8 * (T : ℝ) ^ 2) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 *
      (T : ℝ) * (T : ℝ) ^ ε +
    4 * C ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
    C ^ 2 * (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε))
/-- Definitional unfolding of `stepDiscretizationConst`. -/
theorem stepDiscretizationConst_def (m d : ℕ) (L₁ L₂ L₃ C : ℝ) (T : ℝ≥0) (ε : ℝ) :
    stepDiscretizationConst m d L₁ L₂ L₃ C T ε =
      6 * (32 * approxConstC3 m L₁ L₂ L₃ ^ 2 * C ^ 6 * (T : ℝ) ^ 2 *
          (64 * (T : ℝ) ^ 3 + 15 * (d : ℝ) ^ 6) * (T : ℝ) ^ ε +
        2 * (d : ℝ) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
        (d : ℝ) ^ 4 * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
        (32 * (d : ℝ) ^ 2 * (T : ℝ) + 8 * (T : ℝ) ^ 2) * (approxConstC2 m L₁ L₂ * C ^ 2) ^ 2 *
          (T : ℝ) * (T : ℝ) ^ ε +
        4 * C ^ 2 * (T : ℝ) * (T : ℝ) ^ ε +
        C ^ 2 * (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε)) := by rfl
/-- Positivity of `stepDiscretizationConst` whenever `C > 0`, `T > 0`, and `ε > 0`. -/
theorem stepDiscretizationConst_pos (m d : ℕ) {L₁ L₂ L₃ C ε : ℝ} (hC : 0 < C) {T : ℝ≥0}
    (hT : 0 < T) (hε : 0 < ε) : 0 < stepDiscretizationConst m d L₁ L₂ L₃ C T ε := by
  rw [stepDiscretizationConst_def]
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.2 hT
  positivity

/-- **Lemma 2 (`lem:2`)**: Uniform $L^2$ discretization error bound `O(δ^{1 - ε})` between the
Exponential Euler--Maruyama scheme `expEMPath` and the continuous auxiliary process `auxProcess`
over `[0, T]`. -/
theorem integral_sq_sSup_expEMPath_sub_auxProcess_le
    {h : EuclideanSpace ℝ (Fin (n + m)) → Fin m → ℝ}
    (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ} (hc : HasNormalCoercivity h L₁)
    (hb : HasHigherDerivBounds h L₂ L₃) (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀‖) ''
      Set.Icc 0 T)) ^ 2 ∂P ≤
      stepDiscretizationConst m d L₁ L₂ L₃ C T ε * (gridStep T M : ℝ) ^ (1 - ε) := by
  have := hW.isProbabilityMeasure; let hr := IsRegularZeroLocus.of_hasNormalCoercivity hh hc
  let hWf := hW.coord_isFilteredPreBrownianReal; let δ := (gridStep T M : ℝ)
  have hδ_pos : 0 < δ := NNReal.coe_pos.2 (gridStep_pos hT hM)
  have hδ_le_T : δ ≤ (T : ℝ) :=
    (mul_gridStep_eq T hM) ▸ le_mul_of_one_le_left (NNReal.coe_nonneg _) (by exact_mod_cast hM)
  have hδ_pow : δ ≤ (T : ℝ) ^ ε * δ ^ (1 - ε) :=
    (by rw [← Real.rpow_add hδ_pos, add_sub_cancel, Real.rpow_one] :
        δ = δ ^ ε * δ ^ (1 - ε)).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ_pos.le hδ_le_T hε.le) (by positivity))
  have hδ2_le : δ ^ 2 ≤ (T : ℝ) * (T : ℝ) ^ ε * δ ^ (1 - ε) :=
    ((sq δ).trans_le (mul_le_mul hδ_le_T hδ_pow hδ_pos.le (NNReal.coe_nonneg T))).trans_eq (by ring)
  obtain ⟨hAi, hAb⟩ := integral_sq_partialSups_stepErrA_le hr hc hb hL hC hW T hM hx₀_mem hx₀
  obtain ⟨hBi, hBb⟩ := integral_sq_partialSups_stepErrB_le hr hc hb hL hC hW T hM hx₀_mem hx₀
  obtain ⟨hCi, hCb⟩ := integral_sq_partialSups_stepErrC_le hr hc hb hL hC hW T hM hx₀_mem hx₀
  obtain ⟨hDi, hDb⟩ := integral_sq_partialSups_stepErrD_le hr hc hb hL hC hW T hM hx₀_mem hx₀
  have hFi : Integrable (fun ω₀ ↦ C ^ 2 * (∑ j : Fin d, gridOsc (W j) T M ω₀) ^ 2) P :=
    (integrable_sq_sum_gridOsc (fun j ↦ ⟨hW.2.1 j, hW_cont j⟩) T M).const_mul _
  have hFb : ∫ ω₀, C ^ 2 * (∑ j : Fin d, gridOsc (W j) T M ω₀) ^ 2 ∂P ≤
      C ^ 2 * (d : ℝ) ^ 2 * (2 * (4 * (T : ℝ)) ^ ε / ε + 4 * (T : ℝ) ^ ε) * δ ^ (1 - ε) := by
    rw [integral_const_mul]
    have hosc := integral_sq_sum_gridOsc_le (fun j ↦ ⟨hW.2.1 j, hW_cont j⟩) hT hε hM
    rw [← gridStep_def] at hosc
    exact (mul_le_mul_of_nonneg_left hosc (sq_nonneg C)).trans_eq (by ring)
  have hmem := memLp_sSup_expEMPath_sub_auxProcess hr htan hα_diff hc hb hL hC hW hW_cont hT hM
    hx₀_mem hx₀
  let fA ω₀ :=
    (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrA h αs α W T M x₀ k ω'‖) M ω₀) ^ 2
  let fB ω₀ :=
    (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrB h αs α W T M x₀ k ω'‖) M ω₀) ^ 2
  let fC ω₀ :=
    (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrC h αs α W T M x₀ k ω'‖) M ω₀) ^ 2
  let fD ω₀ :=
    (partialSups (fun m' ω' ↦ ‖∑ k ∈ Finset.range m', stepErrD h αs α W T M x₀ k ω'‖) M ω₀) ^ 2
  let fF ω₀ := C ^ 2 * (∑ j : Fin d, gridOsc (W j) T M ω₀) ^ 2
  have hmono := integral_mono_ae hmem.integrable_sq
    ((((((hAi.add hBi).add hCi).add hDi).add (integrable_const ((2 * C * δ) ^ 2))).add
      hFi).const_mul 6)
    (sq_sSup_norm_expEMPath_sub_auxProcess_le_ae (hW := hWf) hr htan hα_diff hL hC hT hM
      hx₀_mem hx₀ hW_cont)
  dsimp only [Pi.add_apply, Pi.mul_apply] at hmono
  have hsum_int : ∫ ω₀, 6 * (fA ω₀ + fB ω₀ + fC ω₀ + fD ω₀ + (2 * C * δ) ^ 2 + fF ω₀) ∂P =
      6 * ((∫ ω₀, fA ω₀ ∂P) + (∫ ω₀, fB ω₀ ∂P) + (∫ ω₀, fC ω₀ ∂P) + (∫ ω₀, fD ω₀ ∂P) +
        4 * C ^ 2 * δ ^ 2 + ∫ ω₀, fF ω₀ ∂P) := by
    have h4i := ((hAi.add hBi).add hCi).add hDi
    rw [integral_const_mul, integral_add (f := fun ω₀ ↦ fA ω₀ + fB ω₀ + fC ω₀ + fD ω₀ +
        (2 * C * δ) ^ 2) (g := fF) (h4i.add (integrable_const _)) hFi,
      integral_add (f := fun ω₀ ↦ fA ω₀ + fB ω₀ + fC ω₀ + fD ω₀) (g := fun _ ↦ (2 * C * δ) ^ 2)
        h4i (integrable_const _),
      integral_add (f := fun ω₀ ↦ fA ω₀ + fB ω₀ + fC ω₀) (g := fD) ((hAi.add hBi).add hCi) hDi,
      integral_add (f := fun ω₀ ↦ fA ω₀ + fB ω₀) (g := fC) (hAi.add hBi) hCi,
      integral_add hAi hBi, integral_const, probReal_univ, one_smul]
    congr 1; ring
  have hA' := hAb.trans (mul_le_mul_of_nonneg_left hδ_pow (by positivity))
  have hB' := hBb.trans (mul_le_mul_of_nonneg_left hδ_pow (by positivity))
  have hC' := hCb.trans (mul_le_mul_of_nonneg_left hδ_pow (by positivity))
  have hD' := hDb.trans (mul_le_mul_of_nonneg_left hδ2_le (by positivity))
  have hE' := mul_le_mul_of_nonneg_left hδ2_le (by positivity : 0 ≤ 4 * C ^ 2)
  refine hmono.trans ?_
  rw [show (fun ω₀ ↦ (6 : ℝ) * (fA ω₀ + fB ω₀ + fC ω₀ + fD ω₀ + (2 * C * δ) ^ 2 + fF ω₀)) =
      fun ω₀ ↦ 6 * (fA ω₀ + fB ω₀ + fC ω₀ + fD ω₀ + (2 * C * δ) ^ 2 + fF ω₀) from rfl,
    hsum_int, stepDiscretizationConst_def]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA' hB') hC') hD') hE') hFb)
    (by norm_num)).trans_eq (by ring)

/-- Codimension-`1` specialization of Lemma 2 under `HasGradLowerBound h L₁`. -/
theorem integral_sq_sSup_expEMPath_sub_auxProcess_le_of_one
    {h : EuclideanSpace ℝ (Fin (n + 1)) → Fin 1 → ℝ}
    {αs : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {α : Fin d → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {x₀ : Ω → EuclideanSpace ℝ (Fin (n + 1))} (hh : ContDiff ℝ 3 h) {L₁ L₂ L₃ L C : ℝ}
    (hg : HasGradLowerBound h L₁) (hb : HasHigherDerivBounds h L₂ L₃)
    (htan : IsTangentCoeff h αs α)
    (hα_diff : ∀ x ∈ zeroLocus h, ∀ j, DifferentiableAt ℝ (α j) x)
    (hL : HasCoeffLipschitz h αs (stratToItoDrift α) α L)
    (hC : HasCoeffBound h αs (stratToItoDrift α) α C) (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hW_cont : ∀ j, ∀ᵐ ω₀ ∂P, Continuous (fun t ↦ W j t ω₀)) {T : ℝ≥0} {M : ℕ} (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) (hM : 0 < M) (hx₀_mem : ∀ ω₀, x₀ ω₀ ∈ zeroLocus h)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) :
    ∫ ω₀, (sSup ((fun t : ℝ≥0 ↦ ‖expEMPath h αs α W T M x₀ t ω₀ -
        auxProcess h αs α ℱ W P hW.coord_isFilteredPreBrownianReal T M x₀ t ω₀‖) ''
      Set.Icc 0 T)) ^ 2 ∂P ≤
      stepDiscretizationConst 1 d L₁ L₂ L₃ C T ε * (gridStep T M : ℝ) ^ (1 - ε) :=
  integral_sq_sSup_expEMPath_sub_auxProcess_le hh hg.hasNormalCoercivity_of_one hb htan hα_diff
    hL hC hW hW_cont hT hε hM hx₀_mem hx₀

end Lemma2

end Papers.arxiv_2504_12631
