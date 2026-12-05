module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2510_16208.ProblemFormulation

import Mathlib.Probability.Moments.SubGaussian

/-!
# Conditional Sub-Gaussian Martingale Concentration Bounds

Probability inequalities for vector-valued conditionally sub-Gaussian martingale differences in
`arXiv:2510.16208v1` (see `Papers/arxiv_2510_16208/GaussianVectorMartingale.lean` for the
Gaussian Fubini–Jensen vector-matrix martingale norm concentration bound):

1. Uniform lifting (`ae_forall_mgf_dotProduct_le`) from unit-sphere conditional sub-Gaussian MGF
   bounds to all directions `w : κ → ℝ` simultaneously on a single full-measure event via
   rational grid corner convex combinations.
2. Repaired conditional vector Freedman inequality (`freedman_cond_subgaussian_bound`),
   corresponding to Lemma `lem:freedman` (`supplement.tex`), where
   bounded predictable vectors `x_t` yield tail bound `σ * K * √(2 * T * log(2 / δ))`.

## Main declarations

* `Papers.arxiv_2510_16208.ae_forall_mgf_dotProduct_le`
* `Papers.arxiv_2510_16208.freedman_cond_subgaussian_bound`

## Source correspondence

* `supplement.tex`: Lemma `lem:freedman` used in Section 2
  (`thm:sysID`, Claims 1–3).

## Formalization Notes

See `README.md#formalization-notes` for the correction in Lemma `lem:freedman` adding
conditional centering and conditional `σ^2`-sub-Gaussianity given `ℱ_{t-1}` (refuted without
conditioning by `freedman_unconditional_counterexample`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2510_16208

/-! ### 1. Uniform-over-all-directions Conditional Sub-Gaussian MGF Lifting -/

private lemma inner_toLp_two_eq {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = dotProduct u v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma norm_toLp_two_le_sum_abs {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    ‖WithLp.toLp 2 u‖ ≤ ∑ i : κ, |u i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i ↦ |u i|)
      fun _ _ ↦ abs_nonneg _

/-- Any `m`-measurable function `f` is `condExpKernel μ m ω'`-a.e. constant and equal to `f ω'`
for `(μ.trim hm)`-almost every `ω'`. -/
lemma ae_trim_condExpKernel_eq_of_measurable {Ω β : Type*}
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) [MeasurableSpace β] [MeasurableEq β] {f : Ω → β} (hf : Measurable[m] f) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ ω ∂(condExpKernel μ m ω'), f ω' = f ω := by
  have hf_mΩ : Measurable[mΩ] f := hf.mono hm le_rfl
  have hf1 : @Measurable (Ω × Ω) β (m.prod mΩ) _ (fun p ↦ f p.1) :=
    hf.comp (@measurable_fst Ω Ω m mΩ)
  have hf2 : @Measurable (Ω × Ω) β (m.prod mΩ) _ (fun p ↦ f p.2) :=
    hf_mΩ.comp (@measurable_snd Ω Ω m mΩ)
  have hg : @Measurable (Ω × Ω) (β × β) (m.prod mΩ) _ (fun p ↦ (f p.1, f p.2)) :=
    hf1.prodMk hf2
  have hdiag : @MeasurableSet (Ω × Ω) (m.prod mΩ) {p : Ω × Ω | f p.1 = f p.2} :=
    hg measurableSet_diagonal
  rw [← Measure.ae_compProd_iff hdiag, compProd_trim_condExpKernel hm]
  have hdiagMap : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  exact (@ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) μ Function.diag
    (@Measurable.aemeasurable _ _ _ (m.prod mΩ) _ _ hdiagMap)
    (fun p ↦ f p.1 = f p.2) hdiag).mpr (ae_of_all _ fun _ ↦ rfl)

/-- Trim-measure version of `ae_forall_mgf_dotProduct_le`: for `(μ.trim hm)`-almost every `ω'`,
`exp (w ⬝ᵥ η)` is `condExpKernel μ m ω'`-integrable with MGF at most `exp (c * ‖w‖₂² / 2)`
simultaneously for all `w : κ → ℝ`. -/
lemma ae_trim_forall_mgf_dotProduct_le {Ω κ : Type*} [Fintype κ]
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {η : Ω → κ → ℝ} (hη : Measurable[mΩ] η) {c : ℝ≥0}
    (h : ∀ v : κ → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
      HasCondSubgaussianMGF m hm (fun ω ↦ dotProduct v (η ω)) c μ) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ w : κ → ℝ,
      Integrable (fun ω ↦ Real.exp (dotProduct w (η ω))) (condExpKernel μ m ω') ∧
        ∫ ω, Real.exp (dotProduct w (η ω)) ∂(condExpKernel μ m ω') ≤
          Real.exp ((c : ℝ) * ‖WithLp.toLp 2 w‖ ^ 2 / 2) := by
  classical
  by_cases hκ : IsEmpty κ
  · filter_upwards with ω' w
    have hdot : ∀ ω, dotProduct w (η ω) = 0 := fun ω ↦ by simp [dotProduct]
    have hnorm : ‖WithLp.toLp 2 w‖ = 0 := by simp [EuclideanSpace.norm_eq]
    simp only [hdot, hnorm, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div]
    exact ⟨integrable_const 1, by simp⟩
  have hrat : ∀ q : κ → ℚ, ∀ᵐ ω' ∂(μ.trim hm),
      Integrable (fun ω ↦ Real.exp (dotProduct (fun i ↦ (q i : ℝ)) (η ω)))
        (condExpKernel μ m ω') ∧
      ∫ ω, Real.exp (dotProduct (fun i ↦ (q i : ℝ)) (η ω)) ∂(condExpKernel μ m ω') ≤
        Real.exp ((c : ℝ) * ‖WithLp.toLp 2 (fun i ↦ (q i : ℝ))‖ ^ 2 / 2) := by
    intro q
    let qR : κ → ℝ := fun i ↦ (q i : ℝ)
    by_cases hq : q = 0
    · subst hq
      filter_upwards with ω'
      have hdot : ∀ ω, dotProduct (fun i : κ ↦ ((0 : κ → ℚ) i : ℝ)) (η ω) = 0 := fun ω ↦ by
        simp [dotProduct]
      have hnorm : ‖WithLp.toLp 2 (fun i : κ ↦ ((0 : κ → ℚ) i : ℝ))‖ = 0 := by
        simp [EuclideanSpace.norm_eq]
      simp only [hdot, hnorm, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_div]
      exact ⟨integrable_const 1, by simp⟩
    · have hqR_ne : WithLp.toLp 2 qR ≠ 0 := by
        intro hzero; apply hq; ext i
        have hi : qR i = 0 := congr_fun (congrArg WithLp.ofLp hzero) i
        exact Rat.cast_injective (by simpa [qR] using hi : (q i : ℝ) = ((0 : ℚ) : ℝ))
      let r : ℝ := ‖WithLp.toLp 2 qR‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hqR_ne
      let v : κ → ℝ := r⁻¹ • qR
      have hv : ‖WithLp.toLp 2 v‖ = 1 := by
        have hlp : WithLp.toLp 2 v = r⁻¹ • WithLp.toLp 2 qR := rfl
        rw [hlp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      have hsub := h v hv
      filter_upwards [hsub.ae_forall_integrable_exp_mul, hsub.mgf_le] with ω' hint hmgf
      have hdot : ∀ ω, r * dotProduct v (η ω) = dotProduct qR (η ω) := fun ω ↦ by
        rw [show v = r⁻¹ • qR from rfl, smul_dotProduct, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hr_pos.ne', one_mul]
      refine ⟨by simpa only [hdot] using hint r, ?_⟩
      have hmgf_r := hmgf r
      simp only [mgf, hdot] at hmgf_r
      exact hmgf_r.trans_eq (by dsimp [r, qR])
  have hall : ∀ᵐ ω' ∂(μ.trim hm), ∀ q : κ → ℚ,
      Integrable (fun ω ↦ Real.exp (dotProduct (fun i ↦ (q i : ℝ)) (η ω)))
        (condExpKernel μ m ω') ∧
      ∫ ω, Real.exp (dotProduct (fun i ↦ (q i : ℝ)) (η ω)) ∂(condExpKernel μ m ω') ≤
        Real.exp ((c : ℝ) * ‖WithLp.toLp 2 (fun i ↦ (q i : ℝ))‖ ^ 2 / 2) :=
    ae_all_iff.mpr hrat
  filter_upwards [hall] with ω' hω' w
  let qCorner (n : ℕ) (b : κ → Bool) (i : κ) : ℚ :=
    ((⌊((n : ℝ) + 1) * w i⌋ : ℚ) + if b i then 1 else 0) / ((n : ℚ) + 1)
  let qR (n : ℕ) (b : κ → Bool) (i : κ) : ℝ := (qCorner n b i : ℝ)
  let α (n : ℕ) (i : κ) : ℝ := ((n : ℝ) + 1) * w i - ⌊((n : ℝ) + 1) * w i⌋
  let p (n : ℕ) (b : κ → Bool) : ℝ := ∏ i : κ, if b i then α n i else 1 - α n i
  have hα_mem : ∀ n i, α n i ∈ Set.Icc (0 : ℝ) 1 := fun n i ↦
    ⟨sub_nonneg.mpr (Int.floor_le _),
      (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (((n : ℝ) + 1) * w i))).le⟩
  have hp_nonneg : ∀ n b, 0 ≤ p n b := fun n b ↦
    Finset.prod_nonneg fun i _ ↦ by
      by_cases hb : b i <;> simp [hb, (hα_mem n i).1, sub_nonneg.mpr (hα_mem n i).2]
  have hp_sum : ∀ n, ∑ b : κ → Bool, p n b = 1 := fun n ↦ by
    dsimp only [p]
    rw [← Fintype.prod_sum (fun (i : κ) (x : Bool) ↦ if x then α n i else 1 - α n i)]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  have hqR_avg : ∀ n i, ∑ b : κ → Bool, p n b * qR n b i = w i := fun n i ↦ by
    have hmpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let f (j : κ) (x : Bool) : ℝ :=
      (if x then α n j else 1 - α n j) *
        (if j = i then
          ((⌊((n : ℝ) + 1) * w i⌋ : ℝ) + if x then (1 : ℝ) else 0) / ((n : ℝ) + 1)
         else 1)
    have hprod : ∀ b : κ → Bool, p n b * qR n b i = ∏ j : κ, f j (b j) := fun b ↦ by
      have hf : ∀ j : κ, f j (b j) =
          (if b j then α n j else 1 - α n j) * (if j = i then qR n b i else 1) := fun j ↦ by
        by_cases hji : j = i
        · subst hji; by_cases hbj : b j <;> simp [f, qR, qCorner, hbj]
        · simp [f, hji]
      simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    simp_rw [hprod]
    rw [← Fintype.prod_sum f]
    have hj : ∀ j : κ, (∑ x : Bool, f j x) = if j = i then w i else 1 := fun j ↦ by
      rw [Fintype.sum_bool]
      by_cases hji : j = i
      · rw [hji]
        simp only [f, ↓reduceIte, Bool.false_eq_true, add_zero, α]
        field_simp [hmpos.ne']
        ring
      · simp [f, hji]
    simp only [hj, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hqR_norm : ∀ n b, ‖WithLp.toLp 2 (qR n b)‖ ≤
      ‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1) := fun n b ↦ by
    have hmpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have htri : ‖WithLp.toLp 2 (qR n b)‖ ≤
        ‖WithLp.toLp 2 w‖ + ‖WithLp.toLp 2 (qR n b - w)‖ := by
      have heq : WithLp.toLp 2 (qR n b) = WithLp.toLp 2 w + WithLp.toLp 2 (qR n b - w) := by
        ext i; simp
      calc ‖WithLp.toLp 2 (qR n b)‖
          = ‖WithLp.toLp 2 w + WithLp.toLp 2 (qR n b - w)‖ := by rw [heq]
        _ ≤ ‖WithLp.toLp 2 w‖ + ‖WithLp.toLp 2 (qR n b - w)‖ := norm_add_le _ _
    refine htri.trans (add_le_add le_rfl ?_)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hcoord : ∀ i : κ, ‖(qR n b - w) i‖ ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := fun i ↦ by
      have hdiff : (qR n b - w) i = ((if b i then (1 : ℝ) else 0) - α n i) / ((n : ℝ) + 1) := by
        by_cases hbi : b i <;>
          simp only [Pi.sub_apply, qR, qCorner, α, hbi, ↓reduceIte, Bool.false_eq_true] <;>
          push_cast <;> field_simp [hmpos.ne'] <;> ring
      rw [hdiff, Real.norm_eq_abs, sq_abs]
      simp_rw [div_pow, one_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have habs : |(if b i then (1 : ℝ) else 0) - α n i| ≤ 1 := by
        by_cases hb : b i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] <;>
          exact abs_le.mpr ⟨by linarith [(hα_mem n i).1, (hα_mem n i).2],
            by linarith [(hα_mem n i).1, (hα_mem n i).2]⟩
      have hsq1 : |(if b i then (1 : ℝ) else 0) - α n i| ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith [sq_abs ((if b i then (1 : ℝ) else 0) - α n i)]
    have hsq : Real.sqrt (Fintype.card κ : ℝ) ^ 2 = (Fintype.card κ : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    calc ∑ i : κ, ‖(qR n b - w) i‖ ^ 2
        ≤ ∑ _i : κ, (1 / ((n : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (Fintype.card κ : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
      _ = Real.sqrt (Fintype.card κ : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2 := by rw [hsq]
      _ = (Real.sqrt (Fintype.card κ : ℝ) / ((n : ℝ) + 1)) ^ 2 := (div_pow _ _ 2).symm
  have hpt : ∀ n ω, Real.exp (dotProduct w (η ω)) ≤
      ∑ b : κ → Bool, p n b * Real.exp (dotProduct (qR n b) (η ω)) := fun n ω ↦ by
    have hdot : dotProduct w (η ω) = ∑ b : κ → Bool, p n b * dotProduct (qR n b) (η ω) := by
      calc dotProduct w (η ω)
          = ∑ i : κ, (∑ b : κ → Bool, p n b * qR n b i) * η ω i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hqR_avg n i]
        _ = ∑ i : κ, ∑ b : κ → Bool, p n b * (qR n b i * η ω i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by ring
        _ = ∑ b : κ → Bool, ∑ i : κ, p n b * (qR n b i * η ω i) := Finset.sum_comm
        _ = ∑ b : κ → Bool, p n b * dotProduct (qR n b) (η ω) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.mul_sum]; rfl
    rw [hdot]
    simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := Finset.univ) (w := p n) (p := fun b ↦ dotProduct (qR n b) (η ω))
      (fun b _ ↦ hp_nonneg n b) (hp_sum n) (fun _ _ ↦ Set.mem_univ _)
  have hint_w : Integrable (fun ω ↦ Real.exp (dotProduct w (η ω))) (condExpKernel μ m ω') := by
    have hsum_int : Integrable (fun ω ↦
        ∑ b : κ → Bool, p 0 b * Real.exp (dotProduct (qR 0 b) (η ω)))
        (condExpKernel μ m ω') :=
      integrable_finsetSum Finset.univ fun b _ ↦ (hω' (qCorner 0 b)).1.const_mul (p 0 b)
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (dotProduct w (η ω)))
        (condExpKernel μ m ω') := by
      refine Measurable.aestronglyMeasurable (Real.measurable_exp.comp ?_)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp hη)
    refine hsum_int.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt 0 ω
  refine ⟨hint_w, ?_⟩
  have hstep : ∀ n : ℕ,
      ∫ ω, Real.exp (dotProduct w (η ω)) ∂(condExpKernel μ m ω') ≤
        Real.exp ((c : ℝ) *
          (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 / 2) := by
    intro n
    have hsum_int : Integrable (fun ω ↦
        ∑ b : κ → Bool, p n b * Real.exp (dotProduct (qR n b) (η ω)))
        (condExpKernel μ m ω') :=
      integrable_finsetSum Finset.univ fun b _ ↦ (hω' (qCorner n b)).1.const_mul (p n b)
    calc ∫ ω, Real.exp (dotProduct w (η ω)) ∂(condExpKernel μ m ω')
        ≤ ∫ ω, ∑ b : κ → Bool, p n b * Real.exp (dotProduct (qR n b) (η ω))
            ∂(condExpKernel μ m ω') :=
          integral_mono hint_w hsum_int (hpt n)
      _ = ∑ b : κ → Bool, p n b *
            ∫ ω, Real.exp (dotProduct (qR n b) (η ω)) ∂(condExpKernel μ m ω') := by
          rw [integral_finsetSum Finset.univ fun b _ ↦ (hω' (qCorner n b)).1.const_mul (p n b)]
          refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _
      _ ≤ ∑ b : κ → Bool, p n b * Real.exp ((c : ℝ) *
            (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 / 2) := by
          refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nonneg n b)
          refine (hω' (qCorner n b)).2.trans (Real.exp_le_exp.mpr ?_)
          have hsq : ‖WithLp.toLp 2 (qR n b)‖ ^ 2 ≤
              (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hqR_norm n b) 2
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq c.coe_nonneg) (by norm_num)
      _ = Real.exp ((c : ℝ) *
            (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 / 2) := by
          rw [← Finset.sum_mul, hp_sum n, one_mul]
  have htend : Tendsto (fun n : ℕ ↦ Real.exp ((c : ℝ) *
        (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 / 2))
      atTop (𝓝 (Real.exp ((c : ℝ) * ‖WithLp.toLp 2 w‖ ^ 2 / 2))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrad : Tendsto (fun n : ℕ ↦
        ‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1))
        atTop (𝓝 ‖WithLp.toLp 2 w‖) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    have harg : Tendsto (fun n : ℕ ↦ Real.sqrt (Fintype.card κ) * 0 + (c : ℝ) *
        (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 / 2)
        atTop (𝓝 ((c : ℝ) * ‖WithLp.toLp 2 w‖ ^ 2 / 2)) := by
      simpa only [mul_zero, zero_add] using ((tendsto_const_nhds.mul (hrad.pow 2)).div_const 2)
    have harg' : Tendsto (fun n : ℕ ↦ (c : ℝ) *
        (‖WithLp.toLp 2 w‖ + Real.sqrt (Fintype.card κ) / ((n : ℝ) + 1)) ^ 2 / 2)
        atTop (𝓝 ((c : ℝ) * ‖WithLp.toLp 2 w‖ ^ 2 / 2)) := by
      simpa only [mul_zero, zero_add] using harg
    exact Real.continuous_exp.continuousAt.tendsto.comp harg'
  exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- If a vector-valued random variable `η` has conditional sub-Gaussian parameter `c` in every
unit direction `v ∈ ℝ^κ` with respect to `m ≤ mΩ`, then for `μ`-almost every `ω'`, `exp (w ⬝ᵥ η)`
is `condExpKernel μ m ω'`-integrable with MGF at most `exp (c * ‖w‖₂² / 2)` simultaneously for all
`w : κ → ℝ`. -/
theorem ae_forall_mgf_dotProduct_le {Ω κ : Type*} [Fintype κ]
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {η : Ω → κ → ℝ} (hη : Measurable[mΩ] η) {c : ℝ≥0}
    (h : ∀ v : κ → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
      HasCondSubgaussianMGF m hm (fun ω ↦ dotProduct v (η ω)) c μ) :
    ∀ᵐ ω' ∂μ, ∀ w : κ → ℝ,
      Integrable (fun ω ↦ Real.exp (dotProduct w (η ω))) (condExpKernel μ m ω') ∧
        ∫ ω, Real.exp (dotProduct w (η ω)) ∂(condExpKernel μ m ω') ≤
          Real.exp ((c : ℝ) * ‖WithLp.toLp 2 w‖ ^ 2 / 2) :=
  ae_of_ae_trim hm (ae_trim_forall_mgf_dotProduct_le hm hη h)

/-! ### 2. Repaired Conditional Vector Freedman's Inequality -/

/-- If a vector-valued random variable `η` is conditionally `0`-sub-Gaussian along every unit
direction given `m ≤ mΩ`, then `η = 0` almost surely under `μ`. -/
lemma ae_eq_zero_of_hasCondSubgaussianMGF_zero {Ω κ : Type*} [Fintype κ]
    {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {η : Ω → κ → ℝ}
    (h : ∀ v : κ → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
      HasCondSubgaussianMGF m hm (fun ω ↦ dotProduct v (η ω)) 0 μ) :
    η =ᵐ[μ] 0 := by
  classical
  have hcoord : ∀ j : κ, ∀ᵐ ω ∂μ, η ω j = 0 := fun j ↦ by
    let v : κ → ℝ := Pi.single j 1
    have hv : ‖WithLp.toLp 2 v‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Pi.single_apply]
    have h0 := (h v hv).ae_eq_zero_of_hasSubgaussianMGF_zero'
    rw [condExpKernel_comp_trim hm] at h0
    filter_upwards [h0] with ω hω
    simpa [v, dotProduct, Pi.single_apply] using hω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  ext j; exact hω j

private lemma hasCondSubgaussianMGF_signed_dotProduct {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {d : ℕ}
    {η x : Ω → Fin d → ℝ} (hη : Measurable[mΩ] η) (hx : Measurable[m] x)
    {σ K : ℝ} (hK : 0 ≤ K) (hxK : ∀ ω, ‖WithLp.toLp 2 (x ω)‖ ≤ K)
    (hη_subg : ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
      HasCondSubgaussianMGF m hm (fun ω ↦ dotProduct v (η ω)) (Real.toNNReal (σ ^ 2)) μ)
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    HasCondSubgaussianMGF m hm (fun ω ↦ sgn * dotProduct (x ω) (η ω))
      (Real.toNNReal (σ ^ 2 * K ^ 2)) μ := by
  let Z : Ω → ℝ := fun ω ↦ sgn * dotProduct (x ω) (η ω)
  change HasCondSubgaussianMGF m hm Z (Real.toNNReal (σ ^ 2 * K ^ 2)) μ
  have hx_mΩ : Measurable[mΩ] x := hx.mono hm le_rfl
  have hZ_meas : Measurable[mΩ] Z :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp hx_mΩ).mul ((measurable_pi_apply j).comp hη))
  refine ⟨?_, ?_⟩
  · intro s
    rw [condExpKernel_comp_trim hm]
    by_cases hd : d = 0
    · subst hd
      have hZ0 : ∀ ω, Z ω = 0 := fun ω ↦ by simp [Z, dotProduct]
      simp_rw [hZ0, mul_zero, Real.exp_zero]
      exact integrable_const 1
    · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      let C : ℝ := |s * sgn| * K * (d : ℝ)
      have hC_nonneg : 0 ≤ C := by positivity
      have hbound : ∀ ω, Real.exp (s * Z ω) ≤
          ∑ j : Fin d, (1 / (d : ℝ)) *
            (Real.exp (C * η ω j) + Real.exp (-C * η ω j)) := fun ω ↦ by
        have hcs : |dotProduct (x ω) (η ω)| ≤ K * ∑ j : Fin d, |η ω j| := by
          rw [← inner_toLp_two_eq]
          refine (abs_real_inner_le_norm (WithLp.toLp 2 (x ω)) (WithLp.toLp 2 (η ω))).trans ?_
          exact mul_le_mul (hxK ω) (norm_toLp_two_le_sum_abs (η ω)) (norm_nonneg _) hK
        have hlin : s * Z ω ≤ ∑ j : Fin d, (1 / (d : ℝ)) * (C * |η ω j|) := by
          have h1 : s * Z ω ≤ |s * sgn| * |dotProduct (x ω) (η ω)| := by
            calc s * Z ω = (s * sgn) * dotProduct (x ω) (η ω) := by simp only [Z]; ring
              _ ≤ |(s * sgn) * dotProduct (x ω) (η ω)| := le_abs_self _
              _ = |s * sgn| * |dotProduct (x ω) (η ω)| := abs_mul _ _
          refine h1.trans ((mul_le_mul_of_nonneg_left hcs (abs_nonneg _)).trans_eq ?_)
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; dsimp [C]; field_simp [hdpos.ne']
        have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
          (w := fun _ : Fin d ↦ (1 / (d : ℝ))) (p := fun j ↦ C * |η ω j|)
          (fun _ _ ↦ by positivity) (by simp [hdpos.ne']) (fun _ _ ↦ Set.mem_univ _)
        refine (Real.exp_le_exp.mpr hlin).trans (hconv.trans ?_)
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total 0 (η ω j) with hj | hj
        · rw [abs_of_nonneg hj]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_nonpos hj, mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
      have hint_j : ∀ j : Fin d, ∀ t : ℝ,
          Integrable (fun ω ↦ Real.exp (t * η ω j)) μ := fun j t ↦ by
        let v : Fin d → ℝ := Pi.single j 1
        have hv : ‖WithLp.toLp 2 v‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [v, Pi.single_apply]
        have hsub := (hη_subg v hv).integrable_exp_mul t
        simpa [v, dotProduct, Pi.single_apply] using hsub
      have hsum_int : Integrable (fun ω ↦ ∑ j : Fin d, (1 / (d : ℝ)) *
          (Real.exp (C * η ω j) + Real.exp (-C * η ω j))) μ :=
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hint_j j C).add (hint_j j (-C))).const_mul (1 / (d : ℝ))
      refine hsum_int.mono'
        (Real.measurable_exp.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hbound ω
  · filter_upwards [ae_trim_condExpKernel_eq_of_measurable hm hx,
      ae_trim_forall_mgf_dotProduct_le hm hη hη_subg] with ω' hx_eq hmgf s
    let w : Fin d → ℝ := (s * sgn) • x ω'
    have hdot_ae : (fun ω ↦ Real.exp (s * Z ω)) =ᵐ[condExpKernel μ m ω']
        fun ω ↦ Real.exp (dotProduct w (η ω)) := by
      filter_upwards [hx_eq] with ω hω
      congr 1
      simp only [Z, w, smul_dotProduct, ← hω]
      ring
    rw [mgf, integral_congr_ae hdot_ae]
    refine (hmgf w).2.trans (Real.exp_le_exp.mpr ?_)
    have hnorm : ‖WithLp.toLp 2 w‖ ^ 2 ≤ K ^ 2 * s ^ 2 := by
      have hlp : WithLp.toLp 2 w = (s * sgn) • WithLp.toLp 2 (x ω') := rfl
      rw [hlp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, hsgn, mul_one]
      have hxsq : ‖WithLp.toLp 2 (x ω')‖ ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hxK ω') 2
      nlinarith [sq_nonneg s]
    have hnn : (Real.toNNReal (σ ^ 2) : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    have hnn2 : (Real.toNNReal (σ ^ 2 * K ^ 2) : ℝ) = σ ^ 2 * K ^ 2 :=
      Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (sq_nonneg K))
    rw [hnn, hnn2]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 ≤ σ ^ 2 * (K ^ 2 * s ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm (sq_nonneg σ)
      _ = σ ^ 2 * K ^ 2 * s ^ 2 := by ring

/-- Conditional vector Freedman's inequality (`lem:freedman` repaired): if `x_t` is `ℱ_{t-1}`-
measurable with `‖x_t‖₂ ≤ K` almost surely and `η_t` is conditionally `σ^2`-sub-Gaussian along
every unit direction given `ℱ_{t-1}`, then `|∑_{t=1}^T ⟨x_t, η_t⟩| ≤ σ K √(2 T log(2 / δ))`
holds with probability at least `1 - δ`. -/
theorem freedman_cond_subgaussian_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d T : ℕ} (hT : 1 ≤ T) (ℱ : Filtration ℕ mΩ)
    {η x : ℕ → Ω → Fin d → ℝ}
    (hη_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ t] (η t))
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ (t - 1)] (x t))
    {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hη_subg : ∀ t ∈ Finset.Icc 1 T, ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
      HasCondSubgaussianMGF (ℱ (t - 1)) (ℱ.le (t - 1))
        (fun ω ↦ dotProduct v (η t ω)) (Real.toNNReal (σ ^ 2)) μ)
    (hx_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (x t ω)‖ ≤ K)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | |∑ t ∈ Finset.Icc 1 T, dotProduct (x t ω) (η t ω)| ≤
      σ * K * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))} := by
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, dotProduct (x t ω) (η t ω)
  have hS_meas : Measurable[mΩ] S := by
    refine Finset.measurable_sum (Finset.Icc 1 T) fun t ht ↦ ?_
    have hη_mΩ := (hη_meas t ht).mono (ℱ.le t) le_rfl
    have hx_mΩ := (hx_meas t ht).mono (ℱ.le (t - 1)) le_rfl
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp hx_mΩ).mul ((measurable_pi_apply j).comp hη_mΩ)
  let ε : ℝ := σ * K * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ.1).mpr (by linarith [hδ.2]))
  have hε_nonneg : 0 ≤ ε := mul_nonneg (mul_nonneg hσ hK) (Real.sqrt_nonneg _)
  let x' : ℕ → Ω → Fin d → ℝ := fun t ω ↦
    if ‖WithLp.toLp 2 (x t ω)‖ ≤ K then x t ω else 0
  have hx'_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[ℱ (t - 1)] (x' t) := fun t ht ↦ by
    have hnorm : Measurable[ℱ (t - 1)] (fun ω ↦ ‖WithLp.toLp 2 (x t ω)‖) :=
      (continuous_norm.comp (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp
        (hx_meas t ht)
    exact Measurable.ite (hnorm measurableSet_Iic) (hx_meas t ht) measurable_const
  have hx'_bdd : ∀ t ω, ‖WithLp.toLp 2 (x' t ω)‖ ≤ K := fun t ω ↦ by
    dsimp [x']; split_ifs with h
    · exact h
    · simp [hK]
  have hx'_ae : ∀ t ∈ Finset.Icc 1 T, x' t =ᵐ[μ] x t := fun t ht ↦ by
    filter_upwards [hx_bdd t ht] with ω hω
    simp [x', hω]
  let S' : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T, dotProduct (x' t ω) (η t ω)
  have hS'_ae : S' =ᵐ[μ] S := by
    have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 T, x' t ω = x t ω :=
      (ae_ball_iff (Finset.Icc 1 T).countable_toSet).mpr hx'_ae
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun t ht ↦ by rw [hω t ht]
  by_cases hzero : σ = 0 ∨ K = 0
  · have hS0 : S =ᵐ[μ] 0 := by
      rcases hzero with rfl | rfl
      · have hη0 : ∀ t ∈ Finset.Icc 1 T, η t =ᵐ[μ] 0 := fun t ht ↦ by
          have h0 : ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ = 1 →
              HasCondSubgaussianMGF (ℱ (t - 1)) (ℱ.le (t - 1))
                (fun ω ↦ dotProduct v (η t ω)) 0 μ := fun v hv ↦ by
            simpa using hη_subg t ht v hv
          exact ae_eq_zero_of_hasCondSubgaussianMGF_zero (ℱ.le (t - 1)) h0
        have hall : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.Icc 1 T, η t ω = 0 :=
          (ae_ball_iff (Finset.Icc 1 T).countable_toSet).mpr hη0
        filter_upwards [hall] with ω hω
        exact Finset.sum_eq_zero fun t ht ↦ by simp [hω t ht]
      · filter_upwards [hS'_ae] with ω hω
        rw [← hω]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hx0 : ‖WithLp.toLp 2 (x' t ω)‖ = 0 := le_antisymm (hx'_bdd t ω) (norm_nonneg _)
        have hxeq : x' t ω = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hx0)
        simp [hxeq]
    have hset : μ.real {ω | |S ω| ≤ ε} = 1 := by
      have huniv : μ.real {ω | |S ω| ≤ ε} = μ.real (Set.univ : Set Ω) :=
        measureReal_congr (hS0.mono fun ω hω ↦ by simp [hω, hε_nonneg])
      rw [huniv, probReal_univ]
    change 1 - δ ≤ μ.real {ω | |S ω| ≤ ε}
    linarith [hδ.1]
  push Not at hzero
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ hzero.1.symm
  have hK_pos : 0 < K := lt_of_le_of_ne hK hzero.2.symm
  have hS'_tail : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      μ.real {ω | ε ≤ sgn * S' ω} ≤ δ / 2 := fun sgn hsgn ↦ by
    let Y : ℕ → Ω → ℝ := fun t ω ↦
      if t ∈ Finset.Icc 1 T then sgn * dotProduct (x' t ω) (η t ω) else 0
    have hY_adapted : StronglyAdapted ℱ Y := fun t ↦ by
      by_cases ht : t ∈ Finset.Icc 1 T
      · simp only [Y, ht, ↓reduceIte]
        have hx_t : Measurable[ℱ t] (x' t) := (hx'_meas t ht).mono (ℱ.mono (Nat.sub_le t 1)) le_rfl
        refine (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp hx_t).mul
            ((measurable_pi_apply j).comp (hη_meas t ht)))).stronglyMeasurable
      · simp only [Y, ht, ↓reduceIte]; exact stronglyMeasurable_const
    have hY0 : HasSubgaussianMGF (Y 0) 0 μ := by
      have h0 : Y 0 = fun _ ↦ 0 := by ext ω; simp [Y]
      rw [h0]; exact HasSubgaussianMGF.fun_zero
    let c : ℝ≥0 := Real.toNNReal (σ ^ 2 * K ^ 2)
    let cY : ℕ → ℝ≥0 := fun k ↦ if k = 0 then 0 else c
    have hY_subg : ∀ i < (T + 1) - 1,
        HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (cY (i + 1)) μ := fun i hi ↦ by
      have hiT : i + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hY_eq : Y (i + 1) = fun ω ↦ sgn * dotProduct (x' (i + 1) ω) (η (i + 1) ω) := by
        ext ω; simp only [Y, hiT, ↓reduceIte]
      have hcY_eq : cY (i + 1) = c := by simp [cY]
      rw [hY_eq, hcY_eq]
      exact hasCondSubgaussianMGF_signed_dotProduct (ℱ.le i)
        ((hη_meas (i + 1) hiT).mono (ℱ.le (i + 1)) le_rfl)
        (by simpa using hx'_meas (i + 1) hiT) hK (hx'_bdd (i + 1))
        (fun v hv ↦ by simpa using hη_subg (i + 1) hiT v hv) hsgn
    have hbound :=
      measure_sum_ge_le_of_hasCondSubgaussianMGF hY_adapted hY0 (T + 1) hY_subg hε_nonneg
    have hsum_eq : ∀ ω, ∑ i ∈ Finset.range (T + 1), Y i ω = sgn * S' ω := fun ω ↦ by
      rw [Finset.sum_range_succ']
      have hY0' : Y 0 ω = 0 := by simp [Y]
      rw [hY0', add_zero, Finset.mul_sum]
      calc ∑ x ∈ Finset.range T, Y (x + 1) ω
          = ∑ x ∈ Finset.range T, sgn * dotProduct (x' (x + 1) ω) (η (x + 1) ω) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have him : i + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by
              rw [Finset.mem_range] at hi; omega⟩
            simp only [Y, him, ↓reduceIte]
        _ = ∑ t ∈ Finset.Icc 1 T, sgn * dotProduct (x' t ω) (η t ω) := by
            refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ (fun _ _ ↦ rfl) ?_ (fun _ _ ↦ rfl)
            · intro i hi; rw [Finset.mem_range] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
            · intro t ht; exact Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1
    have hc_sum : ∑ i ∈ Finset.range (T + 1), (cY i : ℝ) = (T : ℝ) * (σ ^ 2 * K ^ 2) := by
      rw [Finset.sum_range_succ']
      have h0 : (cY 0 : ℝ) = 0 := by simp [cY]
      rw [h0, add_zero]
      have hcR : (c : ℝ) = σ ^ 2 * K ^ 2 := Real.coe_toNNReal _ (by positivity)
      simp [cY, hcR]
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hexp_eq : Real.exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range (T + 1), (cY i : ℝ))) = δ / 2 := by
      rw [hc_sum]
      have hεsq : ε ^ 2 = σ ^ 2 * K ^ 2 * (2 * (T : ℝ) * Real.log (2 / δ)) := by
        dsimp [ε]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      rw [hεsq]
      have hden : 2 * ((T : ℝ) * (σ ^ 2 * K ^ 2)) ≠ 0 := by positivity
      have harg : -(σ ^ 2 * K ^ 2 * (2 * (T : ℝ) * Real.log (2 / δ))) /
          (2 * ((T : ℝ) * (σ ^ 2 * K ^ 2))) = -Real.log (2 / δ) := by
        field_simp [hden]
      have hpos_div : 0 < (2 : ℝ) / δ := div_pos two_pos hδ.1
      rw [harg, Real.exp_neg, Real.exp_log hpos_div, inv_div]
    have hset_eq : {ω | ε ≤ ∑ i ∈ Finset.range (T + 1), Y i ω} = {ω | ε ≤ sgn * S' ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hsum_eq ω]
    simp only [NNReal.coe_sum] at hbound
    rw [hset_eq] at hbound
    exact hbound.trans_eq hexp_eq
  have hpos : μ.real {ω | ε ≤ S ω} ≤ δ / 2 := by
    have heq : μ.real {ω | ε ≤ S ω} = μ.real {ω | ε ≤ S' ω} :=
      measureReal_congr (hS'_ae.mono fun ω hω ↦ by simp [hω])
    rw [heq]
    simpa only [one_mul] using hS'_tail 1 (by norm_num)
  have hneg : μ.real {ω | ε ≤ -S ω} ≤ δ / 2 := by
    have heq : μ.real {ω | ε ≤ -S ω} = μ.real {ω | ε ≤ (-1) * S' ω} :=
      measureReal_congr (hS'_ae.mono fun ω hω ↦ by simp [hω])
    rw [heq]
    exact hS'_tail (-1) (by norm_num)
  have hsub : {ω | ε < |S ω|} ⊆ {ω | ε ≤ S ω} ∪ {ω | ε ≤ -S ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 (S ω) with hS0 | hS0
    · left; rw [abs_of_nonneg hS0] at hω; exact hω.le
    · right; rw [abs_of_nonpos hS0] at hω; exact hω.le
  have hcompl_meas : MeasurableSet {ω | |S ω| ≤ ε} :=
    (continuous_abs.measurable.comp hS_meas) measurableSet_Iic
  have hbad_le : μ.real {ω | ε < |S ω|} ≤ δ := by
    calc μ.real {ω | ε < |S ω|}
        ≤ μ.real ({ω | ε ≤ S ω} ∪ {ω | ε ≤ -S ω}) := measureReal_mono hsub
      _ ≤ μ.real {ω | ε ≤ S ω} + μ.real {ω | ε ≤ -S ω} := measureReal_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hpos hneg
      _ = δ := add_halves δ
  have hcompl_eq : {ω | ε < |S ω|} = {ω | |S ω| ≤ ε}ᶜ := by ext ω; simp [not_le]
  rw [hcompl_eq, measureReal_compl hcompl_meas, probReal_univ] at hbad_le
  change 1 - δ ≤ μ.real {ω | |S ω| ≤ ε}
  linarith

end Papers.arxiv_2510_16208
