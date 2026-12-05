module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Weak
   convergence of stochastic integrals", arXiv:2504.00733, https://arxiv.org/abs/2504.00733v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00733.Defs
public import Papers.arxiv_2504_00733.Tightness
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import PaperLib.Analysis.Bochner.CramerWold
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Denumerable
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2504_00733.DensityConvergence

/-!
# Weak Convergence of Multiparameter Donsker Random Walks to the Brownian Sheet (Theorem A.1)

Formalization of Appendix Section A (`Theorem A.1`, lines 640–699) from Xavier Bardina and
Salim Boukfal, *Weak convergence of stochastic integrals* (`arXiv:2504.00733`), proved under
standard Lean axioms:

1. **Partial-sum and boundary-remainder decomposition**: decomposing the continuous multiparameter
   Donsker random walk $\zeta_n(t) = \int_{[0, t]} \theta_n(u)\,du$ into the discrete partial sum
   $S_n(t) = n^{-d/2} \sum_{0 \le k < \lfloor n t \rfloor} Z_k$ plus the boundary-shell remainder
   $R_n(t)$, and showing $\mathbb{E}[R_n(t)^2] \to 0$ as $n \to \infty$
   (`donskerPartialSum`, `donskerRemainder`, `donskerWalk_eq_partialSum_add_remainder`,
   `donskerRemainder_integral_sq_tendsto_zero`).
2. **Continuous path realization on $C([0, T], \mathbb{R})$**: packaging $\zeta_n(\cdot, \omega)$
   as a measurable axis-vanishing element `donskerWalkContinuous` of $C([0, T], \mathbb{R})$
   (`donskerWalkContinuous`, `measurable_donskerWalkContinuous`,
   `vanishesOnAxes_extendBox_donskerWalkContinuous`).
3. **Functional weak convergence to the Brownian sheet (Theorem A.1)**: combining the 4th-moment
   estimate, Bickel–Wichura tightness on $C([0, T], \mathbb{R})$
   (`isTightMeasureSet_of_rectIncrement_moment_le`), $L^1$-negligibility of $R_n(t)$, the
   Cramér–Wold device, the weighted i.i.d. central limit theorem, and Prokhorov–Billingsley path
   convergence to prove $\zeta_n \xrightarrow{d} \tilde{W}$ in $C([0, T], \mathbb{R})$
   (`tendstoInDistribution_donskerWalk`).

## Main declarations

* `Papers.arxiv_2504_00733.donskerPartialSum`,
  `Papers.arxiv_2504_00733.donskerPartialSum_def`,
  `Papers.arxiv_2504_00733.donskerRemainder`,
  `Papers.arxiv_2504_00733.donskerRemainder_def`,
  `Papers.arxiv_2504_00733.donskerWalk_eq_partialSum_add_remainder`,
  `Papers.arxiv_2504_00733.donskerRemainder_integral_sq_tendsto_zero`.
* `Papers.arxiv_2504_00733.donskerWalkContinuous`,
  `Papers.arxiv_2504_00733.donskerWalkContinuous_apply`,
  `Papers.arxiv_2504_00733.measurable_donskerWalkContinuous`,
  `Papers.arxiv_2504_00733.vanishesOnAxes_extendBox_donskerWalkContinuous`.
* `Papers.arxiv_2504_00733.tendstoInDistribution_donskerWalk`.

## Source correspondence

* `weak_convergence_integrals.tex` (`arXiv:2504.00733`):
  * Equation (3) (line 142) & Appendix Section A (lines 650–679): `donskerPartialSum`,
    `donskerRemainder`, `donskerWalk_eq_partialSum_add_remainder`,
    `donskerRemainder_integral_sq_tendsto_zero`.
  * Appendix Section A, Theorem A.1 (lines 644–699): `donskerWalkContinuous`,
    `measurable_donskerWalkContinuous`, `vanishesOnAxes_extendBox_donskerWalkContinuous`,
    `tendstoInDistribution_donskerWalk`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_00733

local instance instCompactSpaceParamBoxDonsker {d : ℕ} (T : Fin d → ℝ) :
    CompactSpace (paramBox T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-! ### Auxiliary Analytic & Moment Helpers -/

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hf_ae : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2).mp hA0.symm
    have hB0 : B = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hf_ae] with x hx; simp [sq_eq_zero_iff.mp hx])
    rw [hB0, sq, zero_mul]
    exact mul_nonneg hA_nn (integral_nonneg fun _ ↦ sq_nonneg _)
  · have h0 : 0 ≤ ∫ x, (A * g x - B * f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (A * g x - B * f x) ^ 2) =
        fun x ↦ (A ^ 2 * g x ^ 2 - 2 * A * B * (f x * g x)) + B ^ 2 * f x ^ 2 := by
      ext x; ring
    rw [hexp, integral_add (f := fun x ↦ A ^ 2 * g x ^ 2 - 2 * A * B * (f x * g x))
        ((hg2.const_mul (A ^ 2)).sub (hfg.const_mul (2 * A * B))) (hf2.const_mul (B ^ 2)),
      integral_sub (f := fun x ↦ A ^ 2 * g x ^ 2) (hg2.const_mul (A ^ 2))
        (hfg.const_mul (2 * A * B)),
      integral_const_mul, integral_const_mul, integral_const_mul] at h0
    have hmul : 0 ≤ A * (A * C - B ^ 2) := by
      change 0 ≤ A ^ 2 * C - 2 * A * B * B + B ^ 2 * A at h0; linarith
    linarith [nonneg_of_mul_nonneg_right hmul hA_pos]

private lemma integrable_pow_four_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ f ω ^ 4) P := by
  have heq : (fun ω ↦ ‖f ω‖ ^ 4) = fun ω ↦ f ω ^ 4 := funext fun ω ↦ by
    rw [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  rw [← heq]; exact hf.integrable_norm_pow (by decide)

private lemma integrable_pow_three_of_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) :
    Integrable (fun ω ↦ f ω ^ 3) P := by
  refine ((integrable_const (1 : ℝ)).add hf4).mono' (hf_meas.pow_const 3).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  change |f ω ^ 3| ≤ 1 + f ω ^ 4; rw [abs_pow]
  rcases le_or_gt |f ω| 1 with hle | hgt
  · have h4 : 0 ≤ f ω ^ 4 := by
      have : f ω ^ 4 = (f ω ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    linarith [(pow_le_one₀ (abs_nonneg _) hle : |f ω| ^ 3 ≤ 1)]
  · have hle4 : |f ω| ^ 3 ≤ |f ω| ^ 4 := pow_le_pow_right₀ hgt.le (by decide)
    rw [Even.pow_abs (by decide : Even 4)] at hle4; linarith

private lemma memLp_finset_sum_mul {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {s : Finset ι} {c : ι → ℝ} {X : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hX : ∀ i ∈ s, MemLp (X i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, c i * X i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have hrew : (fun ω : Ω ↦ ∑ i ∈ insert a t, c i * X i ω) =
        fun ω ↦ c a * X a ω + ∑ i ∈ t, c i * X i ω := funext fun ω ↦ Finset.sum_insert ha
    rw [hrew]
    exact ((hX a (Finset.mem_insert_self a t)).const_mul _).add
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : (fun n : ℕ ↦ ∏ i ∈ insert a t, f i n) = fun n ↦ f a n * ∏ i ∈ t, f i n :=
      funext fun n ↦ Finset.prod_insert ha
    rw [h1, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    have h1 : (fun n : ℕ ↦ ∑ i ∈ insert a t, f i n) = fun n ↦ f a n + ∑ i ∈ t, f i n :=
      funext fun n ↦ Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_floor_mul_div_nat (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * x⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 x) := by
  have hinv : Tendsto (fun n : ℕ ↦ x - (n : ℝ)⁻¹) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos]
    calc (x - (n : ℝ)⁻¹) * (n : ℝ) = (n : ℝ) * x - 1 := by field_simp [hn_pos.ne']
      _ ≤ (⌊(n : ℝ) * x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one ((n : ℝ) * x)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, mul_comm x (n : ℝ)]
    exact Nat.floor_le (mul_nonneg hn_pos.le hx)

private lemma tendsto_integral_abs_of_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf2 : ∀ n, MemLp (f n) 2 P)
    (hlim : Tendsto (fun n ↦ ∫ ω, f n ω ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, |f n ω| ∂P) atTop (𝓝 0) := by
  have hsq_le (n : ℕ) : (∫ ω, |f n ω| ∂P) ^ 2 ≤ ∫ ω, f n ω ^ 2 ∂P := by
    have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ) ^ 2) P := by simp
    have hcs := sq_integral_mul_le (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ |f n ω|)
      h1 (by simpa [sq_abs] using (hf2 n).integrable_sq)
      (by simpa using ((hf2 n).integrable one_le_two).abs)
    simpa [sq_abs] using hcs
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  filter_upwards [hlim (ε ^ 2) (sq_pos_of_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hn
  by_contra hnot; push Not at hnot
  linarith [pow_le_pow_left₀ hε.le hnot 2, hsq_le n]

/-! ### 1. Partial-Sum and Boundary-Remainder Decomposition of `donskerWalk` -/

section DonskerDecomposition

variable {d : ℕ}

private theorem donskerWalk_def {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    donskerWalk T Z n t ω = ∫ u in Set.Icc (0 : Fin d → ℝ) t, donskerKernel T Z n u ω := rfl

/-- The discrete multiparameter Donsker partial sum
$S_n(t, \omega) = n^{-d/2} \sum_{k < \lfloor n t \rfloor} Z_k(\omega)$
(Appendix Section A of `arXiv:2504.00733`, indexed from $0$). -/
def donskerPartialSum {Ω : Type*} (_T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ) ^ (-(d : ℝ) / 2) *
    ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * t i⌋₊), Z k ω

/-- Definitional expansion of `donskerPartialSum`. -/
theorem donskerPartialSum_def {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    donskerPartialSum T Z n t ω =
      (n : ℝ) ^ (-(d : ℝ) / 2) *
        ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * t i⌋₊), Z k ω := rfl

/-- The boundary-shell remainder $R_n(t, \omega) = \zeta_n(t, \omega) - S_n(t, \omega)$
(Equation (3) and Appendix Section A of `arXiv:2504.00733`). -/
def donskerRemainder {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) : ℝ :=
  donskerWalk T Z n t ω - donskerPartialSum T Z n t ω

/-- Definitional expansion of `donskerRemainder`. -/
theorem donskerRemainder_def {Ω : Type*} (T : Fin d → ℝ) (Z : (Fin d → ℕ) → Ω → ℝ)
    (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    donskerRemainder T Z n t ω = donskerWalk T Z n t ω - donskerPartialSum T Z n t ω := rfl

/-- Decomposition $\zeta_n(t, \omega) = S_n(t, \omega) + R_n(t, \omega)$. -/
theorem donskerWalk_eq_partialSum_add_remainder {Ω : Type*} (T : Fin d → ℝ)
    (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (t : Fin d → ℝ) (ω : Ω) :
    donskerWalk T Z n t ω = donskerPartialSum T Z n t ω + donskerRemainder T Z n t ω := by
  rw [donskerRemainder_def, add_sub_cancel]

private def donskerCellWeight (n : ℕ) (t : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, max 0 (min ((n : ℝ) * t i) ((k i : ℝ) + 1) - (k i : ℝ))

private lemma donskerCellWeight_nonneg (n : ℕ) (t : Fin d → ℝ) (k : Fin d → ℕ) :
    0 ≤ donskerCellWeight n t k :=
  Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _

private lemma donskerCellWeight_le_one (n : ℕ) (t : Fin d → ℝ) (k : Fin d → ℕ) :
    donskerCellWeight n t k ≤ 1 := by
  unfold donskerCellWeight
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hi_nn : 0 ≤ max 0 (min ((n : ℝ) * t i) ((k i : ℝ) + 1) - (k i : ℝ)) := le_max_left 0 _
    have hi_le : max 0 (min ((n : ℝ) * t i) ((k i : ℝ) + 1) - (k i : ℝ)) ≤ 1 :=
      max_le zero_le_one (by linarith [min_le_right ((n : ℝ) * t i) ((k i : ℝ) + 1)])
    exact (mul_le_mul_of_nonneg_left ih hi_nn).trans (by linarith)

private lemma donskerCellWeight_eq_one_of_lt_floor {n : ℕ} {t : Fin d → ℝ}
    (ht : ∀ i : Fin d, 0 ≤ t i) {k : Fin d → ℕ}
    (hk : ∀ i : Fin d, k i < ⌊(n : ℝ) * t i⌋₊) :
    donskerCellWeight n t k = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hk_le : (k i : ℝ) + 1 ≤ (n : ℝ) * t i :=
    (by exact_mod_cast Nat.succ_le_of_lt (hk i) : (k i : ℝ) + 1 ≤ (⌊(n : ℝ) * t i⌋₊ : ℝ)).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (ht i)))
  rw [min_eq_right hk_le, add_sub_cancel_left, max_eq_right zero_le_one]

private lemma donskerCellWeight_eq_zero_of_floor_lt {n : ℕ} {t : Fin d → ℝ}
    {k : Fin d → ℕ} {i : Fin d} (hi : ⌊(n : ℝ) * t i⌋₊ < k i) :
    donskerCellWeight n t k = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hk_gt : (n : ℝ) * t i < (k i : ℝ) :=
    (Nat.lt_floor_add_one ((n : ℝ) * t i)).trans_le (by exact_mod_cast Nat.succ_le_of_lt hi)
  rw [min_eq_left (by linarith)]
  exact max_eq_left (sub_nonpos.mpr hk_gt.le)

private lemma memLp_indicator_Icc_boxMeasure {T t : Fin d → ℝ} :
    MemLp ((Set.Icc (0 : Fin d → ℝ) t).indicator (fun _ ↦ (1 : ℝ))) 2 (boxMeasure T) := by
  refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Icc) 1
    (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t <;> simp [hu]

private def scaledUnitCubeAux (n : ℕ) (k : Fin d → ℕ) : Set (Fin d → ℝ) :=
  {u | (n : ℝ) • u ∈ unitCube k}

private lemma measurableSet_scaledUnitCubeAux (n : ℕ) (k : Fin d → ℕ) :
    MeasurableSet (scaledUnitCubeAux n k) := by
  have hcont : Continuous fun u : Fin d → ℝ ↦ (n : ℝ) • u := by fun_prop
  exact hcont.measurable (measurableSet_unitCube k)

private lemma mul_indicator_unitCube_smul (n : ℕ) (k : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) :
    (fun u ↦ f u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) =
      (scaledUnitCubeAux n k).indicator f := by
  ext u
  by_cases hu : u ∈ scaledUnitCubeAux n k
  · have hnu : (n : ℝ) • u ∈ unitCube k := hu; simp [hu, hnu]
  · have hnu : (n : ℝ) • u ∉ unitCube k := hu; simp [hu, hnu]

private lemma donskerKernel_integral_eq_sum_aux {Ω : Type*} (T : Fin d → ℝ)
    (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) {g : (Fin d → ℝ) → ℝ}
    (hg : MemLp g 2 (boxMeasure T)) (ω : Ω) :
    (∫ u in paramBox T, g u * donskerKernel T Z n u ω) =
      ∑ k ∈ boxIndexSet n T,
        ((n : ℝ) ^ ((d : ℝ) / 2) *
          ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) *
        Z k ω := by
  have hint_ind (k : Fin d → ℕ) :
      Integrable (fun u ↦ g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u))
        (boxMeasure T) := by
    rw [mul_indicator_unitCube_smul]
    exact (hg.integrable one_le_two).indicator (measurableSet_scaledUnitCubeAux n k)
  rw [← boxMeasure_def]
  have hrew : (fun u ↦ g u * donskerKernel T Z n u ω) =
      fun u ↦ ∑ k ∈ boxIndexSet n T,
        ((n : ℝ) ^ ((d : ℝ) / 2) * Z k ω) *
          (g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) := by
    ext u; rw [donskerKernel_def, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, integral_finsetSum (boxIndexSet n T)
    (f := fun k u ↦ ((n : ℝ) ^ ((d : ℝ) / 2) * Z k ω) *
      (g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)))
    fun k _ ↦ (hint_ind k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]; ring

private lemma sum_donskerCellIntegral_sq_le_aux (T : Fin d → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (boxMeasure T)) :
    ∑ k ∈ boxIndexSet n T,
      ((n : ℝ) ^ ((d : ℝ) / 2) *
        ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) ^ 2 ≤
      ∫ u in paramBox T, g u ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_sq : Integrable (fun u ↦ g u ^ 2) (boxMeasure T) := hg.integrable_sq
  have hint_term (k : Fin d → ℕ) :
      Integrable (fun u ↦ (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2)
        (boxMeasure T) := by
    have heq : (fun u ↦ (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2) =
        (scaledUnitCubeAux n k).indicator (fun u ↦ g u ^ 2) := by
      ext u; rw [mul_comm]; exact congr_fun (mul_indicator_unitCube_smul n k (fun u ↦ g u ^ 2)) u
    rw [heq]; exact hint_sq.indicator (measurableSet_scaledUnitCubeAux n k)
  have hcell_le (k : Fin d → ℕ) :
      ((n : ℝ) ^ ((d : ℝ) / 2) *
        ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) ^ 2 ≤
        ∫ u in paramBox T,
          (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 := by
    rw [← boxMeasure_def]
    let E : Set (Fin d → ℝ) := scaledUnitCubeAux n k
    have hE : MeasurableSet E := measurableSet_scaledUnitCubeAux n k
    have h1_sq : (fun u : Fin d → ℝ ↦ (E.indicator (fun _ ↦ (1 : ℝ)) u) ^ 2) =
        E.indicator (fun _ ↦ (1 : ℝ)) := by ext u; by_cases hu : u ∈ E <;> simp [hu]
    have hcs := sq_integral_mul_le (μ := boxMeasure T)
      (f := E.indicator (fun _ ↦ (1 : ℝ))) (g := E.indicator g)
      (by rw [h1_sq]; exact (integrable_const (1 : ℝ)).indicator hE)
      (by
        have heq : (fun u : Fin d → ℝ ↦ (E.indicator g u) ^ 2) =
            E.indicator (fun u ↦ g u ^ 2) := by ext u; by_cases hu : u ∈ E <;> simp [hu]
        rw [heq]; exact hint_sq.indicator hE)
      (by
        have heq : (fun u : Fin d → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) u * E.indicator g u) =
            E.indicator g := by ext u; by_cases hu : u ∈ E <;> simp [hu]
        rw [heq]; exact (hg.integrable one_le_two).indicator hE)
    have h1_eval : (∫ u, (E.indicator (fun _ ↦ (1 : ℝ)) u) ^ 2 ∂boxMeasure T) =
        (boxMeasure T).real E := by
      rw [h1_sq, integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    have h2_eval : (∫ u, (E.indicator g u) ^ 2 ∂boxMeasure T) =
        ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T := by
      congr 1; ext u; by_cases hu : u ∈ E
      · have hnu : (n : ℝ) • u ∈ unitCube k := hu; simp [hu, hnu]
      · have hnu : (n : ℝ) • u ∉ unitCube k := hu; simp [hu, hnu]
    have h12_eval : (∫ u, E.indicator (fun _ ↦ (1 : ℝ)) u * E.indicator g u ∂boxMeasure T) =
        ∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) ∂boxMeasure T := by
      rw [mul_indicator_unitCube_smul]; congr 1; ext u; by_cases hu : u ∈ E <;> simp [E, hu]
    rw [h1_eval, h2_eval, h12_eval] at hcs
    have hpow_n : ((n : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (n : ℝ) ^ d := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg n),
        Nat.cast_ofNat, div_mul_cancel₀ (d : ℝ) two_ne_zero, Real.rpow_natCast]
    have hset_E :
        E = Set.univ.pi fun i : Fin d ↦ Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n) := by
      ext u; simp only [E, scaledUnitCubeAux, unitCube_def, Set.mem_ofPred_eq, Set.mem_univ_pi,
        Set.mem_Ico, Pi.smul_apply, smul_eq_mul, div_le_iff₀' hn_pos, lt_div_iff₀' hn_pos]
    have hvol_E : volume E = ENNReal.ofReal (((n : ℝ)⁻¹) ^ d) := by
      rw [hset_E]; change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi]
      have hcoord (i : Fin d) :
          volume (Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n)) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
        rw [Real.volume_Ico]; congr 1; field_simp [hn_pos.ne']; ring
      simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    have hE_le : (boxMeasure T).real E ≤ ((n : ℝ)⁻¹) ^ d := by
      have hle : boxMeasure T E ≤ ENNReal.ofReal (((n : ℝ)⁻¹) ^ d) := by
        rw [boxMeasure_def, ← hvol_E]; exact Measure.restrict_apply_le _ _
      exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hle).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hmeas_le : (n : ℝ) ^ d * (boxMeasure T).real E ≤ 1 := by
      have hcancel : (n : ℝ) ^ d * ((n : ℝ)⁻¹) ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hn_pos.ne', one_pow]
      exact (mul_le_mul_of_nonneg_left hE_le (pow_nonneg (Nat.cast_nonneg n) d)).trans_eq hcancel
    have hrhs_nn :
        0 ≤ ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T :=
      integral_nonneg fun _ ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
    calc ((n : ℝ) ^ ((d : ℝ) / 2) *
          ∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ))
            ((n : ℝ) • u) ∂boxMeasure T) ^ 2
        = (n : ℝ) ^ d *
            (∫ u, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ))
              ((n : ℝ) • u) ∂boxMeasure T) ^ 2 := by rw [mul_pow, hpow_n]
      _ ≤ (n : ℝ) ^ d * ((boxMeasure T).real E *
            ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 ∂boxMeasure T) :=
          mul_le_mul_of_nonneg_left hcs (pow_nonneg (Nat.cast_nonneg n) d)
      _ = ((n : ℝ) ^ d * (boxMeasure T).real E) *
            ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) *
              g u ^ 2 ∂boxMeasure T := by ring
      _ ≤ 1 *
            ∫ u, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) *
              g u ^ 2 ∂boxMeasure T := mul_le_mul_of_nonneg_right hmeas_le hrhs_nn
      _ = _ := one_mul _
  calc ∑ k ∈ boxIndexSet n T,
        ((n : ℝ) ^ ((d : ℝ) / 2) *
          ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) ^ 2
      ≤ ∑ k ∈ boxIndexSet n T,
          ∫ u in paramBox T, (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hcell_le k
    _ = ∫ u in paramBox T,
          ∑ k ∈ boxIndexSet n T,
            (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) * g u ^ 2 := by
        rw [← boxMeasure_def, integral_finsetSum _ fun k _ ↦ hint_term k]
    _ ≤ ∫ u in paramBox T, g u ^ 2 := by
        rw [← boxMeasure_def]
        refine integral_mono (integrable_finsetSum _ fun k _ ↦ hint_term k) hint_sq fun u ↦ ?_
        rw [← Finset.sum_mul]
        have hsum_ind :
            ∑ k ∈ boxIndexSet n T,
              (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u) ≤ 1 := by
          by_cases hex : ∃ k ∈ boxIndexSet n T, u ∈ scaledUnitCubeAux n k
          · obtain ⟨k₀, hk₀, huk₀⟩ := hex
            have hnu₀ : (n : ℝ) • u ∈ unitCube k₀ := huk₀
            rw [Finset.sum_eq_single k₀]
            · simp [hnu₀]
            · intro k _ hkne
              have hnot : (n : ℝ) • u ∉ unitCube k := by
                intro huk; apply hkne; ext i
                have h1 := huk₀ i (Set.mem_univ i); have h2 := huk i (Set.mem_univ i)
                exact le_antisymm
                  (Nat.lt_succ_iff.mp (by exact_mod_cast h2.1.trans_lt h1.2))
                  (Nat.lt_succ_iff.mp (by exact_mod_cast h1.1.trans_lt h2.2))
              simp [hnot]
            · intro hnot; exact absurd hk₀ hnot
          · push Not at hex
            rw [Finset.sum_eq_zero fun k hk ↦
              Set.indicator_of_notMem (show (n : ℝ) • u ∉ unitCube k from hex k hk) _]
            exact zero_le_one
        exact mul_le_of_le_one_left (sq_nonneg _) hsum_ind

private lemma donskerKernel_integral_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Fin d → ℝ}
    {Z : (Fin d → ℕ) → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hmom4 : MemLp (Z 0) 4 P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ g : (Fin d → ℝ) → ℝ, MemLp g 2 (boxMeasure T) →
      ∫ ω, |∫ u in paramBox T, g u * donskerKernel T Z n u ω| ^ 4 ∂P ≤
        C * (∫ u in paramBox T, g u ^ 2) ^ 2 := by
  let M₄ : ℝ := ∫ ω, Z 0 ω ^ 4 ∂P
  have hM₄_nn : 0 ≤ M₄ := integral_nonneg fun ω ↦ by
    have : Z 0 ω ^ 4 = (Z 0 ω ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  refine ⟨3 * M₄ + 1, by linarith, fun n hn g hg ↦ ?_⟩
  let S : Finset (Fin d → ℕ) := boxIndexSet n T
  let I (k : Fin d → ℕ) : ℝ :=
    (n : ℝ) ^ ((d : ℝ) / 2) *
      ∫ u in paramBox T, g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)
  let Y (k : Fin d → ℕ) (ω : Ω) : ℝ := I k * Z k ω
  let X : ℝ := ∫ u in paramBox T, g u ^ 2
  have hX_nn : 0 ≤ X := integral_nonneg fun _ ↦ sq_nonneg _
  have hZk_mem4 (k : Fin d → ℕ) : MemLp (Z k) 4 P := (hident k).memLp_iff.mpr hmom4
  have hZk_mem2 (k : Fin d → ℕ) : MemLp (Z k) 2 P := (hZk_mem4 k).mono_exponent (by norm_num)
  have hZk_pow4_eq (k : Fin d → ℕ) : ∫ ω, Z k ω ^ 4 ∂P = M₄ :=
    ((hident k).comp (u := fun x : ℝ ↦ x ^ 4) (by fun_prop)).integral_eq
  have hZk_sq_le : ∫ ω, Z 0 ω ^ 2 ∂P ≤ Real.sqrt M₄ := by
    have hpow4 : Integrable (fun ω ↦ (Z 0 ω ^ 2) ^ 2) P := by
      have heq : (fun ω ↦ (Z 0 ω ^ 2) ^ 2) = fun ω ↦ Z 0 ω ^ 4 := funext fun ω ↦ by ring
      rw [heq]; exact integrable_pow_four_of_memLp hmom4
    have hcs := sq_integral_mul_le (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ Z 0 ω ^ 2)
      (by simp) hpow4 (by simpa using (hZk_mem2 0).integrable_sq)
    simp only [one_pow, integral_const, probReal_univ, smul_eq_mul, one_mul, ← pow_mul] at hcs
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  have hY_meas (k : Fin d → ℕ) : Measurable (Y k) := measurable_const.mul (hZ_meas k)
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun k x ↦ I k * x) fun _ ↦ measurable_const.mul measurable_id
  have hY_mem4 (k : Fin d → ℕ) : MemLp (Y k) 4 P := (hZk_mem4 k).const_mul (I k)
  have hY_mean (k : Fin d → ℕ) : ∫ ω, Y k ω ∂P = 0 := by
    dsimp only [Y]; rw [integral_const_mul, (hident k).integral_eq, hmean, mul_zero]
  have hY_sq_le (k : Fin d → ℕ) : ∫ ω, Y k ω ^ 2 ∂P ≤ Real.sqrt M₄ * I k ^ 2 := by
    have hrew : (fun ω ↦ Y k ω ^ 2) = fun ω ↦ I k ^ 2 * Z k ω ^ 2 := funext fun ω ↦ by
      dsimp only [Y]; ring
    have heq0 : (∫ ω, Z k ω ^ 2 ∂P) = ∫ ω, Z 0 ω ^ 2 ∂P :=
      ((hident k).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq
    rw [hrew, integral_const_mul, heq0]
    exact (mul_le_mul_of_nonneg_left hZk_sq_le (sq_nonneg _)).trans_eq (mul_comm _ _)
  have hY_pow4 (k : Fin d → ℕ) : ∫ ω, Y k ω ^ 4 ∂P = M₄ * I k ^ 4 := by
    have hrew : (fun ω ↦ Y k ω ^ 4) = fun ω ↦ I k ^ 4 * Z k ω ^ 4 := funext fun ω ↦ by
      dsimp only [Y]; ring
    rw [hrew, integral_const_mul, hZk_pow4_eq k, mul_comm]
  have hind_sum {t : Finset (Fin d → ℕ)} {a : Fin d → ℕ} (ha : a ∉ t) :
      IndepFun (fun ω ↦ ∑ k ∈ t, Y k ω) (Y a) P := by
    have hind_exp : iIndepFun (fun k ω ↦ Real.exp (Y k ω)) P :=
      hY_indep.comp (fun _ x ↦ Real.exp x) fun _ ↦ Real.measurable_exp
    have hp := (hind_exp.indepFun_finsetProd_of_notMem
      (fun k ↦ Real.measurable_exp.comp (hY_meas k)) ha).comp
      Real.measurable_log Real.measurable_log
    have hlog1 : (Real.log ∘ ∏ k ∈ t, fun ω ↦ Real.exp (Y k ω)) = fun ω ↦ ∑ k ∈ t, Y k ω := by
      ext ω; simp only [Function.comp_apply, Finset.prod_apply]
      rw [Real.log_prod fun k _ ↦ (Real.exp_pos _).ne']; simp [Real.log_exp]
    have hlog2 : (Real.log ∘ fun ω ↦ Real.exp (Y a ω)) = Y a := by ext ω; simp [Real.log_exp]
    rwa [hlog1, hlog2] at hp
  have hsum_props : ∀ t : Finset (Fin d → ℕ),
      MemLp (fun ω ↦ ∑ k ∈ t, Y k ω) 4 P ∧
      (∫ ω, ∑ k ∈ t, Y k ω ∂P = 0) ∧
      (∫ ω, (∑ k ∈ t, Y k ω) ^ 2 ∂P ≤ Real.sqrt M₄ * ∑ k ∈ t, I k ^ 2) ∧
      (∫ ω, (∑ k ∈ t, Y k ω) ^ 4 ∂P ≤ 3 * M₄ * (∑ k ∈ t, I k ^ 2) ^ 2) := by
    intro t
    induction t using Finset.induction with
    | empty => simp [M₄]
    | @insert a t ha ih =>
      obtain ⟨hB_mem4, hB_mean, hB_sq, hB_pow4⟩ := ih
      let A : Ω → ℝ := Y a
      let B : Ω → ℝ := fun ω ↦ ∑ k ∈ t, Y k ω
      have hAB_ind : IndepFun B A P := hind_sum ha
      have hA_mem4 : MemLp A 4 P := hY_mem4 a
      have hA_mem2 : MemLp A 2 P := hA_mem4.mono_exponent (by norm_num)
      have hB_mem2 : MemLp B 2 P := hB_mem4.mono_exponent (by norm_num)
      have hA_int : Integrable A P := hA_mem4.integrable (by norm_num)
      have hB_int : Integrable B P := hB_mem4.integrable (by norm_num)
      have hA2_int : Integrable (fun ω ↦ A ω ^ 2) P := hA_mem2.integrable_sq
      have hB2_int : Integrable (fun ω ↦ B ω ^ 2) P := hB_mem2.integrable_sq
      have hA3_int : Integrable (fun ω ↦ A ω ^ 3) P :=
        integrable_pow_three_of_pow_four (hY_meas a) (integrable_pow_four_of_memLp hA_mem4)
      have hB3_int : Integrable (fun ω ↦ B ω ^ 3) P :=
        integrable_pow_three_of_pow_four (Finset.measurable_sum t fun k _ ↦ hY_meas k)
          (integrable_pow_four_of_memLp hB_mem4)
      have hsum_pt (ω : Ω) : (∑ k ∈ insert a t, Y k ω) = A ω + B ω := Finset.sum_insert ha
      simp_rw [hsum_pt]
      rw [Finset.sum_insert ha]
      refine ⟨hA_mem4.add hB_mem4, ?_, ?_, ?_⟩
      · rw [integral_add hA_int hB_int, hY_mean a, hB_mean, add_zero]
      · have hAB_int : Integrable (fun ω ↦ 2 * (A ω * B ω)) P :=
          (hA_mem2.integrable_mul hB_mem2).const_mul 2
        have hAB_zero : ∫ ω, A ω * B ω ∂P = 0 := by
          rw [hAB_ind.symm.integral_fun_mul_eq_mul_integral
            hA_int.aestronglyMeasurable hB_int.aestronglyMeasurable,
            hY_mean a, hB_mean, mul_zero]
        have hexp2 : (fun ω ↦ (A ω + B ω) ^ 2) =
            fun ω ↦ (A ω ^ 2 + 2 * (A ω * B ω)) + B ω ^ 2 := by ext ω; ring
        rw [hexp2,
          integral_add (f := fun ω ↦ A ω ^ 2 + 2 * (A ω * B ω)) (g := fun ω ↦ B ω ^ 2)
            (hA2_int.add hAB_int) hB2_int,
          integral_add (f := fun ω ↦ A ω ^ 2) (g := fun ω ↦ 2 * (A ω * B ω)) hA2_int hAB_int,
          integral_const_mul, hAB_zero, mul_zero, add_zero, mul_add]
        exact add_le_add (hY_sq_le a) hB_sq
      · have hA4_int : Integrable (fun ω ↦ A ω ^ 4) P := integrable_pow_four_of_memLp hA_mem4
        have hB4_int : Integrable (fun ω ↦ B ω ^ 4) P := integrable_pow_four_of_memLp hB_mem4
        have hA3B_ind : IndepFun (fun ω ↦ A ω ^ 3) B P :=
          hAB_ind.symm.comp (measurable_id.pow_const 3) measurable_id
        have hAB3_ind : IndepFun A (fun ω ↦ B ω ^ 3) P :=
          hAB_ind.symm.comp measurable_id (measurable_id.pow_const 3)
        have hA2B2_ind : IndepFun (fun ω ↦ A ω ^ 2) (fun ω ↦ B ω ^ 2) P :=
          hAB_ind.symm.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        have hA3B_int : Integrable (fun ω ↦ 4 * (A ω ^ 3 * B ω)) P :=
          (hA3B_ind.integrable_mul hA3_int hB_int).const_mul 4
        have hAB3_int : Integrable (fun ω ↦ 4 * (A ω * B ω ^ 3)) P :=
          (hAB3_ind.integrable_mul hA_int hB3_int).const_mul 4
        have hA2B2_int : Integrable (fun ω ↦ 6 * (A ω ^ 2 * B ω ^ 2)) P :=
          (hA2B2_ind.integrable_mul hA2_int hB2_int).const_mul 6
        have hA3B_zero : ∫ ω, A ω ^ 3 * B ω ∂P = 0 := by
          rw [hA3B_ind.integral_fun_mul_eq_mul_integral
            hA3_int.aestronglyMeasurable hB_int.aestronglyMeasurable, hB_mean, mul_zero]
        have hAB3_zero : ∫ ω, A ω * B ω ^ 3 ∂P = 0 := by
          rw [hAB3_ind.integral_fun_mul_eq_mul_integral
            hA_int.aestronglyMeasurable hB3_int.aestronglyMeasurable, hY_mean a, zero_mul]
        have hA2B2_eq : ∫ ω, A ω ^ 2 * B ω ^ 2 ∂P = (∫ ω, A ω ^ 2 ∂P) * ∫ ω, B ω ^ 2 ∂P :=
          hA2B2_ind.integral_fun_mul_eq_mul_integral
            hA2_int.aestronglyMeasurable hB2_int.aestronglyMeasurable
        have hexp4 : (fun ω ↦ (A ω + B ω) ^ 4) =
            fun ω ↦ (((A ω ^ 4 + 4 * (A ω ^ 3 * B ω)) + 6 * (A ω ^ 2 * B ω ^ 2)) +
              4 * (A ω * B ω ^ 3)) + B ω ^ 4 := by ext ω; ring
        rw [hexp4,
          integral_add
            (f := fun ω ↦ ((A ω ^ 4 + 4 * (A ω ^ 3 * B ω)) + 6 * (A ω ^ 2 * B ω ^ 2)) +
              4 * (A ω * B ω ^ 3))
            (g := fun ω ↦ B ω ^ 4)
            (((hA4_int.add hA3B_int).add hA2B2_int).add hAB3_int) hB4_int,
          integral_add
            (f := fun ω ↦ (A ω ^ 4 + 4 * (A ω ^ 3 * B ω)) + 6 * (A ω ^ 2 * B ω ^ 2))
            (g := fun ω ↦ 4 * (A ω * B ω ^ 3))
            ((hA4_int.add hA3B_int).add hA2B2_int) hAB3_int,
          integral_add (f := fun ω ↦ A ω ^ 4 + 4 * (A ω ^ 3 * B ω))
            (g := fun ω ↦ 6 * (A ω ^ 2 * B ω ^ 2)) (hA4_int.add hA3B_int) hA2B2_int,
          integral_add (f := fun ω ↦ A ω ^ 4) (g := fun ω ↦ 4 * (A ω ^ 3 * B ω))
            hA4_int hA3B_int,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hA3B_zero, hAB3_zero, hA2B2_eq, hY_pow4 a]
        have hcross :
            6 * ((∫ ω, A ω ^ 2 ∂P) * ∫ ω, B ω ^ 2 ∂P) ≤
              3 * M₄ * (2 * I a ^ 2 * ∑ k ∈ t, I k ^ 2) := by
          have hB2_nn : 0 ≤ ∫ ω, B ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
          calc 6 * ((∫ ω, A ω ^ 2 ∂P) * ∫ ω, B ω ^ 2 ∂P)
              ≤ 6 * ((Real.sqrt M₄ * I a ^ 2) * (Real.sqrt M₄ * ∑ k ∈ t, I k ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (hY_sq_le a) hB_sq hB2_nn (by positivity)) (by norm_num)
            _ = 3 * (Real.sqrt M₄ ^ 2) * (2 * I a ^ 2 * ∑ k ∈ t, I k ^ 2) := by ring
            _ = 3 * M₄ * (2 * I a ^ 2 * ∑ k ∈ t, I k ^ 2) := by rw [Real.sq_sqrt hM₄_nn]
        have hdiag1 : M₄ * I a ^ 4 ≤ 3 * M₄ * (I a ^ 2) ^ 2 := by nlinarith [sq_nonneg (I a ^ 2)]
        have h_alg :
            3 * M₄ * (I a ^ 2) ^ 2 + 3 * M₄ * (2 * I a ^ 2 * ∑ k ∈ t, I k ^ 2) +
              3 * M₄ * (∑ k ∈ t, I k ^ 2) ^ 2 =
            3 * M₄ * (I a ^ 2 + ∑ k ∈ t, I k ^ 2) ^ 2 := by ring
        linarith
  have hS_pow4 := (hsum_props S).2.2.2
  have hS_sq_le : ∑ k ∈ S, I k ^ 2 ≤ X := sum_donskerCellIntegral_sq_le_aux T hn hg
  have hrew_lhs :
      (fun ω ↦ |∫ u in paramBox T, g u * donskerKernel T Z n u ω| ^ 4) =
        fun ω ↦ (∑ k ∈ S, Y k ω) ^ 4 := by
    ext ω; rw [Even.pow_abs (by decide : Even 4), donskerKernel_integral_eq_sum_aux T Z n hg ω]
  rw [hrew_lhs]
  calc ∫ ω, (∑ k ∈ S, Y k ω) ^ 4 ∂P
      ≤ 3 * M₄ * (∑ k ∈ S, I k ^ 2) ^ 2 := hS_pow4
    _ ≤ 3 * M₄ * X ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hS_sq_le 2) (by positivity)
    _ ≤ (3 * M₄ + 1) * X ^ 2 := by nlinarith [sq_nonneg X]

private lemma donskerWalk_eq_sum_cellWeight {Ω : Type*} {T t : Fin d → ℝ}
    (ht : t ∈ paramBox T) (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    donskerWalk T Z n t ω =
      (n : ℝ) ^ (-(d : ℝ) / 2) *
        ∑ k ∈ boxIndexSet n T, donskerCellWeight n t k * Z k ω := by
  have hsub : Set.Icc (0 : Fin d → ℝ) t ⊆ paramBox T := fun u hu ↦
    ⟨hu.1, fun i ↦ (hu.2 i).trans ((mem_paramBox_iff.mp ht i).2)⟩
  have hwalk_eq :
      donskerWalk T Z n t ω =
        ∫ u in paramBox T,
          (Set.Icc (0 : Fin d → ℝ) t).indicator (fun _ ↦ (1 : ℝ)) u *
            donskerKernel T Z n u ω := by
    rw [donskerWalk_def, ← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun (measurableSet_paramBox T) fun u hu_box ↦ ?_
    by_cases hu : u ∈ Set.Icc (0 : Fin d → ℝ) t <;> simp [hu_box, hu]
  rw [hwalk_eq, donskerKernel_integral_eq_sum_aux T Z n memLp_indicator_Icc_boxMeasure ω,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc]; congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
      have hvol : (boxMeasure T).real (Set.Icc (0 : Fin 0 → ℝ) t) = 1 := by
        rw [Measure.real, boxMeasure_def, Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr hsub]
        have hpi : Set.Icc (0 : Fin 0 → ℝ) t = Set.univ.pi fun i : Fin 0 ↦ Set.Icc 0 (t i) := by
          ext u; simp
        rw [hpi]; change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) _).toReal = 1
        rw [Measure.pi_pi, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one]
      have hind :
          (fun u : Fin 0 → ℝ ↦
            (Set.Icc (0 : Fin 0 → ℝ) t).indicator (fun _ ↦ (1 : ℝ)) u *
              (unitCube (0 : Fin 0 → ℕ)).indicator (fun _ ↦ (1 : ℝ)) (((0 : ℕ) : ℝ) • u)) =
            (Set.Icc (0 : Fin 0 → ℝ) t).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u; by_cases hu : u ∈ Set.Icc (0 : Fin 0 → ℝ) t <;> simp [unitCube_def]
      rw [hind, ← boxMeasure_def, integral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, mul_one, hvol]
      simp [donskerCellWeight]
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      simp [Real.zero_rpow (by positivity : (d : ℝ) / 2 ≠ 0),
        Real.zero_rpow (by linarith : -(d : ℝ) / 2 ≠ 0)]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let S : Set (Fin d → ℝ) :=
      Set.univ.pi fun i : Fin d ↦
        Set.Icc 0 (t i) ∩ Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n)
    have hS_meas : MeasurableSet S :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.inter measurableSet_Ico
    have hS_sub : S ⊆ paramBox T := fun u hu ↦ mem_paramBox_iff.mpr fun i ↦
      ⟨(hu i (Set.mem_univ i)).1.1,
        (hu i (Set.mem_univ i)).1.2.trans ((mem_paramBox_iff.mp ht i).2)⟩
    have hind_eq :
        (fun u : Fin d → ℝ ↦
          (Set.Icc (0 : Fin d → ℝ) t).indicator (fun _ ↦ (1 : ℝ)) u *
            (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) =
          S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      have hmem_iff :
          u ∈ S ↔ u ∈ Set.Icc (0 : Fin d → ℝ) t ∧ (n : ℝ) • u ∈ unitCube k := by
        simp only [S, unitCube_def, Set.mem_univ_pi, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico,
          Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, div_le_iff₀' hn_pos,
          lt_div_iff₀' hn_pos, forall_and]
      by_cases hu : u ∈ S
      · obtain ⟨hu1, hu2⟩ := hmem_iff.mp hu; simp [hu, hu1, hu2]
      · have hnot : ¬ (u ∈ Set.Icc (0 : Fin d → ℝ) t ∧ (n : ℝ) • u ∈ unitCube k) :=
          fun h ↦ hu (hmem_iff.mpr h)
        by_cases hu1 : u ∈ Set.Icc (0 : Fin d → ℝ) t
        · have hu2 : (n : ℝ) • u ∉ unitCube k := fun h ↦ hnot ⟨hu1, h⟩; simp [hu, hu1, hu2]
        · simp [hu, hu1]
    have hvol_S :
        volume S =
          ENNReal.ofReal
            (∏ i : Fin d, max 0 (min (t i) (((k i : ℝ) + 1) / n) - (k i : ℝ) / n)) := by
      rw [show S = _ from rfl]; change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = _
      rw [Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ le_max_left 0 _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hki_nn : 0 ≤ (k i : ℝ) / n := by positivity
      by_cases hlt : t i < ((k i : ℝ) + 1) / n
      · have hset_i :
            Set.Icc 0 (t i) ∩ Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n) =
              Set.Icc ((k i : ℝ) / n) (t i) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
          exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩,
            fun h ↦ ⟨⟨hki_nn.trans h.1, h.2⟩, h.1, h.2.trans_lt hlt⟩⟩
        rw [hset_i, Real.volume_Icc, min_eq_left hlt.le]
        by_cases hge : (k i : ℝ) / n ≤ t i
        · rw [max_eq_right (sub_nonneg.mpr hge)]
        · push Not at hge
          rw [max_eq_left (sub_nonpos.mpr hge.le), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hge.le),
            ENNReal.ofReal_zero]
      · push Not at hlt
        have hset_i :
            Set.Icc 0 (t i) ∩ Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n) =
              Set.Ico ((k i : ℝ) / n) (((k i : ℝ) + 1) / n) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hki_nn.trans h.1, h.2.le.trans hlt⟩, h⟩⟩
        rw [hset_i, Real.volume_Ico, min_eq_right hlt, max_eq_right]
        have : (k i : ℝ) / n ≤ ((k i : ℝ) + 1) / n :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        linarith
    rw [hind_eq, ← boxMeasure_def, integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, boxMeasure_def, Measure.restrict_apply hS_meas,
      Set.inter_eq_left.mpr hS_sub, hvol_S,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ le_max_left 0 _)]
    have hprod_inv : ((n : ℝ)⁻¹) ^ d = ∏ _ : Fin d, (n : ℝ)⁻¹ := by simp
    have hscale :
        (∏ i : Fin d, max 0 (min (t i) (((k i : ℝ) + 1) / n) - (k i : ℝ) / n)) =
          ((n : ℝ)⁻¹) ^ d * donskerCellWeight n t k := by
      dsimp only [donskerCellWeight]; rw [hprod_inv, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_max_of_nonneg (0 : ℝ) _ (inv_nonneg.mpr hn_pos.le), mul_zero]; congr 1
      have hmin :
          min (t i) (((k i : ℝ) + 1) / n) * (n : ℝ) = min ((n : ℝ) * t i) ((k i : ℝ) + 1) := by
        rcases le_total (t i) (((k i : ℝ) + 1) / n) with hle | hle
        · rw [min_eq_left hle, min_eq_left ((le_div_iff₀' hn_pos).mp hle), mul_comm]
        · rw [min_eq_right hle, min_eq_right ((div_le_iff₀' hn_pos).mp hle),
            div_mul_cancel₀ _ hn_pos.ne']
      calc min (t i) (((k i : ℝ) + 1) / n) - (k i : ℝ) / n
          = (min (t i) (((k i : ℝ) + 1) / n) * (n : ℝ) - (k i : ℝ)) * (n : ℝ)⁻¹ := by
              field_simp [hn_pos.ne']
        _ = (n : ℝ)⁻¹ * (min ((n : ℝ) * t i) ((k i : ℝ) + 1) - (k i : ℝ)) := by
              rw [hmin, mul_comm]
    rw [hscale, ← mul_assoc]; congr 1
    have hpow_inv : ((n : ℝ)⁻¹) ^ d = (n : ℝ) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast ((n : ℝ)⁻¹) d, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    rw [hpow_inv, ← Real.rpow_add hn_pos]; congr 1; ring

private lemma donskerRemainder_eq_sum_shell {Ω : Type*} {T t : Fin d → ℝ}
    (ht : t ∈ paramBox T) (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    donskerRemainder T Z n t ω =
      (n : ℝ) ^ (-(d : ℝ) / 2) *
        ∑ k ∈ (Fintype.piFinset fun i : Fin d ↦ Finset.range (⌊(n : ℝ) * t i⌋₊ + 1)) \
            (Fintype.piFinset fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * t i⌋₊),
          donskerCellWeight n t k * Z k ω := by
  let inner : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * t i⌋₊
  let outer : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range (⌊(n : ℝ) * t i⌋₊ + 1)
  have h_in_out : inner ⊆ outer := fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦
    Finset.range_mono (Nat.le_succ _) (Fintype.mem_piFinset.mp hk i)
  have h_out_box : outer ⊆ boxIndexSet n T := fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono
      (mul_le_mul_of_nonneg_left ((mem_paramBox_iff.mp ht i).2) (Nat.cast_nonneg n))) 1)
      (Fintype.mem_piFinset.mp hk i)
  have hsum_box :
      ∑ k ∈ boxIndexSet n T, donskerCellWeight n t k * Z k ω =
        ∑ k ∈ outer, donskerCellWeight n t k * Z k ω := by
    rw [← Finset.sum_subset h_out_box]
    intro k _ hk_not
    rw [Fintype.mem_piFinset, not_forall] at hk_not; obtain ⟨i, hi⟩ := hk_not
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hi
    rw [donskerCellWeight_eq_zero_of_floor_lt hi, zero_mul]
  have hsum_outer :
      ∑ k ∈ outer, donskerCellWeight n t k * Z k ω =
        (∑ k ∈ outer \ inner, donskerCellWeight n t k * Z k ω) + ∑ k ∈ inner, Z k ω := by
    rw [← Finset.sum_sdiff h_in_out]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [donskerCellWeight_eq_one_of_lt_floor (fun i ↦ (mem_paramBox_iff.mp ht i).1)
      (fun i ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)), one_mul]
  rw [donskerRemainder_def, donskerWalk_eq_sum_cellWeight ht Z n ω, donskerPartialSum_def,
    hsum_box, hsum_outer, mul_add]
  ring

/-- **Appendix A $L^2$-convergence of the boundary remainder** (`arXiv:2504.00733`, lines 651–678):
for $t \in [0, T]$ and i.i.d. centered unit-variance $\{Z_k\}_{k \in \mathbb{N}^d}$,
$\mathbb{E}[R_n(t)^2] \to 0$ as $n \to \infty$. -/
theorem donskerRemainder_integral_sq_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T t : Fin d → ℝ}
    (ht : t ∈ paramBox T) {Z : (Fin d → ℕ) → Ω → ℝ}
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hvar : ∫ ω, Z 0 ω ^ 2 ∂P = 1) (hmom : MemLp (Z 0) 2 P) :
    Tendsto (fun n ↦ ∫ ω, (donskerRemainder T Z n t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  let inner (n : ℕ) : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * t i⌋₊
  let outer (n : ℕ) : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range (⌊(n : ℝ) * t i⌋₊ + 1)
  let shell (n : ℕ) : Finset (Fin d → ℕ) := outer n \ inner n
  have hZk_mem2 (k : Fin d → ℕ) : MemLp (Z k) 2 P := (hident k).memLp_iff.mpr hmom
  have hZk_int (k : Fin d → ℕ) : Integrable (Z k) P := (hZk_mem2 k).integrable one_le_two
  have hZk_mul_int (k₁ k₂ : Fin d → ℕ) : Integrable (fun ω ↦ Z k₁ ω * Z k₂ ω) P :=
    MemLp.integrable_mul (hZk_mem2 k₁) (hZk_mem2 k₂)
  have hZk_ortho {k₁ k₂ : Fin d → ℕ} (hne : k₁ ≠ k₂) : ∫ ω, Z k₁ ω * Z k₂ ω ∂P = 0 := by
    rw [(hindep.indepFun hne).integral_fun_mul_eq_mul_integral
      (hZk_int k₁).aestronglyMeasurable (hZk_int k₂).aestronglyMeasurable,
      (hident k₁).integral_eq, hmean, zero_mul]
  have hZk_sq (k : Fin d → ℕ) : ∫ ω, Z k ω * Z k ω ∂P = 1 := by
    simp_rw [← sq]
    exact ((hident k).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq.trans hvar
  have hint_sq_eq {n : ℕ} (hn : 1 ≤ n) :
      ∫ ω, (donskerRemainder T Z n t ω) ^ 2 ∂P =
        ((n : ℝ) ^ d)⁻¹ * ∑ k ∈ shell n, donskerCellWeight n t k ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_n : ((n : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = ((n : ℝ) ^ d)⁻¹ := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le,
        Nat.cast_ofNat, show -(d : ℝ) / 2 * 2 = -(d : ℝ) by ring, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast]
    have hexp (ω : Ω) :
        (donskerRemainder T Z n t ω) ^ 2 =
          ((n : ℝ) ^ d)⁻¹ * ∑ k₁ ∈ shell n, ∑ k₂ ∈ shell n,
            (donskerCellWeight n t k₁ * donskerCellWeight n t k₂) * (Z k₁ ω * Z k₂ ω) := by
      rw [donskerRemainder_eq_sum_shell ht Z n ω, mul_pow, hpow_n, sq, Finset.sum_mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    simp_rw [hexp]
    rw [integral_const_mul,
      integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
        (hZk_mul_int k₁ k₂).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ (hZk_mul_int k₁ k₂).const_mul _, Finset.sum_eq_single k₁]
    · rw [integral_const_mul, hZk_sq k₁, mul_one, sq]
    · intro k₂ _ hne; rw [integral_const_mul, hZk_ortho hne.symm, mul_zero]
    · intro hnot; exact absurd ‹k₁ ∈ shell n› hnot
  let upper (n : ℕ) : ℝ :=
    (∏ i : Fin d, ((⌊(n : ℝ) * t i⌋₊ : ℝ) + 1) / (n : ℝ)) -
      ∏ i : Fin d, (⌊(n : ℝ) * t i⌋₊ : ℝ) / (n : ℝ)
  have h_le_upper {n : ℕ} (hn : 1 ≤ n) :
      ∫ ω, (donskerRemainder T Z n t ω) ^ 2 ∂P ≤ upper n := by
    rw [hint_sq_eq hn]
    have hsum_le : ∑ k ∈ shell n, donskerCellWeight n t k ^ 2 ≤ ((shell n).card : ℝ) := by
      calc ∑ k ∈ shell n, donskerCellWeight n t k ^ 2
          ≤ ∑ _k ∈ shell n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
              nlinarith [donskerCellWeight_nonneg n t k, donskerCellWeight_le_one n t k]
        _ = ((shell n).card : ℝ) := by simp
    have h_in_out : inner n ⊆ outer n := fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.range_mono (Nat.le_succ _) (Fintype.mem_piFinset.mp hk i)
    have hcard_eq :
        ((shell n).card : ℝ) =
          (∏ i : Fin d, ((⌊(n : ℝ) * t i⌋₊ : ℝ) + 1)) - ∏ i : Fin d, (⌊(n : ℝ) * t i⌋₊ : ℝ) := by
      dsimp only [shell]
      rw [Finset.card_sdiff_of_subset h_in_out, Nat.cast_sub (Finset.card_le_card h_in_out)]
      dsimp only [outer, inner]; simp [Fintype.card_piFinset]
    have hprod_inv : ((n : ℝ) ^ d)⁻¹ = ∏ _ : Fin d, (n : ℝ)⁻¹ := by rw [← inv_pow]; simp
    calc ((n : ℝ) ^ d)⁻¹ * ∑ k ∈ shell n, donskerCellWeight n t k ^ 2
        ≤ ((n : ℝ) ^ d)⁻¹ * ((shell n).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = upper n := by
          rw [hcard_eq, mul_sub]; dsimp only [upper]
          congr 1 <;>
          · rw [hprod_inv, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ by ring
  have h_floor_succ_tendsto (i : Fin d) :
      Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * t i⌋₊ : ℝ) + 1) / (n : ℝ)) atTop (𝓝 (t i)) := by
    have hrew : (fun n : ℕ ↦ ((⌊(n : ℝ) * t i⌋₊ : ℝ) + 1) / (n : ℝ)) =
        fun n : ℕ ↦ (⌊(n : ℝ) * t i⌋₊ : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ := by
      ext n; rw [add_div, one_div]
    rw [hrew]
    simpa using (tendsto_floor_mul_div_nat (t i) (mem_paramBox_iff.mp ht i).1).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h_upper_tendsto : Tendsto upper atTop (𝓝 0) := by
    have h1 := tendsto_finset_prod_nat Finset.univ fun i _ ↦ h_floor_succ_tendsto i
    have h2 := tendsto_finset_prod_nat Finset.univ fun i _ ↦
      tendsto_floor_mul_div_nat (t i) (mem_paramBox_iff.mp ht i).1
    simpa [upper] using h1.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_tendsto
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact h_le_upper hn

end DonskerDecomposition

/-! ### 2. Continuous Path Realization of `donskerWalk` -/

section DonskerContinuous

variable {d : ℕ}

/-- The continuous multiparameter Donsker random walk $\zeta_n(\cdot, \omega)$ viewed as an element
of $C([0, T], \mathbb{R})$. -/
def donskerWalkContinuous {Ω : Type*} (T : Fin d → ℝ) (_hT : 0 ≤ T)
    (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (ω : Ω) : C(paramBox T, ℝ) where
  toFun t := donskerWalk T Z n t.1 ω
  continuous_toFun := by
    have heq : (fun t : paramBox T ↦ donskerWalk T Z n t.1 ω) =
        fun t : paramBox T ↦
          (n : ℝ) ^ (-(d : ℝ) / 2) *
            ∑ k ∈ boxIndexSet n T, donskerCellWeight n t.1 k * Z k ω :=
      funext fun t ↦ donskerWalk_eq_sum_cellWeight t.2 Z n ω
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      Continuous.mul (continuous_finsetProd _ fun i _ ↦ ?_) continuous_const)
    have hcoord : Continuous fun t : paramBox T ↦ (n : ℝ) * t.1 i :=
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
    exact continuous_const.max ((hcoord.min continuous_const).sub continuous_const)

/-- Pointwise evaluation of `donskerWalkContinuous`. -/
@[simp, grind =]
theorem donskerWalkContinuous_apply {Ω : Type*} (T : Fin d → ℝ) (hT : 0 ≤ T)
    (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (ω : Ω) (t : paramBox T) :
    donskerWalkContinuous T hT Z n ω t = donskerWalk T Z n t.1 ω := rfl

/-- Measurability of $\omega \mapsto \zeta_n(\cdot, \omega)$ into $C([0, T], \mathbb{R})$ when
every $Z_k$ is measurable. -/
theorem measurable_donskerWalkContinuous {Ω : Type*} [MeasurableSpace Ω] (T : Fin d → ℝ)
    (hT : 0 ≤ T) {Z : (Fin d → ℕ) → Ω → ℝ} (hZ : ∀ k, Measurable (Z k)) (n : ℕ) :
    Measurable (donskerWalkContinuous T hT Z n) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  have heq : (fun ω : Ω ↦ donskerWalkContinuous T hT Z n ω t) =
      fun ω : Ω ↦ (n : ℝ) ^ (-(d : ℝ) / 2) *
        ∑ k ∈ boxIndexSet n T, donskerCellWeight n t.1 k * Z k ω :=
    funext fun ω ↦ donskerWalk_eq_sum_cellWeight t.2 Z n ω
  rw [heq]
  exact (Finset.measurable_sum _ fun k _ ↦ (hZ k).const_mul _).const_mul _

/-- The clamped extension of `donskerWalkContinuous` vanishes along the coordinate axes. -/
theorem vanishesOnAxes_extendBox_donskerWalkContinuous {Ω : Type*} (T : Fin d → ℝ)
    (hT : 0 ≤ T) (Z : (Fin d → ℕ) → Ω → ℝ) (n : ℕ) (ω : Ω) :
    VanishesOnAxes (extendBox hT (donskerWalkContinuous T hT Z n ω)) := by
  rw [vanishesOnAxes_extendBox_iff]
  rintro t ⟨i, hi⟩
  rw [donskerWalkContinuous_apply, donskerWalk_eq_sum_cellWeight t.2 Z n ω]
  have hzero : ∀ k ∈ boxIndexSet n T, donskerCellWeight n t.1 k * Z k ω = 0 := by
    intro k _
    have hwt : donskerCellWeight n t.1 k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hk0 : (0 : ℝ) ≤ (k i : ℝ) + 1 := by positivity
      simp [hi, min_eq_left hk0]
    rw [hwt, zero_mul]
  rw [Finset.sum_eq_zero hzero, mul_zero]

end DonskerContinuous

/-! ### 3. Weak Convergence of Donsker Random Walks to the Brownian Sheet (Theorem A.1) -/

section DonskerConvergenceTheorem

private lemma isTightMeasureSet_donskerWalkContinuous {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Fin d → ℝ} (hT : 0 ≤ T)
    {Z : (Fin d → ℕ) → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hmom4 : MemLp (Z 0) 4 P) :
    IsTightMeasureSet (Set.range fun n ↦ P.map (donskerWalkContinuous T hT Z n)) := by
  obtain ⟨C, hC_pos, hC_mom⟩ :=
    donskerKernel_integral_fourth_moment_le (T := T) hZ_meas hindep hident hmean hmom4
  have hcomap_img :
      ∀ s : Set (paramBox T), MeasurableSet s → MeasurableSet (Subtype.val '' s) :=
    fun _ hs' ↦
      (MeasurableEmbedding.subtype_coe (measurableSet_paramBox T)).measurableSet_image.mpr hs'
  let μ₀ : FiniteMeasure (paramBox T) :=
    ⟨(boxMeasure T).comap Subtype.val, ⟨by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective hcomap_img _ MeasurableSet.univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top _ _)⟩⟩
  let c : ℝ≥0 := ⟨Real.sqrt C, Real.sqrt_nonneg C⟩
  let μ : FiniteMeasure (paramBox T) := c • μ₀
  have hμ_rect {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      (μ : Measure (paramBox T)).real {u : paramBox T | u.1 ∈ openClosedRect s t} =
        Real.sqrt C * (boxMeasure T).real (openClosedRect s t) := by
    have hsub : openClosedRect s t ⊆ paramBox T := fun u hu ↦
      ⟨fun i ↦ (hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
        fun i ↦ ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
    have hmeas_set : MeasurableSet {u : paramBox T | u.1 ∈ openClosedRect s t} :=
      (measurableSet_openClosedRect s t).preimage continuous_subtype_val.measurable
    have himg :
        Subtype.val '' {u : paramBox T | u.1 ∈ openClosedRect s t} = openClosedRect s t := by
      ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hsub hu, hu⟩⟩
    change ((c : ℝ≥0∞) • (μ₀ : Measure (paramBox T))).real _ = _
    rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
    change Real.sqrt C * ((Measure.comap Subtype.val (boxMeasure T)) _).toReal = _
    rw [Measure.comap_apply Subtype.val Subtype.val_injective hcomap_img _ hmeas_set, himg]
    rfl
  have hμ_cont (i : Fin d) (x : ℝ) :
      (μ : Measure (paramBox T)).map (fun t : paramBox T ↦ t.1 i) {x} = 0 := by
    let coord : paramBox T → ℝ := fun t ↦ t.1 i
    have hcoord_meas : Measurable coord :=
      ((continuous_apply i).comp continuous_subtype_val).measurable
    have hmeas_pre : MeasurableSet (coord ⁻¹' {x}) :=
      (measurableSet_singleton x).preimage hcoord_meas
    change ((μ : Measure (paramBox T)).map coord) {x} = 0
    rw [Measure.map_apply hcoord_meas (measurableSet_singleton x)]
    change ((c : ℝ≥0∞) • (μ₀ : Measure (paramBox T))) (coord ⁻¹' {x}) = 0
    rw [smul_apply, smul_eq_mul]
    have hzero : (μ₀ : Measure (paramBox T)) (coord ⁻¹' {x}) = 0 := by
      change (Measure.comap Subtype.val (boxMeasure T)) (coord ⁻¹' {x}) = 0
      rw [Measure.comap_apply Subtype.val Subtype.val_injective hcomap_img _ hmeas_pre]
      have hsub_slice : Subtype.val '' (coord ⁻¹' {x}) ⊆ {u : Fin d → ℝ | u i = x} := by
        rintro _ ⟨t, ht_eq, rfl⟩; exact ht_eq
      have hvol_slice : volume {u : Fin d → ℝ | u i = x} = 0 := by
        have hpi : {u : Fin d → ℝ | u i = x} =
            Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) i {x}) := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Function.update]
          refine ⟨fun hu j ↦ ?_, fun h ↦ by simpa using h i⟩
          by_cases hji : j = i
          · subst hji; simp [hu]
          · simp [hji]
        rw [hpi]; change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
        rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      exact le_antisymm
        ((measure_mono hsub_slice).trans ((Measure.restrict_apply_le _ _).trans hvol_slice.le))
        bot_le
    rw [hzero, mul_zero]
  have h_inc_eq (n : ℕ) {s t : Fin d → ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (ω : Ω) :
      rectIncrement (extendBox hT (donskerWalkContinuous T hT Z n ω)) s t =
        ∫ u in paramBox T,
          (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ)) u * donskerKernel T Z n u ω := by
    have hcorners :
        rectIncrement (extendBox hT (donskerWalkContinuous T hT Z n ω)) s t =
          rectIncrement (fun x ↦ donskerWalk T Z n x ω) s t := by
      rw [rectIncrement_def, rectIncrement_def]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hJ_mem : rectCorner s t J ∈ paramBox T :=
        ⟨fun i ↦ (hs i).trans ((rectCorner_mem_Icc hst J).1 i),
          fun i ↦ ((rectCorner_mem_Icc hst J).2 i).trans (htT i)⟩
      simpa using extendBox_coe hT (donskerWalkContinuous T hT Z n ω) ⟨rectCorner s t J, hJ_mem⟩
    have hkern_int : IntegrableOn (fun u ↦ donskerKernel T Z n u ω) (paramBox T) volume := by
      rw [IntegrableOn, ← boxMeasure_def]; simp_rw [donskerKernel_def]
      refine (integrable_finsetSum _ fun k _ ↦ ?_).const_mul _
      have heq :
          (fun u : Fin d → ℝ ↦ Z k ω * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) • u)) =
            ((fun u : Fin d → ℝ ↦ (n : ℝ) • u) ⁻¹' unitCube k).indicator (fun _ ↦ Z k ω) := by
        ext u; by_cases hu : (n : ℝ) • u ∈ unitCube k <;> simp [hu]
      rw [heq]
      have hcont : Continuous fun u : Fin d → ℝ ↦ (n : ℝ) • u := by fun_prop
      exact (integrable_const _).indicator (hcont.measurable (measurableSet_unitCube k))
    have hsub_ioc : openClosedRect s t ⊆ paramBox T := fun u hu ↦
      ⟨fun i ↦ (hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
        fun i ↦ ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
    have hwalk_fn : (fun x ↦ donskerWalk T Z n x ω) =
        fun x ↦ ∫ u in Set.Icc 0 x, donskerKernel T Z n u ω := rfl
    rw [hcorners, hwalk_fn, rectIncrement_integral_Icc hs hst htT hkern_int,
      ← Set.inter_eq_right.mpr hsub_ioc, ← setIntegral_indicator (measurableSet_openClosedRect s t)]
    refine setIntegral_congr_fun (measurableSet_paramBox T) fun u hu_box ↦ ?_
    by_cases hu : u ∈ openClosedRect s t <;> simp [hu_box, hu]
  have hg2_rect {s t : Fin d → ℝ} :
      MemLp ((openClosedRect s t).indicator (fun _ ↦ (1 : ℝ))) 2 (boxMeasure T) := by
    refine MemLp.of_bound
      (aestronglyMeasurable_const.indicator (measurableSet_openClosedRect s t)) 1
      (.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ openClosedRect s t <;> simp [hu]
  have h_tight_succ :
      IsTightMeasureSet (Set.range fun n ↦ P.map (donskerWalkContinuous T hT Z (n + 1))) := by
    refine isTightMeasureSet_of_rectIncrement_moment_le hT
      (fun n ↦ measurable_donskerWalkContinuous T hT hZ_meas (n + 1))
      (fun n ω ↦ vanishesOnAxes_extendBox_donskerWalkContinuous T hT Z (n + 1) ω)
      (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
      tendsto_const_nhds hμ_cont ?_ ?_
    · intro n s t hs hst htT
      simp_rw [h_inc_eq (n + 1) hs hst htT]
      let g : (Fin d → ℝ) → ℝ := (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ))
      have hrew :
          (fun ω : Ω ↦ |∫ u in paramBox T, g u * donskerKernel T Z (n + 1) u ω| ^ (4 : ℝ)) =
            fun ω : Ω ↦ ‖∑ k ∈ boxIndexSet (n + 1) T,
              (((n + 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
                ∫ u in paramBox T,
                  g u * (unitCube k).indicator (fun _ ↦ (1 : ℝ)) (((n + 1 : ℕ) : ℝ) • u)) *
                Z k ω‖ ^ 4 := by
        ext ω; dsimp only [g]
        rw [donskerKernel_integral_eq_sum_aux T Z (n + 1) hg2_rect ω, Real.norm_eq_abs,
          ← Real.rpow_natCast _ 4]
        norm_num
      rw [hrew]
      exact (memLp_finset_sum_mul fun k _ ↦ (hident k).memLp_iff.mpr hmom4).integrable_norm_pow
        (by decide)
    · intro n s t hs hst htT
      simp_rw [h_inc_eq (n + 1) hs hst htT]
      let g : (Fin d → ℝ) → ℝ := (openClosedRect s t).indicator (fun _ ↦ (1 : ℝ))
      have hsub_ioc : openClosedRect s t ⊆ paramBox T := fun u hu ↦
        ⟨fun i ↦ (hs i).trans ((mem_openClosedRect_iff.mp hu) i).1.le,
          fun i ↦ ((mem_openClosedRect_iff.mp hu) i).2.trans (htT i)⟩
      have hg_sq_int : ∫ u in paramBox T, g u ^ 2 = (boxMeasure T).real (openClosedRect s t) := by
        have hsq_eq : (fun u : Fin d → ℝ ↦ g u ^ 2) = g := by
          ext u; by_cases hu : u ∈ openClosedRect s t <;> simp [g, hu]
        rw [hsq_eq, ← boxMeasure_def, integral_indicator (measurableSet_openClosedRect s t),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, boxMeasure_def,
          Measure.restrict_apply (measurableSet_openClosedRect s t),
          Set.inter_eq_left.mpr hsub_ioc]
      have hpow4_rw :
          (fun ω : Ω ↦ |∫ u in paramBox T, g u * donskerKernel T Z (n + 1) u ω| ^ (4 : ℝ)) =
            fun ω : Ω ↦ |∫ u in paramBox T, g u * donskerKernel T Z (n + 1) u ω| ^ (4 : ℕ) := by
        ext ω; rw [← Real.rpow_natCast _ 4]; norm_num
      rw [hpow4_rw]
      calc ∫ ω, |∫ u in paramBox T, g u * donskerKernel T Z (n + 1) u ω| ^ 4 ∂P
          ≤ C * (∫ u in paramBox T, g u ^ 2) ^ 2 :=
            hC_mom (n + 1) (Nat.le_add_left 1 n) g hg2_rect
        _ = ((μ : Measure (paramBox T)).real
              {u : paramBox T | u.1 ∈ openClosedRect s t}) ^ (2 : ℝ) := by
            rw [hg_sq_int, hμ_rect hs hst htT, ← Real.rpow_natCast _ 2]
            norm_num; rw [mul_pow, Real.sq_sqrt hC_pos.le]
  have hsub_range :
      (Set.range fun n ↦ P.map (donskerWalkContinuous T hT Z n)) ⊆
        {P.map (donskerWalkContinuous T hT Z 0)} ∪
          Set.range fun n ↦ P.map (donskerWalkContinuous T hT Z (n + 1)) := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr ⟨m, rfl⟩
  exact (MeasureTheory.isTightMeasureSet_singleton.union h_tight_succ).subset hsub_range

private lemma tendstoInDistribution_linearComb_donskerPartialSum {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : Fin d → ℝ} {Z : (Fin d → ℕ) → Ω → ℝ}
    (hindep : iIndepFun Z P) (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hvar : ∫ ω, Z 0 ω ^ 2 ∂P = 1)
    {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {Wtilde : Ω' → C(paramBox T, ℝ)}
    (hW : IsBrownianSheet W P' Wtilde) (I : Finset (paramBox T)) (α : I → ℝ) :
    TendstoInDistribution
      (fun n ω ↦ ∑ j : I, α j * donskerPartialSum T Z n j.1.1 ω)
      atTop
      (fun ω' ↦ ∑ j : I, α j * Wtilde ω' j.1)
      (fun _ ↦ P) P' := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  have : Infinite (Fin d → ℕ) := Pi.infinite_of_right
  obtain ⟨den⟩ := nonempty_denumerable (Fin d → ℕ)
  let enum : ℕ ≃ (Fin d → ℕ) := (Denumerable.eqv (Fin d → ℕ)).symm
  let X : ℕ → Ω → ℝ := fun r ω ↦ Z (enum r) ω
  have hX0 : ∫ ω, X 0 ω ∂P = 0 := (hident (enum 0)).integral_eq.trans hmean
  have hX1 : ∫ ω, X 0 ω ^ 2 ∂P = 1 :=
    ((hident (enum 0)).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq.trans hvar
  have hX_indep : iIndepFun X P := hindep.precomp enum.injective
  have hX_ident : ∀ r, IdentDistrib (X r) (X 0) P P := fun r ↦
    (hident (enum r)).trans (hident (enum 0)).symm
  let inner (n : ℕ) (t : Fin d → ℝ) : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * t i⌋₊
  let w (n : ℕ) (k : Fin d → ℕ) : ℝ :=
    (n : ℝ) ^ (-(d : ℝ) / 2) * ∑ j : I, α j * if k ∈ inner n j.1.1 then 1 else 0
  let kLen (n : ℕ) : ℕ := ((boxIndexSet n T).image enum.symm).sup id + 1
  let c (n r : ℕ) : ℝ := if enum r ∈ boxIndexSet n T then w n (enum r) else 0
  have h_inner_sub (j : I) (n : ℕ) : inner n j.1.1 ⊆ boxIndexSet n T := fun k hk ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.range_mono ((Nat.floor_mono
      (mul_le_mul_of_nonneg_left ((mem_paramBox_iff.mp j.1.2 i).2) (Nat.cast_nonneg n))).trans
      (Nat.le_succ _)) (Fintype.mem_piFinset.mp hk i)
  have hsub_rng (n : ℕ) : (boxIndexSet n T).image enum.symm ⊆ Finset.range (kLen n) := fun r hr ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hr))
  have hsum_range_eq (n : ℕ) (f : (Fin d → ℕ) → ℝ) :
      (∑ r ∈ Finset.range (kLen n), if enum r ∈ boxIndexSet n T then f (enum r) else 0) =
        ∑ k ∈ boxIndexSet n T, f k := by
    rw [← Finset.sum_subset (hsub_rng n)]
    · rw [Finset.sum_image enum.symm.injective.injOn]
      refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    · intro r _ hr_not
      have hnot : enum r ∉ boxIndexSet n T := fun hmem ↦
        hr_not (Finset.mem_image.mpr ⟨enum r, hmem, enum.symm_apply_apply r⟩)
      simp [hnot]
  have hsum_eq (n : ℕ) (ω : Ω) :
      (∑ j : I, α j * donskerPartialSum T Z n j.1.1 ω) =
        ∑ r ∈ Finset.range (kLen n), c n r * X r ω := by
    have h_lhs :
        (∑ j : I, α j * donskerPartialSum T Z n j.1.1 ω) =
          ∑ k ∈ boxIndexSet n T, w n k * Z k ω := by
      have hterm (j : I) :
          α j * donskerPartialSum T Z n j.1.1 ω =
            ∑ k ∈ boxIndexSet n T,
              ((n : ℝ) ^ (-(d : ℝ) / 2) * (α j * if k ∈ inner n j.1.1 then 1 else 0)) * Z k ω := by
        rw [donskerPartialSum_def, ← Finset.sum_subset (h_inner_sub j n)]
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte, mul_one]; ring
        · intro k _ hk_not; simp [hk_not]
      simp_rw [hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [w]; rw [Finset.mul_sum, Finset.sum_mul]
    have h_rhs :
        (∑ r ∈ Finset.range (kLen n), c n r * X r ω) =
          ∑ k ∈ boxIndexSet n T, w n k * Z k ω := by
      have hite : (fun r ↦ c n r * X r ω) =
          fun r ↦ if enum r ∈ boxIndexSet n T then w n (enum r) * Z (enum r) ω else 0 := by
        ext r; dsimp only [c, X]; split_ifs <;> ring
      rw [hite]; exact hsum_range_eq n (fun k ↦ w n k * Z k ω)
    exact h_lhs.trans h_rhs.symm
  have hc_sq_eq (n : ℕ) :
      (∑ r ∈ Finset.range (kLen n), c n r ^ 2) = ∑ k ∈ boxIndexSet n T, w n k ^ 2 := by
    have hite : (fun r ↦ c n r ^ 2) =
        fun r ↦ if enum r ∈ boxIndexSet n T then w n (enum r) ^ 2 else 0 := by
      ext r; dsimp only [c]; split_ifs <;> ring
    rw [hite]; exact hsum_range_eq n (fun k ↦ w n k ^ 2)
  let h_comb : Lp ℝ 2 (boxMeasure T) := ∑ j : I, α j • boxIndicatorLp T j.1.1
  let v : ℝ≥0 := ‖h_comb‖₊ ^ 2
  have hv_eq :
      (v : ℝ) = ∑ j₁ : I, ∑ j₂ : I, α j₁ * α j₂ * ∏ i : Fin d, min (j₁.1.1 i) (j₂.1.1 i) := by
    change ((‖h_comb‖₊ ^ 2 : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq]
    dsimp only [h_comb]; rw [sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right,
      inner_boxIndicatorLp (fun i ↦ (mem_paramBox_iff.mp j₁.1.2 i).1)
        (fun i ↦ (mem_paramBox_iff.mp j₂.1.2 i).1)
        (fun i ↦ (mem_paramBox_iff.mp j₁.1.2 i).2), mul_assoc]
  have hc_sq_tendsto :
      Tendsto (fun n ↦ ∑ r ∈ Finset.range (kLen n), c n r ^ 2) atTop (𝓝 (v : ℝ)) := by
    simp_rw [hc_sq_eq]; rw [hv_eq]
    have h_quad {n : ℕ} (hn : 1 ≤ n) :
        ∑ k ∈ boxIndexSet n T, w n k ^ 2 = ∑ j₁ : I, ∑ j₂ : I, α j₁ * α j₂ *
          ∏ i : Fin d, min ((⌊(n : ℝ) * j₁.1.1 i⌋₊ : ℝ) / (n : ℝ))
            ((⌊(n : ℝ) * j₂.1.1 i⌋₊ : ℝ) / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpow_n : ((n : ℝ) ^ (-(d : ℝ) / 2)) ^ 2 = ((n : ℝ) ^ d)⁻¹ := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le,
          Nat.cast_ofNat, show -(d : ℝ) / 2 * 2 = -(d : ℝ) by ring, Real.rpow_neg hn_pos.le,
          Real.rpow_natCast]
      have hexp : ∑ k ∈ boxIndexSet n T, w n k ^ 2 =
          ((n : ℝ) ^ d)⁻¹ * ∑ k ∈ boxIndexSet n T, ∑ j₁ : I, ∑ j₂ : I, (α j₁ * α j₂) *
            ((if k ∈ inner n j₁.1.1 then (1 : ℝ) else 0) *
              (if k ∈ inner n j₂.1.1 then (1 : ℝ) else 0)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [w]; rw [mul_pow, hpow_n, sq, Finset.sum_mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
      rw [hexp, Finset.sum_comm]; simp_rw [Finset.sum_comm (s := boxIndexSet n T)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← Finset.mul_sum]
      have hcard_inter :
          (∑ k ∈ boxIndexSet n T, (if k ∈ inner n j₁.1.1 then (1 : ℝ) else 0) *
            (if k ∈ inner n j₂.1.1 then (1 : ℝ) else 0)) =
            ∏ i : Fin d, (min ⌊(n : ℝ) * j₁.1.1 i⌋₊ ⌊(n : ℝ) * j₂.1.1 i⌋₊ : ℝ) := by
        let interBox : Finset (Fin d → ℕ) := Fintype.piFinset fun i : Fin d ↦
          Finset.range (min ⌊(n : ℝ) * j₁.1.1 i⌋₊ ⌊(n : ℝ) * j₂.1.1 i⌋₊)
        have h_sub_box : interBox ⊆ boxIndexSet n T := fun k hk ↦
          h_inner_sub j₁ n (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
            ((Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)).trans_le (min_le_left _ _)))
        rw [← Finset.sum_subset h_sub_box]
        · have h_one : ∑ k ∈ interBox, (if k ∈ inner n j₁.1.1 then (1 : ℝ) else 0) *
              (if k ∈ inner n j₂.1.1 then (1 : ℝ) else 0) = ∑ _k ∈ interBox, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 : k ∈ inner n j₁.1.1 := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
              ((Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)).trans_le (min_le_left _ _))
            have hk2 : k ∈ inner n j₂.1.1 := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr
              ((Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)).trans_le (min_le_right _ _))
            simp [hk1, hk2]
          rw [h_one, Finset.sum_const, nsmul_eq_mul, mul_one]; dsimp only [interBox]
          simp [Fintype.card_piFinset]
        · intro k _ hk_not
          rw [Fintype.mem_piFinset, not_forall] at hk_not; obtain ⟨i, hi⟩ := hk_not
          rw [Finset.mem_range, not_lt, min_le_iff] at hi
          rcases hi with hi1 | hi2
          · have hnot1 : k ∉ inner n j₁.1.1 := fun h ↦
              (Finset.mem_range.mp (Fintype.mem_piFinset.mp h i)).not_ge hi1
            simp [hnot1]
          · have hnot2 : k ∉ inner n j₂.1.1 := fun h ↦
              (Finset.mem_range.mp (Fintype.mem_piFinset.mp h i)).not_ge hi2
            simp [hnot2]
      rw [hcard_inter]
      have h_mul_ring : ((n : ℝ) ^ d)⁻¹ * ((α j₁ * α j₂) *
          ∏ i : Fin d, (min ⌊(n : ℝ) * j₁.1.1 i⌋₊ ⌊(n : ℝ) * j₂.1.1 i⌋₊ : ℝ)) =
          (α j₁ * α j₂) * (((n : ℝ) ^ d)⁻¹ *
            ∏ i : Fin d, (min ⌊(n : ℝ) * j₁.1.1 i⌋₊ ⌊(n : ℝ) * j₂.1.1 i⌋₊ : ℝ)) := by ring
      have hprod_inv : ((n : ℝ) ^ d)⁻¹ = ∏ _ : Fin d, (n : ℝ)⁻¹ := by rw [← inv_pow]; simp
      rw [h_mul_ring]; congr 1; rw [hprod_inv, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le)]; simp [div_eq_inv_mul]
    have h_lim :
        Tendsto (fun n : ℕ ↦ ∑ j₁ : I, ∑ j₂ : I, α j₁ * α j₂ *
          ∏ i : Fin d, min ((⌊(n : ℝ) * j₁.1.1 i⌋₊ : ℝ) / (n : ℝ))
            ((⌊(n : ℝ) * j₂.1.1 i⌋₊ : ℝ) / (n : ℝ))) atTop
          (𝓝 (∑ j₁ : I, ∑ j₂ : I, α j₁ * α j₂ * ∏ i : Fin d, min (j₁.1.1 i) (j₂.1.1 i))) :=
      tendsto_finset_sum_nat Finset.univ fun j₁ _ ↦
        tendsto_finset_sum_nat Finset.univ fun j₂ _ ↦
          tendsto_const_nhds.mul (tendsto_finset_prod_nat Finset.univ fun i _ ↦
            (tendsto_floor_mul_div_nat (j₁.1.1 i) (mem_paramBox_iff.mp j₁.1.2 i).1).min
              (tendsto_floor_mul_div_nat (j₂.1.1 i) (mem_paramBox_iff.mp j₂.1.2 i).1))
    refine h_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (h_quad hn).symm
  have hc_max (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ r < kLen n, |c n r| ≤ ε := by
    let A : ℝ := ∑ j : I, |α j|
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hd_half_pos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
      positivity
    have h_rpow_zero : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ (-(d : ℝ) / 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop hd_half_pos).comp tendsto_natCast_atTop_atTop
      simpa [neg_div] using tendsto_const_nhds.mul h1
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp h_rpow_zero).2 ε hε] with n hn hn_lt
    intro r _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_abs_c : |c n r| ≤ A * (n : ℝ) ^ (-(d : ℝ) / 2) := by
      dsimp only [c]; split_ifs
      · dsimp only [w]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        calc |∑ j : I, α j * if enum r ∈ inner n j.1.1 then 1 else 0|
            ≤ ∑ j : I, |α j * if enum r ∈ inner n j.1.1 then 1 else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : I, |α j| := Finset.sum_le_sum fun j _ ↦ by
              by_cases hj : enum r ∈ inner n j.1.1 <;> simp [hj]
      · rw [abs_zero]; exact mul_nonneg hA_nn (Real.rpow_nonneg hn_pos.le _)
    exact h_abs_c.trans hn_lt.le
  have hZ_law : HasLaw (fun ω' : Ω' ↦ ∑ j : I, α j * Wtilde ω' j.1) (gaussianReal 0 v) P' := by
    have hae : (fun ω' : Ω' ↦ ∑ j : I, α j * Wtilde ω' j.1) =ᵐ[P'] W h_comb := by
      have hall := (Filter.eventually_all_finset (Finset.univ : Finset I)).mpr fun j _ ↦ hW.2 j.1
      filter_upwards [hall] with ω' hω'
      dsimp only [h_comb]; rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hω' j (Finset.mem_univ j)]
    exact (hW.1.hasLaw h_comb).congr hae
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib hX0 hX1 hX_indep hX_ident
    hc_sq_tendsto hc_max hZ_law
  have hfun_eq : (fun n ω ↦ ∑ j : I, α j * donskerPartialSum T Z n j.1.1 ω) =
      fun n ω ↦ ∑ r ∈ Finset.range (kLen n), c n r * X r ω := funext₂ hsum_eq
  rwa [hfun_eq]

/-- **Theorem A.1 of `arXiv:2504.00733`** (`lines 644–699`): for $d \ge 1$, $0 \le T$, and i.i.d.
centered unit-variance random variables $\{Z_k\}_{k \in \mathbb{N}^d}$ with finite fourth moment,
the continuous multiparameter Donsker random walks $\zeta_n$ converge in distribution in
$C([0, T], \mathbb{R})$ to the Brownian sheet $\tilde{W}$ as $n \to \infty$. -/
theorem tendstoInDistribution_donskerWalk {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : Fin d → ℝ} (hT : 0 ≤ T) {Z : (Fin d → ℕ) → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hident : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hmean : ∫ ω, Z 0 ω ∂P = 0) (hvar : ∫ ω, Z 0 ω ^ 2 ∂P = 1) (hmom4 : MemLp (Z 0) 4 P)
    {W : Lp ℝ 2 (boxMeasure T) →ₗ[ℝ] (Ω' → ℝ)} {Wtilde : Ω' → C(paramBox T, ℝ)}
    (hW : IsBrownianSheet W P' Wtilde) (hWtilde_meas : Measurable Wtilde) :
    TendstoInDistribution (donskerWalkContinuous T hT Z) atTop Wtilde (fun _ ↦ P) P' := by
  have hmom2 : MemLp (Z 0) 2 P := hmom4.mono_exponent (by norm_num)
  rw [tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset
    (T := paramBox T) (E := ℝ)]
  refine ⟨isTightMeasureSet_donskerWalkContinuous hT hZ_meas hindep hident hmean hmom4, fun I ↦ ?_⟩
  let toEuc : (I → ℝ) → EuclideanSpace ℝ I := WithLp.toLp 2
  let ofEuc : EuclideanSpace ℝ I → (I → ℝ) := WithLp.ofLp
  have hcont_toEuc : Continuous toEuc :=
    ((WithLp.linearEquiv 2 ℝ (I → ℝ)).symm.toLinearMap).continuous_of_finiteDimensional
  have hcont_ofEuc : Continuous ofEuc :=
    continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) j
  have h_euc : TendstoInDistribution
      (fun n ↦ toEuc ∘ ContinuousMap.evalFinset I ∘ donskerWalkContinuous T hT Z n) atTop
      (toEuc ∘ ContinuousMap.evalFinset I ∘ Wtilde) (fun _ ↦ P) P' := by
    have hXn_meas (n : ℕ) :
        Measurable (toEuc ∘ ContinuousMap.evalFinset I ∘ donskerWalkContinuous T hT Z n) :=
      hcont_toEuc.measurable.comp ((ContinuousMap.measurable_evalFinset I).comp
        (measurable_donskerWalkContinuous T hT hZ_meas n))
    have hZ_meas_euc : Measurable (toEuc ∘ ContinuousMap.evalFinset I ∘ Wtilde) :=
      hcont_toEuc.measurable.comp ((ContinuousMap.measurable_evalFinset I).comp hWtilde_meas)
    refine ⟨fun n ↦ (hXn_meas n).aemeasurable, hZ_meas_euc.aemeasurable, ?_⟩
    change Tendsto (fun n ↦ (P.map (toEuc ∘ ContinuousMap.evalFinset I ∘
      donskerWalkContinuous T hT Z n)).toProbabilityMeasure) atTop
      (𝓝 (P'.map (toEuc ∘ ContinuousMap.evalFinset I ∘ Wtilde)).toProbabilityMeasure)
    rw [ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto]
    intro α
    let Xn_α : ℕ → Ω → ℝ := fun n ω ↦ ∑ j : I, α j * donskerWalk T Z n j.1.1 ω
    let Sn_α : ℕ → Ω → ℝ := fun n ω ↦ ∑ j : I, α j * donskerPartialSum T Z n j.1.1 ω
    let Z_α : Ω' → ℝ := fun ω' ↦ ∑ j : I, α j * Wtilde ω' j.1
    have hwalk_mem2 (n : ℕ) (j : I) : MemLp (fun ω ↦ donskerWalk T Z n j.1.1 ω) 2 P := by
      simp_rw [donskerWalk_eq_sum_cellWeight j.1.2 Z n]
      exact (memLp_finset_sum_mul fun k _ ↦ (hident k).memLp_iff.mpr hmom2).const_mul _
    have hps_mem2 (n : ℕ) (j : I) : MemLp (fun ω ↦ donskerPartialSum T Z n j.1.1 ω) 2 P := by
      have heq : (fun ω ↦ donskerPartialSum T Z n j.1.1 ω) =
          fun ω ↦ (n : ℝ) ^ (-(d : ℝ) / 2) *
            ∑ k ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range ⌊(n : ℝ) * j.1.1 i⌋₊),
              (1 : ℝ) * Z k ω := by
        ext ω; simp [donskerPartialSum_def]
      rw [heq]
      exact (memLp_finset_sum_mul fun k _ ↦ (hident k).memLp_iff.mpr hmom2).const_mul _
    have hrem_mem2 (n : ℕ) (j : I) : MemLp (fun ω ↦ donskerRemainder T Z n j.1.1 ω) 2 P :=
      (hwalk_mem2 n j).sub (hps_mem2 n j)
    have hXn_α_int (n : ℕ) : Integrable (Xn_α n) P :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hwalk_mem2 n j).integrable one_le_two).const_mul _
    have hSn_α_int (n : ℕ) : Integrable (Sn_α n) P :=
      integrable_finsetSum Finset.univ fun j _ ↦
        ((hps_mem2 n j).integrable one_le_two).const_mul _
    have h_diff_tendsto :
        Tendsto (fun n ↦ ∫ ω, |Xn_α n ω - Sn_α n ω| ∂P) atTop (𝓝 0) := by
      have h_rem_l1 (j : I) :
          Tendsto (fun n ↦ ∫ ω, |donskerRemainder T Z n j.1.1 ω| ∂P) atTop (𝓝 0) :=
        tendsto_integral_abs_of_integral_sq (fun n ↦ hrem_mem2 n j)
          (donskerRemainder_integral_sq_tendsto_zero j.1.2 hindep hident hmean hvar hmom2)
      have h_upper :
          Tendsto (fun n ↦ ∑ j : I, |α j| * ∫ ω, |donskerRemainder T Z n j.1.1 ω| ∂P)
            atTop (𝓝 0) := by
        simpa using tendsto_finset_sum_nat (Finset.univ : Finset I) fun j _ ↦
          tendsto_const_nhds.mul (h_rem_l1 j)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (.of_forall fun n ↦ ?_)
      have hpt (ω : Ω) :
          |Xn_α n ω - Sn_α n ω| ≤ ∑ j : I, |α j| * |donskerRemainder T Z n j.1.1 ω| := by
        dsimp only [Xn_α, Sn_α]; rw [← Finset.sum_sub_distrib]
        calc |∑ j : I, (α j * donskerWalk T Z n j.1.1 ω - α j * donskerPartialSum T Z n j.1.1 ω)|
            ≤ ∑ j : I, |α j * donskerWalk T Z n j.1.1 ω - α j * donskerPartialSum T Z n j.1.1 ω| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : I, |α j| * |donskerRemainder T Z n j.1.1 ω| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← mul_sub, abs_mul, donskerRemainder_def]
      have hint_rhs :
          Integrable (fun ω ↦ ∑ j : I, |α j| * |donskerRemainder T Z n j.1.1 ω|) P :=
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hrem_mem2 n j).integrable one_le_two).abs.const_mul _
      calc ∫ ω, |Xn_α n ω - Sn_α n ω| ∂P
          ≤ ∫ ω, ∑ j : I, |α j| * |donskerRemainder T Z n j.1.1 ω| ∂P :=
            integral_mono ((hXn_α_int n).sub (hSn_α_int n)).abs hint_rhs hpt
        _ = ∑ j : I, |α j| * ∫ ω, |donskerRemainder T Z n j.1.1 ω| ∂P := by
            rw [integral_finsetSum]
            · simp_rw [integral_const_mul]
            · intro j _; exact ((hrem_mem2 n j).integrable one_le_two).abs.const_mul _
    have h_dist_X : TendstoInDistribution Xn_α atTop Z_α (fun _ ↦ P) P' :=
      tendstoInDistribution_of_tendsto_integral_abs_sub
        (tendstoInDistribution_linearComb_donskerPartialSum hd hindep hident hmean hvar hW I α)
        hSn_α_int hXn_α_int h_diff_tendsto
    have hinner_eval (f : I → ℝ) : inner ℝ (toEuc f) α = ∑ j : I, α j * f j := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hinner_meas : Measurable (fun x : EuclideanSpace ℝ I ↦ inner ℝ x α) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).measurable
    have hmap_n (n : ℕ) : ((P.map (toEuc ∘ ContinuousMap.evalFinset I ∘
        donskerWalkContinuous T hT Z n)).toProbabilityMeasure).directionalMarginal α =
        (P.map (Xn_α n)).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_directionalMarginal, Measure.directionalMarginal_def,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        Measure.map_map hinner_meas (hXn_meas n)]
      congr 1; ext ω; simp [Xn_α, hinner_eval]
    have hmap_lim : ((P'.map (toEuc ∘ ContinuousMap.evalFinset I ∘
        Wtilde)).toProbabilityMeasure).directionalMarginal α =
        (P'.map Z_α).toProbabilityMeasure := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_directionalMarginal, Measure.directionalMarginal_def,
        Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
        Measure.map_map hinner_meas hZ_meas_euc]
      congr 1; ext ω'; simp [Z_α, hinner_eval]
    rw [hmap_lim]
    exact h_dist_X.tendsto.congr fun n ↦ (hmap_n n).symm
  exact h_euc.continuous_comp (g := ofEuc) hcont_ofEuc

end DonskerConvergenceTheorem

end Papers.arxiv_2504_00733
