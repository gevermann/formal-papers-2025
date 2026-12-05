module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Independence.InfinitePi

/-!
# Infinite i.i.d. Exponential Space and Finite-Variance Stable Characterization

Infinite product space `(E_i)_{i ≥ 1}` of i.i.d.\ standard unit-exponential variables coupling the
greedy matching costs, $L^2$ tail convergence, and Gaussianity of finite-variance stable laws
under standard Lean axioms (`arXiv:2510.22701v2`).

## Main definitions

* `ExpInfSample`, `expInfMeasure`, `expInfVar`, `infRescaledStep`, `infPartialTailSum`,
  `infTotalWeibullCost`, `infTailSum`, `HasStableDistribution`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Infinite i.i.d. Unit-Exponential Space -/

/-- Sample space `ℕ → ℝ` carrying i.i.d.\ unit-exponential variables $(E_i)_{i \in \mathbb{N}}$. -/
abbrev ExpInfSample : Type := ℕ → ℝ

/-- Infinite product probability measure `Measure.infinitePi (fun _ ↦ expMeasure 1)`. -/
noncomputable def expInfMeasure : Measure ExpInfSample :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

/-- Probability-measure instance for `expInfMeasure`. -/
scoped instance instIsProbabilityMeasureExpInf : IsProbabilityMeasure expInfMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold expInfMeasure; infer_instance

/-- Coordinate random variable $E_i(\omega) = \omega(i)$ on `ExpInfSample`. -/
def expInfVar (i : ℕ) (ω : ExpInfSample) : ℝ := ω i

theorem expInfVar_def (i : ℕ) : expInfVar i = fun ω ↦ ω i := by rfl

@[simp] theorem expInfVar_apply (i : ℕ) (ω : ExpInfSample) : expInfVar i ω = ω i := by rfl

/-- Measurability of `expInfVar i`. -/
theorem measurable_expInfVar (i : ℕ) : Measurable (expInfVar i) := measurable_pi_apply i

/-- Marginal distribution of each $E_i$ under `expInfMeasure` is `expMeasure 1`. -/
theorem hasLaw_expInfVar (i : ℕ) : HasLaw (expInfVar i) (expMeasure 1) expInfMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1) i).hasLaw

/-- Mutual independence of $(E_i)_{i \in \mathbb{N}}$ under `expInfMeasure`. -/
theorem iIndepFun_expInfVar : iIndepFun expInfVar expInfMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ expMeasure 1)

/-- Almost-sure strict positivity of $E_i$ under `expInfMeasure`. -/
theorem ae_pos_expInfVar (i : ℕ) : ∀ᵐ ω ∂expInfMeasure, 0 < expInfVar i ω :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_expInfVar i)

/-- Simultaneous almost-sure strict positivity of all $E_i$ ($i \in \mathbb{N}$). -/
theorem ae_pos_expInfVar_forall : ∀ᵐ ω ∂expInfMeasure, ∀ i : ℕ, 0 < expInfVar i ω :=
  ae_all_iff.mpr ae_pos_expInfVar

/-- Simultaneous almost-sure non-negativity of all $E_i$ ($i \in \mathbb{N}$). -/
theorem ae_nonneg_expInfVar_forall : ∀ᵐ ω ∂expInfMeasure, ∀ i : ℕ, 0 ≤ expInfVar i ω :=
  ae_pos_expInfVar_forall.mono fun _ h i ↦ (h i).le

/-! ### Section 2: Rescaled Increments, Partial Tail Sums, and `IdentDistrib` Bridges -/

/-- Coupled rescaled increment $X_i = E_{n - i + 1} / (n - i + 1)^2$. -/
noncomputable def infRescaledStep (n i : ℕ) (ω : ExpInfSample) : ℝ :=
  if 1 ≤ i ∧ i ≤ n then expInfVar (n - i + 1) ω / ((n - i + 1 : ℕ) : ℝ) ^ 2 else 0

theorem infRescaledStep_def (n i : ℕ) :
    infRescaledStep n i =
      fun ω ↦ if 1 ≤ i ∧ i ≤ n then expInfVar (n - i + 1) ω / ((n - i + 1 : ℕ) : ℝ) ^ 2 else 0 :=
  by rfl

@[simp] theorem infRescaledStep_zero (n : ℕ) (ω : ExpInfSample) :
    infRescaledStep n 0 ω = 0 := by simp [infRescaledStep]

/-- Measurability of `infRescaledStep n i`. -/
theorem measurable_infRescaledStep (n i : ℕ) : Measurable (infRescaledStep n i) := by
  rw [infRescaledStep_def]; split_ifs <;> [exact (measurable_expInfVar _).div_const _;
    exact measurable_const]

/-- Marginal law of `infRescaledStep n i` for $1 \le i \le n$:
$X_i \sim \mathrm{Exp}((n - i + 1)^2)$. -/
theorem hasLaw_infRescaledStep {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    HasLaw (infRescaledStep n i) (expMeasure (((n - i + 1 : ℕ) : ℝ) ^ 2)) expInfMeasure := by
  have hr : (0 : ℝ) < ((n - i + 1 : ℕ) : ℝ) ^ 2 := by positivity
  refine ⟨(measurable_infRescaledStep n i).aemeasurable, ?_⟩
  rw [show infRescaledStep n i = (fun x : ℝ ↦ (((n - i + 1 : ℕ) : ℝ) ^ 2)⁻¹ * x) ∘
        expInfVar (n - i + 1) from
      funext fun ω ↦ by simp [infRescaledStep, hi1, hin, div_eq_inv_mul],
    ← Measure.map_map (measurable_const_mul _) (measurable_expInfVar _),
    (hasLaw_expInfVar _).map_eq, TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr),
    one_div, inv_inv]

/-- Mutual independence of `(infRescaledStep n 1, ..., infRescaledStep n n)`. -/
theorem iIndepFun_infRescaledStep (n : ℕ) :
    iIndepFun (fun i : Fin n ↦ infRescaledStep n (i.1 + 1)) expInfMeasure := by
  have hinj : Function.Injective (fun i : Fin n ↦ n - i.1) := fun i j h ↦ by
    ext; dsimp only at h; have := i.2; have := j.2; omega
  rw [show (fun i : Fin n ↦ infRescaledStep n (i.1 + 1)) =
      fun i ↦ (fun x : ℝ ↦ if 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n then
        x / ((n - (i.1 + 1) + 1 : ℕ) : ℝ) ^ 2 else 0) ∘ expInfVar (n - i.1) from
    funext fun i ↦ funext fun ω ↦ by
      simp [infRescaledStep, show 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n from ⟨by omega, i.2⟩,
        show n - (i.1 + 1) + 1 = n - i.1 by omega]]
  exact (iIndepFun_expInfVar.precomp hinj).comp _ fun i ↦ by split_ifs <;> fun_prop

/-- Reverse partial tail sum $S_{n,r} = \sum_{i=r}^n E_i / i^2$. -/
noncomputable def infPartialTailSum (n r : ℕ) (ω : ExpInfSample) : ℝ :=
  ∑ i ∈ Finset.Icc r n, expInfVar i ω / (i : ℝ) ^ 2

theorem infPartialTailSum_def (n r : ℕ) :
    infPartialTailSum n r = fun ω ↦ ∑ i ∈ Finset.Icc r n, expInfVar i ω / (i : ℝ) ^ 2 := by rfl

/-- Measurability of `infPartialTailSum n r`. -/
theorem measurable_infPartialTailSum (n r : ℕ) : Measurable (infPartialTailSum n r) := by
  rw [infPartialTailSum_def]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_expInfVar i).div_const _

/-- Reindexing identity $S_{n,r} = \sum_{i=1}^{n-r+1} X_i$ for $1 \le r \le n$. -/
theorem infPartialTailSum_eq_sum_infRescaledStep {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (ω : ExpInfSample) :
    infPartialTailSum n r ω = ∑ i ∈ Finset.Icc 1 (n - r + 1), infRescaledStep n i ω := by
  rw [infPartialTailSum_def]; symm
  refine Finset.sum_bij (fun i _ ↦ n - i + 1) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact ⟨n - j + 1, by simp; omega, by omega⟩)
    fun i hi ↦ by rw [Finset.mem_Icc] at hi; simp [infRescaledStep, hi.1, (by omega : i ≤ n)]

/-- Almost-sure non-negativity of `infPartialTailSum n r`. -/
theorem ae_nonneg_infPartialTailSum (n r : ℕ) :
    ∀ᵐ ω ∂expInfMeasure, 0 ≤ infPartialTailSum n r ω :=
  ae_nonneg_expInfVar_forall.mono fun _ h ↦ Finset.sum_nonneg fun i _ ↦
    div_nonneg (h i) (sq_nonneg _)

/-- Almost-sure monotonicity of `n ↦ infPartialTailSum n r` for $m \le n$. -/
theorem ae_mono_infPartialTailSum {r m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂expInfMeasure, infPartialTailSum m r ω ≤ infPartialTailSum n r ω :=
  ae_nonneg_expInfVar_forall.mono fun _ h ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun i _ _ ↦ div_nonneg (h i) (sq_nonneg _)

private lemma sum_fin_le_eq_sum_fin {n : ℕ} (k : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.1 ≤ k.1 then f j else 0) = ∑ j : Fin (k.1 + 1), f ⟨j.1, by omega⟩ := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by injection h))
    (fun j _ ↦ have := j.2; ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩) fun _ _ ↦ rfl

private lemma map_infRescaledStep_eq (n : ℕ) :
    expInfMeasure.map (fun ω (i : Fin n) ↦ infRescaledStep n (i.1 + 1) ω) =
      expIncrementMeasure n := by
  have hpi := (iIndepFun_infRescaledStep n).map_fun_eq_pi_map
    fun i : Fin n ↦ (measurable_infRescaledStep n (i.1 + 1)).aemeasurable
  change expInfMeasure.map (fun ω (i : Fin n) ↦ infRescaledStep n (i.1 + 1) ω) = _ at hpi
  rw [hpi, expIncrementMeasure_def]; refine congrArg Measure.pi (funext fun i ↦ ?_)
  rw [(hasLaw_infRescaledStep (n := n) (i := i.1 + 1) (by omega) i.2).map_eq,
    show n - (i.1 + 1) + 1 = n - i.1 by omega, Nat.cast_sub i.2.le]

/-- Joint equality in distribution of `(S_{n, n}, ..., S_{n, 1})` under `expInfMeasure` and
`(Y_1, ..., Y_n)` under `expResampleMeasure n`. -/
theorem identDistrib_infPartialTailSum_seq (n : ℕ) :
    IdentDistrib (fun ω (k : Fin n) ↦ infPartialTailSum n (n - k.1) ω)
      (fun ω' (k : Fin n) ↦ expMatchedCost (k.1 + 1) ω')
      expInfMeasure (expResampleMeasure n) := by
  let u : ExpInfSample → Fin n → ℝ := fun ω i ↦ infRescaledStep n (i.1 + 1) ω
  let v : ExpResampleSample n → Fin n → ℝ := fun ω' i ↦ expStep (i.1 + 1) ω'
  let cumSum : (Fin n → ℝ) → Fin n → ℝ := fun x k ↦ ∑ j : Fin n, if j.1 ≤ k.1 then x j else 0
  have huv : IdentDistrib u v expInfMeasure (expResampleMeasure n) :=
    ⟨(Measurable.of_eval fun i : Fin n ↦ measurable_infRescaledStep n (i.1 + 1)).aemeasurable,
      (Measurable.of_eval fun i : Fin n ↦ measurable_expStep (i.1 + 1)).aemeasurable, by
      rw [map_infRescaledStep_eq, show v = Prod.fst from by funext ω' i; simp [v, expStep_def],
        expResampleMeasure_def, measurePreserving_fst.map_eq]⟩
  rw [show (fun ω (k : Fin n) ↦ infPartialTailSum n (n - k.1) ω) = cumSum ∘ u from by
      funext ω k; rw [Function.comp_apply, infPartialTailSum_eq_sum_infRescaledStep (by omega)
        (Nat.sub_le n k.1), show n - (n - k.1) + 1 = k.1 + 1 by omega, sum_Icc_one_eq_sum_fin]
      exact (sum_fin_le_eq_sum_fin k (u ω)).symm,
    show (fun ω' (k : Fin n) ↦ expMatchedCost (k.1 + 1) ω') = cumSum ∘ v from by
      funext ω' k; rw [Function.comp_apply, expMatchedCost_def, sum_Icc_one_eq_sum_fin]
      exact (sum_fin_le_eq_sum_fin k (v ω')).symm]
  exact huv.comp (Measurable.of_eval fun k ↦ Finset.measurable_sum Finset.univ fun j _ ↦ by
    by_cases hj : j.1 ≤ k.1 <;> [simpa [hj] using measurable_pi_apply j; simp [hj]])

/-- Marginal equality in distribution $S_{n,r} \stackrel{d}{=} Y_{n-r+1}$ for $1 \le r \le n$. -/
theorem identDistrib_infPartialTailSum_expMatchedCost {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    IdentDistrib (infPartialTailSum n r) (expMatchedCost (n - r + 1))
      expInfMeasure (expResampleMeasure n) := by
  let k : Fin n := ⟨n - r, by omega⟩
  simpa [Function.comp_def, k, show n - (n - r) = r by omega] using
    (identDistrib_infPartialTailSum_seq n).comp (measurable_pi_apply k)

/-- Marginal equality in distribution $S_{n,r}^{1/d} \stackrel{d}{=} \widetilde{Y}_{n-r+1}$ for
$1 \le r \le n$. -/
theorem identDistrib_infPartialTailSum_rpow_weibullMatchedCost {n r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ n) (d : ℝ) :
    IdentDistrib (fun ω ↦ (infPartialTailSum n r ω) ^ (1 / d))
      (weibullMatchedCost d (n - r + 1)) expInfMeasure (expResampleMeasure n) := by
  rw [show weibullMatchedCost d (n - r + 1) =
      fun ω' : ExpResampleSample n ↦ (expMatchedCost (n - r + 1) ω') ^ (1 / d) from
    funext fun ω' ↦ weibullMatchedCost_def d _ ω']
  exact (identDistrib_infPartialTailSum_expMatchedCost hr1 hrn).comp (measurable_id.pow_const _)

/-- Distributional equality for any interval sum of reverse partial tail sums: for
$1 \le a \le b \le n$,
$\sum_{r=a}^b S_{n,r}^{1/d} \stackrel{d}{=} \sum_{k=n-b+1}^{n-a+1} \widetilde{Y}_k$. -/
theorem identDistrib_infPartialTailSum_rpow_sum_Icc {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbn : b ≤ n) (d : ℝ) :
    IdentDistrib (fun ω ↦ ∑ r ∈ Finset.Icc a b, (infPartialTailSum n r ω) ^ (1 / d))
      (fun ω' ↦ ∑ k ∈ Finset.Icc (n - b + 1) (n - a + 1), weibullMatchedCost d k ω')
      expInfMeasure (expResampleMeasure n) := by
  let g : (Fin n → ℝ) → ℝ := fun y ↦
    ∑ r ∈ Finset.Icc a b, (if hr : 1 ≤ r ∧ r ≤ n then y ⟨n - r, by omega⟩ else 0) ^ (1 / d)
  rw [show (fun ω ↦ ∑ r ∈ Finset.Icc a b, (infPartialTailSum n r ω) ^ (1 / d)) =
      g ∘ fun ω (k : Fin n) ↦ infPartialTailSum n (n - k.1) ω from
      funext fun ω ↦ (Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        simp [ha.trans hr.1, hr.2.trans hbn, show n - (n - r) = r by omega]).symm,
    show (fun ω' ↦ ∑ k ∈ Finset.Icc (n - b + 1) (n - a + 1), weibullMatchedCost d k ω') =
      g ∘ fun (ω' : ExpResampleSample n) (k : Fin n) ↦ expMatchedCost (k.1 + 1) ω' from
      funext fun ω' ↦ (Finset.sum_bij (fun r _ ↦ n - r + 1)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; have := hr.2.trans hbn; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          rw [Finset.mem_Icc] at hr₁ hr₂; have := hr₁.2.trans hbn; have := hr₂.2.trans hbn; omega)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk; exact ⟨n - k + 1, by simp; omega, by omega⟩)
        fun r hr ↦ by rw [Finset.mem_Icc] at hr; simp [ha.trans hr.1, hr.2.trans hbn,
          weibullMatchedCost_def]).symm]
  exact (identDistrib_infPartialTailSum_seq n).comp (Finset.measurable_sum _ fun r _ ↦ by
    by_cases hr : 1 ≤ r ∧ r ≤ n <;> [simpa [hr] using (measurable_pi_apply _).pow_const (1 / d);
      simp [hr]])

/-- Coupled total Weibull$(d)$ matching cost $\sum_{r=1}^n S_{n,r}^{1/d}$ on `ExpInfSample`. -/
noncomputable def infTotalWeibullCost (d : ℝ) (n : ℕ) (ω : ExpInfSample) : ℝ :=
  ∑ r ∈ Finset.Icc 1 n, (infPartialTailSum n r ω) ^ (1 / d)

theorem infTotalWeibullCost_def (d : ℝ) (n : ℕ) :
    infTotalWeibullCost d n = fun ω ↦ ∑ r ∈ Finset.Icc 1 n, (infPartialTailSum n r ω) ^ (1 / d) :=
  by rfl

@[simp] theorem infTotalWeibullCost_zero (d : ℝ) (ω : ExpInfSample) :
    infTotalWeibullCost d 0 ω = 0 := by simp [infTotalWeibullCost]

/-- Measurability of `infTotalWeibullCost d n`. -/
theorem measurable_infTotalWeibullCost (d : ℝ) (n : ℕ) : Measurable (infTotalWeibullCost d n) := by
  rw [infTotalWeibullCost_def]
  exact Finset.measurable_sum _ fun r _ ↦ (measurable_infPartialTailSum n r).pow_const (1 / d)

/-- Equality in distribution between `infTotalWeibullCost d n` on `expInfMeasure` and
$\sum_{k=1}^n \widetilde{Y}_k$ on `expResampleMeasure n`. -/
theorem identDistrib_infTotalWeibullCost_sum_weibullMatchedCost (d : ℝ) (n : ℕ) :
    IdentDistrib (infTotalWeibullCost d n)
      (fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω')
      expInfMeasure (expResampleMeasure n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show infTotalWeibullCost d 0 = fun _ ↦ 0 from funext (infTotalWeibullCost_zero d),
      show (fun ω' : ExpResampleSample 0 ↦ ∑ k ∈ Finset.Icc 1 0, weibullMatchedCost d k ω') =
        fun _ ↦ 0 from funext fun _ ↦ by simp]
    exact ⟨aemeasurable_const, aemeasurable_const, by
      simp only [Measure.map_const, measure_univ, one_smul]⟩
  · simpa [infTotalWeibullCost_def, show n - n + 1 = 1 by omega, show n - 1 + 1 = n by omega] using
      identDistrib_infPartialTailSum_rpow_sum_Icc (n := n) le_rfl hn le_rfl d

/-- Equality in distribution between `infTotalWeibullCost d n` on `expInfMeasure` and
`totalMatchingCost` on `bipartiteCostMeasure (weibullMeasure d 1) n` for $d > 0$. -/
theorem identDistrib_infTotalWeibullCost_totalMatchingCost {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IdentDistrib (infTotalWeibullCost d n) totalMatchingCost
      expInfMeasure (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) :=
  (identDistrib_infTotalWeibullCost_sum_weibullMatchedCost d n).trans
    (identDistrib_totalMatchingCost_weibullMeasure hd n).symm

/-! ### Section 3: Infinite Tail Sums $T_r$, $L^2$ Integrability, and Dominated Convergence -/

private noncomputable def tailTerm (r i : ℕ) (ω : ExpInfSample) : ℝ :=
  if r ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0

private lemma measurable_tailTerm (r i : ℕ) : Measurable (tailTerm r i) := by
  unfold tailTerm
  split_ifs <;> [exact (measurable_expInfVar i).div_const _; exact measurable_const]

/-- Infinite tail sum $T_r = \sum_{i=r}^\infty E_i / i^2$ (with $i \ge 1$) on `ExpInfSample`. -/
noncomputable def infTailSum (r : ℕ) (ω : ExpInfSample) : ℝ :=
  ∑' i : ℕ, if r ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0

theorem infTailSum_def (r : ℕ) :
    infTailSum r = fun ω ↦ ∑' i : ℕ, if r ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0 :=
  by rfl

/-- Measurability of `infTailSum r`. -/
theorem measurable_infTailSum (r : ℕ) : Measurable (infTailSum r) := by
  let P : ℕ → ExpInfSample → ℝ := fun N ω ↦ ∑ i ∈ Finset.range N, tailTerm r i ω
  let A : Set ExpInfSample := {ω | Summable fun i ↦ tailTerm r i ω}
  have hA_m : MeasurableSet A := by
    rw [show A = ⋃ M : ℕ, ⋂ N : ℕ, {ω | ∑ i ∈ Finset.range N, ‖tailTerm r i ω‖ ≤ (M : ℝ)} from by
      ext ω; simp only [A, mem_ofPred_eq, mem_iUnion, mem_iInter]; rw [← summable_norm_iff]
      refine ⟨fun h ↦ ?_, fun ⟨M, hM⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hM⟩
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' i, ‖tailTerm r i ω‖)
      exact ⟨M, fun N ↦ (h.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hM⟩]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ measurableSet_le
      (Finset.measurable_sum (Finset.range N) fun i _ ↦ (measurable_tailTerm r i).norm)
      measurable_const
  refine measurable_of_tendsto_metrizable (f := fun N ↦ A.indicator (P N))
    (fun N ↦ (Finset.measurable_sum (Finset.range N) fun i _ ↦ measurable_tailTerm r i).indicator
      hA_m) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ A
  · exact (hω.hasSum.tendsto_sum_nat : Tendsto (fun N ↦ P N ω) atTop (𝓝 (infTailSum r ω))).congr
      fun N ↦ (Set.indicator_of_mem hω (P N)).symm
  · rw [show infTailSum r ω = 0 from tsum_eq_zero_of_not_summable hω]
    exact tendsto_const_nhds.congr fun N ↦ (Set.indicator_of_notMem hω (P N)).symm

/-- Almost-sure summability of the series defining `infTailSum r`. -/
theorem ae_summable_infTailSum (r : ℕ) :
    ∀ᵐ ω ∂expInfMeasure, Summable fun i : ℕ ↦
      if r ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm (i : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (expInfVar i ω / (i : ℝ) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_expInfVar i).div_const _)
  have hsum_m : Measurable fun ω ↦ ∑' i : ℕ, ENNReal.ofReal (expInfVar i ω / (i : ℝ) ^ 2) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun k ↦ Finset.measurable_sum _ fun i _ ↦ hm i
  have hlint : ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (expInfVar i ω / (i : ℝ) ^ 2) ∂expInfMeasure < ∞ := by
    rw [lintegral_tsum fun i ↦ (hm i).aemeasurable, show (fun i : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
        (expInfVar i ω / (i : ℝ) ^ 2) ∂expInfMeasure) =
        fun i : ℕ ↦ ENNReal.ofReal (1 / (i : ℝ) ^ 2) from funext fun i ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | _
      · simp
      · rw [← ofReal_integral_eq_lintegral_ofReal (((hasLaw_expInfVar i).integrable
            ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable
              one_le_two)).div_const _)
            ((ae_pos_expInfVar i).mono fun _ h ↦ div_nonneg h.le (sq_nonneg _)),
          integral_div, (hasLaw_expInfVar i).integral_eq,
          TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hasSum_zeta_two.summable]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_pos_expInfVar_forall, ae_lt_top hsum_m hlint.ne] with ω hpos hlt
  let a : ℕ → ℝ≥0 := fun i ↦ ⟨expInfVar i ω / (i : ℝ) ^ 2, div_nonneg (hpos i).le (sq_nonneg _)⟩
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp ((funext fun i ↦
    (ENNReal.ofReal_eq_coe_nnreal (div_nonneg (hpos i).le (sq_nonneg _))).symm :
      (fun i ↦ (a i : ℝ≥0∞)) = _) ▸ hlt.ne))).of_nonneg_of_le
    (fun i ↦ by split_ifs <;> [exact div_nonneg (hpos i).le (sq_nonneg _); exact le_rfl])
    fun i ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg (hpos i).le (sq_nonneg _)]

/-- Almost-sure strict positivity of `infTailSum r` for all $r \in \mathbb{N}$. -/
theorem ae_pos_infTailSum (r : ℕ) : ∀ᵐ ω ∂expInfMeasure, 0 < infTailSum r ω := by
  filter_upwards [ae_pos_expInfVar_forall, ae_summable_infTailSum r] with ω hpos hsum
  refine hsum.tsum_pos
    (fun i ↦ by split_ifs <;> [exact div_nonneg (hpos i).le (sq_nonneg _); exact le_rfl])
    (max r 1) ?_
  simp only [le_max_left, le_max_right, and_self, ↓reduceIte]
  exact div_pos (hpos (max r 1)) (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))

/-- Almost-sure non-negativity of `infTailSum r`. -/
theorem ae_nonneg_infTailSum (r : ℕ) : ∀ᵐ ω ∂expInfMeasure, 0 ≤ infTailSum r ω :=
  (ae_pos_infTailSum r).mono fun _ h ↦ h.le

/-- Almost-sure domination $S_{n,r} \le T_r$ for all $n, r \in \mathbb{N}$. -/
theorem ae_infPartialTailSum_le_infTailSum (n r : ℕ) :
    ∀ᵐ ω ∂expInfMeasure, infPartialTailSum n r ω ≤ infTailSum r ω := by
  filter_upwards [ae_pos_expInfVar_forall, ae_summable_infTailSum r] with ω hpos hsum
  rw [show infPartialTailSum n r ω = ∑ i ∈ Finset.Icc r n,
      if r ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0 from
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rcases eq_or_ne i 0 with rfl | hne <;> [simp; simp [hi.1, Nat.one_le_iff_ne_zero.mpr hne]],
    infTailSum]
  exact hsum.sum_le_tsum _ fun i _ ↦ by
    split_ifs <;> [exact div_nonneg (hpos i).le (sq_nonneg _); exact le_rfl]

/-- Almost-sure convergence $S_{n,r} \to T_r$ as $n \to \infty$ for every fixed $r$. -/
theorem ae_tendsto_infPartialTailSum (r : ℕ) :
    ∀ᵐ ω ∂expInfMeasure,
      Tendsto (fun n : ℕ ↦ infPartialTailSum n r ω) atTop (𝓝 (infTailSum r ω)) := by
  filter_upwards [ae_summable_infTailSum r] with ω hsum
  refine (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  rw [Function.comp_apply, infPartialTailSum, ← (by ext i; simp; omega :
    (Finset.range (n + 1)).filter (r ≤ ·) = Finset.Icc r n), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rcases eq_or_ne i 0 with rfl | hne <;> [simp; simp [Nat.one_le_iff_ne_zero.mpr hne]]

/-- Almost-sure monotonicity $T_r \le T_1$ for all $r \in \mathbb{N}$. -/
theorem ae_infTailSum_le_one (r : ℕ) :
    ∀ᵐ ω ∂expInfMeasure, infTailSum r ω ≤ infTailSum 1 ω := by
  filter_upwards [ae_pos_expInfVar_forall, ae_summable_infTailSum r,
    ae_summable_infTailSum 1] with ω hpos hsumr hsum1
  refine hsumr.tsum_le_tsum (fun i ↦ by
    split_ifs <;> first | exact le_rfl | exact div_nonneg (hpos i).le (sq_nonneg _) | omega) hsum1

/-- Splitting identity $T_1 = E_1 + T_2$ almost everywhere under `expInfMeasure`. -/
theorem infTailSum_one_eq_add_two :
    ∀ᵐ ω ∂expInfMeasure, infTailSum 1 ω = expInfVar 1 ω + infTailSum 2 ω := by
  filter_upwards [ae_summable_infTailSum 1, ae_summable_infTailSum 2] with ω h1 h2
  rw [infTailSum, ← h1.sum_add_tsum_nat_add 2, infTailSum, ← h2.sum_add_tsum_nat_add 2,
    show (∑ i ∈ Finset.range 2, if 1 ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0) =
      expInfVar 1 ω by simp [Finset.sum_range_succ],
    show (∑ i ∈ Finset.range 2, if 2 ≤ i ∧ 1 ≤ i then expInfVar i ω / (i : ℝ) ^ 2 else 0) =
      0 by simp [Finset.sum_range_succ], zero_add]
  exact congrArg (expInfVar 1 ω + ·)
    (tsum_congr fun i ↦ by simp [show 1 ≤ i + 2 by omega, show 2 ≤ i + 2 by omega])

/-- Almost-sure lower bound $E_1 \le T_1$ under `expInfMeasure`. -/
theorem ae_expInfVar_one_le_infTailSum_one :
    ∀ᵐ ω ∂expInfMeasure, expInfVar 1 ω ≤ infTailSum 1 ω := by
  filter_upwards [infTailSum_one_eq_add_two, ae_nonneg_infTailSum 2] with ω heq h2; linarith

/-- Independence of $E_1$ from all coordinates $(E_i)_{i \ge 2}$ under `expInfMeasure`. -/
theorem indepFun_expInfVar_one_domRestrict_ge_two :
    IndepFun (expInfVar 1) (fun ω : ExpInfSample ↦ Set.domRestrict {i : ℕ | 2 ≤ i} ω)
      expInfMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ expMeasure 1)
    (Set.disjoint_left.mpr fun i hi1 hi2 ↦ by simp at hi1 hi2; omega)).comp
    (measurable_pi_apply (⟨1, rfl⟩ : ↥({1} : Set ℕ))) measurable_id

/-- Square-integrability $\mathbb{E}[T_r^2] < \infty$ for all $r \in \mathbb{N}$. -/
theorem memLp_two_infTailSum (r : ℕ) : MemLp (infTailSum r) 2 expInfMeasure := by
  have hmem_one : MemLp (infTailSum 1) 2 expInfMeasure := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let C : ℝ≥0∞ := eLpNorm (id : ℝ → ℝ) 2 (expMeasure 1)
    have hterm_norm (i : ℕ) :
        eLpNorm (tailTerm 1 i) 2 expInfMeasure ≤ ENNReal.ofReal (1 / (i : ℝ) ^ 2) * C := by
      rcases eq_or_ne i 0 with rfl | hne
      · rw [show tailTerm 1 0 =
        0 from funext fun _ ↦ by simp [tailTerm], eLpNorm_zero]; exact zero_le
      · rw [show tailTerm 1 i = (1 / (i : ℝ) ^ 2) • expInfVar i from
            funext fun _ ↦ by simp [tailTerm, Nat.one_le_iff_ne_zero.mpr hne, div_eq_inv_mul],
          eLpNorm_const_smul, (⟨(measurable_expInfVar i).aemeasurable, measurable_id.aemeasurable,
            by simpa using (hasLaw_expInfVar i).map_eq⟩ : IdentDistrib (expInfVar i) id
              expInfMeasure (expMeasure 1)).eLpNorm_eq 2,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    let S : ℕ → ExpInfSample → ℝ := fun N ω ↦ ∑ i ∈ Finset.range N, tailTerm 1 i ω
    have hS_lint (N : ℕ) : ∫⁻ ω, ‖S N ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure ≤
        (ENNReal.ofReal (Real.pi ^ 2 / 6) * C) ^ (2 : ℝ) := by
      have hle := ((show S N = ∑ i ∈ Finset.range N, tailTerm 1 i from funext fun _ ↦ by simp [S]) ▸
        eLpNorm_sum_le (μ := expInfMeasure) (f := tailTerm 1) (s := Finset.range N) (p := 2)
          (by norm_num)).trans (Finset.sum_le_sum fun i _ ↦ hterm_norm i)
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hle
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' two_pos,
        show eLpNorm' (S N) 2 expInfMeasure = eLpNorm (S N) 2 expInfMeasure by simpa using
          (eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Finset.measurable_sum _ fun i _ ↦
            measurable_tailTerm 1 i).aestronglyMeasurable).symm]
      exact ENNReal.rpow_le_rpow (hle.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        (hasSum_zeta_two.tsum_eq ▸ hasSum_zeta_two.summable.sum_le_tsum _ fun _ _ ↦ by
          positivity)) zero_le)) (by positivity)
    have hfatou : ∫⁻ ω, ‖infTailSum 1 ω‖ₑ ^ (2 : ℝ) ∂expInfMeasure ≤
        (ENNReal.ofReal (Real.pi ^ 2 / 6) * C) ^ (2 : ℝ) :=
      (lintegral_congr_ae ((ae_summable_infTailSum 1).mono fun _ hsum ↦
        ((ENNReal.continuous_rpow_const.tendsto _).comp (continuous_eNorm.continuousAt.tendsto.comp
          hsum.hasSum.tendsto_sum_nat)).liminf_eq.symm)).trans_le ((lintegral_liminf_le fun N ↦
        (Finset.measurable_sum _ fun i _ ↦ measurable_tailTerm 1 i).eNorm.pow_const _).trans
        (Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hS_lint)))
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (measurable_infTailSum 1).aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat] using hfatou.trans_lt (ENNReal.rpow_lt_top_of_nonneg
      (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (TauCeti.Probability.memLp_id_expMeasure one_pos).eLpNorm_lt_top.ne))
  refine hmem_one.mono' (measurable_infTailSum r).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_infTailSum r, ae_infTailSum_le_one r] with ω hr hle
  rwa [Real.norm_of_nonneg hr]

private lemma rpow_le_sq_add_one {x q : ℝ} (hx : 0 ≤ x) (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    x ^ q ≤ x ^ 2 + 1 := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hq0).trans (by linarith [sq_nonneg x])
  · exact (Real.rpow_le_rpow_of_exponent_le hx1.le hq2).trans (by rw [Real.rpow_two]; linarith)

/-- Square-integrability $\mathbb{E}[T_r^{2/d}] < \infty$ for $d > 1$ and all $r \in \mathbb{N}$. -/
theorem memLp_two_infTailSum_rpow {d : ℝ} (hd : 1 < d) (r : ℕ) :
    MemLp (fun ω ↦ (infTailSum r ω) ^ (1 / d)) 2 expInfMeasure := by
  refine (memLp_two_iff_integrable_sq ((measurable_infTailSum r).pow_const
    _).aestronglyMeasurable).mpr (((memLp_two_infTailSum r).integrable_sq.add
      (integrable_const (1 : ℝ))).mono' (((measurable_infTailSum r).pow_const _).pow_const
        2).aestronglyMeasurable ?_)
  filter_upwards [ae_nonneg_infTailSum r] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_natCast ((infTailSum r ω) ^ (1 / d)) 2,
    ← Real.rpow_mul hω, one_div_mul_eq_div]
  exact rpow_le_sq_add_one hω (by positivity) (div_le_self zero_le_two hd.le)

/-- Dominated convergence $\mathbb{E}[S_{n,r}^{p/d}] \to \mathbb{E}[T_r^{p/d}]$ for
$1 \le p \le 2$ and $d > 1$. -/
theorem tendsto_integral_infPartialTailSum_rpow {p d : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hd : 1 < d) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (infPartialTailSum n r ω) ^ (p / d) ∂expInfMeasure) atTop
      (𝓝 (∫ ω, (infTailSum r ω) ^ (p / d) ∂expInfMeasure)) := by
  have hd0 : 0 < d := by linarith
  have hpd0 : 0 ≤ p / d := div_nonneg (by linarith) hd0.le
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ (infTailSum 1 ω) ^ 2 + 1)
    (fun n ↦ ((measurable_infPartialTailSum n r).pow_const _).aestronglyMeasurable)
    ((memLp_two_infTailSum 1).integrable_sq.add (integrable_const (1 : ℝ))) (fun n ↦ ?_) ?_
  · filter_upwards [ae_nonneg_infPartialTailSum n r, ae_infPartialTailSum_le_infTailSum n r,
      ae_infTailSum_le_one r, ae_nonneg_infTailSum 1] with ω hS0 hST hT1 h10
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hS0 _)]
    exact (Real.rpow_le_rpow hS0 (hST.trans hT1) hpd0).trans (rpow_le_sq_add_one h10 hpd0
      ((div_le_div_of_nonneg_right hp2 hd0.le).trans (div_le_self zero_le_two hd.le)))
  · filter_upwards [ae_tendsto_infPartialTailSum r] with ω hω
    exact (Real.continuous_rpow_const hpd0).continuousAt.tendsto.comp hω

/-- Variance convergence $\mathrm{Var}(S_{n,r}^{1/d}) \to \mathrm{Var}(T_r^{1/d})$ for
$d > 1$ and $r \in \mathbb{N}$. -/
theorem tendsto_variance_infPartialTailSum_rpow {d : ℝ} (hd : 1 < d) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ Var[fun ω ↦ (infPartialTailSum n r ω) ^ (1 / d); expInfMeasure]) atTop
      (𝓝 (Var[fun ω ↦ (infTailSum r ω) ^ (1 / d); expInfMeasure])) := by
  have hmem_S (n : ℕ) : MemLp (fun ω ↦ (infPartialTailSum n r ω) ^ (1 / d)) 2 expInfMeasure := by
    refine (memLp_two_infTailSum_rpow hd r).mono'
      ((measurable_infPartialTailSum n r).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_infPartialTailSum n r, ae_infPartialTailSum_le_infTailSum n r]
      with ω hS0 hST
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hS0 _)]
    exact Real.rpow_le_rpow hS0 hST (by positivity)
  have hvar_eq (f : ExpInfSample → ℝ) (hf0 : ∀ᵐ ω ∂expInfMeasure, 0 ≤ f ω)
      (hmf : MemLp (fun ω ↦ (f ω) ^ (1 / d)) 2 expInfMeasure) :
      Var[fun ω ↦ (f ω) ^ (1 / d); expInfMeasure] =
        (∫ ω, (f ω) ^ (2 / d) ∂expInfMeasure) - (∫ ω, (f ω) ^ (1 / d) ∂expInfMeasure) ^ 2 := by
    rw [variance_eq_sub hmf]; congr 1
    exact integral_congr_ae (hf0.mono fun ω hω ↦ by
      rw [Pi.pow_apply, ← Real.rpow_natCast ((f ω) ^ (1 / d)) 2, ← Real.rpow_mul hω,
        one_div_mul_eq_div]; norm_num)
  simp_rw [fun n ↦ hvar_eq _ (ae_nonneg_infPartialTailSum n r) (hmem_S n),
    hvar_eq _ (ae_nonneg_infTailSum r) (memLp_two_infTailSum_rpow hd r)]
  exact (tendsto_integral_infPartialTailSum_rpow (by norm_num) le_rfl hd r).sub
    ((tendsto_integral_infPartialTailSum_rpow le_rfl (by norm_num) hd r).pow 2)

/-- $L^2$ convergence $\mathbb{E}[(S_{n,r}^{1/d} - T_r^{1/d})^2] \to 0$ as $n \to \infty$ for
$d > 1$ and $r \in \mathbb{N}$. -/
theorem tendsto_integral_sq_sub_infTailSum_rpow {d : ℝ} (hd : 1 < d) (r : ℕ) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, ((infPartialTailSum n r ω) ^ (1 / d) - (infTailSum r ω) ^ (1 / d)) ^ 2 ∂expInfMeasure)
      atTop (𝓝 0) := by
  have h1d : 0 ≤ 1 / d := by positivity
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun n ω ↦ ((infPartialTailSum n r ω) ^ (1 / d) - (infTailSum r ω) ^ (1 / d)) ^ 2)
    (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ ((infTailSum 1 ω) ^ (1 / d)) ^ 2)
    (fun n ↦ (((measurable_infPartialTailSum n r).pow_const (1 / d)).sub
      ((measurable_infTailSum r).pow_const (1 / d))).pow_const 2 |>.aestronglyMeasurable)
    (memLp_two_infTailSum_rpow hd 1).integrable_sq (fun n ↦ by
      filter_upwards [ae_nonneg_infPartialTailSum n r, ae_infPartialTailSum_le_infTailSum n r,
        ae_nonneg_infTailSum r, ae_infTailSum_le_one r] with ω hS0 hST hT0 hT1
      rw [Real.norm_of_nonneg (sq_nonneg _), show ((infPartialTailSum n r ω) ^ (1 / d) -
          (infTailSum r ω) ^ (1 / d)) ^ 2 = ((infTailSum r ω) ^ (1 / d) -
            (infPartialTailSum n r ω) ^ (1 / d)) ^ 2 by ring]
      have hS_le := Real.rpow_le_rpow hS0 hST h1d; have hT_le := Real.rpow_le_rpow hT0 hT1 h1d
      exact sq_le_sq' (by linarith [sub_nonneg.mpr hS_le, Real.rpow_nonneg hS0 (1 / d), hS_le,
        hT_le]) (by linarith [Real.rpow_nonneg hS0 (1 / d), hT_le]))
    (by filter_upwards [ae_tendsto_infPartialTailSum r] with ω hω
        simpa using (((Real.continuous_rpow_const h1d).continuousAt.tendsto.comp hω).sub
          (tendsto_const_nhds (x := (infTailSum r ω) ^ (1 / d)))).pow 2)

/-! ### Section 4: Finite-Variance Stable Distributions are Gaussian -/

/-- Stable distribution predicate matching Footnote 1 of `arXiv:2510.22701v2`: for every
$n \ge 2$, there exist $a > 0$ and $b \in \mathbb{R}$ such that the sum of $n$ independent copies
of $X$ has the same distribution as $a X + b$. -/
def HasStableDistribution {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ a b : ℝ, 0 < a ∧
    IdentDistrib (fun y : Fin n → ℝ ↦ ∑ i, y i) (fun ω ↦ a * X ω + b)
      (Measure.pi fun _ : Fin n ↦ P.map X) P

theorem hasStableDistribution_iff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    HasStableDistribution X P ↔
      ∀ n : ℕ, 2 ≤ n → ∃ a b : ℝ, 0 < a ∧
        IdentDistrib (fun y : Fin n → ℝ ↦ ∑ i, y i) (fun ω ↦ a * X ω + b)
          (Measure.pi fun _ : Fin n ↦ P.map X) P := by rfl

/-- Any finite-variance random variable with a stable distribution has a Gaussian law (`IsGaussian`,
used in Theorem 1.4 `\label{Tng}`). -/
theorem isGaussian_of_memLp_of_hasStableDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hstable : HasStableDistribution X P) : IsGaussian (P.map X) := by
  by_cases hv : Var[X; P] = 0
  · rw [Measure.map_congr (ae_eq_integral_of_variance_eq_zero hX hv), Measure.map_const,
      measure_univ, one_smul]; infer_instance
  · have hμ_prob := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P.map X
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun i z ↦ z i
    have hZ_indep : iIndepFun Z Q := TauCeti.Probability.iIndepFun_eval_infinitePi _
    have hZ_ident (i : ℕ) : IdentDistrib (Z i) (Z 0) Q Q :=
      Measure.identDistrib_eval_infinitePi (P.map X) i 0
    have hZ0_X : IdentDistrib (Z 0) X Q P :=
      have h0 := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.map X) 0).hasLaw
      ⟨h0.aemeasurable, hX.aemeasurable, h0.map_eq⟩
    have hZ0_mem : MemLp (Z 0) 2 Q := hZ0_X.symm.memLp_snd hX
    have hnorm_id (n : ℕ) (hn : 2 ≤ n) :
        IdentDistrib (fun z : ℕ → ℝ ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Z k z - n * Q[Z 0]))
          (fun ω ↦ X ω - P[X]) Q P := by
      obtain ⟨a, b, ha_pos, hstab⟩ := hstable n hn
      let restr : (ℕ → ℝ) → Fin n → ℝ := fun z i ↦ z i.1
      have hrestr_m : Measurable restr := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
      have hsum_m : Measurable (fun y : Fin n → ℝ ↦ ∑ i, y i) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      have hid_S : IdentDistrib (fun z ↦ ∑ k ∈ Finset.range n, Z k z) (fun ω ↦ a * X ω +
        b) Q P := by
        rw [show (fun z : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, Z k z) = (fun y : Fin n → ℝ ↦ ∑ i, y i) ∘
            restr from funext fun z ↦ (Fin.sum_univ_eq_sum_range (fun k ↦ z k) n).symm]
        refine IdentDistrib.trans ⟨(hsum_m.comp hrestr_m).aemeasurable, hsum_m.aemeasurable, ?_⟩
          hstab
        rw [← Measure.map_map hsum_m hrestr_m,
          (hZ_indep.precomp Fin.val_injective).map_fun_eq_pi_map
            fun i ↦ (measurable_pi_apply i.1).aemeasurable]
        exact congrArg (Measure.map _) (congrArg Measure.pi (funext fun i ↦
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.map X) i.1).hasLaw.map_eq))
      have ha_eq : a = √(n : ℝ) := by
        have hv_eq := hid_S.variance_eq
        rw [show (fun z ↦ ∑ k ∈ Finset.range n, Z k z) = ∑ k ∈ Finset.range n, Z k from
            funext fun _ ↦ by simp, IndepFun.variance_sum (fun k _ ↦
            (hZ_ident k).symm.memLp_snd hZ0_mem) (fun i _ j _ hij ↦ hZ_indep.indepFun hij),
          variance_add_const (hX.aestronglyMeasurable.const_mul a) b, variance_const_mul] at hv_eq
        simp_rw [fun k ↦ (hZ_ident k).variance_eq, hZ0_X.variance_eq, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul] at hv_eq
        rw [← Real.sqrt_sq ha_pos.le, mul_right_cancel₀ hv hv_eq.symm]
      have hb_eq : b = (n : ℝ) * P[X] - a * P[X] := by
        have hi_eq := hid_S.integral_eq
        rw [integral_finsetSum _ fun k _ ↦ ((hZ_ident k).symm.memLp_snd hZ0_mem).integrable
            one_le_two, integral_add ((hX.integrable one_le_two).const_mul a)
            (integrable_const b), integral_const_mul, integral_const, probReal_univ, one_smul]
          at hi_eq
        simp_rw [fun k ↦ (hZ_ident k).integral_eq, hZ0_X.integral_eq, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul] at hi_eq; linarith
      rw [show (fun z ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Z k z - n * Q[Z 0])) =
          (fun x ↦ (√(n : ℝ))⁻¹ * (x - (n : ℝ) * Q[Z 0])) ∘
            fun z ↦ ∑ k ∈ Finset.range n, Z k z from rfl,
        ← show ((fun x ↦ (√(n : ℝ))⁻¹ * (x - (n : ℝ) * Q[Z 0])) ∘ fun ω ↦ a * X ω + b) =
            fun ω ↦ X ω - P[X] from funext fun ω ↦ by
          have hsqn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          rw [Function.comp_apply, hZ0_X.integral_eq, hb_eq, ha_eq]; field_simp [hsqn]; ring]
      exact hid_S.comp ((measurable_id.sub measurable_const).const_mul (√(n : ℝ))⁻¹)
    rw [show P.map X = (P.map (fun ω ↦ X ω - P[X])).map (fun y ↦ y + P[X]) by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_add_const _).aemeasurable
          (hX.aemeasurable.sub_const _)]
        congr 1; funext ω; dsimp; ring,
      show P.map (fun ω ↦ X ω - P[X]) = gaussianReal 0 Var[X; P].toNNReal by
        simpa [hZ0_X.variance_eq] using tendstoInDistribution_unique _ (⟨fun n ↦
          ((Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).sub
            measurable_const).const_mul _ |>.aemeasurable, hX.aemeasurable.sub aemeasurable_const,
          Tendsto.congr' (by
            filter_upwards [eventually_ge_atTop 2] with n hn
            exact Subtype.ext (hnorm_id n hn).map_eq.symm) tendsto_const_nhds⟩ :
          TendstoInDistribution (fun (n : ℕ) (z : ℕ → ℝ) ↦ (√(n : ℝ))⁻¹ *
            (∑ k ∈ Finset.range n, Z k z - n * Q[Z 0])) atTop (fun ω ↦ X ω - P[X]) (fun _ ↦ Q) P)
          (tendstoInDistribution_inv_sqrt_mul_sum_sub (P := Q) (P' := gaussianReal 0
            Var[Z 0; Q].toNNReal) (X := Z) (Y := id) HasLaw.id hZ0_mem hZ_indep hZ_ident),
      gaussianReal_map_add_const, zero_add]; infer_instance

private lemma pi_sum_stableMeasure_eq {α β : ℝ} (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1)
    (s : ℝ≥0) (m : ℝ) : ∀ n : ℕ, 1 ≤ n →
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.stableMeasure α β s m).map
          (fun y : Fin n → ℝ ↦ ∑ i, y i) =
        TauCeti.Probability.stableMeasure α β (‖(n : ℝ) ^ (1 / α)‖₊ * s)
          ((n : ℝ) * TauCeti.Probability.stableS1Location α β s m -
            TauCeti.Probability.stableS1Location α β (‖(n : ℝ) ^ (1 / α)‖₊ * s) 0) := by
  have hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ s m
  intro n hn; induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_add, Nat.cast_one, Real.one_rpow, nnNorm_one, one_mul,
        show (1 : ℝ) * TauCeti.Probability.stableS1Location α β s m -
          TauCeti.Probability.stableS1Location α β s 0 = m by
          rw [one_mul, TauCeti.Probability.stableS1Location_eq_add α β s m]; ring,
        show (fun y : Fin 1 → ℝ ↦ ∑ i, y i) = MeasurableEquiv.funUnique (Fin 1) ℝ from
          funext fun y ↦ by simp [MeasurableEquiv.funUnique]]
      exact (measurePreserving_funUnique _ (Fin 1)).map_eq
    · let μ := TauCeti.Probability.stableMeasure α β s m
      have hm_sum : Measurable (fun u : Fin k → ℝ ↦ ∑ i, u i) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      rw [show (Measure.pi fun _ : Fin (k + 1) ↦ μ).map (fun y ↦ ∑ i, y i) =
          μ ∗ ((Measure.pi fun _ : Fin k ↦ μ).map (fun u ↦ ∑ i, u i)) from by
        rw [show (fun y : Fin (k + 1) → ℝ ↦ ∑ i, y i) = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
            Prod.map id (fun u : Fin k → ℝ ↦ ∑ i, u i) ∘
            MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0 from funext fun y ↦ by
              simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail],
          ← Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2)
            ((measurable_id.prodMap hm_sum).comp (MeasurableEquiv.piFinSuccAbove _ 0).measurable),
          ← Measure.map_map (measurable_id.prodMap hm_sum)
            (MeasurableEquiv.piFinSuccAbove _ 0).measurable,
          (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).map_eq,
          ← Measure.map_prod_map _ _ measurable_id hm_sum, Measure.map_id]; rfl, ih hk]
      let sk : ℝ≥0 := ‖(k : ℝ) ^ (1 / α)‖₊ * s
      let sn : ℝ≥0 := ‖((k + 1 : ℕ) : ℝ) ^ (1 / α)‖₊ * s
      have hpow (t : ℕ) : (‖(t : ℝ) ^ (1 / α)‖₊ * s : ℝ≥0) ^ α = (t : ℝ) * (s : ℝ) ^ α := by
        have hnn : 0 ≤ (t : ℝ) ^ (1 / α) := by positivity
        simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg hnn]
        rw [Real.mul_rpow hnn (NNReal.coe_nonneg s), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hα.1.ne', Real.rpow_one]
      refine TauCeti.Probability.stableMeasure_conv_stableMeasure_of_eq hα hβ hβ hβ
        (by rw [hpow (k + 1), hpow k]; push_cast; ring)
        (by rw [hpow (k + 1), hpow k]; push_cast; ring) ?_
      rw [TauCeti.Probability.stableS1Location_eq_add α β sn,
        TauCeti.Probability.stableS1Location_eq_add α β sk]; dsimp only [sn, sk]; push_cast; ring

/-- Any random variable with a valid scalar stable law (`0 < α ≤ 2`, `|β| ≤ 1`) satisfies
`HasStableDistribution`. -/
theorem hasStableDistribution_of_hasLaw_stableMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {α β : ℝ} {s : ℝ≥0} {m : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hβ : |β| ≤ 1) (hX : HasLaw X (TauCeti.Probability.stableMeasure α β s m) P) :
    HasStableDistribution X P := by
  intro n hn; have hα : α ∈ Set.Ioc 0 2 := ⟨hα0, hα2⟩
  have := TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ s m
  have := hX.isProbabilityMeasure
  let a : ℝ := (n : ℝ) ^ (1 / α); have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  let sn : ℝ≥0 := ‖a‖₊ * s; let mn : ℝ := (n : ℝ) * TauCeti.Probability.stableS1Location α β s m -
    TauCeti.Probability.stableS1Location α β sn 0
  refine ⟨a, mn - a * m, ha, (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable,
    (hX.aemeasurable.const_mul a).add_const _, ?_⟩
  rw [hX.map_eq, show P.map (fun ω ↦ a * X ω + (mn - a * m)) =
      TauCeti.Probability.stableMeasure α β sn mn by
    rw [show (fun ω ↦ a * X ω + (mn - a * m)) = (fun x ↦ (mn - a * m) + a * x) ∘ X from
        funext fun _ ↦ add_comm _ _,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable, hX.map_eq,
      TauCeti.Probability.stableMeasure_map_affine (Or.inl ha.ne'), Real.sign_of_pos ha, one_mul]
    simp only [sn]; ring_nf]
  exact pi_sum_stableMeasure_eq hα hβ s m n (by omega)

end Papers.arxiv_2510_22701
