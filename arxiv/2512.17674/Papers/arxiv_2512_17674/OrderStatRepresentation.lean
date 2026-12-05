module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.ExtremeValue.JaeschkeSupremum
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Order-Statistic Representation and Left Limits of the Standardized Empirical Process

This module formalizes the deterministic order-statistic maximum representation of the supremum
$V_n$ and the left-limit process $Q_n(t-)$ of the standardized uniform empirical process $Q_n$
from Section 1 of Dietmar Ferger, *On the supremum and its location of the standardized uniform
empirical process* (`arXiv:2512.17674v1`).

## Main declarations

* `Papers.arxiv_2512_17674.stdUniformOrderStatScore`: standardized order-statistic score at
  sorted position `k : Fin n` (`0`-indexed, corresponding to the $(k + 1)$-th order statistic
  $X_{k + 1 : n}$).
* `Papers.arxiv_2512_17674.stdUniformEmpiricalLeftLim`,
  `Papers.arxiv_2512_17674.tendsto_nhdsLT_stdUniformEmpiricalProcess`: left-limit process
  $Q_n(t-)$ and exact convergence $\lim_{s \uparrow t} Q_n(s) = Q_n(t-)$ on $(0, 1)$.
* `Papers.arxiv_2512_17674.stdUniformEmpiricalSup_eq_sup'_score`,
  `Papers.arxiv_2512_17674.stdUniformEmpiricalSup_one_sub`: deterministic order-statistic
  representation $V_n = \sqrt{n} \max_{1 \le i \le n} \dots$ (valid even with ties) and
  reflection invariance under $x_i \mapsto 1 - x_i$.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Section 1):

* `\label{sup}`: `Papers.arxiv_2512_17674.stdUniformOrderStatScore`,
  `Papers.arxiv_2512_17674.stdUniformEmpiricalSup_eq_sup'_score`.
* `\label{deftaun}` (left-limit component $Q_n(t-)$):
  `Papers.arxiv_2512_17674.stdUniformEmpiricalLeftLim`,
  `Papers.arxiv_2512_17674.tendsto_nhdsLT_stdUniformEmpiricalProcess`,
  `Papers.arxiv_2512_17674.stdUniformEmpiricalLeftLim_le_stdUniformEmpiricalSup`.
* `\label{symmetric}` (supremum symmetry):
  `Papers.arxiv_2512_17674.stdUniformEmpiricalSup_one_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Order-statistic score -/

section OrderStatScore

/-- Standardized order-statistic score at sorted position `k : Fin n` (`0`-indexed, corresponding
to the $(k + 1)$-th order statistic $X_{k + 1 : n}$):
$$\max\!\left(\frac{(k + 1)/n - X_{k+1:n}}{\sqrt{X_{k+1:n}(1 - X_{k+1:n})}},\;
  \frac{X_{k+1:n} - k/n}{\sqrt{X_{k+1:n}(1 - X_{k+1:n})}}\right).$$
When `TauCeti.orderStatistic k x ∉ Set.Ioo 0 1`, `√(y * (1 - y)) = 0` so both quotients vanish and
the score evaluates to `0`. -/
def stdUniformOrderStatScore (n : ℕ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  let y := TauCeti.orderStatistic k x
  max (((((k : ℕ) : ℝ) + 1) / (n : ℝ) - y) / √(y * (1 - y)))
    ((y - ((k : ℕ) : ℝ) / (n : ℝ)) / √(y * (1 - y)))

/-- Function-level unfolding of `stdUniformOrderStatScore`. -/
lemma stdUniformOrderStatScore_def (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    stdUniformOrderStatScore n x k =
      let y := TauCeti.orderStatistic k x
      max (((((k : ℕ) : ℝ) + 1) / (n : ℝ) - y) / √(y * (1 - y)))
        ((y - ((k : ℕ) : ℝ) / (n : ℝ)) / √(y * (1 - y))) :=
  rfl

lemma stdUniformOrderStatScore_apply (n : ℕ) (x : Fin n → ℝ) (k : Fin n) :
    stdUniformOrderStatScore n x k =
      max (((((k : ℕ) : ℝ) + 1) / (n : ℝ) - TauCeti.orderStatistic k x) /
          √(TauCeti.orderStatistic k x * (1 - TauCeti.orderStatistic k x)))
        ((TauCeti.orderStatistic k x - ((k : ℕ) : ℝ) / (n : ℝ)) /
          √(TauCeti.orderStatistic k x * (1 - TauCeti.orderStatistic k x))) :=
  rfl

@[simp, grind =]
lemma stdUniformOrderStatScore_comp_perm (n : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    stdUniformOrderStatScore n (x ∘ σ) k = stdUniformOrderStatScore n x k := by
  simp [stdUniformOrderStatScore_apply]

lemma orderStatistic_mem_Ioo {n : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo a b) (k : Fin n) :
    TauCeti.orderStatistic k x ∈ Set.Ioo a b := by
  rw [TauCeti.orderStatistic_def]
  exact hx (Tuple.sort x k)

lemma monotone_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    Monotone fun k : Fin n ↦ TauCeti.orderStatistic k x := by
  intro i j hij
  dsimp only
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort x hij

lemma orderStatistic_one_sub {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    TauCeti.orderStatistic k (fun i ↦ 1 - x i) = 1 - TauCeti.orderStatistic k.rev x := by
  let z : Fin n → ℝ := fun i ↦ 1 - x i
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort x)
  have hmono : Monotone (z ∘ τ) := fun i j hij ↦
    sub_le_sub_left (Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)) 1
  simpa only [TauCeti.orderStatistic_def, z, τ, Function.comp_apply, Equiv.trans_apply,
    Fin.revPerm_apply] using congrFun (Tuple.unique_monotone (Tuple.monotone_sort z) hmono) k

@[simp]
lemma stdUniformOrderStatScore_one_sub {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    stdUniformOrderStatScore n (fun i ↦ 1 - x i) k = stdUniformOrderStatScore n x k.rev := by
  have hn_ne : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt).ne'
  have hk_rev : ((k.rev : ℕ) : ℝ) = (n : ℝ) - ((k : ℕ) : ℝ) - 1 := by
    rw [Fin.val_rev]
    have hle : (k : ℕ) + 1 ≤ n := k.isLt
    push_cast [hle]
    ring
  rw [stdUniformOrderStatScore_apply, stdUniformOrderStatScore_apply, orderStatistic_one_sub]
  set y := TauCeti.orderStatistic k.rev x
  have hrad : (1 - y) * (1 - (1 - y)) = y * (1 - y) := by ring
  have hnum1 : ((((k : ℕ) : ℝ) + 1) / (n : ℝ) - (1 - y)) = y - ((k.rev : ℕ) : ℝ) / (n : ℝ) := by
    rw [hk_rev]; field_simp [hn_ne]; ring
  have hnum2 : ((1 - y) - ((k : ℕ) : ℝ) / (n : ℝ)) = (((k.rev : ℕ) : ℝ) + 1) / (n : ℝ) - y := by
    rw [hk_rev]; field_simp [hn_ne]; ring
  rw [hrad, hnum1, hnum2, max_comm]

/-- Outside `(0, 1)`, `stdUniformOrderStatScore n x k` evaluates to `0`. -/
lemma stdUniformOrderStatScore_of_notMem_Ioo {n : ℕ} {x : Fin n → ℝ} {k : Fin n}
    (hy : TauCeti.orderStatistic k x ∉ Set.Ioo (0 : ℝ) 1) :
    stdUniformOrderStatScore n x k = 0 := by
  rw [stdUniformOrderStatScore_apply]
  set y := TauCeti.orderStatistic k x
  have hprod : y * (1 - y) ≤ 0 := by
    rcases le_or_gt y 0 with hy0 | hy0
    · exact mul_nonpos_of_nonpos_of_nonneg hy0 (by linarith)
    · have hy1 : 1 ≤ y := not_lt.mp fun hlt ↦ hy ⟨hy0, hlt⟩
      exact mul_nonpos_of_nonneg_of_nonpos hy0.le (by linarith)
  simp [Real.sqrt_eq_zero_of_nonpos hprod]

/-- Whenever `TauCeti.orderStatistic k x ∈ Set.Ioo 0 1`, `stdUniformOrderStatScore n x k` is
strictly positive. -/
lemma stdUniformOrderStatScore_pos {n : ℕ} {x : Fin n → ℝ} {k : Fin n}
    (hy : TauCeti.orderStatistic k x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < stdUniformOrderStatScore n x k := by
  rw [stdUniformOrderStatScore_apply]
  set y := TauCeti.orderStatistic k x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)
  have hden_pos : 0 < √(y * (1 - y)) := Real.sqrt_pos.mpr (mul_pos hy.1 (sub_pos.mpr hy.2))
  have hsum : ((((k : ℕ) : ℝ) + 1) / (n : ℝ) - y) + (y - ((k : ℕ) : ℝ) / (n : ℝ)) =
      1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  have hmax_pos : 0 < max ((((k : ℕ) : ℝ) + 1) / (n : ℝ) - y) (y - ((k : ℕ) : ℝ) / (n : ℝ)) := by
    have hpos : 0 < 1 / (n : ℝ) := div_pos one_pos hn_pos
    rcases le_total ((((k : ℕ) : ℝ) + 1) / (n : ℝ) - y) (y - ((k : ℕ) : ℝ) / (n : ℝ)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [max_div_div_right hden_pos.le]
  exact div_pos hmax_pos hden_pos

/-- `stdUniformOrderStatScore n x k` is nonnegative for all `x` and `k`. -/
lemma stdUniformOrderStatScore_nonneg {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    0 ≤ stdUniformOrderStatScore n x k := by
  by_cases hy : TauCeti.orderStatistic k x ∈ Set.Ioo (0 : ℝ) 1
  · exact (stdUniformOrderStatScore_pos hy).le
  · rw [stdUniformOrderStatScore_of_notMem_Ioo hy]

/-- Borel measurability of `x ↦ stdUniformOrderStatScore n x k`. -/
@[fun_prop]
theorem measurable_stdUniformOrderStatScore (n : ℕ) (k : Fin n) :
    Measurable fun x : Fin n → ℝ ↦ stdUniformOrderStatScore n x k := by
  simp only [stdUniformOrderStatScore_apply]
  have hy : Measurable (TauCeti.orderStatistic k : (Fin n → ℝ) → ℝ) :=
    TauCeti.measurable_orderStatistic k
  fun_prop

end OrderStatScore

/-! ### 2. Left limits and deterministic order-statistic supremum identity -/

section LeftLimAndSup

/-- Left-limit process $Q_n(t-)$ of the standardized uniform empirical process at
$t \in \mathbb{R}$, defined via the strict-inequality empirical distribution function
$F_n(t-) = n^{-1} \sum_{i = 0}^{n - 1} \mathbf{1}_{(-\infty, t)}(x_i)$ and returning `0` when
`n = 0`. -/
def stdUniformEmpiricalLeftLim (n : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  if 0 < n then
    |√(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i)) - t)| /
      √(t * (1 - t))
  else 0

lemma stdUniformEmpiricalLeftLim_def (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    stdUniformEmpiricalLeftLim n x t =
      if 0 < n then
        |√(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i)) - t)| /
          √(t * (1 - t))
      else 0 :=
  rfl

@[simp, grind =]
lemma stdUniformEmpiricalLeftLim_zero (x : Fin 0 → ℝ) (t : ℝ) :
    stdUniformEmpiricalLeftLim 0 x t = 0 := by
  simp [stdUniformEmpiricalLeftLim_def]

@[simp, grind =]
lemma stdUniformEmpiricalLeftLim_apply_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (t : ℝ) :
    stdUniformEmpiricalLeftLim n x t =
      |√(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i)) - t)| /
        √(t * (1 - t)) := by
  rw [stdUniformEmpiricalLeftLim_def, ite_eq_left hn]

/-- `stdUniformEmpiricalLeftLim n x t` is always nonnegative. -/
lemma stdUniformEmpiricalLeftLim_nonneg (n : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ stdUniformEmpiricalLeftLim n x t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [stdUniformEmpiricalLeftLim_apply_of_pos hn]; positivity

/-- Away from sample points (`∀ i, x i ≠ t`), `stdUniformEmpiricalLeftLim` coincides with
`stdUniformEmpiricalProcess`. -/
lemma stdUniformEmpiricalLeftLim_eq_process_of_forall_ne {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (hne : ∀ i, x i ≠ t) :
    stdUniformEmpiricalLeftLim n x t = stdUniformEmpiricalProcess n x t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [stdUniformEmpiricalLeftLim_apply_of_pos hn, stdUniformEmpiricalProcess_apply_of_pos hn,
      empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hsum : (∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i)) =
        ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : x i < t ↔ x i ≤ t := ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne i)⟩
      by_cases hlt : x i < t
      · simp [hlt, hiff.mp hlt]
      · simp [hlt, mt hiff.mpr hlt]
    rw [hsum]

/-- Exact left-limit convergence $\lim_{s \uparrow t} Q_n(s) = Q_n(t-)$ at every interior point
`t ∈ (0, 1)`. -/
theorem tendsto_nhdsLT_stdUniformEmpiricalProcess {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (stdUniformEmpiricalProcess n x) (𝓝[<] t)
      (𝓝 (stdUniformEmpiricalLeftLim n x t)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [stdUniformEmpiricalLeftLim_zero]
    exact tendsto_const_nhds.congr fun s ↦ (stdUniformEmpiricalProcess_zero x s).symm
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hind : ∀ i : Fin n,
        (fun s : ℝ ↦ (Set.Iic s).indicator (1 : ℝ → ℝ) (x i)) =ᶠ[𝓝[<] t]
          fun _ ↦ (Set.Iio t).indicator (1 : ℝ → ℝ) (x i) := by
      intro i
      rcases lt_or_ge (x i) t with hlt | hge
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with s hs
        simp [hlt, le_of_lt hs]
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        simp [not_lt.mpr hge, not_le.mpr (hs.trans_le hge)]
    have hcdf : Tendsto (fun s : ℝ ↦ @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x s) (𝓝[<] t)
        (𝓝 ((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.mpr hind] with s hs
      simp [empiricalCdfOfFintype_apply, hs]
    have hnum : Tendsto
        (fun s : ℝ ↦ |√(n : ℝ) * (@empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ x s - s)|)
        (𝓝[<] t)
        (𝓝 |√(n : ℝ) *
          (((n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i)) - t)|) :=
      continuous_abs.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hcdf.sub continuousWithinAt_id))
    have hden : Tendsto (fun s : ℝ ↦ √(s * (1 - s))) (𝓝[<] t) (𝓝 √(t * (1 - t))) :=
      ((continuous_id.mul (continuous_const.sub continuous_id)).sqrt).continuousWithinAt
    have hden_ne : √(t * (1 - t)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))).ne'
    rw [stdUniformEmpiricalLeftLim_apply_of_pos hn]
    exact (hnum.div hden hden_ne).congr fun s ↦
      (stdUniformEmpiricalProcess_apply_of_pos hn x s).symm

/-- On `(0, 1)^n` with `0 < n`, `stdUniformEmpiricalLeftLim n x t ≤ stdUniformEmpiricalSup n x`
for every `t ∈ (0, 1)`. -/
lemma stdUniformEmpiricalLeftLim_le_stdUniformEmpiricalSup {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalLeftLim n x t ≤ stdUniformEmpiricalSup n x := by
  refine le_of_tendsto (tendsto_nhdsLT_stdUniformEmpiricalProcess x ht) ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx ⟨hs.1, hs.2.trans ht.2⟩

/-- Standardized deviation $(c - t) / \sqrt{t(1 - t)}$. -/
def weightedDev (c t : ℝ) : ℝ :=
  (c - t) / √(t * (1 - t))

lemma weightedDev_def (c t : ℝ) :
    weightedDev c t = (c - t) / √(t * (1 - t)) :=
  rfl

private lemma weightedDev_eq_sub_sqrt {c t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    weightedDev c t = c * √((1 - t) / t) - (1 - c) * √(t / (1 - t)) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  have hs1t : √(1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
  have h1 : (1 - t) / √(t * (1 - t)) = √((1 - t) / t) := by
    rw [Real.sqrt_mul ht.1.le, Real.sqrt_div h1t.le]
    have hsq : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1t.le
    field_simp [hst, hs1t]; exact hsq.symm
  have h2 : t / √(t * (1 - t)) = √(t / (1 - t)) := by
    rw [Real.sqrt_mul ht.1.le, Real.sqrt_div ht.1.le]
    have hsq : √t ^ 2 = t := Real.sq_sqrt ht.1.le
    field_simp [hst, hs1t]; exact hsq.symm
  have hsplit : (c - t) / √(t * (1 - t)) =
      c * ((1 - t) / √(t * (1 - t))) - (1 - c) * (t / √(t * (1 - t))) := by ring
  rw [weightedDev, hsplit, h1, h2]

lemma strictAntiOn_weightedDev {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    StrictAntiOn (weightedDev c) (Set.Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h_inc : √(u / (1 - u)) < √(v / (1 - v)) :=
    Real.sqrt_lt_sqrt (div_nonneg hu.1.le h1u.le) ((div_lt_div_iff₀ h1u h1v).mpr (by linarith))
  have h_dec : √((1 - v) / v) < √((1 - u) / u) :=
    Real.sqrt_lt_sqrt (div_nonneg h1v.le hv.1.le) ((div_lt_div_iff₀ hv.1 hu.1).mpr (by linarith))
  rw [weightedDev_eq_sub_sqrt hu, weightedDev_eq_sub_sqrt hv]
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · simp [h_inc]
  · have hterm1 := mul_lt_mul_of_pos_left h_dec hc_pos
    have hterm2 := mul_le_mul_of_nonneg_left h_inc.le (sub_nonneg.mpr hc.2)
    linarith

private lemma max_abs_sub_eq_max_sub {a b v : ℝ} (hab : a ≤ b) :
    max |b - v| |a - v| = max (b - v) (v - a) := by
  have h1 := le_max_left (b - v) (v - a)
  have h2 := le_max_right (b - v) (v - a)
  refine le_antisymm (max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)) ?_
  exact max_le ((le_abs_self (b - v)).trans (le_max_left _ _))
    ((neg_le_abs (a - v)).trans_eq' (by ring) |>.trans (le_max_right _ _))

lemma sum_indicator_Iic_eq_card {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i)) =
      ((#{i : Fin n | x i ≤ t} : ℕ) : ℝ) := by
  classical
  have hterm : ∀ i : Fin n,
      (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) = if x i ≤ t then 1 else 0 := fun i ↦ by
    by_cases h : x i ≤ t <;> simp [h]
  simp_rw [hterm, Finset.sum_boole]

private lemma sum_indicator_Iio_eq_card {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (∑ i : Fin n, (Set.Iio t).indicator (1 : ℝ → ℝ) (x i)) =
      ((#{i : Fin n | x i < t} : ℕ) : ℝ) := by
  classical
  have hterm : ∀ i : Fin n,
      (Set.Iio t).indicator (1 : ℝ → ℝ) (x i) = if x i < t then 1 else 0 := fun i ↦ by
    by_cases h : x i < t <;> simp [h]
  simp_rw [hterm, Finset.sum_boole]

private lemma stdUniformEmpiricalProcess_eq_mul_abs_weightedDev {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalProcess n x t =
      √(n : ℝ) * |weightedDev (((#{i : Fin n | x i ≤ t} : ℕ) : ℝ) / (n : ℝ)) t| := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hden_pos : 0 < √(t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))
  rw [stdUniformEmpiricalProcess_apply_of_pos hn, empiricalCdfOfFintype_apply, Fintype.card_fin,
    sum_indicator_Iic_eq_card, inv_mul_eq_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_div_assoc, weightedDev, abs_div, abs_of_pos hden_pos]

private lemma stdUniformEmpiricalLeftLim_eq_mul_abs_weightedDev {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalLeftLim n x t =
      √(n : ℝ) * |weightedDev (((#{i : Fin n | x i < t} : ℕ) : ℝ) / (n : ℝ)) t| := by
  have hden_pos : 0 < √(t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))
  rw [stdUniformEmpiricalLeftLim_apply_of_pos hn, sum_indicator_Iio_eq_card, inv_mul_eq_div,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, weightedDev, abs_div,
    abs_of_pos hden_pos]

private lemma orderStatistic_eq_iff_card_bounds {n : ℕ} (x : Fin n → ℝ) (k : Fin n) (v : ℝ) :
    TauCeti.orderStatistic k x = v ↔
      #{i : Fin n | x i < v} ≤ (k : ℕ) ∧ (k : ℕ) < #{i : Fin n | x i ≤ v} := by
  rw [eq_iff_le_not_lt, TauCeti.orderStatistic_le_iff, TauCeti.orderStatistic_lt_iff, not_lt,
    and_comm]

lemma max_process_leftLim_eq_tieBlock_max {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {v : ℝ}
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hex : ∃ i : Fin n, x i = v) :
    (∀ k : Fin n, TauCeti.orderStatistic k x = v →
      √(n : ℝ) * stdUniformOrderStatScore n x k ≤
        max (stdUniformEmpiricalProcess n x v) (stdUniformEmpiricalLeftLim n x v)) ∧
      ∃ k : Fin n, TauCeti.orderStatistic k x = v ∧
        max (stdUniformEmpiricalProcess n x v) (stdUniformEmpiricalLeftLim n x v) =
          √(n : ℝ) * stdUniformOrderStatScore n x k := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hk_wit : TauCeti.orderStatistic ((Tuple.sort x).symm i₀) x = v := by
    simp [TauCeti.orderStatistic_def, hi₀]
  set L := #{i : Fin n | x i < v}
  set U := #{i : Fin n | x i ≤ v}
  have hLU_wit := (orderStatistic_eq_iff_card_bounds x ((Tuple.sort x).symm i₀) v).mp hk_wit
  have hU_le_n : U ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hLU_lt : L < U := lt_of_le_of_lt hLU_wit.1 hLU_wit.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : 0 < √(v * (1 - v)) := Real.sqrt_pos.mpr (mul_pos hv.1 (sub_pos.mpr hv.2))
  have hLU_div : (L : ℝ) / (n : ℝ) ≤ (U : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hLU_lt.le) hn_pos.le
  have hmax_eq : max (stdUniformEmpiricalProcess n x v) (stdUniformEmpiricalLeftLim n x v) =
      √(n : ℝ) * (max ((U : ℝ) / (n : ℝ) - v) (v - (L : ℝ) / (n : ℝ)) / √(v * (1 - v))) := by
    rw [stdUniformEmpiricalProcess_eq_mul_abs_weightedDev hn x hv,
      stdUniformEmpiricalLeftLim_eq_mul_abs_weightedDev hn x hv]
    change √(n : ℝ) * |weightedDev ((U : ℝ) / (n : ℝ)) v| ⊔
        √(n : ℝ) * |weightedDev ((L : ℝ) / (n : ℝ)) v| = _
    rw [← mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), weightedDev, weightedDev,
      abs_div, abs_div, abs_of_pos hden_pos, max_div_div_right hden_pos.le,
      max_abs_sub_eq_max_sub hLU_div]
  constructor
  · intro k hk
    have hbounds := (orderStatistic_eq_iff_card_bounds x k v).mp hk
    have hkU : ((k : ℕ) : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast Nat.add_one_le_iff.mpr hbounds.2
    have hLk : (L : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hbounds.1
    rw [hmax_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    rw [stdUniformOrderStatScore_apply, hk, max_div_div_right hden_pos.le]
    refine div_le_div_of_nonneg_right (max_le ?_ ?_) hden_pos.le
    · exact (sub_le_sub_right (div_le_div_of_nonneg_right hkU hn_pos.le) v).trans (le_max_left _ _)
    · exact (sub_le_sub_left (div_le_div_of_nonneg_right hLk hn_pos.le) v).trans (le_max_right _ _)
  · let k₀ : Fin n := ⟨L, lt_of_lt_of_le hLU_lt hU_le_n⟩
    let k₁ : Fin n := ⟨U - 1, by omega⟩
    have hk₀_eq : TauCeti.orderStatistic k₀ x = v :=
      (orderStatistic_eq_iff_card_bounds x k₀ v).mpr ⟨le_rfl, hLU_lt⟩
    have hk₁_eq : TauCeti.orderStatistic k₁ x = v :=
      (orderStatistic_eq_iff_card_bounds x k₁ v).mpr ⟨by dsimp [k₁]; omega, by dsimp [k₁]; omega⟩
    rcases le_total ((U : ℝ) / (n : ℝ) - v) (v - (L : ℝ) / (n : ℝ)) with hcase | hcase
    · refine ⟨k₀, hk₀_eq, ?_⟩
      rw [hmax_eq, max_eq_right hcase, stdUniformOrderStatScore_apply, hk₀_eq,
        max_div_div_right hden_pos.le]
      have hle : ((((k₀ : ℕ) : ℝ) + 1) / (n : ℝ) - v) ≤ v - ((k₀ : ℕ) : ℝ) / (n : ℝ) := by
        have hk₀U : ((k₀ : ℕ) : ℝ) + 1 ≤ (U : ℝ) := by dsimp [k₀]; exact_mod_cast hLU_lt
        have h1 := div_le_div_of_nonneg_right hk₀U hn_pos.le
        dsimp [k₀] at h1 ⊢; linarith
      rw [max_eq_right hle]
    · refine ⟨k₁, hk₁_eq, ?_⟩
      rw [hmax_eq, max_eq_left hcase, stdUniformOrderStatScore_apply, hk₁_eq,
        max_div_div_right hden_pos.le]
      have hk₁_add : ((k₁ : ℕ) : ℝ) + 1 = (U : ℝ) := by
        dsimp [k₁]; have hposU : 1 ≤ U := by omega
        push_cast [hposU]; ring
      have hge : v - ((k₁ : ℕ) : ℝ) / (n : ℝ) ≤ ((((k₁ : ℕ) : ℝ) + 1) / (n : ℝ) - v) := by
        have hLk₁ : (L : ℝ) ≤ ((k₁ : ℕ) : ℝ) := by
          dsimp [k₁]; exact_mod_cast (by omega : L ≤ U - 1)
        have h1 := div_le_div_of_nonneg_right hLk₁ hn_pos.le
        rw [hk₁_add]; linarith
      rw [max_eq_left hge, hk₁_add]

lemma stdUniformEmpiricalProcess_lt_mul_sup'_of_forall_ne {n : ℕ} (hn : 0 < n)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hne : ∀ i, x i ≠ t) :
    stdUniformEmpiricalProcess n x t <
      √(n : ℝ) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (stdUniformOrderStatScore n x) := by
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set S := Finset.univ.sup' hfin_ne (stdUniformOrderStatScore n x)
  have hcard_eq : #{i : Fin n | x i < t} = #{i : Fin n | x i ≤ t} :=
    congrArg Finset.card (Finset.filter_congr fun i _ ↦
      ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (hne i)⟩)
  set m := #{i : Fin n | x i ≤ t}
  have hm_le_n : m ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [stdUniformEmpiricalProcess_eq_mul_abs_weightedDev hn x ht]
  change √(n : ℝ) * |weightedDev ((m : ℝ) / (n : ℝ)) t| < √(n : ℝ) * S
  refine mul_lt_mul_of_pos_left ?_ hsn_pos
  rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
  · let k₀ : Fin n := ⟨0, hn⟩
    have hy₀_mem : TauCeti.orderStatistic k₀ x ∈ Set.Ioo (0 : ℝ) 1 := orderStatistic_mem_Ioo hx k₀
    have hty₀ : t < TauCeti.orderStatistic k₀ x := by
      by_contra! hle
      have hlt := (TauCeti.orderStatistic_le_iff k₀ x t).mp hle
      change 0 < m at hlt; omega
    have hanti := strictAntiOn_weightedDev (c := 0) ⟨le_rfl, zero_le_one⟩ ht hy₀_mem hty₀
    have hw_neg : weightedDev 0 t < 0 := by
      rw [weightedDev, zero_sub]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos ht.1)
        (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))
    have hle_score : -weightedDev 0 (TauCeti.orderStatistic k₀ x) ≤ S := by
      refine le_trans ?_ (Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k₀))
      rw [stdUniformOrderStatScore_apply, weightedDev]
      dsimp [k₀]
      simp only [Nat.cast_zero, zero_div, sub_zero, zero_sub, neg_div, neg_neg]
      exact le_max_right _ _
    rw [← hm0, Nat.cast_zero, zero_div, abs_of_neg hw_neg]
    exact (neg_lt_neg hanti).trans_le hle_score
  · rcases eq_or_lt_of_le hm_le_n with hmn | hm_lt_n
    · let k_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have hy_mem : TauCeti.orderStatistic k_last x ∈ Set.Ioo (0 : ℝ) 1 :=
        orderStatistic_mem_Ioo hx k_last
      have hyt : TauCeti.orderStatistic k_last x < t := by
        rw [TauCeti.orderStatistic_lt_iff, hcard_eq]; change n - 1 < m; omega
      have hanti := strictAntiOn_weightedDev (c := 1) ⟨zero_le_one, le_rfl⟩ hy_mem ht hyt
      have hw_pos : 0 < weightedDev 1 t :=
        div_pos (sub_pos.mpr ht.2) (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hle_score : weightedDev 1 (TauCeti.orderStatistic k_last x) ≤ S := by
        refine le_trans ?_ (Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k_last))
        rw [stdUniformOrderStatScore_apply, weightedDev]
        have hk_num : (((k_last : ℕ) : ℝ) + 1) / (n : ℝ) = 1 := by
          dsimp [k_last]; have h1n : 1 ≤ n := hn; push_cast [h1n]; field_simp [hn_ne]; ring
        rw [hk_num]; exact le_max_left _ _
      rw [show (m : ℝ) / (n : ℝ) = 1 by rw [hmn, div_self hn_ne], abs_of_pos hw_pos]
      exact hanti.trans_le hle_score
    · let k_prev : Fin n := ⟨m - 1, by omega⟩
      let k_next : Fin n := ⟨m, hm_lt_n⟩
      have hy_prev : TauCeti.orderStatistic k_prev x ∈ Set.Ioo (0 : ℝ) 1 :=
        orderStatistic_mem_Ioo hx k_prev
      have hy_next : TauCeti.orderStatistic k_next x ∈ Set.Ioo (0 : ℝ) 1 :=
        orderStatistic_mem_Ioo hx k_next
      have hlt_prev : TauCeti.orderStatistic k_prev x < t := by
        rw [TauCeti.orderStatistic_lt_iff, hcard_eq]; change m - 1 < m; omega
      have hlt_next : t < TauCeti.orderStatistic k_next x := by
        by_contra! hle
        have hlt := (TauCeti.orderStatistic_le_iff k_next x t).mp hle
        change m < m at hlt; omega
      have hc_mem : (m : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hm_lt_n.le)⟩
      have h1 := strictAntiOn_weightedDev hc_mem hy_prev ht hlt_prev
      have h2 := neg_lt_neg (strictAntiOn_weightedDev hc_mem ht hy_next hlt_next)
      have hle1 : weightedDev ((m : ℝ) / (n : ℝ)) (TauCeti.orderStatistic k_prev x) ≤ S := by
        refine le_trans ?_ (Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k_prev))
        rw [stdUniformOrderStatScore_apply, weightedDev]
        have hk_add : ((k_prev : ℕ) : ℝ) + 1 = (m : ℝ) := by
          dsimp [k_prev]; have hm1 : 1 ≤ m := hm_pos; push_cast [hm1]; ring
        rw [hk_add]; exact le_max_left _ _
      have hle2 : -weightedDev ((m : ℝ) / (n : ℝ)) (TauCeti.orderStatistic k_next x) ≤ S := by
        refine le_trans ?_ (Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k_next))
        rw [stdUniformOrderStatScore_apply, weightedDev, ← neg_div, neg_sub]
        exact le_max_right _ _
      rw [abs_eq_max_neg]
      exact max_lt (h1.trans_le hle1) (h2.trans_le hle2)

/-- **Deterministic order-statistic representation of the standardized empirical supremum**:
for every `0 < n` and every sample `x : Fin n → ℝ` in `(0, 1)` (even with ties),
$$V_n = \sqrt{n} \max_{0 \le k < n}
  \max\!\left(\frac{(k + 1)/n - X_{k+1:n}}{\sqrt{X_{k+1:n}(1 - X_{k+1:n})}},\;
    \frac{X_{k+1:n} - k/n}{\sqrt{X_{k+1:n}(1 - X_{k+1:n})}}\right).$$ -/
theorem stdUniformEmpiricalSup_eq_sup'_score {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    stdUniformEmpiricalSup n x =
      √(n : ℝ) *
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (stdUniformOrderStatScore n x) := by
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  apply le_antisymm
  · rw [stdUniformEmpiricalSup_of_pos_of_mem_Ioo hn hx]
    have hne_img : ((fun t : Set.Ioo (0 : ℝ) 1 ↦ stdUniformEmpiricalProcess n x t.1) ''
        Set.univ).Nonempty :=
      ⟨stdUniformEmpiricalProcess n x (1 / 2), ⟨(1 / 2 : ℝ), by norm_num⟩, Set.mem_univ _, rfl⟩
    refine csSup_le hne_img ?_
    rintro _ ⟨⟨t, ht⟩, -, rfl⟩
    dsimp only
    by_cases hex : ∃ i : Fin n, x i = t
    · obtain ⟨-, k, -, hmax_eq⟩ := max_process_leftLim_eq_tieBlock_max hn x ht hex
      refine (le_max_left _ _).trans (hmax_eq.trans_le ?_)
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k)) (Real.sqrt_nonneg _)
    · push Not at hex
      exact (stdUniformEmpiricalProcess_lt_mul_sup'_of_forall_ne hn hx ht hex).le
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' hfin_ne (stdUniformOrderStatScore n x)
    rw [hk]
    set v := TauCeti.orderStatistic k x
    have hv : v ∈ Set.Ioo (0 : ℝ) 1 := orderStatistic_mem_Ioo hx k
    have hex : ∃ i : Fin n, x i = v := ⟨Tuple.sort x k, (TauCeti.orderStatistic_def k x).symm⟩
    exact ((max_process_leftLim_eq_tieBlock_max hn x hv hex).1 k rfl).trans (max_le
      (stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn hx hv)
      (stdUniformEmpiricalLeftLim_le_stdUniformEmpiricalSup hn hx hv))

/-- Reflecting all sample coordinates via `1 - x i` leaves `stdUniformEmpiricalSup` unchanged for
every `n : ℕ` and `x : Fin n → ℝ`. -/
@[scoped simp]
theorem stdUniformEmpiricalSup_one_sub (n : ℕ) (x : Fin n → ℝ) :
    stdUniformEmpiricalSup n (fun i ↦ 1 - x i) = stdUniformEmpiricalSup n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmem_iff : (∀ i, 1 - x i ∈ Set.Ioo (0 : ℝ) 1) ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
      refine forall_congr' fun i ↦ ?_
      simp only [Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    by_cases hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1
    · have hx' : ∀ i, 1 - x i ∈ Set.Ioo (0 : ℝ) 1 := hmem_iff.mpr hx
      have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
      rw [stdUniformEmpiricalSup_eq_sup'_score hn hx', stdUniformEmpiricalSup_eq_sup'_score hn hx]
      congr 1
      apply le_antisymm
      · refine Finset.sup'_le hfin_ne _ fun k _ ↦ ?_
        rw [stdUniformOrderStatScore_one_sub]
        exact Finset.le_sup' (stdUniformOrderStatScore n x) (Finset.mem_univ k.rev)
      · refine Finset.sup'_le hfin_ne _ fun k _ ↦ ?_
        have hrev : stdUniformOrderStatScore n x k =
            stdUniformOrderStatScore n (fun i ↦ 1 - x i) k.rev := by
          rw [stdUniformOrderStatScore_one_sub, Fin.rev_rev]
        rw [hrev]
        exact Finset.le_sup' (stdUniformOrderStatScore n (fun i ↦ 1 - x i))
          (Finset.mem_univ k.rev)
    · rw [stdUniformEmpiricalSup_of_not_mem_Ioo (mt hmem_iff.mp hx),
        stdUniformEmpiricalSup_of_not_mem_Ioo hx]

end LeftLimAndSup

end Papers.arxiv_2512_17674
