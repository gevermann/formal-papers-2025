module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_06549.SteinSolution
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Berry–Esseen Theorem via Stein's Method

Formalization of Lemma 2.3 (Berry–Esseen Theorem) of Glaser, May, and Nowakowski,
*Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys* (`arXiv:2509.06549`), proved
unconditionally under standard Lean axioms via Stein's method (Chen–Shao concentration inequality
for i.i.d. sums and the exact Gaussian Stein equation from `SteinSolution.lean`).

## Main results

* `Papers.arxiv_2509_06549.berry_esseen_pi`: explicit `20 · n · E[|ξ|³]` Berry–Esseen bound
  for an `n`-fold i.i.d. product measure on `ℝ` with mean `0` and variance `1 / n`.
* `Papers.arxiv_2509_06549.berry_esseen`: Lemma 2.3 — for an i.i.d. sequence `X_0, X_1, …` with
  finite third moment and positive variance `σ²`, the CDF of `√n (X̄_n - μ)` agrees with the
  centered Gaussian integral `∫_{-∞}^t (σ√(2π))⁻¹ exp(-x²/(2σ²)) dx` within `O(1 / √n)`.
* `Papers.arxiv_2509_06549.berry_esseen_pmf`: finite-`PMF` specialization for `iid χ n`.
-/

public section

namespace Papers.arxiv_2509_06549

open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped ENNReal NNReal Topology

/-! ### Moment and integrability helpers on `Measure.pi` -/

private theorem measureReal_univ_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  simp [measureReal_def]

private theorem memLp_two_of_memLp_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) : MemLp id 2 μ :=
  hμ.mono_exponent (by norm_num)

private theorem integrable_id_of_memLp_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) : Integrable (fun s : ℝ => s) μ :=
  (hμ.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 3)).integrable le_rfl

private theorem integrable_sq_of_memLp_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) : Integrable (fun s : ℝ => s ^ 2) μ :=
  (memLp_two_of_memLp_three hμ).integrable_sq

private theorem integrable_abs_pow_three_of_memLp_three {μ : Measure ℝ}
    (hμ : MemLp id 3 μ) : Integrable (fun s : ℝ => |s| ^ 3) μ := by
  have h := hμ.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by simp)
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using h

private theorem integral_sum_sq_pi {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (hmean : ∫ s, s ∂μ = 0) :
    ∫ v : Fin n → ℝ, (∑ i : Fin n, v i) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) =
      n * ∫ s, s ^ 2 ∂μ := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (0 : Fin (m + 1))
    set ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
    have hsq_eq : ∀ v : Fin (m + 1) → ℝ, (∑ i : Fin (m + 1), v i) ^ 2 =
        ((fun p : ℝ × (Fin m → ℝ) => (p.1 + ∑ k : Fin m, p.2 k) ^ 2)
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 v)) := fun v => by
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    have hcomp := hmp.integral_comp'
      (g := fun p : ℝ × (Fin m → ℝ) => (p.1 + ∑ k : Fin m, p.2 k) ^ 2)
    rw [show ∫ v : Fin (m + 1) → ℝ, (∑ i : Fin (m + 1), v i) ^ 2 ∂(Measure.pi fun _ => μ) =
        ∫ v : Fin (m + 1) → ℝ,
          (fun p : ℝ × (Fin m → ℝ) => (p.1 + ∑ k : Fin m, p.2 k) ^ 2)
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 v)
            ∂(Measure.pi fun _ => μ) from integral_congr_ae (ae_of_all _ hsq_eq), hcomp]
    have hint1 : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 ^ 2) (μ.prod ν) :=
      (integrable_sq_of_memLp_three hμ).comp_fst ν
    have hsum_L2 : MemLp (fun y : Fin m → ℝ => ∑ k : Fin m, y k) 2 ν :=
      memLp_finsetSum Finset.univ fun k _ =>
        (memLp_two_of_memLp_three hμ).comp_measurePreserving (measurePreserving_eval _ k)
    have hint2 : Integrable (fun p : ℝ × (Fin m → ℝ) => (∑ k : Fin m, p.2 k) ^ 2) (μ.prod ν) :=
      hsum_L2.integrable_sq.comp_snd μ
    have hint_cross : Integrable
        (fun p : ℝ × (Fin m → ℝ) => 2 * (p.1 * ∑ k : Fin m, p.2 k)) (μ.prod ν) :=
      ((integrable_id_of_memLp_three hμ).mul_prod (hsum_L2.integrable one_le_two)).const_mul 2
    have hexp : ∀ p : ℝ × (Fin m → ℝ), (p.1 + ∑ k : Fin m, p.2 k) ^ 2 =
        p.1 ^ 2 + 2 * (p.1 * ∑ k : Fin m, p.2 k) + (∑ k : Fin m, p.2 k) ^ 2 := fun p => by ring
    have hint1c : Integrable
        (fun p : ℝ × (Fin m → ℝ) => p.1 ^ 2 + 2 * (p.1 * ∑ k : Fin m, p.2 k)) (μ.prod ν) :=
      hint1.add hint_cross
    simp_rw [hexp]
    rw [integral_add hint1c hint2, integral_add hint1 hint_cross,
      integral_const_mul,
      MeasureTheory.integral_prod_mul (f := fun x : ℝ => x) (g := fun y : Fin m → ℝ => ∑ k, y k),
      hmean, zero_mul, mul_zero, add_zero]
    have h1 : ∫ p : ℝ × (Fin m → ℝ), p.1 ^ 2 ∂(μ.prod ν) = ∫ s, s ^ 2 ∂μ := by
      rw [MeasureTheory.integral_prod _ hint1]
      simp [MeasureTheory.integral_const]
    have h2 : ∫ p : ℝ × (Fin m → ℝ), (∑ k : Fin m, p.2 k) ^ 2 ∂(μ.prod ν) =
        ∫ y : Fin m → ℝ, (∑ k : Fin m, y k) ^ 2 ∂ν := by
      rw [MeasureTheory.integral_prod _ hint2]
      simp [MeasureTheory.integral_const]
    rw [h1, h2, ih]
    push_cast; ring

private theorem integral_abs_sum_le_one {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (hmean : ∫ s, s ∂μ = 0)
    (hvar : (n : ℝ) * ∫ s, s ^ 2 ∂μ ≤ 1) :
    ∫ v : Fin n → ℝ, |∑ i : Fin n, v i| ∂(Measure.pi fun _ : Fin n => μ) ≤ 1 := by
  set P := Measure.pi (fun _ : Fin n => μ)
  have hS_L2 : MemLp (fun v : Fin n → ℝ => ∑ i : Fin n, v i) 2 P :=
    memLp_finsetSum Finset.univ fun i _ =>
      (memLp_two_of_memLp_three hμ).comp_measurePreserving (measurePreserving_eval _ i)
  have hS_int : Integrable (fun v : Fin n → ℝ => |∑ i : Fin n, v i|) P :=
    (hS_L2.integrable one_le_two).abs
  have hS_sq : Integrable (fun v : Fin n → ℝ => (∑ i : Fin n, v i) ^ 2) P := hS_L2.integrable_sq
  set E : ℝ := ∫ v, |∑ i : Fin n, v i| ∂P
  have hnonneg : 0 ≤ ∫ v, (|∑ i : Fin n, v i| - E) ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  have hexp : ∀ v : Fin n → ℝ, (|∑ i : Fin n, v i| - E) ^ 2 =
      (∑ i : Fin n, v i) ^ 2 - 2 * E * |∑ i : Fin n, v i| + E ^ 2 := fun v => by
    have hsq : |∑ i : Fin n, v i| ^ 2 = (∑ i : Fin n, v i) ^ 2 := sq_abs _
    linarith [show (|∑ i : Fin n, v i| - E) ^ 2 =
      |∑ i : Fin n, v i| ^ 2 - 2 * E * |∑ i : Fin n, v i| + E ^ 2 by ring]
  simp_rw [hexp] at hnonneg
  have hsub_int : Integrable
      (fun v : Fin n → ℝ => (∑ i : Fin n, v i) ^ 2 - 2 * E * |∑ i : Fin n, v i|) P :=
    hS_sq.sub (hS_int.const_mul (2 * E))
  rw [integral_add hsub_int (integrable_const (E ^ 2)),
    integral_sub hS_sq (hS_int.const_mul (2 * E)), integral_const_mul, integral_const,
    measureReal_univ_one, smul_eq_mul, one_mul] at hnonneg
  have h2 : ∫ v, (∑ i : Fin n, v i) ^ 2 ∂P ≤ 1 := by
    rw [integral_sum_sq_pi hμ hmean]; exact hvar
  have hnn : 0 ≤ E := integral_nonneg fun _ => abs_nonneg _
  nlinarith

private theorem mul_integral_abs_le_abs_pow_three {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) :
    (∫ s, s ^ 2 ∂μ) * (∫ s, |s| ∂μ) ≤ ∫ s, |s| ^ 3 ∂μ := by
  have h2 := integrable_sq_of_memLp_three hμ
  have h1 := (integrable_id_of_memLp_three hμ).abs
  have h3 := integrable_abs_pow_three_of_memLp_three hμ
  have hpt : ∀ p : ℝ × ℝ, p.1 ^ 2 * |p.2| + p.2 ^ 2 * |p.1| ≤ |p.1| ^ 3 + |p.2| ^ 3 := fun p => by
    have ha : 0 ≤ |p.1| := abs_nonneg p.1
    have hb : 0 ≤ |p.2| := abs_nonneg p.2
    have hsq1 : p.1 ^ 2 = |p.1| ^ 2 := (sq_abs p.1).symm
    have hsq2 : p.2 ^ 2 = |p.2| ^ 2 := (sq_abs p.2).symm
    rw [hsq1, hsq2]
    nlinarith [sq_nonneg (|p.1| - |p.2|)]
  have hprod2 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2 * |p.1|) (μ.prod μ) :=
    (h1.mul_prod h2).congr (ae_of_all _ fun p => mul_comm _ _)
  have hint := integral_mono ((h2.mul_prod h1).add hprod2)
    ((h3.comp_fst μ).add (h3.comp_snd μ)) hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add (h2.mul_prod h1) hprod2, integral_add (h3.comp_fst μ) (h3.comp_snd μ),
    MeasureTheory.integral_prod_mul (f := fun x : ℝ => x ^ 2) (g := fun y : ℝ => |y|)] at hint
  have hswap : ∫ p : ℝ × ℝ, p.2 ^ 2 * |p.1| ∂(μ.prod μ) = (∫ s, |s| ∂μ) * ∫ s, s ^ 2 ∂μ := by
    have : (fun p : ℝ × ℝ => p.2 ^ 2 * |p.1|) = fun p => |p.1| * p.2 ^ 2 := by ext p; ring
    rw [this, MeasureTheory.integral_prod_mul (f := fun x : ℝ => |x|) (g := fun y : ℝ => y ^ 2)]
  have hf : ∫ p : ℝ × ℝ, |p.1| ^ 3 ∂(μ.prod μ) = ∫ s, |s| ^ 3 ∂μ := by
    rw [MeasureTheory.integral_prod _ (h3.comp_fst μ)]
    simp [MeasureTheory.integral_const]
  have hs : ∫ p : ℝ × ℝ, |p.2| ^ 3 ∂(μ.prod μ) = ∫ s, |s| ^ 3 ∂μ := by
    rw [MeasureTheory.integral_prod _ (h3.comp_snd μ)]
    simp [MeasureTheory.integral_const]
  rw [hswap, hf, hs] at hint
  linarith

/-! ### Chen–Shao i.i.d. concentration inequality and Stein bound on `Measure.pi` -/

private theorem measureReal_sum_Icc_le {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (hmean : ∫ s, s ∂μ = 0)
    (hvar : ((m + 1 : ℕ) : ℝ) * ∫ s, s ^ 2 ∂μ = 1)
    {a b : ℝ} (hab : a ≤ b) :
    (Measure.pi fun _ : Fin m => μ).real {y | a ≤ ∑ k : Fin m, y k ∧ ∑ k : Fin m, y k ≤ b} ≤
      (b - a) + 4 * (((m + 1 : ℕ) : ℝ) * ∫ s, |s| ^ 3 ∂μ) := by
  set n : ℕ := m + 1
  set γ : ℝ := (n : ℝ) * ∫ s, |s| ^ 3 ∂μ
  set P := Measure.pi (fun _ : Fin n => μ)
  set ν := Measure.pi (fun _ : Fin m => μ)
  have hγ_pos : 0 < γ := by
    have hn : (0 : ℝ) < n := by positivity
    have h2pos : 0 < ∫ s, s ^ 2 ∂μ := by nlinarith
    have h3pos : 0 < ∫ s, |s| ^ 3 ∂μ := by
      by_contra h
      push Not at h
      have h0 : ∫ s, |s| ^ 3 ∂μ = 0 := le_antisymm h (integral_nonneg fun s => by positivity)
      have hae : ∀ᵐ s ∂μ, |s| ^ 3 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun s => by positivity)
          (integrable_abs_pow_three_of_memLp_three hμ)).mp h0
      have hae2 : ∀ᵐ s ∂μ, s ^ 2 = 0 := hae.mono fun s hs => by
        have habs0 : |s| = 0 := by
          by_contra hne
          exact (pow_pos (lt_of_le_of_ne (abs_nonneg s) (Ne.symm hne)) 3).ne' hs
        rw [abs_eq_zero.mp habs0]; norm_num
      have h2zero : ∫ s, s ^ 2 ∂μ = 0 := by rw [integral_congr_ae hae2, integral_zero]
      linarith
    positivity
  set δ : ℝ := 2 * γ
  have hδ_pos : 0 < δ := by positivity
  set R : ℝ := (b - a) / 2 + δ
  have hR_pos : 0 < R := by simp only [R]; linarith
  let g : ℝ → ℝ := fun w => max (-R) (min R (w - (a + b) / 2))
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
  have hg_mono : Monotone g := fun x y hxy =>
    max_le_max_left _ (min_le_min_left _ (by linarith))
  have hg_abs : ∀ w : ℝ, |g w| ≤ R := fun w => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_lin : ∀ w : ℝ, a - δ ≤ w → w ≤ b + δ → g w = w - (a + b) / 2 := fun w h1 h2 => by
    simp only [g, R]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hg_nonneg : ∀ w x : ℝ, 0 ≤ x * (g (w + x) - g w) := fun w x => by
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (sub_nonneg.mpr (hg_mono (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (hg_mono (by linarith)))
  have hg_step : ∀ w x : ℝ, a ≤ w → w ≤ b →
      |x| * min |x| δ ≤ x * (g (w + x) - g w) := by
    intro w x hwa hwb
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      set t := min x δ
      have ht0 : 0 ≤ t := le_min hx hδ_pos.le
      have htx : t ≤ x := min_le_left _ _
      have htδ : t ≤ δ := min_le_right _ _
      have hdiff : t ≤ g (w + x) - g w := by
        have hmono : g (w + t) ≤ g (w + x) := hg_mono (by linarith)
        rw [hg_lin (w + t) (by linarith) (by linarith)] at hmono
        rw [hg_lin w (by linarith) (by linarith)]
        linarith
      exact mul_le_mul_of_nonneg_left hdiff hx
    · rw [abs_of_nonpos hx]
      set t := min (-x) δ
      have ht0 : 0 ≤ t := le_min (by linarith) hδ_pos.le
      have htx : t ≤ -x := min_le_left _ _
      have htδ : t ≤ δ := min_le_right _ _
      have hdiff : t ≤ g w - g (w + x) := by
        have hmono : g (w + x) ≤ g (w - t) := hg_mono (by linarith)
        rw [hg_lin (w - t) (by linarith) (by linarith)] at hmono
        rw [hg_lin w (by linarith) (by linarith)]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (by linarith : 0 ≤ -x)
      linarith
  have hS_int : Integrable (fun v : Fin n → ℝ => ∑ i : Fin n, v i) P :=
    integrable_finsetSum Finset.univ fun i _ =>
      ((memLp_two_of_memLp_three hμ).comp_measurePreserving
        (measurePreserving_eval _ i)).integrable one_le_two
  have hWg_int : Integrable (fun v : Fin n → ℝ => (∑ i : Fin n, v i) * g (∑ i : Fin n, v i)) P :=
    (hS_int.abs.const_mul R).mono'
      (hS_int.aestronglyMeasurable.mul
        (hg_cont.comp_aestronglyMeasurable hS_int.aestronglyMeasurable))
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |∑ i, v i| * |g (∑ i, v i)| ≤ |∑ i, v i| * R :=
              mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _)
          _ = R * |∑ i, v i| := mul_comm _ _)
  have hupper : ∫ v : Fin n → ℝ, (∑ i : Fin n, v i) * g (∑ i : Fin n, v i) ∂P ≤ R := by
    calc ∫ v, (∑ i, v i) * g (∑ i, v i) ∂P
        ≤ ∫ v, R * |∑ i, v i| ∂P := integral_mono hWg_int (hS_int.abs.const_mul R) fun v => by
          calc (∑ i, v i) * g (∑ i, v i) ≤ |(∑ i, v i) * g (∑ i, v i)| := le_abs_self _
            _ = |∑ i, v i| * |g (∑ i, v i)| := abs_mul _ _
            _ ≤ |∑ i, v i| * R := mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _)
            _ = R * |∑ i, v i| := mul_comm _ _
      _ = R * ∫ v, |∑ i, v i| ∂P := integral_const_mul _ _
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left (integral_abs_sum_le_one hμ hmean hvar.le) hR_pos.le
      _ = R := mul_one R
  set I : Set (Fin m → ℝ) := {y | a ≤ ∑ k : Fin m, y k ∧ ∑ k : Fin m, y k ≤ b}
  have hI_meas : MeasurableSet I :=
    (measurableSet_Icc : MeasurableSet (Set.Icc a b)).preimage
      (Finset.measurable_sum Finset.univ fun k _ => measurable_pi_apply k)
  have hint_min : Integrable (fun x : ℝ => |x| * min |x| δ) μ :=
    ((integrable_id_of_memLp_three hμ).abs.const_mul δ).mono'
      (continuous_abs.mul (continuous_abs.min continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg x)
          (le_min (abs_nonneg x) hδ_pos.le))]
        calc |x| * min |x| δ ≤ |x| * δ :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg x)
          _ = δ * |x| := mul_comm _ _)
  have hterm : ∀ j : Fin n,
      ν.real I * (∫ x, |x| * min |x| δ ∂μ) ≤
        ∫ v : Fin n → ℝ, v j * g (∑ i : Fin n, v i) ∂P := by
    intro j
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin n => μ) j
    have heq : ∀ v : Fin n → ℝ, v j * g (∑ i : Fin n, v i) =
        (fun p : ℝ × (Fin m → ℝ) => p.1 * g (∑ k : Fin m, p.2 k + p.1))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) j v) := fun v => by
      rw [Fin.sum_univ_succAbove _ j]
      simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth, add_comm]
    have hcomp := hmp.integral_comp'
      (g := fun p : ℝ × (Fin m → ℝ) => p.1 * g (∑ k : Fin m, p.2 k + p.1))
    rw [show ∫ v : Fin n → ℝ, v j * g (∑ i : Fin n, v i) ∂P =
        ∫ v : Fin n → ℝ, (fun p : ℝ × (Fin m → ℝ) => p.1 * g (∑ k : Fin m, p.2 k + p.1))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) j v) ∂P
        from integral_congr_ae (ae_of_all _ heq), hcomp]
    have hint_g0 : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * g (∑ k : Fin m, p.2 k))
        (μ.prod ν) := by
      refine (integrable_id_of_memLp_three hμ).mul_prod
        (g := fun y : Fin m → ℝ => g (∑ k : Fin m, y k)) ?_
      refine Integrable.mono' (integrable_const R)
        (hg_cont.measurable.comp (Finset.measurable_sum Finset.univ fun k _ =>
          measurable_pi_apply k)).aestronglyMeasurable
        (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hg_abs _)
    have hzero : ∫ p : ℝ × (Fin m → ℝ), p.1 * g (∑ k : Fin m, p.2 k) ∂(μ.prod ν) = 0 := by
      rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => x)
        (g := fun y : Fin m → ℝ => g (∑ k : Fin m, y k)), hmean, zero_mul]
    have hint_gp : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * g (∑ k : Fin m, p.2 k + p.1))
        (μ.prod ν) := by
      refine (((integrable_id_of_memLp_three hμ).abs.const_mul R).comp_fst ν).mono' ?_ ?_
      · exact (measurable_fst.mul (hg_cont.measurable.comp
          ((Finset.measurable_sum Finset.univ fun k _ =>
            (measurable_pi_apply k).comp measurable_snd).add measurable_fst))).aestronglyMeasurable
      · exact ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |p.1| * |g (∑ k, p.2 k + p.1)| ≤ |p.1| * R :=
                mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _)
            _ = R * |p.1| := mul_comm _ _
    have hsub_eq : ∫ p : ℝ × (Fin m → ℝ), p.1 * g (∑ k : Fin m, p.2 k + p.1) ∂(μ.prod ν) =
        ∫ p : ℝ × (Fin m → ℝ), p.1 * (g (∑ k : Fin m, p.2 k + p.1) - g (∑ k : Fin m, p.2 k))
          ∂(μ.prod ν) := by
      rw [← sub_zero (∫ p, _ ∂(μ.prod ν)), ← hzero, ← integral_sub hint_gp hint_g0]
      exact integral_congr_ae (ae_of_all _ fun p => by ring)
    rw [hsub_eq]
    have hint_ind : Integrable (fun y : Fin m → ℝ => I.indicator (fun _ => (1 : ℝ)) y) ν :=
      (integrable_const (1 : ℝ)).indicator hI_meas
    have hprod_eq : ν.real I * (∫ x, |x| * min |x| δ ∂μ) =
        ∫ p : ℝ × (Fin m → ℝ), (|p.1| * min |p.1| δ) * I.indicator (fun _ => (1 : ℝ)) p.2
          ∂(μ.prod ν) := by
      rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => |x| * min |x| δ)
        (g := fun y : Fin m → ℝ => I.indicator (fun _ => (1 : ℝ)) y),
        integral_indicator_const _ hI_meas, smul_eq_mul, mul_one, mul_comm]
    rw [hprod_eq]
    refine integral_mono (hint_min.mul_prod hint_ind) ((hint_gp.sub hint_g0).congr
      (ae_of_all _ fun p => by dsimp only [Pi.sub_apply]; ring)) fun p => ?_
    by_cases hp : p.2 ∈ I
    · rw [Set.indicator_of_mem hp, mul_one]
      exact hg_step _ _ hp.1 hp.2
    · rw [Set.indicator_of_notMem hp, mul_zero]
      exact hg_nonneg _ _
  have hsum_terms : (n : ℝ) * (ν.real I * ∫ x, |x| * min |x| δ ∂μ) ≤ R := by
    have hsum_int : ∀ j : Fin n, Integrable (fun v : Fin n → ℝ => v j * g (∑ i, v i)) P :=
      fun j => by
        have hj : Integrable (fun v : Fin n → ℝ => v j) P :=
          ((memLp_two_of_memLp_three hμ).comp_measurePreserving
            (measurePreserving_eval _ j)).integrable one_le_two
        exact (hj.abs.const_mul R).mono'
          (hj.aestronglyMeasurable.mul
            (hg_cont.comp_aestronglyMeasurable hS_int.aestronglyMeasurable))
          (ae_of_all _ fun v => by
            rw [Real.norm_eq_abs, abs_mul]
            calc |v j| * |g (∑ i, v i)| ≤ |v j| * R :=
                  mul_le_mul_of_nonneg_left (hg_abs _) (abs_nonneg _)
              _ = R * |v j| := mul_comm _ _)
    calc (n : ℝ) * (ν.real I * ∫ x, |x| * min |x| δ ∂μ)
        = ∑ _j : Fin n, (ν.real I * ∫ x, |x| * min |x| δ ∂μ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin n, ∫ v : Fin n → ℝ, v j * g (∑ i, v i) ∂P :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ∫ v : Fin n → ℝ, ∑ j : Fin n, v j * g (∑ i, v i) ∂P :=
          (integral_finsetSum _ fun j _ => hsum_int j).symm
      _ = ∫ v : Fin n → ℝ, (∑ j : Fin n, v j) * g (∑ i, v i) ∂P := by
          simp_rw [← Finset.sum_mul]
      _ ≤ R := hupper
  have htrunc : (1 / 2 : ℝ) ≤ (n : ℝ) * ∫ x, |x| * min |x| δ ∂μ := by
    have hpt : ∀ x : ℝ, x ^ 2 - |x| ^ 3 / δ ≤ |x| * min |x| δ := fun x => by
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hsq]
      rcases le_total |x| δ with hle | hge
      · rw [min_eq_left hle]
        have : 0 ≤ |x| ^ 3 / δ := by positivity
        nlinarith
      · rw [min_eq_right hge]
        have h1 : |x| ^ 2 * δ ≤ |x| ^ 3 := by
          have : |x| ^ 3 = |x| ^ 2 * |x| := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
        have h2 : |x| ^ 2 ≤ |x| ^ 3 / δ := (le_div_iff₀ hδ_pos).mpr h1
        have h3 : 0 ≤ |x| * δ := by positivity
        linarith
    have hle := integral_mono
      ((integrable_sq_of_memLp_three hμ).sub
        ((integrable_abs_pow_three_of_memLp_three hμ).div_const δ))
      hint_min hpt
    dsimp only [Pi.sub_apply] at hle
    rw [integral_sub (integrable_sq_of_memLp_three hμ)
      ((integrable_abs_pow_three_of_memLp_three hμ).div_const δ), integral_div] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    have hrhs : (n : ℝ) * (∫ s, s ^ 2 ∂μ - (∫ s, |s| ^ 3 ∂μ) / δ) = 1 / 2 := by
      have : (n : ℝ) * (∫ s, s ^ 2 ∂μ - (∫ s, |s| ^ 3 ∂μ) / δ) =
          (n : ℝ) * ∫ s, s ^ 2 ∂μ - ((n : ℝ) * ∫ s, |s| ^ 3 ∂μ) / δ := by ring
      rw [this, hvar]
      change 1 - γ / (2 * γ) = 1 / 2
      field_simp; ring
    linarith
  have hfinal : (1 / 2 : ℝ) * ν.real I ≤ R := by
    have hnn : 0 ≤ ν.real I := measureReal_nonneg
    have h1 : (1 / 2 : ℝ) * ν.real I ≤ ((n : ℝ) * ∫ x, |x| * min |x| δ ∂μ) * ν.real I :=
      mul_le_mul_of_nonneg_right htrunc hnn
    linarith
  change ν.real I ≤ (b - a) + 4 * γ
  have hR_def : R = (b - a) / 2 + 2 * γ := rfl
  linarith

/-- **Berry–Esseen bound on `Measure.pi`** (explicit constant `20`): for `n ≥ 1` i.i.d. real
coordinates with law `μ ∈ L³`, mean `0`, and variance `1 / n`, the CDF of their sum differs from
the standard Gaussian CDF by at most `20 · n · E[|ξ|³]`. -/
theorem berry_esseen_pi {n : ℕ} (hn : 0 < n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (hmean : ∫ s, s ∂μ = 0)
    (hvar : (n : ℝ) * ∫ s, s ^ 2 ∂μ = 1) (z : ℝ) :
    |(Measure.pi fun _ : Fin n => μ).real {v | ∑ i : Fin n, v i ≤ z} -
        cdf (gaussianReal 0 1) z| ≤
      20 * ((n : ℝ) * ∫ s, |s| ^ 3 ∂μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set P := Measure.pi (fun _ : Fin (m + 1) => μ)
  set ν := Measure.pi (fun _ : Fin m => μ)
  set γ : ℝ := ((m + 1 : ℕ) : ℝ) * ∫ s, |s| ^ 3 ∂μ
  have hS_meas : Measurable (fun v : Fin (m + 1) → ℝ => ∑ i : Fin (m + 1), v i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hSm_meas : Measurable (fun y : Fin m → ℝ => ∑ k : Fin m, y k) :=
    Finset.measurable_sum Finset.univ fun k _ => measurable_pi_apply k
  have hS_int : Integrable (fun v : Fin (m + 1) → ℝ => ∑ i : Fin (m + 1), v i) P :=
    integrable_finsetSum Finset.univ fun i _ =>
      ((memLp_two_of_memLp_three hμ).comp_measurePreserving
        (measurePreserving_eval _ i)).integrable one_le_two
  have hE_abs_Sm : ∫ y : Fin m → ℝ, |∑ k : Fin m, y k| ∂ν ≤ 1 := by
    refine integral_abs_sum_le_one hμ hmean ?_
    have hnn : 0 ≤ ∫ s, s ^ 2 ∂μ := integral_nonneg fun s => sq_nonneg s
    have hcast : ((m : ℝ) + 1) * ∫ s, s ^ 2 ∂μ = 1 := by exact_mod_cast hvar
    nlinarith
  have hdiff_bound : ∀ u : ℝ,
      ∫ y : Fin m → ℝ, |steinDeriv z (∑ k : Fin m, y k + u) - steinDeriv z (∑ k : Fin m, y k)|
          ∂ν ≤
        8 * |u| + 4 * γ := by
    intro u
    set J : Set (Fin m → ℝ) :=
      {y | z - |u| ≤ ∑ k : Fin m, y k ∧ ∑ k : Fin m, y k ≤ z + |u|}
    have hJ_meas : MeasurableSet J :=
      (measurableSet_Icc : MeasurableSet (Set.Icc (z - |u|) (z + |u|))).preimage hSm_meas
    have hSm_int : Integrable (fun y : Fin m → ℝ => ∑ k : Fin m, y k) ν :=
      integrable_finsetSum Finset.univ fun k _ =>
        ((memLp_two_of_memLp_three hμ).comp_measurePreserving
          (measurePreserving_eval _ k)).integrable one_le_two
    have hint_lhs : Integrable (fun y : Fin m → ℝ =>
        |steinDeriv z (∑ k : Fin m, y k + u) - steinDeriv z (∑ k : Fin m, y k)|) ν := by
      refine Integrable.mono' (integrable_const (4 : ℝ)) ?_ (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_abs]
        have hb1 := abs_steinDeriv_le_two z (∑ k, y k + u)
        have hb2 := abs_steinDeriv_le_two z (∑ k, y k)
        exact (abs_sub _ _).trans (by linarith))
      exact (continuous_abs.measurable.comp
        (((measurable_steinDeriv z).comp (hSm_meas.add measurable_const)).sub
          ((measurable_steinDeriv z).comp hSm_meas))).aestronglyMeasurable
    have hint_lin : Integrable (fun y : Fin m → ℝ => (4 + 2 * |∑ k : Fin m, y k|) * |u|) ν :=
      ((integrable_const (4 : ℝ)).add (hSm_int.abs.const_mul 2)).mul_const |u|
    have hint_rhs : Integrable (fun y : Fin m → ℝ =>
        (4 + 2 * |∑ k : Fin m, y k|) * |u| + J.indicator (fun _ => (1 : ℝ)) y) ν :=
      hint_lin.add ((integrable_const (1 : ℝ)).indicator hJ_meas)
    have hmono := integral_mono hint_lhs hint_rhs fun y => by
      have h := abs_steinDeriv_sub_le z (∑ k, y k) u
      by_cases hy : y ∈ J
      · rw [Set.indicator_of_mem hy]
        have h1 : z - |u| ≤ ∑ k, y k ∧ ∑ k, y k ≤ z + |u| := hy
        simp only [h1] at h
        exact h
      · rw [Set.indicator_of_notMem hy, add_zero]
        have h1 : ¬(z - |u| ≤ ∑ k, y k ∧ ∑ k, y k ≤ z + |u|) := hy
        simp only [h1, ite_false, add_zero] at h
        exact h
    rw [integral_add hint_lin ((integrable_const (1 : ℝ)).indicator hJ_meas),
      integral_mul_const, integral_add (integrable_const (4 : ℝ)) (hSm_int.abs.const_mul 2),
      integral_const, integral_const_mul, integral_indicator_const _ hJ_meas,
      measureReal_univ_one, smul_eq_mul, one_mul, smul_eq_mul, mul_one] at hmono
    have hconc := measureReal_sum_Icc_le hμ hmean hvar
      (a := z - |u|) (b := z + |u|) (by linarith [abs_nonneg u])
    have hlen : (z + |u|) - (z - |u|) = 2 * |u| := by ring
    rw [hlen] at hconc
    have hlin : (4 + 2 * ∫ y, |∑ k, y k| ∂ν) * |u| ≤ 6 * |u| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg u)
    linarith
  have hWf_int : Integrable (fun v : Fin (m + 1) → ℝ =>
      (∑ i : Fin (m + 1), v i) * steinSol z (∑ i : Fin (m + 1), v i)) P :=
    (hS_int.abs.const_mul 2).mono'
      (hS_int.aestronglyMeasurable.mul
        ((continuous_steinSol z).comp_aestronglyMeasurable hS_int.aestronglyMeasurable))
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (steinSol_bounds z _).1]
        have hf2 : steinSol z (∑ i, v i) ≤ 2 :=
          (steinSol_bounds z _).2.1.trans sqrt_pi_div_two_le_two
        calc |∑ i, v i| * steinSol z (∑ i, v i) ≤ |∑ i, v i| * 2 :=
              mul_le_mul_of_nonneg_left hf2 (abs_nonneg _)
          _ = 2 * |∑ i, v i| := mul_comm _ _)
  have hh_int : Integrable (fun v : Fin (m + 1) → ℝ => steinDeriv z (∑ i : Fin (m + 1), v i)) P :=
    Integrable.mono' (integrable_const (2 : ℝ))
      ((measurable_steinDeriv z).comp hS_meas).aestronglyMeasurable
      (ae_of_all _ fun v => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two z _)
  have hstein_lhs : P.real {v | ∑ i : Fin (m + 1), v i ≤ z} - cdf (gaussianReal 0 1) z =
      ∫ v : Fin (m + 1) → ℝ,
        (steinDeriv z (∑ i : Fin (m + 1), v i) -
          (∑ i : Fin (m + 1), v i) * steinSol z (∑ i : Fin (m + 1), v i)) ∂P := by
    have hset_meas : MeasurableSet {v : Fin (m + 1) → ℝ | ∑ i : Fin (m + 1), v i ≤ z} :=
      measurableSet_Iic.preimage hS_meas
    have hpt : (fun v : Fin (m + 1) → ℝ =>
        steinDeriv z (∑ i, v i) - (∑ i, v i) * steinSol z (∑ i, v i)) =
        fun v => ({v : Fin (m + 1) → ℝ | ∑ i, v i ≤ z}.indicator (fun _ => (1 : ℝ)) v) -
          cdf (gaussianReal 0 1) z := by
      ext v
      rw [steinDeriv_eq]
      by_cases hv : ∑ i, v i ≤ z <;> simp [hv]; ring
    rw [hpt, integral_sub ((integrable_const (1 : ℝ)).indicator hset_meas) (integrable_const _),
      integral_indicator_const _ hset_meas, integral_const, measureReal_univ_one,
      smul_eq_mul, mul_one, smul_eq_mul, one_mul]
  rw [hstein_lhs, integral_sub hh_int hWf_int]
  have hE_h_eq : ∫ v : Fin (m + 1) → ℝ, steinDeriv z (∑ i : Fin (m + 1), v i) ∂P =
      ∫ p : ℝ × (Fin m → ℝ), steinDeriv z (∑ k : Fin m, p.2 k + p.1) ∂(μ.prod ν) := by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (0 : Fin (m + 1))
    have heq : ∀ v : Fin (m + 1) → ℝ, steinDeriv z (∑ i : Fin (m + 1), v i) =
        (fun p : ℝ × (Fin m → ℝ) => steinDeriv z (∑ k : Fin m, p.2 k + p.1))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 v) := fun v => by
      simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ, Fin.tail, add_comm]
    have hcomp := hmp.integral_comp'
      (g := fun p : ℝ × (Fin m → ℝ) => steinDeriv z (∑ k : Fin m, p.2 k + p.1))
    rw [show ∫ v : Fin (m + 1) → ℝ, steinDeriv z (∑ i : Fin (m + 1), v i) ∂P =
        ∫ v : Fin (m + 1) → ℝ,
          (fun p : ℝ × (Fin m → ℝ) => steinDeriv z (∑ k : Fin m, p.2 k + p.1))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 v) ∂P
        from integral_congr_ae (ae_of_all _ heq), hcomp]
  have hE_Wf_eq : ∫ v : Fin (m + 1) → ℝ,
        (∑ i : Fin (m + 1), v i) * steinSol z (∑ i : Fin (m + 1), v i) ∂P =
      ((m + 1 : ℕ) : ℝ) *
        ∫ p : ℝ × (Fin m → ℝ),
          p.1 * (steinSol z (∑ k : Fin m, p.2 k + p.1) - steinSol z (∑ k : Fin m, p.2 k))
            ∂(μ.prod ν) := by
    have hterm_eq : ∀ j : Fin (m + 1),
        ∫ v : Fin (m + 1) → ℝ, v j * steinSol z (∑ i : Fin (m + 1), v i) ∂P =
          ∫ p : ℝ × (Fin m → ℝ),
            p.1 * (steinSol z (∑ k : Fin m, p.2 k + p.1) - steinSol z (∑ k : Fin m, p.2 k))
              ∂(μ.prod ν) := by
      intro j
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) j
      have heq : ∀ v : Fin (m + 1) → ℝ, v j * steinSol z (∑ i : Fin (m + 1), v i) =
          (fun p : ℝ × (Fin m → ℝ) => p.1 * steinSol z (∑ k : Fin m, p.2 k + p.1))
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j v) := fun v => by
        rw [Fin.sum_univ_succAbove _ j]
        simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth, add_comm]
      have hcomp := hmp.integral_comp'
        (g := fun p : ℝ × (Fin m → ℝ) => p.1 * steinSol z (∑ k : Fin m, p.2 k + p.1))
      rw [show ∫ v : Fin (m + 1) → ℝ, v j * steinSol z (∑ i : Fin (m + 1), v i) ∂P =
          ∫ v : Fin (m + 1) → ℝ,
            (fun p : ℝ × (Fin m → ℝ) => p.1 * steinSol z (∑ k : Fin m, p.2 k + p.1))
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j v) ∂P
          from integral_congr_ae (ae_of_all _ heq), hcomp]
      have hf2 : ∀ w : ℝ, |steinSol z w| ≤ 2 := fun w => by
        rw [abs_of_pos (steinSol_bounds z w).1]
        exact (steinSol_bounds z w).2.1.trans sqrt_pi_div_two_le_two
      have hint1 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          p.1 * steinSol z (∑ k : Fin m, p.2 k + p.1)) (μ.prod ν) :=
        (((integrable_id_of_memLp_three hμ).abs.const_mul 2).comp_fst ν).mono'
          (measurable_fst.mul ((continuous_steinSol z).measurable.comp
            ((hSm_meas.comp measurable_snd).add measurable_fst))).aestronglyMeasurable
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_mul]
            calc |p.1| * |steinSol z _| ≤ |p.1| * 2 :=
                  mul_le_mul_of_nonneg_left (hf2 _) (abs_nonneg _)
              _ = 2 * |p.1| := mul_comm _ _)
      have hint0 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          p.1 * steinSol z (∑ k : Fin m, p.2 k)) (μ.prod ν) :=
        (integrable_id_of_memLp_three hμ).mul_prod
          (Integrable.mono' (integrable_const (2 : ℝ))
            ((continuous_steinSol z).measurable.comp hSm_meas).aestronglyMeasurable
            (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hf2 _))
      have hzero : ∫ p : ℝ × (Fin m →
        ℝ), p.1 * steinSol z (∑ k : Fin m, p.2 k) ∂(μ.prod ν) = 0 := by
        rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => x)
          (g := fun y : Fin m → ℝ => steinSol z (∑ k : Fin m, y k)), hmean, zero_mul]
      rw [← sub_zero (∫ p, _ ∂(μ.prod ν)), ← hzero, ← integral_sub hint1 hint0]
      exact integral_congr_ae (ae_of_all _ fun p => by ring)
    have hsum_int : ∀ j : Fin (m + 1),
        Integrable (fun v : Fin (m + 1) → ℝ => v j * steinSol z (∑ i, v i)) P := fun j => by
      have hj : Integrable (fun v : Fin (m + 1) → ℝ => v j) P :=
        ((memLp_two_of_memLp_three hμ).comp_measurePreserving
          (measurePreserving_eval _ j)).integrable one_le_two
      exact (hj.abs.const_mul 2).mono'
        (hj.aestronglyMeasurable.mul
          ((continuous_steinSol z).comp_aestronglyMeasurable hS_int.aestronglyMeasurable))
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (steinSol_bounds z _).1]
          have hf2 : steinSol z (∑ i, v i) ≤ 2 :=
            (steinSol_bounds z _).2.1.trans sqrt_pi_div_two_le_two
          calc |v j| * steinSol z (∑ i, v i) ≤ |v j| * 2 :=
                mul_le_mul_of_nonneg_left hf2 (abs_nonneg _)
            _ = 2 * |v j| := mul_comm _ _)
    calc ∫ v, (∑ i, v i) * steinSol z (∑ i, v i) ∂P
        = ∫ v, ∑ j : Fin (m + 1), v j * steinSol z (∑ i, v i) ∂P := by
          simp_rw [Finset.sum_mul]
      _ = ∑ j : Fin (m + 1), ∫ v, v j * steinSol z (∑ i, v i) ∂P :=
          integral_finsetSum _ fun j _ => hsum_int j
      _ = ∑ _j : Fin (m + 1), _ := Finset.sum_congr rfl fun j _ => hterm_eq j
      _ = ((m + 1 : ℕ) : ℝ) * _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set E0 : ℝ := ∫ y : Fin m → ℝ, steinDeriv z (∑ k : Fin m, y k) ∂ν
  have hint_h1 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      steinDeriv z (∑ k : Fin m, p.2 k + p.1)) (μ.prod ν) :=
    Integrable.mono' (integrable_const (2 : ℝ))
      ((measurable_steinDeriv z).comp
        ((hSm_meas.comp measurable_snd).add measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two z _)
  have hint_h0 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      steinDeriv z (∑ k : Fin m, p.2 k)) (μ.prod ν) :=
    Integrable.mono' (integrable_const (2 : ℝ))
      ((measurable_steinDeriv z).comp (hSm_meas.comp measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two z _)
  have hpiece1 : |∫ p : ℝ × (Fin m → ℝ), steinDeriv z (∑ k : Fin m, p.2 k + p.1) ∂(μ.prod ν) -
      E0| ≤ 12 * γ := by
    have hE0_prod : E0 = ∫ p : ℝ × (Fin m → ℝ), steinDeriv z (∑ k : Fin m, p.2 k) ∂(μ.prod ν) := by
      rw [MeasureTheory.integral_prod _ hint_h0]
      simp [E0, MeasureTheory.integral_const]
    rw [hE0_prod, ← integral_sub hint_h1 hint_h0]
    have hprod_sub : |∫ p : ℝ × (Fin m → ℝ),
          (steinDeriv z (∑ k, p.2 k + p.1) - steinDeriv z (∑ k, p.2 k)) ∂(μ.prod ν)| ≤
        ∫ x : ℝ, (8 * |x| + 4 * γ) ∂μ := by
      calc |∫ p, (steinDeriv z (∑ k, p.2 k + p.1) - steinDeriv z (∑ k, p.2 k)) ∂(μ.prod ν)|
          ≤ ∫ p, |steinDeriv z (∑ k, p.2 k + p.1) - steinDeriv z (∑ k, p.2 k)| ∂(μ.prod ν) :=
            abs_integral_le_integral_abs
        _ = ∫ x, ∫ y, |steinDeriv z (∑ k, y k + x) - steinDeriv z (∑ k, y k)| ∂ν ∂μ :=
            MeasureTheory.integral_prod _ (hint_h1.sub hint_h0).abs
        _ ≤ ∫ x, (8 * |x| + 4 * γ) ∂μ :=
            integral_mono (hint_h1.sub hint_h0).abs.integral_prod_left
              (((integrable_id_of_memLp_three hμ).abs.const_mul 8).add (integrable_const _))
              fun x => hdiff_bound x
    rw [integral_add ((integrable_id_of_memLp_three hμ).abs.const_mul 8) (integrable_const _),
      integral_const_mul, integral_const, measureReal_univ_one, smul_eq_mul, one_mul]
      at hprod_sub
    have hlyap : 8 * ∫ x, |x| ∂μ ≤ 8 * γ := by
      have h1 := mul_integral_abs_le_abs_pow_three hμ
      have h2 : ∫ x, |x| ∂μ = ((m + 1 : ℕ) : ℝ) * (∫ s, s ^ 2 ∂μ) * ∫ x, |x| ∂μ := by
        rw [hvar, one_mul]
      rw [h2, mul_assoc]
      have h3 : ((m + 1 : ℕ) : ℝ) * ((∫ s, s ^ 2 ∂μ) * ∫ x, |x| ∂μ) ≤ γ :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith
    linarith
  have hpiece2 : |((m + 1 : ℕ) : ℝ) *
      (∫ p : ℝ × (Fin m → ℝ),
        p.1 * (steinSol z (∑ k : Fin m, p.2 k + p.1) - steinSol z (∑ k : Fin m, p.2 k))
          ∂(μ.prod ν)) - E0| ≤ 8 * γ := by
    have hE0_sq : E0 = ((m + 1 : ℕ) : ℝ) *
        ∫ p : ℝ × (Fin m → ℝ), p.1 ^ 2 * steinDeriv z (∑ k : Fin m, p.2 k) ∂(μ.prod ν) := by
      rw [MeasureTheory.integral_prod_mul (f := fun x : ℝ => x ^ 2)
        (g := fun y : Fin m → ℝ => steinDeriv z (∑ k : Fin m, y k)), ← mul_assoc, hvar, one_mul]
    rw [hE0_sq, ← mul_sub]
    set lamI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hlamI_prob : IsProbabilityMeasure lamI := by
      constructor
      simp [lamI, Real.volume_Ioc]
    have hF_rew : ∀ p : ℝ × (Fin m → ℝ),
        p.1 * (steinSol z (∑ k : Fin m, p.2 k + p.1) - steinSol z (∑ k : Fin m, p.2 k)) -
          p.1 ^ 2 * steinDeriv z (∑ k : Fin m, p.2 k) =
        ∫ u, p.1 ^ 2 * (steinDeriv z (∑ k : Fin m, p.2 k + u * p.1) -
          steinDeriv z (∑ k : Fin m, p.2 k)) ∂lamI := fun p => by
      rw [steinSol_add_sub_eq_mul_integral z (∑ k, p.2 k) p.1]
      have h1 : p.1 * (p.1 * ∫ u, steinDeriv z (∑ k, p.2 k + u * p.1) ∂lamI) =
          ∫ u, p.1 ^ 2 * steinDeriv z (∑ k, p.2 k + u * p.1) ∂lamI := by
        rw [integral_const_mul]; ring
      have h2 : p.1 ^ 2 * steinDeriv z (∑ k, p.2 k) =
          ∫ _u, p.1 ^ 2 * steinDeriv z (∑ k, p.2 k) ∂lamI := by
        rw [integral_const, measureReal_univ_one, smul_eq_mul, one_mul]
      have hint_u1 : Integrable (fun u : ℝ =>
          p.1 ^ 2 * steinDeriv z (∑ k : Fin m, p.2 k + u * p.1)) lamI :=
        Integrable.mono' (integrable_const (2 * p.1 ^ 2))
          (measurable_const.mul ((measurable_steinDeriv z).comp
            (measurable_const.add (measurable_id.mul measurable_const)))).aestronglyMeasurable
          (ae_of_all _ fun _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg p.1)]
            calc p.1 ^ 2 * |steinDeriv z _| ≤ p.1 ^ 2 * 2 :=
                  mul_le_mul_of_nonneg_left (abs_steinDeriv_le_two z _) (sq_nonneg _)
              _ = 2 * p.1 ^ 2 := mul_comm _ _)
      rw [h1, h2, ← integral_sub hint_u1 (integrable_const _)]
      exact integral_congr_ae (ae_of_all _ fun _ => by ring)
    have hint_A : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        p.1 * (steinSol z (∑ k : Fin m, p.2 k + p.1) - steinSol z (∑ k : Fin m, p.2 k)))
        (μ.prod ν) := by
      have hf2 : ∀ w : ℝ, |steinSol z w| ≤ 2 := fun w => by
        rw [abs_of_pos (steinSol_bounds z w).1]
        exact (steinSol_bounds z w).2.1.trans sqrt_pi_div_two_le_two
      refine (((integrable_id_of_memLp_three hμ).abs.const_mul 4).comp_fst ν).mono' ?_
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          have hsub : |steinSol z (∑ k, p.2 k + p.1) - steinSol z (∑ k, p.2 k)| ≤ 4 :=
            (abs_sub _ _).trans (by linarith [hf2 (∑ k, p.2 k + p.1), hf2 (∑ k, p.2 k)])
          calc |p.1| * |steinSol z _ - steinSol z _| ≤ |p.1| * 4 :=
                mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
            _ = 4 * |p.1| := mul_comm _ _)
      exact (measurable_fst.mul (((continuous_steinSol z).measurable.comp
        ((hSm_meas.comp measurable_snd).add measurable_fst)).sub
        ((continuous_steinSol z).measurable.comp (hSm_meas.comp measurable_snd))))
        |>.aestronglyMeasurable
    have hint_B : Integrable (fun p : ℝ × (Fin m → ℝ) =>
        p.1 ^ 2 * steinDeriv z (∑ k : Fin m, p.2 k)) (μ.prod ν) :=
      (integrable_sq_of_memLp_three hμ).mul_prod
        (Integrable.mono' (integrable_const (2 : ℝ))
          ((measurable_steinDeriv z).comp hSm_meas).aestronglyMeasurable
          (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two z _))
    rw [← integral_sub hint_A hint_B]
    have hbig_int : Integrable (fun q : (ℝ × (Fin m → ℝ)) × ℝ =>
        |q.1.1 ^ 2 * (steinDeriv z (∑ k : Fin m, q.1.2 k + q.2 * q.1.1) -
          steinDeriv z (∑ k : Fin m, q.1.2 k))|) ((μ.prod ν).prod lamI) := by
      refine ((((integrable_sq_of_memLp_three hμ).const_mul 4).comp_fst ν).comp_fst lamI).mono' ?_
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg q.1.1)]
          have hb1 := abs_steinDeriv_le_two z (∑ k, q.1.2 k + q.2 * q.1.1)
          have hb2 := abs_steinDeriv_le_two z (∑ k, q.1.2 k)
          have h4 : |steinDeriv z (∑ k, q.1.2 k + q.2 * q.1.1) -
              steinDeriv z (∑ k, q.1.2 k)| ≤ 4 := (abs_sub _ _).trans (by linarith)
          calc q.1.1 ^ 2 * |steinDeriv z _ - steinDeriv z _| ≤ q.1.1 ^ 2 * 4 :=
                mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
            _ = 4 * q.1.1 ^ 2 := mul_comm _ _)
      have hmeas_q : Measurable (fun q : (ℝ × (Fin m → ℝ)) × ℝ =>
          q.1.1 ^ 2 * (steinDeriv z (∑ k : Fin m, q.1.2 k + q.2 * q.1.1) -
            steinDeriv z (∑ k : Fin m, q.1.2 k))) :=
        ((measurable_fst.comp measurable_fst).pow_const 2).mul
          (((measurable_steinDeriv z).comp
            ((hSm_meas.comp (measurable_snd.comp measurable_fst)).add
              (measurable_snd.mul (measurable_fst.comp measurable_fst)))).sub
            ((measurable_steinDeriv z).comp (hSm_meas.comp (measurable_snd.comp measurable_fst))))
      exact (continuous_abs.measurable.comp hmeas_q).aestronglyMeasurable
    have hint_id_lamI : Integrable (fun u : ℝ => u) lamI :=
      (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
          rw [Real.norm_eq_abs, abs_of_nonneg hu.1.le]; exact hu.2)
    have hinner : |∫ p : ℝ × (Fin m → ℝ),
          (p.1 * (steinSol z (∑ k, p.2 k + p.1) - steinSol z (∑ k, p.2 k)) -
            p.1 ^ 2 * steinDeriv z (∑ k, p.2 k)) ∂(μ.prod ν)| ≤
        4 * ∫ x, |x| ^ 3 ∂μ + 4 * γ * ∫ x, x ^ 2 ∂μ := by
      calc |∫ p, (p.1 * (steinSol z (∑ k, p.2 k + p.1) - steinSol z (∑ k, p.2 k)) -
              p.1 ^ 2 * steinDeriv z (∑ k, p.2 k)) ∂(μ.prod ν)|
          = |∫ p, ∫ u, p.1 ^ 2 * (steinDeriv z (∑ k, p.2 k + u * p.1) -
              steinDeriv z (∑ k, p.2 k)) ∂lamI ∂(μ.prod ν)| := by simp_rw [hF_rew]
        _ ≤ ∫ p, |∫ u, p.1 ^ 2 * (steinDeriv z (∑ k, p.2 k + u * p.1) -
              steinDeriv z (∑ k, p.2 k)) ∂lamI| ∂(μ.prod ν) := abs_integral_le_integral_abs
        _ ≤ ∫ p, ∫ u, |p.1 ^ 2 * (steinDeriv z (∑ k, p.2 k + u * p.1) -
              steinDeriv z (∑ k, p.2 k))| ∂lamI ∂(μ.prod ν) := by
            refine integral_mono ?_ hbig_int.integral_prod_left fun _ =>
              abs_integral_le_integral_abs
            have : (fun p : ℝ × (Fin m → ℝ) =>
                |∫ u, p.1 ^ 2 * (steinDeriv z (∑ k, p.2 k + u * p.1) -
                  steinDeriv z (∑ k, p.2 k)) ∂lamI|) =
                fun p => |p.1 * (steinSol z (∑ k, p.2 k + p.1) - steinSol z (∑ k, p.2 k)) -
                  p.1 ^ 2 * steinDeriv z (∑ k, p.2 k)| := by ext p; rw [← hF_rew]
            rw [this]
            exact (hint_A.sub hint_B).abs
        _ = ∫ u, ∫ p, |p.1 ^ 2 * (steinDeriv z (∑ k, p.2 k + u * p.1) -
              steinDeriv z (∑ k, p.2 k))| ∂(μ.prod ν) ∂lamI := by
            rw [← MeasureTheory.integral_prod _ hbig_int,
              MeasureTheory.integral_prod_symm _ hbig_int]
        _ ≤ ∫ u, (8 * u * ∫ x, |x| ^ 3 ∂μ + 4 * γ * ∫ x, x ^ 2 ∂μ) ∂lamI := by
            refine integral_mono_ae hbig_int.integral_prod_right ?_ ?_
            · exact ((hint_id_lamI.const_mul 8).mul_const _).add (integrable_const _)
            · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              have hu0 : 0 ≤ u := hu.1.le
              have hslice : Integrable (fun p : ℝ × (Fin m → ℝ) =>
                  |p.1 ^ 2 * (steinDeriv z (∑ k, p.2 k + u * p.1) -
                    steinDeriv z (∑ k, p.2 k))|) (μ.prod ν) := by
                refine (((integrable_sq_of_memLp_three hμ).const_mul 4).comp_fst ν).mono' ?_
                  (ae_of_all _ fun p => by
                    rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg p.1)]
                    have hb1 := abs_steinDeriv_le_two z (∑ k, p.2 k + u * p.1)
                    have hb2 := abs_steinDeriv_le_two z (∑ k, p.2 k)
                    have h4 : |steinDeriv z (∑ k, p.2 k + u * p.1) -
                        steinDeriv z (∑ k, p.2 k)| ≤ 4 := (abs_sub _ _).trans (by linarith)
                    calc p.1 ^ 2 * |steinDeriv z _ - steinDeriv z _| ≤ p.1 ^ 2 * 4 :=
                          mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
                      _ = 4 * p.1 ^ 2 := mul_comm _ _)
                exact (continuous_abs.measurable.comp ((measurable_fst.pow_const 2).mul
                  (((measurable_steinDeriv z).comp
                    ((hSm_meas.comp measurable_snd).add (measurable_const.mul measurable_fst))).sub
                    ((measurable_steinDeriv z).comp
                      (hSm_meas.comp measurable_snd))))).aestronglyMeasurable
              rw [MeasureTheory.integral_prod _ hslice]
              have hbound_x : ∀ x : ℝ,
                  ∫ y, |x ^ 2 * (steinDeriv z (∑ k, y k + u * x) -
                    steinDeriv z (∑ k, y k))| ∂ν ≤
                  8 * u * |x| ^ 3 + 4 * γ * x ^ 2 := fun x => by
                have hpull : ∀ y : Fin m → ℝ,
                    |x ^ 2 * (steinDeriv z (∑ k, y k + u * x) - steinDeriv z (∑ k, y k))| =
                    x ^ 2 * |steinDeriv z (∑ k, y k + u * x) - steinDeriv z (∑ k, y k)| :=
                  fun y => by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
                simp_rw [hpull, integral_const_mul]
                have hdb := hdiff_bound (u * x)
                rw [abs_mul, abs_of_nonneg hu0] at hdb
                have hmul := mul_le_mul_of_nonneg_left hdb (sq_nonneg x)
                have hcub : x ^ 2 * (8 * (u * |x|) + 4 * γ) =
                    8 * u * |x| ^ 3 + 4 * γ * x ^ 2 := by
                  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
                  calc x ^ 2 * (8 * (u * |x|) + 4 * γ)
                      = 8 * u * (x ^ 2 * |x|) + 4 * γ * x ^ 2 := by ring
                    _ = 8 * u * (|x| ^ 2 * |x|) + 4 * γ * x ^ 2 := by rw [hsq]
                    _ = 8 * u * |x| ^ 3 + 4 * γ * x ^ 2 := by ring
                linarith
              calc ∫ x, ∫ y, |x ^ 2 * (steinDeriv z (∑ k, y k + u * x) -
                      steinDeriv z (∑ k, y k))| ∂ν ∂μ
                  ≤ ∫ x, (8 * u * |x| ^ 3 + 4 * γ * x ^ 2) ∂μ :=
                    integral_mono hslice.integral_prod_left
                      (((integrable_abs_pow_three_of_memLp_three hμ).const_mul (8 * u)).add
                        ((integrable_sq_of_memLp_three hμ).const_mul (4 * γ))) hbound_x
                _ = 8 * u * ∫ x, |x| ^ 3 ∂μ + 4 * γ * ∫ x, x ^ 2 ∂μ := by
                    rw [integral_add
                      ((integrable_abs_pow_three_of_memLp_three hμ).const_mul (8 * u))
                      ((integrable_sq_of_memLp_three hμ).const_mul (4 * γ)),
                      integral_const_mul, integral_const_mul]
        _ = 4 * ∫ x, |x| ^ 3 ∂μ + 4 * γ * ∫ x, x ^ 2 ∂μ := by
            rw [integral_add ((hint_id_lamI.const_mul 8).mul_const _) (integrable_const _),
              integral_mul_const, integral_const_mul, integral_const, measureReal_univ_one,
              smul_eq_mul, one_mul]
            have hint_u : ∫ u, u ∂lamI = 1 / 2 := by
              rw [← intervalIntegral.integral_of_le zero_le_one]
              simp
            rw [hint_u]; ring
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (m + 1))]
    calc ((m + 1 : ℕ) : ℝ) * |∫ p, _ ∂(μ.prod ν)|
        ≤ ((m + 1 : ℕ) : ℝ) * (4 * ∫ x, |x| ^ 3 ∂μ + 4 * γ * ∫ x, x ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
      _ = 4 * (((m + 1 : ℕ) : ℝ) * ∫ x, |x| ^ 3 ∂μ) +
          4 * γ * (((m + 1 : ℕ) : ℝ) * ∫ x, x ^ 2 ∂μ) := by ring
      _ = 8 * γ := by rw [hvar, mul_one]; change 4 * γ + 4 * γ = 8 * γ; ring
  rw [hE_h_eq, hE_Wf_eq]
  have htri : |∫ p, steinDeriv z (∑ k, p.2 k + p.1) ∂(μ.prod ν) -
        ((m + 1 : ℕ) : ℝ) * ∫ p,
          p.1 * (steinSol z (∑ k, p.2 k + p.1) - steinSol z (∑ k, p.2 k)) ∂(μ.prod ν)| =
      |(∫ p, steinDeriv z (∑ k, p.2 k + p.1) ∂(μ.prod ν) - E0) -
        (((m + 1 : ℕ) : ℝ) * ∫ p,
          p.1 * (steinSol z (∑ k, p.2 k + p.1) - steinSol z (∑ k, p.2 k)) ∂(μ.prod ν) - E0)| := by
    ring_nf
  rw [htri]
  exact (abs_sub _ _).trans (by linarith)

/-! ### Lemma 2.3 (Berry–Esseen Theorem) and PMF specialization -/

/-- **Lemma 2.3 (Berry–Esseen Theorem)** (`main.tex:544-553`, `lemma:BerryEsseen`).
For a sequence of i.i.d. real random variables `X_0, X_1, …` with finite third moment and positive
variance `σ² = Var[X_0] > 0`, letting `μ = E[X_0]` and `X̄_n = (1 / n) ∑_{i < n} X_i`, there exists
a constant `C > 0` such that for all `n ≥ 1` and all `t ∈ ℝ`,
`|P(√n (X̄_n - μ) ≤ t) - ∫_{-∞}^t (σ √(2π))⁻¹ exp(-x² / (2σ²)) dx| ≤ C / √n`. -/
theorem berry_esseen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hL3 : MemLp (X 0) 3 P) (hvar_pos : 0 < variance (X 0) P) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ t : ℝ,
      |P.real {ω | √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) - P[X 0]) ≤ t} -
          ∫ x in Set.Iic t,
            (1 / (√(variance (X 0) P) * √(2 * π))) *
              Real.exp (-(x ^ 2 / (2 * variance (X 0) P)))| ≤
        C / √(n : ℝ) := by
  set μ₀ : ℝ := P[X 0]
  set σ : ℝ := √(variance (X 0) P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_sq : σ ^ 2 = variance (X 0) P := Real.sq_sqrt hvar_pos.le
  have hX0_meas : AEMeasurable (X 0) P := hL3.aestronglyMeasurable.aemeasurable
  have hXi_meas : ∀ i, AEMeasurable (X i) P := fun i => (hident i).aemeasurable_fst
  have hcen_L3 : MemLp (fun ω => X 0 ω - μ₀) 3 P := hL3.sub (memLp_const μ₀)
  have hρ_nonneg : 0 ≤ ∫ ω, |X 0 ω - μ₀| ^ 3 ∂P := integral_nonneg fun _ => by positivity
  set C : ℝ := 20 * (∫ ω, |X 0 ω - μ₀| ^ 3 ∂P) / σ ^ 3 + 1
  refine ⟨C, by positivity, ?_⟩
  intro n hn t
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set s : ℝ := σ * √(n : ℝ)
  have hs_pos : 0 < s := mul_pos hσ_pos hsqn_pos
  let ξ : Fin n → Ω → ℝ := fun i ω => (X i.val ω - μ₀) / s
  have hξ_meas : ∀ i : Fin n, AEMeasurable (ξ i) P := fun i =>
    ((hXi_meas i.val).sub_const μ₀).div_const s
  have hξ_ind : iIndepFun ξ P := by
    have hfin : iIndepFun (fun i : Fin n => X i.val) P := hind.precomp Fin.val_injective
    exact hfin.comp (fun _ x => (x - μ₀) / s) fun _ => by fun_prop
  let ν₀ : Measure ℝ := P.map (ξ ⟨0, hn⟩)
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hξ_meas ⟨0, hn⟩)).mpr inferInstance
  have hmap_eq : ∀ i : Fin n, P.map (ξ i) = ν₀ := fun i => by
    have hcomp : IdentDistrib (ξ i) (ξ ⟨0, hn⟩) P P :=
      ((hident i.val).trans (hident 0).symm).comp
        (by fun_prop : Measurable fun x : ℝ => (x - μ₀) / s)
    exact hcomp.map_eq
  have hpi : P.map (fun ω (i : Fin n) => ξ i ω) = Measure.pi (fun _ : Fin n => ν₀) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hξ_meas).mp hξ_ind]
    congr 1; funext i; exact hmap_eq i
  have hξ0_eq : ξ ⟨0, hn⟩ = fun ω => (X 0 ω - μ₀) / s := rfl
  have hν₀_L3 : MemLp id 3 ν₀ := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id (hξ_meas ⟨0, hn⟩)]
    have hdiv : MemLp (fun ω => s⁻¹ * (X 0 ω - μ₀)) 3 P := hcen_L3.const_mul s⁻¹
    exact hdiv.ae_eq (ae_of_all _ fun ω => by simp [hξ0_eq, div_eq_inv_mul])
  have hν₀_mean : ∫ x, x ∂ν₀ = 0 := by
    change ∫ x, id x ∂ν₀ = 0
    rw [integral_map (hξ_meas ⟨0, hn⟩) aestronglyMeasurable_id]
    simp only [id, hξ0_eq, integral_div]
    rw [integral_sub (hL3.integrable (by norm_num)) (integrable_const μ₀),
      integral_const, measureReal_univ_one, smul_eq_mul, one_mul, sub_self, zero_div]
  have hν₀_var : (n : ℝ) * ∫ x, x ^ 2 ∂ν₀ = 1 := by
    rw [integral_map (hξ_meas ⟨0, hn⟩) (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) ν₀)]
    simp only [hξ0_eq, div_pow, integral_div]
    rw [← variance_eq_integral hX0_meas, ← hσ_sq]
    have hs2 : s ^ 2 = σ ^ 2 * (n : ℝ) := by simp only [s, mul_pow, Real.sq_sqrt hnR.le]
    rw [hs2]
    have hσ2_ne : σ ^ 2 ≠ 0 := (pow_pos hσ_pos 2).ne'
    field_simp
  have hν₀_m3 : (n : ℝ) * ∫ x, |x| ^ 3 ∂ν₀ = (∫ ω, |X 0 ω - μ₀| ^ 3 ∂P) / (σ ^ 3 * √(n : ℝ)) := by
    rw [integral_map (hξ_meas ⟨0, hn⟩)
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => |x| ^ 3) ν₀)]
    simp only [hξ0_eq, abs_div, abs_of_pos hs_pos, div_pow, integral_div]
    have hs3 : s ^ 3 = σ ^ 3 * ((n : ℝ) * √(n : ℝ)) := by
      have hsq3 : √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) := by rw [pow_succ, Real.sq_sqrt hnR.le]
      simp only [s, mul_pow, hsq3]
    rw [hs3]
    have hσ3_ne : σ ^ 3 ≠ 0 := (pow_pos hσ_pos 3).ne'
    field_simp
  have hevent : P.real {ω | √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) - μ₀) ≤ t} =
      (Measure.pi fun _ : Fin n => ν₀).real {v | ∑ i : Fin n, v i ≤ t / σ} := by
    have hmeas_sum : MeasurableSet {v : Fin n → ℝ | ∑ i : Fin n, v i ≤ t / σ} :=
      measurableSet_Iic.preimage
        (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
    rw [← hpi, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hξ_meas) hmeas_sum]
    congr 2; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum_eq : ∑ i : Fin n, ξ i ω =
        (√(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) - μ₀)) / σ := by
      simp only [ξ, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Fin.sum_univ_eq_sum_range]
      simp only [s]
      field_simp
      rw [Real.sq_sqrt hnR.le]
      ring
    rw [hsum_eq, div_le_div_iff_of_pos_right hσ_pos]
  have hgauss : ∫ x in Set.Iic t,
        (1 / (σ * √(2 * π))) * Real.exp (-(x ^ 2 / (2 * variance (X 0) P))) =
      cdf (gaussianReal 0 1) (t / σ) := by
    set v : ℝ≥0 := ⟨variance (X 0) P, hvar_pos.le⟩
    have hv_coe : (v : ℝ) = variance (X 0) P := rfl
    have hv : v ≠ 0 := by
      intro h
      have : (v : ℝ) = 0 := congrArg NNReal.toReal h
      exact hvar_pos.ne' (hv_coe ▸ this)
    have hdens : ∀ x : ℝ,
        (1 / (σ * √(2 * π))) * Real.exp (-(x ^ 2 / (2 * variance (X 0) P))) =
        gaussianPDFReal 0 v x := fun x => by
      simp only [gaussianPDFReal, sub_zero, hv_coe, one_div]
      have hsq : √(2 * π * variance (X 0) P) = σ * √(2 * π) := by
        rw [mul_comm (2 * π), Real.sqrt_mul hvar_pos.le]
      rw [hsq, neg_div]
    simp_rw [hdens]
    rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 hv t,
      ← TauCeti.Probability.cdf_gaussianReal_eq 0 hv t,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv t, sub_zero]
    rfl
  rw [hevent, hgauss]
  have hbe := berry_esseen_pi hn hν₀_L3 hν₀_mean hν₀_var (t / σ)
  rw [hν₀_m3] at hbe
  refine hbe.trans ?_
  have hrew : 20 * ((∫ ω, |X 0 ω - μ₀| ^ 3 ∂P) / (σ ^ 3 * √(n : ℝ))) =
      (20 * (∫ ω, |X 0 ω - μ₀| ^ 3 ∂P) / σ ^ 3) / √(n : ℝ) := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hsqn_pos.le

/-- Finite-`PMF` specialization of Berry–Esseen (used for Lemma 3.6): for a finite-support
distribution `χ` and a non-constant real observable `f : α → ℝ` (positive variance under `χ`),
there exists `C > 0` such that for all `n ≥ 1` and all `t ∈ ℝ`,
`|Pr_{v ← χ^n}[(1/√n) ∑_i (f(v_i) - μ) ≤ t] - Φ(t / σ)| ≤ C / √n`. -/
theorem berry_esseen_pmf {α : Type*} [Fintype α] (χ : PMF α) (f : α → ℝ)
    (hvar : 0 < ∑ a : α, (χ a).toReal * (f a - ∑ b : α, (χ b).toReal * f b) ^ 2) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ t : ℝ,
      |((Cslib.Probability.PMF.iid χ n).toOuterMeasure
          {v | (√(n : ℝ))⁻¹ * ∑ i : Fin n, (f (v i) - ∑ b : α, (χ b).toReal * f b) ≤ t}).toReal -
          cdf (gaussianReal 0 1)
            (t / √(∑ a : α, (χ a).toReal * (f a - ∑ b : α, (χ b).toReal * f b) ^ 2))| ≤
        C / √(n : ℝ) := by
  classical
  set μ₀ : ℝ := ∑ b : α, (χ b).toReal * f b
  set v₀ : ℝ := ∑ a : α, (χ a).toReal * (f a - μ₀) ^ 2
  set σ : ℝ := √v₀
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = v₀ := Real.sq_sqrt hvar.le
  set m3 : ℝ := ∑ a : α, (χ a).toReal * |f a - μ₀| ^ 3
  have hm3_nn : 0 ≤ m3 := Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by positivity)
  set C : ℝ := 20 * m3 / σ ^ 3 + 1
  refine ⟨C, by positivity, ?_⟩
  intro n hn t
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  set s : ℝ := σ * √(n : ℝ)
  have hs_pos : 0 < s := mul_pos hσ_pos hsqn_pos
  let g : α → ℝ := fun a => (f a - μ₀) / s
  let ν₀ : Measure ℝ := (χ.map g).toMeasure
  have hν₀_prob : IsProbabilityMeasure ν₀ := PMF.toMeasure.isProbabilityMeasure _
  let : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hmap_ν₀ : ν₀ = χ.toMeasure.map g := by
    simpa [ν₀] using (PMF.toMeasure_map (p := χ) (f := g) Measurable.of_discrete).symm
  have hint_pmf : ∀ h : ℝ → ℝ, Measurable h → Integrable h ν₀ ∧
      ∫ x, h x ∂ν₀ = ∑ a : α, (χ a).toReal * h (g a) := by
    intro h hh
    have hint_α : Integrable (fun a => h (g a)) χ.toMeasure := Integrable.of_finite
    have h1 : Integrable h (χ.toMeasure.map g) :=
      (integrable_map_measure hh.aestronglyMeasurable AEMeasurable.of_discrete).mpr hint_α
    refine ⟨hmap_ν₀ ▸ h1, ?_⟩
    rw [hmap_ν₀, integral_map AEMeasurable.of_discrete hh.aestronglyMeasurable,
      integral_fintype hint_α]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton χ a MeasurableSet.of_discrete, smul_eq_mul]
  have hν₀_L3 : MemLp id 3 ν₀ := by
    refine MemLp.of_bound aestronglyMeasurable_id
      (Finset.univ.sup' ⟨χ.support_nonempty.choose, Finset.mem_univ _⟩ fun a => |g a|) ?_
    have hsupp : ∀ᵐ x ∂ν₀, ∃ a : α, g a = x := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬∃ a : α, g a = x} ⊆ (Set.range g)ᶜ := fun x hx h => hx h
      refine measure_mono_null hsub ?_
      rw [PMF.toMeasure_apply_eq_zero_iff _ (Set.Finite.measurableSet (Set.finite_range g)).compl,
        Set.disjoint_left]
      intro x hx
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨a, _, rfl⟩ := hx
      simp
    exact hsupp.mono fun x ⟨a, ha⟩ => by
      subst ha
      simpa [Real.norm_eq_abs] using Finset.le_sup' (fun b : α => |g b|) (Finset.mem_univ a)
  have hν₀_mean : ∫ x, x ∂ν₀ = 0 := by
    change ∫ x, id x ∂ν₀ = 0
    rw [(hint_pmf id measurable_id).2]
    dsimp only [id]
    have hterm : ∑ a : α, (χ a).toReal * g a = (∑ a : α, (χ a).toReal * (f a - μ₀)) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by simp only [g]; ring
    have hnum : ∑ a : α, (χ a).toReal * (f a - μ₀) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal,
        one_mul, μ₀, sub_self]
    rw [hterm, hnum, zero_div]
  have hν₀_var : (n : ℝ) * ∫ x, x ^ 2 ∂ν₀ = 1 := by
    rw [(hint_pmf (fun x => x ^ 2) (by fun_prop)).2]
    have hsum : ∑ a : α, (χ a).toReal * (g a) ^ 2 = v₀ / s ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by simp only [g]; ring
    rw [hsum]
    have hs2 : s ^ 2 = v₀ * (n : ℝ) := by simp only [s, mul_pow, hσ_sq, Real.sq_sqrt hnR.le]
    rw [hs2]
    field_simp
  have hν₀_m3 : (n : ℝ) * ∫ x, |x| ^ 3 ∂ν₀ = m3 / (σ ^ 3 * √(n : ℝ)) := by
    rw [(hint_pmf (fun x => |x| ^ 3) (by fun_prop)).2]
    have hsum : ∑ a : α, (χ a).toReal * |g a| ^ 3 = m3 / s ^ 3 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by
        simp only [g, abs_div, abs_of_pos hs_pos]; ring
    rw [hsum]
    have hs3 : s ^ 3 = σ ^ 3 * ((n : ℝ) * √(n : ℝ)) := by
      have hsq3 : √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) := by rw [pow_succ, Real.sq_sqrt hnR.le]
      simp only [s, mul_pow, hsq3]
    rw [hs3]
    have hσ3_ne : σ ^ 3 ≠ 0 := (pow_pos hσ_pos 3).ne'
    field_simp
  have hmeas_gpi : Measurable (fun (v : Fin n → α) (i : Fin n) => g (v i)) :=
    Measurable.of_eval fun i => (Measurable.of_discrete (f := g)).comp (measurable_pi_apply i)
  have hpi_eq : (Cslib.Probability.PMF.iid χ n).toMeasure.map (fun v (i : Fin n) => g (v i)) =
      Measure.pi (fun _ : Fin n => ν₀) := by
    symm
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply hmeas_gpi (MeasurableSet.univ_pi hS), PMF.toMeasure_apply_fintype]
    have hpre : (fun v (i : Fin n) => g (v i)) ⁻¹' Set.univ.pi S =
        {v : Fin n → α | ∀ i : Fin n, g (v i) ∈ S i} := by ext v; simp
    rw [hpre]
    have hprod_sum : ∑ v : Fin n → α,
          ({v | ∀ i : Fin n, g (v i) ∈ S i}).indicator (Cslib.Probability.PMF.iid χ n) v =
        ∏ i : Fin n, ∑ a : α, (if g a ∈ S i then χ a else 0) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : ∀ i : Fin n, g (v i) ∈ S i
      · rw [Set.indicator_of_mem hv, Cslib.Probability.PMF.iid_apply]
        exact Finset.prod_congr rfl fun i _ => by simp [hv i]
      · rw [Set.indicator_of_notMem hv]
        push Not at hv
        obtain ⟨i, hi⟩ := hv
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hmap_ν₀, Measure.map_apply Measurable.of_discrete (hS i), PMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : g a ∈ S i <;> simp [ha]
  have hevent : ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
        {v | (√(n : ℝ))⁻¹ * ∑ i : Fin n, (f (v i) - μ₀) ≤ t}).toReal =
      (Measure.pi fun _ : Fin n => ν₀).real {u | ∑ i : Fin n, u i ≤ t / σ} := by
    have hmeas_sum : MeasurableSet {u : Fin n → ℝ | ∑ i : Fin n, u i ≤ t / σ} :=
      measurableSet_Iic.preimage
        (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
    rw [← hpi_eq, map_measureReal_apply hmeas_gpi hmeas_sum, measureReal_def,
      PMF.toMeasure_apply _ MeasurableSet.of_discrete, ← PMF.toOuterMeasure_apply]
    congr 2; ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, g, ← Finset.sum_div, s]
    have hrew : (∑ i : Fin n, (f (v i) - μ₀)) / (σ * √(n : ℝ)) =
        ((√(n : ℝ))⁻¹ * ∑ i : Fin n, (f (v i) - μ₀)) / σ := by field_simp
    rw [hrew, div_le_div_iff_of_pos_right hσ_pos]
  rw [hevent]
  have hbe := berry_esseen_pi hn hν₀_L3 hν₀_mean hν₀_var (t / σ)
  rw [hν₀_m3] at hbe
  refine hbe.trans ?_
  have hrew : 20 * (m3 / (σ ^ 3 * √(n : ℝ))) = (20 * m3 / σ ^ 3) / √(n : ℝ) := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hsqn_pos.le

end Papers.arxiv_2509_06549
