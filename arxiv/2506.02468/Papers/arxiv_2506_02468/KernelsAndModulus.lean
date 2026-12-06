module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02468.SpacesAndDerivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Sampling Kernels, Discrete Moments, and Anisotropic Modulus of Continuity

Sampling kernel regularity (`HasMomentSeries`, `IsKernelOfOrder`), algebraic and absolute discrete
moments (`algMoment`, `eAbsMoment`, `absMoment`), local uniform convergence and differentiation
identities for iterated derivatives of kernels, and the anisotropic modulus of continuity
`modulusOfContinuity` on `ℝ × EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `HasMomentSeries`, `IsKernelOfOrder`, `algMoment`, `eAbsMoment`, `absMoment`.
* `HasMomentSeries.mono`, `HasMomentSeries.eAbsMoment_lt_top`,
  `HasMomentSeries.tendsto_tail_uniform`, `HasMomentSeries.of_tendsto_tail_uniform`,
  `HasMomentSeries.of_compactSupport_bounded`.
* `summable_of_eAbsMoment_lt_top`, `tsum_abs_le_absMoment_of_eAbsMoment_lt_top`,
  `eAbsMoment_lt_top_of_le`, `HasMomentSeries.tendstoUniformlyOn_signed`.
* `tsum_iteratedDeriv_eq_zero`, `algMoment_iteratedDeriv_succ`, `algMoment_iteratedDeriv_const`.
* `modulusOfContinuity`, `tendsto_modulusOfContinuity`, `abs_sub_le_modulusOfContinuity`.

## Source correspondence

Corresponds to `main.tex` (Section 1.1, Section 2.1, and Section 3).

## Formalization Notes

`HasMomentSeries` interprets `main.tex`'s "uniformly convergent in ℝ" moment-series condition
(lines 140–142) as uniform convergence on compact sets (equivalent, given pointwise summability, to
Remark 1's uniform tail decay `HasMomentSeries.tendsto_tail_uniform` /
`HasMomentSeries.of_tendsto_tail_uniform`) together with global boundedness
`BddAbove (Set.range fun x ↦ |g x|)` (equivalent to Remark 1's `M_0(g) < ∞`). See
`README.md ## Formalization Notes`.
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2506_02468

section KernelsAndMoments

/-- Order-`n` moment series condition for a kernel `g : ℝ → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def HasMomentSeries (g : ℝ → ℝ) (n : ℕ) : Prop :=
  (∀ u : ℝ, Summable fun k : ℤ ↦ |u - k| ^ n * |g (u - k)|) ∧
    (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
      (fun (N : ℕ) (u : ℝ) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, |u - k| ^ n * |g (u - k)|)
      (fun u ↦ ∑' k : ℤ, |u - k| ^ n * |g (u - k)|) Filter.atTop K) ∧
    BddAbove (Set.range fun x ↦ |g x|)
/-- Kernel of order `n`: `∑_{k ∈ ℤ} χ(u - k) = 1` everywhere and `HasMomentSeries χ n`. -/
@[expose, nolint defsWithUnderscore]
def IsKernelOfOrder (χ : ℝ → ℝ) (n : ℕ) : Prop :=
  (∀ u : ℝ, Summable fun k : ℤ ↦ χ (u - k)) ∧
    (∀ u : ℝ, (∑' k : ℤ, χ (u - k)) = 1) ∧ HasMomentSeries χ n
/-- Discrete algebraic moment `m_r(χ, u) = ∑_{k ∈ ℤ} (k - u)^r χ(u - k)`. -/
@[nolint defsWithUnderscore]
def algMoment (χ : ℝ → ℝ) (r : ℕ) (u : ℝ) : ℝ := ∑' k : ℤ, ((k : ℝ) - u) ^ r * χ (u - k)
/-- Extended discrete absolute moment `sup_u ∑_{k ∈ ℤ} |u - k|^r |χ(u - k)|` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def eAbsMoment (χ : ℝ → ℝ) (r : ℕ) : ℝ≥0∞ :=
  ⨆ u : ℝ, ∑' k : ℤ, ENNReal.ofReal (|u - k| ^ r * |χ (u - k)|)
/-- Real discrete absolute moment `M_r(χ) = (eAbsMoment χ r).toReal`. -/
@[nolint defsWithUnderscore]
def absMoment (χ : ℝ → ℝ) (r : ℕ) : ℝ := (eAbsMoment χ r).toReal

/-- Definitional unfolding of `HasMomentSeries`. -/
theorem hasMomentSeries_def (g : ℝ → ℝ) (n : ℕ) : HasMomentSeries g n ↔
    (∀ u : ℝ, Summable fun k : ℤ ↦ |u - k| ^ n * |g (u - k)|) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
        (fun (N : ℕ) (u : ℝ) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, |u - k| ^ n * |g (u - k)|)
        (fun u ↦ ∑' k : ℤ, |u - k| ^ n * |g (u - k)|) Filter.atTop K) ∧
      BddAbove (Set.range fun x ↦ |g x|) := Iff.rfl
/-- Definitional unfolding of `IsKernelOfOrder`. -/
theorem isKernelOfOrder_def (χ : ℝ → ℝ) (n : ℕ) : IsKernelOfOrder χ n ↔
    (∀ u : ℝ, Summable fun k : ℤ ↦ χ (u - k)) ∧
      (∀ u : ℝ, (∑' k : ℤ, χ (u - k)) = 1) ∧ HasMomentSeries χ n := Iff.rfl
/-- Definitional unfolding of `algMoment`. -/
theorem algMoment_def (χ : ℝ → ℝ) (r : ℕ) (u : ℝ) :
    algMoment χ r u = ∑' k : ℤ, ((k : ℝ) - u) ^ r * χ (u - k) := by rfl
/-- Definitional unfolding of `eAbsMoment`. -/
theorem eAbsMoment_def (χ : ℝ → ℝ) (r : ℕ) :
    eAbsMoment χ r = ⨆ u : ℝ, ∑' k : ℤ, ENNReal.ofReal (|u - k| ^ r * |χ (u - k)|) := by rfl
/-- Definitional unfolding of `absMoment`. -/
theorem absMoment_def (χ : ℝ → ℝ) (r : ℕ) : absMoment χ r = (eAbsMoment χ r).toReal := by rfl
/-- Nonnegativity of `absMoment`. -/
@[simp] theorem absMoment_nonneg (χ : ℝ → ℝ) (r : ℕ) : 0 ≤ absMoment χ r := ENNReal.toReal_nonneg

private lemma tsum_compl_eq_ite_not {f : ℤ → ℝ} (hf : Summable f) (s : Finset ℤ) :
    (∑' k : ℤ, f k) - ∑ k ∈ s, f k = ∑' k : ℤ, if k ∉ s then f k else 0 := by
  rw [← hf.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  exact (tsum_subtype (↑s : Set ℤ)ᶜ f).trans (by simp [Set.indicator])
private lemma tsum_ite_le_compl {f g : ℤ → ℝ} (hg : Summable g) (hg0 : ∀ k, 0 ≤ g k)
    (P : ℤ → Prop) [DecidablePred P] (s : Finset ℤ) (hf0 : ∀ k, 0 ≤ f k)
    (hb : ∀ k, (if P k then f k else 0) ≤ if k ∉ s then g k else 0) :
    (∑' k : ℤ, if P k then f k else 0) ≤ (∑' k : ℤ, g k) - ∑ k ∈ s, g k := by
  rw [tsum_compl_eq_ite_not hg s]
  have hs1 : Summable fun k : ℤ ↦ if k ∉ s then g k else 0 := hg.of_nonneg_of_le
    (fun k ↦ by by_cases hk : k ∈ s <;> simp [hk, hg0 k])
    (fun k ↦ by by_cases hk : k ∈ s <;> simp [hk, hg0 k])
  exact (hs1.of_nonneg_of_le
    (fun k ↦ by split_ifs <;> [exact hf0 k; exact le_rfl]) hb).tsum_le_tsum hb hs1
private lemma tsum_shift_floor (f : ℝ → ℝ) (u : ℝ) :
    (∑' k : ℤ, f (u - k)) = ∑' k : ℤ, f ((u - ⌊u⌋) - k) :=
  ((Equiv.addRight ⌊u⌋).tsum_eq (fun k ↦ f (u - k))).symm.trans
    (tsum_congr fun k ↦ congr_arg f (by simp only [Equiv.coe_addRight, Int.cast_add]; ring))
private lemma tsum_sub_sum_lt_of_dist {f : ℤ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (s : Finset ℤ) {ε : ℝ} (hdist : dist (∑' k, f k) (∑ k ∈ s, f k) < ε) :
    (∑' k, f k) - ∑ k ∈ s, f k < ε := by
  rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hf.sum_le_tsum s fun _ _ ↦ hf0 _))] at hdist
private lemma abs_fract_sub_le {u : ℝ} {N : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (-(N : ℤ)) N) :
    |(u - ⌊u⌋) - k| ≤ 1 + N := by
  rw [Finset.mem_Icc] at hk
  exact (abs_sub _ _).trans (add_le_add (abs_le.2 ⟨by linarith [Int.floor_le u],
    by linarith [Int.lt_floor_add_one u]⟩)
    (abs_le.2 ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩))
private lemma abs_gt_of_not_mem_Icc {N : ℕ} {k : ℤ} (hk : k ∉ Finset.Icc (-(N : ℤ)) N) :
    (N : ℝ) + 1 ≤ |(k : ℝ)| := by
  by_contra! hlt; rcases abs_lt.1 hlt with ⟨h1, h2⟩
  have h1' : -(N : ℤ) - 1 < k := (Int.cast_lt (R := ℝ)).1 (by push_cast; linarith)
  have h2' : k < (N : ℤ) + 1 := (Int.cast_lt (R := ℝ)).1 (by push_cast; exact h2)
  exact hk (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
private lemma tendsto_sum_Icc_of_summable {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) Filter.atTop (𝓝 (∑' k : ℤ, f k)) :=
  hf.hasSum.comp <| Filter.tendsto_atTop_atTop.2 fun S ↦ ⟨S.sup Int.natAbs, fun N hN k hk ↦
    Finset.mem_Icc.2 <| by
      have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
      rcases Int.natAbs_eq k with hk' | hk' <;> omega⟩

/-- Summability of `|u - k| ^ r * |g (u - k)|` whenever `eAbsMoment g r < ∞`. -/
theorem summable_of_eAbsMoment_lt_top {g : ℝ → ℝ} {r : ℕ} (hg : eAbsMoment g r < ∞) (u : ℝ) :
    Summable fun k : ℤ ↦ |u - k| ^ r * |g (u - k)| := by
  let f : ℤ → ℝ≥0 := fun k ↦ ⟨|u - k| ^ r * |g (u - k)|, by positivity⟩
  have hfin : (∑' k : ℤ, (f k : ℝ≥0∞)) ≠ ∞ := by
    have hcoe (k : ℤ) : (f k : ℝ≥0∞) = ENNReal.ofReal (|u - k| ^ r * |g (u - k)|) :=
      (ENNReal.ofReal_eq_coe_nnreal (f k).2).symm
    simp_rw [hcoe]
    exact ((le_iSup (fun v : ℝ ↦
      ∑' k : ℤ, ENNReal.ofReal (|v - k| ^ r * |g (v - k)|)) u).trans_lt hg).ne
  exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hfin)
/-- Pointwise bound `(∑' k, |u - k| ^ r * |g (u - k)|) ≤ absMoment g r` for `eAbsMoment g r < ∞`.
-/
theorem tsum_abs_le_absMoment_of_eAbsMoment_lt_top {g : ℝ → ℝ} {r : ℕ}
    (hg : eAbsMoment g r < ∞) (u : ℝ) :
    (∑' k : ℤ, |u - k| ^ r * |g (u - k)|) ≤ absMoment g r := by
  have h1 : ENNReal.ofReal (∑' k : ℤ, |u - k| ^ r * |g (u - k)|) ≤ eAbsMoment g r := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_of_eAbsMoment_lt_top hg u)]
    exact le_iSup (fun v : ℝ ↦ ∑' k : ℤ, ENNReal.ofReal (|v - k| ^ r * |g (v - k)|)) u
  rw [absMoment_def, ← ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]
  exact ENNReal.toReal_mono hg.ne h1

/-- Downward finiteness of extended absolute moments for bounded functions. -/
theorem eAbsMoment_lt_top_of_le {g : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hn : eAbsMoment g n < ∞) (hg : BddAbove (Set.range fun x ↦ |g x|)) :
    eAbsMoment g r < ∞ := by
  refine (iSup_le fun u ↦ ?_).trans_lt (@ENNReal.ofReal_lt_top (absMoment g n + 2 * supNorm g))
  let s : Finset ℤ := Finset.Icc ⌊u⌋ (⌊u⌋ + 1)
  have hle (k : ℤ) : |u - k| ^ r * |g (u - k)| ≤
      |u - k| ^ n * |g (u - k)| + if k ∈ s then supNorm g else 0 := by
    by_cases hlt : |u - k| < 1
    · rcases abs_lt.1 hlt with ⟨h1, h2⟩
      have hk1 : (⌊u⌋ - 1 : ℤ) < k := (Int.cast_lt (R := ℝ)).1 (by
        push_cast; linarith [Int.floor_le u])
      have hk2 : k < (⌊u⌋ + 2 : ℤ) := (Int.cast_lt (R := ℝ)).1 (by
        push_cast; linarith [Int.lt_floor_add_one u])
      have hks : k ∈ s := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hb : |u - k| ^ r * |g (u - k)| ≤ supNorm g := by
        simpa using mul_le_mul (pow_le_one₀ (abs_nonneg _) hlt.le) (abs_le_supNorm hg (u - k))
          (abs_nonneg _) zero_le_one
      simp only [hks, ↓reduceIte]; exact hb.trans (le_add_of_nonneg_left (by positivity))
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (not_lt.1 hlt) hr)
        (abs_nonneg _)).trans (le_add_of_nonneg_right (by split_ifs <;> simp [supNorm_nonneg]))
  have hsn := summable_of_eAbsMoment_lt_top hn u
  have hsfin : Summable fun k : ℤ ↦ if k ∈ s then supNorm g else 0 :=
    summable_of_ne_finset_zero (s := s) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk
  have hsr : Summable fun k : ℤ ↦ |u - k| ^ r * |g (u - k)| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsn.add hsfin)
  have htsum_fin : (∑' k : ℤ, if k ∈ s then supNorm g else 0) = 2 * supNorm g := by
    rw [tsum_eq_sum (s := s) fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk,
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.2 fun h ↦ absurd hk h, Finset.sum_const,
      show s.card = 2 from by dsimp only [s]; rw [Int.card_Icc]; omega, nsmul_eq_mul]; norm_num
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsr]
  refine ENNReal.ofReal_le_ofReal (((hsr.tsum_le_tsum hle (hsn.add hsfin)).trans_eq
    (hsn.tsum_add hsfin)).trans ?_)
  rw [htsum_fin]; linarith [tsum_abs_le_absMoment_of_eAbsMoment_lt_top hn u]

/-- Summability of lower-order absolute moment series under `HasMomentSeries`. -/
theorem HasMomentSeries.summable_rpow {g : ℝ → ℝ} {r n : ℕ}
    (hg : HasMomentSeries g n) (hr : r ≤ n) (u : ℝ) :
    Summable fun k : ℤ ↦ |u - k| ^ r * |g (u - k)| := by
  let s : Finset ℤ := Finset.Icc (⌊u⌋ - 1) (⌈u⌉ + 1)
  have hfin : Summable fun k : ℤ ↦ if k ∈ s then |u - k| ^ r * |g (u - k)| else 0 :=
    summable_of_ne_finset_zero (s := s) fun k hk ↦ by simp [hk]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ((hg.1 u).add hfin)
  by_cases hlt : |u - k| < 1
  · have hks : k ∈ s := Finset.mem_Icc.2
      ⟨by exact_mod_cast (by linarith [Int.floor_le u, (abs_lt.1 hlt).2] : (⌊u⌋ - 1 : ℝ) ≤ k),
       by exact_mod_cast (by linarith [Int.le_ceil u, (abs_lt.1 hlt).1] : (k : ℝ) ≤ ⌈u⌉ + 1)⟩
    simp only [hks, ↓reduceIte]; exact le_add_of_nonneg_of_le (by positivity) le_rfl
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (not_lt.1 hlt) hr) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (by split_ifs <;> positivity))

/-- Downward monotonicity of `HasMomentSeries` in the moment order. -/
theorem HasMomentSeries.mono {g : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hg : HasMomentSeries g n) : HasMomentSeries g r := by
  refine ⟨fun u ↦ hg.summable_rpow hr u, fun K hK ↦ ?_, hg.2.2⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 (hg.2.1 K hK)) ε hε)
  refine Filter.eventually_atTop.2 ⟨max N₁ (Nat.ceil R + 2), fun N hN u hu ↦ ?_⟩
  have hNR : R + 1 ≤ (N : ℝ) := by
    have : (Nat.ceil R + 2 : ℝ) ≤ N := by exact_mod_cast (le_max_right N₁ _).trans hN
    linarith [Nat.le_ceil R]
  have huR : |u| ≤ R := by simpa [Real.norm_eq_abs] using hR hu
  set s := Finset.Icc (-(N : ℤ)) N
  have hdiff := tsum_ite_le_compl (f := fun k : ℤ ↦ |u - k| ^ r * |g (u - k)|) (hg.1 u)
    (fun _ ↦ by positivity) (fun k ↦ k ∉ s) s (fun _ ↦ by positivity) fun k ↦ by
      by_cases hk : k ∈ s
      · simp [hk]
      · simp only [hk, not_false_eq_true, ↓reduceIte]
        have := abs_sub_abs_le_abs_sub (k : ℝ) u; rw [abs_sub_comm] at this
        have := abs_gt_of_not_mem_Icc hk
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hr) (abs_nonneg _)
  rw [← tsum_compl_eq_ite_not (hg.summable_rpow hr u) s] at hdiff
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((hg.summable_rpow hr u).sum_le_tsum s fun _ _ ↦
    by positivity))]
  exact hdiff.trans_lt (tsum_sub_sum_lt_of_dist (hg.1 u) (fun _ ↦ by positivity) s
    (hN₁ N ((le_max_left _ _).trans hN) u hu))

/-- Finiteness of `eAbsMoment g n` under `HasMomentSeries g n`. -/
theorem HasMomentSeries.eAbsMoment_lt_top {g : ℝ → ℝ} {n : ℕ}
    (hg : HasMomentSeries g n) : eAbsMoment g n < ∞ := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 (hg.2.1 (Set.Icc 0 1) isCompact_Icc)) 1 one_pos)
  have hC (u : ℝ) : (∑' k : ℤ, |u - k| ^ n * |g (u - k)|) ≤
      ((2 * N₀ + 1 : ℕ) : ℝ) * (1 + N₀) ^ n * supNorm g + 1 := by
    rw [tsum_shift_floor (fun x ↦ |x| ^ n * |g x|) u]; set u' := u - ⌊u⌋
    have hdist := tsum_sub_sum_lt_of_dist (hg.1 u') (fun _ ↦ by positivity)
      (Finset.Icc (-(N₀ : ℤ)) N₀)
      (hN₀ N₀ le_rfl u' ⟨sub_nonneg.2 (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩)
    have hcard : (N₀ : ℤ) + 1 - -(N₀ : ℤ) = (2 * N₀ + 1 : ℕ) := by omega
    have hfin : ∑ k ∈ Finset.Icc (-(N₀ : ℤ)) N₀, |u' - k| ^ n * |g (u' - k)| ≤
        ((2 * N₀ + 1 : ℕ) : ℝ) * (1 + N₀) ^ n * supNorm g :=
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
        (abs_fract_sub_le hk) n) (abs_le_supNorm hg.2.2 _) (abs_nonneg _)
          (by positivity)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc, hcard, Int.toNat_natCast, mul_assoc])
    linarith
  exact (iSup_le fun u ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hg.1 u)]
    exact ENNReal.ofReal_le_ofReal (hC u)).trans_lt ENNReal.ofReal_lt_top

/-- Uniform bound on absolute moment series by `absMoment g n`. -/
theorem HasMomentSeries.tsum_abs_le_absMoment {g : ℝ → ℝ} {n : ℕ}
    (hg : HasMomentSeries g n) (u : ℝ) : (∑' k : ℤ, |u - k| ^ n * |g (u - k)|) ≤ absMoment g n :=
  tsum_abs_le_absMoment_of_eAbsMoment_lt_top hg.eAbsMoment_lt_top u
/-- Summability of the signed discrete moment series under `HasMomentSeries`. -/
theorem HasMomentSeries.summable_algMoment {g : ℝ → ℝ} {r n : ℕ}
    (hg : HasMomentSeries g n) (hr : r ≤ n) (u : ℝ) :
    Summable fun k : ℤ ↦ ((k : ℝ) - u) ^ r * g (u - k) :=
  .of_abs (by simpa only [abs_mul, abs_pow, abs_sub_comm (_ : ℝ) u] using hg.summable_rpow hr u)
/-- Uniform bound `|algMoment g r u| ≤ absMoment g r` under `HasMomentSeries`. -/
theorem HasMomentSeries.abs_algMoment_le {g : ℝ → ℝ} {r n : ℕ}
    (hg : HasMomentSeries g n) (hr : r ≤ n) (u : ℝ) : |algMoment g r u| ≤ absMoment g r :=
  (norm_tsum_le_tsum_norm (hg.summable_algMoment hr u).norm).trans (by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_sub_comm (_ : ℝ) u] using
      (hg.mono hr).tsum_abs_le_absMoment u)

/-- Local uniform convergence of signed partial sums to `algMoment g r` on compact sets. -/
theorem HasMomentSeries.tendstoUniformlyOn_signed {g : ℝ → ℝ} {r : ℕ}
    (hg : HasMomentSeries g r) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (N : ℕ) (u : ℝ) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((k : ℝ) - u) ^ r * g (u - k))
      (fun u ↦ algMoment g r u) Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 (hg.2.1 K hK)) ε hε)
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN u hu ↦ ?_⟩
  set s := Finset.Icc (-(N : ℤ)) N
  have hle_pt (k : ℤ) : ‖if k ∉ s then ((k : ℝ) - u) ^ r * g (u - k) else 0‖ ≤
      if k ∉ s then |u - k| ^ r * |g (u - k)| else 0 := by
    by_cases hk : k ∈ s
    · simp only [hk, not_true_eq_false, ↓reduceIte, norm_zero, le_rfl]
    · simp only [hk, not_false_eq_true, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_sub_comm (k : ℝ) u, le_rfl]
  have hsum_abs : Summable fun k : ℤ ↦ if k ∉ s then |u - k| ^ r * |g (u - k)| else 0 :=
    (hg.1 u).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [positivity; exact le_rfl])
  have hnorm_sum := hsum_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_pt
  have hle : |algMoment g r u - ∑ k ∈ s, ((k : ℝ) - u) ^ r * g (u - k)| ≤
      (∑' k : ℤ, |u - k| ^ r * |g (u - k)|) - ∑ k ∈ s, |u - k| ^ r * |g (u - k)| := by
    rw [algMoment_def, tsum_compl_eq_ite_not (hg.summable_algMoment le_rfl u) s, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
    rw [tsum_compl_eq_ite_not (hg.1 u) s]; exact hnorm_sum.tsum_le_tsum hle_pt hsum_abs
  rw [Real.dist_eq]
  exact hle.trans_lt (tsum_sub_sum_lt_of_dist (hg.1 u) (fun _ ↦ by positivity) s (hN₀ N hN u hu))

/-- Local uniform convergence of shifted partial sums `∑_{k=-N}^N g(u - k)` on compact sets. -/
theorem HasMomentSeries.tendstoUniformlyOn_tsum {g : ℝ → ℝ} (hg : HasMomentSeries g 0)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun (N : ℕ) (u : ℝ) ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, g (u - k))
      (fun u ↦ ∑' k : ℤ, g (u - k)) Filter.atTop K := by
  simpa [algMoment] using hg.tendstoUniformlyOn_signed K hK

/-- Uniform tail decay `∑_{|u - k| ≥ w} |u - k|^n |g(u - k)| → 0` as `w → ∞`. -/
theorem HasMomentSeries.tendsto_tail_uniform {g : ℝ → ℝ} {n : ℕ} (hg : HasMomentSeries g n) :
    ∀ ε > 0, ∃ W > 0, ∀ w ≥ W, ∀ u : ℝ,
      (∑' k : ℤ, if w ≤ |u - k| then |u - k| ^ n * |g (u - k)| else 0) < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 (hg.2.1 (Set.Icc 0 1) isCompact_Icc)) ε hε)
  refine ⟨(N₀ : ℝ) + 2, by positivity, fun w hw u ↦ ?_⟩
  rw [tsum_shift_floor (fun x ↦ if w ≤ |x| then |x| ^ n * |g x| else 0) u]
  set u' := u - ⌊u⌋; set s := Finset.Icc (-(N₀ : ℤ)) N₀
  have htsum_tail := tsum_ite_le_compl (f := fun k : ℤ ↦ |u' - k| ^ n * |g (u' - k)|)
    (hg.1 u') (fun _ ↦ by positivity) (fun k ↦ w ≤ |u' - k|) s (fun _ ↦ by positivity) fun k ↦ by
      split_ifs with hw_k hk_s
      · linarith [abs_fract_sub_le (u := u) hk_s]
      · exact le_rfl
      · positivity
      · positivity
  exact htsum_tail.trans_lt (tsum_sub_sum_lt_of_dist (hg.1 u') (fun _ ↦ by positivity) s
    (hN₀ N₀ le_rfl u' ⟨sub_nonneg.2 (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩))

/-- Converse of `HasMomentSeries.tendsto_tail_uniform`: pointwise summability, uniform tail decay
on `ℝ`, and global boundedness imply `HasMomentSeries g n`. -/
theorem HasMomentSeries.of_tendsto_tail_uniform {g : ℝ → ℝ} {n : ℕ}
    (hsum : ∀ u : ℝ, Summable fun k : ℤ ↦ |u - k| ^ n * |g (u - k)|)
    (htail : ∀ ε > 0, ∃ W > 0, ∀ w ≥ W, ∀ u : ℝ,
      (∑' k : ℤ, if w ≤ |u - k| then |u - k| ^ n * |g (u - k)| else 0) < ε)
    (hbdd : BddAbove (Set.range fun x ↦ |g x|)) :
    HasMomentSeries g n := by
  refine ⟨hsum, fun K hK ↦ ?_, hbdd⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨W, _, hW⟩ := htail ε hε
  refine Filter.eventually_atTop.2 ⟨Nat.ceil (max R 0 + W), fun N hN u hu ↦ ?_⟩
  have huR : |u| ≤ max R 0 :=
    (by simpa [Real.norm_eq_abs] using hR hu : |u| ≤ R).trans (le_max_left _ _)
  have hNW : max R 0 + W ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  set s := Finset.Icc (-(N : ℤ)) N
  have hsum_tail :
      Summable fun k : ℤ ↦ if W ≤ |u - k| then |u - k| ^ n * |g (u - k)| else 0 :=
    (hsum u).of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by split_ifs <;> first | exact le_rfl | positivity)
  have hsum_compl :
      Summable fun k : ℤ ↦ if k ∉ s then |u - k| ^ n * |g (u - k)| else 0 :=
    (hsum u).of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ by split_ifs <;> first | exact le_rfl | positivity)
  have hle : (∑' k : ℤ, if k ∉ s then |u - k| ^ n * |g (u - k)| else 0) ≤
      ∑' k : ℤ, if W ≤ |u - k| then |u - k| ^ n * |g (u - k)| else 0 := by
    refine hsum_compl.tsum_le_tsum (fun k ↦ ?_) hsum_tail
    by_cases hk : k ∈ s
    · simp only [hk, not_true_eq_false, ↓reduceIte]; split_ifs <;> positivity
    · have hkW : W ≤ |u - k| := by
        have h1 := abs_sub_abs_le_abs_sub (k : ℝ) u; rw [abs_sub_comm] at h1
        linarith [abs_gt_of_not_mem_Icc hk]
      simp only [hk, not_false_eq_true, ↓reduceIte, hkW, le_rfl]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ((hsum u).sum_le_tsum s fun _ _ ↦ by positivity)),
    tsum_compl_eq_ite_not (hsum u) s]
  exact hle.trans_lt (hW W le_rfl u)

/-- Every bounded compactly supported function satisfies `HasMomentSeries` of all orders. -/
theorem HasMomentSeries.of_compactSupport_bounded {g : ℝ → ℝ} (hg_supp : HasCompactSupport g)
    (hg_bdd : BddAbove (Set.range fun x ↦ |g x|)) (n : ℕ) : HasMomentSeries g n := by
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hvan (R' : ℝ) (N : ℕ) (hN : R' + max R 0 < N) {u : ℝ} (hu : |u| ≤ R')
      {k : ℤ} (hk : k ∉ Finset.Icc (-(N : ℤ)) N) : |u - k| ^ n * |g (u - k)| = 0 := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) u; rw [abs_sub_comm] at this
    have := abs_gt_of_not_mem_Icc hk
    have hzero : g (u - k) = 0 := by_contra fun hne ↦ by
      have : |u - k| ≤ R := by simpa [Real.norm_eq_abs] using hR (subset_tsupport g hne)
      linarith [le_max_left R 0]
    simp [hzero]
  have hceil (r : ℝ) : r < ((Nat.ceil r + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil r]
  refine ⟨fun u ↦ by
      let N : ℕ := Nat.ceil (|u| + max R 0) + 1
      exact summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun k hk ↦
        hvan |u| N (hceil _) le_rfl hk,
    fun K hK ↦ ?_, hg_bdd⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨R_K, hR_K⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine Filter.eventually_atTop.2 ⟨Nat.ceil (max R_K 0 + max R 0) + 1, fun N hN u hu ↦ ?_⟩
  have hu_le : |u| ≤ max R_K 0 :=
    (by simpa [Real.norm_eq_abs] using hR_K hu : |u| ≤ R_K).trans (le_max_left _ _)
  have heq : (∑' k : ℤ, |u - k| ^ n * |g (u - k)|) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, |u - k| ^ n * |g (u - k)| :=
    tsum_eq_sum fun k hk ↦ hvan (max R_K 0) N ((hceil _).trans_le (by exact_mod_cast hN)) hu_le hk
  simpa [heq] using hε

/-- Downward monotonicity of `IsKernelOfOrder` in the order `n`. -/
theorem IsKernelOfOrder.mono {χ : ℝ → ℝ} {r n : ℕ} (hr : r ≤ n)
    (hχ : IsKernelOfOrder χ n) : IsKernelOfOrder χ r := ⟨hχ.1, hχ.2.1, hχ.2.2.mono hr⟩

private lemma tsum_deriv_eq_zero_of_const {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    (hsum : ∀ u : ℝ, Summable fun k : ℤ ↦ g (u - k))
    {c : ℝ} (hc : ∀ u : ℝ, (∑' k : ℤ, g (u - k)) = c)
    (hdg : HasMomentSeries (deriv g) 0) (u : ℝ) : (∑' k : ℤ, deriv g (u - k)) = 0 := by
  have hlim := hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball
    ((hdg.tendstoUniformlyOn_tsum (Metric.closedBall u 1)
      (isCompact_closedBall u 1)).mono Metric.ball_subset_closedBall)
    (Filter.Eventually.of_forall fun N v _ ↦ HasDerivAt.fun_sum fun k _ ↦
      (hg_diff (v - k)).hasDerivAt.comp_sub_const v (k : ℝ))
    (fun v _ ↦ tendsto_sum_Icc_of_summable (hsum v)) (Metric.mem_ball_self one_pos)
  have hfun : (fun v ↦ ∑' k : ℤ, g (v - k)) = fun _ ↦ c := funext hc
  exact hlim.unique (by simpa only [hfun] using hasDerivAt_const u c)

/-- Vanishing of `∑_{k ∈ ℤ} χ^{(l)}(u - k)` for `1 ≤ l ≤ m` when `∑_{k ∈ ℤ} χ(u - k)` is
constant and `χ^{(l)}` has order-`0` moment series. -/
theorem tsum_iteratedDeriv_eq_zero_of_const {χ : ℝ → ℝ} {m : ℕ}
    (hcont : ContDiff ℝ m χ) (hsum : ∀ u : ℝ, Summable fun k : ℤ ↦ χ (u - k))
    {c : ℝ} (hc : ∀ u : ℝ, (∑' k : ℤ, χ (u - k)) = c)
    (hderiv : ∀ l, 1 ≤ l → l ≤ m → HasMomentSeries (iteratedDeriv l χ) 0)
    {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (u : ℝ) :
    (∑' k : ℤ, iteratedDeriv l χ (u - k)) = 0 := by
  induction l generalizing u with
  | zero => omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · rw [iteratedDeriv_one]
      have hdiff : Differentiable ℝ χ := by
        simpa only [iteratedDeriv_zero] using
          hcont.differentiable_iteratedDeriv 0 (by exact_mod_cast hlm)
      exact tsum_deriv_eq_zero_of_const hdiff hsum hc
        (by rw [← iteratedDeriv_one]; exact hderiv 1 le_rfl hlm) u
    · rw [iteratedDeriv_succ]
      exact tsum_deriv_eq_zero_of_const
        (hcont.differentiable_iteratedDeriv l (by exact_mod_cast hlm))
        (fun v ↦ by simpa using (hderiv l hl_pos (by omega)).summable_algMoment le_rfl v)
        (fun v ↦ ih hl_pos (by omega) v)
        (by rw [← iteratedDeriv_succ]; exact hderiv (l + 1) hl1 hlm) u

/-- Vanishing of `∑_{k ∈ ℤ} χ^{(l)}(u - k)` for `1 ≤ l ≤ m` when `∑_{k ∈ ℤ} χ(u - k) = 1`. -/
theorem tsum_iteratedDeriv_eq_zero {χ : ℝ → ℝ} {m : ℕ}
    (hcont : ContDiff ℝ m χ) (hsum : ∀ u : ℝ, Summable fun k : ℤ ↦ χ (u - k))
    (h1 : ∀ u : ℝ, (∑' k : ℤ, χ (u - k)) = 1)
    (hderiv : ∀ l, 1 ≤ l → l ≤ m → HasMomentSeries (iteratedDeriv l χ) 0)
    {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (u : ℝ) :
    (∑' k : ℤ, iteratedDeriv l χ (u - k)) = 0 :=
  tsum_iteratedDeriv_eq_zero_of_const hcont hsum h1 hderiv hl1 hlm u

/-- Vanishing of `∑_{k ∈ ℤ} χ^{(l)}(u - k)` for `1 ≤ l ≤ m` for a kernel `χ` of order `n`. -/
theorem IsKernelOfOrder.tsum_iteratedDeriv_eq_zero {χ : ℝ → ℝ} {n m : ℕ}
    (hχ : IsKernelOfOrder χ n) (hcont : ContDiff ℝ m χ)
    (hderiv : ∀ l, 1 ≤ l → l ≤ m → HasMomentSeries (iteratedDeriv l χ) 0)
    {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (u : ℝ) :
    (∑' k : ℤ, iteratedDeriv l χ (u - k)) = 0 :=
  arxiv_2506_02468.tsum_iteratedDeriv_eq_zero hcont hχ.1 hχ.2.1 hderiv hl1 hlm u

private lemma tendstoUniformlyOn_sub_nat_mul {α : Type*} (c : ℕ) {F G : ℕ → α → ℝ}
    {f g : α → ℝ} {s : Set α} (hF : TendstoUniformlyOn F f Filter.atTop s)
    (hG : TendstoUniformlyOn G g Filter.atTop s) :
    TendstoUniformlyOn (fun N u ↦ F N u - (c : ℝ) * G N u)
      (fun u ↦ f u - (c : ℝ) * g u) Filter.atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢; intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε),
    hG (ε / (2 * (c + 1))) (div_pos hε (by positivity))] with N h1 h2 u hu
  have hd1 : |f u - F N u| < ε / 2 := Real.dist_eq (f u) (F N u) ▸ h1 u hu
  have hd2 : |g u - G N u| < ε / (2 * (c + 1)) := Real.dist_eq (g u) (G N u) ▸ h2 u hu
  rw [Real.dist_eq]
  have htri : |(f u - (c : ℝ) * g u) - (F N u - (c : ℝ) * G N u)| ≤
      |f u - F N u| + (c : ℝ) * |g u - G N u| := by
    rw [show (f u - (c : ℝ) * g u) - (F N u - (c : ℝ) * G N u) =
      (f u - F N u) - (c : ℝ) * (g u - G N u) by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c)])
  have hmul : (c : ℝ) * |g u - G N u| < ε / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : (c : ℝ) ≤ c + 1) (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hd2 (by positivity)).trans_eq (by field_simp))
  linarith

/-- Differentiability of `u ↦ algMoment g r u` with derivative
`algMoment (deriv g) r u - r * algMoment g (r - 1) u`. -/
theorem hasDerivAt_algMoment {g : ℝ → ℝ} {r : ℕ} (hg_diff : Differentiable ℝ g)
    (hg_mom : HasMomentSeries g r) (hdg_mom : HasMomentSeries (deriv g) r) (u : ℝ) :
    HasDerivAt (algMoment g r)
      (algMoment (deriv g) r u - if r = 0 then 0 else (r : ℝ) * algMoment g (r - 1) u) u := by
  cases r with
  | zero =>
    simp only [↓reduceIte, sub_zero, algMoment, pow_zero, one_mul]
    exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball
      ((hdg_mom.tendstoUniformlyOn_tsum (Metric.closedBall u 1)
        (isCompact_closedBall u 1)).mono Metric.ball_subset_closedBall)
      (Filter.Eventually.of_forall fun N v _ ↦ HasDerivAt.fun_sum fun k _ ↦
        (hg_diff (v - k)).hasDerivAt.comp_sub_const v (k : ℝ))
      (fun v _ ↦ by simpa only [algMoment, pow_zero, one_mul] using
        tendsto_sum_Icc_of_summable (by simpa using hg_mom.summable_algMoment le_rfl v))
      (Metric.mem_ball_self one_pos)
  | succ r' =>
    let f (N : ℕ) (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((k : ℝ) - v) ^ (r' + 1) * g (v - k)
    let f' (N : ℕ) (v : ℝ) : ℝ :=
      (∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((k : ℝ) - v) ^ (r' + 1) * deriv g (v - k)) -
        ((r' + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((k : ℝ) - v) ^ r' * g (v - k)
    have hunif := tendstoUniformlyOn_sub_nat_mul (r' + 1)
      ((hdg_mom.tendstoUniformlyOn_signed (Metric.closedBall u 1)
        (isCompact_closedBall u 1)).mono Metric.ball_subset_closedBall)
      (((hg_mom.mono (Nat.le_succ r')).tendstoUniformlyOn_signed (Metric.closedBall u 1)
        (isCompact_closedBall u 1)).mono Metric.ball_subset_closedBall)
    have hderiv : ∀ᶠ N : ℕ in Filter.atTop, ∀ v : ℝ, v ∈ Metric.ball u 1 →
        HasDerivAt (f N) (f' N v) v := Filter.Eventually.of_forall fun N v _ ↦ by
      have hd : HasDerivAt (f N) (∑ k ∈ Finset.Icc (-(N : ℤ)) N, (((k : ℝ) - v) ^ (r' + 1) *
          deriv g (v - k) - ((r' + 1 : ℕ) : ℝ) * (((k : ℝ) - v) ^ r' * g (v - k)))) v := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have hd1 : HasDerivAt (fun w ↦ ((k : ℝ) - w) ^ (r' + 1))
            (((r' + 1 : ℕ) : ℝ) * ((k : ℝ) - v) ^ r' * (-1)) v := by
          simpa using ((hasDerivAt_id v).const_sub (k : ℝ)).fun_pow (r' + 1)
        convert hd1.mul ((hg_diff (v - k)).hasDerivAt.comp_sub_const v (k : ℝ)) using 1; ring
      simpa only [f', Finset.sum_sub_distrib, ← Finset.mul_sum] using hd
    simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif hderiv
      (fun v _ ↦ by simpa only [f, algMoment] using
        tendsto_sum_Icc_of_summable (hg_mom.summable_algMoment le_rfl v))
      (Metric.mem_ball_self one_pos)

/-- Moment recurrence `algMoment (deriv g) r u = r * algMoment g (r - 1) u` when `algMoment g r`
is constant. -/
theorem algMoment_deriv_eq {g : ℝ → ℝ} {r : ℕ} (hg_diff : Differentiable ℝ g)
    (hg_mom : HasMomentSeries g r) (hdg_mom : HasMomentSeries (deriv g) r)
    (hc : ∃ c : ℝ, ∀ u : ℝ, algMoment g r u = c) (u : ℝ) :
    algMoment (deriv g) r u = if r = 0 then 0 else (r : ℝ) * algMoment g (r - 1) u := by
  obtain ⟨c, hc⟩ := hc
  have hfun : algMoment g r = fun _ ↦ c := funext hc
  exact sub_eq_zero.1 ((hasDerivAt_algMoment hg_diff hg_mom hdg_mom u).unique
    (by simpa only [hfun] using hasDerivAt_const u c))

/-- Algebraic moment recurrence for iterated derivatives of a smooth kernel. -/
theorem algMoment_iteratedDeriv_succ {χ : ℝ → ℝ} {n a r : ℕ}
    (hχ : HasMomentSeries χ r) (hcont : ContDiff ℝ n χ)
    (hderiv : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l χ) r)
    (ha : a + 1 ≤ n) (hc : ∃ c : ℝ, ∀ u : ℝ, algMoment (iteratedDeriv a χ) r u = c) (u : ℝ) :
    algMoment (iteratedDeriv (a + 1) χ) r u =
      if r = 0 then 0 else (r : ℝ) * algMoment (iteratedDeriv a χ) (r - 1) u := by
  have ha_mom : HasMomentSeries (iteratedDeriv a χ) r := by
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa only [iteratedDeriv_zero] using hχ
    · exact hderiv a ha0 (by omega)
  rw [iteratedDeriv_succ]
  exact algMoment_deriv_eq
    (hcont.differentiable_iteratedDeriv a (by exact_mod_cast (by omega : a < n)))
    ha_mom (by rw [← iteratedDeriv_succ]; exact hderiv (a + 1) (by omega) ha) hc u

/-- Constancy of algebraic moments `algMoment (iteratedDeriv a χ) r` for `a ≤ n` and `r ≤ n + 1`
when `χ` has constant moments up to order `n + 1`. -/
theorem algMoment_iteratedDeriv_const {χ : ℝ → ℝ} {n : ℕ}
    (hχ : IsKernelOfOrder χ (n + 1)) (hcont : ContDiff ℝ n χ)
    (hderiv : ∀ l, 1 ≤ l → l ≤ n → HasMomentSeries (iteratedDeriv l χ) (n + 1))
    (hc : ∀ r ≤ n + 1, ∃ c : ℝ, ∀ u : ℝ, algMoment χ r u = c)
    {a r : ℕ} (ha : a ≤ n) (hr : r ≤ n + 1) :
    ∃ c : ℝ, ∀ u : ℝ, algMoment (iteratedDeriv a χ) r u = c := by
  induction a generalizing r with
  | zero => simpa only [iteratedDeriv_zero] using hc r hr
  | succ a ih =>
    have heq (u : ℝ) := algMoment_iteratedDeriv_succ (hχ.2.2.mono hr) hcont
      (fun l hl1 hln ↦ (hderiv l hl1 hln).mono hr) ha (ih (by omega) hr) u
    rcases eq_or_ne r 0 with rfl | hr0
    · exact ⟨0, fun u ↦ by simp only [heq u, ↓reduceIte]⟩
    · obtain ⟨c', hc'⟩ := ih (by omega) (by omega : r - 1 ≤ n + 1)
      exact ⟨(r : ℝ) * c', fun u ↦ by simp only [heq u, hr0, ↓reduceIte, hc' u]⟩

end KernelsAndMoments

section ModulusOfContinuity

/-- Anisotropic modulus of continuity `ω(f, δ, γ₁, …, γ_d)` of `f : ℝ × ℝ^d → ℝ`. -/
@[nolint defsWithUnderscore]
def modulusOfContinuity {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (γ : Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p q : ℝ × EuclideanSpace ℝ (Fin d),
    |p.1 - q.1| < δ ∧ (∀ i : Fin d, |p.2 i - q.2 i| < γ i) ∧ r = |f p - f q|}
/-- Definitional unfolding of `modulusOfContinuity`. -/
theorem modulusOfContinuity_def {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (γ : Fin d → ℝ) : modulusOfContinuity f δ γ =
    sSup {r : ℝ | ∃ p q : ℝ × EuclideanSpace ℝ (Fin d),
      |p.1 - q.1| < δ ∧ (∀ i : Fin d, |p.2 i - q.2 i| < γ i) ∧ r = |f p - f q|} := by rfl
/-- Nonnegativity of `modulusOfContinuity`. -/
@[simp] theorem modulusOfContinuity_nonneg {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (γ : Fin d → ℝ) : 0 ≤ modulusOfContinuity f δ γ :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Upper bound `|f p - f q| ≤ modulusOfContinuity f δ γ` for componentwise close points. -/
theorem abs_sub_le_modulusOfContinuity_of_lt {d : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : BddAbove (Set.range fun p ↦ |f p|))
    {δ : ℝ} {γ : Fin d → ℝ} {p q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hpq1 : |p.1 - q.1| < δ) (hpq2 : ∀ i : Fin d, |p.2 i - q.2 i| < γ i) :
    |f p - f q| ≤ modulusOfContinuity f δ γ := by
  refine le_csSup ⟨2 * supNorm f, fun r ⟨p', q', _, _, hr⟩ ↦ ?_⟩ ⟨p, q, hpq1, hpq2, rfl⟩
  rw [hr]; linarith [abs_sub (f p') (f q'), abs_le_supNorm hf p', abs_le_supNorm hf q']

/-- Vanishing of `modulusOfContinuity f δ γ` as `(δ, γ) → (0, 0)` for `f ∈ C`. -/
theorem tendsto_modulusOfContinuity {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsUniformlyContinuousBounded f) :
    Filter.Tendsto (fun p : ℝ × (Fin d → ℝ) ↦ modulusOfContinuity f p.1 p.2)
      (𝓝 (0, 0)) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]; intro ε hε
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1 hf.1 (ε / 2) (half_pos hε)
  set η' : ℝ := η / (Real.sqrt d + 1); have hη' : 0 < η' := div_pos hη (by positivity)
  refine ⟨η', hη', fun {p} hp ↦ ?_⟩
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusOfContinuity_nonneg f p.1 p.2)]
  have h1 : |p.1| < η' := (le_max_left _ _).trans_lt hp
  have h2 (i : Fin d) : |p.2 i| < η' :=
    (norm_le_pi_norm p.2 i).trans_lt ((le_max_right _ _).trans_lt hp)
  refine (Real.sSup_le ?_ (half_pos hε).le).trans_lt (half_lt_self hε)
  rintro r ⟨a, b, hab1, hab2, rfl⟩
  have hd1 : dist a.1 b.1 < η := Real.dist_eq a.1 b.1 ▸ (hab1.trans
    ((le_abs_self p.1).trans_lt h1)).trans_le (div_le_self hη.le (by linarith [Real.sqrt_nonneg d]))
  have hd2 : dist a.2 b.2 < η := by
    rw [EuclideanSpace.dist_eq]
    have hsq : ∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2 ≤ (d : ℝ) * η' ^ 2 := by
      calc ∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2
        _ ≤ ∑ _i : Fin d, η' ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq, sq_le_sq, abs_abs, abs_of_pos hη']
          exact (hab2 i).le.trans ((le_abs_self _).trans (h2 i).le)
        _ = (d : ℝ) * η' ^ 2 := by simp
    calc √(∑ i : Fin d, dist (a.2 i) (b.2 i) ^ 2)
      _ ≤ √((d : ℝ) * η' ^ 2) := Real.sqrt_le_sqrt hsq
      _ < (√d + 1) * η' := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hη'.le]; nlinarith
      _ = η := by simp only [η']; field_simp
  exact (Real.dist_eq _ _ ▸ huc (by simpa [Prod.dist_eq] using max_lt hd1 hd2)).le

/-- Right-sided convergence `modulusOfContinuity f δ γ → 0` as `δ → 0⁺` and `γ_i → 0⁺`. -/
theorem tendsto_modulusOfContinuity_pos {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsUniformlyContinuousBounded f) :
    Filter.Tendsto (fun p : ℝ × (Fin d → ℝ) ↦ modulusOfContinuity f p.1 p.2)
      ((𝓝[>] 0) ×ˢ (Filter.pi fun _ ↦ 𝓝[>] 0)) (𝓝 0) :=
  (tendsto_modulusOfContinuity hf).mono_left <| by
    rw [nhds_prod_eq, nhds_pi]
    exact Filter.prod_mono nhdsWithin_le_nhds (Filter.pi_mono fun _ ↦ nhdsWithin_le_nhds)

/-- Anisotropic growth bound for `|f (x, y) - f (t, s)|` in terms of `modulusOfContinuity`. -/
theorem abs_sub_le_modulusOfContinuity {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsUniformlyContinuousBounded f) {δ : ℝ} {γ : Fin d → ℝ}
    (hδ : 0 < δ) (hγ : ∀ i, 0 < γ i) (x t : ℝ) (y s : EuclideanSpace ℝ (Fin d)) :
    |f (x, y) - f (t, s)| ≤ modulusOfContinuity f δ γ * (1 + |x - t| / δ) *
      ∏ i : Fin d, (1 + |y i - s i| / γ i) := by
  set m₀ : ℕ := Nat.floor (|x - t| / δ)
  set m₁ : ℕ := Finset.univ.sup fun i : Fin d ↦ Nat.floor (|y i - s i| / γ i)
  set M : ℕ := 1 + max m₀ m₁; have hM_pos : 0 < (M : ℝ) := by positivity
  have hdiv_lt {a u : ℝ} (hu : 0 < u) (hk : Nat.floor (a / u) + 1 ≤ M) : a / M < u :=
    (div_lt_iff₀ hM_pos).2 (((div_lt_iff₀ hu).1 ((Nat.lt_floor_add_one _).trans_le
      (by exact_mod_cast hk))).trans_eq (mul_comm _ _))
  let seg : ℕ → ℝ × EuclideanSpace ℝ (Fin d) := fun k ↦
    (t + (k : ℝ) / M * (x - t), s + ((k : ℝ) / M) • (y - s))
  have hstep (k : ℕ) : |f (seg (k + 1)) - f (seg k)| ≤ modulusOfContinuity f δ γ := by
    refine abs_sub_le_modulusOfContinuity_of_lt hf.2 ?_ fun i ↦ ?_
    · rw [show (seg (k + 1)).1 - (seg k).1 = (x - t) / M by
        dsimp only [seg]; push_cast; ring, abs_div, abs_of_pos hM_pos]
      exact hdiv_lt hδ (by omega)
    · have hi : Nat.floor (|y i - s i| / γ i) ≤ m₁ :=
        Finset.le_sup (f := fun i ↦ Nat.floor (|y i - s i| / γ i)) (Finset.mem_univ i)
      rw [show (seg (k + 1)).2 i - (seg k).2 i = (y i - s i) / M by
        dsimp only [seg]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        push_cast; ring, abs_div, abs_of_pos hM_pos]
      exact hdiv_lt (hγ i) (by omega)
  have hteles : |f (x, y) - f (t, s)| ≤ (M : ℝ) * modulusOfContinuity f δ γ := by
    rw [show (x, y) = seg M by ext <;> simp [seg, hM_pos.ne'],
      show (t, s) = seg 0 by simp [seg], ← Finset.sum_range_sub (fun k ↦ f (seg k)) M]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hstep k).trans (by simp [nsmul_eq_mul]))
  have hfy (i : Fin d) : 0 ≤ |y i - s i| / γ i := div_nonneg (abs_nonneg _) (hγ i).le
  have hprod (S : Finset (Fin d)) : 1 ≤ ∏ i ∈ S, (1 + |y i - s i| / γ i) :=
    Finset.prod_induction _ (fun a ↦ 1 ≤ a)
      (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun i _ ↦ by linarith [hfy i]
  have h1 : 1 + (m₁ : ℝ) ≤ ∏ i : Fin d, (1 + |y i - s i| / γ i) := by
    by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        fun i ↦ Nat.floor (|y i - s i| / γ i)
      have hfl : (m₁ : ℝ) ≤ |y i₀ - s i₀| / γ i₀ := by
        dsimp only [m₁]; rw [hi₀]; exact Nat.floor_le (hfy i₀)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      exact (by linarith : 1 + (m₁ : ℝ) ≤ 1 + |y i₀ - s i₀| / γ i₀).trans
        (le_mul_of_one_le_right (by linarith [hfy i₀]) (hprod _))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [m₁, hne]
  have hM_le : (M : ℝ) ≤ (1 + |x - t| / δ) * ∏ i : Fin d, (1 + |y i - s i| / γ i) := by
    rcases max_choice m₀ m₁ with hm | hm
    · rw [show (M : ℝ) = 1 + m₀ by simp [M, hm]]
      exact (add_le_add le_rfl (Nat.floor_le (div_nonneg (abs_nonneg (x - t)) hδ.le))).trans
        (le_mul_of_one_le_right (by positivity) (hprod _))
    · rw [show (M : ℝ) = 1 + m₁ by simp [M, hm]]
      exact h1.trans (le_mul_of_one_le_left (zero_le_one.trans (hprod _))
        (by linarith [div_nonneg (abs_nonneg (x - t)) hδ.le]))
  exact (hteles.trans (mul_le_mul_of_nonneg_right hM_le
    (modulusOfContinuity_nonneg _ _ _))).trans_eq (by ring)

end ModulusOfContinuity

end Papers.arxiv_2506_02468
