module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton P. Barnes, Alex Dytso, H. Vincent
   Poor, "Linearity-Inducing Priors for Poisson Parameter Estimation Under $L^{1}$ Loss",
   arXiv:2505.21102, https://arxiv.org/abs/2505.21102v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2505_21102.TruncatedSystem

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Moment-Tail Regularity, Total Variation Convergence, and Subsequence Limit Existence

This module formalizes the moment-tail infimum regularity functional, total variation estimates for
countable atomic measures, sequential compactness and total variation convergence of truncated
split-moment distributions, and the full discrete split-moment existence theorem in Lean with
standard axioms for `arXiv:2505.21102`.

## Main declarations

* `Papers.arxiv_2505_21102.tailMomentInf`, `tailMomentInf_of_coe`,
  `tailMomentInf_eq_zero_iff_exists_summable`, and
  `tailMomentInf_top_eq_zero_iff_exists_summable`: `ℝ≥0∞`-valued moment-tail infimum functional and
  its equivalence to existence of a summable tail bound for some `κ ≥ 1`.
* `Papers.arxiv_2505_21102.isFiniteMeasure_sum_dirac`, `isProbabilityMeasure_sum_dirac`,
  `abs_measureReal_sub_le_tvDist`, and `tvDist_sum_dirac_le_tsum_abs`: finiteness, normalization,
  and `ℓ¹` total variation upper bounds for countable `ℕ`-indexed atomic measures.
* `Papers.arxiv_2505_21102.exists_subseq_moment_measure`: constructive subsequence limit theorem
  extracting a strictly increasing truncation subsequence along which `truncatedMomentMeasure`
  converges in total variation to a strictly positive discrete probability measure satisfying the
  floored tail bound and all split-moment equations.
* `Papers.arxiv_2505_21102.exists_moment_measure_of_strictMono`, `exists_moment_measure`, and
  `not_exists_moment_measure_all_nat_of_finite`: split-moment measure existence for `c₀ = ⊤`,
  general `c₀ : ℕ∞` existence with upper-saturation behavior past a finite cutoff, and a concrete
  counterexample showing that exact split-moment equality cannot hold for all `y ∈ ℕ` when `c₀` is
  finite.

## Source correspondence

* Moment-tail regularity condition (`tailMomentInf`, `tailMomentInf_eq_zero_iff_exists_summable`):
  Section III-A, Theorem 2 (`\label{thm:moment_theorem}`, eq. (22), lines 446–455 of
  `arXiv:2505.21102v1`).
* Subsequence extraction, total variation convergence, probability normalization, and passage to the
  limit in the split-moment equations (`tvDist_sum_dirac_le_tsum_abs`,
  `exists_subseq_moment_measure`, `exists_moment_measure_of_strictMono`, `exists_moment_measure`):
  Section III-C (`\subsection{Extension to the General Case}`, eqs. (42)–(61), lines 552–623).

## Formalization Notes

* In Section III-A, Theorem 2 (`\label{thm:moment_theorem}`, eq. (23), lines 446–454 of
  `arXiv:2505.21102v1`), the hypothesis allows a finite saturation cutoff `c₀ < ∞`, whereas the
  displayed conclusion writes exact split-moment equality
  `E[W^y 1_{W ≤ f(y)}] = E[W^y 1_{W > f(y)}]` for every `y ∈ ℕ₀`. When `c₀ < ∞`, every point of the
  prescribed support `W` satisfies `w ≤ f(c₀) = f(y)` for `y ≥ c₀`, so `E[W^y 1_{W > f(y)}] = 0`
  while `E[W^y 1_{W ≤ f(y)}] > 0` (`not_exists_moment_measure_all_nat_of_finite`). Indeed, Section
  II, item 2 (line 369) explains that bounded support corresponds to conditional medians saturating
  at `f(c₀)` for `y ≥ c₀`. Accordingly, `exists_moment_measure_of_strictMono` proves exact equality
  for all `y ∈ ℕ` when `c₀ = ⊤`, and `exists_moment_measure` proves exact equality for `(y : ℕ∞) <
  c₀` together with the upper-saturation inequalities needed to realize `med(X | Y = y) = f(y)` for
  all `y ≥ c₀` when `c₀ < ∞`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2505_21102

/-! ### Moment-tail infimum regularity functional -/

/-- Moment-tail infimum functional
`⨅ κ ≥ 1, ⨅ N : ℕ, ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ c₀}, (f ⌊i / κ⌋₊ / f i)^{i / κ} * f i ^ y`,
valued in `ℝ≥0∞` so that divergent tail series evaluate to `∞` rather than `0`. -/
noncomputable def tailMomentInf (c₀ : ℕ∞) (f : ℕ → ℝ) (y : ℕ) : ℝ≥0∞ :=
  ⨅ κ : Set.Ici (1 : ℝ), ⨅ N : ℕ,
    ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ c₀},
      ENNReal.ofReal ((f ⌊(i : ℝ) / (κ : ℝ)⌋₊ / f i) ^ ((i : ℝ) / (κ : ℝ)) * f i ^ y)

/-- Definitional unfolding of `tailMomentInf`. -/
theorem tailMomentInf_def (c₀ : ℕ∞) (f : ℕ → ℝ) (y : ℕ) :
    tailMomentInf c₀ f y =
      ⨅ κ : Set.Ici (1 : ℝ), ⨅ N : ℕ,
        ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ c₀},
          ENNReal.ofReal
            ((f ⌊(i : ℝ) / (κ : ℝ)⌋₊ / f i) ^ ((i : ℝ) / (κ : ℝ)) * f i ^ y) := rfl

/-- When the cutoff `c₀ = (c : ℕ∞)` is finite, the moment-tail infimum vanishes identically because
the index set `{i : ℕ // N < i ∧ i ≤ c}` is empty for `N = c`. -/
theorem tailMomentInf_of_coe (c : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    tailMomentInf (c : ℕ∞) f y = 0 := by
  rw [← nonpos_iff_eq_zero, tailMomentInf_def]
  refine iInf_le_of_le ⟨1, le_rfl⟩ (iInf_le_of_le c ?_)
  have hempty : IsEmpty {i : ℕ // c < i ∧ (i : ℕ∞) ≤ (c : ℕ∞)} :=
    ⟨fun i ↦ Nat.not_le_of_gt i.2.1 (Nat.cast_le.mp i.2.2)⟩
  simp

private def natTailTopEquiv (N : ℕ) : ℕ ≃ {i : ℕ // N < i ∧ (i : ℕ∞) ≤ ⊤} where
  toFun m := ⟨m + (N + 1), by omega, le_top⟩
  invFun i := i.1 - (N + 1)
  left_inv m := by dsimp; omega
  right_inv i := by ext; have := i.2.1; dsimp; omega

private theorem tailTerm_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (κ : ℝ) (y i : ℕ) :
    0 ≤ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * f i ^ y :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (hf _) (hf i)) _) (pow_nonneg (hf i) y)

/-- At `c₀ = ⊤`, the moment-tail infimum `tailMomentInf ⊤ f y` vanishes if and only if there exists
`κ ≥ 1` for which `i ↦ (f ⌊i / κ⌋₊ / f i)^{i / κ} * f i ^ y` is summable on `ℕ`. -/
theorem tailMomentInf_top_eq_zero_iff_exists_summable {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (y : ℕ) :
    tailMomentInf ⊤ f y = 0 ↔
      ∃ κ : ℝ, 1 ≤ κ ∧
        Summable (fun i : ℕ ↦ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * f i ^ y) := by
  let g : ℝ → ℕ → ℝ := fun κ i ↦ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * f i ^ y
  constructor
  · intro hzero
    have hlt : tailMomentInf ⊤ f y < 1 := by rw [hzero]; exact zero_lt_one
    rw [tailMomentInf_def, iInf_lt_iff] at hlt
    obtain ⟨κ, hltN⟩ := hlt
    rw [iInf_lt_iff] at hltN
    obtain ⟨N, htsum_lt⟩ := hltN
    have htsum_eq :
        (∑' m : ℕ, ENNReal.ofReal (g κ (m + (N + 1)))) =
          ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ ⊤}, ENNReal.ofReal (g κ i.1) :=
      (natTailTopEquiv N).tsum_eq (fun i ↦ ENNReal.ofReal (g κ i.1))
    have hne_top : (∑' m : ℕ, ENNReal.ofReal (g κ (m + (N + 1)))) ≠ ⊤ :=
      (htsum_eq.trans_lt (htsum_lt.trans_le le_top)).ne
    have hsum_shift : Summable (fun m : ℕ ↦ g κ (m + (N + 1))) := by
      refine summable_of_sum_range_le (fun m ↦ tailTerm_nonneg hf κ y _)
        (c := (∑' m : ℕ, ENNReal.ofReal (g κ (m + (N + 1)))).toReal) fun n ↦ ?_
      have hle : ENNReal.ofReal (∑ m ∈ Finset.range n, g κ (m + (N + 1))) ≤
          ∑' m : ℕ, ENNReal.ofReal (g κ (m + (N + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ tailTerm_nonneg hf κ y _)]
        exact sum_le_tsum (Finset.range n)
      exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ tailTerm_nonneg hf κ y _)) ▸
        ENNReal.toReal_mono hne_top hle
    exact ⟨κ.1, κ.2, (summable_nat_add_iff (N + 1)).mp hsum_shift⟩
  · rintro ⟨κ, hκ, hsum⟩
    rw [← nonpos_iff_eq_zero, tailMomentInf_def]
    refine iInf_le_of_le ⟨κ, hκ⟩ ?_
    rw [nonpos_iff_eq_zero]
    have htend :
        Tendsto
          (fun N : ℕ ↦ ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ ⊤}, ENNReal.ofReal (g κ i.1))
          atTop (𝓝 0) := by
      have hreal : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, g κ (m + (N + 1))) atTop (𝓝 0) := by
        have hpart : Tendsto (fun N : ℕ ↦ (∑' m : ℕ, g κ m) - ∑ m ∈ Finset.range (N + 1), g κ m)
            atTop (𝓝 ((∑' m : ℕ, g κ m) - ∑' m : ℕ, g κ m)) :=
          tendsto_const_nhds.sub (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
        rw [sub_self] at hpart
        refine hpart.congr fun N ↦ ?_
        have hshift : Summable (fun m : ℕ ↦ g κ (m + (N + 1))) :=
          (summable_nat_add_iff (N + 1)).mpr hsum
        linarith [hshift.hasSum.sum_range_add.tsum_eq]
      have hofReal :
          Tendsto (fun N : ℕ ↦ ENNReal.ofReal (∑' m : ℕ, g κ (m + (N + 1)))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal hreal
      refine hofReal.congr fun N ↦ ?_
      have hshift : Summable (fun m : ℕ ↦ g κ (m + (N + 1))) :=
        (summable_nat_add_iff (N + 1)).mpr hsum
      rw [ENNReal.ofReal_tsum_of_nonneg (f := fun m ↦ g κ (m + (N + 1)))
        (fun m ↦ tailTerm_nonneg hf κ y _) hshift]
      exact (natTailTopEquiv N).tsum_eq (fun i ↦ ENNReal.ofReal (g κ i.1))
    by_contra hne
    have hpos : 0 < ⨅ N : ℕ, ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ ⊤}, ENNReal.ofReal (g κ i.1) :=
      pos_iff_ne_zero.mpr hne
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hpos)).exists
    exact (not_lt_of_ge (iInf_le
      (fun N : ℕ ↦ ∑' i : {i : ℕ // N < i ∧ (i : ℕ∞) ≤ ⊤}, ENNReal.ofReal (g κ i.1)) N)) hN

/-- General characterization of `tailMomentInf c₀ f y = 0`: for any nonnegative sequence `f` and
cutoff `c₀ : ℕ∞`, the moment-tail infimum vanishes if and only if there exists `κ ≥ 1` such that
`(f ⌊i / κ⌋₊ / f i)^{i / κ} * f i ^ y` is summable over `{i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ c₀}`. -/
theorem tailMomentInf_eq_zero_iff_exists_summable {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (y : ℕ) :
    tailMomentInf c₀ f y = 0 ↔
      ∃ κ : ℝ, 1 ≤ κ ∧
        Summable (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ c₀} ↦
          (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * f i ^ y) := by
  cases c₀ with
  | coe c =>
    refine ⟨fun _ ↦ ⟨1, le_rfl, ?_⟩, fun _ ↦ tailMomentInf_of_coe c f y⟩
    have hfin : Finite {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ (c : ℕ∞)} :=
      Finite.of_injective
        (fun i : {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ (c : ℕ∞)} ↦
          (⟨i.1, Nat.lt_succ_of_le (Nat.cast_le.mp i.2.2)⟩ : Fin (c + 1)))
        (fun _ _ h ↦ Subtype.ext (Fin.ext_iff.mp h))
    let _ : Fintype {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ (c : ℕ∞)} := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  | top =>
    rw [tailMomentInf_top_eq_zero_iff_exists_summable hf y]
    refine exists_congr fun κ ↦ and_congr_right fun _ ↦ ?_
    let e : ℕ ≃ {i : ℕ // 1 ≤ i ∧ (i : ℕ∞) ≤ ⊤} :=
      { toFun := fun m ↦ ⟨m + 1, by omega, le_top⟩
        invFun := fun i ↦ i.1 - 1
        left_inv := fun m ↦ by dsimp
        right_inv := fun i ↦ by ext; have := i.2.1; dsimp; omega }
    rw [← e.summable_iff]
    exact (summable_nat_add_iff 1).symm

/-! ### Total variation distance bounds for countable atomic measures -/

private theorem sum_dirac_apply_measurable (w : ℕ → ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsp : Summable p) {s : Set ℝ} (hs : MeasurableSet s) :
    (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i))) s =
      ENNReal.ofReal (∑' i : ℕ, (w ⁻¹' s).indicator p i) := by
  rw [Measure.sum_apply _ hs, ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ Set.indicator_nonneg (fun j _ ↦ hp j) i) (hsp.indicator (w ⁻¹' s))]
  refine tsum_congr fun i ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hi : w i ∈ s <;> simp [Set.mem_preimage, hi]

private theorem sum_dirac_real_apply_measurable (w : ℕ → ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsp : Summable p) {s : Set ℝ} (hs : MeasurableSet s) :
    (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i))).real s =
      ∑' i : ℕ, (w ⁻¹' s).indicator p i := by
  rw [measureReal_def, sum_dirac_apply_measurable w hp hsp hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ Set.indicator_nonneg (fun j _ ↦ hp j) i)]

/-- Countable `ℕ`-indexed atomic measure `∑' i, ENNReal.ofReal (p i) • Measure.dirac (w i)` is
finite whenever `p` is nonnegative and summable. -/
theorem isFiniteMeasure_sum_dirac (w : ℕ → ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsp : Summable p) :
    IsFiniteMeasure (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i))) := by
  refine ⟨?_⟩
  rw [sum_dirac_apply_measurable w hp hsp MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

/-- Countable `ℕ`-indexed atomic measure `∑' i, ENNReal.ofReal (p i) • Measure.dirac (w i)` is a
probability measure whenever `p` is nonnegative, summable, and satisfies `∑' i, p i = 1`. -/
theorem isProbabilityMeasure_sum_dirac (w : ℕ → ℝ) {p : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsp : Summable p) (hone : ∑' i : ℕ, p i = 1) :
    IsProbabilityMeasure
      (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i))) := by
  refine ⟨?_⟩
  rw [sum_dirac_apply_measurable w hp hsp MeasurableSet.univ, Set.preimage_univ,
    Set.indicator_univ, hone, ENNReal.ofReal_one]

/-- For any two finite measures `μ` and `ν` on `ℝ` and any measurable set `s`, the difference of
their real values on `s` is bounded by their total variation distance `tvDist μ ν`. -/
theorem abs_measureReal_sub_le_tvDist (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set ℝ} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν := by
  have hen : ENNReal.ofReal |μ.real s - ν.real s| ≤ etvDist μ ν := by
    have hval : (μ.toSignedMeasure - ν.toSignedMeasure) s = μ.real s - ν.real s := by
      simp [hs]
    calc
      ENNReal.ofReal |μ.real s - ν.real s|
        = ‖(μ.toSignedMeasure - ν.toSignedMeasure) s‖ₑ := by
          rw [hval, ← Real.norm_eq_abs, ofReal_norm]
      _ ≤ (μ.toSignedMeasure - ν.toSignedMeasure).variation s :=
          VectorMeasure.eNorm_measure_le_variation _ s
      _ ≤ (μ.toSignedMeasure - ν.toSignedMeasure).variation Set.univ :=
          measure_mono (Set.subset_univ s)
      _ = etvDist μ ν := by
          rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
  rw [tvDist, ← ENNReal.toReal_ofReal (abs_nonneg (μ.real s - ν.real s))]
  exact ENNReal.toReal_mono (etvDist_ne_top μ ν) hen

/-- Total variation upper bound for countable `ℕ`-indexed atomic measures sharing an atom sequence
`w : ℕ → ℝ`: if `p` and `q` are nonnegative and summable, then the total variation distance between
`∑' i, p_i δ_{w_i}` and `∑' i, q_i δ_{w_i}` is at most `∑' i, |p i - q i|`. -/
theorem tvDist_sum_dirac_le_tsum_abs (w : ℕ → ℝ) {p q : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hsp : Summable p) (hsq : Summable q) :
    tvDist (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i)))
      (Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (q i) • Measure.dirac (w i))) ≤
      ∑' i : ℕ, |p i - q i| := by
  let μ := Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (w i))
  let ν := Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (q i) • Measure.dirac (w i))
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_sum_dirac w hp hsp
  have hν : IsFiniteMeasure ν := isFiniteMeasure_sum_dirac w hq hsq
  have hs_diff : Summable (fun i : ℕ ↦ |p i - q i|) := (hsp.sub hsq).abs
  let m : Measure ℝ :=
    Measure.sum (fun i : ℕ ↦ ENNReal.ofReal |p i - q i| • Measure.dirac (w i))
  have hetv : etvDist μ ν ≤ m Set.univ := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    refine VectorMeasure.variation_apply_le_of_forall_eNorm_le MeasurableSet.univ
      fun E hE _ ↦ ?_
    have hval : (μ.toSignedMeasure - ν.toSignedMeasure) E = μ.real E - ν.real E := by simp [hE]
    rw [hval, ← ofReal_norm, Real.norm_eq_abs,
      sum_dirac_apply_measurable w (fun i ↦ abs_nonneg _) hs_diff hE]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sum_dirac_real_apply_measurable w hp hsp hE,
      sum_dirac_real_apply_measurable w hq hsq hE,
      ← (hsp.indicator (w ⁻¹' E)).tsum_sub (hsq.indicator (w ⁻¹' E))]
    have hs_ind : Summable (fun i ↦ ‖(w ⁻¹' E).indicator p i - (w ⁻¹' E).indicator q i‖) := by
      simp_rw [Real.norm_eq_abs]
      exact ((hsp.indicator (w ⁻¹' E)).sub (hsq.indicator (w ⁻¹' E))).abs
    have hnorm := norm_tsum_le_tsum_norm hs_ind
    simp only [Real.norm_eq_abs] at hnorm
    refine hnorm.trans_eq (tsum_congr fun i ↦ ?_)
    by_cases hi : i ∈ w ⁻¹' E <;> simp [hi]
  have hm_univ : m Set.univ = ENNReal.ofReal (∑' i : ℕ, |p i - q i|) := by
    dsimp [m]
    rw [sum_dirac_apply_measurable w (fun i ↦ abs_nonneg _) hs_diff MeasurableSet.univ,
      Set.preimage_univ, Set.indicator_univ]
  rw [hm_univ] at hetv
  rw [tvDist, ← ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ abs_nonneg (p i - q i))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv

/-! ### Subsequence extraction and total variation convergence for `c₀ = ⊤` -/

private noncomputable def truncatedProbSeq (f : ℕ → ℝ) (M i : ℕ) : ℝ :=
  if h : i < M + 1 then splitMomentProbVec M (fun j ↦ f j.1) ⟨i, h⟩ else 0

private theorem truncatedProbSeq_nonneg {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f) {M : ℕ}
    (hM : 1 ≤ M) (i : ℕ) : 0 ≤ truncatedProbSeq f M i := by
  dsimp [truncatedProbSeq]
  split_ifs with hi
  · exact (isSplitMomentProbVec_splitMomentProbVec hM (fun j ↦ hf.pos j.1)
      (hf.strictMonoOn_Iic le_top)).1 ⟨i, hi⟩
  · exact le_rfl

private theorem truncatedProbSeq_le_one {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f) {M : ℕ}
    (hM : 1 ≤ M) (i : ℕ) : truncatedProbSeq f M i ≤ 1 := by
  dsimp [truncatedProbSeq]
  split_ifs with hi
  · have hp := isSplitMomentProbVec_splitMomentProbVec hM (fun j ↦ hf.pos j.1)
      (hf.strictMonoOn_Iic le_top)
    rw [← hp.2.1]
    exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ _)
  · norm_num

private theorem summable_truncatedProbSeq (f : ℕ → ℝ) (M : ℕ) :
    Summable (truncatedProbSeq f M) :=
  summable_of_ne_finset_zero (s := Finset.range (M + 1)) fun i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    dsimp [truncatedProbSeq]
    exact dite_eq_right (not_lt_of_ge hi)

private theorem tsum_truncatedProbSeq {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f) {M : ℕ}
    (hM : 1 ≤ M) : ∑' i : ℕ, truncatedProbSeq f M i = 1 := by
  rw [tsum_eq_sum (s := Finset.range (M + 1)) fun i hi ↦ by
    simp only [Finset.mem_range, not_lt] at hi
    dsimp [truncatedProbSeq]
    exact dite_eq_right (not_lt_of_ge hi)]
  rw [← Fin.sum_univ_eq_sum_range]
  have hcongr : (∑ j : Fin (M + 1), truncatedProbSeq f M j.1) =
      ∑ j : Fin (M + 1), splitMomentProbVec M (fun k ↦ f k.1) j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [truncatedProbSeq, j.is_lt]
  rw [hcongr]
  exact (isSplitMomentProbVec_splitMomentProbVec hM (fun j ↦ hf.pos j.1)
    (hf.strictMonoOn_Iic le_top)).2.1

private theorem truncatedMomentMeasure_real_singleton_eq_truncatedProbSeq {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo ⊤ f) {M : ℕ} (hM : 1 ≤ M) (i : ℕ) :
    (truncatedMomentMeasure f M).real {f i} = truncatedProbSeq f M i := by
  dsimp [truncatedProbSeq]
  split_ifs with hi
  · exact truncatedMomentMeasure_real_singleton hf hM le_top ⟨i, hi⟩
  · rw [truncatedMomentMeasure_real_apply hf hM le_top]
    refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem ?_ _
    simp only [Set.mem_singleton_iff]
    exact ((isIncreasingUpTo_top_iff.mp hf).2 (by omega : j.1 < i)).ne

private theorem truncatedMomentMeasure_eq_sum_dirac {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f)
    {M : ℕ} (hM : 1 ≤ M) :
    truncatedMomentMeasure f M =
      Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (truncatedProbSeq f M i) • Measure.dirac (f i)) := by
  ext s hs
  rw [truncatedMomentMeasure_def, sum_apply,
    sum_dirac_apply_measurable f (truncatedProbSeq_nonneg hf hM) (summable_truncatedProbSeq f M) hs]
  have htsum : (∑' i : ℕ, (f ⁻¹' s).indicator (truncatedProbSeq f M) i) =
      ∑ i ∈ Finset.range (M + 1), (f ⁻¹' s).indicator (truncatedProbSeq f M) i :=
    tsum_eq_sum fun i hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi
      simp [truncatedProbSeq, not_lt_of_ge hi]
  rw [htsum, ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ Set.indicator_nonneg (fun j _ ↦ truncatedProbSeq_nonneg hf hM j) i),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hj : f j.1 ∈ s <;> simp [Set.mem_preimage, hj, truncatedProbSeq, j.is_lt]

private theorem exists_uniform_moment_bound {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f)
    (htail : ∀ y : ℕ, tailMomentInf ⊤ f y = 0) (y : ℕ) :
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧ Summable B ∧
      ∀ M : ℕ, 1 ≤ M → ∀ i : ℕ, truncatedProbSeq f M i * f i ^ y ≤ B i := by
  have hf_nn : ∀ i, 0 ≤ f i := fun i ↦ (hf.pos i).le
  obtain ⟨κ, hκ, hsum⟩ :=
    (tailMomentInf_top_eq_zero_iff_exists_summable hf_nn (y + 1)).mp (htail (y + 1))
  let B : ℕ → ℝ :=
    fun i ↦ (f 0)⁻¹ * ((f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * f i ^ (y + 1))
  have hf0_pos : 0 < f 0 := hf.pos 0
  refine ⟨B, fun i ↦ mul_nonneg (inv_nonneg.mpr hf0_pos.le) (tailTerm_nonneg hf_nn κ (y + 1) i),
    hsum.mul_left (f 0)⁻¹, fun M hM i ↦ ?_⟩
  have hprob : IsProbabilityMeasure (truncatedMomentMeasure f M) :=
    isProbabilityMeasure_truncatedMomentMeasure hf hM le_top
  have hle_Ici : truncatedProbSeq f M i ≤ (truncatedMomentMeasure f M).real (Set.Ici (f i)) := by
    rw [← truncatedMomentMeasure_real_singleton_eq_truncatedProbSeq hf hM i]
    exact measureReal_mono (Set.singleton_subset_iff.mpr le_rfl)
  have htail_M := truncatedMomentMeasure_real_Ici_le_mul_rpow hf hM le_top hκ i
  have hfk_ge : f 0 ≤ f ⌊(i : ℝ) / κ⌋₊ := hf.monotone (Nat.zero_le _)
  have hinv_le : (f ⌊(i : ℝ) / κ⌋₊)⁻¹ ≤ (f 0)⁻¹ := inv_anti₀ hf0_pos hfk_ge
  calc
    truncatedProbSeq f M i * f i ^ y
      ≤ (truncatedMomentMeasure f M).real (Set.Ici (f i)) * f i ^ y :=
        mul_le_mul_of_nonneg_right hle_Ici (pow_nonneg (hf_nn i) y)
    _ ≤ ((f i / f ⌊(i : ℝ) / κ⌋₊) * (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ)) * f i ^ y :=
        mul_le_mul_of_nonneg_right htail_M (pow_nonneg (hf_nn i) y)
    _ = (f ⌊(i : ℝ) / κ⌋₊)⁻¹ *
          ((f ⌊(i : ℝ) / κ⌋₊ / f i) ^ ((i : ℝ) / κ) * f i ^ (y + 1)) := by
        rw [div_eq_mul_inv, pow_succ]; ring
    _ ≤ B i :=
        mul_le_mul_of_nonneg_right hinv_le (tailTerm_nonneg hf_nn κ (y + 1) i)

/-- Constructive subsequence limit theorem for `c₀ = ⊤`: under `IsIncreasingUpTo ⊤ f` and vanishing
moment-tail infima for all `y : ℕ`, there exist a discrete probability measure `P_W`, a strictly
positive summable weight sequence `p : ℕ → ℝ` summing to `1`, and a strictly increasing truncation
subsequence `φ : ℕ → ℕ` (`φ k ≥ 1`) along which `truncatedMomentMeasure f (φ k)` converges to `P_W`
coordinatewise and in total variation distance, preserving the floored tail concentration bound and
satisfying all split-moment equations `∫_{w ≤ f(y)} w^y dP_W = ∫_{w > f(y)} w^y dP_W`. -/
theorem exists_subseq_moment_measure {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f)
    (htail : ∀ y : ℕ, tailMomentInf ⊤ f y = 0) :
    ∃ (P_W : Measure ℝ) (p : ℕ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ k : ℕ, 1 ≤ φ k) ∧
      (∀ i : ℕ, 0 < p i) ∧ Summable p ∧ ∑' i : ℕ, p i = 1 ∧
      P_W = Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (f i)) ∧
      IsProbabilityMeasure P_W ∧
      P_W (supportSet f)ᶜ = 0 ∧
      {w : ℝ | P_W {w} ≠ 0} = supportSet f ∧
      (∀ i : ℕ, P_W.real {f i} = p i) ∧
      (∀ i : ℕ,
        Tendsto (fun k ↦ (truncatedMomentMeasure f (φ k)).real {f i})
          atTop (𝓝 (p i))) ∧
      Tendsto (fun k ↦ tvDist (truncatedMomentMeasure f (φ k)) P_W)
        atTop (𝓝 0) ∧
      (∀ {κ : ℝ}, 1 ≤ κ → ∀ i : ℕ,
        P_W.real (Set.Ici (f i)) ≤
          (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ)) ∧
      (∀ y : ℕ, Integrable (fun w : ℝ ↦ w ^ y) P_W) ∧
      (∀ y : ℕ, ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W) := by
  classical
  have hf_mono : StrictMono f := (isIncreasingUpTo_top_iff.mp hf).2
  have hK : IsCompact (Set.univ.pi fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ m : ℕ,
      truncatedProbSeq f (m + 1) ∈ Set.univ.pi (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) :=
    fun m i _ ↦ ⟨truncatedProbSeq_nonneg hf (by omega) i, truncatedProbSeq_le_one hf (by omega) i⟩
  obtain ⟨p, hp_mem, ψ, hψ_mono, hψ_tendsto⟩ := hK.isSeqCompact hmem
  let φ : ℕ → ℕ := fun k ↦ ψ k + 1
  have hφ_mono : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1
  have hφ1 : ∀ k : ℕ, 1 ≤ φ k := fun k ↦ Nat.le_add_left 1 (ψ k)
  have hp_nn : ∀ i : ℕ, 0 ≤ p i := fun i ↦ (hp_mem i trivial).1
  have hcoord : ∀ i : ℕ, Tendsto (fun k ↦ truncatedProbSeq f (φ k) i) atTop (𝓝 (p i)) :=
    tendsto_pi_nhds.mp hψ_tendsto
  have hp_pos : ∀ i : ℕ, 0 < p i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have hconst : ∀ k : ℕ, truncatedProbSeq f (φ k) 0 = 1 / 2 := fun k ↦ by
        change splitMomentProbVec (φ k) (fun j ↦ f j.1) 0 = 1 / 2
        exact (isSplitMomentProbVec_splitMomentProbVec (hφ1 k) (fun j ↦ hf.pos j.1)
          (hf.strictMonoOn_Iic le_top)).apply_zero_eq_one_half (hφ1 k)
      have hp0 : p 0 = 1 / 2 :=
        tendsto_nhds_unique (hcoord 0) (by simp [hconst])
      linarith
    · let c : ℝ :=
        (f (i + 1) - f (i - 1)) * f 0 ^ (i - 1) /
          (2 * f i ^ (i - 1) * (f i + f (i + 1)))
      have hdiff_pos : 0 < f (i + 1) - f (i - 1) := sub_pos.mpr (hf_mono (by omega))
      have hc_pos : 0 < c := by
        have := hf.pos 0; have := hf.pos i; have := hf.pos (i + 1)
        positivity
      have hev : ∀ᶠ k in atTop, c ≤ truncatedProbSeq f (φ k) i := by
        refine eventually_atTop.mpr ⟨i + 1, fun k hk ↦ ?_⟩
        have hiφ : i + 1 ≤ φ k := hk.trans (hφ_mono.id_le k)
        have hp_vec := isSplitMomentProbVec_splitMomentProbVec (hφ1 k) (fun j ↦ hf.pos j.1)
          (hf.strictMonoOn_Iic le_top)
        have hlb := hp_vec.interior_lower_bound (fun j ↦ hf.pos j.1)
          (hf.strictMonoOn_Iic le_top) (by omega : 1 ≤ i) hiφ
        simpa [truncatedProbSeq, show i < φ k + 1 by omega, c] using hlb
      exact hc_pos.trans_le (ge_of_tendsto (hcoord i) hev)
  obtain ⟨B₀, hB₀_nn, hB₀_sum, hB₀_le⟩ := exists_uniform_moment_bound hf htail 0
  have hB₀_bound : ∀ k i : ℕ, truncatedProbSeq f (φ k) i ≤ B₀ i := fun k i ↦ by
    simpa using hB₀_le (φ k) (hφ1 k) i
  have hp_le_B₀ : ∀ i : ℕ, p i ≤ B₀ i :=
    fun i ↦ le_of_tendsto' (hcoord i) fun k ↦ hB₀_bound k i
  have hp_sum : Summable p := Summable.of_nonneg_of_le hp_nn hp_le_B₀ hB₀_sum
  have hp_tsum_one : ∑' i : ℕ, p i = 1 := by
    have htend : Tendsto (fun k ↦ ∑' i : ℕ, truncatedProbSeq f (φ k) i) atTop (𝓝 (∑' i, p i)) :=
      tendsto_tsum_of_dominated_convergence hB₀_sum hcoord
        (Eventually.of_forall fun k i ↦ by
          rw [Real.norm_of_nonneg (truncatedProbSeq_nonneg hf (hφ1 k) i)]
          exact hB₀_bound k i)
    have hconst1 : ∀ k : ℕ, (∑' i : ℕ, truncatedProbSeq f (φ k) i) = 1 :=
      fun k ↦ tsum_truncatedProbSeq hf (hφ1 k)
    exact tendsto_nhds_unique htend (by simp [hconst1])
  let P_W : Measure ℝ := Measure.sum (fun i : ℕ ↦ ENNReal.ofReal (p i) • Measure.dirac (f i))
  have hprob : IsProbabilityMeasure P_W := isProbabilityMeasure_sum_dirac f hp_nn hp_sum hp_tsum_one
  have hsupp_meas : MeasurableSet (supportSet f) := by
    rw [supportSet_eq_range]
    exact (Set.countable_range f).measurableSet
  have hcompl_zero : P_W (supportSet f)ᶜ = 0 := by
    rw [sum_dirac_apply_measurable f hp_nn hp_sum hsupp_meas.compl]
    have hzero : (f ⁻¹' (supportSet f)ᶜ).indicator p = 0 := by
      ext i
      have hmem_i : f i ∈ supportSet f := by rw [supportSet_eq_range]; exact Set.mem_range_self i
      simp [hmem_i]
    rw [hzero]
    simp
  have hreal_singleton : ∀ i : ℕ, P_W.real {f i} = p i := fun i ↦ by
    rw [sum_dirac_real_apply_measurable f hp_nn hp_sum (measurableSet_singleton (f i))]
    have hpre : f ⁻¹' ({f i} : Set ℝ) = {i} := by
      ext j; simp [hf_mono.injective.eq_iff]
    rw [hpre, tsum_eq_single i fun j hj ↦ Set.indicator_of_notMem (by simp [hj]) p]
    simp
  have hatoms : {w : ℝ | P_W {w} ≠ 0} = supportSet f := by
    ext w
    rw [Set.mem_ofPred_eq, supportSet_eq_range, Set.mem_range]
    constructor
    · intro hne
      by_contra hnot
      push Not at hnot
      refine hne ?_
      rw [sum_dirac_apply_measurable f hp_nn hp_sum (measurableSet_singleton w)]
      have hzero : (f ⁻¹' ({w} : Set ℝ)).indicator p = 0 := by
        ext i; simp [hnot i]
      rw [hzero]
      simp
    · rintro ⟨i, rfl⟩ hzero
      have hr : P_W.real {f i} = 0 := by simp [measureReal_def, hzero]
      rw [hreal_singleton i] at hr
      exact (hp_pos i).ne' hr
  have hcoord_meas : ∀ i : ℕ,
      Tendsto (fun k ↦ (truncatedMomentMeasure f (φ k)).real {f i}) atTop (𝓝 (p i)) := by
    intro i
    refine (hcoord i).congr fun k ↦ ?_
    exact (truncatedMomentMeasure_real_singleton_eq_truncatedProbSeq hf (hφ1 k) i).symm
  have hl1_tendsto :
      Tendsto (fun k ↦ ∑' i : ℕ, |truncatedProbSeq f (φ k) i - p i|) atTop (𝓝 0) := by
    have hdom := tendsto_tsum_of_dominated_convergence (hB₀_sum.add hB₀_sum)
      (g := fun _ : ℕ ↦ (0 : ℝ))
      (fun i ↦ by simpa using ((hcoord i).sub (tendsto_const_nhds (x := p i))).abs)
      (Eventually.of_forall fun k i ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        calc
          |truncatedProbSeq f (φ k) i - p i|
            ≤ |truncatedProbSeq f (φ k) i| + |p i| := abs_sub _ _
          _ = truncatedProbSeq f (φ k) i + p i := by
              rw [abs_of_nonneg (truncatedProbSeq_nonneg hf (hφ1 k) i), abs_of_nonneg (hp_nn i)]
          _ ≤ B₀ i + B₀ i := add_le_add (hB₀_bound k i) (hp_le_B₀ i))
    simpa using hdom
  have htv_tendsto :
      Tendsto (fun k ↦ tvDist (truncatedMomentMeasure f (φ k)) P_W) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1_tendsto
      (fun _ ↦ tvDist_nonneg) fun k ↦ ?_
    rw [truncatedMomentMeasure_eq_sum_dirac hf (hφ1 k)]
    exact tvDist_sum_dirac_le_tsum_abs f (truncatedProbSeq_nonneg hf (hφ1 k)) hp_nn
      (summable_truncatedProbSeq f (φ k)) hp_sum
  have htail_PW : ∀ {κ : ℝ}, 1 ≤ κ → ∀ i : ℕ,
      P_W.real (Set.Ici (f i)) ≤ (f ⌊(i : ℝ) / κ⌋₊ / f i) ^ (⌊(i : ℝ) / κ⌋₊ : ℕ) := by
    intro κ hκ i
    have htend_Ici :
        Tendsto (fun k ↦ (truncatedMomentMeasure f (φ k)).real (Set.Ici (f i)))
          atTop (𝓝 (P_W.real (Set.Ici (f i)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv_tendsto
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hfin_k : IsFiniteMeasure (truncatedMomentMeasure f (φ k)) := by
        have := isProbabilityMeasure_truncatedMomentMeasure hf (hφ1 k) le_top
        infer_instance
      rw [Real.norm_eq_abs]
      exact abs_measureReal_sub_le_tvDist _ _ measurableSet_Ici
    exact le_of_tendsto' htend_Ici fun k ↦
      truncatedMomentMeasure_real_Ici_le_pow_floor hf (hφ1 k) le_top hκ i
  have hmom_all : ∀ y : ℕ, Integrable (fun w : ℝ ↦ w ^ y) P_W ∧
      ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W := by
    intro y
    obtain ⟨B, hB_nn, hB_sum, hB_le⟩ := exists_uniform_moment_bound hf htail y
    have hp_mom_le : ∀ i : ℕ, p i * f i ^ y ≤ B i := fun i ↦
      le_of_tendsto' ((hcoord i).mul_const (f i ^ y)) fun k ↦ hB_le (φ k) (hφ1 k) i
    have hp_mom_sum : Summable (fun i : ℕ ↦ p i * f i ^ y) :=
      Summable.of_nonneg_of_le
        (fun i ↦ mul_nonneg (hp_nn i) (pow_nonneg (hf.pos i).le y)) hp_mom_le hB_sum
    have hint : Integrable (fun w : ℝ ↦ w ^ y) P_W := by
      refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) ?_
      refine hp_mom_sum.congr fun i ↦ ?_
      rw [ENNReal.toReal_ofReal (hp_nn i), Real.norm_of_nonneg (pow_nonneg (hf.pos i).le y)]
    have hset_tendsto : ∀ {s : Set ℝ}, MeasurableSet s →
        Tendsto (fun k ↦ ∫ w in s, w ^ y ∂truncatedMomentMeasure f (φ k))
          atTop (𝓝 (∫ w in s, w ^ y ∂P_W)) := by
      intro s hs
      have hexpr_PW : ∫ w in s, w ^ y ∂P_W =
          ∑' i : ℕ, (if f i ∈ s then p i * f i ^ y else 0) := by
        rw [← integral_indicator hs, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
        refine tsum_congr fun i ↦ ?_
        rw [ENNReal.toReal_ofReal (hp_nn i), smul_eq_mul, Set.indicator_apply]
        split_ifs <;> ring
      have hexpr_k : ∀ k : ℕ, ∫ w in s, w ^ y ∂truncatedMomentMeasure f (φ k) =
          ∑' i : ℕ, (if f i ∈ s then truncatedProbSeq f (φ k) i * f i ^ y else 0) := fun k ↦ by
        rw [truncatedMomentMeasure_eq_sum_dirac hf (hφ1 k), ← integral_indicator hs,
          integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
        refine tsum_congr fun i ↦ ?_
        rw [ENNReal.toReal_ofReal (truncatedProbSeq_nonneg hf (hφ1 k) i), smul_eq_mul,
          Set.indicator_apply]
        split_ifs <;> ring
      rw [hexpr_PW]
      refine (tendsto_tsum_of_dominated_convergence hB_sum (fun i ↦ ?_)
        (Eventually.of_forall fun k i ↦ ?_)).congr fun k ↦ (hexpr_k k).symm
      · by_cases hi : f i ∈ s
        · simpa [hi] using (hcoord i).mul_const (f i ^ y)
        · simp [hi]
      · by_cases hi : f i ∈ s
        · simp only [hi, ↓reduceIte]
          rw [Real.norm_of_nonneg
            (mul_nonneg (truncatedProbSeq_nonneg hf (hφ1 k) i) (pow_nonneg (hf.pos i).le y))]
          exact hB_le (φ k) (hφ1 k) i
        · simp [hi, hB_nn i]
    have htend_Iic := hset_tendsto measurableSet_Iic (s := Set.Iic (f y))
    have htend_Ioi := hset_tendsto measurableSet_Ioi (s := Set.Ioi (f y))
    have hev_eq :
        (fun k ↦ ∫ w in Set.Iic (f y), w ^ y ∂truncatedMomentMeasure f (φ k)) =ᶠ[atTop]
          (fun k ↦ ∫ w in Set.Ioi (f y), w ^ y ∂truncatedMomentMeasure f (φ k)) := by
      refine eventually_atTop.mpr ⟨y + 1, fun k hk ↦ ?_⟩
      have hyφ : y < φ k := lt_of_lt_of_le (by omega) (hk.trans (hφ_mono.id_le k))
      exact integral_truncatedMomentMeasure_Iic_eq_Ioi hf (hφ1 k) le_top hyφ
    exact ⟨hint, tendsto_nhds_unique (htend_Iic.congr' hev_eq) htend_Ioi⟩
  exact ⟨P_W, p, φ, hφ_mono, hφ1, hp_pos, hp_sum, hp_tsum_one, rfl, hprob, hcompl_zero, hatoms,
    hreal_singleton, hcoord_meas, htv_tendsto, htail_PW, fun y ↦ (hmom_all y).1,
    fun y ↦ (hmom_all y).2⟩

/-! ### Split-moment measure existence theorems and finite-cutoff counterexample -/

/-- For a strictly increasing positive sequence (`c₀ = ⊤`) whose moment-tail infima vanish for all
`y : ℕ`, there exists a discrete probability measure `P_W` supported on `supportSet f` (with every
point of `supportSet f` carrying nonzero mass) such that all polynomial moments are integrable and
`∫_{w ≤ f(y)} w^y dP_W = ∫_{w > f(y)} w^y dP_W` holds for every `y : ℕ`. -/
theorem exists_moment_measure_of_strictMono {f : ℕ → ℝ} (hf : IsIncreasingUpTo ⊤ f)
    (htail : ∀ y : ℕ, tailMomentInf ⊤ f y = 0) :
    ∃ P_W : Measure ℝ, IsProbabilityMeasure P_W ∧ P_W (supportSet f)ᶜ = 0 ∧
      {w : ℝ | P_W {w} ≠ 0} = supportSet f ∧
      (∀ y : ℕ, Integrable (fun w : ℝ ↦ w ^ y) P_W) ∧
      ∀ y : ℕ, ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W := by
  obtain ⟨P_W, _, _, _, _, _, _, _, _, hprob, hcompl, hatoms, _, _, _, _, hint, hmom⟩ :=
    exists_subseq_moment_measure hf htail
  exact ⟨P_W, hprob, hcompl, hatoms, hint, hmom⟩

private theorem supportSet_eq_truncatedSupportSet_of_coe {c : ℕ} {f : ℕ → ℝ}
    (hf : IsIncreasingUpTo (c : ℕ∞) f) :
    supportSet f = truncatedSupportSet f c := by
  refine Set.Subset.antisymm ?_ (truncatedSupportSet_subset_supportSet f c)
  rintro w ⟨i, hi1, rfl⟩
  by_cases hic : i ≤ c + 1
  · exact ⟨i, hi1, hic, rfl⟩
  · refine ⟨c + 1, by omega, le_rfl, ?_⟩
    simpa using hf.eq_of_ge rfl (by omega : c ≤ i - 1)

/-- General split-moment measure existence theorem for arbitrary `c₀ : ℕ∞`: under
`IsIncreasingUpTo c₀ f` and `∀ y, tailMomentInf c₀ f y = 0`, there exists a discrete probability
measure `P_W` supported on `supportSet f` (with exact atom set `supportSet f`) having integrable
polynomial moments of all orders, balancing lower and upper `y`-th partial moments for all
`(y : ℕ∞) < c₀`, and satisfying upper saturation (`∫_{w ≤ x} w^y dP_W < ∫_{w > x} w^y dP_W` for
`0 ≤ x < f y` and `∫_{w > f(y)} w^y dP_W = 0`) whenever `c₀ ≤ (y : ℕ∞)`. -/
theorem exists_moment_measure {c₀ : ℕ∞} {f : ℕ → ℝ} (hf : IsIncreasingUpTo c₀ f)
    (htail : ∀ y : ℕ, tailMomentInf c₀ f y = 0) :
    ∃ P_W : Measure ℝ, IsProbabilityMeasure P_W ∧ P_W (supportSet f)ᶜ = 0 ∧
      {w : ℝ | P_W {w} ≠ 0} = supportSet f ∧
      (∀ y : ℕ, Integrable (fun w : ℝ ↦ w ^ y) P_W) ∧
      (∀ y : ℕ, (y : ℕ∞) < c₀ →
        ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W) ∧
      (∀ y : ℕ, c₀ ≤ (y : ℕ∞) →
        (∀ x : ℝ, 0 ≤ x → x < f y →
          ∫ w in Set.Iic x, w ^ y ∂P_W < ∫ w in Set.Ioi x, w ^ y ∂P_W) ∧
        ∫ w in Set.Ioi (f y), w ^ y ∂P_W = 0) := by
  cases c₀ with
  | top =>
    obtain ⟨P_W, hprob, hcompl, hatoms, hint, hmom⟩ :=
      exists_moment_measure_of_strictMono hf htail
    exact ⟨P_W, hprob, hcompl, hatoms, hint, fun y _ ↦ hmom y,
      fun y hy ↦ absurd (top_le_iff.mp hy) (ENat.natCast_ne_top y)⟩
  | coe c =>
    have hsupp : supportSet f = truncatedSupportSet f c :=
      supportSet_eq_truncatedSupportSet_of_coe hf
    by_cases hc0 : c = 0
    · subst hc0
      have hsupp0 : supportSet f = {f 0} := by
        rw [hsupp]
        ext w
        simp only [mem_truncatedSupportSet_iff, Set.mem_singleton_iff]
        refine ⟨?_, fun hw ↦ ⟨1, le_rfl, le_rfl, hw⟩⟩
        rintro ⟨i, hi1, hi1', hw⟩
        have hi : i = 1 := by omega
        simpa [hi] using hw
      refine ⟨Measure.dirac (f 0), inferInstance, ?_, ?_,
        fun _ ↦ integrable_dirac (by simp), fun y hy ↦ absurd hy (not_lt_zero (a := (y : ℕ∞))),
        fun y _ ↦ ⟨fun x _ hxf ↦ ?_, ?_⟩⟩
      · rw [hsupp0, Measure.dirac_apply' _ (measurableSet_singleton (f 0)).compl]
        simp
      · rw [hsupp0]
        ext w
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Measure.dirac_apply' _ (measurableSet_singleton w)]
        by_cases hw : w = f 0 <;> simp [hw]
      · have hfy : f y = f 0 := hf.eq_of_ge rfl (Nat.zero_le y)
        rw [hfy] at hxf
        have hl : ∫ w in Set.Iic x, w ^ y ∂Measure.dirac (f 0) = 0 := by
          rw [← integral_indicator measurableSet_Iic, integral_dirac,
            Set.indicator_of_notMem (by simp [not_le_of_gt hxf])]
        have hr : ∫ w in Set.Ioi x, w ^ y ∂Measure.dirac (f 0) = f 0 ^ y := by
          rw [← integral_indicator measurableSet_Ioi, integral_dirac,
            Set.indicator_of_mem (Set.mem_Ioi.mpr hxf)]
        rw [hl, hr]
        exact pow_pos (hf.pos 0) y
      · have hfy : f y = f 0 := hf.eq_of_ge rfl (Nat.zero_le y)
        rw [← integral_indicator measurableSet_Ioi, integral_dirac, hfy,
          Set.indicator_of_notMem (by simp)]
    · have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hc0
      refine ⟨truncatedMomentMeasure f c,
        isProbabilityMeasure_truncatedMomentMeasure hf hc1 le_rfl,
        by rw [hsupp]; exact truncatedMomentMeasure_compl_eq_zero,
        by rw [hsupp]; exact setOf_truncatedMomentMeasure_singleton_ne_zero hf hc1 le_rfl,
        fun y ↦ ?_, fun y hy ↦ integral_truncatedMomentMeasure_Iic_eq_Ioi hf hc1 le_rfl
          (Nat.cast_lt.mp hy),
        fun y hy ↦ ⟨fun x hx0 hxf ↦ ?_,
          integral_truncatedMomentMeasure_Ioi_eq_zero_of_ge hf (Nat.cast_le.mp hy)⟩⟩
      · rw [truncatedMomentMeasure_def]
        exact integrable_finsetSum_measure.mpr fun i _ ↦
          (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      · have hcy : c ≤ y := Nat.cast_le.mp hy
        have hxfc : x < f c := hxf.trans_eq (hf.eq_of_ge rfl hcy)
        exact integral_truncatedMomentMeasure_Iic_lt_Ioi_of_ge hf hc1 le_rfl hcy hx0 hxfc

/-- Counterexample for finite cutoff `c₀ = 1`: the sequence `f(0) = 1`, `f(y) = 2` for `y ≥ 1`
satisfies `IsIncreasingUpTo 1 f` and `∀ y, tailMomentInf 1 f y = 0`, yet no probability measure
supported on `supportSet f` can satisfy exact split-moment equality
`∫_{w ≤ f(y)} w^y dP_W = ∫_{w > f(y)} w^y dP_W` for every `y : ℕ`. -/
theorem not_exists_moment_measure_all_nat_of_finite :
    let f : ℕ → ℝ := fun y ↦ if y = 0 then 1 else 2
    IsIncreasingUpTo 1 f ∧ (∀ y : ℕ, tailMomentInf 1 f y = 0) ∧
      ¬ ∃ P_W : Measure ℝ, IsProbabilityMeasure P_W ∧ P_W (supportSet f)ᶜ = 0 ∧
        ∀ y : ℕ, ∫ w in Set.Iic (f y), w ^ y ∂P_W = ∫ w in Set.Ioi (f y), w ^ y ∂P_W := by
  intro f
  have hf : IsIncreasingUpTo 1 f := by
    rw [isIncreasingUpTo_iff]
    refine ⟨fun y ↦ by dsimp [f]; split_ifs <;> norm_num, fun i hi1 hic ↦ ?_, fun c hc i _ ↦ ?_⟩
    · have hi_le : i ≤ 1 := Nat.cast_le.mp (by simpa using hic : (i : ℕ∞) ≤ ((1 : ℕ) : ℕ∞))
      obtain rfl : i = 1 := by omega
      dsimp [f]; norm_num
    · have hc1 : c = 1 := Nat.cast_inj.mp (by simpa using hc.symm : (c : ℕ∞) = ((1 : ℕ) : ℕ∞))
      subst hc1
      dsimp [f]
  refine ⟨hf, tailMomentInf_of_coe 1 f, ?_⟩
  rintro ⟨P_W, hprob, hsupp, hmom⟩
  have hsub : supportSet f ⊆ Set.Icc (1 : ℝ) 2 := by
    rintro w ⟨i, _, rfl⟩
    dsimp [f]
    split_ifs <;> norm_num
  have hcompl_Icc : P_W (Set.Icc (1 : ℝ) 2)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) hsupp
  have hIoi_zero : P_W (Set.Ioi (f 1)) = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) hcompl_Icc
    simp only [Set.mem_Ioi, f, one_ne_zero, ↓reduceIte] at hw
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    exact Or.inr hw
  have hrhs : ∫ w in Set.Ioi (f 1), w ^ 1 ∂P_W = 0 := by
    rw [Measure.restrict_eq_zero.mpr hIoi_zero, integral_zero_measure]
  have hrestrict_eq : P_W.restrict (Set.Iic (f 1)) = P_W.restrict (Set.Icc (1 : ℝ) 2) := by
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.mpr ?_)
    refine ae_iff.mpr (measure_mono_null (fun w hw ↦ ?_) hcompl_Icc)
    intro hw_mem
    exact hw ⟨fun _ ↦ hw_mem, fun h ↦ by simp [f, h.2]⟩
  have hIcc_one : P_W.real (Set.Icc (1 : ℝ) 2) = 1 := by
    have huniv : P_W (Set.Icc (1 : ℝ) 2) + P_W (Set.Icc (1 : ℝ) 2)ᶜ = P_W Set.univ :=
      measure_add_measure_compl measurableSet_Icc
    rw [hcompl_Icc, add_zero, measure_univ] at huniv
    simp [measureReal_def, huniv]
  have hlhs : 1 ≤ ∫ w in Set.Iic (f 1), w ^ 1 ∂P_W := by
    rw [hrestrict_eq]
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 1 2) P_W :=
      continuous_const.integrableOn_Icc
    have hintw : IntegrableOn (fun w : ℝ ↦ w ^ 1) (Set.Icc 1 2) P_W :=
      (continuous_pow 1).integrableOn_Icc
    have hmono := setIntegral_mono_on hint1 hintw measurableSet_Icc fun w hw ↦ by
      simpa using hw.1
    simpa [setIntegral_const, hIcc_one] using hmono
  linarith [hmom 1]

end Papers.arxiv_2505_21102
