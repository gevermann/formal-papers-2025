module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, Pauliina Ilmonen, Lauri
   Viitasaari, "Characterization of continuous stationary fields as generalized
   Ornstein-Uhlenbeck fields via multi-parameter Langevin equation and multiple
   Riemann-Stieltjes integration", arXiv:2511.11110, https://arxiv.org/abs/2511.11110. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11110.StationaryFields

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `N = 2` Spike-Field Construction for `𝓖_{Θ,0}` Continuity Counterexamples

This module constructs the explicit two-parameter probability space
`(SpikeOmega, spikeProbMeasure)`, the compactly supported `C¹` bump kernel `spikeBump`, the
heavy-tailed non-negative density `spikeDensity`, and the `C¹`-path stationary-increment driving
field `spikeNoise : (Fin 2 → ℝ) → SpikeOmega → ℝ` for `Θ = (1, 1)` under standard Lean axioms.
It also establishes the exact integration-by-parts formula `expRSApprox_spikeNoise_eq` expressing
`expRSApprox (fun _ ↦ 1) spikeNoise s t ω` in terms of integrals of `spikeDensity`.

## Main definitions

* `Papers.arxiv_2511_11110.SpikeOmega₀`, `Papers.arxiv_2511_11110.SpikeOmega₁`,
  `Papers.arxiv_2511_11110.SpikeOmega`, and `Papers.arxiv_2511_11110.spikeProbMeasure`:
  the product probability space `(𝕋²) × ((ℤ × ℤ) → ℝ × ℝ)` with Haar torus measure and i.i.d.
  uniform `[0, 1)²` lattice coordinates.
* `Papers.arxiv_2511_11110.spikeBump` and `Papers.arxiv_2511_11110.spikeDensity`: the
  compactly supported `C¹` bump kernel and locally single-term spike density `H(ω, u₁, u₂)`.
* `Papers.arxiv_2511_11110.spikeNoise`: the `C¹`-path two-parameter stationary-increment
  driving field vanishing along `coordSum t = 0`.

## Main results

* `Papers.arxiv_2511_11110.spikeNoise_contDiff`: every sample path of `spikeNoise` is `C¹` on
  `ℝ²`.
* `Papers.arxiv_2511_11110.spikeNoise_hasAEContinuousPaths` and
  `Papers.arxiv_2511_11110.spikeNoise_hasStationaryIncrements`: measurability, path continuity,
  and stationarity of rectangular increments of `spikeNoise`.
* `Papers.arxiv_2511_11110.expRSApprox_spikeNoise_eq`: explicit boundary-and-bulk expression
  for `expRSApprox (fun _ ↦ 1) spikeNoise s t ω`.
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Papers.arxiv_2511_11110

section GThetaContinuityField

local instance instFactOnePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem continuous_finset_sum_err {ι X : Type*} [TopologicalSpace X] (I : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ I, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a I ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a I, f i x) = fun x ↦ f a x + ∑ i ∈ I, f i x from
        funext fun _ ↦ Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum_err {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ I, f i x) volume a b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert c I hc ih =>
      rw [show (fun x ↦ ∑ i ∈ insert c I, f i x) = fun x ↦ f c x + ∑ i ∈ I, f i x from
        funext fun _ ↦ Finset.sum_insert hc]
      exact (hf c (Finset.mem_insert_self c I)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegral_finset_sum_err {ι : Type*} (I : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ I, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ I, f i x = ∑ i ∈ I, ∫ x in a..b, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert c I hc ih =>
      rw [show (fun x ↦ ∑ i ∈ insert c I, f i x) = fun x ↦ f c x + ∑ i ∈ I, f i x from
        funext fun _ ↦ Finset.sum_insert hc, Finset.sum_insert hc,
        intervalIntegral.integral_add (hf c (Finset.mem_insert_self c I))
          (intervalIntegrable_finset_sum_err I fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Probability space `(SpikeOmega, spikeProbMeasure)` -/

/-- Torus factor `AddCircle 1 × AddCircle 1` encoding the uniform random phase `(α₁, α₂)`. -/
abbrev SpikeOmega₀ : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Lattice factor `(ℤ × ℤ) → (ℝ × ℝ)` carrying i.i.d. uniform pairs `(v_{j,k}, w_{j,k})`. -/
abbrev SpikeOmega₁ : Type := (ℤ × ℤ) → (ℝ × ℝ)

/-- Underlying probability sample space `SpikeOmega₀ × SpikeOmega₁` for the `N = 2` counterexample.
-/
abbrev SpikeOmega : Type := SpikeOmega₀ × SpikeOmega₁

/-- Uniform probability measure on `[0, 1) × [0, 1)` for each lattice coordinate `(v, w)`. -/
noncomputable def spikeCoordPairMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1))

/-- Definitional unfolding lemma for `spikeCoordPairMeasure`. -/
theorem spikeCoordPairMeasure_def :
    spikeCoordPairMeasure =
      (volume.restrict (Set.Ico (0 : ℝ) 1)).prod (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  dsimp only [spikeCoordPairMeasure]

private instance instIsProbabilityMeasure_IcoZeroOne :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩

/-- `spikeCoordPairMeasure` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasure_spikeCoordPairMeasure :
    IsProbabilityMeasure spikeCoordPairMeasure := by
  dsimp [spikeCoordPairMeasure]; infer_instance

/-- Haar product probability measure on the phase torus `SpikeOmega₀`. -/
noncomputable def spikeMeasure₀ : Measure SpikeOmega₀ :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle

/-- Infinite product probability measure on the lattice space `SpikeOmega₁`. -/
noncomputable def spikeMeasure₁ : Measure SpikeOmega₁ :=
  Measure.infinitePi (fun _ : ℤ × ℤ ↦ spikeCoordPairMeasure)

/-- `spikeMeasure₀` is a probability measure on `SpikeOmega₀`. -/
instance instIsProbabilityMeasure_spikeMeasure₀ :
    IsProbabilityMeasure spikeMeasure₀ := by dsimp [spikeMeasure₀]; infer_instance

/-- `spikeMeasure₁` is a probability measure on `SpikeOmega₁`. -/
instance instIsProbabilityMeasure_spikeMeasure₁ :
    IsProbabilityMeasure spikeMeasure₁ := by dsimp [spikeMeasure₁]; infer_instance

/-- Each coordinate marginal of `spikeMeasure₁` equals `spikeCoordPairMeasure`. -/
theorem spikeMeasure₁_map_eval (p : ℤ × ℤ) :
    spikeMeasure₁.map (fun ω₁ : SpikeOmega₁ ↦ ω₁ p) = spikeCoordPairMeasure := by
  dsimp only [spikeMeasure₁]
  exact Measure.infinitePi_map_eval _ p

/-- Finite cylinder probability formula for `spikeMeasure₁`. -/
theorem spikeMeasure₁_pi {s : Finset (ℤ × ℤ)} {t : (ℤ × ℤ) → Set (ℝ × ℝ)}
    (ht : ∀ p ∈ s, MeasurableSet (t p)) :
    spikeMeasure₁ ((s : Set (ℤ × ℤ)).pi t) = ∏ p ∈ s, spikeCoordPairMeasure (t p) := by
  dsimp only [spikeMeasure₁]
  exact Measure.infinitePi_pi _ ht

/-- Canonical product probability measure `P₀ ⊗ P₁` on `SpikeOmega`. -/
noncomputable def spikeProbMeasure : Measure SpikeOmega := spikeMeasure₀.prod spikeMeasure₁

/-- Definitional unfolding lemma for `spikeProbMeasure`. -/
theorem spikeProbMeasure_def : spikeProbMeasure = spikeMeasure₀.prod spikeMeasure₁ := by
  dsimp only [spikeProbMeasure]

/-- `spikeProbMeasure` is a probability measure on `SpikeOmega`. -/
instance instIsProbabilityMeasure_spikeProbMeasure : IsProbabilityMeasure spikeProbMeasure := by
  dsimp [spikeProbMeasure]; infer_instance

/-! ### Compactly supported `C¹` bump kernel `spikeBump` and density `spikeDensity` -/

/-- Compactly supported `C¹` bump kernel `(1 - 16 x²)²` on `|x| ≤ 1 / 4`, vanishing outside. -/
noncomputable def spikeBump (x : ℝ) : ℝ := if |x| ≤ 1 / 4 then (1 - 16 * x ^ 2) ^ 2 else 0

private noncomputable def φ' (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 4 then -64 * x * (1 - 16 * x ^ 2) else 0

private theorem abs_le_quarter_iff (x : ℝ) : |x| ≤ 1 / 4 ↔ 0 ≤ 1 - 16 * x ^ 2 := by
  have h1 : |x| ≤ 1 / 4 ↔ x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs x]
    exact ⟨fun h ↦ sq_le_sq' (by linarith [abs_nonneg x]) h,
      fun h ↦ (abs_le_of_sq_le_sq' h (by norm_num)).2⟩
  rw [h1]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem spikeBump_eq_max (x : ℝ) : spikeBump x = (max 0 (1 - 16 * x ^ 2)) ^ 2 := by
  dsimp only [spikeBump]; split_ifs with h
  · rw [max_eq_right ((abs_le_quarter_iff x).mp h)]
  · rw [max_eq_left (not_le.mp (mt (abs_le_quarter_iff x).mpr h)).le]; norm_num

private theorem φ'_eq_max (x : ℝ) : φ' x = -64 * x * max 0 (1 - 16 * x ^ 2) := by
  dsimp only [φ']; split_ifs with h
  · rw [max_eq_right ((abs_le_quarter_iff x).mp h)]
  · rw [max_eq_left (not_le.mp (mt (abs_le_quarter_iff x).mpr h)).le]; ring

/-- `spikeBump` is continuous on `ℝ`. -/
theorem continuous_spikeBump : Continuous spikeBump := by
  rw [show spikeBump = fun x ↦ (max 0 (1 - 16 * x ^ 2)) ^ 2 from funext spikeBump_eq_max]
  fun_prop

private theorem continuous_φ' : Continuous φ' := by
  rw [show φ' = fun x ↦ -64 * x * max 0 (1 - 16 * x ^ 2) from funext φ'_eq_max]; fun_prop

/-- `spikeBump` is everywhere non-negative. -/
theorem spikeBump_nonneg (x : ℝ) : 0 ≤ spikeBump x := by rw [spikeBump_eq_max]; positivity

/-- `spikeBump` is everywhere bounded above by `1`. -/
theorem spikeBump_le_one (x : ℝ) : spikeBump x ≤ 1 := by
  rw [spikeBump_eq_max]
  have hm : 0 ≤ max 0 (1 - 16 * x ^ 2) := le_max_left _ _
  have hm1 : max 0 (1 - 16 * x ^ 2) ≤ 1 := max_le (by norm_num) (by linarith [sq_nonneg x])
  nlinarith

/-- `spikeBump` vanishes outside `(-1 / 4, 1 / 4)`. -/
theorem spikeBump_eq_zero_of_le {x : ℝ} (hx : 1 / 4 ≤ |x|) : spikeBump x = 0 := by
  rw [spikeBump_eq_max]
  have hx2 : (1 / 16 : ℝ) ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (by norm_num) hx; rw [← sq_abs x]; nlinarith
  rw [max_eq_left (by linarith)]; norm_num

private theorem φ'_eq_zero_of_le {x : ℝ} (hx : 1 / 4 ≤ |x|) : φ' x = 0 := by
  rw [φ'_eq_max]
  have hx2 : (1 / 16 : ℝ) ≤ x ^ 2 := by
    have h := mul_self_le_mul_self (by norm_num) hx; rw [← sq_abs x]; nlinarith
  rw [max_eq_left (by linarith)]; ring

/-- Lower bound `9 / 16 ≤ spikeBump x` on `|x| ≤ 1 / 8`. -/
theorem spikeBump_ge_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 8) : (9 / 16 : ℝ) ≤ spikeBump x := by
  have hx14 : |x| ≤ 1 / 4 := hx.trans (by norm_num)
  have hx2 : x ^ 2 ≤ 1 / 64 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx; rw [← sq_abs x]; nlinarith
  dsimp only [spikeBump]; rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hx14)]
  have h1 : (3 / 4 : ℝ) ≤ 1 - 16 * x ^ 2 := by linarith
  nlinarith

private theorem hasDerivAt_spikeBump (x : ℝ) : HasDerivAt spikeBump (φ' x) x := by
  rcases lt_trichotomy |x| (1 / 4) with hlt | heq | hgt
  · have hopen : IsOpen {y : ℝ | |y| < 1 / 4} := isOpen_lt continuous_abs continuous_const
    have hev : spikeBump =ᶠ[nhds x] fun y : ℝ ↦ (1 - 16 * y ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      dsimp only [spikeBump]; exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hy.le)
    have hbase : HasDerivAt (fun y : ℝ ↦ 1 - 16 * y ^ 2) (-32 * x) x :=
      (((hasDerivAt_id x).pow 2).const_mul 16 |>.const_sub 1).congr_deriv (by simp; ring)
    have hd : HasDerivAt (fun y : ℝ ↦ (1 - 16 * y ^ 2) ^ 2)
        (-64 * x * (1 - 16 * x ^ 2)) x :=
      (hbase.pow 2).congr_deriv (by ring)
    have hφ' : φ' x = -64 * x * (1 - 16 * x ^ 2) := by
      dsimp only [φ']; exact ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hlt.le)
    rw [hφ']; exact hd.congr_of_eventuallyEq hev
  · rw [φ'_eq_zero_of_le heq.ge, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds x (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (by positivity : 0 < c / 256))] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hy1 : |y - x| < 1 / 2 := hy.trans_le (min_le_left _ _)
    have hyc : |y - x| < c / 256 := hy.trans_le (min_le_right _ _)
    have hxy_abs : |y + x| ≤ 1 := by
      have h1 : |y| ≤ |y - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (y - x) x
      linarith [abs_add_le y x, heq]
    have hbd : |spikeBump y| ≤ 256 * |y - x| ^ 2 := by
      by_cases hy14 : |y| ≤ 1 / 4
      · dsimp only [spikeBump]; rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hy14), abs_pow]
        have hx2 : x ^ 2 = 1 / 16 := by rw [← sq_abs x, heq]; norm_num
        have hdiff : 1 - 16 * y ^ 2 = 16 * (x - y) * (x + y) := by linarith
        have habs : |1 - 16 * y ^ 2| ≤ 16 * |y - x| := by
          rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16), abs_sub_comm,
            add_comm x y]
          nlinarith [abs_nonneg (y - x)]
        nlinarith [abs_nonneg (1 - 16 * y ^ 2)]
      · rw [spikeBump_eq_zero_of_le (not_le.mp hy14).le, abs_zero]; positivity
    rw [spikeBump_eq_zero_of_le heq.ge, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs]
    nlinarith [abs_nonneg (y - x)]
  · have hev : spikeBump =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
      exact spikeBump_eq_zero_of_le hy.le
    rw [φ'_eq_zero_of_le hgt.le]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private theorem contDiff_spikeBump : ContDiff ℝ 1 spikeBump :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_spikeBump x).differentiableAt, by
    rw [show deriv spikeBump = φ' from funext fun x ↦ (hasDerivAt_spikeBump x).deriv]
    exact continuous_φ'⟩

/-- First random phase coordinate `α₁ ∈ [0, 1)` on `SpikeOmega`. -/
noncomputable def spikeAlpha₁ (ω : SpikeOmega) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 ω.1.1 : ℝ)

/-- Second random phase coordinate `α₂ ∈ [0, 1)` on `SpikeOmega`. -/
noncomputable def spikeAlpha₂ (ω : SpikeOmega) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 ω.1.2 : ℝ)

/-- `spikeAlpha₁ ω` lies in `[0, 1)`. -/
theorem spikeAlpha₁_mem_Ico (ω : SpikeOmega) : 0 ≤ spikeAlpha₁ ω ∧ spikeAlpha₁ ω < 1 := by
  simpa [spikeAlpha₁] using (AddCircle.equivIco (1 : ℝ) 0 ω.1.1).2

/-- `spikeAlpha₂ ω` lies in `[0, 1)`. -/
theorem spikeAlpha₂_mem_Ico (ω : SpikeOmega) : 0 ≤ spikeAlpha₂ ω ∧ spikeAlpha₂ ω < 1 := by
  simpa [spikeAlpha₂] using (AddCircle.equivIco (1 : ℝ) 0 ω.1.2).2

/-- Definitional unfolding lemma for `spikeAlpha₂`. -/
theorem spikeAlpha₂_def (ω : SpikeOmega) :
    spikeAlpha₂ ω = (AddCircle.equivIco (1 : ℝ) 0 ω.1.2 : ℝ) := by
  dsimp only [spikeAlpha₂]

private theorem measurable_spikeAlpha₁ : Measurable spikeAlpha₁ :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable).comp
    (measurable_fst.comp measurable_fst)

private theorem measurable_spikeAlpha₂ : Measurable spikeAlpha₂ :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable).comp
    (measurable_snd.comp measurable_fst)

/-- Clamped first lattice coordinate `v_{j,k} ∈ [0, 1]`. -/
def spikeVCoord (ω : SpikeOmega) (j k : ℤ) : ℝ := max 0 (min 1 (ω.2 (j, k)).1)

/-- Second lattice coordinate `w_{j,k}`. -/
def spikeWCoord (ω : SpikeOmega) (j k : ℤ) : ℝ := (ω.2 (j, k)).2

/-- Definitional unfolding lemma for `spikeVCoord`. -/
theorem spikeVCoord_def (ω : SpikeOmega) (j k : ℤ) :
    spikeVCoord ω j k = max 0 (min 1 (ω.2 (j, k)).1) := by
  dsimp only [spikeVCoord]

/-- Definitional unfolding lemma for `spikeWCoord`. -/
theorem spikeWCoord_def (ω : SpikeOmega) (j k : ℤ) :
    spikeWCoord ω j k = (ω.2 (j, k)).2 := by
  dsimp only [spikeWCoord]

/-- `spikeVCoord ω j k` lies in `[0, 1]`. -/
theorem spikeVCoord_mem_Icc (ω : SpikeOmega) (j k : ℤ) :
    0 ≤ spikeVCoord ω j k ∧ spikeVCoord ω j k ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem measurable_spikeVCoord (j k : ℤ) : Measurable (fun ω ↦ spikeVCoord ω j k) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
    (measurable_fst.comp ((measurable_pi_apply (j, k)).comp measurable_snd))

/-- `ω ↦ spikeWCoord ω j k` is measurable on `SpikeOmega`. -/
theorem measurable_spikeWCoord (j k : ℤ) : Measurable (fun ω ↦ spikeWCoord ω j k) :=
  measurable_snd.comp ((measurable_pi_apply (j, k)).comp measurable_snd)

/-- Heavy-tailed spike amplitude function `max 1 (exp w⁻¹)` for `w ∈ (0, 1)` and `1` elsewhere. -/
noncomputable def spikeScaleVal (w : ℝ) : ℝ :=
  if 0 < w ∧ w < 1 then max 1 (Real.exp w⁻¹) else 1

/-- `spikeScaleVal w` is always at least `1`. -/
theorem one_le_spikeScaleVal (w : ℝ) : 1 ≤ spikeScaleVal w := by
  dsimp only [spikeScaleVal]; split_ifs; exacts [le_max_left _ _, le_rfl]

/-- `spikeScaleVal` is measurable on `ℝ`. -/
theorem measurable_spikeScaleVal : Measurable spikeScaleVal :=
  Measurable.ite measurableSet_Ioo (measurable_const.max (Real.measurable_exp.comp measurable_inv))
    measurable_const

/-- Spike amplitude `M_{j,k}(ω) = spikeScaleVal (w_{j,k}(ω))`. -/
noncomputable def spikeScale (ω : SpikeOmega) (j k : ℤ) : ℝ :=
  spikeScaleVal (spikeWCoord ω j k)

/-- Definitional unfolding lemma for `spikeScale`. -/
theorem spikeScale_def (ω : SpikeOmega) (j k : ℤ) :
    spikeScale ω j k = spikeScaleVal (spikeWCoord ω j k) := by
  dsimp only [spikeScale]

/-- `spikeScale ω j k` is always at least `1`. -/
theorem one_le_spikeScale (ω : SpikeOmega) (j k : ℤ) : 1 ≤ spikeScale ω j k :=
  one_le_spikeScaleVal _

/-- Lower bound `exp (2 n) ≤ spikeScale ω j k` when `0 < spikeWCoord ω j k ≤ 1 / (2 n)`. -/
theorem exp_le_spikeScale {ω : SpikeOmega} {j k : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < spikeWCoord ω j k) (hle : spikeWCoord ω j k ≤ 1 / (2 * (n : ℝ))) :
    Real.exp (2 * (n : ℝ)) ≤ spikeScale ω j k := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hlt1 : spikeWCoord ω j k < 1 :=
    hle.trans_lt (by rw [one_div_lt (by positivity) zero_lt_one]; linarith)
  have hinv : 2 * (n : ℝ) ≤ (spikeWCoord ω j k)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hpos]; simpa [one_div] using hle
  dsimp only [spikeScale, spikeScaleVal]
  rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' ⟨hpos, hlt1⟩)]
  exact (Real.exp_le_exp.mpr hinv).trans (le_max_right _ _)

private theorem measurable_spikeScale (j k : ℤ) : Measurable (fun ω ↦ spikeScale ω j k) :=
  measurable_spikeScaleVal.comp (measurable_spikeWCoord j k)

/-- First-coordinate factor `M_{j,k} * spikeBump (u₁ - (j + α₁))` of the `(j, k)` bump. -/
noncomputable def spikeBumpFactor₁ (ω : SpikeOmega) (j k : ℤ) (u₁ : ℝ) : ℝ :=
  spikeScale ω j k * spikeBump (u₁ - (j + spikeAlpha₁ ω))

/-- Second-coordinate factor `spikeBump (M_{j,k}³ * (u₂ - (k + α₂ + v_{j,k} / 4)))`. -/
noncomputable def spikeBumpFactor₂ (ω : SpikeOmega) (j k : ℤ) (u₂ : ℝ) : ℝ :=
  spikeBump (spikeScale ω j k ^ 3 * (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4)))

/-- Explicit application formula for `spikeBumpFactor₂`. -/
theorem spikeBumpFactor₂_apply (ω : SpikeOmega) (j k : ℤ) (u₂ : ℝ) :
    spikeBumpFactor₂ ω j k u₂ =
      spikeBump (spikeScale ω j k ^ 3 *
        (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4))) := by
  dsimp only [spikeBumpFactor₂]

private noncomputable def bumpFactor₂' (ω : SpikeOmega) (j k : ℤ) (u₂ : ℝ) : ℝ :=
  spikeScale ω j k ^ 3 *
    φ' (spikeScale ω j k ^ 3 * (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4)))

/-- Two-dimensional product bump kernel `spikeBumpFactor₁ ω j k u₁ * spikeBumpFactor₂ ω j k u₂`. -/
noncomputable def spikeBumpProd (ω : SpikeOmega) (j k : ℤ) (u₁ u₂ : ℝ) : ℝ :=
  spikeBumpFactor₁ ω j k u₁ * spikeBumpFactor₂ ω j k u₂

/-- Expanded product formula for `spikeBumpProd`. -/
theorem spikeBumpProd_eq (ω : SpikeOmega) (j k : ℤ) (u₁ u₂ : ℝ) :
    spikeBumpProd ω j k u₁ u₂ =
      spikeScale ω j k * spikeBump (u₁ - (j + spikeAlpha₁ ω)) * spikeBumpFactor₂ ω j k u₂ := by
  dsimp only [spikeBumpProd, spikeBumpFactor₁]

private noncomputable def bumpDeriv₂ (ω : SpikeOmega) (j k : ℤ) (u₁ u₂ : ℝ) : ℝ :=
  spikeBumpFactor₁ ω j k u₁ * bumpFactor₂' ω j k u₂

private theorem spikeBumpProd_nonneg (ω : SpikeOmega) (j k : ℤ) (u₁ u₂ : ℝ) :
    0 ≤ spikeBumpProd ω j k u₁ u₂ :=
  mul_nonneg (mul_nonneg (by linarith [one_le_spikeScale ω j k]) (spikeBump_nonneg _))
    (spikeBump_nonneg _)

private theorem contDiff_spikeBumpFactor₁ (ω : SpikeOmega) (j k : ℤ) :
    ContDiff ℝ 1 (spikeBumpFactor₁ ω j k) :=
  contDiff_const.mul (contDiff_spikeBump.comp (contDiff_id.sub contDiff_const))

private theorem contDiff_spikeBumpFactor₂ (ω : SpikeOmega) (j k : ℤ) :
    ContDiff ℝ 1 (spikeBumpFactor₂ ω j k) :=
  contDiff_spikeBump.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem hasDerivAt_spikeBumpFactor₂ (ω : SpikeOmega) (j k : ℤ) (u₂ : ℝ) :
    HasDerivAt (spikeBumpFactor₂ ω j k) (bumpFactor₂' ω j k u₂) u₂ := by
  have hin : HasDerivAt
      (fun x : ℝ ↦ spikeScale ω j k ^ 3 * (x - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4)))
      (spikeScale ω j k ^ 3) u₂ := by
    simpa using ((hasDerivAt_id u₂).sub_const _).const_mul (spikeScale ω j k ^ 3)
  exact ((hasDerivAt_spikeBump _).comp u₂ hin).congr_deriv
    (by dsimp only [bumpFactor₂']; ring)

/-- Unique potentially active first lattice index `j` at coordinate `u₁`. -/
noncomputable def spikeActiveJ (ω₀ : SpikeOmega₀) (u₁ : ℝ) : ℤ :=
  ⌊u₁ - (AddCircle.equivIco (1 : ℝ) 0 ω₀.1 : ℝ) + 1 / 2⌋

/-- Unique potentially active second lattice index `k` at coordinate `u₂`. -/
noncomputable def spikeActiveK (ω₀ : SpikeOmega₀) (u₂ : ℝ) : ℤ :=
  ⌊u₂ - (AddCircle.equivIco (1 : ℝ) 0 ω₀.2 : ℝ) + 1 / 4⌋

/-- Definitional unfolding lemma for `spikeActiveJ`. -/
theorem spikeActiveJ_def (ω₀ : SpikeOmega₀) (u₁ : ℝ) :
    spikeActiveJ ω₀ u₁ = ⌊u₁ - (AddCircle.equivIco (1 : ℝ) 0 ω₀.1 : ℝ) + 1 / 2⌋ := by
  dsimp only [spikeActiveJ]

/-- Definitional unfolding lemma for `spikeActiveK`. -/
theorem spikeActiveK_def (ω₀ : SpikeOmega₀) (u₂ : ℝ) :
    spikeActiveK ω₀ u₂ = ⌊u₂ - (AddCircle.equivIco (1 : ℝ) 0 ω₀.2 : ℝ) + 1 / 4⌋ := by
  dsimp only [spikeActiveK]

private theorem spikeBumpFactor₁_eq_zero_of_ne {ω : SpikeOmega} {j k : ℤ} {u₁ : ℝ}
    (hj : j ≠ spikeActiveJ ω.1 u₁) : spikeBumpFactor₁ ω j k u₁ = 0 := by
  by_cases h : 1 / 4 ≤ |u₁ - (j + spikeAlpha₁ ω)|
  · simp [spikeBumpFactor₁, spikeBump_eq_zero_of_le h]
  · exfalso
    have hab := abs_lt.mp (not_le.mp h)
    exact hj (Int.floor_eq_iff.mpr
      (by dsimp only [spikeAlpha₁] at hab; constructor <;> linarith)).symm

private theorem spikeActiveK_eq_of_scaled_lt {ω : SpikeOmega} {j k : ℤ} {u₂ : ℝ}
    (hlt : |spikeScale ω j k ^ 3 * (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4))| < 1 / 4) :
    spikeActiveK ω.1 u₂ = k := by
  have hm_pos : 0 < spikeScale ω j k ^ 3 := pow_pos (by linarith [one_le_spikeScale ω j k]) 3
  have hm1 : 1 ≤ spikeScale ω j k ^ 3 := one_le_pow₀ (one_le_spikeScale ω j k)
  rw [abs_mul, abs_of_pos hm_pos] at hlt
  have hab1 : |u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4)| ≤ 1 / 4 := by
    nlinarith [abs_nonneg (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4))]
  have hab := abs_le.mp hab1
  have hv := spikeVCoord_mem_Icc ω j k
  exact Int.floor_eq_iff.mpr
    (by dsimp only [spikeAlpha₂] at hab; constructor <;> linarith [hv.1, hv.2])

private theorem spikeBumpFactor₂_eq_zero_of_ne {ω : SpikeOmega} {j k : ℤ} {u₂ : ℝ}
    (hk : k ≠ spikeActiveK ω.1 u₂) : spikeBumpFactor₂ ω j k u₂ = 0 := by
  by_cases h : 1 / 4 ≤ |spikeScale ω j k ^ 3 * (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4))|
  · simp [spikeBumpFactor₂, spikeBump_eq_zero_of_le h]
  · exact absurd (spikeActiveK_eq_of_scaled_lt (not_le.mp h)).symm hk

private theorem bumpFactor₂'_eq_zero_of_ne {ω : SpikeOmega} {j k : ℤ} {u₂ : ℝ}
    (hk : k ≠ spikeActiveK ω.1 u₂) : bumpFactor₂' ω j k u₂ = 0 := by
  by_cases h : 1 / 4 ≤ |spikeScale ω j k ^ 3 * (u₂ - (k + spikeAlpha₂ ω + spikeVCoord ω j k / 4))|
  · simp [bumpFactor₂', φ'_eq_zero_of_le h]
  · exact absurd (spikeActiveK_eq_of_scaled_lt (not_le.mp h)).symm hk

private noncomputable def boxPairs (R : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(⌈R⌉ + 2)) (⌈R⌉ + 2) ×ˢ Finset.Icc (-(⌈R⌉ + 2)) (⌈R⌉ + 2)

private theorem floor_sub_mem_box {u R α c : ℝ} (hu : |u| ≤ R) (hα : 0 ≤ α ∧ α < 1)
    (hc : |c| ≤ 1) : ⌊u - α + c⌋ ∈ Finset.Icc (-(⌈R⌉ + 2)) (⌈R⌉ + 2) := by
  have hu' := abs_le.mp hu; have hc' := abs_le.mp hc; have hceil : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  rw [Finset.mem_Icc]
  refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
  rw [← Int.lt_add_one_iff]; exact Int.floor_lt.mpr (by push_cast; linarith)

private theorem spikeBumpProd_eq_zero_of_notMem_box {ω : SpikeOmega} {R u₁ u₂ : ℝ} (h₁ : |u₁| ≤ R)
    (h₂ : |u₂| ≤ R) {p : ℤ × ℤ} (hp : p ∉ boxPairs R) :
    spikeBumpProd ω p.1 p.2 u₁ u₂ = 0 := by
  by_cases hj : p.1 = spikeActiveJ ω.1 u₁
  · by_cases hk : p.2 = spikeActiveK ω.1 u₂
    · exfalso; apply hp; rw [boxPairs, Finset.mem_product]
      exact ⟨hj ▸ floor_sub_mem_box h₁ (spikeAlpha₁_mem_Ico ω) (by norm_num),
        hk ▸ floor_sub_mem_box h₂ (spikeAlpha₂_mem_Ico ω) (by norm_num)⟩
    · simp [spikeBumpProd, spikeBumpFactor₂_eq_zero_of_ne hk]
  · simp [spikeBumpProd, spikeBumpFactor₁_eq_zero_of_ne hj]

private theorem bumpDeriv₂_eq_zero_of_notMem_box {ω : SpikeOmega} {R u₁ u₂ : ℝ} (h₁ : |u₁| ≤ R)
    (h₂ : |u₂| ≤ R) {p : ℤ × ℤ} (hp : p ∉ boxPairs R) : bumpDeriv₂ ω p.1 p.2 u₁ u₂ = 0 := by
  by_cases hj : p.1 = spikeActiveJ ω.1 u₁
  · by_cases hk : p.2 = spikeActiveK ω.1 u₂
    · exfalso; apply hp; rw [boxPairs, Finset.mem_product]
      exact ⟨hj ▸ floor_sub_mem_box h₁ (spikeAlpha₁_mem_Ico ω) (by norm_num),
        hk ▸ floor_sub_mem_box h₂ (spikeAlpha₂_mem_Ico ω) (by norm_num)⟩
    · simp [bumpDeriv₂, bumpFactor₂'_eq_zero_of_ne hk]
  · simp [bumpDeriv₂, spikeBumpFactor₁_eq_zero_of_ne hj]

/-- Heavy-tailed bump density `H(ω, u₁, u₂) = ∑' (j, k), spikeBumpProd ω j k u₁ u₂`. -/
noncomputable def spikeDensity (ω : SpikeOmega) (u₁ u₂ : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, spikeBumpProd ω p.1 p.2 u₁ u₂

private noncomputable def H₂ (ω : SpikeOmega) (u₁ u₂ : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, bumpDeriv₂ ω p.1 p.2 u₁ u₂

/-- At most one lattice pair contributes to `spikeDensity ω u₁ u₂`. -/
theorem spikeDensity_eq_bump_active (ω : SpikeOmega) (u₁ u₂ : ℝ) :
    spikeDensity ω u₁ u₂ =
      spikeBumpProd ω (spikeActiveJ ω.1 u₁) (spikeActiveK ω.1 u₂) u₁ u₂ := by
  refine tsum_eq_single (spikeActiveJ ω.1 u₁, spikeActiveK ω.1 u₂) fun p hp ↦ ?_
  by_cases hj : p.1 = spikeActiveJ ω.1 u₁
  · simp [spikeBumpProd, spikeBumpFactor₂_eq_zero_of_ne (fun h ↦ hp (Prod.ext hj h))]
  · simp [spikeBumpProd, spikeBumpFactor₁_eq_zero_of_ne hj]

private theorem spikeDensity_eq_sum_box {R : ℝ} (ω : SpikeOmega) {u₁ u₂ : ℝ} (h₁ : |u₁| ≤ R)
    (h₂ : |u₂| ≤ R) :
    spikeDensity ω u₁ u₂ = ∑ p ∈ boxPairs R, spikeBumpProd ω p.1 p.2 u₁ u₂ :=
  tsum_eq_sum fun _ hp ↦ spikeBumpProd_eq_zero_of_notMem_box h₁ h₂ hp

private theorem H₂_eq_sum_box {R : ℝ} (ω : SpikeOmega) {u₁ u₂ : ℝ} (h₁ : |u₁| ≤ R)
    (h₂ : |u₂| ≤ R) : H₂ ω u₁ u₂ = ∑ p ∈ boxPairs R, bumpDeriv₂ ω p.1 p.2 u₁ u₂ :=
  tsum_eq_sum fun _ hp ↦ bumpDeriv₂_eq_zero_of_notMem_box h₁ h₂ hp

/-- `spikeDensity ω u₁ u₂` is everywhere non-negative. -/
theorem spikeDensity_nonneg (ω : SpikeOmega) (u₁ u₂ : ℝ) : 0 ≤ spikeDensity ω u₁ u₂ := by
  rw [spikeDensity_eq_bump_active]; exact spikeBumpProd_nonneg _ _ _ _ _

/-- Every individual bump term `spikeBumpProd ω j k u₁ u₂` is bounded above by `spikeDensity`. -/
theorem spikeBumpProd_le_spikeDensity (ω : SpikeOmega) (j k : ℤ) (u₁ u₂ : ℝ) :
    spikeBumpProd ω j k u₁ u₂ ≤ spikeDensity ω u₁ u₂ := by
  rw [spikeDensity_eq_bump_active]
  by_cases hj : j = spikeActiveJ ω.1 u₁
  · by_cases hk : k = spikeActiveK ω.1 u₂
    · subst hj; subst hk; exact le_rfl
    · rw [spikeBumpProd, spikeBumpFactor₂_eq_zero_of_ne hk, mul_zero]
      exact spikeBumpProd_nonneg _ _ _ _ _
  · rw [spikeBumpProd, spikeBumpFactor₁_eq_zero_of_ne hj, zero_mul]
    exact spikeBumpProd_nonneg _ _ _ _ _

private theorem continuous_box_tsum {F : ℤ × ℤ → ℝ × ℝ → ℝ} (hF : ∀ p, Continuous (F p))
    (hsum : ∀ R (u : ℝ × ℝ), |u.1| ≤ R → |u.2| ≤ R →
      (∑' p : ℤ × ℤ, F p u) = ∑ p ∈ boxPairs R, F p u) :
    Continuous fun u : ℝ × ℝ ↦ ∑' p : ℤ × ℤ, F p u := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  let R : ℝ := max |u.1| |u.2| + 1
  have hU : IsOpen {v : ℝ × ℝ | |v.1| < R ∧ |v.2| < R} :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have huU : u ∈ {v : ℝ × ℝ | |v.1| < R ∧ |v.2| < R} :=
    ⟨by linarith [le_max_left |u.1| |u.2|], by linarith [le_max_right |u.1| |u.2|]⟩
  have hev : (fun v : ℝ × ℝ ↦ ∑' p : ℤ × ℤ, F p v) =ᶠ[nhds u]
      fun v ↦ ∑ p ∈ boxPairs R, F p v := by
    filter_upwards [hU.mem_nhds huU] with v hv; exact hsum R v hv.1.le hv.2.le
  exact (continuous_finset_sum_err _ fun p _ ↦ hF p).continuousAt.congr hev.symm

/-- For each `ω`, `(u₁, u₂) ↦ spikeDensity ω u₁ u₂` is continuous on `ℝ × ℝ`. -/
theorem continuous_spikeDensity (ω : SpikeOmega) :
    Continuous fun u : ℝ × ℝ ↦ spikeDensity ω u.1 u.2 :=
  continuous_box_tsum (F := fun p u ↦ spikeBumpProd ω p.1 p.2 u.1 u.2)
    (fun p ↦ ((contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous.comp continuous_fst).mul
      ((contDiff_spikeBumpFactor₂ ω p.1 p.2).continuous.comp continuous_snd))
    fun _ _ h₁ h₂ ↦ spikeDensity_eq_sum_box ω h₁ h₂

private theorem continuous_H₂ (ω : SpikeOmega) : Continuous fun u : ℝ × ℝ ↦ H₂ ω u.1 u.2 :=
  continuous_box_tsum (F := fun p u ↦ bumpDeriv₂ ω p.1 p.2 u.1 u.2)
    (fun p ↦ ((contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous.comp continuous_fst).mul
      ((continuous_const.mul (continuous_φ'.comp (continuous_const.mul
        (continuous_id.sub continuous_const)))).comp continuous_snd))
    fun _ _ h₁ h₂ ↦ H₂_eq_sum_box ω h₁ h₂

private theorem hasDerivAt_spikeDensity_snd (ω : SpikeOmega) (u₁ u₂ : ℝ) :
    HasDerivAt (fun x ↦ spikeDensity ω u₁ x) (H₂ ω u₁ u₂) u₂ := by
  let R : ℝ := max |u₁| |u₂| + 1
  have hu1 : |u₁| ≤ R := by linarith [le_max_left |u₁| |u₂|]
  have hu2 : |u₂| < R := by linarith [le_max_right |u₁| |u₂|]
  have hev : (fun x ↦ spikeDensity ω u₁ x) =ᶠ[nhds u₂]
      fun x ↦ ∑ p ∈ boxPairs R, spikeBumpProd ω p.1 p.2 u₁ x := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu2] with x hx
    exact spikeDensity_eq_sum_box ω hu1 hx.le
  rw [H₂_eq_sum_box ω hu1 hu2.le]
  exact (HasDerivAt.fun_sum fun p _ ↦
    (hasDerivAt_spikeBumpFactor₂ ω p.1 p.2 u₂).const_mul _).congr_of_eventuallyEq hev

private theorem measurable_spikeBumpProd (j k : ℤ) :
    Measurable fun q : SpikeOmega × ℝ × ℝ ↦ spikeBumpProd q.1 j k q.2.1 q.2.2 := by
  have hM : Measurable fun q : SpikeOmega × ℝ × ℝ ↦ spikeScale q.1 j k :=
    (measurable_spikeScale j k).comp measurable_fst
  exact (hM.mul (continuous_spikeBump.measurable.comp ((measurable_fst.comp measurable_snd).sub
    (measurable_const.add (measurable_spikeAlpha₁.comp measurable_fst))))).mul
    (continuous_spikeBump.measurable.comp ((hM.pow_const 3).mul
      ((measurable_snd.comp measurable_snd).sub
        ((measurable_const.add (measurable_spikeAlpha₂.comp measurable_fst)).add
          (((measurable_spikeVCoord j k).comp measurable_fst).div_const 4)))))

/-- Joint measurability of `(ω, u₁, u₂) ↦ spikeDensity ω u₁ u₂` on `SpikeOmega × ℝ × ℝ`. -/
theorem measurable_spikeDensity_uncurry :
    Measurable fun q : SpikeOmega × ℝ × ℝ ↦ spikeDensity q.1 q.2.1 q.2.2 := by
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (q : SpikeOmega × ℝ × ℝ) ↦
      ∑ p ∈ boxPairs (n : ℝ), spikeBumpProd q.1 p.1 p.2 q.2.1 q.2.2)
    (fun n ↦ Finset.measurable_sum _ fun p _ ↦ measurable_spikeBumpProd p.1 p.2)
    (tendsto_pi_nhds.mpr fun q ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (max |q.2.1| |q.2.2|)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max |q.2.1| |q.2.2| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  exact spikeDensity_eq_sum_box q.1 ((le_max_left _ _).trans hle) ((le_max_right _ _).trans hle)

/-! ### Measure-preserving spatial shift `shiftΩ` -/

private noncomputable def shift₀ (h : Fin 2 → ℝ) (ω₀ : SpikeOmega₀) : SpikeOmega₀ :=
  (ω₀.1 - (h 0 : AddCircle (1 : ℝ)), ω₀.2 - (h 1 : AddCircle (1 : ℝ)))

private theorem measurePreserving_shift₀ (h : Fin 2 → ℝ) :
    MeasurePreserving (shift₀ h) spikeMeasure₀ spikeMeasure₀ :=
  (MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle
    (-(h 0 : AddCircle (1 : ℝ)))).prod
    (MeasureTheory.measurePreserving_add_right AddCircle.haarAddCircle
      (-(h 1 : AddCircle (1 : ℝ))))

private def shift₁ (a₁ a₂ : ℤ) (ω₁ : SpikeOmega₁) : SpikeOmega₁ := fun p ↦ ω₁ (p.1 - a₁, p.2 - a₂)

private theorem measurePreserving_shift₁ (a₁ a₂ : ℤ) :
    MeasurePreserving (shift₁ a₁ a₂) spikeMeasure₁ spikeMeasure₁ := by
  have hm : Measurable (shift₁ a₁ a₂) :=
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1 - a₁, p.2 - a₂)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℤ × ℤ ↦ spikeCoordPairMeasure) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ ↦ ht _)]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - a₁, p.2 - a₂)
      invFun := fun q ↦ (q.1 + a₁, q.2 + a₂)
      left_inv := fun ⟨j, k⟩ ↦ Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
      right_inv := fun ⟨j, k⟩ ↦ Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _) }
  have hpre : shift₁ a₁ a₂ ⁻¹' ((s : Set (ℤ × ℤ)).pi t) =
      ((s.image e : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi (fun q ↦ t (e.symm q)) := by
    ext ω₁
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      forall_exists_index, and_imp]
    refine ⟨fun h q p hp hqp ↦ ?_, fun h p hp ↦ ?_⟩
    · subst hqp; simpa [e, shift₁] using h p hp
    · simpa [e, shift₁] using h (e p) p hp rfl
  dsimp only [spikeMeasure₁]
  rw [hpre, Measure.infinitePi_pi _ fun q _ ↦ ht (e.symm q),
    Finset.prod_image (fun p₁ _ p₂ _ h12 ↦ e.injective h12)]
  exact Finset.prod_congr rfl fun p _ ↦ by simp [e]

private noncomputable def floorShift₁ (h : Fin 2 → ℝ) (ω₀ : SpikeOmega₀) : ℤ :=
  ⌊(AddCircle.equivIco (1 : ℝ) 0 ω₀.1 : ℝ) - h 0⌋

private noncomputable def floorShift₂ (h : Fin 2 → ℝ) (ω₀ : SpikeOmega₀) : ℤ :=
  ⌊(AddCircle.equivIco (1 : ℝ) 0 ω₀.2 : ℝ) - h 1⌋

private theorem measurable_floorShift₁ (h : Fin 2 → ℝ) : Measurable (floorShift₁ h) :=
  Int.measurable_floor.comp (((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable).comp measurable_fst).sub_const _)

private theorem measurable_floorShift₂ (h : Fin 2 → ℝ) : Measurable (floorShift₂ h) :=
  Int.measurable_floor.comp (((measurable_subtype_coe.comp
    (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable).comp measurable_snd).sub_const _)

private noncomputable def shiftΩ (h : Fin 2 → ℝ) (ω : SpikeOmega) : SpikeOmega :=
  (shift₀ h ω.1, shift₁ (floorShift₁ h ω.1) (floorShift₂ h ω.1) ω.2)

private theorem measurable_shiftΩ (h : Fin 2 → ℝ) : Measurable (shiftΩ h) := by
  refine ((measurePreserving_shift₀ h).measurable.comp measurable_fst).prodMk ?_
  refine measurable_pi_iff.mpr fun p S hS ↦ ?_
  have hpre : (fun ω : SpikeOmega ↦ shift₁ (floorShift₁ h ω.1) (floorShift₂ h ω.1) ω.2 p) ⁻¹' S =
      ⋃ q : ℤ × ℤ,
        ({ω₀ : SpikeOmega₀ | floorShift₁ h ω₀ = q.1 ∧ floorShift₂ h ω₀ = q.2}) ×ˢ
          ({ω₁ : SpikeOmega₁ | ω₁ (p.1 - q.1, p.2 - q.2) ∈ S}) := by
    ext ⟨ω₀, ω₁⟩; simp [shift₁]
  rw [hpre]
  exact MeasurableSet.iUnion fun q ↦ MeasurableSet.prod
    (((measurable_floorShift₁ h) (measurableSet_singleton q.1)).inter
      ((measurable_floorShift₂ h) (measurableSet_singleton q.2)))
    ((measurable_pi_apply (p.1 - q.1, p.2 - q.2)) hS)

private theorem measurePreserving_shiftΩ (h : Fin 2 → ℝ) :
    MeasurePreserving (shiftΩ h) spikeProbMeasure spikeProbMeasure := by
  refine ⟨measurable_shiftΩ h, ?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_shiftΩ h) hS, spikeProbMeasure,
    Measure.prod_apply (measurable_shiftΩ h hS), Measure.prod_apply hS]
  have heq : ∀ ω₀ : SpikeOmega₀, spikeMeasure₁ (Prod.mk ω₀ ⁻¹' (shiftΩ h ⁻¹' S)) =
      spikeMeasure₁ (Prod.mk (shift₀ h ω₀) ⁻¹' S) := fun ω₀ ↦ by
    have hpre : Prod.mk ω₀ ⁻¹' (shiftΩ h ⁻¹' S) =
        shift₁ (floorShift₁ h ω₀) (floorShift₂ h ω₀) ⁻¹' (Prod.mk (shift₀ h ω₀) ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply (measurePreserving_shift₁ _ _).measurable
        (measurable_prodMk_left hS), (measurePreserving_shift₁ _ _).map_eq]
  simp_rw [heq]
  rw [← lintegral_map (measurable_measure_prodMk_left hS) (measurePreserving_shift₀ h).measurable,
    (measurePreserving_shift₀ h).map_eq]

private theorem spikeAlpha₁_shiftΩ (h : Fin 2 → ℝ) (ω : SpikeOmega) :
    spikeAlpha₁ (shiftΩ h ω) = spikeAlpha₁ ω - h 0 - (floorShift₁ h ω.1 : ℝ) := by
  dsimp only [spikeAlpha₁, shiftΩ, shift₀, floorShift₁]
  have hsub : ω.1.1 - (h 0 : AddCircle (1 : ℝ)) =
      (((AddCircle.equivIco (1 : ℝ) 0 ω.1.1 : ℝ) - h 0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco]
  rw [hsub, AddCircle.coe_equivIco_mk_apply]; simp only [div_one, mul_one]; rfl

private theorem spikeAlpha₂_shiftΩ (h : Fin 2 → ℝ) (ω : SpikeOmega) :
    spikeAlpha₂ (shiftΩ h ω) = spikeAlpha₂ ω - h 1 - (floorShift₂ h ω.1 : ℝ) := by
  dsimp only [spikeAlpha₂, shiftΩ, shift₀, floorShift₂]
  have hsub : ω.1.2 - (h 1 : AddCircle (1 : ℝ)) =
      (((AddCircle.equivIco (1 : ℝ) 0 ω.1.2 : ℝ) - h 1 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_equivIco]
  rw [hsub, AddCircle.coe_equivIco_mk_apply]; simp only [div_one, mul_one]; rfl

private theorem spikeDensity_shiftΩ (h : Fin 2 → ℝ) (ω : SpikeOmega) (u₁ u₂ : ℝ) :
    spikeDensity (shiftΩ h ω) u₁ u₂ = spikeDensity ω (u₁ + h 0) (u₂ + h 1) := by
  let a₁ : ℤ := floorShift₁ h ω.1
  let a₂ : ℤ := floorShift₂ h ω.1
  have hbump : ∀ p : ℤ × ℤ,
      spikeBumpProd (shiftΩ h ω) p.1 p.2 u₁ u₂ =
        spikeBumpProd ω (p.1 - a₁) (p.2 - a₂) (u₁ + h 0) (u₂ + h 1) := by
    intro ⟨j, k⟩
    have hv : spikeVCoord (shiftΩ h ω) j k = spikeVCoord ω (j - a₁) (k - a₂) := rfl
    have hM : spikeScale (shiftΩ h ω) j k = spikeScale ω (j - a₁) (k - a₂) := rfl
    have h1 : u₁ - ((j : ℝ) + spikeAlpha₁ (shiftΩ h ω)) =
        (u₁ + h 0) - (((j - a₁ : ℤ) : ℝ) + spikeAlpha₁ ω) := by
      rw [spikeAlpha₁_shiftΩ]; push_cast; ring
    have h2 : u₂ - ((k : ℝ) + spikeAlpha₂ (shiftΩ h ω) + spikeVCoord (shiftΩ h ω) j k / 4) =
        (u₂ + h 1) - (((k - a₂ : ℤ) : ℝ) + spikeAlpha₂ ω +
          spikeVCoord ω (j - a₁) (k - a₂) / 4) := by
      rw [spikeAlpha₂_shiftΩ, hv]; push_cast; ring
    simp only [spikeBumpProd, spikeBumpFactor₁, spikeBumpFactor₂, hM, h1, h2]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 - a₁, p.2 - a₂)
      invFun := fun q ↦ (q.1 + a₁, q.2 + a₂)
      left_inv := fun ⟨j, k⟩ ↦ Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
      right_inv := fun ⟨j, k⟩ ↦ Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _) }
  dsimp only [spikeDensity]; simp_rw [hbump]
  exact Equiv.tsum_eq e (fun p ↦ spikeBumpProd ω p.1 p.2 (u₁ + h 0) (u₂ + h 1))

/-! ### Driving noise `spikeNoise`, `C¹` paths, stationary increments, and RS formula -/

private noncomputable def spikeBaseField (t : Fin 2 → ℝ) (ω : SpikeOmega) : ℝ :=
  ∫ u₁ in (0 : ℝ)..t 0, (spikeDensity ω u₁ (t 1) - spikeDensity ω u₁ 0)

/-- The `C¹`-path two-parameter stationary-increment driving field `G₀ ∈ 𝓖_{Θ,0}` for
`Θ = (1, 1)`, obtained by subtracting the zero-sum boundary projection `G(t₀, -t₀)` from
`G(t₀, t₁) = ∫₀^{t₀} (H(u₁, t₁) - H(u₁, 0)) du₁`. -/
noncomputable def spikeNoise (t : Fin 2 → ℝ) (ω : SpikeOmega) : ℝ :=
  spikeBaseField t ω - spikeBaseField ![t 0, -t 0] ω

/-- `spikeNoise` vanishes along the zero-sum hyperplane `coordSum t = 0`. -/
theorem spikeNoise_coordSum_zero (t : Fin 2 → ℝ) (ht : coordSum t = 0) (ω : SpikeOmega) :
    spikeNoise t ω = 0 := by
  have h1 : t 1 = -t 0 := by rw [coordSum_def, Fin.sum_univ_two] at ht; linarith
  have ht_eq : ![t 0, -t 0] = t := by ext i; fin_cases i <;> simp [h1]
  dsimp only [spikeNoise]; rw [ht_eq, sub_self]

private theorem spikeBaseField_eq_sum_box {R : ℝ} (hR : 0 ≤ R) (ω : SpikeOmega)
    {r : Fin 2 → ℝ} (hr0 : |r 0| ≤ R) (hr1 : |r 1| ≤ R) :
    spikeBaseField r ω =
      ∑ p ∈ boxPairs R,
        (∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
          (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0) := by
  have hcongr : ∀ u₁ ∈ Set.uIcc (0 : ℝ) (r 0),
      spikeDensity ω u₁ (r 1) - spikeDensity ω u₁ 0 =
        ∑ p ∈ boxPairs R, spikeBumpFactor₁ ω p.1 p.2 u₁ *
          (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0) := by
    intro u₁ hu1
    have hu1_abs : |u₁| ≤ R := by
      rcases le_total 0 (r 0) with h0r | hr0'
      · rw [Set.uIcc_of_le h0r] at hu1
        exact (abs_of_nonneg hu1.1).symm ▸ hu1.2.trans ((le_abs_self _).trans hr0)
      · rw [Set.uIcc_comm, Set.uIcc_of_le hr0'] at hu1
        rw [abs_of_nonpos hu1.2]; linarith [neg_le_abs (r 0), hu1.1]
    rw [spikeDensity_eq_sum_box ω hu1_abs hr1,
      spikeDensity_eq_sum_box ω hu1_abs (by simpa using hR), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [spikeBumpProd]; ring
  dsimp only [spikeBaseField]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_finset_sum_err _ fun p _ ↦
    ((contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous.mul continuous_const).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_mul_const _ _

private theorem contDiff_spikeBaseField (ω : SpikeOmega) :
    ContDiff ℝ 1 (fun t : Fin 2 → ℝ ↦ spikeBaseField t ω) := by
  rw [contDiff_iff_contDiffAt]; intro t
  let R : ℝ := max |t 0| |t 1| + 1
  have hR : 0 ≤ R := by positivity
  let U : Set (Fin 2 → ℝ) := {r | |r 0| < R ∧ |r 1| < R}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  have hev : (fun r : Fin 2 → ℝ ↦ spikeBaseField r ω) =ᶠ[nhds t]
      fun r ↦ ∑ p ∈ boxPairs R,
        (∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
          (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0) := by
    filter_upwards [hU.mem_nhds ⟨by linarith [le_max_left |t 0| |t 1|],
      by linarith [le_max_right |t 0| |t 1|]⟩] with r hr
    exact spikeBaseField_eq_sum_box hR ω hr.1.le hr.2.le
  have hterm : ∀ p : ℤ × ℤ, ContDiff ℝ 1 (fun r : Fin 2 → ℝ ↦
      (∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
        (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0)) := fun p ↦ by
    have hc1 : Continuous (spikeBumpFactor₁ ω p.1 p.2) :=
      (contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ u₁ in (0 : ℝ)..y, spikeBumpFactor₁ ω p.1 p.2 u₁)
        (spikeBumpFactor₁ ω p.1 p.2 x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable _ _)
        (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
    have hint : ContDiff ℝ 1 (fun x : ℝ ↦ ∫ u₁ in (0 : ℝ)..x, spikeBumpFactor₁ ω p.1 p.2 u₁) :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, by
        rw [show deriv (fun y ↦ ∫ u₁ in (0 : ℝ)..y, spikeBumpFactor₁ ω p.1 p.2 u₁) =
            spikeBumpFactor₁ ω p.1 p.2 from funext fun x ↦ (hd x).deriv]; exact hc1⟩
    exact (hint.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ :=
      fun _ ↦ ℝ) 0).contDiff).mul
      (((contDiff_spikeBumpFactor₂ ω p.1 p.2).sub contDiff_const).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).contDiff)
  exact ((ContDiff.sum fun p _ ↦ hterm p).contDiffAt).congr_of_eventuallyEq hev

/-- Every realization `t ↦ spikeNoise t ω` is continuously differentiable (`C¹`) on `ℝ²`. -/
theorem spikeNoise_contDiff (ω : SpikeOmega) :
    ContDiff ℝ 1 (fun t : Fin 2 → ℝ ↦ spikeNoise t ω) := by
  have hmap : ContDiff ℝ 1 (fun t : Fin 2 → ℝ ↦ (![t 0, -t 0] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).contDiff.neg
  exact (contDiff_spikeBaseField ω).sub ((contDiff_spikeBaseField ω).comp hmap)

private theorem measurable_spikeBaseField (t : Fin 2 → ℝ) : Measurable (spikeBaseField t) := by
  have hprod : Measurable fun p : SpikeOmega × ℝ ↦
      spikeDensity p.1 p.2 (t 1) - spikeDensity p.1 p.2 0 :=
    (measurable_spikeDensity_uncurry.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).sub
      (measurable_spikeDensity_uncurry.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  rcases le_total 0 (t 0) with h0t | ht0
  · rw [show spikeBaseField t = fun ω ↦ ∫ u₁ in Set.Ioc (0 : ℝ) (t 0),
        (spikeDensity ω u₁ (t 1) - spikeDensity ω u₁ 0) from
      funext fun ω ↦ intervalIntegral.integral_of_le h0t]
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  · rw [show spikeBaseField t = fun ω ↦ -∫ u₁ in Set.Ioc (t 0) (0 : ℝ),
        (spikeDensity ω u₁ (t 1) - spikeDensity ω u₁ 0) from funext fun ω ↦ by
      dsimp only [spikeBaseField]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht0]]
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable.neg

private theorem measurable_spikeNoise (t : Fin 2 → ℝ) : Measurable (spikeNoise t) :=
  (measurable_spikeBaseField t).sub (measurable_spikeBaseField ![t 0, -t 0])

/-- `spikeNoise` is measurable with almost-surely continuous sample paths under `spikeProbMeasure`.
-/
theorem spikeNoise_hasAEContinuousPaths : HasAEContinuousPaths spikeNoise spikeProbMeasure := by
  rw [hasAEContinuousPaths_def]
  exact ⟨fun t ↦ (measurable_spikeNoise t).aemeasurable,
    Eventually.of_forall fun ω ↦ (spikeNoise_contDiff ω).continuous⟩

private theorem rectIncrement_spikeNoise (ω : SpikeOmega) (s t : Fin 2 → ℝ) :
    rectIncrement (fun r ↦ spikeNoise r ω) s t =
      ∫ u₁ in s 0..t 0, (spikeDensity ω u₁ (t 1) - spikeDensity ω u₁ (s 1)) := by
  have hzero : rectIncrement (fun r : Fin 2 → ℝ ↦ spikeBaseField ![r 0, -r 0] ω) s t = 0 :=
    rectIncrement_eq_zero_of_indep 1 (fun x c ↦ by simp [Function.update]) s t
  rw [show (fun r ↦ spikeNoise r ω) = fun r ↦ spikeBaseField r ω - spikeBaseField ![r 0, -r 0] ω
    from rfl, rectIncrement_sub, hzero, sub_zero]
  let R : ℝ := max (max |s 0| |t 0|) (max |s 1| |t 1|) + 1
  have hR : 0 ≤ R := by positivity
  have hcorner : ∀ v : Finset (Fin 2), |coordSplice v s t 0| ≤ R ∧ |coordSplice v s t 1| ≤ R := by
    intro v; constructor
    · by_cases h0 : (0 : Fin 2) ∈ v <;> simp only [coordSplice_apply, h0, ↓reduceIte]
      · exact (le_max_left _ _).trans (le_trans (le_max_left _ _) (by linarith))
      · exact (le_max_right _ _).trans (le_trans (le_max_left _ _) (by linarith))
    · by_cases h1 : (1 : Fin 2) ∈ v <;> simp only [coordSplice_apply, h1, ↓reduceIte]
      · exact (le_max_left _ _).trans (le_trans (le_max_right _ _) (by linarith))
      · exact (le_max_right _ _).trans (le_trans (le_max_right _ _) (by linarith))
  have hrect_box : rectIncrement (fun r ↦ spikeBaseField r ω) s t =
      ∑ p ∈ boxPairs R, rectIncrement (fun r : Fin 2 → ℝ ↦
        (∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
          (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0)) s t := by
    rw [rectIncrement_def]; simp_rw [rectIncrement_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [spikeBaseField_eq_sum_box hR ω (hcorner v).1 (hcorner v).2, Finset.mul_sum]
  rw [hrect_box]
  have hterm : ∀ p ∈ boxPairs R,
      rectIncrement (fun r : Fin 2 → ℝ ↦
        (∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
          (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0)) s t =
        (∫ u₁ in s 0..t 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
          (spikeBumpFactor₂ ω p.1 p.2 (t 1) - spikeBumpFactor₂ ω p.1 p.2 (s 1)) := fun p _ ↦ by
    let ψ : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then ∫ u₁ in (0 : ℝ)..x, spikeBumpFactor₁ ω p.1 p.2 u₁
      else spikeBumpFactor₂ ω p.1 p.2 x - spikeBumpFactor₂ ω p.1 p.2 0
    have hprod : (fun r : Fin 2 → ℝ ↦
        (∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
          (spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0)) =
        fun r ↦ ∏ i : Fin 2, ψ i (r i) := by ext r; simp [ψ, Fin.prod_univ_two]
    rw [hprod, rectIncrement_prod, Fin.prod_univ_two]
    simp only [ψ, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hc : Continuous (spikeBumpFactor₁ ω p.1 p.2) :=
      (contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    ring_nf
  rw [Finset.sum_congr rfl hterm]
  have hcongr : ∀ u₁ ∈ Set.uIcc (s 0) (t 0),
      spikeDensity ω u₁ (t 1) - spikeDensity ω u₁ (s 1) =
        ∑ p ∈ boxPairs R, spikeBumpFactor₁ ω p.1 p.2 u₁ *
          (spikeBumpFactor₂ ω p.1 p.2 (t 1) - spikeBumpFactor₂ ω p.1 p.2 (s 1)) := by
    intro u₁ hu1
    have hu1_abs : |u₁| ≤ R := by
      have hs0 : |s 0| ≤ R := (le_max_left _ _).trans (le_trans (le_max_left _ _) (by linarith))
      have ht0 : |t 0| ≤ R := (le_max_right _ _).trans (le_trans (le_max_left _ _) (by linarith))
      rcases le_total (s 0) (t 0) with hst | hts
      · rw [Set.uIcc_of_le hst] at hu1
        exact abs_le.mpr ⟨by linarith [abs_le.mp hs0, hu1.1], by linarith [abs_le.mp ht0, hu1.2]⟩
      · rw [Set.uIcc_comm, Set.uIcc_of_le hts] at hu1
        exact abs_le.mpr ⟨by linarith [abs_le.mp ht0, hu1.1], by linarith [abs_le.mp hs0, hu1.2]⟩
    have ht1 : |t 1| ≤ R := (le_max_right _ _).trans (le_trans (le_max_right _ _) (by linarith))
    have hs1 : |s 1| ≤ R := (le_max_left _ _).trans (le_trans (le_max_right _ _) (by linarith))
    rw [spikeDensity_eq_sum_box ω hu1_abs ht1, spikeDensity_eq_sum_box ω hu1_abs hs1,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [spikeBumpProd]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral_finset_sum_err _ fun p _ ↦
    ((contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous.mul continuous_const).intervalIntegrable _ _]
  exact Finset.sum_congr rfl fun p _ ↦ (intervalIntegral.integral_mul_const _ _).symm

private theorem rectIncrement_spikeNoise_shiftΩ (h : Fin 2 → ℝ) (ω : SpikeOmega)
    (s t : Fin 2 → ℝ) :
    rectIncrement (fun r ↦ spikeNoise r (shiftΩ h ω)) s t =
      rectIncrement (fun r ↦ spikeNoise r ω) (s + h) (t + h) := by
  rw [rectIncrement_spikeNoise, rectIncrement_spikeNoise]
  simp_rw [spikeDensity_shiftΩ, Pi.add_apply]
  exact intervalIntegral.integral_comp_add_right
    (fun u₁ ↦ spikeDensity ω u₁ (t 1 + h 1) - spikeDensity ω u₁ (s 1 + h 1)) (h 0)

/-- `spikeNoise` has stationary rectangular increments under `spikeProbMeasure`. -/
theorem spikeNoise_hasStationaryIncrements :
    HasStationaryIncrements spikeNoise spikeProbMeasure := by
  rw [hasStationaryIncrements_def]
  refine ⟨spikeNoise_hasAEContinuousPaths.aemeasurable, fun n h s t ↦ ?_⟩
  let F : SpikeOmega → Fin n → ℝ := fun ω i ↦ fieldRectIncrement spikeNoise (s i) (t i) ω
  have hF : Measurable F := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    dsimp only [F]
    simp_rw [fieldRectIncrement_apply, rectIncrement_def]
    exact Finset.measurable_sum _ fun v _ ↦ (measurable_spikeNoise _).const_mul _
  have hcomp : (fun ω i ↦ fieldRectIncrement spikeNoise (s i + h) (t i + h) ω) =
      F ∘ shiftΩ h := by
    ext ω i; simp only [F, Function.comp_apply, fieldRectIncrement_apply]
    exact (rectIncrement_spikeNoise_shiftΩ h ω (s i) (t i)).symm
  rw [hcomp, ← Measure.map_map hF (measurePreserving_shiftΩ h).measurable,
    (measurePreserving_shiftΩ h).map_eq]

private theorem hasContMixedPartialsOn_spikeBaseField (ω : SpikeOmega) (a b : Fin 2 → ℝ) :
    HasContMixedPartialsOn Finset.univ (fun r ↦ spikeBaseField r ω) (hyperrect (a ⊓ b) (a ⊔ b)) ∧
      ∀ r ∈ hyperrect (a ⊓ b) (a ⊔ b),
        mixedPartial Finset.univ (fun x ↦ spikeBaseField x ω) r = H₂ ω (r 0) (r 1) := by
  let R : ℝ := max (max |a 0| |b 0|) (max |a 1| |b 1|) + 1
  have hR : 0 ≤ R := by positivity
  let U : Set (Fin 2 → ℝ) := {r | |r 0| < R ∧ |r 1| < R}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  have hAU : hyperrect (a ⊓ b) (a ⊔ b) ⊆ U := fun r hr ↦ by
    rw [mem_hyperrect_iff] at hr; have h0 := hr 0; have h1 := hr 1
    simp only [Pi.inf_apply, Pi.sup_apply, inf_le_iff, le_sup_iff] at h0 h1
    have ha0 : |a 0| < R := by
      linarith [le_max_left |a 0| |b 0|, le_max_left (max |a 0| |b 0|) (max |a 1| |b 1|)]
    have hb0 : |b 0| < R := by
      linarith [le_max_right |a 0| |b 0|, le_max_left (max |a 0| |b 0|) (max |a 1| |b 1|)]
    have ha1 : |a 1| < R := by
      linarith [le_max_left |a 1| |b 1|, le_max_right (max |a 0| |b 0|) (max |a 1| |b 1|)]
    have hb1 : |b 1| < R := by
      linarith [le_max_right |a 1| |b 1|, le_max_right (max |a 0| |b 0|) (max |a 1| |b 1|)]
    rw [abs_lt] at ha0 hb0 ha1 hb1
    exact ⟨abs_lt.mpr ⟨by rcases h0.1 with h | h <;> linarith,
      by rcases h0.2 with h | h <;> linarith⟩,
      abs_lt.mpr ⟨by rcases h1.1 with h | h <;> linarith, by rcases h1.2 with h | h <;> linarith⟩⟩
  let D : Finset (Fin 2) → (Fin 2 → ℝ) → ℝ := fun w r ↦
    ∑ p ∈ boxPairs R,
      (if (0 : Fin 2) ∈ w then spikeBumpFactor₁ ω p.1 p.2 (r 0)
       else ∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
      (if (1 : Fin 2) ∈ w then bumpFactor₂' ω p.1 p.2 (r 1)
       else spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0)
  have h0 : ∀ r ∈ U, D ∅ r = spikeBaseField r ω := fun r hr ↦ by
    dsimp only [D]; simp only [Finset.notMem_empty, ↓reduceIte]
    exact (spikeBaseField_eq_sum_box hR ω hr.1.le hr.2.le).symm
  have hcont_f1 : ∀ p : ℤ × ℤ, Continuous (spikeBumpFactor₁ ω p.1 p.2) :=
    fun p ↦ (contDiff_spikeBumpFactor₁ ω p.1 p.2).continuous
  have hcont_int : ∀ p : ℤ × ℤ, Continuous fun x : ℝ ↦
      ∫ u₁ in (0 : ℝ)..x, spikeBumpFactor₁ ω p.1 p.2 u₁ := fun p ↦
    intervalIntegral.continuous_primitive (fun a b ↦ (hcont_f1 p).intervalIntegrable a b) 0
  have hcont_f2 : ∀ p : ℤ × ℤ, Continuous (spikeBumpFactor₂ ω p.1 p.2) :=
    fun p ↦ (contDiff_spikeBumpFactor₂ ω p.1 p.2).continuous
  have hcont_f2' : ∀ p : ℤ × ℤ, Continuous (bumpFactor₂' ω p.1 p.2) := fun p ↦
    continuous_const.mul (continuous_φ'.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hcont : ∀ w ⊆ (Finset.univ : Finset (Fin 2)), ContinuousOn (D w) U := fun w _ ↦ by
    refine (continuous_finset_sum_err _ fun p _ ↦ ?_).continuousOn
    by_cases h0w : (0 : Fin 2) ∈ w <;> by_cases h1w : (1 : Fin 2) ∈ w <;>
      simp only [h0w, h1w, ↓reduceIte]
    · exact ((hcont_f1 p).comp (continuous_apply 0)).mul ((hcont_f2' p).comp (continuous_apply 1))
    · exact ((hcont_f1 p).comp (continuous_apply 0)).mul
        (((hcont_f2 p).comp (continuous_apply 1)).sub continuous_const)
    · exact ((hcont_int p).comp (continuous_apply 0)).mul ((hcont_f2' p).comp (continuous_apply 1))
    · exact ((hcont_int p).comp (continuous_apply 0)).mul
        (((hcont_f2 p).comp (continuous_apply 1)).sub continuous_const)
  have hd_int : ∀ (p : ℤ × ℤ) (x : ℝ),
      HasDerivAt (fun y ↦ ∫ u₁ in (0 : ℝ)..y, spikeBumpFactor₁ ω p.1 p.2 u₁)
        (spikeBumpFactor₁ ω p.1 p.2 x) x := fun p x ↦
    intervalIntegral.integral_hasDerivAt_right ((hcont_f1 p).intervalIntegrable _ _)
      ((hcont_f1 p).stronglyMeasurableAtFilter _ _) (hcont_f1 p).continuousAt
  have hstep : ∀ w ⊆ (Finset.univ : Finset (Fin 2)),
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), i ∉ w → ∀ r ∈ U,
        HasDerivAt (fun c ↦ D w (Function.update r i c)) (D (insert i w) r) (r i) := by
    intro w _ i _ hiw r _
    fin_cases i
    · change HasDerivAt (fun c ↦ D w (Function.update r 0 c)) (D (insert 0 w) r) (r 0)
      have h0w : (0 : Fin 2) ∉ w := hiw
      have hfn : (fun c ↦ D w (Function.update r 0 c)) = fun c ↦ ∑ p ∈ boxPairs R,
          (∫ u₁ in (0 : ℝ)..c, spikeBumpFactor₁ ω p.1 p.2 u₁) *
            (if (1 : Fin 2) ∈ w then bumpFactor₂' ω p.1 p.2 (r 1)
             else spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0) := by
        ext c; dsimp only [D]; refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h0w]
      have hins : D (insert 0 w) r = ∑ p ∈ boxPairs R, spikeBumpFactor₁ ω p.1 p.2 (r 0) *
            (if (1 : Fin 2) ∈ w then bumpFactor₂' ω p.1 p.2 (r 1)
             else spikeBumpFactor₂ ω p.1 p.2 (r 1) - spikeBumpFactor₂ ω p.1 p.2 0) := by
        dsimp only [D]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [Finset.mem_insert, show (1 : Fin 2) ≠ 0 by decide]
      rw [hfn, hins]; exact HasDerivAt.fun_sum fun p _ ↦ (hd_int p (r 0)).mul_const _
    · change HasDerivAt (fun c ↦ D w (Function.update r 1 c)) (D (insert 1 w) r) (r 1)
      have h1w : (1 : Fin 2) ∉ w := hiw
      have hfn : (fun c ↦ D w (Function.update r 1 c)) = fun c ↦ ∑ p ∈ boxPairs R,
          (if (0 : Fin 2) ∈ w then spikeBumpFactor₁ ω p.1 p.2 (r 0)
           else ∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
            (spikeBumpFactor₂ ω p.1 p.2 c - spikeBumpFactor₂ ω p.1 p.2 0) := by
        ext c; dsimp only [D]; refine Finset.sum_congr rfl fun p _ ↦ ?_; simp [h1w]
      have hins : D (insert 1 w) r = ∑ p ∈ boxPairs R,
          (if (0 : Fin 2) ∈ w then spikeBumpFactor₁ ω p.1 p.2 (r 0)
           else ∫ u₁ in (0 : ℝ)..r 0, spikeBumpFactor₁ ω p.1 p.2 u₁) *
            bumpFactor₂' ω p.1 p.2 (r 1) := by
        dsimp only [D]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [Finset.mem_insert, show (0 : Fin 2) ≠ 1 by decide]
      rw [hfn, hins]
      exact HasDerivAt.fun_sum fun p _ ↦
        ((hasDerivAt_spikeBumpFactor₂ ω p.1 p.2 (r 1)).sub_const _).const_mul _
  refine ⟨hasContMixedPartialsOn_of_family hU hAU h0 hcont hstep, fun r hr ↦ ?_⟩
  rw [mixedPartial_eq_of_family hU h0 hstep Finset.univ (Finset.Subset.refl _) r (hAU hr)]
  dsimp only [D]; simp only [Finset.mem_univ, ↓reduceIte]
  exact (H₂_eq_sum_box ω (hAU hr).1.le (hAU hr).2.le).symm

/-- Exact integration-by-parts decomposition of `expRSApprox (fun _ ↦ 1) spikeNoise s t ω` into
boundary and double integrals of `spikeDensity`. -/
theorem expRSApprox_spikeNoise_eq {s : ℝ} {t : Fin 2 → ℝ} (hs0 : -s ≤ t 0)
    (hs1 : -s ≤ t 1) (ω : SpikeOmega) :
    expRSApprox (fun _ : Fin 2 ↦ (1 : ℝ)) spikeNoise s t ω =
      (∫ u₁ in (-s)..t 0, Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1)) -
        (∫ u₁ in (-s)..t 0, Real.exp (u₁ - s) * spikeDensity ω u₁ (-s)) -
        (∫ u₁ in (-s)..t 0, ∫ u₂ in (-s)..t 1, Real.exp (u₁ + u₂) * spikeDensity ω u₁ u₂) := by
  let a : Fin 2 → ℝ := fun _ ↦ -s
  let g : (Fin 2 → ℝ) → ℝ := fun u ↦ Real.exp (∑ i : Fin 2, (1 : ℝ) * u i)
  have hex1 : ∃ I, HasOrientedRSIntegral g (fun r ↦ spikeBaseField r ω) a t I :=
    exists_hasOrientedRSIntegral_exp_linear (fun _ ↦ 1) (contDiff_spikeBaseField ω).continuous a t
  have hex2 : ∃ I, HasOrientedRSIntegral g (fun r ↦ spikeBaseField ![r 0, -r 0] ω) a t I :=
    ⟨0, hasOrientedRSIntegral_zero_of_indep 1 g (fun x c ↦ by simp [Function.update]) a t⟩
  have hzero2 : rsIntegral g (fun r ↦ spikeBaseField ![r 0, -r 0] ω) a t = 0 :=
    (hasOrientedRSIntegral_zero_of_indep (1 : Fin 2) g
      (fun x c ↦ by simp [Function.update]) a t).rsIntegral_eq
  rw [expRSApprox_def, show (fun r ↦ spikeNoise r ω) =
      fun r ↦ spikeBaseField r ω - spikeBaseField ![r 0, -r 0] ω from rfl,
    rsIntegral_sub_right hex1 hex2, hzero2, sub_zero]
  obtain ⟨hsm, hmp⟩ := hasContMixedPartialsOn_spikeBaseField ω a t
  have hg_cont : ContinuousOn g (hyperrect (a ⊓ t) (a ⊔ t)) :=
    (Real.continuous_exp.comp (continuous_finset_sum_err Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i))).continuousOn
  rw [rsIntegral_eq_orientedIntegral_mul_mixedPartial hg_cont hsm]
  have hat : ∀ i : Fin 2, a i ≤ t i := fun i ↦ by fin_cases i <;> assumption
  rw [orientationSign_of_le (fun i _ ↦ hat i), one_mul, inf_eq_left.mpr hat, sup_eq_right.mpr hat]
  have hmeas_at : MeasurableSet (hyperrect a t) := by rw [hyperrect_def]; exact measurableSet_Icc
  have hcongr_int : ∫ r in hyperrect a t,
      g r * mixedPartial Finset.univ (fun x ↦ spikeBaseField x ω) r =
        ∫ r in hyperrect a t, Real.exp (r 0 + r 1) * H₂ ω (r 0) (r 1) := by
    refine setIntegral_congr_fun hmeas_at fun r hr ↦ ?_
    rw [show g r = Real.exp (r 0 + r 1) by simp [g, Fin.sum_univ_two],
      hmp r (by rwa [inf_eq_left.mpr hat, sup_eq_right.mpr hat])]
  rw [hcongr_int]
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he_mp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  let S : Set (ℝ × ℝ) := Set.Icc (-s) (t 0) ×ˢ Set.Icc (-s) (t 1)
  have hpre : e ⁻¹' S = hyperrect a t := by
    ext r; simp only [e, S, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      MeasurableEquiv.finTwoArrow_apply, mem_hyperrect_iff, a]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (p.1 + p.2) * H₂ ω p.1 p.2
  have hcont_F : Continuous F :=
    (Real.continuous_exp.comp (continuous_fst.add continuous_snd)).mul (continuous_H₂ ω)
  have hint_prod : IntegrableOn F S := hcont_F.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  rw [← hpre, show (∫ r in e ⁻¹' S, Real.exp (r 0 + r 1) * H₂ ω (r 0) (r 1)) =
      ∫ r in e ⁻¹' S, F (e r) from rfl,
    he_mp.setIntegral_preimage_emb e.measurableEmbedding F S]
  rw [Measure.volume_eq_prod] at hint_prod
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
  have hiter : ∫ u₁ in Set.Icc (-s) (t 0), ∫ u₂ in Set.Icc (-s) (t 1), F (u₁, u₂) =
      ∫ u₁ in (-s)..t 0, ∫ u₂ in (-s)..t 1, Real.exp (u₁ + u₂) * H₂ ω u₁ u₂ := by
    rw [intervalIntegral.integral_of_le hs0, integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun u₁ _ ↦ ?_
    rw [intervalIntegral.integral_of_le hs1, integral_Icc_eq_integral_Ioc]
  rw [hiter]
  have hibp : ∀ u₁ : ℝ, ∫ u₂ in (-s)..t 1, Real.exp (u₁ + u₂) * H₂ ω u₁ u₂ =
      (Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1) -
        Real.exp (u₁ - s) * spikeDensity ω u₁ (-s)) -
        ∫ u₂ in (-s)..t 1, Real.exp (u₁ + u₂) * spikeDensity ω u₁ u₂ := fun u₁ ↦ by
    have hu : ∀ x ∈ Set.uIcc (-s) (t 1),
        HasDerivAt (fun y : ℝ ↦ Real.exp (u₁ + y)) (Real.exp (u₁ + x)) x := fun x _ ↦ by
      simpa using ((hasDerivAt_id x).const_add u₁).exp
    have hv : ∀ x ∈ Set.uIcc (-s) (t 1),
        HasDerivAt (fun y ↦ spikeDensity ω u₁ y) (H₂ ω u₁ x) x := fun x _ ↦
      hasDerivAt_spikeDensity_snd ω u₁ x
    simpa [sub_eq_add_neg] using intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((Real.continuous_exp.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      (((continuous_H₂ ω).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hibp]
  have hc1 : Continuous fun u₁ : ℝ ↦ Real.exp (u₁ + t 1) * spikeDensity ω u₁ (t 1) :=
    (Real.continuous_exp.comp (continuous_id.add continuous_const)).mul
      ((continuous_spikeDensity ω).comp (continuous_id.prodMk continuous_const))
  have hc2 : Continuous fun u₁ : ℝ ↦ Real.exp (u₁ - s) * spikeDensity ω u₁ (-s) :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      ((continuous_spikeDensity ω).comp (continuous_id.prodMk continuous_const))
  have hc3 : Continuous fun u₁ : ℝ ↦ ∫ u₂ in (-s)..t 1, Real.exp (u₁ + u₂) * spikeDensity ω u₁ u₂ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((Real.continuous_exp.comp (continuous_fst.add continuous_snd)).mul
        (continuous_spikeDensity ω))
      (-s) (t 1)
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub]
  · exact hc1.intervalIntegrable _ _
  · exact hc2.intervalIntegrable _ _
  · exact (hc1.sub hc2).intervalIntegrable _ _
  · exact hc3.intervalIntegrable _ _

end GThetaContinuityField

end Papers.arxiv_2511_11110

end
