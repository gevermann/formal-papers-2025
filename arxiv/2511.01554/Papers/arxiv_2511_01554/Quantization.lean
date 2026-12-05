module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Kapoor, Yash Bhisikar, Benjamin
   Freed, Jan Peters, Mingfei Sun, "Learning what to say and how precisely: Efficient
   Communication via Differentiable Discrete Communication Learning", arXiv:2511.01554 (v1),
   https://arxiv.org/abs/2511.01554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Kernel.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Unbounded DDCL Quantization Procedure and Deterministic Properties

Formalizes the unbounded Differentiable Discrete Communication Learning (DDCL) stochastic
quantization and reconstruction mechanism, its periodic error structure, two-interval bin
decomposition, local constancy vs. reparameterized derivative structure, partially observable
Markov games with communication, and deterministic fake quantization.

## Main declarations

- `Papers.«arxiv-2511.01554».UniformQuantizerGrid`: uniform partition of `ℝ` into half-open bins
  `[offset + m * step, offset + (m + 1) * step)` of width `step > 0` with midpoints
  `offset + (m + 1 / 2) * step`.
- `Papers.«arxiv-2511.01554».nearestGrid`, `Papers.«arxiv-2511.01554».truncGrid`: canonical
  nearest-grid-point (`m = ⌊z' / δ + 1 / 2⌋`, `C(m) = m * δ`) and floor-truncation
  (`m = ⌊z' / δ⌋`, `C(m) = (m + 1 / 2) * δ`) grid specializations.
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.quantError_periodic`: `step`-periodicity of the
  quantization error `u ↦ C(m(u)) - u`.
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.existsUnique_latticeHit_Ioc`: unique integer
  grid-point hit in `(z - step / 2, z + step / 2]` for any error level `y ∈ (-step / 2, step / 2]`.
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.twoBin_partition_bounds`,
  `Papers.«arxiv-2511.01554».UniformQuantizerGrid.quantizeIndex_add_lt_split`: exact two-bin
  splitting of `[z - step / 2, z + step / 2)` into adjacent quantization intervals `m_a` and
  `m_a + 1`.
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.hasDerivAt_reconstruct_zero`,
  `Papers.«arxiv-2511.01554».hasDerivAt_reparameterizedReconstruct`: zero pointwise derivative of
  the raw quantized channel vs. unit derivative `∂(z + e) / ∂z = 1` of the reparameterized path.
- `Papers.«arxiv-2511.01554».vecQuantizeIndex`, `Papers.«arxiv-2511.01554».vecReconstruct`,
  `Papers.«arxiv-2511.01554».vecQuantError`: coordinatewise vector quantization on
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2511.01554».POMGWithCommunication`,
  `Papers.«arxiv-2511.01554».POMGWithCommunication.augmentedObs`,
  `Papers.«arxiv-2511.01554».POMGWithCommunication.commJointAction`,
  `Papers.«arxiv-2511.01554».fakeQuantize`, `Papers.«arxiv-2511.01554».fakeQuantizeScale`,
  `Papers.«arxiv-2511.01554».fakeQuantizeZeroPoint`: partially observable Markov game with
  broadcast communication augmentation and deterministic fake quantization baseline.

## Source correspondence

- `arXiv:2511.01554v1` (`iclr2026_conference.tex`):
  - Section 2.1 (`\label{sec:preliminaries}`, lines 137–142): `POMGWithCommunication`,
    `POMGWithCommunication.IsCooperative`, `POMGWithCommunication.augmentedObs`,
    `POMGWithCommunication.commJointAction`.
  - Section 2.2 & Appendix A.1 (`\label{sec:quantization_procedure}`, Figure 3
    `\label{fig:DDCL_Proc}`): `UniformQuantizerGrid`, `nearestGrid`, `truncGrid`,
    `hasDerivAt_reconstruct_zero`, `reparameterizedReconstruct`,
    `hasDerivAt_reparameterizedReconstruct`, `vecQuantizeIndex`, `vecReconstruct`, `vecQuantError`.
  - Proof of Theorem A.1 (`\label{thm:error_independence_via_geometric_interpretation}`, Steps 1–3):
    `reconstruct_sub_eq_quantError`, `quantError_periodic`, `existsUnique_latticeHit_Ioc`.
  - Proof of Theorem A.2 (`\label{thm:error_independence_via_formal_proof}`, two-message split):
    `twoBin_partition_bounds`, `quantizeIndex_add_lt_split`, `twoBin_cut_mem_Ioc`.
  - Appendix F (`\label{app:quantization}`, Algorithm 1 `\label{alg:fake_quantization_simplified}`):
    `fakeQuantizeRawMin`, `fakeQuantizeRawMax`, `fakeQuantizeMinVal`, `fakeQuantizeMaxVal`,
    `fakeQuantizeScale`, `fakeQuantizeZeroPoint`, `fakeQuantize`, `fakeQuantize_apply`,
    `fakeQuantize_scale_pos`, `fakeQuantize_mem_Icc`, `fakeQuantize_const_apply_eq`,
    `fakeQuantize_unitPair`.

## Formalization notes

In `arXiv:2511.01554v1` (`iclr2026_conference.tex:355-358`, Section A.1), Eq. (2) states
`m = ⌊z' / δ + 1 / 2⌋` while line 358 writes `C(m) = (m + 1 / 2) * δ` instead of `m * δ` (the
midpoint of `[(m - 1 / 2) * δ, (m + 1 / 2) * δ)`), whereas line 445 uses `m = ⌊z' / δ⌋` with
`C(m) = (m + 1 / 2) * δ`. `UniformQuantizerGrid` pairs each partition with its true bin midpoint
(instantiated by both `nearestGrid` and `truncGrid`), and `ErrataAndChecks.lean` records a
compiling counterexample to the mismatched pairing; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_01554

open MeasureTheory ProbabilityTheory Set

/-- A uniform scalar quantization grid partitioning `ℝ` into half-open bins
`[offset + m * step, offset + (m + 1) * step)` of positive width `step`. -/
@[ext]
structure UniformQuantizerGrid where
  /-- Quantization bin width `δ > 0`. -/
  step : ℝ
  /-- Grid origin `b : ℝ` (lower endpoint of bin `0`). -/
  offset : ℝ
  /-- Positivity of the quantization bin width `δ`. -/
  step_pos : 0 < step

namespace UniformQuantizerGrid

/-- Lower endpoint `L(m) = offset + m * step` of quantization bin `m : ℤ`. -/
def binLower (g : UniformQuantizerGrid) (m : ℤ) : ℝ :=
  g.offset + (m : ℝ) * g.step

/-- Upper endpoint `U(m) = offset + (m + 1) * step` of quantization bin `m : ℤ`. -/
def binUpper (g : UniformQuantizerGrid) (m : ℤ) : ℝ :=
  g.offset + ((m : ℝ) + 1) * g.step

/-- Center `C(m) = offset + (m + 1 / 2) * step` of quantization bin `m : ℤ`. -/
def binCenter (g : UniformQuantizerGrid) (m : ℤ) : ℝ :=
  g.offset + ((m : ℝ) + 1 / 2) * g.step

/-- Discrete integer message `m = ⌊(z' - offset) / step⌋` assigned to noisy signal `z'`. -/
def quantizeIndex (g : UniformQuantizerGrid) (z' : ℝ) : ℤ :=
  ⌊(z' - g.offset) / g.step⌋

/-- Receiver signal reconstruction `ẑ = C(quantizeIndex (z + ε)) - ε` from signal `z` and
shared dither noise `ε`. -/
def reconstruct (g : UniformQuantizerGrid) (z ε : ℝ) : ℝ :=
  g.binCenter (g.quantizeIndex (z + ε)) - ε

/-- Quantization error `C(quantizeIndex u) - u` as a function of the noisy signal `u = z + ε`. -/
def quantError (g : UniformQuantizerGrid) (u : ℝ) : ℝ :=
  g.binCenter (g.quantizeIndex u) - u

/-- Definitional unfolding of `binLower`. -/
theorem binLower_def (g : UniformQuantizerGrid) (m : ℤ) :
    g.binLower m = g.offset + (m : ℝ) * g.step := by rfl

/-- Definitional unfolding of `binUpper`. -/
theorem binUpper_def (g : UniformQuantizerGrid) (m : ℤ) :
    g.binUpper m = g.offset + ((m : ℝ) + 1) * g.step := by rfl

/-- Definitional unfolding of `binCenter`. -/
theorem binCenter_def (g : UniformQuantizerGrid) (m : ℤ) :
    g.binCenter m = g.offset + ((m : ℝ) + 1 / 2) * g.step := by rfl

/-- Definitional unfolding of `quantizeIndex`. -/
theorem quantizeIndex_def (g : UniformQuantizerGrid) (z' : ℝ) :
    g.quantizeIndex z' = ⌊(z' - g.offset) / g.step⌋ := by rfl

/-- Definitional unfolding of `reconstruct`. -/
theorem reconstruct_def (g : UniformQuantizerGrid) (z ε : ℝ) :
    g.reconstruct z ε = g.binCenter (g.quantizeIndex (z + ε)) - ε := by rfl

/-- Definitional unfolding of `quantError`. -/
theorem quantError_def (g : UniformQuantizerGrid) (u : ℝ) :
    g.quantError u = g.binCenter (g.quantizeIndex u) - u := by rfl

/-- Borel measurability of `binCenter`. -/
@[fun_prop]
theorem measurable_binCenter (g : UniformQuantizerGrid) : Measurable g.binCenter := by
  unfold binCenter
  fun_prop

/-- Borel measurability of `quantizeIndex`. -/
@[fun_prop]
theorem measurable_quantizeIndex (g : UniformQuantizerGrid) : Measurable g.quantizeIndex := by
  unfold quantizeIndex
  exact Measurable.floor (by fun_prop)

/-- Borel measurability of `quantError`. -/
@[fun_prop]
theorem measurable_quantError (g : UniformQuantizerGrid) : Measurable g.quantError := by
  have hbc : Measurable g.binCenter := g.measurable_binCenter
  have hqi : Measurable g.quantizeIndex := g.measurable_quantizeIndex
  unfold quantError
  exact (hbc.comp hqi).sub measurable_id

/-- Joint Borel measurability of `(z, ε) ↦ reconstruct g z ε`. -/
@[fun_prop]
theorem measurable_reconstruct_uncurry (g : UniformQuantizerGrid) :
    Measurable (fun p : ℝ × ℝ ↦ g.reconstruct p.1 p.2) := by
  have hbc : Measurable g.binCenter := g.measurable_binCenter
  have hqi : Measurable g.quantizeIndex := g.measurable_quantizeIndex
  unfold reconstruct
  exact (hbc.comp (hqi.comp (measurable_fst.add measurable_snd))).sub measurable_snd

@[simp]
theorem binUpper_sub_binLower (g : UniformQuantizerGrid) (m : ℤ) :
    g.binUpper m - g.binLower m = g.step := by
  simp only [binUpper, binLower]
  ring

@[simp]
theorem binLower_add_one (g : UniformQuantizerGrid) (m : ℤ) :
    g.binLower (m + 1) = g.binUpper m := by
  simp only [binLower, binUpper, Int.cast_add, Int.cast_one]

@[simp]
theorem binCenter_add_one (g : UniformQuantizerGrid) (m : ℤ) :
    g.binCenter (m + 1) = g.binCenter m + g.step := by
  simp only [binCenter, Int.cast_add, Int.cast_one]
  ring

/-- Each bin center is the arithmetic midpoint of its lower and upper endpoints. -/
theorem binCenter_eq_midpoint (g : UniformQuantizerGrid) (m : ℤ) :
    g.binCenter m = (g.binLower m + g.binUpper m) / 2 := by
  simp only [binCenter, binLower, binUpper]
  ring

/-- Distance from a bin's lower endpoint to its center is `step / 2`. -/
theorem binCenter_sub_binLower (g : UniformQuantizerGrid) (m : ℤ) :
    g.binCenter m - g.binLower m = g.step / 2 := by
  simp only [binCenter, binLower]
  ring

/-- Distance from a bin's center to its upper endpoint is `step / 2`. -/
theorem binUpper_sub_binCenter (g : UniformQuantizerGrid) (m : ℤ) :
    g.binUpper m - g.binCenter m = g.step / 2 := by
  simp only [binUpper, binCenter]
  ring

/-- Message `m` is selected if and only if `L(m) ≤ z' < U(m)`. -/
@[simp]
theorem quantizeIndex_eq_iff (g : UniformQuantizerGrid) (z' : ℝ) (m : ℤ) :
    g.quantizeIndex z' = m ↔ g.binLower m ≤ z' ∧ z' < g.binUpper m := by
  have hδ : 0 < g.step := g.step_pos
  simp only [quantizeIndex, binLower, binUpper, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

/-- The reconstruction error `e = ẑ - z` equals `C(m) - z'`, depending only on the noisy signal
`z' = z + ε`. -/
@[simp]
theorem reconstruct_sub_eq_quantError (g : UniformQuantizerGrid) (z ε : ℝ) :
    g.reconstruct z ε - z = g.quantError (z + ε) := by
  simp only [reconstruct, quantError]
  ring

/-- Rearranged reconstruction identity `ẑ = z + quantError (z + ε)`. -/
theorem reconstruct_eq_add_quantError (g : UniformQuantizerGrid) (z ε : ℝ) :
    g.reconstruct z ε = z + g.quantError (z + ε) := by
  linarith [g.reconstruct_sub_eq_quantError z ε]

/-- The quantization error `u ↦ C(m(u)) - u` is `step`-periodic on `ℝ`. -/
theorem quantError_periodic (g : UniformQuantizerGrid) :
    Function.Periodic g.quantError g.step := by
  intro u
  have hδ : g.step ≠ 0 := g.step_pos.ne'
  have hdiv : (u + g.step - g.offset) / g.step = (u - g.offset) / g.step + 1 := by
    field_simp
    ring
  simp only [quantError, quantizeIndex, binCenter, hdiv, Int.floor_add_one, Int.cast_add,
    Int.cast_one]
  ring

/-- Integer-multiple shift invariance of `quantError`:
`quantError (u + k * step) = quantError u`. -/
@[simp]
theorem quantError_add_int_mul_step (g : UniformQuantizerGrid) (u : ℝ) (k : ℤ) :
    g.quantError (u + (k : ℝ) * g.step) = g.quantError u :=
  g.quantError_periodic.int_mul k u

/-- The quantization error always lies in `(-step / 2, step / 2]`. -/
theorem quantError_mem_Ioc (g : UniformQuantizerGrid) (u : ℝ) :
    g.quantError u ∈ Ioc (-g.step / 2) (g.step / 2) := by
  set m := g.quantizeIndex u
  have hm : g.binLower m ≤ u ∧ u < g.binUpper m := (g.quantizeIndex_eq_iff u m).mp rfl
  have hlow : g.binCenter m - g.step / 2 ≤ u := by
    linarith [g.binCenter_sub_binLower m]
  have hhigh : u < g.binCenter m + g.step / 2 := by
    linarith [g.binUpper_sub_binCenter m]
  simp only [quantError, mem_Ioc]
  exact ⟨by linarith, by linarith⟩

/-- On any bin `[L(m), U(m))`, `quantError u = C(m) - u`. -/
theorem quantError_eq_of_mem_bin (g : UniformQuantizerGrid) (m : ℤ) {u : ℝ}
    (hu : u ∈ Ico (g.binLower m) (g.binUpper m)) :
    g.quantError u = g.binCenter m - u := by
  have hm : g.quantizeIndex u = m := (g.quantizeIndex_eq_iff u m).mpr hu
  simp only [quantError, hm]

/-- On the base interval `[offset, offset + step)`, `quantizeIndex` vanishes and the error is
affine: `quantError u = offset + step / 2 - u`. -/
theorem quantError_eq_on_baseBin (g : UniformQuantizerGrid) {u : ℝ}
    (hu : u ∈ Ico g.offset (g.offset + g.step)) :
    g.quantError u = g.offset + g.step / 2 - u := by
  have hm : g.quantizeIndex u = 0 := by
    rw [g.quantizeIndex_eq_iff]
    simp only [binLower, binUpper, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    exact hu
  simp only [quantError, hm, binCenter, Int.cast_zero, zero_add]
  ring

/-- Geometric lattice intersection: for any signal `z : ℝ` and any error value `y : ℝ` (in
particular any `y ∈ (-step / 2, step / 2]`), there exists a unique integer `k : ℤ` such that the
shifted lattice point `C(k) - y` lies in `(z - step / 2, z + step / 2]`. -/
theorem existsUnique_latticeHit_Ioc (g : UniformQuantizerGrid) (z y : ℝ) :
    ∃! k : ℤ, g.binCenter k - y ∈ Ioc (z - g.step / 2) (z + g.step / 2) := by
  have hδ : 0 < g.step := g.step_pos
  have hmem : ∀ k : ℤ,
      g.binCenter k - y ∈ Ioc (z - g.step / 2) (z + g.step / 2) ↔
        (z - g.offset + y) / g.step - 1 < (k : ℝ) ∧
          (k : ℝ) ≤ (z - g.offset + y) / g.step := by
    intro k
    simp only [binCenter, mem_Ioc]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨?_, ?_⟩
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ]; linarith
      · rw [le_div_iff₀ hδ]; linarith
    · rintro ⟨h₁, h₂⟩
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ] at h₁
      rw [le_div_iff₀ hδ] at h₂
      exact ⟨by linarith, by linarith⟩
  refine ⟨⌊(z - g.offset + y) / g.step⌋, ?_, ?_⟩
  · dsimp only
    rw [hmem]
    exact ⟨Int.sub_one_lt_floor _, Int.floor_le _⟩
  · intro k hk
    rw [hmem] at hk
    exact (Int.floor_eq_iff.mpr ⟨hk.2, by linarith [hk.1]⟩).symm

/-- Two-message interval cover: for any `z : ℝ`, the support interval `[z - step / 2, z + step / 2)`
is covered by at most two adjacent quantization bins `m_a` and `m_a + 1`, where
`m_a = quantizeIndex (z - step / 2)`. -/
theorem twoBin_partition_bounds (g : UniformQuantizerGrid) (z : ℝ) :
    let ma := g.quantizeIndex (z - g.step / 2)
    let mb := ma + 1
    g.binLower ma ≤ z - g.step / 2 ∧
      z - g.step / 2 < g.binUpper ma ∧
      g.binUpper ma = g.binLower mb ∧
      g.binLower mb ≤ z + g.step / 2 ∧
      z + g.step / 2 < g.binUpper mb := by
  intro ma mb
  have hma : g.binLower ma ≤ z - g.step / 2 ∧ z - g.step / 2 < g.binUpper ma :=
    (g.quantizeIndex_eq_iff (z - g.step / 2) ma).mp rfl
  have hlink : g.binUpper ma = g.binLower mb := (g.binLower_add_one ma).symm
  have hwidth_a : g.binUpper ma - g.binLower ma = g.step := g.binUpper_sub_binLower ma
  have hwidth_b : g.binUpper mb - g.binLower mb = g.step := g.binUpper_sub_binLower mb
  refine ⟨hma.1, hma.2, hlink, ?_, ?_⟩
  · linarith
  · linarith

/-- The cut point `U(m_a) - z` splitting the dither interval `[-step / 2, step / 2)` lies in
`(-step / 2, step / 2]` and equals `C(m_a) - z + step / 2`. -/
theorem twoBin_cut_mem_Ioc (g : UniformQuantizerGrid) (z : ℝ) :
    let ma := g.quantizeIndex (z - g.step / 2)
    g.binUpper ma - z = g.binCenter ma - z + g.step / 2 ∧
      g.binUpper ma - z ∈ Ioc (-g.step / 2) (g.step / 2) := by
  intro ma
  obtain ⟨hma_low, hma_high, _, _, _⟩ := g.twoBin_partition_bounds z
  have hwidth_a : g.binUpper ma - g.binLower ma = g.step := g.binUpper_sub_binLower ma
  have huc : g.binUpper ma - g.binCenter ma = g.step / 2 := g.binUpper_sub_binCenter ma
  refine ⟨by linarith, ?_⟩
  rw [mem_Ioc]
  exact ⟨by linarith, by linarith⟩

/-- Piecewise message selection: for `ε ∈ [-step / 2, step / 2)`, `quantizeIndex (z + ε)` equals
`m_a` when `ε < U(m_a) - z` and `m_a + 1` when `U(m_a) - z ≤ ε`. -/
theorem quantizeIndex_add_lt_split (g : UniformQuantizerGrid) (z ε : ℝ)
    (hε : ε ∈ Ico (-g.step / 2) (g.step / 2)) :
    let ma := g.quantizeIndex (z - g.step / 2)
    (ε < g.binUpper ma - z → g.quantizeIndex (z + ε) = ma) ∧
      (g.binUpper ma - z ≤ ε → g.quantizeIndex (z + ε) = ma + 1) := by
  intro ma
  obtain ⟨hma_low, _, hlink, _, hmb_high⟩ := g.twoBin_partition_bounds z
  rw [mem_Ico] at hε
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · rw [g.quantizeIndex_eq_iff]
    exact ⟨by linarith, by linarith⟩
  · rw [g.quantizeIndex_eq_iff]
    exact ⟨by linarith, by linarith⟩

/-- For any fixed dither realization `ε` such that `z + ε` is not a bin boundary, the forward
quantized map `x ↦ reconstruct g x ε` is locally constant and hence has pointwise derivative `0`
at `z`. -/
theorem hasDerivAt_reconstruct_zero (g : UniformQuantizerGrid) (z ε : ℝ)
    (hnot : ∀ k : ℤ, z + ε ≠ g.binLower k) :
    HasDerivAt (fun x ↦ g.reconstruct x ε) 0 z := by
  set m := g.quantizeIndex (z + ε)
  have hm : g.binLower m ≤ z + ε ∧ z + ε < g.binUpper m :=
    (g.quantizeIndex_eq_iff (z + ε) m).mp rfl
  have hlt : g.binLower m < z + ε := lt_of_le_of_ne hm.1 (Ne.symm (hnot m))
  have hopen : IsOpen {x : ℝ | g.binLower m < x + ε ∧ x + ε < g.binUpper m} :=
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
      (isOpen_lt (continuous_id.add continuous_const) continuous_const)
  have hev : (fun x ↦ g.reconstruct x ε) =ᶠ[nhds z] fun _ ↦ g.binCenter m - ε := by
    filter_upwards [hopen.mem_nhds ⟨hlt, hm.2⟩] with x hx
    have hxm : g.quantizeIndex (x + ε) = m :=
      (g.quantizeIndex_eq_iff (x + ε) m).mpr ⟨hx.1.le, hx.2⟩
    simp only [reconstruct, hxm]
  exact (hasDerivAt_const z (g.binCenter m - ε)).congr_of_eventuallyEq hev

end UniformQuantizerGrid

/-- Reparameterized additive-noise channel `ẑ = z + e`, which has the same conditional law as
`reconstruct` when `e` is uniformly distributed on `(-δ / 2, δ / 2)` independently of `z`. -/
def reparameterizedReconstruct (z e : ℝ) : ℝ := z + e

@[simp]
theorem reparameterizedReconstruct_apply (z e : ℝ) :
    reparameterizedReconstruct z e = z + e := by rfl

/-- Along the reparameterized path `ẑ(z, e) = z + e` with independent error `e`, the partial
derivative `∂ẑ / ∂z` is identically `1`. -/
theorem hasDerivAt_reparameterizedReconstruct (z e : ℝ) :
    HasDerivAt (fun x ↦ reparameterizedReconstruct x e) 1 z := by
  simpa [reparameterizedReconstruct] using (hasDerivAt_id z).add_const e

/-- Canonical nearest-grid-point DDCL quantizer (`m = ⌊z' / δ + 1 / 2⌋`, `C(m) = m * δ`),
corresponding to grid offset `offset = -δ / 2`. -/
def nearestGrid (δ : ℝ) (hδ : 0 < δ) : UniformQuantizerGrid where
  step := δ
  offset := -δ / 2
  step_pos := hδ

@[simp]
theorem nearestGrid_step (δ : ℝ) (hδ : 0 < δ) :
    (nearestGrid δ hδ).step = δ := by rfl

@[simp]
theorem nearestGrid_offset (δ : ℝ) (hδ : 0 < δ) :
    (nearestGrid δ hδ).offset = -δ / 2 := by rfl

@[simp]
theorem nearestGrid_quantizeIndex (δ : ℝ) (hδ : 0 < δ) (z' : ℝ) :
    (nearestGrid δ hδ).quantizeIndex z' = ⌊z' / δ + 1 / 2⌋ := by
  have hne : δ ≠ 0 := hδ.ne'
  simp only [UniformQuantizerGrid.quantizeIndex, nearestGrid]
  congr 1
  field_simp
  ring

@[simp]
theorem nearestGrid_binCenter (δ : ℝ) (hδ : 0 < δ) (m : ℤ) :
    (nearestGrid δ hδ).binCenter m = (m : ℝ) * δ := by
  simp only [UniformQuantizerGrid.binCenter, nearestGrid]
  ring

/-- Canonical floor-truncation DDCL quantizer (`m = ⌊z' / δ⌋`, `C(m) = (m + 1 / 2) * δ`),
corresponding to grid offset `offset = 0`. -/
def truncGrid (δ : ℝ) (hδ : 0 < δ) : UniformQuantizerGrid where
  step := δ
  offset := 0
  step_pos := hδ

@[simp]
theorem truncGrid_step (δ : ℝ) (hδ : 0 < δ) :
    (truncGrid δ hδ).step = δ := by rfl

@[simp]
theorem truncGrid_offset (δ : ℝ) (hδ : 0 < δ) :
    (truncGrid δ hδ).offset = 0 := by rfl

@[simp]
theorem truncGrid_quantizeIndex (δ : ℝ) (hδ : 0 < δ) (z' : ℝ) :
    (truncGrid δ hδ).quantizeIndex z' = ⌊z' / δ⌋ := by
  simp only [UniformQuantizerGrid.quantizeIndex, truncGrid, sub_zero]

@[simp]
theorem truncGrid_binCenter (δ : ℝ) (hδ : 0 < δ) (m : ℤ) :
    (truncGrid δ hδ).binCenter m = ((m : ℝ) + 1 / 2) * δ := by
  simp only [UniformQuantizerGrid.binCenter, truncGrid, zero_add]

/-- Coordinatewise discrete message vector `m ∈ Fin d → ℤ` for a `d`-dimensional signal
`z ∈ EuclideanSpace ℝ (Fin d)` perturbed by `ε ∈ EuclideanSpace ℝ (Fin d)`. -/
def vecQuantizeIndex (g : UniformQuantizerGrid) {d : ℕ}
    (z ε : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun k ↦ g.quantizeIndex (z k + ε k)

/-- Coordinatewise reconstructed vector `ẑ ∈ EuclideanSpace ℝ (Fin d)`. -/
def vecReconstruct (g : UniformQuantizerGrid) {d : ℕ}
    (z ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ g.reconstruct (z k) (ε k)

/-- Coordinatewise reconstruction error vector `e = ẑ - z ∈ EuclideanSpace ℝ (Fin d)`. -/
def vecQuantError (g : UniformQuantizerGrid) {d : ℕ}
    (z ε : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  vecReconstruct g z ε - z

@[simp]
theorem vecQuantizeIndex_apply (g : UniformQuantizerGrid) {d : ℕ}
    (z ε : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    vecQuantizeIndex g z ε k = g.quantizeIndex (z k + ε k) := by rfl

@[simp]
theorem vecReconstruct_apply (g : UniformQuantizerGrid) {d : ℕ}
    (z ε : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    vecReconstruct g z ε k = g.reconstruct (z k) (ε k) := by rfl

@[simp]
theorem vecQuantError_apply (g : UniformQuantizerGrid) {d : ℕ}
    (z ε : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    vecQuantError g z ε k = g.quantError (z k + ε k) := by
  simp only [vecQuantError, PiLp.sub_apply, vecReconstruct_apply,
    UniformQuantizerGrid.reconstruct_sub_eq_quantError]

/-- Borel measurability of `(z, ε) ↦ vecQuantError g z ε` on `EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
theorem measurable_vecQuantError_uncurry (g : UniformQuantizerGrid) {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      vecQuantError g p.1 p.2) := by
  have hqe : Measurable g.quantError := g.measurable_quantError
  have hcoord : ∀ k : Fin d,
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g.quantError (p.1.ofLp k + p.2.ofLp k)) := by
    intro k
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.1.ofLp k) :=
      (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp measurable_fst)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        p.2.ofLp k) :=
      (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp measurable_snd)
    exact hqe.comp (h1.add h2)
  have hfn : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      vecQuantError g p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun k ↦ g.quantError (p.1.ofLp k + p.2.ofLp k)) := by
    funext p
    ext k
    exact vecQuantError_apply g p.1 p.2 k
  rw [hfn]
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr hcoord)

/-- Partially Observable Markov Game with Communication `G = (S, {A^i}, {R^i}, P, {O^i}, γ)` with
`N` agents, Markov transition kernel `P`, per-agent observation Markov kernels `O^i`, reward
functions `R^i`, and discount factor `γ ∈ [0, 1)`. -/
structure POMGWithCommunication (N : ℕ) where
  /-- Global environment state space `S`. -/
  State : Type*
  /-- Measurable structure on `State`. -/
  [measurableState : MeasurableSpace State]
  /-- Per-agent action spaces `A^i`. -/
  Action : Fin N → Type*
  /-- Measurable structure on each agent's action space. -/
  [measurableAction : ∀ i, MeasurableSpace (Action i)]
  /-- Per-agent private observation spaces `O^i`. -/
  Observation : Fin N → Type*
  /-- Measurable structure on each agent's observation space. -/
  [measurableObservation : ∀ i, MeasurableSpace (Observation i)]
  /-- State transition Markov kernel `P(· | s_t, a_t)`. -/
  transition : Kernel (State × (∀ i, Action i)) State
  /-- Proof that `transition` is a Markov kernel. -/
  [isMarkov_transition : IsMarkovKernel transition]
  /-- Private partial observation emission kernels `O^i(· | s_t)`. -/
  obsKernel : ∀ i : Fin N, Kernel State (Observation i)
  /-- Proof that each `obsKernel i` is a Markov kernel. -/
  [isMarkov_obsKernel : ∀ i, IsMarkovKernel (obsKernel i)]
  /-- Per-agent reward function `R^i(s, a)`. -/
  reward : Fin N → State → (∀ i, Action i) → ℝ
  /-- Discount factor `γ ∈ [0, 1)`. -/
  discount : ℝ
  /-- Lower bound `0 ≤ γ`. -/
  discount_nonneg : 0 ≤ discount
  /-- Upper bound `γ < 1`. -/
  discount_lt_one : discount < 1

attribute [scoped instance] POMGWithCommunication.measurableState
  POMGWithCommunication.measurableAction POMGWithCommunication.measurableObservation
  POMGWithCommunication.isMarkov_transition POMGWithCommunication.isMarkov_obsKernel

/-- A cooperative partially observable Markov game shares a common reward function `R^i = R`
across all agents `i`. -/
def POMGWithCommunication.IsCooperative {N : ℕ} (G : POMGWithCommunication N) : Prop :=
  ∃ commonReward : G.State → (∀ i, G.Action i) → ℝ,
    ∀ i : Fin N, G.reward i = commonReward

@[simp]
theorem POMGWithCommunication.isCooperative_iff {N : ℕ} (G : POMGWithCommunication N) :
    G.IsCooperative ↔
      ∃ commonReward : G.State → (∀ i, G.Action i) → ℝ,
        ∀ i : Fin N, G.reward i = commonReward := by rfl

/-- Augmented observation `(o_t^j, fun i ↦ enc i (o_t^i))` formed by receiving agent `j` after each
agent `i` generates and broadcasts a message from its private observation `o_t^i`. -/
def POMGWithCommunication.augmentedObs {N : ℕ} (G : POMGWithCommunication N)
    {Msg : Fin N → Type*} (enc : ∀ i : Fin N, G.Observation i → Msg i)
    (obs : ∀ i : Fin N, G.Observation i) (j : Fin N) :
    G.Observation j × (∀ i : Fin N, Msg i) :=
  (obs j, fun i ↦ enc i (obs i))

/-- Definitional unfolding of `POMGWithCommunication.augmentedObs`. -/
theorem POMGWithCommunication.augmentedObs_def {N : ℕ} (G : POMGWithCommunication N)
    {Msg : Fin N → Type*} (enc : ∀ i : Fin N, G.Observation i → Msg i)
    (obs : ∀ i : Fin N, G.Observation i) (j : Fin N) :
    G.augmentedObs enc obs j = (obs j, fun i ↦ enc i (obs i)) := by rfl

@[simp]
theorem POMGWithCommunication.augmentedObs_fst {N : ℕ} (G : POMGWithCommunication N)
    {Msg : Fin N → Type*} (enc : ∀ i : Fin N, G.Observation i → Msg i)
    (obs : ∀ i : Fin N, G.Observation i) (j : Fin N) :
    (G.augmentedObs enc obs j).1 = obs j := by rfl

@[simp]
theorem POMGWithCommunication.augmentedObs_snd {N : ℕ} (G : POMGWithCommunication N)
    {Msg : Fin N → Type*} (enc : ∀ i : Fin N, G.Observation i → Msg i)
    (obs : ∀ i : Fin N, G.Observation i) (j i : Fin N) :
    (G.augmentedObs enc obs j).2 i = enc i (obs i) := by rfl

/-- Joint action selected by decentralized agent policies `π` acting on broadcast-augmented
observations `G.augmentedObs enc obs`. -/
def POMGWithCommunication.commJointAction {N : ℕ} (G : POMGWithCommunication N)
    {Msg : Fin N → Type*} (enc : ∀ i : Fin N, G.Observation i → Msg i)
    (π : ∀ j : Fin N, (G.Observation j × (∀ i : Fin N, Msg i)) → G.Action j)
    (obs : ∀ i : Fin N, G.Observation i) : ∀ j : Fin N, G.Action j :=
  fun j ↦ π j (G.augmentedObs enc obs j)

@[simp]
theorem POMGWithCommunication.commJointAction_apply {N : ℕ} (G : POMGWithCommunication N)
    {Msg : Fin N → Type*} (enc : ∀ i : Fin N, G.Observation i → Msg i)
    (π : ∀ j : Fin N, (G.Observation j × (∀ i : Fin N, Msg i)) → G.Action j)
    (obs : ∀ i : Fin N, G.Observation i) (j : Fin N) :
    G.commJointAction enc π obs j = π j (G.augmentedObs enc obs j) := by rfl

/-- Minimum entry `min(x)` of a nonempty finite tensor `x : Fin n → ℝ` (`n ≥ 1`). -/
def fakeQuantizeRawMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- Maximum entry `max(x)` of a nonempty finite tensor `x : Fin n → ℝ` (`n ≥ 1`). -/
def fakeQuantizeRawMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- Definitional unfolding of `fakeQuantizeRawMin`. -/
theorem fakeQuantizeRawMin_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    fakeQuantizeRawMin hn x = Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- Definitional unfolding of `fakeQuantizeRawMax`. -/
theorem fakeQuantizeRawMax_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    fakeQuantizeRawMax hn x = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- Adjusted lower range endpoint `minVal` in `B`-bit fake quantization, subtracting `1 / 100`
when `min(x) = max(x)` to prevent division by zero. -/
def fakeQuantizeMinVal {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  if fakeQuantizeRawMin hn x = fakeQuantizeRawMax hn x then
    fakeQuantizeRawMin hn x - 1 / 100
  else
    fakeQuantizeRawMin hn x

/-- Adjusted upper range endpoint `maxVal` in `B`-bit fake quantization, adding `1 / 100` when
`min(x) = max(x)` to prevent division by zero. -/
def fakeQuantizeMaxVal {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  if fakeQuantizeRawMin hn x = fakeQuantizeRawMax hn x then
    fakeQuantizeRawMax hn x + 1 / 100
  else
    fakeQuantizeRawMax hn x

/-- Definitional unfolding of `fakeQuantizeMinVal`. -/
theorem fakeQuantizeMinVal_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    fakeQuantizeMinVal hn x =
      if fakeQuantizeRawMin hn x = fakeQuantizeRawMax hn x then
        fakeQuantizeRawMin hn x - 1 / 100
      else
        fakeQuantizeRawMin hn x := by rfl

/-- Definitional unfolding of `fakeQuantizeMaxVal`. -/
theorem fakeQuantizeMaxVal_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    fakeQuantizeMaxVal hn x =
      if fakeQuantizeRawMin hn x = fakeQuantizeRawMax hn x then
        fakeQuantizeRawMax hn x + 1 / 100
      else
        fakeQuantizeRawMax hn x := by rfl

/-- Step scale `(maxVal - minVal) / (2 ^ B - 1)` of `B`-bit fake quantization. -/
def fakeQuantizeScale {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) : ℝ :=
  (fakeQuantizeMaxVal hn x - fakeQuantizeMinVal hn x) / ((2 ^ B - 1 : ℕ) : ℝ)

/-- Integer-rounded zero-point `round(-minVal / scale)` of `B`-bit fake quantization. -/
def fakeQuantizeZeroPoint {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) : ℝ :=
  ((round (-fakeQuantizeMinVal hn x / fakeQuantizeScale hn B x) : ℤ) : ℝ)

/-- Definitional unfolding of `fakeQuantizeScale`. -/
theorem fakeQuantizeScale_def {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) :
    fakeQuantizeScale hn B x =
      (fakeQuantizeMaxVal hn x - fakeQuantizeMinVal hn x) / ((2 ^ B - 1 : ℕ) : ℝ) := by rfl

/-- Definitional unfolding of `fakeQuantizeZeroPoint`. -/
theorem fakeQuantizeZeroPoint_def {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) :
    fakeQuantizeZeroPoint hn B x =
      ((round (-fakeQuantizeMinVal hn x / fakeQuantizeScale hn B x) : ℤ) : ℝ) := by rfl

/-- Deterministic `B`-bit uniform affine fake quantization-dequantization operator on a nonempty
finite tensor `x : Fin n → ℝ` (`n ≥ 1`). -/
def fakeQuantize {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  let qMax : ℝ := ((2 ^ B - 1 : ℕ) : ℝ)
  let scale : ℝ := fakeQuantizeScale hn B x
  let zeroPoint : ℝ := fakeQuantizeZeroPoint hn B x
  fun i ↦
    let scaled : ℝ := x i / scale + zeroPoint
    let rounded : ℝ := ((round scaled : ℤ) : ℝ)
    let clamped : ℝ := max 0 (min qMax rounded)
    (clamped - zeroPoint) * scale

/-- Unapplied definitional unfolding of `fakeQuantize`. -/
theorem fakeQuantize_def {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) :
    fakeQuantize hn B x =
      fun i ↦
        (max 0 (min ((2 ^ B - 1 : ℕ) : ℝ)
          ((round (x i / fakeQuantizeScale hn B x + fakeQuantizeZeroPoint hn B x) : ℤ) : ℝ)) -
            fakeQuantizeZeroPoint hn B x) * fakeQuantizeScale hn B x := by rfl

/-- Coordinatewise evaluation of `fakeQuantize`. -/
@[simp]
theorem fakeQuantize_apply {n : ℕ} (hn : 0 < n) (B : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    fakeQuantize hn B x i =
      (max 0 (min ((2 ^ B - 1 : ℕ) : ℝ)
        ((round (x i / fakeQuantizeScale hn B x + fakeQuantizeZeroPoint hn B x) : ℤ) : ℝ)) -
          fakeQuantizeZeroPoint hn B x) * fakeQuantizeScale hn B x := by rfl

/-- For `B ≥ 1`, the adjusted tensor range `[fakeQuantizeMinVal, fakeQuantizeMaxVal]` has strictly
positive width, so `0 < fakeQuantizeScale hn B x`. -/
theorem fakeQuantize_scale_pos {n : ℕ} (hn : 0 < n) {B : ℕ} (hB : 1 ≤ B) (x : Fin n → ℝ) :
    0 < fakeQuantizeScale hn B x := by
  have hle : fakeQuantizeRawMin hn x ≤ fakeQuantizeRawMax hn x :=
    (Finset.inf'_le x (Finset.mem_univ ⟨0, hn⟩)).trans
      (Finset.le_sup' x (Finset.mem_univ ⟨0, hn⟩))
  have hdiff : 0 < fakeQuantizeMaxVal hn x - fakeQuantizeMinVal hn x := by
    rw [fakeQuantizeMaxVal_def, fakeQuantizeMinVal_def]
    by_cases heq : fakeQuantizeRawMin hn x = fakeQuantizeRawMax hn x
    · simp only [heq, ↓reduceIte]
      norm_num
    · have hlt : fakeQuantizeRawMin hn x < fakeQuantizeRawMax hn x := lt_of_le_of_ne hle heq
      simp only [heq, ↓reduceIte]
      linarith
  have hpow : 1 < 2 ^ B := Nat.one_lt_two_pow (by omega)
  have hq : (0 : ℝ) < ((2 ^ B - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega : 0 < 2 ^ B - 1)
  rw [fakeQuantizeScale_def]
  exact div_pos hdiff hq

/-- Every dequantized coordinate produced by `fakeQuantize` lies inside the clamped interval
`[-zeroPoint * scale, (qMax - zeroPoint) * scale]`. -/
theorem fakeQuantize_mem_Icc {n : ℕ} (hn : 0 < n) {B : ℕ} (hB : 1 ≤ B) (x : Fin n → ℝ)
    (i : Fin n) :
    fakeQuantize hn B x i ∈
      Icc (-fakeQuantizeZeroPoint hn B x * fakeQuantizeScale hn B x)
        ((((2 ^ B - 1 : ℕ) : ℝ) - fakeQuantizeZeroPoint hn B x) * fakeQuantizeScale hn B x) := by
  have hscale : 0 < fakeQuantizeScale hn B x := fakeQuantize_scale_pos hn hB x
  have hq : (0 : ℝ) ≤ ((2 ^ B - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  set rounded : ℝ :=
    ((round (x i / fakeQuantizeScale hn B x + fakeQuantizeZeroPoint hn B x) : ℤ) : ℝ)
  set clamped : ℝ := max 0 (min ((2 ^ B - 1 : ℕ) : ℝ) rounded)
  have hc0 : 0 ≤ clamped := le_max_left 0 _
  have hcq : clamped ≤ ((2 ^ B - 1 : ℕ) : ℝ) := max_le hq (min_le_left _ rounded)
  rw [fakeQuantize_apply, mem_Icc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- On any constant tensor `fun _ ↦ c`, `fakeQuantize` produces identical values across all
coordinates while keeping `fakeQuantizeScale` strictly positive via the `± 1 / 100` guard. -/
theorem fakeQuantize_const_apply_eq {n : ℕ} (hn : 0 < n) (B : ℕ) (c : ℝ) (i j : Fin n) :
    fakeQuantize hn B (fun _ ↦ c) i = fakeQuantize hn B (fun _ ↦ c) j := by
  simp only [fakeQuantize_apply]

/-- On the non-constant binary endpoint tensor `![0, 1] : Fin 2 → ℝ`, `B`-bit fake quantization
(`B ≥ 1`) reconstructs both endpoints `0` and `1` without error. -/
theorem fakeQuantize_unitPair {B : ℕ} (hB : 1 ≤ B) :
    fakeQuantize Nat.two_pos B ![0, 1] 0 = 0 ∧
      fakeQuantize Nat.two_pos B ![0, 1] 1 = 1 := by
  have hpow : 1 < 2 ^ B := Nat.one_lt_two_pow (by omega)
  set qNat : ℕ := 2 ^ B - 1
  have hqPos : (0 : ℝ) < (qNat : ℝ) := Nat.cast_pos.mpr (by omega : 0 < qNat)
  have hqNe : (qNat : ℝ) ≠ 0 := hqPos.ne'
  have hmin_raw : fakeQuantizeRawMin Nat.two_pos ![0, 1] = 0 := by
    rw [fakeQuantizeRawMin_def]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · simpa using Finset.inf'_le (![0, 1] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2))
    · fin_cases i <;> norm_num
  have hmax_raw : fakeQuantizeRawMax Nat.two_pos ![0, 1] = 1 := by
    rw [fakeQuantizeRawMax_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using Finset.le_sup' (![0, 1] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2))
  have hmin : fakeQuantizeMinVal Nat.two_pos ![0, 1] = 0 := by
    rw [fakeQuantizeMinVal_def, hmin_raw, hmax_raw]; norm_num
  have hmax : fakeQuantizeMaxVal Nat.two_pos ![0, 1] = 1 := by
    rw [fakeQuantizeMaxVal_def, hmin_raw, hmax_raw]; norm_num
  have hscale : fakeQuantizeScale Nat.two_pos B ![0, 1] = 1 / (qNat : ℝ) := by
    rw [fakeQuantizeScale_def, hmin, hmax]; ring
  have hzp : fakeQuantizeZeroPoint Nat.two_pos B ![0, 1] = 0 := by
    rw [fakeQuantizeZeroPoint_def, hmin, neg_zero, zero_div, round_zero, Int.cast_zero]
  constructor
  · rw [fakeQuantize_apply, hscale, hzp]
    simp [qNat]
  · rw [fakeQuantize_apply, hscale, hzp]
    have hdiv : (1 : ℝ) / (1 / (qNat : ℝ)) + 0 = ((qNat : ℤ) : ℝ) := by
      rw [one_div_one_div, add_zero, Int.cast_natCast]
    have hexpr : (![0, 1] : Fin 2 → ℝ) 1 = 1 := rfl
    rw [hexpr, hdiv, round_intCast, Int.cast_natCast]
    simp only [qNat, min_self, max_eq_right hqPos.le, sub_zero]
    exact mul_one_div_cancel hqNe

end Papers.arxiv_2511_01554
