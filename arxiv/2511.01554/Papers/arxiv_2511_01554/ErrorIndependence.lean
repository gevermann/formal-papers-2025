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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2511_01554.Quantization
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.ConditionalProbability

/-!
# Statistical Independence of DDCL Reconstruction Error

Establishes that for any `g : UniformQuantizerGrid`, any random signal `Z`, and any independent
dither `ε` uniformly distributed on `(-g.step / 2, g.step / 2)`, the reconstruction error
`e = g.reconstruct Z ε - Z` is uniformly distributed on `(-g.step / 2, g.step / 2)` and
statistically independent of `Z`. Both proofs in the source are formalized independently
(geometric lattice-intersection via `existsUnique_latticeHit_Ioc`, and analytical two-bin
marginalization via `twoBin_cut_mem_Ioc` and `quantizeIndex_add_lt_split`), followed by
product-measure random-signal independence, moments, conditional unbiasedness, reparameterized
gradient propagation, and the `d`-dimensional `EuclideanSpace` extension.

## Main declarations

- `Papers.«arxiv-2511.01554».isUniform_Ioo_iff_hasLaw_uniformMeasure`,
  `Papers.«arxiv-2511.01554».isUniform_Ioc_iff_hasLaw_uniformMeasure`,
  `Papers.«arxiv-2511.01554».isUniform_Icc_iff_hasLaw_uniformMeasure`: interval `pdf.IsUniform`
  equivalences with `TauCeti.Probability.uniformMeasure`.
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.map_reconstruct_error_geometric`,
  `Papers.«arxiv-2511.01554».UniformQuantizerGrid.map_reconstruct_error_twoBin`: independent
  geometric and analytical two-bin proofs of uniform error pushforward law for fixed `z : ℝ`.
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.reconstructError_isUniform`,
  `Papers.«arxiv-2511.01554».UniformQuantizerGrid.reconstructError_indepFun_signal`:
  random-signal uniformity and statistical independence `e ⟂ᵢ[P] Z` (with `nearestGrid` and
  `truncGrid` specializations).
- `Papers.«arxiv-2511.01554».UniformQuantizerGrid.integral_reconstructError_eq_zero`,
  `Papers.«arxiv-2511.01554».UniformQuantizerGrid.condExp_reconstruct_eq_signal`,
  `Papers.«arxiv-2511.01554».UniformQuantizerGrid.variance_reconstructError`,
  `Papers.«arxiv-2511.01554».UniformQuantizerGrid.hasDerivAt_expected_reconstruct_comp`:
  moments, conditional expectation, and unbiased differentiation under the expectation.
- `Papers.«arxiv-2511.01554».vecQuantError_hasLaw`,
  `Papers.«arxiv-2511.01554».vecQuantError_indepFun_signal`: multidimensional vector extension.

## Source correspondence

- `arXiv:2511.01554v1` (`iclr2026_conference.tex`):
  - Section 2.2 & Section 4 (`\label{sec:approach}`, Figure 3 `\label{fig:DDCL_Proc}`):
    `hasLaw_reconstruct_eq_reparameterized`, `hasDerivAt_expected_reconstruct_comp`,
    `integral_reconstructError_eq_zero`, `integral_reconstruct_fixed`,
    `integral_reconstruct_eq_signal`, `condExp_reconstruct_eq_signal`, `variance_reconstructError`,
    `vecQuantError_hasLaw`, `vecQuantError_coord_isUniform`, `vecQuantError_iIndepFun_coord`,
    `vecQuantError_indepFun_signal`.
  - Appendix A, Theorem A.1 (`\label{thm:error_independence_via_geometric_interpretation}`,
    lines 374–491, Eq. 6 line 477): `shifted_eq_point_prob_zero`,
    `volume_quantError_preimage_geometric`, `map_reconstruct_error_geometric`,
    `hasLaw_quantError_geometric`, `isUniform_reconstruct_error_fixed_geometric`,
    `reconstructError_isUniform`, `reconstructError_hasLaw_uniformMeasure`,
    `reconstructError_indepFun_signal`, `nearestGrid_reconstructError_isUniform`,
    `nearestGrid_reconstructError_indepFun_signal`, `truncGrid_reconstructError_isUniform`,
    `truncGrid_reconstructError_indepFun_signal`.
  - Appendix A, Theorem A.2 (`\label{thm:error_independence_via_formal_proof}`, lines 565–634):
    `twoBin_lower_measure`, `twoBin_upper_measure`, `map_reconstruct_error_twoBin`,
    `reconstructError_isUniform_twoBin`, `reconstructError_indepFun_signal_twoBin` (mapping the
    lower and upper dither sub-intervals `[-δ / 2, U(m_a) - z)` and `[U(m_a) - z, δ / 2)` onto the
    adjacent error intervals `(-δ / 2, C(m_a) - z + δ / 2]` and `(C(m_a) - z + δ / 2, δ / 2]`).

## Formalization notes

See `README.md#formalization-notes` regarding the Section A.1
(`iclr2026_conference.tex:355-358`) bin-center pairing referenced by Theorem A.1, resolved here by
proving Theorems A.1 and A.2 for any `UniformQuantizerGrid` and specializing to both `nearestGrid`
and `truncGrid`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_01554

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

private lemma volume_preimage_sub_left (c : ℝ) (S : Set ℝ) :
    volume ((fun u : ℝ ↦ c - u) ⁻¹' S) = volume S := by
  have hfn : (fun u : ℝ ↦ c - u) ⁻¹' S =
      (fun u : ℝ ↦ (-1 : ℝ) * u) ⁻¹' ((fun x ↦ c + x) ⁻¹' S) := by
    ext u; simp only [mem_preimage]; ring_nf
  rw [hfn, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
    measure_preimage_add volume c]
  norm_num

private lemma volume_Ico_sub_mem {l r c : ℝ} {f : ℝ → ℝ} (A : Set ℝ)
    (hf : ∀ ε ∈ Ico l r, f ε = c - ε) :
    volume {ε ∈ Ico l r | f ε ∈ A} = volume (A ∩ Ioc (c - r) (c - l)) := by
  have hpre : {ε ∈ Ico l r | f ε ∈ A} = (fun ε ↦ c - ε) ⁻¹' (A ∩ Ioc (c - r) (c - l)) := by
    ext ε; simp only [mem_ofPred_eq, mem_Ico, mem_preimage, mem_inter_iff, mem_Ioc]
    refine ⟨fun ⟨hε, hA⟩ ↦ ⟨hf ε hε ▸ hA, by linarith [hε.2], by linarith [hε.1]⟩,
      fun ⟨hA, h1, h2⟩ ↦ ?_⟩
    have hε : ε ∈ Ico l r := ⟨by linarith, by linarith⟩
    exact ⟨hε, (hf ε hε).symm ▸ hA⟩
  rw [hpre, volume_preimage_sub_left]

private lemma measurable_reparameterizedReconstruct (z : ℝ) :
    Measurable (reparameterizedReconstruct z) := by
  rw [funext (reparameterizedReconstruct_apply z)]; fun_prop

/-! ### Uniform Interval Equivalence Bridge -/

/-- Conditioning Lebesgue measure on `(a, b]` coincides with `uniformMeasure a b`. -/
theorem cond_volume_Ioc_eq_uniformMeasure (a b : ℝ) :
    ProbabilityTheory.cond (volume : Measure ℝ) (Ioc a b) = uniformMeasure a b := by
  rw [ProbabilityTheory.cond, Real.volume_Ioc, ← uniformMeasure_eq_smul]

/-- Conditioning Lebesgue measure on `(a, b)` coincides with `uniformMeasure a b`. -/
theorem cond_volume_Ioo_eq_uniformMeasure (a b : ℝ) :
    ProbabilityTheory.cond (volume : Measure ℝ) (Ioo a b) = uniformMeasure a b := by
  rw [cond_congr_ae Ioo_ae_eq_Ioc, cond_volume_Ioc_eq_uniformMeasure]

/-- Conditioning Lebesgue measure on `[a, b)` coincides with `uniformMeasure a b`. -/
theorem cond_volume_Ico_eq_uniformMeasure (a b : ℝ) :
    ProbabilityTheory.cond (volume : Measure ℝ) (Ico a b) = uniformMeasure a b := by
  rw [cond_congr_ae Ico_ae_eq_Ioc, cond_volume_Ioc_eq_uniformMeasure]

/-- Conditioning Lebesgue measure on `[a, b]` coincides with `uniformMeasure a b`. -/
theorem cond_volume_Icc_eq_uniformMeasure (a b : ℝ) :
    ProbabilityTheory.cond (volume : Measure ℝ) (Icc a b) = uniformMeasure a b := by
  rw [cond_congr_ae Ioc_ae_eq_Icc.symm, cond_volume_Ioc_eq_uniformMeasure]

section IntervalBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a b : ℝ}

/-- Uniformity of `X` on `(a, b]` is equivalent to `HasLaw` with `uniformMeasure a b`. -/
theorem isUniform_Ioc_iff_hasLaw_uniformMeasure :
    pdf.IsUniform X (Ioc a b) P volume ↔ HasLaw X (uniformMeasure a b) P := by
  rw [pdf.IsUniform, cond_volume_Ioc_eq_uniformMeasure]

/-- Uniformity of `X` on `(a, b)` is equivalent to `HasLaw` with `uniformMeasure a b`. -/
theorem isUniform_Ioo_iff_hasLaw_uniformMeasure :
    pdf.IsUniform X (Ioo a b) P volume ↔ HasLaw X (uniformMeasure a b) P := by
  rw [pdf.IsUniform, cond_volume_Ioo_eq_uniformMeasure]

/-- Uniformity of `X` on `[a, b)` is equivalent to `HasLaw` with `uniformMeasure a b`. -/
theorem isUniform_Ico_iff_hasLaw_uniformMeasure :
    pdf.IsUniform X (Ico a b) P volume ↔ HasLaw X (uniformMeasure a b) P := by
  rw [pdf.IsUniform, cond_volume_Ico_eq_uniformMeasure]

/-- Uniformity of `X` on `[a, b]` is equivalent to `HasLaw` with `uniformMeasure a b`. -/
theorem isUniform_Icc_iff_hasLaw_uniformMeasure :
    pdf.IsUniform X (Icc a b) P volume ↔ HasLaw X (uniformMeasure a b) P := by
  rw [pdf.IsUniform, cond_volume_Icc_eq_uniformMeasure]

end IntervalBridge

namespace UniformQuantizerGrid

private lemma half_neg_lt_half (g : UniformQuantizerGrid) : -g.step / 2 < g.step / 2 := by
  linarith [g.step_pos]

private lemma isProbabilityMeasure_ditherLaw (g : UniformQuantizerGrid) :
    IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
  isProbabilityMeasure_uniformMeasure g.half_neg_lt_half

private lemma isProbabilityMeasure_of_isUniform_dither (g : UniformQuantizerGrid)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → ℝ}
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) :
    IsProbabilityMeasure P := by
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  exact (isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε).isProbabilityMeasure

private lemma measurable_reconstructError_uncurry (g : UniformQuantizerGrid) :
    Measurable (fun p : ℝ × ℝ ↦ g.reconstruct p.1 p.2 - p.1) := by fun_prop

/-! ### Geometric Lattice-Intersection Proof for Fixed Signal -/

/-- Under any uniform dither law on `(-step / 2, step / 2)`, the probability that `z + ε` hits any
fixed point `s : ℝ` is zero. -/
theorem shifted_eq_point_prob_zero (g : UniformQuantizerGrid) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : Ω → ℝ}
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (z s : ℝ) :
    P {ω | z + ε ω = s} = 0 := by
  have hLaw := isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε
  have hset : {ω | z + ε ω = s} = {ω | ε ω = s - z} := by
    ext ω; simp only [mem_ofPred_eq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hset, hLaw.measure_eq (measurableSet_singleton (s - z))]
  change uniformMeasure (-g.step / 2) (g.step / 2) {s - z} = 0
  rw [uniformMeasure_apply]
  simp [measure_mono_null inter_subset_left (measure_singleton (s - z))]

/-- Lattice preimage measure identity via unique grid-point intersection: for any `z : ℝ` and
measurable `A ⊆ ℝ`, `volume {x ∈ (-step / 2, step / 2] | quantError (z + x) ∈ A}` equals
`volume (A ∩ (-step / 2, step / 2])`. -/
theorem volume_quantError_preimage_geometric (g : UniformQuantizerGrid) (z : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    volume {x ∈ Ioc (-g.step / 2) (g.step / 2) | g.quantError (z + x) ∈ A} =
      volume (A ∩ Ioc (-g.step / 2) (g.step / 2)) := by
  set I_z : Set ℝ := Ioc (z - g.step / 2) (z + g.step / 2)
  set I_0 : Set ℝ := Ioc (-g.step / 2) (g.step / 2)
  have hshift : {x ∈ I_0 | g.quantError (z + x) ∈ A} =
      (fun x ↦ z + x) ⁻¹' {u ∈ I_z | g.quantError u ∈ A} := by
    ext x; simp only [I_0, I_z, mem_ofPred_eq, mem_preimage, mem_Ioc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
  rw [hshift, measure_preimage_add volume z]
  let U : ℤ → Set ℝ := fun k ↦ {u ∈ I_z | g.quantizeIndex u = k ∧ g.quantError u ∈ A}
  let V : ℤ → Set ℝ := fun k ↦ {y ∈ A ∩ I_0 | g.binCenter k - y ∈ I_z}
  have hU_meas : ∀ k : ℤ, MeasurableSet (U k) := fun k ↦
    measurableSet_Ioc.inter
      ((g.measurable_quantizeIndex (measurableSet_singleton k)).inter (g.measurable_quantError hA))
  have hV_meas : ∀ k : ℤ, MeasurableSet (V k) := fun k ↦
    (hA.inter measurableSet_Ioc).inter
      ((by fun_prop : Measurable fun y ↦ g.binCenter k - y) measurableSet_Ioc)
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := fun i j hij ↦
    Set.disjoint_left.mpr fun u hui huj ↦ hij (hui.2.1.symm.trans huj.2.1)
  have hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j) := fun i j hij ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦
      hij ((g.existsUnique_latticeHit_Ioc z y).unique hyi.2 hyj.2)
  have hU_union : (⋃ k : ℤ, U k) = {u ∈ I_z | g.quantError u ∈ A} := by
    ext u; simp only [mem_iUnion, U, mem_ofPred_eq]
    exact ⟨fun ⟨_, hu, _, hq⟩ ↦ ⟨hu, hq⟩, fun ⟨hu, hq⟩ ↦ ⟨g.quantizeIndex u, hu, rfl, hq⟩⟩
  have hV_union : (⋃ k : ℤ, V k) = A ∩ I_0 := by
    ext y; simp only [mem_iUnion, V, mem_ofPred_eq]
    exact ⟨fun ⟨_, hy, _⟩ ↦ hy,
      fun hy ↦ let ⟨k, hk, _⟩ := g.existsUnique_latticeHit_Ioc z y; ⟨k, hy, hk⟩⟩
  have hUV_vol : ∀ k : ℤ, volume (U k) = volume (V k) := fun k ↦ by
    have hpre : U k = (fun u ↦ g.binCenter k - u) ⁻¹' V k := by
      ext u; simp only [U, V, I_0, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_Ioc]
      constructor
      · rintro ⟨huI, hqk, hqA⟩
        have hqe : g.quantError u = g.binCenter k - u := by rw [g.quantError_def, hqk]
        have hmem : g.quantError u ∈ Ioc (-g.step / 2) (g.step / 2) := g.quantError_mem_Ioc u
        rw [hqe, mem_Ioc] at hmem; rw [hqe] at hqA
        exact ⟨⟨hqA, hmem⟩, by simpa [sub_sub_cancel] using huI⟩
      · rintro ⟨⟨hyA, hy1, hy2⟩, huI⟩
        rw [sub_sub_cancel] at huI
        have hlow : g.binLower k ≤ u := by linarith [g.binCenter_sub_binLower k]
        have hhigh : u < g.binUpper k := by linarith [g.binUpper_sub_binCenter k]
        exact ⟨huI, (g.quantizeIndex_eq_iff u k).mpr ⟨hlow, hhigh⟩,
          (g.quantError_eq_of_mem_bin k ⟨hlow, hhigh⟩).symm ▸ hyA⟩
    rw [hpre, volume_preimage_sub_left]
  rw [← hU_union, ← hV_union, measure_iUnion hU_disj hU_meas, measure_iUnion hV_disj hV_meas]
  exact tsum_congr hUV_vol

/-- Geometric pushforward law identity: for any fixed `z : ℝ`, `ε ↦ reconstruct g z ε - z`
preserves `uniformMeasure (-step / 2) (step / 2)`. -/
theorem map_reconstruct_error_geometric (g : UniformQuantizerGrid) (z : ℝ) :
    (uniformMeasure (-g.step / 2) (g.step / 2)).map (fun ε ↦ g.reconstruct z ε - z) =
      uniformMeasure (-g.step / 2) (g.step / 2) := by
  have hm : Measurable (fun ε : ℝ ↦ g.reconstruct z ε - z) :=
    g.measurable_reconstructError_uncurry.comp (measurable_const.prodMk measurable_id)
  ext A hA
  rw [Measure.map_apply hm hA, uniformMeasure_apply, uniformMeasure_apply]
  congr 1
  have hset : (fun ε ↦ g.reconstruct z ε - z) ⁻¹' A ∩ Ioc (-g.step / 2) (g.step / 2) =
      {x ∈ Ioc (-g.step / 2) (g.step / 2) | g.quantError (z + x) ∈ A} := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, g.reconstruct_sub_eq_quantError]
    exact and_comm
  rw [hset, g.volume_quantError_preimage_geometric z hA]

/-- For any fixed `z : ℝ`, `x ↦ quantError g (z + x)` has law
`uniformMeasure (-step / 2) (step / 2)` under `uniformMeasure (-step / 2) (step / 2)`. -/
theorem hasLaw_quantError_geometric (g : UniformQuantizerGrid) (z : ℝ) :
    HasLaw (fun x ↦ g.quantError (z + x))
      (uniformMeasure (-g.step / 2) (g.step / 2))
      (uniformMeasure (-g.step / 2) (g.step / 2)) where
  aemeasurable := (by fun_prop : Measurable fun x : ℝ ↦ g.quantError (z + x)).aemeasurable
  map_eq := by
    simpa only [g.reconstruct_sub_eq_quantError] using g.map_reconstruct_error_geometric z

/-- Geometric fixed-signal uniformity: if `ε` is uniform on `(-step / 2, step / 2)`, then
`reconstruct g z (ε ·) - z` is uniform on `(-step / 2, step / 2)`. -/
theorem isUniform_reconstruct_error_fixed_geometric (g : UniformQuantizerGrid) (z : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ε : Ω → ℝ}
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) :
    pdf.IsUniform (fun ω ↦ g.reconstruct z (ε ω) - z) (Ioo (-g.step / 2) (g.step / 2)) P := by
  rw [isUniform_Ioo_iff_hasLaw_uniformMeasure] at hε ⊢
  exact (MeasurePreserving.mk
    (g.measurable_reconstructError_uncurry.comp (measurable_const.prodMk measurable_id))
    (g.map_reconstruct_error_geometric z)).fun_comp_hasLaw hε

/-! ### Analytical Two-Bin Marginalization Proof for Fixed Signal -/

/-- Lower-bin Lebesgue measure contribution: on `[-step / 2, U(m_a) - z)`, message `m_a` is
selected and `ε ↦ reconstruct g z ε - z` maps Lebesgue measure onto
`(-step / 2, C(m_a) - z + step / 2]`. -/
theorem twoBin_lower_measure (g : UniformQuantizerGrid) (z : ℝ) (A : Set ℝ) :
    let ma := g.quantizeIndex (z - g.step / 2)
    volume {ε ∈ Ico (-g.step / 2) (g.binUpper ma - z) | g.reconstruct z ε - z ∈ A} =
      volume (A ∩ Ioc (-g.step / 2) (g.binCenter ma - z + g.step / 2)) := by
  intro ma
  obtain ⟨_, hcut_mem⟩ := g.twoBin_cut_mem_Ioc z
  rw [volume_Ico_sub_mem (c := g.binCenter ma - z) A fun ε hε ↦ by
    rw [g.reconstruct_def, (g.quantizeIndex_add_lt_split z ε ⟨hε.1, hε.2.trans_le hcut_mem.2⟩).1
      hε.2]
    ring]
  have h1 : g.binCenter ma - z - (g.binUpper ma - z) = -g.step / 2 := by
    linarith [g.binUpper_sub_binCenter ma]
  have h2 : g.binCenter ma - z - -g.step / 2 = g.binCenter ma - z + g.step / 2 := by ring
  rw [h1, h2]

/-- Upper-bin Lebesgue measure contribution: on `[U(m_a) - z, step / 2)`, message `m_a + 1` is
selected and `ε ↦ reconstruct g z ε - z` maps Lebesgue measure onto
`(C(m_a) - z + step / 2, step / 2]`. -/
theorem twoBin_upper_measure (g : UniformQuantizerGrid) (z : ℝ) (A : Set ℝ) :
    let ma := g.quantizeIndex (z - g.step / 2)
    volume {ε ∈ Ico (g.binUpper ma - z) (g.step / 2) | g.reconstruct z ε - z ∈ A} =
      volume (A ∩ Ioc (g.binCenter ma - z + g.step / 2) (g.step / 2)) := by
  intro ma
  obtain ⟨_, hcut_mem⟩ := g.twoBin_cut_mem_Ioc z
  rw [volume_Ico_sub_mem (c := g.binCenter (ma + 1) - z) A fun ε hε ↦ by
    rw [g.reconstruct_def,
      (g.quantizeIndex_add_lt_split z ε ⟨hcut_mem.1.le.trans hε.1, hε.2⟩).2 hε.1]
    ring]
  have h1 : g.binCenter (ma + 1) - z - g.step / 2 = g.binCenter ma - z + g.step / 2 := by
    linarith [g.binCenter_add_one ma]
  have h2 : g.binCenter (ma + 1) - z - (g.binUpper ma - z) = g.step / 2 := by
    linarith [g.binCenter_add_one ma, g.binUpper_sub_binCenter ma]
  rw [h1, h2]

/-- Analytical two-bin pushforward law identity: summing the lower-bin and upper-bin measure
contributions proves independently that `ε ↦ reconstruct g z ε - z` preserves
`uniformMeasure (-step / 2) (step / 2)`. -/
theorem map_reconstruct_error_twoBin (g : UniformQuantizerGrid) (z : ℝ) :
    (uniformMeasure (-g.step / 2) (g.step / 2)).map (fun ε ↦ g.reconstruct z ε - z) =
      uniformMeasure (-g.step / 2) (g.step / 2) := by
  have hm : Measurable (fun ε : ℝ ↦ g.reconstruct z ε - z) :=
    g.measurable_reconstructError_uncurry.comp (measurable_const.prodMk measurable_id)
  set ma := g.quantizeIndex (z - g.step / 2)
  obtain ⟨hcut_eq, hcut_mem⟩ := g.twoBin_cut_mem_Ioc z
  rw [mem_Ioc] at hcut_mem
  ext A hA
  rw [Measure.map_apply hm hA, uniformMeasure_apply, uniformMeasure_apply]
  congr 1
  have hae :
      ((fun ε ↦ g.reconstruct z ε - z) ⁻¹' A ∩ Ioc (-g.step / 2) (g.step / 2) : Set ℝ) =ᵐ[volume]
        ((fun ε ↦ g.reconstruct z ε - z) ⁻¹' A ∩ Ico (-g.step / 2) (g.step / 2)) :=
    Filter.EventuallyEqSet.rfl.inter Ico_ae_eq_Ioc.symm
  rw [measure_congr hae]
  set L_in : Set ℝ := {ε ∈ Ico (-g.step / 2) (g.binUpper ma - z) | g.reconstruct z ε - z ∈ A}
  set R_in : Set ℝ := {ε ∈ Ico (g.binUpper ma - z) (g.step / 2) | g.reconstruct z ε - z ∈ A}
  have hin_union : ((fun ε ↦ g.reconstruct z ε - z) ⁻¹' A ∩ Ico (-g.step / 2) (g.step / 2)) =
      L_in ∪ R_in := by
    have hIco := (Ico_union_Ico_eq_Ico hcut_mem.1.le hcut_mem.2).symm
    ext ε; simp only [L_in, R_in, hIco, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq]
    tauto
  have hin_disj : Disjoint L_in R_in :=
    Set.disjoint_left.mpr fun ε hL hR ↦ not_lt_of_ge hR.1.1 hL.1.2
  rw [hin_union, measure_union hin_disj (measurableSet_Ico.inter (hm hA)),
    g.twoBin_lower_measure z A, g.twoBin_upper_measure z A]
  set c := g.binCenter ma - z + g.step / 2
  have hout_disj : Disjoint (A ∩ Ioc (-g.step / 2) c) (A ∩ Ioc c (g.step / 2)) :=
    Set.disjoint_left.mpr fun y hL hR ↦ not_lt_of_ge hL.2.2 hR.2.1
  rw [← measure_union hout_disj (hA.inter measurableSet_Ioc), ← inter_union_distrib_left,
    Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]

end UniformQuantizerGrid

/-! ### Joint Product-Measure Independence Lifting -/

private lemma map_error_prod_eq {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]
    {μ : Measure E} {ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {err : α → E → E} (herr_meas : Measurable fun p : α × E ↦ err p.1 p.2)
    (herr_map : ∀ z : α, μ.map (err z) = μ) :
    (ν.prod μ).map (fun p : α × E ↦ (err p.1 p.2, p.1)) = μ.prod ν := by
  have hΦ : Measurable (fun p : α × E ↦ (err p.1 p.2, p.1)) := herr_meas.prodMk measurable_fst
  have : IsFiniteMeasure ((ν.prod μ).map (fun p : α × E ↦ (err p.1 p.2, p.1))) :=
    Measure.isFiniteMeasure_map (ν.prod μ) _
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hΦ (hs.prod ht), Measure.prod_apply (hΦ (hs.prod ht)), Measure.prod_prod]
  have hslice :
      (fun z : α ↦ μ (Prod.mk z ⁻¹' ((fun p : α × E ↦ (err p.1 p.2, p.1)) ⁻¹' (s ×ˢ t)))) =
        t.indicator (fun _ ↦ μ s) := by
    funext z
    by_cases hz : z ∈ t
    · have hpre : Prod.mk z ⁻¹' ((fun p : α × E ↦ (err p.1 p.2, p.1)) ⁻¹' (s ×ˢ t)) =
          err z ⁻¹' s := by ext x; simp [hz]
      have hm_z : Measurable (err z) := herr_meas.comp (measurable_const.prodMk measurable_id)
      rw [Set.indicator_of_mem hz, hpre, ← Measure.map_apply hm_z hs, herr_map z]
    · have hpre : Prod.mk z ⁻¹' ((fun p : α × E ↦ (err p.1 p.2, p.1)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext x; simp [hz]
      rw [Set.indicator_of_notMem hz, hpre, measure_empty]
  rw [hslice, lintegral_indicator_const ht]

private lemma hasLaw_error_and_signal {Ω E α : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {Z : Ω → α} {ε : Ω → E} {err : α → E → E}
    (hZ : AEMeasurable Z P) (hε : HasLaw ε μ P) (hindep : IndepFun Z ε P)
    (herr_meas : Measurable fun p : α × E ↦ err p.1 p.2)
    (herr_map : ∀ z : α, μ.map (err z) = μ) :
    HasLaw (fun ω ↦ (err (Z ω) (ε ω), Z ω)) (μ.prod (P.map Z)) P := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hZE := (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ) hε).mp hindep
  exact (MeasurePreserving.mk (herr_meas.prodMk measurable_fst)
    (map_error_prod_eq herr_meas herr_map)).fun_comp_hasLaw hZE

namespace UniformQuantizerGrid

section RandomSignal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z ε : Ω → ℝ}

/-- For any random signal `Z` and independent uniform dither `ε` on `(-step / 2, step / 2)`,
`reconstruct g (Z ·) (ε ·) - Z ·` has law `uniformMeasure (-step / 2) (step / 2)`. -/
theorem reconstructError_hasLaw_uniformMeasure (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    HasLaw (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω)
      (uniformMeasure (-g.step / 2) (g.step / 2)) P := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  exact (measurePreserving_fst (μ := uniformMeasure (-g.step / 2) (g.step / 2))
    (ν := P.map Z)).fun_comp_hasLaw (hasLaw_error_and_signal hZ
      (isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε) hindep
      g.measurable_reconstructError_uncurry g.map_reconstruct_error_geometric)

/-- For any random signal `Z` and independent uniform dither `ε` on `(-step / 2, step / 2)`,
`reconstruct g (Z ·) (ε ·) - Z ·` is uniformly distributed on `(-step / 2, step / 2)`. -/
theorem reconstructError_isUniform (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    pdf.IsUniform (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω)
      (Ioo (-g.step / 2) (g.step / 2)) P :=
  isUniform_Ioo_iff_hasLaw_uniformMeasure.mpr
    (g.reconstructError_hasLaw_uniformMeasure hZ hε hindep)

/-- Statistical independence `e ⟂ᵢ[P] Z` between reconstruction error and signal. -/
theorem reconstructError_indepFun_signal (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    IndepFun (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω) Z P := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  exact (indepFun_iff_hasLaw_prodMk_prod
    (g.reconstructError_hasLaw_uniformMeasure hZ hε hindep) (hasLaw_map hZ)).mpr
      (hasLaw_error_and_signal hZ (isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε) hindep
        g.measurable_reconstructError_uncurry g.map_reconstruct_error_geometric)

/-- Analytical two-bin proof that `reconstruct g (Z ·) (ε ·) - Z ·` is uniformly distributed on
`(-step / 2, step / 2)` for any random signal `Z` independent of `ε`, derived directly from
`map_reconstruct_error_twoBin`. -/
theorem reconstructError_isUniform_twoBin (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    pdf.IsUniform (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω)
      (Ioo (-g.step / 2) (g.step / 2)) P := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  exact isUniform_Ioo_iff_hasLaw_uniformMeasure.mpr
    ((measurePreserving_fst (μ := uniformMeasure (-g.step / 2) (g.step / 2))
      (ν := P.map Z)).fun_comp_hasLaw (hasLaw_error_and_signal hZ
        (isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε) hindep
        g.measurable_reconstructError_uncurry g.map_reconstruct_error_twoBin))

/-- Analytical two-bin proof of statistical independence `e ⟂ᵢ[P] Z` between reconstruction error
and signal, derived directly from `map_reconstruct_error_twoBin`. -/
theorem reconstructError_indepFun_signal_twoBin (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    IndepFun (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω) Z P := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  have hE_law := isUniform_Ioo_iff_hasLaw_uniformMeasure.mp
    (g.reconstructError_isUniform_twoBin hZ hε hindep)
  exact (indepFun_iff_hasLaw_prodMk_prod hE_law (hasLaw_map hZ)).mpr
    (hasLaw_error_and_signal hZ (isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε) hindep
      g.measurable_reconstructError_uncurry g.map_reconstruct_error_twoBin)

/-- Integrability of the bounded reconstruction error `reconstruct g (Z ·) (ε ·) - Z ·`. -/
theorem integrable_reconstructError (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    Integrable (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω) P :=
  (g.reconstructError_hasLaw_uniformMeasure hZ hε hindep).integrable
    (integrable_uniformMeasure (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self))

/-- Zero-mean property of the reconstruction error:
`∫ ω, (reconstruct g (Z ω) (ε ω) - Z ω) ∂P = 0`. -/
theorem integral_reconstructError_eq_zero (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    ∫ ω, (g.reconstruct (Z ω) (ε ω) - Z ω) ∂P = 0 := by
  rw [(g.reconstructError_hasLaw_uniformMeasure hZ hε hindep).integral_eq,
    integral_id_uniformMeasure g.half_neg_lt_half]; ring

/-- Unbiased reconstruction of any integrable random signal `Z`:
`∫ ω, reconstruct g (Z ω) (ε ω) ∂P = ∫ ω, Z ω ∂P`. -/
theorem integral_reconstruct_eq_signal (g : UniformQuantizerGrid) (hZ : Integrable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    ∫ ω, g.reconstruct (Z ω) (ε ω) ∂P = ∫ ω, Z ω ∂P := by
  have hdecomp : (fun ω ↦ g.reconstruct (Z ω) (ε ω)) =
      fun ω ↦ (g.reconstruct (Z ω) (ε ω) - Z ω) + Z ω := funext fun _ ↦ by ring
  rw [hdecomp, integral_add (g.integrable_reconstructError hZ.aemeasurable hε hindep) hZ,
    g.integral_reconstructError_eq_zero hZ.aemeasurable hε hindep, zero_add]

/-- Unbiased reconstruction for any deterministic scalar signal `z : ℝ`:
`∫ ω, reconstruct g z (ε ω) ∂P = z`. -/
theorem integral_reconstruct_fixed (g : UniformQuantizerGrid) (z : ℝ)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) :
    ∫ ω, g.reconstruct z (ε ω) ∂P = z := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  rw [g.integral_reconstruct_eq_signal (integrable_const z) hε (indepFun_const_left z ε),
    integral_const, probReal_univ, one_smul]

/-- Conditional unbiasedness given `σ(Z)`: `P[reconstruct g (Z ·) (ε ·) | σ(Z)] =ᵐ[P] Z`. -/
theorem condExp_reconstruct_eq_signal (g : UniformQuantizerGrid) (hZ_meas : Measurable Z)
    (hZ_int : Integrable Z P) (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P)
    (hindep : IndepFun Z ε P) :
    P[fun ω ↦ g.reconstruct (Z ω) (ε ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[P] Z := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  have hmZ := hZ_meas.comap_le
  have : IsFiniteMeasure (P.trim hmZ) := isFiniteMeasure_trim hmZ
  set E : Ω → ℝ := fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω
  have hE_law := g.reconstructError_hasLaw_uniformMeasure hZ_meas.aemeasurable hε hindep
  have hE_int : Integrable E P := g.integrable_reconstructError hZ_meas.aemeasurable hε hindep
  set E' : Ω → ℝ := hE_law.aemeasurable.mk E
  have hEE' : E =ᵐ[P] E' := hE_law.aemeasurable.ae_eq_mk
  have hE'_meas : Measurable E' := hE_law.aemeasurable.measurable_mk
  have hjoint' := (hasLaw_error_and_signal hZ_meas.aemeasurable
    (isUniform_Ioo_iff_hasLaw_uniformMeasure.mp hε) hindep
    g.measurable_reconstructError_uncurry g.map_reconstruct_error_geometric).congr
      (hEE'.symm.prodMk Filter.EventuallyEq.rfl)
  have hindep' : IndepFun E' Z P :=
    (indepFun_iff_hasLaw_prodMk_prod (hE_law.congr hEE'.symm)
      (hasLaw_map hZ_meas.aemeasurable)).mpr hjoint'
  have hcond_E' : P[E' | MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, E' ω ∂P :=
    condExp_indep_eq hE'_meas.comap_le hmZ (Measurable.of_comap_le le_rfl).stronglyMeasurable
      ((IndepFun_iff_Indep E' Z P).mp hindep')
  have hmean_E' : ∫ ω, E' ω ∂P = 0 := by
    rw [← integral_congr_ae hEE']
    exact g.integral_reconstructError_eq_zero hZ_meas.aemeasurable hε hindep
  have hcond_E : P[E | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 :=
    (condExp_congr_ae hEE').trans (hcond_E'.trans (Filter.Eventually.of_forall fun _ ↦ hmean_E'))
  have hcond_Z : P[Z | MeasurableSpace.comap Z inferInstance] = Z :=
    condExp_of_stronglyMeasurable hmZ (Measurable.of_comap_le le_rfl).stronglyMeasurable hZ_int
  have hsum : (fun ω ↦ g.reconstruct (Z ω) (ε ω)) = E + Z := funext fun ω ↦ by
    change g.reconstruct (Z ω) (ε ω) = (g.reconstruct (Z ω) (ε ω) - Z ω) + Z ω; ring
  rw [hsum]
  filter_upwards [condExp_add hE_int hZ_int (MeasurableSpace.comap Z inferInstance), hcond_E]
    with ω hadd h0
  simp [hadd, h0, hcond_Z]

/-- Exact variance `step ^ 2 / 12` of the reconstruction error. -/
theorem variance_reconstructError (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) (hindep : IndepFun Z ε P) :
    variance (fun ω ↦ g.reconstruct (Z ω) (ε ω) - Z ω) P = g.step ^ 2 / 12 := by
  rw [(g.reconstructError_hasLaw_uniformMeasure hZ hε hindep).variance_eq,
    variance_id_uniformMeasure g.half_neg_lt_half]; ring

/-- Distributional reparameterization identity: for fixed `z : ℝ`, `reconstruct g z (ε ·)` has the
same law as `e ↦ reparameterizedReconstruct z e` under `uniformMeasure (-step / 2) (step / 2)`. -/
theorem hasLaw_reconstruct_eq_reparameterized (g : UniformQuantizerGrid) (z : ℝ)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) :
    HasLaw (fun ω ↦ g.reconstruct z (ε ω))
      ((uniformMeasure (-g.step / 2) (g.step / 2)).map (reparameterizedReconstruct z)) P := by
  have : IsProbabilityMeasure P := g.isProbabilityMeasure_of_isUniform_dither hε
  have hcomp := (hasLaw_map (measurable_reparameterizedReconstruct z).aemeasurable).fun_comp
    (g.reconstructError_hasLaw_uniformMeasure aemeasurable_const hε (indepFun_const_left z ε))
  have hfn : (fun ω ↦ reparameterizedReconstruct z (g.reconstruct z (ε ω) - z)) =
      fun ω ↦ g.reconstruct z (ε ω) := funext fun ω ↦ by
    rw [reparameterizedReconstruct_apply]; ring
  rwa [hfn] at hcomp

private lemma integral_comp_reconstruct_eq (g : UniformQuantizerGrid) (z : ℝ)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) {h : ℝ → ℝ} (hh : Continuous h) :
    ∫ ω, h (g.reconstruct z (ε ω)) ∂P =
      ∫ e, h (reparameterizedReconstruct z e) ∂uniformMeasure (-g.step / 2) (g.step / 2) := by
  have hh_aesm : AEStronglyMeasurable h
      ((uniformMeasure (-g.step / 2) (g.step / 2)).map (reparameterizedReconstruct z)) :=
    hh.aestronglyMeasurable
  rw [← integral_map (measurable_reparameterizedReconstruct z).aemeasurable hh_aesm]
  exact (g.hasLaw_reconstruct_eq_reparameterized z hε).integral_comp hh_aesm

/-- Unbiased gradient propagation through expectations: for any `ContDiff ℝ 1` function `f`,
`z ↦ ∫ ω, f (reconstruct g z (ε ω)) ∂P` has derivative `∫ ω, deriv f (reconstruct g z₀ (ε ω)) ∂P`
at every `z₀ : ℝ`. -/
theorem hasDerivAt_expected_reconstruct_comp (g : UniformQuantizerGrid)
    (hε : pdf.IsUniform ε (Ioo (-g.step / 2) (g.step / 2)) P) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ ∫ ω, f (g.reconstruct z (ε ω)) ∂P)
      (∫ ω, deriv f (g.reconstruct z₀ (ε ω)) ∂P) z₀ := by
  set μ_u := uniformMeasure (-g.step / 2) (g.step / 2)
  have hdf_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hrep_cont : ∀ z : ℝ, Continuous (reparameterizedReconstruct z) := fun z ↦ by
    rw [funext (reparameterizedReconstruct_apply z)]; fun_prop
  simp_rw [fun z ↦ g.integral_comp_reconstruct_eq z hε hf.continuous,
    g.integral_comp_reconstruct_eq z₀ hε hdf_cont]
  set K : Set ℝ := Icc (z₀ - 1 - g.step / 2) (z₀ + 1 + g.step / 2)
  obtain ⟨u_max, -, hu_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [g.step_pos]) : K.Nonempty) hdf_cont.norm.continuousOn
  have hs : Icc (z₀ - 1) (z₀ + 1) ∈ nhds z₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ z in nhds z₀,
      AEStronglyMeasurable (fun e ↦ f (reparameterizedReconstruct z e)) μ_u :=
    Filter.Eventually.of_forall fun z ↦ (hf.continuous.comp (hrep_cont z)).aestronglyMeasurable
  have hF_int : Integrable (fun e ↦ f (reparameterizedReconstruct z₀ e)) μ_u :=
    integrable_uniformMeasure
      (((hf.continuous.comp (hrep_cont z₀)).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  have hF'_meas : AEStronglyMeasurable (fun e ↦ deriv f (reparameterizedReconstruct z₀ e)) μ_u :=
    (hdf_cont.comp (hrep_cont z₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ e ∂μ_u, ∀ z ∈ Icc (z₀ - 1) (z₀ + 1),
      ‖deriv f (reparameterizedReconstruct z e)‖ ≤ ‖deriv f u_max‖ := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with e he z hz
    rw [mem_Ioc] at he; rw [mem_Icc] at hz
    apply isMaxOn_iff.mp hu_max (reparameterizedReconstruct z e)
    rw [reparameterizedReconstruct_apply, mem_Icc]; exact ⟨by linarith, by linarith⟩
  have h_diff : ∀ᵐ e ∂μ_u, ∀ z ∈ Icc (z₀ - 1) (z₀ + 1),
      HasDerivAt (fun x ↦ f (reparameterizedReconstruct x e))
        (deriv f (reparameterizedReconstruct z e)) z := by
    refine Filter.Eventually.of_forall fun e z _ ↦ ?_
    have hcomp := ((hf.differentiable (by norm_num)
      (reparameterizedReconstruct z e)).hasDerivAt).comp z
        (hasDerivAt_reparameterizedReconstruct z e)
    rwa [mul_one] at hcomp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    (integrable_const ‖deriv f u_max‖) h_diff).2

end RandomSignal

end UniformQuantizerGrid

/-! ### Specializations to Nearest-Grid and Floor-Truncation Quantizers -/

section GridSpecializations

variable {δ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z ε : Ω → ℝ}

/-- Uniformity of the reconstruction error on `(-δ / 2, δ / 2)` for `nearestGrid δ hδ`. -/
theorem nearestGrid_reconstructError_isUniform (hδ : 0 < δ) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (hindep : IndepFun Z ε P) :
    pdf.IsUniform (fun ω ↦ (nearestGrid δ hδ).reconstruct (Z ω) (ε ω) - Z ω)
      (Ioo (-δ / 2) (δ / 2)) P := by
  have hε' : pdf.IsUniform ε
      (Ioo (-(nearestGrid δ hδ).step / 2) ((nearestGrid δ hδ).step / 2)) P := by
    simpa only [nearestGrid_step] using hε
  simpa only [nearestGrid_step] using (nearestGrid δ hδ).reconstructError_isUniform hZ hε' hindep

/-- Statistical independence `e ⟂ᵢ[P] Z` for `nearestGrid δ hδ`. -/
theorem nearestGrid_reconstructError_indepFun_signal (hδ : 0 < δ) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (hindep : IndepFun Z ε P) :
    IndepFun (fun ω ↦ (nearestGrid δ hδ).reconstruct (Z ω) (ε ω) - Z ω) Z P := by
  have hε' : pdf.IsUniform ε
      (Ioo (-(nearestGrid δ hδ).step / 2) ((nearestGrid δ hδ).step / 2)) P := by
    simpa only [nearestGrid_step] using hε
  exact (nearestGrid δ hδ).reconstructError_indepFun_signal hZ hε' hindep

/-- Uniformity of the reconstruction error on `(-δ / 2, δ / 2)` for `truncGrid δ hδ`. -/
theorem truncGrid_reconstructError_isUniform (hδ : 0 < δ) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (hindep : IndepFun Z ε P) :
    pdf.IsUniform (fun ω ↦ (truncGrid δ hδ).reconstruct (Z ω) (ε ω) - Z ω)
      (Ioo (-δ / 2) (δ / 2)) P := by
  have hε' : pdf.IsUniform ε
      (Ioo (-(truncGrid δ hδ).step / 2) ((truncGrid δ hδ).step / 2)) P := by
    simpa only [truncGrid_step] using hε
  simpa only [truncGrid_step] using (truncGrid δ hδ).reconstructError_isUniform hZ hε' hindep

/-- Statistical independence `e ⟂ᵢ[P] Z` for `truncGrid δ hδ`. -/
theorem truncGrid_reconstructError_indepFun_signal (hδ : 0 < δ) (hZ : AEMeasurable Z P)
    (hε : pdf.IsUniform ε (Ioo (-δ / 2) (δ / 2)) P) (hindep : IndepFun Z ε P) :
    IndepFun (fun ω ↦ (truncGrid δ hδ).reconstruct (Z ω) (ε ω) - Z ω) Z P := by
  have hε' : pdf.IsUniform ε
      (Ioo (-(truncGrid δ hδ).step / 2) ((truncGrid δ hδ).step / 2)) P := by
    simpa only [truncGrid_step] using hε
  exact (truncGrid δ hδ).reconstructError_indepFun_signal hZ hε' hindep

end GridSpecializations

/-! ### Multidimensional Euclidean Communication Vector Independence -/

section VectorIndependence

private abbrev vecDitherLaw (g : UniformQuantizerGrid) (d : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (WithLp.toLp 2)
    (Measure.pi fun _ : Fin d ↦ uniformMeasure (-g.step / 2) (g.step / 2))

private lemma isProbabilityMeasure_vecDitherLaw (g : UniformQuantizerGrid) (d : ℕ) :
    IsProbabilityMeasure (vecDitherLaw g d) := by
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable).mpr inferInstance

private lemma map_vecQuantError_fixed (g : UniformQuantizerGrid) {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) :
    (vecDitherLaw g d).map (fun x ↦ vecQuantError g z x) = vecDitherLaw g d := by
  set μ_u := uniformMeasure (-g.step / 2) (g.step / 2)
  have : IsProbabilityMeasure μ_u := g.isProbabilityMeasure_ditherLaw
  have hm_vec : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ vecQuantError g z x) :=
    (measurable_vecQuantError_uncurry g).comp (measurable_const.prodMk measurable_id)
  have hm_to : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  rw [vecDitherLaw, Measure.map_map hm_vec hm_to]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ vecQuantError g z x) ∘ WithLp.toLp 2) =
      (WithLp.toLp 2 ∘ fun (y : Fin d → ℝ) (k : Fin d) ↦ g.reconstruct (z k) (y k) - z k) := by
    funext y; ext k; simp [vecQuantError_apply, g.reconstruct_sub_eq_quantError]
  have hpi_mp : MeasurePreserving
      (fun (y : Fin d → ℝ) (k : Fin d) ↦ g.reconstruct (z k) (y k) - z k)
      (Measure.pi fun _ : Fin d ↦ μ_u) (Measure.pi fun _ : Fin d ↦ μ_u) :=
    measurePreserving_pi (fun _ ↦ μ_u) (fun _ ↦ μ_u) fun k ↦
      ⟨by simpa only [g.reconstruct_sub_eq_quantError] using
          (by fun_prop : Measurable fun ε : ℝ ↦ g.quantError (z k + ε)),
        g.map_reconstruct_error_geometric (z k)⟩
  rw [hcomp, ← Measure.map_map hm_to hpi_mp.measurable, hpi_mp.map_eq]

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z ε : Ω → EuclideanSpace ℝ (Fin d)}

private lemma hasLaw_vecQuantError_and_signal (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Z ε P) (hcoord_indep : iIndepFun (fun k ω ↦ (ε ω) k) P)
    (hcoord_unif : ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P) :
    HasLaw (fun ω ↦ (vecQuantError g (Z ω) (ε ω), Z ω)) ((vecDitherLaw g d).prod (P.map Z)) P := by
  have : IsProbabilityMeasure (vecDitherLaw g d) := isProbabilityMeasure_vecDitherLaw g d
  have hm_to : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  have hpi_law := hcoord_indep.hasLaw_pi fun k ↦
    isUniform_Ioo_iff_hasLaw_uniformMeasure.mp (hcoord_unif k)
  have hε_law : HasLaw ε (vecDitherLaw g d) P := by
    have hcomp := (hasLaw_map hm_to.aemeasurable).fun_comp hpi_law
    have hfn : (fun ω ↦ WithLp.toLp 2 (fun k : Fin d ↦ (ε ω) k)) = ε := by funext ω; ext k; rfl
    rwa [hfn] at hcomp
  exact hasLaw_error_and_signal hZ hε_law hindep (measurable_vecQuantError_uncurry g)
    (map_vecQuantError_fixed g)

/-- Product uniform law of `vecQuantError g (Z ·) (ε ·)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem vecQuantError_hasLaw (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Z ε P) (hcoord_indep : iIndepFun (fun k ω ↦ (ε ω) k) P)
    (hcoord_unif : ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P) :
    HasLaw (fun ω ↦ vecQuantError g (Z ω) (ε ω))
      (Measure.map (WithLp.toLp 2)
        (Measure.pi fun _ : Fin d ↦ uniformMeasure (-g.step / 2) (g.step / 2))) P := by
  have : IsProbabilityMeasure (vecDitherLaw g d) := isProbabilityMeasure_vecDitherLaw g d
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  exact (measurePreserving_fst (μ := vecDitherLaw g d) (ν := P.map Z)).fun_comp_hasLaw
    (hasLaw_vecQuantError_and_signal g hZ hindep hcoord_indep hcoord_unif)

/-- Joint statistical independence `vecQuantError g (Z ·) (ε ·) ⟂ᵢ[P] Z` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem vecQuantError_indepFun_signal (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Z ε P) (hcoord_indep : iIndepFun (fun k ω ↦ (ε ω) k) P)
    (hcoord_unif : ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P) :
    IndepFun (fun ω ↦ vecQuantError g (Z ω) (ε ω)) Z P :=
  (indepFun_iff_hasLaw_prodMk_prod
    (vecQuantError_hasLaw g hZ hindep hcoord_indep hcoord_unif) (hasLaw_map hZ)).mpr
      (hasLaw_vecQuantError_and_signal g hZ hindep hcoord_indep hcoord_unif)

private lemma hasLaw_vecQuantError_pi (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Z ε P) (hcoord_indep : iIndepFun (fun k ω ↦ (ε ω) k) P)
    (hcoord_unif : ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P) :
    HasLaw (fun ω (j : Fin d) ↦ vecQuantError g (Z ω) (ε ω) j)
      (Measure.pi fun _ : Fin d ↦ uniformMeasure (-g.step / 2) (g.step / 2)) P := by
  have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    WithLp.measurable_ofLp 2 (Fin d → ℝ)
  have hm_to : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    WithLp.measurable_toLp 2 (Fin d → ℝ)
  refine (MeasurePreserving.mk hm_of ?_).fun_comp_hasLaw
    (vecQuantError_hasLaw g hZ hindep hcoord_indep hcoord_unif)
  rw [Measure.map_map hm_of hm_to]
  exact Measure.map_id

/-- Each coordinate `k : Fin d` of `vecQuantError g (Z ·) (ε ·)` is uniformly distributed on
`(-step / 2, step / 2)`. -/
theorem vecQuantError_coord_isUniform (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Z ε P) (hcoord_indep : iIndepFun (fun k ω ↦ (ε ω) k) P)
    (hcoord_unif : ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P) (k : Fin d) :
    pdf.IsUniform (fun ω ↦ vecQuantError g (Z ω) (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P := by
  have : IsProbabilityMeasure (uniformMeasure (-g.step / 2) (g.step / 2)) :=
    g.isProbabilityMeasure_ditherLaw
  exact isUniform_Ioo_iff_hasLaw_uniformMeasure.mpr
    ((measurePreserving_eval (fun _ : Fin d ↦ uniformMeasure (-g.step / 2) (g.step / 2))
      k).fun_comp_hasLaw (hasLaw_vecQuantError_pi g hZ hindep hcoord_indep hcoord_unif))

/-- Mutual independence across coordinates `k : Fin d` of `vecQuantError g (Z ·) (ε ·)`. -/
theorem vecQuantError_iIndepFun_coord (g : UniformQuantizerGrid) (hZ : AEMeasurable Z P)
    (hindep : IndepFun Z ε P) (hcoord_indep : iIndepFun (fun k ω ↦ (ε ω) k) P)
    (hcoord_unif : ∀ k : Fin d,
      pdf.IsUniform (fun ω ↦ (ε ω) k) (Ioo (-g.step / 2) (g.step / 2)) P) :
    iIndepFun (fun k ω ↦ vecQuantError g (Z ω) (ε ω) k) P := by
  have hcoord_law : ∀ k : Fin d, HasLaw (fun ω ↦ vecQuantError g (Z ω) (ε ω) k)
      (uniformMeasure (-g.step / 2) (g.step / 2)) P :=
    fun k ↦ isUniform_Ioo_iff_hasLaw_uniformMeasure.mp
      (vecQuantError_coord_isUniform g hZ hindep hcoord_indep hcoord_unif k)
  exact (iIndepFun_iff_hasLaw_pi_pi hcoord_law).mpr
    (hasLaw_vecQuantError_pi g hZ hindep hcoord_indep hcoord_unif)

end VectorIndependence

end Papers.arxiv_2511_01554
