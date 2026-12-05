module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ingrid Vukusic,
"A Lebesgue variant of the additive square problem", arXiv:2506.21200 (v1),
https://arxiv.org/abs/2506.21200. Original paper copyright (c) 2025 Ingrid Vukusic, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or copyright holder is implied. See Papers/arxiv-2506.21200/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Lebesgue's Density Theorem on Open Symmetric Intervals (`arxiv-2506.21200`)

This module formalizes Lebesgue's (outer) density theorem on $\mathbb{R}$ for open symmetric
intervals $(a - r, a + r)$ as `r → 0⁺`, unconditionally for arbitrary subsets $A \subseteq
\mathbb{R}$ (with no measurability hypothesis on $A$), together with the quantitative
high-density subinterval extraction on $(0, 1)$ and concrete interior and boundary benchmark
witnesses.

## Main declarations

- `Papers.«arxiv-2506.21200».ae_restrict_tendsto_volume_inter_Ioo_div`: for every $A \subseteq
  \mathbb{R}$ and `volume.restrict A`-almost every $a$, the outer-measure ratio
  `volume (A ∩ Set.Ioo (a - r) (a + r)) / ENNReal.ofReal (2 * r)` tends to `1` as `r → 0⁺`.
- `Papers.«arxiv-2506.21200».ae_restrict_tendsto_volumeReal_inter_Ioo_div`: real-valued density
  ratio formulation `volume.real (A ∩ Set.Ioo (a - r) (a + r)) / (2 * r) → 1` as `r → 0⁺` for
  `volume.restrict A`-almost every $a$.
- `Papers.«arxiv-2506.21200».ae_mem_imp_tendsto_volumeReal_inter_Ioo_div`: global Lebesgue
  almost-everywhere implication form `∀ᵐ a ∂volume, a ∈ A → ...` for arbitrary $A \subseteq
  \mathbb{R}$.
- `Papers.«arxiv-2506.21200».exists_mem_Ioo_and_pos_le_volumeReal_inter_Ioo`: quantitative
  extraction of $x \in (0, 1)$ and $r \in (0, r_0)$ with
  `2 * r * (1 - ε) ≤ volume.real (A ∩ Set.Ioo (x - r) (x + r))` whenever
  `volume (A ∩ Set.Icc 0 1) ≠ 0`, `0 < ε`, and `0 < r₀`.
- `Papers.«arxiv-2506.21200».exists_mem_Ioo_and_pos_le_volumeReal_inter_Icc`: closed-interval
  companion giving `2 * r * (1 - ε) ≤ volume.real (A ∩ Set.Icc (x - r) (x + r))`.
- `Papers.«arxiv-2506.21200».tendsto_volumeReal_inter_Ioo_div_Icc_half`: positive interior
  benchmark at $1/2 \in [0, 1]$, where the symmetric open-interval density ratio tends to `1`.
- `Papers.«arxiv-2506.21200».tendsto_volumeReal_inter_Ioo_div_Ici_zero`: boundary benchmark at
  $0 \in [0, \infty)$, where the symmetric open-interval density ratio tends to `1 / 2`.
- `Papers.«arxiv-2506.21200».not_forall_mem_tendsto_volumeReal_inter_Ioo_div`: sharpness of the
  almost-everywhere quantifier on $A = [0, \infty)$.

## Source correspondence

- `addSquareLeb_arxiv.tex` (`arXiv:2506.21200v1`),
  `\label{lem:lebDensity}` (Section 2, lines 202–208):
  `Papers.«arxiv-2506.21200».ae_restrict_tendsto_volumeReal_inter_Ioo_div`,
  `Papers.«arxiv-2506.21200».ae_mem_imp_tendsto_volumeReal_inter_Ioo_div`, and
  `Papers.«arxiv-2506.21200».ae_restrict_tendsto_volume_inter_Ioo_div`.
- `addSquareLeb_arxiv.tex` (`arXiv:2506.21200v1`),
  high-density subinterval step in the proof of `\label{thm:lebSquares}` (Section 2,
  lines 246–253): `Papers.«arxiv-2506.21200».exists_mem_Ioo_and_pos_le_volumeReal_inter_Ioo` and
  `Papers.«arxiv-2506.21200».exists_mem_Ioo_and_pos_le_volumeReal_inter_Icc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_21200

open MeasureTheory
open scoped Topology

section Density

private lemma volume_inter_Ioo_eq_volume_inter_Icc (A : Set ℝ) (a b : ℝ) :
    volume (A ∩ Set.Ioo a b) = volume (A ∩ Set.Icc a b) := by
  refine measure_congr ?_
  filter_upwards [Ioo_ae_eq_Icc (a := a) (b := b)] with x hx
  simp [hx]

private lemma volumeReal_inter_Ioo_eq_volumeReal_inter_Icc (A : Set ℝ) (a b : ℝ) :
    volume.real (A ∩ Set.Ioo a b) = volume.real (A ∩ Set.Icc a b) := by
  simp only [measureReal_def, volume_inter_Ioo_eq_volume_inter_Icc]

/-- For any subset `A ⊆ ℝ` (without any measurability hypothesis), at `volume.restrict A`-almost
every point `a`, the `ℝ≥0∞`-valued Lebesgue outer-measure ratio of `A ∩ (a - r, a + r)` to `2 * r`
tends to `1` as `r → 0⁺`. -/
theorem ae_restrict_tendsto_volume_inter_Ioo_div (A : Set ℝ) :
    ∀ᵐ a ∂volume.restrict A,
      Filter.Tendsto
        (fun r : ℝ ↦ volume (A ∩ Set.Ioo (a - r) (a + r)) / ENNReal.ofReal (2 * r))
        (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) A] with a ha
  refine ha.congr fun r ↦ ?_
  rw [Real.volume_closedBall, Real.closedBall_eq_Icc, volume_inter_Ioo_eq_volume_inter_Icc]

/-- Lebesgue's outer density theorem on `ℝ` (`volume.restrict A` real-valued form): for any subset
`A ⊆ ℝ` (without any measurability hypothesis), at `volume.restrict A`-almost every point `a`, the
real-valued outer-measure ratio `volume.real (A ∩ (a - r, a + r)) / (2 * r)` tends to `1` as
`r → 0⁺`. -/
theorem ae_restrict_tendsto_volumeReal_inter_Ioo_div (A : Set ℝ) :
    ∀ᵐ a ∂volume.restrict A,
      Filter.Tendsto
        (fun r : ℝ ↦ volume.real (A ∩ Set.Ioo (a - r) (a + r)) / (2 * r))
        (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [ae_restrict_tendsto_volume_inter_Ioo_div A] with a ha
  have hreal :
      Filter.Tendsto
        (ENNReal.toReal ∘ fun r : ℝ ↦
          volume (A ∩ Set.Ioo (a - r) (a + r)) / ENNReal.ofReal (2 * r))
        (𝓝[>] 0) (𝓝 1) := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp ha
  refine hreal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply, ENNReal.toReal_div, measureReal_def,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * r)]

/-- Lebesgue's outer density theorem on `ℝ` (global `volume`-almost-everywhere implication form):
for any subset `A ⊆ ℝ`, for Lebesgue-almost every `a ∈ ℝ`, if `a ∈ A` then the ratio
`volume.real (A ∩ (a - r, a + r)) / (2 * r)` tends to `1` as `r → 0⁺`. -/
theorem ae_mem_imp_tendsto_volumeReal_inter_Ioo_div (A : Set ℝ) :
    ∀ᵐ a ∂volume, a ∈ A →
      Filter.Tendsto
        (fun r : ℝ ↦ volume.real (A ∩ Set.Ioo (a - r) (a + r)) / (2 * r))
        (𝓝[>] 0) (𝓝 1) :=
  ae_imp_of_ae_restrict (ae_restrict_tendsto_volumeReal_inter_Ioo_div A)

/-- If `A ∩ [0, 1]` has nonzero Lebesgue outer measure, then for every `ε > 0` and radius bound
`r₀ > 0` there exist a point `x ∈ (0, 1)` and a radius `r ∈ (0, r₀)` such that the open symmetric
interval `(x - r, x + r)` intersects `A` in outer measure at least `2 * r * (1 - ε)`. -/
theorem exists_mem_Ioo_and_pos_le_volumeReal_inter_Ioo {A : Set ℝ}
    (hA : volume (A ∩ Set.Icc 0 1) ≠ 0) {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Ioo 0 r₀,
      2 * r * (1 - ε) ≤ volume.real (A ∩ Set.Ioo (x - r) (x + r)) := by
  have hIoo_ne : volume (A ∩ Set.Ioo (0 : ℝ) 1) ≠ 0 := by
    rwa [volume_inter_Ioo_eq_volume_inter_Icc]
  obtain ⟨x, ⟨hxA, hxIoo⟩, hlim⟩ : ∃ x, x ∈ A ∩ Set.Ioo (0 : ℝ) 1 ∧
      Filter.Tendsto
        (fun r : ℝ ↦ volume.real (A ∩ Set.Ioo (x - r) (x + r)) / (2 * r))
        (𝓝[>] 0) (𝓝 1) := by
    have hfreq : ∃ᶠ x in ae volume, x ∈ A ∩ Set.Ioo (0 : ℝ) 1 :=
      frequently_ae_iff.mpr hIoo_ne
    obtain ⟨x, hx, himp⟩ :=
      (hfreq.and_eventually (ae_mem_imp_tendsto_volumeReal_inter_Ioo_div A)).exists
    exact ⟨x, hx, himp hx.1⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      1 - ε ≤ volume.real (A ∩ Set.Ioo (x - r) (x + r)) / (2 * r) ∧
        r ∈ Set.Ioo 0 r₀ :=
    (hlim.eventually (Ici_mem_nhds (by linarith))).and (Ioo_mem_nhdsGT hr₀)
  obtain ⟨r, hdiv, hr⟩ := hev.exists
  refine ⟨x, hxIoo, r, hr, ?_⟩
  have h2r : 0 < 2 * r := by linarith [hr.1]
  calc
    2 * r * (1 - ε) = (1 - ε) * (2 * r) := mul_comm _ _
    _ ≤ volume.real (A ∩ Set.Ioo (x - r) (x + r)) := (le_div_iff₀ h2r).mp hdiv

/-- Closed-interval companion to `exists_mem_Ioo_and_pos_le_volumeReal_inter_Ioo`: if
`A ∩ [0, 1]` has nonzero Lebesgue outer measure, then for every `ε > 0` and `r₀ > 0` there exist
`x ∈ (0, 1)` and `r ∈ (0, r₀)` with `2 * r * (1 - ε) ≤ volume.real (A ∩ [x - r, x + r])`. -/
theorem exists_mem_Ioo_and_pos_le_volumeReal_inter_Icc {A : Set ℝ}
    (hA : volume (A ∩ Set.Icc 0 1) ≠ 0) {ε r₀ : ℝ} (hε : 0 < ε) (hr₀ : 0 < r₀) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ r ∈ Set.Ioo 0 r₀,
      2 * r * (1 - ε) ≤ volume.real (A ∩ Set.Icc (x - r) (x + r)) := by
  obtain ⟨x, hx, r, hr, hle⟩ :=
    exists_mem_Ioo_and_pos_le_volumeReal_inter_Ioo hA hε hr₀
  refine ⟨x, hx, r, hr, ?_⟩
  rwa [← volumeReal_inter_Ioo_eq_volumeReal_inter_Icc]

end Density

section Benchmarks

/-- At the interior point `1 / 2 ∈ [0, 1]`, the symmetric open-interval Lebesgue density ratio of
`[0, 1]` tends to `1` as `r → 0⁺`. -/
theorem tendsto_volumeReal_inter_Ioo_div_Icc_half :
    Filter.Tendsto
      (fun r : ℝ ↦ volume.real (Set.Icc 0 1 ∩ Set.Ioo (1 / 2 - r) (1 / 2 + r)) / (2 * r))
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with r ⟨hr₀, hr₁⟩
  have hsub : Set.Ioo (1 / 2 - r) (1 / 2 + r) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h2r : (2 * r : ℝ) ≠ 0 := by positivity
  rw [Set.inter_eq_right.mpr hsub, measureReal_def, Real.volume_Ioo,
    show (1 / 2 + r) - (1 / 2 - r) = 2 * r by ring,
    ENNReal.toReal_ofReal (by positivity), div_self h2r]

/-- At the boundary point `0 ∈ [0, ∞)`, the symmetric open-interval Lebesgue density ratio of
`[0, ∞)` tends to `1 / 2` as `r → 0⁺`. -/
theorem tendsto_volumeReal_inter_Ioo_div_Ici_zero :
    Filter.Tendsto
      (fun r : ℝ ↦ volume.real (Set.Ici 0 ∩ Set.Ioo (0 - r) (0 + r)) / (2 * r))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hinter : Set.Ici (0 : ℝ) ∩ Set.Ioo (0 - r) (0 + r) = Set.Ico 0 r := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨h.1, by linarith [h.2.2]⟩, fun h ↦ ⟨h.1, by linarith [h.1], by linarith [h.2]⟩⟩
  rw [hinter, measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr.le]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]

/-- The almost-everywhere quantifier in Lebesgue's density theorem cannot be strengthened to hold
at every point `a ∈ A`: for `A = [0, ∞)`, the boundary point `0 ∈ A` has density `1 / 2 ≠ 1`. -/
theorem not_forall_mem_tendsto_volumeReal_inter_Ioo_div :
    ¬ ∀ a ∈ Set.Ici (0 : ℝ),
      Filter.Tendsto
        (fun r : ℝ ↦ volume.real (Set.Ici 0 ∩ Set.Ioo (a - r) (a + r)) / (2 * r))
        (𝓝[>] 0) (𝓝 1) := by
  intro h
  have h1 := h 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  have h12 : (1 : ℝ) = 1 / 2 :=
    tendsto_nhds_unique h1 tendsto_volumeReal_inter_Ioo_div_Ici_zero
  norm_num at h12

end Benchmarks

end Papers.arxiv_2506_21200
