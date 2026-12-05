module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Li, Xinsheng Wang, Jianjie Zhao, "Mean
   Li-Yorke chaos for a sequence of operators on Banach spaces", arXiv:2511.06207,
   https://arxiv.org/abs/2511.06207v1, DOI: https://doi.org/10.1007/s10473-026-0308-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2511_06207.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Dichotomy Between Mean Equicontinuity and Mean Sensitivity

This file formalizes Section 2 of *Mean Li-Yorke chaos for a sequence of operators on Banach
spaces* (`main.tex`, `arXiv:2511.06207v1`) under standard Lean
axioms:

- The mean uniform boundedness theorem characterizing mean equicontinuity via pointwise finiteness
  of Cesàro suprema, absolute Cesàro boundedness, and uniform smallness of Cesàro suprema.
- The dyadic spike sequence of multiples of the identity operator, which is absolutely Cesàro
  bounded yet not norm-bounded.
- Equivalent characterizations of mean sensitivity via existence and residuality of vectors or pairs
  with infinite upper Cesàro norm limit, bounded sequences with unbounded Cesàro averages, and
  null sequences with strictly positive lower limit of Cesàro averages.
- The dichotomy between mean equicontinuity and mean sensitivity on Banach spaces.

## Main declarations

- `Papers.arxiv_2511_06207.meanEquicontinuous_tfae`
- `Papers.arxiv_2511_06207.isMeanEquicontinuous_iff_forall_meanSup_lt_top`
- `Papers.arxiv_2511_06207.isMeanEquicontinuous_iff_isAbsCesaroBounded`
- `Papers.arxiv_2511_06207.dyadicSpikeOpSeq`, `Papers.arxiv_2511_06207.dyadicSpikeOpSeq_def`,
  `Papers.arxiv_2511_06207.dyadicSpikeOpSeq_pow_two`,
  `Papers.arxiv_2511_06207.dyadicSpikeOpSeq_of_not_pow_two`,
  `Papers.arxiv_2511_06207.isAbsCesaroBounded_dyadicSpikeOpSeq`,
  `Papers.arxiv_2511_06207.not_bddAbove_norm_dyadicSpikeOpSeq`
- `Papers.arxiv_2511_06207.meanSensitive_tfae`
- `Papers.arxiv_2511_06207.isMeanSensitive_iff_exists_meanLimsup_eq_top`
- `Papers.arxiv_2511_06207.IsMeanSensitive.mem_residual_meanLimsup_eq_top`
- `Papers.arxiv_2511_06207.IsMeanSensitive.mem_residual_prod_meanLimsup_eq_top`
- `Papers.arxiv_2511_06207.isMeanSensitive_of_exists_bounded_iSup_eq_top`
- `Papers.arxiv_2511_06207.isMeanEquicontinuous_or_isMeanSensitive`
- `Papers.arxiv_2511_06207.not_isMeanEquicontinuous_and_isMeanSensitive`
- `Papers.arxiv_2511_06207.isMeanEquicontinuous_iff_not_isMeanSensitive`

## Source correspondence

Corresponds to Section 2 (`\label{sec:me&ms}`, lines 132–419) of
`main.tex` (`arXiv:2511.06207v1`):
- Theorem: `Papers.arxiv_2511_06207.meanEquicontinuous_tfae`,
  `Papers.arxiv_2511_06207.isMeanEquicontinuous_iff_forall_meanSup_lt_top`,
  `Papers.arxiv_2511_06207.isMeanEquicontinuous_iff_isAbsCesaroBounded`.
- Example (lines 240–244): `Papers.arxiv_2511_06207.dyadicSpikeOpSeq`,
  `Papers.arxiv_2511_06207.isAbsCesaroBounded_dyadicSpikeOpSeq`,
  `Papers.arxiv_2511_06207.not_bddAbove_norm_dyadicSpikeOpSeq`.
- Theorem: `Papers.arxiv_2511_06207.meanSensitive_tfae`,
  `Papers.arxiv_2511_06207.isMeanSensitive_iff_exists_meanLimsup_eq_top`,
  `Papers.arxiv_2511_06207.IsMeanSensitive.mem_residual_meanLimsup_eq_top`,
  `Papers.arxiv_2511_06207.IsMeanSensitive.mem_residual_prod_meanLimsup_eq_top`,
  `Papers.arxiv_2511_06207.isMeanSensitive_of_exists_bounded_iSup_eq_top`.
- Theorem:
  `Papers.arxiv_2511_06207.isMeanEquicontinuous_or_isMeanSensitive`,
  `Papers.arxiv_2511_06207.not_isMeanEquicontinuous_and_isMeanSensitive`,
  `Papers.arxiv_2511_06207.isMeanEquicontinuous_iff_not_isMeanSensitive`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

section MeanUBT

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Mean equicontinuity and mean sensitivity are mutually exclusive for any sequence of bounded
linear operators between normed spaces. -/
theorem not_isMeanEquicontinuous_and_isMeanSensitive (T : ℕ+ → X →L[𝕜] Y) :
    ¬ (IsMeanEquicontinuous T ∧ IsMeanSensitive T) := by
  rintro ⟨heq, hsens⟩
  rw [isMeanEquicontinuous_iff] at heq
  rw [isMeanSensitive_iff] at hsens
  obtain ⟨δ, hδ, hsens⟩ := hsens
  obtain ⟨δ', hδ', heq⟩ := heq δ hδ
  obtain ⟨y, hy_dist, hy_lim⟩ := hsens 0 δ' hδ'
  have hlt : meanLimsup T (0 - y) < ENNReal.ofReal δ := heq 0 y hy_dist
  exact not_lt_of_gt hy_lim hlt

/-- **Mean uniform boundedness theorem**: for a sequence of bounded linear operators from a Banach
space `X` to a normed space `Y`, mean equicontinuity, pointwise finiteness of Cesàro suprema,
absolute Cesàro boundedness, and uniform smallness of Cesàro suprema near the diagonal are
equivalent. -/
theorem meanEquicontinuous_tfae [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    List.TFAE
      [IsMeanEquicontinuous T,
        ∀ x : X, meanSup T x < ⊤,
        IsAbsCesaroBounded T,
        ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ‖x - y‖ < δ → meanSup T (x - y) < ENNReal.ofReal ε] := by
  tfae_have 1 → 2 := by
    intro h x
    rw [isMeanEquicontinuous_iff] at h
    obtain ⟨δ, hδ, hδ_bound⟩ := h 1 one_pos
    rw [← meanLimsup_lt_top_iff_meanSup_lt_top]
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let c : 𝕜 := ((δ / (2 * ‖x‖) : ℝ) : 𝕜)
      have hc_norm : ‖c‖ = δ / (2 * ‖x‖) := by
        dsimp [c]
        rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
      have hcx_norm : ‖c • x - 0‖ < δ := by
        rw [sub_zero, norm_smul, hc_norm]
        have hcalc : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hx_pos.ne']
        linarith
      have hlim_lt : meanLimsup T (c • x) < ENNReal.ofReal 1 := by
        simpa [sub_zero] using hδ_bound (c • x) 0 hcx_norm
      have hc_pos : 0 < ‖c‖ := by rw [hc_norm]; positivity
      have hmul_lt : ENNReal.ofReal ‖c‖ * meanLimsup T x < ⊤ := by
        rw [← meanLimsup_smul]
        exact hlim_lt.trans ENNReal.ofReal_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hmul_lt
      exact lt_irrefl ⊤ hmul_lt
  tfae_have 2 → 3 := by
    intro h
    let S : ℕ → Set X := fun k ↦ {x : X | meanSup T x ≤ ENNReal.ofReal (k : ℝ)}
    have hclosed : ∀ k : ℕ, IsClosed (S k) := by
      intro k
      have heq : S k = ⋂ n : ℕ+, {x : X | cesaroNormAvg T n x ≤ (k : ℝ)} := by
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_iInter,
          meanSup_le_ofReal_iff T x (Nat.cast_nonneg k)]
      rw [heq]
      exact isClosed_iInter fun n ↦
        isClosed_le (continuous_cesaroNormAvg T n) continuous_const
    have hcover : (⋃ k : ℕ, S k) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_ofPred_eq]
      obtain ⟨k, hk⟩ := exists_nat_ge (meanSup T x).toReal
      refine ⟨k, ?_⟩
      rw [← ENNReal.ofReal_toReal (h x).ne]
      exact ENNReal.ofReal_le_ofReal hk
    have hnot_all_empty : ∃ k : ℕ, (interior (S k)).Nonempty := by
      by_contra hall
      push Not at hall
      have hnd : ∀ k : ℕ, IsNowhereDense (S k) := fun k ↦
        (hclosed k).isNowhereDense_iff.mpr (hall k)
      have hempty : interior (⋃ k : ℕ, S k) = ∅ :=
        interior_iUnion_of_isClosed hclosed hnd
      rw [hcover, interior_univ] at hempty
      exact Set.univ_nonempty.ne_empty hempty
    obtain ⟨k₀, x₀, hx₀⟩ := hnot_all_empty
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    have hballS : Metric.ball x₀ δ₀ ⊆ S k₀ := hball.trans interior_subset
    rw [isAbsCesaroBounded_iff]
    refine ⟨(6 * (k₀ : ℝ) + 1) / δ₀, by positivity, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let r₁ : ℝ := δ₀ / (3 * ‖x‖)
      let r₂ : ℝ := 2 * δ₀ / (3 * ‖x‖)
      let u₁ : X := x₀ + (r₁ : 𝕜) • x
      let u₂ : X := x₀ + (r₂ : 𝕜) • x
      have hu₁ : u₁ ∈ S k₀ := by
        apply hballS
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : u₁ - x₀ = (r₁ : 𝕜) • x := by dsimp [u₁]; abel
        rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos (by dsimp [r₁]; positivity)]
        have hcalc : r₁ * ‖x‖ = δ₀ / 3 := by dsimp [r₁]; field_simp [hx_pos.ne']
        linarith
      have hu₂ : u₂ ∈ S k₀ := by
        apply hballS
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : u₂ - x₀ = (r₂ : 𝕜) • x := by dsimp [u₂]; abel
        rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos (by dsimp [r₂]; positivity)]
        have hcalc : r₂ * ‖x‖ = 2 * δ₀ / 3 := by dsimp [r₂]; field_simp [hx_pos.ne']
        linarith
      have hx_eq : x = ((3 * ‖x‖ / δ₀ : ℝ) : 𝕜) • (u₂ - u₁) := by
        have hdiff : u₂ - u₁ = ((r₂ - r₁ : ℝ) : 𝕜) • x := by
          dsimp [u₁, u₂]
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1
          exact (map_sub (algebraMap ℝ 𝕜) r₂ r₁).symm
        rw [hdiff, smul_smul, ← map_mul]
        have hprod : 3 * ‖x‖ / δ₀ * (r₂ - r₁) = 1 := by
          dsimp [r₁, r₂]
          field_simp [hδ₀.ne', hx_pos.ne']
          ring
        rw [hprod, map_one, one_smul]
      rw [meanSup_le_ofReal_iff T x (by positivity)]
      intro n
      have hu₁_le : cesaroNormAvg T n u₁ ≤ (k₀ : ℝ) :=
        (meanSup_le_ofReal_iff T u₁ (Nat.cast_nonneg k₀)).mp hu₁ n
      have hu₂_le : cesaroNormAvg T n u₂ ≤ (k₀ : ℝ) :=
        (meanSup_le_ofReal_iff T u₂ (Nat.cast_nonneg k₀)).mp hu₂ n
      have hscale : cesaroNormAvg T n x = (3 * ‖x‖ / δ₀) * cesaroNormAvg T n (u₂ - u₁) := by
        conv_lhs => rw [hx_eq]
        rw [cesaroNormAvg_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
      rw [hscale]
      have htri : cesaroNormAvg T n (u₂ - u₁) ≤ 2 * (k₀ : ℝ) := by
        have := cesaroNormAvg_sub_le T n u₂ u₁
        linarith
      have hmul_le : (3 * ‖x‖ / δ₀) * cesaroNormAvg T n (u₂ - u₁) ≤
          (3 * ‖x‖ / δ₀) * (2 * (k₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
      have hfinal : (3 * ‖x‖ / δ₀) * (2 * (k₀ : ℝ)) ≤ (6 * (k₀ : ℝ) + 1) / δ₀ * ‖x‖ := by
        have h1 : (3 * ‖x‖ / δ₀) * (2 * (k₀ : ℝ)) = (6 * (k₀ : ℝ)) / δ₀ * ‖x‖ := by ring
        rw [h1]
        gcongr
        linarith
      exact hmul_le.trans hfinal
  tfae_have 3 → 4 := by
    intro h ε hε
    rw [isAbsCesaroBounded_iff] at h
    obtain ⟨C, hC, hbound⟩ := h
    refine ⟨ε / C, div_pos hε hC, fun x y hxy ↦ ?_⟩
    have hlt : C * ‖x - y‖ < ε := by
      have := mul_lt_mul_of_pos_left hxy hC
      rwa [mul_div_cancel₀ ε hC.ne'] at this
    exact (hbound (x - y)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hlt)
  tfae_have 4 → 1 := by
    intro h
    rw [isMeanEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    exact ⟨δ, hδ, fun x y hxy ↦ (meanLimsup_le_meanSup T (x - y)).trans_lt (hbound x y hxy)⟩
  tfae_finish

/-- A sequence of bounded linear operators from a Banach space to a normed space is mean
equicontinuous if and only if every vector has finite Cesàro norm supremum. -/
theorem isMeanEquicontinuous_iff_forall_meanSup_lt_top [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanEquicontinuous T ↔ ∀ x : X, meanSup T x < ⊤ :=
  (meanEquicontinuous_tfae T).out 1 2

/-- A sequence of bounded linear operators from a Banach space to a normed space is mean
equicontinuous if and only if it is absolutely Cesàro bounded. -/
theorem isMeanEquicontinuous_iff_isAbsCesaroBounded [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanEquicontinuous T ↔ IsAbsCesaroBounded T :=
  (meanEquicontinuous_tfae T).out 1 3

end MeanUBT

section DyadicSpike

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The dyadic spike operator sequence on `X`: `T i = n • id` when `i = 2 ^ n` for some `n ≥ 1`,
and `T i = id` otherwise. -/
def dyadicSpikeOpSeq : ℕ+ → X →L[𝕜] X :=
  fun i ↦
    if 2 ^ Nat.log 2 (i : ℕ) = (i : ℕ) ∧ 1 ≤ Nat.log 2 (i : ℕ) then
      (Nat.log 2 (i : ℕ) : 𝕜) • ContinuousLinearMap.id 𝕜 X
    else
      ContinuousLinearMap.id 𝕜 X

/-- Definitional unfolding of `dyadicSpikeOpSeq`. -/
theorem dyadicSpikeOpSeq_def (i : ℕ+) :
    dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) i =
      if 2 ^ Nat.log 2 (i : ℕ) = (i : ℕ) ∧ 1 ≤ Nat.log 2 (i : ℕ) then
        (Nat.log 2 (i : ℕ) : 𝕜) • ContinuousLinearMap.id 𝕜 X
      else
        ContinuousLinearMap.id 𝕜 X := by
  unfold dyadicSpikeOpSeq
  rfl

/-- At `i = 2 ^ n` with `n ≥ 1`, the dyadic spike operator equals `n • id`. -/
theorem dyadicSpikeOpSeq_pow_two (n : ℕ+) :
    dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) ⟨2 ^ (n : ℕ), pow_pos (by decide) _⟩ =
      ((n : ℕ) : 𝕜) • ContinuousLinearMap.id 𝕜 X := by
  let idx : ℕ+ := ⟨2 ^ (n : ℕ), pow_pos (by decide) _⟩
  change dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) idx = _
  rw [dyadicSpikeOpSeq_def]
  simp [idx]

/-- At indices `i : ℕ+` not of the form `2 ^ n` with `n ≥ 1`, the dyadic spike operator is the
identity. -/
theorem dyadicSpikeOpSeq_of_not_pow_two (i : ℕ+) (hi : ∀ n : ℕ+, (i : ℕ) ≠ 2 ^ (n : ℕ)) :
    dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) i = ContinuousLinearMap.id 𝕜 X := by
  rw [dyadicSpikeOpSeq_def]
  split_ifs with h
  · exfalso
    exact hi ⟨Nat.log 2 (i : ℕ), h.2⟩ h.1.symm
  · rfl

private lemma sum_nat_le_two_pow (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, (k : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdisj : r + 1 ∉ Finset.Icc 1 r := by simp
    have hinsert : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hinsert, Finset.sum_insert hdisj]
    have hstep : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have hnat : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ (r + 1 + 1) = (2 : ℝ) ^ (r + 1) + (2 : ℝ) ^ (r + 1) := by ring
    linarith

/-- The dyadic spike operator sequence is absolutely Cesàro bounded. -/
theorem isAbsCesaroBounded_dyadicSpikeOpSeq :
    IsAbsCesaroBounded (dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X)) := by
  rw [isAbsCesaroBounded_iff]
  refine ⟨3, by positivity, fun x ↦ ?_⟩
  rw [meanSup_le_ofReal_iff _ _ (by positivity)]
  intro m
  rw [cesaroNormAvg_def]
  have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
  rw [div_le_iff₀ hm_pos]
  let r : ℕ := Nat.log 2 (m : ℕ)
  let spikeTerm : ℕ+ → ℝ := fun i ↦
    if 2 ^ Nat.log 2 (i : ℕ) = (i : ℕ) ∧ 1 ≤ Nat.log 2 (i : ℕ) then
      (Nat.log 2 (i : ℕ) : ℝ) * ‖x‖
    else 0
  have hpointwise : ∀ i ∈ Finset.Icc (1 : ℕ+) m,
      ‖dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) i x‖ ≤ ‖x‖ + spikeTerm i := by
    intro i _
    rw [dyadicSpikeOpSeq_def]
    dsimp [spikeTerm]
    split_ifs with h
    · simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, RCLike.norm_natCast]
      linarith [norm_nonneg x]
    · simp only [ContinuousLinearMap.id_apply, add_zero, le_rfl]
  have hsum_le : ∑ i ∈ Finset.Icc (1 : ℕ+) m, ‖dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) i x‖ ≤
      ∑ i ∈ Finset.Icc (1 : ℕ+) m, (‖x‖ + spikeTerm i) :=
    Finset.sum_le_sum hpointwise
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, PNat.card_Icc] at hsum_le
  have hcard : (m : ℕ) + 1 - (1 : ℕ+) = (m : ℕ) := by change (m : ℕ) + 1 - 1 = (m : ℕ); omega
  rw [hcard] at hsum_le
  have hspike_sum : ∑ i ∈ Finset.Icc (1 : ℕ+) m, spikeTerm i ≤
      ∑ k ∈ Finset.Icc 1 r, (k : ℝ) * ‖x‖ := by
    let p : ℕ → ℕ+ := fun k ↦ ⟨2 ^ k, pow_pos (by decide) k⟩
    let isPow : ℕ+ → Prop := fun i ↦ 2 ^ Nat.log 2 (i : ℕ) = (i : ℕ) ∧ 1 ≤ Nat.log 2 (i : ℕ)
    have hsubset : (Finset.Icc (1 : ℕ+) m).filter isPow ⊆ (Finset.Icc 1 r).image p := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, isPow] at hi ⊢
      refine ⟨Nat.log 2 (i : ℕ), ⟨hi.2.2, Nat.log_mono_right hi.1.2⟩, ?_⟩
      apply PNat.eq
      exact hi.2.1
    calc
      ∑ i ∈ Finset.Icc (1 : ℕ+) m, spikeTerm i
        = ∑ i ∈ (Finset.Icc (1 : ℕ+) m).filter isPow, (Nat.log 2 (i : ℕ) : ℝ) * ‖x‖ := by
          rw [Finset.sum_filter]
      _ ≤ ∑ i ∈ (Finset.Icc 1 r).image p, (Nat.log 2 (i : ℕ) : ℝ) * ‖x‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ Finset.Icc 1 r, (k : ℝ) * ‖x‖ := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hlog : Nat.log 2 (p k : ℕ) = k := Nat.log_pow (by decide) k
            simp [hlog]
          · intro a _ b _ hab
            have hval : 2 ^ a = 2 ^ b := congrArg (fun q : ℕ+ ↦ (q : ℕ)) hab
            exact Nat.pow_right_injective (by decide) hval
  have hpow_le : (2 : ℝ) ^ r ≤ (m : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 m.ne_zero
  have hsum_k : ∑ k ∈ Finset.Icc 1 r, (k : ℝ) * ‖x‖ ≤ 2 * ((m : ℕ) : ℝ) * ‖x‖ := by
    rw [← Finset.sum_mul]
    have h1 := sum_nat_le_two_pow r
    have h2 : (2 : ℝ) ^ (r + 1) ≤ 2 * ((m : ℕ) : ℝ) := by
      rw [pow_succ']
      linarith
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg x)
  linarith

/-- On any nontrivial normed space `X`, the operator norms of the dyadic spike sequence are not
bounded above. -/
theorem not_bddAbove_norm_dyadicSpikeOpSeq [Nontrivial X] :
    ¬ BddAbove (Set.range fun i : ℕ+ ↦ ‖dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) i‖) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
  let nPos : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let idx : ℕ+ := ⟨2 ^ (nPos : ℕ), pow_pos (by decide) _⟩
  have hle : ‖dyadicSpikeOpSeq (𝕜 := 𝕜) (X := X) idx‖ ≤ M := hM ⟨idx, rfl⟩
  rw [dyadicSpikeOpSeq_pow_two nPos, norm_smul, RCLike.norm_natCast,
    ContinuousLinearMap.norm_id, mul_one] at hle
  have hgt : M < ((nPos : ℕ) : ℝ) := by
    have h1 : M ≤ max M 0 := le_max_left M 0
    have h2 : (n : ℝ) < ((nPos : ℕ) : ℝ) := by
      change (n : ℝ) < ((n + 1 : ℕ) : ℝ)
      push_cast
      linarith
    linarith
  linarith

end DyadicSpike

section MeanSensitivity

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Equivalent characterizations of mean sensitivity for a sequence of bounded linear operators
from a Banach space `X` to a normed space `Y`. -/
theorem meanSensitive_tfae [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    List.TFAE
      [IsMeanSensitive T,
        ∃ x : X, meanLimsup T x = ⊤,
        {x : X | meanLimsup T x = ⊤} ∈ residual X,
        {p : X × X | meanLimsup T (p.1 - p.2) = ⊤} ∈ residual (X × X),
        ∃ (y : ℕ → X) (N : ℕ → ℕ+),
          Bornology.IsBounded (Set.range y) ∧ (⨆ k : ℕ, cesaroNormAvgENN T (N k) (y k)) = ⊤,
        ∃ (y : ℕ → X) (N : ℕ → ℕ+),
          Filter.Tendsto y Filter.atTop (nhds 0) ∧
            0 < Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (N k) (y k)) Filter.atTop] := by
  tfae_have 1 → 2 := by
    intro hsens
    by_contra hnone
    push Not at hnone
    have hfin : ∀ x : X, meanSup T x < ⊤ := fun x ↦
      (meanLimsup_lt_top_iff_meanSup_lt_top T x).mp (lt_top_iff_ne_top.mpr (hnone x))
    have heq : IsMeanEquicontinuous T :=
      (isMeanEquicontinuous_iff_forall_meanSup_lt_top T).mpr hfin
    exact not_isMeanEquicontinuous_and_isMeanSensitive T ⟨heq, hsens⟩
  tfae_have 2 → 3 := by
    rintro ⟨x₀, hx₀⟩
    let D : Set X := {x : X | meanLimsup T x = ⊤}
    have hD_eq : D = ⋂ k : ℕ+, ⋃ n : ℕ+, ⋃ (_ : k ≤ n),
        {x : X | ((k : ℕ) : ℝ) < cesaroNormAvg T n x} := by
      ext x
      simp only [D, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, meanLimsup_eq_top_iff]
      constructor
      · intro h k
        obtain ⟨n, hn, hgt⟩ := h (k : ℕ) k
        exact ⟨n, hn, hgt⟩
      · intro h M N
        obtain ⟨m, hm⟩ := exists_nat_gt (max M (N : ℕ))
        let k : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
        obtain ⟨n, hkn, hgt⟩ := h k
        have hNk : N ≤ k := by
          rw [← PNat.coe_le_coe]
          have h1 : ((N : ℕ) : ℝ) < (m : ℝ) := (le_max_right M (N : ℕ)).trans_lt hm
          have h2 : (N : ℕ) < m := by exact_mod_cast h1
          change (N : ℕ) ≤ m + 1
          omega
        have hMk : M < ((k : ℕ) : ℝ) := by
          have h1 : M < (m : ℝ) := (le_max_left M (N : ℕ)).trans_lt hm
          have h2 : (m : ℝ) < ((k : ℕ) : ℝ) := by
            change (m : ℝ) < ((m + 1 : ℕ) : ℝ)
            push_cast
            linarith
          exact h1.trans h2
        exact ⟨n, hNk.trans hkn, hMk.trans hgt⟩
    have hD_Gδ : IsGδ D := by
      rw [hD_eq]
      refine IsGδ.iInter_of_isOpen fun k ↦ isOpen_iUnion fun n ↦ isOpen_iUnion fun _ ↦ ?_
      exact isOpen_lt continuous_const (continuous_cesaroNormAvg T n)
    have hD_dense : Dense D := by
      rw [Metric.dense_iff]
      intro x ε hε
      by_cases hx : x ∈ D
      · exact ⟨x, Metric.mem_ball_self hε, hx⟩
      · have hx₀_ne : x₀ ≠ 0 := by
          rintro rfl
          simp at hx₀
        have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
        let c : 𝕜 := ((ε / (2 * ‖x₀‖) : ℝ) : 𝕜)
        let y : X := x + c • x₀
        refine ⟨y, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - x = c • x₀ := by dsimp [y]; abel
          rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
          have hcalc : ε / (2 * ‖x₀‖) * ‖x₀‖ = ε / 2 := by field_simp [hx₀_pos.ne']
          linarith
        · change meanLimsup T y = ⊤
          have hc_pos : 0 < ‖c‖ := by
            dsimp [c]
            rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
            positivity
          have hcx₀ : meanLimsup T (c • x₀) = ⊤ := by
            rw [meanLimsup_smul, hx₀, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
          have htri : meanLimsup T (c • x₀) ≤ meanLimsup T y + meanLimsup T (-x) := by
            have heq : c • x₀ = y + (-x) := by dsimp [y]; abel
            rw [heq]
            exact meanLimsup_add_le T y (-x)
          rw [hcx₀, meanLimsup_neg, top_le_iff, ENNReal.add_eq_top] at htri
          exact htri.resolve_right hx
    exact residual_of_dense_Gδ hD_Gδ hD_dense
  tfae_have 3 → 4 := by
    intro hres
    let subMap : X × X → X := fun p ↦ p.1 - p.2
    have hcont : Continuous subMap := continuous_fst.sub continuous_snd
    have hopen : IsOpenMap subMap := by
      intro U hU
      rw [isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨⟨x, y⟩, hxyU, rfl⟩ := hz
      have hopen_x : IsOpen {u : X | (u, y) ∈ U} :=
        hU.preimage (continuous_id.prodMk continuous_const)
      have hopen_shift : IsOpen ((fun u : X ↦ u - y) '' {u : X | (u, y) ∈ U}) := by
        simpa [sub_eq_add_neg] using
          (Homeomorph.addRight (-y)).isOpenMap _ hopen_x
      refine Filter.mem_of_superset (hopen_shift.mem_nhds ⟨x, hxyU, rfl⟩) ?_
      rintro w ⟨u, huU, rfl⟩
      exact ⟨(u, y), huU, rfl⟩
    obtain ⟨t, ht_sub, ht_Gδ, ht_dense⟩ := mem_residual.mp hres
    have hpre_sub : subMap ⁻¹' t ⊆ {p : X × X | meanLimsup T (p.1 - p.2) = ⊤} :=
      fun p hp ↦ ht_sub hp
    exact mem_residual.mpr ⟨subMap ⁻¹' t, hpre_sub, ht_Gδ.preimage hcont, ht_dense.preimage hopen⟩
  tfae_have 4 → 5 := by
    intro hres
    have hne : {p : X × X | meanLimsup T (p.1 - p.2) = ⊤}.Nonempty :=
      (dense_of_mem_residual hres).nonempty
    obtain ⟨p, hp⟩ := hne
    change meanLimsup T (p.1 - p.2) = ⊤ at hp
    rw [meanLimsup_eq_top_iff] at hp
    choose N _ hN using fun k : ℕ ↦ hp (k : ℝ) 1
    refine ⟨fun _ ↦ p.1 - p.2, N, ?_, ?_⟩
    · exact Bornology.isBounded_singleton.subset (by
        rintro _ ⟨_, rfl⟩
        exact Set.mem_singleton _)
    · rw [eq_top_iff]
      refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_gt b.toReal
      refine lt_of_lt_of_le ?_ (le_iSup (fun j ↦ cesaroNormAvgENN T (N j) (p.1 - p.2)) k)
      rw [← ENNReal.ofReal_toReal hb.ne, ofReal_lt_cesaroNormAvgENN_iff _ _ _ ENNReal.toReal_nonneg]
      exact hk.trans (hN k)
  tfae_have 5 → 6 := by
    rintro ⟨z, N, hbdd, hsup⟩
    have hstep : ∀ k : ℕ, ∃ j : ℕ, ((k : ℝ) + 1) < cesaroNormAvg T (N j) (z j) := by
      intro k
      have hlt : ENNReal.ofReal ((k : ℝ) + 1) < ⨆ j : ℕ, cesaroNormAvgENN T (N j) (z j) := by
        rw [hsup]
        exact ENNReal.ofReal_lt_top
      obtain ⟨j, hj⟩ := lt_iSup_iff.mp hlt
      exact ⟨j, (ofReal_lt_cesaroNormAvgENN_iff T (N j) (z j) (by positivity)).mp hj⟩
    choose φ hφ using hstep
    let a : ℕ → ℝ := fun k ↦ cesaroNormAvg T (N (φ k)) (z (φ k))
    have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ lt_trans (by positivity) (hφ k)
    let y : ℕ → X := fun k ↦ (((a k)⁻¹ : ℝ) : 𝕜) • z (φ k)
    refine ⟨y, fun k ↦ N (φ k), ?_, ?_⟩
    · obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : X)
      have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
      have hnorm_le : ∀ k : ℕ, ‖y k‖ ≤ max R 0 / ((k : ℝ) + 1) := by
        intro k
        have hz_le : ‖z (φ k)‖ ≤ max R 0 := by
          have hmem : z (φ k) ∈ Metric.closedBall (0 : X) R := hR ⟨φ k, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          exact hmem.trans (le_max_left R 0)
        dsimp [y]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (ha_pos k)), inv_mul_eq_div]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact (div_le_div_of_nonneg_right hz_le (ha_pos k).le).trans
          (div_le_div_of_nonneg_left hR_nonneg hk_pos (hφ k).le)
      have hbound_tendsto : Filter.Tendsto (fun k : ℕ ↦ max R 0 / ((k : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := max R 0)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun k ↦ norm_nonneg (y k)) hnorm_le hbound_tendsto
    · have hconst : (fun k : ℕ ↦ cesaroNormAvgENN T (N (φ k)) (y k)) = fun _ ↦ 1 := by
        funext k
        rw [cesaroNormAvgENN_def]
        have havg : cesaroNormAvg T (N (φ k)) (y k) = 1 := by
          dsimp [y]
          rw [cesaroNormAvg_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (ha_pos k))]
          exact inv_mul_cancel₀ (ha_pos k).ne'
        rw [havg, ENNReal.ofReal_one]
      rw [hconst, Filter.liminf_const]
      exact zero_lt_one
  tfae_have 6 → 1 := by
    rintro ⟨y, N, hy_tendsto, hliminf_pos⟩
    obtain ⟨δ, hδ_pos, hδ_lt⟩ :
        ∃ δ : ℝ, 0 < δ ∧
          ENNReal.ofReal δ < Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (N k) (y k))
            Filter.atTop := by
      rcases eq_or_ne (Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (N k) (y k)) Filter.atTop) ⊤
        with htop | htop
      · exact ⟨1, one_pos, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hr : 0 < (Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (N k) (y k))
            Filter.atTop).toReal := ENNReal.toReal_pos hliminf_pos.ne' htop
        refine ⟨(Filter.liminf (fun k : ℕ ↦ cesaroNormAvgENN T (N k) (y k))
            Filter.atTop).toReal / 2, half_pos hr, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
    have hev_gt : ∀ᶠ k : ℕ in Filter.atTop, δ < cesaroNormAvg T (N k) (y k) := by
      filter_upwards [Filter.eventually_lt_of_lt_liminf hδ_lt] with k hk
      exact (ofReal_lt_cesaroNormAvgENN_iff T (N k) (y k) hδ_pos.le).mp hk
    have hN_atTop : Filter.Tendsto N Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      let C : ℝ := (Finset.Icc (1 : ℕ+) M).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩⟩
        (fun m ↦ (∑ i ∈ Finset.Icc (1 : ℕ+) m, ‖T i‖) / (m : ℕ))
      have hC_nonneg : 0 ≤ C := by
        have h1 : (0 : ℝ) ≤ (∑ i ∈ Finset.Icc (1 : ℕ+) 1, ‖T i‖) / ((1 : ℕ+) : ℕ) :=
          div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
        exact h1.trans (Finset.le_sup' (f := fun m : ℕ+ ↦
          (∑ i ∈ Finset.Icc (1 : ℕ+) m, ‖T i‖) / (m : ℕ))
          (Finset.mem_Icc.mpr ⟨le_rfl, one_le⟩))
      have hnorm_tendsto : Filter.Tendsto (fun k ↦ ‖y k‖) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hy_tendsto
      have hsmall : ∀ᶠ k in Filter.atTop, ‖y k‖ < δ / (C + 1) :=
        (tendsto_order.mp hnorm_tendsto).2 _ (by positivity)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hev_gt.and hsmall)
      refine ⟨K, fun k hk ↦ ?_⟩
      by_contra hltM
      push Not at hltM
      have hleM : N k ≤ M := hltM.le
      have hbound : cesaroNormAvg T (N k) (y k) ≤ C * ‖y k‖ := by
        refine (cesaroNormAvg_le_norm_mul T (N k) (y k)).trans ?_
        gcongr
        exact Finset.le_sup' (f := fun m : ℕ+ ↦
          (∑ i ∈ Finset.Icc (1 : ℕ+) m, ‖T i‖) / (m : ℕ))
          (Finset.mem_Icc.mpr ⟨one_le, hleM⟩)
      have hC_lt : C * ‖y k‖ < δ := by
        have h1 : C * ‖y k‖ ≤ C * (δ / (C + 1)) :=
          mul_le_mul_of_nonneg_left (hK k hk).2.le hC_nonneg
        have h2 : C * (δ / (C + 1)) < δ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          linarith
        exact h1.trans_lt h2
      linarith [(hK k hk).1]
    let Xn : ℕ+ → Set X := fun n ↦
      ⋃ m : ℕ+, ⋃ (_ : n ≤ m), {x : X | δ / 2 - 1 / ((n : ℕ) : ℝ) < cesaroNormAvg T m x}
    have hXn_open : ∀ n : ℕ+, IsOpen (Xn n) := fun n ↦
      isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦
        isOpen_lt continuous_const (continuous_cesaroNormAvg T m)
    have hXn_dense : ∀ n : ℕ+, Dense (Xn n) := by
      intro n
      rw [dense_iff_inter_open]
      intro U hU ⟨x, hxU⟩
      by_cases hx : x ∈ Xn n
      · exact ⟨x, hxU, hx⟩
      · have hnot : ∀ m : ℕ+, n ≤ m → cesaroNormAvg T m x ≤ δ / 2 - 1 / ((n : ℕ) : ℝ) := by
          intro m hnm
          by_contra hgt
          push Not at hgt
          exact hx (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hnm, hgt⟩⟩)
        have hU_ev : ∀ᶠ k in Filter.atTop, y k + x ∈ U := by
          have hadd : Filter.Tendsto (fun k ↦ y k + x) Filter.atTop (nhds x) := by
            simpa using hy_tendsto.add tendsto_const_nhds
          exact hadd.eventually (hU.mem_nhds hxU)
        have hN_ev : ∀ᶠ k in Filter.atTop, n ≤ N k :=
          hN_atTop.eventually (Filter.eventually_ge_atTop n)
        obtain ⟨k₀, hkU, hkN, hkgt⟩ := (hU_ev.and (hN_ev.and hev_gt)).exists
        refine ⟨y k₀ + x, hkU, Set.mem_iUnion.mpr ⟨N k₀, Set.mem_iUnion.mpr ⟨hkN, ?_⟩⟩⟩
        change δ / 2 - 1 / ((n : ℕ) : ℝ) < cesaroNormAvg T (N k₀) (y k₀ + x)
        have htri : cesaroNormAvg T (N k₀) (y k₀) ≤
            cesaroNormAvg T (N k₀) (y k₀ + x) + cesaroNormAvg T (N k₀) x := by
          have heq : y k₀ = (y k₀ + x) - x := by abel
          conv_lhs => rw [heq]
          exact cesaroNormAvg_sub_le T (N k₀) (y k₀ + x) x
        have hx_le := hnot (N k₀) hkN
        have hinv_pos : (0 : ℝ) < 1 / ((n : ℕ) : ℝ) := by positivity
        linarith
    have hres_X0 : (⋂ n : ℕ+, Xn n) ∈ residual X :=
      residual_of_dense_Gδ (IsGδ.iInter_of_isOpen hXn_open)
        (dense_iInter_of_isOpen hXn_open hXn_dense)
    have hX0_sub : (⋂ n : ℕ+, Xn n) ⊆ {x : X | ENNReal.ofReal (δ / 2) ≤ meanLimsup T x} := by
      intro x hx
      rw [Set.mem_ofPred_eq, ofReal_le_meanLimsup_iff T x (half_pos hδ_pos)]
      intro ε hε N
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
      let n : ℕ+ := max N ⟨m + 1, Nat.succ_pos m⟩
      have hxn : x ∈ Xn n := Set.mem_iInter.mp hx n
      obtain ⟨k, hnk, hgt⟩ := Set.mem_iUnion₂.mp hxn
      have hgt' : δ / 2 - 1 / ((n : ℕ) : ℝ) < cesaroNormAvg T k x := hgt
      have hinv_lt : 1 / ((n : ℕ) : ℝ) < ε := by
        have hn_ge : (m : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by
          have : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ≤ n := le_max_right _ _
          have : m + 1 ≤ (n : ℕ) := this
          exact_mod_cast this
        have h1 : 1 / ε < ((n : ℕ) : ℝ) := hm.trans (by linarith)
        have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
        rwa [div_lt_iff₀ hn_pos, mul_comm, ← div_lt_iff₀ hε]
      exact ⟨k, (le_max_left N _).trans hnk, by linarith⟩
    have hdense_half : Dense {x : X | ENNReal.ofReal (δ / 2) ≤ meanLimsup T x} :=
      (dense_of_mem_residual hres_X0).mono hX0_sub
    rw [isMeanSensitive_iff]
    refine ⟨δ / 4, by positivity, fun x ε hε ↦ ?_⟩
    obtain ⟨z, hz_ball, hz_mem⟩ := Metric.dense_iff.mp hdense_half 0 ε hε
    refine ⟨x + z, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right] at hz_ball
      simpa [sub_add_cancel_left, norm_neg] using hz_ball
    · have hsub : x - (x + z) = -z := by abel
      rw [hsub, meanLimsup_neg]
      have hlt : ENNReal.ofReal (δ / 4) < ENNReal.ofReal (δ / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos hδ_pos)).mpr (by linarith)
      exact hlt.trans_le hz_mem
  tfae_finish

/-- A sequence of bounded linear operators from a Banach space to a normed space is mean sensitive
if and only if some vector has infinite upper Cesàro norm limit. -/
theorem isMeanSensitive_iff_exists_meanLimsup_eq_top [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanSensitive T ↔ ∃ x : X, meanLimsup T x = ⊤ :=
  (meanSensitive_tfae T).out 1 2

/-- If `T` is mean sensitive on a Banach space `X`, then the set of vectors with infinite upper
Cesàro norm limit is residual in `X`. -/
theorem IsMeanSensitive.mem_residual_meanLimsup_eq_top [CompleteSpace X] {T : ℕ+ → X →L[𝕜] Y}
    (h : IsMeanSensitive T) : {x : X | meanLimsup T x = ⊤} ∈ residual X :=
  ((meanSensitive_tfae T).out 1 3).mp h

/-- If `T` is mean sensitive on a Banach space `X`, then the set of pairs `(x, y)` with infinite
upper Cesàro norm limit of `x - y` is residual in `X × X`. -/
theorem IsMeanSensitive.mem_residual_prod_meanLimsup_eq_top [CompleteSpace X] {T : ℕ+ → X →L[𝕜] Y}
    (h : IsMeanSensitive T) : {p : X × X | meanLimsup T (p.1 - p.2) = ⊤} ∈ residual (X × X) :=
  ((meanSensitive_tfae T).out 1 4).mp h

/-- Existence of a bounded sequence with unbounded Cesàro norm averages implies mean sensitivity
on a Banach space. -/
theorem isMeanSensitive_of_exists_bounded_iSup_eq_top [CompleteSpace X] {T : ℕ+ → X →L[𝕜] Y}
    (h : ∃ (y : ℕ → X) (N : ℕ → ℕ+),
      Bornology.IsBounded (Set.range y) ∧ (⨆ k : ℕ, cesaroNormAvgENN T (N k) (y k)) = ⊤) :
    IsMeanSensitive T :=
  ((meanSensitive_tfae T).out 5 1).mp h

/-- **Dichotomy theorem**: every sequence of bounded linear operators from a Banach space `X` to a
normed space `Y` is either mean equicontinuous or mean sensitive. -/
theorem isMeanEquicontinuous_or_isMeanSensitive [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanEquicontinuous T ∨ IsMeanSensitive T := by
  by_cases h : ∀ x : X, meanSup T x < ⊤
  · exact Or.inl ((isMeanEquicontinuous_iff_forall_meanSup_lt_top T).mpr h)
  · push Not at h
    obtain ⟨x, hx⟩ := h
    rw [top_le_iff] at hx
    have hlim : meanLimsup T x = ⊤ := by
      by_contra hne
      have hfin : meanSup T x < ⊤ :=
        (meanLimsup_lt_top_iff_meanSup_lt_top T x).mp (lt_top_iff_ne_top.mpr hne)
      exact hfin.ne hx
    exact Or.inr ((isMeanSensitive_iff_exists_meanLimsup_eq_top T).mpr ⟨x, hlim⟩)

/-- A sequence of bounded linear operators from a Banach space to a normed space is mean
equicontinuous if and only if it is not mean sensitive. -/
theorem isMeanEquicontinuous_iff_not_isMeanSensitive [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanEquicontinuous T ↔ ¬ IsMeanSensitive T :=
  ⟨fun h hs ↦ not_isMeanEquicontinuous_and_isMeanSensitive T ⟨h, hs⟩,
    fun hns ↦ (isMeanEquicontinuous_or_isMeanSensitive T).resolve_right hns⟩

end MeanSensitivity

end Papers.arxiv_2511_06207
