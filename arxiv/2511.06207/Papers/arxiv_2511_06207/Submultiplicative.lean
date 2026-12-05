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

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.arxiv_2511_06207.Defs

import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2511_06207.MeanEquicontinuity
import Papers.arxiv_2511_06207.MeanLiYorke

/-!
# Mean Li-Yorke Chaos for Submultiplicative Sequences of Operators

This file formalizes the theory of mean Li-Yorke chaos and dense mean Li-Yorke chaos for
submultiplicative sequences of bounded linear operators on normed and Banach spaces from the first
half of Section 4 of *Mean Li-Yorke chaos for a sequence of operators on Banach spaces*
(`main.tex`, `arXiv:2511.06207v1`) under standard Lean axioms:

- Scalar-power submultiplicativity: for any submultiplicative positive scalar sequence `c` and
  bounded linear operator `S`, the sequence `i ↦ c i • S ^ i` is submultiplicative.
- Restriction of operator sequences to invariant submodules `Z`, preserving Cesàro norm averages,
  upper and lower Cesàro norm limits, absolute mean irregularity, and submultiplicativity.
- Upgrade of proximal (and hence mean proximal) pairs to mean asymptotic pairs for mean
  equicontinuous submultiplicative operator sequences, together with mean sensitivity from the
  existence of an absolutely mean semi-irregular vector on a Banach space.
- Equivalent characterizations of dense mean Li-Yorke pairs, dense absolutely mean semi-irregular
  vectors, residual absolutely mean irregular vectors, dense mean proximal relation plus mean
  sensitivity, and dense mean proximal cell at `0` plus a vector with positive upper Cesàro norm
  limit on Banach spaces, and equivalence with dense mean Li-Yorke chaos on separable Banach
  spaces.

## Main declarations

- `Papers.arxiv_2511_06207.isSubmultiplicativeOpSeq_smul_pow`
- `Papers.arxiv_2511_06207.restrictOpSeq`, `Papers.arxiv_2511_06207.restrictOpSeq_def`,
  `Papers.arxiv_2511_06207.coe_restrictOpSeq_apply`,
  `Papers.arxiv_2511_06207.cesaroNormAvg_restrictOpSeq`,
  `Papers.arxiv_2511_06207.cesaroNormAvgENN_restrictOpSeq`,
  `Papers.arxiv_2511_06207.meanLimsup_restrictOpSeq`,
  `Papers.arxiv_2511_06207.meanLiminf_restrictOpSeq`,
  `Papers.arxiv_2511_06207.isAbsMeanSemiIrregular_restrictOpSeq_iff`,
  `Papers.arxiv_2511_06207.isAbsMeanIrregular_restrictOpSeq_iff`,
  `Papers.arxiv_2511_06207.IsSubmultiplicativeOpSeq.restrictOpSeq`
- `Papers.arxiv_2511_06207.isMeanAsymptoticPair_of_forall_pos_exists_norm_sub_lt`,
  `Papers.arxiv_2511_06207.IsProximalPair.isMeanAsymptoticPair`,
  `Papers.arxiv_2511_06207.IsMeanProximalPair.isMeanAsymptoticPair`
- `Papers.arxiv_2511_06207.isMeanSensitive_of_exists_isAbsMeanSemiIrregular`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeChaotic.isMeanSensitive`
- `Papers.arxiv_2511_06207.IsDenselyMeanLiYorkeChaotic.dense_setOf_isMeanLiYorkePair`,
  `Papers.arxiv_2511_06207.denselyMeanLiYorkeSubmultiplicative_banach_tfae`,
  `Papers.arxiv_2511_06207.denselyMeanLiYorkeChaotic_submultiplicative_tfae`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_dense_isMeanLiYorkePair`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_dense_isAbsMeanSemiIrregular`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_mem_residual_isAbsMeanIrregular`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_dense_mprox_and_isMeanSensitive`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_dense_mproxCell_zero_and_exists_pos`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_isDenselyMeanLiYorkeExtremeChaotic`

## Source correspondence

Corresponds to Section 4 (`\label{sec:LYsub}`, lines 967–1064) of
`main.tex` (`arXiv:2511.06207v1`):
- Inline observation (line 987): `Papers.arxiv_2511_06207.isSubmultiplicativeOpSeq_smul_pow`.
- Lemma (`\label{lem:mprox-masym}`, lines 989–1011):
  `Papers.arxiv_2511_06207.isMeanAsymptoticPair_of_forall_pos_exists_norm_sub_lt`,
  `Papers.arxiv_2511_06207.IsProximalPair.isMeanAsymptoticPair`,
  `Papers.arxiv_2511_06207.IsMeanProximalPair.isMeanAsymptoticPair`.
- Corollary (lines 1013–1026):
  `Papers.arxiv_2511_06207.isMeanSensitive_of_exists_isAbsMeanSemiIrregular`,
  `Papers.arxiv_2511_06207.IsMeanLiYorkeChaotic.isMeanSensitive`.
- Theorem (`\label{thm:equi-dmlyc}`, lines 1030–1057):
  `Papers.arxiv_2511_06207.denselyMeanLiYorkeChaotic_submultiplicative_tfae`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_dense_mprox_and_isMeanSensitive`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeChaotic_iff_dense_mproxCell_zero_and_exists_pos`.
- Remark (`\label{rem:separability-of-X-2}`, lines 1059–1063):
  `Papers.arxiv_2511_06207.denselyMeanLiYorkeSubmultiplicative_banach_tfae`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2511_06207

section ExamplesAndRestriction

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If `c : ℕ+ → ℝ` is a submultiplicative sequence of positive scalars and `S : X →L[𝕜] X` is a
bounded linear operator, then `i ↦ (algebraMap ℝ 𝕜 (c i)) • S ^ (i : ℕ)` is a submultiplicative
operator sequence (with submultiplicativity constant `1`). -/
theorem isSubmultiplicativeOpSeq_smul_pow {c : ℕ+ → ℝ}
    (hc : IsSubmultiplicativeScalarSeq c) (S : X →L[𝕜] X) :
    IsSubmultiplicativeOpSeq (fun i : ℕ+ ↦ (algebraMap ℝ 𝕜 (c i)) • (S ^ (i : ℕ))) := by
  rw [isSubmultiplicativeScalarSeq_iff] at hc
  rw [isSubmultiplicativeOpSeq_iff]
  refine ⟨1, one_pos, fun z i m ↦ ?_⟩
  have hnorm_c : ∀ n : ℕ+, ‖algebraMap ℝ 𝕜 (c n)‖ = c n := fun n ↦ by
    rw [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, abs_of_pos (hc.1 n)]
  have hpow : (S ^ ((i + m : ℕ+) : ℕ)) z = (S ^ (i : ℕ)) ((S ^ (m : ℕ)) z) := by
    rw [PNat.add_coe, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp only [smul_apply, map_smul, norm_smul, hnorm_c, hpow, one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_comm (c i) (c m) ▸ hc.2 i m) (norm_nonneg _)

/-- The restriction of an operator sequence `T : ℕ+ → X →L[𝕜] X` to a `T`-invariant submodule
`Z : Submodule 𝕜 X`. -/
def restrictOpSeq (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (i : ℕ+) : Z →L[𝕜] Z :=
  (T i).restrict (hZ i)

/-- Definitional unfolding of `restrictOpSeq`. -/
theorem restrictOpSeq_def (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (i : ℕ+) :
    restrictOpSeq T Z hZ i = (T i).restrict (hZ i) := by
  unfold restrictOpSeq
  rfl

/-- Applying `restrictOpSeq T Z hZ i` to `z : Z` and coercing back to `X` agrees with `T i z`. -/
@[simp, grind =]
theorem coe_restrictOpSeq_apply (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (i : ℕ+) (z : Z) :
    ((restrictOpSeq T Z hZ i z : Z) : X) = T i z := by
  rw [restrictOpSeq_def, ContinuousLinearMap.coe_restrict_apply]

/-- Restricting `T` to an invariant submodule `Z` preserves `cesaroNormAvg`. -/
@[simp, grind =]
theorem cesaroNormAvg_restrictOpSeq (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (n : ℕ+) (z : Z) :
    cesaroNormAvg (restrictOpSeq T Z hZ) n z = cesaroNormAvg T n (z : X) := by
  simp [cesaroNormAvg_def]

/-- Restricting `T` to an invariant submodule `Z` preserves `cesaroNormAvgENN`. -/
@[simp, grind =]
theorem cesaroNormAvgENN_restrictOpSeq (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (n : ℕ+) (z : Z) :
    cesaroNormAvgENN (restrictOpSeq T Z hZ) n z = cesaroNormAvgENN T n (z : X) := by
  simp [cesaroNormAvgENN_def]

/-- Restricting `T` to an invariant submodule `Z` preserves `meanLimsup`. -/
@[simp, grind =]
theorem meanLimsup_restrictOpSeq (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (z : Z) :
    meanLimsup (restrictOpSeq T Z hZ) z = meanLimsup T (z : X) := by
  simp [meanLimsup_def]

/-- Restricting `T` to an invariant submodule `Z` preserves `meanLiminf`. -/
@[simp, grind =]
theorem meanLiminf_restrictOpSeq (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (z : Z) :
    meanLiminf (restrictOpSeq T Z hZ) z = meanLiminf T (z : X) := by
  simp [meanLiminf_def]

/-- A vector `z : Z` in an invariant submodule is absolutely mean semi-irregular for the
restricted sequence `restrictOpSeq T Z hZ` if and only if `(z : X)` is absolutely mean
semi-irregular for `T`. -/
@[grind =]
theorem isAbsMeanSemiIrregular_restrictOpSeq_iff (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (z : Z) :
    IsAbsMeanSemiIrregular (restrictOpSeq T Z hZ) z ↔ IsAbsMeanSemiIrregular T (z : X) := by
  simp

/-- A vector `z : Z` in an invariant submodule is absolutely mean irregular for the restricted
sequence `restrictOpSeq T Z hZ` if and only if `(z : X)` is absolutely mean irregular for `T`. -/
@[grind =]
theorem isAbsMeanIrregular_restrictOpSeq_iff (T : ℕ+ → X →L[𝕜] X) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) (z : Z) :
    IsAbsMeanIrregular (restrictOpSeq T Z hZ) z ↔ IsAbsMeanIrregular T (z : X) := by
  simp

/-- Restricting a submultiplicative operator sequence `T` to a `T`-invariant submodule `Z` yields
a submultiplicative operator sequence on `Z`. -/
theorem IsSubmultiplicativeOpSeq.restrictOpSeq {T : ℕ+ → X →L[𝕜] X}
    (hsub : IsSubmultiplicativeOpSeq T) (Z : Submodule 𝕜 X)
    (hZ : ∀ (i : ℕ+), ∀ z ∈ Z, T i z ∈ Z) :
    IsSubmultiplicativeOpSeq (Papers.arxiv_2511_06207.restrictOpSeq T Z hZ) := by
  rw [isSubmultiplicativeOpSeq_iff] at hsub ⊢
  obtain ⟨C, hC, hbound⟩ := hsub
  refine ⟨C, hC, fun z i m ↦ ?_⟩
  simpa using hbound (z : X) i m

end ExamplesAndRestriction

section ProximalToMeanAsymptotic

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma meanLimsup_le_of_submultiplicative_bound {T : ℕ+ → X →L[𝕜] X} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ (z : X) (i m : ℕ+), ‖T (i + m) z‖ ≤ C * ‖T i (T m z)‖)
    (z : X) (k : ℕ+) :
    meanLimsup T z ≤ ENNReal.ofReal C * meanLimsup T (T k z) := by
  rw [← meanLimsup_shift_eq T k z, meanLimsup_def, meanLimsup_def,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
  have havg : cesaroNormAvg (fun i ↦ T (i + k)) n z ≤ C * cesaroNormAvg T n (T k z) := by
    rw [cesaroNormAvg_def, cesaroNormAvg_def, ← mul_div_assoc, Finset.mul_sum]
    gcongr with i _
    exact hbound z i k
  rw [cesaroNormAvgENN_def, cesaroNormAvgENN_def, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal havg

/-- For a mean equicontinuous submultiplicative operator sequence `T` on a normed space `X`, any
pair `(x, y)` admitting arbitrarily small orbital differences `‖T k x - T k y‖` is mean
asymptotic. -/
theorem isMeanAsymptoticPair_of_forall_pos_exists_norm_sub_lt {T : ℕ+ → X →L[𝕜] X}
    (hsub : IsSubmultiplicativeOpSeq T) (heq : IsMeanEquicontinuous T) {x y : X}
    (hprox : ∀ δ > 0, ∃ k : ℕ+, ‖T k x - T k y‖ < δ) :
    IsMeanAsymptoticPair T x y := by
  rw [isSubmultiplicativeOpSeq_iff] at hsub
  obtain ⟨C, hC, hbound⟩ := hsub
  rw [isMeanEquicontinuous_iff] at heq
  have hlt_all : ∀ ε > 0, meanLimsup T (x - y) < ENNReal.ofReal (C * ε) := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := heq ε hε
    obtain ⟨k, hk⟩ := hprox δ hδ
    have hk' : ‖T k (x - y) - 0‖ < δ := by simpa [map_sub] using hk
    have hlim_k : meanLimsup T (T k (x - y)) < ENNReal.ofReal ε := by
      simpa using hδ_bound (T k (x - y)) 0 hk'
    have hmul_lt : ENNReal.ofReal C * meanLimsup T (T k (x - y)) <
        ENNReal.ofReal C * ENNReal.ofReal ε := by
      simpa [mul_comm] using
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top hlim_k
    rw [← ENNReal.ofReal_mul hC.le] at hmul_lt
    exact (meanLimsup_le_of_submultiplicative_bound hC.le hbound (x - y) k).trans_lt hmul_lt
  have hzero : meanLimsup T (x - y) = 0 := by
    by_contra hne
    have hlt_top : meanLimsup T (x - y) < ⊤ :=
      (hlt_all 1 one_pos).trans ENNReal.ofReal_lt_top
    have hr_pos : 0 < (meanLimsup T (x - y)).toReal :=
      ENNReal.toReal_pos hne hlt_top.ne
    have hlt_half := hlt_all ((meanLimsup T (x - y)).toReal / (2 * C)) (by positivity)
    have hmul_eq : C * ((meanLimsup T (x - y)).toReal / (2 * C)) =
        (meanLimsup T (x - y)).toReal / 2 := by
      field_simp [hC.ne']
    rw [hmul_eq] at hlt_half
    conv_lhs at hlt_half => rw [← ENNReal.ofReal_toReal hlt_top.ne]
    have hreal_lt := (ENNReal.ofReal_lt_ofReal_iff (half_pos hr_pos)).mp hlt_half
    linarith
  rw [isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto]
  exact hzero

/-- Every proximal pair for a mean equicontinuous submultiplicative operator sequence `T` on a
normed space `X` is mean asymptotic. -/
theorem IsProximalPair.isMeanAsymptoticPair {T : ℕ+ → X →L[𝕜] X} {x y : X}
    (h : IsProximalPair T x y) (hsub : IsSubmultiplicativeOpSeq T)
    (heq : IsMeanEquicontinuous T) :
    IsMeanAsymptoticPair T x y := by
  rw [isProximalPair_iff] at h
  exact isMeanAsymptoticPair_of_forall_pos_exists_norm_sub_lt hsub heq fun δ hδ ↦
    let ⟨k, _, hk⟩ := h δ hδ 1
    ⟨k, hk⟩

/-- Every mean proximal pair for a mean equicontinuous submultiplicative operator sequence `T` on
a normed space `X` is mean asymptotic. -/
theorem IsMeanProximalPair.isMeanAsymptoticPair {T : ℕ+ → X →L[𝕜] X} {x y : X}
    (h : IsMeanProximalPair T x y) (hsub : IsSubmultiplicativeOpSeq T)
    (heq : IsMeanEquicontinuous T) :
    IsMeanAsymptoticPair T x y :=
  h.isProximalPair.isMeanAsymptoticPair hsub heq

/-- If a submultiplicative sequence of bounded linear operators on a Banach space admits an
absolutely mean semi-irregular vector, then it is mean sensitive. -/
theorem isMeanSensitive_of_exists_isAbsMeanSemiIrregular [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T)
    (h : ∃ x : X, IsAbsMeanSemiIrregular T x) :
    IsMeanSensitive T := by
  by_contra hns
  have heq : IsMeanEquicontinuous T :=
    (isMeanEquicontinuous_or_isMeanSensitive T).resolve_right hns
  obtain ⟨x, hx⟩ := h
  rw [isAbsMeanSemiIrregular_iff] at hx
  have hmprox : IsMeanProximalPair T x 0 := by
    rw [isMeanProximalPair_iff, sub_zero]
    exact hx.1
  have hmasym : IsMeanAsymptoticPair T x 0 := hmprox.isMeanAsymptoticPair hsub heq
  rw [isMeanAsymptoticPair_iff, sub_zero, ← meanLimsup_eq_zero_iff_tendsto] at hmasym
  exact hx.2.ne' hmasym

/-- Every mean Li-Yorke chaotic submultiplicative sequence of bounded linear operators on a Banach
space is mean sensitive. -/
theorem IsMeanLiYorkeChaotic.isMeanSensitive [CompleteSpace X] {T : ℕ+ → X →L[𝕜] X}
    (h : IsMeanLiYorkeChaotic T) (hsub : IsSubmultiplicativeOpSeq T) :
    IsMeanSensitive T :=
  isMeanSensitive_of_exists_isAbsMeanSemiIrregular hsub
    ((isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular T).mp h)

end ProximalToMeanAsymptotic

section DenseMeanLiYorkeSubmultiplicative

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Every densely mean Li-Yorke chaotic sequence of bounded linear operators between normed spaces
has a dense set of mean Li-Yorke pairs in `X × X`. -/
theorem IsDenselyMeanLiYorkeChaotic.dense_setOf_isMeanLiYorkePair
    {T : ℕ+ → X →L[𝕜] Y} (h : IsDenselyMeanLiYorkeChaotic T) :
    Dense {p : X × X | IsMeanLiYorkePair T p.1 p.2} := by
  rw [isDenselyMeanLiYorkeChaotic_iff] at h
  obtain ⟨K, hK_dense, hK_uncnt, hK_scr⟩ := h
  rw [isMeanLiYorkeScrambled_iff] at hK_scr
  obtain ⟨u₁, _, u₂, _, hu₁₂⟩ := Set.not_subsingleton_iff.mp
    (fun hsub ↦ hK_uncnt hsub.countable)
  have : Nontrivial X := ⟨⟨u₁, u₂, hu₁₂⟩⟩
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  rw [dense_iff_inter_open]
  intro W hW ⟨⟨a, b⟩, habW⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.mp hW a b habW
  obtain ⟨x, hxU, hxK⟩ := hK_dense.inter_open_nonempty U hU ⟨a, haU⟩
  have hopen_sdiff : IsOpen (V \ {x}) := hV.sdiff isClosed_singleton
  have hne_sdiff : (V \ {x}).Nonempty := by
    by_cases hbx : b = x
    · subst hbx
      exact (𝓝[≠] b).nonempty_of_mem (sdiff_mem_nhdsWithin_compl (hV.mem_nhds hbV) {b})
    · exact ⟨b, hbV, hbx⟩
  obtain ⟨y, ⟨hyV, hy_ne⟩, hyK⟩ := hK_dense.inter_open_nonempty (V \ {x}) hopen_sdiff hne_sdiff
  have hxy : x ≠ y := fun heq ↦ hy_ne heq.symm
  exact ⟨(x, y), hUV ⟨hxU, hyV⟩, hK_scr hxK hyK hxy⟩

end DenseMeanLiYorkeSubmultiplicative

section SubmultiplicativeCharacterizations

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma dense_absMeanSemiIrregular_of_dense_meanLiYorkePair
    (T : ℕ+ → X →L[𝕜] X) (hd : Dense {p : X × X | IsMeanLiYorkePair T p.1 p.2}) :
    Dense {x : X | IsAbsMeanSemiIrregular T x} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z, hzU⟩
  have hV_open : IsOpen ((fun p : X × X ↦ p.1 - p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.sub continuous_snd)
  have hV_ne : ((fun p : X × X ↦ p.1 - p.2) ⁻¹' U).Nonempty :=
    ⟨(z, 0), by simpa using hzU⟩
  obtain ⟨⟨x, y⟩, hxyU, hxyP⟩ := hd.inter_open_nonempty _ hV_open hV_ne
  rw [Set.mem_ofPred_eq, isMeanLiYorkePair_iff] at hxyP
  exact ⟨x - y, hxyU, (isAbsMeanSemiIrregular_iff T (x - y)).mpr hxyP⟩

private lemma dense_mprox_and_isMeanSensitive_of_dense_mproxCell_zero_and_exists_pos
    [CompleteSpace X] {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T)
    (h : Dense (MProxCell T 0) ∧ ∃ x : X, 0 < meanLimsup T x) :
    Dense (MProx T) ∧ IsMeanSensitive T := by
  obtain ⟨hd_cell, x₀, hx₀⟩ := h
  refine ⟨(dense_MProxCell_zero_iff_dense_MProx T).mp hd_cell, ?_⟩
  have hres_cell : MProxCell T 0 ∈ residual X :=
    residual_of_dense_Gδ (isGδ_MProxCell T 0) hd_cell
  have hex_semi : ∃ u : X, IsAbsMeanSemiIrregular T u := by
    by_contra hno
    push Not at hno
    have hsub_asym : MProxCell T 0 ⊆ MAsymCell T 0 := by
      intro u hu
      have hu_liminf : meanLiminf T u = 0 := by simpa using hu
      have hu_limsup_zero : meanLimsup T u = 0 := by
        by_contra hpos_ne
        have hpos : 0 < meanLimsup T u := pos_iff_ne_zero.mpr hpos_ne
        exact hno u ((isAbsMeanSemiIrregular_iff T u).mpr ⟨hu_liminf, hpos⟩)
      rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto,
        zero_sub, meanLimsup_neg]
      exact hu_limsup_zero
    have huniv : MAsymCell T 0 = Set.univ :=
      MAsymCell_zero_eq_univ_of_mem_residual (Filter.mem_of_superset hres_cell hsub_asym)
    have hx₀_mem : x₀ ∈ MAsymCell T 0 := huniv ▸ Set.mem_univ x₀
    rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto,
      zero_sub, meanLimsup_neg] at hx₀_mem
    exact hx₀.ne' hx₀_mem
  exact isMeanSensitive_of_exists_isAbsMeanSemiIrregular hsub hex_semi

/-- On any Banach space `X` (without assuming separability), for a submultiplicative sequence `T`
of bounded linear operators on `X`, density of mean Li-Yorke pairs, density of absolutely mean
semi-irregular vectors, residuality of absolutely mean irregular vectors, density of `MProx T`
together with mean sensitivity, and density of `MProxCell T 0` together with existence of a vector
having positive upper Cesàro norm limit are all equivalent. -/
theorem denselyMeanLiYorkeSubmultiplicative_banach_tfae [CompleteSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    List.TFAE
      [Dense {p : X × X | IsMeanLiYorkePair T p.1 p.2},
        Dense {x : X | IsAbsMeanSemiIrregular T x},
        {x : X | IsAbsMeanIrregular T x} ∈ residual X,
        Dense (MProx T) ∧ IsMeanSensitive T,
        Dense (MProxCell T 0) ∧ ∃ x : X, 0 < meanLimsup T x] := by
  tfae_have 1 → 2 := dense_absMeanSemiIrregular_of_dense_meanLiYorkePair T
  tfae_have 2 → 5 := by
    intro hd
    refine ⟨hd.mono fun x hx ↦ ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, isAbsMeanSemiIrregular_iff] at hx
      simp [hx.1]
    · obtain ⟨x₀, hx₀⟩ := hd.nonempty
      exact ⟨x₀, ((isAbsMeanSemiIrregular_iff T x₀).mp hx₀).2⟩
  tfae_have 5 → 4 := dense_mprox_and_isMeanSensitive_of_dense_mproxCell_zero_and_exists_pos hsub
  tfae_have 4 → 3 := ((meanLiYorkeExtreme_banach_tfae T).out 5 4).mp
  tfae_have 3 → 1 := by
    intro hres
    have hd_ext : Dense {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2} :=
      ((meanLiYorkeExtreme_banach_tfae T).out 4 1).mp hres
    refine hd_ext.mono fun p hp ↦ ?_
    rw [Set.mem_ofPred_eq, isMeanLiYorkeExtremePair_iff] at hp
    exact (isMeanLiYorkePair_iff T p.1 p.2).mpr ⟨hp.1, hp.2 ▸ ENNReal.zero_lt_top⟩
  tfae_finish

/-- For a submultiplicative sequence `T` of bounded linear operators on a separable Banach space
`X`, dense mean Li-Yorke chaos, density of mean Li-Yorke pairs, density of absolutely mean
semi-irregular vectors, residuality of absolutely mean irregular vectors, density of `MProx T`
together with mean sensitivity, and density of `MProxCell T 0` together with existence of a vector
having positive upper Cesàro norm limit are all equivalent. -/
theorem denselyMeanLiYorkeChaotic_submultiplicative_tfae
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    List.TFAE
      [IsDenselyMeanLiYorkeChaotic T,
        Dense {p : X × X | IsMeanLiYorkePair T p.1 p.2},
        Dense {x : X | IsAbsMeanSemiIrregular T x},
        {x : X | IsAbsMeanIrregular T x} ∈ residual X,
        Dense (MProx T) ∧ IsMeanSensitive T,
        Dense (MProxCell T 0) ∧ ∃ x : X, 0 < meanLimsup T x] := by
  have hbanach := denselyMeanLiYorkeSubmultiplicative_banach_tfae hsub
  tfae_have 1 → 2 := IsDenselyMeanLiYorkeChaotic.dense_setOf_isMeanLiYorkePair
  tfae_have 2 → 3 := (hbanach.out 1 2).mp
  tfae_have 3 → 6 := (hbanach.out 2 5).mp
  tfae_have 6 → 5 := (hbanach.out 5 4).mp
  tfae_have 5 → 4 := (hbanach.out 4 3).mp
  tfae_have 4 → 1 := by
    intro hres
    have hext : IsDenselyMeanLiYorkeExtremeChaotic T :=
      ((denselyMeanLiYorkeExtremeChaotic_tfae T).out 6 2).mp hres
    rw [isDenselyMeanLiYorkeExtremeChaotic_iff] at hext
    obtain ⟨K, hK_dense, hK_uncnt, hK_scr⟩ := hext
    rw [isDenselyMeanLiYorkeChaotic_iff]
    refine ⟨K, hK_dense, hK_uncnt, ?_⟩
    rw [isMeanLiYorkeScrambled_iff]
    intro x hx y hy hxy
    have hpair := (isMeanLiYorkeExtremeScrambled_iff T K).mp hK_scr hx hy hxy
    rw [isMeanLiYorkeExtremePair_iff] at hpair
    exact (isMeanLiYorkePair_iff T x y).mpr ⟨hpair.1, hpair.2 ▸ ENNReal.zero_lt_top⟩
  tfae_finish

/-- On a separable Banach space `X`, a submultiplicative operator sequence `T` is densely mean
Li-Yorke chaotic if and only if its set of mean Li-Yorke pairs is dense in `X × X`. -/
theorem isDenselyMeanLiYorkeChaotic_iff_dense_isMeanLiYorkePair
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    IsDenselyMeanLiYorkeChaotic T ↔ Dense {p : X × X | IsMeanLiYorkePair T p.1 p.2} :=
  (denselyMeanLiYorkeChaotic_submultiplicative_tfae hsub).out 1 2

/-- On a separable Banach space `X`, a submultiplicative operator sequence `T` is densely mean
Li-Yorke chaotic if and only if its set of absolutely mean semi-irregular vectors is dense in
`X`. -/
theorem isDenselyMeanLiYorkeChaotic_iff_dense_isAbsMeanSemiIrregular
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    IsDenselyMeanLiYorkeChaotic T ↔ Dense {x : X | IsAbsMeanSemiIrregular T x} :=
  (denselyMeanLiYorkeChaotic_submultiplicative_tfae hsub).out 1 3

/-- On a separable Banach space `X`, a submultiplicative operator sequence `T` is densely mean
Li-Yorke chaotic if and only if its set of absolutely mean irregular vectors is residual in
`X`. -/
theorem isDenselyMeanLiYorkeChaotic_iff_mem_residual_isAbsMeanIrregular
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    IsDenselyMeanLiYorkeChaotic T ↔ {x : X | IsAbsMeanIrregular T x} ∈ residual X :=
  (denselyMeanLiYorkeChaotic_submultiplicative_tfae hsub).out 1 4

/-- On a separable Banach space `X`, a submultiplicative operator sequence `T` is densely mean
Li-Yorke chaotic if and only if `MProx T` is dense in `X × X` and `T` is mean sensitive. -/
theorem isDenselyMeanLiYorkeChaotic_iff_dense_mprox_and_isMeanSensitive
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    IsDenselyMeanLiYorkeChaotic T ↔ Dense (MProx T) ∧ IsMeanSensitive T :=
  (denselyMeanLiYorkeChaotic_submultiplicative_tfae hsub).out 1 5

/-- On a separable Banach space `X`, a submultiplicative operator sequence `T` is densely mean
Li-Yorke chaotic if and only if `MProxCell T 0` is dense in `X` and some vector has strictly
positive upper Cesàro norm limit. -/
theorem isDenselyMeanLiYorkeChaotic_iff_dense_mproxCell_zero_and_exists_pos
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    IsDenselyMeanLiYorkeChaotic T ↔
      Dense (MProxCell T 0) ∧ ∃ x : X, 0 < meanLimsup T x :=
  (denselyMeanLiYorkeChaotic_submultiplicative_tfae hsub).out 1 6

/-- On a separable Banach space `X`, a submultiplicative operator sequence `T` is densely mean
Li-Yorke chaotic if and only if it is densely mean Li-Yorke extremely chaotic. -/
theorem isDenselyMeanLiYorkeChaotic_iff_isDenselyMeanLiYorkeExtremeChaotic
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {T : ℕ+ → X →L[𝕜] X} (hsub : IsSubmultiplicativeOpSeq T) :
    IsDenselyMeanLiYorkeChaotic T ↔ IsDenselyMeanLiYorkeExtremeChaotic T :=
  (isDenselyMeanLiYorkeChaotic_iff_dense_mprox_and_isMeanSensitive hsub).trans
    (isDenselyMeanLiYorkeExtremeChaotic_iff_dense_mprox_and_isMeanSensitive T).symm

end SubmultiplicativeCharacterizations

end Papers.arxiv_2511_06207
