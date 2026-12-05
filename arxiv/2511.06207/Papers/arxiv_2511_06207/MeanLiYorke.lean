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

public import Papers.arxiv_2511_06207.Defs

import PaperLib.Topology.Baire.Mycielski
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2511_06207.MeanEquicontinuity

/-!
# Mean Li-Yorke Chaos for a Sequence of Operators

This file formalizes the general theory of mean proximal and mean asymptotic relations, mean
Li-Yorke chaos, mean Li-Yorke extreme chaos, and dense mean Li-Yorke $\delta$- and extreme chaos
for sequences of bounded linear operators from a normed or Banach space $X$ to a normed space $Y$
(`main.tex`, `arXiv:2511.06207v1`) under standard Lean axioms:

- $G_\delta$ regularity of mean proximal cells, the mean proximal relation, upper Cesàro norm
  level sets, absolutely mean irregular vectors, and mean Li-Yorke extreme pairs.
- Translation invariance of mean asymptotic and mean proximal cells, equivalence of cell density
  at $0$ with relation density on $X \times X$, and collapse of a residual mean asymptotic cell
  at $0$ to the whole Banach space $X$.
- Equivalence of mean Li-Yorke chaos (resp. extreme chaos) with existence of a single mean
  Li-Yorke pair (resp. extreme pair) or an absolutely mean semi-irregular (resp. irregular) vector.
- Equivalence of dense/residual mean Li-Yorke extreme pairs, dense/residual absolutely mean
  irregular vectors, and dense mean proximal relation together with mean sensitivity on Banach
  spaces, plus equivalence with dense mean Li-Yorke $\delta$-chaos and dense mean Li-Yorke extreme
  chaos on separable Banach spaces via the dense $\sigma$-Cantor Mycielski theorem.

## Main declarations

- `Papers.arxiv_2511_06207.isGδ_MProxCell`, `Papers.arxiv_2511_06207.isGδ_MProx`,
  `Papers.arxiv_2511_06207.isGδ_setOf_ofReal_le_meanLimsup_sub`,
  `Papers.arxiv_2511_06207.isGδ_setOf_ofReal_le_meanLimsup_prod`,
  `Papers.arxiv_2511_06207.isGδ_setOf_meanLimsup_sub_eq_top`,
  `Papers.arxiv_2511_06207.isGδ_setOf_meanLimsup_prod_eq_top`,
  `Papers.arxiv_2511_06207.isGδ_setOf_isMeanLiYorkeExtremePair`,
  `Papers.arxiv_2511_06207.isGδ_setOf_isAbsMeanIrregular`
- `Papers.arxiv_2511_06207.MAsymCell_eq_vadd_zero`,
  `Papers.arxiv_2511_06207.MAsymCell_eq_image_add_zero`,
  `Papers.arxiv_2511_06207.MProxCell_eq_vadd_zero`,
  `Papers.arxiv_2511_06207.MProxCell_eq_image_add_zero`,
  `Papers.arxiv_2511_06207.dense_MAsymCell_zero_iff_dense_MAsym`,
  `Papers.arxiv_2511_06207.MAsymCell_zero_eq_univ_of_mem_residual`,
  `Papers.arxiv_2511_06207.dense_MProxCell_zero_iff_dense_MProx`
- `Papers.arxiv_2511_06207.meanLiYorkeChaotic_tfae`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_iff_exists_isMeanLiYorkePair`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular`
- `Papers.arxiv_2511_06207.meanLiYorkeExtremeChaotic_tfae`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeExtremeChaotic_iff_exists_isMeanLiYorkeExtremePair`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeExtremeChaotic_iff_exists_isAbsMeanIrregular`
- `Papers.arxiv_2511_06207.meanLiYorkeExtreme_banach_tfae`
- `Papers.arxiv_2511_06207.denselyMeanLiYorkeExtremeChaotic_tfae`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeExtremeChaotic_iff_exists_delta`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeExtremeChaotic_iff_dense_mprox_and_isMeanSensitive`

## Source correspondence

Corresponds to Section 3 (`\label{sec:MlY}`, lines 420–710) of
`main.tex` (`arXiv:2511.06207v1`):
- Lemma (`\label{mean proximal}`, items `\label{Lem: MProx cell G-delta}`):
  `Papers.arxiv_2511_06207.isGδ_MProxCell`, `Papers.arxiv_2511_06207.isGδ_MProx`,
  `Papers.arxiv_2511_06207.isGδ_setOf_ofReal_le_meanLimsup_sub`,
  `Papers.arxiv_2511_06207.isGδ_setOf_ofReal_le_meanLimsup_prod`,
  `Papers.arxiv_2511_06207.isGδ_setOf_meanLimsup_sub_eq_top`,
  `Papers.arxiv_2511_06207.isGδ_setOf_meanLimsup_prod_eq_top`,
  `Papers.arxiv_2511_06207.isGδ_setOf_isMeanLiYorkeExtremePair`,
  `Papers.arxiv_2511_06207.isGδ_setOf_isAbsMeanIrregular`.
- Lemma (`\label{observations 1}`, items `\label{x-0}`):
  `Papers.arxiv_2511_06207.MAsymCell_eq_vadd_zero`,
  `Papers.arxiv_2511_06207.MAsymCell_eq_image_add_zero`,
  `Papers.arxiv_2511_06207.MProxCell_eq_vadd_zero`,
  `Papers.arxiv_2511_06207.MProxCell_eq_image_add_zero`,
  `Papers.arxiv_2511_06207.dense_MAsymCell_zero_iff_dense_MAsym`,
  `Papers.arxiv_2511_06207.MAsymCell_zero_eq_univ_of_mem_residual`,
  `Papers.arxiv_2511_06207.dense_MProxCell_zero_iff_dense_MProx`.
- Proposition:
  `Papers.arxiv_2511_06207.meanLiYorkeChaotic_tfae`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_iff_exists_isMeanLiYorkePair`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular`.
- Proposition (lines 601–608):
  `Papers.arxiv_2511_06207.meanLiYorkeExtremeChaotic_tfae`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeExtremeChaotic_iff_exists_isMeanLiYorkeExtremePair`,
  `Papers.arxiv_2511_06207.isMeanLiYorkeExtremeChaotic_iff_exists_isAbsMeanIrregular`.
- Theorem:
  `TopologicalSpace.exists_isSigmaCantor_prod_of_isGδ_dense` and
  `TopologicalSpace.exists_dense_isSigmaCantor_prod_of_isGδ_dense`.
- Theorem:
  `Papers.arxiv_2511_06207.denselyMeanLiYorkeExtremeChaotic_tfae`,
  `Papers.arxiv_2511_06207.isDenselyMeanLiYorkeExtremeChaotic_iff_exists_delta`, and
  `isDenselyMeanLiYorkeExtremeChaotic_iff_dense_mprox_and_isMeanSensitive`.
- Remark:
  `Papers.arxiv_2511_06207.meanLiYorkeExtreme_banach_tfae`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2511_06207

section GDelta

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma isGδ_setOf_meanLiminf_eq_zero (T : ℕ+ → X →L[𝕜] Y) :
    IsGδ {z : X | meanLiminf T z = 0} := by
  have heq : {z : X | meanLiminf T z = 0} =
      ⋂ m : ℕ+, ⋃ k : ℕ+, ⋃ (_ : m < k), {z : X | cesaroNormAvg T k z < 1 / ((m : ℕ) : ℝ)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, meanLiminf_eq_zero_iff]
    constructor
    · intro h m
      obtain ⟨k, hmk, hlt⟩ := h (1 / ((m : ℕ) : ℝ)) (by positivity) (m + 1)
      exact ⟨k, (PNat.lt_add_right m 1).trans_le hmk, hlt⟩
    · intro h ε hε N
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      let m : ℕ+ := max N ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨k, hmk, hlt⟩ := h m
      have hinv : 1 / ((m : ℕ) : ℝ) < ε := by
        have hm_ge : (n : ℝ) + 1 ≤ ((m : ℕ) : ℝ) := by
          have : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) ≤ m := le_max_right _ _
          have : n + 1 ≤ (m : ℕ) := this
          exact_mod_cast this
        have h1 : 1 / ε < ((m : ℕ) : ℝ) := hn.trans (by linarith)
        have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr m.pos
        rwa [div_lt_iff₀ hm_pos, mul_comm, ← div_lt_iff₀ hε]
      exact ⟨k, (le_max_left N _).trans hmk.le, hlt.trans hinv⟩
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    isOpen_lt (continuous_cesaroNormAvg T k) continuous_const

private lemma isGδ_setOf_ofReal_le_meanLimsup (T : ℕ+ → X →L[𝕜] Y) {δ : ℝ} (hδ : 0 < δ) :
    IsGδ {z : X | ENNReal.ofReal δ ≤ meanLimsup T z} := by
  have heq : {z : X | ENNReal.ofReal δ ≤ meanLimsup T z} =
      ⋂ m : ℕ+, ⋃ k : ℕ+, ⋃ (_ : m < k), {z : X | δ - 1 / ((m : ℕ) : ℝ) < cesaroNormAvg T k z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, ofReal_le_meanLimsup_iff T z hδ]
    constructor
    · intro h m
      obtain ⟨k, hmk, hgt⟩ := h (1 / ((m : ℕ) : ℝ)) (by positivity) (m + 1)
      exact ⟨k, (PNat.lt_add_right m 1).trans_le hmk, hgt⟩
    · intro h ε hε N
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      let m : ℕ+ := max N ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨k, hmk, hgt⟩ := h m
      have hinv : 1 / ((m : ℕ) : ℝ) < ε := by
        have hm_ge : (n : ℝ) + 1 ≤ ((m : ℕ) : ℝ) := by
          have : (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) ≤ m := le_max_right _ _
          have : n + 1 ≤ (m : ℕ) := this
          exact_mod_cast this
        have h1 : 1 / ε < ((m : ℕ) : ℝ) := hn.trans (by linarith)
        have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr m.pos
        rwa [div_lt_iff₀ hm_pos, mul_comm, ← div_lt_iff₀ hε]
      exact ⟨k, (le_max_left N _).trans hmk.le, by linarith⟩
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    isOpen_lt continuous_const (continuous_cesaroNormAvg T k)

private lemma isGδ_setOf_meanLimsup_eq_top (T : ℕ+ → X →L[𝕜] Y) :
    IsGδ {z : X | meanLimsup T z = ⊤} := by
  have heq : {z : X | meanLimsup T z = ⊤} =
      ⋂ m : ℕ+, ⋃ k : ℕ+, ⋃ (_ : m < k), {z : X | ((m : ℕ) : ℝ) < cesaroNormAvg T k z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, meanLimsup_eq_top_iff]
    constructor
    · intro h m
      obtain ⟨k, hmk, hgt⟩ := h (m : ℕ) (m + 1)
      exact ⟨k, (PNat.lt_add_right m 1).trans_le hmk, hgt⟩
    · intro h M N
      obtain ⟨n, hn⟩ := exists_nat_gt (max M (N : ℕ))
      let m : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨k, hmk, hgt⟩ := h m
      have hNm : N ≤ m := by
        rw [← PNat.coe_le_coe]
        have h1 : ((N : ℕ) : ℝ) < (n : ℝ) := (le_max_right M (N : ℕ)).trans_lt hn
        have h2 : (N : ℕ) < n := by exact_mod_cast h1
        change (N : ℕ) ≤ n + 1
        omega
      have hMm : M < ((m : ℕ) : ℝ) := by
        have h1 : M < (n : ℝ) := (le_max_left M (N : ℕ)).trans_lt hn
        have h2 : (n : ℝ) < ((m : ℕ) : ℝ) := by
          change (n : ℝ) < ((n + 1 : ℕ) : ℝ)
          push_cast
          linarith
        exact h1.trans h2
      exact ⟨k, hNm.trans hmk.le, hMm.trans hgt⟩
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun _ ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    isOpen_lt continuous_const (continuous_cesaroNormAvg T k)

/-- For every `x : X`, the mean proximal cell `MProxCell T x` is a $G_\delta$ subset of `X`. -/
theorem isGδ_MProxCell (T : ℕ+ → X →L[𝕜] Y) (x : X) : IsGδ (MProxCell T x) := by
  have heq : MProxCell T x = (fun y : X ↦ x - y) ⁻¹' {z : X | meanLiminf T z = 0} := by
    ext y
    simp
  rw [heq]
  exact (isGδ_setOf_meanLiminf_eq_zero T).preimage (continuous_const.sub continuous_id)

/-- The mean proximal relation `MProx T` is a $G_\delta$ subset of `X × X`. -/
theorem isGδ_MProx (T : ℕ+ → X →L[𝕜] Y) : IsGδ (MProx T) := by
  have heq : MProx T = (fun p : X × X ↦ p.1 - p.2) ⁻¹' {z : X | meanLiminf T z = 0} := by
    ext p
    simp
  rw [heq]
  exact (isGδ_setOf_meanLiminf_eq_zero T).preimage (continuous_fst.sub continuous_snd)

/-- For every `δ > 0` and `x : X`, the set `{y : X | ENNReal.ofReal δ ≤ meanLimsup T (x - y)}` is
a $G_\delta$ subset of `X`. -/
theorem isGδ_setOf_ofReal_le_meanLimsup_sub (T : ℕ+ → X →L[𝕜] Y) {δ : ℝ} (hδ : 0 < δ) (x : X) :
    IsGδ {y : X | ENNReal.ofReal δ ≤ meanLimsup T (x - y)} :=
  (isGδ_setOf_ofReal_le_meanLimsup T hδ).preimage (continuous_const.sub continuous_id)

/-- For every `δ > 0`, the set `{p : X × X | ENNReal.ofReal δ ≤ meanLimsup T (p.1 - p.2)}` is a
$G_\delta$ subset of `X × X`. -/
theorem isGδ_setOf_ofReal_le_meanLimsup_prod (T : ℕ+ → X →L[𝕜] Y) {δ : ℝ} (hδ : 0 < δ) :
    IsGδ {p : X × X | ENNReal.ofReal δ ≤ meanLimsup T (p.1 - p.2)} :=
  (isGδ_setOf_ofReal_le_meanLimsup T hδ).preimage (continuous_fst.sub continuous_snd)

/-- For every `x : X`, the set `{y : X | meanLimsup T (x - y) = ⊤}` is a $G_\delta$ subset of
`X`. -/
theorem isGδ_setOf_meanLimsup_sub_eq_top (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    IsGδ {y : X | meanLimsup T (x - y) = ⊤} :=
  (isGδ_setOf_meanLimsup_eq_top T).preimage (continuous_const.sub continuous_id)

/-- The set `{p : X × X | meanLimsup T (p.1 - p.2) = ⊤}` is a $G_\delta$ subset of `X × X`. -/
theorem isGδ_setOf_meanLimsup_prod_eq_top (T : ℕ+ → X →L[𝕜] Y) :
    IsGδ {p : X × X | meanLimsup T (p.1 - p.2) = ⊤} :=
  (isGδ_setOf_meanLimsup_eq_top T).preimage (continuous_fst.sub continuous_snd)

/-- The set of mean Li-Yorke extreme pairs is a $G_\delta$ subset of `X × X`. -/
theorem isGδ_setOf_isMeanLiYorkeExtremePair (T : ℕ+ → X →L[𝕜] Y) :
    IsGδ {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2} := by
  have heq : {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2} =
      MProx T ∩ {p : X × X | meanLimsup T (p.1 - p.2) = ⊤} := by
    ext p
    simp
  rw [heq]
  exact (isGδ_MProx T).inter (isGδ_setOf_meanLimsup_prod_eq_top T)

/-- The set of absolutely mean irregular vectors is a $G_\delta$ subset of `X`. -/
theorem isGδ_setOf_isAbsMeanIrregular (T : ℕ+ → X →L[𝕜] Y) :
    IsGδ {x : X | IsAbsMeanIrregular T x} := by
  have heq : {x : X | IsAbsMeanIrregular T x} =
      {x : X | meanLiminf T x = 0} ∩ {x : X | meanLimsup T x = ⊤} := by
    ext x
    simp
  rw [heq]
  exact (isGδ_setOf_meanLiminf_eq_zero T).inter (isGδ_setOf_meanLimsup_eq_top T)

end GDelta

section CellObservations

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma isOpenMap_sub_prod : IsOpenMap (fun p : X × X ↦ p.1 - p.2) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨⟨x, y⟩, hxyU, rfl⟩ := hz
  have hopen_x : IsOpen {u : X | (u, y) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hopen_shift : IsOpen ((fun u : X ↦ u - y) '' {u : X | (u, y) ∈ U}) := by
    simpa [sub_eq_add_neg] using (Homeomorph.addRight (-y)).isOpenMap _ hopen_x
  refine Filter.mem_of_superset (hopen_shift.mem_nhds ⟨x, hxyU, rfl⟩) ?_
  rintro w ⟨u, huU, rfl⟩
  exact ⟨(u, y), huU, rfl⟩

private lemma dense_preimage_sub_iff {S : Set X} :
    Dense S ↔ Dense {p : X × X | p.1 - p.2 ∈ S} := by
  constructor
  · intro hS
    exact hS.preimage isOpenMap_sub_prod
  · intro hprod
    rw [dense_iff_inter_open]
    intro U hU ⟨z, hzU⟩
    have hV_open : IsOpen ((fun p : X × X ↦ p.1 - p.2) ⁻¹' U) :=
      hU.preimage (continuous_fst.sub continuous_snd)
    have hV_ne : ((fun p : X × X ↦ p.1 - p.2) ⁻¹' U).Nonempty :=
      ⟨(z, 0), by simpa using hzU⟩
    obtain ⟨⟨x, y⟩, hxyU, hxyS⟩ := hprod.inter_open_nonempty _ hV_open hV_ne
    exact ⟨x - y, hxyU, hxyS⟩

/-- Every mean asymptotic cell `MAsymCell T x` is the translate `x +ᵥ MAsymCell T 0`. -/
theorem MAsymCell_eq_vadd_zero (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    MAsymCell T x = x +ᵥ MAsymCell T 0 := by
  ext y
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp only [mem_MAsymCell_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto,
    zero_sub, meanLimsup_neg]
  have hsub : -x + y = -(x - y) := by abel
  rw [hsub, meanLimsup_neg]

/-- Every mean asymptotic cell `MAsymCell T x` is the additive translate
`(x + ·) '' MAsymCell T 0`. -/
theorem MAsymCell_eq_image_add_zero (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    MAsymCell T x = (x + ·) '' MAsymCell T 0 :=
  MAsymCell_eq_vadd_zero T x

/-- Every mean proximal cell `MProxCell T x` is the translate `x +ᵥ MProxCell T 0`. -/
theorem MProxCell_eq_vadd_zero (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    MProxCell T x = x +ᵥ MProxCell T 0 := by
  ext y
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp only [mem_MProxCell_iff, isMeanProximalPair_iff, zero_sub, meanLiminf_neg]
  have hsub : -x + y = -(x - y) := by abel
  rw [hsub, meanLiminf_neg]

/-- Every mean proximal cell `MProxCell T x` is the additive translate
`(x + ·) '' MProxCell T 0`. -/
theorem MProxCell_eq_image_add_zero (T : ℕ+ → X →L[𝕜] Y) (x : X) :
    MProxCell T x = (x + ·) '' MProxCell T 0 :=
  MProxCell_eq_vadd_zero T x

/-- The mean asymptotic cell at `0` is dense in `X` if and only if the mean asymptotic relation
`MAsym T` is dense in `X × X`. -/
theorem dense_MAsymCell_zero_iff_dense_MAsym (T : ℕ+ → X →L[𝕜] Y) :
    Dense (MAsymCell T 0) ↔ Dense (MAsym T) := by
  have hcell : MAsymCell T 0 = {z : X | meanLimsup T z = 0} := by
    ext z
    simp [← meanLimsup_eq_zero_iff_tendsto]
  have hrel : MAsym T = {p : X × X | p.1 - p.2 ∈ {z : X | meanLimsup T z = 0}} := by
    ext p
    simp [← meanLimsup_eq_zero_iff_tendsto]
  rw [hcell, hrel]
  exact dense_preimage_sub_iff

/-- On a Banach space `X`, if `MAsymCell T 0` is residual in `X`, then
`MAsymCell T 0 = Set.univ`. -/
theorem MAsymCell_zero_eq_univ_of_mem_residual [CompleteSpace X] {T : ℕ+ → X →L[𝕜] Y}
    (h : MAsymCell T 0 ∈ residual X) : MAsymCell T 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let e : X ≃ₜ X := Homeomorph.addRight x
  have hshift : e ⁻¹' MAsymCell T 0 ∈ residual X := by
    obtain ⟨t, ht_sub, ht_Gδ, ht_dense⟩ := mem_residual.mp h
    exact mem_residual.mpr
      ⟨e ⁻¹' t, Set.preimage_mono ht_sub, ht_Gδ.preimage e.continuous,
        ht_dense.preimage e.isOpenMap⟩
  have hinter : (MAsymCell T 0 ∩ e ⁻¹' MAsymCell T 0).Nonempty :=
    (dense_of_mem_residual (Filter.inter_mem h hshift)).nonempty
  obtain ⟨y, hy0, hyx⟩ := hinter
  have hy0_lim : meanLimsup T y = 0 := by
    rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto,
      zero_sub, meanLimsup_neg] at hy0
    exact hy0
  have hyx_lim : meanLimsup T (y + x) = 0 := by
    change y + x ∈ MAsymCell T 0 at hyx
    rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto,
      zero_sub, meanLimsup_neg] at hyx
    exact hyx
  have hx_lim : meanLimsup T x = 0 := by
    rw [← le_zero_iff]
    have heq : x = (y + x) + (-y) := by abel
    calc
      meanLimsup T x = meanLimsup T ((y + x) + (-y)) := by rw [← heq]
      _ ≤ meanLimsup T (y + x) + meanLimsup T (-y) := meanLimsup_add_le T (y + x) (-y)
      _ = 0 := by simp [hyx_lim, hy0_lim]
  rw [mem_MAsymCell_iff, isMeanAsymptoticPair_iff, ← meanLimsup_eq_zero_iff_tendsto,
    zero_sub, meanLimsup_neg]
  exact hx_lim

/-- The mean proximal cell at `0` is dense in `X` if and only if the mean proximal relation
`MProx T` is dense in `X × X`. -/
theorem dense_MProxCell_zero_iff_dense_MProx (T : ℕ+ → X →L[𝕜] Y) :
    Dense (MProxCell T 0) ↔ Dense (MProx T) := by
  have hcell : MProxCell T 0 = {z : X | meanLiminf T z = 0} := by
    ext z
    simp
  have hrel : MProx T = {p : X × X | p.1 - p.2 ∈ {z : X | meanLiminf T z = 0}} := by
    ext p
    simp
  rw [hcell, hrel]
  exact dense_preimage_sub_iff

end CellObservations

section ChaoticPairsAndVectors

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma not_countable_range_smul_of_ne_zero {u : X} (hu : u ≠ 0) :
    ¬ (Set.range fun c : 𝕜 ↦ c • u).Countable := by
  intro hcnt
  have hinj_smul : Function.Injective (fun c : 𝕜 ↦ c • u) := fun c₁ c₂ h ↦ by
    change c₁ • u = c₂ • u at h
    by_contra hne
    have hsub : (c₁ - c₂) • u = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp hsub).elim (sub_ne_zero.mpr hne) hu
  have hinj : Function.Injective (fun r : ℝ ↦ (algebraMap ℝ 𝕜 r) • u) :=
    hinj_smul.comp RCLike.ofReal_injective
  have hsub : Set.range (fun r : ℝ ↦ (algebraMap ℝ 𝕜 r) • u) ⊆ Set.range (fun c : 𝕜 ↦ c • u) := by
    rintro _ ⟨r, rfl⟩
    exact ⟨algebraMap ℝ 𝕜 r, rfl⟩
  have hreal_cnt : (Set.univ : Set ℝ).Countable := by
    have himg : ((fun r : ℝ ↦ (algebraMap ℝ 𝕜 r) • u) '' Set.univ).Countable := by
      rw [Set.image_univ]
      exact hcnt.mono hsub
    exact Set.countable_of_injective_of_countable_image hinj.injOn himg
  exact Cardinal.not_countable_real hreal_cnt

/-- For any sequence of bounded linear operators between normed spaces, mean Li-Yorke chaos,
existence of a mean Li-Yorke pair, and existence of an absolutely mean semi-irregular vector are
equivalent. -/
theorem meanLiYorkeChaotic_tfae (T : ℕ+ → X →L[𝕜] Y) :
    List.TFAE
      [IsMeanLiYorkeChaotic T,
        ∃ x y : X, IsMeanLiYorkePair T x y,
        ∃ x : X, IsAbsMeanSemiIrregular T x] := by
  tfae_have 1 → 2 := by
    intro h
    rw [isMeanLiYorkeChaotic_iff] at h
    obtain ⟨K, hK_uncnt, hK_scr⟩ := h
    obtain ⟨x, hxK, y, hyK, hxy⟩ := Set.not_subsingleton_iff.mp
      (fun hsub ↦ hK_uncnt hsub.countable)
    exact ⟨x, y, isMeanLiYorkeScrambled_iff T K |>.mp hK_scr hxK hyK hxy⟩
  tfae_have 2 → 3 := by
    rintro ⟨x, y, hxy⟩
    rw [isMeanLiYorkePair_iff] at hxy
    exact ⟨x - y, (isAbsMeanSemiIrregular_iff T (x - y)).mpr hxy⟩
  tfae_have 3 → 1 := by
    rintro ⟨u, hu⟩
    rw [isAbsMeanSemiIrregular_iff] at hu
    have hu_ne : u ≠ 0 := by
      rintro rfl
      simp at hu
    rw [isMeanLiYorkeChaotic_iff]
    refine ⟨Set.range (fun c : 𝕜 ↦ c • u), not_countable_range_smul_of_ne_zero hu_ne, ?_⟩
    rw [isMeanLiYorkeScrambled_iff]
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    have hc_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr fun hc ↦ hne (by rw [hc])
    have hc_pos : 0 < ENNReal.ofReal ‖c₁ - c₂‖ :=
      ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hc_ne)
    rw [isMeanLiYorkePair_iff, ← sub_smul, meanLiminf_smul, meanLimsup_smul, hu.1, mul_zero]
    exact ⟨rfl, ENNReal.mul_pos hc_pos.ne' hu.2.ne'⟩
  tfae_finish

/-- A sequence of bounded linear operators between normed spaces is mean Li-Yorke chaotic if and
only if it admits a mean Li-Yorke pair. -/
theorem isMeanLiYorkeChaotic_iff_exists_isMeanLiYorkePair (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeChaotic T ↔ ∃ x y : X, IsMeanLiYorkePair T x y :=
  (meanLiYorkeChaotic_tfae T).out 1 2

/-- A sequence of bounded linear operators between normed spaces is mean Li-Yorke chaotic if and
only if it admits an absolutely mean semi-irregular vector. -/
theorem isMeanLiYorkeChaotic_iff_exists_isAbsMeanSemiIrregular (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeChaotic T ↔ ∃ x : X, IsAbsMeanSemiIrregular T x :=
  (meanLiYorkeChaotic_tfae T).out 1 3

/-- For any sequence of bounded linear operators between normed spaces, mean Li-Yorke extreme
chaos, existence of a mean Li-Yorke extreme pair, and existence of an absolutely mean irregular
vector are equivalent. -/
theorem meanLiYorkeExtremeChaotic_tfae (T : ℕ+ → X →L[𝕜] Y) :
    List.TFAE
      [IsMeanLiYorkeExtremeChaotic T,
        ∃ x y : X, IsMeanLiYorkeExtremePair T x y,
        ∃ x : X, IsAbsMeanIrregular T x] := by
  tfae_have 1 → 2 := by
    intro h
    rw [isMeanLiYorkeExtremeChaotic_iff] at h
    obtain ⟨K, hK_uncnt, hK_scr⟩ := h
    obtain ⟨x, hxK, y, hyK, hxy⟩ := Set.not_subsingleton_iff.mp
      (fun hsub ↦ hK_uncnt hsub.countable)
    exact ⟨x, y, isMeanLiYorkeExtremeScrambled_iff T K |>.mp hK_scr hxK hyK hxy⟩
  tfae_have 2 → 3 := by
    rintro ⟨x, y, hxy⟩
    rw [isMeanLiYorkeExtremePair_iff] at hxy
    exact ⟨x - y, (isAbsMeanIrregular_iff T (x - y)).mpr hxy⟩
  tfae_have 3 → 1 := by
    rintro ⟨u, hu⟩
    rw [isAbsMeanIrregular_iff] at hu
    have hu_ne : u ≠ 0 := by
      rintro rfl
      simp at hu
    rw [isMeanLiYorkeExtremeChaotic_iff]
    refine ⟨Set.range (fun c : 𝕜 ↦ c • u), not_countable_range_smul_of_ne_zero hu_ne, ?_⟩
    rw [isMeanLiYorkeExtremeScrambled_iff]
    rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    have hc_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr fun hc ↦ hne (by rw [hc])
    have hc_pos : 0 < ENNReal.ofReal ‖c₁ - c₂‖ :=
      ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hc_ne)
    rw [isMeanLiYorkeExtremePair_iff, ← sub_smul, meanLiminf_smul, meanLimsup_smul, hu.1, hu.2,
      mul_zero, ENNReal.mul_top hc_pos.ne']
    exact ⟨rfl, rfl⟩
  tfae_finish

/-- A sequence of bounded linear operators between normed spaces is mean Li-Yorke extremely
chaotic if and only if it admits a mean Li-Yorke extreme pair. -/
theorem isMeanLiYorkeExtremeChaotic_iff_exists_isMeanLiYorkeExtremePair (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeExtremeChaotic T ↔ ∃ x y : X, IsMeanLiYorkeExtremePair T x y :=
  (meanLiYorkeExtremeChaotic_tfae T).out 1 2

/-- A sequence of bounded linear operators between normed spaces is mean Li-Yorke extremely
chaotic if and only if it admits an absolutely mean irregular vector. -/
theorem isMeanLiYorkeExtremeChaotic_iff_exists_isAbsMeanIrregular (T : ℕ+ → X →L[𝕜] Y) :
    IsMeanLiYorkeExtremeChaotic T ↔ ∃ x : X, IsAbsMeanIrregular T x :=
  (meanLiYorkeExtremeChaotic_tfae T).out 1 3

end ChaoticPairsAndVectors

section DenseExtremeChaos

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma dense_absMeanIrregular_of_dense_extremePair
    (T : ℕ+ → X →L[𝕜] Y)
    (hd : Dense {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2}) :
    Dense {x : X | IsAbsMeanIrregular T x} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z, hzU⟩
  have hV_open : IsOpen ((fun p : X × X ↦ p.1 - p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.sub continuous_snd)
  have hV_ne : ((fun p : X × X ↦ p.1 - p.2) ⁻¹' U).Nonempty :=
    ⟨(z, 0), by simpa using hzU⟩
  obtain ⟨⟨x, y⟩, hxyU, hxyE⟩ := hd.inter_open_nonempty _ hV_open hV_ne
  rw [Set.mem_ofPred_eq, isMeanLiYorkeExtremePair_iff] at hxyE
  exact ⟨x - y, hxyU, (isAbsMeanIrregular_iff T (x - y)).mpr hxyE⟩

private lemma dense_mprox_and_isMeanSensitive_of_dense_absMeanIrregular [CompleteSpace X]
    (T : ℕ+ → X →L[𝕜] Y)
    (hd : Dense {x : X | IsAbsMeanIrregular T x}) :
    Dense (MProx T) ∧ IsMeanSensitive T := by
  have hd_cell : Dense (MProxCell T 0) := by
    refine hd.mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq, isAbsMeanIrregular_iff] at hx
    simp [hx.1]
  obtain ⟨x₀, hx₀⟩ := hd.nonempty
  rw [Set.mem_ofPred_eq, isAbsMeanIrregular_iff] at hx₀
  exact ⟨(dense_MProxCell_zero_iff_dense_MProx T).mp hd_cell,
    (isMeanSensitive_iff_exists_meanLimsup_eq_top T).mpr ⟨x₀, hx₀.2⟩⟩

private lemma mem_residual_absMeanIrregular_of_dense_mprox_and_isMeanSensitive [CompleteSpace X]
    (T : ℕ+ → X →L[𝕜] Y)
    (h : Dense (MProx T) ∧ IsMeanSensitive T) :
    {x : X | IsAbsMeanIrregular T x} ∈ residual X := by
  have hd_cell : Dense (MProxCell T 0) := (dense_MProxCell_zero_iff_dense_MProx T).mpr h.1
  have hres_cell : MProxCell T 0 ∈ residual X :=
    residual_of_dense_Gδ (isGδ_MProxCell T 0) hd_cell
  have hres_top : {x : X | meanLimsup T x = ⊤} ∈ residual X :=
    h.2.mem_residual_meanLimsup_eq_top
  refine Filter.mem_of_superset (Filter.inter_mem hres_cell hres_top) ?_
  rintro x ⟨hx_prox, hx_top⟩
  have hx_liminf : meanLiminf T x = 0 := by simpa using hx_prox
  exact (isAbsMeanIrregular_iff T x).mpr ⟨hx_liminf, hx_top⟩

private lemma mem_residual_extremePair_of_dense_mprox_and_isMeanSensitive [CompleteSpace X]
    (T : ℕ+ → X →L[𝕜] Y)
    (h : Dense (MProx T) ∧ IsMeanSensitive T) :
    {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2} ∈ residual (X × X) := by
  have hres_prox : MProx T ∈ residual (X × X) :=
    residual_of_dense_Gδ (isGδ_MProx T) h.1
  have hres_top : {p : X × X | meanLimsup T (p.1 - p.2) = ⊤} ∈ residual (X × X) :=
    h.2.mem_residual_prod_meanLimsup_eq_top
  refine Filter.mem_of_superset (Filter.inter_mem hres_prox hres_top) ?_
  rintro p ⟨hp_prox, hp_top⟩
  rw [mem_MProx_iff, isMeanProximalPair_iff] at hp_prox
  exact (isMeanLiYorkeExtremePair_iff T p.1 p.2).mpr ⟨hp_prox, hp_top⟩

/-- On any Banach space `X` (without assuming separability), density of mean Li-Yorke extreme
pairs, residuality of mean Li-Yorke extreme pairs, density of absolutely mean irregular vectors,
residuality of absolutely mean irregular vectors, and density of `MProx T` together with mean
sensitivity are all equivalent. -/
theorem meanLiYorkeExtreme_banach_tfae [CompleteSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    List.TFAE
      [Dense {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2},
        {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2} ∈ residual (X × X),
        Dense {x : X | IsAbsMeanIrregular T x},
        {x : X | IsAbsMeanIrregular T x} ∈ residual X,
        Dense (MProx T) ∧ IsMeanSensitive T] := by
  tfae_have 2 → 1 := dense_of_mem_residual
  tfae_have 1 → 3 := dense_absMeanIrregular_of_dense_extremePair T
  tfae_have 4 → 3 := dense_of_mem_residual
  tfae_have 3 → 5 := dense_mprox_and_isMeanSensitive_of_dense_absMeanIrregular T
  tfae_have 5 → 4 := mem_residual_absMeanIrregular_of_dense_mprox_and_isMeanSensitive T
  tfae_have 5 → 2 := mem_residual_extremePair_of_dense_mprox_and_isMeanSensitive T
  tfae_finish

private lemma isDenselyMeanLiYorkeExtremeChaotic_of_dense_extremePair
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : ℕ+ → X →L[𝕜] Y)
    (hd : Dense {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2}) :
    IsDenselyMeanLiYorkeExtremeChaotic T := by
  obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hd.nonempty
  rw [Set.mem_ofPred_eq, isMeanLiYorkeExtremePair_iff] at hp₀
  have hxy₀ : x₀ ≠ y₀ := by
    intro h
    have htop := hp₀.2
    rw [h, sub_self, meanLimsup_zero] at htop
    exact ENNReal.zero_ne_top htop
  have : Nontrivial X := ⟨⟨x₀, y₀, hxy₀⟩⟩
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  obtain ⟨K, hK_sc, hK_dense, hK_pairs⟩ :=
    TopologicalSpace.exists_dense_isSigmaCantor_prod_of_isGδ_dense
      (isGδ_setOf_isMeanLiYorkeExtremePair T) hd
  rw [isDenselyMeanLiYorkeExtremeChaotic_iff]
  exact ⟨K, hK_dense, hK_sc.not_countable,
    (isMeanLiYorkeExtremeScrambled_iff T K).mpr fun x hx y hy hne ↦ hK_pairs x hx y hy hne⟩

private lemma dense_mprox_and_isMeanSensitive_of_exists_delta
    (T : ℕ+ → X →L[𝕜] Y)
    (h : ∃ δ > 0, IsDenselyMeanLiYorkeDeltaChaotic T δ) :
    Dense (MProx T) ∧ IsMeanSensitive T := by
  obtain ⟨δ, hδ, hchaotic⟩ := h
  rw [isDenselyMeanLiYorkeDeltaChaotic_iff] at hchaotic
  obtain ⟨B, hB_dense, hB_uncnt, hB_scr⟩ := hchaotic
  rw [isMeanLiYorkeDeltaScrambled_iff] at hB_scr
  obtain ⟨u₁, _, u₂, _, hu₁₂⟩ := Set.not_subsingleton_iff.mp
    (fun hsub ↦ hB_uncnt hsub.countable)
  have : Nontrivial X := ⟨⟨u₁, u₂, hu₁₂⟩⟩
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  refine ⟨?_, ?_⟩
  · refine (hB_dense.prod hB_dense).mono ?_
    rintro ⟨x, y⟩ ⟨hxB, hyB⟩
    rw [mem_MProx_iff, isMeanProximalPair_iff]
    by_cases hxy : x = y
    · simp [hxy]
    · exact (isMeanLiYorkeDeltaPair_iff T δ x y |>.mp (hB_scr hxB hyB hxy)).1
  · rw [isMeanSensitive_iff]
    refine ⟨δ / 4, by positivity, fun x ε hε ↦ ?_⟩
    obtain ⟨y₁, hy₁_ball, hy₁B⟩ := Metric.dense_iff.mp hB_dense x ε hε
    have hopen_sdiff : IsOpen (Metric.ball x ε \ {y₁}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hne_sdiff : (Metric.ball x ε \ {y₁}).Nonempty :=
      (𝓝[≠] y₁).nonempty_of_mem
        (sdiff_mem_nhdsWithin_compl (Metric.isOpen_ball.mem_nhds hy₁_ball) {y₁})
    obtain ⟨y₂, ⟨hy₂_ball, hy₂_ne⟩, hy₂B⟩ :=
      hB_dense.inter_open_nonempty _ hopen_sdiff hne_sdiff
    have hy₁₂ : y₁ ≠ y₂ := fun h ↦ hy₂_ne h.symm
    have hpair := (isMeanLiYorkeDeltaPair_iff T δ y₁ y₂).mp (hB_scr hy₁B hy₂B hy₁₂)
    have htri : ENNReal.ofReal δ ≤ meanLimsup T (x - y₁) + meanLimsup T (x - y₂) := by
      have hdecomp : y₁ - y₂ = (y₁ - x) + (x - y₂) := by abel
      calc
        ENNReal.ofReal δ ≤ meanLimsup T (y₁ - y₂) := hpair.2
        _ = meanLimsup T ((y₁ - x) + (x - y₂)) := by rw [hdecomp]
        _ ≤ meanLimsup T (y₁ - x) + meanLimsup T (x - y₂) :=
            meanLimsup_add_le T (y₁ - x) (x - y₂)
        _ = meanLimsup T (x - y₁) + meanLimsup T (x - y₂) := by
            rw [meanLimsup_sub_comm T y₁ x]
    have hlt_quarter : ENNReal.ofReal (δ / 4) < ENNReal.ofReal (δ / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).mpr (by linarith)
    have hor : ENNReal.ofReal (δ / 2) ≤ meanLimsup T (x - y₁) ∨
        ENNReal.ofReal (δ / 2) ≤ meanLimsup T (x - y₂) := by
      by_contra hboth
      push Not at hboth
      have hsum_lt : meanLimsup T (x - y₁) + meanLimsup T (x - y₂) <
          ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
        ENNReal.add_lt_add hboth.1 hboth.2
      rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves] at hsum_lt
      exact not_le_of_gt hsum_lt htri
    rcases hor with h₁ | h₂
    · rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy₁_ball
      exact ⟨y₁, hy₁_ball, hlt_quarter.trans_le h₁⟩
    · rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy₂_ball
      exact ⟨y₂, hy₂_ball, hlt_quarter.trans_le h₂⟩

/-- For a sequence of bounded linear operators from a separable Banach space `X` to a normed space
`Y`, dense mean Li-Yorke `δ`-chaos for some `δ > 0`, dense mean Li-Yorke extreme chaos,
dense/residual mean Li-Yorke extreme pairs, dense/residual absolutely mean irregular vectors, and
density of `MProx T` together with mean sensitivity are all equivalent. -/
theorem denselyMeanLiYorkeExtremeChaotic_tfae [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (T : ℕ+ → X →L[𝕜] Y) :
    List.TFAE
      [∃ δ > 0, IsDenselyMeanLiYorkeDeltaChaotic T δ,
        IsDenselyMeanLiYorkeExtremeChaotic T,
        Dense {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2},
        {p : X × X | IsMeanLiYorkeExtremePair T p.1 p.2} ∈ residual (X × X),
        Dense {x : X | IsAbsMeanIrregular T x},
        {x : X | IsAbsMeanIrregular T x} ∈ residual X,
        Dense (MProx T) ∧ IsMeanSensitive T] := by
  tfae_have 2 → 1 := by
    intro h
    rw [isDenselyMeanLiYorkeExtremeChaotic_iff] at h
    obtain ⟨K, hK_dense, hK_uncnt, hK_scr⟩ := h
    refine ⟨1, one_pos, (isDenselyMeanLiYorkeDeltaChaotic_iff T 1).mpr
      ⟨K, hK_dense, hK_uncnt, ?_⟩⟩
    rw [isMeanLiYorkeDeltaScrambled_iff]
    intro x hx y hy hxy
    have hex := (isMeanLiYorkeExtremeScrambled_iff T K).mp hK_scr hx hy hxy
    rw [isMeanLiYorkeExtremePair_iff] at hex
    exact (isMeanLiYorkeDeltaPair_iff T 1 x y).mpr ⟨hex.1, hex.2 ▸ le_top⟩
  tfae_have 1 → 7 := dense_mprox_and_isMeanSensitive_of_exists_delta T
  tfae_have 7 → 6 := mem_residual_absMeanIrregular_of_dense_mprox_and_isMeanSensitive T
  tfae_have 6 → 5 := dense_of_mem_residual
  tfae_have 5 → 7 := dense_mprox_and_isMeanSensitive_of_dense_absMeanIrregular T
  tfae_have 7 → 4 := mem_residual_extremePair_of_dense_mprox_and_isMeanSensitive T
  tfae_have 4 → 3 := dense_of_mem_residual
  tfae_have 3 → 2 := isDenselyMeanLiYorkeExtremeChaotic_of_dense_extremePair T
  tfae_finish

/-- On a separable Banach space `X`, dense mean Li-Yorke extreme chaos is equivalent to dense mean
Li-Yorke `δ`-chaos for some `δ > 0`. -/
theorem isDenselyMeanLiYorkeExtremeChaotic_iff_exists_delta
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsDenselyMeanLiYorkeExtremeChaotic T ↔ ∃ δ > 0, IsDenselyMeanLiYorkeDeltaChaotic T δ :=
  (denselyMeanLiYorkeExtremeChaotic_tfae T).out 2 1

/-- On a separable Banach space `X`, dense mean Li-Yorke extreme chaos is equivalent to density of
`MProx T` together with mean sensitivity. -/
theorem isDenselyMeanLiYorkeExtremeChaotic_iff_dense_mprox_and_isMeanSensitive
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : ℕ+ → X →L[𝕜] Y) :
    IsDenselyMeanLiYorkeExtremeChaotic T ↔ Dense (MProx T) ∧ IsMeanSensitive T :=
  (denselyMeanLiYorkeExtremeChaotic_tfae T).out 2 7

end DenseExtremeChaos

end Papers.arxiv_2511_06207
