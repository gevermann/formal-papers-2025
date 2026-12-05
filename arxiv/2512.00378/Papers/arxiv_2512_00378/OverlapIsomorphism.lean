module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikit Phadke, "The Information Theory of
   Similarity", arXiv:2512.00378 (v1), https://arxiv.org/abs/2512.00378. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2512_00378.WitnessSpace

/-!
# The Overlap-Information Isomorphism and Gap Preservation

Formalization of Section 4 of Nikit Phadke, *"The Information Theory of Similarity: Witness Overlap
as Mutual Information and the Capacity Limits of Semantic Search"*, `arXiv:2512.00378v1`. All
declarations in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Union-Entropy Overlap Functional and Decompositions (Theorem 4.1)**:
  `unionOverlapInfo`, `unionOverlapInfo_comm`, `unionOverlapInfo_eq_witnessEntropy_sub`,
  `unionOverlapInfo_eq_log_mul_div_union`, `unionOverlapInfo_eq_log_mul_div_add_sub_overlap`,
  `jaccardOverlap`, `sumOverlapRatio`, `jaccardOverlap_nonneg`, `jaccardOverlap_le_one`,
  `jaccardOverlap_mem_Icc`, `jaccardOverlap_eq_jaccardSimilarity_of_nonempty`,
  `unionOverlapInfo_eq_disjoint_add_log_one_add_jaccard`,
  `unionOverlapInfo_eq_disjoint_add_log_inv_one_sub_sumOverlapRatio`, `normalizedOverlapInfo`,
  `overlapInfoIsoFun`, `overlapInfoIsoFun_zero`, `strictMonoOn_overlapInfoIsoFun`,
  `overlapInfoIsoFun_nonneg`, `normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard`,
  `normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccardSimilarity`,
  `normalizedOverlapInfo_nonneg`, `normalizedOverlapInfo_eq_zero_iff_disjoint`.
- **Symmetric Case, Calculus, and Gap Preservation (Corollary 4.2)**:
  `symmetricOverlapInfo`, `unionOverlapInfo_eq_log_half_add_log_div`,
  `unionOverlapInfo_eq_symmetricOverlapInfo`, `hasDerivAt_symmetricOverlapInfo`,
  `deriv_symmetricOverlapInfo_pos`, `strictMonoOn_symmetricOverlapInfo`,
  `symmetricOverlapInfo_ge_first_order`, `symmetricOverlapInfo_sub_first_order_le`,
  `normalizedOverlapInfo_sub_eq_unionOverlapInfo_sub`, `unionOverlapInfo_gap_bounds`,
  `HasOverlapGap.unionOverlapInfo_gap_bounds`, `HasOverlapGap.normalizedOverlapInfo_gap_bounds`.
- **Section 4 Errata Counterexamples and Non-Vacuity**:
  `erratum_thm4_1_unnormalized_joint_mass`, `diagonalOverlapPMF`,
  `pmfMutualInfo_diagonalOverlapPMF`, `erratum_thm4_1_renormalized_diagonal_mi`,
  `erratum_thm4_1_union_entropy_violates_subadditivity`,
  `erratum_thm4_1_unshifted_disjoint_nonzero`, `erratum_thm4_1_eq289_jaccard_substitution`,
  `erratum_cor4_2_right_endpoint_denominator`, `exists_overlapIsomorphism_witness`.

## Source correspondence

- Section 4, Theorem 4.1 (Overlap-Information Isomorphism) and Jaccard bridge:
  `unionOverlapInfo`, `jaccardOverlap`, `jaccardOverlap_eq_jaccardSimilarity_of_nonempty`,
  `unionOverlapInfo_eq_disjoint_add_log_one_add_jaccard`, `normalizedOverlapInfo`,
  `overlapInfoIsoFun`, `strictMonoOn_overlapInfoIsoFun`,
  `normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard`,
  `normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccardSimilarity`,
  `normalizedOverlapInfo_eq_zero_iff_disjoint`.
- Section 4, symmetric case, Taylor expansion (`main.tex:299`), and Corollary 4.2 (Gap
  Preservation): `symmetricOverlapInfo`, `unionOverlapInfo_eq_log_half_add_log_div`,
  `hasDerivAt_symmetricOverlapInfo`, `strictMonoOn_symmetricOverlapInfo`,
  `symmetricOverlapInfo_ge_first_order`, `symmetricOverlapInfo_sub_first_order_le`,
  `unionOverlapInfo_gap_bounds`, `HasOverlapGap.unionOverlapInfo_gap_bounds`,
  `HasOverlapGap.normalizedOverlapInfo_gap_bounds`.
- Section 4 errata counterexamples and standing-hypothesis non-vacuity:
  `erratum_thm4_1_unnormalized_joint_mass`, `erratum_thm4_1_renormalized_diagonal_mi`,
  `erratum_thm4_1_union_entropy_violates_subadditivity`,
  `erratum_thm4_1_unshifted_disjoint_nonzero`, `erratum_thm4_1_eq289_jaccard_substitution`,
  `erratum_cor4_2_right_endpoint_denominator`, `exists_overlapIsomorphism_witness`.
-/

public section

noncomputable section

open scoped ENNReal
open PaperLib

namespace Papers.arxiv_2512_00378

/-! ### Section 4.1: Union-Entropy Overlap Functional and Jaccard Isomorphism -/

section OverlapInformationIsomorphism

variable {V Ω : Type*}

/-- Union-entropy overlap functional
$I_{\cup}(W_x; W_y) = \log |W(x)| + \log |W(y)| - \log |W(x) \cup W(y)|$. -/
def unionOverlapInfo [DecidableEq Ω] (W : V → Finset Ω) (x y : V) : ℝ :=
  Real.log (W x).card + Real.log (W y).card - Real.log (W x ∪ W y).card

/-- Definitional unfolding of `unionOverlapInfo`. -/
lemma unionOverlapInfo_def [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    unionOverlapInfo W x y =
      Real.log (W x).card + Real.log (W y).card - Real.log (W x ∪ W y).card := by rfl

/-- `unionOverlapInfo` is symmetric in `x` and `y`. -/
theorem unionOverlapInfo_comm [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    unionOverlapInfo W x y = unionOverlapInfo W y x := by
  rw [unionOverlapInfo_def, unionOverlapInfo_def, Finset.union_comm]; ring

/-- Entropy-difference representation $I_{\cup}(W_x; W_y) = H(W_x) + H(W_y) - H(W_{x \cup y})$. -/
theorem unionOverlapInfo_eq_witnessEntropy_sub [Fintype Ω] [DecidableEq Ω] (W : V → Finset Ω)
    (x y : V) (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    unionOverlapInfo W x y =
      witnessEntropy (booleanWitnessPMF (W x) hx) +
        witnessEntropy (booleanWitnessPMF (W y) hy) -
        witnessEntropy (booleanWitnessPMF (W x ∪ W y) (hx.mono Finset.subset_union_left)) := by
  simp only [witnessEntropy_booleanWitnessPMF, unionOverlapInfo_def]

/-- Log-quotient identity $I_{\cup}(W_x; W_y) = \log \frac{|W(x)| \cdot |W(y)|}{|W(x) \cup W(y)|}$.
-/
theorem unionOverlapInfo_eq_log_mul_div_union [DecidableEq Ω] (W : V → Finset Ω) (x y : V)
    (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    unionOverlapInfo W x y = Real.log (((W x).card : ℝ) * (W y).card / (W x ∪ W y).card) := by
  have hx_ne : ((W x).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.card_ne_zero
  have hy_ne : ((W y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.card_ne_zero
  have hxy_ne : ((W x ∪ W y).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hx.mono Finset.subset_union_left).card_ne_zero
  rw [unionOverlapInfo_def, Real.log_div (mul_ne_zero hx_ne hy_ne) hxy_ne, Real.log_mul hx_ne hy_ne]

/-- Inclusion-exclusion log-quotient identity
$I_{\cup}(W_x; W_y) = \log \frac{|W(x)| \cdot |W(y)|}{|W(x)| + |W(y)| - \Delta(x, y)}$. -/
theorem unionOverlapInfo_eq_log_mul_div_add_sub_overlap [DecidableEq Ω] (W : V → Finset Ω)
    (x y : V) (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    unionOverlapInfo W x y =
      Real.log (((W x).card : ℝ) * (W y).card /
        (((W x).card : ℝ) + (W y).card - witnessOverlapReal W x y)) := by
  rw [unionOverlapInfo_eq_log_mul_div_union W x y hx hy, card_union_eq_add_sub_witnessOverlapReal]

/-- Jaccard overlap index $J(x, y) = \frac{\Delta(x, y)}{|W(x) \cup W(y)|}$. -/
def jaccardOverlap [DecidableEq Ω] (W : V → Finset Ω) (x y : V) : ℝ :=
  witnessOverlapReal W x y / ((W x ∪ W y).card : ℝ)

/-- Definitional unfolding of `jaccardOverlap`. -/
lemma jaccardOverlap_def [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    jaccardOverlap W x y = witnessOverlapReal W x y / ((W x ∪ W y).card : ℝ) := by rfl

/-- Sum-normalized overlap ratio $S(x, y) = \frac{\Delta(x, y)}{|W(x)| + |W(y)|}$. -/
def sumOverlapRatio [DecidableEq Ω] (W : V → Finset Ω) (x y : V) : ℝ :=
  witnessOverlapReal W x y / (((W x).card : ℝ) + (W y).card)

/-- Definitional unfolding of `sumOverlapRatio`. -/
lemma sumOverlapRatio_def [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    sumOverlapRatio W x y = witnessOverlapReal W x y / (((W x).card : ℝ) + (W y).card) := by rfl

/-- The Jaccard overlap index is always nonnegative. -/
theorem jaccardOverlap_nonneg [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    0 ≤ jaccardOverlap W x y :=
  div_nonneg (witnessOverlapReal_nonneg W x y) (Nat.cast_nonneg _)

/-- The Jaccard overlap index never exceeds `1`. -/
theorem jaccardOverlap_le_one [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    jaccardOverlap W x y ≤ 1 := by
  rw [jaccardOverlap_def]
  rcases eq_or_lt_of_le (Nat.cast_nonneg ((W x ∪ W y).card) : (0 : ℝ) ≤ (W x ∪ W y).card) with
    h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (witnessOverlapReal_le_card_union W x y)

/-- The Jaccard overlap index always lies in `[0, 1]`. -/
theorem jaccardOverlap_mem_Icc [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    jaccardOverlap W x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨jaccardOverlap_nonneg W x y, jaccardOverlap_le_one W x y⟩

/-- For witness sets with nonempty union, `jaccardOverlap W x y` agrees with the canonical
`Finset.jaccardSimilarity (W x) (W y)`. -/
theorem jaccardOverlap_eq_jaccardSimilarity_of_nonempty [DecidableEq Ω] (W : V → Finset Ω)
    (x y : V) (h : (W x ∪ W y).Nonempty) :
    jaccardOverlap W x y = Finset.jaccardSimilarity (W x) (W y) := by
  rw [jaccardOverlap_def, witnessOverlapReal_def, Finset.jaccardSimilarity_eq_div_union h]

/-- **Repaired Jaccard decomposition of `unionOverlapInfo`**:
$I_{\cup}(W_x; W_y) = \log \frac{|W(x)| \cdot |W(y)|}{|W(x)| + |W(y)|} + \log(1 + J(x, y))$. -/
theorem unionOverlapInfo_eq_disjoint_add_log_one_add_jaccard [DecidableEq Ω] (W : V → Finset Ω)
    (x y : V) (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    unionOverlapInfo W x y =
      Real.log (((W x).card : ℝ) * (W y).card / (((W x).card : ℝ) + (W y).card)) +
        Real.log (1 + jaccardOverlap W x y) := by
  have hx_pos : (0 : ℝ) < (W x).card := Nat.cast_pos.mpr hx.card_pos
  have hy_pos : (0 : ℝ) < (W y).card := Nat.cast_pos.mpr hy.card_pos
  have hu_pos : (0 : ℝ) < (W x ∪ W y).card :=
    Nat.cast_pos.mpr (hx.mono Finset.subset_union_left).card_pos
  have hsum_pos : (0 : ℝ) < ((W x).card : ℝ) + (W y).card := add_pos hx_pos hy_pos
  have h1J : 1 + jaccardOverlap W x y =
      (((W x).card : ℝ) + (W y).card) / ((W x ∪ W y).card : ℝ) := by
    rw [jaccardOverlap_def, one_add_div hu_pos.ne', card_union_eq_add_sub_witnessOverlapReal]; ring
  rw [unionOverlapInfo_eq_log_mul_div_union W x y hx hy, h1J,
    ← Real.log_mul (div_pos (mul_pos hx_pos hy_pos) hsum_pos).ne' (div_pos hsum_pos hu_pos).ne']
  congr 1; field_simp

/-- **Repaired sum-overlap ratio decomposition of `unionOverlapInfo`**:
$I_{\cup}(W_x; W_y) = \log \frac{|W(x)| \cdot |W(y)|}{|W(x)| + |W(y)|} +
\log \frac{1}{1 - S(x, y)}$. -/
theorem unionOverlapInfo_eq_disjoint_add_log_inv_one_sub_sumOverlapRatio [DecidableEq Ω]
    (W : V → Finset Ω) (x y : V) (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    unionOverlapInfo W x y =
      Real.log (((W x).card : ℝ) * (W y).card / (((W x).card : ℝ) + (W y).card)) +
        Real.log (1 / (1 - sumOverlapRatio W x y)) := by
  have hu_pos : (0 : ℝ) < (W x ∪ W y).card :=
    Nat.cast_pos.mpr (hx.mono Finset.subset_union_left).card_pos
  have hsum_pos : (0 : ℝ) < ((W x).card : ℝ) + (W y).card :=
    add_pos (Nat.cast_pos.mpr hx.card_pos) (Nat.cast_pos.mpr hy.card_pos)
  have h1S : 1 / (1 - sumOverlapRatio W x y) = 1 + jaccardOverlap W x y := by
    rw [sumOverlapRatio_def, jaccardOverlap_def, one_sub_div hsum_pos.ne',
      one_add_div hu_pos.ne', ← card_union_eq_add_sub_witnessOverlapReal]
    have hnum : ((W x ∪ W y).card : ℝ) + witnessOverlapReal W x y =
        ((W x).card : ℝ) + (W y).card := by
      linarith [card_union_eq_add_sub_witnessOverlapReal W x y]
    rw [hnum, one_div_div]
  rw [h1S, unionOverlapInfo_eq_disjoint_add_log_one_add_jaccard W x y hx hy]

/-- Baseline-normalized overlap information
$\widetilde{I}(W_x; W_y) = I_{\cup}(W_x; W_y) - \log \frac{|W(x)| \cdot |W(y)|}{|W(x)| + |W(y)|}$.
-/
def normalizedOverlapInfo [DecidableEq Ω] (W : V → Finset Ω) (x y : V) : ℝ :=
  unionOverlapInfo W x y -
    Real.log (((W x).card : ℝ) * (W y).card / (((W x).card : ℝ) + (W y).card))

/-- Definitional unfolding of `normalizedOverlapInfo`. -/
lemma normalizedOverlapInfo_def [DecidableEq Ω] (W : V → Finset Ω) (x y : V) :
    normalizedOverlapInfo W x y =
      unionOverlapInfo W x y -
        Real.log (((W x).card : ℝ) * (W y).card / (((W x).card : ℝ) + (W y).card)) := by rfl

/-- Monotone isomorphism function $f(t) = \log(1 + t)$ mapping Jaccard overlap $t \in [0, 1]$ to
normalized overlap information. -/
def overlapInfoIsoFun (t : ℝ) : ℝ := Real.log (1 + t)

/-- Definitional unfolding of `overlapInfoIsoFun`. -/
lemma overlapInfoIsoFun_def (t : ℝ) : overlapInfoIsoFun t = Real.log (1 + t) := by rfl

/-- `overlapInfoIsoFun` vanishes at `0`: $f(0) = 0$. -/
@[simp, grind =]
theorem overlapInfoIsoFun_zero : overlapInfoIsoFun 0 = 0 := by simp [overlapInfoIsoFun_def]

/-- `overlapInfoIsoFun` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_overlapInfoIsoFun : StrictMonoOn overlapInfoIsoFun (Set.Icc 0 1) := by
  intro a ha b hb hab
  rw [overlapInfoIsoFun_def, overlapInfoIsoFun_def]
  exact Real.log_lt_log (by linarith [ha.1]) (by linarith)

/-- `overlapInfoIsoFun` takes nonnegative values on `[0, 1]`. -/
theorem overlapInfoIsoFun_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ overlapInfoIsoFun t := by
  rw [overlapInfoIsoFun_def]; exact Real.log_nonneg (by linarith [ht.1])

/-- **Repaired Overlap-Information Isomorphism**: for nonempty finite witness sets `W x` and
`W y`, normalized overlap information equals `overlapInfoIsoFun (Δ(x, y) / |W x ∪ W y|)`. -/
theorem normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard [DecidableEq Ω] (W : V → Finset Ω)
    (x y : V) (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    normalizedOverlapInfo W x y =
      overlapInfoIsoFun (witnessOverlapReal W x y / ((W x ∪ W y).card : ℝ)) := by
  rw [normalizedOverlapInfo_def, unionOverlapInfo_eq_disjoint_add_log_one_add_jaccard W x y hx hy,
    add_sub_cancel_left, overlapInfoIsoFun_def, jaccardOverlap_def]

/-- **Repaired Overlap-Information Isomorphism via canonical `Finset.jaccardSimilarity`**: for
nonempty finite witness sets `W x` and `W y`, normalized overlap information equals
`overlapInfoIsoFun (Finset.jaccardSimilarity (W x) (W y))`. -/
theorem normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccardSimilarity [DecidableEq Ω]
    (W : V → Finset Ω) (x y : V) (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    normalizedOverlapInfo W x y = overlapInfoIsoFun (Finset.jaccardSimilarity (W x) (W y)) := by
  rw [normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard W x y hx hy, ← jaccardOverlap_def,
    jaccardOverlap_eq_jaccardSimilarity_of_nonempty W x y (hx.mono Finset.subset_union_left)]

/-- For nonempty witness sets `W x` and `W y`, `normalizedOverlapInfo W x y` is nonnegative. -/
theorem normalizedOverlapInfo_nonneg [DecidableEq Ω] (W : V → Finset Ω) (x y : V)
    (hx : (W x).Nonempty) (hy : (W y).Nonempty) : 0 ≤ normalizedOverlapInfo W x y := by
  rw [normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard W x y hx hy, ← jaccardOverlap_def]
  exact overlapInfoIsoFun_nonneg (jaccardOverlap_mem_Icc W x y)

/-- For nonempty witness sets `W x` and `W y`, `normalizedOverlapInfo W x y = 0` iff
`Disjoint (W x) (W y)`. -/
theorem normalizedOverlapInfo_eq_zero_iff_disjoint [DecidableEq Ω] (W : V → Finset Ω) (x y : V)
    (hx : (W x).Nonempty) (hy : (W y).Nonempty) :
    normalizedOverlapInfo W x y = 0 ↔ Disjoint (W x) (W y) := by
  rw [normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard W x y hx hy, ← jaccardOverlap_def,
    ← overlapInfoIsoFun_zero]
  have hJ := jaccardOverlap_mem_Icc W x y
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hinj : overlapInfoIsoFun (jaccardOverlap W x y) = overlapInfoIsoFun 0 ↔
      jaccardOverlap W x y = 0 :=
    ⟨fun h ↦ by
      rcases lt_trichotomy (jaccardOverlap W x y) 0 with hlt | heq | hgt
      · linarith [hJ.1]
      · exact heq
      · exact absurd h.symm (strictMonoOn_overlapInfoIsoFun h0 hJ hgt).ne,
    fun h ↦ by rw [h]⟩
  rw [hinj, jaccardOverlap_def, div_eq_zero_iff]
  have hu_ne : ((W x ∪ W y).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hx.mono Finset.subset_union_left).card_ne_zero
  rw [or_iff_left hu_ne, witnessOverlapReal_def, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]

end OverlapInformationIsomorphism

/-! ### Section 4.2: Symmetric Witness Case, Calculus, and Gap Preservation -/

section SymmetricGapPreservation

variable {V Ω : Type*}

/-- Symmetric-size overlap information functional
$I_{\mathrm{sym}}(L, \Delta) = \log \frac{L^2}{2L - \Delta}$. -/
def symmetricOverlapInfo (L Δ : ℝ) : ℝ := Real.log (L ^ 2 / (2 * L - Δ))

/-- Definitional unfolding of `symmetricOverlapInfo`. -/
lemma symmetricOverlapInfo_def (L Δ : ℝ) :
    symmetricOverlapInfo L Δ = Real.log (L ^ 2 / (2 * L - Δ)) := by rfl

/-- In the symmetric case $|W(x)| = |W(y)| = L > 0$,
$I_{\cup}(W_x; W_y) = \log \frac{L}{2} + \log \frac{2L}{2L - \Delta(x, y)}$. -/
theorem unionOverlapInfo_eq_log_half_add_log_div [DecidableEq Ω] (W : V → Finset Ω) (x y : V)
    {L : ℕ} (hx : (W x).card = L) (hy : (W y).card = L) (hL : 0 < L) :
    unionOverlapInfo W x y =
      Real.log ((L : ℝ) / 2) +
        Real.log (2 * (L : ℝ) / (2 * (L : ℝ) - witnessOverlapReal W x y)) := by
  have hx_ne : (W x).Nonempty := Finset.card_pos.mp (hx ▸ hL)
  have hy_ne : (W y).Nonempty := Finset.card_pos.mp (hy ▸ hL)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hΔ_le : witnessOverlapReal W x y ≤ L := by
    have := witnessOverlapReal_le_card_left W x y; rwa [hx] at this
  have hden_pos : 0 < 2 * (L : ℝ) - witnessOverlapReal W x y := by linarith
  rw [unionOverlapInfo_eq_log_mul_div_add_sub_overlap W x y hx_ne hy_ne, hx, hy,
    ← Real.log_mul (div_pos hL_pos zero_lt_two).ne'
      (div_pos (mul_pos zero_lt_two hL_pos) hden_pos).ne']
  congr 1; field_simp; ring

/-- In the symmetric case $|W(x)| = |W(y)| = L > 0$, `unionOverlapInfo W x y` equals
`symmetricOverlapInfo L (witnessOverlapReal W x y)`. -/
theorem unionOverlapInfo_eq_symmetricOverlapInfo [DecidableEq Ω] (W : V → Finset Ω) (x y : V)
    {L : ℕ} (hx : (W x).card = L) (hy : (W y).card = L) (hL : 0 < L) :
    unionOverlapInfo W x y = symmetricOverlapInfo L (witnessOverlapReal W x y) := by
  rw [unionOverlapInfo_eq_log_mul_div_add_sub_overlap W x y
      (Finset.card_pos.mp (hx ▸ hL)) (Finset.card_pos.mp (hy ▸ hL)),
    hx, hy, symmetricOverlapInfo_def]
  congr 1; ring

/-- **Derivative of symmetric overlap information**: for `0 < L` and `Δ < 2 * L`,
$\frac{\partial}{\partial \Delta} \log \frac{L^2}{2L - \Delta} = (2L - \Delta)^{-1}$. -/
theorem hasDerivAt_symmetricOverlapInfo {L Δ : ℝ} (hL : 0 < L) (hΔ : Δ < 2 * L) :
    HasDerivAt (symmetricOverlapInfo L) (1 / (2 * L - Δ)) Δ := by
  have hden_pos : 0 < 2 * L - Δ := sub_pos.mpr hΔ
  have hquot : HasDerivAt (fun z : ℝ ↦ L ^ 2 / (2 * L - z))
      ((0 * (2 * L - Δ) - L ^ 2 * (0 - 1)) / (2 * L - Δ) ^ 2) Δ :=
    (hasDerivAt_const Δ (L ^ 2)).div
      ((hasDerivAt_const Δ (2 * L)).sub (hasDerivAt_id Δ)) hden_pos.ne'
  have hlog : HasDerivAt (symmetricOverlapInfo L)
      (((0 * (2 * L - Δ) - L ^ 2 * (0 - 1)) / (2 * L - Δ) ^ 2) / (L ^ 2 / (2 * L - Δ))) Δ :=
    hquot.log (div_pos (sq_pos_of_pos hL) hden_pos).ne'
  convert hlog using 1; field_simp; ring

/-- The derivative `1 / (2 * L - Δ)` of `symmetricOverlapInfo L` is positive for `Δ < 2 * L`. -/
theorem deriv_symmetricOverlapInfo_pos {L Δ : ℝ} (hΔ : Δ < 2 * L) : 0 < 1 / (2 * L - Δ) :=
  one_div_pos.mpr (sub_pos.mpr hΔ)

/-- For `0 < L`, `symmetricOverlapInfo L` is strictly increasing on `[0, 2 * L)`. -/
theorem strictMonoOn_symmetricOverlapInfo {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (symmetricOverlapInfo L) (Set.Ico 0 (2 * L)) := by
  intro a ha b hb hab
  have ha_pos : 0 < 2 * L - a := sub_pos.mpr ha.2
  have hb_pos : 0 < 2 * L - b := sub_pos.mpr hb.2
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  rw [symmetricOverlapInfo_def, symmetricOverlapInfo_def]
  refine Real.log_lt_log (div_pos hL2_pos ha_pos) ?_
  rw [div_lt_div_iff₀ ha_pos hb_pos]; nlinarith

/-- **First-order lower bound on symmetric overlap information**: for `0 < L` and `Δ < 2 * L`,
$\log L - \log 2 + \frac{\Delta}{2L} \le \log \frac{L^2}{2L - \Delta}$. -/
theorem symmetricOverlapInfo_ge_first_order {L Δ : ℝ} (hL : 0 < L) (hΔ : Δ < 2 * L) :
    Real.log L - Real.log 2 + Δ / (2 * L) ≤ symmetricOverlapInfo L Δ := by
  have hratio_pos : 0 < (2 * L - Δ) / (2 * L) := div_pos (sub_pos.mpr hΔ) (by linarith)
  have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
  rw [show (2 * L - Δ) / (2 * L) - 1 = -(Δ / (2 * L)) by field_simp; ring] at hlog_le
  have hdecomp : symmetricOverlapInfo L Δ =
      Real.log L - Real.log 2 - Real.log ((2 * L - Δ) / (2 * L)) := by
    rw [symmetricOverlapInfo_def,
      show L ^ 2 / (2 * L - Δ) = (L / 2) / ((2 * L - Δ) / (2 * L)) by field_simp,
      Real.log_div (div_pos hL zero_lt_two).ne' hratio_pos.ne',
      Real.log_div hL.ne' zero_lt_two.ne']
  linarith

/-- **Second-order Taylor remainder upper bound on symmetric overlap information**: for `0 < L`
and `0 ≤ Δ ≤ L`, letting $\rho = \frac{\Delta}{2L} \in [0, 1/2]$,
$$\log \frac{L^2}{2L - \Delta} - \left(\log L - \log 2 + \frac{\Delta}{2L}\right)
  \le 2 \left(\frac{\Delta}{2L}\right)^2.$$ -/
theorem symmetricOverlapInfo_sub_first_order_le {L Δ : ℝ} (hL : 0 < L) (hΔ0 : 0 ≤ Δ)
    (hΔL : Δ ≤ L) :
    symmetricOverlapInfo L Δ - (Real.log L - Real.log 2 + Δ / (2 * L)) ≤
      2 * (Δ / (2 * L)) ^ 2 := by
  set ρ : ℝ := Δ / (2 * L)
  have h2L : 0 < 2 * L := by linarith
  have hρ0 : 0 ≤ ρ := div_nonneg hΔ0 h2L.le
  have hρ_half : ρ ≤ 1 / 2 := by
    dsimp only [ρ]
    rw [div_le_div_iff₀ h2L zero_lt_two]
    linarith
  have h1ρ_half : (1 : ℝ) / 2 ≤ 1 - ρ := by linarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hdecomp : symmetricOverlapInfo L Δ = Real.log L - Real.log 2 - Real.log (1 - ρ) := by
    have h2LΔ : 2 * L - Δ = 2 * L * (1 - ρ) := by
      dsimp only [ρ]; field_simp
    rw [symmetricOverlapInfo_def,
      show L ^ 2 / (2 * L - Δ) = (L / 2) / (1 - ρ) by rw [h2LΔ]; field_simp,
      Real.log_div (div_pos hL zero_lt_two).ne' h1ρ_pos.ne',
      Real.log_div hL.ne' zero_lt_two.ne']
  have hlog : 1 - (1 - ρ)⁻¹ ≤ Real.log (1 - ρ) := Real.one_sub_inv_le_log_of_pos h1ρ_pos
  have hbound1 : -Real.log (1 - ρ) - ρ ≤ ρ ^ 2 / (1 - ρ) := by
    have hrew : (1 - ρ)⁻¹ - 1 - ρ = ρ ^ 2 / (1 - ρ) := by
      field_simp; ring
    linarith
  have hbound2 : ρ ^ 2 / (1 - ρ) ≤ 2 * ρ ^ 2 := by
    rw [div_le_iff₀ h1ρ_pos]
    nlinarith [mul_nonneg hρ0 hρ0, h1ρ_half]
  linarith

/-- In the symmetric setting $|W(q)| = |W(u)| = |W(w)| = L > 0$, the common disjoint baseline
cancels in pairwise differences of `normalizedOverlapInfo`. -/
theorem normalizedOverlapInfo_sub_eq_unionOverlapInfo_sub [DecidableEq Ω] (W : V → Finset Ω)
    (q u w : V) {L : ℕ} (hq : (W q).card = L) (hu : (W u).card = L) (hw : (W w).card = L)
    (hL : 0 < L) :
    normalizedOverlapInfo W q u - normalizedOverlapInfo W q w =
      unionOverlapInfo W q u - unionOverlapInfo W q w := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hbase_u : Real.log (((W q).card : ℝ) * (W u).card / (((W q).card : ℝ) + (W u).card)) =
      Real.log ((L : ℝ) / 2) := by rw [hq, hu]; congr 1; field_simp; ring
  have hbase_w : Real.log (((W q).card : ℝ) * (W w).card / (((W q).card : ℝ) + (W w).card)) =
      Real.log ((L : ℝ) / 2) := by rw [hq, hw]; congr 1; field_simp; ring
  rw [normalizedOverlapInfo_def, normalizedOverlapInfo_def, hbase_u, hbase_w]; ring

/-- **Repaired Gap Preservation (Corollary 4.2)**: in the symmetric setting
$|W(q)| = |W(u)| = |W(w)| = L > 0$, $\Delta(q, u) - \Delta(q, w) \ge \Delta > 0$ implies
$$0 < \frac{\Delta}{2L - \Delta(q, w)} \le \frac{\Delta(q, u) - \Delta(q, w)}{2L - \Delta(q, w)}
  \le I_{\cup}(W_q; W_u) - I_{\cup}(W_q; W_w)
  \le \frac{\Delta(q, u) - \Delta(q, w)}{2L - \Delta(q, u)}.$$ -/
theorem unionOverlapInfo_gap_bounds [DecidableEq Ω] (W : V → Finset Ω) (q u w : V) {L : ℕ}
    (hq : (W q).card = L) (hu : (W u).card = L) (hw : (W w).card = L) (hL : 0 < L) {Δ : ℝ}
    (hΔ_pos : 0 < Δ) (hgap : Δ ≤ witnessOverlapReal W q u - witnessOverlapReal W q w) :
    0 < Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
      Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
      (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
        unionOverlapInfo W q u - unionOverlapInfo W q w ∧
      unionOverlapInfo W q u - unionOverlapInfo W q w ≤
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q u) := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hΔu_le : witnessOverlapReal W q u ≤ L := by
    have := witnessOverlapReal_le_card_left W q u; rwa [hq] at this
  have hΔw_le : witnessOverlapReal W q w ≤ L := by
    have := witnessOverlapReal_le_card_left W q w; rwa [hq] at this
  have ha_pos : 0 < 2 * (L : ℝ) - witnessOverlapReal W q u := by linarith
  have hb_pos : 0 < 2 * (L : ℝ) - witnessOverlapReal W q w := by linarith
  have hdiff_eq : unionOverlapInfo W q u - unionOverlapInfo W q w =
      Real.log ((2 * (L : ℝ) - witnessOverlapReal W q w) /
        (2 * (L : ℝ) - witnessOverlapReal W q u)) := by
    rw [unionOverlapInfo_eq_symmetricOverlapInfo W q u hq hu hL,
      unionOverlapInfo_eq_symmetricOverlapInfo W q w hq hw hL,
      symmetricOverlapInfo_def, symmetricOverlapInfo_def,
      ← Real.log_div (div_pos (sq_pos_of_pos hL_pos) ha_pos).ne'
        (div_pos (sq_pos_of_pos hL_pos) hb_pos).ne']
    congr 1; field_simp
  refine ⟨div_pos hΔ_pos hb_pos, div_le_div_of_nonneg_right hgap hb_pos.le, ?_, ?_⟩
  · rw [hdiff_eq]
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    have hinv : Real.log ((2 * (L : ℝ) - witnessOverlapReal W q u) /
        (2 * (L : ℝ) - witnessOverlapReal W q w)) =
        -Real.log ((2 * (L : ℝ) - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q u)) := by rw [← Real.log_inv, inv_div]
    have hsub : 1 - (2 * (L : ℝ) - witnessOverlapReal W q u) /
        (2 * (L : ℝ) - witnessOverlapReal W q w) =
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) := by field_simp; ring
    linarith
  · rw [hdiff_eq]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hsub : (2 * (L : ℝ) - witnessOverlapReal W q w) /
        (2 * (L : ℝ) - witnessOverlapReal W q u) - 1 =
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q u) := by field_simp; ring
    linarith

/-- **Gap Preservation under `HasOverlapGap` for `unionOverlapInfo` (Corollary 4.2)**. -/
theorem HasOverlapGap.unionOverlapInfo_gap_bounds [DecidableEq Ω] {W : V → Finset Ω} {q : V}
    {Nk : Finset V} {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ) {u w : V} (hu : u ∈ Nk)
    (hw : w ∉ Nk) {L : ℕ} (hq : (W q).card = L) (hu_card : (W u).card = L)
    (hw_card : (W w).card = L) (hL : 0 < L) :
    0 < Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
      Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
      (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
        unionOverlapInfo W q u - unionOverlapInfo W q w ∧
      unionOverlapInfo W q u - unionOverlapInfo W q w ≤
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q u) :=
  Papers.arxiv_2512_00378.unionOverlapInfo_gap_bounds W q u w hq hu_card hw_card hL
    hgap.pos (hgap.le_sub hu hw)

/-- **Gap Preservation under `HasOverlapGap` for `normalizedOverlapInfo` (Corollary 4.2)**. -/
theorem HasOverlapGap.normalizedOverlapInfo_gap_bounds [DecidableEq Ω] {W : V → Finset Ω} {q : V}
    {Nk : Finset V} {Δ : ℝ} (hgap : HasOverlapGap W q Nk Δ) {u w : V} (hu : u ∈ Nk)
    (hw : w ∉ Nk) {L : ℕ} (hq : (W q).card = L) (hu_card : (W u).card = L)
    (hw_card : (W w).card = L) (hL : 0 < L) :
    0 < Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
      Δ / (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) ∧
      (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q w) ≤
        normalizedOverlapInfo W q u - normalizedOverlapInfo W q w ∧
      normalizedOverlapInfo W q u - normalizedOverlapInfo W q w ≤
        (witnessOverlapReal W q u - witnessOverlapReal W q w) /
          (2 * (L : ℝ) - witnessOverlapReal W q u) := by
  rw [normalizedOverlapInfo_sub_eq_unionOverlapInfo_sub W q u w hq hu_card hw_card hL]
  exact hgap.unionOverlapInfo_gap_bounds hu hw hq hu_card hw_card hL

end SymmetricGapPreservation

/-! ### Section 4.3: Section 4 Errata Counterexamples -/

section Section4Errata

variable {Ω : Type*}

/-- **Erratum counterexample for Theorem 4.1, eq. (252) (unnormalized joint witness kernel)**:
on `Fin 4` with `A = {0, 1}` and `B = {1, 2}`, $p_A(w) p_B(w') \mathbf{1}[w = w']$ has total mass
$1/4 \ne 1$. -/
theorem erratum_thm4_1_unnormalized_joint_mass :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {1, 2}
    let hA : A.Nonempty := ⟨0, by decide⟩
    let hB : B.Nonempty := ⟨1, by decide⟩
    (∑ w : Fin 4, ∑ w' : Fin 4,
      (booleanWitnessPMF A hA w).toReal * (booleanWitnessPMF B hB w').toReal *
        (if w = w' then (1 : ℝ) else 0)) = 1 / 4 ∧ (1 / 4 : ℝ) ≠ 1 := by
  intro A B hA hB
  refine ⟨?_, by norm_num⟩
  have hA_card : A.card = 2 := by decide
  have hB_card : B.card = 2 := by decide
  have hmemA : ∀ w : Fin 4, (w ∈ A) = (w = 0 ∨ w = 1) := by decide
  have hmemB : ∀ w : Fin 4, (w ∈ B) = (w = 1 ∨ w = 2) := by decide
  simp only [toReal_booleanWitnessPMF_apply, hA_card, hB_card, hmemA, hmemB, Nat.cast_ofNat,
    Fin.sum_univ_four]
  norm_num [Fin.ext_iff]

/-- **Renormalized diagonal overlap distribution**: uniform probability mass function supported on
$\{(w, w) \mid w \in A \cap B\}$ when `A ∩ B` is nonempty. -/
def diagonalOverlapPMF [DecidableEq Ω] (A B : Finset Ω) (hAB : (A ∩ B).Nonempty) :
    PMF (Ω × Ω) :=
  (booleanWitnessPMF (A ∩ B) hAB).map (fun w ↦ (w, w))

/-- Definitional unfolding of `diagonalOverlapPMF`. -/
lemma diagonalOverlapPMF_def [DecidableEq Ω] (A B : Finset Ω) (hAB : (A ∩ B).Nonempty) :
    diagonalOverlapPMF A B hAB = (booleanWitnessPMF (A ∩ B) hAB).map (fun w ↦ (w, w)) := by rfl

/-- Pointwise evaluation of `diagonalOverlapPMF A B hAB`. -/
@[simp, grind =]
theorem diagonalOverlapPMF_apply [DecidableEq Ω] (A B : Finset Ω) (hAB : (A ∩ B).Nonempty)
    (p : Ω × Ω) :
    diagonalOverlapPMF A B hAB p =
      if p.1 = p.2 ∧ p.1 ∈ A ∧ p.1 ∈ B then ((A ∩ B).card : ℝ≥0∞)⁻¹ else 0 := by
  rcases p with ⟨w, w'⟩
  rw [diagonalOverlapPMF_def, PMF.map_apply]
  by_cases hww : w = w'
  · subst hww; rw [tsum_eq_single w]
    · simp [Finset.mem_inter]
    · intro x hx; simp [Ne.symm hx]
  · have hne : ¬ (w = w' ∧ w ∈ A ∧ w ∈ B) := fun h ↦ hww h.1
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    split_ifs with h
    · exact (hww ((Prod.ext_iff.mp h).1.trans (Prod.ext_iff.mp h).2.symm)).elim
    · rfl

/-- The first marginal of `diagonalOverlapPMF A B hAB` is `booleanWitnessPMF (A ∩ B) hAB`. -/
@[simp, grind =]
theorem diagonalOverlapPMF_map_fst [DecidableEq Ω] (A B : Finset Ω) (hAB : (A ∩ B).Nonempty) :
    (diagonalOverlapPMF A B hAB).map Prod.fst = booleanWitnessPMF (A ∩ B) hAB := by
  rw [diagonalOverlapPMF_def, PMF.map_comp]; exact PMF.map_id _

/-- The second marginal of `diagonalOverlapPMF A B hAB` is `booleanWitnessPMF (A ∩ B) hAB`. -/
@[simp, grind =]
theorem diagonalOverlapPMF_map_snd [DecidableEq Ω] (A B : Finset Ω) (hAB : (A ∩ B).Nonempty) :
    (diagonalOverlapPMF A B hAB).map Prod.snd = booleanWitnessPMF (A ∩ B) hAB := by
  rw [diagonalOverlapPMF_def, PMF.map_comp]; exact PMF.map_id _

/-- Mutual information of `diagonalOverlapPMF A B hAB` equals $\log |A \cap B|$. -/
theorem pmfMutualInfo_diagonalOverlapPMF [Fintype Ω] [DecidableEq Ω] (A B : Finset Ω)
    (hAB : (A ∩ B).Nonempty) :
    InformationTheory.pmfMutualInfo (diagonalOverlapPMF A B hAB) = Real.log (A ∩ B).card := by
  rw [InformationTheory.pmfMutualInfo_def, diagonalOverlapPMF_map_fst, diagonalOverlapPMF_map_snd,
    diagonalOverlapPMF_def, InformationTheory.pmfShannonEntropyReal_map_of_injective _
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
    ← witnessEntropy_def, witnessEntropy_booleanWitnessPMF]
  ring

/-- **Erratum counterexample for Theorem 4.1, eq. (252) (renormalized diagonal matching)**:
on `Fin 4` with `A = {0, 1}` and `B = {1, 2}`, `diagonalOverlapPMF A B hAB` has mutual information
`pmfMutualInfo = 0 ≠ log(4 / 3) = unionOverlapInfo` and first marginal `≠ booleanWitnessPMF A hA`.
-/
theorem erratum_thm4_1_renormalized_diagonal_mi :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {1, 2}
    let W : Bool → Finset (Fin 4) := fun b ↦ if b then B else A
    let hA : A.Nonempty := ⟨0, by decide⟩
    let hAB : (A ∩ B).Nonempty := ⟨1, by decide⟩
    InformationTheory.pmfMutualInfo (diagonalOverlapPMF A B hAB) = 0 ∧
      unionOverlapInfo W false true = Real.log (4 / 3) ∧
      InformationTheory.pmfMutualInfo (diagonalOverlapPMF A B hAB) ≠
        unionOverlapInfo W false true ∧
      (diagonalOverlapPMF A B hAB).map Prod.fst ≠ booleanWitnessPMF A hA := by
  intro A B W hA hAB
  have hAc : A.card = 2 := by decide
  have hBc : B.card = 2 := by decide
  have hUc : (A ∪ B).card = 3 := by decide
  have hmi : InformationTheory.pmfMutualInfo (diagonalOverlapPMF A B hAB) = 0 := by
    rw [pmfMutualInfo_diagonalOverlapPMF A B hAB, show (A ∩ B).card = 1 by decide,
      Nat.cast_one, Real.log_one]
  have hunion : unionOverlapInfo W false true = Real.log (4 / 3) := by
    rw [unionOverlapInfo_eq_log_mul_div_union W false true hA ⟨1, by decide⟩]
    simp only [W, Bool.false_eq_true, ↓reduceIte, hAc, hBc, hUc, Nat.cast_ofNat]; norm_num
  refine ⟨hmi, hunion, ?_, ?_⟩
  · rw [hmi, hunion]; exact (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)).ne
  · intro h
    have h0 := DFunLike.congr_fun h 0
    rw [diagonalOverlapPMF_map_fst A B hAB, booleanWitnessPMF_apply, booleanWitnessPMF_apply] at h0
    simp only [show (0 : Fin 4) ∉ A ∩ B by decide, ↓reduceIte,
      show (0 : Fin 4) ∈ A by decide, hAc, Nat.cast_ofNat] at h0
    exact (ENNReal.inv_ne_zero.mpr (by norm_num)) h0.symm

/-- **Erratum counterexample for Theorem 4.1, eq. (272) (union entropy violates subadditivity)**:
on `Fin 4` with disjoint singletons `A = {0}` and `B = {1}`, every joint distribution
`p : PMF (Fin 4 × Fin 4)` having marginals `booleanWitnessPMF A hA` and `booleanWitnessPMF B hB`
satisfies `pmfShannonEntropyReal p = 0 < log |A ∪ B|` and `pmfMutualInfo p = 0 ≠ unionOverlapInfo`.
-/
theorem erratum_thm4_1_union_entropy_violates_subadditivity :
    let A : Finset (Fin 4) := {0}
    let B : Finset (Fin 4) := {1}
    let W : Bool → Finset (Fin 4) := fun b ↦ if b then B else A
    let hA : A.Nonempty := ⟨0, by decide⟩
    let hB : B.Nonempty := ⟨1, by decide⟩
    ∀ p : PMF (Fin 4 × Fin 4),
      p.map Prod.fst = booleanWitnessPMF A hA →
      p.map Prod.snd = booleanWitnessPMF B hB →
      InformationTheory.pmfShannonEntropyReal p = 0 ∧
        InformationTheory.pmfShannonEntropyReal p < Real.log (A ∪ B).card ∧
        InformationTheory.pmfMutualInfo p = 0 ∧
        unionOverlapInfo W false true = -Real.log 2 ∧
        InformationTheory.pmfMutualInfo p ≠ unionOverlapInfo W false true := by
  intro A B W hA hB p hfst hsnd
  have hAc : A.card = 1 := by decide
  have hBc : B.card = 1 := by decide
  have hUc : (A ∪ B).card = 2 := by decide
  have hA_ent : InformationTheory.pmfShannonEntropyReal (booleanWitnessPMF A hA) = 0 := by
    rw [← witnessEntropy_def, witnessEntropy_booleanWitnessPMF A hA, hAc, Nat.cast_one,
      Real.log_one]
  have hB_ent : InformationTheory.pmfShannonEntropyReal (booleanWitnessPMF B hB) = 0 := by
    rw [← witnessEntropy_def, witnessEntropy_booleanWitnessPMF B hB, hBc, Nat.cast_one,
      Real.log_one]
  have hsub : InformationTheory.pmfShannonEntropyReal p ≤
      InformationTheory.pmfShannonEntropyReal (p.map Prod.fst) +
        InformationTheory.pmfShannonEntropyReal (p.map Prod.snd) := by
    linarith [InformationTheory.pmfMutualInfo_def p, InformationTheory.pmfMutualInfo_nonneg p]
  rw [hfst, hsnd, hA_ent, hB_ent, add_zero] at hsub
  have hp_ent : InformationTheory.pmfShannonEntropyReal p = 0 :=
    le_antisymm hsub (InformationTheory.pmfShannonEntropyReal_nonneg p)
  have hp_lt : InformationTheory.pmfShannonEntropyReal p < Real.log (A ∪ B).card := by
    rw [hp_ent, hUc, Nat.cast_ofNat]; exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hp_mi : InformationTheory.pmfMutualInfo p = 0 := by
    rw [InformationTheory.pmfMutualInfo_def, hfst, hsnd, hA_ent, hB_ent, hp_ent]; ring
  have hunion : unionOverlapInfo W false true = -Real.log 2 := by
    rw [unionOverlapInfo_def]
    simp only [W, Bool.false_eq_true, ↓reduceIte, hAc, hBc, hUc, Nat.cast_one, Nat.cast_ofNat,
      Real.log_one]
    ring
  refine ⟨hp_ent, hp_lt, hp_mi, hunion, ?_⟩
  rw [hp_mi, hunion, ne_eq, zero_eq_neg]; exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-- **Erratum counterexample for Theorem 4.1, eqs. (256)–(258) (unshifted disjoint baseline)**:
for disjoint singletons on `Fin 4`, `unionOverlapInfo` equals $-\log 2 < 0$, whereas for disjoint
$3$-element sets on `Fin 6`, it equals $\log(3/2) > 0$. -/
theorem erratum_thm4_1_unshifted_disjoint_nonzero :
    let W₁ : Bool → Finset (Fin 4) := fun b ↦ if b then {1} else {0}
    let W₂ : Bool → Finset (Fin 6) := fun b ↦ if b then {3, 4, 5} else {0, 1, 2}
    witnessOverlap W₁ false true = 0 ∧
      unionOverlapInfo W₁ false true = -Real.log 2 ∧
      unionOverlapInfo W₁ false true < 0 ∧
      witnessOverlap W₂ false true = 0 ∧
      unionOverlapInfo W₂ false true = Real.log (3 / 2) ∧
      0 < unionOverlapInfo W₂ false true := by
  intro W₁ W₂
  have h1_ov : witnessOverlap W₁ false true = 0 := by rw [witnessOverlap_def]; decide
  have h2_ov : witnessOverlap W₂ false true = 0 := by rw [witnessOverlap_def]; decide
  have h1_val : unionOverlapInfo W₁ false true = -Real.log 2 := by
    rw [unionOverlapInfo_def]
    simp only [W₁, Bool.false_eq_true, ↓reduceIte, show ({0} : Finset (Fin 4)).card = 1 by decide,
      show ({1} : Finset (Fin 4)).card = 1 by decide,
      show (({0} : Finset (Fin 4)) ∪ {1}).card = 2 by decide,
      Nat.cast_one, Nat.cast_ofNat, Real.log_one]
    ring
  have h2_val : unionOverlapInfo W₂ false true = Real.log (3 / 2) := by
    rw [unionOverlapInfo_eq_log_mul_div_union W₂ false true ⟨0, by decide⟩ ⟨3, by decide⟩]
    simp only [W₂, Bool.false_eq_true, ↓reduceIte,
      show ({0, 1, 2} : Finset (Fin 6)).card = 3 by decide,
      show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide,
      show (({0, 1, 2} : Finset (Fin 6)) ∪ {3, 4, 5}).card = 6 by decide, Nat.cast_ofNat]
    norm_num
  refine ⟨h1_ov, h1_val, ?_, h2_ov, h2_val, ?_⟩
  · rw [h1_val, neg_lt_zero]; exact Real.log_pos (by norm_num)
  · rw [h2_val]; exact Real.log_pos (by norm_num)

/-- **Erratum counterexample for Theorem 4.1, eq. (289) (Jaccard vs sum-overlap substitution)**:
on `Fin 4` with `W false = {0, 1}` and `W true = {1, 2}`, `unionOverlapInfo W false true = log(4/3)`
whereas substituting $J$ for $S$ yields $\log(3/2) \ne \log(4/3)$. -/
theorem erratum_thm4_1_eq289_jaccard_substitution :
    let W : Bool → Finset (Fin 4) := fun b ↦ if b then {1, 2} else {0, 1}
    jaccardOverlap W false true = 1 / 3 ∧
      unionOverlapInfo W false true = Real.log (4 / 3) ∧
      Real.log (((W false).card : ℝ) * (W true).card / (((W false).card : ℝ) + (W true).card)) +
          Real.log (1 / (1 - jaccardOverlap W false true)) =
        Real.log (3 / 2) ∧
      unionOverlapInfo W false true ≠
        Real.log (((W false).card : ℝ) * (W true).card / (((W false).card : ℝ) + (W true).card)) +
          Real.log (1 / (1 - jaccardOverlap W false true)) := by
  intro W
  have hJ : jaccardOverlap W false true = 1 / 3 := by
    rw [jaccardOverlap_def, witnessOverlapReal_def]
    simp only [W, Bool.false_eq_true, ↓reduceIte,
      show (({0, 1} : Finset (Fin 4)) ∩ {1, 2}).card = 1 by decide,
      show (({0, 1} : Finset (Fin 4)) ∪ {1, 2}).card = 3 by decide, Nat.cast_one, Nat.cast_ofNat]
  have hI : unionOverlapInfo W false true = Real.log (4 / 3) := by
    rw [unionOverlapInfo_eq_log_mul_div_union W false true ⟨0, by decide⟩ ⟨1, by decide⟩]
    simp only [W, Bool.false_eq_true, ↓reduceIte,
      show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 4)).card = 2 by decide,
      show (({0, 1} : Finset (Fin 4)) ∪ {1, 2}).card = 3 by decide, Nat.cast_ofNat]
    norm_num
  have hrhs :
      Real.log (((W false).card : ℝ) * (W true).card / (((W false).card : ℝ) + (W true).card)) +
          Real.log (1 / (1 - jaccardOverlap W false true)) = Real.log (3 / 2) := by
    rw [hJ]
    simp only [W, Bool.false_eq_true, ↓reduceIte,
      show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
      show ({1, 2} : Finset (Fin 4)).card = 2 by decide, Nat.cast_ofNat]
    norm_num
  refine ⟨hJ, hI, hrhs, ?_⟩
  rw [hI, hrhs]; exact (Real.log_lt_log (by norm_num) (by norm_num)).ne

/-- **Erratum counterexample for Corollary 4.2, eq. (312) (right-endpoint vs left-endpoint
denominator)**: on `Fin 4` with `W 0 = {0, 1}`, `W 1 = {1, 2}`, `W 2 = {2, 3}`,
`unionOverlapInfo W 0 1 - unionOverlapInfo W 0 2 = log(4/3) < 1/3 = Δ / (2L - Δ(0, 1))`. -/
theorem erratum_cor4_2_right_endpoint_denominator :
    let W : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]
    (∀ i : Fin 3, (W i).card = 2) ∧
      witnessOverlapReal W 0 1 = 1 ∧
      witnessOverlapReal W 0 2 = 0 ∧
      unionOverlapInfo W 0 1 - unionOverlapInfo W 0 2 = Real.log (4 / 3) ∧
      (1 : ℝ) / (2 * 2 - witnessOverlapReal W 0 1) = 1 / 3 ∧
      unionOverlapInfo W 0 1 - unionOverlapInfo W 0 2 <
        (1 : ℝ) / (2 * 2 - witnessOverlapReal W 0 1) := by
  intro W
  have hcard : ∀ i : Fin 3, (W i).card = 2 := by decide
  have hov01 : witnessOverlapReal W 0 1 = 1 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 1).card = 1 by decide, Nat.cast_one]
  have hov02 : witnessOverlapReal W 0 2 = 0 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 2).card = 0 by decide, Nat.cast_zero]
  have hdiff : unionOverlapInfo W 0 1 - unionOverlapInfo W 0 2 = Real.log (4 / 3) := by
    rw [unionOverlapInfo_eq_symmetricOverlapInfo W 0 1 (hcard 0) (hcard 1) (by decide),
      unionOverlapInfo_eq_symmetricOverlapInfo W 0 2 (hcard 0) (hcard 2) (by decide),
      hov01, hov02, symmetricOverlapInfo_def, symmetricOverlapInfo_def, Nat.cast_ofNat]
    norm_num
  have hbound : (1 : ℝ) / (2 * 2 - witnessOverlapReal W 0 1) = 1 / 3 := by rw [hov01]; norm_num
  refine ⟨hcard, hov01, hov02, hdiff, hbound, ?_⟩
  rw [hdiff, hbound]
  have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)
  linarith

end Section4Errata

/-! ### Section 4.4: Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity**: there exists a concrete non-degenerate symmetric witness
family `W : Fin 3 → Finset (Fin 6)` of uniform witness size `L = 3` (`Function.Injective W`)
with query `q = 0`, neighborhood `Nk = {0, 1}`, neighbor `u = 1 ∈ Nk`, and non-neighbor
`w = 2 ∉ Nk` satisfying `HasOverlapGap W q Nk 1`, positive `normalizedOverlapInfo W q u`,
positive `unionOverlapInfo W q u`, and strictly positive gap separation. -/
theorem exists_overlapIsomorphism_witness :
    ∃ (W : Fin 3 → Finset (Fin 6)) (q : Fin 3) (Nk : Finset (Fin 3)) (u w : Fin 3),
      Function.Injective W ∧ (∀ v : Fin 3, (W v).card = 3) ∧ u ∈ Nk ∧ w ∉ Nk ∧
      HasOverlapGap W q Nk 1 ∧ 0 < normalizedOverlapInfo W q u ∧ 0 < unionOverlapInfo W q u ∧
      0 < unionOverlapInfo W q u - unionOverlapInfo W q w ∧
      0 < normalizedOverlapInfo W q u - normalizedOverlapInfo W q w := by
  let W : Fin 3 → Finset (Fin 6) := ![{0, 1, 2}, {1, 2, 3}, {2, 4, 5}]
  have hcard : ∀ v : Fin 3, (W v).card = 3 := by decide
  have hov00 : witnessOverlapReal W 0 0 = 3 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 0).card = 3 by decide, Nat.cast_ofNat]
  have hov01 : witnessOverlapReal W 0 1 = 2 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 1).card = 2 by decide, Nat.cast_ofNat]
  have hov02 : witnessOverlapReal W 0 2 = 1 := by
    rw [witnessOverlapReal_def, show (W 0 ∩ W 2).card = 1 by decide, Nat.cast_one]
  have hgap : HasOverlapGap W 0 {0, 1} 1 := by
    rw [hasOverlapGap_iff]
    refine ⟨zero_lt_one, fun a ha b hb ↦ ?_⟩
    fin_cases b <;> dsimp at hb ⊢
    · exact absurd (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hb
    · exact absurd (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3))) hb
    · fin_cases a <;> dsimp at ha ⊢
      · rw [hov00, hov02]; norm_num
      · rw [hov01, hov02]; norm_num
      · exact absurd ha (by decide)
  have hq_ne : (W 0).Nonempty := ⟨0, by decide⟩
  have hu_ne : (W 1).Nonempty := ⟨1, by decide⟩
  have hU01 : (W 0 ∪ W 1).card = 4 := by decide
  refine ⟨W, 0, {0, 1}, 1, 2, ?_, hcard, by decide, by decide, hgap, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · rw [normalizedOverlapInfo_eq_overlapInfoIsoFun_jaccard W 0 1 hq_ne hu_ne,
      overlapInfoIsoFun_def, hov01, hU01, Nat.cast_ofNat]
    exact Real.log_pos (by norm_num : (1 : ℝ) < 1 + 2 / 4)
  · rw [unionOverlapInfo_eq_log_mul_div_union W 0 1 hq_ne hu_ne, hcard 0, hcard 1, hU01,
      Nat.cast_ofNat]
    exact Real.log_pos (by norm_num : (1 : ℝ) < 3 * 3 / 4)
  · have hbounds := hgap.unionOverlapInfo_gap_bounds (u := 1) (w := 2) (by decide) (by decide)
      (hcard 0) (hcard 1) (hcard 2) (by decide)
    exact lt_of_lt_of_le hbounds.1 (hbounds.2.1.trans hbounds.2.2.1)
  · have hbounds := hgap.normalizedOverlapInfo_gap_bounds (u := 1) (w := 2) (by decide) (by decide)
      (hcard 0) (hcard 1) (hcard 2) (by decide)
    exact lt_of_lt_of_le hbounds.1 (hbounds.2.1.trans hbounds.2.2.1)

end NonVacuity

end Papers.arxiv_2512_00378
