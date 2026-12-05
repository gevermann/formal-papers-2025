module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Optimal K dual frames and pairs in the presence of erasures", arXiv:2508.01964
   (v1), https://arxiv.org/abs/2508.01964. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01964.OptimalityDefs

/-!
# Characterization of Optimal `K`-Dual Pairs

Complete formalization of Section 3 of Mondal, Han, and Mohapatra (`arXiv:2508.01964v1`),
characterizing `1`-erasure operator-norm optimal `K`-dual pairs and `1`- and `2`-erasure
spectrally optimal `K`-dual pairs on finite-dimensional Hilbert spaces.

## Main declarations

* Subsection 3.1 (operator-norm pairwise optimality): `minPairOpNormErrorOne_eq_trace_div_card`,
  `minPairOpNormErrorOne_eq_trace_div_card_of_finrank_le`,
  `isOpNormOptimalPairOne_iff_norm_mul_norm_eq`, `isOpNormOptimalPairOne_iff_of_isDualPair`,
  `exists_self_opNormOptimalPairOne`, `IsOpNormOptimalPairOne.inner_eq_trace_div_card`,
  `IsOpNormOptimalPairOne.isOneUniformDualPair`, `isOpNormOptimalPairOne_comp_unitary_iff`.
* Subsection 3.2 (`1`- and `2`-erasure spectral-radius pairwise optimality):
  `spectralError_two_eq_sup_pair`, `minPairSpectralError_one_eq_trace_div_card`,
  `spectrallyOptimalPair_one_iff_isOneUniformDualPair`, `exists_self_spectrallyOptimalPair_one`,
  `exists_joint_opNorm_and_spectrallyOptimalPair_one`,
  `gelfandRadius_erasureErrorOp_pair_of_spectrallyOptimalPair_one`,
  `spectralError_two_eq_sup_of_spectrallyOptimalPair_one`, `twoErasurePairBound`,
  `twoErasurePairBound_eq_pos_branch`, `twoErasurePairBound_le_minPairSpectralError_two`,
  `minPairSpectralError_two_eq_of_exists_isTwoUniformDualPair`,
  `spectrallyOptimalPair_two_iff_isTwoUniformDualPair`, `spectrallyOptimalPair_comp_unitary_iff`.
* Witnesses on `Fin 3 → EuclideanSpace ℝ (Fin 2)`: `mercedesBenzFinThree`,
  `isTwoUniformDualPair_mercedesBenzFinThree`, `mercedesBenzFinThree_optimal_witness`,
  `uniformTwoOneFinThree_optimal_not_twoUniform`.

## Source correspondence

Corresponds to `arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`), Section 3 (ll. 143–415): Proposition 3.4 (`thm4point1`), Remark 3.5
(`Thm3point5`), Corollary 3.6 (`cor3point5`), Remark 3.7 (`thm3point7`), Equation (4)
(`eqn3point3`), Theorem 3.8 (`thm5point2`), Remarks 3.9–3.10 (`Thm3point5`, ll. 306–312),
Equations (5) and (7) (`eqn3point4*`, `eqation7`), Theorem 3.11 (`theorem3point5twoerasure`,
Equation (6) `equation7expression`), and Proposition 3.12 (ll. 409–411).

## Formalization notes

See `Papers/arxiv_2508_01964/README.md` (`## Formalization Notes`) for notes on Section 3.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open Module (finrank)
open scoped InnerProductSpace InnerProduct ComplexConjugate

/-! ### Subsection 3.1: Operator-Norm Pairwise Optimality -/

section OpNormAndHelpers

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma inner_apply_self_of_nonneg {K : E →L[𝕜] E} (hK : 0 ≤ K) (x : E) :
    ⟪x, K.toLinearMap x⟫_𝕜 = (RCLike.re ⟪K x, x⟫_𝕜 : 𝕜) ∧ 0 ≤ RCLike.re ⟪K x, x⟫_𝕜 := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hK
  have hsym : ⟪K x, x⟫_𝕜 = ⟪x, K x⟫_𝕜 := hpos.isSymmetric x x
  have him : RCLike.im ⟪K x, x⟫_𝕜 = 0 := by
    have h := congrArg RCLike.im (hsym.trans (inner_conj_symm x (K x)).symm)
    simp only [RCLike.conj_im] at h; linarith
  refine ⟨?_, by rw [← ContinuousLinearMap.reApplyInnerSelf_apply]; exact hpos.2 x⟩
  change ⟪x, K x⟫_𝕜 = _; rw [← hsym]
  exact RCLike.ext (RCLike.ofReal_re _).symm (him.trans (RCLike.ofReal_im _).symm)

private lemma re_trace_nonneg_of_nonneg [FiniteDimensional 𝕜 E]
    {K : E →L[𝕜] E} (hK : 0 ≤ K) : 0 ≤ RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) := by
  rw [LinearMap.trace_eq_sum_inner K.toLinearMap (stdOrthonormalBasis 𝕜 E), map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [(inner_apply_self_of_nonneg hK _).1, RCLike.ofReal_re]
  exact (inner_apply_self_of_nonneg hK _).2

private lemma trace_eq_ofReal_re_of_nonneg [FiniteDimensional 𝕜 E]
    {K : E →L[𝕜] E} (hK : 0 ≤ K) :
    LinearMap.trace 𝕜 E K.toLinearMap = (RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) : 𝕜) := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner K.toLinearMap b, map_sum, RCLike.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [(inner_apply_self_of_nonneg hK (b k)).1, RCLike.ofReal_re]

private lemma spectralError_one_le_opNormErrorOne [Fintype ι] [Nonempty ι] (F G : ι → E) :
    spectralError 𝕜 1 F G ≤ opNormErrorOne 𝕜 F G :=
  spectralError_one_le_iff.mpr fun i ↦
    ((norm_inner_le_norm (G i) (F i)).trans_eq (mul_comm _ _)).trans (le_opNormErrorOne 𝕜 F G i)

private lemma trace_div_card_le_spectralError_one [Fintype ι] [Nonempty ι] [FiniteDimensional 𝕜 E]
    {K : E →L[𝕜] E} {F G : ι → E} (hFG : KFrame.IsDual 𝕜 K F G) :
    RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) ≤
      spectralError 𝕜 1 F G := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm, ← hFG.sum_inner_eq_trace, map_sum]
  calc ∑ i : ι, RCLike.re ⟪G i, F i⟫_𝕜
      ≤ ∑ i : ι, ‖⟪G i, F i⟫_𝕜‖ := Finset.sum_le_sum fun _ _ ↦ RCLike.re_le_norm _
    _ ≤ ∑ _i : ι, spectralError 𝕜 1 F G := Finset.sum_le_sum fun i _ ↦ le_spectralError_one F G i
    _ = (Fintype.card ι : ℝ) * spectralError 𝕜 1 F G := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma inner_eq_trace_div_card_of_norm_inner_le [Fintype ι] [Nonempty ι]
    [FiniteDimensional 𝕜 E] {K : E →L[𝕜] E} {F G : ι → E} (hFG : KFrame.IsDual 𝕜 K F G)
    (hle : ∀ i : ι, ‖⟪G i, F i⟫_𝕜‖ ≤
      RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)) (i : ι) :
    ⟪G i, F i⟫_𝕜 =
      ((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) ∧
    ‖⟪G i, F i⟫_𝕜‖ =
      RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) := by
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hre_le : ∀ j : ι, RCLike.re ⟪G j, F j⟫_𝕜 ≤ c :=
    fun j ↦ (RCLike.re_le_norm _).trans (hle j)
  have hdiff : ∑ j : ι, (c - RCLike.re ⟪G j, F j⟫_𝕜) = 0 := by
    rw [Finset.sum_sub_distrib, ← map_sum, hFG.sum_inner_eq_trace, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hNne, sub_self]
  have hre_eq : RCLike.re ⟪G i, F i⟫_𝕜 = c := by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hre_le j)).mp
      hdiff i (Finset.mem_univ i)]
  have hnorm_eq : ‖⟪G i, F i⟫_𝕜‖ = c := le_antisymm (hle i) (hre_eq ▸ RCLike.re_le_norm _)
  have him_eq : RCLike.im ⟪G i, F i⟫_𝕜 = 0 := by
    have hnsq := RCLike.norm_sq_eq_def (z := ⟪G i, F i⟫_𝕜)
    rw [hnorm_eq, hre_eq] at hnsq; nlinarith
  exact ⟨RCLike.ext (hre_eq.trans (RCLike.ofReal_re c).symm)
    (him_eq.trans (RCLike.ofReal_im c).symm), hnorm_eq⟩

/-- Infimal pairwise `1`-erasure operator-norm error equals `RCLike.re (tr K) / Fintype.card ι`
for `0 ≤ K` and `finrank 𝕜 K.range ≤ Fintype.card ι`. -/
theorem minPairOpNormErrorOne_eq_trace_div_card [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    (hrank : finrank 𝕜 K.range ≤ Fintype.card ι) :
    minPairOpNormErrorOne 𝕜 ι K =
      RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) := by
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  obtain ⟨F₀, hF₀_pair, _, _, hF₀_norm⟩ := KFrame.exists_uniform_isDualPair_self hK hrank
  have hF₀_err : opNormErrorOne 𝕜 F₀ F₀ = c := by
    rw [opNormErrorOne_eq_sup',
      show (fun i : ι ↦ ‖F₀ i‖ * ‖F₀ i‖) = fun _ ↦ c from funext fun i ↦ by rw [← sq, hF₀_norm i],
      Finset.sup'_const]
  rw [minPairOpNormErrorOne_def]
  have hbdd : BddBelow {r : ℝ | ∃ F G : ι → E,
      KFrame.IsDualPair 𝕜 K F G ∧ r = opNormErrorOne 𝕜 F G} :=
    ⟨0, by rintro _ ⟨F, G, _, rfl⟩; exact opNormErrorOne_nonneg F G⟩
  refine le_antisymm ((csInf_le hbdd ⟨F₀, F₀, hF₀_pair, rfl⟩).trans_eq hF₀_err)
    (le_csInf ⟨opNormErrorOne 𝕜 F₀ F₀, F₀, F₀, hF₀_pair, rfl⟩ fun _ ⟨F, G, hFG, hr⟩ ↦ hr ▸
      (trace_div_card_le_spectralError_one hFG.1).trans (spectralError_one_le_opNormErrorOne F G))

/-- Infimal pairwise `1`-erasure operator-norm error equals `RCLike.re (tr K) / Fintype.card ι`
under `finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem minPairOpNormErrorOne_eq_trace_div_card_of_finrank_le [CompleteSpace E]
    [FiniteDimensional 𝕜 E] [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    (hn : finrank 𝕜 E ≤ Fintype.card ι) :
    minPairOpNormErrorOne 𝕜 ι K =
      RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) :=
  minPairOpNormErrorOne_eq_trace_div_card hK ((Submodule.finrank_le K.range).trans hn)

/-- For `0 ≤ K`, `IsOpNormOptimalPairOne 𝕜 K F G` holds iff `(F, G)` is a `K`-dual pair and
`‖F i‖ * ‖G i‖ = RCLike.re (tr K) / Fintype.card ι` for every `i`. -/
theorem isOpNormOptimalPairOne_iff_norm_mul_norm_eq [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) {F G : ι → E} :
    IsOpNormOptimalPairOne 𝕜 K F G ↔ KFrame.IsDualPair 𝕜 K F G ∧
      ∀ i : ι, ‖F i‖ * ‖G i‖ =
        RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) := by
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  rw [isOpNormOptimalPairOne_iff]
  refine and_congr_right fun hFG ↦ ?_
  rw [minPairOpNormErrorOne_eq_trace_div_card hK hFG.1.finrank_range_le_card]
  refine ⟨fun herr i ↦ ?_, fun hnorm ↦ ?_⟩
  · have hle_op : ∀ j : ι, ‖F j‖ * ‖G j‖ ≤ c := fun j ↦ (le_opNormErrorOne 𝕜 F G j).trans_eq herr
    have hle_in : ∀ j : ι, ‖⟪G j, F j⟫_𝕜‖ ≤ c := fun j ↦
      ((norm_inner_le_norm (G j) (F j)).trans_eq (mul_comm _ _)).trans (hle_op j)
    have hin_eq := (inner_eq_trace_div_card_of_norm_inner_le hFG.1 hle_in i).2
    exact le_antisymm (hle_op i)
      ((hin_eq.symm.trans_le (norm_inner_le_norm (G i) (F i))).trans_eq (mul_comm _ _))
  · rw [opNormErrorOne_eq_sup', show (fun i : ι ↦ ‖F i‖ * ‖G i‖) = fun _ ↦ c from funext hnorm,
      Finset.sup'_const]

/-- Characterization of `IsOpNormOptimalPairOne` for a given `K`-dual pair `(F, G)`. -/
theorem isOpNormOptimalPairOne_iff_of_isDualPair [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) {F G : ι → E}
    (hFG : KFrame.IsDualPair 𝕜 K F G) :
    IsOpNormOptimalPairOne 𝕜 K F G ↔
      ∀ i : ι, ‖F i‖ * ‖G i‖ =
        RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) :=
  (isOpNormOptimalPairOne_iff_norm_mul_norm_eq hK).trans (and_iff_right hFG)

/-- Existence of a self-dual `1`-erasure operator-norm optimal `K`-frame `(F, F)` for `0 ≤ K`
and `finrank 𝕜 K.range ≤ Fintype.card ι`. -/
theorem exists_self_opNormOptimalPairOne [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]
    [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) (hrank : finrank 𝕜 K.range ≤ Fintype.card ι) :
    ∃ F : ι → E, KFrame.IsFrame 𝕜 K F ∧ IsOpNormOptimalPairOne 𝕜 K F F := by
  obtain ⟨F, hpair, hframe, _, hnorm⟩ := KFrame.exists_uniform_isDualPair_self hK hrank
  exact ⟨F, hframe, (isOpNormOptimalPairOne_iff_norm_mul_norm_eq hK).mpr
    ⟨hpair, fun i ↦ by rw [← sq, hnorm i]⟩⟩

/-- Existence of a self-dual `1`-erasure operator-norm optimal `K`-frame `(F, F)` under
`finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem exists_self_opNormOptimalPairOne_of_finrank_le [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) (hn : finrank 𝕜 E ≤ Fintype.card ι) :
    ∃ F : ι → E, KFrame.IsFrame 𝕜 K F ∧ IsOpNormOptimalPairOne 𝕜 K F F :=
  exists_self_opNormOptimalPairOne hK ((Submodule.finrank_le K.range).trans hn)

/-- Pointwise inner-product identity for any `1`-erasure operator-norm optimal `K`-dual pair
when `0 ≤ K`. -/
theorem IsOpNormOptimalPairOne.inner_eq_trace_div_card [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) {F G : ι → E}
    (hopt : IsOpNormOptimalPairOne 𝕜 K F G) (i : ι) :
    ⟪G i, F i⟫_𝕜 =
      ((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) : ℝ) : 𝕜) := by
  obtain ⟨hFG, hnorm⟩ := (isOpNormOptimalPairOne_iff_norm_mul_norm_eq hK).mp hopt
  exact (inner_eq_trace_div_card_of_norm_inner_le hFG.1
    (fun j ↦ ((norm_inner_le_norm (G j) (F j)).trans_eq (mul_comm _ _)).trans_eq (hnorm j)) i).1

/-- Every `1`-erasure operator-norm optimal `K`-dual pair (`0 ≤ K`) is `1`-uniform. -/
theorem IsOpNormOptimalPairOne.isOneUniformDualPair [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) {F G : ι → E}
    (hopt : IsOpNormOptimalPairOne 𝕜 K F G) : IsOneUniformDualPair 𝕜 K F G :=
  isOneUniformDualPair_iff.mpr ⟨(isOpNormOptimalPairOne_iff.mp hopt).1, _,
    hopt.inner_eq_trace_div_card hK⟩

/-- Invariance of `IsOpNormOptimalPairOne` under commuting unitary operators. -/
theorem isOpNormOptimalPairOne_comp_unitary_iff [CompleteSpace E] [Fintype ι]
    (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E} (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    IsOpNormOptimalPairOne 𝕜 K (fun i ↦ (U : E →L[𝕜] E) (F i)) (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔
      IsOpNormOptimalPairOne 𝕜 K F G := by
  simp only [isOpNormOptimalPairOne_iff, KFrame.isDualPair_comp_unitary_iff U hcomm,
    opNormErrorOne_map_unitary]

/-! ### Subsection 3.2: Spectral-Radius Pairwise Optimality -/

/-- For `2 ≤ Fintype.card ι`, the off-diagonal `(Finset.univ : Finset ι).offDiag` is nonempty. -/
theorem offDiag_univ_nonempty [Fintype ι] (hN2 : 2 ≤ Fintype.card ι) :
    (Finset.univ : Finset ι).offDiag.Nonempty := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩⟩

/-- Explicit off-diagonal maximum formula for the `2`-erasure spectral-radius error
`spectralError 𝕜 2 F G` when `2 ≤ Fintype.card ι`. -/
theorem spectralError_two_eq_sup_pair [Fintype ι] (hN2 : 2 ≤ Fintype.card ι) (F G : ι → E) :
    spectralError 𝕜 2 F G =
      (Finset.univ : Finset ι).offDiag.sup' (offDiag_univ_nonempty hN2) fun p ↦
        max ‖(RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜 +
              ContinuousLinearMap.principalSqrt
                ((RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜) ^ 2 +
                  4 * RCLike.map 𝕜 ℂ ⟪F p.1, G p.2⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F p.2, G p.1⟫_𝕜)) / 2‖
          ‖(RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜 -
              ContinuousLinearMap.principalSqrt
                ((RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜) ^ 2 +
                  4 * RCLike.map 𝕜 ℂ ⟪F p.1, G p.2⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F p.2, G p.1⟫_𝕜)) / 2‖ := by
  classical
  let f : ι × ι → ℝ := fun p ↦
    max ‖(RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜 +
          ContinuousLinearMap.principalSqrt
            ((RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜) ^ 2 +
              4 * RCLike.map 𝕜 ℂ ⟪F p.1, G p.2⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F p.2, G p.1⟫_𝕜)) / 2‖
      ‖(RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜 -
          ContinuousLinearMap.principalSqrt
            ((RCLike.map 𝕜 ℂ ⟪F p.1, G p.1⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F p.2, G p.2⟫_𝕜) ^ 2 +
              4 * RCLike.map 𝕜 ℂ ⟪F p.1, G p.2⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F p.2, G p.1⟫_𝕜)) / 2‖
  change spectralError 𝕜 2 F G = (Finset.univ : Finset ι).offDiag.sup' (offDiag_univ_nonempty hN2) f
  refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ ?_)
    (Finset.sup'_le (offDiag_univ_nonempty hN2) f fun p hp ↦ ?_)
  · rw [ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair F G hij]
    exact Finset.le_sup' f (b := (i, j))
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  · have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact (ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair F G hij).symm.trans_le
      (le_spectralError_two (𝕜 := 𝕜) F G hij)

/-- Minimal pairwise `1`-erasure spectral radius equals `RCLike.re (tr K) / Fintype.card ι` for
`0 ≤ K` and `finrank 𝕜 K.range ≤ Fintype.card ι`. -/
theorem minPairSpectralError_one_eq_trace_div_card [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    (hrank : finrank 𝕜 K.range ≤ Fintype.card ι) :
    minPairSpectralError 𝕜 ι K 1 =
      RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) := by
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  obtain ⟨F₀, hF₀_pair, _, _, hF₀_norm⟩ := KFrame.exists_uniform_isDualPair_self hK hrank
  have hF₀_err : spectralError 𝕜 1 F₀ F₀ = c := by
    rw [spectralError_one_eq_sup', show (fun i : ι ↦ ‖⟪F₀ i, F₀ i⟫_𝕜‖) = fun _ ↦ c from
      funext fun i ↦ by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hF₀_norm i],
      Finset.sup'_const]
  rw [minPairSpectralError_succ_def]
  have hbdd : BddBelow {r : ℝ | ∃ F G : ι → E,
      SpectrallyOptimalPair 𝕜 ι K 0 F G ∧ r = spectralError 𝕜 1 F G} :=
    ⟨0, by rintro _ ⟨F, G, _, rfl⟩; exact spectralError_nonneg 1 F G⟩
  have hF₀_zero : SpectrallyOptimalPair 𝕜 ι K 0 F₀ F₀ := spectrallyOptimalPair_zero_iff.mpr hF₀_pair
  refine le_antisymm ((csInf_le hbdd ⟨F₀, F₀, hF₀_zero, rfl⟩).trans_eq hF₀_err)
    (le_csInf ⟨spectralError 𝕜 1 F₀ F₀, F₀, F₀, hF₀_zero, rfl⟩ fun _ ⟨F, G, hFG, hr⟩ ↦
      hr ▸ trace_div_card_le_spectralError_one (spectrallyOptimalPair_zero_iff.mp hFG).1)

/-- Minimal pairwise `1`-erasure spectral radius equals `RCLike.re (tr K) / Fintype.card ι` under
`finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem minPairSpectralError_one_eq_trace_div_card_of_finrank_le [CompleteSpace E]
    [FiniteDimensional 𝕜 E] [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    (hn : finrank 𝕜 E ≤ Fintype.card ι) :
    minPairSpectralError 𝕜 ι K 1 =
      RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) :=
  minPairSpectralError_one_eq_trace_div_card hK ((Submodule.finrank_le K.range).trans hn)

/-- For `0 ≤ K`, `SpectrallyOptimalPair 𝕜 ι K 1 F G` holds iff `(F, G)` is a `1`-uniform
`K`-dual pair. -/
theorem spectrallyOptimalPair_one_iff_isOneUniformDualPair [CompleteSpace E]
    [FiniteDimensional 𝕜 E] [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) {F G : ι → E} :
    SpectrallyOptimalPair 𝕜 ι K 1 F G ↔ IsOneUniformDualPair 𝕜 K F G := by
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  rw [spectrallyOptimalPair_succ_iff, spectrallyOptimalPair_zero_iff, isOneUniformDualPair_iff]
  refine and_congr_right fun hFG ↦ ?_
  rw [minPairSpectralError_one_eq_trace_div_card hK hFG.1.finrank_range_le_card]
  refine ⟨fun herr ↦ ⟨(c : 𝕜), fun i ↦ (inner_eq_trace_div_card_of_norm_inner_le hFG.1
    (fun j ↦ (le_spectralError_one F G j).trans_eq herr) i).1⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  have hunif : IsOneUniformDualPair 𝕜 K F G := isOneUniformDualPair_iff.mpr ⟨hFG, d, hd⟩
  have hc_nonneg : 0 ≤ c := div_nonneg (re_trace_nonneg_of_nonneg hK) (Nat.cast_nonneg _)
  have hnorm : ∀ i : ι, ‖⟪G i, F i⟫_𝕜‖ = c := fun i ↦ by
    rw [hunif.inner_eq_trace_div_card i, trace_eq_ofReal_re_of_nonneg hK,
      show ((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) : 𝕜) / (Fintype.card ι : 𝕜)) =
        (c : 𝕜) by simp [c], RCLike.norm_ofReal, abs_of_nonneg hc_nonneg]
  rw [spectralError_one_eq_sup', show (fun i : ι ↦ ‖⟪G i, F i⟫_𝕜‖) = fun _ ↦ c from funext hnorm,
    Finset.sup'_const]

/-- Existence of a self-dual `K`-frame `F` that is `1`-erasure spectrally optimal. -/
theorem exists_self_spectrallyOptimalPair_one [CompleteSpace E] [FiniteDimensional 𝕜 E] [Fintype ι]
    [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) (hrank : finrank 𝕜 K.range ≤ Fintype.card ι) :
    ∃ F : ι → E, KFrame.IsFrame 𝕜 K F ∧ SpectrallyOptimalPair 𝕜 ι K 1 F F := by
  obtain ⟨F, hframe, hopt⟩ := exists_self_opNormOptimalPairOne hK hrank
  exact ⟨F, hframe,
    (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr (hopt.isOneUniformDualPair hK)⟩

/-- Joint existence of a self-dual `K`-frame `(F, F)` minimizing both `opNormErrorOne` and
`spectralError 1` over all `K`-dual pairs. -/
theorem exists_joint_opNorm_and_spectrallyOptimalPair_one [CompleteSpace E] [FiniteDimensional 𝕜 E]
    [Fintype ι] [Nonempty ι] {K : E →L[𝕜] E} (hK : 0 ≤ K)
    (hrank : finrank 𝕜 K.range ≤ Fintype.card ι) :
    ∃ F : ι → E, KFrame.IsFrame 𝕜 K F ∧ IsOpNormOptimalPairOne 𝕜 K F F ∧
      SpectrallyOptimalPair 𝕜 ι K 1 F F := by
  obtain ⟨F, hframe, hopt⟩ := exists_self_opNormOptimalPairOne hK hrank
  exact ⟨F, hframe, hopt,
    (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr (hopt.isOneUniformDualPair hK)⟩

/-- Rank-two erasure spectral radius formula for any `1`-erasure spectrally optimal `K`-dual pair
`(F, G)` when `0 ≤ K` and `i ≠ j`. -/
theorem gelfandRadius_erasureErrorOp_pair_of_spectrallyOptimalPair_one [CompleteSpace E]
    [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι] {K : E →L[𝕜] E} (hK : 0 ≤ K) {F G : ι → E}
    (hFG : SpectrallyOptimalPair 𝕜 ι K 1 F G) {i j : ι} (hij : i ≠ j) :
    gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i, j}) =
      ‖((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) : ℝ) : ℂ) +
        ContinuousLinearMap.principalSqrt
          (RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜)‖ := by
  have : Nonempty ι := ⟨i⟩
  let c : ℝ := RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ)
  have hc_nonneg : 0 ≤ c := div_nonneg (re_trace_nonneg_of_nonneg hK) (Nat.cast_nonneg _)
  have hunif := (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mp hFG
  have hdiag : ∀ k : ι, RCLike.map 𝕜 ℂ ⟪F k, G k⟫_𝕜 = (c : ℂ) := fun k ↦ by
    have hk : ⟪G k, F k⟫_𝕜 = (c : 𝕜) := by
      rw [hunif.inner_eq_trace_div_card k, trace_eq_ofReal_re_of_nonneg hK]; simp [c]
    rw [← inner_conj_symm, hk, RCLike.conj_ofReal]
    apply Complex.ext <;> simp [RCLike.map_apply]
  rw [ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair_of_diag_eq F G hij
    ((hdiag i).trans (hdiag j).symm) (by rw [hdiag i, Complex.ofReal_re]; exact hc_nonneg)
    (by rw [hdiag i, Complex.ofReal_im]), hdiag i]

/-- Simplified `2`-erasure spectral radius formula for any `1`-erasure spectrally optimal `K`-dual
pair `(F, G)` when `2 ≤ Fintype.card ι` and `0 ≤ K`. -/
theorem spectralError_two_eq_sup_of_spectrallyOptimalPair_one [CompleteSpace E]
    [FiniteDimensional 𝕜 E] [Fintype ι] (hN2 : 2 ≤ Fintype.card ι) {K : E →L[𝕜] E} (hK : 0 ≤ K)
    {F G : ι → E} (hFG : SpectrallyOptimalPair 𝕜 ι K 1 F G) :
    spectralError 𝕜 2 F G =
      (Finset.univ : Finset ι).offDiag.sup' (offDiag_univ_nonempty hN2) fun p ↦
        ‖((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) : ℝ) : ℂ) +
          ContinuousLinearMap.principalSqrt
            (RCLike.map 𝕜 ℂ ⟪F p.1, G p.2⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F p.2, G p.1⟫_𝕜)‖ := by
  classical
  let f : ι × ι → ℝ := fun p ↦
    ‖((RCLike.re (LinearMap.trace 𝕜 E K.toLinearMap) / (Fintype.card ι : ℝ) : ℝ) : ℂ) +
      ContinuousLinearMap.principalSqrt
        (RCLike.map 𝕜 ℂ ⟪F p.1, G p.2⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F p.2, G p.1⟫_𝕜)‖
  change spectralError 𝕜 2 F G = (Finset.univ : Finset ι).offDiag.sup' (offDiag_univ_nonempty hN2) f
  refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ ?_)
    (Finset.sup'_le (offDiag_univ_nonempty hN2) f fun p hp ↦ ?_)
  · rw [gelfandRadius_erasureErrorOp_pair_of_spectrallyOptimalPair_one hK hFG hij]
    exact Finset.le_sup' f (b := (i, j))
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  · have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    exact (gelfandRadius_erasureErrorOp_pair_of_spectrallyOptimalPair_one hK hFG hij).symm.trans_le
      (le_spectralError_two (𝕜 := 𝕜) F G hij)

/-- Commuting unitary operators preserve `SpectrallyOptimalPair 𝕜 ι K m` for every `m : ℕ`. -/
theorem spectrallyOptimalPair_comp_unitary_iff [CompleteSpace E] [Fintype ι]
    (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E} (hcomm : Commute (U : E →L[𝕜] E) K) (m : ℕ)
    (F G : ι → E) :
    SpectrallyOptimalPair 𝕜 ι K m (fun i ↦ (U : E →L[𝕜] E) (F i))
        (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔ SpectrallyOptimalPair 𝕜 ι K m F G := by
  induction m with
  | zero => simp only [spectrallyOptimalPair_zero_iff, KFrame.isDualPair_comp_unitary_iff U hcomm]
  | succ m ih => simp only [spectrallyOptimalPair_succ_iff, ih, spectralError_map_unitary]

/-- Commuting unitary operators preserve `1`-erasure pairwise spectral optimality. -/
theorem spectrallyOptimalPair_one_comp_unitary_iff [CompleteSpace E] [Fintype ι]
    (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E} (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    SpectrallyOptimalPair 𝕜 ι K 1 (fun i ↦ (U : E →L[𝕜] E) (F i))
        (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔ SpectrallyOptimalPair 𝕜 ι K 1 F G :=
  spectrallyOptimalPair_comp_unitary_iff U hcomm 1 F G

/-- Commuting unitary operators preserve `2`-erasure pairwise spectral optimality. -/
theorem spectrallyOptimalPair_two_comp_unitary_iff [CompleteSpace E] [Fintype ι]
    (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E} (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    SpectrallyOptimalPair 𝕜 ι K 2 (fun i ↦ (U : E →L[𝕜] E) (F i))
        (fun i ↦ (U : E →L[𝕜] E) (G i)) ↔ SpectrallyOptimalPair 𝕜 ι K 2 F G :=
  spectrallyOptimalPair_comp_unitary_iff U hcomm 2 F G

end OpNormAndHelpers

/-! ### Subsection 3.2 (Continued): Two-Erasure Pair Optimality on Real Hilbert Spaces -/

section TwoErasureRealPairOptimality

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Piecewise expression for the `2`-erasure minimal spectral radius bound over `K`-dual pairs on
a real Hilbert space. -/
def twoErasurePairBound (N : ℕ) (K : E →L[ℝ] E) : ℝ :=
  if (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (N : ℝ) ≤
      LinearMap.trace ℝ E (K ∘L K).toLinearMap then
    LinearMap.trace ℝ E K.toLinearMap / (N : ℝ) +
      Real.sqrt (((N : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)))
  else
    Real.sqrt ((((N : ℝ) - 2) * (LinearMap.trace ℝ E K.toLinearMap) ^ 2 +
      (N : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)))

/-- Definitional equation for `twoErasurePairBound`. -/
theorem twoErasurePairBound_def (N : ℕ) (K : E →L[ℝ] E) :
    twoErasurePairBound N K =
      if (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (N : ℝ) ≤
          LinearMap.trace ℝ E (K ∘L K).toLinearMap then
        LinearMap.trace ℝ E K.toLinearMap / (N : ℝ) +
          Real.sqrt (((N : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap -
            (LinearMap.trace ℝ E K.toLinearMap) ^ 2) / ((N : ℝ) ^ 2 * ((N : ℝ) - 1)))
      else
        Real.sqrt ((((N : ℝ) - 2) * (LinearMap.trace ℝ E K.toLinearMap) ^ 2 +
          (N : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap) /
            ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) := by rfl

private lemma offDiag_avg_eq [Fintype ι] (hN2 : 2 ≤ Fintype.card ι) (K : E →L[ℝ] E) :
    (LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ)) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) =
    ((Fintype.card ι : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2) /
      ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1)) := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show Fintype.card ι ≠ 1 by omega))
  field_simp [hN0, hN1]

private lemma sum_erase_const_avg [Fintype ι] [DecidableEq ι] (hN2 : 2 ≤ Fintype.card ι) (μ : ℝ) :
    (∑ i : ι, ∑ _j ∈ Finset.univ.erase i,
        μ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) = μ := by
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show Fintype.card ι ≠ 1 by omega))
  have hcard : ∀ i : ι, ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hN0, hN1]

section CompleteReal

variable [CompleteSpace E] [FiniteDimensional ℝ E] [Fintype ι]

/-- For `0 ≤ K` and `finrank ℝ K.range ≤ Fintype.card ι`, `(tr K)^2 / N ≤ tr(K^2)` holds, reducing
`twoErasurePairBound` to its first branch. -/
theorem twoErasurePairBound_eq_pos_branch [Nonempty ι] {K : E →L[ℝ] E} (hK : 0 ≤ K)
    (hrank : finrank ℝ K.range ≤ Fintype.card ι) :
    twoErasurePairBound (Fintype.card ι) K =
      LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) +
        Real.sqrt (((Fintype.card ι : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap -
          (LinearMap.trace ℝ E K.toLinearMap) ^ 2) /
            ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1))) := by
  obtain ⟨F₀, hF₀, _, _, _⟩ := KFrame.exists_uniform_isDualPair_self hK hrank
  have hcs := hF₀.1.re_trace_sq_le_card_mul_re_trace_comp_self hK
  simp only [RCLike.re_to_real] at hcs
  have hcond : (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ) ≤
      LinearMap.trace ℝ E (K ∘L K).toLinearMap :=
    (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)
  rw [twoErasurePairBound_def]; split_ifs; rfl

omit [CompleteSpace E] in
private lemma offDiag_avg_nonneg (hN2 : 2 ≤ Fintype.card ι) {K : E →L[ℝ] E} (hK : 0 ≤ K)
    {F G : ι → E} (hdual : KFrame.IsDual ℝ K F G) :
    0 ≤ (LinearMap.trace ℝ E (K ∘L K).toLinearMap -
          (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  have hcs := hdual.re_trace_sq_le_card_mul_re_trace_comp_self hK
  simp only [RCLike.re_to_real] at hcs
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ Fintype.card ι by omega))
  exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hNpos).mpr (by linarith)))
    (mul_nonneg hNpos.le hN1)

omit [CompleteSpace E] in
private lemma sum_erase_fg_eq [DecidableEq ι] [Nonempty ι] {K : E →L[ℝ] E} {F G : ι → E}
    (h1 : IsOneUniformDual ℝ K F G) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ) =
      LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ) := by
  rw [← h1.sum_offDiag_inner_mul_inner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (G j) (F i), real_inner_comm (G i) (F j), mul_comm]

private lemma gelfandRadius_pair_real_of_nonneg_prod [DecidableEq ι] {K : E →L[ℝ] E} (hK : 0 ≤ K)
    {F G : ι → E} (hFG : SpectrallyOptimalPair ℝ ι K 1 F G) {i j : ι} (hij : i ≠ j)
    (hprod : 0 ≤ ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ) :
    gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F G {i, j}) =
      LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) +
        Real.sqrt (⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ) := by
  have : Nonempty ι := ⟨i⟩
  have htr : 0 ≤ LinearMap.trace ℝ E K.toLinearMap := by
    simpa only [RCLike.re_to_real] using re_trace_nonneg_of_nonneg hK
  have hc : 0 ≤ LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) :=
    div_nonneg htr (Nat.cast_nonneg _)
  have hgr := gelfandRadius_erasureErrorOp_pair_of_spectrallyOptimalPair_one hK hFG hij
  have hmap : RCLike.map ℝ ℂ ⟪F i, G j⟫_ℝ * RCLike.map ℝ ℂ ⟪F j, G i⟫_ℝ =
      ((⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [hgr, RCLike.re_to_real, hmap, ContinuousLinearMap.principalSqrt_ofReal_nonneg hprod,
    ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg hc (Real.sqrt_nonneg _))]

private lemma twoErasurePairBound_le_spectralError_two_of_optimal_one
    (hN2 : 2 ≤ Fintype.card ι) {K : E →L[ℝ] E} (hK : 0 ≤ K) {F G : ι → E}
    (hFG : SpectrallyOptimalPair ℝ ι K 1 F G) :
    twoErasurePairBound (Fintype.card ι) K ≤ spectralError ℝ 2 F G := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hpair, hc⟩ := isOneUniformDualPair_iff.mp
    ((spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mp hFG)
  let μ : ℝ := LinearMap.trace ℝ E (K ∘L K).toLinearMap -
    (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ)
  let avg : ℝ := μ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
  have havg_nonneg : 0 ≤ avg := offDiag_avg_nonneg hN2 hK hpair.1
  have hex : ∃ i j : ι, i ≠ j ∧ avg ≤ ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ := by
    by_contra! hlt
    have hlt_sum : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ) <
        ∑ i : ι, ∑ _j ∈ Finset.univ.erase i, avg := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      have herase_ne : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
      exact Finset.sum_lt_sum_of_nonempty herase_ne fun j hj ↦
        hlt i j (Finset.ne_of_mem_erase hj).symm
    rw [sum_erase_fg_eq (isOneUniformDual_iff.mpr ⟨hpair.1, hc⟩),
      sum_erase_const_avg hN2 μ] at hlt_sum
    exact lt_irrefl μ hlt_sum
  obtain ⟨i₀, j₀, hij₀, hle₀⟩ := hex
  rw [twoErasurePairBound_eq_pos_branch hK hpair.1.finrank_range_le_card, ← offDiag_avg_eq hN2 K]
  calc LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) + Real.sqrt avg
      ≤ LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) +
          Real.sqrt (⟪F i₀, G j₀⟫_ℝ * ⟪F j₀, G i₀⟫_ℝ) := by gcongr
    _ = gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F G {i₀, j₀}) :=
        (gelfandRadius_pair_real_of_nonneg_prod hK hFG hij₀ (havg_nonneg.trans hle₀)).symm
    _ ≤ spectralError ℝ 2 F G := le_spectralError_two (𝕜 := ℝ) F G hij₀

/-- Lower bound on `minPairSpectralError ℝ ι K 2` over all `K`-dual pairs on a real Hilbert
space when `0 ≤ K`, `2 ≤ Fintype.card ι`, and `finrank ℝ K.range ≤ Fintype.card ι`. -/
theorem twoErasurePairBound_le_minPairSpectralError_two (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} (hK : 0 ≤ K) (hrank : finrank ℝ K.range ≤ Fintype.card ι) :
    twoErasurePairBound (Fintype.card ι) K ≤ minPairSpectralError ℝ ι K 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F₀, _, hF₀_opt⟩ := exists_self_spectrallyOptimalPair_one hK hrank
  rw [minPairSpectralError_succ_def]
  exact le_csInf ⟨spectralError ℝ 2 F₀ F₀, F₀, F₀, hF₀_opt, rfl⟩ fun _ ⟨F, G, hFG, hr⟩ ↦
    hr ▸ twoErasurePairBound_le_spectralError_two_of_optimal_one hN2 hK hFG

/-- Lower bound on `minPairSpectralError ℝ ι K 2` under `finrank ℝ E ≤ Fintype.card ι`. -/
theorem twoErasurePairBound_le_minPairSpectralError_two_of_finrank_le (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} (hK : 0 ≤ K) (hn : finrank ℝ E ≤ Fintype.card ι) :
    twoErasurePairBound (Fintype.card ι) K ≤ minPairSpectralError ℝ ι K 2 :=
  twoErasurePairBound_le_minPairSpectralError_two hN2 hK ((Submodule.finrank_le K.range).trans hn)

/-- Un-branched lower bound `tr(K)/N + √((N tr(K^2) - (tr K)^2) / (N^2(N - 1)))` on
`minPairSpectralError ℝ ι K 2` when `0 ≤ K` and `2 ≤ Fintype.card ι`. -/
theorem trace_div_card_add_sqrt_le_minPairSpectralError_two (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} (hK : 0 ≤ K) (hrank : finrank ℝ K.range ≤ Fintype.card ι) :
    LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) +
      Real.sqrt (((Fintype.card ι : ℝ) * LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2) /
          ((Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) - 1))) ≤
      minPairSpectralError ℝ ι K 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [← twoErasurePairBound_eq_pos_branch hK hrank]
  exact twoErasurePairBound_le_minPairSpectralError_two hN2 hK hrank

/-- Every `2`-uniform `K`-dual pair `(F, G)` on a real Hilbert space (`0 ≤ K`, `2 ≤ card ι`) has
exact `2`-erasure spectral error `twoErasurePairBound (Fintype.card ι) K`. -/
theorem spectralError_two_eq_of_isTwoUniformDualPair (hN2 : 2 ≤ Fintype.card ι) {K : E →L[ℝ] E}
    (hK : 0 ≤ K) {F G : ι → E} (h2 : IsTwoUniformDualPair ℝ K F G) :
    spectralError ℝ 2 F G = twoErasurePairBound (Fintype.card ι) K := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨h1p, _⟩ := isTwoUniformDualPair_iff.mp h2
  obtain ⟨hpair, _⟩ := isOneUniformDualPair_iff.mp h1p
  have hopt1 := (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr h1p
  refine le_antisymm ?_ (twoErasurePairBound_le_spectralError_two_of_optimal_one hN2 hK hopt1)
  rw [spectralError_two_le_iff hN2,
    twoErasurePairBound_eq_pos_branch hK hpair.1.finrank_range_le_card, ← offDiag_avg_eq hN2 K]
  intro i j hij
  have hoff := (isTwoUniformDualPair_iff_isTwoUniformDual.mp h2).offDiag_inner_mul_inner_eq hN2 hij
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hoff
  have hflip : ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ = ⟪G j, F i⟫_ℝ * ⟪G i, F j⟫_ℝ := by
    rw [real_inner_comm (G j) (F i), real_inner_comm (G i) (F j)]
  rw [gelfandRadius_pair_real_of_nonneg_prod hK hopt1 hij
    (by rw [hflip, hoff]; exact offDiag_avg_nonneg hN2 hK hpair.1), hflip, hoff]

/-- When a `2`-uniform `K`-dual pair exists on a real Hilbert space (`0 ≤ K`, `2 ≤ Fintype.card ι`),
`minPairSpectralError ℝ ι K 2 = twoErasurePairBound (Fintype.card ι) K` and
`SpectrallyOptimalPair ℝ ι K 2 F G ↔ IsTwoUniformDualPair ℝ K F G`. -/
theorem minPairSpectralError_two_eq_of_exists_isTwoUniformDualPair (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} (hK : 0 ≤ K) (hex : ∃ F'' G'' : ι → E, IsTwoUniformDualPair ℝ K F'' G'') :
    minPairSpectralError ℝ ι K 2 = twoErasurePairBound (Fintype.card ι) K ∧
      ∀ F G : ι → E, SpectrallyOptimalPair ℝ ι K 2 F G ↔ IsTwoUniformDualPair ℝ K F G := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨F'', G'', hF''⟩ := hex
  obtain ⟨hF''1, _⟩ := isTwoUniformDualPair_iff.mp hF''
  obtain ⟨hF''pair, _⟩ := isOneUniformDualPair_iff.mp hF''1
  have hrank : finrank ℝ K.range ≤ Fintype.card ι := hF''pair.1.finrank_range_le_card
  have hF''_opt1 := (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr hF''1
  have hbdd : BddBelow {r : ℝ | ∃ F G : ι → E,
      SpectrallyOptimalPair ℝ ι K 1 F G ∧ r = spectralError ℝ 2 F G} :=
    ⟨0, by rintro _ ⟨F, G, _, rfl⟩; exact spectralError_nonneg 2 F G⟩
  have hmin_eq : minPairSpectralError ℝ ι K 2 = twoErasurePairBound (Fintype.card ι) K := by
    refine le_antisymm ?_ (twoErasurePairBound_le_minPairSpectralError_two hN2 hK hrank)
    rw [← spectralError_two_eq_of_isTwoUniformDualPair hN2 hK hF'', minPairSpectralError_succ_def]
    exact csInf_le hbdd ⟨F'', G'', hF''_opt1, rfl⟩
  refine ⟨hmin_eq, fun F G ↦ ⟨fun hopt2 ↦ ?_, fun h2 ↦ ?_⟩⟩
  · obtain ⟨hopt1, herr2⟩ := spectrallyOptimalPair_succ_iff.mp hopt2
    have hunif1 := (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mp hopt1
    obtain ⟨hpair, hc⟩ := isOneUniformDualPair_iff.mp hunif1
    let μ : ℝ := LinearMap.trace ℝ E (K ∘L K).toLinearMap -
      (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ)
    let avg : ℝ := μ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
    have havg_nonneg : 0 ≤ avg := offDiag_avg_nonneg hN2 hK hpair.1
    have herr_avg : spectralError ℝ 2 F G =
        LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ) + Real.sqrt avg := by
      rw [herr2, hmin_eq, twoErasurePairBound_eq_pos_branch hK hrank, ← offDiag_avg_eq hN2 K]
    have hle_avg : ∀ i j : ι, i ≠ j → ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ ≤ avg := fun i j hij ↦ by
      by_contra! hgt
      have hgr := gelfandRadius_pair_real_of_nonneg_prod hK hopt1 hij (havg_nonneg.trans hgt.le)
      linarith [Real.sqrt_lt_sqrt havg_nonneg hgt, le_spectralError_two (𝕜 := ℝ) F G hij]
    have hdiff_zero : (∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        (avg - ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ)) = 0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [sum_erase_const_avg hN2 μ, sum_erase_fg_eq (isOneUniformDual_iff.mpr ⟨hpair.1, hc⟩),
        sub_self]
    refine isTwoUniformDualPair_iff.mpr ⟨hunif1, avg, fun i j hij ↦ ?_⟩
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b hb ↦
        sub_nonneg.mpr (hle_avg a b (Finset.ne_of_mem_erase hb).symm)).mp
      hdiff_zero i (Finset.mem_univ i)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
      sub_nonneg.mpr (hle_avg i b (Finset.ne_of_mem_erase hb).symm)).mp houter j hj_mem
    rw [real_inner_comm (F i) (G j), real_inner_comm (F j) (G i)]; linarith
  · obtain ⟨h1p, _⟩ := isTwoUniformDualPair_iff.mp h2
    rw [spectrallyOptimalPair_succ_iff, hmin_eq]
    exact ⟨(spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr h1p,
      spectralError_two_eq_of_isTwoUniformDualPair hN2 hK h2⟩

/-- When a `2`-uniform `K`-dual pair exists on a real Hilbert space (`0 ≤ K`, `2 ≤ Fintype.card ι`),
`SpectrallyOptimalPair ℝ ι K 2 F G ↔ IsTwoUniformDualPair ℝ K F G`. -/
theorem spectrallyOptimalPair_two_iff_isTwoUniformDualPair (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} (hK : 0 ≤ K) (hex : ∃ F'' G'' : ι → E, IsTwoUniformDualPair ℝ K F'' G'')
    {F G : ι → E} :
    SpectrallyOptimalPair ℝ ι K 2 F G ↔ IsTwoUniformDualPair ℝ K F G :=
  (minPairSpectralError_two_eq_of_exists_isTwoUniformDualPair hN2 hK hex).2 F G

end CompleteReal

end TwoErasureRealPairOptimality

/-! ### Intended-Domain Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def mercedesUnitFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-2⁻¹, Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-2⁻¹, -(Real.sqrt 3 / 2)]

/-- Mercedes-Benz Parseval frame on `Fin 3 → EuclideanSpace ℝ (Fin 2)` (`N = 3 > n = 2`), forming a
`2`-uniform self-dual `1`-dual pair with diagonal `2 / 3` and off-diagonal product `1 / 9`. -/
def mercedesBenzFinThree (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (2 / 3) • mercedesUnitFinThree i

/-- Pointwise coordinate formula for `mercedesBenzFinThree`. -/
theorem mercedesBenzFinThree_def (i : Fin 3) :
    mercedesBenzFinThree i = Real.sqrt (2 / 3) • match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![-2⁻¹, Real.sqrt 3 / 2]
      | 2 => WithLp.toLp 2 ![-2⁻¹, -(Real.sqrt 3 / 2)] := by
  fin_cases i <;> rfl

private lemma inner_mercedesUnit_diag (i : Fin 3) :
    ⟪mercedesUnitFinThree i, mercedesUnitFinThree i⟫_ℝ = 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp only [mercedesUnitFinThree, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    nlinarith [hs3]

private lemma inner_mercedesUnit_offDiag {i j : Fin 3} (hij : i ≠ j) :
    ⟪mercedesUnitFinThree i, mercedesUnitFinThree j⟫_ℝ = -2⁻¹ := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    simp only [mercedesUnitFinThree, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hs3]

/-- `(mercedesBenzFinThree, mercedesBenzFinThree)` is a `2`-uniform `1`-dual pair on
`EuclideanSpace ℝ (Fin 2)` (`N = 3 > n = 2`). -/
theorem isTwoUniformDualPair_mercedesBenzFinThree :
    IsTwoUniformDualPair ℝ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      mercedesBenzFinThree mercedesBenzFinThree := by
  have hs23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdual : KFrame.IsDualPair ℝ (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      mercedesBenzFinThree mercedesBenzFinThree := by
    rw [KFrame.isDualPair_iff_isDual]; intro x
    have h0 : ⟪mercedesUnitFinThree 0, x⟫_ℝ = x 0 := by
      simp [mercedesUnitFinThree, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
    have h1 : ⟪mercedesUnitFinThree 1, x⟫_ℝ = -2⁻¹ * x 0 + Real.sqrt 3 / 2 * x 1 := by
      simp [mercedesUnitFinThree, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; ring
    have h2 : ⟪mercedesUnitFinThree 2, x⟫_ℝ = -2⁻¹ * x 0 - Real.sqrt 3 / 2 * x 1 := by
      simp [mercedesUnitFinThree, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]; ring
    ext k; revert k; rw [Fin.forall_fin_two, Fin.sum_univ_three]
    simp only [mercedesBenzFinThree, inner_smul_left, RCLike.conj_to_real, smul_smul,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_apply_eq_self, h0, h1, h2]
    constructor
    · simp only [mercedesUnitFinThree, Matrix.cons_val_zero]
      linear_combination (3 / 2 * x 0) * hs23
    · simp only [mercedesUnitFinThree, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (Real.sqrt (2 / 3) ^ 2 * x 1 / 2) * hs3 + (3 / 2 * x 1) * hs23
  refine isTwoUniformDualPair_iff.mpr ⟨isOneUniformDualPair_iff.mpr ⟨hdual, 2 / 3, fun i ↦ ?_⟩,
    1 / 9, fun i j hij ↦ ?_⟩
  · simp only [mercedesBenzFinThree, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_mercedesUnit_diag]; nlinarith [hs23]
  · simp only [mercedesBenzFinThree, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_mercedesUnit_offDiag hij, inner_mercedesUnit_offDiag hij.symm]; nlinarith [hs23]

/-- Joint non-vacuity witness for pairwise `1`-erasure operator-norm optimality, `1`-erasure
spectral optimality, and `2`-erasure spectral optimality on `Fin 3 → EuclideanSpace ℝ (Fin 2)` with
`K = 1`, yielding `minPairSpectralError = 2 / 3` (`m = 1`) and `1` (`m = 2`). -/
theorem mercedesBenzFinThree_optimal_witness :
    let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 1
    IsOpNormOptimalPairOne ℝ K mercedesBenzFinThree mercedesBenzFinThree ∧
      SpectrallyOptimalPair ℝ (Fin 3) K 1 mercedesBenzFinThree mercedesBenzFinThree ∧
      SpectrallyOptimalPair ℝ (Fin 3) K 2 mercedesBenzFinThree mercedesBenzFinThree ∧
      minPairSpectralError ℝ (Fin 3) K 1 = 2 / 3 ∧
      minPairSpectralError ℝ (Fin 3) K 2 = 1 := by
  intro K
  have hK : 0 ≤ K :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have h2u : IsTwoUniformDualPair ℝ K mercedesBenzFinThree mercedesBenzFinThree :=
    isTwoUniformDualPair_mercedesBenzFinThree
  obtain ⟨h1u, _⟩ := isTwoUniformDualPair_iff.mp h2u
  obtain ⟨hpair, _⟩ := isOneUniformDualPair_iff.mp h1u
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) K.toLinearMap = 2 := by
    change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) LinearMap.id = 2
    rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
  have htr2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (K ∘L K).toLinearMap = 2 := by
    have hKK : K ∘L K = K := by ext x; simp [K]
    rw [hKK, htr]
  have hrank : finrank ℝ K.range ≤ Fintype.card (Fin 3) := hpair.1.finrank_range_le_card
  have hr1 : minPairSpectralError ℝ (Fin 3) K 1 = 2 / 3 := by
    rw [minPairSpectralError_one_eq_trace_div_card hK hrank, RCLike.re_to_real, htr,
      Fintype.card_fin]; norm_num
  have hthm312 := minPairSpectralError_two_eq_of_exists_isTwoUniformDualPair
    (by decide : 2 ≤ Fintype.card (Fin 3)) hK ⟨_, _, h2u⟩
  have hr2 : minPairSpectralError ℝ (Fin 3) K 2 = 1 := by
    rw [hthm312.1, twoErasurePairBound_eq_pos_branch hK hrank, htr, htr2, Fintype.card_fin]
    norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hop : IsOpNormOptimalPairOne ℝ K mercedesBenzFinThree mercedesBenzFinThree :=
    (isOpNormOptimalPairOne_iff_norm_mul_norm_eq hK).mpr ⟨hpair, fun i ↦ by
      rw [← sq, ← real_inner_self_eq_norm_sq, h1u.inner_eq_trace_div_card i, RCLike.re_to_real]⟩
  exact ⟨hop, (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr h1u,
    (hthm312.2 _ _).mpr h2u, hr1, hr2⟩

/-- Non-scalar positive operator witness (`K = diag(2, 1)` on `EuclideanSpace ℝ (Fin 2)`, `N = 3`):
`(uniformTwoOneFinThree, uniformTwoOneFinThree)` is `1`-erasure operator-norm and spectrally optimal
(`1`-uniform), yet is NOT `2`-uniform, separating `\mathcal{R}_1` from `2`-uniformity. -/
theorem uniformTwoOneFinThree_optimal_not_twoUniform :
    0 ≤ KFrame.diagTwoOneFinTwo ∧
      IsOpNormOptimalPairOne ℝ KFrame.diagTwoOneFinTwo
        KFrame.uniformTwoOneFinThree KFrame.uniformTwoOneFinThree ∧
      SpectrallyOptimalPair ℝ (Fin 3) KFrame.diagTwoOneFinTwo 1
        KFrame.uniformTwoOneFinThree KFrame.uniformTwoOneFinThree ∧
      ¬ IsTwoUniformDualPair ℝ KFrame.diagTwoOneFinTwo
        KFrame.uniformTwoOneFinThree KFrame.uniformTwoOneFinThree := by
  have hK : 0 ≤ KFrame.diagTwoOneFinTwo := by
    rw [← KFrame.frameOp_uniformTwoOneFinThree]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (FiniteFrame.isPositive_frameOp _)
  have hop : IsOpNormOptimalPairOne ℝ KFrame.diagTwoOneFinTwo
      KFrame.uniformTwoOneFinThree KFrame.uniformTwoOneFinThree :=
    (isOpNormOptimalPairOne_iff_norm_mul_norm_eq hK).mpr ⟨KFrame.isDualPair_uniformTwoOneFinThree,
      fun i ↦ by rw [← sq, (KFrame.norm_sq_uniformTwoOneFinThree i).2]⟩
  refine ⟨hK, hop,
    (spectrallyOptimalPair_one_iff_isOneUniformDualPair hK).mpr (hop.isOneUniformDualPair hK),
    fun h2 ↦ ?_⟩
  obtain ⟨_, c', hc'⟩ := isTwoUniformDualPair_iff.mp h2
  have h01 := hc' 0 1 (by decide)
  have h12 := hc' 1 2 (by decide)
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hu0 : KFrame.uniformTwoOneFinThree 0 = WithLp.toLp 2 ![1, 0] := rfl
  have hu1 : KFrame.uniformTwoOneFinThree 1 =
      WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := rfl
  have hu2 : KFrame.uniformTwoOneFinThree 2 =
      WithLp.toLp 2 ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := rfl
  rw [hu0, hu1] at h01
  rw [hu1, hu2] at h12
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h12
  nlinarith [hs2]

end Witnesses

end Papers.arxiv_2508_01964

end
