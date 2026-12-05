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
# Two-Erasure Fixed-Frame Spectral Optimality, Unitary Invariance, and Canonical Dual Examples

Closed-form two-erasure spectral error formulas for constant off-diagonal inner-product products,
fixed-frame two-erasure spectral optimality of `2`-uniform `K`-duals on real Hilbert spaces,
commuting unitary invariance of fixed-frame spectral optimality, and the concrete `4`-element
Parseval `K`-frame on `ℝ³` separating `1`-erasure operator-norm uniqueness from `1`-erasure
spectral non-uniqueness for Mondal, Han, and Mohapatra (`arXiv:2508.01964v1`).

## Main declarations

* Maximal diagonal index set and second diagonal value: `spectralMaxDiagIndices`,
  `secondSpectralDiag`, `secondSpectralDiag_eq_sup'`.
* Two-erasure spectral error for nonnegative off-diagonal product:
  `spectralError_two_eq_of_offDiag_eq_zero`, `spectralError_two_eq_of_offDiag_pos_card_eq_one`,
  `spectralError_two_eq_of_offDiag_pos_one_lt_card`, `spectralError_two_eq_of_offDiag_nonneg`,
  `spectralError_two_eq_of_offDiag_nonneg_real`.
* Two-erasure spectral error for negative off-diagonal product:
  `spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg`,
  `spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg_real`.
* Two-uniform `K`-duals on real Hilbert spaces: `spectrallyOptimalDual_one_of_isOneUniformDual`,
  `spectrallyOptimalDual_two_of_isTwoUniformDual`,
  `minDualSpectralError_two_eq_of_isTwoUniformDual`.
* Commuting unitary invariance: `minDualSpectralError_comp_unitary`,
  `spectrallyOptimalDual_comp_unitary_iff`, `spectrallyOptimalDual_one_comp_unitary_iff`,
  `spectrallyOptimalDual_two_comp_unitary_iff`.
* Concrete `(4, 3)` Parseval `K`-frame and witnesses: `ex416K`, `ex416Frame`, `ex416DualFamily`,
  `isParseval_ex416Frame`, `canonicalKDual_ex416Frame`, `isDual_ex416Frame_iff`,
  `isOpNormOptimalDualOne_ex416_iff`, `spectrallyOptimalDual_one_ex416_iff`,
  `exists_ne_canonical_spectrallyOptimalDual_one_ex416`.

## Source correspondence and formalization notes

Corresponds to `arxiv_new_Optimal_dual_k-frame_for_erasures___2_.tex`
(`arXiv:2508.01964v1`), Subsection 4.2 (ll. 953–1195):
* Proposition 4.18 (`thm3point2`, Equation (14) `equation4point15`, ll. 956–997): two-erasure
  spectral radius for `c ≥ 0` (proven without unused `K`-frame/`K`-dual hypotheses).
* Theorem 4.19 (`thm3point2*`, Equation (15) `eqn4point16`, ll. 1001–1045): two-erasure spectral
  radius for `c < 0` and `|Δ| > 1`.
* Theorem 4.20 (Equation (16) `equation4point16`, ll. 1051–1106): `2`-uniform `K`-duals on a real
  Hilbert space lie in `ℛ_2(F)`. In the proof at ll. 1068–1105, the source writes `tr(K)` in place
  of `tr(K^2)` in `c = (tr(K^2) - (tr K)^2 / N) / (N(N - 1))` and drops the `c ≥ 0` branch when
  `tr(K) < 0`; `minDualSpectralError_two_eq_of_isTwoUniformDual` records the sharp formula for all
  `K`.
* Remark 4.21 (`prop3point15`, ll. 1111–1113): commuting unitary invariance of `ℛ_m(F)`.
* Example 4.22 (ll. 1118–1195): `ex416DualFamily` repairs the third coordinate of the second dual
  vector from `+γ₁` to `-γ₁` so `G` ranges over all `K`-duals of `F` (see
  `Papers/arxiv_2508_01964/README.md`, `## Formalization Notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_01964

open scoped InnerProductSpace InnerProduct ComplexConjugate

/-! ### Maximal Diagonal Index Set and Second-Largest Diagonal Value -/

section DiagSets

/-- Index set `Δ` of coordinates where `⟪F i, G i⟫_𝕜` equals `(spectralError 𝕜 1 F G : 𝕜)`. -/
def spectralMaxDiagIndices (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (F G : ι → E) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ⟪F i, G i⟫_𝕜 = (spectralError 𝕜 1 F G : 𝕜)

/-- Definitional filter formula for `spectralMaxDiagIndices`. -/
theorem spectralMaxDiagIndices_def (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (F G : ι → E) :
    spectralMaxDiagIndices 𝕜 F G =
      @Finset.filter ι (fun i ↦ ⟪F i, G i⟫_𝕜 = (spectralError 𝕜 1 F G : 𝕜))
        (Classical.decPred _) Finset.univ := by
  ext i
  simp [spectralMaxDiagIndices]

@[simp, grind =]
theorem mem_spectralMaxDiagIndices_iff {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] {F G : ι → E} {i : ι} :
    i ∈ spectralMaxDiagIndices 𝕜 F G ↔ ⟪F i, G i⟫_𝕜 = (spectralError 𝕜 1 F G : 𝕜) := by
  simp [spectralMaxDiagIndices]

/-- Supremum of `re ⟪F i, G i⟫_𝕜` over indices outside `spectralMaxDiagIndices 𝕜 F G`. -/
def secondSpectralDiag (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] (F G : ι → E) : ℝ := by
  classical
  exact sSup ((fun i : ι ↦ RCLike.re ⟪F i, G i⟫_𝕜) ''
    ((Finset.univ \ spectralMaxDiagIndices 𝕜 F G : Finset ι) : Set ι))

/-- Definitional `sSup` formula for `secondSpectralDiag`. -/
theorem secondSpectralDiag_def (𝕜 : Type*) [RCLike 𝕜] {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] (F G : ι → E) :
    secondSpectralDiag 𝕜 F G = sSup ((fun i : ι ↦ RCLike.re ⟪F i, G i⟫_𝕜) ''
      ((Finset.univ \ spectralMaxDiagIndices 𝕜 F G : Finset ι) : Set ι)) := by
  dsimp only [secondSpectralDiag]
  congr 2
  ext i
  simp

/-- When the complement of `spectralMaxDiagIndices 𝕜 F G` is nonempty, `secondSpectralDiag` equals
the `Finset.sup'` over that complement. -/
theorem secondSpectralDiag_eq_sup' {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] {F G : ι → E}
    (hne : (Finset.univ \ spectralMaxDiagIndices 𝕜 F G).Nonempty) :
    secondSpectralDiag 𝕜 F G =
      (Finset.univ \ spectralMaxDiagIndices 𝕜 F G).sup' hne (fun i ↦ RCLike.re ⟪F i, G i⟫_𝕜) := by
  rw [secondSpectralDiag_def]
  exact (Finset.sup'_eq_csSup_image (Finset.univ \ spectralMaxDiagIndices 𝕜 F G) hne
    (fun i ↦ RCLike.re ⟪F i, G i⟫_𝕜)).symm

/-- Whenever `2 ≤ Fintype.card ι` and `(spectralMaxDiagIndices 𝕜 F G).card = 1`, the complement
`Finset.univ \ spectralMaxDiagIndices 𝕜 F G` is nonempty. -/
theorem sdiff_spectralMaxDiagIndices_nonempty {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] {F G : ι → E}
    (hN2 : 2 ≤ Fintype.card ι) (hcard : (spectralMaxDiagIndices 𝕜 F G).card = 1) :
    (Finset.univ \ spectralMaxDiagIndices 𝕜 F G).Nonempty := by
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hcard]
  omega

end DiagSets

/-! ### Two-Erasure Spectral Error for Nonnegative Off-Diagonal Product -/

section OffDiagFormulas

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

omit [Fintype ι] in
private lemma inner_diag_eq_ofReal_and_norm {F G : ι → E}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0) (i : ι) :
    ⟪F i, G i⟫_𝕜 = (RCLike.re ⟪F i, G i⟫_𝕜 : 𝕜) ∧
      ‖⟪G i, F i⟫_𝕜‖ = RCLike.re ⟪F i, G i⟫_𝕜 ∧
      RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 = (RCLike.re ⟪F i, G i⟫_𝕜 : ℂ) := by
  have heq : ⟪F i, G i⟫_𝕜 = (RCLike.re ⟪F i, G i⟫_𝕜 : 𝕜) :=
    RCLike.ext (RCLike.ofReal_re _).symm ((hdiag i).2.trans (RCLike.ofReal_im _).symm)
  refine ⟨heq, ?_, ?_⟩
  · conv_lhs => rw [← inner_conj_symm, RCLike.norm_conj, heq, RCLike.norm_ofReal]
    exact abs_of_nonneg (hdiag i).1
  · conv_lhs => rw [heq]
    apply Complex.ext <;> simp [RCLike.map_apply]

private lemma re_inner_le_spectralError_one {F G : ι → E}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0) (i : ι) :
    RCLike.re ⟪F i, G i⟫_𝕜 ≤ spectralError 𝕜 1 F G := by
  rw [← (inner_diag_eq_ofReal_and_norm hdiag i).2.1]
  exact le_spectralError_one F G i

/-- Under nonnegative real diagonal inner products on a nonempty index set,
`spectralMaxDiagIndices 𝕜 F G` is nonempty. -/
theorem spectralMaxDiagIndices_nonempty [Nonempty ι] {F G : ι → E}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0) :
    (spectralMaxDiagIndices 𝕜 F G).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ ‖⟪G i, F i⟫_𝕜‖)
  refine ⟨k, mem_spectralMaxDiagIndices_iff.mpr ?_⟩
  rw [(inner_diag_eq_ofReal_and_norm hdiag k).1, ← (inner_diag_eq_ofReal_and_norm hdiag k).2.1,
    spectralError_one_eq_sup', hk]

private lemma gelfandRadius_pair_of_diag_nonneg [DecidableEq ι] {F G : ι → E} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = (c : 𝕜))
    {i j : ι} (hij : i ≠ j) :
    let a := RCLike.re ⟪F i, G i⟫_𝕜
    let b := RCLike.re ⟪F j, G j⟫_𝕜
    gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i, j}) =
      if 0 ≤ (a - b) ^ 2 + 4 * c then
        (a + b + Real.sqrt ((a - b) ^ 2 + 4 * c)) / 2
      else
        Real.sqrt (a * b - c) := by
  intro a b
  have ha0 : 0 ≤ a := (hdiag i).1
  have hb0 : 0 ≤ b := (hdiag j).1
  have hre : ∀ z : 𝕜, (RCLike.map 𝕜 ℂ z).re = RCLike.re z := fun z ↦ by
    simp [RCLike.map_apply, RCLike.I_to_complex]
  have him : ∀ z : 𝕜, (RCLike.map 𝕜 ℂ z).im = RCLike.im z := fun z ↦ by
    simp [RCLike.map_apply, RCLike.I_to_complex]
  have hprod : RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜 = (c : ℂ) := by
    have hmul : ⟪F i, G j⟫_𝕜 * ⟪F j, G i⟫_𝕜 = (c : 𝕜) := (mul_comm _ _).trans (hoff i j hij)
    apply Complex.ext
    · rw [Complex.mul_re, hre, hre, him, him, ← RCLike.mul_re, hmul, RCLike.ofReal_re,
        Complex.ofReal_re]
    · rw [Complex.mul_im, hre, hre, him, him, ← RCLike.mul_im, hmul, RCLike.ofReal_im,
        Complex.ofReal_im]
  have hdisc : (RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 - RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜) ^ 2 +
      4 * RCLike.map 𝕜 ℂ ⟪F i, G j⟫_𝕜 * RCLike.map 𝕜 ℂ ⟪F j, G i⟫_𝕜 =
      (((a - b) ^ 2 + 4 * c : ℝ) : ℂ) := by
    rw [(inner_diag_eq_ofReal_and_norm hdiag i).2.2, (inner_diag_eq_ofReal_and_norm hdiag j).2.2,
      mul_assoc, hprod]
    push_cast; ring
  have hsum : RCLike.map 𝕜 ℂ ⟪F i, G i⟫_𝕜 + RCLike.map 𝕜 ℂ ⟪F j, G j⟫_𝕜 = ((a + b : ℝ) : ℂ) := by
    rw [(inner_diag_eq_ofReal_and_norm hdiag i).2.2, (inner_diag_eq_ofReal_and_norm hdiag j).2.2]
    push_cast; ring
  rw [ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair F G hij, hdisc, hsum, norm_div,
    norm_div, Complex.norm_ofNat, max_div_div_right (by norm_num : (0 : ℝ) ≤ 2),
    ContinuousLinearMap.max_norm_ofReal_add_sub_principalSqrt (add_nonneg ha0 hb0)]
  split_ifs with hnn
  · rw [ContinuousLinearMap.principalSqrt_ofReal_nonneg hnn, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (add_nonneg (add_nonneg ha0 hb0) (Real.sqrt_nonneg _))]
  · push Not at hnn
    rw [ContinuousLinearMap.principalSqrt_ofReal_neg hnn]
    have hnsq : (‖((a + b : ℝ) : ℂ) + Real.sqrt (-((a - b) ^ 2 + 4 * c)) * Complex.I‖ / 2) ^ 2 =
        a * b - c := by
      rw [div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I,
        Real.sq_sqrt (by linarith)]
      ring
    rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) (by norm_num)), hnsq]

private lemma gelfandRadius_pair_of_diag_nonneg_of_c_nonneg [DecidableEq ι] {F G : ι → E} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = (c : 𝕜)) (hc : 0 ≤ c)
    {i j : ι} (hij : i ≠ j) :
    gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i, j}) =
      (RCLike.re ⟪F i, G i⟫_𝕜 + RCLike.re ⟪F j, G j⟫_𝕜 +
        Real.sqrt ((RCLike.re ⟪F i, G i⟫_𝕜 - RCLike.re ⟪F j, G j⟫_𝕜) ^ 2 + 4 * c)) / 2 := by
  rw [gelfandRadius_pair_of_diag_nonneg hdiag hoff hij]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h

private lemma pairQuad_mono_left {c a₁ a₂ b : ℝ} (hc : 0 ≤ c) (ha : a₁ ≤ a₂) :
    (a₁ + b + Real.sqrt ((a₁ - b) ^ 2 + 4 * c)) / 2 ≤
      (a₂ + b + Real.sqrt ((a₂ - b) ^ 2 + 4 * c)) / 2 := by
  let u := a₁ - b
  let v := a₂ - b
  let S := Real.sqrt (v ^ 2 + 4 * c)
  have hvS : 0 ≤ v + S := by
    have habs : |v| ≤ S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [neg_le_abs v]
  have hS_sq : S ^ 2 = v ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
  have hrhs_nn : 0 ≤ v - u + S := add_nonneg (by dsimp [u, v]; linarith) (Real.sqrt_nonneg _)
  have hsq : u ^ 2 + 4 * c ≤ (v - u + S) ^ 2 := by
    have hdiff : (v - u + S) ^ 2 - (u ^ 2 + 4 * c) = 2 * (v - u) * (v + S) := by
      linear_combination hS_sq
    nlinarith [show 0 ≤ v - u by dsimp [u, v]; linarith]
  have hsqrt : Real.sqrt (u ^ 2 + 4 * c) ≤ v - u + S := by
    rw [← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq
  have h1 : a₁ + b = u + 2 * b := by dsimp [u]; ring
  have h2 : a₂ + b = v + 2 * b := by dsimp [v]; ring
  have h3 : a₁ - b = u := rfl
  have h4 : a₂ - b = v := rfl
  rw [h1, h2, h3, h4]
  linarith

private lemma pairQuad_symm (c a b : ℝ) :
    (a + b + Real.sqrt ((a - b) ^ 2 + 4 * c)) / 2 =
      (b + a + Real.sqrt ((b - a) ^ 2 + 4 * c)) / 2 := by
  rw [add_comm a b, show (a - b) ^ 2 = (b - a) ^ 2 by ring]

private lemma pairQuad_mono {c a₁ a₂ b₁ b₂ : ℝ} (hc : 0 ≤ c) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ + b₁ + Real.sqrt ((a₁ - b₁) ^ 2 + 4 * c)) / 2 ≤
      (a₂ + b₂ + Real.sqrt ((a₂ - b₂) ^ 2 + 4 * c)) / 2 :=
  (pairQuad_mono_left hc ha).trans
    ((pairQuad_symm c a₂ b₁).trans_le
      ((pairQuad_mono_left hc hb).trans_eq (pairQuad_symm c b₂ a₂)))

/-- When all diagonal inner products `⟪F i, G i⟫_𝕜` are real and nonnegative and all off-diagonal
cyclic products vanish, `spectralError 𝕜 2 F G = spectralError 𝕜 1 F G`. -/
theorem spectralError_two_eq_of_offDiag_eq_zero (hN2 : 2 ≤ Fintype.card ι) {F G : ι → E}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = 0) :
    spectralError 𝕜 2 F G = spectralError 𝕜 1 F G := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hoff0 : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = ((0 : ℝ) : 𝕜) := by
    simpa using hoff
  have hpair : ∀ {i j : ι}, i ≠ j →
      gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {i, j}) =
        max (RCLike.re ⟪F i, G i⟫_𝕜) (RCLike.re ⟪F j, G j⟫_𝕜) := fun {i j} hij ↦ by
    rw [gelfandRadius_pair_of_diag_nonneg_of_c_nonneg hdiag hoff0 le_rfl hij,
      mul_zero, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total (RCLike.re ⟪F i, G i⟫_𝕜) (RCLike.re ⟪F j, G j⟫_𝕜) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]; ring
  refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ ?_) ?_
  · rw [hpair hij]
    exact max_le (re_inner_le_spectralError_one hdiag i) (re_inner_le_spectralError_one hdiag j)
  · obtain ⟨k, hk⟩ := spectralMaxDiagIndices_nonempty hdiag
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
    have hdk : RCLike.re ⟪F k, G k⟫_𝕜 = spectralError 𝕜 1 F G := by
      simpa using congrArg RCLike.re (mem_spectralMaxDiagIndices_iff.mp hk)
    calc spectralError 𝕜 1 F G
        ≤ max (RCLike.re ⟪F k, G k⟫_𝕜) (RCLike.re ⟪F j, G j⟫_𝕜) := hdk ▸ le_max_left _ _
      _ = gelfandRadius (ContinuousLinearMap.erasureErrorOp 𝕜 F G {k, j}) := (hpair hj.symm).symm
      _ ≤ spectralError 𝕜 2 F G := le_spectralError_two F G hj.symm

/-- When all diagonal inner products `⟪F i, G i⟫_𝕜` are real and nonnegative, off-diagonal cyclic
products equal `c > 0`, and `(spectralMaxDiagIndices 𝕜 F G).card = 1`, `spectralError 𝕜 2 F G` is
given by the quadratic root involving `spectralError 𝕜 1 F G` and `secondSpectralDiag 𝕜 F G`. -/
theorem spectralError_two_eq_of_offDiag_pos_card_eq_one (hN2 : 2 ≤ Fintype.card ι) {F G : ι → E}
    {c : ℝ} (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = (c : 𝕜)) (hc : 0 < c)
    (hcard : (spectralMaxDiagIndices 𝕜 F G).card = 1) :
    spectralError 𝕜 2 F G =
      (spectralError 𝕜 1 F G + secondSpectralDiag 𝕜 F G +
        Real.sqrt ((spectralError 𝕜 1 F G - secondSpectralDiag 𝕜 F G) ^ 2 + 4 * c)) / 2 := by
  classical
  let r₁ := spectralError 𝕜 1 F G
  let d₂ := secondSpectralDiag 𝕜 F G
  have hne := sdiff_spectralMaxDiagIndices_nonempty hN2 hcard
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard
  have hk_mem : k ∈ spectralMaxDiagIndices 𝕜 F G := hk_eq ▸ Finset.mem_singleton_self k
  have hdk : RCLike.re ⟪F k, G k⟫_𝕜 = r₁ := by
    simpa [r₁] using congrArg RCLike.re (mem_spectralMaxDiagIndices_iff.mp hk_mem)
  have hd_le_d₂ : ∀ i : ι, i ≠ k → RCLike.re ⟪F i, G i⟫_𝕜 ≤ d₂ := fun i hik ↦ by
    have hi_sdiff : i ∈ Finset.univ \ spectralMaxDiagIndices 𝕜 F G := by
      rw [hk_eq, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨Finset.mem_univ i, hik⟩
    dsimp only [d₂]
    rw [secondSpectralDiag_eq_sup' hne]
    exact Finset.le_sup' (fun j : ι ↦ RCLike.re ⟪F j, G j⟫_𝕜) hi_sdiff
  refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ ?_) ?_
  · rw [gelfandRadius_pair_of_diag_nonneg_of_c_nonneg hdiag hoff hc.le hij]
    by_cases hik : i = k
    · subst hik
      rw [hdk]
      exact pairQuad_mono hc.le le_rfl (hd_le_d₂ j hij.symm)
    · exact (pairQuad_mono hc.le (hd_le_d₂ i hik)
        (re_inner_le_spectralError_one hdiag j)).trans_eq (pairQuad_symm c d₂ r₁)
  · obtain ⟨ℓ, hℓ_mem, hℓ_eq⟩ :=
      Finset.exists_mem_eq_sup' hne (fun i : ι ↦ RCLike.re ⟪F i, G i⟫_𝕜)
    have hdℓ : RCLike.re ⟪F ℓ, G ℓ⟫_𝕜 = d₂ := by
      rw [← hℓ_eq, ← secondSpectralDiag_eq_sup' hne]
    have hkℓ : k ≠ ℓ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hℓ_mem).2 hk_mem
    have hgr := gelfandRadius_pair_of_diag_nonneg_of_c_nonneg hdiag hoff hc.le hkℓ
    rw [hdk, hdℓ] at hgr
    exact hgr ▸ le_spectralError_two F G hkℓ

/-- When all diagonal inner products `⟪F i, G i⟫_𝕜` are real and nonnegative, off-diagonal cyclic
products equal `c > 0`, and `1 < (spectralMaxDiagIndices 𝕜 F G).card`,
`spectralError 𝕜 2 F G = spectralError 𝕜 1 F G + Real.sqrt c`. -/
theorem spectralError_two_eq_of_offDiag_pos_one_lt_card {F G : ι → E} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = (c : 𝕜)) (hc : 0 < c)
    (hcard : 1 < (spectralMaxDiagIndices 𝕜 F G).card) :
    spectralError 𝕜 2 F G = spectralError 𝕜 1 F G + Real.sqrt c := by
  classical
  have hN2 : 2 ≤ Fintype.card ι := by
    have := (spectralMaxDiagIndices 𝕜 F G).card_le_univ
    omega
  let r₁ := spectralError 𝕜 1 F G
  have htop : (r₁ + r₁ + Real.sqrt ((r₁ - r₁) ^ 2 + 4 * c)) / 2 = r₁ + Real.sqrt c := by
    have h4 : Real.sqrt ((r₁ - r₁) ^ 2 + 4 * c) = 2 * Real.sqrt c := by
      rw [sub_self, sq, zero_mul, zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h4]; ring
  refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ ?_) ?_
  · rw [gelfandRadius_pair_of_diag_nonneg_of_c_nonneg hdiag hoff hc.le hij]
    exact (pairQuad_mono hc.le (re_inner_le_spectralError_one hdiag i)
      (re_inner_le_spectralError_one hdiag j)).trans_eq htop
  · obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp hcard
    have hdk₁ : RCLike.re ⟪F k₁, G k₁⟫_𝕜 = r₁ := by
      simpa [r₁] using congrArg RCLike.re (mem_spectralMaxDiagIndices_iff.mp hk₁)
    have hdk₂ : RCLike.re ⟪F k₂, G k₂⟫_𝕜 = r₁ := by
      simpa [r₁] using congrArg RCLike.re (mem_spectralMaxDiagIndices_iff.mp hk₂)
    have hgr := gelfandRadius_pair_of_diag_nonneg_of_c_nonneg hdiag hoff hc.le hk12
    rw [hdk₁, hdk₂, htop] at hgr
    exact hgr ▸ le_spectralError_two F G hk12

/-- Complete three-branch formula for `spectralError 𝕜 2 F G` when all diagonal inner products
`⟪F i, G i⟫_𝕜` are real and nonnegative and all off-diagonal cyclic products equal `c ≥ 0`. -/
theorem spectralError_two_eq_of_offDiag_nonneg (hN2 : 2 ≤ Fintype.card ι) {F G : ι → E} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = (c : 𝕜)) (hc : 0 ≤ c) :
    spectralError 𝕜 2 F G =
      if 0 < c ∧ (spectralMaxDiagIndices 𝕜 F G).card = 1 then
        (spectralError 𝕜 1 F G + secondSpectralDiag 𝕜 F G +
          Real.sqrt ((spectralError 𝕜 1 F G - secondSpectralDiag 𝕜 F G) ^ 2 + 4 * c)) / 2
      else if 0 < c ∧ 1 < (spectralMaxDiagIndices 𝕜 F G).card then
        spectralError 𝕜 1 F G + Real.sqrt c
      else
        spectralError 𝕜 1 F G := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpos_card : 1 ≤ (spectralMaxDiagIndices 𝕜 F G).card :=
    Finset.card_pos.mpr (spectralMaxDiagIndices_nonempty hdiag)
  split_ifs with h1 h2
  · exact spectralError_two_eq_of_offDiag_pos_card_eq_one hN2 hdiag hoff h1.1 h1.2
  · exact spectralError_two_eq_of_offDiag_pos_one_lt_card hdiag hoff h2.1 h2.2
  · have hc0 : c = 0 := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · rfl
      · exfalso
        rcases eq_or_lt_of_le hpos_card with hcard1 | hcard2
        · exact h1 ⟨hc_pos, hcard1.symm⟩
        · exact h2 ⟨hc_pos, hcard2⟩
    subst hc0
    exact spectralError_two_eq_of_offDiag_eq_zero hN2 hdiag (by simpa using hoff)

/-- Real Hilbert space specialization of `spectralError_two_eq_of_offDiag_nonneg`. -/
theorem spectralError_two_eq_of_offDiag_nonneg_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hN2 : 2 ≤ Fintype.card ι) {F G : ι → H} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ ⟪G i, F i⟫_ℝ)
    (hoff : ∀ i j : ι, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = c) (hc : 0 ≤ c) :
    spectralError ℝ 2 F G =
      if 0 < c ∧ (spectralMaxDiagIndices ℝ F G).card = 1 then
        (spectralError ℝ 1 F G + secondSpectralDiag ℝ F G +
          Real.sqrt ((spectralError ℝ 1 F G - secondSpectralDiag ℝ F G) ^ 2 + 4 * c)) / 2
      else if 0 < c ∧ 1 < (spectralMaxDiagIndices ℝ F G).card then
        spectralError ℝ 1 F G + Real.sqrt c
      else
        spectralError ℝ 1 F G := by
  refine spectralError_two_eq_of_offDiag_nonneg hN2
    (fun i ↦ ⟨by rw [real_inner_comm]; exact hdiag i, RCLike.im_to_real⟩)
    (fun i j hij ↦ ?_) hc
  rw [real_inner_comm, mul_comm, real_inner_comm, mul_comm]
  exact hoff i j hij

/-! ### Two-Erasure Spectral Error for Negative Off-Diagonal Product -/

private lemma quad_root_le_of_neg {a b r₁ c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbr : b ≤ r₁)
    (hc : c < 0) :
    (a + b + Real.sqrt ((a - b) ^ 2 + 4 * c)) / 2 ≤ Real.sqrt (r₁ ^ 2 - c) := by
  have hr₁_nn : 0 ≤ r₁ := ha.trans (hab.trans hbr)
  have hsq : (a - b) ^ 2 + 4 * c ≤ (r₁ - a) ^ 2 := by
    have : (b - a) ^ 2 ≤ (r₁ - a) ^ 2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hab) (by linarith)).mpr (by linarith)
    nlinarith
  have hsqrt : Real.sqrt ((a - b) ^ 2 + 4 * c) ≤ r₁ - a := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ r₁ - a)]
    exact Real.sqrt_le_sqrt hsq
  have hle_r₁ : (a + b + Real.sqrt ((a - b) ^ 2 + 4 * c)) / 2 ≤ r₁ := by linarith
  exact hle_r₁.trans ((Real.sqrt_sq hr₁_nn).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))

/-- When all diagonal inner products `⟪F i, G i⟫_𝕜` are real and nonnegative, off-diagonal cyclic
products equal `c < 0`, and `1 < (spectralMaxDiagIndices 𝕜 F G).card`,
`spectralError 𝕜 2 F G = Real.sqrt (spectralError 𝕜 1 F G ^ 2 - c)`. -/
theorem spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg {F G : ι → E} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 ∧ RCLike.im ⟪F i, G i⟫_𝕜 = 0)
    (hoff : ∀ i j : ι, i ≠ j → ⟪F j, G i⟫_𝕜 * ⟪F i, G j⟫_𝕜 = (c : 𝕜)) (hc : c < 0)
    (hcard : 1 < (spectralMaxDiagIndices 𝕜 F G).card) :
    spectralError 𝕜 2 F G = Real.sqrt (spectralError 𝕜 1 F G ^ 2 - c) := by
  classical
  have hN2 : 2 ≤ Fintype.card ι := by
    have := (spectralMaxDiagIndices 𝕜 F G).card_le_univ
    omega
  let r₁ := spectralError 𝕜 1 F G
  refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ ?_) ?_
  · rw [gelfandRadius_pair_of_diag_nonneg hdiag hoff hij]
    have hai : 0 ≤ RCLike.re ⟪F i, G i⟫_𝕜 := (hdiag i).1
    have haj : 0 ≤ RCLike.re ⟪F j, G j⟫_𝕜 := (hdiag j).1
    have hli : RCLike.re ⟪F i, G i⟫_𝕜 ≤ r₁ := re_inner_le_spectralError_one hdiag i
    have hlj : RCLike.re ⟪F j, G j⟫_𝕜 ≤ r₁ := re_inner_le_spectralError_one hdiag j
    split_ifs with hdisc
    · rcases le_total (RCLike.re ⟪F i, G i⟫_𝕜) (RCLike.re ⟪F j, G j⟫_𝕜) with hij_le | hji_le
      · exact quad_root_le_of_neg hai hij_le hlj hc
      · rw [pairQuad_symm]
        exact quad_root_le_of_neg haj hji_le hli hc
    · refine Real.sqrt_le_sqrt ?_
      have hmul : RCLike.re ⟪F i, G i⟫_𝕜 * RCLike.re ⟪F j, G j⟫_𝕜 ≤ r₁ ^ 2 := by
        rw [sq]; exact mul_le_mul hli hlj haj (hai.trans hli)
      linarith
  · obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.mp hcard
    have hdk₁ : RCLike.re ⟪F k₁, G k₁⟫_𝕜 = r₁ := by
      simpa [r₁] using congrArg RCLike.re (mem_spectralMaxDiagIndices_iff.mp hk₁)
    have hdk₂ : RCLike.re ⟪F k₂, G k₂⟫_𝕜 = r₁ := by
      simpa [r₁] using congrArg RCLike.re (mem_spectralMaxDiagIndices_iff.mp hk₂)
    have hgr := gelfandRadius_pair_of_diag_nonneg hdiag hoff hk12
    have hneg : (if 0 ≤ (r₁ - r₁) ^ 2 + 4 * c then
        (r₁ + r₁ + Real.sqrt ((r₁ - r₁) ^ 2 + 4 * c)) / 2
      else Real.sqrt (r₁ * r₁ - c)) = Real.sqrt (r₁ ^ 2 - c) := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), ← sq]
    dsimp only at hgr
    rw [hdk₁, hdk₂, hneg] at hgr
    exact hgr ▸ le_spectralError_two F G hk12

/-- Real Hilbert space specialization of `spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg`. -/
theorem spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F G : ι → H} {c : ℝ}
    (hdiag : ∀ i : ι, 0 ≤ ⟪G i, F i⟫_ℝ)
    (hoff : ∀ i j : ι, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = c) (hc : c < 0)
    (hcard : 1 < (spectralMaxDiagIndices ℝ F G).card) :
    spectralError ℝ 2 F G = Real.sqrt (spectralError ℝ 1 F G ^ 2 - c) := by
  refine spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg
    (fun i ↦ ⟨by rw [real_inner_comm]; exact hdiag i, RCLike.im_to_real⟩)
    (fun i j hij ↦ ?_) hc hcard
  rw [real_inner_comm, mul_comm, real_inner_comm, mul_comm]
  exact hoff i j hij

end OffDiagFormulas

/-! ### `2`-Uniform `K`-Duals on Real Hilbert Spaces -/

section TwoUniformRealOptimality

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

omit [FiniteDimensional ℝ E] in
private lemma spectralError_eq_zero_of_card_lt {m : ℕ} (hm : Fintype.card ι < m) (F H : ι → E) :
    spectralError ℝ m F H = 0 := by
  have hemp : {r : ℝ | ∃ Λ : Finset ι, Λ.card = m ∧
      r = gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F H Λ)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro Λ hΛ _
    have := Λ.card_le_univ
    omega
  rw [spectralError_def, hemp, Real.sSup_empty]

private lemma abs_trace_div_card_le_spectralError_one [Nonempty ι] {K : E →L[ℝ] E} {F G' : ι → E}
    (hG' : KFrame.IsDual ℝ K F G') :
    |LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ)| ≤ spectralError ℝ 1 F G' := by
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos, mul_comm, ← hG'.sum_inner_eq_trace]
  calc |∑ i : ι, ⟪G' i, F i⟫_ℝ|
      ≤ ∑ i : ι, |⟪G' i, F i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, ‖⟪G' i, F i⟫_ℝ‖ := by simp only [Real.norm_eq_abs]
    _ ≤ ∑ _i : ι, spectralError ℝ 1 F G' := Finset.sum_le_sum fun i _ ↦ le_spectralError_one F G' i
    _ = (Fintype.card ι : ℝ) * spectralError ℝ 1 F G' := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma spectralError_one_eq_abs_trace_div_card [Nonempty ι] {K : E →L[ℝ] E} {F G : ι → E}
    (h1 : IsOneUniformDual ℝ K F G) :
    spectralError ℝ 1 F G = |LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ)| := by
  rw [spectralError_one_eq_sup']
  have hconst : (fun i : ι ↦ ‖⟪G i, F i⟫_ℝ‖) =
      fun _ ↦ |LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ)| :=
    funext fun i ↦ by rw [h1.inner_eq_trace_div_card i, Real.norm_eq_abs]
  rw [hconst, Finset.sup'_const]

/-- Every `1`-uniform `K`-dual of `F` on a finite-dimensional real Hilbert space is `1`-erasure
spectrally optimal. -/
theorem spectrallyOptimalDual_one_of_isOneUniformDual {K : E →L[ℝ] E} {F G : ι → E}
    (h1 : IsOneUniformDual ℝ K F G) : SpectrallyOptimalDual ℝ K F 1 G := by
  rw [spectrallyOptimalDual_succ_iff_le]
  simp only [spectrallyOptimalDual_zero_iff]
  refine ⟨(isOneUniformDual_iff.mp h1).1, fun G' hG' ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · have h0 : Fintype.card ι < 1 := by simp [Fintype.card_eq_zero]
    rw [spectralError_eq_zero_of_card_lt h0, spectralError_eq_zero_of_card_lt h0]
  · rw [spectralError_one_eq_abs_trace_div_card h1]
    exact abs_trace_div_card_le_spectralError_one hG'

private lemma isOneUniformDual_of_spectrallyOptimalDual_one [Nonempty ι] {K : E →L[ℝ] E}
    {F G G' : ι → E} (h1 : IsOneUniformDual ℝ K F G) (hopt' : SpectrallyOptimalDual ℝ K F 1 G') :
    IsOneUniformDual ℝ K F G' := by
  let τ := LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ)
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨hG'0, herr⟩ := spectrallyOptimalDual_succ_iff.mp hopt'
  have hdual' : KFrame.IsDual ℝ K F G' := spectrallyOptimalDual_zero_iff.mp hG'0
  have hoptG := spectrallyOptimalDual_one_of_isOneUniformDual h1
  have herr_eq : spectralError ℝ 1 F G' = |τ| := by
    rw [herr, ← (spectrallyOptimalDual_succ_iff.mp hoptG).2,
      spectralError_one_eq_abs_trace_div_card h1]
  have habs_le : ∀ i : ι, |⟪G' i, F i⟫_ℝ| ≤ |τ| := fun i ↦ by
    rw [← Real.norm_eq_abs, ← herr_eq]
    exact le_spectralError_one F G' i
  have hsum : ∑ i : ι, ⟪G' i, F i⟫_ℝ = (Fintype.card ι : ℝ) * τ := by
    rw [hdual'.sum_inner_eq_trace]; dsimp [τ]; field_simp [hNne]
  refine isOneUniformDual_iff.mpr ⟨hdual', τ, fun i ↦ ?_⟩
  rcases le_or_gt 0 τ with hτ | hτ
  · have hle : ∀ j : ι, ⟪G' j, F j⟫_ℝ ≤ τ := fun j ↦
      (le_abs_self _).trans ((habs_le j).trans_eq (abs_of_nonneg hτ))
    have hdiff : ∑ j : ι, (τ - ⟪G' j, F j⟫_ℝ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle j)).mp
      hdiff i (Finset.mem_univ i)]
  · have hge : ∀ j : ι, τ ≤ ⟪G' j, F j⟫_ℝ := fun j ↦ by
      have := (neg_le_abs _).trans ((habs_le j).trans_eq (abs_of_neg hτ))
      linarith
    have hdiff : ∑ j : ι, (⟪G' j, F j⟫_ℝ - τ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hge j)).mp
      hdiff i (Finset.mem_univ i)]

omit [FiniteDimensional ℝ E] in
private lemma gelfandRadius_pair_real_of_diag_const [DecidableEq ι] {F G' : ι → E} {τ : ℝ}
    (hdiag : ∀ k : ι, ⟪G' k, F k⟫_ℝ = τ) {i j : ι} (hij : i ≠ j) :
    let p := ⟪F i, G' j⟫_ℝ * ⟪F j, G' i⟫_ℝ
    gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F G' {i, j}) =
      if 0 ≤ p then |τ| + Real.sqrt p else Real.sqrt (τ ^ 2 - p) := by
  intro p
  have hmap_diag : ∀ k : ι, RCLike.map ℝ ℂ ⟪F k, G' k⟫_ℝ = (τ : ℂ) := fun k ↦ by
    rw [real_inner_comm, hdiag k]; apply Complex.ext <;> simp
  have hmap_prod : RCLike.map ℝ ℂ ⟪F i, G' j⟫_ℝ * RCLike.map ℝ ℂ ⟪F j, G' i⟫_ℝ = (p : ℂ) := by
    dsimp [p]; apply Complex.ext <;> simp
  let w : ℂ := 2 * ContinuousLinearMap.principalSqrt (p : ℂ)
  have hw : w ^ 2 =
      (RCLike.map ℝ ℂ ⟪F i, G' i⟫_ℝ - RCLike.map ℝ ℂ ⟪F j, G' j⟫_ℝ) ^ 2 +
        4 * RCLike.map ℝ ℂ ⟪F i, G' j⟫_ℝ * RCLike.map ℝ ℂ ⟪F j, G' i⟫_ℝ := by
    rw [hmap_diag i, hmap_diag j, mul_assoc, hmap_prod]
    calc w ^ 2 = 4 * ContinuousLinearMap.principalSqrt (p : ℂ) ^ 2 := by dsimp [w]; ring
      _ = 4 * (p : ℂ) := by rw [ContinuousLinearMap.principalSqrt_sq]
      _ = ((τ : ℂ) - (τ : ℂ)) ^ 2 + 4 * (p : ℂ) := by ring
  rw [ContinuousLinearMap.gelfandRadius_erasureErrorOp_pair_of_sq F G' hij hw,
    hmap_diag i, hmap_diag j]
  have hplus :
      ((τ : ℂ) + (τ : ℂ) + w) / 2 = (τ : ℂ) + ContinuousLinearMap.principalSqrt (p : ℂ) := by
    dsimp [w]; ring
  have hminus :
      ((τ : ℂ) + (τ : ℂ) - w) / 2 = (τ : ℂ) - ContinuousLinearMap.principalSqrt (p : ℂ) := by
    dsimp [w]; ring
  rw [hplus, hminus]
  split_ifs with hp
  · rw [ContinuousLinearMap.principalSqrt_ofReal_nonneg hp, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
    rcases le_or_gt 0 τ with hτ | hτ
    · rw [abs_of_nonneg hτ, abs_of_nonneg (add_nonneg hτ hs), max_eq_left]
      exact (abs_sub (τ : ℝ) (Real.sqrt p)).trans_eq (by rw [abs_of_nonneg hτ, abs_of_nonneg hs])
    · rw [abs_of_neg hτ, abs_of_neg (by linarith : τ - Real.sqrt p < 0), max_eq_right, neg_sub]
      · ring
      · exact (abs_add_le τ (Real.sqrt p)).trans_eq
          (by rw [abs_of_neg hτ, abs_of_nonneg hs]; ring)
  · push Not at hp
    rw [ContinuousLinearMap.principalSqrt_ofReal_neg hp]
    have h1 : ‖(τ : ℂ) + Real.sqrt (-p) * Complex.I‖ = Real.sqrt (τ ^ 2 - p) := by
      have hsq : ‖(τ : ℂ) + Real.sqrt (-p) * Complex.I‖ ^ 2 = τ ^ 2 - p := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Real.sq_sqrt (by linarith)]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    have h2 : ‖(τ : ℂ) - Real.sqrt (-p) * Complex.I‖ = Real.sqrt (τ ^ 2 - p) := by
      have hrew : (τ : ℂ) - Real.sqrt (-p) * Complex.I =
          (τ : ℂ) + (-Real.sqrt (-p) : ℝ) * Complex.I := by push_cast; ring
      have hsq : ‖(τ : ℂ) - Real.sqrt (-p) * Complex.I‖ ^ 2 = τ ^ 2 - p := by
        rw [hrew, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, neg_sq,
          Real.sq_sqrt (by linarith)]
        ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [h1, h2, max_self]

private lemma spectralError_two_eq_and_le_of_isTwoUniformDual (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} {F G : ι → E} (h : IsTwoUniformDual ℝ K F G) :
    let τ := LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ)
    let c := (LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ)) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
    spectralError ℝ 2 F G = (if 0 ≤ c then |τ| + Real.sqrt c else Real.sqrt (τ ^ 2 - c)) ∧
      ∀ G' : ι → E, SpectrallyOptimalDual ℝ K F 1 G' →
        spectralError ℝ 2 F G ≤ spectralError ℝ 2 F G' := by
  classical
  intro τ c
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show Fintype.card ι ≠ 1 by omega))
  have herrG : spectralError ℝ 2 F G =
      if 0 ≤ c then |τ| + Real.sqrt c else Real.sqrt (τ ^ 2 - c) := by
    have hpairG : ∀ {i j : ι}, i ≠ j →
        gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F G {i, j}) =
          if 0 ≤ c then |τ| + Real.sqrt c else Real.sqrt (τ ^ 2 - c) := fun {i j} hij ↦ by
      rw [gelfandRadius_pair_real_of_diag_const
        (isTwoUniformDual_iff.mp h).1.inner_eq_trace_div_card hij]
      have hoff := h.offDiag_inner_mul_inner_eq hN2 hij
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hoff
      have hp : ⟪F i, G j⟫_ℝ * ⟪F j, G i⟫_ℝ = c := by
        rw [real_inner_comm, mul_comm, real_inner_comm, mul_comm]
        exact hoff
      rw [hp]
    refine le_antisymm ((spectralError_two_le_iff hN2).mpr fun i j hij ↦ (hpairG hij).le) ?_
    obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    exact (hpairG hij₀).symm.trans_le (le_spectralError_two F G hij₀)
  refine ⟨herrG, fun G' hopt' ↦ ?_⟩
  have h1' : IsOneUniformDual ℝ K F G' :=
    isOneUniformDual_of_spectrallyOptimalDual_one (isTwoUniformDual_iff.mp h).1 hopt'
  have hsum_eq : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪F i, G' j⟫_ℝ * ⟪F j, G' i⟫_ℝ) =
      ∑ _i : ι, ∑ _j ∈ Finset.univ.erase _i, c := by
    have hcard_erase : ∀ i : ι, ((Finset.univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 :=
      fun i ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub (by omega), Nat.cast_one]
    have hrhs : (∑ i : ι, ∑ _j ∈ Finset.univ.erase i, c) =
        LinearMap.trace ℝ E (K ∘L K).toLinearMap -
          (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_erase, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      dsimp [c]; field_simp [hN0, hN1]
    rw [hrhs, ← h1'.sum_offDiag_inner_mul_inner_eq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm (G' j) (F i), real_inner_comm (G' i) (F j), mul_comm]
  rw [herrG]
  split_ifs with hc
  · have hex : ∃ i₀ j₀ : ι, i₀ ≠ j₀ ∧ c ≤ ⟪F i₀, G' j₀⟫_ℝ * ⟪F j₀, G' i₀⟫_ℝ := by
      by_contra! hlt
      have hlt_sum : (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪F i, G' j⟫_ℝ * ⟪F j, G' i⟫_ℝ) <
          ∑ i : ι, ∑ _j ∈ Finset.univ.erase i, c := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        have hne_er : (Finset.univ.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
          omega
        exact Finset.sum_lt_sum_of_nonempty hne_er fun j hj ↦
          hlt i j (Finset.ne_of_mem_erase hj).symm
      exact hlt_sum.ne hsum_eq
    obtain ⟨i₀, j₀, hij₀, hle₀⟩ := hex
    calc |τ| + Real.sqrt c
        ≤ |τ| + Real.sqrt (⟪F i₀, G' j₀⟫_ℝ * ⟪F j₀, G' i₀⟫_ℝ) := by gcongr
      _ = gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F G' {i₀, j₀}) := by
            rw [gelfandRadius_pair_real_of_diag_const h1'.inner_eq_trace_div_card hij₀,
              ite_eq_left (hc.trans hle₀)]
      _ ≤ spectralError ℝ 2 F G' := le_spectralError_two F G' hij₀
  · push Not at hc
    have hex : ∃ i₁ j₁ : ι, i₁ ≠ j₁ ∧ ⟪F i₁, G' j₁⟫_ℝ * ⟪F j₁, G' i₁⟫_ℝ ≤ c := by
      by_contra! hgt
      have hgt_sum : (∑ i : ι, ∑ _j ∈ Finset.univ.erase i, c) <
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ⟪F i, G' j⟫_ℝ * ⟪F j, G' i⟫_ℝ := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
        have hne_er : (Finset.univ.erase i).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
          omega
        exact Finset.sum_lt_sum_of_nonempty hne_er fun j hj ↦
          hgt i j (Finset.ne_of_mem_erase hj).symm
      exact hgt_sum.ne hsum_eq.symm
    obtain ⟨i₁, j₁, hij₁, hle₁⟩ := hex
    calc Real.sqrt (τ ^ 2 - c)
        ≤ Real.sqrt (τ ^ 2 - ⟪F i₁, G' j₁⟫_ℝ * ⟪F j₁, G' i₁⟫_ℝ) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = gelfandRadius (ContinuousLinearMap.erasureErrorOp ℝ F G' {i₁, j₁}) := by
            rw [gelfandRadius_pair_real_of_diag_const h1'.inner_eq_trace_div_card hij₁,
              ite_eq_right (not_le.mpr (hle₁.trans_lt hc))]
      _ ≤ spectralError ℝ 2 F G' := le_spectralError_two F G' hij₁

/-- Every `2`-uniform `K`-dual of `F` on a finite-dimensional real Hilbert space is `2`-erasure
spectrally optimal. -/
theorem spectrallyOptimalDual_two_of_isTwoUniformDual {K : E →L[ℝ] E} {F G : ι → E}
    (h : IsTwoUniformDual ℝ K F G) : SpectrallyOptimalDual ℝ K F 2 G := by
  rw [spectrallyOptimalDual_succ_iff_le]
  refine ⟨spectrallyOptimalDual_one_of_isOneUniformDual (isTwoUniformDual_iff.mp h).1,
    fun G' hG' ↦ ?_⟩
  by_cases hN2 : 2 ≤ Fintype.card ι
  · exact (spectralError_two_eq_and_le_of_isTwoUniformDual hN2 h).2 G' hG'
  · have hlt : Fintype.card ι < 2 := by omega
    rw [spectralError_eq_zero_of_card_lt hlt, spectralError_eq_zero_of_card_lt hlt]

/-- Explicit formulas for `minDualSpectralError ℝ K F 1`, `minDualSpectralError ℝ K F 2`, and
`spectralError ℝ 2 F G` whenever `G` is a `2`-uniform `K`-dual of `F` on a finite-dimensional real
Hilbert space and `2 ≤ Fintype.card ι`. -/
theorem minDualSpectralError_two_eq_of_isTwoUniformDual (hN2 : 2 ≤ Fintype.card ι)
    {K : E →L[ℝ] E} {F G : ι → E} (h : IsTwoUniformDual ℝ K F G) :
    let τ := LinearMap.trace ℝ E K.toLinearMap / (Fintype.card ι : ℝ)
    let c := (LinearMap.trace ℝ E (K ∘L K).toLinearMap -
        (LinearMap.trace ℝ E K.toLinearMap) ^ 2 / (Fintype.card ι : ℝ)) /
      ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))
    minDualSpectralError ℝ K F 1 = |τ| ∧
      minDualSpectralError ℝ K F 2 = spectralError ℝ 2 F G ∧
      spectralError ℝ 2 F G = if 0 ≤ c then |τ| + Real.sqrt c else Real.sqrt (τ ^ 2 - c) := by
  intro τ c
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hopt2 := spectrallyOptimalDual_two_of_isTwoUniformDual h
  obtain ⟨hopt1, herr2⟩ := spectrallyOptimalDual_succ_iff.mp hopt2
  have herr1 := (spectrallyOptimalDual_succ_iff.mp hopt1).2
  rw [spectralError_one_eq_abs_trace_div_card (isTwoUniformDual_iff.mp h).1] at herr1
  exact ⟨herr1.symm, herr2.symm, (spectralError_two_eq_and_le_of_isTwoUniformDual hN2 h).1⟩

end TwoUniformRealOptimality

/-! ### Commuting Unitary Invariance -/

section UnitaryInvariance

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Fintype ι]

private lemma minDualSpectralError_and_spectrallyOptimalDual_comp_unitary (m : ℕ) :
    (∀ (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}, Commute (U : E →L[𝕜] E) K → ∀ F : ι → E,
      minDualSpectralError 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) m =
        minDualSpectralError 𝕜 K F m) ∧
    (∀ (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}, Commute (U : E →L[𝕜] E) K → ∀ F G : ι → E,
      SpectrallyOptimalDual 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) m
        (fun k ↦ (U : E →L[𝕜] E) (G k)) ↔ SpectrallyOptimalDual 𝕜 K F m G) := by
  induction m with
  | zero =>
    refine ⟨fun _ _ _ _ ↦ by rw [minDualSpectralError_zero, minDualSpectralError_zero],
      fun U _ hcomm F G ↦ ?_⟩
    simp only [spectrallyOptimalDual_zero_iff, KFrame.isDual_comp_unitary_iff U hcomm]
  | succ m ih =>
    have hmin : ∀ (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}, Commute (U : E →L[𝕜] E) K →
        ∀ F : ι → E,
          minDualSpectralError 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) (m + 1) =
            minDualSpectralError 𝕜 K F (m + 1) := fun U {K} hcomm F ↦ by
      rw [minDualSpectralError_succ_def, minDualSpectralError_succ_def]
      congr 1; ext r
      refine ⟨fun ⟨G', hG', hr⟩ ↦ ?_, fun ⟨G, hG, hr⟩ ↦ ?_⟩
      · let G₀ : ι → E := fun k ↦ star (U : E →L[𝕜] E) (G' k)
        have hUG₀ : (fun k ↦ (U : E →L[𝕜] E) (G₀ k)) = G' := funext fun k ↦ by
          simpa only [G₀, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, one_apply_eq_self]
            using DFunLike.congr_fun (Unitary.mul_star_self_of_mem U.property) (G' k)
        rw [← hUG₀] at hG' hr
        exact ⟨G₀, (ih.2 U hcomm F G₀).mp hG', by rwa [spectralError_map_unitary] at hr⟩
      · exact ⟨fun k ↦ (U : E →L[𝕜] E) (G k), (ih.2 U hcomm F G).mpr hG,
          by rwa [spectralError_map_unitary]⟩
    refine ⟨hmin, fun U {K} hcomm F G ↦ ?_⟩
    rw [spectrallyOptimalDual_succ_iff, spectrallyOptimalDual_succ_iff, ih.2 U hcomm F G,
      spectralError_map_unitary, hmin U hcomm F]

/-- Any unitary operator `U` commuting with `K` preserves `minDualSpectralError 𝕜 K F m`. -/
theorem minDualSpectralError_comp_unitary (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F : ι → E) (m : ℕ) :
    minDualSpectralError 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) m = minDualSpectralError 𝕜 K F m :=
  (minDualSpectralError_and_spectrallyOptimalDual_comp_unitary m).1 U hcomm F

/-- Any unitary operator `U` commuting with `K` preserves `m`-erasure fixed-frame spectral
optimality for every `m : ℕ`. -/
theorem spectrallyOptimalDual_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) (m : ℕ) :
    SpectrallyOptimalDual 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) m
      (fun k ↦ (U : E →L[𝕜] E) (G k)) ↔ SpectrallyOptimalDual 𝕜 K F m G :=
  (minDualSpectralError_and_spectrallyOptimalDual_comp_unitary m).2 U hcomm F G

/-- Commuting unitary invariance of `1`-erasure fixed-frame spectral optimality. -/
theorem spectrallyOptimalDual_one_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    SpectrallyOptimalDual 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) 1
      (fun k ↦ (U : E →L[𝕜] E) (G k)) ↔ SpectrallyOptimalDual 𝕜 K F 1 G :=
  spectrallyOptimalDual_comp_unitary_iff U hcomm F G 1

/-- Commuting unitary invariance of `2`-erasure fixed-frame spectral optimality. -/
theorem spectrallyOptimalDual_two_comp_unitary_iff (U : unitary (E →L[𝕜] E)) {K : E →L[𝕜] E}
    (hcomm : Commute (U : E →L[𝕜] E) K) (F G : ι → E) :
    SpectrallyOptimalDual 𝕜 K (fun k ↦ (U : E →L[𝕜] E) (F k)) 2
      (fun k ↦ (U : E →L[𝕜] E) (G k)) ↔ SpectrallyOptimalDual 𝕜 K F 2 G :=
  spectrallyOptimalDual_comp_unitary_iff U hcomm F G 2

end UnitaryInvariance

/-! ### Parseval `(4, 3)` `K`-Frame Example and Non-Vacuity Witnesses -/

section ExampleAndWitnesses

/-- Diagonal positive operator `diag(2, 1, 1)` on `EuclideanSpace ℝ (Fin 3)`. -/
def ex416K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0, x 1, x 2]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp; ring }

@[simp]
theorem ex416K_apply (x : EuclideanSpace ℝ (Fin 3)) :
    ex416K x = WithLp.toLp 2 ![2 * x 0, x 1, x 2] := by rfl

/-- Four-element Parseval `ex416K`-frame on `EuclideanSpace ℝ (Fin 3)`. -/
def ex416Frame : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
  | 1 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
  | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

/-- Coordinate formula for `ex416Frame`. -/
theorem ex416Frame_def (i : Fin 4) :
    ex416Frame i = match i with
      | 0 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
      | 1 => WithLp.toLp 2 ![Real.sqrt 2, 0, 0]
      | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
      | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  fin_cases i <;> rfl

/-- Three-parameter affine family of all `ex416K`-duals of `ex416Frame`. -/
def ex416DualFamily (α₁ β₁ γ₁ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ + α₁, β₁, γ₁]
  | 1 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ - α₁, -β₁, -γ₁]
  | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
  | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]

/-- Coordinate formula for `ex416DualFamily`. -/
theorem ex416DualFamily_def (α₁ β₁ γ₁ : ℝ) (i : Fin 4) :
    ex416DualFamily α₁ β₁ γ₁ i = match i with
      | 0 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ + α₁, β₁, γ₁]
      | 1 => WithLp.toLp 2 ![(Real.sqrt 2)⁻¹ - α₁, -β₁, -γ₁]
      | 2 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹]
      | 3 => WithLp.toLp 2 ![0, (Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹] := by
  fin_cases i <;> rfl

private lemma euclidean_fin_three_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma norm_sq_finThree (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma isSelfAdjoint_ex416K : IsSelfAdjoint ex416K := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ex416K_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The diagonal operator `ex416K` is positive semidefinite (`0 ≤ ex416K`). -/
theorem ex416K_nonneg : 0 ≤ ex416K := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨isSelfAdjoint_ex416K.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  simp only [ex416K_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact add_nonneg
    (add_nonneg (by rw [show x 0 * (2 * x 0) = 2 * x 0 ^ 2 by ring]; positivity)
      (mul_self_nonneg _))
    (mul_self_nonneg _)

/-- The family `ex416Frame` is a Parseval `ex416K`-frame on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isParseval_ex416Frame : KFrame.IsParseval ℝ ex416K ex416Frame := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, hs2]
  intro x
  rw [Fin.sum_univ_four, isSelfAdjoint_ex416K.adjoint_eq, norm_sq_finThree]
  simp only [ex416Frame, ex416K_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  linear_combination 2 * x 0 ^ 2 * hs2 + 2 * (x 1 ^ 2 + x 2 ^ 2) * hinv2

/-- The canonical `ex416K`-dual of `ex416Frame` equals `ex416DualFamily 0 0 0`. -/
theorem canonicalKDual_ex416Frame :
    canonicalKDual ℝ ex416K ex416Frame = ex416DualFamily 0 0 0 := by
  have hmul : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    apply mul_right_cancel₀ hne
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, Real.mul_self_sqrt (by norm_num)]
  funext i
  have hinj : Function.Injective ex416K := fun x y hxy ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hxy
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hxy
    simp only [ex416K_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    exact euclidean_fin_three_ext (by linarith) h1 h2
  apply hinj
  rw [apply_canonicalKDual_of_isParseval isParseval_ex416Frame i]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [ex416DualFamily, ex416Frame, hmul]

/-- Complete characterization of all `ex416K`-duals of `ex416Frame`. -/
theorem isDual_ex416Frame_iff {G : Fin 4 → EuclideanSpace ℝ (Fin 3)} :
    KFrame.IsDual ℝ ex416K ex416Frame G ↔ ∃ α₁ β₁ γ₁ : ℝ, G = ex416DualFamily α₁ β₁ γ₁ := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hs2_ne
  have hinv_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [KFrame.isDual_adjoint_iff, isSelfAdjoint_ex416K.adjoint_eq]
  refine ⟨fun hG ↦ ?_, fun ⟨α₁, β₁, γ₁, hG⟩ ↦ ?_⟩
  · refine ⟨G 0 0 - (Real.sqrt 2)⁻¹, G 0 1, G 0 2, funext (forall_fin_four ?_ ?_ ?_ ?_)⟩
    · refine euclidean_fin_three_ext ?_ ?_ ?_ <;> simp [ex416DualFamily]
    · have he₀' : Real.sqrt 2 • G 0 + Real.sqrt 2 • G 1 = WithLp.toLp 2 ![2, 0, 0] := by
        have he₀ := hG (WithLp.toLp 2 ![1, 0, 0])
        rw [Fin.sum_univ_four] at he₀
        simpa [ex416Frame, ex416K_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three] using he₀
      have hk0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) he₀'
      have hk1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) he₀'
      have hk2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) he₀'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hk0 hk1 hk2
      refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
        simp only [ex416DualFamily, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · have hsum0 : Real.sqrt 2 * (G 0 0 + G 1 0) = 2 * Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by
          linarith [hs2]
        have h01 : G 0 0 + G 1 0 = 2 * (Real.sqrt 2)⁻¹ :=
          mul_left_cancel₀ hs2_ne (by linarith)
        linarith
      · have : Real.sqrt 2 * (G 0 1 + G 1 1) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hs2_ne]
      · have : Real.sqrt 2 * (G 0 2 + G 1 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hs2_ne]
    · have he₂ := hG (ex416Frame 2)
      rw [Fin.sum_univ_four] at he₂
      have hi02 : ⟪ex416Frame 0, ex416Frame 2⟫_ℝ = 0 := by
        rw [ex416Frame_def, ex416Frame_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hi12 : ⟪ex416Frame 1, ex416Frame 2⟫_ℝ = 0 := hi02
      have hi22 : ⟪ex416Frame 2, ex416Frame 2⟫_ℝ = 1 := by
        rw [ex416Frame_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination 2 * hinv_mul
      have hi32 : ⟪ex416Frame 3, ex416Frame 2⟫_ℝ = 0 := by
        rw [ex416Frame_def, ex416Frame_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [hi02, hi12, hi22, hi32] at he₂
      simp only [zero_smul, one_smul, zero_add, add_zero] at he₂
      rw [he₂]
      refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
        simp [ex416K_apply, ex416Frame, ex416DualFamily]
    · have he₃ := hG (ex416Frame 3)
      rw [Fin.sum_univ_four] at he₃
      have hi03 : ⟪ex416Frame 0, ex416Frame 3⟫_ℝ = 0 := by
        rw [ex416Frame_def, ex416Frame_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hi13 : ⟪ex416Frame 1, ex416Frame 3⟫_ℝ = 0 := hi03
      have hi23 : ⟪ex416Frame 2, ex416Frame 3⟫_ℝ = 0 := by
        rw [ex416Frame_def, ex416Frame_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_three]
        simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hi33 : ⟪ex416Frame 3, ex416Frame 3⟫_ℝ = 1 := by
        rw [ex416Frame_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination 2 * hinv_mul
      rw [hi03, hi13, hi23, hi33] at he₃
      simp only [zero_smul, one_smul, zero_add] at he₃
      rw [he₃]
      refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
        simp [ex416K_apply, ex416Frame, ex416DualFamily]
  · subst hG
    intro x
    rw [Fin.sum_univ_four]
    refine euclidean_fin_three_ext ?_ ?_ ?_ <;>
      simp only [ex416Frame, ex416DualFamily, ex416K_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination 2 * x 0 * hs2
    · linear_combination 2 * x 1 * hinv_mul
    · linear_combination 2 * x 2 * hinv_mul

private lemma norm_ex416Frame_mul_canonical (i : Fin 4) :
    ‖ex416Frame i‖ * ‖canonicalKDual ℝ ex416K ex416Frame i‖ = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, hs2]
  rw [canonicalKDual_ex416Frame]
  have hsq : (‖ex416Frame i‖ * ‖ex416DualFamily 0 0 0 i‖) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, norm_sq_finThree, norm_sq_finThree]
    fin_cases i <;>
      simp only [ex416Frame, ex416DualFamily, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, add_zero, neg_zero, hs2, hinv2] <;>
      norm_num
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).mp hsq

private lemma trace_ex416K :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ex416K.toLinearMap = 4 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [LinearMap.trace_eq_sum_inner ex416K.toLinearMap b, Fin.sum_univ_three]
  have hb0 : (b 0 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![1, 0, 0] := by
    ext k; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : (b 1 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 1, 0] := by
    ext k; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb2 : (b 2 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] := by
    ext k; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [hb0, hb1, hb2]
  simp only [ContinuousLinearMap.coe_coe, ex416K_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma one_le_spectralError_one_of_isDual_ex416K {F' G' : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (h : KFrame.IsDual ℝ ex416K F' G') : 1 ≤ spectralError ℝ 1 F' G' := by
  have htr := h.sum_inner_eq_trace
  rw [trace_ex416K] at htr
  have hsum : (4 : ℝ) ≤ 4 * spectralError ℝ 1 F' G' := by
    calc (4 : ℝ) = ∑ i : Fin 4, ⟪G' i, F' i⟫_ℝ := htr.symm
      _ ≤ ∑ i : Fin 4, ‖⟪G' i, F' i⟫_ℝ‖ :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
      _ ≤ ∑ _i : Fin 4, spectralError ℝ 1 F' G' :=
            Finset.sum_le_sum fun i _ ↦ le_spectralError_one F' G' i
      _ = 4 * spectralError ℝ 1 F' G' := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  linarith

/-- The `1`-erasure operator-norm error of `(ex416Frame, canonicalKDual ℝ ex416K ex416Frame)` is
`1`. -/
theorem opNormErrorOne_ex416_canonical :
    opNormErrorOne ℝ ex416Frame (canonicalKDual ℝ ex416K ex416Frame) = 1 := by
  rw [opNormErrorOne_eq_sup', show (fun i : Fin 4 ↦ ‖ex416Frame i‖ *
    ‖canonicalKDual ℝ ex416K ex416Frame i‖) = fun _ ↦ (1 : ℝ) from
      funext norm_ex416Frame_mul_canonical, Finset.sup'_const]

/-- The pair `(ex416Frame, canonicalKDual ℝ ex416K ex416Frame)` is a `1`-erasure operator-norm
optimal `(4, 3)` `ex416K`-dual pair. -/
theorem isOpNormOptimalPairOne_ex416_canonical :
    IsOpNormOptimalPairOne ℝ ex416K ex416Frame (canonicalKDual ℝ ex416K ex416Frame) := by
  rw [isOpNormOptimalPairOne_iff_le, opNormErrorOne_ex416_canonical]
  refine ⟨isDualPair_canonicalKDual isParseval_ex416Frame, fun F' G' hF'G' ↦ ?_⟩
  refine (one_le_spectralError_one_of_isDual_ex416K hF'G'.1).trans ?_
  exact spectralError_one_le_iff.mpr fun i ↦
    ((norm_inner_le_norm (G' i) (F' i)).trans_eq (mul_comm _ _)).trans (le_opNormErrorOne ℝ F' G' i)

/-- The canonical dual `canonicalKDual ℝ ex416K ex416Frame` is the unique `1`-erasure operator-norm
optimal `ex416K`-dual of `ex416Frame`. -/
theorem isOpNormOptimalDualOne_ex416_iff {G : Fin 4 → EuclideanSpace ℝ (Fin 3)} :
    IsOpNormOptimalDualOne ℝ ex416K ex416Frame G ↔
      G = canonicalKDual ℝ ex416K ex416Frame := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinv2 : ((Real.sqrt 2)⁻¹) ^ 2 = 2⁻¹ := by rw [inv_pow, hs2]
  have hcan_opt : IsOpNormOptimalDualOne ℝ ex416K ex416Frame
      (canonicalKDual ℝ ex416K ex416Frame) := by
    rw [isOpNormOptimalDualOne_iff_le]
    exact ⟨isDual_canonicalKDual isParseval_ex416Frame, fun G' hG' ↦
      (isOpNormOptimalPairOne_iff_le.mp isOpNormOptimalPairOne_ex416_canonical).2
        ex416Frame G' hG'.isDualPair⟩
  refine ⟨fun hopt ↦ ?_, fun hG ↦ hG ▸ hcan_opt⟩
  obtain ⟨hdual, hle⟩ := isOpNormOptimalDualOne_iff_le.mp hopt
  have hle1 : opNormErrorOne ℝ ex416Frame G ≤ 1 :=
    (hle _ (isDual_canonicalKDual isParseval_ex416Frame)).trans_eq opNormErrorOne_ex416_canonical
  obtain ⟨α₁, β₁, γ₁, rfl⟩ := isDual_ex416Frame_iff.mp hdual
  have h0_sq : (‖ex416Frame 0‖ * ‖ex416DualFamily α₁ β₁ γ₁ 0‖) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((le_opNormErrorOne ℝ ex416Frame _ 0).trans hle1) 2
  have h1_sq : (‖ex416Frame 1‖ * ‖ex416DualFamily α₁ β₁ γ₁ 1‖) ^ 2 ≤ 1 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      ((le_opNormErrorOne ℝ ex416Frame _ 1).trans hle1) 2
  rw [mul_pow, norm_sq_finThree, norm_sq_finThree] at h0_sq h1_sq
  simp only [ex416Frame, ex416DualFamily, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, zero_pow (by decide : 2 ≠ 0), add_zero, neg_sq, hs2] at h0_sq h1_sq
  have hsum_sq : 4 * (α₁ ^ 2 + β₁ ^ 2 + γ₁ ^ 2) ≤ 0 := by
    nlinarith [hinv2]
  have hα : α₁ = 0 := by nlinarith
  have hβ : β₁ = 0 := by nlinarith
  have hγ : γ₁ = 0 := by nlinarith
  rw [hα, hβ, hγ, ← canonicalKDual_ex416Frame]

private lemma inner_ex416DualFamily_diag (α₁ β₁ γ₁ : ℝ) :
    ⟪ex416DualFamily α₁ β₁ γ₁ 0, ex416Frame 0⟫_ℝ = 1 + Real.sqrt 2 * α₁ ∧
      ⟪ex416DualFamily α₁ β₁ γ₁ 1, ex416Frame 1⟫_ℝ = 1 - Real.sqrt 2 * α₁ ∧
      ⟪ex416DualFamily α₁ β₁ γ₁ 2, ex416Frame 2⟫_ℝ = 1 ∧
      ⟪ex416DualFamily α₁ β₁ γ₁ 3, ex416Frame 3⟫_ℝ = 1 := by
  have hs2 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [ex416Frame, ex416DualFamily, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    nlinarith [hs2, hinv]

private lemma spectralError_one_ex416DualFamily_zero (β₁ γ₁ : ℝ) :
    spectralError ℝ 1 ex416Frame (ex416DualFamily 0 β₁ γ₁) = 1 := by
  have hd := inner_ex416DualFamily_diag 0 β₁ γ₁
  rw [spectralError_one_eq_sup']
  have hconst : (fun i : Fin 4 ↦ ‖⟪ex416DualFamily 0 β₁ γ₁ i, ex416Frame i⟫_ℝ‖) = fun _ ↦ 1 := by
    funext i
    fin_cases i
    · simp [hd.1]
    · simp [hd.2.1]
    · simp [hd.2.2.1]
    · simp [hd.2.2.2]
  rw [hconst, Finset.sup'_const]

/-- The pair `(ex416Frame, canonicalKDual ℝ ex416K ex416Frame)` is also a `1`-erasure spectrally
optimal `(4, 3)` `ex416K`-dual pair. -/
theorem spectrallyOptimalPair_one_ex416_canonical :
    SpectrallyOptimalPair ℝ (Fin 4) ex416K 1 ex416Frame (canonicalKDual ℝ ex416K ex416Frame) := by
  rw [spectrallyOptimalPair_succ_iff_le, spectrallyOptimalPair_zero_iff]
  refine ⟨isDualPair_canonicalKDual isParseval_ex416Frame, fun F' G' hF'G' ↦ ?_⟩
  rw [spectrallyOptimalPair_zero_iff] at hF'G'
  rw [canonicalKDual_ex416Frame, spectralError_one_ex416DualFamily_zero]
  exact one_le_spectralError_one_of_isDual_ex416K hF'G'.1

/-- Complete characterization of `1`-erasure spectrally optimal `ex416K`-duals of `ex416Frame`:
`G ∈ ℛ_1(ex416Frame)` if and only if `G = ex416DualFamily 0 β₁ γ₁` for some `β₁, γ₁ : ℝ`. -/
theorem spectrallyOptimalDual_one_ex416_iff {G : Fin 4 → EuclideanSpace ℝ (Fin 3)} :
    SpectrallyOptimalDual ℝ ex416K ex416Frame 1 G ↔
      ∃ β₁ γ₁ : ℝ, G = ex416DualFamily 0 β₁ γ₁ := by
  refine ⟨fun hopt ↦ ?_, fun ⟨β₁, γ₁, hG⟩ ↦ ?_⟩
  · obtain ⟨hG0, hle⟩ := spectrallyOptimalDual_succ_iff_le.mp hopt
    have hdual : KFrame.IsDual ℝ ex416K ex416Frame G := spectrallyOptimalDual_zero_iff.mp hG0
    have hcan0 : SpectrallyOptimalDual ℝ ex416K ex416Frame 0
        (canonicalKDual ℝ ex416K ex416Frame) :=
      spectrallyOptimalDual_zero_iff.mpr (isDual_canonicalKDual isParseval_ex416Frame)
    have hle1 : spectralError ℝ 1 ex416Frame G ≤ 1 := by
      have h := hle _ hcan0
      rwa [canonicalKDual_ex416Frame, spectralError_one_ex416DualFamily_zero] at h
    obtain ⟨α₁, β₁, γ₁, rfl⟩ := isDual_ex416Frame_iff.mp hdual
    have hd := inner_ex416DualFamily_diag α₁ β₁ γ₁
    have h0 : 1 + Real.sqrt 2 * α₁ ≤ 1 := by
      calc 1 + Real.sqrt 2 * α₁
          ≤ ‖⟪ex416DualFamily α₁ β₁ γ₁ 0, ex416Frame 0⟫_ℝ‖ := by
            rw [hd.1, Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ spectralError ℝ 1 ex416Frame (ex416DualFamily α₁ β₁ γ₁) := le_spectralError_one _ _ 0
        _ ≤ 1 := hle1
    have h1 : 1 - Real.sqrt 2 * α₁ ≤ 1 := by
      calc 1 - Real.sqrt 2 * α₁
          ≤ ‖⟪ex416DualFamily α₁ β₁ γ₁ 1, ex416Frame 1⟫_ℝ‖ := by
            rw [hd.2.1, Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ spectralError ℝ 1 ex416Frame (ex416DualFamily α₁ β₁ γ₁) := le_spectralError_one _ _ 1
        _ ≤ 1 := hle1
    have hmul0 : Real.sqrt 2 * α₁ = 0 := by linarith
    have hα0 : α₁ = 0 := (mul_eq_zero.mp hmul0).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
    exact ⟨β₁, γ₁, by rw [hα0]⟩
  · subst hG
    rw [spectrallyOptimalDual_succ_iff_le, spectrallyOptimalDual_zero_iff]
    refine ⟨isDual_ex416Frame_iff.mpr ⟨0, β₁, γ₁, rfl⟩, fun G' hG' ↦ ?_⟩
    rw [spectrallyOptimalDual_zero_iff] at hG'
    rw [spectralError_one_ex416DualFamily_zero]
    exact one_le_spectralError_one_of_isDual_ex416K hG'

/-- Non-uniqueness of `1`-erasure spectrally optimal `ex416K`-duals of `ex416Frame`: there exists a
`1`-erasure spectrally optimal `ex416K`-dual distinct from `canonicalKDual ℝ ex416K ex416Frame`. -/
theorem exists_ne_canonical_spectrallyOptimalDual_one_ex416 :
    ∃ G : Fin 4 → EuclideanSpace ℝ (Fin 3),
      SpectrallyOptimalDual ℝ ex416K ex416Frame 1 G ∧
        G ≠ canonicalKDual ℝ ex416K ex416Frame := by
  refine ⟨ex416DualFamily 0 1 0, spectrallyOptimalDual_one_ex416_iff.mpr ⟨1, 0, rfl⟩, fun heq ↦ ?_⟩
  rw [canonicalKDual_ex416Frame] at heq
  have h01 := congrArg (fun G : Fin 4 → EuclideanSpace ℝ (Fin 3) ↦ G 0 1) heq
  simp [ex416DualFamily] at h01

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` simultaneously exercising the
negative off-diagonal theorem (`c = -1 < 0`, `|Δ| = 2 > 1`) and `2`-uniform `2`-erasure spectral
optimality (`r_1 = 1`, `r_2 = √2`). -/
theorem negOffDiagTwoUniform_witness :
    ∃ (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (F G : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsTwoUniformDual ℝ K F G ∧
      (∀ i : Fin 2, 0 ≤ ⟪G i, F i⟫_ℝ) ∧
      (∀ i j : Fin 2, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = -1) ∧
      (spectralMaxDiagIndices ℝ F G).card = 2 ∧
      spectralError ℝ 1 F G = 1 ∧
      spectralError ℝ 2 F G = Real.sqrt 2 ∧
      SpectrallyOptimalDual ℝ K F 2 G := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, -x 0 + x 1]
        map_add' := fun x y ↦ by ext k; fin_cases k <;> simp <;> ring
        map_smul' := fun r x ↦ by ext k; fin_cases k <;> simp <;> ring }
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![1, 1]
    | 1 => WithLp.toLp 2 ![-1, 1]
  have hdual : KFrame.IsDual ℝ K F G := fun x ↦ by
    ext k; rw [Fin.sum_univ_two]
    fin_cases k <;>
      simp [K, F, G, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hdiag_eq : ∀ i : Fin 2, ⟪G i, F i⟫_ℝ = 1 := fun i ↦ by
    fin_cases i <;>
      simp [F, G, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hoff : ∀ i j : Fin 2, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = -1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [F, G, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h2u : IsTwoUniformDual ℝ K F G :=
    isTwoUniformDual_iff.mpr ⟨isOneUniformDual_iff.mpr ⟨hdual, 1, hdiag_eq⟩, -1,
      fun i j hij ↦ by rw [mul_comm]; exact hoff i j hij⟩
  have hr1 : spectralError ℝ 1 F G = 1 := by
    rw [spectralError_one_eq_sup',
      show (fun i : Fin 2 ↦ ‖⟪G i, F i⟫_ℝ‖) = fun _ ↦ 1 from
        funext fun i ↦ by rw [hdiag_eq i, norm_one], Finset.sup'_const]
  have hcard : (spectralMaxDiagIndices ℝ F G).card = 2 := by
    have huniv : spectralMaxDiagIndices ℝ F G = Finset.univ := by
      ext i
      rw [mem_spectralMaxDiagIndices_iff, hr1, real_inner_comm, hdiag_eq i]
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hr2 : spectralError ℝ 2 F G = Real.sqrt 2 := by
    rw [spectralError_two_eq_sqrt_sq_sub_of_offDiag_neg_real
      (fun i ↦ zero_le_one.trans_eq (hdiag_eq i).symm) hoff (by norm_num) (by omega), hr1]
    norm_num
  exact ⟨K, F, G, h2u, fun i ↦ zero_le_one.trans_eq (hdiag_eq i).symm, hoff, hcard, hr1, hr2,
    spectrallyOptimalDual_two_of_isTwoUniformDual h2u⟩

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising the single-maximum
positive off-diagonal branch (`c = 2 > 0`, `|Δ| = 1`, `r_1 = 2`, `secondSpectralDiag = 1`,
`r_2 = 3`). -/
theorem singleMaxPosOffDiag_witness :
    ∃ F G : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 2, 0 ≤ ⟪G i, F i⟫_ℝ) ∧
      (∀ i j : Fin 2, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = 2) ∧
      (spectralMaxDiagIndices ℝ F G).card = 1 ∧
      spectralError ℝ 1 F G = 2 ∧
      secondSpectralDiag ℝ F G = 1 ∧
      spectralError ℝ 2 F G = 3 := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![2, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
  let G : Fin 2 → EuclideanSpace ℝ (Fin 2)
    | 0 => WithLp.toLp 2 ![1, 1]
    | 1 => WithLp.toLp 2 ![1, 1]
  have hd0 : ⟪G 0, F 0⟫_ℝ = 2 := by
    simp [F, G, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hd1 : ⟪G 1, F 1⟫_ℝ = 1 := by
    simp [F, G, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hdiag : ∀ i : Fin 2, 0 ≤ ⟪G i, F i⟫_ℝ := fun i ↦ by
    fin_cases i <;> linarith
  have hoff : ∀ i j : Fin 2, i ≠ j → ⟪G i, F j⟫_ℝ * ⟪G j, F i⟫_ℝ = 2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [F, G, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hr1 : spectralError ℝ 1 F G = 2 := by
    rw [spectralError_one_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [hd0, hd1]
    · exact le_trans (by simp [hd0])
        (Finset.le_sup' (fun i : Fin 2 ↦ ‖⟪G i, F i⟫_ℝ‖) (Finset.mem_univ (0 : Fin 2)))
  have hΔ : spectralMaxDiagIndices ℝ F G = {0} := by
    ext i
    fin_cases i <;>
      simp [mem_spectralMaxDiagIndices_iff, hr1, real_inner_comm, hd0, hd1]
  have hcard : (spectralMaxDiagIndices ℝ F G).card = 1 := by rw [hΔ, Finset.card_singleton]
  have hd2 : secondSpectralDiag ℝ F G = 1 := by
    have hsdiff : Finset.univ \ spectralMaxDiagIndices ℝ F G = ({1} : Finset (Fin 2)) := by
      ext i; rw [hΔ]; fin_cases i <;> simp
    rw [secondSpectralDiag_eq_sup' (by rw [hsdiff]; exact Finset.singleton_nonempty 1)]
    simp [hsdiff, real_inner_comm, hd1]
  have hr2 : spectralError ℝ 2 F G = 3 := by
    rw [spectralError_two_eq_of_offDiag_nonneg_real (by decide) hdiag hoff (by norm_num),
      ite_eq_left ⟨by norm_num, hcard⟩, hr1, hd2]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨F, G, hdiag, hoff, hcard, hr1, hd2, hr2⟩

end ExampleAndWitnesses

end Papers.arxiv_2508_01964

end
