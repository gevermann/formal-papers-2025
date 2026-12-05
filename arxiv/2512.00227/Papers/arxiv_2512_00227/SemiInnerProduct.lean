module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Cristian Conde,
   "Semi-inner product and angles in Schatten ideals", arXiv:2512.00227,
   https://arxiv.org/abs/2512.00227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.Orthogonality
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PolarSpectral
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.PositiveTrace
public import PaperLib.Analysis.OperatorIdeal.SchattenGeometry.SemiInner

/-!
# Semi-Inner Product and Refined Cauchy--Schwarz Inequalities in Schatten Ideals

Formalization of Sections 1--3 (the general Hilbert-space theory) of Tamara Bottazzi and
Cristian Conde, *"Semi-inner product and angles in Schatten ideals"* (`arXiv:2512.00227`).

## Main declarations

- `Papers.arxiv_2512_00227.polar_decomp_identities_paper` (Eq. 2.1): polar decomposition
  identities `U† X = |X|`, `U† U |X| = |X|`, `U U† X = X`, `X† = |X| U†`, `|X†| = U |X| U†`.
- `Papers.arxiv_2512_00227.birkhoffOrthogonal_iff_paper`,
  `Papers.arxiv_2512_00227.normParallel_iff_paper`,
  `Papers.arxiv_2512_00227.normParallel_iff_trace_paper` (Eq. 2.2),
  `Papers.arxiv_2512_00227.normParallel_rescaling_lemma` (Lemma 2.1),
  `Papers.arxiv_2512_00227.moslehian_zamani_counterexample` (Remark 2.2).
- `Papers.arxiv_2512_00227.semiInner_def_paper` (Definition 2.3, Eq. 2.3),
  `Papers.arxiv_2512_00227.semiInner_two_eq` (Eq. 2.4),
  `Papers.arxiv_2512_00227.semiInner_polar_independent`,
  `Papers.arxiv_2512_00227.semiInner_continuous_line` (Eq. 2.5),
  `Papers.arxiv_2512_00227.semiInner_sips_axioms` (Section 1 Giles--Lumer SIPS axioms),
  `Papers.arxiv_2512_00227.semiInner_unique_of_sips` (Section 2 uniqueness of the SIPS).
- `Papers.arxiv_2512_00227.dragomir_sandor_inner_ineq`,
  `Papers.arxiv_2512_00227.erratum_dragomir_sandor_abs_counterexample` (Eq. 3.2),
  `Papers.arxiv_2512_00227.inner_cs_refinement` (Lemma 3.1).
- `Papers.arxiv_2512_00227.modulus_rpow_hs_identities` (Lemma 3.2),
  `Papers.arxiv_2512_00227.semiInner_modulus_cs` (Theorem 3.3, Eq. 3.5),
  `Papers.arxiv_2512_00227.refinementDelta`,
  `Papers.arxiv_2512_00227.semiInner_cs_refinement` (Theorem 3.4, Eq. 3.6).
- `Papers.arxiv_2512_00227.pos_operator_product_trace_equiv` (Lemma 3.5),
  `Papers.arxiv_2512_00227.semiInner_refinement_zero_of_modulus_mul_eq_zero` (Remark 3.6),
  `Papers.arxiv_2512_00227.exists_unit_orthogonal_complement`,
  `Papers.arxiv_2512_00227.strict_refinement_iff_orth_diff_nonempty` (Remark 3.7, Eq. 3.7).

## Source correspondence

`Semi_inner_product_in_bp.tex`:
- Section 1: Giles--Lumer SIPS axioms (lines 145--148).
- Section 2: `\eqref{prop_polar_decomp}`, `\eqref{characterization p-parallelism}`,
  Lemma 2.1, Remark 2.2, Definition 2.3, Eqs. `\eqref{semi inner prod def}`,
  `\eqref{innerprod in b2}`, `\eqref{eq:continuity}`, and uniqueness of `[·, ·]_p` (line 294).
- Section 3: Eq. (3.2), Lemma 3.1, Lemma 3.2, Theorem 3.3, Theorem 3.4, Lemma 3.5, Remarks 3.6
  and 3.7.

## Formalization Notes

- In Eq. (2.1) (`\eqref{prop_polar_decomp}`, line 182), the third identity is printed as
  `U^* U X = X`, which fails for non-normal operators; the true identity `U U^* X = X` is
  established in `polar_decomp_identities_paper`.
- In Eq. (3.2) (line 347), the absolute value bars are printed inside the difference as
  `(|⟨v, w⟩| ‖z‖^2 - ⟨v, z⟩ ⟨z, w⟩)^2`, which fails e.g. on `ℂ` for `v = 1, w = -1, z = 1`
  (`erratum_dragomir_sandor_abs_counterexample`); the true Dragomir--Sándor inequality with outer
  modulus `|⟨v, w⟩ ‖z‖^2 - ⟨v, z⟩ ⟨z, w⟩|^2` is proved in `dragomir_sandor_inner_ineq`.
- In Lemma 3.5 (`\label{lem trAB}`, line 543), the trace-class hypothesis `A B ∈ B_1(H)` required
  for `tr(A B)` to be well-defined in infinite dimensions is included explicitly in
  `pos_operator_product_trace_equiv`.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal
open scoped NormedSpace

namespace Papers.arxiv_2512_00227

open TauCeti TauCeti.SchattenEnd

section Section2Preliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Polar decomposition identities (Eq. 2.1):** if `U` is a partial isometry on `H` with
`U ∘L X.modulus = X`, then `U† ∘L X = |X|`, `U† ∘L U ∘L |X| = |X|`, `U ∘L U† ∘L X = X`,
`X† = |X| ∘L U†`, and `|X†| = U ∘L |X| ∘L U†`. -/
theorem polar_decomp_identities_paper {X U : H →L[ℂ] H}
    (hU : U.IsPartialIsometry) (hXU : U ∘L X.modulus = X) :
    U† ∘L X = X.modulus ∧
      U† ∘L U ∘L X.modulus = X.modulus ∧
      U ∘L U† ∘L X = X ∧
      X† = X.modulus ∘L U† ∧
      (X†).modulus = U ∘L X.modulus ∘L U† :=
  ContinuousLinearMap.polar_decomp_identities hU hXU

/-- **Birkhoff--James orthogonality in `B_p(H)` (Section 2):** `X ⊥_B Y` holds iff
`‖X‖_p ≤ ‖X + γ Y‖_p` for every scalar `γ : ℂ`. -/
theorem birkhoffOrthogonal_iff_paper {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    (X ⊥_B Y) ↔ ∀ γ : ℂ, ‖X‖ ≤ ‖X + γ • Y‖ :=
  Iff.rfl

/-- **`p`-norm parallelism in `B_p(H)` (Section 2):** `X ∥_N Y` holds iff there exists
`c : ℂ` with `‖c‖ = 1` such that `‖X + c Y‖_p = ‖X‖_p + ‖Y‖_p`. -/
theorem normParallel_iff_paper {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    (X ∥_N Y) ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ ‖X + c • Y‖ = ‖X‖ + ‖Y‖ :=
  Iff.rfl

/-- **Trace characterization of `p`-norm parallelism (Eq. 2.2):** for `1 < p` and polar
decomposition `X = U |X|`, `X ∥_N Y` iff
`‖X‖_p |tr(|X|^{p-1} U† Y)| = ‖Y‖_p tr(|X|^p)`. -/
theorem normParallel_iff_trace_paper {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U : H →L[ℂ] H}
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap) :
    (X ∥_N Y) ↔
      ‖X‖ * ‖((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L
        Y.toContinuousLinearMap).operatorTrace‖ =
      ‖Y‖ * ((X.toContinuousLinearMap.modulus ^ p).operatorTrace).re := by
  rw [normParallel_iff_norm_operatorTrace_eq hp1 X Y hXU, operatorTrace_rpow_modulus_self,
    Complex.ofReal_re]

/-- **Nonnegative scalar rescaling invariance of `p`-norm parallelism (Lemma 2.1):**
for `1 ≤ p` and `X, Y ∈ B_p(H)`, `X ∥_N Y` iff `r X ∥_N s Y` for all `r, s ≥ 0`. -/
theorem normParallel_rescaling_lemma {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) :
    (X ∥_N Y) ↔ ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → ((r : ℂ) • X) ∥_N ((s : ℂ) • Y) :=
  NormedSpace.normParallel_iff_forall_smul_nonneg

/-- **Counterexample to Moslehian--Zamani for negative scalars (Remark 2.2):**
for any nonzero orthogonal projection `P : H →L[ℂ] H`, `‖I + P‖ = ‖I‖ + ‖P‖ = 2`, whereas
for `r = 1` and `s = -1`, `‖1 • I + (-1) • P‖ ≠ ‖1 • I‖ + ‖(-1) • P‖`. -/
theorem moslehian_zamani_counterexample {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) :
    ‖(1 : H →L[ℂ] H) + P‖ = ‖(1 : H →L[ℂ] H)‖ + ‖P‖ ∧
      ‖(1 : ℝ) • (1 : H →L[ℂ] H) + (-1 : ℝ) • P‖ ≠
        ‖(1 : ℝ) • (1 : H →L[ℂ] H)‖ + ‖(-1 : ℝ) • P‖ := by
  obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hP0
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ map_zero P)
  have hH_nontriv : Nontrivial H := ⟨⟨x, 0, hx0⟩⟩
  have hidem_apply : ∀ v : H, P (P v) = P v := by
    intro v
    have hid := hP.isIdempotentElem
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def] at hid
    exact congrFun (congrArg DFunLike.coe hid) v
  have hP_le1 : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    rcases eq_or_ne (P v) 0 with hv0 | hv_ne
    · simp [hv0]
    have hsq : ‖P v‖ ^ 2 ≤ ‖v‖ * ‖P v‖ := by
      have hidem_gram : ContinuousLinearMap.adjoint P (P v) = P v := by
        rw [hP.isSelfAdjoint.adjoint_eq, hidem_apply]
      calc ‖P v‖ ^ 2
          = RCLike.re ⟪P v, P v⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) (P v)
        _ = RCLike.re ⟪v, ContinuousLinearMap.adjoint P (P v)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_right]
        _ = RCLike.re ⟪v, P v⟫_ℂ := by rw [hidem_gram]
        _ ≤ ‖⟪v, P v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖P v‖ := norm_inner_le_norm v (P v)
    nlinarith [norm_pos_iff.mpr hv_ne]
  have hP_norm : ‖P‖ = 1 := by
    refine le_antisymm hP_le1 ?_
    have hPx_pos : 0 < ‖P x‖ := norm_pos_iff.mpr hx
    have hle := P.le_opNorm (P x)
    rw [hidem_apply] at hle
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hPx_pos
  have hI_norm : ‖(1 : H →L[ℂ] H)‖ = 1 := ContinuousLinearMap.norm_id
  have hle2 : ‖(1 : H →L[ℂ] H) + P‖ ≤ 2 := by
    calc ‖(1 : H →L[ℂ] H) + P‖
        ≤ ‖(1 : H →L[ℂ] H)‖ + ‖P‖ := norm_add_le _ _
      _ = 2 := by rw [hI_norm, hP_norm]; norm_num
  have hge2 : 2 ≤ ‖(1 : H →L[ℂ] H) + P‖ := by
    have hPx_pos : 0 < ‖P x‖ := norm_pos_iff.mpr hx
    have hsum_apply : ((1 : H →L[ℂ] H) + P) (P x) = (2 : ℂ) • P x := by
      rw [add_apply, one_apply_eq_self, hidem_apply, two_smul]
    have hle := ((1 : H →L[ℂ] H) + P).le_opNorm (P x)
    rw [hsum_apply, norm_smul, Complex.norm_ofNat] at hle
    exact le_of_mul_le_mul_right hle hPx_pos
  have hplus : ‖(1 : H →L[ℂ] H) + P‖ = ‖(1 : H →L[ℂ] H)‖ + ‖P‖ := by
    rw [hI_norm, hP_norm]; linarith
  have hsub_le1 : ‖(1 : H →L[ℂ] H) - P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    set Q : H →L[ℂ] H := (1 : H →L[ℂ] H) - P
    rcases eq_or_ne (Q v) 0 with hv0 | hv_ne
    · simp [hv0]
    have hQ_gram : ContinuousLinearMap.adjoint Q (Q v) = Q v := by
      have hQ_sa : ContinuousLinearMap.adjoint Q = Q := by
        simp only [Q, map_sub, ContinuousLinearMap.adjoint_one, hP.isSelfAdjoint.adjoint_eq]
      rw [hQ_sa]
      simp [Q, sub_apply, one_apply_eq_self, hidem_apply]
    have hsq : ‖Q v‖ ^ 2 ≤ ‖v‖ * ‖Q v‖ := by
      calc ‖Q v‖ ^ 2
          = RCLike.re ⟪Q v, Q v⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) (Q v)
        _ = RCLike.re ⟪v, ContinuousLinearMap.adjoint Q (Q v)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_right]
        _ = RCLike.re ⟪v, Q v⟫_ℂ := by rw [hQ_gram]
        _ ≤ ‖⟪v, Q v⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖Q v‖ := norm_inner_le_norm v (Q v)
    nlinarith [norm_pos_iff.mpr hv_ne]
  refine ⟨hplus, ?_⟩
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg, norm_neg, hI_norm, hP_norm]
  linarith

/-- **Schatten `p`-semi-inner product formula (Definition 2.3, Eq. 2.3):** for `1 ≤ p` and
`X, Y ∈ B_p(H)`, `[Y, X]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} W_X† Y)`. -/
theorem semiInner_def_paper {p : ℝ} {hp : 1 ≤ p}
    (Y X : SchattenEnd ℂ H p hp) :
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        X.toContinuousLinearMap.polarFactor† ∘L Y.toContinuousLinearMap).operatorTrace :=
  semiInner_def Y X

/-- **Coincidence with Hilbert--Schmidt inner product at `p = 2` (Eq. 2.4):**
for `X, Y ∈ B_2(H)`, `[Y, X]_2 = ⟨X, Y⟩_2 = tr(X† Y)`. -/
theorem semiInner_two_eq (Y X : SchattenEnd ℂ H 2 one_le_two) :
    semiInner Y X = X.toContinuousLinearMap.hilbertSchmidtInner Y.toContinuousLinearMap :=
  semiInner_two_eq_hilbertSchmidtInner Y X

/-- **Polar-factor independence for `1 < p` (Section 2):** for any bounded `U` with `U |X| = X`,
`[Y, X]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} U† Y)`. -/
theorem semiInner_polar_independent {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (Y X : SchattenEnd ℂ H p hp) {U : H →L[ℂ] H}
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap) :
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L U† ∘L
        Y.toContinuousLinearMap).operatorTrace :=
  semiInner_eq_of_isPartialIsometry hp1 Y X hXU

/-- **Giles--Lumer continuity of `[·, ·]_p` for `1 < p` (Eq. 2.5):**
`lim_{t → 0} Re[X, Y + t X]_p = Re[X, Y]_p`. -/
theorem semiInner_continuous_line {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    Tendsto (fun t : ℝ ↦ (semiInner X (Y + (t : ℂ) • X)).re) (𝓝 (0 : ℝ))
      (𝓝 (semiInner X Y).re) :=
  tendsto_re_semiInner_add_smul hp1 X Y

/-- **Giles--Lumer SIPS axioms for `[·, ·]_p` (Section 1):** for `1 < p`, the Schatten
`p`-semi-inner product satisfies `[X, X]_p = ‖X‖_p^2`, left linearity
`[a Y₁ + b Y₂, X]_p = a [Y₁, X]_p + b [Y₂, X]_p`, conjugate homogeneity in the second slot
`[Y, c X]_p = star c [Y, X]_p`, and the Cauchy--Schwarz bound
`|[Y, X]_p|^2 ≤ ‖Y‖_p^2 ‖X‖_p^2`. -/
theorem semiInner_sips_axioms {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y Y₁ Y₂ : SchattenEnd ℂ H p hp) (a b c : ℂ) :
    (semiInner X X = ((‖X‖ ^ 2 : ℝ) : ℂ)) ∧
      (semiInner (a • Y₁ + b • Y₂) X = a * semiInner Y₁ X + b * semiInner Y₂ X) ∧
      (semiInner Y (c • X) = star c * semiInner Y X) ∧
      (‖semiInner Y X‖ ^ 2 ≤ ‖Y‖ ^ 2 * ‖X‖ ^ 2) := by
  refine ⟨semiInner_self X, ?_, semiInner_smul_right hp1 Y c X, ?_⟩
  · rw [semiInner_add_left hp1, semiInner_smul_left, semiInner_smul_left]
  · calc ‖semiInner Y X‖ ^ 2
        ≤ (‖Y‖ * ‖X‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_semiInner_le Y X) 2
      _ = ‖Y‖ ^ 2 * ‖X‖ ^ 2 := mul_pow ‖Y‖ ‖X‖ 2

/-- **Uniqueness of the Giles--Lumer semi-inner product on `B_p(H)` for `1 < p` (Section 2):**
any form `f : B_p(H) → B_p(H) → ℂ` generating the norm (`f X X = ‖X‖_p^2`), linear in its
first argument, and satisfying `‖f Y X‖ ≤ ‖Y‖_p ‖X‖_p` coincides with `[Y, X]_p`. -/
theorem semiInner_unique_of_sips {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (f : SchattenEnd ℂ H p hp → SchattenEnd ℂ H p hp → ℂ)
    (hf_self : ∀ X, f X X = ((‖X‖ ^ 2 : ℝ) : ℂ))
    (hf_add : ∀ Y₁ Y₂ X, f (Y₁ + Y₂) X = f Y₁ X + f Y₂ X)
    (hf_smul : ∀ (a : ℂ) Y X, f (a • Y) X = a * f Y X)
    (hf_cs : ∀ Y X, ‖f Y X‖ ≤ ‖Y‖ * ‖X‖) :
    ∀ Y X, f Y X = semiInner Y X := by
  intro Y X
  rcases eq_or_ne X 0 with rfl | hX
  · have h0 : ‖f Y 0‖ ≤ 0 := by simpa using hf_cs Y 0
    have hf0 : f Y 0 = 0 := norm_le_zero_iff.mp h0
    rw [hf0, semiInner_zero_right]
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hre_le : ∀ W : SchattenEnd ℂ H p hp, (f W X).re ≤ (semiInner W X).re := by
    intro W
    have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
        (f W X).re / ‖X‖ ≤ (‖X + (t : ℂ) • W‖ - ‖X‖) / t := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hre_eq : (f (X + (t : ℂ) • W) X).re = ‖X‖ ^ 2 + t * (f W X).re := by
        rw [hf_add, hf_self, hf_smul, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      have hcs : ‖X‖ ^ 2 + t * (f W X).re ≤ ‖X + (t : ℂ) • W‖ * ‖X‖ := by
        rw [← hre_eq]
        exact (Complex.re_le_norm _).trans (hf_cs _ _)
      rw [div_le_div_iff₀ hX_pos ht_pos]
      nlinarith
    have hlim := tendsto_gateaux_schatten hp1 X W hX
    have hle_lim : (f W X).re / ‖X‖ ≤ (semiInner W X).re / ‖X‖ :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)
    exact (div_le_div_iff_of_pos_right hX_pos).mp hle_lim
  have hre_eq : ∀ W : SchattenEnd ℂ H p hp, (f W X).re = (semiInner W X).re := by
    intro W
    refine le_antisymm (hre_le W) ?_
    have hneg := hre_le (-W)
    have hf_neg : f (-W) X = -f W X := by
      rw [← neg_one_smul ℂ W, hf_smul, neg_one_mul]
    rw [hf_neg, semiInner_neg_left, Complex.neg_re, Complex.neg_re] at hneg
    linarith
  apply Complex.ext
  · exact hre_eq Y
  · have him := hre_eq ((-Complex.I) • Y)
    rw [hf_smul, semiInner_smul_left] at him
    simpa [Complex.mul_re] using him

end Section2Preliminaries

section Section3SemiInnerSpace

/-- **Dragomir--Sándor inequality in an inner product space (Eq. 3.2):**
for any vectors `v, w, z` in a complex inner product space `𝒳`,
`‖⟪v, w⟫ * ‖z‖^2 - ⟪v, z⟫ * ⟪z, w⟫‖^2 ≤ (‖v‖^2 ‖z‖^2 - ‖⟪v, z⟫‖^2)(‖w‖^2 ‖z‖^2 - ‖⟪w, z⟫‖^2)`. -/
theorem dragomir_sandor_inner_ineq {𝒳 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳]
    (v w z : 𝒳) :
    ‖⟪v, w⟫_ℂ * ((‖z‖ ^ 2 : ℝ) : ℂ) - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ‖ ^ 2 ≤
      (‖v‖ ^ 2 * ‖z‖ ^ 2 - ‖⟪v, z⟫_ℂ‖ ^ 2) * (‖w‖ ^ 2 * ‖z‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  set c₁ : ℂ := ⟪z, v⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ)
  set c₂ : ℂ := ⟪z, w⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ)
  set v' : 𝒳 := v - c₁ • z
  set w' : 𝒳 := w - c₂ • z
  have hzv : ⟪z, v'⟫_ℂ = 0 := by
    simp only [v', inner_sub_right, inner_smul_right]
    dsimp only [c₁]
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne']
    simp
  have hzw : ⟪z, w'⟫_ℂ = 0 := by
    simp only [w', inner_sub_right, inner_smul_right]
    dsimp only [c₂]
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne']
    simp
  have hv_norm : ‖v'‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪v, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
    have hv_orth : ⟪v', c₁ • z⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hzv, map_zero, mul_zero]
    have hv_decomp : v = v' + c₁ • z := (sub_add_cancel v (c₁ • z)).symm
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v' (c₁ • z) hv_orth
    rw [← hv_decomp, norm_smul] at hpyth
    have hc1_norm : ‖c₁‖ ^ 2 * ‖z‖ ^ 2 = ‖⟪v, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
      have hconj : ⟪z, v⟫_ℂ = star ⟪v, z⟫_ℂ := (inner_conj_symm z v).symm
      dsimp only [c₁]
      rw [hconj, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_pow]
      field_simp [hz_pos.ne']
    linarith
  have hw_norm : ‖w'‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
    have hw_orth : ⟪w', c₂ • z⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hzw, map_zero, mul_zero]
    have hw_decomp : w = w' + c₂ • z := (sub_add_cancel w (c₂ • z)).symm
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w' (c₂ • z) hw_orth
    rw [← hw_decomp, norm_smul] at hpyth
    have hc2_norm : ‖c₂‖ ^ 2 * ‖z‖ ^ 2 = ‖⟪w, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
      have hconj : ⟪z, w⟫_ℂ = star ⟪w, z⟫_ℂ := (inner_conj_symm z w).symm
      dsimp only [c₂]
      rw [hconj, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_pow]
      field_simp [hz_pos.ne']
    linarith
  have hinner_vw : ⟪v', w'⟫_ℂ = ⟪v, w⟫_ℂ - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hv_decomp : v = v' + c₁ • z := (sub_add_cancel v (c₁ • z)).symm
    have hw_decomp : w = w' + c₂ • z := (sub_add_cancel w (c₂ • z)).symm
    have hv'z : ⟪v', z⟫_ℂ = 0 := by rw [← inner_conj_symm, hzv, map_zero]
    have h1 : ⟪v, w⟫_ℂ = ⟪v', w'⟫_ℂ + star c₁ * c₂ * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hv_decomp, hw_decomp]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hzw, hv'z]
      simp [mul_assoc]
    have h2 : star c₁ * c₂ * ((‖z‖ ^ 2 : ℝ) : ℂ) =
        ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simp only [c₁, c₂, star_div₀, inner_conj_symm, Complex.star_def, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
    rw [h1, h2, add_sub_cancel_right]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) v' w'
  have hcs_sq : ‖⟪v', w'⟫_ℂ‖ ^ 2 ≤ ‖v'‖ ^ 2 * ‖w'‖ ^ 2 := by
    calc ‖⟪v', w'⟫_ℂ‖ ^ 2
        ≤ (‖v'‖ * ‖w'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖v'‖ ^ 2 * ‖w'‖ ^ 2 := mul_pow _ _ 2
  rw [hinner_vw, hv_norm, hw_norm] at hcs_sq
  have hscale : ‖⟪v, w⟫_ℂ * ((‖z‖ ^ 2 : ℝ) : ℂ) - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ‖ ^ 2 =
      ‖⟪v, w⟫_ℂ - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 * (‖z‖ ^ 2) ^ 2 := by
    have heq : ⟪v, w⟫_ℂ * ((‖z‖ ^ 2 : ℝ) : ℂ) - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ =
        (⟪v, w⟫_ℂ - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, mul_pow]
  rw [hscale]
  calc ‖⟪v, w⟫_ℂ - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ / ((‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 * (‖z‖ ^ 2) ^ 2
      ≤ ((‖v‖ ^ 2 - ‖⟪v, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2) *
          (‖w‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2)) * (‖z‖ ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hcs_sq (sq_nonneg _)
    _ = (‖v‖ ^ 2 * ‖z‖ ^ 2 - ‖⟪v, z⟫_ℂ‖ ^ 2) * (‖w‖ ^ 2 * ‖z‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2) := by
        field_simp [hz_pos.ne']

/-- **Erratum counterexample for the printed absolute-value placement in Eq. (3.2):**
on `ℂ` with `v = 1`, `w = -1`, `z = 1`, the right-hand side of Eq. (3.2) is `0`, whereas the
printed expression `(|⟪v, w⟫| ‖z‖^2 - Re(⟪v, z⟫ ⟪z, w⟫))^2` equals `4 > 0`, while the true
Dragomir--Sándor left-hand side `‖⟪v, w⟫ ‖z‖^2 - ⟪v, z⟫ ⟪z, w⟫‖^2` equals `0`. -/
theorem erratum_dragomir_sandor_abs_counterexample :
    let v : ℂ := 1
    let w : ℂ := -1
    let z : ℂ := 1
    (‖v‖ ^ 2 * ‖z‖ ^ 2 - ‖⟪v, z⟫_ℂ‖ ^ 2) * (‖w‖ ^ 2 * ‖z‖ ^ 2 - ‖⟪w, z⟫_ℂ‖ ^ 2) = 0 ∧
      (‖⟪v, w⟫_ℂ‖ * ‖z‖ ^ 2 - (⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ).re) ^ 2 = 4 ∧
      0 < (‖⟪v, w⟫_ℂ‖ * ‖z‖ ^ 2 - (⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ).re) ^ 2 ∧
      ‖⟪v, w⟫_ℂ * ((‖z‖ ^ 2 : ℝ) : ℂ) - ⟪v, z⟫_ℂ * ⟪z, w⟫_ℂ‖ ^ 2 = 0 := by
  dsimp only
  simp only [mul_one, norm_one, norm_neg, one_pow, Complex.ofReal_one]
  norm_num

/-- **Inner-product Cauchy--Schwarz refinement (Lemma 3.1):**
if `‖z‖ = 1` and `⟪z, w⟫ = 0`, then `‖⟪v, w⟫‖^2 + ‖⟪v, z⟫‖^2 ‖w‖^2 ≤ ‖v‖^2 ‖w‖^2`. -/
theorem inner_cs_refinement {𝒳 : Type*} [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳]
    {v w z : 𝒳} (hz : ‖z‖ = 1) (hzw : ⟪z, w⟫_ℂ = 0) :
    ‖⟪v, w⟫_ℂ‖ ^ 2 + ‖⟪v, z⟫_ℂ‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have hds := dragomir_sandor_inner_ineq v w z
  have hwz : ⟪w, z⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hzw, map_zero]
  rw [hz, hwz] at hds
  simp only [one_pow, Complex.ofReal_one, mul_one, hzw, mul_zero, sub_zero, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hds
  nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero {T : H →L[ℂ] H}
    (hT : T.IsHilbertSchmidt) (hn : T.hilbertSchmidtNorm = 0) : T = 0 := by
  have htc : T† ∘L T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hT.adjoint.comp_mem_traceClass hT
  have htr0 : (T† ∘L T).operatorTrace = 0 := by
    rw [ContinuousLinearMap.operatorTrace_adjoint_comp,
      ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) T, hn]
    simp
  have hgram0 : T† ∘L T = 0 :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).eq_zero_of_operatorTrace_eq_zero
      htc htr0
  ext x
  have hsq : ‖T x‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply, hgram0, zero_apply,
      inner_zero_right, map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Hilbert--Schmidt factorization of fractional modulus powers (Lemma 3.2):**
for `1 < p` and `X, Y ∈ B_p(H)` with polar decompositions `X = U |X|` and `Y = V |Y|`:
1. `[|Y|, |X|]_p = ‖X‖_p^{2-p} tr(|X|^{p-1} |Y|)` and
   `[|Y†|, |X†|]_p = ‖X‖_p^{2-p} tr(|X†|^{p-1} |Y†|)`.
2. `|X|^{(p-1)/2} |Y|^{1/2} ∈ B_2(H)` and
   `‖X‖_p^{2-p} ‖|X|^{(p-1)/2} |Y|^{1/2}‖_2^2 = [|Y|, |X|]_p`.
3. `|X|^{(p-1)/2} U† V |Y|^{1/2} ∈ B_2(H)` and
   `‖X†‖_p^{2-p} ‖|X|^{(p-1)/2} U† V |Y|^{1/2}‖_2^2 = [|Y†|, |X†|]_p`.
4. `[|Y|, |X|]_p ≥ 0` and `[|Y†|, |X†|]_p ≥ 0`.
5. `[Y, X]_p = ‖X‖_p^{2-p} ⟨|X|^{(p-1)/2} |Y|^{1/2}, |X|^{(p-1)/2} U† V |Y|^{1/2}⟩_2`. -/
theorem modulus_rpow_hs_identities {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U V : H →L[ℂ] H}
    (hU : U.IsPartialIsometry)
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap)
    (hV : V.IsPartialIsometry)
    (hYV : V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap) :
    (semiInner Y.modulus X.modulus = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
        ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
          Y.toContinuousLinearMap.modulus).operatorTrace ∧
      semiInner Y.adjoint.modulus X.adjoint.modulus = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
        (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L
          (Y.toContinuousLinearMap†).modulus).operatorTrace) ∧
    (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).IsHilbertSchmidt ∧
      ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
        (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
        semiInner Y.modulus X.modulus) ∧
    (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).IsHilbertSchmidt ∧
      ((‖X.adjoint‖ ^ (2 - p) : ℝ) : ℂ) *
        (((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm : ℂ) ^ 2 =
        semiInner Y.adjoint.modulus X.adjoint.modulus) ∧
    ((0 ≤ (semiInner Y.modulus X.modulus).re ∧ (semiInner Y.modulus X.modulus).im = 0) ∧
      (0 ≤ (semiInner Y.adjoint.modulus X.adjoint.modulus).re ∧
        (semiInner Y.adjoint.modulus X.adjoint.modulus).im = 0)) ∧
    semiInner Y X = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtInner
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) := by
  have h1a : semiInner Y.modulus X.modulus = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      ((X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
        Y.toContinuousLinearMap.modulus).operatorTrace := by
    have hnn : 0 ≤ X.modulus.toContinuousLinearMap := by
      rw [SchattenSpace.toContinuousLinearMap_modulus]
      exact X.toContinuousLinearMap.modulus_nonneg
    simpa only [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.norm_modulus] using
      semiInner_nonneg_eq_operatorTrace hp1 Y.modulus X.modulus hnn
  have h1b : semiInner Y.adjoint.modulus X.adjoint.modulus = ((‖X‖ ^ (2 - p) : ℝ) : ℂ) *
      (((X.toContinuousLinearMap†).modulus ^ (p - 1)) ∘L
        (Y.toContinuousLinearMap†).modulus).operatorTrace := by
    have hnn : 0 ≤ X.adjoint.modulus.toContinuousLinearMap := by
      rw [SchattenSpace.toContinuousLinearMap_modulus, SchattenSpace.toContinuousLinearMap_adjoint]
      exact (X.toContinuousLinearMap†).modulus_nonneg
    simpa only [SchattenSpace.toContinuousLinearMap_modulus,
      SchattenSpace.toContinuousLinearMap_adjoint, SchattenSpace.norm_modulus,
      SchattenSpace.norm_adjoint] using
      semiInner_nonneg_eq_operatorTrace hp1 Y.adjoint.modulus X.adjoint.modulus hnn
  have h2_hs := rpow_modulus_comp_isHilbertSchmidt hp1 X Y 1
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h2_hs
  obtain ⟨-, h2_eq⟩ := hilbertSchmidtNorm_sq_rpow_modulus_eq hp1 X Y
  have h3_hs := rpow_modulus_comp_isHilbertSchmidt hp1 X Y (U† ∘L V)
  obtain ⟨-, h3_eq⟩ := hilbertSchmidtNorm_sq_rpow_modulus_polar_eq hp1 X Y hU hXU hV hYV
  have h4a := re_semiInner_modulus_nonneg hp1 Y X
  have h4b := re_semiInner_modulus_nonneg hp1 Y.adjoint X.adjoint
  exact ⟨⟨h1a, h1b⟩, ⟨h2_hs, h2_eq⟩, ⟨h3_hs, h3_eq⟩,
    ⟨⟨h4a.1, by conv_lhs => rw [h4a.2]; exact Complex.ofReal_im _⟩,
      ⟨h4b.1, by conv_lhs => rw [h4b.2]; exact Complex.ofReal_im _⟩⟩,
    hilbertSchmidtInner_rpow_modulus_eq hp1 X Y hXU hYV⟩

/-- **Modulus Cauchy--Schwarz inequality in `B_p(H)` (Theorem 3.3, Eq. 3.5):**
for `1 < p` and `X, Y ∈ B_p(H)`, `|[Y, X]_p|^2 ≤ [|Y†|, |X†|]_p [|Y|, |X|]_p`. -/
theorem semiInner_modulus_cs {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) :
    ‖semiInner Y X‖ ^ 2 ≤
      (semiInner Y.adjoint.modulus X.adjoint.modulus).re *
        (semiInner Y.modulus X.modulus).re :=
  norm_semiInner_sq_le_modulus hp1 Y X

/-- **Refinement residual `δ_p(Z)` (Theorem 3.4):**
`δ_p(Z) = |⟨|X|^{(p-1)/2} U† V |Y|^{1/2}, Z⟩_2|^2 ‖|X|^{(p-1)/2} |Y|^{1/2}‖_2^2 ‖X‖_p^{4-2p}`. -/
@[expose] def refinementDelta {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) (U V Z : H →L[ℂ] H) : ℝ :=
  ‖((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtInner Z‖ ^ 2 *
    ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
      (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm ^ 2 *
    ‖X‖ ^ (4 - 2 * p)

theorem refinementDelta_def {p : ℝ} {hp : 1 ≤ p}
    (X Y : SchattenEnd ℂ H p hp) (U V Z : H →L[ℂ] H) :
    refinementDelta X Y U V Z =
      ‖((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtInner Z‖ ^ 2 *
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))).hilbertSchmidtNorm ^ 2 *
        ‖X‖ ^ (4 - 2 * p) :=
  rfl

/-- **Dragomir--Sándor refinement of the modulus Cauchy--Schwarz inequality
(Theorem 3.4, Eq. 3.6):** for `1 < p`, `X = U |X|`, `Y = V |Y|`, and `Z ∈ B_2(H)` with
`‖Z‖_2 = 1` and `⟨Z, |X|^{(p-1)/2} |Y|^{1/2}⟩_2 = 0`,
`|[Y, X]_p|^2 + δ_p(Z) ≤ [|Y†|, |X†|]_p [|Y|, |X|]_p`. -/
theorem semiInner_cs_refinement {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U V Z : H →L[ℂ] H}
    (hU : U.IsPartialIsometry)
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap)
    (hV : V.IsPartialIsometry)
    (hYV : V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap)
    (hZ_hs : Z.IsHilbertSchmidt) (hZ_norm : Z.hilbertSchmidtNorm = 1)
    (hZ_orth : Z.hilbertSchmidtInner
      ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
        (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) = 0) :
    0 ≤ refinementDelta X Y U V Z ∧
      ‖semiInner Y X‖ ^ 2 + refinementDelta X Y U V Z ≤
        (semiInner Y.adjoint.modulus X.adjoint.modulus).re *
          (semiInner Y.modulus X.modulus).re := by
  refine ⟨by unfold refinementDelta; positivity, ?_⟩
  simpa only [refinementDelta] using
    norm_semiInner_sq_add_le_modulus hp1 Y X hU hXU hV hYV hZ_hs hZ_norm hZ_orth

/-- **Positive operator product trace equivalence (Lemma 3.5):**
for `A, B ≥ 0` on `H` with `A B ∈ B_1(H)` and `B^{1/2} A^{1/2} ∈ B_2(H)`, the four conditions
`tr(A B) = 0`, `‖B^{1/2} A^{1/2}‖_2 = 0`, `B^{1/2} A^{1/2} = 0`, and `B A = 0 ∧ A B = 0` are
equivalent. -/
theorem pos_operator_product_trace_equiv {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ∘L B ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (hBA_hs : (B.posSqrt ∘L A.posSqrt).IsHilbertSchmidt) :
    ((A ∘L B).operatorTrace = 0 ↔ (B.posSqrt ∘L A.posSqrt).hilbertSchmidtNorm = 0) ∧
      ((B.posSqrt ∘L A.posSqrt).hilbertSchmidtNorm = 0 ↔ B.posSqrt ∘L A.posSqrt = 0) ∧
      (B.posSqrt ∘L A.posSqrt = 0 ↔ B ∘L A = 0 ∧ A ∘L B = 0) := by
  have h1 := (ContinuousLinearMap.operatorTrace_comp_eq_zero_iff_posSqrt hA hB hAB).2.2
  have h2 := ContinuousLinearMap.posSqrt_comp_posSqrt_eq_zero_iff_of_nonneg hA hB
  have hA_sa : IsSelfAdjoint A := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSelfAdjoint
  have hB_sa : IsSelfAdjoint B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hBA_AB : B ∘L A = 0 ↔ A ∘L B = 0 := by
    constructor <;> intro h
    · have hadj := congrArg ContinuousLinearMap.adjoint h
      simpa only [ContinuousLinearMap.adjoint_comp, map_zero,
        hA_sa.adjoint_eq, hB_sa.adjoint_eq] using hadj
    · have hadj := congrArg ContinuousLinearMap.adjoint h
      simpa only [ContinuousLinearMap.adjoint_comp, map_zero,
        hA_sa.adjoint_eq, hB_sa.adjoint_eq] using hadj
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro htr
      have h0 : B.posSqrt ∘L A.posSqrt = 0 := h1.mpr htr
      rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
    · intro hn0
      have h0 : B.posSqrt ∘L A.posSqrt = 0 :=
        eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero hBA_hs hn0
      exact h1.mp h0
  · exact ⟨eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero hBA_hs,
      fun h0 ↦ by rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero]⟩
  · exact ⟨fun h0 ↦ ⟨h2.mp h0, hBA_AB.mp (h2.mp h0)⟩, fun ⟨hBA, _⟩ ↦ h2.mpr hBA⟩

/-- **Vanishing of `[Y, X]_p` and `δ_p(Z)` under orthogonal supports (Remark 3.6):**
if `|X|^{p-1} |Y| = 0`, then `δ_p(Z) = 0` and `[Y, X]_p = 0` for every `Z : H →L[ℂ] H`. -/
theorem semiInner_refinement_zero_of_modulus_mul_eq_zero {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) {U V : H →L[ℂ] H}
    (hU : U.IsPartialIsometry)
    (hXU : U ∘L X.toContinuousLinearMap.modulus = X.toContinuousLinearMap)
    (hV : V.IsPartialIsometry)
    (hYV : V ∘L Y.toContinuousLinearMap.modulus = Y.toContinuousLinearMap)
    (hzero : (X.toContinuousLinearMap.modulus ^ (p - 1)) ∘L
      Y.toContinuousLinearMap.modulus = 0) (Z : H →L[ℂ] H) :
    refinementDelta X Y U V Z = 0 ∧ semiInner Y X = 0 := by
  obtain ⟨-, ⟨hA1_hs, hmod_norm⟩, -, -, hhs⟩ :=
    modulus_rpow_hs_identities hp1 X Y hU hXU hV hYV
  have hmod_semi : semiInner Y.modulus X.modulus = 0 := by
    have h1 := (modulus_rpow_hs_identities hp1 X Y hU hXU hV hYV).1.1
    rw [h1, hzero, ContinuousLinearMap.operatorTrace_zero, mul_zero]
  rw [hmod_semi] at hmod_norm
  rcases eq_or_ne X 0 with rfl | hX
  · refine ⟨?_, semiInner_zero_right Y⟩
    rw [refinementDelta_def, OperatorGauge.Carrier.toContinuousLinearMap_zero,
      ContinuousLinearMap.modulus_zero]
    have h0rpow : ((0 : H →L[ℂ] H) ^ ((p - 1) / 2)) = 0 := CFC.zero_rpow (by linarith)
    rw [h0rpow]
    simp
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hne : ((‖X‖ ^ (2 - p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hX_pos _).ne'
  set A₁ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA₁_norm0 : A₁.hilbertSchmidtNorm = 0 := by
    have hsq : ((A₁.hilbertSchmidtNorm : ℝ) : ℂ) ^ 2 = 0 :=
      (mul_eq_zero.mp hmod_norm).resolve_left hne
    exact sq_eq_zero_iff.mp (by exact_mod_cast hsq)
  have hA₁_zero : A₁ = 0 :=
    eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero hA1_hs hA₁_norm0
  refine ⟨?_, ?_⟩
  · dsimp only [refinementDelta]
    change _ * A₁.hilbertSchmidtNorm ^ 2 * _ = 0
    rw [hA₁_norm0]
    ring
  · rw [hhs]
    rw [hA₁_zero, ContinuousLinearMap.hilbertSchmidtInner_zero_left, mul_zero]

/-- **Existence of a unit vector orthogonal to a given operator in `B_2(H)` (Remark 3.7):**
whenever `2 ≤ Module.rank ℂ H`, for every Hilbert--Schmidt operator `A : H →L[ℂ] H` there exists
`Z : H →L[ℂ] H` with `Z.IsHilbertSchmidt`, `Z.hilbertSchmidtNorm = 1`, and
`Z.hilbertSchmidtInner A = 0`. -/
theorem exists_unit_orthogonal_complement (hdim : 2 ≤ Module.rank ℂ H) {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) :
    ∃ Z : H →L[ℂ] H, Z.IsHilbertSchmidt ∧ Z.hilbertSchmidtNorm = 1 ∧
      Z.hilbertSchmidtInner A = 0 := by
  have h1_lt : (1 : Cardinal) < Module.rank ℂ H := lt_of_lt_of_le (by norm_num) hdim
  have hu_ex : ∃ u : H, u ≠ 0 := by
    by_contra h
    push Not at h
    exact not_lt_of_ge (rank_le_one (0 : H) fun w ↦ ⟨0, by rw [zero_smul, h w]⟩) h1_lt
  obtain ⟨u, hu⟩ := hu_ex
  set e₀ : H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hv_ex : ∃ v : H, ∀ c : ℂ, c • e₀ ≠ v := by
    by_contra h
    push Not at h
    exact not_lt_of_ge (rank_le_one e₀ h) h1_lt
  obtain ⟨v, hv⟩ := hv_ex
  set w : H := v - ⟪e₀, v⟫_ℂ • e₀
  have hw_ne : w ≠ 0 := fun h0 ↦ hv ⟪e₀, v⟫_ℂ (sub_eq_zero.mp h0).symm
  have hw_orth : ⟪e₀, w⟫_ℂ = 0 := by
    simp [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]
  set e₁ : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have he₀₁_orth : ⟪e₀, e₁⟫_ℂ = 0 := by
    dsimp only [e₁]
    rw [inner_smul_right, hw_orth, mul_zero]
  have he₁₀_orth : ⟪e₁, e₀⟫_ℂ = 0 := by
    rw [← inner_conj_symm, he₀₁_orth, map_zero]
  set E₁ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
  set E₂ : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₁
  have hE1_mem : E₁ ∈
      ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule :=
    TauCeti.OperatorGauge.mem_finiteSubmodule.mpr (by
      rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.gauge_schatten_smulRight]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  have hE2_mem : E₂ ∈
      ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule :=
    TauCeti.OperatorGauge.mem_finiteSubmodule.mpr (by
      rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.gauge_schatten_smulRight]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  have hE1_hs : E₁.IsHilbertSchmidt := (mem_schatten_two_iff_isHilbertSchmidt E₁).mp hE1_mem
  have hE2_hs : E₂.IsHilbertSchmidt := (mem_schatten_two_iff_isHilbertSchmidt E₂).mp hE2_mem
  let E₁_sch : SchattenEnd ℂ H 2 one_le_two := ⟨E₁, hE1_mem⟩
  let E₂_sch : SchattenEnd ℂ H 2 one_le_two := ⟨E₂, hE2_mem⟩
  have hE1_sch_norm : ‖E₁_sch‖ = 1 := by
    rw [SchattenSpace.norm_def, TauCeti.gauge_schatten_smulRight]
    simp [he₀_norm]
  have hE2_sch_norm : ‖E₂_sch‖ = 1 := by
    rw [SchattenSpace.norm_def, TauCeti.gauge_schatten_smulRight]
    simp [he₁_norm]
  have hE1_norm : E₁.hilbertSchmidtNorm = 1 := by
    have h1 := semiInner_two_eq_hilbertSchmidtInner E₁_sch E₁_sch
    rw [semiInner_self, hE1_sch_norm,
      ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) E₁] at h1
    have hsq : E₁.hilbertSchmidtNorm ^ 2 = 1 := by
      norm_num at h1
      rw [← Complex.ofReal_pow] at h1
      exact (Complex.ofReal_inj.mp h1).symm
    nlinarith [E₁.hilbertSchmidtNorm_nonneg]
  have hE2_norm : E₂.hilbertSchmidtNorm = 1 := by
    have h1 := semiInner_two_eq_hilbertSchmidtInner E₂_sch E₂_sch
    rw [semiInner_self, hE2_sch_norm,
      ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ) E₂] at h1
    have hsq : E₂.hilbertSchmidtNorm ^ 2 = 1 := by
      norm_num at h1
      rw [← Complex.ofReal_pow] at h1
      exact (Complex.ofReal_inj.mp h1).symm
    nlinarith [E₂.hilbertSchmidtNorm_nonneg]
  have hE2_adj_E1 : E₂† ∘L E₁ = 0 := by
    ext x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      zero_apply, inner_zero_right]
    simp only [E₁, E₂, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, inner_smul_right, he₁₀_orth, mul_zero]
  have hE12_orth : E₂.hilbertSchmidtInner E₁ = 0 := by
    rw [← ContinuousLinearMap.operatorTrace_adjoint_comp, hE2_adj_E1,
      ContinuousLinearMap.operatorTrace_zero]
  by_cases hA1 : E₁.hilbertSchmidtInner A = 0
  · exact ⟨E₁, hE1_hs, hE1_norm, hA1⟩
  · set c : ℂ := starRingEnd ℂ (E₂.hilbertSchmidtInner A / E₁.hilbertSchmidtInner A)
    set Z₀ : H →L[ℂ] H := E₂ - c • E₁
    have hcE1_mem : c • E₁ ∈
        ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule :=
      Submodule.smul_mem _ c hE1_mem
    have hcE1_hs : (c • E₁).IsHilbertSchmidt :=
      (mem_schatten_two_iff_isHilbertSchmidt (c • E₁)).mp hcE1_mem
    have hZ0_mem : Z₀ ∈
        ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule :=
      Submodule.sub_mem _ hE2_mem hcE1_mem
    have hZ0_hs : Z₀.IsHilbertSchmidt := (mem_schatten_two_iff_isHilbertSchmidt Z₀).mp hZ0_mem
    have hZ0_orth : Z₀.hilbertSchmidtInner A = 0 := by
      rw [ContinuousLinearMap.hilbertSchmidtInner_sub_left hE2_hs hcE1_hs hA,
        ContinuousLinearMap.hilbertSchmidtInner_smul_left]
      dsimp only [c]
      rw [starRingEnd_self_apply, div_mul_cancel₀ _ hA1, sub_self]
    have hZ0_ne : Z₀ ≠ 0 := by
      intro h0
      have hE2_eq : E₂ = c • E₁ := sub_eq_zero.mp h0
      have h1 := hE12_orth
      rw [hE2_eq, ContinuousLinearMap.hilbertSchmidtInner_smul_left,
        ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (𝕜 := ℂ),
        hE1_norm] at h1
      norm_num at h1
      have hE2_zero : E₂ = 0 := by rw [hE2_eq, h1, zero_smul]
      rw [hE2_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero] at hE2_norm
      exact zero_ne_one hE2_norm
    have hZ0_norm_pos : 0 < Z₀.hilbertSchmidtNorm :=
      lt_of_le_of_ne Z₀.hilbertSchmidtNorm_nonneg
        (Ne.symm (mt (eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero hZ0_hs) hZ0_ne))
    set Z : H →L[ℂ] H := ((Z₀.hilbertSchmidtNorm⁻¹ : ℝ) : ℂ) • Z₀
    have hZ_mem : Z ∈
        ((OperatorIdealFamily.schatten ℂ 2 one_le_two).operatorGauge H H).finiteSubmodule :=
      Submodule.smul_mem _ _ hZ0_mem
    refine ⟨Z, (mem_schatten_two_iff_isHilbertSchmidt Z).mp hZ_mem, ?_, ?_⟩
    · rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hZ0_norm_pos.le),
        inv_mul_cancel₀ hZ0_norm_pos.ne']
    · rw [ContinuousLinearMap.hilbertSchmidtInner_smul_left, hZ0_orth, mul_zero]

/-- **Characterization of strict refinement (Remark 3.7, Eq. 3.7):**
for `1 < p` and `X, Y ∈ B_p(H)` with polar decompositions `X = U |X|`, `Y = V |Y|`,
there exists a unit Hilbert--Schmidt operator `Z` orthogonal to `A₁ = |X|^{(p-1)/2} |Y|^{1/2}`
with `δ_p(Z) > 0` iff `X ≠ 0`, `A₁ ≠ 0`, and `{A₁}⊥ \ {A₂}⊥ ≠ ∅` where
`A₂ = |X|^{(p-1)/2} U† V |Y|^{1/2}`. -/
theorem strict_refinement_iff_orth_diff_nonempty {p : ℝ} {hp : 1 ≤ p} (hp1 : 1 < p)
    (X Y : SchattenEnd ℂ H p hp) (U V : H →L[ℂ] H) :
    (∃ Z : H →L[ℂ] H, Z.IsHilbertSchmidt ∧ Z.hilbertSchmidtNorm = 1 ∧
        Z.hilbertSchmidtInner
          ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
            (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) = 0 ∧
        0 < refinementDelta X Y U V Z) ↔
      (X ≠ 0 ∧
        ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
          (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) ≠ 0 ∧
        ∃ Z₀ : H →L[ℂ] H, Z₀.IsHilbertSchmidt ∧
          Z₀.hilbertSchmidtInner
            ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
              (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) = 0 ∧
          Z₀.hilbertSchmidtInner
            ((X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
              (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))) ≠ 0) := by
  set A₁ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  set A₂ := (X.toContinuousLinearMap.modulus ^ ((p - 1) / 2)) ∘L U† ∘L V ∘L
    (Y.toContinuousLinearMap.modulus ^ (1 / 2 : ℝ))
  have hA1_hs : A₁.IsHilbertSchmidt := by
    have h0 := rpow_modulus_comp_isHilbertSchmidt hp1 X Y 1
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] at h0
    exact h0
  constructor
  · rintro ⟨Z, hZ_hs, _, hZ_orth, hδ_pos⟩
    dsimp only [refinementDelta] at hδ_pos
    have hX_ne : X ≠ 0 := by
      rintro rfl
      rw [OperatorGauge.Carrier.toContinuousLinearMap_zero,
        ContinuousLinearMap.modulus_zero] at hδ_pos
      have h0rpow : ((0 : H →L[ℂ] H) ^ ((p - 1) / 2)) = 0 := CFC.zero_rpow (by linarith)
      rw [h0rpow] at hδ_pos
      simp at hδ_pos
    have hA1_ne : A₁ ≠ 0 := by
      intro h0
      have h0' : A₁.hilbertSchmidtNorm = 0 := by
        rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero]
      change _ * A₁.hilbertSchmidtNorm ^ 2 * _ > 0 at hδ_pos
      rw [h0'] at hδ_pos
      simp at hδ_pos
    have hA2_ne : Z.hilbertSchmidtInner A₂ ≠ 0 := by
      intro h0
      have h0' : A₂.hilbertSchmidtInner Z = 0 := by
        rw [← ContinuousLinearMap.hilbertSchmidtInner_conj_symm, h0, map_zero]
      change ‖A₂.hilbertSchmidtInner Z‖ ^ 2 * _ * _ > 0 at hδ_pos
      rw [h0'] at hδ_pos
      simp at hδ_pos
    exact ⟨hX_ne, hA1_ne, Z, hZ_hs, hZ_orth, hA2_ne⟩
  · rintro ⟨hX_ne, hA1_ne, Z₀, hZ0_hs, hZ0_orth, hZ0_ne2⟩
    have hZ0_ne : Z₀ ≠ 0 := by
      rintro rfl
      rw [ContinuousLinearMap.hilbertSchmidtInner_zero_left] at hZ0_ne2
      exact hZ0_ne2 rfl
    have hZ0_norm_pos : 0 < Z₀.hilbertSchmidtNorm :=
      lt_of_le_of_ne Z₀.hilbertSchmidtNorm_nonneg
        (Ne.symm (mt (eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero hZ0_hs) hZ0_ne))
    set Z : H →L[ℂ] H := ((Z₀.hilbertSchmidtNorm⁻¹ : ℝ) : ℂ) • Z₀
    refine ⟨Z, hZ0_hs.smul _, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hZ0_norm_pos.le),
        inv_mul_cancel₀ hZ0_norm_pos.ne']
    · rw [ContinuousLinearMap.hilbertSchmidtInner_smul_left, hZ0_orth, mul_zero]
    · dsimp only [refinementDelta]
      have hA1_pos : 0 < A₁.hilbertSchmidtNorm :=
        lt_of_le_of_ne A₁.hilbertSchmidtNorm_nonneg
          (Ne.symm (mt (eq_zero_of_isHilbertSchmidt_of_hilbertSchmidtNorm_eq_zero hA1_hs) hA1_ne))
      have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX_ne
      have hinner_ne : A₂.hilbertSchmidtInner Z ≠ 0 := by
        rw [ContinuousLinearMap.hilbertSchmidtInner_smul_right,
          ← ContinuousLinearMap.hilbertSchmidtInner_conj_symm]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hZ0_norm_pos.ne'))
          (star_ne_zero.mpr hZ0_ne2)
      exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hinner_ne))
        (sq_pos_of_pos hA1_pos)) (Real.rpow_pos_of_pos hX_pos _)

end Section3SemiInnerSpace

end Papers.arxiv_2512_00227
