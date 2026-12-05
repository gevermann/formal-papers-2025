module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily J. King, Dustin G. Mixon, "The
   impossibility of extending the Naimark complement", arXiv:2504.09534,
   https://arxiv.org/abs/2504.09534. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09534.Background
public import Papers.arxiv_2504_09534.Discussion
public import Papers.arxiv_2504_09534.Extensions
public import Papers.arxiv_2504_09534.StrataManifold

/-!
# Impossibility of Extending the Naimark Complement and Pairwise Extensions

This module formalizes under standard Lean axioms the main impossibility theorem, pairwise
extension results, complex analogue, tight and positively scalable Naimark complement bridges, and
concrete non-vacuity benchmarks for Emily J. King and Dustin G. Mixon, *The impossibility of
extending the Naimark complement*, `arXiv:2504.09534`:

1. **Main impossibility and characterization theorem over `ℝ` (`psdRankDeficientSet n`)**:
   for `2 < n`, invariance of domain between the rank-`1` and rank-`(n - 1)` strata rules out any
   extension `E : psdRankDeficientSet n → psdRankDeficientSet n` of `naimarkMap n` that is
   simultaneously stratum-wise continuous, involutive, and Gale
   (`not_exists_naimarkExtension_of_two_lt`), yielding the exact characterization `n = 2` for
   `2 ≤ n` (`exists_naimarkExtension_iff`), pairwise existence of extensions satisfying any two of
   the three properties, failure of stratum-wise continuity for `schroederBernsteinExtensionReal n`
   when `2 < n`, and the full packaged characterization `naimarkExtension_main`.
2. **Complex analogue over `ℂ` (`psdSet ℂ n`)**:
   impossibility for `2 < n` (`not_exists_naimarkExtension_complex_of_two_lt`), equivalence with
   `n = 2` for `2 ≤ n` (`exists_naimarkExtension_complex_iff`), pairwise extensions over `ℂ`,
   non-continuity of `schroederBernsteinExtension ℂ n` for `2 < n`, and the packaged complex main
   theorem `naimarkExtension_complex_main`.
3. **Coincidence of tight-frame Naimark complements, `casazzaExtension`, and unscaled complements**:
   equality `maxEigenvalue (Matrix.posSemidef_conjTranspose_mul_self F) = a` for `a`-tight frames
   (`1 ≤ d`), coincidence of `casazzaExtension` on `Fᴴ * F` with `(a : 𝕜) • 1 - Fᴴ * F` and with
   `Gᴴ * G` for every `a`-tight Naimark complement `G`, Gale duality of `casazzaExtension` on tight
   frame Gram matrices, the `1 × 2` automatic-tightness bridge, and equality between the
   scale–complement–unscale Gram matrix and `casazzaExtensionReal` (and `naimarkMap` on Parseval
   frames).
4. **Concrete intended-domain benchmarks**:
   explicit `1 × 2` real (`benchmarkFrame1x2`), `2 × 3` real (`benchmarkFrame2x3`), and `2 × 3`
   complex (`benchmarkComplexFrame2x3`) synthesis matrices with all nonzero columns demonstrating
   joint hypothesis satisfiability, strict non-membership in `\mathrm{P}(n)`, failure of Gale
   duality for `casazzaExtensionReal 3`, failure of involutivity for `kerProjExtensionReal 3`, and
   genuinely non-real Hermitian Gram entries over `ℂ`.

## Main declarations

* Real main theorem: `not_exists_naimarkExtension_of_two_lt`, `exists_naimarkExtension_two`,
  `exists_naimarkExtension_iff`, `exists_naimarkExtension_stratumContinuous_involutive`,
  `exists_naimarkExtension_stratumContinuous_gale`, `exists_naimarkExtension_involutive_gale`,
  `not_isStratumContinuous_schroederBernsteinExtension_of_two_lt`, `naimarkExtension_main`.
* Complex main theorem: `not_exists_naimarkExtension_complex_of_two_lt`,
  `exists_naimarkExtension_complex_two`, `exists_naimarkExtension_complex_iff`,
  `exists_naimarkExtension_complex_stratumContinuous_involutive`,
  `exists_naimarkExtension_complex_stratumContinuous_gale`,
  `exists_naimarkExtension_complex_involutive_gale`,
  `not_isStratumContinuous_schroederBernsteinExtension_complex_of_two_lt`,
  `naimarkExtension_complex_main`.
* Tight and scalable bridges: `maxEigenvalue_gram_of_isTight`,
  `casazzaExtension_gram_eq_of_isTight`, `casazzaExtension_gram_eq_gram_of_isNaimarkComplement`,
  `colMatroid_casazzaExtension_gram_of_isTight`,
  `exists_isNaimarkComplement_gram_eq_casazzaExtension_fin_one_two`,
  `gram_unscale_eq_casazzaExtension_of_isTight`, `gram_unscale_const_one_eq_naimarkMap`.
* Concrete benchmarks: `benchmarkFrame1x2`, `benchmarkFrame2x3`, `benchmarkComplexFrame2x3`, and
  their frame, spectral, rank, matroid, and extension-sharpness properties.

## Source correspondence

From `NaimarkRev1.tex`:
* Section 3, Theorem 2 (`\label{thm.main}`, lines 192–300):
  `not_exists_naimarkExtension_of_two_lt`, `exists_naimarkExtension_two`,
  `exists_naimarkExtension_iff`, `exists_naimarkExtension_stratumContinuous_involutive`,
  `exists_naimarkExtension_stratumContinuous_gale`, `exists_naimarkExtension_involutive_gale`,
  `not_isStratumContinuous_schroederBernsteinExtension_of_two_lt`, `naimarkExtension_main`.
* Section 4, Discussion (complex analogue, lines 304–305):
  `not_exists_naimarkExtension_complex_of_two_lt`, `exists_naimarkExtension_complex_two`,
  `exists_naimarkExtension_complex_iff`,
  `exists_naimarkExtension_complex_stratumContinuous_involutive`,
  `exists_naimarkExtension_complex_stratumContinuous_gale`,
  `exists_naimarkExtension_complex_involutive_gale`,
  `not_isStratumContinuous_schroederBernsteinExtension_complex_of_two_lt`,
  `naimarkExtension_complex_main`.
* Section 4, Discussion (tight and positively scalable frames, lines 306–310):
  `maxEigenvalue_gram_of_isTight`, `casazzaExtension_gram_eq_of_isTight`,
  `casazzaExtension_gram_eq_gram_of_isNaimarkComplement`,
  `colMatroid_casazzaExtension_gram_of_isTight`,
  `exists_isNaimarkComplement_gram_eq_casazzaExtension_fin_one_two`,
  `gram_unscale_eq_casazzaExtension_of_isTight`, `gram_unscale_const_one_eq_naimarkMap`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Module Set Submodule Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2504_09534

/-! ### 1. Main Impossibility and Characterization Theorem over `ℝ` -/

section RealMainTheorem

/-- For `2 < n`, there is no extension `E : psdRankDeficientSet n → psdRankDeficientSet n` of the
Naimark complement over `\mathrm{P}(n)` that is simultaneously stratum-wise continuous, involutive,
and Gale. -/
theorem not_exists_naimarkExtension_of_two_lt {n : ℕ} (hn : 2 < n) :
    ¬ ∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E := by
  rintro ⟨E, _, hSC, hInv, hG⟩
  exact (isEmpty_homeomorph_psdRankStratum_real_one_sub_one hn).false
    (stratumHomeomorphOfExtension hSC hInv hG le_rfl (by omega))

/-- In ambient dimension `n = 2`, `casazzaExtensionReal 2` extends the Naimark complement over
`\mathrm{P}(2)` to `\mathrm{S}(2)` and is simultaneously stratum-wise continuous, involutive, and
Gale. -/
theorem exists_naimarkExtension_two :
    ∃ E : psdRankDeficientSet 2 → psdRankDeficientSet 2,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E :=
  ⟨casazzaExtensionReal 2, isNaimarkExtension_casazzaExtension ℝ 2,
    isStratumContinuous_casazzaExtension ℝ 2, involutive_casazzaExtension ℝ 2,
    isGale_casazzaExtension_two ℝ⟩

/-- For `2 ≤ n`, the Naimark complement over `\mathrm{P}(n)` admits an extension to
`psdRankDeficientSet n` (`\mathrm{S}(n)`) that is stratum-wise continuous, involutive, and Gale if
and only if `n = 2`. -/
theorem exists_naimarkExtension_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E) ↔
      n = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact not_exists_naimarkExtension_of_two_lt (by omega) h
  · rintro rfl
    exact exists_naimarkExtension_two

/-- For every `n : ℕ`, there exists an extension of the real Naimark complement over
`\mathrm{P}(n)` to `psdRankDeficientSet n` that is both stratum-wise continuous and involutive
(realized by `casazzaExtensionReal n`). -/
theorem exists_naimarkExtension_stratumContinuous_involutive (n : ℕ) :
    ∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E :=
  ⟨casazzaExtensionReal n, isNaimarkExtension_casazzaExtension ℝ n,
    isStratumContinuous_casazzaExtension ℝ n, involutive_casazzaExtension ℝ n⟩

/-- For every `n : ℕ`, there exists an extension of the real Naimark complement over
`\mathrm{P}(n)` to `psdRankDeficientSet n` that is both stratum-wise continuous and Gale
(realized by `kerProjExtensionReal n`). -/
theorem exists_naimarkExtension_stratumContinuous_gale (n : ℕ) :
    ∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ IsGale E :=
  ⟨kerProjExtensionReal n, isNaimarkExtension_kerProjExtension ℝ n,
    isStratumContinuous_kerProjExtension ℝ n, isGale_kerProjExtension ℝ n⟩

/-- For every `n : ℕ`, there exists an extension of the real Naimark complement over
`\mathrm{P}(n)` to `psdRankDeficientSet n` that is both involutive and Gale (realized by
`schroederBernsteinExtensionReal n`). -/
theorem exists_naimarkExtension_involutive_gale (n : ℕ) :
    ∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
      IsNaimarkExtension E ∧ Function.Involutive E ∧ IsGale E :=
  ⟨schroederBernsteinExtensionReal n, isNaimarkExtension_schroederBernsteinExtension ℝ n,
    involutive_schroederBernsteinExtension ℝ n, isGale_schroederBernsteinExtension ℝ n⟩

/-- For `2 < n`, the involutive Gale extension `schroederBernsteinExtensionReal n` is not
stratum-wise continuous. -/
theorem not_isStratumContinuous_schroederBernsteinExtension_of_two_lt {n : ℕ} (hn : 2 < n) :
    ¬ IsStratumContinuous (schroederBernsteinExtensionReal n) := fun hSC ↦
  not_exists_naimarkExtension_of_two_lt hn
    ⟨schroederBernsteinExtensionReal n, isNaimarkExtension_schroederBernsteinExtension ℝ n,
      hSC, involutive_schroederBernsteinExtension ℝ n, isGale_schroederBernsteinExtension ℝ n⟩

/-- Complete characterization of extensions of the real Naimark complement from `\mathrm{P}(n)` to
`\mathrm{S}(n)` (`2 ≤ n`): an extension satisfying stratum-wise continuity, involutivity, and Gale
duality exists if and only if `n = 2`, while for `n ≠ 2` there exists an extension satisfying any
two of the three properties. -/
theorem naimarkExtension_main {n : ℕ} (hn : 2 ≤ n) :
    ((∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
        IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E) ↔
      n = 2) ∧
    (n ≠ 2 →
      (∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
        IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E) ∧
      (∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
        IsNaimarkExtension E ∧ IsStratumContinuous E ∧ IsGale E) ∧
      (∃ E : psdRankDeficientSet n → psdRankDeficientSet n,
        IsNaimarkExtension E ∧ Function.Involutive E ∧ IsGale E)) :=
  ⟨exists_naimarkExtension_iff hn, fun _ ↦
    ⟨exists_naimarkExtension_stratumContinuous_involutive n,
      exists_naimarkExtension_stratumContinuous_gale n,
      exists_naimarkExtension_involutive_gale n⟩⟩

end RealMainTheorem

/-! ### 2. Complex Analogue over `ℂ` (`psdSet ℂ n`) -/

section ComplexMainTheorem

/-- For `2 < n`, there is no extension `E : psdSet ℂ n → psdSet ℂ n` of the complex Naimark
complement over `orthProjSetK ℂ n` that is simultaneously stratum-wise continuous, involutive, and
Gale. -/
theorem not_exists_naimarkExtension_complex_of_two_lt {n : ℕ} (hn : 2 < n) :
    ¬ ∃ E : psdSet ℂ n → psdSet ℂ n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E := by
  rintro ⟨E, _, hSC, hInv, hG⟩
  exact (isEmpty_homeomorph_psdRankStratum_complex_one_sub_one hn).false
    (stratumHomeomorphOfExtension hSC hInv hG le_rfl (by omega))

/-- In ambient dimension `n = 2`, `casazzaExtension ℂ 2` extends the complex Naimark complement
over `orthProjSetK ℂ 2` to `psdSet ℂ 2` and is simultaneously stratum-wise continuous, involutive,
and Gale. -/
theorem exists_naimarkExtension_complex_two :
    ∃ E : psdSet ℂ 2 → psdSet ℂ 2,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E :=
  ⟨casazzaExtension ℂ 2, isNaimarkExtension_casazzaExtension ℂ 2,
    isStratumContinuous_casazzaExtension ℂ 2, involutive_casazzaExtension ℂ 2,
    isGale_casazzaExtension_two ℂ⟩

/-- For `2 ≤ n`, the complex Naimark complement over `orthProjSetK ℂ n` admits an extension to
`psdSet ℂ n` that is stratum-wise continuous, involutive, and Gale if and only if `n = 2`. -/
theorem exists_naimarkExtension_complex_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ E : psdSet ℂ n → psdSet ℂ n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E) ↔
      n = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact not_exists_naimarkExtension_complex_of_two_lt (by omega) h
  · rintro rfl
    exact exists_naimarkExtension_complex_two

/-- For every `n : ℕ`, there exists an extension of the complex Naimark complement to `psdSet ℂ n`
that is both stratum-wise continuous and involutive (realized by `casazzaExtension ℂ n`). -/
theorem exists_naimarkExtension_complex_stratumContinuous_involutive (n : ℕ) :
    ∃ E : psdSet ℂ n → psdSet ℂ n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E :=
  ⟨casazzaExtension ℂ n, isNaimarkExtension_casazzaExtension ℂ n,
    isStratumContinuous_casazzaExtension ℂ n, involutive_casazzaExtension ℂ n⟩

/-- For every `n : ℕ`, there exists an extension of the complex Naimark complement to `psdSet ℂ n`
that is both stratum-wise continuous and Gale (realized by `kerProjExtension ℂ n`). -/
theorem exists_naimarkExtension_complex_stratumContinuous_gale (n : ℕ) :
    ∃ E : psdSet ℂ n → psdSet ℂ n,
      IsNaimarkExtension E ∧ IsStratumContinuous E ∧ IsGale E :=
  ⟨kerProjExtension ℂ n, isNaimarkExtension_kerProjExtension ℂ n,
    isStratumContinuous_kerProjExtension ℂ n, isGale_kerProjExtension ℂ n⟩

/-- For every `n : ℕ`, there exists an extension of the complex Naimark complement to `psdSet ℂ n`
that is both involutive and Gale (realized by `schroederBernsteinExtension ℂ n`). -/
theorem exists_naimarkExtension_complex_involutive_gale (n : ℕ) :
    ∃ E : psdSet ℂ n → psdSet ℂ n,
      IsNaimarkExtension E ∧ Function.Involutive E ∧ IsGale E :=
  ⟨schroederBernsteinExtension ℂ n, isNaimarkExtension_schroederBernsteinExtension ℂ n,
    involutive_schroederBernsteinExtension ℂ n, isGale_schroederBernsteinExtension ℂ n⟩

/-- For `2 < n`, the involutive Gale extension `schroederBernsteinExtension ℂ n` is not
stratum-wise continuous. -/
theorem not_isStratumContinuous_schroederBernsteinExtension_complex_of_two_lt {n : ℕ}
    (hn : 2 < n) :
    ¬ IsStratumContinuous (schroederBernsteinExtension ℂ n) := fun hSC ↦
  not_exists_naimarkExtension_complex_of_two_lt hn
    ⟨schroederBernsteinExtension ℂ n, isNaimarkExtension_schroederBernsteinExtension ℂ n,
      hSC, involutive_schroederBernsteinExtension ℂ n, isGale_schroederBernsteinExtension ℂ n⟩

/-- Complete characterization of extensions of the complex Naimark complement from
`orthProjSetK ℂ n` to `psdSet ℂ n` (`2 ≤ n`): an extension satisfying stratum-wise continuity,
involutivity, and Gale duality exists if and only if `n = 2`, while for `n ≠ 2` there exists an
extension satisfying any two of the three properties. -/
theorem naimarkExtension_complex_main {n : ℕ} (hn : 2 ≤ n) :
    ((∃ E : psdSet ℂ n → psdSet ℂ n,
        IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E ∧ IsGale E) ↔
      n = 2) ∧
    (n ≠ 2 →
      (∃ E : psdSet ℂ n → psdSet ℂ n,
        IsNaimarkExtension E ∧ IsStratumContinuous E ∧ Function.Involutive E) ∧
      (∃ E : psdSet ℂ n → psdSet ℂ n,
        IsNaimarkExtension E ∧ IsStratumContinuous E ∧ IsGale E) ∧
      (∃ E : psdSet ℂ n → psdSet ℂ n,
        IsNaimarkExtension E ∧ Function.Involutive E ∧ IsGale E)) :=
  ⟨exists_naimarkExtension_complex_iff hn, fun _ ↦
    ⟨exists_naimarkExtension_complex_stratumContinuous_involutive n,
      exists_naimarkExtension_complex_stratumContinuous_gale n,
      exists_naimarkExtension_complex_involutive_gale n⟩⟩

end ComplexMainTheorem

/-! ### 3. Coincidence of Tight-Frame Naimark Complements, `casazzaExtension`, and Unscaling -/

section TightAndScalableBridges

/-- For `1 ≤ d` and any `a`-tight frame `F : Matrix (Fin d) (Fin n) 𝕜`, the largest eigenvalue
`maxEigenvalue (Matrix.posSemidef_conjTranspose_mul_self F)` of the Gram matrix `Fᴴ * F` equals the
tight-frame constant `a`. -/
theorem maxEigenvalue_gram_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    maxEigenvalue (Matrix.posSemidef_conjTranspose_mul_self F) = a := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega))
    (le_of_isFrame_frameCol hF.isFrame)
  exact (isGreatest_range_eigenvalues_maxEigenvalue
    (Matrix.posSemidef_conjTranspose_mul_self F) hn).unique
    (isGreatest_eigenvalues_gram_of_isTight hd1 hF)

/-- On the Gram matrix `Fᴴ * F` of any `a`-tight frame `F : Matrix (Fin d) (Fin n) 𝕜` (`1 ≤ d`,
`d < n`), `casazzaExtension 𝕜 n` evaluates to `(a : 𝕜) • 1 - Fᴴ * F`. -/
theorem casazzaExtension_gram_eq_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d) (hdn : d < n)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    (casazzaExtension 𝕜 n ⟨Fᴴ * F, gram_mem_psdSet_of_isTight hd1 hdn hF⟩).1 =
      (a : 𝕜) • 1 - Fᴴ * F := by
  have hmax : maxEigenvalue (gram_mem_psdSet_of_isTight hd1 hdn hF).1 = a :=
    maxEigenvalue_gram_of_isTight hd1 hF
  rw [coe_casazzaExtension, hmax]

/-- For any `a`-tight frame `F : Matrix (Fin d) (Fin n) 𝕜` (`1 ≤ d`, `d < n`) and any `a`-tight
Naimark complement `G` (`Matrix.IsNaimarkComplement F G a`), applying `casazzaExtension 𝕜 n` to
`Fᴴ * F` produces the complementary Gram matrix `Gᴴ * G`. -/
theorem casazzaExtension_gram_eq_gram_of_isNaimarkComplement {𝕜 : Type*} [RCLike 𝕜] {d m n : ℕ}
    {a : ℝ} {F : Matrix (Fin d) (Fin n) 𝕜} {G : Matrix (Fin m) (Fin n) 𝕜}
    (hd1 : 1 ≤ d) (hdn : d < n) (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F))
    (hFG : Matrix.IsNaimarkComplement F G a) :
    (casazzaExtension 𝕜 n ⟨Fᴴ * F, gram_mem_psdSet_of_isTight hd1 hdn hF⟩).1 = Gᴴ * G := by
  rw [casazzaExtension_gram_eq_of_isTight hd1 hdn hF, (Matrix.isNaimarkComplement_iff.mp hFG).symm]

/-- On the Gram matrix `Fᴴ * F` of any `a`-tight frame `F : Matrix (Fin d) (Fin n) 𝕜` (`1 ≤ d`,
`d < n`), `casazzaExtension 𝕜 n` produces a matrix whose column matroid is the Gale dual
`(colMatroid (Fᴴ * F))✶`. -/
theorem colMatroid_casazzaExtension_gram_of_isTight {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) 𝕜} (hd1 : 1 ≤ d) (hdn : d < n)
    (hF : FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F)) :
    colMatroid (casazzaExtension 𝕜 n ⟨Fᴴ * F, gram_mem_psdSet_of_isTight hd1 hdn hF⟩).1 =
      (colMatroid (Fᴴ * F))✶ := by
  rw [casazzaExtension_gram_eq_of_isTight hd1 hdn hF]
  exact colMatroid_smul_one_sub_gram_of_isTight hF

/-- Every `1 × 2` frame `F : Matrix (Fin 1) (Fin 2) 𝕜` is automatically tight, so its Gram matrix
`Fᴴ * F` lies in `psdSet 𝕜 2` and `F` admits a tight Naimark complement
`G : Matrix (Fin 1) (Fin 2) 𝕜` whose Gram matrix `Gᴴ * G` coincides with `casazzaExtension 𝕜 2` at
`Fᴴ * F`. -/
theorem exists_isNaimarkComplement_gram_eq_casazzaExtension_fin_one_two {𝕜 : Type*} [RCLike 𝕜]
    {F : Matrix (Fin 1) (Fin 2) 𝕜} (hF : FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F)) :
    ∃ (hmem : Fᴴ * F ∈ psdSet 𝕜 2) (a : ℝ) (G : Matrix (Fin 1) (Fin 2) 𝕜),
      FiniteFrame.IsTight 𝕜 a (Matrix.frameCol F) ∧
      FiniteFrame.IsTight 𝕜 a (Matrix.frameCol G) ∧
      Matrix.IsNaimarkComplement F G a ∧
      (casazzaExtension 𝕜 2 ⟨Fᴴ * F, hmem⟩).1 = Gᴴ * G := by
  have ht := isTight_of_isFrame_fin_one hF
  have hmem := gram_mem_psdSet_of_isTight le_rfl (by decide : 1 < 2) ht
  obtain ⟨G, hGt, hFG⟩ := exists_isTight_and_isNaimarkComplement ht
  exact ⟨hmem, ∑ i : Fin 2, ‖Matrix.frameCol F i 0‖ ^ 2, G, ht, hGt, hFG,
    casazzaExtension_gram_eq_gram_of_isNaimarkComplement le_rfl (by decide) ht hFG⟩

/-- If `1 ≤ d`, `d < n`, and the columns of `F : Matrix (Fin d) (Fin n) ℝ` form an `a`-tight frame,
then `Fᵀ * F` belongs to `psdRankDeficientSet n`. -/
theorem gram_real_mem_psdRankDeficientSet_of_isTight {d n : ℕ} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hF : FiniteFrame.IsTight ℝ a (Matrix.frameCol F)) :
    Fᵀ * F ∈ psdRankDeficientSet n := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using gram_mem_psdSet_of_isTight hd1 hdn hF

/-- For a real `a`-tight frame `F : Matrix (Fin d) (Fin n) ℝ` (`1 ≤ d`, `d < n`) scaled to a
Parseval frame by constant weights `fun _ ↦ (Real.sqrt a)⁻¹` with row Naimark complement `G₀`,
the un-scaled complementary Gram matrix coincides with `casazzaExtensionReal n` at `Fᵀ * F`. -/
theorem gram_unscale_eq_casazzaExtension_of_isTight {d n : ℕ} {hd : d ≤ n} {a : ℝ}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hd1 : 1 ≤ d) (hdn : d < n) (hF : FiniteFrame.IsTight ℝ a (Matrix.frameCol F))
    (hG₀ : IsRowNaimarkComplement hd (scaleCols (fun _ ↦ (Real.sqrt a)⁻¹) F) G₀) :
    (scaleCols (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹) G₀)ᵀ *
        scaleCols (fun _ : Fin n ↦ ((Real.sqrt a)⁻¹)⁻¹) G₀ =
      (casazzaExtensionReal n
        ⟨Fᵀ * F, gram_mem_psdSet_of_isTight hd1 hdn hF⟩).1 := by
  rw [(gram_unscale_const_inv_sqrt hF.pos hG₀).1]
  have hcas := casazzaExtension_gram_eq_of_isTight hd1 hdn hF
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hcas.symm

/-- For a real Parseval frame `F : Matrix (Fin d) (Fin n) ℝ` (`1 ≤ d`, `d < n`) with row Naimark
complement `G₀` under unit scaling `c = fun _ ↦ 1`, the un-scaled complementary Gram matrix agrees
with both `naimarkMap n` and `casazzaExtensionReal n` at `Fᵀ * F`. -/
theorem gram_unscale_const_one_eq_naimarkMap {d n : ℕ} {hd : d ≤ n}
    {F : Matrix (Fin d) (Fin n) ℝ} {G₀ : Matrix (Fin (n - d)) (Fin n) ℝ}
    (hd1 : 1 ≤ d) (hdn : d < n) (hG₀ : IsRowNaimarkComplement hd F G₀) :
    ∃ hP : Fᵀ * F ∈ orthProjSet n,
      (scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀)ᵀ * scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀ =
        (naimarkMap n ⟨Fᵀ * F, hP⟩).1 ∧
      (scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀)ᵀ * scaleCols (fun _ : Fin n ↦ (1 : ℝ)⁻¹) G₀ =
        (casazzaExtensionReal n ⟨Fᵀ * F, orthProjSet_subset_psdRankDeficientSet hP⟩).1 := by
  have hFp : FiniteFrame.IsParseval ℝ (Matrix.frameCol F) := hG₀.isParseval_frameCol_left
  have hFt : FiniteFrame.IsTight ℝ 1 (Matrix.frameCol F) :=
    FiniteFrame.isParseval_iff_isTight_one.mp hFp
  have hP : Fᵀ * F ∈ orthProjSet n := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      gram_smul_inv_mem_orthProjSetK_of_isTight hd1 hdn hFt
  refine ⟨hP, ?_, ?_⟩
  · rw [gram_unscale_const_one hG₀, naimarkMap_def, coe_naimarkMapK]
  · rw [gram_unscale_const_one hG₀]
    exact ((isNaimarkExtension_iff_coe.mp (isNaimarkExtension_casazzaExtension ℝ n))
      (Fᵀ * F) hP).symm

end TightAndScalableBridges

/-! ### 4. Concrete Intended-Domain Non-Vacuity and Sharpness Benchmarks -/

section ConcreteBenchmarks

/-! #### Benchmark 1: `n = 2`, `d = 1` Non-Parseval Real Frame -/

/-- Concrete `1 × 2` real synthesis matrix `[1, 2]` whose columns are the two nonzero vectors `(1)`
and `(2)` in `ℝ¹`. -/
def benchmarkFrame1x2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 2

/-- Definitional equation for `benchmarkFrame1x2`. -/
theorem benchmarkFrame1x2_def :
    benchmarkFrame1x2 = Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 2 := by
  rfl

/-- Entry formula for `benchmarkFrame1x2`. -/
@[simp, grind =] theorem benchmarkFrame1x2_apply (i : Fin 1) (j : Fin 2) :
    benchmarkFrame1x2 i j = if j.1 = 0 then 1 else 2 := by
  rfl

/-- Both columns of `benchmarkFrame1x2` are nonzero vectors in `EuclideanSpace ℝ (Fin 1)`. -/
theorem frameCol_benchmarkFrame1x2_ne_zero (j : Fin 2) :
    Matrix.frameCol benchmarkFrame1x2 j ≠ 0 := by
  intro h0
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
  fin_cases j <;> simp at hj

/-- The columns of `benchmarkFrame1x2` form a `5`-tight frame in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isTight_benchmarkFrame1x2 :
    FiniteFrame.IsTight ℝ 5 (Matrix.frameCol benchmarkFrame1x2) := by
  rw [isTight_frameCol_iff_mul_transpose_eq_smul_one]
  refine ⟨by norm_num, ?_⟩
  ext i k
  fin_cases i; fin_cases k
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- The columns of `benchmarkFrame1x2` form a finite frame in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isFrame_benchmarkFrame1x2 :
    FiniteFrame.IsFrame ℝ (Matrix.frameCol benchmarkFrame1x2) :=
  isTight_benchmarkFrame1x2.isFrame

/-- The `5`-tight frame `benchmarkFrame1x2` is not a Parseval frame. -/
theorem not_isParseval_benchmarkFrame1x2 :
    ¬ FiniteFrame.IsParseval ℝ (Matrix.frameCol benchmarkFrame1x2) := by
  rw [isParseval_frameCol_iff_mul_transpose_eq_one]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- The Gram matrix `benchmarkFrame1x2ᵀ * benchmarkFrame1x2` belongs to `psdRankDeficientSet 2`. -/
theorem gram_benchmarkFrame1x2_mem_psdRankDeficientSet :
    benchmarkFrame1x2ᵀ * benchmarkFrame1x2 ∈ psdRankDeficientSet 2 :=
  gram_real_mem_psdRankDeficientSet_of_isTight le_rfl (by decide) isTight_benchmarkFrame1x2

/-- The Gram matrix `benchmarkFrame1x2ᵀ * benchmarkFrame1x2` is not an orthogonal projection in
`orthProjSet 2`. -/
theorem gram_benchmarkFrame1x2_notMem_orthProjSet :
    benchmarkFrame1x2ᵀ * benchmarkFrame1x2 ∉ orthProjSet 2 := by
  intro hmem
  have hidem := (mem_orthProjSet_iff.mp hmem).2.1.eq
  have h00 := congrFun (congrFun hidem 0) 0
  have hlhs : ((benchmarkFrame1x2ᵀ * benchmarkFrame1x2) *
      (benchmarkFrame1x2ᵀ * benchmarkFrame1x2)) 0 0 = 5 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply,
      benchmarkFrame1x2_apply]
    norm_num
  have hrhs : (benchmarkFrame1x2ᵀ * benchmarkFrame1x2) 0 0 = 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, benchmarkFrame1x2_apply]
    norm_num
  linarith

/-- On `benchmarkFrame1x2ᵀ * benchmarkFrame1x2`, `casazzaExtensionReal 2` evaluates to
`(5 : ℝ) • 1 - benchmarkFrame1x2ᵀ * benchmarkFrame1x2`, fixes the Gram matrix under two iterations,
and produces the Gale-dual column matroid. -/
theorem casazzaExtensionReal_gram_benchmarkFrame1x2 :
    (casazzaExtensionReal 2
        ⟨benchmarkFrame1x2ᵀ * benchmarkFrame1x2,
          gram_benchmarkFrame1x2_mem_psdRankDeficientSet⟩).1 =
      (5 : ℝ) • 1 - benchmarkFrame1x2ᵀ * benchmarkFrame1x2 ∧
    casazzaExtensionReal 2
      (casazzaExtensionReal 2
        ⟨benchmarkFrame1x2ᵀ * benchmarkFrame1x2,
          gram_benchmarkFrame1x2_mem_psdRankDeficientSet⟩) =
      ⟨benchmarkFrame1x2ᵀ * benchmarkFrame1x2,
        gram_benchmarkFrame1x2_mem_psdRankDeficientSet⟩ ∧
    colMatroid
        (casazzaExtensionReal 2
          ⟨benchmarkFrame1x2ᵀ * benchmarkFrame1x2,
            gram_benchmarkFrame1x2_mem_psdRankDeficientSet⟩).1 =
      (colMatroid (benchmarkFrame1x2ᵀ * benchmarkFrame1x2))✶ := by
  refine ⟨?_, involutive_casazzaExtension ℝ 2 _,
    isGale_iff.mp (isGale_casazzaExtension_two ℝ) _⟩
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    casazzaExtension_gram_eq_of_isTight le_rfl (by decide : 1 < 2) isTight_benchmarkFrame1x2

/-! #### Benchmark 2: `n = 3`, `d = 2` Non-Tight Real Frame of Three Nonzero Vectors -/

/-- Concrete `2 × 3` real synthesis matrix `[[1, 1, 0], [0, 0, 1]]` with nonzero columns
`(1, 0)`, `(1, 0)`, and `(0, 1)` in `ℝ²`. -/
def benchmarkFrame2x3 : Matrix (Fin 2) (Fin 3) ℝ :=
  !![(1 : ℝ), 1, 0; 0, 0, 1]

/-- Definitional equation for `benchmarkFrame2x3`. -/
theorem benchmarkFrame2x3_def :
    benchmarkFrame2x3 = !![(1 : ℝ), 1, 0; 0, 0, 1] := by
  rfl

/-- Every column of `benchmarkFrame2x3` is a nonzero vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem frameCol_benchmarkFrame2x3_ne_zero :
    ∀ j : Fin 3, Matrix.frameCol benchmarkFrame2x3 j ≠ 0 := by
  intro j h0
  fin_cases j
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [benchmarkFrame2x3] at h
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [benchmarkFrame2x3] at h
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp [benchmarkFrame2x3] at h

/-- The columns of `benchmarkFrame2x3` form a finite frame in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_benchmarkFrame2x3 :
    FiniteFrame.IsFrame ℝ (Matrix.frameCol benchmarkFrame2x3) := by
  rw [isFrame_frameCol_iff_rank_eq]
  refine le_antisymm (by simpa using benchmarkFrame2x3.rank_le_card_height) ?_
  have hsub : benchmarkFrame2x3.submatrix id ![0, 2] = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [benchmarkFrame2x3]
  calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
    _ = (benchmarkFrame2x3.submatrix id ![0, 2]).rank := by rw [hsub]
    _ ≤ benchmarkFrame2x3.rank := Matrix.rank_submatrix_le _ _ _

/-- The `2 × 3` frame `benchmarkFrame2x3` is not tight for any constant `a`. -/
theorem not_exists_isTight_benchmarkFrame2x3 :
    ¬ ∃ a, FiniteFrame.IsTight ℝ a (Matrix.frameCol benchmarkFrame2x3) := by
  rintro ⟨a, hT⟩
  have hFF := (isTight_frameCol_iff_mul_transpose_eq_smul_one.mp hT).2
  have h00 := congrFun (congrFun hFF 0) 0
  have h11 := congrFun (congrFun hFF 1) 1
  have hl00 : (benchmarkFrame2x3 * benchmarkFrame2x3ᵀ) 0 0 = 2 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; norm_num [benchmarkFrame2x3]
  have hl11 : (benchmarkFrame2x3 * benchmarkFrame2x3ᵀ) 1 1 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]; norm_num [benchmarkFrame2x3]
  rw [hl00, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  rw [hl11, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h11
  linarith

/-- The Gram matrix `benchmarkFrame2x3ᵀ * benchmarkFrame2x3` lies in `psdRankStratum ℝ 3 2`. -/
theorem gram_benchmarkFrame2x3_mem_psdRankStratum :
    benchmarkFrame2x3ᵀ * benchmarkFrame2x3 ∈ psdRankStratum ℝ 3 2 :=
  mem_psdRankStratum_iff_exists_frame.mpr
    ⟨benchmarkFrame2x3, isFrame_benchmarkFrame2x3,
      by simp [Matrix.conjTranspose_eq_transpose_of_trivial]⟩

/-- The Gram matrix `benchmarkFrame2x3ᵀ * benchmarkFrame2x3` lies in `psdRankDeficientSet 3`. -/
theorem gram_benchmarkFrame2x3_mem_psdRankDeficientSet :
    benchmarkFrame2x3ᵀ * benchmarkFrame2x3 ∈ psdRankDeficientSet 3 :=
  psdRankStratum_subset_psdSet (by decide) (by decide) gram_benchmarkFrame2x3_mem_psdRankStratum

private lemma gram_benchmarkFrame2x3_eq :
    benchmarkFrame2x3ᵀ * benchmarkFrame2x3 = !![(1 : ℝ), 1, 0; 1, 1, 0; 0, 0, 1] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [benchmarkFrame2x3]

/-- The Gram matrix `benchmarkFrame2x3ᵀ * benchmarkFrame2x3` does not lie in `orthProjSet 3`. -/
theorem gram_benchmarkFrame2x3_notMem_orthProjSet :
    benchmarkFrame2x3ᵀ * benchmarkFrame2x3 ∉ orthProjSet 3 := by
  intro hmem
  have hidem := (mem_orthProjSet_iff.mp hmem).2.1.eq
  have h00 := congrFun (congrFun hidem 0) 0
  rw [gram_benchmarkFrame2x3_eq, Matrix.mul_apply, Fin.sum_univ_three] at h00
  norm_num at h00

private lemma eigenvalues_gram_benchmarkFrame2x3_mem :
    (2 : ℝ) ∈ Set.range
        gram_benchmarkFrame2x3_mem_psdRankDeficientSet.1.isHermitian.eigenvalues ∧
      (1 : ℝ) ∈ Set.range
        gram_benchmarkFrame2x3_mem_psdRankDeficientSet.1.isHermitian.eigenvalues := by
  let hH := gram_benchmarkFrame2x3_mem_psdRankDeficientSet.1.isHermitian
  rw [← hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨?_, ?_⟩ <;>
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] <;>
    intro hu <;> apply hu.ne_zero
  · change ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      benchmarkFrame2x3ᵀ * benchmarkFrame2x3).det = 0
    rw [gram_benchmarkFrame2x3_eq, Matrix.det_fin_three]
    norm_num
  · change ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      benchmarkFrame2x3ᵀ * benchmarkFrame2x3).det = 0
    rw [gram_benchmarkFrame2x3_eq, Matrix.det_fin_three]
    norm_num

/-- Applying `casazzaExtensionReal 3` to `benchmarkFrame2x3ᵀ * benchmarkFrame2x3` yields a matrix
of rank `2`, strictly greater than `3 - 2 = 1`. -/
theorem rank_casazzaExtension_benchmarkFrame2x3 :
    (casazzaExtensionReal 3
        ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3,
          gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩).1.rank = 2 := by
  let A : psdRankDeficientSet 3 :=
    ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3, gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩
  obtain ⟨h2, h1⟩ := eigenvalues_gram_benchmarkFrame2x3_mem
  have hrkA : A.1.rank = 2 := gram_benchmarkFrame2x3_mem_psdRankStratum.2
  have hlt := lt_rank_casazzaExtension_of_two_pos_eigenvalues A hrkA
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) (by norm_num) h2 h1
  have hub : (casazzaExtension ℝ 3 A).1.rank < 3 := (casazzaExtension ℝ 3 A).2.2.2
  change (casazzaExtension ℝ 3 A).1.rank = 2
  omega

/-- On `benchmarkFrame2x3ᵀ * benchmarkFrame2x3`, `casazzaExtensionReal 3` fails Gale duality:
its output column matroid is distinct from `(colMatroid (benchmarkFrame2x3ᵀ * benchmarkFrame2x3))✶`.
-/
theorem colMatroid_casazzaExtension_benchmarkFrame2x3_ne_dual :
    colMatroid
        (casazzaExtensionReal 3
          ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3,
            gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩).1 ≠
      (colMatroid (benchmarkFrame2x3ᵀ * benchmarkFrame2x3))✶ := by
  obtain ⟨h2, h1⟩ := eigenvalues_gram_benchmarkFrame2x3_mem
  exact colMatroid_casazzaExtension_ne_dual_of_two_pos_eigenvalues
    ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3, gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩
    (by norm_num) (by norm_num) (by norm_num) h2 h1

/-- Applying `kerProjExtensionReal 3` to `benchmarkFrame2x3ᵀ * benchmarkFrame2x3` produces a
rank-`1` orthogonal projection. -/
theorem rank_kerProjExtension_benchmarkFrame2x3 :
    (kerProjExtensionReal 3
        ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3,
          gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩).1.rank = 1 := by
  have hrk : (benchmarkFrame2x3ᵀ * benchmarkFrame2x3).rank = 2 :=
    gram_benchmarkFrame2x3_mem_psdRankStratum.2
  rw [coe_kerProjExtension, rank_kerProj, hrk]

/-- Applying `kerProjExtensionReal 3` to `benchmarkFrame2x3ᵀ * benchmarkFrame2x3` produces the
Gale-dual column matroid `(colMatroid (benchmarkFrame2x3ᵀ * benchmarkFrame2x3))✶`. -/
theorem colMatroid_kerProjExtension_benchmarkFrame2x3 :
    colMatroid
        (kerProjExtensionReal 3
          ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3,
            gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩).1 =
      (colMatroid (benchmarkFrame2x3ᵀ * benchmarkFrame2x3))✶ :=
  isGale_iff.mp (isGale_kerProjExtension ℝ 3)
    ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3, gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩

/-- Iterating `kerProjExtensionReal 3` twice does not fix the non-projector Gram matrix
`benchmarkFrame2x3ᵀ * benchmarkFrame2x3`. -/
theorem kerProjExtension_iter_two_benchmarkFrame2x3_ne :
    kerProjExtensionReal 3
        (kerProjExtensionReal 3
          ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3,
            gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩) ≠
      ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3,
        gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩ := by
  intro hEq
  let A : psdRankDeficientSet 3 :=
    ⟨benchmarkFrame2x3ᵀ * benchmarkFrame2x3, gram_benchmarkFrame2x3_mem_psdRankDeficientSet⟩
  let B := kerProjExtensionReal 3 A
  have hmem : (kerProjExtensionReal 3 B).1 ∈ orthProjSet 3 := by
    rw [coe_kerProjExtension]
    exact kerProj_mem_orthProjSetK B.2.2.1 B.2.2.2
  rw [hEq] at hmem
  exact gram_benchmarkFrame2x3_notMem_orthProjSet hmem

/-! #### Benchmark 3: `n = 3`, `d = 2` Complex Frame with Non-Real Gram Entries -/

/-- Concrete `2 × 3` complex synthesis matrix `[[1, I, 0], [0, 0, 1]]` with nonzero columns
`(1, 0)`, `(I, 0)`, and `(0, 1)` in `ℂ²`. -/
def benchmarkComplexFrame2x3 : Matrix (Fin 2) (Fin 3) ℂ :=
  !![(1 : ℂ), Complex.I, 0; 0, 0, 1]

/-- Definitional equation for `benchmarkComplexFrame2x3`. -/
theorem benchmarkComplexFrame2x3_def :
    benchmarkComplexFrame2x3 = !![(1 : ℂ), Complex.I, 0; 0, 0, 1] := by
  rfl

/-- Every column of `benchmarkComplexFrame2x3` is a nonzero vector in `EuclideanSpace ℂ (Fin 2)`. -/
theorem frameCol_benchmarkComplexFrame2x3_ne_zero :
    ∀ j : Fin 3, Matrix.frameCol benchmarkComplexFrame2x3 j ≠ 0 := by
  intro j h0
  fin_cases j
  · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    simp [benchmarkComplexFrame2x3] at h
  · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    simp [benchmarkComplexFrame2x3] at h
  · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
    simp [benchmarkComplexFrame2x3] at h

/-- The `(0, 1)` entry of the Hermitian Gram matrix
`benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3` equals `Complex.I`. -/
theorem gram_benchmarkComplexFrame2x3_apply_zero_one :
    (benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3) 0 1 = Complex.I := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [benchmarkComplexFrame2x3]

/-- The `(0, 1)` entry of `benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3` has nonzero
imaginary part. -/
theorem gram_benchmarkComplexFrame2x3_im_ne_zero :
    ((benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3) 0 1).im ≠ 0 := by
  rw [gram_benchmarkComplexFrame2x3_apply_zero_one, Complex.I_im]
  exact one_ne_zero

/-- The columns of `benchmarkComplexFrame2x3` form a finite frame in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isFrame_benchmarkComplexFrame2x3 :
    FiniteFrame.IsFrame ℂ (Matrix.frameCol benchmarkComplexFrame2x3) := by
  rw [isFrame_frameCol_iff_rank_eq_of_rclike]
  refine le_antisymm (by simpa using benchmarkComplexFrame2x3.rank_le_card_height) ?_
  have hsub : benchmarkComplexFrame2x3.submatrix id ![0, 2] = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [benchmarkComplexFrame2x3]
  calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
    _ = (benchmarkComplexFrame2x3.submatrix id ![0, 2]).rank := by rw [hsub]
    _ ≤ benchmarkComplexFrame2x3.rank := Matrix.rank_submatrix_le _ _ _

/-- The Gram matrix `benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3` lies in
`psdRankStratum ℂ 3 2`. -/
theorem gram_benchmarkComplexFrame2x3_mem_psdRankStratum :
    benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3 ∈ psdRankStratum ℂ 3 2 :=
  mem_psdRankStratum_iff_exists_frame.mpr
    ⟨benchmarkComplexFrame2x3, isFrame_benchmarkComplexFrame2x3, rfl⟩

/-- The Gram matrix `benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3` lies in `psdSet ℂ 3`. -/
theorem gram_benchmarkComplexFrame2x3_mem_psdSet :
    benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3 ∈ psdSet ℂ 3 :=
  psdRankStratum_subset_psdSet (by decide) (by decide)
    gram_benchmarkComplexFrame2x3_mem_psdRankStratum

/-- The Gram matrix `benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3` is not an orthogonal
projection in `orthProjSetK ℂ 3`. -/
theorem gram_benchmarkComplexFrame2x3_notMem_orthProjSetK :
    benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3 ∉ orthProjSetK ℂ 3 := by
  intro hmem
  have hidem := (mem_orthProjSetK_iff.mp hmem).2.1.eq
  have h00 := congrFun (congrFun hidem 0) 0
  have hgram : benchmarkComplexFrame2x3ᴴ * benchmarkComplexFrame2x3 =
      !![(1 : ℂ), Complex.I, 0; -Complex.I, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [benchmarkComplexFrame2x3]
  rw [hgram] at h00
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h00
  norm_num [Complex.I_mul_I] at h00

end ConcreteBenchmarks

end Papers.arxiv_2504_09534
