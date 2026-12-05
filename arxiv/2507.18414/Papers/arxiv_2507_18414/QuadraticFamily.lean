module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Vaseem, "Real non-attractive fixed
   point conjecture for complex harmonic functions", arXiv:2507.18414 (v1),
   https://arxiv.org/abs/2507.18414. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Papers.arxiv_2507_18414.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card

/-!
# Quadratic Harmonic Family and Repaired Multiplier Classification

This module formalizes Section 1.1 (*Beyond the real non-attractive fixed point conjecture:
Multipliers with real part one*, Theorem 5 `\label{T3}`) of Mohd. Vaseem, *Real non-attractive
fixed point conjecture for complex harmonic functions* (`arXiv:2507.18414v1`), stated on the
canonical normal-form polynomial `Complex.quadraticPoly c` ($X^2 + c$), together with the sharp
repaired classifications and explicit counterexample witnesses documented in
`README.md#formalization-notes`, under
standard Lean axioms.

## Main declarations

- **Quadratic conformal conjugacy**:
  `Papers.arxiv_2507_18414.isPolyHarmonicPair_quadraticPoly`,
  `Papers.arxiv_2507_18414.exists_affine_conj_quadraticPoly`.
- **Quadratic harmonic family $P_c(z) = z^2 + c + \overline{z^2 + c}$**:
  `Papers.arxiv_2507_18414.quadraticHarmonicMap`,
  `Papers.arxiv_2507_18414.harmonicOnNhd_quadraticHarmonicMap_univ`,
  `Papers.arxiv_2507_18414.setOf_isFixedPt_quadraticPoly_quarter`,
  `Papers.arxiv_2507_18414.setOf_isFixedPt_quadraticPoly_of_ne`,
  `Papers.arxiv_2507_18414.ncard_isFixedPt_quadraticPoly_of_ne`.
- **Repaired Theorem 5 on induced $\mathfrak{h}$-fixed pairs and points**:
  `Papers.arxiv_2507_18414.setOf_isInducedHFixedPair_quadraticPoly_quarter`,
  `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_quadraticPoly_quarter`,
  `Papers.arxiv_2507_18414.existsUnique_isInducedHFixedPt_quadraticPoly_iff`,
  `Papers.arxiv_2507_18414.ncard_isInducedHFixedPair_quadraticPoly_of_ne`,
  `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero`,
  `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_of_im_ne_zero`,
  `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_ne_two`,
  `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff`,
  `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff_of_ne`,
  `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff_of_ne`,
  `Papers.arxiv_2507_18414.forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff`.
- **Counterexamples for general vs. induced $\mathfrak{h}$-fixed points
  (`README.md#formalization-notes` support)**:
  `Papers.arxiv_2507_18414.exists_isFiniteHFixedPair_quadraticPoly`,
  `Papers.arxiv_2507_18414.isFiniteHFixedPt_quadraticPoly_quarter_all`,
  `Papers.arxiv_2507_18414.isFiniteHFixedPair_quadraticPoly_quarter_counterexample`,
  `Papers.arxiv_2507_18414.isFiniteHFixedPair_quadraticPoly_seven_quarters_counterexample`,
  `Papers.arxiv_2507_18414.not_forall_isFiniteHFixedPair_re_hMultiplierLeft_eq_one`,
  `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_quadraticPoly_zero`,
  `Papers.arxiv_2507_18414.setOf_isInducedHFixedPt_quadraticPoly_five_quarters`,
  `Papers.arxiv_2507_18414.ncard_isInducedHFixedPt_quadraticPoly_I`.

## Source correspondence

Corresponds to `RNFP.tex` (`arXiv:2507.18414v1`, Section 1.1):

- Section 1.1 quadratic normal-form reduction (`RNFP.tex`, line 349):
  `isPolyHarmonicPair_quadraticPoly`, `exists_affine_conj_quadraticPoly`.
- Section 1.1, Theorem 5 (`\label{T3}`, `RNFP.tex`, lines 350–368):
  `quadraticHarmonicMap`,
  `setOf_isInducedHFixedPair_quadraticPoly_quarter`,
  `setOf_isInducedHFixedPt_quadraticPoly_quarter`,
  `existsUnique_isInducedHFixedPt_quadraticPoly_iff`,
  `ncard_isInducedHFixedPair_quadraticPoly_of_ne`,
  `ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero`,
  `ncard_isInducedHFixedPt_quadraticPoly_of_im_ne_zero`,
  `forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff`,
  `forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff_of_ne`,
  `forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff_of_ne`,
  `forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff`.

## Formalization Notes

- **Section 1.1, Theorem 5 (`\label{T3}`, `RNFP.tex`, lines 350–368, `arXiv:2507.18414v1`)**:
  (1) Under the paper's unrestricted finite $\mathfrak{h}$-fixed point definition
  $\mu + \overline{\omega} = h(\mu) + \overline{g(\omega)}$, every $\zeta \in \mathbb{C}$ is a
  finite $\mathfrak{h}$-fixed point at $c = 1/4$ (`isFiniteHFixedPt_quadraticPoly_quarter_all`), and
  for every $c \in \mathbb{C}$ there exist finite $\mathfrak{h}$-fixed pairs with
  $\mathrm{Re}(h'(\mu)) \neq 1$ (`not_forall_isFiniteHFixedPair_re_hMultiplierLeft_eq_one`). The
  proof in lines 355–367 instead restricts to induced pairs solving $z^2 + c = z$.
  (2) Even for induced $\mathfrak{h}$-fixed points when $c \neq 1/4$, while $z^2 + c = z$ has `2`
  simple fixed points (`ncard_isFixedPt_quadraticPoly_of_ne`), the induced pairs $(\mu, \omega)$
  have cardinality `4` (`ncard_isInducedHFixedPair_quadraticPoly_of_ne`) and the sums
  $\zeta = \mu + \overline{\omega}$ have cardinality `3` when $c \in \mathbb{R} \setminus \{1/4\}$
  and `4` when $c \notin \mathbb{R}$, never `2` (`ncard_isInducedHFixedPt_quadraticPoly_ne_two`).
  (3) The condition $c \ge 1/4$ (lines 351–352, 366–367) implicitly requires $c \in \mathbb{R}$: on
  $\mathbb{C}$, every induced $\mathfrak{h}$-fixed pair has multiplier real parts equal to `1` if
  and only if $c.\mathrm{im} = 0 \land 1/4 \le c.\mathrm{re}$
  (`forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff`).
-/

public section

namespace Papers.arxiv_2507_18414

open Complex Dynamics Polynomial
open scoped ComplexConjugate Polynomial

/-! ### 1. Quadratic Normal Form and Conformal Conjugacy -/

section QuadraticNormalForm

/-- Every `(quadraticPoly c, quadraticPoly c)` is a polynomial harmonic pair. -/
theorem isPolyHarmonicPair_quadraticPoly (c : ℂ) :
    IsPolyHarmonicPair (quadraticPoly c) (quadraticPoly c) := by
  rw [isPolyHarmonicPair_iff, natDegree_quadraticPoly]
  exact ⟨le_rfl, le_rfl⟩

/-- Every complex polynomial `Q` of degree `2` is affinely conjugate via $z \mapsto a z + b$
(`a ≠ 0`) to `Complex.quadraticPoly c` ($X^2 + C c$), intertwining fixed points and preserving
multipliers $Q'(z) = (X^2 + c)'(a z + b)$. -/
theorem exists_affine_conj_quadraticPoly {Q : ℂ[X]} (hQ : Q.natDegree = 2) :
    ∃ a b c : ℂ, a ≠ 0 ∧
      Q.IsLinearConjugacy (quadraticPoly c) a b ∧
      (∀ z : ℂ, a * Q.eval z + b = (a * z + b) ^ 2 + c) ∧
      (∀ z : ℂ,
        (Function.IsFixedPt Q.eval z ↔
          Function.IsFixedPt (quadraticPoly c).eval (a * z + b)) ∧
        Q.derivative.eval z = (quadraticPoly c).derivative.eval (a * z + b)) := by
  obtain ⟨c, ⟨a, b, hlin⟩, _⟩ := existsUnique_isLinearlyConjugate_quadraticPoly hQ
  have ha : a ≠ 0 := hlin.1.ne_zero
  refine ⟨a, b, c, ha, hlin, fun z ↦ ?_, fun z ↦ ⟨?_, hlin.derivative_eval_eq z⟩⟩
  · simpa [quadraticPoly_def, eval_add, eval_pow, eval_X, eval_C] using hlin.eval_eq z
  · simp only [Function.IsFixedPt, eval_quadraticPoly, quadraticMap_def]
    have hev : a * Q.eval z + b = (a * z + b) ^ 2 + c := by
      simpa [quadraticPoly_def, eval_add, eval_pow, eval_X, eval_C] using hlin.eval_eq z
    rw [← hev]
    exact ⟨fun hz ↦ by rw [hz], fun hz ↦ mul_left_cancel₀ ha (by linear_combination hz)⟩

end QuadraticNormalForm

/-! ### 2. Quadratic Harmonic Family $P_c(z) = z^2 + c + \overline{z^2 + c}$ and Repaired Theorem -/

section QuadraticHarmonicClassification

/-- Planar quadratic harmonic mapping $P_c(z) = z^2 + c + \overline{z^2 + c}$ for `c : ℂ`, built on
`Complex.quadraticPoly c`. -/
noncomputable def quadraticHarmonicMap (c : ℂ) : ℂ → ℂ :=
  polyHarmonicEval (quadraticPoly c) (quadraticPoly c)
/-- Function-level unfolding of `quadraticHarmonicMap`. -/
lemma quadraticHarmonicMap_def (c : ℂ) :
    quadraticHarmonicMap c = polyHarmonicEval (quadraticPoly c) (quadraticPoly c) := by
  rfl
/-- Pointwise evaluation of `quadraticHarmonicMap`. -/
@[simp, grind =] lemma quadraticHarmonicMap_apply (c z : ℂ) :
    quadraticHarmonicMap c z = z ^ 2 + c + conj (z ^ 2 + c) := by
  simp [quadraticHarmonicMap_def, quadraticMap_def]

/-- Every `quadraticHarmonicMap c` is harmonic on the entire complex plane `Set.univ`. -/
theorem harmonicOnNhd_quadraticHarmonicMap_univ (c : ℂ) :
    InnerProductSpace.HarmonicOnNhd (quadraticHarmonicMap c) Set.univ := by
  rw [quadraticHarmonicMap_def]
  exact harmonicOnNhd_polyHarmonicEval_univ _ _

private lemma exists_sq_eq (u : ℂ) : ∃ w : ℂ, w ^ 2 = u := by
  have hdeg : (X ^ 2 - C u : ℂ[X]).degree ≠ 0 := by
    rw [degree_X_pow_sub_C two_pos]; decide
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 - C u) hdeg
  exact ⟨w, sub_eq_zero.mp (by simpa [IsRoot.def] using hw)⟩

/-- Analytic multiplier of `quadraticPoly c` at `z` equals `2 * z`. -/
lemma hMultiplierLeft_quadraticPoly (c z : ℂ) :
    hMultiplierLeft (quadraticPoly c).eval z = 2 * z := by
  rw [hMultiplierLeft_poly_eval, derivative_quadraticPoly]; simp

/-- Co-analytic multiplier of `quadraticPoly c` at `z` equals `2 * z`. -/
lemma hMultiplierRight_quadraticPoly (c z : ℂ) :
    hMultiplierRight (quadraticPoly c).eval z = 2 * z := by
  rw [hMultiplierRight_poly_eval, derivative_quadraticPoly]; simp

private lemma isFixedPt_quadraticPoly_iff_sq {c z w : ℂ} (hw : w ^ 2 = 1 - 4 * c) :
    Function.IsFixedPt (quadraticPoly c).eval z ↔
      z = (1 + w) / 2 ∨ z = (1 - w) / 2 := by
  simp only [Function.IsFixedPt, eval_quadraticPoly, quadraticMap_def]
  constructor
  · intro hz
    have hfac : (2 * z - 1 - w) * (2 * z - 1 + w) = 0 := by
      linear_combination 4 * hz - hw
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linear_combination h1 / 2
    · right; linear_combination h2 / 2
  · rintro (rfl | rfl) <;> linear_combination hw / 4

/-- At `c = 1 / 4`, `1 / 2` is the unique fixed point of `(quadraticPoly (1 / 4)).eval`. -/
theorem setOf_isFixedPt_quadraticPoly_quarter :
    {z : ℂ | Function.IsFixedPt (quadraticPoly (1 / 4)).eval z} = {1 / 2} := by
  ext z
  rw [Set.mem_ofPred_eq, isFixedPt_quadraticPoly_iff_sq (w := 0) (by norm_num)]
  simp

/-- At `c = 1 / 4`, the fixed point `1 / 2` of `quadraticPoly (1 / 4)` has multiplier `1`. -/
theorem hMultiplierLeft_quadraticPoly_quarter :
    hMultiplierLeft (quadraticPoly (1 / 4)).eval (1 / 2) = 1 := by
  rw [hMultiplierLeft_quadraticPoly]; norm_num

/-- At `c = 1 / 4`, the right multiplier of `quadraticPoly (1 / 4)` at `1 / 2` equals `1`. -/
theorem hMultiplierRight_quadraticPoly_quarter :
    hMultiplierRight (quadraticPoly (1 / 4)).eval (1 / 2) = 1 := by
  rw [hMultiplierRight_quadraticPoly]; norm_num

/-- For `c ≠ 1 / 4` and any `w : ℂ` satisfying `w ^ 2 = 1 - 4 * c`, `w ≠ 0`, the fixed-point set of
`(quadraticPoly c).eval` is `{(1 + w) / 2, (1 - w) / 2}` with distinct roots, and the
corresponding multipliers are `1 + w ≠ 1` and `1 - w ≠ 1`. -/
theorem setOf_isFixedPt_quadraticPoly_of_ne {c w : ℂ} (hc : c ≠ 1 / 4)
    (hw : w ^ 2 = 1 - 4 * c) :
    w ≠ 0 ∧
      {z : ℂ | Function.IsFixedPt (quadraticPoly c).eval z} =
        {(1 + w) / 2, (1 - w) / 2} ∧
      (1 + w) / 2 ≠ (1 - w) / 2 ∧
      hMultiplierLeft (quadraticPoly c).eval ((1 + w) / 2) = 1 + w ∧
      hMultiplierLeft (quadraticPoly c).eval ((1 - w) / 2) = 1 - w ∧
      1 + w ≠ 1 ∧ 1 - w ≠ 1 := by
  have hw0 : w ≠ 0 := fun h0 ↦ hc (by
    rw [h0, zero_pow two_ne_zero] at hw; linear_combination hw / 4)
  refine ⟨hw0, ?_, fun h ↦ hw0 (by linear_combination h), ?_, ?_,
    fun h ↦ hw0 (by linear_combination h), fun h ↦ hw0 (by linear_combination -h)⟩
  · ext z
    rw [Set.mem_ofPred_eq, isFixedPt_quadraticPoly_iff_sq hw,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  · rw [hMultiplierLeft_quadraticPoly]; ring
  · rw [hMultiplierLeft_quadraticPoly]; ring

/-- For `c ≠ 1 / 4`, `(quadraticPoly c).eval` has a finite fixed-point set of cardinality `2`, and
every fixed point is simple (`deriv ≠ 1`). -/
theorem ncard_isFixedPt_quadraticPoly_of_ne {c : ℂ} (hc : c ≠ 1 / 4) :
    {z : ℂ | Function.IsFixedPt (quadraticPoly c).eval z}.Finite ∧
      {z : ℂ | Function.IsFixedPt (quadraticPoly c).eval z}.ncard = 2 ∧
      ∀ z : ℂ, Function.IsFixedPt (quadraticPoly c).eval z →
        deriv (quadraticPoly c).eval z ≠ 1 := by
  obtain ⟨w, hw⟩ := exists_sq_eq (1 - 4 * c)
  obtain ⟨_, hset, hne, hm₁, hm₂, hne₁, hne₂⟩ :=
    setOf_isFixedPt_quadraticPoly_of_ne hc hw
  refine ⟨hset ▸ (Set.finite_singleton _).insert _, hset ▸ Set.ncard_pair hne, fun z hz ↦ ?_⟩
  have hmem : z ∈ ({(1 + w) / 2, (1 - w) / 2} : Set ℂ) := hset ▸ hz
  rw [(quadraticPoly c).deriv, ← hMultiplierLeft_poly_eval]
  rcases Set.mem_insert_iff.mp hmem with rfl | hz'
  · exact hm₁.trans_ne hne₁
  · rw [Set.mem_singleton_iff.mp hz']; exact hm₂.trans_ne hne₂

/-- At `c = 1 / 4`, `{(1 / 2, 1 / 2)}` is the exact set of induced $\mathfrak{h}$-fixed pairs of
`quadraticPoly (1 / 4)`. -/
theorem setOf_isInducedHFixedPair_quadraticPoly_quarter :
    {p : ℂ × ℂ |
      IsInducedHFixedPair (quadraticPoly (1 / 4)).eval
        (quadraticPoly (1 / 4)).eval p.1 p.2} = {(1 / 2, 1 / 2)} := by
  ext ⟨μ, ω⟩
  have hfix : ∀ z : ℂ,
      Function.IsFixedPt (quadraticPoly (1 / 4)).eval z ↔ z = 1 / 2 := fun z ↦ by
    simpa using Set.ext_iff.mp setOf_isFixedPt_quadraticPoly_quarter z
  simp only [Set.mem_ofPred_eq, isInducedHFixedPair_iff, hfix, Set.mem_singleton_iff,
    Prod.mk.injEq]

/-- At `c = 1 / 4`, `{1}` is the exact set of induced $\mathfrak{h}$-fixed points of
`quadraticPoly (1 / 4)`, with both multipliers equal to `1`. -/
theorem setOf_isInducedHFixedPt_quadraticPoly_quarter :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly (1 / 4)).eval
        (quadraticPoly (1 / 4)).eval ζ} = {1} ∧
    ∀ μ ω : ℂ,
      IsInducedHFixedPair (quadraticPoly (1 / 4)).eval
        (quadraticPoly (1 / 4)).eval μ ω →
        hMultiplierLeft (quadraticPoly (1 / 4)).eval μ = 1 ∧
        hMultiplierRight (quadraticPoly (1 / 4)).eval ω = 1 := by
  have hfix : ∀ z : ℂ,
      Function.IsFixedPt (quadraticPoly (1 / 4)).eval z ↔ z = 1 / 2 := fun z ↦ by
    simpa using Set.ext_iff.mp setOf_isFixedPt_quadraticPoly_quarter z
  refine ⟨?_, fun μ ω hp ↦ ?_⟩
  · ext ζ
    simp only [Set.mem_ofPred_eq, isInducedHFixedPt_iff, isInducedHFixedPair_iff, hfix,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, ω, rfl, rfl, rfl⟩; simp only [map_div₀, map_one, map_ofNat]; norm_num
    · rintro rfl; exact ⟨1 / 2, 1 / 2, by simp only [map_div₀, map_one, map_ofNat]; norm_num,
        rfl, rfl⟩
  · rcases isInducedHFixedPair_iff.mp hp with ⟨hμ, hω⟩
    rw [(hfix μ).mp hμ, (hfix ω).mp hω]
    exact ⟨hMultiplierLeft_quadraticPoly_quarter, hMultiplierRight_quadraticPoly_quarter⟩

/-- `quadraticPoly c` has a unique induced $\mathfrak{h}$-fixed point if and only if
`c = 1 / 4`. -/
theorem existsUnique_isInducedHFixedPt_quadraticPoly_iff (c : ℂ) :
    (∃! ζ : ℂ,
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ) ↔
      c = 1 / 4 := by
  constructor
  · intro ⟨ζ₀, _, huniq⟩
    by_contra hc
    obtain ⟨w, hw⟩ := exists_sq_eq (1 - 4 * c)
    obtain ⟨hw0, hset, _, _, _, _, _⟩ := setOf_isFixedPt_quadraticPoly_of_ne hc hw
    let z₁ : ℂ := (1 + w) / 2
    let z₂ : ℂ := (1 - w) / 2
    have hz₁ : Function.IsFixedPt (quadraticPoly c).eval z₁ := by
      change z₁ ∈ {z : ℂ | Function.IsFixedPt (quadraticPoly c).eval z}
      rw [hset]; simp [z₁]
    have hz₂ : Function.IsFixedPt (quadraticPoly c).eval z₂ := by
      change z₂ ∈ {z : ℂ | Function.IsFixedPt (quadraticPoly c).eval z}
      rw [hset]; simp [z₂]
    have hi₁ : IsInducedHFixedPt (quadraticPoly c).eval
        (quadraticPoly c).eval (z₁ + conj z₁) :=
      isInducedHFixedPt_iff.mpr ⟨z₁, z₁, rfl, isInducedHFixedPair_iff.mpr ⟨hz₁, hz₁⟩⟩
    have hi₂ : IsInducedHFixedPt (quadraticPoly c).eval
        (quadraticPoly c).eval (z₁ + conj z₂) :=
      isInducedHFixedPt_iff.mpr ⟨z₁, z₂, rfl, isInducedHFixedPair_iff.mpr ⟨hz₁, hz₂⟩⟩
    have heq : z₁ + conj z₁ = z₁ + conj z₂ := (huniq _ hi₁).trans (huniq _ hi₂).symm
    have hcw : conj (z₁ - z₂) = 0 := by rw [map_sub]; linear_combination heq
    have hdiff : z₁ - z₂ = w := by simp only [z₁, z₂]; ring
    rw [hdiff] at hcw
    exact hw0 (by simpa using congrArg (starRingEnd ℂ) hcw)
  · rintro rfl
    have hset := setOf_isInducedHFixedPt_quadraticPoly_quarter.1
    refine ⟨1, ?_, fun ζ hζ ↦ ?_⟩
    · change (1 : ℂ) ∈ {ζ : ℂ | IsInducedHFixedPt _ _ ζ}
      rw [hset]; exact Set.mem_singleton 1
    · have hm : ζ ∈ ({1} : Set ℂ) := hset ▸ hζ
      exact Set.mem_singleton_iff.mp hm

/-- For `c ≠ 1 / 4`, the set of induced $\mathfrak{h}$-fixed pairs of `quadraticPoly c` is finite of
cardinality `4`, and every induced pair consists of simple fixed points (`deriv ≠ 1`). -/
theorem ncard_isInducedHFixedPair_quadraticPoly_of_ne {c : ℂ} (hc : c ≠ 1 / 4) :
    {p : ℂ × ℂ |
      IsInducedHFixedPair (quadraticPoly c).eval
        (quadraticPoly c).eval p.1 p.2}.Finite ∧
    {p : ℂ × ℂ |
      IsInducedHFixedPair (quadraticPoly c).eval
        (quadraticPoly c).eval p.1 p.2}.ncard = 4 ∧
    ∀ μ ω : ℂ,
      IsInducedHFixedPair (quadraticPoly c).eval (quadraticPoly c).eval μ ω →
        deriv (quadraticPoly c).eval μ ≠ 1 ∧
        deriv (quadraticPoly c).eval ω ≠ 1 := by
  obtain ⟨hfin, hcard, hsimp⟩ := ncard_isFixedPt_quadraticPoly_of_ne hc
  let S : Set ℂ := {z : ℂ | Function.IsFixedPt (quadraticPoly c).eval z}
  have hprod :
      {p : ℂ × ℂ |
        IsInducedHFixedPair (quadraticPoly c).eval
          (quadraticPoly c).eval p.1 p.2} = S ×ˢ S := by
    ext ⟨μ, ω⟩; simp [S]
  rw [hprod]
  refine ⟨hfin.prod hfin, ?_, fun μ ω hp ↦ ?_⟩
  · rw [Set.ncard_prod, hcard]
  · rcases isInducedHFixedPair_iff.mp hp with ⟨hμ, hω⟩
    exact ⟨hsimp μ hμ, hsimp ω hω⟩

private lemma setOf_isInducedHFixedPt_eq_four_sums {c w : ℂ} (hw : w ^ 2 = 1 - 4 * c) :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ} =
      {1 + (w + conj w) / 2, 1 - (w + conj w) / 2,
        1 + (w - conj w) / 2, 1 - (w - conj w) / 2} := by
  ext ζ
  simp only [Set.mem_ofPred_eq, isInducedHFixedPt_iff, isInducedHFixedPair_iff,
    isFixedPt_quadraticPoly_iff_sq hw, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨μ, ω, rfl, rfl | rfl, rfl | rfl⟩
    · left; simp only [map_div₀, map_add, map_one, map_ofNat]; ring
    · right; right; left; simp only [map_div₀, map_sub, map_one, map_ofNat]; ring
    · right; right; right; simp only [map_div₀, map_add, map_one, map_ofNat]; ring
    · right; left; simp only [map_div₀, map_sub, map_one, map_ofNat]; ring
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨(1 + w) / 2, (1 + w) / 2, ?_, Or.inl rfl, Or.inl rfl⟩
      simp only [map_div₀, map_add, map_one, map_ofNat]; ring
    · refine ⟨(1 - w) / 2, (1 - w) / 2, ?_, Or.inr rfl, Or.inr rfl⟩
      simp only [map_div₀, map_sub, map_one, map_ofNat]; ring
    · refine ⟨(1 + w) / 2, (1 - w) / 2, ?_, Or.inl rfl, Or.inr rfl⟩
      simp only [map_div₀, map_sub, map_one, map_ofNat]; ring
    · refine ⟨(1 - w) / 2, (1 + w) / 2, ?_, Or.inr rfl, Or.inl rfl⟩
      simp only [map_div₀, map_add, map_one, map_ofNat]; ring

private lemma ncard_three_of_ne {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Set ℂ).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]

private lemma ncard_four_of_ne {a b c d : ℂ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set ℂ).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]), ncard_three_of_ne hbc hbd hcd]

/-- When `c.im = 0` and `c ≠ 1 / 4`, the set of induced $\mathfrak{h}$-fixed points of
`quadraticPoly c` is finite of cardinality `3`. -/
theorem ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero {c : ℂ}
    (hc : c ≠ 1 / 4) (him : c.im = 0) :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ}.Finite ∧
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ}.ncard = 3 := by
  obtain ⟨w, hw⟩ := exists_sq_eq (1 - 4 * c)
  have hw0 : w ≠ 0 := (setOf_isFixedPt_quadraticPoly_of_ne hc hw).1
  have him_prod : w.re * w.im = 0 := by
    have h := congrArg Complex.im hw
    simp [sq, him] at h
    linarith
  rw [setOf_isInducedHFixedPt_eq_four_sums hw]
  refine ⟨(((Set.finite_singleton _).insert _).insert _).insert _, ?_⟩
  rcases mul_eq_zero.mp him_prod with hw_re | hw_im
  · have hsum0 : w + conj w = 0 := by
      apply Complex.ext <;> simp [hw_re]
    have hdiff_ne : w - conj w ≠ 0 := fun h0 ↦ hw0 (by linear_combination (hsum0 + h0) / 2)
    have hset : ({1 + (w + conj w) / 2, 1 - (w + conj w) / 2,
        1 + (w - conj w) / 2, 1 - (w - conj w) / 2} : Set ℂ) =
        {1, 1 + (w - conj w) / 2, 1 - (w - conj w) / 2} := by
      rw [hsum0, zero_div, add_zero, sub_zero]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact ncard_three_of_ne
      (fun h ↦ hdiff_ne (by linear_combination -2 * h))
      (fun h ↦ hdiff_ne (by linear_combination 2 * h))
      (fun h ↦ hdiff_ne (by linear_combination h))
  · have hdiff0 : w - conj w = 0 := by
      apply Complex.ext <;> simp [hw_im]
    have hsum_ne : w + conj w ≠ 0 := fun h0 ↦ hw0 (by linear_combination (h0 + hdiff0) / 2)
    have hset : ({1 + (w + conj w) / 2, 1 - (w + conj w) / 2,
        1 + (w - conj w) / 2, 1 - (w - conj w) / 2} : Set ℂ) =
        {1 + (w + conj w) / 2, 1 - (w + conj w) / 2, 1} := by
      rw [hdiff0, zero_div, add_zero, sub_zero]
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact ncard_three_of_ne
      (fun h ↦ hsum_ne (by linear_combination h))
      (fun h ↦ hsum_ne (by linear_combination 2 * h))
      (fun h ↦ hsum_ne (by linear_combination -2 * h))

/-- When `c.im ≠ 0`, the set of induced $\mathfrak{h}$-fixed points of `quadraticPoly c` is finite
of cardinality `4`. -/
theorem ncard_isInducedHFixedPt_quadraticPoly_of_im_ne_zero {c : ℂ} (him : c.im ≠ 0) :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ}.Finite ∧
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ}.ncard = 4 := by
  have hc : c ≠ 1 / 4 := fun h ↦ him (by rw [h]; norm_num)
  obtain ⟨w, hw⟩ := exists_sq_eq (1 - 4 * c)
  have hw0 : w ≠ 0 := (setOf_isFixedPt_quadraticPoly_of_ne hc hw).1
  have hcw0 : conj w ≠ 0 := fun h ↦ hw0 (by simpa using congrArg (starRingEnd ℂ) h)
  have him_eq : 2 * w.re * w.im = -4 * c.im := by
    have h := congrArg Complex.im hw
    simp [sq] at h
    linarith
  have hw_re_ne : w.re ≠ 0 := fun hr ↦ him (by rw [hr] at him_eq; linarith)
  have hw_im_ne : w.im ≠ 0 := fun hi ↦ him (by rw [hi] at him_eq; linarith)
  have hsum_ne : w + conj w ≠ 0 := fun h0 ↦ hw_re_ne (by
    have hr := congrArg Complex.re h0; simp at hr; linarith)
  have hdiff_ne : w - conj w ≠ 0 := fun h0 ↦ hw_im_ne (by
    have hi := congrArg Complex.im h0; simp at hi; linarith)
  rw [setOf_isInducedHFixedPt_eq_four_sums hw]
  refine ⟨(((Set.finite_singleton _).insert _).insert _).insert _, ?_⟩
  exact ncard_four_of_ne
    (fun h ↦ hsum_ne (by linear_combination h))
    (fun h ↦ hcw0 (by linear_combination h))
    (fun h ↦ hw0 (by linear_combination h))
    (fun h ↦ hw0 (by linear_combination -h))
    (fun h ↦ hcw0 (by linear_combination -h))
    (fun h ↦ hdiff_ne (by linear_combination h))

/-- For every `c : ℂ`, the set of induced $\mathfrak{h}$-fixed points of `quadraticPoly c` never has
cardinality `2` (`ncard = 1` at `c = 1 / 4`, `3` on `ℝ \ {1 / 4}`, and `4` off `ℝ`). -/
theorem ncard_isInducedHFixedPt_quadraticPoly_ne_two (c : ℂ) :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly c).eval (quadraticPoly c).eval ζ}.ncard ≠ 2 := by
  by_cases hc : c = 1 / 4
  · subst hc
    rw [setOf_isInducedHFixedPt_quadraticPoly_quarter.1, Set.ncard_singleton]
    decide
  · by_cases him : c.im = 0
    · rw [(ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero hc him).2]; decide
    · rw [(ncard_isInducedHFixedPt_quadraticPoly_of_im_ne_zero him).2]; decide

/-- Necessary and sufficient condition on `c : ℂ` for every induced $\mathfrak{h}$-fixed pair of
`quadraticPoly c` to have multipliers with real part equal to `1`: `c.im = 0 ∧ 1 / 4 ≤ c.re`. -/
theorem forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff (c : ℂ) :
    (∀ μ ω : ℂ,
      IsInducedHFixedPair (quadraticPoly c).eval (quadraticPoly c).eval μ ω →
        (hMultiplierLeft (quadraticPoly c).eval μ).re = 1 ∧
        (hMultiplierRight (quadraticPoly c).eval ω).re = 1) ↔
      c.im = 0 ∧ 1 / 4 ≤ c.re := by
  constructor
  · intro hall
    obtain ⟨w, hw⟩ := exists_sq_eq (1 - 4 * c)
    let z₁ : ℂ := (1 + w) / 2
    have hz₁ : Function.IsFixedPt (quadraticPoly c).eval z₁ :=
      (isFixedPt_quadraticPoly_iff_sq hw).mpr (Or.inl rfl)
    have hre₁ := (hall z₁ z₁ (isInducedHFixedPair_iff.mpr ⟨hz₁, hz₁⟩)).1
    have hm₁ : hMultiplierLeft (quadraticPoly c).eval z₁ = 1 + w := by
      rw [hMultiplierLeft_quadraticPoly]; simp only [z₁]; ring
    rw [hm₁, Complex.add_re, Complex.one_re] at hre₁
    have hw_re : w.re = 0 := by linarith
    have him_eq := congrArg Complex.im hw
    have hre_eq := congrArg Complex.re hw
    simp [sq, hw_re] at him_eq hre_eq
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg w.im]
  · rintro ⟨him, hre⟩
    have hnonneg : 0 ≤ 4 * c.re - 1 := by linarith
    let w : ℂ := ((Real.sqrt (4 * c.re - 1) : ℝ) : ℂ) * Complex.I
    have hw : w ^ 2 = 1 - 4 * c := by
      apply Complex.ext
      · simp [w, sq, Real.mul_self_sqrt hnonneg]
      · simp [w, sq, him]
    have hw_re : w.re = 0 := by simp [w]
    intro μ ω hp
    rcases isInducedHFixedPair_iff.mp hp with ⟨hμ, hω⟩
    have hmul_re : ∀ z : ℂ, Function.IsFixedPt (quadraticPoly c).eval z →
        (2 * z).re = 1 := fun z hz ↦ by
      rcases (isFixedPt_quadraticPoly_iff_sq hw).mp hz with rfl | rfl
      · have h2 : (2 : ℂ) * ((1 + w) / 2) = 1 + w := by ring
        rw [h2, Complex.add_re, Complex.one_re, hw_re, add_zero]
      · have h2 : (2 : ℂ) * ((1 - w) / 2) = 1 - w := by ring
        rw [h2, Complex.sub_re, Complex.one_re, hw_re, sub_zero]
    rw [hMultiplierLeft_quadraticPoly, hMultiplierRight_quadraticPoly]
    exact ⟨hmul_re μ hμ, hmul_re ω hω⟩

/-- For `c ≠ 1 / 4`, every induced $\mathfrak{h}$-fixed pair of `quadraticPoly c` has multiplier
real parts equal to `1` if and only if `c.im = 0 ∧ 1 / 4 < c.re`. -/
theorem forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff_of_ne {c : ℂ} (hc : c ≠ 1 / 4) :
    (∀ μ ω : ℂ,
      IsInducedHFixedPair (quadraticPoly c).eval (quadraticPoly c).eval μ ω →
        (hMultiplierLeft (quadraticPoly c).eval μ).re = 1 ∧
        (hMultiplierRight (quadraticPoly c).eval ω).re = 1) ↔
      c.im = 0 ∧ 1 / 4 < c.re := by
  rw [forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff]
  refine ⟨fun ⟨him, hle⟩ ↦ ⟨him, hle.lt_of_ne' fun hre_eq ↦ hc ?_⟩,
    fun ⟨him, hlt⟩ ↦ ⟨him, hlt.le⟩⟩
  apply Complex.ext
  · simpa using hre_eq
  · simpa using him

/-- Real-parameter characterization (`r ≠ 1 / 4`): every induced $\mathfrak{h}$-fixed pair of
`quadraticPoly (r : ℂ)` has multiplier real parts equal to `1` iff `1 / 4 < r`. -/
theorem forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff_of_ne {r : ℝ}
    (hr : r ≠ 1 / 4) :
    (∀ μ ω : ℂ,
      IsInducedHFixedPair (quadraticPoly (r : ℂ)).eval
        (quadraticPoly (r : ℂ)).eval μ ω →
        (hMultiplierLeft (quadraticPoly (r : ℂ)).eval μ).re = 1 ∧
        (hMultiplierRight (quadraticPoly (r : ℂ)).eval ω).re = 1) ↔
      1 / 4 < r := by
  have hc : (r : ℂ) ≠ 1 / 4 := fun h ↦ hr (by
    have hre := congrArg Complex.re h; norm_num at hre; exact hre)
  rw [forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff_of_ne hc]
  simp

/-- Unrestricted real-parameter characterization: every induced $\mathfrak{h}$-fixed pair of
`quadraticPoly (r : ℂ)` has multiplier real parts equal to `1` iff `1 / 4 ≤ r`. -/
theorem forall_isInducedHFixedPair_re_hMultiplier_ofReal_eq_one_iff (r : ℝ) :
    (∀ μ ω : ℂ,
      IsInducedHFixedPair (quadraticPoly (r : ℂ)).eval
        (quadraticPoly (r : ℂ)).eval μ ω →
        (hMultiplierLeft (quadraticPoly (r : ℂ)).eval μ).re = 1 ∧
        (hMultiplierRight (quadraticPoly (r : ℂ)).eval ω).re = 1) ↔
      1 / 4 ≤ r := by
  rw [forall_isInducedHFixedPair_re_hMultiplier_eq_one_iff]
  simp

end QuadraticHarmonicClassification

/-! ### 3. Counterexample Witnesses for Unrestricted vs. Induced $\mathfrak{h}$-Fixed Points -/

section QuadraticCounterexamples

/-- For every parameter `c : ℂ` and every `μ : ℂ`, there exists `ω : ℂ` such that `(μ, ω)` is a
finite $\mathfrak{h}$-fixed pair for `quadraticPoly c`. -/
theorem exists_isFiniteHFixedPair_quadraticPoly (c μ : ℂ) :
    ∃ ω : ℂ, IsFiniteHFixedPair (quadraticPoly c).eval (quadraticPoly c).eval μ ω := by
  let d : ℂ := c + conj (μ ^ 2 + c) - conj μ
  obtain ⟨w, hw⟩ := exists_sq_eq (1 - 4 * d)
  refine ⟨(1 + w) / 2, ?_⟩
  rw [isFiniteHFixedPair_iff, eval_quadraticPoly, eval_quadraticPoly, quadraticMap_def,
    quadraticMap_def]
  have hω : ((1 + w) / 2) ^ 2 + c - (1 + w) / 2 = conj μ - conj (μ ^ 2 + c) := by
    dsimp only [d] at hw
    linear_combination hw / 4
  have hcω := congrArg (starRingEnd ℂ) hω
  simp only [map_sub, Complex.conj_conj] at hcω
  linear_combination -hcω

/-- At `c = 1 / 4`, every complex number `ζ : ℂ` is a finite $\mathfrak{h}$-fixed point of
`quadraticPoly (1 / 4)`, refuting uniqueness under the unrestricted definition. -/
theorem isFiniteHFixedPt_quadraticPoly_quarter_all (ζ : ℂ) :
    IsFiniteHFixedPt (quadraticPoly (1 / 4)).eval (quadraticPoly (1 / 4)).eval ζ := by
  let t : ℂ := (ζ - 1) / (1 + Complex.I)
  let μ : ℂ := 1 / 2 + t
  let ω : ℂ := 1 / 2 - Complex.I * conj t
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0; simp at hr
  rw [isFiniteHFixedPt_iff]
  refine ⟨μ, ω, ?_, ?_⟩
  · have hsum : μ + conj ω = 1 + (1 + Complex.I) * t := by
      simp only [μ, ω, map_sub, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
        Complex.conj_conj]
      ring
    rw [hsum]
    simp only [t]
    field_simp [h1I]
    ring
  · rw [isFiniteHFixedPair_iff_sub_add_conj_sub_eq_zero, eval_quadraticPoly, eval_quadraticPoly,
      quadraticMap_def, quadraticMap_def]
    have hμ : μ - (μ ^ 2 + 1 / 4) = -t ^ 2 := by simp only [μ]; ring
    have hω : ω - (ω ^ 2 + 1 / 4) = -(Complex.I * conj t) ^ 2 := by simp only [ω]; ring
    rw [hμ, hω]
    simp [mul_pow]

/-- Explicit Gaussian rational counterexample at `c = 1 / 4`: `(μ, ω) = (3 / 2, 1 / 2 - i)` is a
finite $\mathfrak{h}$-fixed pair giving $\zeta = 2 + i \neq 1$ and left multiplier real part
`3 ≠ 1`. -/
theorem isFiniteHFixedPair_quadraticPoly_quarter_counterexample :
    IsFiniteHFixedPair (quadraticPoly (1 / 4)).eval
      (quadraticPoly (1 / 4)).eval (3 / 2) (1 / 2 - Complex.I) ∧
    (3 / 2 : ℂ) + conj (1 / 2 - Complex.I) = 2 + Complex.I ∧
    IsFiniteHFixedPt (quadraticPoly (1 / 4)).eval
      (quadraticPoly (1 / 4)).eval (2 + Complex.I) ∧
    (2 : ℂ) + Complex.I ≠ 1 ∧
    (hMultiplierLeft (quadraticPoly (1 / 4)).eval (3 / 2)).re = 3 := by
  have hp : IsFiniteHFixedPair (quadraticPoly (1 / 4)).eval
      (quadraticPoly (1 / 4)).eval (3 / 2) (1 / 2 - Complex.I) := by
    rw [isFiniteHFixedPair_iff, eval_quadraticPoly, eval_quadraticPoly, quadraticMap_def,
      quadraticMap_def]
    simp only [map_sub, map_add, map_div₀, map_pow, map_one, map_ofNat, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  have hζ : (3 / 2 : ℂ) + conj (1 / 2 - Complex.I) = 2 + Complex.I := by
    simp only [map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]; ring
  refine ⟨hp, hζ, isFiniteHFixedPt_iff.mpr ⟨3 / 2, 1 / 2 - Complex.I, hζ.symm, hp⟩, ?_, ?_⟩
  · intro h; have hi := congrArg Complex.im h; norm_num at hi
  · rw [hMultiplierLeft_quadraticPoly]; norm_num

/-- Explicit Gaussian rational counterexample at `c = 7 / 4 > 1 / 4`:
`(μ, ω) = (3 / 2, 1 / 2 - 2 i)` is a finite $\mathfrak{h}$-fixed pair for
`quadraticPoly (7 / 4)` with left multiplier real part `3 ≠ 1`. -/
theorem isFiniteHFixedPair_quadraticPoly_seven_quarters_counterexample :
    IsFiniteHFixedPair (quadraticPoly (7 / 4)).eval
      (quadraticPoly (7 / 4)).eval (3 / 2) (1 / 2 - 2 * Complex.I) ∧
    (hMultiplierLeft (quadraticPoly (7 / 4)).eval (3 / 2)).re = 3 ∧
    (hMultiplierLeft (quadraticPoly (7 / 4)).eval (3 / 2)).re ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isFiniteHFixedPair_iff, eval_quadraticPoly, eval_quadraticPoly, quadraticMap_def,
      quadraticMap_def]
    simp only [map_sub, map_add, map_div₀, map_mul, map_pow, map_one, map_ofNat, Complex.conj_I]
    ring_nf; rw [Complex.I_sq]; ring
  · rw [hMultiplierLeft_quadraticPoly]; norm_num
  · rw [hMultiplierLeft_quadraticPoly]; norm_num

/-- Universal refutation under `IsFiniteHFixedPair`: for every `c : ℂ`, there exists a finite
$\mathfrak{h}$-fixed pair `(μ, ω)` of `quadraticPoly c` whose left multiplier does not have real
part `1`. -/
theorem not_forall_isFiniteHFixedPair_re_hMultiplierLeft_eq_one (c : ℂ) :
    ¬ (∀ μ ω : ℂ,
      IsFiniteHFixedPair (quadraticPoly c).eval (quadraticPoly c).eval μ ω →
        (hMultiplierLeft (quadraticPoly c).eval μ).re = 1) := by
  intro hall
  obtain ⟨ω, hω⟩ := exists_isFiniteHFixedPair_quadraticPoly c 1
  have h1 := hall 1 ω hω
  rw [hMultiplierLeft_quadraticPoly] at h1
  norm_num at h1

/-- At `c = 0 ≠ 1 / 4`, the induced $\mathfrak{h}$-fixed point set of `quadraticPoly 0` is
`{0, 1, 2}`, which has cardinality `3 ≠ 2`. -/
theorem setOf_isInducedHFixedPt_quadraticPoly_zero :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly 0).eval (quadraticPoly 0).eval ζ} =
      {0, 1, 2} ∧
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly 0).eval (quadraticPoly 0).eval ζ}.ncard = 3 := by
  refine ⟨?_, ?_⟩
  · rw [setOf_isInducedHFixedPt_eq_four_sums (w := 1) (by norm_num)]
    ext z; simp only [map_one, sub_self, zero_div, add_zero, sub_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> norm_num
    · rintro (rfl | rfl | rfl)
      · right; left; norm_num
      · right; right; left; rfl
      · left; norm_num
  · exact (ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero (by norm_num) (by simp)).2

/-- At `c = 5 / 4 > 1 / 4`, the induced $\mathfrak{h}$-fixed point set of `quadraticPoly (5 / 4)` is
`{1, 1 + 2 i, 1 - 2 i}`, which has cardinality `3 ≠ 2`. -/
theorem setOf_isInducedHFixedPt_quadraticPoly_five_quarters :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly (5 / 4)).eval (quadraticPoly (5 / 4)).eval ζ} =
      {1, 1 + 2 * Complex.I, 1 - 2 * Complex.I} ∧
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly (5 / 4)).eval (quadraticPoly (5 / 4)).eval ζ}.ncard = 3 := by
  have hw : (2 * Complex.I) ^ 2 = 1 - 4 * (5 / 4 : ℂ) := by
    rw [mul_pow, Complex.I_sq]; norm_num
  refine ⟨?_,
    (ncard_isInducedHFixedPt_quadraticPoly_of_im_eq_zero (by norm_num) (by norm_num)).2⟩
  rw [setOf_isInducedHFixedPt_eq_four_sums hw]
  have hsum : 2 * Complex.I + conj (2 * Complex.I) = 0 := by simp [map_ofNat]
  have hdiff : (2 * Complex.I - conj (2 * Complex.I)) / 2 = 2 * Complex.I := by
    simp only [map_mul, map_ofNat, Complex.conj_I]; ring
  rw [hsum, zero_div, add_zero, sub_zero, hdiff]
  ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- At `c = i`, the induced $\mathfrak{h}$-fixed point set of `quadraticPoly i` has cardinality
`4 ≠ 2`. -/
theorem ncard_isInducedHFixedPt_quadraticPoly_I :
    {ζ : ℂ |
      IsInducedHFixedPt (quadraticPoly Complex.I).eval (quadraticPoly Complex.I).eval ζ}.ncard =
      4 :=
  (ncard_isInducedHFixedPt_quadraticPoly_of_im_ne_zero (by simp)).2

end QuadraticCounterexamples

end Papers.arxiv_2507_18414
end
