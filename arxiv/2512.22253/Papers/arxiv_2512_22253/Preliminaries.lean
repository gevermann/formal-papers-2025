module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayaz Daraby, Asghar Rahimi, Hasan
   Haddadzadeh, "A New Class of Fuzzy Inner Products and Fuzzy Norms over Ordered Intervals",
   arXiv:2512.22253 (v1), https://arxiv.org/abs/2512.22253. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2512_22253.Defs
public import PaperLib.Analysis.NormedSpace.QuasiBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Fuzzy Sets, Inner Product Spaces, and Quasinorms

This module records the classical inner product space inequalities from Section 2 of
`arXiv:2512.22253v1` (Bessel's inequality, the parallelogram law, the Cauchy--Schwarz inequality,
and the real polarization identity) on Mathlib's `InnerProductSpace`, instantiates `IsQuasinorm`
(imported from `Papers.«arxiv-2512.22253».Defs`) on standard normed spaces, bridges `IsQuasinorm`
with `NormedSpace.IsQuasiNormFun`, and constructs a `NormedAddCommGroup` from a quasinorm with
modulus `M = 1`.

Note on inner product linearity convention: while Definition 2.1 in `ASLY.tex` (lines 196--209)
uses linearity in the first argument and Mathlib's `InnerProductSpace` uses linearity in the second
argument, every identity and inequality in the paper depends only on `|⟪x, y⟫|`, `⟪x, x⟫`,
`⟪x, y⟫ = 0`, or real inner products `⟪x, y⟫_ℝ`, all of which are invariant under conjugation.

## Main declarations

- `Papers.«arxiv-2512.22253».bessel_inequality`: Bessel's inequality and square-summability for
  orthonormal sequences.
- `Papers.«arxiv-2512.22253».parallelogram_rule`: the parallelogram identity in inner product
  spaces.
- `Papers.«arxiv-2512.22253».cauchy_schwarz_inequality`: the Cauchy--Schwarz inequality.
- `Papers.«arxiv-2512.22253».real_polarization_identity`: recovery of a real inner product from
  its induced norm.
- `Papers.«arxiv-2512.22253».norm_isQuasinorm`: every normed space yields an `IsQuasinorm`.
- `Papers.«arxiv-2512.22253».isQuasinorm_euclideanR2_witness`: non-degenerate witness for
  `IsQuasinorm` on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2512.22253».isQuasinorm_iff_exists_isQuasiNormFun`: equivalence between
  `IsQuasinorm X q` and `∃ K : ℝ, NormedSpace.IsQuasiNormFun ℝ K q`.
- `Papers.«arxiv-2512.22253».IsQuasinorm.zero`, `Papers.«arxiv-2512.22253».IsQuasinorm.neg`:
  vanishing at `0` and negation invariance of a quasinorm.
- `Papers.«arxiv-2512.22253».normedAddCommGroupOfQuasinormOne`,
  `Papers.«arxiv-2512.22253».normedAddCommGroupOfQuasinormOne_norm`: genuine `NormedAddCommGroup`
  structure induced by a quasinorm satisfying the triangle inequality (`M = 1`).

## Source correspondence

- Section 2 (`ASLY.tex`, lines 190--260): `\label{def:inner-product}`,
  `\label{ineq:Bessel's Inequality}`, `\label{prop:Parallelgram Rule}`,
  `\label{Cauchy--Schwarz Inequality}`, `\label{thm:PolarizationIdentity}`, and the quasinorm
  definition (Foralewski 2024), including the `M = 1` norm specialization (line 259).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_22253

open scoped InnerProductSpace

/-- Bessel's inequality: for an orthonormal sequence `(eᵢ)` in a real or complex inner product
space `X` and any `x ∈ X`, the series `∑' i, ‖⟪x, e i⟫‖ ^ 2` is summable and bounded above by
`‖x‖ ^ 2`. -/
theorem bessel_inequality {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] {e : ℕ → X} (he : Orthonormal 𝕜 e) (x : X) :
    Summable (fun i : ℕ ↦ ‖⟪x, e i⟫_𝕜‖ ^ 2) ∧ ∑' i : ℕ, ‖⟪x, e i⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h : (fun i : ℕ ↦ ‖⟪x, e i⟫_𝕜‖ ^ 2) = fun i : ℕ ↦ ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
    ext i
    rw [norm_inner_symm]
  rw [h]
  exact ⟨he.inner_products_summable x, he.tsum_inner_products_le x⟩

/-- The parallelogram identity in a real or complex inner product space:
`‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2`. -/
theorem parallelogram_rule {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (x y : X) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := parallelogram_law_with_norm 𝕜 x y
  linarith

/-- The Cauchy--Schwarz inequality in a real or complex inner product space:
`‖⟪x, y⟫‖ ≤ ‖x‖ * ‖y‖`. -/
theorem cauchy_schwarz_inequality {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (x y : X) :
    ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ * ‖y‖ :=
  norm_inner_le_norm x y

/-- The polarization identity in a real inner product space:
`⟪x, y⟫_ℝ = (1 / 4) * (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2)`. -/
theorem real_polarization_identity {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x y : X) :
    ⟪x, y⟫_ℝ = (1 / 4 : ℝ) * (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) := by
  have hadd : ‖x + y‖ ^ 2 = ⟪x, x⟫_ℝ + 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact real_inner_add_add_self x y
  have hsub : ‖x - y‖ ^ 2 = ⟪x, x⟫_ℝ - 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact real_inner_sub_sub_self x y
  linarith

/-- Every standard norm on a real normed space is a quasinorm with modulus `M = 1`. -/
theorem norm_isQuasinorm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsQuasinorm X (fun x : X ↦ ‖x‖) where
  nonneg x := norm_nonneg x
  eq_zero_iff x := norm_eq_zero
  smul_eq a x := norm_smul a x
  quasi_triangle := ⟨1, zero_lt_one, fun x y ↦ by simpa using norm_add_le x y⟩

/-- Non-degenerate instantiation of `IsQuasinorm` on `EuclideanSpace ℝ (Fin 2)` together with a
unit vector witness. -/
theorem isQuasinorm_euclideanR2_witness :
    IsQuasinorm (EuclideanSpace ℝ (Fin 2)) (fun x ↦ ‖x‖) ∧
      ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
  ⟨norm_isQuasinorm (EuclideanSpace ℝ (Fin 2)), by simp⟩

/-- A real vector space functional `q : X → ℝ` satisfies `IsQuasinorm X q` if and only if it is
a `K`-quasi-norm (`NormedSpace.IsQuasiNormFun ℝ K q`) for some modulus `K : ℝ`. -/
theorem isQuasinorm_iff_exists_isQuasiNormFun (X : Type*) [AddCommGroup X] [Module ℝ X]
    (q : X → ℝ) :
    IsQuasinorm X q ↔ ∃ K : ℝ, NormedSpace.IsQuasiNormFun ℝ K q := by
  constructor
  · intro hq
    by_cases hne : ∃ x : X, x ≠ 0
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨M, _, hM⟩ := hq.quasi_triangle
      have hqx_pos : 0 < q x :=
        lt_of_le_of_ne (hq.nonneg x) (Ne.symm (mt (hq.eq_zero_iff x).mp hx))
      have hq0 : q 0 = 0 := (hq.eq_zero_iff 0).mpr rfl
      have htri : q x ≤ M * q x := by
        simpa [add_zero, hq0] using hM x 0
      have h1M : 1 ≤ M := by nlinarith
      exact ⟨M, h1M, hq.nonneg, hq.eq_zero_iff,
        fun a f ↦ by simpa [Real.norm_eq_abs] using hq.smul_eq a f, hM⟩
    · simp only [not_exists, ne_eq, not_not] at hne
      refine ⟨1, le_rfl, hq.nonneg, hq.eq_zero_iff,
        fun a f ↦ by simpa [Real.norm_eq_abs] using hq.smul_eq a f, fun f g ↦ ?_⟩
      have hq0 : q 0 = 0 := (hq.eq_zero_iff 0).mpr rfl
      simp [hne f, hne g, hq0]
  · rintro ⟨K, hK⟩
    exact
      { nonneg := hK.nonneg
        eq_zero_iff := hK.eq_zero_iff
        smul_eq := fun a f ↦ by simpa [Real.norm_eq_abs] using hK.smul a f
        quasi_triangle := ⟨K, hK.pos, hK.add_le⟩ }

/-- Every quasinorm vanishes at `0`. -/
lemma IsQuasinorm.zero {X : Type*} [AddCommGroup X] [Module ℝ X] {q : X → ℝ}
    (hq : IsQuasinorm X q) : q 0 = 0 :=
  (hq.eq_zero_iff 0).mpr rfl

/-- Every quasinorm is invariant under negation: `q (-f) = q f`. -/
lemma IsQuasinorm.neg {X : Type*} [AddCommGroup X] [Module ℝ X] {q : X → ℝ}
    (hq : IsQuasinorm X q) (f : X) : q (-f) = q f := by
  rw [← neg_one_smul ℝ f, hq.smul_eq, abs_neg, abs_one, one_mul]

@[instance_reducible]
private def quasinormNorm (X : Type*) (q : X → ℝ) : Norm X :=
  ⟨q⟩

private theorem quasinormOneCore {X : Type*} [AddCommGroup X] [Module ℝ X] {q : X → ℝ}
    (hq : IsQuasinorm X q) (h1 : ∀ f g : X, q (f + g) ≤ q f + q g) :
    @NormedSpace.Core ℝ X _ _ _ (quasinormNorm X q) :=
  @NormedSpace.Core.mk ℝ X _ _ _ (quasinormNorm X q)
    (@SeminormedSpace.Core.mk ℝ X _ _ (quasinormNorm X q) _
      hq.nonneg
      (fun a f ↦ show q (a • f) = ‖a‖ * q f by
        simpa [Real.norm_eq_abs] using hq.smul_eq a f)
      h1)
    hq.eq_zero_iff

/-- A quasinorm with triangle constant `M = 1` (`q (f + g) ≤ q f + q g`) induces a genuine
`NormedAddCommGroup` structure on `X` whose norm is `q` and whose addition agrees with the
underlying `AddCommGroup X` instance. -/
@[instance_reducible]
noncomputable def normedAddCommGroupOfQuasinormOne (X : Type*) [AddCommGroup X] [Module ℝ X]
    (q : X → ℝ) (hq : IsQuasinorm X q) (h1 : ∀ f g : X, q (f + g) ≤ q f + q g) :
    NormedAddCommGroup X :=
  @NormedAddCommGroup.ofCore ℝ X _ _ _ (quasinormNorm X q) (quasinormOneCore hq h1)

/-- The norm of `normedAddCommGroupOfQuasinormOne X q hq h1` agrees pointwise with `q`. -/
lemma normedAddCommGroupOfQuasinormOne_norm (X : Type*) [AddCommGroup X] [Module ℝ X]
    (q : X → ℝ) (hq : IsQuasinorm X q) (h1 : ∀ f g : X, q (f + g) ≤ q f + q g) (f : X) :
    @norm X (normedAddCommGroupOfQuasinormOne X q hq h1).toNorm f = q f := by
  rfl

end Papers.arxiv_2512_22253
