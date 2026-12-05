module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Gan Yao, "Optimal Hypercontractivity and Log--Sobolev
inequalities on Cyclic Groups \mathbb{Z}_{m\cdot 2^k}", arXiv:2512.03489 (v1),
https://arxiv.org/abs/2512.03489. Original paper copyright (c) 2025 Gan Yao,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2512_03489.BaseCaseFour
public import Papers.arxiv_2512_03489.BaseCaseSix
public import Papers.arxiv_2512_03489.FourierKKT

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Base-Case Log–Sobolev Inequalities on $\mathbb{Z}_4$ and $\mathbb{Z}_6$

This module bridges the nonlinear KKT nonexistence theorems for `ZMod 4` (`BaseCaseFour`) and
`ZMod 6` (`BaseCaseSix`) with the Fourier–Dirichlet and $\mu$-absorbed KKT framework
(`FourierKKT`) in `namespace Papers.«arxiv-2512.03489»`, establishing the cyclic Log–Sobolev
inequalities for both the modified weights `phi4`, `phi6` and the standard word-length weights
`wordLength 4`, `wordLength 6` under standard Lean axioms.

## Main declarations

- **Weight monotonicity of Dirichlet quadratic forms**:
  `dirichletQuad_mono_weight`, `dirichletMatrixReal_mono_weight`.
- **Base case `n = 4` (`phi4` and `wordLength 4`)**:
  `phi4_eq_ite_wordLength`, `phi4_le_wordLength`, `dirichletMatrixReal_phi4`,
  `dirichletMatrix_phi4`, `hasKKTAbsorbedSol_phi4Mat_iff`,
  `not_exists_hasKKTAbsorbedSol_phi4Mat`, `vecEntropy_le_phi4`, `lsi_phi4`, `lsi_phi4_real`,
  `vecEntropy_le_wordLength_four`, `lsi_wordLength_four`, `lsi_wordLength_four_real`.
- **Base case `n = 6` (`phi6` and `wordLength 6`)**:
  `phi6_eq_ite_wordLength`, `phi6_le_wordLength`, `dirichletMatrixReal_phi6`,
  `dirichletMatrix_phi6`, `hasKKTAbsorbedSol_phi6Mat_iff`,
  `not_exists_hasKKTAbsorbedSol_phi6Mat`, `vecEntropy_le_phi6`, `lsi_phi6`, `lsi_phi6_real`,
  `vecEntropy_le_wordLength_six`, `lsi_wordLength_six`, `lsi_wordLength_six_real`.

## Source correspondence

- `LSI_on_a_tower_of_Z_n.tex` (`arXiv:2512.03489v1`), Section 3
  (`\label{Sec: Log Sobolev inequality n=4 and n=6}`):
  - Pointwise weight monotonicity (line 365): `dirichletQuad_mono_weight`,
    `dirichletMatrixReal_mono_weight`, `phi4_le_wordLength`, `phi6_le_wordLength`.
  - `\label{Thm: Log Sobolev inequality n=4}` (lines 333–347, 609–684):
    `dirichletMatrixReal_phi4`, `dirichletMatrix_phi4`, `hasKKTAbsorbedSol_phi4Mat_iff`,
    `not_exists_hasKKTAbsorbedSol_phi4Mat`, `vecEntropy_le_phi4`, `lsi_phi4`, `lsi_phi4_real`,
    and word-length corollaries `vecEntropy_le_wordLength_four`, `lsi_wordLength_four`,
    `lsi_wordLength_four_real`.
  - `\label{Thm: Log Sobolev inequality n=6}` (lines 349–405, 605–607):
    `dirichletMatrixReal_phi6`, `dirichletMatrix_phi6`, `hasKKTAbsorbedSol_phi6Mat_iff`,
    `not_exists_hasKKTAbsorbedSol_phi6Mat`, `vecEntropy_le_phi6`, `lsi_phi6`, `lsi_phi6_real`,
    and word-length corollaries `vecEntropy_le_wordLength_six`, `lsi_wordLength_six`,
    `lsi_wordLength_six_real`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix ZMod

namespace Papers.arxiv_2512_03489

/-! ### 1. General weight monotonicity for cyclic Dirichlet forms -/

section WeightMonotonicity

/-- Pointwise domination `γ₁ ≤ γ₂` of Fourier multiplier weights implies domination of the
associated complex Hermitian Dirichlet quadratic forms on real vectors. -/
theorem dirichletQuad_mono_weight {n : ℕ} [NeZero n] {γ₁ γ₂ : ZMod n → ℝ}
    (hle : ∀ k, γ₁ k ≤ γ₂ k) (lam : ZMod n → ℝ) :
    (star (Complex.ofReal ∘ lam) ⬝ᵥ (dirichletMatrix γ₁ *ᵥ (Complex.ofReal ∘ lam))).re ≤
      (star (Complex.ofReal ∘ lam) ⬝ᵥ (dirichletMatrix γ₂ *ᵥ (Complex.ofReal ∘ lam))).re := by
  rw [dirichletQuad_eq_dft, dirichletQuad_eq_dft]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hle k) (sq_nonneg _))
    (sq_nonneg _)

/-- Pointwise domination `γ₁ ≤ γ₂` of Fourier multiplier weights implies domination of the
associated real Dirichlet quadratic forms on `ZMod n → ℝ`. -/
theorem dirichletMatrixReal_mono_weight {n : ℕ} [NeZero n] {γ₁ γ₂ : ZMod n → ℝ}
    (hle : ∀ k, γ₁ k ≤ γ₂ k) (lam : ZMod n → ℝ) :
    lam ⬝ᵥ (dirichletMatrixReal γ₁ *ᵥ lam) ≤ lam ⬝ᵥ (dirichletMatrixReal γ₂ *ᵥ lam) := by
  rw [← dotProduct_dirichletMatrixReal_eq, ← dotProduct_dirichletMatrixReal_eq]
  exact dirichletQuad_mono_weight hle lam

end WeightMonotonicity

/-! ### 2. Base case `n = 4`: modified weight `phi4` and word length `wordLength 4` -/

section BaseCaseFourBridge

/-- Expresses `phi4` on `ZMod 4` as a single-point modification of `wordLength 4` at `2`. -/
theorem phi4_eq_ite_wordLength (j : ZMod 4) :
    phi4 j = if j = 2 then 8 / 5 else wordLength 4 j := by
  rw [phi4_apply, wordLength_apply]
  norm_num

/-- Pointwise domination `phi4 j ≤ wordLength 4 j` on `ZMod 4`. -/
theorem phi4_le_wordLength (j : ZMod 4) : phi4 j ≤ wordLength 4 j := by
  rw [phi4_eq_ite_wordLength]
  split_ifs with hj
  · subst hj
    rw [wordLength_apply, show (2 : ZMod 4).val = 2 by decide]
    norm_num
  · exact le_rfl

private lemma cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two, neg_zero]

private lemma zmod4_cases {P : ZMod 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ a : ZMod 4, P a := by
  intro a; fin_cases a <;> first | exact h0 | exact h1 | exact h2 | exact h3

private lemma cos_zmod4 (a : ZMod 4) :
    Real.cos (2 * Real.pi * (a.val : ℝ) / 4) =
      if a.val = 0 then 1 else if a.val = 2 then -1 else 0 := by
  have hv : (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧
      (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := by decide
  revert a
  refine zmod4_cases ?_ ?_ ?_ ?_
  · simp [hv.1]
  · simp only [hv.2.1]; norm_num
    rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · simp only [hv.2.2.1]; norm_num
    rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring, Real.cos_pi]
  · simp only [hv.2.2.2]; norm_num
    rw [show 2 * Real.pi * 3 / 4 = 3 * Real.pi / 2 by ring, cos_three_pi_div_two]

private noncomputable def c4 (d : ZMod 4) : ℝ :=
  (4 : ℝ)⁻¹ ^ 2 * ∑ k : ZMod 4, phi4 k * Real.cos (2 * Real.pi * ((k * d).val : ℝ) / 4)

private lemma c4_eval (d : ZMod 4) :
    c4 d = if d.val = 0 then 9 / 40 else if d.val = 2 then -(1 / 40) else -(1 / 10) := by
  have hsum :
      c4 d = (4 : ℝ)⁻¹ ^ 2 *
        (phi4 0 * Real.cos (2 * Real.pi * (((0 : ZMod 4) * d).val : ℝ) / 4) +
          phi4 1 * Real.cos (2 * Real.pi * (((1 : ZMod 4) * d).val : ℝ) / 4) +
          phi4 2 * Real.cos (2 * Real.pi * (((2 : ZMod 4) * d).val : ℝ) / 4) +
          phi4 3 * Real.cos (2 * Real.pi * (((3 : ZMod 4) * d).val : ℝ) / 4)) := by
    dsimp only [c4]
    congr 1
    exact Fin.sum_univ_four fun k : ZMod 4 ↦
      phi4 k * Real.cos (2 * Real.pi * ((k * d).val : ℝ) / 4)
  have hv : (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧
      (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := by decide
  rw [hsum, phi4_zero, phi4_one, phi4_two, phi4_three]
  clear hsum
  simp only [cos_zmod4]
  simp only [ZMod.val_mul]
  revert d
  refine zmod4_cases ?_ ?_ ?_ ?_ <;>
    norm_num [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]

/-- Identifies the real Dirichlet matrix of `phi4` with the explicit `4 × 4` matrix `phi4Mat`. -/
theorem dirichletMatrixReal_phi4 : dirichletMatrixReal phi4 = phi4Mat := by
  ext j l
  rw [dirichletMatrixReal_apply, phi4Mat_apply]
  change c4 (j - l) = _
  rw [c4_eval]
  have h0 : (j - l).val = 0 ↔ j = l := (ZMod.val_eq_zero (j - l)).trans sub_eq_zero
  have h2 : (j - l).val = 2 ↔ l = j + 2 := by
    have hv2 : (j - l).val = 2 ↔ j - l = 2 := by
      rw [show (2 : ℕ) = (2 : ZMod 4).val by decide, (ZMod.val_injective 4).eq_iff]
    rw [hv2]
    constructor <;> intro h
    · calc
        l = j - (j - l) := (sub_sub_cancel j l).symm
        _ = j - 2 := by rw [h]
        _ = j + 2 := by rw [sub_eq_add_neg, show -(2 : ZMod 4) = 2 by decide]
    · subst h
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, show -(2 : ZMod 4) = 2 by decide]
  simp only [h0, h2]

/-- Identifies the complex Dirichlet matrix of `phi4` with the complexification of `phi4Mat`. -/
theorem dirichletMatrix_phi4 : dirichletMatrix phi4 = phi4Mat.map Complex.ofReal := by
  rw [dirichletMatrix_eq_map_of_even phi4_even, dirichletMatrixReal_phi4]

/-- Equivalence between the general $\mu$-absorbed KKT system for `phi4Mat` and `IsFourKKTSol`. -/
theorem hasKKTAbsorbedSol_phi4Mat_iff (lam nu : ZMod 4 → ℝ) :
    HasKKTAbsorbedSol phi4Mat lam nu ↔ IsFourKKTSol lam nu := by
  rw [hasKKTAbsorbedSol_iff, isFourKKTSol_iff]
  have hstat :
      (∀ j : ZMod 4,
        4 * (phi4Mat *ᵥ lam) j - (4 / (4 : ℝ)) * (lam j * Real.log (lam j)) - nu j = 0) ↔
      (∀ j : ZMod 4,
        -(lam j * Real.log (lam j)) +
          ((9 / 10 : ℝ) * lam j - (2 / 5) * (lam (j + 1) + lam (j - 1)) -
            (1 / 10) * lam (j + 2)) - nu j = 0) := by
    refine forall_congr' fun j ↦ ?_
    rw [four_mul_phi4Mat_mulVec]
    constructor <;> intro h <;> linarith
  have hcast : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [hcast, hstat]
  tauto

/-- The $\mu$-absorbed KKT system associated with `phi4Mat` admits no solution. -/
theorem not_exists_hasKKTAbsorbedSol_phi4Mat :
    ¬ ∃ lam nu, HasKKTAbsorbedSol phi4Mat lam nu := by
  rintro ⟨lam, nu, h⟩
  exact not_exists_isFourKKTSol ⟨lam, nu, (hasKKTAbsorbedSol_phi4Mat_iff lam nu).mp h⟩

/-- Vector-entropy Log–Sobolev inequality on `ZMod 4` for the modified weight `phi4`. -/
theorem vecEntropy_le_phi4 (lam : ZMod 4 → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy 4 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal phi4 *ᵥ lam)) := by
  rw [dirichletMatrixReal_phi4]
  exact vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol
    isSymm_phi4Mat not_exists_hasKKTAbsorbedSol_phi4Mat lam hlam

/-- Cyclic Log–Sobolev inequality on `ZMod 4` with modified weight `phi4` in complex
Fourier-multiplier inner-product form. -/
theorem lsi_phi4 (f : ZMod 4 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2 * Real.log (f x ^ 2) -
        ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) *
          Real.log ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) ≤
      2 * (∑ x : ZMod 4, (4 : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier phi4 (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le phi4).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_phi4 lam hlam

/-- Cyclic Log–Sobolev inequality on `ZMod 4` with modified weight `phi4` in real `l2Inner`
form against the uniform measure. -/
theorem lsi_phi4_real (f : ZMod 4 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2 * Real.log (f x ^ 2) -
        ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) *
          Real.log ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (fun _ : ZMod 4 ↦ (4 : ℝ)⁻¹) f
        (fun x ↦ (fourierMultiplier phi4 (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real phi4).mpr vecEntropy_le_phi4 f hf

/-- Vector-entropy Log–Sobolev inequality on `ZMod 4` for the standard word-length weight
`wordLength 4`. -/
theorem vecEntropy_le_wordLength_four (lam : ZMod 4 → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy 4 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength 4) *ᵥ lam)) :=
  (vecEntropy_le_phi4 lam hlam).trans
    (mul_le_mul_of_nonneg_left (dirichletMatrixReal_mono_weight phi4_le_wordLength lam)
      (by norm_num))

/-- Cyclic Log–Sobolev inequality on `ZMod 4` for the standard word-length weight `wordLength 4`
in complex Fourier-multiplier inner-product form. -/
theorem lsi_wordLength_four (f : ZMod 4 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2 * Real.log (f x ^ 2) -
        ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) *
          Real.log ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) ≤
      2 * (∑ x : ZMod 4, (4 : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier (wordLength 4) (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le (wordLength 4)).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_four lam hlam

/-- Cyclic Log–Sobolev inequality on `ZMod 4` for the standard word-length weight `wordLength 4`
in real `l2Inner` form against the uniform measure. -/
theorem lsi_wordLength_four_real (f : ZMod 4 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2 * Real.log (f x ^ 2) -
        ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) *
          Real.log ((4 : ℝ)⁻¹ * ∑ x : ZMod 4, f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (fun _ : ZMod 4 ↦ (4 : ℝ)⁻¹) f
        (fun x ↦ (fourierMultiplier (wordLength 4) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength 4)).mpr vecEntropy_le_wordLength_four f hf

end BaseCaseFourBridge

/-! ### 3. Base case `n = 6`: modified weight `phi6` and word length `wordLength 6` -/

section BaseCaseSixBridge

/-- Expresses `phi6` on `ZMod 6` as a single-point modification of `wordLength 6` at `3`. -/
theorem phi6_eq_ite_wordLength (j : ZMod 6) :
    phi6 j = if j = 3 then 1 else wordLength 6 j := by
  rw [phi6_def, wordLength_apply]
  norm_num

/-- Pointwise domination `phi6 j ≤ wordLength 6 j` on `ZMod 6`. -/
theorem phi6_le_wordLength (j : ZMod 6) : phi6 j ≤ wordLength 6 j := by
  rw [phi6_eq_ite_wordLength]
  split_ifs with hj
  · subst hj
    rw [wordLength_apply, show (3 : ZMod 6).val = 3 by decide]
    norm_num
  · exact le_rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
    Real.cos_pi_div_three]

private lemma zmod6_cases {P : ZMod 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ a : ZMod 6, P a := by
  intro a; fin_cases a <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private lemma cos_zmod6 (a : ZMod 6) :
    Real.cos (2 * Real.pi * (a.val : ℝ) / 6) =
      if a.val = 0 then 1 else if a.val = 3 then -1
      else if a.val = 1 ∨ a.val = 5 then 1 / 2 else -(1 / 2) := by
  have hv : (0 : ZMod 6).val = 0 ∧ (1 : ZMod 6).val = 1 ∧ (2 : ZMod 6).val = 2 ∧
      (3 : ZMod 6).val = 3 ∧ (4 : ZMod 6).val = 4 ∧ (5 : ZMod 6).val = 5 := by decide
  revert a
  refine zmod6_cases ?_ ?_ ?_ ?_ ?_ ?_
  · simp [hv.1]
  · simp only [hv.2.1]; norm_num
    rw [show 2 * Real.pi / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three]
  · simp only [hv.2.2.1]; norm_num
    rw [show 2 * Real.pi * 2 / 6 = 2 * Real.pi / 3 by ring, cos_two_pi_div_three]
  · simp only [hv.2.2.2.1]; norm_num
    rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi]
  · simp only [hv.2.2.2.2.1]; norm_num
    rw [show 2 * Real.pi * 4 / 6 = 4 * Real.pi / 3 by ring, cos_four_pi_div_three]
  · simp only [hv.2.2.2.2.2]; norm_num
    rw [show 2 * Real.pi * 5 / 6 = 5 * Real.pi / 3 by ring, cos_five_pi_div_three]

private lemma sum_zmod6 (f : ZMod 6 → ℝ) :
    ∑ k : ZMod 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [huniv]
  have hne : (0 : ZMod 6) ∉ ({1, 2, 3, 4, 5} : Finset (ZMod 6)) ∧
      (1 : ZMod 6) ∉ ({2, 3, 4, 5} : Finset (ZMod 6)) ∧
      (2 : ZMod 6) ∉ ({3, 4, 5} : Finset (ZMod 6)) ∧
      (3 : ZMod 6) ∉ ({4, 5} : Finset (ZMod 6)) ∧
      (4 : ZMod 6) ≠ (5 : ZMod 6) := by decide
  rw [Finset.sum_insert hne.1, Finset.sum_insert hne.2.1, Finset.sum_insert hne.2.2.1,
    Finset.sum_insert hne.2.2.2.1, Finset.sum_pair hne.2.2.2.2]
  ring

private noncomputable def c6 (d : ZMod 6) : ℝ :=
  (6 : ℝ)⁻¹ ^ 2 * ∑ k : ZMod 6, phi6 k * Real.cos (2 * Real.pi * ((k * d).val : ℝ) / 6)

private lemma c6_eval (d : ZMod 6) :
    c6 d = if d.val = 0 then 7 / 36 else if d.val = 3 then 1 / 36 else -(1 / 18) := by
  have hsum :
      c6 d = (6 : ℝ)⁻¹ ^ 2 *
        (phi6 0 * Real.cos (2 * Real.pi * (((0 : ZMod 6) * d).val : ℝ) / 6) +
          phi6 1 * Real.cos (2 * Real.pi * (((1 : ZMod 6) * d).val : ℝ) / 6) +
          phi6 2 * Real.cos (2 * Real.pi * (((2 : ZMod 6) * d).val : ℝ) / 6) +
          phi6 3 * Real.cos (2 * Real.pi * (((3 : ZMod 6) * d).val : ℝ) / 6) +
          phi6 4 * Real.cos (2 * Real.pi * (((4 : ZMod 6) * d).val : ℝ) / 6) +
          phi6 5 * Real.cos (2 * Real.pi * (((5 : ZMod 6) * d).val : ℝ) / 6)) := by
    dsimp only [c6]
    rw [sum_zmod6]
  have hv : (0 : ZMod 6).val = 0 ∧ (1 : ZMod 6).val = 1 ∧ (2 : ZMod 6).val = 2 ∧
      (3 : ZMod 6).val = 3 ∧ (4 : ZMod 6).val = 4 ∧ (5 : ZMod 6).val = 5 := by decide
  rw [hsum, phi6_zero, phi6_one, phi6_two, phi6_three, phi6_four, phi6_five]
  clear hsum
  simp only [cos_zmod6]
  simp only [ZMod.val_mul]
  revert d
  refine zmod6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]

/-- Identifies the real Dirichlet matrix of `phi6` with the explicit `6 × 6` matrix `phi6Mat`. -/
theorem dirichletMatrixReal_phi6 : dirichletMatrixReal phi6 = phi6Mat := by
  ext j l
  rw [dirichletMatrixReal_apply, phi6Mat_apply]
  change c6 (j - l) = _
  rw [c6_eval]
  have h0 : (j - l).val = 0 ↔ j = l := (ZMod.val_eq_zero (j - l)).trans sub_eq_zero
  have h3 : (j - l).val = 3 ↔ l = j + 3 := by
    have hv3 : (j - l).val = 3 ↔ j - l = 3 := by
      rw [show (3 : ℕ) = (3 : ZMod 6).val by decide, (ZMod.val_injective 6).eq_iff]
    rw [hv3]
    constructor <;> intro h
    · calc
        l = j - (j - l) := (sub_sub_cancel j l).symm
        _ = j - 3 := by rw [h]
        _ = j + 3 := by rw [sub_eq_add_neg, show -(3 : ZMod 6) = 3 by decide]
    · subst h
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, show -(3 : ZMod 6) = 3 by decide]
  simp only [h0, h3]

/-- Identifies the complex Dirichlet matrix of `phi6` with the complexification of `phi6Mat`. -/
theorem dirichletMatrix_phi6 : dirichletMatrix phi6 = phi6Mat.map Complex.ofReal := by
  rw [dirichletMatrix_eq_map_of_even phi6_even, dirichletMatrixReal_phi6]

/-- Equivalence between the general $\mu$-absorbed KKT system for `phi6Mat` and `IsSixKKTSol`. -/
theorem hasKKTAbsorbedSol_phi6Mat_iff (lam nu : ZMod 6 → ℝ) :
    HasKKTAbsorbedSol phi6Mat lam nu ↔ IsSixKKTSol lam nu := by
  rw [hasKKTAbsorbedSol_iff, isSixKKTSol_iff]
  have hstat :
      (∀ j : ZMod 6,
        4 * (phi6Mat *ᵥ lam) j - (4 / (6 : ℝ)) * (lam j * Real.log (lam j)) - nu j = 0) ↔
      (∀ j : ZMod 6,
        -(2 / 3 : ℝ) * (lam j * Real.log (lam j)) +
          ((7 / 9) * lam j - (2 / 9) * ∑ k ∈ (Finset.univ.erase j).erase (j + 3), lam k +
            (1 / 9) * lam (j + 3)) - nu j = 0) := by
    refine forall_congr' fun j ↦ ?_
    rw [four_mul_phi6Mat_mulVec]
    constructor <;> intro h <;> linarith
  have hcast : ((6 : ℕ) : ℝ) = 6 := by norm_num
  rw [hcast, hstat]
  tauto

/-- The $\mu$-absorbed KKT system associated with `phi6Mat` admits no solution. -/
theorem not_exists_hasKKTAbsorbedSol_phi6Mat :
    ¬ ∃ lam nu, HasKKTAbsorbedSol phi6Mat lam nu := by
  rintro ⟨lam, nu, h⟩
  exact not_exists_isSixKKTSol ⟨lam, nu, (hasKKTAbsorbedSol_phi6Mat_iff lam nu).mp h⟩

/-- Vector-entropy Log–Sobolev inequality on `ZMod 6` for the modified weight `phi6`. -/
theorem vecEntropy_le_phi6 (lam : ZMod 6 → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy 6 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal phi6 *ᵥ lam)) := by
  rw [dirichletMatrixReal_phi6]
  exact vecEntropy_le_two_mul_dotProduct_of_not_exists_hasKKTAbsorbedSol
    isSymm_phi6Mat not_exists_hasKKTAbsorbedSol_phi6Mat lam hlam

/-- Cyclic Log–Sobolev inequality on `ZMod 6` with modified weight `phi6` in complex
Fourier-multiplier inner-product form. -/
theorem lsi_phi6 (f : ZMod 6 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2 * Real.log (f x ^ 2) -
        ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) *
          Real.log ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) ≤
      2 * (∑ x : ZMod 6, (6 : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier phi6 (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le phi6).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_phi6 lam hlam

/-- Cyclic Log–Sobolev inequality on `ZMod 6` with modified weight `phi6` in real `l2Inner`
form against the uniform measure. -/
theorem lsi_phi6_real (f : ZMod 6 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2 * Real.log (f x ^ 2) -
        ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) *
          Real.log ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (fun _ : ZMod 6 ↦ (6 : ℝ)⁻¹) f
        (fun x ↦ (fourierMultiplier phi6 (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real phi6).mpr vecEntropy_le_phi6 f hf

/-- Vector-entropy Log–Sobolev inequality on `ZMod 6` for the standard word-length weight
`wordLength 6`. -/
theorem vecEntropy_le_wordLength_six (lam : ZMod 6 → ℝ) (hlam : ∀ k, 0 ≤ lam k) :
    vecEntropy 6 lam ≤ 2 * (lam ⬝ᵥ (dirichletMatrixReal (wordLength 6) *ᵥ lam)) :=
  (vecEntropy_le_phi6 lam hlam).trans
    (mul_le_mul_of_nonneg_left (dirichletMatrixReal_mono_weight phi6_le_wordLength lam)
      (by norm_num))

/-- Cyclic Log–Sobolev inequality on `ZMod 6` for the standard word-length weight `wordLength 6`
in complex Fourier-multiplier inner-product form. -/
theorem lsi_wordLength_six (f : ZMod 6 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2 * Real.log (f x ^ 2) -
        ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) *
          Real.log ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) ≤
      2 * (∑ x : ZMod 6, (6 : ℝ)⁻¹ * star (f x : ℂ) *
        fourierMultiplier (wordLength 6) (fun y ↦ (f y : ℂ)) x).re := by
  refine (lsi_iff_vecEntropy_le (wordLength 6)).mpr (fun lam hlam ↦ ?_) f hf
  rw [show (fun k ↦ (lam k : ℂ)) = Complex.ofReal ∘ lam from rfl,
    dotProduct_dirichletMatrixReal_eq]
  exact vecEntropy_le_wordLength_six lam hlam

/-- Cyclic Log–Sobolev inequality on `ZMod 6` for the standard word-length weight `wordLength 6`
in real `l2Inner` form against the uniform measure. -/
theorem lsi_wordLength_six_real (f : ZMod 6 → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2 * Real.log (f x ^ 2) -
        ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) *
          Real.log ((6 : ℝ)⁻¹ * ∑ x : ZMod 6, f x ^ 2) ≤
      2 * ProbabilityTheory.l2Inner (fun _ : ZMod 6 ↦ (6 : ℝ)⁻¹) f
        (fun x ↦ (fourierMultiplier (wordLength 6) (fun y ↦ (f y : ℂ)) x).re) :=
  (lsi_iff_vecEntropy_le_real (wordLength 6)).mpr vecEntropy_le_wordLength_six f hf

end BaseCaseSixBridge

end Papers.arxiv_2512_03489
