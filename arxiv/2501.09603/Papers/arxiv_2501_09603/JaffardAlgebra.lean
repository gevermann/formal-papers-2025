module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer and Peter Balazs,
   "On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay",
   arXiv:2501.09603 (v1), https://arxiv.org/abs/2501.09603 (2025-01-16). Original paper copyright
   (c) 2025 Lukas Köhldorfer and Peter Balazs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Papers.arxiv_2501_09603.JaffardSpace

import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The Jaffard `⋆`-Algebra and Equivalent Banach `⋆`-Algebra Norm

This module establishes the multiplicative and `⋆`-algebraic structure of the Jaffard class
$\mathcal{J}_s(X; \mathcal{B}(\mathcal{H}))$ for a relatively separated set
$X \subseteq \mathbb{R}^d$ and decay exponent $s > d$, constructs its left-regular operator norm
$\vert\!\Vert A \Vert\!\vert_{\mathcal{J}_s}$, and equips $\mathcal{J}_s$ with the resulting
unital Banach `⋆`-algebra structure together with its canonical injective unital `⋆`-algebra
embedding into $\mathcal{B}(\ell^2(X; \mathcal{H}))$. All declarations reside in
`namespace Papers.arxiv_2501_09603`.

## Main declarations

* **Matrix multiplication, identity, and left-regular action on `JaffardSpace`**:
  - `JaffardSpace.summable_norm_comp_mul`, `JaffardSpace.summable_comp_mul`, `JaffardSpace.mul`,
    `JaffardSpace.mul_apply`, `JaffardSpace.exists_norm_mul_le`: unconditional convergence of
    operator-matrix multiplication $\sum_{n \in X} A_{k,n} B_{n,l}$ and quasi-submultiplicative
    Jaffard-norm estimate $\|A \cdot B\|_{\mathcal{J}_s} \le C \|A\|_{\mathcal{J}_s}
    \|B\|_{\mathcal{J}_s}$.
  - `JaffardSpace.idMatrix`, `JaffardSpace.idMatrix_apply_self`,
    `JaffardSpace.idMatrix_apply_of_ne`, `JaffardSpace.norm_idMatrix_le`,
    `JaffardSpace.norm_idMatrix`, `JaffardSpace.mul_idMatrix`, `JaffardSpace.idMatrix_mul`:
    diagonal identity operator matrix $\mathrm{diag}[\mathrm{id}_{\mathcal{H}}]_{k \in X}$ in
    `JaffardSpace X H s`.
  - `jaffardToLpCLM_idMatrix`, `jaffardToLpCLM_mul`, `jaffardToLpCLM_star`: compatibility of
    `jaffardToLpCLM` with identity, matrix multiplication (for $1 \le p < \infty$), and Hilbert
    adjoint (`p = 2`).
  - `JaffardSpace.leftMulCLM`, `JaffardSpace.norm_le_norm_leftMulCLM`,
    `JaffardSpace.norm_leftMulCLM_le`, `JaffardSpace.exists_norm_leftMulCLM_le`,
    `JaffardSpace.norm_leftMulCLM_eq_sSup_unit`: continuous left-multiplication operator and
    unit-sphere supremum formula for $\vert\!\Vert A \Vert\!\vert_{\mathcal{J}_s}$.
* **Jaffard unital `⋆`-algebra with isometric involution (`JaffardClass`)**:
  - `JaffardClass`: wrapper around `JaffardSpace X H s` carrying the original Jaffard norm
    $\|\cdot\|_{\mathcal{J}_s}$ together with `NormedAddCommGroup`, `CompleteSpace`, `Ring`,
    `Algebra ℂ`, `NormedSpace ℂ`, `StarRing`, `StarModule ℂ`, and `NormedStarGroup` instances
    (so that $\|A^*\|_{\mathcal{J}_s} = \|A\|_{\mathcal{J}_s}$).
* **Jaffard unital Banach `⋆`-algebra (`JaffardAlgebra`) and $\ell^2$ `⋆`-subalgebra**:
  - `JaffardAlgebra`: wrapper around `JaffardSpace X H s` equipped with the equivalent
    submultiplicative norm $\|A\| := \|L_A\|_{\mathcal{B}(\mathcal{J}_s)}$, with `NormedRing`,
    `NormedAlgebra ℂ`, `StarRing`, `StarModule ℂ`, `CompleteSpace`, `ContinuousStar`, and
    `NormOneClass` (when `X` is nonempty and `H` is nontrivial), plus
    `JaffardAlgebra.toJaffardSpaceCLE`, `JaffardAlgebra.toJaffardClassStarAlgEquiv`,
    `JaffardAlgebra.norm_eq_sSup_unit`, `JaffardAlgebra.norm_eq_sSup_unit_jaffardClass`,
    `JaffardAlgebra.norm_toJaffardSpace_le`, and `JaffardAlgebra.exists_norm_equiv`.
  - `toLp2StarAlgHom`, `toLp2StarAlgHom_injective`, `jaffardStarSubalgebra`,
    `mem_jaffardStarSubalgebra_iff`: canonical injective unital `⋆`-algebra homomorphism into
    `lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2` and characterization of its range by
    `MemJaffard s (lpMatrixEntry T)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`):
- Section 2.1 (`lines 213–229`):
  `JaffardSpace.mul`, `JaffardSpace.exists_norm_mul_le`, `JaffardSpace.idMatrix`,
  `jaffardToLpCLM_mul`, `jaffardToLpCLM_star`, `JaffardClass`.
- Section 2.1 (`lines 231–239`):
  `JaffardSpace.leftMulCLM`, `JaffardSpace.norm_leftMulCLM_eq_sSup_unit`, `JaffardAlgebra`,
  `JaffardAlgebra.norm_eq_sSup_unit`, `JaffardAlgebra.norm_eq_sSup_unit_jaffardClass`,
  `JaffardAlgebra.exists_norm_equiv`, `toLp2StarAlgHom`, `jaffardStarSubalgebra`,
  `mem_jaffardStarSubalgebra_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_09603

open scoped ENNReal

/-! ### Section 1: Matrix multiplication, identity, and left multiplication on `JaffardSpace` -/

namespace JaffardSpace

section Multiplication

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- For a relatively separated set `X ⊆ ℝ^d` and `s > d`, the series of composed operator norms
`n ↦ ‖(A k n).comp (B n l)‖` is unconditionally summable for all `A, B : JaffardSpace X H s` and
`k, l ∈ X`. -/
theorem summable_norm_comp_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) (k l : X) :
    Summable fun n : X ↦ ‖(A k n).comp (B n l)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hX.summable_mul_one_add_norm_sub_rpow hs k l).mul_left (‖A‖ * ‖B‖))
  calc
    ‖(A k n).comp (B n l)‖
      ≤ ‖A k n‖ * ‖B n l‖ := ContinuousLinearMap.opNorm_comp_le (A k n) (B n l)
    _ ≤ (‖A‖ * (1 + ‖k.1 - n.1‖) ^ (-s)) * (‖B‖ * (1 + ‖n.1 - l.1‖) ^ (-s)) :=
        mul_le_mul (norm_apply_le_rpow A k n) (norm_apply_le_rpow B n l)
          (norm_nonneg _) (by positivity)
    _ = (‖A‖ * ‖B‖) * ((1 + ‖k.1 - n.1‖) ^ (-s) * (1 + ‖l.1 - n.1‖) ^ (-s)) := by
        rw [norm_sub_rev n.1 l.1]
        ring

/-- Diagonal identity operator matrix `I_{k,l} = δ_{k,l} id_H` in `JaffardSpace X H s`. -/
noncomputable def idMatrix {s : ℝ} : JaffardSpace X H s := by
  classical
  refine ofBound (fun k l : X ↦ if k = l then ContinuousLinearMap.id ℂ H else 0) (C := 1)
    fun k l ↦ ?_
  split_ifs with hkl
  · subst hkl
    rw [sub_self, polyWeight_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le
  · simp

/-- Diagonal evaluation of `JaffardSpace.idMatrix` yields `ContinuousLinearMap.id ℂ H`. -/
@[simp, grind =]
theorem idMatrix_apply_self {s : ℝ} (k : X) :
    (idMatrix : JaffardSpace X H s) k k = ContinuousLinearMap.id ℂ H := by
  classical
  simp [idMatrix]

/-- Off-diagonal evaluation of `JaffardSpace.idMatrix` yields `0`. -/
@[simp, grind =]
theorem idMatrix_apply_of_ne {s : ℝ} {k l : X} (hkl : k ≠ l) :
    (idMatrix : JaffardSpace X H s) k l = 0 := by
  classical
  simp [idMatrix, hkl]

/-- The Jaffard norm of `JaffardSpace.idMatrix` is at most `1`. -/
theorem norm_idMatrix_le {s : ℝ} : ‖(idMatrix : JaffardSpace X H s)‖ ≤ 1 := by
  rw [norm_le_iff zero_le_one]
  intro k l
  by_cases hkl : k = l
  · subst hkl
    rw [idMatrix_apply_self, sub_self, polyWeight_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le
  · rw [idMatrix_apply_of_ne hkl, norm_zero, zero_mul]
    exact zero_le_one

/-- When `X` is nonempty and `H` is nontrivial, `JaffardSpace.idMatrix` has Jaffard norm `1`. -/
@[simp]
theorem norm_idMatrix {s : ℝ} [Nonempty X] [Nontrivial H] :
    ‖(idMatrix : JaffardSpace X H s)‖ = 1 := by
  refine le_antisymm norm_idMatrix_le ?_
  obtain ⟨k⟩ := ‹Nonempty X›
  calc
    (1 : ℝ) = ‖ContinuousLinearMap.id ℂ H‖ * polyWeight s (k.1 - k.1) := by
      rw [ContinuousLinearMap.norm_id, sub_self, polyWeight_zero, mul_one]
    _ = ‖(idMatrix : JaffardSpace X H s) k k‖ * polyWeight s (k.1 - k.1) := by
      rw [idMatrix_apply_self]
    _ ≤ ‖(idMatrix : JaffardSpace X H s)‖ := norm_apply_mul_polyWeight_le idMatrix k k

variable [CompleteSpace H] in
/-- Unconditional summability of `n ↦ (A k n).comp (B n l)` in `H →L[ℂ] H` when `X ⊆ ℝ^d` is
relatively separated and `s > d`. -/
theorem summable_comp_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) (k l : X) :
    Summable fun n : X ↦ (A k n).comp (B n l) :=
  (summable_norm_comp_mul hX hs A B k l).of_norm

/-- Entrywise weighted norm estimate for operator-matrix multiplication from a convolution bound
on `polyWeight s`. -/
private lemma norm_tsum_comp_mul_polyWeight_le (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) {C : ℝ}
    (hC : ∀ k l : X,
      (∑' n : X,
        (polyWeight s (k.1 - n.1))⁻¹ * (polyWeight s (n.1 - l.1))⁻¹) ≤
        C * (polyWeight s (k.1 - l.1))⁻¹)
    (A B : JaffardSpace X H s) (k l : X) :
    ‖∑' n : X, (A k n).comp (B n l)‖ * polyWeight s (k.1 - l.1) ≤ C * ‖A‖ * ‖B‖ := by
  refine (le_mul_inv_iff₀ (polyWeight_pos s (k.1 - l.1))).mp ?_
  have hsum_w : Summable fun n : X ↦
      (polyWeight s (k.1 - n.1))⁻¹ * (polyWeight s (n.1 - l.1))⁻¹ := by
    refine (hX.summable_mul_one_add_norm_sub_rpow hs k l).congr fun n ↦ ?_
    rw [polyWeight_sub_comm s n.1 l.1, inv_polyWeight, inv_polyWeight]
  calc
    ‖∑' n : X, (A k n).comp (B n l)‖
      ≤ ∑' n : X, ‖(A k n).comp (B n l)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_comp_mul hX hs A B k l)
    _ ≤ ∑' n : X, (‖A‖ * ‖B‖) *
          ((polyWeight s (k.1 - n.1))⁻¹ * (polyWeight s (n.1 - l.1))⁻¹) := by
        refine (summable_norm_comp_mul hX hs A B k l).tsum_le_tsum (fun n ↦ ?_)
          (hsum_w.mul_left (‖A‖ * ‖B‖))
        have hw1 : 0 ≤ ‖A‖ * (polyWeight s (k.1 - n.1))⁻¹ :=
          mul_nonneg (norm_nonneg A) (inv_nonneg.mpr (polyWeight_pos s _).le)
        calc
          ‖(A k n).comp (B n l)‖
            ≤ ‖A k n‖ * ‖B n l‖ := ContinuousLinearMap.opNorm_comp_le (A k n) (B n l)
          _ ≤ (‖A‖ * (polyWeight s (k.1 - n.1))⁻¹) * (‖B‖ * (polyWeight s (n.1 - l.1))⁻¹) :=
              mul_le_mul (norm_apply_le A k n) (norm_apply_le B n l) (norm_nonneg _) hw1
          _ = (‖A‖ * ‖B‖) *
                ((polyWeight s (k.1 - n.1))⁻¹ * (polyWeight s (n.1 - l.1))⁻¹) := by ring
    _ = (‖A‖ * ‖B‖) *
          ∑' n : X, (polyWeight s (k.1 - n.1))⁻¹ * (polyWeight s (n.1 - l.1))⁻¹ := tsum_mul_left
    _ ≤ (‖A‖ * ‖B‖) * (C * (polyWeight s (k.1 - l.1))⁻¹) :=
        mul_le_mul_of_nonneg_left (hC k l) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    _ = (C * ‖A‖ * ‖B‖) * (polyWeight s (k.1 - l.1))⁻¹ := by ring

/-- Matrix product `A · B` in `JaffardSpace X H s` for relatively separated `X ⊆ ℝ^d` and
`s > d`, with `(k, l)` entry `∑' n : X, (A k n).comp (B n l)`. -/
noncomputable def mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) : JaffardSpace X H s :=
  let hex := hX.exists_tsum_mul_inv_polyWeight_le hs
  ofBound (fun k l ↦ ∑' n : X, (A k n).comp (B n l))
    (norm_tsum_comp_mul_polyWeight_le hX hs hex.choose_spec.2 A B)

/-- Entrywise formula `(mul hX hs A B) k l = ∑' n, (A k n).comp (B n l)` on `JaffardSpace`. -/
@[simp, grind =]
theorem mul_apply (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) (k l : X) :
    mul hX hs A B k l = ∑' n : X, (A k n).comp (B n l) := by
  simp [mul]

/-- Quasi-submultiplicativity of the Jaffard norm: for relatively separated `X ⊆ ℝ^d` and
`s > d`, there exists `C > 0` such that `‖mul hX hs A B‖ ≤ C * ‖A‖ * ‖B‖` for all `A, B`. -/
theorem exists_norm_mul_le (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A B : JaffardSpace X H s, ‖mul hX hs A B‖ ≤ C * ‖A‖ * ‖B‖ := by
  obtain ⟨C, hC_pos, hC⟩ := hX.exists_tsum_mul_inv_polyWeight_le hs
  refine ⟨C, hC_pos, fun A B ↦ ?_⟩
  rw [norm_le_iff (mul_nonneg (mul_nonneg hC_pos.le (norm_nonneg A)) (norm_nonneg B))]
  intro k l
  simpa only [mul_apply] using norm_tsum_comp_mul_polyWeight_le hX hs hC A B k l

end Multiplication

end JaffardSpace

/-! ### Compatibility of `jaffardToLpCLM` with identity, matrix multiplication, and adjoint -/

section LpCompatibility

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- For `1 ≤ p < ∞`, `jaffardToLpCLM` maps `JaffardSpace.idMatrix` to the identity operator `1`
on `lp (fun _ : X ↦ H) p`. -/
@[simp]
theorem jaffardToLpCLM_idMatrix (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    jaffardToLpCLM hX hs p (JaffardSpace.idMatrix (X := X) (H := H) (s := s)) = 1 := by
  refine lpMatrixEntry_injective hp fun k l ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    rw [lpMatrixEntry_jaffardToLpCLM, JaffardSpace.idMatrix_apply_self, lpMatrixEntry_one_self]
  · rw [lpMatrixEntry_jaffardToLpCLM, JaffardSpace.idMatrix_apply_of_ne hkl,
      lpMatrixEntry_one_of_ne hkl]

/-- For `1 ≤ p < ∞`, `jaffardToLpCLM` intertwines `JaffardSpace.mul` with operator
multiplication on `lp (fun _ : X ↦ H) p`. -/
theorem jaffardToLpCLM_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (A B : JaffardSpace X H s) :
    jaffardToLpCLM hX hs p (JaffardSpace.mul hX hs A B) =
      jaffardToLpCLM hX hs p A * jaffardToLpCLM hX hs p B := by
  refine lpMatrixEntry_injective hp fun k l ↦ ?_
  have hsum : Summable fun n : X ↦
      (lpMatrixEntry (jaffardToLpCLM hX hs p A) k n).comp
        (lpMatrixEntry (jaffardToLpCLM hX hs p B) n l) := by
    simpa only [lpMatrixEntry_jaffardToLpCLM] using JaffardSpace.summable_comp_mul hX hs A B k l
  rw [lpMatrixEntry_jaffardToLpCLM, JaffardSpace.mul_apply,
    lpMatrixEntry_mul_eq_tsum hp _ _ k l hsum]
  simp_rw [lpMatrixEntry_jaffardToLpCLM]

end LpCompatibility

section Lp2StarCompatibility

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a Hilbert space `H`, `jaffardToLpCLM hX hs 2` intertwines the conjugate-transpose
involution `star` on `JaffardSpace X H s` with the Hilbert-space adjoint `star` on
`lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2`. -/
theorem jaffardToLpCLM_star (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    jaffardToLpCLM hX hs 2 (star A) = star (jaffardToLpCLM hX hs 2 A) := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  refine lpMatrixEntry_injective hp2 fun k l ↦ ?_
  rw [lpMatrixEntry_jaffardToLpCLM, JaffardSpace.star_apply, lpMatrixEntry_star,
    lpMatrixEntry_jaffardToLpCLM]

end Lp2StarCompatibility

/-! ### Algebraic laws and continuous left-regular representation on `JaffardSpace` -/

namespace JaffardSpace

section LeftRegular

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- Associativity of `JaffardSpace.mul`, deduced via `jaffardToLpCLM_injective` at `p = 1`. -/
theorem mul_assoc (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B C : JaffardSpace X H s) :
    mul hX hs (mul hX hs A B) C = mul hX hs A (mul hX hs B C) := by
  apply jaffardToLpCLM_injective hX hs 1
  simp only [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, _root_.mul_assoc]

/-- Right identity law for `JaffardSpace.mul` and `JaffardSpace.idMatrix`. -/
@[simp, grind =]
theorem mul_idMatrix (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    mul hX hs A idMatrix = A := by
  apply jaffardToLpCLM_injective hX hs 1
  rw [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top,
    jaffardToLpCLM_idMatrix hX hs 1 ENNReal.one_ne_top, mul_one]

/-- Left identity law for `JaffardSpace.mul` and `JaffardSpace.idMatrix`. -/
@[simp, grind =]
theorem idMatrix_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    mul hX hs idMatrix A = A := by
  apply jaffardToLpCLM_injective hX hs 1
  rw [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top,
    jaffardToLpCLM_idMatrix hX hs 1 ENNReal.one_ne_top, one_mul]

/-- Left zero law for `JaffardSpace.mul`. -/
@[simp, grind =]
theorem zero_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    mul hX hs 0 A = 0 := by
  apply jaffardToLpCLM_injective hX hs 1
  rw [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, map_zero, MulZeroClass.zero_mul]

/-- Right zero law for `JaffardSpace.mul`. -/
@[simp, grind =]
theorem mul_zero (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    mul hX hs A 0 = 0 := by
  apply jaffardToLpCLM_injective hX hs 1
  rw [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, map_zero, MulZeroClass.mul_zero]

/-- Left distributivity of `JaffardSpace.mul` over addition. -/
theorem mul_add (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B C : JaffardSpace X H s) :
    mul hX hs A (B + C) = mul hX hs A B + mul hX hs A C := by
  apply jaffardToLpCLM_injective hX hs 1
  simp only [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, map_add, _root_.mul_add]

/-- Right distributivity of `JaffardSpace.mul` over addition. -/
theorem add_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B C : JaffardSpace X H s) :
    mul hX hs (A + B) C = mul hX hs A C + mul hX hs B C := by
  apply jaffardToLpCLM_injective hX hs 1
  simp only [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, map_add, _root_.add_mul]

/-- Scalar associativity `mul (c • A) B = c • mul A B` on `JaffardSpace`. -/
@[simp]
theorem smul_mul_assoc (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (c : ℂ) (A B : JaffardSpace X H s) :
    mul hX hs (c • A) B = c • mul hX hs A B := by
  apply jaffardToLpCLM_injective hX hs 1
  simp only [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, map_smul, _root_.smul_mul_assoc]

/-- Right scalar compatibility `mul A (c • B) = c • mul A B` on `JaffardSpace`. -/
@[simp]
theorem mul_smul_comm (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (c : ℂ) (A B : JaffardSpace X H s) :
    mul hX hs A (c • B) = c • mul hX hs A B := by
  apply jaffardToLpCLM_injective hX hs 1
  simp only [jaffardToLpCLM_mul hX hs 1 ENNReal.one_ne_top, map_smul, _root_.mul_smul_comm]

/-- Continuous bilinear left-multiplication representation `A ↦ (B ↦ mul hX hs A B)` on
`JaffardSpace X H s`. -/
noncomputable def leftMulCLM (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    JaffardSpace X H s →L[ℂ] (JaffardSpace X H s →L[ℂ] JaffardSpace X H s) :=
  let hex := exists_norm_mul_le (H := H) hX hs
  LinearMap.mkContinuous₂
    { toFun A :=
        { toFun B := mul hX hs A B
          map_add' B C := mul_add hX hs A B C
          map_smul' c B := mul_smul_comm hX hs c A B }
      map_add' A₁ A₂ := by
        ext B k l
        simp [add_mul]
      map_smul' c A := by
        ext B k l
        simp [smul_mul_assoc] }
    hex.choose hex.choose_spec.2

/-- Evaluating `JaffardSpace.leftMulCLM hX hs A` on `B` returns `JaffardSpace.mul hX hs A B`. -/
@[simp, grind =]
theorem leftMulCLM_apply (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) :
    leftMulCLM hX hs A B = mul hX hs A B := by
  simp [leftMulCLM]

/-- Left multiplication by `idMatrix` is the identity continuous linear map on
`JaffardSpace X H s`. -/
@[simp]
theorem leftMulCLM_idMatrix (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    leftMulCLM hX hs (idMatrix : JaffardSpace X H s) =
      ContinuousLinearMap.id ℂ (JaffardSpace X H s) := by
  ext B k l
  simp

/-- Left multiplication turns `JaffardSpace.mul` into operator composition on
`JaffardSpace X H s`. -/
theorem leftMulCLM_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) :
    leftMulCLM hX hs (mul hX hs A B) = (leftMulCLM hX hs A).comp (leftMulCLM hX hs B) := by
  ext C k l
  simp [mul_assoc]

/-- The Jaffard norm `‖A‖` is bounded above by the left-multiplication operator norm
`‖leftMulCLM hX hs A‖` unconditionally (for every `X` and `H`). -/
theorem norm_le_norm_leftMulCLM (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    ‖A‖ ≤ ‖leftMulCLM hX hs A‖ := by
  calc
    ‖A‖ = ‖leftMulCLM hX hs A idMatrix‖ := by rw [leftMulCLM_apply, mul_idMatrix]
    _ ≤ ‖leftMulCLM hX hs A‖ * ‖(idMatrix : JaffardSpace X H s)‖ :=
      (leftMulCLM hX hs A).le_opNorm idMatrix
    _ ≤ ‖leftMulCLM hX hs A‖ * 1 :=
      mul_le_mul_of_nonneg_left norm_idMatrix_le (norm_nonneg _)
    _ = ‖leftMulCLM hX hs A‖ := mul_one _

/-- Operator-norm bound `‖leftMulCLM hX hs A‖ ≤ ‖leftMulCLM hX hs‖ * ‖A‖`. -/
theorem norm_leftMulCLM_le (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    ‖leftMulCLM hX hs A‖ ≤ ‖leftMulCLM (H := H) hX hs‖ * ‖A‖ :=
  (leftMulCLM hX hs).le_opNorm A

/-- Uniform positive constant `C > 0` bounding `‖leftMulCLM hX hs A‖ ≤ C * ‖A‖` for all `A`. -/
theorem exists_norm_leftMulCLM_le (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ A : JaffardSpace X H s, ‖leftMulCLM hX hs A‖ ≤ C * ‖A‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_mul_le (H := H) hX hs
  refine ⟨C, hC_pos, fun A ↦ ?_⟩
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_pos.le (norm_nonneg A)) (hC A)

/-- Unit-sphere supremum representation of the left-multiplication operator norm on
`JaffardSpace X H s`, holding unconditionally across all `X` and `H`:
`‖leftMulCLM hX hs A‖ = sSup { r | ∃ B, ‖B‖ = 1 ∧ r = ‖mul hX hs A B‖ }`. -/
theorem norm_leftMulCLM_eq_sSup_unit (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardSpace X H s) :
    ‖leftMulCLM hX hs A‖ =
      sSup {r : ℝ | ∃ B : JaffardSpace X H s, ‖B‖ = 1 ∧ r = ‖mul hX hs A B‖} := by
  let S : Set ℝ := {r : ℝ | ∃ B : JaffardSpace X H s, ‖B‖ = 1 ∧ r = ‖mul hX hs A B‖}
  change ‖leftMulCLM hX hs A‖ = sSup S
  by_cases htriv : ∀ B : JaffardSpace X H s, B = 0
  · have hA0 : A = 0 := htriv A
    have hS_emp : S = ∅ := by
      ext r
      simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro B ⟨hB, _⟩
      rw [htriv B, norm_zero] at hB
      exact zero_ne_one hB
    rw [hA0, map_zero, norm_zero, hS_emp, Real.sSup_empty]
  · push Not at htriv
    obtain ⟨B₀, hB₀⟩ := htriv
    have unit_scale : ∀ {B : JaffardSpace X H s}, B ≠ 0 → ‖((‖B‖ : ℂ)⁻¹ • B)‖ = 1 := by
      intro B hB
      have hpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        inv_mul_cancel₀ hpos.ne']
    let U₀ : JaffardSpace X H s := (‖B₀‖ : ℂ)⁻¹ • B₀
    have hU₀_mem : ‖mul hX hs A U₀‖ ∈ S := ⟨U₀, unit_scale hB₀, rfl⟩
    have hS_ne : S.Nonempty := ⟨‖mul hX hs A U₀‖, hU₀_mem⟩
    have hS_le : ∀ r ∈ S, r ≤ ‖leftMulCLM hX hs A‖ := by
      rintro r ⟨B, hB1, rfl⟩
      simpa only [leftMulCLM_apply, hB1, mul_one] using (leftMulCLM hX hs A).le_opNorm B
    have hS_bdd : BddAbove S := ⟨‖leftMulCLM hX hs A‖, hS_le⟩
    refine le_antisymm ?_ (csSup_le hS_ne hS_le)
    have hsSup_nn : 0 ≤ sSup S := (norm_nonneg _).trans (le_csSup hS_bdd hU₀_mem)
    refine ContinuousLinearMap.opNorm_le_bound _ hsSup_nn fun B ↦ ?_
    by_cases hB : B = 0
    · rw [hB, map_zero, norm_zero, MulZeroClass.mul_zero]
    · have hpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
      let c : ℂ := ‖B‖
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      let U : JaffardSpace X H s := c⁻¹ • B
      have hU_mem : ‖mul hX hs A U‖ ∈ S := ⟨U, unit_scale hB, rfl⟩
      have hBU : c • U = B := by
        dsimp [U]
        rw [← mul_smul, mul_inv_cancel₀ hc, one_smul]
      calc
        ‖leftMulCLM hX hs A B‖
          = ‖leftMulCLM hX hs A (c • U)‖ := by rw [← hBU]
        _ = ‖c • mul hX hs A U‖ := by rw [map_smul, leftMulCLM_apply]
        _ = ‖mul hX hs A U‖ * ‖B‖ := by
            have hc_norm : ‖c‖ = ‖B‖ := by simp [c]
            rw [norm_smul, hc_norm, mul_comm]
        _ ≤ sSup S * ‖B‖ := mul_le_mul_of_nonneg_right (le_csSup hS_bdd hU_mem) hpos.le

end LeftRegular

section StarMul

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Anti-multiplicativity of `star` with respect to `JaffardSpace.mul` on Hilbert spaces,
deduced from `jaffardToLpCLM_injective` at `p = 2`. -/
theorem star_mul (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A B : JaffardSpace X H s) :
    star (mul hX hs A B) = mul hX hs (star B) (star A) := by
  have hp2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  apply jaffardToLpCLM_injective hX hs 2
  rw [jaffardToLpCLM_star, jaffardToLpCLM_mul hX hs 2 hp2, StarMul.star_mul,
    jaffardToLpCLM_mul hX hs 2 hp2, jaffardToLpCLM_star, jaffardToLpCLM_star]

/-- The diagonal identity matrix `JaffardSpace.idMatrix` is self-adjoint under `star`. -/
@[simp]
theorem star_idMatrix {s : ℝ} : star (idMatrix : JaffardSpace X H s) = idMatrix := by
  refine ext fun k l ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    rw [star_apply, idMatrix_apply_self, ContinuousLinearMap.adjoint_id]
  · rw [star_apply, idMatrix_apply_of_ne (Ne.symm hkl), idMatrix_apply_of_ne hkl, map_zero]

end StarMul

end JaffardSpace

/-! ### Section 2: `JaffardClass` — Unital `⋆`-Algebra with Isometric Involution -/

/-- The Jaffard class `J_s(X; B(H))` for relatively separated `X ⊆ ℝ^d`, Hilbert space `H`, and
`s > d`, equipped with the original Jaffard norm `‖A‖_{J_s}` and the unital `⋆`-algebra
structure given by operator-matrix multiplication and conjugate-transpose involution (which is
isometric for `‖·‖_{J_s}`). -/
structure JaffardClass {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ} (hs : (d : ℝ) < s) : Type _ where
  /-- Underlying element of `JaffardSpace X H s`. -/
  toJaffardSpace : JaffardSpace X H s

namespace JaffardClass

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {hX : IsRelativelySeparated X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {s : ℝ} {hs : (d : ℝ) < s}

/-- Coercion of `A : JaffardClass hX H hs` to its operator-valued matrix
`X → X → (H →L[ℂ] H)`. -/
noncomputable instance instCoeFun :
    CoeFun (JaffardClass hX H hs) (fun _ ↦ X → X → (H →L[ℂ] H)) where
  coe A := ⇑A.toJaffardSpace

/-- Evaluating `JaffardClass.mk A` at `(k, l)` returns `A k l`. -/
@[simp, grind =]
theorem mk_apply (A : JaffardSpace X H s) (k l : X) :
    (⟨A⟩ : JaffardClass hX H hs) k l = A k l := by
  rfl

/-- Two elements of `JaffardClass hX H hs` coincide iff all `(k, l)` entries agree. -/
@[ext]
theorem ext {A B : JaffardClass hX H hs} (h : ∀ k l : X, A k l = B k l) : A = B := by
  cases A with | mk a =>
  cases B with | mk b =>
  exact congrArg mk (JaffardSpace.ext h)

/-- Normed additive commutative group structure on `JaffardClass hX H hs` carrying the Jaffard
norm `‖A.toJaffardSpace‖`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (JaffardClass hX H hs) where
  zero := ⟨0⟩
  add A B := ⟨A.toJaffardSpace + B.toJaffardSpace⟩
  neg A := ⟨-A.toJaffardSpace⟩
  sub A B := ⟨A.toJaffardSpace - B.toJaffardSpace⟩
  nsmul n A := ⟨n • A.toJaffardSpace⟩
  zsmul n A := ⟨n • A.toJaffardSpace⟩
  norm A := ‖A.toJaffardSpace‖
  dist A B := dist A.toJaffardSpace B.toJaffardSpace
  edist A B := edist A.toJaffardSpace B.toJaffardSpace
  add_assoc A B C := congrArg mk (add_assoc A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace)
  zero_add A := congrArg mk (zero_add A.toJaffardSpace)
  add_zero A := congrArg mk (add_zero A.toJaffardSpace)
  nsmul_zero A := congrArg mk (zero_nsmul A.toJaffardSpace)
  nsmul_succ n A := congrArg mk (succ_nsmul A.toJaffardSpace n)
  zsmul_zero' A := congrArg mk (zero_zsmul A.toJaffardSpace)
  zsmul_succ' n A := congrArg mk (SubNegMonoid.zsmul_succ' n A.toJaffardSpace)
  zsmul_neg' n A := congrArg mk (SubNegMonoid.zsmul_neg' n A.toJaffardSpace)
  neg_add_cancel A := congrArg mk (neg_add_cancel A.toJaffardSpace)
  add_comm A B := congrArg mk (add_comm A.toJaffardSpace B.toJaffardSpace)
  sub_eq_add_neg A B := congrArg mk (sub_eq_add_neg A.toJaffardSpace B.toJaffardSpace)
  dist_self A := dist_self A.toJaffardSpace
  dist_comm A B := dist_comm A.toJaffardSpace B.toJaffardSpace
  dist_triangle A B C :=
    dist_triangle A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace
  edist_dist A B := edist_dist A.toJaffardSpace B.toJaffardSpace
  eq_of_dist_eq_zero h := congrArg mk (eq_of_dist_eq_zero h)
  dist_eq A B := dist_eq_norm_neg_add A.toJaffardSpace B.toJaffardSpace

/-- Complex normed space structure on `JaffardClass hX H hs`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (JaffardClass hX H hs) where
  smul c A := ⟨c • A.toJaffardSpace⟩
  one_smul A := congrArg mk (one_smul ℂ A.toJaffardSpace)
  mul_smul a b A := congrArg mk (mul_smul a b A.toJaffardSpace)
  smul_zero a := congrArg mk (smul_zero a)
  smul_add a A B := congrArg mk (smul_add a A.toJaffardSpace B.toJaffardSpace)
  add_smul a b A := congrArg mk (add_smul a b A.toJaffardSpace)
  zero_smul A := congrArg mk (zero_smul ℂ A.toJaffardSpace)
  norm_smul_le a A := norm_smul_le a A.toJaffardSpace

/-- Canonical linear isometric equivalence between `JaffardClass hX H hs` and
`JaffardSpace X H s`. -/
noncomputable def toJaffardSpaceEquiv :
    JaffardClass hX H hs ≃ₗᵢ[ℂ] JaffardSpace X H s where
  toFun := toJaffardSpace
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `toJaffardSpaceEquiv` extracts `A.toJaffardSpace`. -/
@[simp]
theorem toJaffardSpaceEquiv_apply (A : JaffardClass hX H hs) :
    toJaffardSpaceEquiv A = A.toJaffardSpace := by
  rfl

/-- `toJaffardSpaceEquiv.symm` wraps `A : JaffardSpace X H s` into `JaffardClass hX H hs`. -/
@[simp]
theorem toJaffardSpaceEquiv_symm_apply (A : JaffardSpace X H s) :
    (toJaffardSpaceEquiv (hX := hX) (H := H) (hs := hs)).symm A = ⟨A⟩ := by
  rfl

/-- `JaffardClass hX H hs` is a Banach space under the Jaffard norm. -/
instance instCompleteSpace : CompleteSpace (JaffardClass hX H hs) :=
  (toJaffardSpaceEquiv (hX := hX) (H := H) (hs := hs)).toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

/-- Unital ring structure on `JaffardClass hX H hs` given by operator-matrix multiplication and
`JaffardSpace.idMatrix`. -/
noncomputable instance instRing : Ring (JaffardClass hX H hs) where
  __ := (inferInstance : AddCommGroup (JaffardClass hX H hs))
  one := ⟨JaffardSpace.idMatrix⟩
  mul A B := ⟨JaffardSpace.mul hX hs A.toJaffardSpace B.toJaffardSpace⟩
  one_mul A := congrArg mk (JaffardSpace.idMatrix_mul hX hs A.toJaffardSpace)
  mul_one A := congrArg mk (JaffardSpace.mul_idMatrix hX hs A.toJaffardSpace)
  mul_assoc A B C := congrArg mk <|
    JaffardSpace.mul_assoc hX hs A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace
  zero_mul A := congrArg mk (JaffardSpace.zero_mul hX hs A.toJaffardSpace)
  mul_zero A := congrArg mk (JaffardSpace.mul_zero hX hs A.toJaffardSpace)
  left_distrib A B C :=
    congrArg mk (JaffardSpace.mul_add hX hs A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace)
  right_distrib A B C :=
    congrArg mk (JaffardSpace.add_mul hX hs A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace)

/-- Unital `ℂ`-algebra structure on `JaffardClass hX H hs`. -/
noncomputable instance instAlgebra : Algebra ℂ (JaffardClass hX H hs) :=
  Algebra.ofModule
    (fun c A B ↦
      congrArg mk (JaffardSpace.smul_mul_assoc hX hs c A.toJaffardSpace B.toJaffardSpace))
    (fun c A B ↦
      congrArg mk (JaffardSpace.mul_smul_comm hX hs c A.toJaffardSpace B.toJaffardSpace))

/-- `⋆`-ring structure on `JaffardClass hX H hs` given by conjugate-transpose involution. -/
noncomputable instance instStarRing : StarRing (JaffardClass hX H hs) where
  star A := ⟨star A.toJaffardSpace⟩
  star_involutive A := congrArg mk (star_involutive A.toJaffardSpace)
  star_mul A B :=
    congrArg mk (JaffardSpace.star_mul hX hs A.toJaffardSpace B.toJaffardSpace)
  star_add A B := congrArg mk (star_add A.toJaffardSpace B.toJaffardSpace)

/-- `StarModule ℂ` compatibility `star (c • A) = star c • star A` on `JaffardClass hX H hs`. -/
noncomputable instance instStarModule : StarModule ℂ (JaffardClass hX H hs) where
  star_smul c A := congrArg mk (star_smul c A.toJaffardSpace)

/-- Isometric involution `‖star A‖ = ‖A‖` on `JaffardClass hX H hs`. -/
noncomputable instance instNormedStarGroup : NormedStarGroup (JaffardClass hX H hs) where
  norm_star_le A := (norm_star A.toJaffardSpace).le

/-- The involution on `JaffardClass hX H hs` preserves the Jaffard norm (`‖star A‖ = ‖A‖`). -/
theorem norm_star_eq (A : JaffardClass hX H hs) : ‖star A‖ = ‖A‖ :=
  norm_star A

/-- The norm on `JaffardClass hX H hs` coincides with `‖A.toJaffardSpace‖`. -/
@[simp]
theorem norm_toJaffardSpace (A : JaffardClass hX H hs) :
    ‖A.toJaffardSpace‖ = ‖A‖ := by
  rfl

/-- Entrywise evaluation of `0 : JaffardClass hX H hs`. -/
@[simp, grind =]
theorem zero_apply (k l : X) : (0 : JaffardClass hX H hs) k l = 0 :=
  JaffardSpace.zero_apply k l

/-- Entrywise evaluation of `A + B` in `JaffardClass hX H hs`. -/
@[simp, grind =]
theorem add_apply (A B : JaffardClass hX H hs) (k l : X) : (A + B) k l = A k l + B k l :=
  JaffardSpace.add_apply A.toJaffardSpace B.toJaffardSpace k l

/-- Entrywise evaluation of `-A` in `JaffardClass hX H hs`. -/
@[simp, grind =]
theorem neg_apply (A : JaffardClass hX H hs) (k l : X) : (-A) k l = -A k l :=
  JaffardSpace.neg_apply A.toJaffardSpace k l

/-- Entrywise evaluation of `A - B` in `JaffardClass hX H hs`. -/
@[simp, grind =]
theorem sub_apply (A B : JaffardClass hX H hs) (k l : X) : (A - B) k l = A k l - B k l :=
  JaffardSpace.sub_apply A.toJaffardSpace B.toJaffardSpace k l

/-- Entrywise evaluation of `c • A` in `JaffardClass hX H hs`. -/
@[simp, grind =]
theorem smul_apply (c : ℂ) (A : JaffardClass hX H hs) (k l : X) :
    (c • A) k l = c • A k l :=
  JaffardSpace.smul_apply c A.toJaffardSpace k l

/-- Diagonal entrywise evaluation of `1 : JaffardClass hX H hs`. -/
@[simp, grind =]
theorem one_apply_self (k : X) :
    (1 : JaffardClass hX H hs) k k = ContinuousLinearMap.id ℂ H :=
  JaffardSpace.idMatrix_apply_self k

/-- Off-diagonal entrywise evaluation of `1 : JaffardClass hX H hs`. -/
@[simp, grind =]
theorem one_apply_of_ne {k l : X} (hkl : k ≠ l) :
    (1 : JaffardClass hX H hs) k l = 0 :=
  JaffardSpace.idMatrix_apply_of_ne hkl

/-- Entrywise evaluation of `A * B` in `JaffardClass hX H hs`. -/
@[simp, grind =]
theorem mul_apply (A B : JaffardClass hX H hs) (k l : X) :
    (A * B) k l = ∑' n : X, (A k n).comp (B n l) :=
  JaffardSpace.mul_apply hX hs A.toJaffardSpace B.toJaffardSpace k l

/-- Entrywise evaluation of `star A` in `JaffardClass hX H hs`. -/
@[simp, grind =]
theorem star_apply (A : JaffardClass hX H hs) (k l : X) :
    (star A) k l = ContinuousLinearMap.adjoint (A l k) :=
  JaffardSpace.star_apply A.toJaffardSpace k l

/-- Quasi-submultiplicative Jaffard-norm bound `‖A * B‖ ≤ C * ‖A‖ * ‖B‖` on
`JaffardClass hX H hs`. -/
theorem exists_norm_mul_le :
    ∃ C > 0, ∀ A B : JaffardClass hX H hs, ‖A * B‖ ≤ C * ‖A‖ * ‖B‖ := by
  obtain ⟨C, hC_pos, hC⟩ := JaffardSpace.exists_norm_mul_le (H := H) hX hs
  exact ⟨C, hC_pos, fun A B ↦ hC A.toJaffardSpace B.toJaffardSpace⟩

/-- The multiplicative identity `1 : JaffardClass hX H hs` has Jaffard norm at most `1`. -/
theorem norm_one_le : ‖(1 : JaffardClass hX H hs)‖ ≤ 1 :=
  JaffardSpace.norm_idMatrix_le

/-- When `X` is nonempty and `H` is nontrivial, `‖(1 : JaffardClass hX H hs)‖ = 1`. -/
theorem norm_one [Nonempty X] [Nontrivial H] : ‖(1 : JaffardClass hX H hs)‖ = 1 :=
  JaffardSpace.norm_idMatrix

/-- `NormOneClass` instance on `JaffardClass hX H hs` when `X` is nonempty and `H` is
nontrivial. -/
instance instNormOneClass [Nonempty X] [Nontrivial H] :
    NormOneClass (JaffardClass hX H hs) where
  norm_one := norm_one

end JaffardClass

/-! ### Section 3: `JaffardAlgebra` — Unital Banach `⋆`-Algebra and `ℓ^2` `⋆`-Subalgebra -/

/-- The Jaffard Banach `⋆`-algebra `(J_s(X; B(H)), |||·|||_{J_s})` for relatively separated
`X ⊆ ℝ^d`, Hilbert space `H`, and `s > d`, equipped with the left-regular operator norm
`‖A‖ := ‖JaffardSpace.leftMulCLM hX hs A.toJaffardSpace‖`. -/
structure JaffardAlgebra {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ} (hs : (d : ℝ) < s) : Type _ where
  /-- Underlying element of `JaffardSpace X H s`. -/
  toJaffardSpace : JaffardSpace X H s

namespace JaffardAlgebra

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {hX : IsRelativelySeparated X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {s : ℝ} {hs : (d : ℝ) < s}

/-- Coercion of `A : JaffardAlgebra hX H hs` to its operator-valued matrix
`X → X → (H →L[ℂ] H)`. -/
noncomputable instance instCoeFun :
    CoeFun (JaffardAlgebra hX H hs) (fun _ ↦ X → X → (H →L[ℂ] H)) where
  coe A := ⇑A.toJaffardSpace

/-- Evaluating `JaffardAlgebra.mk A` at `(k, l)` returns `A k l`. -/
@[simp, grind =]
theorem mk_apply (A : JaffardSpace X H s) (k l : X) :
    (⟨A⟩ : JaffardAlgebra hX H hs) k l = A k l := by
  rfl

/-- Two elements of `JaffardAlgebra hX H hs` coincide iff all `(k, l)` entries agree. -/
@[ext]
theorem ext {A B : JaffardAlgebra hX H hs} (h : ∀ k l : X, A k l = B k l) : A = B := by
  cases A with | mk a =>
  cases B with | mk b =>
  exact congrArg mk (JaffardSpace.ext h)

/-- Normed unital ring structure on `JaffardAlgebra hX H hs` with norm
`‖A‖ = ‖JaffardSpace.leftMulCLM hX hs A.toJaffardSpace‖`. -/
noncomputable instance instNormedRing : NormedRing (JaffardAlgebra hX H hs) where
  zero := ⟨0⟩
  add A B := ⟨A.toJaffardSpace + B.toJaffardSpace⟩
  neg A := ⟨-A.toJaffardSpace⟩
  sub A B := ⟨A.toJaffardSpace - B.toJaffardSpace⟩
  nsmul n A := ⟨n • A.toJaffardSpace⟩
  zsmul n A := ⟨n • A.toJaffardSpace⟩
  one := ⟨JaffardSpace.idMatrix⟩
  mul A B := ⟨JaffardSpace.mul hX hs A.toJaffardSpace B.toJaffardSpace⟩
  norm A := ‖JaffardSpace.leftMulCLM hX hs A.toJaffardSpace‖
  dist A B :=
    dist (JaffardSpace.leftMulCLM hX hs A.toJaffardSpace)
      (JaffardSpace.leftMulCLM hX hs B.toJaffardSpace)
  edist A B :=
    edist (JaffardSpace.leftMulCLM hX hs A.toJaffardSpace)
      (JaffardSpace.leftMulCLM hX hs B.toJaffardSpace)
  add_assoc A B C := congrArg mk (add_assoc A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace)
  zero_add A := congrArg mk (zero_add A.toJaffardSpace)
  add_zero A := congrArg mk (add_zero A.toJaffardSpace)
  nsmul_zero A := congrArg mk (zero_nsmul A.toJaffardSpace)
  nsmul_succ n A := congrArg mk (succ_nsmul A.toJaffardSpace n)
  zsmul_zero' A := congrArg mk (zero_zsmul A.toJaffardSpace)
  zsmul_succ' n A := congrArg mk (SubNegMonoid.zsmul_succ' n A.toJaffardSpace)
  zsmul_neg' n A := congrArg mk (SubNegMonoid.zsmul_neg' n A.toJaffardSpace)
  neg_add_cancel A := congrArg mk (neg_add_cancel A.toJaffardSpace)
  add_comm A B := congrArg mk (add_comm A.toJaffardSpace B.toJaffardSpace)
  sub_eq_add_neg A B := congrArg mk (sub_eq_add_neg A.toJaffardSpace B.toJaffardSpace)
  one_mul A := congrArg mk (JaffardSpace.idMatrix_mul hX hs A.toJaffardSpace)
  mul_one A := congrArg mk (JaffardSpace.mul_idMatrix hX hs A.toJaffardSpace)
  mul_assoc A B C := congrArg mk <|
    JaffardSpace.mul_assoc hX hs A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace
  zero_mul A := congrArg mk (JaffardSpace.zero_mul hX hs A.toJaffardSpace)
  mul_zero A := congrArg mk (JaffardSpace.mul_zero hX hs A.toJaffardSpace)
  left_distrib A B C :=
    congrArg mk (JaffardSpace.mul_add hX hs A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace)
  right_distrib A B C :=
    congrArg mk (JaffardSpace.add_mul hX hs A.toJaffardSpace B.toJaffardSpace C.toJaffardSpace)
  dist_self A := dist_self _
  dist_comm A B := dist_comm _ _
  dist_triangle A B C := dist_triangle _ _ _
  edist_dist A B := edist_dist _ _
  dist_eq A B := by
    change dist (JaffardSpace.leftMulCLM hX hs A.toJaffardSpace)
        (JaffardSpace.leftMulCLM hX hs B.toJaffardSpace) =
      ‖JaffardSpace.leftMulCLM hX hs (-A.toJaffardSpace + B.toJaffardSpace)‖
    rw [dist_eq_norm_neg_add, map_add, map_neg]
  eq_of_dist_eq_zero {A B} h := by
    have hsub : JaffardSpace.leftMulCLM hX hs (A.toJaffardSpace - B.toJaffardSpace) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact eq_of_dist_eq_zero h
    have hnorm : ‖A.toJaffardSpace - B.toJaffardSpace‖ ≤ 0 :=
      (JaffardSpace.norm_le_norm_leftMulCLM hX hs _).trans (by rw [hsub, norm_zero])
    exact congrArg mk (sub_eq_zero.mp (norm_le_zero_iff.mp hnorm))
  norm_mul_le A B := by
    change ‖JaffardSpace.leftMulCLM hX hs
        (JaffardSpace.mul hX hs A.toJaffardSpace B.toJaffardSpace)‖ ≤
      ‖JaffardSpace.leftMulCLM hX hs A.toJaffardSpace‖ *
        ‖JaffardSpace.leftMulCLM hX hs B.toJaffardSpace‖
    rw [JaffardSpace.leftMulCLM_mul]
    exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Unital `ℂ`-algebra structure on `JaffardAlgebra hX H hs`. -/
noncomputable instance instAlgebra : Algebra ℂ (JaffardAlgebra hX H hs) :=
  @Algebra.ofModule ℂ (JaffardAlgebra hX H hs) _ _
    { smul c A := mk (c • A.toJaffardSpace)
      one_smul A := congrArg mk (one_smul ℂ A.toJaffardSpace)
      mul_smul a b A := congrArg mk (mul_smul a b A.toJaffardSpace)
      smul_zero a := congrArg mk (smul_zero a)
      smul_add a A B := congrArg mk (smul_add a A.toJaffardSpace B.toJaffardSpace)
      add_smul a b A := congrArg mk (add_smul a b A.toJaffardSpace)
      zero_smul A := congrArg mk (zero_smul ℂ A.toJaffardSpace) }
    (fun c A B ↦
      congrArg mk (JaffardSpace.smul_mul_assoc hX hs c A.toJaffardSpace B.toJaffardSpace))
    (fun c A B ↦
      congrArg mk (JaffardSpace.mul_smul_comm hX hs c A.toJaffardSpace B.toJaffardSpace))

/-- Normed unital `ℂ`-algebra structure on `JaffardAlgebra hX H hs`. -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℂ (JaffardAlgebra hX H hs) where
  norm_smul_le c A := by
    change ‖JaffardSpace.leftMulCLM hX hs (c • A.toJaffardSpace)‖ ≤
      ‖c‖ * ‖JaffardSpace.leftMulCLM hX hs A.toJaffardSpace‖
    rw [map_smul, norm_smul]

/-- `⋆`-ring structure on `JaffardAlgebra hX H hs` given by conjugate-transpose involution. -/
noncomputable instance instStarRing : StarRing (JaffardAlgebra hX H hs) where
  star A := ⟨star A.toJaffardSpace⟩
  star_involutive A := congrArg mk (star_involutive A.toJaffardSpace)
  star_mul A B :=
    congrArg mk (JaffardSpace.star_mul hX hs A.toJaffardSpace B.toJaffardSpace)
  star_add A B := congrArg mk (star_add A.toJaffardSpace B.toJaffardSpace)

/-- `StarModule ℂ` compatibility `star (c • A) = star c • star A` on `JaffardAlgebra`. -/
noncomputable instance instStarModule : StarModule ℂ (JaffardAlgebra hX H hs) where
  star_smul c A := congrArg mk (star_smul c A.toJaffardSpace)

/-- Definitional formula for the norm on `JaffardAlgebra hX H hs`. -/
theorem norm_def (A : JaffardAlgebra hX H hs) :
    ‖A‖ = ‖JaffardSpace.leftMulCLM hX hs A.toJaffardSpace‖ := by
  rfl

/-- Unconditional upper bound `‖(1 : JaffardAlgebra hX H hs)‖ ≤ 1`. -/
theorem norm_one_le : ‖(1 : JaffardAlgebra hX H hs)‖ ≤ 1 := by
  change ‖JaffardSpace.leftMulCLM hX hs JaffardSpace.idMatrix‖ ≤ 1
  rw [JaffardSpace.leftMulCLM_idMatrix]
  exact ContinuousLinearMap.norm_id_le

/-- When `X` is nonempty and `H` is nontrivial, the unit of `JaffardAlgebra hX H hs` has norm
`1`. -/
instance instNormOneClass [Nonempty X] [Nontrivial H] :
    NormOneClass (JaffardAlgebra hX H hs) where
  norm_one := by
    have hid_ne : (JaffardSpace.idMatrix : JaffardSpace X H s) ≠ 0 := by
      intro h0
      have h1 : ‖(JaffardSpace.idMatrix : JaffardSpace X H s)‖ = 1 := JaffardSpace.norm_idMatrix
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hnt : Nontrivial (JaffardSpace X H s) := ⟨⟨JaffardSpace.idMatrix, 0, hid_ne⟩⟩
    change ‖JaffardSpace.leftMulCLM hX hs JaffardSpace.idMatrix‖ = 1
    rw [JaffardSpace.leftMulCLM_idMatrix]
    exact ContinuousLinearMap.norm_id

/-- The Jaffard norm `‖A.toJaffardSpace‖` is dominated by the Banach algebra norm `‖A‖`. -/
theorem norm_toJaffardSpace_le (A : JaffardAlgebra hX H hs) :
    ‖A.toJaffardSpace‖ ≤ ‖A‖ :=
  JaffardSpace.norm_le_norm_leftMulCLM hX hs A.toJaffardSpace

/-- Equivalence of the Banach algebra norm `‖A‖` on `JaffardAlgebra hX H hs` with the underlying
Jaffard norm `‖A.toJaffardSpace‖`. -/
theorem exists_norm_equiv :
    ∃ K₁ > 0, ∃ K₂ > 0, ∀ A : JaffardAlgebra hX H hs,
      K₁ * ‖A‖ ≤ ‖A.toJaffardSpace‖ ∧ ‖A.toJaffardSpace‖ ≤ K₂ * ‖A‖ := by
  obtain ⟨C, hC_pos, hC⟩ := JaffardSpace.exists_norm_leftMulCLM_le (H := H) hX hs
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, 1, zero_lt_one, fun A ↦ ⟨?_, ?_⟩⟩
  · exact (inv_mul_le_iff₀ hC_pos).mpr (hC A.toJaffardSpace)
  · simpa only [one_mul] using norm_toJaffardSpace_le A

/-- Continuous linear equivalence between `JaffardAlgebra hX H hs` and `JaffardSpace X H s`. -/
noncomputable def toJaffardSpaceCLE :
    JaffardAlgebra hX H hs ≃L[ℂ] JaffardSpace X H s :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := toJaffardSpace
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1 fun A ↦ by
        change ‖A.toJaffardSpace‖ ≤ 1 * ‖A‖
        simpa only [one_mul] using norm_toJaffardSpace_le A)
    (LinearMap.mkContinuous
      { toFun := mk
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      ‖JaffardSpace.leftMulCLM (H := H) hX hs‖ fun B ↦ JaffardSpace.norm_leftMulCLM_le hX hs B)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `toJaffardSpaceCLE` extracts `A.toJaffardSpace`. -/
@[simp]
theorem toJaffardSpaceCLE_apply (A : JaffardAlgebra hX H hs) :
    toJaffardSpaceCLE A = A.toJaffardSpace := by
  rfl

/-- `toJaffardSpaceCLE.symm` wraps `A : JaffardSpace X H s` into `JaffardAlgebra hX H hs`. -/
@[simp]
theorem toJaffardSpaceCLE_symm_apply (A : JaffardSpace X H s) :
    (toJaffardSpaceCLE (hX := hX) (H := H) (hs := hs)).symm A = ⟨A⟩ := by
  rfl

/-- `JaffardAlgebra hX H hs` is a Banach algebra (`CompleteSpace`). -/
instance instCompleteSpace : CompleteSpace (JaffardAlgebra hX H hs) :=
  (completeSpace_congr
    (e := (toJaffardSpaceCLE (hX := hX) (H := H) (hs := hs)).toEquiv)
    (toJaffardSpaceCLE (hX := hX) (H := H) (hs := hs)).isUniformEmbedding).mpr inferInstance

/-- Simp projection of `0` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_zero : (0 : JaffardAlgebra hX H hs).toJaffardSpace = 0 := by rfl

/-- Simp projection of `1` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_one :
    (1 : JaffardAlgebra hX H hs).toJaffardSpace = JaffardSpace.idMatrix := by rfl

/-- Simp projection of `A + B` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_add (A B : JaffardAlgebra hX H hs) :
    (A + B).toJaffardSpace = A.toJaffardSpace + B.toJaffardSpace := by rfl

/-- Simp projection of `-A` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_neg (A : JaffardAlgebra hX H hs) :
    (-A).toJaffardSpace = -A.toJaffardSpace := by rfl

/-- Simp projection of `A - B` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_sub (A B : JaffardAlgebra hX H hs) :
    (A - B).toJaffardSpace = A.toJaffardSpace - B.toJaffardSpace := by rfl

/-- Simp projection of `c • A` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_smul (c : ℂ) (A : JaffardAlgebra hX H hs) :
    (c • A).toJaffardSpace = c • A.toJaffardSpace := by rfl

/-- Simp projection of `A * B` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_mul (A B : JaffardAlgebra hX H hs) :
    (A * B).toJaffardSpace = JaffardSpace.mul hX hs A.toJaffardSpace B.toJaffardSpace := by rfl

/-- Simp projection of `star A` from `JaffardAlgebra` to `JaffardSpace`. -/
@[simp]
theorem toJaffardSpace_star (A : JaffardAlgebra hX H hs) :
    (star A).toJaffardSpace = star A.toJaffardSpace := by rfl

/-- Continuity of the conjugate-transpose involution `star` on `JaffardAlgebra hX H hs`. -/
instance instContinuousStar : ContinuousStar (JaffardAlgebra hX H hs) where
  continuous_star := by
    let e := toJaffardSpaceCLE (hX := hX) (H := H) (hs := hs)
    have h : (star : JaffardAlgebra hX H hs → JaffardAlgebra hX H hs) =
        fun A ↦ e.symm (star (e A)) := by
      ext A k l
      simp [e]
    rw [h]
    exact e.symm.continuous.comp (continuous_star.comp e.continuous)

/-- Canonical unital `⋆`-algebra isomorphism between `JaffardAlgebra hX H hs` and
`JaffardClass hX H hs`. -/
noncomputable def toJaffardClassStarAlgEquiv :
    JaffardAlgebra hX H hs ≃⋆ₐ[ℂ] JaffardClass hX H hs where
  toFun A := ⟨A.toJaffardSpace⟩
  invFun A := ⟨A.toJaffardSpace⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Applying `toJaffardClassStarAlgEquiv` preserves `toJaffardSpace`. -/
@[simp]
theorem toJaffardClassStarAlgEquiv_apply (A : JaffardAlgebra hX H hs) :
    toJaffardClassStarAlgEquiv A = ⟨A.toJaffardSpace⟩ := by
  rfl

/-- Applying `toJaffardClassStarAlgEquiv.symm` preserves `toJaffardSpace`. -/
@[simp]
theorem toJaffardClassStarAlgEquiv_symm_apply (A : JaffardClass hX H hs) :
    toJaffardClassStarAlgEquiv.symm A = ⟨A.toJaffardSpace⟩ := by
  rfl

/-- Unit-sphere supremum formula for the Banach algebra norm on `JaffardAlgebra hX H hs` over
`JaffardSpace X H s`:
`‖A‖ = sSup { r | ∃ B : JaffardSpace X H s, ‖B‖ = 1 ∧ r = ‖mul hX hs A.toJaffardSpace B‖ }`. -/
theorem norm_eq_sSup_unit (A : JaffardAlgebra hX H hs) :
    ‖A‖ =
      sSup {r : ℝ | ∃ B : JaffardSpace X H s,
        ‖B‖ = 1 ∧ r = ‖JaffardSpace.mul hX hs A.toJaffardSpace B‖} :=
  JaffardSpace.norm_leftMulCLM_eq_sSup_unit hX hs A.toJaffardSpace

/-- Unit-sphere supremum formula for the Banach algebra norm on `JaffardAlgebra hX H hs` phrased
directly over `JaffardClass hX H hs`. -/
theorem norm_eq_sSup_unit_jaffardClass (A : JaffardAlgebra hX H hs) :
    ‖A‖ =
      sSup {r : ℝ | ∃ B : JaffardClass hX H hs,
        ‖B‖ = 1 ∧ r = ‖toJaffardClassStarAlgEquiv A * B‖} := by
  rw [norm_eq_sSup_unit]
  congr 1
  ext r
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨⟨B⟩, hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B.toJaffardSpace, hB, rfl⟩

/-- Entrywise evaluation of `0 : JaffardAlgebra hX H hs`. -/
@[grind =]
theorem zero_apply (k l : X) : (0 : JaffardAlgebra hX H hs) k l = 0 :=
  JaffardSpace.zero_apply k l

/-- Entrywise evaluation of `A + B` in `JaffardAlgebra hX H hs`. -/
@[grind =]
theorem add_apply (A B : JaffardAlgebra hX H hs) (k l : X) : (A + B) k l = A k l + B k l :=
  JaffardSpace.add_apply A.toJaffardSpace B.toJaffardSpace k l

/-- Entrywise evaluation of `-A` in `JaffardAlgebra hX H hs`. -/
@[grind =]
theorem neg_apply (A : JaffardAlgebra hX H hs) (k l : X) : (-A) k l = -A k l :=
  JaffardSpace.neg_apply A.toJaffardSpace k l

/-- Entrywise evaluation of `A - B` in `JaffardAlgebra hX H hs`. -/
@[grind =]
theorem sub_apply (A B : JaffardAlgebra hX H hs) (k l : X) : (A - B) k l = A k l - B k l :=
  JaffardSpace.sub_apply A.toJaffardSpace B.toJaffardSpace k l

/-- Entrywise evaluation of `c • A` in `JaffardAlgebra hX H hs`. -/
@[grind =]
theorem smul_apply (c : ℂ) (A : JaffardAlgebra hX H hs) (k l : X) :
    (c • A) k l = c • A k l :=
  JaffardSpace.smul_apply c A.toJaffardSpace k l

/-- Diagonal entrywise evaluation of `1 : JaffardAlgebra hX H hs`. -/
@[grind =]
theorem one_apply_self (k : X) :
    (1 : JaffardAlgebra hX H hs) k k = ContinuousLinearMap.id ℂ H :=
  JaffardSpace.idMatrix_apply_self k

/-- Off-diagonal entrywise evaluation of `1 : JaffardAlgebra hX H hs`. -/
@[grind =]
theorem one_apply_of_ne {k l : X} (hkl : k ≠ l) :
    (1 : JaffardAlgebra hX H hs) k l = 0 :=
  JaffardSpace.idMatrix_apply_of_ne hkl

/-- Entrywise evaluation of `A * B` in `JaffardAlgebra hX H hs`. -/
@[grind =]
theorem mul_apply (A B : JaffardAlgebra hX H hs) (k l : X) :
    (A * B) k l = ∑' n : X, (A k n).comp (B n l) :=
  JaffardSpace.mul_apply hX hs A.toJaffardSpace B.toJaffardSpace k l

/-- Entrywise evaluation of `star A` in `JaffardAlgebra hX H hs`. -/
@[grind =]
theorem star_apply (A : JaffardAlgebra hX H hs) (k l : X) :
    (star A) k l = ContinuousLinearMap.adjoint (A l k) :=
  JaffardSpace.star_apply A.toJaffardSpace k l

end JaffardAlgebra

/-! ### Canonical `⋆`-algebra embedding into `B(ℓ^2(X; H))` and `jaffardStarSubalgebra` -/

section Lp2Embedding

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Canonical unital `⋆`-algebra homomorphism embedding `JaffardAlgebra hX H hs` into the
`C⋆`-algebra `lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2`. -/
noncomputable def toLp2StarAlgHom (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    JaffardAlgebra hX H hs →⋆ₐ[ℂ] (lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) where
  toFun A := jaffardToLpCLM hX hs 2 A.toJaffardSpace
  map_one' := jaffardToLpCLM_idMatrix hX hs 2 ENNReal.ofNat_ne_top
  map_mul' A B :=
    jaffardToLpCLM_mul hX hs 2 ENNReal.ofNat_ne_top A.toJaffardSpace B.toJaffardSpace
  map_zero' := map_zero (jaffardToLpCLM hX hs 2)
  map_add' A B := map_add (jaffardToLpCLM hX hs 2) A.toJaffardSpace B.toJaffardSpace
  commutes' c := by
    change jaffardToLpCLM hX hs 2 (c • JaffardSpace.idMatrix) =
      algebraMap ℂ (lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) c
    rw [map_smul, jaffardToLpCLM_idMatrix hX hs 2 ENNReal.ofNat_ne_top,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := jaffardToLpCLM_star hX hs A.toJaffardSpace

/-- Applying `toLp2StarAlgHom` evaluates `jaffardToLpCLM hX hs 2` on `A.toJaffardSpace`. -/
@[simp, grind =]
theorem toLp2StarAlgHom_apply (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardAlgebra hX H hs) :
    toLp2StarAlgHom (H := H) hX hs A = jaffardToLpCLM hX hs 2 A.toJaffardSpace := by
  rfl

/-- Taking the `(k, l)` operator-matrix entry of `toLp2StarAlgHom hX hs A` recovers `A k l`. -/
@[grind =]
theorem lpMatrixEntry_toLp2StarAlgHom (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (A : JaffardAlgebra hX H hs) (k l : X) :
    lpMatrixEntry (toLp2StarAlgHom (H := H) hX hs A) k l = A k l :=
  lpMatrixEntry_jaffardToLpCLM hX hs 2 A.toJaffardSpace k l

/-- Injectivity of `toLp2StarAlgHom hX hs`. -/
theorem toLp2StarAlgHom_injective (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    Function.Injective (toLp2StarAlgHom (H := H) hX hs) := by
  intro A B hAB
  cases A with | mk a =>
  cases B with | mk b =>
  exact congrArg JaffardAlgebra.mk (jaffardToLpCLM_injective hX hs 2 hAB)

/-- Continuity of `toLp2StarAlgHom hX hs` on `JaffardAlgebra hX H hs`. -/
theorem continuous_toLp2StarAlgHom (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    Continuous (toLp2StarAlgHom (H := H) hX hs) :=
  (jaffardToLpCLM (H := H) hX hs 2).continuous.comp
    (JaffardAlgebra.toJaffardSpaceCLE (hX := hX) (H := H) (hs := hs)).continuous

/-- Operator-norm bound
`‖toLp2StarAlgHom hX hs A‖ ≤ ‖jaffardToLpCLM hX hs 2‖ * ‖A.toJaffardSpace‖` for all
`A : JaffardAlgebra hX H hs`. -/
theorem norm_toLp2StarAlgHom_le_mul_norm_toJaffardSpace (hX : IsRelativelySeparated X) {s : ℝ}
    (hs : (d : ℝ) < s) (A : JaffardAlgebra hX H hs) :
    ‖toLp2StarAlgHom (H := H) hX hs A‖ ≤
      ‖jaffardToLpCLM (H := H) hX hs 2‖ * ‖A.toJaffardSpace‖ :=
  (jaffardToLpCLM hX hs 2).le_opNorm A.toJaffardSpace

end Lp2Embedding

/-- The Jaffard unital `⋆`-subalgebra of `lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2`,
defined as the range of `toLp2StarAlgHom hX hs`. -/
noncomputable def jaffardStarSubalgebra {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ} (hs : (d : ℝ) < s) :
    StarSubalgebra ℂ (lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) :=
  (toLp2StarAlgHom (H := H) hX hs).range

/-- A bounded operator `T` on `lp (fun _ : X ↦ H) 2` lies in `jaffardStarSubalgebra hX H hs` if
and only if its matrix representation `lpMatrixEntry T` satisfies `MemJaffard s`. -/
@[simp, grind =]
theorem mem_jaffardStarSubalgebra_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ} (hs : (d : ℝ) < s)
    (T : lp (fun _ : X ↦ H) 2 →L[ℂ] lp (fun _ : X ↦ H) 2) :
    T ∈ jaffardStarSubalgebra hX H hs ↔ MemJaffard s (lpMatrixEntry T) := by
  change T ∈ (toLp2StarAlgHom (H := H) hX hs).toAlgHom.range ↔ _
  rw [AlgHom.mem_range, ← mem_range_jaffardToLpCLM_iff hX hs ENNReal.ofNat_ne_top T]
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A.toJaffardSpace, hA⟩
  · rintro ⟨B, hB⟩
    exact ⟨⟨B⟩, hB⟩

end Papers.arxiv_2501_09603
