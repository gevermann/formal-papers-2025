module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaonan Dong, Tanvi Wadhawan, "A Note on
   the Constants in Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order
   Subspaces", arXiv:2512.14570, https://arxiv.org/abs/2512.14570, DOI:
   https://doi.org/10.1007/s10915-026-03422-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14570.Defs
public import Papers.arxiv_2512_14570.Interval
public import Papers.arxiv_2512_14570.SimplexBasis
public import Papers.arxiv_2512_14570.Tetrahedron
public import Papers.arxiv_2512_14570.Triangle

/-!
# Main Theorems, Constant Comparisons, and Sharpness Witnesses

This module assembles the headline results of Zhaonan Dong and Tanvi Wadhawan, *On the constants
in inverse trace inequalities for polynomials orthogonal to lower-order subspaces*
(`arXiv:2512.14570`, `Inverse_estimate.tex`):

- `d_simplex_inverse_trace_inequality`: Section 4 $d$-simplex inverse trace inequality on any
  $d$-dimensional simplex $T$ ($d \ge 1$).
- `main_inverse_trace_inequality`: Theorem 1.1, stated on any $d$-dimensional simplex $T$ and face
  $F = (T.\mathrm{faceOpposite}\; i).\mathrm{closedInterior}$ for all $-1 \le n \le p$.
- `inverseTraceConst_lt_warburtonHesthaven` and `inverseTraceConst_neg_one`: exact comparison
  with the classical Warburton–Hesthaven constant $\frac{(p + 1)(p + d)}{d}$ from Section 1
  and Remark 4.1 of `Inverse_estimate.tex`.
- `main_inverse_trace_sharp` and `nonvacuous_witness_1d_2d_3d`: exact sharpness for every
  $d \ge 1$ and $-1 \le n < p$, together with explicit non-degenerate 1D, 2D, and 3D witnesses.

## Source correspondence

- `Inverse_estimate.tex` Section 1, Theorem 1.1:
  `main_inverse_trace_inequality`, `main_inverse_trace_inequality_faceOpposite`.
- `Inverse_estimate.tex` Section 1 & Section 4, Remark 4.1 (Warburton–Hesthaven comparison):
  `inverseTraceConst_lt_warburtonHesthaven`, `inverseTraceConst_neg_one`,
  `main_inverse_trace_inequality_neg_one`.
- `Inverse_estimate.tex` Section 4 (Inverse inequality on the $d$-dimensional simplex):
  `d_simplex_inverse_trace_inequality`.
-/

public section

namespace Papers.arxiv_2512_14570

open MeasureTheory

/-! ### Explicit inverse trace constant and comparison with Warburton–Hesthaven -/

/-- The sharp inverse trace constant $\frac{(p - n)(p + n + 1 + d)}{d}$ for polynomials in
$\mathbb{P}_p(T)$ orthogonal to $\mathbb{P}_n(T)$ on a $d$-dimensional simplex. -/
noncomputable def inverseTraceConst (d p : ℕ) (n : ℤ) : ℝ :=
  ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) / d

theorem inverseTraceConst_def (d p : ℕ) (n : ℤ) :
    inverseTraceConst d p n = ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) / d := by
  unfold inverseTraceConst; rfl

/-- The classical Warburton–Hesthaven inverse trace constant $\frac{(p + 1)(p + d)}{d}$ for
general polynomials in $\mathbb{P}_p(T)$. -/
noncomputable def warburtonHesthavenConst (d p : ℕ) : ℝ :=
  ((p : ℝ) + 1) * ((p : ℝ) + d) / d

theorem warburtonHesthavenConst_def (d p : ℕ) :
    warburtonHesthavenConst d p = ((p : ℝ) + 1) * ((p : ℝ) + d) / d := by
  unfold warburtonHesthavenConst; rfl

/-- When $n = -1$ (so $\Pi_T^{-1} \xi = 0$), the new constant coincides with the classical
Warburton–Hesthaven constant (`Inverse_estimate.tex`, line 119). -/
@[simp]
theorem inverseTraceConst_neg_one (d p : ℕ) :
    inverseTraceConst d p (-1) = warburtonHesthavenConst d p := by
  rw [inverseTraceConst_def, warburtonHesthavenConst_def]
  push_cast
  ring

/-- For every dimension $d \ge 1$ and every $n \ge 0$ (in particular $0 \le n \le p$), the new
inverse trace constant is strictly smaller than the Warburton–Hesthaven constant
(`Inverse_estimate.tex`, line 119). -/
theorem inverseTraceConst_lt_warburtonHesthaven {d : ℕ} [NeZero d] (p : ℕ) {n : ℤ}
    (hn : 0 ≤ n) :
    inverseTraceConst d p n < warburtonHesthavenConst d p := by
  rw [inverseTraceConst_def, warburtonHesthavenConst_def]
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine div_lt_div_of_pos_right ?_ hd
  have hdiff : ((p : ℝ) + 1) * ((p : ℝ) + d) - ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) =
      ((n : ℝ) + 1) * ((n : ℝ) + d) := by ring
  have hpos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + d) := by positivity
  linarith

/-! ### Theorem 1.1 and Section 4: General $d$-simplex inverse trace inequality -/

/-- **Section 4 ($d$-simplex inverse trace inequality, `Inverse_estimate.tex`)**:
Inverse trace inequality on a $d$-dimensional simplex $T$ ($d \ge 1$) with face
$F \subset \partial T$ opposite vertex $i$, for any $\xi \in \mathbb{P}_p(T)$ and
$-1 \le n \le p$. -/
theorem d_simplex_inverse_trace_inequality {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ξ ∈ polySubspace d p) :
    ∫ x in FiniteElement.simplexFace T i, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[d - 1] ≤
      inverseTraceConst d p n * ((T.faceOpposite i).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  rw [inverseTraceConst_def]
  exact simplex_inverse_trace_inequality T i p hn hnp hξ

/-- **Theorem 1.1** (`Inverse_estimate.tex`, Section 1): Sharp inverse trace inequality for
polynomials in
$\mathbb{P}_p(T)$ orthogonal to $\mathbb{P}_n(T)$ ($-1 \le n \le p$, with $\Pi_T^{-1} \xi := 0$)
on any $d$-dimensional simplex $T$ ($d \ge 1$) and any $(d - 1)$-dimensional face
$F \subset \partial T$. -/
theorem main_inverse_trace_inequality {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ξ ∈ polySubspace d p) :
    ∫ x in FiniteElement.simplexFace T i, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[d - 1] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) / d *
        ((T.faceOpposite i).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 :=
  simplex_inverse_trace_inequality T i p hn hnp hξ

/-- Equivalent form of Theorem 1.1 written directly over `(T.faceOpposite i).closedInterior`. -/
theorem main_inverse_trace_inequality_faceOpposite {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n ≤ p)
    {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ξ ∈ polySubspace d p) :
    ∫ x in (T.faceOpposite i).closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[d - 1] ≤
      ((p : ℝ) - n) * ((p : ℝ) + n + 1 + d) / d *
        ((T.faceOpposite i).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  rw [← simplexFace_eq_faceOpposite_closedInterior T i]
  exact main_inverse_trace_inequality T i p hn hnp hξ

/-- Specialization of Theorem 1.1 to $n = -1$ ($\Pi_T^{-1} \xi = 0$), recovering the classical
Warburton–Hesthaven inverse trace inequality (`Inverse_estimate.tex`, lines 113 & 119). -/
theorem main_inverse_trace_inequality_neg_one {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {ξ : EuclideanSpace ℝ (Fin d) → ℝ} (hξ : ξ ∈ polySubspace d p) :
    ∫ x in FiniteElement.simplexFace T i, (ξ x) ^ 2 ∂μHE[d - 1] ≤
      warburtonHesthavenConst d p * ((T.faceOpposite i).volume / T.volume) *
        ∫ x in T.closedInterior, (ξ x) ^ 2 := by
  have h := d_simplex_inverse_trace_inequality T i p (n := -1) le_rfl (by omega) hξ
  simpa [l2ProjSimplex_neg_one, inverseTraceConst_neg_one] using h

/-! ### Exact sharpness and non-vacuity witnesses -/

/-- **Exact sharpness of Theorem 1.1**: for every $d \ge 1$, every $d$-simplex $T$, every face $i$,
and every $-1 \le n < p$, there exists $\xi \in \mathbb{P}_p(T)$ with strictly positive residual
$L^2(T)$ norm attaining equality in Theorem 1.1. -/
theorem main_inverse_trace_sharp {d : ℕ} [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    (p : ℕ) {n : ℤ} (hn : -1 ≤ n) (hnp : n < p) :
    ∃ ξ ∈ polySubspace d p,
      0 < ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∧
      ∫ x in FiniteElement.simplexFace T i, (ξ x - l2ProjSimplex T n ξ x) ^ 2 ∂μHE[d - 1] =
        inverseTraceConst d p n * ((T.faceOpposite i).volume / T.volume) *
          ∫ x in T.closedInterior, (ξ x - l2ProjSimplex T n ξ x) ^ 2 := by
  rw [inverseTraceConst_def]
  exact simplex_inverse_trace_sharp T i p hn hnp

/-- Non-vacuity witness on genuine non-degenerate 1D, 2D, and 3D simplices (`[-1, 1]`,
`refTrianglePaper`, and `refTetraPaper`) at degree $p = 2$, $n = 0$: the hypotheses of
Theorem 1.1 (Section 4) and its 1D, 2D (Section 3), and 3D specializations are jointly inhabited
with strictly positive residual $L^2$ norms attaining exact equality. -/
theorem nonvacuous_witness_1d_2d_3d :
    (∃ ξ₁ ∈ polySubspace1D 2,
      0 < ∫ x in Set.Icc (-1 : ℝ) 1, (ξ₁ x - l2ProjIcc (-1) 1 0 ξ₁ x) ^ 2 ∧
      |ξ₁ (-1) - l2ProjIcc (-1) 1 0 ξ₁ (-1)| ^ 2 =
        (((2 : ℕ) : ℝ) - (0 : ℤ)) * (((2 : ℕ) : ℝ) + (0 : ℤ) + 2) / |(1 : ℝ) - (-1)| *
          ∫ x in Set.Icc (-1 : ℝ) 1, (ξ₁ x - l2ProjIcc (-1) 1 0 ξ₁ x) ^ 2) ∧
    (∃ ξ₂ ∈ polySubspace 2 2,
      0 < ∫ x in refTrianglePaper.closedInterior,
        (ξ₂ x - l2ProjSimplex refTrianglePaper 0 ξ₂ x) ^ 2 ∧
      ∫ x in FiniteElement.simplexFace refTrianglePaper 2,
        (ξ₂ x - l2ProjSimplex refTrianglePaper 0 ξ₂ x) ^ 2 ∂μHE[1] =
        inverseTraceConst 2 2 0 *
          ((refTrianglePaper.faceOpposite 2).volume / refTrianglePaper.volume) *
          ∫ x in refTrianglePaper.closedInterior,
            (ξ₂ x - l2ProjSimplex refTrianglePaper 0 ξ₂ x) ^ 2) ∧
    (∃ ξ₃ ∈ polySubspace 3 2,
      0 < ∫ x in refTetraPaper.closedInterior,
        (ξ₃ x - l2ProjSimplex refTetraPaper 0 ξ₃ x) ^ 2 ∧
      ∫ x in FiniteElement.simplexFace refTetraPaper 3,
        (ξ₃ x - l2ProjSimplex refTetraPaper 0 ξ₃ x) ^ 2 ∂μHE[2] =
        inverseTraceConst 3 2 0 *
          ((refTetraPaper.faceOpposite 3).volume / refTetraPaper.volume) *
          ∫ x in refTetraPaper.closedInterior,
            (ξ₃ x - l2ProjSimplex refTetraPaper 0 ξ₃ x) ^ 2) :=
  ⟨interval_inverse_trace_sharp (a := -1) (b := 1) (by norm_num) 2 (n := 0) (by omega) (by omega),
   main_inverse_trace_sharp refTrianglePaper 2 2 (n := 0) (by omega) (by omega),
   main_inverse_trace_sharp refTetraPaper 3 2 (n := 0) (by omega) (by omega)⟩

end Papers.arxiv_2512_14570
