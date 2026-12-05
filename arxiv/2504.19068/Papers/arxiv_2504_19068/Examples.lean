module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osmin Ferrer, Kandy Ferrer, Jaffeth Cure,
   "Functions of bounded variation arising from a generalized two-normed space",
   arXiv:2504.19068 (v1), https://arxiv.org/abs/2504.19068v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2504_19068.BoundedVariation

/-!
# Concrete Examples, Sharpness Witnesses, and Discrepancy Counterexamples

This module formalizes the concrete examples and sharpness counterexamples of Section 4 of Osmin
Ferrer, Kandy Ferrer, and Jaffeth Cure, *Functions of bounded variation arising from a generalized
two-normed space* (`arXiv:2504.19068v1`), together with compiling counterexamples documenting the
second-slot subadditivity discrepancy and a non-degenerate proper-subset joint witness, under
standard Lean axioms.

Specifically, we formalize:
1. The imaginary diagonal curve $g(x) = (x i, x i)$ on $[a, b]$ in
   $(\mathbb{C}^2 \times \mathbb{C}, \|\cdot, \cdot\|)$ at direction $k = \sqrt{2}$, whose
   partition `2`-variation equals $2(b - a)$ for every subdivision, its total `2`-variation
   $2(b - a)$, and its symmetric `2`-norm self-evaluation $\|g, g\|_{2G} = 8 |a| (b - a)$.
2. The rational-irrational jump curve on $[\sqrt{3}, 2]$ at direction $k = -\frac{1}{2} i$, taking
   $(2i, -i)$ on rationals and $(0, 0)$ on irrationals, which is `(2, k)`-bounded by
   $\frac{\sqrt{5}}{2}$ yet attains partition `2`-variation $(2m + 1)\frac{\sqrt{5}}{2}$ along
   alternating rational-irrational subdivisions and therefore lacks bounded generalized
   `2`-variation.
3. Two counterexamples on genuine generalized two-normed spaces clarifying the compiled statement
   and proof of second-slot subadditivity on $\mathbb{W}^k \cap \mathbb{W}^l$: an unbounded
   supremum over $p \in \mathbb{W}^k \cap \mathbb{W}^l$ on `ofSeminormedSpaceSelf ℂ`, and two
   directions $0, \sqrt{2} \in \mathbb{C}$ on `complexPairTwoNorm` with identical slice subspaces
   $\mathbb{W}^0 = \mathbb{W}^{\sqrt{2}} = \top$ yet distinct `2`-variations $0 \ne 2$.
4. A joint intended-domain witness on the proper slice-linear subset
   `orthoPairSet ⊂ (ℂ × ℂ) × (ℂ × ℂ)` (`orthoPairTwoNorm`) simultaneously exhibiting proper left
   slices, strictly positive bounded `2`-variations along $k = (0, 1)$, $l = (0, 2)$, and
   $k + l = (0, 3)$, `(2, k)`-boundedness, subinterval additivity across $\frac{3}{2} \in [1, 2]$,
   and strictly positive `bvSymmetricTwoNorm` self-evaluation.

## Main declarations

* `Papers.arxiv_2504_19068.diagImagCurve`, `Papers.arxiv_2504_19068.diagImagCurveBV`,
  `Papers.arxiv_2504_19068.partitionTwoVariation_diagImagCurve`,
  `Papers.arxiv_2504_19068.hasBoundedTwoVariation_diagImagCurve`,
  `Papers.arxiv_2504_19068.twoVariation_diagImagCurve`,
  `Papers.arxiv_2504_19068.bvSymmetricTwoNorm_diagImagCurve_self`,
  `Papers.arxiv_2504_19068.bvSymmetricTwoNorm_diagImagCurve_self_pos`: the curve
  $g(x) = (x i, x i)$ at $k = \sqrt{2}$, its constant partition `2`-variation $2(b - a)$, and its
  symmetric `2`-norm self-evaluation $8 |a| (b - a)$.
* `Papers.arxiv_2504_19068.ratJumpDir`, `Papers.arxiv_2504_19068.ratJumpCurve`,
  `Papers.arxiv_2504_19068.sliceNorm_ratJumpCurve_of_not_irrational`,
  `Papers.arxiv_2504_19068.sliceNorm_ratJumpCurve_of_irrational`,
  `Papers.arxiv_2504_19068.sliceNorm_ratJumpCurve_le`,
  `Papers.arxiv_2504_19068.isTwoKBounded_ratJumpCurve`,
  `Papers.arxiv_2504_19068.exists_partitionTwoVariation_ratJumpCurve`,
  `Papers.arxiv_2504_19068.not_hasBoundedTwoVariation_ratJumpCurve`,
  `Papers.arxiv_2504_19068.exists_isTwoKBounded_and_not_hasBoundedTwoVariation`: the
  rational-irrational jump counterexample showing `(2, k)`-boundedness does not imply bounded
  generalized `2`-variation.
* `Papers.arxiv_2504_19068.unitCastCurve`,
  `Papers.arxiv_2504_19068.twoVariation_inl_unitCastCurve`,
  `Papers.arxiv_2504_19068.twoVariation_inr_unitCastCurve`,
  `Papers.arxiv_2504_19068.twoVariation_add_unitCastCurve`,
  `Papers.arxiv_2504_19068.ass_iii_proof_formula_exceeds_sum`,
  `Papers.arxiv_2504_19068.not_bddAbove_ass_iii_proof_set`,
  `Papers.arxiv_2504_19068.diagImagCurveZero`,
  `Papers.arxiv_2504_19068.complexPairTwoNorm_leftSlice_zero_eq_sqrt_two`,
  `Papers.arxiv_2504_19068.twoVariation_zero_ne_twoVariation_sqrt_two`: counterexamples to
  literal readings of the $\mathbb{W}^k \cap \mathbb{W}^l$ variation formula.
* `Papers.arxiv_2504_19068.orthoPairTwoNorm_leftSlice_ne_top`,
  `Papers.arxiv_2504_19068.orthoLineCurve`, `Papers.arxiv_2504_19068.orthoLineCurveBV`,
  `Papers.arxiv_2504_19068.orthoLineCurve_joint_witness`: proper-subset joint non-vacuity witness
  on `orthoPairTwoNorm`.

## Source correspondence

* `main.tex`, Section 4:
  - Example `\label{ejemplo2ka}` (lines 244–258): `diagImagCurve`, `diagImagCurveBV`,
    `partitionTwoVariation_diagImagCurve`, `hasBoundedTwoVariation_diagImagCurve`,
    `twoVariation_diagImagCurve`.
  - Post-Theorem `\label{two-norma}` calculation (lines 503–507):
    `bvSymmetricTwoNorm_diagImagCurve_self`, `bvSymmetricTwoNorm_diagImagCurve_self_pos`.
  - Example `\label{ejemplo 1k}` (lines 364–421): `ratJumpDir`, `ratJumpCurve`,
    `sliceNorm_ratJumpCurve_of_not_irrational`, `sliceNorm_ratJumpCurve_of_irrational`,
    `sliceNorm_ratJumpCurve_le`, `isTwoKBounded_ratJumpCurve`,
    `exists_partitionTwoVariation_ratJumpCurve`, `not_hasBoundedTwoVariation_ratJumpCurve`,
    `exists_isTwoKBounded_and_not_hasBoundedTwoVariation`.
  - Discrepancy counterexamples for Theorem `\label{ass}`(iii) (lines 265, 272–278):
    `unitCastCurve`, `ass_iii_proof_formula_exceeds_sum`, `not_bddAbove_ass_iii_proof_set`,
    `complexPairTwoNorm_leftSlice_zero_eq_sqrt_two`, `twoVariation_zero_ne_twoVariation_sqrt_two`.

## Formalization Notes

* `arXiv:2504.19068v1`, Section 4.1, Theorem 4.4(iii) (`\label{ass}`, lines 265, 272–278): the
  compiled statement writes $V_a^b(g, \mathbb{W}^k \cap \mathbb{W}^l) \le V_a^b(g, \mathbb{W}^k) +
  V_a^b(g, \mathbb{W}^l)$ and its proof takes a supremum of
  $\sum_{i=1}^n \|g(t_i) - g(t_{i-1}), p\|$ over $p \in \mathbb{W}^k \cap \mathbb{W}^l$. When $A$
  and $B$ are distinct spaces, vectors $p \in \mathbb{W}^k \cap \mathbb{W}^l \subseteq A$ cannot be
  inserted into the second slot $B$; when $A = B = \mathbb{C}$ with $\|x, y\| = |x| |y|$
  (`ofSeminormedSpaceSelf ℂ`), the supremum over $p \in \mathbb{W}^1 \cap \mathbb{W}^1$ is
  unbounded (`not_bddAbove_ass_iii_proof_set`) and already exceeds
  $V_0^1(g, \mathbb{W}^1) + V_0^1(g, \mathbb{W}^1) = 2$ at $p = 3$
  (`ass_iii_proof_formula_exceeds_sum`); moreover, $V_a^b(g, \mathbb{W}^k)$ cannot be defined from
  the subspace $\mathbb{W}^k$ alone because $\mathbb{W}^0 = \mathbb{W}^{\sqrt{2}} = \mathbb{C}^2$
  in `complexPairTwoNorm` while the same curve has `2`-variations $0$ and $2$
  (`twoVariation_zero_ne_twoVariation_sqrt_two`). The repaired statement along $k + l$ via
  $\mathbb{W}^k \cap \mathbb{W}^l \subseteq \mathbb{W}^{k + l}$ is proved in
  `GeneralizedTwoNorm.twoVariation_add_direction_le` in `BoundedVariation.lean` and illustrated at
  equality in `twoVariation_add_unitCastCurve_le_sum` and `orthoLineCurve_joint_witness`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2504_19068

/-! ### Auxiliary telescoping-sum helpers on finite interval subdivisions -/

private lemma sum_fin_sub_telescope {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (u : Fin (n + 1) → G),
      (∑ i : Fin n, (u i.succ - u i.castSucc)) = u (Fin.last n) - u 0
  | 0, u => by simp
  | n + 1, u => by
    have hsucc : ∀ i : Fin n, u i.castSucc.succ = u i.succ.castSucc :=
      fun i ↦ congrArg u (Fin.ext (by simp))
    rw [Fin.sum_univ_castSucc]
    simp only [hsucc]
    rw [sum_fin_sub_telescope n (fun j ↦ u j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    abel

private lemma sum_pts_sub {a b : ℝ} (P : IntervalSubdivision a b) :
    (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc)) = b - a := by
  rw [sum_fin_sub_telescope P.n P.pts, P.pts_last, P.pts_zero]

private lemma sum_const_mul_pts_sub {a b : ℝ} (c : ℝ) (P : IntervalSubdivision a b) :
    (∑ i : Fin P.n, c * (P.pts i.succ - P.pts i.castSucc)) = c * (b - a) := by
  rw [← Finset.mul_sum, sum_pts_sub]

private lemma sum_pts_sub_mul_const {a b : ℝ} (c : ℝ) (P : IntervalSubdivision a b) :
    (∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) * c) = (b - a) * c := by
  rw [← Finset.sum_mul, sum_pts_sub]

/-! ### Section 1: Imaginary diagonal curve at direction `√2` and symmetric two-norm evaluation -/

/-- The imaginary diagonal curve $g(x) = (x i, x i)$ on `Set.Icc a b` valued in the left slice
`complexPairTwoNorm.leftSlice √2`. -/
noncomputable def diagImagCurve {a b : ℝ} (x : Set.Icc a b) :
    complexPairTwoNorm.leftSlice ((Real.sqrt 2 : ℝ) : ℂ) :=
  ⟨((x.1 : ℂ) * Complex.I, (x.1 : ℂ) * Complex.I), trivial⟩

/-- Definitional unfolding of `diagImagCurve`. -/
theorem diagImagCurve_def {a b : ℝ} (x : Set.Icc a b) :
    diagImagCurve x = ⟨((x.1 : ℂ) * Complex.I, (x.1 : ℂ) * Complex.I), trivial⟩ := rfl

/-- Underlying `ℂ × ℂ` coordinates of `diagImagCurve`. -/
theorem diagImagCurve_coe {a b : ℝ} (x : Set.Icc a b) :
    (diagImagCurve x).1 = ((x.1 : ℂ) * Complex.I, (x.1 : ℂ) * Complex.I) := rfl

/-- Pointwise directional slice norm of `diagImagCurve x` at `√2`, equal to `2 * |x|`. -/
theorem sliceNorm_diagImagCurve {a b : ℝ} (x : Set.Icc a b) :
    complexPairTwoNorm.sliceNorm ((Real.sqrt 2 : ℝ) : ℂ) (diagImagCurve x) = 2 * |x.1| := by
  rw [complexPairTwoNorm_sliceNorm, diagImagCurve_coe]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [← Real.sqrt_mul (by positivity)]
  have hsq : (|x.1| ^ 2 + |x.1| ^ 2) * 2 = (2 * |x.1|) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Directional slice norm of an increment `diagImagCurve t - diagImagCurve s` at `√2`, equal to
`2 * |t - s|`. -/
theorem sliceNorm_diagImagCurve_sub {a b : ℝ} (t s : Set.Icc a b) :
    complexPairTwoNorm.sliceNorm ((Real.sqrt 2 : ℝ) : ℂ) (diagImagCurve t - diagImagCurve s) =
      2 * |t.1 - s.1| := by
  rw [complexPairTwoNorm_sliceNorm]
  change Real.sqrt (‖(t.1 : ℂ) * Complex.I - (s.1 : ℂ) * Complex.I‖ ^ 2 +
      ‖(t.1 : ℂ) * Complex.I - (s.1 : ℂ) * Complex.I‖ ^ 2) *
    ‖((Real.sqrt 2 : ℝ) : ℂ)‖ = 2 * |t.1 - s.1|
  have hnorm : ‖(t.1 : ℂ) * Complex.I - (s.1 : ℂ) * Complex.I‖ = |t.1 - s.1| := by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
  rw [hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    ← Real.sqrt_mul (by positivity)]
  have hsq : (|t.1 - s.1| ^ 2 + |t.1 - s.1| ^ 2) * 2 = (2 * |t.1 - s.1|) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Along every finite subdivision `P` of `[a, b]`, the partition `2`-variation of `diagImagCurve`
at direction `√2` equals `2 * (b - a)`. -/
theorem partitionTwoVariation_diagImagCurve {a b : ℝ} (P : IntervalSubdivision a b) :
    complexPairTwoNorm.partitionTwoVariation ((Real.sqrt 2 : ℝ) : ℂ) diagImagCurve P =
      2 * (b - a) := by
  rw [GeneralizedTwoNorm.partitionTwoVariation_def]
  have hcongr :
      (∑ i : Fin P.n,
          complexPairTwoNorm.sliceNorm ((Real.sqrt 2 : ℝ) : ℂ)
            (diagImagCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
              diagImagCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩)) =
        ∑ i : Fin P.n, 2 * (P.pts i.succ - P.pts i.castSucc) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sliceNorm_diagImagCurve_sub, abs_of_nonneg (P.sub_nonneg_pts i)]
  rw [hcongr, sum_const_mul_pts_sub]

/-- The imaginary diagonal curve `diagImagCurve` has bounded generalized `2`-variation on `[a, b]`
at direction `√2`. -/
theorem hasBoundedTwoVariation_diagImagCurve {a b : ℝ} :
    complexPairTwoNorm.HasBoundedTwoVariation ((Real.sqrt 2 : ℝ) : ℂ)
      (diagImagCurve (a := a) (b := b)) :=
  complexPairTwoNorm.hasBoundedTwoVariation_of_partitionTwoVariation_eq
    partitionTwoVariation_diagImagCurve

/-- For `a ≤ b`, the generalized `2`-variation of `diagImagCurve` on `[a, b]` at direction `√2`
equals `2 * (b - a)`. -/
theorem twoVariation_diagImagCurve {a b : ℝ} (hab : a ≤ b) :
    complexPairTwoNorm.twoVariation ((Real.sqrt 2 : ℝ) : ℂ) (diagImagCurve (a := a) (b := b)) =
      2 * (b - a) :=
  complexPairTwoNorm.twoVariation_of_partitionTwoVariation_eq hab
    partitionTwoVariation_diagImagCurve

/-- Extended `2`-variation of `diagImagCurve` on `[a, b]` (`a ≤ b`) at direction `√2`. -/
theorem eTwoVariation_diagImagCurve {a b : ℝ} (hab : a ≤ b) :
    complexPairTwoNorm.eTwoVariation ((Real.sqrt 2 : ℝ) : ℂ) (diagImagCurve (a := a) (b := b)) =
      ENNReal.ofReal (2 * (b - a)) := by
  rw [← complexPairTwoNorm.ofReal_twoVariation hasBoundedTwoVariation_diagImagCurve,
    twoVariation_diagImagCurve hab]

/-- `diagImagCurve` bundled as an element of the `ℂ`-vector space
`complexPairTwoNorm.BoundedTwoVariationFun √2 a b`. -/
noncomputable def diagImagCurveBV {a b : ℝ} :
    complexPairTwoNorm.BoundedTwoVariationFun ((Real.sqrt 2 : ℝ) : ℂ) a b :=
  ⟨diagImagCurve, hasBoundedTwoVariation_diagImagCurve⟩

/-- Definitional unfolding of `diagImagCurveBV`. -/
theorem diagImagCurveBV_def {a b : ℝ} :
    diagImagCurveBV (a := a) (b := b) = ⟨diagImagCurve, hasBoundedTwoVariation_diagImagCurve⟩ :=
  rfl

/-- Underlying interval mapping of `diagImagCurveBV`. -/
theorem diagImagCurveBV_coe {a b : ℝ} :
    (diagImagCurveBV (a := a) (b := b)).1 = diagImagCurve := rfl

/-- Diagonal evaluation of the generalized symmetric two-norm `bvSymmetricTwoNorm` on
`diagImagCurveBV`: $\|f, f\|_{2G} = 8 |a| (b - a)$ whenever `a ≤ b`. -/
theorem bvSymmetricTwoNorm_diagImagCurve_self {a b : ℝ} (hab : a ≤ b) :
    (complexPairTwoNorm.bvSymmetricTwoNorm ((Real.sqrt 2 : ℝ) : ℂ) hab).eval
        diagImagCurveBV diagImagCurveBV trivial =
      8 * |a| * (b - a) := by
  rw [GeneralizedTwoNorm.bvSymmetricTwoNorm_self, diagImagCurveBV_coe,
    twoVariation_diagImagCurve hab, sliceNorm_diagImagCurve]
  ring

/-- When `a ≠ 0` and `a < b`, the symmetric two-norm self-evaluation of `diagImagCurveBV` is
strictly positive. -/
theorem bvSymmetricTwoNorm_diagImagCurve_self_pos {a b : ℝ} (ha : a ≠ 0) (hab : a < b) :
    0 < (complexPairTwoNorm.bvSymmetricTwoNorm ((Real.sqrt 2 : ℝ) : ℂ) hab.le).eval
        diagImagCurveBV diagImagCurveBV trivial := by
  rw [bvSymmetricTwoNorm_diagImagCurve_self hab.le]
  exact mul_pos (mul_pos (by norm_num) (abs_pos.mpr ha)) (sub_pos.mpr hab)

/-! ### Section 2: `(2, k)`-boundedness does not imply bounded generalized 2-variation -/

private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  calc
    Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    _ = 2 := Real.sqrt_sq (by norm_num)

private lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  simpa using (by decide : Nat.Prime 3).irrational_sqrt

/-- Fixed direction vector $k = -\frac{1}{2} i \in \mathbb{C}$ for the rational-irrational jump
counterexample. -/
noncomputable def ratJumpDir : ℂ :=
  -(1 / 2 : ℂ) * Complex.I

/-- Definitional unfolding of `ratJumpDir`. -/
theorem ratJumpDir_def : ratJumpDir = -(1 / 2 : ℂ) * Complex.I := rfl

/-- Complex norm of `ratJumpDir`: `‖-(1 / 2) i‖ = 1 / 2`. -/
@[simp, grind =]
theorem norm_ratJumpDir : ‖ratJumpDir‖ = 1 / 2 := by
  rw [ratJumpDir_def, norm_mul, norm_neg, Complex.norm_I, mul_one]
  norm_num

/-- The rational-irrational jump curve on `[√3, 2]` valued in
`complexPairTwoNorm.leftSlice ratJumpDir`, equal to `(2i, -i)` at rational points and `(0, 0)` at
irrational points. -/
noncomputable def ratJumpCurve (x : Set.Icc (Real.sqrt 3) 2) :
    complexPairTwoNorm.leftSlice ratJumpDir := by
  classical
  exact if Irrational x.1 then ⟨(0, 0), trivial⟩ else ⟨(2 * Complex.I, -Complex.I), trivial⟩

/-- At any irrational `x ∈ [√3, 2]`, `ratJumpCurve x` vanishes. -/
theorem ratJumpCurve_of_irrational {x : Set.Icc (Real.sqrt 3) 2} (hx : Irrational x.1) :
    ratJumpCurve x = 0 := by
  classical
  change (if Irrational x.1 then (⟨(0, 0), trivial⟩ : complexPairTwoNorm.leftSlice ratJumpDir)
    else ⟨(2 * Complex.I, -Complex.I), trivial⟩) = 0
  rw [ite_eq_left hx]
  rfl

/-- At any rational (`¬ Irrational`) `x ∈ [√3, 2]`, `ratJumpCurve x` equals `(2i, -i)`. -/
theorem ratJumpCurve_of_not_irrational {x : Set.Icc (Real.sqrt 3) 2} (hx : ¬ Irrational x.1) :
    ratJumpCurve x = ⟨(2 * Complex.I, -Complex.I), trivial⟩ := by
  classical
  change (if Irrational x.1 then (⟨(0, 0), trivial⟩ : complexPairTwoNorm.leftSlice ratJumpDir)
    else ⟨(2 * Complex.I, -Complex.I), trivial⟩) = ⟨(2 * Complex.I, -Complex.I), trivial⟩
  exact ite_eq_right hx

private lemma sliceNorm_ratJumpVec :
    complexPairTwoNorm.sliceNorm ratJumpDir ⟨(2 * Complex.I, -Complex.I), trivial⟩ =
      Real.sqrt 5 / 2 := by
  rw [complexPairTwoNorm_sliceNorm, norm_ratJumpDir]
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
  norm_num
  ring

/-- At any rational (`¬ Irrational`) point `x ∈ [√3, 2]`, the directional slice norm
`‖ratJumpCurve x, -i / 2‖` equals `√5 / 2`. -/
theorem sliceNorm_ratJumpCurve_of_not_irrational {x : Set.Icc (Real.sqrt 3) 2}
    (hx : ¬ Irrational x.1) :
    complexPairTwoNorm.sliceNorm ratJumpDir (ratJumpCurve x) = Real.sqrt 5 / 2 := by
  rw [ratJumpCurve_of_not_irrational hx, sliceNorm_ratJumpVec]

/-- At any irrational point `x ∈ [√3, 2]`, the directional slice norm
`‖ratJumpCurve x, -i / 2‖` equals `0`. -/
theorem sliceNorm_ratJumpCurve_of_irrational {x : Set.Icc (Real.sqrt 3) 2}
    (hx : Irrational x.1) :
    complexPairTwoNorm.sliceNorm ratJumpDir (ratJumpCurve x) = 0 := by
  rw [ratJumpCurve_of_irrational hx, GeneralizedTwoNorm.sliceNorm_zero]

/-- Uniform pointwise directional norm bound `‖ratJumpCurve x, -i / 2‖ ≤ √5 / 2` on `[√3, 2]`. -/
theorem sliceNorm_ratJumpCurve_le (x : Set.Icc (Real.sqrt 3) 2) :
    complexPairTwoNorm.sliceNorm ratJumpDir (ratJumpCurve x) ≤ Real.sqrt 5 / 2 := by
  by_cases hx : Irrational x.1
  · rw [sliceNorm_ratJumpCurve_of_irrational hx]
    positivity
  · rw [sliceNorm_ratJumpCurve_of_not_irrational hx]

/-- `ratJumpCurve` is `(2, k)`-bounded on `[√3, 2]` at `k = -i / 2`. -/
theorem isTwoKBounded_ratJumpCurve :
    complexPairTwoNorm.IsTwoKBounded ratJumpDir ratJumpCurve :=
  (complexPairTwoNorm.isTwoKBounded_iff ratJumpDir ratJumpCurve).mpr
    ⟨Real.sqrt 5 / 2, sliceNorm_ratJumpCurve_le⟩

private lemma exists_alt_subdivision_of_irrational {a : ℝ} (ha : Irrational a) (ha2 : a < 2) :
    ∀ m : ℕ, ∃ P : IntervalSubdivision a 2,
      P.n = 2 * m + 1 ∧ ∀ j : Fin (P.n + 1), Irrational (P.pts j) ↔ Even j.1
  | 0 => by
    refine ⟨{
      n := 1
      hn := Nat.one_pos
      pts := ![a, 2]
      monotone := Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; exact ha2.le
      pts_zero := rfl
      pts_last := rfl
    }, rfl, fun j ↦ ?_⟩
    fin_cases j
    · simpa using ha
    · simp
  | m + 1 => by
    obtain ⟨q, haq, hq2⟩ := exists_rat_btwn ha2
    obtain ⟨r, hr, hqr, hr2⟩ := exists_irrational_btwn hq2
    obtain ⟨Q, hQn, hQpar⟩ := exists_alt_subdivision_of_irrational hr hr2 m
    let P : IntervalSubdivision a 2 := {
      n := 2 * (m + 1) + 1
      hn := by omega
      pts := fun j ↦
        if j.1 = 0 then a
        else if j.1 = 1 then (q : ℝ)
        else Q.pts ⟨j.1 - 2, by omega⟩
      monotone := fun i j hij ↦ by
        have hij' : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
        dsimp only
        split_ifs with hi0 hi1 hj0 hj1 hj0 hj1 hj0
        · exact le_rfl
        · exact haq.le
        · exact (haq.trans hqr).le.trans (Q.pts_mem_Icc _).1
        · omega
        · exact le_rfl
        · exact hqr.le.trans (Q.pts_mem_Icc _).1
        · omega
        · omega
        · exact Q.monotone (Fin.mk_le_mk.mpr (by omega))
      pts_zero := by simp
      pts_last := by
        have h0 : 2 * (m + 1) + 1 ≠ 0 := by omega
        have h1 : 2 * (m + 1) + 1 ≠ 1 := by omega
        dsimp only [Fin.val_last]
        rw [ite_eq_right h0, ite_eq_right h1]
        have hlast : (⟨2 * (m + 1) + 1 - 2, by omega⟩ : Fin (Q.n + 1)) = Fin.last Q.n :=
          Fin.ext (by simp [hQn]; omega)
        rw [hlast, Q.pts_last]
    }
    refine ⟨P, rfl, fun j ↦ ?_⟩
    have hj_lt : j.1 < 2 * (m + 1) + 1 + 1 := j.2
    dsimp only [P]
    split_ifs with hj0 hj1
    · rw [hj0]
      simpa using ha
    · rw [hj1]
      simp [Rat.not_irrational q]
    · rw [hQpar ⟨j.1 - 2, by omega⟩]
      have hj_eq : j.1 = (j.1 - 2) + 2 := by omega
      conv_rhs => rw [hj_eq]
      simp [Nat.even_add]

/-- For every `m : ℕ`, there exists an alternating rational-irrational subdivision `P` of `[√3, 2]`
with `P.n = 2 * m + 1` cells along which the partition `2`-variation of `ratJumpCurve` equals
`(2 * m + 1) * (√5 / 2)`. -/
theorem exists_partitionTwoVariation_ratJumpCurve (m : ℕ) :
    ∃ P : IntervalSubdivision (Real.sqrt 3) 2,
      P.n = 2 * m + 1 ∧
        complexPairTwoNorm.partitionTwoVariation ratJumpDir ratJumpCurve P =
          (2 * m + 1 : ℝ) * (Real.sqrt 5 / 2) := by
  obtain ⟨P, hPn, hPpar⟩ :=
    exists_alt_subdivision_of_irrational irrational_sqrt_three sqrt_three_lt_two m
  refine ⟨P, hPn, ?_⟩
  rw [GeneralizedTwoNorm.partitionTwoVariation_def]
  have hterm : ∀ i : Fin P.n,
      complexPairTwoNorm.sliceNorm ratJumpDir
        (ratJumpCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
          ratJumpCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩) =
        Real.sqrt 5 / 2 := by
    intro i
    by_cases hev : Even i.1
    · have hcs : Irrational (P.pts i.castSucc) := (hPpar i.castSucc).mpr hev
      have hsc : ¬ Irrational (P.pts i.succ) := by
        rw [hPpar i.succ, Fin.val_succ, Nat.even_add_one]
        exact not_not.mpr hev
      rw [ratJumpCurve_of_not_irrational hsc, ratJumpCurve_of_irrational hcs, sub_zero,
        sliceNorm_ratJumpVec]
    · have hcs : ¬ Irrational (P.pts i.castSucc) := fun h ↦ hev ((hPpar i.castSucc).mp h)
      have hsc : Irrational (P.pts i.succ) := by
        rw [hPpar i.succ, Fin.val_succ, Nat.even_add_one]
        exact hev
      rw [ratJumpCurve_of_irrational hsc, ratJumpCurve_of_not_irrational hcs, zero_sub,
        GeneralizedTwoNorm.sliceNorm_neg, sliceNorm_ratJumpVec]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hPn, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- `ratJumpCurve` does not have bounded generalized `2`-variation on `[√3, 2]` at `k = -i / 2`. -/
theorem not_hasBoundedTwoVariation_ratJumpCurve :
    ¬ complexPairTwoNorm.HasBoundedTwoVariation ratJumpDir ratJumpCurve := by
  rw [GeneralizedTwoNorm.hasBoundedTwoVariation_iff]
  rintro ⟨C, hC⟩
  have hpos : 0 < Real.sqrt 5 / 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (Real.sqrt 5 / 2))
  obtain ⟨P, _, hPvar⟩ := exists_partitionTwoVariation_ratJumpCurve m
  have hle : (2 * m + 1 : ℝ) * (Real.sqrt 5 / 2) ≤ C := hPvar ▸ hC P
  have hm_lt : C < (m : ℝ) * (Real.sqrt 5 / 2) := (div_lt_iff₀ hpos).mp hm
  have hm_step : (m : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmul : (m : ℝ) * (Real.sqrt 5 / 2) ≤ (2 * m + 1 : ℝ) * (Real.sqrt 5 / 2) :=
    mul_le_mul_of_nonneg_right hm_step hpos.le
  linarith

/-- Sharpness of `GeneralizedTwoNorm.HasBoundedTwoVariation.isTwoKBounded`: there exist a nontrivial
closed interval `[a, b]` (`a < b`), a direction `k : ℂ`, and a mapping
`g : Set.Icc a b → complexPairTwoNorm.leftSlice k` that is `(2, k)`-bounded yet does not have
bounded generalized `2`-variation. -/
theorem exists_isTwoKBounded_and_not_hasBoundedTwoVariation :
    ∃ (a b : ℝ) (k : ℂ) (g : Set.Icc a b → complexPairTwoNorm.leftSlice k),
      a < b ∧ complexPairTwoNorm.IsTwoKBounded k g ∧
        ¬ complexPairTwoNorm.HasBoundedTwoVariation k g :=
  ⟨Real.sqrt 3, 2, ratJumpDir, ratJumpCurve, sqrt_three_lt_two,
    isTwoKBounded_ratJumpCurve, not_hasBoundedTwoVariation_ratJumpCurve⟩

/-! ### Section 3: Counterexamples to literal second-slot intersection variation formulas -/

/-- Canonical real-segment curve `t ↦ (t : ℂ)` on `[0, 1]` valued in the intersection of left slices
`W^1 ⊓ W^1` of `(ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm`. -/
def unitCastCurve (t : Set.Icc (0 : ℝ) 1) :
    ↥((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice (1 : ℂ) ⊓
      (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice (1 : ℂ)) :=
  ⟨(t.1 : ℂ), trivial, trivial⟩

/-- Definitional unfolding of `unitCastCurve`. -/
theorem unitCastCurve_def (t : Set.Icc (0 : ℝ) 1) :
    unitCastCurve t = ⟨(t.1 : ℂ), trivial, trivial⟩ := rfl

/-- Underlying complex coordinate of `unitCastCurve`. -/
theorem unitCastCurve_coe (t : Set.Icc (0 : ℝ) 1) :
    (unitCastCurve t).1 = (t.1 : ℂ) := rfl

private lemma sum_eval_unitCastCurve (P : IntervalSubdivision 0 1) (p : ℂ) :
    (∑ i : Fin P.n,
        (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.eval
          ((unitCastCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩).1 -
            (unitCastCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩).1)
          p trivial) =
      ‖p‖ := by
  have hcongr :
      (∑ i : Fin P.n,
          (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.eval
            ((unitCastCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩).1 -
              (unitCastCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩).1)
            p trivial) =
        ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) * ‖p‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ofSeminormedSpaceSelf_toGeneralizedTwoNorm, ofSeminormedSpaces_eval,
      unitCastCurve_coe, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (P.sub_nonneg_pts i)]
  rw [hcongr, sum_pts_sub_mul_const]
  ring

private lemma partitionTwoVariation_inl_unitCastCurve (P : IntervalSubdivision 0 1) :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.partitionTwoVariation 1
        ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve) P =
      1 := by
  rw [GeneralizedTwoNorm.partitionTwoVariation_def]
  have hcongr :
      (∑ i : Fin P.n,
          (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.sliceNorm 1
            ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve
                ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
              (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve
                ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩)) =
        ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) * 1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofSeminormedSpaceSelf_sliceNorm, GeneralizedTwoNorm.inlLeftSlice_def]
    change ‖(P.pts i.succ : ℂ) - (P.pts i.castSucc : ℂ)‖ * ‖(1 : ℂ)‖ =
      (P.pts i.succ - P.pts i.castSucc) * 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (P.sub_nonneg_pts i), norm_one]
  rw [hcongr, sum_pts_sub_mul_const]
  ring

private lemma partitionTwoVariation_inr_unitCastCurve (P : IntervalSubdivision 0 1) :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.partitionTwoVariation 1
        ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inrLeftSlice 1 1 unitCastCurve) P =
      1 :=
  partitionTwoVariation_inl_unitCastCurve P

private lemma partitionTwoVariation_add_unitCastCurve (P : IntervalSubdivision 0 1) :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.partitionTwoVariation (1 + 1)
        ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.addLeftSlice 1 1 unitCastCurve) P =
      2 := by
  rw [GeneralizedTwoNorm.partitionTwoVariation_def]
  have hcongr :
      (∑ i : Fin P.n,
          (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.sliceNorm (1 + 1)
            ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.addLeftSlice 1 1 unitCastCurve
                ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
              (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.addLeftSlice 1 1 unitCastCurve
                ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩)) =
        ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) * 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofSeminormedSpaceSelf_sliceNorm, GeneralizedTwoNorm.addLeftSlice_def]
    change ‖(P.pts i.succ : ℂ) - (P.pts i.castSucc : ℂ)‖ * ‖(1 : ℂ) + 1‖ =
      (P.pts i.succ - P.pts i.castSucc) * 2
    have hnorm : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (P.sub_nonneg_pts i), hnorm]
  rw [hcongr, sum_pts_sub_mul_const]
  ring

/-- `unitCastCurve` has bounded generalized `2`-variation along the first direction `k = 1`. -/
theorem hasBoundedTwoVariation_inl_unitCastCurve :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.HasBoundedTwoVariation 1
      ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve) :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.hasBoundedTwoVariation_of_partitionTwoVariation_eq
    partitionTwoVariation_inl_unitCastCurve

/-- `unitCastCurve` has bounded generalized `2`-variation along the second direction `l = 1`. -/
theorem hasBoundedTwoVariation_inr_unitCastCurve :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.HasBoundedTwoVariation 1
      ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inrLeftSlice 1 1 unitCastCurve) :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.hasBoundedTwoVariation_of_partitionTwoVariation_eq
    partitionTwoVariation_inr_unitCastCurve

/-- `unitCastCurve` has bounded generalized `2`-variation along the sum direction `1 + 1`. -/
theorem hasBoundedTwoVariation_add_unitCastCurve :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.HasBoundedTwoVariation (1 + 1)
      ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.addLeftSlice 1 1 unitCastCurve) :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.hasBoundedTwoVariation_add_direction
    hasBoundedTwoVariation_inl_unitCastCurve hasBoundedTwoVariation_inr_unitCastCurve

/-- The `2`-variation of `unitCastCurve` along the first direction `k = 1` equals `1`. -/
theorem twoVariation_inl_unitCastCurve :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation 1
      ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve) = 1 :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation_of_partitionTwoVariation_eq
    (by norm_num) partitionTwoVariation_inl_unitCastCurve

/-- The `2`-variation of `unitCastCurve` along the second direction `l = 1` equals `1`. -/
theorem twoVariation_inr_unitCastCurve :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation 1
      ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inrLeftSlice 1 1 unitCastCurve) = 1 :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation_of_partitionTwoVariation_eq
    (by norm_num) partitionTwoVariation_inr_unitCastCurve

/-- The `2`-variation of `unitCastCurve` along `k + l = 1 + 1` equals `2`. -/
theorem twoVariation_add_unitCastCurve :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation (1 + 1)
      ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.addLeftSlice 1 1 unitCastCurve) = 2 :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation_of_partitionTwoVariation_eq
    (by norm_num) partitionTwoVariation_add_unitCastCurve

/-- Sharpness of `GeneralizedTwoNorm.twoVariation_add_direction_le` on `unitCastCurve`: the repaired
directional bound holds with equality `2 ≤ 1 + 1`. -/
theorem twoVariation_add_unitCastCurve_le_sum :
    (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation (1 + 1)
        ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.addLeftSlice 1 1 unitCastCurve) ≤
      (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation 1
          ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve) +
        (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation 1
          ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inrLeftSlice 1 1 unitCastCurve) :=
  (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation_add_direction_le
    hasBoundedTwoVariation_inl_unitCastCurve hasBoundedTwoVariation_inr_unitCastCurve

/-- Counterexample to the literal proof inequality over `p ∈ W^k ⊓ W^l`: on
`(ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm` with `k = l = 1` and `p = 3 ∈ W^1 ⊓ W^1`, a single
partition sum $\sum_i \|g(t_{i+1}) - g(t_i), p\| = 3$ strictly exceeds
$V_0^1(g, \mathbb{W}^1) + V_0^1(g, \mathbb{W}^1) = 2$. -/
theorem ass_iii_proof_formula_exceeds_sum :
    ∃ (P : IntervalSubdivision 0 1)
      (p : ↥((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice (1 : ℂ) ⊓
        (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice 1)),
      (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation 1
          ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inlLeftSlice 1 1 unitCastCurve) +
        (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.twoVariation 1
          ((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.inrLeftSlice 1 1 unitCastCurve) <
      ∑ i : Fin P.n,
        (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.eval
          ((unitCastCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩).1 -
            (unitCastCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩).1)
          p.1 trivial := by
  refine ⟨IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 Nat.one_pos,
    ⟨(3 : ℂ), trivial, trivial⟩, ?_⟩
  rw [twoVariation_inl_unitCastCurve, twoVariation_inr_unitCastCurve, sum_eval_unitCastCurve]
  norm_num

/-- On `(ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm` with `k = l = 1`, the set of sums
$\{\sum_i \|g(t_{i+1}) - g(t_i), p\| \mid P \in \mathcal{P}([0, 1]),\, p \in \mathbb{W}^1 \cap
\mathbb{W}^1\}$ for `unitCastCurve` is not bounded above in `ℝ`. -/
theorem not_bddAbove_ass_iii_proof_set :
    ¬ BddAbove
      {r : ℝ |
        ∃ (P : IntervalSubdivision 0 1)
          (p : ↥((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice (1 : ℂ) ⊓
            (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice 1)),
          (∑ i : Fin P.n,
            (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.eval
              ((unitCastCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩).1 -
                (unitCastCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩).1)
              p.1 trivial) = r} := by
  rw [bddAbove_def]
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let P₀ : IntervalSubdivision 0 1 :=
    IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 Nat.one_pos
  let p₀ : ↥((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice (1 : ℂ) ⊓
      (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice 1) :=
    ⟨(m : ℂ), trivial, trivial⟩
  have hmem : (m : ℝ) ∈
      {r : ℝ |
        ∃ (P : IntervalSubdivision 0 1)
          (p : ↥((ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice (1 : ℂ) ⊓
            (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.leftSlice 1)),
          (∑ i : Fin P.n,
            (ofSeminormedSpaceSelf ℂ).toGeneralizedTwoNorm.eval
              ((unitCastCurve ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩).1 -
                (unitCastCurve ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩).1)
              p.1 trivial) = r} := by
    refine ⟨P₀, p₀, ?_⟩
    rw [sum_eval_unitCastCurve]
    simp [p₀]
  linarith [hC (m : ℝ) hmem]

/-- In `complexPairTwoNorm`, the left slices at `0` and `√2` are identical subspaces (`⊤`). -/
theorem complexPairTwoNorm_leftSlice_zero_eq_sqrt_two :
    complexPairTwoNorm.leftSlice 0 = complexPairTwoNorm.leftSlice ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp

/-- The imaginary diagonal curve $t \mapsto (t i, t i)$ viewed in the zero-direction left slice
`complexPairTwoNorm.leftSlice 0`. -/
def diagImagCurveZero {a b : ℝ} (x : Set.Icc a b) : complexPairTwoNorm.leftSlice (0 : ℂ) :=
  ⟨((x.1 : ℂ) * Complex.I, (x.1 : ℂ) * Complex.I), trivial⟩

/-- Definitional unfolding of `diagImagCurveZero`. -/
theorem diagImagCurveZero_def {a b : ℝ} (x : Set.Icc a b) :
    diagImagCurveZero x = ⟨((x.1 : ℂ) * Complex.I, (x.1 : ℂ) * Complex.I), trivial⟩ := rfl

/-- Along direction `0`, every partition `2`-variation of `diagImagCurveZero` vanishes. -/
theorem partitionTwoVariation_diagImagCurveZero {a b : ℝ} (P : IntervalSubdivision a b) :
    complexPairTwoNorm.partitionTwoVariation 0 diagImagCurveZero P = 0 := by
  rw [GeneralizedTwoNorm.partitionTwoVariation_def]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [complexPairTwoNorm_sliceNorm]
    simp

/-- `diagImagCurveZero` has bounded generalized `2`-variation along direction `0`. -/
theorem hasBoundedTwoVariation_diagImagCurveZero {a b : ℝ} :
    complexPairTwoNorm.HasBoundedTwoVariation 0 (diagImagCurveZero (a := a) (b := b)) :=
  complexPairTwoNorm.hasBoundedTwoVariation_of_partitionTwoVariation_eq
    partitionTwoVariation_diagImagCurveZero

/-- For `a ≤ b`, the `2`-variation of `diagImagCurveZero` along direction `0` equals `0`. -/
theorem twoVariation_diagImagCurveZero {a b : ℝ} (hab : a ≤ b) :
    complexPairTwoNorm.twoVariation 0 (diagImagCurveZero (a := a) (b := b)) = 0 :=
  complexPairTwoNorm.twoVariation_of_partitionTwoVariation_eq hab
    partitionTwoVariation_diagImagCurveZero

/-- Generalized `2`-variation is not determined by the subspace $\mathbb{W}^k \subseteq A$ alone:
in `complexPairTwoNorm` on `[0, 1]`, $\mathbb{W}^0 = \mathbb{W}^{\sqrt{2}}$ and `diagImagCurveZero`
has the exact same underlying `ℂ × ℂ` values as `diagImagCurve`, yet their `2`-variations are `0`
and `2`. -/
theorem twoVariation_zero_ne_twoVariation_sqrt_two :
    complexPairTwoNorm.leftSlice 0 =
        complexPairTwoNorm.leftSlice ((Real.sqrt 2 : ℝ) : ℂ) ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (diagImagCurveZero x).1 = (diagImagCurve x).1) ∧
      complexPairTwoNorm.twoVariation 0 (diagImagCurveZero (a := 0) (b := 1)) ≠
        complexPairTwoNorm.twoVariation ((Real.sqrt 2 : ℝ) : ℂ)
          (diagImagCurve (a := 0) (b := 1)) := by
  refine ⟨complexPairTwoNorm_leftSlice_zero_eq_sqrt_two, fun _ ↦ rfl, ?_⟩
  rw [twoVariation_diagImagCurveZero (by norm_num), twoVariation_diagImagCurve (by norm_num)]
  norm_num

/-! ### Section 4: Non-degenerate proper-subset joint witness on `orthoPairTwoNorm` -/

/-- Explicit characterization of the left slice `orthoPairTwoNorm.leftSlice (0, c)` at a nonzero
second-coordinate vector `(0, c)`: `w ∈ W^{(0, c)} ↔ w.2 = 0`. -/
theorem mem_orthoPairTwoNorm_leftSlice_zero_iff {c : ℂ} (hc : c ≠ 0) (w : ℂ × ℂ) :
    w ∈ orthoPairTwoNorm.leftSlice (0, c) ↔ w.2 = 0 := by
  rw [orthoPairTwoNorm.mem_leftSlice_iff, mem_orthoPairSet_iff]
  simp [hc]

/-- On `orthoPairSet ⊂ (ℂ × ℂ) × (ℂ × ℂ)`, the left slice `orthoPairTwoNorm.leftSlice (0, 1)` is a
genuine proper `ℂ`-subspace of `ℂ × ℂ` (`≠ ⊤`). -/
theorem orthoPairTwoNorm_leftSlice_ne_top :
    orthoPairTwoNorm.leftSlice (0, 1) ≠ ⊤ := by
  intro htop
  have hmem : ((0 : ℂ), (1 : ℂ)) ∈ orthoPairTwoNorm.leftSlice (0, 1) := by
    rw [htop]
    trivial
  have hzero := (mem_orthoPairTwoNorm_leftSlice_zero_iff one_ne_zero (0, 1)).mp hmem
  exact one_ne_zero hzero

/-- The left slice `orthoPairTwoNorm.leftSlice (0, 2)` is likewise a proper `ℂ`-subspace (`≠ ⊤`). -/
theorem orthoPairTwoNorm_leftSlice_zero_two_ne_top :
    orthoPairTwoNorm.leftSlice (0, 2) ≠ ⊤ := by
  intro htop
  have hmem : ((0 : ℂ), (1 : ℂ)) ∈ orthoPairTwoNorm.leftSlice (0, 2) := by
    rw [htop]
    trivial
  have hzero := (mem_orthoPairTwoNorm_leftSlice_zero_iff two_ne_zero (0, 1)).mp hmem
  exact one_ne_zero hzero

/-- Linear curve $t \mapsto (t, 0)$ on `[1, 2]` valued in the proper slice intersection
`orthoPairTwoNorm.leftSlice (0, 1) ⊓ orthoPairTwoNorm.leftSlice (0, 2)`. -/
def orthoLineCurve (t : Set.Icc (1 : ℝ) 2) :
    ↥(orthoPairTwoNorm.leftSlice (0, 1) ⊓ orthoPairTwoNorm.leftSlice (0, 2)) :=
  ⟨((t.1 : ℂ), 0),
    (orthoPairTwoNorm.mem_leftSlice_iff ((t.1 : ℂ), 0) (0, 1)).mpr (by simp),
    (orthoPairTwoNorm.mem_leftSlice_iff ((t.1 : ℂ), 0) (0, 2)).mpr (by simp)⟩

/-- Definitional unfolding of `orthoLineCurve`. -/
theorem orthoLineCurve_def (t : Set.Icc (1 : ℝ) 2) :
    orthoLineCurve t =
      ⟨((t.1 : ℂ), 0),
        (orthoPairTwoNorm.mem_leftSlice_iff ((t.1 : ℂ), 0) (0, 1)).mpr (by simp),
        (orthoPairTwoNorm.mem_leftSlice_iff ((t.1 : ℂ), 0) (0, 2)).mpr (by simp)⟩ := rfl

/-- Underlying `ℂ × ℂ` coordinates of `orthoLineCurve`. -/
theorem orthoLineCurve_coe (t : Set.Icc (1 : ℝ) 2) :
    (orthoLineCurve t).1 = ((t.1 : ℂ), 0) := rfl

private lemma partitionTwoVariation_orthoLine_subinterval {z : ℂ × ℂ} {γ δ : ℝ}
    (h1γ : (1 : ℝ) ≤ γ) (hδ2 : δ ≤ 2)
    (hz : ∀ t : Set.Icc (1 : ℝ) 2, ((t.1 : ℂ), (0 : ℂ)) ∈ orthoPairTwoNorm.leftSlice z)
    (P : IntervalSubdivision γ δ) :
    orthoPairTwoNorm.partitionTwoVariation z
        (restrictIcc h1γ hδ2 fun t ↦ ⟨((t.1 : ℂ), 0), hz t⟩) P =
      (δ - γ) * ‖z.2‖ := by
  rw [GeneralizedTwoNorm.partitionTwoVariation_def]
  have hcongr :
      (∑ i : Fin P.n,
          orthoPairTwoNorm.sliceNorm z
            (restrictIcc h1γ hδ2 (fun t ↦ ⟨((t.1 : ℂ), 0), hz t⟩)
                ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ -
              restrictIcc h1γ hδ2 (fun t ↦ ⟨((t.1 : ℂ), 0), hz t⟩)
                ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩)) =
        ∑ i : Fin P.n, (P.pts i.succ - P.pts i.castSucc) * ‖z.2‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [restrictIcc_apply, restrictIcc_apply, orthoPairTwoNorm_sliceNorm]
    change ‖(P.pts i.succ : ℂ) - (P.pts i.castSucc : ℂ)‖ * ‖z.2‖ +
        ‖(0 : ℂ) - 0‖ * ‖z.1‖ =
      (P.pts i.succ - P.pts i.castSucc) * ‖z.2‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (P.sub_nonneg_pts i)]
    simp
  rw [hcongr, sum_pts_sub_mul_const]

/-- Partition `2`-variation of `orthoLineCurve` along `k = (0, 1)` on `[1, 2]` equals `1`. -/
theorem partitionTwoVariation_inl_orthoLineCurve (P : IntervalSubdivision 1 2) :
    orthoPairTwoNorm.partitionTwoVariation (0, 1)
        (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) P = 1 := by
  have h := partitionTwoVariation_orthoLine_subinterval (z := (0, 1)) le_rfl le_rfl
    (fun t ↦ (orthoLineCurve t).2.1) P
  have h1 : (2 - 1 : ℝ) * ‖((0 : ℂ), (1 : ℂ)).2‖ = 1 := by norm_num
  rw [h1] at h
  simpa [GeneralizedTwoNorm.inlLeftSlice_def, orthoLineCurve_coe, restrictIcc_def] using h

/-- Partition `2`-variation of `orthoLineCurve` along `l = (0, 2)` on `[1, 2]` equals `2`. -/
theorem partitionTwoVariation_inr_orthoLineCurve (P : IntervalSubdivision 1 2) :
    orthoPairTwoNorm.partitionTwoVariation (0, 2)
        (orthoPairTwoNorm.inrLeftSlice (0, 1) (0, 2) orthoLineCurve) P = 2 := by
  have h := partitionTwoVariation_orthoLine_subinterval (z := (0, 2)) le_rfl le_rfl
    (fun t ↦ (orthoLineCurve t).2.2) P
  have h2 : (2 - 1 : ℝ) * ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at h
  simpa [GeneralizedTwoNorm.inrLeftSlice_def, orthoLineCurve_coe, restrictIcc_def] using h

/-- Partition `2`-variation of `orthoLineCurve` along `k + l = (0, 1) + (0, 2)` on `[1, 2]` equals
`3`. -/
theorem partitionTwoVariation_add_orthoLineCurve (P : IntervalSubdivision 1 2) :
    orthoPairTwoNorm.partitionTwoVariation ((0, 1) + (0, 2))
        (orthoPairTwoNorm.addLeftSlice (0, 1) (0, 2) orthoLineCurve) P = 3 := by
  have h := partitionTwoVariation_orthoLine_subinterval (z := (0, 1) + (0, 2)) le_rfl le_rfl
    (fun t ↦ orthoPairTwoNorm.inf_leftSlice_le_add (0, 1) (0, 2) (orthoLineCurve t).2) P
  have h3 : (2 - 1 : ℝ) * ‖(((0 : ℂ), (1 : ℂ)) + (0, 2)).2‖ = 3 := by
    change (2 - 1 : ℝ) * ‖(1 : ℂ) + 2‖ = 3
    norm_num
  rw [h3] at h
  simpa [GeneralizedTwoNorm.addLeftSlice_def, orthoLineCurve_coe, restrictIcc_def] using h

/-- `orthoLineCurve` has bounded generalized `2`-variation along `k = (0, 1)` on `[1, 2]`. -/
theorem hasBoundedTwoVariation_inl_orthoLineCurve :
    orthoPairTwoNorm.HasBoundedTwoVariation (0, 1)
      (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) :=
  orthoPairTwoNorm.hasBoundedTwoVariation_of_partitionTwoVariation_eq
    partitionTwoVariation_inl_orthoLineCurve

/-- `orthoLineCurve` has bounded generalized `2`-variation along `l = (0, 2)` on `[1, 2]`. -/
theorem hasBoundedTwoVariation_inr_orthoLineCurve :
    orthoPairTwoNorm.HasBoundedTwoVariation (0, 2)
      (orthoPairTwoNorm.inrLeftSlice (0, 1) (0, 2) orthoLineCurve) :=
  orthoPairTwoNorm.hasBoundedTwoVariation_of_partitionTwoVariation_eq
    partitionTwoVariation_inr_orthoLineCurve

/-- `orthoLineCurve` has bounded generalized `2`-variation along `k + l = (0, 1) + (0, 2)` on
`[1, 2]`. -/
theorem hasBoundedTwoVariation_add_orthoLineCurve :
    orthoPairTwoNorm.HasBoundedTwoVariation ((0, 1) + (0, 2))
      (orthoPairTwoNorm.addLeftSlice (0, 1) (0, 2) orthoLineCurve) :=
  orthoPairTwoNorm.hasBoundedTwoVariation_add_direction
    hasBoundedTwoVariation_inl_orthoLineCurve hasBoundedTwoVariation_inr_orthoLineCurve

/-- Generalized `2`-variation of `orthoLineCurve` along `k = (0, 1)` on `[1, 2]` equals `1`. -/
theorem twoVariation_inl_orthoLineCurve :
    orthoPairTwoNorm.twoVariation (0, 1)
      (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) = 1 :=
  orthoPairTwoNorm.twoVariation_of_partitionTwoVariation_eq (by norm_num)
    partitionTwoVariation_inl_orthoLineCurve

/-- Generalized `2`-variation of `orthoLineCurve` along `l = (0, 2)` on `[1, 2]` equals `2`. -/
theorem twoVariation_inr_orthoLineCurve :
    orthoPairTwoNorm.twoVariation (0, 2)
      (orthoPairTwoNorm.inrLeftSlice (0, 1) (0, 2) orthoLineCurve) = 2 :=
  orthoPairTwoNorm.twoVariation_of_partitionTwoVariation_eq (by norm_num)
    partitionTwoVariation_inr_orthoLineCurve

/-- Generalized `2`-variation of `orthoLineCurve` along `k + l = (0, 1) + (0, 2)` on `[1, 2]`
equals `3`. -/
theorem twoVariation_add_orthoLineCurve :
    orthoPairTwoNorm.twoVariation ((0, 1) + (0, 2))
      (orthoPairTwoNorm.addLeftSlice (0, 1) (0, 2) orthoLineCurve) = 3 :=
  orthoPairTwoNorm.twoVariation_of_partitionTwoVariation_eq (by norm_num)
    partitionTwoVariation_add_orthoLineCurve

/-- `orthoLineCurve` is `(2, (0, 1))`-bounded on `[1, 2]`. -/
theorem isTwoKBounded_inl_orthoLineCurve :
    orthoPairTwoNorm.IsTwoKBounded (0, 1)
      (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) :=
  hasBoundedTwoVariation_inl_orthoLineCurve.isTwoKBounded

private lemma three_halves_mem_Icc_one_two : (3 / 2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
  constructor <;> norm_num

/-- Generalized `2`-variation of `orthoLineCurve` along `(0, 1)` restricted to `[1, 3 / 2]` equals
`1 / 2`. -/
theorem twoVariation_inl_orthoLineCurve_left :
    orthoPairTwoNorm.twoVariation (0, 1)
      (restrictIcc le_rfl (by norm_num : (3 / 2 : ℝ) ≤ 2)
        (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve)) = 1 / 2 := by
  refine orthoPairTwoNorm.twoVariation_of_partitionTwoVariation_eq (by norm_num) fun P ↦ ?_
  have h := partitionTwoVariation_orthoLine_subinterval (z := (0, 1)) le_rfl
    (by norm_num : (3 / 2 : ℝ) ≤ 2) (fun t ↦ (orthoLineCurve t).2.1) P
  have hval : (3 / 2 - 1 : ℝ) * ‖((0 : ℂ), (1 : ℂ)).2‖ = 1 / 2 := by norm_num
  rw [hval] at h
  simpa [GeneralizedTwoNorm.inlLeftSlice_def, orthoLineCurve_coe] using h

/-- Generalized `2`-variation of `orthoLineCurve` along `(0, 1)` restricted to `[3 / 2, 2]` equals
`1 / 2`. -/
theorem twoVariation_inl_orthoLineCurve_right :
    orthoPairTwoNorm.twoVariation (0, 1)
      (restrictIcc (by norm_num : (1 : ℝ) ≤ 3 / 2) le_rfl
        (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve)) = 1 / 2 := by
  refine orthoPairTwoNorm.twoVariation_of_partitionTwoVariation_eq (by norm_num) fun P ↦ ?_
  have h := partitionTwoVariation_orthoLine_subinterval (z := (0, 1))
    (by norm_num : (1 : ℝ) ≤ 3 / 2) le_rfl (fun t ↦ (orthoLineCurve t).2.1) P
  have hval : (2 - 3 / 2 : ℝ) * ‖((0 : ℂ), (1 : ℂ)).2‖ = 1 / 2 := by norm_num
  rw [hval] at h
  simpa [GeneralizedTwoNorm.inlLeftSlice_def, orthoLineCurve_coe] using h

/-- `orthoLineCurve` along `(0, 1)` bundled as an element of
`orthoPairTwoNorm.BoundedTwoVariationFun (0, 1) 1 2`. -/
noncomputable def orthoLineCurveBV : orthoPairTwoNorm.BoundedTwoVariationFun (0, 1) 1 2 :=
  ⟨orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve,
    hasBoundedTwoVariation_inl_orthoLineCurve⟩

/-- Definitional unfolding of `orthoLineCurveBV`. -/
theorem orthoLineCurveBV_def :
    orthoLineCurveBV =
      ⟨orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve,
        hasBoundedTwoVariation_inl_orthoLineCurve⟩ := rfl

/-- Diagonal evaluation of `bvSymmetricTwoNorm` on `orthoLineCurveBV` on `[1, 2]` equals `2`. -/
theorem bvSymmetricTwoNorm_orthoLineCurve_self :
    (orthoPairTwoNorm.bvSymmetricTwoNorm (0, 1) (by norm_num : (1 : ℝ) ≤ 2)).eval
        orthoLineCurveBV orthoLineCurveBV trivial = 2 := by
  rw [GeneralizedTwoNorm.bvSymmetricTwoNorm_self]
  change 2 * orthoPairTwoNorm.twoVariation (0, 1)
      (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) *
    orthoPairTwoNorm.sliceNorm (0, 1)
      (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve
        ⟨1, Set.left_mem_Icc.mpr (by norm_num)⟩) = 2
  rw [twoVariation_inl_orthoLineCurve, orthoPairTwoNorm_sliceNorm]
  change 2 * 1 * (‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ + ‖(0 : ℂ)‖ * ‖(0 : ℂ)‖) = 2
  norm_num

/-- Non-degenerate proper-subset joint intended-domain witness on `orthoPairTwoNorm` over `[1, 2]`:
`orthoPairSet` is a strict subset of `Set.univ` with proper left slices at `(0, 1)` and `(0, 2)`,
and `orthoLineCurve` simultaneously has bounded generalized `2`-variation at `(0, 1)`, `(0, 2)`,
and `(0, 1) + (0, 2)` with strictly positive variations `1`, `2`, and `3` (`3 ≤ 1 + 2`), is
`(2, (0, 1))`-bounded, satisfies nontrivial subinterval additivity `1 / 2 + 1 / 2 = 1` across
`3 / 2 ∈ [1, 2]`, and has strictly positive `bvSymmetricTwoNorm` self-evaluation `= 2 > 0`. -/
theorem orthoLineCurve_joint_witness :
    orthoPairSet ≠ Set.univ ∧
      orthoPairTwoNorm.leftSlice (0, 1) ≠ ⊤ ∧
      orthoPairTwoNorm.leftSlice (0, 2) ≠ ⊤ ∧
      orthoPairTwoNorm.HasBoundedTwoVariation (0, 1)
        (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) ∧
      orthoPairTwoNorm.HasBoundedTwoVariation (0, 2)
        (orthoPairTwoNorm.inrLeftSlice (0, 1) (0, 2) orthoLineCurve) ∧
      orthoPairTwoNorm.HasBoundedTwoVariation ((0, 1) + (0, 2))
        (orthoPairTwoNorm.addLeftSlice (0, 1) (0, 2) orthoLineCurve) ∧
      orthoPairTwoNorm.twoVariation (0, 1)
        (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) = 1 ∧
      orthoPairTwoNorm.twoVariation (0, 2)
        (orthoPairTwoNorm.inrLeftSlice (0, 1) (0, 2) orthoLineCurve) = 2 ∧
      orthoPairTwoNorm.twoVariation ((0, 1) + (0, 2))
        (orthoPairTwoNorm.addLeftSlice (0, 1) (0, 2) orthoLineCurve) = 3 ∧
      orthoPairTwoNorm.twoVariation ((0, 1) + (0, 2))
        (orthoPairTwoNorm.addLeftSlice (0, 1) (0, 2) orthoLineCurve) ≤
          orthoPairTwoNorm.twoVariation (0, 1)
            (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) +
          orthoPairTwoNorm.twoVariation (0, 2)
            (orthoPairTwoNorm.inrLeftSlice (0, 1) (0, 2) orthoLineCurve) ∧
      orthoPairTwoNorm.IsTwoKBounded (0, 1)
        (orthoPairTwoNorm.inlLeftSlice (0, 1) (0, 2) orthoLineCurve) ∧
      orthoPairTwoNorm.twoVariation (0, 1)
        (restrictIcc le_rfl (by norm_num : (3 / 2 : ℝ) ≤ 2) orthoLineCurveBV.1) = 1 / 2 ∧
      orthoPairTwoNorm.twoVariation (0, 1)
        (restrictIcc (by norm_num : (1 : ℝ) ≤ 3 / 2) le_rfl orthoLineCurveBV.1) = 1 / 2 ∧
      orthoPairTwoNorm.twoVariation (0, 1)
        (restrictIcc le_rfl (by norm_num : (3 / 2 : ℝ) ≤ 2) orthoLineCurveBV.1) +
        orthoPairTwoNorm.twoVariation (0, 1)
          (restrictIcc (by norm_num : (1 : ℝ) ≤ 3 / 2) le_rfl orthoLineCurveBV.1) =
        orthoPairTwoNorm.twoVariation (0, 1) orthoLineCurveBV.1 ∧
      (orthoPairTwoNorm.bvSymmetricTwoNorm (0, 1) (by norm_num : (1 : ℝ) ≤ 2)).eval
        orthoLineCurveBV orthoLineCurveBV trivial = 2 ∧
      0 < (orthoPairTwoNorm.bvSymmetricTwoNorm (0, 1) (by norm_num : (1 : ℝ) ≤ 2)).eval
        orthoLineCurveBV orthoLineCurveBV trivial :=
  ⟨orthoPairSet_ne_univ,
    orthoPairTwoNorm_leftSlice_ne_top,
    orthoPairTwoNorm_leftSlice_zero_two_ne_top,
    hasBoundedTwoVariation_inl_orthoLineCurve,
    hasBoundedTwoVariation_inr_orthoLineCurve,
    hasBoundedTwoVariation_add_orthoLineCurve,
    twoVariation_inl_orthoLineCurve,
    twoVariation_inr_orthoLineCurve,
    twoVariation_add_orthoLineCurve,
    orthoPairTwoNorm.twoVariation_add_direction_le
      hasBoundedTwoVariation_inl_orthoLineCurve hasBoundedTwoVariation_inr_orthoLineCurve,
    isTwoKBounded_inl_orthoLineCurve,
    twoVariation_inl_orthoLineCurve_left,
    twoVariation_inl_orthoLineCurve_right,
    orthoPairTwoNorm.twoVariation_restrict_add_eq (0, 1) orthoLineCurveBV
      three_halves_mem_Icc_one_two,
    bvSymmetricTwoNorm_orthoLineCurve_self,
    by rw [bvSymmetricTwoNorm_orthoLineCurve_self]; norm_num⟩

end Papers.arxiv_2504_19068
