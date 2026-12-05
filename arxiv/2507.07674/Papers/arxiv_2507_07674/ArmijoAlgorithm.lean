module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw and Md Abu Talhamainuddin Ansary,
"An Adaptive Order Caputo Fractional Gradient Descent Method for Multi-objective Optimization
Problems", arXiv:2507.07674 (v1), https://arxiv.org/abs/2507.07674. Original paper copyright (c)
2025 Barsha Shaw and Md Abu Talhamainuddin Ansary, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2507_07674.SubproblemArmijo

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Objective Armijo Line Search and Backtracking Algorithm (`arxiv-2507.07674`)

This module formalizes the Section 3 Armijo line search and Algorithm 1 backtracking step selection
from Barsha Shaw and Md Abu Talhamainuddin Ansary, *An Adaptive Order Caputo Fractional Gradient
Descent Method for Multi-objective Optimization Problems* (`arXiv:2507.07674v1`):

- **Armijo line search and compiling counterexample**: `IsArmijoStep`,
  `lemma3_2_armijo_counterexample` showing that at a non-critical point with nonzero `moaocfgdDir`
  the fractional direction can strictly increase a convex quadratic for every `η > 0` when
  `tikhonovWeight α β ≠ 0`, paired with sharp Armijo feasibility and backtracking termination
  theorems (`exists_isArmijoStep_of_hasFDerivAt`, `exists_isArmijoStep_diagTikhonovTaylorObj`,
  `exists_isArmijoStep_quadratic_of_tikhonovWeight_eq_zero`,
  `exists_pow_isArmijoStep_of_hasFDerivAt`).
- **Backtracking step selection and MOAOCFGD iteration (`\label{algorithm 1}`)**:
  `armijoBacktrackIdx`, `armijoBacktrackStep`, minimality (`not_isArmijoStep_pow_of_lt_find`),
  `moaocfgdAlgStep`, stopping below tolerance (`moaocfgdAlgStep_of_lt_tol`), and strict
  multi-objective descent above tolerance (`stronglyDominates_moaocfgdAlgStep`,
  `stronglyDominates_moaocfgdAlgStep_quadratic_of_tikhonovWeight_eq_zero`).

## Main declarations

- `Papers.arxiv_2507_07674.IsArmijoStep`,
  `Papers.arxiv_2507_07674.isArmijoStep_def`,
  `Papers.arxiv_2507_07674.isArmijoStep_iff`,
  `Papers.arxiv_2507_07674.IsArmijoStep.stronglyDominates`,
  `Papers.arxiv_2507_07674.lemma3_2_armijo_counterexample`,
  `Papers.arxiv_2507_07674.exists_isArmijoStep_of_hasFDerivAt`,
  `Papers.arxiv_2507_07674.exists_pow_isArmijoStep_of_hasFDerivAt`,
  `Papers.arxiv_2507_07674.exists_isArmijoStep_diagTikhonovTaylorObj`,
  `Papers.arxiv_2507_07674.exists_isArmijoStep_quadratic_of_tikhonovWeight_eq_zero`.
- `Papers.arxiv_2507_07674.armijoBacktrackIdx`,
  `Papers.arxiv_2507_07674.armijoBacktrackStep`,
  `Papers.arxiv_2507_07674.armijoBacktrackStep_pos`,
  `Papers.arxiv_2507_07674.isArmijoStep_armijoBacktrackStep`,
  `Papers.arxiv_2507_07674.not_isArmijoStep_pow_of_lt_find`,
  `Papers.arxiv_2507_07674.armijoBacktrackIdx_le_of_isArmijoStep`,
  `Papers.arxiv_2507_07674.le_armijoBacktrackStep_of_isArmijoStep`,
  `Papers.arxiv_2507_07674.moaocfgdAlgStep`,
  `Papers.arxiv_2507_07674.moaocfgdAlgStep_of_lt_tol`,
  `Papers.arxiv_2507_07674.stronglyDominates_moaocfgdAlgStep`,
  `Papers.arxiv_2507_07674.stronglyDominates_moaocfgdAlgStep_quadratic_of_tikhonovWeight_eq_zero`.

## Source correspondence

Anchored to `AOCFGD.tex` (`arXiv:2507.07674v1`, Section 3,
lines 210–244):

- Section 3, Armijo condition (`\label{amj1}`, lines 211–214) and unlabeled Armijo lemma
  (lines 215–227): `IsArmijoStep`, `lemma3_2_armijo_counterexample`,
  `exists_isArmijoStep_of_hasFDerivAt`, `exists_isArmijoStep_diagTikhonovTaylorObj`,
  `exists_isArmijoStep_quadratic_of_tikhonovWeight_eq_zero`,
  `exists_pow_isArmijoStep_of_hasFDerivAt`.
- Section 3.1, Algorithm 1 (`\label{algorithm 1}`, `\label{ste2}`, `\label{line_search}`,
  lines 228–243): `armijoBacktrackIdx`, `armijoBacktrackStep`, `armijoBacktrackStep_pos`,
  `isArmijoStep_armijoBacktrackStep`, `not_isArmijoStep_pow_of_lt_find`,
  `armijoBacktrackIdx_le_of_isArmijoStep`, `le_armijoBacktrackStep_of_isArmijoStep`,
  `moaocfgdAlgStep`, `moaocfgdAlgStep_of_lt_tol`, `stronglyDominates_moaocfgdAlgStep`,
  `stronglyDominates_moaocfgdAlgStep_quadratic_of_tikhonovWeight_eq_zero`.

-/

@[expose] public section

namespace Papers.arxiv_2507_07674

open Multiobjective
open scoped RealInnerProductSpace

/-! ### Multi-objective Armijo line search, counterexample, and repaired descent theorems -/

section ArmijoLineSearch

section Predicate

variable {E ι : Type*} [Add E] [SMul ℝ E]

/-- Multi-objective Armijo sufficient-decrease condition
`∀ j, J (x + η • dStar) j ≤ J x j + σ * η * tStar` for step size `η`, Armijo parameter `σ`,
auxiliary scalar `tStar`, and search direction `dStar`. -/
def IsArmijoStep (J : E → ι → ℝ) (σ : ℝ) (x : E) (tStar : ℝ) (dStar : E) (η : ℝ) : Prop :=
  ∀ j, J (x + η • dStar) j ≤ J x j + σ * η * tStar

/-- Definitional equality for `IsArmijoStep`. -/
theorem isArmijoStep_def (J : E → ι → ℝ) (σ : ℝ) (x : E) (tStar : ℝ) (dStar : E) (η : ℝ) :
    IsArmijoStep J σ x tStar dStar η =
      (∀ j, J (x + η • dStar) j ≤ J x j + σ * η * tStar) := rfl

/-- Logical characterization of `IsArmijoStep`. -/
@[simp, grind =]
theorem isArmijoStep_iff {J : E → ι → ℝ} {σ : ℝ} {x : E} {tStar : ℝ} {dStar : E} {η : ℝ} :
    IsArmijoStep J σ x tStar dStar η ↔
      ∀ j, J (x + η • dStar) j ≤ J x j + σ * η * tStar := Iff.rfl

/-- Any Armijo step with `0 < σ`, `0 < η`, and `tStar < 0` yields strong Pareto dominance
`StronglyDominates (J (x + η • dStar)) (J x)`. -/
theorem IsArmijoStep.stronglyDominates {J : E → ι → ℝ} {σ : ℝ} {x : E} {tStar : ℝ} {dStar : E}
    {η : ℝ} (hArm : IsArmijoStep J σ x tStar dStar η) (hσ : 0 < σ) (hη : 0 < η)
    (ht : tStar < 0) :
    StronglyDominates (J (x + η • dStar)) (J x) := by
  refine stronglyDominates_iff.mpr fun j ↦ ?_
  have hle := isArmijoStep_iff.mp hArm j
  have hneg : σ * η * tStar < 0 := mul_neg_of_pos_of_neg (mul_pos hσ hη) ht
  linarith

end Predicate

/-! #### Private helpers for the Armijo counterexample -/

private lemma steepestDescentDir_const_armijo {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι] (u : E) :
    steepestDescentDir (fun _ : ι ↦ u) = -u := by
  rw [steepestDescentDir_eq_iff]
  refine ⟨?_, fun _ ↦ ?_⟩
  · rw [neg_neg]
    exact subset_convexHull ℝ _ ⟨Classical.arbitrary ι, rfl⟩
  · rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]

private lemma shiftedQuad_eq_quadraticTaylorObj_armijo (x : EuclideanSpace ℝ (Fin 1)) :
    (1 / 2 : ℝ) * (x 0 - 1) ^ 2 =
      quadraticTaylorObj 0 (1 / 2)
        (WithLp.toLp 2 ![(-1 : ℝ)]) (1 : Matrix (Fin 1) (Fin 1) ℝ) x := by
  rw [quadraticTaylorObj_def, sub_zero,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one,
    Matrix.toLpLin_apply, Matrix.one_mulVec]
  simp only [Fin.isValue, Matrix.cons_val_zero]
  ring

private lemma hasFDerivAt_shiftedQuad_armijo (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ![x 0 - 1])) x := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) =
      quadraticTaylorObj 0 (1 / 2)
        (WithLp.toLp 2 ![(-1 : ℝ)]) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext y
    exact shiftedQuad_eq_quadraticTaylorObj_armijo y
  have hgrad : (WithLp.toLp 2 ![(-1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (x - 0) =
      WithLp.toLp 2 ![x 0 - 1] := by
    ext i
    fin_cases i
    rw [PiLp.add_apply, sub_zero, Matrix.toLpLin_apply, Matrix.one_mulVec]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    ring
  rw [hfun, ← hgrad]
  exact hasFDerivAt_quadraticTaylorObj Matrix.isSymm_one

private lemma isParetoCritical_shiftedQuad_armijo_iff (x : EuclideanSpace ℝ (Fin 1)) :
    IsParetoCritical
        (fun (y : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) x ↔
      x 0 = 1 := by
  constructor
  · intro hcrit
    obtain ⟨w, _, hw_sum, hw0⟩ := isParetoCritical_iff.mp hcrit
    rw [Fin.sum_univ_one] at hw_sum hw0
    rw [hw_sum, one_smul, (hasFDerivAt_shiftedQuad_armijo x).fderiv] at hw0
    have hval := DFunLike.congr_fun hw0 (WithLp.toLp 2 ![(1 : ℝ)])
    rw [innerSL_apply_apply, zero_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one] at hval
    simp only [Fin.isValue, Matrix.cons_val_zero] at hval
    linarith
  · intro hx
    refine isParetoCritical_iff.mpr ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, ?_⟩
    rw [Fin.sum_univ_one, one_smul, (hasFDerivAt_shiftedQuad_armijo x).fderiv]
    have hvec : (WithLp.toLp 2 ![x 0 - 1] : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i
      fin_cases i
      simp [hx]
    rw [hvec, map_zero]

private lemma moaocfgdDir_shiftedQuad_armijo_eq {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) :
    moaocfgdDir (1 / 2) 1 0
        (fun (y : EuclideanSpace ℝ (Fin 1)) (_ : Fin 1) ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2) x =
      WithLp.toLp 2 ![1 - (5 / 3 : ℝ) * x 0] := by
  let J : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun y _ ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2
  have hfun : (fun y : EuclideanSpace ℝ (Fin 1) ↦ J y 0) =
      quadraticTaylorObj 0 (1 / 2)
        (WithLp.toLp 2 ![(-1 : ℝ)]) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext y
    exact shiftedQuad_eq_quadraticTaylorObj_armijo y
  have hx' : ∀ i : Fin 1, x i ≠ (0 : EuclideanSpace ℝ (Fin 1)) i := by
    intro i
    fin_cases i
    simpa using hx
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hgrad : smoothedCaputoGrad (1 / 2) 1 0 (fun y ↦ J y 0) x =
      WithLp.toLp 2 ![(5 / 3 : ℝ) * x 0 - 1] := by
    rw [hfun, smoothedCaputoGrad_quadraticTaylorObj Matrix.isSymm_one hα hx']
    ext i
    fin_cases i
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sub_zero,
      Matrix.toLpLin_apply, Matrix.one_mulVec, Matrix.toLpLin_apply,
      tikhonovWeight_def]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.mulVec_diagonal,
      Matrix.diag_one, Pi.one_apply]
    ring
  have hfam : moaocfgdGradFamily (1 / 2) 1 0 J x =
      fun _ : Fin 1 ↦ WithLp.toLp 2 ![(5 / 3 : ℝ) * x 0 - 1] := by
    ext j i
    fin_cases j
    rw [moaocfgdGradFamily_apply, hgrad]
  change moaocfgdDir (1 / 2) 1 0 J x = _
  rw [moaocfgdDir_def, hfam, steepestDescentDir_const_armijo]
  ext i
  fin_cases i
  simp only [Fin.zero_eta, Fin.isValue, PiLp.neg_apply, Matrix.cons_val_zero]
  ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with `ι = Fin 1`, convex quadratic objective
`J x j = (1 / 2) * (x 0 - 1) ^ 2`, anchor `c = 0`, `α = 1 / 2`, `β = 1`, and Armijo parameter
`σ = 1 / 2 ∈ (0, 1)` at `x = (4 / 5)`: although `x 0 ≠ c 0`, `¬ IsParetoCritical J x`, and
`moaocfgdDir (1 / 2) 1 c J x ≠ 0`, the Armijo inequality fails for every positive step size
`η > 0` because the Tikhonov-shifted direction points away from the unregularized minimizer. -/
theorem lemma3_2_armijo_counterexample :
    let J : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun y _ ↦ (1 / 2 : ℝ) * (y 0 - 1) ^ 2
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(4 / 5 : ℝ)]
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ i, x i ≠ c i) ∧
      ¬ IsParetoCritical J x ∧
      moaocfgdDir (1 / 2) 1 c J x ≠ 0 ∧
      ∀ η > 0,
        ¬ IsArmijoStep J (1 / 2) x
            (moaocfgdVal (1 / 2) 1 c J x) (moaocfgdDir (1 / 2) 1 c J x) η := by
  intro J c x
  have hx_ne : x 0 ≠ 0 := by simp [x]
  have hd : moaocfgdDir (1 / 2) 1 c J x = WithLp.toLp 2 ![(-1 / 3 : ℝ)] := by
    rw [show c = 0 from rfl, moaocfgdDir_shiftedQuad_armijo_eq hx_ne]
    ext i
    fin_cases i
    simp [x]
    norm_num
  have hd_ne : moaocfgdDir (1 / 2) 1 c J x ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hd.symm.trans h0)
    simp at hcoord
  have ht_neg : moaocfgdVal (1 / 2) 1 c J x < 0 :=
    (moaocfgdVal_lt_zero_of_ne_zero hd_ne).2
  refine ⟨⟨by norm_num, by norm_num⟩,
    fun i ↦ by fin_cases i; simpa [c] using hx_ne,
    by rw [isParetoCritical_shiftedQuad_armijo_iff]; change (4 / 5 : ℝ) ≠ 1; norm_num,
    hd_ne, fun η hη hArm ↦ ?_⟩
  have h0 := isArmijoStep_iff.mp hArm 0
  rw [hd] at h0
  have hstep : (x + η • (WithLp.toLp 2 ![(-1 / 3 : ℝ)] : EuclideanSpace ℝ (Fin 1))) 0 =
      4 / 5 - η / 3 := by
    simp [x]
    ring
  have hx0 : x 0 = 4 / 5 := by simp [x]
  change (1 / 2 : ℝ) *
      ((x + η • (WithLp.toLp 2 ![(-1 / 3 : ℝ)] : EuclideanSpace ℝ (Fin 1))) 0 - 1) ^ 2 ≤
    (1 / 2 : ℝ) * (x 0 - 1) ^ 2 + (1 / 2 : ℝ) * η * moaocfgdVal (1 / 2) 1 c J x at h0
  rw [hstep, hx0] at h0
  nlinarith [sq_nonneg η]

section RepairedArmijo

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

/-- **Multi-objective Armijo line-search feasibility**: if each coordinate objective `J · j` has
Fréchet derivative `innerSL ℝ (g j)` at `x`, `steepestDescentDir g ≠ 0`, and `σ ∈ (0, 1)`, then
there exists `η₀ > 0` such that every `η ∈ (0, η₀)` satisfies both
`IsArmijoStep J σ x (steepestDescentVal g) (steepestDescentDir g) η` and strong Pareto dominance
`StronglyDominates (J (x + η • steepestDescentDir g)) (J x)`. -/
theorem exists_isArmijoStep_of_hasFDerivAt {J : E → ι → ℝ} {g : ι → E} {x : E} {σ : ℝ}
    (hJ : ∀ j, HasFDerivAt (fun y ↦ J y j) (innerSL ℝ (g j)) x)
    (hd : steepestDescentDir g ≠ 0) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      IsArmijoStep J σ x (steepestDescentVal g) (steepestDescentDir g) η ∧
        StronglyDominates (J (x + η • steepestDescentDir g)) (J x) := by
  obtain ⟨η₀, hη₀, hIoo⟩ :=
    exists_armijo_steepestDescent (g := fun j _ ↦ g j) hJ hd hσ.2
  refine ⟨η₀, hη₀, fun η hη ↦ ?_⟩
  obtain ⟨hle, hdom⟩ := hIoo η hη
  refine ⟨isArmijoStep_iff.mpr fun j ↦ ?_, hdom⟩
  have hin : ⟪g j, steepestDescentDir g⟫ ≤ steepestDescentVal g := by
    rw [steepestDescentVal_apply]
    exact inner_le_neg_norm_sq_steepestDescentDir g j
  have hmul : σ * η * ⟪g j, steepestDescentDir g⟫ ≤ σ * η * steepestDescentVal g :=
    mul_le_mul_of_nonneg_left hin (mul_pos hσ.1 hη.1).le
  linarith [hle j]

/-- **Finite backtracking termination**: if each `J · j` has Fréchet derivative `innerSL ℝ (g j)`
at `x`, `steepestDescentDir g ≠ 0`, `σ ∈ (0, 1)`, and `r ∈ (0, 1)`, then there exists `p : ℕ` such
that `r ^ p` satisfies `IsArmijoStep J σ x (steepestDescentVal g) (steepestDescentDir g)
(r ^ p)`. -/
theorem exists_pow_isArmijoStep_of_hasFDerivAt {J : E → ι → ℝ} {g : ι → E} {x : E} {σ r : ℝ}
    (hJ : ∀ j, HasFDerivAt (fun y ↦ J y j) (innerSL ℝ (g j)) x)
    (hd : steepestDescentDir g ≠ 0) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ p : ℕ, IsArmijoStep J σ x (steepestDescentVal g) (steepestDescentDir g) (r ^ p) := by
  obtain ⟨η₀, hη₀, hIoo⟩ := exists_isArmijoStep_of_hasFDerivAt hJ hd hσ
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hη₀ hr.2
  exact ⟨p, (hIoo (r ^ p) ⟨pow_pos hr.1 p, hp⟩).1⟩

end RepairedArmijo

section QuadraticArmijo

section Helpers

variable {d ι : Type*} [Fintype d] [DecidableEq d]

private lemma hasFDerivAt_diagTikhonov_moaocfgdGradFamily
    {α β : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∀ i, x i ≠ c i) (j : ι) :
    HasFDerivAt
      (fun y ↦ diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j) y)
      (innerSL ℝ
        (moaocfgdGradFamily α β c
          (fun y k ↦ quadraticTaylorObj c (f₀ k) (g₀ k) (H k) y) x j))
      x := by
  let Htik : Matrix d d ℝ :=
    H j + tikhonovWeight α β • Matrix.diagonal (Matrix.diag (H j))
  have hsymm : Htik.IsSymm :=
    (hH j).add ((Matrix.isSymm_diagonal (Matrix.diag (H j))).smul _)
  have hgrad : moaocfgdGradFamily α β c
      (fun y k ↦ quadraticTaylorObj c (f₀ k) (g₀ k) (H k) y) x j =
      g₀ j + Htik.toEuclideanLin (x - c) := by
    rw [moaocfgdGradFamily_apply,
      smoothedCaputoGrad_eq_gradient_diagTikhonovTaylorObj (hH j) hα hx,
      diagTikhonovTaylorObj_def,
      gradient_quadraticTaylorObj hsymm]
  rw [hgrad, diagTikhonovTaylorObj_def]
  exact hasFDerivAt_quadraticTaylorObj hsymm

private lemma hasFDerivAt_quadratic_moaocfgdGradFamily_of_tikhonovWeight_eq_zero
    {α β : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : tikhonovWeight α β = 0) (hx : ∀ i, x i ≠ c i) (j : ι) :
    HasFDerivAt
      (fun y ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y)
      (innerSL ℝ
        (moaocfgdGradFamily α β c
          (fun y k ↦ quadraticTaylorObj c (f₀ k) (g₀ k) (H k) y) x j))
      x := by
  have hgrad : moaocfgdGradFamily α β c
      (fun y k ↦ quadraticTaylorObj c (f₀ k) (g₀ k) (H k) y) x j =
      g₀ j + (H j).toEuclideanLin (x - c) := by
    rw [moaocfgdGradFamily_apply,
      smoothedCaputoGrad_eq_gradient_of_tikhonovWeight_eq_zero (hH j) hα hβ hx,
      gradient_quadraticTaylorObj (hH j)]
  rw [hgrad]
  exact hasFDerivAt_quadraticTaylorObj (hH j)

end Helpers

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty ι]

/-- **Armijo feasibility on the diagonal Tikhonov-regularized quadratic model**: for symmetric
Hessians `H j`, `α ∈ (0, 1)`, `β : ℝ`, `∀ i, x i ≠ c i`, nonzero `moaocfgdDir`, and `σ ∈ (0, 1)`,
all sufficiently small `η > 0` satisfy both the Armijo condition and strong Pareto dominance on
`diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j)`. -/
theorem exists_isArmijoStep_diagTikhonovTaylorObj
    {α β σ : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hx : ∀ i, x i ≠ c i)
    (hd : moaocfgdDir α β c
      (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x ≠ 0)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      IsArmijoStep
        (fun y j ↦ diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j) y)
        σ x
        (moaocfgdVal α β c
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
        (moaocfgdDir α β c
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
        η ∧
      StronglyDominates
        ((fun y j ↦ diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j) y)
          (x + η • moaocfgdDir α β c
            (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x))
        ((fun y j ↦ diagTikhonovTaylorObj α β c (f₀ j) (g₀ j) (H j) y) x) := by
  rw [moaocfgdDir_def] at hd
  rw [moaocfgdVal_def, moaocfgdDir_def]
  exact exists_isArmijoStep_of_hasFDerivAt
    (fun j ↦ hasFDerivAt_diagTikhonov_moaocfgdGradFamily hH hα hx j) hd hσ

/-- **Armijo feasibility on the unregularized quadratic model under `tikhonovWeight α β = 0`**:
for symmetric Hessians `H j`, `α ∈ (0, 1)`, `tikhonovWeight α β = 0`, `∀ i, x i ≠ c i`, any
classical non-critical point `x`, and `σ ∈ (0, 1)`, all sufficiently small `η > 0` satisfy both the
Armijo condition and strong Pareto dominance on `quadraticTaylorObj c (f₀ j) (g₀ j) (H j)`. -/
theorem exists_isArmijoStep_quadratic_of_tikhonovWeight_eq_zero
    {α β σ : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : tikhonovWeight α β = 0) (hx : ∀ i, x i ≠ c i)
    (hcrit : ¬ IsParetoCritical
      (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      IsArmijoStep
        (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y)
        σ x
        (moaocfgdVal α β c
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
        (moaocfgdDir α β c
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
        η ∧
      StronglyDominates
        ((fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y)
          (x + η • moaocfgdDir α β c
            (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x))
        ((fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x) := by
  have hd : moaocfgdDir α β c
      (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x ≠ 0 :=
    fun h0 ↦ hcrit ((moaocfgdDir_quadratic_eq_zero_iff_isParetoCritical hH hα hβ hx).mp h0)
  rw [moaocfgdDir_def] at hd
  rw [moaocfgdVal_def, moaocfgdDir_def]
  exact exists_isArmijoStep_of_hasFDerivAt
    (fun j ↦ hasFDerivAt_quadratic_moaocfgdGradFamily_of_tikhonovWeight_eq_zero hH hα hβ hx j)
    hd hσ

end QuadraticArmijo

end ArmijoLineSearch

/-! ### Backtracking step selection and MOAOCFGD iteration -/

section BacktrackingAndAlgorithm

section BacktrackingSelector

variable {E ι : Type*} [Add E] [SMul ℝ E]

/-- Least exponent `p : ℕ` for which `r ^ p` satisfies `IsArmijoStep J σ x tStar dStar (r ^ p)`,
defaulting to `0` when no power of `r` satisfies the Armijo inequality. -/
noncomputable def armijoBacktrackIdx (J : E → ι → ℝ) (σ r : ℝ) (x : E) (tStar : ℝ)
    (dStar : E) : ℕ :=
  let := Classical.decPred fun p : ℕ ↦ IsArmijoStep J σ x tStar dStar (r ^ p)
  let := Classical.propDecidable (∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p))
  if h : ∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p) then Nat.find h else 0

/-- Definitional equality for `armijoBacktrackIdx`. -/
theorem armijoBacktrackIdx_def (J : E → ι → ℝ) (σ r : ℝ) (x : E) (tStar : ℝ) (dStar : E) :
    armijoBacktrackIdx J σ r x tStar dStar =
      (let := Classical.decPred fun p : ℕ ↦ IsArmijoStep J σ x tStar dStar (r ^ p)
       let := Classical.propDecidable (∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p))
       if h : ∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p) then Nat.find h else 0) := rfl

/-- Backtracking step length selector picking the first element of `{1, r, r ^ 2, ...}` satisfying
`IsArmijoStep J σ x tStar dStar`, defaulting to `1` when no power of `r` satisfies the condition. -/
noncomputable def armijoBacktrackStep (J : E → ι → ℝ) (σ r : ℝ) (x : E) (tStar : ℝ)
    (dStar : E) : ℝ :=
  let := Classical.decPred fun p : ℕ ↦ IsArmijoStep J σ x tStar dStar (r ^ p)
  let := Classical.propDecidable (∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p))
  if h : ∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p) then r ^ Nat.find h else 1

/-- Definitional equality for `armijoBacktrackStep`. -/
theorem armijoBacktrackStep_def (J : E → ι → ℝ) (σ r : ℝ) (x : E) (tStar : ℝ) (dStar : E) :
    armijoBacktrackStep J σ r x tStar dStar =
      (let := Classical.decPred fun p : ℕ ↦ IsArmijoStep J σ x tStar dStar (r ^ p)
       let := Classical.propDecidable (∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p))
       if h : ∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p) then r ^ Nat.find h else 1) := rfl

/-- Exact power representation `armijoBacktrackStep J σ r x tStar dStar =
r ^ armijoBacktrackIdx J σ r x tStar dStar`. -/
theorem armijoBacktrackStep_eq_pow (J : E → ι → ℝ) (σ r : ℝ) (x : E) (tStar : ℝ)
    (dStar : E) :
    armijoBacktrackStep J σ r x tStar dStar = r ^ armijoBacktrackIdx J σ r x tStar dStar := by
  rw [armijoBacktrackStep_def, armijoBacktrackIdx_def]
  split_ifs
  · rfl
  · exact (pow_zero r).symm

/-- Strict positivity of `armijoBacktrackStep` whenever `0 < r`. -/
theorem armijoBacktrackStep_pos {J : E → ι → ℝ} {σ r : ℝ} {x : E} {tStar : ℝ} {dStar : E}
    (hr : 0 < r) :
    0 < armijoBacktrackStep J σ r x tStar dStar := by
  rw [armijoBacktrackStep_eq_pow]
  exact pow_pos hr _

/-- Upper bound `armijoBacktrackStep ≤ 1` whenever `r ∈ [0, 1]`. -/
theorem armijoBacktrackStep_le_one {J : E → ι → ℝ} {σ r : ℝ} {x : E} {tStar : ℝ} {dStar : E}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    armijoBacktrackStep J σ r x tStar dStar ≤ 1 := by
  rw [armijoBacktrackStep_eq_pow]
  exact pow_le_one₀ hr₀ hr₁

/-- Whenever some power `r ^ p` satisfies the Armijo inequality, `armijoBacktrackStep` satisfies
`IsArmijoStep`. -/
theorem isArmijoStep_armijoBacktrackStep {J : E → ι → ℝ} {σ r : ℝ} {x : E} {tStar : ℝ}
    {dStar : E} (hex : ∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p)) :
    IsArmijoStep J σ x tStar dStar (armijoBacktrackStep J σ r x tStar dStar) := by
  rw [armijoBacktrackStep_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact @Nat.find_spec _ (Classical.decPred _) hex

/-- Minimality of `armijoBacktrackIdx`: no strictly smaller exponent `q < armijoBacktrackIdx ...`
satisfies `IsArmijoStep J σ x tStar dStar (r ^ q)`. -/
theorem not_isArmijoStep_pow_of_lt_find {J : E → ι → ℝ} {σ r : ℝ} {x : E} {tStar : ℝ}
    {dStar : E} (hex : ∃ p : ℕ, IsArmijoStep J σ x tStar dStar (r ^ p)) {q : ℕ}
    (hq : q < armijoBacktrackIdx J σ r x tStar dStar) :
    ¬ IsArmijoStep J σ x tStar dStar (r ^ q) := by
  rw [armijoBacktrackIdx_def, dite_eq_left_of_eq_true (eq_true hex)] at hq
  exact @Nat.find_min _ (Classical.decPred _) hex q hq

/-- Every exponent `q` satisfying `IsArmijoStep J σ x tStar dStar (r ^ q)` is at least
`armijoBacktrackIdx J σ r x tStar dStar`. -/
theorem armijoBacktrackIdx_le_of_isArmijoStep {J : E → ι → ℝ} {σ r : ℝ} {x : E} {tStar : ℝ}
    {dStar : E} {q : ℕ} (hq : IsArmijoStep J σ x tStar dStar (r ^ q)) :
    armijoBacktrackIdx J σ r x tStar dStar ≤ q := by
  by_contra hlt
  exact not_isArmijoStep_pow_of_lt_find ⟨q, hq⟩ (Nat.lt_of_not_ge hlt) hq

/-- Step-length maximality of `armijoBacktrackStep`: when `r ∈ [0, 1]`, any power `r ^ q`
satisfying `IsArmijoStep` is bounded above by `armijoBacktrackStep`. -/
theorem le_armijoBacktrackStep_of_isArmijoStep {J : E → ι → ℝ} {σ r : ℝ} {x : E} {tStar : ℝ}
    {dStar : E} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) {q : ℕ}
    (hq : IsArmijoStep J σ x tStar dStar (r ^ q)) :
    r ^ q ≤ armijoBacktrackStep J σ r x tStar dStar := by
  rw [armijoBacktrackStep_eq_pow]
  exact pow_le_pow_of_le_one hr₀ hr₁ (armijoBacktrackIdx_le_of_isArmijoStep hq)

end BacktrackingSelector

section AlgorithmIteration

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty ι]

/-- Single iteration of the multi-objective adaptive order Caputo fractional gradient descent
method: halts at `x` when `‖moaocfgdDir α β c J x‖ < ε`, and otherwise updates
`x + η_k • moaocfgdDir α β c J x` using `armijoBacktrackStep`. -/
noncomputable def moaocfgdAlgStep (α β σ r ε : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  if ‖moaocfgdDir α β c J x‖ < ε then x
  else
    x + armijoBacktrackStep J σ r x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x) •
      moaocfgdDir α β c J x

/-- Definitional equality for `moaocfgdAlgStep`. -/
theorem moaocfgdAlgStep_def (α β σ r ε : ℝ) (c : EuclideanSpace ℝ d)
    (J : EuclideanSpace ℝ d → ι → ℝ) (x : EuclideanSpace ℝ d) :
    moaocfgdAlgStep α β σ r ε c J x =
      if ‖moaocfgdDir α β c J x‖ < ε then x
      else
        x + armijoBacktrackStep J σ r x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x) •
          moaocfgdDir α β c J x := rfl

/-- Stopping branch: when `‖moaocfgdDir α β c J x‖ < ε`, `moaocfgdAlgStep` returns `x` unchanged. -/
theorem moaocfgdAlgStep_of_lt_tol {α β σ r ε : ℝ} {c : EuclideanSpace ℝ d}
    {J : EuclideanSpace ℝ d → ι → ℝ} {x : EuclideanSpace ℝ d}
    (htol : ‖moaocfgdDir α β c J x‖ < ε) :
    moaocfgdAlgStep α β σ r ε c J x = x := by
  rw [moaocfgdAlgStep_def]
  simp only [htol, ↓reduceIte]

/-- Update branch: when `ε ≤ ‖moaocfgdDir α β c J x‖`, `moaocfgdAlgStep` advances along
`moaocfgdDir α β c J x` with step length `armijoBacktrackStep`. -/
theorem moaocfgdAlgStep_of_le_norm {α β σ r ε : ℝ} {c : EuclideanSpace ℝ d}
    {J : EuclideanSpace ℝ d → ι → ℝ} {x : EuclideanSpace ℝ d}
    (htol : ε ≤ ‖moaocfgdDir α β c J x‖) :
    moaocfgdAlgStep α β σ r ε c J x =
      x + armijoBacktrackStep J σ r x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x) •
        moaocfgdDir α β c J x := by
  rw [moaocfgdAlgStep_def]
  simp only [not_lt_of_ge htol, ↓reduceIte]

/-- **One-step Armijo and strong Pareto descent guarantee**: when `0 < ε`,
`ε ≤ ‖moaocfgdDir α β c J x‖`, `σ ∈ (0, 1)`, `r ∈ (0, 1)`, and each coordinate `J · j` has Fréchet
derivative `innerSL ℝ (moaocfgdGradFamily α β c J x j)` at `x`, `moaocfgdAlgStep` strictly decreases
every objective (`StronglyDominates`) and satisfies the Armijo sufficient-decrease inequality. -/
theorem stronglyDominates_moaocfgdAlgStep {α β σ r ε : ℝ} {c : EuclideanSpace ℝ d}
    {J : EuclideanSpace ℝ d → ι → ℝ} {x : EuclideanSpace ℝ d}
    (hε : 0 < ε) (htol : ε ≤ ‖moaocfgdDir α β c J x‖)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hJ : ∀ j, HasFDerivAt (fun y ↦ J y j) (innerSL ℝ (moaocfgdGradFamily α β c J x j)) x) :
    StronglyDominates (J (moaocfgdAlgStep α β σ r ε c J x)) (J x) ∧
      IsArmijoStep J σ x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x)
        (armijoBacktrackStep J σ r x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x)) := by
  have hd : moaocfgdDir α β c J x ≠ 0 := norm_pos_iff.mp (hε.trans_le htol)
  have hex : ∃ p : ℕ, IsArmijoStep J σ x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x)
      (r ^ p) := by
    rw [moaocfgdVal_def, moaocfgdDir_def]
    exact exists_pow_isArmijoStep_of_hasFDerivAt hJ (by rwa [← moaocfgdDir_def]) hσ hr
  have hArm : IsArmijoStep J σ x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x)
      (armijoBacktrackStep J σ r x (moaocfgdVal α β c J x) (moaocfgdDir α β c J x)) :=
    isArmijoStep_armijoBacktrackStep hex
  have hdom : StronglyDominates (J (moaocfgdAlgStep α β σ r ε c J x)) (J x) := by
    rw [moaocfgdAlgStep_of_le_norm htol]
    exact hArm.stronglyDominates hσ.1 (armijoBacktrackStep_pos hr.1)
      (moaocfgdVal_lt_zero_of_ne_zero hd).2
  exact ⟨hdom, hArm⟩

/-- Specialization of `stronglyDominates_moaocfgdAlgStep` to the quadratic Taylor family when
`tikhonovWeight α β = 0` and `∀ i, x i ≠ c i`. -/
theorem stronglyDominates_moaocfgdAlgStep_quadratic_of_tikhonovWeight_eq_zero
    {α β σ r ε : ℝ} {c x : EuclideanSpace ℝ d} {f₀ : ι → ℝ} {g₀ : ι → EuclideanSpace ℝ d}
    {H : ι → Matrix d d ℝ} (hH : ∀ j, (H j).IsSymm) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : tikhonovWeight α β = 0) (hx : ∀ i, x i ≠ c i)
    (hε : 0 < ε)
    (htol : ε ≤ ‖moaocfgdDir α β c
      (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x‖)
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    StronglyDominates
        ((fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y)
          (moaocfgdAlgStep α β σ r ε c
            (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x))
        ((fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x) ∧
      IsArmijoStep
        (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) σ x
        (moaocfgdVal α β c
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
        (moaocfgdDir α β c
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
        (armijoBacktrackStep
          (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) σ r x
          (moaocfgdVal α β c
            (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)
          (moaocfgdDir α β c
            (fun y j ↦ quadraticTaylorObj c (f₀ j) (g₀ j) (H j) y) x)) :=
  stronglyDominates_moaocfgdAlgStep hε htol hσ hr
    (fun j ↦ hasFDerivAt_quadratic_moaocfgdGradFamily_of_tikhonovWeight_eq_zero hH hα hβ hx j)

end AlgorithmIteration

end BacktrackingAndAlgorithm

end Papers.arxiv_2507_07674
