module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab, "Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior",
arXiv:2508.12225 (v1), https://arxiv.org/abs/2508.12225v1. Original paper copyright (c) 2025 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2508_12225.PlantModel

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Certainty-Equivalence Pole-Placement Controller and Lipschitz Continuity

This module formalizes Subsection III-B and the root-radius definition from Section IV of Mohamad T.
Shahab, *"Adaptive Control with Set-Point Tracking and Linear-like Closed-loop Behavior"*
(`arXiv:2508.12225v1`):

1. **Target characteristic polynomial and Schur root radius (`charTargetPoly`, `IsSchurTargetPoly`,
   `underlineLambda`)**: the monic target polynomial
   $z^{2n+1} \mathbf{A}^*(z^{-1}) = z^{2n+1} + a^*_1 z^{2n} + \cdots + a^*_{2n+1}$, its Schur
   root condition ($\|z\| < 1$ for all complex roots), and the maximum root modulus
   $\underline{\lambda} = \max\{|\lambda| : \lambda^{2n+1} \mathbf{A}^*(\lambda^{-1}) = 0\} \in
   [0, 1)$.
2. **Sylvester / Bézout Diophantine controller synthesis (`sylvesterMat`, `polePlacementSolVec`,
   `controllerPCoeff`, `controllerLCoeff`, `controllerPPoly`, `controllerLPoly`,
   `controlGainVec`)**: unique solution to the polynomial Bézout equation
   $z^{n+1}\overline{\mathbf{A}}_{\theta^*}(z^{-1})\, z^n\mathbf{L}_{\theta^*}(z^{-1}) +
   z^n\mathbf{B}_{\theta^*}(z^{-1})\, z^{n+1}\mathbf{P}_{\theta^*}(z^{-1}) =
   z^{2n+1}\mathbf{A}^*(z^{-1})$ for coprime parameters, together with the control gain vector
   $K_{\theta^*} = [-p_1, \dots, -p_{n+1}, -l_1, \dots, -l_n]^\top$.
3. **Regularity on $\overline{\mathcal{S}}$ (`continuousOn_controlGainVec`,
   `exists_lipschitz_controlGainVec_on_auxParamSet`)**: continuity and global Lipschitz bound
   $\|K_{\theta_1} - K_{\theta_2}\| \le \overline{K} \|\theta_1 - \theta_2\|$ on the compact set
   $\overline{\mathcal{S}}$ under Standing Assumptions 1 and 2.

## Main declarations

- `Papers.arxiv_2508_12225.pos_of_nonempty_of_hasNonzeroStaticGain`.
- `Papers.arxiv_2508_12225.charTargetPoly`, `Papers.arxiv_2508_12225.charTargetPoly_def`,
  `Papers.arxiv_2508_12225.monic_charTargetPoly`,
  `Papers.arxiv_2508_12225.natDegree_charTargetPoly`,
  `Papers.arxiv_2508_12225.IsSchurTargetPoly`, `Papers.arxiv_2508_12225.underlineLambda`,
  `Papers.arxiv_2508_12225.underlineLambda_nonneg`,
  `Papers.arxiv_2508_12225.underlineLambda_lt_one`,
  `Papers.arxiv_2508_12225.norm_le_underlineLambda_of_eval_eq_zero`,
  `Papers.arxiv_2508_12225.exists_root_norm_eq_underlineLambda`.
- `Papers.arxiv_2508_12225.sylvesterMat`, `Papers.arxiv_2508_12225.isUnit_sylvesterMat`,
  `Papers.arxiv_2508_12225.controllerPCoeff`, `Papers.arxiv_2508_12225.controllerLCoeff`,
  `Papers.arxiv_2508_12225.controllerPPoly`, `Papers.arxiv_2508_12225.controllerLPoly`,
  `Papers.arxiv_2508_12225.controlGainVec`, `Papers.arxiv_2508_12225.bezout_controller_eq`,
  `Papers.arxiv_2508_12225.bezout_controller_unique`.
- `Papers.arxiv_2508_12225.continuousOn_controlGainVec`,
  `Papers.arxiv_2508_12225.exists_lipschitz_controlGainVec_on_auxParamSet`.

## Source correspondence

- `cdc25_pp_arxiv_v1.tex` (`arXiv:2508.12225v1`):
  - Subsection III-B (lines 880–953): `charTargetPoly`, `IsSchurTargetPoly`, `sylvesterMat`,
    `controllerPPoly`, `controllerLPoly`, `\label{char1}` (`bezout_controller_eq`),
    `\label{controlM_para3}` (`controlGainVec`).
  - Section IV (lines 1061–1066): `underlineLambda`.
  - Section IV (lines 1644–1664): `continuousOn_controlGainVec`,
    `exists_lipschitz_controlGainVec_on_auxParamSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_12225

/-! ### 1. Target Characteristic Polynomial and Schur Root Radius -/

section TargetPoly

/-- If `S` is nonempty and satisfies `HasNonzeroStaticGain n S`, then `0 < n`. -/
theorem pos_of_nonempty_of_hasNonzeroStaticGain {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hNe : S.Nonempty) (hS₂ : HasNonzeroStaticGain n S) : 0 < n := by
  by_contra! hle
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle
  subst hn0
  obtain ⟨θ, hθ⟩ := hNe
  have hnz := hS₂ θ hθ
  simp at hnz

/-- Reversed target characteristic polynomial
$z^{2n+1}\mathbf{A}^*(z^{-1}) = z^{2n+1} + a^*_1 z^{2n} + \cdots + a^*_{2n+1}$. -/
def charTargetPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) : Polynomial ℝ :=
  X ^ (2 * n + 1) + ∑ j : Fin (2 * n + 1), C (aStar j) * X ^ (2 * n - j.1)

/-- Definitional unfolding of `charTargetPoly`. -/
theorem charTargetPoly_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    charTargetPoly n aStar =
      X ^ (2 * n + 1) + ∑ j : Fin (2 * n + 1), C (aStar j) * X ^ (2 * n - j.1) := by
  rw [charTargetPoly]

private lemma degree_tail_charTargetPoly_lt (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    (∑ j : Fin (2 * n + 1), C (aStar j) * X ^ (2 * n - j.1)).degree <
      ((2 * n + 1 : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * n + 1))).mpr fun j _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr (by omega : 2 * n - j.1 < 2 * n + 1)

/-- `charTargetPoly n aStar` is monic. -/
theorem monic_charTargetPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    (charTargetPoly n aStar).Monic := by
  rw [charTargetPoly_def]
  exact Polynomial.monic_X_pow_add (degree_tail_charTargetPoly_lt n aStar)

/-- `charTargetPoly n aStar` has natural degree `2 * n + 1`. -/
@[simp]
theorem natDegree_charTargetPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    (charTargetPoly n aStar).natDegree = 2 * n + 1 := by
  rw [charTargetPoly_def]
  have hlt : (∑ j : Fin (2 * n + 1), C (aStar j) * X ^ (2 * n - j.1)).degree <
      (X ^ (2 * n + 1) : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_tail_charTargetPoly_lt n aStar
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

/-- `charTargetPoly n aStar` is nonzero. -/
@[simp]
theorem charTargetPoly_ne_zero (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    charTargetPoly n aStar ≠ 0 :=
  (monic_charTargetPoly n aStar).ne_zero

/-- Lower-degree coefficient extraction for `charTargetPoly`. -/
@[simp]
theorem coeff_charTargetPoly_sub (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (j : Fin (2 * n + 1)) :
    (charTargetPoly n aStar).coeff (2 * n - j.1) = aStar j := by
  rw [charTargetPoly_def, coeff_add, coeff_X_pow]
  have hne : 2 * n - j.1 ≠ 2 * n + 1 := by omega
  simp only [hne, ↓reduceIte, zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have hneq : 2 * n - j.1 ≠ 2 * n - k.1 := fun heq ↦ hk (Fin.ext (by omega))
    simp [hneq]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j))

/-- Schur root hypothesis on $\mathbf{A}^*(z^{-1})$: every complex root of
$z^{2n+1}\mathbf{A}^*(z^{-1})$ lies strictly inside the open unit disk. -/
def IsSchurTargetPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) : Prop :=
  ∀ z : ℂ, (charTargetPoly n aStar).eval₂ Complex.ofRealHom z = 0 → ‖z‖ < 1

/-- Definitional unfolding of `IsSchurTargetPoly`. -/
theorem isSchurTargetPoly_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    IsSchurTargetPoly n aStar =
      (∀ z : ℂ, (charTargetPoly n aStar).eval₂ Complex.ofRealHom z = 0 → ‖z‖ < 1) := by
  rw [IsSchurTargetPoly]

/-- Logical equivalence for `IsSchurTargetPoly`. -/
@[simp]
theorem isSchurTargetPoly_iff (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    IsSchurTargetPoly n aStar ↔
      ∀ z : ℂ, (charTargetPoly n aStar).eval₂ Complex.ofRealHom z = 0 → ‖z‖ < 1 := by
  rw [isSchurTargetPoly_def]

/-- Maximum modulus among complex roots of $z^{2n+1}\mathbf{A}^*(z^{-1})$, denoted
$\underline{\lambda}$. -/
def underlineLambda (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) : ℝ :=
  (((charTargetPoly n aStar).map Complex.ofRealHom).roots.toFinset.sup (fun z : ℂ ↦ ‖z‖₊) : ℝ≥0)

/-- Definitional unfolding of `underlineLambda`. -/
theorem underlineLambda_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    underlineLambda n aStar =
      (((charTargetPoly n aStar).map Complex.ofRealHom).roots.toFinset.sup
        (fun z : ℂ ↦ ‖z‖₊) : ℝ≥0) := by
  rw [underlineLambda]

/-- `0 ≤ underlineLambda n aStar`. -/
theorem underlineLambda_nonneg (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    0 ≤ underlineLambda n aStar := by
  rw [underlineLambda_def]
  exact NNReal.coe_nonneg _

/-- Every complex root `z` of `charTargetPoly n aStar` satisfies `‖z‖ ≤ underlineLambda n aStar`. -/
theorem norm_le_underlineLambda_of_eval_eq_zero {n : ℕ} {aStar : Fin (2 * n + 1) → ℝ}
    {z : ℂ} (hz : (charTargetPoly n aStar).eval₂ Complex.ofRealHom z = 0) :
    ‖z‖ ≤ underlineLambda n aStar := by
  have hP_ne : (charTargetPoly n aStar).map Complex.ofRealHom ≠ 0 :=
    Polynomial.map_ne_zero (charTargetPoly_ne_zero n aStar)
  have hmem : z ∈ ((charTargetPoly n aStar).map Complex.ofRealHom).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simpa [Polynomial.eval_map] using hz
  rw [underlineLambda_def]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun w : ℂ ↦ ‖w‖₊) hmem)

/-- Under `IsSchurTargetPoly n aStar`, `underlineLambda n aStar < 1`. -/
theorem underlineLambda_lt_one {n : ℕ} {aStar : Fin (2 * n + 1) → ℝ}
    (hSchur : IsSchurTargetPoly n aStar) :
    underlineLambda n aStar < 1 := by
  rw [underlineLambda_def]
  have hlt :
      ((charTargetPoly n aStar).map Complex.ofRealHom).roots.toFinset.sup (fun w : ℂ ↦ ‖w‖₊) <
        (1 : ℝ≥0) := by
    rw [Finset.sup_lt_iff (zero_lt_one' ℝ≥0)]
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.map_ne_zero (charTargetPoly_ne_zero n aStar))] at hz
    exact_mod_cast hSchur z (by simpa [Polynomial.eval_map] using hz)
  exact_mod_cast hlt

/-- Because `natDegree (charTargetPoly n aStar) = 2 * n + 1 ≥ 1`, there always exists a complex
root achieving `‖z‖ = underlineLambda n aStar`. -/
theorem exists_root_norm_eq_underlineLambda (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    ∃ z : ℂ, (charTargetPoly n aStar).eval₂ Complex.ofRealHom z = 0 ∧
      ‖z‖ = underlineLambda n aStar := by
  let Pℂ := (charTargetPoly n aStar).map Complex.ofRealHom
  have hP_ne : Pℂ ≠ 0 := Polynomial.map_ne_zero (charTargetPoly_ne_zero n aStar)
  have hcard : Pℂ.roots.card = 2 * n + 1 := by
    rw [(IsAlgClosed.splits Pℂ).natDegree_eq_card_roots.symm]
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
      natDegree_charTargetPoly]
  have hne : Pℂ.roots.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Multiset.toFinset_eq_empty]
    intro hemp
    rw [hemp, Multiset.card_zero] at hcard
    omega
  obtain ⟨z, hz_mem, hz_max⟩ := Pℂ.roots.toFinset.exists_max_image (fun w ↦ ‖w‖₊) hne
  have hev : (charTargetPoly n aStar).eval₂ Complex.ofRealHom z = 0 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne] at hz_mem
    simpa [Pℂ, Polynomial.eval_map] using hz_mem
  have hsup : Pℂ.roots.toFinset.sup (fun w : ℂ ↦ ‖w‖₊) = ‖z‖₊ :=
    le_antisymm (Finset.sup_le fun w hw ↦ hz_max w hw) (Finset.le_sup hz_mem)
  refine ⟨z, hev, ?_⟩
  rw [underlineLambda_def]
  change ‖z‖ = ((Pℂ.roots.toFinset.sup (fun w ↦ ‖w‖₊) : ℝ≥0) : ℝ)
  rw [hsup]
  rfl

end TargetPoly

/-! ### 2. Sylvester Solver, Bézout Control Law, and Gain Regularity -/

section Controller

private lemma degree_tail_auxDenomPoly_lt (n : ℕ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (-∑ j : Fin (n + 1), C (auxA n θstar j) * X ^ (n - j.1)).degree <
      ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_neg]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun j _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr (by omega : n - j.1 < n + 1)

private lemma natDegree_auxDenomPoly (n : ℕ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (auxDenomPoly n θstar).natDegree = n + 1 := by
  rw [auxDenomPoly_def, sub_eq_add_neg]
  have hlt : (-∑ j : Fin (n + 1), C (auxA n θstar j) * X ^ (n - j.1)).degree <
      (X ^ (n + 1) : Polynomial ℝ).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_tail_auxDenomPoly_lt n θstar
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma monic_auxDenomPoly (n : ℕ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (auxDenomPoly n θstar).Monic := by
  rw [auxDenomPoly_def, sub_eq_add_neg]
  exact Polynomial.monic_X_pow_add (degree_tail_auxDenomPoly_lt n θstar)

private lemma natDegree_auxNumerPoly_le (n : ℕ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (auxNumerPoly n θstar).natDegree ≤ n := by
  rw [auxNumerPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- $(2n+1) \times (2n+1)$ Sylvester matrix associated with the auxiliary polynomials
$z^{n+1}\overline{\mathbf{A}}_{\theta^*}(z^{-1})$ and $z^n \mathbf{B}_{\theta^*}(z^{-1})$. -/
def sylvesterMat (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  let e : Fin ((n + 1) + n) ≃ Fin (2 * n + 1) := finCongr (by omega)
  ((auxDenomPoly n θstar).sylvester (auxNumerPoly n θstar) (n + 1) n).reindex e e

/-- Definitional unfolding of `sylvesterMat`. -/
theorem sylvesterMat_def (n : ℕ) (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    sylvesterMat n θstar =
      let e : Fin ((n + 1) + n) ≃ Fin (2 * n + 1) := finCongr (by omega)
      ((auxDenomPoly n θstar).sylvester (auxNumerPoly n θstar) (n + 1) n).reindex e e := by
  rw [sylvesterMat]

/-- Determinant of `sylvesterMat n θstar` equals the resultant of `auxDenomPoly n θstar` and
`auxNumerPoly n θstar`. -/
theorem det_sylvesterMat_eq_resultant (n : ℕ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    (sylvesterMat n θstar).det =
      (auxDenomPoly n θstar).resultant (auxNumerPoly n θstar) := by
  rw [sylvesterMat_def, Matrix.det_reindex_self]
  change (auxDenomPoly n θstar).resultant (auxNumerPoly n θstar) (n + 1) n = _
  have hg := natDegree_auxNumerPoly_le n θstar
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hg
  have hf := natDegree_auxDenomPoly n θstar
  have hmon := monic_auxDenomPoly n θstar
  have hcoeff : (auxDenomPoly n θstar).coeff (n + 1) = 1 := by
    rw [← hf]
    exact hmon.leadingCoeff
  have hres := Polynomial.resultant_add_right_deg (auxDenomPoly n θstar) (auxNumerPoly n θstar)
    (n + 1) (auxNumerPoly n θstar).natDegree k le_rfl
  rw [← hk, hcoeff, one_pow, one_mul] at hres
  simpa only [hf] using hres

/-- Whenever `auxDenomPoly n θstar` and `auxNumerPoly n θstar` are coprime, `sylvesterMat n θstar`
has unit determinant (`IsUnit (sylvesterMat n θstar).det`). -/
theorem isUnit_sylvesterMat {n : ℕ} {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcop : IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    IsUnit (sylvesterMat n θstar).det := by
  rw [det_sylvesterMat_eq_resultant, Polynomial.isUnit_resultant_iff_isCoprime
    (monic_auxDenomPoly n θstar)]
  exact hcop

/-- Right-hand side polynomial $z^{2n+1}\mathbf{A}^*(z^{-1}) -
z^{n+1}\overline{\mathbf{A}}_{\theta^*}(z^{-1}) z^n$ for the normalized Bézout equation, having
degree strictly less than `2 * n + 1`. -/
def polePlacementRhsPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Polynomial ℝ :=
  charTargetPoly n aStar - auxDenomPoly n θstar * X ^ n

/-- Definitional unfolding of `polePlacementRhsPoly`. -/
theorem polePlacementRhsPoly_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    polePlacementRhsPoly n aStar θstar =
      charTargetPoly n aStar - auxDenomPoly n θstar * X ^ n := by
  rw [polePlacementRhsPoly]

/-- `polePlacementRhsPoly` belongs to `ℝ[X]_(2 * n + 1)`. -/
theorem polePlacementRhsPoly_mem_degreeLT (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    polePlacementRhsPoly n aStar θstar ∈ ℝ[X]_(2 * n + 1) := by
  rw [Polynomial.mem_degreeLT, polePlacementRhsPoly_def]
  have h1 : charTargetPoly n aStar =
      X ^ (2 * n + 1) + ∑ j : Fin (2 * n + 1), C (aStar j) * X ^ (2 * n - j.1) :=
    charTargetPoly_def n aStar
  have h2 : auxDenomPoly n θstar * X ^ n =
      X ^ (2 * n + 1) -
        ∑ j : Fin (n + 1), C (auxA n θstar j) * X ^ (n - j.1 + n) := by
    rw [auxDenomPoly_def, sub_mul, ← pow_add, show n + 1 + n = 2 * n + 1 by omega,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← pow_add]
  have heq : charTargetPoly n aStar - auxDenomPoly n θstar * X ^ n =
      (∑ j : Fin (2 * n + 1), C (aStar j) * X ^ (2 * n - j.1)) +
        ∑ j : Fin (n + 1), C (auxA n θstar j) * X ^ (n - j.1 + n) := by
    rw [h1, h2]
    abel
  rw [heq]
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact degree_tail_charTargetPoly_lt n aStar
  · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * n + 1))).mpr fun j _ ↦ ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (by omega : n - j.1 + n < 2 * n + 1)

/-- Coordinate vector of `polePlacementRhsPoly` in `Fin (2 * n + 1) → ℝ`. -/
def polePlacementRhsVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Fin (2 * n + 1) → ℝ :=
  fun k ↦ (polePlacementRhsPoly n aStar θstar).coeff k.1

/-- Definitional unfolding of `polePlacementRhsVec`. -/
theorem polePlacementRhsVec_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    polePlacementRhsVec n aStar θstar =
      fun k ↦ (polePlacementRhsPoly n aStar θstar).coeff k.1 := by
  unfold polePlacementRhsVec
  rfl

/-- Solution vector `(sylvesterMat n θstar)⁻¹ *ᵥ polePlacementRhsVec n aStar θstar` of the
Sylvester linear system. -/
def polePlacementSolVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Fin (2 * n + 1) → ℝ :=
  (sylvesterMat n θstar)⁻¹ *ᵥ polePlacementRhsVec n aStar θstar

/-- Definitional unfolding of `polePlacementSolVec`. -/
theorem polePlacementSolVec_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    polePlacementSolVec n aStar θstar =
      (sylvesterMat n θstar)⁻¹ *ᵥ polePlacementRhsVec n aStar θstar := by
  rw [polePlacementSolVec]

/-- Controller polynomial $\mathbf{P}_{\theta^*}$ coefficient $p_{j+1}$ for
$j : \mathrm{Fin}\ (n+1)$ ($j = 0$ is $p_1$, $j = n$ is $p_{n+1}$). -/
def controllerPCoeff (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin (n + 1)) : ℝ :=
  polePlacementSolVec n aStar θstar ⟨n - j.1, by omega⟩

/-- Definitional unfolding of `controllerPCoeff`. -/
theorem controllerPCoeff_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin (n + 1)) :
    controllerPCoeff n aStar θstar j =
      polePlacementSolVec n aStar θstar ⟨n - j.1, by omega⟩ := by
  rw [controllerPCoeff]

/-- Controller polynomial $\mathbf{L}_{\theta^*}$ coefficient $l_{j+1}$ for $j : \mathrm{Fin}\ n$
($j = 0$ is $l_1$, $j = n - 1$ is $l_n$). -/
def controllerLCoeff (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) : ℝ :=
  polePlacementSolVec n aStar θstar ⟨(n + 1) + (n - 1 - j.1), by omega⟩

/-- Definitional unfolding of `controllerLCoeff`. -/
theorem controllerLCoeff_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) :
    controllerLCoeff n aStar θstar j =
      polePlacementSolVec n aStar θstar ⟨(n + 1) + (n - 1 - j.1), by omega⟩ := by
  rw [controllerLCoeff]

/-- Reversed controller polynomial
$z^{n+1}\mathbf{P}_{\theta^*}(z^{-1}) = \sum_{j=1}^{n+1} p_j z^{n+1-j}$. -/
def controllerPPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Polynomial ℝ :=
  ∑ j : Fin (n + 1), C (controllerPCoeff n aStar θstar j) * X ^ (n - j.1)

/-- Definitional unfolding of `controllerPPoly`. -/
theorem controllerPPoly_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    controllerPPoly n aStar θstar =
      ∑ j : Fin (n + 1), C (controllerPCoeff n aStar θstar j) * X ^ (n - j.1) := by
  rw [controllerPPoly]

/-- Reversed controller denominator polynomial
$z^n\mathbf{L}_{\theta^*}(z^{-1}) = z^n + \sum_{j=1}^n l_j z^{n-j}$. -/
def controllerLPoly (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : Polynomial ℝ :=
  X ^ n + ∑ j : Fin n, C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1)

/-- Definitional unfolding of `controllerLPoly`. -/
theorem controllerLPoly_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    controllerLPoly n aStar θstar =
      X ^ n + ∑ j : Fin n, C (controllerLCoeff n aStar θstar j) * X ^ (n - 1 - j.1) := by
  rw [controllerLPoly]

/-- Control gain vector $K_{\theta^*} = [-p_1, \dots, -p_{n+1}, -l_1, \dots, -l_n]^\top \in
\mathbb{R}^{2n+1}$. -/
def controlGainVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) : EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
    if hi : i.1 < n + 1 then
      -controllerPCoeff n aStar θstar ⟨i.1, hi⟩
    else
      -controllerLCoeff n aStar θstar ⟨i.1 - (n + 1), by omega⟩)

/-- Definitional unfolding of `controlGainVec`. -/
theorem controlGainVec_def (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    controlGainVec n aStar θstar = WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
      if hi : i.1 < n + 1 then
        -controllerPCoeff n aStar θstar ⟨i.1, hi⟩
      else
        -controllerLCoeff n aStar θstar ⟨i.1 - (n + 1), by omega⟩) := by
  rw [controlGainVec]

/-- Coordinate extraction for `controlGainVec` on the `P`-block (`-p_{j+1}`). -/
@[simp]
theorem controlGainVec_apply_castAdd (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin (n + 1)) :
    controlGainVec n aStar θstar ⟨j.1, by omega⟩ = -controllerPCoeff n aStar θstar j := by
  have hj : (⟨j.1, by omega⟩ : Fin (2 * n + 1)).1 < n + 1 := j.2
  rw [controlGainVec_def]
  simp only [hj, ↓reduceDIte]

/-- Coordinate extraction for `controlGainVec` on the `L`-block (`-l_{j+1}`). -/
@[simp]
theorem controlGainVec_apply_natAdd (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) (j : Fin n) :
    controlGainVec n aStar θstar ⟨(n + 1) + j.1, by omega⟩ = -controllerLCoeff n aStar θstar j := by
  have hj : ¬ ((n + 1) + j.1 < n + 1) := by omega
  have hsub : (⟨(n + 1) + j.1 - (n + 1), by omega⟩ : Fin n) = j := Fin.ext (by simp)
  rw [controlGainVec_def]
  simp only [hj, ↓reduceDIte, hsub]

private lemma controllerPPoly_mem_degreeLT (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    controllerPPoly n aStar θstar ∈ ℝ[X]_(n + 1) := by
  rw [Polynomial.mem_degreeLT, controllerPPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun j _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr (by omega : n - j.1 < n + 1)

private lemma controllerLPoly_sub_mem_degreeLT (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    controllerLPoly n aStar θstar - X ^ n ∈ ℝ[X]_n := by
  rw [Polynomial.mem_degreeLT, controllerLPoly_def, add_sub_cancel_left]
  by_cases hn : n = 0
  · subst hn; simp
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr (by omega : n - 1 - j.1 < n)

private lemma sylvesterMap_apply_eq_mulVec (n : ℕ)
    (θstar : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (P : ℝ[X]_(n + 1)) (L₀ : ℝ[X]_n) :
    ∀ k : Fin ((n + 1) + n),
      (((auxDenomPoly n θstar).sylvesterMap (auxNumerPoly n θstar)
        (le_of_eq (natDegree_auxDenomPoly n θstar))
        (natDegree_auxNumerPoly_le n θstar) (P, L₀) : Polynomial ℝ).coeff k.1) =
        (((auxDenomPoly n θstar).sylvester (auxNumerPoly n θstar) (n + 1) n) *ᵥ
          (fun j : Fin ((n + 1) + n) ↦
            j.addCases (fun i ↦ (P : Polynomial ℝ).coeff i.1)
              (fun i ↦ (L₀ : Polynomial ℝ).coeff i.1))) k := by
  let f := auxDenomPoly n θstar
  let g := auxNumerPoly n θstar
  let hf : f.natDegree ≤ n + 1 := le_of_eq (natDegree_auxDenomPoly n θstar)
  let hg : g.natDegree ≤ n := natDegree_auxNumerPoly_le n θstar
  let b1 : Module.Basis (Fin ((n + 1) + n)) ℝ (ℝ[X]_(n + 1) × ℝ[X]_n) :=
    ((Polynomial.degreeLT.basis ℝ (n + 1)).prod (Polynomial.degreeLT.basis ℝ n)).reindex
      finSumFinEquiv
  let b2 : Module.Basis (Fin ((n + 1) + n)) ℝ (ℝ[X]_((n + 1) + n)) :=
    Polynomial.degreeLT.basis ℝ ((n + 1) + n)
  have hmat := Polynomial.toMatrix_sylvesterMap' f g hf hg
  have hrepr : b1.repr (P, L₀) =
      Finsupp.equivFunOnFinite.symm (fun j : Fin ((n + 1) + n) ↦
        j.addCases (fun i ↦ (P : Polynomial ℝ).coeff i.1)
          (fun i ↦ (L₀ : Polynomial ℝ).coeff i.1)) := by
    ext j
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      simp [b1, Polynomial.degreeLT.basis_repr]
    | right i =>
      rw [Fin.addCases_right]
      simp [b1, Polynomial.degreeLT.basis_repr]
  intro k
  have htoVec := LinearMap.toMatrix_mulVec_repr b1 b2 (Polynomial.sylvesterMap f g hf hg) (P, L₀)
  have hcoord := congr_fun htoVec k
  rw [hmat, hrepr] at hcoord
  simpa [b2, Polynomial.degreeLT.basis_repr, Finsupp.equivFunOnFinite_symm_apply_apply]
    using hcoord.symm

private lemma polePlacementSolVec_mulVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcop : IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    sylvesterMat n θstar *ᵥ polePlacementSolVec n aStar θstar =
      polePlacementRhsVec n aStar θstar := by
  rw [polePlacementSolVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_sylvesterMat hcop), Matrix.one_mulVec]

/-- Bézout pole-placement identity: whenever `auxDenomPoly n θstar` and `auxNumerPoly n θstar` are
coprime,
`auxDenomPoly n θstar * controllerLPoly n aStar θstar + auxNumerPoly n θstar *
controllerPPoly n aStar θstar = charTargetPoly n aStar`. -/
theorem bezout_controller_eq {n : ℕ} (aStar : Fin (2 * n + 1) → ℝ)
    {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcop : IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    auxDenomPoly n θstar * controllerLPoly n aStar θstar +
      auxNumerPoly n θstar * controllerPPoly n aStar θstar = charTargetPoly n aStar := by
  let P : ℝ[X]_(n + 1) :=
    ⟨controllerPPoly n aStar θstar, controllerPPoly_mem_degreeLT n aStar θstar⟩
  let L₀ : ℝ[X]_n :=
    ⟨controllerLPoly n aStar θstar - X ^ n, controllerLPoly_sub_mem_degreeLT n aStar θstar⟩
  have hcoeffP : ∀ i : Fin (n + 1),
      (P : Polynomial ℝ).coeff i.1 = polePlacementSolVec n aStar θstar ⟨i.1, by omega⟩ := by
    intro i
    change (controllerPPoly n aStar θstar).coeff i.1 = _
    rw [controllerPPoly_def, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    have hidx : (⟨n - i.1, by omega⟩ : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨n - i.1, by omega⟩]
    · have heq : i.1 = n - (⟨n - i.1, by omega⟩ : Fin (n + 1)).1 := by dsimp; omega
      split_ifs
      rw [controllerPCoeff_def]
      congr 1
      exact Fin.ext (by dsimp; omega)
    · intro j _ hj
      have hne : i.1 ≠ n - j.1 := fun heq ↦ hj (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro hmem; exact False.elim (hmem hidx)
  have hcoeffL : ∀ i : Fin n,
      (L₀ : Polynomial ℝ).coeff i.1 =
        polePlacementSolVec n aStar θstar ⟨(n + 1) + i.1, by omega⟩ := by
    intro i
    change (controllerLPoly n aStar θstar - X ^ n).coeff i.1 = _
    rw [controllerLPoly_def, add_sub_cancel_left, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    have hidx : (⟨n - 1 - i.1, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨n - 1 - i.1, by omega⟩]
    · have heq : i.1 = n - 1 - (⟨n - 1 - i.1, by omega⟩ : Fin n).1 := by dsimp; omega
      split_ifs
      rw [controllerLCoeff_def]
      congr 1
      exact Fin.ext (by dsimp; omega)
    · intro j _ hj
      have hne : i.1 ≠ n - 1 - j.1 := fun heq ↦ hj (Fin.ext (by dsimp; omega))
      simp [hne]
    · intro hmem; exact False.elim (hmem hidx)
  let e : Fin ((n + 1) + n) ≃ Fin (2 * n + 1) := finCongr (by omega)
  have hsol := polePlacementSolVec_mulVec n aStar hcop
  have hdeg_lhs :
      ((auxDenomPoly n θstar).sylvesterMap (auxNumerPoly n θstar)
        (le_of_eq (natDegree_auxDenomPoly n θstar))
        (natDegree_auxNumerPoly_le n θstar) (P, L₀) : Polynomial ℝ) =
        polePlacementRhsPoly n aStar θstar := by
    let rhsSub : ℝ[X]_((n + 1) + n) :=
      ⟨polePlacementRhsPoly n aStar θstar, by
        simpa [show (n + 1) + n = 2 * n + 1 by omega] using
          polePlacementRhsPoly_mem_degreeLT n aStar θstar⟩
    have hsub : ((auxDenomPoly n θstar).sylvesterMap (auxNumerPoly n θstar)
        (le_of_eq (natDegree_auxDenomPoly n θstar))
        (natDegree_auxNumerPoly_le n θstar) (P, L₀)) = rhsSub := by
      apply (Polynomial.degreeLT.basis ℝ ((n + 1) + n)).repr.injective
      ext k
      rw [Polynomial.degreeLT.basis_repr, Polynomial.degreeLT.basis_repr]
      change _ = (polePlacementRhsPoly n aStar θstar).coeff k.1
      rw [sylvesterMap_apply_eq_mulVec n θstar P L₀ k]
      have hvec : (fun j : Fin ((n + 1) + n) ↦
          j.addCases (fun i ↦ (P : Polynomial ℝ).coeff i.1)
            (fun i ↦ (L₀ : Polynomial ℝ).coeff i.1)) =
          fun j ↦ polePlacementSolVec n aStar θstar (e j) := by
        ext j
        induction j using Fin.addCases with
        | left i =>
          rw [Fin.addCases_left, hcoeffP i]
          rfl
        | right i =>
          rw [Fin.addCases_right, hcoeffL i]
          rfl
      rw [hvec]
      have hmul_eq : ((auxDenomPoly n θstar).sylvester (auxNumerPoly n θstar) (n + 1) n *ᵥ
          fun j ↦ polePlacementSolVec n aStar θstar (e j)) k =
          (sylvesterMat n θstar *ᵥ polePlacementSolVec n aStar θstar) (e k) := by
        rw [sylvesterMat_def]
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        refine (Equiv.sum_comp e.symm _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        congr 1
      rw [hmul_eq, hsol, polePlacementRhsVec_def]
      rfl
    exact congrArg Subtype.val hsub
  change auxDenomPoly n θstar * (L₀ : Polynomial ℝ) + auxNumerPoly n θstar * (P : Polynomial ℝ) =
      polePlacementRhsPoly n aStar θstar at hdeg_lhs
  rw [polePlacementRhsPoly_def] at hdeg_lhs
  have hL : controllerLPoly n aStar θstar = X ^ n + (L₀ : Polynomial ℝ) := by
    change controllerLPoly n aStar θstar = X ^ n + (controllerLPoly n aStar θstar - X ^ n)
    abel
  rw [hL, mul_add, add_assoc]
  change auxDenomPoly n θstar * X ^ n +
      (auxDenomPoly n θstar * (L₀ : Polynomial ℝ) + auxNumerPoly n θstar * (P : Polynomial ℝ)) = _
  rw [hdeg_lhs]
  abel

/-- Uniqueness of Bézout pole-placement polynomials: if `L` is monic of degree `n` (specifically
`L - X^n ∈ ℝ[X]_n`) and `P ∈ ℝ[X]_(n+1)` solve
`auxDenomPoly n θstar * L + auxNumerPoly n θstar * P = charTargetPoly n aStar`, then
`L = controllerLPoly n aStar θstar` and `P = controllerPPoly n aStar θstar`. -/
theorem bezout_controller_unique {n : ℕ} (aStar : Fin (2 * n + 1) → ℝ)
    {θstar : EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hcop : IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar))
    {L P : Polynomial ℝ} (hL : L - X ^ n ∈ ℝ[X]_n) (hP : P ∈ ℝ[X]_(n + 1))
    (heq : auxDenomPoly n θstar * L + auxNumerPoly n θstar * P = charTargetPoly n aStar) :
    L = controllerLPoly n aStar θstar ∧ P = controllerPPoly n aStar θstar := by
  let f := auxDenomPoly n θstar
  let g := auxNumerPoly n θstar
  let hf : f.natDegree ≤ n + 1 := le_of_eq (natDegree_auxDenomPoly n θstar)
  let hg : g.natDegree ≤ n := natDegree_auxNumerPoly_le n θstar
  let P₁ : ℝ[X]_(n + 1) := ⟨P, hP⟩
  let L₁ : ℝ[X]_n := ⟨L - X ^ n, hL⟩
  let P₂ : ℝ[X]_(n + 1) :=
    ⟨controllerPPoly n aStar θstar, controllerPPoly_mem_degreeLT n aStar θstar⟩
  let L₂ : ℝ[X]_n :=
    ⟨controllerLPoly n aStar θstar - X ^ n, controllerLPoly_sub_mem_degreeLT n aStar θstar⟩
  have h1 : Polynomial.sylvesterMap f g hf hg (P₁, L₁) =
      Polynomial.sylvesterMap f g hf hg (P₂, L₂) := by
    apply Subtype.ext
    change f * (L - X ^ n) + g * P =
      f * (controllerLPoly n aStar θstar - X ^ n) + g * controllerPPoly n aStar θstar
    have h2 := bezout_controller_eq aStar hcop
    change f * controllerLPoly n aStar θstar + g * controllerPPoly n aStar θstar =
      charTargetPoly n aStar at h2
    calc f * (L - X ^ n) + g * P
        = (f * L + g * P) - f * X ^ n := by ring
      _ = charTargetPoly n aStar - f * X ^ n := by rw [heq]
      _ = (f * controllerLPoly n aStar θstar + g * controllerPPoly n aStar θstar) - f * X ^ n := by
          rw [h2]
      _ = f * (controllerLPoly n aStar θstar - X ^ n) + g * controllerPPoly n aStar θstar := by
          ring
  have hcomp := Polynomial.adjSylvester_comp_sylvesterMap f g hf hg
  have happ : Polynomial.adjSylvester f g (Polynomial.sylvesterMap f g hf hg (P₁, L₁)) =
      Polynomial.adjSylvester f g (Polynomial.sylvesterMap f g hf hg (P₂, L₂)) :=
    congrArg (Polynomial.adjSylvester f g) h1
  have hres1 : (Polynomial.adjSylvester f g ∘ₗ Polynomial.sylvesterMap f g hf hg) (P₁, L₁) =
      (f.resultant g (n + 1) n) • (P₁, L₁) := by
    rw [hcomp]
    rfl
  have hres2 : (Polynomial.adjSylvester f g ∘ₗ Polynomial.sylvesterMap f g hf hg) (P₂, L₂) =
      (f.resultant g (n + 1) n) • (P₂, L₂) := by
    rw [hcomp]
    rfl
  have hsmul : (f.resultant g (n + 1) n) • (P₁, L₁) = (f.resultant g (n + 1) n) • (P₂, L₂) := by
    rw [← hres1, ← hres2]
    exact happ
  have hdet_ne : f.resultant g (n + 1) n ≠ 0 := by
    have hdet : (sylvesterMat n θstar).det = f.resultant g (n + 1) n := by
      rw [sylvesterMat_def, Matrix.det_reindex_self]
      rfl
    rw [← hdet]
    exact (isUnit_sylvesterMat hcop).ne_zero
  have hpair : (P₁, L₁) = (P₂, L₂) := by
    have hinv := congrArg ((f.resultant g (n + 1) n)⁻¹ • ·) hsmul
    simpa [inv_smul_smul₀ hdet_ne] using hinv
  have hPeq : P = controllerPPoly n aStar θstar :=
    congrArg Subtype.val (congrArg Prod.fst hpair)
  have hLeq : L - X ^ n = controllerLPoly n aStar θstar - X ^ n :=
    congrArg Subtype.val (congrArg Prod.snd hpair)
  exact ⟨sub_left_inj.mp hLeq, hPeq⟩

/-- Continuity of `sylvesterMat n` on all of `EuclideanSpace ℝ (Fin (2 * n + 1))`. -/
theorem continuous_sylvesterMat (n : ℕ) :
    Continuous (sylvesterMat n) := by
  refine continuous_matrix fun i j ↦ ?_
  simp_rw [sylvesterMat_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp_rw [Polynomial.sylvester, Matrix.of_apply]
  have hcoord : ∀ k : Fin (2 * n + 1),
      Continuous fun θstar : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ θstar k :=
    fun k ↦ (PiLp.continuous_apply 2 _ k).comp continuous_id
  have hAcoeff : ∀ m : ℕ, Continuous fun θstar ↦ (auxDenomPoly n θstar).coeff m := by
    intro m
    simp_rw [auxDenomPoly_def, coeff_sub, coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    refine continuous_const.sub (continuous_finsetSum _ fun k _ ↦ ?_)
    split_ifs
    · exact hcoord ⟨k.1, by omega⟩
    · exact continuous_const
  have hBcoeff : ∀ m : ℕ, Continuous fun θstar ↦ (auxNumerPoly n θstar).coeff m := by
    intro m
    simp_rw [auxNumerPoly_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine continuous_finsetSum _ fun k _ ↦ ?_
    split_ifs
    · exact hcoord ⟨(n + 1) + k.1, by omega⟩
    · exact continuous_const
  have hgen : ∀ i' k : Fin ((n + 1) + n),
      Continuous fun θstar ↦
        Fin.addCases (motive := fun _ ↦ ℝ)
          (fun j₁ ↦ if (i' : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + n) then
            (auxNumerPoly n θstar).coeff (i' - j₁) else 0)
          (fun j₁ ↦ if (i' : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + (n + 1)) then
            (auxDenomPoly n θstar).coeff (i' - j₁) else 0)
          k := by
    intro i' k
    by_cases hk : k.1 < n + 1
    · have hk_eq : k = Fin.castAdd n ⟨k.1, hk⟩ := Fin.ext rfl
      rw [hk_eq]
      simp only [Fin.addCases_left]
      by_cases hmem : (i' : ℕ) ∈ Set.Icc (k.1 : ℕ) (k.1 + n)
      · simp only [hmem, ↓reduceIte]
        exact hBcoeff _
      · simp only [hmem, ↓reduceIte]
        exact continuous_const
    · have hk_eq : k = Fin.natAdd (n + 1) ⟨k.1 - (n + 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hk_eq]
      simp only [Fin.addCases_right]
      by_cases hmem : (i' : ℕ) ∈ Set.Icc (k.1 - (n + 1) : ℕ) (k.1 - (n + 1) + (n + 1))
      · simp only [hmem, ↓reduceIte]
        exact hAcoeff _
      · simp only [hmem, ↓reduceIte]
        exact continuous_const
  exact hgen _ _

/-- Continuity of `polePlacementRhsVec n aStar`. -/
theorem continuous_polePlacementRhsVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    Continuous (polePlacementRhsVec n aStar) := by
  rw [continuous_pi_iff]
  intro k
  simp_rw [polePlacementRhsVec_def, polePlacementRhsPoly_def, coeff_sub, coeff_mul_X_pow']
  refine continuous_const.sub ?_
  split_ifs
  · simp_rw [auxDenomPoly_def, coeff_sub, coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    refine continuous_const.sub (continuous_finsetSum _ fun j _ ↦ ?_)
    split_ifs
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_id
    · exact continuous_const
  · exact continuous_const

private lemma continuousOn_sylvesterMat_inv (n : ℕ)
    {T : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hcop : ∀ θstar ∈ T, IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    ContinuousOn (fun θstar ↦ (sylvesterMat n θstar)⁻¹) T := by
  have hcont_det : Continuous fun θstar ↦ (sylvesterMat n θstar).det :=
    (continuous_sylvesterMat n).matrix_det
  have hcont_adj : Continuous fun θstar ↦ (sylvesterMat n θstar).adjugate :=
    (continuous_sylvesterMat n).matrix_adjugate
  have hinv_eq : ∀ θstar ∈ T, (sylvesterMat n θstar)⁻¹ =
      ((sylvesterMat n θstar).det)⁻¹ • (sylvesterMat n θstar).adjugate := fun θstar _ ↦ by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  refine ContinuousOn.congr ?_ hinv_eq
  exact (ContinuousOn.inv₀ hcont_det.continuousOn (fun θstar hθ ↦
    (isUnit_sylvesterMat (hcop θstar hθ)).ne_zero)).smul hcont_adj.continuousOn

/-- Continuity of `θ* ↦ K_{θ*}` on any subset `T` where `auxDenomPoly n θ*` and
`auxNumerPoly n θ*` are coprime (in particular on `auxParamSet n S`). -/
theorem continuousOn_controlGainVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ)
    {T : Set (EuclideanSpace ℝ (Fin (2 * n + 1)))}
    (hcop : ∀ θstar ∈ T, IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar)) :
    ContinuousOn (controlGainVec n aStar) T := by
  have hcont_inv := continuousOn_sylvesterMat_inv n hcop
  have hcont_sol : ContinuousOn (polePlacementSolVec n aStar) T := by
    rw [continuousOn_pi]
    intro i
    simp_rw [polePlacementSolVec_def, Matrix.mulVec, dotProduct]
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    have hij :=
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_id)).continuousOn.comp
        hcont_inv (Set.mapsTo_univ _ _)
    have hj := ((continuous_apply j).comp (continuous_polePlacementRhsVec n aStar)).continuousOn
      (s := T)
    exact hij.mul hj
  have hcont_vec : ContinuousOn (fun θstar ↦ (fun i : Fin (2 * n + 1) ↦
      if hi : i.1 < n + 1 then
        -controllerPCoeff n aStar θstar ⟨i.1, hi⟩
      else
        -controllerLCoeff n aStar θstar ⟨i.1 - (n + 1), by omega⟩)) T := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i.1 < n + 1
    · have hsub : (fun θstar ↦
          if h : i.1 < n + 1 then -controllerPCoeff n aStar θstar ⟨i.1, h⟩
          else -controllerLCoeff n aStar θstar ⟨i.1 - (n + 1), by omega⟩) =
          fun θstar ↦ -polePlacementSolVec n aStar θstar ⟨n - i.1, by omega⟩ := by
        ext θstar
        simp only [hi, ↓reduceDIte, controllerPCoeff_def]
      rw [hsub]
      exact (((continuous_apply (⟨n - i.1, by omega⟩ : Fin (2 * n + 1))).continuousOn).comp
        hcont_sol (Set.mapsTo_univ _ _)).neg
    · have hsub : (fun θstar ↦
          if h : i.1 < n + 1 then -controllerPCoeff n aStar θstar ⟨i.1, h⟩
          else -controllerLCoeff n aStar θstar ⟨i.1 - (n + 1), by omega⟩) =
          fun θstar ↦ -polePlacementSolVec n aStar θstar
            ⟨(n + 1) + (n - 1 - (i.1 - (n + 1))), by omega⟩ := by
        ext θstar
        simp only [hi, ↓reduceDIte, controllerLCoeff_def]
      rw [hsub]
      exact (((continuous_apply
        (⟨(n + 1) + (n - 1 - (i.1 - (n + 1))), by omega⟩ : Fin (2 * n + 1))).continuousOn).comp
        hcont_sol (Set.mapsTo_univ _ _)).neg
  have hcomp := (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n + 1) ↦ ℝ)).continuousOn.comp hcont_vec
    (Set.mapsTo_univ _ _)
  refine hcomp.congr fun θstar _ ↦ ?_
  rw [controlGainVec_def]
  rfl

section Lipschitz

open scoped Matrix.Norms.L2Operator

private lemma norm_mulVec_le_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.cstar_norm_def, ← Matrix.toEuclideanCLM_toLp M v]
  exact ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) (WithLp.toLp 2 v)

private lemma exists_lipschitz_sylvesterMat (n : ℕ) :
    ∃ L > 0, ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin (2 * n + 1)),
      ‖sylvesterMat n θ₁ - sylvesterMat n θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  let L : ℝ := ((2 * n + 1 : ℝ) * (2 * n + 1 : ℝ)) + 1
  refine ⟨L, by positivity, fun θ₁ θ₂ ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hact :
      (Matrix.toEuclideanCLM (n := Fin (2 * n + 1)) (𝕜 := ℝ)
        (sylvesterMat n θ₁ - sylvesterMat n θ₂)) x =
      WithLp.toLp 2 ((sylvesterMat n θ₁ - sylvesterMat n θ₂) *ᵥ x.ofLp) :=
    Matrix.toEuclideanCLM_toLp (sylvesterMat n θ₁ - sylvesterMat n θ₂) x.ofLp
  rw [hact]
  have hentry : ∀ i j : Fin (2 * n + 1),
      |(sylvesterMat n θ₁ - sylvesterMat n θ₂) i j| ≤ ‖θ₁ - θ₂‖ := by
    intro i j
    rw [Matrix.sub_apply, sylvesterMat_def]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Polynomial.sylvester, Matrix.of_apply]
    let e : Fin ((n + 1) + n) ≃ Fin (2 * n + 1) := finCongr (by omega)
    let i' := e.symm i
    change |(auxDenomPoly n θ₁).sylvester (auxNumerPoly n θ₁) (n + 1) n i' (e.symm j) -
        (auxDenomPoly n θ₂).sylvester (auxNumerPoly n θ₂) (n + 1) n i' (e.symm j)| ≤
      ‖θ₁ - θ₂‖
    generalize e.symm j = j'
    induction j' using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · simp only [auxNumerPoly_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          ← Finset.sum_sub_distrib]
        by_cases hex : ∃ k : Fin n, i'.1 - j₁.1 = n - 1 - k.1
        · obtain ⟨k₀, hk₀⟩ := hex
          rw [Finset.sum_eq_single k₀]
          · simp only [hk₀, ↓reduceIte, auxB_def]
            have hsub : θ₁ ⟨n + 1 + k₀.1, by omega⟩ - θ₂ ⟨n + 1 + k₀.1, by omega⟩ =
                (θ₁ - θ₂) ⟨n + 1 + k₀.1, by omega⟩ := rfl
            rw [hsub]
            exact PiLp.norm_apply_le (θ₁ - θ₂) _
          · intro k _ hk
            have hne : i'.1 - j₁.1 ≠ n - 1 - k.1 := fun heq ↦ hk (Fin.ext (by omega))
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
        · push Not at hex
          simp [hex]
      · simp [norm_nonneg]
    | right j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · simp only [auxDenomPoly_def, coeff_sub, coeff_X_pow, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow]
        have hcancel : (if i'.1 - j₁.1 = n + 1 then (1 : ℝ) else 0) -
            (∑ k : Fin (n + 1), if i'.1 - j₁.1 = n - k.1 then auxA n θ₁ k else 0) -
            ((if i'.1 - j₁.1 = n + 1 then (1 : ℝ) else 0) -
              (∑ k : Fin (n + 1), if i'.1 - j₁.1 = n - k.1 then auxA n θ₂ k else 0)) =
            ∑ k : Fin (n + 1),
              ((if i'.1 - j₁.1 = n - k.1 then auxA n θ₂ k else 0) -
                (if i'.1 - j₁.1 = n - k.1 then auxA n θ₁ k else 0)) := by
          rw [Finset.sum_sub_distrib]
          ring
        rw [hcancel]
        by_cases hex : ∃ k : Fin (n + 1), i'.1 - j₁.1 = n - k.1
        · obtain ⟨k₀, hk₀⟩ := hex
          rw [Finset.sum_eq_single k₀]
          · simp only [hk₀, ↓reduceIte, auxA_def]
            have hsub : θ₂ ⟨k₀.1, by omega⟩ - θ₁ ⟨k₀.1, by omega⟩ =
                (θ₂ - θ₁) ⟨k₀.1, by omega⟩ := rfl
            rw [hsub, ← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le (θ₂ - θ₁) _).trans_eq (norm_sub_rev θ₂ θ₁)
          · intro k _ hk
            have hne : i'.1 - j₁.1 ≠ n - k.1 := fun heq ↦ hk (Fin.ext (by omega))
            simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))
        · push Not at hex
          simp [hex]
      · simp [norm_nonneg]
  have hrow : ∀ i : Fin (2 * n + 1),
      |((sylvesterMat n θ₁ - sylvesterMat n θ₂) *ᵥ x.ofLp) i| ≤
        (2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖ := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : Fin (2 * n + 1), |(sylvesterMat n θ₁ - sylvesterMat n θ₂) i j * x.ofLp j|
        ≤ ∑ _j : Fin (2 * n + 1), ‖θ₁ - θ₂‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul (hentry i j) ?_ (abs_nonneg _) (norm_nonneg _)
          exact PiLp.norm_apply_le x j
      _ = (2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin (2 * n + 1),
      ‖WithLp.toLp 2 ((sylvesterMat n θ₁ - sylvesterMat n θ₂) *ᵥ x.ofLp) i‖ ^ 2 ≤
      ((2 * n + 1 : ℝ) * (2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by
    calc ∑ i : Fin (2 * n + 1),
          ‖((sylvesterMat n θ₁ - sylvesterMat n θ₂) *ᵥ x.ofLp) i‖ ^ 2
        ≤ ∑ _i : Fin (2 * n + 1), ((2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
      _ = (2 * n + 1 : ℝ) * ((2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((2 * n + 1 : ℝ) * (2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖) ^ 2 := by
          have h1 : (1 : ℝ) ≤ 2 * n + 1 := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
          have hsq' : (2 * n + 1 : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ((2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖)]
  refine (Real.sqrt_le_sqrt hsq).trans ?_
  rw [Real.sqrt_sq (by positivity)]
  have hle_L : (2 * n + 1 : ℝ) * (2 * n + 1 : ℝ) ≤ L := by dsimp [L]; linarith
  calc (2 * n + 1 : ℝ) * (2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ * ‖x‖
      ≤ L * ‖θ₁ - θ₂‖ * ‖x‖ := by gcongr

private lemma exists_lipschitz_polePlacementRhsVec (n : ℕ) (aStar : Fin (2 * n + 1) → ℝ) :
    ∃ L > 0, ∀ θ₁ θ₂ : EuclideanSpace ℝ (Fin (2 * n + 1)),
      ‖WithLp.toLp 2 (polePlacementRhsVec n aStar θ₁ - polePlacementRhsVec n aStar θ₂)‖ ≤
        L * ‖θ₁ - θ₂‖ := by
  let L : ℝ := 2 * n + 2
  refine ⟨L, by positivity, fun θ₁ θ₂ ↦ ?_⟩
  have hcoord : ∀ k : Fin (2 * n + 1),
      |(polePlacementRhsVec n aStar θ₁ - polePlacementRhsVec n aStar θ₂) k| ≤ ‖θ₁ - θ₂‖ := by
    intro k
    rw [Pi.sub_apply, polePlacementRhsVec_def, polePlacementRhsVec_def,
      polePlacementRhsPoly_def, polePlacementRhsPoly_def]
    dsimp only
    rw [coeff_sub, coeff_sub, sub_sub_sub_cancel_left]
    by_cases hk : n ≤ k.1
    · rw [coeff_mul_X_pow', coeff_mul_X_pow']
      simp only [hk, ↓reduceIte, auxDenomPoly_def, coeff_sub, coeff_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have hcancel : (if k.1 - n = n + 1 then (1 : ℝ) else 0) -
          (∑ j : Fin (n + 1), if k.1 - n = n - j.1 then auxA n θ₂ j else 0) -
          ((if k.1 - n = n + 1 then (1 : ℝ) else 0) -
            (∑ j : Fin (n + 1), if k.1 - n = n - j.1 then auxA n θ₁ j else 0)) =
          ∑ j : Fin (n + 1),
            ((if k.1 - n = n - j.1 then auxA n θ₁ j else 0) -
              (if k.1 - n = n - j.1 then auxA n θ₂ j else 0)) := by
        rw [Finset.sum_sub_distrib]
        ring
      rw [hcancel]
      by_cases hex : ∃ j : Fin (n + 1), k.1 - n = n - j.1
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · simp only [hj₀, ↓reduceIte, auxA_def]
          have hsub : θ₁ ⟨j₀.1, by omega⟩ - θ₂ ⟨j₀.1, by omega⟩ =
              (θ₁ - θ₂) ⟨j₀.1, by omega⟩ := rfl
          rw [hsub]
          exact PiLp.norm_apply_le (θ₁ - θ₂) _
        · intro j _ hj
          have hne : k.1 - n ≠ n - j.1 := fun heq ↦ hj (Fin.ext (by omega))
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
      · push Not at hex
        simp [hex]
    · rw [coeff_mul_X_pow', coeff_mul_X_pow']
      simp only [hk, ↓reduceIte, sub_self, abs_zero]
      exact norm_nonneg _
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ k : Fin (2 * n + 1),
      ‖(polePlacementRhsVec n aStar θ₁ - polePlacementRhsVec n aStar θ₂) k‖ ^ 2 ≤
      (L * ‖θ₁ - θ₂‖) ^ 2 := by
    calc ∑ k : Fin (2 * n + 1),
          ‖(polePlacementRhsVec n aStar θ₁ - polePlacementRhsVec n aStar θ₂) k‖ ^ 2
        ≤ ∑ _k : Fin (2 * n + 1), ‖θ₁ - θ₂‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
      _ = (2 * n + 1 : ℝ) * ‖θ₁ - θ₂‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (L * ‖θ₁ - θ₂‖) ^ 2 := by
          have h1 : (2 * n + 1 : ℝ) ≤ L ^ 2 := by
            dsimp [L]
            nlinarith
          nlinarith [sq_nonneg ‖θ₁ - θ₂‖]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- Global Lipschitz bound on the control gain vector `K_{θ*}`: under admissibility and nonzero
static gain on `S`, there exists $\overline{K} > 0$ such that
$\|K_{\theta_1} - K_{\theta_2}\| \le \overline{K} \|\theta_1 - \theta_2\|$ for all
$\theta_1, \theta_2 \in \overline{\mathcal{S}}$. -/
theorem exists_lipschitz_controlGainVec_on_auxParamSet {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (2 * n)))}
    (hS₁ : IsAdmissibleParamSet n S) (hS₂ : HasNonzeroStaticGain n S)
    (aStar : Fin (2 * n + 1) → ℝ) :
    ∃ K_bar > 0, ∀ θ₁ ∈ auxParamSet n S, ∀ θ₂ ∈ auxParamSet n S,
      ‖controlGainVec n aStar θ₁ - controlGainVec n aStar θ₂‖ ≤ K_bar * ‖θ₁ - θ₂‖ := by
  by_cases hNe : S.Nonempty
  · have hn : 0 < n := pos_of_nonempty_of_hasNonzeroStaticGain hNe hS₂
    let Sbar := auxParamSet n S
    have hComp : IsCompact Sbar := isCompact_auxParamSet hS₁.2.1
    have hNeBar : Sbar.Nonempty := hNe.image _
    have hcop : ∀ θstar ∈ Sbar, IsCoprime (auxDenomPoly n θstar) (auxNumerPoly n θstar) :=
      fun θstar hθ ↦ isCoprime_auxPoly_of_mem_auxParamSet hn hS₁ hS₂ hθ
    have hcont_inv := continuousOn_sylvesterMat_inv n hcop
    obtain ⟨θ_inv, -, hinv_max⟩ := hComp.exists_isMaxOn hNeBar hcont_inv.norm
    obtain ⟨θ_rhs, -, hrhs_max⟩ := hComp.exists_isMaxOn hNeBar
      ((PiLp.continuous_toLp 2 (fun _ : Fin (2 * n + 1) ↦ ℝ)).comp
        (continuous_polePlacementRhsVec n aStar)).continuousOn.norm
    let B_inv : ℝ := max 1 ‖(sylvesterMat n θ_inv)⁻¹‖
    let B_rhs : ℝ := max 1 ‖WithLp.toLp 2 (polePlacementRhsVec n aStar θ_rhs)‖
    obtain ⟨L_M, hLM_pos, hLM⟩ := exists_lipschitz_sylvesterMat n
    obtain ⟨L_b, hLb_pos, hLb⟩ := exists_lipschitz_polePlacementRhsVec n aStar
    let K_bar : ℝ := B_inv * L_b + B_inv ^ 2 * L_M * B_rhs
    refine ⟨K_bar, by positivity, fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_⟩
    have hnorm_K : ‖controlGainVec n aStar θ₁ - controlGainVec n aStar θ₂‖ =
        ‖WithLp.toLp 2 (polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂)‖ := by
      let fPerm : Fin (2 * n + 1) → Fin (2 * n + 1) := fun i ↦
        if hi : i.1 < n + 1 then ⟨n - i.1, by omega⟩
        else ⟨(n + 1) + (n - 1 - (i.1 - (n + 1))), by omega⟩
      have hfPerm_inj : Function.Injective fPerm := by
        intro i j hij
        dsimp [fPerm] at hij
        by_cases hi : i.1 < n + 1 <;> by_cases hj : j.1 < n + 1
        · simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at hij
          exact Fin.ext (by omega)
        · simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at hij
          omega
        · simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at hij
          omega
        · simp only [hi, hj, ↓reduceDIte, Fin.mk.injEq] at hij
          exact Fin.ext (by omega)
      have hfPerm_bij : Function.Bijective fPerm :=
        (Fintype.bijective_iff_injective_and_card fPerm).mpr ⟨hfPerm_inj, rfl⟩
      let ePerm : Equiv.Perm (Fin (2 * n + 1)) := Equiv.ofBijective fPerm hfPerm_bij
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      congr 1
      have hperm_sum : (∑ i : Fin (2 * n + 1),
          ‖(controlGainVec n aStar θ₁ - controlGainVec n aStar θ₂) i‖ ^ 2) =
          ∑ i : Fin (2 * n + 1),
            ‖(polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂) (ePerm i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : (controlGainVec n aStar θ₁ - controlGainVec n aStar θ₂) i =
            -(polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂) (ePerm i) := by
          have hePerm : ePerm i = fPerm i := Equiv.ofBijective_apply fPerm hfPerm_bij i
          rw [hePerm]
          change controlGainVec n aStar θ₁ i - controlGainVec n aStar θ₂ i =
            -(polePlacementSolVec n aStar θ₁ (fPerm i) - polePlacementSolVec n aStar θ₂ (fPerm i))
          by_cases hi : i.1 < n + 1
          · simp only [controlGainVec_def, hi, ↓reduceDIte, controllerPCoeff_def, fPerm]
            ring
          · simp only [controlGainVec_def, hi, ↓reduceDIte, controllerLCoeff_def, fPerm]
            ring
        rw [heq, norm_neg]
      rw [hperm_sum]
      change ∑ i : Fin (2 * n + 1),
          ‖(polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂) (ePerm i)‖ ^ 2 =
        ∑ j : Fin (2 * n + 1),
          ‖(polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂) j‖ ^ 2
      exact Equiv.sum_comp ePerm
        (fun j ↦ ‖(polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂) j‖ ^ 2)
    rw [hnorm_K]
    let M₁ := sylvesterMat n θ₁
    let M₂ := sylvesterMat n θ₂
    let b₁ := polePlacementRhsVec n aStar θ₁
    let b₂ := polePlacementRhsVec n aStar θ₂
    have hu₁ : IsUnit M₁.det := isUnit_sylvesterMat (hcop θ₁ hθ₁)
    have hu₂ : IsUnit M₂.det := isUnit_sylvesterMat (hcop θ₂ hθ₂)
    have hinv_diff : M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by
      calc M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * 1 - 1 * M₂⁻¹ := by simp
        _ = M₁⁻¹ * (M₂ * M₂⁻¹) - (M₁⁻¹ * M₁) * M₂⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hu₂, Matrix.nonsing_inv_mul _ hu₁]
        _ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hsol_diff : polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂ =
        M₁⁻¹ *ᵥ (b₁ - b₂) + (M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂ := by
      simp only [polePlacementSolVec_def]
      change M₁⁻¹ *ᵥ b₁ - M₂⁻¹ *ᵥ b₂ = _
      calc M₁⁻¹ *ᵥ b₁ - M₂⁻¹ *ᵥ b₂
          = M₁⁻¹ *ᵥ (b₁ - b₂) + (M₁⁻¹ - M₂⁻¹) *ᵥ b₂ := by
            rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
            abel
        _ = M₁⁻¹ *ᵥ (b₁ - b₂) + (M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂ := by rw [hinv_diff]
    have h1 : ‖WithLp.toLp 2 (M₁⁻¹ *ᵥ (b₁ - b₂))‖ ≤ ‖M₁⁻¹‖ * ‖WithLp.toLp 2 (b₁ - b₂)‖ :=
      norm_mulVec_le_opNorm M₁⁻¹ (b₁ - b₂)
    have h2 : ‖WithLp.toLp 2 ((M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂)‖ ≤
        ‖M₁⁻¹ * (M₂ - M₁) * M₂⁻¹‖ * ‖WithLp.toLp 2 b₂‖ :=
      norm_mulVec_le_opNorm (M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) b₂
    have hM_diff : ‖M₁⁻¹ * (M₂ - M₁) * M₂⁻¹‖ ≤ ‖M₁⁻¹‖ * ‖M₂ - M₁‖ * ‖M₂⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    have hM₁_le : ‖M₁⁻¹‖ ≤ B_inv := (hinv_max hθ₁).trans (le_max_right _ _)
    have hM₂_le : ‖M₂⁻¹‖ ≤ B_inv := (hinv_max hθ₂).trans (le_max_right _ _)
    have hb₂_le : ‖WithLp.toLp 2 b₂‖ ≤ B_rhs := (hrhs_max hθ₂).trans (le_max_right _ _)
    have hM₂₁ : ‖M₂ - M₁‖ ≤ L_M * ‖θ₁ - θ₂‖ := by
      rw [norm_sub_rev M₂ M₁]
      exact hLM θ₁ θ₂
    have hb₁₂ : ‖WithLp.toLp 2 (b₁ - b₂)‖ ≤ L_b * ‖θ₁ - θ₂‖ := hLb θ₁ θ₂
    have hterm1 : ‖WithLp.toLp 2 (M₁⁻¹ *ᵥ (b₁ - b₂))‖ ≤ B_inv * L_b * ‖θ₁ - θ₂‖ := by
      calc ‖WithLp.toLp 2 (M₁⁻¹ *ᵥ (b₁ - b₂))‖
          ≤ ‖M₁⁻¹‖ * ‖WithLp.toLp 2 (b₁ - b₂)‖ := h1
        _ ≤ B_inv * (L_b * ‖θ₁ - θ₂‖) :=
            mul_le_mul hM₁_le hb₁₂ (norm_nonneg _) (by positivity)
        _ = B_inv * L_b * ‖θ₁ - θ₂‖ := by ring
    have hterm2 : ‖WithLp.toLp 2 ((M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂)‖ ≤
        B_inv ^ 2 * L_M * B_rhs * ‖θ₁ - θ₂‖ := by
      calc ‖WithLp.toLp 2 ((M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂)‖
          ≤ ‖M₁⁻¹ * (M₂ - M₁) * M₂⁻¹‖ * ‖WithLp.toLp 2 b₂‖ := h2
        _ ≤ (‖M₁⁻¹‖ * ‖M₂ - M₁‖ * ‖M₂⁻¹‖) * B_rhs :=
            mul_le_mul hM_diff hb₂_le (norm_nonneg _) (by positivity)
        _ ≤ (B_inv * (L_M * ‖θ₁ - θ₂‖) * B_inv) * B_rhs := by gcongr
        _ = B_inv ^ 2 * L_M * B_rhs * ‖θ₁ - θ₂‖ := by ring
    calc ‖WithLp.toLp 2 (polePlacementSolVec n aStar θ₁ - polePlacementSolVec n aStar θ₂)‖
        = ‖WithLp.toLp 2 (M₁⁻¹ *ᵥ (b₁ - b₂)) +
            WithLp.toLp 2 ((M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂)‖ := by
            congr 1
            ext i
            exact congrFun hsol_diff i
      _ ≤ ‖WithLp.toLp 2 (M₁⁻¹ *ᵥ (b₁ - b₂))‖ +
            ‖WithLp.toLp 2 ((M₁⁻¹ * (M₂ - M₁) * M₂⁻¹) *ᵥ b₂)‖ := norm_add_le _ _
      _ ≤ B_inv * L_b * ‖θ₁ - θ₂‖ + B_inv ^ 2 * L_M * B_rhs * ‖θ₁ - θ₂‖ :=
            add_le_add hterm1 hterm2
      _ = K_bar * ‖θ₁ - θ₂‖ := by dsimp [K_bar]; ring
  · refine ⟨1, zero_lt_one, fun θ₁ hθ₁ _ _ ↦ ?_⟩
    exfalso
    rw [auxParamSet_def] at hθ₁
    obtain ⟨θ, hθS, _⟩ := hθ₁
    exact hNe ⟨θ, hθS⟩

end Lipschitz

end Controller

end Papers.arxiv_2508_12225
