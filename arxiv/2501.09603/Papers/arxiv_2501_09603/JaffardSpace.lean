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

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Papers.arxiv_2501_09603.OperatorMatrix
public import Papers.arxiv_2501_09603.RelativelySeparated

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# The Jaffard Class $\mathcal{J}_s$ and Boundedness on Weighted $\ell^p_m(X; \mathcal{H})$ Spaces

This module defines the Jaffard class $\mathcal{J}_s(X; \mathcal{B}(\mathcal{H}))$ of
operator-valued matrices with polynomial off-diagonal decay as a Banach space with isometric
conjugate-transpose involution, establishes its bounded action on moderate-weight sequence spaces
$\ell^p_m(X; \mathcal{H})$ across the full exponent range $\frac{d}{s - r} < p \le \infty$, and
deduces the canonical continuous linear operator embedding into
$\mathcal{B}(\ell^p(X; \mathcal{H}))$ for $1 \le p \le \infty$. All declarations live in
`namespace Papers.arxiv_2501_09603`.

## Main declarations

* **Jaffard pair weight, membership predicate, and Banach space**:
  - `jaffardPairWeight`, `jaffardPairWeight_def`, `jaffardPairWeight_apply`,
    `jaffardPairWeight_pos`: the pair weight $u_s(k, l) = \nu_s(k - l) = (1 + \|k - l\|)^s$ on
    $X \times X$.
  - `MemJaffard`, `memJaffard_def`, `memJaffard_iff`, `memJaffard_iff_exists_pos_bound`:
    characterization of Jaffard-class operator matrices by weighted norm boundedness or explicit
    polynomial decay $\|M_{k,l}\| \le C (1 + \|k - l\|)^{-s}$.
  - `JaffardSpace`: the Banach space $\mathcal{J}_s(X; \mathcal{B}(\mathcal{H}))$ modeled on
    `SequenceSpace.WeightedLp ∞ (jaffardPairWeight X s) (jaffardPairWeight_pos X s) (H →L[ℂ] H)`,
    with curried evaluation `A k l : H →L[ℂ] H`, `JaffardSpace.ext`,
    `JaffardSpace.toWeightedLpEquiv`, constructors `JaffardSpace.ofMatrix` and
    `JaffardSpace.ofBound`, norm API (`norm_apply_mul_polyWeight_le`, `norm_apply_le`,
    `norm_apply_le_rpow`, `norm_le_iff`, `norm_eq_sSup`, `norm_eq_ciSup`), and isometric
    conjugate-transpose `InvolutiveStar` / `NormedStarGroup` instances on Hilbert spaces.
* **Boundedness on weighted $\ell^p_m(X; \mathcal{H})$ spaces**:
  - `IsModerateWeight`, `isModerateWeight_def`, `isModerateWeight_iff`,
    `isModerateWeight_const_one`, `IsModerateWeight.forall_pos_of_exists_pos`:
    $\nu_r$-moderateness $m(x + y) \le C m(y) \nu_r(x)$ on $\mathbb{R}^d$.
  - `summable_norm_jaffard_weightedLp_apply`, `summable_jaffard_weightedLp_apply`,
    `jaffardWeightedLpLinearMap`, `exists_norm_jaffardWeightedLpLinearMap_le`,
    `jaffardToWeightedLpCLM`: unconditional convergence and uniform norm bounds on
    $\ell^p_m(X; \mathcal{H})$ for all $\frac{d}{s - r} < p \le \infty$, plus the continuous
    linear operator embedding for $1 \le p \le \infty$.
* **Canonical embedding into $\mathcal{B}(\ell^p(X; \mathcal{H}))$**:
  - `jaffardToLpCLM`, `jaffardToLpCLM_apply_coord`, `summable_norm_jaffard_lp_apply`,
    `summable_jaffard_lp_apply`, `jaffardToLpCLM_lpSingleCLM`, `lpMatrixEntry_jaffardToLpCLM`,
    `jaffardToLpCLM_injective`, `mem_range_jaffardToLpCLM_iff`: specialization to $r = 0$ and
    $m \equiv 1$ on unweighted `lp (fun _ : X ↦ H) p` for $s > d$ and $1 \le p \le \infty$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2501.09603v1`):
- Section 1 (`lines 134–137`): polynomial off-diagonal decay condition (`MemJaffard`,
  `memJaffard_iff_exists_pos_bound`).
- Section 2.1 (`lines 165–173`): Jaffard class $\mathcal{J}_s$ and Jaffard norm (`JaffardSpace`,
  `JaffardSpace.toWeightedLpEquiv`, `JaffardSpace.norm_eq_sSup`, `JaffardSpace.norm_eq_ciSup`).
- Section 2.1 (`lines 176–202`): boundedness on
  $\ell^p_m(X; \mathcal{H})$ (`IsModerateWeight`, `jaffardWeightedLpLinearMap`,
  `exists_norm_jaffardWeightedLpLinearMap_le`, `jaffardToWeightedLpCLM`).
- Section 2.1 (`lines 206–209`): inclusion
  $\mathcal{J}_s(X) \subseteq \bigcap_{1 \le p \le \infty} \mathcal{B}(\ell^p(X; \mathcal{H}))$
  (`jaffardToLpCLM`, `lpMatrixEntry_jaffardToLpCLM`, `jaffardToLpCLM_injective`,
  `mem_range_jaffardToLpCLM_iff`).

## Formalization Notes

In `main.tex` (`line 177`), the printed
weight hypothesis $m(x + y) \le C m(y) \nu_r(y)$ is a typographical error for the $\nu_r$-moderate
weight condition $m(x + y) \le C m(y) \nu_r(x)$ actually used in `line 185` of the authors' proof
($m(k) \le C m(l) (1 + |k - l|)^r$ via $x = k - l$, $y = l$). This module formalizes the repaired
$\nu_r$-moderate hypothesis `IsModerateWeight`; a concrete counterexample refuting the printed
inequality on $\mathbb{Z}$ is given in `Papers/arxiv_2501_09603/JaffardErrata.lean` and documented
in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_09603

open scoped ENNReal BigOperators

/-! ### Section 1: Jaffard pair weight, membership predicate, and Banach space `JaffardSpace` -/

section JaffardClass

/-- The pair weight `u_s(k, l) = ν_s(k - l) = (1 + ‖k - l‖)^s` on `X × X`. -/
noncomputable def jaffardPairWeight {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (kl : X × X) : ℝ :=
  polyWeight s ((kl.1 : EuclideanSpace ℝ (Fin d)) - (kl.2 : EuclideanSpace ℝ (Fin d)))

/-- Unapplied definitional unfolding of `jaffardPairWeight`. -/
theorem jaffardPairWeight_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    jaffardPairWeight X s = fun kl : X × X ↦
      polyWeight s ((kl.1 : EuclideanSpace ℝ (Fin d)) - (kl.2 : EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- Pointwise evaluation of `jaffardPairWeight`. -/
@[simp, grind =]
theorem jaffardPairWeight_apply {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (kl : X × X) :
    jaffardPairWeight X s kl =
      polyWeight s ((kl.1 : EuclideanSpace ℝ (Fin d)) - (kl.2 : EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- Strict positivity of `jaffardPairWeight X s` on `X × X`. -/
theorem jaffardPairWeight_pos {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (kl : X × X) : 0 < jaffardPairWeight X s kl :=
  polyWeight_pos s _

/-- Predicate asserting that an operator-valued matrix `M : X → X → (H →L[ℂ] H)` belongs to the
Jaffard class of order `s`, i.e., `ν_s(k - l) * ‖M k l‖` is bounded above on `X × X`. -/
def MemJaffard {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (s : ℝ) (M : X → X → (H →L[ℂ] H)) : Prop :=
  BddAbove (Set.range fun kl : X × X ↦ jaffardPairWeight X s kl * ‖M kl.1 kl.2‖)

/-- Definitional unfolding of `MemJaffard`. -/
theorem memJaffard_def {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (s : ℝ) (M : X → X → (H →L[ℂ] H)) :
    MemJaffard s M =
      BddAbove (Set.range fun kl : X × X ↦ jaffardPairWeight X s kl * ‖M kl.1 kl.2‖) := by
  rfl

/-- Characterization of `MemJaffard` via `BddAbove` on `X × X`. -/
@[grind =]
theorem memJaffard_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {s : ℝ} {M : X → X → (H →L[ℂ] H)} :
    MemJaffard s M ↔
      BddAbove (Set.range fun kl : X × X ↦ jaffardPairWeight X s kl * ‖M kl.1 kl.2‖) :=
  Iff.rfl

/-- An operator-valued matrix `M` belongs to the Jaffard class of order `s` if and only if there
exists `C > 0` such that `‖M k l‖ ≤ C * (1 + ‖k - l‖)^(-s)` for all `k, l ∈ X`. -/
theorem memJaffard_iff_exists_pos_bound {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] {s : ℝ} {M : X → X → (H →L[ℂ] H)} :
    MemJaffard s M ↔
      ∃ C > 0, ∀ k l : X,
        ‖M k l‖ ≤ C * (1 + ‖(k : EuclideanSpace ℝ (Fin d)) -
          (l : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by
  rw [memJaffard_iff]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun k l ↦ ?_⟩
    have hkl : polyWeight s (k.1 - l.1) * ‖M k l‖ ≤ max B 1 :=
      (hB ⟨(k, l), rfl⟩).trans (le_max_left B 1)
    rw [← inv_polyWeight]
    exact (le_mul_inv_iff₀ (polyWeight_pos s _)).mpr (by simpa only [mul_comm] using hkl)
  · rintro ⟨C, _, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨⟨k, l⟩, rfl⟩
    dsimp only
    rw [jaffardPairWeight_apply, mul_comm]
    have hkl := hC k l
    rw [← inv_polyWeight] at hkl
    exact (le_mul_inv_iff₀ (polyWeight_pos s _)).mp hkl

/-- The Jaffard class `J_s(X; B(H))` of `H →L[ℂ] H`-valued matrices on `X ⊆ ℝ^d` with polynomial
off-diagonal decay of order `s`, realized as the weighted `ℓ^∞` Banach space
`WeightedLp ∞ (jaffardPairWeight X s) (jaffardPairWeight_pos X s) (H →L[ℂ] H)`. -/
structure JaffardSpace {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℂ H] (s : ℝ) : Type _ where
  /-- Underlying weighted `ℓ^∞` family on `X × X`. -/
  toWeightedLp :
    SequenceSpace.WeightedLp ∞ (jaffardPairWeight X s) (jaffardPairWeight_pos X s) (H →L[ℂ] H)

namespace JaffardSpace

section NormedSpace

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H] {s : ℝ}

/-- Curried `(k, l)` operator-matrix entry of `A : JaffardSpace X H s`. -/
noncomputable def entry (A : JaffardSpace X H s) (k l : X) : H →L[ℂ] H :=
  A.toWeightedLp (k, l)

/-- Coercion of `A : JaffardSpace X H s` to a curried operator-valued matrix `X → X → (H →L[ℂ] H)`.
-/
noncomputable instance instCoeFun :
    CoeFun (JaffardSpace X H s) (fun _ ↦ X → X → (H →L[ℂ] H)) where
  coe := entry

/-- Evaluating `A.toWeightedLp` on `(k, l)` agrees with curried matrix application `A k l`. -/
@[simp, grind =]
theorem toWeightedLp_apply (A : JaffardSpace X H s) (k l : X) :
    A.toWeightedLp (k, l) = A k l := by
  rfl

/-- Evaluating `JaffardSpace.mk f` at `(k, l)` returns `f (k, l)`. -/
@[simp, grind =]
theorem mk_apply
    (f : SequenceSpace.WeightedLp ∞ (jaffardPairWeight X s) (jaffardPairWeight_pos X s) (H →L[ℂ] H))
    (k l : X) : (⟨f⟩ : JaffardSpace X H s) k l = f (k, l) := by
  rfl

/-- Two elements of `JaffardSpace X H s` are equal if and only if all `(k, l)` entries coincide. -/
@[ext]
theorem ext {A B : JaffardSpace X H s} (h : ∀ k l : X, A k l = B k l) : A = B := by
  cases A with | mk a =>
  cases B with | mk b =>
  exact congrArg mk (SequenceSpace.WeightedLp.ext fun ⟨k, l⟩ ↦ h k l)

/-- Normed additive commutative group structure on `JaffardSpace X H s` inherited from
`SequenceSpace.WeightedLp ∞`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (JaffardSpace X H s) where
  zero := ⟨0⟩
  add A B := ⟨A.toWeightedLp + B.toWeightedLp⟩
  neg A := ⟨-A.toWeightedLp⟩
  sub A B := ⟨A.toWeightedLp - B.toWeightedLp⟩
  nsmul n A := ⟨n • A.toWeightedLp⟩
  zsmul n A := ⟨n • A.toWeightedLp⟩
  norm A := ‖A.toWeightedLp‖
  dist A B := dist A.toWeightedLp B.toWeightedLp
  edist A B := edist A.toWeightedLp B.toWeightedLp
  add_assoc A B C := congrArg mk (add_assoc A.toWeightedLp B.toWeightedLp C.toWeightedLp)
  zero_add A := congrArg mk (zero_add A.toWeightedLp)
  add_zero A := congrArg mk (add_zero A.toWeightedLp)
  nsmul_zero A := congrArg mk (zero_nsmul A.toWeightedLp)
  nsmul_succ n A := congrArg mk (succ_nsmul A.toWeightedLp n)
  zsmul_zero' A := congrArg mk (zero_zsmul A.toWeightedLp)
  zsmul_succ' n A := congrArg mk (SubNegMonoid.zsmul_succ' n A.toWeightedLp)
  zsmul_neg' n A := congrArg mk (SubNegMonoid.zsmul_neg' n A.toWeightedLp)
  neg_add_cancel A := congrArg mk (neg_add_cancel A.toWeightedLp)
  add_comm A B := congrArg mk (add_comm A.toWeightedLp B.toWeightedLp)
  sub_eq_add_neg A B := congrArg mk (sub_eq_add_neg A.toWeightedLp B.toWeightedLp)
  dist_self A := dist_self A.toWeightedLp
  dist_comm A B := dist_comm A.toWeightedLp B.toWeightedLp
  dist_triangle A B C := dist_triangle A.toWeightedLp B.toWeightedLp C.toWeightedLp
  edist_dist A B := edist_dist A.toWeightedLp B.toWeightedLp
  eq_of_dist_eq_zero h := congrArg mk (eq_of_dist_eq_zero h)
  dist_eq A B := dist_eq_norm_neg_add A.toWeightedLp B.toWeightedLp

/-- Complex normed space structure on `JaffardSpace X H s` inherited from
`SequenceSpace.WeightedLp ∞`. -/
noncomputable instance instNormedSpace : NormedSpace ℂ (JaffardSpace X H s) where
  smul c A := ⟨c • A.toWeightedLp⟩
  one_smul A := congrArg mk (one_smul ℂ A.toWeightedLp)
  mul_smul a b A := congrArg mk (mul_smul a b A.toWeightedLp)
  smul_zero a := congrArg mk (smul_zero a)
  smul_add a A B := congrArg mk (smul_add a A.toWeightedLp B.toWeightedLp)
  add_smul a b A := congrArg mk (add_smul a b A.toWeightedLp)
  zero_smul A := congrArg mk (zero_smul ℂ A.toWeightedLp)
  norm_smul_le a A := norm_smul_le a A.toWeightedLp

/-- Canonical linear isometric equivalence identifying `JaffardSpace X H s` with
`SequenceSpace.WeightedLp ∞ (jaffardPairWeight X s) (jaffardPairWeight_pos X s) (H →L[ℂ] H)`. -/
noncomputable def toWeightedLpEquiv :
    JaffardSpace X H s ≃ₗᵢ[ℂ]
      SequenceSpace.WeightedLp ∞ (jaffardPairWeight X s) (jaffardPairWeight_pos X s)
        (H →L[ℂ] H) where
  toFun := toWeightedLp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Applying `toWeightedLpEquiv` extracts `A.toWeightedLp`. -/
@[simp]
theorem toWeightedLpEquiv_apply (A : JaffardSpace X H s) :
    toWeightedLpEquiv A = A.toWeightedLp := by
  rfl

/-- Applying `toWeightedLpEquiv.symm` wraps a weighted `ℓ^∞` family into `JaffardSpace X H s`. -/
@[simp]
theorem toWeightedLpEquiv_symm_apply
    (f : SequenceSpace.WeightedLp ∞ (jaffardPairWeight X s)
      (jaffardPairWeight_pos X s) (H →L[ℂ] H)) :
    (toWeightedLpEquiv (X := X) (H := H) (s := s)).symm f = ⟨f⟩ := by
  rfl

/-- `JaffardSpace X H s` is a Banach space whenever `H` is complete. -/
instance instCompleteSpace [CompleteSpace H] : CompleteSpace (JaffardSpace X H s) :=
  (toWeightedLpEquiv (X := X) (H := H) (s := s)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- Entrywise evaluation of `0 : JaffardSpace X H s`. -/
@[simp, grind =]
theorem zero_apply (k l : X) : (0 : JaffardSpace X H s) k l = 0 := by rfl

/-- Entrywise evaluation of `A + B` in `JaffardSpace X H s`. -/
@[simp, grind =]
theorem add_apply (A B : JaffardSpace X H s) (k l : X) : (A + B) k l = A k l + B k l := by rfl

/-- Entrywise evaluation of `-A` in `JaffardSpace X H s`. -/
@[simp, grind =]
theorem neg_apply (A : JaffardSpace X H s) (k l : X) : (-A) k l = -A k l := by rfl

/-- Entrywise evaluation of `A - B` in `JaffardSpace X H s`. -/
@[simp, grind =]
theorem sub_apply (A B : JaffardSpace X H s) (k l : X) : (A - B) k l = A k l - B k l := by rfl

/-- Entrywise evaluation of `c • A` in `JaffardSpace X H s`. -/
@[simp, grind =]
theorem smul_apply (c : ℂ) (A : JaffardSpace X H s) (k l : X) :
    (c • A) k l = c • A k l := by rfl

/-- Construct an element of `JaffardSpace X H s` from a matrix `M` satisfying `MemJaffard s M`. -/
noncomputable def ofMatrix (M : X → X → (H →L[ℂ] H)) (hM : MemJaffard s M) :
    JaffardSpace X H s :=
  ⟨SequenceSpace.WeightedLp.ofBddAbove (fun kl : X × X ↦ M kl.1 kl.2) hM⟩

/-- Entrywise evaluation of `JaffardSpace.ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_apply (M : X → X → (H →L[ℂ] H)) (hM : MemJaffard s M) (k l : X) :
    ofMatrix M hM k l = M k l := by rfl

/-- Construct an element of `JaffardSpace X H s` from a uniform weighted entry bound
`∀ k l, ‖M k l‖ * polyWeight s (k - l) ≤ C`. -/
noncomputable def ofBound (M : X → X → (H →L[ℂ] H)) {C : ℝ}
    (hC : ∀ k l : X,
      ‖M k l‖ * polyWeight s ((k : EuclideanSpace ℝ (Fin d)) -
        (l : EuclideanSpace ℝ (Fin d))) ≤ C) :
    JaffardSpace X H s :=
  ⟨SequenceSpace.WeightedLp.ofForallMulLe (fun kl : X × X ↦ M kl.1 kl.2) fun ⟨k, l⟩ ↦ by
    simpa only [jaffardPairWeight_apply, mul_comm] using hC k l⟩

/-- Entrywise evaluation of `JaffardSpace.ofBound`. -/
@[simp, grind =]
theorem ofBound_apply (M : X → X → (H →L[ℂ] H)) {C : ℝ}
    (hC : ∀ k l : X,
      ‖M k l‖ * polyWeight s ((k : EuclideanSpace ℝ (Fin d)) -
        (l : EuclideanSpace ℝ (Fin d))) ≤ C)
    (k l : X) : ofBound M hC k l = M k l := by rfl

/-- Every element `A : JaffardSpace X H s` satisfies `MemJaffard s (fun k l ↦ A k l)`. -/
theorem memJaffard (A : JaffardSpace X H s) : MemJaffard s (fun k l ↦ A k l) :=
  SequenceSpace.WeightedLp.bddAbove_range_mul_norm A.toWeightedLp

/-- Pointwise Jaffard norm bound `‖A k l‖ * ν_s(k - l) ≤ ‖A‖`. -/
theorem norm_apply_mul_polyWeight_le (A : JaffardSpace X H s) (k l : X) :
    ‖A k l‖ * polyWeight s ((k : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))) ≤
      ‖A‖ := by
  have h :=
    SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero A.toWeightedLp (k, l)
  rwa [jaffardPairWeight_apply, toWeightedLp_apply, mul_comm] at h

/-- Pointwise off-diagonal decay bound `‖A k l‖ ≤ ‖A‖ * (ν_s(k - l))⁻¹`. -/
theorem norm_apply_le (A : JaffardSpace X H s) (k l : X) :
    ‖A k l‖ ≤
      ‖A‖ * (polyWeight s ((k : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))))⁻¹ :=
  (le_mul_inv_iff₀ (polyWeight_pos s _)).mpr (norm_apply_mul_polyWeight_le A k l)

/-- Pointwise off-diagonal decay bound `‖A k l‖ ≤ ‖A‖ * (1 + ‖k - l‖)^(-s)`. -/
theorem norm_apply_le_rpow (A : JaffardSpace X H s) (k l : X) :
    ‖A k l‖ ≤
      ‖A‖ * (1 + ‖(k : EuclideanSpace ℝ (Fin d)) - (l : EuclideanSpace ℝ (Fin d))‖) ^ (-s) := by
  simpa only [inv_polyWeight] using norm_apply_le A k l

/-- For `0 ≤ C`, `‖A‖ ≤ C` if and only if `‖A k l‖ * ν_s(k - l) ≤ C` for all `k, l ∈ X`. -/
theorem norm_le_iff {A : JaffardSpace X H s} {C : ℝ} (hC : 0 ≤ C) :
    ‖A‖ ≤ C ↔ ∀ k l : X,
      ‖A k l‖ * polyWeight s ((k : EuclideanSpace ℝ (Fin d)) -
        (l : EuclideanSpace ℝ (Fin d))) ≤ C := by
  refine ⟨fun h k l ↦ (norm_apply_mul_polyWeight_le A k l).trans h, fun h ↦ ?_⟩
  refine SequenceSpace.WeightedLp.norm_le_of_forall_mul_le A.toWeightedLp hC fun ⟨k, l⟩ ↦ ?_
  rw [jaffardPairWeight_apply, toWeightedLp_apply, mul_comm]
  exact h k l

/-- Indexed supremum formula `‖A‖ = ⨆ kl : X × X, ‖A kl.1 kl.2‖ * ν_s(kl.1 - kl.2)`. -/
theorem norm_eq_ciSup (A : JaffardSpace X H s) :
    ‖A‖ = ⨆ kl : X × X,
      ‖A kl.1 kl.2‖ * polyWeight s ((kl.1 : EuclideanSpace ℝ (Fin d)) -
        (kl.2 : EuclideanSpace ℝ (Fin d))) := by
  change ‖A.toWeightedLp‖ = _
  rw [SequenceSpace.WeightedLp.norm_eq_ciSup_mul]
  refine iSup_congr fun ⟨k, l⟩ ↦ ?_
  rw [jaffardPairWeight_apply, mul_comm, toWeightedLp_apply]

/-- Set supremum formula `‖A‖ = sSup { ‖A k l‖ * ν_s(k - l) | k, l ∈ X }`. -/
theorem norm_eq_sSup (A : JaffardSpace X H s) :
    ‖A‖ = sSup {r : ℝ | ∃ k l : X,
      r = ‖A k l‖ * polyWeight s ((k : EuclideanSpace ℝ (Fin d)) -
        (l : EuclideanSpace ℝ (Fin d)))} := by
  rw [norm_eq_ciSup, iSup]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨k, l, h⟩ ↦ ⟨k, l, h.symm⟩, fun ⟨k, l, h⟩ ↦ ⟨k, l, h.symm⟩⟩

end NormedSpace

section Involution

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℝ}

/-- Conjugate-transpose involution `A^*` on `JaffardSpace X H s`, defined entrywise by
`(star A) k l = (A l k)†`. -/
noncomputable instance instInvolutiveStar : InvolutiveStar (JaffardSpace X H s) where
  star A := ofBound (fun k l ↦ ContinuousLinearMap.adjoint (A l k)) (C := ‖A‖) fun k l ↦ by
    rw [ContinuousLinearMap.adjoint.norm_map, polyWeight_sub_comm]
    exact norm_apply_mul_polyWeight_le A l k
  star_involutive A := by
    refine ext fun k l ↦ ?_
    simp only [ofBound_apply, ContinuousLinearMap.adjoint_adjoint]

/-- Entrywise formula `(star A) k l = ContinuousLinearMap.adjoint (A l k)`. -/
@[simp, grind =]
theorem star_apply (A : JaffardSpace X H s) (k l : X) :
    (star A) k l = ContinuousLinearMap.adjoint (A l k) := by
  rfl

/-- Compatibility of `star` on `JaffardSpace X H s` with `matrixStar`. -/
theorem coe_star_eq_matrixStar (A : JaffardSpace X H s) :
    (fun k l ↦ (star A) k l) = matrixStar (fun k l ↦ A k l) := by
  funext k l
  rw [star_apply, matrixStar_apply]

/-- Additive compatibility of conjugate-transpose involution on `JaffardSpace X H s`. -/
noncomputable instance instStarAddMonoid : StarAddMonoid (JaffardSpace X H s) where
  star_add A B := by ext k l; simp [map_add]

/-- Conjugate-linear compatibility `star (c • A) = star c • star A` on `JaffardSpace X H s`. -/
noncomputable instance instStarModule : StarModule ℂ (JaffardSpace X H s) where
  star_smul c A := by ext k l; simp [map_smulₛₗ]

/-- Isometric involution `‖star A‖ = ‖A‖` on `JaffardSpace X H s`. -/
noncomputable instance instNormedStarGroup : NormedStarGroup (JaffardSpace X H s) where
  norm_star_le A := by
    rw [norm_le_iff (norm_nonneg A)]
    intro k l
    rw [star_apply, ContinuousLinearMap.adjoint.norm_map, polyWeight_sub_comm]
    exact norm_apply_mul_polyWeight_le A l k

end Involution

end JaffardSpace

end JaffardClass

/-! ### Section 2: Moderate weights and boundedness on weighted `ℓ^p_m(X; H)` -/

section WeightedBoundedness

/-- A weight `m : ℝ^d → ℝ` is `ν_r`-moderate if there exists `C > 0` such that
`m(x + y) ≤ C * m(y) * ν_r(x)` for all `x, y ∈ ℝ^d`. -/
def IsModerateWeight {d : ℕ} (r : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin d), m (x + y) ≤ C * m y * polyWeight r x

/-- Definitional unfolding of `IsModerateWeight`. -/
theorem isModerateWeight_def {d : ℕ} (r : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsModerateWeight r m =
      (∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin d), m (x + y) ≤ C * m y * polyWeight r x) := by
  rfl

/-- Characterization of `IsModerateWeight`. -/
@[simp, grind =]
theorem isModerateWeight_iff {d : ℕ} {r : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsModerateWeight r m ↔
      ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin d), m (x + y) ≤ C * m y * polyWeight r x :=
  Iff.rfl

/-- For `r ≥ 0`, the constant unit weight `x ↦ 1` on `ℝ^d` is `ν_r`-moderate. -/
theorem isModerateWeight_const_one {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsModerateWeight r (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  ⟨1, zero_lt_one, fun x _ ↦ by simpa using one_le_polyWeight hr x⟩

/-- Any `ν_r`-moderate weight `m : ℝ^d → ℝ` positive at one point is positive everywhere. -/
theorem IsModerateWeight.forall_pos_of_exists_pos {d : ℕ} {r : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsModerateWeight r m)
    (hex : ∃ x₀ : EuclideanSpace ℝ (Fin d), 0 < m x₀) (x : EuclideanSpace ℝ (Fin d)) :
    0 < m x := by
  obtain ⟨C, hC_pos, hC⟩ := hm
  obtain ⟨x₀, hx₀⟩ := hex
  have hle : m x₀ ≤ (C * polyWeight r (x₀ - x)) * m x := by
    calc
      m x₀ = m ((x₀ - x) + x) := by rw [sub_add_cancel]
      _ ≤ C * m x * polyWeight r (x₀ - x) := hC (x₀ - x) x
      _ = (C * polyWeight r (x₀ - x)) * m x := by ring
  exact pos_of_mul_pos_right (hx₀.trans_le hle) (mul_pos hC_pos (polyWeight_pos r _)).le

private lemma one_add_norm_rpow_neg_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : 0 ≤ t) : (1 + ‖x‖) ^ (-t) ≤ 1 := by
  rw [Real.rpow_neg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [norm_nonneg x]) ht)

/-- Pointwise weighted kernel bound from `ν_r`-moderateness and Jaffard decay. -/
private lemma mul_norm_jaffard_apply_le {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {r s : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_pos : ∀ x, 0 < m x) {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ x y : EuclideanSpace ℝ (Fin d), m (x + y) ≤ C * m y * polyWeight r x)
    (A : JaffardSpace X H s) (g : X → H) (k l : X) :
    m k.1 * ‖A k l (g l)‖ ≤
      C * ‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖) := by
  have hml : 0 < m l.1 := hm_pos l.1
  have hbase : 0 < 1 + ‖k.1 - l.1‖ := by positivity
  have hmk : m k.1 ≤ C * m l.1 * (1 + ‖k.1 - l.1‖) ^ r := by
    simpa only [sub_add_cancel, polyWeight_def] using hC (k.1 - l.1) l.1
  have hAkl : ‖A k l (g l)‖ ≤ ‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-s) * ‖g l‖ :=
    ((A k l).le_opNorm (g l)).trans
      (mul_le_mul_of_nonneg_right (JaffardSpace.norm_apply_le_rpow A k l) (norm_nonneg _))
  calc
    m k.1 * ‖A k l (g l)‖
      ≤ (C * m l.1 * (1 + ‖k.1 - l.1‖) ^ r) * (‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-s) * ‖g l‖) :=
        mul_le_mul hmk hAkl (norm_nonneg _) (by positivity)
    _ = C * ‖A‖ * ((1 + ‖k.1 - l.1‖) ^ r * (1 + ‖k.1 - l.1‖) ^ (-s)) * (m l.1 * ‖g l‖) := by ring
    _ = C * ‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖) := by
        rw [← Real.rpow_add hbase]
        ring_nf

/-- Fubini/Tonelli domination lemma on nonnegative series via finite partial sums. -/
private lemma summable_and_tsum_le_of_le_tsum {α β : Type*} {F : α → ℝ} {G : α → β → ℝ}
    {B : β → ℝ} (hF_nn : ∀ a, 0 ≤ F a) (hG_sum : ∀ a, Summable fun b ↦ G a b)
    (hFG : ∀ a, F a ≤ ∑' b, G a b) (hB_sum : Summable B)
    (hGB : ∀ (S : Finset α) (b : β), (∑ a ∈ S, G a b) ≤ B b) :
    Summable F ∧ (∑' a, F a) ≤ ∑' b, B b := by
  have hS : ∀ S : Finset α, (∑ a ∈ S, F a) ≤ ∑' b, B b := fun S ↦ by
    calc
      (∑ a ∈ S, F a)
        ≤ ∑ a ∈ S, ∑' b, G a b := Finset.sum_le_sum fun a _ ↦ hFG a
      _ = ∑' b, ∑ a ∈ S, G a b := (Summable.tsum_finsetSum fun a _ ↦ hG_sum a).symm
      _ ≤ ∑' b, B b := (summable_sum fun a _ ↦ hG_sum a).tsum_le_tsum (hGB S) hB_sum
  have hF_sum : Summable F := summable_of_sum_le hF_nn hS
  exact ⟨hF_sum, hF_sum.tsum_le_of_sum_le hS⟩

/-- Subadditivity of `p.toReal`-th powers of nonnegative infinite sums when `0 < p ≤ 1`. -/
private lemma rpow_tsum_le_tsum_rpow_of_le_one {ι : Type*} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1)
    {f : ι → ℝ} (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : Summable fun i ↦ f i ^ p.toReal) :
    Summable f ∧ (∑' i, f i) ^ p.toReal ≤ ∑' i, f i ^ p.toReal := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos hp0 (lt_of_le_of_lt hp1 ENNReal.one_lt_top).ne
  have hmem_p : Memℓp f p := (memℓp_gen_iff hp_pos).mpr <|
    hf_sum.congr fun i ↦ by rw [Real.norm_of_nonneg (hf_nn i)]
  have hmem_1 : Memℓp f 1 := hmem_p.of_exponent_ge hp1
  let u : lp (fun _ : ι ↦ ℝ) p := ⟨f, hmem_p⟩
  let v : lp (fun _ : ι ↦ ℝ) 1 := ⟨f, hmem_1⟩
  have hhas : HasSum f ‖v‖ :=
    (lp.hasSum_norm_one v).congr_fun fun i ↦ (Real.norm_of_nonneg (hf_nn i)).symm
  have hv_le_u : ‖v‖ ≤ ‖u‖ := lp.norm_le_norm_of_exponent_le hp0 hp1 fun _ ↦ rfl
  have hu_eq : ‖u‖ = (∑' i, f i ^ p.toReal) ^ (1 / p.toReal) := by
    rw [lp.norm_eq_tsum_rpow hp_pos u]
    congr 1
    exact tsum_congr fun i ↦ by rw [show u i = f i from rfl, Real.norm_of_nonneg (hf_nn i)]
  refine ⟨hhas.summable, ?_⟩
  calc
    (∑' i, f i) ^ p.toReal = ‖v‖ ^ p.toReal := by rw [hhas.tsum_eq]
    _ ≤ ‖u‖ ^ p.toReal := Real.rpow_le_rpow (norm_nonneg v) hv_le_u hp_pos.le
    _ = ((∑' i, f i ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by rw [hu_eq]
    _ = ∑' i, f i ^ p.toReal := by
        rw [← Real.rpow_mul (tsum_nonneg fun i ↦ Real.rpow_nonneg (hf_nn i) _),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Schur-type Hölder row bound for `1 < p₀`: splits `(1 + ‖k - l‖)^(-δ)` via conjugate exponents
`(q, p₀)` to obtain row summability and `p₀`-th power domination. -/
private lemma holder_row_bound {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) {δ : ℝ} (hδ : (d : ℝ) < δ) {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ x : EuclideanSpace ℝ (Fin d),
      (∑' l : X, (1 + ‖x - (l : EuclideanSpace ℝ (Fin d))‖) ^ (-δ)) ≤ C₀)
    {p₀ : ℝ} (hp₀ : 1 < p₀) {a : X → ℝ} (ha_nn : ∀ l, 0 ≤ a l)
    (ha_sum : Summable fun l : X ↦ a l ^ p₀) (k : X) :
    Summable (fun l : X ↦ (1 + ‖k.1 - l.1‖) ^ (-δ) * a l) ∧
      (∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-δ) * a l) ^ p₀ ≤
        C₀ ^ (p₀ - 1) * ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-δ) * a l ^ p₀ := by
  have hp_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hδ_pos : 0 < δ := lt_of_le_of_lt (Nat.cast_nonneg d) hδ
  let q : ℝ := p₀ / (p₀ - 1)
  have hqp : q.HolderConjugate p₀ :=
    ((Real.holderConjugate_iff_eq_conjExponent hp₀).mpr rfl).symm
  have hq_pos : 0 < q := hqp.pos
  let w : X → ℝ := fun l ↦ (1 + ‖k.1 - l.1‖) ^ (-δ)
  have hw_pos : ∀ l, 0 < w l := fun l ↦ Real.rpow_pos_of_pos (by positivity) _
  let u : X → ℝ := fun l ↦ (w l) ^ (1 / q)
  let v : X → ℝ := fun l ↦ (w l) ^ (1 / p₀) * a l
  have hu_eq : (fun l : X ↦ u l ^ q) = w := by
    ext l; dsimp [u]
    rw [← Real.rpow_mul (hw_pos l).le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hv_eq : (fun l : X ↦ v l ^ p₀) = fun l : X ↦ w l * a l ^ p₀ := by
    ext l; dsimp [v]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw_pos l).le _) (ha_nn l),
      ← Real.rpow_mul (hw_pos l).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hu_sum : Summable fun l : X ↦ u l ^ q := by
    rw [hu_eq]; exact hX.summable_one_add_norm_sub_rpow hδ k.1
  have hv_sum : Summable fun l : X ↦ v l ^ p₀ := by
    rw [hv_eq]
    refine Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (hw_pos l).le (Real.rpow_nonneg (ha_nn l) _))
      (fun l ↦ mul_le_of_le_one_left (Real.rpow_nonneg (ha_nn l) _)
        (one_add_norm_rpow_neg_le_one (k.1 - l.1) hδ_pos.le)) ha_sum
  have huv_eq : (fun l : X ↦ w l * a l) = fun l : X ↦ u l * v l := by
    ext l; dsimp [u, v]
    rw [← mul_assoc, ← Real.rpow_add (hw_pos l),
      (show 1 / q + 1 / p₀ = 1 by simpa [one_div] using hqp.inv_add_inv_eq_one), Real.rpow_one]
  obtain ⟨huv_sum, huv_le⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hqp
    (fun l ↦ Real.rpow_nonneg (hw_pos l).le _)
    (fun l ↦ mul_nonneg (Real.rpow_nonneg (hw_pos l).le _) (ha_nn l)) hu_sum hv_sum
  rw [← huv_eq] at huv_sum huv_le
  refine ⟨huv_sum, ?_⟩
  have hu_le : (∑' l : X, u l ^ q) ^ (1 / q) ≤ C₀ ^ (1 / q) := by
    rw [hu_eq]
    exact Real.rpow_le_rpow (tsum_nonneg fun l ↦ (hw_pos l).le) (hC₀ k.1) (by positivity)
  have htsum_v_nn : 0 ≤ ∑' l : X, v l ^ p₀ :=
    tsum_nonneg fun l ↦ Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (hw_pos l).le _) (ha_nn l)) _
  have hle1 : (∑' l : X, w l * a l) ≤ C₀ ^ (1 / q) * (∑' l : X, v l ^ p₀) ^ (1 / p₀) :=
    huv_le.trans (mul_le_mul_of_nonneg_right hu_le (Real.rpow_nonneg htsum_v_nn _))
  have hq_exp : 1 / q * p₀ = p₀ - 1 := by
    dsimp [q]
    have hp1_ne : p₀ - 1 ≠ 0 := sub_ne_zero.mpr hp₀.ne'
    field_simp [hp_pos.ne', hp1_ne]
  calc
    (∑' l : X, w l * a l) ^ p₀
      ≤ (C₀ ^ (1 / q) * (∑' l : X, v l ^ p₀) ^ (1 / p₀)) ^ p₀ :=
        Real.rpow_le_rpow (tsum_nonneg fun l ↦ mul_nonneg (hw_pos l).le (ha_nn l)) hle1 hp_pos.le
    _ = (C₀ ^ (1 / q)) ^ p₀ * (((∑' l : X, v l ^ p₀) ^ (1 / p₀)) ^ p₀) :=
        Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _) (Real.rpow_nonneg htsum_v_nn _)
    _ = C₀ ^ (p₀ - 1) * ∑' l : X, w l * a l ^ p₀ := by
        rw [← Real.rpow_mul hC₀_pos.le, hq_exp, ← Real.rpow_mul htsum_v_nn,
          one_div_mul_cancel hp_pos.ne', Real.rpow_one, hv_eq]

section PropBoundedOnWeightedLp

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Unconditional summability of `l ↦ ‖A k l (g l)‖` for `A : JaffardSpace X H s` and
`g : SequenceSpace.WeightedLp p (fun k ↦ m k.1) (fun k ↦ hm_pos k.1) H` across the full exponent
range `d / (s - r) < p ≤ ∞`. -/
theorem summable_norm_jaffard_weightedLp_apply (hX : IsRelativelySeparated X)
    {r s : ℝ} (hs : (d : ℝ) + r < s)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    {p : ℝ≥0∞} (hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p)
    (A : JaffardSpace X H s)
    (g : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H) (k : X) :
    Summable fun l : X ↦ ‖A k l (g l)‖ := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := hm_mod
  have hδ_gt : (d : ℝ) < s - r := by linarith
  have hδ_pos : 0 < s - r := lt_of_le_of_lt (Nat.cast_nonneg d) hδ_gt
  have hp0 : p ≠ 0 := (lt_of_le_of_lt zero_le hp).ne'
  have hmk_pos : 0 < m k.1 := hm_pos k.1
  have hgnn : 0 ≤ ‖g‖ := SequenceSpace.WeightedLp.norm_nonneg' g
  have hpt : ∀ l : X, ‖A k l (g l)‖ ≤
      ((m k.1)⁻¹ * Cm * ‖A‖) * ((1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖)) := fun l ↦ by
    have h := (le_inv_mul_iff₀ hmk_pos).mpr
      (mul_norm_jaffard_apply_le hm_pos hCm_pos hCm A (⇑g) k l)
    exact h.trans_eq (by ring)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      ((hX.summable_one_add_norm_sub_rpow hδ_gt k.1).mul_left ((m k.1)⁻¹ * Cm * ‖A‖ * ‖g‖))
    have hgl := SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero g l
    calc
      ‖A k l (g l)‖
        ≤ ((m k.1)⁻¹ * Cm * ‖A‖) * ((1 + ‖k.1 - l.1‖) ^ (-(s - r)) * ‖g‖) :=
          (hpt l).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgl (by positivity)) (by positivity))
      _ = ((m k.1)⁻¹ * Cm * ‖A‖ * ‖g‖) * (1 + ‖k.1 - l.1‖) ^ (-(s - r)) := by ring
  · rcases le_or_gt p 1 with hp1 | hp1
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hsum_rpow : Summable fun l : X ↦ ‖A k l (g l)‖ ^ p.toReal := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_)
          ((SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g).mul_left
            (((m k.1)⁻¹ * Cm * ‖A‖) ^ p.toReal))
        have hml : 0 ≤ m l.1 * ‖g l‖ := mul_nonneg (hm_pos l.1).le (norm_nonneg _)
        have hle : ‖A k l (g l)‖ ≤ ((m k.1)⁻¹ * Cm * ‖A‖) * (m l.1 * ‖g l‖) :=
          (hpt l).trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left hml (one_add_norm_rpow_neg_le_one _ hδ_pos.le)) (by positivity))
        exact (Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le).trans_eq
          (Real.mul_rpow (by positivity) hml)
      exact (rpow_tsum_le_tsum_rpow_of_le_one hp0 hp1 (fun _ ↦ norm_nonneg _) hsum_rpow).1
    · have hp_gt1 : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
      have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := hX.exists_tsum_one_add_norm_sub_rpow_le hδ_gt
      have hrow := (holder_row_bound hX hδ_gt hC₀_pos hC₀ hp_gt1
        (fun l ↦ mul_nonneg (hm_pos l.1).le (norm_nonneg (g l)))
        (SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g) k).1
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
        (hrow.mul_left ((m k.1)⁻¹ * Cm * ‖A‖))

variable [CompleteSpace H] in
/-- Unconditional summability of `l ↦ A k l (g l)` in a Banach space `H` across the full exponent
range `d / (s - r) < p ≤ ∞`. -/
theorem summable_jaffard_weightedLp_apply (hX : IsRelativelySeparated X)
    {r s : ℝ} (hs : (d : ℝ) + r < s)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    {p : ℝ≥0∞} (hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p)
    (A : JaffardSpace X H s)
    (g : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H) (k : X) :
    Summable fun l : X ↦ A k l (g l) :=
  (summable_norm_jaffard_weightedLp_apply hX hs hm_pos hm_mod hp A g k).of_norm

/-- Combined `Memℓp` membership and uniform norm bound for `k ↦ ∑' l, A k l (g l)` across all
`d / (s - r) < p ≤ ∞`. -/
private lemma exists_memℓp_and_norm_tsum_le (hX : IsRelativelySeparated X)
    {r s : ℝ} (hs : (d : ℝ) + r < s)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    {p : ℝ≥0∞} (hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p) :
    ∃ K > 0, ∀ (A : JaffardSpace X H s)
      (g : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H),
      ∃ hmem : Memℓp (fun k : X ↦ m k.1 * ‖∑' l : X, A k l (g l)‖) p,
        ‖SequenceSpace.WeightedLp.ofMemℓp (hw := fun k : X ↦ hm_pos k.1)
          (fun k : X ↦ ∑' l : X, A k l (g l)) hmem‖ ≤ K * ‖A‖ * ‖g‖ := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := hm_mod
  have hδ_gt : (d : ℝ) < s - r := by linarith
  have hδ_pos : 0 < s - r := lt_of_le_of_lt (Nat.cast_nonneg d) hδ_gt
  have hp0 : p ≠ 0 := (lt_of_le_of_lt zero_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := hX.exists_tsum_one_add_norm_sub_rpow_le hδ_gt
    refine ⟨Cm * C₀, mul_pos hCm_pos hC₀_pos, fun A g ↦ ?_⟩
    have hgnn : 0 ≤ ‖g‖ := SequenceSpace.WeightedLp.norm_nonneg' g
    have hbound : ∀ k : X, m k.1 * ‖∑' l : X, A k l (g l)‖ ≤ (Cm * C₀) * ‖A‖ * ‖g‖ := fun k ↦ by
      have hmk_pos : 0 < m k.1 := hm_pos k.1
      have hsum_norm := summable_norm_jaffard_weightedLp_apply hX hs hm_pos ⟨Cm, hCm_pos, hCm⟩
        hp A g k
      calc
        m k.1 * ‖∑' l : X, A k l (g l)‖
          ≤ m k.1 * ∑' l : X, ‖A k l (g l)‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) hmk_pos.le
        _ = ∑' l : X, m k.1 * ‖A k l (g l)‖ := tsum_mul_left.symm
        _ ≤ ∑' l : X, (Cm * ‖A‖ * ‖g‖) * (1 + ‖k.1 - l.1‖) ^ (-(s - r)) := by
            refine (hsum_norm.mul_left (m k.1)).tsum_le_tsum (fun l ↦ ?_)
              ((hX.summable_one_add_norm_sub_rpow hδ_gt k.1).mul_left _)
            have hgl := SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero g l
            exact (mul_norm_jaffard_apply_le hm_pos hCm_pos hCm A (⇑g) k l).trans
              ((mul_le_mul_of_nonneg_left hgl (by positivity)).trans_eq (by ring))
        _ = (Cm * ‖A‖ * ‖g‖) * ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) := tsum_mul_left
        _ ≤ (Cm * C₀) * ‖A‖ * ‖g‖ :=
            (mul_le_mul_of_nonneg_left (hC₀ k.1) (by positivity)).trans_eq (by ring)
    have hmem : Memℓp (fun k : X ↦ m k.1 * ‖∑' l : X, A k l (g l)‖) ∞ :=
      memℓp_infty ⟨(Cm * C₀) * ‖A‖ * ‖g‖, by
        rintro _ ⟨k, rfl⟩
        dsimp only
        rw [Real.norm_of_nonneg (mul_nonneg (hm_pos k.1).le (norm_nonneg _))]
        exact hbound k⟩
    exact ⟨hmem, SequenceSpace.WeightedLp.norm_le_of_forall_mul_le _ (by positivity) hbound⟩
  · rcases le_or_gt p 1 with hp1 | hp1
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hpδ_gt : (d : ℝ) < p.toReal * (s - r) := by
        have hlt : ENNReal.ofReal ((d : ℝ) / (s - r)) < ENNReal.ofReal p.toReal := by
          rwa [ENNReal.ofReal_toReal hp_top]
        exact (div_lt_iff₀ hδ_pos).mp ((ENNReal.ofReal_lt_ofReal_iff hp_pos).mp hlt)
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := hX.exists_tsum_one_add_norm_sub_rpow_le hpδ_gt
      refine ⟨Cm * C₁ ^ (1 / p.toReal), by positivity, fun A g ↦ ?_⟩
      have hgnn : 0 ≤ ‖g‖ := SequenceSpace.WeightedLp.norm_nonneg' g
      let F : X → ℝ := fun k ↦ (m k.1 * ‖∑' l : X, A k l (g l)‖) ^ p.toReal
      let G : X → X → ℝ := fun k l ↦
        (Cm * ‖A‖) ^ p.toReal * (1 + ‖k.1 - l.1‖) ^ (-(p.toReal * (s - r))) *
          (m l.1 * ‖g l‖) ^ p.toReal
      let B : X → ℝ := fun l ↦ (Cm * ‖A‖) ^ p.toReal * C₁ * (m l.1 * ‖g l‖) ^ p.toReal
      have hG_sum : ∀ k : X, Summable fun l : X ↦ G k l := fun k ↦ by
        refine Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (mul_nonneg (hm_pos l.1).le (norm_nonneg _)) _))
          (fun l ↦ ?_) ((SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g).mul_left
            ((Cm * ‖A‖) ^ p.toReal))
        dsimp [G]
        have hml : 0 ≤ (m l.1 * ‖g l‖) ^ p.toReal :=
          Real.rpow_nonneg (mul_nonneg (hm_pos l.1).le (norm_nonneg _)) _
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity)
            (one_add_norm_rpow_neg_le_one _ (mul_pos hp_pos hδ_pos).le)) hml
      have hFG : ∀ k : X, F k ≤ ∑' l : X, G k l := fun k ↦ by
        have hmk : 0 ≤ m k.1 := (hm_pos k.1).le
        have hterm : ∀ l : X, (m k.1 * ‖A k l (g l)‖) ^ p.toReal ≤ G k l := fun l ↦ by
          have hml : 0 ≤ m l.1 * ‖g l‖ := mul_nonneg (hm_pos l.1).le (norm_nonneg _)
          have hbase : 0 < 1 + ‖k.1 - l.1‖ := by positivity
          calc
            (m k.1 * ‖A k l (g l)‖) ^ p.toReal
              ≤ (Cm * ‖A‖ * (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖)) ^ p.toReal :=
                Real.rpow_le_rpow (mul_nonneg hmk (norm_nonneg _))
                  (mul_norm_jaffard_apply_le hm_pos hCm_pos hCm A (⇑g) k l) hp_pos.le
            _ = (Cm * ‖A‖) ^ p.toReal * ((1 + ‖k.1 - l.1‖) ^ (-(s - r))) ^ p.toReal *
                  (m l.1 * ‖g l‖) ^ p.toReal := by
                rw [Real.mul_rpow (by positivity) hml,
                  Real.mul_rpow (by positivity) (by positivity)]
            _ = G k l := by
                dsimp [G]
                rw [← Real.rpow_mul hbase.le]
                ring_nf
        have hsum_rpow : Summable fun l : X ↦ (m k.1 * ‖A k l (g l)‖) ^ p.toReal :=
          Summable.of_nonneg_of_le
            (fun l ↦ Real.rpow_nonneg (mul_nonneg hmk (norm_nonneg _)) _) hterm (hG_sum k)
        obtain ⟨_, hsubadd⟩ := rpow_tsum_le_tsum_rpow_of_le_one hp0 hp1
          (fun l ↦ mul_nonneg hmk (norm_nonneg (A k l (g l)))) hsum_rpow
        have hsum_norm := summable_norm_jaffard_weightedLp_apply hX hs hm_pos
          ⟨Cm, hCm_pos, hCm⟩ hp A g k
        have hle1 : m k.1 * ‖∑' l : X, A k l (g l)‖ ≤ ∑' l : X, m k.1 * ‖A k l (g l)‖ :=
          (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) hmk).trans_eq
            tsum_mul_left.symm
        exact (Real.rpow_le_rpow (mul_nonneg hmk (norm_nonneg _)) hle1 hp_pos.le).trans
          (hsubadd.trans (hsum_rpow.tsum_le_tsum hterm (hG_sum k)))
      have hB_sum : Summable B :=
        (SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g).mul_left
          ((Cm * ‖A‖) ^ p.toReal * C₁)
      have hGB : ∀ (S : Finset X) (l : X), (∑ k ∈ S, G k l) ≤ B l := fun S l ↦ by
        have hml : 0 ≤ (m l.1 * ‖g l‖) ^ p.toReal :=
          Real.rpow_nonneg (mul_nonneg (hm_pos l.1).le (norm_nonneg _)) _
        have hS_le : (∑ k ∈ S, (1 + ‖k.1 - l.1‖) ^ (-(p.toReal * (s - r)))) ≤ C₁ := by
          simp_rw [norm_sub_rev]
          exact ((hX.summable_one_add_norm_sub_rpow hpδ_gt l.1).sum_le_tsum S
            fun _ _ ↦ by positivity).trans (hC₁ l.1)
        calc
          (∑ k ∈ S, G k l)
            = ((Cm * ‖A‖) ^ p.toReal * (m l.1 * ‖g l‖) ^ p.toReal) *
                ∑ k ∈ S, (1 + ‖k.1 - l.1‖) ^ (-(p.toReal * (s - r))) := by
              dsimp [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ B l := (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (by dsimp [B]; ring)
      have hF_nn : ∀ k : X, 0 ≤ F k := fun k ↦
        Real.rpow_nonneg (mul_nonneg (hm_pos k.1).le (norm_nonneg _)) _
      obtain ⟨hF_sum, hF_le⟩ := summable_and_tsum_le_of_le_tsum hF_nn hG_sum hFG hB_sum hGB
      have hmem : Memℓp (fun k : X ↦ m k.1 * ‖∑' l : X, A k l (g l)‖) p :=
        (memℓp_gen_iff hp_pos).mpr <| hF_sum.congr fun k ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hm_pos k.1).le (norm_nonneg _))]
      refine ⟨hmem, ?_⟩
      rw [SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hp_pos]
      have htsum_B : (∑' l : X, B l) = ((Cm * C₁ ^ (1 / p.toReal)) * ‖A‖ * ‖g‖) ^ p.toReal := by
        dsimp [B]
        rw [tsum_mul_left, (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hp_pos g).tsum_eq,
          Real.mul_rpow hCm_pos.le (norm_nonneg A),
          Real.mul_rpow (by positivity) hgnn,
          Real.mul_rpow (by positivity) (norm_nonneg A),
          Real.mul_rpow hCm_pos.le (by positivity),
          ← Real.rpow_mul hC₁_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        ring
      calc
        (∑' k : X, F k) ^ (1 / p.toReal)
          ≤ (((Cm * C₁ ^ (1 / p.toReal)) * ‖A‖ * ‖g‖) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (tsum_nonneg hF_nn) (hF_le.trans_eq htsum_B) (by positivity)
        _ = (Cm * C₁ ^ (1 / p.toReal)) * ‖A‖ * ‖g‖ := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    · have hp_gt1 : 1 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1
      have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt1
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := hX.exists_tsum_one_add_norm_sub_rpow_le hδ_gt
      refine ⟨Cm * C₀, mul_pos hCm_pos hC₀_pos, fun A g ↦ ?_⟩
      have hgnn : 0 ≤ ‖g‖ := SequenceSpace.WeightedLp.norm_nonneg' g
      let F : X → ℝ := fun k ↦ (m k.1 * ‖∑' l : X, A k l (g l)‖) ^ p.toReal
      let G : X → X → ℝ := fun k l ↦
        (Cm * ‖A‖) ^ p.toReal * C₀ ^ (p.toReal - 1) * (1 + ‖k.1 - l.1‖) ^ (-(s - r)) *
          (m l.1 * ‖g l‖) ^ p.toReal
      let B : X → ℝ := fun l ↦
        ((Cm * ‖A‖) ^ p.toReal * C₀ ^ (p.toReal - 1) * C₀) * (m l.1 * ‖g l‖) ^ p.toReal
      have hG_sum : ∀ k : X, Summable fun l : X ↦ G k l := fun k ↦ by
        refine Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg (mul_nonneg (hm_pos l.1).le (norm_nonneg _)) _))
          (fun l ↦ ?_) ((SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g).mul_left
            ((Cm * ‖A‖) ^ p.toReal * C₀ ^ (p.toReal - 1)))
        dsimp [G]
        have hml : 0 ≤ (m l.1 * ‖g l‖) ^ p.toReal :=
          Real.rpow_nonneg (mul_nonneg (hm_pos l.1).le (norm_nonneg _)) _
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (one_add_norm_rpow_neg_le_one _ hδ_pos.le)) hml
      have hFG : ∀ k : X, F k ≤ ∑' l : X, G k l := fun k ↦ by
        have hmk : 0 ≤ m k.1 := (hm_pos k.1).le
        obtain ⟨hrow_sum, hrow_le⟩ := holder_row_bound hX hδ_gt hC₀_pos hC₀ hp_gt1
          (fun l ↦ mul_nonneg (hm_pos l.1).le (norm_nonneg (g l)))
          (SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g) k
        have hsum_norm := summable_norm_jaffard_weightedLp_apply hX hs hm_pos
          ⟨Cm, hCm_pos, hCm⟩ hp A g k
        have hmk_le :
            m k.1 * ‖∑' l : X, A k l (g l)‖ ≤
              (Cm * ‖A‖) * ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖) := by
          calc
            m k.1 * ‖∑' l : X, A k l (g l)‖
              ≤ ∑' l : X, m k.1 * ‖A k l (g l)‖ :=
                (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) hmk).trans_eq
                  tsum_mul_left.symm
            _ ≤ ∑' l : X, (Cm * ‖A‖) * ((1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖)) :=
                (hsum_norm.mul_left (m k.1)).tsum_le_tsum
                  (fun l ↦ (mul_norm_jaffard_apply_le hm_pos hCm_pos hCm A (⇑g) k l).trans_eq
                    (by ring)) (hrow_sum.mul_left _)
            _ = (Cm * ‖A‖) * ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖) :=
                tsum_mul_left
        have htsum_nn : 0 ≤ ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖) :=
          tsum_nonneg fun l ↦ mul_nonneg (by positivity)
            (mul_nonneg (hm_pos l.1).le (norm_nonneg _))
        calc
          F k ≤ ((Cm * ‖A‖) * ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) *
                  (m l.1 * ‖g l‖)) ^ p.toReal :=
            Real.rpow_le_rpow (mul_nonneg hmk (norm_nonneg _)) hmk_le hp_pos.le
          _ = (Cm * ‖A‖) ^ p.toReal *
                (∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖)) ^ p.toReal :=
              Real.mul_rpow (by positivity) htsum_nn
          _ ≤ (Cm * ‖A‖) ^ p.toReal * (C₀ ^ (p.toReal - 1) *
                ∑' l : X, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) * (m l.1 * ‖g l‖) ^ p.toReal) :=
              mul_le_mul_of_nonneg_left hrow_le (by positivity)
          _ = ∑' l : X, G k l := by
              rw [← mul_assoc, ← tsum_mul_left]
              exact tsum_congr fun _ ↦ by dsimp [G]; ring
      have hB_sum : Summable B :=
        (SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos g).mul_left
          ((Cm * ‖A‖) ^ p.toReal * C₀ ^ (p.toReal - 1) * C₀)
      have hGB : ∀ (S : Finset X) (l : X), (∑ k ∈ S, G k l) ≤ B l := fun S l ↦ by
        have hml : 0 ≤ (m l.1 * ‖g l‖) ^ p.toReal :=
          Real.rpow_nonneg (mul_nonneg (hm_pos l.1).le (norm_nonneg _)) _
        have hS_le : (∑ k ∈ S, (1 + ‖k.1 - l.1‖) ^ (-(s - r))) ≤ C₀ := by
          simp_rw [norm_sub_rev]
          exact ((hX.summable_one_add_norm_sub_rpow hδ_gt l.1).sum_le_tsum S
            fun _ _ ↦ by positivity).trans (hC₀ l.1)
        calc
          (∑ k ∈ S, G k l)
            = ((Cm * ‖A‖) ^ p.toReal * C₀ ^ (p.toReal - 1) * (m l.1 * ‖g l‖) ^ p.toReal) *
                ∑ k ∈ S, (1 + ‖k.1 - l.1‖) ^ (-(s - r)) := by
              dsimp [G]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ B l := (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans_eq (by dsimp [B]; ring)
      have hF_nn : ∀ k : X, 0 ≤ F k := fun k ↦
        Real.rpow_nonneg (mul_nonneg (hm_pos k.1).le (norm_nonneg _)) _
      obtain ⟨hF_sum, hF_le⟩ := summable_and_tsum_le_of_le_tsum hF_nn hG_sum hFG hB_sum hGB
      have hmem : Memℓp (fun k : X ↦ m k.1 * ‖∑' l : X, A k l (g l)‖) p :=
        (memℓp_gen_iff hp_pos).mpr <| hF_sum.congr fun k ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hm_pos k.1).le (norm_nonneg _))]
      refine ⟨hmem, ?_⟩
      rw [SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hp_pos]
      have hC₀_pow : C₀ ^ (p.toReal - 1) * C₀ = C₀ ^ p.toReal := by
        simpa [sub_add_cancel] using (Real.rpow_add_one hC₀_pos.ne' (p.toReal - 1)).symm
      have htsum_B : (∑' l : X, B l) = ((Cm * C₀) * ‖A‖ * ‖g‖) ^ p.toReal := by
        dsimp [B]
        rw [tsum_mul_left, (SequenceSpace.WeightedLp.hasSum_mul_norm_rpow hp_pos g).tsum_eq,
          mul_assoc ((Cm * ‖A‖) ^ p.toReal), hC₀_pow,
          Real.mul_rpow hCm_pos.le (norm_nonneg A),
          Real.mul_rpow (by positivity) hgnn,
          Real.mul_rpow (by positivity) (norm_nonneg A),
          Real.mul_rpow hCm_pos.le hC₀_pos.le]
        ring
      calc
        (∑' k : X, F k) ^ (1 / p.toReal)
          ≤ (((Cm * C₀) * ‖A‖ * ‖g‖) ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (tsum_nonneg hF_nn) (hF_le.trans_eq htsum_B) (by positivity)
        _ = (Cm * C₀) * ‖A‖ * ‖g‖ := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

variable [CompleteSpace H]

/-- Linear operator induced on `SequenceSpace.WeightedLp p (fun k ↦ m k.1) (fun k ↦ hm_pos k.1) H`
by matrix-vector multiplication with `A : JaffardSpace X H s` for any `d / (s - r) < p ≤ ∞`. -/
noncomputable def jaffardWeightedLpLinearMap {r s : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ≥0∞} (hX : IsRelativelySeparated X) (hs : (d : ℝ) + r < s)
    (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    (hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p) (A : JaffardSpace X H s) :
    SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H →ₗ[ℂ]
      SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H where
  toFun g := SequenceSpace.WeightedLp.ofMemℓp (fun k : X ↦ ∑' l : X, A k l (g l))
    ((exists_memℓp_and_norm_tsum_le hX hs hm_pos hm_mod hp).choose_spec.2 A g).choose
  map_add' g₁ g₂ := by
    ext k
    simp only [SequenceSpace.WeightedLp.ofMemℓp_apply, SequenceSpace.WeightedLp.add_apply, map_add]
    exact (summable_jaffard_weightedLp_apply hX hs hm_pos hm_mod hp A g₁ k).tsum_add
      (summable_jaffard_weightedLp_apply hX hs hm_pos hm_mod hp A g₂ k)
  map_smul' c g := by
    ext k
    simp only [SequenceSpace.WeightedLp.ofMemℓp_apply, SequenceSpace.WeightedLp.smul_apply,
      map_smul, RingHom.id_apply]
    exact tsum_const_smul'' c

/-- Coordinate evaluation of `jaffardWeightedLpLinearMap`. -/
@[simp, grind =]
theorem jaffardWeightedLpLinearMap_apply {r s : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞}
    (hX : IsRelativelySeparated X) (hs : (d : ℝ) + r < s)
    (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    (hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p) (A : JaffardSpace X H s)
    (g : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H) (k : X) :
    jaffardWeightedLpLinearMap hX hs hm_pos hm_mod hp A g k = ∑' l : X, A k l (g l) := by
  rfl

/-- Uniform operator-norm bound on `WeightedLp p (fun k ↦ m k.1) (fun k ↦ hm_pos k.1) H` for all
`d / (s - r) < p ≤ ∞` (covering both `0 < p < 1` and `1 ≤ p ≤ ∞`). -/
theorem exists_norm_jaffardWeightedLpLinearMap_le {r s : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ≥0∞} (hX : IsRelativelySeparated X) (hs : (d : ℝ) + r < s)
    (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    (hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p) :
    ∃ K > 0, ∀ (A : JaffardSpace X H s)
      (g : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H),
      ‖jaffardWeightedLpLinearMap hX hs hm_pos hm_mod hp A g‖ ≤ K * ‖A‖ * ‖g‖ := by
  let hex := exists_memℓp_and_norm_tsum_le (H := H) (p := p) hX hs hm_pos hm_mod hp
  exact ⟨hex.choose, hex.choose_spec.1, fun A g ↦ (hex.choose_spec.2 A g).choose_spec⟩

private lemma ofReal_div_lt_of_one_le {r s : ℝ} (hs : (d : ℝ) + r < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ENNReal.ofReal ((d : ℝ) / (s - r)) < p := by
  have hδ_gt : (d : ℝ) < s - r := by linarith
  have hδ_pos : 0 < s - r := lt_of_le_of_lt (Nat.cast_nonneg d) hδ_gt
  exact (ENNReal.ofReal_lt_one.mpr ((div_lt_one hδ_pos).mpr hδ_gt)).trans_le Fact.out

/-- Continuous linear operator embedding sending `A : JaffardSpace X H s` to its bounded linear
action on the Banach space `SequenceSpace.WeightedLp p (fun k ↦ m k.1) (fun k ↦ hm_pos k.1) H`
for `1 ≤ p ≤ ∞`. -/
noncomputable def jaffardToWeightedLpCLM (hX : IsRelativelySeparated X)
    {r s : ℝ} (hs : (d : ℝ) + r < s)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    JaffardSpace X H s →L[ℂ]
      (SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H →L[ℂ]
        SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H) :=
  let hp : ENNReal.ofReal ((d : ℝ) / (s - r)) < p := ofReal_div_lt_of_one_le (d := d) hs p
  let hex := exists_norm_jaffardWeightedLpLinearMap_le (H := H) hX hs hm_pos hm_mod hp
  LinearMap.mkContinuous₂
    { toFun A := jaffardWeightedLpLinearMap hX hs hm_pos hm_mod hp A
      map_add' A B := by
        ext g k
        simp only [jaffardWeightedLpLinearMap_apply, LinearMap.add_apply,
          SequenceSpace.WeightedLp.add_apply, JaffardSpace.add_apply,
          FunLike.coe_add, Pi.add_apply]
        exact (summable_jaffard_weightedLp_apply hX hs hm_pos hm_mod hp A g k).tsum_add
          (summable_jaffard_weightedLp_apply hX hs hm_pos hm_mod hp B g k)
      map_smul' c A := by
        ext g k
        simp only [jaffardWeightedLpLinearMap_apply, LinearMap.smul_apply,
          SequenceSpace.WeightedLp.smul_apply, JaffardSpace.smul_apply,
          FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        exact tsum_const_smul'' c }
    hex.choose hex.choose_spec.2

/-- Coordinate evaluation of `jaffardToWeightedLpCLM`. -/
@[simp, grind =]
theorem jaffardToWeightedLpCLM_apply_coord (hX : IsRelativelySeparated X)
    {r s : ℝ} (hs : (d : ℝ) + r < s)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_pos : ∀ x, 0 < m x) (hm_mod : IsModerateWeight r m)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : JaffardSpace X H s)
    (g : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) (fun k ↦ hm_pos k.1) H) (k : X) :
    jaffardToWeightedLpCLM hX hs hm_pos hm_mod p A g k = ∑' l : X, A k l (g l) := by
  rfl

end PropBoundedOnWeightedLp

end WeightedBoundedness

/-! ### Section 3: Canonical embedding into `B(ℓ^p(X; H))` (`r = 0`, `m ≡ 1`) -/

section UnweightedLp

/-- Canonical linear isometric equivalence between unit-weighted `SequenceSpace.WeightedLp` and
Mathlib's unweighted `lp (fun _ : ι ↦ E) p`. -/
private noncomputable def weightedLpConstOneEquiv {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SequenceSpace.WeightedLp p (fun _ : ι ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) E ≃ₗᵢ[ℂ]
      lp (fun _ : ι ↦ E) p where
  toFun f := ⟨fun i ↦ f i, by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine memℓp_infty ⟨‖f‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      simpa only [one_mul] using SequenceSpace.WeightedLp.norm_mul_apply_le_norm hp f i
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
      exact (memℓp_gen_iff hp_pos).mpr <| by
        simpa only [one_mul] using SequenceSpace.WeightedLp.summable_mul_norm_rpow hp_pos f⟩
  invFun g := SequenceSpace.WeightedLp.ofMemℓp (fun i ↦ g i) (by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · refine memℓp_infty ⟨‖g‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      simpa only [one_mul, norm_norm] using lp.norm_apply_le_norm hp g i
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
      exact (memℓp_gen_iff hp_pos).mpr <| by
        simpa only [one_mul, norm_norm] using (lp.memℓp g).summable hp_pos)
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  norm_map' f := by
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [SequenceSpace.WeightedLp.norm_eq_ciSup_mul, lp.norm_eq_ciSup]
      simp only [one_mul]; rfl
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
      rw [SequenceSpace.WeightedLp.norm_eq_tsum_rpow_mul hp_pos, lp.norm_eq_tsum_rpow hp_pos]
      simp only [one_mul]; rfl

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Unconditional summability of `l ↦ ‖A k l (g l)‖` for `A : JaffardSpace X H s` (`s > d`) and
`g : lp (fun _ : X ↦ H) p` (`1 ≤ p ≤ ∞`). -/
theorem summable_norm_jaffard_lp_apply (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : JaffardSpace X H s)
    (g : lp (fun _ : X ↦ H) p) (k : X) :
    Summable fun l : X ↦ ‖A k l (g l)‖ := by
  have hs0 : (d : ℝ) + 0 < s := by simpa only [add_zero] using hs
  exact summable_norm_jaffard_weightedLp_apply hX hs0 (fun _ ↦ zero_lt_one)
    (isModerateWeight_const_one le_rfl) (ofReal_div_lt_of_one_le (d := d) hs0 p) A
    ((weightedLpConstOneEquiv (ι := X) (E := H) p).symm g) k

variable [CompleteSpace H]

/-- Unconditional summability of `l ↦ A k l (g l)` in `H` for `A : JaffardSpace X H s` (`s > d`)
and `g : lp (fun _ : X ↦ H) p` (`1 ≤ p ≤ ∞`). -/
theorem summable_jaffard_lp_apply (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : JaffardSpace X H s)
    (g : lp (fun _ : X ↦ H) p) (k : X) :
    Summable fun l : X ↦ A k l (g l) :=
  (summable_norm_jaffard_lp_apply hX hs A g k).of_norm

/-- Canonical continuous linear operator embedding of `JaffardSpace X H s` (`s > d`) into the
Banach algebra of bounded linear operators on `lp (fun _ : X ↦ H) p` for any `1 ≤ p ≤ ∞`. -/
noncomputable def jaffardToLpCLM (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    JaffardSpace X H s →L[ℂ] (lp (fun _ : X ↦ H) p →L[ℂ] lp (fun _ : X ↦ H) p) :=
  let e := weightedLpConstOneEquiv (ι := X) (E := H) p
  let hs0 : (d : ℝ) + 0 < s := by simpa only [add_zero] using hs
  let Φ := jaffardToWeightedLpCLM (H := H) hX hs0 (fun _ ↦ zero_lt_one)
    (isModerateWeight_const_one le_rfl) p
  ((e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv) :
    (SequenceSpace.WeightedLp p (fun _ : X ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) H →L[ℂ]
      SequenceSpace.WeightedLp p (fun _ : X ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) H) →L[ℂ]
        (lp (fun _ : X ↦ H) p →L[ℂ] lp (fun _ : X ↦ H) p)).comp Φ

/-- Coordinatewise action `(jaffardToLpCLM hX hs p A g) k = ∑' l, A k l (g l)` for `1 ≤ p ≤ ∞`. -/
@[simp, grind =]
theorem jaffardToLpCLM_apply_coord (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : JaffardSpace X H s)
    (g : lp (fun _ : X ↦ H) p) (k : X) :
    jaffardToLpCLM hX hs p A g k = ∑' l : X, A k l (g l) := by
  rfl

/-- Action of `jaffardToLpCLM hX hs p A` on a single-coordinate vector `lpSingleCLM ℂ p l v`. -/
@[grind =]
theorem jaffardToLpCLM_lpSingleCLM (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : JaffardSpace X H s) (k l : X) (v : H) :
    jaffardToLpCLM hX hs p A (lpSingleCLM ℂ p l v) k = A k l v := by
  rw [jaffardToLpCLM_apply_coord, tsum_eq_single l]
  · rw [lpSingleCLM_apply_self]
  · intro n hnl
    rw [lpSingleCLM_apply_ne hnl, map_zero]

/-- Taking the `(k, l)` operator-matrix entry `lpMatrixEntry` of `jaffardToLpCLM hX hs p A`
recovers `A k l` for every `1 ≤ p ≤ ∞`. -/
@[simp, grind =]
theorem lpMatrixEntry_jaffardToLpCLM (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : JaffardSpace X H s) (k l : X) :
    lpMatrixEntry (jaffardToLpCLM hX hs p A) k l = A k l := by
  ext v
  rw [lpMatrixEntry_apply, jaffardToLpCLM_lpSingleCLM]

/-- The operator embedding `jaffardToLpCLM hX hs p` is injective for every `1 ≤ p ≤ ∞`. -/
theorem jaffardToLpCLM_injective (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (jaffardToLpCLM (H := H) hX hs p) := by
  intro A B hAB
  refine JaffardSpace.ext fun k l ↦ ?_
  simpa only [lpMatrixEntry_jaffardToLpCLM] using congr_arg (fun T ↦ lpMatrixEntry T k l) hAB

/-- For `1 ≤ p < ∞`, a bounded operator `T` on `lp (fun _ : X ↦ H) p` lies in the range of
`jaffardToLpCLM hX hs p` if and only if its operator-valued matrix `lpMatrixEntry T` belongs to the
Jaffard class `MemJaffard s`. -/
theorem mem_range_jaffardToLpCLM_iff (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : lp (fun _ : X ↦ H) p →L[ℂ] lp (fun _ : X ↦ H) p) :
    T ∈ Set.range (jaffardToLpCLM hX hs p) ↔ MemJaffard s (lpMatrixEntry T) := by
  constructor
  · rintro ⟨A, rfl⟩
    have hEq : lpMatrixEntry (jaffardToLpCLM hX hs p A) = fun k l ↦ A k l := by
      funext k l
      exact lpMatrixEntry_jaffardToLpCLM hX hs p A k l
    rw [hEq]
    exact A.memJaffard
  · intro hT
    refine ⟨JaffardSpace.ofMatrix (lpMatrixEntry T) hT, lpMatrixEntry_injective hp fun k l ↦ ?_⟩
    rw [lpMatrixEntry_jaffardToLpCLM, JaffardSpace.ofMatrix_apply]

end UnweightedLp

end Papers.arxiv_2501_09603
