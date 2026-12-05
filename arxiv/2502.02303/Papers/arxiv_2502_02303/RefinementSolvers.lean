module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02303.SmoothedMajorant
public import Papers.arxiv_2502_02303.ProjectedFKS

/-!
# Iterative Refinement Solvers: IRN-as-IR, IR-FGMRES/FLSQR, and CIR-FGMRES/FLSQR

Formalization under standard Lean axioms of Sections 3, 4.1, and 4.2 of Onisk and Sabaté Landman
(`arXiv:2502.02303v1`):

1. **Classical iterative refinement (§3.1)**: residual operator `classicalIRResidual`, additive
   step `classicalIRUpdate`, exact residual update law `classicalIRResidual_update_eq`, and
   exact-solution criterion `classicalIRUpdate_exact_of_eq`.
2. **Warm-restart IRN as iterative refinement (§3.2, Algorithm 5 & eq. (14))**:
   full-space update objective `irnRefinementObj`, stacked system `irnRefinementMatrix` and
   right-hand side `irnRefinementRhs`, exact warm-restart equivalence
   `irnRefinementObj_eq_irnWeightedObj_add` / `isLeast_irnRefinementObj_iff` /
   `irnWeightedObj_min_eq_irnExactStep`, subspace-projected updates `irnSubspaceUpdateCoeff` /
   `irnSubspaceUpdate`, global optimality `isLeast_irnRefinementObj_irnSubspaceUpdateCoeff`,
   uniqueness, weighted descent `irnWeightedObj_irnSubspaceUpdate_le_self`, and linear-subspace
   optimality `isLeast_irnWeightedObj_range_of_mem_range`.
3. **Restarted IR-FGMRES and IR-FLSQR (§4.1, Algorithm 6 & eq. (16))**:
   projected thin-QR update functional `irProjectedUpdateObj` (with corrected `+ Qᵀ xHat` sign from
   Algorithm 6), literal-minus functional `irProjectedUpdateObjLiteralMinus` from eq. (16), sharp
   thin-QR projection equivalence `irnRefinementObj_mulVec_eq_irProjectedUpdateObj_add` /
   `isLeast_irProjectedUpdateObj_iff`, standing-assumption-compliant `Fin 2` separation witness
   `exists_irProjectedUpdateObj_literalMinus_ne_minimizer` documenting the sign discrepancy in
   eq. (16), and constructive `IRFGMRESState` / `IRFLSQRState` transitions preserving Flexible
   Arnoldi / partial Flexible Golub–Kahan decompositions, residual containment, weighted Tikhonov
   descent, and unrestarted iterate containment.
4. **Augmented FA/FGK & Corrected Solvers CIR-FGMRES / CIR-FLSQR (§4.2, Algorithms 7–8)**:
   `IsAugmentedFlexibleArnoldi`, `IsAugmentedFlexibleGolubKahan`, constructive restart
   initializers `cirFgmresRestartInit` and `cirFlsqrRestartInit`, step transitions `cirFgmresStep`
   and `cirFlsqrStep`, invariant preservation, inductive residual & iterate containment, weighted
   descent, and global optimality over the augmented linear subspace `range ZBar`.

## Main declarations

- `Papers.«arxiv-2502.02303».classicalIRResidual`, `Papers.«arxiv-2502.02303».classicalIRUpdate`,
  `Papers.«arxiv-2502.02303».classicalIRResidual_update_eq`,
  `Papers.«arxiv-2502.02303».classicalIRUpdate_exact_of_eq`.
- `Papers.«arxiv-2502.02303».irnRefinementObj`, `Papers.«arxiv-2502.02303».irnRefinementMatrix`,
  `Papers.«arxiv-2502.02303».irnRefinementRhs`,
  `Papers.«arxiv-2502.02303».irnRefinementObj_eq_irnWeightedObj_add`,
  `Papers.«arxiv-2502.02303».isLeast_irnRefinementObj_iff`,
  `Papers.«arxiv-2502.02303».irnSubspaceUpdateCoeff`,
  `Papers.«arxiv-2502.02303».irnSubspaceUpdate`,
  `Papers.«arxiv-2502.02303».isLeast_irnRefinementObj_irnSubspaceUpdateCoeff`,
  `Papers.«arxiv-2502.02303».irnWeightedObj_irnSubspaceUpdate_le_self`,
  `Papers.«arxiv-2502.02303».isLeast_irnWeightedObj_range_of_mem_range`.
- `Papers.«arxiv-2502.02303».irProjectedUpdateObj`,
  `Papers.«arxiv-2502.02303».irProjectedUpdateObjLiteralMinus`,
  `Papers.«arxiv-2502.02303».irnRefinementObj_mulVec_eq_irProjectedUpdateObj_add`,
  `Papers.«arxiv-2502.02303».isLeast_irProjectedUpdateObj_iff`,
  `Papers.«arxiv-2502.02303».exists_irProjectedUpdateObj_literalMinus_ne_minimizer`.
- `Papers.«arxiv-2502.02303».IRFGMRESState`, `Papers.«arxiv-2502.02303».irFgmresInit`,
  `Papers.«arxiv-2502.02303».irFgmresRestart`, `Papers.«arxiv-2502.02303».irFgmresStep`.
- `Papers.«arxiv-2502.02303».IRFLSQRState`, `Papers.«arxiv-2502.02303».irFlsqrInit`,
  `Papers.«arxiv-2502.02303».irFlsqrRestart`, `Papers.«arxiv-2502.02303».irFlsqrStep`.
- `Papers.«arxiv-2502.02303».IsAugmentedFlexibleArnoldi`,
  `Papers.«arxiv-2502.02303».IsAugmentedFlexibleGolubKahan`,
  `Papers.«arxiv-2502.02303».cirFgmresRestartInit`,
  `Papers.«arxiv-2502.02303».cirFgmresStep`,
  `Papers.«arxiv-2502.02303».cirFlsqrRestartInit`,
  `Papers.«arxiv-2502.02303».cirFlsqrStep`.

## Source correspondence

- `main_final.tex`, Section `\label{Sec-IRNasIR}`
  (§§3.1–3.2, Algorithm 5, eq. (14)) and Section `\label{Sec-new-method}` (§§4.1–4.2,
  Algorithms 6–8, eqs. `\label{eq:update}`–`\label{eq:augmentedflexGKB}`).

-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2502_02303

/-! ### 1. Classical iterative refinement (Section 3.1) -/

section ClassicalIR
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Residual vector $r = b - A x$ in classical iterative refinement. -/
noncomputable def classicalIRResidual (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ m :=
  b - A.toEuclideanLin x

omit [Fintype m] in
/-- Definitional expansion of `classicalIRResidual`. -/
theorem classicalIRResidual_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    classicalIRResidual A b x = b - A.toEuclideanLin x := rfl

omit [Fintype m] in
@[simp, grind =] theorem classicalIRResidual_zero (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    classicalIRResidual A b 0 = b := by
  simp [classicalIRResidual]

/-- Additive iterative refinement update $x_{\mathrm{new}} = x + h$. -/
def classicalIRUpdate (x h : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  x + h

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `classicalIRUpdate`. -/
theorem classicalIRUpdate_def (x h : EuclideanSpace ℝ n) :
    classicalIRUpdate x h = x + h := rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =] theorem classicalIRUpdate_zero (x : EuclideanSpace ℝ n) :
    classicalIRUpdate x 0 = x := by
  simp [classicalIRUpdate]

omit [Fintype m] in
/-- Exact residual recurrence under `classicalIRUpdate`:
$r(x + h) = r(x) - A h$. -/
theorem classicalIRResidual_update_eq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x h : EuclideanSpace ℝ n) :
    classicalIRResidual A b (classicalIRUpdate x h) =
      classicalIRResidual A b x - A.toEuclideanLin h := by
  rw [classicalIRResidual_def, classicalIRUpdate_def, classicalIRResidual_def, map_add]
  abel

omit [Fintype m] in
/-- Exactness of one classical iterative refinement step when $A h = r(x)$:
$A(x + h) = b$ and the updated residual vanishes. -/
theorem classicalIRUpdate_exact_of_eq {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {x h : EuclideanSpace ℝ n} (hh : A.toEuclideanLin h = classicalIRResidual A b x) :
    A.toEuclideanLin (classicalIRUpdate x h) = b ∧
      classicalIRResidual A b (classicalIRUpdate x h) = 0 := by
  have hres : classicalIRResidual A b (classicalIRUpdate x h) = 0 := by
    rw [classicalIRResidual_update_eq, hh, sub_self]
  refine ⟨?_, hres⟩
  have h0 : b - A.toEuclideanLin (classicalIRUpdate x h) = 0 := hres
  exact (sub_eq_zero.mp h0).symm

end ClassicalIR

/-! ### 2. Warm-restart IRN as iterative refinement (Section 3.2, Algorithm 5 & eq. (14)) -/

section IRNRefinement
variable {m n s : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype s]

/-- Full-space IRN update objective at previous iterate $x_{\mathrm{prev}}$ and residual $r$:
$\|A h - r\|_2^2 + \lambda \|W L h + W L x_{\mathrm{prev}}\|_2^2$. -/
noncomputable def irnRefinementObj (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) (lam : ℝ)
    (h : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin h - r‖ ^ 2 +
    lam * ‖(W * L).toEuclideanLin h + (W * L).toEuclideanLin xPrev‖ ^ 2

/-- Definitional expansion of `irnRefinementObj`. -/
theorem irnRefinementObj_def (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) (lam : ℝ)
    (h : EuclideanSpace ℝ n) :
    irnRefinementObj A r W L xPrev lam h =
      ‖A.toEuclideanLin h - r‖ ^ 2 +
        lam * ‖(W * L).toEuclideanLin h + (W * L).toEuclideanLin xPrev‖ ^ 2 := rfl

@[simp, grind =] theorem irnRefinementObj_zero_lam (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev h : EuclideanSpace ℝ n) :
    irnRefinementObj A r W L xPrev 0 h = ‖A.toEuclideanLin h - r‖ ^ 2 := by
  simp [irnRefinementObj]

/-- Stacked IRN refinement system matrix
$\begin{bmatrix} A \\ \sqrt{\lambda} W L \end{bmatrix}$. -/
noncomputable def irnRefinementMatrix (A : Matrix m n ℝ) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (lam : ℝ) : Matrix (m ⊕ s) n ℝ :=
  Matrix.fromRows A (Real.sqrt lam • (W * L))

omit [Fintype m] [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `irnRefinementMatrix`. -/
theorem irnRefinementMatrix_def (A : Matrix m n ℝ) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (lam : ℝ) :
    irnRefinementMatrix A W L lam = Matrix.fromRows A (Real.sqrt lam • (W * L)) := rfl

/-- Stacked IRN refinement right-hand side
$\begin{bmatrix} r \\ -\sqrt{\lambda} W L x_{\mathrm{prev}} \end{bmatrix}$. -/
noncomputable def irnRefinementRhs (r : EuclideanSpace ℝ m) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) (lam : ℝ) : EuclideanSpace ℝ (m ⊕ s) :=
  WithLp.toLp 2 (Sum.elim r.ofLp (fun j ↦ -(Real.sqrt lam * ((W * L).toEuclideanLin xPrev).ofLp j)))

omit [Fintype m] in
/-- Definitional expansion of `irnRefinementRhs`. -/
theorem irnRefinementRhs_def (r : EuclideanSpace ℝ m) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) (lam : ℝ) :
    irnRefinementRhs r W L xPrev lam =
      WithLp.toLp 2
        (Sum.elim r.ofLp (fun j ↦ -(Real.sqrt lam * ((W * L).toEuclideanLin xPrev).ofLp j))) :=
  rfl

/-- Exact Euclidean identity equating the squared norm of the stacked warm-restart IR system
residual with `irnRefinementObj` for $\lambda \ge 0$. -/
theorem irnRefinementObj_eq_norm_fromRows_sq (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) {lam : ℝ}
    (hlam : 0 ≤ lam) (h : EuclideanSpace ℝ n) :
    ‖(irnRefinementMatrix A W L lam).toEuclideanLin h - irnRefinementRhs r W L xPrev lam‖ ^ 2 =
      irnRefinementObj A r W L xPrev lam h := by
  classical
  let lhs := (irnRefinementMatrix A W L lam).toEuclideanLin h - irnRefinementRhs r W L xPrev lam
  have hsq : ‖lhs‖ ^ 2 =
      (∑ i : m, ‖(A.toEuclideanLin h - r).ofLp i‖ ^ 2) +
        ∑ j : s, ‖(Real.sqrt lam • ((W * L).toEuclideanLin h +
          (W * L).toEuclideanLin xPrev)).ofLp j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
    · simp [lhs, irnRefinementMatrix, irnRefinementRhs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    · simp only [lhs, irnRefinementMatrix, irnRefinementRhs, PiLp.sub_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Sum.elim_inr,
        sub_neg_eq_add, Matrix.fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul,
        PiLp.smul_apply, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
      congr 1
      have hmul : ∑ i : n, Real.sqrt lam * (W * L) j i * h.ofLp i =
          Real.sqrt lam * ∑ i : n, (W * L) j i * h.ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul]
      ring
  rw [hsq, ← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg lam), mul_pow, Real.sq_sqrt hlam, irnRefinementObj_def]

/-- **Warm-restart equivalence (objective form)**: when $r = b - A x_{\mathrm{prev}}$,
`irnRefinementObj` evaluated at $h$ equals `irnWeightedObj` evaluated at $x_{\mathrm{prev}} + h$. -/
theorem irnRefinementObj_eq_irnWeightedObj_add (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) (lam : ℝ)
    (h : EuclideanSpace ℝ n) :
    irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam h =
      irnWeightedObj A b W L lam (xPrev + h) := by
  rw [irnRefinementObj_def, irnWeightedObj_def, map_add, map_add]
  have hres : A.toEuclideanLin h - (b - A.toEuclideanLin xPrev) =
      (A.toEuclideanLin xPrev + A.toEuclideanLin h) - b := by abel
  have hreg : (W * L).toEuclideanLin h + (W * L).toEuclideanLin xPrev =
      (W * L).toEuclideanLin xPrev + (W * L).toEuclideanLin h := add_comm _ _
  rw [hres, hreg]

/-- **Warm-restart equivalence (global minimizer correspondence)**:
$h^\star$ globally minimizes `irnRefinementObj A (b - A xPrev) W L xPrev lam` over
`EuclideanSpace ℝ n` if and only if $x_{\mathrm{prev}} + h^\star$ globally minimizes
`irnWeightedObj A b W L lam`. -/
theorem isLeast_irnRefinementObj_iff (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n) (lam : ℝ)
    (hStar : EuclideanSpace ℝ n) :
    IsLeast (Set.range (irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam))
        (irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam hStar) ↔
      IsLeast (Set.range (irnWeightedObj A b W L lam))
        (irnWeightedObj A b W L lam (xPrev + hStar)) := by
  have hfun : irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam =
      fun h ↦ irnWeightedObj A b W L lam (xPrev + h) := by
    funext h
    exact irnRefinementObj_eq_irnWeightedObj_add A b W L xPrev lam h
  rw [hfun]
  constructor
  · rintro ⟨-, hmin⟩
    refine ⟨⟨xPrev + hStar, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx := hmin ⟨x - xPrev, rfl⟩
    simpa only [add_sub_cancel] using hx
  · rintro ⟨-, hmin⟩
    refine ⟨⟨hStar, rfl⟩, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact hmin ⟨xPrev + h, rfl⟩

/-- **Warm-restart iterative refinement computes the exact IRN majorization–minimization
recursion**: when $W = \widetilde{W}(L x_{\mathrm{prev}})$ and the normal-equations matrix is
positive definite, any minimizer $h^\star$ of `irnRefinementObj A (b - A xPrev) W L xPrev lam`
produces $x_{\mathrm{prev}} + h^\star = \mathrm{irnExactStep}(x_{\mathrm{prev}})$. -/
theorem irnWeightedObj_min_eq_irnExactStep [DecidableEq m] [DecidableEq s]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix s n ℝ) {lam : ℝ}
    (p tau : ℝ) (xPrev hStar : EuclideanSpace ℝ n)
    (hpd : (0 < lam ∧ LinearMap.ker A.toEuclideanLin ⊓
        LinearMap.ker ((irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev) *
          L).toEuclideanLin) = ⊥) ∨
      (0 ≤ lam ∧ LinearMap.ker A.toEuclideanLin = ⊥))
    (hmin : IsLeast
      (Set.range (irnRefinementObj A (b - A.toEuclideanLin xPrev)
        (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L xPrev lam))
      (irnRefinementObj A (b - A.toEuclideanLin xPrev)
        (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L xPrev lam hStar)) :
    xPrev + hStar = irnExactStep A b L lam p tau xPrev := by
  have hW : IsLeast (Set.range (irnWeightedObj A b
      (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam))
      (irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L lam
        (xPrev + hStar)) :=
    (isLeast_irnRefinementObj_iff A b _ L xPrev lam hStar).mp hmin
  rw [irnExactStep_def]
  exact (isMin_irnWeightedObj_iff A b
    (irnSmoothWeightMatrix p tau (L.toEuclideanLin xPrev)) L hpd (xPrev + hStar)).mp
    fun y ↦ hW.2 ⟨y, rfl⟩

/-- Projected stacked matrix
$\begin{bmatrix} A Z \\ \sqrt{\lambda} W L Z \end{bmatrix}$. -/
noncomputable def irnSubspaceMatrix {i : ℕ} (A : Matrix m n ℝ) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (Z : Matrix n (Fin i) ℝ) (lam : ℝ) : Matrix (m ⊕ s) (Fin i) ℝ :=
  Matrix.fromRows (A * Z) (Real.sqrt lam • (W * L * Z))

omit [Fintype m] [DecidableEq n] in
/-- Definitional expansion of `irnSubspaceMatrix`. -/
theorem irnSubspaceMatrix_def {i : ℕ} (A : Matrix m n ℝ) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (Z : Matrix n (Fin i) ℝ) (lam : ℝ) :
    irnSubspaceMatrix A W L Z lam = Matrix.fromRows (A * Z) (Real.sqrt lam • (W * L * Z)) := rfl

/-- Exact Euclidean identity relating the projected stacked residual of `irnSubspaceMatrix` with
`irnRefinementObj` evaluated at $Z y$. -/
theorem irnRefinementObj_mulVec_eq_norm_fromRows_sq {i : ℕ} (A : Matrix m n ℝ)
    (r : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    (xPrev : EuclideanSpace ℝ n) (Z : Matrix n (Fin i) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin i)) :
    ‖(irnSubspaceMatrix A W L Z lam).toEuclideanLin y - irnRefinementRhs r W L xPrev lam‖ ^ 2 =
      irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y) := by
  classical
  have hmat : (irnSubspaceMatrix A W L Z lam).toEuclideanLin y =
      (irnRefinementMatrix A W L lam).toEuclideanLin (Z.toEuclideanLin y) := by
    have hmul : irnSubspaceMatrix A W L Z lam = irnRefinementMatrix A W L lam * Z := by
      ext r' c'
      cases r' with
      | inl a => simp [irnSubspaceMatrix, irnRefinementMatrix, Matrix.mul_apply]
      | inr b' =>
        simp only [irnSubspaceMatrix, irnRefinementMatrix, Matrix.fromRows_apply_inr,
          Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hmat, irnRefinementObj_eq_norm_fromRows_sq A r W L xPrev hlam (Z.toEuclideanLin y)]

/-- Canonical minimum-norm subspace coefficient vector solving the subspace least-squares
subproblem via Moore–Penrose pseudoinverse of `irnSubspaceMatrix`. -/
noncomputable def irnSubspaceUpdateCoeff {i : ℕ} (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n)
    (Z : Matrix n (Fin i) ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin i) :=
  WithLp.toLp 2
    ((irnSubspaceMatrix A W L Z lam).pinv *ᵥ (irnRefinementRhs r W L xPrev lam).ofLp)

/-- Definitional expansion of `irnSubspaceUpdateCoeff`. -/
theorem irnSubspaceUpdateCoeff_def {i : ℕ} (A : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n)
    (Z : Matrix n (Fin i) ℝ) (lam : ℝ) :
    irnSubspaceUpdateCoeff A r W L xPrev Z lam =
      WithLp.toLp 2
        ((irnSubspaceMatrix A W L Z lam).pinv *ᵥ (irnRefinementRhs r W L xPrev lam).ofLp) := rfl

/-- Subspace-projected IRN update $x_{\mathrm{new}} = x_{\mathrm{prev}} + Z y^\star$. -/
noncomputable def irnSubspaceUpdate {i : ℕ} (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n)
    (Z : Matrix n (Fin i) ℝ) (lam : ℝ) : EuclideanSpace ℝ n :=
  xPrev + Z.toEuclideanLin (irnSubspaceUpdateCoeff A (b - A.toEuclideanLin xPrev) W L xPrev Z lam)

/-- Definitional expansion of `irnSubspaceUpdate`. -/
theorem irnSubspaceUpdate_def {i : ℕ} (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (W : Matrix s s ℝ) (L : Matrix s n ℝ) (xPrev : EuclideanSpace ℝ n)
    (Z : Matrix n (Fin i) ℝ) (lam : ℝ) :
    irnSubspaceUpdate A b W L xPrev Z lam =
      xPrev +
        Z.toEuclideanLin (irnSubspaceUpdateCoeff A (b - A.toEuclideanLin xPrev) W L xPrev Z lam) :=
  rfl

/-- **Global subspace optimality of `irnSubspaceUpdateCoeff`**: for $\lambda \ge 0$,
`irnSubspaceUpdateCoeff` minimizes $y \mapsto \mathrm{irnRefinementObj}(Z y)$ over all
$y \in \mathbb{R}^i$, and `Z (irnSubspaceUpdateCoeff ...)` minimizes `irnRefinementObj` over the
linear subspace $\mathrm{range}(Z)$. -/
theorem isLeast_irnRefinementObj_irnSubspaceUpdateCoeff {i : ℕ} (A : Matrix m n ℝ)
    (r : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    (xPrev : EuclideanSpace ℝ n) (Z : Matrix n (Fin i) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    let yStar := irnSubspaceUpdateCoeff A r W L xPrev Z lam
    IsLeast (Set.range fun y ↦ irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y))
        (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yStar)) ∧
      IsLeast ((irnRefinementObj A r W L xPrev lam) '' (LinearMap.range Z.toEuclideanLin : Set _))
        (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yStar)) := by
  classical
  intro yStar
  have hyStar : IsLeast
      (Set.range fun y ↦ irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y))
      (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yStar)) := by
    refine ⟨⟨yStar, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [← irnRefinementObj_mulVec_eq_norm_fromRows_sq A r W L xPrev Z hlam yStar,
      ← irnRefinementObj_mulVec_eq_norm_fromRows_sq A r W L xPrev Z hlam y]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hpinv := Matrix.isLeastSquaresSol_pinv (irnSubspaceMatrix A W L Z lam)
      (irnRefinementRhs r W L xPrev lam) y
    simpa [yStar, irnSubspaceUpdateCoeff, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hpinv
  refine ⟨hyStar, ?_⟩
  refine ⟨⟨Z.toEuclideanLin yStar, ⟨yStar, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨h, ⟨y, rfl⟩, rfl⟩
  exact hyStar.2 ⟨y, rfl⟩

/-- **Uniqueness of the subspace refinement minimizer**: when $0 < \lambda$ and
$\ker(A Z) \cap \ker(W L Z) = \{0\}$, the subspace problem admits a unique minimizer
`irnSubspaceUpdateCoeff`. -/
theorem existsUnique_isLeast_irnRefinementObj_subspace {i : ℕ} (A : Matrix m n ℝ)
    (r : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    (xPrev : EuclideanSpace ℝ n) (Z : Matrix n (Fin i) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hker : LinearMap.ker (A * Z).toEuclideanLin ⊓
      LinearMap.ker (W * L * Z).toEuclideanLin = ⊥) :
    ∃! yStar : EuclideanSpace ℝ (Fin i),
      IsLeast (Set.range fun y ↦ irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y))
        (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yStar)) := by
  classical
  have hinj : Function.Injective (irnSubspaceMatrix A W L Z lam).mulVec := by
    intro y₁ y₂ hy
    have hlin : (irnSubspaceMatrix A W L Z lam).toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext idx
      have hsub := congr_fun hy idx
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply, Matrix.mulVec_sub, Pi.sub_apply]
      linarith
    have hAZ0 : (A * Z).toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext a
      simpa [irnSubspaceMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct] using congr_fun (congr_arg WithLp.ofLp hlin) (Sum.inl a)
    have hWLZ0 : (W * L * Z).toEuclideanLin (WithLp.toLp 2 (y₁ - y₂)) = 0 := by
      have hsq : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      apply WithLp.ofLp_injective 2
      ext j
      have hj := congr_fun (congr_arg WithLp.ofLp hlin) (Sum.inr j)
      have hj0 : ∑ k : Fin i, Real.sqrt lam * ((W * L * Z) j k * (y₁ - y₂) k) = 0 := by
        simpa only [irnSubspaceMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr,
          Matrix.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, mul_assoc] using hj
      have hj1 : Real.sqrt lam * ∑ k : Fin i, (W * L * Z) j k * (y₁ - y₂) k = 0 := by
        rwa [Finset.mul_sum]
      have hres := (mul_eq_zero.mp hj1).resolve_left hsq
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply, Matrix.mulVec, dotProduct] using hres
    have hmem : WithLp.toLp 2 (y₁ - y₂) ∈
        LinearMap.ker (A * Z).toEuclideanLin ⊓ LinearMap.ker (W * L * Z).toEuclideanLin :=
      ⟨hAZ0, hWLZ0⟩
    rw [hker, Submodule.mem_bot] at hmem
    ext k
    have hk := congr_fun (congr_arg WithLp.ofLp hmem) k
    simpa [sub_eq_zero] using hk
  refine ⟨irnSubspaceUpdateCoeff A r W L xPrev Z lam,
    (isLeast_irnRefinementObj_irnSubspaceUpdateCoeff A r W L xPrev Z hlam.le).1, fun y hy ↦ ?_⟩
  let yStar := irnSubspaceUpdateCoeff A r W L xPrev Z lam
  have hle1 : ‖(irnSubspaceMatrix A W L Z lam).toEuclideanLin y -
      irnRefinementRhs r W L xPrev lam‖ ≤
      ‖(irnSubspaceMatrix A W L Z lam).toEuclideanLin yStar -
        irnRefinementRhs r W L xPrev lam‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [irnRefinementObj_mulVec_eq_norm_fromRows_sq A r W L xPrev Z hlam.le,
      irnRefinementObj_mulVec_eq_norm_fromRows_sq A r W L xPrev Z hlam.le]
    exact hy.2 ⟨yStar, rfl⟩
  have hls : (irnSubspaceMatrix A W L Z lam).IsLeastSquaresSol
      (irnRefinementRhs r W L xPrev lam) y := fun z ↦ by
    refine hle1.trans ?_
    have hpinv := Matrix.isLeastSquaresSol_pinv (irnSubspaceMatrix A W L Z lam)
      (irnRefinementRhs r W L xPrev lam) z
    simpa [yStar, irnSubspaceUpdateCoeff, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hpinv
  have heq_img : (irnSubspaceMatrix A W L Z lam).toEuclideanLin y =
      (irnSubspaceMatrix A W L Z lam).toEuclideanLin yStar := by
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls]
    have hpinv := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_pinv (irnSubspaceMatrix A W L Z lam)
        (irnRefinementRhs r W L xPrev lam))
    exact hpinv.symm
  apply WithLp.ofLp_injective 2
  exact hinj (congr_arg WithLp.ofLp heq_img)

omit [Fintype m] in
/-- Joint-kernel criterion for `(A * Z, W * L * Z)` from `ker Z = ⊥` and `ker A ⊓ ker (W * L) = ⊥`.
-/
theorem ker_inf_mul_eq_bot_of_ker_inf {i : ℕ} (A : Matrix m n ℝ) (W : Matrix s s ℝ)
    (L : Matrix s n ℝ) (Z : Matrix n (Fin i) ℝ)
    (hZ : LinearMap.ker Z.toEuclideanLin = ⊥)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin = ⊥) :
    LinearMap.ker (A * Z).toEuclideanLin ⊓ LinearMap.ker (W * L * Z).toEuclideanLin = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro y hy
  have hAZy : A.toEuclideanLin (Z.toEuclideanLin y) = 0 := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hy.1
  have hWLZy : (W * L).toEuclideanLin (Z.toEuclideanLin y) = 0 := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hy.2
  have hZy : Z.toEuclideanLin y = 0 := by
    have hmem : Z.toEuclideanLin y ∈
        LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (W * L).toEuclideanLin := ⟨hAZy, hWLZy⟩
    rwa [hker, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp (hZ ▸ hZy)

/-- **Weighted Tikhonov descent for `irnSubspaceUpdate`**: for $\lambda \ge 0$ and any basis $Z$,
`irnWeightedObj A b W L lam (irnSubspaceUpdate A b W L xPrev Z lam) ≤`
`irnWeightedObj A b W L lam xPrev`. -/
theorem irnWeightedObj_irnSubspaceUpdate_le_self {i : ℕ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    (xPrev : EuclideanSpace ℝ n) (Z : Matrix n (Fin i) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    irnWeightedObj A b W L lam (irnSubspaceUpdate A b W L xPrev Z lam) ≤
      irnWeightedObj A b W L lam xPrev := by
  have hopt := (isLeast_irnRefinementObj_irnSubspaceUpdateCoeff A (b - A.toEuclideanLin xPrev)
    W L xPrev Z hlam).1
  have hle : irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam
      (Z.toEuclideanLin (irnSubspaceUpdateCoeff A (b - A.toEuclideanLin xPrev) W L xPrev Z lam)) ≤
      irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam (Z.toEuclideanLin 0) :=
    hopt.2 ⟨0, rfl⟩
  rw [irnRefinementObj_eq_irnWeightedObj_add, irnRefinementObj_eq_irnWeightedObj_add,
    map_zero, add_zero] at hle
  exact hle

/-- **Linear-subspace containment & global optimality over `range Z`**: whenever
$x_{\mathrm{prev}} \in \mathrm{range}(Z)$ and $\lambda \ge 0$, the update
$x_{\mathrm{new}} = \mathrm{irnSubspaceUpdate} \dots$ lies in $\mathrm{range}(Z)$ and
globally minimizes `irnWeightedObj A b W L lam` over $\mathrm{range}(Z)$. -/
theorem isLeast_irnWeightedObj_range_of_mem_range {i : ℕ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (W : Matrix s s ℝ) (L : Matrix s n ℝ)
    {xPrev : EuclideanSpace ℝ n} (Z : Matrix n (Fin i) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hxPrev : xPrev ∈ LinearMap.range Z.toEuclideanLin) :
    irnSubspaceUpdate A b W L xPrev Z lam ∈ LinearMap.range Z.toEuclideanLin ∧
      ∀ x ∈ LinearMap.range Z.toEuclideanLin,
        irnWeightedObj A b W L lam (irnSubspaceUpdate A b W L xPrev Z lam) ≤
          irnWeightedObj A b W L lam x := by
  refine ⟨Submodule.add_mem _ hxPrev ⟨_, rfl⟩, fun x hx ↦ ?_⟩
  rcases hx with ⟨y, hy⟩
  rcases hxPrev with ⟨yPrev, hyPrev⟩
  have hopt := (isLeast_irnRefinementObj_irnSubspaceUpdateCoeff A (b - A.toEuclideanLin xPrev)
    W L xPrev Z hlam).1
  have hle : irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam
      (Z.toEuclideanLin (irnSubspaceUpdateCoeff A (b - A.toEuclideanLin xPrev) W L xPrev Z lam)) ≤
      irnRefinementObj A (b - A.toEuclideanLin xPrev) W L xPrev lam
        (Z.toEuclideanLin (y - yPrev)) :=
    hopt.2 ⟨y - yPrev, rfl⟩
  rw [irnRefinementObj_eq_irnWeightedObj_add, irnRefinementObj_eq_irnWeightedObj_add,
    map_sub, hy, hyPrev, add_sub_cancel] at hle
  exact hle

end IRNRefinement

/-! ### 3. Restarted IR-FGMRES and IR-FLSQR (Section 4.1, Algorithm 6 & eq. (16)) -/

section IRFKS
variable {m n s : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype s] [DecidableEq s]

/-- **Corrected projected thin-QR update objective**:
$\|T_k y - X_k^\top r_k\|_2^2 + \lambda \|R_k y + Q_k^\top \hat{x}_{k-1}\|_2^2$. -/
noncomputable def irProjectedUpdateObj {k i : ℕ} (T : Matrix (Fin k) (Fin i) ℝ)
    (X : Matrix m (Fin k) ℝ) (r : EuclideanSpace ℝ m)
    (Q : Matrix s (Fin i) ℝ) (R : Matrix (Fin i) (Fin i) ℝ) (xHat : EuclideanSpace ℝ s)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin i)) : ℝ :=
  ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin r‖ ^ 2 +
    lam * ‖R.toEuclideanLin y + Qᵀ.toEuclideanLin xHat‖ ^ 2

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `irProjectedUpdateObj`. -/
theorem irProjectedUpdateObj_def {k i : ℕ} (T : Matrix (Fin k) (Fin i) ℝ)
    (X : Matrix m (Fin k) ℝ) (r : EuclideanSpace ℝ m)
    (Q : Matrix s (Fin i) ℝ) (R : Matrix (Fin i) (Fin i) ℝ) (xHat : EuclideanSpace ℝ s)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin i)) :
    irProjectedUpdateObj T X r Q R xHat lam y =
      ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin r‖ ^ 2 +
        lam * ‖R.toEuclideanLin y + Qᵀ.toEuclideanLin xHat‖ ^ 2 := rfl

/-- **Literal minus-sign projected objective**:
$\|T_k y - X_k^\top r_k\|_2^2 + \lambda \|R_k y - Q_k^\top \hat{x}_{k-1}\|_2^2$. -/
noncomputable def irProjectedUpdateObjLiteralMinus {k i : ℕ} (T : Matrix (Fin k) (Fin i) ℝ)
    (X : Matrix m (Fin k) ℝ) (r : EuclideanSpace ℝ m)
    (Q : Matrix s (Fin i) ℝ) (R : Matrix (Fin i) (Fin i) ℝ) (xHat : EuclideanSpace ℝ s)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin i)) : ℝ :=
  ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin r‖ ^ 2 +
    lam * ‖R.toEuclideanLin y - Qᵀ.toEuclideanLin xHat‖ ^ 2

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `irProjectedUpdateObjLiteralMinus`. -/
theorem irProjectedUpdateObjLiteralMinus_def {k i : ℕ} (T : Matrix (Fin k) (Fin i) ℝ)
    (X : Matrix m (Fin k) ℝ) (r : EuclideanSpace ℝ m)
    (Q : Matrix s (Fin i) ℝ) (R : Matrix (Fin i) (Fin i) ℝ) (xHat : EuclideanSpace ℝ s)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin i)) :
    irProjectedUpdateObjLiteralMinus T X r Q R xHat lam y =
      ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin r‖ ^ 2 +
        lam * ‖R.toEuclideanLin y - Qᵀ.toEuclideanLin xHat‖ ^ 2 := rfl

private lemma pythagorean_unitaryCols_residual_sq {i : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I (Fin i) ℝ} (hQ : Q.IsUnitaryCols) (u : EuclideanSpace ℝ (Fin i))
    (v : EuclideanSpace ℝ I) :
    ‖Q.toEuclideanLin u + v‖ ^ 2 =
      ‖u + Qᵀ.toEuclideanLin v‖ ^ 2 + ‖v - Q.toEuclideanLin (Qᵀ.toEuclideanLin v)‖ ^ 2 := by
  let proj : EuclideanSpace ℝ I := Q.toEuclideanLin (Qᵀ.toEuclideanLin v)
  let perp : EuclideanSpace ℝ I := v - proj
  have hdecomp : Q.toEuclideanLin u + v = Q.toEuclideanLin (u + Qᵀ.toEuclideanLin v) + perp := by
    rw [map_add]; dsimp [perp, proj]; abel
  have horth : ⟪Q.toEuclideanLin (u + Qᵀ.toEuclideanLin v), perp⟫_ℝ = 0 := by
    have hadj := Q.toEuclideanLin_conjTranspose_eq_adjoint
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [← LinearMap.adjoint_inner_right]
    have hQperp : LinearMap.adjoint Q.toEuclideanLin perp = 0 := by
      rw [← hadj]
      dsimp [perp, proj]
      rw [map_sub]
      have hQQ : Qᵀ.toEuclideanLin (Q.toEuclideanLin (Qᵀ.toEuclideanLin v)) =
          Qᵀ.toEuclideanLin v := by
        have hcomp : (Qᵀ * Q).toEuclideanLin (Qᵀ.toEuclideanLin v) = Qᵀ.toEuclideanLin v := by
          have h1 := Matrix.isUnitaryCols_iff.mp hQ
          rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
          rw [h1, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
          LinearMap.comp_apply] using hcomp
      rw [hQQ, sub_self]
    rw [hQperp, inner_zero_right]
  rw [hdecomp, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth, ← sq, ← sq,
    hQ.norm_toEuclideanLin]

/-- **Sharp thin-QR projection theorem**: under $A Z = X T$, $X^\top X = I$,
$r \in \mathrm{range}(X)$, $W L Z = Q R$, $Q^\top Q = I$, and $\hat{x} = W L x_{\mathrm{prev}}$,
the projected residual and regularization terms satisfy exact Pythagorean identities and the
projected objective shares the exact same set of global minimizers as `irnRefinementObj`. -/
theorem irnRefinementObj_mulVec_eq_irProjectedUpdateObj_add {k i : ℕ}
    {A : Matrix m n ℝ} {Z : Matrix n (Fin i) ℝ} {X : Matrix m (Fin k) ℝ}
    {T : Matrix (Fin k) (Fin i) ℝ} {r : EuclideanSpace ℝ m}
    {W : Matrix s s ℝ} {L : Matrix s n ℝ}
    {Q : Matrix s (Fin i) ℝ} {R : Matrix (Fin i) (Fin i) ℝ}
    {xPrev : EuclideanSpace ℝ n} (lam : ℝ)
    (hAZ : A * Z = X * T) (hX : X.IsUnitaryCols) (hr : r ∈ LinearMap.range X.toEuclideanLin)
    (hQR : W * L * Z = Q * R) (hQ : Q.IsUnitaryCols)
    (y : EuclideanSpace ℝ (Fin i)) :
    let xHat := (W * L).toEuclideanLin xPrev
    ‖(A * Z).toEuclideanLin y - r‖ ^ 2 = ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin r‖ ^ 2 ∧
      ‖(W * L * Z).toEuclideanLin y + xHat‖ ^ 2 =
        ‖R.toEuclideanLin y + Qᵀ.toEuclideanLin xHat‖ ^ 2 +
          ‖xHat - Q.toEuclideanLin (Qᵀ.toEuclideanLin xHat)‖ ^ 2 ∧
      irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y) =
        irProjectedUpdateObj T X r Q R xHat lam y +
          lam * ‖xHat - Q.toEuclideanLin (Qᵀ.toEuclideanLin xHat)‖ ^ 2 := by
  intro xHat
  rcases hr with ⟨z, hz⟩
  have hXr : Xᵀ.toEuclideanLin r = z := by
    rw [← hz]
    have hcomp : (Xᵀ * X).toEuclideanLin z = z := by
      have h1 := Matrix.isUnitaryCols_iff.mp hX
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
      rw [h1, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  have h1 : ‖(A * Z).toEuclideanLin y - r‖ ^ 2 =
      ‖T.toEuclideanLin y - Xᵀ.toEuclideanLin r‖ ^ 2 := by
    have hcomp : (A * Z).toEuclideanLin y = X.toEuclideanLin (T.toEuclideanLin y) := by
      rw [hAZ]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hXr, ← hz]
    change ‖X.toEuclideanLin (T.toEuclideanLin y) - X.toEuclideanLin z‖ ^ 2 =
      ‖T.toEuclideanLin y - z‖ ^ 2
    rw [← map_sub, hX.norm_toEuclideanLin]
  have h2 : ‖(W * L * Z).toEuclideanLin y + xHat‖ ^ 2 =
      ‖R.toEuclideanLin y + Qᵀ.toEuclideanLin xHat‖ ^ 2 +
        ‖xHat - Q.toEuclideanLin (Qᵀ.toEuclideanLin xHat)‖ ^ 2 := by
    have hcomp : (W * L * Z).toEuclideanLin y = Q.toEuclideanLin (R.toEuclideanLin y) := by
      rw [hQR]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp]; exact pythagorean_unitaryCols_residual_sq hQ (R.toEuclideanLin y) xHat
  refine ⟨h1, h2, ?_⟩
  rw [irnRefinementObj_def, irProjectedUpdateObj_def]
  have hAZy : A.toEuclideanLin (Z.toEuclideanLin y) = (A * Z).toEuclideanLin y := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hWLZy : (W * L).toEuclideanLin (Z.toEuclideanLin y) = (W * L * Z).toEuclideanLin y := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hAZy, hWLZy, h1, h2]; ring

/-- **Minimizer equivalence for thin-QR projection**: under the hypotheses of
`irnRefinementObj_mulVec_eq_irProjectedUpdateObj_add`, $y^\star$ globally minimizes
$y \mapsto \mathrm{irnRefinementObj}(Z y)$ if and only if it globally minimizes
`irProjectedUpdateObj T X r Q R xHat lam`. -/
theorem isLeast_irProjectedUpdateObj_iff {k i : ℕ}
    {A : Matrix m n ℝ} {Z : Matrix n (Fin i) ℝ} {X : Matrix m (Fin k) ℝ}
    {T : Matrix (Fin k) (Fin i) ℝ} {r : EuclideanSpace ℝ m}
    {W : Matrix s s ℝ} {L : Matrix s n ℝ}
    {Q : Matrix s (Fin i) ℝ} {R : Matrix (Fin i) (Fin i) ℝ}
    {xPrev : EuclideanSpace ℝ n} (lam : ℝ)
    (hAZ : A * Z = X * T) (hX : X.IsUnitaryCols) (hr : r ∈ LinearMap.range X.toEuclideanLin)
    (hQR : W * L * Z = Q * R) (hQ : Q.IsUnitaryCols)
    (yStar : EuclideanSpace ℝ (Fin i)) :
    IsLeast (Set.range fun y ↦ irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y))
        (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yStar)) ↔
      IsLeast (Set.range (irProjectedUpdateObj T X r Q R ((W * L).toEuclideanLin xPrev) lam))
        (irProjectedUpdateObj T X r Q R ((W * L).toEuclideanLin xPrev) lam yStar) := by
  let c := lam * ‖(W * L).toEuclideanLin xPrev -
    Q.toEuclideanLin (Qᵀ.toEuclideanLin ((W * L).toEuclideanLin xPrev))‖ ^ 2
  have hfun : ∀ y, irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y) =
      irProjectedUpdateObj T X r Q R ((W * L).toEuclideanLin xPrev) lam y + c := fun y ↦
    (irnRefinementObj_mulVec_eq_irProjectedUpdateObj_add lam hAZ hX hr hQR hQ y).2.2
  constructor
  · rintro ⟨-, hmin⟩
    refine ⟨⟨yStar, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := hmin ⟨y, rfl⟩
    dsimp only at hy; rw [hfun yStar, hfun y] at hy; linarith
  · rintro ⟨-, hmin⟩
    refine ⟨⟨yStar, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy := hmin ⟨y, rfl⟩
    dsimp only; rw [hfun yStar, hfun y]; linarith

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s] in
/-- **Verified Discrepancy Witness (minus sign vs. stacked refinement)**: on `Fin 2` ($i = 1$)
with $A = L = W = I_2$, $\lambda = 1$, $x_{\mathrm{prev}} = e_0$, $r = e_0$, and $Z = Q = [e_0]$,
all standing hypotheses of the thin-QR projection hold, yet `0` is the unique global minimizer of
`irnRefinementObj` (and `irProjectedUpdateObj`), whereas `EuclideanSpace.single 0 1` ($\ne 0$) is
the unique global minimizer of the literal-minus functional `irProjectedUpdateObjLiteralMinus`. -/
theorem exists_irProjectedUpdateObj_literalMinus_ne_minimizer :
    ∃ (A L W : Matrix (Fin 2) (Fin 2) ℝ) (Z Q : Matrix (Fin 2) (Fin 1) ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 1) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (r xPrev : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      0 < lam ∧ A * Z = X * T ∧ X.IsUnitaryCols ∧ r ∈ LinearMap.range X.toEuclideanLin ∧
        W * L * Z = Q * R ∧ Q.IsUnitaryCols ∧
        (∃! yPlus : EuclideanSpace ℝ (Fin 1),
          IsLeast (Set.range fun y ↦ irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y))
            (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yPlus))) ∧
        (∀ yPlus,
          IsLeast (Set.range fun y ↦ irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin y))
            (irnRefinementObj A r W L xPrev lam (Z.toEuclideanLin yPlus)) → yPlus = 0) ∧
        (∃! yMinus : EuclideanSpace ℝ (Fin 1),
          IsLeast (Set.range (irProjectedUpdateObjLiteralMinus T X r Q R
            ((W * L).toEuclideanLin xPrev) lam))
            (irProjectedUpdateObjLiteralMinus T X r Q R
              ((W * L).toEuclideanLin xPrev) lam yMinus)) ∧
        (∀ yMinus,
          IsLeast (Set.range (irProjectedUpdateObjLiteralMinus T X r Q R
            ((W * L).toEuclideanLin xPrev) lam))
            (irProjectedUpdateObjLiteralMinus T X r Q R
              ((W * L).toEuclideanLin xPrev) lam yMinus) →
          yMinus = EuclideanSpace.single 0 1 ∧ yMinus ≠ 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let Z : Matrix (Fin 2) (Fin 1) ℝ := initUnitCol e0
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Z
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let T : Matrix (Fin 2) (Fin 1) ℝ := Z
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  have he0_ne : e0 ≠ 0 := by
    intro h0
    have h00 : e0.ofLp 0 = 0 := by simpa using congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [e0] at h00
  have hQ : Q.IsUnitaryCols := isUnitaryCols_initUnitCol he0_ne
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have hZe0 : ∀ y : EuclideanSpace ℝ (Fin 1), Z.toEuclideanLin y = y.ofLp 0 • e0 := fun y ↦ by
    apply WithLp.ofLp_injective 2; ext a
    change (∑ j : Fin 1, Z a j * y.ofLp j) = (y.ofLp 0 • e0).ofLp a
    rw [Fin.sum_univ_one]
    change initUnitCol e0 a 0 * y.ofLp 0 = (y.ofLp 0 • e0).ofLp a
    rw [initUnitCol_def, Matrix.of_apply]
    fin_cases a <;> simp [e0, he0_norm]
  have hQtr : Qᵀ.toEuclideanLin e0 = EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    simp [Q, Z, initUnitCol_def, e0, he0_norm]
  have hobj_plus : ∀ y : EuclideanSpace ℝ (Fin 1),
      irnRefinementObj A e0 W L e0 1 (Z.toEuclideanLin y) =
        (y.ofLp 0 - 1) ^ 2 + (y.ofLp 0 + 1) ^ 2 := fun y ↦ by
    rw [irnRefinementObj_def]
    simp only [A, W, L, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply, one_mul,
      hZe0 y]
    have hsm1 : y.ofLp 0 • e0 - e0 = (y.ofLp 0 - 1) • e0 := by rw [sub_smul, one_smul]
    have hsm2 : y.ofLp 0 • e0 + e0 = (y.ofLp 0 + 1) • e0 := by rw [add_smul, one_smul]
    rw [hsm1, hsm2, norm_smul, norm_smul, he0_norm, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hobj_minus : ∀ y : EuclideanSpace ℝ (Fin 1),
      irProjectedUpdateObjLiteralMinus T X e0 Q R ((W * L).toEuclideanLin e0) 1 y =
        2 * (y.ofLp 0 - 1) ^ 2 := fun y ↦ by
    rw [irProjectedUpdateObjLiteralMinus_def]
    simp only [T, X, R, W, L, Matrix.transpose_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply, one_mul]
    have hZe0' : (toLpLin 2 2 Z) y = y.ofLp 0 • e0 := hZe0 y
    have hQtr' : (toLpLin 2 2 Qᵀ) e0 = EuclideanSpace.single 0 1 := hQtr
    have hsm : y.ofLp 0 • e0 - e0 = (y.ofLp 0 - 1) • e0 := by rw [sub_smul, one_smul]
    rw [hZe0', hQtr', hsm, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hsub : ‖y - EuclideanSpace.single 0 1‖ ^ 2 = (y.ofLp 0 - 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ i : Fin 1, ‖(y - EuclideanSpace.single 0 1).ofLp i‖ ^ 2) = _
      rw [Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsub]; ring
  refine ⟨A, L, W, Z, Q, X, T, R, e0, e0, 1, zero_lt_one, by simp [A, X, T],
    Matrix.isUnitaryCols_one, ⟨e0, by simp [X, Matrix.toEuclideanLin]⟩,
    by simp [W, L, Q, R], hQ, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, ⟨⟨0, rfl⟩, ?_⟩, fun y hy ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩; dsimp only; rw [hobj_plus, hobj_plus]
      simp only [PiLp.zero_apply, zero_sub, zero_add, neg_sq, one_pow]
      nlinarith [sq_nonneg (y.ofLp 0)]
    · have hle := hy.2 ⟨0, rfl⟩; dsimp only at hle; rw [hobj_plus, hobj_plus] at hle
      simp only [PiLp.zero_apply, zero_sub, zero_add, neg_sq, one_pow] at hle
      have hy0_sq : y.ofLp 0 ^ 2 = 0 := by nlinarith [sq_nonneg (y.ofLp 0)]
      apply WithLp.ofLp_injective 2; ext a; fin_cases a; exact sq_eq_zero_iff.mp hy0_sq
  · intro yPlus hyPlus
    have hle := hyPlus.2 ⟨0, rfl⟩; dsimp only at hle; rw [hobj_plus, hobj_plus] at hle
    simp only [PiLp.zero_apply, zero_sub, zero_add, neg_sq, one_pow] at hle
    have hy0_sq : yPlus.ofLp 0 ^ 2 = 0 := by nlinarith [sq_nonneg (yPlus.ofLp 0)]
    apply WithLp.ofLp_injective 2; ext a; fin_cases a; exact sq_eq_zero_iff.mp hy0_sq
  · refine ⟨EuclideanSpace.single 0 1, ⟨⟨EuclideanSpace.single 0 1, rfl⟩, ?_⟩, fun y hy ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩; rw [hobj_minus, hobj_minus]; simp [sq_nonneg]
    · have hle := hy.2 ⟨EuclideanSpace.single 0 1, rfl⟩; rw [hobj_minus, hobj_minus] at hle
      simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
      have hy0_sq : (y.ofLp 0 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (y.ofLp 0 - 1)]
      have hy0 : y.ofLp 0 - 1 = 0 := sq_eq_zero_iff.mp hy0_sq
      apply WithLp.ofLp_injective 2; ext a; fin_cases a; simp [sub_eq_zero.mp hy0]
  · intro yMinus hyMinus
    have hle := hyMinus.2 ⟨EuclideanSpace.single 0 1, rfl⟩; rw [hobj_minus, hobj_minus] at hle
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hle
    have hy0_sq : (yMinus.ofLp 0 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (yMinus.ofLp 0 - 1)]
    have hy0 : yMinus.ofLp 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hy0_sq)
    have heq : yMinus = EuclideanSpace.single 0 1 := by
      apply WithLp.ofLp_injective 2; ext a; fin_cases a; simp [hy0]
    refine ⟨heq, fun h0 ↦ ?_⟩
    have h1 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_arg WithLp.ofLp (heq.symm.trans h0)) 0
    exact one_ne_zero h1

/-- Inner-loop state of Restarted IR-FGMRES (Arnoldi branch) at cycle depth `i`. -/
structure IRFGMRESState (n : Type*) (i : ℕ) where
  /-- Current flexible Arnoldi search-direction basis $Z_i \in \mathbb{R}^{n \times i}$. -/
  Z : Matrix n (Fin i) ℝ
  /-- Current rectangular upper-Hessenberg matrix $H_{i + 1} \in \mathbb{R}^{(i + 1) \times i}$. -/
  H : Matrix (Fin (i + 1)) (Fin i) ℝ
  /-- Current orthonormal Arnoldi basis $V_{i + 1} \in \mathbb{R}^{n \times (i + 1)}$. -/
  V : Matrix n (Fin (i + 1)) ℝ
  /-- Current diagonal smoothed IRN weight matrix $W_k \in \mathbb{R}^{n \times n}$. -/
  W : Matrix n n ℝ
  /-- Current approximate solution $x_k \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ n

/-- Initial state of IR-FGMRES: $W_1 = I_n$, $Z_0 = []$, $H_0 = []$,
$V_1 = [r_0 / \|r_0\|_2]$. -/
noncomputable def irFgmresInit (A : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n) :
    IRFGMRESState n 0 :=
  { Z := 0, H := 0, V := initUnitCol (b - A.toEuclideanLin x₀), W := 1, x := x₀ }

omit [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- Definitional expansion of `irFgmresInit`. -/
theorem irFgmresInit_def (A : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n) :
    irFgmresInit A b x₀ =
      { Z := 0, H := 0, V := initUnitCol (b - A.toEuclideanLin x₀), W := 1, x := x₀ } := rfl

/-- Restart reset of IR-FGMRES preserving current weights $W$ and iterate $x$, reinitializing
the Krylov subspace at $V_1 = [r_k / \|r_k\|_2]$. -/
noncomputable def irFgmresRestart {i : ℕ} (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (st : IRFGMRESState n i) : IRFGMRESState n 0 :=
  { Z := 0, H := 0, V := initUnitCol (b - A.toEuclideanLin st.x), W := st.W, x := st.x }

/-- One inner iteration of IR-FGMRES (Arnoldi branch): expands $(Z, V, H)$ via
`stepFA`, computes $y_i$ via `irnSubspaceUpdateCoeff` / `irnSubspaceUpdate`, and updates weights
via `irnSmoothWeightMatrix`. -/
noncomputable def irFgmresStep {i : ℕ} (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) (lam p tau : ℝ)
    (st : IRFGMRESState n i) : IRFGMRESState n (i + 1) :=
  let (z_i, h_i, v_next) := stepFA A st.V (st.W * L) (Nat.succ_pos i)
  let Z' := appendCol st.Z z_i
  let H' := extendRectHessenberg st.H h_i
  let V' := appendCol st.V v_next
  let x' := irnSubspaceUpdate A b st.W L st.x Z' lam
  { Z := Z', H := H', V := V', W := irnSmoothWeightMatrix p tau (L.toEuclideanLin x'), x := x' }

private lemma range_le_range_appendCol {p : Type*} {k : ℕ}
    (V : Matrix p (Fin k) ℝ) (v : EuclideanSpace ℝ p) :
    LinearMap.range V.toEuclideanLin ≤ LinearMap.range (appendCol V v).toEuclideanLin := by
  rintro _ ⟨c, rfl⟩
  refine ⟨WithLp.toLp 2 (Fin.lastCases 0 c.ofLp), ?_⟩
  apply WithLp.ofLp_injective 2; ext a
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_castSucc]

omit [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- Base `IsFlexibleArnoldi` and residual containment for `irFgmresInit` when $b - A x_0 \ne 0$. -/
theorem irFgmresInit_invariant (A : Matrix n n ℝ) {b x₀ : EuclideanSpace ℝ n}
    (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) :
    A.IsFlexibleArnoldi (irFgmresInit A b x₀).Z (irFgmresInit A b x₀).V
        (irFgmresInit A b x₀).H ∧
      b - A.toEuclideanLin (irFgmresInit A b x₀).x ∈
        LinearMap.range (irFgmresInit A b x₀).V.toEuclideanLin := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isFlexibleArnoldi_iff]
    refine ⟨isUnitaryCols_initUnitCol hr₀, ?_, ?_⟩
    · rw [Matrix.isRectUpperHessenberg_iff]; intro _ j; exact Fin.elim0 j
    · ext _ j; exact Fin.elim0 j
  · refine ⟨‖b - A.toEuclideanLin x₀‖ • EuclideanSpace.single 0 1, ?_⟩
    rw [map_smul]; exact smul_toEuclideanLin_initUnitCol_single_zero hr₀

omit [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- At $x_0 = 0$, the initial IR-FGMRES iterate trivially lies in `range Z_0`. -/
theorem irFgmresInit_zero_mem_range (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) :
    (irFgmresInit A b 0).x ∈ LinearMap.range (irFgmresInit A b 0).Z.toEuclideanLin := by
  change (0 : EuclideanSpace ℝ n) ∈ LinearMap.range _; exact Submodule.zero_mem _

omit [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- Base `IsFlexibleArnoldi` and residual containment for `irFgmresRestart` when
$b - A x_{\mathrm{st}} \ne 0$. -/
theorem irFgmresRestart_invariant {i : ℕ} (A : Matrix n n ℝ) {b : EuclideanSpace ℝ n}
    (st : IRFGMRESState n i) (hr : b - A.toEuclideanLin st.x ≠ 0) :
    A.IsFlexibleArnoldi (irFgmresRestart A b st).Z (irFgmresRestart A b st).V
        (irFgmresRestart A b st).H ∧
      b - A.toEuclideanLin (irFgmresRestart A b st).x ∈
        LinearMap.range (irFgmresRestart A b st).V.toEuclideanLin := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.isFlexibleArnoldi_iff]
    refine ⟨isUnitaryCols_initUnitCol hr, ?_, ?_⟩
    · rw [Matrix.isRectUpperHessenberg_iff]; intro _ j; exact Fin.elim0 j
    · ext _ j; exact Fin.elim0 j
  · refine ⟨‖b - A.toEuclideanLin st.x‖ • EuclideanSpace.single 0 1, ?_⟩
    rw [map_smul]; exact smul_toEuclideanLin_initUnitCol_single_zero hr

omit [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- **IR-FGMRES step invariant preservation**: preserves `IsFlexibleArnoldi`, inductive residual
containment `b - A x' ∈ range V'`, weighted Tikhonov descent
`irnWeightedObj A b st.W L lam x' ≤ irnWeightedObj A b st.W L lam st.x`, and unrestarted iterate
containment `st.x ∈ range Z → x' ∈ range Z'`. -/
theorem irFgmresStep_invariant {i : ℕ} (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p tau : ℝ)
    (st : IRFGMRESState n i) (hFA : A.IsFlexibleArnoldi st.Z st.V st.H)
    (hres : b - A.toEuclideanLin st.x ∈ LinearMap.range st.V.toEuclideanLin)
    (hbreak : stepFAH A st.V (st.W * L) (Nat.succ_pos i) (Fin.last (i + 1)) ≠ 0) :
    let st' := irFgmresStep A b L lam p tau st
    A.IsFlexibleArnoldi st'.Z st'.V st'.H ∧
      b - A.toEuclideanLin st'.x ∈ LinearMap.range st'.V.toEuclideanLin ∧
      irnWeightedObj A b st.W L lam st'.x ≤ irnWeightedObj A b st.W L lam st.x ∧
      (st.x ∈ LinearMap.range st.Z.toEuclideanLin →
        st'.x ∈ LinearMap.range st'.Z.toEuclideanLin) := by
  intro st'
  have hFA' : A.IsFlexibleArnoldi st'.Z st'.V st'.H :=
    isFlexibleArnoldi_stepFA hFA (st.W * L) hbreak
  have hres' : b - A.toEuclideanLin st'.x ∈ LinearMap.range st'.V.toEuclideanLin := by
    let y := irnSubspaceUpdateCoeff A (b - A.toEuclideanLin st.x) st.W L st.x st'.Z lam
    have hsplit : b - A.toEuclideanLin st'.x =
        (b - A.toEuclideanLin st.x) - A.toEuclideanLin (st'.Z.toEuclideanLin y) := by
      dsimp [st', irFgmresStep, irnSubspaceUpdate, y]; rw [map_add]; abel
    have hsub1 : b - A.toEuclideanLin st.x ∈ LinearMap.range st'.V.toEuclideanLin :=
      range_le_range_appendCol st.V _ hres
    have hsub2 : A.toEuclideanLin (st'.Z.toEuclideanLin y) ∈
        LinearMap.range st'.V.toEuclideanLin := by
      have hAZ : (A * st'.Z).toEuclideanLin y = (st'.V * st'.H).toEuclideanLin y := by
        rw [(Matrix.isFlexibleArnoldi_iff.mp hFA').2.2]
      have hlin : A.toEuclideanLin (st'.Z.toEuclideanLin y) =
          st'.V.toEuclideanLin (st'.H.toEuclideanLin y) := by
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hAZ
      rw [hlin]; exact ⟨_, rfl⟩
    rw [hsplit]; exact Submodule.sub_mem _ hsub1 hsub2
  refine ⟨hFA', hres', irnWeightedObj_irnSubspaceUpdate_le_self A b st.W L st.x st'.Z hlam,
    fun hx ↦ Submodule.add_mem _ (range_le_range_appendCol st.Z _ hx) ⟨_, rfl⟩⟩

/-- Inner-loop state of Restarted IR-FLSQR (Golub–Kahan branch) at cycle depth `i`. -/
structure IRFLSQRState (m n : Type*) (i : ℕ) where
  /-- Current flexible Golub–Kahan search-direction basis $Z_i \in \mathbb{R}^{n \times i}$. -/
  Z : Matrix n (Fin i) ℝ
  /-- Current upper-triangular matrix $S_i \in \mathbb{R}^{i \times i}$. -/
  S : Matrix (Fin i) (Fin i) ℝ
  /-- Current orthonormal right basis $V_i \in \mathbb{R}^{n \times i}$. -/
  V : Matrix n (Fin i) ℝ
  /-- Current orthonormal left basis $U_{i + 1} \in \mathbb{R}^{m \times (i + 1)}$. -/
  U : Matrix m (Fin (i + 1)) ℝ
  /-- Current rectangular upper-Hessenberg matrix $M_{i + 1} \in \mathbb{R}^{(i + 1) \times i}$. -/
  M : Matrix (Fin (i + 1)) (Fin i) ℝ
  /-- Current diagonal smoothed IRN weight matrix $W_k \in \mathbb{R}^{n \times n}$. -/
  W : Matrix n n ℝ
  /-- Current approximate solution $x_k \in \mathbb{R}^n$. -/
  x : EuclideanSpace ℝ n

/-- Initial state of IR-FLSQR: $W_1 = I_n$, $Z_0 = []$, $S_0 = []$, $V_0 = []$, $M_0 = []$,
$U_1 = [r_0 / \|r_0\|_2]$. -/
noncomputable def irFlsqrInit (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x₀ : EuclideanSpace ℝ n) : IRFLSQRState m n 0 :=
  { Z := 0, S := 0, V := 0, U := initUnitCol (b - A.toEuclideanLin x₀), W := 1, M := 0,
    x := x₀ }

/-- Restart reset of IR-FLSQR preserving current weights $W$ and iterate $x$, reinitializing
the Golub–Kahan subspace at $U_1 = [r_k / \|r_k\|_2]$. -/
noncomputable def irFlsqrRestart {i : ℕ} (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (st : IRFLSQRState m n i) : IRFLSQRState m n 0 :=
  { Z := 0, S := 0, V := 0, U := initUnitCol (b - A.toEuclideanLin st.x), M := 0,
    W := st.W, x := st.x }

/-- One inner iteration of IR-FLSQR (Golub–Kahan branch): expands $(Z, S, V, U, M)$ via
`stepFGK`, computes $y_i$ via `irnSubspaceUpdateCoeff` / `irnSubspaceUpdate`, and updates weights
via `irnSmoothWeightMatrix`. -/
noncomputable def irFlsqrStep {i : ℕ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (st : IRFLSQRState m n i) : IRFLSQRState m n (i + 1) :=
  let (z_i, s_i, v_i, m_i, u_next) := stepFGK A st.U st.V (st.W * L)
  let Z' := appendCol st.Z z_i
  let S' := extendUpperTriangular st.S s_i
  let V' := appendCol st.V v_i
  let U' := appendCol st.U u_next
  let M' := extendRectHessenberg st.M m_i
  let x' := irnSubspaceUpdate A b st.W L st.x Z' lam
  { Z := Z', S := S', V := V', U := U', M := M',
    W := irnSmoothWeightMatrix p tau (L.toEuclideanLin x'), x := x' }

omit [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- Base `IsPartialFlexibleGolubKahan` and residual containment for `irFlsqrInit` when
$b - A x_0 \ne 0$. -/
theorem irFlsqrInit_invariant (A : Matrix m n ℝ) {b : EuclideanSpace ℝ m}
    {x₀ : EuclideanSpace ℝ n} (hr₀ : b - A.toEuclideanLin x₀ ≠ 0) :
    IsPartialFlexibleGolubKahan A (irFlsqrInit A b x₀).Z (irFlsqrInit A b x₀).U
        (irFlsqrInit A b x₀).M (irFlsqrInit A b x₀).V (irFlsqrInit A b x₀).S ∧
      b - A.toEuclideanLin (irFlsqrInit A b x₀).x ∈
        LinearMap.range (irFlsqrInit A b x₀).U.toEuclideanLin := by
  refine ⟨isPartialFlexibleGolubKahan_zero A hr₀,
    ⟨‖b - A.toEuclideanLin x₀‖ • EuclideanSpace.single 0 1, ?_⟩⟩
  rw [map_smul]; exact smul_toEuclideanLin_initUnitCol_single_zero hr₀

omit [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- At $x_0 = 0$, the initial IR-FLSQR iterate trivially lies in `range Z_0`. -/
theorem irFlsqrInit_zero_mem_range (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    (irFlsqrInit A b 0).x ∈ LinearMap.range (irFlsqrInit A b 0).Z.toEuclideanLin := by
  change (0 : EuclideanSpace ℝ n) ∈ LinearMap.range _; exact Submodule.zero_mem _

omit [DecidableEq m] [Fintype s] [DecidableEq s] in
/-- Base `IsPartialFlexibleGolubKahan` and residual containment for `irFlsqrRestart` when
$b - A x_{\mathrm{st}} \ne 0$. -/
theorem irFlsqrRestart_invariant {i : ℕ} (A : Matrix m n ℝ) {b : EuclideanSpace ℝ m}
    (st : IRFLSQRState m n i) (hr : b - A.toEuclideanLin st.x ≠ 0) :
    IsPartialFlexibleGolubKahan A (irFlsqrRestart A b st).Z (irFlsqrRestart A b st).U
        (irFlsqrRestart A b st).M (irFlsqrRestart A b st).V (irFlsqrRestart A b st).S ∧
      b - A.toEuclideanLin (irFlsqrRestart A b st).x ∈
        LinearMap.range (irFlsqrRestart A b st).U.toEuclideanLin := by
  refine ⟨isPartialFlexibleGolubKahan_zero A hr,
    ⟨‖b - A.toEuclideanLin st.x‖ • EuclideanSpace.single 0 1, ?_⟩⟩
  rw [map_smul]; exact smul_toEuclideanLin_initUnitCol_single_zero hr

omit [Fintype s] [DecidableEq s] in
/-- **IR-FLSQR step invariant preservation**: preserves `IsPartialFlexibleGolubKahan`, inductive
residual containment `b - A x' ∈ range U'`, weighted Tikhonov descent
`irnWeightedObj A b st.W L lam x' ≤ irnWeightedObj A b st.W L lam st.x`, and unrestarted iterate
containment `st.x ∈ range Z → x' ∈ range Z'`. -/
theorem irFlsqrStep_invariant {i : ℕ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (p tau : ℝ) (st : IRFLSQRState m n i)
    (hP : IsPartialFlexibleGolubKahan A st.Z st.U st.M st.V st.S)
    (hres : b - A.toEuclideanLin st.x ∈ LinearMap.range st.U.toEuclideanLin)
    (hSbreak : stepFGKS A st.U st.V (Fin.last i) ≠ 0)
    (hMbreak : stepFGKM A st.U st.V (st.W * L) (Fin.last (i + 1)) ≠ 0) :
    let st' := irFlsqrStep A b L lam p tau st
    IsPartialFlexibleGolubKahan A st'.Z st'.U st'.M st'.V st'.S ∧
      b - A.toEuclideanLin st'.x ∈ LinearMap.range st'.U.toEuclideanLin ∧
      irnWeightedObj A b st.W L lam st'.x ≤ irnWeightedObj A b st.W L lam st.x ∧
      (st.x ∈ LinearMap.range st.Z.toEuclideanLin →
        st'.x ∈ LinearMap.range st'.Z.toEuclideanLin) := by
  intro st'
  have hP' : IsPartialFlexibleGolubKahan A st'.Z st'.U st'.M st'.V st'.S :=
    isPartialFlexibleGolubKahan_stepFGK hP (st.W * L) hSbreak hMbreak
  have hres' : b - A.toEuclideanLin st'.x ∈ LinearMap.range st'.U.toEuclideanLin := by
    let y := irnSubspaceUpdateCoeff A (b - A.toEuclideanLin st.x) st.W L st.x st'.Z lam
    have hsplit : b - A.toEuclideanLin st'.x =
        (b - A.toEuclideanLin st.x) - A.toEuclideanLin (st'.Z.toEuclideanLin y) := by
      dsimp [st', irFlsqrStep, irnSubspaceUpdate, y]; rw [map_add]; abel
    have hsub1 : b - A.toEuclideanLin st.x ∈ LinearMap.range st'.U.toEuclideanLin :=
      range_le_range_appendCol st.U _ hres
    have hsub2 : A.toEuclideanLin (st'.Z.toEuclideanLin y) ∈
        LinearMap.range st'.U.toEuclideanLin := by
      have hAZ : (A * st'.Z).toEuclideanLin y = (st'.U * st'.M).toEuclideanLin y := by
        rw [hP'.2.2.2.2.1]
      have hlin : A.toEuclideanLin (st'.Z.toEuclideanLin y) =
          st'.U.toEuclideanLin (st'.M.toEuclideanLin y) := by
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hAZ
      rw [hlin]; exact ⟨_, rfl⟩
    rw [hsplit]; exact Submodule.sub_mem _ hsub1 hsub2
  refine ⟨hP', hres', irnWeightedObj_irnSubspaceUpdate_le_self A b st.W L st.x st'.Z hlam,
    fun hx ↦ Submodule.add_mem _ (range_le_range_appendCol st.Z _ hx) ⟨_, rfl⟩⟩

end IRFKS

/-! ### 4. Augmented FA/FGK & Corrected Solvers CIR-FGMRES / CIR-FLSQR (Section 4.2) -/

section CIRFKS
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Augmented Flexible Arnoldi decomposition**:
$A \bar{Z}_{k + 1} = \bar{V}_{k + 2} \bar{H}_{k + 2}$ with orthonormal columns $\bar{V}_{k + 2}$,
rectangular upper-Hessenberg $\bar{H}_{k + 2}$, normalized first column
$\bar{z}_0 = \|x_{\mathrm{restart}}\|_2^{-1} x_{\mathrm{restart}}$, and $\bar{H}_{1, 0} = 0$. -/
def IsAugmentedFlexibleArnoldi (A : Matrix n n ℝ) {k : ℕ}
    (ZBar : Matrix n (Fin (k + 1)) ℝ) (VBar : Matrix n (Fin (k + 2)) ℝ)
    (HBar : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ) (xRestart : EuclideanSpace ℝ n) : Prop :=
  A.IsFlexibleArnoldi ZBar VBar HBar ∧
    (fun j : n ↦ ZBar j 0) = (fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j) ∧
    HBar 1 0 = 0

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- Definitional expansion of `IsAugmentedFlexibleArnoldi`. -/
theorem isAugmentedFlexibleArnoldi_def (A : Matrix n n ℝ) {k : ℕ}
    (ZBar : Matrix n (Fin (k + 1)) ℝ) (VBar : Matrix n (Fin (k + 2)) ℝ)
    (HBar : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ) (xRestart : EuclideanSpace ℝ n) :
    IsAugmentedFlexibleArnoldi A ZBar VBar HBar xRestart ↔
      A.IsFlexibleArnoldi ZBar VBar HBar ∧
        (fun j : n ↦ ZBar j 0) = (fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j) ∧
        HBar 1 0 = 0 := by rfl

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
@[simp, grind =] theorem isAugmentedFlexibleArnoldi_iff {A : Matrix n n ℝ} {k : ℕ}
    {ZBar : Matrix n (Fin (k + 1)) ℝ} {VBar : Matrix n (Fin (k + 2)) ℝ}
    {HBar : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ} {xRestart : EuclideanSpace ℝ n} :
    IsAugmentedFlexibleArnoldi A ZBar VBar HBar xRestart ↔
      A.IsFlexibleArnoldi ZBar VBar HBar ∧
        (fun j : n ↦ ZBar j 0) = (fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j) ∧
        HBar 1 0 = 0 := by rfl

/-- **Augmented Flexible Golub–Kahan decomposition**:
partial FGK decomposition $(A, \bar{Z}_{k + 1}, \bar{U}_{k + 2}, \bar{M}_{k + 2}, \bar{V}_{k + 1},
\bar{S}_{k + 1})$ whose first column is $\bar{z}_0 = \|x_{\mathrm{restart}}\|_2^{-1}
x_{\mathrm{restart}}$ and with $\bar{M}_{1, 0} = 0$. -/
def IsAugmentedFlexibleGolubKahan (A : Matrix m n ℝ) {k : ℕ}
    (ZBar : Matrix n (Fin (k + 1)) ℝ) (UBar : Matrix m (Fin (k + 2)) ℝ)
    (MBar : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ) (VBar : Matrix n (Fin (k + 1)) ℝ)
    (SBar : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (xRestart : EuclideanSpace ℝ n) : Prop :=
  IsPartialFlexibleGolubKahan A ZBar UBar MBar VBar SBar ∧
    (fun j : n ↦ ZBar j 0) = (fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j) ∧
    MBar 1 0 = 0

omit [DecidableEq m] [DecidableEq n] in
/-- Definitional expansion of `IsAugmentedFlexibleGolubKahan`. -/
theorem isAugmentedFlexibleGolubKahan_def (A : Matrix m n ℝ) {k : ℕ}
    (ZBar : Matrix n (Fin (k + 1)) ℝ) (UBar : Matrix m (Fin (k + 2)) ℝ)
    (MBar : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ) (VBar : Matrix n (Fin (k + 1)) ℝ)
    (SBar : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (xRestart : EuclideanSpace ℝ n) :
    IsAugmentedFlexibleGolubKahan A ZBar UBar MBar VBar SBar xRestart ↔
      IsPartialFlexibleGolubKahan A ZBar UBar MBar VBar SBar ∧
        (fun j : n ↦ ZBar j 0) = (fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j) ∧
        MBar 1 0 = 0 := by rfl

omit [DecidableEq m] [DecidableEq n] in
@[simp, grind =] theorem isAugmentedFlexibleGolubKahan_iff {A : Matrix m n ℝ} {k : ℕ}
    {ZBar : Matrix n (Fin (k + 1)) ℝ} {UBar : Matrix m (Fin (k + 2)) ℝ}
    {MBar : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ} {VBar : Matrix n (Fin (k + 1)) ℝ}
    {SBar : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {xRestart : EuclideanSpace ℝ n} :
    IsAugmentedFlexibleGolubKahan A ZBar UBar MBar VBar SBar xRestart ↔
      IsPartialFlexibleGolubKahan A ZBar UBar MBar VBar SBar ∧
        (fun j : n ↦ ZBar j 0) = (fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j) ∧
        MBar 1 0 = 0 := by rfl

private lemma initUnitCol_apply {p : Type*} [Fintype p] (v : EuclideanSpace ℝ p) (i : p)
    (j : Fin 1) : initUnitCol v i j = (‖v‖⁻¹ • v).ofLp i := by rw [initUnitCol_def, Matrix.of_apply]

private lemma isUnitaryCols_appendCol_perp {p : Type*} [Fintype p] {q r : EuclideanSpace ℝ p}
    (hq : q ≠ 0) (hr : let v1 := ‖q‖⁻¹ • q; r - ⟪v1, r⟫_ℝ • v1 ≠ 0) :
    let v1 := ‖q‖⁻¹ • q; let rPerp := r - ⟪v1, r⟫_ℝ • v1
    (appendCol (initUnitCol q) (‖rPerp‖⁻¹ • rPerp)).IsUnitaryCols := by
  intro v1 rPerp
  refine (isUnitaryCols_appendCol_iff (initUnitCol q) (‖rPerp‖⁻¹ • rPerp)).mpr
    ⟨isUnitaryCols_initUnitCol hq, fun j ↦ ?_, norm_smul_inv_norm hr⟩
  fin_cases j
  have hv1_norm : ‖v1‖ = 1 := norm_smul_inv_norm hq
  have hv1_sq : ∑ i : p, v1.ofLp i * v1.ofLp i = 1 := by
    have hsq : ‖v1‖ ^ 2 = 1 := by rw [hv1_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [sq] using hsq
  have hv1_r : ∑ i : p, v1.ofLp i * r.ofLp i = ⟪v1, r⟫_ℝ := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
  have hdot : ∑ i : p, v1.ofLp i * rPerp.ofLp i = 0 := by
    simp only [rPerp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hmul : ∑ i : p, v1.ofLp i * (⟪v1, r⟫_ℝ * v1.ofLp i) =
        ⟪v1, r⟫_ℝ * ∑ i : p, v1.ofLp i * v1.ofLp i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hv1_r, hv1_sq, mul_one, sub_self]
  calc ∑ i : p, initUnitCol q i 0 * (‖rPerp‖⁻¹ • rPerp).ofLp i
      = ‖rPerp‖⁻¹ * ∑ i : p, v1.ofLp i * rPerp.ofLp i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [initUnitCol_apply]; simp only [v1, PiLp.smul_apply, smul_eq_mul]; ring
    _ = 0 := by rw [hdot, mul_zero]

private lemma mem_range_appendCol_initUnitCol {p : Type*} [Fintype p] {q r : EuclideanSpace ℝ p}
    (hr : let v1 := ‖q‖⁻¹ • q; r - ⟪v1, r⟫_ℝ • v1 ≠ 0) :
    let v1 := ‖q‖⁻¹ • q
    let rPerp := r - ⟪v1, r⟫_ℝ • v1
    r ∈ LinearMap.range (appendCol (initUnitCol q) (‖rPerp‖⁻¹ • rPerp)).toEuclideanLin := by
  intro v1 rPerp
  refine ⟨WithLp.toLp 2 ![⟪v1, r⟫_ℝ, ‖rPerp‖], ?_⟩
  apply WithLp.ofLp_injective 2; ext a
  have hrp : ‖rPerp‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  have ha0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have ha1 : (1 : Fin 2) = Fin.last 1 := rfl
  change appendCol (initUnitCol q) (‖rPerp‖⁻¹ • rPerp) a 0 * ⟪v1, r⟫_ℝ +
      appendCol (initUnitCol q) (‖rPerp‖⁻¹ • rPerp) a 1 * ‖rPerp‖ = r.ofLp a
  rw [ha0, appendCol_apply_castSucc, initUnitCol_apply, ha1, appendCol_apply_last]
  change v1.ofLp a * ⟪v1, r⟫_ℝ + (‖rPerp‖⁻¹ * rPerp.ofLp a) * ‖rPerp‖ = r.ofLp a
  rw [mul_assoc, mul_comm (rPerp.ofLp a) ‖rPerp‖, ← mul_assoc, inv_mul_cancel₀ hrp, one_mul]
  simp only [rPerp, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Constructive post-restart initializer for **CIR-FGMRES**: sets
$\bar{Z}_1 = [x_{\mathrm{prev}}/\|x_{\mathrm{prev}}\|]$, $q = A \bar{z}_1$,
$\bar{V}_2 = [q/\|q\|, r_\perp/\|r_\perp\|]$, $\bar{H}_1 = [\|q\|; 0]$, carrying over $W$ and
$x_{\mathrm{prev}}$. -/
noncomputable def cirFgmresRestartInit (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (xPrev : EuclideanSpace ℝ n) (WPrev : Matrix n n ℝ) : IRFGMRESState n 1 :=
  let zBar1 := initUnitCol xPrev
  let q := A.toEuclideanLin (WithLp.toLp 2 fun j ↦ zBar1 j 0)
  let v1 := ‖q‖⁻¹ • q
  let r := b - A.toEuclideanLin xPrev
  let rPerp := r - ⟪v1, r⟫_ℝ • v1
  { Z := zBar1, H := Matrix.of fun i _ ↦ if i = 0 then ‖q‖ else 0,
    V := appendCol (initUnitCol q) (‖rPerp‖⁻¹ • rPerp), W := WPrev, x := xPrev }

/-- One step of **CIR-FGMRES** after restart, advancing an augmented state
`IRFGMRESState n (k + 1)` to `IRFGMRESState n (k + 2)`. -/
noncomputable def cirFgmresStep {k : ℕ} (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) (lam p tau : ℝ)
    (st : IRFGMRESState n (k + 1)) : IRFGMRESState n (k + 2) :=
  irFgmresStep A b L lam p tau st

private lemma cir_q_eq {m' n' : Type*} [Fintype n'] [DecidableEq n']
    (A : Matrix m' n' ℝ) (xPrev : EuclideanSpace ℝ n') :
    A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0) =
      A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev) := by
  apply congrArg A.toEuclideanLin; apply WithLp.ofLp_injective 2; ext j
  exact initUnitCol_apply xPrev j 0

private lemma cir_mul_initUnitCol {m' n' : Type*} [Fintype n'] [DecidableEq n']
    (A : Matrix m' n' ℝ) (x : EuclideanSpace ℝ n') (i : m') (j : Fin 1) :
    (A * initUnitCol x) i j = (A.toEuclideanLin (‖x‖⁻¹ • x)).ofLp i := by
  fin_cases j
  change ∑ k : n', A i k * initUnitCol x k 0 = ∑ k : n', A i k * (‖x‖⁻¹ • x).ofLp k
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [initUnitCol_apply]

private lemma cir_appendCol_mul_hessenberg {m' : Type*} [Fintype m']
    (q v2 : EuclideanSpace ℝ m') (H : Matrix (Fin 2) (Fin 1) ℝ)
    (hq : q ≠ 0) (h0 : H 0 0 = ‖q‖) (h1 : H 1 0 = 0) (i : m') (j : Fin 1) :
    (appendCol (initUnitCol q) v2 * H) i j = q.ofLp i := by
  fin_cases j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have ha : appendCol (initUnitCol q) v2 i 0 = (‖q‖⁻¹ • q).ofLp i := by
    change appendCol (initUnitCol q) v2 i (0 : Fin 1).castSucc = _
    rw [appendCol_apply_castSucc, initUnitCol_apply]
  have hb : appendCol (initUnitCol q) v2 i 1 = v2.ofLp i := by
    change appendCol (initUnitCol q) v2 i (Fin.last 1) = v2.ofLp i; rw [appendCol_apply_last]
  have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  change (appendCol (initUnitCol q) v2 i 0) * (H 0 0) +
      (appendCol (initUnitCol q) v2 i 1) * (H 1 0) = q.ofLp i
  rw [ha, hb, h0, h1, mul_zero, add_zero]
  change (‖q‖⁻¹ * q.ofLp i) * ‖q‖ = q.ofLp i
  rw [mul_comm (‖q‖⁻¹) (q.ofLp i), mul_assoc, inv_mul_cancel₀ hnq, mul_one]

omit [Fintype m] [DecidableEq m] in
/-- **CIR-FGMRES restart initialization theorem**: under $x_{\mathrm{prev}} \ne 0$,
$A x_{\mathrm{prev}} \ne 0$, and $r_\perp \ne 0$, `cirFgmresRestartInit` establishes
`IsAugmentedFlexibleArnoldi`, residual containment $b - A x_{\mathrm{prev}} \in \mathrm{range} V_2$,
iterate containment $x_{\mathrm{prev}} \in \mathrm{range}(\bar{Z}_1)$, and preserves $W$ and
$x_{\mathrm{prev}}$. -/
theorem cirFgmresRestartInit_invariant (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    {xPrev : EuclideanSpace ℝ n} (WPrev : Matrix n n ℝ)
    (hx : xPrev ≠ 0) (hq : A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev) ≠ 0)
    (hrPerp : let q := A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev)
      let v1 := ‖q‖⁻¹ • q
      let r := b - A.toEuclideanLin xPrev
      r - ⟪v1, r⟫_ℝ • v1 ≠ 0) :
    let st := cirFgmresRestartInit A b xPrev WPrev
    IsAugmentedFlexibleArnoldi A st.Z st.V st.H xPrev ∧
      b - A.toEuclideanLin st.x ∈ LinearMap.range st.V.toEuclideanLin ∧
      st.x ∈ LinearMap.range st.Z.toEuclideanLin ∧
      st.W = WPrev ∧ st.x = xPrev := by
  intro st
  let q := A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev)
  have hq' := cir_q_eq A xPrev
  have hstZ : st.Z = initUnitCol xPrev := rfl
  have hstV : st.V =
      appendCol (initUnitCol q) (‖(b - A.toEuclideanLin xPrev) -
        ⟪‖q‖⁻¹ • q, b - A.toEuclideanLin xPrev⟫_ℝ • (‖q‖⁻¹ • q)‖⁻¹ •
        ((b - A.toEuclideanLin xPrev) -
          ⟪‖q‖⁻¹ • q, b - A.toEuclideanLin xPrev⟫_ℝ • (‖q‖⁻¹ • q))) := by
    change appendCol (initUnitCol (A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)))
      _ = _
    rw [hq']
  have hH0 : st.H 0 0 = ‖q‖ := by
    change (if (0 : Fin 2) = 0 then
      ‖A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)‖ else 0) = ‖q‖
    rw [ite_eq_left (by decide), hq']
  have hH1 : st.H 1 0 = 0 := by
    change (if (1 : Fin 2) = 0 then
      ‖A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)‖ else 0) = 0
    simp
  have hFA : A.IsFlexibleArnoldi st.Z st.V st.H := by
    rw [Matrix.isFlexibleArnoldi_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [hstV]; exact isUnitaryCols_appendCol_perp hq hrPerp
    · rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
    · ext i j
      rw [hstZ, cir_mul_initUnitCol A xPrev i j, hstV]
      exact (cir_appendCol_mul_hessenberg q _ st.H hq hH0 hH1 i j).symm
  refine ⟨⟨hFA, funext fun j ↦ initUnitCol_apply xPrev j 0, hH1⟩, ?_, ?_, rfl, rfl⟩
  · change b - A.toEuclideanLin xPrev ∈ LinearMap.range st.V.toEuclideanLin
    rw [hstV]; exact mem_range_appendCol_initUnitCol hrPerp
  · refine ⟨‖xPrev‖ • EuclideanSpace.single 0 1, ?_⟩
    rw [map_smul, hstZ]; exact smul_toEuclideanLin_initUnitCol_single_zero hx

omit [Fintype m] [DecidableEq m] in
/-- **CIR-FGMRES step invariant preservation**: preserves `IsAugmentedFlexibleArnoldi`, residual
containment, iterate containment in `range st'.Z`, weighted Tikhonov descent, AND global optimality
of `st'.x` over `LinearMap.range st'.Z.toEuclideanLin`. -/
theorem cirFgmresStep_invariant {k : ℕ} (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (p tau : ℝ)
    (st : IRFGMRESState n (k + 1)) (xRestart : EuclideanSpace ℝ n)
    (hAug : IsAugmentedFlexibleArnoldi A st.Z st.V st.H xRestart)
    (hres : b - A.toEuclideanLin st.x ∈ LinearMap.range st.V.toEuclideanLin)
    (hxmem : st.x ∈ LinearMap.range st.Z.toEuclideanLin)
    (hbreak : stepFAH A st.V (st.W * L) (Nat.succ_pos (k + 1)) (Fin.last (k + 2)) ≠ 0) :
    let st' := cirFgmresStep A b L lam p tau st
    IsAugmentedFlexibleArnoldi A st'.Z st'.V st'.H xRestart ∧
      b - A.toEuclideanLin st'.x ∈ LinearMap.range st'.V.toEuclideanLin ∧
      st'.x ∈ LinearMap.range st'.Z.toEuclideanLin ∧
      irnWeightedObj A b st.W L lam st'.x ≤ irnWeightedObj A b st.W L lam st.x ∧
      (∀ x ∈ LinearMap.range st'.Z.toEuclideanLin,
        irnWeightedObj A b st.W L lam st'.x ≤ irnWeightedObj A b st.W L lam x) := by
  intro st'
  rcases irFgmresStep_invariant A b L hlam p tau st hAug.1 hres hbreak with
    ⟨hFA', hres', hdesc, _⟩
  have hcol0 : (fun j : n ↦ st'.Z j 0) = fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j := by
    ext j
    have hj := congr_fun hAug.2.1 j
    change (appendCol st.Z _) j (0 : Fin (k + 1)).castSucc = (‖xRestart‖⁻¹ • xRestart).ofLp j
    rw [appendCol_apply_castSucc]; exact hj
  have hH10 : st'.H 1 0 = 0 := by
    change extendRectHessenberg st.H _ (1 : Fin (k + 2)).castSucc (0 : Fin (k + 1)).castSucc = 0
    rw [extendRectHessenberg_apply_castSucc_castSucc]; exact hAug.2.2
  have hx' : st.x ∈ LinearMap.range st'.Z.toEuclideanLin := range_le_range_appendCol st.Z _ hxmem
  have hlin_opt := isLeast_irnWeightedObj_range_of_mem_range A b st.W L st'.Z hlam hx'
  exact ⟨⟨hFA', hcol0, hH10⟩, hres', hlin_opt.1, hdesc, hlin_opt.2⟩

/-- Constructive post-restart initializer for **CIR-FLSQR**: sets
$\bar{Z}_1 = [x_{\mathrm{prev}}/\|x_{\mathrm{prev}}\|]$, $q = A \bar{z}_1$,
$\bar{u}_1 = \|q\|^{-1} q$, $\bar{U}_2 = [\bar{u}_1, r_\perp/\|r_\perp\|]$,
$\bar{M}_1 = [\|q\|; 0]$, $w_1 = A^\top \bar{u}_1$, $\bar{V}_1 = [w_1 / \|w_1\|]$, and
$\bar{S}_1 = [\|w_1\|]$, carrying over $W$ and $x_{\mathrm{prev}}$. -/
noncomputable def cirFlsqrRestartInit (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (xPrev : EuclideanSpace ℝ n) (WPrev : Matrix n n ℝ) : IRFLSQRState m n 1 :=
  let zBar1 := initUnitCol xPrev
  let q := A.toEuclideanLin (WithLp.toLp 2 fun j ↦ zBar1 j 0)
  let u1 := ‖q‖⁻¹ • q
  let r := b - A.toEuclideanLin xPrev
  let rPerp := r - ⟪u1, r⟫_ℝ • u1
  let w1 := Aᵀ.toEuclideanLin u1
  { Z := zBar1, S := Matrix.of fun _ _ ↦ ‖w1‖, V := initUnitCol w1,
    U := appendCol (initUnitCol q) (‖rPerp‖⁻¹ • rPerp),
    M := Matrix.of fun i _ ↦ if i = 0 then ‖q‖ else 0, W := WPrev, x := xPrev }

/-- One step of **CIR-FLSQR** after restart, advancing an augmented state
`IRFLSQRState m n (k + 1)` to `IRFLSQRState m n (k + 2)`. -/
noncomputable def cirFlsqrStep {k : ℕ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (st : IRFLSQRState m n (k + 1)) : IRFLSQRState m n (k + 2) :=
  irFlsqrStep A b L lam p tau st

/-- **CIR-FLSQR restart initialization theorem**: under $x_{\mathrm{prev}} \ne 0$,
$A x_{\mathrm{prev}} \ne 0$, and $r_\perp \ne 0$, `cirFlsqrRestartInit` establishes
`IsAugmentedFlexibleGolubKahan` (automatically verifying $w_1 = A^\top \bar{u}_1 \ne 0$), residual
containment $b - A x_{\mathrm{prev}} \in \mathrm{range}(\bar{U}_2)$, iterate containment
$x_{\mathrm{prev}} \in \mathrm{range}(\bar{Z}_1)$, and preserves $W$ and $x_{\mathrm{prev}}$. -/
theorem cirFlsqrRestartInit_invariant (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {xPrev : EuclideanSpace ℝ n} (WPrev : Matrix n n ℝ)
    (hx : xPrev ≠ 0) (hq : A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev) ≠ 0)
    (hrPerp : let q := A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev)
      let u1 := ‖q‖⁻¹ • q
      let r := b - A.toEuclideanLin xPrev
      r - ⟪u1, r⟫_ℝ • u1 ≠ 0) :
    let st := cirFlsqrRestartInit A b xPrev WPrev
    IsAugmentedFlexibleGolubKahan A st.Z st.U st.M st.V st.S xPrev ∧
      b - A.toEuclideanLin st.x ∈ LinearMap.range st.U.toEuclideanLin ∧
      st.x ∈ LinearMap.range st.Z.toEuclideanLin ∧
      st.W = WPrev ∧ st.x = xPrev := by
  intro st
  let q := A.toEuclideanLin (‖xPrev‖⁻¹ • xPrev)
  let u1 := ‖q‖⁻¹ • q
  let w1 := Aᵀ.toEuclideanLin u1
  have hq' := cir_q_eq A xPrev
  have hw1_ne : w1 ≠ 0 := by
    intro h0
    have hinner : ⟪w1, ‖xPrev‖⁻¹ • xPrev⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    have hadj := A.toEuclideanLin_conjTranspose_eq_adjoint
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    have hpos : ⟪w1, ‖xPrev‖⁻¹ • xPrev⟫_ℝ = ‖q‖ := by
      dsimp [w1]; rw [hadj, LinearMap.adjoint_inner_left]
      change ⟪u1, q⟫_ℝ = ‖q‖
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq), one_mul]
    exact hq (norm_eq_zero.mp (hpos.symm.trans hinner))
  have hstZ : st.Z = initUnitCol xPrev := rfl
  have hstV : st.V = initUnitCol w1 := by
    change initUnitCol (Aᵀ.toEuclideanLin (‖A.toEuclideanLin
      (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)‖⁻¹ •
      A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0))) = _
    rw [hq']
  have hstU : st.U =
      appendCol (initUnitCol q) (‖(b - A.toEuclideanLin xPrev) -
        ⟪‖q‖⁻¹ • q, b - A.toEuclideanLin xPrev⟫_ℝ • (‖q‖⁻¹ • q)‖⁻¹ •
        ((b - A.toEuclideanLin xPrev) -
          ⟪‖q‖⁻¹ • q, b - A.toEuclideanLin xPrev⟫_ℝ • (‖q‖⁻¹ • q))) := by
    change appendCol (initUnitCol (A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)))
      _ = _
    rw [hq']
  have hM0 : st.M 0 0 = ‖q‖ := by
    change (if (0 : Fin 2) = 0 then
      ‖A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)‖ else 0) = ‖q‖
    rw [ite_eq_left (by decide), hq']
  have hM1 : st.M 1 0 = 0 := by
    change (if (1 : Fin 2) = 0 then
      ‖A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)‖ else 0) = 0
    simp
  have hS0 : st.S 0 0 = ‖w1‖ := by
    change ‖Aᵀ.toEuclideanLin (‖A.toEuclideanLin
      (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0)‖⁻¹ •
      A.toEuclideanLin (WithLp.toLp 2 fun j ↦ initUnitCol xPrev j 0))‖ = ‖w1‖
    rw [hq']
  have hP : IsPartialFlexibleGolubKahan A st.Z st.U st.M st.V st.S := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstU]; exact isUnitaryCols_appendCol_perp hq hrPerp
    · rw [hstV]; exact isUnitaryCols_initUnitCol hw1_ne
    · rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
    · intro i j hij; fin_cases i; fin_cases j; omega
    · ext i j
      rw [hstZ, cir_mul_initUnitCol A xPrev i j, hstU]
      exact (cir_appendCol_mul_hessenberg q _ st.M hq hM0 hM1 i j).symm
    · ext i j
      fin_cases j
      have hAtU : (Aᵀ * st.U.firstCols) i 0 = w1.ofLp i := by
        rw [hstU, firstCols_appendCol, cir_mul_initUnitCol Aᵀ q i 0]
      have hVS : (st.V * st.S) i 0 = w1.ofLp i := by
        change (∑ j : Fin 1, st.V i j * st.S j 0) = w1.ofLp i
        rw [Fin.sum_univ_one, hstV, hS0, initUnitCol_apply]
        have hnw : ‖w1‖ ≠ 0 := norm_ne_zero_iff.mpr hw1_ne
        change (‖w1‖⁻¹ * w1.ofLp i) * ‖w1‖ = w1.ofLp i
        rw [mul_comm (‖w1‖⁻¹) (w1.ofLp i), mul_assoc, inv_mul_cancel₀ hnw, mul_one]
      exact hAtU.trans hVS.symm
  refine ⟨⟨hP, funext fun j ↦ initUnitCol_apply xPrev j 0, hM1⟩, ?_, ?_, rfl, rfl⟩
  · change b - A.toEuclideanLin xPrev ∈ LinearMap.range st.U.toEuclideanLin
    rw [hstU]; exact mem_range_appendCol_initUnitCol hrPerp
  · refine ⟨‖xPrev‖ • EuclideanSpace.single 0 1, ?_⟩
    rw [map_smul, hstZ]; exact smul_toEuclideanLin_initUnitCol_single_zero hx

/-- **CIR-FLSQR step invariant preservation**: preserves `IsAugmentedFlexibleGolubKahan`,
residual containment, iterate containment in `range st'.Z`, weighted Tikhonov descent, AND global
optimality of `st'.x` over `LinearMap.range st'.Z.toEuclideanLin`. -/
theorem cirFlsqrStep_invariant {k : ℕ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) (p tau : ℝ) (st : IRFLSQRState m n (k + 1))
    (xRestart : EuclideanSpace ℝ n)
    (hAug : IsAugmentedFlexibleGolubKahan A st.Z st.U st.M st.V st.S xRestart)
    (hres : b - A.toEuclideanLin st.x ∈ LinearMap.range st.U.toEuclideanLin)
    (hxmem : st.x ∈ LinearMap.range st.Z.toEuclideanLin)
    (hSbreak : stepFGKS A st.U st.V (Fin.last (k + 1)) ≠ 0)
    (hMbreak : stepFGKM A st.U st.V (st.W * L) (Fin.last (k + 2)) ≠ 0) :
    let st' := cirFlsqrStep A b L lam p tau st
    IsAugmentedFlexibleGolubKahan A st'.Z st'.U st'.M st'.V st'.S xRestart ∧
      b - A.toEuclideanLin st'.x ∈ LinearMap.range st'.U.toEuclideanLin ∧
      st'.x ∈ LinearMap.range st'.Z.toEuclideanLin ∧
      irnWeightedObj A b st.W L lam st'.x ≤ irnWeightedObj A b st.W L lam st.x ∧
      (∀ x ∈ LinearMap.range st'.Z.toEuclideanLin,
        irnWeightedObj A b st.W L lam st'.x ≤ irnWeightedObj A b st.W L lam x) := by
  intro st'
  rcases irFlsqrStep_invariant A b L hlam p tau st hAug.1 hres hSbreak hMbreak with
    ⟨hP', hres', hdesc, _⟩
  have hcol0 : (fun j : n ↦ st'.Z j 0) = fun j : n ↦ (‖xRestart‖⁻¹ • xRestart).ofLp j := by
    ext j
    have hj := congr_fun hAug.2.1 j
    change (appendCol st.Z _) j (0 : Fin (k + 1)).castSucc = (‖xRestart‖⁻¹ • xRestart).ofLp j
    rw [appendCol_apply_castSucc]; exact hj
  have hM10 : st'.M 1 0 = 0 := by
    change extendRectHessenberg st.M _ (1 : Fin (k + 2)).castSucc (0 : Fin (k + 1)).castSucc = 0
    rw [extendRectHessenberg_apply_castSucc_castSucc]; exact hAug.2.2
  have hx' : st.x ∈ LinearMap.range st'.Z.toEuclideanLin := range_le_range_appendCol st.Z _ hxmem
  have hlin_opt := isLeast_irnWeightedObj_range_of_mem_range A b st.W L st'.Z hlam hx'
  exact ⟨⟨hP', hcol0, hM10⟩, hres', hlin_opt.1, hdesc, hlin_opt.2⟩

end CIRFKS

end Papers.arxiv_2502_02303
