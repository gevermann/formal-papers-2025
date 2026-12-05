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

public import Papers.arxiv_2502_02303.RefinementSolvers
public import Papers.arxiv_2502_02303.SubspaceAnalysis

/-!
# Convergence Bridge and Concrete Solver Trajectories (`arXiv:2502.02303v1`)

Formalization under standard Lean axioms connecting the constructive refinement solvers
(`RefinementSolvers`) to the subspace majorization-minimization convergence theory
(`SubspaceAnalysis`) for Onisk and Sabaté Landman (`arXiv:2502.02303v1`):

1. **Unrestarted equivalence (`IR-FGMRES = IRW-FGMRES` and `IR-FLSQR = IRW-FLSQR`)**:
   `irFgmresStep_eq_irwFgmres` and `irFlsqrStep_eq_irwFlsqr`.
2. **Concrete state-machine executions & trajectories (`IR-FGMRES`, `IR-FLSQR`, `CIR-FGMRES`,
   `CIR-FLSQR`)**: explicit recursive execution of Algorithms 6, 7, and 8 over arbitrary restart
   schedules `restart : ℕ → Bool` (`irFgmresRun`, `irFlsqrRun`, `CIRFGMRESRunState`,
   `cirFgmresRun`, `CIRFLSQRRunState`, `cirFlsqrRun`), wiring `irFgmresInit`, `irFgmresRestart`,
   `cirFgmresRestartInit`, `irFlsqrInit`, `irFlsqrRestart`, `cirFlsqrRestartInit`, and step
   transitions, together with post-step-1 (`{x_k}_{k ≥ 1}`) trajectory predicates
   (`IsIRFGMRESTrajectory`, `IsIRFLSQRTrajectory`, `IsCIRFGMRESTrajectory`,
   `IsCIRFLSQRTrajectory`, `IsSquareSolverTrajectory`, `IsRectSolverTrajectory`) and concrete
   bridge theorems connecting every state-machine run to the convergence theorems.
3. **Solver-level Propositions 5.1, 5.2, 5.3, and 5.4**:
   monotonicity of `irnTrueSmoothedObj` (`irnTrueSmoothedObj_le_of_trajectory`,
   `irnTrueSmoothedObj_le_of_rectTrajectory`), convergence of objective values and vanishing
   successive objective differences (`exists_tendsto_irnTrueSmoothedObj_of_trajectory`,
   `exists_tendsto_irnTrueSmoothedObj_of_rectTrajectory`), uniform norm boundedness and
   Bolzano–Weierstrass subsequence convergence under $\lambda > 0$ and arbitrary restarts
   (`exists_subseq_tendsto_of_trajectory`, `exists_subseq_tendsto_of_rectTrajectory`), and
   concrete infinite unrestarted IR-FGMRES / IR-FLSQR convergence (`irFgmresUnrestartedState`,
   `irFlsqrUnrestartedState`, `tendsto_norm_sub_succ_of_irFgmres_unrestarted`,
   `tendsto_norm_sub_succ_of_irFlsqr_unrestarted`,
   `tendsto_irnTrueSmoothedObj_minimizer_of_irFgmres_unrestarted`,
   `tendsto_irnTrueSmoothedObj_minimizer_of_irFlsqr_unrestarted`) with zero continuation
   oracles.

## Main declarations

- `Papers.«arxiv-2502.02303».irFgmresStep_eq_irwFgmres`,
  `Papers.«arxiv-2502.02303».irFlsqrStep_eq_irwFlsqr`.
- `Papers.«arxiv-2502.02303».irFgmresRun`, `Papers.«arxiv-2502.02303».irFlsqrRun`,
  `Papers.«arxiv-2502.02303».CIRFGMRESRunState`, `Papers.«arxiv-2502.02303».cirFgmresRun`,
  `Papers.«arxiv-2502.02303».CIRFLSQRRunState`, `Papers.«arxiv-2502.02303».cirFlsqrRun`,
  `Papers.«arxiv-2502.02303».irFgmresUnrestartedState`,
  `Papers.«arxiv-2502.02303».irFlsqrUnrestartedState`.
- `Papers.«arxiv-2502.02303».IsIRFGMRESTrajectory`,
  `Papers.«arxiv-2502.02303».IsIRFLSQRTrajectory`,
  `Papers.«arxiv-2502.02303».IsCIRFGMRESTrajectory`,
  `Papers.«arxiv-2502.02303».IsCIRFLSQRTrajectory`,
  `Papers.«arxiv-2502.02303».IsSquareSolverTrajectory`,
  `Papers.«arxiv-2502.02303».IsRectSolverTrajectory`.
- `Papers.«arxiv-2502.02303».irnTrueSmoothedObj_le_of_trajectory`,
  `Papers.«arxiv-2502.02303».irnTrueSmoothedObj_le_of_rectTrajectory`,
  `Papers.«arxiv-2502.02303».exists_tendsto_irnTrueSmoothedObj_of_trajectory`,
  `Papers.«arxiv-2502.02303».exists_tendsto_irnTrueSmoothedObj_of_rectTrajectory`,
  `Papers.«arxiv-2502.02303».exists_subseq_tendsto_of_trajectory`,
  `Papers.«arxiv-2502.02303».exists_subseq_tendsto_of_rectTrajectory`,
  `Papers.«arxiv-2502.02303».tendsto_norm_sub_succ_of_irFgmres_unrestarted`,
  `Papers.«arxiv-2502.02303».tendsto_norm_sub_succ_of_irFlsqr_unrestarted`,
  `Papers.«arxiv-2502.02303».tendsto_irnTrueSmoothedObj_minimizer_of_irFgmres_unrestarted`,
  `Papers.«arxiv-2502.02303».tendsto_irnTrueSmoothedObj_minimizer_of_irFlsqr_unrestarted`.

## Source correspondence

- `main_final.tex`, Sections `\label{Sec-new-method}`
  (Algorithms 6, 7, 8) and `\label{sec:theory}` (Section 5, eqs. (23)–(26), Proposition
  `\label{prop1}`, Corollary 5.2, Proposition 5.3, Proposition 5.4).

-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_02303

/-! ### 1. Unrestarted equivalence: IR-FGMRES = IRW-FGMRES and IR-FLSQR = IRW-FLSQR -/

section UnrestartedEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma irw_minimize_range_of_eq {m' : Type*} [Fintype m']
    {k : ℕ} {A : Matrix m' n ℝ} {b : EuclideanSpace ℝ m'} {W L : Matrix n n ℝ}
    {Z : Matrix n (Fin (k + 1)) ℝ} {T : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ}
    {X : Matrix m' (Fin (k + 2)) ℝ} {lam : ℝ}
    (hAZ : A * Z = X * T) (hX : X.IsUnitaryCols) (hlam : 0 ≤ lam)
    (hb : b = ‖b‖ • X.toEuclideanLin (EuclideanSpace.single 0 1)) :
    let xIRW := projectedFKSIterate (0 : EuclideanSpace ℝ n) Z T ‖b‖ (W * L * Z) lam
    xIRW ∈ LinearMap.range Z.toEuclideanLin ∧
      ∀ y ∈ LinearMap.range Z.toEuclideanLin,
        irnWeightedObj A b W L lam xIRW ≤ irnWeightedObj A b W L lam y := by
  classical
  intro xIRW
  have hmem : xIRW ∈ LinearMap.range Z.toEuclideanLin := by
    dsimp [xIRW]; rw [projectedFKSIterate_def, zero_add]; exact ⟨_, rfl⟩
  refine ⟨hmem, ?_⟩
  rintro y ⟨c, rfl⟩
  have hobj : ∀ z : EuclideanSpace ℝ (Fin (k + 1)),
      irnWeightedObj A b W L lam (Z.toEuclideanLin z) =
        projectedFKSObj T ‖b‖ (W * L * Z) lam z := fun z ↦ by
    rw [irnWeightedObj_def, projectedFKSObj_def]
    have hcomp : (W * L).toEuclideanLin (Z.toEuclideanLin z) = (W * L * Z).toEuclideanLin z := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hres : ‖A.toEuclideanLin (Z.toEuclideanLin z) - b‖ ^ 2 =
        ‖T.toEuclideanLin z - ‖b‖ • EuclideanSpace.single 0 1‖ ^ 2 := by
      have hAZz : A.toEuclideanLin (Z.toEuclideanLin z) =
          X.toEuclideanLin (T.toEuclideanLin z) := by
        have h1 : (A * Z).toEuclideanLin z = (X * T).toEuclideanLin z := by rw [hAZ]
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h1
      have hX_single : X.toEuclideanLin (‖b‖ • EuclideanSpace.single 0 1) = b := by
        rw [map_smul, ← hb]
      have h_sub : A.toEuclideanLin (Z.toEuclideanLin z) - b =
          X.toEuclideanLin (T.toEuclideanLin z - ‖b‖ • EuclideanSpace.single 0 1) := by
        rw [hAZz, map_sub, hX_single]
      rw [h_sub, hX.norm_toEuclideanLin]
    rw [hcomp, hres]
  dsimp [xIRW]
  rw [projectedFKSIterate_def, zero_add, hobj, hobj]
  exact (isLeast_projectedFKSObj T ‖b‖ (W * L * Z) hlam).2 ⟨c, rfl⟩

private lemma range_le_range_appendCol_local {p : Type*} {k : ℕ}
    (Z : Matrix p (Fin k) ℝ) (z : EuclideanSpace ℝ p) :
    LinearMap.range Z.toEuclideanLin ≤ LinearMap.range (appendCol Z z).toEuclideanLin := by
  rintro _ ⟨c, rfl⟩
  refine ⟨WithLp.toLp 2 (Fin.lastCases 0 c.ofLp), ?_⟩
  apply WithLp.ofLp_injective 2; ext a
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Fin.sum_univ_castSucc, appendCol_apply_castSucc, appendCol_apply_last]
  simp

private lemma appendCol_col_zero_eq {p : Type*} {k : ℕ}
    (V : Matrix p (Fin (k + 1)) ℝ) (v : EuclideanSpace ℝ p) :
    (appendCol V v).toEuclideanLin (EuclideanSpace.single 0 1) =
      V.toEuclideanLin (EuclideanSpace.single 0 1) := by
  apply WithLp.ofLp_injective 2; ext a
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, WithLp.ofLp_toLp, Fin.sum_univ_castSucc,
    appendCol_apply_castSucc, appendCol_apply_last]
  simp

/-- **Unrestarted equivalence (`IR-FGMRES = IRW-FGMRES`)**: under the iterate-in-subspace
invariant, Flexible Arnoldi decomposition, initial residual alignment $b = \|b\|_2 V e_0$, no
lucky breakdown, $\lambda > 0$, and trivial kernel intersection $\ker(A) \cap \ker(W L) = \{0\}$,
one step of `irFgmresStep` produces the exact same iterate `.x` and weight matrix `.W` as
`faOuterStep` (IRW-FGMRES from $x_0 = 0$). -/
theorem irFgmresStep_eq_irwFgmres {i : ℕ} (A L : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) {lam p tau : ℝ} (hlam : 0 < lam)
    (st : IRFGMRESState n i)
    (hxmem : st.x ∈ LinearMap.range st.Z.toEuclideanLin)
    (hFA : A.IsFlexibleArnoldi st.Z st.V st.H)
    (hb : b = ‖b‖ • st.V.toEuclideanLin (EuclideanSpace.single 0 1))
    (hbreak : stepFAH A st.V (st.W * L) (Nat.succ_pos i) (Fin.last (i + 1)) ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (st.W * L).toEuclideanLin = ⊥) :
    let stIR := irFgmresStep A b L lam p tau st
    let stIRW := faOuterStep A L ‖b‖ (fun Z' W ↦ W * L * Z') lam
      (irnSmoothWeightMatrix p tau) 0 ⟨st.Z, st.H, st.V, st.W, st.x⟩
    stIR.x = stIRW.x ∧ stIR.W = stIRW.W := by
  intro stIR stIRW
  have hFA' : A.IsFlexibleArnoldi stIR.Z stIR.V stIR.H :=
    isFlexibleArnoldi_stepFA hFA (st.W * L) hbreak
  have hZ_eq : stIRW.Z = stIR.Z := rfl
  have hH_eq : stIRW.H = stIR.H := rfl
  have hb' : b = ‖b‖ • stIR.V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    have h1 : stIR.V.toEuclideanLin (EuclideanSpace.single 0 1) =
        st.V.toEuclideanLin (EuclideanSpace.single 0 1) :=
      appendCol_col_zero_eq st.V _
    rw [h1, ← hb]
  have hx' : st.x ∈ LinearMap.range stIR.Z.toEuclideanLin :=
    range_le_range_appendCol_local st.Z _ hxmem
  have hminIR := isLeast_irnWeightedObj_range_of_mem_range A b st.W L stIR.Z hlam.le hx'
  have hminIRW := irw_minimize_range_of_eq (Matrix.isFlexibleArnoldi_iff.mp hFA').2.2
    (Matrix.isFlexibleArnoldi_iff.mp hFA').1 hlam.le hb' (W := st.W) (L := L)
  obtain ⟨xStar, -, hx_uniq⟩ := existsUnique_isMinOn_irnWeightedObj_submodule A b st.W L
    (Or.inl ⟨hlam, hker⟩) (LinearMap.range stIR.Z.toEuclideanLin)
  have hxIR : stIR.x = xStar := hx_uniq stIR.x ⟨hminIR.1, hminIR.2⟩
  have hxIRW : stIRW.x = xStar := by
    change projectedFKSIterate 0 stIRW.Z stIRW.H ‖b‖ (st.W * L * stIRW.Z) lam = xStar
    rw [hZ_eq, hH_eq]
    exact hx_uniq _ hminIRW
  have hx_eq : stIR.x = stIRW.x := hxIR.trans hxIRW.symm
  refine ⟨hx_eq, ?_⟩
  change irnSmoothWeightMatrix p tau (L.toEuclideanLin stIR.x) =
    irnSmoothWeightMatrix p tau (L.toEuclideanLin stIRW.x)
  rw [hx_eq]

/-- **Unrestarted equivalence (`IR-FLSQR = IRW-FLSQR`)**: under the iterate-in-subspace invariant,
partial Flexible Golub–Kahan decomposition, initial residual alignment $b = \|b\|_2 U e_0$, no
breakdowns, $\lambda > 0$, and trivial kernel intersection $\ker(A) \cap \ker(W L) = \{0\}$, one
step of `irFlsqrStep` produces the exact same iterate `.x` and weight matrix `.W` as
`fgkOuterStep` (IRW-FLSQR from $x_0 = 0$). -/
theorem irFlsqrStep_eq_irwFlsqr {m : Type*} [Fintype m] [DecidableEq m] {i : ℕ}
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) {lam p tau : ℝ}
    (hlam : 0 < lam) (st : IRFLSQRState m n i)
    (hxmem : st.x ∈ LinearMap.range st.Z.toEuclideanLin)
    (hP : IsPartialFlexibleGolubKahan A st.Z st.U st.M st.V st.S)
    (hb : b = ‖b‖ • st.U.toEuclideanLin (EuclideanSpace.single 0 1))
    (hSbreak : stepFGKS A st.U st.V (Fin.last i) ≠ 0)
    (hMbreak : stepFGKM A st.U st.V (st.W * L) (Fin.last (i + 1)) ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (st.W * L).toEuclideanLin = ⊥) :
    let stIR := irFlsqrStep A b L lam p tau st
    let stIRW := fgkOuterStep A L ‖b‖ (fun Z' W ↦ W * L * Z') lam
      (irnSmoothWeightMatrix p tau) 0 ⟨st.Z, st.S, st.V, st.U, st.M, st.W, st.x⟩
    stIR.x = stIRW.x ∧ stIR.W = stIRW.W := by
  intro stIR stIRW
  have hP' : IsPartialFlexibleGolubKahan A stIR.Z stIR.U stIR.M stIR.V stIR.S :=
    isPartialFlexibleGolubKahan_stepFGK hP (st.W * L) hSbreak hMbreak
  have hZ_eq : stIRW.Z = stIR.Z := rfl
  have hM_eq : stIRW.M = stIR.M := rfl
  have hb' : b = ‖b‖ • stIR.U.toEuclideanLin (EuclideanSpace.single 0 1) := by
    have h1 : stIR.U.toEuclideanLin (EuclideanSpace.single 0 1) =
        st.U.toEuclideanLin (EuclideanSpace.single 0 1) :=
      appendCol_col_zero_eq st.U _
    rw [h1, ← hb]
  have hx' : st.x ∈ LinearMap.range stIR.Z.toEuclideanLin :=
    range_le_range_appendCol_local st.Z _ hxmem
  have hminIR := isLeast_irnWeightedObj_range_of_mem_range A b st.W L stIR.Z hlam.le hx'
  have hminIRW := irw_minimize_range_of_eq hP'.2.2.2.2.1 hP'.1 hlam.le hb'
    (W := st.W) (L := L)
  obtain ⟨xStar, -, hx_uniq⟩ := existsUnique_isMinOn_irnWeightedObj_submodule A b st.W L
    (Or.inl ⟨hlam, hker⟩) (LinearMap.range stIR.Z.toEuclideanLin)
  have hxIR : stIR.x = xStar := hx_uniq stIR.x ⟨hminIR.1, hminIR.2⟩
  have hxIRW : stIRW.x = xStar := by
    change projectedFKSIterate 0 stIRW.Z stIRW.M ‖b‖ (st.W * L * stIRW.Z) lam = xStar
    rw [hZ_eq, hM_eq]
    exact hx_uniq _ hminIRW
  have hx_eq : stIR.x = stIRW.x := hxIR.trans hxIRW.symm
  refine ⟨hx_eq, ?_⟩
  change irnSmoothWeightMatrix p tau (L.toEuclideanLin stIR.x) =
    irnSmoothWeightMatrix p tau (L.toEuclideanLin stIRW.x)
  rw [hx_eq]

end UnrestartedEquivalence

/-! ### 2. Concrete Algorithm 6–8 state-machine executions & trajectories -/

section CIRRunStates

/-- Two-phase state of **CIR-FGMRES** (Algorithm 7): either a pre-restart Arnoldi state
`preRestart` of depth `i` or a post-restart augmented state `postRestart` of depth `k + 1`
carrying the restart iterate `xRestart`. -/
inductive CIRFGMRESRunState (n : Type*) where
  | preRestart {i : ℕ} (st : IRFGMRESState n i) : CIRFGMRESRunState n
  | postRestart {k : ℕ} (xRestart : EuclideanSpace ℝ n) (st : IRFGMRESState n (k + 1)) :
      CIRFGMRESRunState n

/-- Current iterate `.x` extracted from a `CIRFGMRESRunState`. -/
def CIRFGMRESRunState.x {n : Type*} : CIRFGMRESRunState n → EuclideanSpace ℝ n
  | .preRestart st => st.x
  | .postRestart _ st => st.x

/-- Current diagonal weight matrix `.W` extracted from a `CIRFGMRESRunState`. -/
def CIRFGMRESRunState.W {n : Type*} : CIRFGMRESRunState n → Matrix n n ℝ
  | .preRestart st => st.W
  | .postRestart _ st => st.W

@[simp, grind =] theorem CIRFGMRESRunState.x_preRestart {n : Type*} {i : ℕ}
    (st : IRFGMRESState n i) :
    (CIRFGMRESRunState.preRestart st).x = st.x := rfl

@[simp, grind =] theorem CIRFGMRESRunState.x_postRestart {n : Type*} {k : ℕ}
    (xRestart : EuclideanSpace ℝ n) (st : IRFGMRESState n (k + 1)) :
    (CIRFGMRESRunState.postRestart xRestart st).x = st.x := rfl

@[simp, grind =] theorem CIRFGMRESRunState.W_preRestart {n : Type*} {i : ℕ}
    (st : IRFGMRESState n i) :
    (CIRFGMRESRunState.preRestart st).W = st.W := rfl

@[simp, grind =] theorem CIRFGMRESRunState.W_postRestart {n : Type*} {k : ℕ}
    (xRestart : EuclideanSpace ℝ n) (st : IRFGMRESState n (k + 1)) :
    (CIRFGMRESRunState.postRestart xRestart st).W = st.W := rfl

/-- Two-phase state of **CIR-FLSQR** (Algorithm 8): either a pre-restart partial FGK state
`preRestart` or a post-restart augmented state `postRestart` carrying the restart iterate
`xRestart`. -/
inductive CIRFLSQRRunState (m n : Type*) where
  | preRestart {i : ℕ} (st : IRFLSQRState m n i) : CIRFLSQRRunState m n
  | postRestart {k : ℕ} (xRestart : EuclideanSpace ℝ n) (st : IRFLSQRState m n (k + 1)) :
      CIRFLSQRRunState m n

/-- Current iterate `.x` extracted from a `CIRFLSQRRunState`. -/
def CIRFLSQRRunState.x {m n : Type*} : CIRFLSQRRunState m n → EuclideanSpace ℝ n
  | .preRestart st => st.x
  | .postRestart _ st => st.x

/-- Current diagonal weight matrix `.W` extracted from a `CIRFLSQRRunState`. -/
def CIRFLSQRRunState.W {m n : Type*} : CIRFLSQRRunState m n → Matrix n n ℝ
  | .preRestart st => st.W
  | .postRestart _ st => st.W

@[simp, grind =] theorem CIRFLSQRRunState.x_preRestart {m n : Type*} {j : ℕ}
    (st : IRFLSQRState m n j) :
    (CIRFLSQRRunState.preRestart st).x = st.x := rfl

@[simp, grind =] theorem CIRFLSQRRunState.x_postRestart {m n : Type*} {k : ℕ}
    (xRestart : EuclideanSpace ℝ n) (st : IRFLSQRState m n (k + 1)) :
    (CIRFLSQRRunState.postRestart xRestart st).x = st.x := rfl

@[simp, grind =] theorem CIRFLSQRRunState.W_preRestart {m n : Type*} {j : ℕ}
    (st : IRFLSQRState m n j) :
    (CIRFLSQRRunState.preRestart st).W = st.W := rfl

@[simp, grind =] theorem CIRFLSQRRunState.W_postRestart {m n : Type*} {k : ℕ}
    (xRestart : EuclideanSpace ℝ n) (st : IRFLSQRState m n (k + 1)) :
    (CIRFLSQRRunState.postRestart xRestart st).W = st.W := rfl

end CIRRunStates

section ConcreteStateMachines

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Concrete state-machine execution of **IR-FGMRES** (Algorithm 6, Arnoldi branch) from initial
guess `x₀` under a restart schedule `restart : ℕ → Bool` (`restart k = true` invokes
`irFgmresRestart` before advancing at step `k + 1`, with `W_1 = I` at step `k = 0`). -/
noncomputable def irFgmresRun (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) : ℕ → Σ i : ℕ, IRFGMRESState n i
  | 0 => ⟨0, irFgmresInit A b x₀⟩
  | k + 1 =>
    let cur := irFgmresRun A L b x₀ lam p tau restart k
    if restart k then
      ⟨1, irFgmresStep A b L lam p tau (irFgmresRestart A b cur.2)⟩
    else
      ⟨cur.1 + 1, irFgmresStep A b L lam p tau cur.2⟩

@[simp, grind =] theorem irFgmresRun_zero (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    irFgmresRun A L b x₀ lam p tau restart 0 = ⟨0, irFgmresInit A b x₀⟩ := rfl

/-- Step equation for `irFgmresRun` when `restart k = true`. -/
theorem irFgmresRun_succ_of_restart (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k : ℕ} (h : restart k = true) :
    irFgmresRun A L b x₀ lam p tau restart (k + 1) =
      ⟨1, irFgmresStep A b L lam p tau
        (irFgmresRestart A b (irFgmresRun A L b x₀ lam p tau restart k).2)⟩ := by
  simp [irFgmresRun, h]

/-- Step equation for `irFgmresRun` when `restart k = false`. -/
theorem irFgmresRun_succ_of_not_restart (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k : ℕ} (h : restart k = false) :
    irFgmresRun A L b x₀ lam p tau restart (k + 1) =
      let cur := irFgmresRun A L b x₀ lam p tau restart k
      ⟨cur.1 + 1, irFgmresStep A b L lam p tau cur.2⟩ := by
  simp [irFgmresRun, h]

/-- Weight invariant along `irFgmresRun`: for every `k ≥ 1`, `.W` equals
`irnSmoothWeightMatrix p tau (L x_k)`. -/
theorem irFgmresRun_W_succ (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) (k : ℕ) :
    (irFgmresRun A L b x₀ lam p tau restart (k + 1)).2.W =
      irnSmoothWeightMatrix p tau
        (L.toEuclideanLin (irFgmresRun A L b x₀ lam p tau restart (k + 1)).2.x) := by
  dsimp only [irFgmresRun]
  cases restart k <;> rfl

/-- Concrete state-machine execution of **IR-FLSQR** (Algorithm 6, Golub–Kahan branch) from
initial guess `x₀` under restart schedule `restart : ℕ → Bool` (invoking `irFlsqrInit`,
`irFlsqrRestart`, and `irFlsqrStep`). -/
noncomputable def irFlsqrRun {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) : ℕ → Σ i : ℕ, IRFLSQRState m n i
  | 0 => ⟨0, irFlsqrInit A b x₀⟩
  | k + 1 =>
    let cur := irFlsqrRun A L b x₀ lam p tau restart k
    if restart k then
      ⟨1, irFlsqrStep A b L lam p tau (irFlsqrRestart A b cur.2)⟩
    else
      ⟨cur.1 + 1, irFlsqrStep A b L lam p tau cur.2⟩

@[simp, grind =] theorem irFlsqrRun_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    irFlsqrRun A L b x₀ lam p tau restart 0 = ⟨0, irFlsqrInit A b x₀⟩ := rfl

/-- Step equation for `irFlsqrRun` when `restart k = true`. -/
theorem irFlsqrRun_succ_of_restart {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k : ℕ} (h : restart k = true) :
    irFlsqrRun A L b x₀ lam p tau restart (k + 1) =
      ⟨1, irFlsqrStep A b L lam p tau
        (irFlsqrRestart A b (irFlsqrRun A L b x₀ lam p tau restart k).2)⟩ := by
  simp [irFlsqrRun, h]

/-- Step equation for `irFlsqrRun` when `restart k = false`. -/
theorem irFlsqrRun_succ_of_not_restart {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k : ℕ} (h : restart k = false) :
    irFlsqrRun A L b x₀ lam p tau restart (k + 1) =
      let cur := irFlsqrRun A L b x₀ lam p tau restart k
      ⟨cur.1 + 1, irFlsqrStep A b L lam p tau cur.2⟩ := by
  simp [irFlsqrRun, h]

/-- Weight invariant along `irFlsqrRun`: for every `k ≥ 1`, `.W` equals
`irnSmoothWeightMatrix p tau (L x_k)`. -/
theorem irFlsqrRun_W_succ {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) (k : ℕ) :
    (irFlsqrRun A L b x₀ lam p tau restart (k + 1)).2.W =
      irnSmoothWeightMatrix p tau
        (L.toEuclideanLin (irFlsqrRun A L b x₀ lam p tau restart (k + 1)).2.x) := by
  dsimp only [irFlsqrRun]
  cases restart k <;> rfl

/-- Concrete state-machine execution of **CIR-FGMRES** (Algorithm 7) from `x₀` under restart
schedule `restart : ℕ → Bool` (`restart k = true` invokes `cirFgmresRestartInit` before taking
`cirFgmresStep`). -/
noncomputable def cirFgmresRun (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) : ℕ → CIRFGMRESRunState n
  | 0 => .preRestart (irFgmresInit A b x₀)
  | k + 1 =>
    let cur := cirFgmresRun A L b x₀ lam p tau restart k
    if restart k then
      .postRestart cur.x (cirFgmresStep A b L lam p tau (cirFgmresRestartInit A b cur.x cur.W))
    else
      match cur with
      | .preRestart st => .preRestart (irFgmresStep A b L lam p tau st)
      | .postRestart xR st => .postRestart xR (cirFgmresStep A b L lam p tau st)

@[simp, grind =] theorem cirFgmresRun_zero (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    cirFgmresRun A L b x₀ lam p tau restart 0 = .preRestart (irFgmresInit A b x₀) := rfl

/-- Step equation for `cirFgmresRun` when `restart k = true`. -/
theorem cirFgmresRun_succ_of_restart (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k : ℕ} (h : restart k = true) :
    let cur := cirFgmresRun A L b x₀ lam p tau restart k
    cirFgmresRun A L b x₀ lam p tau restart (k + 1) =
      .postRestart cur.x
        (cirFgmresStep A b L lam p tau (cirFgmresRestartInit A b cur.x cur.W)) := by
  simp [cirFgmresRun, h]

/-- Step equation for `cirFgmresRun` when `restart k = false` in `preRestart` mode. -/
theorem cirFgmresRun_succ_of_not_restart_pre (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k i : ℕ} (h : restart k = false)
    {st : IRFGMRESState n i}
    (hcur : cirFgmresRun A L b x₀ lam p tau restart k = .preRestart st) :
    cirFgmresRun A L b x₀ lam p tau restart (k + 1) =
      .preRestart (irFgmresStep A b L lam p tau st) := by
  change (if restart k then _ else _) = _
  rw [hcur, h]; rfl

/-- Step equation for `cirFgmresRun` when `restart k = false` in `postRestart` mode. -/
theorem cirFgmresRun_succ_of_not_restart_post (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k d : ℕ} (h : restart k = false)
    {xR : EuclideanSpace ℝ n} {st : IRFGMRESState n (d + 1)}
    (hcur : cirFgmresRun A L b x₀ lam p tau restart k = .postRestart xR st) :
    cirFgmresRun A L b x₀ lam p tau restart (k + 1) =
      .postRestart xR (cirFgmresStep A b L lam p tau st) := by
  change (if restart k then _ else _) = _
  rw [hcur, h]; rfl

/-- Weight invariant along `cirFgmresRun`: for every `k ≥ 1`, `.W` equals
`irnSmoothWeightMatrix p tau (L x_k)`. -/
theorem cirFgmresRun_W_succ (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) (k : ℕ) :
    (cirFgmresRun A L b x₀ lam p tau restart (k + 1)).W =
      irnSmoothWeightMatrix p tau
        (L.toEuclideanLin (cirFgmresRun A L b x₀ lam p tau restart (k + 1)).x) := by
  dsimp only [cirFgmresRun]
  cases restart k
  · cases cirFgmresRun A L b x₀ lam p tau restart k <;> rfl
  · rfl

/-- Concrete state-machine execution of **CIR-FLSQR** (Algorithm 8) from `x₀` under restart
schedule `restart : ℕ → Bool` (`restart k = true` invokes `cirFlsqrRestartInit` before taking
`cirFlsqrStep`). -/
noncomputable def cirFlsqrRun {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) : ℕ → CIRFLSQRRunState m n
  | 0 => .preRestart (irFlsqrInit A b x₀)
  | k + 1 =>
    let cur := cirFlsqrRun A L b x₀ lam p tau restart k
    if restart k then
      .postRestart cur.x (cirFlsqrStep A b L lam p tau (cirFlsqrRestartInit A b cur.x cur.W))
    else
      match cur with
      | .preRestart st => .preRestart (irFlsqrStep A b L lam p tau st)
      | .postRestart xR st => .postRestart xR (cirFlsqrStep A b L lam p tau st)

@[simp, grind =] theorem cirFlsqrRun_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    cirFlsqrRun A L b x₀ lam p tau restart 0 = .preRestart (irFlsqrInit A b x₀) := rfl

/-- Step equation for `cirFlsqrRun` when `restart k = true`. -/
theorem cirFlsqrRun_succ_of_restart {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k : ℕ} (h : restart k = true) :
    let cur := cirFlsqrRun A L b x₀ lam p tau restart k
    cirFlsqrRun A L b x₀ lam p tau restart (k + 1) =
      .postRestart cur.x
        (cirFlsqrStep A b L lam p tau (cirFlsqrRestartInit A b cur.x cur.W)) := by
  simp [cirFlsqrRun, h]

/-- Step equation for `cirFlsqrRun` when `restart k = false` in `preRestart` mode. -/
theorem cirFlsqrRun_succ_of_not_restart_pre {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k i : ℕ} (h : restart k = false)
    {st : IRFLSQRState m n i}
    (hcur : cirFlsqrRun A L b x₀ lam p tau restart k = .preRestart st) :
    cirFlsqrRun A L b x₀ lam p tau restart (k + 1) =
      .preRestart (irFlsqrStep A b L lam p tau st) := by
  change (if restart k then _ else _) = _
  rw [hcur, h]; rfl

/-- Step equation for `cirFlsqrRun` when `restart k = false` in `postRestart` mode. -/
theorem cirFlsqrRun_succ_of_not_restart_post {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) {k d : ℕ} (h : restart k = false)
    {xR : EuclideanSpace ℝ n} {st : IRFLSQRState m n (d + 1)}
    (hcur : cirFlsqrRun A L b x₀ lam p tau restart k = .postRestart xR st) :
    cirFlsqrRun A L b x₀ lam p tau restart (k + 1) =
      .postRestart xR (cirFlsqrStep A b L lam p tau st) := by
  change (if restart k then _ else _) = _
  rw [hcur, h]; rfl

/-- Weight invariant along `cirFlsqrRun`: for every `k ≥ 1`, `.W` equals
`irnSmoothWeightMatrix p tau (L x_k)`. -/
theorem cirFlsqrRun_W_succ {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) (k : ℕ) :
    (cirFlsqrRun A L b x₀ lam p tau restart (k + 1)).W =
      irnSmoothWeightMatrix p tau
        (L.toEuclideanLin (cirFlsqrRun A L b x₀ lam p tau restart (k + 1)).x) := by
  dsimp only [cirFlsqrRun]
  cases restart k
  · cases cirFlsqrRun A L b x₀ lam p tau restart k <;> rfl
  · rfl

/-- Trajectory predicate for **IR-FGMRES** over $\{x_k\}_{k \ge 1}$: `x` is the post-step-1
iterate sequence `fun k ↦ (irFgmresRun A L b x₀ lam p tau restart (k + 1)).2.x` generated by an
explicit initial guess `x₀` and restart schedule `restart : ℕ → Bool`. -/
def IsIRFGMRESTrajectory (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ)
    (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
    ∀ k : ℕ, x k = (irFgmresRun A L b x₀ lam p tau restart (k + 1)).2.x

/-- Definitional expansion of `IsIRFGMRESTrajectory`. -/
theorem isIRFGMRESTrajectory_def (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) :
    IsIRFGMRESTrajectory A b L lam p tau x ↔
      ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
        ∀ k : ℕ, x k = (irFgmresRun A L b x₀ lam p tau restart (k + 1)).2.x :=
  Iff.rfl

/-- Trajectory predicate for **IR-FLSQR** over $\{x_k\}_{k \ge 1}$: `x` is the post-step-1 iterate
sequence `fun k ↦ (irFlsqrRun A L b x₀ lam p tau restart (k + 1)).2.x` generated by an explicit
initial guess `x₀` and restart schedule `restart : ℕ → Bool`. -/
def IsIRFLSQRTrajectory {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
    ∀ k : ℕ, x k = (irFlsqrRun A L b x₀ lam p tau restart (k + 1)).2.x

/-- Definitional expansion of `IsIRFLSQRTrajectory`. -/
theorem isIRFLSQRTrajectory_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) :
    IsIRFLSQRTrajectory A b L lam p tau x ↔
      ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
        ∀ k : ℕ, x k = (irFlsqrRun A L b x₀ lam p tau restart (k + 1)).2.x :=
  Iff.rfl

/-- Trajectory predicate for **CIR-FGMRES** over $\{x_k\}_{k \ge 1}$: `x` is the post-step-1
iterate sequence `fun k ↦ (cirFgmresRun A L b x₀ lam p tau restart (k + 1)).x` generated by an
explicit initial guess `x₀` and restart schedule `restart : ℕ → Bool`. -/
def IsCIRFGMRESTrajectory (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ)
    (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
    ∀ k : ℕ, x k = (cirFgmresRun A L b x₀ lam p tau restart (k + 1)).x

/-- Definitional expansion of `IsCIRFGMRESTrajectory`. -/
theorem isCIRFGMRESTrajectory_def (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) :
    IsCIRFGMRESTrajectory A b L lam p tau x ↔
      ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
        ∀ k : ℕ, x k = (cirFgmresRun A L b x₀ lam p tau restart (k + 1)).x :=
  Iff.rfl

/-- Trajectory predicate for **CIR-FLSQR** over $\{x_k\}_{k \ge 1}$: `x` is the post-step-1
iterate sequence `fun k ↦ (cirFlsqrRun A L b x₀ lam p tau restart (k + 1)).x` generated by an
explicit initial guess `x₀` and restart schedule `restart : ℕ → Bool`. -/
def IsCIRFLSQRTrajectory {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
    ∀ k : ℕ, x k = (cirFlsqrRun A L b x₀ lam p tau restart (k + 1)).x

/-- Definitional expansion of `IsCIRFLSQRTrajectory`. -/
theorem isCIRFLSQRTrajectory_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) :
    IsCIRFLSQRTrajectory A b L lam p tau x ↔
      ∃ (x₀ : EuclideanSpace ℝ n) (restart : ℕ → Bool),
        ∀ k : ℕ, x k = (cirFlsqrRun A L b x₀ lam p tau restart (k + 1)).x :=
  Iff.rfl

/-- Combined trajectory predicate covering all four square-system solvers (`IR-FGMRES`,
`IR-FLSQR`, `CIR-FGMRES`, and `CIR-FLSQR`) on $\{x_k\}_{k \ge 1}$. -/
def IsSquareSolverTrajectory (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ)
    (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  IsIRFGMRESTrajectory A b L lam p tau x ∨
    IsIRFLSQRTrajectory A b L lam p tau x ∨
    IsCIRFGMRESTrajectory A b L lam p tau x ∨
    IsCIRFLSQRTrajectory A b L lam p tau x

/-- Definitional expansion of `IsSquareSolverTrajectory`. -/
theorem isSquareSolverTrajectory_def (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) (lam p tau : ℝ) (x : ℕ → EuclideanSpace ℝ n) :
    IsSquareSolverTrajectory A b L lam p tau x ↔
      IsIRFGMRESTrajectory A b L lam p tau x ∨
        IsIRFLSQRTrajectory A b L lam p tau x ∨
        IsCIRFGMRESTrajectory A b L lam p tau x ∨
        IsCIRFLSQRTrajectory A b L lam p tau x :=
  Iff.rfl

/-- Combined trajectory predicate covering both rectangular Golub–Kahan solvers (`IR-FLSQR` and
`CIR-FLSQR`) on $\{x_k\}_{k \ge 1}$. -/
def IsRectSolverTrajectory {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) : Prop :=
  IsIRFLSQRTrajectory A b L lam p tau x ∨
    IsCIRFLSQRTrajectory A b L lam p tau x

/-- Definitional expansion of `IsRectSolverTrajectory`. -/
theorem isRectSolverTrajectory_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) (lam p tau : ℝ)
    (x : ℕ → EuclideanSpace ℝ n) :
    IsRectSolverTrajectory A b L lam p tau x ↔
      IsIRFLSQRTrajectory A b L lam p tau x ∨
        IsCIRFLSQRTrajectory A b L lam p tau x :=
  Iff.rfl

/-- Every post-step-1 `irFgmresRun` sequence trivially satisfies `IsIRFGMRESTrajectory`. -/
theorem isIRFGMRESTrajectory_irFgmresRun (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    IsIRFGMRESTrajectory A b L lam p tau
      (fun k ↦ (irFgmresRun A L b x₀ lam p tau restart (k + 1)).2.x) :=
  ⟨x₀, restart, fun _ ↦ rfl⟩

/-- Every post-step-1 `irFlsqrRun` sequence trivially satisfies `IsIRFLSQRTrajectory`. -/
theorem isIRFLSQRTrajectory_irFlsqrRun {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    IsIRFLSQRTrajectory A b L lam p tau
      (fun k ↦ (irFlsqrRun A L b x₀ lam p tau restart (k + 1)).2.x) :=
  ⟨x₀, restart, fun _ ↦ rfl⟩

/-- Every post-step-1 `cirFgmresRun` sequence trivially satisfies `IsCIRFGMRESTrajectory`. -/
theorem isCIRFGMRESTrajectory_cirFgmresRun (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    IsCIRFGMRESTrajectory A b L lam p tau
      (fun k ↦ (cirFgmresRun A L b x₀ lam p tau restart (k + 1)).x) :=
  ⟨x₀, restart, fun _ ↦ rfl⟩

/-- Every post-step-1 `cirFlsqrRun` sequence trivially satisfies `IsCIRFLSQRTrajectory`. -/
theorem isCIRFLSQRTrajectory_cirFlsqrRun {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (restart : ℕ → Bool) :
    IsCIRFLSQRTrajectory A b L lam p tau
      (fun k ↦ (cirFlsqrRun A L b x₀ lam p tau restart (k + 1)).x) :=
  ⟨x₀, restart, fun _ ↦ rfl⟩

/-- Every `IsIRFGMRESTrajectory` is an `IsIRNSubspaceDescentSeq` for $\lambda \ge 0$. -/
theorem isIRNSubspaceDescentSeq_of_irFgmresTrajectory (A : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ) {lam p tau : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → EuclideanSpace ℝ n} (hx : IsIRFGMRESTrajectory A b L lam p tau x) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦ by
  obtain ⟨x₀, restart, hrun⟩ := hx
  rw [hrun k, hrun (k + 1)]
  set cur := irFgmresRun A L b x₀ lam p tau restart (k + 1)
  have hW : cur.2.W = irnSmoothWeightMatrix p tau (L.toEuclideanLin cur.2.x) :=
    irFgmresRun_W_succ A L b x₀ lam p tau restart k
  rw [← hW]
  cases hres : restart (k + 1)
  · rw [irFgmresRun_succ_of_not_restart A L b x₀ lam p tau restart hres]
    exact irnWeightedObj_irnSubspaceUpdate_le_self A b cur.2.W L cur.2.x _ hlam
  · rw [irFgmresRun_succ_of_restart A L b x₀ lam p tau restart hres]
    exact irnWeightedObj_irnSubspaceUpdate_le_self A b cur.2.W L cur.2.x _ hlam

/-- Every `IsIRFLSQRTrajectory` is an `IsIRNSubspaceDescentSeq` for $\lambda \ge 0$. -/
theorem isIRNSubspaceDescentSeq_of_irFlsqrTrajectory {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) {x : ℕ → EuclideanSpace ℝ n}
    (hx : IsIRFLSQRTrajectory A b L lam p tau x) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦ by
  obtain ⟨x₀, restart, hrun⟩ := hx
  rw [hrun k, hrun (k + 1)]
  set cur := irFlsqrRun A L b x₀ lam p tau restart (k + 1)
  have hW : cur.2.W = irnSmoothWeightMatrix p tau (L.toEuclideanLin cur.2.x) :=
    irFlsqrRun_W_succ A L b x₀ lam p tau restart k
  rw [← hW]
  cases hres : restart (k + 1)
  · rw [irFlsqrRun_succ_of_not_restart A L b x₀ lam p tau restart hres]
    exact irnWeightedObj_irnSubspaceUpdate_le_self A b cur.2.W L cur.2.x _ hlam
  · rw [irFlsqrRun_succ_of_restart A L b x₀ lam p tau restart hres]
    exact irnWeightedObj_irnSubspaceUpdate_le_self A b cur.2.W L cur.2.x _ hlam

/-- Every `IsCIRFGMRESTrajectory` is an `IsIRNSubspaceDescentSeq` for $\lambda \ge 0$. -/
theorem isIRNSubspaceDescentSeq_of_cirFgmresTrajectory (A : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ) {lam p tau : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → EuclideanSpace ℝ n} (hx : IsCIRFGMRESTrajectory A b L lam p tau x) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦ by
  obtain ⟨x₀, restart, hrun⟩ := hx
  rw [hrun k, hrun (k + 1)]
  set cur := cirFgmresRun A L b x₀ lam p tau restart (k + 1)
  have hW : cur.W = irnSmoothWeightMatrix p tau (L.toEuclideanLin cur.x) :=
    cirFgmresRun_W_succ A L b x₀ lam p tau restart k
  rw [← hW]
  cases hres : restart (k + 1)
  · cases hcur : cur with
    | preRestart st =>
      rw [cirFgmresRun_succ_of_not_restart_pre A L b x₀ lam p tau restart hres hcur]
      exact irnWeightedObj_irnSubspaceUpdate_le_self A b st.W L st.x _ hlam
    | postRestart xR st =>
      rw [cirFgmresRun_succ_of_not_restart_post A L b x₀ lam p tau restart hres hcur]
      exact irnWeightedObj_irnSubspaceUpdate_le_self A b st.W L st.x _ hlam
  · rw [cirFgmresRun_succ_of_restart A L b x₀ lam p tau restart hres]
    exact irnWeightedObj_irnSubspaceUpdate_le_self A b cur.W L cur.x _ hlam

/-- Every `IsCIRFLSQRTrajectory` is an `IsIRNSubspaceDescentSeq` for $\lambda \ge 0$. -/
theorem isIRNSubspaceDescentSeq_of_cirFlsqrTrajectory {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) {x : ℕ → EuclideanSpace ℝ n}
    (hx : IsCIRFLSQRTrajectory A b L lam p tau x) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := fun k ↦ by
  obtain ⟨x₀, restart, hrun⟩ := hx
  rw [hrun k, hrun (k + 1)]
  set cur := cirFlsqrRun A L b x₀ lam p tau restart (k + 1)
  have hW : cur.W = irnSmoothWeightMatrix p tau (L.toEuclideanLin cur.x) :=
    cirFlsqrRun_W_succ A L b x₀ lam p tau restart k
  rw [← hW]
  cases hres : restart (k + 1)
  · cases hcur : cur with
    | preRestart st =>
      rw [cirFlsqrRun_succ_of_not_restart_pre A L b x₀ lam p tau restart hres hcur]
      exact irnWeightedObj_irnSubspaceUpdate_le_self A b st.W L st.x _ hlam
    | postRestart xR st =>
      rw [cirFlsqrRun_succ_of_not_restart_post A L b x₀ lam p tau restart hres hcur]
      exact irnWeightedObj_irnSubspaceUpdate_le_self A b st.W L st.x _ hlam
  · rw [cirFlsqrRun_succ_of_restart A L b x₀ lam p tau restart hres]
    exact irnWeightedObj_irnSubspaceUpdate_le_self A b cur.W L cur.x _ hlam

/-- Every `IsSquareSolverTrajectory` is an `IsIRNSubspaceDescentSeq` for $\lambda \ge 0$. -/
theorem isIRNSubspaceDescentSeq_of_squareSolverTrajectory (A : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ) {lam p tau : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → EuclideanSpace ℝ n} (hx : IsSquareSolverTrajectory A b L lam p tau x) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := by
  rcases hx with h | h | h | h
  · exact isIRNSubspaceDescentSeq_of_irFgmresTrajectory A b L hlam h
  · exact isIRNSubspaceDescentSeq_of_irFlsqrTrajectory A b L hlam h
  · exact isIRNSubspaceDescentSeq_of_cirFgmresTrajectory A b L hlam h
  · exact isIRNSubspaceDescentSeq_of_cirFlsqrTrajectory A b L hlam h

/-- Every `IsRectSolverTrajectory` is an `IsIRNSubspaceDescentSeq` for $\lambda \ge 0$. -/
theorem isIRNSubspaceDescentSeq_of_rectSolverTrajectory {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) {x : ℕ → EuclideanSpace ℝ n}
    (hx : IsRectSolverTrajectory A b L lam p tau x) :
    IsIRNSubspaceDescentSeq A b L lam p tau x := by
  rcases hx with h | h
  · exact isIRNSubspaceDescentSeq_of_irFlsqrTrajectory A b L hlam h
  · exact isIRNSubspaceDescentSeq_of_cirFlsqrTrajectory A b L hlam h

end ConcreteStateMachines

/-! ### 3. Solver-level Propositions 5.1, 5.2, 5.4 and unrestarted Proposition 5.3 -/

section SolverPropositions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Proposition 5.1 (square-system solvers, $k \ge 1$)**: for any trajectory $\{x_k\}_{k \ge 1}$
generated by a concrete restarted or unrestarted state-machine run of IR-FGMRES, IR-FLSQR,
CIR-FGMRES, or CIR-FLSQR ($\lambda \ge 0$, $0 < p \le 2$, $\tau \ne 0$), `irnTrueSmoothedObj` is
nonnegative and monotonically nonincreasing. -/
theorem irnTrueSmoothedObj_le_of_trajectory (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) {lam p tau : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (htau : tau ≠ 0) {x : ℕ → EuclideanSpace ℝ n}
    (htraj : IsSquareSolverTrajectory A b L lam p tau x) (k : ℕ) :
    0 ≤ irnTrueSmoothedObj A b L lam p tau (x (k + 1)) ∧
      irnTrueSmoothedObj A b L lam p tau (x (k + 1)) ≤ irnTrueSmoothedObj A b L lam p tau (x k) :=
  irnTrueSmoothedObj_nonneg_and_le_of_descent A b L hlam hp0 hp2 htau
    (isIRNSubspaceDescentSeq_of_squareSolverTrajectory A b L hlam htraj) k

/-- **Proposition 5.1 (rectangular solvers, $k \ge 1$)**: for any trajectory $\{x_k\}_{k \ge 1}$
generated by IR-FLSQR or CIR-FLSQR ($\lambda \ge 0$, $0 < p \le 2$, $\tau \ne 0$),
`irnTrueSmoothedObj` is nonnegative and monotonically nonincreasing. -/
theorem irnTrueSmoothedObj_le_of_rectTrajectory {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam p tau : ℝ}
    (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    {x : ℕ → EuclideanSpace ℝ n} (htraj : IsRectSolverTrajectory A b L lam p tau x) (k : ℕ) :
    0 ≤ irnTrueSmoothedObj A b L lam p tau (x (k + 1)) ∧
      irnTrueSmoothedObj A b L lam p tau (x (k + 1)) ≤ irnTrueSmoothedObj A b L lam p tau (x k) :=
  irnTrueSmoothedObj_nonneg_and_le_of_descent A b L hlam hp0 hp2 htau
    (isIRNSubspaceDescentSeq_of_rectSolverTrajectory A b L hlam htraj) k

/-- **Corollary 5.2 (square-system solvers, $k \ge 1$)**: along any concrete IR-FGMRES, IR-FLSQR,
CIR-FGMRES, or CIR-FLSQR trajectory ($\lambda \ge 0$, $0 < p \le 2$, $\tau \ne 0$),
$\{\mathcal{J}_\tau(x_k)\}_{k \ge 1}$ converges to a finite limit $J_\infty \ge 0$ and successive
objective differences vanish. -/
theorem exists_tendsto_irnTrueSmoothedObj_of_trajectory (A : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) (L : Matrix n n ℝ) {lam p tau : ℝ} (hlam : 0 ≤ lam)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0) {x : ℕ → EuclideanSpace ℝ n}
    (htraj : IsSquareSolverTrajectory A b L lam p tau x) :
    ∃ J_inf ≥ 0,
      Tendsto (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k)) atTop (nhds J_inf) ∧
      Tendsto (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k) -
        irnTrueSmoothedObj A b L lam p tau (x (k + 1))) atTop (nhds 0) :=
  exists_tendsto_irnTrueSmoothedObj_of_descent A b L hlam hp0 hp2 htau
    (isIRNSubspaceDescentSeq_of_squareSolverTrajectory A b L hlam htraj)

/-- **Corollary 5.2 (rectangular solvers, $k \ge 1$)**: along any concrete IR-FLSQR or CIR-FLSQR
trajectory ($\lambda \ge 0$, $0 < p \le 2$, $\tau \ne 0$), $\{\mathcal{J}_\tau(x_k)\}_{k \ge 1}$
converges to a finite limit $J_\infty \ge 0$ and successive objective differences vanish. -/
theorem exists_tendsto_irnTrueSmoothedObj_of_rectTrajectory {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ)
    {lam p tau : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    {x : ℕ → EuclideanSpace ℝ n} (htraj : IsRectSolverTrajectory A b L lam p tau x) :
    ∃ J_inf ≥ 0,
      Tendsto (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k)) atTop (nhds J_inf) ∧
      Tendsto (fun k : ℕ ↦ irnTrueSmoothedObj A b L lam p tau (x k) -
        irnTrueSmoothedObj A b L lam p tau (x (k + 1))) atTop (nhds 0) :=
  exists_tendsto_irnTrueSmoothedObj_of_descent A b L hlam hp0 hp2 htau
    (isIRNSubspaceDescentSeq_of_rectSolverTrajectory A b L hlam htraj)

/-- **Proposition 5.4 (square-system solvers, $k \ge 1$)**: under $\lambda > 0$, $0 < p \le 2$,
$\tau \ne 0$, and $\ker(A) \cap \ker(L) = \{0\}$, any restarted concrete solver trajectory from
IR-FGMRES, IR-FLSQR, CIR-FGMRES, or CIR-FLSQR is uniformly norm-bounded and admits a convergent
subsequence. -/
theorem exists_subseq_tendsto_of_trajectory (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (L : Matrix n n ℝ) {lam p tau : ℝ} (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (htau : tau ≠ 0) (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {x : ℕ → EuclideanSpace ℝ n} (htraj : IsSquareSolverTrajectory A b L lam p tau x) :
    (∃ C ≥ 0, ∀ k : ℕ, ‖x k‖ ≤ C) ∧
      (∃ x_inf : EuclideanSpace ℝ n, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds x_inf)) := by
  have hdesc := isIRNSubspaceDescentSeq_of_squareSolverTrajectory A b L hlam.le htraj
  exact ⟨exists_norm_le_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc,
    exists_subseq_tendsto_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc⟩

/-- **Proposition 5.4 (rectangular solvers, $k \ge 1$)**: under $\lambda > 0$, $0 < p \le 2$,
$\tau \ne 0$, and $\ker(A) \cap \ker(L) = \{0\}$, any restarted concrete solver trajectory from
IR-FLSQR or CIR-FLSQR is uniformly norm-bounded and admits a convergent subsequence. -/
theorem exists_subseq_tendsto_of_rectTrajectory {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (L : Matrix n n ℝ) {lam p tau : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {x : ℕ → EuclideanSpace ℝ n} (htraj : IsRectSolverTrajectory A b L lam p tau x) :
    (∃ C ≥ 0, ∀ k : ℕ, ‖x k‖ ≤ C) ∧
      (∃ x_inf : EuclideanSpace ℝ n, ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds x_inf)) := by
  have hdesc := isIRNSubspaceDescentSeq_of_rectSolverTrajectory A b L hlam.le htraj
  exact ⟨exists_norm_le_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc,
    exists_subseq_tendsto_of_isIRNSubspaceDescentSeq A b L hlam hp0 hp2 htau hker hdesc⟩

/-- Infinite unrestarted state sequence of **IR-FGMRES** starting at `irFgmresInit A b x₀` and
advancing indefinitely via `irFgmresStep`. -/
noncomputable def irFgmresUnrestartedState (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) : ∀ k : ℕ, IRFGMRESState n k
  | 0 => irFgmresInit A b x₀
  | k + 1 => irFgmresStep A b L lam p tau (irFgmresUnrestartedState A L b x₀ lam p tau k)

@[simp, grind =] theorem irFgmresUnrestartedState_zero (A L : Matrix n n ℝ)
    (b x₀ : EuclideanSpace ℝ n) (lam p tau : ℝ) :
    irFgmresUnrestartedState A L b x₀ lam p tau 0 = irFgmresInit A b x₀ := rfl

@[simp, grind =] theorem irFgmresUnrestartedState_succ (A L : Matrix n n ℝ)
    (b x₀ : EuclideanSpace ℝ n) (lam p tau : ℝ) (k : ℕ) :
    irFgmresUnrestartedState A L b x₀ lam p tau (k + 1) =
      irFgmresStep A b L lam p tau (irFgmresUnrestartedState A L b x₀ lam p tau k) := rfl

/-- Equivalence of `irFgmresUnrestartedState` and `irFgmresRun` with `restart = fun _ ↦ false`.
-/
theorem irFgmresRun_false_eq (A L : Matrix n n ℝ) (b x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (k : ℕ) :
    irFgmresRun A L b x₀ lam p tau (fun _ ↦ false) k =
      ⟨k, irFgmresUnrestartedState A L b x₀ lam p tau k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [irFgmresRun_succ_of_not_restart A L b x₀ lam p tau (fun _ ↦ false) rfl]
    dsimp only
    rw [ih]; rfl

/-- Infinite unrestarted state sequence of **IR-FLSQR** starting at `irFlsqrInit A b x₀` and
advancing indefinitely via `irFlsqrStep`. -/
noncomputable def irFlsqrUnrestartedState {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) : ∀ k : ℕ, IRFLSQRState m n k
  | 0 => irFlsqrInit A b x₀
  | k + 1 => irFlsqrStep A b L lam p tau (irFlsqrUnrestartedState A L b x₀ lam p tau k)

@[simp, grind =] theorem irFlsqrUnrestartedState_zero {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) :
    irFlsqrUnrestartedState A L b x₀ lam p tau 0 = irFlsqrInit A b x₀ := rfl

@[simp, grind =] theorem irFlsqrUnrestartedState_succ {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (k : ℕ) :
    irFlsqrUnrestartedState A L b x₀ lam p tau (k + 1) =
      irFlsqrStep A b L lam p tau (irFlsqrUnrestartedState A L b x₀ lam p tau k) := rfl

/-- Relationship between `irFlsqrUnrestartedState` and `irFlsqrRun` with `restart = fun _ ↦ false`.
-/
theorem irFlsqrRun_false_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) (x₀ : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (k : ℕ) :
    irFlsqrRun A L b x₀ lam p tau (fun _ ↦ false) k =
      ⟨k, irFlsqrUnrestartedState A L b x₀ lam p tau k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [irFlsqrRun_succ_of_not_restart A L b x₀ lam p tau (fun _ ↦ false) rfl]
    dsimp only
    rw [ih]; rfl

/-- Every unrestarted IR-FGMRES iterate from $x_0 = 0$ lies in `range st.Z`. -/
theorem irFgmresUnrestartedState_mem_range (A L : Matrix n n ℝ) (b : EuclideanSpace ℝ n)
    (lam p tau : ℝ) (k : ℕ) :
    (irFgmresUnrestartedState A L b 0 lam p tau k).x ∈
      LinearMap.range (irFgmresUnrestartedState A L b 0 lam p tau k).Z.toEuclideanLin := by
  induction k with
  | zero => exact irFgmresInit_zero_mem_range A b
  | succ k ih =>
    rw [irFgmresUnrestartedState_succ]
    exact Submodule.add_mem _ (range_le_range_appendCol_local _ _ ih) ⟨_, rfl⟩

/-- Every unrestarted IR-FLSQR iterate from $x_0 = 0$ lies in `range st.Z`. -/
theorem irFlsqrUnrestartedState_mem_range {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m)
    (lam p tau : ℝ) (k : ℕ) :
    (irFlsqrUnrestartedState A L b 0 lam p tau k).x ∈
      LinearMap.range (irFlsqrUnrestartedState A L b 0 lam p tau k).Z.toEuclideanLin := by
  induction k with
  | zero => exact irFlsqrInit_zero_mem_range A b
  | succ k ih =>
    rw [irFlsqrUnrestartedState_succ]
    exact Submodule.add_mem _ (range_le_range_appendCol_local _ _ ih) ⟨_, rfl⟩

/-- **Proposition 5.3, part 1 (IR-FGMRES)**: along the genuine infinite unrestarted
`irFgmresUnrestartedState` sequence from $x_0 = 0$, under $\lambda > 0$, $0 < p \le 2$,
$\tau \ne 0$, and $\ker(A) \cap \ker(L) = \{0\}$ (without requiring $1 \le p$ or full-space
attainment), the step differences vanish: $\|x_{k+1} - x_k\|_2 \to 0$. -/
theorem tendsto_norm_sub_succ_of_irFgmres_unrestarted
    (A L : Matrix n n ℝ) (b : EuclideanSpace ℝ n) {lam p tau : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    let sts := irFgmresUnrestartedState A L b 0 lam p tau
    Tendsto (fun k : ℕ ↦ ‖(sts (k + 1)).x - (sts k).x‖) atTop (nhds 0) := by
  classical
  intro sts
  let S : ℕ → Submodule ℝ (EuclideanSpace ℝ n) := fun m ↦
    LinearMap.range (sts (m + 1)).Z.toEuclideanLin
  let x' : ℕ → EuclideanSpace ℝ n := fun m ↦ (sts (m + 1)).x
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun m ↦ by
    change LinearMap.range (sts (m + 1)).Z.toEuclideanLin ≤
      LinearMap.range (sts (m + 2)).Z.toEuclideanLin
    exact range_le_range_appendCol_local _ _
  have hW_succ : ∀ m : ℕ,
      (sts (m + 1)).W = irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' m)) := fun _ ↦ rfl
  have hx'_min : ∀ m : ℕ, ∀ y ∈ S (m + 1),
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' m))) L lam
        (x' (m + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' m))) L lam y := by
    intro m y hy
    rw [← hW_succ m]
    have hx_in' : (sts (m + 1)).x ∈ LinearMap.range (sts (m + 2)).Z.toEuclideanLin :=
      range_le_range_appendCol_local _ _
        (irFgmresUnrestartedState_mem_range A L b lam p tau (m + 1))
    exact (isLeast_irnWeightedObj_range_of_mem_range A b (sts (m + 1)).W L
      (sts (m + 2)).Z hlam.le hx_in').2 y hy
  have hnorm' := tendsto_norm_sub_succ_of_nested_subspace_min A b L hlam hp0 hp2 htau hker
    hS_mono (irFgmresUnrestartedState_mem_range A L b lam p tau 1)
    (fun m ↦ irFgmresUnrestartedState_mem_range A L b lam p tau (m + 2)) hx'_min
  exact (tendsto_add_atTop_iff_nat 1).mp hnorm'

/-- **Proposition 5.3, part 1 (IR-FLSQR)**: along the genuine infinite unrestarted
`irFlsqrUnrestartedState` sequence from $x_0 = 0$, under $\lambda > 0$, $0 < p \le 2$, $\tau \ne 0$,
and $\ker(A) \cap \ker(L) = \{0\}$ (without requiring $1 \le p$ or full-space attainment), the
step differences vanish: $\|x_{k+1} - x_k\|_2 \to 0$. -/
theorem tendsto_norm_sub_succ_of_irFlsqr_unrestarted {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m) {lam p tau : ℝ}
    (hlam : 0 < lam) (hp0 : 0 < p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    let sts := irFlsqrUnrestartedState A L b 0 lam p tau
    Tendsto (fun k : ℕ ↦ ‖(sts (k + 1)).x - (sts k).x‖) atTop (nhds 0) := by
  classical
  intro sts
  let S : ℕ → Submodule ℝ (EuclideanSpace ℝ n) := fun k ↦
    LinearMap.range (sts (k + 1)).Z.toEuclideanLin
  let x' : ℕ → EuclideanSpace ℝ n := fun k ↦ (sts (k + 1)).x
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun k ↦ by
    change LinearMap.range (sts (k + 1)).Z.toEuclideanLin ≤
      LinearMap.range (sts (k + 2)).Z.toEuclideanLin
    exact range_le_range_appendCol_local _ _
  have hW_succ : ∀ k : ℕ,
      (sts (k + 1)).W = irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' k)) := fun _ ↦ rfl
  have hx'_min : ∀ k : ℕ, ∀ y ∈ S (k + 1),
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' k))) L lam
        (x' (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' k))) L lam y := by
    intro k y hy
    rw [← hW_succ k]
    have hx_in' : (sts (k + 1)).x ∈ LinearMap.range (sts (k + 2)).Z.toEuclideanLin :=
      range_le_range_appendCol_local _ _
        (irFlsqrUnrestartedState_mem_range A L b lam p tau (k + 1))
    exact (isLeast_irnWeightedObj_range_of_mem_range A b (sts (k + 1)).W L
      (sts (k + 2)).Z hlam.le hx_in').2 y hy
  have hnorm' := tendsto_norm_sub_succ_of_nested_subspace_min A b L hlam hp0 hp2 htau hker
    hS_mono (irFlsqrUnrestartedState_mem_range A L b lam p tau 1)
    (fun k ↦ irFlsqrUnrestartedState_mem_range A L b lam p tau (k + 2)) hx'_min
  exact (tendsto_add_atTop_iff_nat 1).mp hnorm'

/-- **Proposition 5.3 (IR-FGMRES)**: along the genuine infinite unrestarted
`irFgmresUnrestartedState` run from $x_0 = 0$, if $\lambda > 0$, $1 \le p \le 2$, $\tau \ne 0$,
$\ker(A) \cap \ker(L) = \{0\}$, and `range (sts K).Z = ⊤` for some `K : ℕ`, then
`‖x (k + 1) - x k‖ → 0` and `x` converges to the unique global minimizer `xStar` of
`irnTrueSmoothedObj A b L lam p tau`. -/
theorem tendsto_irnTrueSmoothedObj_minimizer_of_irFgmres_unrestarted
    (A L : Matrix n n ℝ) (b : EuclideanSpace ℝ n) {lam p tau : ℝ}
    (hlam : 0 < lam) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (hfull : ∃ K : ℕ,
      LinearMap.range (irFgmresUnrestartedState A L b 0 lam p tau K).Z.toEuclideanLin = ⊤) :
    let sts := irFgmresUnrestartedState A L b 0 lam p tau
    let x := fun k : ℕ ↦ (sts k).x
    Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖) atTop (nhds 0) ∧
      ∃! xStar : EuclideanSpace ℝ n,
        (∀ z : EuclideanSpace ℝ n,
          irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ∧
        Tendsto x atTop (nhds xStar) := by
  classical
  intro sts x
  obtain ⟨K, hK⟩ := hfull
  let S : ℕ → Submodule ℝ (EuclideanSpace ℝ n) := fun m ↦
    LinearMap.range (sts (m + 1)).Z.toEuclideanLin
  let x' : ℕ → EuclideanSpace ℝ n := fun m ↦ x (m + 1)
  have hS_step : ∀ k : ℕ,
      LinearMap.range (sts k).Z.toEuclideanLin ≤ LinearMap.range (sts (k + 1)).Z.toEuclideanLin :=
    fun k ↦ range_le_range_appendCol_local _ _
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun m ↦ hS_step (m + 1)
  have hS_top : (⨆ m : ℕ, S m) = ⊤ := by
    have hK_le : ⊤ ≤ S K := hK ▸ hS_step K
    exact top_unique (hK_le.trans (le_iSup S K))
  have hW_succ : ∀ m : ℕ,
      (sts (m + 1)).W = irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' m)) := fun _ ↦ rfl
  have hx'_min : ∀ m : ℕ, ∀ y ∈ S (m + 1),
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' m))) L lam
        (x' (m + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' m))) L lam y := by
    intro m y hy
    rw [← hW_succ m]
    have hx_in' : (sts (m + 1)).x ∈ LinearMap.range (sts (m + 2)).Z.toEuclideanLin :=
      range_le_range_appendCol_local _ _
        (irFgmresUnrestartedState_mem_range A L b lam p tau (m + 1))
    exact (isLeast_irnWeightedObj_range_of_mem_range A b (sts (m + 1)).W L
      (sts (m + 2)).Z hlam.le hx_in').2 y hy
  have hnorm := tendsto_norm_sub_succ_of_irFgmres_unrestarted A L b hlam (by linarith) hp2 htau hker
  obtain ⟨xStar, ⟨hminStar, htx'⟩, huniqStar⟩ :=
    tendsto_irnTrueSmoothedObj_minimizer_of_nested_subspace_min A b L hlam hp1 hp2 htau hker
      hS_mono hS_top (irFgmresUnrestartedState_mem_range A L b lam p tau 1)
      (fun m ↦ irFgmresUnrestartedState_mem_range A L b lam p tau (m + 2)) hx'_min
  exact ⟨hnorm, xStar, ⟨hminStar, (tendsto_add_atTop_iff_nat 1).mp htx'⟩,
    fun y ⟨hy1, hy2⟩ ↦ huniqStar y ⟨hy1, (tendsto_add_atTop_iff_nat 1).mpr hy2⟩⟩

/-- **Proposition 5.3 (IR-FLSQR)**: along the genuine infinite unrestarted
`irFlsqrUnrestartedState` run from $x_0 = 0$, if $\lambda > 0$, $1 \le p \le 2$, $\tau \ne 0$,
$\ker(A) \cap \ker(L) = \{0\}$, and `range (sts K).Z = ⊤` for some `K : ℕ`, then
`‖x (k + 1) - x k‖ → 0` and `x` converges to the unique global minimizer `xStar` of
`irnTrueSmoothedObj A b L lam p tau`. -/
theorem tendsto_irnTrueSmoothedObj_minimizer_of_irFlsqr_unrestarted {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m)
    {lam p tau : ℝ} (hlam : 0 < lam) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    (hfull : ∃ K : ℕ,
      LinearMap.range (irFlsqrUnrestartedState A L b 0 lam p tau K).Z.toEuclideanLin = ⊤) :
    let sts := irFlsqrUnrestartedState A L b 0 lam p tau
    let x := fun k : ℕ ↦ (sts k).x
    Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖) atTop (nhds 0) ∧
      ∃! xStar : EuclideanSpace ℝ n,
        (∀ z : EuclideanSpace ℝ n,
          irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau z) ∧
        Tendsto x atTop (nhds xStar) := by
  classical
  intro sts x
  obtain ⟨K, hK⟩ := hfull
  let S : ℕ → Submodule ℝ (EuclideanSpace ℝ n) := fun k ↦
    LinearMap.range (sts (k + 1)).Z.toEuclideanLin
  let x' : ℕ → EuclideanSpace ℝ n := fun k ↦ x (k + 1)
  have hS_step : ∀ k : ℕ,
      LinearMap.range (sts k).Z.toEuclideanLin ≤ LinearMap.range (sts (k + 1)).Z.toEuclideanLin :=
    fun k ↦ range_le_range_appendCol_local _ _
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun k ↦ hS_step (k + 1)
  have hS_top : (⨆ k : ℕ, S k) = ⊤ := by
    have hK_le : ⊤ ≤ S K := hK ▸ hS_step K
    exact top_unique (hK_le.trans (le_iSup S K))
  have hW_succ : ∀ k : ℕ,
      (sts (k + 1)).W = irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' k)) := fun _ ↦ rfl
  have hx'_min : ∀ k : ℕ, ∀ y ∈ S (k + 1),
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' k))) L lam
        (x' (k + 1)) ≤
      irnWeightedObj A b (irnSmoothWeightMatrix p tau (L.toEuclideanLin (x' k))) L lam y := by
    intro k y hy
    rw [← hW_succ k]
    have hx_in' : (sts (k + 1)).x ∈ LinearMap.range (sts (k + 2)).Z.toEuclideanLin :=
      range_le_range_appendCol_local _ _
        (irFlsqrUnrestartedState_mem_range A L b lam p tau (k + 1))
    exact (isLeast_irnWeightedObj_range_of_mem_range A b (sts (k + 1)).W L
      (sts (k + 2)).Z hlam.le hx_in').2 y hy
  have hnorm := tendsto_norm_sub_succ_of_irFlsqr_unrestarted A L b hlam (by linarith) hp2 htau hker
  obtain ⟨xStar, ⟨hminStar, htx'⟩, huniqStar⟩ :=
    tendsto_irnTrueSmoothedObj_minimizer_of_nested_subspace_min A b L hlam hp1 hp2 htau hker
      hS_mono hS_top (irFlsqrUnrestartedState_mem_range A L b lam p tau 1)
      (fun k ↦ irFlsqrUnrestartedState_mem_range A L b lam p tau (k + 2)) hx'_min
  exact ⟨hnorm, xStar, ⟨hminStar, (tendsto_add_atTop_iff_nat 1).mp htx'⟩,
    fun y ⟨hy1, hy2⟩ ↦ huniqStar y ⟨hy1, (tendsto_add_atTop_iff_nat 1).mpr hy2⟩⟩

/-- Once `LinearMap.range (sts K).Z = ⊤` holds along an unrestarted IR-FGMRES run, every
subsequent step `k ≥ max K 1` (after the step-1 `W_1 = I` initialization) matches
`irnExactStep A b L lam p tau`. -/
theorem irFgmresUnrestartedState_eq_irnExactStep_of_range_eq_top
    (A L : Matrix n n ℝ) (b : EuclideanSpace ℝ n) {lam p tau : ℝ}
    (hlam : 0 < lam) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {K : ℕ}
    (hfull : LinearMap.range (irFgmresUnrestartedState A L b 0 lam p tau K).Z.toEuclideanLin = ⊤)
    {k : ℕ} (hk : K ≤ k) (hk1 : 1 ≤ k) :
    let sts := irFgmresUnrestartedState A L b 0 lam p tau
    (sts (k + 1)).x = irnExactStep A b L lam p tau (sts k).x := by
  intro sts
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hK_le : LinearMap.range (sts K).Z.toEuclideanLin ≤
      LinearMap.range (sts (k' + 1 + 1)).Z.toEuclideanLin := by
    have hmono : Monotone (fun j ↦ LinearMap.range (sts j).Z.toEuclideanLin) :=
      monotone_nat_of_le_succ fun j ↦ range_le_range_appendCol_local _ _
    exact hmono (hk.trans (Nat.le_succ (k' + 1)))
  have htop : LinearMap.range (sts (k' + 1 + 1)).Z.toEuclideanLin = ⊤ :=
    top_unique (hfull ▸ hK_le)
  have hx_mem : (sts (k' + 1)).x ∈ LinearMap.range (sts (k' + 1 + 1)).Z.toEuclideanLin :=
    htop ▸ Submodule.mem_top
  have hmin := isLeast_irnWeightedObj_range_of_mem_range A b (sts (k' + 1)).W L
    (sts (k' + 1 + 1)).Z hlam.le hx_mem
  have hmin_all : ∀ y : EuclideanSpace ℝ n,
      irnWeightedObj A b (sts (k' + 1)).W L lam (sts (k' + 1 + 1)).x ≤
        irnWeightedObj A b (sts (k' + 1)).W L lam y :=
    fun y ↦ hmin.2 y (htop ▸ Submodule.mem_top)
  have hW_eq : (sts (k' + 1)).W =
      irnSmoothWeightMatrix p tau (L.toEuclideanLin (sts (k' + 1)).x) := rfl
  have hkerW := (ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff A L p htau
    (L.toEuclideanLin (sts (k' + 1)).x)).mpr hker
  rw [hW_eq] at hmin_all
  exact (isMin_irnWeightedObj_iff A b _ L (Or.inl ⟨hlam, hkerW⟩) _).mp hmin_all

/-- Once `LinearMap.range (sts K).Z = ⊤` holds along an unrestarted IR-FLSQR run, every
subsequent step `k ≥ max K 1` (after the step-1 `W_1 = I` initialization) matches
`irnExactStep A b L lam p tau`. -/
theorem irFlsqrUnrestartedState_eq_irnExactStep_of_range_eq_top {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m n ℝ) (L : Matrix n n ℝ) (b : EuclideanSpace ℝ m)
    {lam p tau : ℝ} (hlam : 0 < lam) (htau : tau ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥)
    {K : ℕ}
    (hfull : LinearMap.range (irFlsqrUnrestartedState A L b 0 lam p tau K).Z.toEuclideanLin = ⊤)
    {k : ℕ} (hk : K ≤ k) (hk1 : 1 ≤ k) :
    let sts := irFlsqrUnrestartedState A L b 0 lam p tau
    (sts (k + 1)).x = irnExactStep A b L lam p tau (sts k).x := by
  intro sts
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hK_le : LinearMap.range (sts K).Z.toEuclideanLin ≤
      LinearMap.range (sts (k' + 1 + 1)).Z.toEuclideanLin := by
    have hmono : Monotone (fun j ↦ LinearMap.range (sts j).Z.toEuclideanLin) :=
      monotone_nat_of_le_succ fun j ↦ range_le_range_appendCol_local _ _
    exact hmono (hk.trans (Nat.le_succ (k' + 1)))
  have htop : LinearMap.range (sts (k' + 1 + 1)).Z.toEuclideanLin = ⊤ :=
    top_unique (hfull ▸ hK_le)
  have hx_mem : (sts (k' + 1)).x ∈ LinearMap.range (sts (k' + 1 + 1)).Z.toEuclideanLin :=
    htop ▸ Submodule.mem_top
  have hmin := isLeast_irnWeightedObj_range_of_mem_range A b (sts (k' + 1)).W L
    (sts (k' + 1 + 1)).Z hlam.le hx_mem
  have hmin_all : ∀ y : EuclideanSpace ℝ n,
      irnWeightedObj A b (sts (k' + 1)).W L lam (sts (k' + 1 + 1)).x ≤
        irnWeightedObj A b (sts (k' + 1)).W L lam y :=
    fun y ↦ hmin.2 y (htop ▸ Submodule.mem_top)
  have hW_eq : (sts (k' + 1)).W =
      irnSmoothWeightMatrix p tau (L.toEuclideanLin (sts (k' + 1)).x) := rfl
  have hkerW := (ker_inf_irnSmoothWeightMatrix_mul_eq_bot_iff A L p htau
    (L.toEuclideanLin (sts (k' + 1)).x)).mpr hker
  rw [hW_eq] at hmin_all
  exact (isMin_irnWeightedObj_iff A b _ L (Or.inl ⟨hlam, hkerW⟩) _).mp hmin_all

end SolverPropositions

end Papers.arxiv_2502_02303
