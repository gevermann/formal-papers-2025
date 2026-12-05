module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.BoxQP
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPRGP, MPPCG, Split Preconditioning, and Preconditioned Variants

Formalization of the MPRGP and MPPCG algorithms, split preconditioning, and preconditioned
variants (`arXiv:2507.00617`, Sections 2, 3, and 7) under standard Lean axioms:

1. **Iterate carrier and step metrics**: `MprgpStepKind`, `MprgpIterate`, total iteration count
   `MprgpIterate.totalSteps`, and Hessian multiplication count `MprgpIterate.hessianMults`.
2. **Unpreconditioned MPRGP and MPPCG**: step lengths `cgStepLen`, `cgBeta`, `sdStepLen`, step
   operators (`mprgpCgStep`, `mprgpExpStep`, `mprgpPropStep`, `mprgpProjCgStep`), combined
   iterations `mprgpStep` / `mppcgStep`, and multi-step runs `mprgpRun` / `mppcgRun`.
3. **Split preconditioning**: `splitPrecondHessian`, `splitPrecondRhs`, `precondCost`, symmetry,
   positive (semi)definiteness, cost equivalence, linear inequality box transform, and diagonal
   scaling preservation of box constraints.
4. **Preconditioned MPRGP and MPPCG**: `precondCgStepLen`, `precondCgBeta`, `precondMprgpInit`,
   `precondMprgpCgStep`, `precondMprgpExpStep`, `precondMprgpPropStep`, `precondMprgpProjCgStep`,
   `precondMprgpStep`, `precondMppcgStep`, `precondMprgpRun`, and `precondMppcgRun`, with
   stepwise specialization lemmas when `prec := fun _ v ↦ v`.

## Main declarations

- `Papers.arxiv_2507_00617.MprgpStepKind`, `Papers.arxiv_2507_00617.MprgpIterate`,
  `Papers.arxiv_2507_00617.MprgpIterate.totalSteps`,
  `Papers.arxiv_2507_00617.MprgpIterate.hessianMults`.
- `Papers.arxiv_2507_00617.mprgpCgStep`, `Papers.arxiv_2507_00617.mprgpExpStep`,
  `Papers.arxiv_2507_00617.mprgpPropStep`, `Papers.arxiv_2507_00617.mprgpProjCgStep`,
  `Papers.arxiv_2507_00617.mprgpStep`, `Papers.arxiv_2507_00617.mppcgStep`,
  `Papers.arxiv_2507_00617.mprgpRun`, `Papers.arxiv_2507_00617.mppcgRun`.
- `Papers.arxiv_2507_00617.splitPrecondHessian`, `Papers.arxiv_2507_00617.splitPrecondRhs`,
  `Papers.arxiv_2507_00617.precondCost`, `Papers.arxiv_2507_00617.precondLinearConstraint_iff`,
  `Papers.arxiv_2507_00617.diag_splitPrecond_boxSet_iff`.
- `Papers.arxiv_2507_00617.precondMprgpStep`, `Papers.arxiv_2507_00617.precondMppcgStep`,
  `Papers.arxiv_2507_00617.precondMprgpRun`, `Papers.arxiv_2507_00617.precondMppcgRun`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Sections 2, 3, and 7):
  - Algorithms 1–5: `mprgpInit`,
    `mprgpCgStep`, `mprgpExpStep`, `mprgpPropStep`, `mprgpProjCgStep`, `mprgpStep`, `mppcgStep`.
  - Section 3 (`f(\hat{x})_{\text{preconditioned}}`, `l \le L^{-T} \hat{x} \le u`, Footnote 1,
    Algorithms 6–10 –): `splitPrecondHessian`,
    `splitPrecondRhs`, `precondCost`, `precondLinearConstraint_iff`,
    `diag_splitPrecond_boxSet_iff`, `precondMprgpStep`, `precondMppcgStep`.
  - Section 7 (Hessian multiplication and step accounting): `MprgpStepKind.hessianMults`,
    `MprgpIterate.totalSteps`, `MprgpIterate.hessianMults`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00617

open Matrix Set

section IterateCarrier

/-- Kind of step executed in one MPRGP/MPPCG iteration (`arXiv:2507.00617`, Section 2 and 7). -/
inductive MprgpStepKind where
  | cg
  | expansion
  | proportioning
  deriving DecidableEq, Repr

/-- Number of Hessian matrix-vector multiplications required by one step of each kind: expansion
needs two multiplications, while CG and proportioning need one (`arXiv:2507.00617`, Section 7). -/
def MprgpStepKind.hessianMults : MprgpStepKind → ℕ
  | .cg => 1
  | .expansion => 2
  | .proportioning => 1

theorem MprgpStepKind.hessianMults_def (k : MprgpStepKind) :
    k.hessianMults = match k with
      | .cg => 1
      | .expansion => 2
      | .proportioning => 1 := by
  cases k <;> rfl

@[simp, grind =]
theorem MprgpStepKind.hessianMults_cg : MprgpStepKind.cg.hessianMults = 1 := rfl

@[simp, grind =]
theorem MprgpStepKind.hessianMults_expansion : MprgpStepKind.expansion.hessianMults = 2 := rfl

@[simp, grind =]
theorem MprgpStepKind.hessianMults_proportioning :
    MprgpStepKind.proportioning.hessianMults = 1 := rfl

/-- Iterate record for MPRGP and MPPCG algorithms (`arXiv:2507.00617`, Sections 2, 3, and 7).
For unpreconditioned algorithms `z` agrees with the free gradient `freeGrad l u x g`. -/
@[ext]
structure MprgpIterate (ι : Type*) where
  /-- Current feasible iterate $x_k$. -/
  x : ι → ℝ
  /-- Current gradient $g_k = A x_k - b$. -/
  g : ι → ℝ
  /-- Current preconditioned free gradient $z_k$. -/
  z : ι → ℝ
  /-- Current conjugate search direction $p_k$. -/
  p : ι → ℝ
  /-- Cumulative count of CG steps taken. -/
  cgSteps : ℕ := 0
  /-- Cumulative count of expansion (or projected CG) steps taken. -/
  expSteps : ℕ := 0
  /-- Cumulative count of proportioning steps taken. -/
  propSteps : ℕ := 0

/-- Total iteration count computed as the sum of CG, expansion, and proportioning step counts
(`arXiv:2507.00617`, Section 7). -/
def MprgpIterate.totalSteps {ι : Type*} (s : MprgpIterate ι) : ℕ :=
  s.cgSteps + s.expSteps + s.propSteps

theorem MprgpIterate.totalSteps_def {ι : Type*} (s : MprgpIterate ι) :
    s.totalSteps = s.cgSteps + s.expSteps + s.propSteps := rfl

@[simp, grind =]
theorem MprgpIterate.totalSteps_apply {ι : Type*} (s : MprgpIterate ι) :
    s.totalSteps = s.cgSteps + s.expSteps + s.propSteps := rfl

/-- Total Hessian matrix-vector multiplications across recorded steps: expansion steps count
twice while CG and proportioning steps count once (`arXiv:2507.00617`, Section 7). -/
def MprgpIterate.hessianMults {ι : Type*} (s : MprgpIterate ι) : ℕ :=
  s.cgSteps + 2 * s.expSteps + s.propSteps

theorem MprgpIterate.hessianMults_def {ι : Type*} (s : MprgpIterate ι) :
    s.hessianMults = s.cgSteps + 2 * s.expSteps + s.propSteps := rfl

@[simp, grind =]
theorem MprgpIterate.hessianMults_apply {ι : Type*} (s : MprgpIterate ι) :
    s.hessianMults = s.cgSteps + 2 * s.expSteps + s.propSteps := rfl

theorem MprgpIterate.totalSteps_le_hessianMults {ι : Type*} (s : MprgpIterate ι) :
    s.totalSteps ≤ s.hessianMults := by
  simp only [MprgpIterate.totalSteps_apply, MprgpIterate.hessianMults_apply]
  omega

theorem MprgpIterate.hessianMults_le_two_mul_totalSteps {ι : Type*} (s : MprgpIterate ι) :
    s.hessianMults ≤ 2 * s.totalSteps := by
  simp only [MprgpIterate.totalSteps_apply, MprgpIterate.hessianMults_apply]
  omega

end IterateCarrier

section UnpreconditionedAlgorithms

variable {ι : Type*} [Fintype ι]

/-- Unpreconditioned CG step length $\alpha_k^{cg} = g^T p / (p^T A p)$, guarded to `0` when
$p^T A p = 0$ (`arXiv:2507.00617`, Algorithm 1). -/
noncomputable def cgStepLen (A : Matrix ι ι ℝ) (g p : ι → ℝ) : ℝ :=
  if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (g ⬝ᵥ p) / (p ⬝ᵥ (A *ᵥ p))

theorem cgStepLen_def (A : Matrix ι ι ℝ) (g p : ι → ℝ) :
    cgStepLen A g p = if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (g ⬝ᵥ p) / (p ⬝ᵥ (A *ᵥ p)) := rfl

@[simp, grind =]
theorem cgStepLen_zero_right (A : Matrix ι ι ℝ) (g : ι → ℝ) : cgStepLen A g 0 = 0 := by
  simp [cgStepLen_def]

theorem cgStepLen_of_ne_zero {A : Matrix ι ι ℝ} {g p : ι → ℝ} (hp : p ⬝ᵥ (A *ᵥ p) ≠ 0) :
    cgStepLen A g p = (g ⬝ᵥ p) / (p ⬝ᵥ (A *ᵥ p)) := by
  simp [cgStepLen_def, hp]

/-- Unpreconditioned CG update parameter $\beta_k = p^T A g^f_{k+1} / (p^T A p)$, guarded to `0`
when $p^T A p = 0$ (`arXiv:2507.00617`, Algorithm 2). -/
noncomputable def cgBeta (A : Matrix ι ι ℝ) (p gfNext : ι → ℝ) : ℝ :=
  if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (p ⬝ᵥ (A *ᵥ gfNext)) / (p ⬝ᵥ (A *ᵥ p))

theorem cgBeta_def (A : Matrix ι ι ℝ) (p gfNext : ι → ℝ) :
    cgBeta A p gfNext = if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (p ⬝ᵥ (A *ᵥ gfNext)) / (p ⬝ᵥ (A *ᵥ p)) :=
  rfl

@[simp, grind =]
theorem cgBeta_zero_left (A : Matrix ι ι ℝ) (gfNext : ι → ℝ) : cgBeta A 0 gfNext = 0 := by
  simp [cgBeta_def]

theorem cgBeta_of_ne_zero {A : Matrix ι ι ℝ} {p gfNext : ι → ℝ} (hp : p ⬝ᵥ (A *ᵥ p) ≠ 0) :
    cgBeta A p gfNext = (p ⬝ᵥ (A *ᵥ gfNext)) / (p ⬝ᵥ (A *ᵥ p)) := by
  simp [cgBeta_def, hp]

/-- Steepest descent step length along `-g^c` capped by the maximal feasible step
(`arXiv:2507.00617`, Algorithm 4). -/
noncomputable def sdStepLen (A : Matrix ι ι ℝ) (l u x g : ι → ℝ) : ℝ :=
  let gc := choppedGrad l u x g
  let αsd := if gc ⬝ᵥ (A *ᵥ gc) = 0 then 0 else (g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc))
  min αsd (maxFeasibleStep l u x gc)

theorem sdStepLen_def (A : Matrix ι ι ℝ) (l u x g : ι → ℝ) :
    sdStepLen A l u x g =
      let gc := choppedGrad l u x g
      let αsd := if gc ⬝ᵥ (A *ᵥ gc) = 0 then 0 else (g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc))
      min αsd (maxFeasibleStep l u x gc) := rfl

theorem sdStepLen_eq_ite (A : Matrix ι ι ℝ) (l u x g : ι → ℝ) :
    sdStepLen A l u x g =
      let gc := choppedGrad l u x g
      let αsd := if gc ⬝ᵥ (A *ᵥ gc) = 0 then 0 else (g ⬝ᵥ gc) / (gc ⬝ᵥ (A *ᵥ gc))
      let αfeas := maxFeasibleStep l u x gc
      if αfeas < αsd then αfeas else αsd := by
  rw [sdStepLen_def]
  dsimp only
  by_cases h : maxFeasibleStep l u x (choppedGrad l u x g) <
      if choppedGrad l u x g ⬝ᵥ (A *ᵥ choppedGrad l u x g) = 0 then 0
      else (g ⬝ᵥ choppedGrad l u x g) / (choppedGrad l u x g ⬝ᵥ (A *ᵥ choppedGrad l u x g))
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (not_lt.mp h)]

/-- Initial iterate for unpreconditioned MPRGP and MPPCG (`arXiv:2507.00617`, Algorithm 1). -/
noncomputable def mprgpInit (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) : MprgpIterate ι :=
  let g₀ := qpGrad A b x₀
  let gf₀ := freeGrad l u x₀ g₀
  { x := x₀
    g := g₀
    z := gf₀
    p := gf₀
    cgSteps := 0
    expSteps := 0
    propSteps := 0 }

theorem mprgpInit_def (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    mprgpInit A b l u x₀ =
      { x := x₀
        g := qpGrad A b x₀
        z := freeGrad l u x₀ (qpGrad A b x₀)
        p := freeGrad l u x₀ (qpGrad A b x₀)
        cgSteps := 0
        expSteps := 0
        propSteps := 0 } := rfl

@[simp, grind =]
theorem mprgpInit_x (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    (mprgpInit A b l u x₀).x = x₀ := rfl

@[simp, grind =]
theorem mprgpInit_g (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    (mprgpInit A b l u x₀).g = qpGrad A b x₀ := rfl

@[simp, grind =]
theorem mprgpInit_cgSteps (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    (mprgpInit A b l u x₀).cgSteps = 0 := rfl

@[simp, grind =]
theorem mprgpInit_expSteps (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    (mprgpInit A b l u x₀).expSteps = 0 := rfl

@[simp, grind =]
theorem mprgpInit_propSteps (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    (mprgpInit A b l u x₀).propSteps = 0 := rfl

/-- Unpreconditioned conjugate gradient step (`arXiv:2507.00617`, Algorithm 2). -/
noncomputable def mprgpCgStep (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let α := cgStepLen A s.g s.p
  let xNext := s.x - α • s.p
  let gNext := s.g - α • (A *ᵥ s.p)
  let gfNext := freeGrad l u xNext gNext
  let β := cgBeta A s.p gfNext
  { x := xNext
    g := gNext
    z := gfNext
    p := gfNext - β • s.p
    cgSteps := s.cgSteps + 1
    expSteps := s.expSteps
    propSteps := s.propSteps }

theorem mprgpCgStep_def (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι) :
    mprgpCgStep A l u s =
      let α := cgStepLen A s.g s.p
      let xNext := s.x - α • s.p
      let gNext := s.g - α • (A *ᵥ s.p)
      let gfNext := freeGrad l u xNext gNext
      { x := xNext
        g := gNext
        z := gfNext
        p := gfNext - cgBeta A s.p gfNext • s.p
        cgSteps := s.cgSteps + 1
        expSteps := s.expSteps
        propSteps := s.propSteps } := rfl

/-- Unpreconditioned expansion step (`arXiv:2507.00617`, Algorithm 3). -/
noncomputable def mprgpExpStep (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let xHalf := s.x - maxFeasibleStep l u s.x s.p • s.p
  let xNext := boxProj l u (xHalf - αbar • freeGrad l u s.x s.g)
  let gNext := qpGrad A b xNext
  let gfNext := freeGrad l u xNext gNext
  { x := xNext
    g := gNext
    z := gfNext
    p := gfNext
    cgSteps := s.cgSteps
    expSteps := s.expSteps + 1
    propSteps := s.propSteps }

theorem mprgpExpStep_def (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (αbar : ℝ) (s : MprgpIterate ι) :
    mprgpExpStep A b l u αbar s =
      let xHalf := s.x - maxFeasibleStep l u s.x s.p • s.p
      let xNext := boxProj l u (xHalf - αbar • freeGrad l u s.x s.g)
      let gNext := qpGrad A b xNext
      let gfNext := freeGrad l u xNext gNext
      { x := xNext
        g := gNext
        z := gfNext
        p := gfNext
        cgSteps := s.cgSteps
        expSteps := s.expSteps + 1
        propSteps := s.propSteps } := rfl

/-- Unpreconditioned proportioning step (`arXiv:2507.00617`, Algorithm 4). -/
noncomputable def mprgpPropStep (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let gc := choppedGrad l u s.x s.g
  let α := sdStepLen A l u s.x s.g
  let xNext := s.x - α • gc
  let gNext := s.g - α • (A *ᵥ gc)
  let gfNext := freeGrad l u xNext gNext
  { x := xNext
    g := gNext
    z := gfNext
    p := gfNext
    cgSteps := s.cgSteps
    expSteps := s.expSteps
    propSteps := s.propSteps + 1 }

theorem mprgpPropStep_def (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι) :
    mprgpPropStep A l u s =
      let gc := choppedGrad l u s.x s.g
      let α := sdStepLen A l u s.x s.g
      let xNext := s.x - α • gc
      let gNext := s.g - α • (A *ᵥ gc)
      let gfNext := freeGrad l u xNext gNext
      { x := xNext
        g := gNext
        z := gfNext
        p := gfNext
        cgSteps := s.cgSteps
        expSteps := s.expSteps
        propSteps := s.propSteps + 1 } := rfl

/-- Unpreconditioned projected CG expansion step (`arXiv:2507.00617`, Algorithm 5). -/
noncomputable def mprgpProjCgStep (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let α := cgStepLen A s.g s.p
  let xNext := boxProj l u (s.x - α • s.p)
  let gNext := qpGrad A b xNext
  let gfNext := freeGrad l u xNext gNext
  { x := xNext
    g := gNext
    z := gfNext
    p := gfNext
    cgSteps := s.cgSteps
    expSteps := s.expSteps + 1
    propSteps := s.propSteps }

theorem mprgpProjCgStep_def (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (s : MprgpIterate ι) :
    mprgpProjCgStep A b l u s =
      let xNext := boxProj l u (s.x - cgStepLen A s.g s.p • s.p)
      let gNext := qpGrad A b xNext
      let gfNext := freeGrad l u xNext gNext
      { x := xNext
        g := gNext
        z := gfNext
        p := gfNext
        cgSteps := s.cgSteps
        expSteps := s.expSteps + 1
        propSteps := s.propSteps } := rfl

/-- One iteration of unpreconditioned MPRGP (`arXiv:2507.00617`, Algorithm 1). -/
noncomputable def mprgpStep (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let gc := choppedGrad l u s.x s.g
  let gf := freeGrad l u s.x s.g
  if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
    if cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p then
      mprgpCgStep A l u s
    else
      mprgpExpStep A b l u αbar s
  else
    mprgpPropStep A l u s

theorem mprgpStep_def (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ αbar : ℝ) (s : MprgpIterate ι) :
    mprgpStep A b l u Γ αbar s =
      let gc := choppedGrad l u s.x s.g
      let gf := freeGrad l u s.x s.g
      if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
        if cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p then
          mprgpCgStep A l u s
        else
          mprgpExpStep A b l u αbar s
      else
        mprgpPropStep A l u s := rfl

/-- One iteration of unpreconditioned MPPCG (`arXiv:2507.00617`, Section 2 and Algorithm 5). -/
noncomputable def mppcgStep (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let gc := choppedGrad l u s.x s.g
  let gf := freeGrad l u s.x s.g
  if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
    if cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p then
      mprgpCgStep A l u s
    else
      mprgpProjCgStep A b l u s
  else
    mprgpPropStep A l u s

theorem mppcgStep_def (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (Γ : ℝ) (s : MprgpIterate ι) :
    mppcgStep A b l u Γ s =
      let gc := choppedGrad l u s.x s.g
      let gf := freeGrad l u s.x s.g
      if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
        if cgStepLen A s.g s.p ≤ maxFeasibleStep l u s.x s.p then
          mprgpCgStep A l u s
        else
          mprgpProjCgStep A b l u s
      else
        mprgpPropStep A l u s := rfl

/-- Iterate `mprgpStep` for `k` steps starting from `mprgpInit A b l u x₀`. -/
noncomputable def mprgpRun (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    MprgpIterate ι :=
  (mprgpStep A b l u Γ αbar)^[k] (mprgpInit A b l u x₀)

@[simp, grind =]
theorem mprgpRun_zero (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) :
    mprgpRun A b l u x₀ Γ αbar 0 = mprgpInit A b l u x₀ := rfl

@[simp, grind =]
theorem mprgpRun_succ (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    mprgpRun A b l u x₀ Γ αbar (k + 1) =
      mprgpStep A b l u Γ αbar (mprgpRun A b l u x₀ Γ αbar k) :=
  Function.iterate_succ_apply' _ k _

/-- Iterate `mppcgStep` for `k` steps starting from `mprgpInit A b l u x₀`. -/
noncomputable def mppcgRun (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    MprgpIterate ι :=
  (mppcgStep A b l u Γ)^[k] (mprgpInit A b l u x₀)

@[simp, grind =]
theorem mppcgRun_zero (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ : ℝ) :
    mppcgRun A b l u x₀ Γ 0 = mprgpInit A b l u x₀ := rfl

@[simp, grind =]
theorem mppcgRun_succ (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    mppcgRun A b l u x₀ Γ (k + 1) = mppcgStep A b l u Γ (mppcgRun A b l u x₀ Γ k) :=
  Function.iterate_succ_apply' _ k _

end UnpreconditionedAlgorithms

section SplitPreconditioning

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Split-preconditioned Hessian $L^{-1} A L^{-T}$ (`arXiv:2507.00617`, Section 3). -/
noncomputable def splitPrecondHessian (A L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  L⁻¹ * A * (L⁻¹)ᵀ

theorem splitPrecondHessian_def (A L : Matrix ι ι ℝ) :
    splitPrecondHessian A L = L⁻¹ * A * (L⁻¹)ᵀ := rfl

/-- Split-preconditioned right-hand side $L^{-1} b$ (`arXiv:2507.00617`, Section 3). -/
noncomputable def splitPrecondRhs (L : Matrix ι ι ℝ) (b : ι → ℝ) : ι → ℝ :=
  L⁻¹ *ᵥ b

theorem splitPrecondRhs_def (L : Matrix ι ι ℝ) (b : ι → ℝ) :
    splitPrecondRhs L b = L⁻¹ *ᵥ b := rfl

/-- Split-preconditioned quadratic cost $\frac{1}{2} \hat{x}^T L^{-1} A L^{-T} \hat{x} -
\hat{x}^T L^{-1} b$ (`arXiv:2507.00617`, Section 3). -/
noncomputable def precondCost (A L : Matrix ι ι ℝ) (b xHat : ι → ℝ) : ℝ :=
  qpCost (splitPrecondHessian A L) (splitPrecondRhs L b) xHat

theorem precondCost_def (A L : Matrix ι ι ℝ) (b xHat : ι → ℝ) :
    precondCost A L b xHat = qpCost (splitPrecondHessian A L) (splitPrecondRhs L b) xHat := rfl

/-- Split preconditioning preserves matrix symmetry (`arXiv:2507.00617`, Section 3). -/
theorem isSymm_splitPrecondHessian {A : Matrix ι ι ℝ} (hA : A.IsSymm) (L : Matrix ι ι ℝ) :
    (splitPrecondHessian A L).IsSymm :=
  Matrix.isSymm_symmPrecond hA L

/-- Split preconditioning with an invertible factor `L` preserves positive definiteness
(`arXiv:2507.00617`, Section 3). -/
theorem posDef_splitPrecondHessian {A L : Matrix ι ι ℝ} (hA : A.PosDef) (hL : IsUnit L) :
    (splitPrecondHessian A L).PosDef := by
  simpa only [splitPrecondHessian_def, conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_symmPrecond hA hL

/-- Split preconditioning preserves positive semidefiniteness (`arXiv:2507.00617`, Section 3). -/
theorem posSemidef_splitPrecondHessian {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (L : Matrix ι ι ℝ) :
    (splitPrecondHessian A L).PosSemidef := by
  simpa only [splitPrecondHessian_def, conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same L⁻¹

/-- Equality between the split-preconditioned quadratic cost at `xHat` and the original QP cost
at `(L⁻¹)ᵀ *ᵥ xHat` (`arXiv:2507.00617`, Section 3). -/
theorem precondCost_eq_qpCost (A L : Matrix ι ι ℝ) (b xHat : ι → ℝ) :
    precondCost A L b xHat = qpCost A b ((L⁻¹)ᵀ *ᵥ xHat) := by
  simp only [precondCost_def, splitPrecondHessian_def, splitPrecondRhs_def, qpCost_apply]
  have hq : xHat ⬝ᵥ ((L⁻¹ * A * (L⁻¹)ᵀ) *ᵥ xHat) =
      ((L⁻¹)ᵀ *ᵥ xHat) ⬝ᵥ (A *ᵥ ((L⁻¹)ᵀ *ᵥ xHat)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec xHat L⁻¹ (A * (L⁻¹)ᵀ),
      ← mulVec_mulVec xHat A (L⁻¹)ᵀ, dotProduct_mulVec, mulVec_transpose L⁻¹ xHat]
  have hl : xHat ⬝ᵥ (L⁻¹ *ᵥ b) = ((L⁻¹)ᵀ *ᵥ xHat) ⬝ᵥ b := by
    rw [dotProduct_mulVec, mulVec_transpose L⁻¹ xHat]
  rw [hq, hl]

/-- Split-preconditioned cost at `Lᵀ *ᵥ x` equals the original cost at `x` when `IsUnit L`. -/
theorem precondCost_transpose_mulVec {A L : Matrix ι ι ℝ} (hL : IsUnit L) (b x : ι → ℝ) :
    precondCost A L b (Lᵀ *ᵥ x) = qpCost A b x := by
  rw [precondCost_eq_qpCost, mulVec_mulVec, ← transpose_mul,
    mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), transpose_one, one_mulVec]

/-- Split-preconditioned gradient at `Lᵀ *ᵥ x` equals `L⁻¹ *ᵥ qpGrad A b x` when `IsUnit L`. -/
theorem qpGrad_splitPrecond {A L : Matrix ι ι ℝ} (hL : IsUnit L) (b x : ι → ℝ) :
    qpGrad (splitPrecondHessian A L) (splitPrecondRhs L b) (Lᵀ *ᵥ x) = L⁻¹ *ᵥ qpGrad A b x := by
  have hcancel : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), transpose_one]
  rw [qpGrad_def, splitPrecondHessian_def, splitPrecondRhs_def, mulVec_mulVec,
    Matrix.mul_assoc (L⁻¹ * A) (L⁻¹)ᵀ Lᵀ, hcancel, Matrix.mul_one, ← mulVec_mulVec x L⁻¹ A,
    ← mulVec_sub, qpGrad_def]

/-- Transformation of the box constraints `l ≤ x ≤ u` into linear inequality constraints
`l ≤ (L⁻¹)ᵀ *ᵥ xHat ≤ u` under `xHat = Lᵀ *ᵥ x` (`arXiv:2507.00617`, Section 3). -/
theorem precondLinearConstraint_iff {L : Matrix ι ι ℝ} (hL : IsUnit L) (l u xHat : ι → ℝ) :
    (L⁻¹)ᵀ *ᵥ xHat ∈ boxSet l u ↔ ∃ x ∈ boxSet l u, Lᵀ *ᵥ x = xHat := by
  have hdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hL
  have hcancel₁ : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul L hdet, transpose_one]
  have hcancel₂ : (L⁻¹)ᵀ * Lᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv L hdet, transpose_one]
  constructor
  · intro hx
    refine ⟨(L⁻¹)ᵀ *ᵥ xHat, hx, ?_⟩
    rw [mulVec_mulVec, hcancel₁, one_mulVec]
  · rintro ⟨x, hx, rfl⟩
    rwa [mulVec_mulVec, hcancel₂, one_mulVec]

/-- Diagonal split preconditioning preserves box constraints under rescaled bounds
(`arXiv:2507.00617`, Section 3, Footnote 1). -/
theorem diag_splitPrecond_boxSet_iff {d : ι → ℝ} (hd : ∀ i, 0 < d i) (l u xHat : ι → ℝ) :
    (Matrix.diagonal d)⁻¹ᵀ *ᵥ xHat ∈ boxSet l u ↔
      xHat ∈ boxSet (fun i ↦ d i * l i) (fun i ↦ d i * u i) := by
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i).ne']
    · simp [hij]
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
    Matrix.inv_eq_right_inv hmul
  rw [hinv, diagonal_transpose, mem_boxSet_iff, mem_boxSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [mulVec_diagonal, inv_mul_eq_div, le_div_iff₀' (hd i), div_le_iff₀' (hd i)]

end SplitPreconditioning

section PreconditionedAlgorithms

variable {ι : Type*} [Fintype ι]

/-- Preconditioned CG step length $\alpha_k^{cg} = g^T z / (p^T A p)$, guarded to `0` when
$p^T A p = 0$ (`arXiv:2507.00617`, Algorithm 6). -/
noncomputable def precondCgStepLen (A : Matrix ι ι ℝ) (g z p : ι → ℝ) : ℝ :=
  if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (g ⬝ᵥ z) / (p ⬝ᵥ (A *ᵥ p))

theorem precondCgStepLen_def (A : Matrix ι ι ℝ) (g z p : ι → ℝ) :
    precondCgStepLen A g z p = if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (g ⬝ᵥ z) / (p ⬝ᵥ (A *ᵥ p)) :=
  rfl

@[simp, grind =]
theorem precondCgStepLen_zero_dir (A : Matrix ι ι ℝ) (g z : ι → ℝ) :
    precondCgStepLen A g z 0 = 0 := by
  simp [precondCgStepLen_def]

@[simp, grind =]
theorem precondCgStepLen_self (A : Matrix ι ι ℝ) (g p : ι → ℝ) :
    precondCgStepLen A g p p = cgStepLen A g p := rfl

theorem precondCgStepLen_of_ne_zero {A : Matrix ι ι ℝ} {g z p : ι → ℝ}
    (hp : p ⬝ᵥ (A *ᵥ p) ≠ 0) :
    precondCgStepLen A g z p = (g ⬝ᵥ z) / (p ⬝ᵥ (A *ᵥ p)) := by
  simp [precondCgStepLen_def, hp]

/-- Preconditioned CG update parameter $\beta_k = p^T A z_{k+1} / (p^T A p)$, guarded to `0`
when $p^T A p = 0$ (`arXiv:2507.00617`, Algorithm 7). -/
noncomputable def precondCgBeta (A : Matrix ι ι ℝ) (p zNext : ι → ℝ) : ℝ :=
  if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (p ⬝ᵥ (A *ᵥ zNext)) / (p ⬝ᵥ (A *ᵥ p))

theorem precondCgBeta_def (A : Matrix ι ι ℝ) (p zNext : ι → ℝ) :
    precondCgBeta A p zNext =
      if p ⬝ᵥ (A *ᵥ p) = 0 then 0 else (p ⬝ᵥ (A *ᵥ zNext)) / (p ⬝ᵥ (A *ᵥ p)) := rfl

theorem precondCgBeta_zero_left (A : Matrix ι ι ℝ) (zNext : ι → ℝ) :
    precondCgBeta A 0 zNext = 0 := by
  simp [precondCgBeta_def]

@[simp, grind =]
theorem precondCgBeta_eq_cgBeta (A : Matrix ι ι ℝ) (p v : ι → ℝ) :
    precondCgBeta A p v = cgBeta A p v := rfl

theorem precondCgBeta_of_ne_zero {A : Matrix ι ι ℝ} {p zNext : ι → ℝ} (hp : p ⬝ᵥ (A *ᵥ p) ≠ 0) :
    precondCgBeta A p zNext = (p ⬝ᵥ (A *ᵥ zNext)) / (p ⬝ᵥ (A *ᵥ p)) :=
  cgBeta_of_ne_zero hp

/-- Initial iterate for preconditioned MPRGP and MPPCG (`arXiv:2507.00617`, Algorithm 6). -/
noncomputable def precondMprgpInit (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) : MprgpIterate ι :=
  let g₀ := qpGrad A b x₀
  let z₀ := prec x₀ (freeGrad l u x₀ g₀)
  { x := x₀
    g := g₀
    z := z₀
    p := z₀
    cgSteps := 0
    expSteps := 0
    propSteps := 0 }

theorem precondMprgpInit_def (A : Matrix ι ι ℝ) (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (b l u x₀ : ι → ℝ) :
    precondMprgpInit A prec b l u x₀ =
      { x := x₀
        g := qpGrad A b x₀
        z := prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))
        p := prec x₀ (freeGrad l u x₀ (qpGrad A b x₀))
        cgSteps := 0
        expSteps := 0
        propSteps := 0 } := rfl

@[simp, grind =]
theorem precondMprgpInit_x (A : Matrix ι ι ℝ) (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (b l u x₀ : ι → ℝ) : (precondMprgpInit A prec b l u x₀).x = x₀ := rfl

@[simp, grind =]
theorem precondMprgpInit_g (A : Matrix ι ι ℝ) (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (b l u x₀ : ι → ℝ) : (precondMprgpInit A prec b l u x₀).g = qpGrad A b x₀ := rfl

@[simp, grind =]
theorem precondMprgpInit_id (A : Matrix ι ι ℝ) (b l u x₀ : ι → ℝ) :
    precondMprgpInit A (fun _ v ↦ v) b l u x₀ = mprgpInit A b l u x₀ := rfl

/-- Preconditioned conjugate gradient step (`arXiv:2507.00617`, Algorithm 7). -/
noncomputable def precondMprgpCgStep (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let α := precondCgStepLen A s.g s.z s.p
  let xNext := s.x - α • s.p
  let gNext := s.g - α • (A *ᵥ s.p)
  let zNext := prec xNext (freeGrad l u xNext gNext)
  let β := precondCgBeta A s.p zNext
  { x := xNext
    g := gNext
    z := zNext
    p := zNext - β • s.p
    cgSteps := s.cgSteps + 1
    expSteps := s.expSteps
    propSteps := s.propSteps }

theorem precondMprgpCgStep_def (A : Matrix ι ι ℝ) (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (l u : ι → ℝ) (s : MprgpIterate ι) :
    precondMprgpCgStep A prec l u s =
      let α := precondCgStepLen A s.g s.z s.p
      let xNext := s.x - α • s.p
      let gNext := s.g - α • (A *ᵥ s.p)
      let zNext := prec xNext (freeGrad l u xNext gNext)
      { x := xNext
        g := gNext
        z := zNext
        p := zNext - precondCgBeta A s.p zNext • s.p
        cgSteps := s.cgSteps + 1
        expSteps := s.expSteps
        propSteps := s.propSteps } := rfl

theorem precondMprgpCgStep_id {A : Matrix ι ι ℝ} {l u : ι → ℝ} {s : MprgpIterate ι}
    (hgp : s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z) :
    precondMprgpCgStep A (fun _ v ↦ v) l u s = mprgpCgStep A l u s := by
  have hα : precondCgStepLen A s.g s.z s.p = cgStepLen A s.g s.p := by
    simp only [precondCgStepLen_def, cgStepLen_def, hgp]
  rw [precondMprgpCgStep_def, mprgpCgStep_def, hα]
  ext <;> simp

/-- Preconditioned expansion step (`arXiv:2507.00617`, Algorithm 8). -/
noncomputable def precondMprgpExpStep (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let xHalf := s.x - maxFeasibleStep l u s.x s.p • s.p
  let xNext := boxProj l u (xHalf - αbar • freeGrad l u s.x s.g)
  let gNext := qpGrad A b xNext
  let zNext := prec xNext (freeGrad l u xNext gNext)
  { x := xNext
    g := gNext
    z := zNext
    p := zNext
    cgSteps := s.cgSteps
    expSteps := s.expSteps + 1
    propSteps := s.propSteps }

theorem precondMprgpExpStep_def (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (αbar : ℝ)
    (s : MprgpIterate ι) :
    precondMprgpExpStep A prec b l u αbar s =
      let xHalf := s.x - maxFeasibleStep l u s.x s.p • s.p
      let xNext := boxProj l u (xHalf - αbar • freeGrad l u s.x s.g)
      let gNext := qpGrad A b xNext
      let zNext := prec xNext (freeGrad l u xNext gNext)
      { x := xNext
        g := gNext
        z := zNext
        p := zNext
        cgSteps := s.cgSteps
        expSteps := s.expSteps + 1
        propSteps := s.propSteps } := rfl

@[simp, grind =]
theorem precondMprgpExpStep_id (A : Matrix ι ι ℝ) (b l u : ι → ℝ) (αbar : ℝ)
    (s : MprgpIterate ι) :
    precondMprgpExpStep A (fun _ v ↦ v) b l u αbar s = mprgpExpStep A b l u αbar s := rfl

/-- Preconditioned proportioning step (`arXiv:2507.00617`, Algorithm 9). -/
noncomputable def precondMprgpPropStep (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let gc := choppedGrad l u s.x s.g
  let α := sdStepLen A l u s.x s.g
  let xNext := s.x - α • gc
  let gNext := s.g - α • (A *ᵥ gc)
  let zNext := prec xNext (freeGrad l u xNext gNext)
  { x := xNext
    g := gNext
    z := zNext
    p := zNext
    cgSteps := s.cgSteps
    expSteps := s.expSteps
    propSteps := s.propSteps + 1 }

theorem precondMprgpPropStep_def (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (l u : ι → ℝ) (s : MprgpIterate ι) :
    precondMprgpPropStep A prec l u s =
      let gc := choppedGrad l u s.x s.g
      let α := sdStepLen A l u s.x s.g
      let xNext := s.x - α • gc
      let gNext := s.g - α • (A *ᵥ gc)
      let zNext := prec xNext (freeGrad l u xNext gNext)
      { x := xNext
        g := gNext
        z := zNext
        p := zNext
        cgSteps := s.cgSteps
        expSteps := s.expSteps
        propSteps := s.propSteps + 1 } := rfl

@[simp, grind =]
theorem precondMprgpPropStep_id (A : Matrix ι ι ℝ) (l u : ι → ℝ) (s : MprgpIterate ι) :
    precondMprgpPropStep A (fun _ v ↦ v) l u s = mprgpPropStep A l u s := rfl

/-- Preconditioned projected CG expansion step (`arXiv:2507.00617`, Algorithm 10). -/
noncomputable def precondMprgpProjCgStep (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (s : MprgpIterate ι) :
    MprgpIterate ι :=
  let α := precondCgStepLen A s.g s.z s.p
  let xNext := boxProj l u (s.x - α • s.p)
  let gNext := qpGrad A b xNext
  let zNext := prec xNext (freeGrad l u xNext gNext)
  { x := xNext
    g := gNext
    z := zNext
    p := zNext
    cgSteps := s.cgSteps
    expSteps := s.expSteps + 1
    propSteps := s.propSteps }

theorem precondMprgpProjCgStep_def (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (s : MprgpIterate ι) :
    precondMprgpProjCgStep A prec b l u s =
      let xNext := boxProj l u (s.x - precondCgStepLen A s.g s.z s.p • s.p)
      let gNext := qpGrad A b xNext
      let zNext := prec xNext (freeGrad l u xNext gNext)
      { x := xNext
        g := gNext
        z := zNext
        p := zNext
        cgSteps := s.cgSteps
        expSteps := s.expSteps + 1
        propSteps := s.propSteps } := rfl

theorem precondMprgpProjCgStep_id {A : Matrix ι ι ℝ} {b l u : ι → ℝ} {s : MprgpIterate ι}
    (hgp : s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z) :
    precondMprgpProjCgStep A (fun _ v ↦ v) b l u s = mprgpProjCgStep A b l u s := by
  have hα : precondCgStepLen A s.g s.z s.p = cgStepLen A s.g s.p := by
    simp only [precondCgStepLen_def, cgStepLen_def, hgp]
  ext <;> simp [precondMprgpProjCgStep_def, mprgpProjCgStep_def, hα]

/-- One iteration of preconditioned MPRGP (`arXiv:2507.00617`, Algorithm 6). -/
noncomputable def precondMprgpStep (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let gc := choppedGrad l u s.x s.g
  let gf := freeGrad l u s.x s.g
  if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
    if precondCgStepLen A s.g s.z s.p ≤ maxFeasibleStep l u s.x s.p then
      precondMprgpCgStep A prec l u s
    else
      precondMprgpExpStep A prec b l u αbar s
  else
    precondMprgpPropStep A prec l u s

theorem precondMprgpStep_def (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ αbar : ℝ)
    (s : MprgpIterate ι) :
    precondMprgpStep A prec b l u Γ αbar s =
      let gc := choppedGrad l u s.x s.g
      let gf := freeGrad l u s.x s.g
      if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
        if precondCgStepLen A s.g s.z s.p ≤ maxFeasibleStep l u s.x s.p then
          precondMprgpCgStep A prec l u s
        else
          precondMprgpExpStep A prec b l u αbar s
      else
        precondMprgpPropStep A prec l u s := rfl

theorem precondMprgpStep_id {A : Matrix ι ι ℝ} {b l u : ι → ℝ} {Γ αbar : ℝ}
    {s : MprgpIterate ι} (hgp : s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z) :
    precondMprgpStep A (fun _ v ↦ v) b l u Γ αbar s = mprgpStep A b l u Γ αbar s := by
  have hα : precondCgStepLen A s.g s.z s.p = cgStepLen A s.g s.p := by
    simp only [precondCgStepLen_def, cgStepLen_def, hgp]
  simp only [precondMprgpStep_def, mprgpStep_def, hα]
  split_ifs with h1 h2
  · exact precondMprgpCgStep_id hgp
  · rfl
  · rfl

/-- One iteration of preconditioned MPPCG (`arXiv:2507.00617`, Section 3 and Algorithm 10). -/
noncomputable def precondMppcgStep (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) : MprgpIterate ι :=
  let gc := choppedGrad l u s.x s.g
  let gf := freeGrad l u s.x s.g
  if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
    if precondCgStepLen A s.g s.z s.p ≤ maxFeasibleStep l u s.x s.p then
      precondMprgpCgStep A prec l u s
    else
      precondMprgpProjCgStep A prec b l u s
  else
    precondMprgpPropStep A prec l u s

theorem precondMppcgStep_def (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u : ι → ℝ) (Γ : ℝ)
    (s : MprgpIterate ι) :
    precondMppcgStep A prec b l u Γ s =
      let gc := choppedGrad l u s.x s.g
      let gf := freeGrad l u s.x s.g
      if gc ⬝ᵥ gc ≤ Γ ^ 2 * (gf ⬝ᵥ gf) then
        if precondCgStepLen A s.g s.z s.p ≤ maxFeasibleStep l u s.x s.p then
          precondMprgpCgStep A prec l u s
        else
          precondMprgpProjCgStep A prec b l u s
      else
        precondMprgpPropStep A prec l u s := rfl

theorem precondMppcgStep_id {A : Matrix ι ι ℝ} {b l u : ι → ℝ} {Γ : ℝ}
    {s : MprgpIterate ι} (hgp : s.g ⬝ᵥ s.p = s.g ⬝ᵥ s.z) :
    precondMppcgStep A (fun _ v ↦ v) b l u Γ s = mppcgStep A b l u Γ s := by
  have hα : precondCgStepLen A s.g s.z s.p = cgStepLen A s.g s.p := by
    simp only [precondCgStepLen_def, cgStepLen_def, hgp]
  simp only [precondMppcgStep_def, mppcgStep_def, hα]
  split_ifs with h1 h2
  · exact precondMprgpCgStep_id hgp
  · exact precondMprgpProjCgStep_id hgp
  · rfl

/-- Iterate `precondMprgpStep` for `k` steps starting from `precondMprgpInit A prec b l u x₀`. -/
noncomputable def precondMprgpRun (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    MprgpIterate ι :=
  (precondMprgpStep A prec b l u Γ αbar)^[k] (precondMprgpInit A prec b l u x₀)

@[simp, grind =]
theorem precondMprgpRun_zero (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) :
    precondMprgpRun A prec b l u x₀ Γ αbar 0 = precondMprgpInit A prec b l u x₀ := rfl

@[simp, grind =]
theorem precondMprgpRun_succ (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ αbar : ℝ) (k : ℕ) :
    precondMprgpRun A prec b l u x₀ Γ αbar (k + 1) =
      precondMprgpStep A prec b l u Γ αbar (precondMprgpRun A prec b l u x₀ Γ αbar k) :=
  Function.iterate_succ_apply' _ k _

/-- Iterate `precondMppcgStep` for `k` steps starting from `precondMprgpInit A prec b l u x₀`. -/
noncomputable def precondMppcgRun (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    MprgpIterate ι :=
  (precondMppcgStep A prec b l u Γ)^[k] (precondMprgpInit A prec b l u x₀)

@[simp, grind =]
theorem precondMppcgRun_zero (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ : ℝ) :
    precondMppcgRun A prec b l u x₀ Γ 0 = precondMprgpInit A prec b l u x₀ := rfl

@[simp, grind =]
theorem precondMppcgRun_succ (A : Matrix ι ι ℝ)
    (prec : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (b l u x₀ : ι → ℝ) (Γ : ℝ) (k : ℕ) :
    precondMppcgRun A prec b l u x₀ Γ (k + 1) =
      precondMppcgStep A prec b l u Γ (precondMppcgRun A prec b l u x₀ Γ k) :=
  Function.iterate_succ_apply' _ k _

end PreconditionedAlgorithms

end Papers.arxiv_2507_00617
