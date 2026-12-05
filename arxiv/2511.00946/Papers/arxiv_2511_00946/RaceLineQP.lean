module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fenglong Song, Roland Schwan, Yuwen Chen,
   Colin N. Jones, "Parallel KKT Solver in PIQP for Multistage Optimization",
   arXiv:2511.00946 (v1), https://arxiv.org/abs/2511.00946. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00946.TriangularSolve

/-!
# Minimum Curvature Race Line Optimization as a Multistage Arrow QP (Section 4.2)

Formalizes Section 4.2 (*Minimum Curvature Race Line Optimization*, Equations `(14)`–`(17)`,
lines 962–1083 of `ifacconf.tex`) of *Parallel KKT Solver in PIQP for
Multistage Optimization* (`arXiv:2511.00946v1`):

1. **Closed cubic-spline race line parametrization (`RaceTrackData`, `SplineCoeff`)**: models an
   $N$-segment track with centerline coordinates $(x_i^c, y_i^c)$, boundary widths $(w_i^l, w_i^r)$,
   precomputed unit/non-degenerate tangent vectors $t_i \in \mathbb{R}^2$ and right-hand normal
   vectors $n_i \in \mathbb{R}^2$, and per-segment cubic spline coefficients
   $\theta_i = [a_{xi}, b_{xi}, c_{xi}, d_{xi}, a_{yi}, b_{yi}, c_{yi}, d_{yi}]^\top
   \in \mathbb{R}^8$
   (noting the minor typographical slip $b_i$ for $b_{yi}$ in line 1017 of `ifacconf.tex`).
2. **Linearized quadratic curvature objective (`segCurvatureSq`, `raceLineObjective`)**: defines
   the curvature weights $P_{xx,i}, P_{xy,i}, P_{yy,i}$ with $z_i = (t_{xi}^2 + t_{yi}^2)^3 > 0$
   and proves nonnegativity and positive semidefiniteness of the resulting quadratic form.
3. **$C^2$ spline continuity, closed-loop closure, and track corridor constraints
   (`IsRaceLineFeasible`, Equations `(14)`–`(16)`)**: proves exact equivalence between the
   closed-loop spline problem and the coupled `MultistageQP (M)` (`M + 1 = N ≥ 2`) with global
   closure variable $g \in \mathbb{R}^8$ enforcing $g = \theta_0$ and $C^2$ continuity between
   $\theta_{N-1}$ and $g$.
4. **Arrow KKT sparsity, SPD solvability, and 3-segment closed track witness**: proves that the
   global closure variable induces nonzero stage-to-global arrow couplings at both ends of the
   horizon, that `piqpKKTMatrix` and its $p = 2$ `BlockTridiagArrowKKT` assembly are positive
   definite, and verifies strict curvature positivity, feasibility, nonzero arrow couplings, and
   `parallelKKTSolve` on a concrete 3-segment closed planar circuit.

## Main declarations

- `Papers.arxiv_2511_00946.RaceTrackData`, `Papers.arxiv_2511_00946.SplineCoeff`,
  `Papers.arxiv_2511_00946.segCurvatureSq`, `Papers.arxiv_2511_00946.raceLineObjective`,
  `Papers.arxiv_2511_00946.IsSplineContinuous`, `Papers.arxiv_2511_00946.IsSplineClosed`,
  `Papers.arxiv_2511_00946.IsTrackBoundaryValid`,
  `Papers.arxiv_2511_00946.IsRaceLineFeasible`.
- `Papers.arxiv_2511_00946.raceLineMultistageQP`,
  `Papers.arxiv_2511_00946.raceLineMultistageQP_objective`,
  `Papers.arxiv_2511_00946.raceLineMultistageQP_isFeasible_iff`,
  `Papers.arxiv_2511_00946.raceLineMultistageQP_hessian_posSemidef`,
  `Papers.arxiv_2511_00946.raceLineMultistageQP_arrow_nonzero`,
  `Papers.arxiv_2511_00946.raceLineMultistageQP_kkt_posDef_and_parallel_solve`,
  `Papers.arxiv_2511_00946.witnessCircuit3`, `Papers.arxiv_2511_00946.witnessCircuitSpline3`,
  `Papers.arxiv_2511_00946.raceWitnessPartition3`,
  `Papers.arxiv_2511_00946.raceLineWitness3_feasible_and_solve`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 4.2.1 (`ifacconf.tex` lines 1004–1040): `SplineCoeff`, `segCurvatureSq`,
    `raceLineObjective`.
  - Section 4.2.2, Eqs. `(14)`–`(16)` (`\label{eq:spline_continuity}`, lines 1042–1070):
    `IsSplineContinuous`, `IsSplineClosed`, `IsTrackBoundaryValid`, `IsRaceLineFeasible`.
  - Section 4.2.3, Eq. `(17)` (`\label{eq:qp_raceline}`, lines 1072–1083):
    `raceLineMultistageQP`, `raceLineMultistageQP_objective`, `raceLineMultistageQP_isFeasible_iff`,
    `raceLineMultistageQP_arrow_nonzero`, `raceLineMultistageQP_kkt_posDef_and_parallel_solve`.

## Formalization Notes

- None (line 1017 writes $b_i$ for $b_{yi}$ in $\theta_i$; the formalization uses the intended
  component $b_{yi}$).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_00946

/-! ### 1. Track Geometry and Cubic Spline Parametrization (Section 4.2) -/

section TrackAndSplines

/-- Discretized closed race track with `N` centerline knots (`ifacconf.tex` lines 1009–1010):
centerline coordinates $(x_i^c, y_i^c)$, left/right corridor widths $(w_i^l, w_i^r)$, and
precomputed tangent $t_i = [t_{xi}, t_{yi}]^\top$ and right-hand normal
$n_i = [n_{xi}, n_{yi}]^\top$. -/
structure RaceTrackData (N : ℕ) where
  /-- Centerline $x$-coordinate $x_i^c$ at knot $i$. -/
  xc : Fin N → ℝ
  /-- Centerline $y$-coordinate $y_i^c$ at knot $i$. -/
  yc : Fin N → ℝ
  /-- Left track boundary distance $w_i^l$ at knot $i$. -/
  wl : Fin N → ℝ
  /-- Right track boundary distance $w_i^r$ at knot $i$. -/
  wr : Fin N → ℝ
  /-- Precomputed tangent $x$-component $t_{xi}$ at knot $i$. -/
  tx : Fin N → ℝ
  /-- Precomputed tangent $y$-component $t_{yi}$ at knot $i$. -/
  ty : Fin N → ℝ
  /-- Precomputed right-hand normal $x$-component $n_{xi}$ at knot $i$. -/
  nx : Fin N → ℝ
  /-- Precomputed right-hand normal $y$-component $n_{yi}$ at knot $i$. -/
  ny : Fin N → ℝ
  /-- Non-degeneracy of precomputed heading vector $t_i \ne 0$ ($z_i = \|t_i\|^6 > 0$). -/
  htangent : ∀ i : Fin N, 0 < tx i ^ 2 + ty i ^ 2

/-- Spline coefficient vector $\theta_i = [a_{xi}, b_{xi}, c_{xi}, d_{xi}, a_{yi}, b_{yi}, c_{yi},
d_{yi}]^\top \in \mathbb{R}^8$ for one cubic spline segment (`ifacconf.tex` line 1017). -/
abbrev SplineCoeff : Type := Fin 8 → ℝ

/-- Polynomial $x_i(s) = a_{xi} + b_{xi} s + c_{xi} s^2 + d_{xi} s^3$ (`ifacconf.tex` line 1012). -/
def splineX (θ : SplineCoeff) (s : ℝ) : ℝ :=
  θ 0 + θ 1 * s + θ 2 * s ^ 2 + θ 3 * s ^ 3

/-- Polynomial $y_i(s) = a_{yi} + b_{yi} s + c_{yi} s^2 + d_{yi} s^3$ (`ifacconf.tex` line 1013). -/
def splineY (θ : SplineCoeff) (s : ℝ) : ℝ :=
  θ 4 + θ 5 * s + θ 6 * s ^ 2 + θ 7 * s ^ 3

/-- First derivative $x_i'(s) = b_{xi} + 2 c_{xi} s + 3 d_{xi} s^2$. -/
def splineXDeriv (θ : SplineCoeff) (s : ℝ) : ℝ :=
  θ 1 + 2 * θ 2 * s + 3 * θ 3 * s ^ 2

/-- First derivative $y_i'(s) = b_{yi} + 2 c_{yi} s + 3 d_{yi} s^2$. -/
def splineYDeriv (θ : SplineCoeff) (s : ℝ) : ℝ :=
  θ 5 + 2 * θ 6 * s + 3 * θ 7 * s ^ 2

/-- Second derivative $x_i''(s) = 2 c_{xi} + 6 d_{xi} s$. -/
def splineXSecondDeriv (θ : SplineCoeff) (s : ℝ) : ℝ :=
  2 * θ 2 + 6 * θ 3 * s

/-- Second derivative $y_i''(s) = 2 c_{yi} + 6 d_{yi} s$. -/
def splineYSecondDeriv (θ : SplineCoeff) (s : ℝ) : ℝ :=
  2 * θ 6 + 6 * θ 7 * s

@[simp] theorem splineX_zero (θ : SplineCoeff) : splineX θ 0 = θ 0 := by simp [splineX]
@[simp] theorem splineX_one (θ : SplineCoeff) : splineX θ 1 = θ 0 + θ 1 + θ 2 + θ 3 := by
  simp [splineX]
@[simp] theorem splineY_zero (θ : SplineCoeff) : splineY θ 0 = θ 4 := by simp [splineY]
@[simp] theorem splineY_one (θ : SplineCoeff) : splineY θ 1 = θ 4 + θ 5 + θ 6 + θ 7 := by
  simp [splineY]
@[simp] theorem splineXDeriv_zero (θ : SplineCoeff) : splineXDeriv θ 0 = θ 1 := by
  simp [splineXDeriv]
@[simp] theorem splineXDeriv_one (θ : SplineCoeff) :
    splineXDeriv θ 1 = θ 1 + 2 * θ 2 + 3 * θ 3 := by simp [splineXDeriv]
@[simp] theorem splineYDeriv_zero (θ : SplineCoeff) : splineYDeriv θ 0 = θ 5 := by
  simp [splineYDeriv]
@[simp] theorem splineYDeriv_one (θ : SplineCoeff) :
    splineYDeriv θ 1 = θ 5 + 2 * θ 6 + 3 * θ 7 := by simp [splineYDeriv]
@[simp] theorem splineXSecondDeriv_zero (θ : SplineCoeff) : splineXSecondDeriv θ 0 = 2 * θ 2 := by
  simp [splineXSecondDeriv]
@[simp] theorem splineXSecondDeriv_one (θ : SplineCoeff) :
    splineXSecondDeriv θ 1 = 2 * θ 2 + 6 * θ 3 := by simp [splineXSecondDeriv]
@[simp] theorem splineYSecondDeriv_zero (θ : SplineCoeff) : splineYSecondDeriv θ 0 = 2 * θ 6 := by
  simp [splineYSecondDeriv]
@[simp] theorem splineYSecondDeriv_one (θ : SplineCoeff) :
    splineYSecondDeriv θ 1 = 2 * θ 6 + 6 * θ 7 := by simp [splineYSecondDeriv]

end TrackAndSplines

/-! ### 2. Linearized Quadratic Curvature Objective (Section 4.2.1) -/

section CurvatureObjective

/-- Exact planar spline curvature squared $\kappa^2(s) = (x' y'' - x'' y')^2 / (x'^2 + y'^2)^3$
(`ifacconf.tex` line 1024). -/
noncomputable def exactCurvatureSq (θ : SplineCoeff) (s : ℝ) : ℝ :=
  (splineXDeriv θ s * splineYSecondDeriv θ s - splineXSecondDeriv θ s * splineYDeriv θ s) ^ 2 /
    (splineXDeriv θ s ^ 2 + splineYDeriv θ s ^ 2) ^ 3

/-- Precomputed tangent norm sixth power $z_i = (t_{xi}^2 + t_{yi}^2)^3 > 0$ (`ifacconf.tex` line
1039 under `[x'_i, y'_i]^\top \approx t_i`). -/
def curvatureSpeedCube {N : ℕ} (track : RaceTrackData N) (i : Fin N) : ℝ :=
  (track.tx i ^ 2 + track.ty i ^ 2) ^ 3

theorem curvatureSpeedCube_pos {N : ℕ} (track : RaceTrackData N) (i : Fin N) :
    0 < curvatureSpeedCube track i :=
  pow_pos (track.htangent i) 3

/-- Linearized curvature Hessian diagonal entry
$P_{xx,i} = t_{y,i}^2 / (t_{x,i}^2 + t_{y,i}^2)^3$ (`ifacconf.tex` line 1036). -/
noncomputable def curvatureWeightXX {N : ℕ} (track : RaceTrackData N) (i : Fin N) : ℝ :=
  track.ty i ^ 2 / curvatureSpeedCube track i

/-- Linearized curvature Hessian off-diagonal entry
$P_{xy,i} = -t_{x,i} t_{y,i} / (t_{x,i}^2 + t_{y,i}^2)^3$ (`ifacconf.tex` line 1037). -/
noncomputable def curvatureWeightXY {N : ℕ} (track : RaceTrackData N) (i : Fin N) : ℝ :=
  -(track.tx i * track.ty i) / curvatureSpeedCube track i

/-- Linearized curvature Hessian diagonal entry
$P_{yy,i} = t_{x,i}^2 / (t_{x,i}^2 + t_{y,i}^2)^3$ (`ifacconf.tex` line 1038). -/
noncomputable def curvatureWeightYY {N : ℕ} (track : RaceTrackData N) (i : Fin N) : ℝ :=
  track.tx i ^ 2 / curvatureSpeedCube track i

/-- Linearized quadratic squared curvature $\kappa_i^2(\theta_i, s)$ (`ifacconf.tex` lines
1024–1031). -/
noncomputable def segCurvatureSq {N : ℕ} (track : RaceTrackData N) (i : Fin N)
    (θ : SplineCoeff) (s : ℝ) : ℝ :=
  let u := splineXSecondDeriv θ s
  let v := splineYSecondDeriv θ s
  curvatureWeightXX track i * u ^ 2 + 2 * curvatureWeightXY track i * u * v +
    curvatureWeightYY track i * v ^ 2

/-- Sum-of-squares factorization of `segCurvatureSq` proving $\kappa_i^2(\theta_i, s) \ge 0$. -/
theorem segCurvatureSq_eq_sq_div {N : ℕ} (track : RaceTrackData N) (i : Fin N)
    (θ : SplineCoeff) (s : ℝ) :
    segCurvatureSq track i θ s =
      (track.ty i * splineXSecondDeriv θ s - track.tx i * splineYSecondDeriv θ s) ^ 2 /
        curvatureSpeedCube track i := by
  dsimp only [segCurvatureSq, curvatureWeightXX, curvatureWeightXY, curvatureWeightYY]
  ring

theorem segCurvatureSq_nonneg {N : ℕ} (track : RaceTrackData N) (i : Fin N)
    (θ : SplineCoeff) (s : ℝ) : 0 ≤ segCurvatureSq track i θ s := by
  rw [segCurvatureSq_eq_sq_div]
  exact div_nonneg (sq_nonneg _) (curvatureSpeedCube_pos track i).le

/-- Total knot-evaluated squared curvature objective $\sum_{i=1}^N \kappa_i^2(\theta_i, 0)$
(`ifacconf.tex` line 1078). -/
noncomputable def raceLineObjective {N : ℕ} (track : RaceTrackData N)
    (θ : Fin N → SplineCoeff) : ℝ :=
  ∑ i : Fin N, segCurvatureSq track i (θ i) 0

end CurvatureObjective

/-! ### 3. Spline Continuity, Closure, and Track Corridor Constraints (Section 4.2.2) -/

section Constraints

/-- $C^2$ continuity between adjacent spline segments $i$ and $i+1$ (`\label{eq:spline_continuity}`,
`ifacconf.tex` lines 1047–1050). -/
def IsSplineContinuous {N : ℕ} (θ : Fin N → SplineCoeff) : Prop :=
  ∀ k : Fin (N - 1),
    splineX (θ ⟨k.val, by omega⟩) 1 = splineX (θ ⟨k.val + 1, by omega⟩) 0 ∧
    splineXDeriv (θ ⟨k.val, by omega⟩) 1 = splineXDeriv (θ ⟨k.val + 1, by omega⟩) 0 ∧
    splineXSecondDeriv (θ ⟨k.val, by omega⟩) 1 = splineXSecondDeriv (θ ⟨k.val + 1, by omega⟩) 0 ∧
    splineY (θ ⟨k.val, by omega⟩) 1 = splineY (θ ⟨k.val + 1, by omega⟩) 0 ∧
    splineYDeriv (θ ⟨k.val, by omega⟩) 1 = splineYDeriv (θ ⟨k.val + 1, by omega⟩) 0 ∧
    splineYSecondDeriv (θ ⟨k.val, by omega⟩) 1 = splineYSecondDeriv (θ ⟨k.val + 1, by omega⟩) 0

/-- Closed-loop $C^2$ continuity between the last and first spline segments
(`\label{eq:spline_continuity_first_last}`, `ifacconf.tex` lines 1055–1058). -/
def IsSplineClosed {N : ℕ} (θ : Fin N → SplineCoeff) : Prop :=
  ∀ hN : 0 < N,
    let i0 : Fin N := ⟨0, hN⟩
    let iL : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    splineX (θ iL) 1 = splineX (θ i0) 0 ∧
    splineXDeriv (θ iL) 1 = splineXDeriv (θ i0) 0 ∧
    splineXSecondDeriv (θ iL) 1 = splineXSecondDeriv (θ i0) 0 ∧
    splineY (θ iL) 1 = splineY (θ i0) 0 ∧
    splineYDeriv (θ iL) 1 = splineYDeriv (θ i0) 0 ∧
    splineYSecondDeriv (θ iL) 1 = splineYSecondDeriv (θ i0) 0

/-- Track boundary corridor constraints $t_i^\top r_i = 0$ and $-w_i^l \le n_i^\top r_i \le w_i^r$
at all knots (`\label{eq:spline_constraints}`, `ifacconf.tex` lines 1061–1065). -/
def IsTrackBoundaryValid {N : ℕ} (track : RaceTrackData N) (θ : Fin N → SplineCoeff) : Prop :=
  ∀ i : Fin N,
    let rx := splineX (θ i) 0 - track.xc i
    let ry := splineY (θ i) 0 - track.yc i
    track.tx i * rx + track.ty i * ry = 0 ∧
    -track.wl i ≤ track.nx i * rx + track.ny i * ry ∧
    track.nx i * rx + track.ny i * ry ≤ track.wr i

/-- Combined feasibility predicate for the minimum curvature race line problem. -/
def IsRaceLineFeasible {N : ℕ} (track : RaceTrackData N) (θ : Fin N → SplineCoeff) : Prop :=
  IsSplineContinuous θ ∧ IsSplineClosed θ ∧ IsTrackBoundaryValid track θ

end Constraints

/-! ### 4. Multistage Arrow QP Formulation with Global Closure Variable $g \in \mathbb{R}^8$ -/

section MultistageFormulation

/-- Stage quadratic Hessian $\bar{Q}_i \in \mathbb{S}_+^8$ for knot-evaluated squared curvature
$\frac{1}{2} \theta_i^\top \bar{Q}_i \theta_i = \kappa_i^2(\theta_i, 0)$. -/
noncomputable def raceStageHessian {N : ℕ} (track : RaceTrackData N) (i : Fin N) :
    Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun a b ↦
    if a.val = 2 ∧ b.val = 2 then 8 * curvatureWeightXX track i
    else if (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) then 8 * curvatureWeightXY track i
    else if a.val = 6 ∧ b.val = 6 then 8 * curvatureWeightYY track i
    else 0

theorem raceStageHessian_quad {N : ℕ} (track : RaceTrackData N) (i : Fin N) (θ : SplineCoeff) :
    (1 / 2 : ℝ) * (θ ⬝ᵥ (raceStageHessian track i *ᵥ θ)) = segCurvatureSq track i θ 0 := by
  simp only [dotProduct, Matrix.mulVec, raceStageHessian, Matrix.of_apply, Fin.sum_univ_eight,
    segCurvatureSq, splineXSecondDeriv_zero, splineYSecondDeriv_zero]
  norm_num
  ring

theorem raceStageHessian_posSemidef {N : ℕ} (track : RaceTrackData N) (i : Fin N) :
    (raceStageHessian track i).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ?_) fun v ↦ ?_
  · ext a b; fin_cases a <;> fin_cases b <;> simp [raceStageHessian]
  · simp only [star_trivial]
    have hq := raceStageHessian_quad track i v
    have hnn := segCurvatureSq_nonneg track i v 0
    linarith

/-- Linear evaluation matrix mapping $\theta_i \in \mathbb{R}^8$ to
$[x_i(1), x_i'(1), x_i''(1), y_i(1), y_i'(1), y_i''(1)]^\top \in \mathbb{R}^6$. -/
def splineEndMat : Matrix (Fin 6) (Fin 8) ℝ :=
  ![![1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 1, 2, 3, 0, 0, 0, 0],
    ![0, 0, 2, 6, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1, 2, 3],
    ![0, 0, 0, 0, 0, 0, 2, 6]]

/-- Linear evaluation matrix mapping $\theta_i \in \mathbb{R}^8$ to
$[x_i(0), x_i'(0), x_i''(0), y_i(0), y_i'(0), y_i''(0)]^\top \in \mathbb{R}^6$. -/
def splineStartMat : Matrix (Fin 6) (Fin 8) ℝ :=
  ![![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2, 0]]

private lemma splineEndMat_mulVec (θ : SplineCoeff) :
    splineEndMat *ᵥ θ =
      ![splineX θ 1, splineXDeriv θ 1, splineXSecondDeriv θ 1,
        splineY θ 1, splineYDeriv θ 1, splineYSecondDeriv θ 1] := by
  ext r; fin_cases r <;>
    simp [splineEndMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

private lemma splineStartMat_mulVec (θ : SplineCoeff) :
    splineStartMat *ᵥ θ =
      ![splineX θ 0, splineXDeriv θ 0, splineXSecondDeriv θ 0,
        splineY θ 0, splineYDeriv θ 0, splineYSecondDeriv θ 0] := by
  ext r; fin_cases r <;>
    simp [splineStartMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

/-- Equality constraint dimension at stage `i : Fin (M + 1)` for `M ≥ 1`: stage `0` has `15`
equations (`6` continuity, `1` tangent alignment, `8` global closure coupling $\theta_0 - g = 0$),
while stages `i > 0` have `7` equations (`6` continuity/closure, `1` tangent alignment). -/
def raceEqDim (M : ℕ) (i : Fin (M + 1)) : ℕ :=
  if i.val = 0 then 15 else 7

/-- Stage equality constraint matrix $A_i$ for the closed-loop race line QP. -/
def raceA {M : ℕ} (track : RaceTrackData (M + 1)) (i : Fin (M + 1)) :
    Matrix (Fin (raceEqDim M i)) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    if i.val = 0 then
      if hr : r.val < 6 then splineEndMat ⟨r.val, hr⟩ c
      else if r.val = 6 then
        if c.val = 0 then track.tx i else if c.val = 4 then track.ty i else 0
      else if r.val - 7 = c.val then 1 else 0
    else
      if hr : r.val < 6 then splineEndMat ⟨r.val, hr⟩ c
      else if c.val = 0 then track.tx i else if c.val = 4 then track.ty i else 0

/-- Next-stage equality coupling matrix $B_k$ enforcing $C^2$ continuity between $\theta_k$ and
$\theta_{k+1}$. -/
def raceB {M : ℕ} (k : Fin M) :
    Matrix (Fin (raceEqDim M k.castSucc)) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    if hr : r.val < 6 then -splineStartMat ⟨r.val, hr⟩ c else 0

/-- Global closure coupling matrix $E_i$ enforcing $\theta_0 = g$ at stage `0` and $C^2$ closure
between $\theta_M$ and $g$ at stage `M`. -/
def raceE {M : ℕ} (i : Fin (M + 1)) :
    Matrix (Fin (raceEqDim M i)) (Fin 8) ℝ :=
  Matrix.of fun r c ↦
    if i.val = 0 then
      if 7 ≤ r.val ∧ r.val - 7 = c.val then -1 else 0
    else if i.val = M then
      if hr : r.val < 6 then -splineStartMat ⟨r.val, hr⟩ c else 0
    else 0

/-- Equality right-hand side vector $b_i$ for stage $i$. -/
def raceRhs {M : ℕ} (track : RaceTrackData (M + 1)) (i : Fin (M + 1)) :
    Fin (raceEqDim M i) → ℝ :=
  fun r ↦ if r.val = 6 then track.tx i * track.xc i + track.ty i * track.yc i else 0

/-- Track corridor inequality matrix $C_i$ at stage $i$. -/
def raceIneqMat {M : ℕ} (track : RaceTrackData (M + 1)) (i : Fin (M + 1)) :
    Matrix (Fin 2) (Fin 8) ℝ :=
  ![![track.nx i, 0, 0, 0, track.ny i, 0, 0, 0],
    ![-track.nx i, 0, 0, 0, -track.ny i, 0, 0, 0]]

/-- Track corridor inequality upper bound $h_i$ at stage $i$. -/
def raceIneqRhs {M : ℕ} (track : RaceTrackData (M + 1)) (i : Fin (M + 1)) : Fin 2 → ℝ :=
  ![track.wr i + track.nx i * track.xc i + track.ny i * track.yc i,
    track.wl i - track.nx i * track.xc i - track.ny i * track.yc i]

/-- Coupled `MultistageQP M` (`M + 1` stages, `1 ≤ M`) representing the closed-loop race line
problem (`\label{eq:qp_raceline}`, `ifacconf.tex` lines 1075–1083) with stage dimension $n_i = 8$
and global closure variable $g \in \mathbb{R}^8$ enforcing $g = \theta_0$ and $C^2$ closure
between $\theta_M$ and $g$. -/
noncomputable def raceLineMultistageQP {M : ℕ} (_hM : 1 ≤ M) (track : RaceTrackData (M + 1)) :
    MultistageQP M where
  stageDim := fun _ ↦ 8
  globalDim := 8
  eqDim := raceEqDim M
  ineqDim := fun _ ↦ 2
  Q := raceStageHessian track
  Q_posSemidef := raceStageHessian_posSemidef track
  S := fun _ ↦ 0
  T := fun _ ↦ 0
  Qg := 0
  Qg_symm := Matrix.isSymm_zero
  c := fun _ ↦ 0
  cg := 0
  A := raceA track
  B := raceB
  E := raceE
  b := raceRhs track
  C := fun k ↦ raceIneqMat track k.castSucc
  D := fun _ ↦ 0
  DN := raceIneqMat track (Fin.last M)
  F := fun _ ↦ 0
  h := raceIneqRhs track

/-- Exact equality between `(raceLineMultistageQP hM track).objective θ g` and
`raceLineObjective track θ`. -/
theorem raceLineMultistageQP_objective {M : ℕ} (hM : 1 ≤ M) (track : RaceTrackData (M + 1))
    (θ : Fin (M + 1) → SplineCoeff) (g : SplineCoeff) :
    (raceLineMultistageQP hM track).objective θ g = raceLineObjective track θ := by
  dsimp only [raceLineMultistageQP]
  rw [MultistageQP.objective_def, raceLineObjective,
    Fin.sum_univ_castSucc (fun i : Fin (M + 1) ↦ segCurvatureSq track i (θ i) 0)]
  simp only [MultistageQP.stageCost_def, MultistageQP.terminalCost_def,
    Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, mul_zero, add_zero, raceStageHessian_quad]

private lemma spline_continuity_iff (u v : SplineCoeff) :
    (∀ r : Fin 6, (splineEndMat *ᵥ u) r - (splineStartMat *ᵥ v) r = 0) ↔
      (splineX u 1 = splineX v 0 ∧
       splineXDeriv u 1 = splineXDeriv v 0 ∧
       splineXSecondDeriv u 1 = splineXSecondDeriv v 0 ∧
       splineY u 1 = splineY v 0 ∧
       splineYDeriv u 1 = splineYDeriv v 0 ∧
       splineYSecondDeriv u 1 = splineYSecondDeriv v 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    rw [splineEndMat_mulVec, splineStartMat_mulVec] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    simp only [splineX_one, splineX_zero, splineXDeriv_one, splineXDeriv_zero,
      splineXSecondDeriv_one, splineXSecondDeriv_zero, splineY_one, splineY_zero,
      splineYDeriv_one, splineYDeriv_zero, splineYSecondDeriv_one, splineYSecondDeriv_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ r
    rw [splineEndMat_mulVec, splineStartMat_mulVec]
    simp only [splineX_one, splineX_zero, splineXDeriv_one, splineXDeriv_zero,
      splineXSecondDeriv_one, splineXSecondDeriv_zero, splineY_one, splineY_zero,
      splineYDeriv_one, splineYDeriv_zero, splineYSecondDeriv_one, splineYSecondDeriv_zero]
      at hc0 hc1 hc2 hc3 hc4 hc5
    fin_cases r <;> simp <;> linarith

private lemma race_stage0_eq_iff {M : ℕ} (hM : 1 ≤ M) (track : RaceTrackData (M + 1))
    (θ : Fin (M + 1) → SplineCoeff) (g : SplineCoeff) :
    raceA track (⟨0, hM⟩ : Fin M).castSucc *ᵥ θ 0 +
      raceB ⟨0, hM⟩ *ᵥ θ ⟨1, Nat.succ_lt_succ hM⟩ +
      raceE (⟨0, hM⟩ : Fin M).castSucc *ᵥ g =
      raceRhs track (⟨0, hM⟩ : Fin M).castSucc ↔
      (splineX (θ 0) 1 = splineX (θ ⟨1, Nat.succ_lt_succ hM⟩) 0 ∧
       splineXDeriv (θ 0) 1 = splineXDeriv (θ ⟨1, Nat.succ_lt_succ hM⟩) 0 ∧
       splineXSecondDeriv (θ 0) 1 = splineXSecondDeriv (θ ⟨1, Nat.succ_lt_succ hM⟩) 0 ∧
       splineY (θ 0) 1 = splineY (θ ⟨1, Nat.succ_lt_succ hM⟩) 0 ∧
       splineYDeriv (θ 0) 1 = splineYDeriv (θ ⟨1, Nat.succ_lt_succ hM⟩) 0 ∧
       splineYSecondDeriv (θ 0) 1 = splineYSecondDeriv (θ ⟨1, Nat.succ_lt_succ hM⟩) 0) ∧
      track.tx 0 * (splineX (θ 0) 0 - track.xc 0) +
        track.ty 0 * (splineY (θ 0) 0 - track.yc 0) = 0 ∧
      g = θ 0 := by
  rw [funext_iff]
  have hrow05 : ∀ (r : Fin 6),
      (raceA track (⟨0, hM⟩ : Fin M).castSucc *ᵥ θ 0 +
        raceB ⟨0, hM⟩ *ᵥ θ ⟨1, Nat.succ_lt_succ hM⟩ +
        raceE (⟨0, hM⟩ : Fin M).castSucc *ᵥ g) ⟨r.val, by dsimp [raceEqDim]; omega⟩ =
        (splineEndMat *ᵥ θ 0) r - (splineStartMat *ᵥ θ ⟨1, Nat.succ_lt_succ hM⟩) r := fun r ↦ by
    have hr6 : r.val < 6 := r.isLt
    have hr7 : ¬ 7 ≤ r.val := by omega
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, raceA, raceB, raceE, Matrix.of_apply,
      Fin.val_castSucc, ↓reduceIte, hr6, ↓reduceDIte, hr7, false_and, Fin.sum_univ_eight]
    ring
  have hrow6 :
      (raceA track (⟨0, hM⟩ : Fin M).castSucc *ᵥ θ 0 +
        raceB ⟨0, hM⟩ *ᵥ θ ⟨1, Nat.succ_lt_succ hM⟩ +
        raceE (⟨0, hM⟩ : Fin M).castSucc *ᵥ g) ⟨6, by dsimp [raceEqDim]; omega⟩ =
        track.tx 0 * θ 0 0 + track.ty 0 * θ 0 4 := by
    have hlt6 : ¬ (6 : ℕ) < 6 := by omega
    have hge7 : ¬ 7 ≤ (6 : ℕ) := by omega
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, raceA, raceB, raceE, Matrix.of_apply,
      Fin.val_castSucc, Fin.val_zero, ↓reduceIte, hlt6, ↓reduceDIte, hge7, Fin.sum_univ_eight]
    simp
  have hrow714 : ∀ (a : Fin 8),
      (raceA track (⟨0, hM⟩ : Fin M).castSucc *ᵥ θ 0 +
        raceB ⟨0, hM⟩ *ᵥ θ ⟨1, Nat.succ_lt_succ hM⟩ +
        raceE (⟨0, hM⟩ : Fin M).castSucc *ᵥ g) ⟨a.val + 7, by dsimp [raceEqDim]; omega⟩ =
        θ 0 a - g a := fun a ↦ by
    have hlt6 : ¬ a.val + 7 < 6 := by omega
    have hne6 : a.val + 7 ≠ 6 := by omega
    have hge7 : 7 ≤ a.val + 7 := by omega
    have hsub : a.val + 7 - 7 = a.val := by omega
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, raceA, raceB, raceE, Matrix.of_apply,
      Fin.val_castSucc, Fin.val_zero, ↓reduceIte, hlt6, ↓reduceDIte, hne6, hge7, hsub, true_and,
      Fin.sum_univ_eight]
    fin_cases a <;> simp <;> ring
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have hc : ∀ r : Fin 6,
        (splineEndMat *ᵥ θ 0) r - (splineStartMat *ᵥ θ ⟨1, Nat.succ_lt_succ hM⟩) r = 0 := fun r ↦ by
      have hne6 : r.val ≠ 6 := by omega
      have hr := (hrow05 r).symm.trans (hall ⟨r.val, by dsimp [raceEqDim]; omega⟩)
      simp only [raceRhs, hne6, ↓reduceIte] at hr
      exact hr
    have hcont := (spline_continuity_iff _ _).mp hc
    have h6 : track.tx 0 * θ 0 0 + track.ty 0 * θ 0 4 =
        raceRhs track 0 ⟨6, by dsimp [raceEqDim]; omega⟩ :=
      hrow6.symm.trans (hall ⟨6, by dsimp [raceEqDim]; omega⟩)
    simp only [raceRhs, ↓reduceIte] at h6
    refine ⟨hcont, ?_, funext fun a ↦ ?_⟩
    · simp only [splineX_zero, splineY_zero]; linarith
    · have ha : θ 0 a - g a = raceRhs track 0 ⟨a.val + 7, by dsimp [raceEqDim]; omega⟩ :=
        (hrow714 a).symm.trans (hall ⟨a.val + 7, by dsimp [raceEqDim]; omega⟩)
      have hne6 : a.val + 7 ≠ 6 := by omega
      simp only [raceRhs, hne6, ↓reduceIte] at ha
      linarith
  · rintro ⟨hcont, ht0, hgeq⟩ r
    subst hgeq
    have hr := r.isLt
    dsimp [raceEqDim] at hr
    by_cases h6 : r.val < 6
    · have hreq : r = ⟨r.val, by dsimp [raceEqDim]; omega⟩ := Fin.ext rfl
      rw [hreq]
      refine (hrow05 ⟨r.val, h6⟩).trans ?_
      have hne6 : r.val ≠ 6 := by omega
      simp only [raceRhs, hne6, ↓reduceIte]
      exact (spline_continuity_iff _ _).mpr hcont ⟨r.val, h6⟩
    · by_cases heq6 : r.val = 6
      · have hreq : r = ⟨6, by dsimp [raceEqDim]; omega⟩ := Fin.ext heq6
        rw [hreq]
        refine hrow6.trans ?_
        have htx0 : track.tx (⟨0, hM⟩ : Fin M).castSucc = track.tx 0 := rfl
        have hty0 : track.ty (⟨0, hM⟩ : Fin M).castSucc = track.ty 0 := rfl
        have hxc0 : track.xc (⟨0, hM⟩ : Fin M).castSucc = track.xc 0 := rfl
        have hyc0 : track.yc (⟨0, hM⟩ : Fin M).castSucc = track.yc 0 := rfl
        simp only [raceRhs, htx0, hty0, hxc0, hyc0, ↓reduceIte, splineX_zero, splineY_zero]
          at ht0 ⊢
        linarith
      · have hge7 : 7 ≤ r.val := by omega
        let a : Fin 8 := ⟨r.val - 7, by omega⟩
        have hreq : r = ⟨a.val + 7, by dsimp [raceEqDim]; omega⟩ :=
          Fin.ext (by dsimp [a]; omega)
        rw [hreq]
        refine (hrow714 a).trans ?_
        have hne6 : a.val + 7 ≠ 6 := by omega
        simp [raceRhs, hne6]

private lemma race_interior_eq_iff {M : ℕ} (track : RaceTrackData (M + 1))
    (k : Fin M) (hk : 0 < k.val) (θ : Fin (M + 1) → SplineCoeff) (g : SplineCoeff) :
    raceA track k.castSucc *ᵥ θ k.castSucc + raceB k *ᵥ θ k.succ +
      raceE k.castSucc *ᵥ g = raceRhs track k.castSucc ↔
      (splineX (θ k.castSucc) 1 = splineX (θ k.succ) 0 ∧
       splineXDeriv (θ k.castSucc) 1 = splineXDeriv (θ k.succ) 0 ∧
       splineXSecondDeriv (θ k.castSucc) 1 = splineXSecondDeriv (θ k.succ) 0 ∧
       splineY (θ k.castSucc) 1 = splineY (θ k.succ) 0 ∧
       splineYDeriv (θ k.castSucc) 1 = splineYDeriv (θ k.succ) 0 ∧
       splineYSecondDeriv (θ k.castSucc) 1 = splineYSecondDeriv (θ k.succ) 0) ∧
      track.tx k.castSucc * (splineX (θ k.castSucc) 0 - track.xc k.castSucc) +
        track.ty k.castSucc * (splineY (θ k.castSucc) 0 - track.yc k.castSucc) = 0 := by
  rw [funext_iff]
  have hk0 : k.val ≠ 0 := hk.ne'
  have hkM : k.val ≠ M := k.isLt.ne
  have hdim : raceEqDim M k.castSucc = 7 := by simp [raceEqDim, hk0]
  have hrow05 : ∀ (r : Fin 6),
      (raceA track k.castSucc *ᵥ θ k.castSucc + raceB k *ᵥ θ k.succ +
        raceE k.castSucc *ᵥ g) ⟨r.val, by omega⟩ =
        (splineEndMat *ᵥ θ k.castSucc) r - (splineStartMat *ᵥ θ k.succ) r := fun r ↦ by
    have hr6 : r.val < 6 := r.isLt
    simp [Matrix.mulVec, dotProduct, raceA, raceB, raceE, hk0, hkM, hr6, Fin.sum_univ_eight]
    ring
  have hrow6 :
      (raceA track k.castSucc *ᵥ θ k.castSucc + raceB k *ᵥ θ k.succ +
        raceE k.castSucc *ᵥ g) ⟨6, by omega⟩ =
        track.tx k.castSucc * θ k.castSucc 0 + track.ty k.castSucc * θ k.castSucc 4 := by
    simp [Matrix.mulVec, dotProduct, raceA, raceB, raceE, hk0, hkM, Fin.sum_univ_eight]
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have hc : ∀ r : Fin 6,
        (splineEndMat *ᵥ θ k.castSucc) r - (splineStartMat *ᵥ θ k.succ) r = 0 := fun r ↦ by
      have hne6 : r.val ≠ 6 := by omega
      have hr := (hrow05 r).symm.trans (hall ⟨r.val, by omega⟩)
      simp only [raceRhs, hne6, ↓reduceIte] at hr
      exact hr
    have hcont := (spline_continuity_iff _ _).mp hc
    have h6 := hall ⟨6, by omega⟩
    rw [hrow6] at h6
    simp only [raceRhs, ↓reduceIte] at h6
    refine ⟨hcont, ?_⟩
    simp only [splineX_zero, splineY_zero]; linarith
  · rintro ⟨hcont, htL⟩ r
    have hr : r.val < 7 := by have := r.isLt; omega
    by_cases h6 : r.val < 6
    · have hreq : r = ⟨r.val, by omega⟩ := Fin.ext rfl
      rw [hreq, hrow05 ⟨r.val, h6⟩]
      have hne6 : r.val ≠ 6 := by omega
      simp only [raceRhs, hne6, ↓reduceIte]
      exact (spline_continuity_iff _ _).mpr hcont ⟨r.val, h6⟩
    · have hreq : r = ⟨(6 : ℕ), by rw [hdim]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hreq, hrow6]
      simp only [raceRhs, ↓reduceIte, splineX_zero, splineY_zero] at htL ⊢
      linarith

private lemma race_last_eq_iff {M : ℕ} (hM : 1 ≤ M) (track : RaceTrackData (M + 1))
    (θ : Fin (M + 1) → SplineCoeff) (g : SplineCoeff) :
    raceA track (Fin.last M) *ᵥ θ (Fin.last M) + raceE (Fin.last M) *ᵥ g =
      raceRhs track (Fin.last M) ↔
      (splineX (θ (Fin.last M)) 1 = splineX g 0 ∧
       splineXDeriv (θ (Fin.last M)) 1 = splineXDeriv g 0 ∧
       splineXSecondDeriv (θ (Fin.last M)) 1 = splineXSecondDeriv g 0 ∧
       splineY (θ (Fin.last M)) 1 = splineY g 0 ∧
       splineYDeriv (θ (Fin.last M)) 1 = splineYDeriv g 0 ∧
       splineYSecondDeriv (θ (Fin.last M)) 1 = splineYSecondDeriv g 0) ∧
      track.tx (Fin.last M) * (splineX (θ (Fin.last M)) 0 - track.xc (Fin.last M)) +
        track.ty (Fin.last M) * (splineY (θ (Fin.last M)) 0 - track.yc (Fin.last M)) = 0 := by
  rw [funext_iff]
  have hM0 : M ≠ 0 := by omega
  have hdim : raceEqDim M (Fin.last M) = 7 := by simp [raceEqDim, hM0]
  have hrow05 : ∀ (r : Fin 6),
      (raceA track (Fin.last M) *ᵥ θ (Fin.last M) + raceE (Fin.last M) *ᵥ g)
        ⟨r.val, by omega⟩ =
        (splineEndMat *ᵥ θ (Fin.last M)) r - (splineStartMat *ᵥ g) r := fun r ↦ by
    have hr6 : r.val < 6 := r.isLt
    simp [Matrix.mulVec, dotProduct, raceA, raceE, hM0, hr6, Fin.sum_univ_eight]
    ring
  have hrow6 :
      (raceA track (Fin.last M) *ᵥ θ (Fin.last M) + raceE (Fin.last M) *ᵥ g)
        ⟨6, by omega⟩ =
        track.tx (Fin.last M) * θ (Fin.last M) 0 + track.ty (Fin.last M) * θ (Fin.last M) 4 := by
    simp [Matrix.mulVec, dotProduct, raceA, raceE, hM0, Fin.sum_univ_eight]
  refine ⟨fun hall ↦ ?_, ?_⟩
  · have hc : ∀ r : Fin 6,
        (splineEndMat *ᵥ θ (Fin.last M)) r - (splineStartMat *ᵥ g) r = 0 := fun r ↦ by
      have hne6 : r.val ≠ 6 := by omega
      have hr := (hrow05 r).symm.trans (hall ⟨r.val, by omega⟩)
      simp only [raceRhs, hne6, ↓reduceIte] at hr
      exact hr
    have hcont := (spline_continuity_iff _ _).mp hc
    have h6 := hall ⟨6, by omega⟩
    rw [hrow6] at h6
    simp only [raceRhs, ↓reduceIte] at h6
    refine ⟨hcont, ?_⟩
    simp only [splineX_zero, splineY_zero]; linarith
  · rintro ⟨hcont, htL⟩ r
    have hr : r.val < 7 := by have := r.isLt; omega
    by_cases h6 : r.val < 6
    · have hreq : r = ⟨r.val, by omega⟩ := Fin.ext rfl
      rw [hreq, hrow05 ⟨r.val, h6⟩]
      have hne6 : r.val ≠ 6 := by omega
      simp only [raceRhs, hne6, ↓reduceIte]
      exact (spline_continuity_iff _ _).mpr hcont ⟨r.val, h6⟩
    · have hreq : r = ⟨(6 : ℕ), by rw [hdim]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hreq, hrow6]
      simp only [raceRhs, ↓reduceIte, splineX_zero, splineY_zero] at htL ⊢
      linarith

private lemma race_ineq_iff {M : ℕ} (track : RaceTrackData (M + 1))
    (i : Fin (M + 1)) (θ : SplineCoeff) :
    (∀ r : Fin 2, (raceIneqMat track i *ᵥ θ) r ≤ raceIneqRhs track i r) ↔
      -track.wl i ≤ track.nx i * (splineX θ 0 - track.xc i) +
        track.ny i * (splineY θ 0 - track.yc i) ∧
      track.nx i * (splineX θ 0 - track.xc i) +
        track.ny i * (splineY θ 0 - track.yc i) ≤ track.wr i := by
  rw [Fin.forall_fin_two]
  have h0 : (raceIneqMat track i *ᵥ θ) 0 = track.nx i * θ 0 + track.ny i * θ 4 := by
    simp [raceIneqMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  have h1 : (raceIneqMat track i *ᵥ θ) 1 = -(track.nx i * θ 0 + track.ny i * θ 4) := by
    simp [raceIneqMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  have hr0 : raceIneqRhs track i 0 =
      track.wr i + track.nx i * track.xc i + track.ny i * track.yc i := rfl
  have hr1 : raceIneqRhs track i 1 =
      track.wl i - track.nx i * track.xc i - track.ny i * track.yc i := rfl
  rw [h0, h1, hr0, hr1, splineX_zero, splineY_zero]
  constructor
  · rintro ⟨ha, hb⟩; constructor <;> linarith
  · rintro ⟨hl, hr⟩; constructor <;> linarith

/-- Exact feasibility equivalence (`ifacconf.tex` line 1082): the multistage QP with global closure
variable $g \in \mathbb{R}^8$ is feasible at $(\theta, g)$ iff $g = \theta_0$ and $\theta$ is a
feasible closed $C^2$ race line trajectory (`IsRaceLineFeasible track θ`). -/
theorem raceLineMultistageQP_isFeasible_iff {M : ℕ} (hM : 1 ≤ M) (track : RaceTrackData (M + 1))
    (θ : Fin (M + 1) → SplineCoeff) (g : SplineCoeff) :
    (raceLineMultistageQP hM track).IsFeasible θ g ↔
      g = θ 0 ∧ IsRaceLineFeasible track θ := by
  dsimp only [raceLineMultistageQP]
  rw [MultistageQP.isFeasible_iff]
  simp only [Matrix.zero_mulVec, add_zero]
  constructor
  · rintro ⟨heq, hineq, heqN, hineqN⟩
    have h0 := (race_stage0_eq_iff hM track θ g).mp (heq ⟨0, hM⟩)
    obtain ⟨hc0, ht0, hg⟩ := h0
    subst hg
    have hL := (race_last_eq_iff hM track θ (θ 0)).mp heqN
    refine ⟨rfl, fun k ↦ ?_, fun _ ↦ hL.1, fun i ↦ ?_⟩
    · by_cases hk0 : k.val = 0
      · have hkeq : k = ⟨0, hM⟩ := Fin.ext hk0
        subst hkeq; exact hc0
      · exact ((race_interior_eq_iff track k (Nat.pos_of_ne_zero hk0) θ (θ 0)).mp (heq k)).1
    · refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · refine ⟨hL.2, ?_⟩
        exact (race_ineq_iff track (Fin.last M) (θ (Fin.last M))).mp hineqN
      · have htk : track.tx k.castSucc * (splineX (θ k.castSucc) 0 - track.xc k.castSucc) +
            track.ty k.castSucc * (splineY (θ k.castSucc) 0 - track.yc k.castSucc) = 0 := by
          by_cases hk0 : k.val = 0
          · have hkeq : k = ⟨0, hM⟩ := Fin.ext hk0
            subst hkeq; exact ht0
          · exact ((race_interior_eq_iff track k (Nat.pos_of_ne_zero hk0) θ (θ 0)).mp
              (heq k)).2
        exact ⟨htk, (race_ineq_iff track k.castSucc (θ k.castSucc)).mp (hineq k)⟩
  · rintro ⟨rfl, hcont, hclosed, hbound⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
    · by_cases hk0 : k.val = 0
      · have hkeq : k = ⟨0, hM⟩ := Fin.ext hk0
        subst hkeq
        exact (race_stage0_eq_iff hM track θ (θ 0)).mpr ⟨hcont ⟨0, hM⟩, (hbound 0).1, rfl⟩
      · exact (race_interior_eq_iff track k (Nat.pos_of_ne_zero hk0) θ (θ 0)).mpr
          ⟨hcont k, (hbound k.castSucc).1⟩
    · exact (race_ineq_iff track k.castSucc (θ k.castSucc)).mpr ⟨(hbound k.castSucc).2.1,
        (hbound k.castSucc).2.2⟩
    · exact (race_last_eq_iff hM track θ (θ 0)).mpr
        ⟨hclosed (Nat.succ_pos M), (hbound (Fin.last M)).1⟩
    · exact (race_ineq_iff track (Fin.last M) (θ (Fin.last M))).mpr
        ⟨(hbound (Fin.last M)).2.1, (hbound (Fin.last M)).2.2⟩

/-- Convexity (`PosSemidef`) of the stacked Hessian `qpHessian (raceLineMultistageQP hM track)`. -/
theorem raceLineMultistageQP_hessian_posSemidef {M : ℕ} (hM : 1 ≤ M)
    (track : RaceTrackData (M + 1)) :
    (qpHessian (raceLineMultistageQP hM track)).PosSemidef := by
  let P := raceLineMultistageQP hM track
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (qpHessian_isSymm P)) fun z ↦ ?_
  have hobj := objective_eq_quadratic P (unstackStage P z) (unstackGlobal P z)
  rw [stackPrimal_unstack] at hobj
  have hlin : qpLinearCost P ⬝ᵥ z = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun ⟨o, a⟩ _ ↦ ?_
    cases o with
    | stage i => simp only [qpLinearCost_stage, mul_eq_zero]; exact Or.inl rfl
    | glob => simp only [qpLinearCost_glob, mul_eq_zero]; exact Or.inl rfl
  have hobj2 := raceLineMultistageQP_objective hM track (unstackStage P z) (unstackGlobal P z)
  simp only [star_trivial]
  have hnn : 0 ≤ raceLineObjective track (unstackStage P z) :=
    Finset.sum_nonneg fun i _ ↦ segCurvatureSq_nonneg track i _ 0
  linarith

/-- Arrow KKT coupling witness (`ifacconf.tex` line 1082): for `0 < δ`, the condensed PIQP KKT
matrix `piqpKKTMatrix (raceLineMultistageQP hM track) ρ δ Winv` has nonzero stage-to-global
off-diagonal blocks at both stage `0` and stage `Fin.last M`, producing an arrow-shaped KKT
system. -/
theorem raceLineMultistageQP_arrow_nonzero {M : ℕ} (hM : 1 ≤ M) (track : RaceTrackData (M + 1))
    {ρ δ : ℝ} (hδ : 0 < δ) (Winv : QPIneqIdx (raceLineMultistageQP hM track) → ℝ) :
    piqpKKTMatrix (raceLineMultistageQP hM track) ρ δ Winv
        ⟨OrigBlock.glob, ⟨0, Nat.succ_pos 7⟩⟩
        ⟨OrigBlock.stage 0, ⟨0, Nat.succ_pos 7⟩⟩ ≠ 0 ∧
      piqpKKTMatrix (raceLineMultistageQP hM track) ρ δ Winv
        ⟨OrigBlock.glob, ⟨0, Nat.succ_pos 7⟩⟩
        ⟨OrigBlock.stage (Fin.last M), ⟨0, Nat.succ_pos 7⟩⟩ ≠ 0 := by
  let P := raceLineMultistageQP hM track
  let g0 : QPIdx P := ⟨OrigBlock.glob, ⟨0, Nat.succ_pos 7⟩⟩
  let s0 : QPIdx P := ⟨OrigBlock.stage 0, ⟨0, Nat.succ_pos 7⟩⟩
  let sL : QPIdx P := ⟨OrigBlock.stage (Fin.last M), ⟨0, Nat.succ_pos 7⟩⟩
  have h0 : piqpKKTMatrix P ρ δ Winv g0 s0 = -(δ⁻¹) := by
    have hH0 : qpHessian P g0 s0 = 0 := rfl
    have hreg : (1 : Matrix (QPIdx P) (QPIdx P) ℝ) g0 s0 = 0 :=
      Matrix.one_apply_ne fun h ↦ by
        have hv := congrArg (fun x : QPIdx P ↦ x.1) h; simp [g0, s0] at hv
    have hineq : ((qpIneqMatrix P)ᵀ * Matrix.diagonal Winv * qpIneqMatrix P) g0 s0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hcol : ((qpIneqMatrix P)ᵀ * Matrix.diagonal Winv) g0 r = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        have hgt : (qpIneqMatrix P)ᵀ g0 r' = 0 := rfl
        rw [hgt, zero_mul]
      rw [hcol, zero_mul]
    have heq : ((qpEqMatrix P)ᵀ * qpEqMatrix P) g0 s0 = -1 := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (0 : Fin (M + 1))]
      · rw [Finset.sum_eq_single (⟨7, by dsimp [P, raceLineMultistageQP, raceEqDim]; omega⟩ :
            Fin (P.eqDim 0))]
        · change raceE (⟨0, hM⟩ : Fin M).castSucc ⟨7, by dsimp [raceEqDim]; omega⟩ ⟨0, by decide⟩ *
              raceA track (⟨0, hM⟩ : Fin M).castSucc ⟨7, by dsimp [raceEqDim]; omega⟩
                ⟨0, by decide⟩ = -1
          dsimp [raceE, raceA]
          simp
        · intro r _ hr
          have hr7 : r.val ≠ 7 := fun hv ↦ hr (Fin.ext hv)
          have hcol : (qpEqMatrix P)ᵀ g0 ⟨0, r⟩ = 0 := by
            rcases r with ⟨rv, hrv⟩
            change raceE (⟨0, hM⟩ : Fin M).castSucc ⟨rv, hrv⟩ ⟨0, by decide⟩ = 0
            dsimp [raceE]
            simp only [ite_eq_right_iff, and_imp]
            intro _
            dsimp at hr7
            omega
          rw [hcol, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro i _ hi
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hcol : qpEqMatrix P ⟨i, r⟩ s0 = 0 := by
          rcases r with ⟨rv, hrv⟩
          change (if h0 : i = 0 then raceA track i ⟨rv, hrv⟩ ⟨0, by decide⟩ else 0) = 0
          exact dite_eq_right_iff.mpr fun heq0 ↦ False.elim (hi heq0)
        rw [hcol, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [piqpKKTMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hH0, hreg, mul_zero, zero_add, heq, hineq, add_zero]
    ring
  have hL : piqpKKTMatrix P ρ δ Winv g0 sL = -(δ⁻¹) := by
    have hM0 : M ≠ 0 := by omega
    have hHL : qpHessian P g0 sL = 0 := rfl
    have hreg : (1 : Matrix (QPIdx P) (QPIdx P) ℝ) g0 sL = 0 :=
      Matrix.one_apply_ne fun h ↦ by
        have hv := congrArg (fun x : QPIdx P ↦ x.1) h; simp [g0, sL] at hv
    have hineq : ((qpIneqMatrix P)ᵀ * Matrix.diagonal Winv * qpIneqMatrix P) g0 sL = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hcol : ((qpIneqMatrix P)ᵀ * Matrix.diagonal Winv) g0 r = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        have hgt : (qpIneqMatrix P)ᵀ g0 r' = 0 := rfl
        rw [hgt, zero_mul]
      rw [hcol, zero_mul]
    have heq : ((qpEqMatrix P)ᵀ * qpEqMatrix P) g0 sL = -1 := by
      rw [Matrix.mul_apply, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (Fin.last M)]
      · rw [Finset.sum_eq_single (⟨0, by dsimp [P, raceLineMultistageQP, raceEqDim]; simp [hM0]⟩ :
            Fin (P.eqDim (Fin.last M)))]
        · have h1 : qpEqMatrix P
              ⟨Fin.last M, ⟨0, by dsimp [P, raceLineMultistageQP, raceEqDim]; simp [hM0]⟩⟩
              g0 = -1 := by
            change raceE (Fin.last M) ⟨0, by dsimp [raceEqDim]; simp [hM0]⟩ ⟨0, by decide⟩ = -1
            dsimp [raceE, splineStartMat]
            simp [hM0]
          have h2 : qpEqMatrix P
              ⟨Fin.last M, ⟨0, by dsimp [P, raceLineMultistageQP, raceEqDim]; simp [hM0]⟩⟩
              sL = 1 := by
            change (if h0 : Fin.last M = Fin.last M then
              raceA track (Fin.last M) ⟨0, by dsimp [raceEqDim]; simp [hM0]⟩
                ((⟨0, by decide⟩ : Fin 8).cast
                  (congrArg (raceLineMultistageQP hM track).stageDim h0.symm))
              else if h1 : (Fin.last M).val + 1 = (Fin.last M).val then
                raceB ⟨(Fin.last M).val, by omega⟩ ⟨0, by dsimp [raceEqDim]; simp [hM0]⟩
                  ((⟨0, by decide⟩ : Fin 8).cast
                    (congrArg (raceLineMultistageQP hM track).stageDim
                      (Fin.ext h1.symm : Fin.last M = Fin.succ ⟨(Fin.last M).val, by omega⟩)))
              else 0) = 1
            dsimp [raceA, splineEndMat]
            rw [dite_eq_left rfl]
            split_ifs <;> rfl
          dsimp [Matrix.transpose_apply]
          rw [h1, h2]
          norm_num
        · intro r _ hr
          have hr0 : r.val ≠ 0 := fun hv ↦ hr (Fin.ext hv)
          have hcol : (qpEqMatrix P)ᵀ g0 ⟨Fin.last M, r⟩ = 0 := by
            rcases r with ⟨rv, hrv⟩
            change raceE (Fin.last M) ⟨rv, hrv⟩ ⟨0, by decide⟩ = 0
            dsimp [raceE]
            simp only [hM0, ↓reduceIte, dite_eq_right_iff]
            intro hr6
            dsimp at hr0 hr6
            interval_cases rv
            · exact False.elim (hr0 rfl)
            all_goals simp [splineStartMat]
          rw [hcol, zero_mul]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro i _ hi
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hiM : i.val ≠ M := fun hv ↦ hi (Fin.ext hv)
        by_cases hi0 : i.val = 0
        · by_cases hr7 : 7 ≤ r.val
          · have hcol : qpEqMatrix P ⟨i, r⟩ sL = 0 := by
              rcases r with ⟨rv, hrv⟩
              dsimp at hr7
              change (if h0 : i = Fin.last M then raceA track i ⟨rv, hrv⟩ ⟨0, by decide⟩
                else if h1 : i.val + 1 = M then
                  raceB ⟨i.val, by omega⟩ ⟨rv, hrv⟩ ⟨0, by decide⟩ else 0) = 0
              have hnot6 : ¬ rv < 6 := by omega
              simp [hi, hnot6, raceB]
            rw [hcol, mul_zero]
          · have hcol : (qpEqMatrix P)ᵀ g0 ⟨i, r⟩ = 0 := by
              rcases r with ⟨rv, hrv⟩
              change raceE i ⟨rv, hrv⟩ ⟨0, by decide⟩ = 0
              dsimp [raceE]
              simp [hi0, hr7]
            rw [hcol, zero_mul]
        · have hcol : (qpEqMatrix P)ᵀ g0 ⟨i, r⟩ = 0 := by
            rcases r with ⟨rv, hrv⟩
            change raceE i ⟨rv, hrv⟩ ⟨0, by decide⟩ = 0
            dsimp [raceE]
            simp [hi0, hiM]
          rw [hcol, zero_mul]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [piqpKKTMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hHL, hreg, mul_zero, zero_add, heq, hineq, add_zero]
    ring
  change piqpKKTMatrix P ρ δ Winv g0 s0 ≠ 0 ∧ piqpKKTMatrix P ρ δ Winv g0 sL ≠ 0
  rw [h0, hL]
  exact ⟨neg_ne_zero.mpr (inv_ne_zero hδ.ne'), neg_ne_zero.mpr (inv_ne_zero hδ.ne')⟩

/-- Positive definiteness and parallel triangular-solve correctness for `raceLineMultistageQP`. -/
theorem raceLineMultistageQP_kkt_posDef_and_parallel_solve {M : ℕ} (hM : 1 ≤ M)
    (track : RaceTrackData (M + 1)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {Winv : QPIneqIdx (raceLineMultistageQP hM track) → ℝ} (hW : ∀ r, 0 ≤ Winv r)
    {part : BlockPartition} (hpart : PartEquivQP (raceLineMultistageQP hM track) part)
    (r : part.OrigIdx → ℝ) :
    let K := piqpToBlockTridiagArrowKKT (raceLineMultistageQP hM track) ρ δ Winv hpart
    ∃ hPsi : K.toMatrix.PosDef, K.toMatrix *ᵥ parallelKKTSolve K hPsi r = r := by
  have hPsi := piqpToBlockTridiagArrowKKT_toMatrix_posDef (raceLineMultistageQP hM track) hpart
    (raceLineMultistageQP_hessian_posSemidef hM track) hρ hδ hW
  exact ⟨hPsi, toMatrix_mulVec_parallelKKTSolve _ hPsi r⟩

end MultistageFormulation

/-! ### 5. Concrete 3-Segment Closed Circuit Witness -/

section RaceLineWitness

/-- Concrete 3-segment closed planar circuit (`N = 3`, `M = 2`) with distinct non-collinear
centerline knots $(1, -1/2), (-1/2, -1/2), (-1/2, 1)$, unit tangents/normals, and corridor
widths `wl = wr = 1`. -/
noncomputable def witnessCircuit3 : RaceTrackData 3 where
  xc := ![1, -(1 / 2 : ℝ), -(1 / 2 : ℝ)]
  yc := ![-(1 / 2 : ℝ), -(1 / 2 : ℝ), 1]
  wl := ![1, 1, 1]
  wr := ![1, 1, 1]
  tx := ![0, 1, 0]
  ty := ![-1, 0, 1]
  nx := ![1, 0, -1]
  ny := ![0, 1, 0]
  htangent := fun i ↦ by fin_cases i <;> norm_num

/-- Non-degenerate 3-periodic $C^2$ cubic spline interpolating the centerline knots of
`witnessCircuit3`, with strictly positive linearized curvature objective (`54 > 0`). -/
noncomputable def witnessCircuitSpline3 : Fin 3 → SplineCoeff :=
  ![![1, 0, -3, (3 / 2 : ℝ), -(1 / 2 : ℝ), -(3 / 2 : ℝ), (3 / 2 : ℝ), 0],
    ![-(1 / 2 : ℝ), -(3 / 2 : ℝ), (3 / 2 : ℝ), 0,
      -(1 / 2 : ℝ), (3 / 2 : ℝ), (3 / 2 : ℝ), -(3 / 2 : ℝ)],
    ![-(1 / 2 : ℝ), (3 / 2 : ℝ), (3 / 2 : ℝ), -(3 / 2 : ℝ), 1, 0, -3, (3 / 2 : ℝ)]]

/-- Concrete $p = 2$ thread partition (`segLen = ![1, 1]`, `sepDim = ![8]`, `globalDim = 8`) for
the 3-segment closed race-line QP (`M = 2`). -/
def raceWitnessPartition3 : BlockPartition :=
  ⟨2, by decide, ![1, 1], fun k ↦ by fin_cases k <;> decide, fun _ _ ↦ 8, ![8], 8⟩

/-- Compatibility `PartEquivQP` between `raceLineMultistageQP (by decide : 1 ≤ 2) witnessCircuit3`
and the $p = 2$ partition `raceWitnessPartition3`. -/
theorem raceWitness3_partEquivQP :
    PartEquivQP (raceLineMultistageQP (by decide : 1 ≤ 2) witnessCircuit3)
      raceWitnessPartition3 := by
  have hhor : raceWitnessPartition3.horizon = 2 := by
    rw [raceWitnessPartition3.horizon_def]
    change ∑ k : Fin 2, (![1, 1] : Fin 2 → ℕ) k + (2 - 1) - 1 = 2
    simp [Fin.sum_univ_two]
  refine ⟨hhor, rfl, fun i ↦ ?_⟩
  obtain ⟨b, hb⟩ := raceWitnessPartition3.blockEquiv.surjective
    (.stage (i.cast (congrArg (· + 1) hhor.symm)))
  rw [← hb, raceWitnessPartition3.origBlockDim_blockEquiv b]
  cases b with | seg _ _ => rfl | sep s => fin_cases s; rfl | glob => nomatch hb

/-- End-to-end non-vacuity verification on `witnessCircuit3` (`N = 3`, `M = 2`, `p = 2` threads):
proves strict positivity of `raceLineObjective`, `IsRaceLineFeasible`, multistage QP feasibility
with global closure variable $g = \theta_0$, nonzero arrow couplings at both ends of the horizon,
positive definiteness of the $p = 2$ condensed KKT matrix, and exact nonzero solution recovery
by `parallelKKTSolve`. -/
theorem raceLineWitness3_feasible_and_solve :
    let P := raceLineMultistageQP (by decide : 1 ≤ 2) witnessCircuit3
    let K := piqpToBlockTridiagArrowKKT P 1 1 (fun _ ↦ (1 / 2 : ℝ)) raceWitness3_partEquivQP
    0 < raceLineObjective witnessCircuit3 witnessCircuitSpline3 ∧
      IsRaceLineFeasible witnessCircuit3 witnessCircuitSpline3 ∧
      P.IsFeasible witnessCircuitSpline3 (witnessCircuitSpline3 0) ∧
      (piqpKKTMatrix P 1 1 (fun _ ↦ (1 / 2 : ℝ))
          ⟨.glob, ⟨0, by decide⟩⟩ ⟨.stage 0, ⟨0, by decide⟩⟩ ≠ 0 ∧
        piqpKKTMatrix P 1 1 (fun _ ↦ (1 / 2 : ℝ))
          ⟨.glob, ⟨0, by decide⟩⟩ ⟨.stage (Fin.last 2), ⟨0, by decide⟩⟩ ≠ 0) ∧
      ∃ hPsi : K.toMatrix.PosDef,
        K.toMatrix *ᵥ parallelKKTSolve K hPsi (fun _ ↦ 1) = (fun _ ↦ 1) ∧
        parallelKKTSolve K hPsi (fun _ ↦ 1) ≠ 0 := by
  let P := raceLineMultistageQP (by decide : 1 ≤ 2) witnessCircuit3
  let K := piqpToBlockTridiagArrowKKT P 1 1 (fun _ ↦ (1 / 2 : ℝ)) raceWitness3_partEquivQP
  have hobj : 0 < raceLineObjective witnessCircuit3 witnessCircuitSpline3 := by
    simp only [raceLineObjective, Fin.sum_univ_three, segCurvatureSq, curvatureWeightXX,
      curvatureWeightXY, curvatureWeightYY, curvatureSpeedCube, splineXSecondDeriv_zero,
      splineYSecondDeriv_zero, witnessCircuit3, witnessCircuitSpline3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hfeas : IsRaceLineFeasible witnessCircuit3 witnessCircuitSpline3 := by
    refine ⟨fun k ↦ ?_, fun _ ↦ ?_, fun i ↦ ?_⟩
    · fin_cases k <;>
        simp [splineX_one, splineX_zero, splineXDeriv_one, splineXDeriv_zero,
          splineXSecondDeriv_one, splineXSecondDeriv_zero, splineY_one, splineY_zero,
          splineYDeriv_one, splineYDeriv_zero, splineYSecondDeriv_one, splineYSecondDeriv_zero,
          witnessCircuitSpline3] <;> norm_num
    · simp [splineX_one, splineX_zero, splineXDeriv_one, splineXDeriv_zero,
        splineXSecondDeriv_one, splineXSecondDeriv_zero, splineY_one, splineY_zero,
        splineYDeriv_one, splineYDeriv_zero, splineYSecondDeriv_one, splineYSecondDeriv_zero,
        witnessCircuitSpline3]
      norm_num
    · fin_cases i <;>
        simp [splineX_zero, splineY_zero, witnessCircuit3, witnessCircuitSpline3]
  have hqpfeas : P.IsFeasible witnessCircuitSpline3 (witnessCircuitSpline3 0) :=
    (raceLineMultistageQP_isFeasible_iff (by decide : 1 ≤ 2) witnessCircuit3
      witnessCircuitSpline3 (witnessCircuitSpline3 0)).mpr ⟨rfl, hfeas⟩
  have harrow := raceLineMultistageQP_arrow_nonzero (by decide : 1 ≤ 2) witnessCircuit3
    (ρ := 1) one_pos (fun _ ↦ (1 / 2 : ℝ))
  obtain ⟨hPsi, hsol⟩ := raceLineMultistageQP_kkt_posDef_and_parallel_solve (by decide : 1 ≤ 2)
    witnessCircuit3 one_pos one_pos (Winv := fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    raceWitness3_partEquivQP (fun _ ↦ 1)
  refine ⟨hobj, hfeas, hqpfeas, harrow, hPsi, hsol, fun h0 ↦ ?_⟩
  rw [h0, Matrix.mulVec_zero] at hsol
  have h1 := congrFun hsol
    (raceWitness3_partEquivQP.origIdxEquiv.symm ⟨OrigBlock.glob, ⟨0, Nat.succ_pos 7⟩⟩)
  norm_num at h1

end RaceLineWitness

end Papers.arxiv_2511_00946
