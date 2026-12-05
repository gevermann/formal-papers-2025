module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Marijan Marković, "A condition equivalent to the Hölder
   continuity of harmonic functions on unbounded Lipschitz domains",
   arXiv:2507.14511 (v1, 2025-07-19), https://arxiv.org/abs/2507.14511v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2507_14511/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.GraphDomain

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Strict Epigraph Coordinates, Sets, and Isometric Bridge to `TauCeti.normalEpigraph`

This module formalizes the basic coordinate and domain infrastructure for strict epigraph domains
$E_\Psi = \{x = (x', x_N) \in \mathbb{R}^N : x' \in \mathbb{R}^{N-1},\, x_N > \Psi(x')\}$
in `EuclideanSpace ℝ (Fin (n + 1))` ($N = n + 1 \ge 1$, including the $1$-dimensional case $n = 0$),
from Markovi\'c (`arXiv:2507.14511v1`).

## Main declarations

* `Papers.arxiv_2507_14511.epigraphProj`, `Papers.arxiv_2507_14511.epigraphLast`,
  `Papers.arxiv_2507_14511.epigraphPoint`, `Papers.arxiv_2507_14511.verticalUnitVec`,
  `Papers.arxiv_2507_14511.verticalShift`: horizontal projection $x \mapsto x'$, vertical
  coordinate $x \mapsto x_N$, point assembly $(x', t) \mapsto (x', t)$, vertical unit basis vector
  $\mathbf{e}_N$, and vertical translation $x \mapsto x + t\mathbf{e}_N$, with `@[simp, grind =]`
  coordinate, norm-squared, and derivative APIs.
* `Papers.arxiv_2507_14511.strictEpigraph`, `Papers.arxiv_2507_14511.closedEpigraph`,
  `Papers.arxiv_2507_14511.epigraphGraph`,
  `Papers.arxiv_2507_14511.epigraphEquivNormalEpigraph`: the strict epigraph $E_\Psi$, closed
  epigraph, graph $\{(x', \Psi(x'))\}$, and linear isometric equivalence to
  `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` identifying `strictEpigraph Ψ` with
  `TauCeti.normalEpigraph ⟨Ψ, hΨ⟩`.

## Source correspondence

Corresponds to `Harmonic_on_Epigraph.tex` (`arXiv:2507.14511v1`), Section 1 (`\label{TH.MAIN}`
setup) and Section 2 preliminaries: `Papers.arxiv_2507_14511.epigraphProj`,
`Papers.arxiv_2507_14511.epigraphLast`, `Papers.arxiv_2507_14511.epigraphPoint`,
`Papers.arxiv_2507_14511.verticalUnitVec`, `Papers.arxiv_2507_14511.verticalShift`,
`Papers.arxiv_2507_14511.strictEpigraph`, `Papers.arxiv_2507_14511.closedEpigraph`,
`Papers.arxiv_2507_14511.epigraphGraph`, and
`Papers.arxiv_2507_14511.epigraphEquivNormalEpigraph`.

## Formalization Notes

None (the Part III horizontal-segment distance counterexample and repair are in
`Papers.arxiv_2507_14511.EpigraphDistance`).
-/

public section

namespace Papers.arxiv_2507_14511

open Metric Real Set
open scoped NNReal RealInnerProductSpace

/-! ### 1. Coordinates, Points, and Vertical Shifts -/

section Coordinates

/-- Horizontal projection $x \mapsto x'$ from $\mathbb{R}^{n+1}$ onto $\mathbb{R}^n$, sending a
point to its first $n$ coordinates. -/
noncomputable def epigraphProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x i.castSucc)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  cont := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    exact (EuclideanSpace.proj i.castSucc).continuous

/-- Defining formula for `epigraphProj`. -/
theorem epigraphProj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    epigraphProj n x = (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x i.castSucc) := by
  rw [epigraphProj]
  rfl

/-- Coordinate evaluation of `epigraphProj`. -/
@[simp, grind =]
theorem epigraphProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    epigraphProj n x i = x i.castSucc := by
  rw [epigraphProj_def]
  rfl

/-- Last-coordinate linear functional $x \mapsto x_N$ on $\mathbb{R}^{n+1}$. -/
noncomputable def epigraphLast (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last n)

/-- Defining formula for `epigraphLast`. -/
theorem epigraphLast_def (n : ℕ) :
    epigraphLast n = EuclideanSpace.proj (Fin.last n) := by
  rw [epigraphLast]

/-- Evaluation of `epigraphLast` at a point. -/
theorem epigraphLast_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    epigraphLast n x = x (Fin.last n) := by
  rw [epigraphLast_def]
  rfl

/-- Point assembly $(x', t) \mapsto (x', t) \in \mathbb{R}^{n+1}$ inserting $t$ as the last
coordinate of $x' \in \mathbb{R}^n$. -/
noncomputable def epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    ((Fin.last n).insertNth (α := fun _ ↦ ℝ) t (EuclideanSpace.equiv (Fin n) ℝ x'))

/-- Defining formula for `epigraphPoint`. -/
theorem epigraphPoint_def (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphPoint n x' t =
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        ((Fin.last n).insertNth (α := fun _ ↦ ℝ) t (EuclideanSpace.equiv (Fin n) ℝ x')) := by
  rw [epigraphPoint]

/-- The last coordinate of `epigraphPoint n x' t` is `t`. -/
@[simp, grind =]
theorem epigraphPoint_last (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphPoint n x' t (Fin.last n) = t := by
  simp [epigraphPoint_def]

/-- The `i.castSucc` coordinate of `epigraphPoint n x' t` is `x' i`. -/
@[simp, grind =]
theorem epigraphPoint_castSucc (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    epigraphPoint n x' t i.castSucc = x' i := by
  simp [epigraphPoint_def]

/-- The horizontal projection of `epigraphPoint n x' t` is `x'`. -/
@[simp, grind =]
theorem epigraphProj_epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphProj n (epigraphPoint n x' t) = x' := by
  ext i
  simp

/-- The last coordinate of `epigraphPoint n x' t` via `epigraphLast` is `t`. -/
@[simp, grind =]
theorem epigraphLast_epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphLast n (epigraphPoint n x' t) = t := by
  rw [epigraphLast_apply, epigraphPoint_last]

/-- Reassembling `epigraphProj n x` and `epigraphLast n x` recovers `x`. -/
@[simp, grind =]
theorem epigraphPoint_epigraphProj_epigraphLast (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    epigraphPoint n (epigraphProj n x) (epigraphLast n x) = x := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [epigraphLast_apply]
  | cast i => simp

/-- Extensionality for `EuclideanSpace ℝ (Fin (n + 1))` in terms of `epigraphProj` and
`epigraphLast`. -/
theorem epigraph_ext {n : ℕ} {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hproj : epigraphProj n x = epigraphProj n y)
    (hlast : epigraphLast n x = epigraphLast n y) : x = y := by
  rw [← epigraphPoint_epigraphProj_epigraphLast n x,
    ← epigraphPoint_epigraphProj_epigraphLast n y, hproj, hlast]

/-- Injectivity of `epigraphPoint n`. -/
@[simp]
theorem epigraphPoint_inj {n : ℕ} {x' y' : EuclideanSpace ℝ (Fin n)} {s t : ℝ} :
    epigraphPoint n x' s = epigraphPoint n y' t ↔ x' = y' ∧ s = t := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hp := congrArg (epigraphProj n) h
      simpa using hp
    · have hl := congrArg (epigraphLast n) h
      simpa using hl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `epigraphPoint n` sends `(0, 0)` to `0`. -/
@[simp]
theorem epigraphPoint_zero (n : ℕ) : epigraphPoint n 0 0 = 0 := by
  apply epigraph_ext <;> simp

/-- Additivity of `epigraphPoint n`. -/
theorem epigraphPoint_add (n : ℕ) (x' y' : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    epigraphPoint n (x' + y') (s + t) = epigraphPoint n x' s + epigraphPoint n y' t := by
  apply epigraph_ext <;> simp

/-- Subtractivity of `epigraphPoint n`. -/
theorem epigraphPoint_sub (n : ℕ) (x' y' : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    epigraphPoint n (x' - y') (s - t) = epigraphPoint n x' s - epigraphPoint n y' t := by
  apply epigraph_ext <;> simp

/-- Scalar multiplication law for `epigraphPoint n`. -/
theorem epigraphPoint_smul (n : ℕ) (c : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphPoint n (c • x') (c * t) = c • epigraphPoint n x' t := by
  apply epigraph_ext <;> simp

/-- Continuity of `epigraphPoint n` in both arguments. -/
@[fun_prop]
theorem continuous_epigraphPoint (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ epigraphPoint n p.1 p.2) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ epigraphPoint n p.1 p.2) =
        fun p ↦ (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          ((Fin.last n).insertNth (α := fun _ ↦ ℝ) p.2 (EuclideanSpace.equiv (Fin n) ℝ p.1)) := by
    funext p
    exact epigraphPoint_def n p.1 p.2
  rw [heq]
  refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun j ↦ ?_
  induction j using Fin.lastCases with
  | last =>
    simpa only [Fin.insertNth_apply_same] using continuous_snd
  | cast i =>
    have hproj :
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (Fin.last n).insertNth (α := fun _ ↦ ℝ) q.2 (EuclideanSpace.equiv (Fin n) ℝ q.1)
            i.castSucc) = fun q ↦ q.1 i := by
      funext q
      simp
    rw [hproj]
    exact (EuclideanSpace.proj i).continuous.comp continuous_fst

/-- The last standard basis vector $\mathbf{e}_N$ in $\mathbb{R}^{n+1}$. -/
noncomputable def verticalUnitVec (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) 1

/-- Defining formula for `verticalUnitVec`. -/
theorem verticalUnitVec_def (n : ℕ) :
    verticalUnitVec n = EuclideanSpace.single (Fin.last n) 1 := by
  rw [verticalUnitVec]

/-- The last coordinate of `verticalUnitVec n` is `1`. -/
@[simp, grind =]
theorem verticalUnitVec_last (n : ℕ) : verticalUnitVec n (Fin.last n) = 1 := by
  simp [verticalUnitVec_def]

/-- All horizontal coordinates of `verticalUnitVec n` vanish. -/
@[simp, grind =]
theorem verticalUnitVec_castSucc (n : ℕ) (i : Fin n) :
    verticalUnitVec n i.castSucc = 0 := by
  simp [verticalUnitVec_def, Fin.castSucc_ne_last i]

/-- The horizontal projection of `verticalUnitVec n` is `0`. -/
@[simp, grind =]
theorem epigraphProj_verticalUnitVec (n : ℕ) :
    epigraphProj n (verticalUnitVec n) = 0 := by
  ext i
  simp

/-- The last coordinate of `verticalUnitVec n` via `epigraphLast` is `1`. -/
@[simp, grind =]
theorem epigraphLast_verticalUnitVec (n : ℕ) :
    epigraphLast n (verticalUnitVec n) = 1 := by
  rw [epigraphLast_apply, verticalUnitVec_last]

/-- `verticalUnitVec n` equals `epigraphPoint n 0 1`. -/
theorem verticalUnitVec_eq_epigraphPoint (n : ℕ) :
    verticalUnitVec n = epigraphPoint n 0 1 := by
  apply epigraph_ext <;> simp

/-- `verticalUnitVec n` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_verticalUnitVec (n : ℕ) : ‖verticalUnitVec n‖ = 1 := by
  simp [verticalUnitVec_def]

/-- `verticalUnitVec n` is nonzero. -/
theorem verticalUnitVec_ne_zero (n : ℕ) : verticalUnitVec n ≠ 0 := by
  intro h
  have h1 := norm_verticalUnitVec n
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Inner product on the right with `verticalUnitVec n` extracts `epigraphLast n`. -/
@[simp]
theorem inner_verticalUnitVec_right (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, verticalUnitVec n⟫ = epigraphLast n x := by
  simp [verticalUnitVec_def, EuclideanSpace.inner_single_right, epigraphLast_apply]

/-- Inner product on the left with `verticalUnitVec n` extracts `epigraphLast n`. -/
@[simp]
theorem inner_verticalUnitVec_left (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪verticalUnitVec n, x⟫ = epigraphLast n x := by
  rw [real_inner_comm, inner_verticalUnitVec_right]

/-- Vertical translation $x_t = x + t\mathbf{e}_N$ along the last coordinate axis. -/
noncomputable def verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  x + t • verticalUnitVec n

/-- Defining formula for `verticalShift`. -/
theorem verticalShift_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    verticalShift n x t = x + t • verticalUnitVec n := by
  rw [verticalShift]

/-- The last coordinate of `verticalShift n x t` is `x (Fin.last n) + t`. -/
@[simp, grind =]
theorem verticalShift_last (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    verticalShift n x t (Fin.last n) = x (Fin.last n) + t := by
  simp [verticalShift_def]

/-- The `i.castSucc` coordinate of `verticalShift n x t` is unchanged. -/
@[simp, grind =]
theorem verticalShift_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) (i : Fin n) :
    verticalShift n x t i.castSucc = x i.castSucc := by
  simp [verticalShift_def]

/-- Vertical shifts preserve `epigraphProj`. -/
@[simp, grind =]
theorem epigraphProj_verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    epigraphProj n (verticalShift n x t) = epigraphProj n x := by
  ext i
  simp

/-- Vertical shifts add `t` to `epigraphLast`. -/
@[simp, grind =]
theorem epigraphLast_verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    epigraphLast n (verticalShift n x t) = epigraphLast n x + t := by
  rw [epigraphLast_apply, verticalShift_last, epigraphLast_apply]

/-- Zero vertical shift is the identity. -/
@[simp, grind =]
theorem verticalShift_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    verticalShift n x 0 = x := by
  simp [verticalShift_def]

/-- Iterated vertical shifts add their displacements. -/
@[simp, grind =]
theorem verticalShift_add (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (s t : ℝ) :
    verticalShift n (verticalShift n x s) t = verticalShift n x (s + t) := by
  simp [verticalShift_def, add_smul, add_assoc]

/-- Vertical shift of `epigraphPoint n x' s` adds to the height coordinate. -/
@[simp, grind =]
theorem verticalShift_epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    verticalShift n (epigraphPoint n x' s) t = epigraphPoint n x' (s + t) := by
  apply epigraph_ext <;> simp

/-- `verticalShift` by `-t` inverts `verticalShift` by `t`. -/
theorem verticalShift_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    verticalShift n (verticalShift n x t) (-t) = x := by
  simp

/-- Norm of the displacement `verticalShift n x t - x`. -/
@[simp, grind =]
theorem norm_verticalShift_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    ‖verticalShift n x t - x‖ = |t| := by
  rw [verticalShift_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_verticalUnitVec,
    mul_one]

/-- Norm of `x - verticalShift n x t`. -/
theorem norm_sub_verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    ‖x - verticalShift n x t‖ = |t| := by
  rw [norm_sub_rev, norm_verticalShift_sub]

/-- Distance from `verticalShift n x t` to `x`. -/
@[simp]
theorem dist_verticalShift_self (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    dist (verticalShift n x t) x = |t| := by
  rw [dist_eq_norm, norm_verticalShift_sub]

/-- Norm of the difference between two vertical shifts of the same point. -/
theorem norm_verticalShift_sub_verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (s t : ℝ) : ‖verticalShift n x s - verticalShift n x t‖ = |s - t| := by
  rw [verticalShift_def, verticalShift_def, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs, norm_verticalUnitVec, mul_one]

/-- Vertical translation is an isometry of `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isometry_verticalShift (n : ℕ) (t : ℝ) :
    Isometry (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ verticalShift n x t) := by
  intro x y
  simp [eDist_eq_eNorm_sub, verticalShift_def]

/-- Joint continuity of `verticalShift`. -/
@[fun_prop]
theorem continuous_verticalShift (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ verticalShift n p.1 p.2) := by
  have heq :
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦ verticalShift n p.1 p.2) =
        fun p ↦ p.1 + p.2 • verticalUnitVec n := by
    funext p
    exact verticalShift_def n p.1 p.2
  rw [heq]
  exact continuous_fst.add (continuous_snd.smul continuous_const)

/-- Orthogonal decomposition of the Euclidean norm squared into horizontal and vertical parts. -/
theorem norm_sq_eq_norm_sq_epigraphProj_add_epigraphLast_sq (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ‖epigraphProj n x‖ ^ 2 + (epigraphLast n x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [epigraphLast_apply]

/-- Orthogonal decomposition of squared Euclidean distance into horizontal and vertical parts. -/
theorem dist_sq_eq_dist_sq_epigraphProj_add_sq (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dist x y ^ 2 =
      dist (epigraphProj n x) (epigraphProj n y) ^ 2 +
        (epigraphLast n x - epigraphLast n y) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  exact norm_sq_eq_norm_sq_epigraphProj_add_epigraphLast_sq n (x - y)

/-- Norm squared of `epigraphPoint n x' t`. -/
@[simp, grind =]
theorem norm_sq_epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖epigraphPoint n x' t‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
  rw [norm_sq_eq_norm_sq_epigraphProj_add_epigraphLast_sq, epigraphProj_epigraphPoint,
    epigraphLast_epigraphPoint]

/-- Squared distance between two assembled points `epigraphPoint`. -/
theorem dist_sq_epigraphPoint (n : ℕ) (x' y' : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    dist (epigraphPoint n x' s) (epigraphPoint n y' t) ^ 2 = dist x' y' ^ 2 + (s - t) ^ 2 := by
  rw [dist_sq_eq_dist_sq_epigraphProj_add_sq, epigraphProj_epigraphPoint,
    epigraphProj_epigraphPoint, epigraphLast_epigraphPoint, epigraphLast_epigraphPoint]

/-- The horizontal projection is a contraction in norm. -/
theorem norm_epigraphProj_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖epigraphProj n x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_norm_sq_epigraphProj_add_epigraphLast_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The last coordinate is bounded in absolute value by the Euclidean norm. -/
theorem abs_epigraphLast_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    |epigraphLast n x| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
    norm_sq_eq_norm_sq_epigraphProj_add_epigraphLast_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The horizontal projection is `1`-Lipschitz. -/
theorem dist_epigraphProj_le (n : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    dist (epigraphProj n x) (epigraphProj n y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_epigraphProj_le n (x - y)

/-- Vertical difference is bounded by ambient Euclidean distance. -/
theorem abs_epigraphLast_sub_le (n : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    |epigraphLast n x - epigraphLast n y| ≤ dist x y := by
  rw [dist_eq_norm, ← map_sub]
  exact abs_epigraphLast_le n (x - y)

/-- `HasFDerivAt` for `epigraphProj n`. -/
theorem hasFDerivAt_epigraphProj (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (epigraphProj n) (epigraphProj n) x :=
  (epigraphProj n).hasFDerivAt

/-- `fderiv` of `epigraphProj n`. -/
theorem fderiv_epigraphProj (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (epigraphProj n) x = epigraphProj n :=
  (epigraphProj n).fderiv

/-- `HasFDerivAt` for `epigraphLast n`. -/
theorem hasFDerivAt_epigraphLast (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (epigraphLast n) (epigraphLast n) x :=
  (epigraphLast n).hasFDerivAt

/-- `fderiv` of `epigraphLast n`. -/
theorem fderiv_epigraphLast (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fderiv ℝ (epigraphLast n) x = epigraphLast n :=
  (epigraphLast n).fderiv

/-- `HasDerivAt` for `t ↦ epigraphPoint n x' t`. -/
theorem hasDerivAt_epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ epigraphPoint n x' s) (verticalUnitVec n) t := by
  have heq : (fun s ↦ epigraphPoint n x' s) = fun s ↦ verticalShift n (epigraphPoint n x' 0) s := by
    funext s
    simp
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ epigraphPoint n x' 0 + s • verticalUnitVec n)
      ((1 : ℝ) • verticalUnitVec n) t :=
    ((hasDerivAt_id t).smul_const (verticalUnitVec n)).const_add (epigraphPoint n x' 0)
  simpa [verticalShift_def] using h1

/-- `deriv` of `t ↦ epigraphPoint n x' t`. -/
@[simp]
theorem deriv_epigraphPoint (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun s ↦ epigraphPoint n x' s) t = verticalUnitVec n :=
  (hasDerivAt_epigraphPoint n x' t).deriv

/-- `HasDerivAt` for `t ↦ verticalShift n x t`. -/
theorem hasDerivAt_verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasDerivAt (fun s ↦ verticalShift n x s) (verticalUnitVec n) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • verticalUnitVec n) ((1 : ℝ) • verticalUnitVec n) t :=
    ((hasDerivAt_id t).smul_const (verticalUnitVec n)).const_add x
  simpa [verticalShift_def] using h1

/-- `deriv` of `t ↦ verticalShift n x t`. -/
@[simp]
theorem deriv_verticalShift (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    deriv (fun s ↦ verticalShift n x s) t = verticalUnitVec n :=
  (hasDerivAt_verticalShift n x t).deriv

/-- `HasFDerivAt` for `y ↦ verticalShift n y t` at fixed displacement `t`. -/
theorem hasFDerivAt_verticalShift_fst (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasFDerivAt (fun y ↦ verticalShift n y t) (ContinuousLinearMap.id ℝ _) x := by
  simpa [verticalShift_def] using (hasFDerivAt_id x).add_const (t • verticalUnitVec n)

/-- `fderiv` of `y ↦ verticalShift n y t` at fixed displacement `t`. -/
@[simp]
theorem fderiv_verticalShift_fst (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    fderiv ℝ (fun y ↦ verticalShift n y t) x = ContinuousLinearMap.id ℝ _ :=
  (hasFDerivAt_verticalShift_fst n x t).fderiv

/-- `HasFDerivAt` for `s ↦ verticalShift n x s`. -/
theorem hasFDerivAt_verticalShift_snd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    HasFDerivAt (fun s ↦ verticalShift n x s)
      (ContinuousLinearMap.toSpanSingleton ℝ (verticalUnitVec n)) t := by
  simpa only [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using
    (hasDerivAt_verticalShift n x t).hasFDerivAt

/-- `fderiv` of `s ↦ verticalShift n x s`. -/
@[simp]
theorem fderiv_verticalShift_snd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    fderiv ℝ (fun s ↦ verticalShift n x s) t =
      ContinuousLinearMap.toSpanSingleton ℝ (verticalUnitVec n) :=
  (hasFDerivAt_verticalShift_snd n x t).fderiv

end Coordinates

/-! ### 2. Epigraph Domains and Isometric Bridge to `TauCeti.normalEpigraph` -/

section EpigraphDomains

/-- The strict epigraph $E_\Psi = \{x = (x', x_N) \in \mathbb{R}^{n+1} : \Psi(x') < x_N\}$. -/
def strictEpigraph {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | Ψ (epigraphProj n x) < epigraphLast n x}

/-- Defining set-comprehension of `strictEpigraph`. -/
theorem strictEpigraph_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    strictEpigraph Ψ = {x | Ψ (epigraphProj n x) < epigraphLast n x} := by
  rw [strictEpigraph]

/-- Membership in `strictEpigraph Ψ`. -/
@[simp, grind =]
theorem mem_strictEpigraph_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ strictEpigraph Ψ ↔ Ψ (epigraphProj n x) < epigraphLast n x := by
  rw [strictEpigraph_def]
  rfl

/-- Membership of `epigraphPoint n x' t` in `strictEpigraph Ψ`. -/
theorem epigraphPoint_mem_strictEpigraph_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphPoint n x' t ∈ strictEpigraph Ψ ↔ Ψ x' < t := by
  simp

/-- The closed epigraph $\{x \in \mathbb{R}^{n+1} : \Psi(x') \le x_N\}$. -/
def closedEpigraph {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | Ψ (epigraphProj n x) ≤ epigraphLast n x}

/-- Defining set-comprehension of `closedEpigraph`. -/
theorem closedEpigraph_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    closedEpigraph Ψ = {x | Ψ (epigraphProj n x) ≤ epigraphLast n x} := by
  rw [closedEpigraph]

/-- Membership in `closedEpigraph Ψ`. -/
@[simp, grind =]
theorem mem_closedEpigraph_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ closedEpigraph Ψ ↔ Ψ (epigraphProj n x) ≤ epigraphLast n x := by
  rw [closedEpigraph_def]
  rfl

/-- Membership of `epigraphPoint n x' t` in `closedEpigraph Ψ`. -/
theorem epigraphPoint_mem_closedEpigraph_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphPoint n x' t ∈ closedEpigraph Ψ ↔ Ψ x' ≤ t := by
  simp

/-- The graph $\{(x', \Psi(x')) : x' \in \mathbb{R}^n\}$ in $\mathbb{R}^{n+1}$. -/
def epigraphGraph {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | epigraphLast n x = Ψ (epigraphProj n x)}

/-- Defining set-comprehension of `epigraphGraph`. -/
theorem epigraphGraph_def {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    epigraphGraph Ψ = {x | epigraphLast n x = Ψ (epigraphProj n x)} := by
  rw [epigraphGraph]

/-- Membership in `epigraphGraph Ψ`. -/
@[simp, grind =]
theorem mem_epigraphGraph_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ epigraphGraph Ψ ↔ epigraphLast n x = Ψ (epigraphProj n x) := by
  rw [epigraphGraph_def]
  rfl

/-- Membership of `epigraphPoint n x' t` in `epigraphGraph Ψ`. -/
theorem epigraphPoint_mem_epigraphGraph_iff {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    epigraphPoint n x' t ∈ epigraphGraph Ψ ↔ t = Ψ x' := by
  simp

/-- The strict epigraph is contained in the closed epigraph. -/
theorem strictEpigraph_subset_closedEpigraph {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    strictEpigraph Ψ ⊆ closedEpigraph Ψ := by
  intro x hx
  rw [mem_closedEpigraph_iff]
  exact ((mem_strictEpigraph_iff Ψ x).mp hx).le

/-- The graph is contained in the closed epigraph. -/
theorem epigraphGraph_subset_closedEpigraph {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    epigraphGraph Ψ ⊆ closedEpigraph Ψ := fun x hx ↦
  (mem_closedEpigraph_iff Ψ x).mpr ((mem_epigraphGraph_iff Ψ x).mp hx).ge

/-- The graph and the strict epigraph are disjoint. -/
theorem epigraphGraph_disjoint_strictEpigraph {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Disjoint (epigraphGraph Ψ) (strictEpigraph Ψ) :=
  Set.disjoint_left.2 fun x hx1 hx2 ↦
    ((mem_strictEpigraph_iff Ψ x).mp hx2).ne' ((mem_epigraphGraph_iff Ψ x).mp hx1)

/-- The closed epigraph is the union of the strict epigraph and the graph. -/
theorem closedEpigraph_eq_strictEpigraph_union_epigraphGraph {n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    closedEpigraph Ψ = strictEpigraph Ψ ∪ epigraphGraph Ψ := by
  ext x
  simp [le_iff_lt_or_eq, eq_comm]

/-- Nonemptiness of the strict epigraph for any function $\Psi : \mathbb{R}^n \to \mathbb{R}$. -/
theorem strictEpigraph_nonempty {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (strictEpigraph Ψ).Nonempty :=
  ⟨epigraphPoint n 0 (Ψ 0 + 1), by simp⟩

/-- Nonemptiness of the graph for any function $\Psi : \mathbb{R}^n \to \mathbb{R}$. -/
theorem epigraphGraph_nonempty {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    (epigraphGraph Ψ).Nonempty :=
  ⟨epigraphPoint n 0 (Ψ 0), by simp⟩

/-- Vertical shifts by nonnegative displacements preserve `strictEpigraph Ψ`. -/
theorem verticalShift_mem_strictEpigraph {n : ℕ} {Ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ strictEpigraph Ψ) {t : ℝ} (ht : 0 ≤ t) :
    verticalShift n x t ∈ strictEpigraph Ψ := by
  rw [mem_strictEpigraph_iff, epigraphProj_verticalShift, epigraphLast_verticalShift]
  exact ((mem_strictEpigraph_iff Ψ x).mp hx).trans_le (le_add_of_nonneg_right ht)

/-- Linear isometric equivalence between `EuclideanSpace ℝ (Fin (n + 1))` and
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`, matching the vertical-first convention of
`TauCeti.normalEpigraph`. -/
noncomputable def epigraphEquivNormalEpigraph (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (epigraphLast n x, epigraphProj n x)
  invFun p := epigraphPoint n p.snd p.fst
  left_inv x := epigraphPoint_epigraphProj_epigraphLast n x
  right_inv p := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x),
      WithLp.prod_norm_sq_eq_of_L2, norm_sq_eq_norm_sq_epigraphProj_add_epigraphLast_sq]
    change ‖epigraphLast n x‖ ^ 2 + ‖epigraphProj n x‖ ^ 2 =
      ‖epigraphProj n x‖ ^ 2 + (epigraphLast n x) ^ 2
    rw [Real.norm_eq_abs, sq_abs, add_comm]

/-- Defining formula for `epigraphEquivNormalEpigraph`. -/
theorem epigraphEquivNormalEpigraph_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    epigraphEquivNormalEpigraph n x = WithLp.toLp 2 (epigraphLast n x, epigraphProj n x) := by
  rw [epigraphEquivNormalEpigraph]
  rfl

/-- Evaluation of `epigraphEquivNormalEpigraph`. -/
@[simp, grind =]
theorem epigraphEquivNormalEpigraph_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    epigraphEquivNormalEpigraph n x = WithLp.toLp 2 (epigraphLast n x, epigraphProj n x) := by
  rw [epigraphEquivNormalEpigraph]
  rfl

/-- Evaluation of `(epigraphEquivNormalEpigraph n).symm`. -/
@[simp, grind =]
theorem epigraphEquivNormalEpigraph_symm_apply (n : ℕ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (epigraphEquivNormalEpigraph n).symm p = epigraphPoint n p.snd p.fst := by
  rw [epigraphEquivNormalEpigraph]
  rfl

/-- `HasFDerivAt` for `x' ↦ epigraphPoint n x' t` at fixed height `t`. -/
theorem hasFDerivAt_epigraphPoint_fst (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasFDerivAt (fun y' ↦ epigraphPoint n y' t)
      ((epigraphEquivNormalEpigraph n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
      x' := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (epigraphEquivNormalEpigraph n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))
  have hL : ∀ y' : EuclideanSpace ℝ (Fin n), L y' = epigraphPoint n y' 0 := fun y' ↦ by
    simp [L]
  have heq : (fun y' ↦ epigraphPoint n y' t) = fun y' ↦ epigraphPoint n 0 t + L y' := by
    funext y'
    rw [hL, ← epigraphPoint_add, zero_add, add_zero]
  rw [heq]
  exact L.hasFDerivAt.const_add (epigraphPoint n 0 t)

/-- `fderiv` for `x' ↦ epigraphPoint n x' t` at fixed height `t`. -/
theorem fderiv_epigraphPoint_fst (n : ℕ) (x' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fderiv ℝ (fun y' ↦ epigraphPoint n y' t) x' =
      (epigraphEquivNormalEpigraph n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)) :=
  (hasFDerivAt_epigraphPoint_fst n x' t).fderiv

/-- `epigraphEquivNormalEpigraph` sends `strictEpigraph Ψ` onto `TauCeti.normalEpigraph ⟨Ψ, hΨ⟩`. -/
theorem mem_strictEpigraph_iff_mem_normalEpigraph {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ strictEpigraph Ψ ↔
      epigraphEquivNormalEpigraph n x ∈ TauCeti.normalEpigraph ⟨Ψ, hΨ⟩ := by
  simp [TauCeti.mem_normalEpigraph]

/-- Image of `strictEpigraph Ψ` under `epigraphEquivNormalEpigraph n`. -/
theorem epigraphEquivNormalEpigraph_image_strictEpigraph {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    epigraphEquivNormalEpigraph n '' strictEpigraph Ψ =
      (TauCeti.normalEpigraph ⟨Ψ, hΨ⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [TauCeti.mem_normalEpigraph] using hx
  · intro hp
    exact ⟨(epigraphEquivNormalEpigraph n).symm p,
      by simpa [TauCeti.mem_normalEpigraph] using hp,
      (epigraphEquivNormalEpigraph n).apply_symm_apply p⟩

/-- Preimage of `TauCeti.normalEpigraph ⟨Ψ, hΨ⟩` under `epigraphEquivNormalEpigraph n`. -/
theorem epigraphEquivNormalEpigraph_preimage_normalEpigraph {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    epigraphEquivNormalEpigraph n ⁻¹'
        (TauCeti.normalEpigraph ⟨Ψ, hΨ⟩ :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) =
      strictEpigraph Ψ := by
  ext x
  simp [TauCeti.mem_normalEpigraph]

/-- Image of `TauCeti.normalEpigraph ⟨Ψ, hΨ⟩` under `(epigraphEquivNormalEpigraph n).symm`. -/
theorem epigraphEquivNormalEpigraph_symm_image_normalEpigraph {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    (epigraphEquivNormalEpigraph n).symm ''
        (TauCeti.normalEpigraph ⟨Ψ, hΨ⟩ :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) =
      strictEpigraph Ψ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [TauCeti.mem_normalEpigraph] using hp
  · intro hx
    exact ⟨epigraphEquivNormalEpigraph n x,
      by simpa [TauCeti.mem_normalEpigraph] using hx,
      (epigraphEquivNormalEpigraph n).symm_apply_apply x⟩

/-- Image of `frontier (strictEpigraph Ψ)` under `epigraphEquivNormalEpigraph n`. -/
theorem epigraphEquivNormalEpigraph_image_frontier_strictEpigraph {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ) :
    epigraphEquivNormalEpigraph n '' frontier (strictEpigraph Ψ) =
      frontier (TauCeti.normalEpigraph ⟨Ψ, hΨ⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) := by
  simpa [epigraphEquivNormalEpigraph_image_strictEpigraph hΨ] using
    (epigraphEquivNormalEpigraph n).toHomeomorph.image_frontier (strictEpigraph Ψ)

/-- Distance to the frontier of `strictEpigraph Ψ` equals distance to the frontier of
`TauCeti.normalEpigraph ⟨Ψ, hΨ⟩` under `epigraphEquivNormalEpigraph n`. -/
theorem infDist_frontier_strictEpigraph_eq_normalEpigraph {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hΨ : Continuous Ψ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Metric.infDist x (frontier (strictEpigraph Ψ)) =
      Metric.infDist (epigraphEquivNormalEpigraph n x)
        (frontier (TauCeti.normalEpigraph ⟨Ψ, hΨ⟩ :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))))) := by
  rw [← epigraphEquivNormalEpigraph_image_frontier_strictEpigraph hΨ,
    Metric.infDist_image (epigraphEquivNormalEpigraph n).isometry]

end EpigraphDomains

end Papers.arxiv_2507_14511

end
