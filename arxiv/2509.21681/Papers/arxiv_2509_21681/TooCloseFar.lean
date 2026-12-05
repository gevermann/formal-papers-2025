module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Algorithms for Dynamic
   Computational Geometry with Applications", arXiv:2509.21681,
   https://arxiv.org/abs/2509.21681. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WithBot

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Moving Point Systems, "Too Close" and "Too Far" Problems (Sections 2.1, 3, 4)

This module formalizes Sections 2.1, 3, and 4 of Laurence Boxer, *"Algorithms for Dynamic
Computational Geometry with Applications"* (`arXiv:2509.21681`):

- **Section 2.1** (`motionAssumps`): `MovingPointSystem` of `n` moving point-objects in `ℝ^d`
  with polynomial coordinate trajectories of bounded degree on `[0, M]`, evaluated in both the
  Manhattan (`PiLp 1`) and Euclidean (`EuclideanSpace ℝ (Fin d)`) metrics.
- **First-crossing continuity lemmas**: `firstLeTime` and `firstGeTime` characterize the earliest
  occurrence of `φ(t) ≤ c` or `c ≤ φ(t)` for continuous `φ : [0, M] → ℝ`, proving via compactness
  and the Intermediate Value Theorem that whenever the condition fails at `t = 0`, the earliest
  occurrence (if any) is the smallest solution of `φ(t) = c` in `[0, M]`.
- **Section 3 ("Too Close" problem)**: Equation (`danger`), the literal Algorithm 3.1
  (`tooCloseAlgLiteral`) with a compiling counterexample (`tooCloseAlg_literal_counterexample`)
  to its step 2(c) `earliestIndices` update, the repaired `TimeM ℕ` algorithm (`tooCloseAlg`),
  correctness, `Θ(n)` asymptotic runtime (`tooCloseAlg_time_isTheta`), and a `Cslib.FreeM` /
  `Cslib.Query.LowerBound` optimality proof (`tooClose_query_lowerBound`, Theorem 3.2
  `tooCloseTHm`).
- **Section 4 ("Too Far" problem)**: Symmetric specification, `TimeM ℕ` algorithm (`tooFarAlg`),
  correctness, `Θ(n)` runtime, and `Cslib.Query.LowerBound` optimality (`tooFar_query_lowerBound`).
-/

public section

namespace Papers.arxiv_2509_21681

open Cslib Cslib.Algorithms.Lean Filter Set

/-! ### Section 2.1: Moving point systems (`motionAssumps`) -/

/-- A system of `n` moving point-objects in `ℝ^d` over time `[0, M]` (`0 < M`) whose coordinate
functions are polynomials in `t` of degree at most `degBound` (Section 2.1, `motionAssumps`). -/
@[ext]
structure MovingPointSystem (d n : ℕ) where
  /-- Upper endpoint `M > 0` of the time horizon `[0, M]`. -/
  M : ℝ
  /-- Positivity of the time horizon `M`. -/
  hM : 0 < M
  /-- Uniform degree bound `s` on all coordinate polynomials. -/
  degBound : ℕ
  /-- Coordinate polynomials `p_k ∘ f_i` for object `i` and coordinate `k`. -/
  traj : Fin n → Fin d → Polynomial ℝ
  /-- Every coordinate trajectory has degree at most `degBound`. -/
  deg_le : ∀ i k, (traj i k).natDegree ≤ degBound

/-- Position of object `i` at time `t ∈ [0, M]` in `ℝ^d` equipped with the Manhattan (`ℓ₁`)
metric (`PiLp 1 (fun _ : Fin d => ℝ)`). -/
noncomputable def evalManhattan {d n : ℕ} (Q : MovingPointSystem d n)
    (i : Fin n) (t : Icc (0 : ℝ) Q.M) : PiLp 1 (fun _ : Fin d => ℝ) :=
  WithLp.toLp 1 (fun k : Fin d => (Q.traj i k).eval t.1)

/-- Position of object `i` at time `t ∈ [0, M]` in `ℝ^d` equipped with the Euclidean (`ℓ₂`)
metric (`EuclideanSpace ℝ (Fin d)`). -/
noncomputable def evalEuclidean {d n : ℕ} (Q : MovingPointSystem d n)
    (i : Fin n) (t : Icc (0 : ℝ) Q.M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d => (Q.traj i k).eval t.1)

theorem evalManhattan_apply {d n : ℕ} (Q : MovingPointSystem d n)
    (i : Fin n) (t : Icc (0 : ℝ) Q.M) (k : Fin d) :
    evalManhattan Q i t k = (Q.traj i k).eval t.1 := by
  rfl

theorem evalEuclidean_apply {d n : ℕ} (Q : MovingPointSystem d n)
    (i : Fin n) (t : Icc (0 : ℝ) Q.M) (k : Fin d) :
    evalEuclidean Q i t k = (Q.traj i k).eval t.1 := by
  rfl

theorem continuous_evalManhattan {d n : ℕ} (Q : MovingPointSystem d n) (i : Fin n) :
    Continuous (evalManhattan Q i) := by
  have hpi : Continuous (fun t : Icc (0 : ℝ) Q.M => fun k : Fin d => (Q.traj i k).eval t.1) :=
    continuous_pi fun k => (Q.traj i k).continuous.comp continuous_subtype_val
  exact (PiLp.continuous_toLp 1 (fun _ : Fin d => ℝ)).comp hpi

theorem continuous_evalEuclidean {d n : ℕ} (Q : MovingPointSystem d n) (i : Fin n) :
    Continuous (evalEuclidean Q i) := by
  have hpi : Continuous (fun t : Icc (0 : ℝ) Q.M => fun k : Fin d => (Q.traj i k).eval t.1) :=
    continuous_pi fun k => (Q.traj i k).continuous.comp continuous_subtype_val
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

/-- In the Manhattan metric, the distance between objects `i` and `j` at time `t` is the sum of
coordinate absolute differences `∑ k, |(Q.traj i k).eval t - (Q.traj j k).eval t|`. -/
theorem dist_evalManhattan_eq_sum {d n : ℕ} (Q : MovingPointSystem d n)
    (i j : Fin n) (t : Icc (0 : ℝ) Q.M) :
    dist (evalManhattan Q i t) (evalManhattan Q j t) =
      ∑ k : Fin d, |(Q.traj i k).eval t.1 - (Q.traj j k).eval t.1| := by
  rw [PiLp.dist_eq_of_L1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalManhattan_apply, evalManhattan_apply, Real.dist_eq]

/-- Squared Euclidean distance polynomial `∑ k, (p_k ∘ f_i - p_k ∘ f_j)²`. -/
noncomputable def euclidDistSqPoly {d n : ℕ} (Q : MovingPointSystem d n)
    (i j : Fin n) : Polynomial ℝ :=
  ∑ k : Fin d, (Q.traj i k - Q.traj j k) ^ 2

theorem eval_euclidDistSqPoly {d n : ℕ} (Q : MovingPointSystem d n)
    (i j : Fin n) (t : Icc (0 : ℝ) Q.M) :
    (euclidDistSqPoly Q i j).eval t.1 =
      dist (evalEuclidean Q i t) (evalEuclidean Q j t) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, euclidDistSqPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_sub,
    evalEuclidean_apply, Real.dist_eq, sq_abs]

theorem natDegree_euclidDistSqPoly_le {d n : ℕ} (Q : MovingPointSystem d n)
    (i j : Fin n) :
    (euclidDistSqPoly Q i j).natDegree ≤ 2 * Q.degBound := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k _ => ?_⟩
  calc ((Q.traj i k - Q.traj j k) ^ 2).natDegree
      ≤ 2 * (Q.traj i k - Q.traj j k).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * max (Q.traj i k).natDegree (Q.traj j k).natDegree :=
        Nat.mul_le_mul_left 2 (Polynomial.natDegree_sub_le _ _)
    _ ≤ 2 * Q.degBound :=
        Nat.mul_le_mul_left 2 (max_le (Q.deg_le i k) (Q.deg_le j k))

/-! ### General first-crossing continuity analysis on `[0, M]` -/

/-- Earliest time in `[0, M]` at which `φ t ≤ c`, or `⊤` if `c < φ t` for all `t ∈ [0, M]`. -/
noncomputable def firstLeTime {M : ℝ} (_hM : 0 < M)
    (φ : Icc (0 : ℝ) M → ℝ) (c : ℝ) : WithTop ℝ := by
  classical
  exact if ∃ t : Icc (0 : ℝ) M, φ t ≤ c then
    ((sInf {x : ℝ | ∃ t : Icc (0 : ℝ) M, t.1 = x ∧ φ t ≤ c} : ℝ) : WithTop ℝ)
  else
    ⊤

/-- Earliest time in `[0, M]` at which `c ≤ φ t`, or `⊤` if `φ t < c` for all `t ∈ [0, M]`. -/
noncomputable def firstGeTime {M : ℝ} (hM : 0 < M)
    (φ : Icc (0 : ℝ) M → ℝ) (c : ℝ) : WithTop ℝ :=
  firstLeTime hM (fun t => -φ t) (-c)

theorem firstLeTime_eq_top_iff {M : ℝ} (hM : 0 < M)
    (φ : Icc (0 : ℝ) M → ℝ) (c : ℝ) :
    firstLeTime hM φ c = ⊤ ↔ ∀ t : Icc (0 : ℝ) M, c < φ t := by
  unfold firstLeTime
  split_ifs with h
  · constructor
    · intro htop; exact absurd htop (WithTop.coe_ne_top)
    · intro hall
      rcases h with ⟨t, ht⟩
      exact absurd ht (not_le.mpr (hall t))
  · push Not at h
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem firstGeTime_eq_top_iff {M : ℝ} (hM : 0 < M)
    (φ : Icc (0 : ℝ) M → ℝ) (c : ℝ) :
    firstGeTime hM φ c = ⊤ ↔ ∀ t : Icc (0 : ℝ) M, φ t < c := by
  unfold firstGeTime
  rw [firstLeTime_eq_top_iff]
  simp only [neg_lt_neg_iff]

/-- If `φ : [0, M] → ℝ` is continuous and `∃ t, φ t ≤ c`, then `firstLeTime hM φ c` is finite,
lies in `[0, M]`, satisfies `φ(t*) ≤ c`, and is `≤ t` for every `t` with `φ t ≤ c`. -/
theorem firstLeTime_spec {M : ℝ} (hM : 0 < M) {φ : Icc (0 : ℝ) M → ℝ} {c : ℝ}
    (hφ : Continuous φ) (hex : ∃ t : Icc (0 : ℝ) M, φ t ≤ c) :
    ∃ tstar : Icc (0 : ℝ) M,
      firstLeTime hM φ c = (tstar.1 : WithTop ℝ) ∧
      φ tstar ≤ c ∧
      ∀ t : Icc (0 : ℝ) M, φ t ≤ c → tstar.1 ≤ t.1 := by
  let S : Set ℝ := {x : ℝ | ∃ t : Icc (0 : ℝ) M, t.1 = x ∧ φ t ≤ c}
  have hS_ne : S.Nonempty := by
    rcases hex with ⟨t, ht⟩
    exact ⟨t.1, t, rfl, ht⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro x ⟨t, rfl, _⟩; exact t.2.1⟩
  have hS_sub : S ⊆ Icc (0 : ℝ) M := by
    rintro x ⟨t, rfl, _⟩; exact t.2
  have hS_closed : IsClosed S := by
    have hpre : IsClosed {t : Icc (0 : ℝ) M | φ t ≤ c} :=
      isClosed_le hφ continuous_const
    have : CompactSpace (Icc (0 : ℝ) M) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hcomp : IsCompact {t : Icc (0 : ℝ) M | φ t ≤ c} := hpre.isCompact
    have himg : S = Subtype.val '' {t : Icc (0 : ℝ) M | φ t ≤ c} := by
      ext x; simp [S]
    rw [himg]
    exact (hcomp.image continuous_subtype_val).isClosed
  have hmem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  rcases hmem with ⟨tstar, htstar_eq, hφ_le⟩
  refine ⟨tstar, ?_, hφ_le, ?_⟩
  · unfold firstLeTime
    simp only [hex, ↓reduceIte, htstar_eq]
    rfl
  · intro t ht
    rw [htstar_eq]
    exact csInf_le hS_bdd ⟨t, rfl, ht⟩

theorem firstLeTime_eq_zero_iff {M : ℝ} (hM : 0 < M) {φ : Icc (0 : ℝ) M → ℝ} {c : ℝ}
    (hφ : Continuous φ) :
    firstLeTime hM φ c = ((0 : ℝ) : WithTop ℝ) ↔ φ ⟨0, le_rfl, hM.le⟩ ≤ c := by
  constructor
  · intro h0
    have hex : ∃ t : Icc (0 : ℝ) M, φ t ≤ c := by
      by_contra hne
      have htop : firstLeTime hM φ c = ⊤ := (firstLeTime_eq_top_iff hM φ c).mpr (by
        intro t; exact lt_of_not_ge (fun ht => hne ⟨t, ht⟩))
      rw [h0] at htop
      exact WithTop.coe_ne_top htop
    obtain ⟨tstar, htstar, hle, _⟩ := firstLeTime_spec hM hφ hex
    rw [h0] at htstar
    have hval : tstar.1 = 0 := (WithTop.coe_eq_coe.mp htstar).symm
    have hteq : tstar = ⟨0, le_rfl, hM.le⟩ := Subtype.ext hval
    rwa [← hteq]
  · intro hle0
    obtain ⟨tstar, htstar, _, hmin⟩ := firstLeTime_spec hM hφ ⟨⟨0, le_rfl, hM.le⟩, hle0⟩
    have hle : tstar.1 ≤ 0 := hmin ⟨0, le_rfl, hM.le⟩ hle0
    have h0eq : tstar.1 = 0 := le_antisymm hle tstar.2.1
    rw [htstar, h0eq]

/-- **Continuity first-crossing theorem**: if `φ : [0, M] → ℝ` is continuous with `c < φ(0)` and
`∃ t ∈ [0, M], φ(t) ≤ c`, then `firstLeTime hM φ c` is a strictly positive time `t* ∈ (0, M]`
at which `φ(t*) = c`, and `t*` is the smallest root of `φ(t) = c` in `[0, M]`. -/
theorem firstLeTime_eq_boundary_of_gt_zero {M : ℝ} (hM : 0 < M)
    {φ : Icc (0 : ℝ) M → ℝ} {c : ℝ}
    (hφ : Continuous φ) (h0 : c < φ ⟨0, le_rfl, hM.le⟩)
    (hex : ∃ t : Icc (0 : ℝ) M, φ t ≤ c) :
    ∃ tstar : Icc (0 : ℝ) M,
      firstLeTime hM φ c = (tstar.1 : WithTop ℝ) ∧
      0 < tstar.1 ∧
      φ tstar = c ∧
      ∀ t : Icc (0 : ℝ) M, φ t = c → tstar.1 ≤ t.1 := by
  obtain ⟨tstar, htstar, hle, hmin⟩ := firstLeTime_spec hM hφ hex
  have hpos : 0 < tstar.1 := by
    refine lt_of_le_of_ne tstar.2.1 ?_
    intro hzero
    have hteq : tstar = ⟨0, le_rfl, hM.le⟩ := Subtype.ext hzero.symm
    rw [hteq] at hle
    linarith
  have heq : φ tstar = c := by
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    -- Extend `φ` to `ℝ` via projection to apply IVT on `[0, tstar]`.
    let g : ℝ → ℝ := fun x => φ ⟨max 0 (min M x), le_max_left _ _,
      max_le hM.le (min_le_left _ _)⟩
    have hg_cont : Continuous g :=
      hφ.comp (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_id)) _)
    have hg0 : g 0 = φ ⟨0, le_rfl, hM.le⟩ := by
      dsimp only [g]; congr 1; apply Subtype.ext; simp [min_eq_right hM.le]
    have hgt : g tstar.1 = φ tstar := by
      dsimp only [g]; congr 1; apply Subtype.ext
      dsimp only
      rw [min_eq_right tstar.2.2, max_eq_right tstar.2.1]
    have hc_mem : c ∈ Icc (g tstar.1) (g 0) := ⟨by linarith, by linarith⟩
    have hivt := intermediate_value_Icc' tstar.2.1 hg_cont.continuousOn hc_mem
    rcases hivt with ⟨u, huIcc, hgu⟩
    have huM : u ∈ Icc (0 : ℝ) M := ⟨huIcc.1, huIcc.2.trans tstar.2.2⟩
    have hφu : φ ⟨u, huM⟩ = c := by
      have : g u = φ ⟨u, huM⟩ := by
        dsimp only [g]; congr 1; apply Subtype.ext
        dsimp only
        rw [min_eq_right huM.2, max_eq_right huM.1]
      rw [← this, hgu]
    have hu_lt : u < tstar.1 := by
      refine lt_of_le_of_ne huIcc.2 ?_
      intro hEq
      have : (⟨u, huM⟩ : Icc (0 : ℝ) M) = tstar := Subtype.ext hEq
      rw [this] at hφu
      linarith
    have hle' : tstar.1 ≤ u := hmin ⟨u, huM⟩ (le_of_eq hφu)
    linarith
  exact ⟨tstar, htstar, hpos, heq, fun t ht => hmin t (le_of_eq ht)⟩

/-- Symmetric specification for `firstGeTime`. -/
theorem firstGeTime_spec {M : ℝ} (hM : 0 < M) {φ : Icc (0 : ℝ) M → ℝ} {c : ℝ}
    (hφ : Continuous φ) (hex : ∃ t : Icc (0 : ℝ) M, c ≤ φ t) :
    ∃ tstar : Icc (0 : ℝ) M,
      firstGeTime hM φ c = (tstar.1 : WithTop ℝ) ∧
      c ≤ φ tstar ∧
      ∀ t : Icc (0 : ℝ) M, c ≤ φ t → tstar.1 ≤ t.1 := by
  have hex' : ∃ t : Icc (0 : ℝ) M, -φ t ≤ -c := by
    rcases hex with ⟨t, ht⟩; exact ⟨t, neg_le_neg ht⟩
  obtain ⟨tstar, h1, h2, h3⟩ := firstLeTime_spec hM hφ.neg hex'
  exact ⟨tstar, h1, neg_le_neg_iff.mp h2, fun t ht => h3 t (neg_le_neg ht)⟩

theorem firstGeTime_eq_zero_iff {M : ℝ} (hM : 0 < M) {φ : Icc (0 : ℝ) M → ℝ} {c : ℝ}
    (hφ : Continuous φ) :
    firstGeTime hM φ c = ((0 : ℝ) : WithTop ℝ) ↔ c ≤ φ ⟨0, le_rfl, hM.le⟩ := by
  unfold firstGeTime
  have hneg : Continuous (fun t => -φ t) := hφ.neg
  rw [firstLeTime_eq_zero_iff hM hneg, neg_le_neg_iff]

theorem firstGeTime_eq_boundary_of_lt_zero {M : ℝ} (hM : 0 < M)
    {φ : Icc (0 : ℝ) M → ℝ} {c : ℝ}
    (hφ : Continuous φ) (h0 : φ ⟨0, le_rfl, hM.le⟩ < c)
    (hex : ∃ t : Icc (0 : ℝ) M, c ≤ φ t) :
    ∃ tstar : Icc (0 : ℝ) M,
      firstGeTime hM φ c = (tstar.1 : WithTop ℝ) ∧
      0 < tstar.1 ∧
      φ tstar = c ∧
      ∀ t : Icc (0 : ℝ) M, φ t = c → tstar.1 ≤ t.1 := by
  have hex' : ∃ t : Icc (0 : ℝ) M, -φ t ≤ -c := by
    rcases hex with ⟨t, ht⟩; exact ⟨t, neg_le_neg ht⟩
  obtain ⟨tstar, h1, h2, h3, h4⟩ :=
    firstLeTime_eq_boundary_of_gt_zero hM hφ.neg (neg_lt_neg h0) hex'
  exact ⟨tstar, h1, h2, neg_inj.mp h3, fun t ht => h4 t (by simp [ht])⟩

/-! ### Section 3: The "Too Close" Problem (`danger`, `tooCloseAlg`, `tooCloseTHm`) -/

/-- Equation (`danger`, `main.tex:315-318`): objects `i` and `j` are "too close" at time `t`
when `dist (f i t) (f j t) ≤ min (g i) (g j)`. -/
def IsTooCloseAt {X : Type*} [MetricSpace X] {M : ℝ} {n : ℕ}
    (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ)
    (i j : Fin n) (t : Icc (0 : ℝ) M) : Prop :=
  dist (f i t) (f j t) ≤ min (g i) (g j)

/-- Earliest time in `[0, M]` when objects `i` and `j` are too close (or `⊤` if never). -/
noncomputable def earliestTooClosePair {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (i j : Fin n) : WithTop ℝ :=
  firstLeTime hM (fun t => dist (f i t) (f j t)) (min (g i) (g j))

theorem earliestTooClosePair_eq {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (i j : Fin n) :
    earliestTooClosePair hM f g i j =
      firstLeTime hM (fun t => dist (f i t) (f j t)) (min (g i) (g j)) := by
  rfl

/-- Minimum time in `[0, M]` at which reference object `q₀` (`⟨0, hn⟩`) is too close to some
other object `q_j` (`j ≠ 0`), or `⊤` if no such time exists. -/
noncomputable def tooCloseMinTime {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (hn : 0 < n) : WithTop ℝ :=
  (Finset.univ.erase ⟨0, hn⟩).inf (fun j => earliestTooClosePair hM f g ⟨0, hn⟩ j)

theorem tooCloseMinTime_eq_inf {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (hn : 0 < n) :
    tooCloseMinTime hM f g hn =
      (Finset.univ.erase ⟨0, hn⟩).inf (fun j => earliestTooClosePair hM f g ⟨0, hn⟩ j) := by
  rfl

/-- Set of all indices `j ≠ 0` attaining the earliest too-close time with `q₀` (empty if no
too-close event occurs on `[0, M]`). -/
noncomputable def tooCloseEarliestIndices {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (hn : 0 < n) : Finset (Fin n) :=
  let tmin := tooCloseMinTime hM f g hn
  if tmin = ⊤ then ∅
  else (Finset.univ.erase ⟨0, hn⟩).filter
    (fun j => earliestTooClosePair hM f g ⟨0, hn⟩ j = tmin)

/-- **Literal Algorithm 3.1** (`tooCloseAlg`, `main.tex:349-384`): reproduces step 2(c) verbatim,
where `dist(f₀(0), f_j(0)) ≤ min(g₀, g_j)` sets `minTime := 0` and
`earliestIndices := earliestIndices ∪ {j}` without clearing previously recorded indices with
strictly positive `minTime`. -/
noncomputable def tooCloseAlgLiteral {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (hn : 0 < n) :
    WithTop ℝ × Finset (Fin n) := by
  classical
  exact ((List.finRange n).filter (· ≠ ⟨0, hn⟩)).foldl
    (fun acc j =>
      let t0 : Icc (0 : ℝ) M := ⟨0, le_rfl, hM.le⟩
      if dist (f ⟨0, hn⟩ t0) (f j t0) ≤ min (g ⟨0, hn⟩) (g j) then
        (((0 : ℝ) : WithTop ℝ), insert j acc.2)
      else
        match earliestTooClosePair hM f g ⟨0, hn⟩ j with
        | ⊤ => acc
        | (tj : ℝ) =>
          if (tj : WithTop ℝ) = acc.1 then (acc.1, insert j acc.2)
          else if (tj : WithTop ℝ) < acc.1 then ((tj : WithTop ℝ), {j})
          else acc)
    (⊤, ∅)

/-- **Counterexample to literal Algorithm 3.1** (`main.tex:358-363`):
With `n = 3`, `M = 1`, `g = (1/2, 1/2, 1/2)`, `f₀(t) = 0`, `f₁(t) = 1 - t`, and `f₂(t) = 0`:
- Object `1` is safe at `t = 0` (`dist(f₀(0), f₁(0)) = 1 > 1/2`) and first hits distance `1/2` at
  `t = 1/2`.
- Object `2` is already too close at `t = 0` (`dist(f₀(0), f₂(0)) = 0 ≤ 1/2`).
The true earliest time is `0` with earliest indices `{2}`, yet `tooCloseAlgLiteral` returns
`(0, {1, 2})`, erroneously retaining index `1` from the earlier `minTime = 1/2` iteration. -/
theorem tooCloseAlg_literal_counterexample :
    ∃ (M : ℝ) (hM : 0 < M) (f : Fin 3 → Icc (0 : ℝ) M → ℝ) (g : Fin 3 → ℝ),
      (∀ i, Continuous (f i)) ∧
      tooCloseMinTime hM f g (by omega) = ((0 : ℝ) : WithTop ℝ) ∧
      tooCloseEarliestIndices hM f g (by omega) = {(2 : Fin 3)} ∧
      (1 : Fin 3) ∈ (tooCloseAlgLiteral hM f g (by omega)).2 ∧
      ¬ IsTooCloseAt f g 0 1 ⟨0, le_rfl, hM.le⟩ ∧
      (tooCloseAlgLiteral hM f g (by omega)).2 ≠
        tooCloseEarliestIndices hM f g (by omega) := by
  let M : ℝ := 1
  have hM : (0 : ℝ) < M := by norm_num [M]
  let f : Fin 3 → Icc (0 : ℝ) M → ℝ := fun i t =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1 - t.1
    | ⟨2, _⟩ => 0
  let g : Fin 3 → ℝ := fun _ => (1 / 2 : ℝ)
  have hf_cont : ∀ i : Fin 3, Continuous (f i) := by
    intro i; fin_cases i
    · exact continuous_const
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_const
  have hdist1 : ∀ t : Icc (0 : ℝ) M, dist (f 0 t) (f 1 t) = 1 - t.1 := by
    intro t
    change |0 - (1 - t.1)| = 1 - t.1
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith [t.2.2])]
  have hdist2 : ∀ t : Icc (0 : ℝ) M, dist (f 0 t) (f 2 t) = 0 := by
    intro t; simp [f]
  have hpair1 : earliestTooClosePair hM f g 0 1 = (((1 / 2 : ℝ) : ℝ) : WithTop ℝ) := by
    have hcont1 : Continuous (fun t : Icc (0 : ℝ) M => dist (f 0 t) (f 1 t)) :=
      (hf_cont 0).dist (hf_cont 1)
    have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) M := ⟨by norm_num, by norm_num [M]⟩
    have hex1 : ∃ t : Icc (0 : ℝ) M, dist (f 0 t) (f 1 t) ≤ min (g 0) (g 1) := by
      refine ⟨⟨1 / 2, h12⟩, ?_⟩
      rw [hdist1]; norm_num [g]
    obtain ⟨tstar, htstar, hle, hmin⟩ := firstLeTime_spec hM hcont1 hex1
    rw [hdist1] at hle
    have hge : (1 / 2 : ℝ) ≤ tstar.1 := by
      have : min (g 0) (g 1) = (1 / 2 : ℝ) := by simp [g]
      linarith
    have hle' : tstar.1 ≤ (1 / 2 : ℝ) := hmin ⟨1 / 2, h12⟩ (by rw [hdist1]; norm_num [g])
    have heq : tstar.1 = 1 / 2 := le_antisymm hle' hge
    rw [earliestTooClosePair, htstar, heq]
  have hpair2 : earliestTooClosePair hM f g 0 2 = ((0 : ℝ) : WithTop ℝ) := by
    unfold earliestTooClosePair
    rw [firstLeTime_eq_zero_iff hM ((hf_cont 0).dist (hf_cont 2))]
    rw [hdist2 ⟨0, le_rfl, hM.le⟩]
    norm_num [g]
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hmin : tooCloseMinTime hM f g (by omega) = ((0 : ℝ) : WithTop ℝ) := by
    unfold tooCloseMinTime
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, herase]
    simp only [Finset.inf_insert, Finset.inf_singleton, hpair1, hpair2]
    exact min_eq_right (WithTop.coe_le_coe.mpr (by norm_num))
  have hidx : tooCloseEarliestIndices hM f g (by omega) = {(2 : Fin 3)} := by
    unfold tooCloseEarliestIndices
    rw [hmin]
    simp only [WithTop.coe_ne_top, ↓reduceIte]
    rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, herase]
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hj⟩
      · rw [hpair1] at hj
        have : (1 / 2 : ℝ) = 0 := WithTop.coe_eq_coe.mp hj
        norm_num at this
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hpair2⟩
  have hlist : (List.finRange 3).filter (· ≠ (0 : Fin 3)) = [1, 2] := by decide
  have hlit : tooCloseAlgLiteral hM f g (by omega) = (((0 : ℝ) : WithTop ℝ), {1, 2}) := by
    unfold tooCloseAlgLiteral
    change ((List.finRange 3).filter (· ≠ (0 : Fin 3))).foldl _ (⊤, ∅) = _
    rw [hlist]
    simp only [List.foldl_cons, List.foldl_nil]
    have h0fin : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have hnot1 : ¬ dist (f 0 ⟨0, le_rfl, hM.le⟩) (f 1 ⟨0, le_rfl, hM.le⟩) ≤ min (g 0) (g 1) := by
      rw [hdist1 ⟨0, le_rfl, hM.le⟩]; norm_num [g]
    have hok2 : dist (f 0 ⟨0, le_rfl, hM.le⟩) (f 2 ⟨0, le_rfl, hM.le⟩) ≤ min (g 0) (g 2) := by
      rw [hdist2 ⟨0, le_rfl, hM.le⟩]; norm_num [g]
    simp only [h0fin, hnot1, hok2, ↓reduceIte, hpair1]
    have hne : ((1 / 2 : ℝ) : WithTop ℝ) ≠ ⊤ := WithTop.coe_ne_top
    have hlt : ((1 / 2 : ℝ) : WithTop ℝ) < ⊤ := WithTop.coe_lt_top _
    simp only [hne, hlt, ↓reduceIte]
    congr 1
    ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
  refine ⟨M, hM, f, g, hf_cont, hmin, hidx, ?_, ?_, ?_⟩
  · rw [hlit]; simp
  · unfold IsTooCloseAt; rw [hdist1]; norm_num [g]
  · rw [hlit, hidx]
    intro heq
    have h1mem : (1 : Fin 3) ∈ ({(2 : Fin 3)} : Finset (Fin 3)) := by
      rw [← heq]; simp
    simp at h1mem

/-- Single-step update of `(minTime, earliestIndices)` for a repaired linear scan, correctly
clearing `earliestIndices` whenever a strictly smaller hit time `tj < acc.1` (including `0`)
is found. -/
noncomputable def updateEarliestStep {α : Type*} [DecidableEq α]
    (acc : WithTop ℝ × Finset α) (j : α) (tj : WithTop ℝ) :
    WithTop ℝ × Finset α :=
  match tj with
  | ⊤ => acc
  | (t : ℝ) =>
    if (t : WithTop ℝ) = acc.1 then (acc.1, insert j acc.2)
    else if (t : WithTop ℝ) < acc.1 then ((t : WithTop ℝ), {j})
    else acc

private theorem foldl_updateEarliestStep {α : Type*} [DecidableEq α]
    (val : α → WithTop ℝ) :
    ∀ (L : List α) (S : Finset α) (acc : WithTop ℝ × Finset α),
      (acc.1 = S.inf val) →
      (acc.2 = if S.inf val = ⊤ then ∅ else S.filter (fun j => val j = S.inf val)) →
      let res := L.foldl (fun a j => updateEarliestStep a j (val j)) acc
      let S' := S ∪ L.toFinset
      res.1 = S'.inf val ∧
      res.2 = if S'.inf val = ⊤ then ∅ else S'.filter (fun j => val j = S'.inf val) := by
  intro L
  induction L with
  | nil =>
    intro S acc h1 h2
    simp [h1, h2]
  | cons j rest ih =>
    intro S acc h1 h2
    have hstep :
        let acc1 := updateEarliestStep acc j (val j)
        let S1 := insert j S
        acc1.1 = S1.inf val ∧
        acc1.2 = if S1.inf val = ⊤ then ∅ else S1.filter (fun x => val x = S1.inf val) := by
      dsimp only
      rw [Finset.inf_insert, ← h1]
      cases hval : val j with
      | top =>
        simp only [updateEarliestStep, top_inf_eq]
        refine ⟨trivial, ?_⟩
        rw [h2, ← h1]
        by_cases htop : acc.1 = ⊤
        · simp only [htop, ↓reduceIte]
        · simp only [htop, ↓reduceIte]
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hx, hvx⟩; exact ⟨Or.inr hx, hvx⟩
          · rintro ⟨rfl | hx, hvx⟩
            · exfalso; rw [hval] at hvx; exact htop hvx.symm
            · exact ⟨hx, hvx⟩
      | coe t =>
        simp only [updateEarliestStep]
        by_cases heq : (t : WithTop ℝ) = acc.1
        · have hinf : ((t : WithTop ℝ) ⊓ acc.1) = acc.1 := by rw [heq, inf_idem]
          have hntop : acc.1 ≠ ⊤ := by rw [← heq]; exact WithTop.coe_ne_top
          simp only [heq, ↓reduceIte, inf_idem, hntop]
          refine ⟨trivial, ?_⟩
          rw [h2, ← h1]
          simp only [hntop, ↓reduceIte]
          ext x
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨hx, hvx⟩)
            · exact ⟨Or.inl rfl, hval.trans heq⟩
            · exact ⟨Or.inr hx, hvx⟩
          · rintro ⟨rfl | hx, hvx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hvx⟩
        · by_cases hlt : (t : WithTop ℝ) < acc.1
          · have hinf : ((t : WithTop ℝ) ⊓ acc.1) = (t : WithTop ℝ) := min_eq_left hlt.le
            simp only [heq, hlt, ↓reduceIte, hinf, WithTop.coe_ne_top]
            refine ⟨trivial, ?_⟩
            ext x
            simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro rfl; exact ⟨Or.inl rfl, hval⟩
            · rintro ⟨rfl | hx, hvx⟩
              · rfl
              · exfalso
                have hle : acc.1 ≤ val x := by rw [h1]; exact Finset.inf_le hx
                rw [hvx] at hle
                exact not_lt_of_ge hle hlt
          · have hgt : acc.1 < (t : WithTop ℝ) := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hinf : ((t : WithTop ℝ) ⊓ acc.1) = acc.1 := min_eq_right hgt.le
            have hntop : acc.1 ≠ ⊤ := ne_top_of_lt hgt
            simp only [heq, hlt, ↓reduceIte, hinf, hntop]
            refine ⟨trivial, ?_⟩
            rw [h2, ← h1]
            simp only [hntop, ↓reduceIte]
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hx, hvx⟩; exact ⟨Or.inr hx, hvx⟩
            · rintro ⟨rfl | hx, hvx⟩
              · exfalso; rw [hval] at hvx; exact heq hvx
              · exact ⟨hx, hvx⟩
    have hrest := ih (insert j S) (updateEarliestStep acc j (val j)) hstep.1 hstep.2
    have hU : S ∪ (j :: rest).toFinset = insert j S ∪ rest.toFinset := by
      ext x; simp
    simpa only [List.foldl_cons, hU] using hrest

private noncomputable def earliestScanLoop {α : Type*} [DecidableEq α]
    (val : α → WithTop ℝ) (L : List α) (acc : WithTop ℝ × Finset α) :
    TimeM ℕ (WithTop ℝ × Finset α) :=
  L.foldlM (fun a j => do
    let _ ← TimeM.tick (1 : ℕ)
    pure (updateEarliestStep a j (val j))) acc

/-- Timed linear scan over a list `L` computing the earliest hit time and attaining indices in
`L.length + 1` steps (`TimeM ℕ`). -/
noncomputable def earliestScanM {α : Type*} [DecidableEq α]
    (val : α → WithTop ℝ) (L : List α) : TimeM ℕ (WithTop ℝ × Finset α) := do
  let _ ← TimeM.tick (1 : ℕ)
  earliestScanLoop val L (⊤, ∅)

private theorem foldlM_earliestScanM {α : Type*} [DecidableEq α]
    (val : α → WithTop ℝ) :
    ∀ (L : List α) (acc : WithTop ℝ × Finset α),
      (earliestScanLoop val L acc).ret =
          L.foldl (fun a j => updateEarliestStep a j (val j)) acc ∧
      (earliestScanLoop val L acc).time = L.length := by
  intro L
  induction L with
  | nil => intro acc; simp [earliestScanLoop]
  | cons j rest ih =>
    intro acc
    have hstep := ih (updateEarliestStep acc j (val j))
    simp only [earliestScanLoop, List.foldlM_cons, List.foldl_cons, List.length_cons,
      TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hstep.1, by have := hstep.2; simp only [earliestScanLoop] at this; omega⟩

theorem earliestScanM_spec {α : Type*} [DecidableEq α]
    (val : α → WithTop ℝ) (L : List α) :
    (earliestScanM val L).ret.1 = L.toFinset.inf val ∧
    (earliestScanM val L).ret.2 =
      (if L.toFinset.inf val = ⊤ then ∅
       else L.toFinset.filter (fun j => val j = L.toFinset.inf val)) ∧
    (earliestScanM val L).time = L.length + 1 := by
  have hf := foldlM_earliestScanM val L (⊤, ∅)
  have hfold := foldl_updateEarliestStep val L ∅ (⊤, ∅) (by simp) (by simp)
  simp only [Finset.empty_union] at hfold
  refine ⟨?_, ?_, ?_⟩
  · unfold earliestScanM
    simp only [TimeM.ret_bind, hf.1]
    exact hfold.1
  · unfold earliestScanM
    simp only [TimeM.ret_bind, hf.1]
    exact hfold.2
  · unfold earliestScanM
    simp only [TimeM.time_bind, TimeM.time_tick, hf.2]
    omega

/-- **Repaired Algorithm 3.1** (`tooCloseAlg`, `main.tex:340-385`) in `TimeM ℕ`:
solves the Too Close problem for `q₀` (`⟨0, hn⟩`) against all `q_j` (`j ≠ 0`) with step 2(c)
repaired to reset `earliestIndices := {j}` whenever `minTime` improves from `> 0` to `0`. -/
noncomputable def tooCloseAlg {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (hn : 0 < n) :
    TimeM ℕ (WithTop ℝ × Finset (Fin n)) :=
  earliestScanM (fun j => earliestTooClosePair hM f g ⟨0, hn⟩ j)
    ((List.finRange n).filter (· ≠ ⟨0, hn⟩))

private theorem filter_ne_finRange_toFinset {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter (· ≠ i)).toFinset = Finset.univ.erase i := by
  ext j; simp

private theorem filter_ne_finRange_length {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter (· ≠ i)).length = n - 1 := by
  have hnodup : ((List.finRange n).filter (· ≠ i)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup, filter_ne_finRange_toFinset,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- **Correctness and exact step count of repaired Algorithm 3.1** (`tooCloseAlg`). -/
theorem tooCloseAlg_correct {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (g : Fin n → ℝ) (hn : 0 < n) :
    (tooCloseAlg hM f g hn).ret.1 = tooCloseMinTime hM f g hn ∧
    (tooCloseAlg hM f g hn).ret.2 = tooCloseEarliestIndices hM f g hn ∧
    (tooCloseAlg hM f g hn).time = n := by
  have h := earliestScanM_spec (fun j => earliestTooClosePair hM f g ⟨0, hn⟩ j)
    ((List.finRange n).filter (· ≠ ⟨0, hn⟩))
  rw [filter_ne_finRange_toFinset, filter_ne_finRange_length] at h
  refine ⟨h.1, h.2.1, ?_⟩
  unfold tooCloseAlg
  rw [h.2.2]
  omega

/-- **Theorem 3.2 (asymptotic time bound)** (`tooCloseTHm`, `main.tex:387-406`):
for any family of moving-point instances indexed by `n`, repaired `tooCloseAlg` runs in
`Θ(n)` sequential time. -/
theorem tooCloseAlg_time_isTheta {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    (f : ∀ n, Fin n → Icc (0 : ℝ) M → X) (g : ∀ n, Fin n → ℝ) :
    (fun n : ℕ => if h : 0 < n then ((tooCloseAlg hM (f n) (g n) h).time : ℝ) else 0)
      =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  have heq : (fun n : ℕ => if h : 0 < n then ((tooCloseAlg hM (f n) (g n) h).time : ℝ) else 0) =
      (fun n : ℕ => (n : ℝ)) := by
    funext n
    split_ifs with h
    · rw [(tooCloseAlg_correct hM (f n) (g n) h).2.2]
    · have hn0 : n = 0 := by omega
      subst hn0; simp
  rw [heq]

/-! ### Query-complexity optimality (`Cslib.FreeM` / `Cslib.Query.LowerBound`) -/

/-- Object-inspection query oracle for dynamic point-objects in `ℝ^d`: querying index `j : ℕ`
returns the `d` coordinate polynomials of object `j` together with its threshold parameter. -/
inductive MotionObjQuery (d : ℕ) : Type → Type
  | getObj (j : ℕ) : MotionObjQuery d ((Fin d → Polynomial ℝ) × ℝ)

/-- Finite set of object indices queried by a `FreeM (MotionObjQuery d)` program under `oracle`. -/
def queriedIndices {d : ℕ} {α : Type}
    (oracle : {ι : Type} → MotionObjQuery d ι → ι) :
    FreeM (MotionObjQuery d) α → Finset ℕ
  | .pure _ => ∅
  | .liftBind (.getObj j) cont =>
      insert j (queriedIndices oracle (cont (oracle (.getObj j))))

theorem card_queriedIndices_le_countQueries {d : ℕ} {α : Type}
    (oracle : {ι : Type} → MotionObjQuery d ι → ι) :
    ∀ p : FreeM (MotionObjQuery d) α,
      (queriedIndices oracle p).card ≤ p.countQueries oracle
  | .pure _ => by
      simp [queriedIndices, FreeM.countQueries_pure]
  | .liftBind (.getObj j) cont => by
      have ih := card_queriedIndices_le_countQueries oracle (cont (oracle (.getObj j)))
      have hcnt : (FreeM.liftBind (MotionObjQuery.getObj j) cont).countQueries oracle =
          1 + (cont (oracle (.getObj j))).countQueries oracle := by
        change (FreeM.lift (MotionObjQuery.getObj j) >>= cont).countQueries oracle = _
        exact FreeM.countQueries_liftBind oracle (.getObj j) cont
      rw [hcnt, queriedIndices]
      exact (Finset.card_insert_le _ _).trans (by omega)

/-- Adversary indistinguishability lemma: if two oracles agree on every index queried during the
execution of `p` on `o₁`, then `p` returns the exact same output on `o₂`. -/
theorem eval_eq_of_agree_on_queried {d : ℕ} {α : Type}
    (o₁ o₂ : {ι : Type} → MotionObjQuery d ι → ι) :
    ∀ p : FreeM (MotionObjQuery d) α,
      (∀ j ∈ queriedIndices o₁ p, o₁ (.getObj j) = o₂ (.getObj j)) →
      p.eval o₁ = p.eval o₂
  | .pure a, _ => by simp [FreeM.eval_pure]
  | .liftBind (.getObj j) cont, hagree => by
      have hj : o₁ (.getObj j) = o₂ (.getObj j) :=
        hagree j (Finset.mem_insert_self j _)
      have hrest : ∀ k ∈ queriedIndices o₁ (cont (o₁ (.getObj j))),
          o₁ (.getObj k) = o₂ (.getObj k) :=
        fun k hk => hagree k (Finset.mem_insert_of_mem hk)
      have hev1 : (FreeM.liftBind (MotionObjQuery.getObj j) cont).eval o₁ =
          (cont (o₁ (.getObj j))).eval o₁ := by
        change (FreeM.lift (MotionObjQuery.getObj j) >>= cont).eval o₁ = _
        exact FreeM.eval_liftBind o₁ (.getObj j) cont
      have hev2 : (FreeM.liftBind (MotionObjQuery.getObj j) cont).eval o₂ =
          (cont (o₂ (.getObj j))).eval o₂ := by
        change (FreeM.lift (MotionObjQuery.getObj j) >>= cont).eval o₂ = _
        exact FreeM.eval_liftBind o₂ (.getObj j) cont
      rw [hev1, hev2, ← hj]
      exact eval_eq_of_agree_on_queried o₁ o₂ (cont (o₁ (.getObj j))) hrest

/-- Trajectory evaluated in the Manhattan metric directly from a `MotionObjQuery` oracle. -/
noncomputable def oracleManhattan {d : ℕ} (M : ℝ)
    (oracle : {ι : Type} → MotionObjQuery d ι → ι) (j : ℕ) (t : Icc (0 : ℝ) M) :
    PiLp 1 (fun _ : Fin d => ℝ) :=
  WithLp.toLp 1 (fun k : Fin d => ((oracle (.getObj j)).1 k).eval t.1)

/-- Threshold parameter for object `j` from a `MotionObjQuery` oracle. -/
def oracleThresh {d : ℕ} (oracle : {ι : Type} → MotionObjQuery d ι → ι) (j : ℕ) : ℝ :=
  (oracle (.getObj j)).2

private noncomputable def tooCloseQueryLoop (d : ℕ) {M : ℝ} (hM : 0 < M)
    (obj0 : (Fin d → Polynomial ℝ) × ℝ) (L : List ℕ) (acc : WithTop ℝ × Finset ℕ) :
    FreeM (MotionObjQuery d) (WithTop ℝ × Finset ℕ) :=
  L.foldlM (fun a idx => do
    let j := idx + 1
    let objJ ← FreeM.lift (MotionObjQuery.getObj j)
    let f0 : Icc (0 : ℝ) M → PiLp 1 (fun _ : Fin d => ℝ) :=
      fun t => WithLp.toLp 1 (fun k => (obj0.1 k).eval t.1)
    let fJ : Icc (0 : ℝ) M → PiLp 1 (fun _ : Fin d => ℝ) :=
      fun t => WithLp.toLp 1 (fun k => (objJ.1 k).eval t.1)
    let tj := firstLeTime hM (fun t => dist (f0 t) (fJ t)) (min obj0.2 objJ.2)
    pure (updateEarliestStep a j tj)) acc

/-- `FreeM` query program implementing repaired Algorithm 3.1 on `n` objects (`0, ..., n - 1`). -/
noncomputable def tooCloseQueryProg (d : ℕ) {M : ℝ} (hM : 0 < M) (n : ℕ) :
    FreeM (MotionObjQuery d) (WithTop ℝ × Finset ℕ) :=
  if n = 0 then pure (⊤, ∅)
  else do
    let obj0 ← FreeM.lift (MotionObjQuery.getObj 0)
    tooCloseQueryLoop d hM obj0 (List.range (n - 1)) (⊤, ∅)

private theorem eval_and_countQueries_foldlM_tooClose {d : ℕ} {M : ℝ} (hM : 0 < M)
    (oracle : {ι : Type} → MotionObjQuery d ι → ι) :
    ∀ (L : List ℕ) (acc : WithTop ℝ × Finset ℕ),
      (tooCloseQueryLoop d hM (oracle (.getObj 0)) L acc).eval oracle =
        L.foldl (fun a idx => updateEarliestStep a (idx + 1)
          (firstLeTime hM (fun t => dist (oracleManhattan M oracle 0 t)
            (oracleManhattan M oracle (idx + 1) t))
            (min (oracleThresh oracle 0) (oracleThresh oracle (idx + 1))))) acc ∧
      (tooCloseQueryLoop d hM (oracle (.getObj 0)) L acc).countQueries oracle = L.length := by
  intro L
  induction L with
  | nil => intro acc; simp [tooCloseQueryLoop, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons idx rest ih =>
    intro acc
    have hrest := ih (updateEarliestStep acc (idx + 1)
      (firstLeTime hM (fun t => dist (oracleManhattan M oracle 0 t)
        (oracleManhattan M oracle (idx + 1) t))
        (min (oracleThresh oracle 0) (oracleThresh oracle (idx + 1)))))
    refine ⟨?_, ?_⟩
    · simp only [tooCloseQueryLoop, List.foldlM_cons, List.foldl_cons, FreeM.eval_bind,
        FreeM.eval_lift, FreeM.eval_pure]
      exact hrest.1
    · simp only [tooCloseQueryLoop, List.foldlM_cons, List.length_cons, FreeM.countQueries_bind,
        FreeM.countQueries_lift, FreeM.countQueries_pure, FreeM.eval_bind,
        FreeM.eval_lift, FreeM.eval_pure]
      have hcnt := hrest.2
      simp only [tooCloseQueryLoop, oracleManhattan, oracleThresh] at hcnt
      rw [hcnt]
      omega

private theorem inf_range_succ_eq_erase_zero {n : ℕ} (hn : 0 < n) (g : ℕ → WithTop ℝ) :
    ((List.range (n - 1)).map (· + 1)).toFinset.inf g =
      (Finset.univ.erase ⟨0, hn⟩).inf (fun i : Fin n => g i.1) := by
  apply le_antisymm
  · refine Finset.le_inf fun i hi => ?_
    have hi0 : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
    have himem : i.1 ∈ ((List.range (n - 1)).map (· + 1)).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, List.mem_range]
      exact ⟨i.1 - 1, by omega, by omega⟩
    exact Finset.inf_le himem
  · refine Finset.le_inf fun j hj => ?_
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hj
    rcases hj with ⟨idx, hidx, rfl⟩
    have hjmem : (⟨idx + 1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, hn⟩ := by
      rw [Finset.mem_erase]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    exact Finset.inf_le (f := fun i : Fin n => g i.1) hjmem

/-- Correctness of `tooCloseQueryProg`: evaluating `tooCloseQueryProg d hM n` against any oracle
computes the exact earliest too-close time `tooCloseMinTime`. -/
theorem tooCloseQueryProg_correct {d : ℕ} {M : ℝ} (hM : 0 < M)
    (n : ℕ) (hn : 0 < n) (oracle : {ι : Type} → MotionObjQuery d ι → ι) :
    ((tooCloseQueryProg d hM n).eval oracle).1 =
      tooCloseMinTime hM (fun i : Fin n => oracleManhattan M oracle i.1)
        (fun i : Fin n => oracleThresh oracle i.1) hn := by
  have hn0 : n ≠ 0 := by omega
  unfold tooCloseQueryProg
  simp only [hn0, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift]
  have hev := (eval_and_countQueries_foldlM_tooClose hM oracle (List.range (n - 1)) (⊤, ∅)).1
  let hval : ℕ → WithTop ℝ := fun j => firstLeTime hM (fun t => dist (oracleManhattan M oracle 0 t)
    (oracleManhattan M oracle j t)) (min (oracleThresh oracle 0) (oracleThresh oracle j))
  have hfold := foldl_updateEarliestStep hval ((List.range (n - 1)).map (· + 1)) ∅ (⊤, ∅)
    (by simp) (by simp)
  rw [List.foldl_map] at hfold
  rw [hev, hfold.1]
  simp only [Finset.empty_union, tooCloseMinTime, earliestTooClosePair]
  exact inf_range_succ_eq_erase_zero hn hval

/-- Query upper bound for `tooCloseQueryProg`: at most `n` queries (`Cslib.Query.UpperBound`). -/
theorem tooCloseQueryProg_upperBound (d : ℕ) {M : ℝ} (hM : 0 < M) :
    Cslib.Query.UpperBound (tooCloseQueryProg d hM) id id := by
  refine Cslib.Query.UpperBound.of_pointwise monotone_id fun oracle n => ?_
  unfold tooCloseQueryProg
  split_ifs with hn0
  · subst hn0; simp [FreeM.countQueries_pure]
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift]
    have hcnt := (eval_and_countQueries_foldlM_tooClose hM oracle (List.range (n - 1)) (⊤, ∅)).2
    rw [hcnt, List.length_range]
    dsimp only [id]
    omega

/-- **Theorem 3.2 (optimality lower bound)** (`tooCloseTHm`, `main.tex:404-406`):
for any dimension `d > 0`, any `FreeM (MotionObjQuery d)` algorithm that correctly computes the
earliest too-close time for object `0` on `[0, M]` must make at least `n - 1` object queries in
the worst case (`Cslib.Query.LowerBound`). -/
theorem tooClose_query_lowerBound {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 < M)
    (prog : ℕ → FreeM (MotionObjQuery d) (WithTop ℝ × Finset ℕ))
    (hcorrect : ∀ (n : ℕ) (hn : 0 < n) (oracle : {ι : Type} → MotionObjQuery d ι → ι),
      ((prog n).eval oracle).1 =
        tooCloseMinTime hM (fun i : Fin n => oracleManhattan M oracle i.1)
          (fun i : Fin n => oracleThresh oracle i.1) hn) :
    Cslib.Query.LowerBound prog id (fun n => n - 1) := by
  intro n
  refine ⟨n, le_rfl, ?_⟩
  -- Construct the "all-safe" oracle: `q₀` at 0, all `q_j` (`j ≥ 1`) at `(2, 0, ..., 0)`, `g = 1`.
  let e0 : Fin d → Polynomial ℝ := fun k =>
    if k = ⟨0, hd⟩ then Polynomial.C (2 : ℝ) else 0
  let oSafe : {ι : Type} → MotionObjQuery d ι → ι := fun {_} q =>
    match q with
    | .getObj 0 => (fun _ => 0, (1 : ℝ))
    | .getObj (_ + 1) => (e0, (1 : ℝ))
  refine ⟨oSafe, ?_⟩
  by_cases hn : n ≤ 1
  · dsimp only; omega
  · have hn0 : 0 < n := by omega
    -- Show every `j ∈ Finset.Ico 1 n` must lie in `queriedIndices oSafe (prog n)`.
    have hsub : Finset.Ico 1 n ⊆ queriedIndices oSafe (prog n) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      by_contra hnot
      let oBad : {ι : Type} → MotionObjQuery d ι → ι := fun {_} q =>
        match q with
        | .getObj k => if k = j then (fun _ => 0, (1 : ℝ)) else oSafe (.getObj k)
      have hagree : ∀ k ∈ queriedIndices oSafe (prog n),
          oSafe (.getObj k) = oBad (.getObj k) := by
        intro k hk
        have hne : k ≠ j := fun hkj => hnot (hkj ▸ hk)
        simp [oBad, hne]
      have hev_eq := eval_eq_of_agree_on_queried oSafe oBad (prog n) hagree
      -- On `oSafe`, every `i ≠ 0` stays at Manhattan distance `2 > 1 = min 1 1`.
      have hsafe_top : tooCloseMinTime hM (fun i : Fin n => oracleManhattan M oSafe i.1)
          (fun i : Fin n => oracleThresh oSafe i.1) hn0 = ⊤ := by
        unfold tooCloseMinTime
        rw [Finset.inf_eq_top_iff]
        intro i hi
        have hi0 : i.1 ≠ 0 := by
          intro h0; exact (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        unfold earliestTooClosePair
        rw [firstLeTime_eq_top_iff]
        intro t
        have hdist : dist (oracleManhattan M oSafe 0 t) (oracleManhattan M oSafe i.1 t) = 2 := by
          rw [oracleManhattan, oracleManhattan, PiLp.dist_eq_of_L1]
          cases hival : i.1 with
          | zero => exact absurd hival hi0
          | succ m =>
            have hsum : ∑ k : Fin d, dist ((0 : Polynomial ℝ).eval t.1) ((e0 k).eval t.1) = 2 := by
              rw [Finset.sum_eq_single ⟨0, hd⟩]
              · simp [e0]
              · intro k _ hkne; simp [e0, hkne]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            simpa [oSafe] using hsum
        have hth : min (oracleThresh oSafe 0) (oracleThresh oSafe i.1) = 1 := by
          cases hival : i.1 with
          | zero => exact absurd hival hi0
          | succ m => simp [oracleThresh, oSafe]
        rw [hdist, hth]; norm_num
      -- On `oBad`, object `j` coincides with `0` at `t = 0`, so min time `≤ 0 < ⊤`.
      have hbad_le : tooCloseMinTime hM (fun i : Fin n => oracleManhattan M oBad i.1)
          (fun i : Fin n => oracleThresh oBad i.1) hn0 ≤ ((0 : ℝ) : WithTop ℝ) := by
        unfold tooCloseMinTime
        have hjmem : (⟨j, hj.2⟩ : Fin n) ∈ Finset.univ.erase ⟨0, hn0⟩ := by
          rw [Finset.mem_erase]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        refine (Finset.inf_le hjmem).trans ?_
        have hcont : Continuous (fun t : Icc (0 : ℝ) M =>
            dist (oracleManhattan M oBad 0 t) (oracleManhattan M oBad j t)) := by
          have hc0 : Continuous (oracleManhattan M oBad 0) :=
            (PiLp.continuous_toLp 1 (fun _ : Fin d => ℝ)).comp
              (continuous_pi fun k => ((oBad (.getObj 0)).1 k).continuous.comp
                continuous_subtype_val)
          have hcj : Continuous (oracleManhattan M oBad j) :=
            (PiLp.continuous_toLp 1 (fun _ : Fin d => ℝ)).comp
              (continuous_pi fun k => ((oBad (.getObj j)).1 k).continuous.comp
                continuous_subtype_val)
          exact hc0.dist hcj
        have h0eq : earliestTooClosePair hM (fun i : Fin n => oracleManhattan M oBad i.1)
            (fun i : Fin n => oracleThresh oBad i.1) ⟨0, hn0⟩ ⟨j, hj.2⟩ =
            ((0 : ℝ) : WithTop ℝ) := by
          unfold earliestTooClosePair
          rw [firstLeTime_eq_zero_iff hM hcont]
          have hd0 : dist (oracleManhattan M oBad 0 ⟨0, le_rfl, hM.le⟩)
              (oracleManhattan M oBad j ⟨0, le_rfl, hM.le⟩) = 0 := by
            rw [oracleManhattan, oracleManhattan, PiLp.dist_eq_of_L1]
            simp [oBad, oSafe]
          have hth : min (oracleThresh oBad 0) (oracleThresh oBad j) = 1 := by
            simp [oracleThresh, oBad, oSafe]
          rw [hd0, hth]; norm_num
        exact le_of_eq h0eq
      have h1 := hcorrect n hn0 oSafe
      have h2 := hcorrect n hn0 oBad
      rw [hsafe_top] at h1
      rw [hev_eq, h2] at h1
      rw [h1] at hbad_le
      exact not_lt_of_ge hbad_le (WithTop.coe_lt_top (0 : ℝ))
    calc n - 1 = (Finset.Ico 1 n).card := by simp
      _ ≤ (queriedIndices oSafe (prog n)).card := Finset.card_le_card hsub
      _ ≤ (prog n).countQueries oSafe := card_queriedIndices_le_countQueries oSafe (prog n)

/-! ### Section 4: The "Too Far" Problem (`main.tex:408-421`) -/

/-- Two objects `i` and `j` are "too far" to communicate at time `t` when their distance meets or
exceeds their joint communication range `min (r i) (r j)`. -/
def IsTooFarAt {X : Type*} [MetricSpace X] {M : ℝ} {n : ℕ}
    (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ)
    (i j : Fin n) (t : Icc (0 : ℝ) M) : Prop :=
  min (r i) (r j) ≤ dist (f i t) (f j t)

/-- Earliest time in `[0, M]` when objects `i` and `j` are too far (or `⊤` if never). -/
noncomputable def earliestTooFarPair {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (i j : Fin n) : WithTop ℝ :=
  firstGeTime hM (fun t => dist (f i t) (f j t)) (min (r i) (r j))

theorem earliestTooFarPair_eq {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (i j : Fin n) :
    earliestTooFarPair hM f r i j =
      firstLeTime hM (fun t => -(dist (f i t) (f j t))) (-(min (r i) (r j))) := by
  rfl

/-- Minimum time in `[0, M]` at which reference object `q₀` (`⟨0, hn⟩`) is too far from some
other object `q_j` (`j ≠ 0`), or `⊤` if no such time exists. -/
noncomputable def tooFarMinTime {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (hn : 0 < n) : WithTop ℝ :=
  (Finset.univ.erase ⟨0, hn⟩).inf (fun j => earliestTooFarPair hM f r ⟨0, hn⟩ j)

theorem tooFarMinTime_eq_inf {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (hn : 0 < n) :
    tooFarMinTime hM f r hn =
      (Finset.univ.erase ⟨0, hn⟩).inf (fun j => earliestTooFarPair hM f r ⟨0, hn⟩ j) := by
  rfl

/-- Set of all indices `j ≠ 0` attaining the earliest too-far time with `q₀` (empty if never). -/
noncomputable def tooFarEarliestIndices {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (hn : 0 < n) : Finset (Fin n) :=
  let tmin := tooFarMinTime hM f r hn
  if tmin = ⊤ then ∅
  else (Finset.univ.erase ⟨0, hn⟩).filter
    (fun j => earliestTooFarPair hM f r ⟨0, hn⟩ j = tmin)

/-- **Section 4 "Too Far" algorithm** (`main.tex:418-420`) in `TimeM ℕ`: symmetric linear scan
to `tooCloseAlg`. -/
noncomputable def tooFarAlg {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (hn : 0 < n) :
    TimeM ℕ (WithTop ℝ × Finset (Fin n)) :=
  earliestScanM (fun j => earliestTooFarPair hM f r ⟨0, hn⟩ j)
    ((List.finRange n).filter (· ≠ ⟨0, hn⟩))

/-- **Correctness and exact step count of the "Too Far" algorithm** (Section 4). -/
theorem tooFarAlg_correct {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (r : Fin n → ℝ) (hn : 0 < n) :
    (tooFarAlg hM f r hn).ret.1 = tooFarMinTime hM f r hn ∧
    (tooFarAlg hM f r hn).ret.2 = tooFarEarliestIndices hM f r hn ∧
    (tooFarAlg hM f r hn).time = n := by
  have h := earliestScanM_spec (fun j => earliestTooFarPair hM f r ⟨0, hn⟩ j)
    ((List.finRange n).filter (· ≠ ⟨0, hn⟩))
  rw [filter_ne_finRange_toFinset, filter_ne_finRange_length] at h
  refine ⟨h.1, h.2.1, ?_⟩
  unfold tooFarAlg
  rw [h.2.2]
  omega

/-- **Section 4 asymptotic time bound**: `tooFarAlg` runs in `Θ(n)` sequential time. -/
theorem tooFarAlg_time_isTheta {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    (f : ∀ n, Fin n → Icc (0 : ℝ) M → X) (r : ∀ n, Fin n → ℝ) :
    (fun n : ℕ => if h : 0 < n then ((tooFarAlg hM (f n) (r n) h).time : ℝ) else 0)
      =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  have heq : (fun n : ℕ => if h : 0 < n then ((tooFarAlg hM (f n) (r n) h).time : ℝ) else 0) =
      (fun n : ℕ => (n : ℝ)) := by
    funext n
    split_ifs with h
    · rw [(tooFarAlg_correct hM (f n) (r n) h).2.2]
    · have hn0 : n = 0 := by omega
      subst hn0; simp
  rw [heq]

private noncomputable def tooFarQueryLoop (d : ℕ) {M : ℝ} (hM : 0 < M)
    (obj0 : (Fin d → Polynomial ℝ) × ℝ) (L : List ℕ) (acc : WithTop ℝ × Finset ℕ) :
    FreeM (MotionObjQuery d) (WithTop ℝ × Finset ℕ) :=
  L.foldlM (fun a idx => do
    let j := idx + 1
    let objJ ← FreeM.lift (MotionObjQuery.getObj j)
    let f0 : Icc (0 : ℝ) M → PiLp 1 (fun _ : Fin d => ℝ) :=
      fun t => WithLp.toLp 1 (fun k => (obj0.1 k).eval t.1)
    let fJ : Icc (0 : ℝ) M → PiLp 1 (fun _ : Fin d => ℝ) :=
      fun t => WithLp.toLp 1 (fun k => (objJ.1 k).eval t.1)
    let tj := firstGeTime hM (fun t => dist (f0 t) (fJ t)) (min obj0.2 objJ.2)
    pure (updateEarliestStep a j tj)) acc

/-- `FreeM` query program implementing the Section 4 "Too Far" algorithm on `n` objects. -/
noncomputable def tooFarQueryProg (d : ℕ) {M : ℝ} (hM : 0 < M) (n : ℕ) :
    FreeM (MotionObjQuery d) (WithTop ℝ × Finset ℕ) :=
  if n = 0 then pure (⊤, ∅)
  else do
    let obj0 ← FreeM.lift (MotionObjQuery.getObj 0)
    tooFarQueryLoop d hM obj0 (List.range (n - 1)) (⊤, ∅)

private theorem eval_and_countQueries_foldlM_tooFar {d : ℕ} {M : ℝ} (hM : 0 < M)
    (oracle : {ι : Type} → MotionObjQuery d ι → ι) :
    ∀ (L : List ℕ) (acc : WithTop ℝ × Finset ℕ),
      (tooFarQueryLoop d hM (oracle (.getObj 0)) L acc).eval oracle =
        L.foldl (fun a idx => updateEarliestStep a (idx + 1)
          (firstGeTime hM (fun t => dist (oracleManhattan M oracle 0 t)
            (oracleManhattan M oracle (idx + 1) t))
            (min (oracleThresh oracle 0) (oracleThresh oracle (idx + 1))))) acc ∧
      (tooFarQueryLoop d hM (oracle (.getObj 0)) L acc).countQueries oracle = L.length := by
  intro L
  induction L with
  | nil => intro acc; simp [tooFarQueryLoop, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons idx rest ih =>
    intro acc
    have hrest := ih (updateEarliestStep acc (idx + 1)
      (firstGeTime hM (fun t => dist (oracleManhattan M oracle 0 t)
        (oracleManhattan M oracle (idx + 1) t))
        (min (oracleThresh oracle 0) (oracleThresh oracle (idx + 1)))))
    refine ⟨?_, ?_⟩
    · simp only [tooFarQueryLoop, List.foldlM_cons, List.foldl_cons, FreeM.eval_bind,
        FreeM.eval_lift, FreeM.eval_pure]
      exact hrest.1
    · simp only [tooFarQueryLoop, List.foldlM_cons, List.length_cons, FreeM.countQueries_bind,
        FreeM.countQueries_lift, FreeM.countQueries_pure, FreeM.eval_bind,
        FreeM.eval_lift, FreeM.eval_pure]
      have hcnt := hrest.2
      simp only [tooFarQueryLoop, oracleManhattan, oracleThresh] at hcnt
      rw [hcnt]
      omega

/-- Correctness of `tooFarQueryProg`: evaluating `tooFarQueryProg d hM n` against any oracle
computes the exact earliest too-far time `tooFarMinTime`. -/
theorem tooFarQueryProg_correct {d : ℕ} {M : ℝ} (hM : 0 < M)
    (n : ℕ) (hn : 0 < n) (oracle : {ι : Type} → MotionObjQuery d ι → ι) :
    ((tooFarQueryProg d hM n).eval oracle).1 =
      tooFarMinTime hM (fun i : Fin n => oracleManhattan M oracle i.1)
        (fun i : Fin n => oracleThresh oracle i.1) hn := by
  have hn0 : n ≠ 0 := by omega
  unfold tooFarQueryProg
  simp only [hn0, ↓reduceIte, FreeM.eval_bind, FreeM.eval_lift]
  have hev := (eval_and_countQueries_foldlM_tooFar hM oracle (List.range (n - 1)) (⊤, ∅)).1
  let hval : ℕ → WithTop ℝ := fun j => firstGeTime hM (fun t => dist (oracleManhattan M oracle 0 t)
    (oracleManhattan M oracle j t)) (min (oracleThresh oracle 0) (oracleThresh oracle j))
  have hfold := foldl_updateEarliestStep hval ((List.range (n - 1)).map (· + 1)) ∅ (⊤, ∅)
    (by simp) (by simp)
  rw [List.foldl_map] at hfold
  rw [hev, hfold.1]
  simp only [Finset.empty_union, tooFarMinTime, earliestTooFarPair]
  exact inf_range_succ_eq_erase_zero hn hval

/-- Query upper bound for `tooFarQueryProg`: at most `n` queries (`Cslib.Query.UpperBound`). -/
theorem tooFarQueryProg_upperBound (d : ℕ) {M : ℝ} (hM : 0 < M) :
    Cslib.Query.UpperBound (tooFarQueryProg d hM) id id := by
  refine Cslib.Query.UpperBound.of_pointwise monotone_id fun oracle n => ?_
  unfold tooFarQueryProg
  split_ifs with hn0
  · subst hn0; simp [FreeM.countQueries_pure]
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift]
    have hcnt := (eval_and_countQueries_foldlM_tooFar hM oracle (List.range (n - 1)) (⊤, ∅)).2
    rw [hcnt, List.length_range]
    dsimp only [id]
    omega

/-- **Section 4 optimality lower bound**: for any dimension `d > 0`, any `FreeM (MotionObjQuery d)`
algorithm that correctly computes the earliest too-far time for object `0` on `[0, M]` must make
at least `n - 1` object queries in the worst case (`Cslib.Query.LowerBound`). -/
theorem tooFar_query_lowerBound {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 < M)
    (prog : ℕ → FreeM (MotionObjQuery d) (WithTop ℝ × Finset ℕ))
    (hcorrect : ∀ (n : ℕ) (hn : 0 < n) (oracle : {ι : Type} → MotionObjQuery d ι → ι),
      ((prog n).eval oracle).1 =
        tooFarMinTime hM (fun i : Fin n => oracleManhattan M oracle i.1)
          (fun i : Fin n => oracleThresh oracle i.1) hn) :
    Cslib.Query.LowerBound prog id (fun n => n - 1) := by
  intro n
  refine ⟨n, le_rfl, ?_⟩
  let e0 : Fin d → Polynomial ℝ := fun k =>
    if k = ⟨0, hd⟩ then Polynomial.C (2 : ℝ) else 0
  let oSafe : {ι : Type} → MotionObjQuery d ι → ι := fun {_} q =>
    match q with
    | .getObj _ => (fun _ => 0, (1 : ℝ))
  refine ⟨oSafe, ?_⟩
  by_cases hn : n ≤ 1
  · dsimp only; omega
  · have hn0 : 0 < n := by omega
    have hsub : Finset.Ico 1 n ⊆ queriedIndices oSafe (prog n) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      by_contra hnot
      let oBad : {ι : Type} → MotionObjQuery d ι → ι := fun {_} q =>
        match q with
        | .getObj k => if k = j then (e0, (1 : ℝ)) else oSafe (.getObj k)
      have hagree : ∀ k ∈ queriedIndices oSafe (prog n),
          oSafe (.getObj k) = oBad (.getObj k) := by
        intro k hk
        have hne : k ≠ j := fun hkj => hnot (hkj ▸ hk)
        simp [oBad, hne]
      have hev_eq := eval_eq_of_agree_on_queried oSafe oBad (prog n) hagree
      have hsafe_top : tooFarMinTime hM (fun i : Fin n => oracleManhattan M oSafe i.1)
          (fun i : Fin n => oracleThresh oSafe i.1) hn0 = ⊤ := by
        unfold tooFarMinTime
        rw [Finset.inf_eq_top_iff]
        intro i _
        unfold earliestTooFarPair
        rw [firstGeTime_eq_top_iff]
        intro t
        have hdist : dist (oracleManhattan M oSafe 0 t) (oracleManhattan M oSafe i.1 t) = 0 := by
          rw [oracleManhattan, oracleManhattan, PiLp.dist_eq_of_L1]
          simp [oSafe]
        have hth : min (oracleThresh oSafe 0) (oracleThresh oSafe i.1) = 1 := by
          simp [oracleThresh, oSafe]
        rw [hdist, hth]; norm_num
      have hbad_le : tooFarMinTime hM (fun i : Fin n => oracleManhattan M oBad i.1)
          (fun i : Fin n => oracleThresh oBad i.1) hn0 ≤ ((0 : ℝ) : WithTop ℝ) := by
        unfold tooFarMinTime
        have hjmem : (⟨j, hj.2⟩ : Fin n) ∈ Finset.univ.erase ⟨0, hn0⟩ := by
          rw [Finset.mem_erase]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
        refine (Finset.inf_le hjmem).trans ?_
        have hcont : Continuous (fun t : Icc (0 : ℝ) M =>
            dist (oracleManhattan M oBad 0 t) (oracleManhattan M oBad j t)) := by
          have hc0 : Continuous (oracleManhattan M oBad 0) :=
            (PiLp.continuous_toLp 1 (fun _ : Fin d => ℝ)).comp
              (continuous_pi fun k => ((oBad (.getObj 0)).1 k).continuous.comp
                continuous_subtype_val)
          have hcj : Continuous (oracleManhattan M oBad j) :=
            (PiLp.continuous_toLp 1 (fun _ : Fin d => ℝ)).comp
              (continuous_pi fun k => ((oBad (.getObj j)).1 k).continuous.comp
                continuous_subtype_val)
          exact hc0.dist hcj
        have h0eq : earliestTooFarPair hM (fun i : Fin n => oracleManhattan M oBad i.1)
            (fun i : Fin n => oracleThresh oBad i.1) ⟨0, hn0⟩ ⟨j, hj.2⟩ =
            ((0 : ℝ) : WithTop ℝ) := by
          unfold earliestTooFarPair
          rw [firstGeTime_eq_zero_iff hM hcont]
          have hjne0 : (0 : ℕ) ≠ j := by omega
          have hd0 : dist (oracleManhattan M oBad 0 ⟨0, le_rfl, hM.le⟩)
              (oracleManhattan M oBad j ⟨0, le_rfl, hM.le⟩) = 2 := by
            rw [oracleManhattan, oracleManhattan, PiLp.dist_eq_of_L1]
            have hsum : ∑ k : Fin d, dist ((0 : Polynomial ℝ).eval 0) ((e0 k).eval 0) = 2 := by
              rw [Finset.sum_eq_single ⟨0, hd⟩]
              · simp [e0]
              · intro k _ hkne; simp [e0, hkne]
              · intro habs; exact absurd (Finset.mem_univ _) habs
            simpa [oBad, hjne0, oSafe] using hsum
          have hth : min (oracleThresh oBad 0) (oracleThresh oBad j) = 1 := by
            simp [oracleThresh, oBad, hjne0, oSafe]
          rw [hd0, hth]; norm_num
        exact le_of_eq h0eq
      have h1 := hcorrect n hn0 oSafe
      have h2 := hcorrect n hn0 oBad
      rw [hsafe_top] at h1
      rw [hev_eq, h2] at h1
      rw [h1] at hbad_le
      exact not_lt_of_ge hbad_le (WithTop.coe_lt_top (0 : ℝ))
    calc n - 1 = (Finset.Ico 1 n).card := by simp
      _ ≤ (queriedIndices oSafe (prog n)).card := Finset.card_le_card hsub
      _ ≤ (prog n).countQueries oSafe := card_queriedIndices_le_countQueries oSafe (prog n)

end Papers.arxiv_2509_21681

end
