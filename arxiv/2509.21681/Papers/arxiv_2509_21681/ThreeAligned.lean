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
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WithBot
public import Papers.arxiv_2509_21681.AbsValue
public import Papers.arxiv_2509_21681.Combine
public import Papers.arxiv_2509_21681.Piecewise
public import Papers.arxiv_2509_21681.PolyPartition
public import Papers.arxiv_2509_21681.TooCloseFar

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Manhattan Distance Pieces and the "3 Aligned" Problem (Section 5.1–5.2)

This module formalizes the remaining results of Section 5 of Laurence Boxer, *"Algorithms for
Dynamic Computational Geometry with Applications"* (`arXiv:2509.21681`):

- **Corollary 5.7** (`multidim-zeroes`, `corollary_multidim_zeroes`): Manhattan norm
  `∑ k, |p_k(t)|` of `d` degree-`≤ s` polynomials has `≤ d * s` switchpoints and `≤ d * s + 1`
  pieces based on signed coordinate sums, computable by `manhattanNormPiecesAlg` in `Θ(1)` time
  for bounded `d, s`.
- **Corollary 5.8** (`piecesOfDistFunct`) and **Remark 5.12** (`distSwitches`): pairwise
  Manhattan distance `D_{i,j}(t)` of a `MovingPointSystem` has `≤ d * s` switchpoints and
  `≤ d * s + 1` pieces, computable in `Θ(1)` time for bounded `d, s`.
- **Section 5.2 approximate collinearity** (equations `approxCollinIneq`, `useForTime0`,
  `approxCollinEq`): nonnegativity via triangle inequality, continuity first-crossing trichotomy,
  and the `3 * d * s` switchpoint bound via Corollary 5.11 (`collinExcess_pieces_bound`).
- **Lemma 5.13** (`pieceExtrema`, `lemma_pieceExtrema`): global minimum and maximum of a
  differentiable function on `[a, b]` occur in `{a, b} ∪ {t ∈ [a, b] | deriv f t = 0}`.
- **Remark 5.14** (`whatsCentered`) and **Algorithm 5.15** (`3alignedAlg`):
  - Compiling counterexample (`threeAlignedAlg_literal_t0_counterexample`) to the literal `t = 0`
    check citing only equation (`useForTime0`).
  - Repaired all-3-orderings algorithm (`threeAlignedAlg`) and `q₀`-centered variant
    (`threeAlignedCenteredAlg`) in `TimeM ℕ`, with correctness and `Θ(n²)` asymptotic runtime.
  - Pair-oracle `Cslib.FreeM` / `Cslib.Query.LowerBound` optimality (`(n - 1).choose 2` queries)
    and an explicit `d = 1` scope theorem (`threeAligned_dim1_always_collinear`).
- **Joint non-vacuity witness** (`joint_movingPointSystem_witness`): a concrete non-degenerate
  `MovingPointSystem 2 4` inhabiting the Too Close, Too Far, and 3 Aligned theorems simultaneously
  at strictly interior event times.
-/

public section

namespace Papers.arxiv_2509_21681

open Cslib Cslib.Algorithms.Lean Filter Set

/-! ### Corollary 5.7 (`multidim-zeroes`), Corollary 5.8, and Remark 5.12 -/

/-- Manhattan (`ℓ₁`) norm of a `d`-tuple of real coordinate polynomials on `[0, M]`:
`t ↦ ∑ k : Fin d, |(coords k).eval t|`. -/
noncomputable def manhattanNorm {d : ℕ} {M : ℝ}
    (coords : Fin d → Polynomial ℝ) (t : Icc (0 : ℝ) M) : ℝ :=
  ∑ k : Fin d, |(coords k).eval t.1|

theorem manhattanNorm_eq_norm {d : ℕ} {M : ℝ}
    (coords : Fin d → Polynomial ℝ) (t : Icc (0 : ℝ) M) :
    manhattanNorm coords t = ‖WithLp.toLp 1 (fun k : Fin d => (coords k).eval t.1)‖ := by
  rw [PiLp.norm_eq_of_L1, manhattanNorm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs]

/-- Set of signed coordinate-sum polynomials `{∑ k, ± coords k}` forming the piecewise-polynomial
basis for the Manhattan norm `∑ k, |coords k|` (Corollary 5.7). -/
def signedCoordBasis {d : ℕ} (coords : Fin d → Polynomial ℝ) : Set (Polynomial ℝ) :=
  {p | ∃ σ : Fin d → ℤ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
    p = ∑ k : Fin d, Polynomial.C (σ k : ℝ) * coords k}

private noncomputable def coordAbsAlg (M : ℝ) (p : Polynomial ℝ) (roots : List ℝ) :
    TimeM ℕ (List PolyPiece) := by
  classical
  exact if p = 0 then (do let _ ← TimeM.tick (1 : ℕ); pure [⟨0, 0, M⟩])
    else absValueAlg M p roots

/-- Timed algorithm (`TimeM ℕ`) computing the compressed piecewise-polynomial partition of
`manhattanNorm coords` given sorted root lists `roots k` for each nonzero coordinate `k : Fin d`. -/
noncomputable def manhattanNormPiecesAlg :
    ∀ {d : ℕ}, ℝ → (Fin d → Polynomial ℝ) → (Fin d → List ℝ) → TimeM ℕ (List PolyPiece)
  | 0, M, _, _ => do
      let _ ← TimeM.tick (1 : ℕ)
      pure [⟨0, 0, M⟩]
  | _ + 1, M, coords, roots => do
      let L0 ← coordAbsAlg M (coords 0) (roots 0)
      let Lrest ← manhattanNormPiecesAlg M (fun k => coords k.succ) (fun k => roots k.succ)
      combineAlg (· + ·) L0 Lrest

private theorem manhattanNormPiecesAlg_spec {M : ℝ} (hM : 0 < M) :
    ∀ {d s : ℕ} (coords : Fin d → Polynomial ℝ) (roots : Fin d → List ℝ),
      (∀ k, (coords k).natDegree ≤ s) →
      (∀ k, (roots k).Pairwise (· < ·)) →
      (∀ k, ∀ r ∈ roots k, r ∈ Icc (0 : ℝ) M) →
      (∀ k, coords k ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) M, (coords k).eval x = 0 → x ∈ roots k) →
      (∀ k, (roots k).length ≤ s) →
      let res := manhattanNormPiecesAlg M coords roots
      IsPolyPartition M (manhattanNorm coords) res.ret ∧
      IsCompressed res.ret ∧
      (∀ pp ∈ res.ret, pp.poly ∈ signedCoordBasis coords) ∧
      res.ret.length ≤ d * s + 1 ∧
      res.time ≤ (d + 1) * (2 * d * s + 14) := by
  intro d
  induction d with
  | zero =>
    intro s coords roots _ _ _ _ _
    dsimp only [manhattanNormPiecesAlg]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure]
    have hpart : IsPolyPartition M (manhattanNorm coords) [⟨0, 0, M⟩] := by
      rw [isPolyPartition_iff]
      refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
      intro pp hpp
      simp only [List.mem_singleton] at hpp; subst hpp
      refine ⟨hM, ?_⟩
      rw [eqOnSubinterval_iff]
      intro t _
      simp only [manhattanNorm, polyOn_apply, Polynomial.eval_zero, Fin.sum_univ_zero]
    refine ⟨hpart, isCompressed_singleton _, ?_, by simp, by omega⟩
    intro pp hpp
    simp only [List.mem_singleton] at hpp; subst hpp
    exact ⟨Fin.elim0, fun k => k.elim0, by simp⟩
  | succ d ih =>
    intro s coords roots hdeg hsorted hmem hcomp hlen
    dsimp only
    simp only [manhattanNormPiecesAlg, TimeM.ret_bind, TimeM.time_bind]
    have hm0_spec :
        IsPolyPartition M (fun t => |polyOn M (coords 0) t|)
          (coordAbsAlg M (coords 0) (roots 0)).ret ∧
        (∀ pp ∈ (coordAbsAlg M (coords 0) (roots 0)).ret,
          pp.poly ∈ ({coords 0, -(coords 0)} : Set (Polynomial ℝ))) ∧
        (coordAbsAlg M (coords 0) (roots 0)).ret.length ≤ s + 1 ∧
        (coordAbsAlg M (coords 0) (roots 0)).time ≤ 2 * s + 7 := by
      unfold coordAbsAlg
      split_ifs with hp0
      · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure,
          TimeM.time_pure]
        have hpart0 : IsPolyPartition M (fun t => |polyOn M (coords 0) t|) [⟨0, 0, M⟩] := by
          rw [isPolyPartition_iff]
          refine ⟨List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _, ?_⟩
          intro pp hpp
          simp only [List.mem_singleton] at hpp; subst hpp
          refine ⟨hM, ?_⟩
          rw [eqOnSubinterval_iff]
          intro t _
          simp [hp0]
        refine ⟨hpart0, ?_, by simp, by omega⟩
        intro pp hpp
        simp only [List.mem_singleton] at hpp; subst hpp
        exact Or.inl hp0.symm
      · have h0 := absValueAlg_correct hM (coords 0) (hsorted 0) (hmem 0) (hcomp 0 hp0)
        have h0_time : (absValueAlg M (coords 0) (roots 0)).time ≤ 2 * s + 7 :=
          (absValueAlg_time_le M (coords 0) (roots 0)).2.trans (by have := hlen 0; omega)
        have hsw_le : (switchpoints M (fun t => |polyOn M (coords 0) t|)
            {polyOn M (coords 0), -(polyOn M (coords 0))}).ncard ≤ s :=
          (absValueLem_poly hM (coords 0)).2.2.1.trans (hdeg 0)
        have h0_len : (absValueAlg M (coords 0) (roots 0)).ret.length ≤ s + 1 := by
          have := h0.2.2.2.2.2; omega
        exact ⟨h0.1, h0.2.2.1, h0_len, h0_time⟩
    have hrest := ih (fun k => coords k.succ) (fun k => roots k.succ)
      (fun k => hdeg k.succ) (fun k => hsorted k.succ) (fun k => hmem k.succ)
      (fun k => hcomp k.succ) (fun k => hlen k.succ)
    have hcomb := combineAlg_spec (· + ·) (· + ·) (fun p q t => by simp) hm0_spec.1 hrest.1
    have hfun_eq : (fun t : Icc (0 : ℝ) M =>
        |polyOn M (coords 0) t| + manhattanNorm (fun k => coords k.succ) t) =
        manhattanNorm coords := by
      funext t
      rw [manhattanNorm, manhattanNorm, Fin.sum_univ_succ]
      rfl
    have hpart : IsPolyPartition M (manhattanNorm coords)
        (combineAlg (· + ·) (coordAbsAlg M (coords 0) (roots 0)).ret
          (manhattanNormPiecesAlg M (fun k => coords k.succ) (fun k => roots k.succ)).ret).ret := by
      rw [← hfun_eq]
      exact hcomb.1
    refine ⟨hpart, hcomb.2.1, ?_, ?_, ?_⟩
    · intro pp hpp
      obtain ⟨p1, hp1, p2, hp2, heq⟩ := hcomb.2.2.1 pp hpp
      have hp1_mem := hm0_spec.2.1 p1 hp1
      obtain ⟨σr, hσr, hpr_eq⟩ := hrest.2.2.1 p2 hp2
      rcases hp1_mem with hp1_pos | hp1_neg
      · refine ⟨Fin.cons (1 : ℤ) σr, ?_, ?_⟩
        · intro k; refine Fin.cases (Or.inl rfl) (fun j => hσr j) k
        · rw [heq, hp1_pos, hpr_eq, Fin.sum_univ_succ]
          simp
      · refine ⟨Fin.cons (-1 : ℤ) σr, ?_, ?_⟩
        · intro k; refine Fin.cases (Or.inr rfl) (fun j => hσr j) k
        · rw [heq, hp1_neg, hpr_eq, Fin.sum_univ_succ]
          simp
    · have hl1 := hcomb.2.2.2.1
      have hl2 := hrest.2.2.2.1
      have hl0 := hm0_spec.2.2.1
      have : (d + 1) * s + 1 = s + d * s + 1 := by ring
      omega
    · have ht1 := hcomb.2.2.2.2.2
      have ht2 := hrest.2.2.2.2
      have ht0 := hm0_spec.2.2.2
      have hl0 := hm0_spec.2.2.1
      have hl2 := hrest.2.2.2.1
      have hquad : (d + 1) * (2 * d * s + 14) + (2 * s + 7) + (2 * (s + 1 + (d * s + 1)) + 2) ≤
          (d + 1 + 1) * (2 * (d + 1) * s + 14) := by
        nlinarith
      omega

/-- **Corollary 5.7** (`multidim-zeroes`, `main.tex:624-642`):
If `coords : Fin d → Polynomial ℝ` are coordinate polynomials of degree at most `s` on `[0, M]`
(`0 < M`), then the Manhattan norm `t ↦ ∑ k, |(coords k).eval t|` is piecewise polynomial based on
`signedCoordBasis coords`, has at most `d * s` switchpoints and at most `d * s + 1` pieces, and
its compressed pieces are computed by `manhattanNormPiecesAlg` in `≤ (d + 1) * (2 * d * s + 14)`
steps (`Θ(1)` sequential time for bounded `d` and `s`). -/
theorem corollary_multidim_zeroes {M : ℝ} (hM : 0 < M) {d s : ℕ}
    (coords : Fin d → Polynomial ℝ) (hdeg : ∀ k, (coords k).natDegree ≤ s) :
    let F := manhattanNorm coords
    let ℬ := polyOn M '' signedCoordBasis coords
    IsPiecewiseBasedOn M F ℬ ∧
    (switchpoints M F ℬ).Finite ∧
    (switchpoints M F ℬ).ncard ≤ d * s ∧
    (pieces M F ℬ).Finite ∧
    (pieces M F ℬ).ncard ≤ d * s + 1 ∧
    ∃ roots : Fin d → List ℝ,
      (∀ k, (roots k).length ≤ s) ∧
      pieces M F ℬ =
        (fun pp => pp.toPiece M) '' {pp | pp ∈ (manhattanNormPiecesAlg M coords roots).ret} ∧
      (manhattanNormPiecesAlg M coords roots).time ≤ (d + 1) * (2 * d * s + 14) := by
  classical
  let roots : Fin d → List ℝ := fun k =>
    if coords k = 0 then []
    else ((coords k).roots.toFinset.filter (fun x => x ∈ Icc (0 : ℝ) M)).sort (· ≤ ·)
  have hsorted : ∀ k, (roots k).Pairwise (· < ·) := by
    intro k
    dsimp only [roots]
    split_ifs with hz
    · exact List.Pairwise.nil
    · set S := (coords k).roots.toFinset.filter (fun x => x ∈ Icc (0 : ℝ) M)
      have hnodup : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup ..
      have hle := Finset.pairwise_sort S (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) (fun heq => by
          have := (List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
          simp at this; omega)
  have hmem : ∀ k, ∀ r ∈ roots k, r ∈ Icc (0 : ℝ) M := by
    intro k r hr
    dsimp only [roots] at hr
    split_ifs at hr with hz
    · simp at hr
    · exact (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).2
  have hcomp : ∀ k, coords k ≠ 0 → ∀ x ∈ Ioo (0 : ℝ) M, (coords k).eval x = 0 → x ∈ roots k := by
    intro k hne x hx hxz
    dsimp only [roots]
    simp only [hne, ↓reduceIte, Finset.mem_sort]
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hne).mpr hxz), hx.1.le, hx.2.le⟩
  have hlen : ∀ k, (roots k).length ≤ s := by
    intro k
    dsimp only [roots]
    split_ifs with hz
    · simp
    · calc (((coords k).roots.toFinset.filter (fun x => x ∈ Icc (0 : ℝ) M)).sort (· ≤ ·)).length
          = ((coords k).roots.toFinset.filter (fun x => x ∈ Icc (0 : ℝ) M)).card :=
            Finset.length_sort _
        _ ≤ (coords k).roots.toFinset.card := Finset.card_filter_le _ _
        _ ≤ (coords k).roots.card := Multiset.toFinset_card_le _
        _ ≤ (coords k).natDegree := Polynomial.card_roots' _
        _ ≤ s := hdeg k
  have hspec := manhattanNormPiecesAlg_spec hM coords roots hdeg hsorted hmem hcomp hlen
  have hres := pieces_and_switchpoints_of_compressed hspec.1 hspec.2.1 hspec.2.2.1
  have hLlen := hspec.2.2.2.1
  exact ⟨hres.1, hres.2.2.2.2.1, by rw [hres.2.2.2.2.2]; omega, hres.2.2.1,
    by rw [hres.2.2.2.1]; exact hLlen, roots, hlen, hres.2.1, hspec.2.2.2.2⟩

/-- Pairwise Manhattan distance function
`D_{i,j}(t) = dist (evalManhattan Q i t) (evalManhattan Q j t)` for a `MovingPointSystem`. -/
noncomputable def manhattanDist {d n : ℕ} (Q : MovingPointSystem d n)
    (i j : Fin n) (t : Icc (0 : ℝ) Q.M) : ℝ :=
  dist (evalManhattan Q i t) (evalManhattan Q j t)

theorem manhattanDist_eq_manhattanNorm {d n : ℕ} (Q : MovingPointSystem d n)
    (i j : Fin n) :
    manhattanDist Q i j = manhattanNorm (fun k => Q.traj i k - Q.traj j k) := by
  funext t
  rw [manhattanDist, dist_evalManhattan_eq_sum, manhattanNorm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_sub]

/-- **Corollary 5.8** (`piecesOfDistFunct`, `main.tex:644-663`) and **Remark 5.12**
(`distSwitches`, `main.tex:776-792`):
For any moving point system `Q` in `ℝ^d` of degree bound `s` and any pair `i, j`, the Manhattan
distance `D_{i,j}(t)` is piecewise polynomial based on signed coordinate differences
`{∑ k, ± (p_k ∘ f_i - p_k ∘ f_j)}`, has at most `d * s` switchpoints and at most `d * s + 1`
pieces, and its compressed pieces can be computed in `≤ (d + 1) * (2 * d * s + 14)` steps
(`Θ(1)` for bounded `d, s`). -/
theorem corollary_piecesOfDistFunct {d n : ℕ} (Q : MovingPointSystem d n) (i j : Fin n) :
    let coords : Fin d → Polynomial ℝ := fun k => Q.traj i k - Q.traj j k
    let ℬ := polyOn Q.M '' signedCoordBasis coords
    IsPiecewiseBasedOn Q.M (manhattanDist Q i j) ℬ ∧
    (switchpoints Q.M (manhattanDist Q i j) ℬ).Finite ∧
    (switchpoints Q.M (manhattanDist Q i j) ℬ).ncard ≤ d * Q.degBound ∧
    (pieces Q.M (manhattanDist Q i j) ℬ).Finite ∧
    (pieces Q.M (manhattanDist Q i j) ℬ).ncard ≤ d * Q.degBound + 1 ∧
    ∃ roots : Fin d → List ℝ,
      (∀ k, (roots k).length ≤ Q.degBound) ∧
      pieces Q.M (manhattanDist Q i j) ℬ =
        (fun pp => pp.toPiece Q.M) '' {pp | pp ∈ (manhattanNormPiecesAlg Q.M coords roots).ret} ∧
      (manhattanNormPiecesAlg Q.M coords roots).time ≤ (d + 1) * (2 * d * Q.degBound + 14) := by
  rw [manhattanDist_eq_manhattanNorm]
  refine corollary_multidim_zeroes Q.hM (fun k => Q.traj i k - Q.traj j k) fun k => ?_
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (Q.deg_le i k) (Q.deg_le j k))

/-! ### Section 5.2: Approximate Collinearity, Continuity Trichotomy, and `3ds` Bound -/

/-- Triangle-inequality excess `dist x y + dist x z - dist y z` measuring how close `x` is to
lying on a geodesic between `y` and `z` (equations `approxCollinIneq`–`approxCollinEq`). -/
noncomputable def collinExcess {X : Type*} [MetricSpace X] (x y z : X) : ℝ :=
  dist x y + dist x z - dist y z

/-- Nonnegativity of `collinExcess` by the triangle inequality (`main.tex:795-798`). -/
theorem collinExcess_nonneg {X : Type*} [MetricSpace X] (x y z : X) :
    0 ≤ collinExcess x y z := by
  unfold collinExcess
  have h := dist_triangle_left y z x
  linarith

theorem abs_collinExcess {X : Type*} [MetricSpace X] (x y z : X) :
    |collinExcess x y z| = collinExcess x y z :=
  abs_of_nonneg (collinExcess_nonneg x y z)

/-- Equation (`approxCollinIneq`, `main.tex:801-804`): `x` (`q₁`) is `ε`-approximately collinear
with, and between, `y` (`q_i`) and `z` (`q_j`). -/
def IsApproxCollinearCentered {X : Type*} [MetricSpace X] (ε : ℝ) (x y z : X) : Prop :=
  collinExcess x y z ≤ ε

/-- Minimum collinearity excess across all three choices of middle point in `{x, y, z}`
(Remark 5.14, `whatsCentered`). -/
noncomputable def minCollinExcess {X : Type*} [MetricSpace X] (x y z : X) : ℝ :=
  min (collinExcess x y z) (min (collinExcess y x z) (collinExcess z x y))

/-- Unordered `ε`-approximate collinearity of `{x, y, z}`: at least one of the three points is
within triangle excess `ε` of lying between the other two (`main.tex:674`, Remark 5.14). -/
def IsApproxCollinear {X : Type*} [MetricSpace X] (ε : ℝ) (x y z : X) : Prop :=
  collinExcess x y z ≤ ε ∨ collinExcess y x z ≤ ε ∨ collinExcess z x y ≤ ε

theorem isApproxCollinear_iff {X : Type*} [MetricSpace X] (ε : ℝ) (x y z : X) :
    IsApproxCollinear ε x y z ↔ minCollinExcess x y z ≤ ε := by
  simp only [IsApproxCollinear, minCollinExcess, min_le_iff]

theorem continuous_collinExcess {X : Type*} [MetricSpace X] {α : Type*} [TopologicalSpace α]
    {fx fy fz : α → X} (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun t => collinExcess (fx t) (fy t) (fz t)) :=
  ((hx.dist hy).add (hx.dist hz)).sub (hy.dist hz)

theorem continuous_minCollinExcess {X : Type*} [MetricSpace X] {α : Type*} [TopologicalSpace α]
    {fx fy fz : α → X} (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun t => minCollinExcess (fx t) (fy t) (fz t)) :=
  (continuous_collinExcess hx hy hz).min
    ((continuous_collinExcess hy hx hz).min (continuous_collinExcess hz hx hy))

/-- **Section 5.2 Continuity Trichotomy** (`main.tex:806-833`, centered at `fx`):
for continuous trajectories `fx, fy, fz : [0, M] → X` and tolerance `ε`, either:
1. `IsApproxCollinearCentered ε (fx 0) (fy 0) (fz 0)` (equation `useForTime0`), or
2. the earliest time `t* ∈ (0, M]` satisfies `collinExcess (fx t*) (fy t*) (fz t*) = ε`
   (equation `approxCollinEq`) and is the smallest such root on `[0, M]`, or
3. no time in `[0, M]` satisfies approximate collinearity (`firstLeTime = ⊤`). -/
theorem approxCollinear_trichotomy {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {fx fy fz : Icc (0 : ℝ) M → X}
    (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) (ε : ℝ) :
    let φ : Icc (0 : ℝ) M → ℝ := fun t => collinExcess (fx t) (fy t) (fz t)
    (IsApproxCollinearCentered ε (fx ⟨0, le_rfl, hM.le⟩) (fy ⟨0, le_rfl, hM.le⟩)
        (fz ⟨0, le_rfl, hM.le⟩) ∧
      firstLeTime hM φ ε = ((0 : ℝ) : WithTop ℝ)) ∨
    (∃ tstar : Icc (0 : ℝ) M,
      firstLeTime hM φ ε = (tstar.1 : WithTop ℝ) ∧
      0 < tstar.1 ∧
      collinExcess (fx tstar) (fy tstar) (fz tstar) = ε ∧
      ∀ t : Icc (0 : ℝ) M, collinExcess (fx t) (fy t) (fz t) = ε → tstar.1 ≤ t.1) ∨
    ((∀ t : Icc (0 : ℝ) M, ¬ IsApproxCollinearCentered ε (fx t) (fy t) (fz t)) ∧
      firstLeTime hM φ ε = ⊤) := by
  dsimp only
  have hcont := continuous_collinExcess hx hy hz
  by_cases h0 : collinExcess (fx ⟨0, le_rfl, hM.le⟩) (fy ⟨0, le_rfl, hM.le⟩)
      (fz ⟨0, le_rfl, hM.le⟩) ≤ ε
  · exact Or.inl ⟨h0, (firstLeTime_eq_zero_iff hM hcont).mpr h0⟩
  · by_cases hex : ∃ t : Icc (0 : ℝ) M, collinExcess (fx t) (fy t) (fz t) ≤ ε
    · exact Or.inr (Or.inl (firstLeTime_eq_boundary_of_gt_zero hM hcont (lt_of_not_ge h0) hex))
    · push Not at hex
      refine Or.inr (Or.inr ⟨fun t ht => not_lt_of_ge ht (hex t), ?_⟩)
      exact (firstLeTime_eq_top_iff hM _ _).mpr hex

/-- **Symmetric Section 5.2 Trichotomy** (all three middle-point orderings, `main.tex:670-675` and
Remark 5.14): if `{fx(0), fy(0), fz(0)}` is not `ε`-approximately collinear at `t = 0` and some
`t ∈ [0, M]` achieves `IsApproxCollinear`, then the earliest time `t* ∈ (0, M]` attains equality
`|a + b - c| = ε`, `|a + c - b| = ε`, or `|b + c - a| = ε` (the exact `candidates` set of
Algorithm 5.15). -/
theorem approxCollinear_any_trichotomy {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {fx fy fz : Icc (0 : ℝ) M → X}
    (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) (ε : ℝ) :
    let ψ : Icc (0 : ℝ) M → ℝ := fun t => minCollinExcess (fx t) (fy t) (fz t)
    (IsApproxCollinear ε (fx ⟨0, le_rfl, hM.le⟩) (fy ⟨0, le_rfl, hM.le⟩)
        (fz ⟨0, le_rfl, hM.le⟩) ∧
      firstLeTime hM ψ ε = ((0 : ℝ) : WithTop ℝ)) ∨
    (∃ tstar : Icc (0 : ℝ) M,
      firstLeTime hM ψ ε = (tstar.1 : WithTop ℝ) ∧
      0 < tstar.1 ∧
      (|collinExcess (fx tstar) (fy tstar) (fz tstar)| = ε ∨
       |collinExcess (fy tstar) (fx tstar) (fz tstar)| = ε ∨
       |collinExcess (fz tstar) (fx tstar) (fy tstar)| = ε) ∧
      ∀ t : Icc (0 : ℝ) M,
        (|collinExcess (fx t) (fy t) (fz t)| = ε ∨
         |collinExcess (fy t) (fx t) (fz t)| = ε ∨
         |collinExcess (fz t) (fx t) (fy t)| = ε) → tstar.1 ≤ t.1) ∨
    ((∀ t : Icc (0 : ℝ) M, ¬ IsApproxCollinear ε (fx t) (fy t) (fz t)) ∧
      firstLeTime hM ψ ε = ⊤) := by
  dsimp only
  have hcont := continuous_minCollinExcess hx hy hz
  by_cases h0 : minCollinExcess (fx ⟨0, le_rfl, hM.le⟩) (fy ⟨0, le_rfl, hM.le⟩)
      (fz ⟨0, le_rfl, hM.le⟩) ≤ ε
  · exact Or.inl ⟨(isApproxCollinear_iff ..).mpr h0, (firstLeTime_eq_zero_iff hM hcont).mpr h0⟩
  · by_cases hex : ∃ t : Icc (0 : ℝ) M, minCollinExcess (fx t) (fy t) (fz t) ≤ ε
    · obtain ⟨tstar, htstar, hpos, heq, hmin⟩ :=
        firstLeTime_eq_boundary_of_gt_zero hM hcont (lt_of_not_ge h0) hex
      obtain ⟨_, _, _, hle_all⟩ := firstLeTime_spec hM hcont hex
      refine Or.inr (Or.inl ⟨tstar, htstar, hpos, ?_, ?_⟩)
      · have hm : collinExcess (fx tstar) (fy tstar) (fz tstar) = ε ∨
            collinExcess (fy tstar) (fx tstar) (fz tstar) = ε ∨
            collinExcess (fz tstar) (fx tstar) (fy tstar) = ε := by
          unfold minCollinExcess at heq
          rcases min_choice (collinExcess (fx tstar) (fy tstar) (fz tstar))
              (min (collinExcess (fy tstar) (fx tstar) (fz tstar))
                (collinExcess (fz tstar) (fx tstar) (fy tstar))) with h1 | h1
          · exact Or.inl (h1.symm.trans heq)
          · rw [h1] at heq
            rcases min_choice (collinExcess (fy tstar) (fx tstar) (fz tstar))
                (collinExcess (fz tstar) (fx tstar) (fy tstar)) with h2 | h2
            · exact Or.inr (Or.inl (h2.symm.trans heq))
            · exact Or.inr (Or.inr (h2.symm.trans heq))
        simpa only [abs_collinExcess] using hm
      · intro t ht
        simp only [abs_collinExcess] at ht
        have hle : minCollinExcess (fx t) (fy t) (fz t) ≤ ε := by
          rw [← isApproxCollinear_iff]
          rcases ht with h | h | h
          · exact Or.inl h.le
          · exact Or.inr (Or.inl h.le)
          · exact Or.inr (Or.inr h.le)
        have hspec' := firstLeTime_spec hM hcont hex
        rcases hspec' with ⟨t2, ht2, _, hmin2⟩
        have ht_eq : tstar.1 = t2.1 := WithTop.coe_eq_coe.mp (htstar.symm.trans ht2)
        rw [ht_eq]
        exact hmin2 t hle
    · push Not at hex
      refine Or.inr (Or.inr ⟨fun t ht => ?_, (firstLeTime_eq_top_iff hM _ _).mpr hex⟩)
      exact not_lt_of_ge ((isApproxCollinear_iff ..).mp ht) (hex t)

/-- **Section 5.2 `3 * d * s` switchpoint bound** (`main.tex:822-831`):
For a `MovingPointSystem Q` in `ℝ^d` of degree bound `s` and any three indices `a, b, c`, the
Manhattan collinearity excess `t ↦ D_{a,b}(t) + D_{a,c}(t) - D_{b,c}(t)` is piecewise polynomial
with at most `3 * d * s` switchpoints and at most `3 * d * s + 1` pieces, computable via
`combine3Alg 1 1 (-1)` in `≤ 12 * d * s + 12` steps (`Θ(ds)`, reducing to `Θ(1)` for bounded
`d, s`). -/
theorem collinExcess_pieces_bound {d n : ℕ} (Q : MovingPointSystem d n) (a b c : Fin n) :
    let F : Icc (0 : ℝ) Q.M → ℝ :=
      fun t => collinExcess (evalManhattan Q a t) (evalManhattan Q b t) (evalManhattan Q c t)
    let ℱ₁ := signedCoordBasis (fun k => Q.traj a k - Q.traj b k)
    let ℱ₂ := signedCoordBasis (fun k => Q.traj a k - Q.traj c k)
    let ℱ₃ := signedCoordBasis (fun k => Q.traj b k - Q.traj c k)
    let ℬ : Set (Polynomial ℝ) :=
      {w | ∃ p ∈ ℱ₁, ∃ q ∈ ℱ₂, ∃ u ∈ ℱ₃,
        w = Polynomial.C (1 : ℝ) * p + Polynomial.C (1 : ℝ) * q + Polynomial.C (-1 : ℝ) * u}
    IsPiecewiseBasedOn Q.M F (polyOn Q.M '' ℬ) ∧
    (switchpoints Q.M F (polyOn Q.M '' ℬ)).Finite ∧
    (switchpoints Q.M F (polyOn Q.M '' ℬ)).ncard ≤ 3 * d * Q.degBound ∧
    (pieces Q.M F (polyOn Q.M '' ℬ)).Finite ∧
    (pieces Q.M F (polyOn Q.M '' ℬ)).ncard ≤ 3 * d * Q.degBound + 1 ∧
    ∃ L₁ L₂ L₃ : List PolyPiece,
      IsPolyPartition Q.M (manhattanDist Q a b) L₁ ∧
      IsPolyPartition Q.M (manhattanDist Q a c) L₂ ∧
      IsPolyPartition Q.M (manhattanDist Q b c) L₃ ∧
      pieces Q.M F (polyOn Q.M '' ℬ) =
        (fun pp => pp.toPiece Q.M) '' {pp | pp ∈ (combine3Alg 1 1 (-1) L₁ L₂ L₃).ret} ∧
      (combine3Alg 1 1 (-1) L₁ L₂ L₃).time ≤ 12 * d * Q.degBound + 12 := by
  dsimp only
  have h1 := corollary_piecesOfDistFunct Q a b
  have h2 := corollary_piecesOfDistFunct Q a c
  have h3 := corollary_piecesOfDistFunct Q b c
  have hc1 : Continuous (manhattanDist Q a b) :=
    (continuous_evalManhattan Q a).dist (continuous_evalManhattan Q b)
  have hc2 : Continuous (manhattanDist Q a c) :=
    (continuous_evalManhattan Q a).dist (continuous_evalManhattan Q c)
  have hc3 : Continuous (manhattanDist Q b c) :=
    (continuous_evalManhattan Q b).dist (continuous_evalManhattan Q c)
  have hcomb := corollary_combine3 Q.hM hc1 hc2 hc3 h1.1 h2.1 h3.1 h1.2.1 h2.2.1 h3.2.1 1 1 (-1)
  have hfeq : (fun t : Icc (0 : ℝ) Q.M =>
      (1 : ℝ) * manhattanDist Q a b t + (1 : ℝ) * manhattanDist Q a c t +
        (-1 : ℝ) * manhattanDist Q b c t) =
      (fun t => collinExcess (evalManhattan Q a t) (evalManhattan Q b t)
        (evalManhattan Q c t)) := by
    funext t
    simp only [collinExcess, manhattanDist]
    ring
  rw [hfeq] at hcomb
  rcases hcomb with ⟨hpb, hsw_fin, hsw_le, hp_fin, hp_le, L₁, L₂, L₃, hP₁, hP₂, hP₃, hpieces, htime⟩
  have h1n := h1.2.2.1
  have h2n := h2.2.2.1
  have h3n := h3.2.2.1
  have h3mul : 3 * d * Q.degBound = 3 * (d * Q.degBound) := by ring
  have h12mul : 12 * d * Q.degBound = 12 * (d * Q.degBound) := by ring
  refine ⟨hpb, hsw_fin, ?_, hp_fin, ?_, L₁, L₂, L₃, hP₁, hP₂, hP₃, hpieces, ?_⟩
  · omega
  · omega
  · omega

/-! ### Lemma 5.13 (`pieceExtrema`) -/

/-- **Lemma 5.13** (`pieceExtrema`, `main.tex:838-845`):
Let `f : ℝ → ℝ` be differentiable on `[a, b]` (`a ≤ b`). Then both the global minimum and the
global maximum of `f` on `[a, b]` occur at points in `{a, b} ∪ {t ∈ [a, b] | deriv f t = 0}`. -/
theorem lemma_pieceExtrema {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Icc a b)) :
    (∃ t_min ∈ ({a, b} ∪ {t ∈ Icc a b | deriv f t = 0}), IsMinOn f (Icc a b) t_min) ∧
    (∃ t_max ∈ ({a, b} ∪ {t ∈ Icc a b | deriv f t = 0}), IsMaxOn f (Icc a b) t_max) := by
  constructor
  · obtain ⟨x, hxIcc, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
    refine ⟨x, ?_, hmin⟩
    by_cases hend : x = a ∨ x = b
    · exact Or.inl hend
    · push Not at hend
      have hxoo : x ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hend.1), lt_of_le_of_ne hxIcc.2 hend.2⟩
      have hnhds : Icc a b ∈ nhds x :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxoo) Ioo_subset_Icc_self
      have hloc : IsLocalMin f x := hmin.isLocalMin hnhds
      exact Or.inr ⟨hxIcc, hloc.deriv_eq_zero⟩
  · obtain ⟨x, hxIcc, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.continuousOn
    refine ⟨x, ?_, hmax⟩
    by_cases hend : x = a ∨ x = b
    · exact Or.inl hend
    · push Not at hend
      have hxoo : x ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm hend.1), lt_of_le_of_ne hxIcc.2 hend.2⟩
      have hnhds : Icc a b ∈ nhds x :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxoo) Ioo_subset_Icc_self
      have hloc : IsLocalMax f x := hmax.isLocalMax hnhds
      exact Or.inr ⟨hxIcc, hloc.deriv_eq_zero⟩

/-! ### Remark 5.14 (`whatsCentered`) and Algorithm 5.15 (`3alignedAlg`) -/

/-- Literal `t = 0` test from Algorithm 5.15 (`main.tex:871-885`), which checks only equation
(`useForTime0`, `q₀` centered) plus zero pairwise distance `a(0) = 0 ∨ b(0) = 0 ∨ c(0) = 0`. -/
def literalThreeAlignedTime0Check {X : Type*} [MetricSpace X] (ε : ℝ) (x y z : X) : Prop :=
  IsApproxCollinearCentered ε x y z ∨ dist x y = 0 ∨ dist x z = 0 ∨ dist y z = 0

/-- **Counterexample to Algorithm 5.15's literal `t = 0` check** (`main.tex:871-892`):
For `d = 2, n = 3, M = 2, ε = 1/2` with trajectories `q₀(t) = (0, 0)`, `q₁(t) = (1, t)`, and
`q₂(t) = (2, 0)` in the Manhattan metric:
1. At `t = 0`, `q₁(0) = (1, 0)` lies exactly between `q₀(0) = (0, 0)` and `q₂(0) = (2, 0)`, so
   `IsApproxCollinear (1/2)` holds at `t = 0` and the true earliest time is `0`.
2. Yet `literalThreeAlignedTime0Check` fails at `t = 0` (`collinExcess q₀ q₁ q₂ = 2 > 1/2` and
   pairwise distances are `1, 2, 1 ≠ 0`).
3. Furthermore, for `t ∈ [0, 2]`, the smallest candidate root of `{|a+b-c|, |a+c-b|, |b+c-a|} = 1/2`
   occurs strictly later at `t = 1/4`, so the literal loop misses `t = 0` and returns `1/4`. -/
theorem threeAlignedAlg_literal_t0_counterexample :
    ∃ (Q : MovingPointSystem 2 3) (ε : ℝ),
      0 < ε ∧
      Q.M = 2 ∧
      IsApproxCollinear ε (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩) ∧
      ¬ literalThreeAlignedTime0Check ε (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩) ∧
      (∀ t : Icc (0 : ℝ) Q.M,
        (|collinExcess (evalManhattan Q 0 t) (evalManhattan Q 1 t) (evalManhattan Q 2 t)| = ε ∨
         |collinExcess (evalManhattan Q 1 t) (evalManhattan Q 0 t) (evalManhattan Q 2 t)| = ε ∨
         |collinExcess (evalManhattan Q 2 t) (evalManhattan Q 0 t) (evalManhattan Q 1 t)| = ε) →
        (1 / 4 : ℝ) ≤ t.1) ∧
      (∃ t : Icc (0 : ℝ) Q.M, t.1 = 1 / 4 ∧
        |collinExcess (evalManhattan Q 1 t) (evalManhattan Q 0 t) (evalManhattan Q 2 t)| = ε) := by
  let traj : Fin 3 → Fin 2 → Polynomial ℝ := fun i k =>
    match i, k with
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => Polynomial.C 1
    | ⟨1, _⟩, ⟨1, _⟩ => Polynomial.X
    | ⟨2, _⟩, ⟨0, _⟩ => Polynomial.C 2
    | ⟨2, _⟩, ⟨1, _⟩ => 0
  have hdeg : ∀ i k, (traj i k).natDegree ≤ 1 := by
    intro i k; fin_cases i <;> fin_cases k <;> simp [traj]
  let Q : MovingPointSystem 2 3 := ⟨2, by norm_num, 1, traj, hdeg⟩
  let ε : ℝ := 1 / 2
  have hd01 : ∀ t : Icc (0 : ℝ) Q.M,
      dist (evalManhattan Q 0 t) (evalManhattan Q 1 t) = 1 + t.1 := by
    intro t
    rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]
    simp only [Q, traj, Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_X, zero_sub,
      abs_neg]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), abs_of_nonneg t.2.1]
  have hd02 : ∀ t : Icc (0 : ℝ) Q.M,
      dist (evalManhattan Q 0 t) (evalManhattan Q 2 t) = 2 := by
    intro t
    rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]
    simp only [Q, traj, Polynomial.eval_zero, Polynomial.eval_C, sub_self, abs_zero, add_zero,
      zero_sub, abs_neg]
    norm_num
  have hd12 : ∀ t : Icc (0 : ℝ) Q.M,
      dist (evalManhattan Q 1 t) (evalManhattan Q 2 t) = 1 + t.1 := by
    intro t
    rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]
    simp only [Q, traj, Polynomial.eval_zero, Polynomial.eval_C, Polynomial.eval_X, sub_zero]
    rw [show (1 : ℝ) - 2 = -1 by norm_num, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
      abs_of_nonneg t.2.1]
  have hex0 : ∀ t : Icc (0 : ℝ) Q.M,
      collinExcess (evalManhattan Q 0 t) (evalManhattan Q 1 t) (evalManhattan Q 2 t) = 2 := by
    intro t; unfold collinExcess; rw [hd01, hd02, hd12]; ring
  have hex1 : ∀ t : Icc (0 : ℝ) Q.M,
      collinExcess (evalManhattan Q 1 t) (evalManhattan Q 0 t) (evalManhattan Q 2 t) = 2 * t.1 := by
    intro t; unfold collinExcess; rw [dist_comm (evalManhattan Q 1 t), hd01, hd12, hd02]; ring
  have hex2 : ∀ t : Icc (0 : ℝ) Q.M,
      collinExcess (evalManhattan Q 2 t) (evalManhattan Q 0 t) (evalManhattan Q 1 t) = 2 := by
    intro t
    unfold collinExcess
    rw [dist_comm (evalManhattan Q 2 t) (evalManhattan Q 0 t),
      dist_comm (evalManhattan Q 2 t) (evalManhattan Q 1 t), hd02, hd12, hd01]
    ring
  refine ⟨Q, ε, by norm_num [ε], rfl, ?_, ?_, ?_, ?_⟩
  · refine Or.inr (Or.inl ?_)
    rw [hex1 ⟨0, le_rfl, Q.hM.le⟩]
    norm_num [ε]
  · unfold literalThreeAlignedTime0Check IsApproxCollinearCentered
    rw [hex0, hd01, hd02, hd12]
    norm_num [ε]
  · intro t ht
    rw [abs_collinExcess, abs_collinExcess, abs_collinExcess, hex0, hex1, hex2] at ht
    dsimp only [ε] at ht
    rcases ht with h | h | h <;> linarith
  · refine ⟨⟨1 / 4, by norm_num, by norm_num [Q]⟩, rfl, ?_⟩
    rw [abs_collinExcess, hex1]
    norm_num [ε]

/-- Ordered list of all index pairs `(i, j)` in `Fin n × Fin n` with `0 < i.1 ∧ i.1 < j.1`
(corresponding to `1 < i < j ≤ n` in 1-based indexing). -/
def orderedOtherPairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => (i, j)).filter fun p => 0 < p.1.1 ∧ p.1.1 < p.2.1

/-- Finset of all index pairs `(i, j)` in `Fin n × Fin n` with `0 < i.1 ∧ i.1 < j.1`. -/
def otherPairsFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 0 < p.1.1 ∧ p.1.1 < p.2.1

theorem orderedOtherPairs_toFinset (n : ℕ) :
    (orderedOtherPairs n).toFinset = otherPairsFinset n := by
  ext ⟨i, j⟩
  simp [orderedOtherPairs, otherPairsFinset]

private theorem orderedOtherPairs_nodup (n : ℕ) : (orderedOtherPairs n).Nodup := by
  unfold orderedOtherPairs
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).imp fun {a b} hab => ?_
  intro p ha hb
  simp only [List.mem_map] at ha hb
  rcases ha with ⟨_, _, rfl⟩
  rcases hb with ⟨_, _, hEq⟩
  exact hab (Prod.mk.inj hEq).1.symm

theorem card_otherPairsFinset (n : ℕ) : (otherPairsFinset n).card = (n - 1).choose 2 := by
  -- Biject `otherPairsFinset n` with 2-element subsets of `Finset.Ico 1 n`.
  let e : (p : Fin n × Fin n) → p ∈ otherPairsFinset n → Finset ℕ :=
    fun p _ => {p.1.1, p.2.1}
  have hbij : (otherPairsFinset n).card = ((Finset.Ico 1 n).powersetCard 2).card := by
    refine Finset.card_bij e ?_ ?_ ?_
    · intro p hp
      simp only [otherPairsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (by omega)⟩
      intro x hx
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Ico]
      rcases hx with rfl | rfl
      · exact ⟨hp.1, p.1.2⟩
      · exact ⟨by omega, p.2.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only [e] at heq
      simp only [otherPairsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1.1 ∈ ({p₂.1.1, p₂.2.1} : Finset ℕ) := by rw [← heq]; simp
      have h2 : p₁.2.1 ∈ ({p₂.1.1, p₂.2.1} : Finset ℕ) := by rw [← heq]; simp
      have h3 : p₂.1.1 ∈ ({p₁.1.1, p₁.2.1} : Finset ℕ) := by rw [heq]; simp
      have h4 : p₂.2.1 ∈ ({p₁.1.1, p₁.2.1} : Finset ℕ) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
      ext <;> omega
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      rcases Finset.card_eq_two.mp hS.2 with ⟨a, b, hab, rfl⟩
      have ha : 1 ≤ a ∧ a < n := Finset.mem_Ico.mp (hS.1 (by simp))
      have hb : 1 ≤ b ∧ b < n := Finset.mem_Ico.mp (hS.1 (by simp))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(⟨a, ha.2⟩, ⟨b, hb.2⟩), ?_, rfl⟩
        simp only [otherPairsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hlt⟩
      · refine ⟨(⟨b, hb.2⟩, ⟨a, ha.2⟩), ?_, ?_⟩
        · simp only [otherPairsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hgt⟩
        · dsimp only [e]; exact Finset.pair_comm b a
  rw [hbij, Finset.card_powersetCard, Nat.card_Ico]

theorem orderedOtherPairs_length (n : ℕ) : (orderedOtherPairs n).length = (n - 1).choose 2 := by
  rw [← List.toFinset_card_of_nodup (orderedOtherPairs_nodup n), orderedOtherPairs_toFinset,
    card_otherPairsFinset]

/-- Earliest time in `[0, M]` when `q₀` and `p.1, p.2` are `ε`-approximately collinear (under any
middle-point ordering). -/
noncomputable def earliestApproxCollinearPair {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) (p : Fin n × Fin n) :
    WithTop ℝ :=
  firstLeTime hM (fun t => minCollinExcess (f ⟨0, hn⟩ t) (f p.1 t) (f p.2 t)) ε

/-- Earliest time in `[0, M]` when `q₀` is `ε`-approximately collinear with, and between, `p.1`
and `p.2` (Remark 5.14 `q₁`-centered variant). -/
noncomputable def earliestApproxCollinearCenteredPair {X : Type*} [MetricSpace X] {M : ℝ}
    (hM : 0 < M) {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n)
    (p : Fin n × Fin n) : WithTop ℝ :=
  firstLeTime hM (fun t => collinExcess (f ⟨0, hn⟩ t) (f p.1 t) (f p.2 t)) ε

/-- Earliest `ε`-approximate collinearity time among all triples `(q₀, q_i, q_j)` with
`0 < i < j < n` (all three middle-point orderings). -/
noncomputable def threeAlignedMinTime {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) : WithTop ℝ :=
  (otherPairsFinset n).inf (earliestApproxCollinearPair hM f ε hn)

/-- Earliest `q₀`-centered `ε`-approximate collinearity time among all triples `(q₀, q_i, q_j)`
with `0 < i < j < n` (Remark 5.14). -/
noncomputable def threeAlignedCenteredMinTime {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) : WithTop ℝ :=
  (otherPairsFinset n).inf (earliestApproxCollinearCenteredPair hM f ε hn)

/-- **Repaired Algorithm 5.15** (`3alignedAlg`, `main.tex:866-915`) in `TimeM ℕ`:
scans all `(n - 1).choose 2` pairs `(i, j)` (`0 < i < j < n`), evaluating all three middle-point
orderings both at `t = 0` and on `(0, M]`, returning `(minTime, earliestPairs)` in
`(n - 1).choose 2 + 1` steps. -/
noncomputable def threeAlignedAlg {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) :
    TimeM ℕ (WithTop ℝ × Finset (Fin n × Fin n)) :=
  earliestScanM (earliestApproxCollinearPair hM f ε hn) (orderedOtherPairs n)

/-- **Remark 5.14 `q₀`-centered variant of Algorithm 5.15** (`whatsCentered`, `main.tex:859-863`)
in `TimeM ℕ`. -/
noncomputable def threeAlignedCenteredAlg {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) :
    TimeM ℕ (WithTop ℝ × Finset (Fin n × Fin n)) :=
  earliestScanM (earliestApproxCollinearCenteredPair hM f ε hn) (orderedOtherPairs n)

/-- Correctness and exact step count of repaired Algorithm 5.15 (`threeAlignedAlg`). -/
theorem threeAlignedAlg_correct {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) :
    (threeAlignedAlg hM f ε hn).ret.1 = threeAlignedMinTime hM f ε hn ∧
    (threeAlignedAlg hM f ε hn).time = (n - 1).choose 2 + 1 := by
  have h := earliestScanM_spec (earliestApproxCollinearPair hM f ε hn) (orderedOtherPairs n)
  rw [orderedOtherPairs_toFinset, orderedOtherPairs_length] at h
  exact ⟨h.1, h.2.2⟩

/-- Correctness and exact step count of Remark 5.14's `q₀`-centered algorithm. -/
theorem threeAlignedCenteredAlg_correct {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    {n : ℕ} (f : Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) (hn : 0 < n) :
    (threeAlignedCenteredAlg hM f ε hn).ret.1 = threeAlignedCenteredMinTime hM f ε hn ∧
    (threeAlignedCenteredAlg hM f ε hn).time = (n - 1).choose 2 + 1 := by
  have h := earliestScanM_spec (earliestApproxCollinearCenteredPair hM f ε hn) (orderedOtherPairs n)
  rw [orderedOtherPairs_toFinset, orderedOtherPairs_length] at h
  exact ⟨h.1, h.2.2⟩

private theorem choose_two_add_one_isTheta_sq :
    (fun n : ℕ => (((n - 1).choose 2 + 1 : ℕ) : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩⟩
    have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have hpred : n - 1 - 1 = n - 2 := by omega
      rw [hpred]
    have hle : (n - 1).choose 2 + 1 ≤ n * n := by
      have h1 : (n - 1) * (n - 2) ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 ≤ n * n := by nlinarith
      omega
    have hreal : (((n - 1).choose 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (((n - 1).choose 2 + 1 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [sq] using this
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact hreal
  · rw [Asymptotics.isBigO_iff]
    refine ⟨8, Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
    have hch : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd]
      have hpred : n - 1 - 1 = n - 2 := by omega
      rw [hpred]
    have hge : n * n ≤ 8 * ((n - 1).choose 2 + 1) := by
      have : n * n ≤ 4 * ((n - 1) * (n - 2)) := by
        have h1 : n ≤ 2 * (n - 1) := by omega
        have h2 : n ≤ 2 * (n - 2) := by omega
        calc n * n ≤ (2 * (n - 1)) * (2 * (n - 2)) := Nat.mul_le_mul h1 h2
          _ = 4 * ((n - 1) * (n - 2)) := by ring
      omega
    have hreal : (n : ℝ) ^ 2 ≤ 8 * (((n - 1).choose 2 + 1 : ℕ) : ℝ) := by
      have : ((n * n : ℕ) : ℝ) ≤ ((8 * ((n - 1).choose 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hge
      simpa [sq] using this
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hreal

private theorem isTheta_of_eventuallyEq_nat {f g h : ℕ → ℝ}
    (heq : f =ᶠ[atTop] g) (hgh : g =Θ[atTop] h) : f =Θ[atTop] h := by
  have hfg : f =Θ[atTop] g := by
    constructor
    · rw [Asymptotics.isBigO_iff]
      exact ⟨1, heq.mono fun n hn => by rw [hn, one_mul]⟩
    · rw [Asymptotics.isBigO_iff]
      exact ⟨1, heq.mono fun n hn => by rw [hn, one_mul]⟩
  exact hfg.trans hgh

/-- **Algorithm 5.15 asymptotic worst-case runtime** (`main.tex:911-912`):
`threeAlignedAlg` runs in `Θ(n²)` sequential time. -/
theorem threeAlignedAlg_time_isTheta {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    (f : ∀ n, Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) :
    (fun n : ℕ => if h : 0 < n then ((threeAlignedAlg hM (f n) ε h).time : ℝ) else 0)
      =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine isTheta_of_eventuallyEq_nat ?_ choose_two_add_one_isTheta_sq
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  simp only [hn0, ↓reduceDIte]
  rw [(threeAlignedAlg_correct hM (f n) ε hn0).2]

/-- Asymptotic `Θ(n²)` runtime for Remark 5.14's `q₀`-centered algorithm. -/
theorem threeAlignedCenteredAlg_time_isTheta {X : Type*} [MetricSpace X] {M : ℝ} (hM : 0 < M)
    (f : ∀ n, Fin n → Icc (0 : ℝ) M → X) (ε : ℝ) :
    (fun n : ℕ => if h : 0 < n then ((threeAlignedCenteredAlg hM (f n) ε h).time : ℝ) else 0)
      =Θ[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
  refine isTheta_of_eventuallyEq_nat ?_ choose_two_add_one_isTheta_sq
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  simp only [hn0, ↓reduceDIte]
  rw [(threeAlignedCenteredAlg_correct hM (f n) ε hn0).2]

/-! ### Pair-Oracle Query Complexity (`Cslib.FreeM` / `Cslib.Query.LowerBound`) & `d = 1` Scope -/

/-- Pair-oracle query signature modeling Algorithm 5.15's optimality argument (`main.tex:912-914`):
querying a pair `(i, j)` returns the earliest `ε`-collinearity time of triple `(q₀, q_i, q_j)`. -/
inductive PairTripleQuery : Type → Type
  | checkPair (i j : ℕ) : PairTripleQuery (WithTop ℝ)

/-- Finite set of index pairs queried by a `FreeM PairTripleQuery` program under `oracle`. -/
def queriedPairs {α : Type} (oracle : {ι : Type} → PairTripleQuery ι → ι) :
    FreeM PairTripleQuery α → Finset (ℕ × ℕ)
  | .pure _ => ∅
  | .liftBind (.checkPair i j) cont =>
      insert (i, j) (queriedPairs oracle (cont (oracle (.checkPair i j))))

theorem card_queriedPairs_le_countQueries {α : Type}
    (oracle : {ι : Type} → PairTripleQuery ι → ι) :
    ∀ p : FreeM PairTripleQuery α,
      (queriedPairs oracle p).card ≤ p.countQueries oracle
  | .pure _ => by simp [queriedPairs, FreeM.countQueries_pure]
  | .liftBind (.checkPair i j) cont => by
      have ih := card_queriedPairs_le_countQueries oracle (cont (oracle (.checkPair i j)))
      have hcnt : (FreeM.liftBind (PairTripleQuery.checkPair i j) cont).countQueries oracle =
          1 + (cont (oracle (.checkPair i j))).countQueries oracle := by
        change (FreeM.lift (PairTripleQuery.checkPair i j) >>= cont).countQueries oracle = _
        exact FreeM.countQueries_liftBind oracle (.checkPair i j) cont
      rw [hcnt]
      dsimp only [queriedPairs]
      exact (Finset.card_insert_le _ _).trans (by omega)

theorem eval_eq_of_agree_on_queriedPairs {α : Type}
    (o₁ o₂ : {ι : Type} → PairTripleQuery ι → ι) :
    ∀ p : FreeM PairTripleQuery α,
      (∀ pair ∈ queriedPairs o₁ p, o₁ (.checkPair pair.1 pair.2) = o₂ (.checkPair pair.1 pair.2)) →
      p.eval o₁ = p.eval o₂
  | .pure _, _ => by simp [FreeM.eval_pure]
  | .liftBind (.checkPair i j) cont, hagree => by
      have hij : o₁ (.checkPair i j) = o₂ (.checkPair i j) :=
        hagree (i, j) (Finset.mem_insert_self (i, j) _)
      have hrest : ∀ pair ∈ queriedPairs o₁ (cont (o₁ (.checkPair i j))),
          o₁ (.checkPair pair.1 pair.2) = o₂ (.checkPair pair.1 pair.2) :=
        fun pair hp => hagree pair (Finset.mem_insert_of_mem hp)
      have hev1 : (FreeM.liftBind (PairTripleQuery.checkPair i j) cont).eval o₁ =
          (cont (o₁ (.checkPair i j))).eval o₁ := by
        change (FreeM.lift (PairTripleQuery.checkPair i j) >>= cont).eval o₁ = _
        exact FreeM.eval_liftBind o₁ (.checkPair i j) cont
      have hev2 : (FreeM.liftBind (PairTripleQuery.checkPair i j) cont).eval o₂ =
          (cont (o₂ (.checkPair i j))).eval o₂ := by
        change (FreeM.lift (PairTripleQuery.checkPair i j) >>= cont).eval o₂ = _
        exact FreeM.eval_liftBind o₂ (.checkPair i j) cont
      rw [hev1, hev2, ← hij]
      exact eval_eq_of_agree_on_queriedPairs o₁ o₂ (cont (o₁ (.checkPair i j))) hrest

private def threeAlignedQueryLoop (L : List (ℕ × ℕ)) (acc : WithTop ℝ) :
    FreeM PairTripleQuery (WithTop ℝ) :=
  L.foldlM (fun a p => do
    let tp ← FreeM.lift (PairTripleQuery.checkPair p.1 p.2)
    pure (min a tp)) acc

/-- `FreeM PairTripleQuery` program scanning all `(n - 1).choose 2` pairs `(i, j)`
(`1 ≤ i < j < n`). -/
def threeAlignedQueryProg (n : ℕ) : FreeM PairTripleQuery (WithTop ℝ) :=
  threeAlignedQueryLoop ((orderedOtherPairs n).map fun p => (p.1.1, p.2.1)) ⊤

private theorem eval_and_countQueries_threeAlignedLoop
    (oracle : {ι : Type} → PairTripleQuery ι → ι) :
    ∀ (L : List (ℕ × ℕ)) (acc : WithTop ℝ),
      (threeAlignedQueryLoop L acc).eval oracle =
        acc ⊓ L.toFinset.inf (fun p => oracle (.checkPair p.1 p.2)) ∧
      (threeAlignedQueryLoop L acc).countQueries oracle = L.length := by
  intro L
  induction L with
  | nil => intro acc; simp [threeAlignedQueryLoop, FreeM.eval_pure, FreeM.countQueries_pure]
  | cons p rest ih =>
    intro acc
    have hrest := ih (min acc (oracle (.checkPair p.1 p.2)))
    refine ⟨?_, ?_⟩
    · simp only [threeAlignedQueryLoop, List.foldlM_cons, FreeM.eval_bind, FreeM.eval_lift,
        FreeM.eval_pure, List.toFinset_cons, Finset.inf_insert]
      have he := hrest.1
      simp only [threeAlignedQueryLoop] at he
      rw [he]
      exact inf_assoc acc _ _
    · simp only [threeAlignedQueryLoop, List.foldlM_cons, List.length_cons,
        FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure,
        FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure]
      have hc := hrest.2
      simp only [threeAlignedQueryLoop] at hc
      rw [hc]
      omega

/-- Exact specification of `threeAlignedQueryProg` against any pair oracle. -/
theorem threeAlignedQueryProg_correct (n : ℕ) (oracle : {ι : Type} → PairTripleQuery ι → ι) :
    (threeAlignedQueryProg n).eval oracle =
      (otherPairsFinset n).inf (fun p => oracle (.checkPair p.1.1 p.2.1)) := by
  unfold threeAlignedQueryProg
  rw [(eval_and_countQueries_threeAlignedLoop oracle _ ⊤).1, top_inf_eq]
  apply le_antisymm
  · refine Finset.le_inf fun p hp => ?_
    have hmem : (p.1.1, p.2.1) ∈ ((orderedOtherPairs n).map fun q => (q.1.1, q.2.1)).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, List.mem_toFinset.mp (by rw [orderedOtherPairs_toFinset]; exact hp), rfl⟩
    exact Finset.inf_le hmem
  · refine Finset.le_inf fun q hq => ?_
    rw [List.mem_toFinset, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hpmem : p ∈ otherPairsFinset n := by
      rw [← orderedOtherPairs_toFinset]; exact List.mem_toFinset.mpr hp
    exact Finset.inf_le (f := fun r : Fin n × Fin n => oracle (.checkPair r.1.1 r.2.1)) hpmem

/-- Query upper bound for `threeAlignedQueryProg`: `(n - 1).choose 2` pair queries. -/
theorem threeAlignedQueryProg_upperBound :
    Cslib.Query.UpperBound threeAlignedQueryProg id (fun n => (n - 1).choose 2) := by
  refine Cslib.Query.UpperBound.of_pointwise ?_ fun oracle n => ?_
  · intro a b hab
    exact Nat.choose_le_choose 2 (Nat.sub_le_sub_right hab 1)
  · unfold threeAlignedQueryProg
    rw [(eval_and_countQueries_threeAlignedLoop oracle _ ⊤).2, List.length_map,
      orderedOtherPairs_length]
    exact le_rfl

/-- **Algorithm 5.15 pair-oracle optimality** (`main.tex:912-914`):
any `FreeM PairTripleQuery` algorithm that correctly computes the minimum over all pairs
`1 ≤ i < j < n` must make at least `(n - 1).choose 2` pair queries in the worst case
(`Cslib.Query.LowerBound`). -/
theorem threeAligned_pair_query_lowerBound
    (prog : ℕ → FreeM PairTripleQuery (WithTop ℝ))
    (hcorrect : ∀ (n : ℕ) (oracle : {ι : Type} → PairTripleQuery ι → ι),
      (prog n).eval oracle =
        (otherPairsFinset n).inf (fun p => oracle (.checkPair p.1.1 p.2.1))) :
    Cslib.Query.LowerBound prog id (fun n => (n - 1).choose 2) := by
  intro n
  let oTop : {ι : Type} → PairTripleQuery ι → ι := fun {_} q =>
    match q with
    | .checkPair _ _ => ⊤
  refine ⟨n, le_rfl, oTop, ?_⟩
  let natPairs : Finset (ℕ × ℕ) := (otherPairsFinset n).image fun p => (p.1.1, p.2.1)
  have hsub : natPairs ⊆ queriedPairs oTop (prog n) := by
    intro pair hpair
    rw [Finset.mem_image] at hpair
    rcases hpair with ⟨p, hp, rfl⟩
    by_contra hnot
    let oHit : {ι : Type} → PairTripleQuery ι → ι := fun {_} q =>
      match q with
      | .checkPair a b => if (a, b) = (p.1.1, p.2.1) then ((0 : ℝ) : WithTop ℝ) else ⊤
    have hagree : ∀ q ∈ queriedPairs oTop (prog n),
        oTop (.checkPair q.1 q.2) = oHit (.checkPair q.1 q.2) := by
      rintro ⟨a, b⟩ hq
      have hne : (a, b) ≠ (p.1.1, p.2.1) := fun heq => hnot (heq ▸ hq)
      simp only [oTop, oHit, hne, ↓reduceIte]
    have hev := eval_eq_of_agree_on_queriedPairs oTop oHit (prog n) hagree
    have htop : (prog n).eval oTop = ⊤ := by
      rw [hcorrect n oTop, Finset.inf_eq_top_iff]
      intro q _; rfl
    have hle : (prog n).eval oHit ≤ ((0 : ℝ) : WithTop ℝ) := by
      rw [hcorrect n oHit]
      refine (Finset.inf_le hp).trans ?_
      simp [oHit]
    rw [← hev, htop] at hle
    exact not_lt_of_ge hle (WithTop.coe_lt_top (0 : ℝ))
  have hcard : natPairs.card = (otherPairsFinset n).card := by
    refine Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => ?_
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  calc (n - 1).choose 2
      = (otherPairsFinset n).card := (card_otherPairsFinset n).symm
    _ = natPairs.card := hcard.symm
    _ ≤ (queriedPairs oTop (prog n)).card := Finset.card_le_card hsub
    _ ≤ (prog n).countQueries oTop := card_queriedPairs_le_countQueries oTop (prog n)

/-- **Dimension-1 scope remark**: in `ℝ¹` (`PiLp 1 (fun _ : Fin 1 => ℝ)`), EVERY triple of points
has zero minimum collinearity excess (`minCollinExcess x y z = 0`), so for `ε ≥ 0` and `n ≥ 3`
the earliest `ε`-approximate collinearity time is always `0` (computable in `O(1)` time without
inspecting all `Θ(n²)` pairs). This clarifies that Algorithm 5.15's `Ω(n²)` optimality holds in
the pair-oracle model (`threeAligned_pair_query_lowerBound`), not unconditionally across all
dimensions. -/
theorem threeAligned_dim1_always_collinear
    (x y z : PiLp 1 (fun _ : Fin 1 => ℝ)) {ε : ℝ} (hε : 0 ≤ ε) :
    minCollinExcess x y z = 0 ∧ IsApproxCollinear ε x y z := by
  have hdist : ∀ u v : PiLp 1 (fun _ : Fin 1 => ℝ), dist u v = |u 0 - v 0| := by
    intro u v
    rw [PiLp.dist_eq_of_L1, Fin.sum_univ_one, Real.dist_eq]
  have h0 : collinExcess x y z = 0 ∨ collinExcess y x z = 0 ∨ collinExcess z x y = 0 := by
    unfold collinExcess
    rw [hdist, hdist, hdist, hdist, hdist, hdist]
    rcases le_total (x 0) (y 0) with hxy | hyx
    · rcases le_total (y 0) (z 0) with hyz | hzy
      · -- `x 0 ≤ y 0 ≤ z 0`: `y` is middle
        refine Or.inr (Or.inl ?_)
        rw [abs_of_nonneg (by linarith : 0 ≤ y 0 - x 0),
          abs_of_nonpos (by linarith : y 0 - z 0 ≤ 0),
          abs_of_nonpos (by linarith : x 0 - z 0 ≤ 0)]
        ring
      · rcases le_total (x 0) (z 0) with hxz | hzx
        · -- `x 0 ≤ z 0 ≤ y 0`: `z` is middle
          refine Or.inr (Or.inr ?_)
          rw [abs_of_nonneg (by linarith : 0 ≤ z 0 - x 0),
            abs_of_nonpos (by linarith : z 0 - y 0 ≤ 0),
            abs_of_nonpos (by linarith : x 0 - y 0 ≤ 0)]
          ring
        · -- `z 0 ≤ x 0 ≤ y 0`: `x` is middle
          refine Or.inl ?_
          rw [abs_of_nonpos (by linarith : x 0 - y 0 ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ x 0 - z 0),
            abs_of_nonneg (by linarith : 0 ≤ y 0 - z 0)]
          ring
    · rcases le_total (x 0) (z 0) with hxz | hzx
      · -- `y 0 ≤ x 0 ≤ z 0`: `x` is middle
        refine Or.inl ?_
        rw [abs_of_nonneg (by linarith : 0 ≤ x 0 - y 0),
          abs_of_nonpos (by linarith : x 0 - z 0 ≤ 0),
          abs_of_nonpos (by linarith : y 0 - z 0 ≤ 0)]
        ring
      · rcases le_total (y 0) (z 0) with hyz | hzy
        · -- `y 0 ≤ z 0 ≤ x 0`: `z` is middle
          refine Or.inr (Or.inr ?_)
          rw [abs_of_nonpos (by linarith : z 0 - x 0 ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ z 0 - y 0),
            abs_of_nonneg (by linarith : 0 ≤ x 0 - y 0)]
          ring
        · -- `z 0 ≤ y 0 ≤ x 0`: `y` is middle
          refine Or.inr (Or.inl ?_)
          rw [abs_of_nonpos (by linarith : y 0 - x 0 ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ y 0 - z 0),
            abs_of_nonneg (by linarith : 0 ≤ x 0 - z 0)]
          ring
  have hge : 0 ≤ minCollinExcess x y z :=
    le_min (collinExcess_nonneg x y z)
      (le_min (collinExcess_nonneg y x z) (collinExcess_nonneg z x y))
  have hle : minCollinExcess x y z ≤ 0 := by
    rw [← isApproxCollinear_iff]
    rcases h0 with h | h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl h.le)
    · exact Or.inr (Or.inr h.le)
  have hmin0 : minCollinExcess x y z = 0 := le_antisymm hle hge
  exact ⟨hmin0, (isApproxCollinear_iff ..).mpr (hmin0 ▸ hε)⟩

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness -/

/-- **Unconditional non-degenerate joint non-vacuity witness**:
constructs an explicit `MovingPointSystem 2 4` on `[0, 3]` with degree-2 coordinate trajectories
(`q₀ = (0, 0)`, `q₁ = (3 - t, 1 - t)`, `q₂ = (-3 - t², 1)`, `q₃ = (0, 3 - t)`) that
simultaneously exhibits strictly interior (`0 < t* < ⊤`) earliest event times for the Too Close
(`g = 1`), Too Far (`r = 8`), and 3 Aligned (`ε = 1/2`) algorithms. -/
theorem joint_movingPointSystem_witness :
    ∃ (Q : MovingPointSystem 2 4) (g r : Fin 4 → ℝ) (ε : ℝ),
      Q.M = 3 ∧
      Q.degBound = 2 ∧
      0 < ε ∧
      (∀ i j : Fin 4, i ≠ j → Q.traj i ≠ Q.traj j) ∧
      ((0 : ℝ) : WithTop ℝ) < (tooCloseAlg Q.hM (evalManhattan Q) g (by omega)).ret.1 ∧
      (tooCloseAlg Q.hM (evalManhattan Q) g (by omega)).ret.1 < ⊤ ∧
      ((0 : ℝ) : WithTop ℝ) < (tooFarAlg Q.hM (evalManhattan Q) r (by omega)).ret.1 ∧
      (tooFarAlg Q.hM (evalManhattan Q) r (by omega)).ret.1 < ⊤ ∧
      ((0 : ℝ) : WithTop ℝ) < (threeAlignedAlg Q.hM (evalManhattan Q) ε (by omega)).ret.1 ∧
      (threeAlignedAlg Q.hM (evalManhattan Q) ε (by omega)).ret.1 < ⊤ := by
  let traj : Fin 4 → Fin 2 → Polynomial ℝ := fun i k =>
    match i, k with
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => Polynomial.C 3 - Polynomial.X
    | ⟨1, _⟩, ⟨1, _⟩ => Polynomial.C 1 - Polynomial.X
    | ⟨2, _⟩, ⟨0, _⟩ => Polynomial.C (-3) - Polynomial.X ^ 2
    | ⟨2, _⟩, ⟨1, _⟩ => Polynomial.C 1
    | ⟨3, _⟩, ⟨0, _⟩ => 0
    | ⟨3, _⟩, ⟨1, _⟩ => Polynomial.C 3 - Polynomial.X
  have hdeg : ∀ i k, (traj i k).natDegree ≤ 2 := by
    intro i k
    fin_cases i <;> fin_cases k <;> dsimp only [traj]
    · simp
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · simp
    · simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  let Q : MovingPointSystem 2 4 := ⟨3, by norm_num, 2, traj, hdeg⟩
  let g : Fin 4 → ℝ := fun _ => 1
  let r : Fin 4 → ℝ := fun _ => 8
  let ε : ℝ := 1 / 2
  have hdist0 : ∀ i j : Fin 4,
      dist (evalManhattan Q i ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q j ⟨0, le_rfl, Q.hM.le⟩) =
      |(Q.traj i 0).eval 0 - (Q.traj j 0).eval 0| +
      |(Q.traj i 1).eval 0 - (Q.traj j 1).eval 0| := by
    intro i j; rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]
  have hd01_0 : dist (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
      (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩) = 4 := by
    rw [hdist0]; simp [Q, traj]; norm_num
  have hd02_0 : dist (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
      (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩) = 4 := by
    rw [hdist0]; simp [Q, traj]; norm_num
  have hd03_0 : dist (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
      (evalManhattan Q 3 ⟨0, le_rfl, Q.hM.le⟩) = 3 := by
    rw [hdist0]; simp [Q, traj]
  have hd12_0 : dist (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩)
      (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩) = 6 := by
    rw [hdist0]; simp [Q, traj]; norm_num
  have hd13_0 : dist (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩)
      (evalManhattan Q 3 ⟨0, le_rfl, Q.hM.le⟩) = 5 := by
    rw [hdist0]; simp [Q, traj]; norm_num
  have hd23_0 : dist (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩)
      (evalManhattan Q 3 ⟨0, le_rfl, Q.hM.le⟩) = 5 := by
    rw [hdist0]; simp [Q, traj]; norm_num
  have hgt_zero_of_firstLe : ∀ {φ : Icc (0 : ℝ) Q.M → ℝ} {c : ℝ},
      Continuous φ → c < φ ⟨0, le_rfl, Q.hM.le⟩ → ((0 : ℝ) : WithTop ℝ) < firstLeTime Q.hM φ c := by
    intro φ c hcont h0
    by_cases hex : ∃ t : Icc (0 : ℝ) Q.M, φ t ≤ c
    · obtain ⟨tstar, htstar, hpos, _, _⟩ := firstLeTime_eq_boundary_of_gt_zero Q.hM hcont h0 hex
      rw [htstar]
      exact WithTop.coe_lt_coe.mpr hpos
    · push Not at hex
      rw [(firstLeTime_eq_top_iff Q.hM φ c).mpr hex]
      exact WithTop.coe_lt_top (0 : ℝ)
  have hlt_top_of_firstLe : ∀ {φ : Icc (0 : ℝ) Q.M → ℝ} {c : ℝ},
      Continuous φ → (∃ t : Icc (0 : ℝ) Q.M, φ t ≤ c) → firstLeTime Q.hM φ c < ⊤ := by
    intro φ c hcont hex
    obtain ⟨tstar, htstar, _, _⟩ := firstLeTime_spec Q.hM hcont hex
    rw [htstar]
    exact WithTop.coe_lt_top tstar.1
  have hdist_ne : ∀ i j : Fin 4, i ≠ j → Q.traj i ≠ Q.traj j := by
    intro i j hij heq
    have h0 := congrArg (fun f => (f 0).eval 0) heq
    have h1 := congrArg (fun f => (f 1).eval 0) heq
    fin_cases i <;> fin_cases j <;> simp [Q, traj] at hij h0 h1 <;> norm_num at h0
  have h0fin : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  refine ⟨Q, g, r, ε, rfl, rfl, by norm_num [ε], hdist_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Too Close > 0
    rw [(tooCloseAlg_correct Q.hM (evalManhattan Q) g (by omega)).1, tooCloseMinTime_eq_inf]
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top (0 : ℝ))]
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rw [earliestTooClosePair_eq, h0fin]
    refine hgt_zero_of_firstLe
      ((continuous_evalManhattan Q 0).dist (continuous_evalManhattan Q j)) ?_
    fin_cases j
    · exact absurd rfl hj0
    · change min (g 0) (g 1) < dist (evalManhattan Q 0 _) (evalManhattan Q 1 _)
      rw [hd01_0]; norm_num [g]
    · change min (g 0) (g 2) < dist (evalManhattan Q 0 _) (evalManhattan Q 2 _)
      rw [hd02_0]; norm_num [g]
    · change min (g 0) (g 3) < dist (evalManhattan Q 0 _) (evalManhattan Q 3 _)
      rw [hd03_0]; norm_num [g]
  · -- Too Close < ⊤ (at `t = 2`, `dist(q₀, q₃) = 1 ≤ 1`)
    rw [(tooCloseAlg_correct Q.hM (evalManhattan Q) g (by omega)).1, tooCloseMinTime_eq_inf]
    have h3mem : (3 : Fin 4) ∈ Finset.univ.erase (0 : Fin 4) := by decide
    refine lt_of_le_of_lt (Finset.inf_le h3mem) ?_
    rw [earliestTooClosePair_eq, h0fin]
    refine hlt_top_of_firstLe
      ((continuous_evalManhattan Q 0).dist (continuous_evalManhattan Q 3)) ?_
    refine ⟨⟨2, by norm_num, by norm_num [Q]⟩, ?_⟩
    rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]
    simp [Q, traj, g]
    norm_num
  · -- Too Far > 0
    rw [(tooFarAlg_correct Q.hM (evalManhattan Q) r (by omega)).1, tooFarMinTime_eq_inf]
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top (0 : ℝ))]
    intro j hj
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    rw [earliestTooFarPair_eq, h0fin]
    refine hgt_zero_of_firstLe
      ((continuous_evalManhattan Q 0).dist (continuous_evalManhattan Q j)).neg ?_
    fin_cases j
    · exact absurd rfl hj0
    · change -min (r 0) (r 1) < -dist (evalManhattan Q 0 _) (evalManhattan Q 1 _)
      rw [hd01_0]; norm_num [r]
    · change -min (r 0) (r 2) < -dist (evalManhattan Q 0 _) (evalManhattan Q 2 _)
      rw [hd02_0]; norm_num [r]
    · change -min (r 0) (r 3) < -dist (evalManhattan Q 0 _) (evalManhattan Q 3 _)
      rw [hd03_0]; norm_num [r]
  · -- Too Far < ⊤ (at `t = 3`, `dist(q₀, q₂) = 13 ≥ 8`)
    rw [(tooFarAlg_correct Q.hM (evalManhattan Q) r (by omega)).1, tooFarMinTime_eq_inf]
    have h2mem : (2 : Fin 4) ∈ Finset.univ.erase (0 : Fin 4) := by decide
    refine lt_of_le_of_lt (Finset.inf_le h2mem) ?_
    rw [earliestTooFarPair_eq, h0fin]
    refine hlt_top_of_firstLe
      ((continuous_evalManhattan Q 0).dist (continuous_evalManhattan Q 2)).neg ?_
    refine ⟨⟨3, by norm_num, by norm_num [Q]⟩, ?_⟩
    rw [neg_le_neg_iff, dist_evalManhattan_eq_sum, Fin.sum_univ_two]
    simp only [Q, traj, r, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zero_sub, abs_neg]
    norm_num
  · -- 3 Aligned > 0
    rw [(threeAlignedAlg_correct Q.hM (evalManhattan Q) ε (by omega)).1]
    unfold threeAlignedMinTime
    rw [Finset.lt_inf_iff (WithTop.coe_lt_top (0 : ℝ))]
    intro p hp
    simp only [otherPairsFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    unfold earliestApproxCollinearPair
    rw [h0fin]
    refine hgt_zero_of_firstLe (continuous_minCollinExcess (continuous_evalManhattan Q 0)
      (continuous_evalManhattan Q p.1) (continuous_evalManhattan Q p.2)) ?_
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp at hp
    · -- `(1, 2)`
      change ε < minCollinExcess (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩) (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩)
      unfold minCollinExcess collinExcess
      rw [dist_comm (evalManhattan Q 1 _) (evalManhattan Q 0 _),
        dist_comm (evalManhattan Q 2 _) (evalManhattan Q 0 _),
        dist_comm (evalManhattan Q 2 _) (evalManhattan Q 1 _),
        hd01_0, hd02_0, hd12_0]
      norm_num [ε]
    · -- `(1, 3)`
      change ε < minCollinExcess (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 1 ⟨0, le_rfl, Q.hM.le⟩) (evalManhattan Q 3 ⟨0, le_rfl, Q.hM.le⟩)
      unfold minCollinExcess collinExcess
      rw [dist_comm (evalManhattan Q 1 _) (evalManhattan Q 0 _),
        dist_comm (evalManhattan Q 3 _) (evalManhattan Q 0 _),
        dist_comm (evalManhattan Q 3 _) (evalManhattan Q 1 _),
        hd01_0, hd03_0, hd13_0]
      norm_num [ε]
    · -- `(2, 3)`
      change ε < minCollinExcess (evalManhattan Q 0 ⟨0, le_rfl, Q.hM.le⟩)
        (evalManhattan Q 2 ⟨0, le_rfl, Q.hM.le⟩) (evalManhattan Q 3 ⟨0, le_rfl, Q.hM.le⟩)
      unfold minCollinExcess collinExcess
      rw [dist_comm (evalManhattan Q 2 _) (evalManhattan Q 0 _),
        dist_comm (evalManhattan Q 3 _) (evalManhattan Q 0 _),
        dist_comm (evalManhattan Q 3 _) (evalManhattan Q 2 _),
        hd02_0, hd03_0, hd23_0]
      norm_num [ε]
  · -- 3 Aligned < ⊤ (at `t = 1`, `q₀=(0,0), q₁=(2,0), q₂=(-4,1)` has excess `0 ≤ 1/2`)
    rw [(threeAlignedAlg_correct Q.hM (evalManhattan Q) ε (by omega)).1]
    unfold threeAlignedMinTime
    have h12mem : ((1 : Fin 4), (2 : Fin 4)) ∈ otherPairsFinset 4 := by decide
    refine lt_of_le_of_lt (Finset.inf_le h12mem) ?_
    unfold earliestApproxCollinearPair
    rw [h0fin]
    dsimp only
    refine hlt_top_of_firstLe (continuous_minCollinExcess (continuous_evalManhattan Q 0)
      (continuous_evalManhattan Q 1) (continuous_evalManhattan Q 2)) ?_
    refine ⟨⟨1, by norm_num, by norm_num [Q]⟩, ?_⟩
    have hd01_1 : dist (evalManhattan Q 0 ⟨1, by norm_num, by norm_num [Q]⟩)
        (evalManhattan Q 1 ⟨1, by norm_num, by norm_num [Q]⟩) = 2 := by
      rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]; simp [Q, traj]; norm_num
    have hd02_1 : dist (evalManhattan Q 0 ⟨1, by norm_num, by norm_num [Q]⟩)
        (evalManhattan Q 2 ⟨1, by norm_num, by norm_num [Q]⟩) = 5 := by
      rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]; simp [Q, traj]; norm_num
    have hd12_1 : dist (evalManhattan Q 1 ⟨1, by norm_num, by norm_num [Q]⟩)
        (evalManhattan Q 2 ⟨1, by norm_num, by norm_num [Q]⟩) = 7 := by
      rw [dist_evalManhattan_eq_sum, Fin.sum_univ_two]; simp [Q, traj]; norm_num
    rw [← isApproxCollinear_iff]
    refine Or.inl ?_
    unfold collinExcess
    rw [hd01_1, hd02_1, hd12_1]
    norm_num [ε]

end Papers.arxiv_2509_21681

end
