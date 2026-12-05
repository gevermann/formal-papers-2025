module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel C. Gutekunst, "Circulant TSP:
   Vertices of the Edge-Length Polytope and Superpolynomial Lower Bounds", arXiv:2506.10758
   (v1), https://arxiv.org/abs/2506.10758. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_2506_10758.Defs
public import Papers.arxiv_2506_10758.SmallPolytopesCycleTools

import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.VecNotation
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Certified Double Description and Rank Engine for Small `EL(n)` Polytopes

This module proves soundness of a certified Double Description (`ddInit`, `ddStepOpt`, `ddRun`)
and integer Gaussian-elimination rank checker (`greedyRankGe`) over exact rationals inside the
simplex `{x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = n}`, together with a facet-counting
criterion connecting Double Description outputs to `Convex.IsFacet` and `Convex.IsPolytope` for
`EL(6)` through `EL(14)` under standard Lean axioms.

## Main declarations

* `DDHalfspace`, `DDVert`, `ddInit`, `ddStepOpt`, `ddRun`, `greedyRankGe`: certified computational
  polyhedral and linear-algebra checkers exposed for `decide`.
* `greedyRankGe_sound`: row rank over `ℝ` lower bound from `greedyRankGe`.
* `ddRun_sound`: exact extreme-point characterization of `{x | 0 ≤ x ∧ ∑ x = n ∧ ...}`.
* `ncard_facets_of_doubleDesc_and_rank`: exact vertex and facet characterization for small
  edge-length polytopes via certified Double Description and rank checks.
-/

@[expose] public section

open Finset Convexity

namespace Papers.arxiv_2506_10758

section ComputationalPolyhedral

/-- A linear inequality `(h.b : ℝ) ≤ ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i`. -/
structure DDHalfspace where
  /-- Nonnegative integer weight list `w` of length `d`. -/
  w : List ℕ
  /-- Nonnegative integer right-hand-side lower bound `b`. -/
  b : ℕ
  deriving DecidableEq, Repr

/-- A rational vertex `nums / den` together with its list of active constraint indices. -/
structure DDVert where
  /-- Nonnegative integer numerators of length `d`. -/
  nums : List ℕ
  /-- Positive integer denominator. -/
  den : ℕ
  /-- Active constraint indices (pairwise distinct). -/
  active : List ℕ
  deriving DecidableEq, Repr

/-- Integer dot product of the first `d` entries of `w` and `v`. -/
def natDot (d : ℕ) (w v : List ℕ) : ℕ :=
  ((List.range d).map fun i ↦ w.getD i 0 * v.getD i 0).sum

/-- Nonnegativity halfspace `0 ≤ x i` expressed as `DDHalfspace`. -/
def ddUnitHalfspace (d i : ℕ) : DDHalfspace :=
  ⟨(List.range d).map fun j ↦ if j == i then 1 else 0, 0⟩

/-- Full list of inequalities for `ddInit` followed by `ineqs`. -/
def ddAllIneqs (d : ℕ) (ineqs : List DDHalfspace) : List DDHalfspace :=
  (List.range d).map (ddUnitHalfspace d) ++ ineqs

/-- Initial vertices of the scaled simplex `{x : Fin d → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = n}`. -/
def ddInit (d n : ℕ) : List DDVert :=
  (List.range d).map fun k ↦
    { nums := (List.range d).map fun j ↦ if j == k then n else 0
      den := 1
      active := (List.range d).filter (· != k) }

/-- Combine a strictly feasible vertex `vp` (slack `sp > 0`) and an infeasible vertex `vn`
(violation `sn > 0`) on the new hyperplane at constraint index `idx`, cancelling `den` when
exact integer division holds. -/
def ddCombineVert (d idx : ℕ) (vp vn : DDVert) (sp sn : ℕ) : DDVert :=
  let nd := sn * vp.den + sp * vn.den
  let nv := (List.range d).map fun j ↦ sn * vp.nums.getD j 0 + sp * vn.nums.getD j 0
  let active := idx :: (vp.active.filter fun k ↦ vn.active.contains k)
  if nv.all (· % nd == 0) then
    { nums := nv.map (· / nd), den := 1, active := active }
  else
    { nums := nv, den := nd, active := active }

/-- Definitional unfolding of `ddCombineVert`. -/
theorem ddCombineVert_def (d idx : ℕ) (vp vn : DDVert) (sp sn : ℕ) :
    ddCombineVert d idx vp vn sp sn =
      let nd := sn * vp.den + sp * vn.den
      let nv := (List.range d).map fun j ↦ sn * vp.nums.getD j 0 + sp * vn.nums.getD j 0
      let active := idx :: (vp.active.filter fun k ↦ vn.active.contains k)
      if nv.all (· % nd == 0) then
        { nums := nv.map (· / nd), den := 1, active := active }
      else
        { nums := nv, den := nd, active := active } := by rfl

/-- One step of the combinatorial Double Description method with exact `% den == 0` reduction. -/
def ddStepOpt (d idx : ℕ) (h : DDHalfspace) (verts : List DDVert) : List DDVert :=
  let eval (v : DDVert) := natDot d h.w v.nums
  let rhs (v : DDVert) := h.b * v.den
  let pos := verts.filterMap fun v ↦
    if eval v > rhs v then some (v, eval v - rhs v) else none
  let zero := verts.filterMap fun v ↦
    if eval v == rhs v then some { v with active := idx :: v.active } else none
  let neg := verts.filterMap fun v ↦
    if eval v < rhs v then some (v, rhs v - eval v) else none
  let newVerts := pos.flatMap fun (vp, sp) ↦
    neg.filterMap fun (vn, sn) ↦
      let common := vp.active.filter fun k ↦ vn.active.contains k
      if common.length < d - 2 then none
      else if verts.any fun w ↦
          w.active != vp.active && w.active != vn.active &&
            common.all fun k ↦ w.active.contains k then none
      else some (ddCombineVert d idx vp vn sp sn)
  pos.map Prod.fst ++ zero ++ newVerts

/-- Fold `ddStepOpt` starting at constraint index `idx`. -/
def ddRunAux (d : ℕ) : ℕ → List DDVert → List DDHalfspace → List DDVert
  | _, verts, [] => verts
  | idx, verts, h :: hs => ddRunAux d (idx + 1) (ddStepOpt d idx h verts) hs

/-- Base case for `ddRunAux`. -/
@[simp, grind =]
theorem ddRunAux_nil (d idx : ℕ) (verts : List DDVert) :
    ddRunAux d idx verts [] = verts := by rfl

/-- Step equation for `ddRunAux`. -/
@[simp, grind =]
theorem ddRunAux_cons (d idx : ℕ) (verts : List DDVert) (h : DDHalfspace)
    (hs : List DDHalfspace) :
    ddRunAux d idx verts (h :: hs) = ddRunAux d (idx + 1) (ddStepOpt d idx h verts) hs := by rfl

/-- Compute all extreme points of `{x : Fin d → ℝ | 0 ≤ x ∧ ∑ x = n ∧ ∀ h ∈ ineqs, h.b ≤ h.w · x}`
from the initial simplex. -/
def ddRun (d n : ℕ) (ineqs : List DDHalfspace) : List DDVert :=
  ddRunAux d d (ddInit d n) ineqs

/-- Definitional unfolding of `ddRun`. -/
theorem ddRun_def (d n : ℕ) (ineqs : List DDHalfspace) :
    ddRun d n ineqs = ddRunAux d d (ddInit d n) ineqs := by rfl

/-- Find the first nonzero entry `(col, val)` of an integer list starting at index `col`. -/
def firstNonZeroAux : List ℤ → ℕ → Option (ℕ × ℤ)
  | [], _ => none
  | x :: xs, col => if x == 0 then firstNonZeroAux xs (col + 1) else some (col, x)

/-- Cross-multiplied integer elimination of column `col` using pivot row `piv` with
`piv[col] = p`. -/
def greedyElimCol (d col : ℕ) (piv : List ℤ) (p : ℤ) (rs : List (List ℤ)) : List (List ℤ) :=
  rs.map fun row ↦
    let c := row.getD col 0
    if c == 0 then row
    else (List.range d).map fun j ↦ p * row.getD j 0 - c * piv.getD j 0

/-- Structural fuel-based integer Gaussian elimination checking `rank(rows) ≥ target`. -/
def greedyRankGeAux (d : ℕ) : ℕ → List (List ℤ) → ℕ → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => false
  | _ + 1, [], _ + 1 => false
  | fuel + 1, r :: rs, t + 1 =>
    match firstNonZeroAux r 0 with
    | none => greedyRankGeAux d fuel rs (t + 1)
    | some (col, p) =>
      if col < d then greedyRankGeAux d fuel (greedyElimCol d col r p rs) t else false

/-- Certified check that `rows` spans a subspace of dimension at least `target` over `ℝ`. -/
def greedyRankGe (d : ℕ) (rows : List (List ℤ)) (target : ℕ) : Bool :=
  greedyRankGeAux d rows.length rows target

/-- Pairwise differences `v - v₀` of vertices with `den = 1` as integer row vectors. -/
def allDiffRows (d : ℕ) (verts : List DDVert) : List (List ℤ) :=
  match verts with
  | [] => []
  | v0 :: vs =>
    vs.map fun v ↦ (List.range d).map fun j ↦ (v.nums.getD j 0 : ℤ) - (v0.nums.getD j 0 : ℤ)

/-- Definitional unfolding of `allDiffRows` on `[]`. -/
@[simp, grind =]
theorem allDiffRows_nil (d : ℕ) : allDiffRows d [] = [] := by rfl

/-- Definitional unfolding of `allDiffRows` on `v0 :: vs`. -/
@[simp, grind =]
theorem allDiffRows_cons (d : ℕ) (v0 : DDVert) (vs : List DDVert) :
    allDiffRows d (v0 :: vs) =
      vs.map fun v ↦ (List.range d).map fun j ↦ (v.nums.getD j 0 : ℤ) - (v0.nums.getD j 0 : ℤ) := by
  rfl

/-- Vertices in `verts` tight on halfspace `h`. -/
def tightVerts (d : ℕ) (h : DDHalfspace) (verts : List DDVert) : List DDVert :=
  verts.filter fun v ↦ natDot d h.w v.nums == h.b * v.den

/-- Definitional unfolding of `tightVerts`. -/
theorem tightVerts_def (d : ℕ) (h : DDHalfspace) (verts : List DDVert) :
    tightVerts d h verts = verts.filter fun v ↦ natDot d h.w v.nums == h.b * v.den := by rfl

/-- Pairwise differences `v - v₀` of vertices in `verts` tight on `h`. -/
def tightDiffRows (d : ℕ) (h : DDHalfspace) (verts : List DDVert) : List (List ℤ) :=
  allDiffRows d (tightVerts d h verts)

/-- Boolean tightness signature of halfspace `h` across `verts`. -/
def tightMask (d : ℕ) (h : DDHalfspace) (verts : List DDVert) : List Bool :=
  verts.map fun v ↦ natDot d h.w v.nums == h.b * v.den

/-- Definitional unfolding of `tightMask`. -/
theorem tightMask_def (d : ℕ) (h : DDHalfspace) (verts : List DDVert) :
    tightMask d h verts = verts.map fun v ↦ natDot d h.w v.nums == h.b * v.den := by rfl

end ComputationalPolyhedral

end Papers.arxiv_2506_10758

public section

namespace Papers.arxiv_2506_10758

section GreedyRank

/-- Real vector `Fin d → ℝ` obtained from an integer list `r`. -/
def intListToReal (d : ℕ) (r : List ℤ) : Fin d → ℝ :=
  fun i ↦ (r.getD i.val 0 : ℝ)

/-- Definitional unfolding of `intListToReal`. -/
theorem intListToReal_def (d : ℕ) (r : List ℤ) :
    intListToReal d r = fun i ↦ (r.getD i.val 0 : ℝ) := by rfl

/-- Coordinate evaluation of `intListToReal`. -/
@[simp, grind =]
theorem intListToReal_apply (d : ℕ) (r : List ℤ) (i : Fin d) :
    intListToReal d r i = (r.getD i.val 0 : ℝ) := by rfl

private lemma firstNonZeroAux_some (xs : List ℤ) :
    ∀ k col p, firstNonZeroAux xs k = some (col, p) →
      k ≤ col ∧ xs.getD (col - k) 0 = p ∧ p ≠ 0 := by
  induction xs with
  | nil => intro k col p h; cases h
  | cons x xs ih =>
    intro k col p h
    dsimp [firstNonZeroAux] at h
    by_cases hx : (x == 0) = true
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hx h'] at h
      obtain ⟨hle, hget, hp⟩ := ih (k + 1) col p h
      refine ⟨by omega, ?_, hp⟩
      have hsub : col - k = col - (k + 1) + 1 := by omega
      rw [hsub]
      simpa [List.getD_eq_getElem?_getD] using hget
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hx] at h
      cases h
      refine ⟨le_rfl, ?_, fun h0 ↦ hx (beq_iff_eq.mpr h0)⟩
      simp

private lemma greedyElimCol_mem_span (d col : ℕ) (r : List ℤ) (p : ℤ) (rs : List (List ℤ))
    (row : List ℤ) (hrow : row ∈ rs) :
    intListToReal d (if row.getD col 0 == 0 then row else
      (List.range d).map fun j ↦ p * row.getD j 0 - row.getD col 0 * r.getD j 0) ∈
        Submodule.span ℝ (intListToReal d '' {x | x ∈ r :: rs}) := by
  set c := row.getD col 0
  by_cases hc : (c == 0) = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
    exact Submodule.subset_span ⟨row, List.mem_cons_of_mem _ hrow, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
    have heq : intListToReal d ((List.range d).map fun j ↦ p * row.getD j 0 - c * r.getD j 0) =
        (p : ℝ) • intListToReal d row - (c : ℝ) • intListToReal d r := by
      ext j
      rw [intListToReal_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, intListToReal_apply, intListToReal_apply, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
      push_cast; ring
    rw [heq]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨row, List.mem_cons_of_mem _ hrow, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, List.mem_cons_self, rfl⟩))

private lemma greedyElimCol_zero_coord (d col : ℕ) (hcol : col < d) (r : List ℤ) (p : ℤ)
    (hp : r.getD col 0 = p) (row : List ℤ) :
    intListToReal d (if row.getD col 0 == 0 then row else
      (List.range d).map fun j ↦ p * row.getD j 0 - row.getD col 0 * r.getD j 0) ⟨col, hcol⟩ =
      0 := by
  set c := row.getD col 0
  by_cases hc : (c == 0) = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h, intListToReal_apply]
    have hc0 : c = 0 := beq_iff_eq.mp hc
    change (c : ℝ) = 0
    rw [hc0, Int.cast_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, intListToReal_apply, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hcol, Option.map_some, Option.getD_some, hp]
    have hcdef : row.getD col 0 = c := rfl
    rw [hcdef]
    push_cast; ring

private lemma greedyRankGeAux_sound (d : ℕ) :
    ∀ (fuel : ℕ) (rows : List (List ℤ)) (target : ℕ),
      greedyRankGeAux d fuel rows target = true →
      target ≤ Module.finrank ℝ (Submodule.span ℝ (intListToReal d '' {r | r ∈ rows})) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows target h
    cases target with
    | zero => exact Nat.zero_le _
    | succ => simp [greedyRankGeAux] at h
  | succ fuel ih =>
    intro rows target h
    cases target with
    | zero => exact Nat.zero_le _
    | succ t =>
      cases rows with
      | nil => simp [greedyRankGeAux] at h
      | cons r rs =>
        dsimp [greedyRankGeAux] at h
        cases hf : firstNonZeroAux r 0 with
        | none =>
          rw [hf] at h
          have hih := ih rs (t + 1) h
          refine hih.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
          rintro x ⟨row, hrow, rfl⟩
          exact ⟨row, List.mem_cons_of_mem _ hrow, rfl⟩
        | some cp =>
          rcases cp with ⟨col, p⟩
          rw [hf] at h
          dsimp only at h
          by_cases hcol : col < d
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcol hc] at h
            obtain ⟨_, hget, hp0⟩ := firstNonZeroAux_some r 0 col p hf
            rw [Nat.sub_zero] at hget
            let S₁ := Submodule.span ℝ (intListToReal d '' {x | x ∈ greedyElimCol d col r p rs})
            let S₂ := Submodule.span ℝ (intListToReal d '' {x | x ∈ r :: rs})
            have hih : t ≤ Module.finrank ℝ S₁ := ih (greedyElimCol d col r p rs) t h
            have hle : S₁ ≤ S₂ := by
              refine Submodule.span_le.mpr ?_
              rintro x ⟨y, hy, rfl⟩
              change y ∈ greedyElimCol d col r p rs at hy
              rw [greedyElimCol, List.mem_map] at hy
              obtain ⟨row, hrow, rfl⟩ := hy
              exact greedyElimCol_mem_span d col r p rs row hrow
            have hr_mem : intListToReal d r ∈ S₂ :=
              Submodule.subset_span ⟨r, List.mem_cons_self, rfl⟩
            have hzero1 : ∀ x ∈ S₁, x ⟨col, hcol⟩ = 0 := by
              intro x hx
              refine Submodule.span_induction (fun y hy ↦ ?_) rfl
                (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
                (fun a _ _ hx ↦ by simp [hx]) hx
              rcases hy with ⟨y, hy, rfl⟩
              change y ∈ greedyElimCol d col r p rs at hy
              rw [greedyElimCol, List.mem_map] at hy
              obtain ⟨row, _, rfl⟩ := hy
              exact greedyElimCol_zero_coord d col hcol r p hget row
            have hr_nmem : intListToReal d r ∉ S₁ := by
              intro hmem
              have hz := hzero1 (intListToReal d r) hmem
              rw [intListToReal_apply, hget] at hz
              exact hp0 (Int.cast_eq_zero.mp hz)
            have hlt : S₁ < S₂ := lt_of_le_of_ne hle fun heq ↦ hr_nmem (heq ▸ hr_mem)
            have hfin := Submodule.finrank_lt_finrank_of_lt hlt
            change t + 1 ≤ Module.finrank ℝ S₂
            omega
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcol] at h
            cases h

/-- Soundness of integer Gaussian elimination `greedyRankGe`: if
`greedyRankGe d rows target = true`, then the real span of `rows` has dimension at least
`target`. -/
theorem greedyRankGe_sound {d : ℕ} {rows : List (List ℤ)} {target : ℕ}
    (h : greedyRankGe d rows target = true) :
    target ≤ Module.finrank ℝ (Submodule.span ℝ (intListToReal d '' {r | r ∈ rows})) :=
  greedyRankGeAux_sound d rows.length rows target h

end GreedyRank

section DoubleDescription

/-- Real vector `Fin d → ℝ` represented by a rational vertex `v : DDVert`. -/
noncomputable def ddVertToReal (d : ℕ) (v : DDVert) : Fin d → ℝ :=
  fun i ↦ (v.nums.getD i.val 0 : ℝ) / (v.den : ℝ)

theorem ddVertToReal_def (d : ℕ) (v : DDVert) :
    ddVertToReal d v = fun i ↦ (v.nums.getD i.val 0 : ℝ) / (v.den : ℝ) := by rfl

@[simp, grind =]
theorem ddVertToReal_apply (d : ℕ) (v : DDVert) (i : Fin d) :
    ddVertToReal d v i = (v.nums.getD i.val 0 : ℝ) / (v.den : ℝ) := by rfl

/-- When `v.den = 1`, `ddVertToReal d v` agrees with `natListToRealVec d v.nums`. -/
theorem ddVertToReal_eq_natListToRealVec {d : ℕ} {v : DDVert} (hden : v.den = 1) :
    ddVertToReal d v = natListToRealVec d v.nums := by
  ext i
  rw [ddVertToReal_apply, natListToRealVec_apply, hden, Nat.cast_one, div_one]

/-- Linear part of `h : DDHalfspace`, given by `u ↦ -∑ i, w_i * u_i`. -/
noncomputable def ddHalfspaceLin (d : ℕ) (h : DDHalfspace) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun u := -∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * u i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_neg, neg_inj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Continuous affine functional `x ↦ b - ∑ i, w_i * x_i` (`≤ 0` iff `b ≤ w · x`). -/
noncomputable def ddHalfspaceAffine (d : ℕ) (h : DDHalfspace) : (Fin d → ℝ) →ᴬ[ℝ] ℝ :=
  let aff : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ (h.b : ℝ) - ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i
      linear := ddHalfspaceLin d h
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ddHalfspaceLin,
          LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  ContinuousAffineMap.mk aff (aff.continuous_of_finiteDimensional)

@[simp, grind =]
theorem ddHalfspaceAffine_apply (d : ℕ) (h : DDHalfspace) (x : Fin d → ℝ) :
    ddHalfspaceAffine d h x = (h.b : ℝ) - ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i := rfl

/-- Polytope defined by nonnegativity, `∑ x_i = n`, and `ineqs : List DDHalfspace`. -/
def polyOf (d n : ℕ) (ineqs : List DDHalfspace) : Set (Fin d → ℝ) :=
  {x | (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = (n : ℝ) ∧
    ∀ h ∈ ineqs, ddHalfspaceAffine d h x ≤ 0}

theorem polyOf_def (d n : ℕ) (ineqs : List DDHalfspace) :
    polyOf d n ineqs =
      {x | (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = (n : ℝ) ∧
        ∀ h ∈ ineqs, ddHalfspaceAffine d h x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_polyOf_iff {d n : ℕ} {ineqs : List DDHalfspace} {x : Fin d → ℝ} :
    x ∈ polyOf d n ineqs ↔
      (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = (n : ℝ) ∧
        ∀ h ∈ ineqs, ddHalfspaceAffine d h x ≤ 0 := Iff.rfl

private lemma ddHalfspaceAffine_ddUnitHalfspace {d k : ℕ} (hk : k < d) (x : Fin d → ℝ) :
    ddHalfspaceAffine d (ddUnitHalfspace d k) x = -x ⟨k, hk⟩ := by
  rw [ddHalfspaceAffine_apply, ddUnitHalfspace, Nat.cast_zero, zero_sub]
  dsimp only
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [List.getD_eq_getElem?_getD, hk]
  · intro i _ hik
    have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
    simp [List.getD_eq_getElem?_getD, i.isLt, hne]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem mem_polyOf_iff_allIneqs {d n : ℕ} {ineqs : List DDHalfspace} {x : Fin d → ℝ} :
    x ∈ polyOf d n ineqs ↔
      ∑ i : Fin d, x i = (n : ℝ) ∧ ∀ h ∈ ddAllIneqs d ineqs, ddHalfspaceAffine d h x ≤ 0 := by
  rw [mem_polyOf_iff, ddAllIneqs]
  refine ⟨fun ⟨hnn, hsum, hineqs⟩ ↦ ⟨hsum, fun h hh ↦ ?_⟩, fun ⟨hsum, hall⟩ ↦ ⟨?_, hsum, ?_⟩⟩
  · rw [List.mem_append, List.mem_map] at hh
    rcases hh with ⟨k, hk, rfl⟩ | hi
    · rw [List.mem_range] at hk
      rw [ddHalfspaceAffine_ddUnitHalfspace hk]
      exact neg_nonpos.mpr (hnn ⟨k, hk⟩)
    · exact hineqs h hi
  · intro i
    have hmem : ddUnitHalfspace d i.val ∈ (List.range d).map (ddUnitHalfspace d) ++ ineqs :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    have hle := hall _ hmem
    rw [ddHalfspaceAffine_ddUnitHalfspace i.isLt] at hle
    exact neg_nonpos.mp hle
  · exact fun h hh ↦ hall h (List.mem_append_right _ hh)

private lemma natDot_eq_sum_fin (d : ℕ) (w v : List ℕ) :
    (natDot d w v : ℝ) = ∑ i : Fin d, (w.getD i.val 0 : ℝ) * (v.getD i.val 0 : ℝ) := by
  rw [natDot]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_mul, ih]
    simp [Fin.val_last]

theorem ddHalfspaceAffine_ddVertToReal {d : ℕ} (h : DDHalfspace) {v : DDVert}
    (hv : 0 < v.den) :
    ddHalfspaceAffine d h (ddVertToReal d v) =
      ((h.b * v.den : ℝ) - (natDot d h.w v.nums : ℝ)) / (v.den : ℝ) := by
  have hd0 : (v.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [ddHalfspaceAffine_apply, natDot_eq_sum_fin]
  simp_rw [ddVertToReal_apply, mul_div_assoc', ← Finset.sum_div]
  field_simp [hd0]

theorem polyOf_convex (d n : ℕ) (ineqs : List DDHalfspace) :
    Convex ℝ (polyOf d n ineqs) := by
  intro x hx y hy a b ha hb hab
  rw [mem_polyOf_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, fun h hh ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1, hy.2.1]
    nlinarith
  · rw [ddHalfspaceAffine_apply]
    have hx' : ddHalfspaceAffine d h x ≤ 0 := hx.2.2 h hh
    have hy' : ddHalfspaceAffine d h y ≤ 0 := hy.2.2 h hh
    rw [ddHalfspaceAffine_apply] at hx' hy'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (a * x i + b * y i) =
        a * (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i) +
          b * (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * y i) := by
      have ha_eq : (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (a * x i)) =
          a * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hb_eq : (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (b * y i)) =
          b * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * y i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [mul_add, Finset.sum_add_distrib, ha_eq, hb_eq]
    rw [hs]; nlinarith

private lemma polyOf_isClosed (d n : ℕ) (ineqs : List DDHalfspace) :
    IsClosed (polyOf d n ineqs) := by
  let sumMap : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin d, x i
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have heq : polyOf d n ineqs =
      (⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i}) ∩
        {x : Fin d → ℝ | sumMap x = (n : ℝ)} ∩
          ⋂ h ∈ ineqs.toFinset, {x : Fin d → ℝ | ddHalfspaceAffine d h x ≤ 0} := by
    ext x
    simp only [mem_polyOf_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      List.mem_toFinset, sumMap, LinearMap.coe_mk, AddHom.coe_mk]
    tauto
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq sumMap.continuous_of_finiteDimensional continuous_const)).inter
    (isClosed_biInter fun h _ ↦ isClosed_le (ddHalfspaceAffine d h).continuous continuous_const)

private lemma polyOf_isCompact (d n : ℕ) (ineqs : List DDHalfspace) :
    IsCompact (polyOf d n ineqs) := by
  have hsub : polyOf d n ineqs ⊆ {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) n} := by
    intro x hx i
    rw [mem_polyOf_iff] at hx
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin d, x j := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
      _ = (n : ℝ) := hx.2.1
  exact (isCompact_pi_infinite fun _ ↦ isCompact_Icc).of_isClosed_subset
    (polyOf_isClosed d n ineqs) hsub

/-- Continuous affine functional representing `∑ x_i ≤ n` (`true`) or `n ≤ ∑ x_i` (`false`). -/
def sumSubNAffine (d n : ℕ) (b : Bool) : (Fin d → ℝ) →ᴬ[ℝ] ℝ :=
  let aff : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ if b then (∑ i : Fin d, x i) - n else n - ∑ i : Fin d, x i
      linear :=
        { toFun := fun u ↦ if b then ∑ i : Fin d, u i else -∑ i : Fin d, u i
          map_add' := fun u v ↦ by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Finset.sum_add_distrib]
              ring
            · simp only [↓reduceIte, Pi.add_apply, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by cases b <;> simp [Finset.mul_sum] }
      map_vadd' := fun p v ↦ by cases b <;> (simp [Finset.sum_add_distrib]; ring) }
  ContinuousAffineMap.mk aff (aff.continuous_of_finiteDimensional)

/-- Finite system of continuous affine inequalities defining `polyOf d n ineqs`. -/
noncomputable def polyOfSystem (d n : ℕ) (ineqs : List DDHalfspace) :
    Fin ((ddAllIneqs d ineqs).length) ⊕ Bool → (Fin d → ℝ) →ᴬ[ℝ] ℝ
  | Sum.inl k => ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k.val]'k.isLt)
  | Sum.inr b => sumSubNAffine d n b

theorem polyOf_eq_polyOfSystem (d n : ℕ) (ineqs : List DDHalfspace) :
    polyOf d n ineqs = {x | ∀ j, polyOfSystem d n ineqs j x ≤ 0} := by
  ext x
  rw [mem_polyOf_iff_allIneqs]
  simp only [Set.mem_ofPred_eq, Sum.forall, polyOfSystem]
  constructor
  · rintro ⟨hsum, hall⟩
    refine ⟨fun k ↦ hall _ (List.getElem_mem k.isLt), fun b ↦ ?_⟩
    cases b <;> simp [sumSubNAffine, hsum]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun h hh ↦ ?_⟩
    · have ht := h2 true; have hf := h2 false
      change (∑ i : Fin d, x i) - n ≤ 0 at ht
      change (n : ℝ) - ∑ i : Fin d, x i ≤ 0 at hf
      linarith
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hh
      exact h1 ⟨k, hk⟩

theorem polyOf_isPolytope (d n : ℕ) (ineqs : List DDHalfspace) :
    Convex.IsPolytope (polyOf d n ineqs) := by
  by_cases hne : (polyOf d n ineqs).Nonempty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨hne, polyOf_isCompact d n ineqs,
        polyOf_eq_polyOfSystem d n ineqs ▸
          TauCeti.isConvexPolyhedron_setOf_forall (polyOfSystem d n ineqs)⟩).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Convex.isPolytope_empty

theorem polyOf_convexHull_extremePoints (d n : ℕ) (ineqs : List DDHalfspace) :
    polyOf d n ineqs = convexHull ℝ ((polyOf d n ineqs).extremePoints ℝ) :=
  (polyOf_isPolytope d n ineqs).convexHull_extremePoints

private lemma ddHalfspaceAffine_add_smul_sub (d : ℕ) (h : DDHalfspace) (x y : Fin d → ℝ) (t : ℝ) :
    ddHalfspaceAffine d h (x + t • (x - y)) =
      ddHalfspaceAffine d h x + t * (ddHalfspaceAffine d h x - ddHalfspaceAffine d h y) := by
  simp only [ddHalfspaceAffine_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (t * (x i - y i))) =
      t * (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i) -
        t * (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * y i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have ha : (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (t * x i)) =
        t * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hb : (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (t * y i)) =
        t * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [ha, hb]
  have hs : ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (x i + t * (x i - y i)) =
      (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i) +
        (t * (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i) -
          t * (∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * y i)) := by
    simp only [mul_add, Finset.sum_add_distrib, h1]
  rw [hs]; ring

theorem active_subset_imp_eq {d n : ℕ} {ineqs : List DDHalfspace} {x y : Fin d → ℝ}
    (hx : x ∈ (polyOf d n ineqs).extremePoints ℝ) (hy : y ∈ polyOf d n ineqs)
    (hsub : ∀ h ∈ ddAllIneqs d ineqs,
      ddHalfspaceAffine d h x = 0 → ddHalfspaceAffine d h y = 0) :
    x = y := by
  by_contra hne
  let all := ddAllIneqs d ineqs
  have hxP : x ∈ polyOf d n ineqs := hx.1
  have hstrict : ∀ h ∈ all, ddHalfspaceAffine d h x ≠ 0 → ddHalfspaceAffine d h x < 0 := by
    intro h hh hnz
    exact lt_of_le_of_ne ((mem_polyOf_iff_allIneqs.mp hxP).2 h hh) hnz
  have hex_t : ∃ t : ℝ, 0 < t ∧ ∀ h ∈ all, ddHalfspaceAffine d h (x + t • (x - y)) ≤ 0 := by
    by_cases hneg : ∃ h ∈ all, ddHalfspaceAffine d h x ≠ 0
    · let S : Finset DDHalfspace :=
        (all.filter fun h ↦ decide (ddHalfspaceAffine d h x ≠ 0)).toFinset
      have hSne : S.Nonempty := by
        obtain ⟨h, hh, hnz⟩ := hneg
        exact ⟨h, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hh, decide_eq_true hnz⟩)⟩
      let vals := S.image fun h ↦
        -ddHalfspaceAffine d h x / (|ddHalfspaceAffine d h x - ddHalfspaceAffine d h y| + 1)
      let t₀ : ℝ := vals.min' (hSne.image _)
      have ht0_pos : 0 < t₀ := by
        rw [Finset.lt_min'_iff]
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨h, hh, rfl⟩ := hr
        have hh' := List.mem_filter.mp (List.mem_toFinset.mp hh)
        have hlt := hstrict h hh'.1 (decide_eq_true_eq.mp hh'.2)
        exact div_pos (neg_pos.mpr hlt) (by positivity)
      refine ⟨t₀, ht0_pos, fun h hh ↦ ?_⟩
      rw [ddHalfspaceAffine_add_smul_sub]
      by_cases hzero : ddHalfspaceAffine d h x = 0
      · have hy0 := hsub h hh hzero
        rw [hzero, hy0]; norm_num
      · have hmem : h ∈ S :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hh, decide_eq_true hzero⟩)
        have hle_t : t₀ ≤ -ddHalfspaceAffine d h x /
            (|ddHalfspaceAffine d h x - ddHalfspaceAffine d h y| + 1) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
        have hden : 0 < |ddHalfspaceAffine d h x - ddHalfspaceAffine d h y| + 1 := by positivity
        have hmul : t₀ * (|ddHalfspaceAffine d h x - ddHalfspaceAffine d h y| + 1) ≤
            -ddHalfspaceAffine d h x := (le_div_iff₀ hden).mp hle_t
        have habs : ddHalfspaceAffine d h x - ddHalfspaceAffine d h y ≤
            |ddHalfspaceAffine d h x - ddHalfspaceAffine d h y| + 1 :=
          (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
        nlinarith
    · push Not at hneg
      refine ⟨1, zero_lt_one, fun h hh ↦ ?_⟩
      rw [ddHalfspaceAffine_add_smul_sub, hneg h hh, hsub h hh (hneg h hh)]
      norm_num
  obtain ⟨t, ht_pos, ht_ineq⟩ := hex_t
  let z := x + t • (x - y)
  have hzP : z ∈ polyOf d n ineqs := by
    rw [mem_polyOf_iff_allIneqs]
    refine ⟨?_, ht_ineq⟩
    simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, (mem_polyOf_iff_allIneqs.mp hxP).1,
      (mem_polyOf_iff_allIneqs.mp hy).1, sub_self, mul_zero, add_zero]
  have hseg : x ∈ openSegment ℝ z y := by
    refine ⟨1 / (1 + t), t / (1 + t), div_pos one_pos (by linarith), div_pos ht_pos (by linarith),
      ?_, ?_⟩
    · have hne0 : (1 + t : ℝ) ≠ 0 := by linarith
      field_simp [hne0]
    · dsimp [z]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hne0 : (1 + t : ℝ) ≠ 0 := by linarith
      field_simp [hne0]; ring
  exact hne ((mem_extremePoints.mp hx).2 z hzP y hy hseg).2.symm

/-- Soundness invariant for a Double Description state `verts` representing `polyOf d n ineqs`:
all vertices are extreme points of `polyOf d n ineqs`, cover `(polyOf d n ineqs).extremePoints ℝ`,
have pairwise distinct real realizations, and track valid duplicate-free active constraint indices
`< d + ineqs.length`. -/
def DDInv (d n : ℕ) (ineqs : List DDHalfspace) (verts : List DDVert) : Prop :=
  (∀ v ∈ verts, 0 < v.den ∧ ddVertToReal d v ∈ (polyOf d n ineqs).extremePoints ℝ) ∧
  (polyOf d n ineqs).extremePoints ℝ ⊆ ddVertToReal d '' {v | v ∈ verts} ∧
  (verts.map (ddVertToReal d)).Nodup ∧
  (∀ v ∈ verts, v.active.Nodup ∧ ∀ k ∈ v.active,
    ∃ hk : k < (ddAllIneqs d ineqs).length,
      ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k]'hk) (ddVertToReal d v) = 0) ∧
  (∀ v ∈ verts, ∀ (k : ℕ) (hk : k < (ddAllIneqs d ineqs).length),
    ddHalfspaceAffine d ((ddAllIneqs d ineqs)[k]'hk) (ddVertToReal d v) = 0 →
      k ∈ v.active)

private lemma getD_map_range_nat {α : Type*} (d : ℕ) (f : ℕ → α) (a : α) {i : ℕ}
    (hi : i < d) : ((List.range d).map f).getD i a = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem length_ddAllIneqs (d : ℕ) (ineqs : List DDHalfspace) :
    (ddAllIneqs d ineqs).length = d + ineqs.length := by
  simp [ddAllIneqs]

private lemma ddAllIneqs_getElem_lt {d : ℕ} {ineqs : List DDHalfspace} {k : ℕ}
    (hk : k < d) (hk' : k < (ddAllIneqs d ineqs).length) :
    (ddAllIneqs d ineqs)[k]'hk' = ddUnitHalfspace d k := by
  simp [ddAllIneqs, List.getElem_append_left, hk]

private lemma ddInit_vert_eq_single (d n k : ℕ) (hk : k < d) :
    ddVertToReal d
      { nums := (List.range d).map fun j ↦ if j == k then n else 0
        den := 1
        active := (List.range d).filter (· != k) } =
      (n : ℝ) • Pi.single (⟨k, hk⟩ : Fin d) (1 : ℝ) := by
  ext i
  rw [ddVertToReal_apply, getD_map_range_nat d _ 0 i.isLt, Nat.cast_one, div_one,
    Pi.smul_apply, smul_eq_mul]
  by_cases hik : i = ⟨k, hk⟩
  · subst hik
    simp
  · have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
    have hbeq : (i.val == k) = false := beq_false_of_ne hne
    rw [Pi.single_eq_of_ne hik, mul_zero]
    simp [hbeq]

private lemma simplex_extreme_iff {d n : ℕ} (hn : 1 ≤ n) {x : Fin d → ℝ} :
    x ∈ (polyOf d n []).extremePoints ℝ ↔
      ∃ k : Fin d, x = (n : ℝ) • Pi.single k (1 : ℝ) := by
  have hd_le : ∀ y ∈ polyOf d n [], ∀ i : Fin d, 0 ≤ y i ∧ y i ≤ (n : ℝ) := by
    intro y hy i
    rw [mem_polyOf_iff] at hy
    refine ⟨hy.1 i, ?_⟩
    calc y i ≤ ∑ j : Fin d, y j := Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
      _ = (n : ℝ) := hy.2.1
  constructor
  · intro hx
    have hxP := hx.1
    rw [mem_polyOf_iff] at hxP
    have hex : ∃ k : Fin d, x k ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum0 : ∑ i : Fin d, x i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      rw [hxP.2.1] at hsum0
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      linarith
    obtain ⟨k, hxk_ne⟩ := hex
    have hxk_pos : 0 < x k := lt_of_le_of_ne (hxP.1 k) hxk_ne.symm
    by_contra hnot
    push Not at hnot
    have hxk_lt : x k < (n : ℝ) := by
      refine lt_of_le_of_ne (hd_le x hx.1 k).2 fun hEq ↦ hnot k ?_
      ext i
      by_cases hik : i = k
      · subst hik; simp [hEq]
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hik, smul_eq_mul, mul_zero]
        have hsum_rest : ∑ j ∈ Finset.univ.erase k, x j = 0 := by
          have hs := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)
          rw [hxP.2.1, hEq] at hs
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hxP.1 j).mp hsum_rest i
          (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    let p₁ : Fin d → ℝ := (n : ℝ) • Pi.single k (1 : ℝ)
    let t : ℝ := x k / (n : ℝ)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht_pos : 0 < t := div_pos hxk_pos hn_pos
    have ht_lt : t < 1 := (div_lt_one hn_pos).mpr hxk_lt
    let p₂ : Fin d → ℝ := (1 - t)⁻¹ • (x - t • p₁)
    have hp1_sum : ∑ i : Fin d, p₁ i = (n : ℝ) := by
      simp [p₁, Pi.single_apply]
    have hp1_mem : p₁ ∈ polyOf d n [] := by
      rw [mem_polyOf_iff]
      refine ⟨fun i ↦ ?_, hp1_sum, fun _ h ↦ by cases h⟩
      by_cases hik : i = k <;> simp [p₁, hik, hn_pos.le]
    have hp2_mem : p₂ ∈ polyOf d n [] := by
      rw [mem_polyOf_iff]
      have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
      refine ⟨fun i ↦ ?_, ?_, fun _ h ↦ by cases h⟩
      · simp only [p₂, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        refine mul_nonneg (inv_nonneg.mpr h1mt.le) ?_
        by_cases hik : i = k
        · subst hik
          have hpx : t * p₁ i = x i := by
            simp only [p₁, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, t]
            field_simp [hn_pos.ne']
          linarith
        · simp [p₁, hik, hxP.1 i]
      · simp only [p₂, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_sub_distrib, hxP.2.1, hp1_sum]
        have h1mt_ne : (1 - t : ℝ) ≠ 0 := h1mt.ne'
        field_simp [h1mt_ne]
    have hseg : x ∈ openSegment ℝ p₁ p₂ := by
      refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt, by ring, ?_⟩
      ext i
      simp only [p₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      have h1mt : (1 - t : ℝ) ≠ 0 := (sub_pos.mpr ht_lt).ne'
      field_simp [h1mt]
      ring
    have hp1_ne : p₁ ≠ x := fun h ↦ hnot k h.symm
    exact hp1_ne ((mem_extremePoints.mp hx).2 p₁ hp1_mem p₂ hp2_mem hseg).1
  · rintro ⟨k, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_⟩
    · rw [mem_polyOf_iff]
      refine ⟨fun i ↦ ?_, ?_, fun _ h ↦ by cases h⟩
      · by_cases hik : i = k <;> simp [hik, hn_pos.le]
      · simp [Pi.single_apply]
    · intro y hy z hz hyz
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hyz
      have hsum_eq : a * y k + b * z k = (n : ℝ) := by
        have hk := congrFun hcomb k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hk
        exact hk
      have hy_le := (hd_le y hy k).2
      have hz_le := (hd_le z hz k).2
      have hyk : y k = (n : ℝ) := by nlinarith
      have hcoords : ∀ p ∈ polyOf d n [], p k = (n : ℝ) → p = (n : ℝ) • Pi.single k (1 : ℝ) := by
        intro p hp hpk
        rw [mem_polyOf_iff] at hp
        ext i
        by_cases hik : i = k
        · subst hik; simp [hpk]
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hik, smul_eq_mul, mul_zero]
          have hsum_rest : ∑ j ∈ Finset.univ.erase k, p j = 0 := by
            have hs := Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
            rw [hp.2.1, hpk] at hs
            linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp.1 j).mp hsum_rest i
            (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
      exact hcoords y hy hyk

theorem ddInit_sound (d n : ℕ) (hn : 1 ≤ n) :
    DDInv d n [] (ddInit d n) := by
  have hlen : (ddAllIneqs d []).length = d := by simp [ddAllIneqs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [ddInit, List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [List.mem_range] at hk
    refine ⟨one_pos, ?_⟩
    rw [ddInit_vert_eq_single d n k hk]
    exact (simplex_extreme_iff hn).mpr ⟨⟨k, hk⟩, rfl⟩
  · intro x hx
    obtain ⟨k, rfl⟩ := (simplex_extreme_iff hn).mp hx
    refine ⟨{ nums := (List.range d).map fun j ↦ if j == k.val then n else 0
              den := 1
              active := (List.range d).filter (· != k.val) }, ?_, ?_⟩
    · change _ ∈ ddInit d n
      rw [ddInit, List.mem_map]
      exact ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩
    · exact ddInit_vert_eq_single d n k.val k.isLt
  · rw [ddInit, List.map_map, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro a ha b hb hab
    have ha' : a < d := List.mem_range.mp ha
    have hb' : b < d := List.mem_range.mp hb
    dsimp only [Function.comp_apply] at hab
    rw [ddInit_vert_eq_single d n a ha', ddInit_vert_eq_single d n b hb'] at hab
    have hval := congrFun hab ⟨a, ha'⟩
    by_cases heq : a = b
    · exact heq
    · exfalso
      have hne : (⟨a, ha'⟩ : Fin d) ≠ ⟨b, hb'⟩ := fun h ↦ heq (congrArg Fin.val h)
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Pi.single_eq_of_ne hne, mul_zero] at hval
      exact (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n).ne' hval
  · intro v hv
    rw [ddInit, List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [List.mem_range] at hk
    refine ⟨(List.nodup_range.filter _), fun idx hidx ↦ ?_⟩
    rw [List.mem_filter, List.mem_range] at hidx
    have hlt : idx < (ddAllIneqs d []).length := by simpa [hlen] using hidx.1
    refine ⟨hlt, ?_⟩
    rw [ddAllIneqs_getElem_lt hidx.1 hlt, ddHalfspaceAffine_ddUnitHalfspace hidx.1,
      ddInit_vert_eq_single d n k hk, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne (fun h ↦ by
        have hv : idx = k := congrArg Fin.val h
        simp [hv] at hidx),
      mul_zero, neg_zero]
  · intro v hv m hm hm0
    rw [ddInit, List.mem_map] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    rw [List.mem_range] at hk
    have hmd : m < d := by simpa [hlen] using hm
    rw [ddAllIneqs_getElem_lt hmd hm, ddHalfspaceAffine_ddUnitHalfspace hmd,
      ddInit_vert_eq_single d n k hk, Pi.smul_apply, smul_eq_mul] at hm0
    rw [List.mem_filter, List.mem_range]
    refine ⟨hmd, ?_⟩
    by_cases hmk : m = k
    · subst hmk
      simp only [Pi.single_eq_same, mul_one] at hm0
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      linarith
    · simp [hmk]

theorem ddAllIneqs_append_singleton (d : ℕ) (ineqs : List DDHalfspace) (h : DDHalfspace) :
    ddAllIneqs d (ineqs ++ [h]) = ddAllIneqs d ineqs ++ [h] := by
  simp [ddAllIneqs, List.append_assoc]

theorem ddAllIneqs_getElem_cast {d : ℕ} {ineqs : List DDHalfspace} {h : DDHalfspace}
    {k : ℕ} (hk : k < (ddAllIneqs d ineqs).length) :
    (ddAllIneqs d (ineqs ++ [h]))[k]'(by
      rw [ddAllIneqs_append_singleton, List.length_append]
      omega) = (ddAllIneqs d ineqs)[k]'hk := by
  simp only [ddAllIneqs_append_singleton]
  exact List.getElem_append_left hk

theorem ddAllIneqs_getElem_last {d : ℕ} {ineqs : List DDHalfspace} {h : DDHalfspace} :
    (ddAllIneqs d (ineqs ++ [h]))[d + ineqs.length]'(by
      rw [ddAllIneqs_append_singleton, List.length_append, length_ddAllIneqs]
      simp) = h := by
  have hlen : (ddAllIneqs d ineqs).length = d + ineqs.length := length_ddAllIneqs d ineqs
  simp only [ddAllIneqs_append_singleton]
  have hr : (ddAllIneqs d ineqs ++ [h])[d + ineqs.length]'(by simp [hlen]) =
      ([h][d + ineqs.length - (ddAllIneqs d ineqs).length]'(by simp [hlen])) :=
    List.getElem_append_right (by omega)
  rw [hr]
  simp [hlen]

theorem mem_polyOf_append_singleton {d n : ℕ} {ineqs : List DDHalfspace} {h : DDHalfspace}
    {x : Fin d → ℝ} :
    x ∈ polyOf d n (ineqs ++ [h]) ↔ x ∈ polyOf d n ineqs ∧ ddHalfspaceAffine d h x ≤ 0 := by
  simp only [mem_polyOf_iff, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hnn, hsum, hall⟩
    exact ⟨⟨hnn, hsum, fun k hk ↦ hall k (Or.inl hk)⟩, hall h (Or.inr rfl)⟩
  · rintro ⟨⟨hnn, hsum, hall⟩, hh⟩
    exact ⟨hnn, hsum, fun k hk ↦ hk.elim (hall k) (fun heq ↦ heq ▸ hh)⟩

theorem ddHalfspaceAffine_convex_combo {d : ℕ} (h : DDHalfspace)
    {x y : Fin d → ℝ} {a b : ℝ} (hab : a + b = 1) :
    ddHalfspaceAffine d h (a • x + b • y) =
      a * ddHalfspaceAffine d h x + b * ddHalfspaceAffine d h y := by
  simp only [ddHalfspaceAffine_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha : ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (a * x i) =
      a * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb : ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (b * y i) =
      b * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * y i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [mul_add, Finset.sum_add_distrib, ha, hb]
  calc (h.b : ℝ) - (a * _ + b * _) = (a + b) * (h.b : ℝ) - (a * _ + b * _) := by rw [hab, one_mul]
    _ = _ := by ring

theorem ddHalfspaceAffine_sub {d : ℕ} (h : DDHalfspace) (y z : Fin d → ℝ) :
    ddHalfspaceAffine d h y - ddHalfspaceAffine d h z = ddHalfspaceLin d h (y - z) := by
  simp only [ddHalfspaceAffine_apply, ddHalfspaceLin, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem isFace_polyOf_tight_set {d n : ℕ} {ineqs : List DDHalfspace} (S : Finset DDHalfspace)
    (hS : ∀ h ∈ S, h ∈ ddAllIneqs d ineqs) :
    Convex.IsFace (polyOf d n ineqs)
      {x ∈ polyOf d n ineqs | ∀ h ∈ S, ddHalfspaceAffine d h x = 0} := by
  classical
  rintro ⟨x₀, hx₀P, hx₀_tight⟩
  refine ⟨∑ h ∈ S, (ddHalfspaceAffine d h).contLinear, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, FunLike.coe_sum, Finset.sum_apply]
  have hval (h : DDHalfspace) (z : Fin d → ℝ) :
      (ddHalfspaceAffine d h).contLinear z = ddHalfspaceAffine d h z - ddHalfspaceAffine d h 0 := by
    have hv := (ddHalfspaceAffine d h).contLinear_apply_vsub z 0
    simpa [vsub_eq_sub, sub_zero] using hv
  have hle_sum : ∀ z ∈ polyOf d n ineqs,
      (∑ h ∈ S, (ddHalfspaceAffine d h).contLinear z) ≤
        ∑ h ∈ S, -ddHalfspaceAffine d h 0 := by
    intro z hz
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rw [hval h z]
    have hzh : ddHalfspaceAffine d h z ≤ 0 := (mem_polyOf_iff_allIneqs.mp hz).2 h (hS h hh)
    linarith
  have hx0_sum : (∑ h ∈ S, (ddHalfspaceAffine d h).contLinear x₀) =
      ∑ h ∈ S, -ddHalfspaceAffine d h 0 :=
    Finset.sum_congr rfl fun h hh ↦ by rw [hval h x₀, hx₀_tight h hh, zero_sub]
  refine and_congr_right fun hyP ↦ ⟨fun hyt z hzP ↦ ?_, fun hmax h hh ↦ ?_⟩
  · have hysum : (∑ h ∈ S, (ddHalfspaceAffine d h).contLinear y) =
        ∑ h ∈ S, -ddHalfspaceAffine d h 0 :=
      Finset.sum_congr rfl fun h hh ↦ by rw [hval h y, hyt h hh, zero_sub]
    rw [hysum]
    exact hle_sum z hzP
  · have hge := hmax x₀ hx₀P
    rw [hx0_sum] at hge
    have hterm : ∀ k ∈ S, (ddHalfspaceAffine d k).contLinear y ≤ -ddHalfspaceAffine d k 0 :=
      fun k hk ↦ by
        rw [hval k y]
        have hzk : ddHalfspaceAffine d k y ≤ 0 := (mem_polyOf_iff_allIneqs.mp hyP).2 k (hS k hk)
        linarith
    have heq := (Finset.sum_eq_sum_iff_of_le hterm).mp
      (le_antisymm (Finset.sum_le_sum hterm) hge) h hh
    rw [hval h y] at heq
    have hzk : ddHalfspaceAffine d h y ≤ 0 := (mem_polyOf_iff_allIneqs.mp hyP).2 h (hS h hh)
    linarith

theorem ddHalfspaceAffine_add_smul {d : ℕ} (h : DDHalfspace) (x v : Fin d → ℝ) (ε : ℝ) :
    ddHalfspaceAffine d h (x + ε • v) = ddHalfspaceAffine d h x + ε * ddHalfspaceLin d h v := by
  simp only [ddHalfspaceAffine_apply, ddHalfspaceLin, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have hm : ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * (ε * v i) =
      ε * ∑ i : Fin d, (h.w.getD i.val 0 : ℝ) * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hm]; ring

theorem extreme_edge_of_new_point {d n : ℕ} {ineqs : List DDHalfspace} {h : DDHalfspace}
    {x : Fin d → ℝ}
    (hx_ext : x ∈ (polyOf d n (ineqs ++ [h])).extremePoints ℝ)
    (hx_not : x ∉ (polyOf d n ineqs).extremePoints ℝ) :
    ddHalfspaceAffine d h x = 0 ∧
      Convex.affineDim (Convex.minimalFace (polyOf d n ineqs) x) = 1 ∧
      ∃ vp vn : Fin d → ℝ,
        vp ∈ (polyOf d n ineqs).extremePoints ℝ ∧
        vn ∈ (polyOf d n ineqs).extremePoints ℝ ∧
        ddHalfspaceAffine d h vp < 0 ∧
        0 < ddHalfspaceAffine d h vn ∧
        Convex.minimalFace (polyOf d n ineqs) x = convexHull ℝ {vp, vn} := by
  classical
  have hxP' : x ∈ polyOf d n (ineqs ++ [h]) := hx_ext.1
  obtain ⟨hxP, hxh_le⟩ := mem_polyOf_append_singleton.mp hxP'
  have hx_h0 : ddHalfspaceAffine d h x = 0 := by
    by_contra hne
    have hx_lt : ddHalfspaceAffine d h x < 0 := lt_of_le_of_ne hxh_le hne
    apply hx_not
    refine ⟨hxP, fun y hy z hz hyz ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hyz
    let x0 := a • y + b • z
    let dMax := max |ddHalfspaceAffine d h y - ddHalfspaceAffine d h x0|
      |ddHalfspaceAffine d h z - ddHalfspaceAffine d h x0| + 1
    let s : ℝ := min (1 / 2) ((-ddHalfspaceAffine d h x0) / dMax)
    have hx0_lt : ddHalfspaceAffine d h x0 < 0 := hx_lt
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (neg_pos.mpr hx0_lt) (by positivity))
    have hs_le1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let y' : Fin d → ℝ := (1 - s) • x0 + s • y
    let z' : Fin d → ℝ := (1 - s) • x0 + s • z
    have hxy' : ddHalfspaceAffine d h y' ≤ 0 := by
      change ddHalfspaceAffine d h ((1 - s) • x0 + s • y) ≤ 0
      rw [ddHalfspaceAffine_convex_combo h (sub_add_cancel 1 s)]
      have h1 : ddHalfspaceAffine d h y - ddHalfspaceAffine d h x0 ≤ dMax :=
        (le_abs_self _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
      have h2 : s * dMax ≤ -ddHalfspaceAffine d h x0 :=
        (le_div_iff₀ (by positivity : 0 < dMax)).mp (min_le_right _ _)
      nlinarith
    have hxz' : ddHalfspaceAffine d h z' ≤ 0 := by
      change ddHalfspaceAffine d h ((1 - s) • x0 + s • z) ≤ 0
      rw [ddHalfspaceAffine_convex_combo h (sub_add_cancel 1 s)]
      have h1 : ddHalfspaceAffine d h z - ddHalfspaceAffine d h x0 ≤ dMax :=
        (le_abs_self _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
      have h2 : s * dMax ≤ -ddHalfspaceAffine d h x0 :=
        (le_div_iff₀ (by positivity : 0 < dMax)).mp (min_le_right _ _)
      nlinarith
    have hy'P : y' ∈ polyOf d n (ineqs ++ [h]) := mem_polyOf_append_singleton.mpr
      ⟨(polyOf_convex d n ineqs) hxP hy (sub_nonneg.mpr hs_le1) hs_pos.le (sub_add_cancel 1 s),
        hxy'⟩
    have hz'P : z' ∈ polyOf d n (ineqs ++ [h]) := mem_polyOf_append_singleton.mpr
      ⟨(polyOf_convex d n ineqs) hxP hz (sub_nonneg.mpr hs_le1) hs_pos.le (sub_add_cancel 1 s),
        hxz'⟩
    have hseg' : x0 ∈ openSegment ℝ y' z' := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext i
      simp only [y', z', x0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * ((1 - s) * (a * y i + b * z i) + s * y i) +
              b * ((1 - s) * (a * y i + b * z i) + s * z i)
          = (a + b) * ((1 - s) * (a * y i + b * z i)) + s * (a * y i + b * z i) := by ring
        _ = (1 - s + s) * (a * y i + b * z i) := by rw [hab]; ring
        _ = a * y i + b * z i := by ring
    have hy'eq := ((mem_extremePoints.mp hx_ext).2 y' hy'P z' hz'P hseg').1
    ext i
    have hi : (1 - s) * x0 i + s * y i = x0 i := congrFun hy'eq i
    have h0 : s * (y i - x0 i) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hs0 | hdiff0
    · exact False.elim (hs_pos.ne' hs0)
    · exact eq_of_sub_eq_zero hdiff0
  refine ⟨hx_h0, ?_⟩
  let Q := Convex.minimalFace (polyOf d n ineqs) x
  have hQface : Convex.IsFace (polyOf d n ineqs) Q :=
    Convex.isFace_minimalFace (polyOf_isPolytope d n ineqs) hxP
  have hxQint : x ∈ intrinsicInterior ℝ Q :=
    Convex.mem_intrinsicInterior_minimalFace (polyOf_isPolytope d n ineqs) hxP
  have hQpoly : Convex.IsPolytope Q := (polyOf_isPolytope d n ineqs).of_isFace hQface
  have hQdim_pos : 1 ≤ Convex.affineDim Q := by
    by_contra hlt
    have h0 : Convex.affineDim Q = 0 := by omega
    exact hx_not
      ((Convex.affineDim_minimalFace_eq_zero_iff (polyOf_isPolytope d n ineqs) hxP).mp h0)
  have hQdim_le : Convex.affineDim Q ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ Convex.affineDim Q := by omega
    rw [Convex.affineDim_def] at h2
    let L : vectorSpan ℝ Q →ₗ[ℝ] ℝ := (ddHalfspaceLin d h).domRestrict (vectorSpan ℝ Q)
    have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker L) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hrange : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range L)
      have hdom : Module.finrank ℝ (vectorSpan ℝ Q) =
          Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) := hrn.symm
      omega
    obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (by omega : 0 < Module.finrank ℝ (LinearMap.ker L))
    have hv1_ne : (v.1 : Fin d → ℝ) ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext (Subtype.ext h0))
    have hv_dir : (v.1 : Fin d → ℝ) ∈ (affineSpan ℝ Q).direction := by
      rw [direction_affineSpan]; exact v.1.2
    have hv_ker : ddHalfspaceLin d h (v.1 : Fin d → ℝ) = 0 := LinearMap.mem_ker.mp v.2
    have hev_pos := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxQint hv_dir
    have hev_neg := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxQint
      ((affineSpan ℝ Q).direction.neg_mem hv_dir)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hev_pos.and hev_neg)
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := by positivity
    have hpm := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
    have hp : x + ε • (v.1 : Fin d → ℝ) ∈ Q := hpm.1
    have hm : x + ε • -(v.1 : Fin d → ℝ) ∈ Q := hpm.2
    have hxpe : x + (ε • (v.1 : Fin d → ℝ)) ∈ polyOf d n (ineqs ++ [h]) := by
      refine mem_polyOf_append_singleton.mpr ⟨hQface.subset hp, ?_⟩
      rw [ddHalfspaceAffine_add_smul, hx_h0, hv_ker, mul_zero, add_zero]
    have hxme : x + (-ε • (v.1 : Fin d → ℝ)) ∈ polyOf d n (ineqs ++ [h]) := by
      refine mem_polyOf_append_singleton.mpr ⟨hQface.subset ?_, ?_⟩
      · simpa [smul_neg, ← neg_smul] using hm
      · rw [ddHalfspaceAffine_add_smul, hx_h0, hv_ker, mul_zero, add_zero]
    have hseg : x ∈ openSegment ℝ (x + (ε • (v.1 : Fin d → ℝ)))
        (x + (-ε • (v.1 : Fin d → ℝ))) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have heq := ((mem_extremePoints.mp hx_ext).2 _ hxpe _ hxme hseg).1
    have hsm : ε • (v.1 : Fin d → ℝ) = 0 := by
      have := congrArg (· - x) heq
      simpa [add_sub_cancel_left, sub_self] using this
    rcases smul_eq_zero.mp hsm with h0 | hv0
    · exact hε_pos.ne' h0
    · exact hv1_ne hv0
  have hQdim : Convex.affineDim Q = 1 := le_antisymm hQdim_le hQdim_pos
  refine ⟨hQdim, ?_⟩
  have hnot_le : ∃ q ∈ Q.extremePoints ℝ, 0 < ddHalfspaceAffine d h q := by
    by_contra hall
    push Not at hall
    have hQle : ∀ y ∈ Q, ddHalfspaceAffine d h y ≤ 0 := by
      intro y hy
      rw [hQpoly.convexHull_extremePoints] at hy
      have hconv : Convex ℝ {z : Fin d → ℝ | ddHalfspaceAffine d h z ≤ 0} := by
        intro u hu w hw a b ha hb hab
        change ddHalfspaceAffine d h (a • u + b • w) ≤ 0
        rw [ddHalfspaceAffine_convex_combo h hab]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu)
          (mul_nonpos_of_nonneg_of_nonpos hb hw)
      exact convexHull_min (fun q hq ↦ hall q hq) hconv hy
    have hQeq0 : ∀ y ∈ Q, ddHalfspaceAffine d h y = 0 := by
      intro y hy
      refine le_antisymm (hQle y hy) ?_
      have hdir : y - x ∈ (affineSpan ℝ Q).direction :=
        direction_affineSpan ℝ Q ▸ vsub_mem_vectorSpan ℝ hy (intrinsicInterior_subset hxQint)
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxQint
        ((affineSpan ℝ Q).direction.neg_mem hdir)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      let ε : ℝ := min 1 (δ / 2)
      have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
      have hmem : x + ε • -(y - x) ∈ Q := by
        apply hδ
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
        exact (min_le_right 1 (δ / 2)).trans_lt (by linarith)
      have hle_m := hQle _ hmem
      have haff : ddHalfspaceAffine d h (x + ε • -(y - x)) =
          ddHalfspaceAffine d h x - ε * (ddHalfspaceAffine d h y - ddHalfspaceAffine d h x) := by
        rw [ddHalfspaceAffine_add_smul, map_neg, ddHalfspaceAffine_sub]
        ring
      rw [haff, hx_h0, sub_zero, zero_sub] at hle_m
      have hprod : 0 ≤ ε * ddHalfspaceAffine d h y := neg_nonpos.mp hle_m
      exact nonneg_of_mul_nonneg_right hprod hε_pos
    have hQsub : Q ⊆ polyOf d n (ineqs ++ [h]) := fun z hz ↦
      mem_polyOf_append_singleton.mpr ⟨hQface.subset hz, (hQeq0 z hz).le⟩
    have hsubsing : Q.Subsingleton := by
      intro u hu w hw
      have hxu : u = x := by
        by_contra hne
        have hdir : u - x ∈ (affineSpan ℝ Q).direction :=
          direction_affineSpan ℝ Q ▸ vsub_mem_vectorSpan ℝ hu (intrinsicInterior_subset hxQint)
        have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxQint
          ((affineSpan ℝ Q).direction.neg_mem hdir)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        let ε : ℝ := min (1 / 2) (δ / 2)
        have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let u' : Fin d → ℝ := x + ε • (u - x)
        let v' : Fin d → ℝ := x + ε • -(u - x)
        have hv'mem : v' ∈ Q := by
          apply hδ
          rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
          exact (min_le_right (1 / 2) (δ / 2)).trans_lt (by linarith)
        have hu'mem : u' ∈ Q := by
          have : u' = (1 - ε) • x + ε • u := by
            ext i; simp only [u', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [this]
          exact hQface.convex (polyOf_convex d n ineqs) (intrinsicInterior_subset hxQint) hu
            (sub_nonneg.mpr hε_lt.le) hε_pos.le (sub_add_cancel 1 ε)
        have hseg : x ∈ openSegment ℝ u' v' := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by ext i; simp [u', v']; ring⟩
        have heq := ((mem_extremePoints.mp hx_ext).2 u' (hQsub hu'mem) v' (hQsub hv'mem) hseg).1
        have hsm : ε • (u - x) = 0 := by
          have := congrArg (· - x) heq
          simpa [u', add_sub_cancel_left, sub_self] using this
        rcases smul_eq_zero.mp hsm with h0 | hu0
        · exact hε_pos.ne' h0
        · exact hne (sub_eq_zero.mp hu0)
      have hxw : w = x := by
        by_contra hne
        have hdir : w - x ∈ (affineSpan ℝ Q).direction :=
          direction_affineSpan ℝ Q ▸ vsub_mem_vectorSpan ℝ hw (intrinsicInterior_subset hxQint)
        have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxQint
          ((affineSpan ℝ Q).direction.neg_mem hdir)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
        let ε : ℝ := min (1 / 2) (δ / 2)
        have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
        have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let w' : Fin d → ℝ := x + ε • (w - x)
        let v' : Fin d → ℝ := x + ε • -(w - x)
        have hv'mem : v' ∈ Q := by
          apply hδ
          rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
          exact (min_le_right (1 / 2) (δ / 2)).trans_lt (by linarith)
        have hw'mem : w' ∈ Q := by
          have : w' = (1 - ε) • x + ε • w := by
            ext i; simp only [w', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
          rw [this]
          exact hQface.convex (polyOf_convex d n ineqs) (intrinsicInterior_subset hxQint) hw
            (sub_nonneg.mpr hε_lt.le) hε_pos.le (sub_add_cancel 1 ε)
        have hseg : x ∈ openSegment ℝ w' v' := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by ext i; simp [w', v']; ring⟩
        have heq := ((mem_extremePoints.mp hx_ext).2 w' (hQsub hw'mem) v' (hQsub hv'mem) hseg).1
        have hsm : ε • (w - x) = 0 := by
          have := congrArg (· - x) heq
          simpa [w', add_sub_cancel_left, sub_self] using this
        rcases smul_eq_zero.mp hsm with h0 | hw0
        · exact hε_pos.ne' h0
        · exact hne (sub_eq_zero.mp hw0)
      rw [hxu, hxw]
    have h0 := (Convex.affineDim_eq_zero_iff_subsingleton (P := Q)).mpr hsubsing
    omega
  have hnot_ge : ∃ p ∈ Q.extremePoints ℝ, ddHalfspaceAffine d h p < 0 := by
    obtain ⟨q, hqQext, hq_pos⟩ := hnot_le
    by_contra hall
    push Not at hall
    have hQge : ∀ y ∈ Q, 0 ≤ ddHalfspaceAffine d h y := by
      intro y hy
      rw [hQpoly.convexHull_extremePoints] at hy
      have hconv : Convex ℝ {z : Fin d → ℝ | 0 ≤ ddHalfspaceAffine d h z} := by
        intro u hu w hw a b ha hb hab
        change 0 ≤ ddHalfspaceAffine d h (a • u + b • w)
        rw [ddHalfspaceAffine_convex_combo h hab]
        exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hw)
      exact convexHull_min (fun p hp ↦ hall p hp) hconv hy
    have hdir : q - x ∈ (affineSpan ℝ Q).direction :=
      direction_affineSpan ℝ Q ▸
        vsub_mem_vectorSpan ℝ hqQext.1 (intrinsicInterior_subset hxQint)
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hxQint
      ((affineSpan ℝ Q).direction.neg_mem hdir)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let ε : ℝ := min 1 (δ / 2)
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hmem : x + ε • -(q - x) ∈ Q := by
      apply hδ
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right 1 (δ / 2)).trans_lt (by linarith)
    have hge_m := hQge _ hmem
    have haff : ddHalfspaceAffine d h (x + ε • -(q - x)) =
        ddHalfspaceAffine d h x - ε * (ddHalfspaceAffine d h q - ddHalfspaceAffine d h x) := by
      rw [ddHalfspaceAffine_add_smul, map_neg, ddHalfspaceAffine_sub]
      ring
    rw [haff, hx_h0, sub_zero, zero_sub] at hge_m
    have hle_prod : ε * ddHalfspaceAffine d h q ≤ 0 := neg_nonneg.mp hge_m
    have hpos_prod : 0 < ε * ddHalfspaceAffine d h q := mul_pos hε_pos hq_pos
    linarith
  obtain ⟨vp, hvpQ, hvp_lt⟩ := hnot_ge
  obtain ⟨vn, hvnQ, hvn_gt⟩ := hnot_le
  rw [hQface.extremePoints_eq] at hvpQ hvnQ
  have hvp_ext : vp ∈ (polyOf d n ineqs).extremePoints ℝ := hvpQ.1
  have hvn_ext : vn ∈ (polyOf d n ineqs).extremePoints ℝ := hvnQ.1
  have hvp_mem : vp ∈ Q := hvpQ.2
  have hvn_mem : vn ∈ Q := hvnQ.2
  have hvp_ne_vn : vp ≠ vn := fun heq ↦ by rw [heq] at hvp_lt; linarith
  refine ⟨vp, vn, hvp_ext, hvn_ext, hvp_lt, hvn_gt, ?_⟩
  have hline_dir : Submodule.span ℝ {vn - vp} = vectorSpan ℝ Q := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact vsub_mem_vectorSpan ℝ hvn_mem hvp_mem
    · rw [← Convex.affineDim_def, hQdim, finrank_span_singleton (sub_ne_zero.mpr hvp_ne_vn.symm)]
  refine Set.Subset.antisymm ?_ (convexHull_min (fun z hz ↦ by
    rcases hz with rfl | rfl <;> assumption) (hQface.convex (polyOf_convex d n ineqs)))
  intro z hzQ
  have hz_dir : z - vp ∈ Submodule.span ℝ {vn - vp} := by
    rw [hline_dir]
    exact vsub_mem_vectorSpan ℝ hzQ hvp_mem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hz_dir
  have hz_eq : z = (1 - t) • vp + t • vn := by
    have : z - vp = t • (vn - vp) := ht.symm
    ext i; have := congrFun this i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at this ⊢; linarith
  have ht0 : 0 ≤ t := by
    by_contra hlt
    push Not at hlt
    have hvp_seg : vp ∈ openSegment ℝ z vn := by
      refine ⟨1 / (1 - t), (-t) / (1 - t), div_pos one_pos (by linarith),
        div_pos (by linarith) (by linarith), ?_, ?_⟩
      · have hne0 : (1 - t : ℝ) ≠ 0 := by linarith
        field_simp [hne0]; ring
      · ext i
        simp only [hz_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hne0 : (1 - t : ℝ) ≠ 0 := by linarith
        field_simp [hne0]; ring
    have heq := ((mem_extremePoints.mp hvp_ext).2 z (hQface.subset hzQ) vn (hQface.subset hvn_mem)
      hvp_seg).2
    exact hvp_ne_vn heq.symm
  have ht1 : t ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hvn_seg : vn ∈ openSegment ℝ vp z := by
      refine ⟨(t - 1) / t, 1 / t, div_pos (by linarith) (by linarith),
        div_pos one_pos (by linarith), ?_, ?_⟩
      · have hne0 : (t : ℝ) ≠ 0 := by linarith
        field_simp [hne0]; ring
      · ext i
        simp only [hz_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hne0 : (t : ℝ) ≠ 0 := by linarith
        field_simp [hne0]; ring
    have heq := ((mem_extremePoints.mp hvn_ext).2 vp (hQface.subset hvp_mem) z (hQface.subset hzQ)
      hvn_seg).1
    exact hvp_ne_vn heq
  rw [hz_eq]
  exact convex_convexHull ℝ {vp, vn} (subset_convexHull ℝ {vp, vn} (by simp))
    (subset_convexHull ℝ {vp, vn} (by simp)) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Append law for `ddRunAux`, enabling chunked `decide` verification. -/
theorem ddRunAux_append (d idx : ℕ) (verts : List DDVert) (hs1 hs2 : List DDHalfspace) :
    ddRunAux d idx verts (hs1 ++ hs2) =
      ddRunAux d (idx + hs1.length) (ddRunAux d idx verts hs1) hs2 := by
  induction hs1 generalizing idx verts with
  | nil => simp [ddRunAux]
  | cons h hs ih =>
    simp only [List.cons_append, ddRunAux, List.length_cons]
    rw [ih (idx + 1) (ddStepOpt d idx h verts), Nat.add_right_comm]
    simp [Nat.add_assoc]

end DoubleDescription

end Papers.arxiv_2506_10758
