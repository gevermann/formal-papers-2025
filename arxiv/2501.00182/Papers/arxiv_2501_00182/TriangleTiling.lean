module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-Dimensional Equilateral Triangle Tiling and Dilation Admissibility

This module formalizes the two-dimensional equilateral triangle tiling, piecewise-linear
expanding map, and dilation admissibility criterion (`Λ = 4 + 3m`) from Section 3 (Part 1) of
Irina Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase space*
(`arXiv:2501.00182`). All proofs rely exclusively on standard Lean axioms.

## Main declarations

* `triHeight`, `triThirdHeight`: Altitude `H = √3` and one-third altitude `h = √3 / 3` of the
  side-2 equilateral triangle tiling.
* `TriKind`, `TriIndex`, `triCenterUp`, `triCenterDown`, `triCenter`, `triCenterY`, `triTile`,
  `triInterior`: Upward and downward equilateral triangles partitioning `ℝ × ℝ`, with boundary
  ownership matching the source convention (upward triangles include sides except their two lower
  vertices; downward triangles are open).
* `locateTri`, `tileCenter2D`, `mem_triTile_locateTri`, `eq_locateTri_of_mem_triTile`,
  `triTile_pairwiseDisjoint`, `iUnion_triTile_eq_univ`: Constructive tile lookup and proof that
  the triangles partition `ℝ × ℝ`.
* `triMap`, `triVertices`, `isTriGridVertex`, `triInterior_subset_or_disjoint_dilated`,
  `triMap_preserves_tiling_iff`, `triMap_expanding_preserves_tiling_iff`,
  `triMap_dilates_vertices_of_mod_three`: Expanding map `x ↦ c(x) + Λ (x - c(x))`, open-tile
  partition alignment iff `Λ = 4 + 3m` (`m ∈ ℤ`, and `m ∈ ℕ` when `1 < Λ`), and vertex grid
  preservation.

## Source correspondence

* Section 3 (paragraph 1): `triHeight`, `triThirdHeight`, `TriKind`, `triCenterUp`,
  `triCenterDown`, `triTile`, `triTile_pairwiseDisjoint`, `iUnion_triTile_eq_univ`.
* Section 3 (equation `(5)` and dilation admissibility paragraph): `triMap`,
  `triInterior_subset_or_disjoint_dilated`, `triMap_preserves_tiling_iff`,
  `triMap_expanding_preserves_tiling_iff`, `triMap_dilates_vertices_of_mod_three`.
  See `TriangleTransfer.lean` for the `Λ = 4` transfer matrix `E`, `TriangleMeasure.lean` for
  uniform-measure invariance for all `Λ = 4 + 3m`, and `TriangleEvolution.lean` for spatial
  pushforward.
-/

public section

namespace Papers.arxiv_2501_00182

/-! ### 1. Equilateral Triangle Dimensions and Centers -/

/-- Altitude `H = √3` of an equilateral triangle of side length `2`. -/
noncomputable def triHeight : ℝ := Real.sqrt 3

/-- One-third altitude `h = √3 / 3` of an equilateral triangle of side length `2`. -/
noncomputable def triThirdHeight : ℝ := Real.sqrt 3 / 3

theorem triHeight_def : triHeight = Real.sqrt 3 := by dsimp [triHeight]
theorem triThirdHeight_def : triThirdHeight = Real.sqrt 3 / 3 := by dsimp [triThirdHeight]

@[simp] theorem three_mul_triThirdHeight : 3 * triThirdHeight = triHeight := by
  rw [triHeight_def, triThirdHeight_def]; ring

theorem triThirdHeight_pos : 0 < triThirdHeight := by rw [triThirdHeight_def]; positivity
theorem triThirdHeight_ne_zero : triThirdHeight ≠ 0 := triThirdHeight_pos.ne'
theorem triThirdHeight_sq : triThirdHeight ^ 2 = 1 / 3 := by
  rw [triThirdHeight_def]; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt 3 / 3) ^ 2 = Real.sqrt 3 ^ 2 / 9 := by ring
    _ = 3 / 9 := by rw [hsq]
    _ = 1 / 3 := by norm_num
theorem triHeight_sq : triHeight ^ 2 = 3 := by rw [triHeight_def]; exact Real.sq_sqrt (by norm_num)

/-- Orientation of a triangle in the regular triangulation of `ℝ × ℝ`:
`up` denotes the first type (apex above the horizontal side) and `down` denotes the second
type (apex below the horizontal side). -/
inductive TriKind
  | up
  | down
  deriving DecidableEq, Repr

/-- Index `(kind, p, q)` identifying a unique triangle in the tiling. -/
abbrev TriIndex := TriKind × ℤ × ℤ

/-- Convert a triangle orientation to `Fin 2` (`up ↦ 0`, `down ↦ 1`). -/
def triKindToFin : TriKind → Fin 2
  | .up => 0
  | .down => 1

/-- Convert a `Fin 2` component index back to a triangle orientation (`0 ↦ up`, `1 ↦ down`). -/
def finToTriKind : Fin 2 → TriKind
  | 0 => .up
  | 1 => .down

@[simp] theorem triKindToFin_up : triKindToFin .up = 0 := by dsimp [triKindToFin]
@[simp] theorem triKindToFin_down : triKindToFin .down = 1 := by dsimp [triKindToFin]
@[simp] theorem finToTriKind_zero : finToTriKind 0 = .up := by dsimp [finToTriKind]
@[simp] theorem finToTriKind_one : finToTriKind 1 = .down := by dsimp [finToTriKind]
@[simp] theorem finToTriKind_triKindToFin (k : TriKind) : finToTriKind (triKindToFin k) = k := by
  cases k <;> rfl
@[simp] theorem triKindToFin_finToTriKind (i : Fin 2) : triKindToFin (finToTriKind i) = i := by
  fin_cases i <;> rfl

/-- Center `(p, (if Even p then h else -2h) + 6qh)` of an upward (`TriKind.up`) triangle,
matching `(2n, h + 6lh)` and `(2n + 1, -2h + 6lh)`. -/
noncomputable def triCenterUp (p q : ℤ) : ℝ × ℝ :=
  ((p : ℝ), (if Even p then triThirdHeight else -2 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight)

/-- Center `(p, (if Even p then -h else 2h) + 6qh)` of a downward (`TriKind.down`) triangle,
matching `(2n, -h + 6lh)` and `(2n + 1, 2h + 6lh)`. -/
noncomputable def triCenterDown (p q : ℤ) : ℝ × ℝ :=
  ((p : ℝ), (if Even p then -triThirdHeight else 2 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight)

/-- Center of the grid triangle indexed by `idx : TriIndex`. -/
noncomputable def triCenter : TriIndex → ℝ × ℝ
  | (.up, p, q) => triCenterUp p q
  | (.down, p, q) => triCenterDown p q

theorem triCenterUp_def (p q : ℤ) : triCenterUp p q =
    ((p : ℝ),
      (if Even p then triThirdHeight else -2 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight) := by
  dsimp [triCenterUp]

theorem triCenterDown_def (p q : ℤ) : triCenterDown p q =
    ((p : ℝ),
      (if Even p then -triThirdHeight else 2 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight) := by
  dsimp [triCenterDown]

@[simp] theorem triCenter_up (p q : ℤ) : triCenter (.up, p, q) = triCenterUp p q := by
  dsimp [triCenter]
@[simp] theorem triCenter_down (p q : ℤ) : triCenter (.down, p, q) = triCenterDown p q := by
  dsimp [triCenter]
@[simp] theorem triCenterUp_fst (p q : ℤ) : (triCenterUp p q).1 = p := by
  dsimp [triCenterUp]
@[simp] theorem triCenterUp_snd (p q : ℤ) : (triCenterUp p q).2 =
    (if Even p then triThirdHeight else -2 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight := by
  dsimp [triCenterUp]
@[simp] theorem triCenterDown_fst (p q : ℤ) : (triCenterDown p q).1 = p := by
  dsimp [triCenterDown]
@[simp] theorem triCenterDown_snd (p q : ℤ) : (triCenterDown p q).2 =
    (if Even p then -triThirdHeight else 2 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight := by
  dsimp [triCenterDown]

/-- Tile subset `Ω_idx ⊆ ℝ × ℝ` with the exact boundary rule of Section 3:
* `up` triangles include their three sides except the two lower vertices `(c₁ ± 1, c₂ - h)`;
* `down` triangles are open (exclude all three sides). -/
def triTile (idx : TriIndex) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ |
    let c : ℝ × ℝ := triCenter idx
    let u₁ := x.1 - c.1
    let u₂ := x.2 - c.2
    match idx.1 with
    | .up =>
      -triThirdHeight ≤ u₂ ∧
      u₂ - 3 * triThirdHeight * u₁ ≤ 2 * triThirdHeight ∧
      u₂ + 3 * triThirdHeight * u₁ ≤ 2 * triThirdHeight ∧
      (u₁, u₂) ≠ (-1, -triThirdHeight) ∧
      (u₁, u₂) ≠ (1, -triThirdHeight)
    | .down =>
      u₂ < triThirdHeight ∧
      -2 * triThirdHeight < u₂ + 3 * triThirdHeight * u₁ ∧
      -2 * triThirdHeight < u₂ - 3 * triThirdHeight * u₁}

/-- Open interior of the grid triangle `triTile idx`. -/
def triInterior (idx : TriIndex) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ |
    let c : ℝ × ℝ := triCenter idx
    let u₁ := x.1 - c.1
    let u₂ := x.2 - c.2
    match idx.1 with
    | .up =>
      -triThirdHeight < u₂ ∧
      u₂ - 3 * triThirdHeight * u₁ < 2 * triThirdHeight ∧
      u₂ + 3 * triThirdHeight * u₁ < 2 * triThirdHeight
    | .down =>
      u₂ < triThirdHeight ∧
      -2 * triThirdHeight < u₂ + 3 * triThirdHeight * u₁ ∧
      -2 * triThirdHeight < u₂ - 3 * triThirdHeight * u₁}

theorem mem_triInterior_up (p q : ℤ) (x : ℝ × ℝ) : x ∈ triInterior (.up, p, q) ↔
    let c := triCenter (.up, p, q); -triThirdHeight < x.2 - c.2 ∧
      (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight ∧
      (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight := by
  dsimp [triInterior]; rfl

theorem mem_triInterior_down (p q : ℤ) (x : ℝ × ℝ) : x ∈ triInterior (.down, p, q) ↔
    let c := triCenter (.down, p, q); x.2 - c.2 < triThirdHeight ∧
      -2 * triThirdHeight < (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) ∧
      -2 * triThirdHeight < (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) := by
  dsimp [triInterior]; rfl

theorem mem_triTile_up (p q : ℤ) (x : ℝ × ℝ) : x ∈ triTile (.up, p, q) ↔
    let c := triCenter (.up, p, q); -triThirdHeight ≤ x.2 - c.2 ∧
      (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) ≤ 2 * triThirdHeight ∧
      (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) ≤ 2 * triThirdHeight ∧
      (x.1 - c.1, x.2 - c.2) ≠ (-1, -triThirdHeight) ∧
      (x.1 - c.1, x.2 - c.2) ≠ (1, -triThirdHeight) := by
  dsimp [triTile]; rfl

theorem mem_triTile_down_eq_interior (p q : ℤ) :
    triTile (.down, p, q) = triInterior (.down, p, q) := by
  ext x; dsimp [triTile, triInterior]; rfl

theorem triInterior_subset_triTile (idx : TriIndex) : triInterior idx ⊆ triTile idx := by
  intro x hx
  rcases idx with ⟨k, p, q⟩
  cases k
  · dsimp [triInterior, triTile] at hx ⊢
    rcases hx with ⟨h1, h2, h3⟩
    refine ⟨h1.le, h2.le, h3.le, ?_, ?_⟩
    · intro h
      have : x.2 - (triCenter (.up, p, q)).2 = -triThirdHeight := congrArg Prod.snd h
      linarith
    · intro h
      have : x.2 - (triCenter (.up, p, q)).2 = -triThirdHeight := congrArg Prod.snd h
      linarith
  · exact hx

private lemma mem_triTile_up_iff {x : ℝ × ℝ} {p q : ℤ} :
    x ∈ triTile (.up, p, q) ↔
      let u₁ := x.1 - (p : ℝ);
      let v₂ := x.2 / triThirdHeight - ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ));
      -1 ≤ v₂ ∧ v₂ - 3 * u₁ ≤ 2 ∧ v₂ + 3 * u₁ ≤ 2 ∧
        (u₁, v₂) ≠ (-1, -1) ∧ (u₁, v₂) ≠ (1, -1) := by
  have hh : 0 < triThirdHeight := triThirdHeight_pos
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  dsimp [triTile]
  simp only [triCenter_up, triCenterUp_fst, triCenterUp_snd]
  have hy : x.2 - ((if Even p then triThirdHeight else -2 * triThirdHeight) +
      6 * (q : ℝ) * triThirdHeight) =
      (x.2 / triThirdHeight - ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ))) *
        triThirdHeight := by
    split_ifs <;> field_simp [hne]
  rw [hy]
  set u₁ := x.1 - (p : ℝ)
  set v₂ := x.2 / triThirdHeight - ((if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ))
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · intro h
      apply h4
      rcases Prod.mk.inj h with ⟨hu, hv⟩
      exact Prod.ext hu (by simp [hv])
    · intro h
      apply h5
      rcases Prod.mk.inj h with ⟨hu, hv⟩
      exact Prod.ext hu (by simp [hv])
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · intro h
      apply h4
      rcases Prod.mk.inj h with ⟨hu, hv⟩
      have hv' : v₂ = -1 := mul_right_cancel₀ hne (by linarith)
      exact Prod.ext hu hv'
    · intro h
      apply h5
      rcases Prod.mk.inj h with ⟨hu, hv⟩
      have hv' : v₂ = -1 := mul_right_cancel₀ hne (by linarith)
      exact Prod.ext hu hv'

private lemma mem_triTile_down_iff {x : ℝ × ℝ} {p q : ℤ} :
    x ∈ triTile (.down, p, q) ↔
      let u₁ := x.1 - (p : ℝ);
      let v₂ := x.2 / triThirdHeight - ((if Even p then (-1 : ℝ) else 2) + 6 * (q : ℝ));
      v₂ < 1 ∧ -2 < v₂ + 3 * u₁ ∧ -2 < v₂ - 3 * u₁ := by
  have hh : 0 < triThirdHeight := triThirdHeight_pos
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  dsimp [triTile]
  simp only [triCenter_down, triCenterDown_fst, triCenterDown_snd]
  have hy : x.2 - ((if Even p then -triThirdHeight else 2 * triThirdHeight) +
      6 * (q : ℝ) * triThirdHeight) =
      (x.2 / triThirdHeight - ((if Even p then (-1 : ℝ) else 2) + 6 * (q : ℝ))) *
        triThirdHeight := by
    split_ifs <;> field_simp [hne]
  rw [hy]
  set u₁ := x.1 - (p : ℝ)
  set v₂ := x.2 / triThirdHeight - ((if Even p then (-1 : ℝ) else 2) + 6 * (q : ℝ))
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem triCenter_mem_triTile (idx : TriIndex) : triCenter idx ∈ triTile idx := by
  rcases idx with ⟨k, p, q⟩
  cases k
  · rw [mem_triTile_up_iff]
    have hy : (triCenter (.up, p, q)).2 / triThirdHeight =
        (if Even p then (1 : ℝ) else -2) + 6 * (q : ℝ) := by
      simp only [triCenter_up, triCenterUp_snd]
      split_ifs <;> field_simp [triThirdHeight_ne_zero]
    rw [hy]
    simp only [triCenter_up, triCenterUp_fst, sub_self]
    norm_num
  · rw [mem_triTile_down_iff]
    have hy : (triCenter (.down, p, q)).2 / triThirdHeight =
        (if Even p then (-1 : ℝ) else 2) + 6 * (q : ℝ) := by
      simp only [triCenter_down, triCenterDown_snd]
      split_ifs <;> field_simp [triThirdHeight_ne_zero]
    rw [hy]
    simp only [triCenter_down, triCenterDown_fst, sub_self]
    norm_num

/-! ### 2. Constructive Tile Lookup and Partition of `ℝ × ℝ` -/

/-- Constructive assignment of the unique triangle index containing `x ∈ ℝ × ℝ`. -/
noncomputable def locateTri (x : ℝ × ℝ) : TriIndex :=
  let X := x.1
  let Y := x.2 / triThirdHeight
  let k := ⌊Y / 3⌋
  let r := Y - 3 * (k : ℝ)
  let q := k / 2
  if Even k then
    let n := ⌊(X + 1) / 2⌋
    if X = 2 * (n : ℝ) - 1 then
      if r = 0 then (.up, 2 * n - 1, q) else (.down, 2 * n - 1, q)
    else if |X - 2 * (n : ℝ)| ≤ 1 - r / 3 then
      (.up, 2 * n, q)
    else if X < 2 * (n : ℝ) then
      (.down, 2 * n - 1, q)
    else
      (.down, 2 * n + 1, q)
  else
    let n := ⌊X / 2⌋
    if X = 2 * (n : ℝ) then
      if r = 0 then (.up, 2 * n, q) else (.down, 2 * n, q + 1)
    else if |X - (2 * (n : ℝ) + 1)| ≤ 1 - r / 3 then
      (.up, 2 * n + 1, q + 1)
    else if X < 2 * (n : ℝ) + 1 then
      (.down, 2 * n, q + 1)
    else
      (.down, 2 * n + 2, q + 1)

/-- Center `c(x)` of the unique triangle in the tiling containing `x ∈ ℝ × ℝ`. -/
noncomputable def tileCenter2D (x : ℝ × ℝ) : ℝ × ℝ :=
  triCenter (locateTri x)

theorem tileCenter2D_def (x : ℝ × ℝ) : tileCenter2D x = triCenter (locateTri x) := by
  dsimp [tileCenter2D]

private lemma even_two_mul_sub_one_iff (n : ℤ) : ¬ Even (2 * n - 1) := by
  intro h
  rcases h with ⟨m, hm⟩
  omega

private lemma even_two_mul_add_one_iff (n : ℤ) : ¬ Even (2 * n + 1) := by
  intro h
  rcases h with ⟨m, hm⟩
  omega

private lemma two_mul_ediv_two_of_even {k : ℤ} (hk : Even k) : 2 * (k / 2) = k := by
  rcases hk with ⟨m, rfl⟩
  omega

private lemma two_mul_ediv_two_add_one_of_not_even {k : ℤ} (hk : ¬ Even k) :
    2 * (k / 2) + 1 = k := by
  rcases Int.even_or_odd k with he | ⟨m, rfl⟩
  · exact False.elim (hk he)
  · omega

/-- Every point `x ∈ ℝ × ℝ` belongs to the triangle `triTile (locateTri x)`. -/
theorem mem_triTile_locateTri (x : ℝ × ℝ) : x ∈ triTile (locateTri x) := by
  dsimp [locateTri]
  set Y := x.2 / triThirdHeight
  set k := ⌊Y / 3⌋
  set r := Y - 3 * (k : ℝ)
  set q := k / 2
  have hr0 : 0 ≤ r := by
    have := Int.floor_le (Y / 3)
    dsimp [r, k]
    linarith
  have hr3 : r < 3 := by
    have := Int.lt_floor_add_one (Y / 3)
    dsimp [r, k]
    linarith
  split_ifs with hk hxn hr hxabs hxlt hxn2 hr2 hxabs2 hxlt2
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (two_mul_ediv_two_of_even hk).symm
    rw [mem_triTile_up_iff]
    dsimp only
    simp only [even_two_mul_sub_one_iff, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Prod.fst h <;> linarith
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (two_mul_ediv_two_of_even hk).symm
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    rw [mem_triTile_down_iff]
    simp only [even_two_mul_sub_one_iff, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (two_mul_ediv_two_of_even hk).symm
    have hlo : 2 * (⌊(x.1 + 1) / 2⌋ : ℝ) - 1 < x.1 := by
      have := Int.floor_le ((x.1 + 1) / 2)
      linarith [lt_of_le_of_ne (by linarith) (Ne.symm hxn)]
    have hhi : x.1 < 2 * (⌊(x.1 + 1) / 2⌋ : ℝ) + 1 := by
      have := Int.lt_floor_add_one ((x.1 + 1) / 2)
      linarith
    rcases abs_le.mp hxabs with ⟨ha1, ha2⟩
    rw [mem_triTile_up_iff]
    dsimp only
    simp only [even_two_mul, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Prod.fst h <;> linarith
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (two_mul_ediv_two_of_even hk).symm
    have hlo : 2 * (⌊(x.1 + 1) / 2⌋ : ℝ) - 1 < x.1 := by
      have := Int.floor_le ((x.1 + 1) / 2)
      linarith [lt_of_le_of_ne (by linarith) (Ne.symm hxn)]
    have habs : 1 - r / 3 < -(x.1 - 2 * (⌊(x.1 + 1) / 2⌋ : ℝ)) := by
      rw [abs_of_neg (by linarith)] at hxabs
      linarith
    rw [mem_triTile_down_iff]
    simp only [even_two_mul_sub_one_iff, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast (two_mul_ediv_two_of_even hk).symm
    have hhi : x.1 < 2 * (⌊(x.1 + 1) / 2⌋ : ℝ) + 1 := by
      have := Int.lt_floor_add_one ((x.1 + 1) / 2)
      linarith
    have habs : 1 - r / 3 < x.1 - 2 * (⌊(x.1 + 1) / 2⌋ : ℝ) := by
      rw [abs_of_nonneg (by linarith)] at hxabs
      linarith
    rw [mem_triTile_down_iff]
    simp only [even_two_mul_add_one_iff, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) + 1 := by
      exact_mod_cast (two_mul_ediv_two_add_one_of_not_even hk).symm
    rw [mem_triTile_up_iff]
    dsimp only
    simp only [even_two_mul, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Prod.fst h <;> linarith
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) + 1 := by
      exact_mod_cast (two_mul_ediv_two_add_one_of_not_even hk).symm
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr2)
    rw [mem_triTile_down_iff]
    simp only [even_two_mul, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) + 1 := by
      exact_mod_cast (two_mul_ediv_two_add_one_of_not_even hk).symm
    have hlo : 2 * (⌊x.1 / 2⌋ : ℝ) < x.1 := by
      have := Int.floor_le (x.1 / 2)
      linarith [lt_of_le_of_ne (by linarith) (Ne.symm hxn2)]
    have hhi : x.1 < 2 * (⌊x.1 / 2⌋ : ℝ) + 2 := by
      have := Int.lt_floor_add_one (x.1 / 2)
      linarith
    rcases abs_le.mp hxabs2 with ⟨ha1, ha2⟩
    rw [mem_triTile_up_iff]
    dsimp only
    simp only [even_two_mul_add_one_iff, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one]
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Prod.fst h <;> linarith
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) + 1 := by
      exact_mod_cast (two_mul_ediv_two_add_one_of_not_even hk).symm
    have hlo : 2 * (⌊x.1 / 2⌋ : ℝ) < x.1 := by
      have := Int.floor_le (x.1 / 2)
      linarith [lt_of_le_of_ne (by linarith) (Ne.symm hxn2)]
    have habs : 1 - r / 3 < -(x.1 - (2 * (⌊x.1 / 2⌋ : ℝ) + 1)) := by
      rw [abs_of_neg (by linarith)] at hxabs2
      linarith
    rw [mem_triTile_down_iff]
    simp only [even_two_mul, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hk_eq : (k : ℝ) = 2 * (q : ℝ) + 1 := by
      exact_mod_cast (two_mul_ediv_two_add_one_of_not_even hk).symm
    have hhi : x.1 < 2 * (⌊x.1 / 2⌋ : ℝ) + 2 := by
      have := Int.lt_floor_add_one (x.1 / 2)
      linarith
    have habs : 1 - r / 3 < x.1 - (2 * (⌊x.1 / 2⌋ : ℝ) + 1) := by
      rw [abs_of_nonneg (by linarith)] at hxabs2
      linarith
    rw [mem_triTile_down_iff]
    have hev : Even (2 * ⌊x.1 / 2⌋ + 2) := ⟨⌊x.1 / 2⌋ + 1, by ring⟩
    simp only [hev, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Any tile containing `x ∈ ℝ × ℝ` agrees with `locateTri x`. -/
theorem eq_locateTri_of_mem_triTile {x : ℝ × ℝ} {idx : TriIndex} (hx : x ∈ triTile idx) :
    idx = locateTri x := by
  symm
  rcases idx with ⟨kind, p, q⟩
  cases kind
  · rw [mem_triTile_up_iff] at hx
    rcases hx with ⟨h1, h2, h3, hne1, hne2⟩
    by_cases hp : Even p
    · rcases hp with ⟨n, rfl⟩
      rw [← two_mul] at *
      simp only [even_two_mul, ↓reduceIte, Int.cast_mul, Int.cast_ofNat] at h1 h2 h3 hne1 hne2
      set Y := x.2 / triThirdHeight
      have hv2_le : Y - (1 + 6 * (q : ℝ)) ≤ 2 := by linarith
      by_cases hv2_eq : Y - (1 + 6 * (q : ℝ)) = 2
      · have hx_eq : x.1 = 2 * (n : ℝ) := by linarith
        have hk : ⌊Y / 3⌋ = 2 * q + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hn : ⌊x.1 / 2⌋ = n := by
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        have hq : (2 * q + 1) / 2 = q := by omega
        have hr0 : Y - 3 * (2 * (q : ℝ) + 1) = 0 := by linarith
        dsimp [Y] at hk hr0
        dsimp [locateTri]
        rw [hn]
        simp only [hk, even_two_mul_add_one_iff, ↓reduceIte, Int.cast_mul, Int.cast_ofNat,
          hx_eq, hq, Int.cast_add, Int.cast_one, hr0]
      · have hv2_lt : Y - (1 + 6 * (q : ℝ)) < 2 := lt_of_le_of_ne hv2_le hv2_eq
        have hu1_ne1 : x.1 - 2 * (n : ℝ) ≠ -1 := by
          intro hu
          apply hne1
          ext
          · exact hu
          · dsimp; linarith
        have hu1_ne2 : x.1 - 2 * (n : ℝ) ≠ 1 := by
          intro hu
          apply hne2
          ext
          · exact hu
          · dsimp; linarith
        have hx_lt1 : x.1 - 2 * (n : ℝ) < 1 := lt_of_le_of_ne (by linarith) hu1_ne2
        have hx_gt1 : -1 < x.1 - 2 * (n : ℝ) := lt_of_le_of_ne (by linarith) (Ne.symm hu1_ne1)
        have hk : ⌊Y / 3⌋ = 2 * q := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hn : ⌊(x.1 + 1) / 2⌋ = n := by
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        have hq : (2 * q) / 2 = q := by omega
        have hxn : x.1 ≠ 2 * (n : ℝ) - 1 := by linarith
        have habs : |x.1 - 2 * (n : ℝ)| ≤ 1 - (Y - 3 * (2 * (q : ℝ))) / 3 := by
          rw [abs_le]
          constructor <;> linarith
        dsimp [Y] at hk habs
        dsimp [locateTri]
        simp only [hk, even_two_mul, ↓reduceIte, hn, Int.cast_mul, Int.cast_ofNat, hq, hxn, habs]
    · rcases Int.even_or_odd p with he | ⟨n, rfl⟩
      · exact False.elim (hp he)
      simp only [even_two_mul_add_one_iff, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_one] at h1 h2 h3 hne1 hne2
      set Y := x.2 / triThirdHeight
      have hv2_le : Y - (-2 + 6 * (q : ℝ)) ≤ 2 := by linarith
      by_cases hv2_eq : Y - (-2 + 6 * (q : ℝ)) = 2
      · have hx_eq : x.1 = 2 * (n : ℝ) + 1 := by linarith
        have hk : ⌊Y / 3⌋ = 2 * q := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hn : ⌊(x.1 + 1) / 2⌋ = n + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hq : (2 * q) / 2 = q := by omega
        have hxn : x.1 = 2 * ((n + 1 : ℤ) : ℝ) - 1 := by push_cast; linarith
        have hr0 : Y - 3 * (2 * (q : ℝ)) = 0 := by linarith
        dsimp [Y] at hk hr0
        dsimp [locateTri]
        rw [hn]
        simp only [hk, even_two_mul, ↓reduceIte, Int.cast_mul, Int.cast_ofNat, hq, hxn, hr0,
          Prod.mk.injEq, true_and, and_true]
        ring
      · have hv2_lt : Y - (-2 + 6 * (q : ℝ)) < 2 := lt_of_le_of_ne hv2_le hv2_eq
        have hu1_ne1 : x.1 - (2 * (n : ℝ) + 1) ≠ -1 := by
          intro hu
          apply hne1
          ext
          · exact hu
          · dsimp; linarith
        have hu1_ne2 : x.1 - (2 * (n : ℝ) + 1) ≠ 1 := by
          intro hu
          apply hne2
          ext
          · exact hu
          · dsimp; linarith
        have hx_gt : -1 < x.1 - (2 * (n : ℝ) + 1) := lt_of_le_of_ne (by linarith) (Ne.symm hu1_ne1)
        have hx_lt1 : x.1 - (2 * (n : ℝ) + 1) < 1 := lt_of_le_of_ne (by linarith) hu1_ne2
        have hk : ⌊Y / 3⌋ = 2 * q - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hn : ⌊x.1 / 2⌋ = n := by
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        have hq : (2 * q - 1) / 2 = q - 1 := by omega
        have hxn : x.1 ≠ 2 * (n : ℝ) := by linarith
        have habs : |x.1 - (2 * (n : ℝ) + 1)| ≤ 1 - (Y - 3 * ((2 * q - 1 : ℤ) : ℝ)) / 3 := by
          push_cast
          rw [abs_le]
          constructor <;> linarith
        dsimp [Y] at hk habs
        dsimp [locateTri]
        simp only [hk, even_two_mul_sub_one_iff, ↓reduceIte, hn, hq, hxn, habs,
          Prod.mk.injEq, true_and]
        ring
  · rw [mem_triTile_down_iff] at hx
    rcases hx with ⟨h1, h2, h3⟩
    by_cases hp : Even p
    · rcases hp with ⟨n, rfl⟩
      rw [← two_mul] at *
      simp only [even_two_mul, ↓reduceIte, Int.cast_mul, Int.cast_ofNat] at h1 h2 h3
      set Y := x.2 / triThirdHeight
      have hk : ⌊Y / 3⌋ = 2 * q - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hq : (2 * q - 1) / 2 = q - 1 := by omega
      dsimp [Y] at hk
      dsimp [locateTri]
      simp only [hk, even_two_mul_sub_one_iff, ↓reduceIte, hq]
      by_cases hx_lt : x.1 < 2 * (n : ℝ)
      · have hn : ⌊x.1 / 2⌋ = n - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have hxn : x.1 ≠ 2 * ((n - 1 : ℤ) : ℝ) := by push_cast; linarith
        have habs : ¬ |x.1 - (2 * ((n - 1 : ℤ) : ℝ) + 1)| ≤
            1 - (Y - 3 * ((2 * q - 1 : ℤ) : ℝ)) / 3 := by
          push_cast
          rw [abs_le]
          intro ⟨_, ha2⟩
          linarith
        have hxlt2 : ¬ x.1 < 2 * ((n - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
        dsimp [Y] at habs
        simp only [hn, hxn, ↓reduceIte, habs, hxlt2, Prod.mk.injEq, true_and]
        constructor <;> ring
      · have hn : ⌊x.1 / 2⌋ = n := by
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        by_cases hx_eq : x.1 = 2 * (n : ℝ)
        · have hr0 : Y - 3 * ((2 * q - 1 : ℤ) : ℝ) ≠ 0 := by push_cast; linarith
          dsimp [Y] at hr0
          rw [hn]
          simp only [hx_eq, ↓reduceIte, hr0, Prod.mk.injEq, true_and]
          ring
        · have habs : ¬ |x.1 - (2 * (n : ℝ) + 1)| ≤
              1 - (Y - 3 * ((2 * q - 1 : ℤ) : ℝ)) / 3 := by
            push_cast
            rw [abs_le]
            intro ⟨ha1, _⟩
            linarith
          have hxlt2 : x.1 < 2 * (n : ℝ) + 1 := by linarith
          dsimp [Y] at habs
          simp only [hn, hx_eq, ↓reduceIte, habs, hxlt2, Prod.mk.injEq, true_and]
          ring
    · rcases Int.even_or_odd p with he | ⟨n, rfl⟩
      · exact False.elim (hp he)
      simp only [even_two_mul_add_one_iff, ↓reduceIte, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_one] at h1 h2 h3
      set Y := x.2 / triThirdHeight
      have hk : ⌊Y / 3⌋ = 2 * q := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      have hq : (2 * q) / 2 = q := by omega
      dsimp [Y] at hk
      dsimp [locateTri]
      simp only [hk, even_two_mul, ↓reduceIte, hq]
      by_cases hx_lt : x.1 < 2 * (n : ℝ) + 1
      · have hn : ⌊(x.1 + 1) / 2⌋ = n := by
          rw [Int.floor_eq_iff]
          constructor <;> linarith
        have hxn : x.1 ≠ 2 * (n : ℝ) - 1 := by linarith
        have habs : ¬ |x.1 - 2 * (n : ℝ)| ≤ 1 - (Y - 3 * (2 * (q : ℝ))) / 3 := by
          rw [abs_le]
          intro ⟨_, ha2⟩
          linarith
        have hxlt2 : ¬ x.1 < 2 * (n : ℝ) := by linarith
        dsimp [Y] at habs
        rw [hn]
        simp only [Int.cast_mul, Int.cast_ofNat, hxn, habs, hxlt2, ↓reduceIte]
      · have hn : ⌊(x.1 + 1) / 2⌋ = n + 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        by_cases hx_eq : x.1 = 2 * (n : ℝ) + 1
        · have hx_eq' : x.1 = 2 * ((n + 1 : ℤ) : ℝ) - 1 := by push_cast; linarith
          have hr0 : Y - 3 * ((2 * q : ℤ) : ℝ) ≠ 0 := by push_cast; linarith
          dsimp [Y] at hr0
          rw [hn]
          simp only [hx_eq', hr0, ↓reduceIte, Prod.mk.injEq, true_and, and_true]
          ring
        · have hxn : x.1 ≠ 2 * ((n + 1 : ℤ) : ℝ) - 1 := by
            intro h; push_cast at h; apply hx_eq; linarith
          have habs : ¬ |x.1 - 2 * ((n + 1 : ℤ) : ℝ)| ≤
              1 - (Y - 3 * ((2 * q : ℤ) : ℝ)) / 3 := by
            push_cast
            rw [abs_le]
            intro ⟨ha1, _⟩
            linarith
          have hxlt2 : x.1 < 2 * ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
          dsimp [Y] at habs
          rw [hn]
          simp only [hxn, habs, hxlt2, ↓reduceIte, Prod.mk.injEq, true_and, and_true]
          ring

@[simp]
theorem locateTri_triCenter (idx : TriIndex) : locateTri (triCenter idx) = idx :=
  (eq_locateTri_of_mem_triTile (triCenter_mem_triTile idx)).symm

@[simp]
theorem tileCenter2D_triCenter (idx : TriIndex) : tileCenter2D (triCenter idx) = triCenter idx := by
  rw [tileCenter2D_def, locateTri_triCenter]

/-- Distinct triangle indices determine pairwise disjoint tiles in `ℝ × ℝ`. -/
theorem triTile_pairwiseDisjoint :
    Pairwise (fun idx₁ idx₂ ↦ Disjoint (triTile idx₁) (triTile idx₂)) := by
  intro idx₁ idx₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((eq_locateTri_of_mem_triTile hx₁).trans (eq_locateTri_of_mem_triTile hx₂).symm)

/-- The triangles `triTile idx` (`idx : TriIndex`) cover the entire plane `ℝ × ℝ`. -/
theorem iUnion_triTile_eq_univ : (⋃ idx : TriIndex, triTile idx) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨locateTri x, mem_triTile_locateTri x⟩

/-! ### 3. Expanding Dynamical System and Dilation Admissibility (`Λ = 4 + 3m`) -/

/-- Dilation by factor `Λ` centered at `c ∈ ℝ × ℝ`. -/
def dilateFrom (c : ℝ × ℝ) (Λ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 + Λ * (x.1 - c.1), c.2 + Λ * (x.2 - c.2))

theorem dilateFrom_def (c : ℝ × ℝ) (Λ : ℝ) (x : ℝ × ℝ) :
    dilateFrom c Λ x = (c.1 + Λ * (x.1 - c.1), c.2 + Λ * (x.2 - c.2)) := by
  dsimp [dilateFrom]

/-- Piecewise-linear expanding map `x ↦ c(x) + Λ (x - c(x))` (`Nizheq:*`, equation `(5)`). -/
noncomputable def triMap (Λ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  dilateFrom (tileCenter2D x) Λ x

theorem triMap_def (Λ : ℝ) (x : ℝ × ℝ) :
    triMap Λ x = dilateFrom (tileCenter2D x) Λ x := by
  dsimp [triMap]

/-- The three geometric vertices of the grid triangle `idx : TriIndex`. -/
noncomputable def triVertices (idx : TriIndex) : List (ℝ × ℝ) :=
  let c := triCenter idx
  match idx.1 with
  | .up =>
    [(c.1, c.2 + 2 * triThirdHeight),
     (c.1 - 1, c.2 - triThirdHeight),
     (c.1 + 1, c.2 - triThirdHeight)]
  | .down =>
    [(c.1, c.2 - 2 * triThirdHeight),
     (c.1 - 1, c.2 + triThirdHeight),
     (c.1 + 1, c.2 + triThirdHeight)]

/-- Predicate identifying vertices of the equilateral triangle grid in `ℝ × ℝ`:
points `(p, (3(p + 1) + 6r)h)` for `p, r ∈ ℤ`, i.e., `(2n, (3 + 6q)h)` and `(2n + 1, 6qh)`. -/
def isTriGridVertex (v : ℝ × ℝ) : Prop :=
  ∃ p r : ℤ, v = ((p : ℝ), (3 * ((p + 1 : ℤ) : ℝ) + 6 * (r : ℝ)) * triThirdHeight)

theorem triMap_eq_on_triInterior (Λ : ℝ) (idx : TriIndex) {x : ℝ × ℝ} (hx : x ∈ triInterior idx) :
    triMap Λ x = dilateFrom (triCenter idx) Λ x := by
  rw [triMap_def, tileCenter2D_def,
    ← eq_locateTri_of_mem_triTile (triInterior_subset_triTile idx hx)]

theorem triCenter_mem_triInterior (idx : TriIndex) : triCenter idx ∈ triInterior idx := by
  have hh : 0 < triThirdHeight := triThirdHeight_pos
  rcases idx with ⟨k, p, q⟩
  cases k
  · rw [mem_triInterior_up]; dsimp only; refine ⟨by linarith, by linarith, by linarith⟩
  · rw [mem_triInterior_down]; dsimp only; refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact integer vertical coordinate `y / h` of the center of tile `(kind, p, q)`. -/
def triCenterY (kind : TriKind) (p q : ℤ) : ℤ :=
  match kind with
  | .up => (if Even p then 1 else -2) + 6 * q
  | .down => (if Even p then -1 else 2) + 6 * q

@[simp] theorem triCenterY_up (p q : ℤ) :
    triCenterY .up p q = (if Even p then 1 else -2) + 6 * q := by
  dsimp [triCenterY]

@[simp] theorem triCenterY_down (p q : ℤ) :
    triCenterY .down p q = (if Even p then -1 else 2) + 6 * q := by
  dsimp [triCenterY]

theorem triCenter_snd_eq_triCenterY (idx : TriIndex) :
    (triCenter idx).2 = (triCenterY idx.1 idx.2.1 idx.2.2 : ℝ) * triThirdHeight := by
  rcases idx with ⟨k, p, q⟩
  cases k <;> simp only [triCenter_up, triCenterUp_snd, triCenter_down, triCenterDown_snd,
    triCenterY, Int.cast_add, Int.cast_mul, Int.cast_ofNat] <;> split_ifs <;> simp <;> ring

private noncomputable def triF1 (x : ℝ × ℝ) : ℝ := x.2 / triThirdHeight
private noncomputable def triF2 (x : ℝ × ℝ) : ℝ := x.2 / triThirdHeight - 3 * x.1
private noncomputable def triF3 (x : ℝ × ℝ) : ℝ := x.2 / triThirdHeight + 3 * x.1

private lemma triF_triCenter (k : TriKind) (p q : ℤ) :
    triF1 (triCenter (k, p, q)) = (triCenterY k p q : ℝ) ∧
    triF2 (triCenter (k, p, q)) = ((triCenterY k p q - 3 * p : ℤ) : ℝ) ∧
    triF3 (triCenter (k, p, q)) = ((triCenterY k p q + 3 * p : ℤ) : ℝ) := by
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  have hf : (triCenter (k, p, q)).1 = (p : ℝ) := by
    cases k <;> simp [triCenter, triCenterUp, triCenterDown]
  have hs := triCenter_snd_eq_triCenterY (k, p, q)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [triF1]; rw [hs, mul_div_cancel_right₀ _ hne]
  · dsimp [triF2]; rw [hs, mul_div_cancel_right₀ _ hne, hf]; push_cast; ring
  · dsimp [triF3]; rw [hs, mul_div_cancel_right₀ _ hne, hf]; push_cast; ring

private lemma mem_triInterior_iff_triF (idx : TriIndex) (x : ℝ × ℝ) :
    x ∈ triInterior idx ↔
      match idx.1 with
      | .up => triF1 (triCenter idx) - 1 < triF1 x ∧
          triF2 x < triF2 (triCenter idx) + 2 ∧ triF3 x < triF3 (triCenter idx) + 2
      | .down => triF1 x < triF1 (triCenter idx) + 1 ∧
          triF2 (triCenter idx) - 2 < triF2 x ∧ triF3 (triCenter idx) - 2 < triF3 x := by
  have hpos : 0 < triThirdHeight := triThirdHeight_pos
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  rcases idx with ⟨k, p, q⟩
  set c := triCenter (k, p, q)
  have heq1 : x.2 - c.2 = (triF1 x - triF1 c) * triThirdHeight := by
    dsimp [triF1]; field_simp [hne]
  have heq2 : (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) =
      (triF2 x - triF2 c) * triThirdHeight := by
    dsimp [triF2]; field_simp [hne]; ring
  have heq3 : (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) =
      (triF3 x - triF3 c) * triThirdHeight := by
    dsimp [triF3]; field_simp [hne]; ring
  cases k
  · rw [mem_triInterior_up]; dsimp only
    exact ⟨fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩,
      fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
  · rw [mem_triInterior_down]; dsimp only
    exact ⟨fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩,
      fun ⟨a, b, d⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩

private lemma up_centerY_mod (p q : ℤ) :
    (triCenterY .up p q - 1) % 3 = 0 ∧
    (triCenterY .up p q - 3 * p + 2 - 3) % 6 = 0 ∧
    (triCenterY .up p q + 3 * p + 2 - 3) % 6 = 0 := by
  rcases Int.even_or_odd p with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul] at *; simp [triCenterY]; omega
  · simp [triCenterY, even_two_mul_add_one_iff n]; omega

private lemma down_centerY_mod (p q : ℤ) :
    (triCenterY .down p q + 1) % 3 = 0 ∧
    (triCenterY .down p q - 3 * p - 2 + 3) % 6 = 0 ∧
    (triCenterY .down p q + 3 * p - 2 + 3) % 6 = 0 := by
  rcases Int.even_or_odd p with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul] at *; simp [triCenterY]; omega
  · simp [triCenterY, even_two_mul_add_one_iff n]; omega

private lemma triInterior_triF_strip (idx : TriIndex) :
    ∃ a₁ a₂ a₃ : ℤ, ∀ y ∈ triInterior idx,
      (3 * (a₁ : ℝ) < triF1 y ∧ triF1 y < 3 * (a₁ : ℝ) + 3) ∧
      (3 * (2 * (a₂ : ℝ) - 1) < triF2 y ∧ triF2 y < 3 * (2 * (a₂ : ℝ) + 1)) ∧
      (3 * (2 * (a₃ : ℝ) - 1) < triF3 y ∧ triF3 y < 3 * (2 * (a₃ : ℝ) + 1)) := by
  rcases idx with ⟨k, p, q⟩
  obtain ⟨hf1, hf2, hf3⟩ := triF_triCenter k p q
  have hrel : ∀ y : ℝ × ℝ, 2 * triF1 y = triF2 y + triF3 y := fun y ↦ by
    dsimp [triF1, triF2, triF3]; ring
  cases k
  · obtain ⟨hm1, hm2, hm3⟩ := up_centerY_mod p q
    let a₁ := (triCenterY .up p q - 1) / 3
    let a₂ := (triCenterY .up p q - 3 * p + 2 - 3) / 6
    let a₃ := (triCenterY .up p q + 3 * p + 2 - 3) / 6
    refine ⟨a₁, a₂, a₃, fun y hy ↦ ?_⟩
    rw [mem_triInterior_iff_triF, hf1, hf2, hf3] at hy
    dsimp only at hy
    have hz1 : ((triCenterY .up p q - 1 : ℤ) : ℝ) = 3 * (a₁ : ℝ) := by
      exact_mod_cast (by omega : triCenterY .up p q - 1 = 3 * a₁)
    have hz2 : ((triCenterY .up p q - 3 * p + 2 : ℤ) : ℝ) = 3 * (2 * (a₂ : ℝ) + 1) := by
      exact_mod_cast (by omega : triCenterY .up p q - 3 * p + 2 = 3 * (2 * a₂ + 1))
    have hz3 : ((triCenterY .up p q + 3 * p + 2 : ℤ) : ℝ) = 3 * (2 * (a₃ : ℝ) + 1) := by
      exact_mod_cast (by omega : triCenterY .up p q + 3 * p + 2 = 3 * (2 * a₃ + 1))
    have ha : (a₁ : ℝ) = (a₂ : ℝ) + (a₃ : ℝ) := by
      exact_mod_cast (by omega : a₁ = a₂ + a₃)
    push_cast at hy hz1 hz2 hz3
    have h1l : 3 * (a₁ : ℝ) < triF1 y := by linarith [hy.1, hz1]
    have h2u : triF2 y < 3 * (2 * (a₂ : ℝ) + 1) := by linarith [hy.2.1, hz2]
    have h3u : triF3 y < 3 * (2 * (a₃ : ℝ) + 1) := by linarith [hy.2.2, hz3]
    exact ⟨⟨h1l, by linarith [hrel y, ha]⟩, ⟨by linarith [hrel y, ha], h2u⟩,
      ⟨by linarith [hrel y, ha], h3u⟩⟩
  · obtain ⟨hm1, hm2, hm3⟩ := down_centerY_mod p q
    let a₁ := (triCenterY .down p q + 1) / 3 - 1
    let a₂ := (triCenterY .down p q - 3 * p - 2 + 3) / 6
    let a₃ := (triCenterY .down p q + 3 * p - 2 + 3) / 6
    refine ⟨a₁, a₂, a₃, fun y hy ↦ ?_⟩
    rw [mem_triInterior_iff_triF, hf1, hf2, hf3] at hy
    dsimp only at hy
    have hz1 : ((triCenterY .down p q + 1 : ℤ) : ℝ) = 3 * (a₁ : ℝ) + 3 := by
      exact_mod_cast (by omega : triCenterY .down p q + 1 = 3 * a₁ + 3)
    have hz2 : ((triCenterY .down p q - 3 * p - 2 : ℤ) : ℝ) = 3 * (2 * (a₂ : ℝ) - 1) := by
      exact_mod_cast (by omega : triCenterY .down p q - 3 * p - 2 = 3 * (2 * a₂ - 1))
    have hz3 : ((triCenterY .down p q + 3 * p - 2 : ℤ) : ℝ) = 3 * (2 * (a₃ : ℝ) - 1) := by
      exact_mod_cast (by omega : triCenterY .down p q + 3 * p - 2 = 3 * (2 * a₃ - 1))
    have ha : (a₁ : ℝ) + 1 = (a₂ : ℝ) + (a₃ : ℝ) := by
      exact_mod_cast (by omega : a₁ + 1 = a₂ + a₃)
    push_cast at hy hz1 hz2 hz3
    have h1u : triF1 y < 3 * (a₁ : ℝ) + 3 := by linarith [hy.1, hz1]
    have h2l : 3 * (2 * (a₂ : ℝ) - 1) < triF2 y := by linarith [hy.2.1, hz2]
    have h3l : 3 * (2 * (a₃ : ℝ) - 1) < triF3 y := by linarith [hy.2.2, hz3]
    exact ⟨⟨by linarith [hrel y, ha], h1u⟩, ⟨h2l, by linarith [hrel y, ha]⟩,
      ⟨h3l, by linarith [hrel y, ha]⟩⟩

private lemma mod_three_ne_zero (m : ℤ) : (4 + 3 * (m : ℝ)) ≠ 0 := by
  intro h
  have : (4 + 3 * m : ℤ) = 0 := by exact_mod_cast h
  omega

private lemma lt_of_dilate_neg {Λ a b : ℝ} (hΛ : Λ < 0) : a < b ↔ b * Λ < a * Λ :=
  ⟨fun h ↦ mul_lt_mul_of_neg_right h hΛ, fun h ↦ by
    by_contra hle; rw [not_lt] at hle; exact absurd (mul_le_mul_of_nonpos_right hle hΛ.le) h.not_ge⟩

private lemma lt_of_dilate_pos {Λ a b : ℝ} (hΛ : 0 < Λ) : a < b ↔ a * Λ < b * Λ :=
  ⟨fun h ↦ mul_lt_mul_of_pos_right h hΛ, fun h ↦ lt_of_mul_lt_mul_right h hΛ.le⟩

/-- For any integer `m : ℤ` (`Λ = 4 + 3m ≠ 0`), every open tile `triInterior idx'` is either
contained in or disjoint from the dilated open image `triMap (4 + 3m) '' triInterior idx`. -/
theorem triInterior_subset_or_disjoint_dilated (m : ℤ) (idx idx' : TriIndex) :
    triInterior idx' ⊆ triMap (4 + 3 * (m : ℝ)) '' triInterior idx ∨
      Disjoint (triInterior idx') (triMap (4 + 3 * (m : ℝ)) '' triInterior idx) := by
  let Λ : ℝ := 4 + 3 * (m : ℝ)
  have hΛ : Λ ≠ 0 := mod_three_ne_zero m
  have himg : triMap Λ '' triInterior idx = dilateFrom (triCenter idx) Λ '' triInterior idx := by
    ext y; constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (triMap_eq_on_triInterior Λ idx hx).symm⟩
    · exact ⟨x, hx, triMap_eq_on_triInterior Λ idx hx⟩
  rw [himg]
  have hmem_dil : ∀ y : ℝ × ℝ,
      y ∈ dilateFrom (triCenter idx) Λ '' triInterior idx ↔
        dilateFrom (triCenter idx) Λ⁻¹ y ∈ triInterior idx := fun y ↦ by
    constructor
    · rintro ⟨x, hx, rfl⟩
      have heq : dilateFrom (triCenter idx) Λ⁻¹ (dilateFrom (triCenter idx) Λ x) = x := by
        ext <;> dsimp [dilateFrom] <;> field_simp [hΛ] <;> ring
      rwa [heq]
    · intro hx
      refine ⟨dilateFrom (triCenter idx) Λ⁻¹ y, hx, ?_⟩
      ext <;> dsimp [dilateFrom] <;> field_simp [hΛ] <;> ring
  have hF_dil : ∀ (F : ℝ × ℝ → ℝ) (y : ℝ × ℝ),
      F = triF1 ∨ F = triF2 ∨ F = triF3 →
      (F (dilateFrom (triCenter idx) Λ⁻¹ y) - F (triCenter idx)) * Λ = F y - F (triCenter idx) := by
    intro F y hF
    rcases hF with rfl | rfl | rfl <;>
      dsimp [triF1, triF2, triF3, dilateFrom] <;>
      field_simp [hΛ, triThirdHeight_ne_zero] <;> ring
  obtain ⟨a₁, a₂, a₃, ha⟩ := triInterior_triF_strip idx'
  have hsplit1 : ∀ b : ℤ, (∀ y ∈ triInterior idx', 3 * (b : ℝ) < triF1 y) ∨
      (∀ y ∈ triInterior idx', triF1 y < 3 * (b : ℝ)) := fun b ↦ by
    rcases le_or_gt b a₁ with hle | hlt
    · left; intro y hy; have : (b : ℝ) ≤ a₁ := by exact_mod_cast hle
      linarith [(ha y hy).1.1]
    · right; intro y hy; have : (a₁ : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      linarith [(ha y hy).1.2]
  have hsplit2 : ∀ b : ℤ, (∀ y ∈ triInterior idx', 3 * (2 * (b : ℝ) + 1) < triF2 y) ∨
      (∀ y ∈ triInterior idx', triF2 y < 3 * (2 * (b : ℝ) + 1)) := fun b ↦ by
    rcases le_or_gt a₂ b with hle | hlt
    · right; intro y hy; have : (a₂ : ℝ) ≤ b := by exact_mod_cast hle
      linarith [(ha y hy).2.1.2]
    · left; intro y hy; have : (b : ℝ) + 1 ≤ a₂ := by exact_mod_cast hlt
      linarith [(ha y hy).2.1.1]
  have hsplit3 : ∀ b : ℤ, (∀ y ∈ triInterior idx', 3 * (2 * (b : ℝ) + 1) < triF3 y) ∨
      (∀ y ∈ triInterior idx', triF3 y < 3 * (2 * (b : ℝ) + 1)) := fun b ↦ by
    rcases le_or_gt a₃ b with hle | hlt
    · right; intro y hy; have : (a₃ : ℝ) ≤ b := by exact_mod_cast hle
      linarith [(ha y hy).2.2.2]
    · left; intro y hy; have : (b : ℝ) + 1 ≤ a₃ := by exact_mod_cast hlt
      linarith [(ha y hy).2.2.1]
  have htrich : ∀ (P Q R : ℝ × ℝ → Prop),
      (∀ y, y ∈ dilateFrom (triCenter idx) Λ '' triInterior idx ↔ P y ∧ Q y ∧ R y) →
      ((∀ y ∈ triInterior idx', P y) ∨ (∀ y ∈ triInterior idx', ¬ P y)) →
      ((∀ y ∈ triInterior idx', Q y) ∨ (∀ y ∈ triInterior idx', ¬ Q y)) →
      ((∀ y ∈ triInterior idx', R y) ∨ (∀ y ∈ triInterior idx', ¬ R y)) →
      triInterior idx' ⊆ dilateFrom (triCenter idx) Λ '' triInterior idx ∨
        Disjoint (triInterior idx') (dilateFrom (triCenter idx) Λ '' triInterior idx) := by
    intro P Q R hiff hP hQ hR
    have heq : dilateFrom (triCenter idx) Λ '' triInterior idx = {y | P y ∧ Q y ∧ R y} := by
      ext y; exact hiff y
    rw [heq]
    rcases hP with hP | hPn
    · rcases hQ with hQ | hQn
      · rcases hR with hR | hRn
        · left; exact fun y hy ↦ ⟨hP y hy, hQ y hy, hR y hy⟩
        · right; rw [Set.disjoint_left]; intro y hy h; exact hRn y hy h.2.2
      · right; rw [Set.disjoint_left]; intro y hy h; exact hQn y hy h.2.1
    · right; rw [Set.disjoint_left]; intro y hy h; exact hPn y hy h.1
  rcases idx with ⟨k, p, q⟩
  obtain ⟨hf1, hf2, hf3⟩ := triF_triCenter k p q
  have hm1 : ∀ y, (triF1 (dilateFrom (triCenter (k, p, q)) Λ⁻¹ y) -
      triF1 (triCenter (k, p, q))) * Λ = triF1 y - triF1 (triCenter (k, p, q)) := fun y ↦
    hF_dil triF1 y (Or.inl rfl)
  have hm2 : ∀ y, (triF2 (dilateFrom (triCenter (k, p, q)) Λ⁻¹ y) -
      triF2 (triCenter (k, p, q))) * Λ = triF2 y - triF2 (triCenter (k, p, q)) := fun y ↦
    hF_dil triF2 y (Or.inr (Or.inl rfl))
  have hm3 : ∀ y, (triF3 (dilateFrom (triCenter (k, p, q)) Λ⁻¹ y) -
      triF3 (triCenter (k, p, q))) * Λ = triF3 y - triF3 (triCenter (k, p, q)) := fun y ↦
    hF_dil triF3 y (Or.inr (Or.inr rfl))
  cases k
  · obtain ⟨hmod1, hmod2, hmod3⟩ := up_centerY_mod p q
    let b₁ : ℤ := (triCenterY .up p q - 1) / 3 - (m + 1)
    let b₂ : ℤ := (triCenterY .up p q - 3 * p + 2 - 3) / 6 + (m + 1)
    let b₃ : ℤ := (triCenterY .up p q + 3 * p + 2 - 3) / 6 + (m + 1)
    have hb1 : 3 * (b₁ : ℝ) = triF1 (triCenter (.up, p, q)) - Λ := by
      rw [hf1]; dsimp [Λ, b₁]
      have hz : ((triCenterY .up p q - 1 : ℤ) : ℝ) =
          3 * (((triCenterY .up p q - 1) / 3 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : triCenterY .up p q - 1 = 3 * ((triCenterY .up p q - 1) / 3))
      push_cast at hz ⊢; linarith
    have hb2 : 3 * (2 * (b₂ : ℝ) + 1) = triF2 (triCenter (.up, p, q)) + 2 * Λ := by
      rw [hf2]; dsimp [Λ, b₂]
      have hz : ((triCenterY .up p q - 3 * p + 2 - 3 : ℤ) : ℝ) =
          6 * (((triCenterY .up p q - 3 * p + 2 - 3) / 6 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : triCenterY .up p q - 3 * p + 2 - 3 =
          6 * ((triCenterY .up p q - 3 * p + 2 - 3) / 6))
      push_cast at hz ⊢; linarith
    have hb3 : 3 * (2 * (b₃ : ℝ) + 1) = triF3 (triCenter (.up, p, q)) + 2 * Λ := by
      rw [hf3]; dsimp [Λ, b₃]
      have hz : ((triCenterY .up p q + 3 * p + 2 - 3 : ℤ) : ℝ) =
          6 * (((triCenterY .up p q + 3 * p + 2 - 3) / 6 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : triCenterY .up p q + 3 * p + 2 - 3 =
          6 * ((triCenterY .up p q + 3 * p + 2 - 3) / 6))
      push_cast at hz ⊢; linarith
    rcases lt_or_gt_of_ne hΛ with hneg | hpos
    · refine htrich (fun y ↦ triF1 y < 3 * (b₁ : ℝ))
        (fun y ↦ 3 * (2 * (b₂ : ℝ) + 1) < triF2 y)
        (fun y ↦ 3 * (2 * (b₃ : ℝ) + 1) < triF3 y) (fun y ↦ ?_)
        ((hsplit1 b₁).symm.imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit2 b₂).imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit3 b₃).imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
      rw [hmem_dil, mem_triInterior_iff_triF]
      have c1 : triF1 (triCenter (.up, p, q)) - 1 <
          triF1 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) ↔ triF1 y < 3 * (b₁ : ℝ) := by
        have ht : -1 < triF1 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
            triF1 (triCenter (.up, p, q)) ↔
            (triF1 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
              triF1 (triCenter (.up, p, q))) * Λ < -1 * Λ := lt_of_dilate_neg hneg
        rw [hm1 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb1],
          fun h ↦ by linarith [ht.mpr (by linarith), hb1]⟩
      have c2 : triF2 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) <
          triF2 (triCenter (.up, p, q)) + 2 ↔ 3 * (2 * (b₂ : ℝ) + 1) < triF2 y := by
        have ht : triF2 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
            triF2 (triCenter (.up, p, q)) < 2 ↔
            2 * Λ < (triF2 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
              triF2 (triCenter (.up, p, q))) * Λ := lt_of_dilate_neg hneg
        rw [hm2 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb2],
          fun h ↦ by linarith [ht.mpr (by linarith), hb2]⟩
      have c3 : triF3 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) <
          triF3 (triCenter (.up, p, q)) + 2 ↔ 3 * (2 * (b₃ : ℝ) + 1) < triF3 y := by
        have ht : triF3 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
            triF3 (triCenter (.up, p, q)) < 2 ↔
            2 * Λ < (triF3 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
              triF3 (triCenter (.up, p, q))) * Λ := lt_of_dilate_neg hneg
        rw [hm3 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb3],
          fun h ↦ by linarith [ht.mpr (by linarith), hb3]⟩
      exact and_congr c1 (and_congr c2 c3)
    · refine htrich (fun y ↦ 3 * (b₁ : ℝ) < triF1 y)
        (fun y ↦ triF2 y < 3 * (2 * (b₂ : ℝ) + 1))
        (fun y ↦ triF3 y < 3 * (2 * (b₃ : ℝ) + 1)) (fun y ↦ ?_)
        ((hsplit1 b₁).imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit2 b₂).symm.imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit3 b₃).symm.imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
      rw [hmem_dil, mem_triInterior_iff_triF]
      have c1 : triF1 (triCenter (.up, p, q)) - 1 <
          triF1 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) ↔ 3 * (b₁ : ℝ) < triF1 y := by
        have ht : -1 < triF1 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
            triF1 (triCenter (.up, p, q)) ↔
            -1 * Λ < (triF1 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
              triF1 (triCenter (.up, p, q))) * Λ := lt_of_dilate_pos hpos
        rw [hm1 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb1],
          fun h ↦ by linarith [ht.mpr (by linarith), hb1]⟩
      have c2 : triF2 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) <
          triF2 (triCenter (.up, p, q)) + 2 ↔ triF2 y < 3 * (2 * (b₂ : ℝ) + 1) := by
        have ht : triF2 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
            triF2 (triCenter (.up, p, q)) < 2 ↔
            (triF2 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
              triF2 (triCenter (.up, p, q))) * Λ < 2 * Λ := lt_of_dilate_pos hpos
        rw [hm2 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb2],
          fun h ↦ by linarith [ht.mpr (by linarith), hb2]⟩
      have c3 : triF3 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) <
          triF3 (triCenter (.up, p, q)) + 2 ↔ triF3 y < 3 * (2 * (b₃ : ℝ) + 1) := by
        have ht : triF3 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
            triF3 (triCenter (.up, p, q)) < 2 ↔
            (triF3 (dilateFrom (triCenter (.up, p, q)) Λ⁻¹ y) -
              triF3 (triCenter (.up, p, q))) * Λ < 2 * Λ := lt_of_dilate_pos hpos
        rw [hm3 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb3],
          fun h ↦ by linarith [ht.mpr (by linarith), hb3]⟩
      exact and_congr c1 (and_congr c2 c3)
  · obtain ⟨hmod1, hmod2, hmod3⟩ := down_centerY_mod p q
    let b₁ : ℤ := (triCenterY .down p q + 1) / 3 + (m + 1)
    let b₂ : ℤ := (triCenterY .down p q - 3 * p - 2 + 3) / 6 - 1 - (m + 1)
    let b₃ : ℤ := (triCenterY .down p q + 3 * p - 2 + 3) / 6 - 1 - (m + 1)
    have hb1 : 3 * (b₁ : ℝ) = triF1 (triCenter (.down, p, q)) + Λ := by
      rw [hf1]; dsimp [Λ, b₁]
      have hz : ((triCenterY .down p q + 1 : ℤ) : ℝ) =
          3 * (((triCenterY .down p q + 1) / 3 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : triCenterY .down p q + 1 = 3 * ((triCenterY .down p q + 1) / 3))
      push_cast at hz ⊢; linarith
    have hb2 : 3 * (2 * (b₂ : ℝ) + 1) = triF2 (triCenter (.down, p, q)) - 2 * Λ := by
      rw [hf2]; dsimp [Λ, b₂]
      have hz : ((triCenterY .down p q - 3 * p - 2 + 3 : ℤ) : ℝ) =
          6 * (((triCenterY .down p q - 3 * p - 2 + 3) / 6 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : triCenterY .down p q - 3 * p - 2 + 3 =
          6 * ((triCenterY .down p q - 3 * p - 2 + 3) / 6))
      push_cast at hz ⊢; linarith
    have hb3 : 3 * (2 * (b₃ : ℝ) + 1) = triF3 (triCenter (.down, p, q)) - 2 * Λ := by
      rw [hf3]; dsimp [Λ, b₃]
      have hz : ((triCenterY .down p q + 3 * p - 2 + 3 : ℤ) : ℝ) =
          6 * (((triCenterY .down p q + 3 * p - 2 + 3) / 6 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : triCenterY .down p q + 3 * p - 2 + 3 =
          6 * ((triCenterY .down p q + 3 * p - 2 + 3) / 6))
      push_cast at hz ⊢; linarith
    rcases lt_or_gt_of_ne hΛ with hneg | hpos
    · refine htrich (fun y ↦ 3 * (b₁ : ℝ) < triF1 y)
        (fun y ↦ triF2 y < 3 * (2 * (b₂ : ℝ) + 1))
        (fun y ↦ triF3 y < 3 * (2 * (b₃ : ℝ) + 1)) (fun y ↦ ?_)
        ((hsplit1 b₁).imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit2 b₂).symm.imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit3 b₃).symm.imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
      rw [hmem_dil, mem_triInterior_iff_triF]
      have c1 : triF1 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) <
          triF1 (triCenter (.down, p, q)) + 1 ↔ 3 * (b₁ : ℝ) < triF1 y := by
        have ht : triF1 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
            triF1 (triCenter (.down, p, q)) < 1 ↔
            1 * Λ < (triF1 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
              triF1 (triCenter (.down, p, q))) * Λ := lt_of_dilate_neg hneg
        rw [hm1 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb1],
          fun h ↦ by linarith [ht.mpr (by linarith), hb1]⟩
      have c2 : triF2 (triCenter (.down, p, q)) - 2 <
          triF2 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) ↔
          triF2 y < 3 * (2 * (b₂ : ℝ) + 1) := by
        have ht : -2 < triF2 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
            triF2 (triCenter (.down, p, q)) ↔
            (triF2 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
              triF2 (triCenter (.down, p, q))) * Λ < -2 * Λ := lt_of_dilate_neg hneg
        rw [hm2 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb2],
          fun h ↦ by linarith [ht.mpr (by linarith), hb2]⟩
      have c3 : triF3 (triCenter (.down, p, q)) - 2 <
          triF3 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) ↔
          triF3 y < 3 * (2 * (b₃ : ℝ) + 1) := by
        have ht : -2 < triF3 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
            triF3 (triCenter (.down, p, q)) ↔
            (triF3 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
              triF3 (triCenter (.down, p, q))) * Λ < -2 * Λ := lt_of_dilate_neg hneg
        rw [hm3 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb3],
          fun h ↦ by linarith [ht.mpr (by linarith), hb3]⟩
      exact and_congr c1 (and_congr c2 c3)
    · refine htrich (fun y ↦ triF1 y < 3 * (b₁ : ℝ))
        (fun y ↦ 3 * (2 * (b₂ : ℝ) + 1) < triF2 y)
        (fun y ↦ 3 * (2 * (b₃ : ℝ) + 1) < triF3 y) (fun y ↦ ?_)
        ((hsplit1 b₁).symm.imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit2 b₂).imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
        ((hsplit3 b₃).imp id (fun h y hy ↦ not_lt.mpr (h y hy).le))
      rw [hmem_dil, mem_triInterior_iff_triF]
      have c1 : triF1 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) <
          triF1 (triCenter (.down, p, q)) + 1 ↔ triF1 y < 3 * (b₁ : ℝ) := by
        have ht : triF1 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
            triF1 (triCenter (.down, p, q)) < 1 ↔
            (triF1 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
              triF1 (triCenter (.down, p, q))) * Λ < 1 * Λ := lt_of_dilate_pos hpos
        rw [hm1 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb1],
          fun h ↦ by linarith [ht.mpr (by linarith), hb1]⟩
      have c2 : triF2 (triCenter (.down, p, q)) - 2 <
          triF2 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) ↔
          3 * (2 * (b₂ : ℝ) + 1) < triF2 y := by
        have ht : -2 < triF2 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
            triF2 (triCenter (.down, p, q)) ↔
            -2 * Λ < (triF2 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
              triF2 (triCenter (.down, p, q))) * Λ := lt_of_dilate_pos hpos
        rw [hm2 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb2],
          fun h ↦ by linarith [ht.mpr (by linarith), hb2]⟩
      have c3 : triF3 (triCenter (.down, p, q)) - 2 <
          triF3 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) ↔
          3 * (2 * (b₃ : ℝ) + 1) < triF3 y := by
        have ht : -2 < triF3 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
            triF3 (triCenter (.down, p, q)) ↔
            -2 * Λ < (triF3 (dilateFrom (triCenter (.down, p, q)) Λ⁻¹ y) -
              triF3 (triCenter (.down, p, q))) * Λ := lt_of_dilate_pos hpos
        rw [hm3 y] at ht
        exact ⟨fun h ↦ by linarith [ht.mp (by linarith), hb3],
          fun h ↦ by linarith [ht.mpr (by linarith), hb3]⟩
      exact and_congr c1 (and_congr c2 c3)

/-- Necessity and sufficiency of `Λ = 4 + 3m` (`m ∈ ℤ`) for `triMap Λ` to partition-preserve the
equilateral triangle tiling: every open dilated tile `triMap Λ '' triInterior idx` is aligned
with all tile interiors `triInterior idx'` (either containing or disjoint from each) iff
`∃ m : ℤ, Λ = 4 + 3 * m`. -/
theorem triMap_preserves_tiling_iff (Λ : ℝ) :
    (Λ ≠ 0 ∧
      (∀ idx idx' : TriIndex,
        triInterior idx' ⊆ triMap Λ '' triInterior idx ∨
          Disjoint (triInterior idx') (triMap Λ '' triInterior idx))) ↔
      ∃ m : ℤ, Λ = 4 + 3 * (m : ℝ) := by
  have hpos : 0 < triThirdHeight := triThirdHeight_pos
  constructor
  · rintro ⟨hΛ, hall⟩
    by_contra hnone
    have hnot : ∀ k : ℤ, 1 - Λ ≠ 3 * (k : ℝ) := fun k hk ↦
      hnone ⟨-k - 1, by push_cast; linarith⟩
    let r : ℝ := 1 - Λ
    let q : ℤ := ⌊r / 6⌋
    have hq_lo : 6 * (q : ℝ) < r := lt_of_le_of_ne (by linarith [Int.floor_le (r / 6)])
      (fun h ↦ hnot (2 * q) (by push_cast; linarith))
    have hq_hi : r < 6 * (q : ℝ) + 6 := by linarith [Int.lt_floor_add_one (r / 6)]
    have hq_mid : r ≠ 6 * (q : ℝ) + 3 := fun h ↦ hnot (2 * q + 1) (by push_cast; linarith)
    let y₀ : ℝ × ℝ := (0, r * triThirdHeight)
    obtain ⟨idx', a₁, a₂, b₁, b₂, c₁, c₂, h1, h2, hb1, hb2, hc1, hc2, hy_in⟩ :
        ∃ idx' : TriIndex, ∃ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
        a₁ < y₀.2 ∧ y₀.2 < a₂ ∧ b₁ < y₀.2 - 3 * triThirdHeight * y₀.1 ∧
        y₀.2 - 3 * triThirdHeight * y₀.1 < b₂ ∧
        c₁ < y₀.2 + 3 * triThirdHeight * y₀.1 ∧ y₀.2 + 3 * triThirdHeight * y₀.1 < c₂ ∧
        ∀ y : ℝ × ℝ, (a₁ < y.2 ∧ y.2 < a₂ ∧ b₁ < y.2 - 3 * triThirdHeight * y.1 ∧
          y.2 - 3 * triThirdHeight * y.1 < b₂ ∧
          c₁ < y.2 + 3 * triThirdHeight * y.1 ∧ y.2 + 3 * triThirdHeight * y.1 < c₂) →
          y ∈ triInterior idx' := by
      rcases lt_or_gt_of_ne hq_mid with hlt | hgt
      · refine ⟨(.up, 0, q), 6 * (q : ℝ) * triThirdHeight, (6 * (q : ℝ) + 3) * triThirdHeight,
          y₀.2 - 1, (6 * (q : ℝ) + 3) * triThirdHeight,
          y₀.2 - 1, (6 * (q : ℝ) + 3) * triThirdHeight,
          mul_lt_mul_of_pos_right hq_lo hpos, mul_lt_mul_of_pos_right hlt hpos,
          by dsimp [y₀]; linarith,
          by dsimp [y₀]; nlinarith [mul_lt_mul_of_pos_right hlt hpos],
          by dsimp [y₀]; linarith,
          by dsimp [y₀]; nlinarith [mul_lt_mul_of_pos_right hlt hpos], fun y hy ↦ ?_⟩
        rw [mem_triInterior_up]; dsimp only
        have hc2 : (triCenter (.up, 0, q)).2 = (1 + 6 * (q : ℝ)) * triThirdHeight := by
          simp [triCenterUp]; ring
        have hc1 : (triCenter (.up, 0, q)).1 = 0 := by simp [triCenterUp]
        rw [hc1, hc2]
        exact ⟨by linarith [hy.1], by linarith [hy.2.2.2.1], by linarith [hy.2.2.2.2.2]⟩
      · refine ⟨(.down, 0, q + 1), y₀.2 - 1, (6 * (q : ℝ) + 6) * triThirdHeight,
          (6 * (q : ℝ) + 3) * triThirdHeight, 1 + (6 * (q : ℝ) + 6) * triThirdHeight,
          (6 * (q : ℝ) + 3) * triThirdHeight, 1 + (6 * (q : ℝ) + 6) * triThirdHeight,
          by dsimp [y₀]; linarith,
          mul_lt_mul_of_pos_right hq_hi hpos,
          by dsimp [y₀]; nlinarith [mul_lt_mul_of_pos_right hgt hpos],
          by dsimp [y₀]; nlinarith [mul_lt_mul_of_pos_right hq_hi hpos],
          by dsimp [y₀]; nlinarith [mul_lt_mul_of_pos_right hgt hpos],
          by dsimp [y₀]; nlinarith [mul_lt_mul_of_pos_right hq_hi hpos], fun y hy ↦ ?_⟩
        rw [mem_triInterior_down]; dsimp only
        have hc2 : (triCenter (.down, 0, q + 1)).2 = (5 + 6 * (q : ℝ)) * triThirdHeight := by
          simp [triCenterDown]; ring
        have hc1 : (triCenter (.down, 0, q + 1)).1 = 0 := by simp [triCenterDown]
        rw [hc1, hc2]
        exact ⟨by linarith [hy.2.1], by linarith [hy.2.2.2.2.1], by linarith [hy.2.2.1]⟩
    let δ : ℝ := min (min (min (y₀.2 - a₁) (a₂ - y₀.2))
      (min (y₀.2 - b₁) (b₂ - y₀.2))) (min (min (y₀.2 - c₁) (c₂ - y₀.2)) (|Λ| * triThirdHeight))
    have hδ : 0 < δ := by
      dsimp [δ, y₀] at *
      have h0 : 3 * triThirdHeight * (0 : ℝ) = 0 := mul_zero _
      simp only [h0, sub_zero, add_zero] at hb1 hb2 hc1 hc2
      exact lt_min (lt_min (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
        (lt_min (sub_pos.mpr hb1) (sub_pos.mpr hb2)))
        (lt_min (lt_min (sub_pos.mpr hc1) (sub_pos.mpr hc2)) (mul_pos (abs_pos.mpr hΛ) hpos))
    let ε := δ / 2
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < δ := half_lt_self hδ
    have hy_pm : ∀ t : ℝ, |t| < δ → (0, y₀.2 + t) ∈ triInterior idx' := by
      intro t ht
      rcases abs_lt.mp ht with ⟨ht1, ht2⟩
      apply hy_in; dsimp [y₀] at *; simp only [mul_zero, sub_zero, add_zero]
      have hm1 : δ ≤ min (y₀.2 - a₁) (a₂ - y₀.2) := le_trans (min_le_left _ _) (min_le_left _ _)
      have hm2 : δ ≤ min (y₀.2 - b₁) (b₂ - y₀.2) := le_trans (min_le_left _ _) (min_le_right _ _)
      have hm3 : δ ≤ min (y₀.2 - c₁) (c₂ - y₀.2) := le_trans (min_le_right _ _) (min_le_left _ _)
      exact ⟨by linarith [le_trans hm1 (min_le_left _ _)],
        by linarith [le_trans hm1 (min_le_right _ _)],
        by linarith [le_trans hm2 (min_le_left _ _)],
        by linarith [le_trans hm2 (min_le_right _ _)],
        by linarith [le_trans hm3 (min_le_left _ _)],
        by linarith [le_trans hm3 (min_le_right _ _)]⟩
    have hy_plus := hy_pm ε (by rw [abs_of_pos hε_pos]; exact hε_lt)
    have hy_minus : (0, y₀.2 - ε) ∈ triInterior idx' := by
      simpa [sub_eq_add_neg] using hy_pm (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_lt)
    have hε_abs : ε < |Λ| * triThirdHeight := lt_of_lt_of_le hε_lt
      (le_trans (min_le_right _ _) (min_le_right _ _))
    have hin_iff : ∀ t : ℝ, (0, y₀.2 + t) ∈ triMap Λ '' triInterior (.up, 0, 0) ↔
        0 < t / Λ ∧ t / Λ < 3 * triThirdHeight := fun t ↦ by
      have hc : triCenter (.up, 0, 0) = (0, triThirdHeight) := by simp [triCenterUp]
      constructor
      · rintro ⟨x, hx, heq⟩
        rw [triMap_eq_on_triInterior Λ (.up, 0, 0) hx, dilateFrom_def, hc] at heq
        rw [mem_triInterior_up, hc] at hx; dsimp only at hx
        have hy_eq :
            triThirdHeight + Λ * (x.2 - triThirdHeight) = (1 - Λ) * triThirdHeight + t := by
          have hs := congrArg Prod.snd heq
          dsimp [y₀, r] at hs
          exact hs
        have ht : t / Λ = (x.2 - triThirdHeight) + triThirdHeight := by
          field_simp [hΛ]; linarith [hy_eq]
        rw [ht]; exact ⟨by linarith [hx.1], by linarith [hx.2.1, hx.2.2]⟩
      · rintro ⟨ht1, ht2⟩
        let x : ℝ × ℝ := (0, t / Λ)
        have hx : x ∈ triInterior (.up, 0, 0) := by
          rw [mem_triInterior_up, hc]; dsimp only
          refine ⟨by dsimp [x]; linarith, by dsimp [x]; linarith, by dsimp [x]; linarith⟩
        refine ⟨x, hx, ?_⟩
        rw [triMap_eq_on_triInterior Λ (.up, 0, 0) hx, dilateFrom_def, hc]
        ext <;> dsimp [x, y₀, r] <;> field_simp [hΛ] <;> ring
    rcases lt_or_gt_of_ne hΛ with hneg | hposΛ
    · have hin : (0, y₀.2 - ε) ∈ triMap Λ '' triInterior (.up, 0, 0) := by
        rw [sub_eq_add_neg, hin_iff]
        have hlt : -ε / Λ < triThirdHeight := by
          rw [div_lt_iff_of_neg hneg]; rw [abs_of_neg hneg] at hε_abs; linarith
        exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos hε_pos) hneg, by linarith [hlt, hpos]⟩
      have hout : (0, y₀.2 + ε) ∉ triMap Λ '' triInterior (.up, 0, 0) := by
        rw [hin_iff]; rintro ⟨hgt, _⟩; exact absurd (div_neg_of_pos_of_neg hε_pos hneg) hgt.not_gt
      rcases hall (.up, 0, 0) idx' with hsub | hdisj
      · exact hout (hsub hy_plus)
      · exact (Set.disjoint_left.mp hdisj) hy_minus hin
    · have hin : (0, y₀.2 + ε) ∈ triMap Λ '' triInterior (.up, 0, 0) := by
        rw [hin_iff]
        have hlt : ε / Λ < triThirdHeight := by
          rw [div_lt_iff₀ hposΛ]; rw [abs_of_pos hposΛ] at hε_abs; linarith
        exact ⟨div_pos hε_pos hposΛ, by linarith [hlt, hpos]⟩
      have hout : (0, y₀.2 - ε) ∉ triMap Λ '' triInterior (.up, 0, 0) := by
        rw [sub_eq_add_neg, hin_iff]; rintro ⟨hgt, _⟩
        exact absurd (div_neg_of_neg_of_pos (neg_neg_of_pos hε_pos) hposΛ) hgt.not_gt
      rcases hall (.up, 0, 0) idx' with hsub | hdisj
      · exact hout (hsub hy_minus)
      · exact (Set.disjoint_left.mp hdisj) hy_plus hin
  · rintro ⟨m, rfl⟩
    exact ⟨mod_three_ne_zero m, fun idx idx' ↦ triInterior_subset_or_disjoint_dilated m idx idx'⟩

/-- Expanding specialization (`1 < Λ`) of `triMap_preserves_tiling_iff`: open dilated tiles
respect the triangle tiling iff `Λ = 4 + 3m` for a natural number `m : ℕ` (`Λ ≥ 4`). -/
theorem triMap_expanding_preserves_tiling_iff {Λ : ℝ} (hΛ : 1 < Λ) :
    (∀ idx idx' : TriIndex,
      triInterior idx' ⊆ triMap Λ '' triInterior idx ∨
        Disjoint (triInterior idx') (triMap Λ '' triInterior idx)) ↔
      ∃ m : ℕ, Λ = 4 + 3 * (m : ℝ) := by
  constructor
  · intro hall
    obtain ⟨m, hm⟩ := (triMap_preserves_tiling_iff Λ).mp ⟨by linarith, hall⟩
    have hm_nn : 0 ≤ m := by
      have : (1 : ℝ) < 4 + 3 * (m : ℝ) := hm ▸ hΛ
      have : (1 : ℤ) < 4 + 3 * m := by exact_mod_cast this
      omega
    lift m to ℕ using hm_nn
    exact ⟨m, by simpa using hm⟩
  · rintro ⟨m, rfl⟩
    exact ((triMap_preserves_tiling_iff _).mpr ⟨(m : ℤ), by push_cast; rfl⟩).2

/-- For every `m : ℤ`, `triMap (4 + 3m)` fixes every tile center and sends the vertices of every
dilated grid triangle onto grid vertices `isTriGridVertex`. -/
theorem triMap_dilates_vertices_of_mod_three (m : ℤ) :
    (∀ idx : TriIndex, triMap (4 + 3 * (m : ℝ)) (triCenter idx) = triCenter idx) ∧
      ∀ idx : TriIndex, ∀ v ∈ triVertices idx,
        isTriGridVertex (dilateFrom (triCenter idx) (4 + 3 * (m : ℝ)) v) := by
  refine ⟨fun idx ↦ ?_, fun idx v hv ↦ ?_⟩
  · rw [triMap_def, tileCenter2D_triCenter]; ext <;> dsimp [dilateFrom] <;> ring
  rcases idx with ⟨kind, p, q⟩; cases kind <;>
    simp only [triVertices, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases Int.even_or_odd p with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rcases hv with rfl | rfl | rfl
    · exact ⟨n + n, q - n + m + 1, Prod.ext (by simp [dilateFrom, triCenterUp])
        (by simp [dilateFrom, triCenterUp]; ring)⟩
    · exact ⟨n + n - 4 - 3 * m, q - n + m + 1, by ext <;> simp [dilateFrom, triCenterUp] <;> ring⟩
    · exact ⟨n + n + 4 + 3 * m, q - n - 2 * m - 3, by
        ext <;> simp [dilateFrom, triCenterUp] <;> ring⟩
  · have hodd : ¬ Even (2 * n + 1) := even_two_mul_add_one_iff n
    rcases hv with rfl | rfl | rfl
    · exact ⟨2 * n + 1, q - n + m, Prod.ext (by simp [dilateFrom, triCenterUp])
        (by simp [dilateFrom, triCenterUp, hodd]; ring)⟩
    · exact ⟨2 * n - 3 - 3 * m, q - n + m, by ext <;> simp [dilateFrom, triCenterUp, hodd] <;> ring⟩
    · exact ⟨2 * n + 5 + 3 * m, q - n - 2 * m - 4, by
        ext <;> simp [dilateFrom, triCenterUp, hodd] <;> ring⟩
  · rcases hv with rfl | rfl | rfl
    · exact ⟨n + n, q - n - m - 2, Prod.ext (by simp [dilateFrom, triCenterDown])
        (by simp [dilateFrom, triCenterDown]; ring)⟩
    · exact ⟨n + n - 4 - 3 * m, q - n + 2 * m + 2, by
        ext <;> simp [dilateFrom, triCenterDown] <;> ring⟩
    · exact ⟨n + n + 4 + 3 * m, q - n - m - 2, by
        ext <;> simp [dilateFrom, triCenterDown] <;> ring⟩
  · have hodd : ¬ Even (2 * n + 1) := even_two_mul_add_one_iff n
    rcases hv with rfl | rfl | rfl
    · exact ⟨2 * n + 1, q - n - m - 2, Prod.ext (by simp [dilateFrom, triCenterDown])
        (by simp [dilateFrom, triCenterDown, hodd]; ring)⟩
    · exact ⟨2 * n - 3 - 3 * m, q - n + 2 * m + 2, by
        ext <;> simp [dilateFrom, triCenterDown, hodd] <;> ring⟩
    · exact ⟨2 * n + 5 + 3 * m, q - n - m - 2, by
        ext <;> simp [dilateFrom, triCenterDown, hodd] <;> ring⟩

end Papers.arxiv_2501_00182
