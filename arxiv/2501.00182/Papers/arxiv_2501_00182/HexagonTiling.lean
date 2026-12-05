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

public import Papers.arxiv_2501_00182.TriangleTiling
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Regular Hexagon Tiling and Expanding Map Dynamics
Formalization of Section 3 (final paragraph, `arXiv:2501.00182`, lines 283–284): 6-sector regular
hexagonal tiling of `ℝ × ℝ`, expanding map for odd `Λ = 2m + 1`, piecewise-constancy invariance,
and lattice/Fourier generators (`hex3Shifts0`, `hexLatticeRot60`, `hexShiftStep`, `hex3Shifts`,
`hex3FourierMatrix`). Explicit `Λ = 3` and general odd-`Λ ≥ 3` diffusion theorems live in
`HexagonDiffusion.lean` and `HexagonEvolution.lean`. All proofs use standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
* Geometry & partition: `hexCenter`, `hexSectorCenter`, `hexSector0`, `hexToTriIndex`,
  `triToHexIndex`, `hexTile`, `locateHex`, `hexTileCenter`, `hexTile_pairwiseDisjoint`,
  `iUnion_hexTile_eq_univ`.
* Expanding dynamics (`Λ = 2m + 1`): `hexMap`, `isHexGridVertex`, `hexSectorVertices`,
  `hexMap_odd_preserves_grid_vertices`, `hexMap_odd_preserves_sectors`, `hexInterior`,
  `hexSectorPreimage`, `perronFrobeniusHex`, `isPiecewiseConstHex`,
  `perronFrobeniusHexOdd_preserves_piecewiseConst`.
* Lattice & `Λ = 3` transfer generators: `hex3Shifts0`, `hexLatticeRot60`, `hexShiftStep`,
  `hex3Shifts`, `fourierMatrixHex3`, `hex3OverlapCount`, `hex3CirculantEigenvalues`,
  `hex3FourierBasis`, `hex3FourierMatrix`.
* Source correspondence & errata: Section 3 (final paragraph, lines 283–284); errata: None.
-/
public section
namespace Papers.arxiv_2501_00182
open MeasureTheory Filter Topology
open scoped BigOperators Matrix
/-! ### 1. Regular Hexagon Tiling Subdivided into Six Equilateral Triangles -/
/-- Center `(3p, (if Even p then 0 else 3h) + 6qh)` of the `(p, q)`-th regular hexagon in `ℝ × ℝ`,
shifted horizontally by `-1` relative to the `TriangleTiling` origin so `(0, 0)` is a center. -/
noncomputable def hexCenter (p q : ℤ) : ℝ × ℝ :=
  (3 * (p : ℝ), (if Even p then 0 else 3 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight)
theorem hexCenter_def (p q : ℤ) : hexCenter p q = (3 * (p : ℝ),
    (if Even p then 0 else 3 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight) := by
  dsimp [hexCenter]
@[simp] theorem hexCenter_fst (p q : ℤ) : (hexCenter p q).1 = 3 * (p : ℝ) := by dsimp [hexCenter]
@[simp] theorem hexCenter_snd (p q : ℤ) : (hexCenter p q).2 =
    (if Even p then 0 else 3 * triThirdHeight) + 6 * (q : ℝ) * triThirdHeight := by
  dsimp [hexCenter]
@[simp] theorem hexCenter_zero_zero : hexCenter 0 0 = (0, 0) := by ext <;> simp
/-- Base triangle index in `TriangleTiling` corresponding to sector `s : Fin 6` around `(0, 0)`
after shifting by `(-1, 0)`. -/
def hexBaseTri : Fin 6 → TriIndex
  | 0 => (.down, -1, 0) | 1 => (.up, -2, 0) | 2 => (.down, -2, 0)
  | 3 => (.up, -1, 0) | 4 => (.down, 0, 0) | 5 => (.up, 0, 0)
theorem hexBaseTri_zero : hexBaseTri 0 = (.down, -1, 0) := by dsimp [hexBaseTri]
theorem hexBaseTri_one : hexBaseTri 1 = (.up, -2, 0) := by dsimp [hexBaseTri]
theorem hexBaseTri_two : hexBaseTri 2 = (.down, -2, 0) := by dsimp [hexBaseTri]
theorem hexBaseTri_three : hexBaseTri 3 = (.up, -1, 0) := by dsimp [hexBaseTri]
theorem hexBaseTri_four : hexBaseTri 4 = (.down, 0, 0) := by dsimp [hexBaseTri]
theorem hexBaseTri_five : hexBaseTri 5 = (.up, 0, 0) := by dsimp [hexBaseTri]
/-- Geometric centroid of sector `s : Fin 6` inside the central hexagon at `(0, 0)`. -/
noncomputable def hexSectorCenter (s : Fin 6) : ℝ × ℝ :=
  ((triCenter (hexBaseTri s)).1 + 1, (triCenter (hexBaseTri s)).2)
private lemma odd_two_mul_add_one (n : ℤ) : ¬ Even (2 * n + 1) := by intro ⟨k, hk⟩; omega
@[simp] theorem hexSectorCenter_zero : hexSectorCenter 0 = (0, 2 * triThirdHeight) := by
  ext <;> simp [hexSectorCenter, hexBaseTri]
@[simp] theorem hexSectorCenter_one : hexSectorCenter 1 = (-1, triThirdHeight) := by
  ext <;> simp [hexSectorCenter, hexBaseTri]; norm_num
@[simp] theorem hexSectorCenter_two : hexSectorCenter 2 = (-1, -triThirdHeight) := by
  ext <;> simp [hexSectorCenter, hexBaseTri]; norm_num
@[simp] theorem hexSectorCenter_three : hexSectorCenter 3 = (0, -2 * triThirdHeight) := by
  ext <;> simp [hexSectorCenter, hexBaseTri]
@[simp] theorem hexSectorCenter_four : hexSectorCenter 4 = (1, -triThirdHeight) := by
  ext <;> simp [hexSectorCenter, hexBaseTri]
@[simp] theorem hexSectorCenter_five : hexSectorCenter 5 = (1, triThirdHeight) := by
  ext <;> simp [hexSectorCenter, hexBaseTri]
/-- Bijection mapping hexagon-sector index `((p, q), s)` to the shifted `TriIndex`. -/
def hexToTriIndex (idx : (ℤ × ℤ) × Fin 6) : TriIndex :=
  let (p, q) := idx.1; let s := idx.2; let (k, a₀, _) := hexBaseTri s
  let dq : ℤ := if Even p then 0 else match s with | 0 | 1 | 5 => 1 | 2 | 3 | 4 => 0
  (k, a₀ + 3 * p, q + dq)
theorem hexToTriIndex_fst (idx : (ℤ × ℤ) × Fin 6) :
    (hexToTriIndex idx).1 = (hexBaseTri idx.2).1 := by dsimp [hexToTriIndex]
/-- Inverse map recovering the hexagon-sector index `((p, q), s)` from a shifted `TriIndex`. -/
def triToHexIndex (idx : TriIndex) : (ℤ × ℤ) × Fin 6 :=
  let (k, a, b) := idx; let p : ℤ := (a + 2) / 3; let a₀ : ℤ := a - 3 * p
  let s : Fin 6 := match k, a₀ with
    | .down, -1 => 0 | .up, -2 => 1 | .down, -2 => 2
    | .up, -1 => 3 | .down, 0 => 4 | .up, 0 => 5 | _, _ => 0
  let dq : ℤ := if Even p then 0 else match s with | 0 | 1 | 5 => 1 | 2 | 3 | 4 => 0
  ((p, b - dq), s)
@[simp] theorem triToHexIndex_hexToTriIndex (idx : (ℤ × ℤ) × Fin 6) :
    triToHexIndex (hexToTriIndex idx) = idx := by
  rcases idx with ⟨⟨p, q⟩, s⟩
  have hm2 : (-2 + 3 * p + 2) / 3 = p := by omega
  have hm1 : (-1 + 3 * p + 2) / 3 = p := by omega
  have hz : (0 + 3 * p + 2) / 3 = p := by omega
  fin_cases s <;>
    (dsimp [hexToTriIndex, triToHexIndex, hexBaseTri]
     simp only [hm2, hm1, hz, add_sub_cancel_right])
@[simp] theorem hexToTriIndex_triToHexIndex (idx : TriIndex) :
    hexToTriIndex (triToHexIndex idx) = idx := by
  rcases idx with ⟨k, a, b⟩
  have ha₀ : a - 3 * ((a + 2) / 3) = -2 ∨ a - 3 * ((a + 2) / 3) = -1 ∨
      a - 3 * ((a + 2) / 3) = 0 := by omega
  cases k <;> rcases ha₀ with h | h | h <;>
    (dsimp [triToHexIndex, hexToTriIndex, hexBaseTri]; simp only [h]; split_ifs <;>
      ext <;> dsimp <;> omega)
theorem hexToTriIndex_zero_zero (s : Fin 6) : hexToTriIndex ((0, 0), s) = hexBaseTri s := by
  fin_cases s <;> rfl

/-- Sector `s : Fin 6` of the central regular hexagon centered at `(0, 0)`. -/
def hexSector0 (s : Fin 6) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | (x.1 - 1, x.2) ∈ triTile (hexBaseTri s)}
/-- Triangle sector `idx = ((p, q), s)` of the `(p, q)`-th regular hexagon in `ℝ × ℝ`. -/
def hexTile (idx : (ℤ × ℤ) × Fin 6) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ | (x.1 - 1, x.2) ∈ triTile (hexToTriIndex idx)}
theorem hexTile_def (idx : (ℤ × ℤ) × Fin 6) :
    hexTile idx = {x : ℝ × ℝ | (x.1 - 1, x.2) ∈ triTile (hexToTriIndex idx)} := by
  dsimp [hexTile]
theorem hexSector0_eq_hexTile (s : Fin 6) : hexSector0 s = hexTile ((0, 0), s) := by
  fin_cases s <;> rfl
/-- Constructive assignment of the unique hexagon-sector index `((p, q), s)` containing `x`. -/
noncomputable def locateHex (x : ℝ × ℝ) : (ℤ × ℤ) × Fin 6 :=
  triToHexIndex (locateTri (x.1 - 1, x.2))
/-- Center `c(x)` of the unique regular hexagon in the tiling containing `x ∈ ℝ × ℝ`. -/
noncomputable def hexTileCenter (x : ℝ × ℝ) : ℝ × ℝ :=
  hexCenter (locateHex x).1.1 (locateHex x).1.2
theorem hexTileCenter_def (x : ℝ × ℝ) :
    hexTileCenter x = hexCenter (locateHex x).1.1 (locateHex x).1.2 := by dsimp [hexTileCenter]
/-- Every point `x ∈ ℝ × ℝ` belongs to `hexTile (locateHex x)`. -/
theorem mem_hexTile_locateHex (x : ℝ × ℝ) : x ∈ hexTile (locateHex x) := by
  dsimp [hexTile, locateHex]; rw [hexToTriIndex_triToHexIndex]
  exact mem_triTile_locateTri (x.1 - 1, x.2)
/-- Any hexagon sector containing `x ∈ ℝ × ℝ` agrees with `locateHex x`. -/
theorem eq_locateHex_of_mem_hexTile {x : ℝ × ℝ} {idx : (ℤ × ℤ) × Fin 6}
    (hx : x ∈ hexTile idx) : idx = locateHex x := by
  dsimp [hexTile] at hx; dsimp [locateHex]
  rw [← eq_locateTri_of_mem_triTile hx, triToHexIndex_hexToTriIndex]
/-- Distinct hexagon-sector indices determine pairwise disjoint tiles in `ℝ × ℝ`. -/
theorem hexTile_pairwiseDisjoint :
    Pairwise (fun idx₁ idx₂ ↦ Disjoint (hexTile idx₁) (hexTile idx₂)) := by
  intro idx₁ idx₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  exact hne ((eq_locateHex_of_mem_hexTile hx₁).trans (eq_locateHex_of_mem_hexTile hx₂).symm)
/-- The hexagonal sector tiles `hexTile idx` partition the entire plane `ℝ × ℝ`. -/
theorem iUnion_hexTile_eq_univ : (⋃ idx : (ℤ × ℤ) × Fin 6, hexTile idx) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨locateHex x,
    mem_hexTile_locateHex x⟩⟩
/-- Center of `hexTile ((p, q), s)` expressed as `hexCenter p q + hexSectorCenter s - (1, 0)`. -/
theorem triCenter_hexToTriIndex (idx : (ℤ × ℤ) × Fin 6) :
    triCenter (hexToTriIndex idx) =
      ((hexCenter idx.1.1 idx.1.2).1 + (hexSectorCenter idx.2).1 - 1,
       (hexCenter idx.1.1 idx.1.2).2 + (hexSectorCenter idx.2).2) := by
  rcases idx with ⟨⟨p, q⟩, s⟩
  have h2e : Even (2 : ℤ) := by decide
  have hm1 : ¬ Even (-1 : ℤ) := by decide
  have hm2 : Even (-2 : ℤ) := by decide
  have he1 : ¬ Even (1 : ℤ) := by decide
  have he3 : ¬ Even (3 : ℤ) := by decide
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩ <;>
    (try rw [← two_mul] at hp) <;> subst hp <;>
    fin_cases s <;> refine Prod.ext ?_ ?_ <;>
    (simp only [hexToTriIndex, hexBaseTri, triCenter_up, triCenter_down, triCenterUp_fst,
       triCenterUp_snd, triCenterDown_fst, triCenterDown_snd, hexCenter_fst, hexCenter_snd,
       hexSectorCenter_zero, hexSectorCenter_one, hexSectorCenter_two, hexSectorCenter_three,
       hexSectorCenter_four, hexSectorCenter_five, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.isValue, Int.even_mul, Int.even_add, h2e, hm1, hm2, he1, he3, true_or, or_true,
       or_self, not_true, iff_true, iff_false, ↓reduceIte, zero_add, add_zero, neg_mul,
       Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
     push_cast; linarith [three_mul_triThirdHeight])
theorem locateHex_sectorCenter (idx : (ℤ × ℤ) × Fin 6) :
    locateHex ((hexCenter idx.1.1 idx.1.2).1 + (hexSectorCenter idx.2).1,
       (hexCenter idx.1.1 idx.1.2).2 + (hexSectorCenter idx.2).2) = idx := by
  symm; apply eq_locateHex_of_mem_hexTile; dsimp [hexTile]
  rw [show ((hexCenter idx.1.1 idx.1.2).1 + (hexSectorCenter idx.2).1 - 1,
      (hexCenter idx.1.1 idx.1.2).2 + (hexSectorCenter idx.2).2) =
      triCenter (hexToTriIndex idx) from (triCenter_hexToTriIndex idx).symm]
  exact triCenter_mem_triTile (hexToTriIndex idx)
theorem hexTileCenter_sectorCenter (idx : (ℤ × ℤ) × Fin 6) :
    hexTileCenter ((hexCenter idx.1.1 idx.1.2).1 + (hexSectorCenter idx.2).1,
       (hexCenter idx.1.1 idx.1.2).2 + (hexSectorCenter idx.2).2) =
      hexCenter idx.1.1 idx.1.2 := by
  rw [hexTileCenter_def, locateHex_sectorCenter]
/-! ### 2. Expanding Dynamical System on Hexagon Tiling for Odd `Λ = 2m + 1` -/
/-- Piecewise-linear expanding map `x ↦ c_hex(x) + Λ (x - c_hex(x))` (`Nizheq:*`) with dilation
centered at the enclosing hexagon center `hexTileCenter x`. -/
noncomputable def hexMap (Λ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := dilateFrom (hexTileCenter x) Λ x
theorem hexMap_def (Λ : ℝ) (x : ℝ × ℝ) : hexMap Λ x = dilateFrom (hexTileCenter x) Λ x := by
  dsimp [hexMap]
/-- Predicate identifying vertices `(a, (3a + 6r)h)` (`a, r ∈ ℤ`) of the shifted equilateral
triangle grid underlying the hexagonal tiling. -/
def isHexGridVertex (v : ℝ × ℝ) : Prop :=
  ∃ a r : ℤ, v = ((a : ℝ), (3 * (a : ℝ) + 6 * (r : ℝ)) * triThirdHeight)
/-- The three geometric vertices of the sector triangle `hexTile idx`. -/
noncomputable def hexSectorVertices (idx : (ℤ × ℤ) × Fin 6) : List (ℝ × ℝ) :=
  let c := hexCenter idx.1.1 idx.1.2
  match idx.2 with
  | 0 => [c, (c.1 - 1, c.2 + 3 * triThirdHeight), (c.1 + 1, c.2 + 3 * triThirdHeight)]
  | 1 => [c, (c.1 - 1, c.2 + 3 * triThirdHeight), (c.1 - 2, c.2)]
  | 2 => [c, (c.1 - 2, c.2), (c.1 - 1, c.2 - 3 * triThirdHeight)]
  | 3 => [c, (c.1 - 1, c.2 - 3 * triThirdHeight), (c.1 + 1, c.2 - 3 * triThirdHeight)]
  | 4 => [c, (c.1 + 1, c.2 - 3 * triThirdHeight), (c.1 + 2, c.2)]
  | 5 => [c, (c.1 + 2, c.2), (c.1 + 1, c.2 + 3 * triThirdHeight)]
private lemma hexCenter_snd_axial (p q : ℤ) :
    (hexCenter p q).2 = (3 * ((p - 2 * (p / 2) : ℤ) : ℝ) + 6 * (q : ℝ)) * triThirdHeight := by
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
  · rw [← two_mul] at hp; subst hp; have hd : (2 * n) / 2 = n := by omega
    simp only [hexCenter_snd, even_two_mul, ↓reduceIte, hd]; push_cast; ring
  · subst hp; have hd : (2 * n + 1) / 2 = n := by omega
    simp only [hexCenter_snd, odd_two_mul_add_one, ↓reduceIte, hd]; push_cast; ring
private lemma hexCenter_int_pair (p q : ℤ) : hexCenter p q =
    (((3 * p : ℤ) : ℝ), ((3 * (p - 2 * (p / 2)) + 6 * q : ℤ) : ℝ) * triThirdHeight) := by
  ext <;> [simp [hexCenter_fst]; (rw [hexCenter_snd_axial]; push_cast; rfl)]
private lemma isHexGridVertex_of_offset (p q dx dy k : ℤ) (hk : dy - 3 * dx = 6 * k) :
    isHexGridVertex
      ((hexCenter p q).1 + (dx : ℝ), (hexCenter p q).2 + (dy : ℝ) * triThirdHeight) := by
  refine ⟨3 * p + dx, q - p - p / 2 + k, ?_⟩; ext
  · simp only [hexCenter_fst]; push_cast; ring
  · rw [hexCenter_snd_axial]
    have hcast : (3 * ((3 * p + dx : ℤ) : ℝ) + 6 * ((q - p - p / 2 + k : ℤ) : ℝ)) =
        3 * ((p - 2 * (p / 2) : ℤ) : ℝ) + 6 * (q : ℝ) + (dy : ℝ) := by
      exact_mod_cast (by omega :
        3 * (3 * p + dx) + 6 * (q - p - p / 2 + k) = 3 * (p - 2 * (p / 2)) + 6 * q + dy)
    rw [hcast]; ring
private lemma hexSectorVertex_offset (p q : ℤ) (s : Fin 6) {v : ℝ × ℝ}
    (hv : v ∈ hexSectorVertices ((p, q), s)) :
    ∃ dx dy k : ℤ, dy - 3 * dx = 6 * k ∧
      v = ((hexCenter p q).1 + (dx : ℝ), (hexCenter p q).2 + (dy : ℝ) * triThirdHeight) := by
  have hmk : ∀ (dx dy k : ℤ), dy - 3 * dx = 6 * k →
      v = ((hexCenter p q).1 + (dx : ℝ), (hexCenter p q).2 + (dy : ℝ) * triThirdHeight) →
      ∃ dx' dy' k' : ℤ, dy' - 3 * dx' = 6 * k' ∧
        v = ((hexCenter p q).1 + (dx' : ℝ), (hexCenter p q).2 + (dy' : ℝ) * triThirdHeight) :=
    fun dx dy k hk hv ↦ ⟨dx, dy, k, hk, hv⟩
  have h00 : v = hexCenter p q → _ :=
    fun hv ↦ hmk 0 0 0 (by omega) (by rw [hv]; ext <;> simp)
  have hm13 : v = ((hexCenter p q).1 - 1, (hexCenter p q).2 + 3 * triThirdHeight) → _ :=
    fun hv ↦ hmk (-1) 3 1 (by omega) (by rw [hv]; ext <;> (push_cast; ring))
  have h13 : v = ((hexCenter p q).1 + 1, (hexCenter p q).2 + 3 * triThirdHeight) → _ :=
    fun hv ↦ hmk 1 3 0 (by omega) (by rw [hv]; ext <;> (push_cast; ring))
  have hm20 : v = ((hexCenter p q).1 - 2, (hexCenter p q).2) → _ :=
    fun hv ↦ hmk (-2) 0 1 (by omega) (by rw [hv]; ext <;> (push_cast; ring))
  have hm1m3 : v = ((hexCenter p q).1 - 1, (hexCenter p q).2 - 3 * triThirdHeight) → _ :=
    fun hv ↦ hmk (-1) (-3) 0 (by omega) (by rw [hv]; ext <;> (push_cast; ring))
  have h1m3 : v = ((hexCenter p q).1 + 1, (hexCenter p q).2 - 3 * triThirdHeight) → _ :=
    fun hv ↦ hmk 1 (-3) (-1) (by omega) (by rw [hv]; ext <;> (push_cast; ring))
  have h20 : v = ((hexCenter p q).1 + 2, (hexCenter p q).2) → _ :=
    fun hv ↦ hmk 2 0 (-1) (by omega) (by rw [hv]; ext <;> (push_cast; ring))
  fin_cases s <;> dsimp only [hexSectorVertices] at hv <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  · rcases hv with rfl | rfl | rfl; exacts [h00 rfl, hm13 rfl, h13 rfl]
  · rcases hv with rfl | rfl | rfl; exacts [h00 rfl, hm13 rfl, hm20 rfl]
  · rcases hv with rfl | rfl | rfl; exacts [h00 rfl, hm20 rfl, hm1m3 rfl]
  · rcases hv with rfl | rfl | rfl; exacts [h00 rfl, hm1m3 rfl, h1m3 rfl]
  · rcases hv with rfl | rfl | rfl; exacts [h00 rfl, h1m3 rfl, h20 rfl]
  · rcases hv with rfl | rfl | rfl; exacts [h00 rfl, h20 rfl, h13 rfl]
/-- For every odd dilation factor `Λ = 2m + 1` (`m ∈ ℤ`), dilating any sector triangle
`hexTile ((p, q), s)` from `hexCenter p q` sends all three vertices onto shifted triangular
grid vertices (`hexMap` preserves the underlying grid). -/
theorem hexMap_odd_preserves_grid_vertices (m : ℤ) (idx : (ℤ × ℤ) × Fin 6)
    (v : ℝ × ℝ) (hv : v ∈ hexSectorVertices idx) :
    isHexGridVertex (dilateFrom (hexCenter idx.1.1 idx.1.2) (2 * (m : ℝ) + 1) v) := by
  rcases idx with ⟨⟨p, q⟩, s⟩; obtain ⟨dx, dy, k, hk, rfl⟩ := hexSectorVertex_offset p q s hv
  rw [show dilateFrom (hexCenter p q) (2 * (m : ℝ) + 1)
      ((hexCenter p q).1 + (dx : ℝ), (hexCenter p q).2 + (dy : ℝ) * triThirdHeight) =
      ((hexCenter p q).1 + (((2 * m + 1) * dx : ℤ) : ℝ),
       (hexCenter p q).2 + (((2 * m + 1) * dy : ℤ) : ℝ) * triThirdHeight) by
    ext <;> rw [dilateFrom_def] <;> dsimp <;> push_cast <;> ring]
  exact isHexGridVertex_of_offset p q ((2 * m + 1) * dx) ((2 * m + 1) * dy) ((2 * m + 1) * k)
    (by linear_combination (2 * m + 1) * hk)
/-- On any sector `hexTile idx`, `hexMap Λ` agrees with `dilateFrom (hexCenter idx.1.1 idx.1.2) Λ`,
mapping every point of `hexTile idx` to `dilateFrom` centered at `hexCenter idx.1.1 idx.1.2` and
expanding the enclosing sector by factor `Λ`. -/
theorem hexMap_eq_on_hexTile (Λ : ℝ) (idx : (ℤ × ℤ) × Fin 6) {x : ℝ × ℝ} (hx : x ∈ hexTile idx) :
    hexMap Λ x = dilateFrom (hexCenter idx.1.1 idx.1.2) Λ x := by
  rw [hexMap_def, hexTileCenter_def, ← eq_locateHex_of_mem_hexTile hx]
/-- Every point of `hexTile idx` maps under `hexMap (2m + 1)` onto a grid vertex when `x` is a
sector vertex lying inside `hexTile idx`, and for `x = hexSectorCenter idx.2 + hexCenter idx.1`,
`hexMap` dilates the sector centroid radially from `hexCenter idx.1.1 idx.1.2`. -/
theorem hexMap_odd_preserves_sectors (m : ℕ) (idx : (ℤ × ℤ) × Fin 6) :
    let c := hexCenter idx.1.1 idx.1.2
    let y₀ := (c.1 + (hexSectorCenter idx.2).1, c.2 + (hexSectorCenter idx.2).2)
    hexMap (2 * (m : ℝ) + 1) y₀ = dilateFrom c (2 * (m : ℝ) + 1) y₀ ∧
      (∀ v ∈ hexSectorVertices idx, isHexGridVertex (dilateFrom c (2 * (m : ℝ) + 1) v)) := by
  refine ⟨?_, fun v hv ↦ hexMap_odd_preserves_grid_vertices (m : ℤ) idx v hv⟩
  rw [hexMap_def, hexTileCenter_sectorCenter]
/-- Open interior of the sector triangle `hexTile idx`. -/
def hexInterior (idx : (ℤ × ℤ) × Fin 6) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ |
    let t := hexToTriIndex idx; let c := triCenter t
    let u₁ := (x.1 - 1) - c.1; let u₂ := x.2 - c.2
    match t.1 with
    | .up => -triThirdHeight < u₂ ∧ u₂ - 3 * triThirdHeight * u₁ < 2 * triThirdHeight ∧
        u₂ + 3 * triThirdHeight * u₁ < 2 * triThirdHeight
    | .down => u₂ < triThirdHeight ∧ -2 * triThirdHeight < u₂ + 3 * triThirdHeight * u₁ ∧
        -2 * triThirdHeight < u₂ - 3 * triThirdHeight * u₁}
theorem hexInterior_def (idx : (ℤ × ℤ) × Fin 6) : hexInterior idx =
    {x : ℝ × ℝ |
      let t := hexToTriIndex idx; let c := triCenter t
      let u₁ := (x.1 - 1) - c.1; let u₂ := x.2 - c.2
      match t.1 with
      | .up => -triThirdHeight < u₂ ∧ u₂ - 3 * triThirdHeight * u₁ < 2 * triThirdHeight ∧
          u₂ + 3 * triThirdHeight * u₁ < 2 * triThirdHeight
      | .down => u₂ < triThirdHeight ∧ -2 * triThirdHeight < u₂ + 3 * triThirdHeight * u₁ ∧
          -2 * triThirdHeight < u₂ - 3 * triThirdHeight * u₁} := by
  dsimp [hexInterior]; rfl
/-- Inverse branch of dilation by `Λ` centered at `hexCenter idx.1.1 idx.1.2`. -/
noncomputable def hexSectorPreimage (idx : (ℤ × ℤ) × Fin 6) (Λ : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  let c := hexCenter idx.1.1 idx.1.2; (c.1 + (y.1 - c.1) / Λ, c.2 + (y.2 - c.2) / Λ)
theorem hexSectorPreimage_def (idx : (ℤ × ℤ) × Fin 6) (Λ : ℝ) (y : ℝ × ℝ) :
    hexSectorPreimage idx Λ y =
      let c := hexCenter idx.1.1 idx.1.2; (c.1 + (y.1 - c.1) / Λ, c.2 + (y.2 - c.2) / Λ) := by
  dsimp [hexSectorPreimage]
/-- Discrete Perron–Frobenius transfer operator `(ℱ ρ)(y)` for the expanding map `hexMap Λ`,
summing `(1 / Λ²) ρ(x)` over all interior preimage branches `x ∈ (hexMap Λ)⁻¹({y})`. -/
noncomputable def perronFrobeniusHex (Λ : ℝ) (ρ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  (by classical exact ∑' idx : (ℤ × ℤ) × Fin 6,
    if hexSectorPreimage idx Λ y ∈ hexInterior idx then
      (1 / Λ ^ 2) * ρ (hexSectorPreimage idx Λ y) else 0)
theorem perronFrobeniusHex_def (Λ : ℝ) (ρ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    perronFrobeniusHex Λ ρ y = (by classical exact ∑' idx : (ℤ × ℤ) × Fin 6,
      (if hexSectorPreimage idx Λ y ∈ hexInterior idx then
        (1 / Λ ^ 2) * ρ (hexSectorPreimage idx Λ y) else 0)) := by
  dsimp [perronFrobeniusHex]
/-- A density `ρ : ℝ × ℝ → ℝ` is piecewise-constant on the 6-sector hexagonal tiling if it is
constant on the interior `hexInterior idx` of every sector triangle `idx`. -/
def isPiecewiseConstHex (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ idx : (ℤ × ℤ) × Fin 6, ∀ x₁ x₂ : ℝ × ℝ,
    x₁ ∈ hexInterior idx → x₂ ∈ hexInterior idx → ρ x₁ = ρ x₂
theorem isPiecewiseConstHex_def (ρ : ℝ × ℝ → ℝ) :
    isPiecewiseConstHex ρ ↔ ∀ idx : (ℤ × ℤ) × Fin 6, ∀ x₁ x₂ : ℝ × ℝ,
      x₁ ∈ hexInterior idx → x₂ ∈ hexInterior idx → ρ x₁ = ρ x₂ := by
  dsimp [isPiecewiseConstHex]; rfl
private noncomputable def hexL1 (x : ℝ × ℝ) : ℝ := x.2 / (3 * triThirdHeight)
private noncomputable def hexL2 (x : ℝ × ℝ) : ℝ := (x.2 / triThirdHeight - 3 * x.1) / 6
private noncomputable def hexL3 (x : ℝ × ℝ) : ℝ := (x.2 / triThirdHeight + 3 * x.1) / 6
private def hexCenterL (p q : ℤ) : ℤ × ℤ × ℤ :=
  let k : ℤ := if Even p then 0 else 1; let n : ℤ := p / 2
  (k + 2 * q, q - 3 * n - k, q + 3 * n + 2 * k)
private def hexCellBounds (idx : (ℤ × ℤ) × Fin 6) : ℤ × ℤ × ℤ :=
  let (c1, c2, c3) := hexCenterL idx.1.1 idx.1.2
  match idx.2 with
  | 0 => (c1, c2, c3) | 1 => (c1, c2, c3 - 1) | 2 => (c1 - 1, c2, c3 - 1)
  | 3 => (c1 - 1, c2 - 1, c3 - 1) | 4 => (c1 - 1, c2 - 1, c3) | 5 => (c1, c2 - 1, c3)
private lemma hexCenterL_eval (p q : ℤ) :
    hexL1 (hexCenter p q) = ((hexCenterL p q).1 : ℝ) ∧
    hexL2 (hexCenter p q) = ((hexCenterL p q).2.1 : ℝ) ∧
    hexL3 (hexCenter p q) = ((hexCenterL p q).2.2 : ℝ) := by
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  rcases Int.even_or_odd p with ⟨n, hp⟩ | ⟨n, hp⟩
  · rw [← two_mul] at hp; subst hp; have hd : (2 * n) / 2 = n := by omega
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [hexL1, hexL2, hexL3, hexCenterL] <;>
      simp only [hexCenter_fst, hexCenter_snd, even_two_mul, ↓reduceIte, hd] <;>
      push_cast <;> field_simp [hne] <;> ring
  · subst hp; have hd : (2 * n + 1) / 2 = n := by omega
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [hexL1, hexL2, hexL3, hexCenterL] <;>
      simp only [hexCenter_fst, hexCenter_snd, odd_two_mul_add_one, ↓reduceIte, hd] <;>
      push_cast <;> field_simp [hne] <;> ring
private lemma hex_up_cell_iff {h d1 d2 d3 : ℝ} (hh : 0 < h) (hd : d1 = d2 + d3) :
    (-h < 3 * h * d1 - h ∧ (3 * h * d1 - h) - 3 * h * ((d3 - d2) - (-1)) < 2 * h ∧
      (3 * h * d1 - h) + 3 * h * ((d3 - d2) - (-1)) < 2 * h) ↔
    (0 < d1 ∧ d1 < 1 ∧ 0 < d2 ∧ d2 < 1 ∧ -1 < d3 ∧ d3 < 0) := by
  subst hd
  have h1 : -h < 3 * h * (d2 + d3) - h ↔ 0 < d2 + d3 := ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have h2 : (3 * h * (d2 + d3) - h) - 3 * h * ((d3 - d2) - (-1)) < 2 * h ↔ d2 < 1 :=
    ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have h3 : (3 * h * (d2 + d3) - h) + 3 * h * ((d3 - d2) - (-1)) < 2 * h ↔ d3 < 0 :=
    ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  rw [h1, h2, h3]; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, by linarith, by linarith, b, by linarith, c⟩,
    fun ⟨a, _, _, b, _, c⟩ ↦ ⟨a, b, c⟩⟩
private lemma hex_down_cell_iff {h d1 d2 d3 : ℝ} (hh : 0 < h) (hd : d1 = d2 + d3) :
    (3 * h * d1 - 2 * h < h ∧ -2 * h < (3 * h * d1 - 2 * h) + 3 * h * (d3 - d2) ∧
      -2 * h < (3 * h * d1 - 2 * h) - 3 * h * (d3 - d2)) ↔
    (0 < d1 ∧ d1 < 1 ∧ 0 < d2 ∧ d2 < 1 ∧ 0 < d3 ∧ d3 < 1) := by
  subst hd
  have h1 : 3 * h * (d2 + d3) - 2 * h < h ↔ d2 + d3 < 1 :=
    ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have h2 : -2 * h < (3 * h * (d2 + d3) - 2 * h) + 3 * h * (d3 - d2) ↔ 0 < d3 :=
    ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  have h3 : -2 * h < (3 * h * (d2 + d3) - 2 * h) - 3 * h * (d3 - d2) ↔ 0 < d2 :=
    ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  rw [h1, h2, h3]; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, a, c, by linarith, b, by linarith⟩,
    fun ⟨_, a, c, _, b, _⟩ ↦ ⟨a, b, c⟩⟩
private lemma mem_hexInterior_iff_cellBounds (idx : (ℤ × ℤ) × Fin 6) (x : ℝ × ℝ) :
    x ∈ hexInterior idx ↔
      let b := hexCellBounds idx; (b.1 : ℝ) < hexL1 x ∧ hexL1 x < (b.1 : ℝ) + 1 ∧
      (b.2.1 : ℝ) < hexL2 x ∧ hexL2 x < (b.2.1 : ℝ) + 1 ∧
      (b.2.2 : ℝ) < hexL3 x ∧ hexL3 x < (b.2.2 : ℝ) + 1 := by
  have hh : 0 < triThirdHeight := triThirdHeight_pos
  have hne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  rcases idx with ⟨⟨p, q⟩, s⟩; obtain ⟨hc1, hc2, hc3⟩ := hexCenterL_eval p q
  set d1 : ℝ := hexL1 x - (hexCenterL p q).1; set d2 : ℝ := hexL2 x - (hexCenterL p q).2.1
  set d3 : ℝ := hexL3 x - (hexCenterL p q).2.2
  have hx1 : (x.1 - 1) - (triCenter (hexToTriIndex ((p, q), s))).1 =
      (d3 - d2) - (hexSectorCenter s).1 := by
    rw [triCenter_hexToTriIndex]; dsimp [d2, d3]; rw [← hc2, ← hc3]; dsimp [hexL2, hexL3]; ring
  have hx2 : x.2 - (triCenter (hexToTriIndex ((p, q), s))).2 =
      3 * triThirdHeight * d1 - (hexSectorCenter s).2 := by
    rw [triCenter_hexToTriIndex]; dsimp [d1]; rw [← hc1]; dsimp [hexL1]; field_simp [hne]; ring
  have hd123 : d1 = d2 + d3 := by
    dsimp [d1, d2, d3]; rw [← hc1, ← hc2, ← hc3]; dsimp [hexL1, hexL2, hexL3]; ring
  have h6 : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      (a1 < d1 ∧ d1 < a2 ∧ b1 < d2 ∧ d2 < b2 ∧ a3 < d3 ∧ d3 < b3) ↔
      ((hexCenterL p q).1 + a1 < hexL1 x ∧ hexL1 x < (hexCenterL p q).1 + a2 ∧
       (hexCenterL p q).2.1 + b1 < hexL2 x ∧ hexL2 x < (hexCenterL p q).2.1 + b2 ∧
       (hexCenterL p q).2.2 + a3 < hexL3 x ∧ hexL3 x < (hexCenterL p q).2.2 + b3) := by
    intro a1 a2 a3 b1 b2 b3; dsimp [d1, d2, d3]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hsh : ∀ {P1 P2 P3 Q1 Q2 Q3 R1 R2 R3 : Prop},
      (P1 ∧ P2 ∧ P3 ↔ Q1 ∧ Q2 ∧ Q3) → (P1 ∧ P2 ∧ P3 ↔ R1 ∧ R2 ∧ R3) →
      (R1 ∧ R2 ∧ R3 ↔ Q1 ∧ Q2 ∧ Q3) := fun h1 h2 ↦ h2.symm.trans h1
  dsimp [hexInterior]; rw [hx1, hx2]
  fin_cases s <;>
    dsimp only [hexToTriIndex, hexBaseTri, hexCellBounds, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Int.cast_sub, Int.cast_one]
  · simp only [hexSectorCenter_zero, sub_zero]
    simpa using (hex_down_cell_iff hh hd123).trans (h6 0 1 0 0 1 1)
  · simp only [hexSectorCenter_one]
    simpa [sub_eq_add_neg] using (hex_up_cell_iff hh hd123).trans (h6 0 1 (-1) 0 1 0)
  · simp only [hexSectorCenter_two]
    refine hsh ((hex_down_cell_iff hh (by linarith : d1 + 1 = d2 + (d3 + 1))).trans
      (by simpa [sub_eq_add_neg, add_assoc, neg_lt_iff_pos_add] using h6 (-1) 0 (-1) 0 1 0))
      (by constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith)
  · simp only [hexSectorCenter_three, sub_zero]
    refine hsh ((hex_up_cell_iff hh (by linarith : d1 + 1 = (d2 + 1) + d3)).trans
      (by simpa [sub_eq_add_neg, add_assoc, neg_lt_iff_pos_add] using h6 (-1) 0 (-1) (-1) 0 0))
      (by constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith)
  · simp only [hexSectorCenter_four]
    refine hsh ((hex_down_cell_iff hh (by linarith : d1 + 1 = (d2 + 1) + d3)).trans
      (by simpa [sub_eq_add_neg, add_assoc, neg_lt_iff_pos_add] using h6 (-1) 0 0 (-1) 0 1))
      (by constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith)
  · simp only [hexSectorCenter_five]
    refine hsh ((hex_up_cell_iff hh (by linarith : d1 = (d2 + 1) + (d3 - 1))).trans
      (by simpa [sub_eq_add_neg, add_assoc, neg_lt_iff_pos_add] using h6 0 1 0 (-1) 0 1))
      (by constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith)
private lemma int_open_interval_mem {A B k : ℤ} {r : ℝ}
    (hr1 : (k : ℝ) < r) (hr2 : r < (k : ℝ) + 1) :
    ((A : ℝ) < r ∧ r < (B : ℝ)) ↔ (A ≤ k ∧ k + 1 ≤ B) := by
  refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦
    ⟨lt_of_le_of_lt (by exact_mod_cast ha) hr1, lt_of_lt_of_le hr2 (by exact_mod_cast hb)⟩⟩
  have : A < k + 1 ∧ k < B := ⟨by exact_mod_cast ha.trans hr2, by exact_mod_cast hr1.trans hb⟩
  exact ⟨by omega, by omega⟩
private lemma hexPreimage_mem_hexInterior_iff (m : ℕ) (idx idx' : (ℤ × ℤ) × Fin 6)
    {y : ℝ × ℝ} (hy : y ∈ hexInterior idx') :
    hexSectorPreimage idx (2 * (m : ℝ) + 1) y ∈ hexInterior idx ↔
      let Λ : ℤ := 2 * (m : ℤ) + 1; let c := hexCenterL idx.1.1 idx.1.2
      let b := hexCellBounds idx; let k := hexCellBounds idx'
      (c.1 + Λ * (b.1 - c.1) ≤ k.1 ∧ k.1 + 1 ≤ c.1 + Λ * (b.1 + 1 - c.1)) ∧
      (c.2.1 + Λ * (b.2.1 - c.2.1) ≤ k.2.1 ∧ k.2.1 + 1 ≤ c.2.1 + Λ * (b.2.1 + 1 - c.2.1)) ∧
      (c.2.2 + Λ * (b.2.2 - c.2.2) ≤ k.2.2 ∧ k.2.2 + 1 ≤ c.2.2 + Λ * (b.2.2 + 1 - c.2.2)) := by
  have hΛ : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [mem_hexInterior_iff_cellBounds]
  obtain ⟨hy1l, hy1r, hy2l, hy2r, hy3l, hy3r⟩ := (mem_hexInterior_iff_cellBounds idx' y).mp hy
  obtain ⟨hc1, hc2, hc3⟩ := hexCenterL_eval idx.1.1 idx.1.2
  have hpre : hexL1 (hexSectorPreimage idx (2 * (m : ℝ) + 1) y) = (hexCenterL idx.1.1 idx.1.2).1 +
        (hexL1 y - (hexCenterL idx.1.1 idx.1.2).1) / (2 * (m : ℝ) + 1) ∧
      hexL2 (hexSectorPreimage idx (2 * (m : ℝ) + 1) y) = (hexCenterL idx.1.1 idx.1.2).2.1 +
        (hexL2 y - (hexCenterL idx.1.1 idx.1.2).2.1) / (2 * (m : ℝ) + 1) ∧
      hexL3 (hexSectorPreimage idx (2 * (m : ℝ) + 1) y) = (hexCenterL idx.1.1 idx.1.2).2.2 +
        (hexL3 y - (hexCenterL idx.1.1 idx.1.2).2.2) / (2 * (m : ℝ) + 1) :=
    ⟨by rw [← hc1]; dsimp [hexL1, hexSectorPreimage]; ring,
     by rw [← hc2]; dsimp [hexL2, hexSectorPreimage]; ring,
     by rw [← hc3]; dsimp [hexL3, hexSectorPreimage]; ring⟩
  have hcoord : ∀ (c a k : ℤ) (r : ℝ), (k : ℝ) < r → r < (k : ℝ) + 1 →
      (((a : ℝ) < (c : ℝ) + (r - (c : ℝ)) / (2 * (m : ℝ) + 1) ∧
        (c : ℝ) + (r - (c : ℝ)) / (2 * (m : ℝ) + 1) < (a : ℝ) + 1) ↔
       (c + (2 * (m : ℤ) + 1) * (a - c) ≤ k ∧ k + 1 ≤ c + (2 * (m : ℤ) + 1) * (a + 1 - c))) := by
    intro c a k r hkl hkr; refine (and_congr ?_ ?_).trans (int_open_interval_mem hkl hkr)
    · push_cast; rw [add_comm (c : ℝ), ← sub_lt_iff_lt_add, lt_div_iff₀ hΛ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · push_cast; rw [add_comm (c : ℝ), ← lt_sub_iff_add_lt, div_lt_iff₀ hΛ]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  dsimp only; rw [hpre.1, hpre.2.1, hpre.2.2]
  have e1 := hcoord (hexCenterL idx.1.1 idx.1.2).1 (hexCellBounds idx).1
    (hexCellBounds idx').1 (hexL1 y) hy1l hy1r
  have e2 := hcoord (hexCenterL idx.1.1 idx.1.2).2.1 (hexCellBounds idx).2.1
    (hexCellBounds idx').2.1 (hexL2 y) hy2l hy2r
  have e3 := hcoord (hexCenterL idx.1.1 idx.1.2).2.2 (hexCellBounds idx).2.2
    (hexCellBounds idx').2.2 (hexL3 y) hy3l hy3r
  refine ⟨fun h ↦
      ⟨e1.mp ⟨h.1, h.2.1⟩, e2.mp ⟨h.2.2.1, h.2.2.2.1⟩, e3.mp ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨(e1.mpr h1).1, (e1.mpr h1).2, (e2.mpr h2).1, (e2.mpr h2).2,
      (e3.mpr h3).1, (e3.mpr h3).2⟩⟩
/-- For every odd dilation factor `Λ = 2m + 1`, the Perron–Frobenius operator
`perronFrobeniusHex Λ` preserves the space of piecewise-constant densities on the 6-sector
regular hexagonal tiling (`isPiecewiseConstHex`). -/
theorem perronFrobeniusHexOdd_preserves_piecewiseConst (m : ℕ)
    {ρ : ℝ × ℝ → ℝ} (hρ : isPiecewiseConstHex ρ) :
    isPiecewiseConstHex (perronFrobeniusHex (2 * (m : ℝ) + 1) ρ) := by
  classical
  intro idx' y₁ y₂ hy₁ hy₂; dsimp [perronFrobeniusHex]; refine tsum_congr fun idx ↦ ?_
  have hiff : hexSectorPreimage idx (2 * (m : ℝ) + 1) y₁ ∈ hexInterior idx ↔
      hexSectorPreimage idx (2 * (m : ℝ) + 1) y₂ ∈ hexInterior idx :=
    (hexPreimage_mem_hexInterior_iff m idx idx' hy₁).trans
      (hexPreimage_mem_hexInterior_iff m idx idx' hy₂).symm
  by_cases h1 : hexSectorPreimage idx (2 * (m : ℝ) + 1) y₁ ∈ hexInterior idx
  · have h2 := hiff.mp h1; simp only [h1, h2, ↓reduceIte, hρ idx _ _ h1 h2]
  · simp only [h1, mt hiff.mpr h1, ↓reduceIte]
/-! ### 3. `Λ = 3` Lattice Generators and `6 × 6` Fourier Basis Definitions -/
/-- The `9` lattice-sector shifts `(dp, dq, s') : (ℤ × ℤ) × Fin 6` into which sector `0`
(`(0, 2h)`) expands under `hexMap 3` (`Λ = 3`). -/
def hex3Shifts0 : List ((ℤ × ℤ) × Fin 6) :=
  [((0, 0), 0), ((0, 1), 3), ((0, 1), 2), ((0, 1), 4),
   ((-1, 1), 4), ((1, 1), 2), ((0, 1), 1), ((0, 1), 0), ((0, 1), 5)]
theorem hex3Shifts0_def : hex3Shifts0 =
    [((0, 0), 0), ((0, 1), 3), ((0, 1), 2), ((0, 1), 4),
     ((-1, 1), 4), ((1, 1), 2), ((0, 1), 1), ((0, 1), 0), ((0, 1), 5)] := by
  dsimp [hex3Shifts0]
/-- Counterclockwise `60°` rotation on hexagonal lattice indices `(p, q) : ℤ × ℤ`,
corresponding in axial coordinates `(p, r = q - p / 2)` to `(p, r) ↦ (-r, p + r)`. -/
def hexLatticeRot60 (pq : ℤ × ℤ) : ℤ × ℤ :=
  let r := pq.2 - pq.1 / 2; (-r, pq.1 + r + (-r) / 2)
theorem hexLatticeRot60_def (pq : ℤ × ℤ) :
    hexLatticeRot60 pq = let r := pq.2 - pq.1 / 2; (-r, pq.1 + r + (-r) / 2) := by
  dsimp [hexLatticeRot60]
/-- Single `60°` sector rotation step `(dp, dq, s') ↦ (hexLatticeRot60 (dp, dq), s' + 1)`. -/
def hexShiftStep (item : (ℤ × ℤ) × Fin 6) : (ℤ × ℤ) × Fin 6 := (hexLatticeRot60 item.1, item.2 + 1)
theorem hexShiftStep_def (item : (ℤ × ℤ) × Fin 6) :
    hexShiftStep item = (hexLatticeRot60 item.1, item.2 + 1) := by dsimp [hexShiftStep]
/-- The `9` lattice-sector shifts for sector `s : Fin 6` generated by `s`-fold `60°` rotation. -/
def hex3Shifts (s : Fin 6) : List ((ℤ × ℤ) × Fin 6) :=
  hex3Shifts0.map (Nat.iterate hexShiftStep s.val)
theorem hex3Shifts_def (s : Fin 6) :
    hex3Shifts s = hex3Shifts0.map (Nat.iterate hexShiftStep s.val) := by
  dsimp [hex3Shifts]
/-- The `6 × 6` Fourier transfer matrix `Ẽ(λ)` for the regular hexagonal tiling at `Λ = 3`. -/
noncomputable def fourierMatrixHex3 (lam : ℝ × ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun s' s ↦ (1 / 9 : ℂ) * ((hex3Shifts s).map fun item ↦ if item.2 = s' then
    Complex.exp (Complex.I * ((lam.1 * (hexCenter item.1.1 item.1.2).1 +
      lam.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).sum
@[simp] theorem fourierMatrixHex3_apply (lam : ℝ × ℝ) (s' s : Fin 6) :
    fourierMatrixHex3 lam s' s = (1 / 9 : ℂ) * ((hex3Shifts s).map fun item ↦ if item.2 = s' then
      Complex.exp (Complex.I * ((lam.1 * (hexCenter item.1.1 item.1.2).1 +
        lam.2 * (hexCenter item.1.1 item.1.2).2 : ℝ) : ℂ)) else 0).sum := by
  dsimp [fourierMatrixHex3]
/-- Circulant multiplicity profile `c = (2, 1, 2, 1, 2, 1)` of sector transitions at `λ = 0`. -/
noncomputable def hex3OverlapCount : Fin 6 → ℂ
  | 0 => 2 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1
theorem hex3OverlapCount_zero : hex3OverlapCount 0 = 2 := by dsimp [hex3OverlapCount]
theorem hex3OverlapCount_one : hex3OverlapCount 1 = 1 := by dsimp [hex3OverlapCount]
theorem hex3OverlapCount_two : hex3OverlapCount 2 = 2 := by dsimp [hex3OverlapCount]
theorem hex3OverlapCount_three : hex3OverlapCount 3 = 1 := by dsimp [hex3OverlapCount]
theorem hex3OverlapCount_four : hex3OverlapCount 4 = 2 := by dsimp [hex3OverlapCount]
theorem hex3OverlapCount_five : hex3OverlapCount 5 = 1 := by dsimp [hex3OverlapCount]
/-- The six circulant eigenvalues `1, 0, 0, 1/3, 0, 0` of `fourierMatrixHex3 (0, 0)`. -/
noncomputable def hex3CirculantEigenvalues (k : Fin 6) : ℂ :=
  match k.val with | 0 => 1 | 3 => 1 / 3 | _ => 0
theorem hex3CirculantEigenvalues_def (k : Fin 6) :
    hex3CirculantEigenvalues k = match k.val with | 0 => 1 | 3 => 1 / 3 | _ => 0 := by
  dsimp [hex3CirculantEigenvalues]; rfl
private noncomputable def hex3Omega : ℂ :=
  (1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I
/-- Unitary `6 × 6` discrete Fourier mode `u_k(s) = 6⁻¹/² (1/2 + i√3/2)^(k s)`. -/
noncomputable def hex3FourierBasis (k s : Fin 6) : ℂ :=
  ((1 / Real.sqrt 6 : ℝ) : ℂ) * hex3Omega ^ (k.val * s.val)
theorem hex3FourierBasis_def (k s : Fin 6) : hex3FourierBasis k s = ((1 / Real.sqrt 6 : ℝ) : ℂ) *
    ((1 / 2 : ℂ) + (3 / 2 : ℂ) * (triThirdHeight : ℂ) * Complex.I) ^ (k.val * s.val) := by
  dsimp [hex3FourierBasis, hex3Omega]
/-- The `6 × 6` unitary Fourier basis matrix diagonalizing `fourierMatrixHex m (0, 0)`. -/
noncomputable def hex3FourierMatrix : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of hex3FourierBasis
theorem hex3FourierMatrix_def (k s : Fin 6) :
    hex3FourierMatrix k s = hex3FourierBasis k s := by dsimp [hex3FourierMatrix]
end Papers.arxiv_2501_00182
end
