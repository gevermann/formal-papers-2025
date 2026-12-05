module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Green, Yadunand Sreelesh, Saanvi
   Arora, "Enumeration formulas for (3, 6)-fullerenes", arXiv:2501.09170 (v3),
   https://arxiv.org/abs/2501.09170, DOI: https://doi.org/10.61091/ars167-01. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Papers.arxiv_2501_09170.HexagonalTiling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean Geometry of Regular Hexagon Tiles and Their Isometries

Formalizes the Voronoi hexagon tiles `hexTile c` of `Plane` (`arXiv:2501.09170v3`) on top of
`PaperLib`'s canonical `Metric.voronoiCell`, characterizes the six unit-norm vertices and
diameter-2 pairs of `hexTile (0, 0)`, proves `D₆` rigidity for isometries fixing `hexTile (0, 0)`,
and characterizes tile-preserving isometries via center maps.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2501_09170

/-! ### Voronoi Hexagon Tiles and Translation -/

/-- The closed regular hexagon tile in `Plane` centered at `hexCenter c`, defined as the Voronoi
cell `Metric.voronoiCell` of `hexCenter c` with respect to the hexagon center lattice
`hexCenter '' Set.univ`. -/
@[expose] noncomputable def hexTile (c : HexCoord) : Set Plane :=
  Metric.voronoiCell (hexCenter '' Set.univ) (hexCenter c)

/-- Membership characterization for `hexTile`. -/
theorem mem_hexTile_iff (c : HexCoord) (x : Plane) :
    x ∈ hexTile c ↔ ∀ d : HexCoord, dist x (hexCenter c) ≤ dist x (hexCenter d) := by
  rw [hexTile, Metric.mem_voronoiCell_iff]
  exact ⟨fun h d => h _ ⟨d, Set.mem_univ d, rfl⟩, by rintro h _ ⟨d, -, rfl⟩; exact h d⟩

private lemma isometry_symm_image_eq (t : Plane ≃ᵢ Plane) (S₁ S₂ : Set Plane)
    (hS : t '' S₁ = S₂) : t.symm '' S₂ = S₁ := by
  have him := congrArg (Set.image t.symm) hS
  rw [← Set.image_comp, (funext fun x => t.symm_apply_apply x : (t.symm : Plane → Plane) ∘ t = id),
    Set.image_id] at him; exact him.symm

private lemma hexTile_image_of_center_map (t : Plane ≃ᵢ Plane) (c c' : HexCoord)
    (hc : t (hexCenter c) = hexCenter c')
    (hC : t '' (hexCenter '' Set.univ) = hexCenter '' Set.univ) :
    t '' hexTile c = hexTile c' := by
  calc t '' hexTile c
      = t '' Metric.voronoiCell (hexCenter '' Set.univ) (hexCenter c) := rfl
    _ = Metric.voronoiCell (t '' (hexCenter '' Set.univ)) (t (hexCenter c)) :=
        (Metric.voronoiCell_image_isometryEquiv t (hexCenter '' Set.univ) (hexCenter c)).symm
    _ = Metric.voronoiCell (hexCenter '' Set.univ) (hexCenter c') := by rw [hC, hc]
    _ = hexTile c' := rfl

/-- Every hexagon tile `hexTile c` is the translate of `hexTile (0, 0)` by `hexCenter c`. -/
theorem hexTile_eq_translate_zero (c : HexCoord) :
    hexTile c = (hexTranslate c) '' hexTile (0, 0) :=
  (hexTile_image_of_center_map (hexTranslate c) (0, 0) c
    (by rw [hexTranslate_hexCenter]; simp) (hexTranslate_image_hexCenter c)).symm

/-! ### Norm Bound on the Central Hexagon Tile -/

private lemma eq_of_sum_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

private lemma voronoi_unit_ineq {x : Plane} (hx : x ∈ hexTile (0, 0)) (u v : ℤ)
    (huv : u ^ 2 + u * v + v ^ 2 = 1) :
    3 * (u : ℝ) * x 0 + Real.sqrt 3 * ((u : ℝ) + 2 * (v : ℝ)) * x 1 ≤ 3 := by
  have hsq : ‖x‖ ^ 2 ≤ ‖x - hexCenter (u, v)‖ ^ 2 := by
    rw [sq, sq, ← dist_zero_right x, ← dist_eq_norm x (hexCenter (u, v))]
    exact mul_self_le_mul_self dist_nonneg (by simpa using (mem_hexTile_iff (0, 0) x).mp hx (u, v))
  have hnsq : ‖hexCenter (u, v)‖ ^ 2 = 3 := by
    rw [norm_sq_hexCenter, show (u : ℝ) ^ 2 + u * v + v ^ 2 = 1 by exact_mod_cast huv]; ring
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hexCenter_apply_zero,
    hexCenter_apply_one] at hnsq
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at hsq
  simp only [PiLp.sub_apply, hexCenter_apply_zero, hexCenter_apply_one] at hsq; linarith

private lemma hexTile_zero_norm_sq_dichotomy {x : Plane} (hx : x ∈ hexTile (0, 0)) :
    ‖x‖ ^ 2 ≤ 1 ∧
      (‖x‖ ^ 2 = 1 → (|x 1| = 0 ∧ |x 0| = 1) ∨ (|x 1| = Real.sqrt 3 / 2 ∧ |x 0| = 1 / 2)) := by
  have f := voronoi_unit_ineq hx
  have h01 := f 0 1 (by norm_num); have h0m1 := f 0 (-1) (by norm_num)
  have h10 := f 1 0 (by norm_num); have hm10 := f (-1) 0 (by norm_num)
  have h1m1 := f 1 (-1) (by norm_num); have hm11 := f (-1) 1 (by norm_num)
  norm_num at h01 h0m1 h10 hm10 h1m1 hm11
  have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : 2 * |x 1| ≤ Real.sqrt 3 := le_of_mul_le_mul_left (by
    rcases le_total (x 1) 0 with h | h <;> [rw [abs_of_nonpos h]; rw [abs_of_nonneg h]] <;>
      nlinarith [hsqrt_sq]) (by positivity : 0 < Real.sqrt 3)
  have h9a : 9 * |x 0| ^ 2 ≤ (3 - Real.sqrt 3 * |x 1|) ^ 2 := by
    have hab : 3 * |x 0| ≤ 3 - Real.sqrt 3 * |x 1| := by
      rcases le_total (x 0) 0 with h0 | h0 <;> rcases le_total (x 1) 0 with h1 | h1 <;>
        simp only [abs_of_nonpos, abs_of_nonneg, *] <;> linarith
    nlinarith [show 0 ≤ 3 * |x 0| by positivity]
  have hnsq : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs, sq_abs]
  have h9norm : 9 * ‖x‖ ^ 2 ≤ 9 - 6 * |x 1| * (Real.sqrt 3 - 2 * |x 1|) := by
    rw [hnsq]; nlinarith [hsqrt_sq]
  have hprod : 0 ≤ 6 * |x 1| * (Real.sqrt 3 - 2 * |x 1|) := mul_nonneg (by positivity) (by linarith)
  refine ⟨by linarith, fun h1 => ?_⟩
  rcases mul_eq_zero.mp (by linarith : |x 1| * (Real.sqrt 3 - 2 * |x 1|) = 0) with hb0 | hb_half
  · left; rw [hnsq, hb0] at h1; exact ⟨hb0, by nlinarith [abs_nonneg (x 0)]⟩
  · right; have hb_eq : |x 1| = Real.sqrt 3 / 2 := by linarith
    rw [hnsq, hb_eq] at h1; exact ⟨hb_eq, by nlinarith [abs_nonneg (x 0), hsqrt_sq]⟩

/-- Every point in the central hexagon tile `hexTile (0, 0)` has Euclidean norm at most `1`. -/
theorem hexTile_zero_norm_le_one (x : Plane) (hx : x ∈ hexTile (0, 0)) : ‖x‖ ≤ 1 := by
  have hsq : ‖x‖ ^ 2 ≤ 1 := (hexTile_zero_norm_sq_dichotomy hx).1; nlinarith [norm_nonneg x]

/-! ### Vertices and Diameter-2 Pairs of `hexTile (0, 0)` -/

/-- The six unit-norm vertices of the central regular hexagon tile `hexTile (0, 0)`. -/
@[expose] noncomputable def hexTileVerticesZero : Set Plane :=
  { mkPlane 1 0, mkPlane (1 / 2) (-Real.sqrt 3 / 2), mkPlane (-1 / 2) (-Real.sqrt 3 / 2),
    mkPlane (-1) 0, mkPlane (-1 / 2) (Real.sqrt 3 / 2), mkPlane (1 / 2) (Real.sqrt 3 / 2) }

/-- Explicit disjunction characterizing membership in `hexTileVerticesZero`. -/
theorem mem_hexTileVerticesZero_iff (x : Plane) :
    x ∈ hexTileVerticesZero ↔
      x = mkPlane 1 0 ∨ x = mkPlane (1 / 2) (-Real.sqrt 3 / 2) ∨
      x = mkPlane (-1 / 2) (-Real.sqrt 3 / 2) ∨ x = mkPlane (-1) 0 ∨
      x = mkPlane (-1 / 2) (Real.sqrt 3 / 2) ∨ x = mkPlane (1 / 2) (Real.sqrt 3 / 2) :=
  Iff.rfl

private lemma mkPlane_one_zero_mem_hexTile_zero : mkPlane 1 0 ∈ hexTile (0, 0) := by
  rw [mem_hexTile_iff]; intro d
  have h1 : dist (mkPlane 1 0) (hexCenter (0, 0)) = 1 := by
    have : ‖mkPlane 1 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hexCenter_zero, dist_zero_right]; nlinarith [norm_nonneg (mkPlane 1 0)]
  have hZ : (0 : ℤ) ≤ d.1 ^ 2 - d.1 + d.1 * d.2 + d.2 ^ 2 := by
    rcases lt_trichotomy d.2 0 with hv | hv | hv <;>
      [nlinarith [sq_nonneg (d.1 + d.2), sq_nonneg (d.1 - 1)];
       (rw [hv]; rcases le_or_gt d.1 0 with hu | hu <;> nlinarith);
       nlinarith [sq_nonneg (d.1 + d.2), sq_nonneg (d.1 - 1)]]
  have hR : (0 : ℝ) ≤ (d.1 : ℝ) ^ 2 - d.1 + d.1 * d.2 + (d.2 : ℝ) ^ 2 := by exact_mod_cast hZ
  have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : 1 ≤ dist (mkPlane 1 0) (hexCenter d) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, mkPlane_apply_zero, mkPlane_apply_one,
      hexCenter_apply_zero, hexCenter_apply_one]
    have halg : (1 - 3 / 2 * (d.1 : ℝ)) ^ 2 +
        (0 - (Real.sqrt 3 / 2 * d.1 + Real.sqrt 3 * d.2)) ^ 2 =
        1 + 3 * ((d.1 : ℝ) ^ 2 - d.1 + d.1 * d.2 + (d.2 : ℝ) ^ 2) := by
      linear_combination (1 / 2 * (d.1 : ℝ) + d.2) ^ 2 * hsqrt_sq
    linarith
  rw [h1]; nlinarith [dist_nonneg (x := mkPlane 1 0) (y := hexCenter d)]

private lemma hexRot60_vertices :
    hexRot60 (mkPlane 1 0) = mkPlane (1 / 2) (-Real.sqrt 3 / 2) ∧
    hexRot60 (mkPlane (1 / 2) (-Real.sqrt 3 / 2)) = mkPlane (-1 / 2) (-Real.sqrt 3 / 2) ∧
    hexRot60 (mkPlane (-1 / 2) (-Real.sqrt 3 / 2)) = mkPlane (-1) 0 ∧
    hexRot60 (mkPlane (-1) 0) = mkPlane (-1 / 2) (Real.sqrt 3 / 2) ∧
    hexRot60 (mkPlane (-1 / 2) (Real.sqrt 3 / 2)) = mkPlane (1 / 2) (Real.sqrt 3 / 2) ∧
    hexRot60 (mkPlane (1 / 2) (Real.sqrt 3 / 2)) = mkPlane 1 0 := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> nlinarith [hsq]

/-- Every vertex in `hexTileVerticesZero` belongs to `hexTile (0, 0)`. -/
theorem hexTileVerticesZero_subset_hexTile_zero : hexTileVerticesZero ⊆ hexTile (0, 0) := by
  have him := hexTile_image_of_center_map hexRot60 (0, 0) (0, 0)
    (by rw [hexRot60_hexCenter]; simp) hexRot60_image_hexCenter
  have rot : ∀ {p : Plane}, p ∈ hexTile (0, 0) → hexRot60 p ∈ hexTile (0, 0) :=
    fun hp => him ▸ ⟨_, hp, rfl⟩
  obtain ⟨hv0, hv1, hv2, hv3, hv4, -⟩ := hexRot60_vertices
  have h0 := mkPlane_one_zero_mem_hexTile_zero; have h1 := hv0 ▸ rot h0
  have h2 := hv1 ▸ rot h1; have h3 := hv2 ▸ rot h2; have h4 := hv3 ▸ rot h3
  have h5 := hv4 ▸ rot h4
  intro x hx; rcases (mem_hexTileVerticesZero_iff x).mp hx with
    rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Every vertex in `hexTileVerticesZero` has Euclidean norm `1`. -/
theorem hexTileVerticesZero_norm_eq_one {x : Plane} (hx : x ∈ hexTileVerticesZero) : ‖x‖ = 1 := by
  have hsq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hnorm : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rcases (mem_hexTileVerticesZero_iff x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> linarith [hsq3]
  nlinarith [norm_nonneg x]

/-- Every vertex of `hexTile (0, 0)` is a vertex of the regular hexagonal tiling. -/
theorem hexTileVerticesZero_subset_hexVertexPoint :
    hexTileVerticesZero ⊆ hexVertexPoint '' Set.univ := by
  intro x hx; rcases (mem_hexTileVerticesZero_iff x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨((1, -1), true), Set.mem_univ _, by ext i; fin_cases i <;> simp <;> ring⟩
  · exact ⟨((0, -1), false), Set.mem_univ _, by ext i; fin_cases i <;> simp; ring⟩
  · exact ⟨((0, -1), true), Set.mem_univ _, by ext i; fin_cases i <;> simp; ring⟩
  · exact ⟨((-1, 0), false), Set.mem_univ _, by ext i; fin_cases i <;> simp; ring⟩
  · exact ⟨((0, 0), true), Set.mem_univ _, by ext i; fin_cases i <;> simp⟩
  · exact ⟨((0, 0), false), Set.mem_univ _, by ext i; fin_cases i <;> simp⟩

/-- A point in `hexTile (0, 0)` has norm `1` if and only if it is one of the six vertices in
`hexTileVerticesZero`. -/
theorem norm_eq_one_mem_hexTile_zero_iff (x : Plane) :
    (x ∈ hexTile (0, 0) ∧ ‖x‖ = 1) ↔ x ∈ hexTileVerticesZero := by
  constructor
  · rintro ⟨hx, hn⟩
    rcases (hexTile_zero_norm_sq_dichotomy hx).2 (by rw [hn, one_pow]) with ⟨hb, ha⟩ | ⟨hb, ha⟩
    · have hx1 : x 1 = 0 := abs_eq_zero.mp hb
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with hx0 | hx0 <;>
        [left; (right; right; right; left)] <;> (ext i; fin_cases i <;> simp [hx0, hx1])
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp ha with hx0 | hx0 <;>
        rcases abs_eq (by positivity : 0 ≤ Real.sqrt 3 / 2) |>.mp hb with hx1 | hx1
      · right; right; right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
      · right; left; ext i; fin_cases i <;> simp [hx0, hx1]; ring
      · right; right; right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]; ring
      · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1] <;> ring
  · exact fun hx => ⟨hexTileVerticesZero_subset_hexTile_zero hx, hexTileVerticesZero_norm_eq_one hx⟩

/-- Any pair of points in `hexTile (0, 0)` at distance `2` must be antipodal (`y = -x`). -/
theorem hexTile_zero_dist_eq_two_eq_neg {x y : Plane}
    (hx : x ∈ hexTile (0, 0)) (hy : y ∈ hexTile (0, 0)) (hxy : dist x y = 2) : y = -x := by
  have hnx := hexTile_zero_norm_le_one x hx; have hny := hexTile_zero_norm_le_one y hy
  have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y; rw [← dist_eq_norm, hxy] at htri
  have hsq : ∀ z : Plane, ‖z‖ = 1 → z 0 ^ 2 + z 1 ^ 2 = 1 := fun z hz => by
    have h := congrArg (· ^ 2) hz; rwa [one_pow, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two] at h
  have hdx := hsq x (by linarith); have hdy := hsq y (by linarith)
  have hdxy : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 4 := by
    have h := congrArg (· ^ 2) hxy; rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h
    simp only [Real.dist_eq, sq_abs] at h; linarith
  obtain ⟨h0, h1⟩ := eq_of_sum_sq_eq_zero (by linarith : (x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2 = 0)
  ext i; fin_cases i <;> simp <;> linarith

/-- A point of `hexTile (0, 0)` has norm `1` if and only if some point of `hexTile (0, 0)` lies at
distance `2` from it. -/
theorem mem_hexTile_zero_diam_two_iff (x : Plane) :
    (x ∈ hexTile (0, 0) ∧ ‖x‖ = 1) ↔
      (x ∈ hexTile (0, 0) ∧ ∃ y ∈ hexTile (0, 0), dist x y = 2) := by
  constructor
  · rintro ⟨hx, hn⟩
    have him := hexTile_image_of_center_map (hexHalfTurn (0, 0)) (0, 0) (0, 0)
      (by rw [hexHalfTurn_hexCenter]; simp) (hexHalfTurn_image_hexCenter (0, 0))
    refine ⟨hx, -x, him ▸ ⟨x, hx, by simp [hexHalfTurn_apply]⟩, ?_⟩
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat, hn, mul_one]
  · rintro ⟨hx, y, hy, hxy⟩; have hy_eq := hexTile_zero_dist_eq_two_eq_neg hx hy hxy; subst hy_eq
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat] at hxy
    exact ⟨hx, by linarith⟩

/-! ### Dihedral Rigidity of `hexTile (0, 0)` -/

private lemma isometry_midpoint (t : Plane ≃ᵢ Plane) (a b : Plane) :
    t ((1 / 2 : ℝ) • (a + b)) = (1 / 2 : ℝ) • (t a + t b) := by
  set z : Plane := (1 / 2 : ℝ) • (a + b)
  have hd1 : dist (t a) (t z) ^ 2 = (1 / 4 : ℝ) * dist a b ^ 2 := by
    rw [t.dist_eq a z, dist_eq_norm, dist_eq_norm, show a - z = (1 / 2 : ℝ) • (a - b) by
      dsimp [z]; module, norm_smul]; norm_num; ring
  have hd2 : dist (t z) (t b) ^ 2 = (1 / 4 : ℝ) * dist a b ^ 2 := by
    rw [t.dist_eq z b, dist_comm, dist_eq_norm, dist_eq_norm, show b - z =
      -((1 / 2 : ℝ) • (a - b)) by dsimp [z]; module, norm_neg, norm_smul]; norm_num; ring
  have hd3 : dist (t a) (t b) ^ 2 = dist a b ^ 2 := by rw [t.dist_eq]
  rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at hd1 hd2 hd3; simp only [Real.dist_eq, sq_abs] at hd1 hd2 hd3
  obtain ⟨h0, h1⟩ := eq_of_sum_sq_eq_zero (by linarith :
    ((t a 0 - t z 0) - (t z 0 - t b 0)) ^ 2 + ((t a 1 - t z 1) - (t z 1 - t b 1)) ^ 2 = 0)
  ext i; fin_cases i <;> simp <;> linarith

private lemma isometry_linear_of_map_zero (t : Plane ≃ᵢ Plane) (ht0 : t 0 = 0)
    (a b : ℝ) (u v : Plane) : t (a • u + b • v) = a • t u + b • t v := by
  have hnorm : ∀ x : Plane, t x 0 ^ 2 + t x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    have h : dist (t x) (t 0) ^ 2 = dist x 0 ^ 2 := by rw [t.dist_eq]
    rwa [ht0, dist_zero_right, dist_zero_right, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at h
  have hdot : ∀ x y : Plane, t x 0 * t y 0 + t x 1 * t y 1 = x 0 * y 0 + x 1 * y 1 := fun x y => by
    have h : dist (t x) (t y) ^ 2 = dist x y ^ 2 := by rw [t.dist_eq]
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h; simp only [Real.dist_eq, sq_abs] at h; linarith [hnorm x, hnorm y]
  have hw := hnorm (a • u + b • v); have hu := hnorm u; have hv := hnorm v
  have hwu := hdot (a • u + b • v) u; have hwv := hdot (a • u + b • v) v; have huv := hdot u v
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hw hwu hwv
  have hdiff : (t (a • u + b • v) 0 - (a * t u 0 + b * t v 0)) ^ 2 +
      (t (a • u + b • v) 1 - (a * t u 1 + b * t v 1)) ^ 2 = 0 := by
    linear_combination hw + a ^ 2 * hu + b ^ 2 * hv - 2 * a * hwu - 2 * b * hwv + 2 * a * b * huv
  obtain ⟨h0, h1⟩ := eq_of_sum_sq_eq_zero hdiff; ext i; fin_cases i <;> simp <;> linarith

private lemma hexTileVerticesZero_dist_one_from_e0 {y : Plane} (hy : y ∈ hexTileVerticesZero)
    (hdist : dist (mkPlane 1 0) y = 1) :
    y = mkPlane (1 / 2) (Real.sqrt 3 / 2) ∨ y = mkPlane (1 / 2) (-Real.sqrt 3 / 2) := by
  have hyn : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (hexTileVerticesZero_norm_eq_one hy)
    rwa [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
  have hd : (1 - y 0) ^ 2 + (0 - y 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hdist
    rw [one_pow, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two] at h; simpa [Real.dist_eq] using h
  have hy0 : y 0 = 1 / 2 := by linarith
  rcases (mem_hexTileVerticesZero_iff y).mp hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr rfl | (rw [mkPlane_apply_zero] at hy0; norm_num at hy0)

private lemma d6_finish (t₀ R : Plane ≃ᵢ Plane) (ht : t₀ '' hexTile (0, 0) = hexTile (0, 0))
    (ht0 : t₀ 0 = 0) (hR0 : R 0 = 0) (hRC : R '' (hexCenter '' Set.univ) = hexCenter '' Set.univ)
    (hRV : R '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ)
    (hRv0 : R (mkPlane 1 0) = t₀ (mkPlane 1 0)) :
    t₀ '' (hexCenter '' Set.univ) = hexCenter '' Set.univ ∧
      t₀ '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ := by
  let s : Plane ≃ᵢ Plane := t₀.trans R.symm
  have hs_tile : s '' hexTile (0, 0) = hexTile (0, 0) := by
    change (R.symm ∘ t₀) '' hexTile (0, 0) = hexTile (0, 0); rw [Set.image_comp, ht]
    exact isometry_symm_image_eq R _ _
      (hexTile_image_of_center_map R (0, 0) (0, 0) (by simpa using hR0) hRC)
  have hs0 : s 0 = 0 := R.injective (by dsimp [s]; rw [R.apply_symm_apply, ht0, hR0])
  have hsv0 : s (mkPlane 1 0) = mkPlane 1 0 := by dsimp [s]; rw [← hRv0, R.symm_apply_apply]
  let v₀ : Plane := mkPlane 1 0; let v₁ : Plane := mkPlane (1 / 2) (Real.sqrt 3 / 2)
  have hsv₁_vert : s v₁ ∈ hexTileVerticesZero := by
    refine (norm_eq_one_mem_hexTile_zero_iff (s v₁)).mp ⟨hs_tile ▸
      ⟨v₁, hexTileVerticesZero_subset_hexTile_zero (by simp [hexTileVerticesZero, v₁]), rfl⟩, ?_⟩
    rw [← dist_zero_right, ← hs0, s.dist_eq, dist_zero_right]
    exact hexTileVerticesZero_norm_eq_one (by simp [hexTileVerticesZero, v₁])
  have hv01_dist : dist v₀ v₁ = 1 := by
    have hsq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsq : dist v₀ v₁ ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs, v₀, v₁, mkPlane_apply_zero, mkPlane_apply_one]; linarith
    nlinarith [dist_nonneg (x := v₀) (y := v₁)]
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hbasis : ∀ x : Plane,
      x = (x 0 - x 1 / Real.sqrt 3) • v₀ + (2 * x 1 / Real.sqrt 3) • v₁ := fun x => by
    ext i; fin_cases i <;> [ (simp [v₀, v₁]; ring);
      (simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v₀, v₁,
        mkPlane_apply_one, mul_zero, zero_add]; field_simp [hsqrt_ne]) ]
  rcases hexTileVerticesZero_dist_one_from_e0 hsv₁_vert
      (by rw [← hsv0, s.dist_eq, hv01_dist]) with h | h
  · have ht_eq : (t₀ : Plane → Plane) = R := funext fun x => by
      have hsx : s x = x := by
        conv_lhs => rw [hbasis x]
        rw [isometry_linear_of_map_zero s hs0, hsv0, h, ← hbasis x]
      exact (R.apply_symm_apply (t₀ x)).symm.trans (congrArg R hsx)
    rw [ht_eq]; exact ⟨hRC, hRV⟩
  · have ht_eq : (t₀ : Plane → Plane) =
        (R : Plane → Plane) ∘ hexHalfTurn (0, 0) ∘ hexReflectVertical := funext fun x => by
      have hsx : s x = hexHalfTurn (0, 0) (hexReflectVertical x) := by
        conv_lhs => rw [hbasis x]; rw [isometry_linear_of_map_zero s hs0, hsv0, h]
        ext i; fin_cases i
        · simp [hexHalfTurn_apply, hexReflectVertical_apply_zero]; ring
        · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_apply_one,
            mul_zero, zero_add, hexHalfTurn_apply, hexCenter_zero, smul_zero, zero_sub,
            PiLp.neg_apply, hexReflectVertical_apply_one]; field_simp [hsqrt_ne]
      exact (R.apply_symm_apply (t₀ x)).symm.trans (congrArg R hsx)
    rw [ht_eq, Set.image_comp, Set.image_comp, hexReflectVertical_image_hexCenter,
      hexHalfTurn_image_hexCenter (0, 0), hRC, Set.image_comp, Set.image_comp,
      hexReflectVertical_image_hexVertexPoint, hexHalfTurn_image_hexVertexPoint (0, 0), hRV]
    exact ⟨rfl, rfl⟩

private lemma d6_finish_symm (t₀ R : Plane ≃ᵢ Plane) (ht : t₀ '' hexTile (0, 0) = hexTile (0, 0))
    (ht0 : t₀ 0 = 0) (hR0 : R 0 = 0) (hRC : R '' (hexCenter '' Set.univ) = hexCenter '' Set.univ)
    (hRV : R '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ)
    (hRv0 : R (t₀ (mkPlane 1 0)) = mkPlane 1 0) :
    t₀ '' (hexCenter '' Set.univ) = hexCenter '' Set.univ ∧
      t₀ '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ :=
  d6_finish t₀ R.symm ht ht0 (by apply R.injective; rw [R.apply_symm_apply, hR0])
    (isometry_symm_image_eq R _ _ hRC) (isometry_symm_image_eq R _ _ hRV)
    (by apply R.injective; rw [R.apply_symm_apply, hRv0])

/-- Any Euclidean isometry preserving the central tile `hexTile (0, 0)` fixes `0` and preserves
both the hexagon center lattice and the hexagonal tiling vertex set. -/
theorem isometry_maps_hexTile_zero_imp_D6 (t₀ : Plane ≃ᵢ Plane)
    (ht : t₀ '' hexTile (0, 0) = hexTile (0, 0)) :
    t₀ 0 = 0 ∧ t₀ '' (hexCenter '' Set.univ) = hexCenter '' Set.univ ∧
      t₀ '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ := by
  let a : Plane := mkPlane 1 0; let b : Plane := mkPlane (-1) 0
  have hta_mem : t₀ a ∈ hexTile (0, 0) :=
    ht ▸ ⟨a, hexTileVerticesZero_subset_hexTile_zero (by simp [hexTileVerticesZero, a]), rfl⟩
  have htb_mem : t₀ b ∈ hexTile (0, 0) :=
    ht ▸ ⟨b, hexTileVerticesZero_subset_hexTile_zero (by simp [hexTileVerticesZero, b]), rfl⟩
  have hab_dist : dist a b = 2 := by
    have : a - b = (2 : ℝ) • a := by ext i; fin_cases i <;> simp [a, b]; norm_num
    rw [dist_eq_norm, this, norm_smul, Real.norm_ofNat,
      hexTileVerticesZero_norm_eq_one (by simp [hexTileVerticesZero, a]), mul_one]
  have htb_neg := hexTile_zero_dist_eq_two_eq_neg hta_mem htb_mem (by rw [t₀.dist_eq, hab_dist])
  have ht0 : t₀ 0 = 0 := by
    have hmid : (1 / 2 : ℝ) • (a + b) = 0 := by ext i; fin_cases i <;> simp [a, b]
    conv_lhs => rw [← hmid]
    rw [isometry_midpoint, htb_neg, add_neg_cancel, smul_zero]
  have hta_vert : t₀ a ∈ hexTileVerticesZero := by
    refine (norm_eq_one_mem_hexTile_zero_iff (t₀ a)).mp ⟨hta_mem, ?_⟩
    rw [← dist_zero_right, ← ht0, t₀.dist_eq, dist_zero_right]
    exact hexTileVerticesZero_norm_eq_one (by simp [hexTileVerticesZero, a])
  have hR60 : hexRot60 0 = 0 := by ext i; fin_cases i <;> simp
  have hR120 : hexRot120 0 = 0 := by change hexRot60 (hexRot60 0) = 0; rw [hR60, hR60]
  obtain ⟨hv0, hv1, -, -, hv4, hv5⟩ := hexRot60_vertices; refine ⟨ht0, ?_⟩
  rcases (mem_hexTileVerticesZero_iff (t₀ a)).mp hta_vert with h | h | h | h | h | h
  · exact d6_finish t₀ (1 : Plane ≃ᵢ Plane) ht ht0 rfl (by simp) (by simp) h.symm
  · exact d6_finish t₀ hexRot60 ht ht0 hR60 hexRot60_image_hexCenter
      hexRot60_image_hexVertexPoint (hv0.trans h.symm)
  · exact d6_finish t₀ hexRot120 ht ht0 hR120 hexRot120_image_hexCenter
      hexRot120_image_hexVertexPoint
      (by change hexRot60 (hexRot60 (mkPlane 1 0)) = t₀ a; rw [hv0, hv1, h])
  · exact d6_finish t₀ (hexHalfTurn (0, 0)) ht ht0 (by simp) (hexHalfTurn_image_hexCenter (0, 0))
      (hexHalfTurn_image_hexVertexPoint (0, 0))
      (by change (hexHalfTurn (0, 0)) (mkPlane 1 0) = t₀ a; rw [h]; ext i; fin_cases i <;> simp)
  · exact d6_finish_symm t₀ hexRot120 ht ht0 hR120 hexRot120_image_hexCenter
      hexRot120_image_hexVertexPoint
      (by change hexRot60 (hexRot60 (t₀ a)) = mkPlane 1 0; rw [h, hv4, hv5])
  · exact d6_finish_symm t₀ hexRot60 ht ht0 hR60 hexRot60_image_hexCenter
      hexRot60_image_hexVertexPoint (by rw [show t₀ (mkPlane 1 0) = t₀ a from rfl, h, hv5])

/-! ### Main Tile-Preserving Isometry Equivalences -/

/-- Any Euclidean isometry mapping `hexTile c` onto `hexTile c'` sends `hexCenter c` to
`hexCenter c'` and preserves both `hexCenter '' Set.univ` and `hexVertexPoint '' Set.univ`. -/
theorem isometry_maps_hexTile_pair_imp_center_and_vertices (t : Plane ≃ᵢ Plane) (c c' : HexCoord)
    (ht : t '' hexTile c = hexTile c') :
    t (hexCenter c) = hexCenter c' ∧ t '' (hexCenter '' Set.univ) = hexCenter '' Set.univ ∧
      t '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ := by
  let t₀ : Plane ≃ᵢ Plane := (hexTranslate c).trans (t.trans (hexTranslate c').symm)
  have ht₀ : t₀ '' hexTile (0, 0) = hexTile (0, 0) := by
    change ((hexTranslate c').symm ∘ t ∘ hexTranslate c) '' hexTile (0, 0) = hexTile (0, 0)
    rw [Set.image_comp, Set.image_comp, ← hexTile_eq_translate_zero c, ht]
    exact isometry_symm_image_eq (hexTranslate c') _ _ (hexTile_eq_translate_zero c').symm
  obtain ⟨ht0, hC0, hV0⟩ := isometry_maps_hexTile_zero_imp_D6 t₀ ht₀
  have ht_comp : (t : Plane → Plane) =
      (hexTranslate c' : Plane → Plane) ∘ t₀ ∘ (hexTranslate c).symm := funext fun x => by
    change t x =
      hexTranslate c' ((hexTranslate c').symm (t (hexTranslate c ((hexTranslate c).symm x))))
    rw [IsometryEquiv.apply_symm_apply, IsometryEquiv.apply_symm_apply]
  refine ⟨sub_eq_zero.mp (by simpa [t₀] using ht0), ?_, ?_⟩
  · rw [ht_comp, Set.image_comp, Set.image_comp,
      isometry_symm_image_eq (hexTranslate c) _ _ (hexTranslate_image_hexCenter c), hC0,
      hexTranslate_image_hexCenter c']
  · rw [ht_comp, Set.image_comp, Set.image_comp,
      isometry_symm_image_eq (hexTranslate c) _ _ (hexTranslate_image_hexVertexPoint c), hV0,
      hexTranslate_image_hexVertexPoint c']

/-- Any Euclidean isometry mapping `hexTile (0, 0)` onto `hexTile c'` sends `0` to `hexCenter c'`
and preserves both `hexCenter '' Set.univ` and `hexVertexPoint '' Set.univ`. -/
theorem isometry_maps_hexTile_imp_center_and_vertices (t : Plane ≃ᵢ Plane) (c' : HexCoord)
    (ht : t '' hexTile (0, 0) = hexTile c') :
    t 0 = hexCenter c' ∧ t '' (hexCenter '' Set.univ) = hexCenter '' Set.univ ∧
      t '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ := by
  simpa using isometry_maps_hexTile_pair_imp_center_and_vertices t (0, 0) c' ht

/-- Existential form of `isometry_maps_hexTile_imp_center_and_vertices`. -/
theorem isometry_maps_hexTile_exists_imp_center_and_vertices (t : Plane ≃ᵢ Plane)
    (ht : ∃ c' : HexCoord, t '' hexTile (0, 0) = hexTile c') :
    (∃ c' : HexCoord, t 0 = hexCenter c') ∧
      t '' (hexCenter '' Set.univ) = hexCenter '' Set.univ ∧
      t '' (hexVertexPoint '' Set.univ) = hexVertexPoint '' Set.univ := by
  rcases ht with ⟨c', hc'⟩; obtain ⟨h0, hC, hV⟩ :=
    isometry_maps_hexTile_imp_center_and_vertices t c' hc'
  exact ⟨⟨c', h0⟩, hC, hV⟩

/-- Any Euclidean isometry preserving `hexCenter '' Set.univ` and mapping `hexCenter c` to
`hexCenter c'` maps `hexTile c` onto `hexTile c'`. -/
theorem isometry_preservesCenters_and_vertices_imp_maps_hexTile (t : Plane ≃ᵢ Plane)
    (c c' : HexCoord) (hc : t (hexCenter c) = hexCenter c')
    (hC : t '' (hexCenter '' Set.univ) = hexCenter '' Set.univ) : t '' hexTile c = hexTile c' :=
  hexTile_image_of_center_map t c c' hc hC

/-- For a Euclidean isometry preserving `hexCenter '' Set.univ`, mapping `hexTile c` onto
`hexTile c'` is equivalent to mapping `hexCenter c` to `hexCenter c'`. -/
theorem isometry_hexTile_iff_center_map (t : Plane ≃ᵢ Plane) (c c' : HexCoord)
    (hC : t '' (hexCenter '' Set.univ) = hexCenter '' Set.univ) :
    t '' hexTile c = hexTile c' ↔ t (hexCenter c) = hexCenter c' :=
  ⟨fun ht => (isometry_maps_hexTile_pair_imp_center_and_vertices t c c' ht).1,
   fun hc => isometry_preservesCenters_and_vertices_imp_maps_hexTile t c c' hc hC⟩

end Papers.arxiv_2501_09170

end
