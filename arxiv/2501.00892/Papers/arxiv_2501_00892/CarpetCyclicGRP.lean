module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00892.CarpetTiling
public import Papers.arxiv_2501_00892.MainTheorem

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Literal Nontrivial Geometrically Regular Partition of the Sierpiński Carpet

Construction of the `4`-tile cyclic partition `carpetCyclicTiling` of the planar Sierpiński carpet
`sierpinskiCarpetEuc`, obtained by pairing the eight admissible level-`1` tiles cyclically around
the central excised square $(1/3, 2/3)^2$. Unlike the canonical level-$k$ grid tilings
$\mathcal{T}_k$ for $k \ge 1$ (which have diagonal corner contacts), `carpetCyclicTiling` has four
pairwise disjoint line-segment interfaces of length $1/3$ separated by distance at least $1/3$.
Consequently, `carpetCyclicTiling` is a literal nontrivial geometrically regular partition (GRP)
with parameters $(r_{\min}, r_{\max}, c, d_{\mathrm{sep}}) = (1/6, 1/2, 1/2, 1)$ and pairwise
disjoint interface balls ($M = 1$), yielding both the nontrivial minimal separation dimension upper
bound $d_{\mathrm{sep}}^{\min,\mathrm{nt}}(S) \le 1$ and a fractal joint non-vacuity witness for
`chromaticTilingTheorem_euclidean_disjoint`.

## Main declarations

- **Cyclic tiles and partition**: `Papers.arxiv_2501_00892.carpetCyclicTile`,
  `Papers.arxiv_2501_00892.carpetCyclicTile_def`,
  `Papers.arxiv_2501_00892.carpetCyclicTiling`,
  `Papers.arxiv_2501_00892.carpetCyclicTiling_def`,
  `Papers.arxiv_2501_00892.mem_carpetCyclicTiling_iff`,
  `Papers.arxiv_2501_00892.carpetCyclicTile_injective`,
  `Papers.arxiv_2501_00892.card_carpetCyclicTiling`,
  `Papers.arxiv_2501_00892.carpetCyclicTiling_nontrivial`,
  `Papers.arxiv_2501_00892.isTilePartition_carpetCyclicTiling`.
- **Separation set and Ahlfors `1`-regularity**:
  `Papers.arxiv_2501_00892.separationSet_carpetCyclicTiling_eq`,
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegular_separationSet_carpetCyclicTiling`,
  `Papers.arxiv_2501_00892.separationDim_carpetCyclicTiling`.
- **GRP verification, disjoint interface balls, and joint witness**:
  `Papers.arxiv_2501_00892.isGeomRegularPartitionWith_carpetCyclicTiling`,
  `Papers.arxiv_2501_00892.isGeomRegularPartition_carpetCyclicTiling`,
  `Papers.arxiv_2501_00892.carpetCyclicTiling_disjoint_interfaceBalls`,
  `Papers.arxiv_2501_00892.nontrivialMinimalSeparationDim_sierpinskiCarpetEuc_le_one`,
  `Papers.arxiv_2501_00892.chromaticTilingTheorem_euclidean_disjoint_witness`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  Section 3, existence of nontrivial geometrically regular partitions on the Sierpiński carpet,
  and Section 4, application of the Euclidean Chromatic Tiling Theorem with disjoint interface
  balls.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00892

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

private noncomputable def pt (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
@[simp] private lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] private lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

/-! ### Four-Tile Cyclic Partition and Quarter-Turn Symmetry -/

section CyclicTiles

/-- The four congruent tiles of the cyclic partition of `sierpinskiCarpetEuc`, obtained by pairing
adjacent level-`1` tiles cyclically around the central excised square. -/
noncomputable def carpetCyclicTile (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  match i with
  | 0 => sierpinskiCarpetTile 1 0 0 ∪ sierpinskiCarpetTile 1 1 0
  | 1 => sierpinskiCarpetTile 1 2 0 ∪ sierpinskiCarpetTile 1 2 1
  | 2 => sierpinskiCarpetTile 1 2 2 ∪ sierpinskiCarpetTile 1 1 2
  | 3 => sierpinskiCarpetTile 1 0 2 ∪ sierpinskiCarpetTile 1 0 1

/-- Definitional expansion of `carpetCyclicTile`. -/
theorem carpetCyclicTile_def (i : Fin 4) :
    carpetCyclicTile i =
      match i with
      | 0 => sierpinskiCarpetTile 1 0 0 ∪ sierpinskiCarpetTile 1 1 0
      | 1 => sierpinskiCarpetTile 1 2 0 ∪ sierpinskiCarpetTile 1 2 1
      | 2 => sierpinskiCarpetTile 1 2 2 ∪ sierpinskiCarpetTile 1 1 2
      | 3 => sierpinskiCarpetTile 1 0 2 ∪ sierpinskiCarpetTile 1 0 1 := by rfl

/-- The `4`-tile cyclic partition of `sierpinskiCarpetEuc`. -/
noncomputable def carpetCyclicTiling : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  Set.range carpetCyclicTile

/-- Definitional expansion of `carpetCyclicTiling`. -/
theorem carpetCyclicTiling_def : carpetCyclicTiling = Set.range carpetCyclicTile := by rfl

/-- Membership characterization for `carpetCyclicTiling`. -/
@[simp, grind =] theorem mem_carpetCyclicTiling_iff {t : Set (EuclideanSpace ℝ (Fin 2))} :
    t ∈ carpetCyclicTiling ↔ ∃ i : Fin 4, carpetCyclicTile i = t := by
  rw [carpetCyclicTiling_def, Set.mem_range]

private noncomputable def rot90CEquiv : ℂ ≃ᵢ ℂ where
  toFun z := 1 + I * z
  invFun w := -I * (w - 1)
  left_inv z := by
    dsimp only; rw [show -I * (1 + I * z - 1) = -(I * I) * z by ring, I_mul_I]; ring
  right_inv w := by
    dsimp only; rw [show 1 + I * (-I * (w - 1)) = 1 - (I * I) * (w - 1) by ring, I_mul_I]; ring
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    rw [dist_eq_norm, dist_eq_norm,
      show (1 + I * z) - (1 + I * w) = I * (z - w) by ring, norm_mul, norm_I, one_mul]

private lemma rot90CEquiv_re (z : ℂ) : (rot90CEquiv z).re = 1 - z.im := by
  change (1 + I * z).re = 1 - z.im; simp [sub_eq_add_neg]

private lemma rot90CEquiv_im (z : ℂ) : (rot90CEquiv z).im = z.re := by
  change (1 + I * z).im = z.re; simp

private lemma rot90CEquiv_symm_re (w : ℂ) : (rot90CEquiv.symm w).re = w.im := by
  change (-I * (w - 1)).re = w.im; simp

private lemma rot90CEquiv_symm_im (w : ℂ) : (rot90CEquiv.symm w).im = 1 - w.re := by
  change (-I * (w - 1)).im = 1 - w.re; simp [sub_eq_add_neg]

private lemma rot90CEquiv_mem_sierpinskiCarpet_iff {z : ℂ} :
    rot90CEquiv z ∈ sierpinskiCarpet ↔ z ∈ sierpinskiCarpet := by
  have hhole : ∀ {k : ℕ} {w : ℂ}, w ∈ sierpinskiHole k → rot90CEquiv w ∈ sierpinskiHole k := by
    intro k w hw; rw [mem_sierpinskiHole_iff] at hw ⊢
    obtain ⟨a, b, ha1, ha2, hb1, hb2⟩ := hw; have h3k : (0 : ℝ) < 3 ^ k := by positivity
    refine ⟨(3 : ℤ) ^ k - 1 - b, a, ?_, ?_, by simpa [rot90CEquiv_im] using ha1,
      by simpa [rot90CEquiv_im] using ha2⟩ <;> rw [rot90CEquiv_re]
    · linarith [show (3 * ((3 : ℤ) ^ k - 1 - b : ℤ) + 1 : ℝ) / 3 ^ (k + 1) =
        1 - (3 * b + 2 : ℝ) / 3 ^ (k + 1) by push_cast; rw [pow_succ']; field_simp [h3k.ne']; ring]
    · linarith [show (3 * ((3 : ℤ) ^ k - 1 - b : ℤ) + 2 : ℝ) / 3 ^ (k + 1) =
        1 - (3 * b + 1 : ℝ) / 3 ^ (k + 1) by push_cast; rw [pow_succ']; field_simp [h3k.ne']; ring]
  have h4 : ∀ w : ℂ, rot90CEquiv (rot90CEquiv (rot90CEquiv (rot90CEquiv w))) = w := fun w ↦ by
    apply Complex.ext <;> simp [rot90CEquiv_re, rot90CEquiv_im]
  have hhole_iff (k : ℕ) : rot90CEquiv z ∈ sierpinskiHole k ↔ z ∈ sierpinskiHole k :=
    ⟨fun h ↦ h4 z ▸ hhole (hhole (hhole h)), hhole⟩
  simp only [mem_sierpinskiCarpet_iff_re_im_and_notMem, rot90CEquiv_re, rot90CEquiv_im, hhole_iff]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hk⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hk⟩

private noncomputable def rot90 : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  complexEuclideanEquiv.symm.trans (rot90CEquiv.trans complexEuclideanEquiv)

private lemma rot90_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 0 = 1 - p 1 := by
  dsimp [rot90]; rw [complexEuclideanEquiv_apply_zero, rot90CEquiv_re]; simp

private lemma rot90_apply_one (p : EuclideanSpace ℝ (Fin 2)) : rot90 p 1 = p 0 := by
  dsimp [rot90]; rw [complexEuclideanEquiv_apply_one, rot90CEquiv_im]; simp

private lemma rot90_symm_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : rot90.symm p 0 = p 1 := by
  dsimp [rot90]; rw [complexEuclideanEquiv_apply_zero, rot90CEquiv_symm_re]; simp

private lemma rot90_symm_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    rot90.symm p 1 = 1 - p 0 := by
  dsimp [rot90]; rw [complexEuclideanEquiv_apply_one, rot90CEquiv_symm_im]; simp

private noncomputable def rotPow :
    Fin 4 → EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)
  | 0 => IsometryEquiv.refl _
  | 1 => rot90
  | 2 => rot90.trans rot90
  | 3 => rot90.symm

private lemma rotPow_zero_apply (p : EuclideanSpace ℝ (Fin 2)) : rotPow 0 p = p := rfl
private lemma rotPow_one_apply (p : EuclideanSpace ℝ (Fin 2)) : rotPow 1 p = rot90 p := rfl
private lemma rotPow_two_apply (p : EuclideanSpace ℝ (Fin 2)) : rotPow 2 p = rot90 (rot90 p) := rfl
private lemma rotPow_three_apply (p : EuclideanSpace ℝ (Fin 2)) : rotPow 3 p = rot90.symm p := rfl

private lemma rotPow_add (i j : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    rotPow i (rotPow j p) = rotPow (i + j) p := by
  fin_cases i <;> fin_cases j <;>
    · dsimp only; ext k; fin_cases k <;>
        simp [rotPow_zero_apply, rotPow_one_apply, rotPow_two_apply, rotPow_three_apply,
          rot90_apply_zero, rot90_apply_one, rot90_symm_apply_zero, rot90_symm_apply_one]

private lemma rotPow_symm_eq (i : Fin 4) (p : EuclideanSpace ℝ (Fin 2)) :
    (rotPow i).symm p = rotPow (-i) p := by
  apply (rotPow i).injective; rw [IsometryEquiv.apply_symm_apply, rotPow_add, add_neg_cancel]; rfl

private lemma rot90_mem_sierpinskiCarpetEuc_iff {p : EuclideanSpace ℝ (Fin 2)} :
    rot90 p ∈ sierpinskiCarpetEuc ↔ p ∈ sierpinskiCarpetEuc := by
  rw [mem_sierpinskiCarpetEuc_iff, mem_sierpinskiCarpetEuc_iff]; dsimp [rot90]
  rw [complexEuclideanEquiv.symm_apply_apply, rot90CEquiv_mem_sierpinskiCarpet_iff]

private lemma rotPow_mem_sierpinskiCarpetEuc_iff (i : Fin 4) {p : EuclideanSpace ℝ (Fin 2)} :
    rotPow i p ∈ sierpinskiCarpetEuc ↔ p ∈ sierpinskiCarpetEuc := by
  fin_cases i
  · rfl
  · exact rot90_mem_sierpinskiCarpetEuc_iff
  · change rot90 (rot90 p) ∈ _ ↔ _
    rw [rot90_mem_sierpinskiCarpetEuc_iff, rot90_mem_sierpinskiCarpetEuc_iff]
  · change rot90.symm p ∈ _ ↔ _
    rw [← rot90_mem_sierpinskiCarpetEuc_iff, rot90.apply_symm_apply]

private lemma rotPow_image_sierpinskiCarpetEuc (i : Fin 4) :
    rotPow i '' sierpinskiCarpetEuc = sierpinskiCarpetEuc := by
  ext p
  exact ⟨fun ⟨q, hq, hp⟩ ↦ hp ▸ (rotPow_mem_sierpinskiCarpetEuc_iff i).mpr hq,
    fun hp ↦ ⟨(rotPow i).symm p, (rotPow_mem_sierpinskiCarpetEuc_iff i).mp
      (by rwa [(rotPow i).apply_symm_apply]), (rotPow i).apply_symm_apply p⟩⟩

private lemma mem_sierpinskiCarpetTile_one_iff {a b : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ sierpinskiCarpetTile 1 a b ↔
      p ∈ sierpinskiCarpetEuc ∧
        ((a : ℝ) / 3 ≤ p 0 ∧ p 0 ≤ ((a + 1 : ℕ) : ℝ) / 3) ∧
        ((b : ℝ) / 3 ≤ p 1 ∧ p 1 ≤ ((b + 1 : ℕ) : ℝ) / 3) := by
  rw [mem_sierpinskiCarpetTile_iff, mem_carpetCell_iff]
  simp only [complexEuclideanEquiv_symm_apply, add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, pow_one]

private lemma mem_carpetCyclicTile_zero_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ carpetCyclicTile 0 ↔
      p ∈ sierpinskiCarpetEuc ∧ (0 ≤ p 0 ∧ p 0 ≤ 2 / 3) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1 / 3) := by
  rw [carpetCyclicTile_def]; dsimp
  simp only [mem_union, mem_sierpinskiCarpetTile_one_iff]
  constructor
  · rintro (⟨hS, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ | ⟨hS, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩) <;>
      exact ⟨hS, ⟨by norm_num at hx1; linarith, by norm_num at hx2; linarith⟩,
        ⟨by norm_num at hy1; linarith, by norm_num at hy2; linarith⟩⟩
  · rintro ⟨hS, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases le_total (p 0) (1 / 3) with hle | hge
    · exact .inl ⟨hS, ⟨by norm_num; linarith, by norm_num; linarith⟩,
        ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    · exact .inr ⟨hS, ⟨by norm_num; linarith, by norm_num; linarith⟩,
        ⟨by norm_num; linarith, by norm_num; linarith⟩⟩

private lemma rot90_mem_sierpinskiCarpetTile_one_iff {a b : ℕ} (hb : b ≤ 2)
    {p : EuclideanSpace ℝ (Fin 2)} :
    rot90 p ∈ sierpinskiCarpetTile 1 (2 - b) a ↔ p ∈ sierpinskiCarpetTile 1 a b := by
  rw [mem_sierpinskiCarpetTile_one_iff, mem_sierpinskiCarpetTile_one_iff,
    rot90_mem_sierpinskiCarpetEuc_iff, rot90_apply_zero, rot90_apply_one]
  have h1 : ((2 - b : ℕ) : ℝ) / 3 = 1 - ((b + 1 : ℕ) : ℝ) / 3 := by
    rw [Nat.cast_sub hb]; push_cast; ring
  have h2 : (((2 - b + 1 : ℕ) : ℝ)) / 3 = 1 - (b : ℝ) / 3 := by
    rw [Nat.cast_add, Nat.cast_sub hb]; push_cast; ring
  rw [h1, h2]
  constructor <;> rintro ⟨hS, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ <;>
    exact ⟨hS, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma rot90_mem_carpetCyclicTile_iff (i : Fin 4) {p : EuclideanSpace ℝ (Fin 2)} :
    rot90 p ∈ carpetCyclicTile (i + 1) ↔ p ∈ carpetCyclicTile i := by
  fin_cases i
  · change rot90 p ∈ sierpinskiCarpetTile 1 2 0 ∪ sierpinskiCarpetTile 1 2 1 ↔
      p ∈ sierpinskiCarpetTile 1 0 0 ∪ sierpinskiCarpetTile 1 1 0
    exact or_congr (rot90_mem_sierpinskiCarpetTile_one_iff (a := 0) (b := 0) (by omega))
      (rot90_mem_sierpinskiCarpetTile_one_iff (a := 1) (b := 0) (by omega))
  · change rot90 p ∈ sierpinskiCarpetTile 1 2 2 ∪ sierpinskiCarpetTile 1 1 2 ↔
      p ∈ sierpinskiCarpetTile 1 2 0 ∪ sierpinskiCarpetTile 1 2 1
    exact or_congr (rot90_mem_sierpinskiCarpetTile_one_iff (a := 2) (b := 0) (by omega))
      (rot90_mem_sierpinskiCarpetTile_one_iff (a := 2) (b := 1) (by omega))
  · change rot90 p ∈ sierpinskiCarpetTile 1 0 2 ∪ sierpinskiCarpetTile 1 0 1 ↔
      p ∈ sierpinskiCarpetTile 1 2 2 ∪ sierpinskiCarpetTile 1 1 2
    exact or_congr (rot90_mem_sierpinskiCarpetTile_one_iff (a := 2) (b := 2) (by omega))
      (rot90_mem_sierpinskiCarpetTile_one_iff (a := 1) (b := 2) (by omega))
  · change rot90 p ∈ sierpinskiCarpetTile 1 0 0 ∪ sierpinskiCarpetTile 1 1 0 ↔
      p ∈ sierpinskiCarpetTile 1 0 2 ∪ sierpinskiCarpetTile 1 0 1
    exact or_congr (rot90_mem_sierpinskiCarpetTile_one_iff (a := 0) (b := 2) (by omega))
      (rot90_mem_sierpinskiCarpetTile_one_iff (a := 0) (b := 1) (by omega))

private lemma rotPow_mem_carpetCyclicTile_iff (i j : Fin 4) {p : EuclideanSpace ℝ (Fin 2)} :
    rotPow i p ∈ carpetCyclicTile (j + i) ↔ p ∈ carpetCyclicTile j := by
  fin_cases i
  · change p ∈ carpetCyclicTile (j + 0) ↔ p ∈ carpetCyclicTile j; rw [add_zero]
  · exact rot90_mem_carpetCyclicTile_iff j
  · change rot90 (rot90 p) ∈ carpetCyclicTile (j + 2) ↔ _
    rw [show j + 2 = (j + 1) + 1 by abel, rot90_mem_carpetCyclicTile_iff,
      rot90_mem_carpetCyclicTile_iff]
  · change rot90.symm p ∈ carpetCyclicTile (j + 3) ↔ _
    rw [← rot90_mem_carpetCyclicTile_iff (j + 3), rot90.apply_symm_apply,
      show (j + 3 : Fin 4) + 1 = j by fin_cases j <;> decide]

private lemma rotPow_image_carpetCyclicTile (i j : Fin 4) :
    rotPow i '' carpetCyclicTile j = carpetCyclicTile (j + i) := by
  ext p
  exact ⟨fun ⟨q, hq, hp⟩ ↦ hp ▸ (rotPow_mem_carpetCyclicTile_iff i j).mpr hq,
    fun hp ↦ ⟨(rotPow i).symm p, (rotPow_mem_carpetCyclicTile_iff i j).mp
      (by rwa [(rotPow i).apply_symm_apply]), (rotPow i).apply_symm_apply p⟩⟩

private lemma mem_carpetCyclicTile_one_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ carpetCyclicTile 1 ↔
      p ∈ sierpinskiCarpetEuc ∧ (2 / 3 ≤ p 0 ∧ p 0 ≤ 1) ∧ (0 ≤ p 1 ∧ p 1 ≤ 2 / 3) := by
  have hrot : p ∈ carpetCyclicTile 1 ↔ rot90.symm p ∈ carpetCyclicTile 0 := by
    have := rot90_mem_carpetCyclicTile_iff 0 (p := rot90.symm p)
    simpa [rot90.apply_symm_apply] using this
  have hS : rot90.symm p ∈ sierpinskiCarpetEuc ↔ p ∈ sierpinskiCarpetEuc := by
    rw [← rot90_mem_sierpinskiCarpetEuc_iff, rot90.apply_symm_apply]
  rw [hrot, mem_carpetCyclicTile_zero_iff, hS, rot90_symm_apply_zero, rot90_symm_apply_one]
  constructor <;> rintro ⟨hS', ⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨hS', ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma mem_carpetCyclicTile_two_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ carpetCyclicTile 2 ↔
      p ∈ sierpinskiCarpetEuc ∧ (1 / 3 ≤ p 0 ∧ p 0 ≤ 1) ∧ (2 / 3 ≤ p 1 ∧ p 1 ≤ 1) := by
  have hrot : p ∈ carpetCyclicTile 2 ↔ rot90.symm p ∈ carpetCyclicTile 1 := by
    have := rot90_mem_carpetCyclicTile_iff 1 (p := rot90.symm p)
    simpa [rot90.apply_symm_apply] using this
  have hS : rot90.symm p ∈ sierpinskiCarpetEuc ↔ p ∈ sierpinskiCarpetEuc := by
    rw [← rot90_mem_sierpinskiCarpetEuc_iff, rot90.apply_symm_apply]
  rw [hrot, mem_carpetCyclicTile_one_iff, hS, rot90_symm_apply_zero, rot90_symm_apply_one]
  constructor <;> rintro ⟨hS', ⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨hS', ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma mem_carpetCyclicTile_three_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ carpetCyclicTile 3 ↔
      p ∈ sierpinskiCarpetEuc ∧ (0 ≤ p 0 ∧ p 0 ≤ 1 / 3) ∧ (1 / 3 ≤ p 1 ∧ p 1 ≤ 1) := by
  have hrot : p ∈ carpetCyclicTile 3 ↔ rot90.symm p ∈ carpetCyclicTile 2 := by
    have := rot90_mem_carpetCyclicTile_iff 2 (p := rot90.symm p)
    simpa [rot90.apply_symm_apply] using this
  have hS : rot90.symm p ∈ sierpinskiCarpetEuc ↔ p ∈ sierpinskiCarpetEuc := by
    rw [← rot90_mem_sierpinskiCarpetEuc_iff, rot90.apply_symm_apply]
  rw [hrot, mem_carpetCyclicTile_two_iff, hS, rot90_symm_apply_zero, rot90_symm_apply_one]
  constructor <;> rintro ⟨hS', ⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨hS', ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma isAdmissibleCarpetCell_one_zero : IsAdmissibleCarpetCell 1 1 0 :=
  isAdmissibleCarpetCell_iff.mpr ⟨by norm_num, by norm_num, fun k hk ↦ by
    rw [show k = 0 by omega]; simp⟩

private lemma isAdmissibleCarpetCell_two_zero : IsAdmissibleCarpetCell 1 2 0 :=
  isAdmissibleCarpetCell_iff.mpr ⟨by norm_num, by norm_num, fun k hk ↦ by
    rw [show k = 0 by omega]; simp⟩

private lemma isCompact_carpetCyclicTile (i : Fin 4) : IsCompact (carpetCyclicTile i) := by
  have h0 : IsCompact (carpetCyclicTile 0) :=
    (isCompact_sierpinskiCarpetTile (isAdmissibleCarpetCell_zero_zero 1)).union
      (isCompact_sierpinskiCarpetTile isAdmissibleCarpetCell_one_zero)
  rw [← show (0 : Fin 4) + i = i by simp, ← rotPow_image_carpetCyclicTile i 0]
  exact h0.image (rotPow i).continuous

private lemma isConnected_carpetCyclicTile (i : Fin 4) : IsConnected (carpetCyclicTile i) := by
  have h0 : IsConnected (carpetCyclicTile 0) := by
    have h00 := isAdmissibleCarpetCell_zero_zero 1
    have hmid_c : pt (1 / 3) 0 ∈ sierpinskiCarpet :=
      frontier_carpetCell_subset_sierpinskiCarpet h00 (frontier_carpetCell_eq 1 0 0 ▸
        .inl (mem_reProdIm.mpr ⟨.inr (by norm_num), mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩))
    have hmid00 : complexEuclideanEquiv (pt (1 / 3) 0) ∈ sierpinskiCarpetTile 1 0 0 := by
      rw [mem_sierpinskiCarpetTile_one_iff, complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff]
      exact ⟨hmid_c, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
    have hmid10 : complexEuclideanEquiv (pt (1 / 3) 0) ∈ sierpinskiCarpetTile 1 1 0 := by
      rw [mem_sierpinskiCarpetTile_one_iff, complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff]
      exact ⟨hmid_c, ⟨by simp, by simp; norm_num⟩, ⟨by simp, by simp⟩⟩
    exact (isConnected_sierpinskiCarpetTile h00).union ⟨_, hmid00, hmid10⟩
      (isConnected_sierpinskiCarpetTile isAdmissibleCarpetCell_one_zero)
  rw [← show (0 : Fin 4) + i = i by simp, ← rotPow_image_carpetCyclicTile i 0]
  exact h0.image _ (rotPow i).continuous.continuousOn

private lemma sUnion_carpetCyclicTiling : ⋃₀ carpetCyclicTiling = sierpinskiCarpetEuc := by
  ext p; simp only [mem_sUnion, mem_carpetCyclicTiling_iff, exists_exists_eq_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hp ↦ ?_⟩
  · fin_cases i
    · exact (mem_carpetCyclicTile_zero_iff.mp hi).1
    · exact (mem_carpetCyclicTile_one_iff.mp hi).1
    · exact (mem_carpetCyclicTile_two_iff.mp hi).1
    · exact (mem_carpetCyclicTile_three_iff.mp hi).1
  · have hz := mem_sierpinskiCarpet_iff.mp (mem_sierpinskiCarpetEuc_iff.mp hp) 1
    rw [sierpinskiCarpetStage_eq_biUnion_carpetCell] at hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨a, b, hadm, hcell⟩ := hz
    have h1 := isAdmissibleCarpetCell_iff.mp hadm
    have ha : a < 3 := by simpa using h1.1
    have hb : b < 3 := by simpa using h1.2.1
    have hnot : ¬ (a = 1 ∧ b = 1) := by
      simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h1.2.2 0 (by omega)
    have ht : p ∈ sierpinskiCarpetTile 1 a b := mem_sierpinskiCarpetTile_iff.mpr ⟨hp, hcell⟩
    interval_cases a <;> interval_cases b
    · exact ⟨0, by rw [carpetCyclicTile_def]; exact .inl ht⟩
    · exact ⟨3, by rw [carpetCyclicTile_def]; exact .inr ht⟩
    · exact ⟨3, by rw [carpetCyclicTile_def]; exact .inl ht⟩
    · exact ⟨0, by rw [carpetCyclicTile_def]; exact .inr ht⟩
    · exact absurd ⟨rfl, rfl⟩ hnot
    · exact ⟨2, by rw [carpetCyclicTile_def]; exact .inr ht⟩
    · exact ⟨1, by rw [carpetCyclicTile_def]; exact .inl ht⟩
    · exact ⟨1, by rw [carpetCyclicTile_def]; exact .inr ht⟩
    · exact ⟨2, by rw [carpetCyclicTile_def]; exact .inl ht⟩

/-- Distinct indices in `Fin 4` produce distinct cyclic tiles. -/
theorem carpetCyclicTile_injective : Function.Injective carpetCyclicTile := by
  intro i j heq
  have hmid_c : pt (1 / 3) 0 ∈ sierpinskiCarpet :=
    frontier_carpetCell_subset_sierpinskiCarpet (isAdmissibleCarpetCell_zero_zero 1)
      (frontier_carpetCell_eq 1 0 0 ▸
        .inl (mem_reProdIm.mpr ⟨.inr (by norm_num), mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩))
  let p₀ := complexEuclideanEquiv (pt (1 / 3) 0)
  have hp₀ : p₀ ∈ carpetCyclicTile 0 := by
    rw [mem_carpetCyclicTile_zero_iff]
    refine ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hmid_c, ?_, ?_⟩
    · simp only [p₀, complexEuclideanEquiv_apply_zero, pt_re]; norm_num
    · simp only [p₀, complexEuclideanEquiv_apply_one, pt_im]; norm_num
  have hmem_diff : p₀ ∈ carpetCyclicTile (j + (-i)) := by
    have hmem_j : rotPow i p₀ ∈ carpetCyclicTile j :=
      heq ▸ (by simpa using (rotPow_mem_carpetCyclicTile_iff i 0).mpr hp₀)
    rwa [← rotPow_mem_carpetCyclicTile_iff (-i) j, ← rotPow_symm_eq i,
      IsometryEquiv.symm_apply_apply] at hmem_j
  have hdiff0 : j + (-i) = 0 := by
    generalize hd : j + (-i) = d at hmem_diff
    fin_cases d
    · rfl
    · have h := (mem_carpetCyclicTile_one_iff.mp hmem_diff).2.1.1; simp [p₀] at h; norm_num at h
    · have h := (mem_carpetCyclicTile_two_iff.mp hmem_diff).2.2.1; simp [p₀] at h; norm_num at h
    · have h := (mem_carpetCyclicTile_three_iff.mp hmem_diff).2.2.1; simp [p₀] at h; norm_num at h
  exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hdiff0)).symm

/-- The cyclic partition `carpetCyclicTiling` consists of exactly `4` distinct tiles. -/
theorem card_carpetCyclicTiling : carpetCyclicTiling.ncard = 4 := by
  rw [carpetCyclicTiling_def, Set.ncard_range_of_injective carpetCyclicTile_injective,
    Nat.card_fin]

/-- The cyclic partition `carpetCyclicTiling` is nontrivial (contains at least two distinct
tiles). -/
theorem carpetCyclicTiling_nontrivial : carpetCyclicTiling.Nontrivial :=
  ⟨carpetCyclicTile 0, mem_carpetCyclicTiling_iff.mpr ⟨0, rfl⟩,
    carpetCyclicTile 1, mem_carpetCyclicTiling_iff.mpr ⟨1, rfl⟩,
    carpetCyclicTile_injective.ne (by decide)⟩

end CyclicTiles

/-! ### Interface Segments, Relative Interiors, and Separation Set -/

section InterfaceSegments

private noncomputable def segMap (i : Fin 4) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rotPow i (complexEuclideanEquiv (pt (2 / 3) t))

private lemma segMap_isometry (i : Fin 4) : Isometry (segMap i) :=
  (rotPow i).isometry.comp <| Isometry.of_dist_eq fun s t ↦ by
    rw [complexEuclideanEquiv.dist_eq, dist_eq_norm, Real.dist_eq,
      show pt (2 / 3) s - pt (2 / 3) t = ((s - t : ℝ) : ℂ) * I by dsimp [pt]; push_cast; ring,
      norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private noncomputable def cyclicSeg (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rotPow i '' {p : EuclideanSpace ℝ (Fin 2) | p 0 = 2 / 3 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 / 3}

private lemma cyclicSeg_zero_eq :
    cyclicSeg 0 = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 2 / 3 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 / 3} := by
  ext p; simp [cyclicSeg, rotPow_zero_apply]

private lemma cyclicSeg_one_eq :
    cyclicSeg 1 = {p : EuclideanSpace ℝ (Fin 2) | 2 / 3 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 2 / 3} := by
  ext p; simp only [cyclicSeg, rotPow_one_apply, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩ ↦ ?_, fun ⟨hx1, hx2, hy⟩ ↦ ?_⟩
  · subst hq; rw [rot90_apply_zero, rot90_apply_one]; exact ⟨by linarith, by linarith, hq0⟩
  · refine ⟨rot90.symm p, ?_, rot90.apply_symm_apply p⟩
    rw [rot90_symm_apply_zero, rot90_symm_apply_one]; exact ⟨hy, by linarith, by linarith⟩

private lemma cyclicSeg_two_eq :
    cyclicSeg 2 = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 1 / 3 ∧ 2 / 3 ≤ p 1 ∧ p 1 ≤ 1} := by
  ext p; simp only [cyclicSeg, rotPow_two_apply, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩ ↦ ?_, fun ⟨hx, hy1, hy2⟩ ↦ ?_⟩
  · subst hq; simp only [rot90_apply_zero, rot90_apply_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨rot90 (rot90 p), ?_, by ext k; fin_cases k <;> simp [rot90_apply_zero, rot90_apply_one]⟩
    simp only [rot90_apply_zero, rot90_apply_one]; exact ⟨by linarith, by linarith, by linarith⟩

private lemma cyclicSeg_three_eq :
    cyclicSeg 3 = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 1 / 3 ∧ p 1 = 1 / 3} := by
  ext p; simp only [cyclicSeg, rotPow_three_apply, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨q, ⟨hq0, hq1, hq2⟩, hq⟩ ↦ ?_, fun ⟨hx1, hx2, hy⟩ ↦ ?_⟩
  · subst hq; rw [rot90_symm_apply_zero, rot90_symm_apply_one]; exact ⟨hq1, hq2, by linarith⟩
  · refine ⟨rot90 p, ?_, rot90.symm_apply_apply p⟩
    rw [rot90_apply_zero, rot90_apply_one]; exact ⟨by linarith, hx1, hx2⟩

private lemma rotPow_image_cyclicSeg (i j : Fin 4) :
    rotPow i '' cyclicSeg j = cyclicSeg (j + i) := by
  ext p; simp only [cyclicSeg, mem_image, exists_exists_and_eq_and]
  have hcomm : i + j = j + i := add_comm i j
  constructor <;> rintro ⟨q, hq, rfl⟩ <;> exact ⟨q, hq, by rw [rotPow_add, hcomm]⟩

private lemma segMap_image_Icc (i : Fin 4) : segMap i '' Icc (0 : ℝ) (1 / 3) = cyclicSeg i := by
  have h0 : segMap 0 '' Icc (0 : ℝ) (1 / 3) = cyclicSeg 0 := by
    rw [cyclicSeg_zero_eq]; ext p; simp only [mem_image, mem_Icc, mem_ofPred_eq]
    refine ⟨fun ⟨t, ⟨ht1, ht2⟩, ht⟩ ↦ ?_, fun ⟨hx, hy1, hy2⟩ ↦ ⟨p 1, ⟨hy1, hy2⟩, ?_⟩⟩
    · subst ht
      exact ⟨by simp [segMap, rotPow_zero_apply], by simpa [segMap, rotPow_zero_apply] using ht1,
        by simpa [segMap, rotPow_zero_apply] using ht2⟩
    · ext k; fin_cases k <;> simp [segMap, rotPow_zero_apply, hx]
  calc segMap i '' Icc (0 : ℝ) (1 / 3)
      = rotPow i '' (segMap 0 '' Icc (0 : ℝ) (1 / 3)) := by rw [← image_comp]; rfl
    _ = rotPow i '' cyclicSeg 0 := by rw [h0]
    _ = cyclicSeg i := by simpa using rotPow_image_cyclicSeg i 0

private lemma cyclicSeg_subset_sierpinskiCarpetEuc (i : Fin 4) :
    cyclicSeg i ⊆ sierpinskiCarpetEuc := by
  have h0 : cyclicSeg 0 ⊆ sierpinskiCarpetEuc := by
    rw [cyclicSeg_zero_eq]; intro p ⟨hx, hy1, hy2⟩
    rw [mem_sierpinskiCarpetEuc_iff]
    refine frontier_carpetCell_subset_sierpinskiCarpet isAdmissibleCarpetCell_one_zero
      (frontier_carpetCell_eq 1 1 0 ▸ .inl (mem_reProdIm.mpr ⟨.inr ?_, mem_Icc.mpr ⟨?_, ?_⟩⟩))
    · simp [hx]
    · simp; linarith
    · simpa using hy2
  rw [← show (0 : Fin 4) + i = i by simp, ← rotPow_image_cyclicSeg i 0,
    ← rotPow_image_sierpinskiCarpetEuc i]
  exact image_mono h0

private lemma carpetCyclicTile_inter_succ (i : Fin 4) :
    carpetCyclicTile i ∩ carpetCyclicTile (i + 1) = cyclicSeg i := by
  have h0 : carpetCyclicTile 0 ∩ carpetCyclicTile 1 = cyclicSeg 0 := by
    rw [cyclicSeg_zero_eq]; ext p
    rw [mem_inter_iff, mem_carpetCyclicTile_zero_iff, mem_carpetCyclicTile_one_iff, mem_ofPred_eq]
    refine ⟨fun ⟨⟨_, ⟨_, hx2⟩, ⟨hy1, hy2⟩⟩, ⟨_, ⟨hx1, _⟩, _⟩⟩ ↦ ⟨by linarith, hy1, hy2⟩,
      fun ⟨hx, hy1, hy2⟩ ↦ ?_⟩
    have hmem0 : p ∈ cyclicSeg 0 := cyclicSeg_zero_eq.symm ▸ ⟨hx, hy1, hy2⟩
    have hS : p ∈ sierpinskiCarpetEuc := cyclicSeg_subset_sierpinskiCarpetEuc 0 hmem0
    exact ⟨⟨hS, ⟨by linarith, by linarith⟩, ⟨hy1, hy2⟩⟩,
      ⟨hS, ⟨by linarith, by linarith⟩, ⟨hy1, by linarith⟩⟩⟩
  calc carpetCyclicTile i ∩ carpetCyclicTile (i + 1)
      = rotPow i '' (carpetCyclicTile 0 ∩ carpetCyclicTile 1) := by
        rw [image_inter (rotPow i).injective, rotPow_image_carpetCyclicTile,
          rotPow_image_carpetCyclicTile, zero_add, add_comm]
    _ = rotPow i '' cyclicSeg 0 := by rw [h0]
    _ = cyclicSeg i := by simpa using rotPow_image_cyclicSeg i 0

private lemma carpetCyclicTile_inter_add_two (i : Fin 4) :
    carpetCyclicTile i ∩ carpetCyclicTile (i + 2) = ∅ := by
  have h0 : carpetCyclicTile 0 ∩ carpetCyclicTile 2 = ∅ := by
    ext p; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hp0 hp2
    linarith [(mem_carpetCyclicTile_zero_iff.mp hp0).2.2.2,
      (mem_carpetCyclicTile_two_iff.mp hp2).2.2.1]
  calc carpetCyclicTile i ∩ carpetCyclicTile (i + 2)
      = rotPow i '' (carpetCyclicTile 0 ∩ carpetCyclicTile 2) := by
        rw [image_inter (rotPow i).injective, rotPow_image_carpetCyclicTile,
          rotPow_image_carpetCyclicTile, zero_add, add_comm]
    _ = ∅ := by rw [h0, image_empty]

private lemma cyclicSeg_dist_ge {i j : Fin 4} (hne : i ≠ j)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ cyclicSeg i) (hq : q ∈ cyclicSeg j) :
    (1 / 3 : ℝ) ≤ dist p q := by
  have hp' : (rotPow i).symm p ∈ cyclicSeg 0 := by
    rw [rotPow_symm_eq]
    have hmem : rotPow (-i) p ∈ rotPow (-i) '' cyclicSeg i := ⟨p, hp, rfl⟩
    rwa [rotPow_image_cyclicSeg, add_neg_cancel] at hmem
  have hq' : (rotPow i).symm q ∈ cyclicSeg (j + (-i)) := by
    rw [rotPow_symm_eq]
    have hmem : rotPow (-i) q ∈ rotPow (-i) '' cyclicSeg j := ⟨q, hq, rfl⟩
    rwa [rotPow_image_cyclicSeg] at hmem
  rw [← (rotPow i).symm.dist_eq]
  have hcoord : ∀ u v : EuclideanSpace ℝ (Fin 2), |u 0 - v 0| ≤ dist u v ∧ |u 1 - v 1| ≤ dist u v :=
    fun u v ↦ by
      rw [← complexEuclideanEquiv.symm.dist_eq, dist_eq_norm]
      have hre : (complexEuclideanEquiv.symm u - complexEuclideanEquiv.symm v).re = u 0 - v 0 := by
        simp
      have him : (complexEuclideanEquiv.symm u - complexEuclideanEquiv.symm v).im = u 1 - v 1 := by
        simp
      exact ⟨hre ▸ abs_re_le_norm _, him ▸ abs_im_le_norm _⟩
  have hc := hcoord ((rotPow i).symm p) ((rotPow i).symm q)
  rw [cyclicSeg_zero_eq] at hp'
  have hd_ne : j + (-i) ≠ 0 := fun h ↦
    hne (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)).symm
  generalize hd : j + (-i) = d at hq' hd_ne
  fin_cases d
  · exact absurd rfl hd_ne
  · change (rotPow i).symm q ∈ cyclicSeg 1 at hq'; rw [cyclicSeg_one_eq] at hq'
    exact (show (1 / 3 : ℝ) ≤ _ by
      rw [abs_of_nonpos (by linarith [hp'.2.2, hq'.2.2])]; linarith [hp'.2.2, hq'.2.2]).trans hc.2
  · change (rotPow i).symm q ∈ cyclicSeg 2 at hq'; rw [cyclicSeg_two_eq] at hq'
    exact (show (1 / 3 : ℝ) ≤ _ by
      rw [abs_of_nonneg (by linarith [hp'.1, hq'.1])]; linarith [hp'.1, hq'.1]).trans hc.1
  · change (rotPow i).symm q ∈ cyclicSeg 3 at hq'; rw [cyclicSeg_three_eq] at hq'
    exact (show (1 / 3 : ℝ) ≤ _ by
      rw [abs_of_nonneg (by linarith [hp'.1, hq'.2.1])]; linarith [hp'.1, hq'.2.1]).trans hc.1

private lemma isometryEquiv_image_relInterior
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (F A : Set (EuclideanSpace ℝ (Fin 2))) :
    e '' relInterior F A = relInterior (e '' F) (e '' A) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxF, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hx
    refine mem_relInterior_iff_ball.mpr ⟨⟨x, hxF, rfl⟩, r, hr, ?_⟩
    rintro z ⟨⟨w, hwF, rfl⟩, hzball⟩
    rw [mem_ball, e.dist_eq] at hzball
    exact ⟨w, hsub ⟨hwF, mem_ball.mpr hzball⟩, rfl⟩
  · intro hy
    obtain ⟨⟨x, hxF, rfl⟩, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hy
    refine ⟨x, mem_relInterior_iff_ball.mpr ⟨hxF, r, hr, fun w ⟨hwF, hwball⟩ ↦ ?_⟩, rfl⟩
    obtain ⟨u, huA, hueq⟩ := hsub ⟨⟨w, hwF, rfl⟩,
      mem_ball.mpr (by rw [e.dist_eq]; exact mem_ball.mp hwball)⟩
    exact e.injective hueq ▸ huA

private lemma isAdmissibleCarpetCell_top_third (m a : ℕ) (ha : a < 3 ^ m) :
    IsAdmissibleCarpetCell (m + 1) a (3 ^ m) := by
  rw [isAdmissibleCarpetCell_iff]
  have h3m_pos : 0 < 3 ^ m := by positivity
  refine ⟨by rw [pow_succ']; omega, by rw [pow_succ']; omega, fun k hk ⟨ha1, hb1⟩ ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · have hmod : (3 ^ m / 3 ^ k) % 3 = 0 := by
      rw [Nat.pow_div hlt.le (by positivity), show m - k = (m - k - 1) + 1 by omega, pow_succ']
      simp
    omega
  · rw [Nat.div_eq_of_lt ha] at ha1; simp at ha1

private lemma relInterior_carpetCyclicTile_zero :
    relInterior sierpinskiCarpetEuc (carpetCyclicTile 0) =
      carpetCyclicTile 0 \ (cyclicSeg 0 ∪ cyclicSeg 3) := by
  ext p; constructor
  · intro hrel
    have hp0 : p ∈ carpetCyclicTile 0 := relInterior_subset _ _ hrel
    refine ⟨hp0, ?_⟩
    rintro (hseg0 | hseg3)
    · rw [cyclicSeg_zero_eq] at hseg0
      obtain ⟨_, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hrel
      have hp10 : p ∈ sierpinskiCarpetTile 1 1 0 := by
        rw [mem_sierpinskiCarpetTile_one_iff]
        exact ⟨(mem_carpetCyclicTile_zero_iff.mp hp0).1, ⟨by norm_num; linarith [hseg0.1],
          by norm_num; linarith [hseg0.1]⟩, ⟨by norm_num; linarith [hseg0.2.1],
          by norm_num; linarith [hseg0.2.2]⟩⟩
      have hp_rel10 : p ∈ relInterior sierpinskiCarpetEuc (sierpinskiCarpetTile 1 1 0) := by
        refine mem_relInterior_iff_ball.mpr
          ⟨(mem_carpetCyclicTile_zero_iff.mp hp0).1, min r (1 / 3),
            lt_min hr (by norm_num), fun q ⟨hqS, hqball⟩ ↦ ?_⟩
        rcases hsub ⟨hqS, Metric.ball_subset_ball (min_le_left _ _) hqball⟩ with hq00 | hq10
        · have hqx : q 0 ≤ 1 / 3 := by
            have := (mem_sierpinskiCarpetTile_one_iff.mp hq00).2.1.2; norm_num at this; exact this
          have hball := (ball_coord_abs_lt hqball).1
          rw [hseg0.1, abs_lt] at hball; linarith [min_le_right r (1 / 3)]
        · exact hq10
      have hp20 : p ∈ sierpinskiCarpetTile 1 2 0 := by
        rw [mem_sierpinskiCarpetTile_one_iff]
        exact ⟨(mem_carpetCyclicTile_zero_iff.mp hp0).1, ⟨by norm_num; linarith [hseg0.1],
          by norm_num; linarith [hseg0.1]⟩, ⟨by norm_num; linarith [hseg0.2.1],
          by norm_num; linarith [hseg0.2.2]⟩⟩
      have heq := (mem_relInterior_sierpinskiCarpetTile_iff hp10).mp hp_rel10 2 0
        isAdmissibleCarpetCell_two_zero hp20
      omega
    · rw [cyclicSeg_three_eq] at hseg3
      obtain ⟨_, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hrel
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 2)
        (by norm_num : (1 / 3 : ℝ) < 1)
      have hm_lt : (2 : ℝ) / 3 ^ (m + 1) < r := by
        have h1 : (1 : ℝ) / 3 ^ m < r / 2 := by simpa [one_div_pow] using hm
        have h3m : (0 : ℝ) < 3 ^ m := by positivity
        linarith [show (2 : ℝ) / 3 ^ (m + 1) ≤ 2 * (1 / 3 ^ m) by
          rw [pow_succ']; field_simp [h3m.ne']; linarith]
      let a : ℕ := min ⌊p 0 * 3 ^ (m + 1)⌋₊ (3 ^ m - 1)
      have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
      have hadm := isAdmissibleCarpetCell_top_third m a ((min_le_right _ _).trans_lt (by omega))
      have hpow : (0 : ℝ) < 3 ^ (m + 1) := by positivity
      have h3m_real : (0 : ℝ) < 3 ^ m := by positivity
      have hp0_nn : 0 ≤ p 0 := hseg3.1
      have hp_cell : complexEuclideanEquiv.symm p ∈ carpetCell (m + 1) a (3 ^ m) := by
        rw [mem_carpetCell_iff]; simp only [complexEuclideanEquiv_symm_apply, add_re, ofReal_re,
          mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, add_im, mul_im,
          zero_add]
        refine ⟨⟨(div_le_iff₀ hpow).mpr ((Nat.cast_le.mpr (min_le_left _ _)).trans
            (Nat.floor_le (by positivity))), (le_div_iff₀ hpow).mpr ?_⟩,
          ⟨by rw [hseg3.2.2, pow_succ']; field_simp [h3m_real.ne']; norm_num,
           by rw [hseg3.2.2, le_div_iff₀ hpow, pow_succ']; push_cast; linarith⟩⟩
        rcases le_total ⌊p 0 * 3 ^ (m + 1)⌋₊ (3 ^ m - 1) with hle | hge
        · rw [show a = ⌊p 0 * 3 ^ (m + 1)⌋₊ from min_eq_left hle]; push_cast
          exact (Nat.lt_floor_add_one _).le
        · have ha1 : a + 1 = 3 ^ m := by have := min_eq_right hge; omega
          rw [ha1, pow_succ']; push_cast; nlinarith [hseg3.2.1]
      let w : ℂ := pt ((a : ℝ) / 3 ^ (m + 1)) (((3 ^ m + 1 : ℕ) : ℝ) / 3 ^ (m + 1))
      have hw_front : w ∈ frontier (carpetCell (m + 1) a (3 ^ m)) := by
        rw [frontier_carpetCell_eq]
        refine .inr (mem_reProdIm.mpr ⟨mem_Icc.mpr ⟨by simp [w], ?_⟩, .inr (by simp [w])⟩)
        dsimp [w]; rw [pt_re]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hpow.le
      have hw_cell : w ∈ carpetCell (m + 1) a (3 ^ m) := by
        rw [mem_carpetCell_iff]; dsimp [w]; rw [pt_re, pt_im]
        exact ⟨⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hpow.le⟩,
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (3 ^ m)) hpow.le, le_rfl⟩⟩
      have hq_mem : complexEuclideanEquiv w ∈ sierpinskiCarpetEuc ∩ Metric.ball p r := by
        refine ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr
          (frontier_carpetCell_subset_sierpinskiCarpet hadm hw_front), Metric.mem_ball.mpr ?_⟩
        rw [← complexEuclideanEquiv.apply_symm_apply p, complexEuclideanEquiv.dist_eq]
        exact (carpetCell_dist_le hw_cell hp_cell).trans_lt hm_lt
      have hq0 := (mem_carpetCyclicTile_zero_iff.mp (hsub hq_mem)).2.2.2
      rw [complexEuclideanEquiv_apply_one] at hq0; dsimp [w] at hq0; rw [pt_im] at hq0
      linarith [show (1 / 3 : ℝ) < ((3 ^ m + 1 : ℕ) : ℝ) / 3 ^ (m + 1) by
        rw [lt_div_iff₀ hpow, pow_succ']; push_cast; linarith]
  · rintro ⟨hp0, hnot⟩
    have hU_open : IsOpen (carpetCyclicTile 1 ∪ carpetCyclicTile 2 ∪ carpetCyclicTile 3)ᶜ :=
      (((isCompact_carpetCyclicTile 1).isClosed.union (isCompact_carpetCyclicTile 2).isClosed).union
        (isCompact_carpetCyclicTile 3).isClosed).isOpen_compl
    have hpU : p ∈ (carpetCyclicTile 1 ∪ carpetCyclicTile 2 ∪ carpetCyclicTile 3)ᶜ := by
      simp only [mem_compl_iff, mem_union, not_or]
      refine ⟨⟨fun hp1 ↦ hnot (.inl (carpetCyclicTile_inter_succ 0 ▸ ⟨hp0, hp1⟩)),
        fun hp2 ↦ (carpetCyclicTile_inter_add_two 0 ▸ ⟨hp0, hp2⟩ : p ∈ (∅ : Set _))⟩,
        fun hp3 ↦ hnot (.inr ((by simpa using carpetCyclicTile_inter_succ 3 :
          carpetCyclicTile 3 ∩ carpetCyclicTile 0 = cyclicSeg 3) ▸ ⟨hp3, hp0⟩))⟩
    refine mem_relInterior_iff.mpr ⟨(mem_carpetCyclicTile_zero_iff.mp hp0).1, _, hU_open, hpU, ?_⟩
    rintro q ⟨hqS, hqU⟩
    rw [← sUnion_carpetCyclicTiling] at hqS
    simp only [mem_sUnion, mem_carpetCyclicTiling_iff, exists_exists_eq_and] at hqS
    obtain ⟨j, hqj⟩ := hqS
    fin_cases j
    · exact hqj
    · exact absurd (.inl (.inl hqj)) hqU
    · exact absurd (.inl (.inr hqj)) hqU
    · exact absurd (.inr hqj) hqU

private lemma relInterior_carpetCyclicTile (i : Fin 4) :
    relInterior sierpinskiCarpetEuc (carpetCyclicTile i) =
      carpetCyclicTile i \ (cyclicSeg i ∪ cyclicSeg (i + 3)) := by
  calc relInterior sierpinskiCarpetEuc (carpetCyclicTile i)
      = relInterior (rotPow i '' sierpinskiCarpetEuc) (rotPow i '' carpetCyclicTile 0) := by
        rw [rotPow_image_sierpinskiCarpetEuc, rotPow_image_carpetCyclicTile, zero_add]
    _ = rotPow i '' relInterior sierpinskiCarpetEuc (carpetCyclicTile 0) :=
        (isometryEquiv_image_relInterior (rotPow i) _ _).symm
    _ = rotPow i '' (carpetCyclicTile 0 \ (cyclicSeg 0 ∪ cyclicSeg 3)) := by
        rw [relInterior_carpetCyclicTile_zero]
    _ = carpetCyclicTile i \ (cyclicSeg i ∪ cyclicSeg (i + 3)) := by
        rw [image_sdiff (rotPow i).injective, image_union, rotPow_image_carpetCyclicTile,
          rotPow_image_cyclicSeg, rotPow_image_cyclicSeg, zero_add, add_comm (3 : Fin 4)]

private lemma mem_cyclicSeg_of_inter_ne {i j : Fin 4} (hne : i ≠ j)
    {p : EuclideanSpace ℝ (Fin 2)} (hi : p ∈ carpetCyclicTile i) (hj : p ∈ carpetCyclicTile j) :
    p ∈ cyclicSeg i ∪ cyclicSeg (i + 3) := by
  have hd_ne : j - i ≠ 0 := sub_ne_zero.mpr hne.symm
  generalize hd : j - i = d at hd_ne
  rw [show j = i + d by rw [← hd, add_sub_cancel]] at hj
  fin_cases d
  · exact absurd rfl hd_ne
  · exact .inl (carpetCyclicTile_inter_succ i ▸ ⟨hi, hj⟩)
  · exact False.elim (show p ∈ (∅ : Set _) from
      carpetCyclicTile_inter_add_two i ▸
        (⟨hi, hj⟩ : p ∈ carpetCyclicTile i ∩ carpetCyclicTile (i + 2)))
  · have h3 : carpetCyclicTile (i + 3) ∩ carpetCyclicTile i = cyclicSeg (i + 3) := by
      simpa [add_assoc] using carpetCyclicTile_inter_succ (i + 3)
    exact .inr (h3 ▸ ⟨hj, hi⟩)

/-- The `4`-tile cyclic partition `carpetCyclicTiling` is a tile partition of
`sierpinskiCarpetEuc`. -/
theorem isTilePartition_carpetCyclicTiling :
    IsTilePartition sierpinskiCarpetEuc carpetCyclicTiling := by
  rw [isTilePartition_iff]
  refine ⟨(Set.finite_range carpetCyclicTile).countable, fun t ht ↦ ?_,
    sUnion_carpetCyclicTiling, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht
    exact ⟨isCompact_carpetCyclicTile i, isConnected_carpetCyclicTile i⟩
  · obtain ⟨i, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht₁
    obtain ⟨j, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht₂
    rw [Function.onFun, Set.disjoint_left]; intro p hp1 hp2
    rw [relInterior_carpetCyclicTile i] at hp1
    exact hp1.2 (mem_cyclicSeg_of_inter_ne (fun h ↦ hne (congrArg carpetCyclicTile h)) hp1.1
      (relInterior_subset _ _ hp2))

private lemma separationSet_carpetCyclicTiling_eq_iUnion :
    separationSet sierpinskiCarpetEuc carpetCyclicTiling = ⋃ i : Fin 4, cyclicSeg i := by
  ext p; rw [mem_separationSet_iff, mem_iUnion]
  constructor
  · rintro ⟨hpS, hnot⟩
    have hpS' := sUnion_carpetCyclicTiling.symm ▸ hpS
    simp only [mem_sUnion, mem_carpetCyclicTiling_iff, exists_exists_eq_and] at hpS'
    obtain ⟨i, hpi⟩ := hpS'
    have hnot_i := hnot _ (mem_carpetCyclicTiling_iff.mpr ⟨i, rfl⟩)
    rw [relInterior_carpetCyclicTile i, Set.mem_sdiff] at hnot_i
    have hseg : p ∈ cyclicSeg i ∪ cyclicSeg (i + 3) := by by_contra h; exact hnot_i ⟨hpi, h⟩
    exact hseg.elim (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨i + 3, h⟩)
  · rintro ⟨j, hpj⟩
    refine ⟨cyclicSeg_subset_sierpinskiCarpetEuc j hpj, fun t ht hrel ↦ ?_⟩
    obtain ⟨i, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht
    rw [relInterior_carpetCyclicTile i] at hrel
    have hpair : p ∈ carpetCyclicTile j ∩ carpetCyclicTile (j + 1) :=
      (carpetCyclicTile_inter_succ j).symm ▸ hpj
    by_cases hji : j = i
    · exact hrel.2 (mem_cyclicSeg_of_inter_ne
        (by rw [hji]; fin_cases i <;> decide) hrel.1 hpair.2)
    · exact hrel.2 (mem_cyclicSeg_of_inter_ne (Ne.symm hji) hrel.1 hpair.1)

/-- Exact decomposition of the separation set of `carpetCyclicTiling` into four pairwise disjoint
closed line segments of length `1 / 3`. -/
theorem separationSet_carpetCyclicTiling_eq :
    separationSet sierpinskiCarpetEuc carpetCyclicTiling =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 2 / 3 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 / 3} ∪
      {p : EuclideanSpace ℝ (Fin 2) | 2 / 3 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = 2 / 3} ∪
      {p : EuclideanSpace ℝ (Fin 2) | p 0 = 1 / 3 ∧ 2 / 3 ≤ p 1 ∧ p 1 ≤ 1} ∪
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ 1 / 3 ∧ p 1 = 1 / 3} := by
  rw [separationSet_carpetCyclicTiling_eq_iUnion, ← cyclicSeg_zero_eq, ← cyclicSeg_one_eq,
    ← cyclicSeg_two_eq, ← cyclicSeg_three_eq]
  ext p; simp only [mem_iUnion, mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> tauto, fun h ↦ ?_⟩
  rcases h with ((h | h) | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

end InterfaceSegments

/-! ### Ahlfors `1`-Regularity of the Cyclic Separation Set -/

section SeparationAhlforsRegular

private noncomputable def cyclicSepMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun i : Fin 4 ↦ (volume.restrict (Icc (0 : ℝ) (1 / 3))).map (segMap i)

private lemma isAhlforsRegularUpTo_cyclicSepMeasure :
    IsAhlforsRegularUpTo cyclicSepMeasure 1 1 2 (ENNReal.ofReal (1 / 3))
      (separationSet sierpinskiCarpetEuc carpetCyclicTiling) := by
  refine ⟨zero_le_one, zero_lt_one, by norm_num, ENNReal.ofReal_pos.mpr (by norm_num),
    fun x hx r hr hr_lt ↦ ?_⟩
  have hr_third : r < 1 / 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 3)).mp hr_lt
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (separationSet_carpetCyclicTiling_eq_iUnion ▸ hx)
  obtain ⟨t₀, ht₀, rfl⟩ := segMap_image_Icc i ▸ hxi
  let S := separationSet sierpinskiCarpetEuc carpetCyclicTiling
  have hS_meas : MeasurableSet (S ∩ Metric.closedBall (segMap i t₀) r) :=
    (isCompact_separationSet isCompact_sierpinskiCarpetEuc
      carpetCyclicTiling).isClosed.measurableSet.inter measurableSet_closedBall
  have hmeas_sum : cyclicSepMeasure (S ∩ Metric.closedBall (segMap i t₀) r) =
      ∑ j : Fin 4,
        volume (segMap j ⁻¹' (S ∩ Metric.closedBall (segMap i t₀) r) ∩ Icc (0 : ℝ) (1 / 3)) := by
    rw [cyclicSepMeasure, Measure.sum_apply _ hS_meas, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_meas : Measurable (segMap j) := (segMap_isometry j).continuous.measurable
    rw [Measure.map_apply hj_meas hS_meas, Measure.restrict_apply (hj_meas hS_meas)]
  have hterm_ne : ∀ j : Fin 4, j ≠ i →
      volume (segMap j ⁻¹' (S ∩ Metric.closedBall (segMap i t₀) r) ∩ Icc (0 : ℝ) (1 / 3)) = 0 := by
    intro j hji
    have hemp : segMap j ⁻¹' (S ∩ Metric.closedBall (segMap i t₀) r) ∩ Icc (0 : ℝ) (1 / 3) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, ht_ball⟩ ht_Icc
      have hdist_ge : (1 / 3 : ℝ) ≤ dist (segMap j t) (segMap i t₀) :=
        cyclicSeg_dist_ge hji (segMap_image_Icc j ▸ ⟨t, ht_Icc, rfl⟩)
          (segMap_image_Icc i ▸ ⟨t₀, ht₀, rfl⟩)
      linarith [Metric.mem_closedBall.mp ht_ball]
    rw [hemp, measure_empty]
  have hterm_eq : segMap i ⁻¹' (S ∩ Metric.closedBall (segMap i t₀) r) ∩ Icc (0 : ℝ) (1 / 3) =
      Icc (max 0 (t₀ - r)) (min (1 / 3) (t₀ + r)) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_closedBall, mem_Icc,
      (segMap_isometry i).dist_eq, Real.dist_eq, abs_le, max_le_iff, le_min_iff]
    refine ⟨fun ⟨⟨_, h1, h2⟩, ht1, ht2⟩ ↦ ⟨⟨ht1, by linarith⟩, ⟨ht2, by linarith⟩⟩,
      fun ⟨⟨ht1, h1⟩, ⟨ht2, h2⟩⟩ ↦ ⟨⟨?_, by linarith, by linarith⟩, ht1, ht2⟩⟩
    change segMap i t ∈ separationSet sierpinskiCarpetEuc carpetCyclicTiling
    rw [separationSet_carpetCyclicTiling_eq_iUnion]
    exact mem_iUnion.mpr ⟨i, segMap_image_Icc i ▸ ⟨t, ⟨ht1, ht2⟩, rfl⟩⟩
  rw [hmeas_sum,
    Finset.sum_eq_single i (fun j _ hji ↦ hterm_ne j hji) (fun h ↦ absurd (Finset.mem_univ i) h),
    hterm_eq, Real.volume_Icc, Real.rpow_one, one_mul]
  rw [mem_Icc] at ht₀
  have hlow : r ≤ min (1 / 3) (t₀ + r) - max 0 (t₀ - r) := by
    rcases le_or_gt (t₀ + r) (1 / 3) with h1 | h1
    · rw [min_eq_right h1]; linarith [max_le ht₀.1 (by linarith : t₀ - r ≤ t₀)]
    · rw [min_eq_left h1.le]
      rcases le_or_gt 0 (t₀ - r) with h2 | h2
      · rw [max_eq_right h2]; linarith [ht₀.2]
      · rw [max_eq_left h2.le]; linarith
  exact ⟨ENNReal.ofReal_le_ofReal hlow, ENNReal.ofReal_le_ofReal
    (by linarith [min_le_right (1 / 3 : ℝ) (t₀ + r), le_max_right (0 : ℝ) (t₀ - r)])⟩

/-- The separation set of `carpetCyclicTiling` is Hausdorff Ahlfors `1`-regular. -/
theorem isHausdorffAhlforsRegular_separationSet_carpetCyclicTiling :
    IsHausdorffAhlforsRegular 1 (separationSet sierpinskiCarpetEuc carpetCyclicTiling) := by
  have hne : (separationSet sierpinskiCarpetEuc carpetCyclicTiling).Nonempty :=
    ⟨segMap 0 0, separationSet_carpetCyclicTiling_eq_iUnion.symm ▸
      mem_iUnion.mpr ⟨0, segMap_image_Icc 0 ▸ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩⟩
  exact isHausdorffAhlforsRegular_of_isAhlforsRegularUpTo
    (isCompact_separationSet isCompact_sierpinskiCarpetEuc carpetCyclicTiling) hne
    isAhlforsRegularUpTo_cyclicSepMeasure

/-- The separation dimension of `carpetCyclicTiling` is exactly `1`. -/
theorem separationDim_carpetCyclicTiling :
    separationDim sierpinskiCarpetEuc carpetCyclicTiling = 1 :=
  separationDim_eq_of_dimH zero_le_one
    isHausdorffAhlforsRegular_separationSet_carpetCyclicTiling.dimH_eq

end SeparationAhlforsRegular

/-! ### Geometric Regularity, Disjoint Interface Balls, and Joint Witness -/

section GRPVerification

private noncomputable def segMid (i : Fin 4) : EuclideanSpace ℝ (Fin 2) := segMap i (1 / 6)

private lemma segMid_mem_cyclicSeg (i : Fin 4) : segMid i ∈ cyclicSeg i :=
  segMap_image_Icc i ▸ ⟨1 / 6, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma segMid_mem_separationSet (i : Fin 4) :
    segMid i ∈ separationSet sierpinskiCarpetEuc carpetCyclicTiling :=
  separationSet_carpetCyclicTiling_eq_iUnion.symm ▸ mem_iUnion.mpr ⟨i, segMid_mem_cyclicSeg i⟩

private lemma separationSet_inter_ball_segMid_subset (i : Fin 4) :
    separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
      Metric.ball (segMid i) ((1 / 2) * (1 / 6)) ⊆ cyclicSeg i := by
  rintro y ⟨hyS, hyball⟩
  obtain ⟨j, hyj⟩ := mem_iUnion.mp (separationSet_carpetCyclicTiling_eq_iUnion ▸ hyS)
  by_cases hji : j = i
  · exact hji ▸ hyj
  · linarith [cyclicSeg_dist_ge hji hyj (segMid_mem_cyclicSeg i), Metric.mem_ball.mp hyball]

private lemma carpetCyclicTile_uniformRegular (i : Fin 4) :
    ∃ x ∈ carpetCyclicTile i,
      sierpinskiCarpetEuc ∩ Metric.ball x (1 / 6) ⊆ carpetCyclicTile i ∧
        carpetCyclicTile i ⊆ sierpinskiCarpetEuc ∩ Metric.ball x (1 / 2) := by
  have h0 : ∃ x ∈ carpetCyclicTile 0,
      sierpinskiCarpetEuc ∩ Metric.ball x (1 / 6) ⊆ carpetCyclicTile 0 ∧
        carpetCyclicTile 0 ⊆ sierpinskiCarpetEuc ∩ Metric.ball x (1 / 2) := by
    let x₀ := complexEuclideanEquiv (pt (1 / 3) (1 / 6))
    have hx₀_c : pt (1 / 3) (1 / 6) ∈ sierpinskiCarpet :=
      frontier_carpetCell_subset_sierpinskiCarpet (isAdmissibleCarpetCell_zero_zero 1)
        (frontier_carpetCell_eq 1 0 0 ▸
          .inl (mem_reProdIm.mpr ⟨.inr (by norm_num), mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩))
    have hx₀_0 : x₀ 0 = 1 / 3 := by simp [x₀]
    have hx₀_1 : x₀ 1 = 1 / 6 := by simp [x₀]
    refine ⟨x₀, mem_carpetCyclicTile_zero_iff.mpr
      ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hx₀_c,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun y ⟨hyS, hyball⟩ ↦ ?_,
      fun y hy ↦ ?_⟩
    · obtain ⟨h0lt, h1lt⟩ := ball_coord_abs_lt hyball
      rw [hx₀_0, abs_lt] at h0lt; rw [hx₀_1, abs_lt] at h1lt
      exact mem_carpetCyclicTile_zero_iff.mpr
        ⟨hyS, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · obtain ⟨hyS, ⟨hy0lo, hy0hi⟩, ⟨hy1lo, hy1hi⟩⟩ := mem_carpetCyclicTile_zero_iff.mp hy
      refine ⟨hyS, Metric.mem_ball.mpr ?_⟩
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [Real.dist_eq, sq_abs, hx₀_0, hx₀_1]
      have hsq0 : (y 0 - 1 / 3) ^ 2 ≤ (1 / 3) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have hsq1 : (y 1 - 1 / 6) ^ 2 ≤ (1 / 6) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  obtain ⟨x₀, hx₀, hin, hout⟩ := h0
  refine ⟨rotPow i x₀, by simpa using (rotPow_mem_carpetCyclicTile_iff i 0).mpr hx₀,
    fun y ⟨hyS, hyball⟩ ↦ ?_, fun y hy ↦ ?_⟩
  · have hpre : (rotPow i).symm y ∈ sierpinskiCarpetEuc ∩ Metric.ball x₀ (1 / 6) :=
      ⟨(rotPow_mem_sierpinskiCarpetEuc_iff i).mp (by rwa [(rotPow i).apply_symm_apply]),
        Metric.mem_ball.mpr (by rw [← (rotPow i).dist_eq, (rotPow i).apply_symm_apply]
                                exact Metric.mem_ball.mp hyball)⟩
    simpa [(rotPow i).apply_symm_apply] using (rotPow_mem_carpetCyclicTile_iff i 0).mpr (hin hpre)
  · have hpre : (rotPow i).symm y ∈ carpetCyclicTile 0 := by
      rw [← rotPow_mem_carpetCyclicTile_iff i 0, (rotPow i).apply_symm_apply]; simpa using hy
    obtain ⟨hyS', hyball'⟩ := hout hpre
    exact ⟨by simpa [(rotPow i).apply_symm_apply] using
        (rotPow_mem_sierpinskiCarpetEuc_iff i).mpr hyS',
      Metric.mem_ball.mpr (by rw [← (rotPow i).symm.dist_eq, (rotPow i).symm_apply_apply]
                              exact Metric.mem_ball.mp hyball')⟩

/-- The `4`-tile cyclic partition `carpetCyclicTiling` is a literal geometrically regular partition
of `sierpinskiCarpetEuc` with parameters `(rMin, rMax, c, dSep) = (1 / 6, 1 / 2, 1 / 2, 1)`. -/
theorem isGeomRegularPartitionWith_carpetCyclicTiling :
    IsGeomRegularPartitionWith sierpinskiCarpetEuc carpetCyclicTiling
      (1 / 6) (1 / 2) (1 / 2) 1 := by
  rw [isGeomRegularPartitionWith_iff]
  refine ⟨isTilePartition_carpetCyclicTiling, by norm_num, by norm_num, fun t ht ↦ ?_,
    isHausdorffAhlforsRegular_separationSet_carpetCyclicTiling, by norm_num,
    fun t₁ ht₁ t₂ ht₂ hne hint ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht
    exact carpetCyclicTile_uniformRegular i
  · obtain ⟨i, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht₁
    obtain ⟨j, rfl⟩ := mem_carpetCyclicTiling_iff.mp ht₂
    have hd_ne : j - i ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (congrArg carpetCyclicTile h.symm)
    generalize hd : j - i = d at hd_ne
    have hj_eq : j = i + d := by rw [← hd, add_sub_cancel]
    subst hj_eq
    fin_cases d
    · exact absurd rfl hd_ne
    · refine ⟨segMid i, segMid_mem_separationSet i,
        (separationSet_inter_ball_segMid_subset i).trans ?_⟩
      change cyclicSeg i ⊆ closure (carpetCyclicTile i) ∩ closure (carpetCyclicTile (i + 1))
      rw [← carpetCyclicTile_inter_succ i]
      exact inter_subset_inter subset_closure subset_closure
    · change (carpetCyclicTile i ∩ carpetCyclicTile (i + 2)).Nonempty at hint
      rw [carpetCyclicTile_inter_add_two i] at hint
      exact absurd hint Set.not_nonempty_empty
    · refine ⟨segMid (i + 3), segMid_mem_separationSet (i + 3),
        (separationSet_inter_ball_segMid_subset (i + 3)).trans ?_⟩
      change cyclicSeg (i + 3) ⊆ closure (carpetCyclicTile i) ∩ closure (carpetCyclicTile (i + 3))
      have h3 : carpetCyclicTile (i + 3) ∩ carpetCyclicTile i = cyclicSeg (i + 3) := by
        simpa [add_assoc] using carpetCyclicTile_inter_succ (i + 3)
      rw [← h3, inter_comm]
      exact inter_subset_inter subset_closure subset_closure

/-- `carpetCyclicTiling` is a geometrically regular partition of `sierpinskiCarpetEuc`. -/
theorem isGeomRegularPartition_carpetCyclicTiling :
    IsGeomRegularPartition sierpinskiCarpetEuc carpetCyclicTiling :=
  isGeomRegularPartitionWith_carpetCyclicTiling.isGeomRegularPartition

/-- Every tile in `carpetCyclicTiling` has pairwise disjoint separation-set interface balls of
radius `c * rMin = (1 / 2) * (1 / 6)` for its neighbors in the partition graph (`M = 1`). -/
theorem carpetCyclicTiling_disjoint_interfaceBalls :
    ∀ u : carpetCyclicTiling,
      ∃ z : {v : carpetCyclicTiling //
        (partitionGraph sierpinskiCarpetEuc carpetCyclicTiling (1 / 6) (1 / 2)).Adj u v} →
          EuclideanSpace ℝ (Fin 2),
        (∀ e, z e ∈ separationSet sierpinskiCarpetEuc carpetCyclicTiling) ∧
        (∀ e, separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
            Metric.ball (z e) ((1 / 2) * (1 / 6)) ⊆
              closure (u : Set (EuclideanSpace ℝ (Fin 2))) ∩
                closure (e.1 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        Pairwise fun e₁ e₂ ↦
          Disjoint
            (separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
              Metric.ball (z e₁) ((1 / 2) * (1 / 6)))
            (separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
              Metric.ball (z e₂) ((1 / 2) * (1 / 6))) := by
  classical
  intro u
  obtain ⟨i, hi⟩ := mem_carpetCyclicTiling_iff.mp u.2
  choose j hj using fun e : {v : carpetCyclicTiling //
      (partitionGraph sierpinskiCarpetEuc carpetCyclicTiling (1 / 6) (1 / 2)).Adj u v} ↦
    mem_carpetCyclicTiling_iff.mp e.1.2
  have hj_cases : ∀ e, j e = i + 1 ∨ j e = i + 3 := fun e ↦ by
    have hadj := (partitionGraph_adj_iff_inter_nonempty
      isGeomRegularPartitionWith_carpetCyclicTiling u e.1).mp e.2
    have hne_ij : j e ≠ i := fun h ↦
      hadj.1 (Subtype.ext (hi.symm.trans ((congrArg carpetCyclicTile h.symm).trans (hj e))))
    have hd_ne : j e - i ≠ 0 := sub_ne_zero.mpr hne_ij
    generalize hd : j e - i = d at hd_ne
    have hjeq : j e = i + d := by rw [← hd, add_sub_cancel]
    fin_cases d
    · exact absurd rfl hd_ne
    · exact .inl hjeq
    · exfalso; have hint := hadj.2; change j e = i + 2 at hjeq
      rw [← hi, ← hj e, hjeq, carpetCyclicTile_inter_add_two i] at hint
      exact Set.not_nonempty_empty hint
    · exact .inr hjeq
  let segIdx : {v : carpetCyclicTiling //
      (partitionGraph sierpinskiCarpetEuc carpetCyclicTiling (1 / 6) (1 / 2)).Adj u v} → Fin 4 :=
    fun e ↦ if j e = i + 1 then i else i + 3
  refine ⟨fun e ↦ segMid (segIdx e), fun e ↦ segMid_mem_separationSet (segIdx e), fun e ↦ ?_,
    fun e₁ e₂ hne ↦ ?_⟩
  · refine (separationSet_inter_ball_segMid_subset (segIdx e)).trans ?_
    rw [← hi, ← hj e]
    rcases hj_cases e with h1 | h3
    · rw [show segIdx e = i by simp [segIdx, h1], h1, ← carpetCyclicTile_inter_succ i]
      exact inter_subset_inter subset_closure subset_closure
    · have hne1 : j e ≠ i + 1 := by rw [h3]; fin_cases i <;> decide
      have h3' : carpetCyclicTile (i + 3) ∩ carpetCyclicTile i = cyclicSeg (i + 3) := by
        simpa [add_assoc] using carpetCyclicTile_inter_succ (i + 3)
      rw [show segIdx e = i + 3 by simp [segIdx, hne1], h3, ← h3', inter_comm]
      exact inter_subset_inter subset_closure subset_closure
  · have hj_ne : j e₁ ≠ j e₂ := fun h ↦ hne (Subtype.ext (Subtype.ext
      ((hj e₁).symm.trans ((congrArg carpetCyclicTile h).trans (hj e₂)))))
    have hidx_ne : segIdx e₁ ≠ segIdx e₂ := by
      rcases hj_cases e₁ with h1 | h1 <;> rcases hj_cases e₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hj_ne
      · have h2' : j e₂ ≠ i + 1 := by rw [h2]; fin_cases i <;> decide
        simp only [segIdx, h1, h2', ↓reduceIte]; fin_cases i <;> decide
      · have h1' : j e₁ ≠ i + 1 := by rw [h1]; fin_cases i <;> decide
        simp only [segIdx, h1', h2, ↓reduceIte]; fin_cases i <;> decide
      · exact absurd (h1.trans h2.symm) hj_ne
    dsimp only; rw [Set.disjoint_left]; intro y hy₁ hy₂
    have hge := cyclicSeg_dist_ge hidx_ne (separationSet_inter_ball_segMid_subset _ hy₁)
      (separationSet_inter_ball_segMid_subset _ hy₂)
    rw [dist_self] at hge; norm_num at hge

/-- The nontrivial minimal separation dimension of the planar Sierpiński carpet is at most `1`,
witnessed by the `4`-tile cyclic partition `carpetCyclicTiling`. -/
theorem nontrivialMinimalSeparationDim_sierpinskiCarpetEuc_le_one :
    nontrivialMinimalSeparationDim sierpinskiCarpetEuc ≤ 1 := by
  rw [← separationDim_carpetCyclicTiling]
  exact nontrivialMinimalSeparationDim_le_of_isGeomRegularPartition
    carpetCyclicTiling_nontrivial isGeomRegularPartition_carpetCyclicTiling

/-- Joint non-vacuity witness for `chromaticTilingTheorem_euclidean_disjoint` on the planar
Sierpiński carpet `sierpinskiCarpetEuc` via the nontrivial `4`-tile cyclic partition
`carpetCyclicTiling`: there exist positive Ahlfors regularity constants `C₁S, C₂S > 0` such that
all hypotheses of `chromaticTilingTheorem_euclidean_disjoint` hold jointly, yielding the explicit
finite chromatic bound. -/
theorem chromaticTilingTheorem_euclidean_disjoint_witness :
    ∃ C₁S C₂S : ℝ, 0 < C₁S ∧ 0 < C₂S ∧
      IsCompact sierpinskiCarpetEuc ∧
      carpetCyclicTiling.Nontrivial ∧
      IsGeomRegularPartitionWith sierpinskiCarpetEuc carpetCyclicTiling
        (1 / 6) (1 / 2) (1 / 2) 1 ∧
      IsHausdorffAhlforsRegularWith 1 C₁S C₂S
        (separationSet sierpinskiCarpetEuc carpetCyclicTiling) ∧
      (∀ u : carpetCyclicTiling,
        ∃ z : {v : carpetCyclicTiling //
          (partitionGraph sierpinskiCarpetEuc carpetCyclicTiling (1 / 6) (1 / 2)).Adj u v} →
            EuclideanSpace ℝ (Fin 2),
          (∀ e, z e ∈ separationSet sierpinskiCarpetEuc carpetCyclicTiling) ∧
          (∀ e, separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
              Metric.ball (z e) ((1 / 2) * (1 / 6)) ⊆
                closure (u : Set (EuclideanSpace ℝ (Fin 2))) ∩
                  closure (e.1 : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          Pairwise fun e₁ e₂ ↦
            Disjoint
              (separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
                Metric.ball (z e₁) ((1 / 2) * (1 / 6)))
              (separationSet sierpinskiCarpetEuc carpetCyclicTiling ∩
                Metric.ball (z e₂) ((1 / 2) * (1 / 6)))) ∧
      (partitionChromaticNumber sierpinskiCarpetEuc carpetCyclicTiling (1 / 6) (1 / 2) ≠ ⊤ ∧
        ((partitionChromaticNumber sierpinskiCarpetEuc carpetCyclicTiling (1 / 6) (1 / 2)).toNat :
            ℝ) ≤
          chromaticTilingConstantEuclidean 2 C₁S C₂S (1 / 2) 1 1 *
            ((1 / 2 : ℝ) / (1 / 6)) ^ (1 : ℝ)) := by
  obtain ⟨C₁S, C₂S, hS⟩ :=
    isHausdorffAhlforsRegular_iff.mp isHausdorffAhlforsRegular_separationSet_carpetCyclicTiling
  exact ⟨C₁S, C₂S, hS.c₁_pos, hS.c₂_pos, isCompact_sierpinskiCarpetEuc,
    carpetCyclicTiling_nontrivial, isGeomRegularPartitionWith_carpetCyclicTiling, hS,
    carpetCyclicTiling_disjoint_interfaceBalls,
    chromaticTilingTheorem_euclidean_disjoint isCompact_sierpinskiCarpetEuc
      isGeomRegularPartitionWith_carpetCyclicTiling hS
      carpetCyclicTiling_disjoint_interfaceBalls⟩

end GRPVerification

end Papers.arxiv_2501_00892
