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

public import Papers.arxiv_2501_00892.Defs
public import Papers.arxiv_2501_00892.SierpinskiCarpet

/-!
# Canonical Level-`k` Partitions of the Sierpiński Carpet

Canonical level-$k$ tiles `sierpinskiCarpetTile` and partitions `sierpinskiCarpetTiling` of the
Euclidean Sierpiński carpet `sierpinskiCarpetEuc`: compactness, connectedness, tile injectivity,
exact cardinality $8^k$, relative-interior characterization, tile-partition property, level-$0$
geometrically regular partition witness, uniform geometric regularity with radii
$3^{-(k+1)}$ and $3^{-k}$, and pointwise multiplicity bound $\le 4$.

## Main declarations

- **Level-`k` tiles**: `Papers.arxiv_2501_00892.sierpinskiCarpetTile`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTile_def`,
  `Papers.arxiv_2501_00892.mem_sierpinskiCarpetTile_iff`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTile_subset`,
  `Papers.arxiv_2501_00892.isCompact_sierpinskiCarpetTile`,
  `Papers.arxiv_2501_00892.isConnected_sierpinskiCarpetTile`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTile_injective`.
- **Canonical tiling and cardinality**: `Papers.arxiv_2501_00892.sierpinskiCarpetTiling`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_def`,
  `Papers.arxiv_2501_00892.mem_sierpinskiCarpetTiling_iff`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTile_mem_sierpinskiCarpetTiling`,
  `Papers.arxiv_2501_00892.admissiblePairSet`,
  `Papers.arxiv_2501_00892.mem_admissiblePairSet_iff`,
  `Papers.arxiv_2501_00892.card_admissiblePairSet`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_finite`,
  `Papers.arxiv_2501_00892.card_sierpinskiCarpetTiling`.
- **Relative interiors, partition structure, and uniform regularity**:
  `Papers.arxiv_2501_00892.mem_relInterior_sierpinskiCarpetTile_iff`,
  `Papers.arxiv_2501_00892.isTilePartition_sierpinskiCarpetTiling`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_zero_eq`,
  `Papers.arxiv_2501_00892.isGeomRegularPartition_sierpinskiCarpetTiling_zero`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_uniformRegular`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_multiplicity_le_four`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  Section 3, canonical level-$k$ partitions $\mathcal{T}_k$ of the Sierpiński carpet.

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

/-! ### Canonical Level-`k` Tiles and Partition -/

section CanonicalTiling

/-- The `(a, b)`-th level-`k` tile of `sierpinskiCarpetEuc`, obtained by intersecting the carpet
with the `3 ^ (-k)`-grid square `carpetCell k a b` under `complexEuclideanEquiv`. -/
noncomputable def sierpinskiCarpetTile (k a b : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sierpinskiCarpetEuc ∩ (complexEuclideanEquiv '' carpetCell k a b)

/-- Definitional expansion of `sierpinskiCarpetTile`. -/
theorem sierpinskiCarpetTile_def (k a b : ℕ) :
    sierpinskiCarpetTile k a b =
      sierpinskiCarpetEuc ∩ (complexEuclideanEquiv '' carpetCell k a b) := by rfl

/-- Membership characterization for `sierpinskiCarpetTile`. -/
@[simp, grind =] theorem mem_sierpinskiCarpetTile_iff {k a b : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sierpinskiCarpetTile k a b ↔
      x ∈ sierpinskiCarpetEuc ∧ complexEuclideanEquiv.symm x ∈ carpetCell k a b := by
  rw [sierpinskiCarpetTile_def, mem_inter_iff]; exact and_congr_right fun _ ↦
    ⟨fun ⟨_, hz, hx⟩ ↦ hx ▸ by simpa only [IsometryEquiv.symm_apply_apply] using hz,
      fun hx ↦ ⟨complexEuclideanEquiv.symm x, hx, complexEuclideanEquiv.apply_symm_apply x⟩⟩

/-- Every level-`k` tile is a subset of `sierpinskiCarpetEuc`. -/
theorem sierpinskiCarpetTile_subset (k a b : ℕ) :
    sierpinskiCarpetTile k a b ⊆ sierpinskiCarpetEuc := by
  rw [sierpinskiCarpetTile_def]; exact inter_subset_left

/-- The canonical level-`k` partition $\mathcal{T}_k$ of `sierpinskiCarpetEuc`, consisting of all
admissible level-`k` tiles. -/
noncomputable def sierpinskiCarpetTiling (k : ℕ) : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
  {sierpinskiCarpetTile k a b | (a : ℕ) (b : ℕ) (_h : IsAdmissibleCarpetCell k a b)}

/-- Definitional expansion of `sierpinskiCarpetTiling`. -/
theorem sierpinskiCarpetTiling_def (k : ℕ) :
    sierpinskiCarpetTiling k =
      {sierpinskiCarpetTile k a b | (a : ℕ) (b : ℕ) (_h : IsAdmissibleCarpetCell k a b)} := by rfl

/-- Membership characterization for `sierpinskiCarpetTiling`. -/
@[simp, grind =] theorem mem_sierpinskiCarpetTiling_iff {k : ℕ}
    {t : Set (EuclideanSpace ℝ (Fin 2))} :
    t ∈ sierpinskiCarpetTiling k ↔
      ∃ a b : ℕ, IsAdmissibleCarpetCell k a b ∧ sierpinskiCarpetTile k a b = t := by
  rw [sierpinskiCarpetTiling_def]; simp [Set.mem_ofPred_eq]

/-- Any admissible `(a, b)` yields a tile belonging to `sierpinskiCarpetTiling k`. -/
theorem sierpinskiCarpetTile_mem_sierpinskiCarpetTiling {k a b : ℕ}
    (h : IsAdmissibleCarpetCell k a b) :
    sierpinskiCarpetTile k a b ∈ sierpinskiCarpetTiling k :=
  mem_sierpinskiCarpetTiling_iff.mpr ⟨a, b, h, rfl⟩

private noncomputable def carpetAffineMap (k a b : ℕ) (z : ℂ) : ℂ :=
  ((a : ℂ) + (b : ℂ) * I + z) / (3 : ℂ) ^ k

private lemma carpetAffineMap_re (k a b : ℕ) (z : ℂ) :
    (carpetAffineMap k a b z).re = ((a : ℝ) + z.re) / 3 ^ k := by
  rw [carpetAffineMap, div_eq_mul_inv, show (3 : ℂ) ^ k = (((3 ^ k : ℝ) : ℂ)) by push_cast; rfl,
    ← ofReal_inv, mul_comm, mul_re, ofReal_re, ofReal_im]; simp [div_eq_inv_mul]

private lemma carpetAffineMap_im (k a b : ℕ) (z : ℂ) :
    (carpetAffineMap k a b z).im = ((b : ℝ) + z.im) / 3 ^ k := by
  rw [carpetAffineMap, div_eq_mul_inv, show (3 : ℂ) ^ k = (((3 ^ k : ℝ) : ℂ)) by push_cast; rfl,
    ← ofReal_inv, mul_comm, mul_im, ofReal_re, ofReal_im]; simp [div_eq_inv_mul]

private lemma hole_1d_iff (k r c : ℕ) (x : ℝ) :
    (∃ A : ℤ, (3 * A + 1 : ℝ) / 3 ^ (r + k + 1) < ((c : ℝ) + x) / 3 ^ k ∧
      ((c : ℝ) + x) / 3 ^ k < (3 * A + 2 : ℝ) / 3 ^ (r + k + 1)) ↔
    ∃ A' : ℤ, (3 * A' + 1 : ℝ) / 3 ^ (r + 1) < x ∧ x < (3 * A' + 2 : ℝ) / 3 ^ (r + 1) := by
  have hk : (0 : ℝ) < 3 ^ k := by positivity
  have hr : (0 : ℝ) < 3 ^ (r + 1) := by positivity
  have hrk : (0 : ℝ) < 3 ^ (r + k + 1) := by positivity
  have hexp : (3 : ℝ) ^ (r + k + 1) = 3 ^ k * 3 ^ (r + 1) := by
    rw [show r + k + 1 = k + (r + 1) by omega, pow_add]
  have hshift (A : ℤ) (e : ℝ) : (3 * (A + (c : ℤ) * 3 ^ r : ℤ) + e : ℝ) * 3 ^ k =
      (3 * A + e : ℝ) * 3 ^ k + (c : ℝ) * (3 ^ k * 3 ^ (r + 1)) := by
    rw [show (3 : ℝ) ^ (r + 1) = 3 * 3 ^ r by rw [pow_succ']]; push_cast; ring
  refine ⟨fun ⟨A, h1, h2⟩ ↦ ?_, fun ⟨A', h1, h2⟩ ↦ ?_⟩
  · rw [div_lt_div_iff₀ hrk hk, hexp] at h1; rw [div_lt_div_iff₀ hk hrk, hexp] at h2
    have hrhs : (c + x) * (3 ^ k * 3 ^ (r + 1)) =
        (c : ℝ) * (3 ^ k * 3 ^ (r + 1)) + x * 3 ^ (r + 1) * 3 ^ k := by ring
    have h1' := hshift (A - (c : ℤ) * 3 ^ r) 1; rw [sub_add_cancel] at h1'
    have h2' := hshift (A - (c : ℤ) * 3 ^ r) 2; rw [sub_add_cancel] at h2'
    exact ⟨A - (c : ℤ) * 3 ^ r, (div_lt_iff₀ hr).mpr (lt_of_mul_lt_mul_right (by linarith) hk.le),
      (lt_div_iff₀ hr).mpr (lt_of_mul_lt_mul_right (by linarith) hk.le)⟩
  · rw [div_lt_iff₀ hr] at h1; rw [lt_div_iff₀ hr] at h2
    have hrhs : ((c : ℝ) + x) * (3 ^ k * 3 ^ (r + 1)) =
        x * 3 ^ (r + 1) * 3 ^ k + (c : ℝ) * (3 ^ k * 3 ^ (r + 1)) := by ring
    exact ⟨A' + (c : ℤ) * 3 ^ r,
      (div_lt_div_iff₀ hrk hk).mpr (by rw [hexp]; nlinarith [hshift A' 1]),
      (div_lt_div_iff₀ hk hrk).mpr (by rw [hexp]; nlinarith [hshift A' 2])⟩

private lemma carpetAffineMap_mem_sierpinskiHole_add_iff {k a b r : ℕ} {z : ℂ} :
    carpetAffineMap k a b z ∈ sierpinskiHole (r + k) ↔ z ∈ sierpinskiHole r := by
  rw [mem_sierpinskiHole_iff, mem_sierpinskiHole_iff, carpetAffineMap_re, carpetAffineMap_im]
  exact ⟨fun ⟨A, B, hA1, hA2, hB1, hB2⟩ ↦
      let ⟨A', hA'⟩ := (hole_1d_iff k r a z.re).mp ⟨A, hA1, hA2⟩
      let ⟨B', hB'⟩ := (hole_1d_iff k r b z.im).mp ⟨B, hB1, hB2⟩
      ⟨A', B', hA'.1, hA'.2, hB'.1, hB'.2⟩,
    fun ⟨A', B', hA'1, hA'2, hB'1, hB'2⟩ ↦
      let ⟨A, hA⟩ := (hole_1d_iff k r a z.re).mpr ⟨A', hA'1, hA'2⟩
      let ⟨B, hB⟩ := (hole_1d_iff k r b z.im).mpr ⟨B', hB'1, hB'2⟩
      ⟨A, B, hA.1, hA.2, hB.1, hB.2⟩⟩

private lemma carpetAffineMap_image_unitSquare (k a b : ℕ) :
    carpetAffineMap k a b '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) = carpetCell k a b := by
  ext w; have hpow : (0 : ℝ) < 3 ^ k := by positivity
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩; rw [mem_reProdIm, mem_Icc, mem_Icc] at hz
    rw [mem_carpetCell_iff, carpetAffineMap_re, carpetAffineMap_im]
    refine ⟨⟨div_le_div_of_nonneg_right (by linarith [hz.1.1]) hpow.le, ?_⟩,
        ⟨div_le_div_of_nonneg_right (by linarith [hz.2.1]) hpow.le, ?_⟩⟩ <;>
      · push_cast; exact div_le_div_of_nonneg_right (by linarith) hpow.le
  · rw [mem_carpetCell_iff] at hw; let z := pt (3 ^ k * w.re - a) (3 ^ k * w.im - b)
    have h1d (u : ℝ) (c : ℕ) (hu : (c : ℝ) / 3 ^ k ≤ u ∧ u ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ k) :
        3 ^ k * u - c ∈ Icc (0 : ℝ) 1 ∧ ((c : ℝ) + (3 ^ k * u - c)) / 3 ^ k = u :=
      ⟨⟨by linarith [(div_le_iff₀ hpow).mp hu.1],
        by have h := (le_div_iff₀ hpow).mp hu.2; push_cast at h; linarith⟩,
       by field_simp [hpow.ne']; ring⟩
    exact ⟨z, mem_reProdIm.mpr ⟨by simpa [z] using (h1d w.re a hw.1).1,
      by simpa [z] using (h1d w.im b hw.2).1⟩,
      Complex.ext
        (by rw [carpetAffineMap_re]; dsimp [z]; rw [pt_re]; exact (h1d w.re a hw.1).2)
        (by rw [carpetAffineMap_im]; dsimp [z]; rw [pt_im]; exact (h1d w.im b hw.2).2)⟩

private lemma carpetAffineMap_image_sierpinskiCarpet {k a b : ℕ}
    (hadm : IsAdmissibleCarpetCell k a b) :
    carpetAffineMap k a b '' sierpinskiCarpet = sierpinskiCarpet ∩ carpetCell k a b := by
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hw_cell : carpetAffineMap k a b z ∈ carpetCell k a b :=
      carpetAffineMap_image_unitSquare k a b ▸ ⟨z, sierpinskiCarpet_subset_unitSquare hz, rfl⟩
    have hw_stage := mem_sierpinskiCarpetStage_iff.mp
      (carpetCell_subset_sierpinskiCarpetStage hadm hw_cell)
    refine ⟨mem_sierpinskiCarpet_iff_re_im_and_notMem.mpr
      ⟨hw_stage.1, hw_stage.2.1, fun m ↦ ?_⟩, hw_cell⟩
    rcases lt_or_ge m k with hm | hmk
    · exact hw_stage.2.2 m hm
    · rw [show m = (m - k) + k by omega, carpetAffineMap_mem_sierpinskiHole_add_iff]
      exact (mem_sierpinskiCarpet_iff_re_im_and_notMem.mp hz).2.2 (m - k)
  · rintro ⟨hw_c, hw_cell⟩; rw [← carpetAffineMap_image_unitSquare k a b] at hw_cell
    obtain ⟨z, hz_sq, rfl⟩ := hw_cell; rw [mem_reProdIm, mem_Icc, mem_Icc] at hz_sq
    refine ⟨z, mem_sierpinskiCarpet_iff_re_im_and_notMem.mpr
      ⟨hz_sq.1, hz_sq.2, fun r ↦ ?_⟩, rfl⟩
    rw [← carpetAffineMap_mem_sierpinskiHole_add_iff (k := k) (a := a) (b := b)]
    exact (mem_sierpinskiCarpet_iff_re_im_and_notMem.mp hw_c).2.2 (r + k)

private lemma sierpinskiCarpetTile_eq_image {k a b : ℕ} (hadm : IsAdmissibleCarpetCell k a b) :
    sierpinskiCarpetTile k a b =
      (complexEuclideanEquiv ∘ carpetAffineMap k a b) '' sierpinskiCarpet := by
  rw [image_comp, carpetAffineMap_image_sierpinskiCarpet hadm, sierpinskiCarpetTile_def,
    sierpinskiCarpetEuc_def, ← image_inter complexEuclideanEquiv.injective]

/-- Every admissible level-`k` tile is compact. -/
theorem isCompact_sierpinskiCarpetTile {k a b : ℕ} (hadm : IsAdmissibleCarpetCell k a b) :
    IsCompact (sierpinskiCarpetTile k a b) := by
  rw [sierpinskiCarpetTile_eq_image hadm]
  exact isCompact_sierpinskiCarpet.image
    (complexEuclideanEquiv.continuous.comp ((continuous_const.add continuous_id).div_const _))

/-- Every admissible level-`k` tile is connected. -/
theorem isConnected_sierpinskiCarpetTile {k a b : ℕ} (hadm : IsAdmissibleCarpetCell k a b) :
    IsConnected (sierpinskiCarpetTile k a b) := by
  rw [sierpinskiCarpetTile_eq_image hadm]
  exact isConnected_sierpinskiCarpet.image _
    (complexEuclideanEquiv.continuous.comp
      ((continuous_const.add continuous_id).div_const _)).continuousOn

private lemma eq_of_mem_interior_and_cell {k a b a' b' : ℕ} {w : ℂ}
    (hw_int : w ∈ interior (carpetCell k a' b')) (hw_cell : w ∈ carpetCell k a b) :
    a' = a ∧ b' = b := by
  rw [mem_carpetCell_iff] at hw_cell
  rw [carpetCell_eq_reProdIm, interior_reProdIm, interior_Icc, interior_Icc, mem_reProdIm,
    mem_Ioo, mem_Ioo] at hw_int
  have hpow : (0 : ℝ) < 3 ^ k := by positivity
  have ha1 : a' < a + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hw_int.1.1.trans_le hw_cell.1.2)
  have ha2 : a < a' + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hw_cell.1.1.trans_lt hw_int.1.2)
  have hb1 : b' < b + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hw_int.2.1.trans_le hw_cell.2.2)
  have hb2 : b < b' + 1 := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hw_cell.2.1.trans_lt hw_int.2.2)
  exact ⟨by omega, by omega⟩

/-- Level-`k` tiles determine their admissible grid coordinates uniquely. -/
theorem sierpinskiCarpetTile_injective {k a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsAdmissibleCarpetCell k a₁ b₁)
    (heq : sierpinskiCarpetTile k a₁ b₁ = sierpinskiCarpetTile k a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨w, hw_int, hw_c⟩ := interior_carpetCell_inter_sierpinskiCarpet_nonempty h₁
  have hw_t1 : complexEuclideanEquiv w ∈ sierpinskiCarpetTile k a₁ b₁ :=
    mem_sierpinskiCarpetTile_iff.mpr ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hw_c,
      by simpa only [IsometryEquiv.symm_apply_apply] using interior_subset hw_int⟩
  rw [heq, mem_sierpinskiCarpetTile_iff, complexEuclideanEquiv.symm_apply_apply] at hw_t1
  exact eq_of_mem_interior_and_cell hw_int hw_t1.2

/-- The finite set of all admissible level-`k` carpet cell index pairs `(a, b)`. -/
def admissiblePairSet : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | k + 1 => (admissiblePairSet k).biUnion fun ab ↦
      Finset.univ.image fun d : Fin 8 ↦
        (3 * ab.1 + (carpetDigit d).1, 3 * ab.2 + (carpetDigit d).2)

/-- Membership in `admissiblePairSet k` characterizes `IsAdmissibleCarpetCell k`. -/
theorem mem_admissiblePairSet_iff {k a b : ℕ} :
    (a, b) ∈ admissiblePairSet k ↔ IsAdmissibleCarpetCell k a b := by
  induction k generalizing a b with
  | zero => simp [admissiblePairSet, isAdmissibleCarpetCell_zero_iff]
  | succ k ih =>
    simp only [admissiblePairSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.exists, Prod.mk.injEq, ih]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨a', b', hadm, d, hda, hdb⟩; have hs := carpetDigit_spec d
      rw [← hda, ← hdb]; exact isAdmissibleCarpetCell_mul_three_add hadm hs.1 hs.2.1 hs.2.2
    · obtain ⟨hadm', h0⟩ := isAdmissibleCarpetCell_div_three h
      obtain ⟨d, hd⟩ := exists_carpetDigit (Nat.mod_lt a (by omega)) (Nat.mod_lt b (by omega)) h0
      exact ⟨a / 3, b / 3, hadm', d, by have := congrArg Prod.fst hd; dsimp at this; omega,
        by have := congrArg Prod.snd hd; dsimp at this; omega⟩

/-- The finite set `admissiblePairSet k` has exact cardinality $8^k$. -/
theorem card_admissiblePairSet (k : ℕ) : (admissiblePairSet k).card = 8 ^ k := by
  induction k with
  | zero => simp [admissiblePairSet]
  | succ k ih =>
    rw [admissiblePairSet, Finset.card_biUnion]
    · have himg (ab : ℕ × ℕ) : (Finset.univ.image fun d : Fin 8 ↦
          (3 * ab.1 + (carpetDigit d).1, 3 * ab.2 + (carpetDigit d).2)).card = 8 := by
        rw [Finset.card_image_of_injective _ fun d₁ d₂ heq ↦ ?_, Finset.card_univ, Fintype.card_fin]
        simp only [Prod.mk.injEq] at heq
        exact carpetDigit_injective (Prod.ext (by omega) (by omega))
      simp only [himg, Finset.sum_const, smul_eq_mul, ih, pow_succ]
    · intro ab₁ _ ab₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨d₁, rfl⟩ := hp₁; obtain ⟨d₂, heq⟩ := hp₂
      have hs1 := carpetDigit_spec d₁; have hs2 := carpetDigit_spec d₂
      simp only [Prod.mk.injEq] at heq; exact hne (Prod.ext (by omega) (by omega))

private lemma sierpinskiCarpetTiling_eq_image (k : ℕ) : sierpinskiCarpetTiling k =
      ((admissiblePairSet k).image fun ab ↦ sierpinskiCarpetTile k ab.1 ab.2 : Set _) := by
  ext t; simp only [mem_sierpinskiCarpetTiling_iff, Finset.mem_coe, Finset.mem_image, Prod.exists,
    mem_admissiblePairSet_iff]

/-- `sierpinskiCarpetTiling k` is finite for every level `k`. -/
theorem sierpinskiCarpetTiling_finite (k : ℕ) : (sierpinskiCarpetTiling k).Finite := by
  rw [sierpinskiCarpetTiling_eq_image]; exact Finset.finite_toSet _

/-- The canonical level-`k` partition `sierpinskiCarpetTiling k` has exact cardinality $8^k$. -/
theorem card_sierpinskiCarpetTiling (k : ℕ) : (sierpinskiCarpetTiling k).ncard = 8 ^ k := by
  rw [sierpinskiCarpetTiling_eq_image, Set.ncard_coe_finset, Finset.card_image_of_injOn,
    card_admissiblePairSet]
  intro ab₁ hab₁ ab₂ _ heq
  have hp := sierpinskiCarpetTile_injective (mem_admissiblePairSet_iff.mp hab₁) heq
  exact Prod.ext hp.1 hp.2

private lemma exists_interior_carpetCell_near {k a b : ℕ} (hadm : IsAdmissibleCarpetCell k a b)
    {z : ℂ} (hz : z ∈ sierpinskiCarpet ∩ carpetCell k a b) {r : ℝ} (hr : 0 < r) :
    ∃ z' ∈ sierpinskiCarpet ∩ interior (carpetCell k a b), dist z' z < r := by
  obtain ⟨w, hw, rfl⟩ := (carpetAffineMap_image_sierpinskiCarpet hadm).symm ▸ hz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < r / 2)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have hN_pow : (2 : ℝ) / 3 ^ N < r := by
    have hN' : (1 : ℝ) / 3 ^ N < r / 2 := by simpa [one_div_pow] using hN
    linarith [show (2 : ℝ) / 3 ^ N = 2 * (1 / 3 ^ N) by ring]
  have hw_stage := mem_sierpinskiCarpet_iff.mp hw N
  rw [sierpinskiCarpetStage_eq_biUnion_carpetCell] at hw_stage
  simp only [mem_iUnion, exists_prop] at hw_stage; obtain ⟨p, q, hpq_adm, hw_cell⟩ := hw_stage
  obtain ⟨w', hw'_int, hw'_c⟩ := interior_carpetCell_inter_sierpinskiCarpet_nonempty hpq_adm
  have hw'_unit : (0 < w'.re ∧ w'.re < 1) ∧ (0 < w'.im ∧ w'.im < 1) := by
    rw [carpetCell_eq_reProdIm, interior_reProdIm, interior_Icc, interior_Icc, mem_reProdIm,
      mem_Ioo, mem_Ioo] at hw'_int
    have hpowN : (0 : ℝ) < 3 ^ N := by positivity
    exact ⟨⟨lt_of_le_of_lt (by positivity) hw'_int.1.1,
        hw'_int.1.2.trans_le ((div_le_one hpowN).mpr (by exact_mod_cast hpq_adm.1))⟩,
      ⟨lt_of_le_of_lt (by positivity) hw'_int.2.1,
        hw'_int.2.2.trans_le ((div_le_one hpowN).mpr (by exact_mod_cast hpq_adm.2.1))⟩⟩
  refine ⟨carpetAffineMap k a b w', ⟨((carpetAffineMap_image_sierpinskiCarpet hadm).subset
      ⟨w', hw'_c, rfl⟩).1, ?_⟩, ?_⟩
  · rw [carpetCell_eq_reProdIm, interior_reProdIm, interior_Icc, interior_Icc, mem_reProdIm,
      mem_Ioo, mem_Ioo, carpetAffineMap_re, carpetAffineMap_im]
    have hpowk : (0 : ℝ) < 3 ^ k := by positivity
    exact ⟨⟨div_lt_div_of_pos_right (by linarith [hw'_unit.1.1]) hpowk,
        div_lt_div_of_pos_right (by push_cast; linarith [hw'_unit.1.2]) hpowk⟩,
      ⟨div_lt_div_of_pos_right (by linarith [hw'_unit.2.1]) hpowk,
        div_lt_div_of_pos_right (by push_cast; linarith [hw'_unit.2.2]) hpowk⟩⟩
  · have hdist_aff : dist (carpetAffineMap k a b w') (carpetAffineMap k a b w) =
        dist w' w / 3 ^ k := by
      rw [dist_eq_norm, dist_eq_norm,
        show carpetAffineMap k a b w' - carpetAffineMap k a b w = (w' - w) / (3 : ℂ) ^ k by
          dsimp [carpetAffineMap]; ring,
        norm_div, norm_pow, norm_ofNat]
    rw [hdist_aff]
    calc dist w' w / 3 ^ k ≤ dist w' w := div_le_self dist_nonneg (one_le_pow₀ (by norm_num))
      _ ≤ 2 / 3 ^ N := carpetCell_dist_le (interior_subset hw'_int) hw_cell
      _ < r := hN_pow

/-- A point `x` of `sierpinskiCarpetTile k a b` lies in its relative interior inside
`sierpinskiCarpetEuc` if and only if `(a, b)` is the unique admissible level-`k` tile containing
`x`. -/
theorem mem_relInterior_sierpinskiCarpetTile_iff {k a b : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sierpinskiCarpetTile k a b) :
    x ∈ relInterior sierpinskiCarpetEuc (sierpinskiCarpetTile k a b) ↔
      ∀ a' b' : ℕ, IsAdmissibleCarpetCell k a' b' →
        x ∈ sierpinskiCarpetTile k a' b' → a' = a ∧ b' = b := by
  refine ⟨fun hrel a' b' hadm' hx' ↦ ?_, fun huniq ↦ ?_⟩
  · obtain ⟨_, r, hr, hsub⟩ := mem_relInterior_iff_ball.mp hrel
    have hz' : complexEuclideanEquiv.symm x ∈ sierpinskiCarpet ∩ carpetCell k a' b' :=
      ⟨mem_sierpinskiCarpetEuc_iff.mp (mem_sierpinskiCarpetTile_iff.mp hx').1,
        (mem_sierpinskiCarpetTile_iff.mp hx').2⟩
    obtain ⟨z', ⟨hz'_c, hz'_int⟩, hdist⟩ := exists_interior_carpetCell_near hadm' hz' hr
    have heuc_mem : complexEuclideanEquiv z' ∈ sierpinskiCarpetEuc ∩ ball x r :=
      ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hz'_c, by
        rwa [mem_ball, ← complexEuclideanEquiv.apply_symm_apply x,
          complexEuclideanEquiv.dist_eq]⟩
    have ht := (mem_sierpinskiCarpetTile_iff.mp (hsub heuc_mem)).2
    rw [complexEuclideanEquiv.symm_apply_apply] at ht; exact eq_of_mem_interior_and_cell hz'_int ht
  · let bad : Set (EuclideanSpace ℝ (Fin 2)) :=
      ⋃ ab ∈ (admissiblePairSet k).filter (· ≠ (a, b)),
        complexEuclideanEquiv '' carpetCell k ab.1 ab.2
    have hbad_closed : IsClosed bad :=
      ((admissiblePairSet k).filter (· ≠ (a, b))).finite_toSet.isClosed_biUnion fun _ _ ↦ by
        rw [carpetCell_eq_reProdIm]
        exact complexEuclideanEquiv.toHomeomorph.isClosed_image.mpr
          (isClosed_Icc.reProdIm isClosed_Icc)
    have hx_not_bad : x ∉ bad := by
      simp only [bad, mem_iUnion, Finset.mem_filter, exists_prop, not_exists, not_and]
      rintro ⟨a', b'⟩ ⟨hadm_ab, hne⟩ hmem
      have heq := huniq a' b' (mem_admissiblePairSet_iff.mp hadm_ab)
        (sierpinskiCarpetTile_def k a' b' ▸ ⟨(mem_sierpinskiCarpetTile_iff.mp hx).1, hmem⟩)
      exact hne (Prod.ext heq.1 heq.2)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hbad_closed.isOpen_compl x hx_not_bad
    refine mem_relInterior_iff_ball.mpr
      ⟨(mem_sierpinskiCarpetTile_iff.mp hx).1, r, hr, fun y ⟨hy_c, hy_ball⟩ ↦ ?_⟩
    obtain ⟨a', b', hadm', hy_cell⟩ := by
      simpa only [sierpinskiCarpetStage_eq_biUnion_carpetCell, mem_iUnion, exists_prop] using
        mem_sierpinskiCarpet_iff.mp (mem_sierpinskiCarpetEuc_iff.mp hy_c) k
    by_cases heq : (a', b') = (a, b)
    · obtain ⟨rfl, rfl⟩ := heq; exact mem_sierpinskiCarpetTile_iff.mpr ⟨hy_c, hy_cell⟩
    · refine absurd ?_ (hball hy_ball); simp only [bad, mem_iUnion, Finset.mem_filter, exists_prop]
      exact ⟨(a', b'), ⟨mem_admissiblePairSet_iff.mpr hadm', heq⟩, _, hy_cell,
        complexEuclideanEquiv.apply_symm_apply y⟩

/-- For every level `k : ℕ`, `sierpinskiCarpetTiling k` is a tile partition of
`sierpinskiCarpetEuc`. -/
theorem isTilePartition_sierpinskiCarpetTiling (k : ℕ) :
    IsTilePartition sierpinskiCarpetEuc (sierpinskiCarpetTiling k) := by
  rw [isTilePartition_iff]
  refine ⟨(sierpinskiCarpetTiling_finite k).countable, fun t ht ↦ ?_, ?_, ?_⟩
  · obtain ⟨_, _, hadm, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht
    exact ⟨isCompact_sierpinskiCarpetTile hadm, isConnected_sierpinskiCarpetTile hadm⟩
  · ext x; rw [mem_sUnion]; refine ⟨fun ⟨_, ht, hxt⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨a, b, _, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht
      exact sierpinskiCarpetTile_subset k a b hxt
    · obtain ⟨a, b, hadm, hcell⟩ := by
        simpa only [sierpinskiCarpetStage_eq_biUnion_carpetCell, mem_iUnion, exists_prop] using
          mem_sierpinskiCarpet_iff.mp (mem_sierpinskiCarpetEuc_iff.mp hx) k
      exact ⟨_, sierpinskiCarpetTile_mem_sierpinskiCarpetTiling hadm,
        mem_sierpinskiCarpetTile_iff.mpr ⟨hx, hcell⟩⟩
  · intro t₁ ht₁ t₂ ht₂ hne
    obtain ⟨_, _, _, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht₁
    obtain ⟨a₂, b₂, hadm₂, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht₂
    rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    have heq := (mem_relInterior_sierpinskiCarpetTile_iff
      (relInterior_subset _ _ hx₁)).mp hx₁ a₂ b₂ hadm₂ (relInterior_subset _ _ hx₂)
    exact hne (by rw [heq.1, heq.2])

/-- At level `k = 0`, the canonical partition reduces to `{sierpinskiCarpetEuc}`. -/
theorem sierpinskiCarpetTiling_zero_eq : sierpinskiCarpetTiling 0 = {sierpinskiCarpetEuc} := by
  have h0 : sierpinskiCarpetTile 0 0 0 = sierpinskiCarpetEuc := Set.ext fun x ↦ by
    rw [mem_sierpinskiCarpetTile_iff, carpetCell_zero_zero_zero, and_iff_left_iff_imp]
    exact fun hx ↦ sierpinskiCarpet_subset_unitSquare (mem_sierpinskiCarpetEuc_iff.mp hx)
  ext t; simp [isAdmissibleCarpetCell_zero_iff, h0, eq_comm]

/-- The level-`0` canonical partition `sierpinskiCarpetTiling 0` is a geometrically regular
partition of `sierpinskiCarpetEuc`. -/
theorem isGeomRegularPartition_sierpinskiCarpetTiling_zero :
    IsGeomRegularPartition sierpinskiCarpetEuc (sierpinskiCarpetTiling 0) :=
  sierpinskiCarpetTiling_zero_eq ▸ isGeomRegularPartition_singleton
    isCompact_sierpinskiCarpetEuc isConnected_sierpinskiCarpetEuc

/-- Uniform geometric regularity of `sierpinskiCarpetTiling k` with radii
`r_min = 3 ^ (-(k + 1 : ℤ))` and `r_max = 3 ^ (-(k : ℤ))`. -/
theorem sierpinskiCarpetTiling_uniformRegular (k : ℕ) : ∀ t ∈ sierpinskiCarpetTiling k, ∃ x ∈ t,
      sierpinskiCarpetEuc ∩ ball x ((3 : ℝ) ^ (-(k + 1 : ℤ))) ⊆ t ∧
        t ⊆ sierpinskiCarpetEuc ∩ ball x ((3 : ℝ) ^ (-(k : ℤ))) := by
  intro t ht; obtain ⟨a, b, hadm, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht
  let w := pt (((3 * a + 1 : ℕ) : ℝ) / 3 ^ (k + 1)) (((3 * b + 1 : ℕ) : ℝ) / 3 ^ (k + 1))
  let x := complexEuclideanEquiv w
  have hadm_sub := isAdmissibleCarpetCell_mul_three_add
    hadm (i := 0) (j := 0) (by omega) (by omega) (by omega)
  have hw_front : w ∈ frontier (carpetCell (k + 1) (3 * a + 0) (3 * b + 0)) := by
    rw [frontier_carpetCell_eq]
    refine .inl (mem_reProdIm.mpr ⟨.inr (by simp [w]), mem_Icc.mpr ⟨?_, by simp [w]⟩⟩)
    dsimp [w]; rw [pt_im]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (3 * b)) (by positivity)
  have hw_c := frontier_carpetCell_subset_sierpinskiCarpet hadm_sub hw_front
  have hpowk : (0 : ℝ) < 3 ^ k := by positivity
  have hpowk1 : (0 : ℝ) < 3 ^ (k + 1) := by positivity
  have hexp : (3 : ℝ) ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
  have hrmin : (3 : ℝ) ^ (-(k + 1 : ℤ)) = 1 / 3 ^ (k + 1) := by
    rw [show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  have hrmax : (3 : ℝ) ^ (-(k : ℤ)) = 1 / 3 ^ k := by rw [zpow_neg, zpow_natCast, one_div]
  have hw_cell : w ∈ carpetCell k a b := by
    rw [mem_carpetCell_iff]; dsimp [w]; rw [pt_re, pt_im]
    exact ⟨⟨by rw [div_le_div_iff₀ hpowk hpowk1, hexp]; push_cast; linarith,
        by rw [div_le_div_iff₀ hpowk1 hpowk, hexp]; push_cast; linarith⟩,
      ⟨by rw [div_le_div_iff₀ hpowk hpowk1, hexp]; push_cast; linarith,
        by rw [div_le_div_iff₀ hpowk1 hpowk, hexp]; push_cast; linarith⟩⟩
  have hx0 : x 0 = ((3 * a + 1 : ℕ) : ℝ) / 3 ^ (k + 1) := by
    dsimp [x, w]; rw [complexEuclideanEquiv_apply_zero, pt_re]
  have hx1 : x 1 = ((3 * b + 1 : ℕ) : ℝ) / 3 ^ (k + 1) := by
    dsimp [x, w]; rw [complexEuclideanEquiv_apply_one, pt_im]
  refine ⟨x, mem_sierpinskiCarpetTile_iff.mpr
    ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hw_c, by simpa [x] using hw_cell⟩,
    fun y ⟨hy_c, hy_ball⟩ ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hy0_lt, hy1_lt⟩ := ball_coord_abs_lt (hrmin ▸ hy_ball)
    rw [hx0, abs_lt] at hy0_lt; rw [hx1, abs_lt] at hy1_lt
    have hcoord (v : ℝ) (c : ℕ)
        (hv : -(1 / 3 ^ (k + 1)) < v - ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) ∧
          v - ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) < 1 / 3 ^ (k + 1)) :
        (c : ℝ) / 3 ^ k ≤ v ∧ v ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ k := by
      have h1 : (c : ℝ) / 3 ^ k = ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) - 1 / 3 ^ (k + 1) := by
        rw [hexp]; push_cast; field_simp [hpowk.ne']; ring
      have h2 : ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 1 / 3 ^ (k + 1) ≤
          ((c + 1 : ℕ) : ℝ) / 3 ^ k := by
        rw [show ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) + 1 / 3 ^ (k + 1) =
            (3 * c + 2 : ℝ) / 3 ^ (k + 1) by push_cast; ring,
          div_le_div_iff₀ hpowk1 hpowk, hexp]; push_cast; linarith
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    rw [mem_sierpinskiCarpetTile_iff, mem_carpetCell_iff]
    exact ⟨hy_c, by simpa using hcoord (y 0) a hy0_lt, by simpa using hcoord (y 1) b hy1_lt⟩
  · rw [mem_sierpinskiCarpetTile_iff, mem_carpetCell_iff] at hy
    refine ⟨hy.1, mem_ball.mpr ?_⟩
    rw [hrmax, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs, hx0, hx1]
    have hbd (t : ℝ) (c : ℕ) (ht : (c : ℝ) / 3 ^ k ≤ t ∧ t ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ k) :
        (t - ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1)) ^ 2 ≤ (2 / 3 * (1 / 3 ^ k)) ^ 2 :=
      sq_le_sq' (by linarith [ht.1,
          show ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) - (c : ℝ) / 3 ^ k =
            1 / 3 * (1 / 3 ^ k) by rw [hexp]; push_cast; field_simp [hpowk.ne']; ring,
          show (0 : ℝ) < 1 / 3 ^ k by positivity])
        (by linarith [ht.2,
          show ((c + 1 : ℕ) : ℝ) / 3 ^ k - ((3 * c + 1 : ℕ) : ℝ) / 3 ^ (k + 1) =
            2 / 3 * (1 / 3 ^ k) by rw [hexp]; push_cast; field_simp [hpowk.ne']; ring])
    have h0 := hbd (y 0) a ((by simp : (complexEuclideanEquiv.symm y).re = y 0) ▸ hy.2.1)
    have h1 := hbd (y 1) b ((by simp : (complexEuclideanEquiv.symm y).im = y 1) ▸ hy.2.2)
    have hpos_sq : (0 : ℝ) < (1 / 3 ^ k) ^ 2 := by positivity
    have h89 : (2 / 3 * (1 / 3 ^ k)) ^ 2 + (2 / 3 * (1 / 3 ^ k)) ^ 2 =
        (8 / 9 : ℝ) * (1 / 3 ^ k) ^ 2 := by ring
    exact (Real.sqrt_lt' (by positivity)).mpr (by linarith)

/-- Every point of `EuclideanSpace ℝ (Fin 2)` belongs to at most `4` tiles of
`sierpinskiCarpetTiling k`. -/
theorem sierpinskiCarpetTiling_multiplicity_le_four (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    {t ∈ sierpinskiCarpetTiling k | x ∈ t}.ncard ≤ 4 := by
  let cand := ({⌊x 0 * 3 ^ k⌋₊ - 1, ⌊x 0 * 3 ^ k⌋₊} : Finset ℕ) ×ˢ
    ({⌊x 1 * 3 ^ k⌋₊ - 1, ⌊x 1 * 3 ^ k⌋₊} : Finset ℕ)
  have hcoord (v : ℝ) (c : ℕ) (hc : (c : ℝ) / 3 ^ k ≤ v ∧ v ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ k) :
      c ∈ ({⌊v * 3 ^ k⌋₊ - 1, ⌊v * 3 ^ k⌋₊} : Finset ℕ) := by
    have hpow : (0 : ℝ) < 3 ^ k := by positivity
    have hlo : (c : ℝ) ≤ v * 3 ^ k := (div_le_iff₀ hpow).mp hc.1
    have hhi : v * 3 ^ k ≤ (c : ℝ) + 1 := by
      have h1 := (le_div_iff₀ hpow).mp hc.2; push_cast at h1; exact h1
    have hfl1 := Nat.floor_le ((Nat.cast_nonneg c).trans hlo)
    have hc_le : c ≤ ⌊v * 3 ^ k⌋₊ := by
      have : c < ⌊v * 3 ^ k⌋₊ + 1 := by exact_mod_cast hlo.trans_lt (Nat.lt_floor_add_one _)
      omega
    have hc_ge : ⌊v * 3 ^ k⌋₊ - 1 ≤ c := by
      by_cases hm : ⌊v * 3 ^ k⌋₊ = 0
      · simp [hm]
      · have hcast : ((⌊v * 3 ^ k⌋₊ - 1 : ℕ) : ℝ) = (⌊v * 3 ^ k⌋₊ : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm), Nat.cast_one]
        have : ⌊v * 3 ^ k⌋₊ - 1 < c + 1 := by
          exact_mod_cast (by linarith : ((⌊v * 3 ^ k⌋₊ - 1 : ℕ) : ℝ) < (c : ℝ) + 1)
        omega
    rw [Finset.mem_insert, Finset.mem_singleton]; omega
  let imgSet := cand.image (fun pq ↦ sierpinskiCarpetTile k pq.1 pq.2)
  have hsub : {t ∈ sierpinskiCarpetTiling k | x ∈ t} ⊆ (imgSet : Set _) := by
    intro t ⟨ht_mem, hxt⟩; obtain ⟨a, b, _, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht_mem
    have hx_cell := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hxt).2
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨hcoord (x 0) a ((by simp : (complexEuclideanEquiv.symm x).re = x 0) ▸ hx_cell.1),
       hcoord (x 1) b ((by simp : (complexEuclideanEquiv.symm x).im = x 1) ▸ hx_cell.2)⟩, rfl⟩)
  calc {t ∈ sierpinskiCarpetTiling k | x ∈ t}.ncard
      ≤ (imgSet : Set _).ncard := Set.ncard_le_ncard hsub imgSet.finite_toSet
    _ = imgSet.card := Set.ncard_coe_finset imgSet
    _ ≤ cand.card := Finset.card_image_le
    _ ≤ 4 := (Finset.card_product _ _).trans_le
        (Nat.mul_le_mul Finset.card_le_two Finset.card_le_two)

end CanonicalTiling

end Papers.arxiv_2501_00892
