module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pericle Perazzo, Massimiliano Mattei,
   Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, Carlo Vallati, "JPEGs
   Just Got Snipped: Croppable Signatures Against Deepfake Images", arXiv:2512.01845,
   https://arxiv.org/abs/2512.01845, DOI: https://doi.org/10.1109/IJCNN64981.2025.11227387.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01845.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Integration with the JPEG Format: Differential DC Encoding and Block Granularity

Formalizes the mathematical properties of Section 4 (`sec:jpeg_integration`, `main.tex:246-289`) of
Perazzo et al., *"JPEGs Just Got Snipped: Croppable Signatures Against Deepfake Images"*
(`arXiv:2512.01845`):

1. **Differential DC encoding breaks cropping invariance (`main.tex:273-282`)**: JPEG encodes each
   block's DC (zero-frequency) coefficient as the difference from the block to its left, storing
   absolute values only in the leftmost column. We prove exact invertibility
   (`diffDecode_diffEncode`) and show that cropping starting at `j₁ > 1` alters the leftmost
   cropped column's differential DC encoding if and only if the immediately preceding block's DC
   coefficient is nonzero (`diffEncode_crop_leftmost_eq_iff`,
   `diffEncode_crop_ne_of_preceding_ne_zero`).
2. **Block granularity trade-off (`main.tex:285-288, 313, 336`)**: grouping `g × g` native `8 × 8`
   JPEG blocks into `(8g) × (8g)` macro-blocks reduces the full-signature block count by a factor of
   `g²` (`coarsenImage_blockCount`), commutes with `g`-aligned cropping (`cropMatrix_coarsenImage`),
   and strictly degrades cropping precision for every `g ≥ 2` (`exists_unaligned_cropRect`).

## Main definitions

* `Papers.arxiv_2512_01845.diffEncode`, `Papers.arxiv_2512_01845.diffDecode`: horizontal
  differential DC encoding and prefix-sum decoding on an `h × w` matrix of integer DC coefficients.
* `Papers.arxiv_2512_01845.macroBlockPixelSide`: pixel side length `8 * g` at granularity `g`.
* `Papers.arxiv_2512_01845.coarsenImage`: partitions an `(g * h) × (g * w)` native JPEG block grid
  into an `h × w` grid of `g × g` macro-blocks.
* `Papers.arxiv_2512_01845.CropRect.scale`,
  `Papers.arxiv_2512_01845.CropRect.IsGranularityAligned`: lifts coarse cropping rectangles to
  `g`-aligned native JPEG cropping rectangles.

## Main results

* `Papers.arxiv_2512_01845.diffDecode_diffEncode`: differential DC encoding is losslessly
  invertible.
* `Papers.arxiv_2512_01845.diffEncode_crop_leftmost_eq_iff`,
  `Papers.arxiv_2512_01845.diffEncode_crop_ne_of_preceding_ne_zero`: differential encoding fails
  to commute with cropping whenever a nonzero DC value lies immediately left of the crop boundary.
* `Papers.arxiv_2512_01845.coarsenImage_blockCount`,
  `Papers.arxiv_2512_01845.coarsenImage_blockCount_strict_lt`,
  `Papers.arxiv_2512_01845.cropMatrix_coarsenImage`,
  `Papers.arxiv_2512_01845.exists_unaligned_cropRect`: quadratic full-signature size reduction,
  exact crop commutation, and strict alignment precision loss for `g ≥ 2`.
-/

public section

namespace Papers.arxiv_2512_01845

/-! ### Horizontal differential DC encoding (`main.tex:273-282`) -/

/-- JPEG horizontal differential encoding of block DC coefficients (`main.tex:274`): column `0`
stores its absolute DC value, while each subsequent column `j > 0` stores `dc i j - dc i (j - 1)`.
-/
def diffEncode {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ) : Matrix (Fin h) (Fin w) ℤ :=
  Matrix.of fun i j =>
    if hj : j.1 = 0 then dc i j else dc i j - dc i ⟨j.1 - 1, by omega⟩

/-- Entry evaluation of `diffEncode` at column `0`. -/
theorem diffEncode_zero {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ) (i : Fin h) (hw : 0 < w) :
    diffEncode dc i ⟨0, hw⟩ = dc i ⟨0, hw⟩ := by
  simp [diffEncode]

/-- Entry evaluation of `diffEncode` at a positive column index `j.1 > 0`. -/
theorem diffEncode_of_pos {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ) (i : Fin h) (j : Fin w)
    (hj : 0 < j.1) :
    diffEncode dc i j = dc i j - dc i ⟨j.1 - 1, by omega⟩ := by
  have hne : j.1 ≠ 0 := by omega
  simp [diffEncode, hne]

/-- Prefix-sum decoder inverting JPEG horizontal differential DC encoding. -/
def diffDecode {h w : ℕ} (enc : Matrix (Fin h) (Fin w) ℤ) : Matrix (Fin h) (Fin w) ℤ :=
  Matrix.of fun i j => ∑ k : Fin w, if k.1 ≤ j.1 then enc i k else 0

private theorem sum_diffEncode_prefix {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ) (i : Fin h) :
    ∀ (m : ℕ) (hm : m < w),
      (∑ k : Fin w, if k.1 ≤ m then diffEncode dc i k else 0) = dc i ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [diffEncode_zero]
    · intro k _ hk
      have hpos : ¬ k.1 ≤ 0 := by
        intro hle
        exact hk (Fin.ext (Nat.le_zero.mp hle))
      simp [hpos]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ m ih =>
    intro hm
    have hm' : m < w := by omega
    have hsplit :
        (∑ k : Fin w, if k.1 ≤ m + 1 then diffEncode dc i k else 0) =
        (∑ k : Fin w, if k.1 ≤ m then diffEncode dc i k else 0) +
          diffEncode dc i ⟨m + 1, hm⟩ := by
      have hterm : ∀ k : Fin w,
          (if k.1 ≤ m + 1 then diffEncode dc i k else 0) =
            (if k.1 ≤ m then diffEncode dc i k else 0) +
              (if k = ⟨m + 1, hm⟩ then diffEncode dc i k else 0) := by
        intro k
        by_cases hk : k = ⟨m + 1, hm⟩
        · subst hk; simp
        · have hne : k.1 ≠ m + 1 := fun h => hk (Fin.ext h)
          by_cases hle : k.1 ≤ m
          · have hle' : k.1 ≤ m + 1 := by omega
            simp [hk, hle, hle']
          · have hle' : ¬ k.1 ≤ m + 1 := by omega
            simp [hk, hle, hle']
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ih hm', diffEncode_of_pos dc i ⟨m + 1, hm⟩ (Nat.succ_pos m)]
    simp

/-- Horizontal differential DC encoding is losslessly inverted by prefix-sum decoding. -/
theorem diffDecode_diffEncode {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ) :
    diffDecode (diffEncode dc) = dc := by
  ext i j
  exact sum_diffEncode_prefix dc i j.1 j.2

/-- **Differential DC encoding vs. cropping (`main.tex:273-282`)**: for any cropping rectangle `r`
not starting at the leftmost image column (`1 < r.j₁`), the differentially encoded cropped image
agrees with the cropped differentially encoded image at cropped row `a`, leftmost column `0`, if
and only if the block immediately to the left of the crop boundary has DC value `0`. -/
theorem diffEncode_crop_leftmost_eq_iff {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ)
    (r : CropRect h w) (hj₁ : 1 < r.j₁) (a : Fin r.croppedHeight) :
    diffEncode (cropMatrix dc r) a ⟨0, r.croppedWidth_pos⟩ =
        cropMatrix (diffEncode dc) r a ⟨0, r.croppedWidth_pos⟩ ↔
      dc (r.rowIdx a) ⟨r.j₁ - 2, by have := r.hj₁₂; have := r.hj₂; omega⟩ = 0 := by
  have hcolPos : 0 < (r.colIdx ⟨0, r.croppedWidth_pos⟩).1 := by
    have := r.colIdx_oneBased ⟨0, r.croppedWidth_pos⟩
    omega
  rw [diffEncode_zero, cropMatrix_apply, cropMatrix_apply,
    diffEncode_of_pos dc (r.rowIdx a) (r.colIdx ⟨0, r.croppedWidth_pos⟩) hcolPos]
  have hprev :
      (⟨(r.colIdx ⟨0, r.croppedWidth_pos⟩).1 - 1, by omega⟩ : Fin w) =
        ⟨r.j₁ - 2, by have := r.hj₁₂; have := r.hj₂; omega⟩ := by
    apply Fin.ext
    have h0 := r.colIdx_oneBased ⟨0, r.croppedWidth_pos⟩
    dsimp only at h0 ⊢
    omega
  rw [hprev]
  constructor
  · intro heq; omega
  · intro hzero; rw [hzero, sub_zero]

/-- Whenever any row inside a crop starting at `j₁ > 1` has a nonzero DC coefficient immediately
to the left of the cropping boundary, differential DC encoding does not commute with cropping
(`main.tex:273-282`), invalidating compressed-block signatures under cropping. -/
theorem diffEncode_crop_ne_of_preceding_ne_zero {h w : ℕ} (dc : Matrix (Fin h) (Fin w) ℤ)
    (r : CropRect h w) (hj₁ : 1 < r.j₁) (a : Fin r.croppedHeight)
    (hne : dc (r.rowIdx a) ⟨r.j₁ - 2, by have := r.hj₁₂; have := r.hj₂; omega⟩ ≠ 0) :
    diffEncode (cropMatrix dc r) ≠ cropMatrix (diffEncode dc) r := by
  intro heq
  have h0 := congrFun (congrFun heq a) ⟨0, r.croppedWidth_pos⟩
  exact hne ((diffEncode_crop_leftmost_eq_iff dc r hj₁ a).mp h0)

/-! ### Block granularity coarsening (`main.tex:285-288, 313, 336`) -/

/-- Side length in pixels of a macro-block at integer block granularity `g` relative to native
`8 × 8` JPEG blocks (`main.tex:286-287`): `g = 1 ↦ 8`, `g = 2 ↦ 16`, `g = 6 ↦ 48`. -/
def macroBlockPixelSide (g : ℕ) : ℕ :=
  8 * g

/-- Pixel side lengths at granularities `1`, `2`, and `6` (`main.tex:287, 313, 336`). -/
theorem macroBlockPixelSide_examples :
    macroBlockPixelSide 1 = 8 ∧ macroBlockPixelSide 2 = 16 ∧ macroBlockPixelSide 6 = 48 := by
  simp [macroBlockPixelSide]

/-- Partition a native `(g * h) × (g * w)` JPEG block matrix into an `h × w` matrix of `g × g`
macro-blocks (`main.tex:285-288`). -/
def coarsenImage {Block : Type*} {g h w : ℕ}
    (img : Matrix (Fin (g * h)) (Fin (g * w)) Block) :
    Matrix (Fin h) (Fin w) (Matrix (Fin g) (Fin g) Block) :=
  Matrix.of fun i j =>
    Matrix.of fun u v =>
      img ⟨g * i.1 + u.1, by
          have : i.1 + 1 ≤ h := i.2
          nlinarith [u.2]⟩
        ⟨g * j.1 + v.1, by
          have : j.1 + 1 ≤ w := j.2
          nlinarith [v.2]⟩

/-- Entry evaluation of `coarsenImage`. -/
theorem coarsenImage_apply {Block : Type*} {g h w : ℕ}
    (img : Matrix (Fin (g * h)) (Fin (g * w)) Block)
    (i : Fin h) (j : Fin w) (u v : Fin g) :
    coarsenImage img i j u v =
      img ⟨g * i.1 + u.1, by have := i.2; nlinarith [u.2]⟩
        ⟨g * j.1 + v.1, by have := j.2; nlinarith [v.2]⟩ := by
  rfl

/-- **Quadratic full-signature block-count reduction** (`main.tex:288`): coarsening an
`(g * h) × (g * w)` native JPEG grid at granularity `g` reduces the number of signed blocks by an
exact factor of `g²`. -/
theorem coarsenImage_blockCount (g h w : ℕ) :
    (g * h) * (g * w) = g ^ 2 * (h * w) := by
  ring

/-- For any nontrivial granularity `g ≥ 2` and non-empty coarse grid (`1 ≤ h`, `1 ≤ w`), coarsening
strictly decreases the number of block signatures in the full signature (`main.tex:288`). -/
theorem coarsenImage_blockCount_strict_lt {g h w : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) (hw : 1 ≤ w) :
    h * w < (g * h) * (g * w) := by
  rw [coarsenImage_blockCount]
  have hpos : 0 < h * w := Nat.mul_pos hh hw
  have hg2 : 1 < g ^ 2 := by nlinarith
  exact lt_mul_of_one_lt_left hpos hg2

/-- Lift a coarse cropping rectangle `r : CropRect h w` to the corresponding `g`-aligned cropping
rectangle on the native `(g * h) × (g * w)` JPEG block grid (`main.tex:288`). -/
def CropRect.scale {h w : ℕ} (r : CropRect h w) (g : ℕ) (hg : 1 ≤ g) :
    CropRect (g * h) (g * w) where
  i₁ := g * (r.i₁ - 1) + 1
  i₂ := g * r.i₂
  j₁ := g * (r.j₁ - 1) + 1
  j₂ := g * r.j₂
  hi₁ := by omega
  hi₁₂ := by
    have : r.i₁ - 1 + 1 ≤ r.i₂ := by have := r.hi₁; have := r.hi₁₂; omega
    nlinarith
  hi₂ := Nat.mul_le_mul_left g r.hi₂
  hj₁ := by omega
  hj₁₂ := by
    have : r.j₁ - 1 + 1 ≤ r.j₂ := by have := r.hj₁; have := r.hj₁₂; omega
    nlinarith
  hj₂ := Nat.mul_le_mul_left g r.hj₂

/-- Scaled cropped height equals `g * r.croppedHeight`. -/
theorem CropRect.scale_croppedHeight {h w : ℕ} (r : CropRect h w) (g : ℕ) (hg : 1 ≤ g) :
    (r.scale g hg).croppedHeight = g * r.croppedHeight := by
  have hi₁ := r.hi₁
  have h1 := r.croppedHeight_add_i₁
  have h2 := (r.scale g hg).croppedHeight_add_i₁
  have hscale₁ : (r.scale g hg).i₁ = g * (r.i₁ - 1) + 1 := rfl
  have hscale₂ : (r.scale g hg).i₂ = g * r.i₂ := rfl
  rw [hscale₁, hscale₂] at h2
  have hmul : g * r.croppedHeight + g * (r.i₁ - 1) = g * r.i₂ := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- Scaled cropped width equals `g * r.croppedWidth`. -/
theorem CropRect.scale_croppedWidth {h w : ℕ} (r : CropRect h w) (g : ℕ) (hg : 1 ≤ g) :
    (r.scale g hg).croppedWidth = g * r.croppedWidth := by
  have hj₁ := r.hj₁
  have h1 := r.croppedWidth_add_j₁
  have h2 := (r.scale g hg).croppedWidth_add_j₁
  have hscale₁ : (r.scale g hg).j₁ = g * (r.j₁ - 1) + 1 := rfl
  have hscale₂ : (r.scale g hg).j₂ = g * r.j₂ := rfl
  rw [hscale₁, hscale₂] at h2
  have hmul : g * r.croppedWidth + g * (r.j₁ - 1) = g * r.j₂ := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- Cropping commutes with granularity coarsening: cropping the coarsened macro-block grid by `r`
yields the exact same macro-blocks as cropping the native JPEG grid by `r.scale g hg` and then
coarsening (`main.tex:285-288`). -/
theorem cropMatrix_coarsenImage {Block : Type*} {g h w : ℕ} (hg : 1 ≤ g)
    (img : Matrix (Fin (g * h)) (Fin (g * w)) Block) (r : CropRect h w)
    (a : Fin r.croppedHeight) (b : Fin r.croppedWidth) (u v : Fin g) :
    cropMatrix (coarsenImage img) r a b u v =
      cropMatrix img (r.scale g hg)
        ⟨g * a.1 + u.1, by
          rw [r.scale_croppedHeight g hg]; have := a.2; nlinarith [u.2]⟩
        ⟨g * b.1 + v.1, by
          rw [r.scale_croppedWidth g hg]; have := b.2; nlinarith [v.2]⟩ := by
  rw [cropMatrix_apply, coarsenImage_apply, cropMatrix_apply]
  congr 1
  · apply Fin.ext
    have hr := r.rowIdx_oneBased a
    have hs := (r.scale g hg).rowIdx_oneBased ⟨g * a.1 + u.1, by
      rw [r.scale_croppedHeight g hg]; have := a.2; nlinarith [u.2]⟩
    have hsi₁ : (r.scale g hg).i₁ = g * (r.i₁ - 1) + 1 := rfl
    have hmul : g * (r.rowIdx a).1 = g * (r.i₁ - 1) + g * a.1 := by
      have hi₁ := r.hi₁
      rw [← Nat.mul_add]
      exact congrArg (g * ·) (by omega)
    dsimp only at hs ⊢
    omega
  · apply Fin.ext
    have hc := r.colIdx_oneBased b
    have hs := (r.scale g hg).colIdx_oneBased ⟨g * b.1 + v.1, by
      rw [r.scale_croppedWidth g hg]; have := b.2; nlinarith [v.2]⟩
    have hsj₁ : (r.scale g hg).j₁ = g * (r.j₁ - 1) + 1 := rfl
    have hmul : g * (r.colIdx b).1 = g * (r.j₁ - 1) + g * b.1 := by
      have hj₁ := r.hj₁
      rw [← Nat.mul_add]
      exact congrArg (g * ·) (by omega)
    dsimp only at hs ⊢
    omega

/-- A native-grid cropping rectangle `r` is `g`-aligned when its boundaries fall on multiples of
the macro-block granularity `g` (`main.tex:288`). -/
def CropRect.IsGranularityAligned {h w : ℕ} (g : ℕ) (r : CropRect h w) : Prop :=
  g ∣ (r.i₁ - 1) ∧ g ∣ r.i₂ ∧ g ∣ (r.j₁ - 1) ∧ g ∣ r.j₂

/-- Every scaled coarse rectangle `r.scale g hg` is `g`-aligned. -/
theorem CropRect.scale_isGranularityAligned {h w : ℕ} (r : CropRect h w) (g : ℕ) (hg : 1 ≤ g) :
    (r.scale g hg).IsGranularityAligned g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [CropRect.scale]
  · simp [CropRect.scale]
  · simp [CropRect.scale]
  · simp [CropRect.scale]

/-- **Strict loss of cropping precision for coarse granularity `g ≥ 2`** (`main.tex:288, 314`):
on any non-empty `(g * h) × (g * w)` native JPEG grid with `g ≥ 2`, there exists a valid native
cropping rectangle (a single `8 × 8` top-left block) that is not `g`-aligned and therefore cannot
be expressed at block granularity `g`. -/
theorem exists_unaligned_cropRect {g h w : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h) (hw : 1 ≤ w) :
    ∃ r : CropRect (g * h) (g * w), ¬ r.IsGranularityAligned g := by
  refine ⟨{
    i₁ := 1
    i₂ := 1
    j₁ := 1
    j₂ := 1
    hi₁ := le_rfl
    hi₁₂ := le_rfl
    hi₂ := by nlinarith
    hj₁ := le_rfl
    hj₁₂ := le_rfl
    hj₂ := by nlinarith
  }, ?_⟩
  rintro ⟨_, hdvd, _, _⟩
  have hle : g ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  omega

end Papers.arxiv_2512_01845
