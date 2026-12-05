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

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Croppable BLS Signatures Against Deepfake Images: Core Definitions

Core definitions for Perazzo et al., *"JPEGs Just Got Snipped: Croppable Signatures Against
Deepfake Images"* (`arXiv:2512.01845`, Section 3 `sec:proposed_method`, `main.tex:137-245`,
Equations (1)–(5)).

## Main definitions

* `Papers.arxiv_2512_01845.ImageGrid`: block-structured image represented as an `h × w` matrix
  `[x_{ij}]` (`main.tex:175-184`, Eq. (1)).
* `Papers.arxiv_2512_01845.CropRect`: 1-based block-aligned cropping rectangle
  `[i₁, i₂] × [j₁, j₂] ⊆ [1, h] × [1, w]` (`main.tex:219-221`), with `cropMatrix` and nested
  rectangle composition `CropRect.compose`.
* `Papers.arxiv_2512_01845.encodeBlockMsg` and `Papers.arxiv_2512_01845.encodeHeaderMsg`:
  canonical framed (prefix-free, injective) bit-string encodings of `i | j | x_{ij}` and
  `w | h | pk` (`main.tex:203, 213`).
* `Papers.arxiv_2512_01845.FullSignature` and `Papers.arxiv_2512_01845.CroppedSignature`:
  full signature `(pk, S', {S_{ij}})` (`main.tex:208-214`, Eqs. (2)–(3)) and aggregated
  constant-size cropped signature `(pk, S', S'')` (`main.tex:224-229`, Eqs. (4)–(5)).
* `Papers.arxiv_2512_01845.signWithOracle`, `Papers.arxiv_2512_01845.cropFullSignature`,
  `Papers.arxiv_2512_01845.verifyWithOracle`, `Papers.arxiv_2512_01845.verifyWithOracleMul`:
  fixed-oracle `Sign`, `Crop`, and `Verify` algorithms (in both additive and multiplicative target
  group notation).
* `Papers.arxiv_2512_01845.romSignBlocks`, `Papers.arxiv_2512_01845.romSign`,
  `Papers.arxiv_2512_01845.romVerify`: random-oracle model `OracleComp` formulations sharing
  `Cslib.Crypto.Protocols.ROMSignature.oracle`.
* `Papers.arxiv_2512_01845.johnsonCrop` and `Papers.arxiv_2512_01845.JohnsonCroppedSignature`:
  non-aggregating baseline of Johnson et al. (Section 4 of [2002], `main.tex:120, 296-299`).
* `Papers.arxiv_2512_01845.CroppedForgeryCandidate`, `Papers.arxiv_2512_01845.IsValidCropOf`,
  `Papers.arxiv_2512_01845.IsFreshCroppedForgery`: candidate cropped forgery and freshness
  predicates for adaptive croppable EUF-CMA security.
-/

public section

namespace Papers.arxiv_2512_01845

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM

/-! ### Block-structured images and 1-based cropping rectangles -/

/-- A block-structured image represented as an `height × width` matrix of independent block data
`[x_{ij}]_{1 ≤ i ≤ h, 1 ≤ j ≤ w}` (`main.tex:175-184`, Eq. (1)). -/
@[ext]
structure ImageGrid (Block : Type*) where
  /-- Number of block rows `h`. -/
  height : ℕ
  /-- Number of block columns `w`. -/
  width : ℕ
  /-- Matrix of block data indexed by `(i, j) : Fin height × Fin width`, corresponding to 1-based
  coordinates `(i.1 + 1, j.1 + 1)`. -/
  blocks : Matrix (Fin height) (Fin width) Block
  deriving DecidableEq

/-- A 1-based block-aligned non-empty cropping rectangle `[i₁, i₂] × [j₁, j₂]` inside an `h × w`
block image (`main.tex:219-221`). -/
@[ext]
structure CropRect (h w : ℕ) where
  /-- Top row index `i₁ ∈ [1, h]`. -/
  i₁ : ℕ
  /-- Bottom row index `i₂ ∈ [i₁, h]`. -/
  i₂ : ℕ
  /-- Left column index `j₁ ∈ [1, w]`. -/
  j₁ : ℕ
  /-- Right column index `j₂ ∈ [j₁, w]`. -/
  j₂ : ℕ
  /-- Lower bound `1 ≤ i₁`. -/
  hi₁ : 1 ≤ i₁
  /-- Non-emptiness in height: `i₁ ≤ i₂`. -/
  hi₁₂ : i₁ ≤ i₂
  /-- Upper bound `i₂ ≤ h`. -/
  hi₂ : i₂ ≤ h
  /-- Lower bound `1 ≤ j₁`. -/
  hj₁ : 1 ≤ j₁
  /-- Non-emptiness in width: `j₁ ≤ j₂`. -/
  hj₁₂ : j₁ ≤ j₂
  /-- Upper bound `j₂ ≤ w`. -/
  hj₂ : j₂ ≤ w
  deriving DecidableEq

namespace CropRect

variable {h w : ℕ}

/-- Number of block rows in the cropped image (`i₂ - i₁ + 1`). -/
@[expose] def croppedHeight (r : CropRect h w) : ℕ :=
  r.i₂ - r.i₁ + 1

/-- Number of block columns in the cropped image (`j₂ - j₁ + 1`). -/
@[expose] def croppedWidth (r : CropRect h w) : ℕ :=
  r.j₂ - r.j₁ + 1

/-- Total number of blocks in the cropped rectangle. -/
@[expose] def blockCount (r : CropRect h w) : ℕ :=
  r.croppedHeight * r.croppedWidth

/-- Every cropping rectangle has positive cropped height. -/
theorem croppedHeight_pos (r : CropRect h w) : 0 < r.croppedHeight :=
  Nat.succ_pos _

/-- Every cropping rectangle has positive cropped width. -/
theorem croppedWidth_pos (r : CropRect h w) : 0 < r.croppedWidth :=
  Nat.succ_pos _

/-- Every cropping rectangle contains at least one block. -/
theorem blockCount_pos (r : CropRect h w) : 0 < r.blockCount :=
  Nat.mul_pos r.croppedHeight_pos r.croppedWidth_pos

/-- Relation between `r.croppedHeight` and the 1-based row endpoints `r.i₁, r.i₂`. -/
theorem croppedHeight_add_i₁ (r : CropRect h w) : r.croppedHeight + r.i₁ = r.i₂ + 1 := by
  have := r.hi₁₂
  simp only [croppedHeight]; omega

/-- Relation between `r.croppedWidth` and the 1-based column endpoints `r.j₁, r.j₂`. -/
theorem croppedWidth_add_j₁ (r : CropRect h w) : r.croppedWidth + r.j₁ = r.j₂ + 1 := by
  have := r.hj₁₂
  simp only [croppedWidth]; omega

/-- Cardinality of the cropped coordinate grid equals `r.blockCount`. -/
theorem card_prod_eq_blockCount (r : CropRect h w) :
    Fintype.card (Fin r.croppedHeight × Fin r.croppedWidth) = r.blockCount := by
  simp [blockCount]

/-- Cropped height does not exceed the full image height. -/
theorem croppedHeight_le (r : CropRect h w) : r.croppedHeight ≤ h := by
  have := r.hi₁; have := r.hi₁₂; have := r.hi₂
  simp only [croppedHeight]; omega

/-- Cropped width does not exceed the full image width. -/
theorem croppedWidth_le (r : CropRect h w) : r.croppedWidth ≤ w := by
  have := r.hj₁; have := r.hj₁₂; have := r.hj₂
  simp only [croppedWidth]; omega

/-- Embed a cropped 0-based row index `a : Fin r.croppedHeight` into the full image row index
`Fin h`. -/
@[expose] def rowIdx (r : CropRect h w) (a : Fin r.croppedHeight) : Fin h :=
  ⟨r.i₁ - 1 + a.1, by
    have := r.hi₁; have := r.hi₁₂; have := r.hi₂; have := a.2
    simp only [croppedHeight] at this; omega⟩

/-- Embed a cropped 0-based column index `b : Fin r.croppedWidth` into the full image column index
`Fin w`. -/
@[expose] def colIdx (r : CropRect h w) (b : Fin r.croppedWidth) : Fin w :=
  ⟨r.j₁ - 1 + b.1, by
    have := r.hj₁; have := r.hj₁₂; have := r.hj₂; have := b.2
    simp only [croppedWidth] at this; omega⟩

/-- 1-based original row coordinate of cropped row `a`. -/
theorem rowIdx_oneBased (r : CropRect h w) (a : Fin r.croppedHeight) :
    (r.rowIdx a).1 + 1 = r.i₁ + a.1 := by
  have := r.hi₁
  simp only [rowIdx]; omega

/-- 1-based original column coordinate of cropped column `b`. -/
theorem colIdx_oneBased (r : CropRect h w) (b : Fin r.croppedWidth) :
    (r.colIdx b).1 + 1 = r.j₁ + b.1 := by
  have := r.hj₁
  simp only [colIdx]; omega

/-- `r.rowIdx` is injective. -/
theorem rowIdx_injective (r : CropRect h w) : Function.Injective r.rowIdx := by
  intro a₁ a₂ heq
  apply Fin.ext
  have := congrArg Fin.val heq
  simp only [rowIdx] at this
  omega

/-- `r.colIdx` is injective. -/
theorem colIdx_injective (r : CropRect h w) : Function.Injective r.colIdx := by
  intro b₁ b₂ heq
  apply Fin.ext
  have := congrArg Fin.val heq
  simp only [colIdx] at this
  omega

/-- The finite set of 1-based coordinates `[i₁, i₂] × [j₁, j₂]` covered by `r`. -/
def coords (r : CropRect h w) : Finset (ℕ × ℕ) :=
  Finset.Icc r.i₁ r.i₂ ×ˢ Finset.Icc r.j₁ r.j₂

/-- A pair `(i, j)` lies in `r.coords` iff `i ∈ [i₁, i₂]` and `j ∈ [j₁, j₂]` (`main.tex:220`). -/
theorem mem_coords_iff (r : CropRect h w) (p : ℕ × ℕ) :
    p ∈ r.coords ↔ (r.i₁ ≤ p.1 ∧ p.1 ≤ r.i₂) ∧ (r.j₁ ≤ p.2 ∧ p.2 ≤ r.j₂) := by
  simp [coords]

/-- Exact cardinality of `r.coords` equals `r.blockCount`. -/
theorem card_coords (r : CropRect h w) : r.coords.card = r.blockCount := by
  have hi := r.hi₁₂
  have hj := r.hj₁₂
  simp only [coords, Finset.card_product, Nat.card_Icc, blockCount, croppedHeight, croppedWidth]
  congr 1 <;> omega

/-- The full-image trivial cropping rectangle `[1, h] × [1, w]` for a non-empty `h × w` image. -/
def full (hh : 1 ≤ h) (hw : 1 ≤ w) : CropRect h w where
  i₁ := 1
  i₂ := h
  j₁ := 1
  j₂ := w
  hi₁ := le_rfl
  hi₁₂ := hh
  hi₂ := le_rfl
  hj₁ := le_rfl
  hj₁₂ := hw
  hj₂ := le_rfl

/-- Composing a cropping rectangle `r₁` of an `h × w` image with a sub-cropping rectangle `r₂`
of the cropped image (`main.tex:160`, sequential cropping). -/
def compose (r₁ : CropRect h w) (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth) :
    CropRect h w where
  i₁ := r₁.i₁ + r₂.i₁ - 1
  i₂ := r₁.i₁ + r₂.i₂ - 1
  j₁ := r₁.j₁ + r₂.j₁ - 1
  j₂ := r₁.j₁ + r₂.j₂ - 1
  hi₁ := by have := r₁.hi₁; have := r₂.hi₁; omega
  hi₁₂ := by have := r₂.hi₁₂; omega
  hi₂ := by
    have := r₁.hi₁; have := r₁.hi₁₂; have := r₁.hi₂; have := r₂.hi₂
    simp only [croppedHeight] at this; omega
  hj₁ := by have := r₁.hj₁; have := r₂.hj₁; omega
  hj₁₂ := by have := r₂.hj₁₂; omega
  hj₂ := by
    have := r₁.hj₁; have := r₁.hj₁₂; have := r₁.hj₂; have := r₂.hj₂
    simp only [croppedWidth] at this; omega

/-- Composed cropped height equals the inner rectangle's cropped height. -/
@[simp] theorem compose_croppedHeight (r₁ : CropRect h w)
    (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth) :
    (r₁.compose r₂).croppedHeight = r₂.croppedHeight := by
  have := r₁.hi₁; have := r₂.hi₁; have := r₂.hi₁₂
  simp only [compose, croppedHeight]; omega

/-- Composed cropped width equals the inner rectangle's cropped width. -/
@[simp] theorem compose_croppedWidth (r₁ : CropRect h w)
    (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth) :
    (r₁.compose r₂).croppedWidth = r₂.croppedWidth := by
  have := r₁.hj₁; have := r₂.hj₁; have := r₂.hj₁₂
  simp only [compose, croppedWidth]; omega

/-- Row index embedding commutes with `CropRect.compose`. -/
theorem rowIdx_compose (r₁ : CropRect h w)
    (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth)
    (a : Fin (r₁.compose r₂).croppedHeight) :
    (r₁.compose r₂).rowIdx a = r₁.rowIdx (r₂.rowIdx (a.cast (r₁.compose_croppedHeight r₂))) := by
  apply Fin.ext
  have := r₁.hi₁; have := r₂.hi₁
  dsimp only [compose, rowIdx, Fin.cast]
  omega

/-- Column index embedding commutes with `CropRect.compose`. -/
theorem colIdx_compose (r₁ : CropRect h w)
    (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth)
    (b : Fin (r₁.compose r₂).croppedWidth) :
    (r₁.compose r₂).colIdx b = r₁.colIdx (r₂.colIdx (b.cast (r₁.compose_croppedWidth r₂))) := by
  apply Fin.ext
  have := r₁.hj₁; have := r₂.hj₁
  dsimp only [compose, colIdx, Fin.cast]
  omega

end CropRect

/-- Crop an `h × w` block matrix to the submatrix selected by cropping rectangle `r`
(`main.tex:186`). -/
def cropMatrix {Block : Type*} {h w : ℕ} (img : Matrix (Fin h) (Fin w) Block)
    (r : CropRect h w) : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) Block :=
  Matrix.of fun a b => img (r.rowIdx a) (r.colIdx b)

/-- Entry evaluation of `cropMatrix`. -/
@[simp] theorem cropMatrix_apply {Block : Type*} {h w : ℕ}
    (img : Matrix (Fin h) (Fin w) Block) (r : CropRect h w)
    (a : Fin r.croppedHeight) (b : Fin r.croppedWidth) :
    cropMatrix img r a b = img (r.rowIdx a) (r.colIdx b) := by
  rfl

/-- Cropping twice with `r₁` and `r₂` yields the same block entries as cropping once with
`r₁.compose r₂` (`main.tex:160`). -/
theorem cropMatrix_compose {Block : Type*} {h w : ℕ}
    (img : Matrix (Fin h) (Fin w) Block) (r₁ : CropRect h w)
    (r₂ : CropRect r₁.croppedHeight r₁.croppedWidth)
    (a : Fin (r₁.compose r₂).croppedHeight) (b : Fin (r₁.compose r₂).croppedWidth) :
    cropMatrix img (r₁.compose r₂) a b =
      cropMatrix (cropMatrix img r₁) r₂ (a.cast (r₁.compose_croppedHeight r₂))
        (b.cast (r₁.compose_croppedWidth r₂)) := by
  simp only [cropMatrix_apply, CropRect.rowIdx_compose, CropRect.colIdx_compose]

/-! ### Unambiguous framed message encodings (`i | j | x_{ij}` and `w | h | pk`) -/

/-- Unambiguous (framed, injective) encoding of the per-block BLS message `i | j | x_{ij}`
(`main.tex:203`). -/
def encodeBlockMsg (i j : ℕ) (x : List Bool) : List Bool :=
  encPair encNat (encPair encNat encBits) (i, (j, x))

/-- Unambiguous (framed, injective) encoding of the ephemeral-key authentication header
`w | h | pk` (`main.tex:213`). -/
def encodeHeaderMsg (w h : ℕ) (pkBits : List Bool) : List Bool :=
  encPair encNat (encPair encNat encBits) (w, (h, pkBits))

/-- `encodeBlockMsg` is jointly injective in `(i, j, x)`. -/
theorem encodeBlockMsg_injective {i₁ j₁ i₂ j₂ : ℕ} {x₁ x₂ : List Bool}
    (heq : encodeBlockMsg i₁ j₁ x₁ = encodeBlockMsg i₂ j₂ x₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ x₁ = x₂ := by
  have h := (encPair encNat (encPair encNat encBits)).injective heq
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

/-- `encodeHeaderMsg` is jointly injective in `(w, h, pkBits)`. -/
theorem encodeHeaderMsg_injective {w₁ h₁ w₂ h₂ : ℕ} {pk₁ pk₂ : List Bool}
    (heq : encodeHeaderMsg w₁ h₁ pk₁ = encodeHeaderMsg w₂ h₂ pk₂) :
    w₁ = w₂ ∧ h₁ = h₂ ∧ pk₁ = pk₂ := by
  have h := (encPair encNat (encPair encNat encBits)).injective heq
  exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h⟩

/-- Ordered list of all 1-based block messages `encodeBlockMsg (i + 1) (j + 1) (img i j)` in an
`h × w` image. -/
def imageBlockMessages {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) : List (List Bool) :=
  (List.finRange h).flatMap fun i =>
    (List.finRange w).map fun j => encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j)

/-- Ordered list of all 1-based block messages inside a cropped rectangle `r`. -/
def croppedBlockMessages {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) : List (List Bool) :=
  (List.finRange r.croppedHeight).flatMap fun a =>
    (List.finRange r.croppedWidth).map fun b =>
      encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b)

/-- Membership characterization for `imageBlockMessages`. -/
theorem mem_imageBlockMessages_iff {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool))
    (m : List Bool) :
    m ∈ imageBlockMessages img ↔
      ∃ (i : Fin h) (j : Fin w), encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j) = m := by
  simp [imageBlockMessages]

/-- Membership characterization for `croppedBlockMessages`. -/
theorem mem_croppedBlockMessages_iff {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) (m : List Bool) :
    m ∈ croppedBlockMessages r cropped ↔
      ∃ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
        encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b) = m := by
  simp [croppedBlockMessages]

/-- Length of `imageBlockMessages` equals `h * w`. -/
theorem length_imageBlockMessages {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) :
    (imageBlockMessages img).length = h * w := by
  simp [imageBlockMessages, List.length_flatMap]

/-- Length of `croppedBlockMessages` equals `r.blockCount`. -/
theorem length_croppedBlockMessages {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    (croppedBlockMessages r cropped).length = r.blockCount := by
  simp [croppedBlockMessages, CropRect.blockCount, List.length_flatMap]

/-- All `h * w` block messages in `imageBlockMessages img` are pairwise distinct
(`main.tex:205-206`). -/
theorem imageBlockMessages_nodup {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) :
    (imageBlockMessages img).Nodup := by
  unfold imageBlockMessages
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine (List.nodup_finRange w).map fun j₁ j₂ heq => ?_
    obtain ⟨_, hj, _⟩ := encodeBlockMsg_injective heq
    exact Fin.ext (by omega)
  · refine (List.nodup_finRange h).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    intro m hm₁ hm₂
    rw [List.mem_map] at hm₁ hm₂
    obtain ⟨j₁, _, rfl⟩ := hm₁
    obtain ⟨j₂, _, heq⟩ := hm₂
    obtain ⟨hi, _, _⟩ := encodeBlockMsg_injective heq
    exact hne (Fin.ext (by omega))

/-- All block messages in `croppedBlockMessages r cropped` are pairwise distinct. -/
theorem croppedBlockMessages_nodup {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    (croppedBlockMessages r cropped).Nodup := by
  unfold croppedBlockMessages
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
  · refine (List.nodup_finRange r.croppedWidth).map fun b₁ b₂ heq => ?_
    obtain ⟨_, hb, _⟩ := encodeBlockMsg_injective heq
    exact Fin.ext (by omega)
  · refine (List.nodup_finRange r.croppedHeight).pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
    intro m hm₁ hm₂
    rw [List.mem_map] at hm₁ hm₂
    obtain ⟨b₁, _, rfl⟩ := hm₁
    obtain ⟨b₂, _, heq⟩ := hm₂
    obtain ⟨ha, _, _⟩ := encodeBlockMsg_injective heq
    exact hne (Fin.ext (by omega))

/-! ### Full and cropped signature structures (Equations (2)–(5)) -/

/-- Full signature produced by `Sign` on an `h × w` image (`main.tex:208-214`, Eqs. (2)–(3)):
contains the ephemeral public key `pk = k • P₂`, the base signature `S' = Sign_K(w | h | pk)`,
and the matrix of per-block BLS signatures `S_{ij} = k • H(i | j | x_{ij})`. -/
@[ext]
structure FullSignature (P : PairingGroupFamily) (d : P.G₀.Desc) (BaseSig : Type*) (h w : ℕ) where
  /-- Ephemeral BLS public key `pk = k • P₂ ∈ G₂`. -/
  ephemeralPk : P.G₁.Carrier d
  /-- Base digital signature `S' = Sign_K(w | h | pk)` authenticating `(w, h, pk)`. -/
  headerSig : BaseSig
  /-- Per-block BLS signatures `S_{ij} = k • H(i | j | x_{ij}) ∈ G₁`. -/
  blockSigs : Matrix (Fin h) (Fin w) (P.G₀.Carrier d)

/-- Compact cropped signature produced by `Crop` (`main.tex:224-229`, Eqs. (4)–(5)):
contains the ephemeral public key `pk`, the base signature `S'`, and the single aggregated
block signature `S'' = ∑_{i₁ ≤ i ≤ i₂, j₁ ≤ j ≤ j₂} S_{ij} ∈ G₁`. -/
@[ext]
structure CroppedSignature (P : PairingGroupFamily) (d : P.G₀.Desc) (BaseSig : Type*) where
  /-- Ephemeral BLS public key `pk ∈ G₂`. -/
  ephemeralPk : P.G₁.Carrier d
  /-- Base digital signature `S'` authenticating `(w, h, pk)`. -/
  headerSig : BaseSig
  /-- Aggregated BLS block signature `S'' ∈ G₁`. -/
  aggBlockSig : P.G₀.Carrier d

/-- Non-aggregating cropped signature of Johnson et al. (Section 4 of [2002], `main.tex:120,
296-299`), retaining one individual block signature per block inside the cropping rectangle. -/
@[ext]
structure JohnsonCroppedSignature (BaseSig : Type*) (h w : ℕ) (r : CropRect h w) where
  /-- Base header signature authenticating the ephemeral key. -/
  headerSig : BaseSig
  /-- Individual non-aggregated signatures for each cropped block. -/
  croppedBlockSigs : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) BaseSig

/-! ### Deterministic / fixed-oracle `Sign`, `Crop`, and `Verify` algorithms -/

section FixedOracle

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Fixed-oracle **Sign** algorithm (`main.tex:196-216`, Eqs. (2)–(3)) given ephemeral private key
`k ∈ (ℤ_r)ˣ`, hash function `H : {0,1}* → G₁`, and header signature `S'` computed on
`encodeHeaderMsg w h (P.G₁.encode d (k • P₂))`. -/
def signWithOracle {BaseSig : Type*} {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d)
    (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig)
    (img : Matrix (Fin h) (Fin w) (List Bool)) :
    FullSignature P d BaseSig h w where
  ephemeralPk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
  headerSig := headerSig
  blockSigs := Matrix.of fun i j =>
    (k : ZMod (P.G₀.order d)) • H (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j))

/-- **Crop** algorithm (`main.tex:217-232`, Eqs. (4)–(5)): aggregates all block signatures inside
the cropping rectangle `r` into a single group element `S'' ∈ G₁`. Requires neither the signer's
private key `K`, nor the ephemeral private key `k`, nor the hash function `H`. -/
def cropFullSignature {BaseSig : Type*} {h w : ℕ}
    (fullSig : FullSignature P d BaseSig h w) (r : CropRect h w) :
    CroppedSignature P d BaseSig where
  ephemeralPk := fullSig.ephemeralPk
  headerSig := fullSig.headerSig
  aggBlockSig :=
    ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
      fullSig.blockSigs (r.rowIdx a) (r.colIdx b)

/-- Non-aggregating **Crop** algorithm of Johnson et al. (`main.tex:296-299`), simply restricting
the block-signature matrix to the cropping rectangle. -/
def johnsonCrop {BaseSig : Type*} {h w : ℕ}
    (headerSig : BaseSig) (blockSigs : Matrix (Fin h) (Fin w) BaseSig) (r : CropRect h w) :
    JohnsonCroppedSignature BaseSig h w r where
  headerSig := headerSig
  croppedBlockSigs := cropMatrix blockSigs r

/-- Pairing-check predicate of **Verify** (`main.tex:237`) in additive target-group notation
matching `Cslib.Crypto.PairingGroupFamily`:
`e(S'', P₂) = ∑_{(a, b)} e(H(i₁ + a | j₁ + b | x_{a, b}), pk)`. -/
def verifyPairingWithOracle {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d)
    (aggBlockSig : P.G₀.Carrier d) : Bool :=
  decide (P.pair d aggBlockSig (P.G₁.generator d) =
    ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
      P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b))) ephemeralPk)

/-- Fixed-oracle **Verify** algorithm (`main.tex:233-238`): checks first that `S'` authenticates
`w | h | pk` under `PK`, and second that the aggregated pairing equation holds for all cropped
blocks. -/
def verifyWithOracle {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d)
    (PK : BasePK)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig) : Bool :=
  baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk)) sig.headerSig &&
    verifyPairingWithOracle P d H r cropped sig.ephemeralPk sig.aggBlockSig

/-- Multiplicative target-group pairing equation (`main.tex:237`):
`e(S'', P₂) = ∏_{i₁ ≤ i ≤ i₂, j₁ ≤ j ≤ j₂} e(H(i | j | x_{ij}), pk)` inside
`Multiplicative (P.GT.Carrier d)`. -/
def verifyPairingWithOracleMul {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d)
    (aggBlockSig : P.G₀.Carrier d) : Bool :=
  decide (Multiplicative.ofAdd (P.pair d aggBlockSig (P.G₁.generator d)) =
    ∏ a : Fin r.croppedHeight, ∏ b : Fin r.croppedWidth,
      Multiplicative.ofAdd
        (P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b))) ephemeralPk))

/-- Fixed-oracle **Verify** using the multiplicative target group `Multiplicative (P.GT.Carrier d)`
(`main.tex:169, 237`). -/
def verifyWithOracleMul {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d)
    (PK : BasePK)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig) : Bool :=
  baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk)) sig.headerSig &&
    verifyPairingWithOracleMul P d H r cropped sig.ephemeralPk sig.aggBlockSig

/-- Ephemeral public key projection of `signWithOracle`. -/
@[simp] theorem signWithOracle_ephemeralPk {BaseSig : Type*} {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool)) :
    (signWithOracle P d H k headerSig img).ephemeralPk =
      (k : ZMod (P.G₀.order d)) • P.G₁.generator d := by rfl

/-- Header signature projection of `signWithOracle`. -/
@[simp] theorem signWithOracle_headerSig {BaseSig : Type*} {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool)) :
    (signWithOracle P d H k headerSig img).headerSig = headerSig := by rfl

/-- Block signature entry of `signWithOracle`. -/
@[simp] theorem signWithOracle_blockSigs {BaseSig : Type*} {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (k : (ZMod (P.G₀.order d))ˣ)
    (headerSig : BaseSig) (img : Matrix (Fin h) (Fin w) (List Bool))
    (i : Fin h) (j : Fin w) :
    (signWithOracle P d H k headerSig img).blockSigs i j =
      (k : ZMod (P.G₀.order d)) • H (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j)) := by rfl

/-- Ephemeral public key projection of `cropFullSignature`. -/
@[simp] theorem cropFullSignature_ephemeralPk {BaseSig : Type*} {h w : ℕ}
    (fullSig : FullSignature P d BaseSig h w) (r : CropRect h w) :
    (cropFullSignature P d fullSig r).ephemeralPk = fullSig.ephemeralPk := by rfl

/-- Header signature projection of `cropFullSignature`. -/
@[simp] theorem cropFullSignature_headerSig {BaseSig : Type*} {h w : ℕ}
    (fullSig : FullSignature P d BaseSig h w) (r : CropRect h w) :
    (cropFullSignature P d fullSig r).headerSig = fullSig.headerSig := by rfl

/-- Aggregated block signature projection of `cropFullSignature`. -/
theorem cropFullSignature_aggBlockSig {BaseSig : Type*} {h w : ℕ}
    (fullSig : FullSignature P d BaseSig h w) (r : CropRect h w) :
    (cropFullSignature P d fullSig r).aggBlockSig =
      ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
        fullSig.blockSigs (r.rowIdx a) (r.colIdx b) := by rfl

/-- Characterization of `verifyPairingWithOracle = true`. -/
theorem verifyPairingWithOracle_eq_true_iff {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d) (aggBlockSig : P.G₀.Carrier d) :
    verifyPairingWithOracle P d H r cropped ephemeralPk aggBlockSig = true ↔
      P.pair d aggBlockSig (P.G₁.generator d) =
        ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
          P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b))) ephemeralPk := by
  simp only [verifyPairingWithOracle, decide_eq_true_eq]

/-- Characterization of `verifyWithOracle = true`. -/
theorem verifyWithOracle_eq_true_iff {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d) (PK : BasePK) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig) :
    verifyWithOracle P d baseVerify H PK r cropped sig = true ↔
      baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk)) sig.headerSig = true ∧
        verifyPairingWithOracle P d H r cropped sig.ephemeralPk sig.aggBlockSig = true := by
  simp only [verifyWithOracle, Bool.and_eq_true]

/-- Characterization of `verifyPairingWithOracleMul = true`. -/
theorem verifyPairingWithOracleMul_eq_true_iff {h w : ℕ}
    (H : List Bool → P.G₀.Carrier d) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (ephemeralPk : P.G₁.Carrier d) (aggBlockSig : P.G₀.Carrier d) :
    verifyPairingWithOracleMul P d H r cropped ephemeralPk aggBlockSig = true ↔
      Multiplicative.ofAdd (P.pair d aggBlockSig (P.G₁.generator d)) =
        ∏ a : Fin r.croppedHeight, ∏ b : Fin r.croppedWidth,
          Multiplicative.ofAdd
            (P.pair d (H (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b)))
              ephemeralPk) := by
  simp only [verifyPairingWithOracleMul, decide_eq_true_eq]

/-- Characterization of `verifyWithOracleMul = true`. -/
theorem verifyWithOracleMul_eq_true_iff {BasePK BaseSig : Type*} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (H : List Bool → P.G₀.Carrier d) (PK : BasePK) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig) :
    verifyWithOracleMul P d baseVerify H PK r cropped sig = true ↔
      baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk)) sig.headerSig = true ∧
        verifyPairingWithOracleMul P d H r cropped sig.ephemeralPk sig.aggBlockSig = true := by
  simp only [verifyWithOracleMul, Bool.and_eq_true]

end FixedOracle

/-! ### Random-oracle model (`OracleComp`) algorithms -/

section ROM

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Query a random oracle `List Bool → P.G₀.Carrier d` on every element of a list of messages,
returning the list of digests in order. -/
def queryList {Query Digest : Type} :
    List Query → OracleComp (fun _ : Query => Digest) (List Digest)
  | [] => pure []
  | q :: qs => do
    let h ← OracleComp.query (spec := fun _ : Query => Digest) q
    let hs ← queryList qs
    return h :: hs

/-- Query the random oracle on an `h × w` grid of messages `msg i j` in row-major order and return
the resulting matrix of hash points in `G₁`. -/
def romHashGrid {h w : ℕ} (msg : Fin h → Fin w → List Bool) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (Matrix (Fin h) (Fin w) (P.G₀.Carrier d)) :=
  goRow 0
where
  /-- Hash all columns of row `i` from column `j` onward. -/
  goCol (i : Fin h) (j : ℕ) :
      OracleComp (fun _ : List Bool => P.G₀.Carrier d) (Fin w → P.G₀.Carrier d) :=
    if hj : j < w then do
      let hpt ← OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) (msg i ⟨j, hj⟩)
      let rest ← goCol i (j + 1)
      return fun c => if c.1 = j then hpt else rest c
    else
      pure (fun _ => 0)
  termination_by w - j
  /-- Hash all rows from `i` onward. -/
  goRow (i : ℕ) :
      OracleComp (fun _ : List Bool => P.G₀.Carrier d)
        (Matrix (Fin h) (Fin w) (P.G₀.Carrier d)) :=
    if hi : i < h then do
      let row ← goCol ⟨i, hi⟩ 0
      let rest ← goRow (i + 1)
      return Matrix.of fun r c => if r.1 = i then row c else rest r c
    else
      pure (Matrix.of fun _ _ => 0)
  termination_by h - i

/-- Query the random oracle on all blocks of an `h × w` image in row-major order and return the
resulting matrix of hash points `H(i | j | x_{ij}) ∈ G₁`. -/
def romHashMatrix {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (Matrix (Fin h) (Fin w) (P.G₀.Carrier d)) :=
  romHashGrid P d fun i j => encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j)

/-- Query the random oracle on all blocks of a cropped rectangle `r` in row-major order and return
the matrix of hash points `H(i₁ + a | j₁ + b | x_{a, b}) ∈ G₁`. -/
def romHashCropped {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      (Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (P.G₀.Carrier d)) :=
  romHashGrid P d fun a b => encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b)

/-- Random-oracle **Sign** for fixed ephemeral scalar `k : ZMod (P.G₀.order d)` and precomputed
header signature `headerSig`: queries the random oracle on each block `(i, j)` and multiplies
by `k`. -/
def romSignBlocks {BaseSig : Type} {h w : ℕ}
    (k : ZMod (P.G₀.order d))
    (headerSig : BaseSig)
    (img : Matrix (Fin h) (Fin w) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (FullSignature P d BaseSig h w) := do
  let hashes ← romHashMatrix P d img
  return {
    ephemeralPk := k • P.G₁.generator d
    headerSig := headerSig
    blockSigs := Matrix.of fun i j => k • hashes i j
  }

/-- Random-oracle **Verify** (`main.tex:233-238`): checks the base header signature and queries
the random oracle on every block of the cropped rectangle to verify the aggregated pairing
equation. -/
def romVerify {BasePK BaseSig : Type} {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool)
    (PK : BasePK)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool := do
  let hashes ← romHashCropped P d r cropped
  return baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk)) sig.headerSig &&
    decide (P.pair d sig.aggBlockSig (P.G₁.generator d) =
      ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
        P.pair d (hashes a b) sig.ephemeralPk)

/-- Execution law of `romSignBlocks` under any stateful `PMF` oracle handler. -/
theorem interpret_romSignBlocks {σ BaseSig : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d)) {h w : ℕ}
    (k : ZMod (P.G₀.order d)) (headerSig : BaseSig)
    (img : Matrix (Fin h) (Fin w) (List Bool)) (st : σ) :
    (OracleComp.interpret hnd (romSignBlocks P d k headerSig img)).run st =
      ((OracleComp.interpret hnd (romHashMatrix P d img)).run st).bind fun res =>
        PMF.pure ({ ephemeralPk := k • P.G₁.generator d
                    headerSig := headerSig
                    blockSigs := Matrix.of fun i j => k • res.1 i j }, res.2) := by
  simp only [romSignBlocks, OracleComp.interpret_bind, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

/-- Execution law of `romVerify` under any stateful `PMF` oracle handler. -/
theorem interpret_romVerify {σ BasePK BaseSig : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d)) {h w : ℕ}
    (baseVerify : BasePK → List Bool → BaseSig → Bool) (PK : BasePK)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig) (st : σ) :
    (OracleComp.interpret hnd (romVerify P d baseVerify PK r cropped sig)).run st =
      ((OracleComp.interpret hnd (romHashCropped P d r cropped)).run st).bind fun res =>
        PMF.pure (baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk))
            sig.headerSig &&
          decide (P.pair d sig.aggBlockSig (P.G₁.generator d) =
            ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
              P.pair d (res.1 a b) sig.ephemeralPk), res.2) := by
  simp only [romVerify, OracleComp.interpret_bind, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]

/-- Full probabilistic random-oracle **Sign** algorithm (`main.tex:196-216`): draws a uniform
ephemeral private key `k ∈ (ℤ_r)ˣ`, authenticates `w | h | pk` with `base.sign K`, and signs
every block with `k` against the shared random oracle cache. -/
noncomputable def romSign {BasePK BaseSK BaseSig : Type}
    [Fintype (P.G₀.Carrier d)]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (K : BaseSK)
    (img : ImageGrid (List Bool)) :
    StateT (List (List Bool × P.G₀.Carrier d)) PMF
      (FullSignature P d BaseSig img.height img.width) :=
  fun cache => do
    let k ← PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ
    let pk := (k : ZMod (P.G₀.order d)) • P.G₁.generator d
    let sPrime ← ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
      (P.G₁.encode d pk)))
    (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
      (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run cache

/-- Execution law of `romSign` on a cache state. -/
theorem romSign_run {BasePK BaseSK BaseSig : Type} [Fintype (P.G₀.Carrier d)]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (K : BaseSK) (img : ImageGrid (List Bool))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    (romSign P d base K img).run cache =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun k =>
        (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
          (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d))))).bind fun sPrime =>
          (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
            (romSignBlocks P d (k : ZMod (P.G₀.order d)) sPrime img.blocks)).run cache := by
  rfl

/-- `List.lookup` on `List Bool` keys agrees under `List.instBEq` and `instBEqOfDecidableEq`. -/
theorem list_lookup_listBool_beq_eq {β : Type} (k : List Bool) (l : List (List Bool × β)) :
    @List.lookup (List Bool) β List.instBEq k l =
      @List.lookup (List Bool) β instBEqOfDecidableEq k l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hbeq : @BEq.beq (List Bool) List.instBEq k hd.1 =
        @BEq.beq (List Bool) instBEqOfDecidableEq k hd.1 :=
      Bool.eq_iff_iff.mpr (by simp)
    simp only [List.lookup, hbeq, ih]

private theorem isQueryBounded_romHashGrid_goCol {h w : ℕ} (msg : Fin h → Fin w → List Bool)
    (i : Fin h) (j : ℕ) :
    (romHashGrid.goCol P d msg i j).IsQueryBounded (w - j) := by
  rw [romHashGrid.goCol]
  split_ifs with hj
  · have ih := isQueryBounded_romHashGrid_goCol msg i (j + 1)
    exact (OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query
      (spec := fun _ : List Bool => P.G₀.Carrier d) (msg i ⟨j, hj⟩)) fun _ =>
      OracleComp.IsCostBounded.bind ih fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  · exact OracleComp.IsCostBounded.pure _ _
termination_by w - j

private theorem isQueryBounded_romHashGrid_goRow {h w : ℕ} (msg : Fin h → Fin w → List Bool)
    (i : ℕ) :
    (romHashGrid.goRow P d msg i).IsQueryBounded ((h - i) * w) := by
  rw [romHashGrid.goRow]
  split_ifs with hi
  · have hcol := isQueryBounded_romHashGrid_goCol P d msg ⟨i, hi⟩ 0
    have hrest := isQueryBounded_romHashGrid_goRow msg (i + 1)
    have hmul : w - 0 + ((h - (i + 1)) * w + 0) = (h - i) * w := by
      have : h - i = (h - (i + 1)) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]; omega
    exact (OracleComp.IsCostBounded.bind hcol fun _ =>
      OracleComp.IsCostBounded.bind hrest fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (le_of_eq hmul)
  · exact OracleComp.IsCostBounded.pure _ _
termination_by h - i

/-- `romHashGrid` makes at most `h * w` random-oracle queries. -/
theorem isQueryBounded_romHashGrid {h w : ℕ} (msg : Fin h → Fin w → List Bool) :
    (romHashGrid P d msg).IsQueryBounded (h * w) := by
  simpa only [romHashGrid, Nat.sub_zero] using isQueryBounded_romHashGrid_goRow P d msg 0

/-- `romHashMatrix` makes at most `h * w` random-oracle queries. -/
theorem isQueryBounded_romHashMatrix {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) :
    (romHashMatrix P d img).IsQueryBounded (h * w) :=
  isQueryBounded_romHashGrid P d _

/-- `romHashCropped` makes at most `r.blockCount` random-oracle queries. -/
theorem isQueryBounded_romHashCropped {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    (romHashCropped P d r cropped).IsQueryBounded r.blockCount :=
  isQueryBounded_romHashGrid P d _

private theorem queriesSatisfy_romHashGrid_goCol {h w : ℕ} (msg : Fin h → Fin w → List Bool)
    (Q : List Bool → Prop) (hQ : ∀ i j, Q (msg i j)) (i : Fin h) (j : ℕ) :
    (romHashGrid.goCol P d msg i j).QueriesSatisfy Q := by
  rw [romHashGrid.goCol]
  split_ifs with hj
  · exact OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query (hQ i ⟨j, hj⟩))
      fun _ => OracleComp.QueriesSatisfy.bind
        (queriesSatisfy_romHashGrid_goCol msg Q hQ i (j + 1)) fun _ =>
        OracleComp.QueriesSatisfy.pure _
  · exact OracleComp.QueriesSatisfy.pure _
termination_by w - j

private theorem queriesSatisfy_romHashGrid_goRow {h w : ℕ} (msg : Fin h → Fin w → List Bool)
    (Q : List Bool → Prop) (hQ : ∀ i j, Q (msg i j)) (i : ℕ) :
    (romHashGrid.goRow P d msg i).QueriesSatisfy Q := by
  rw [romHashGrid.goRow]
  split_ifs with hi
  · exact OracleComp.QueriesSatisfy.bind
      (queriesSatisfy_romHashGrid_goCol P d msg Q hQ ⟨i, hi⟩ 0) fun _ =>
      OracleComp.QueriesSatisfy.bind (queriesSatisfy_romHashGrid_goRow msg Q hQ (i + 1)) fun _ =>
        OracleComp.QueriesSatisfy.pure _
  · exact OracleComp.QueriesSatisfy.pure _
termination_by h - i

/-- Every random-oracle query made by `romHashGrid P d msg` satisfies `Q` if every `msg i j` does.
-/
theorem queriesSatisfy_romHashGrid {h w : ℕ} (msg : Fin h → Fin w → List Bool)
    (Q : List Bool → Prop) (hQ : ∀ i j, Q (msg i j)) :
    (romHashGrid P d msg).QueriesSatisfy Q :=
  queriesSatisfy_romHashGrid_goRow P d msg Q hQ 0

/-- Every random-oracle query made by `romHashMatrix P d img` belongs to `imageBlockMessages img`.
-/
theorem queriesSatisfy_romHashMatrix {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool)) :
    (romHashMatrix P d img).QueriesSatisfy (· ∈ imageBlockMessages img) :=
  queriesSatisfy_romHashGrid P d _ _ fun i j => (mem_imageBlockMessages_iff img _).mpr ⟨i, j, rfl⟩

private theorem mem_support_romHashGrid_goCol {σ : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (msg : Fin h → Fin w → List Bool) (i : Fin h) (j : ℕ)
    {st : σ} {res : (Fin w → P.G₀.Carrier d) × σ}
    (hres : res ∈ ((OracleComp.interpret hnd (romHashGrid.goCol P d msg i j)).run st).support) :
    (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      (∀ c : Fin w, j ≤ c.1 → lookup res.2 (msg i c) = some (res.1 c)) := by
  rw [romHashGrid.goCol] at hres
  split_ifs at hres with hj
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨⟨hpt, st₁⟩, h₁, ⟨rest, st₂⟩, h₂, rfl⟩ := hres
    have ⟨hpres₂, hcol₂⟩ :=
      mem_support_romHashGrid_goCol hnd lookup hpres hrec msg i (j + 1) h₂
    refine ⟨fun q' v hq => hpres₂ q' v (hpres _ _ _ _ _ h₁ hq), fun c hc => ?_⟩
    by_cases hcj : c.1 = j
    · have hcEq : c = ⟨j, hj⟩ := Fin.ext hcj
      subst hcEq
      simp only [↓reduceIte]
      exact hpres₂ _ _ (hrec _ _ _ h₁)
    · simp only [hcj, ↓reduceIte]
      exact hcol₂ c (by omega)
  · simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨fun _ _ hq => hq, fun c hc => absurd (lt_of_le_of_lt hc c.2) hj⟩
termination_by w - j

private theorem mem_support_romHashGrid_goRow {σ : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (msg : Fin h → Fin w → List Bool) (i : ℕ)
    {st : σ} {res : Matrix (Fin h) (Fin w) (P.G₀.Carrier d) × σ}
    (hres : res ∈ ((OracleComp.interpret hnd (romHashGrid.goRow P d msg i)).run st).support) :
    (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      (∀ (r' : Fin h) (c : Fin w), i ≤ r'.1 → lookup res.2 (msg r' c) = some (res.1 r' c)) := by
  rw [romHashGrid.goRow] at hres
  split_ifs at hres with hi
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind,
      StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨⟨row, st₁⟩, h₁, ⟨rest, st₂⟩, h₂, rfl⟩ := hres
    have ⟨hpres₁, hcol₁⟩ :=
      mem_support_romHashGrid_goCol P d hnd lookup hpres hrec msg ⟨i, hi⟩ 0 h₁
    have ⟨hpres₂, hrow₂⟩ :=
      mem_support_romHashGrid_goRow hnd lookup hpres hrec msg (i + 1) h₂
    refine ⟨fun q' v hq => hpres₂ q' v (hpres₁ q' v hq), fun r' c hr => ?_⟩
    by_cases hri : r'.1 = i
    · have hrEq : r' = ⟨i, hi⟩ := Fin.ext hri
      subst hrEq
      simp only [Matrix.of_apply, ↓reduceIte]
      exact hpres₂ _ _ (hcol₁ c (Nat.zero_le _))
    · simp only [Matrix.of_apply, hri, ↓reduceIte]
      exact hrow₂ r' c (by omega)
  · simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨fun _ _ hq => hq, fun r' _ hr => absurd (lt_of_le_of_lt hr r'.2) hi⟩
termination_by h - i

/-- Under any cache-persistent `PMF` oracle handler `hnd`, running `romHashGrid P d msg` records
every grid message's hash point in the output state and preserves all previously cached entries. -/
theorem mem_support_romHashGrid {σ : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (msg : Fin h → Fin w → List Bool)
    {st : σ} {res : Matrix (Fin h) (Fin w) (P.G₀.Carrier d) × σ}
    (hres : res ∈ ((OracleComp.interpret hnd (romHashGrid P d msg)).run st).support) :
    (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      (∀ (i : Fin h) (j : Fin w), lookup res.2 (msg i j) = some (res.1 i j)) := by
  have ⟨hp, hm⟩ := mem_support_romHashGrid_goRow P d hnd lookup hpres hrec msg 0 hres
  exact ⟨hp, fun i j => hm i j (Nat.zero_le _)⟩

/-- Under any cache-persistent `PMF` oracle handler `hnd`, running `romHashMatrix P d img` records
every block's hash point in the output state and preserves all previously cached entries. -/
theorem mem_support_romHashMatrix {σ : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (img : Matrix (Fin h) (Fin w) (List Bool))
    {st : σ} {res : Matrix (Fin h) (Fin w) (P.G₀.Carrier d) × σ}
    (hres : res ∈ ((OracleComp.interpret hnd (romHashMatrix P d img)).run st).support) :
    (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      (∀ (i : Fin h) (j : Fin w),
        lookup res.2 (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j)) = some (res.1 i j)) :=
  mem_support_romHashGrid P d hnd lookup hpres hrec _ hres

/-- Under any cache-persistent `PMF` oracle handler `hnd`, running `romHashCropped P d r cropped`
records every cropped block's hash point in the output state and preserves all previously cached
entries. -/
theorem mem_support_romHashCropped {σ : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    {st : σ} {res : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (P.G₀.Carrier d) × σ}
    (hres : res ∈ ((OracleComp.interpret hnd (romHashCropped P d r cropped)).run st).support) :
    (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      (∀ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
        lookup res.2 (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b)) =
          some (res.1 a b)) :=
  mem_support_romHashGrid P d hnd lookup hpres hrec _ hres

/-- Support characterization of `romSignBlocks` under any cache-persistent `PMF` oracle handler. -/
theorem mem_support_romSignBlocks {σ BaseSig : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (k : ZMod (P.G₀.order d)) (headerSig : BaseSig)
    (img : Matrix (Fin h) (Fin w) (List Bool))
    {st : σ} {res : FullSignature P d BaseSig h w × σ}
    (hres : res ∈ ((OracleComp.interpret hnd (romSignBlocks P d k headerSig img)).run
      st).support) :
    res.1.ephemeralPk = k • P.G₁.generator d ∧
      res.1.headerSig = headerSig ∧
      (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      ∃ hashes : Matrix (Fin h) (Fin w) (P.G₀.Carrier d),
        (∀ i j, res.1.blockSigs i j = k • hashes i j) ∧
        (∀ i j, lookup res.2 (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img i j)) =
          some (hashes i j)) := by
  simp only [romSignBlocks, OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind,
    StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hres
  obtain ⟨⟨hashes, st'⟩, hh, rfl⟩ := hres
  have ⟨hp, hm⟩ := mem_support_romHashMatrix P d hnd lookup hpres hrec img hh
  exact ⟨rfl, rfl, hp, hashes, fun _ _ => rfl, hm⟩

/-- Support characterization of `romVerify` under any cache-persistent `PMF` oracle handler. -/
theorem mem_support_romVerify {σ BasePK BaseSig : Type}
    (hnd : List Bool → StateT σ PMF (P.G₀.Carrier d))
    (lookup : σ → List Bool → Option (P.G₀.Carrier d))
    (hpres : ∀ q st res q' v, res ∈ (hnd q st).support → lookup st q' = some v →
      lookup res.2 q' = some v)
    (hrec : ∀ q st res, res ∈ (hnd q st).support → lookup res.2 q = some res.1)
    {h w : ℕ} (baseVerify : BasePK → List Bool → BaseSig → Bool) (PK : BasePK)
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (sig : CroppedSignature P d BaseSig)
    {st : σ} {res : Bool × σ}
    (hres : res ∈ ((OracleComp.interpret hnd
      (romVerify P d baseVerify PK r cropped sig)).run st).support) :
    (∀ q' v, lookup st q' = some v → lookup res.2 q' = some v) ∧
      ∃ hashes : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (P.G₀.Carrier d),
        (∀ a b, lookup res.2 (encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b)) =
          some (hashes a b)) ∧
        res.1 = (baseVerify PK (encodeHeaderMsg w h (P.G₁.encode d sig.ephemeralPk))
            sig.headerSig &&
          decide (P.pair d sig.aggBlockSig (P.G₁.generator d) =
            ∑ a : Fin r.croppedHeight, ∑ b : Fin r.croppedWidth,
              P.pair d (hashes a b) sig.ephemeralPk)) := by
  simp only [romVerify, OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind,
    StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hres
  obtain ⟨⟨hashes, st'⟩, hh, rfl⟩ := hres
  have ⟨hp, hm⟩ := mem_support_romHashCropped P d hnd lookup hpres hrec r cropped hh
  exact ⟨hp, hashes, hm, rfl⟩

/-- `ROMSignature.oracle` records the returned digest in the output cache (under `List.instBEq`). -/
theorem mem_support_romOracle_lookup [Fintype (P.G₀.Carrier d)]
    {q : List Bool} {cache : List (List Bool × P.G₀.Carrier d)}
    {res : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d)}
    (hres : res ∈ ((ROMSignature.oracle (P.G₀.Carrier d) q).run cache).support) :
    cache.lookup q = cache.lookup q ∧ res.2.lookup q = some res.1 := by
  refine ⟨rfl, ?_⟩
  have h := ROMSignature.lookup_of_mem_support_oracle hres
  rwa [← list_lookup_listBool_beq_eq] at h

/-- `ROMSignature.oracle` preserves previously cached lookup entries. -/
theorem mem_support_romOracle_preserve [Fintype (P.G₀.Carrier d)]
    {q q' : List Bool} {cache : List (List Bool × P.G₀.Carrier d)} {v : P.G₀.Carrier d}
    {res : P.G₀.Carrier d × List (List Bool × P.G₀.Carrier d)}
    (hres : res ∈ ((ROMSignature.oracle (P.G₀.Carrier d) q).run cache).support)
    (hlookup : cache.lookup q' = some v) :
    res.2.lookup q' = some v := by
  have hcongr := list_lookup_listBool_beq_eq q cache
  cases hq : cache.lookup q with
  | some u =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q cache = some u := hcongr.symm.trans hq
    rw [ROMSignature.run_oracle_of_lookup_eq_some hq', PMF.mem_support_pure_iff] at hres
    exact hres ▸ hlookup
  | none =>
    have hq' : @List.lookup _ _ instBEqOfDecidableEq q cache = none := hcongr.symm.trans hq
    rw [ROMSignature.run_oracle_of_lookup_eq_none hq', PMF.mem_support_bind_iff] at hres
    obtain ⟨u, _, hu⟩ := hres
    rw [PMF.mem_support_pure_iff] at hu
    subst hu
    have hne : q' ≠ q := fun heq => by simp [heq, hq] at hlookup
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hlookup]

/-- Support characterization of `romSign` against `ROMSignature.oracle`. -/
theorem mem_support_romSign {BasePK BaseSK BaseSig : Type} [Fintype (P.G₀.Carrier d)]
    (base : Cslib.Crypto.Signature.Scheme BasePK BaseSK (List Bool) BaseSig)
    (K : BaseSK) (img : ImageGrid (List Bool))
    {cache : List (List Bool × P.G₀.Carrier d)}
    {res : FullSignature P d BaseSig img.height img.width ×
      List (List Bool × P.G₀.Carrier d)}
    (hres : res ∈ ((romSign P d base K img).run cache).support) :
    ∃ (k : (ZMod (P.G₀.order d))ˣ) (sPrime : BaseSig)
      (hashes : Matrix (Fin img.height) (Fin img.width) (P.G₀.Carrier d)),
      sPrime ∈ (ProbComp.eval (base.sign K (encodeHeaderMsg img.width img.height
        (P.G₁.encode d ((k : ZMod (P.G₀.order d)) • P.G₁.generator d))))).support ∧
      res.1.ephemeralPk = (k : ZMod (P.G₀.order d)) • P.G₁.generator d ∧
      res.1.headerSig = sPrime ∧
      (∀ i j, res.1.blockSigs i j = (k : ZMod (P.G₀.order d)) • hashes i j) ∧
      (∀ i j, res.2.lookup (encodeBlockMsg (i.1 + 1) (j.1 + 1) (img.blocks i j)) =
        some (hashes i j)) ∧
      (∀ q' v, cache.lookup q' = some v → res.2.lookup q' = some v) := by
  simp only [romSign, StateT.run, PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres
  obtain ⟨k, _, sPrime, hsPrime, hrun⟩ := hres
  obtain ⟨hpk, hhdr, hpres, hashes, hblocks, hlook⟩ :=
    mem_support_romSignBlocks P d (ROMSignature.oracle (P.G₀.Carrier d))
      (fun c q => c.lookup q)
      (fun _ _ _ _ _ hr hl => mem_support_romOracle_preserve P d hr hl)
      (fun _ _ _ hr => (mem_support_romOracle_lookup P d hr).2)
      (k : ZMod (P.G₀.order d)) sPrime img.blocks hrun
  exact ⟨k, sPrime, hashes, hsPrime, hpk, hhdr, hblocks, hlook, hpres⟩

end ROM

/-! ### Candidate cropped forgeries and freshness predicates -/

/-- A candidate cropped forgery output by an adversary in the croppable EUF-CMA game: claimed
original dimensions `(height, width)`, a valid non-empty cropping rectangle `rect`, cropped block
data `cropped`, and a cropped signature `sig`. -/
structure CroppedForgeryCandidate (P : PairingGroupFamily) (d : P.G₀.Desc) (BaseSig : Type*) where
  /-- Claimed full image height `h`. -/
  height : ℕ
  /-- Claimed full image width `w`. -/
  width : ℕ
  /-- Cropping rectangle inside `[1, h] × [1, w]`. -/
  rect : CropRect height width
  /-- Candidate cropped block matrix. -/
  cropped : Matrix (Fin rect.croppedHeight) (Fin rect.croppedWidth) (List Bool)
  /-- Candidate cropped signature `(pk, S', S'')`. -/
  sig : CroppedSignature P d BaseSig

/-- A candidate `(h, w, r, cropped)` is a valid crop of an honestly signed image `img` when the
dimensions match (`img.height = h`, `img.width = w`) and every cropped block equals the
corresponding block of `img` at `(r.rowIdx a, r.colIdx b)`. -/
def IsValidCropOf (img : ImageGrid (List Bool)) {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) : Prop :=
  ∃ (hh : img.height = h) (hw : img.width = w),
    ∀ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
      cropped a b = img.blocks ((r.rowIdx a).cast hh.symm) ((r.colIdx b).cast hw.symm)

/-- Characterization of `IsValidCropOf`. -/
theorem isValidCropOf_iff (img : ImageGrid (List Bool)) {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    IsValidCropOf img r cropped ↔
      ∃ (hh : img.height = h) (hw : img.width = w),
        ∀ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
          cropped a b = img.blocks ((r.rowIdx a).cast hh.symm) ((r.colIdx b).cast hw.symm) :=
  Iff.rfl

instance (img : ImageGrid (List Bool)) {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    Decidable (IsValidCropOf img r cropped) :=
  if hh : img.height = h then
    if hw : img.width = w then
      decidable_of_iff
        (((List.finRange r.croppedHeight).all fun a =>
          (List.finRange r.croppedWidth).all fun b =>
            cropped a b == img.blocks ((r.rowIdx a).cast hh.symm) ((r.colIdx b).cast hw.symm)) =
          true)
        ⟨fun h => (isValidCropOf_iff img r cropped).mpr ⟨hh, hw, fun a b => by
            have ha := (List.all_eq_true.mp h) a (List.mem_finRange a)
            have hb := (List.all_eq_true.mp ha) b (List.mem_finRange b)
            exact beq_iff_eq.mp hb⟩,
          fun h => by
            obtain ⟨_, _, h'⟩ := (isValidCropOf_iff img r cropped).mp h
            refine List.all_eq_true.mpr fun a _ => List.all_eq_true.mpr fun b _ => ?_
            exact beq_iff_eq.mpr (h' a b)⟩
    else
      isFalse fun h => by
        obtain ⟨_, hw', _⟩ := (isValidCropOf_iff img r cropped).mp h
        exact hw hw'
  else
    isFalse fun h => by
      obtain ⟨hh', _, _⟩ := (isValidCropOf_iff img r cropped).mp h
      exact hh hh'

/-- Every honest `cropMatrix` of an image `img` is a valid crop of `img`. -/
theorem isValidCropOf_cropMatrix (img : ImageGrid (List Bool))
    (r : CropRect img.height img.width) :
    IsValidCropOf img r (cropMatrix img.blocks r) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- A candidate cropped image is a **fresh forgery** relative to a log `signed` of signed images
iff it is not a valid crop of any previously signed image (`main.tex:39, 76, 201, 240`). -/
def IsFreshCroppedForgery (signed : List (ImageGrid (List Bool))) {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) : Prop :=
  ∀ img ∈ signed, ¬ IsValidCropOf img r cropped

/-- Characterization of `IsFreshCroppedForgery`. -/
theorem isFreshCroppedForgery_iff (signed : List (ImageGrid (List Bool))) {h w : ℕ}
    (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    IsFreshCroppedForgery signed r cropped ↔ ∀ img ∈ signed, ¬ IsValidCropOf img r cropped :=
  Iff.rfl

instance (signed : List (ImageGrid (List Bool))) {h w : ℕ} (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool)) :
    Decidable (IsFreshCroppedForgery signed r cropped) :=
  decidable_of_iff
    ((signed.all fun img => !decide (IsValidCropOf img r cropped)) = true)
    ⟨fun h => (isFreshCroppedForgery_iff signed r cropped).mpr fun img himg => by
        have h' := List.all_eq_true.mp h img himg
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
        exact h',
      fun h => List.all_eq_true.mpr fun img himg => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact (isFreshCroppedForgery_iff signed r cropped).mp h img himg⟩

/-- If `img` has dimensions `(h, w)` and `(r, cropped)` is not a valid crop of `img`, then there
exists a cropped coordinate `(a, b)` whose encoded block message does not appear among the block
messages of `img`. -/
theorem exists_unqueried_block_of_not_isValidCropOf {img : ImageGrid (List Bool)} {h w : ℕ}
    (hh : img.height = h) (hw : img.width = w) (r : CropRect h w)
    (cropped : Matrix (Fin r.croppedHeight) (Fin r.croppedWidth) (List Bool))
    (hnot : ¬ IsValidCropOf img r cropped) :
    ∃ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
      encodeBlockMsg (r.i₁ + a.1) (r.j₁ + b.1) (cropped a b) ∉ imageBlockMessages img.blocks := by
  have hex : ∃ (a : Fin r.croppedHeight) (b : Fin r.croppedWidth),
      cropped a b ≠ img.blocks ((r.rowIdx a).cast hh.symm) ((r.colIdx b).cast hw.symm) := by
    by_contra hall
    push Not at hall
    exact hnot ⟨hh, hw, hall⟩
  obtain ⟨a, b, hne⟩ := hex
  refine ⟨a, b, fun hmem => hne ?_⟩
  rw [mem_imageBlockMessages_iff] at hmem
  obtain ⟨i, j, heq⟩ := hmem
  obtain ⟨hi, hj, hx⟩ := encodeBlockMsg_injective heq
  have hi' : i = (r.rowIdx a).cast hh.symm := by
    apply Fin.ext
    have h1 := r.rowIdx_oneBased a
    simp only [Fin.val_cast]
    omega
  have hj' : j = (r.colIdx b).cast hw.symm := by
    apply Fin.ext
    have h1 := r.colIdx_oneBased b
    simp only [Fin.val_cast]
    omega
  subst hi' hj'
  exact hx.symm

end Papers.arxiv_2512_01845
