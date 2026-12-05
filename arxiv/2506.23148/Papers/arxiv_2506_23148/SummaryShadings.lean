module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 132 with minus antipodal shadings",
   arXiv:2506.23148, https://arxiv.org/abs/2506.23148. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23148.TypeTwo
public import Papers.arxiv_2506_23148.TypeThree
public import Papers.arxiv_2506_23148.TypeFour
public import Papers.arxiv_2506_23148.TypeFourSix
public import Papers.arxiv_2506_23148.OtherShadings

/-!
# Summary of Proved and Conjectured Minus Antipodal Shadings (`arXiv:2506.23148`)

Formalizes the paper-wide summary of all 112 proved minus antipodal `(123, 132)` mesh-pattern
pairs alongside the 14 conjectured minus antipodal pairs (`126` total), as well as the algebraic
characterization and cardinality `64 + 64 - 16 = 112` of the horizontally and vertically symmetric
length-2 shadings in `[0, 2]²`.

## Main declarations

- **Border extraction and `liftShading` injectivity**: `borderOf`, `borderOf_liftShading`,
  `borderOf_transposeShading`, `liftShading_injective_of_border`,
  `disjoint_liftShading_of_border_ne`, `notMem_liftShading_of_border_ne`, `mask9`, `mask9List`,
  `mask9_toFinset`.
- **112 proved and 14 conjectured minus antipodal shadings**: `provedTypeOneShadings` (`44`),
  `provedTypeTwoShadings` (`34`), `provedTypeThreeShadings` (`18`), `provedTypeFourShadings`
  (`12`), `provedOtherShadings` (`4`), `provedMinusAntipodalShadings` (`112`),
  `conjecturedMinusAntipodalShadings` (`14`, disjoint, union `126`),
  `isJointlyEquidistributed_provedMinusAntipodalShadings`,
  `isMinusAntipodal_provedMinusAntipodalShadings`.
- **Algebraic `2 × 2` symmetry families**: `horizSymm2Shadings` (`64`), `vertSymm2Shadings`
  (`64`), `mem_horizSymm2Shadings`, `mem_vertSymm2Shadings`, `card_horizSymm2Shadings`,
  `card_vertSymm2Shadings`, and `card_horizSymm2_union_vertSymm2Shadings` (`16`, `112`).

## Source correspondence

`mesh_pattern_123_132-antipodal-r2.tex` (`arXiv:2506.23148`):
- Abstract, and `\label{sec-con}` (lines 120, 155, 1472): `112` proved minus
  antipodal pairs (`126` with the `14` conjectured pairs).
- Table 1 (`\label{tab-sy-shadings}`, lines 174–342) and Sections 2–6: union of the eight
  symmetry/swap/recurrence classes and four additional pairs `113`–`116`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Border extraction, `liftShading` injectivity, and 9-box mask tools -/

/-- The border subset `{b ∈ R | b.1 = 0 ∨ b.2 = 0}` of a length-3 shading `R`. -/
def borderOf (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  R.filter (fun b ↦ b.1 = 0 ∨ b.2 = 0)

theorem borderOf_liftShading {B S : Finset (ℕ × ℕ)} (hB : ∀ b ∈ B, b.1 = 0 ∨ b.2 = 0) :
    borderOf (liftShading B S) = B := by
  ext ⟨x, y⟩
  simp only [borderOf, Finset.mem_filter, mem_liftShading]
  constructor
  · rintro ⟨hB' | ⟨hx, hy, _⟩, h0⟩
    · exact hB'
    · omega
  · intro hmem
    exact ⟨Or.inl hmem, hB (x, y) hmem⟩

theorem borderOf_transposeShading (R : Finset (ℕ × ℕ)) :
    borderOf (transposeShading R) = transposeShading (borderOf R) := by
  ext ⟨x, y⟩
  simp only [borderOf, Finset.mem_filter, mem_transposeShading]
  tauto

theorem liftShading_injective_of_border {B : Finset (ℕ × ℕ)}
    (hB : ∀ b ∈ B, b.1 = 0 ∨ b.2 = 0) :
    Function.Injective (liftShading B) := by
  intro S₁ S₂ h
  ext ⟨x, y⟩
  have hnot : (x + 1, y + 1) ∉ B := fun hmem ↦ by
    have := hB (x + 1, y + 1) hmem
    omega
  have h1 : (x + 1, y + 1) ∈ liftShading B S₁ ↔ (x, y) ∈ S₁ := by
    rw [mem_liftShading]
    simp [hnot]
  have h2 : (x + 1, y + 1) ∈ liftShading B S₂ ↔ (x, y) ∈ S₂ := by
    rw [mem_liftShading]
    simp [hnot]
  rw [← h1, ← h2, h]

private lemma card_image_Icc_of_nodup {α β : Type*} [DecidableEq α]
    (n : ℕ) (f : ℕ → α) (g : α → β)
    (hn : ((List.range' 1 n).map (fun j ↦ g (f j))).Nodup) :
    ((Finset.Icc 1 n).image f).card = n := by
  have hmap : ((List.range' 1 n).map f).map g = (List.range' 1 n).map (fun j ↦ g (f j)) :=
    List.map_map
  have hnodup : ((List.range' 1 n).map f).Nodup :=
    List.Nodup.of_map g (hmap.symm ▸ hn)
  have hset : ((List.range' 1 n).map f).toFinset = (Finset.Icc 1 n).image f := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_range', Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨1 + 1 * i, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨j, ⟨j - 1, by omega, by omega⟩, rfl⟩
  rw [← hset, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range']

theorem disjoint_liftShading_of_border_ne {B₁ B₂ : Finset (ℕ × ℕ)}
    (hB₁ : ∀ b ∈ B₁, b.1 = 0 ∨ b.2 = 0) (hB₂ : ∀ b ∈ B₂, b.1 = 0 ∨ b.2 = 0) (hne : B₁ ≠ B₂)
    (C₁ C₂ : Finset (Finset (ℕ × ℕ))) :
    Disjoint (C₁.image (liftShading B₁)) (C₂.image (liftShading B₂)) := by
  rw [Finset.disjoint_left]
  intro R h1 h2
  rcases Finset.mem_image.mp h1 with ⟨S₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨S₂, _, hEq⟩
  apply hne
  have hb := congrArg borderOf hEq
  rw [borderOf_liftShading hB₁, borderOf_liftShading hB₂] at hb
  exact hb.symm

theorem notMem_liftShading_of_border_ne {B : Finset (ℕ × ℕ)}
    (hB : ∀ b ∈ B, b.1 = 0 ∨ b.2 = 0) {R₀ : Finset (ℕ × ℕ)} (hne : B ≠ borderOf R₀)
    (C : Finset (Finset (ℕ × ℕ))) :
    R₀ ∉ C.image (liftShading B) := by
  intro h
  rcases Finset.mem_image.mp h with ⟨S, _, hEq⟩
  apply hne
  have hb := congrArg borderOf hEq
  rwa [borderOf_liftShading hB] at hb

private def boxGrid9 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

private def encodeGrid9 (p : ℕ × ℕ → Bool) : ℕ :=
  boxGrid9.foldl (fun acc b ↦ if p b then acc + 2 ^ (3 * b.1 + b.2) else acc) 0

/-- 9-bit integer mask encoding membership of boxes in `[0, 2]²` for a `Finset`. -/
def mask9 (S : Finset (ℕ × ℕ)) : ℕ :=
  encodeGrid9 (fun b ↦ decide (b ∈ S))

/-- 9-bit integer mask encoding membership of boxes in `[0, 2]²` for a `List`. -/
def mask9List (xs : List (ℕ × ℕ)) : ℕ :=
  encodeGrid9 (fun b ↦ decide (b ∈ xs))

theorem mask9_toFinset (xs : List (ℕ × ℕ)) :
    mask9 xs.toFinset = mask9List xs := by
  simp [mask9, mask9List]

theorem baseX1_border : ∀ b ∈ baseX1, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseY1_border : ∀ b ∈ baseY1, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseX2_border : ∀ b ∈ baseX2, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseY2_border : ∀ b ∈ baseY2, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseX2NoCorner_border : ∀ b ∈ baseX2NoCorner, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseY2NoCorner_border : ∀ b ∈ baseY2NoCorner, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseX3_border : ∀ b ∈ baseX3, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseY3_border : ∀ b ∈ baseY3, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseX4_border : ∀ b ∈ baseX4, b.1 = 0 ∨ b.2 = 0 := by decide
theorem baseY4_border : ∀ b ∈ baseY4, b.1 = 0 ∨ b.2 = 0 := by decide

private lemma transposeShading_injective : Function.Injective transposeShading :=
  fun _ _ h ↦ by simpa using congrArg transposeShading h

/-! ### The 112 proved and 14 conjectured minus antipodal shadings -/

/-- The 44 proved type-`X^(1)` and type-`Y^(1)` shadings. -/
def provedTypeOneShadings : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 1 22).image shadingX1 ∪ (Finset.Icc 1 22).image shadingY1

/-- The 34 proved type-`X^(2)` and type-`Y^(2)` shadings. -/
def provedTypeTwoShadings : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 1 17).image shadingX2 ∪ (Finset.Icc 1 17).image shadingY2

/-- The 18 proved type-`X^(3)` and type-`Y^(3)` shadings. -/
def provedTypeThreeShadings : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 1 9).image shadingX3 ∪ (Finset.Icc 1 9).image shadingY3

/-- The 12 proved type-`X^(4)` and type-`Y^(4)` shadings. -/
def provedTypeFourShadings : Finset (Finset (ℕ × ℕ)) :=
  (Finset.Icc 1 6).image shadingX4 ∪ (Finset.Icc 1 6).image shadingY4

/-- The 4 proved shadings `shadingPair113` through `shadingPair116`. -/
def provedOtherShadings : Finset (Finset (ℕ × ℕ)) :=
  {shadingPair113, shadingPair114, shadingPair115, shadingPair116}

/-- Complete set of all 112 proved minus antipodal `(123, 132)` shadings. -/
def provedMinusAntipodalShadings : Finset (Finset (ℕ × ℕ)) :=
  provedTypeOneShadings ∪ provedTypeTwoShadings ∪ provedTypeThreeShadings ∪
    provedTypeFourShadings ∪ provedOtherShadings

/-- The 14 conjectured minus antipodal shadings (`X^(4)_7..8`, `Y^(4)_7..8`, and Pairs
117–126). -/
def conjecturedMinusAntipodalShadings : Finset (Finset (ℕ × ℕ)) :=
  {shadingX4 7, shadingX4 8, shadingY4 7, shadingY4 8,
    shadingPair117, shadingPair118, shadingPair119, shadingPair120, shadingPair121,
    shadingPair122, shadingPair123, shadingPair124, shadingPair125, shadingPair126}

private lemma image_Icc_liftShading {B : Finset (ℕ × ℕ)} (f g : ℕ → Finset (ℕ × ℕ))
    (hg : ∀ j, g j = liftShading B (f j)) (n : ℕ) :
    (Finset.Icc 1 n).image g = ((Finset.Icc 1 n).image f).image (liftShading B) := by
  ext R
  simp only [Finset.mem_image, Finset.mem_Icc, hg]
  exact ⟨fun ⟨j, hj, hR⟩ ↦ ⟨f j, ⟨j, hj, rfl⟩, hR⟩,
    fun ⟨_, ⟨j, hj, rfl⟩, hR⟩ ↦ ⟨j, hj, hR⟩⟩

private lemma image_Icc_transpose (f g : ℕ → Finset (ℕ × ℕ))
    (hg : ∀ j, g j = transposeShading (f j)) (n : ℕ) :
    (Finset.Icc 1 n).image g = ((Finset.Icc 1 n).image f).image transposeShading := by
  ext R
  simp only [Finset.mem_image, Finset.mem_Icc, hg]
  exact ⟨fun ⟨j, hj, hR⟩ ↦ ⟨f j, ⟨j, hj, rfl⟩, hR⟩,
    fun ⟨_, ⟨j, hj, rfl⟩, hR⟩ ↦ ⟨j, hj, hR⟩⟩

private lemma shadingX1_eq_lift (j : ℕ) : shadingX1 j = liftShading baseX1 (innerX1 j) := rfl
private lemma shadingX2_eq_lift (j : ℕ) : shadingX2 j = liftShading baseX2 (innerX2 j) := rfl
private lemma shadingX3_eq_lift (j : ℕ) : shadingX3 j = liftShading baseX3 (innerX3 j) := rfl
private lemma shadingX4_eq_lift (j : ℕ) : shadingX4 j = liftShading baseX4 (innerX4 j) := rfl

private lemma shadingY1_eq_lift (j : ℕ) :
    shadingY1 j = liftShading baseY1 (transposeShading (innerX1 j)) := rfl

private lemma shadingY2_eq_lift (j : ℕ) :
    shadingY2 j = liftShading baseY2 (transposeShading (innerX2 j)) := rfl

private lemma shadingY3_eq_lift (j : ℕ) :
    shadingY3 j = liftShading baseY3 (transposeShading (innerX3 j)) := rfl

private lemma shadingY4_eq_lift (j : ℕ) :
    shadingY4 j = liftShading baseY4 (transposeShading (innerX4 j)) := rfl

private lemma card_image_shadingX1_22 : ((Finset.Icc 1 22).image shadingX1).card = 22 := by
  rw [image_Icc_liftShading innerX1 shadingX1 shadingX1_eq_lift,
    Finset.card_image_of_injective _ (liftShading_injective_of_border baseX1_border)]
  exact card_image_Icc_of_nodup 22 innerX1 mask9 (by decide)

private lemma card_image_shadingX2_17 : ((Finset.Icc 1 17).image shadingX2).card = 17 := by
  rw [image_Icc_liftShading innerX2 shadingX2 shadingX2_eq_lift,
    Finset.card_image_of_injective _ (liftShading_injective_of_border baseX2_border)]
  exact card_image_Icc_of_nodup 17 innerX2 mask9 (by decide)

private lemma card_image_shadingX3_9 : ((Finset.Icc 1 9).image shadingX3).card = 9 := by
  rw [image_Icc_liftShading innerX3 shadingX3 shadingX3_eq_lift,
    Finset.card_image_of_injective _ (liftShading_injective_of_border baseX3_border)]
  exact card_image_Icc_of_nodup 9 innerX3 mask9 (by decide)

private lemma card_image_shadingX4_6 : ((Finset.Icc 1 6).image shadingX4).card = 6 := by
  rw [image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
    Finset.card_image_of_injective _ (liftShading_injective_of_border baseX4_border)]
  exact card_image_Icc_of_nodup 6 innerX4 mask9 (by decide)

/-- The 44 proved type-`X^(1)` and type-`Y^(1)` shadings are pairwise distinct. -/
theorem provedTypeOneShadings_card : provedTypeOneShadings.card = 44 := by
  rw [provedTypeOneShadings, Finset.card_union_of_disjoint]
  · rw [image_Icc_transpose shadingX1 shadingY1 (fun j ↦ (transposeShading_shadingX1 j).symm),
      Finset.card_image_of_injective _ transposeShading_injective, card_image_shadingX1_22]
  · rw [image_Icc_liftShading innerX1 shadingX1 shadingX1_eq_lift,
      image_Icc_liftShading (fun j ↦ transposeShading (innerX1 j)) shadingY1 shadingY1_eq_lift]
    exact disjoint_liftShading_of_border_ne baseX1_border baseY1_border (by decide) _ _

/-- The 34 proved type-`X^(2)` and type-`Y^(2)` shadings are pairwise distinct. -/
theorem provedTypeTwoShadings_card : provedTypeTwoShadings.card = 34 := by
  rw [provedTypeTwoShadings, Finset.card_union_of_disjoint]
  · rw [image_Icc_transpose shadingX2 shadingY2 (fun j ↦ (transposeShading_shadingX2 j).symm),
      Finset.card_image_of_injective _ transposeShading_injective, card_image_shadingX2_17]
  · rw [image_Icc_liftShading innerX2 shadingX2 shadingX2_eq_lift,
      image_Icc_liftShading (fun j ↦ transposeShading (innerX2 j)) shadingY2 shadingY2_eq_lift]
    exact disjoint_liftShading_of_border_ne baseX2_border baseY2_border (by decide) _ _

/-- The 18 proved type-`X^(3)` and type-`Y^(3)` shadings are pairwise distinct. -/
theorem provedTypeThreeShadings_card : provedTypeThreeShadings.card = 18 := by
  rw [provedTypeThreeShadings, Finset.card_union_of_disjoint]
  · rw [image_Icc_transpose shadingX3 shadingY3 (fun j ↦ (transposeShading_shadingX3 j).symm),
      Finset.card_image_of_injective _ transposeShading_injective, card_image_shadingX3_9]
  · rw [image_Icc_liftShading innerX3 shadingX3 shadingX3_eq_lift,
      image_Icc_liftShading (fun j ↦ transposeShading (innerX3 j)) shadingY3 shadingY3_eq_lift]
    exact disjoint_liftShading_of_border_ne baseX3_border baseY3_border (by decide) _ _

/-- The 12 proved type-`X^(4)` and type-`Y^(4)` shadings are pairwise distinct. -/
theorem provedTypeFourShadings_card : provedTypeFourShadings.card = 12 := by
  rw [provedTypeFourShadings, Finset.card_union_of_disjoint]
  · rw [image_Icc_transpose shadingX4 shadingY4 (fun j ↦ (transposeShading_shadingX4 j).symm),
      Finset.card_image_of_injective _ transposeShading_injective, card_image_shadingX4_6]
  · rw [image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
      image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift]
    exact disjoint_liftShading_of_border_ne baseX4_border baseY4_border (by decide) _ _

/-- The 4 shadings `shadingPair113` through `shadingPair116` are pairwise distinct. -/
theorem provedOtherShadings_card : provedOtherShadings.card = 4 := by decide

private lemma notMem_provedTypeOne_of_border {R : Finset (ℕ × ℕ)}
    (h1 : baseX1 ≠ borderOf R) (h2 : baseY1 ≠ borderOf R) :
    R ∉ provedTypeOneShadings := by
  rw [provedTypeOneShadings, Finset.mem_union,
    image_Icc_liftShading innerX1 shadingX1 shadingX1_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX1 j)) shadingY1 shadingY1_eq_lift]
  rintro (h | h)
  · exact notMem_liftShading_of_border_ne baseX1_border h1 _ h
  · exact notMem_liftShading_of_border_ne baseY1_border h2 _ h

private lemma notMem_provedTypeTwo_of_border {R : Finset (ℕ × ℕ)}
    (h1 : baseX2 ≠ borderOf R) (h2 : baseY2 ≠ borderOf R) :
    R ∉ provedTypeTwoShadings := by
  rw [provedTypeTwoShadings, Finset.mem_union,
    image_Icc_liftShading innerX2 shadingX2 shadingX2_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX2 j)) shadingY2 shadingY2_eq_lift]
  rintro (h | h)
  · exact notMem_liftShading_of_border_ne baseX2_border h1 _ h
  · exact notMem_liftShading_of_border_ne baseY2_border h2 _ h

private lemma notMem_provedTypeThree_of_border {R : Finset (ℕ × ℕ)}
    (h1 : baseX3 ≠ borderOf R) (h2 : baseY3 ≠ borderOf R) :
    R ∉ provedTypeThreeShadings := by
  rw [provedTypeThreeShadings, Finset.mem_union,
    image_Icc_liftShading innerX3 shadingX3 shadingX3_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX3 j)) shadingY3 shadingY3_eq_lift]
  rintro (h | h)
  · exact notMem_liftShading_of_border_ne baseX3_border h1 _ h
  · exact notMem_liftShading_of_border_ne baseY3_border h2 _ h

private lemma notMem_provedTypeFour_of_border {R : Finset (ℕ × ℕ)}
    (h1 : baseX4 ≠ borderOf R) (h2 : baseY4 ≠ borderOf R) :
    R ∉ provedTypeFourShadings := by
  rw [provedTypeFourShadings, Finset.mem_union,
    image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift]
  rintro (h | h)
  · exact notMem_liftShading_of_border_ne baseX4_border h1 _ h
  · exact notMem_liftShading_of_border_ne baseY4_border h2 _ h

private lemma borderOf_mem_provedTypeOne {R : Finset (ℕ × ℕ)} (h : R ∈ provedTypeOneShadings) :
    borderOf R = baseX1 ∨ borderOf R = baseY1 := by
  rw [provedTypeOneShadings, Finset.mem_union,
    image_Icc_liftShading innerX1 shadingX1 shadingX1_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX1 j)) shadingY1 shadingY1_eq_lift] at h
  rcases h with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
  · exact Or.inl (borderOf_liftShading baseX1_border)
  · exact Or.inr (borderOf_liftShading baseY1_border)

private lemma borderOf_mem_provedTypeTwo {R : Finset (ℕ × ℕ)} (h : R ∈ provedTypeTwoShadings) :
    borderOf R = baseX2 ∨ borderOf R = baseY2 := by
  rw [provedTypeTwoShadings, Finset.mem_union,
    image_Icc_liftShading innerX2 shadingX2 shadingX2_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX2 j)) shadingY2 shadingY2_eq_lift] at h
  rcases h with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
  · exact Or.inl (borderOf_liftShading baseX2_border)
  · exact Or.inr (borderOf_liftShading baseY2_border)

private lemma borderOf_mem_provedTypeThree {R : Finset (ℕ × ℕ)} (h : R ∈ provedTypeThreeShadings) :
    borderOf R = baseX3 ∨ borderOf R = baseY3 := by
  rw [provedTypeThreeShadings, Finset.mem_union,
    image_Icc_liftShading innerX3 shadingX3 shadingX3_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX3 j)) shadingY3 shadingY3_eq_lift] at h
  rcases h with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
  · exact Or.inl (borderOf_liftShading baseX3_border)
  · exact Or.inr (borderOf_liftShading baseY3_border)

private lemma borderOf_mem_provedTypeFour {R : Finset (ℕ × ℕ)} (h : R ∈ provedTypeFourShadings) :
    borderOf R = baseX4 ∨ borderOf R = baseY4 := by
  rw [provedTypeFourShadings, Finset.mem_union,
    image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
    image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift] at h
  rcases h with h | h <;> rcases Finset.mem_image.mp h with ⟨S, _, rfl⟩
  · exact Or.inl (borderOf_liftShading baseX4_border)
  · exact Or.inr (borderOf_liftShading baseY4_border)

private lemma borderOf_mem_provedOther {R : Finset (ℕ × ℕ)} (h : R ∈ provedOtherShadings) :
    borderOf R = borderOf shadingPair113 ∨ borderOf R = borderOf shadingPair114 ∨
      borderOf R = borderOf shadingPair115 ∨ borderOf R = borderOf shadingPair116 := by
  simp only [provedOtherShadings, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> tauto

/-- All 112 proved minus antipodal `(123, 132)` shadings are pairwise distinct. -/
theorem provedMinusAntipodalShadings_card : provedMinusAntipodalShadings.card = 112 := by
  have h12 : Disjoint provedTypeOneShadings provedTypeTwoShadings := by
    rw [Finset.disjoint_left]
    intro R h1 h2
    rcases borderOf_mem_provedTypeOne h1 with hb1 | hb1 <;>
      rcases borderOf_mem_provedTypeTwo h2 with hb2 | hb2 <;>
      rw [hb1] at hb2 <;> revert hb2 <;> decide
  have h12_3 :
      Disjoint (provedTypeOneShadings ∪ provedTypeTwoShadings) provedTypeThreeShadings := by
    rw [Finset.disjoint_left]
    intro R h12' h3
    rcases Finset.mem_union.mp h12' with h1 | h2
    · exact notMem_provedTypeThree_of_border
        (fun h ↦ by rcases borderOf_mem_provedTypeOne h1 with hb1 | hb1 <;>
          rw [hb1] at h <;> revert h <;> decide)
        (fun h ↦ by rcases borderOf_mem_provedTypeOne h1 with hb1 | hb1 <;>
          rw [hb1] at h <;> revert h <;> decide) h3
    · exact notMem_provedTypeThree_of_border
        (fun h ↦ by rcases borderOf_mem_provedTypeTwo h2 with hb2 | hb2 <;>
          rw [hb2] at h <;> revert h <;> decide)
        (fun h ↦ by rcases borderOf_mem_provedTypeTwo h2 with hb2 | hb2 <;>
          rw [hb2] at h <;> revert h <;> decide) h3
  have h123_4 :
      Disjoint (provedTypeOneShadings ∪ provedTypeTwoShadings ∪ provedTypeThreeShadings)
        provedTypeFourShadings := by
    rw [Finset.disjoint_left]
    intro R h123 h4
    rcases Finset.mem_union.mp h123 with h12' | h3
    · rcases Finset.mem_union.mp h12' with h1 | h2
      · exact notMem_provedTypeFour_of_border
          (fun h ↦ by rcases borderOf_mem_provedTypeOne h1 with hb1 | hb1 <;>
            rw [hb1] at h <;> revert h <;> decide)
          (fun h ↦ by rcases borderOf_mem_provedTypeOne h1 with hb1 | hb1 <;>
            rw [hb1] at h <;> revert h <;> decide) h4
      · exact notMem_provedTypeFour_of_border
          (fun h ↦ by rcases borderOf_mem_provedTypeTwo h2 with hb2 | hb2 <;>
            rw [hb2] at h <;> revert h <;> decide)
          (fun h ↦ by rcases borderOf_mem_provedTypeTwo h2 with hb2 | hb2 <;>
            rw [hb2] at h <;> revert h <;> decide) h4
    · exact notMem_provedTypeFour_of_border
        (fun h ↦ by rcases borderOf_mem_provedTypeThree h3 with hb3 | hb3 <;>
          rw [hb3] at h <;> revert h <;> decide)
        (fun h ↦ by rcases borderOf_mem_provedTypeThree h3 with hb3 | hb3 <;>
          rw [hb3] at h <;> revert h <;> decide) h4
  have h1234_o :
      Disjoint (provedTypeOneShadings ∪ provedTypeTwoShadings ∪ provedTypeThreeShadings ∪
        provedTypeFourShadings) provedOtherShadings := by
    rw [Finset.disjoint_left]
    intro R h1234 ho
    have hbo := borderOf_mem_provedOther ho
    rcases Finset.mem_union.mp h1234 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12' | h3
      · rcases Finset.mem_union.mp h12' with h1 | h2
        · rcases borderOf_mem_provedTypeOne h1 with hb1 | hb1 <;>
            rcases hbo with hbo | hbo | hbo | hbo <;> rw [hb1] at hbo <;> revert hbo <;> decide
        · rcases borderOf_mem_provedTypeTwo h2 with hb2 | hb2 <;>
            rcases hbo with hbo | hbo | hbo | hbo <;> rw [hb2] at hbo <;> revert hbo <;> decide
      · rcases borderOf_mem_provedTypeThree h3 with hb3 | hb3 <;>
          rcases hbo with hbo | hbo | hbo | hbo <;> rw [hb3] at hbo <;> revert hbo <;> decide
    · rcases borderOf_mem_provedTypeFour h4 with hb4 | hb4 <;>
        rcases hbo with hbo | hbo | hbo | hbo <;> rw [hb4] at hbo <;> revert hbo <;> decide
  rw [provedMinusAntipodalShadings, Finset.card_union_of_disjoint h1234_o,
    Finset.card_union_of_disjoint h123_4, Finset.card_union_of_disjoint h12_3,
    Finset.card_union_of_disjoint h12, provedTypeOneShadings_card, provedTypeTwoShadings_card,
    provedTypeThreeShadings_card, provedTypeFourShadings_card, provedOtherShadings_card]

/-- Every one of the 112 proved minus antipodal shadings gives jointly equidistributed
`(123, R)` and `(132, R)`. -/
theorem isJointlyEquidistributed_provedMinusAntipodalShadings {R : Finset (ℕ × ℕ)}
    (hR : R ∈ provedMinusAntipodalShadings) :
    IsJointlyEquidistributed123And132 R := by
  simp only [provedMinusAntipodalShadings, provedTypeOneShadings, provedTypeTwoShadings,
    provedTypeThreeShadings, provedTypeFourShadings, provedOtherShadings,
    Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton] at hR
  rcases hR with ((((⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) |
      (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) |
      (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) |
      (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) |
      (rfl | rfl | rfl | rfl)
  · exact isJointlyEquidistributed_shadingX1_one_to_twentytwo hj1 hj2
  · exact isJointlyEquidistributed_shadingY1_one_to_twentytwo hj1 hj2
  · exact isJointlyEquidistributed_shadingX2 hj1 hj2
  · exact isJointlyEquidistributed_shadingY2 hj1 hj2
  · exact isJointlyEquidistributed_shadingX3 hj1 hj2
  · exact isJointlyEquidistributed_shadingY3 hj1 hj2
  · match j with
    | 1 => exact isJointlyEquidistributed_shadingX4_one
    | 2 => exact isJointlyEquidistributed_shadingX4_two
    | 3 => exact isJointlyEquidistributed_shadingX4_three
    | 4 => exact isJointlyEquidistributed_shadingX4_four
    | 5 => exact isJointlyEquidistributed_shadingX4_five
    | 6 => exact isJointlyEquidistributed_shadingX4_six
    | 0 | _ + 7 => omega
  · match j with
    | 1 => exact isJointlyEquidistributed_shadingY4_one
    | 2 => exact isJointlyEquidistributed_shadingY4_two
    | 3 => exact isJointlyEquidistributed_shadingY4_three
    | 4 => exact isJointlyEquidistributed_shadingY4_four
    | 5 => exact isJointlyEquidistributed_shadingY4_five
    | 6 => exact isJointlyEquidistributed_shadingY4_six
    | 0 | _ + 7 => omega
  · exact isJointlyEquidistributed_shadingPair113
  · exact isJointlyEquidistributed_shadingPair114
  · exact isJointlyEquidistributed_shadingPair115
  · exact isJointlyEquidistributed_shadingPair116

private lemma isMinusAntipodal_pat132_of_pat123 {R : Finset (ℕ × ℕ)}
    (h : (pat123 R).IsMinusAntipodalShading) : (pat132 R).IsMinusAntipodalShading := by
  rw [isMinusAntipodalShading_def] at h ⊢
  intro x y hxy
  have h1 : (x, y) ∈ (pat132 R).shaded ↔ (x, y) ∈ (pat123 R).shaded :=
    (mem_shaded_pat132 (b := (x, y))).trans (mem_shaded_pat123 (b := (x, y))).symm
  have h2 : (y, x) ∈ (pat132 R).shaded ↔ (y, x) ∈ (pat123 R).shaded :=
    (mem_shaded_pat132 (b := (y, x))).trans (mem_shaded_pat123 (b := (y, x))).symm
  exact h1.trans ((h x y hxy).trans (not_congr h2.symm))

private lemma isMinusAntipodal_transpose_of_le_three {R : Finset (ℕ × ℕ)}
    (h : (pat123 R).IsMinusAntipodalShading) :
    (pat123 (transposeShading R)).IsMinusAntipodalShading := by
  rw [pat123_def, ← inv_ofBoxSet_perm123 R, isMinusAntipodalShading_inv_iff]
  exact h

private lemma isMinusAntipodal_shadingX1 {j : ℕ} (hj1 : 1 ≤ j) (hj22 : j ≤ 22) :
    (pat123 (shadingX1 j)).IsMinusAntipodalShading := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 => decide
  | 0 | _ + 23 => omega

private lemma isMinusAntipodal_shadingX2 {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    (pat123 (shadingX2 j)).IsMinusAntipodalShading := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => decide
  | 0 | _ + 18 => omega

private lemma isMinusAntipodal_shadingX3 {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j ≤ 9) :
    (pat123 (shadingX3 j)).IsMinusAntipodalShading := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | 0 | _ + 10 => omega

private lemma isMinusAntipodal_shadingX4 {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    (pat123 (shadingX4 j)).IsMinusAntipodalShading := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | 0 | _ + 7 => omega

/-- Every one of the 112 proved shadings is minus antipodal for both `123` and `132`. -/
theorem isMinusAntipodal_provedMinusAntipodalShadings {R : Finset (ℕ × ℕ)}
    (hR : R ∈ provedMinusAntipodalShadings) :
    (pat123 R).IsMinusAntipodalShading ∧ (pat132 R).IsMinusAntipodalShading := by
  suffices h : (pat123 R).IsMinusAntipodalShading from ⟨h, isMinusAntipodal_pat132_of_pat123 h⟩
  simp only [provedMinusAntipodalShadings, provedTypeOneShadings, provedTypeTwoShadings,
    provedTypeThreeShadings, provedTypeFourShadings, provedOtherShadings,
    Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton] at hR
  rcases hR with ((((⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩) |
      (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) |
      (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) |
      (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)) |
      (rfl | rfl | rfl | rfl)
  · exact isMinusAntipodal_shadingX1 hj1 hj2
  · rw [← transposeShading_shadingX1]
    exact isMinusAntipodal_transpose_of_le_three (isMinusAntipodal_shadingX1 hj1 hj2)
  · exact isMinusAntipodal_shadingX2 hj1 hj2
  · rw [← transposeShading_shadingX2]
    exact isMinusAntipodal_transpose_of_le_three (isMinusAntipodal_shadingX2 hj1 hj2)
  · exact isMinusAntipodal_shadingX3 hj1 hj2
  · rw [← transposeShading_shadingX3]
    exact isMinusAntipodal_transpose_of_le_three (isMinusAntipodal_shadingX3 hj1 hj2)
  · exact isMinusAntipodal_shadingX4 hj1 hj2
  · rw [← transposeShading_shadingX4]
    exact isMinusAntipodal_transpose_of_le_three (isMinusAntipodal_shadingX4 hj1 hj2)
  · exact isMinusAntipodal_pairs113_to_116.1
  · exact isMinusAntipodal_pairs113_to_116.2.1
  · exact isMinusAntipodal_pairs113_to_116.2.2.1
  · exact isMinusAntipodal_pairs113_to_116.2.2.2

private lemma shadingY4_eq_image_swap (j : ℕ) :
    shadingY4 j = (shadingX4 j).image Prod.swap := by
  rw [← transposeShading_shadingX4, transposeShading_eq_image_swap]

private lemma borderOf_shadingY4 (j : ℕ) : borderOf (shadingY4 j) = baseY4 :=
  borderOf_liftShading baseY4_border

/-- The 14 conjectured shadings are pairwise distinct, disjoint from the 112 proved shadings,
and together form the 126 potential minus antipodal pairs cited in the paper. -/
theorem conjecturedMinusAntipodalShadings_summary :
    conjecturedMinusAntipodalShadings.card = 14 ∧
      Disjoint provedMinusAntipodalShadings conjecturedMinusAntipodalShadings ∧
      (provedMinusAntipodalShadings ∪ conjecturedMinusAntipodalShadings).card = 126 := by
  have hc : conjecturedMinusAntipodalShadings.card = 14 := by
    rw [conjecturedMinusAntipodalShadings, shadingY4_eq_image_swap 7, shadingY4_eq_image_swap 8]
    decide
  have hdisj : Disjoint provedMinusAntipodalShadings conjecturedMinusAntipodalShadings := by
    rw [Finset.disjoint_right]
    intro R hR
    have hR' : R ∈ ({shadingX4 7, shadingX4 8,
        (shadingX4 7).image Prod.swap, (shadingX4 8).image Prod.swap,
        shadingPair117, shadingPair118, shadingPair119, shadingPair120, shadingPair121,
        shadingPair122, shadingPair123, shadingPair124, shadingPair125, shadingPair126} :
        Finset (Finset (ℕ × ℕ))) := by
      rwa [← shadingY4_eq_image_swap 7, ← shadingY4_eq_image_swap 8]
    simp only [provedMinusAntipodalShadings, Finset.mem_union]
    push Not
    have hnot1 : ∀ R ∈ ({shadingX4 7, shadingX4 8,
        (shadingX4 7).image Prod.swap, (shadingX4 8).image Prod.swap,
        shadingPair117, shadingPair118, shadingPair119, shadingPair120, shadingPair121,
        shadingPair122, shadingPair123, shadingPair124, shadingPair125, shadingPair126} :
        Finset (Finset (ℕ × ℕ))),
        ∀ b ∈ ({baseX1, baseY1, baseX2, baseY2, baseX3, baseY3} :
          Finset (Finset (ℕ × ℕ))), borderOf R ≠ b := by
      decide
    have h1 : R ∉ provedTypeOneShadings :=
      notMem_provedTypeOne_of_border
        (fun h ↦ hnot1 R hR' baseX1 (by simp) h.symm)
        (fun h ↦ hnot1 R hR' baseY1 (by simp) h.symm)
    have h2 : R ∉ provedTypeTwoShadings :=
      notMem_provedTypeTwo_of_border
        (fun h ↦ hnot1 R hR' baseX2 (by simp) h.symm)
        (fun h ↦ hnot1 R hR' baseY2 (by simp) h.symm)
    have h3 : R ∉ provedTypeThreeShadings :=
      notMem_provedTypeThree_of_border
        (fun h ↦ hnot1 R hR' baseX3 (by simp) h.symm)
        (fun h ↦ hnot1 R hR' baseY3 (by simp) h.symm)
    have h5_all : ∀ R ∈ ({shadingX4 7, shadingX4 8,
        (shadingX4 7).image Prod.swap, (shadingX4 8).image Prod.swap,
        shadingPair117, shadingPair118, shadingPair119, shadingPair120, shadingPair121,
        shadingPair122, shadingPair123, shadingPair124, shadingPair125, shadingPair126} :
        Finset (Finset (ℕ × ℕ))), R ∉ provedOtherShadings := by
      decide
    have h5 : R ∉ provedOtherShadings := h5_all R hR'
    have h4 : R ∉ provedTypeFourShadings := by
      simp only [conjecturedMinusAntipodalShadings, Finset.mem_insert, Finset.mem_singleton] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl
      · simp only [provedTypeFourShadings, Finset.mem_union,
          image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
          image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift]
        rintro (hm | hm)
        · rw [shadingX4_eq_lift,
            (liftShading_injective_of_border baseX4_border).mem_finset_image] at hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
          rw [Finset.mem_Icc] at hj
          have hne : mask9 (innerX4 j) ≠ mask9 (innerX4 7) := by
            match j with
            | 1 | 2 | 3 | 4 | 5 | 6 => decide
            | 0 | _ + 7 => omega
          exact hne (congrArg mask9 heq)
        · exact notMem_liftShading_of_border_ne baseY4_border (by decide) _ hm
      · simp only [provedTypeFourShadings, Finset.mem_union,
          image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
          image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift]
        rintro (hm | hm)
        · rw [shadingX4_eq_lift,
            (liftShading_injective_of_border baseX4_border).mem_finset_image] at hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
          rw [Finset.mem_Icc] at hj
          have hne : mask9 (innerX4 j) ≠ mask9 (innerX4 8) := by
            match j with
            | 1 | 2 | 3 | 4 | 5 | 6 => decide
            | 0 | _ + 7 => omega
          exact hne (congrArg mask9 heq)
        · exact notMem_liftShading_of_border_ne baseY4_border (by decide) _ hm
      · simp only [provedTypeFourShadings, Finset.mem_union,
          image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
          image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift]
        rintro (hm | hm)
        · exact notMem_liftShading_of_border_ne baseX4_border
            (by rw [borderOf_shadingY4]; decide) _ hm
        · rw [shadingY4_eq_lift,
            (liftShading_injective_of_border baseY4_border).mem_finset_image] at hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
          rw [Finset.mem_Icc] at hj
          have hne : mask9 (innerX4 j) ≠ mask9 (innerX4 7) := by
            match j with
            | 1 | 2 | 3 | 4 | 5 | 6 => decide
            | 0 | _ + 7 => omega
          have hmask := congrArg (fun S ↦ mask9 (transposeShading S)) heq
          rw [transposeShading_transposeShading, transposeShading_transposeShading] at hmask
          exact hne hmask
      · simp only [provedTypeFourShadings, Finset.mem_union,
          image_Icc_liftShading innerX4 shadingX4 shadingX4_eq_lift,
          image_Icc_liftShading (fun j ↦ transposeShading (innerX4 j)) shadingY4 shadingY4_eq_lift]
        rintro (hm | hm)
        · exact notMem_liftShading_of_border_ne baseX4_border
            (by rw [borderOf_shadingY4]; decide) _ hm
        · rw [shadingY4_eq_lift,
            (liftShading_injective_of_border baseY4_border).mem_finset_image] at hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, heq⟩
          rw [Finset.mem_Icc] at hj
          have hne : mask9 (innerX4 j) ≠ mask9 (innerX4 8) := by
            match j with
            | 1 | 2 | 3 | 4 | 5 | 6 => decide
            | 0 | _ + 7 => omega
          have hmask := congrArg (fun S ↦ mask9 (transposeShading S)) heq
          rw [transposeShading_transposeShading, transposeShading_transposeShading] at hmask
          exact hne hmask
      all_goals
        exact notMem_provedTypeFour_of_border (by decide) (by decide)
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨hc, hdisj, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, provedMinusAntipodalShadings_card, hc]

/-! ### Algebraic `2 × 2` horizontal and vertical symmetry families -/

private def domHoriz2 : Finset (ℕ × ℕ) := Finset.range 3 ×ˢ Finset.range 2
private def domVert2 : Finset (ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range 3
private def domBoth2 : Finset (ℕ × ℕ) := Finset.range 2 ×ˢ Finset.range 2

private def phiHoriz2 (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T ∪ T.image (fun b ↦ (b.1, 2 - b.2))

private def phiVert2 (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  T ∪ T.image (fun b ↦ (2 - b.1, b.2))

private def phiBoth2 (T : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  phiVert2 (phiHoriz2 T)

/-- Complete `64`-element family of horizontally symmetric length-2 shadings in `[0, 2]²`. -/
def horizSymm2Shadings : Finset (Finset (ℕ × ℕ)) :=
  domHoriz2.powerset.image phiHoriz2

/-- Complete `64`-element family of vertically symmetric length-2 shadings in `[0, 2]²`. -/
def vertSymm2Shadings : Finset (Finset (ℕ × ℕ)) :=
  domVert2.powerset.image phiVert2

private lemma phiHoriz2_inter {T : Finset (ℕ × ℕ)} (hT : T ∈ domHoriz2.powerset) :
    phiHoriz2 T ∩ domHoriz2 = T := by
  rw [Finset.mem_powerset] at hT
  ext ⟨x, y⟩
  simp only [Finset.mem_inter, phiHoriz2, Finset.mem_union, Finset.mem_image,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem | ⟨a, c, hac, rfl, rfl⟩, hdom⟩
    · exact hmem
    · have hcd := hT hac
      simp only [domHoriz2, Finset.mem_product, Finset.mem_range] at hcd hdom
      have hc1 : c = 1 := by omega
      subst hc1
      exact hac
  · intro hx
    exact ⟨Or.inl hx, hT hx⟩

private lemma phiVert2_inter {T : Finset (ℕ × ℕ)} (hT : T ∈ domVert2.powerset) :
    phiVert2 T ∩ domVert2 = T := by
  rw [Finset.mem_powerset] at hT
  ext ⟨x, y⟩
  simp only [Finset.mem_inter, phiVert2, Finset.mem_union, Finset.mem_image,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨hmem | ⟨a, c, hac, rfl, rfl⟩, hdom⟩
    · exact hmem
    · have hcd := hT hac
      simp only [domVert2, Finset.mem_product, Finset.mem_range] at hcd hdom
      have ha1 : a = 1 := by omega
      subst ha1
      exact hac
  · intro hx
    exact ⟨Or.inl hx, hT hx⟩

private lemma phiBoth2_inter {T : Finset (ℕ × ℕ)} (hT : T ∈ domBoth2.powerset) :
    phiBoth2 T ∩ domBoth2 = T := by
  rw [Finset.mem_powerset] at hT
  ext ⟨x, y⟩
  simp only [Finset.mem_inter, phiBoth2, phiVert2, phiHoriz2, Finset.mem_union,
    Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨(hmem | ⟨a, c, hac, rfl, rfl⟩) | ⟨a, c, (hac | ⟨u, v, huv, rfl, rfl⟩), rfl, rfl⟩,
      hdom⟩
    · exact hmem
    · have hcd := hT hac
      simp only [domBoth2, Finset.mem_product, Finset.mem_range] at hcd hdom
      have hc1 : c = 1 := by omega
      subst hc1
      exact hac
    · have hcd := hT hac
      simp only [domBoth2, Finset.mem_product, Finset.mem_range] at hcd hdom
      have ha1 : a = 1 := by omega
      subst ha1
      exact hac
    · have hcd := hT huv
      simp only [domBoth2, Finset.mem_product, Finset.mem_range] at hcd hdom
      have hu1 : u = 1 := by omega
      have hv1 : v = 1 := by omega
      subst hu1 hv1
      exact huv
  · intro hx
    exact ⟨Or.inl (Or.inl hx), hT hx⟩

private lemma isHorizSymm2_iff_nat (S : Finset (ℕ × ℕ)) :
    IsHorizSymm2 S ↔
      (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
        ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ S ↔ (x, 2 - y) ∈ S) := by
  rw [isHorizSymm2_iff_fin]
  exact and_congr_right' ⟨fun h x y hx hy ↦ h ⟨x, by omega⟩ ⟨y, by omega⟩,
    fun h x y ↦ h x.val y.val (by omega) (by omega)⟩

private lemma isVertSymm2_iff_nat (S : Finset (ℕ × ℕ)) :
    IsVertSymm2 S ↔
      (∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2) ∧
        ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ S ↔ (2 - x, y) ∈ S) := by
  rw [isVertSymm2_iff_fin]
  exact and_congr_right' ⟨fun h x y hx hy ↦ h ⟨x, by omega⟩ ⟨y, by omega⟩,
    fun h x y ↦ h x.val y.val (by omega) (by omega)⟩

/-- Exact membership characterization of `horizSymm2Shadings`. -/
theorem mem_horizSymm2Shadings {S : Finset (ℕ × ℕ)} :
    S ∈ horizSymm2Shadings ↔ IsHorizSymm2 S := by
  rw [isHorizSymm2_iff_nat]
  constructor
  · intro hS
    rw [horizSymm2Shadings, Finset.mem_image] at hS
    rcases hS with ⟨T, hT, rfl⟩
    rw [Finset.mem_powerset] at hT
    refine ⟨?_, fun x y _hx hy ↦ ?_⟩
    · rintro ⟨x, y⟩ hxy
      simp only [phiHoriz2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq] at hxy
      rcases hxy with h | ⟨a, c, hac, rfl, rfl⟩
      · have h1 := hT h
        simp only [domHoriz2, Finset.mem_product, Finset.mem_range] at h1
        omega
      · have h1 := hT hac
        simp only [domHoriz2, Finset.mem_product, Finset.mem_range] at h1
        omega
    · simp only [phiHoriz2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨x, y, h, rfl, rfl⟩
        · have hc : c < 2 := by
            have h1' := hT hac
            simp only [domHoriz2, Finset.mem_product, Finset.mem_range] at h1'
            exact h1'.2
          have heq : 2 - y = c := by omega
          exact Or.inl (by rw [← h1, heq]; exact hac)
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨x, 2 - y, h, rfl, by omega⟩
        · have hc : c < 2 := by
            have h1' := hT hac
            simp only [domHoriz2, Finset.mem_product, Finset.mem_range] at h1'
            exact h1'.2
          have heq : y = c := by omega
          exact Or.inl (by rw [← h1, heq]; exact hac)
  · intro hS
    rw [horizSymm2Shadings, Finset.mem_image]
    refine ⟨S ∩ domHoriz2, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    ext ⟨x, y⟩
    simp only [phiHoriz2, Finset.mem_union, Finset.mem_inter, Finset.mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro (⟨h, _⟩ | ⟨a, c, ⟨hac, _⟩, rfl, rfl⟩)
      · exact h
      · have hcd := hS.1 (a, c) hac
        exact (hS.2 a c hcd.1 hcd.2).mp hac
    · intro hxy
      have hcd := hS.1 (x, y) hxy
      by_cases hy2 : y < 2
      · exact Or.inl ⟨hxy, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hy2⟩⟩
      · have hy' : 2 - y < 2 := by omega
        exact Or.inr ⟨x, 2 - y, ⟨(hS.2 x y hcd.1 hcd.2).mp hxy,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hy'⟩⟩,
          rfl, by omega⟩

/-- Exact membership characterization of `vertSymm2Shadings`. -/
theorem mem_vertSymm2Shadings {S : Finset (ℕ × ℕ)} :
    S ∈ vertSymm2Shadings ↔ IsVertSymm2 S := by
  rw [isVertSymm2_iff_nat]
  constructor
  · intro hS
    rw [vertSymm2Shadings, Finset.mem_image] at hS
    rcases hS with ⟨T, hT, rfl⟩
    rw [Finset.mem_powerset] at hT
    refine ⟨?_, fun x y hx _hy ↦ ?_⟩
    · rintro ⟨x, y⟩ hxy
      simp only [phiVert2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq] at hxy
      rcases hxy with h | ⟨a, c, hac, rfl, rfl⟩
      · have h1 := hT h
        simp only [domVert2, Finset.mem_product, Finset.mem_range] at h1
        omega
      · have h1 := hT hac
        simp only [domVert2, Finset.mem_product, Finset.mem_range] at h1
        omega
    · simp only [phiVert2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨x, y, h, rfl, rfl⟩
        · have ha : a < 2 := by
            have h1' := hT hac
            simp only [domVert2, Finset.mem_product, Finset.mem_range] at h1'
            exact h1'.1
          have heq : 2 - x = a := by omega
          exact Or.inl (by rw [← h2, heq]; exact hac)
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨2 - x, y, h, by omega, rfl⟩
        · have ha : a < 2 := by
            have h1' := hT hac
            simp only [domVert2, Finset.mem_product, Finset.mem_range] at h1'
            exact h1'.1
          have heq : x = a := by omega
          exact Or.inl (by rw [← h2, heq]; exact hac)
  · intro hS
    rw [vertSymm2Shadings, Finset.mem_image]
    refine ⟨S ∩ domVert2, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    ext ⟨x, y⟩
    simp only [phiVert2, Finset.mem_union, Finset.mem_inter, Finset.mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro (⟨h, _⟩ | ⟨a, c, ⟨hac, _⟩, rfl, rfl⟩)
      · exact h
      · have hcd := hS.1 (a, c) hac
        exact (hS.2 a c hcd.1 hcd.2).mp hac
    · intro hxy
      have hcd := hS.1 (x, y) hxy
      by_cases hx2 : x < 2
      · exact Or.inl ⟨hxy, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hx2, Finset.mem_range.mpr (by omega)⟩⟩
      · have hx' : 2 - x < 2 := by omega
        exact Or.inr ⟨2 - x, y, ⟨(hS.2 x y hcd.1 hcd.2).mp hxy,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx', Finset.mem_range.mpr (by omega)⟩⟩,
          by omega, rfl⟩

/-- There are exactly `64` horizontally symmetric length-2 shadings. -/
theorem card_horizSymm2Shadings : horizSymm2Shadings.card = 64 := by
  rw [horizSymm2Shadings, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset]
    have hc : domHoriz2.card = 6 := by decide
    rw [hc]; decide
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.coe_powerset] at hT₁ hT₂
    rw [← phiHoriz2_inter (Finset.mem_powerset.mpr hT₁),
      ← phiHoriz2_inter (Finset.mem_powerset.mpr hT₂), hEq]

/-- There are exactly `64` vertically symmetric length-2 shadings. -/
theorem card_vertSymm2Shadings : vertSymm2Shadings.card = 64 := by
  rw [vertSymm2Shadings, Finset.card_image_of_injOn]
  · rw [Finset.card_powerset]
    have hc : domVert2.card = 6 := by decide
    rw [hc]; decide
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.coe_powerset] at hT₁ hT₂
    rw [← phiVert2_inter (Finset.mem_powerset.mpr hT₁),
      ← phiVert2_inter (Finset.mem_powerset.mpr hT₂), hEq]

private lemma horizSymm2_inter_vertSymm2_eq :
    horizSymm2Shadings ∩ vertSymm2Shadings = domBoth2.powerset.image phiBoth2 := by
  ext S
  rw [Finset.mem_inter, mem_horizSymm2Shadings, mem_vertSymm2Shadings,
    isHorizSymm2_iff_nat, isVertSymm2_iff_nat, Finset.mem_image]
  constructor
  · rintro ⟨hH, hV⟩
    refine ⟨S ∩ domBoth2, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    ext ⟨x, y⟩
    simp only [phiBoth2, phiVert2, phiHoriz2, Finset.mem_union, Finset.mem_inter,
      Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ((⟨h, _⟩ | ⟨a, c, ⟨hac, _⟩, rfl, rfl⟩) |
        ⟨a, c, (⟨hac, _⟩ | ⟨u, v, ⟨huv, _⟩, rfl, rfl⟩), rfl, rfl⟩)
      · exact h
      · have hcd := hH.1 (a, c) hac
        exact (hH.2 a c hcd.1 hcd.2).mp hac
      · have hcd := hV.1 (a, c) hac
        exact (hV.2 a c hcd.1 hcd.2).mp hac
      · have hcd := hH.1 (u, v) huv
        have h1 : (u, 2 - v) ∈ S := (hH.2 u v hcd.1 hcd.2).mp huv
        have hcd' := hV.1 (u, 2 - v) h1
        exact (hV.2 u (2 - v) hcd'.1 hcd'.2).mp h1
    · intro hxy
      have hcd := hH.1 (x, y) hxy
      by_cases hx2 : x < 2 <;> by_cases hy2 : y < 2
      · exact Or.inl (Or.inl ⟨hxy, Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hx2, Finset.mem_range.mpr hy2⟩⟩)
      · have hy' : 2 - y < 2 := by omega
        exact Or.inl (Or.inr ⟨x, 2 - y, ⟨(hH.2 x y hcd.1 hcd.2).mp hxy,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx2, Finset.mem_range.mpr hy'⟩⟩,
          rfl, by omega⟩)
      · have hx' : 2 - x < 2 := by omega
        exact Or.inr ⟨2 - x, y, Or.inl ⟨(hV.2 x y hcd.1 hcd.2).mp hxy,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx', Finset.mem_range.mpr hy2⟩⟩,
          by omega, rfl⟩
      · have hx' : 2 - x < 2 := by omega
        have hy' : 2 - y < 2 := by omega
        have h1 : (2 - x, y) ∈ S := (hV.2 x y hcd.1 hcd.2).mp hxy
        have hcd' := hH.1 (2 - x, y) h1
        exact Or.inr ⟨2 - x, y, Or.inr ⟨2 - x, 2 - y,
          ⟨(hH.2 (2 - x) y hcd'.1 hcd'.2).mp h1,
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx', Finset.mem_range.mpr hy'⟩⟩,
          rfl, by omega⟩, by omega, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    rw [Finset.mem_powerset] at hT
    have hSubH : ∀ b ∈ phiHoriz2 T, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
      rintro ⟨x, y⟩ hxy
      simp only [phiHoriz2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq] at hxy
      rcases hxy with h | ⟨a, c, hac, rfl, rfl⟩
      · have := hT h
        simp only [domBoth2, Finset.mem_product, Finset.mem_range] at this; omega
      · have := hT hac
        simp only [domBoth2, Finset.mem_product, Finset.mem_range] at this; omega
    have hSub : ∀ b ∈ phiBoth2 T, b.1 ≤ 2 ∧ b.2 ≤ 2 := by
      rintro ⟨x, y⟩ hxy
      simp only [phiBoth2, phiVert2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq] at hxy
      rcases hxy with h | ⟨a, c, hac, rfl, rfl⟩
      · exact hSubH (x, y) h
      · have := hSubH (a, c) hac
        omega
    have hflipH : ∀ x y, x ≤ 2 → y ≤ 2 → ((x, y) ∈ phiHoriz2 T ↔ (x, 2 - y) ∈ phiHoriz2 T) := by
      intro x y _hx hy
      simp only [phiHoriz2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨x, y, h, rfl, rfl⟩
        · have hc : c < 2 := by
            have h1' := hT hac
            simp only [domBoth2, Finset.mem_product, Finset.mem_range] at h1'
            exact h1'.2
          have heq : 2 - y = c := by omega
          exact Or.inl (h1 ▸ heq ▸ hac)
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨x, 2 - y, h, rfl, by omega⟩
        · have hc := hT hac
          simp only [domBoth2, Finset.mem_product, Finset.mem_range] at hc
          have heq : y = c := by omega
          exact Or.inl (h1 ▸ heq ▸ hac)
    refine ⟨⟨hSub, fun x y hx hy ↦ ?_⟩, ⟨hSub, fun x y hx _hy ↦ ?_⟩⟩
    · simp only [phiBoth2, phiVert2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro (h | ⟨a, c, hac, rfl, rfl⟩)
        · exact Or.inl ((hflipH x y hx hy).mp h)
        · have ha := hSubH (a, c) hac
          exact Or.inr ⟨a, 2 - c, (hflipH a c ha.1 ha.2).mp hac, rfl, rfl⟩
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inl ((hflipH x y hx hy).mpr h)
        · have ha := hSubH (a, c) hac
          exact Or.inr ⟨a, 2 - c, (hflipH a c ha.1 ha.2).mp hac, h1, by omega⟩
    · simp only [phiBoth2, phiVert2, Finset.mem_union, Finset.mem_image, Prod.exists,
        Prod.mk.injEq]
      constructor
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨x, y, h, rfl, rfl⟩
        · have ha := hSubH (a, c) hac
          have heq : 2 - x = a := by omega
          exact Or.inl (h2 ▸ heq ▸ hac)
      · rintro (h | ⟨a, c, hac, h1, h2⟩)
        · exact Or.inr ⟨2 - x, y, h, by omega, rfl⟩
        · have ha : a < 2 := by
            simp only [phiHoriz2, Finset.mem_union, Finset.mem_image, Prod.exists,
              Prod.mk.injEq] at hac
            rcases hac with hac' | ⟨u, v, huv, rfl, _⟩
            · exact (Finset.mem_product.mp (hT hac')).1 |> Finset.mem_range.mp
            · exact (Finset.mem_product.mp (hT huv)).1 |> Finset.mem_range.mp
          have heq : x = a := by omega
          exact Or.inl (h2 ▸ heq ▸ hac)

/-- There are `16` doubly symmetric shadings and `112` horizontally or vertically symmetric
length-2 shadings in `[0, 2]²`. -/
theorem card_horizSymm2_union_vertSymm2Shadings :
    (horizSymm2Shadings ∩ vertSymm2Shadings).card = 16 ∧
      (horizSymm2Shadings ∪ vertSymm2Shadings).card = 112 := by
  have hinter : (horizSymm2Shadings ∩ vertSymm2Shadings).card = 16 := by
    rw [horizSymm2_inter_vertSymm2_eq, Finset.card_image_of_injOn]
    · rw [Finset.card_powerset]
      have hc : domBoth2.card = 4 := by decide
      rw [hc]; decide
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [Finset.coe_powerset] at hT₁ hT₂
      rw [← phiBoth2_inter (Finset.mem_powerset.mpr hT₁),
        ← phiBoth2_inter (Finset.mem_powerset.mpr hT₂), hEq]
  refine ⟨hinter, ?_⟩
  have hsum := Finset.card_union_add_card_inter horizSymm2Shadings vertSymm2Shadings
  rw [card_horizSymm2Shadings, card_vertSymm2Shadings, hinter] at hsum
  omega

end Papers.arxiv_2506_23148
