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

public import Papers.arxiv_2506_23148.TypeTwoPeeling
import Papers.arxiv_2506_23148.TypeOneSymmetry

/-!
# Mesh Patterns of Types `X^(2)` and `Y^(2)` (`arXiv:2506.23148`, Section 3)

Completes the formalization of Section 3 of Lv and Zhang (`arXiv:2506.23148`) uniformly across
border shadings `B` satisfying `baseX2NoCorner ⊆ B ⊆ baseX2` and their inverse transposes:

- **Subsection 3.1 (`X^(2)_{1..8}`, `Y^(2)_{1..8}`, Table 4, and `Y^(2)_5` erratum)**:
  1. `isJointlyEquidistributed_liftShading_of_horizSymm2` and its `baseY2` transpose dual
     `isJointlyEquidistributed_liftShading_baseY2_of_vertSymm2` via blockwise value complementation.
  2. Joint equidistribution for `shadingX2 1..8`, `shadingY2 1..8`, `shadingX2NoCorner 1..8`, and
     `shadingY2NoCorner 1..8`.
  3. `cardT_four_shadingY2FivePrinted` and `shadingY2FivePrinted_erratum` for the Table 4 typo
     in `Y^(2)_5` (`(3, 3)` printed in place of `(3, 1)`).
- **Subsection 3.2 (Theorems 3.1–3.4, Lemma 3.5, Theorems 3.6–3.10, and Section 3 Remark)**:
  1. Per-block at-most-one bounds `σ.meshCount (pat12 (innerX2 j)) ≤ 1` and
     `σ.meshCount (pat21 (innerX2 j)) ≤ 1` for `j ∈ {9, 10, 14, 15, 16, 17}`, yielding uniform
     `IsJointlyEquidistributed123And132 (liftShading B (innerX2 j))`.
  2. Global at-most-one bounds `π.meshCount (pat123 (shadingX2 j)) ≤ 1`,
     `π.meshCount (pat132 (shadingX2 j)) ≤ 1`, and their `shadingY2 j` duals for
     `j ∈ {10, 14, 15, 16, 17}` (Theorems 3.2 and 3.7–3.10).
  3. Master Section 3 exports `isJointlyEquidistributed_shadingX2`,
     `isJointlyEquidistributed_shadingY2`, `isJointlyEquidistributed_shadingX2NoCorner`, and
     `isJointlyEquidistributed_shadingY2NoCorner` covering all `1 ≤ j ≤ 17`.
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Subsection 3.1: Blockwise complementation, Table 4, and the printed `Y^(2)_5` erratum -/

private lemma card_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q (e x)) :
    #{x : α | P x} = #{y : β | Q y} :=
  Finset.card_bij (fun x _ ↦ e x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h' ↦ e.injective h') fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (h (e.symm y)).mpr
        (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)⟩,
      e.apply_symm_apply y⟩

private lemma horizFlip2_eq_self_of_isHorizSymm2 {S : Finset (ℕ × ℕ)} (hS : IsHorizSymm2 S) :
    horizFlip2 S = S := by
  rcases (isHorizSymm2_iff_fin S).mp hS with ⟨hbnd, hsym⟩
  ext ⟨x, y⟩
  change (x, y) ∈ S.image (fun b ↦ (b.1, 2 - b.2)) ↔ (x, y) ∈ S
  simp only [Finset.mem_image, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, c, hac, rfl, rfl⟩
    rcases hbnd (a, c) hac with ⟨ha, hc⟩
    exact (hsym ⟨a, by omega⟩ ⟨c, by omega⟩).mp hac
  · intro hxy
    rcases hbnd (x, y) hxy with ⟨hx, hy⟩
    exact ⟨x, 2 - y, (hsym ⟨x, by omega⟩ ⟨y, by omega⟩).mp hxy, rfl, by omega⟩

/-- Subsection 3.1 blockwise-complementation criterion: for any `baseX2NoCorner ⊆ B ⊆ baseX2`,
horizontal symmetry of `S ⊆ [0, 2]²` implies joint equidistribution of `liftShading B S`. -/
theorem isJointlyEquidistributed_liftShading_of_horizSymm2 {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) (hS : IsHorizSymm2 S) :
    IsJointlyEquidistributed123And132 (liftShading B S) := by
  have hbnd : ∀ b ∈ S, b.1 ≤ 2 ∧ b.2 ≤ 2 := ((isHorizSymm2_iff_fin S).mp hS).1
  have hflip : horizFlip2 S = S := horizFlip2_eq_self_of_isHorizSymm2 hS
  refine isJointlyEquidistributed_liftShading_of_outerAllowed_symm hB0 hB1 fun n π m _ c₁ c₂ ↦ ?_
  refine (card_filter_eq_of_equiv
    (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin (blockA π m).card))) _ _ fun σ ↦ ?_).symm
  obtain ⟨h1, h2⟩ := occWithOuter_revPerm_mul (OuterAllowed B S π m) hbnd σ
  rw [hflip] at h1 h2
  change (occ12WithOuter (OuterAllowed B S π m) S σ = c₂ ∧
      occ21WithOuter (OuterAllowed B S π m) S σ = c₁) ↔
    (occ12WithOuter (OuterAllowed B S π m) S (Fin.revPerm * σ) = c₁ ∧
      occ21WithOuter (OuterAllowed B S π m) S (Fin.revPerm * σ) = c₂)
  rw [h1, h2, and_comm]

private lemma isHorizSymm2_transposeShading_of_isVertSymm2 {S : Finset (ℕ × ℕ)}
    (hS : IsVertSymm2 S) : IsHorizSymm2 (transposeShading S) := by
  rcases (isVertSymm2_iff_fin S).mp hS with ⟨hbnd, hsym⟩
  rw [isHorizSymm2_iff_fin]
  refine ⟨?_, fun x y ↦ ?_⟩
  · rintro ⟨a, b⟩ hab
    rw [mem_transposeShading] at hab
    exact ⟨(hbnd (b, a) hab).2, (hbnd (b, a) hab).1⟩
  · rw [mem_transposeShading, mem_transposeShading]
    exact hsym y x

/-- Transpose dual of `isJointlyEquidistributed_liftShading_of_horizSymm2`: for any
`baseY2NoCorner ⊆ B ⊆ baseY2`, vertical symmetry of `S ⊆ [0, 2]²` implies joint equidistribution
of `liftShading B S`. -/
theorem isJointlyEquidistributed_liftShading_baseY2_of_vertSymm2 {B S : Finset (ℕ × ℕ)}
    (hB0 : baseY2NoCorner ⊆ B) (hB1 : B ⊆ baseY2) (hS : IsVertSymm2 S) :
    IsJointlyEquidistributed123And132 (liftShading B S) := by
  rw [← isJointlyEquidistributed123And132_transposeShading_iff, transposeShading_liftShading]
  have hB0' : baseX2NoCorner ⊆ transposeShading B := by
    rw [← transposeShading_baseY2NoCorner]
    intro b hb
    rw [mem_transposeShading] at hb ⊢
    exact hB0 hb
  have hB1' : transposeShading B ⊆ baseX2 := by
    rw [← transposeShading_baseY2]
    intro b hb
    rw [mem_transposeShading] at hb ⊢
    exact hB1 hb
  exact isJointlyEquidistributed_liftShading_of_horizSymm2 hB0' hB1'
    (isHorizSymm2_transposeShading_of_isVertSymm2 hS)

/-- Every `X^(2)_j` and `Y^(2)_j` (`Y^(2)_j = (X^(2)_j)^i`) share the same joint distribution. -/
theorem sameJointDistribution_shadingX2_shadingY2 (j : ℕ) :
    SameJointDistribution123And132 (shadingX2 j) (shadingY2 j) := by
  rw [← transposeShading_shadingX2]
  exact sameJointDistribution123And132_transposeShading

/-- Every corner-free `shadingX2NoCorner j` and `shadingY2NoCorner j` share the same joint
distribution. -/
theorem sameJointDistribution_shadingX2NoCorner_shadingY2NoCorner (j : ℕ) :
    SameJointDistribution123And132 (shadingX2NoCorner j) (shadingY2NoCorner j) := by
  rw [← transposeShading_shadingX2NoCorner]
  exact sameJointDistribution123And132_transposeShading

private lemma isJointlyEquidistributed_shadingY2_of_X2 {j : ℕ}
    (h : IsJointlyEquidistributed123And132 (shadingX2 j)) :
    IsJointlyEquidistributed123And132 (shadingY2 j) := by
  rwa [← transposeShading_shadingX2, isJointlyEquidistributed123And132_transposeShading_iff]

private lemma isJointlyEquidistributed_shadingY2NoCorner_of_X2NoCorner {j : ℕ}
    (h : IsJointlyEquidistributed123And132 (shadingX2NoCorner j)) :
    IsJointlyEquidistributed123And132 (shadingY2NoCorner j) := by
  rwa [← transposeShading_shadingX2NoCorner, isJointlyEquidistributed123And132_transposeShading_iff]

/-- Horizontal symmetry of `innerX2 j` for `1 ≤ j ≤ 8` (Subsection 3.1, Table 4). -/
theorem innerX2_isHorizSymm2_one_to_eight {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsHorizSymm2 (innerX2 j) := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | 0 | _ + 9 => omega

/-- Subsection 3.1 (Table 4): every `X^(2)_j` (`1 ≤ j ≤ 8`) is jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingX2_one_to_eight {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsJointlyEquidistributed123And132 (shadingX2 j) :=
  isJointlyEquidistributed_liftShading_of_horizSymm2 (by decide) Finset.Subset.rfl
    (innerX2_isHorizSymm2_one_to_eight hj1 hj8)

/-- Subsection 3.1 (Table 4): every `Y^(2)_j` (`1 ≤ j ≤ 8`, with repaired `Y^(2)_5`) is jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingY2_one_to_eight {j : ℕ} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsJointlyEquidistributed123And132 (shadingY2 j) :=
  isJointlyEquidistributed_shadingY2_of_X2 (isJointlyEquidistributed_shadingX2_one_to_eight hj1 hj8)

/-- Section 3 Remark for `1 ≤ j ≤ 8`: every `shadingX2NoCorner j` is jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingX2NoCorner_one_to_eight {j : ℕ}
    (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsJointlyEquidistributed123And132 (shadingX2NoCorner j) :=
  isJointlyEquidistributed_liftShading_of_horizSymm2 Finset.Subset.rfl (by decide)
    (innerX2_isHorizSymm2_one_to_eight hj1 hj8)

/-- Section 3 Remark for `1 ≤ j ≤ 8`: every `shadingY2NoCorner j` is jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingY2NoCorner_one_to_eight {j : ℕ}
    (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    IsJointlyEquidistributed123And132 (shadingY2NoCorner j) :=
  isJointlyEquidistributed_shadingY2NoCorner_of_X2NoCorner
    (isJointlyEquidistributed_shadingX2NoCorner_one_to_eight hj1 hj8)

/-- On `S₄`, the literal printed shading `shadingY2FivePrinted` of `Y^(2)_5` in Table 4
(`arXiv:2506.23148`, line 743) satisfies `T_{4,1,0} = 6` whereas `T_{4,0,1} = 3`. -/
theorem cardT_four_shadingY2FivePrinted :
    cardT 4 shadingY2FivePrinted 1 0 = 6 ∧ cardT 4 shadingY2FivePrinted 0 1 = 3 := by
  rw [cardT_def, cardT_def]
  exact ⟨by decide, by decide⟩

/-- Explicit refutation of the literal printed shading `shadingY2FivePrinted` of `Y^(2)_5` in
Table 4 (`arXiv:2506.23148`, line 743, which prints `(3, 3)` instead of `(3, 1)`): neither pattern
is minus antipodal, and `(123, shadingY2FivePrinted)` is not jointly equidistributed with
`(132, shadingY2FivePrinted)`. -/
theorem shadingY2FivePrinted_erratum :
    ¬ (pat123 shadingY2FivePrinted).IsMinusAntipodalShading ∧
      ¬ (pat132 shadingY2FivePrinted).IsMinusAntipodalShading ∧
      ¬ IsJointlyEquidistributed123And132 shadingY2FivePrinted := by
  refine ⟨by decide, by decide, fun h ↦ ?_⟩
  rw [isJointlyEquidistributed123And132_iff, isJointEquidistributed_def] at h
  have h4 := h 4 1 0
  have hc := cardT_four_shadingY2FivePrinted
  rw [cardT_def, cardT_def, pat123_def, pat132_def] at hc
  omega

/-! ### Subsection 3.2: Per-block `≤ 1` swap cases (`j ∈ {9, 10, 14, 15, 16, 17}`) -/

private lemma meshOccCount_pat12_anti {n : ℕ} {S₁ S₂ : Finset (ℕ × ℕ)} (hsub : S₁ ⊆ S₂)
    (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 S₂) ≤ σ.meshCount (pat12 S₁) := by
  rw [meshOccCount_pat12_eq_card, meshOccCount_pat12_eq_card]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_occ12Finset, isOcc12_def] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun t h1 h2 hm ↦ hp.2.2 t h1 h2 (hsub hm)⟩

private lemma meshOccCount_pat21_anti {n : ℕ} {S₁ S₂ : Finset (ℕ × ℕ)} (hsub : S₁ ⊆ S₂)
    (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 S₂) ≤ σ.meshCount (pat21 S₁) := by
  rw [meshOccCount_pat21_eq_card, meshOccCount_pat21_eq_card]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_occ21Finset, isOcc21_def] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun t h1 h2 hm ↦ hp.2.2 t h1 h2 (hsub hm)⟩

private lemma consec_and_min_zero_of_no_intruder_innerX2_nine {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {a b : Fin n} (hab : a < b)
    (hno : ∀ t : Fin n, t ≠ a → t ≠ b → boxCoord {a, b} σ t ∉ innerX2 9) :
    b.val = a.val + 1 ∧ (min (σ a) (σ b)).val = 0 := by
  have hconsec : b.val = a.val + 1 := by
    by_contra hne
    let t : Fin n := ⟨a.val + 1, by omega⟩
    have hta : a < t := by change a.val < a.val + 1; omega
    have htb : t < b := by change a.val + 1 < b.val; omega
    apply hno t (ne_of_gt hta) (ne_of_lt htb)
    rw [boxCoord_pair σ hab]
    simp only [not_le_of_gt hta, htb.le, ↓reduceIte]
    split_ifs <;> decide
  refine ⟨hconsec, ?_⟩
  by_contra hne
  have hpos : 0 < (min (σ a) (σ b)).val := Nat.pos_of_ne_zero hne
  let t : Fin n := σ.symm ⟨0, by have := a.isLt; omega⟩
  have hσt : σ t = ⟨0, by have := a.isLt; omega⟩ := σ.apply_symm_apply _
  have hlt : σ t < min (σ a) (σ b) := by rw [Fin.lt_def, hσt]; exact hpos
  have hta : t ≠ a := fun h ↦ ne_of_lt (hlt.trans_le (min_le_left _ _)) (h ▸ rfl)
  have htb : t ≠ b := fun h ↦ ne_of_lt (hlt.trans_le (min_le_right _ _)) (h ▸ rfl)
  apply hno t hta htb
  rw [boxCoord_pair σ hab]
  simp only [hlt.le, ↓reduceIte]
  split_ifs <;> decide

/-- At most one occurrence of `(12, innerX2 9)` in any permutation (Theorem 3.1). -/
theorem meshOccCount_pat12_innerX2_nine_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 (innerX2 9)) ≤ 1 := by
  refine meshOccCount_pat12_le_one_of_unique fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ ?_
  rw [isOcc12_def] at h₁ h₂
  have p₁ := consec_and_min_zero_of_no_intruder_innerX2_nine h₁.1 h₁.2.2
  have p₂ := consec_and_min_zero_of_no_intruder_innerX2_nine h₂.1 h₂.2.2
  rw [min_eq_left h₁.2.1.le] at p₁
  rw [min_eq_left h₂.2.1.le] at p₂
  cases σ.injective (Fin.ext (p₁.2.trans p₂.2.symm))
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- At most one occurrence of `(21, innerX2 9)` in any permutation (Theorem 3.1). -/
theorem meshOccCount_pat21_innerX2_nine_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 (innerX2 9)) ≤ 1 := by
  refine meshOccCount_pat21_le_one_of_unique fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ ?_
  rw [isOcc21_def] at h₁ h₂
  have p₁ := consec_and_min_zero_of_no_intruder_innerX2_nine h₁.1 h₁.2.2
  have p₂ := consec_and_min_zero_of_no_intruder_innerX2_nine h₂.1 h₂.2.2
  rw [min_eq_right h₁.2.1.le] at p₁
  rw [min_eq_right h₂.2.1.le] at p₂
  cases σ.injective (Fin.ext (p₁.2.trans p₂.2.symm))
  exact ⟨Fin.ext (by omega), rfl⟩

/-- At most one occurrence of `(12, innerX2 10)` in any permutation (Theorem 3.2). -/
theorem meshOccCount_pat12_innerX2_ten_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 (innerX2 10)) ≤ 1 := by
  have hflip : horizFlip2 (innerX2 9) = innerX2 10 := by decide
  rw [← hflip, ← complement_pat21 (innerX2_le_two 9), ← meshCount_revPerm_mul]
  exact meshOccCount_pat21_innerX2_nine_le_one n (Fin.revPerm * σ)

/-- At most one occurrence of `(21, innerX2 10)` in any permutation (Theorem 3.2). -/
theorem meshOccCount_pat21_innerX2_ten_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 (innerX2 10)) ≤ 1 := by
  have hflip : horizFlip2 (innerX2 9) = innerX2 10 := by decide
  rw [← hflip, ← complement_pat12 (innerX2_le_two 9), ← meshCount_revPerm_mul]
  exact meshOccCount_pat12_innerX2_nine_le_one n (Fin.revPerm * σ)

/-- At most one occurrence of `(12, innerX2 14)` in any permutation (Theorem 3.7). -/
theorem meshOccCount_pat12_innerX2_fourteen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 (innerX2 14)) ≤ 1 := by
  have heq : innerX2 14 = innerX1 19 := by decide
  rw [heq]
  exact meshOccCount_pat12_innerX1_nineteen_le_one n σ

/-- At most one occurrence of `(21, innerX2 14)` in any permutation (Theorem 3.7). -/
theorem meshOccCount_pat21_innerX2_fourteen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 (innerX2 14)) ≤ 1 := by
  have heq : innerX2 14 = innerX1 19 := by decide
  rw [heq]
  exact meshOccCount_pat21_innerX1_nineteen_le_one n σ

/-- At most one occurrence of `(12, innerX2 15)` in any permutation (Theorem 3.8). -/
theorem meshOccCount_pat12_innerX2_fifteen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 (innerX2 15)) ≤ 1 :=
  (meshOccCount_pat12_anti (by decide : innerX2 9 ⊆ innerX2 15) σ).trans
    (meshOccCount_pat12_innerX2_nine_le_one n σ)

/-- At most one occurrence of `(21, innerX2 15)` in any permutation (Theorem 3.8). -/
theorem meshOccCount_pat21_innerX2_fifteen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 (innerX2 15)) ≤ 1 :=
  (meshOccCount_pat21_anti (by decide : innerX2 9 ⊆ innerX2 15) σ).trans
    (meshOccCount_pat21_innerX2_nine_le_one n σ)

private lemma transposeShading_innerX2_fifteen : transposeShading (innerX2 15) = innerX2 16 := by
  have h : (innerX2 15).image Prod.swap = innerX2 16 := by decide
  rw [← h]
  ext ⟨x, y⟩
  rw [mem_transposeShading, Finset.mem_image]
  exact ⟨fun hyx ↦ ⟨(y, x), hyx, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by cases heq; exact hab⟩

private lemma transposeShading_innerX2_fourteen : transposeShading (innerX2 14) = innerX2 17 := by
  have h : (innerX2 14).image Prod.swap = innerX2 17 := by decide
  rw [← h]
  ext ⟨x, y⟩
  rw [mem_transposeShading, Finset.mem_image]
  exact ⟨fun hyx ↦ ⟨(y, x), hyx, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by cases heq; exact hab⟩

/-- At most one occurrence of `(12, innerX2 16)` in any permutation (Theorem 3.9). -/
theorem meshOccCount_pat12_innerX2_sixteen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 (innerX2 16)) ≤ 1 := by
  rw [← transposeShading_innerX2_fifteen, ← inv_pat12, ← meshCount_inv_apply]
  exact meshOccCount_pat12_innerX2_fifteen_le_one n σ⁻¹

/-- At most one occurrence of `(21, innerX2 16)` in any permutation (Theorem 3.9). -/
theorem meshOccCount_pat21_innerX2_sixteen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 (innerX2 16)) ≤ 1 := by
  rw [← transposeShading_innerX2_fifteen, ← inv_pat21, ← meshCount_inv_apply]
  exact meshOccCount_pat21_innerX2_fifteen_le_one n σ⁻¹

/-- At most one occurrence of `(12, innerX2 17)` in any permutation (Theorem 3.10). -/
theorem meshOccCount_pat12_innerX2_seventeen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat12 (innerX2 17)) ≤ 1 := by
  rw [← transposeShading_innerX2_fourteen, ← inv_pat12, ← meshCount_inv_apply]
  exact meshOccCount_pat12_innerX2_fourteen_le_one n σ⁻¹

/-- At most one occurrence of `(21, innerX2 17)` in any permutation (Theorem 3.10). -/
theorem meshOccCount_pat21_innerX2_seventeen_le_one (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    σ.meshCount (pat21 (innerX2 17)) ≤ 1 := by
  rw [← transposeShading_innerX2_fourteen, ← inv_pat21, ← meshCount_inv_apply]
  exact meshOccCount_pat21_innerX2_fourteen_le_one n σ⁻¹

/-- Uniform per-block at-most-one equidistribution criterion for `liftShading B S` across
`baseX2NoCorner ⊆ B ⊆ baseX2`. -/
theorem isJointlyEquidistributed_liftShading_of_inner_occ_le_one {B S : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2)
    (h12 : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), σ.meshCount (pat12 S) ≤ 1)
    (h21 : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), σ.meshCount (pat21 S) ≤ 1) :
    IsJointlyEquidistributed123And132 (liftShading B S) :=
  isJointlyEquidistributed_liftShading_of_outerAllowed_symm hB0 hB1 fun _ π m _ c₁ c₂ ↦
    occWithOuter_symm_of_occ_le_one (OuterAllowed B S π m) (h12 _) (h21 _) c₁ c₂

/-- Uniform joint equidistribution for `liftShading B (innerX2 9)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.1 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_nine {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 9)) :=
  isJointlyEquidistributed_liftShading_of_inner_occ_le_one hB0 hB1
    meshOccCount_pat12_innerX2_nine_le_one meshOccCount_pat21_innerX2_nine_le_one

/-- Uniform joint equidistribution for `liftShading B (innerX2 10)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.2 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_ten {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 10)) :=
  isJointlyEquidistributed_liftShading_of_inner_occ_le_one hB0 hB1
    meshOccCount_pat12_innerX2_ten_le_one meshOccCount_pat21_innerX2_ten_le_one

/-- Uniform joint equidistribution for `liftShading B (innerX2 14)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.7 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_fourteen {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 14)) :=
  isJointlyEquidistributed_liftShading_of_inner_occ_le_one hB0 hB1
    meshOccCount_pat12_innerX2_fourteen_le_one meshOccCount_pat21_innerX2_fourteen_le_one

/-- Uniform joint equidistribution for `liftShading B (innerX2 15)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.8 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_fifteen {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 15)) :=
  isJointlyEquidistributed_liftShading_of_inner_occ_le_one hB0 hB1
    meshOccCount_pat12_innerX2_fifteen_le_one meshOccCount_pat21_innerX2_fifteen_le_one

/-- Uniform joint equidistribution for `liftShading B (innerX2 16)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.9 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_sixteen {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 16)) :=
  isJointlyEquidistributed_liftShading_of_inner_occ_le_one hB0 hB1
    meshOccCount_pat12_innerX2_sixteen_le_one meshOccCount_pat21_innerX2_sixteen_le_one

/-- Uniform joint equidistribution for `liftShading B (innerX2 17)` across
`baseX2NoCorner ⊆ B ⊆ baseX2` (Theorem 3.10 and Section 3 Remark). -/
theorem isJointlyEquidistributed_liftShading_innerX2_seventeen {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 17)) :=
  isJointlyEquidistributed_liftShading_of_inner_occ_le_one hB0 hB1
    meshOccCount_pat12_innerX2_seventeen_le_one meshOccCount_pat21_innerX2_seventeen_le_one

/-! ### Global at-most-one occurrence bounds for `X^(2)_{10,14..17}` and `Y^(2)_{10,14..17}` -/

private lemma not_lt_ltrMin_of_two_two_mem {n : ℕ} {S : Finset (ℕ × ℕ)} (h22 : (2, 2) ∈ S)
    {π : Equiv.Perm (Fin n)} {i₁ v₁ i₂ u₂ v₂ : Fin n} (hv₁ : v₁ ∈ blockA π i₁)
    (hv₂ : v₂ ∈ blockA π i₂) (huv₂ : u₂ < v₂)
    (h30₁ : ∀ t : Fin n, i₁ < t → π t < π i₁ → t < v₁)
    (hC₂ : ∀ t : Fin n, i₂ < t → (∃ s < i₂, π s ≤ π t) →
      (#{w ∈ ({u₂, v₂} : Finset (Fin n)) | w < t}, 2) ∉ S) :
    ¬ (i₁ < i₂) := fun hi ↦ by
  have hv₂₁ : v₂ < v₁ := h30₁ v₂ (hi.trans (mem_blockA.mp hv₂).1) ((mem_blockA.mp hv₂).2.2 i₁ hi)
  have hc2 : #{w ∈ ({u₂, v₂} : Finset (Fin n)) | w < v₁} = 2 := by
    rw [card_pair_lt huv₂]
    split_ifs with h1 h2
    · exact absurd (huv₂.trans hv₂₁) (not_lt_of_ge h1)
    · exact absurd hv₂₁ (not_lt_of_ge h2)
    · rfl
  have hnot := hC₂ v₁ ((mem_blockA.mp hv₂).1.trans hv₂₁) ⟨i₁, hi, (mem_blockA.mp hv₁).2.1.le⟩
  rw [hc2] at hnot
  exact hnot h22

private lemma standardize_blockA_pair {n : ℕ} {S : Finset (ℕ × ℕ)} {π : Equiv.Perm (Fin n)}
    {m u v : Fin n} {σ : Equiv.Perm (Fin (blockA π m).card)} (hσ : reassembleBlock π m σ = π)
    (hu : u ∈ blockA π m) (hv : v ∈ blockA π m) (huv : u < v)
    (hno : ∀ t ∈ blockA π m, t ≠ u → t ≠ v → boxCoord {u, v} π t ∉ S) :
    let A := blockA π m
    let a := (A.orderIsoOfFin rfl).symm ⟨u, hu⟩
    let b := (A.orderIsoOfFin rfl).symm ⟨v, hv⟩
    a < b ∧ (π u < π v ↔ σ a < σ b) ∧ (π v < π u ↔ σ b < σ a) ∧
      ∀ c : Fin A.card, c ≠ a → c ≠ b → boxCoord {a, b} σ c ∉ S := by
  let A := blockA π m
  let e := A.orderEmbOfFin rfl
  let ev := (A.image π).orderEmbOfFin (Finset.card_image_of_injective A π.injective)
  let a := (A.orderIsoOfFin rfl).symm ⟨u, hu⟩
  let b := (A.orderIsoOfFin rfl).symm ⟨v, hv⟩
  have hea : e a = u := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
  have heb : e b = v := congrArg Subtype.val ((A.orderIsoOfFin rfl).apply_symm_apply _)
  have hab : a < b := e.lt_iff_lt.mp (by rw [hea, heb]; exact huv)
  have hval : ∀ x : Fin A.card, π (e x) = ev (σ x) := fun x ↦
    (congrFun (congrArg DFunLike.coe hσ) (e x)).symm.trans (reassembleBlock_apply_orderEmb π m σ x)
  have himg : ({a, b} : Finset (Fin A.card)).image e = {u, v} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, ← hea, ← heb]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw.imp (congrArg e) (congrArg e),
      fun hz ↦ hz.elim (fun h ↦ ⟨a, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨b, Or.inr rfl, h.symm⟩)⟩
  refine ⟨hab, ?_, ?_, fun c hca hcb ↦ ?_⟩
  · change π u < π v ↔ σ a < σ b
    rw [show π u = π (e a) from congrArg π hea.symm,
      show π v = π (e b) from congrArg π heb.symm, hval a, hval b]
    exact ev.lt_iff_lt
  · change π v < π u ↔ σ b < σ a
    rw [show π u = π (e a) from congrArg π hea.symm,
      show π v = π (e b) from congrArg π heb.symm, hval a, hval b]
    exact ev.lt_iff_lt
  · have hbox : boxCoord {a, b} σ c = boxCoord {u, v} π (e c) := by
      rw [boxCoord_def, boxCoord_def, ← himg, Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ e.injective]
      congr 1
      · congr 1
        exact Finset.filter_congr fun _ _ ↦ e.lt_iff_lt.symm
      · congr 1
        refine Finset.filter_congr fun x _ ↦ ?_
        rw [hval x, hval c]
        exact ev.lt_iff_lt.symm
    rw [hbox]
    exact hno (e c) (Finset.orderEmbOfFin_mem A rfl c)
      (fun h ↦ hca (e.injective (h.trans hea.symm)))
      (fun h ↦ hcb (e.injective (h.trans heb.symm)))

/-- General global `≤ 1` criterion for `(123, liftShading baseX2 S)`: when `(2, 2) ∈ S` and
`(12, S)` has at most one occurrence in every permutation, `(123, liftShading baseX2 S)` has at
most one occurrence in every permutation (Theorems 3.2 and 3.7–3.10). -/
theorem meshOccCount_pat123_liftShading_baseX2_le_one {S : Finset (ℕ × ℕ)} (h22 : (2, 2) ∈ S)
    (h12 : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), σ.meshCount (pat12 S) ≤ 1)
    (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (liftShading baseX2 S)) ≤ 1 := by
  have hB0 : baseX2NoCorner ⊆ baseX2 := by decide
  have h30 : (3, 0) ∈ baseX2 := by decide
  refine meshOccCount_pat123_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rcases (isOcc123_liftShading_iff hB0 Finset.Subset.rfl π i₁ u₁ v₁).mp h₁ with
    ⟨_, hu₁, hv₁, huv₁, hπ₁, hno₁, hB₁, hC₁⟩
  rcases (isOcc123_liftShading_iff hB0 Finset.Subset.rfl π i₂ u₂ v₂).mp h₂ with
    ⟨_, hu₂, hv₂, huv₂, hπ₂, hno₂, hB₂, hC₂⟩
  have hi : i₁ = i₂ := le_antisymm
    (not_lt.mp (not_lt_ltrMin_of_two_two_mem h22 hv₂ hv₁ huv₁ (hB₂ h30) hC₁))
    (not_lt.mp (not_lt_ltrMin_of_two_two_mem h22 hv₁ hv₂ huv₂ (hB₁ h30) hC₂))
  subst hi
  obtain ⟨σ, hσ⟩ := exists_reassembleBlock_of_mem_blockFiber
    (mem_blockFiber.mpr fun _ _ ↦ rfl : π ∈ blockFiber π i₁)
  let A := blockA π i₁
  let a₁ := (A.orderIsoOfFin rfl).symm ⟨u₁, hu₁⟩
  let b₁ := (A.orderIsoOfFin rfl).symm ⟨v₁, hv₁⟩
  let a₂ := (A.orderIsoOfFin rfl).symm ⟨u₂, hu₂⟩
  let b₂ := (A.orderIsoOfFin rfl).symm ⟨v₂, hv₂⟩
  rcases standardize_blockA_pair hσ hu₁ hv₁ huv₁ hno₁ with ⟨hab₁, hord₁, _, hbox₁⟩
  rcases standardize_blockA_pair hσ hu₂ hv₂ huv₂ hno₂ with ⟨hab₂, hord₂, _, hbox₂⟩
  have hm₁ : (a₁, b₁) ∈ occ12Finset S σ :=
    mem_occ12Finset.mpr ((isOcc12_def S σ a₁ b₁).mpr ⟨hab₁, hord₁.mp hπ₁, hbox₁⟩)
  have hm₂ : (a₂, b₂) ∈ occ12Finset S σ :=
    mem_occ12Finset.mpr ((isOcc12_def S σ a₂ b₂).mpr ⟨hab₂, hord₂.mp hπ₂, hbox₂⟩)
  have hle := h12 A.card σ
  rw [meshOccCount_pat12_eq_card, Finset.card_le_one] at hle
  have hp := hle (a₁, b₁) hm₁ (a₂, b₂) hm₂
  have hu_eq : u₁ = u₂ := by
    have := congrArg (fun x ↦ ((A.orderIsoOfFin rfl x) : Fin n)) (Prod.mk.inj hp).1
    simpa [a₁, a₂] using this
  have hv_eq : v₁ = v₂ := by
    have := congrArg (fun x ↦ ((A.orderIsoOfFin rfl x) : Fin n)) (Prod.mk.inj hp).2
    simpa [b₁, b₂] using this
  exact ⟨rfl, hu_eq, hv_eq⟩

/-- General global `≤ 1` criterion for `(132, liftShading baseX2 S)`: when `(2, 2) ∈ S` and
`(21, S)` has at most one occurrence in every permutation, `(132, liftShading baseX2 S)` has at
most one occurrence in every permutation (Theorems 3.2 and 3.7–3.10). -/
theorem meshOccCount_pat132_liftShading_baseX2_le_one {S : Finset (ℕ × ℕ)} (h22 : (2, 2) ∈ S)
    (h21 : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), σ.meshCount (pat21 S) ≤ 1)
    (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 (liftShading baseX2 S)) ≤ 1 := by
  have hB0 : baseX2NoCorner ⊆ baseX2 := by decide
  have h30 : (3, 0) ∈ baseX2 := by decide
  refine meshOccCount_pat132_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rcases (isOcc132_liftShading_iff hB0 Finset.Subset.rfl π i₁ u₁ v₁).mp h₁ with
    ⟨_, hu₁, hv₁, huv₁, hπ₁, hno₁, hB₁, hC₁⟩
  rcases (isOcc132_liftShading_iff hB0 Finset.Subset.rfl π i₂ u₂ v₂).mp h₂ with
    ⟨_, hu₂, hv₂, huv₂, hπ₂, hno₂, hB₂, hC₂⟩
  have hi : i₁ = i₂ := le_antisymm
    (not_lt.mp (not_lt_ltrMin_of_two_two_mem h22 hv₂ hv₁ huv₁ (hB₂ h30) hC₁))
    (not_lt.mp (not_lt_ltrMin_of_two_two_mem h22 hv₁ hv₂ huv₂ (hB₁ h30) hC₂))
  subst hi
  obtain ⟨σ, hσ⟩ := exists_reassembleBlock_of_mem_blockFiber
    (mem_blockFiber.mpr fun _ _ ↦ rfl : π ∈ blockFiber π i₁)
  let A := blockA π i₁
  let a₁ := (A.orderIsoOfFin rfl).symm ⟨u₁, hu₁⟩
  let b₁ := (A.orderIsoOfFin rfl).symm ⟨v₁, hv₁⟩
  let a₂ := (A.orderIsoOfFin rfl).symm ⟨u₂, hu₂⟩
  let b₂ := (A.orderIsoOfFin rfl).symm ⟨v₂, hv₂⟩
  rcases standardize_blockA_pair hσ hu₁ hv₁ huv₁ hno₁ with ⟨hab₁, _, hord₁, hbox₁⟩
  rcases standardize_blockA_pair hσ hu₂ hv₂ huv₂ hno₂ with ⟨hab₂, _, hord₂, hbox₂⟩
  have hm₁ : (a₁, b₁) ∈ occ21Finset S σ :=
    mem_occ21Finset.mpr ((isOcc21_def S σ a₁ b₁).mpr ⟨hab₁, hord₁.mp hπ₁, hbox₁⟩)
  have hm₂ : (a₂, b₂) ∈ occ21Finset S σ :=
    mem_occ21Finset.mpr ((isOcc21_def S σ a₂ b₂).mpr ⟨hab₂, hord₂.mp hπ₂, hbox₂⟩)
  have hle := h21 A.card σ
  rw [meshOccCount_pat21_eq_card, Finset.card_le_one] at hle
  have hp := hle (a₁, b₁) hm₁ (a₂, b₂) hm₂
  have hu_eq : u₁ = u₂ := by
    have := congrArg (fun x ↦ ((A.orderIsoOfFin rfl x) : Fin n)) (Prod.mk.inj hp).1
    simpa [a₁, a₂] using this
  have hv_eq : v₁ = v₂ := by
    have := congrArg (fun x ↦ ((A.orderIsoOfFin rfl x) : Fin n)) (Prod.mk.inj hp).2
    simpa [b₁, b₂] using this
  exact ⟨rfl, hu_eq, hv_eq⟩

private lemma meshOccCount_shadingY2_eq_inv {n : ℕ} (j : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingY2 j)) = π⁻¹.meshCount (pat123 (shadingX2 j)) ∧
      π.meshCount (pat132 (shadingY2 j)) = π⁻¹.meshCount (pat132 (shadingX2 j)) := by
  rw [← transposeShading_shadingX2, pat123_def, pat123_def, pat132_def, pat132_def,
    ← inv_ofBoxSet_perm123 (shadingX2 j), ← inv_ofBoxSet_perm132 (shadingX2 j),
    ← meshCount_inv_apply, ← meshCount_inv_apply]
  exact ⟨rfl, rfl⟩

/-- Global at-most-one occurrence bounds for `X^(2)_{10}` and `Y^(2)_{10}` (Theorem 3.2 proof). -/
theorem meshOccCount_shadingX2_Y2_ten_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX2 10)) ≤ 1 ∧
      π.meshCount (pat132 (shadingX2 10)) ≤ 1 ∧
      π.meshCount (pat123 (shadingY2 10)) ≤ 1 ∧
      π.meshCount (pat132 (shadingY2 10)) ≤ 1 := by
  rw [(meshOccCount_shadingY2_eq_inv 10 π).1, (meshOccCount_shadingY2_eq_inv 10 π).2]
  exact ⟨meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
      meshOccCount_pat12_innerX2_ten_le_one n π,
    meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
      meshOccCount_pat21_innerX2_ten_le_one n π,
    meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
      meshOccCount_pat12_innerX2_ten_le_one n π⁻¹,
    meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
      meshOccCount_pat21_innerX2_ten_le_one n π⁻¹⟩

/-- Global at-most-one occurrence bounds for `X^(2)_j` and `Y^(2)_j` (`14 ≤ j ≤ 17`, Section 3.2
and Theorems 3.7–3.10). -/
theorem meshOccCount_shadingX2_Y2_fourteen_to_seventeen_le_one {j : ℕ}
    (hj14 : 14 ≤ j) (hj17 : j ≤ 17) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX2 j)) ≤ 1 ∧
      π.meshCount (pat132 (shadingX2 j)) ≤ 1 ∧
      π.meshCount (pat123 (shadingY2 j)) ≤ 1 ∧
      π.meshCount (pat132 (shadingY2 j)) ≤ 1 := by
  rw [(meshOccCount_shadingY2_eq_inv j π).1, (meshOccCount_shadingY2_eq_inv j π).2]
  match j with
  | 14 =>
    exact ⟨meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_fourteen_le_one n π,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_fourteen_le_one n π,
      meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_fourteen_le_one n π⁻¹,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_fourteen_le_one n π⁻¹⟩
  | 15 =>
    exact ⟨meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_fifteen_le_one n π,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_fifteen_le_one n π,
      meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_fifteen_le_one n π⁻¹,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_fifteen_le_one n π⁻¹⟩
  | 16 =>
    exact ⟨meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_sixteen_le_one n π,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_sixteen_le_one n π,
      meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_sixteen_le_one n π⁻¹,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_sixteen_le_one n π⁻¹⟩
  | 17 =>
    exact ⟨meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_seventeen_le_one n π,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_seventeen_le_one n π,
      meshOccCount_pat123_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat12_innerX2_seventeen_le_one n π⁻¹,
      meshOccCount_pat132_liftShading_baseX2_le_one (by decide)
        meshOccCount_pat21_innerX2_seventeen_le_one n π⁻¹⟩
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | _ + 18 => omega

/-! ### Theorems 3.1–3.4, 3.6–3.10, and Master Section 3 Exports -/

/-- **Theorem 3.1 (`thm-X^2_9`)**: joint equidistribution for pairs `X^(2)_9` and `Y^(2)_9`. -/
theorem thm_X2_Y2_nine :
    IsJointlyEquidistributed123And132 (shadingX2 9) ∧
      IsJointlyEquidistributed123And132 (shadingY2 9) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_nine (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.2 (`thm-X^2_10`)**: joint equidistribution for pairs `X^(2)_{10}` and
`Y^(2)_{10}`. -/
theorem thm_X2_Y2_ten :
    IsJointlyEquidistributed123And132 (shadingX2 10) ∧
      IsJointlyEquidistributed123And132 (shadingY2 10) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_ten (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.3**: joint equidistribution for pairs `X^(2)_{11}` and `Y^(2)_{11}`. -/
theorem thm_X2_Y2_eleven :
    IsJointlyEquidistributed123And132 (shadingX2 11) ∧
      IsJointlyEquidistributed123And132 (shadingY2 11) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_eleven (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.4**: joint equidistribution for pairs `X^(2)_{12}` and `Y^(2)_{12}`. -/
theorem thm_X2_Y2_twelve :
    IsJointlyEquidistributed123And132 (shadingX2 12) ∧
      IsJointlyEquidistributed123And132 (shadingY2 12) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_twelve (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.6 (`thm-box-X_2`)**: joint equidistribution for pairs `X^(2)_{13}` and
`Y^(2)_{13}`. -/
theorem thm_box_X2 :
    IsJointlyEquidistributed123And132 (shadingX2 13) ∧
      IsJointlyEquidistributed123And132 (shadingY2 13) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_thirteen (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.7**: joint equidistribution for pairs `X^(2)_{14}` and `Y^(2)_{14}`. -/
theorem thm_X2_Y2_fourteen :
    IsJointlyEquidistributed123And132 (shadingX2 14) ∧
      IsJointlyEquidistributed123And132 (shadingY2 14) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_fourteen (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.8**: joint equidistribution for pairs `X^(2)_{15}` and `Y^(2)_{15}`. -/
theorem thm_X2_Y2_fifteen :
    IsJointlyEquidistributed123And132 (shadingX2 15) ∧
      IsJointlyEquidistributed123And132 (shadingY2 15) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_fifteen (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.9**: joint equidistribution for pairs `X^(2)_{16}` and `Y^(2)_{16}`. -/
theorem thm_X2_Y2_sixteen :
    IsJointlyEquidistributed123And132 (shadingX2 16) ∧
      IsJointlyEquidistributed123And132 (shadingY2 16) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_sixteen (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

/-- **Theorem 3.10**: joint equidistribution for pairs `X^(2)_{17}` and `Y^(2)_{17}`. -/
theorem thm_X2_Y2_seventeen :
    IsJointlyEquidistributed123And132 (shadingX2 17) ∧
      IsJointlyEquidistributed123And132 (shadingY2 17) :=
  let h := isJointlyEquidistributed_liftShading_innerX2_seventeen (by decide) Finset.Subset.rfl
  ⟨h, isJointlyEquidistributed_shadingY2_of_X2 h⟩

private lemma isJointlyEquidistributed_liftShading_innerX2_all {B : Finset (ℕ × ℕ)}
    (hB0 : baseX2NoCorner ⊆ B) (hB1 : B ⊆ baseX2) {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    IsJointlyEquidistributed123And132 (liftShading B (innerX2 j)) := by
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    exact isJointlyEquidistributed_liftShading_of_horizSymm2 hB0 hB1
      (innerX2_isHorizSymm2_one_to_eight hj1 (by omega))
  | 9 => exact isJointlyEquidistributed_liftShading_innerX2_nine hB0 hB1
  | 10 => exact isJointlyEquidistributed_liftShading_innerX2_ten hB0 hB1
  | 11 => exact isJointlyEquidistributed_liftShading_innerX2_eleven hB0 hB1
  | 12 => exact isJointlyEquidistributed_liftShading_innerX2_twelve hB0 hB1
  | 13 => exact isJointlyEquidistributed_liftShading_innerX2_thirteen hB0 hB1
  | 14 => exact isJointlyEquidistributed_liftShading_innerX2_fourteen hB0 hB1
  | 15 => exact isJointlyEquidistributed_liftShading_innerX2_fifteen hB0 hB1
  | 16 => exact isJointlyEquidistributed_liftShading_innerX2_sixteen hB0 hB1
  | 17 => exact isJointlyEquidistributed_liftShading_innerX2_seventeen hB0 hB1
  | 0 | _ + 18 => omega

/-- Master Section 3 export: every `X^(2)_j` (`1 ≤ j ≤ 17`) is jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingX2 {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    IsJointlyEquidistributed123And132 (shadingX2 j) :=
  isJointlyEquidistributed_liftShading_innerX2_all (by decide) Finset.Subset.rfl hj1 hj17

/-- Master Section 3 export: every `Y^(2)_j` (`1 ≤ j ≤ 17`, with repaired `Y^(2)_5`) is jointly
equidistributed. -/
theorem isJointlyEquidistributed_shadingY2 {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    IsJointlyEquidistributed123And132 (shadingY2 j) :=
  isJointlyEquidistributed_shadingY2_of_X2 (isJointlyEquidistributed_shadingX2 hj1 hj17)

/-- Master Section 3 Remark export: every corner-free `shadingX2NoCorner j` (`1 ≤ j ≤ 17`) is
jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingX2NoCorner {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    IsJointlyEquidistributed123And132 (shadingX2NoCorner j) :=
  isJointlyEquidistributed_liftShading_innerX2_all Finset.Subset.rfl (by decide) hj1 hj17

/-- Master Section 3 Remark export: every corner-free `shadingY2NoCorner j` (`1 ≤ j ≤ 17`) is
jointly equidistributed. -/
theorem isJointlyEquidistributed_shadingY2NoCorner {j : ℕ} (hj1 : 1 ≤ j) (hj17 : j ≤ 17) :
    IsJointlyEquidistributed123And132 (shadingY2NoCorner j) :=
  isJointlyEquidistributed_shadingY2NoCorner_of_X2NoCorner
    (isJointlyEquidistributed_shadingX2NoCorner hj1 hj17)

end Papers.arxiv_2506_23148
