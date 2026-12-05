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

/-!
# Separation Set, Separation Dimension, and Substantiality of Carpet Partitions

Characterization of the separation set of the canonical level-$k$ partition
`sierpinskiCarpetTiling k` of `sierpinskiCarpetEuc`: membership characterization, containment in
internal $3^{-k}$-grid lines, containment of shared cell boundaries, Hausdorff Ahlfors
$1$-regularity and separation dimension $1$ for every $k \ge 1$, edge-adjacent interface
substantiality with radius $\frac{1}{2} 3^{-(k+1)}$, and the corner-adjacency counterexample
showing failure of literal interface substantiality in `IsGeomRegularPartition` for $k \ge 1$.

## Main declarations

- **Separation set characterization**:
  `Papers.arxiv_2501_00892.mem_separationSet_sierpinskiCarpetTiling_iff`,
  `Papers.arxiv_2501_00892.separationSet_sierpinskiCarpetTiling_subset_grid`,
  `Papers.arxiv_2501_00892.segment_subset_separationSet_sierpinskiCarpetTiling`.
- **Ahlfors $1$-regularity and separation dimension**:
  `Papers.arxiv_2501_00892.isHausdorffAhlforsRegular_separationSet_sierpinskiCarpetTiling`,
  `Papers.arxiv_2501_00892.separationDim_sierpinskiCarpetTiling`.
- **Interface substantiality and corner-adjacency counterexample**:
  `Papers.arxiv_2501_00892.sierpinskiCarpetTile_edgeAdjacent_substantial`,
  `Papers.arxiv_2501_00892.sierpinskiCarpetTiling_edgeAdjacent_substantial`,
  `Papers.arxiv_2501_00892.not_isGeomRegularPartition_sierpinskiCarpetTiling`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  Section 3, separation set $S(\mathcal{T}_k)$, separation dimension $d_s = 1$, and interface
  substantiality for the canonical level-$k$ partitions of the Sierpiński carpet.

## Formalization Notes

- For $k \ge 1$, corner-adjacent tiles in `sierpinskiCarpetTiling k` share only a single corner
  point $(1/3, 1/3)$ and fail literal interface substantiality in `IsGeomRegularPartition`
  (`not_isGeomRegularPartition_sierpinskiCarpetTiling`); edge-adjacent tiles (equivalently,
  tiles with nontrivial intersection) satisfy the sharp radius-$\frac{1}{2} 3^{-(k+1)}$
  substantiality bound (`sierpinskiCarpetTiling_edgeAdjacent_substantial`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_00892

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

private noncomputable def pt (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
@[simp] private lemma pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] private lemma pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

/-! ### Separation Set, Separation Dimension `1`, and Edge-Adjacent Substantiality -/

section SeparationSetAndSubstantiality

/-- A point lies in the separation set of `sierpinskiCarpetTiling k` if and only if it belongs
to two distinct admissible level-`k` tiles. -/
theorem mem_separationSet_sierpinskiCarpetTiling_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ↔
      ∃ a₁ b₁ a₂ b₂ : ℕ, IsAdmissibleCarpetCell k a₁ b₁ ∧ IsAdmissibleCarpetCell k a₂ b₂ ∧
        (a₁, b₁) ≠ (a₂, b₂) ∧
        x ∈ sierpinskiCarpetTile k a₁ b₁ ∩ sierpinskiCarpetTile k a₂ b₂ := by
  rw [mem_separationSet_iff]; refine ⟨fun ⟨hx_c, hnot⟩ ↦ ?_, ?_⟩
  · have hx_union : x ∈ ⋃₀ sierpinskiCarpetTiling k :=
      (isTilePartition_sierpinskiCarpetTiling k).sUnion_eq ▸ hx_c
    obtain ⟨t₁, ht₁, hxt₁⟩ := mem_sUnion.mp hx_union
    obtain ⟨a₁, b₁, hadm₁, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht₁
    have hnot₁ := hnot _ (sierpinskiCarpetTile_mem_sierpinskiCarpetTiling hadm₁)
    have hex : ¬ ∀ a₂ b₂, IsAdmissibleCarpetCell k a₂ b₂ →
        x ∈ sierpinskiCarpetTile k a₂ b₂ → a₂ = a₁ ∧ b₂ = b₁ :=
      fun h ↦ hnot₁ ((mem_relInterior_sierpinskiCarpetTile_iff hxt₁).mpr h)
    push Not at hex; obtain ⟨a₂, b₂, hadm₂, hxt₂, hne⟩ := hex
    exact ⟨a₁, b₁, a₂, b₂, hadm₁, hadm₂,
      fun h ↦ hne (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm, hxt₁, hxt₂⟩
  · rintro ⟨a₁, b₁, a₂, b₂, hadm₁, hadm₂, hne, hxt₁, hxt₂⟩
    refine ⟨sierpinskiCarpetTile_subset k a₁ b₁ hxt₁, fun t ht hrel ↦ ?_⟩
    obtain ⟨a, b, _, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht
    have huniq := (mem_relInterior_sierpinskiCarpetTile_iff (relInterior_subset _ _ hrel)).mp hrel
    have h1 := huniq a₁ b₁ hadm₁ hxt₁; have h2 := huniq a₂ b₂ hadm₂ hxt₂
    exact hne (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))

private lemma carpetCell_inter_coord_cases {k a₁ a₂ : ℕ} {v : ℝ}
    (h₁ : (a₁ : ℝ) / 3 ^ k ≤ v ∧ v ≤ ((a₁ + 1 : ℕ) : ℝ) / 3 ^ k)
    (h₂ : (a₂ : ℝ) / 3 ^ k ≤ v ∧ v ≤ ((a₂ + 1 : ℕ) : ℝ) / 3 ^ k) :
    a₁ = a₂ ∨ (a₂ = a₁ + 1 ∧ v = ((a₁ + 1 : ℕ) : ℝ) / 3 ^ k) ∨
      (a₁ = a₂ + 1 ∧ v = ((a₂ + 1 : ℕ) : ℝ) / 3 ^ k) := by
  have hpow : (0 : ℝ) < 3 ^ k := by positivity
  have h12 : a₁ ≤ a₂ + 1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right hpow).mp (h₁.1.trans h₂.2)
  have h21 : a₂ ≤ a₁ + 1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right hpow).mp (h₂.1.trans h₁.2)
  rcases Nat.lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact .inr (.inl ⟨by omega,
      le_antisymm h₁.2 (by simpa [show a₂ = a₁ + 1 by omega] using h₂.1)⟩)
  · exact .inl rfl
  · exact .inr (.inr ⟨by omega,
      le_antisymm h₂.2 (by simpa [show a₁ = a₂ + 1 by omega] using h₁.1)⟩)

/-- For every level `k : ℕ`, the separation set of `sierpinskiCarpetTiling k` is contained in
the union of the internal $3^{-k}$-grid lines intersected with `sierpinskiCarpetEuc`. -/
theorem separationSet_sierpinskiCarpetTiling_subset_grid (k : ℕ) :
    separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ⊆ {x ∈ sierpinskiCarpetEuc |
        ∃ c : ℕ, 1 ≤ c ∧ c < 3 ^ k ∧ (x 0 = (c : ℝ) / 3 ^ k ∨ x 1 = (c : ℝ) / 3 ^ k)} := by
  intro x hx; obtain ⟨a₁, b₁, a₂, b₂, hadm₁, hadm₂, hne, hxt₁, hxt₂⟩ :=
    mem_separationSet_sierpinskiCarpetTiling_iff.mp hx
  have hc₁ := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hxt₁).2
  have hc₂ := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hxt₂).2
  rw [(by simp : (complexEuclideanEquiv.symm x).re = x 0),
    (by simp : (complexEuclideanEquiv.symm x).im = x 1)] at hc₁ hc₂
  refine ⟨sierpinskiCarpetTile_subset k a₁ b₁ hxt₁, ?_⟩
  rcases carpetCell_inter_coord_cases hc₁.1 hc₂.1 with ha | ⟨ha, hxeq⟩ | ⟨ha, hxeq⟩
  · rcases carpetCell_inter_coord_cases hc₁.2 hc₂.2 with hb | ⟨hb, hyeq⟩ | ⟨hb, hyeq⟩
    · exact absurd (Prod.ext ha hb) hne
    · exact ⟨b₁ + 1, by omega, hb ▸ hadm₂.2.1, .inr (by simpa using hyeq)⟩
    · exact ⟨b₂ + 1, by omega, hb ▸ hadm₁.2.1, .inr (by simpa using hyeq)⟩
  · exact ⟨a₁ + 1, by omega, ha ▸ hadm₂.1, .inl (by simpa using hxeq)⟩
  · exact ⟨a₂ + 1, by omega, ha ▸ hadm₁.1, .inl (by simpa using hxeq)⟩

/-- For any two distinct admissible level-`k` cells, the Euclidean image of their intersection
is contained in the separation set of `sierpinskiCarpetTiling k`. -/
theorem segment_subset_separationSet_sierpinskiCarpetTiling {k a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsAdmissibleCarpetCell k a₁ b₁) (h₂ : IsAdmissibleCarpetCell k a₂ b₂)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    complexEuclideanEquiv '' (carpetCell k a₁ b₁ ∩ carpetCell k a₂ b₂) ⊆
      separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) := by
  rintro x ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
  have hz₁' := mem_carpetCell_iff.mp hz₁; have hz₂' := mem_carpetCell_iff.mp hz₂
  have hz_front : z ∈ frontier (carpetCell k a₁ b₁) := by
    rw [frontier_carpetCell_eq]
    rcases carpetCell_inter_coord_cases hz₁'.1 hz₂'.1 with ha | ⟨_, hzeq⟩ | ⟨ha, hzeq⟩
    · rcases carpetCell_inter_coord_cases hz₁'.2 hz₂'.2 with hb | ⟨_, hzim⟩ | ⟨hb, hzim⟩
      · exact absurd (Prod.ext ha hb) hne
      · exact .inr (mem_reProdIm.mpr ⟨mem_Icc.mpr hz₁'.1, .inr (by simpa using hzim)⟩)
      · exact .inr (mem_reProdIm.mpr ⟨mem_Icc.mpr hz₁'.1, .inl (by simpa [hb] using hzim)⟩)
    · exact .inl (mem_reProdIm.mpr ⟨.inr (by simpa using hzeq), mem_Icc.mpr hz₁'.2⟩)
    · exact .inl (mem_reProdIm.mpr ⟨.inl (by simpa [ha] using hzeq), mem_Icc.mpr hz₁'.2⟩)
  have hz_c := frontier_carpetCell_subset_sierpinskiCarpet h₁ hz_front
  rw [mem_separationSet_sierpinskiCarpetTiling_iff]; exact ⟨a₁, b₁, a₂, b₂, h₁, h₂, hne,
    mem_sierpinskiCarpetTile_iff.mpr
      ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hz_c, by simpa using hz₁⟩,
    mem_sierpinskiCarpetTile_iff.mpr
      ⟨complexEuclideanEquiv_mem_sierpinskiCarpetEuc_iff.mpr hz_c, by simpa using hz₂⟩⟩

private lemma div_pow_mod_three_eq_one_imp_succ_eq {x m : ℕ}
    (hx : (x / 3 ^ m) % 3 = 1) : (x + 1) / 3 ^ (m + 1) = x / 3 ^ (m + 1) := by
  have h1 := Nat.div_add_mod x (3 ^ m); have h2 := Nat.mod_lt x (by positivity : 0 < 3 ^ m)
  have h3 := Nat.div_add_mod (x / 3 ^ m) 3
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hlt : (x + 1) / 3 ^ m < x / 3 ^ m + 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by calc x + 1 < 3 ^ m * (x / 3 ^ m) + 2 * 3 ^ m := by omega
          _ = (x / 3 ^ m + 2) * 3 ^ m := by ring)
  have hge : x / 3 ^ m ≤ (x + 1) / 3 ^ m := Nat.div_le_div_right (Nat.le_succ x)
  omega

private lemma succ_div_pow_mod_three_eq_one_imp_eq {x m : ℕ}
    (hx : ((x + 1) / 3 ^ m) % 3 = 1) : (x + 1) / 3 ^ (m + 1) = x / 3 ^ (m + 1) := by
  have h1 := Nat.div_add_mod (x + 1) (3 ^ m)
  have h2 := Nat.mod_lt (x + 1) (by positivity : 0 < 3 ^ m)
  have h3 := Nat.div_add_mod ((x + 1) / 3 ^ m) 3
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have hle : x / 3 ^ m ≤ (x + 1) / 3 ^ m := Nat.div_le_div_right (Nat.le_succ x)
  have hgt : (x + 1) / 3 ^ m ≤ x / 3 ^ m + 1 := by
    rcases le_or_gt 1 ((x + 1) / 3 ^ m) with hpos | h0
    · have := (Nat.le_div_iff_mul_le (by positivity)).mpr
        (calc ((x + 1) / 3 ^ m - 1) * 3 ^ m = 3 ^ m * ((x + 1) / 3 ^ m) - 3 ^ m := by
                rw [Nat.sub_mul, one_mul, mul_comm]
          _ ≤ x := by omega)
      omega
    · omega
  omega

private lemma div_pow_eq_of_succ_eq {x m n : ℕ}
    (heq : (x + 1) / 3 ^ (m + 1) = x / 3 ^ (m + 1)) (hmn : m < n) :
    (x + 1) / 3 ^ n = x / 3 ^ n := by
  rw [show n = (m + 1) + (n - (m + 1)) by omega, pow_add, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, heq]

private lemma not_admissible_witness {k a b : ℕ} (ha : a < 3 ^ k) (hb : b < 3 ^ k)
    (h : ¬ IsAdmissibleCarpetCell k a b) :
    ∃ m < k, (a / 3 ^ m) % 3 = 1 ∧ (b / 3 ^ m) % 3 = 1 := by
  by_contra! hc
  exact h (isAdmissibleCarpetCell_iff.mpr ⟨ha, hb, fun m hm ⟨h1, h2⟩ ↦ hc m hm h1 h2⟩)

private lemma admissible_corner_bridge_one {k a b : ℕ}
    (h00 : IsAdmissibleCarpetCell k a b) (h11 : IsAdmissibleCarpetCell k (a + 1) (b + 1)) :
    IsAdmissibleCarpetCell k (a + 1) b ∨ IsAdmissibleCarpetCell k a (b + 1) := by
  by_contra! hnot
  obtain ⟨m, hmk, ham, hbm⟩ := not_admissible_witness h11.1 h00.2.1 hnot.1
  obtain ⟨n, hnk, han, hbn⟩ := not_admissible_witness h00.1 h11.2.1 hnot.2
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact h00.2.2 n hnk
      ⟨han, div_pow_eq_of_succ_eq (div_pow_mod_three_eq_one_imp_succ_eq hbm) hmn ▸ hbn⟩
  · exact h11.2.2 m hmk ⟨ham, hbn⟩
  · exact h00.2.2 m hmk
      ⟨div_pow_eq_of_succ_eq (div_pow_mod_three_eq_one_imp_succ_eq han) hnm ▸ ham, hbm⟩

private lemma admissible_corner_bridge_two {k a b : ℕ}
    (h10 : IsAdmissibleCarpetCell k (a + 1) b) (h01 : IsAdmissibleCarpetCell k a (b + 1)) :
    IsAdmissibleCarpetCell k a b ∨ IsAdmissibleCarpetCell k (a + 1) (b + 1) := by
  by_contra! hnot
  obtain ⟨m, hmk, ham, hbm⟩ := not_admissible_witness h01.1 h10.2.1 hnot.1
  obtain ⟨n, hnk, han, hbn⟩ := not_admissible_witness h10.1 h01.2.1 hnot.2
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact h01.2.2 n hnk
      ⟨div_pow_eq_of_succ_eq (div_pow_mod_three_eq_one_imp_succ_eq ham) hmn ▸ han, hbn⟩
  · exact h01.2.2 m hmk ⟨ham, hbn⟩
  · exact h10.2.2 m hmk
      ⟨(div_pow_eq_of_succ_eq (succ_div_pow_mod_three_eq_one_imp_eq han) hnm).symm ▸ ham, hbm⟩

private lemma corner_mem_carpetCell {k a₀ b₀ a b : ℕ} {z : ℂ}
    (hxa : z.re = ((a₀ + 1 : ℕ) : ℝ) / 3 ^ k) (hyb : z.im = ((b₀ + 1 : ℕ) : ℝ) / 3 ^ k)
    (ha : a = a₀ ∨ a = a₀ + 1) (hb : b = b₀ ∨ b = b₀ + 1) : z ∈ carpetCell k a b := by
  have hc {c₀ c : ℕ} (h : c = c₀ ∨ c = c₀ + 1) :
      (c : ℝ) / 3 ^ k ≤ ((c₀ + 1 : ℕ) : ℝ) / 3 ^ k ∧
      ((c₀ + 1 : ℕ) : ℝ) / 3 ^ k ≤ ((c + 1 : ℕ) : ℝ) / 3 ^ k := by
    rcases h with rfl | rfl <;> exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (by omega))
      (by positivity), div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)⟩
  exact mem_carpetCell_iff.mpr ⟨hxa ▸ hc ha, hyb ▸ hc hb⟩

private lemma exists_edgeAdjacent_of_separationSet {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k)) :
    ∃ a₁ b₁ a₂ b₂ : ℕ, IsAdmissibleCarpetCell k a₁ b₁ ∧ IsAdmissibleCarpetCell k a₂ b₂ ∧
      ((a₂ = a₁ + 1 ∧ b₂ = b₁) ∨ (a₂ = a₁ ∧ b₂ = b₁ + 1)) ∧
      complexEuclideanEquiv.symm x ∈ carpetCell k a₁ b₁ ∩ carpetCell k a₂ b₂ := by
  obtain ⟨a₁, b₁, a₂, b₂, hadm₁, hadm₂, hne, hxt₁, hxt₂⟩ :=
    mem_separationSet_sierpinskiCarpetTiling_iff.mp hx
  wlog ha_le : a₁ ≤ a₂ generalizing a₁ b₁ a₂ b₂
  · exact this a₂ b₂ a₁ b₁ hadm₂ hadm₁ (fun h ↦ hne h.symm) hxt₂ hxt₁ (le_of_not_ge ha_le)
  have hz₁ := (mem_sierpinskiCarpetTile_iff.mp hxt₁).2
  have hz₂ := (mem_sierpinskiCarpetTile_iff.mp hxt₂).2
  have hc₁ := mem_carpetCell_iff.mp hz₁; have hc₂ := mem_carpetCell_iff.mp hz₂
  rcases carpetCell_inter_coord_cases hc₁.1 hc₂.1 with ha | ⟨ha, hre⟩ | ⟨ha, _⟩
  · rcases carpetCell_inter_coord_cases hc₁.2 hc₂.2 with hb | ⟨hb, _⟩ | ⟨hb, _⟩
    · exact absurd (Prod.ext ha hb) hne
    · rw [← ha, hb] at hadm₂ hz₂
      exact ⟨a₁, b₁, a₁, b₁ + 1, hadm₁, hadm₂, .inr ⟨rfl, rfl⟩, hz₁, hz₂⟩
    · rw [← ha] at hadm₂ hz₂; rw [hb] at hadm₁ hz₁
      exact ⟨a₁, b₂, a₁, b₂ + 1, hadm₂, hadm₁, .inr ⟨rfl, rfl⟩, hz₂, hz₁⟩
  · rw [ha] at hadm₂ hz₂ hc₂
    rcases carpetCell_inter_coord_cases hc₁.2 hc₂.2 with hb | ⟨hb, him⟩ | ⟨hb, him⟩
    · rw [← hb] at hadm₂ hz₂
      exact ⟨a₁, b₁, a₁ + 1, b₁, hadm₁, hadm₂, .inl ⟨rfl, rfl⟩, hz₁, hz₂⟩
    · rw [hb] at hadm₂ hz₂; rcases admissible_corner_bridge_one hadm₁ hadm₂ with hadm10 | hadm01
      · exact ⟨a₁, b₁, a₁ + 1, b₁, hadm₁, hadm10, .inl ⟨rfl, rfl⟩, hz₁,
          corner_mem_carpetCell hre him (.inr rfl) (.inl rfl)⟩
      · exact ⟨a₁, b₁, a₁, b₁ + 1, hadm₁, hadm01, .inr ⟨rfl, rfl⟩, hz₁,
          corner_mem_carpetCell hre him (.inl rfl) (.inr rfl)⟩
    · rw [hb] at hadm₁ hz₁; rcases admissible_corner_bridge_two hadm₂ hadm₁ with hadm00 | hadm11
      · exact ⟨a₁, b₂, a₁ + 1, b₂, hadm00, hadm₂, .inl ⟨rfl, rfl⟩,
          corner_mem_carpetCell hre him (.inl rfl) (.inl rfl), hz₂⟩
      · exact ⟨a₁ + 1, b₂, a₁ + 1, b₂ + 1, hadm₂, hadm11, .inr ⟨rfl, rfl⟩, hz₂,
          corner_mem_carpetCell hre him (.inr rfl) (.inr rfl)⟩
  · omega

private noncomputable def swapEuc (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  complexEuclideanEquiv (pt (x 1) (x 0))

private lemma swapEuc_involutive : Function.Involutive swapEuc := fun x ↦ by
  apply complexEuclideanEquiv.symm.injective; apply Complex.ext <;> simp [swapEuc]

private lemma swapEuc_dist (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (swapEuc x) (swapEuc y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [swapEuc, complexEuclideanEquiv_apply_zero, complexEuclideanEquiv_apply_one,
    pt_re, pt_im, Real.dist_eq]
  rw [add_comm]

private lemma swapC_mem_sierpinskiCarpet_iff {z : ℂ} :
    pt z.im z.re ∈ sierpinskiCarpet ↔ z ∈ sierpinskiCarpet := by
  have hh (k : ℕ) (w : ℂ) : w ∈ sierpinskiHole k → pt w.im w.re ∈ sierpinskiHole k :=
    fun ⟨a, b, h1, h2, h3, h4⟩ ↦ ⟨b, a, by simpa using h3, by simpa using h4,
      by simpa using h1, by simpa using h2⟩
  simp only [mem_sierpinskiCarpet_iff_re_im_and_notMem, pt_re, pt_im,
    show ∀ k, pt z.im z.re ∈ sierpinskiHole k ↔ z ∈ sierpinskiHole k from fun k ↦
      ⟨fun h ↦ by simpa [pt] using hh k _ h, hh k z⟩]; tauto

private lemma swapEuc_mem_tile_iff {k a b : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    swapEuc x ∈ sierpinskiCarpetTile k b a ↔ x ∈ sierpinskiCarpetTile k a b := by
  have h1 : (complexEuclideanEquiv.symm x ∈ sierpinskiCarpet) ↔
      (pt (x 1) (x 0) ∈ sierpinskiCarpet) := by
    have hpt : pt (x 1) (x 0) =
        pt (complexEuclideanEquiv.symm x).im (complexEuclideanEquiv.symm x).re := by simp
    rw [hpt, swapC_mem_sierpinskiCarpet_iff]
  simp only [mem_sierpinskiCarpetTile_iff, mem_sierpinskiCarpetEuc_iff, mem_carpetCell_iff,
    swapEuc, complexEuclideanEquiv.symm_apply_apply, pt_re, pt_im, ← h1]
  rw [(by simp : (complexEuclideanEquiv.symm x).re = x 0),
    (by simp : (complexEuclideanEquiv.symm x).im = x 1)]
  tauto

private lemma isAdmissibleCarpetCell_swap_iff {k a b : ℕ} :
    IsAdmissibleCarpetCell k b a ↔ IsAdmissibleCarpetCell k a b := by
  simp only [isAdmissibleCarpetCell_iff]; tauto

private lemma swapEuc_mem_separationSet_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    swapEuc x ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ↔
      x ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) := by
  have hmp (y : EuclideanSpace ℝ (Fin 2)) :
      y ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) →
      swapEuc y ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) := by
    rw [mem_separationSet_sierpinskiCarpetTiling_iff, mem_separationSet_sierpinskiCarpetTiling_iff]
    exact fun ⟨a₁, b₁, a₂, b₂, h1, h2, hne, hy1, hy2⟩ ↦ ⟨b₁, a₁, b₂, a₂,
      isAdmissibleCarpetCell_swap_iff.mpr h1, isAdmissibleCarpetCell_swap_iff.mpr h2,
      fun h ↦ hne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl),
      swapEuc_mem_tile_iff.mpr hy1, swapEuc_mem_tile_iff.mpr hy2⟩
  exact ⟨fun h ↦ swapEuc_involutive x ▸ hmp (swapEuc x) h, hmp x⟩

private noncomputable def vertSeg (k a b : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  complexEuclideanEquiv (pt (((a + 1 : ℕ) : ℝ) / 3 ^ k) ((b : ℝ) / 3 ^ k + t))

private lemma isometry_vertSeg (k a b : ℕ) : Isometry (vertSeg k a b) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  dsimp [vertSeg]; rw [complexEuclideanEquiv.dist_eq, dist_eq_norm,
    show pt (((a + 1 : ℕ) : ℝ) / 3 ^ k) ((b : ℝ) / 3 ^ k + t₁) -
      pt (((a + 1 : ℕ) : ℝ) / 3 ^ k) ((b : ℝ) / 3 ^ k + t₂) = ((t₁ - t₂ : ℝ) : ℂ) * I by
      dsimp [pt]; push_cast; ring,
    norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, Real.dist_eq]

private lemma vertSeg_image_Icc_eq (k a b : ℕ) :
    vertSeg k a b '' Icc (0 : ℝ) ((3 : ℝ) ^ (-(k : ℤ))) =
      complexEuclideanEquiv '' (carpetCell k a b ∩ carpetCell k (a + 1) b) := by
  have hs : (3 : ℝ) ^ (-(k : ℤ)) = 1 / 3 ^ k := by rw [zpow_neg, zpow_natCast, one_div]
  have hpow : (0 : ℝ) < 3 ^ k := by positivity
  ext x; simp only [mem_image, mem_inter_iff, mem_Icc, vertSeg]
  refine ⟨fun ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ ↦ ⟨_, ⟨?_, ?_⟩, ht_eq⟩, fun ⟨z, ⟨hz1, hz2⟩, hz_eq⟩ ↦ ?_⟩
  · rw [mem_carpetCell_iff, pt_re, pt_im]
    exact ⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hpow.le, le_rfl⟩,
      by linarith, by push_cast; linarith [hs ▸ ht1, add_div (b : ℝ) 1 (3 ^ k)]⟩
  · rw [mem_carpetCell_iff, pt_re, pt_im]
    exact ⟨⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (a + 1)) hpow.le⟩,
      by linarith, by push_cast; linarith [hs ▸ ht1, add_div (b : ℝ) 1 (3 ^ k)]⟩
  · rw [mem_carpetCell_iff] at hz1 hz2
    have hre : z.re = ((a + 1 : ℕ) : ℝ) / 3 ^ k := le_antisymm hz1.1.2 (by simpa using hz2.1.1)
    refine ⟨z.im - (b : ℝ) / 3 ^ k, ⟨sub_nonneg.mpr hz1.2.1, ?_⟩, ?_⟩
    · rw [hs]; linarith [hz1.2.2,
        show ((b + 1 : ℕ) : ℝ) / 3 ^ k = (b : ℝ) / 3 ^ k + 1 / 3 ^ k by push_cast; ring]
    · rw [← hz_eq]; exact congrArg complexEuclideanEquiv (Complex.ext (by simp [hre]) (by simp))

/-- For every level `k ≥ 1`, the separation set of `sierpinskiCarpetTiling k` is Hausdorff
Ahlfors `1`-regular. -/
theorem isHausdorffAhlforsRegular_separationSet_sierpinskiCarpetTiling {k : ℕ} (hk : 1 ≤ k) :
    IsHausdorffAhlforsRegular 1
      (separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k)) := by
  classical
  let s : ℝ := (3 : ℝ) ^ (-(k : ℤ)); have hs_pos : 0 < s := by positivity
  let S := separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k)
  let isAdmEdge : Fin (3 ^ k) × Fin (3 ^ k) × Bool → Prop
    | (a, b, false) => IsAdmissibleCarpetCell k a.1 b.1 ∧ IsAdmissibleCarpetCell k (a.1 + 1) b.1
    | (a, b, true) => IsAdmissibleCarpetCell k a.1 b.1 ∧ IsAdmissibleCarpetCell k a.1 (b.1 + 1)
  let edgeMap : Fin (3 ^ k) × Fin (3 ^ k) × Bool → ℝ → EuclideanSpace ℝ (Fin 2)
    | (a, b, false) => vertSeg k a.1 b.1
    | (a, b, true) => swapEuc ∘ vertSeg k b.1 a.1
  let E := {e : Fin (3 ^ k) × Fin (3 ^ k) × Bool // isAdmEdge e}
  have hisom (e : E) : Isometry (edgeMap e.1) := by
    rcases e with ⟨⟨a, b, false | true⟩, _⟩
    · exact isometry_vertSeg k a.1 b.1
    · refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_; dsimp [edgeMap]
      rw [swapEuc_dist, (isometry_vertSeg k b.1 a.1).dist_eq]
  have hS_eq : S = ⋃ e : E, edgeMap e.1 '' Icc 0 s := by
    ext x; rw [mem_iUnion]; refine ⟨fun hx ↦ ?_, fun ⟨⟨⟨a, b, hfl⟩, he_adm⟩, hx⟩ ↦ ?_⟩
    · obtain ⟨a₁, b₁, a₂, b₂, hadm₁, hadm₂, hadj, hz₁, hz₂⟩ :=
        exists_edgeAdjacent_of_separationSet hx
      rcases hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] at hadm₂ hz₂
      · exact ⟨⟨(⟨a₁, hadm₁.1⟩, ⟨b₁, hadm₁.2.1⟩, false), hadm₁, hadm₂⟩,
          (vertSeg_image_Icc_eq k a₁ b₁).symm ▸
            ⟨complexEuclideanEquiv.symm x, ⟨hz₁, hz₂⟩, complexEuclideanEquiv.apply_symm_apply x⟩⟩
      · refine ⟨⟨(⟨a₁, hadm₁.1⟩, ⟨b₁, hadm₁.2.1⟩, true), hadm₁, hadm₂⟩, ?_⟩
        rw [image_comp]; refine ⟨swapEuc x, (vertSeg_image_Icc_eq k b₁ a₁).symm ▸
          ⟨pt (complexEuclideanEquiv.symm x).im (complexEuclideanEquiv.symm x).re,
            ⟨by simpa [mem_carpetCell_iff, and_comm] using hz₁,
             by simpa [mem_carpetCell_iff, and_comm] using hz₂⟩, ?_⟩, swapEuc_involutive x⟩
        apply complexEuclideanEquiv.symm.injective; apply Complex.ext <;> simp [swapEuc]
    · cases hfl with
      | false =>
        exact segment_subset_separationSet_sierpinskiCarpetTiling he_adm.1 he_adm.2
          (by simp) ((vertSeg_image_Icc_eq k a.1 b.1) ▸ hx)
      | true =>
        rw [image_comp] at hx; obtain ⟨y, hy, rfl⟩ := hx; rw [vertSeg_image_Icc_eq] at hy
        exact swapEuc_mem_separationSet_iff.mpr
          (segment_subset_separationSet_sierpinskiCarpetTiling
            (isAdmissibleCarpetCell_swap_iff.mpr he_adm.1)
            (isAdmissibleCarpetCell_swap_iff.mpr he_adm.2) (by simp) hy)
  have hadm_10 : IsAdmissibleCarpetCell k 1 0 := isAdmissibleCarpetCell_iff.mpr
    ⟨one_lt_pow₀ (by norm_num) (by omega), by positivity, fun _ _ h ↦ by simp at h⟩
  let e₀ : E := ⟨(⟨0, by positivity⟩, ⟨0, by positivity⟩, false),
    isAdmissibleCarpetCell_zero_zero k, hadm_10⟩
  have hS_ne : S.Nonempty := ⟨edgeMap e₀.1 0, hS_eq ▸ mem_iUnion.mpr
    ⟨e₀, 0, left_mem_Icc.mpr hs_pos.le, rfl⟩⟩
  have hcard_pos : 0 < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e₀⟩
  let μI : Measure ℝ := volume.restrict (Icc 0 s)
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.sum (fun e : E ↦ μI.map (edgeMap e.1))
  have hν_reg : IsAhlforsRegularUpTo ν 1 1 (4 * (Fintype.card E : ℝ)) (ENNReal.ofReal s) S := by
    refine ⟨zero_le_one, zero_lt_one, by positivity, ENNReal.ofReal_pos.mpr hs_pos,
      fun x hx r hr hr_lt ↦ ?_⟩
    have hr_lt_s : r < s := (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hr_lt
    have hmeas_inter : MeasurableSet (S ∩ closedBall x r) :=
      (isCompact_separationSet isCompact_sierpinskiCarpetEuc _).measurableSet.inter
        measurableSet_closedBall
    rw [Real.rpow_one, one_mul]; refine ⟨?_, ?_⟩
    · rw [hS_eq] at hx; obtain ⟨e, t₀, ht₀, rfl⟩ := mem_iUnion.mp hx
      let a₀ := min t₀ (s - r)
      have h1 : t₀ - r ≤ a₀ := le_min (by linarith) (by linarith [ht₀.2])
      have hsub_seg : Icc a₀ (a₀ + r) ⊆
          edgeMap e.1 ⁻¹' (S ∩ closedBall (edgeMap e.1 t₀) r) ∩ Icc 0 s :=
        fun t ht ↦ ⟨⟨hS_eq ▸ mem_iUnion.mpr ⟨e, t,
            ⟨(le_min ht₀.1 (sub_nonneg.mpr hr_lt_s.le)).trans ht.1,
              ht.2.trans (by linarith [min_le_right t₀ (s - r)])⟩, rfl⟩,
          by rw [mem_closedBall, (hisom e).dist_eq, Real.dist_eq, abs_le]
             exact ⟨by linarith [ht.1], by linarith [min_le_left t₀ (s - r), ht.2]⟩⟩,
          ⟨(le_min ht₀.1 (sub_nonneg.mpr hr_lt_s.le)).trans ht.1,
            ht.2.trans (by linarith [min_le_right t₀ (s - r)])⟩⟩
      calc ENNReal.ofReal r = volume (Icc a₀ (a₀ + r)) := by
              rw [Real.volume_Icc, add_sub_cancel_left]
        _ ≤ μI (edgeMap e.1 ⁻¹' (S ∩ closedBall (edgeMap e.1 t₀) r)) := by
            dsimp [μI]; rw [Measure.restrict_apply' measurableSet_Icc]; exact measure_mono hsub_seg
        _ = (μI.map (edgeMap e.1)) (S ∩ closedBall (edgeMap e.1 t₀) r) :=
            (Measure.map_apply (hisom e).continuous.measurable hmeas_inter).symm
        _ ≤ ν (S ∩ closedBall (edgeMap e.1 t₀) r) := by
            dsimp [ν]; rw [Measure.sum_apply _ hmeas_inter, tsum_fintype]
            exact Finset.single_le_sum (f := fun b : E ↦
              (μI.map (edgeMap b.1)) (S ∩ closedBall (edgeMap e.1 t₀) r))
              (fun _ _ ↦ zero_le) (Finset.mem_univ e)
    · have hpiece (e : E) :
          (μI.map (edgeMap e.1)) (closedBall x r) ≤ ENNReal.ofReal (4 * r) := by
        rw [Measure.map_apply (hisom e).continuous.measurable measurableSet_closedBall]
        dsimp [μI]; rw [Measure.restrict_apply' measurableSet_Icc, inter_comm]
        rcases (Icc 0 s ∩ edgeMap e.1 ⁻¹' closedBall x r).eq_empty_or_nonempty
          with hemp | ⟨t₀, _, ht₀⟩
        · rw [hemp, measure_empty]; exact zero_le
        · have hsub_Icc : Icc 0 s ∩ edgeMap e.1 ⁻¹' closedBall x r ⊆
              Icc (t₀ - 2 * r) (t₀ + 2 * r) := fun t ⟨_, ht⟩ ↦ by
            have hdist : dist t t₀ ≤ 2 * r := by
              rw [← (hisom e).dist_eq]
              linarith [dist_triangle (edgeMap e.1 t) x (edgeMap e.1 t₀),
                dist_comm x (edgeMap e.1 t₀), mem_closedBall.mp ht, mem_closedBall.mp ht₀]
            rw [Real.dist_eq, abs_le] at hdist; exact ⟨by linarith, by linarith⟩
          exact (measure_mono hsub_Icc).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
      calc ν (S ∩ closedBall x r) ≤ ν (closedBall x r) := measure_mono inter_subset_right
        _ = ∑ e : E, (μI.map (edgeMap e.1)) (closedBall x r) := by
            dsimp [ν]; rw [Measure.sum_apply _ measurableSet_closedBall, tsum_fintype]
        _ ≤ ∑ _e : E, ENNReal.ofReal (4 * r) := Finset.sum_le_sum fun e _ ↦ hpiece e
        _ = ENNReal.ofReal (4 * (Fintype.card E : ℝ) * r) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
  exact isHausdorffAhlforsRegular_of_isAhlforsRegularUpTo
    (isCompact_separationSet isCompact_sierpinskiCarpetEuc _) hS_ne hν_reg

/-- For every level `k ≥ 1`, the separation dimension of `sierpinskiCarpetTiling k` is $1$. -/
theorem separationDim_sierpinskiCarpetTiling {k : ℕ} (hk : 1 ≤ k) :
    separationDim sierpinskiCarpetEuc (sierpinskiCarpetTiling k) = 1 :=
  separationDim_eq_of_dimH zero_le_one
    (isHausdorffAhlforsRegular_separationSet_sierpinskiCarpetTiling hk).dimH_eq

private lemma abs_sub_mid_lt_grid {k b : ℕ} (hpowk : (0 : ℝ) < 3 ^ k) {v : ℝ}
    (hv : |v - ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k)| < 1 / (6 * 3 ^ k)) :
    (b : ℝ) / 3 ^ k < v ∧ v < ((b + 1 : ℕ) : ℝ) / 3 ^ k := by
  rw [abs_lt] at hv; have h6k : (0 : ℝ) < 6 * 3 ^ k := by positivity
  have hm1 := mul_lt_mul_of_pos_right hv.1 h6k; have hm2 := mul_lt_mul_of_pos_right hv.2 h6k
  have hs : ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k) * (6 * 3 ^ k) = 6 * (b : ℝ) + 3 := by
    push_cast; field_simp [hpowk.ne']; ring
  have h1 : (1 / (6 * 3 ^ k)) * (6 * 3 ^ k) = (1 : ℝ) := by field_simp [h6k.ne']
  rw [sub_mul, hs, neg_mul, h1] at hm1; rw [sub_mul, hs, h1] at hm2
  exact ⟨(div_lt_iff₀ hpowk).mpr (by linarith), (lt_div_iff₀ hpowk).mpr (by push_cast; linarith)⟩

private lemma edge_vert_substantial {k a b : ℕ} (ha1 : IsAdmissibleCarpetCell k a b)
    (ha2 : IsAdmissibleCarpetCell k (a + 1) b) :
    ∃ z ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k),
      separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ∩
        ball z ((1 / 2 : ℝ) * (3 : ℝ) ^ (-(k + 1 : ℤ))) ⊆
        sierpinskiCarpetTile k a b ∩ sierpinskiCarpetTile k (a + 1) b := by
  have hpowk : (0 : ℝ) < 3 ^ k := by positivity
  have h6k : (0 : ℝ) < 6 * 3 ^ k := by positivity
  have hr : (1 / 2 : ℝ) * (3 : ℝ) ^ (-(k + 1 : ℤ)) = 1 / (6 * 3 ^ k) := by
    rw [show (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div, pow_succ']; ring
  let z₀ := pt (((a + 1 : ℕ) : ℝ) / 3 ^ k) (((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k))
  let z := complexEuclideanEquiv z₀
  have hz₀_re : z₀.re = ((a + 1 : ℕ) : ℝ) / 3 ^ k := pt_re _ _
  have hz₀_im : z₀.im = ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k) := pt_im _ _
  have hz₀_inter : z₀ ∈ carpetCell k a b ∩ carpetCell k (a + 1) b := by
    rw [mem_inter_iff, mem_carpetCell_iff, mem_carpetCell_iff, hz₀_re, hz₀_im]
    have hb_mid : (b : ℝ) / 3 ^ k ≤ ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k) ∧
        ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k) ≤ ((b + 1 : ℕ) : ℝ) / 3 ^ k :=
      ⟨by rw [div_le_div_iff₀ hpowk (by positivity)]; push_cast; linarith,
       by rw [div_le_div_iff₀ (by positivity) hpowk]; push_cast; linarith⟩
    exact ⟨⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hpowk.le, le_rfl⟩,
        hb_mid⟩, ⟨⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (a + 1))
        hpowk.le⟩, hb_mid⟩⟩
  refine ⟨z, segment_subset_separationSet_sierpinskiCarpetTiling ha1 ha2 (by simp)
    ⟨z₀, hz₀_inter, rfl⟩, fun y ⟨hy_sep, hy_ball⟩ ↦ ?_⟩
  obtain ⟨hy_c, c, _, _, hcx | hcy⟩ := separationSet_sierpinskiCarpetTiling_subset_grid k hy_sep
  · obtain ⟨hy0_lt, hy1_lt⟩ := ball_coord_abs_lt (hr ▸ hy_ball)
    have hz0 : z 0 = ((a + 1 : ℕ) : ℝ) / 3 ^ k := by
      dsimp [z]; rw [complexEuclideanEquiv_apply_zero, hz₀_re]
    have hz1 : z 1 = ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k) := by
      dsimp [z]; rw [complexEuclideanEquiv_apply_one, hz₀_im]
    have hy0_eq : y 0 = ((a + 1 : ℕ) : ℝ) / 3 ^ k := by
      rw [hcx, hz0, abs_lt] at hy0_lt; have hm1 := mul_lt_mul_of_pos_right hy0_lt.1 h6k
      have hm2 := mul_lt_mul_of_pos_right hy0_lt.2 h6k
      have hs1 : ((c : ℝ) / 3 ^ k - ((a + 1 : ℕ) : ℝ) / 3 ^ k) * (6 * 3 ^ k) =
          6 * (c : ℝ) - 6 * ((a : ℝ) + 1) := by
        push_cast; field_simp [hpowk.ne']
      have hs2 : (1 / (6 * 3 ^ k)) * (6 * 3 ^ k) = (1 : ℝ) := by field_simp [h6k.ne']
      rw [hs1, hs2] at hm2; rw [hs1, neg_mul, hs2] at hm1
      have hc1 : c < a + 2 := by exact_mod_cast (by linarith : (c : ℝ) < a + 2)
      have hc2 : a < c := by exact_mod_cast (by linarith : (a : ℝ) < c)
      rw [hcx, show c = a + 1 by omega]
    have hy1_bds := abs_sub_mid_lt_grid hpowk (hz1 ▸ hy1_lt)
    have hy_re : (complexEuclideanEquiv.symm y).re = y 0 := by simp
    have hy_im : (complexEuclideanEquiv.symm y).im = y 1 := by simp
    exact ⟨mem_sierpinskiCarpetTile_iff.mpr ⟨hy_c, mem_carpetCell_iff.mpr
        ⟨⟨hy_re ▸ hy0_eq ▸ div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ a) hpowk.le,
          by rw [hy_re, hy0_eq]⟩, hy_im ▸ ⟨hy1_bds.1.le, hy1_bds.2.le⟩⟩⟩,
      mem_sierpinskiCarpetTile_iff.mpr ⟨hy_c, mem_carpetCell_iff.mpr
        ⟨⟨by rw [hy_re, hy0_eq], hy_re ▸ hy0_eq ▸ div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.le_succ (a + 1)) hpowk.le⟩,
         hy_im ▸ ⟨hy1_bds.1.le, hy1_bds.2.le⟩⟩⟩⟩
  · have hy1_lt := (ball_coord_abs_lt (hr ▸ hy_ball)).2
    have hz1 : z 1 = ((2 * b + 1 : ℕ) : ℝ) / (2 * 3 ^ k) := by
      dsimp [z]; rw [complexEuclideanEquiv_apply_one, hz₀_im]
    have hbd := abs_sub_mid_lt_grid hpowk (hcy ▸ hz1 ▸ hy1_lt)
    have hlo : b < c := by exact_mod_cast (div_lt_div_iff_of_pos_right hpowk).mp hbd.1
    have hhi : c < b + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hpowk).mp hbd.2
    omega

/-- Edge-adjacent admissible level-`k` tiles share a separation-set ball of radius
`(1 / 2) * 3 ^ (-(k + 1 : ℤ))` centered at the midpoint of their common edge. -/
theorem sierpinskiCarpetTile_edgeAdjacent_substantial {k a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsAdmissibleCarpetCell k a₁ b₁) (h₂ : IsAdmissibleCarpetCell k a₂ b₂)
    (hadj : (a₁ = a₂ ∧ (b₁ + 1 = b₂ ∨ b₂ + 1 = b₁)) ∨
      (b₁ = b₂ ∧ (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁))) :
    ∃ z ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k),
      separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ∩
        ball z ((1 / 2 : ℝ) * (3 : ℝ) ^ (-(k + 1 : ℤ))) ⊆
        closure (sierpinskiCarpetTile k a₁ b₁) ∩ closure (sierpinskiCarpetTile k a₂ b₂) := by
  rw [(isCompact_sierpinskiCarpetTile h₁).isClosed.closure_eq,
    (isCompact_sierpinskiCarpetTile h₂).isClosed.closure_eq]
  have hhoriz (a b : ℕ) (hb1 : IsAdmissibleCarpetCell k a b)
      (hb2 : IsAdmissibleCarpetCell k a (b + 1)) :
      ∃ z ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k),
        separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ∩
          ball z ((1 / 2 : ℝ) * (3 : ℝ) ^ (-(k + 1 : ℤ))) ⊆
          sierpinskiCarpetTile k a b ∩ sierpinskiCarpetTile k a (b + 1) := by
    obtain ⟨z, hz_sep, hz_sub⟩ := edge_vert_substantial
      (isAdmissibleCarpetCell_swap_iff.mpr hb1) (isAdmissibleCarpetCell_swap_iff.mpr hb2)
    refine ⟨swapEuc z, swapEuc_mem_separationSet_iff.mpr hz_sep, fun y ⟨hy_sep, hy_ball⟩ ↦ ?_⟩
    have hy' : swapEuc y ∈ sierpinskiCarpetTile k b a ∩ sierpinskiCarpetTile k (b + 1) a := by
      refine hz_sub ⟨swapEuc_mem_separationSet_iff.mpr hy_sep, ?_⟩
      rw [mem_ball] at hy_ball ⊢
      calc dist (swapEuc y) z = dist (swapEuc y) (swapEuc (swapEuc z)) := by rw [swapEuc_involutive]
        _ = dist y (swapEuc z) := swapEuc_dist y (swapEuc z)
        _ < _ := hy_ball
    exact ⟨swapEuc_mem_tile_iff.mp hy'.1, swapEuc_mem_tile_iff.mp hy'.2⟩
  rcases hadj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact hhoriz a₁ b₁ h₁ h₂
  · exact let ⟨z, hz, hsub⟩ := hhoriz a₁ b₂ h₂ h₁; ⟨z, hz, fun _ hy ↦ (hsub hy).symm⟩
  · exact edge_vert_substantial h₁ h₂
  · exact let ⟨z, hz, hsub⟩ := edge_vert_substantial h₂ h₁; ⟨z, hz, fun _ hy ↦ (hsub hy).symm⟩

/-- Repaired interface substantiality: distinct level-`k` tiles with nontrivial intersection share
a separation-set ball of radius `(1 / 2) * 3 ^ (-(k + 1 : ℤ))`. -/
theorem sierpinskiCarpetTiling_edgeAdjacent_substantial {k : ℕ}
    {t₁ t₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (ht₁ : t₁ ∈ sierpinskiCarpetTiling k) (ht₂ : t₂ ∈ sierpinskiCarpetTiling k)
    (hne : t₁ ≠ t₂) (hnt : (t₁ ∩ t₂).Nontrivial) :
    ∃ z ∈ separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k),
      separationSet sierpinskiCarpetEuc (sierpinskiCarpetTiling k) ∩
        ball z ((1 / 2 : ℝ) * (3 : ℝ) ^ (-(k + 1 : ℤ))) ⊆ closure t₁ ∩ closure t₂ := by
  obtain ⟨a₁, b₁, h₁, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht₁
  obtain ⟨a₂, b₂, h₂, rfl⟩ := mem_sierpinskiCarpetTiling_iff.mp ht₂
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  have hne_ab : (a₁, b₁) ≠ (a₂, b₂) := fun h ↦ hne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
  have hcx1 := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hx.1).2
  have hcx2 := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hx.2).2
  have hcy1 := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hy.1).2
  have hcy2 := mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hy.2).2
  have huniq_coord {c₁ c₂ : ℕ} {u v : ℝ} (hne_c : c₁ ≠ c₂)
      (hu1 : (c₁ : ℝ) / 3 ^ k ≤ u ∧ u ≤ ((c₁ + 1 : ℕ) : ℝ) / 3 ^ k)
      (hu2 : (c₂ : ℝ) / 3 ^ k ≤ u ∧ u ≤ ((c₂ + 1 : ℕ) : ℝ) / 3 ^ k)
      (hv1 : (c₁ : ℝ) / 3 ^ k ≤ v ∧ v ≤ ((c₁ + 1 : ℕ) : ℝ) / 3 ^ k)
      (hv2 : (c₂ : ℝ) / 3 ^ k ≤ v ∧ v ≤ ((c₂ + 1 : ℕ) : ℝ) / 3 ^ k) : u = v := by
    rcases carpetCell_inter_coord_cases hu1 hu2 with h | ⟨_, hueq⟩ | ⟨_, hueq⟩ <;>
      rcases carpetCell_inter_coord_cases hv1 hv2 with h' | ⟨_, hveq⟩ | ⟨_, hveq⟩ <;>
      first | exact absurd h hne_c | exact absurd h' hne_c | exact hueq.trans hveq.symm | omega
  have hadj : (a₁ = a₂ ∧ (b₁ + 1 = b₂ ∨ b₂ + 1 = b₁)) ∨
      (b₁ = b₂ ∧ (a₁ + 1 = a₂ ∨ a₂ + 1 = a₁)) := by
    by_cases ha : a₁ = a₂
    · exact (carpetCell_inter_coord_cases hcx1.2 hcx2.2).elim
        (fun hb ↦ absurd (Prod.ext ha hb) hne_ab)
        (fun h ↦ h.elim (fun ⟨hb, _⟩ ↦ .inl ⟨ha, .inl hb.symm⟩)
          fun ⟨hb, _⟩ ↦ .inl ⟨ha, .inr hb.symm⟩)
    · by_cases hb : b₁ = b₂
      · exact (carpetCell_inter_coord_cases hcx1.1 hcx2.1).elim (fun h ↦ absurd h ha)
          (fun h ↦ h.elim (fun ⟨h, _⟩ ↦ .inr ⟨hb, .inl h.symm⟩)
            fun ⟨h, _⟩ ↦ .inr ⟨hb, .inr h.symm⟩)
      · exact absurd (complexEuclideanEquiv.symm.injective (Complex.ext
          (huniq_coord ha hcx1.1 hcx2.1 hcy1.1 hcy2.1)
          (huniq_coord hb hcx1.2 hcx2.2 hcy1.2 hcy2.2))) hxy
  exact sierpinskiCarpetTile_edgeAdjacent_substantial h₁ h₂ hadj

private lemma admissible_p3_triplet {k : ℕ} (hk : 1 ≤ k) :
    IsAdmissibleCarpetCell k (3 ^ (k - 1)) (3 ^ (k - 1) - 1) ∧
      IsAdmissibleCarpetCell k (3 ^ (k - 1) - 1) (3 ^ (k - 1)) ∧
      IsAdmissibleCarpetCell k (3 ^ (k - 1) - 1) (3 ^ (k - 1) - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨isAdmissibleCarpetCell_iff.mpr ⟨by norm_num, by norm_num, fun m hm ↦
        Nat.lt_one_iff.mp hm ▸ by norm_num⟩,
      isAdmissibleCarpetCell_iff.mpr ⟨by norm_num, by norm_num, fun m hm ↦
        Nat.lt_one_iff.mp hm ▸ by norm_num⟩, isAdmissibleCarpetCell_zero_zero 1⟩
  | succ k hk ih =>
    have hp3 : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have heq1 : 3 ^ k = 3 * 3 ^ (k - 1) + 0 := by rw [← pow_succ', Nat.sub_add_cancel hk, add_zero]
    have heq2 : 3 ^ k - 1 = 3 * (3 ^ (k - 1) - 1) + 2 := by omega
    rw [Nat.succ_sub_one, heq2, heq1]
    exact ⟨isAdmissibleCarpetCell_mul_three_add ih.1 (by omega) (by omega) (by omega),
      isAdmissibleCarpetCell_mul_three_add ih.2.1 (by omega) (by omega) (by omega),
      isAdmissibleCarpetCell_mul_three_add ih.2.2 (by omega) (by omega) (by omega)⟩

/-- For `k ≥ 1`, `sierpinskiCarpetTiling k` fails literal interface substantiality in
`IsGeomRegularPartition` at corner-adjacent tiles meeting at `(1 / 3, 1 / 3)`. -/
theorem not_isGeomRegularPartition_sierpinskiCarpetTiling {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsGeomRegularPartition sierpinskiCarpetEuc (sierpinskiCarpetTiling k) := by
  intro hgrp; obtain ⟨rMin, rMax, c, hwith⟩ := isGeomRegularPartition_iff.mp hgrp
  let p3 := 3 ^ (k - 1); have hp3_pos : 1 ≤ p3 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hadm10, hadm01, hadm00⟩ := admissible_p3_triplet hk
  let t₁ := sierpinskiCarpetTile k p3 (p3 - 1); let t₂ := sierpinskiCarpetTile k (p3 - 1) p3
  have hne : t₁ ≠ t₂ := fun h ↦ by have := (sierpinskiCarpetTile_injective hadm10 h).1; omega
  let v₀ := pt ((p3 : ℝ) / 3 ^ k) ((p3 : ℝ) / 3 ^ k); let v := complexEuclideanEquiv v₀
  have hp1_nat : p3 - 1 + 1 = p3 := Nat.sub_add_cancel hp3_pos
  have hp1 : ((p3 - 1 + 1 : ℕ) : ℝ) = p3 := by exact_mod_cast hp1_nat
  have hpowk : (0 : ℝ) < 3 ^ k := by positivity
  have hv_mem : v₀ ∈ carpetCell k p3 (p3 - 1) ∩ carpetCell k (p3 - 1) p3 :=
    ⟨corner_mem_carpetCell (hp1 ▸ pt_re _ _) (hp1 ▸ pt_im _ _) (.inr hp1_nat.symm) (.inl rfl),
     corner_mem_carpetCell (hp1 ▸ pt_re _ _) (hp1 ▸ pt_im _ _) (.inl rfl) (.inr hp1_nat.symm)⟩
  have hv_sep := segment_subset_separationSet_sierpinskiCarpetTiling hadm10 hadm01
    (by simp only [ne_eq, Prod.mk.injEq, not_and]; omega) ⟨v₀, hv_mem, rfl⟩
  have hv_int : (t₁ ∩ t₂).Nonempty := ⟨v, mem_sierpinskiCarpetTile_iff.mpr
      ⟨separationSet_subset _ _ hv_sep, by simpa [v] using hv_mem.1⟩,
    mem_sierpinskiCarpetTile_iff.mpr ⟨separationSet_subset _ _ hv_sep, by simpa [v] using hv_mem.2⟩⟩
  obtain ⟨z, hz_sep, hz_sub⟩ := hwith.exists_ball_subset_closure_inter
    (sierpinskiCarpetTile_mem_sierpinskiCarpetTiling hadm10)
    (sierpinskiCarpetTile_mem_sierpinskiCarpetTiling hadm01) hne hv_int
  have hcr : 0 < c * rMin := mul_pos hwith.c_pos hwith.rMin_pos
  have hz_inter : z ∈ t₁ ∩ t₂ := by
    have hz_cl := hz_sub ⟨hz_sep, mem_ball_self hcr⟩
    rwa [(isCompact_sierpinskiCarpetTile hadm10).isClosed.closure_eq,
      (isCompact_sierpinskiCarpetTile hadm01).isClosed.closure_eq] at hz_cl
  have hz_eq_v : z = v := complexEuclideanEquiv.symm.injective (Complex.ext
    (by rw [show (complexEuclideanEquiv.symm v).re = (p3 : ℝ) / 3 ^ k by simp [v, v₀]]
        exact le_antisymm (by simpa [hp1] using
          (mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hz_inter.2).2).1.2)
          (mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hz_inter.1).2).1.1)
    (by rw [show (complexEuclideanEquiv.symm v).im = (p3 : ℝ) / 3 ^ k by simp [v, v₀]]
        exact le_antisymm (by simpa [hp1] using
          (mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hz_inter.1).2).2.2)
          (mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hz_inter.2).2).2.1))
  subst hz_eq_v; let δ := min (c * rMin / 2) (1 / (2 * 3 ^ k))
  have hδ_pos : 0 < δ := lt_min (half_pos hcr) (by positivity)
  let q₀ := pt ((p3 : ℝ) / 3 ^ k - δ) ((p3 : ℝ) / 3 ^ k); let q := complexEuclideanEquiv q₀
  have hlo : ((p3 - 1 : ℕ) : ℝ) / 3 ^ k ≤ (p3 : ℝ) / 3 ^ k - δ := by
    have : (p3 : ℝ) / 3 ^ k - ((p3 - 1 : ℕ) : ℝ) / 3 ^ k = 2 * (1 / (2 * 3 ^ k)) := by
      rw [Nat.cast_sub hp3_pos, Nat.cast_one]; field_simp [hpowk.ne']; ring
    have : (0 : ℝ) < 1 / (2 * 3 ^ k) := by positivity
    linarith [min_le_right (c * rMin / 2) (1 / (2 * 3 ^ k))]
  have hq_re_bd : ((p3 - 1 : ℕ) : ℝ) / 3 ^ k ≤ q₀.re ∧
      q₀.re ≤ ((p3 - 1 + 1 : ℕ) : ℝ) / 3 ^ k :=
    ⟨(pt_re _ _).symm ▸ hlo, by rw [pt_re, hp1]; linarith⟩
  have hq_im : q₀.im = v₀.im := by simp [q₀, v₀]
  have hq_sep := segment_subset_separationSet_sierpinskiCarpetTiling hadm00 hadm01
    (by simp only [ne_eq, Prod.mk.injEq, not_and]; omega) ⟨q₀, ⟨mem_carpetCell_iff.mpr
      ⟨hq_re_bd, hq_im ▸ (mem_carpetCell_iff.mp hv_mem.1).2⟩, mem_carpetCell_iff.mpr
      ⟨hq_re_bd, hq_im ▸ (mem_carpetCell_iff.mp hv_mem.2).2⟩⟩, rfl⟩
  have hq_ball : q ∈ ball v (c * rMin) := by
    rw [mem_ball]; dsimp [q, v]; rw [complexEuclideanEquiv.dist_eq, dist_eq_norm,
      show q₀ - v₀ = -((δ : ℂ)) by dsimp [q₀, v₀, pt]; push_cast; ring,
      norm_neg, norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hcr)
  have hq_cl := (isCompact_sierpinskiCarpetTile hadm10).isClosed.closure_eq ▸
    (hz_sub ⟨hq_sep, hq_ball⟩).1
  have hq_re : (complexEuclideanEquiv.symm q).re = (p3 : ℝ) / 3 ^ k - δ := by simp [q, q₀]
  linarith [hq_re ▸ (mem_carpetCell_iff.mp (mem_sierpinskiCarpetTile_iff.mp hq_cl).2).1.1]

end SeparationSetAndSubstantiality

end Papers.arxiv_2501_00892
