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

public import Papers.arxiv_2506_23148.UniqueSwap

/-!
# Section 5.1 (Swap Cases): `X^(4)_1,2,3,5` and `Y^(4)_1,2,3,5` (`arXiv:2506.23148`)

Formalizes the global single-occurrence uniqueness theorems of Subsection 5.1 (Theorems 5.1, 5.2,
5.3, and 5.5, Table 8) of Lv and Zhang (`arXiv:2506.23148`) for types `X^(4)`
(`baseX4 = {(0,0), (0,1), (2,0), (3,0)}`) and `Y^(4)` (`baseY4 = {(0,0), (1,0), (0,2), (0,3)}`),
together with shading anti-monotonicity of `meshOccCount` and the explicit witness in `S₆` showing
that `X^(4)_4` can occur more than once (`shadingX4_four_multi_occ_witness_fin6`).
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Shared shading-monotonicity and uniqueness lemmas -/

theorem meshOccCount_pat123_anti {R₁ R₂ : Finset (ℕ × ℕ)} (hR : R₁ ⊆ R₂) (n : ℕ)
    (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 R₂) ≤ π.meshCount (pat123 R₁) := by
  rw [meshOccCount_pat123_eq_card, meshOccCount_pat123_eq_card]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_occ123Finset, isOcc123_def] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun t h1 h2 h3 hm ↦ hp.2.2.2.2 t h1 h2 h3 (hR hm)⟩

theorem meshOccCount_pat132_anti {R₁ R₂ : Finset (ℕ × ℕ)} (hR : R₁ ⊆ R₂) (n : ℕ)
    (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 R₂) ≤ π.meshCount (pat132 R₁) := by
  rw [meshOccCount_pat132_eq_card, meshOccCount_pat132_eq_card]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [mem_occ132Finset, isOcc132_def] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun t h1 h2 h3 hm ↦ hp.2.2.2.2 t h1 h2 h3 (hR hm)⟩

theorem unique_first_col_zero {n : ℕ} {R : Finset (ℕ × ℕ)}
    (h00 : (0, 0) ∈ R) (h01 : (0, 1) ∈ R) {π : Equiv.Perm (Fin n)} {i₁ i₂ u v : Fin n}
    (hi₁u : i₁ < u) (hi₂u : i₂ < u) (huv : u < v)
    (hπ₁ : π i₁ < min (π u) (π v)) (hπ₂ : π i₂ < min (π u) (π v))
    (hno₁ : ∀ t : Fin n, t ≠ i₁ → t ≠ u → t ≠ v → boxCoord {i₁, u, v} π t ∉ R)
    (hno₂ : ∀ t : Fin n, t ≠ i₂ → t ≠ u → t ≠ v → boxCoord {i₂, u, v} π t ∉ R) :
    i₁ = i₂ := by
  wlog hlt : i₁ < i₂ generalizing i₁ i₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hi₂u hi₁u hπ₂ hπ₁ hno₂ hno₁ hgt).symm
  exfalso
  have hne_val : π i₁ ≠ π i₂ := fun h ↦ ne_of_lt hlt (π.injective h)
  rcases lt_or_gt_of_ne hne_val with h12 | h21
  · have hmem : boxCoord {i₂, u, v} π i₁ = (0, 0) := by
      rw [boxCoord_triple π hi₂u huv hπ₂]; simp [hlt.le, h12.le]
    exact hno₂ i₁ (ne_of_lt hlt) (ne_of_lt hi₁u) (ne_of_lt (hi₁u.trans huv)) (hmem ▸ h00)
  · have hmem : boxCoord {i₂, u, v} π i₁ = (0, 1) := by
      rw [boxCoord_triple π hi₂u huv hπ₂]; simp [hlt.le, not_le_of_gt h21, hπ₁.le]
    exact hno₂ i₁ (ne_of_lt hlt) (ne_of_lt hi₁u) (ne_of_lt (hi₁u.trans huv)) (hmem ▸ h01)

theorem adj_of_col_two_all {n : ℕ} {R : Finset (ℕ × ℕ)}
    (h20 : (2, 0) ∈ R) (h21 : (2, 1) ∈ R) (h22 : (2, 2) ∈ R) (h23 : (2, 3) ∈ R)
    {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ t : Fin n, t ≠ i → t ≠ u → t ≠ v → boxCoord {i, u, v} π t ∉ R) :
    v.val = u.val + 1 := by
  have _hlt : u.val < v.val := huv
  by_contra hne
  have hgt : u.val + 1 < v.val := by omega
  let t : Fin n := ⟨u.val + 1, hgt.trans v.isLt⟩
  have htu : u < t := Fin.lt_def.mpr (by dsimp [t]; omega)
  have htv : t < v := Fin.lt_def.mpr hgt
  have hit : i < t := hiu.trans htu
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  have hx : (boxCoord {i, u, v} π t).1 = 2 := by
    rw [hbc]; simp [not_le_of_gt hit, not_le_of_gt htu, htv.le]
  have hy : (boxCoord {i, u, v} π t).2 ≤ 3 := by
    rw [hbc]; dsimp only; split_ifs <;> omega
  have hmem : boxCoord {i, u, v} π t ∈ R := by
    rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
    rw [hpt] at hx hy; dsimp only at hx hy; subst hx
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl; exacts [h20, h21, h22, h23]
  exact hno t (ne_of_gt hit) (ne_of_gt htu) (ne_of_lt htv) hmem

/-! ### Theorems 5.1 & 5.3: Pairs `X^(4)_1, Y^(4)_1` and `X^(4)_3, Y^(4)_3` -/

private lemma x4_one_tail_max {n : ℕ} {π : Equiv.Perm (Fin n)} {i u v t : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ s : Fin n, s ≠ i → s ≠ u → s ≠ v → boxCoord {i, u, v} π s ∉ shadingX4 1)
    (hit : i < t) : π t ≤ max (π u) (π v) := by
  by_cases htu : t = u
  · subst htu; exact le_max_left _ _
  · by_cases htv : t = v
    · subst htv; exact le_max_right _ _
    · by_contra hgt
      have hmax : max (π u) (π v) < π t := not_le.mp hgt
      have hbc := boxCoord_triple π hiu huv hπ (t := t)
      have hy : (boxCoord {i, u, v} π t).2 = 3 := by
        rw [hbc]
        simp [not_le_of_gt (hπ.trans (min_le_max.trans_lt hmax)),
          not_le_of_gt (min_le_max.trans_lt hmax), not_le_of_gt hmax]
      have hx : 1 ≤ (boxCoord {i, u, v} π t).1 ∧ (boxCoord {i, u, v} π t).1 ≤ 3 := by
        rw [hbc]; dsimp only; simp only [not_le_of_gt hit, ↓reduceIte]; split_ifs <;> omega
      have hmem : boxCoord {i, u, v} π t ∈ shadingX4 1 := by
        rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
        rw [hpt] at hx hy; dsimp only at hx hy; subst hy
        have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      exact hno t (ne_of_gt hit) htu htv hmem

private lemma x4_one_max_eq {n : ℕ} {π : Equiv.Perm (Fin n)} {i₁ u₁ v₁ i₂ u₂ v₂ : Fin n}
    (hi₁u₁ : i₁ < u₁) (hu₁v₁ : u₁ < v₁) (hπ₁ : π i₁ < min (π u₁) (π v₁))
    (hno₁ : ∀ s : Fin n, s ≠ i₁ → s ≠ u₁ → s ≠ v₁ → boxCoord {i₁, u₁, v₁} π s ∉ shadingX4 1)
    (hi₂u₂ : i₂ < u₂) (hu₂v₂ : u₂ < v₂) (hπ₂ : π i₂ < min (π u₂) (π v₂))
    (hno₂ : ∀ s : Fin n, s ≠ i₂ → s ≠ u₂ → s ≠ v₂ → boxCoord {i₂, u₂, v₂} π s ∉ shadingX4 1) :
    max (π u₁) (π v₁) = max (π u₂) (π v₂) := by
  wlog hle : i₁ ≤ i₂ generalizing i₁ u₁ v₁ i₂ u₂ v₂
  · exact (this hi₂u₂ hu₂v₂ hπ₂ hno₂ hi₁u₁ hu₁v₁ hπ₁ hno₁ (le_of_not_ge hle)).symm
  have hi₁_lt_u₂ : i₁ < u₂ := hle.trans_lt hi₂u₂
  have h2_le_1 : max (π u₂) (π v₂) ≤ max (π u₁) (π v₁) :=
    max_le (x4_one_tail_max hi₁u₁ hu₁v₁ hπ₁ hno₁ hi₁_lt_u₂)
      (x4_one_tail_max hi₁u₁ hu₁v₁ hπ₁ hno₁ (hi₁_lt_u₂.trans hu₂v₂))
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_antisymm
      (max_le (x4_one_tail_max hi₂u₂ hu₂v₂ hπ₂ hno₂ hi₁u₁)
        (x4_one_tail_max hi₂u₂ hu₂v₂ hπ₂ hno₂ (hi₁u₁.trans hu₁v₁)))
      h2_le_1
  · have hπi₂_lt : π i₂ < π i₁ := by
      by_contra hge
      have hlt_val : π i₁ < π i₂ := lt_of_le_of_ne (not_lt.mp hge) fun h ↦
        ne_of_lt hlt (π.injective h)
      have hmem : boxCoord {i₂, u₂, v₂} π i₁ = (0, 0) := by
        rw [boxCoord_triple π hi₂u₂ hu₂v₂ hπ₂]; simp [hlt.le, hlt_val.le]
      exact hno₂ i₁ (ne_of_lt hlt) (ne_of_lt hi₁_lt_u₂)
        (ne_of_lt (hi₁_lt_u₂.trans hu₂v₂)) (hmem ▸ by decide)
    have hi₂_lt_u₁ : i₂ < u₁ := by
      by_contra hge
      have hu₁_le : u₁ ≤ i₂ := not_lt.mp hge
      have hne_u₁ : i₂ ≠ u₁ := fun h ↦ by
        subst h; exact not_lt_of_ge (min_le_left _ _) (hπi₂_lt.trans hπ₁)
      have hne_v₁ : i₂ ≠ v₁ := fun h ↦ by
        subst h; exact not_lt_of_ge (min_le_right _ _) (hπi₂_lt.trans hπ₁)
      have hbc := boxCoord_triple π hi₁u₁ hu₁v₁ hπ₁ (t := i₂)
      have hy : (boxCoord {i₁, u₁, v₁} π i₂).2 = 0 := by
        rw [hbc]; simp [hπi₂_lt.le]
      have hx : (boxCoord {i₁, u₁, v₁} π i₂).1 = 2 ∨ (boxCoord {i₁, u₁, v₁} π i₂).1 = 3 := by
        rw [hbc]; simp only [not_le_of_gt hlt, not_le_of_gt (lt_of_le_of_ne hu₁_le hne_u₁.symm),
          ↓reduceIte]
        split_ifs <;> omega
      have hmem : boxCoord {i₁, u₁, v₁} π i₂ ∈ shadingX4 1 := by
        rcases hpt : boxCoord {i₁, u₁, v₁} π i₂ with ⟨x, y⟩
        rw [hpt] at hx hy; dsimp only at hx hy; subst hy
        rcases hx with rfl | rfl <;> decide
      exact hno₁ i₂ (ne_of_gt hlt) hne_u₁ hne_v₁ hmem
    exact le_antisymm
      (max_le (x4_one_tail_max hi₂u₂ hu₂v₂ hπ₂ hno₂ hi₂_lt_u₁)
        (x4_one_tail_max hi₂u₂ hu₂v₂ hπ₂ hno₂ (hi₂_lt_u₁.trans hu₁v₁)))
      h2_le_1

theorem meshOccCount_pat123_shadingX4_one_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX4 1)) ≤ 1 := by
  refine meshOccCount_pat123_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc123_def] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, hu₁v₁, hπi₁u₁, hπu₁v₁, hno₁⟩
  rcases h₂ with ⟨hi₂u₂, hu₂v₂, hπi₂u₂, hπu₂v₂, hno₂⟩
  have hπ₁ : π i₁ < min (π u₁) (π v₁) := by rw [min_eq_left hπu₁v₁.le]; exact hπi₁u₁
  have hπ₂ : π i₂ < min (π u₂) (π v₂) := by rw [min_eq_left hπu₂v₂.le]; exact hπi₂u₂
  have hv₁ := adj_of_col_two_all (by decide) (by decide) (by decide) (by decide)
    hi₁u₁ hu₁v₁ hπ₁ hno₁
  have hv₂ := adj_of_col_two_all (by decide) (by decide) (by decide) (by decide)
    hi₂u₂ hu₂v₂ hπ₂ hno₂
  have hmx := x4_one_max_eq hi₁u₁ hu₁v₁ hπ₁ hno₁ hi₂u₂ hu₂v₂ hπ₂ hno₂
  rw [max_eq_right hπu₁v₁.le, max_eq_right hπu₂v₂.le] at hmx
  have hv_eq : v₁ = v₂ := π.injective hmx
  subst hv_eq
  have hu_eq : u₁ = u₂ := Fin.ext (by omega)
  subst hu_eq
  exact ⟨unique_first_col_zero (by decide) (by decide) hi₁u₁ hi₂u₂ hu₁v₁ hπ₁ hπ₂ hno₁ hno₂,
    rfl, rfl⟩

theorem meshOccCount_pat132_shadingX4_one_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 (shadingX4 1)) ≤ 1 := by
  refine meshOccCount_pat132_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc132_def] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, hu₁v₁, hπi₁v₁, hπv₁u₁, hno₁⟩
  rcases h₂ with ⟨hi₂u₂, hu₂v₂, hπi₂v₂, hπv₂u₂, hno₂⟩
  have hπ₁ : π i₁ < min (π u₁) (π v₁) := by rw [min_eq_right hπv₁u₁.le]; exact hπi₁v₁
  have hπ₂ : π i₂ < min (π u₂) (π v₂) := by rw [min_eq_right hπv₂u₂.le]; exact hπi₂v₂
  have hv₁ := adj_of_col_two_all (by decide) (by decide) (by decide) (by decide)
    hi₁u₁ hu₁v₁ hπ₁ hno₁
  have hv₂ := adj_of_col_two_all (by decide) (by decide) (by decide) (by decide)
    hi₂u₂ hu₂v₂ hπ₂ hno₂
  have hmx := x4_one_max_eq hi₁u₁ hu₁v₁ hπ₁ hno₁ hi₂u₂ hu₂v₂ hπ₂ hno₂
  rw [max_eq_left hπv₁u₁.le, max_eq_left hπv₂u₂.le] at hmx
  have hu_eq : u₁ = u₂ := π.injective hmx
  subst hu_eq
  have hv_eq : v₁ = v₂ := Fin.ext (by omega)
  subst hv_eq
  exact ⟨unique_first_col_zero (by decide) (by decide) hi₁u₁ hi₂u₂ hu₁v₁ hπ₁ hπ₂ hno₁ hno₂,
    rfl, rfl⟩

/-- **Theorem 5.1 (`X^(4)_1`)**: joint equidistribution for `shadingX4 1`. -/
theorem isJointlyEquidistributed_shadingX4_one :
    IsJointlyEquidistributed123And132 (shadingX4 1) :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingX4_one_le_one
    meshOccCount_pat132_shadingX4_one_le_one

/-- **Theorem 5.1 (`Y^(4)_1`)**: joint equidistribution for `shadingY4 1`. -/
theorem isJointlyEquidistributed_shadingY4_one :
    IsJointlyEquidistributed123And132 (shadingY4 1) := by
  rw [← transposeShading_shadingX4, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX4_one

theorem meshOccCount_pat123_shadingX4_three_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX4 3)) ≤ 1 :=
  (meshOccCount_pat123_anti (by decide : shadingX4 1 ⊆ shadingX4 3) n π).trans
    (meshOccCount_pat123_shadingX4_one_le_one n π)

theorem meshOccCount_pat132_shadingX4_three_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 (shadingX4 3)) ≤ 1 :=
  (meshOccCount_pat132_anti (by decide : shadingX4 1 ⊆ shadingX4 3) n π).trans
    (meshOccCount_pat132_shadingX4_one_le_one n π)

/-- **Theorem 5.3 (`X^(4)_3`)**: joint equidistribution for `shadingX4 3`. -/
theorem isJointlyEquidistributed_shadingX4_three :
    IsJointlyEquidistributed123And132 (shadingX4 3) :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingX4_three_le_one
    meshOccCount_pat132_shadingX4_three_le_one

/-- **Theorem 5.3 (`Y^(4)_3`)**: joint equidistribution for `shadingY4 3`. -/
theorem isJointlyEquidistributed_shadingY4_three :
    IsJointlyEquidistributed123And132 (shadingY4 3) := by
  rw [← transposeShading_shadingX4, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX4_three

/-! ### Theorems 5.2 & 5.5: Pairs `X^(4)_2, Y^(4)_2` and `X^(4)_5, Y^(4)_5` -/

private lemma x4_two_le_last {n : ℕ} {π : Equiv.Perm (Fin n)} {i u v t : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ s : Fin n, s ≠ i → s ≠ u → s ≠ v → boxCoord {i, u, v} π s ∉ shadingX4 2) :
    t ≤ v := by
  by_contra hgt
  have hvt : v < t := not_le.mp hgt
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  have hx : (boxCoord {i, u, v} π t).1 = 3 := by
    rw [hbc]
    simp [not_le_of_gt (hiu.trans (huv.trans hvt)), not_le_of_gt (huv.trans hvt), not_le_of_gt hvt]
  have hy : (boxCoord {i, u, v} π t).2 ≤ 3 := by
    rw [hbc]; dsimp only; split_ifs <;> omega
  have hmem : boxCoord {i, u, v} π t ∈ shadingX4 2 := by
    rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
    rw [hpt] at hx hy; dsimp only at hx hy; subst hx
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  exact hno t (ne_of_gt (hiu.trans (huv.trans hvt))) (ne_of_gt (huv.trans hvt)) (ne_of_gt hvt) hmem

theorem meshOccCount_pat123_shadingX4_two_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX4 2)) ≤ 1 := by
  refine meshOccCount_pat123_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc123_def] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, hu₁v₁, hπi₁u₁, hπu₁v₁, hno₁⟩
  rcases h₂ with ⟨hi₂u₂, hu₂v₂, hπi₂u₂, hπu₂v₂, hno₂⟩
  have hπ₁ : π i₁ < min (π u₁) (π v₁) := by rw [min_eq_left hπu₁v₁.le]; exact hπi₁u₁
  have hπ₂ : π i₂ < min (π u₂) (π v₂) := by rw [min_eq_left hπu₂v₂.le]; exact hπi₂u₂
  have hv_eq : v₁ = v₂ := le_antisymm (x4_two_le_last hi₂u₂ hu₂v₂ hπ₂ hno₂)
    (x4_two_le_last hi₁u₁ hu₁v₁ hπ₁ hno₁)
  subst hv_eq
  have hu_eq : u₁ = u₂ := by
    wlog hlt : u₁ < u₂ generalizing i₁ u₁ i₂ u₂
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · rfl
      · exact (this i₂ u₂ i₁ u₁ hi₂u₂ hu₂v₂ hπi₂u₂ hπu₂v₂ hno₂
          hi₁u₁ hπi₁u₁ hπ₂ hu₁v₁ hπu₁v₁ hno₁ hπ₁ hgt).symm
    exfalso
    have hi₁_lt_u₂ : i₁ < u₂ := hi₁u₁.trans hlt
    have hbc_u₂ := boxCoord_triple π hi₁u₁ hu₁v₁ hπ₁ (t := u₂)
    have hπi₁_lt_u₂ : π i₁ < π u₂ := by
      by_contra hge
      have hle : π u₂ ≤ π i₁ := not_lt.mp hge
      have hmem : boxCoord {i₁, u₁, v₁} π u₂ = (2, 0) := by
        rw [hbc_u₂]; simp [not_le_of_gt hi₁_lt_u₂, not_le_of_gt hlt, hu₂v₂.le, hle]
      exact hno₁ u₂ (ne_of_gt hi₁_lt_u₂) (ne_of_gt hlt) (ne_of_lt hu₂v₂) (hmem ▸ by decide)
    have hπu₂_lt_u₁ : π u₂ < π u₁ := by
      by_contra hge
      have hlt_val : π u₁ < π u₂ := lt_of_le_of_ne (not_lt.mp hge) fun h ↦
        ne_of_lt hlt (π.injective h)
      have hmem : boxCoord {i₁, u₁, v₁} π u₂ = (2, 2) := by
        rw [hbc_u₂]
        simp [not_le_of_gt hi₁_lt_u₂, not_le_of_gt hlt, hu₂v₂.le, not_le_of_gt hπi₁_lt_u₂,
          min_eq_left hπu₁v₁.le, max_eq_right hπu₁v₁.le, not_le_of_gt hlt_val, hπu₂v₂.le]
      exact hno₁ u₂ (ne_of_gt hi₁_lt_u₂) (ne_of_gt hlt) (ne_of_lt hu₂v₂) (hmem ▸ by decide)
    rcases lt_trichotomy i₁ i₂ with hi12 | rfl | hi21
    · have hbc_i₁ := boxCoord_triple π hi₂u₂ hu₂v₂ hπ₂ (t := i₁)
      have hmem : boxCoord {i₂, u₂, v₁} π i₁ ∈ shadingX4 2 := by
        rw [hbc_i₁]
        simp only [hi12.le, min_eq_left hπu₂v₂.le, hπi₁_lt_u₂.le, ↓reduceIte]
        split_ifs <;> decide
      exact hno₂ i₁ (ne_of_lt hi12) (ne_of_lt hi₁_lt_u₂)
        (ne_of_lt (hi₁u₁.trans hu₁v₁)) hmem
    · have hbc_u₁ := boxCoord_triple π hi₂u₂ hu₂v₂ hπ₂ (t := u₁)
      have hmem : boxCoord {i₁, u₂, v₁} π u₁ = (1, 2) := by
        rw [hbc_u₁]
        simp [not_le_of_gt hi₁u₁, hlt.le, min_eq_left hπu₂v₂.le, max_eq_right hπu₂v₂.le,
          not_le_of_gt (hπi₂u₂.trans hπu₂_lt_u₁), not_le_of_gt hπu₂_lt_u₁, hπu₁v₁.le]
      exact hno₂ u₁ (ne_of_gt hi₁u₁) (ne_of_lt hlt) (ne_of_lt hu₁v₁) (hmem ▸ by decide)
    · have hπi₂_u₁ : π i₂ < π u₁ := hπi₂u₂.trans hπu₂_lt_u₁
      have hbc_i₂ := boxCoord_triple π hi₁u₁ hu₁v₁ hπ₁ (t := i₂)
      have hmem : boxCoord {i₁, u₁, v₁} π i₂ ∈ shadingX4 2 := by
        rw [hbc_i₂]
        simp only [hi21.le, min_eq_left hπu₁v₁.le, hπi₂_u₁.le, ↓reduceIte]
        split_ifs <;> decide
      exact hno₁ i₂ (ne_of_lt hi21) (ne_of_lt (hi21.trans hi₁u₁))
        (ne_of_lt ((hi21.trans hi₁u₁).trans hu₁v₁)) hmem
  subst hu_eq
  exact ⟨unique_first_col_zero (by decide) (by decide) hi₁u₁ hi₂u₂ hu₁v₁ hπ₁ hπ₂ hno₁ hno₂,
    rfl, rfl⟩

theorem meshOccCount_pat132_shadingX4_two_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 (shadingX4 2)) ≤ 1 := by
  refine meshOccCount_pat132_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc132_def] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, hu₁v₁, hπi₁v₁, hπv₁u₁, hno₁⟩
  rcases h₂ with ⟨hi₂u₂, hu₂v₂, hπi₂v₂, hπv₂u₂, hno₂⟩
  have hπ₁ : π i₁ < min (π u₁) (π v₁) := by rw [min_eq_right hπv₁u₁.le]; exact hπi₁v₁
  have hπ₂ : π i₂ < min (π u₂) (π v₂) := by rw [min_eq_right hπv₂u₂.le]; exact hπi₂v₂
  have hv_eq : v₁ = v₂ := le_antisymm (x4_two_le_last hi₂u₂ hu₂v₂ hπ₂ hno₂)
    (x4_two_le_last hi₁u₁ hu₁v₁ hπ₁ hno₁)
  subst hv_eq
  have hu_eq : u₁ = u₂ := by
    wlog hlt : u₁ < u₂ generalizing i₁ u₁ i₂ u₂
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · rfl
      · exact (this i₂ u₂ i₁ u₁ hi₂u₂ hu₂v₂ hπi₂v₂ hπv₂u₂ hno₂
          hi₁u₁ hπ₂ hu₁v₁ hπi₁v₁ hπv₁u₁ hno₁ hπ₁ hgt).symm
    exfalso
    have hi₁_lt_u₂ : i₁ < u₂ := hi₁u₁.trans hlt
    have hne_val : π u₁ ≠ π u₂ := fun h ↦ ne_of_lt hlt (π.injective h)
    rcases lt_or_gt_of_ne hne_val with hu12 | hu21
    · have hi₂_lt_u₁ : i₂ < u₁ := by
        rcases lt_trichotomy i₂ u₁ with h | rfl | h
        · exact h
        · exact absurd (hπi₂v₂.trans hπv₁u₁) (lt_irrefl _)
        · exfalso
          have hi₁_lt_i₂ : i₁ < i₂ := hi₁u₁.trans h
          have hne_i : π i₁ ≠ π i₂ := fun heq ↦ ne_of_lt hi₁_lt_i₂ (π.injective heq)
          rcases lt_or_gt_of_ne hne_i with hi12_v | hi21_v
          · have hmem : boxCoord {i₂, u₂, v₁} π i₁ = (0, 0) := by
              rw [boxCoord_triple π hi₂u₂ hu₂v₂ hπ₂]; simp [hi₁_lt_i₂.le, hi12_v.le]
            exact hno₂ i₁ (ne_of_lt hi₁_lt_i₂) (ne_of_lt hi₁_lt_u₂)
              (ne_of_lt (hi₁u₁.trans hu₁v₁)) (hmem ▸ by decide)
          · have hmem : boxCoord {i₁, u₁, v₁} π i₂ = (2, 0) := by
              rw [boxCoord_triple π hi₁u₁ hu₁v₁ hπ₁]
              simp [not_le_of_gt hi₁_lt_i₂, not_le_of_gt h, (hi₂u₂.trans hu₂v₂).le, hi21_v.le]
            exact hno₁ i₂ (ne_of_gt hi₁_lt_i₂) (ne_of_gt h)
              (ne_of_lt (hi₂u₂.trans hu₂v₂)) (hmem ▸ by decide)
      have hmem : boxCoord {i₂, u₂, v₁} π u₁ = (1, 2) := by
        rw [boxCoord_triple π hi₂u₂ hu₂v₂ hπ₂]
        simp [not_le_of_gt hi₂_lt_u₁, hlt.le, min_eq_right hπv₂u₂.le, max_eq_left hπv₂u₂.le,
          not_le_of_gt (hπi₂v₂.trans hπv₁u₁), not_le_of_gt hπv₁u₁, hu12.le]
      exact hno₂ u₁ (ne_of_gt hi₂_lt_u₁) (ne_of_lt hlt) (ne_of_lt hu₁v₁) (hmem ▸ by decide)
    · have hmem : boxCoord {i₁, u₁, v₁} π u₂ = (2, 2) := by
        rw [boxCoord_triple π hi₁u₁ hu₁v₁ hπ₁]
        simp [not_le_of_gt hi₁_lt_u₂, not_le_of_gt hlt, hu₂v₂.le, min_eq_right hπv₁u₁.le,
          max_eq_left hπv₁u₁.le, not_le_of_gt (hπi₁v₁.trans hπv₂u₂), not_le_of_gt hπv₂u₂, hu21.le]
      exact hno₁ u₂ (ne_of_gt hi₁_lt_u₂) (ne_of_gt hlt) (ne_of_lt hu₂v₂) (hmem ▸ by decide)
  subst hu_eq
  exact ⟨unique_first_col_zero (by decide) (by decide) hi₁u₁ hi₂u₂ hu₁v₁ hπ₁ hπ₂ hno₁ hno₂,
    rfl, rfl⟩

/-- **Theorem 5.2 (`X^(4)_2`)**: joint equidistribution for `shadingX4 2`. -/
theorem isJointlyEquidistributed_shadingX4_two :
    IsJointlyEquidistributed123And132 (shadingX4 2) :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingX4_two_le_one
    meshOccCount_pat132_shadingX4_two_le_one

/-- **Theorem 5.2 (`Y^(4)_2`)**: joint equidistribution for `shadingY4 2`. -/
theorem isJointlyEquidistributed_shadingY4_two :
    IsJointlyEquidistributed123And132 (shadingY4 2) := by
  rw [← transposeShading_shadingX4, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX4_two

theorem meshOccCount_pat123_shadingX4_five_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 (shadingX4 5)) ≤ 1 :=
  (meshOccCount_pat123_anti (by decide : shadingX4 2 ⊆ shadingX4 5) n π).trans
    (meshOccCount_pat123_shadingX4_two_le_one n π)

theorem meshOccCount_pat132_shadingX4_five_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 (shadingX4 5)) ≤ 1 :=
  (meshOccCount_pat132_anti (by decide : shadingX4 2 ⊆ shadingX4 5) n π).trans
    (meshOccCount_pat132_shadingX4_two_le_one n π)

/-- **Theorem 5.5 (`X^(4)_5`)**: joint equidistribution for `shadingX4 5`. -/
theorem isJointlyEquidistributed_shadingX4_five :
    IsJointlyEquidistributed123And132 (shadingX4 5) :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingX4_five_le_one
    meshOccCount_pat132_shadingX4_five_le_one

/-- **Theorem 5.5 (`Y^(4)_5`)**: joint equidistribution for `shadingY4 5`. -/
theorem isJointlyEquidistributed_shadingY4_five :
    IsJointlyEquidistributed123And132 (shadingY4 5) := by
  rw [← transposeShading_shadingX4, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingX4_five

/-- Counterexample in `S₆` to the single-occurrence remark of Section 5.1 (`arXiv:2506.23148`,
line 1349): `312645` contains `2` occurrences of `(123, shadingX4 4)` and `316254` contains
`2` occurrences of `(132, shadingX4 4)`. -/
theorem shadingX4_four_multi_occ_witness_fin6 :
    let π₁ : Equiv.Perm (Fin 6) :=
      (PatternPerm.ofList [3, 1, 2, 6, 4, 5] (by decide) (by decide) (by decide)).perm
    let π₂ : Equiv.Perm (Fin 6) :=
      (PatternPerm.ofList [3, 1, 6, 2, 5, 4] (by decide) (by decide) (by decide)).perm
    π₁.meshCount (pat123 (shadingX4 4)) = 2 ∧
      π₂.meshCount (pat132 (shadingX4 4)) = 2 := by
  decide

end Papers.arxiv_2506_23148
