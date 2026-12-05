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
public import Papers.arxiv_2506_23148.TypeOneSymmetry
public import Papers.arxiv_2506_23148.TypeOneWilf
public import Papers.arxiv_2506_23148.TypeFourSwap

/-!
# Other Minus Antipodal Shadings and Concluding Conjectures (`arXiv:2506.23148`)

Formalizes the remaining minus antipodal `(123, 132)` mesh-pattern pairs and concluding
conjectures of Lv and Zhang (`arXiv:2506.23148`) under standard Lean axioms:

- Exact coordinate-level characterizations, global single-occurrence bounds, inverse-duality
  identities, and joint equidistributions for pairs 113–116 (`shadingPair113` through
  `shadingPair116`).
- Counterexample at `n = 4, (k, ℓ) = (2, 0)` refuting the concluding prose observation that pairs
  113–116 share the full bivariate joint distribution of `{X^(1)_i}_{i=9}^{18}` and
  `{Y^(1)_i}_{i=9}^{18}`, paired with simultaneous-avoidance coincidence (`k = ℓ = 0`) for
  `n ≤ 4`.
- **Conjectured shadings and unconditional transpose dualities**:
  `shadingPair117`..`shadingPair126`, `transposeShading_shadingPair117`..`125`,
  `isMinusAntipodal_pairs117_to_126`, `sameJointDistribution_conjectured_transpose_pairs`.

## Main declarations

- **Pairs 113–116**:
  `isOcc123_shadingPair113_iff`, `isOcc132_shadingPair113_iff`,
  `meshOccCount_pat123_shadingPair113_le_one`, `meshOccCount_pat132_shadingPair113_le_one`,
  `meshOccCount_pat123_shadingPair114_le_one`, `meshOccCount_pat132_shadingPair114_le_one`,
  `isJointlyEquidistributed_shadingPair113`, `isJointlyEquidistributed_shadingPair114`,
  `sameJointDistribution_shadingPair113_114`,
  `isOcc123_shadingPair115_iff`, `isOcc132_shadingPair115_iff`,
  `meshOccCount_pat123_shadingPair115_le_one`, `meshOccCount_pat132_shadingPair115_le_one`,
  `meshOccCount_pat123_shadingPair116_le_one`, `meshOccCount_pat132_shadingPair116_le_one`,
  `isJointlyEquidistributed_shadingPair115`, `isJointlyEquidistributed_shadingPair116`,
  `sameJointDistribution_shadingPair115_116`.
- **Prose-observation disproof and avoidance coincidence**:
  `cardT_eq_zero_of_two_le_pairs113_to_116`, `shadingX1_nine_two_occ_witness_fin4`,
  `not_sameJointDistribution_pairs113_to_116_shadingX1_nine`,
  `not_sameJointDistribution_pairs113_to_116_shadingX1_Y1_nine_to_eighteen`,
  `cardT_le_three_coincidence_pairs113_to_116`,
  `cardT_four_avoidance_coincidence_pairs113_to_116`.
- **Conjectured shadings 117–126, transpose dualities, and conditional conjecture bridges**:
  `shadingPair117`..`shadingPair126`, `transposeShading_shadingPair117`,
  `transposeShading_shadingPair119`, `transposeShading_shadingPair121`,
  `transposeShading_shadingPair123`, `transposeShading_shadingPair125`,
  `isMinusAntipodal_pairs117_to_126`, `sameJointDistribution_conjectured_transpose_pairs`,
  `shadingX4_seven_eq`, `shadingY4_seven_eq`, `shadingX4_eight_eq`, `shadingY4_eight_eq`,
  `conjecture_X4_Y4_seven`, `conjecture_X4_Y4_eight`, `conjecture_pairs_117_118`,
  `conjecture_pairs_119_to_126`.

## Source correspondence

`mesh_pattern_123_132-antipodal-r2.tex` (`arXiv:2506.23148`):
- `\label{sec-other}` / `\label{tab-other-proved-shadings}` (lines 1427–1468):
  pairs 113–114 (`isJointlyEquidistributed_shadingPair113`,
  `isJointlyEquidistributed_shadingPair114`, `sameJointDistribution_shadingPair113_114`) and
  pairs 115–116 (`isJointlyEquidistributed_shadingPair115`,
  `isJointlyEquidistributed_shadingPair116`, `sameJointDistribution_shadingPair115_116`).
- `\label{sec-con}` / `\label{tab-conj}` (lines 1470–1530):
  prose observation on pairs 113–116 (line 1472) and the four open conjectures on
  `X^(4)_7, Y^(4)_7`, `X^(4)_8, Y^(4)_8`, pairs 117–118, and pairs 119–126.

## Formalization notes

In `\label{sec-con}` (`arXiv:2506.23148`, line 1472), the concluding prose remarks that computer
experiments suggest pairs 113 to 116 have the same joint distribution as `{X^(1)_i}_{i=9}^{18}`
and `{Y^(1)_i}_{i=9}^{18}`. Because every permutation contains at most one occurrence of either
pattern in pairs 113–116, `cardT n R k ℓ = 0` whenever `2 ≤ k` or `2 ≤ ℓ`, whereas at `n = 4` the
identity permutation `1234` contains two occurrences of `(123, shadingX1 9)` (`(0, 1, 2)` and
`(0, 1, 3)`), giving `cardT 4 (shadingX1 9) 2 0 = 1`. The simultaneous avoidance counts
`cardT n R 0 0` do agree with `cardT n (shadingX1 9) 0 0` for `n ≤ 4`
(`cardT_four_avoidance_coincidence_pairs113_to_116`).
-/

public section

namespace Papers.arxiv_2506_23148

open PatternPerm Combinatorics Combinatorics.MeshPattern
open scoped Finset

/-! ### Grid-bound and column/row exclusion helpers for pairs 113–116 -/

/-- Every box in `shadingPair113` lies inside `[0, 3]²`. -/
theorem shadingPair113_le_three : ∀ b ∈ shadingPair113, b.1 ≤ 3 ∧ b.2 ≤ 3 := by decide

/-- Every box in `shadingPair114` lies inside `[0, 3]²`. -/
theorem shadingPair114_le_three : ∀ b ∈ shadingPair114, b.1 ≤ 3 ∧ b.2 ≤ 3 := by decide

/-- Every box in `shadingPair115` lies inside `[0, 3]²`. -/
theorem shadingPair115_le_three : ∀ b ∈ shadingPair115, b.1 ≤ 3 ∧ b.2 ≤ 3 := by decide

/-- Every box in `shadingPair116` lies inside `[0, 3]²`. -/
theorem shadingPair116_le_three : ∀ b ∈ shadingPair116, b.1 ≤ 3 ∧ b.2 ≤ 3 := by decide

/-- All four shadings `shadingPair113` through `shadingPair116` are minus antipodal. -/
theorem isMinusAntipodal_pairs113_to_116 :
    (pat123 shadingPair113).IsMinusAntipodalShading ∧
      (pat123 shadingPair114).IsMinusAntipodalShading ∧
      (pat123 shadingPair115).IsMinusAntipodalShading ∧
      (pat123 shadingPair116).IsMinusAntipodalShading := by
  decide

private lemma le_last_of_col_three_all {n : ℕ} {R : Finset (ℕ × ℕ)}
    (h30 : (3, 0) ∈ R) (h31 : (3, 1) ∈ R) (h32 : (3, 2) ∈ R) (h33 : (3, 3) ∈ R)
    {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ s : Fin n, s ≠ i → s ≠ u → s ≠ v → boxCoord {i, u, v} π s ∉ R)
    (t : Fin n) : t ≤ v := by
  by_contra hgt
  have hvt : v < t := not_le.mp hgt
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  have hx : (boxCoord {i, u, v} π t).1 = 3 := by
    rw [hbc]
    simp [not_le_of_gt (hiu.trans (huv.trans hvt)), not_le_of_gt (huv.trans hvt),
      not_le_of_gt hvt]
  have hy : (boxCoord {i, u, v} π t).2 ≤ 3 := by
    rw [hbc]; dsimp only; split_ifs <;> omega
  have hmem : boxCoord {i, u, v} π t ∈ R := by
    rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
    rw [hpt] at hx hy; dsimp only at hx hy; subst hx
    have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl; exacts [h30, h31, h32, h33]
  exact hno t (ne_of_gt (hiu.trans (huv.trans hvt))) (ne_of_gt (huv.trans hvt))
    (ne_of_gt hvt) hmem

private lemma val_adj_of_row_two_all {n : ℕ} {R : Finset (ℕ × ℕ)}
    (h02 : (0, 2) ∈ R) (h12 : (1, 2) ∈ R) (h22 : (2, 2) ∈ R) (h32 : (3, 2) ∈ R)
    {π : Equiv.Perm (Fin n)} {i u v : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hno : ∀ s : Fin n, s ≠ i → s ≠ u → s ≠ v → boxCoord {i, u, v} π s ∉ R) :
    (max (π u) (π v)).val = (min (π u) (π v)).val + 1 := by
  have hne_uv : π u ≠ π v := fun h ↦ ne_of_lt huv (π.injective h)
  have hmin_lt_max : (min (π u) (π v)).val < (max (π u) (π v)).val := by
    rcases lt_or_gt_of_ne hne_uv with h | h
    · simpa [min_eq_left h.le, max_eq_right h.le] using h
    · simpa [min_eq_right h.le, max_eq_left h.le] using h
  by_contra hne
  have hgt : (min (π u) (π v)).val + 1 < (max (π u) (π v)).val := by omega
  let w : Fin n := ⟨(min (π u) (π v)).val + 1, hgt.trans (max (π u) (π v)).isLt⟩
  let t : Fin n := π.symm w
  have hπt : π t = w := Equiv.apply_symm_apply π w
  have hmin_lt_t : min (π u) (π v) < π t := by
    rw [hπt, Fin.lt_def]; dsimp [w]; omega
  have ht_lt_max : π t < max (π u) (π v) := by
    rw [hπt, Fin.lt_def]; exact hgt
  have hti : t ≠ i := fun h ↦ ne_of_gt (hπ.trans hmin_lt_t) (congrArg π h)
  have htu : t ≠ u := by
    intro h
    have heq : (π t).val = (π u).val := congrArg (fun x ↦ (π x).val) h
    rcases min_choice (π u) (π v) with hm | hm <;>
      rcases max_choice (π u) (π v) with hM | hM <;> omega
  have htv : t ≠ v := by
    intro h
    have heq : (π t).val = (π v).val := congrArg (fun x ↦ (π x).val) h
    rcases min_choice (π u) (π v) with hm | hm <;>
      rcases max_choice (π u) (π v) with hM | hM <;> omega
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  have hy : (boxCoord {i, u, v} π t).2 = 2 := by
    rw [hbc]
    simp [not_le_of_gt (hπ.trans hmin_lt_t), not_le_of_gt hmin_lt_t, ht_lt_max.le]
  have hx : (boxCoord {i, u, v} π t).1 ≤ 3 := by
    rw [hbc]; dsimp only; split_ifs <;> omega
  have hmem : boxCoord {i, u, v} π t ∈ R := by
    rcases hpt : boxCoord {i, u, v} π t with ⟨x, y⟩
    rw [hpt] at hx hy; dsimp only at hx hy; subst hy
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl; exacts [h02, h12, h22, h32]
  exact hno t hti htu htv hmem

private lemma lt_of_lt_succ_val_of_ne {n : ℕ} {π : Equiv.Perm (Fin n)} {s u v : Fin n}
    (hsv : s ≠ v) (hadj : (π u).val = (π v).val + 1) (hπsu : π s < π u) :
    π s < π v := by
  have hne : (π s).val ≠ (π v).val := fun h ↦ hsv (π.injective (Fin.ext h))
  have _hlt : (π s).val < (π u).val := hπsu
  exact Fin.lt_def.mpr (by omega)

private lemma boxCoord_not_pair113_of_max {n : ℕ} {π : Equiv.Perm (Fin n)} {i u v t : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hadj : (max (π u) (π v)).val = (min (π u) (π v)).val + 1)
    (htv_lt : t < v) (htu : t ≠ u) (htv : t ≠ v)
    (hmax_min : t < u → π t ≤ min (π u) (π v) → π t ≤ π i) :
    boxCoord {i, u, v} π t ∉ shadingPair113 := by
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  have hne_u : (π t).val ≠ (π u).val := fun h ↦ htu (π.injective (Fin.ext h))
  have hne_v : (π t).val ≠ (π v).val := fun h ↦ htv (π.injective (Fin.ext h))
  have hne_min : (π t).val ≠ (min (π u) (π v)).val := by
    rcases min_choice (π u) (π v) with hm | hm <;> omega
  have hne_max : (π t).val ≠ (max (π u) (π v)).val := by
    rcases max_choice (π u) (π v) with hM | hM <;> omega
  rcases lt_or_gt_of_ne htu with htu_lt | hut_lt
  · by_cases htm : π t ≤ min (π u) (π v)
    · have hti_le : π t ≤ π i := hmax_min htu_lt htm
      rw [hbc]
      simp only [htu_lt.le, hti_le, ↓reduceIte]
      split_ifs <;> decide
    · have hgt_max : ¬ (π t ≤ max (π u) (π v)) := by
        have _hgt_min : (min (π u) (π v)).val < (π t).val := not_le.mp htm
        rw [Fin.le_def]; omega
      have hgt_i : ¬ (π t ≤ π i) := fun h ↦ htm (h.trans hπ.le)
      rw [hbc]
      simp only [htu_lt.le, hgt_i, htm, hgt_max, ↓reduceIte]
      split_ifs <;> decide
  · have hnot_i : ¬ (t ≤ i) := not_le_of_gt (hiu.trans hut_lt)
    have hnot_u : ¬ (t ≤ u) := not_le_of_gt hut_lt
    by_cases htm : π t ≤ min (π u) (π v)
    · rw [hbc]
      simp only [hnot_i, hnot_u, htv_lt.le, htm, ↓reduceIte]
      split_ifs <;> decide
    · have hgt_max : ¬ (π t ≤ max (π u) (π v)) := by
        have _hgt_min : (min (π u) (π v)).val < (π t).val := not_le.mp htm
        rw [Fin.le_def]; omega
      have hgt_i : ¬ (π t ≤ π i) := fun h ↦ htm (h.trans hπ.le)
      rw [hbc]
      simp only [hnot_i, hnot_u, htv_lt.le, hgt_i, htm, hgt_max, ↓reduceIte]
      decide

private lemma boxCoord_not_pair115_of_rightmost {n : ℕ} {π : Equiv.Perm (Fin n)}
    {i u v t : Fin n}
    (hiu : i < u) (huv : u < v) (hπ : π i < min (π u) (π v))
    (hadj : (max (π u) (π v)).val = (min (π u) (π v)).val + 1)
    (htv_lt : t < v) (htu : t ≠ u) (htv : t ≠ v)
    (hmax_pos : t < u → π t ≤ min (π u) (π v) → t ≤ i) :
    boxCoord {i, u, v} π t ∉ shadingPair115 := by
  have hbc := boxCoord_triple π hiu huv hπ (t := t)
  have hne_u : (π t).val ≠ (π u).val := fun h ↦ htu (π.injective (Fin.ext h))
  have hne_v : (π t).val ≠ (π v).val := fun h ↦ htv (π.injective (Fin.ext h))
  have hne_max : (π t).val ≠ (max (π u) (π v)).val := by
    rcases max_choice (π u) (π v) with hM | hM <;> omega
  rcases lt_or_gt_of_ne htu with htu_lt | hut_lt
  · by_cases htm : π t ≤ min (π u) (π v)
    · have hti_le : t ≤ i := hmax_pos htu_lt htm
      rw [hbc]
      simp only [hti_le, htm, ↓reduceIte]
      split_ifs <;> decide
    · have hgt_max : ¬ (π t ≤ max (π u) (π v)) := by
        have _hgt_min : (min (π u) (π v)).val < (π t).val := not_le.mp htm
        rw [Fin.le_def]; omega
      have hgt_i : ¬ (π t ≤ π i) := fun h ↦ htm (h.trans hπ.le)
      rw [hbc]
      simp only [htu_lt.le, hgt_i, htm, hgt_max, ↓reduceIte]
      split_ifs <;> decide
  · have hnot_i : ¬ (t ≤ i) := not_le_of_gt (hiu.trans hut_lt)
    have hnot_u : ¬ (t ≤ u) := not_le_of_gt hut_lt
    by_cases htm : π t ≤ min (π u) (π v)
    · rw [hbc]
      simp only [hnot_i, hnot_u, htv_lt.le, htm, ↓reduceIte]
      split_ifs <;> decide
    · have hgt_max : ¬ (π t ≤ max (π u) (π v)) := by
        have _hgt_min : (min (π u) (π v)).val < (π t).val := not_le.mp htm
        rw [Fin.le_def]; omega
      have hgt_i : ¬ (π t ≤ π i) := fun h ↦ htm (h.trans hπ.le)
      rw [hbc]
      simp only [hnot_i, hnot_u, htv_lt.le, hgt_i, htm, hgt_max, ↓reduceIte]
      decide

/-! ### Pairs 113 and 114: exact characterization, uniqueness, and joint equidistribution -/

/-- An index triple `(i, u, v)` is an occurrence of `(123, shadingPair113)` in `π` if and only if
`v` is the last index, `(π v).val = (π u).val + 1`, and `π i` is the largest entry to the left of
`u` that is smaller than `π u`. -/
theorem isOcc123_shadingPair113_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc123 shadingPair113 π i u v ↔
      i < u ∧ u < v ∧ (∀ t : Fin n, t ≤ v) ∧ (π v).val = (π u).val + 1 ∧
        π i < π u ∧ ∀ s : Fin n, s < u → π s < π u → π s ≤ π i := by
  rw [isOcc123_def]
  constructor
  · rintro ⟨hiu, huv, hπiu, hπuv, hno⟩
    have hπ : π i < min (π u) (π v) := by rw [min_eq_left hπuv.le]; exact hπiu
    have hv := le_last_of_col_three_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    have hadj := val_adj_of_row_two_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    rw [max_eq_right hπuv.le, min_eq_left hπuv.le] at hadj
    refine ⟨hiu, huv, hv, hadj, hπiu, fun s hsu hπsu ↦ ?_⟩
    by_cases hsi : s = i
    · subst hsi; exact le_rfl
    · by_contra hgt
      have hπis : π i < π s := not_le.mp hgt
      have hbc := boxCoord_triple π hiu huv hπ (t := s)
      have hy : (boxCoord {i, u, v} π s).2 = 1 := by
        rw [hbc]; simp [not_le_of_gt hπis, min_eq_left hπuv.le, hπsu.le]
      have hx : (boxCoord {i, u, v} π s).1 = 0 ∨ (boxCoord {i, u, v} π s).1 = 1 := by
        rw [hbc]; dsimp only; simp only [hsu.le, ↓reduceIte]; split_ifs <;> omega
      have hmem : boxCoord {i, u, v} π s ∈ shadingPair113 := by
        rcases hpt : boxCoord {i, u, v} π s with ⟨x, y⟩
        rw [hpt] at hx hy; dsimp only at hx hy; subst hy
        rcases hx with rfl | rfl <;> decide
      exact hno s hsi (ne_of_lt hsu) (ne_of_lt (hsu.trans huv)) hmem
  · rintro ⟨hiu, huv, hv, hadj, hπiu, hmax⟩
    have hπuv : π u < π v := Fin.lt_def.mpr (by omega)
    have hπ : π i < min (π u) (π v) := by rw [min_eq_left hπuv.le]; exact hπiu
    have hadj' : (max (π u) (π v)).val = (min (π u) (π v)).val + 1 := by
      rwa [max_eq_right hπuv.le, min_eq_left hπuv.le]
    refine ⟨hiu, huv, hπiu, hπuv, fun t _ htu htv ↦
      boxCoord_not_pair113_of_max hiu huv hπ hadj' (lt_of_le_of_ne (hv t) htv) htu htv ?_⟩
    intro htu_lt htm
    rw [min_eq_left hπuv.le] at htm
    exact hmax t htu_lt (lt_of_le_of_ne htm fun h ↦ htu (π.injective h))

/-- An index triple `(i, u, v)` is an occurrence of `(132, shadingPair113)` in `π` if and only if
`v` is the last index, `(π u).val = (π v).val + 1`, and `π i` is the largest entry to the left of
`u` that is smaller than `π u`. -/
theorem isOcc132_shadingPair113_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc132 shadingPair113 π i u v ↔
      i < u ∧ u < v ∧ (∀ t : Fin n, t ≤ v) ∧ (π u).val = (π v).val + 1 ∧
        π i < π u ∧ ∀ s : Fin n, s < u → π s < π u → π s ≤ π i := by
  rw [isOcc132_def]
  constructor
  · rintro ⟨hiu, huv, hπiv, hπvu, hno⟩
    have hπ : π i < min (π u) (π v) := by rw [min_eq_right hπvu.le]; exact hπiv
    have hv := le_last_of_col_three_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    have hadj := val_adj_of_row_two_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    rw [max_eq_left hπvu.le, min_eq_right hπvu.le] at hadj
    refine ⟨hiu, huv, hv, hadj, hπiv.trans hπvu, fun s hsu hπsu ↦ ?_⟩
    have hπsv : π s < π v := lt_of_lt_succ_val_of_ne (ne_of_lt (hsu.trans huv)) hadj hπsu
    by_cases hsi : s = i
    · subst hsi; exact le_rfl
    · by_contra hgt
      have hπis : π i < π s := not_le.mp hgt
      have hbc := boxCoord_triple π hiu huv hπ (t := s)
      have hy : (boxCoord {i, u, v} π s).2 = 1 := by
        rw [hbc]; simp [not_le_of_gt hπis, min_eq_right hπvu.le, hπsv.le]
      have hx : (boxCoord {i, u, v} π s).1 = 0 ∨ (boxCoord {i, u, v} π s).1 = 1 := by
        rw [hbc]; dsimp only; simp only [hsu.le, ↓reduceIte]; split_ifs <;> omega
      have hmem : boxCoord {i, u, v} π s ∈ shadingPair113 := by
        rcases hpt : boxCoord {i, u, v} π s with ⟨x, y⟩
        rw [hpt] at hx hy; dsimp only at hx hy; subst hy
        rcases hx with rfl | rfl <;> decide
      exact hno s hsi (ne_of_lt hsu) (ne_of_lt (hsu.trans huv)) hmem
  · rintro ⟨hiu, huv, hv, hadj, hπiu, hmax⟩
    have hπvu : π v < π u := Fin.lt_def.mpr (by omega)
    have hπiv : π i < π v := lt_of_lt_succ_val_of_ne (ne_of_lt (hiu.trans huv)) hadj hπiu
    have hπ : π i < min (π u) (π v) := by rw [min_eq_right hπvu.le]; exact hπiv
    have hadj' : (max (π u) (π v)).val = (min (π u) (π v)).val + 1 := by
      rwa [max_eq_left hπvu.le, min_eq_right hπvu.le]
    refine ⟨hiu, huv, hπiv, hπvu, fun t _ htu htv ↦
      boxCoord_not_pair113_of_max hiu huv hπ hadj' (lt_of_le_of_ne (hv t) htv) htu htv ?_⟩
    intro htu_lt htm
    rw [min_eq_right hπvu.le] at htm
    exact hmax t htu_lt (htm.trans_lt hπvu)

/-- Every permutation in `S_n` contains at most one occurrence of `(123, shadingPair113)`. -/
theorem meshOccCount_pat123_shadingPair113_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 shadingPair113) ≤ 1 := by
  refine meshOccCount_pat123_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc123_shadingPair113_iff] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, _, hv₁, hadj₁, hπ₁, hmax₁⟩
  rcases h₂ with ⟨hi₂u₂, _, hv₂, hadj₂, hπ₂, hmax₂⟩
  have hv_eq : v₁ = v₂ := le_antisymm (hv₂ v₁) (hv₁ v₂)
  subst hv_eq
  have hu_eq : u₁ = u₂ := π.injective (Fin.ext (by omega))
  subst hu_eq
  have hi_eq : i₁ = i₂ :=
    π.injective (le_antisymm (hmax₂ i₁ hi₁u₁ hπ₁) (hmax₁ i₂ hi₂u₂ hπ₂))
  exact ⟨hi_eq, rfl, rfl⟩

/-- Every permutation in `S_n` contains at most one occurrence of `(132, shadingPair113)`. -/
theorem meshOccCount_pat132_shadingPair113_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 shadingPair113) ≤ 1 := by
  refine meshOccCount_pat132_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc132_shadingPair113_iff] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, _, hv₁, hadj₁, hπ₁, hmax₁⟩
  rcases h₂ with ⟨hi₂u₂, _, hv₂, hadj₂, hπ₂, hmax₂⟩
  have hv_eq : v₁ = v₂ := le_antisymm (hv₂ v₁) (hv₁ v₂)
  subst hv_eq
  have hu_eq : u₁ = u₂ := π.injective (Fin.ext (by omega))
  subst hu_eq
  have hi_eq : i₁ = i₂ :=
    π.injective (le_antisymm (hmax₂ i₁ hi₁u₁ hπ₁) (hmax₁ i₂ hi₂u₂ hπ₂))
  exact ⟨hi_eq, rfl, rfl⟩

/-- The mesh patterns `(123, shadingPair113)` and `(132, shadingPair113)` are jointly
equidistributed across `S_n` for all `n`. -/
theorem isJointlyEquidistributed_shadingPair113 :
    IsJointlyEquidistributed123And132 shadingPair113 :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingPair113_le_one
    meshOccCount_pat132_shadingPair113_le_one

/-- The `(123, 132)` pairs shaded by `shadingPair113` and `shadingPair114` have the same joint
distribution via group inversion. -/
theorem sameJointDistribution_shadingPair113_114 :
    SameJointDistribution123And132 shadingPair113 shadingPair114 := by
  rw [← transposeShading_shadingPair113]
  exact sameJointDistribution123And132_transposeShading

/-- The mesh patterns `(123, shadingPair114)` and `(132, shadingPair114)` are jointly
equidistributed across `S_n` for all `n`. -/
theorem isJointlyEquidistributed_shadingPair114 :
    IsJointlyEquidistributed123And132 shadingPair114 := by
  rw [← transposeShading_shadingPair113, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingPair113

/-! ### Pairs 115 and 116: exact characterization, uniqueness, and joint equidistribution -/

/-- An index triple `(i, u, v)` is an occurrence of `(123, shadingPair115)` in `π` if and only if
`v` is the last index, `(π v).val = (π u).val + 1`, and `i` is the rightmost position to the left
of `u` whose entry is smaller than `π u`. -/
theorem isOcc123_shadingPair115_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc123 shadingPair115 π i u v ↔
      i < u ∧ u < v ∧ (∀ t : Fin n, t ≤ v) ∧ (π v).val = (π u).val + 1 ∧
        π i < π u ∧ ∀ s : Fin n, s < u → π s < π u → s ≤ i := by
  rw [isOcc123_def]
  constructor
  · rintro ⟨hiu, huv, hπiu, hπuv, hno⟩
    have hπ : π i < min (π u) (π v) := by rw [min_eq_left hπuv.le]; exact hπiu
    have hv := le_last_of_col_three_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    have hadj := val_adj_of_row_two_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    rw [max_eq_right hπuv.le, min_eq_left hπuv.le] at hadj
    refine ⟨hiu, huv, hv, hadj, hπiu, fun s hsu hπsu ↦ ?_⟩
    by_contra hgt
    have his : i < s := not_le.mp hgt
    have hbc := boxCoord_triple π hiu huv hπ (t := s)
    have hx : (boxCoord {i, u, v} π s).1 = 1 := by
      rw [hbc]; simp [not_le_of_gt his, hsu.le]
    have hy : (boxCoord {i, u, v} π s).2 = 0 ∨ (boxCoord {i, u, v} π s).2 = 1 := by
      rw [hbc]; dsimp only; simp only [min_eq_left hπuv.le, hπsu.le, ↓reduceIte]
      split_ifs <;> omega
    have hmem : boxCoord {i, u, v} π s ∈ shadingPair115 := by
      rcases hpt : boxCoord {i, u, v} π s with ⟨x, y⟩
      rw [hpt] at hx hy; dsimp only at hx hy; subst hx
      rcases hy with rfl | rfl <;> decide
    exact hno s (ne_of_gt his) (ne_of_lt hsu) (ne_of_lt (hsu.trans huv)) hmem
  · rintro ⟨hiu, huv, hv, hadj, hπiu, hmax⟩
    have hπuv : π u < π v := Fin.lt_def.mpr (by omega)
    have hπ : π i < min (π u) (π v) := by rw [min_eq_left hπuv.le]; exact hπiu
    have hadj' : (max (π u) (π v)).val = (min (π u) (π v)).val + 1 := by
      rwa [max_eq_right hπuv.le, min_eq_left hπuv.le]
    refine ⟨hiu, huv, hπiu, hπuv, fun t _ htu htv ↦
      boxCoord_not_pair115_of_rightmost hiu huv hπ hadj' (lt_of_le_of_ne (hv t) htv) htu htv ?_⟩
    intro htu_lt htm
    rw [min_eq_left hπuv.le] at htm
    exact hmax t htu_lt (lt_of_le_of_ne htm fun h ↦ htu (π.injective h))

/-- An index triple `(i, u, v)` is an occurrence of `(132, shadingPair115)` in `π` if and only if
`v` is the last index, `(π u).val = (π v).val + 1`, and `i` is the rightmost position to the left
of `u` whose entry is smaller than `π u`. -/
theorem isOcc132_shadingPair115_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (i u v : Fin n) :
    IsOcc132 shadingPair115 π i u v ↔
      i < u ∧ u < v ∧ (∀ t : Fin n, t ≤ v) ∧ (π u).val = (π v).val + 1 ∧
        π i < π u ∧ ∀ s : Fin n, s < u → π s < π u → s ≤ i := by
  rw [isOcc132_def]
  constructor
  · rintro ⟨hiu, huv, hπiv, hπvu, hno⟩
    have hπ : π i < min (π u) (π v) := by rw [min_eq_right hπvu.le]; exact hπiv
    have hv := le_last_of_col_three_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    have hadj := val_adj_of_row_two_all (by decide) (by decide) (by decide) (by decide)
      hiu huv hπ hno
    rw [max_eq_left hπvu.le, min_eq_right hπvu.le] at hadj
    refine ⟨hiu, huv, hv, hadj, hπiv.trans hπvu, fun s hsu hπsu ↦ ?_⟩
    have hπsv : π s < π v := lt_of_lt_succ_val_of_ne (ne_of_lt (hsu.trans huv)) hadj hπsu
    by_contra hgt
    have his : i < s := not_le.mp hgt
    have hbc := boxCoord_triple π hiu huv hπ (t := s)
    have hx : (boxCoord {i, u, v} π s).1 = 1 := by
      rw [hbc]; simp [not_le_of_gt his, hsu.le]
    have hy : (boxCoord {i, u, v} π s).2 = 0 ∨ (boxCoord {i, u, v} π s).2 = 1 := by
      rw [hbc]; dsimp only; simp only [min_eq_right hπvu.le, hπsv.le, ↓reduceIte]
      split_ifs <;> omega
    have hmem : boxCoord {i, u, v} π s ∈ shadingPair115 := by
      rcases hpt : boxCoord {i, u, v} π s with ⟨x, y⟩
      rw [hpt] at hx hy; dsimp only at hx hy; subst hx
      rcases hy with rfl | rfl <;> decide
    exact hno s (ne_of_gt his) (ne_of_lt hsu) (ne_of_lt (hsu.trans huv)) hmem
  · rintro ⟨hiu, huv, hv, hadj, hπiu, hmax⟩
    have hπvu : π v < π u := Fin.lt_def.mpr (by omega)
    have hπiv : π i < π v := lt_of_lt_succ_val_of_ne (ne_of_lt (hiu.trans huv)) hadj hπiu
    have hπ : π i < min (π u) (π v) := by rw [min_eq_right hπvu.le]; exact hπiv
    have hadj' : (max (π u) (π v)).val = (min (π u) (π v)).val + 1 := by
      rwa [max_eq_left hπvu.le, min_eq_right hπvu.le]
    refine ⟨hiu, huv, hπiv, hπvu, fun t _ htu htv ↦
      boxCoord_not_pair115_of_rightmost hiu huv hπ hadj' (lt_of_le_of_ne (hv t) htv) htu htv ?_⟩
    intro htu_lt htm
    rw [min_eq_right hπvu.le] at htm
    exact hmax t htu_lt (htm.trans_lt hπvu)

/-- Every permutation in `S_n` contains at most one occurrence of `(123, shadingPair115)`. -/
theorem meshOccCount_pat123_shadingPair115_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 shadingPair115) ≤ 1 := by
  refine meshOccCount_pat123_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc123_shadingPair115_iff] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, _, hv₁, hadj₁, hπ₁, hmax₁⟩
  rcases h₂ with ⟨hi₂u₂, _, hv₂, hadj₂, hπ₂, hmax₂⟩
  have hv_eq : v₁ = v₂ := le_antisymm (hv₂ v₁) (hv₁ v₂)
  subst hv_eq
  have hu_eq : u₁ = u₂ := π.injective (Fin.ext (by omega))
  subst hu_eq
  exact ⟨le_antisymm (hmax₂ i₁ hi₁u₁ hπ₁) (hmax₁ i₂ hi₂u₂ hπ₂), rfl, rfl⟩

/-- Every permutation in `S_n` contains at most one occurrence of `(132, shadingPair115)`. -/
theorem meshOccCount_pat132_shadingPair115_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 shadingPair115) ≤ 1 := by
  refine meshOccCount_pat132_le_one_of_unique fun i₁ u₁ v₁ i₂ u₂ v₂ h₁ h₂ ↦ ?_
  rw [isOcc132_shadingPair115_iff] at h₁ h₂
  rcases h₁ with ⟨hi₁u₁, _, hv₁, hadj₁, hπ₁, hmax₁⟩
  rcases h₂ with ⟨hi₂u₂, _, hv₂, hadj₂, hπ₂, hmax₂⟩
  have hv_eq : v₁ = v₂ := le_antisymm (hv₂ v₁) (hv₁ v₂)
  subst hv_eq
  have hu_eq : u₁ = u₂ := π.injective (Fin.ext (by omega))
  subst hu_eq
  exact ⟨le_antisymm (hmax₂ i₁ hi₁u₁ hπ₁) (hmax₁ i₂ hi₂u₂ hπ₂), rfl, rfl⟩

/-- The mesh patterns `(123, shadingPair115)` and `(132, shadingPair115)` are jointly
equidistributed across `S_n` for all `n`. -/
theorem isJointlyEquidistributed_shadingPair115 :
    IsJointlyEquidistributed123And132 shadingPair115 :=
  isJointlyEquidistributed123And132_of_occ_le_one
    meshOccCount_pat123_shadingPair115_le_one
    meshOccCount_pat132_shadingPair115_le_one

/-- The `(123, 132)` pairs shaded by `shadingPair115` and `shadingPair116` have the same joint
distribution via group inversion. -/
theorem sameJointDistribution_shadingPair115_116 :
    SameJointDistribution123And132 shadingPair115 shadingPair116 := by
  rw [← transposeShading_shadingPair115]
  exact sameJointDistribution123And132_transposeShading

/-- The mesh patterns `(123, shadingPair116)` and `(132, shadingPair116)` are jointly
equidistributed across `S_n` for all `n`. -/
theorem isJointlyEquidistributed_shadingPair116 :
    IsJointlyEquidistributed123And132 shadingPair116 := by
  rw [← transposeShading_shadingPair115, isJointlyEquidistributed123And132_transposeShading_iff]
  exact isJointlyEquidistributed_shadingPair115

/-! ### Disproof of the concluding prose observation on pairs 113–116 and avoidance coincidence -/

private lemma cardT_eq_of_sameJointDistribution {R S : Finset (ℕ × ℕ)}
    (h : SameJointDistribution123And132 R S) (n k ℓ : ℕ) :
    cardT n R k ℓ = cardT n S k ℓ := by
  rw [cardT_def, cardT_def, pat123_def, pat132_def, pat123_def, pat132_def]
  exact (sameJointDist_def _ _ _ _).mp ((sameJointDistribution123And132_iff R S).mp h) n k ℓ

private lemma cardT_eq_zero_of_occ_le_one {R : Finset (ℕ × ℕ)}
    (h123 : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π.meshCount (pat123 R) ≤ 1)
    (h132 : ∀ (n : ℕ) (π : Equiv.Perm (Fin n)), π.meshCount (pat132 R) ≤ 1)
    {n k ℓ : ℕ} (hkℓ : 2 ≤ k ∨ 2 ≤ ℓ) :
    cardT n R k ℓ = 0 := by
  rw [← card_setT, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [mem_setT] at hπ
  have c1 := h123 n π
  have c2 := h132 n π
  omega

/-- For each of `shadingPair113` through `shadingPair116`, every joint-distribution coefficient
`cardT n R k ℓ` with `2 ≤ k` or `2 ≤ ℓ` vanishes identically across all `n`. -/
theorem cardT_eq_zero_of_two_le_pairs113_to_116 {n k ℓ : ℕ} (hkℓ : 2 ≤ k ∨ 2 ≤ ℓ)
    {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ)))) :
    cardT n R k ℓ = 0 := by
  have h113 : cardT n shadingPair113 k ℓ = 0 :=
    cardT_eq_zero_of_occ_le_one meshOccCount_pat123_shadingPair113_le_one
      meshOccCount_pat132_shadingPair113_le_one hkℓ
  have h115 : cardT n shadingPair115 k ℓ = 0 :=
    cardT_eq_zero_of_occ_le_one meshOccCount_pat123_shadingPair115_le_one
      meshOccCount_pat132_shadingPair115_le_one hkℓ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact h113
  · rw [← cardT_eq_of_sameJointDistribution sameJointDistribution_shadingPair113_114, h113]
  · exact h115
  · rw [← cardT_eq_of_sameJointDistribution sameJointDistribution_shadingPair115_116, h115]

private lemma meshOccCount_le_one_of_cardT_zero {n : ℕ} {R : Finset (ℕ × ℕ)}
    (h0 : ∀ k ℓ : ℕ, 2 ≤ k ∨ 2 ≤ ℓ → cardT n R k ℓ = 0) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 R) ≤ 1 ∧ π.meshCount (pat132 R) ≤ 1 := by
  have hmem : π ∈ setT n R (π.meshCount (pat123 R)) (π.meshCount (pat132 R)) := by
    rw [mem_setT]; exact ⟨rfl, rfl⟩
  have hpos : 0 < cardT n R (π.meshCount (pat123 R)) (π.meshCount (pat132 R)) := by
    rw [← card_setT]; exact Finset.card_pos.mpr ⟨π, hmem⟩
  constructor
  · by_contra hgt
    have := h0 (π.meshCount (pat123 R)) (π.meshCount (pat132 R)) (Or.inl (by omega))
    omega
  · by_contra hgt
    have := h0 (π.meshCount (pat123 R)) (π.meshCount (pat132 R)) (Or.inr (by omega))
    omega

/-- Every permutation in `S_n` contains at most one occurrence of `(123, shadingPair114)`. -/
theorem meshOccCount_pat123_shadingPair114_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 shadingPair114) ≤ 1 :=
  (meshOccCount_le_one_of_cardT_zero (fun _ _ hkℓ ↦ cardT_eq_zero_of_two_le_pairs113_to_116 hkℓ
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) π).1

/-- Every permutation in `S_n` contains at most one occurrence of `(132, shadingPair114)`. -/
theorem meshOccCount_pat132_shadingPair114_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 shadingPair114) ≤ 1 :=
  (meshOccCount_le_one_of_cardT_zero (fun _ _ hkℓ ↦ cardT_eq_zero_of_two_le_pairs113_to_116 hkℓ
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) π).2

/-- Every permutation in `S_n` contains at most one occurrence of `(123, shadingPair116)`. -/
theorem meshOccCount_pat123_shadingPair116_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat123 shadingPair116) ≤ 1 :=
  (meshOccCount_le_one_of_cardT_zero (fun _ _ hkℓ ↦ cardT_eq_zero_of_two_le_pairs113_to_116 hkℓ
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) π).1

/-- Every permutation in `S_n` contains at most one occurrence of `(132, shadingPair116)`. -/
theorem meshOccCount_pat132_shadingPair116_le_one (n : ℕ) (π : Equiv.Perm (Fin n)) :
    π.meshCount (pat132 shadingPair116) ≤ 1 :=
  (meshOccCount_le_one_of_cardT_zero (fun _ _ hkℓ ↦ cardT_eq_zero_of_two_le_pairs113_to_116 hkℓ
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) π).2

/-- Explicit `S₄` witness separating `shadingX1 9` from pairs 113–116: the identity permutation
`1234` contains `2` occurrences of `(123, shadingX1 9)` and `0` occurrences of
`(132, shadingX1 9)`, and `cardT 4 (shadingX1 9) 2 0 = 1`. -/
theorem shadingX1_nine_two_occ_witness_fin4 :
    (1 : Equiv.Perm (Fin 4)).meshCount (pat123 (shadingX1 9)) = 2 ∧
      (1 : Equiv.Perm (Fin 4)).meshCount (pat132 (shadingX1 9)) = 0 ∧
      cardT 4 (shadingX1 9) 2 0 = 1 := by
  rw [cardT_def]
  decide

private lemma not_sameJointDistribution_of_cardT_four_two_zero {R S : Finset (ℕ × ℕ)}
    (hR : cardT 4 R 2 0 = 0) (hS : cardT 4 S 2 0 = 1) :
    ¬ SameJointDistribution123And132 R S := by
  intro h
  have heq := cardT_eq_of_sameJointDistribution h 4 2 0
  omega

/-- None of the four pairs 113–116 shares the joint distribution of `shadingX1 9`. -/
theorem not_sameJointDistribution_pairs113_to_116_shadingX1_nine :
    ¬ SameJointDistribution123And132 shadingPair113 (shadingX1 9) ∧
      ¬ SameJointDistribution123And132 shadingPair114 (shadingX1 9) ∧
      ¬ SameJointDistribution123And132 shadingPair115 (shadingX1 9) ∧
      ¬ SameJointDistribution123And132 shadingPair116 (shadingX1 9) := by
  have hX := shadingX1_nine_two_occ_witness_fin4.2.2
  have hm1 : shadingPair113 ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ))) := Finset.mem_insert_self _ _
  have hm2 : shadingPair114 ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ))) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm3 : shadingPair115 ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ))) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hm4 : shadingPair116 ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ))) :=
    Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact ⟨not_sameJointDistribution_of_cardT_four_two_zero
      (cardT_eq_zero_of_two_le_pairs113_to_116 (Or.inl le_rfl) hm1) hX,
    not_sameJointDistribution_of_cardT_four_two_zero
      (cardT_eq_zero_of_two_le_pairs113_to_116 (Or.inl le_rfl) hm2) hX,
    not_sameJointDistribution_of_cardT_four_two_zero
      (cardT_eq_zero_of_two_le_pairs113_to_116 (Or.inl le_rfl) hm3) hX,
    not_sameJointDistribution_of_cardT_four_two_zero
      (cardT_eq_zero_of_two_le_pairs113_to_116 (Or.inl le_rfl) hm4) hX⟩

private lemma cardT_four_two_zero_shadingX1_nine_to_eighteen {j : ℕ}
    (hj9 : 9 ≤ j) (hj18 : j ≤ 18) :
    cardT 4 (shadingX1 j) 2 0 = 1 := by
  rw [cardT_def]
  match j with
  | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => decide
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 19 => omega

/-- None of `shadingPair113` through `shadingPair116` has the same joint distribution as any
`shadingX1 j` or `shadingY1 j` for `9 ≤ j ≤ 18`. -/
theorem not_sameJointDistribution_pairs113_to_116_shadingX1_Y1_nine_to_eighteen
    {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ))))
    {j : ℕ} (hj9 : 9 ≤ j) (hj18 : j ≤ 18) :
    ¬ SameJointDistribution123And132 R (shadingX1 j) ∧
      ¬ SameJointDistribution123And132 R (shadingY1 j) := by
  have hR0 : cardT 4 R 2 0 = 0 :=
    cardT_eq_zero_of_two_le_pairs113_to_116 (Or.inl le_rfl) hR
  have hXj : cardT 4 (shadingX1 j) 2 0 = 1 :=
    cardT_four_two_zero_shadingX1_nine_to_eighteen hj9 hj18
  have hYj : cardT 4 (shadingY1 j) 2 0 = 1 := by
    rw [← cardT_eq_of_sameJointDistribution (sameJointDistribution_shadingX1_shadingY1 j), hXj]
  exact ⟨not_sameJointDistribution_of_cardT_four_two_zero hR0 hXj,
    not_sameJointDistribution_of_cardT_four_two_zero hR0 hYj⟩

private lemma cardT_eq_zero_of_le_three_of_two_le {n : ℕ} (hn : n ≤ 3) (R : Finset (ℕ × ℕ))
    {k ℓ : ℕ} (hkℓ : 2 ≤ k ∨ 2 ≤ ℓ) :
    cardT n R k ℓ = 0 := by
  have hchoose : n.choose 3 ≤ 1 := by
    match n with
    | 0 | 1 | 2 | 3 => decide
    | _ + 4 => omega
  rw [← card_setT, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [mem_setT] at hπ
  have c1 : π.meshCount (pat123 R) ≤ 1 :=
    (π.meshCount_le_choose (pat123 R)).trans hchoose
  have c2 : π.meshCount (pat132 R) ≤ 1 :=
    (π.meshCount_le_choose (pat132 R)).trans hchoose
  omega

/-- For all `n ≤ 3` and all `(k, ℓ)`, the full bivariate counts `cardT n R k ℓ` of pairs 113–116
agree identically with `cardT n (shadingX1 9) k ℓ`, showing `n = 4` is the minimal degree of
divergence. -/
theorem cardT_le_three_coincidence_pairs113_to_116 {n : ℕ} (hn : n ≤ 3)
    {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ))))
    (k ℓ : ℕ) :
    cardT n R k ℓ = cardT n (shadingX1 9) k ℓ := by
  by_cases hkℓ : 2 ≤ k ∨ 2 ≤ ℓ
  · rw [cardT_eq_zero_of_le_three_of_two_le hn R hkℓ,
      cardT_eq_zero_of_le_three_of_two_le hn (shadingX1 9) hkℓ]
  · have hk : k = 0 ∨ k = 1 := by omega
    have hℓ : ℓ = 0 ∨ ℓ = 1 := by omega
    have h113 : cardT n shadingPair113 k ℓ = cardT n (shadingX1 9) k ℓ := by
      rw [cardT_def, cardT_def]
      match n with
      | 0 | 1 | 2 | 3 =>
        rcases hk with rfl | rfl <;> rcases hℓ with rfl | rfl <;> decide
      | _ + 4 => omega
    have h115 : cardT n shadingPair115 k ℓ = cardT n (shadingX1 9) k ℓ := by
      rw [cardT_def, cardT_def]
      match n with
      | 0 | 1 | 2 | 3 =>
        rcases hk with rfl | rfl <;> rcases hℓ with rfl | rfl <;> decide
      | _ + 4 => omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact h113
    · rw [← cardT_eq_of_sameJointDistribution sameJointDistribution_shadingPair113_114, h113]
    · exact h115
    · rw [← cardT_eq_of_sameJointDistribution sameJointDistribution_shadingPair115_116, h115]

/-- For all `n ≤ 4` and every `R` among `shadingPair113` through `shadingPair116`, the
simultaneous avoidance count `cardT n R 0 0` coincides with `cardT n (shadingX1 9) 0 0`. -/
theorem cardT_four_avoidance_coincidence_pairs113_to_116 {n : ℕ} (hn : n ≤ 4)
    {R : Finset (ℕ × ℕ)}
    (hR : R ∈ ({shadingPair113, shadingPair114, shadingPair115, shadingPair116} :
      Finset (Finset (ℕ × ℕ)))) :
    cardT n R 0 0 = cardT n (shadingX1 9) 0 0 := by
  have h113 : cardT n shadingPair113 0 0 = cardT n (shadingX1 9) 0 0 := by
    rw [cardT_def, cardT_def]
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => omega
  have h115 : cardT n shadingPair115 0 0 = cardT n (shadingX1 9) 0 0 := by
    rw [cardT_def, cardT_def]
    match n with
    | 0 | 1 | 2 | 3 | 4 => decide
    | _ + 5 => omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact h113
  · rw [← cardT_eq_of_sameJointDistribution sameJointDistribution_shadingPair113_114, h113]
  · exact h115
  · rw [← cardT_eq_of_sameJointDistribution sameJointDistribution_shadingPair115_116, h115]

/-! ### Conjectured shadings 117–126 and transpose relations -/

/-- Conjectured minus antipodal shading of pair 117. -/
@[expose] def shadingPair117 : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (3, 2), (3, 3)}

/-- Conjectured minus antipodal shading of pair 118, the transpose of `shadingPair117`. -/
@[expose] def shadingPair118 : Finset (ℕ × ℕ) :=
  {(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)}

/-- Conjectured minus antipodal shading of pair 119. -/
@[expose] def shadingPair119 : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)}

/-- Conjectured minus antipodal shading of pair 120, the transpose of `shadingPair119`. -/
@[expose] def shadingPair120 : Finset (ℕ × ℕ) :=
  {(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)}

/-- Conjectured minus antipodal shading of pair 121. -/
@[expose] def shadingPair121 : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (3, 2), (3, 3)}

/-- Conjectured minus antipodal shading of pair 122, the transpose of `shadingPair121`. -/
@[expose] def shadingPair122 : Finset (ℕ × ℕ) :=
  {(1, 0), (1, 1), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 3)}

/-- Conjectured minus antipodal shading of pair 123. -/
@[expose] def shadingPair123 : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 3), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 3)}

/-- Conjectured minus antipodal shading of pair 124, the transpose of `shadingPair123`. -/
@[expose] def shadingPair124 : Finset (ℕ × ℕ) :=
  {(0, 2), (1, 0), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)}

/-- Conjectured minus antipodal shading of pair 125. -/
@[expose] def shadingPair125 : Finset (ℕ × ℕ) :=
  {(0, 1), (0, 2), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)}

/-- Conjectured minus antipodal shading of pair 126, the transpose of `shadingPair125`. -/
@[expose] def shadingPair126 : Finset (ℕ × ℕ) :=
  {(0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 3)}

theorem shadingPair117_def :
    shadingPair117 = {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (3, 2), (3, 3)} :=
  rfl

theorem shadingPair118_def :
    shadingPair118 = {(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 3)} :=
  rfl

theorem shadingPair119_def :
    shadingPair119 = {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} := rfl

theorem shadingPair120_def :
    shadingPair120 = {(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)} := rfl

theorem shadingPair121_def :
    shadingPair121 = {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (3, 2), (3, 3)} := rfl

theorem shadingPair122_def :
    shadingPair122 = {(1, 0), (1, 1), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 3)} := rfl

theorem shadingPair123_def :
    shadingPair123 = {(0, 1), (0, 3), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 3)} := rfl

theorem shadingPair124_def :
    shadingPair124 = {(0, 2), (1, 0), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)} := rfl

theorem shadingPair125_def :
    shadingPair125 = {(0, 1), (0, 2), (1, 1), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)} := rfl

theorem shadingPair126_def :
    shadingPair126 = {(0, 3), (1, 0), (1, 1), (1, 3), (2, 0), (2, 1), (2, 3), (3, 3)} := rfl

@[simp] theorem transposeShading_shadingPair117 :
    transposeShading shadingPair117 = shadingPair118 := by
  ext ⟨x, y⟩; simp [shadingPair117, shadingPair118]; omega

@[simp] theorem transposeShading_shadingPair119 :
    transposeShading shadingPair119 = shadingPair120 := by
  ext ⟨x, y⟩; simp [shadingPair119, shadingPair120]; omega

@[simp] theorem transposeShading_shadingPair121 :
    transposeShading shadingPair121 = shadingPair122 := by
  ext ⟨x, y⟩; simp [shadingPair121, shadingPair122]; omega

@[simp] theorem transposeShading_shadingPair123 :
    transposeShading shadingPair123 = shadingPair124 := by
  ext ⟨x, y⟩; simp [shadingPair123, shadingPair124]; omega

@[simp] theorem transposeShading_shadingPair125 :
    transposeShading shadingPair125 = shadingPair126 := by
  ext ⟨x, y⟩; simp [shadingPair125, shadingPair126]; omega

/-- All ten conjectured shadings `shadingPair117` through `shadingPair126` define minus antipodal
length-3 mesh patterns. -/
theorem isMinusAntipodal_pairs117_to_126 :
    (pat123 shadingPair117).IsMinusAntipodalShading ∧
      (pat123 shadingPair118).IsMinusAntipodalShading ∧
      (pat123 shadingPair119).IsMinusAntipodalShading ∧
      (pat123 shadingPair120).IsMinusAntipodalShading ∧
      (pat123 shadingPair121).IsMinusAntipodalShading ∧
      (pat123 shadingPair122).IsMinusAntipodalShading ∧
      (pat123 shadingPair123).IsMinusAntipodalShading ∧
      (pat123 shadingPair124).IsMinusAntipodalShading ∧
      (pat123 shadingPair125).IsMinusAntipodalShading ∧
      (pat123 shadingPair126).IsMinusAntipodalShading := by
  decide

/-- Unconditional inverse-duality equivalences for the seven conjectured transpose pairs
`X^(4)_7/Y^(4)_7`, `X^(4)_8/Y^(4)_8`, `117/118`, `119/120`, `121/122`, `123/124`, and
`125/126`. -/
theorem sameJointDistribution_conjectured_transpose_pairs :
    SameJointDistribution123And132 (shadingX4 7) (shadingY4 7) ∧
      SameJointDistribution123And132 (shadingX4 8) (shadingY4 8) ∧
      SameJointDistribution123And132 shadingPair117 shadingPair118 ∧
      SameJointDistribution123And132 shadingPair119 shadingPair120 ∧
      SameJointDistribution123And132 shadingPair121 shadingPair122 ∧
      SameJointDistribution123And132 shadingPair123 shadingPair124 ∧
      SameJointDistribution123And132 shadingPair125 shadingPair126 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← transposeShading_shadingX4]
    exact sameJointDistribution123And132_transposeShading
  · rw [← transposeShading_shadingX4]
    exact sameJointDistribution123And132_transposeShading
  · rw [← transposeShading_shadingPair117]
    exact sameJointDistribution123And132_transposeShading
  · rw [← transposeShading_shadingPair119]
    exact sameJointDistribution123And132_transposeShading
  · rw [← transposeShading_shadingPair121]
    exact sameJointDistribution123And132_transposeShading
  · rw [← transposeShading_shadingPair123]
    exact sameJointDistribution123And132_transposeShading
  · rw [← transposeShading_shadingPair125]
    exact sameJointDistribution123And132_transposeShading

/-! ### Section 7 Conjecture Bridges (`tab-conj`) -/

private lemma shading_eq_of_fin4_iff {R₁ R₂ : Finset (ℕ × ℕ)}
    (h1 : ∀ b ∈ R₁, b.1 ≤ 3 ∧ b.2 ≤ 3) (h2 : ∀ b ∈ R₂, b.1 ≤ 3 ∧ b.2 ≤ 3)
    (h : ∀ x y : Fin 4, (x.val, y.val) ∈ R₁ ↔ (x.val, y.val) ∈ R₂) : R₁ = R₂ := by
  ext ⟨x, y⟩
  constructor
  · intro hx
    have hb := h1 (x, y) hx
    exact (h ⟨x, by omega⟩ ⟨y, by omega⟩).mp hx
  · intro hx
    have hb := h2 (x, y) hx
    exact (h ⟨x, by omega⟩ ⟨y, by omega⟩).mpr hx

/-- Type-`X^(4)_7` shading equals `lvZhangX4SevenShading`. -/
theorem shadingX4_seven_eq : shadingX4 7 = lvZhangX4SevenShading :=
  shading_eq_of_fin4_iff (shadingX4_le_three 7) (by decide) (by decide)

/-- Type-`Y^(4)_7` shading equals `transposeShading lvZhangX4SevenShading`. -/
theorem shadingY4_seven_eq : shadingY4 7 = transposeShading lvZhangX4SevenShading := by
  rw [← transposeShading_shadingX4, shadingX4_seven_eq]

/-- Type-`X^(4)_8` shading equals `lvZhangX4EightShading`. -/
theorem shadingX4_eight_eq : shadingX4 8 = lvZhangX4EightShading :=
  shading_eq_of_fin4_iff (shadingX4_le_three 8) (by decide) (by decide)

/-- Type-`Y^(4)_8` shading equals `transposeShading lvZhangX4EightShading`. -/
theorem shadingY4_eight_eq : shadingY4 8 = transposeShading lvZhangX4EightShading := by
  rw [← transposeShading_shadingX4, shadingX4_eight_eq]

/-- Reference shading `X^(1)_5` equals `lvZhangRefClassFiveShading`. -/
theorem shadingX1_five_eq_ref : shadingX1 5 = lvZhangRefClassFiveShading :=
  shading_eq_of_fin4_iff (shadingX1_le_three 5) (by decide) (by decide)

/-- Reference shading `X^(1)_9` equals `lvZhangRefClassNineShading`. -/
theorem shadingX1_nine_eq_ref : shadingX1 9 = lvZhangRefClassNineShading :=
  shading_eq_of_fin4_iff (shadingX1_le_three 9) (by decide) (by decide)

/-- Conditional Section 7 Conjecture for pairs `X^(4)_7` and `Y^(4)_7`. -/
theorem conjecture_X4_Y4_seven (h : LvZhangTypeFourSevenConjecture) :
    IsJointlyEquidistributed123And132 (shadingX4 7) ∧
      IsJointlyEquidistributed123And132 (shadingY4 7) := by
  rw [lvZhangTypeFourSevenConjecture_iff] at h
  rw [shadingX4_seven_eq, shadingY4_seven_eq]
  exact h

/-- Conditional Section 7 Conjecture for pairs `X^(4)_8` and `Y^(4)_8`. -/
theorem conjecture_X4_Y4_eight (h : LvZhangTypeFourEightConjecture) :
    IsJointlyEquidistributed123And132 (shadingX4 8) ∧
      IsJointlyEquidistributed123And132 (shadingY4 8) := by
  rw [lvZhangTypeFourEightConjecture_iff] at h
  rw [shadingX4_eight_eq, shadingY4_eight_eq]
  exact h

/-- Conditional Section 7 Conjecture for pairs `117` and `118`: joint equidistribution and
shared joint distribution with `{X^(1)_5..8, Y^(1)_5..8}`. -/
theorem conjecture_pairs_117_118 (h : LvZhangPairs117And118Conjecture) :
    IsJointlyEquidistributed123And132 shadingPair117 ∧
      IsJointlyEquidistributed123And132 shadingPair118 ∧
      ∀ R ∈ ({shadingX1 5, shadingX1 6, shadingX1 7, shadingX1 8,
        shadingY1 5, shadingY1 6, shadingY1 7, shadingY1 8} : Finset (Finset (ℕ × ℕ))),
        SameJointDistribution123And132 shadingPair117 R ∧
          SameJointDistribution123And132 shadingPair118 R := by
  rw [lvZhangPairs117And118Conjecture_iff] at h
  have h117 : shadingPair117 = lvZhangPair117Shading :=
    shading_eq_of_fin4_iff (by decide) (by decide) (by decide)
  have h118 : shadingPair118 = transposeShading lvZhangPair117Shading := by
    rw [← transposeShading_shadingPair117, h117]
  rw [h117, h118]
  rw [← shadingX1_five_eq_ref] at h
  refine ⟨h.1, h.2.1, fun R hR ↦ ?_⟩
  have hR5 := sameJointDistribution123And132_symm (sameJointDistribution_table2_row2 hR)
  exact ⟨sameJointDistribution123And132_trans h.2.2.1 hR5,
    sameJointDistribution123And132_trans h.2.2.2 hR5⟩

/-- Conditional Section 7 Conjecture for pairs `119` through `126`: joint equidistribution and
shared joint distribution with all `{X^(1)_9..18, Y^(1)_9..18}`. -/
theorem conjecture_pairs_119_to_126 (h : LvZhangPairs119To126Conjecture) :
    ∀ R ∈ ({shadingPair119, shadingPair120, shadingPair121, shadingPair122,
      shadingPair123, shadingPair124, shadingPair125, shadingPair126} : Finset (Finset (ℕ × ℕ))),
      IsJointlyEquidistributed123And132 R ∧
        ∀ S ∈ shadingsX1Y1NineToEighteen, SameJointDistribution123And132 R S := by
  rw [lvZhangPairs119To126Conjecture_iff] at h
  have h119 : shadingPair119 = lvZhangPair119Shading :=
    shading_eq_of_fin4_iff (by decide) (by decide) (by decide)
  have h120 : shadingPair120 = transposeShading lvZhangPair119Shading := by
    rw [← transposeShading_shadingPair119, h119]
  have h121 : shadingPair121 = lvZhangPair121Shading :=
    shading_eq_of_fin4_iff (by decide) (by decide) (by decide)
  have h122 : shadingPair122 = transposeShading lvZhangPair121Shading := by
    rw [← transposeShading_shadingPair121, h121]
  have h123 : shadingPair123 = lvZhangPair123Shading :=
    shading_eq_of_fin4_iff (by decide) (by decide) (by decide)
  have h124 : shadingPair124 = transposeShading lvZhangPair123Shading := by
    rw [← transposeShading_shadingPair123, h123]
  have h125 : shadingPair125 = lvZhangPair125Shading :=
    shading_eq_of_fin4_iff (by decide) (by decide) (by decide)
  have h126 : shadingPair126 = transposeShading lvZhangPair125Shading := by
    rw [← transposeShading_shadingPair125, h125]
  rw [h119, h120, h121, h122, h123, h124, h125, h126]
  rw [← shadingX1_nine_eq_ref] at h
  intro R hR
  obtain ⟨heq, h9⟩ := h R hR
  refine ⟨heq, fun S hS ↦ sameJointDistribution123And132_trans h9 ?_⟩
  exact sameJointDistribution123And132_symm
    (sameJointDistribution_shadingX1_nine_to_eighteen_and_Y1 hS)

end Papers.arxiv_2506_23148
