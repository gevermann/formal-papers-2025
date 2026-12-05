/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, Gargi Lather, R. Balaji,
   "Trees with extremal Laplacian eigenvalue multiplicity", arXiv:2507.15472v1,
   https://arxiv.org/abs/2507.15472, DOI: https://doi.org/10.1016/j.disc.2026.115314.
   Original paper copyright (c) 2025 Vinayak Gupta, Gargi Lather, R. Balaji, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
   of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2507_15472.Necessity
public import Papers.arxiv_2507_15472.Sufficiency

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Characterization of Trees with Extremal Laplacian Eigenvalue Multiplicity

This module completes the Gupta–Lather–Balaji characterization of finite trees admitting a
Laplacian eigenvalue of extremal multiplicity `T.leaves.card - 1`, together with the odd-ratio
cosine eigenvalue representation, the `[0, 4)` spectral interval corollary, and the
characterization of trees having Laplacian eigenvalue `1` with multiplicity `T.leaves.card - 1`:

1. **Non-path and general tree characterizations**:
   `Papers.«arxiv-2507.15472».exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath` and
   `Papers.«arxiv-2507.15472».exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff` characterize
   when a finite tree `T` admits `μ ∈ T.laplacianSpectrum` with
   `T.laplacianMultiplicity μ = T.leaves.card - 1` via pairwise pendant-distance congruences
   `(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for `0 < q`.
2. **Odd-ratio cosine form and `[0, 4)` spectral bound**:
   `Papers.«arxiv-2507.15472».exists_odd_ratio_cos_Ico_of_laplacianMultiplicity` (`0 ≤ b < q`),
   `Papers.«arxiv-2507.15472».exists_odd_ratio_cos_of_laplacianMultiplicity` (`0 < b ≤ q`), and
   `Papers.«arxiv-2507.15472».mem_Ico_zero_four_of_laplacianMultiplicity_eq_card_leaves_sub_one`.
3. **Laplacian eigenvalue `1` with extremal multiplicity**:
   `Papers.«arxiv-2507.15472».laplacianMultiplicity_one_eq_card_leaves_sub_one_iff` characterizes
   nontrivial finite trees having `(1 : ℝ)` as a Laplacian eigenvalue of multiplicity
   `T.leaves.card - 1` by `(T.dist α β : ℤ) ≡ 2 [ZMOD 3]` for all distinct leaves
   `α, β ∈ T.leaves`.

Concrete tree witnesses (`\label{tabdiag}`, `\label{diagp}`, Example 1) and compiling errata
counterexamples live in `Papers.«arxiv-2507.15472».Examples`.

## Main declarations

- `Papers.«arxiv-2507.15472».exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath`:
  characterization of non-path finite trees with an eigenvalue of multiplicity `T.leaves.card - 1`.
- `Papers.«arxiv-2507.15472».exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff`:
  characterization of nontrivial finite trees with an eigenvalue of multiplicity
  `T.leaves.card - 1`.
- `Papers.«arxiv-2507.15472».exists_odd_ratio_cos_Ico_of_laplacianMultiplicity`:
  odd-ratio cosine representation with `0 ≤ b < q`.
- `Papers.«arxiv-2507.15472».exists_odd_ratio_cos_of_laplacianMultiplicity`:
  odd-ratio cosine representation with `0 < b ≤ q`.
- `Papers.«arxiv-2507.15472».mem_Ico_zero_four_of_laplacianMultiplicity_eq_card_leaves_sub_one`:
  every Laplacian eigenvalue of multiplicity `T.leaves.card - 1` on a finite tree lies in `[0, 4)`.
- `Papers.«arxiv-2507.15472».laplacianMultiplicity_one_eq_card_leaves_sub_one_iff`:
  characterization of nontrivial finite trees where `1` has Laplacian multiplicity
  `T.leaves.card - 1`.

## Source correspondence

Corresponds to `journal_submission.tex` (`arXiv:2507.15472v1`):
- `\label{main1}`:
  `Papers.«arxiv-2507.15472».exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff`.
- `\label{main}`:
  `Papers.«arxiv-2507.15472».exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath`.
- `\label{th1m}`: `Papers.«arxiv-2507.15472».exists_odd_ratio_cos_of_laplacianMultiplicity` and
  `Papers.«arxiv-2507.15472».exists_odd_ratio_cos_Ico_of_laplacianMultiplicity`.
- Unlabelled corollary (lines 1034–1036):
  `Papers.«arxiv-2507.15472».mem_Ico_zero_four_of_laplacianMultiplicity_eq_card_leaves_sub_one`.
- `\label{cor1}`: `Papers.«arxiv-2507.15472».laplacianMultiplicity_one_eq_card_leaves_sub_one_iff`.
-/

public section

namespace Papers.arxiv_2507_15472

open SimpleGraph

/-! ### 1. Main Characterization Theorems and Spectral Consequences -/

section MainCharacterizations

/-- On a finite tree `T` that is not a finite path graph, `T` admits a Laplacian eigenvalue of
multiplicity `T.leaves.card - 1` if and only if there exists a positive integer `q` such that
`(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct leaves `α, β ∈ T.leaves`. -/
theorem exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ T.IsFinitePathGraph) :
    (∃ μ ∈ T.laplacianSpectrum, T.laplacianMultiplicity μ = T.leaves.card - 1) ↔
      (∃ q : ℤ, 0 < q ∧ ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
        (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]) := by
  have hm : T.majorVertices.Nonempty :=
    hT.not_isFinitePathGraph_iff_majorVertices_nonempty.mp hnp
  constructor
  · rintro ⟨μ, hμ, hmult⟩
    have hcoe : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1 :=
      (hT.laplacianMultiplicity_coe_eq_card_leaves_sub_one_iff μ).mpr ⟨hμ, hmult⟩
    exact exists_pos_int_leaves_dist_modEq_of_laplacianMultiplicity hT hm hcoe
  · rintro ⟨q, hq, hdist⟩
    obtain ⟨hμ, hmult⟩ :=
      laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq hT hm hdist
        (le_refl (0 : ℤ)) hq
    exact ⟨_, hμ, hmult⟩

/-- On a nontrivial finite tree `T`, there exists a Laplacian eigenvalue of multiplicity
`T.leaves.card - 1` if and only if either `T` is a finite path graph or there exists a positive
integer `q` such that `(T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]` for all distinct leaves
`α, β ∈ T.leaves`. -/
theorem exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    (∃ μ ∈ T.laplacianSpectrum, T.laplacianMultiplicity μ = T.leaves.card - 1) ↔
      (T.IsFinitePathGraph ∨ ∃ q : ℤ, 0 < q ∧ ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
        (T.dist α β : ℤ) ≡ 2 * q [ZMOD (2 * q + 1)]) := by
  by_cases hpath : T.IsFinitePathGraph
  · refine ⟨fun _ ↦ Or.inl hpath, fun _ ↦ ?_⟩
    have hcard : T.leaves.card = 2 := by
      rw [hT.card_leaves_eq_two_add_sum_majorVertices, hpath.majorVertices_eq_empty,
        Finset.sum_empty, add_zero]
    have h0 : T.laplacianMultiplicity 0 = 1 := hT.connected.laplacianMultiplicity_zero
    exact ⟨0, mem_laplacianSpectrum_iff_pos_laplacianMultiplicity.mpr (by omega), by omega⟩
  · exact
      (exists_laplacianMultiplicity_eq_card_leaves_sub_one_iff_nonpath hT hpath).trans
        ⟨Or.inr, fun h ↦ h.resolve_left hpath⟩

/-- If `T` is a finite tree with at least one major vertex and `T.laplacianMultiplicity μ` equals
`T.leaves.card - 1`, then there exist integers `b` and `q` with `0 ≤ b < q` such that
`μ = 2 * (1 - Real.cos (((2 * b + 1) / (2 * q + 1)) * Real.pi))`. -/
theorem exists_odd_ratio_cos_Ico_of_laplacianMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {μ : ℝ}
    (hmult : T.laplacianMultiplicity μ = T.leaves.card - 1) :
    ∃ b q : ℤ, 0 ≤ b ∧ b < q ∧
      μ = 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi)) := by
  have h3 : 3 ≤ T.leaves.card := hT.three_le_card_leaves_of_majorVertices_nonempty hm
  have hcoe : (T.laplacianMultiplicity μ : ℤ) = (T.leaves.card : ℤ) - 1 := by omega
  obtain ⟨b, q, hb, hbq, hμ, -⟩ :=
    exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity hT hm hcoe
  exact ⟨b, q, hb, hbq, hμ⟩

/-- If `T` is a finite tree with at least one major vertex and `T.laplacianMultiplicity μ` equals
`T.leaves.card - 1`, then there exist integers `b` and `q` with `0 < b ≤ q` such that
`μ = 2 * (1 - Real.cos (((2 * b + 1) / (2 * q + 1)) * Real.pi))`. -/
theorem exists_odd_ratio_cos_of_laplacianMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hm : T.majorVertices.Nonempty) {μ : ℝ}
    (hmult : T.laplacianMultiplicity μ = T.leaves.card - 1) :
    ∃ b q : ℤ, 0 < b ∧ b ≤ q ∧
      μ = 2 * (1 - Real.cos (((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi)) := by
  obtain ⟨b₀, q₀, hb₀, hbq₀, hμ⟩ :=
    exists_odd_ratio_cos_Ico_of_laplacianMultiplicity hT hm hmult
  refine ⟨3 * b₀ + 1, 3 * q₀ + 1, by omega, by omega, ?_⟩
  have hnum : 2 * ((3 * b₀ + 1 : ℤ) : ℝ) + 1 = 3 * (2 * (b₀ : ℝ) + 1) := by
    push_cast
    ring
  have hden : 2 * ((3 * q₀ + 1 : ℤ) : ℝ) + 1 = 3 * (2 * (q₀ : ℝ) + 1) := by
    push_cast
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  exact hμ

/-- Every Laplacian eigenvalue `μ ∈ T.laplacianSpectrum` of a finite tree `T` with multiplicity
`T.leaves.card - 1` belongs to `[0, 4)`. -/
theorem mem_Ico_zero_four_of_laplacianMultiplicity_eq_card_leaves_sub_one {V : Type*}
    [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {μ : ℝ} (hμ : μ ∈ T.laplacianSpectrum)
    (hmult : T.laplacianMultiplicity μ = T.leaves.card - 1) :
    μ ∈ Set.Ico (0 : ℝ) 4 := by
  by_cases hpath : T.IsFinitePathGraph
  · exact hpath.mem_Ico_zero_four_of_mem_laplacianSpectrum hμ
  · refine ⟨nonneg_of_mem_laplacianSpectrum hμ, ?_⟩
    have hm : T.majorVertices.Nonempty :=
      hT.not_isFinitePathGraph_iff_majorVertices_nonempty.mp hpath
    obtain ⟨b, q, hb, hbq, rfl⟩ :=
      exists_odd_ratio_cos_Ico_of_laplacianMultiplicity hT hm hmult
    have hq_pos : (0 : ℝ) < 2 * (q : ℝ) + 1 := by
      have : (0 : ℤ) < 2 * q + 1 := by omega
      exact_mod_cast this
    have hb_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by
      have : (0 : ℤ) < 2 * b + 1 := by omega
      exact_mod_cast this
    have hnum_lt : 2 * (b : ℝ) + 1 < 2 * (q : ℝ) + 1 := by
      have : 2 * b + 1 < 2 * q + 1 := by omega
      exact_mod_cast this
    have hfrac_pos : 0 < (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1) := div_pos hb_pos hq_pos
    have hfrac_lt : (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1) < 1 := (div_lt_one hq_pos).mpr hnum_lt
    set θ : ℝ := ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi
    have hθ_pos : 0 < θ := mul_pos hfrac_pos Real.pi_pos
    have hθ_lt : θ < Real.pi := by
      dsimp [θ]
      nlinarith [Real.pi_pos]
    have hcos_gt : -1 < Real.cos θ := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
    linarith

end MainCharacterizations

/-! ### 2. Characterization of Trees with Laplacian Eigenvalue `1` of Extremal Multiplicity -/

section EigenvalueOne

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (e : G ≃g H) (u v : V) :
    H.dist (e u) (e v) = G.dist u v := by
  have hH : H.Connected := e.connected_iff.mp hG
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u v
    exact (dist_le (w.map e.toHom)).trans_eq (by simp [Walk.length_map, hw])
  · obtain ⟨w, hw⟩ := hH.exists_walk_length_eq_dist (e u) (e v)
    exact (dist_le ((w.map e.symm.toHom).copy (e.symm_apply_apply u)
      (e.symm_apply_apply v))).trans_eq (by simp [Walk.length_copy, Walk.length_map, hw])

private lemma leaves_pathGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).leaves = {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro h
    have hval : (0 : ℕ) = n - 1 := congrArg Fin.val h
    omega
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨n - 1, by omega⟩, hne⟩⟩
  have hcard : (pathGraph n).leaves.card = 2 := by
    rw [hT.card_leaves_eq_two_add_sum_majorVertices, majorVertices_pathGraph, Finset.sum_empty,
      add_zero]
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ (pathGraph n).leaves := by
    refine mem_leaves_iff_isTerminalVertex.mpr ⟨⟨1, by omega⟩, pathGraph_adj.mpr (.inl rfl), ?_⟩
    intro y hy
    rcases pathGraph_adj.mp hy with h | h
    · exact Fin.ext (by dsimp only at h ⊢; omega)
    · exfalso
      dsimp only at h
      omega
  have hn1 : (⟨n - 1, by omega⟩ : Fin n) ∈ (pathGraph n).leaves := by
    refine mem_leaves_iff_isTerminalVertex.mpr ⟨⟨n - 2, by omega⟩,
      pathGraph_adj.mpr (.inr (by dsimp only; omega)), ?_⟩
    intro y hy
    have hylt := y.isLt
    rcases pathGraph_adj.mp hy with h | h
    · exfalso
      dsimp only at h
      omega
    · exact Fin.ext (by dsimp only at h ⊢; omega)
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h0
    · rw [Finset.mem_singleton.mp hx']
      exact hn1
  · rw [hcard, Finset.card_pair hne]

private lemma one_mem_laplacianSpectrum_pathGraph_iff_modEq {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ∈ (pathGraph n).laplacianSpectrum ↔ ((n - 1 : ℕ) : ℤ) ≡ 2 [ZMOD 3] := by
  rw [mem_laplacianSpectrum_pathGraph_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  constructor
  · rintro ⟨j, hj⟩
    rw [pathLaplacianEigenvalue_eq_two_sub_two_cos] at hj
    set θ : ℝ := Real.pi * (j : ℝ) / (n : ℝ)
    have hcos : Real.cos θ = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]
      linarith
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by dsimp [θ]; positivity, ?_⟩
      dsimp [θ]
      rw [div_le_iff₀ hn_pos]
      have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr j.isLt.le
      nlinarith [Real.pi_pos]
    have hpi3_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hθ_eq : θ = Real.pi / 3 := Real.strictAntiOn_cos.injOn hθ_mem hpi3_mem hcos
    have hmul_real : 3 * (j : ℝ) = (n : ℝ) := by
      dsimp [θ] at hθ_eq
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp at hθ_eq
      linarith
    have hmul_nat : 3 * j.val = n := by exact_mod_cast hmul_real
    refine Int.modEq_iff_dvd.mpr ⟨-(j.val : ℤ) + 1, ?_⟩
    omega
  · intro hmod
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    have h3_dvd : 3 ∣ n := by
      have hz : (3 : ℤ) ∣ (n : ℤ) := ⟨1 - k, by omega⟩
      exact Int.natCast_dvd_natCast.mp hz
    obtain ⟨m, rfl⟩ := h3_dvd
    let j : Fin (3 * m) := ⟨m, by omega⟩
    refine ⟨j, ?_⟩
    rw [pathLaplacianEigenvalue_eq_two_sub_two_cos]
    have harg : Real.pi * (j : ℝ) / ((3 * m : ℕ) : ℝ) = Real.pi / 3 := by
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      simp only [j, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rw [harg, Real.cos_pi_div_three]
    norm_num

private lemma laplacianMultiplicity_one_iff_of_isFinitePathGraph {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hpath : T.IsFinitePathGraph) :
    ((1 : ℝ) ∈ T.laplacianSpectrum ∧ T.laplacianMultiplicity 1 = T.leaves.card - 1) ↔
      (∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3]) := by
  obtain ⟨n, ⟨e⟩⟩ := (isFinitePathGraph_def T).mp hpath
  have hn : 2 ≤ n := by
    have hcard := Fintype.card_congr e.toEquiv
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    rw [Fintype.card_fin] at hcard
    omega
  have hT : T.IsTree := hpath.isTree
  have hleaves_card : T.leaves.card = 2 := by
    rw [hT.card_leaves_eq_two_add_sum_majorVertices, hpath.majorVertices_eq_empty,
      Finset.sum_empty, add_zero]
  let u₀ : Fin n := ⟨0, by omega⟩
  let w₀ : Fin n := ⟨n - 1, by omega⟩
  have hleaves_pn : (pathGraph n).leaves = {u₀, w₀} := leaves_pathGraph_of_two_le hn
  have hdist_uw : (pathGraph n).dist u₀ w₀ = n - 1 := by
    rw [dist_pathGraph]
    dsimp [u₀, w₀]
    omega
  constructor
  · rintro ⟨h1, -⟩ α hα β hβ hαβ
    have h1_pn : (1 : ℝ) ∈ (pathGraph n).laplacianSpectrum := e.laplacianSpectrum_eq ▸ h1
    have hmod := (one_mem_laplacianSpectrum_pathGraph_iff_modEq hn).mp h1_pn
    have heα : e α ∈ ({u₀, w₀} : Finset (Fin n)) := hleaves_pn ▸ e.mem_leaves_iff.mpr hα
    have heβ : e β ∈ ({u₀, w₀} : Finset (Fin n)) := hleaves_pn ▸ e.mem_leaves_iff.mpr hβ
    have he_ne : e α ≠ e β := fun h ↦ hαβ (e.injective h)
    have hd_eq : T.dist α β = n - 1 := by
      rw [← iso_dist_eq hT.connected e α β]
      simp only [Finset.mem_insert, Finset.mem_singleton] at heα heβ
      rcases heα with h1' | h1' <;> rcases heβ with h2' | h2'
      · exact (he_ne (h1'.trans h2'.symm)).elim
      · rw [h1', h2', hdist_uw]
      · rw [h1', h2', dist_comm, hdist_uw]
      · exact (he_ne (h1'.trans h2'.symm)).elim
    rwa [hd_eq]
  · intro hdist
    have hu₀_mem : e.symm u₀ ∈ T.leaves :=
      e.mem_leaves_iff.mp (by rw [e.apply_symm_apply, hleaves_pn]; simp)
    have hw₀_mem : e.symm w₀ ∈ T.leaves :=
      e.mem_leaves_iff.mp (by rw [e.apply_symm_apply, hleaves_pn]; simp)
    have huw_ne : e.symm u₀ ≠ e.symm w₀ := fun h ↦ by
      have huw : u₀ = w₀ := by simpa using congrArg e h
      exact Fin.ne_of_val_ne (by dsimp [u₀, w₀]; omega) huw
    have hd : T.dist (e.symm u₀) (e.symm w₀) = n - 1 := by
      rw [← iso_dist_eq hT.connected e, e.apply_symm_apply, e.apply_symm_apply, hdist_uw]
    have hmod : ((n - 1 : ℕ) : ℤ) ≡ 2 [ZMOD 3] := hd ▸ hdist _ hu₀_mem _ hw₀_mem huw_ne
    have h1_pn : (1 : ℝ) ∈ (pathGraph n).laplacianSpectrum :=
      (one_mem_laplacianSpectrum_pathGraph_iff_modEq hn).mpr hmod
    have h1_T : (1 : ℝ) ∈ T.laplacianSpectrum := e.laplacianSpectrum_eq.symm ▸ h1_pn
    refine ⟨h1_T, ?_⟩
    rw [hpath.laplacianMultiplicity_eq_one_of_mem_laplacianSpectrum h1_T, hleaves_card]

/-- On a nontrivial finite tree `T`, `(1 : ℝ)` is a Laplacian eigenvalue of `T` with multiplicity
`T.leaves.card - 1` if and only if `(T.dist α β : ℤ) ≡ 2 [ZMOD 3]` for all distinct leaves
`α, β ∈ T.leaves`. -/
theorem laplacianMultiplicity_one_eq_card_leaves_sub_one_iff {V : Type*}
    [Fintype V] [DecidableEq V] [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) :
    ((1 : ℝ) ∈ T.laplacianSpectrum ∧ T.laplacianMultiplicity 1 = T.leaves.card - 1) ↔
      (∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β → (T.dist α β : ℤ) ≡ 2 [ZMOD 3]) := by
  by_cases hpath : T.IsFinitePathGraph
  · exact laplacianMultiplicity_one_iff_of_isFinitePathGraph hpath
  · have hm : T.majorVertices.Nonempty :=
      hT.not_isFinitePathGraph_iff_majorVertices_nonempty.mp hpath
    constructor
    · rintro ⟨h1, hmult⟩ α hα β hβ hαβ
      have hcoe : (T.laplacianMultiplicity 1 : ℤ) = (T.leaves.card : ℤ) - 1 :=
        (hT.laplacianMultiplicity_coe_eq_card_leaves_sub_one_iff 1).mpr ⟨h1, hmult⟩
      obtain ⟨b, q, hb, hbq, hcos, hmod⟩ :=
        exists_odd_ratio_and_leaves_dist_modEq_of_laplacianMultiplicity hT hm hcoe
      have hq_pos : (0 : ℝ) < 2 * (q : ℝ) + 1 := by
        have : (0 : ℤ) < 2 * q + 1 := by omega
        exact_mod_cast this
      have hb_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by
        have : (0 : ℤ) < 2 * b + 1 := by omega
        exact_mod_cast this
      have hnum_lt : 2 * (b : ℝ) + 1 < 2 * (q : ℝ) + 1 := by
        have : 2 * b + 1 < 2 * q + 1 := by omega
        exact_mod_cast this
      set θ : ℝ := ((2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1)) * Real.pi
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi := by
        refine ⟨mul_nonneg (div_pos hb_pos hq_pos).le Real.pi_pos.le, ?_⟩
        have hlt1 : (2 * (b : ℝ) + 1) / (2 * (q : ℝ) + 1) < 1 := (div_lt_one hq_pos).mpr hnum_lt
        dsimp [θ]
        nlinarith [Real.pi_pos]
      have hpi3_mem : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hcos_eq : Real.cos θ = Real.cos (Real.pi / 3) := by
        rw [Real.cos_pi_div_three]
        linarith
      have hθ_eq : θ = Real.pi / 3 := Real.strictAntiOn_cos.injOn hθ_mem hpi3_mem hcos_eq
      have hmul_real : 2 * (q : ℝ) + 1 = 3 * (2 * (b : ℝ) + 1) := by
        dsimp [θ] at hθ_eq
        have hq_ne : (2 * (q : ℝ) + 1) ≠ 0 := hq_pos.ne'
        field_simp at hθ_eq
        linarith
      have hmul_int : 2 * q + 1 = 3 * (2 * b + 1) := by exact_mod_cast hmul_real
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hmod α hα β hβ hαβ)
      refine Int.modEq_iff_dvd.mpr ⟨(2 * b + 1) * k - 2 * b, ?_⟩
      linear_combination hk + (k - 1) * hmul_int
    · intro hdist
      have hdist' : ∀ α ∈ T.leaves, ∀ β ∈ T.leaves, α ≠ β →
          (T.dist α β : ℤ) ≡ 2 * (1 : ℤ) [ZMOD (2 * (1 : ℤ) + 1)] := hdist
      obtain ⟨hμ, hmult⟩ :=
        laplacianMultiplicity_eq_card_leaves_sub_one_of_leaves_dist_modEq hT hm hdist'
          (b := 0) (le_refl 0) (by omega)
      have hμ_eq :
          2 * (1 - Real.cos (((2 * ((0 : ℤ) : ℝ) + 1) / (2 * ((1 : ℤ) : ℝ) + 1)) * Real.pi)) =
            1 := by
        have harg : ((2 * ((0 : ℤ) : ℝ) + 1) / (2 * ((1 : ℤ) : ℝ) + 1)) * Real.pi =
            Real.pi / 3 := by
          push_cast
          ring
        rw [harg, Real.cos_pi_div_three]
        norm_num
      rw [hμ_eq] at hμ hmult
      exact ⟨hμ, hmult⟩

end EigenvalueOne

end Papers.arxiv_2507_15472
