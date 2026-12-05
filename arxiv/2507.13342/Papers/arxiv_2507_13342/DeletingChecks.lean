module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExpanderCode
public import Papers.arxiv_2507_13342.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Features of the Energy Landscape from Deleting Checks

Formalization of Appendix E.1 (`app:landscape_proof`) of Placke et al., "Expansion creates
spin-glass order in finite-connectivity models: a rigorous and intuitive approach from the theory
of LDPC codes" (`arXiv:2507.13342v1`), proved under standard Lean axioms.

## Main declarations

- **Disjoint-support checks**: `HasDisjointCheckSupports`, `hasDisjointCheckSupports_iff`,
  `hasDisjointCheckSupports_empty`, `HasDisjointCheckSupports.subset`,
  `exists_disjointCheckSupports_large`, `exists_disjointCheckSupports_rate_bound`.
- **Check deletion and expansion**: `remainingChecksMatrix`, `deletedChecksMatrix`,
  `remainingChecksMatrix_apply`, `deletedChecksMatrix_apply`,
  `remainingChecksMatrix_mulVec_apply`, `deletedChecksMatrix_mulVec_apply`,
  `checkedBy_le_checkedBy_remainingChecksMatrix`, `hammingNorm_mulVec_eq_add_remaining_deleted`,
  `syndromeEnergy_eq_add_remaining_deleted`, `hammingNorm_deletedChecksMatrix_mulVec_le`,
  `isCodeExpanding_remainingChecksMatrix`, `hammingNorm_gt_of_mem_checkedBy_remaining`.
- **Linear energy wells**: `syndromeEnergy_sub_ge_of_mem_checkedBy_remaining`,
  `isBottomOfLinearEnergyWell_of_mem_checkedBy_remaining`.
- **Syndrome-basis states**: `basisState`, `mulVec_basisState`, `subsetState`, `subsetState_def`,
  `subsetState_empty`, `mulVec_subsetState`, `syndromeEnergy_subsetState`,
  `syndromeEnergy_subsetState_add`, `subsetState_mem_checkedBy_remaining`,
  `subsetState_add_mem_checkedBy_remaining`, `subsetState_add_ne_of_ne`,
  `hammingDist_subsetState_pair_gt`, `hammingDist_subsetState_gt`,
  `hammingDist_subsetState_ground_gt`.
- **Clusters, barriers, and main theorems**: `nonGroundClusters`, `mem_nonGroundClusters_iff`,
  `energy_barrier_between_clusters`, `energy_barrier_along_separated_path`,
  `card_nonGroundClusters_ge`, `exp_lower_bound_choose_nonGroundClusters`,
  `thm_low_energy_separated`, `thm_energy_landscape_linear`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`, Appendix E.1):
- Disjoint-support checks & deletion (`app:landscape_proof`): `HasDisjointCheckSupports`,
  `exists_disjointCheckSupports_large`, `remainingChecksMatrix`, `deletedChecksMatrix`,
  `isCodeExpanding_remainingChecksMatrix`.
- `\label{thm:low_energy_separated}`: `basisState`, `subsetState`, `nonGroundClusters`,
  `energy_barrier_between_clusters`, `energy_barrier_along_separated_path`,
  `exp_lower_bound_choose_nonGroundClusters`, `thm_low_energy_separated`.
- `\label{eqn:linear_well}` and `\label{thm:energy_landscape_linear}`:
  `syndromeEnergy_sub_ge_of_mem_checkedBy_remaining`,
  `isBottomOfLinearEnergyWell_of_mem_checkedBy_remaining`, `thm_energy_landscape_linear`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Function
open scoped Matrix

/-! ### 1. Pairwise Disjoint-Support Checks via Greedy Independent Set -/

section DisjointChecks

variable {m n : ℕ}

/-- A subset `C` of check indices of `H` has pairwise disjoint check supports if no two distinct
checks in `C` act nontrivially on the same bit coordinate. -/
def HasDisjointCheckSupports (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : Finset (Fin m)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∀ j : Fin n, ¬ (H c₁ j ≠ 0 ∧ H c₂ j ≠ 0)

/-- Characterization of `HasDisjointCheckSupports`. -/
@[grind =]
theorem hasDisjointCheckSupports_iff (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Finset (Fin m)) :
    HasDisjointCheckSupports H C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∀ j : Fin n, ¬ (H c₁ j ≠ 0 ∧ H c₂ j ≠ 0) := Iff.rfl

/-- The empty set of checks trivially has pairwise disjoint supports. -/
@[simp]
theorem hasDisjointCheckSupports_empty (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    HasDisjointCheckSupports H ∅ := fun c₁ hc₁ ↦ absurd hc₁ (Finset.notMem_empty c₁)

/-- Pairwise disjointness of check supports is inherited by subsets. -/
theorem HasDisjointCheckSupports.subset {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {C₁ C₂ : Finset (Fin m)} (h : HasDisjointCheckSupports H C₂) (hsub : C₁ ⊆ C₂) :
    HasDisjointCheckSupports H C₁ :=
  fun c₁ hc₁ c₂ hc₂ hne j ↦ h c₁ (hsub hc₁) c₂ (hsub hc₂) hne j

private theorem exists_disjointCheckSupports_subset_large
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {w b : ℕ} (hsparse : IsSparseMatrix H w b) :
    ∀ k : ℕ, ∀ U : Finset (Fin m), #U ≤ k →
      ∃ C ⊆ U, HasDisjointCheckSupports H C ∧ #U ≤ (1 + b * w) * #C := by
  intro k
  induction k with
  | zero =>
    intro U hU
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    exact ⟨∅, hU0 ▸ Subset.rfl, hasDisjointCheckSupports_empty H, by simp [hU0]⟩
  | succ k ih =>
    intro U hU
    by_cases hUemp : U = ∅
    · exact ⟨∅, hUemp ▸ Subset.rfl, hasDisjointCheckSupports_empty H, by simp [hUemp]⟩
    · obtain ⟨c, hcU⟩ := Finset.nonempty_iff_ne_empty.mpr hUemp
      let rowSupp : Finset (Fin n) := Finset.univ.filter fun j ↦ H c j ≠ 0
      let colSupp : Fin n → Finset (Fin m) := fun j ↦ Finset.univ.filter fun i ↦ H i j ≠ 0
      let closedNbr : Finset (Fin m) := insert c (rowSupp.biUnion colSupp)
      let U' : Finset (Fin m) := U \ closedNbr
      have hc_notU' : c ∉ U' := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self c _)
      have hU'_ssub : U' ⊂ U := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq ↦ hc_notU' (heq ▸ hcU)⟩
      obtain ⟨C', hC'sub, hC'disj, hC'card⟩ :=
        ih U' (Nat.lt_succ_iff.mp ((Finset.card_lt_card hU'_ssub).trans_le hU))
      have hnbr_le : #closedNbr ≤ 1 + b * w := by
        have hrow : #rowSupp ≤ w := by
          have hr := ((isSparseMatrix_iff H w b).mp hsparse).1 c
          rw [hammingNorm] at hr
          exact (Finset.card_le_card fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩).trans hr
        have hcol : ∀ j : Fin n, #(colSupp j) ≤ b := fun j ↦ by
          have hc := ((isSparseMatrix_iff H w b).mp hsparse).2 j
          rw [hammingNorm] at hc
          exact (Finset.card_le_card fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩).trans hc
        calc #closedNbr ≤ #(rowSupp.biUnion colSupp) + 1 := Finset.card_insert_le c _
          _ ≤ (∑ j ∈ rowSupp, #(colSupp j)) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
          _ ≤ (∑ _j ∈ rowSupp, b) + 1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦ hcol j) 1
          _ = #rowSupp * b + 1 := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ w * b + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right b hrow) 1
          _ = 1 + b * w := by ring
      have hno_share : ∀ c' ∈ C', ∀ j : Fin n, ¬ (H c j ≠ 0 ∧ H c' j ≠ 0) := fun c' hc' j hb ↦
        (Finset.mem_sdiff.mp (hC'sub hc')).2 <| Finset.mem_insert_of_mem <|
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ c', hb.2⟩⟩
      refine ⟨insert c C', Finset.insert_subset hcU (hC'sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro c₁ hc₁ c₂ hc₂ hne j hboth
        rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
          rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
        · exact hne rfl
        · exact hno_share c₂ hc₂' j hboth
        · exact hno_share c₁ hc₁' j ⟨hboth.2, hboth.1⟩
        · exact hC'disj c₁ hc₁' c₂ hc₂' hne j hboth
      · have hU_le : #U ≤ #U' + #closedNbr := (Finset.card_le_card fun x hx ↦
          if hxn : x ∈ closedNbr then Finset.mem_union_right _ hxn
          else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxn⟩)).trans
          (Finset.card_union_le U' closedNbr)
        rw [Finset.card_insert_of_notMem (fun h ↦ hc_notU' (hC'sub h)), Nat.mul_succ]
        omega

/-- **Greedy independent set of disjoint-support checks**: every `(w, b)`-sparse `m × n` binary
parity-check matrix admits a subset `C` of checks with pairwise disjoint supports satisfying
`m ≤ (1 + b * w) * #C`. -/
theorem exists_disjointCheckSupports_large {H : Matrix (Fin m) (Fin n) (ZMod 2)} {w b : ℕ}
    (hsparse : IsSparseMatrix H w b) :
    ∃ C : Finset (Fin m), HasDisjointCheckSupports H C ∧ m ≤ (1 + b * w) * #C := by
  obtain ⟨C, _, hdisj, hcard⟩ :=
    exists_disjointCheckSupports_subset_large hsparse m Finset.univ (by simp)
  exact ⟨C, hdisj, by simpa using hcard⟩

/-- Rate form of the disjoint-support check bound: for a `(w, b)`-sparse `m × n` parity-check
matrix with `0 < n`, there exists a pairwise disjoint-support check subset `C` of size at least
`((1 - codeRate m n) / (1 + b * w)) * n`. -/
theorem exists_disjointCheckSupports_rate_bound {H : Matrix (Fin m) (Fin n) (ZMod 2)} {w b : ℕ}
    (hsparse : IsSparseMatrix H w b) (hn : 0 < n) :
    ∃ C : Finset (Fin m),
      HasDisjointCheckSupports H C ∧
      ((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) * (n : ℝ) ≤ (#C : ℝ) := by
  obtain ⟨C, hdisj, hcard⟩ := exists_disjointCheckSupports_large hsparse
  refine ⟨C, hdisj, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : (0 : ℝ) < 1 + (b : ℝ) * (w : ℝ) := by positivity
  have hreal : (m : ℝ) ≤ (1 + (b : ℝ) * (w : ℝ)) * (#C : ℝ) := by exact_mod_cast hcard
  have hrate : (1 - codeRate m n) * (n : ℝ) = (m : ℝ) := by
    rw [codeRate_def]; field_simp [hn_pos.ne']; ring
  rw [div_mul_eq_mul_div, hrate, div_le_iff₀ hden_pos]
  linarith

end DisjointChecks

/-! ### 2. Deleting Disjoint-Support Checks Preserves Code Expansion -/

section DeletingChecksExpansion

variable {m n : ℕ}

/-- The parity-check matrix obtained from `H` by deleting (zeroing out) the checks in `C`
(`H_s`). -/
def remainingChecksMatrix (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : Finset (Fin m)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i ∈ C then 0 else H i j

/-- The parity-check matrix obtained from `H` by retaining only the checks in `C` (`H_d`). -/
def deletedChecksMatrix (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : Finset (Fin m)) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j ↦ if i ∈ C then H i j else 0

/-- Entry evaluation of `remainingChecksMatrix`. -/
@[simp]
theorem remainingChecksMatrix_apply (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : Finset (Fin m))
    (i : Fin m) (j : Fin n) : remainingChecksMatrix H C i j = if i ∈ C then 0 else H i j := rfl

/-- Entry evaluation of `deletedChecksMatrix`. -/
@[simp]
theorem deletedChecksMatrix_apply (H : Matrix (Fin m) (Fin n) (ZMod 2)) (C : Finset (Fin m))
    (i : Fin m) (j : Fin n) : deletedChecksMatrix H C i j = if i ∈ C then H i j else 0 := rfl

/-- Coordinatewise syndrome evaluation for `remainingChecksMatrix`. -/
theorem remainingChecksMatrix_mulVec_apply (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Finset (Fin m)) (x : Fin n → ZMod 2) (i : Fin m) :
    (remainingChecksMatrix H C *ᵥ x) i = if i ∈ C then 0 else (H *ᵥ x) i := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · simp [hi]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [hi]

/-- Coordinatewise syndrome evaluation for `deletedChecksMatrix`. -/
theorem deletedChecksMatrix_mulVec_apply (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Finset (Fin m)) (x : Fin n → ZMod 2) (i : Fin m) :
    (deletedChecksMatrix H C *ᵥ x) i = if i ∈ C then (H *ᵥ x) i else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [hi]
  · simp [hi]

/-- Every codeword of `H` remains a codeword after deleting the checks in `C`. -/
theorem checkedBy_le_checkedBy_remainingChecksMatrix (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Finset (Fin m)) : H.checkedBy ≤ (remainingChecksMatrix H C).checkedBy := by
  intro x hx
  rw [Matrix.mem_checkedBy_iff] at hx ⊢
  ext i; simp [remainingChecksMatrix_mulVec_apply, hx]

/-- Exact additive decomposition of syndrome Hamming weight into remaining and deleted checks. -/
theorem hammingNorm_mulVec_eq_add_remaining_deleted (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Finset (Fin m)) (x : Fin n → ZMod 2) :
    hammingNorm (H *ᵥ x) =
      hammingNorm (remainingChecksMatrix H C *ᵥ x) +
        hammingNorm (deletedChecksMatrix H C *ᵥ x) := by
  simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [remainingChecksMatrix_mulVec_apply, deletedChecksMatrix_mulVec_apply]
  by_cases hi : i ∈ C <;> simp [hi]

/-- Exact additive decomposition of syndrome energy into remaining and deleted checks. -/
theorem syndromeEnergy_eq_add_remaining_deleted (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (C : Finset (Fin m)) (x : Fin n → ZMod 2) :
    syndromeEnergy H x =
      hammingNorm (remainingChecksMatrix H C *ᵥ x) +
        hammingNorm (deletedChecksMatrix H C *ᵥ x) := by
  rw [syndromeEnergy_def, hammingNorm_mulVec_eq_add_remaining_deleted]

/-- If the checks in `C` have pairwise disjoint supports, then every bit participates in at most
one check of `C`, so `|H_d *ᵥ x| ≤ |x|`. -/
theorem hammingNorm_deletedChecksMatrix_mulVec_le {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {C : Finset (Fin m)} (hC : HasDisjointCheckSupports H C) (x : Fin n → ZMod 2) :
    hammingNorm (deletedChecksMatrix H C *ᵥ x) ≤ hammingNorm x := by
  classical
  let Sd : Finset (Fin m) :=
    Finset.univ.filter fun i : Fin m ↦ (deletedChecksMatrix H C *ᵥ x) i ≠ 0
  have hmemC : ∀ i ∈ Sd, i ∈ C := fun i hi ↦ by
    have hne := (Finset.mem_filter.mp hi).2
    rw [deletedChecksMatrix_mulVec_apply] at hne
    by_contra hiC; simp [hiC] at hne
  have hex : ∀ i ∈ Sd, ∃ j : Fin n, H i j ≠ 0 ∧ x j ≠ 0 := fun i hi ↦ by
    have hne := (Finset.mem_filter.mp hi).2
    rw [deletedChecksMatrix_mulVec_apply] at hne
    simp only [hmemC i hi, ↓reduceIte, Matrix.mulVec, dotProduct] at hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨j, left_ne_zero_of_mul hj, right_ne_zero_of_mul hj⟩
  by_cases hSd : Sd.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hSd
    obtain ⟨j₀, _, _⟩ := hex i₀ hi₀
    let g : Fin m → Fin n := fun i ↦
      if h : ∃ j : Fin n, H i j ≠ 0 ∧ x j ≠ 0 then Classical.choose h else j₀
    have hg : ∀ i ∈ Sd, H i (g i) ≠ 0 ∧ x (g i) ≠ 0 := fun i hi ↦ by
      have h := hex i hi; simpa [g, h] using Classical.choose_spec h
    change #Sd ≤ #(Finset.univ.filter fun j : Fin n ↦ x j ≠ 0)
    refine Finset.card_le_card_of_injOn g
      (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hg i hi).2⟩))
      fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
    by_contra hne
    exact hC i₁ (hmemC i₁ hi₁) i₂ (hmemC i₂ hi₂) hne (g i₁)
      ⟨(hg i₁ hi₁).1, heq ▸ (hg i₂ hi₂).1⟩
  · change #Sd ≤ hammingNorm x
    rw [Finset.not_nonempty_iff_eq_empty.mp hSd, Finset.card_empty]
    exact Nat.zero_le _

/-- Deleting a pairwise disjoint-support check subset `C` from a `(δ, γ)`-expanding matrix with
`1 < γ` preserves code expansion with reduced parameter `γ - 1`. -/
theorem isCodeExpanding_remainingChecksMatrix {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ : ℝ} {C : Finset (Fin m)} (h : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) :
    (remainingChecksMatrix H C).IsCodeExpanding δ (γ - 1) := by
  refine ⟨h.pos_delta, sub_pos.mpr hγ, fun x hx ↦ ?_⟩
  have hbd := h.bound hx
  have hsplit : (hammingNorm (H *ᵥ x) : ℝ) =
      (hammingNorm (remainingChecksMatrix H C *ᵥ x) : ℝ) +
        (hammingNorm (deletedChecksMatrix H C *ᵥ x) : ℝ) := by
    exact_mod_cast hammingNorm_mulVec_eq_add_remaining_deleted H C x
  have hdel : (hammingNorm (deletedChecksMatrix H C *ᵥ x) : ℝ) ≤ (hammingNorm x : ℝ) := by
    exact_mod_cast hammingNorm_deletedChecksMatrix_mulVec_le hC x
  linarith

/-- Every nonzero codeword of `remainingChecksMatrix H C` has Hamming weight strictly greater
than `δ * n` whenever `H` is `(δ, γ)`-expanding with `1 < γ` and `C` has disjoint supports. -/
theorem hammingNorm_gt_of_mem_checkedBy_remaining {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ : ℝ} {C : Finset (Fin m)} (h : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) {y : Fin n → ZMod 2}
    (hy : y ∈ (remainingChecksMatrix H C).checkedBy) (hy0 : y ≠ 0) :
    δ * (n : ℝ) < (hammingNorm y : ℝ) := by
  simpa [Fintype.card_fin] using
    (isCodeExpanding_remainingChecksMatrix h hγ hC).hammingNorm_gt_of_mem_checkedBy hy hy0

end DeletingChecksExpansion

/-! ### 3. Linear-Well Energy Identity -/

section LinearEnergyWells

variable {m n : ℕ}

/-- Linear-well energy difference lower bound (`eqn:linear_well`): for any configuration
`x ∈ (remainingChecksMatrix H C).checkedBy` and any perturbation `dx`,
`|H_s *ᵥ dx| - |H_d *ᵥ dx| ≤ E(x + dx) - E(x)`. -/
theorem syndromeEnergy_sub_ge_of_mem_checkedBy_remaining {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {C : Finset (Fin m)} {x : Fin n → ZMod 2}
    (hx : x ∈ (remainingChecksMatrix H C).checkedBy) (dx : Fin n → ZMod 2) :
    (hammingNorm (remainingChecksMatrix H C *ᵥ dx) : ℝ) -
        (hammingNorm (deletedChecksMatrix H C *ᵥ dx) : ℝ) ≤
      (syndromeEnergy H (x + dx) : ℝ) - (syndromeEnergy H x : ℝ) := by
  set u := deletedChecksMatrix H C *ᵥ x
  set v := deletedChecksMatrix H C *ᵥ dx
  have hx0 : remainingChecksMatrix H C *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hx
  have hEx : (syndromeEnergy H x : ℝ) = (hammingNorm u : ℝ) := by
    rw [syndromeEnergy_eq_add_remaining_deleted H C x, hx0, hammingNorm_zero, zero_add]
  have hExdx : (syndromeEnergy H (x + dx) : ℝ) =
      (hammingNorm (remainingChecksMatrix H C *ᵥ dx) : ℝ) + (hammingNorm (u + v) : ℝ) := by
    rw [syndromeEnergy_eq_add_remaining_deleted H C (x + dx), Matrix.mulVec_add, hx0, zero_add,
      Matrix.mulVec_add, Nat.cast_add]
  have hinter_real :
      (hammingNorm (u + v) : ℝ) +
          2 * (#(Finset.univ.filter fun i : Fin m ↦ u i ≠ 0 ∧ v i ≠ 0) : ℝ) =
        (hammingNorm u : ℝ) + (hammingNorm v : ℝ) := by
    exact_mod_cast TauCeti.hammingNorm_add_add_two_mul_card_support_inter u v
  have hinter_le_nat :
      #(Finset.univ.filter fun i : Fin m ↦ u i ≠ 0 ∧ v i ≠ 0) ≤ hammingNorm v :=
    Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
  have hinter_le : (#(Finset.univ.filter fun i : Fin m ↦ u i ≠ 0 ∧ v i ≠ 0) : ℝ) ≤
      (hammingNorm v : ℝ) := by exact_mod_cast hinter_le_nat
  linarith

/-- If `H` is `(δ, γ)`-expanding with `2 < γ` and `C` has pairwise disjoint check supports, then
every configuration `x ∈ (remainingChecksMatrix H C).checkedBy` is the bottom of a
`(δ, γ - 2)`-linear energy well for `H`. -/
theorem isBottomOfLinearEnergyWell_of_mem_checkedBy_remaining
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ : ℝ} {C : Finset (Fin m)} {x : Fin n → ZMod 2}
    (h : H.IsCodeExpanding δ γ) (hγ : 2 < γ) (hC : HasDisjointCheckSupports H C)
    (hx : x ∈ (remainingChecksMatrix H C).checkedBy) :
    IsBottomOfLinearEnergyWell H δ (γ - 2) x := by
  refine (isBottomOfLinearEnergyWell_iff H δ (γ - 2) x).mpr
    ⟨h.pos_delta, by linarith, fun dx hdx ↦ ?_⟩
  have hrem_bd : (γ - 1) * (hammingNorm dx : ℝ) ≤
      (hammingNorm (remainingChecksMatrix H C *ᵥ dx) : ℝ) :=
    (isCodeExpanding_remainingChecksMatrix h (by linarith) hC).bound
      (by simpa [Fintype.card_fin] using hdx)
  have hdel_bd : (hammingNorm (deletedChecksMatrix H C *ᵥ dx) : ℝ) ≤ (hammingNorm dx : ℝ) := by
    exact_mod_cast hammingNorm_deletedChecksMatrix_mulVec_le hC dx
  have hdiff := syndromeEnergy_sub_ge_of_mem_checkedBy_remaining hx dx
  rw [syndromeEnergy_def, syndromeEnergy_def] at hdiff
  linarith

end LinearEnergyWells

/-! ### 4. Syndrome-Basis States and Hamming Separation -/

section SyndromeBasisStates

variable {m n : ℕ}

/-- For a full-rank parity-check matrix `H` and check index `c`, a chosen configuration `x_c`
violating solely check `c` (`H *ᵥ x_c = Pi.single c 1`). -/
noncomputable def basisState (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (c : Fin m) : Fin n → ZMod 2 :=
  Classical.choose (h.surjective_mulVecLin (Pi.single c 1))

/-- The syndrome of `basisState H h c` is the unit basis vector `Pi.single c 1`. -/
theorem mulVec_basisState (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (c : Fin m) : H *ᵥ basisState H h c = Pi.single c 1 :=
  Classical.choose_spec (h.surjective_mulVecLin (Pi.single c 1))

/-- Configuration `x_S = ∑ c ∈ S, basisState H h c` violating precisely the checks in `S`. -/
noncomputable def subsetState (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (S : Finset (Fin m)) : Fin n → ZMod 2 :=
  ∑ c ∈ S, basisState H h c

/-- Definitional equality for `subsetState`. -/
theorem subsetState_def (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (S : Finset (Fin m)) : subsetState H h S = ∑ c ∈ S, basisState H h c := rfl

/-- The subset state associated to the empty set of checks is `0`. -/
@[simp]
theorem subsetState_empty (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H) :
    subsetState H h ∅ = 0 := by simp [subsetState_def]

/-- The syndrome of `subsetState H h S` is the indicator vector of `S`. -/
theorem mulVec_subsetState (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (S : Finset (Fin m)) : H *ᵥ subsetState H h S = fun i ↦ if i ∈ S then 1 else 0 := by
  have hlin : H *ᵥ subsetState H h S = ∑ c ∈ S, H *ᵥ basisState H h c :=
    map_sum H.mulVecLin (basisState H h) S
  rw [hlin]
  ext i
  rw [Finset.sum_apply, ← Finset.sum_ite_eq' S i (fun _ ↦ (1 : ZMod 2))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mulVec_basisState, Pi.single_apply]
  by_cases hci : i = c <;> simp [hci, eq_comm]

/-- The syndrome energy of `subsetState H h S` equals `#S`. -/
theorem syndromeEnergy_subsetState (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (S : Finset (Fin m)) : syndromeEnergy H (subsetState H h S) = #S := by
  rw [syndromeEnergy_def, mulVec_subsetState, hammingNorm]
  exact congrArg Finset.card <| Finset.ext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]

/-- Adding any ground state `z ∈ H.checkedBy` leaves the syndrome energy of `subsetState H h S`
equal to `#S`. -/
theorem syndromeEnergy_subsetState_add (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    (S : Finset (Fin m)) {z : Fin n → ZMod 2} (hz : z ∈ H.checkedBy) :
    syndromeEnergy H (subsetState H h S + z) = #S := by
  rw [syndromeEnergy_def, Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hz, add_zero,
    ← syndromeEnergy_def, syndromeEnergy_subsetState]

/-- Every subset state `subsetState H h S` with `S ⊆ C` is a codeword of
`remainingChecksMatrix H C`. -/
theorem subsetState_mem_checkedBy_remaining (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : IsFullRank H) {C S : Finset (Fin m)} (hSC : S ⊆ C) :
    subsetState H h S ∈ (remainingChecksMatrix H C).checkedBy := by
  rw [Matrix.mem_checkedBy_iff]
  ext i
  rw [remainingChecksMatrix_mulVec_apply, mulVec_subsetState]
  by_cases hiC : i ∈ C
  · simp [hiC]
  · simp [hiC, show i ∉ S from fun hiS ↦ hiC (hSC hiS)]

/-- Every symmetry-shifted subset state `subsetState H h S + z` with `S ⊆ C` and
`z ∈ H.checkedBy` belongs to `(remainingChecksMatrix H C).checkedBy`. -/
theorem subsetState_add_mem_checkedBy_remaining (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : IsFullRank H) {C S : Finset (Fin m)} (hSC : S ⊆ C) {z : Fin n → ZMod 2}
    (hz : z ∈ H.checkedBy) :
    subsetState H h S + z ∈ (remainingChecksMatrix H C).checkedBy :=
  Submodule.add_mem _ (subsetState_mem_checkedBy_remaining H h hSC)
    (checkedBy_le_checkedBy_remainingChecksMatrix H C hz)

/-- Distinct check subsets `S₁ ≠ S₂` generate distinct configurations even modulo arbitrary
ground-state symmetry shifts `z₁, z₂ ∈ H.checkedBy`. -/
theorem subsetState_add_ne_of_ne (H : Matrix (Fin m) (Fin n) (ZMod 2)) (h : IsFullRank H)
    {S₁ S₂ : Finset (Fin m)} (hne : S₁ ≠ S₂) {z₁ z₂ : Fin n → ZMod 2}
    (hz₁ : z₁ ∈ H.checkedBy) (hz₂ : z₂ ∈ H.checkedBy) :
    subsetState H h S₁ + z₁ ≠ subsetState H h S₂ + z₂ := by
  intro heq
  apply hne
  have hsyn := congrArg (H *ᵥ ·) heq
  rw [Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hz₁, add_zero, Matrix.mulVec_add,
    Matrix.mem_checkedBy_iff.mp hz₂, add_zero, mulVec_subsetState, mulVec_subsetState] at hsyn
  ext i
  have hi := congrFun hsyn i
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp [h1, h2] at hi ⊢

private theorem hammingDist_eq_hammingNorm_sub {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingDist u v = hammingNorm (u - v) := by
  simp [hammingDist, hammingNorm, sub_ne_zero]

/-- Any two distinct pairs `(S₁, z₁) ≠ (S₂, z₂)` with `S₁, S₂ ⊆ C` and `z₁, z₂ ∈ H.checkedBy`
produce configurations separated by Hamming distance strictly greater than `δ * n`. -/
theorem hammingDist_subsetState_pair_gt {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ : ℝ}
    {C S₁ S₂ : Finset (Fin m)} {z₁ z₂ : Fin n → ZMod 2}
    (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) (hS₁ : S₁ ⊆ C) (hS₂ : S₂ ⊆ C)
    (hz₁ : z₁ ∈ H.checkedBy) (hz₂ : z₂ ∈ H.checkedBy) (hne : (S₁, z₁) ≠ (S₂, z₂)) :
    δ * (n : ℝ) <
      (hammingDist (subsetState H hfull S₁ + z₁) (subsetState H hfull S₂ + z₂) : ℝ) := by
  have hxne : subsetState H hfull S₁ + z₁ ≠ subsetState H hfull S₂ + z₂ := by
    by_cases hS : S₁ = S₂
    · subst hS; exact fun heq ↦ hne (Prod.ext rfl (add_left_cancel heq))
    · exact subsetState_add_ne_of_ne H hfull hS hz₁ hz₂
  have hmem := Submodule.sub_mem _
    (subsetState_add_mem_checkedBy_remaining H hfull hS₁ hz₁)
    (subsetState_add_mem_checkedBy_remaining H hfull hS₂ hz₂)
  rw [hammingDist_eq_hammingNorm_sub]
  exact hammingNorm_gt_of_mem_checkedBy_remaining hexp hγ hC hmem (sub_ne_zero.mpr hxne)

/-- Any two distinct subsets `S₁ ≠ S₂ ⊆ C` yield configurations separated by Hamming distance
strictly greater than `δ * n` modulo arbitrary ground-state shifts. -/
theorem hammingDist_subsetState_gt {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ : ℝ}
    {C S₁ S₂ : Finset (Fin m)} {z₁ z₂ : Fin n → ZMod 2}
    (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) (hS₁ : S₁ ⊆ C) (hS₂ : S₂ ⊆ C) (hne : S₁ ≠ S₂)
    (hz₁ : z₁ ∈ H.checkedBy) (hz₂ : z₂ ∈ H.checkedBy) :
    δ * (n : ℝ) <
      (hammingDist (subsetState H hfull S₁ + z₁) (subsetState H hfull S₂ + z₂) : ℝ) :=
  hammingDist_subsetState_pair_gt hfull hexp hγ hC hS₁ hS₂ hz₁ hz₂
    (fun h ↦ hne (congrArg Prod.fst h))

/-- Every nonempty subset `S ⊆ C` yields configurations at Hamming distance strictly greater than
`δ * n` from every ground state `z₂ ∈ H.checkedBy`. -/
theorem hammingDist_subsetState_ground_gt {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ : ℝ}
    {C S : Finset (Fin m)} {z₁ z₂ : Fin n → ZMod 2}
    (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) (hS : S ⊆ C) (hSne : S.Nonempty)
    (hz₁ : z₁ ∈ H.checkedBy) (hz₂ : z₂ ∈ H.checkedBy) :
    δ * (n : ℝ) < (hammingDist (subsetState H hfull S + z₁) z₂ : ℝ) := by
  simpa using hammingDist_subsetState_gt hfull hexp hγ hC hS (Finset.empty_subset C)
    hSne.ne_empty hz₁ hz₂

end SyndromeBasisStates

/-! ### 5. Cluster Separation, Energy Barriers, and Main Theorems -/

section MainTheorems

variable {m n : ℕ}

/-- The `Finset` of `ξ`-clusters of `lowEnergySet H ε` that contain no ground states of `H`. -/
noncomputable def nonGroundClusters (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ) :
    Finset (Finset (Fin n → ZMod 2)) := by
  classical
  exact (clusterPartition (lowEnergySet H ε) ξ).filter fun K ↦ ∀ g ∈ H.checkedBy, g ∉ K

/-- Membership characterization for `nonGroundClusters`. -/
@[simp, grind =]
theorem mem_nonGroundClusters_iff (H : Matrix (Fin m) (Fin n) (ZMod 2)) (ε ξ : ℝ)
    (K : Finset (Fin n → ZMod 2)) :
    K ∈ nonGroundClusters H ε ξ ↔
      K ∈ clusterPartition (lowEnergySet H ε) ξ ∧ ∀ g ∈ H.checkedBy, g ∉ K := by
  classical
  simp [nonGroundClusters]

private theorem energy_barrier_lower_bound_local {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ : ℝ} (h : H.IsCodeExpanding δ γ) {x y : Fin n → ZMod 2}
    (hd : (hammingDist x y : ℝ) ≤ δ * (n : ℝ)) :
    γ * (hammingDist x y : ℝ) - 2 * (syndromeEnergy H x : ℝ) ≤
      (syndromeEnergy H y : ℝ) - (syndromeEnergy H x : ℝ) := by
  have hexp := h.bound (x := x - y) (by rwa [← hammingDist_eq_hammingNorm_sub, Fintype.card_fin])
  rw [← hammingDist_eq_hammingNorm_sub, Matrix.mulVec_sub] at hexp
  have htri_nat : hammingNorm (H *ᵥ x - H *ᵥ y) ≤ hammingNorm (H *ᵥ x) + hammingNorm (H *ᵥ y) := by
    rw [← hammingDist_eq_hammingNorm_sub]
    simpa [hammingDist_zero_right, hammingDist_zero_left] using
      hammingDist_triangle (H *ᵥ x) 0 (H *ᵥ y)
  have htri : (hammingNorm (H *ᵥ x - H *ᵥ y) : ℝ) ≤
      (hammingNorm (H *ᵥ x) : ℝ) + (hammingNorm (H *ᵥ y) : ℝ) := by exact_mod_cast htri_nat
  rw [syndromeEnergy_def, syndromeEnergy_def]; linarith

private theorem exists_adjacent_crossing_of_isChain_local {α : Type*} {P : α → Prop}
    {R : α → α → Prop} {v : List α} {x y : α}
    (hchain : v.IsChain R) (hhead : v.head? = some x) (hlast : v.getLast? = some y)
    (hPx : P x) (hPy : ¬ P y) :
    ∃ u ∈ v, ∃ w ∈ v, P u ∧ ¬ P w ∧ R u w := by
  induction v generalizing x with
  | nil => simp at hhead
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact absurd (hlast ▸ hPx) hPy
    | cons b t' =>
      obtain ⟨hab, hchain'⟩ := List.isChain_cons_cons.mp hchain
      by_cases hPb : P b
      · obtain ⟨u, hu, w, hw, hPu, hPw, hR⟩ := ih hchain' rfl (by simpa using hlast) hPb
        exact ⟨u, List.mem_cons_of_mem a hu, w, List.mem_cons_of_mem a hw, hPu, hPw, hR⟩
      · exact ⟨a, List.mem_cons_self .., b,
          List.mem_cons_of_mem a (List.mem_cons_self ..), hPx, hPb, hab⟩

private theorem exists_crossing_energy_gt_local {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε η : ℝ} {x y : Fin n → ZMod 2} {v : List (Fin n → ZMod 2)}
    (h : H.IsCodeExpanding δ γ) (hε0 : 0 ≤ ε) (hη : η ≤ δ - 2 * ε / γ)
    (hx : (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ))
    (hxy : (2 * ε / γ) * (n : ℝ) < (hammingDist x y : ℝ))
    (hv : IsXiStepPath Finset.univ η v) (hhead : v.head? = some x)
    (hlast : v.getLast? = some y) :
    ∃ z ∈ v,
      (2 * ε / γ) * (n : ℝ) < (hammingDist x z : ℝ) ∧
      (hammingDist x z : ℝ) < δ * (n : ℝ) ∧
      ε * (n : ℝ) < (syndromeEnergy H z : ℝ) := by
  have hγ : 0 < γ := h.pos_gamma
  have hPx : (hammingDist x x : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
    rw [hammingDist_self, Nat.cast_zero]; positivity
  obtain ⟨_, _, hchain⟩ := (isXiStepPath_iff Finset.univ η v).mp hv
  obtain ⟨u, _, w, hw, hPu, hPw, huw⟩ := exists_adjacent_crossing_of_isChain_local
    (P := fun z ↦ (hammingDist x z : ℝ) ≤ (2 * ε / γ) * (n : ℝ))
    hchain hhead hlast hPx (not_le.mpr hxy)
  push Not at hPw
  have htri : (hammingDist x w : ℝ) ≤ (hammingDist x u : ℝ) + (hammingDist u w : ℝ) := by
    exact_mod_cast hammingDist_triangle x u w
  have hdw_lt : (hammingDist x w : ℝ) < δ * (n : ℝ) := by
    have hsum : (2 * ε / γ + η) * (n : ℝ) ≤ δ * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith
  have hbar := energy_barrier_lower_bound_local h hdw_lt.le
  have hγd : 2 * ε * (n : ℝ) < γ * (hammingDist x w : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hPw hγ
    have hsimp : γ * ((2 * ε / γ) * (n : ℝ)) = 2 * ε * (n : ℝ) := by field_simp [hγ.ne']
    linarith
  exact ⟨w, hw, hPw, hdw_lt, by linarith⟩

private theorem cluster_diameter_le_local {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ ε ξ : ℝ}
    {x y : Fin n → ZMod 2} (h : H.IsCodeExpanding δ γ) (hε0 : 0 ≤ ε)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hconn : XiConnected (lowEnergySet H ε) ξ x y) :
    (hammingDist x y : ℝ) ≤ (2 * ε / γ) * (n : ℝ) := by
  by_contra hgt
  push Not at hgt
  have hxE : (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ) := by
    rw [syndromeEnergy_def]; exact (mem_lowEnergySet_iff H ε x).mp hconn.left_mem
  obtain ⟨v, hv, hhead, hlast⟩ := hconn
  obtain ⟨hvne, hvΩ, hchain⟩ := (isXiStepPath_iff (lowEnergySet H ε) ξ v).mp hv
  obtain ⟨z, hz, _, _, hzE⟩ := exists_crossing_energy_gt_local h hε0 hξ hxE hgt
    ((isXiStepPath_iff Finset.univ ξ v).mpr ⟨hvne, fun w _ ↦ Finset.mem_univ w, hchain⟩)
    hhead hlast
  have hz_le : (syndromeEnergy H z : ℝ) ≤ ε * (n : ℝ) := by
    rw [syndromeEnergy_def]; exact (mem_lowEnergySet_iff H ε z).mp (hvΩ z hz)
  linarith

private theorem div_pow_le_choose_real {a k : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) :
    ((a : ℝ) / (k : ℝ)) ^ k ≤ (a.choose k : ℝ) := by
  have hprod : a ^ k * k.factorial ≤ a.descFactorial k * k ^ k := by
    have h1 : a ^ k * k.factorial = ∏ i ∈ Finset.range k, (a * (k - i)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have h2 : a.descFactorial k * k ^ k = ∏ i ∈ Finset.range k, ((a - i) * k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range]
    rw [h1, h2]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib]
    exact Nat.sub_le_sub_left (by rw [mul_comm a i]; exact Nat.mul_le_mul_left i hka) _
  rw [mul_comm (a ^ k), Nat.descFactorial_eq_factorial_mul_choose, mul_assoc] at hprod
  have hnat : a ^ k ≤ a.choose k * k ^ k := Nat.le_of_mul_le_mul_left hprod (Nat.factorial_pos k)
  rw [div_pow, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hk) k)]
  exact_mod_cast hnat

private theorem exp_lower_bound_choose_of_rate {a n : ℕ} {rc ε : ℝ}
    (hn : 0 < n) (hε0 : 0 < ε) (hεr : ε < rc) (hC : rc * (n : ℝ) ≤ (a : ℝ))
    (hk : 1 ≤ ⌊ε * (n : ℝ)⌋₊) :
    1 < rc / ε ∧ (rc / ε) ^ ⌊ε * (n : ℝ)⌋₊ ≤ (a.choose ⌊ε * (n : ℝ)⌋₊ : ℝ) := by
  set k : ℕ := ⌊ε * (n : ℝ)⌋₊
  have hc_gt : 1 < rc / ε := (one_lt_div hε0).mpr hεr
  have hk_le_real : (k : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_le_a : k ≤ a := by
    have hlt : (k : ℝ) < (a : ℝ) :=
      hk_le_real.trans_lt ((mul_lt_mul_of_pos_right hεr (Nat.cast_pos.mpr hn)).trans_le hC)
    exact_mod_cast hlt.le
  have hratio : rc / ε ≤ (a : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
    have h1 : (rc / ε) * (k : ℝ) ≤ (rc / ε) * (ε * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_le_real (by linarith)
    have h2 : (rc / ε) * (ε * (n : ℝ)) = rc * (n : ℝ) := by field_simp [hε0.ne']
    linarith
  exact ⟨hc_gt, (pow_le_pow_left₀ (by linarith) hratio k).trans (div_pow_le_choose_real hk hk_le_a)⟩

private theorem card_powerset_ge_half {α : Type*} (C : Finset α) (hC : 1 ≤ #C) :
    2 ^ (#C - 1) ≤ #(C.powerset.filter fun S ↦ #C ≤ 2 * #S) := by
  classical
  let A := C.powerset.filter fun S ↦ #C ≤ 2 * #S
  let B := C.powerset.filter fun S ↦ ¬ (#C ≤ 2 * #S)
  have hsum : #A + #B = 2 ^ #C := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have hBA : #B ≤ #A := by
    refine Finset.card_le_card_of_injOn (fun S ↦ C \ S) (fun S hS ↦ ?_) fun S₁ hS₁ S₂ hS₂ heq ↦ ?_
    · simp only [B, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.1]
      have hle : #S ≤ #C := Finset.card_le_card hS.1
      omega
    · dsimp only at heq
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      rw [← Finset.sdiff_sdiff_eq_self hS₁.1, heq, Finset.sdiff_sdiff_eq_self hS₂.1]
  have hpow : 2 ^ #C = 2 * 2 ^ (#C - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hC, pow_succ']
  change 2 ^ (#C - 1) ≤ #A; omega

private theorem xiCluster_subsetState_mem_nonGroundClusters {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε ξ : ℝ} {C S : Finset (Fin m)} {z : Fin n → ZMod 2}
    (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) (hn : 0 < n) (hε0 : 0 < ε) (hεδγ : ε < δ * γ / 2)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hk : 1 ≤ ⌊ε * (n : ℝ)⌋₊)
    (hS : S ∈ C.powersetCard ⌊ε * (n : ℝ)⌋₊) (hz : z ∈ H.checkedBy) :
    xiCluster (lowEnergySet H ε) ξ (subsetState H hfull S + z) ∈ nonGroundClusters H ε ξ := by
  obtain ⟨hSC, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hx_low : subsetState H hfull S + z ∈ lowEnergySet H ε := by
    rw [mem_lowEnergySet_iff, ← syndromeEnergy_def,
      syndromeEnergy_subsetState_add H hfull S hz, hScard]
    exact Nat.floor_le (by positivity)
  refine (mem_nonGroundClusters_iff H ε ξ _).mpr
    ⟨(mem_clusterPartition_iff (lowEnergySet H ε) ξ _).mpr ⟨_, hx_low, rfl⟩, fun g hg hgK ↦ ?_⟩
  have hμ_lt : (2 * ε / γ) * (n : ℝ) < δ * (n : ℝ) :=
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hexp.pos_gamma).mpr (by linarith)) (Nat.cast_pos.mpr hn)
  have hdiam := cluster_diameter_le_local hexp hε0.le hξ ((mem_xiCluster_iff ..).mp hgK)
  have hdist := hammingDist_subsetState_ground_gt hfull hexp hγ hC hSC
    (Finset.card_pos.mp (hScard.symm ▸ hk)) hz hg
  linarith

private theorem xiCluster_subsetState_ne {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε ξ : ℝ} {C S₁ S₂ : Finset (Fin m)} {z₁ z₂ : Fin n → ZMod 2}
    (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ)
    (hC : HasDisjointCheckSupports H C) (hn : 0 < n) (hε0 : 0 < ε) (hεδγ : ε < δ * γ / 2)
    (hξ : ξ ≤ δ - 2 * ε / γ) (hS₁ : S₁ ∈ C.powersetCard ⌊ε * (n : ℝ)⌋₊)
    (hS₂ : S₂ ∈ C.powersetCard ⌊ε * (n : ℝ)⌋₊) (hz₁ : z₁ ∈ H.checkedBy) (hz₂ : z₂ ∈ H.checkedBy)
    (hne : (S₁, z₁) ≠ (S₂, z₂)) :
    xiCluster (lowEnergySet H ε) ξ (subsetState H hfull S₁ + z₁) ≠
      xiCluster (lowEnergySet H ε) ξ (subsetState H hfull S₂ + z₂) := by
  intro heq
  obtain ⟨hS₁C, _⟩ := Finset.mem_powersetCard.mp hS₁
  obtain ⟨hS₂C, hS₂card⟩ := Finset.mem_powersetCard.mp hS₂
  have hx₂_low : subsetState H hfull S₂ + z₂ ∈ lowEnergySet H ε := by
    rw [mem_lowEnergySet_iff, ← syndromeEnergy_def,
      syndromeEnergy_subsetState_add H hfull S₂ hz₂, hS₂card]
    exact Nat.floor_le (by positivity)
  have hμ_lt : (2 * ε / γ) * (n : ℝ) < δ * (n : ℝ) :=
    mul_lt_mul_of_pos_right ((div_lt_iff₀ hexp.pos_gamma).mpr (by linarith)) (Nat.cast_pos.mpr hn)
  have hdiam := cluster_diameter_le_local hexp hε0.le hξ
    ((mem_xiCluster_iff ..).mp (heq ▸ mem_xiCluster_self hx₂_low))
  have hdist := hammingDist_subsetState_pair_gt hfull hexp hγ hC hS₁C hS₂C hz₁ hz₂ hne
  linarith

/-- **Energy barrier between distinct clusters**: any `ξ`-step path in configuration space joining
configurations `x ∈ K₁` and `y ∈ K₂` from distinct clusters `K₁ ≠ K₂` of
`clusterPartition (lowEnergySet H ε) ξ` visits a state `z` with `E(z) > ε * n`. -/
theorem energy_barrier_between_clusters {H : Matrix (Fin m) (Fin n) (ZMod 2)} {ε ξ : ℝ}
    {K₁ K₂ : Finset (Fin n → ZMod 2)} (hK₁ : K₁ ∈ clusterPartition (lowEnergySet H ε) ξ)
    (hK₂ : K₂ ∈ clusterPartition (lowEnergySet H ε) ξ) (hne : K₁ ≠ K₂)
    {x y : Fin n → ZMod 2} (hx : x ∈ K₁) (hy : y ∈ K₂) {v : List (Fin n → ZMod 2)}
    (hv : IsXiStepPath Finset.univ ξ v) (hhead : v.head? = some x)
    (hlast : v.getLast? = some y) :
    ∃ z ∈ v, ε * (n : ℝ) < (syndromeEnergy H z : ℝ) ∧
      ε * (n : ℝ) - (syndromeEnergy H x : ℝ) <
        (syndromeEnergy H z : ℝ) - (syndromeEnergy H x : ℝ) := by
  by_contra hno
  push Not at hno
  have hv_low : ∀ z ∈ v, z ∈ lowEnergySet H ε := fun z hz ↦ by
    rw [mem_lowEnergySet_iff, ← syndromeEnergy_def]
    by_contra hgt; push Not at hgt; linarith [hno z hz hgt]
  obtain ⟨hvne, _, hvch⟩ := (isXiStepPath_iff Finset.univ ξ v).mp hv
  have hconn : XiConnected (lowEnergySet H ε) ξ x y :=
    ⟨v, (isXiStepPath_iff (lowEnergySet H ε) ξ v).mpr ⟨hvne, hv_low, hvch⟩, hhead, hlast⟩
  obtain ⟨a, _, rfl⟩ := (mem_clusterPartition_iff (lowEnergySet H ε) ξ K₁).mp hK₁
  obtain ⟨b, _, rfl⟩ := (mem_clusterPartition_iff (lowEnergySet H ε) ξ K₂).mp hK₂
  exact hne (xiCluster_eq_of_xiConnected (xiConnected_trans
    (xiConnected_trans ((mem_xiCluster_iff ..).mp hx) hconn)
    (xiConnected_symm ((mem_xiCluster_iff ..).mp hy))))

/-- **Energy barrier along separated paths**: for a `(δ, γ)`-expanding matrix `H` with `0 < n`,
`ε < δ * γ / 2`, and `η ≤ δ - 2 * ε / γ`, any `η`-step path from `x` (`E(x) ≤ ε * n`) to `y`
(`d_H(x, y) ≥ δ * n`) visits a state `z` with `(2 * ε / γ) * n < d_H(x, z) < δ * n` and
`E(z) > ε * n`. -/
theorem energy_barrier_along_separated_path {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {δ γ ε η : ℝ} {x y : Fin n → ZMod 2} {v : List (Fin n → ZMod 2)}
    (h : H.IsCodeExpanding δ γ) (hn : 0 < n) (hεδγ : ε < δ * γ / 2)
    (hη : η ≤ δ - 2 * ε / γ) (hx : (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ))
    (hxy : δ * (n : ℝ) ≤ (hammingDist x y : ℝ)) (hv : IsXiStepPath Finset.univ η v)
    (hhead : v.head? = some x) (hlast : v.getLast? = some y) :
    ∃ z ∈ v,
      (2 * ε / γ) * (n : ℝ) < (hammingDist x z : ℝ) ∧
      (hammingDist x z : ℝ) < δ * (n : ℝ) ∧
      ε * (n : ℝ) < (syndromeEnergy H z : ℝ) ∧
      ε * (n : ℝ) - (syndromeEnergy H x : ℝ) <
        (syndromeEnergy H z : ℝ) - (syndromeEnergy H x : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hε0 : 0 ≤ ε := by
    have hx_nn : (0 : ℝ) ≤ (syndromeEnergy H x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hμ_lt : (2 * ε / γ) * (n : ℝ) < (hammingDist x y : ℝ) :=
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ h.pos_gamma).mpr (by linarith)) hn_pos).trans_le hxy
  obtain ⟨z, hz, h1, h2, h3⟩ :=
    exists_crossing_energy_gt_local h hε0 hη hx hμ_lt hv hhead hlast
  exact ⟨z, hz, h1, h2, h3, by linarith⟩

/-- Ground-state-free cluster count from a pairwise disjoint-support check subset `C`: there are
at least `2 ^ (n - m) * (#C).choose ⌊ε * n⌋₊` ground-state-free clusters in
`nonGroundClusters H ε ξ`. -/
theorem card_nonGroundClusters_ge {H : Matrix (Fin m) (Fin n) (ZMod 2)} {δ γ ε ξ : ℝ}
    {C : Finset (Fin m)} (hfull : IsFullRank H) (hexp : H.IsCodeExpanding δ γ)
    (hγ : 1 < γ) (hC : HasDisjointCheckSupports H C) (hn : 0 < n) (hε0 : 0 < ε)
    (hεδγ : ε < δ * γ / 2) (hξ : ξ ≤ δ - 2 * ε / γ) (hk : 1 ≤ ⌊ε * (n : ℝ)⌋₊) :
    2 ^ (n - m) * (#C).choose ⌊ε * (n : ℝ)⌋₊ ≤ #(nonGroundClusters H ε ξ) := by
  classical
  have hlow_zero : ∀ z : Fin n → ZMod 2, z ∈ lowEnergySet H 0 ↔ z ∈ H.checkedBy :=
    fun z ↦ by simp [mem_lowEnergySet_iff, Matrix.mem_checkedBy_iff]
  let D := C.powersetCard ⌊ε * (n : ℝ)⌋₊ ×ˢ lowEnergySet H 0
  have hD_card : #D = 2 ^ (n - m) * (#C).choose ⌊ε * (n : ℝ)⌋₊ := by
    rw [Finset.card_product, Finset.card_powersetCard, hfull.card_lowEnergySet_zero, mul_comm]
  rw [← hD_card]
  refine Finset.card_le_card_of_injOn
    (fun p ↦ xiCluster (lowEnergySet H ε) ξ (subsetState H hfull p.1 + p.2)) ?_ ?_
  · rintro ⟨S, z⟩ hp
    obtain ⟨hS_pc, hz_low⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr <| xiCluster_subsetState_mem_nonGroundClusters hfull hexp hγ hC
      hn hε0 hεδγ hξ hk hS_pc ((hlow_zero z).mp hz_low)
  · rintro ⟨S₁, z₁⟩ hp₁ ⟨S₂, z₂⟩ hp₂ heq
    dsimp only at heq; by_contra hne
    obtain ⟨hS₁_pc, hz₁_low⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨hS₂_pc, hz₂_low⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
    exact xiCluster_subsetState_ne hfull hexp hγ hC hn hε0 hεδγ hξ hS₁_pc hS₂_pc
      ((hlow_zero z₁).mp hz₁_low) ((hlow_zero z₂).mp hz₂_low) hne heq

/-- Explicit exponential lower bound on the number of ground-state-free low-energy clusters:
for `0 < ε < min (δ * γ / 2) ((1 - r) / (1 + b * w))`, setting
`c = ((1 - r) / (1 + b * w)) / ε > 1`, there are at least `2 ^ (n - m) * c ^ ⌊ε * n⌋₊`
ground-state-free clusters in `nonGroundClusters H ε ξ`. -/
theorem exp_lower_bound_choose_nonGroundClusters {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {w b : ℕ} {δ γ ε ξ : ℝ} (hfull : IsFullRank H) (hsparse : IsSparseMatrix H w b)
    (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ) (hn : 0 < n) (hε0 : 0 < ε)
    (hεδγ : ε < δ * γ / 2) (hεr : ε < (1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ)))
    (hξ : ξ ≤ δ - 2 * ε / γ) (hk : 1 ≤ ⌊ε * (n : ℝ)⌋₊) :
    1 < ((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) / ε ∧
      ((2 : ℝ) ^ (n - m)) *
          (((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) / ε) ^ ⌊ε * (n : ℝ)⌋₊ ≤
        (#(nonGroundClusters H ε ξ) : ℝ) := by
  obtain ⟨C, hCdisj, hCrate⟩ := exists_disjointCheckSupports_rate_bound hsparse hn
  obtain ⟨hc_gt, hpow_le⟩ := exp_lower_bound_choose_of_rate hn hε0 hεr hCrate hk
  have hclust : ((2 : ℝ) ^ (n - m)) * ((#C).choose ⌊ε * (n : ℝ)⌋₊ : ℝ) ≤
      (#(nonGroundClusters H ε ξ) : ℝ) := by
    exact_mod_cast card_nonGroundClusters_ge hfull hexp hγ hCdisj hn hε0 hεδγ hξ hk
  exact ⟨hc_gt, (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hclust⟩

/-- **Separated low-energy states and ground-state-free clusters from deleting checks**
(`thm:low_energy_separated`): for a full-rank, `(w, b)`-sparse, `(δ, γ)`-expanding parity-check
matrix `H` with `1 < γ` and `0 < n`, there exist a disjoint-support check subset `C` of size at
least `((1 - codeRate m n) / (1 + b * w)) * n` and states `xState` yielding:
(i) exponentially many positive-energy states per symmetry sector pairwise `(> δ * n)`-separated
from each other and from ground states;
(ii) exponentially many ground-state-free clusters in `nonGroundClusters H ε ξ` for every
`0 < ε < min (δ * γ / 2) ((1 - codeRate m n) / (1 + b * w))` and `ξ ≤ δ - 2 * ε / γ`; and
(iii) extensive energy barriers between distinct clusters and along separated paths. -/
theorem thm_low_energy_separated {H : Matrix (Fin m) (Fin n) (ZMod 2)} {w b : ℕ} {δ γ : ℝ}
    (hfull : IsFullRank H) (hsparse : IsSparseMatrix H w b)
    (hexp : H.IsCodeExpanding δ γ) (hγ : 1 < γ) (hn : 0 < n) :
    ∃ C : Finset (Fin m), ∃ xState : Finset (Fin m) → (Fin n → ZMod 2),
      HasDisjointCheckSupports H C ∧
      ((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) * (n : ℝ) ≤ (#C : ℝ) ∧
      ((∀ S ⊆ C, ∀ z ∈ H.checkedBy, syndromeEnergy H (xState S + z) = #S) ∧
       (∀ S₁ ⊆ C, ∀ S₂ ⊆ C, S₁ ≠ S₂ → ∀ z₁ ∈ H.checkedBy, ∀ z₂ ∈ H.checkedBy,
          δ * (n : ℝ) < (hammingDist (xState S₁ + z₁) (xState S₂ + z₂) : ℝ)) ∧
       (∀ S ⊆ C, S.Nonempty → ∀ z₁ ∈ H.checkedBy, ∀ z₂ ∈ H.checkedBy,
          δ * (n : ℝ) < (hammingDist (xState S + z₁) z₂ : ℝ)) ∧
       (∀ z ∈ H.checkedBy,
          #((C.powerset.erase ∅).image fun S ↦ xState S + z) = 2 ^ #C - 1 ∧
          (1 ≤ #C → 2 ^ (#C - 1) ≤
            #((C.powerset.filter fun S ↦ #C ≤ 2 * #S).image fun S ↦ xState S + z)) ∧
          (∀ k : ℕ, #((C.powersetCard k).image fun S ↦ xState S + z) = (#C).choose k))) ∧
      (∀ ε ξ : ℝ, 0 < ε → ε < δ * γ / 2 →
        ε < (1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ)) →
        ξ ≤ δ - 2 * ε / γ → 1 ≤ ⌊ε * (n : ℝ)⌋₊ →
        (∀ S ∈ C.powersetCard ⌊ε * (n : ℝ)⌋₊, ∀ z ∈ H.checkedBy,
          xiCluster (lowEnergySet H ε) ξ (xState S + z) ∈ nonGroundClusters H ε ξ) ∧
        (∀ S₁ ∈ C.powersetCard ⌊ε * (n : ℝ)⌋₊, ∀ S₂ ∈ C.powersetCard ⌊ε * (n : ℝ)⌋₊,
          ∀ z₁ ∈ H.checkedBy, ∀ z₂ ∈ H.checkedBy, (S₁, z₁) ≠ (S₂, z₂) →
          xiCluster (lowEnergySet H ε) ξ (xState S₁ + z₁) ≠
            xiCluster (lowEnergySet H ε) ξ (xState S₂ + z₂)) ∧
        2 ^ (n - m) * (#C).choose ⌊ε * (n : ℝ)⌋₊ ≤ #(nonGroundClusters H ε ξ) ∧
        1 < ((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) / ε ∧
        ((2 : ℝ) ^ (n - m)) *
            (((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) / ε) ^ ⌊ε * (n : ℝ)⌋₊ ≤
          (#(nonGroundClusters H ε ξ) : ℝ)) ∧
      (∀ ε ξ : ℝ,
        (∀ K₁ ∈ clusterPartition (lowEnergySet H ε) ξ,
          ∀ K₂ ∈ clusterPartition (lowEnergySet H ε) ξ, K₁ ≠ K₂ →
          ∀ x ∈ K₁, ∀ y ∈ K₂, ∀ v : List (Fin n → ZMod 2),
          IsXiStepPath Finset.univ ξ v → v.head? = some x → v.getLast? = some y →
          ∃ z ∈ v, ε * (n : ℝ) < (syndromeEnergy H z : ℝ) ∧
            ε * (n : ℝ) - (syndromeEnergy H x : ℝ) <
              (syndromeEnergy H z : ℝ) - (syndromeEnergy H x : ℝ)) ∧
        (ε < δ * γ / 2 → ∀ η : ℝ, η ≤ δ - 2 * ε / γ →
          ∀ x y : Fin n → ZMod 2, (syndromeEnergy H x : ℝ) ≤ ε * (n : ℝ) →
          δ * (n : ℝ) ≤ (hammingDist x y : ℝ) → ∀ v : List (Fin n → ZMod 2),
          IsXiStepPath Finset.univ η v → v.head? = some x → v.getLast? = some y →
          ∃ z ∈ v,
            (2 * ε / γ) * (n : ℝ) < (hammingDist x z : ℝ) ∧
            (hammingDist x z : ℝ) < δ * (n : ℝ) ∧
            ε * (n : ℝ) < (syndromeEnergy H z : ℝ) ∧
            ε * (n : ℝ) - (syndromeEnergy H x : ℝ) <
              (syndromeEnergy H z : ℝ) - (syndromeEnergy H x : ℝ))) := by
  classical
  obtain ⟨C, hCdisj, hCrate⟩ := exists_disjointCheckSupports_rate_bound hsparse hn
  refine ⟨C, subsetState H hfull, hCdisj, hCrate, ?_, ?_, ?_⟩
  · refine ⟨fun S _ z hz ↦ syndromeEnergy_subsetState_add H hfull S hz,
      fun S₁ hS₁ S₂ hS₂ hne z₁ hz₁ z₂ hz₂ ↦
        hammingDist_subsetState_gt hfull hexp hγ hCdisj hS₁ hS₂ hne hz₁ hz₂,
      fun S hS hSne z₁ hz₁ z₂ hz₂ ↦
        hammingDist_subsetState_ground_gt hfull hexp hγ hCdisj hS hSne hz₁ hz₂, fun z hz ↦ ?_⟩
    have hinj : Function.Injective (fun S : Finset (Fin m) ↦ subsetState H hfull S + z) :=
      fun _ _ heq ↦ by_contra fun hne ↦ subsetState_add_ne_of_ne H hfull hne hz hz heq
    refine ⟨?_, fun hCpos ↦ ?_, fun k ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ hinj,
        Finset.card_erase_of_mem (Finset.empty_mem_powerset C), Finset.card_powerset]
    · rw [Finset.card_image_of_injective _ hinj]; exact card_powerset_ge_half C hCpos
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard]
  · intro ε ξ hε0 hεδγ hεr hξ hk
    have hcount := card_nonGroundClusters_ge hfull hexp hγ hCdisj hn hε0 hεδγ hξ hk
    obtain ⟨hc_gt, hpow_le⟩ := exp_lower_bound_choose_of_rate hn hε0 hεr hCrate hk
    have hcount_real : ((2 : ℝ) ^ (n - m)) * ((#C).choose ⌊ε * (n : ℝ)⌋₊ : ℝ) ≤
        (#(nonGroundClusters H ε ξ) : ℝ) := by exact_mod_cast hcount
    exact ⟨fun S hS z hz ↦
        xiCluster_subsetState_mem_nonGroundClusters hfull hexp hγ hCdisj hn hε0 hεδγ hξ hk hS hz,
      fun S₁ hS₁ S₂ hS₂ z₁ hz₁ z₂ hz₂ hne ↦
        xiCluster_subsetState_ne hfull hexp hγ hCdisj hn hε0 hεδγ hξ hS₁ hS₂ hz₁ hz₂ hne,
      hcount, hc_gt, (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hcount_real⟩
  · intro ε ξ
    exact ⟨fun K₁ hK₁ K₂ hK₂ hne x hx y hy v hv hh hl ↦
        energy_barrier_between_clusters hK₁ hK₂ hne hx hy hv hh hl,
      fun hεδγ η hη x y hx hxy v hv hh hl ↦
        energy_barrier_along_separated_path hexp hn hεδγ hη hx hxy hv hh hl⟩

/-- **Exponentially many bottoms of linear energy wells** (`thm:energy_landscape_linear`):
under the hypotheses of `thm_low_energy_separated` with `2 < γ`, every `xState S + z`
(`S ⊆ C`, `z ∈ H.checkedBy`) has energy `#S` and is the bottom of a `(δ, γ - 2)`-linear energy
well, with all nonempty `S ⊆ C` lying in distinct `(> δ * n)`-separated ground-state cosets and
giving exponentially many positive-energy linear-well bottoms up to ground-state symmetries. -/
theorem thm_energy_landscape_linear {H : Matrix (Fin m) (Fin n) (ZMod 2)} {w b : ℕ} {δ γ : ℝ}
    (hfull : IsFullRank H) (hsparse : IsSparseMatrix H w b)
    (hexp : H.IsCodeExpanding δ γ) (hγ : 2 < γ) (hn : 0 < n) :
    ∃ C : Finset (Fin m), ∃ xState : Finset (Fin m) → (Fin n → ZMod 2),
      HasDisjointCheckSupports H C ∧
      ((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) * (n : ℝ) ≤ (#C : ℝ) ∧
      (∀ S ⊆ C, ∀ z ∈ H.checkedBy,
        syndromeEnergy H (xState S + z) = #S ∧
        IsBottomOfLinearEnergyWell H δ (γ - 2) (xState S + z)) ∧
      (∀ S₁ ⊆ C, ∀ S₂ ⊆ C, S₁ ≠ S₂ → ∀ z₁ ∈ H.checkedBy, ∀ z₂ ∈ H.checkedBy,
        δ * (n : ℝ) < (hammingDist (xState S₁ + z₁) (xState S₂ + z₂) : ℝ)) ∧
      (∀ S ⊆ C, S.Nonempty → ∀ z₁ ∈ H.checkedBy, ∀ z₂ ∈ H.checkedBy,
        δ * (n : ℝ) < (hammingDist (xState S + z₁) z₂ : ℝ)) ∧
      #((C.powerset.erase ∅).image xState) = 2 ^ #C - 1 ∧
      (1 ≤ #C → 2 ^ (#C - 1) ≤
        #((C.powerset.filter fun S ↦ #C ≤ 2 * #S).image xState)) ∧
      (∀ ε : ℝ, 0 < ε → ε < (1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ)) →
        1 ≤ ⌊ε * (n : ℝ)⌋₊ →
        #((C.powersetCard ⌊ε * (n : ℝ)⌋₊).image xState) = (#C).choose ⌊ε * (n : ℝ)⌋₊ ∧
        1 < ((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) / ε ∧
        (((1 - codeRate m n) / (1 + (b : ℝ) * (w : ℝ))) / ε) ^ ⌊ε * (n : ℝ)⌋₊ ≤
          (#((C.powersetCard ⌊ε * (n : ℝ)⌋₊).image xState) : ℝ)) := by
  classical
  obtain ⟨C, hCdisj, hCrate⟩ := exists_disjointCheckSupports_rate_bound hsparse hn
  have hγ1 : 1 < γ := by linarith
  have hinj : Function.Injective (subsetState H hfull) := fun _ _ heq ↦
    by_contra fun hne ↦ subsetState_add_ne_of_ne H hfull hne (Submodule.zero_mem _)
      (Submodule.zero_mem _) (by simpa using heq)
  refine ⟨C, subsetState H hfull, hCdisj, hCrate, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun S hSC z hz ↦ ⟨syndromeEnergy_subsetState_add H hfull S hz,
      isBottomOfLinearEnergyWell_of_mem_checkedBy_remaining hexp hγ hCdisj
        (subsetState_add_mem_checkedBy_remaining H hfull hSC hz)⟩
  · exact fun S₁ hS₁ S₂ hS₂ hne z₁ hz₁ z₂ hz₂ ↦
      hammingDist_subsetState_gt hfull hexp hγ1 hCdisj hS₁ hS₂ hne hz₁ hz₂
  · exact fun S hS hSne z₁ hz₁ z₂ hz₂ ↦
      hammingDist_subsetState_ground_gt hfull hexp hγ1 hCdisj hS hSne hz₁ hz₂
  · rw [Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset C), Finset.card_powerset]
  · intro hCpos; rw [Finset.card_image_of_injective _ hinj]; exact card_powerset_ge_half C hCpos
  · intro ε hε0 hεr hk
    have hcard_img : #((C.powersetCard ⌊ε * (n : ℝ)⌋₊).image (subsetState H hfull)) =
        (#C).choose ⌊ε * (n : ℝ)⌋₊ := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard]
    obtain ⟨hc_gt, hpow_le⟩ := exp_lower_bound_choose_of_rate hn hε0 hεr hCrate hk
    exact ⟨hcard_img, hc_gt, by rwa [hcard_img]⟩

end MainTheorems

end Papers.arxiv_2507_13342
