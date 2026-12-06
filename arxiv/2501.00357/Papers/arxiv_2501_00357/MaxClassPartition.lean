module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuzhen Lv, Philip B. Zhang, "Joint
   equidistributions of mesh patterns 123 and 321 with symmetric and minus-antipodal shadings",
   arXiv:2501.00357 (v3), https://arxiv.org/abs/2501.00357. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Distribution
public import Papers.arxiv_2501_00357.Insertion
import Mathlib.Data.Finset.Max

/-!
# Three-Way Maximum-Position Partition on `S_n`

Formalization of the bivariate and univariate three-way partition of `S_n` by whether the
maximum element `n` sits at slot `0`, slot `n - 1`, or an interior slot `0 < i < n - 1`, together
with `insertMax` fiber-reduction lemmas used in Shuzhen Lv and Philip B. Zhang
(`arXiv:2501.00357v3`, `mesh_pattern_123_321-v3.tex`).

## Main declarations

- `Papers.arxiv_2501_00357.maxClassCount1`, `Papers.arxiv_2501_00357.maxClassCount2`,
  `Papers.arxiv_2501_00357.maxClassCount3`,
  `Papers.arxiv_2501_00357.jointMeshCount_eq_maxClassCount_sum`.
- `Papers.arxiv_2501_00357.univarMaxClassCount1`,
  `Papers.arxiv_2501_00357.univarMaxClassCount2`,
  `Papers.arxiv_2501_00357.univarMaxClassCount3`,
  `Papers.arxiv_2501_00357.meshCountDist_eq_univarMaxClassCount_sum`,
  `Papers.arxiv_2501_00357.sum_maxClassCount_eq_univarMaxClassCount`.
- `Papers.arxiv_2501_00357.maxClassCount1_succ_eq_card_insertMax`,
  `Papers.arxiv_2501_00357.maxClassCount2_succ_eq_card_insertMax`,
  `Papers.arxiv_2501_00357.maxClassCount3_succ_eq_mul_of_insertMax_const`,
  `Papers.arxiv_2501_00357.univarMaxClassCount1_succ_eq_card_insertMax`,
  `Papers.arxiv_2501_00357.univarMaxClassCount2_succ_eq_card_insertMax`,
  `Papers.arxiv_2501_00357.univarMaxClassCount3_succ_eq_mul_of_insertMax_const`.

## Source correspondence

Corresponds to `mesh_pattern_123_321-v3.tex` (`arXiv:2501.00357v3`, lines 1340–1349 and
1476–1510): Equation (13) and the three-class marginal notation in Corollary 8.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00357

open Combinatorics

/-- Number of permutations in `S_n` having the maximum value `n - 1` in slot `0`, `k` occurrences
of `p`, and `ℓ` occurrences of `q`. -/
def maxClassCount1 (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ i : Fin n, i.val = 0 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card

/-- Number of permutations in `S_n` having the maximum value `n - 1` in slot `n - 1`, `k`
occurrences of `p`, and `ℓ` occurrences of `q`. -/
def maxClassCount2 (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ i : Fin n, i.val = n - 1 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card

/-- Number of permutations in `S_n` having the maximum value `n - 1` in an interior slot
`0 < i < n - 1`, `k` occurrences of `p`, and `ℓ` occurrences of `q`. -/
def maxClassCount3 (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ i : Fin n, 0 < i.val ∧ i.val < n - 1 ∧ (ω i).val = n - 1) ∧
      ω.meshCount p = k ∧ ω.meshCount q = ℓ).card

theorem maxClassCount1_def (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount1 n p q k ℓ = (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ i : Fin n, i.val = 0 ∧ (ω i).val = n - 1) ∧
        ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := by rfl

theorem maxClassCount2_def (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount2 n p q k ℓ = (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ i : Fin n, i.val = n - 1 ∧ (ω i).val = n - 1) ∧
        ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := by rfl

theorem maxClassCount3_def (n : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount3 n p q k ℓ = (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ i : Fin n, 0 < i.val ∧ i.val < n - 1 ∧ (ω i).val = n - 1) ∧
        ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := by rfl

@[simp, grind =] theorem maxClassCount1_zero (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount1 0 p q k ℓ = 0 := by simp [maxClassCount1_def]
@[simp, grind =] theorem maxClassCount2_zero (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount2 0 p q k ℓ = 0 := by simp [maxClassCount2_def]
@[simp, grind =] theorem maxClassCount3_zero (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount3 0 p q k ℓ = 0 := by simp [maxClassCount3_def]
@[simp, grind =] theorem maxClassCount3_one (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount3 1 p q k ℓ = 0 := by simp [maxClassCount3_def]
@[simp, grind =] theorem maxClassCount3_two (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount3 2 p q k ℓ = 0 := by
  rw [maxClassCount3_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ω _ ⟨⟨i, hi1, hi2, _⟩, _⟩; omega

/-- Having the maximum at index `0` is equivalent to `maxPos ω = 0`. -/
theorem exists_zero_val_max_iff {m : ℕ} (ω : Equiv.Perm (Fin (m + 1))) :
    (∃ i : Fin (m + 1), i.val = 0 ∧ (ω i).val = m) ↔ maxPos ω = 0 := by
  rw [maxPos_eq_iff, Fin.ext_iff, Fin.val_last]
  exact ⟨fun ⟨i, hi, hω⟩ ↦ by rwa [show i = 0 from Fin.ext hi] at hω, fun h ↦ ⟨0, rfl, h⟩⟩

/-- Having the maximum at the last index `m` is equivalent to `maxPos ω = Fin.last m`. -/
theorem exists_last_val_max_iff {m : ℕ} (ω : Equiv.Perm (Fin (m + 1))) :
    (∃ i : Fin (m + 1), i.val = m ∧ (ω i).val = m) ↔ maxPos ω = Fin.last m := by
  rw [maxPos_eq_iff, Fin.ext_iff, Fin.val_last]
  exact ⟨fun ⟨i, hi, hω⟩ ↦ by rwa [show i = Fin.last m from Fin.ext hi] at hω,
    fun h ↦ ⟨Fin.last m, rfl, h⟩⟩

/-- Having the maximum at an interior index `0 < i < m` is equivalent to
`0 < (maxPos ω).val < m`. -/
theorem exists_interior_val_max_iff {m : ℕ} (ω : Equiv.Perm (Fin (m + 1))) :
    (∃ i : Fin (m + 1), 0 < i.val ∧ i.val < m ∧ (ω i).val = m) ↔
      0 < (maxPos ω).val ∧ (maxPos ω).val < m := by
  refine ⟨fun ⟨i, h1, h2, hω⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨maxPos ω, h1, h2, by simp⟩⟩
  exact (maxPos_eq_iff.mpr (Fin.ext hω)) ▸ ⟨h1, h2⟩

/-- Characterization of `maxClassCount1 (m + 1)` via `maxPos ω = 0`. -/
theorem maxClassCount1_succ (m : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount1 (m + 1) p q k ℓ = (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
      maxPos ω = 0 ∧ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := by
  rw [maxClassCount1_def]; simp_rw [Nat.add_sub_cancel, exists_zero_val_max_iff]

/-- Characterization of `maxClassCount2 (m + 1)` via `maxPos ω = Fin.last m`. -/
theorem maxClassCount2_succ (m : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount2 (m + 1) p q k ℓ = (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
      maxPos ω = Fin.last m ∧ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := by
  rw [maxClassCount2_def]; simp_rw [Nat.add_sub_cancel, exists_last_val_max_iff]

/-- Characterization of `maxClassCount3 (m + 1)` via `0 < (maxPos ω).val < m`. -/
theorem maxClassCount3_succ (m : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount3 (m + 1) p q k ℓ = (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
      (0 < (maxPos ω).val ∧ (maxPos ω).val < m) ∧ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card := by
  rw [maxClassCount3_def]; simp_rw [Nat.add_sub_cancel, exists_interior_val_max_iff]

/-- Fiber reduction of `maxClassCount1 (m + 1)` along `insertMax 0`. -/
theorem maxClassCount1_succ_eq_card_insertMax (m : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount1 (m + 1) p q k ℓ = (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦
      (insertMax 0 π').meshCount p = k ∧ (insertMax 0 π').meshCount q = ℓ).card := by
  rw [maxClassCount1_succ]
  exact card_filter_maxPos_eq 0 (fun ω ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ)

/-- Fiber reduction of `maxClassCount2 (m + 1)` along `insertMax (Fin.last m)`. -/
theorem maxClassCount2_succ_eq_card_insertMax (m : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount2 (m + 1) p q k ℓ = (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦
      (insertMax (Fin.last m) π').meshCount p = k ∧
        (insertMax (Fin.last m) π').meshCount q = ℓ).card := by
  rw [maxClassCount2_succ]
  exact card_filter_maxPos_eq (Fin.last m) (fun ω ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ)

/-- Sum-over-interior-slots fiber decomposition of a predicate `P` on `S_{m+1}` with
`0 < (maxPos ω).val < m`. -/
theorem card_filter_maxPos_interior {m : ℕ} (P : Equiv.Perm (Fin (m + 1)) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
      (0 < (maxPos ω).val ∧ (maxPos ω).val < m) ∧ P ω).card =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) ↦ 0 < s.val ∧ s.val < m),
        (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦ P (insertMax s π')).card := by
  let S := Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
    (0 < (maxPos ω).val ∧ (maxPos ω).val < m) ∧ P ω
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ.filter fun s : Fin (m + 1) ↦
      0 < s.val ∧ s.val < m) fun ω hω ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.1⟩]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := (Finset.mem_filter.mp hs).2
  have heq : (S.filter fun ω ↦ maxPos ω = s) =
      Finset.univ.filter (fun ω : Equiv.Perm (Fin (m + 1)) ↦ maxPos ω = s ∧ P ω) := by
    ext ω; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hP⟩, hmax⟩ ↦ ⟨hmax, hP⟩, fun ⟨hmax, hP⟩ ↦ ⟨⟨hmax ▸ hs', hP⟩, hmax⟩⟩
  rw [heq, card_filter_maxPos_eq]

private lemma card_interior_slots (m : ℕ) :
    (Finset.univ.filter fun s : Fin (m + 1) ↦ 0 < s.val ∧ s.val < m).card = m - 1 := by
  rw [← (by simp : (Finset.Ioo 0 m).card = m - 1)]
  refine Finset.card_bij (fun s _ ↦ s.val)
    (fun s hs ↦ Finset.mem_Ioo.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ?_
  rcases Finset.mem_Ioo.mp hx with ⟨hx1, hx2⟩
  exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩, rfl⟩

/-- Fiber reduction of `maxClassCount3 (m + 1)` over interior slots `0 < s.val < m`. -/
theorem maxClassCount3_succ_eq_sum_insertMax (m : ℕ) (p q : MeshPattern) (k ℓ : ℕ) :
    maxClassCount3 (m + 1) p q k ℓ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) ↦ 0 < s.val ∧ s.val < m),
        (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦
          (insertMax s π').meshCount p = k ∧ (insertMax s π').meshCount q = ℓ).card := by
  rw [maxClassCount3_succ]
  exact card_filter_maxPos_interior (fun ω ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ)

/-- When every interior insertion slot `0 < s < m + 1` has constant `(p, q)`-fiber cardinality `c`,
`maxClassCount3 (m + 2) p q k ℓ = m * c`. -/
theorem maxClassCount3_succ_eq_mul_of_insertMax_const {m : ℕ} (p q : MeshPattern) (k ℓ c : ℕ)
    (hc : ∀ s : Fin (m + 2), 0 < s.val → s.val < m + 1 →
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
        (insertMax s π').meshCount p = k ∧ (insertMax s π').meshCount q = ℓ).card = c) :
    maxClassCount3 (m + 2) p q k ℓ = m * c := by
  rw [maxClassCount3_succ_eq_sum_insertMax]
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin (m + 2) ↦ 0 < s.val ∧ s.val < m + 1),
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
        (insertMax s π').meshCount p = k ∧ (insertMax s π').meshCount q = ℓ).card = c :=
    fun s hs ↦ hc s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_interior_slots, smul_eq_mul,
    Nat.add_sub_cancel]

/-- Three-way partition of `Finset.univ.filter P` on `S_{m+1}` (`1 ≤ m`) according to whether
`maxPos ω = 0`, `maxPos ω = Fin.last m`, or `0 < (maxPos ω).val < m`. -/
theorem card_filter_partition_maxPos {m : ℕ} (hm : 1 ≤ m)
    (P : Equiv.Perm (Fin (m + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦ maxPos ω = 0 ∧ P ω).card +
      (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦ maxPos ω = Fin.last m ∧ P ω).card +
      (Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
        (0 < (maxPos ω).val ∧ (maxPos ω).val < m) ∧ P ω).card := by
  let A := Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦ maxPos ω = 0 ∧ P ω
  let B := Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦ maxPos ω = Fin.last m ∧ P ω
  let C := Finset.univ.filter fun ω : Equiv.Perm (Fin (m + 1)) ↦
    (0 < (maxPos ω).val ∧ (maxPos ω).val < m) ∧ P ω
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr fun ω hA hB ↦ by
    have h1 := congrArg Fin.val (Finset.mem_filter.mp hA).2.1
    have h2 := congrArg Fin.val (Finset.mem_filter.mp hB).2.1
    simp only [Fin.val_zero, Fin.val_last] at h1 h2; omega
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun ω hAB hC ↦ by
    rcases (Finset.mem_filter.mp hC).2.1 with ⟨hc1, hc2⟩
    rcases Finset.mem_union.mp hAB with hA | hB
    · have h1 := congrArg Fin.val (Finset.mem_filter.mp hA).2.1
      simp only [Fin.val_zero] at h1; omega
    · have h2 := congrArg Fin.val (Finset.mem_filter.mp hB).2.1
      simp only [Fin.val_last] at h2; omega
  have hunion : A ∪ B ∪ C = Finset.univ.filter P := by
    ext ω; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro ((⟨_, hP⟩ | ⟨_, hP⟩) | ⟨_, hP⟩) <;> exact hP, fun hP ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (maxPos ω).val with h0 | hpos
    · exact Or.inl (Or.inl ⟨Fin.ext h0, hP⟩)
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ (maxPos ω).isLt) with hlast | hint
      · exact Or.inl (Or.inr ⟨Fin.ext hlast, hP⟩)
      · exact Or.inr ⟨⟨hpos, hint⟩, hP⟩
  rw [← hunion, Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB]

/-- Three-way maximum-position partition `T_{n,k,ℓ} = T^{(1)}_{n,k,ℓ} + T^{(2)}_{n,k,ℓ} +
T^{(3)}_{n,k,ℓ}` for `2 ≤ n` and arbitrary mesh patterns `p` and `q`. -/
theorem jointMeshCount_eq_maxClassCount_sum {n : ℕ} (hn : 2 ≤ n) (p q : MeshPattern) (k ℓ : ℕ) :
    MeshPattern.jointMeshCount n p q k ℓ =
      maxClassCount1 n p q k ℓ + maxClassCount2 n p q k ℓ + maxClassCount3 n p q k ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [MeshPattern.jointMeshCount_def, maxClassCount1_succ, maxClassCount2_succ, maxClassCount3_succ]
  exact card_filter_partition_maxPos (by omega) (fun ω ↦ ω.meshCount p = k ∧ ω.meshCount q = ℓ)

/-- Univariate analogue of `maxClassCount1`: permutations in `S_n` with the maximum in slot `0` and
`k` occurrences of `p`. -/
def univarMaxClassCount1 (n : ℕ) (p : MeshPattern) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ i : Fin n, i.val = 0 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k).card

/-- Univariate analogue of `maxClassCount2`: permutations in `S_n` with the maximum in slot `n - 1`
and `k` occurrences of `p`. -/
def univarMaxClassCount2 (n : ℕ) (p : MeshPattern) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ i : Fin n, i.val = n - 1 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k).card

/-- Univariate analogue of `maxClassCount3`: permutations in `S_n` with the maximum in an interior
slot `0 < i < n - 1` and `k` occurrences of `p`. -/
def univarMaxClassCount3 (n : ℕ) (p : MeshPattern) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
    (∃ i : Fin n, 0 < i.val ∧ i.val < n - 1 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k).card

theorem univarMaxClassCount1_def (n : ℕ) (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount1 n p k = (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ i : Fin n, i.val = 0 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k).card := by rfl

theorem univarMaxClassCount2_def (n : ℕ) (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount2 n p k = (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ i : Fin n, i.val = n - 1 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k).card := by rfl

theorem univarMaxClassCount3_def (n : ℕ) (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount3 n p k = (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
      (∃ i : Fin n, 0 < i.val ∧ i.val < n - 1 ∧ (ω i).val = n - 1) ∧ ω.meshCount p = k).card :=
  by rfl

@[simp, grind =] theorem univarMaxClassCount1_zero (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount1 0 p k = 0 := by simp [univarMaxClassCount1_def]
@[simp, grind =] theorem univarMaxClassCount2_zero (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount2 0 p k = 0 := by simp [univarMaxClassCount2_def]
@[simp, grind =] theorem univarMaxClassCount3_zero (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount3 0 p k = 0 := by simp [univarMaxClassCount3_def]
@[simp, grind =] theorem univarMaxClassCount3_one (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount3 1 p k = 0 := by simp [univarMaxClassCount3_def]
@[simp, grind =] theorem univarMaxClassCount3_two (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount3 2 p k = 0 := by
  rw [univarMaxClassCount3_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ω _ ⟨⟨i, hi1, hi2, _⟩, _⟩; omega

/-- Fiber reduction of `univarMaxClassCount3 (m + 1)` over interior slots `0 < s.val < m`. -/
theorem univarMaxClassCount3_succ_eq_sum_insertMax (m : ℕ) (p : MeshPattern) (k : ℕ) :
    univarMaxClassCount3 (m + 1) p k =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (m + 1) ↦ 0 < s.val ∧ s.val < m),
        (Finset.univ.filter fun π' : Equiv.Perm (Fin m) ↦
          (insertMax s π').meshCount p = k).card := by
  rw [univarMaxClassCount3_def]; simp_rw [Nat.add_sub_cancel, exists_interior_val_max_iff]
  exact card_filter_maxPos_interior (fun ω ↦ ω.meshCount p = k)

/-- When every interior insertion slot `0 < s < m + 1` has constant `p`-fiber cardinality `c`,
`univarMaxClassCount3 (m + 2) p k = m * c`. -/
theorem univarMaxClassCount3_succ_eq_mul_of_insertMax_const {m : ℕ} (p : MeshPattern) (k c : ℕ)
    (hc : ∀ s : Fin (m + 2), 0 < s.val → s.val < m + 1 →
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
        (insertMax s π').meshCount p = k).card = c) :
    univarMaxClassCount3 (m + 2) p k = m * c := by
  rw [univarMaxClassCount3_succ_eq_sum_insertMax]
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin (m + 2) ↦ 0 < s.val ∧ s.val < m + 1),
      (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
        (insertMax s π').meshCount p = k).card = c :=
    fun s hs ↦ hc s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_interior_slots, smul_eq_mul,
    Nat.add_sub_cancel]

/-- Univariate maximum-position partition `T_{n,k} = T^{(1)}_{n,k} + T^{(2)}_{n,k} + T^{(3)}_{n,k}`
for `2 ≤ n`. -/
theorem meshCountDist_eq_univarMaxClassCount_sum {n : ℕ} (hn : 2 ≤ n) (p : MeshPattern) (k : ℕ) :
    MeshPattern.meshCountDist n p k =
      univarMaxClassCount1 n p k + univarMaxClassCount2 n p k + univarMaxClassCount3 n p k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [MeshPattern.meshCountDist_def, univarMaxClassCount1_def, univarMaxClassCount2_def,
      univarMaxClassCount3_def]
  simp_rw [Nat.add_sub_cancel, exists_zero_val_max_iff, exists_last_val_max_iff,
    exists_interior_val_max_iff]
  exact card_filter_partition_maxPos (by omega) (fun ω ↦ ω.meshCount p = k)

private lemma sum_filter_joint_eq_univar {n : ℕ} (hn : 2 ≤ n) (p : MeshPattern) {q : MeshPattern}
    (hq : ∀ ω : Equiv.Perm (Fin n), ω.meshCount q ≤ n - 2)
    (C : Equiv.Perm (Fin n) → Prop) [DecidablePred C] (k : ℕ) :
    (∑ ℓ ∈ Finset.range (n - 1),
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦
        C ω ∧ ω.meshCount p = k ∧ ω.meshCount q = ℓ).card) =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ C ω ∧ ω.meshCount p = k).card := by
  let S := Finset.univ.filter fun ω : Equiv.Perm (Fin n) ↦ C ω ∧ ω.meshCount p = k
  have hS : S.card = ∑ ℓ ∈ Finset.range (n - 1), (S.filter fun ω ↦ ω.meshCount q = ℓ).card :=
    Finset.card_eq_sum_card_fiberwise fun ω _ ↦ Finset.mem_range.mpr (by have := hq ω; omega)
  change _ = S.card; rw [hS]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1; ext ω; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- Summing `maxClassCount1`, `maxClassCount2`, and `maxClassCount3` over `0 ≤ ℓ ≤ n - 2` yields
`univarMaxClassCount1`, `univarMaxClassCount2`, and `univarMaxClassCount3` (`2 ≤ n`). -/
theorem sum_maxClassCount_eq_univarMaxClassCount {n : ℕ} (hn : 2 ≤ n) (p : MeshPattern)
    {q : MeshPattern} (hq : ∀ ω : Equiv.Perm (Fin n), ω.meshCount q ≤ n - 2) (k : ℕ) :
    (∑ ℓ ∈ Finset.range (n - 1), maxClassCount1 n p q k ℓ = univarMaxClassCount1 n p k) ∧
      (∑ ℓ ∈ Finset.range (n - 1), maxClassCount2 n p q k ℓ = univarMaxClassCount2 n p k) ∧
      (∑ ℓ ∈ Finset.range (n - 1), maxClassCount3 n p q k ℓ = univarMaxClassCount3 n p k) :=
  ⟨sum_filter_joint_eq_univar hn p hq _ k, sum_filter_joint_eq_univar hn p hq _ k,
   sum_filter_joint_eq_univar hn p hq _ k⟩

end Papers.arxiv_2501_00357
