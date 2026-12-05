module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin R. Saoub, Michael Weselcouch, Trey
   Wilhoit, Jackson Wills, "The Flood Polynomial of a Graph", arXiv:2504.04233,
   https://arxiv.org/abs/2504.04233. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Integer Compositions, Descent Sets, and Underlying Partitions

Section 2.1 preliminaries on integer compositions $\alpha \vDash n$, their descent sets
$D(\alpha) \subseteq \{1, \dots, n - 1\}$, the inverse map $\mathrm{co}(S)$, interior-block
bounds, and equivalence with integer partitions $\lambda \vdash n$.

## Main declarations

- `Papers.«arxiv-2504.04233».compDescentFinset`, `compDescentFinset_subset_Icc`,
  `mem_compDescentFinset_iff`, `card_compDescentFinset`: descent set $D(\alpha)$ of a composition.
- `Papers.«arxiv-2504.04233».compOfSubsetIcc`, `compDescentEquiv`, `length_compOfSubsetIcc`:
  bijection $\alpha \leftrightarrow S \subseteq \{1, \dots, n - 1\}$ for `1 ≤ n`.
- `Papers.«arxiv-2504.04233».exists_internal_blocksFun_le_iff_compDescentFinset`,
  `exists_internal_blocksFun_compOfSubsetIcc_le_iff`: interior-part criteria.
- `Papers.«arxiv-2504.04233».CompHasPartition`, `blocks_perm_of_compHasPartition`,
  `exists_compHasPartition_iff_perm`: underlying partition relation $\alpha \sim \lambda$.

## Source correspondence

Formalizes Section 2.1 (`\label{comps and partitions}`) of `arXiv:2504.04233`
(`main.tex`).
-/

@[expose] public section

namespace Papers.arxiv_2504_04233

/-- The descent finset
$D(\alpha) = \{\alpha_1, \dots, \alpha_1 + \dots + \alpha_{\ell(\alpha) - 1}\} \subseteq [n - 1]$
of a composition `α : Composition n`. -/
def compDescentFinset {n : ℕ} (α : Composition n) : Finset ℕ :=
  ((α.boundaries.erase 0).erase (Fin.last n)).image Fin.val

lemma compDescentFinset_def {n : ℕ} (α : Composition n) :
    compDescentFinset α = ((α.boundaries.erase 0).erase (Fin.last n)).image Fin.val := rfl

/-- Every element of `compDescentFinset α` belongs to `Finset.Icc 1 (n - 1)`. -/
theorem compDescentFinset_subset_Icc {n : ℕ} (α : Composition n) :
    compDescentFinset α ⊆ Finset.Icc 1 (n - 1) := by
  rintro x hx; rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
  have hb_last : (b : ℕ) ≠ n := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
  have hb_zero : (b : ℕ) ≠ 0 :=
    fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
  have hlt : (b : ℕ) < n + 1 := b.isLt; rw [Finset.mem_Icc]; omega

/-- Membership in `compDescentFinset α` characterizes internal prefix sums `α.sizeUpTo k`. -/
theorem mem_compDescentFinset_iff {n : ℕ} {α : Composition n} {x : ℕ} :
    x ∈ compDescentFinset α ↔ ∃ k : ℕ, 1 ≤ k ∧ k < α.length ∧ α.sizeUpTo k = x := by
  rw [compDescentFinset_def, Finset.mem_image]; constructor
  · rintro ⟨b, hb, rfl⟩
    have hb_last : b ≠ Fin.last n := (Finset.mem_erase.mp hb).1
    have hb_mem := Finset.mem_erase.mp (Finset.mem_erase.mp hb).2
    rcases Finset.mem_map.mp hb_mem.2 with ⟨⟨k, hk⟩, _, rfl⟩
    have hk0 : k ≠ 0 := fun h ↦ hb_mem.1 (by subst h; exact α.boundary_zero)
    have hklen : k ≠ α.length := fun h ↦ hb_last (by
      have hi : (⟨k, hk⟩ : Fin (α.length + 1)) = Fin.last α.length := Fin.ext h
      rw [hi]; exact α.boundary_last)
    exact ⟨k, by omega, by omega, rfl⟩
  · rintro ⟨k, hk1, hklen, rfl⟩
    let i : Fin (α.length + 1) := ⟨k, by omega⟩
    have h0 : 0 < α.sizeUpTo k := lt_of_lt_of_le
      (by simpa using α.sizeUpTo_strict_mono (by omega : 0 < α.length)) (α.monotone_sizeUpTo hk1)
    have hlt_n : α.sizeUpTo k < n := (α.sizeUpTo_strict_mono hklen).trans_le
      ((α.monotone_sizeUpTo hklen).trans_eq α.sizeUpTo_length)
    refine ⟨α.boundary i, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr
      ⟨fun h ↦ ?_, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩⟩, rfl⟩
    · have hv : α.sizeUpTo k = n := congrArg Fin.val h; omega
    · have hv : α.sizeUpTo k = 0 := congrArg Fin.val h; omega

/-- For `1 ≤ n`, the cardinality of `compDescentFinset α` plus `1` equals `α.length`. -/
theorem card_compDescentFinset {n : ℕ} (hn : 1 ≤ n) (α : Composition n) :
    (compDescentFinset α).card + 1 = α.length := by
  rw [compDescentFinset_def, Finset.card_image_of_injective _ Fin.val_injective]
  have hne : Fin.last n ≠ (0 : Fin (n + 1)) := fun h ↦ by
    have hv : n = 0 := congrArg Fin.val h; omega
  have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne, α.last_mem_boundaries⟩)
  have h0 := Finset.card_erase_add_one α.zero_mem_boundaries
  have hbd := α.card_boundaries_eq_succ_length; omega

/-- The composition $\mathrm{co}(S)$ of `n` (`1 ≤ n`) associated with `S ⊆ Finset.Icc 1 (n - 1)`. -/
def compOfSubsetIcc {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1)) :
    Composition n :=
  CompositionAsSet.toComposition
    { boundaries :=
        ((S.attach.map ⟨fun x ↦ (⟨x.1, by have := Finset.mem_Icc.mp (hS x.2); omega⟩ : Fin (n + 1)),
            fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩).cons (Fin.last n) (by
          intro hm; rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, heq⟩
          have := Finset.mem_Icc.mp (hS hx); have hv : x = n := congrArg Fin.val heq; omega)).cons 0
          (by
            intro hm; rcases Finset.mem_cons.mp hm with h0 | hm
            · have hv : 0 = n := congrArg Fin.val h0; omega
            · rcases Finset.mem_map.mp hm with ⟨⟨x, hx⟩, _, heq⟩
              have := Finset.mem_Icc.mp (hS hx); have hv : x = 0 := congrArg Fin.val heq; omega)
      zero_mem := Finset.mem_cons_self _ _
      getLast_mem := Finset.mem_cons.mpr (Or.inr (Finset.mem_cons_self _ _)) }

@[simp] lemma mem_boundaries_compOfSubsetIcc {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 (n - 1)) (b : Fin (n + 1)) :
    b ∈ (compOfSubsetIcc hn S hS).boundaries ↔ b = 0 ∨ b = Fin.last n ∨ (b : ℕ) ∈ S := by
  rw [compOfSubsetIcc, CompositionAsSet.toComposition_boundaries, Finset.mem_cons,
    Finset.mem_cons, Finset.mem_map]
  refine or_congr_right (or_congr_right ⟨?_,
    fun hb ↦ ⟨⟨b, hb⟩, Finset.mem_attach _ _, Fin.ext rfl⟩⟩)
  rintro ⟨⟨x, hx⟩, _, heq⟩; have hv : x = b := congrArg Fin.val heq; exact hv ▸ hx

@[simp] theorem compDescentFinset_compOfSubsetIcc {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 (n - 1)) : compDescentFinset (compOfSubsetIcc hn S hS) = S := by
  ext x; rw [compDescentFinset_def, Finset.mem_image]; constructor
  · rintro ⟨b, hb, rfl⟩
    have hb_last : b ≠ Fin.last n := (Finset.mem_erase.mp hb).1
    have hb_mem := Finset.mem_erase.mp (Finset.mem_erase.mp hb).2
    rcases (mem_boundaries_compOfSubsetIcc hn S hS b).mp hb_mem.2 with rfl | rfl | hs
    · exact absurd rfl hb_mem.1
    · exact absurd rfl hb_last
    · exact hs
  · intro hx; have := Finset.mem_Icc.mp (hS hx)
    refine ⟨⟨x, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_erase.mpr ⟨fun h ↦ ?_,
      (mem_boundaries_compOfSubsetIcc hn S hS _).mpr (Or.inr (Or.inr hx))⟩⟩, rfl⟩
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; omega

@[simp] theorem compOfSubsetIcc_compDescentFinset {n : ℕ} (hn : 1 ≤ n) (α : Composition n) :
    compOfSubsetIcc hn (compDescentFinset α) (compDescentFinset_subset_Icc α) = α := by
  apply Composition.boundaries_injective n; ext b; rw [mem_boundaries_compOfSubsetIcc]
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro (rfl | rfl | hb)
    · exact α.zero_mem_boundaries
    · exact α.last_mem_boundaries
    · rcases Finset.mem_image.mp hb with ⟨c, hc, hbc⟩
      exact Fin.ext hbc ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  · by_cases hb0 : b = 0
    · exact Or.inl hb0
    · by_cases hbl : b = Fin.last n
      · exact Or.inr (Or.inl hbl)
      · exact Or.inr (Or.inr (Finset.mem_image.mpr
          ⟨b, Finset.mem_erase.mpr ⟨hbl, Finset.mem_erase.mpr ⟨hb0, hb⟩⟩, rfl⟩))

/-- For `1 ≤ n`, the composition `compOfSubsetIcc hn S hS` has `S.card + 1` blocks. -/
@[simp] theorem length_compOfSubsetIcc {n : ℕ} (hn : 1 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 (n - 1)) : (compOfSubsetIcc hn S hS).length = S.card + 1 := by
  have h := card_compDescentFinset hn (compOfSubsetIcc hn S hS)
  rwa [compDescentFinset_compOfSubsetIcc, eq_comm] at h

/-- Bijection between `Composition n` (`1 ≤ n`) and `{S // S ⊆ Finset.Icc 1 (n - 1)}`. -/
def compDescentEquiv {n : ℕ} (hn : 1 ≤ n) :
    Composition n ≃ {S : Finset ℕ // S ⊆ Finset.Icc 1 (n - 1)} where
  toFun α := ⟨compDescentFinset α, compDescentFinset_subset_Icc α⟩
  invFun S := compOfSubsetIcc hn S.1 S.2
  left_inv α := compOfSubsetIcc_compDescentFinset hn α
  right_inv S := Subtype.ext (compDescentFinset_compOfSubsetIcc hn S.1 S.2)

@[simp] lemma compDescentEquiv_apply {n : ℕ} (hn : 1 ≤ n) (α : Composition n) :
    (compDescentEquiv hn α : Finset ℕ) = compDescentFinset α := rfl

@[simp] lemma compDescentEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (S : {S : Finset ℕ // S ⊆ Finset.Icc 1 (n - 1)}) :
    (compDescentEquiv hn).symm S = compOfSubsetIcc hn S.1 S.2 := rfl

/-- `α` has an interior block `α.blocksFun k ≤ m` (`0 < k`, `k + 1 < α.length`) iff
`compDescentFinset α` contains `i < j` with `j - i ≤ m`. -/
theorem exists_internal_blocksFun_le_iff_compDescentFinset {n m : ℕ} (α : Composition n) :
    (∃ k : Fin α.length, 0 < (k : ℕ) ∧ (k : ℕ) + 1 < α.length ∧ α.blocksFun k ≤ m) ↔
      ∃ i ∈ compDescentFinset α, ∃ j ∈ compDescentFinset α, i < j ∧ j - i ≤ m := by
  constructor
  · rintro ⟨k, hk0, hk1, hle⟩
    refine ⟨α.sizeUpTo k, mem_compDescentFinset_iff.mpr ⟨k, hk0, k.isLt, rfl⟩,
      α.sizeUpTo ((k : ℕ) + 1), mem_compDescentFinset_iff.mpr ⟨(k : ℕ) + 1, by omega, hk1, rfl⟩,
      α.sizeUpTo_strict_mono k.isLt, ?_⟩
    rw [α.sizeUpTo_succ' k]; omega
  · rintro ⟨i, hi, j, hj, hij, hdiff⟩
    rcases mem_compDescentFinset_iff.mp hi with ⟨a, ha1, halen, rfl⟩
    rcases mem_compDescentFinset_iff.mp hj with ⟨b, _, _, rfl⟩
    have hab : a < b := lt_of_not_ge fun hba ↦ not_le_of_gt hij (α.monotone_sizeUpTo hba)
    let k : Fin α.length := ⟨a, halen⟩
    refine ⟨k, ha1, by change a + 1 < α.length; omega, ?_⟩
    have hmono : α.sizeUpTo ((k : ℕ) + 1) ≤ α.sizeUpTo b := α.monotone_sizeUpTo hab
    rw [α.sizeUpTo_succ' k] at hmono
    change α.sizeUpTo a + α.blocksFun k ≤ α.sizeUpTo b at hmono; omega

/-- For `S ⊆ Finset.Icc 1 n`, `compOfSubsetIcc (Nat.succ_pos n) S hS` has an interior block `≤ m`
iff `S` contains `i < j` with `j - i ≤ m`. -/
theorem exists_internal_blocksFun_compOfSubsetIcc_le_iff {n m : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 n) :
    (∃ k : Fin (compOfSubsetIcc (Nat.succ_pos n) S hS).length,
      0 < (k : ℕ) ∧ (k : ℕ) + 1 < (compOfSubsetIcc (Nat.succ_pos n) S hS).length ∧
        (compOfSubsetIcc (Nat.succ_pos n) S hS).blocksFun k ≤ m) ↔
      ∃ i ∈ S, ∃ j ∈ S, i < j ∧ j - i ≤ m := by
  rw [exists_internal_blocksFun_le_iff_compDescentFinset, compDescentFinset_compOfSubsetIcc]

/-- A composition `α : Composition n` has underlying partition `μ : Nat.Partition n` ($\alpha \sim
\lambda$) when `Nat.Partition.ofComposition n α = μ`. -/
def CompHasPartition {n : ℕ} (α : Composition n) (μ : Nat.Partition n) : Prop :=
  Nat.Partition.ofComposition n α = μ

lemma compHasPartition_def {n : ℕ} (α : Composition n) (μ : Nat.Partition n) :
    CompHasPartition α μ = (Nat.Partition.ofComposition n α = μ) := rfl

@[simp, grind =] lemma compHasPartition_iff {n : ℕ} {α : Composition n} {μ : Nat.Partition n} :
    CompHasPartition α μ ↔ Nat.Partition.ofComposition n α = μ := Iff.rfl

lemma compHasPartition_iff_blocks_coe {n : ℕ} {α : Composition n} {μ : Nat.Partition n} :
    CompHasPartition α μ ↔ (α.blocks : Multiset ℕ) = μ.parts := by
  rw [compHasPartition_iff, Nat.Partition.ext_iff, Nat.Partition.ofComposition_parts]

lemma compHasPartition_ofComposition {n : ℕ} (α : Composition n) :
    CompHasPartition α (Nat.Partition.ofComposition n α) := rfl

/-- Compositions sharing the same underlying partition have permutation-equivalent block lists. -/
theorem blocks_perm_of_compHasPartition {n : ℕ} {α β : Composition n} {μ : Nat.Partition n}
    (hα : CompHasPartition α μ) (hβ : CompHasPartition β μ) : α.blocks.Perm β.blocks := by
  rw [← Multiset.coe_eq_coe, compHasPartition_iff_blocks_coe.mp hα,
    compHasPartition_iff_blocks_coe.mp hβ]

/-- Given `CompHasPartition α μ`, `CompHasPartition β μ` holds iff `α.blocks.Perm β.blocks`. -/
theorem compHasPartition_iff_perm_of_compHasPartition {n : ℕ} {α β : Composition n}
    {μ : Nat.Partition n} (hα : CompHasPartition α μ) :
    CompHasPartition β μ ↔ α.blocks.Perm β.blocks := by
  rw [compHasPartition_iff_blocks_coe, ← compHasPartition_iff_blocks_coe.mp hα, eq_comm,
    Multiset.coe_eq_coe]

/-- Compositions sharing the same underlying partition have equal lengths. -/
theorem length_eq_of_compHasPartition {n : ℕ} {α β : Composition n} {μ : Nat.Partition n}
    (hα : CompHasPartition α μ) (hβ : CompHasPartition β μ) : α.length = β.length :=
  (blocks_perm_of_compHasPartition hα hβ).length_eq

/-- Two compositions of `n` have permutation-equivalent block lists iff they share a partition. -/
theorem exists_compHasPartition_iff_perm {n : ℕ} {α β : Composition n} :
    (∃ μ : Nat.Partition n, CompHasPartition α μ ∧ CompHasPartition β μ) ↔
      α.blocks.Perm β.blocks :=
  ⟨fun ⟨_, hα, hβ⟩ ↦ blocks_perm_of_compHasPartition hα hβ,
   fun h ↦ ⟨Nat.Partition.ofComposition n α, rfl,
     (compHasPartition_iff_perm_of_compHasPartition (compHasPartition_ofComposition α)).mpr h⟩⟩

/-- If `α.blocks.Perm β.blocks`, then `α` and `β` share a common integer partition. -/
theorem exists_compHasPartition_of_perm {n : ℕ} {α β : Composition n}
    (h : α.blocks.Perm β.blocks) :
    ∃ μ : Nat.Partition n, CompHasPartition α μ ∧ CompHasPartition β μ :=
  exists_compHasPartition_iff_perm.mpr h

end Papers.arxiv_2504_04233
