module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Roichman, "A note on polynomials for
   character degrees", arXiv:2509.13190 (v1), https://arxiv.org/abs/2509.13190. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Young.Partitions

/-!
# Partition and Young Diagram Constructions for Character Degree Polynomials

This module develops the partition and Young diagram constructions underlying Yuval Roichman's
algebraic proof of the Cohen--Zemel expansion for Rasala character degree polynomials and its
generalizations to symmetric group character values on conjugacy classes.

Given a fixed partition $\lambda = (\lambda_1, \dots, \lambda_t) \vdash k$ and an integer
$n \ge \lambda_1$, we construct the row-prepended Young diagram and partition
$(n, \lambda) = (n, \lambda_1, \dots, \lambda_t) \vdash n + k$, establish inclusion and row-length
identities for the first-column subdiagrams $(1^j) \subseteq \lambda$, and define the cycle-type
partition operations used in induced character evaluations: multiset sub-partitions
$(1^{a_1 - b_1}, \dots, n^{a_n - b_n}) \vdash n - m$, uniform cycle-type partitions
$r^{N / r} \vdash N$, and ones-padded cycle-type partitions $(\nu, 1^d) \vdash m + d$ and
$(\nu, 1^{N - m}) \vdash N$.

## Main declarations

* `Papers.«arxiv-2509.13190».prependRowDiagram`: prepends a top row of length `n` to a Young
  diagram `D` satisfying `D.rowLen 0 ≤ n`.
* `Papers.«arxiv-2509.13190».prependPart`: the partition $(n, \lambda) \vdash n + k$ obtained by
  prepending a top row of length $n \ge \lambda_1$ to $\lambda \vdash k$.
* `Papers.«arxiv-2509.13190».ofPartition_ones_le_ofPartition`: inclusion $(1^j) \subseteq \lambda$
  of Young diagrams whenever $j \le \ell(\lambda)$.
* `Papers.«arxiv-2509.13190».subPartition`: the difference partition
  $(1^{a_1 - b_1}, \dots, n^{a_n - b_n}) \vdash n - m$ when
  $\beta.\mathrm{parts} \le \alpha.\mathrm{parts}$.
* `Papers.«arxiv-2509.13190».uniformCyclePartition`: the uniform cycle-type partition
  $r^{N / r} \vdash N$ for $r > 0$ with $r \mid N$.
* `Papers.«arxiv-2509.13190».appendOnesPartition`: the ones-padded partition
  $(\nu, 1^d) \vdash m + d$.
* `Papers.«arxiv-2509.13190».paddedCyclePartition`: the ones-padded cycle-type partition
  $(\nu, 1^{N - m}) \vdash N$ for $m \le N$.

## Source correspondence

* Row-prepended partition $(n, \lambda) \vdash n + k$:
  `Note_on_Rasala_polynomials_250915.tex`, lines 158--177
  (`arXiv:2509.13190v1`).
* First-column subdiagrams $(1^j) \subseteq \lambda$:
  `Note_on_Rasala_polynomials_250915.tex`, lines 176, 195, 221
  (`arXiv:2509.13190v1`).
* Sub-partitions $(1^{a_1 - b_1}, \dots, n^{a_n - b_n}) \vdash n - m$:
  `Note_on_Rasala_polynomials_250915.tex`, lines 252--312
  (`arXiv:2509.13190v1`).
* Uniform cycle-type partitions $r^{N / r} \vdash N$:
  `Note_on_Rasala_polynomials_250915.tex`, lines 316--356
  (`arXiv:2509.13190v1`).
* Ones-padded cycle-type partitions $(\nu, 1^d)$ and $(\nu, 1^{n + k - m})$:
  `Note_on_Rasala_polynomials_250915.tex`, lines 401--459
  (`arXiv:2509.13190v1`).
-/

public section

namespace Papers.arxiv_2509_13190

/-! ### Row-prepended Young diagrams and partitions -/

private lemma shiftDown_inj : Function.Injective (fun c : ℕ × ℕ ↦ (c.1 + 1, c.2)) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  simpa [Prod.ext_iff] using h

private lemma prependRowDiagram_isLowerSet (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) :
    IsLowerSet
      ((({0} : Finset ℕ) ×ˢ Finset.range n ∪
          D.cells.map ⟨fun c ↦ (c.1 + 1, c.2), shiftDown_inj⟩ : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) := by
  rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ hmem
  simp only [Finset.coe_union, Finset.coe_product, Finset.coe_singleton, Set.mem_union,
    Set.mem_prod, Set.mem_singleton_iff, Finset.coe_range, Set.mem_Iio, Finset.coe_map,
    Set.mem_image, Finset.mem_coe, YoungDiagram.mem_cells] at hmem ⊢
  rcases hmem with ⟨rfl, hj₂⟩ | ⟨⟨a, b⟩, hab, hshift⟩
  · have hi₁ : i₁ = 0 := Nat.eq_zero_of_le_zero hi
    exact Or.inl ⟨hi₁, lt_of_le_of_lt hj hj₂⟩
  · change (a + 1, b) = (i₂, j₂) at hshift
    injection hshift with ha hb
    subst ha hb
    rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁
    · refine Or.inl ⟨rfl, lt_of_le_of_lt hj ?_⟩
      have hlt : b < D.rowLen a := YoungDiagram.mem_iff_lt_rowLen.mp hab
      exact lt_of_lt_of_le hlt ((D.rowLen_anti 0 a (Nat.zero_le a)).trans hn)
    · refine Or.inr ⟨(i₁ - 1, j₁), D.up_left_mem (by omega) hj hab, ?_⟩
      exact Prod.ext (by dsimp; omega) rfl

/-- Prepend a top row of length `n` to a Young diagram `D` whose first row has length at most `n`,
shifting all existing rows of `D` down by one index. -/
def prependRowDiagram (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) : YoungDiagram where
  cells := ({0} : Finset ℕ) ×ˢ Finset.range n ∪
    D.cells.map ⟨fun c ↦ (c.1 + 1, c.2), shiftDown_inj⟩
  isLowerSet := prependRowDiagram_isLowerSet n D hn

/-- Explicit cell-set formula for `prependRowDiagram`. -/
theorem prependRowDiagram_def (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) :
    (prependRowDiagram n D hn).cells =
      ({0} : Finset ℕ) ×ˢ Finset.range n ∪
        D.cells.map ⟨fun c ↦ (c.1 + 1, c.2), fun _ _ h ↦ by simpa [Prod.ext_iff] using h⟩ :=
  (rfl)

/-- Cell membership in `prependRowDiagram n D hn`: row `0` has `n` cells and row `i > 0`
shifts row `i - 1` of `D`. -/
@[simp, grind =]
theorem mem_prependRowDiagram {n : ℕ} {D : YoungDiagram} {hn : D.rowLen 0 ≤ n} {i j : ℕ} :
    (i, j) ∈ prependRowDiagram n D hn ↔ (i = 0 ∧ j < n) ∨ (0 < i ∧ (i - 1, j) ∈ D) := by
  rw [← YoungDiagram.mem_cells, prependRowDiagram_def]
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
    Finset.mem_map, YoungDiagram.mem_cells]
  constructor
  · rintro (⟨rfl, hj⟩ | ⟨⟨a, b⟩, hab, hpair⟩)
    · exact Or.inl ⟨rfl, hj⟩
    · change (a + 1, b) = (i, j) at hpair
      injection hpair with ha hb
      subst ha hb
      exact Or.inr ⟨Nat.succ_pos a, hab⟩
  · rintro (⟨rfl, hj⟩ | ⟨hi, hmem⟩)
    · exact Or.inl ⟨rfl, hj⟩
    · refine Or.inr ⟨(i - 1, j), hmem, ?_⟩
      change (i - 1 + 1, j) = (i, j)
      exact Prod.ext (by omega) rfl

private lemma eq_of_forall_lt_iff {a b : ℕ} (h : ∀ j, j < a ↔ j < b) : a = b := by
  apply le_antisymm
  · exact not_lt.mp fun hba ↦ lt_irrefl b ((h b).mp hba)
  · exact not_lt.mp fun hab ↦ lt_irrefl a ((h a).mpr hab)

/-- The initial row of `prependRowDiagram n D hn` has length `n`. -/
@[simp, grind =]
theorem rowLen_prependRowDiagram_zero (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) :
    (prependRowDiagram n D hn).rowLen 0 = n := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_prependRowDiagram]
  omega

/-- Row `i + 1` of `prependRowDiagram n D hn` has the same length as row `i` of `D`. -/
@[simp, grind =]
theorem rowLen_prependRowDiagram_succ (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) (i : ℕ) :
    (prependRowDiagram n D hn).rowLen (i + 1) = D.rowLen i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_prependRowDiagram, ← YoungDiagram.mem_iff_lt_rowLen]
  simp

/-- Prepending a top row of length `n` adds `n` cells to `D`. -/
@[simp, grind =]
theorem card_prependRowDiagram (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) :
    (prependRowDiagram n D hn).card = n + D.card := by
  change (prependRowDiagram n D hn).cells.card = n + D.cells.card
  rw [prependRowDiagram_def, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_product, Finset.mem_singleton] at hc₁
    simp only [Finset.mem_map] at hc₂
    rcases hc₂ with ⟨⟨a, b⟩, _, heq⟩
    change (a + 1, b) = c at heq
    subst heq
    exact absurd hc₁.1 (Nat.succ_ne_zero a)

/-- The first-column length of `prependRowDiagram n D hn` is at most `D.colLen 0 + 1`. -/
theorem colLen_zero_prependRowDiagram_le (n : ℕ) (D : YoungDiagram) (hn : D.rowLen 0 ≤ n) :
    (prependRowDiagram n D hn).colLen 0 ≤ D.colLen 0 + 1 := by
  by_contra! hlt
  have hmem : (D.colLen 0 + 1, 0) ∈ prependRowDiagram n D hn :=
    YoungDiagram.mem_iff_lt_colLen.mpr hlt
  rw [mem_prependRowDiagram] at hmem
  rcases hmem with ⟨h0, _⟩ | ⟨_, hD⟩
  · omega
  · have hcol : D.colLen 0 < D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hD
    exact lt_irrefl _ hcol

/-- When `n > 0`, prepending a top row of length `n` increases the first-column length by `1`. -/
theorem colLen_zero_prependRowDiagram_of_pos {n : ℕ} (hn_pos : 0 < n) (D : YoungDiagram)
    (hn : D.rowLen 0 ≤ n) :
    (prependRowDiagram n D hn).colLen 0 = D.colLen 0 + 1 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_prependRowDiagram]
  rcases i with _ | i
  · simp [hn_pos]
  · simp [YoungDiagram.mem_iff_lt_colLen]

private lemma rowLens_prependRowDiagram_of_pos {n : ℕ} (hn_pos : 0 < n) (D : YoungDiagram)
    (hn : D.rowLen 0 ≤ n) :
    (prependRowDiagram n D hn).rowLens = n :: D.rowLens := by
  apply List.ext_getElem
  · rw [YoungDiagram.length_rowLens, colLen_zero_prependRowDiagram_of_pos hn_pos D hn,
      List.length_cons, YoungDiagram.length_rowLens]
  · intro i hi₁ hi₂
    rcases i with _ | i
    · simp
    · simp [YoungDiagram.get_rowLens]

/-- Given $\lambda \vdash k$ and $n \ge \lambda_1$, the row-prepended partition
$(n, \lambda) \vdash n + k$. -/
def prependPart {k : ℕ} (n : ℕ) (lam : k.Partition)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) : (n + k).Partition :=
  (prependRowDiagram n (YoungDiagram.ofPartition lam) hn).toPartition (by simp)

/-- Defining formula for `prependPart` via `prependRowDiagram` and `YoungDiagram.toPartition`. -/
theorem prependPart_def {k : ℕ} (n : ℕ) (lam : k.Partition)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    prependPart n lam hn =
      (prependRowDiagram n (YoungDiagram.ofPartition lam) hn).toPartition (by simp) :=
  (rfl)

/-- The Young diagram of `prependPart n lam hn` is `prependRowDiagram n (ofPartition lam) hn`. -/
@[simp, grind =]
theorem ofPartition_prependPart {k : ℕ} (n : ℕ) (lam : k.Partition)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) :
    YoungDiagram.ofPartition (prependPart n lam hn) =
      prependRowDiagram n (YoungDiagram.ofPartition lam) hn := by
  simp [prependPart]

/-- When `n > 0`, the parts of `(n, λ)` are obtained by inserting `n` into `λ.parts`. -/
theorem parts_prependPart_of_pos {k n : ℕ} (lam : k.Partition)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) (hpos : 0 < n) :
    (prependPart n lam hn).parts = n ::ₘ lam.parts := by
  rw [prependPart_def, YoungDiagram.toPartition_parts,
    rowLens_prependRowDiagram_of_pos hpos _ hn, ← Multiset.cons_coe,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- When `k > 0`, any `n ≥ λ₁` is automatically positive, so the parts of `(n, λ)` equal
`n ::ₘ λ.parts`. -/
theorem parts_prependPart_of_card_pos {k n : ℕ} (lam : k.Partition)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ n) (hk : 0 < k) :
    (prependPart n lam hn).parts = n ::ₘ lam.parts := by
  apply parts_prependPart_of_pos lam hn
  by_contra! hn0
  have hn_zero : n = 0 := Nat.le_zero.mp hn0
  have hrow0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by omega
  have hcard : (YoungDiagram.ofPartition lam).card = 0 := by
    rw [YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition lam) le_rfl]
    apply Finset.sum_eq_zero
    intro i _
    have hle := (YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le i)
    omega
  rw [YoungDiagram.card_ofPartition] at hcard
  omega

/-- Prepending `0` to the empty partition of `0` yields the empty multiset of parts. -/
theorem parts_prependPart_zero (lam : (0 : ℕ).Partition)
    (hn : (YoungDiagram.ofPartition lam).rowLen 0 ≤ 0) :
    (prependPart 0 lam hn).parts = 0 :=
  Nat.Partition.partition_zero_parts (prependPart 0 lam hn)

/-! ### First-column subdiagrams $(1^j) \subseteq \lambda$ -/

/-- Row `i` of the single-column Young diagram $(1^j)$ has length `1` if `i < j` and `0`
otherwise. -/
theorem rowLen_ofPartition_ones (j i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).rowLen i =
      if i < j then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, TauCeti.Nat.Partition.ones_parts]
  have hlen : ((Multiset.replicate j 1).sort (· ≥ ·)).length = j := by simp
  split_ifs with hi
  · have hi' : i < ((Multiset.replicate j 1).sort (· ≥ ·)).length := hlen.symm ▸ hi
    rw [List.getD_eq_getElem _ _ hi']
    exact Multiset.eq_of_mem_replicate ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi'))
  · have hi' : ((Multiset.replicate j 1).sort (· ≥ ·)).length ≤ i := by omega
    exact List.getD_eq_default _ _ hi'

/-- Whenever $j \le \ell(\lambda)$, the single-column diagram $(1^j)$ is contained in the Young
diagram of $\lambda$. -/
theorem ofPartition_ones_le_ofPartition {k j : ℕ} (lam : k.Partition)
    (hj : j ≤ lam.parts.card) :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j) ≤ YoungDiagram.ofPartition lam := by
  apply YoungDiagram.le_of_forall_rowLen_le
  intro i
  rw [rowLen_ofPartition_ones]
  split_ifs with hi
  · have hlen : i < (YoungDiagram.ofPartition lam).rowLens.length := by
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.length_sort]
      exact lt_of_lt_of_le hi hj
    rw [← YoungDiagram.get_rowLens (h := hlen)]
    exact (YoungDiagram.ofPartition lam).pos_of_mem_rowLens _ (List.getElem_mem hlen)
  · exact Nat.zero_le _

/-- Any bound $j \le \ell(\lambda)$ for $\lambda \vdash k$ implies $j \le k$. -/
theorem le_of_le_parts_card {k j : ℕ} (lam : k.Partition) (hj : j ≤ lam.parts.card) : j ≤ k :=
  hj.trans lam.card_parts_le

/-- When $j \le \ell(\lambda)$, the skew cell set $\lambda / (1^j)$ has cardinality $k - j$. -/
theorem card_sdiff_ofPartition_ones {k j : ℕ} (lam : k.Partition) (hj : j ≤ lam.parts.card) :
    ((YoungDiagram.ofPartition lam).cells \
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).cells).card = k - j := by
  have hsub : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)).cells ⊆
      (YoungDiagram.ofPartition lam).cells :=
    YoungDiagram.cells_subset_iff.mpr (ofPartition_ones_le_ofPartition lam hj)
  rw [Finset.card_sdiff_of_subset hsub]
  simp

/-! ### Sub-partitions and part multiplicities -/

/-- If the multiset of parts of $\beta \vdash m$ is contained in that of $\alpha \vdash n$,
then $m \le n$. -/
theorem le_of_parts_le {n m : ℕ} {α : n.Partition} {β : m.Partition} (h : β.parts ≤ α.parts) :
    m ≤ n := by
  obtain ⟨γ, hγ⟩ := Multiset.le_iff_exists_add.mp h
  have hsum : n = m + γ.sum := by
    simpa [α.parts_sum, β.parts_sum] using congrArg Multiset.sum hγ
  omega

/-- The difference partition $(1^{a_1 - b_1}, \dots, n^{a_n - b_n}) \vdash n - m$ formed by
removing the parts of $\beta \vdash m$ from $\alpha \vdash n$ when
$\beta.\mathrm{parts} \le \alpha.\mathrm{parts}$. -/
def subPartition {n m : ℕ} (α : n.Partition) (β : m.Partition) (h : β.parts ≤ α.parts) :
    (n - m).Partition where
  parts := α.parts - β.parts
  parts_pos hx := α.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  parts_sum := by
    obtain ⟨γ, hγ⟩ := Multiset.le_iff_exists_add.mp h
    have hsum : n = m + γ.sum := by
      simpa [α.parts_sum, β.parts_sum] using congrArg Multiset.sum hγ
    have hsub : α.parts - β.parts = γ := by simp [hγ]
    rw [hsub]
    omega

/-- The multiset of parts of `subPartition α β h` is `α.parts - β.parts`. -/
@[simp, grind =]
theorem parts_subPartition {n m : ℕ} (α : n.Partition) (β : m.Partition)
    (h : β.parts ≤ α.parts) :
    (subPartition α β h).parts = α.parts - β.parts :=
  (rfl)

/-- Characterization of `subPartition` via `Nat.Partition.ofSums`. -/
theorem subPartition_def {n m : ℕ} (α : n.Partition) (β : m.Partition) (h : β.parts ≤ α.parts) :
    subPartition α β h =
      Nat.Partition.ofSums (n - m) (α.parts - β.parts) (by
        obtain ⟨γ, hγ⟩ := Multiset.le_iff_exists_add.mp h
        have hsum : n = m + γ.sum := by
          simpa [α.parts_sum, β.parts_sum] using congrArg Multiset.sum hγ
        have hsub : α.parts - β.parts = γ := by simp [hγ]
        rw [hsub]
        omega) := by
  apply Nat.Partition.ext
  rw [parts_subPartition]
  dsimp [Nat.Partition.ofSums]
  symm
  exact Multiset.filter_eq_self.mpr fun x hx ↦
    (α.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)).ne'

/-- Part multiplicity of `i` in `subPartition α β h` subtracts multiplicities pointwise. -/
@[grind =]
theorem partMultiplicity_subPartition {n m : ℕ} (α : n.Partition) (β : m.Partition)
    (h : β.parts ≤ α.parts) (i : ℕ) :
    TauCeti.partMultiplicity (subPartition α β h) i =
      TauCeti.partMultiplicity α i - TauCeti.partMultiplicity β i := by
  simp

/-- Adding the parts of `β` and `subPartition α β h` recovers the parts of `α`. -/
theorem parts_add_parts_subPartition {n m : ℕ} (α : n.Partition) (β : m.Partition)
    (h : β.parts ≤ α.parts) :
    β.parts + (subPartition α β h).parts = α.parts := by
  rw [parts_subPartition, add_tsub_cancel_of_le h]

/-- No part larger than `n` occurs in a partition of `n`. -/
theorem partMultiplicity_eq_zero_of_gt {n i : ℕ} (α : n.Partition) (hi : n < i) :
    TauCeti.partMultiplicity α i = 0 := by
  rw [TauCeti.partMultiplicity_eq_count, Multiset.count_eq_zero]
  intro hmem
  exact not_le_of_gt hi (α.le_of_mem_parts hmem)

/-- Part `0` has multiplicity `0` in every partition. -/
theorem partMultiplicity_zero {n : ℕ} (α : n.Partition) :
    TauCeti.partMultiplicity α 0 = 0 := by
  simp

/-- Multiset containment of parts is equivalent to pointwise dominance of part multiplicities. -/
theorem parts_le_iff_forall_partMultiplicity_le {n m : ℕ} (α : n.Partition) (β : m.Partition) :
    β.parts ≤ α.parts ↔ ∀ i, TauCeti.partMultiplicity β i ≤ TauCeti.partMultiplicity α i := by
  simp [Multiset.le_iff_count]

/-- When `m ≤ n`, multiset containment `β.parts ≤ α.parts` is equivalent to dominance of part
multiplicities on `1 ≤ i ≤ n`. -/
theorem parts_le_iff_forall_Icc_partMultiplicity_le {n m : ℕ} (α : n.Partition) (β : m.Partition)
    (hmn : m ≤ n) :
    β.parts ≤ α.parts ↔
      ∀ i ∈ Finset.Icc 1 n, TauCeti.partMultiplicity β i ≤ TauCeti.partMultiplicity α i := by
  rw [parts_le_iff_forall_partMultiplicity_le]
  constructor
  · intro h i _
    exact h i
  · intro h i
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rcases le_or_gt i n with hin | hin
      · exact h i (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hi0, hin⟩)
      · rw [partMultiplicity_eq_zero_of_gt β (lt_of_le_of_lt hmn hin)]
        exact Nat.zero_le _

/-! ### Uniform cycle-type partitions $r^{N / r} \vdash N$ -/

/-- The uniform cycle-type partition $r^{N / r} \vdash N$ consisting of $N / r$ parts of size $r$,
for $r > 0$ dividing $N$. -/
def uniformCyclePartition (r N : ℕ) (hr : 0 < r) (hdiv : r ∣ N) : N.Partition where
  parts := Multiset.replicate (N / r) r
  parts_pos hx := by
    rw [Multiset.eq_of_mem_replicate hx]
    exact hr
  parts_sum := by
    simpa [Multiset.sum_replicate, smul_eq_mul] using Nat.div_mul_cancel hdiv

/-- The multiset of parts of `uniformCyclePartition r N hr hdiv` is `replicate (N / r) r`. -/
@[simp, grind =]
theorem parts_uniformCyclePartition (r N : ℕ) (hr : 0 < r) (hdiv : r ∣ N) :
    (uniformCyclePartition r N hr hdiv).parts = Multiset.replicate (N / r) r :=
  (rfl)

/-- Characterization of `uniformCyclePartition` via `Nat.Partition.ofSums`. -/
theorem uniformCyclePartition_def (r N : ℕ) (hr : 0 < r) (hdiv : r ∣ N) :
    uniformCyclePartition r N hr hdiv =
      Nat.Partition.ofSums N (Multiset.replicate (N / r) r)
        (by simpa [Multiset.sum_replicate, smul_eq_mul] using Nat.div_mul_cancel hdiv) := by
  apply Nat.Partition.ext
  rw [parts_uniformCyclePartition]
  dsimp [Nat.Partition.ofSums]
  symm
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rw [Multiset.eq_of_mem_replicate hx]
  exact hr.ne'

/-- The multiplicity of `r` in `uniformCyclePartition r N hr hdiv` is `N / r`. -/
@[grind =]
theorem partMultiplicity_uniformCyclePartition_self (r N : ℕ) (hr : 0 < r) (hdiv : r ∣ N) :
    TauCeti.partMultiplicity (uniformCyclePartition r N hr hdiv) r = N / r := by
  simp

/-- Every part size `i ≠ r` has multiplicity `0` in `uniformCyclePartition r N hr hdiv`. -/
theorem partMultiplicity_uniformCyclePartition_of_ne (r N : ℕ) (hr : 0 < r) (hdiv : r ∣ N)
    {i : ℕ} (hi : i ≠ r) :
    TauCeti.partMultiplicity (uniformCyclePartition r N hr hdiv) i = 0 := by
  simp [Multiset.count_replicate, hi.symm]

/-- At `r = 1`, `uniformCyclePartition` coincides with the all-ones partition `(1^N)`. -/
@[simp]
theorem uniformCyclePartition_one (N : ℕ) :
    uniformCyclePartition 1 N Nat.one_pos (one_dvd N) = TauCeti.Nat.Partition.ones N := by
  ext
  simp

/-- Sub-multisets of `uniformCyclePartition r N hr hdiv` formed by partitions $\beta \vdash m$ are
precisely the uniform cycle-type partitions $r^{m / r}$ with $m \le N$ and $r \mid m$. -/
theorem parts_le_uniformCyclePartition_iff {r N m : ℕ} (hr : 0 < r) (hdiv : r ∣ N)
    (β : m.Partition) :
    β.parts ≤ (uniformCyclePartition r N hr hdiv).parts ↔
      m ≤ N ∧ ∃ hm : r ∣ m, β = uniformCyclePartition r m hr hm := by
  constructor
  · intro h
    have hmn : m ≤ N := le_of_parts_le h
    rw [parts_uniformCyclePartition] at h
    have hmem : ∀ x ∈ β.parts, x = r := fun x hx ↦
      Multiset.eq_of_mem_replicate (Multiset.mem_of_le h hx)
    have hrep : β.parts = Multiset.replicate β.parts.card r :=
      Multiset.eq_replicate_card.mpr hmem
    have hsum : β.parts.card * r = m := by
      simpa [Multiset.sum_replicate, smul_eq_mul] using (congrArg Multiset.sum hrep).symm.trans
        β.parts_sum
    have hm : r ∣ m := ⟨β.parts.card, by linarith [mul_comm β.parts.card r]⟩
    have hcard : β.parts.card = m / r := by
      simpa [Nat.mul_div_left _ hr] using congrArg (· / r) hsum
    refine ⟨hmn, hm, ?_⟩
    apply Nat.Partition.ext
    rw [hrep, parts_uniformCyclePartition, hcard]
  · rintro ⟨hmn, hm, rfl⟩
    rw [parts_uniformCyclePartition, parts_uniformCyclePartition, Multiset.le_iff_count]
    intro a
    simp only [Multiset.count_replicate]
    split_ifs
    · exact Nat.div_le_div_right hmn
    · exact le_rfl

/-! ### Ones-padded cycle-type partitions $(\nu, 1^d)$ and $(\nu, 1^{N - m})$ -/

/-- The ones-padded partition $(\nu, 1^d) \vdash m + d$ obtained by adjoining $d$ singleton parts
to $\nu \vdash m$. -/
def appendOnesPartition {m : ℕ} (ν : m.Partition) (d : ℕ) : (m + d).Partition where
  parts := ν.parts + Multiset.replicate d 1
  parts_pos hx := by
    rcases Multiset.mem_add.mp hx with hν | hd
    · exact ν.parts_pos hν
    · rw [Multiset.eq_of_mem_replicate hd]
      exact Nat.one_pos
  parts_sum := by simp [ν.parts_sum]

/-- The multiset of parts of `appendOnesPartition ν d` is `ν.parts + replicate d 1`. -/
@[simp, grind =]
theorem parts_appendOnesPartition {m : ℕ} (ν : m.Partition) (d : ℕ) :
    (appendOnesPartition ν d).parts = ν.parts + Multiset.replicate d 1 :=
  (rfl)

/-- Characterization of `appendOnesPartition` via `Nat.Partition.ofSums`. -/
theorem appendOnesPartition_def {m : ℕ} (ν : m.Partition) (d : ℕ) :
    appendOnesPartition ν d =
      Nat.Partition.ofSums (m + d) (ν.parts + Multiset.replicate d 1)
        (by simp [ν.parts_sum]) := by
  apply Nat.Partition.ext
  rw [parts_appendOnesPartition]
  dsimp [Nat.Partition.ofSums]
  symm
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rcases Multiset.mem_add.mp hx with hν | hd
  · exact (ν.parts_pos hν).ne'
  · rw [Multiset.eq_of_mem_replicate hd]
    exact one_ne_zero

/-- Adjoining `d` parts equal to `1` increases the multiplicity of `1` by `d`. -/
@[grind =]
theorem partMultiplicity_appendOnesPartition_one {m : ℕ} (ν : m.Partition) (d : ℕ) :
    TauCeti.partMultiplicity (appendOnesPartition ν d) 1 = TauCeti.partMultiplicity ν 1 + d := by
  simp

/-- Adjoining parts equal to `1` leaves the multiplicity of every `i ≠ 1` unchanged. -/
theorem partMultiplicity_appendOnesPartition_of_ne {m : ℕ} (ν : m.Partition) (d : ℕ)
    {i : ℕ} (hi : i ≠ 1) :
    TauCeti.partMultiplicity (appendOnesPartition ν d) i = TauCeti.partMultiplicity ν i := by
  simp [Multiset.count_replicate, hi.symm]

/-- Adjoining parts equal to `1` leaves the multiplicity of every part size `i ≥ 2` unchanged. -/
theorem partMultiplicity_appendOnesPartition_of_two_le {m : ℕ} (ν : m.Partition) (d : ℕ)
    {i : ℕ} (hi : 2 ≤ i) :
    TauCeti.partMultiplicity (appendOnesPartition ν d) i = TauCeti.partMultiplicity ν i :=
  partMultiplicity_appendOnesPartition_of_ne ν d (by omega)

/-- The ones-padded cycle-type partition $(\nu, 1^{N - m}) \vdash N$ obtained by adjoining
$N - m$ singleton parts to $\nu \vdash m$ for $m \le N$. -/
def paddedCyclePartition {m : ℕ} (ν : m.Partition) (N : ℕ) (hN : m ≤ N) : N.Partition where
  parts := ν.parts + Multiset.replicate (N - m) 1
  parts_pos hx := by
    rcases Multiset.mem_add.mp hx with hν | hd
    · exact ν.parts_pos hν
    · rw [Multiset.eq_of_mem_replicate hd]
      exact Nat.one_pos
  parts_sum := by
    simp [ν.parts_sum]
    omega

/-- The multiset of parts of `paddedCyclePartition ν N hN` is `ν.parts + replicate (N - m) 1`. -/
@[simp, grind =]
theorem parts_paddedCyclePartition {m : ℕ} (ν : m.Partition) (N : ℕ) (hN : m ≤ N) :
    (paddedCyclePartition ν N hN).parts = ν.parts + Multiset.replicate (N - m) 1 :=
  (rfl)

/-- Characterization of `paddedCyclePartition` via `Nat.Partition.ofSums`. -/
theorem paddedCyclePartition_def {m : ℕ} (ν : m.Partition) (N : ℕ) (hN : m ≤ N) :
    paddedCyclePartition ν N hN =
      Nat.Partition.ofSums N (ν.parts + Multiset.replicate (N - m) 1)
        (by simp [ν.parts_sum]; omega) := by
  apply Nat.Partition.ext
  rw [parts_paddedCyclePartition]
  dsimp [Nat.Partition.ofSums]
  symm
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rcases Multiset.mem_add.mp hx with hν | hd
  · exact (ν.parts_pos hν).ne'
  · rw [Multiset.eq_of_mem_replicate hd]
    exact one_ne_zero

/-- In `paddedCyclePartition ν N hN`, the multiplicity of `1` increases by `N - m`. -/
@[grind =]
theorem partMultiplicity_paddedCyclePartition_one {m : ℕ} (ν : m.Partition) (N : ℕ)
    (hN : m ≤ N) :
    TauCeti.partMultiplicity (paddedCyclePartition ν N hN) 1 =
      TauCeti.partMultiplicity ν 1 + (N - m) := by
  simp

/-- In `paddedCyclePartition ν N hN`, the multiplicity of every `i ≠ 1` equals that in `ν`. -/
theorem partMultiplicity_paddedCyclePartition_of_ne {m : ℕ} (ν : m.Partition) (N : ℕ)
    (hN : m ≤ N) {i : ℕ} (hi : i ≠ 1) :
    TauCeti.partMultiplicity (paddedCyclePartition ν N hN) i = TauCeti.partMultiplicity ν i := by
  simp [Multiset.count_replicate, hi.symm]

/-- In `paddedCyclePartition ν N hN`, the multiplicity of every `i ≥ 2` equals that in `ν`. -/
theorem partMultiplicity_paddedCyclePartition_of_two_le {m : ℕ} (ν : m.Partition) (N : ℕ)
    (hN : m ≤ N) {i : ℕ} (hi : 2 ≤ i) :
    TauCeti.partMultiplicity (paddedCyclePartition ν N hN) i = TauCeti.partMultiplicity ν i :=
  partMultiplicity_paddedCyclePartition_of_ne ν N hN (by omega)

/-- Padding $\nu \vdash m$ to total size $m + d$ agrees with `appendOnesPartition ν d`. -/
@[simp, grind =]
theorem paddedCyclePartition_add_right {m : ℕ} (ν : m.Partition) (d : ℕ) :
    paddedCyclePartition ν (m + d) (Nat.le_add_right m d) = appendOnesPartition ν d := by
  ext
  simp

end Papers.arxiv_2509_13190
