module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Adjacent-Transposition Conjugation Overlap Classification

This module formalizes the adjacent-transposition conjugation classification (`\ref{d=012}`) and
its worked `Fin 6` examples from Section 3.1 of Yisca Kares, *The Range of The Des Statistic for
Conjugacy Classes in $S_n$*, `arXiv:2505.22828` (`main.tex`, lines
214–263), working directly on `Equiv.Perm (Fin n)` and `TauCeti.BraidGroup.transposition i`
(`i : Fin (n - 1)`).

## Main declarations

* `Papers.arxiv_2505_22828.conjSwapOverlap`,
  `Papers.arxiv_2505_22828.conjSwapOverlap_def`,
  `Papers.arxiv_2505_22828.mem_conjSwapOverlap_iff`,
  `Papers.arxiv_2505_22828.conjSwapOverlap_card_le_two`,
  `Papers.arxiv_2505_22828.conjSwapOverlap_card_zero_notMem`: the overlap finset
  $D = \{i, i + 1\} \cap \{\pi(i), \pi(i + 1)\}$ and its cardinality bound $\lvert D \rvert \le 2$.
* `Papers.arxiv_2505_22828.AreConsecutiveFin`,
  `Papers.arxiv_2505_22828.areConsecutiveFin_iff`,
  `Papers.arxiv_2505_22828.instDecidableRelAreConsecutiveFin`,
  `Papers.arxiv_2505_22828.areConsecutiveFin_comm`,
  `Papers.arxiv_2505_22828.areConsecutiveFin_irrefl`,
  `Papers.arxiv_2505_22828.areConsecutiveFin_iff_exists_strand`: decidable adjacency relation on
  `Fin n`.
* `Papers.arxiv_2505_22828.conj_transposition_eq_of_notMem`,
  `Papers.arxiv_2505_22828.conj_transposition_card_zero`,
  `Papers.arxiv_2505_22828.conj_transposition_card_one`,
  `Papers.arxiv_2505_22828.conj_transposition_card_two`: support and action classification for
  conjugation by an adjacent transposition for $\lvert D \rvert \in \{0, 1, 2\}$.
* `Papers.arxiv_2505_22828.exists_conj_transposition_ne_of_notMem_image`: counterexample to the
  proof slip replacing $\pi^{-1}(i), \pi^{-1}(i + 1)$ by $\pi(i), \pi(i + 1)$ in the
  unchanged-points set.
* `Papers.arxiv_2505_22828.example_conj_transposition_card_zero`,
  `Papers.arxiv_2505_22828.example_conj_transposition_card_one`,
  `Papers.arxiv_2505_22828.example_conj_transposition_card_two`: concrete `Fin 6` witnesses for
  $\lvert D \rvert = 0, 1, 2$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.22828`), Section 3.1:

- : `Papers.arxiv_2505_22828.conjSwapOverlap`,
  `Papers.arxiv_2505_22828.conj_transposition_eq_of_notMem`,
  `Papers.arxiv_2505_22828.conj_transposition_card_zero`,
  `Papers.arxiv_2505_22828.conj_transposition_card_one`,
  `Papers.arxiv_2505_22828.conj_transposition_card_two`,
  `Papers.arxiv_2505_22828.exists_conj_transposition_ne_of_notMem_image`.
- Section 3.1 Examples (a), (b), (c):
  `Papers.arxiv_2505_22828.example_conj_transposition_card_zero`,
  `Papers.arxiv_2505_22828.example_conj_transposition_card_one`,
  `Papers.arxiv_2505_22828.example_conj_transposition_card_two`.

## Formalization Notes

- **Unchanged positions under conjugation (line 249)**: the proof of  states
  agreement outside $\{i, i + 1, \pi(i), \pi(i + 1)\}$, whereas agreement holds outside
  $\{i, i + 1, \pi^{-1}(i), \pi^{-1}(i + 1)\}$
  (`Papers.arxiv_2505_22828.conj_transposition_eq_of_notMem`).
  `Papers.arxiv_2505_22828.exists_conj_transposition_ne_of_notMem_image` exhibits a
  counterexample on `Fin 4`.
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm TauCeti.BraidGroup

section Basics

variable {n : ℕ}

@[local simp]
private lemma transposition_inv (i : Fin (n - 1)) :
    (transposition i)⁻¹ = transposition i :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self i)

/-- The overlap finset
$D = \{\mathrm{strand}\ i, \mathrm{strandSucc}\ i\} \cap
\{\pi(\mathrm{strand}\ i), \pi(\mathrm{strandSucc}\ i)\}$
measuring how many of the two strands swapped by `transposition i` are mapped back into those two
strands by $\pi$. -/
def conjSwapOverlap (π : Perm (Fin n)) (i : Fin (n - 1)) : Finset (Fin n) :=
  {strand i, strandSucc i} ∩ {π (strand i), π (strandSucc i)}

/-- Definitional expansion of `conjSwapOverlap`. -/
theorem conjSwapOverlap_def (π : Perm (Fin n)) (i : Fin (n - 1)) :
    conjSwapOverlap π i = {strand i, strandSucc i} ∩ {π (strand i), π (strandSucc i)} := by rfl

/-- Membership characterization for `conjSwapOverlap`. -/
@[simp, grind =]
theorem mem_conjSwapOverlap_iff (π : Perm (Fin n)) (i : Fin (n - 1)) (x : Fin n) :
    x ∈ conjSwapOverlap π i ↔
      (x = strand i ∨ x = strandSucc i) ∧ (x = π (strand i) ∨ x = π (strandSucc i)) := by
  simp [conjSwapOverlap_def]

/-- The overlap finset `conjSwapOverlap π i` has cardinality at most `2`. -/
theorem conjSwapOverlap_card_le_two (π : Perm (Fin n)) (i : Fin (n - 1)) :
    (conjSwapOverlap π i).card ≤ 2 := by
  calc
    (conjSwapOverlap π i).card ≤ ({strand i, strandSucc i} : Finset (Fin n)).card :=
      Finset.card_le_card (by rw [conjSwapOverlap_def]; exact Finset.inter_subset_left)
    _ ≤ 2 := Finset.card_le_two

/-- Two indices $a, b \in \mathrm{Fin}\ n$ are consecutive when $a + 1 = b$ or $b + 1 = a$ in
$\mathbb{N}$. -/
def AreConsecutiveFin (a b : Fin n) : Prop :=
  (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a

/-- Characterization of `AreConsecutiveFin` in terms of underlying natural numbers. -/
@[simp, grind =]
theorem areConsecutiveFin_iff (a b : Fin n) :
    AreConsecutiveFin a b ↔ (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a := Iff.rfl

/-- Decidability of `AreConsecutiveFin` on `Fin n`. -/
instance instDecidableRelAreConsecutiveFin : DecidableRel (AreConsecutiveFin (n := n)) :=
  fun a b ↦ inferInstanceAs (Decidable ((a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a))

/-- Symmetry of `AreConsecutiveFin`. -/
theorem areConsecutiveFin_comm {a b : Fin n} :
    AreConsecutiveFin a b ↔ AreConsecutiveFin b a := by
  rw [areConsecutiveFin_iff, areConsecutiveFin_iff, or_comm]

/-- No index in `Fin n` is consecutive to itself. -/
theorem areConsecutiveFin_irrefl (a : Fin n) : ¬ AreConsecutiveFin a a := by
  rw [areConsecutiveFin_iff]
  omega

/-- Two elements of `Fin n` are consecutive if and only if they form the pair
`(strand j, strandSucc j)` (in either order) for some `j : Fin (n - 1)`. -/
theorem areConsecutiveFin_iff_exists_strand (a b : Fin n) :
    AreConsecutiveFin a b ↔
      ∃ j : Fin (n - 1), (a = strand j ∧ b = strandSucc j) ∨ (a = strandSucc j ∧ b = strand j) := by
  rw [areConsecutiveFin_iff]
  constructor
  · rintro (hab | hba)
    · refine ⟨⟨a, by omega⟩, Or.inl ⟨Fin.ext (by simp), Fin.ext ?_⟩⟩
      simp [val_strandSucc, hab]
    · refine ⟨⟨b, by omega⟩, Or.inr ⟨Fin.ext ?_, Fin.ext (by simp)⟩⟩
      simp [val_strandSucc, hba]
  · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)

private lemma strand_eq_castSucc {m : ℕ} (i : Fin m) :
    strand (n := m + 1) i = i.castSucc := Fin.ext (val_strand (n := m + 1) i)

private lemma strandSucc_eq_succ {m : ℕ} (i : Fin m) :
    strandSucc (n := m + 1) i = i.succ := Fin.ext (val_strandSucc (n := m + 1) i)

end Basics

/-! ### Conjugation by an adjacent transposition -/

section ConjClassification

variable {n : ℕ}

private lemma conj_transposition_mul_inv_eq_swap_mul_swap (π : Perm (Fin n)) (i : Fin (n - 1)) :
    (transposition i * π * (transposition i)⁻¹) * π⁻¹ =
      Equiv.swap (strand i) (strandSucc i) * Equiv.swap (π (strand i)) (π (strandSucc i)) := by
  rw [transposition_inv, mul_assoc, mul_assoc, ← mul_assoc π,
    transposition_eq_swap, Equiv.swap_apply_apply π (strand i) (strandSucc i)]

/-- When `(conjSwapOverlap π i).card = 0`, neither `π (strand i)` nor `π (strandSucc i)` equals
`strand i` or `strandSucc i`. -/
theorem conjSwapOverlap_card_zero_notMem (π : Perm (Fin n)) (i : Fin (n - 1))
    (hD : (conjSwapOverlap π i).card = 0) {x y : Fin n}
    (hx : x = strand i ∨ x = strandSucc i) (hy : y = strand i ∨ y = strandSucc i) :
    π x ≠ y := by
  intro heq
  have hmem : y ∈ conjSwapOverlap π i := by
    rw [mem_conjSwapOverlap_iff]
    refine ⟨hy, ?_⟩
    rcases hx with rfl | rfl
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm
  rw [Finset.card_eq_zero.mp hD] at hmem
  exact (Finset.notMem_empty y) hmem

/-- Conjugating `π` by `transposition i` agrees with `π` at every point outside
`{strand i, strandSucc i, π⁻¹ (strand i), π⁻¹ (strandSucc i)}`. -/
theorem conj_transposition_eq_of_notMem (π : Perm (Fin n)) (i : Fin (n - 1)) {t : Fin n}
    (ht : t ∉ ({strand i, strandSucc i, π⁻¹ (strand i), π⁻¹ (strandSucc i)} : Finset (Fin n))) :
    (transposition i * π * (transposition i)⁻¹) t = π t := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht1, ht2, ht3, ht4⟩
  have h1 : (transposition i)⁻¹ t = t := by
    rw [transposition_inv, transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne ht1 ht2
  have hπ1 : π t ≠ strand i := fun h ↦ ht3 (π.symm_apply_eq.mpr h.symm).symm
  have hπ2 : π t ≠ strandSucc i := fun h ↦ ht4 (π.symm_apply_eq.mpr h.symm).symm
  rw [Perm.mul_apply, Perm.mul_apply, h1, transposition_eq_swap,
    Equiv.swap_apply_of_ne_of_ne hπ1 hπ2]

/-- Counterexample to the proof slip replacing `{i, i + 1, π⁻¹ i, π⁻¹ (i + 1)}` with
`{i, i + 1, π i, π (i + 1)}`: on `Fin 4` with `π = ![0, 2, 3, 1]` and `i = 0`, the point `t = 3`
lies outside `{0, 1, π 0, π 1} = {0, 1, 2}` yet `(s₀ * π * s₀⁻¹) 3 ≠ π 3`. -/
theorem exists_conj_transposition_ne_of_notMem_image :
    ∃ (π : Perm (Fin 4)) (i : Fin 3) (t : Fin 4),
      t ∉ ({strand (n := 4) i, strandSucc (n := 4) i,
        π (strand (n := 4) i), π (strandSucc (n := 4) i)} : Finset (Fin 4)) ∧
        (transposition (n := 4) i * π * (transposition (n := 4) i)⁻¹) t ≠ π t := by
  let π : Perm (Fin 4) := ([1, 2, 3] : List (Fin 4)).formPerm
  have hπ : ∀ x : Fin 4, π x = ![0, 2, 3, 1] x := by decide
  refine ⟨π, 0, 3, ?_, ?_⟩
  · simp only [strand_eq_castSucc, strandSucc_eq_succ]
    decide
  · simp only [transposition_eq_swap_castSucc_succ]
    decide

/-- When $\lvert D \rvert = 0$, conjugating `π` by `transposition i` swaps the values
`π (strand i)` and `π (strandSucc i)` at positions `strand i` and `strandSucc i`, swaps the
values `strand i` and `strandSucc i` at positions `π⁻¹ (strand i)` and `π⁻¹ (strandSucc i)`, and
leaves all other values unchanged. -/
theorem conj_transposition_card_zero (π : Perm (Fin n)) (i : Fin (n - 1))
    (hD : (conjSwapOverlap π i).card = 0) :
    (transposition i * π * (transposition i)⁻¹) (strand i) = π (strandSucc i) ∧
    (transposition i * π * (transposition i)⁻¹) (strandSucc i) = π (strand i) ∧
    (transposition i * π * (transposition i)⁻¹) (π⁻¹ (strand i)) = strandSucc i ∧
    (transposition i * π * (transposition i)⁻¹) (π⁻¹ (strandSucc i)) = strand i ∧
    ∀ t ∉ ({strand i, strandSucc i, π⁻¹ (strand i), π⁻¹ (strandSucc i)} : Finset (Fin n)),
      (transposition i * π * (transposition i)⁻¹) t = π t := by
  have h1a : π (strandSucc i) ≠ strand i :=
    conjSwapOverlap_card_zero_notMem π i hD (Or.inr rfl) (Or.inl rfl)
  have h1b : π (strandSucc i) ≠ strandSucc i :=
    conjSwapOverlap_card_zero_notMem π i hD (Or.inr rfl) (Or.inr rfl)
  have h2a : π (strand i) ≠ strand i :=
    conjSwapOverlap_card_zero_notMem π i hD (Or.inl rfl) (Or.inl rfl)
  have h2b : π (strand i) ≠ strandSucc i :=
    conjSwapOverlap_card_zero_notMem π i hD (Or.inl rfl) (Or.inr rfl)
  have h3a : π⁻¹ (strand i) ≠ strand i := fun h ↦ h2a (π.symm_apply_eq.mp h).symm
  have h3b : π⁻¹ (strand i) ≠ strandSucc i := fun h ↦ h1a (π.symm_apply_eq.mp h).symm
  have h4a : π⁻¹ (strandSucc i) ≠ strand i := fun h ↦ h2b (π.symm_apply_eq.mp h).symm
  have h4b : π⁻¹ (strandSucc i) ≠ strandSucc i := fun h ↦ h1b (π.symm_apply_eq.mp h).symm
  refine ⟨?_, ?_, ?_, ?_, fun t ht ↦ conj_transposition_eq_of_notMem π i ht⟩
  · rw [Perm.mul_apply, Perm.mul_apply, transposition_inv, transposition_apply_strand,
      transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1a h1b]
  · rw [Perm.mul_apply, Perm.mul_apply, transposition_inv, transposition_apply_strandSucc,
      transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h2a h2b]
  · rw [Perm.mul_apply, Perm.mul_apply, transposition_inv, transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne h3a h3b]
    simp [← transposition_eq_swap]
  · rw [Perm.mul_apply, Perm.mul_apply, transposition_inv, transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne h4a h4b]
    simp [← transposition_eq_swap]

/-- When $\lvert D \rvert = 1$, the set
$S = \{\pi(\mathrm{strand}\ i), \mathrm{strand}\ i, \pi(\mathrm{strandSucc}\ i),
\mathrm{strandSucc}\ i\}$ has cardinality `3`, and
`(transposition i * π * (transposition i)⁻¹) * π⁻¹` is a 3-cycle with support `S`. -/
theorem conj_transposition_card_one (π : Perm (Fin n)) (i : Fin (n - 1))
    (hD : (conjSwapOverlap π i).card = 1) :
    let S : Finset (Fin n) := {π (strand i), strand i, π (strandSucc i), strandSucc i}
    let τ : Perm (Fin n) := (transposition i * π * (transposition i)⁻¹) * π⁻¹
    S.card = 3 ∧ τ.IsCycle ∧ τ.support = S ∧ τ.support.card = 3 ∧ τ.IsThreeCycle := by
  intro S τ
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hD
  have hdmem : d ∈ conjSwapOverlap π i := by rw [hd]; exact Finset.mem_singleton_self d
  rcases (mem_conjSwapOverlap_iff π i d).mp hdmem with ⟨hd_strand, hd_img⟩
  let x : Fin n := if d = strand i then strandSucc i else strand i
  let y : Fin n := if d = π (strand i) then π (strandSucc i) else π (strand i)
  have hne_s : strand i ≠ strandSucc i := strand_ne_strandSucc i
  have hne_π : π (strand i) ≠ π (strandSucc i) := π.injective.ne hne_s
  have hdx : d ≠ x := by
    rcases hd_strand with rfl | rfl <;> simp [x, hne_s, hne_s.symm]
  have hdy : d ≠ y := by
    rcases hd_img with rfl | rfl <;> simp [y, hne_π, hne_π.symm]
  have hx_strand : x = strand i ∨ x = strandSucc i := by
    by_cases h : d = strand i <;> simp [x, h]
  have hy_img : y = π (strand i) ∨ y = π (strandSucc i) := by
    by_cases h : d = π (strand i) <;> simp [y, h]
  have hxy : x ≠ y := by
    intro heq
    have hx_mem : x ∈ conjSwapOverlap π i :=
      (mem_conjSwapOverlap_iff π i x).mpr ⟨hx_strand, heq ▸ hy_img⟩
    rw [hd, Finset.mem_singleton] at hx_mem
    exact hdx hx_mem.symm
  have hset1 : ({strand i, strandSucc i} : Finset (Fin n)) = {d, x} := by
    rcases hd_strand with rfl | rfl
    · simp [x]
    · simp only [x, hne_s.symm, ↓reduceIte, Finset.pair_comm]
  have hset2 : ({π (strand i), π (strandSucc i)} : Finset (Fin n)) = {d, y} := by
    rcases hd_img with rfl | rfl
    · simp [y]
    · simp only [y, hne_π.symm, ↓reduceIte, Finset.pair_comm]
  have hS : S = {d, x, y} := by
    have hS0 : S = {strand i, strandSucc i} ∪ {π (strand i), π (strandSucc i)} := by
      ext z
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    rw [hS0, hset1, hset2]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  have hswap1 : Equiv.swap (strand i) (strandSucc i) = Equiv.swap d x := by
    rcases hd_strand with rfl | rfl
    · simp [x]
    · simp [x, hne_s.symm, Equiv.swap_comm]
  have hswap2 : Equiv.swap (π (strand i)) (π (strandSucc i)) = Equiv.swap d y := by
    rcases hd_img with rfl | rfl
    · simp [y]
    · simp [y, hne_π.symm, Equiv.swap_comm]
  have hτ : τ = Equiv.swap d x * Equiv.swap d y := by
    dsimp [τ]
    rw [conj_transposition_mul_inv_eq_swap_mul_swap, hswap1, hswap2]
  have h3 : τ.IsThreeCycle := by
    rw [hτ]
    exact isThreeCycle_swap_mul_swap_same hdx hdy hxy
  have hsupp : τ.support = {d, x, y} := by
    have hdτ : d ∈ τ.support := by
      rw [mem_support, hτ, Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hdy.symm hxy.symm]
      exact hdy.symm
    have hxτ : x ∈ τ.support := by
      rw [mem_support, hτ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdx.symm hxy,
        Equiv.swap_apply_right]
      exact hdx
    have hyτ : y ∈ τ.support := by
      rw [mem_support, hτ, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hxy
    have hsub : {d, x, y} ⊆ τ.support := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard_dxy : ({d, x, y} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
      simp [hdx, hdy]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h3.card_support, hcard_dxy])).symm
  refine ⟨?_, h3.isCycle, hsupp.trans hS.symm, h3.card_support, h3⟩
  rw [hS, Finset.card_insert_of_notMem, Finset.card_pair hxy]
  simp [hdx, hdy]

/-- When $\lvert D \rvert = 2$, conjugating `π` by `transposition i` leaves `π` unchanged. -/
theorem conj_transposition_card_two (π : Perm (Fin n)) (i : Fin (n - 1))
    (hD : (conjSwapOverlap π i).card = 2) :
    transposition i * π * (transposition i)⁻¹ = π := by
  have h1 : conjSwapOverlap π i = {strand i, strandSucc i} := by
    refine Finset.eq_of_subset_of_card_le Finset.inter_subset_left ?_
    rw [hD]
    exact Finset.card_le_two
  have h2 : conjSwapOverlap π i = {π (strand i), π (strandSucc i)} := by
    refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
    rw [hD]
    exact Finset.card_le_two
  have hpair : ({π (strand i), π (strandSucc i)} : Finset (Fin n)) = {strand i, strandSucc i} :=
    h2.symm.trans h1
  have hmem1 : π (strand i) = strand i ∨ π (strand i) = strandSucc i := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using
      hpair.subset (Finset.mem_insert_self _ _)
  have hmem2 : π (strandSucc i) = strand i ∨ π (strandSucc i) = strandSucc i := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using
      hpair.subset (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hne : π (strand i) ≠ π (strandSucc i) := π.injective.ne (strand_ne_strandSucc i)
  have hswap : Equiv.swap (π (strand i)) (π (strandSucc i)) =
      Equiv.swap (strand i) (strandSucc i) := by
    rcases hmem1 with h | h <;> rcases hmem2 with h' | h'
    · exact absurd (h.trans h'.symm) hne
    · rw [h, h']
    · rw [h, h', Equiv.swap_comm]
    · exact absurd (h.trans h'.symm) hne
  apply mul_right_cancel (b := π⁻¹)
  rw [mul_inv_cancel, conj_transposition_mul_inv_eq_swap_mul_swap, hswap, Equiv.swap_mul_self]

/-- Overlap-zero conjugation witness on `Fin 6`: for `i = 1` (`transposition 1`) and
`π = ![1, 5, 0, 4, 2, 3]` (one-based `[2, 6, 1, 5, 3, 4]`), `(conjSwapOverlap π 1).card = 0`,
`π * (transposition 1)⁻¹ = ![1, 0, 5, 4, 2, 3]`, and
`transposition 1 * π * (transposition 1)⁻¹ = ![2, 0, 5, 4, 1, 3]`. -/
theorem example_conj_transposition_card_zero :
    let π : Perm (Fin 6) := ([0, 1, 5, 3, 4, 2] : List (Fin 6)).formPerm
    (∀ x : Fin 6, π x = ![1, 5, 0, 4, 2, 3] x) ∧
    (conjSwapOverlap π 1).card = 0 ∧
    (∀ x : Fin 6, (π * (transposition (n := 6) 1)⁻¹) x = ![1, 0, 5, 4, 2, 3] x) ∧
    (∀ x : Fin 6,
      (transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹) x =
        ![2, 0, 5, 4, 1, 3] x) := by
  simp only [transposition_eq_swap_castSucc_succ,
    strand_eq_castSucc, strandSucc_eq_succ, conjSwapOverlap_def]
  decide

/-- Overlap-one conjugation witness on `Fin 6`: for `i = 1` (`transposition 1`) and
`π = ![3, 4, 1, 5, 2, 0]` (one-based `[4, 5, 2, 6, 3, 1]`), `(conjSwapOverlap π 1).card = 1`,
`π * (transposition 1)⁻¹ = ![3, 1, 4, 5, 2, 0]`,
`transposition 1 * π * (transposition 1)⁻¹ = ![3, 2, 4, 5, 1, 0]`, and
`(transposition 1 * π * (transposition 1)⁻¹) * π⁻¹` is a 3-cycle with support `{1, 2, 4}`. -/
theorem example_conj_transposition_card_one :
    let π : Perm (Fin 6) :=
      ([0, 3, 5] : List (Fin 6)).formPerm * ([1, 4, 2] : List (Fin 6)).formPerm
    (∀ x : Fin 6, π x = ![3, 4, 1, 5, 2, 0] x) ∧
    (conjSwapOverlap π 1).card = 1 ∧
    (∀ x : Fin 6, (π * (transposition (n := 6) 1)⁻¹) x = ![3, 1, 4, 5, 2, 0] x) ∧
    (∀ x : Fin 6,
      (transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹) x =
        ![3, 2, 4, 5, 1, 0] x) ∧
    ((transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹) * π⁻¹).IsThreeCycle ∧
    ((transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹) * π⁻¹).support = {1, 2, 4} := by
  let π : Perm (Fin 6) :=
    ([0, 3, 5] : List (Fin 6)).formPerm * ([1, 4, 2] : List (Fin 6)).formPerm
  have h1 : ∀ x : Fin 6, π x = ![3, 4, 1, 5, 2, 0] x := by decide
  have hD : (conjSwapOverlap π 1).card = 1 := by
    simp only [conjSwapOverlap_def, strand_eq_castSucc, strandSucc_eq_succ]
    decide
  have h2 : ∀ x : Fin 6, (π * (transposition (n := 6) 1)⁻¹) x = ![3, 1, 4, 5, 2, 0] x := by
    simp only [transposition_eq_swap_castSucc_succ]
    decide
  have h3 : ∀ x : Fin 6,
      (transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹) x =
        ![3, 2, 4, 5, 1, 0] x := by
    simp only [transposition_eq_swap_castSucc_succ]
    decide
  have hcyc := conj_transposition_card_one π 1 hD
  have hsupp :
      ((transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹) * π⁻¹).support =
        {1, 2, 4} := by
    rw [hcyc.2.2.1]
    simp only [strand_eq_castSucc, strandSucc_eq_succ]
    decide
  exact ⟨h1, hD, h2, h3, hcyc.2.2.2.2, hsupp⟩

/-- Overlap-two conjugation witness on `Fin 6`: for `i = 1` (`transposition 1`) and
`π = ![3, 2, 1, 5, 0, 4]` (one-based `[4, 3, 2, 6, 1, 5]`), `(conjSwapOverlap π 1).card = 2`,
`π * (transposition 1)⁻¹ = ![3, 1, 2, 5, 0, 4]`, and
`transposition 1 * π * (transposition 1)⁻¹ = π`. -/
theorem example_conj_transposition_card_two :
    let π : Perm (Fin 6) := ([0, 3, 5, 4] : List (Fin 6)).formPerm * Equiv.swap 1 2
    (∀ x : Fin 6, π x = ![3, 2, 1, 5, 0, 4] x) ∧
    (conjSwapOverlap π 1).card = 2 ∧
    (∀ x : Fin 6, (π * (transposition (n := 6) 1)⁻¹) x = ![3, 1, 2, 5, 0, 4] x) ∧
    transposition (n := 6) 1 * π * (transposition (n := 6) 1)⁻¹ = π := by
  let π : Perm (Fin 6) := ([0, 3, 5, 4] : List (Fin 6)).formPerm * Equiv.swap 1 2
  have h1 : ∀ x : Fin 6, π x = ![3, 2, 1, 5, 0, 4] x := by decide
  have hD : (conjSwapOverlap π 1).card = 2 := by
    simp only [conjSwapOverlap_def, strand_eq_castSucc, strandSucc_eq_succ]
    decide
  have h2 : ∀ x : Fin 6, (π * (transposition (n := 6) 1)⁻¹) x = ![3, 1, 2, 5, 0, 4] x := by
    simp only [transposition_eq_swap_castSucc_succ]
    decide
  exact ⟨h1, hD, h2, conj_transposition_card_two π 1 hD⟩

end ConjClassification

end Papers.arxiv_2505_22828
