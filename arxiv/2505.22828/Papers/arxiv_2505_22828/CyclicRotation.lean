module

public import PaperLib.Combinatorics.Derangements.CyclicDescent
public import Papers.arxiv_2505_22828.CoxeterSwap

/-!
# Circular Descents under Cyclic-Shift Conjugation

This module formalizes Section 3.2 of Yisca Kares, *The Range of The Des Statistic for Conjugacy
Classes in $S_n$*, `arXiv:2505.22828` (`main.tex`, lines 438–525),
building on the canonical circular-descent API (`Equiv.Perm.circDescentSet`,
`Equiv.Perm.circDescentCount` from `PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent`, and
`Equiv.Perm.circDescentCount_conj_finRotate_zpow` from
`PaperLib.Combinatorics.Derangements.CyclicDescent`):

1. Concrete `Fin 4` verification of circular-descent conjugation invariance for `π = ![2, 0, 3, 1]`.
2. Comparison between `circDescentCount` and `descentCount` after rotating the minimal preimage of
   `{strand i, strandSucc i}` to the end of `Fin n` when `(conjSwapOverlap π i).card = 0` and the
   preimages are consecutive.
3. Concrete `Fin 6` example witnessing both the `cdes = des + 1` case at `k = 3` and the boundary
   comparison at `k = 4` (`cdes = des`).

## Main declarations

* `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_example_fin4`: concrete `Fin 4`
  verification of cyclic conjugation invariance of `circDescentCount` for `π = ![2, 0, 3, 1]` across
  all powers `k = 1, 2, 3, 4` of `finRotate 4`.
* `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_min_eq_descentCount`,
  `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_min_eq_descentCount_add_one`:
  identification of `circDescentCount` and `descentCount` after rotating the minimal preimage of
  `{strand i, strandSucc i}` to the end of `Fin n` when `(conjSwapOverlap π i).card = 0` and the
  preimages are consecutive.
* `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_example_fin6`: concrete `Fin 6`
  verification of cyclic-rotation descent comparison at `k = 3` (`cdes = 3 = 2 + 1`) and the
  boundary remark at `k = 4` (`cdes = 3 = des`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.22828`), Section 3.2:

- : `Equiv.Perm.circDescentCount_conj_finRotate_zpow` (from
  `PaperLib.Combinatorics.Derangements.CyclicDescent`) and
  `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_example_fin4`.
- :
  `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_min_eq_descentCount`,
  `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_min_eq_descentCount_add_one`, and
  `Papers.arxiv_2505_22828.circDescentCount_conj_finRotate_example_fin6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm TauCeti.BraidGroup

section CyclicRotation

open Fin.NatCast

private lemma finRotate_pow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ k) x = x + (k : Fin (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, finRotate_apply, Nat.cast_add, Nat.cast_one, add_assoc]

private lemma finRotate_zpow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ (k : ℤ)) x = x + (k : Fin (m + 1)) := by
  rw [zpow_natCast, finRotate_pow_apply]

private lemma finRotate_neg_zpow_apply {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ (-(k : ℤ))) x = x - (k : Fin (m + 1)) := by
  rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, finRotate_pow_apply, sub_add_cancel]

private lemma finRotate_zpow_conj_apply {m : ℕ} (π : Perm (Fin (m + 1))) (k : ℕ)
    (x : Fin (m + 1)) :
    ((finRotate (m + 1)) ^ (-(k : ℤ)) * π * (finRotate (m + 1)) ^ (k : ℤ)) x =
      π (x + (k : Fin (m + 1))) - (k : Fin (m + 1)) := by
  rw [Perm.mul_apply, Perm.mul_apply, finRotate_zpow_apply, finRotate_neg_zpow_apply]

private lemma fin_last_add_natCast_succ {m k : ℕ} :
    Fin.last m + ((k + 1 : ℕ) : Fin (m + 1)) = (k : Fin (m + 1)) := by
  have hlast : Fin.last m + (1 : Fin (m + 1)) = 0 := by
    rw [← finRotate_apply (Fin.last m), finRotate_last]
  calc Fin.last m + ((k + 1 : ℕ) : Fin (m + 1))
      = Fin.last m + ((k : Fin (m + 1)) + (1 : Fin (m + 1))) := by
        rw [Nat.cast_add, Nat.cast_one]
    _ = Fin.last m + ((1 : Fin (m + 1)) + (k : Fin (m + 1))) := by
        rw [add_comm (k : Fin (m + 1)) 1]
    _ = (Fin.last m + (1 : Fin (m + 1))) + (k : Fin (m + 1)) := (add_assoc _ _ _).symm
    _ = (k : Fin (m + 1)) := by rw [hlast, zero_add]

private lemma val_natCast_fin_of_lt {m k : ℕ} (hk : k < m + 1) :
    ((k : Fin (m + 1)) : ℕ) = k := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hk]

private lemma strandSucc_eq_strand_add_one {m : ℕ} (i : Fin m) :
    strandSucc (n := m + 1) i = strand (n := m + 1) i + 1 := by
  apply Fin.ext
  have hlt : strand (n := m + 1) i < Fin.last m := by
    rw [Fin.lt_def, val_strand, Fin.val_last]
    exact i.isLt
  rw [Fin.val_add_one_of_lt hlt, val_strand, val_strandSucc]

private lemma strand_sub_ne_last_of_conjSwapOverlap_zero {m : ℕ} (π : Perm (Fin (m + 1)))
    (i : Fin m) (hD : (conjSwapOverlap π i).card = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m + 1)
    (hpre : (⟨k - 1, by omega⟩ : Fin (m + 1)) = π⁻¹ (strand (n := m + 1) i) ∨
      (⟨k - 1, by omega⟩ : Fin (m + 1)) = π⁻¹ (strandSucc (n := m + 1) i)) :
    strand (n := m + 1) i - (k : Fin (m + 1)) ≠ Fin.last m := by
  intro heq
  have hsi : strand (n := m + 1) i = ⟨k - 1, by omega⟩ := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    calc strand (n := m + 1) i
        = Fin.last m + (k : Fin (m + 1)) := eq_add_of_sub_eq heq
      _ = Fin.last m + (((k - 1) + 1 : ℕ) : Fin (m + 1)) := by rw [← hk_eq]
      _ = ((k - 1 : ℕ) : Fin (m + 1)) := fin_last_add_natCast_succ
      _ = ⟨k - 1, by omega⟩ := Fin.ext (val_natCast_fin_of_lt (by omega))
  have hmem : π (strand (n := m + 1) i) ∈ conjSwapOverlap π i := by
    rw [mem_conjSwapOverlap_iff]
    refine ⟨?_, Or.inl rfl⟩
    rcases hpre with h1 | h2
    · left
      have hact : π ⟨k - 1, by omega⟩ = strand (n := m + 1) i := by
        rw [h1, Perm.inv_def, Equiv.apply_symm_apply]
      rwa [← hsi] at hact
    · right
      have hact : π ⟨k - 1, by omega⟩ = strandSucc (n := m + 1) i := by
        rw [h2, Perm.inv_def, Equiv.apply_symm_apply]
      rwa [← hsi] at hact
  rw [Finset.card_eq_zero.mp hD] at hmem
  exact (Finset.notMem_empty _) hmem

/-- Concrete `Fin 4` verification of circular-descent conjugation invariance: for the 4-cycle
`π = ![2, 0, 3, 1]` (1-based `[3, 1, 4, 2]`), every conjugate `(finRotate 4) ^ (-k) * π *
(finRotate 4) ^ k` (`k = 1, 2, 3, 4`) has circular descent count `2`, matching `[4, 3, 1, 2]`,
`[2, 4, 1, 3]`, `[3, 4, 2, 1]`, and `[3, 1, 4, 2]`. -/
theorem circDescentCount_conj_finRotate_example_fin4 :
    let π : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1
    let r : ℤ → Perm (Fin 4) := fun k ↦ (finRotate 4) ^ (-k) * π * (finRotate 4) ^ k
    (∀ x : Fin 4, π x = ![2, 0, 3, 1] x) ∧
      π.circDescentCount = 2 ∧
      (∀ x : Fin 4, r 1 x = ![3, 2, 0, 1] x) ∧ (r 1).circDescentCount = 2 ∧
      (∀ x : Fin 4, r 2 x = ![1, 3, 0, 2] x) ∧ (r 2).circDescentCount = 2 ∧
      (∀ x : Fin 4, r 3 x = ![2, 3, 1, 0] x) ∧ (r 3).circDescentCount = 2 ∧
      (finRotate 4) ^ (4 : ℤ) = 1 ∧ r 4 = π ∧ (r 4).circDescentCount = 2 := by
  intro π r
  have hπ : ∀ x : Fin 4, π x = ![2, 0, 3, 1] x := by decide
  have hdes : π.descentCount = 2 := by
    rw [descentCount_succ_eq_card_filter]
    decide
  have hcdes : π.circDescentCount = 2 := by
    rw [circDescentCount_eq_descentCount_add, hdes]
    decide
  have hr1 : ∀ x : Fin 4, r 1 x = ![3, 2, 0, 1] x := by
    intro x
    change ((finRotate 4) ^ (-(1 : ℕ) : ℤ) * π * (finRotate 4) ^ ((1 : ℕ) : ℤ)) x = ![3, 2, 0, 1] x
    rw [finRotate_zpow_conj_apply π 1 x]
    fin_cases x <;> decide
  have hr2 : ∀ x : Fin 4, r 2 x = ![1, 3, 0, 2] x := by
    intro x
    change ((finRotate 4) ^ (-(2 : ℕ) : ℤ) * π * (finRotate 4) ^ ((2 : ℕ) : ℤ)) x = ![1, 3, 0, 2] x
    rw [finRotate_zpow_conj_apply π 2 x]
    fin_cases x <;> decide
  have hr3 : ∀ x : Fin 4, r 3 x = ![2, 3, 1, 0] x := by
    intro x
    change ((finRotate 4) ^ (-(3 : ℕ) : ℤ) * π * (finRotate 4) ^ ((3 : ℕ) : ℤ)) x = ![2, 3, 1, 0] x
    rw [finRotate_zpow_conj_apply π 3 x]
    fin_cases x <;> decide
  have hr4_pow : (finRotate 4) ^ (4 : ℤ) = 1 := by
    apply Equiv.ext
    intro x
    change ((finRotate 4) ^ ((4 : ℕ) : ℤ)) x = (1 : Perm (Fin 4)) x
    rw [finRotate_zpow_apply 4 x]
    fin_cases x <;> decide
  have hr4 : r 4 = π := by
    dsimp [r]
    rw [zpow_neg, hr4_pow, inv_one, one_mul, mul_one]
  refine ⟨hπ, hcdes, hr1, (circDescentCount_conj_finRotate_zpow π 1).trans hcdes,
    hr2, (circDescentCount_conj_finRotate_zpow π 2).trans hcdes,
    hr3, (circDescentCount_conj_finRotate_zpow π 3).trans hcdes,
    hr4_pow, hr4, (circDescentCount_conj_finRotate_zpow π 4).trans hcdes⟩

/-- If `(conjSwapOverlap π i).card = 0`, `π⁻¹ (strand i)` and `π⁻¹ (strandSucc i)` are
consecutive with `π⁻¹ (strand i) < π⁻¹ (strandSucc i)`, and `k` is their minimum plus `1`
(matching 1-based `min {π⁻¹(i), π⁻¹(i+1)}`), then conjugating `π` by `(finRotate n) ^ k`
satisfies `π'.circDescentCount = π'.descentCount`. -/
theorem circDescentCount_conj_finRotate_min_eq_descentCount {n : ℕ} (π : Perm (Fin n))
    (i : Fin (n - 1)) (hD : (conjSwapOverlap π i).card = 0)
    (hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)))
    (hlt : π⁻¹ (strand i) < π⁻¹ (strandSucc i)) :
    let k : ℕ := min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) + 1
    let π' : Perm (Fin n) := (finRotate n) ^ (-(k : ℤ)) * π * (finRotate n) ^ (k : ℤ)
    π'.circDescentCount = π'.descentCount := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  intro k π'
  have hlt_nat : (π⁻¹ (strand i) : ℕ) < (π⁻¹ (strandSucc i) : ℕ) := Fin.lt_def.mp hlt
  have hmin : min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) :=
    min_eq_left hlt_nat.le
  have hsucc : (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1 := by
    rcases (areConsecutiveFin_iff _ _).mp hcon with h1 | h2
    · exact h1.symm
    · omega
  have hk_eq : k = (π⁻¹ (strandSucc i) : ℕ) := by
    change min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) + 1 = (π⁻¹ (strandSucc i) : ℕ)
    rw [hmin, hsucc]
  have hk_lt : k < m + 1 := hk_eq ▸ (π⁻¹ (strandSucc i)).isLt
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_fin : (k : Fin (m + 1)) = π⁻¹ (strandSucc i) :=
    Fin.ext ((val_natCast_fin_of_lt hk_lt).trans hk_eq)
  have hkm_fin : (⟨k - 1, by omega⟩ : Fin (m + 1)) = π⁻¹ (strand i) :=
    Fin.ext (by
      change min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ)
      exact hmin)
  have hπ'0 : π' 0 = π (π⁻¹ (strandSucc i)) - (k : Fin (m + 1)) := by
    dsimp [π']
    rw [finRotate_zpow_apply, finRotate_neg_zpow_apply, zero_add, hk_fin, Perm.inv_def]
  have hπ'last : π' (Fin.last m) = π (π⁻¹ (strand i)) - (k : Fin (m + 1)) := by
    dsimp [π']
    rw [finRotate_zpow_apply, finRotate_neg_zpow_apply]
    have harg : Fin.last m + (k : Fin (m + 1)) = π⁻¹ (strand i) := by
      have hk_split : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [hk_split, fin_last_add_natCast_succ]
      exact Fin.ext ((val_natCast_fin_of_lt (by omega)).trans (congrArg Fin.val hkm_fin))
    rw [harg, Perm.inv_def]
  rw [Perm.inv_def, Equiv.apply_symm_apply] at hπ'0 hπ'last
  have hne : strand (n := m + 1) i - (k : Fin (m + 1)) ≠ Fin.last m :=
    strand_sub_ne_last_of_conjSwapOverlap_zero π i hD hk1 hk_lt (Or.inl hkm_fin)
  have hlt_last : π' (Fin.last m) < π' 0 := by
    rw [hπ'last, hπ'0, strandSucc_eq_strand_add_one, add_sub_right_comm, ← finRotate_apply]
    exact (lt_finRotate_iff_ne_last _).mpr hne
  rw [circDescentCount_eq_descentCount_add, ite_eq_right (not_lt_of_gt hlt_last), add_zero]

/-- If `(conjSwapOverlap π i).card = 0`, `π⁻¹ (strand i)` and `π⁻¹ (strandSucc i)` are
consecutive with `π⁻¹ (strandSucc i) < π⁻¹ (strand i)`, and `k` is their minimum plus `1`
(matching 1-based `min {π⁻¹(i), π⁻¹(i+1)}`), then conjugating `π` by `(finRotate n) ^ k`
satisfies `π'.circDescentCount = π'.descentCount + 1`. -/
theorem circDescentCount_conj_finRotate_min_eq_descentCount_add_one {n : ℕ} (π : Perm (Fin n))
    (i : Fin (n - 1)) (hD : (conjSwapOverlap π i).card = 0)
    (hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)))
    (hlt : π⁻¹ (strandSucc i) < π⁻¹ (strand i)) :
    let k : ℕ := min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) + 1
    let π' : Perm (Fin n) := (finRotate n) ^ (-(k : ℤ)) * π * (finRotate n) ^ (k : ℤ)
    π'.circDescentCount = π'.descentCount + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  intro k π'
  have hlt_nat : (π⁻¹ (strandSucc i) : ℕ) < (π⁻¹ (strand i) : ℕ) := Fin.lt_def.mp hlt
  have hmin : min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ) :=
    min_eq_right hlt_nat.le
  have hsucc : (π⁻¹ (strand i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ) + 1 := by
    rcases (areConsecutiveFin_iff _ _).mp hcon with h1 | h2
    · omega
    · exact h2.symm
  have hk_eq : k = (π⁻¹ (strand i) : ℕ) := by
    change min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) + 1 = (π⁻¹ (strand i) : ℕ)
    rw [hmin, hsucc]
  have hk_lt : k < m + 1 := hk_eq ▸ (π⁻¹ (strand i)).isLt
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_fin : (k : Fin (m + 1)) = π⁻¹ (strand i) :=
    Fin.ext ((val_natCast_fin_of_lt hk_lt).trans hk_eq)
  have hkm_fin : (⟨k - 1, by omega⟩ : Fin (m + 1)) = π⁻¹ (strandSucc i) :=
    Fin.ext (by
      change min (π⁻¹ (strand i) : ℕ) (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strandSucc i) : ℕ)
      exact hmin)
  have hπ'0 : π' 0 = π (π⁻¹ (strand i)) - (k : Fin (m + 1)) := by
    dsimp [π']
    rw [finRotate_zpow_apply, finRotate_neg_zpow_apply, zero_add, hk_fin, Perm.inv_def]
  have hπ'last : π' (Fin.last m) = π (π⁻¹ (strandSucc i)) - (k : Fin (m + 1)) := by
    dsimp [π']
    rw [finRotate_zpow_apply, finRotate_neg_zpow_apply]
    have harg : Fin.last m + (k : Fin (m + 1)) = π⁻¹ (strandSucc i) := by
      have hk_split : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      rw [hk_split, fin_last_add_natCast_succ]
      exact Fin.ext ((val_natCast_fin_of_lt (by omega)).trans (congrArg Fin.val hkm_fin))
    rw [harg, Perm.inv_def]
  rw [Perm.inv_def, Equiv.apply_symm_apply] at hπ'0 hπ'last
  have hne : strand (n := m + 1) i - (k : Fin (m + 1)) ≠ Fin.last m :=
    strand_sub_ne_last_of_conjSwapOverlap_zero π i hD hk1 hk_lt (Or.inr hkm_fin)
  have hlt_zero : π' 0 < π' (Fin.last m) := by
    rw [hπ'0, hπ'last, strandSucc_eq_strand_add_one, add_sub_right_comm, ← finRotate_apply]
    exact (lt_finRotate_iff_ne_last _).mpr hne
  rw [circDescentCount_eq_descentCount_add, ite_eq_left hlt_zero]

/-- Concrete `Fin 6` cyclic-rotation witness: for `π = ![1, 3, 5, 4, 2, 0]`
(1-based `[2, 4, 6, 5, 3, 1]`) and `i = 4` (1-based `i = 5`), `(conjSwapOverlap π 4).card = 0`,
`π⁻¹ (strandSucc 4) = 2 < 3 = π⁻¹ (strand 4)`, `k = 3`, `(finRotate 6) ^ (-3) * π *
(finRotate 6) ^ 3 = ![1, 5, 3, 4, 0, 2]` (`[2, 6, 4, 5, 1, 3]`) with `circDescentCount = 3 = 2 + 1`,
whereas at `k = 4` the conjugate equals `![4, 2, 3, 5, 1, 0]` with `circDescentCount = 3 =
descentCount`. -/
theorem circDescentCount_conj_finRotate_example_fin6 :
    let π : Perm (Fin 6) := ([0, 1, 3, 4, 2, 5] : List (Fin 6)).formPerm
    let k : ℕ := min (π⁻¹ (strand (n := 6) 4) : ℕ) (π⁻¹ (strandSucc (n := 6) 4) : ℕ) + 1
    let π' : Perm (Fin 6) := (finRotate 6) ^ (-(k : ℤ)) * π * (finRotate 6) ^ (k : ℤ)
    let π'' : Perm (Fin 6) := (finRotate 6) ^ (-4 : ℤ) * π * (finRotate 6) ^ (4 : ℤ)
    (∀ x : Fin 6, π x = ![1, 3, 5, 4, 2, 0] x) ∧
      (conjSwapOverlap π 4).card = 0 ∧
      AreConsecutiveFin (π⁻¹ (strand (n := 6) 4)) (π⁻¹ (strandSucc (n := 6) 4)) ∧
      π⁻¹ (strandSucc (n := 6) 4) < π⁻¹ (strand (n := 6) 4) ∧
      k = 3 ∧
      (∀ x : Fin 6, π' x = ![1, 5, 3, 4, 0, 2] x) ∧
      π'.circDescentCount = 3 ∧
      π'.descentCount = 2 ∧
      π'.circDescentCount = π'.descentCount + 1 ∧
      (∀ x : Fin 6, π'' x = ![4, 2, 3, 5, 1, 0] x) ∧
      π''.circDescentCount = 3 ∧
      π''.descentCount = 3 := by
  let π : Perm (Fin 6) := ([0, 1, 3, 4, 2, 5] : List (Fin 6)).formPerm
  let k : ℕ := min (π⁻¹ (strand (n := 6) 4) : ℕ) (π⁻¹ (strandSucc (n := 6) 4) : ℕ) + 1
  let π' : Perm (Fin 6) := (finRotate 6) ^ (-(k : ℤ)) * π * (finRotate 6) ^ (k : ℤ)
  let π'' : Perm (Fin 6) := (finRotate 6) ^ (-4 : ℤ) * π * (finRotate 6) ^ (4 : ℤ)
  have hs4 : strand (n := 6) 4 = 4 := Fin.ext (val_strand 4)
  have hs5 : strandSucc (n := 6) 4 = 5 := Fin.ext (val_strandSucc 4)
  have hπ : ∀ x : Fin 6, π x = ![1, 3, 5, 4, 2, 0] x := by decide
  have hinv4 : π⁻¹ 4 = 3 := Perm.inv_eq_iff_eq.mpr (by rw [hπ]; decide)
  have hinv5 : π⁻¹ 5 = 2 := Perm.inv_eq_iff_eq.mpr (by rw [hπ]; decide)
  have hD : (conjSwapOverlap π 4).card = 0 := by
    rw [conjSwapOverlap_def, hs4, hs5, hπ 4, hπ 5]
    decide
  have hcon : AreConsecutiveFin (π⁻¹ (strand (n := 6) 4)) (π⁻¹ (strandSucc (n := 6) 4)) := by
    rw [areConsecutiveFin_iff, hs4, hs5, hinv4, hinv5]
    decide
  have hlt : π⁻¹ (strandSucc (n := 6) 4) < π⁻¹ (strand (n := 6) 4) := by
    rw [hs4, hs5, hinv4, hinv5]
    decide
  have hk : k = 3 := by
    change min (π⁻¹ (strand (n := 6) 4) : ℕ) (π⁻¹ (strandSucc (n := 6) 4) : ℕ) + 1 = 3
    rw [hs4, hs5, hinv4, hinv5]
    decide
  have hπ' : ∀ x : Fin 6, π' x = ![1, 5, 3, 4, 0, 2] x := by
    intro x
    change ((finRotate 6) ^ (-(k : ℤ)) * π * (finRotate 6) ^ (k : ℤ)) x = ![1, 5, 3, 4, 0, 2] x
    rw [hk, finRotate_zpow_conj_apply π 3 x]
    fin_cases x <;> decide
  have hπ'' : ∀ x : Fin 6, π'' x = ![4, 2, 3, 5, 1, 0] x := by
    intro x
    change ((finRotate 6) ^ (-(4 : ℕ) : ℤ) * π * (finRotate 6) ^ ((4 : ℕ) : ℤ)) x =
      ![4, 2, 3, 5, 1, 0] x
    rw [finRotate_zpow_conj_apply π 4 x]
    fin_cases x <;> decide
  have hπ'_des : π'.descentCount = 2 := by
    rw [descentCount_succ_eq_card_filter]
    simp only [hπ']
    decide
  have hπ'_cdes : π'.circDescentCount = 3 := by
    rw [circDescentCount_conj_finRotate_min_eq_descentCount_add_one π 4 hD hcon hlt, hπ'_des]
  have hπ''_des : π''.descentCount = 3 := by
    rw [descentCount_succ_eq_card_filter]
    simp only [hπ'']
    decide
  have hπ''_cdes : π''.circDescentCount = 3 := by
    rw [circDescentCount_eq_descentCount_add, hπ''_des]
    simp only [hπ'']
    decide
  exact ⟨hπ, hD, hcon, hlt, hk, hπ', hπ'_cdes, hπ'_des,
    circDescentCount_conj_finRotate_min_eq_descentCount_add_one π 4 hD hcon hlt,
    hπ'', hπ''_cdes, hπ''_des⟩

end CyclicRotation

end Papers.arxiv_2505_22828
