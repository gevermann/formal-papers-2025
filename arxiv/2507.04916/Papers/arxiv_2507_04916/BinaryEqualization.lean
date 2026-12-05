module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Koji Nuida, "Cyclic
   Equalizability of Words and Its Application to Card-Based Cryptography", arXiv:2507.04916
   (v1), https://arxiv.org/abs/2507.04916v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04916.Words
public import PaperLib.Combinatorics.Words.CyclicEqualizability

/-!
# Cyclic Equalizability of Two Binary Words

This module formalizes Section 4 of Kazumasa Shinagawa and Koji Nuida,
*Cyclic Equalizability of Words and Its Application to Card-Based Cryptography*
(`arXiv:2507.04916v1`), proving Theorem 4.1 via the paper's constructive slot-equalization
algorithm on alternating admissible word pairs, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_04916.slotBit`, `Papers.arxiv_2507_04916.admissibleWord1`,
  `Papers.arxiv_2507_04916.admissibleWord2`, `Papers.arxiv_2507_04916.EqualSlotWeight`:
  alternating admissible pairs of binary words and equal alternating slot weight.
- `Papers.arxiv_2507_04916.admissible_simDeltaInsert_of_le`:
  monotonicity of admissible word pairs under simultaneous `{0, 1}`-insertions.
- `Papers.arxiv_2507_04916.ConsistentAt`, `Papers.arxiv_2507_04916.ConsistentUpTo`,
  `Papers.arxiv_2507_04916.consistentAt_all_of_consistentUpTo`,
  `Papers.arxiv_2507_04916.admissible_isRotated_of_consistentAt_all`:
  slot consistency, automatic closure of the last two slots, and cyclic equality from full
  consistency.
- `Papers.arxiv_2507_04916.equalizeInit`, `Papers.arxiv_2507_04916.equalizeStep`,
  `Papers.arxiv_2507_04916.equalizeSlotsAux`, `Papers.arxiv_2507_04916.equalizeSlots`,
  `Papers.arxiv_2507_04916.admissible_cyclicallyEqualizable_of_equalSlotWeight`:
  the recursive constructive insertion algorithm establishing cyclic equalizability of admissible
  pairs.
- `Papers.arxiv_2507_04916.two_binary_words_cyclicallyEqualizableList_iff`,
  `Papers.arxiv_2507_04916.two_binary_words_cyclicallyEqualizable_iff`,
  `Papers.arxiv_2507_04916.two_binary_words_true_cyclicallyEqualizable_iff`:
  Hamming-weight characterization of cyclic equalizability for two equal-length binary words.

## Source correspondence

Formalizes Section 4 of `arXiv:2507.04916v1`:
- Alternating admissible pairs, slot consistency, closure of slots `2N - 2` and `2N - 1`, and the
  recursive slot-equalization algorithm (`equalizeInit`, `equalizeStep`, `equalizeSlots`).
- Reduction from arbitrary equal-length binary words via simultaneous deletion of matching columns
  and cyclic shift to alternating run-length form (`two_binary_words_cyclicallyEqualizableList_iff`,
  `two_binary_words_cyclicallyEqualizable_iff`).
- Stronger `{true}`-equalizability equivalence (`two_binary_words_true_cyclicallyEqualizable_iff`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04916

open List

/-! ### Alternating admissible pairs -/

section AdmissiblePairs

/-- Alternating bit associated with slot index `i`: `true` (`1`) for even `i`, `false` (`0`) for
odd `i`. -/
@[expose] def slotBit (i : ℕ) : Bool := decide (i % 2 = 0)

private lemma slotBit_add_one (i : ℕ) : slotBit (i + 1) = !(slotBit i) := by
  simp only [slotBit]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Nat.add_mod, h]

private lemma slotBit_add_two (i : ℕ) : slotBit (i + 2) = slotBit i := by
  simp only [slotBit, Nat.add_mod_right]

private lemma slotBit_mod_two_mul {N : ℕ} (i : ℕ) : slotBit (i % (2 * N)) = slotBit i := by
  simp only [slotBit]
  rw [Nat.mod_mod_of_dvd i ⟨N, rfl⟩]

/-- First word `w'₁` of an alternating admissible pair with insertion counts `ν` and base run
lengths `μ`. -/
@[expose] def admissibleWord1 {N : ℕ} (ν μ : Fin (2 * N) → ℕ) : List Bool :=
  (List.finRange (2 * N)).flatMap fun i ↦
    List.replicate (ν i) (slotBit i.1) ++ List.replicate (μ i) (slotBit i.1)

/-- Second word `w'₂` of an alternating admissible pair with insertion counts `ν` and base run
lengths `μ`. -/
@[expose] def admissibleWord2 {N : ℕ} (ν μ : Fin (2 * N) → ℕ) : List Bool :=
  (List.finRange (2 * N)).flatMap fun i ↦
    List.replicate (ν i) (slotBit i.1) ++ List.replicate (μ i) (!(slotBit i.1))

/-- Balance condition asserting that the sum of even-indexed slot lengths equals the sum of
odd-indexed slot lengths. -/
def EqualSlotWeight {N : ℕ} (μ : Fin (2 * N) → ℕ) : Prop :=
  (∑ r : Fin N, μ ⟨2 * r.1, by omega⟩) = ∑ r : Fin N, μ ⟨2 * r.1 + 1, by omega⟩

/-- Characterization of `EqualSlotWeight`. -/
@[simp]
lemma equalSlotWeight_iff {N : ℕ} (μ : Fin (2 * N) → ℕ) :
    EqualSlotWeight μ ↔
      (∑ r : Fin N, μ ⟨2 * r.1, by omega⟩) = ∑ r : Fin N, μ ⟨2 * r.1 + 1, by omega⟩ :=
  Iff.rfl

private lemma isSimInsert_prepend_pair {α : Type*} (p : List α) {x₁ x₂ : List α}
    (hlen : x₁.length = x₂.length) :
    List.IsSimInsert (Set.univ : Set α) ![x₁, x₂] ![p ++ x₁, p ++ x₂] := by
  have hp : List.IsSimInsert (Set.univ : Set α) ![[], []] ![p, p] := by
    rw [List.isSimInsert_iff]
    refine ⟨0, fun _ ↦ Fin.elim0, fun _ ↦ p, fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> simp [List.insertAtGaps_zero]
  have hx : List.IsSimInsert (Set.univ : Set α) ![x₁, x₂] ![x₁, x₂] :=
    List.IsSimInsert.refl_of_length_eq Set.univ fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hlen]
  have h := hp.append hx
  convert h using 1 <;> (funext i; fin_cases i <;> rfl)

private lemma isSimInsert_flatMap_pair {ι α : Type*} {Δ : Set α} (L : List ι)
    (f₁ f₂ g₁ g₂ : ι → List α)
    (h : ∀ x ∈ L, List.IsSimInsert Δ ![f₁ x, f₂ x] ![g₁ x, g₂ x]) :
    List.IsSimInsert Δ ![L.flatMap f₁, L.flatMap f₂] ![L.flatMap g₁, L.flatMap g₂] := by
  induction L with
  | nil =>
    exact List.IsSimInsert.refl_of_length_eq Δ fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have happ := hx.append hxs
    convert happ using 1 <;> (funext i; fin_cases i <;> simp)

/-- Increasing the insertion counts `ν ≤ ν'` in an alternating admissible pair corresponds to a
simultaneous `{0, 1}`-insertion. -/
lemma admissible_simDeltaInsert_of_le {N : ℕ} {ν ν' μ : Fin (2 * N) → ℕ}
    (hle : ∀ i, ν i ≤ ν' i) :
    SimDeltaInsert (Set.univ : Set Bool)
      ![admissibleWord1 ν μ, admissibleWord2 ν μ]
      ![admissibleWord1 ν' μ, admissibleWord2 ν' μ] := by
  rw [simDeltaInsert_def]
  refine isSimInsert_flatMap_pair _ _ _ _ _ fun i _ ↦ ?_
  have hsub : ν' i - ν i + ν i = ν' i := Nat.sub_add_cancel (hle i)
  have hlen : (List.replicate (ν i) (slotBit i.1) ++ List.replicate (μ i) (slotBit i.1)).length =
      (List.replicate (ν i) (slotBit i.1) ++ List.replicate (μ i) (!(slotBit i.1))).length := by
    simp
  have hpre := isSimInsert_prepend_pair (List.replicate (ν' i - ν i) (slotBit i.1)) hlen
  have h1 : List.replicate (ν' i - ν i) (slotBit i.1) ++
      (List.replicate (ν i) (slotBit i.1) ++ List.replicate (μ i) (slotBit i.1)) =
      List.replicate (ν' i) (slotBit i.1) ++ List.replicate (μ i) (slotBit i.1) := by
    rw [← List.append_assoc, ← List.replicate_add, hsub]
  have h2 : List.replicate (ν' i - ν i) (slotBit i.1) ++
      (List.replicate (ν i) (slotBit i.1) ++ List.replicate (μ i) (!(slotBit i.1))) =
      List.replicate (ν' i) (slotBit i.1) ++ List.replicate (μ i) (!(slotBit i.1)) := by
    rw [← List.append_assoc, ← List.replicate_add, hsub]
  rw [h1, h2] at hpre
  exact hpre

end AdmissiblePairs

/-! ### Slot consistency and cyclic equality -/

section SlotConsistency

/-- Consistency equation at slot `i`:
$\nu_i + \mu_i = \mu_{(i+1) \bmod 2N} + \nu_{(i+2) \bmod 2N}$. -/
def ConsistentAt {N : ℕ} (hN : 0 < N) (ν μ : Fin (2 * N) → ℕ) (i : Fin (2 * N)) : Prop :=
  ν i + μ i =
    μ ⟨(i.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ +
      ν ⟨(i.1 + 2) % (2 * N), Nat.mod_lt _ (by omega)⟩

/-- Characterization of `ConsistentAt`. -/
@[simp]
lemma consistentAt_iff {N : ℕ} (hN : 0 < N) (ν μ : Fin (2 * N) → ℕ) (i : Fin (2 * N)) :
    ConsistentAt hN ν μ i ↔
      ν i + μ i =
        μ ⟨(i.1 + 1) % (2 * N), Nat.mod_lt _ (by omega)⟩ +
          ν ⟨(i.1 + 2) % (2 * N), Nat.mod_lt _ (by omega)⟩ :=
  Iff.rfl

/-- Consistency of an admissible pair up through slot `j`. -/
def ConsistentUpTo {N : ℕ} (hN : 0 < N) (ν μ : Fin (2 * N) → ℕ) (j : ℕ) : Prop :=
  ∀ i : Fin (2 * N), i.1 ≤ j → ConsistentAt hN ν μ i

/-- Characterization of `ConsistentUpTo`. -/
@[simp]
lemma consistentUpTo_iff {N : ℕ} (hN : 0 < N) (ν μ : Fin (2 * N) → ℕ) (j : ℕ) :
    ConsistentUpTo hN ν μ j ↔ ∀ i : Fin (2 * N), i.1 ≤ j → ConsistentAt hN ν μ i :=
  Iff.rfl

private lemma even_telescope {m : ℕ} (hm : 1 ≤ m) {ν μ : Fin (2 * (m + 1)) → ℕ}
    (hcons : ConsistentUpTo (by omega) ν μ (2 * (m + 1) - 3)) :
    ∀ k (hk : k ≤ m),
      ν ⟨0, by omega⟩ + ∑ r : Fin k, μ ⟨2 * r.1, by omega⟩ =
        (∑ r : Fin k, μ ⟨2 * r.1 + 1, by omega⟩) + ν ⟨2 * k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hc := (consistentAt_iff ..).mp (hcons ⟨2 * k, by omega⟩ (by dsimp only; omega))
    have hm1 : (2 * k + 1) % (2 * (m + 1)) = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (2 * k + 2) % (2 * (m + 1)) = 2 * (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hc' : ν ⟨2 * k, by omega⟩ + μ ⟨2 * k, by omega⟩ =
        μ ⟨2 * k + 1, by omega⟩ + ν ⟨2 * (k + 1), by omega⟩ := by
      simpa only [hm1, hm2] using hc
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma odd_telescope {m : ℕ} (hm : 1 ≤ m) {ν μ : Fin (2 * (m + 1)) → ℕ}
    (hcons : ConsistentUpTo (by omega) ν μ (2 * (m + 1) - 3)) :
    ∀ k (hk : k ≤ m),
      ν ⟨1, by omega⟩ + ∑ r : Fin k, μ ⟨2 * r.1 + 1, by omega⟩ =
        (∑ r : Fin k, μ ⟨2 * (r.1 + 1), by omega⟩) + ν ⟨2 * k + 1, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hih := ih (by omega)
    have hc := (consistentAt_iff ..).mp (hcons ⟨2 * k + 1, by omega⟩ (by dsimp only; omega))
    have hm1 : (2 * k + 1 + 1) % (2 * (m + 1)) = 2 * (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hm2 : (2 * k + 1 + 2) % (2 * (m + 1)) = 2 * (k + 1) + 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hc' : ν ⟨2 * k + 1, by omega⟩ + μ ⟨2 * k + 1, by omega⟩ =
        μ ⟨2 * (k + 1), by omega⟩ + ν ⟨2 * (k + 1) + 1, by omega⟩ := by
      simpa only [hm1, hm2] using hc
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Consistency up to slot `2N - 3` together with equal alternating slot weight automatically
implies consistency at all `2N` slots. -/
theorem consistentAt_all_of_consistentUpTo {N : ℕ} (hN : 2 ≤ N) {ν μ : Fin (2 * N) → ℕ}
    (hwt : EqualSlotWeight μ) (hcons : ConsistentUpTo (by omega) ν μ (2 * N - 3)) :
    ∀ i : Fin (2 * N), ConsistentAt (by omega) ν μ i := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hwt' := (equalSlotWeight_iff μ).mp hwt
  have hL_cast : (∑ r : Fin (m + 1), μ ⟨2 * r.1, by omega⟩) =
      (∑ r : Fin m, μ ⟨2 * r.1, by omega⟩) + μ ⟨2 * m, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hR_cast : (∑ r : Fin (m + 1), μ ⟨2 * r.1 + 1, by omega⟩) =
      (∑ r : Fin m, μ ⟨2 * r.1 + 1, by omega⟩) + μ ⟨2 * m + 1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hL_succ : (∑ r : Fin (m + 1), μ ⟨2 * r.1, by omega⟩) =
      μ ⟨0, by omega⟩ + ∑ r : Fin m, μ ⟨2 * (r.1 + 1), by omega⟩ := by
    rw [Fin.sum_univ_succ]; rfl
  intro ⟨k, hk⟩
  by_cases hle : k ≤ 2 * (m + 1) - 3
  · exact hcons ⟨k, hk⟩ hle
  · by_cases hk2 : k = 2 * m
    · subst hk2
      have htel := even_telescope hm hcons m le_rfl
      rw [consistentAt_iff]
      have hm1 : (2 * m + 1) % (2 * (m + 1)) = 2 * m + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (2 * m + 2) % (2 * (m + 1)) = 0 := by
        have : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [this, Nat.mod_self]
      simp only [hm1, hm2]
      omega
    · have hk3 : k = 2 * m + 1 := by omega
      subst hk3
      have htel := odd_telescope hm hcons m le_rfl
      rw [consistentAt_iff]
      have hm1 : (2 * m + 1 + 1) % (2 * (m + 1)) = 0 := by
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this, Nat.mod_self]
      have hm2 : (2 * m + 1 + 2) % (2 * (m + 1)) = 1 := by
        have : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
        rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hm1, hm2]
      omega

private lemma flatMap_range_regroup {α : Type*} (A B : ℕ → List α) :
    ∀ k : ℕ,
      ((List.range k).flatMap fun i ↦ A i ++ B i) ++ A k =
        A 0 ++ (List.range k).flatMap fun i ↦ B i ++ A (i + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have h1 : ((List.range k).flatMap (fun i ↦ A i ++ B i) ++ (A k ++ B k)) ++ A (k + 1) =
        (((List.range k).flatMap (fun i ↦ A i ++ B i)) ++ A k) ++ (B k ++ A (k + 1)) := by
      simp [List.append_assoc]
    rw [h1, ih, List.append_assoc]

private lemma flatMap_finRange_eq_range {α : Type*} {m : ℕ} (f : Fin m → List α)
    (g : ℕ → List α) (hfg : ∀ i : Fin m, f i = g i.1) :
    (List.finRange m).flatMap f = (List.range m).flatMap g := by
  have h : List.range m = (List.finRange m).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  rw [h, List.flatMap_map]
  refine List.flatMap_congr fun i _ ↦ ?_
  exact hfg i

private lemma flatMap_finRange_regroup_isRotated {α : Type*} {m : ℕ} (hm : 0 < m)
    (A B : Fin m → List α) :
    (List.finRange m).flatMap (fun i ↦ A i ++ B i) ~r
      (List.finRange m).flatMap (fun i ↦ B i ++ A ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  let A' : ℕ → List α := fun k ↦ A ⟨k % m, Nat.mod_lt _ hm⟩
  let B' : ℕ → List α := fun k ↦ B ⟨k % m, Nat.mod_lt _ hm⟩
  rw [flatMap_finRange_eq_range _ (fun k ↦ A' k ++ B' k) (fun i ↦ by
        simp [A', B', Nat.mod_eq_of_lt i.2]),
      flatMap_finRange_eq_range _ (fun k ↦ B' k ++ A' (k + 1)) (fun i ↦ by
        simp [A', B', Nat.mod_eq_of_lt i.2])]
  have hm1 : m - 1 + 1 = m := by omega
  have hreg := flatMap_range_regroup A' B' (m - 1)
  have hA'm : A' m = A' 0 := by simp [A']
  have hX : (List.range m).flatMap (fun k ↦ A' k ++ B' k) =
      A' 0 ++ (((List.range (m - 1)).flatMap fun k ↦ B' k ++ A' (k + 1)) ++ B' (m - 1)) := by
    conv_lhs => rw [← hm1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [← List.append_assoc, hreg, List.append_assoc]
  have hY : (List.range m).flatMap (fun k ↦ B' k ++ A' (k + 1)) =
      (((List.range (m - 1)).flatMap fun k ↦ B' k ++ A' (k + 1)) ++ B' (m - 1)) ++ A' 0 := by
    conv_lhs => rw [← hm1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hm1, hA'm, List.append_assoc]
  rw [hX, hY]
  exact List.isRotated_append

private lemma finRange_rotate_one {m : ℕ} (hm : 0 < m) :
    (List.finRange m).rotate 1 =
      (List.finRange m).map (fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    exact Fin.ext (by simp)

/-- Full slot consistency implies that the two words of an alternating admissible pair are
cyclically equal. -/
theorem admissible_isRotated_of_consistentAt_all {N : ℕ} (hN : 0 < N) {ν μ : Fin (2 * N) → ℕ}
    (hall : ∀ i : Fin (2 * N), ConsistentAt hN ν μ i) :
    admissibleWord1 ν μ ~r admissibleWord2 ν μ := by
  have hm : 0 < 2 * N := by omega
  let A : Fin (2 * N) → List Bool := fun i ↦ List.replicate (ν i) (slotBit i.1)
  let B : Fin (2 * N) → List Bool := fun i ↦ List.replicate (μ i) (!(slotBit i.1))
  let C : Fin (2 * N) → List Bool := fun i ↦ B i ++ A ⟨(i.1 + 1) % (2 * N), Nat.mod_lt _ hm⟩
  have h1 : admissibleWord2 ν μ ~r (List.finRange (2 * N)).flatMap C :=
    flatMap_finRange_regroup_isRotated hm A B
  have h2 : (List.finRange (2 * N)).flatMap C ~r ((List.finRange (2 * N)).rotate 1).flatMap C :=
    List.IsRotated.flatMap ⟨1, rfl⟩ C
  have h3 : ((List.finRange (2 * N)).rotate 1).flatMap C = admissibleWord1 ν μ := by
    rw [finRange_rotate_one hm, List.flatMap_map]
    refine List.flatMap_congr fun i _ ↦ ?_
    have hc := (consistentAt_iff hN ν μ i).mp (hall i)
    have hbit1 : (!slotBit ((i.1 + 1) % (2 * N))) = slotBit i.1 := by
      rw [slotBit_mod_two_mul, slotBit_add_one, Bool.not_not]
    have hbit2 : slotBit (((i.1 + 1) % (2 * N) + 1) % (2 * N)) = slotBit i.1 := by
      rw [slotBit_mod_two_mul, slotBit_add_one, slotBit_mod_two_mul, slotBit_add_one,
        Bool.not_not]
    have hfin : (⟨((i.1 + 1) % (2 * N) + 1) % (2 * N), Nat.mod_lt _ hm⟩ : Fin (2 * N)) =
        ⟨(i.1 + 2) % (2 * N), Nat.mod_lt _ hm⟩ := by
      apply Fin.ext
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    dsimp only [Function.comp_apply, C, B, A]
    rw [hbit1, hbit2, hfin, ← List.replicate_add, ← List.replicate_add, hc]
  rw [← h3]
  exact (h1.trans h2).symm

end SlotConsistency

/-! ### Recursive constructive slot-equalization algorithm -/

section EqualizeAlgorithm

/-- Initial insertion counts establishing consistency at slot `0`. -/
@[expose] def equalizeInit {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ) : Fin (2 * N) → ℕ :=
  fun i ↦
    if i.1 = 2 then μ ⟨0, by omega⟩ - μ ⟨1, by omega⟩
    else if i.1 = 0 then μ ⟨1, by omega⟩ - μ ⟨0, by omega⟩
    else 0

/-- Single recursive equalization step advancing slot consistency from `j - 1` to `j`. -/
@[expose] def equalizeStep {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ)
    (j : ℕ) (hj : j + 2 < 2 * N) (ν : Fin (2 * N) → ℕ) : Fin (2 * N) → ℕ :=
  let lhs := ν ⟨j, by have := hN; omega⟩ + μ ⟨j, by omega⟩
  let rhs := μ ⟨j + 1, by omega⟩ + ν ⟨j + 2, by omega⟩
  fun i ↦
    if rhs ≤ lhs then
      if i.1 = j + 2 then ν i + (lhs - rhs) else ν i
    else
      if i.1 ≤ j ∧ i.1 % 2 = j % 2 then ν i + (rhs - lhs) else ν i

/-- Auxiliary recursion computing the insertion vector consistent up through slot `j`. -/
@[expose] def equalizeSlotsAux {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ) :
    (j : ℕ) → j + 2 < 2 * N → (Fin (2 * N) → ℕ)
  | 0, _ => equalizeInit hN μ
  | j + 1, hj => equalizeStep hN μ (j + 1) hj (equalizeSlotsAux hN μ j (by omega))

/-- Final insertion vector computed by the recursive algorithm, consistent up to slot `2N - 3`. -/
@[expose] def equalizeSlots {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ) : Fin (2 * N) → ℕ :=
  equalizeSlotsAux hN μ (2 * N - 3) (by omega)

/-- The initial insertion counts `equalizeInit hN μ` satisfy consistency up to slot `0`. -/
theorem equalizeInit_consistentUpTo_zero {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ) :
    ConsistentUpTo (by omega) (equalizeInit hN μ) μ 0 := by
  intro ⟨k, hk⟩ hle
  dsimp only at hle
  have hk0 : k = 0 := by omega
  subst hk0
  rw [consistentAt_iff]
  have hm1 : (0 + 1) % (2 * N) = 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (0 + 2) % (2 * N) = 2 := Nat.mod_eq_of_lt (by omega)
  simp only [hm1, hm2, equalizeInit, OfNat.zero_ne_ofNat, ↓reduceIte]
  omega

/-- Each step `equalizeStep` only increases the insertion counts. -/
lemma equalizeStep_le {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ)
    (j : ℕ) (hj : j + 2 < 2 * N) (ν : Fin (2 * N) → ℕ) :
    ∀ i, ν i ≤ equalizeStep hN μ j hj ν i := by
  intro i
  dsimp only [equalizeStep]
  split_ifs <;> omega

/-- Each recursive step preserves prior consistency and establishes consistency at slot `j`. -/
theorem equalizeStep_consistentUpTo {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ)
    (j : ℕ) (hj : j + 2 < 2 * N) (hj1 : 1 ≤ j) {ν : Fin (2 * N) → ℕ}
    (hprev : ConsistentUpTo (by omega) ν μ (j - 1)) :
    ConsistentUpTo (by omega) (equalizeStep hN μ j hj ν) μ j := by
  intro ⟨k, hk⟩ hle
  dsimp only at hle
  rw [consistentAt_iff]
  have hm1 : (k + 1) % (2 * N) = k + 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (k + 2) % (2 * N) = k + 2 := Nat.mod_eq_of_lt (by omega)
  simp only [hm1, hm2, equalizeStep]
  by_cases hkj : k = j
  · subst hkj
    split_ifs <;> omega
  · have hc := (consistentAt_iff ..).mp (hprev ⟨k, hk⟩ (by dsimp only; omega))
    have hc' : ν ⟨k, hk⟩ + μ ⟨k, hk⟩ = μ ⟨k + 1, by omega⟩ + ν ⟨k + 2, by omega⟩ := by
      simpa only [hm1, hm2] using hc
    split_ifs <;> omega

private lemma equalizeSlotsAux_consistentUpTo {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ) :
    ∀ (j : ℕ) (hj : j + 2 < 2 * N),
      ConsistentUpTo (by omega) (equalizeSlotsAux hN μ j hj) μ j := by
  intro j
  induction j with
  | zero => intro _; exact equalizeInit_consistentUpTo_zero hN μ
  | succ j ih => intro hj; exact equalizeStep_consistentUpTo hN μ (j + 1) hj (by omega) (ih _)

/-- The insertion counts returned by `equalizeSlots hN μ` satisfy consistency up to slot
`2N - 3`. -/
theorem equalizeSlots_consistentUpTo {N : ℕ} (hN : 2 ≤ N) (μ : Fin (2 * N) → ℕ) :
    ConsistentUpTo (by omega) (equalizeSlots hN μ) μ (2 * N - 3) :=
  equalizeSlotsAux_consistentUpTo hN μ (2 * N - 3) (by omega)

/-- Any balanced alternating pair `(admissibleWord1 0 μ, admissibleWord2 0 μ)` with `N ≥ 1` is
`{0, 1}`-cyclically equalizable. -/
theorem admissible_cyclicallyEqualizable_of_equalSlotWeight {N : ℕ} (hN : 1 ≤ N)
    {μ : Fin (2 * N) → ℕ} (hwt : EqualSlotWeight μ) :
    CyclicallyEqualizable (Set.univ : Set Bool)
      ![admissibleWord1 (fun _ ↦ 0) μ, admissibleWord2 (fun _ ↦ 0) μ] := by
  by_cases hN2 : 2 ≤ N
  · let ν := equalizeSlots hN2 μ
    have hsim := admissible_simDeltaInsert_of_le (ν := fun _ ↦ 0) (ν' := ν) (μ := μ)
      (fun _ ↦ Nat.zero_le _)
    have hall := consistentAt_all_of_consistentUpTo hN2 hwt (equalizeSlots_consistentUpTo hN2 μ)
    have hrot := admissible_isRotated_of_consistentAt_all (by omega) hall
    rw [cyclicallyEqualizable_iff]
    refine ⟨![admissibleWord1 ν μ, admissibleWord2 ν μ], hsim, ?_⟩
    rw [List.isCyclicallyEqual_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact List.IsRotated.refl _
    · exact hrot
    · exact hrot.symm
    · exact List.IsRotated.refl _
  · have hN1 : N = 1 := by omega
    subst hN1
    have hμ : μ ⟨0, by omega⟩ = μ ⟨1, by omega⟩ := by
      simpa [equalSlotWeight_iff] using hwt
    have hall : ∀ i : Fin (2 * 1), ConsistentAt (by omega) (fun _ ↦ 0) μ i := by
      intro i
      rw [consistentAt_iff]
      fin_cases i
      · simpa using hμ
      · simpa using hμ.symm
    have hrot := admissible_isRotated_of_consistentAt_all (by omega) hall
    rw [cyclicallyEqualizable_def]
    apply List.IsCyclicallyEqualizable.of_isCyclicallyEqual Set.univ
    rw [List.isCyclicallyEqual_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact List.IsRotated.refl _
    · exact hrot
    · exact hrot.symm
    · exact List.IsRotated.refl _

end EqualizeAlgorithm

/-! ### Reduction and Theorem 4.1 -/

section TwoBinaryWords

private def stripMatchingCols : List Bool → List Bool → List Bool × List Bool
  | a :: as, b :: bs =>
    let p := stripMatchingCols as bs
    if a = b then p else (a :: p.1, b :: p.2)
  | _, _ => ([], [])

private lemma stripMatchingCols_snd :
    ∀ {w₁ w₂ : List Bool}, w₁.length = w₂.length →
      (stripMatchingCols w₁ w₂).2 = (stripMatchingCols w₁ w₂).1.map (!·) := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ hlen; cases w₂ with | nil => rfl | cons _ _ => simp at hlen
  | cons a as ih =>
    intro w₂ hlen
    cases w₂ with
    | nil => simp at hlen
    | cons b bs =>
      have htail := ih (by simpa using hlen)
      simp only [stripMatchingCols]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; exact htail
      · simp only [hab, ↓reduceIte, List.map_cons]
        have hba : b = !a := by cases a <;> cases b <;> simp_all
        rw [hba, htail]

private lemma stripMatchingCols_simDeltaInsert :
    ∀ {w₁ w₂ : List Bool}, w₁.length = w₂.length →
      SimDeltaInsert (Set.univ : Set Bool)
        ![(stripMatchingCols w₁ w₂).1, (stripMatchingCols w₁ w₂).2] ![w₁, w₂] := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ hlen
    cases w₂ with
    | nil =>
      rw [simDeltaInsert_def]
      exact List.IsSimInsert.refl_of_length_eq Set.univ fun i j ↦ by
        fin_cases i <;> fin_cases j <;> rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro w₂ hlen
    cases w₂ with
    | nil => simp at hlen
    | cons b bs =>
      have htail := ih (by simpa using hlen)
      rw [simDeltaInsert_def] at htail ⊢
      simp only [stripMatchingCols]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hhead : List.IsSimInsert (Set.univ : Set Bool) ![[], []] ![[a], [a]] := by
          rw [List.isSimInsert_iff]
          refine ⟨0, fun _ ↦ Fin.elim0, fun _ ↦ [a], fun _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
          · intro i; fin_cases i <;> rfl
          · intro i; fin_cases i <;> simp [List.insertAtGaps_zero]
        have happ := hhead.append htail
        convert happ using 1 <;> (funext i; fin_cases i <;> rfl)
      · simp only [hab, ↓reduceIte]
        have hhead : List.IsSimInsert (Set.univ : Set Bool) ![[a], [b]] ![[a], [b]] :=
          List.IsSimInsert.refl_of_length_eq Set.univ fun i j ↦ by
            fin_cases i <;> fin_cases j <;> rfl
        have happ := hhead.append htail
        convert happ using 1 <;> (funext i; fin_cases i <;> rfl)

private lemma stripMatchingCols_count_balance :
    ∀ {w₁ w₂ : List Bool}, w₁.length = w₂.length →
      w₁.count true + (stripMatchingCols w₁ w₂).1.count false =
        w₂.count true + (stripMatchingCols w₁ w₂).1.count true := by
  intro w₁
  induction w₁ with
  | nil => intro w₂ hlen; cases w₂ with | nil => simp [stripMatchingCols] | cons _ _ => simp at hlen
  | cons a as ih =>
    intro w₂ hlen
    cases w₂ with
    | nil => simp at hlen
    | cons b bs =>
      have htail := ih (by simpa using hlen)
      simp only [stripMatchingCols]
      cases a <;> cases b <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        List.count_cons, beq_self_eq_true, beq_iff_eq] <;> omega

private lemma exists_rotate_true_false {d : List Bool} (hne : d ≠ [])
    (hbal : d.count true = d.count false) :
    ∃ k : ℕ, (d.rotate k).head? = some true ∧ (d.rotate k).getLast? = some false := by
  have hlen : 0 < d.length := List.length_pos_of_ne_nil hne
  have htrue_mem : true ∈ d := by
    by_contra hnt
    have hnf : false ∉ d := List.count_eq_zero.mp (by rw [← hbal]; exact List.count_eq_zero.mpr hnt)
    cases d with
    | nil => exact hne rfl
    | cons b bs =>
      cases b
      · exact hnf (List.mem_cons_self ..)
      · exact hnt (List.mem_cons_self ..)
  have hfalse_mem : false ∈ d := by
    by_contra hnf
    exact List.count_eq_zero.mp (by rw [hbal]; exact List.count_eq_zero.mpr hnf) htrue_mem
  have htrans : ∃ i : ℕ, ∃ hi : i < d.length,
      d[i] = false ∧ d[(i + 1) % d.length]'(Nat.mod_lt _ hlen) = true := by
    by_contra hall
    push Not at hall
    rcases List.getElem_of_mem hfalse_mem with ⟨j, hj, hdj⟩
    have hstep : ∀ t : ℕ, d[(j + t) % d.length]'(Nat.mod_lt _ hlen) = false := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hj] using hdj
      | succ t ih =>
        have hnot := hall ((j + t) % d.length) (Nat.mod_lt _ hlen) ih
        have hidx : ((j + t) % d.length + 1) % d.length = (j + (t + 1)) % d.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hne_true : d[(j + (t + 1)) % d.length]'(Nat.mod_lt _ hlen) ≠ true := by
          simpa only [hidx] using hnot
        cases hb : d[(j + (t + 1)) % d.length]'(Nat.mod_lt _ hlen)
        · rfl
        · exact (hne_true hb).elim
    rcases List.getElem_of_mem htrue_mem with ⟨m, hm, hdm⟩
    let t := (m + d.length - j) % d.length
    have hjt : (j + t) % d.length = m := by
      have : j + (m + d.length - j) = m + d.length := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have hf := hstep t
    simp only [hjt] at hf
    rw [hdm] at hf
    exact Bool.noConfusion hf
  rcases htrans with ⟨i, hi, hdi, hdi1⟩
  refine ⟨(i + 1) % d.length, ?_, ?_⟩
  · have hpos : 0 < (d.rotate ((i + 1) % d.length)).length := by simpa using hlen
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    congr 1
    simp only [List.getElem_rotate, zero_add, Nat.mod_mod]
    exact hdi1
  · have hpos : 0 < (d.rotate ((i + 1) % d.length)).length := by simpa using hlen
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega :
      (d.rotate ((i + 1) % d.length)).length - 1 < (d.rotate ((i + 1) % d.length)).length)]
    congr 1
    simp only [List.getElem_rotate, List.length_rotate]
    have hidx : (d.length - 1 + (i + 1) % d.length) % d.length = i := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : d.length - 1 + (i + 1) = i + d.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simpa only [hidx] using hdi

private lemma mem_takeWhile_of_mem {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.takeWhile_cons] at hx
    cases hp : p a
    · simp [hp] at hx
    · simp only [hp, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hp
      · exact ih hx'

private lemma admissibleWord1_zero_cons {N : ℕ} (a b : ℕ) (μ' : Fin (2 * N) → ℕ) :
    let μ : Fin (2 * (N + 1)) → ℕ := fun i ↦
      if h0 : i.1 = 0 then a else if h1 : i.1 = 1 then b else μ' ⟨i.1 - 2, by omega⟩
    admissibleWord1 (fun _ ↦ 0) μ =
      List.replicate a true ++ List.replicate b false ++ admissibleWord1 (fun _ ↦ 0) μ' := by
  intro μ
  have hfin : List.finRange (2 * (N + 1)) =
      ⟨0, by omega⟩ :: ⟨1, by omega⟩ ::
        (List.finRange (2 * N)).map (fun i ↦ ⟨i.1 + 2, by omega⟩) := by
    apply List.ext_getElem
    · simp; omega
    · intro k _ _
      rcases k with _ | _ | k <;> simp
  simp only [admissibleWord1, hfin, List.flatMap_cons, List.flatMap_map, List.replicate_zero,
    List.nil_append]
  have h0 : slotBit 0 = true := rfl
  have h1 : slotBit 1 = false := rfl
  rw [h0, h1, List.append_assoc]
  congr 2
  refine List.flatMap_congr fun i _ ↦ ?_
  have hne0 : i.1 + 2 ≠ 0 := by omega
  have hne1 : i.1 + 2 ≠ 1 := by omega
  simp only [μ, hne0, hne1, ↓reduceDIte, slotBit_add_two]
  congr 1

private lemma exists_admissible_decomp :
    ∀ (m : ℕ) (r : List Bool), r.length ≤ m →
      r.head? = some true → r.getLast? = some false →
      ∃ (N : ℕ) (_ : 1 ≤ N) (μ : Fin (2 * N) → ℕ),
        (∀ i, 1 ≤ μ i) ∧ r = admissibleWord1 (fun _ ↦ 0) μ := by
  intro m
  induction m with
  | zero =>
    intro r hr hhead _
    cases r with | nil => simp at hhead | cons _ _ => simp at hr
  | succ m ih =>
    intro r hr hhead hlast
    let a := (r.takeWhile (· == true)).length
    let r₁ := r.dropWhile (· == true)
    have hr_split : r = r.takeWhile (· == true) ++ r₁ := (List.takeWhile_append_dropWhile ..).symm
    have htake1 : r.takeWhile (· == true) = List.replicate a true :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by simpa using mem_takeWhile_of_mem hx⟩
    have ha_pos : 1 ≤ a := by
      cases r with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; simp [a]
    have hr₁_ne : r₁ ≠ [] := by
      intro hnil
      rw [hnil, List.append_nil, htake1] at hr_split
      have hfalse_mem : false ∈ r := List.mem_of_getLast? hlast
      rw [hr_split] at hfalse_mem
      simp at hfalse_mem
    have hr₁_head : r₁.head? = some false := by
      have hnot := List.head_dropWhile_not (p := (· == true)) (l := r) hr₁_ne
      cases hr₁_eq : r₁ with
      | nil => exact (hr₁_ne hr₁_eq).elim
      | cons y ys =>
        simp only [r₁, hr₁_eq, List.head_cons] at hnot
        cases y
        · rfl
        · simp at hnot
    have hr₁_last : r₁.getLast? = some false := by
      rw [hr_split, List.getLast?_append_of_ne_nil _ hr₁_ne] at hlast; exact hlast
    let b := (r₁.takeWhile (· == false)).length
    let r₂ := r₁.dropWhile (· == false)
    have hr₁_split : r₁ = r₁.takeWhile (· == false) ++ r₂ :=
      (List.takeWhile_append_dropWhile ..).symm
    have htake2 : r₁.takeWhile (· == false) = List.replicate b false :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ by simpa using mem_takeWhile_of_mem hx⟩
    have hb_pos : 1 ≤ b := by
      cases hr₁_eq : r₁ with
      | nil => exact (hr₁_ne hr₁_eq).elim
      | cons y ys =>
        rw [hr₁_eq] at hr₁_head
        simp only [List.head?_cons, Option.some.injEq] at hr₁_head
        subst hr₁_head; simp [b, hr₁_eq]
    have hr_full : r = List.replicate a true ++ List.replicate b false ++ r₂ := by
      rw [hr_split, htake1, hr₁_split, htake2, List.append_assoc]
    cases hr₂_eq : r₂ with
    | nil =>
      refine ⟨1, le_rfl, ![a, b], fun i ↦ by fin_cases i <;> simp [ha_pos, hb_pos], ?_⟩
      rw [hr_full, hr₂_eq, List.append_nil]
      have hfin : List.finRange (2 * 1) = [⟨0, by omega⟩, ⟨1, by omega⟩] := rfl
      simp [admissibleWord1, hfin, slotBit]
    | cons z zs =>
      have hr₂_ne : r₂ ≠ [] := by rw [hr₂_eq]; exact List.cons_ne_nil _ _
      have hr₂_head : r₂.head? = some true := by
        have hnot := List.head_dropWhile_not (p := (· == false)) (l := r₁) hr₂_ne
        simp only [r₂, hr₂_eq, List.head_cons] at hnot
        cases z
        · simp at hnot
        · rw [hr₂_eq]; rfl
      have hr₂_last : r₂.getLast? = some false := by
        rw [hr₁_split, List.getLast?_append_of_ne_nil _ hr₂_ne] at hr₁_last; exact hr₁_last
      have hr₂_len : r₂.length ≤ m := by
        have hlen_full := congrArg List.length hr_full
        simp only [List.length_append, List.length_replicate] at hlen_full
        omega
      rcases ih r₂ hr₂_len hr₂_head hr₂_last with ⟨N', hN', μ', hμ', hr₂_adm⟩
      let μ : Fin (2 * (N' + 1)) → ℕ := fun i ↦
        if h0 : i.1 = 0 then a else if h1 : i.1 = 1 then b else μ' ⟨i.1 - 2, by omega⟩
      refine ⟨N' + 1, by omega, μ, ?_, ?_⟩
      · intro i; dsimp only [μ]; split_ifs
        · exact ha_pos
        · exact hb_pos
        · exact hμ' _
      · rw [admissibleWord1_zero_cons a b μ', ← hr₂_adm, hr_full]

private lemma map_not_admissibleWord1_zero {N : ℕ} (μ : Fin (2 * N) → ℕ) :
    (admissibleWord1 (fun _ ↦ 0) μ).map (!·) = admissibleWord2 (fun _ ↦ 0) μ := by
  simp only [admissibleWord1, admissibleWord2, List.replicate_zero, List.nil_append,
    List.map_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  simp [List.map_replicate]

private lemma count_admissibleWord1_zero :
    ∀ {N : ℕ} (μ : Fin (2 * N) → ℕ),
      (admissibleWord1 (fun _ ↦ 0) μ).count true = (∑ r : Fin N, μ ⟨2 * r.1, by omega⟩) ∧
        (admissibleWord1 (fun _ ↦ 0) μ).count false = ∑ r : Fin N, μ ⟨2 * r.1 + 1, by omega⟩ := by
  intro N
  induction N with
  | zero => intro μ; simp [admissibleWord1]
  | succ N ih =>
    intro μ
    let μ' : Fin (2 * N) → ℕ := fun i ↦ μ ⟨i.1 + 2, by omega⟩
    have hμ : μ = fun i : Fin (2 * (N + 1)) ↦
        if h0 : i.1 = 0 then μ ⟨0, by omega⟩
        else if h1 : i.1 = 1 then μ ⟨1, by omega⟩
        else μ' ⟨i.1 - 2, by omega⟩ := by
      funext i
      split_ifs with h0 h1
      · exact congrArg μ (Fin.ext h0)
      · exact congrArg μ (Fin.ext h1)
      · dsimp only [μ']
        exact congrArg μ (Fin.ext (by dsimp only; omega))
    have hword : admissibleWord1 (fun _ ↦ 0) μ =
        List.replicate (μ ⟨0, by omega⟩) true ++ List.replicate (μ ⟨1, by omega⟩) false ++
          admissibleWord1 (fun _ ↦ 0) μ' := by
      conv_lhs => rw [hμ]
      exact admissibleWord1_zero_cons (μ ⟨0, by omega⟩) (μ ⟨1, by omega⟩) μ'
    rcases ih μ' with ⟨ht, hf⟩
    constructor
    · rw [hword, List.count_append, List.count_append, List.count_replicate, List.count_replicate,
        ht, Fin.sum_univ_succ]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, beq_iff_eq, add_zero]
      rfl
    · rw [hword, List.count_append, List.count_append, List.count_replicate, List.count_replicate,
        hf, Fin.sum_univ_succ]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.true_eq_false, beq_iff_eq, zero_add]
      rfl

private lemma count_true_insertAtGaps {n : ℕ} (u : Fin (n + 1) → List Bool) (v : Fin n → Bool) :
    (List.insertAtGaps u v).count true =
      (List.ofFn v).count true + ∑ j : Fin (n + 1), (u j).count true := by
  rw [List.count_insertAtGaps]

/-- Two binary words of equal length are cyclically equalizable (over `{0, 1}`) iff they have
the same Hamming weight. -/
theorem two_binary_words_cyclicallyEqualizableList_iff {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) :
    CyclicallyEqualizable (Set.univ : Set Bool) ![w₁, w₂] ↔
      hammingWeight w₁ = hammingWeight w₂ := by
  constructor
  · intro h
    rw [cyclicallyEqualizable_iff] at h
    rcases h with ⟨w', hsim, hcyc⟩
    rw [simDeltaInsert_iff] at hsim
    rcases hsim with ⟨n, v, u, _, hw, hw'⟩
    rw [List.isCyclicallyEqual_iff] at hcyc
    have hc0 : (w' 0).count true = w₁.count true + ∑ j : Fin (n + 1), (u j).count true := by
      rw [hw' 0, count_true_insertAtGaps, ← hw 0]; rfl
    have hc1 : (w' 1).count true = w₂.count true + ∑ j : Fin (n + 1), (u j).count true := by
      rw [hw' 1, count_true_insertAtGaps, ← hw 1]; rfl
    have hct : (w' 0).count true = (w' 1).count true := (hcyc 0 1).perm.count_eq true
    rw [hc0, hc1] at hct
    simp only [hammingWeight_eq_count_true]
    omega
  · intro hwt
    simp only [hammingWeight_eq_count_true] at hwt
    let d₁ := (stripMatchingCols w₁ w₂).1
    let d₂ := (stripMatchingCols w₁ w₂).2
    have hsim := stripMatchingCols_simDeltaInsert hlen
    rw [cyclicallyEqualizable_iff_of_simDeltaDelete hsim]
    have hd₂ : d₂ = d₁.map (!·) := stripMatchingCols_snd hlen
    have hbal : d₁.count true = d₁.count false := by
      have hb : w₁.count true + d₁.count false = w₂.count true + d₁.count true :=
        stripMatchingCols_count_balance hlen
      omega
    by_cases hnil : d₁ = []
    · have hnil2 : d₂ = [] := by rw [hd₂, hnil]; rfl
      change CyclicallyEqualizable (Set.univ : Set Bool) ![d₁, d₂]
      rw [hnil, hnil2, cyclicallyEqualizable_def]
      apply List.IsCyclicallyEqualizable.of_isCyclicallyEqual Set.univ
      rw [List.isCyclicallyEqual_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> exact List.IsRotated.refl _
    · rcases exists_rotate_true_false hnil hbal with ⟨k, hhead, hlast⟩
      rcases exists_admissible_decomp (d₁.rotate k).length (d₁.rotate k) le_rfl hhead hlast with
        ⟨N, hN, μ, _, hdecomp⟩
      have hbal_rot : (d₁.rotate k).count true = (d₁.rotate k).count false := by
        have hperm := List.rotate_perm d₁ k
        rw [hperm.count_eq true, hperm.count_eq false, hbal]
      have heq_wt : EqualSlotWeight μ := by
        rcases count_admissibleWord1_zero μ with ⟨ht, hf⟩
        rw [equalSlotWeight_iff, ← ht, ← hf, ← hdecomp]
        exact hbal_rot
      have hadm := admissible_cyclicallyEqualizable_of_equalSlotWeight hN heq_wt
      have hrot2 : d₂.rotate k = admissibleWord2 (fun _ ↦ 0) μ := by
        rw [hd₂, ← List.map_rotate, hdecomp, map_not_admissibleWord1_zero]
      have hrot_eq : (fun i ↦ (![d₁, d₂] i).rotate k) =
          ![admissibleWord1 (fun _ ↦ 0) μ, admissibleWord2 (fun _ ↦ 0) μ] := by
        funext i
        fin_cases i
        · exact hdecomp
        · exact hrot2
      have hlen_d : ∀ i j : Fin 2, (![d₁, d₂] i).length = (![d₁, d₂] j).length := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [hd₂]
      change CyclicallyEqualizable (Set.univ : Set Bool) ![d₁, d₂]
      rw [cyclicallyEqualizable_def, ← List.isCyclicallyEqualizable_rotate_iff hlen_d k, hrot_eq]
      exact hadm

/-- Fixed-length version of the Hamming-weight criterion for two binary words `w₁, w₂` of length
`n`. -/
theorem two_binary_words_cyclicallyEqualizable_iff {n : ℕ} (w₁ w₂ : Fin n → Bool) :
    CyclicallyEqualizable (Set.univ : Set Bool) ![List.ofFn w₁, List.ofFn w₂] ↔
      hammingWeight (List.ofFn w₁) = hammingWeight (List.ofFn w₂) :=
  two_binary_words_cyclicallyEqualizableList_iff (by simp)

/-- `{true}`-cyclic equalizability criterion for two binary words of equal length. -/
theorem two_binary_words_true_cyclicallyEqualizable_iff {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) :
    CyclicallyEqualizable ({true} : Set Bool) ![w₁, w₂] ↔
      hammingWeight w₁ = hammingWeight w₂ := by
  rw [cyclicallyEqualizable_def, hammingWeight_def, hammingWeight_def]
  exact List.two_binary_words_isCyclicallyEqualizable_iff hlen

end TwoBinaryWords

end Papers.arxiv_2507_04916
