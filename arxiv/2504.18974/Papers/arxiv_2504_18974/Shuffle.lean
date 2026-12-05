module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Sperling, Sandeep S. Kulkarni, "SONNI:
   Secure Oblivious Neural Network Inference", arXiv:2504.18974,
   https://arxiv.org/abs/2504.18974. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2504_18974.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card

/-!
# SONNI Ciphertext Shuffle (Algorithm 2)

This module formalizes **Algorithm 2** (`alg:shuffle`, Section 4.3.1, `main.tex:412-458`) of
Luke Sperling and Sandeep S. Kulkarni, *SONNI: Secure Oblivious Neural Network Inference*
(`arXiv:2504.18974`), and proves its exact correctness and distributional uniformity.

Given a padded client vector `(x[0], ..., x[d-1], 0, ..., 0)` of length `d + m` and a sorted
`m`-tuple of distinct verification indices `indices : Fin m → Fin (d + m)` (obtained by sampling
`m` distinct indices uniformly without replacement and sorting them in ascending order), each loop
iteration executes:
1. `maskedvalue ← mult(ct, e_{index})`
2. `maskedvalue ← rotate(maskedvalue, d + i - index)`
3. `ct ← mult(ct, 1 - e_{index})`
4. `ct ← add(ct, maskedvalue)`

## Main definitions

- `Papers.arxiv_2504_18974.shuffleStep`: a single mask-rotate-clear-add iteration of Algorithm 2.
- `Papers.arxiv_2504_18974.ciphertextShuffle`: the full `m`-step Algorithm 2 ciphertext shuffle.
- `Papers.arxiv_2504_18974.shufflePerm`: the explicit permutation in `Equiv.Perm (Fin (d + m))`
  realized by Algorithm 2 (product of transpositions `swap (indices i) (d + i)`).
- `Papers.arxiv_2504_18974.CheckSubset`: the type of `m`-element verification slot subsets
  `{S : Finset (Fin (d + m)) // S.card = m}`.
- `Papers.arxiv_2504_18974.uniformCheckSubset`: the uniform `PMF` over `CheckSubset d m`.
- `Papers.arxiv_2504_18974.sortedIndicesOfSubset`: canonical ascending enumeration of an
  `m`-element subset (`indices.sort()`).

## Main results

- `Papers.arxiv_2504_18974.strictMono_val_le_add`: for any strictly increasing `m`-tuple in
  `Fin (d + m)`, `(indices i).val ≤ d + i.val`.
- `Papers.arxiv_2504_18974.ciphertextShuffle_eq_permuteSlots`: for any strictly increasing
  `indices`, Algorithm 2 realizes the exact permutation `shufflePerm indices` on
  `padClientVector x`.
- `Papers.arxiv_2504_18974.shufflePerm_natAdd`: `shufflePerm indices` maps each trailing slot
  `Fin.natAdd d i` directly to `indices i`.
- `Papers.arxiv_2504_18974.ciphertextShuffle_zero_on_indices`: every chosen verification slot
  `indices i` is cleared to `0` after Algorithm 2, ready for the provider to add `y`.
- `Papers.arxiv_2504_18974.ciphertextShuffle_unsorted_clobbers`: concrete witness showing that
  omitting `indices.sort()` violates the zero-slot postcondition.
- `Papers.arxiv_2504_18974.shuffleCheckSubset_uniform`: sampling `S` uniformly from
  `CheckSubset d m` and running Algorithm 2 induces the exact uniform distribution over all
  `(d + m).choose m` verification slot sets.
-/

public section

namespace Papers.arxiv_2504_18974

/-! ### Algorithm 2 Step and Full Shuffle -/

/-- A single iteration of Algorithm 2 (`alg:shuffle`, `main.tex:448-451`): isolate slot `idx` with
`slotMask idx`, rotate it by `d + i - idx` to slot `d + i`, zero out slot `idx` with
`complSlotMask idx`, and add the rotated value back into the ciphertext vector. -/
def shuffleStep {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    (v : Fin (d + m) → R) (idx : Fin (d + m)) (i : Fin m) : Fin (d + m) → R :=
  let masked := slotMul v (slotMask idx)
  let rotated := rotateSlots masked ((d + i.val : ℤ) - (idx.val : ℤ))
  let cleared := slotMul v (complSlotMask idx)
  slotAdd cleared rotated

/-- Run the first `k` iterations (`k ≤ m`) of Algorithm 2's shuffle loop. -/
def ciphertextShufflePrefix {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    (indices : Fin m → Fin (d + m)) : (k : ℕ) → k ≤ m → (Fin (d + m) → R) → (Fin (d + m) → R)
  | 0, _, v => v
  | k + 1, hk, v =>
      shuffleStep (ciphertextShufflePrefix indices k (Nat.le_of_succ_le hk) v)
        (indices ⟨k, hk⟩) ⟨k, hk⟩

/-- The full `m`-step ciphertext shuffle of Algorithm 2 (`alg:shuffle`, `main.tex:447-453`). -/
def ciphertextShuffle {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    (indices : Fin m → Fin (d + m)) (v : Fin (d + m) → R) : Fin (d + m) → R :=
  ciphertextShufflePrefix indices m le_rfl v

/-- The prefix product of transpositions `swap (indices i) (d + i)` for `i = 0, ..., k - 1`. -/
def shufflePermPrefix {d m : ℕ} (indices : Fin m → Fin (d + m)) :
    (k : ℕ) → k ≤ m → Equiv.Perm (Fin (d + m))
  | 0, _ => 1
  | k + 1, hk =>
      Equiv.swap (indices ⟨k, hk⟩) (Fin.natAdd d ⟨k, hk⟩) *
        shufflePermPrefix indices k (Nat.le_of_succ_le hk)

/-- The explicit slot permutation in `Equiv.Perm (Fin (d + m))` realized by Algorithm 2 on a
padded client vector. -/
def shufflePerm {d m : ℕ} (indices : Fin m → Fin (d + m)) : Equiv.Perm (Fin (d + m)) :=
  shufflePermPrefix indices m le_rfl

/-! ### Loop Invariants and Correctness of Algorithm 2 -/

/-- Key monotonicity bound explaining why `indices.sort()` (`main.tex:445`) makes Algorithm 2 safe:
any strictly increasing `m`-tuple in `Fin (d + m)` satisfies `(indices i).val ≤ d + i.val`. -/
theorem strictMono_val_le_add {d m : ℕ} {indices : Fin m → Fin (d + m)}
    (hmono : StrictMono indices) (i : Fin m) : (indices i).val ≤ d + i.val := by
  have hdiff : ∀ k : ℕ, (hk : i.val + k < m) →
      (indices i).val + k ≤ (indices ⟨i.val + k, hk⟩).val := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfin : (⟨i.val + 0, hk⟩ : Fin m) = i := by ext; simp
      rw [hfin]
      omega
    | succ k ih =>
      intro hk
      have hk' : i.val + k < m := Nat.lt_of_succ_lt hk
      have hlt : (indices ⟨i.val + k, hk'⟩).val < (indices ⟨i.val + (k + 1), hk⟩).val :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      have hprev := ih hk'
      omega
  have hlast : i.val + (m - 1 - i.val) < m := by omega
  have hbound := hdiff (m - 1 - i.val) hlast
  omega

/-- Coordinate formula for a single `shuffleStep`: clears `idx` and adds `v idx` into slot
`Fin.natAdd d i`. -/
theorem shuffleStep_apply {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    (v : Fin (d + m) → R) (idx : Fin (d + m)) (i : Fin m) (j : Fin (d + m)) :
    shuffleStep v idx i j =
      (if j = idx then 0 else v j) + (if j = Fin.natAdd d i then v idx else 0) := by
  have hdst_val : ((Fin.natAdd d i).val : ℤ) = (d + i.val : ℤ) := by
    simp [Fin.val_natAdd]
  simp only [shuffleStep, slotAdd_apply, slotMul_apply]
  rw [← hdst_val, rotateSlots_slotMul_slotMask]
  by_cases hji : j = idx
  · subst hji
    simp [complSlotMask_self]
  · simp [complSlotMask_ne hji, hji]

/-- A single `shuffleStep` acts as the transposition `swap idx (Fin.natAdd d i)` whenever target
slot `Fin.natAdd d i` currently holds `0`. -/
theorem shuffleStep_eq_permuteSlots_swap {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    (v : Fin (d + m) → R) (idx : Fin (d + m)) (i : Fin m)
    (hzero : v (Fin.natAdd d i) = 0) :
    shuffleStep v idx i = permuteSlots (Equiv.swap idx (Fin.natAdd d i)) v := by
  funext j
  rw [shuffleStep_apply, permuteSlots_apply, Equiv.symm_swap]
  by_cases hjd : j = Fin.natAdd d i
  · subst hjd
    by_cases hdi : Fin.natAdd d i = idx
    · rw [hdi]
      simp
    · simp [hdi, hzero]
  · by_cases hji : j = idx
    · subst hji
      simp [hjd, hzero]
    · simp [hji, hjd, Equiv.swap_apply_of_ne_of_ne hji hjd]

/-- Before iteration `k`, all trailing slots `t ≥ d + k` are fixed by `shufflePermPrefix`. -/
theorem shufflePermPrefix_apply_of_ge {d m : ℕ} {indices : Fin m → Fin (d + m)}
    (hmono : StrictMono indices) : ∀ (k : ℕ) (hk : k ≤ m) (t : Fin (d + m)),
    d + k ≤ t.val → shufflePermPrefix indices k hk t = t
  | 0, _, _, _ => rfl
  | k + 1, hk, t, ht => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hih : shufflePermPrefix indices k hk' t = t :=
      shufflePermPrefix_apply_of_ge hmono k hk' t (by omega)
    have hidx_lt : (indices ⟨k, hk⟩).val < t.val := by
      have hle := strictMono_val_le_add hmono ⟨k, hk⟩
      dsimp only at hle
      omega
    have hne_idx : t ≠ indices ⟨k, hk⟩ := fun h ↦ by rw [h] at hidx_lt; exact lt_irrefl _ hidx_lt
    have hne_dst : t ≠ Fin.natAdd d ⟨k, hk⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      omega
    simp only [shufflePermPrefix, Equiv.Perm.mul_apply, hih]
    exact Equiv.swap_apply_of_ne_of_ne hne_idx hne_dst

/-- Prefix invariant: after `k` steps of Algorithm 2 on `padClientVector x`, the state equals
`permuteSlots (shufflePermPrefix indices k hk) (padClientVector x)`. -/
theorem ciphertextShufflePrefix_eq_permuteSlots {d m : ℕ} [NeZero (d + m)] {R : Type*}
    [CommRing R] {indices : Fin m → Fin (d + m)} (hmono : StrictMono indices) (x : Fin d → R) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ciphertextShufflePrefix indices k hk (padClientVector (m := m) x) =
        permuteSlots (shufflePermPrefix indices k hk) (padClientVector (m := m) x)
  | 0, _ => by
    simp [ciphertextShufflePrefix, shufflePermPrefix]
  | k + 1, hk => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hih := ciphertextShufflePrefix_eq_permuteSlots hmono x k hk'
    have hfix : shufflePermPrefix indices k hk' (Fin.natAdd d ⟨k, hk⟩) = Fin.natAdd d ⟨k, hk⟩ :=
      shufflePermPrefix_apply_of_ge hmono k hk' (Fin.natAdd d ⟨k, hk⟩) (by simp)
    have hsymm :
        (shufflePermPrefix indices k hk').symm (Fin.natAdd d ⟨k, hk⟩) = Fin.natAdd d ⟨k, hk⟩ := by
      rw [Equiv.symm_apply_eq]
      exact hfix.symm
    have hzero :
        permuteSlots (shufflePermPrefix indices k hk') (padClientVector (m := m) x)
          (Fin.natAdd d ⟨k, hk⟩) = 0 := by
      rw [permuteSlots_apply, hsymm, padClientVector_natAdd]
    simp only [ciphertextShufflePrefix, shufflePermPrefix]
    rw [hih, shuffleStep_eq_permuteSlots_swap _ _ _ hzero, permuteSlots_mul]

/-- **Correctness of Algorithm 2 (`alg:shuffle`, `main.tex:421-458`)**: for any strictly increasing
sequence of `m` verification indices, Algorithm 2 transforms `padClientVector x` by the exact slot
permutation `shufflePerm indices`. -/
theorem ciphertextShuffle_eq_permuteSlots {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    {indices : Fin m → Fin (d + m)} (hmono : StrictMono indices) (x : Fin d → R) :
    ciphertextShuffle indices (padClientVector (m := m) x) =
      permuteSlots (shufflePerm indices) (padClientVector (m := m) x) :=
  ciphertextShufflePrefix_eq_permuteSlots hmono x m le_rfl

/-- Prefix mapping of trailing slots: for every `i < k`, `shufflePermPrefix` maps `Fin.natAdd d i`
directly to `indices i`. -/
theorem shufflePermPrefix_natAdd {d m : ℕ} {indices : Fin m → Fin (d + m)}
    (hmono : StrictMono indices) : ∀ (k : ℕ) (hk : k ≤ m) (i : Fin m),
    i.val < k → shufflePermPrefix indices k hk (Fin.natAdd d i) = indices i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hk, i, hi => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    simp only [shufflePermPrefix, Equiv.Perm.mul_apply]
    by_cases hik : i.val < k
    · have hih := shufflePermPrefix_natAdd hmono k hk' i hik
      rw [hih]
      have hne_idx : indices i ≠ indices ⟨k, hk⟩ :=
        ne_of_lt (hmono (Fin.mk_lt_mk.mpr hik))
      have hle_i : (indices i).val ≤ d + i.val := strictMono_val_le_add hmono i
      have hne_dst : indices i ≠ Fin.natAdd d ⟨k, hk⟩ := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_natAdd] at hv
        omega
      exact Equiv.swap_apply_of_ne_of_ne hne_idx hne_dst
    · have heq : i = ⟨k, hk⟩ := by ext; dsimp only; omega
      subst heq
      have hfix :
          shufflePermPrefix indices k hk' (Fin.natAdd d ⟨k, hk⟩) = Fin.natAdd d ⟨k, hk⟩ :=
        shufflePermPrefix_apply_of_ge hmono k hk' (Fin.natAdd d ⟨k, hk⟩) (by simp)
      rw [hfix, Equiv.swap_apply_right]

/-- `shufflePerm indices` maps each trailing slot `Fin.natAdd d i` directly to `indices i`. -/
@[simp]
theorem shufflePerm_natAdd {d m : ℕ} {indices : Fin m → Fin (d + m)} (hmono : StrictMono indices)
    (i : Fin m) : shufflePerm indices (Fin.natAdd d i) = indices i :=
  shufflePermPrefix_natAdd hmono m le_rfl i i.isLt

/-- Every chosen verification slot `indices i` holds `0` after Algorithm 2 completes, so the
provider can insert `y` by homomorphic addition without overwriting any client coordinate. -/
theorem ciphertextShuffle_zero_on_indices {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    {indices : Fin m → Fin (d + m)} (hmono : StrictMono indices) (x : Fin d → R) (i : Fin m) :
    ciphertextShuffle indices (padClientVector (m := m) x) (indices i) = 0 := by
  rw [ciphertextShuffle_eq_permuteSlots hmono, ← shufflePerm_natAdd hmono i,
    permuteSlots_apply_perm, padClientVector_natAdd]

/-- Every client data coordinate `x j` is preserved losslessly at its permuted location
`shufflePerm indices (Fin.castAdd m j)`. -/
theorem ciphertextShuffle_recovers_clientData {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    {indices : Fin m → Fin (d + m)} (hmono : StrictMono indices) (x : Fin d → R) (j : Fin d) :
    ciphertextShuffle indices (padClientVector (m := m) x)
      (shufflePerm indices (Fin.castAdd m j)) = x j := by
  rw [ciphertextShuffle_eq_permuteSlots hmono, permuteSlots_apply_perm, padClientVector_castAdd]

/-- Adding the provider's verification vector `y` into the cleared slots `indices i` after
Algorithm 2 yields the exact permuted combined vector `permuteSlots (shufflePerm indices)
(appendSlotVectors x y)`. -/
theorem ciphertextShuffle_add_provider {d m : ℕ} [NeZero (d + m)] {R : Type*} [CommRing R]
    {indices : Fin m → Fin (d + m)} (hmono : StrictMono indices) (x : Fin d → R) (y : Fin m → R) :
    slotAdd (ciphertextShuffle indices (padClientVector (m := m) x))
      (permuteSlots (shufflePerm indices) (padProviderVector (d := d) y)) =
      permuteSlots (shufflePerm indices) (appendSlotVectors x y) := by
  rw [ciphertextShuffle_eq_permuteSlots hmono, ← permuteSlots_slotAdd,
    padClientVector_add_padProviderVector]

/-- Necessity of `indices.sort()` (`main.tex:445`): with `d = 2`, `m = 2`, and unsorted distinct
indices `![3, 0]`, Algorithm 2 writes `x[0] = 1` into slot `3 ∈ indices`, failing to clear the
chosen verification slot. -/
theorem ciphertextShuffle_unsorted_clobbers :
    ciphertextShuffle (d := 2) (m := 2) (![3, 0] : Fin 2 → Fin 4)
      (padClientVector (m := 2) (![1, 2] : Fin 2 → ℤ)) 3 = 1 := by
  have h0 :
      ciphertextShufflePrefix (d := 2) (m := 2) (![3, 0] : Fin 2 → Fin 4) 1 (by omega)
        (padClientVector (m := 2) (![1, 2] : Fin 2 → ℤ)) 0 = 1 := by
    simp only [ciphertextShufflePrefix, shuffleStep_apply]
    have h00 : padClientVector (m := 2) (![1, 2] : Fin 2 → ℤ) (Fin.castAdd 2 (0 : Fin 2)) = 1 :=
      padClientVector_castAdd _ _
    have hfin : (Fin.castAdd 2 (0 : Fin 2) : Fin 4) = (0 : Fin 4) := rfl
    rw [hfin] at h00
    simp [h00]
  have h3 :
      ciphertextShufflePrefix (d := 2) (m := 2) (![3, 0] : Fin 2 → Fin 4) 1 (by omega)
        (padClientVector (m := 2) (![1, 2] : Fin 2 → ℤ)) 3 = 0 := by
    simp only [ciphertextShufflePrefix, shuffleStep_apply]
    simp
  change shuffleStep
    (ciphertextShufflePrefix (d := 2) (m := 2) (![3, 0] : Fin 2 → Fin 4) 1 (by omega)
      (padClientVector (m := 2) (![1, 2] : Fin 2 → ℤ)))
    ((![3, 0] : Fin 2 → Fin 4) ⟨1, by omega⟩) ⟨1, by omega⟩ 3 = 1
  rw [shuffleStep_apply]
  simp [h0, h3, Fin.natAdd]

/-! ### Uniform Verification Slot Subsets and Distributional Correctness -/

/-- The type of `m`-element verification slot subsets of `Fin (d + m)`. -/
abbrev CheckSubset (d m : ℕ) : Type := {S : Finset (Fin (d + m)) // S.card = m}

/-- Equivalence between `CheckSubset d m` and `Finset.powersetCard m Finset.univ`. -/
def checkSubsetEquivPowersetCard (d m : ℕ) :
    CheckSubset d m ≃ (Finset.powersetCard m (Finset.univ : Finset (Fin (d + m)))) where
  toFun S := ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩
  invFun S := ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact cardinality of `CheckSubset d m`: there are `(d + m).choose m` verification slot sets. -/
theorem card_checkSubset (d m : ℕ) :
    Fintype.card (CheckSubset d m) = (d + m).choose m := by
  rw [Fintype.card_congr (checkSubsetEquivPowersetCard d m), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `CheckSubset d m` is always nonempty since `m ≤ d + m`. -/
instance instNonemptyCheckSubset (d m : ℕ) : Nonempty (CheckSubset d m) := by
  refine ⟨⟨Finset.univ.image (Fin.natAdd d), ?_⟩⟩
  rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m d), Finset.card_univ,
    Fintype.card_fin]

/-- The uniform distribution over all `m`-element verification slot subsets of `Fin (d + m)`,
corresponding to Algorithm 2's rejection sampling of `m` distinct indices without replacement. -/
noncomputable def uniformCheckSubset (d m : ℕ) : PMF (CheckSubset d m) :=
  Cslib.Probability.PMF.uniformOfFintype (CheckSubset d m)

/-- Real-valued event probability under `uniformCheckSubset d m`: equals the fraction of
`m`-element subsets satisfying the decidable event. -/
theorem uniformCheckSubset_toOuterMeasure_toReal (d m : ℕ) (event : Set (CheckSubset d m))
    [DecidablePred (· ∈ event)] :
    ((uniformCheckSubset d m).toOuterMeasure event).toReal =
      ((Finset.univ.filter (· ∈ event)).card : ℝ) / ((d + m).choose m : ℝ) := by
  rw [uniformCheckSubset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    card_checkSubset]

/-- Canonical strictly increasing enumeration of an `m`-element subset `S : CheckSubset d m`
(`indices.sort()` in Algorithm 2, `main.tex:445`). -/
def sortedIndicesOfSubset {d m : ℕ} (S : CheckSubset d m) : Fin m → Fin (d + m) :=
  fun i ↦ (S.1.orderEmbOfFin S.2) i

/-- `sortedIndicesOfSubset S` is strictly increasing. -/
theorem sortedIndicesOfSubset_strictMono {d m : ℕ} (S : CheckSubset d m) :
    StrictMono (sortedIndicesOfSubset S) :=
  (S.1.orderEmbOfFin S.2).strictMono

/-- The verification slot set placed by `shufflePerm (sortedIndicesOfSubset S)` equals `S.1`. -/
theorem shuffleCheckSet_eq {d m : ℕ} (S : CheckSubset d m) :
    Finset.univ.image (fun i : Fin m ↦
      shufflePerm (sortedIndicesOfSubset S) (Fin.natAdd d i)) = S.1 := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and,
    shufflePerm_natAdd (sortedIndicesOfSubset_strictMono S), sortedIndicesOfSubset]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem S.1 S.2 i
  · intro hj
    have hrange : Set.range (S.1.orderEmbOfFin S.2) = (S.1 : Set (Fin (d + m))) :=
      Finset.range_orderEmbOfFin S.1 S.2
    have hj' : j ∈ Set.range (S.1.orderEmbOfFin S.2) := by
      rw [hrange]
      exact hj
    exact hj'

/-- Package the verification slot set induced by Algorithm 2 as a `CheckSubset d m`. -/
def shuffleCheckSubset {d m : ℕ} (S : CheckSubset d m) : CheckSubset d m :=
  ⟨Finset.univ.image (fun i : Fin m ↦ shufflePerm (sortedIndicesOfSubset S) (Fin.natAdd d i)), by
    rw [shuffleCheckSet_eq S]
    exact S.2⟩

/-- **Distributional Uniformity of Algorithm 2**: sampling an `m`-subset uniformly without
replacement, sorting it (`indices.sort()`), and running Algorithm 2 places the `m` verification
slots at an exact uniformly random `m`-element subset of `Fin (d + m)`. -/
theorem shuffleCheckSubset_uniform (d m : ℕ) :
    (uniformCheckSubset d m).map shuffleCheckSubset = uniformCheckSubset d m := by
  have hid : (shuffleCheckSubset (d := d) (m := m)) = id := by
    funext S
    apply Subtype.ext
    exact shuffleCheckSet_eq S
  rw [hid, PMF.map_id]

end Papers.arxiv_2504_18974
