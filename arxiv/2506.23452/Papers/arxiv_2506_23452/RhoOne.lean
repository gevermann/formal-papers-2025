module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aurora Hiveley, "Experimenting with Permutation Wordle", arXiv:2506.23452,
https://arxiv.org/abs/2506.23452 (published in Journal of Integer Sequences, Vol. 29 (2026),
Article 26.1.7). Original paper copyright (c) 2025 Aurora Hiveley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2506_23452.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Round-2 Cyclic-Shift Counts and the `ρ = 1` First-Hit Formula

Formalization of Theorem 4.7 (`\label{thm:cs_rho2}`), Lemma 4.5 (`\label{lem:der2ex}`), and
Theorem 4.4 (`\label{thm:rho1}`) from Aurora Hiveley, *Experimenting with Permutation Wordle*
(`main.tex`, `arXiv:2506.23452`).

## Main declarations

- `firstHitWinCount_two_cyclicShift_of_three_le`, `firstHitWinCount_two_cyclicShift`: Theorem 4.7
  (`|{\pi \mid \rho_{CS}(\pi) = 2}| = 2^n - 2n - 2`).
- `card_derangements_winsIn_three_cyclicShift`: Lemma 4.5 (`2^n - (2n + 1)` derangements guessed by
  `CS` in three guesses).
- `firstHitWinCount_one_eq_sum`, `firstHitWinCount_one_eq`, `firstHitWinCount_one_rat_eq`:
  Theorem 4.4 (`|{\pi \mid \rho_S(\pi) = 1}|` for any inductive strategy `S` of length `n ≥ 4`).

## Source correspondence (`main.tex`)

- `\label{thm:cs_rho2}`: `firstHitWinCount_two_cyclicShift_of_three_le`,
  `firstHitWinCount_two_cyclicShift`.
- `\label{lem:der2ex}`: `card_derangements_winsIn_three_cyclicShift`.
- `\label{thm:rho1}`: `firstHitWinCount_one_eq_sum`, `firstHitWinCount_one_eq`,
  `firstHitWinCount_one_rat_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

/-! ### Exact `ρ = 2` and derangement counts for `cyclicShift` -/

section CyclicShiftRhoTwo

private lemma exists_finRotate_eq_cyclePred_iff {n : ℕ} (hn : 3 ≤ n) {I : Finset (Fin n)}
    (hI : 2 ≤ I.card) :
    (∃ y ∈ I, finRotate n y = cyclePred I y) ↔ ∃ y : Fin n, I = {y, finRotate n y} := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · rintro ⟨y, hy, heq⟩
    refine ⟨y, Finset.Subset.antisymm ?_ ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hzy : z = y
      · exact Or.inl hzy
      · right
        rcases eq_or_ne y (Fin.last (m + 2)) with rfl | hylast
        · rw [finRotate_last] at heq
          have h0mem : (0 : Fin (m + 3)) ∈ I := heq ▸ cyclePred_mem hy
          have hlt : z < Fin.last (m + 2) := lt_of_le_of_ne (Fin.le_last z) hzy
          have hle0 : z ≤ 0 := heq ▸ le_cyclePred_of_lt hI hy hz hlt
          rw [finRotate_last]
          exact le_antisymm hle0 (Fin.zero_le z)
        · have hy_lt : y.val < m + 2 := by
            have := y.isLt
            have : y.val ≠ m + 2 := fun h ↦ hylast (Fin.ext h)
            omega
          have hrot_val : (finRotate (m + 3) y).val = y.val + 1 := by
            rw [coe_finRotate, ite_eq_right hylast]
          have hno_lt : ¬ ∃ w ∈ I, w < y := by
            rintro ⟨w, hw, hwy⟩
            have hlt_pred := cyclePred_lt_of_exists_lt hI hy ⟨w, hw, hwy⟩
            rw [← heq, Fin.lt_def, hrot_val] at hlt_pred
            omega
          have hmin : ∀ w ∈ I, y ≤ w := fun w hw ↦ le_of_not_gt fun hwy ↦ hno_lt ⟨w, hw, hwy⟩
          have hy_lt_z : y < z := lt_of_le_of_ne (hmin z hz) (Ne.symm hzy)
          have hrot_le : finRotate (m + 3) y ≤ z := by
            rw [Fin.le_def, hrot_val]
            have := Fin.lt_def.mp hy_lt_z
            omega
          have hz_le : z ≤ finRotate (m + 3) y := heq ▸ le_cyclePred_of_min hI hy hmin hz
          exact le_antisymm hz_le hrot_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hy
      · rw [heq]; exact cyclePred_mem hy
  · rintro ⟨y, rfl⟩
    have hne : finRotate (m + 3) y ≠ y :=
      (cyclicShift_isCyclic (m + 3)).isDeranged (m + 3) (by omega) le_rfl y
    have hcard : ({y, finRotate (m + 3) y} : Finset (Fin (m + 3))).card = 2 :=
      Finset.card_pair hne.symm
    refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
    have hmem := cyclePred_mem (I := {y, finRotate (m + 3) y}) (Finset.mem_insert_self _ _)
    have hne_self := cyclePred_ne_self (by rw [hcard]) (Finset.mem_insert_self y _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact absurd h1 hne_self
    · exact h2.symm

private lemma add_two_le_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ (m + 2) := Nat.one_le_two_pow
    have hstep : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
    rw [hstep]
    omega

private lemma two_mul_add_two_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n + 2 ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ (m + 3) := Nat.one_le_two_pow
    have hstep : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]; ring
    rw [hstep]
    omega

/-- Number of subsets `I ⊆ Fin n` satisfying `2 ≤ |I| ≤ n - 1`. -/
theorem card_filter_card_between_two_and_pred (n : ℕ) :
    (Finset.univ.filter fun I : Finset (Fin n) ↦ 2 ≤ I.card ∧ I.card ≤ n - 1).card =
      2 ^ n - n - 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · decide
  rcases eq_or_ne n 1 with rfl | hn1
  · decide
  classical
  let U : Finset (Finset (Fin n)) := Finset.univ
  let Bad : Finset (Finset (Fin n)) :=
    insert ∅ (insert Finset.univ (Finset.univ.image fun x : Fin n ↦ ({x} : Finset (Fin n))))
  have hcomp : U.filter (fun I ↦ ¬ (2 ≤ I.card ∧ I.card ≤ n - 1)) = Bad := by
    ext I
    simp only [U, Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · intro hnot
      have hcard_le := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
      by_cases h0 : I.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · by_cases h1 : I.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          exact Or.inr (Or.inr ⟨x, rfl⟩)
        · have huniv : I.card = n := by omega
          exact Or.inr (Or.inl (Finset.eq_univ_of_card I (huniv.trans (Fintype.card_fin n).symm)))
    · rintro (rfl | rfl | ⟨x, rfl⟩) <;> simp; omega
  have hBad_card : Bad.card = n + 2 := by
    have h0_ne_univ : (∅ : Finset (Fin n)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; simp at this; omega
    have h0_not_img :
        (∅ : Finset (Fin n)) ∉ Finset.univ.image (fun x : Fin n ↦ ({x} : Finset (Fin n))) := by
      simp
    have huniv_not_img :
        (Finset.univ : Finset (Fin n)) ∉
          Finset.univ.image (fun x : Fin n ↦ ({x} : Finset (Fin n))) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x hx
      have hc := congrArg Finset.card hx
      simp at hc
      omega
    rw [Finset.card_insert_of_notMem (by simp [h0_ne_univ, h0_not_img]),
      Finset.card_insert_of_notMem huniv_not_img,
      Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := U) (p := fun I : Finset (Fin n) ↦ 2 ≤ I.card ∧ I.card ≤ n - 1)
  have hU_card : U.card = 2 ^ n := by
    rw [show U = (Finset.univ : Finset (Fin n)).powerset by ext I; simp [U],
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hpow2 : n + 2 ≤ 2 ^ n := add_two_le_two_pow (by omega)
  rw [hcomp, hBad_card, hU_card] at hsplit
  dsimp only [U] at hsplit
  omega

/-- For `n ≥ 3`, the number of permutations guessed by `cyclicShift n` in `3` guesses with first
correct entry at round `2` equals `2^n - 2n - 2`. -/
theorem firstHitWinCount_two_cyclicShift_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cyclicShift n).firstHitWinCount 2 = 2 ^ n - 2 * n - 2 := by
  classical
  rw [firstHitWinCount_two_eq_card_legal hn (cyclicShift n) (cyclicShift_isInductive n)]
  let A : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun I : Finset (Fin n) ↦ 2 ≤ I.card ∧ I.card ≤ n - 1
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := A) (p := fun I : Finset (Fin n) ↦ ∀ y ∈ I, finRotate n y ≠ cyclePred I y)
  have hgood : (A.filter fun I ↦ ∀ y ∈ I, finRotate n y ≠ cyclePred I y) =
      Finset.univ.filter fun I : Finset (Fin n) ↦
        2 ≤ I.card ∧ I.card ≤ n - 1 ∧
          ∀ y ∈ I, (cyclicShift n).component n (by omega) le_rfl y ≠ cyclePred I y := by
    dsimp only [A]
    rw [Finset.filter_filter]
    congr 1; ext I
    simp only [cyclicShift_component, and_assoc]
  let pairOf : Fin n → Finset (Fin n) := fun y ↦ {y, finRotate n y}
  have hbad : (A.filter fun I ↦ ¬ ∀ y ∈ I, finRotate n y ≠ cyclePred I y) =
      Finset.univ.image pairOf := by
    ext I
    simp only [A, pairOf, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨h2, _⟩, y, hy, heq⟩
      obtain ⟨z, hz⟩ := (exists_finRotate_eq_cyclePred_iff hn h2).mp ⟨y, hy, heq⟩
      exact ⟨z, hz.symm⟩
    · rintro ⟨y, rfl⟩
      have hne : finRotate n y ≠ y :=
        (cyclicShift_isCyclic n).isDeranged n (by omega) le_rfl y
      have hcard : ({y, finRotate n y} : Finset (Fin n)).card = 2 := Finset.card_pair hne.symm
      obtain ⟨z, hz, heq⟩ := (exists_finRotate_eq_cyclePred_iff hn (by omega)).mpr ⟨y, rfl⟩
      exact ⟨⟨by omega, by omega⟩, z, hz, heq⟩
  have hinj : Function.Injective pairOf := by
    intro y₁ y₂ heq
    by_contra hne
    have hmem : y₁ ∈ pairOf y₂ := by rw [← heq]; exact Finset.mem_insert_self _ _
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hne rfl
    · have hmem2 : finRotate n (finRotate n y₂) ∈ pairOf y₂ := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with hsq | hfix
      · exact (cyclicShift_isCyclic n).component_sq_ne_self hn le_rfl y₂ hsq
      · exact (cyclicShift_isCyclic n).isDeranged n (by omega) le_rfl _ hfix
  rw [hgood, hbad, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
    card_filter_card_between_two_and_pred n] at hsplit
  omega

/-- Theorem 4.7: for `n ≥ 4`, `|\{\pi \mid \rho_{CS}(\pi) = 2\}| = 2^n - 2n - 2`. -/
theorem firstHitWinCount_two_cyclicShift {n : ℕ} (hn : 4 ≤ n) :
    (cyclicShift n).firstHitWinCount 2 = 2 ^ n - 2 * n - 2 :=
  firstHitWinCount_two_cyclicShift_of_three_le (by omega)

/-- Lemma 4.5: for `n ≥ 3`, there are `2^n - (2n + 1)` derangements of `Fin n` guessed by
`cyclicShift n` in three guesses. -/
theorem card_derangements_winsIn_three_cyclicShift {n : ℕ} (hn : 3 ≤ n)
    [DecidablePred fun d : Equiv.Perm (Fin n) ↦ (cyclicShift n).WinsIn d 3] :
    ((derangements (Fin n)).toFinset.filter fun d ↦ (cyclicShift n).WinsIn d 3).card =
      2 ^ n - (2 * n + 1) := by
  classical
  have hpart : (Finset.univ.filter fun d : Equiv.Perm (Fin n) ↦
        d ∈ derangements (Fin n) ∧ (cyclicShift n).WinsIn d 3) =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (cyclicShift n).WinsIn π 3 ∧ (cyclicShift n).FirstHitAt π 2) ∪
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (cyclicShift n).WinsIn π 3 ∧ (cyclicShift n).FirstHitAt π 3) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      (cyclicShift n).firstHitAt_two_iff, (cyclicShift n).firstHitAt_three_iff,
      (cyclicShift n).correctSet_one_eq_empty_iff_mem_derangements]
    constructor
    · rintro ⟨hder, hW⟩
      have h3 : ((cyclicShift n).correctSet π 3).Nonempty := by
        rw [Strategy.correctSet_def, ((cyclicShift n).winsIn_three_iff π).mp hW |>.2.2,
          (correctPositions_eq_univ_iff π π).mpr rfl]
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      by_cases hc2 : ((cyclicShift n).correctSet π 2).Nonempty
      · exact Or.inl ⟨hW, hder, hc2⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hc2
        exact Or.inr ⟨hW, hder, hc2, h3⟩
    · rintro (⟨hW, hder, _⟩ | ⟨hW, hder, _, _⟩) <;> exact ⟨hder, hW⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (cyclicShift n).WinsIn π 3 ∧ (cyclicShift n).FirstHitAt π 2)
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (cyclicShift n).WinsIn π 3 ∧ (cyclicShift n).FirstHitAt π 3) := by
    rw [Finset.disjoint_left]
    intro π h2 h3
    obtain ⟨_, h2ne⟩ := ((cyclicShift n).firstHitAt_two_iff π).mp (Finset.mem_filter.mp h2).2.2
    obtain ⟨_, h3eq, _⟩ := ((cyclicShift n).firstHitAt_three_iff π).mp (Finset.mem_filter.mp h3).2.2
    exact Finset.nonempty_iff_ne_empty.mp h2ne h3eq
  have hfilter_eq : ((derangements (Fin n)).toFinset.filter fun d ↦
        (cyclicShift n).WinsIn d 3) =
      Finset.univ.filter fun d : Equiv.Perm (Fin n) ↦
        d ∈ derangements (Fin n) ∧ (cyclicShift n).WinsIn d 3 := by
    ext d; simp
  rw [hfilter_eq, hpart, Finset.card_union_of_disjoint hdisj,
    ← (cyclicShift n).firstHitWinCount_eq_card_filter 2,
    ← (cyclicShift n).firstHitWinCount_eq_card_filter 3,
    firstHitWinCount_two_cyclicShift_of_three_le hn,
    firstHitWinCount_three_eq_one hn (cyclicShift n) (cyclicShift_isCyclic n)]
  have hpow : 2 * n + 2 ≤ 2 ^ n := two_mul_add_two_le_two_pow hn
  omega

end CyclicShiftRhoTwo

/-! ### Theorem 4.4: First-hit-at-round-1 count (`ρ = 1`) for inductive strategies -/

section InductiveRhoOne

private noncomputable def embedSubPerm {n : ℕ} (I : Finset (Fin n))
    (d : Equiv.Perm (Fin I.card)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofSubtype (Equiv.permCongr (I.orderIsoOfFin rfl).toEquiv d)

private lemma embedSubPerm_apply_of_notMem {n : ℕ} (I : Finset (Fin n))
    (d : Equiv.Perm (Fin I.card)) {x : Fin n} (hx : x ∉ I) :
    embedSubPerm I d x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

private lemma embedSubPerm_apply_orderIsoOfFin {n : ℕ} (I : Finset (Fin n))
    (d : Equiv.Perm (Fin I.card)) (j : Fin I.card) :
    embedSubPerm I d (I.orderIsoOfFin rfl j) = I.orderIsoOfFin rfl (d j) := by
  rw [embedSubPerm, Equiv.Perm.ofSubtype_apply_coe]
  simp

private lemma embedSubPerm_injective {n : ℕ} (I : Finset (Fin n)) :
    Function.Injective (embedSubPerm I) := by
  intro d₁ d₂ h
  refine Equiv.ext fun j ↦ ?_
  have hj := congrFun (congrArg DFunLike.coe h) (I.orderIsoOfFin rfl j)
  rw [embedSubPerm_apply_orderIsoOfFin, embedSubPerm_apply_orderIsoOfFin] at hj
  exact (I.orderIsoOfFin rfl).injective (Subtype.ext hj)

private lemma fixedPointFinset_embedSubPerm_eq_compl {n : ℕ} (I : Finset (Fin n))
    {d : Equiv.Perm (Fin I.card)} (hd : d ∈ derangements (Fin I.card)) :
    (embedSubPerm I d).fixedPointFinset = Iᶜ := by
  ext x
  rw [Equiv.Perm.mem_fixedPointFinset_iff, Finset.mem_compl]
  by_cases hx : x ∈ I
  · refine iff_of_false (fun hfix ↦ ?_) (not_not.mpr hx)
    let e : Fin I.card ≃o {y : Fin n // y ∈ I} := I.orderIsoOfFin rfl
    let j : Fin I.card := e.symm ⟨x, hx⟩
    have hij : (e j : Fin n) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rw [← hij, embedSubPerm_apply_orderIsoOfFin] at hfix
    exact hd j (e.injective (Subtype.ext hfix))
  · exact iff_of_true (embedSubPerm_apply_of_notMem I d hx) hx

private lemma embedSubPerm_step_cyclicShift {n : ℕ} (I : Finset (Fin n))
    (g d : Equiv.Perm (Fin I.card)) :
    (cyclicShift n).step (embedSubPerm I d) (embedSubPerm I g) =
      embedSubPerm I ((cyclicShift I.card).step d g) := by
  let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
  let J₀ : Finset (Fin I.card) := incorrectPositions g d
  let emb : Fin I.card ↪ Fin n :=
    ⟨fun j ↦ (e j : Fin n), fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  let J : Finset (Fin n) := J₀.map emb
  have hinc : incorrectPositions (embedSubPerm I g) (embedSubPerm I d) = J := by
    ext x
    simp only [mem_incorrectPositions_iff, J, emb, Finset.mem_map]
    by_cases hx : x ∈ I
    · let j : Fin I.card := e.symm ⟨x, hx⟩
      have hij : (e j : Fin n) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hij, embedSubPerm_apply_orderIsoOfFin, embedSubPerm_apply_orderIsoOfFin]
      constructor
      · intro hne
        exact ⟨j, by
          rw [mem_incorrectPositions_iff]
          exact fun h ↦ hne (congrArg (fun u : Fin I.card ↦ (e u : Fin n)) h), rfl⟩
      · rintro ⟨j', hj', hjj'⟩
        obtain rfl : j' = j := e.injective (Subtype.ext hjj')
        rw [mem_incorrectPositions_iff] at hj'
        exact fun h ↦ hj' (e.injective (Subtype.ext h))
    · rw [embedSubPerm_apply_of_notMem I g hx, embedSubPerm_apply_of_notMem I d hx]
      refine ⟨fun h ↦ absurd rfl h, ?_⟩
      rintro ⟨j, _, rfl⟩
      exact absurd (Subtype.prop (e j)) hx
  have hcard : J.card = J₀.card := Finset.card_map _
  have hord : ∀ (r : Fin J.card),
      (J.orderIsoOfFin rfl r : Fin n) =
        e (J₀.orderIsoOfFin rfl (Fin.cast hcard r)) := by
    have hfun : (fun r : Fin J₀.card ↦ (e (J₀.orderIsoOfFin rfl r) : Fin n)) =
        J.orderEmbOfFin hcard := by
      refine Finset.orderEmbOfFin_unique hcard (fun r ↦ ?_) ?_
      · simp only [J, emb, Finset.mem_map]
        exact ⟨J₀.orderIsoOfFin rfl r, (J₀.orderIsoOfFin rfl r).2, rfl⟩
      · intro r₁ r₂ hlt
        exact Subtype.mk_lt_mk.mp (e.lt_iff_lt.mpr ((J₀.orderIsoOfFin rfl).lt_iff_lt.mpr hlt))
    intro r
    have h1 := congrFun hfun (Fin.cast hcard r)
    rw [h1, Finset.orderEmbOfFin_apply, Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    rfl
  rw [Strategy.step_eq_stepBy, Strategy.step_eq_stepBy, hinc]
  change (cyclicShift n).stepBy J (embedSubPerm I g) =
    embedSubPerm I ((cyclicShift I.card).stepBy J₀ g)
  by_cases h0 : J₀.card = 0
  · have hJ0 : J = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    have hJ₀0 : J₀ = ∅ := Finset.card_eq_zero.mp h0
    rw [hJ0, hJ₀0]
    refine Equiv.ext fun x ↦ ?_
    rw [(cyclicShift n).stepBy_apply_of_notMem ∅ _ (Finset.notMem_empty x)]
    by_cases hx : x ∈ I
    · let j : Fin I.card := e.symm ⟨x, hx⟩
      have hij : (e j : Fin n) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← hij, embedSubPerm_apply_orderIsoOfFin, embedSubPerm_apply_orderIsoOfFin,
        (cyclicShift I.card).stepBy_apply_of_notMem ∅ _ (Finset.notMem_empty j)]
    · rw [embedSubPerm_apply_of_notMem I _ hx, embedSubPerm_apply_of_notMem I _ hx]
  · have h1J : 1 ≤ J.card := by omega
    have h1J₀ : 1 ≤ J₀.card := by omega
    refine Equiv.ext fun x ↦ ?_
    by_cases hxJ : x ∈ J
    · let r : Fin J.card := (J.orderIsoOfFin rfl).symm ⟨x, hxJ⟩
      have hrx : (J.orderIsoOfFin rfl r : Fin n) = x :=
        congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxJ⟩)
      have hfin_eq : (J₀.orderIsoOfFin rfl (Fin.cast hcard ((finRotate J.card)⁻¹ r)) : Fin I.card) =
          J₀.orderIsoOfFin rfl ((finRotate J₀.card)⁻¹ (Fin.cast hcard r)) := by
        congr 1; congr 1
        have haux : ∀ {a b : ℕ} (hab : a = b) (u : Fin a),
            Fin.cast hab ((finRotate a)⁻¹ u) = (finRotate b)⁻¹ (Fin.cast hab u) := by
          rintro a _ rfl u; rfl
        exact haux hcard r
      rw [← hrx, (cyclicShift n).stepBy_apply_orderIsoOfFin J _ h1J r, hord r,
        embedSubPerm_apply_orderIsoOfFin, hord, embedSubPerm_apply_orderIsoOfFin,
        (cyclicShift I.card).stepBy_apply_orderIsoOfFin J₀ g h1J₀ (Fin.cast hcard r)]
      simp only [cyclicShift_component, hfin_eq]
    · rw [(cyclicShift n).stepBy_apply_of_notMem J _ hxJ]
      by_cases hxI : x ∈ I
      · let j : Fin I.card := e.symm ⟨x, hxI⟩
        have hij : (e j : Fin n) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxI⟩)
        have hjJ₀ : j ∉ J₀ := fun hj ↦ hxJ (by
          rw [← hij]; simp only [J, emb, Finset.mem_map]
          exact ⟨j, hj, rfl⟩)
        rw [← hij, embedSubPerm_apply_orderIsoOfFin, embedSubPerm_apply_orderIsoOfFin,
          (cyclicShift I.card).stepBy_apply_of_notMem J₀ g hjJ₀]
      · rw [embedSubPerm_apply_of_notMem I _ hxI, embedSubPerm_apply_of_notMem I _ hxI]

private lemma card_fiber_fixedPointFinset_winsIn_three {n : ℕ} (S : Strategy n) (hS : S.IsInductive)
    {K : Finset (Fin n)} (hK1 : 1 ≤ K.card) (hK3 : K.card ≤ n - 3)
    [DecidablePred fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π 3 ∧ π.fixedPointFinset = K] :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        S.WinsIn π 3 ∧ π.fixedPointFinset = K).card =
      2 ^ (n - K.card) - (2 * (n - K.card) + 1) := by
  classical
  let I : Finset (Fin n) := Kᶜ
  have hIcard : I.card = n - K.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hI3 : 3 ≤ I.card := by omega
  have hinv_I : ∀ (π : Equiv.Perm (Fin n)), π.fixedPointFinset = K →
      ∀ x : Fin n, π x ∈ I ↔ x ∈ I := by
    intro π hfix x
    simp only [I, Finset.mem_compl, not_iff_not, ← hfix, Equiv.Perm.mem_fixedPointFinset_iff]
    refine ⟨fun hpx ↦ π.injective hpx, fun hx ↦ congrArg π hx⟩
  have hbij : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        S.WinsIn π 3 ∧ π.fixedPointFinset = K).card =
      ((derangements (Fin I.card)).toFinset.filter fun d ↦
        (cyclicShift I.card).WinsIn d 3).card := by
    refine Finset.card_bij
      (fun π hπ ↦ Equiv.permCongr (I.orderIsoOfFin rfl).symm.toEquiv
        (Equiv.Perm.subtypePerm π (hinv_I π (Finset.mem_filter.mp hπ).2.2))) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hW, hfix⟩ := (Finset.mem_filter.mp hπ).2
      have hπ_not_der : π ∉ derangements (Fin n) := by
        rw [← correctPositions_one_eq_empty_iff_mem_derangements,
          correctPositions_one_eq_fixedPointFinset, hfix]
        exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hK1)
      let d : Equiv.Perm (Fin I.card) :=
        Equiv.permCongr (I.orderIsoOfFin rfl).symm.toEquiv
          (Equiv.Perm.subtypePerm π (hinv_I π hfix))
      have hd_der : d ∈ derangements (Fin I.card) := by
        intro j hj
        have hfix_j : π (I.orderIsoOfFin rfl j) = I.orderIsoOfFin rfl j := by
          simpa [d] using congrArg (fun u : Fin I.card ↦ (I.orderIsoOfFin rfl u : Fin n)) hj
        have hmemK : (I.orderIsoOfFin rfl j : Fin n) ∈ K :=
          hfix ▸ Equiv.Perm.mem_fixedPointFinset_iff.mpr hfix_j
        exact (Finset.mem_compl.mp (I.orderIsoOfFin rfl j).2) hmemK
      have hπ_eq : embedSubPerm I d = π := by
        refine Equiv.ext fun x ↦ ?_
        by_cases hx : x ∈ I
        · let j : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨x, hx⟩
          have hij : (I.orderIsoOfFin rfl j : Fin n) = x :=
            congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
          rw [← hij, embedSubPerm_apply_orderIsoOfFin]
          simp [d]
        · rw [embedSubPerm_apply_of_notMem I d hx]
          have hxK : x ∈ K := by simpa [I] using hx
          exact (Equiv.Perm.mem_fixedPointFinset_iff.mp (hfix ▸ hxK)).symm
      have hone : embedSubPerm I 1 = 1 := by
        refine Equiv.ext fun x ↦ ?_
        by_cases hx : x ∈ I
        · let j : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨x, hx⟩
          have hij : (I.orderIsoOfFin rfl j : Fin n) = x :=
            congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
          rw [← hij, embedSubPerm_apply_orderIsoOfFin]; simp
        · rw [embedSubPerm_apply_of_notMem I _ hx]; simp
      have hg2 : embedSubPerm I ((cyclicShift I.card).guess d 2) = (cyclicShift n).guess π 2 := by
        rw [Strategy.guess_two, Strategy.guess_two, ← hone, ← hπ_eq,
          embedSubPerm_step_cyclicShift]
      have hg3 : embedSubPerm I ((cyclicShift I.card).guess d 3) = (cyclicShift n).guess π 3 := by
        rw [Strategy.guess_three, Strategy.guess_three, ← hg2, ← hπ_eq,
          embedSubPerm_step_cyclicShift]
      rw [S.winsIn_three_iff, S.guess_two_eq_of_not_mem_derangements hS hπ_not_der,
        S.guess_three_eq_of_not_mem_derangements hS hπ_not_der] at hW
      obtain ⟨hne1, hne2, h3⟩ := hW
      refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hd_der,
        ((cyclicShift I.card).winsIn_three_iff d).mpr ⟨?_, ?_, ?_⟩⟩
      · intro hd1; exact hd_der ⟨0, by omega⟩ (by rw [hd1]; rfl)
      · intro h2; apply hne2; rw [← hg2, h2, hπ_eq]
      · apply embedSubPerm_injective I; rw [hg3, h3, hπ_eq]
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have hfix₁ : π₁.fixedPointFinset = K := (Finset.mem_filter.mp hπ₁).2.2
      have hfix₂ : π₂.fixedPointFinset = K := (Finset.mem_filter.mp hπ₂).2.2
      refine Equiv.ext fun x ↦ ?_
      by_cases hx : x ∈ I
      · let j : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨x, hx⟩
        have hij : (I.orderIsoOfFin rfl j : Fin n) = x :=
          congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
        have hj := congrFun (congrArg DFunLike.coe heq) j
        simp only [Equiv.permCongr_apply, Equiv.Perm.subtypePerm_apply] at hj
        have hj' := congrArg (fun u : Fin I.card ↦ (I.orderIsoOfFin rfl u : Fin n)) hj
        simpa [hij] using hj'
      · have hxK : x ∈ K := by simpa [I] using hx
        exact (Equiv.Perm.mem_fixedPointFinset_iff.mp (hfix₁ ▸ hxK)).trans
          (Equiv.Perm.mem_fixedPointFinset_iff.mp (hfix₂ ▸ hxK)).symm
    · intro d hd
      have hd_der : d ∈ derangements (Fin I.card) := Set.mem_toFinset.mp (Finset.mem_filter.mp hd).1
      have hWd : (cyclicShift I.card).WinsIn d 3 := (Finset.mem_filter.mp hd).2
      let π : Equiv.Perm (Fin n) := embedSubPerm I d
      have hfix : π.fixedPointFinset = K := by
        rw [fixedPointFinset_embedSubPerm_eq_compl I hd_der, compl_compl]
      have hπ_not_der : π ∉ derangements (Fin n) := by
        rw [← correctPositions_one_eq_empty_iff_mem_derangements,
          correctPositions_one_eq_fixedPointFinset, hfix]
        exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hK1)
      have hone : embedSubPerm I 1 = 1 := by
        refine Equiv.ext fun x ↦ ?_
        by_cases hx : x ∈ I
        · let j : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨x, hx⟩
          have hij : (I.orderIsoOfFin rfl j : Fin n) = x :=
            congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
          rw [← hij, embedSubPerm_apply_orderIsoOfFin]; simp
        · rw [embedSubPerm_apply_of_notMem I _ hx]; simp
      have hg2 : embedSubPerm I ((cyclicShift I.card).guess d 2) = (cyclicShift n).guess π 2 := by
        rw [Strategy.guess_two, Strategy.guess_two, ← hone, embedSubPerm_step_cyclicShift]
      have hg3 : embedSubPerm I ((cyclicShift I.card).guess d 3) = (cyclicShift n).guess π 3 := by
        rw [Strategy.guess_three, Strategy.guess_three, ← hg2, embedSubPerm_step_cyclicShift]
      obtain ⟨_, hdne2, hd3⟩ := ((cyclicShift I.card).winsIn_three_iff d).mp hWd
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hfix⟩, ?_⟩
      · rw [S.winsIn_three_iff, S.guess_two_eq_of_not_mem_derangements hS hπ_not_der,
          S.guess_three_eq_of_not_mem_derangements hS hπ_not_der]
        refine ⟨?_, ?_, ?_⟩
        · intro h1
          have hfix1 : (1 : Equiv.Perm (Fin n)).fixedPointFinset = K := h1 ▸ hfix
          have hcard1 := congrArg Finset.card hfix1
          rw [Equiv.Perm.fixedPointFinset_one, Finset.card_univ, Fintype.card_fin] at hcard1
          omega
        · intro h2; apply hdne2; apply embedSubPerm_injective I; rw [hg2, h2]
        · rw [← hg3, hd3]
      · refine Equiv.ext fun j ↦ ?_
        change (I.orderIsoOfFin rfl).symm ⟨π (I.orderIsoOfFin rfl j), _⟩ = d j
        apply (I.orderIsoOfFin rfl).injective
        rw [(I.orderIsoOfFin rfl).apply_symm_apply]
        exact Subtype.ext (embedSubPerm_apply_orderIsoOfFin I d j)
  rw [hbij, card_derangements_winsIn_three_cyclicShift hI3, hIcard]

/-- Theorem 4.4 (binomial-sum form): for any inductive strategy `S` of length `n ≥ 4`,
`|\{\pi \mid \rho_S(\pi) = 1\}| = \sum_{k=1}^{n-3} \binom{n}{k} (2^{n-k} - (2(n-k) + 1))`. -/
theorem firstHitWinCount_one_eq_sum {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) (hS : S.IsInductive) :
    S.firstHitWinCount 1 =
      ∑ k ∈ Finset.Icc 1 (n - 3), n.choose k * (2 ^ (n - k) - (2 * (n - k) + 1)) := by
  classical
  rw [S.firstHitWinCount_eq_card_filter 1]
  let A : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ S.WinsIn π 3 ∧ S.FirstHitAt π 1
  have hA_eq : A = Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      S.WinsIn π 3 ∧ 1 ≤ π.fixedPointFinset.card ∧ π.fixedPointFinset.card ≤ n - 3 := by
    ext π
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, S.firstHitAt_one_iff,
      S.correctSet_def, S.guess_one, correctPositions_one_eq_fixedPointFinset]
    refine ⟨fun ⟨hW, hne⟩ ↦ ⟨hW, Finset.card_pos.mpr hne, ?_⟩,
      fun ⟨hW, h1, _⟩ ↦ ⟨hW, Finset.card_pos.mp h1⟩⟩
    have hsum := card_correctPositions_add_card_incorrectPositions (1 : Equiv.Perm (Fin n)) π
    have hne1 := card_incorrectPositions_ne_one (1 : Equiv.Perm (Fin n)) π
    rw [correctPositions_one_eq_fixedPointFinset] at hsum
    by_cases h2 : (incorrectPositions (1 : Equiv.Perm (Fin n)) π).card = 2
    · obtain ⟨a, b, hab, hIab⟩ := Finset.card_eq_two.mp h2
      let I := incorrectPositions (1 : Equiv.Perm (Fin n)) π
      let σ : Equiv.Perm (Fin n) := (cyclicShift n).stepBy I 1
      have hπ_not_der : π ∉ derangements (Fin n) := by
        rw [← correctPositions_one_eq_empty_iff_mem_derangements,
          correctPositions_one_eq_fixedPointFinset]
        exact Finset.nonempty_iff_ne_empty.mp hne
      have hg2 : S.guess π 2 = π := by
        rw [S.guess_two_eq_of_not_mem_derangements hS hπ_not_der, Strategy.guess_two,
          Strategy.step_eq_stepBy]
        change σ = π
        ext x; by_cases hx : x ∈ I
        · have hσ_ne : σ x ≠ x := by
            simpa [σ] using Strategy.stepBy_ne_self_of_isDeranged
              (cyclicShift_isCyclic n).isDeranged (by omega) 1 hx
          have hσ_mem : σ x ∈ I := by
            by_contra hnot
            have hfix : σ (σ x) = σ x := by
              simpa [σ] using (cyclicShift n).stepBy_apply_of_notMem I 1 hnot
            exact hσ_ne (σ.injective hfix)
          have hπ_ne : π x ≠ x := fun hfix ↦
            (mem_incorrectPositions_iff.mp hx) (by simp [hfix])
          have hπ_mem : π x ∈ I := by
            rw [mem_incorrectPositions_iff, Equiv.Perm.one_apply]
            exact fun hfix ↦ hπ_ne (π.injective hfix.symm)
          have hx' : x ∈ ({a, b} : Finset (Fin n)) := hIab ▸ hx
          have hσ_mem' : σ x ∈ ({a, b} : Finset (Fin n)) := hIab ▸ hσ_mem
          have hπ_mem' : π x ∈ ({a, b} : Finset (Fin n)) := hIab ▸ hπ_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hσ_mem' hπ_mem'
          rcases hx' with rfl | rfl <;> rcases hσ_mem' with h1' | h2' <;>
            rcases hπ_mem' with h3' | h4' <;> simp_all
        · have hfix : σ x = x := by
            simpa [σ] using (cyclicShift n).stepBy_apply_of_notMem I 1 hx
          rw [mem_incorrectPositions_iff, Equiv.Perm.one_apply, not_not] at hx
          exact congrArg Fin.val (hfix.trans hx)
      exact absurd hg2 ((S.winsIn_three_iff π).mp hW).2.1
    · by_cases h0 : (incorrectPositions (1 : Equiv.Perm (Fin n)) π).card = 0
      · rw [Finset.card_eq_zero, incorrectPositions_eq_empty_iff] at h0
        exact absurd h0.symm ((S.winsIn_three_iff π).mp hW).1
      · omega
  change A.card = _
  rw [hA_eq, Finset.card_eq_sum_card_fiberwise
    (f := fun π : Equiv.Perm (Fin n) ↦ π.fixedPointFinset.card)
    (t := Finset.Icc 1 (n - 3))
    (fun π hπ ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hπ).2.2.1,
      (Finset.mem_filter.mp hπ).2.2.2⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hk3⟩ := Finset.mem_Icc.mp hk
  rw [Finset.filter_filter]
  have hfib_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (S.WinsIn π 3 ∧ 1 ≤ π.fixedPointFinset.card ∧ π.fixedPointFinset.card ≤ n - 3) ∧
          π.fixedPointFinset.card = k) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        S.WinsIn π 3 ∧ π.fixedPointFinset.card = k := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hW, _, _⟩, hkc⟩ ↦ ⟨hW, hkc⟩,
      fun ⟨hW, hkc⟩ ↦ ⟨⟨hW, hkc ▸ hk1, hkc ▸ hk3⟩, hkc⟩⟩
  have hfib2 : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        S.WinsIn π 3 ∧ π.fixedPointFinset.card = k).card =
      ∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          S.WinsIn π 3 ∧ π.fixedPointFinset = K).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin n) ↦ π.fixedPointFinset)
      (t := Finset.powersetCard k (Finset.univ : Finset (Fin n)))
      (fun π hπ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.mem_filter.mp hπ).2.2⟩)]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    rw [Finset.filter_filter]
    congr 1; ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hK ⊢
    exact ⟨fun ⟨⟨hW, _⟩, hfix⟩ ↦ ⟨hW, hfix⟩, fun ⟨hW, hfix⟩ ↦ ⟨⟨hW, hfix ▸ hK.2⟩, hfix⟩⟩
  rw [hfib_eq, hfib2]
  have hterm : ∀ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        S.WinsIn π 3 ∧ π.fixedPointFinset = K).card =
      2 ^ (n - k) - (2 * (n - k) + 1) := by
    intro K hK
    have hKc := (Finset.mem_powersetCard.mp hK).2
    rw [card_fiber_fixedPointFinset_winsIn_three S hS (hKc ▸ hk1) (hKc ▸ hk3), hKc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private lemma choose_mul_succ_eq (m k : ℕ) :
    (m + 1).choose (k + 1) * (k + 1) = (m + 1) * m.choose k := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k'
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ m ih =>
    rcases k with _ | k'
    · simp
    · have hrec1 : (m + 2).choose (k' + 2) =
          (m + 1).choose (k' + 1) + (m + 1).choose (k' + 2) :=
        Nat.choose_succ_succ (m + 1) (k' + 1)
      have hrec2 : (m + 1).choose (k' + 1) = m.choose k' + m.choose (k' + 1) :=
        Nat.choose_succ_succ m k'
      have h1 := ih k'
      have h2 := ih (k' + 1)
      calc
        (m + 1 + 1).choose (k' + 1 + 1) * (k' + 1 + 1)
          = (m + 2).choose (k' + 2) * (k' + 2) := rfl
        _ = ((m + 1).choose (k' + 1) + (m + 1).choose (k' + 2)) * (k' + 2) := by rw [hrec1]
        _ = (m + 1).choose (k' + 1) * (k' + 1) + (m + 1).choose (k' + 1) +
              (m + 1).choose (k' + 2) * (k' + 2) := by ring
        _ = (m + 1) * m.choose k' + (m.choose k' + m.choose (k' + 1)) +
              (m + 1) * m.choose (k' + 1) := by rw [h1, h2, hrec2]
        _ = (m + 1 + 1) * (m.choose k' + m.choose (k' + 1)) := by ring
        _ = (m + 1 + 1) * (m + 1).choose (k' + 1) := by rw [← hrec2]

private lemma sum_range_choose_mul_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k) = 3 ^ n := by
  have h := (Commute.all 1 2).add_pow n
  simp only [one_pow, one_mul, show (1 : ℕ) + 2 = 3 from rfl, mul_comm (2 ^ _)] at h
  exact h.symm

private lemma sum_range_choose_mul_id (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * k = n * 2 ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · have hstep : ∀ k ∈ Finset.range (m + 2),
        (m + 1).choose k * k =
          if k = 0 then 0 else (m + 1) * m.choose (k - 1) := by
      intro k _
      rcases k with _ | k'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact choose_mul_succ_eq m k'
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_succ', ite_eq_left rfl, add_zero]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← Finset.mul_sum,
      Nat.sum_range_choose]

private lemma sum_range_choose_mul_sub (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k) = n * 2 ^ (n - 1) := by
  have hrev := Finset.sum_range_reflect (fun k ↦ n.choose k * k) (n + 1)
  have hcongr : ∀ k ∈ Finset.range (n + 1),
      n.choose (n + 1 - 1 - k) * (n + 1 - 1 - k) = n.choose k * (n - k) := by
    intro k hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hle]
  rw [Finset.sum_congr rfl hcongr] at hrev
  exact hrev.trans (sum_range_choose_mul_id n)

/-- Theorem 4.4 (integer/natural closed form): for any inductive strategy `S` of length `n ≥ 4`,
`2 * firstHitWinCount S 1 + (n + 2) * 2^(n + 1) = 2 * 3^n + n^2 + 5n + 2`. -/
theorem firstHitWinCount_one_eq {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) (hS : S.IsInductive) :
    2 * S.firstHitWinCount 1 + (n + 2) * 2 ^ (n + 1) = 2 * 3 ^ n + n ^ 2 + 5 * n + 2 := by
  rw [firstHitWinCount_one_eq_sum hn S hS]
  have hcast : ((∑ k ∈ Finset.Icc 1 (n - 3),
        n.choose k * (2 ^ (n - k) - (2 * (n - k) + 1)) : ℕ) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n - 3),
        (n.choose k : ℤ) * ((2 : ℤ) ^ (n - k) - (2 * ((n - k : ℕ) : ℤ) + 1)) := by
    push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hk3⟩ := Finset.mem_Icc.mp hk
    have hle : 2 * (n - k) + 1 ≤ 2 ^ (n - k) := by
      have hm : 3 ≤ n - k := by omega
      generalize n - k = r at hm ⊢
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction m with
      | zero => decide
      | succ m ih =>
        have h1 : 1 ≤ 2 ^ (m + 3) := Nat.one_le_two_pow
        have hstep : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by
          rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]; ring
        rw [hstep]
        omega
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hrange : Finset.range (n + 1) =
      insert 0 (insert (n - 2) (insert (n - 1) (insert n (Finset.Icc 1 (n - 3))))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hfull : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℤ) * ((2 : ℤ) ^ (n - k) - (2 * ((n - k : ℕ) : ℤ) + 1))) =
      (3 : ℤ) ^ n - 2 * ((n : ℤ) * 2 ^ (n - 1)) - 2 ^ n := by
    have h1 := congrArg (Nat.cast (R := ℤ)) (sum_range_choose_mul_two_pow n)
    have h2 := congrArg (Nat.cast (R := ℤ)) (sum_range_choose_mul_sub n)
    have h3 := congrArg (Nat.cast (R := ℤ)) (Nat.sum_range_choose n)
    push_cast at h1 h2 h3
    calc
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * ((2 : ℤ) ^ (n - k) - (2 * ((n - k : ℕ) : ℤ) + 1))
        = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (2 : ℤ) ^ (n - k)) -
            2 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((n - k : ℕ) : ℤ)) -
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) := by
          simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.mul_sum, mul_left_comm]
          ring
      _ = (3 : ℤ) ^ n - 2 * ((n : ℤ) * 2 ^ (n - 1)) - 2 ^ n := by rw [h1, h2, h3]
  rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)] at hfull
  have hch_n2 : n.choose (n - 2) = n.choose 2 := by
    rw [← Nat.choose_symm (by omega : 2 ≤ n)]
  have hch_n1 : n.choose (n - 1) = n := by
    rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
  have hchoose2 : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hdiv := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hdiv_z := congrArg (Nat.cast (R := ℤ)) hdiv
    rw [Nat.choose_two_right]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hdiv_z ⊢
    linarith
  have hchoose2' : 2 * (n.choose 2 : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := by
    linarith [hchoose2, show (n : ℤ) * ((n : ℤ) - 1) = (n : ℤ) ^ 2 - (n : ℤ) by ring]
  have hpow_n1 : (2 : ℤ) ^ (n + 1) = 4 * (2 : ℤ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 4 + 1 = (m + 3) + 2 by omega, show m + 4 - 1 = m + 3 by omega, pow_succ, pow_succ]
    ring
  have hprod_n1 : ((n : ℤ) + 2) * (2 : ℤ) ^ (n + 1) =
      4 * ((n : ℤ) * (2 : ℤ) ^ (n - 1)) + 8 * (2 : ℤ) ^ (n - 1) := by
    rw [hpow_n1]; ring
  have hpow_n : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 4 - 1 = m + 3 by omega, pow_succ]
    ring
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    show n - (n - 2) = 2 by omega, show n - (n - 1) = 1 by omega, Nat.sub_self,
    Nat.choose_self, hch_n2, hch_n1] at hfull
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, Nat.cast_mul, hcast]
  push_cast
  norm_num at hfull
  linarith [hfull, hchoose2', hprod_n1, hpow_n]

/-- Theorem 4.4 (rational form): for any inductive strategy `S` of length `n ≥ 4`,
`|\{\pi \mid \rho_S(\pi) = 1\}| = 1 - 2^{n+1} + 3^n + n^2 / 2 + 5n / 2 - n \cdot 2^n`. -/
theorem firstHitWinCount_one_rat_eq {n : ℕ} (hn : 4 ≤ n) (S : Strategy n) (hS : S.IsInductive) :
    (S.firstHitWinCount 1 : ℚ) =
      1 - 2 ^ (n + 1) + 3 ^ n + (n : ℚ) ^ 2 / 2 + 5 * (n : ℚ) / 2 - (n : ℚ) * 2 ^ n := by
  have hid := congrArg (Nat.cast (R := ℚ)) (firstHitWinCount_one_eq hn S hS)
  push_cast at hid
  have hpow : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_succ]; ring
  have hhalf : (S.firstHitWinCount 1 : ℚ) =
      ((2 * 3 ^ n + (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) - ((n : ℚ) + 2) * 2 ^ (n + 1)) / 2 := by
    linarith
  rw [hhalf, hpow]
  ring

end InductiveRhoOne

end Papers.arxiv_2506_23452
