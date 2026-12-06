/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Lonely passengers: a
   short proof", arXiv:2503.05363 (v2), https://arxiv.org/abs/2503.05363, DOI:
   https://doi.org/10.1214/25-ECP722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
module

public import Papers.arxiv_2503_05363.Definitions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Papers.arxiv_2503_05363.Coupling
import Papers.arxiv_2503_05363.Theorem1

/-!
# Theorem 2: Stochastic Dominance for Lonely Passengers

Formalizes Theorem 2 of John Haslegrave's *Lonely passengers: a short proof*
(`arXiv:2503.05363v2`, Section 2):
for every `n ≥ 2` and `k ≥ 1`, `L_n^(k+1) ≻ L_n^(k)`, i.e., `p_{n,k,r} ≤ p_{n,k+1,r}` for all
`r : ℕ` with strict inequality at `r = 1` (by Theorem 1).

Note on the proof of Theorem 2: in the definition of the event `D` in Section 2 of the paper,
condition (iii) states `J(σ) > 1`. When `r - ℓ = 1` and `m ≥ 3`, the constructed configuration `τ`
has `m + ℓ - r = m - 1 ≥ 2` passengers on bus `Y_1` and hence `J(τ) = 1`, while still belonging
to `A_r \ A'_r` (since `X_{Y_1}(τ) = m - 1 ≥ 2` implies `X'_{Y_1}(τ) = m ≥ 3 ≠ 1`). Our definition
of `eventD` allows `J(τ) = 1` in the `initLonelyCount = r - 1` branch, keeping the `D_{m,ℓ}`
pairwise disjoint and contained in `A_r \ A'_r`.
-/

namespace Papers.arxiv_2503_05363

/-- Index set `P = {(m, ℓ) : 2 ≤ m ≤ n, ℓ < r, r - ℓ ≤ m}`. -/
private def indexP (n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 n ×ˢ Finset.range r).filter fun p => r - p.2 ≤ p.1

/-- Buses `s ∈ [k]` that initially have `0` passengers and receive exactly `1` reassigned
passenger among the first `m` entries of `σ.2`. -/
private def gainedBuses {n k : ℕ} (σ : Config n k) (m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun s : Fin k =>
    busCount σ.1 s.castSucc = 0 ∧
    (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).card = 1

/-- Event `D'_{m,ℓ}` from Section 2. -/
private def eventD' (n k r m ℓ : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.1 (Fin.last k) = m ∧
    initLonelyCount σ.1 = ℓ ∧
    r - ℓ ≤ (gainedBuses σ m).card ∧
    ((gainedBuses σ m).card = r - ℓ →
      ∀ j : Fin n, j.val < m → busCount σ.1 (σ.2 j).castSucc ≠ 1)

/-- Predicate that index `j < m` is the unique index `< m` mapped to an initially empty bus. -/
private def isUniqueEmptyIdx {n k : ℕ} (σ : Config n k) (m : ℕ) (hm : m ≤ n) (j : Fin m) : Prop :=
  let jn : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  busCount σ.1 (σ.2 jn).castSucc = 0 ∧
    ∀ j' : Fin n, j'.val < m → σ.2 j' = σ.2 jn → j'.val = j.val

private instance {n k : ℕ} (σ : Config n k) (m : ℕ) (hm : m ≤ n) (j : Fin m) :
    Decidable (isUniqueEmptyIdx σ m hm j) := by
  unfold isUniqueEmptyIdx
  infer_instance

/-- Event `E_{m,ℓ,S}` from Section 2: `D'_{m,ℓ}` where every `j ∈ S` satisfies
`isUniqueEmptyIdx`. -/
private def eventE (n k r m ℓ : ℕ) (hm : m ≤ n) (S : Finset (Fin m)) : Finset (Config n k) :=
  (eventD' n k r m ℓ).filter fun σ => ∀ j ∈ S, isUniqueEmptyIdx σ m hm j

/-- The initial prefix `{0, ..., t - 1} ⊆ Fin m`. -/
private def initPrefixSet (m t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => j.val < t

private lemma card_initPrefixSet {m t : ℕ} (ht : t ≤ m) : (initPrefixSet m t).card = t :=
  card_fin_lt ht

/-- Zero-indexed `J₀(σ)`: least `j < n` with `X_{Y_j} ≠ 1`, or `n` if no such `j` exists. -/
private def firstNonLonely {n k : ℕ} (σ : Config n k) : ℕ :=
  let S := Finset.univ.filter fun j : Fin n => busCount σ.1 (σ.2 j).castSucc ≠ 1
  if h : S.Nonempty then (S.min' h).val else n

private lemma firstNonLonely_le {n k : ℕ} (σ : Config n k) : firstNonLonely σ ≤ n := by
  unfold firstNonLonely
  dsimp only
  split_ifs with h
  · exact le_of_lt (Finset.min' _ h).isLt
  · exact le_rfl

private lemma firstNonLonely_spec {n k : ℕ} (σ : Config n k) (h : firstNonLonely σ < n) :
    busCount σ.1 (σ.2 ⟨firstNonLonely σ, h⟩).castSucc ≠ 1 := by
  unfold firstNonLonely at h ⊢
  dsimp only at h ⊢
  split_ifs at h with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simpa [hne] using hmem
  · omega

private lemma busCount_eq_one_of_lt_firstNonLonely {n k : ℕ} (σ : Config n k) {j : Fin n}
    (hj : j.val < firstNonLonely σ) :
    busCount σ.1 (σ.2 j).castSucc = 1 := by
  by_contra hne
  have hmem : j ∈ Finset.univ.filter (fun i : Fin n => busCount σ.1 (σ.2 i).castSucc ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
  have hnonempty : (Finset.univ.filter
      (fun i : Fin n => busCount σ.1 (σ.2 i).castSucc ≠ 1)).Nonempty := ⟨j, hmem⟩
  have hle : (Finset.min' _ hnonempty).val ≤ j.val := Finset.min'_le _ j hmem
  have hdef : firstNonLonely σ = (Finset.min' _ hnonempty).val := by
    unfold firstNonLonely
    simp only [hnonempty, ↓reduceDIte]
  omega

private lemma firstNonLonely_eq_of_min {n k : ℕ} (σ : Config n k) (j₀ : Fin n)
    (hne : busCount σ.1 (σ.2 j₀).castSucc ≠ 1)
    (hlt : ∀ j : Fin n, j.val < j₀.val → busCount σ.1 (σ.2 j).castSucc = 1) :
    firstNonLonely σ = j₀.val := by
  have hmem : j₀ ∈ Finset.univ.filter (fun i : Fin n => busCount σ.1 (σ.2 i).castSucc ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩
  have hnonempty : (Finset.univ.filter
      (fun i : Fin n => busCount σ.1 (σ.2 i).castSucc ≠ 1)).Nonempty := ⟨j₀, hmem⟩
  unfold firstNonLonely
  simp only [hnonempty, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.min'_le _ j₀ hmem
  · by_contra hlt'
    push Not at hlt'
    have hmin_mem := Finset.min'_mem _ hnonempty
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
    exact hmin_mem (hlt _ hlt')

/-- Event `D_{m,ℓ}` from Section 2 (with the `J₀ = 0` branch included when `initLonelyCount = r - 1`
and `m ≥ 3`). -/
private def eventD (n k r m ℓ : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.1 (Fin.last k) = 1 ∧
    ∃ hJ : firstNonLonely σ < n,
      (∀ j₁ j₂ : Fin n, j₁.val < firstNonLonely σ → j₂.val < firstNonLonely σ →
        σ.2 j₁ = σ.2 j₂ → j₁ = j₂) ∧
      ((initLonelyCount σ.1 = r - 1 ∧
          (firstNonLonely σ + 1) + busCount σ.1 (σ.2 ⟨firstNonLonely σ, hJ⟩).castSucc = m ∧
          (firstNonLonely σ + 1) + ℓ = r) ∨
        (initLonelyCount σ.1 = r ∧
          firstNonLonely σ + 1 = m ∧
          (firstNonLonely σ + 1) + ℓ = r + 1))

private lemma sdiff_subset_biUnion_eventD' {n k r : ℕ} (hr : 2 ≤ r) :
    eventA' n k r \ eventA n k r ⊆ (indexP n r).biUnion fun p => eventD' n k r p.1 p.2 := by
  intro σ hσ
  rw [Finset.mem_sdiff] at hσ
  simp only [eventA', eventA, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ
  obtain ⟨hge, hlt⟩ := hσ
  set m := busCount σ.1 (Fin.last k)
  set ℓ := initLonelyCount σ.1
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with hm0 | hm1
    · have hreass_eq : ∀ i : Fin k, busCount (reassign σ) i = busCount σ.1 i.castSucc := by
        intro i
        rw [busCount_reassign]
        have : Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = i) = ∅ := by
          ext j; simp [hm0]
        rw [this, Finset.card_empty, add_zero]
      have hlone_eq : lonelyCount (reassign σ) = lonelyCount σ.1 := by
        rw [lonelyCount_succ]
        simp only [show busCount σ.1 (Fin.last k) ≠ 1 by omega, ↓reduceIte, add_zero]
        unfold lonelyCount initLonelyCount
        congr 1; ext i; simp [hreass_eq i]
      omega
    · have hn_pos : 0 < n := by
        have := lonelyCount_le_passengers (reassign σ)
        omega
      let j0 : Fin n := ⟨0, hn_pos⟩
      have hreass_le : lonelyCount (reassign σ) ≤ ℓ + 1 := by
        have hsub : Finset.univ.filter (fun i : Fin k => busCount (reassign σ) i = 1) ⊆
            insert (σ.2 j0)
              (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1)) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases heq : i = σ.2 j0
          · rw [heq]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [busCount_reassign] at hi
            have h0 : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = i)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _ ⟨hj, hji⟩
              have hj0 : j = j0 := Fin.ext (by simp [j0]; omega)
              exact heq (hj0 ▸ hji).symm
            change busCount σ.1 i.castSucc +
                (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = i)).card = 1 at hi
            omega
        calc
          lonelyCount (reassign σ)
            ≤ (insert (σ.2 j0) (Finset.univ.filter
                (fun i : Fin k => busCount σ.1 i.castSucc = 1))).card := Finset.card_le_card hsub
          _ ≤ ℓ + 1 := Finset.card_insert_le _ _
      have hlone_init : lonelyCount σ.1 = ℓ + 1 := by
        rw [lonelyCount_succ]
        simp only [show busCount σ.1 (Fin.last k) = 1 from hm1, ↓reduceIte]
        rfl
      omega
  have hm_le : m ≤ n := by
    simpa [m, busCount] using
      Finset.card_le_univ (Finset.univ.filter (fun p : Fin n => σ.1 p = Fin.last k))
  have hl_lt : ℓ < r := by
    have : lonelyCount σ.1 = ℓ := by
      rw [lonelyCount_succ]
      simp only [show busCount σ.1 (Fin.last k) ≠ 1 by omega, ↓reduceIte, add_zero]
      rfl
    omega
  let L := Finset.univ.filter fun i : Fin k =>
    busCount σ.1 i.castSucc = 1 ∧ busCount (reassign σ) i ≠ 1
  let G := gainedBuses σ m
  have hG_eq : G = Finset.univ.filter fun s : Fin k =>
      busCount σ.1 s.castSucc = 0 ∧ busCount (reassign σ) s = 1 := by
    ext s
    simp only [G, gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [busCount_reassign]
    change (busCount σ.1 s.castSucc = 0 ∧
        (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).card = 1) ↔
      (busCount σ.1 s.castSucc = 0 ∧
        busCount σ.1 s.castSucc +
          (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).card = 1)
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hbal : lonelyCount (reassign σ) + L.card = ℓ + G.card := by
    let S_old := Finset.univ.filter fun i : Fin k => busCount σ.1 i.castSucc = 1
    let S_new := Finset.univ.filter fun i : Fin k => busCount (reassign σ) i = 1
    have hL_eq : L = S_old \ S_new := by
      ext i; simp [L, S_old, S_new]
    have hG_sdiff : G = S_new \ S_old := by
      rw [hG_eq]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S_new, S_old]
      rw [busCount_reassign]
      constructor
      · rintro ⟨h0, h1⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, hne1⟩; exact ⟨by omega, h1⟩
    rw [hL_eq, hG_sdiff]
    have h1 := Finset.card_sdiff_add_card_inter S_old S_new
    have h2 := Finset.card_sdiff_add_card_inter S_new S_old
    rw [Finset.inter_comm] at h2
    change S_new.card + (S_old \ S_new).card = S_old.card + (S_new \ S_old).card
    omega
  have hG_ge : r - ℓ ≤ G.card := by omega
  have hG_le_m : G.card ≤ m := by
    let idxM := Finset.univ.filter fun j : Fin n => j.val < m
    have hidxM_card : idxM.card = m := card_fin_lt hm_le
    have hsub : G ⊆ idxM.image σ.2 := by
      intro s hs
      simp only [G, gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hs.2]; decide)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩, hj.2⟩
    calc
      G.card ≤ (idxM.image σ.2).card := Finset.card_le_card hsub
      _ ≤ idxM.card := Finset.card_image_le
      _ = m := hidxM_card
  rw [Finset.mem_biUnion]
  refine ⟨(m, ℓ), ?_, ?_⟩
  · simp only [indexP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨⟨hm_ge2, hm_le⟩, hl_lt⟩, le_trans hG_ge hG_le_m⟩
  · simp only [eventD', Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨rfl, rfl, hG_ge, ?_⟩
    intro hGeq j hj h1
    have hGeq' : G.card = r - ℓ := hGeq
    have hL0 : L.card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hL0
    have hnotL := hL0 (Finset.mem_univ (σ.2 j))
    push Not at hnotL
    have hreass1 : busCount (reassign σ) (σ.2 j) = 1 := hnotL h1
    rw [busCount_reassign, h1] at hreass1
    let cnt := (Finset.univ.filter (fun j' : Fin n => j'.val < m ∧ σ.2 j' = σ.2 j)).card
    have hpos : 0 < cnt :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, rfl⟩⟩
    have hsum1 : 1 + cnt = 1 := hreass1
    omega

private lemma card_eventE_eq {n k r m ℓ : ℕ} (hm : m ≤ n) {S : Finset (Fin m)}
    (hS : S.card = r - ℓ) (ht : r - ℓ ≤ m) :
    (eventE n k r m ℓ hm S).card =
      (eventE n k r m ℓ hm (initPrefixSet m (r - ℓ))).card := by
  set P₀ := initPrefixSet m (r - ℓ)
  have hP₀ : P₀.card = r - ℓ := card_initPrefixSet ht
  have heq_in : Fintype.card {x : Fin m // x ∈ P₀} = Fintype.card {x : Fin m // x ∈ S} := by
    simp [Fintype.card_coe, hP₀, hS]
  have heq_out : Fintype.card {x : Fin m // x ∉ P₀} = Fintype.card {x : Fin m // x ∉ S} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hP₀, hS]
  let e_in : {x : Fin m // x ∈ P₀} ≃ {x : Fin m // x ∈ S} := Fintype.equivOfCardEq heq_in
  let e_out : {x : Fin m // x ∉ P₀} ≃ {x : Fin m // x ∉ S} := Fintype.equivOfCardEq heq_out
  let πm : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ P₀)).symm.trans
      ((Equiv.sumCongr e_in e_out).trans (Equiv.sumCompl (· ∈ S)))
  have hπm_mem : ∀ j : Fin m, πm j ∈ S ↔ j ∈ P₀ := by
    intro j
    by_cases hj : j ∈ P₀
    · have : πm j = (e_in ⟨j, hj⟩).val := by
        simp [πm, hj]
      rw [this]
      exact iff_of_true (e_in ⟨j, hj⟩).property hj
    · have : πm j = (e_out ⟨j, hj⟩).val := by
        simp [πm, hj]
      rw [this]
      exact iff_of_false (e_out ⟨j, hj⟩).property hj
  let πn : Equiv.Perm (Fin n) :=
    { toFun := fun j =>
        if hj : j.val < m then ⟨(πm ⟨j.val, hj⟩).val, lt_of_lt_of_le (πm _).isLt hm⟩ else j
      invFun := fun j =>
        if hj : j.val < m then ⟨(πm.symm ⟨j.val, hj⟩).val, lt_of_lt_of_le (πm.symm _).isLt hm⟩
        else j
      left_inv := fun j => by
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceDIte, Fin.ext_iff]
          simp only [(πm ⟨j.val, hj⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
        · simp [hj]
      right_inv := fun j => by
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceDIte, Fin.ext_iff]
          simp only [(πm.symm ⟨j.val, hj⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
        · simp [hj] }
  have hπn_lt : ∀ j : Fin n, (πn j).val < m ↔ j.val < m := by
    intro j
    by_cases hj : j.val < m
    · simp only [πn, Equiv.coe_fn_mk, hj, ↓reduceDIte]
      exact iff_of_true (πm ⟨j.val, hj⟩).isLt trivial
    · simp [πn, hj]
  have hπn_symm_lt : ∀ j : Fin n, (πn.symm j).val < m ↔ j.val < m := by
    intro j
    by_cases hj : j.val < m
    · simp only [πn, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
      exact iff_of_true (πm.symm ⟨j.val, hj⟩).isLt trivial
    · simp [πn, hj]
  have hcnt_eq : ∀ (σ : Config n k) (s : Fin k),
      (Finset.univ.filter (fun j : Fin n => j.val < m ∧ (σ.2 ∘ πn) j = s)).card =
        (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).card := by
    intro σ s
    refine Finset.card_bij (fun j _ => πn j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hj ⊢
      exact ⟨(hπn_lt j).2 hj.1, hj.2⟩
    · intro j₁ _ j₂ _ h; exact πn.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨πn.symm j, ?_, πn.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
        πn.apply_symm_apply]
      exact ⟨(hπn_symm_lt j).2 hj.1, hj.2⟩
  have hgained_eq : ∀ σ : Config n k, gainedBuses (σ.1, σ.2 ∘ πn) m = gainedBuses σ m := by
    intro σ
    ext s
    simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and, hcnt_eq]
  have hD'_iff : ∀ σ : Config n k, (σ.1, σ.2 ∘ πn) ∈ eventD' n k r m ℓ ↔ σ ∈ eventD' n k r m ℓ := by
    intro σ
    simp only [eventD', Finset.mem_filter, Finset.mem_univ, true_and, hgained_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun hg j hj => ?_⟩
      have := h4 hg (πn.symm j) ((hπn_symm_lt j).2 hj)
      simpa [Function.comp] using this
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun hg j hj => h4 hg (πn j) ((hπn_lt j).2 hj)⟩
  refine Finset.card_bij (fun σ _ => (σ.1, σ.2 ∘ πn)) ?_ ?_ ?_
  · intro σ hσ
    simp only [eventE, Finset.mem_filter] at hσ ⊢
    refine ⟨(hD'_iff σ).2 hσ.1, ?_⟩
    intro j hj
    have hπj : πm j ∈ S := (hπm_mem j).2 hj
    obtain ⟨h0, huniq⟩ := hσ.2 (πm j) hπj
    refine ⟨?_, ?_⟩
    · have hval : πn ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
          ⟨(πm j).val, lt_of_lt_of_le (πm j).isLt hm⟩ := by
        simp [πn, j.isLt]
      simpa [Function.comp, hval] using h0
    · intro j' hj' hjeq
      have hval : πn ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
          ⟨(πm j).val, lt_of_lt_of_le (πm j).isLt hm⟩ := by
        simp [πn, j.isLt]
      have hjeq' : σ.2 (πn j') = σ.2 ⟨(πm j).val, lt_of_lt_of_le (πm j).isLt hm⟩ := by
        simpa [Function.comp, hval] using hjeq
      have hveq : (πn j').val = (πm j).val := huniq (πn j') ((hπn_lt j').2 hj') hjeq'
      have hfin : πm ⟨j'.val, hj'⟩ = πm j := Fin.ext (by simpa [πn, hj'] using hveq)
      exact congrArg Fin.val (πm.injective hfin)
  · intro σ₁ _ σ₂ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 (funext fun p => ?_)
    have := congrFun h2 (πn.symm p)
    simpa [Function.comp] using this
  · intro τ hτ
    refine ⟨(τ.1, τ.2 ∘ πn.symm), ?_, ?_⟩
    · have hback : ((τ.1, τ.2 ∘ πn.symm).1, (τ.1, τ.2 ∘ πn.symm).2 ∘ πn) = τ := by
        refine Prod.ext rfl (funext fun p => ?_)
        simp [Function.comp]
      simp only [eventE, Finset.mem_filter] at hτ ⊢
      refine ⟨(hD'_iff _).1 (hback.symm ▸ hτ.1), ?_⟩
      intro j hj
      have hjP₀ : πm.symm j ∈ P₀ := (hπm_mem (πm.symm j)).1 (by simpa using hj)
      obtain ⟨h0, huniq⟩ := hτ.2 (πm.symm j) hjP₀
      refine ⟨?_, ?_⟩
      · have hval : πn.symm ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
            ⟨(πm.symm j).val, lt_of_lt_of_le (πm.symm j).isLt hm⟩ := by
          simp [πn, j.isLt]
        simpa [Function.comp, hval] using h0
      · intro j' hj' hjeq
        have hval : πn.symm ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
            ⟨(πm.symm j).val, lt_of_lt_of_le (πm.symm j).isLt hm⟩ := by
          simp [πn, j.isLt]
        have hjeq' : τ.2 (πn.symm j') =
            τ.2 ⟨(πm.symm j).val, lt_of_lt_of_le (πm.symm j).isLt hm⟩ := by
          simpa [Function.comp, hval] using hjeq
        have hveq : (πn.symm j').val = (πm.symm j).val :=
          huniq (πn.symm j') ((hπn_symm_lt j').2 hj') hjeq'
        have hfin : πm.symm ⟨j'.val, hj'⟩ = πm.symm j := Fin.ext (by simpa [πn, hj'] using hveq)
        exact congrArg Fin.val (πm.symm.injective hfin)
    · refine Prod.ext rfl (funext fun p => ?_)
      simp [Function.comp]

private lemma card_eventD'_le {n k r m ℓ : ℕ} (hp : (m, ℓ) ∈ indexP n r) :
    (eventD' n k r m ℓ).card ≤
      m.choose (r - ℓ) *
        (eventE n k r m ℓ
          (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
          (initPrefixSet m (r - ℓ))).card := by
  have hm_le : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
  have ht_le : r - ℓ ≤ m := (Finset.mem_filter.mp hp).2
  let subsets := Finset.powersetCard (r - ℓ) (Finset.univ : Finset (Fin m))
  have hcov : eventD' n k r m ℓ ⊆ subsets.biUnion (eventE n k r m ℓ hm_le) := by
    intro σ hσ
    have hmem := hσ
    simp only [eventD', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, _, hGge, _⟩ := hmem
    obtain ⟨G₀, hG₀_sub, hG₀_card⟩ := Finset.exists_subset_card_eq hGge
    let idxOf : (s : Fin k) → s ∈ G₀ → Fin m := fun s hs =>
      have hsG : s ∈ gainedBuses σ m := hG₀_sub hs
      have hcard1 : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).card = 1 :=
        (Finset.mem_filter.mp hsG).2.2
      have hne : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).Nonempty :=
        Finset.card_pos.mp (by omega)
      let j := Finset.min' _ hne
      have hj : j.val < m := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.1
      ⟨j.val, hj⟩
    have hidx_val : ∀ (s : Fin k) (hs : s ∈ G₀),
        σ.2 ⟨(idxOf s hs).val, lt_of_lt_of_le (idxOf s hs).isLt hm_le⟩ = s := by
      intro s hs
      have hsG : s ∈ gainedBuses σ m := hG₀_sub hs
      have hcard1 := (Finset.mem_filter.mp hsG).2.2
      have hne : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.2 j = s)).Nonempty :=
        Finset.card_pos.mp (by omega)
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
    let S : Finset (Fin m) := G₀.attach.image (fun x => idxOf x.val x.property)
    have hS_card : S.card = r - ℓ := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, hG₀_card]
      · intro x₁ x₂ heq
        ext
        have h1 := hidx_val x₁.val x₁.property
        have h2 := hidx_val x₂.val x₂.property
        have hfin : (⟨(idxOf x₁.val x₁.property).val,
            lt_of_lt_of_le (idxOf x₁.val x₁.property).isLt hm_le⟩ : Fin n) =
            ⟨(idxOf x₂.val x₂.property).val,
            lt_of_lt_of_le (idxOf x₂.val x₂.property).isLt hm_le⟩ :=
          Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
        rw [← h1, ← h2, hfin]
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
    simp only [eventE, Finset.mem_filter]
    refine ⟨hσ, ?_⟩
    intro j hj
    obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hj
    have hsG : s ∈ gainedBuses σ m := hG₀_sub hs
    simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and] at hsG
    have hval := hidx_val s hs
    refine ⟨by rw [hval]; exact hsG.1, ?_⟩
    intro j' hj' hjeq
    rw [hval] at hjeq
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsG.2
    have hmem1 : j' ∈ Finset.univ.filter (fun x : Fin n => x.val < m ∧ σ.2 x = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj', hjeq⟩
    have hmem2 : (⟨(idxOf s hs).val, lt_of_lt_of_le (idxOf s hs).isLt hm_le⟩ : Fin n) ∈
        Finset.univ.filter (fun x : Fin n => x.val < m ∧ σ.2 x = s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (idxOf s hs).isLt, hval⟩
    rw [ha, Finset.mem_singleton] at hmem1 hmem2
    exact congrArg Fin.val (hmem1.trans hmem2.symm)
  calc
    (eventD' n k r m ℓ).card
      ≤ (subsets.biUnion (eventE n k r m ℓ hm_le)).card := Finset.card_le_card hcov
    _ ≤ ∑ S ∈ subsets, (eventE n k r m ℓ hm_le S).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ subsets, (eventE n k r m ℓ hm_le (initPrefixSet m (r - ℓ))).card := by
        refine Finset.sum_congr rfl fun S hS => ?_
        exact card_eventE_eq hm_le (Finset.mem_powersetCard.mp hS).2 ht_le
    _ = subsets.card * (eventE n k r m ℓ hm_le (initPrefixSet m (r - ℓ))).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = m.choose (r - ℓ) * (eventE n k r m ℓ hm_le (initPrefixSet m (r - ℓ))).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma eventD_subset_sdiff {n k r m ℓ : ℕ} (hr : 2 ≤ r) (hp : (m, ℓ) ∈ indexP n r) :
    eventD n k r m ℓ ⊆ eventA n k r \ eventA' n k r := by
  have hm_ge2 : 2 ≤ m := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
  intro σ hσ
  simp only [eventD, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨hlast, hJ, _, hbranch⟩ := hσ
  have hn_pos : 0 < n := by omega
  let j0 : Fin n := ⟨0, hn_pos⟩
  rw [Finset.mem_sdiff]
  constructor
  · simp only [eventA, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [lonelyCount_succ, hlast]
    simp only [↓reduceIte]
    rcases hbranch with ⟨hinit, _, _⟩ | ⟨hinit, _, _⟩ <;> omega
  · simp only [eventA', Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hreass_other : ∀ i : Fin k, i ≠ σ.2 j0 →
        busCount (reassign σ) i = busCount σ.1 i.castSucc := by
      intro i hi
      rw [busCount_reassign, hlast]
      have h0 : (Finset.univ.filter (fun j : Fin n => j.val < 1 ∧ σ.2 j = i)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨hj, hji⟩
        have : j = j0 := Fin.ext (by simp [j0]; omega)
        exact hi (this ▸ hji).symm
      rw [h0, add_zero]
    have hreass_j0 : busCount (reassign σ) (σ.2 j0) = busCount σ.1 (σ.2 j0).castSucc + 1 := by
      rw [busCount_reassign, hlast]
      congr 1
      rw [Finset.card_eq_one]
      refine ⟨j0, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hj, _⟩ => Fin.ext (by simp [j0]; omega),
        fun h => by subst h; exact ⟨Nat.zero_lt_one, rfl⟩⟩
    have hsub_erase :
        Finset.univ.filter (fun i : Fin k => busCount (reassign σ) i = 1) ⊆
          (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1)).erase (σ.2 j0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases heq : i = σ.2 j0
      · subst heq
        rw [hreass_j0] at hi
        have hzero : busCount σ.1 (σ.2 j0).castSucc = 0 := by omega
        exfalso
        rcases hbranch with ⟨_, hsum, _⟩ | ⟨_, hJeq, _⟩
        · by_cases hJ0 : firstNonLonely σ = 0
          · have hfin : (⟨firstNonLonely σ, hJ⟩ : Fin n) = j0 := Fin.ext (by simp [j0, hJ0])
            rw [hfin, hzero, hJ0] at hsum
            omega
          · have := busCount_eq_one_of_lt_firstNonLonely σ (j := j0) (by simp [j0]; omega)
            omega
        · have := busCount_eq_one_of_lt_firstNonLonely σ (j := j0) (by simp [j0]; omega)
          omega
      · rw [Finset.mem_erase]
        refine ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
        rw [← hreass_other i heq]
        exact hi
    rcases hbranch with ⟨hinit, _, _⟩ | ⟨hinit, hJeq, _⟩
    · calc
        lonelyCount (reassign σ)
          ≤ ((Finset.univ.filter
              (fun i : Fin k => busCount σ.1 i.castSucc = 1)).erase (σ.2 j0)).card :=
            Finset.card_le_card hsub_erase
        _ ≤ (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1)).card :=
            Finset.card_erase_le
        _ = r - 1 := hinit
        _ < r := by omega
    · have hj0_one : busCount σ.1 (σ.2 j0).castSucc = 1 :=
        busCount_eq_one_of_lt_firstNonLonely σ (j := j0) (by simp [j0]; omega)
      have hmem : σ.2 j0 ∈ Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_one⟩
      calc
        lonelyCount (reassign σ)
          ≤ ((Finset.univ.filter
              (fun i : Fin k => busCount σ.1 i.castSucc = 1)).erase (σ.2 j0)).card :=
            Finset.card_le_card hsub_erase
        _ = (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1)).card - 1 :=
            Finset.card_erase_of_mem hmem
        _ = r - 1 := by change initLonelyCount σ.1 - 1 = r - 1; rw [hinit]
        _ < r := by omega

private lemma eventD_pairwiseDisjoint {n k r : ℕ} (hr : 2 ≤ r) :
    (indexP n r : Set (ℕ × ℕ)).PairwiseDisjoint fun p => eventD n k r p.1 p.2 := by
  rintro ⟨m₁, ℓ₁⟩ _ ⟨m₂, ℓ₂⟩ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro σ h₁ h₂
  simp only [eventD, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  obtain ⟨_, hJ₁, _, hb₁⟩ := h₁
  obtain ⟨_, hJ₂, _, hb₂⟩ := h₂
  rcases hb₁ with ⟨hi₁, hm₁, hl₁⟩ | ⟨hi₁, hm₁, hl₁⟩
  · rcases hb₂ with ⟨hi₂, hm₂, hl₂⟩ | ⟨hi₂, _, _⟩
    · exact hne (Prod.ext (hm₁.symm.trans hm₂) (by omega))
    · omega
  · rcases hb₂ with ⟨hi₂, _, _⟩ | ⟨hi₂, hm₂, hl₂⟩
    · omega
    · exact hne (Prod.ext (hm₁.symm.trans hm₂) (by omega))

/-- Core injection of Theorem 2:
`m.descFactorial (r - ℓ) * |E_{m,ℓ,[r-ℓ]}| ≤ |D_{m,ℓ}|`. -/
private lemma descFactorial_mul_card_eventE_le {n k r m ℓ : ℕ} (hr : 2 ≤ r)
    (hp : (m, ℓ) ∈ indexP n r) :
    m.descFactorial (r - ℓ) *
      (eventE n k r m ℓ (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
        (initPrefixSet m (r - ℓ))).card ≤
      (eventD n k r m ℓ).card := by
  have hm_ge2 : 2 ≤ m := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
  have hm_le : m ≤ n := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
  have hl_lt : ℓ < r := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  have ht_le : r - ℓ ≤ m := (Finset.mem_filter.mp hp).2
  set t := r - ℓ
  have ht_pos : 1 ≤ t := by omega
  have ht_le_n : t ≤ n := le_trans ht_le hm_le
  let E₀ := eventE n k r m ℓ hm_le (initPrefixSet m t)
  let validTuples (σ : Config n k) : Finset (Fin t → Fin n) :=
    Finset.univ.filter fun u : Fin t → Fin n =>
      Function.Injective u ∧ ∀ i : Fin t, u i ∈ lastBusPassengers σ.1
  have hvalid_card : ∀ σ ∈ E₀, (validTuples σ).card = m.descFactorial t := by
    intro σ hσ
    have hlast : (lastBusPassengers σ.1).card = m :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2.1
    have hcard_emb : Fintype.card (Fin t ↪ {p : Fin n // p ∈ lastBusPassengers σ.1}) =
        m.descFactorial t := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hlast]
    rw [← hcard_emb, ← Finset.card_univ]
    refine Finset.card_bij
      (fun u hu =>
        ⟨fun i => ⟨u i, (Finset.mem_filter.mp hu).2.2 i⟩,
         fun i₁ i₂ h => (Finset.mem_filter.mp hu).2.1 (congrArg Subtype.val h)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ h => by
        funext i
        exact congrArg (fun e => (e i).val) h)
      (fun e _ => ⟨fun i => (e i).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i₁ i₂ h => e.injective (Subtype.ext h), fun i => (e i).property⟩,
        by ext i; rfl⟩)
  let sigFin := E₀.sigma validTuples
  have hsig_card : sigFin.card = m.descFactorial t * E₀.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hvalid_card, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [← hsig_card]
  -- Constructive forward map `(σ, u) ↦ τ`:
  -- leave `u 0` on `Fin.last k`, put `u (j + 1)` on `σ.2 j` for `j < t - 1`,
  -- and put all remaining passengers of `lastBusPassengers σ.1` on `σ.2 (t - 1)`.
  let jLast : Fin n := ⟨t - 1, by omega⟩
  let moveFun (σ : Config n k) (u : Fin t → Fin n) : Fin n → Fin (k + 1) :=
    fun p =>
      if hlast : σ.1 p = Fin.last k then
        if h0 : p = u ⟨0, ht_pos⟩ then
          Fin.last k
        else if hex : ∃ i : Fin t, 0 < i.val ∧ u i = p then
          let i := Classical.choose hex
          (σ.2 ⟨i.val - 1, by omega⟩).castSucc
        else
          (σ.2 jLast).castSucc
      else
        σ.1 p
  -- Helper lemmas about `moveFun` for `(σ, u) ∈ sigFin`
  have hE₀_props : ∀ σ ∈ E₀,
      busCount σ.1 (Fin.last k) = m ∧
      initLonelyCount σ.1 = ℓ ∧
      r - ℓ ≤ (gainedBuses σ m).card ∧
      ((gainedBuses σ m).card = r - ℓ →
        ∀ j : Fin n, j.val < m → busCount σ.1 (σ.2 j).castSucc ≠ 1) ∧
      (∀ j : Fin n, j.val < t →
        busCount σ.1 (σ.2 j).castSucc = 0 ∧
        ∀ j' : Fin n, j'.val < m → σ.2 j' = σ.2 j → j' = j) := by
    intro σ hσ
    simp only [E₀, eventE, eventD', Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hσ
    refine ⟨h1, h2, h3, h4, fun j hj => ?_⟩
    have hj_mem : (⟨j.val, lt_of_lt_of_le hj ht_le⟩ : Fin m) ∈ initPrefixSet m t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    obtain ⟨h0, huniq⟩ := h5 ⟨j.val, lt_of_lt_of_le hj ht_le⟩ hj_mem
    exact ⟨h0, fun j' hj' hjeq => Fin.ext (huniq j' hj' hjeq)⟩
  have hbus_counts : ∀ σ ∈ E₀, ∀ u ∈ validTuples σ,
      let τ : Config n k := (moveFun σ u, σ.2)
      busCount τ.1 (Fin.last k) = 1 ∧
      (∀ j : Fin n, j.val < t - 1 → busCount τ.1 (σ.2 j).castSucc = 1) ∧
      busCount τ.1 (σ.2 jLast).castSucc = m - t ∧
      (∀ i : Fin k, (∀ j : Fin n, j.val < t → i ≠ σ.2 j) →
        busCount τ.1 i.castSucc = busCount σ.1 i.castSucc) := by
    intro σ hσ u hu
    obtain ⟨hlast, _, _, _, hpref⟩ := hE₀_props σ hσ
    obtain ⟨hinj, hmem_last⟩ := (Finset.mem_filter.mp hu).2
    have hu_last : ∀ i : Fin t, σ.1 (u i) = Fin.last k :=
      fun i => (Finset.mem_filter.mp (hmem_last i)).2
    have hσ_empty : ∀ j : Fin n, j.val < t → ∀ p : Fin n, σ.1 p ≠ (σ.2 j).castSucc := by
      intro j hj p
      have h0 := (hpref j hj).1
      unfold busCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ p)
    have hmove_u : ∀ i : Fin t, 0 < i.val →
        moveFun σ u (u i) = (σ.2 ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc := by
      intro i hi
      unfold moveFun
      have hne0 : u i ≠ u ⟨0, ht_pos⟩ := fun h => by
        have hv : i.val = 0 := congrArg Fin.val (hinj h)
        omega
      have hex : ∃ i' : Fin t, 0 < i'.val ∧ u i' = u i := ⟨i, hi, rfl⟩
      simp only [hu_last i, hne0, hex, ↓reduceDIte]
      have hch : Classical.choose hex = i := hinj (Classical.choose_spec hex).2
      congr 1
      exact congrArg σ.2 (Fin.ext (by simp [hch]))
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold busCount
      rw [Finset.card_eq_one]
      refine ⟨u ⟨0, ht_pos⟩, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        unfold moveFun at hp
        by_cases hpl : σ.1 p = Fin.last k
        · simp only [hpl, ↓reduceDIte] at hp
          by_cases hp0 : p = u ⟨0, ht_pos⟩
          · exact hp0
          · simp only [hp0, ↓reduceDIte] at hp
            split_ifs at hp <;> exact False.elim (Fin.castSucc_ne_last _ hp)
        · simp only [hpl, ↓reduceDIte] at hp
      · rintro rfl
        unfold moveFun
        simp only [hu_last ⟨0, ht_pos⟩, ↓reduceDIte]
    · intro j hj
      let ij : Fin t := ⟨j.val + 1, by omega⟩
      unfold busCount
      rw [Finset.card_eq_one]
      refine ⟨u ij, ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        unfold moveFun at hp
        by_cases hpl : σ.1 p = Fin.last k
        · simp only [hpl, ↓reduceDIte] at hp
          by_cases hp0 : p = u ⟨0, ht_pos⟩
          · simp only [hp0, ↓reduceDIte] at hp
            exact False.elim ((Fin.castSucc_ne_last _).symm hp)
          · simp only [hp0, ↓reduceDIte] at hp
            by_cases hex : ∃ i : Fin t, 0 < i.val ∧ u i = p
            · simp only [hex, ↓reduceDIte] at hp
              have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
              have hy_eq : σ.2 ⟨(Classical.choose hex).val - 1, by omega⟩ = σ.2 j :=
                Fin.castSucc_inj.mp hp
              have hidx_eq : (⟨(Classical.choose hex).val - 1, by omega⟩ : Fin n) = j :=
                (hpref j (by omega)).2 _ (by dsimp only; omega) hy_eq
              have hci : Classical.choose hex = ij := by
                ext
                have hpos := (Classical.choose_spec hex).1
                have hveq : (Classical.choose hex).val - 1 = j.val := congrArg Fin.val hidx_eq
                simp [ij]; omega
              rw [← (Classical.choose_spec hex).2, hci]
            · simp only [hex, ↓reduceDIte] at hp
              have hy_eq : σ.2 jLast = σ.2 j := Fin.castSucc_inj.mp hp
              have hidx_eq := (hpref j (by omega)).2 jLast (by simp [jLast]; omega) hy_eq
              have : t - 1 = j.val := congrArg Fin.val hidx_eq
              omega
        · simp only [hpl, ↓reduceDIte] at hp
          exact False.elim (hσ_empty j (by omega) p hp)
      · rintro rfl
        have := hmove_u ij (by simp [ij])
        simpa [ij] using this
    · unfold busCount
      let imgU := Finset.univ.image u
      have hset :
          Finset.univ.filter (fun p : Fin n => moveFun σ u p = (σ.2 jLast).castSucc) =
            lastBusPassengers σ.1 \ imgU := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          lastBusPassengers, imgU, Finset.mem_image]
        constructor
        · intro hp
          unfold moveFun at hp
          by_cases hpl : σ.1 p = Fin.last k
          · simp only [hpl, ↓reduceDIte] at hp
            refine ⟨hpl, ?_⟩
            rintro ⟨i, rfl⟩
            by_cases hi0 : i.val = 0
            · have hi_eq : i = ⟨0, ht_pos⟩ := Fin.ext hi0
              simp only [hi_eq, ↓reduceDIte] at hp
              exact (Fin.castSucc_ne_last _).symm hp
            · have hilt : i.val < t := i.isLt
              have hne0 : u i ≠ u ⟨0, ht_pos⟩ := fun h => hi0 (congrArg Fin.val (hinj h))
              have hex : ∃ i' : Fin t, 0 < i'.val ∧ u i' = u i := ⟨i, by omega, rfl⟩
              simp only [hne0, hex, ↓reduceDIte] at hp
              have hch : Classical.choose hex = i := hinj (Classical.choose_spec hex).2
              have hfin : (⟨(Classical.choose hex).val - 1, by omega⟩ : Fin n) =
                  ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [hch])
              have hy_eq : σ.2 ⟨i.val - 1, by omega⟩ = σ.2 jLast := by
                rw [← hfin]; exact Fin.castSucc_inj.mp hp
              have hidx_eq :=
                (hpref jLast (by simp [jLast]; omega)).2 _ (by dsimp only; omega) hy_eq
              have : i.val - 1 = t - 1 := congrArg Fin.val hidx_eq
              omega
          · simp only [hpl, ↓reduceDIte] at hp
            exact False.elim (hσ_empty jLast (by simp [jLast]; omega) p hp)
        · rintro ⟨hpl, hnotu⟩
          unfold moveFun
          have hne0 : p ≠ u ⟨0, ht_pos⟩ := fun h => hnotu ⟨⟨0, ht_pos⟩, h.symm⟩
          have hnotex : ¬ ∃ i : Fin t, 0 < i.val ∧ u i = p :=
            fun ⟨i, _, hi⟩ => hnotu ⟨i, hi⟩
          simp only [hpl, hne0, hnotex, ↓reduceDIte]
      have hsub : imgU ⊆ lastBusPassengers σ.1 := by
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact hmem_last i
      rw [hset, Finset.card_sdiff_of_subset hsub, card_lastBusPassengers, hlast,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i hi
      unfold busCount
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold moveFun
      by_cases hpl : σ.1 p = Fin.last k
      · simp only [hpl, ↓reduceDIte, (Fin.castSucc_ne_last i).symm, iff_false]
        by_cases hp0 : p = u ⟨0, ht_pos⟩
        · simp only [hp0, ↓reduceDIte]; exact (Fin.castSucc_ne_last i).symm
        · simp only [hp0, ↓reduceDIte]
          by_cases hex : ∃ i' : Fin t, 0 < i'.val ∧ u i' = p
          · simp only [hex, ↓reduceDIte]
            intro heq
            have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
            exact hi ⟨(Classical.choose hex).val - 1, by omega⟩ (by dsimp only; omega)
              (Fin.castSucc_inj.mp heq).symm
          · simp only [hex, ↓reduceDIte]
            intro heq
            exact hi jLast (by simp [jLast]; omega) (Fin.castSucc_inj.mp heq).symm
      · simp only [hpl, ↓reduceDIte]
  -- Now apply `Finset.card_le_card_of_injOn`
  refine Finset.card_le_card_of_injOn (fun x => (moveFun x.1 x.2, x.1.2)) ?_ ?_
  · rintro ⟨σ, u⟩ hx
    simp only [sigFin, Finset.mem_coe, Finset.mem_sigma] at hx
    obtain ⟨hσ, hu⟩ := hx
    obtain ⟨hlast, hinit, hGge, hGeq, hpref⟩ := hE₀_props σ hσ
    obtain ⟨hτ_last, hτ_pref, hτ_jLast, hτ_other⟩ := hbus_counts σ hσ u hu
    set τ : Config n k := (moveFun σ u, σ.2)
    have hpref_set_card : (Finset.univ.filter (fun j : Fin n => j.val < t - 1)).card = t - 1 :=
      card_fin_lt (by omega)
    have hinit_split : ∀ S_bus : Finset (Fin k),
        S_bus = (Finset.univ.filter (fun j : Fin n => j.val < t - 1)).image σ.2 →
        (Finset.univ.filter (fun i : Fin k => busCount τ.1 i.castSucc = 1)) =
          (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1)) ∪
            (if m - t = 1 then insert (σ.2 jLast) S_bus else S_bus) := by
      intro S_bus hS_bus
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hi_pref : ∃ j : Fin n, j.val < t ∧ i = σ.2 j
      · obtain ⟨j, hj, rfl⟩ := hi_pref
        have hσ0 : busCount σ.1 (σ.2 j).castSucc = 0 := (hpref j hj).1
        by_cases hj_last : j.val = t - 1
        · have hj_eq : j = jLast := Fin.ext (by simp [jLast, hj_last])
          rw [hj_eq, hτ_jLast]
          have hnot_S : σ.2 jLast ∉ S_bus := by
            rw [hS_bus, Finset.mem_image]
            rintro ⟨j', hj', heq⟩
            have hj'_lt : j'.val < t - 1 := (Finset.mem_filter.mp hj').2
            have := (hpref jLast (by simp [jLast]; omega)).2 j' (by omega) heq
            have : j'.val = t - 1 := congrArg Fin.val this
            omega
          split_ifs with hmt
          · simp [hmt]
          · rw [hj_eq] at hσ0
            simp [hmt, hnot_S, hσ0]
        · have hj_lt : j.val < t - 1 := by omega
          have hmem_S : σ.2 j ∈ S_bus := by
            rw [hS_bus]
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩, rfl⟩
          rw [hτ_pref j hj_lt]
          split_ifs <;> simp [hmem_S]
      · push Not at hi_pref
        rw [hτ_other i hi_pref]
        have hnot_S : i ∉ S_bus := by
          rw [hS_bus, Finset.mem_image]
          rintro ⟨j, hj, rfl⟩
          exact hi_pref j (by have := (Finset.mem_filter.mp hj).2; omega) rfl
        have hnot_last : i ≠ σ.2 jLast := hi_pref jLast (by simp [jLast]; omega)
        split_ifs <;> simp [hnot_S, hnot_last]
    let S_bus := (Finset.univ.filter (fun j : Fin n => j.val < t - 1)).image σ.2
    have hS_bus_card : S_bus.card = t - 1 := by
      rw [Finset.card_image_of_injOn, hpref_set_card]
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁.val < t - 1 := (Finset.mem_filter.mp hj₁).2
      have h2 : j₂.val < t - 1 := (Finset.mem_filter.mp hj₂).2
      exact (hpref j₂ (by omega)).2 j₁ (by omega) heq
    have hdisj_S : Disjoint
        (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1)) S_bus := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi₂
      have hj_lt : j.val < t - 1 := (Finset.mem_filter.mp hj).2
      have := (hpref j (by omega)).1
      omega
    change τ ∈ eventD n k r m ℓ
    simp only [eventD, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmt : m - t = 1
    · -- Case B: `m - t = 1`, so `m = t + 1`, `J₀(τ) = t`, `initLonelyCount τ.1 = r`
      have hm_eq : m = t + 1 := by omega
      have ht_lt_n : t < n := by omega
      let jT : Fin n := ⟨t, ht_lt_n⟩
      have hjT_ne_pref : ∀ j : Fin n, j.val < t → σ.2 jT ≠ σ.2 j := by
        intro j hj heq
        have := (hpref j hj).2 jT (by simp [jT]; omega) heq
        have : t = j.val := congrArg Fin.val this
        omega
      have hτ_jT : busCount τ.1 (σ.2 jT).castSucc = busCount σ.1 (σ.2 jT).castSucc :=
        hτ_other (σ.2 jT) hjT_ne_pref
      have hτ_jT_ne1 : busCount τ.1 (σ.2 jT).castSucc ≠ 1 := by
        rw [hτ_jT]
        intro h1
        have hG_le : (gainedBuses σ m).card ≤ t := by
          have hsub : gainedBuses σ m ⊆
              (Finset.univ.filter (fun j : Fin n => j.val < t)).image σ.2 := by
            intro s hs
            simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hs.2]; decide)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_lt_t : j.val < t := by
              by_contra hge_t
              have hj_eq : j = jT := Fin.ext (by simp [jT]; omega)
              rw [hj_eq] at hj
              rw [← hj.2] at hs
              omega
            exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt_t⟩, hj.2⟩
          calc
            (gainedBuses σ m).card
              ≤ ((Finset.univ.filter (fun j : Fin n => j.val < t)).image σ.2).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter (fun j : Fin n => j.val < t)).card := Finset.card_image_le
            _ = t := card_fin_lt ht_le_n
        exact hGeq (le_antisymm hG_le hGge) jT (by simp [jT]; omega) h1
      have hJ_eq : firstNonLonely τ = t := by
        apply firstNonLonely_eq_of_min τ jT hτ_jT_ne1
        intro j hj
        simp only [jT] at hj
        by_cases hjl : j.val = t - 1
        · have hj_eq : j = jLast := Fin.ext (by simp [jLast, hjl])
          rw [hj_eq, hτ_jLast, hmt]
        · exact hτ_pref j (by omega)
      have hτ_init : initLonelyCount τ.1 = r := by
        unfold initLonelyCount
        rw [hinit_split S_bus rfl]
        simp only [hmt, ↓reduceIte]
        have hnot_S : σ.2 jLast ∉ S_bus := by
          rw [Finset.mem_image]
          rintro ⟨j', hj', heq⟩
          have hj'_lt : j'.val < t - 1 := (Finset.mem_filter.mp hj').2
          have := (hpref jLast (by simp [jLast]; omega)).2 j' (by omega) heq
          have : j'.val = t - 1 := congrArg Fin.val this
          omega
        have hdisj' : Disjoint
            (Finset.univ.filter (fun i : Fin k => busCount σ.1 i.castSucc = 1))
            (insert (σ.2 jLast) S_bus) := by
          rw [Finset.disjoint_insert_right]
          refine ⟨?_, hdisj_S⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := (hpref jLast (by simp [jLast]; omega)).1
          omega
        rw [Finset.card_union_of_disjoint hdisj', Finset.card_insert_of_notMem hnot_S, hS_bus_card]
        change initLonelyCount σ.1 + (t - 1 + 1) = r
        omega
      refine ⟨hτ_last, by omega, ?_, Or.inr ⟨hτ_init, by omega, by omega⟩⟩
      intro j₁ j₂ hj₁ hj₂ heq
      rw [hJ_eq] at hj₁ hj₂
      exact (hpref j₂ hj₂).2 j₁ (lt_of_lt_of_le hj₁ ht_le) heq
    · -- Case A: `m - t ≠ 1`, so `J₀(τ) = t - 1`, `initLonelyCount τ.1 = r - 1`
      have hJ_eq : firstNonLonely τ = t - 1 := by
        apply firstNonLonely_eq_of_min τ jLast
        · rw [hτ_jLast]; exact hmt
        · intro j hj; exact hτ_pref j hj
      have hτ_init : initLonelyCount τ.1 = r - 1 := by
        unfold initLonelyCount
        rw [hinit_split S_bus rfl]
        simp only [hmt, ↓reduceIte]
        rw [Finset.card_union_of_disjoint hdisj_S, hS_bus_card]
        change initLonelyCount σ.1 + (t - 1) = r - 1
        omega
      refine ⟨hτ_last, by omega, ?_, Or.inl ⟨hτ_init, ?_, by omega⟩⟩
      · intro j₁ j₂ hj₁ hj₂ heq
        rw [hJ_eq] at hj₁ hj₂
        exact (hpref j₂ (by omega)).2 j₁ (by omega) heq
      · have hfin : (⟨firstNonLonely τ, by omega⟩ : Fin n) = jLast :=
          Fin.ext (by simp [jLast, hJ_eq])
        rw [hfin, hτ_jLast, hJ_eq]
        omega
  · -- Injectivity of `(σ, u) ↦ (moveFun σ u, σ.2)` on `sigFin`
    rintro ⟨σ₁, u₁⟩ hx₁ ⟨σ₂, u₂⟩ hx₂ heq
    simp only [sigFin, Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
    obtain ⟨hσ₁, hu₁⟩ := hx₁
    obtain ⟨hσ₂, hu₂⟩ := hx₂
    obtain ⟨hf, hy⟩ := Prod.mk.inj heq
    obtain ⟨_, _, _, _, hpref₁⟩ := hE₀_props σ₁ hσ₁
    obtain ⟨_, _, _, _, hpref₂⟩ := hE₀_props σ₂ hσ₂
    obtain ⟨hinj₁, hmem₁⟩ := (Finset.mem_filter.mp hu₁).2
    obtain ⟨hinj₂, hmem₂⟩ := (Finset.mem_filter.mp hu₂).2
    have hu_last₁ : ∀ i : Fin t, σ₁.1 (u₁ i) = Fin.last k :=
      fun i => (Finset.mem_filter.mp (hmem₁ i)).2
    have hu_last₂ : ∀ i : Fin t, σ₂.1 (u₂ i) = Fin.last k :=
      fun i => (Finset.mem_filter.mp (hmem₂ i)).2
    -- `σ.1 p` is recovered from `moveFun σ u p` by mapping `{σ.2 j | j < t}` to `Fin.last k`
    have hrecover : ∀ (σ : Config n k) (u : Fin t → Fin n), σ ∈ E₀ → u ∈ validTuples σ →
        ∀ p : Fin n,
          σ.1 p = if ∃ j : Fin n, j.val < t ∧ moveFun σ u p = (σ.2 j).castSucc
            then Fin.last k else moveFun σ u p := by
      intro σ u hσ hu p
      obtain ⟨_, _, _, _, hpref⟩ := hE₀_props σ hσ
      by_cases hpl : σ.1 p = Fin.last k
      · rw [hpl]
        unfold moveFun
        simp only [hpl, ↓reduceDIte]
        by_cases hp0 : p = u ⟨0, ht_pos⟩
        · simp only [hp0, ↓reduceDIte]
          have hnot : ¬ ∃ j : Fin n, j.val < t ∧ Fin.last k = (σ.2 j).castSucc :=
            fun ⟨j, _, hj⟩ => (Fin.castSucc_ne_last _).symm hj
          simp only [hnot, ↓reduceIte]
        · simp only [hp0, ↓reduceDIte]
          by_cases hex : ∃ i : Fin t, 0 < i.val ∧ u i = p
          · simp only [hex, ↓reduceDIte]
            have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
            have hex' : ∃ j : Fin n, j.val < t ∧
                (σ.2 ⟨(Classical.choose hex).val - 1, by omega⟩).castSucc = (σ.2 j).castSucc :=
              ⟨⟨(Classical.choose hex).val - 1, by omega⟩, by dsimp only; omega, rfl⟩
            simp only [hex', ↓reduceIte]
          · simp only [hex, ↓reduceDIte]
            have hex' : ∃ j : Fin n, j.val < t ∧ (σ.2 jLast).castSucc = (σ.2 j).castSucc :=
              ⟨jLast, by simp [jLast]; omega, rfl⟩
            simp only [hex', ↓reduceIte]
      · unfold moveFun
        simp only [hpl, ↓reduceDIte]
        have hnot : ¬ ∃ j : Fin n, j.val < t ∧ σ.1 p = (σ.2 j).castSucc := by
          rintro ⟨j, hj, hjeq⟩
          have h0 := (hpref j hj).1
          unfold busCount at h0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
          exact h0 (Finset.mem_univ p) hjeq
        simp only [hnot, ↓reduceIte]
    have hσ1_eq : σ₁.1 = σ₂.1 := by
      funext p
      rw [hrecover σ₁ u₁ hσ₁ hu₁ p, hrecover σ₂ u₂ hσ₂ hu₂ p, hf, hy]
    have hσ_eq : σ₁ = σ₂ := Prod.ext hσ1_eq hy
    subst hσ_eq
    have hu_eq : u₁ = u₂ := by
      funext i
      by_cases hi0 : i.val = 0
      · have hi : i = ⟨0, ht_pos⟩ := Fin.ext hi0
        rw [hi]
        have h1 : moveFun σ₁ u₁ (u₁ ⟨0, ht_pos⟩) = Fin.last k := by
          unfold moveFun; simp only [hu_last₁ _, ↓reduceDIte]
        rw [hf] at h1
        unfold moveFun at h1
        simp only [hu_last₁ _, ↓reduceDIte] at h1
        by_cases h0 : u₁ ⟨0, ht_pos⟩ = u₂ ⟨0, ht_pos⟩
        · exact h0
        · simp only [h0, ↓reduceDIte] at h1
          split_ifs at h1 <;> exact False.elim (Fin.castSucc_ne_last _ h1)
      · have hilt : i.val < t := i.isLt
        have h1 : moveFun σ₁ u₁ (u₁ i) = (σ₁.2 ⟨i.val - 1, by omega⟩).castSucc := by
          unfold moveFun
          have hne0 : u₁ i ≠ u₁ ⟨0, ht_pos⟩ := fun h => hi0 (congrArg Fin.val (hinj₁ h))
          have hex : ∃ i' : Fin t, 0 < i'.val ∧ u₁ i' = u₁ i := ⟨i, by omega, rfl⟩
          simp only [hu_last₁ i, hne0, hex, ↓reduceDIte]
          have hch : Classical.choose hex = i := hinj₁ (Classical.choose_spec hex).2
          congr 1
          exact congrArg σ₁.2 (Fin.ext (by simp [hch]))
        rw [hf] at h1
        unfold moveFun at h1
        simp only [hu_last₁ i, ↓reduceDIte] at h1
        by_cases h0 : u₁ i = u₂ ⟨0, ht_pos⟩
        · simp only [h0, ↓reduceDIte] at h1
          exact False.elim ((Fin.castSucc_ne_last _).symm h1)
        · simp only [h0, ↓reduceDIte] at h1
          by_cases hex : ∃ i' : Fin t, 0 < i'.val ∧ u₂ i' = u₁ i
          · simp only [hex, ↓reduceDIte] at h1
            have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
            have hy_eq : σ₁.2 ⟨(Classical.choose hex).val - 1, by omega⟩ =
                σ₁.2 ⟨i.val - 1, by omega⟩ := Fin.castSucc_inj.mp h1
            have hidx_eq := (hpref₁ ⟨i.val - 1, by omega⟩ (by dsimp only; omega)).2 _
              (by dsimp only; omega) hy_eq
            have hci : Classical.choose hex = i := by
              ext
              have hpos := (Classical.choose_spec hex).1
              have hveq : (Classical.choose hex).val - 1 = i.val - 1 := congrArg Fin.val hidx_eq
              omega
            have := (Classical.choose_spec hex).2
            rw [hci] at this
            exact this.symm
          · simp only [hex, ↓reduceDIte] at h1
            have hy_eq : σ₁.2 jLast = σ₁.2 ⟨i.val - 1, by omega⟩ := Fin.castSucc_inj.mp h1
            have hidx_eq := (hpref₁ ⟨i.val - 1, by omega⟩ (by dsimp only; omega)).2 jLast
              (by simp [jLast]; omega) hy_eq
            have : t - 1 = i.val - 1 := congrArg Fin.val hidx_eq
            omega
    subst hu_eq
    rfl

public section

/-- Tail probability monotonicity for every `r : ℕ`: `p_{n,k,r} ≤ p_{n,k+1,r}` whenever
`n ≥ 2` and `k ≥ 1`. -/
theorem lonelyProb_le_succ {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (r : ℕ) :
    lonelyProb n k r ≤ lonelyProb n (k + 1) r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [lonelyProb_zero hk, lonelyProb_zero (by omega)]
  · by_cases hr1 : r = 1
    · subst hr1
      exact le_of_lt (theorem_one hn hk)
    · by_cases hrn : n < r
      · rw [lonelyProb_of_gt hrn, lonelyProb_of_gt hrn]
      · have hr2 : 2 ≤ r := by omega
        rw [lonelyProb_le_iff_card_sdiff hk]
        calc
          (eventA' n k r \ eventA n k r).card
            ≤ ((indexP n r).biUnion fun p => eventD' n k r p.1 p.2).card :=
              Finset.card_le_card (sdiff_subset_biUnion_eventD' hr2)
          _ ≤ ∑ p ∈ indexP n r, (eventD' n k r p.1 p.2).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ indexP n r, (eventD n k r p.1 p.2).card := by
              refine Finset.sum_le_sum fun p hp => ?_
              have h1 := card_eventD'_le (k := k) hp
              have h2 := descFactorial_mul_card_eventE_le (k := k) hr2 hp
              have hfact : p.1.choose (r - p.2) ≤ p.1.descFactorial (r - p.2) := by
                rw [Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
              calc
                (eventD' n k r p.1 p.2).card
                  ≤ p.1.choose (r - p.2) *
                      (eventE n k r p.1 p.2
                        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
                        (initPrefixSet p.1 (r - p.2))).card := h1
                _ ≤ p.1.descFactorial (r - p.2) *
                      (eventE n k r p.1 p.2
                        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
                        (initPrefixSet p.1 (r - p.2))).card := Nat.mul_le_mul_right _ hfact
                _ ≤ (eventD n k r p.1 p.2).card := h2
          _ = ((indexP n r).biUnion fun p => eventD n k r p.1 p.2).card :=
              (Finset.card_biUnion (eventD_pairwiseDisjoint hr2)).symm
          _ ≤ (eventA n k r \ eventA' n k r).card := by
              refine Finset.card_le_card ?_
              rw [Finset.biUnion_subset]
              intro p hp
              exact eventD_subset_sdiff hr2 hp

/-- **Theorem 2** (`arXiv:2503.05363v2`, Section 2, Theorem 2):
For every `n ≥ 2` and `k ≥ 1`, the number of lonely passengers with `k + 1` buses strictly
stochastically dominates that with `k` buses: `L_n^(k+1) ≻ L_n^(k)`. -/
theorem theorem_two {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    StochasticallyDominates n (k + 1) k :=
  ⟨lonelyProb_le_succ hn hk, 1, theorem_one hn hk⟩

end

end Papers.arxiv_2503_05363
