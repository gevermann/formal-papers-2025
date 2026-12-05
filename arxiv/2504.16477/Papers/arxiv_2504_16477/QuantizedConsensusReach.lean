module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization with Efficient Communication,
   Event-Triggered Solution Enhancement, and Operation Stopping", arXiv:2504.16477 (v1),
   https://arxiv.org/abs/2504.16477. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16477.QuantizedConsensus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Finite-Time Reachability of Algorithm 2

Proves deterministic finite-time reachability (`exists_quantizedConsensusRun`) for Algorithm 2
(`algorithm_1a`, `main.tex:903-938`) on any nonempty finite strongly connected digraph with
`0 < D` and `G.diam ≤ D`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_16477.exists_quantizedConsensusRun`
- `Papers.arxiv_2504_16477.exists_quantizedConsensusRun_of_symMidRiseQuant`

## Source correspondence

- `main.tex` (`arXiv:2504.16477v1`):
  - Algorithm `\ref{algorithm_1a}` (`main.tex:903-938`): finite-time termination reachability.
-/

public section

namespace Papers.arxiv_2504_16477

open Finset

section StepPrimitives

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_fin_get_cast (l : List ℤ) :
    (∑ k : Fin l.length, (l.get k : ℝ)) = (l.map (Int.cast (R := ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.map_cons, List.sum_cons]
    exact congrArg ((a : ℝ) + ·) (by simp [List.get_eq_getElem] at ih ⊢)

private lemma splitTokens_kept_eq {y : ℝ} {yi : ℤ} {z : ℕ} (hz : 1 ≤ z) (hy : y = (yi : ℝ)) :
    (splitTokens y z).1 = (⌈(yi : ℝ) / (z : ℝ)⌉ : ℤ) := by
  subst hy
  exact (splitTokens_int_bounds hz).1

private lemma splitTokens_elem_bounds {y : ℝ} {yi : ℤ} {z : ℕ} (hz : 1 ≤ z) (hy : y = (yi : ℝ))
    (k : Fin (splitTokens y z).2.length) :
    ⌊(yi : ℝ) / (z : ℝ)⌋ ≤ (splitTokens y z).2.get k ∧
      (splitTokens y z).2.get k ≤ ⌈(yi : ℝ) / (z : ℝ)⌉ := by
  subst hy
  exact (splitTokens_int_bounds hz).2 _ (List.get_mem _ _)

private lemma exists_self_step (G : Digraph V) (D t : ℕ) (s : QuantizedConsensusState V)
    (hs : ∀ i, 1 ≤ s.z i) :
    ∃ s' : QuantizedConsensusState V,
      QuantizedConsensusStep G D t s s' ∧ s'.y = s.y ∧ s'.z = s.z := by
  let Mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌈s.y i / (s.z i : ℝ)⌉ else s.M
  let mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌊s.y i / (s.z i : ℝ)⌋ else s.m
  refine ⟨⟨s.y, s.z,
    fun i ↦ (closedInNbrFinset G i).sup' ⟨i, self_mem_closedInNbrFinset G i⟩ Mbase,
    fun i ↦ (closedInNbrFinset G i).inf' ⟨i, self_mem_closedInNbrFinset G i⟩ mbase⟩,
    ?_, rfl, rfl⟩
  rw [QuantizedConsensusStep_iff]
  refine ⟨fun i _ ↦ i, fun i _ ↦ self_mem_closedOutNbrSet G i, rfl, rfl, funext fun j ↦ ?_,
    funext fun j ↦ ?_⟩
  · have hsum : (∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if i = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
        ((splitTokens (s.y j) (s.z j)).2.map (Int.cast (R := ℝ))).sum := by
      have hite : ∀ i : V, (∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
          if i = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
          if i = j then ((splitTokens (s.y i) (s.z i)).2.map (Int.cast (R := ℝ))).sum else 0 := by
        intro i
        split_ifs
        · exact sum_fin_get_cast _
        · simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, splitTokens_sum]
  · have hsum : (∑ i : V, ∑ _k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if i = j then (1 : ℕ) else 0) = (splitTokens (s.y j) (s.z j)).2.length := by
      have hite : ∀ i : V, (∑ _k : Fin (splitTokens (s.y i) (s.z i)).2.length,
          if i = j then (1 : ℕ) else 0) =
          if i = j then (splitTokens (s.y i) (s.z i)).2.length else 0 := by
        intro i; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, splitTokens_length (hs j)]

private lemma exists_self_steps (G : Digraph V) (D t n : ℕ) (s : QuantizedConsensusState V)
    (hs : ∀ i, 1 ≤ s.z i) :
    ∃ traj : ℕ → QuantizedConsensusState V,
      traj 0 = s ∧
      (∀ k, k < n → QuantizedConsensusStep G D (t + k) (traj k) (traj (k + 1))) ∧
      (∀ k, k ≤ n → (traj k).y = s.y ∧ (traj k).z = s.z) := by
  induction n generalizing t s with
  | zero =>
    refine ⟨fun _ ↦ s, rfl, fun k hk ↦ by omega, fun k _ ↦ ⟨rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨s1, hstep1, hy1, hz1⟩ := exists_self_step G D t s hs
    have hs1 : ∀ i, 1 ≤ s1.z i := fun i ↦ by rw [hz1]; exact hs i
    obtain ⟨traj', h0', hsteps', hyz'⟩ := ih (t + 1) s1 hs1
    refine ⟨fun k ↦ match k with | 0 => s | k' + 1 => traj' k', rfl, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · cases k with
      | zero => simpa [h0'] using hstep1
      | succ k' =>
        have hk' := hsteps' k' (by omega)
        have hadd : t + (k' + 1) = t + 1 + k' := by omega
        rw [hadd]
        exact hk'
    · cases k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k' =>
        obtain ⟨hyk, hzk⟩ := hyz' k' (by omega)
        exact ⟨hyk.trans hy1, hzk.trans hz1⟩

private lemma fin_sum_split_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 0 < n)
    (f : Fin n → α) :
    (∑ k : Fin n, f k) = f ⟨0, hn⟩ + ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, f k :=
  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ⟨0, hn⟩)).symm

private lemma exists_single_transfer_step (G : Digraph V) (D t : ℕ)
    (s : QuantizedConsensusState V) (hs : ∀ i, 1 ≤ s.z i)
    {u v : V} (hu_z : 2 ≤ s.z u) (huv : G.Adj u v) (hne : u ≠ v)
    (yi : V → ℤ) (hy : ∀ i, s.y i = (yi i : ℝ)) :
    let t0 : ℤ := ⌊(yi u : ℝ) / (s.z u : ℝ)⌋
    ∃ s' : QuantizedConsensusState V,
      QuantizedConsensusStep G D t s s' ∧
      (∀ i, 1 ≤ s'.z i) ∧
      (∀ i, s'.y i = if i = u then ((yi u - t0 : ℤ) : ℝ)
        else if i = v then ((yi v + t0 : ℤ) : ℝ) else (yi i : ℝ)) ∧
      (∀ i, s'.z i = if i = u then s.z u - 1
        else if i = v then s.z v + 1 else s.z i) := by
  intro t0
  have hlen_u : 0 < (splitTokens (s.y u) (s.z u)).2.length := by
    have := splitTokens_length (y := s.y u) (hs u)
    omega
  let route : (i : V) → Fin (splitTokens (s.y i) (s.z i)).2.length → V := fun i k ↦
    if i = u ∧ k.1 = 0 then v else i
  have hroute : ∀ i k, route i k ∈ closedOutNbrSet G i := by
    intro i k
    simp only [route]
    split_ifs with hc
    · rw [hc.1]; exact mem_closedOutNbrSet_iff.mpr (Or.inr huv)
    · exact self_mem_closedOutNbrSet G i
  have htok0 : (splitTokens (s.y u) (s.z u)).2.get ⟨0, hlen_u⟩ = t0 := by
    rw [splitTokens_head_eq hu_z hlen_u, hy u]
  let y' : V → ℝ := fun j ↦ (splitTokens (s.y j) (s.z j)).1 +
    ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
      if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0
  let z' : V → ℕ := fun j ↦ 1 +
    ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
      if route i k = j then 1 else 0
  let Mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌈s.y i / (s.z i : ℝ)⌉ else s.M
  let mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌊s.y i / (s.z i : ℝ)⌋ else s.m
  refine ⟨⟨y', z',
    fun i ↦ (closedInNbrFinset G i).sup' ⟨i, self_mem_closedInNbrFinset G i⟩ Mbase,
    fun i ↦ (closedInNbrFinset G i).inf' ⟨i, self_mem_closedInNbrFinset G i⟩ mbase⟩,
    ?_, fun j ↦ Nat.le_add_right 1 _, ?_, ?_⟩
  · rw [QuantizedConsensusStep_iff]
    exact ⟨route, hroute, rfl, rfl, rfl, rfl⟩
  · intro j
    have hi_term : ∀ i : V, (∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
        (if i = j then ((splitTokens (s.y i) (s.z i)).2.map (Int.cast (R := ℝ))).sum else 0) +
        (if i = u ∧ j = v then (t0 : ℝ) else 0) -
        (if i = u ∧ j = u then (t0 : ℝ) else 0) := by
      intro i
      by_cases hiu : i = u
      · subst hiu
        rw [fin_sum_split_zero hlen_u]
        have h0 : route i ⟨0, hlen_u⟩ = v := by simp [route]
        have hrem_route : ∀ k ∈ Finset.univ.erase ⟨0, hlen_u⟩, route i k = i := by
          intro k hk
          have hk0 : k ≠ ⟨0, hlen_u⟩ := (Finset.mem_erase.mp hk).1
          have hkval : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          simp [route, hkval]
        have hrem_sum : (∑ k ∈ Finset.univ.erase ⟨0, hlen_u⟩,
            if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
            if i = j then ∑ k ∈ Finset.univ.erase ⟨0, hlen_u⟩,
              ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0 := by
          have hcongr : ∑ k ∈ Finset.univ.erase ⟨0, hlen_u⟩,
              (if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
              ∑ k ∈ Finset.univ.erase ⟨0, hlen_u⟩,
                if i = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0 :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hrem_route k hk]
          rw [hcongr]
          by_cases hij : i = j <;> simp [hij]
        have htotal : (t0 : ℝ) + ∑ k ∈ Finset.univ.erase ⟨0, hlen_u⟩,
            ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) =
            ((splitTokens (s.y i) (s.z i)).2.map (Int.cast (R := ℝ))).sum := by
          rw [← htok0, ← fin_sum_split_zero hlen_u
            (fun k ↦ ((splitTokens (s.y i) (s.z i)).2.get k : ℝ)), sum_fin_get_cast]
        rw [hrem_sum, h0, htok0]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, hne, hne.symm, true_and]
          linarith
        · by_cases hjv : j = v
          · subst hjv
            simp only [hij, Ne.symm hij, ↓reduceIte, true_and]
            ring
          · simp only [hij, hjv, Ne.symm hij, Ne.symm hjv, ↓reduceIte, true_and]
            ring
      · have hroute_i : ∀ k, route i k = i := fun k ↦ by simp [route, hiu]
        simp_rw [hroute_i]
        simp only [hiu, false_and, ↓reduceIte, add_zero, sub_zero]
        split_ifs
        · exact sum_fin_get_cast _
        · simp
    simp only [y', hi_term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsplit := splitTokens_sum (s.y j) (s.z j)
    rw [hy j] at hsplit
    have h1 : (∑ x : V, if x = u ∧ j = v then (t0 : ℝ) else 0) =
        if j = v then (t0 : ℝ) else 0 := by
      by_cases hjv : j = v <;> simp [hjv]
    have h2 : (∑ x : V, if x = u ∧ j = u then (t0 : ℝ) else 0) =
        if j = u then (t0 : ℝ) else 0 := by
      by_cases hju : j = u <;> simp [hju]
    rw [h1, h2, hy j]
    by_cases hju : j = u
    · subst hju
      simp only [↓reduceIte, hne]
      push_cast; linarith
    · by_cases hjv : j = v
      · subst hjv
        simp only [hju, ↓reduceIte]
        push_cast; linarith
      · simp only [hju, hjv, ↓reduceIte]
        linarith
  · intro j
    have hi_term : ∀ i : V, (∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then (1 : ℤ) else 0) =
        (if i = j then ((splitTokens (s.y i) (s.z i)).2.length : ℤ) else 0) +
        (if i = u ∧ j = v then (1 : ℤ) else 0) -
        (if i = u ∧ j = u then (1 : ℤ) else 0) := by
      intro i
      by_cases hiu : i = u
      · subst hiu
        rw [fin_sum_split_zero hlen_u]
        have h0 : route i ⟨0, hlen_u⟩ = v := by simp [route]
        have hrem_route : ∀ k ∈ Finset.univ.erase ⟨0, hlen_u⟩, route i k = i := by
          intro k hk
          have hk0 : k ≠ ⟨0, hlen_u⟩ := (Finset.mem_erase.mp hk).1
          have hkval : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
          simp [route, hkval]
        let erase0 : Finset (Fin (splitTokens (s.y i) (s.z i)).2.length) :=
          Finset.univ.erase ⟨0, hlen_u⟩
        have hrem_sum : (∑ k ∈ erase0, if route i k = j then (1 : ℤ) else 0) =
            if i = j then (erase0.card : ℤ) else 0 := by
          have hcongr : ∑ k ∈ erase0, (if route i k = j then (1 : ℤ) else 0) =
              ∑ _k ∈ erase0, if i = j then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hrem_route k hk]
          change _ = _
          rw [hcongr]
          by_cases hij : i = j <;> simp [hij]
        have hcard : erase0.card + 1 = (splitTokens (s.y i) (s.z i)).2.length := by
          simp only [erase0]
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        change (if route i ⟨0, hlen_u⟩ = j then (1 : ℤ) else 0) +
          (∑ k ∈ erase0, if route i k = j then (1 : ℤ) else 0) = _
        rw [hrem_sum, h0]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, hne, hne.symm, true_and]
          omega
        · by_cases hjv : j = v
          · subst hjv
            simp only [hij, Ne.symm hij, ↓reduceIte, true_and]
            omega
          · simp only [hij, hjv, Ne.symm hij, Ne.symm hjv, ↓reduceIte, true_and]
            omega
      · have hroute_i : ∀ k, route i k = i := fun k ↦ by simp [route, hiu]
        simp_rw [hroute_i]
        simp only [hiu, false_and, ↓reduceIte, add_zero, sub_zero]
        split_ifs <;> simp
    have hz_len := splitTokens_length (y := s.y j) (hs j)
    have hsumZ : (z' j : ℤ) = 1 + ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then (1 : ℤ) else 0 := by
      simp only [z']
      push_cast
      rfl
    have hsum1 : (∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then (1 : ℤ) else 0) =
        (splitTokens (s.y j) (s.z j)).2.length + (if j = v then (1 : ℤ) else 0) -
          (if j = u then (1 : ℤ) else 0) := by
      simp_rw [hi_term]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
      have ha : (∑ i : V, if i = u ∧ j = v then (1 : ℤ) else 0) = if j = v then 1 else 0 := by
        by_cases hjv : j = v <;> simp [hjv]
      have hb : (∑ i : V, if i = u ∧ j = u then (1 : ℤ) else 0) = if j = u then 1 else 0 := by
        by_cases hju : j = u <;> simp [hju]
      simp [Finset.mem_univ, ha, hb]
    rw [hsum1] at hsumZ
    have hzu : 2 ≤ s.z u := hu_z
    by_cases hju : j = u
    · subst hju; simp only [↓reduceIte, hne] at hsumZ ⊢; omega
    · by_cases hjv : j = v
      · subst hjv; simp only [hju, ↓reduceIte] at hsumZ ⊢; omega
      · simp only [hju, hjv, ↓reduceIte] at hsumZ ⊢; omega

private lemma int_bounds_of_step [Nonempty V] {G : Digraph V} {D t : ℕ}
    {s s' : QuantizedConsensusState V}
    (hs : ∀ i, 1 ≤ s.z i) (hstep : QuantizedConsensusStep G D t s s')
    (yi : V → ℤ) (hy : ∀ i, s.y i = (yi i : ℝ)) :
    ∃ yi' : V → ℤ, (∀ i, s'.y i = (yi' i : ℝ)) ∧
      (∀ j, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ⌊(yi i : ℝ) / (s.z i : ℝ)⌋) ≤
        ⌊(yi' j : ℝ) / (s'.z j : ℝ)⌋) ∧
      (∀ j, ⌈(yi' j : ℝ) / (s'.z j : ℝ)⌉ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⌈(yi i : ℝ) / (s.z i : ℝ)⌉)) := by
  classical
  rw [QuantizedConsensusStep_iff] at hstep
  rcases hstep with ⟨route, _, _, _, hy', hz'⟩
  let m0 : V → ℤ := fun i ↦ ⌊(yi i : ℝ) / (s.z i : ℝ)⌋
  let M0 : V → ℤ := fun i ↦ ⌈(yi i : ℝ) / (s.z i : ℝ)⌉
  let mMin : ℤ := Finset.univ.inf' Finset.univ_nonempty m0
  let MMax : ℤ := Finset.univ.sup' Finset.univ_nonempty M0
  have hmMin_le : ∀ i, mMin ≤ m0 i := fun i ↦ Finset.inf'_le m0 (Finset.mem_univ i)
  have hle_MMax : ∀ i, M0 i ≤ MMax := fun i ↦ Finset.le_sup' M0 (Finset.mem_univ i)
  let yi' : V → ℤ := fun j ↦
    ⌈(yi j : ℝ) / (s.z j : ℝ)⌉ +
      ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then (splitTokens (s.y i) (s.z i)).2.get k else 0
  refine ⟨yi', fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hkept := splitTokens_kept_eq (hs j) (hy j)
    rw [hy']
    dsimp only
    rw [hkept]
    dsimp only [yi']
    push_cast
    congr 1
  · have hz'_pos : (0 : ℝ) < (s'.z j : ℝ) := by
      have : 1 ≤ s'.z j := by rw [hz']; exact Nat.le_add_right 1 _
      exact Nat.cast_pos.mpr this
    refine Int.le_floor.mpr ((le_div_iff₀ hz'_pos).mpr ?_)
    have hkept_ge : mMin ≤ M0 j := (hmMin_le j).trans (Int.floor_le_ceil _)
    have hz'_eq : (s'.z j : ℤ) = 1 + ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then (1 : ℤ) else 0 := by
      rw [hz']; push_cast; rfl
    have hineq : mMin * (s'.z j : ℤ) ≤ yi' j := by
      rw [hz'_eq, mul_add, mul_one]
      have hsum_le : mMin * (∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
          if route i k = j then (1 : ℤ) else 0) ≤
          ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
            if route i k = j then (splitTokens (s.y i) (s.z i)).2.get k else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · rw [mul_one]
          exact (hmMin_le i).trans (splitTokens_elem_bounds (hs i) (hy i) k).1
        · rw [mul_zero]
      exact add_le_add hkept_ge hsum_le
    change (mMin : ℝ) * (s'.z j : ℝ) ≤ (yi' j : ℝ)
    exact_mod_cast hineq
  · have hz'_pos : (0 : ℝ) < (s'.z j : ℝ) := by
      have : 1 ≤ s'.z j := by rw [hz']; exact Nat.le_add_right 1 _
      exact Nat.cast_pos.mpr this
    refine Int.ceil_le.mpr ((div_le_iff₀ hz'_pos).mpr ?_)
    have hkept_le : M0 j ≤ MMax := hle_MMax j
    have hz'_eq : (s'.z j : ℤ) = 1 + ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        if route i k = j then (1 : ℤ) else 0 := by
      rw [hz']; push_cast; rfl
    have hineq : yi' j ≤ MMax * (s'.z j : ℤ) := by
      rw [hz'_eq, mul_add, mul_one]
      have hsum_le : (∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
          if route i k = j then (splitTokens (s.y i) (s.z i)).2.get k else 0) ≤
          MMax * ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
            if route i k = j then (1 : ℤ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs
        · rw [mul_one]
          exact (splitTokens_elem_bounds (hs i) (hy i) k).2.trans (hle_MMax i)
        · rw [mul_zero]
      exact add_le_add hkept_le hsum_le
    change (yi' j : ℝ) ≤ (MMax : ℝ) * (s'.z j : ℝ)
    exact_mod_cast hineq

end StepPrimitives

section ConsensusMeasures

variable {V : Type*} [Fintype V] [Nonempty V]

private noncomputable def stateMin (yi : V → ℤ) (z : V → ℕ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⌊(yi i : ℝ) / (z i : ℝ)⌋

private noncomputable def stateMax (yi : V → ℤ) (z : V → ℕ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⌈(yi i : ℝ) / (z i : ℝ)⌉

private noncomputable def stateExcess (yi : V → ℤ) (z : V → ℕ) : ℕ :=
  ∑ i : V, (yi i - (stateMax yi z - 1) * (z i : ℤ)).toNat

private lemma stateMax_sub_one_mul_lt_exists (yi : V → ℤ) (z : V → ℕ)
    (hz : ∀ i, 1 ≤ z i) :
    ∃ a : V, (stateMax yi z - 1) * (z a : ℤ) < yi a := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i ↦ ⌈(yi i : ℝ) / (z i : ℝ)⌉
  refine ⟨a, ?_⟩
  have hza : (0 : ℝ) < (z a : ℝ) := Nat.cast_pos.mpr (hz a)
  have hceil : stateMax yi z = ⌈(yi a : ℝ) / (z a : ℝ)⌉ := ha
  have hlt : ((stateMax yi z - 1 : ℤ) : ℝ) < (yi a : ℝ) / (z a : ℝ) := by
    by_contra! hle
    have h1 := Int.ceil_le.mpr hle
    rw [← hceil] at h1
    omega
  exact_mod_cast (lt_div_iff₀ hza).mp hlt

private lemma lt_stateMax_sub_one_mul_exists (yi : V → ℤ) (z : V → ℕ)
    (hz : ∀ i, 1 ≤ z i) (hgap : 2 ≤ stateMax yi z - stateMin yi z) :
    ∃ b : V, yi b < (stateMax yi z - 1) * (z b : ℤ) := by
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun i ↦ ⌊(yi i : ℝ) / (z i : ℝ)⌋
  refine ⟨b, ?_⟩
  have hzb : (0 : ℝ) < (z b : ℝ) := Nat.cast_pos.mpr (hz b)
  have hfl : stateMin yi z = ⌊(yi b : ℝ) / (z b : ℝ)⌋ := hb
  have hlt : (yi b : ℝ) / (z b : ℝ) < ((stateMin yi z + 1 : ℤ) : ℝ) := by
    rw [hfl]; push_cast; exact Int.lt_floor_add_one _
  have hlt2 : (yi b : ℝ) / (z b : ℝ) < ((stateMax yi z - 1 : ℤ) : ℝ) := by
    have : ((stateMin yi z + 1 : ℤ) : ℝ) ≤ ((stateMax yi z - 1 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : stateMin yi z + 1 ≤ stateMax yi z - 1)
    exact lt_of_lt_of_le hlt this
  exact_mod_cast (div_lt_iff₀ hzb).mp hlt2

private lemma exists_z_ge_two (z : V → ℕ) (hz_sum : ∑ i : V, z i = 2 * Fintype.card V) :
    ∃ w : V, 2 ≤ z w := by
  by_contra! h
  have hle : ∑ i : V, z i ≤ ∑ _i : V, 1 := Finset.sum_le_sum fun i _ ↦ by
    have hi := h i; omega
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
  rw [hz_sum] at hle
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end ConsensusMeasures

section ConsensusReachability

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exists_walk_reduce [Nonempty V] {G : Digraph V} (hG : G.IsStronglyConnected)
    (D t : ℕ) (s : QuantizedConsensusState V)
    (hs : ∀ i, 1 ≤ s.z i) (hz_sum : ∑ i, s.z i = 2 * Fintype.card V)
    (yi : V → ℤ) (hy : ∀ i, s.y i = (yi i : ℝ))
    (hgap : 2 ≤ stateMax yi s.z - stateMin yi s.z) :
    ∃ (k : ℕ) (sk : QuantizedConsensusState V) (yik : V → ℤ),
      (∃ traj : ℕ → QuantizedConsensusState V,
        traj 0 = s ∧ traj k = sk ∧
        ∀ j < k, QuantizedConsensusStep G D (t + j) (traj j) (traj (j + 1))) ∧
      (∀ i, 1 ≤ sk.z i) ∧ ∑ i, sk.z i = 2 * Fintype.card V ∧
      (∀ i, sk.y i = (yik i : ℝ)) ∧
      ((stateMax yik sk.z - stateMin yik sk.z).toNat <
        (stateMax yi s.z - stateMin yi s.z).toNat ∨
       ((stateMax yik sk.z - stateMin yik sk.z).toNat =
          (stateMax yi s.z - stateMin yi s.z).toNat ∧
        stateExcess yik sk.z < stateExcess yi s.z)) := by
  let M : ℤ := stateMax yi s.z
  let m : ℤ := stateMin yi s.z
  let gap0 : ℕ := (M - m).toNat
  let ex0 : ℕ := stateExcess yi s.z
  let excesOf : (V → ℤ) → (V → ℕ) → ℕ := fun y z ↦
    ∑ i : V, (y i - (M - 1) * (z i : ℤ)).toNat
  have hex0_eq : excesOf yi s.z = ex0 := rfl
  have hm_lt : m ≤ M - 2 := by omega
  have hstep_preserves : ∀ (s0 s1 : QuantizedConsensusState V) (yi0 yi1 : V → ℤ),
      stateMax yi0 s0.z = M → m ≤ stateMin yi0 s0.z →
      (∀ j, Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ⌊(yi0 i : ℝ) / (s0.z i : ℝ)⌋) ≤
        ⌊(yi1 j : ℝ) / (s1.z j : ℝ)⌋) →
      (∀ j, ⌈(yi1 j : ℝ) / (s1.z j : ℝ)⌉ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⌈(yi0 i : ℝ) / (s0.z i : ℝ)⌉)) →
      stateMax yi1 s1.z ≤ M ∧ m ≤ stateMin yi1 s1.z ∧
      ((stateMax yi1 s1.z < M ∨ m < stateMin yi1 s1.z) →
        (stateMax yi1 s1.z - stateMin yi1 s1.z).toNat < gap0) := by
    intro s0 s1 yi0 yi1 hM0 hm0 hm1 hM1
    have hM_le : stateMax yi1 s1.z ≤ M :=
      Finset.sup'_le _ _ fun j _ ↦ (hM1 j).trans_eq hM0
    have hm_le : m ≤ stateMin yi1 s1.z :=
      Finset.le_inf' _ _ fun j _ ↦ hm0.trans (hm1 j)
    refine ⟨hM_le, hm_le, fun _ ↦ ?_⟩
    omega
  have walk_from_below : ∀ (l : List V) (t0 : ℕ) (s0 : QuantizedConsensusState V) (yi0 : V → ℤ),
      l.IsChain G.Adj →
      (∀ i, 1 ≤ s0.z i) → ∑ i, s0.z i = 2 * Fintype.card V →
      (∀ i, s0.y i = (yi0 i : ℝ)) →
      stateMax yi0 s0.z = M → m ≤ stateMin yi0 s0.z →
      excesOf yi0 s0.z ≤ ex0 →
      ∀ (w a : V), l.head? = some w → l.getLast? = some a →
        2 ≤ s0.z w → yi0 w < (M - 1) * (s0.z w : ℤ) → (M - 1) * (s0.z a : ℤ) < yi0 a →
        ∃ (k : ℕ) (sk : QuantizedConsensusState V) (yik : V → ℤ),
          (∃ traj : ℕ → QuantizedConsensusState V,
            traj 0 = s0 ∧ traj k = sk ∧
            ∀ j < k, QuantizedConsensusStep G D (t0 + j) (traj j) (traj (j + 1))) ∧
          (∀ i, 1 ≤ sk.z i) ∧ ∑ i, sk.z i = 2 * Fintype.card V ∧
          (∀ i, sk.y i = (yik i : ℝ)) ∧
          ((stateMax yik sk.z - stateMin yik sk.z).toNat < gap0 ∨
           ((stateMax yik sk.z - stateMin yik sk.z).toNat = gap0 ∧
            stateExcess yik sk.z < ex0)) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ _ _ _ _ _ _ _ w _ hhead _
      simp at hhead
    | cons u tl ih =>
      intro t0 s0 yi0 hl hs0 hz0 hy0 hM0 hm0 hEx0 w a hhead hlast hw_z hw_lt ha_gt
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        omega
      | cons v tl' =>
        have hrel : G.Adj u v := (List.isChain_cons_cons.mp hl).1
        have hchain_tl : (v :: tl').IsChain G.Adj := (List.isChain_cons_cons.mp hl).2
        have hlast_tl : (v :: tl').getLast? = some a := by
          simpa [List.getLast?_cons] using hlast
        by_cases huv : u = v
        · subst huv
          exact ih t0 s0 yi0 hchain_tl hs0 hz0 hy0 hM0 hm0 hEx0 u a rfl hlast_tl hw_z hw_lt ha_gt
        · obtain ⟨s1, hstep1, hs1, hy1_upd, hz1_upd⟩ :=
            exists_single_transfer_step G D t0 s0 hs0 hw_z hrel huv yi0 hy0
          obtain ⟨yi1, hy1, hm1, hM1⟩ := int_bounds_of_step hs0 hstep1 yi0 hy0
          have hy1_eq : ∀ i, yi1 i = if i = u then yi0 u - ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋
              else if i = v then yi0 v + ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ else yi0 i := by
            intro i
            have hR : (yi1 i : ℝ) = ((if i = u then yi0 u - ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋
                else if i = v then yi0 v + ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ else yi0 i : ℤ) : ℝ) := by
              rw [← hy1 i, hy1_upd i]
              split_ifs <;> push_cast <;> rfl
            exact Int.cast_injective hR
          have hz1_sum : ∑ i, s1.z i = 2 * Fintype.card V := by
            rw [hstep1.sum_z hs0, hz0]
          obtain ⟨hM1_le, hm1_le, hstrict⟩ :=
            hstep_preserves s0 s1 yi0 yi1 hM0 hm0 hm1 hM1
          by_cases hdrop : stateMax yi1 s1.z < M ∨ m < stateMin yi1 s1.z
          · refine ⟨1, s1, yi1, ⟨fun j ↦ if j = 0 then s0 else s1, rfl, rfl, fun j hj ↦ ?_⟩,
              hs1, hz1_sum, hy1, Or.inl (hstrict hdrop)⟩
            have : j = 0 := by omega
            subst this
            simpa using hstep1
          · have hM1_eq : stateMax yi1 s1.z = M := by omega
            have hzu : (0 : ℝ) < (s0.z u : ℝ) := Nat.cast_pos.mpr (hs0 u)
            have hfl_le : ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ ≤ M - 2 := by
              have hdiv : (yi0 u : ℝ) / (s0.z u : ℝ) < ((M - 1 : ℤ) : ℝ) := by
                rw [div_lt_iff₀ hzu]
                exact_mod_cast hw_lt
              have hlt : ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ < M - 1 := Int.floor_lt.mpr hdiv
              omega
            have hlt_floor1 : (yi0 u : ℝ) / (s0.z u : ℝ) <
                ((⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ + 1 : ℤ) : ℝ) := by
              push_cast; exact Int.lt_floor_add_one _
            have hyu_hi : yi0 u < (⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ + 1) * (s0.z u : ℤ) := by
              have hR := (div_lt_iff₀ hzu).mp hlt_floor1
              have hR' : (yi0 u : ℝ) < (((⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ + 1) *
                  (s0.z u : ℤ) : ℤ) : ℝ) := by
                push_cast at hR ⊢
                linarith [hR]
              exact Int.cast_lt.mp hR'
            have hdu_le : yi1 u - (M - 1) * (s1.z u : ℤ) ≤ 0 := by
              rw [hy1_eq u, hz1_upd u]
              simp only [↓reduceIte]
              have hz_cast : ((s0.z u - 1 : ℕ) : ℤ) = (s0.z u : ℤ) - 1 := by
                rw [Int.ofNat_sub (hs0 u)]; norm_num
              rw [hz_cast]
              nlinarith
            have hdv_lt : yi1 v - (M - 1) * (s1.z v : ℤ) ≤
                yi0 v - (M - 1) * (s0.z v : ℤ) - 1 := by
              rw [hy1_eq v, hz1_upd v]
              simp only [Ne.symm huv, ↓reduceIte]
              push_cast
              linarith
            have hex_other : ∀ i, i ≠ u → i ≠ v →
                (yi1 i - (M - 1) * (s1.z i : ℤ)).toNat =
                  (yi0 i - (M - 1) * (s0.z i : ℤ)).toNat := by
              intro i hiu hiv
              rw [hy1_eq i, hz1_upd i]
              simp only [hiu, hiv, ↓reduceIte]
            by_cases hv_pos : 0 < yi0 v - (M - 1) * (s0.z v : ℤ)
            · have hex_v : (yi1 v - (M - 1) * (s1.z v : ℤ)).toNat <
                  (yi0 v - (M - 1) * (s0.z v : ℤ)).toNat := by omega
              have hex_sum : excesOf yi1 s1.z < excesOf yi0 s0.z := by
                refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨v, Finset.mem_univ v, hex_v⟩
                by_cases hiu : i = u
                · subst hiu; omega
                · by_cases hiv : i = v
                  · subst hiv; omega
                  · exact le_of_eq (hex_other i hiu hiv)
              have hex_drop : stateExcess yi1 s1.z < ex0 := by
                have hdef : stateExcess yi1 s1.z = excesOf yi1 s1.z := by
                  simp [stateExcess, excesOf, hM1_eq]
                omega
              refine ⟨1, s1, yi1, ⟨fun j ↦ if j = 0 then s0 else s1, rfl, rfl, fun j hj ↦ ?_⟩,
                hs1, hz1_sum, hy1, ?_⟩
              · have : j = 0 := by omega
                subst this
                simpa using hstep1
              · by_cases hgap_lt : (stateMax yi1 s1.z - stateMin yi1 s1.z).toNat < gap0
                · exact Or.inl hgap_lt
                · exact Or.inr ⟨by omega, hex_drop⟩
            · have hv_neg : yi1 v < (M - 1) * (s1.z v : ℤ) := by omega
              have hv_z : 2 ≤ s1.z v := by
                rw [hz1_upd v]
                simp only [Ne.symm huv, ↓reduceIte]
                have := hs0 v; omega
              have hua : u ≠ a := by intro h; subst h; omega
              have hva : v ≠ a := by intro h; subst h; omega
              have ha_gt1 : (M - 1) * (s1.z a : ℤ) < yi1 a := by
                rw [hy1_eq a, hz1_upd a]
                simp only [hua.symm, hva.symm, ↓reduceIte]
                exact ha_gt
              have hex_sum : excesOf yi1 s1.z ≤ ex0 := by
                have heq : excesOf yi1 s1.z = excesOf yi0 s0.z := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  by_cases hiu : i = u
                  · subst hiu; omega
                  · by_cases hiv : i = v
                    · subst hiv; omega
                    · exact hex_other i hiu hiv
                omega
              obtain ⟨k', sk, yik, ⟨traj', h0', hk', hsteps'⟩, hsk_z, hsk_sum, hyk, hred⟩ :=
                ih (t0 + 1) s1 yi1 hchain_tl hs1 hz1_sum hy1 hM1_eq hm1_le hex_sum
                  v a rfl hlast_tl hv_z hv_neg ha_gt1
              refine ⟨k' + 1, sk, yik,
                ⟨fun j ↦ match j with | 0 => s0 | j' + 1 => traj' j', rfl, hk', fun j hj ↦ ?_⟩,
                hsk_z, hsk_sum, hyk, hred⟩
              cases j with
              | zero => simpa [h0'] using hstep1
              | succ j' =>
                have hj' := hsteps' j' (by omega)
                have hadd : t0 + (j' + 1) = t0 + 1 + j' := by omega
                rw [hadd]
                exact hj'
  have walk_excess_to_below : ∀ (l : List V) (t0 : ℕ) (s0 : QuantizedConsensusState V)
      (yi0 : V → ℤ),
      l.IsChain G.Adj →
      (∀ i, 1 ≤ s0.z i) → ∑ i, s0.z i = 2 * Fintype.card V →
      (∀ i, s0.y i = (yi0 i : ℝ)) →
      stateMax yi0 s0.z = M → m ≤ stateMin yi0 s0.z →
      excesOf yi0 s0.z ≤ ex0 →
      ∀ (w b : V), l.head? = some w → l.getLast? = some b →
        2 ≤ s0.z w → yi0 b < (M - 1) * (s0.z b : ℤ) →
        ∃ (k : ℕ) (sk : QuantizedConsensusState V) (yik : V → ℤ),
          (∃ traj : ℕ → QuantizedConsensusState V,
            traj 0 = s0 ∧ traj k = sk ∧
            ∀ j < k, QuantizedConsensusStep G D (t0 + j) (traj j) (traj (j + 1))) ∧
          (∀ i, 1 ≤ sk.z i) ∧ ∑ i, sk.z i = 2 * Fintype.card V ∧
          (∀ i, sk.y i = (yik i : ℝ)) ∧
          ((stateMax yik sk.z - stateMin yik sk.z).toNat < gap0 ∨
           ((stateMax yik sk.z - stateMin yik sk.z).toNat = gap0 ∧
            stateExcess yik sk.z < ex0)) := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ _ _ _ _ _ _ _ w _ hhead _
      simp at hhead
    | cons u tl ih =>
      intro t0 s0 yi0 hl hs0 hz0 hy0 hM0 hm0 hEx0 w b hhead hlast hw_z hb_lt
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hw_lt : yi0 u < (M - 1) * (s0.z u : ℤ)
      · obtain ⟨a, ha_gt⟩ := stateMax_sub_one_mul_lt_exists yi0 s0.z hs0
        rw [hM0] at ha_gt
        obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hG u a)
        let la := (G.arrowWalkEquiv u a p).1
        have hla := (G.arrowWalkEquiv u a p).2
        exact walk_from_below la t0 s0 yi0 hla.1 hs0 hz0 hy0 hM0 hm0 hEx0
          u a hla.2.1 hla.2.2 hw_z hw_lt ha_gt
      · cases tl with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          exact absurd hb_lt hw_lt
        | cons v tl' =>
          have hrel : G.Adj u v := (List.isChain_cons_cons.mp hl).1
          have hchain_tl : (v :: tl').IsChain G.Adj := (List.isChain_cons_cons.mp hl).2
          have hlast_tl : (v :: tl').getLast? = some b := by
            simpa [List.getLast?_cons] using hlast
          by_cases huv : u = v
          · subst huv
            exact ih t0 s0 yi0 hchain_tl hs0 hz0 hy0 hM0 hm0 hEx0 u b rfl hlast_tl hw_z hb_lt
          · obtain ⟨s1, hstep1, hs1, hy1_upd, hz1_upd⟩ :=
              exists_single_transfer_step G D t0 s0 hs0 hw_z hrel huv yi0 hy0
            obtain ⟨yi1, hy1, hm1, hM1⟩ := int_bounds_of_step hs0 hstep1 yi0 hy0
            have hy1_eq : ∀ i, yi1 i = if i = u then yi0 u - ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋
                else if i = v then yi0 v + ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ else yi0 i := by
              intro i
              have hR : (yi1 i : ℝ) = ((if i = u then yi0 u - ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋
                  else if i = v then yi0 v + ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ else yi0 i : ℤ) : ℝ) := by
                rw [← hy1 i, hy1_upd i]
                split_ifs <;> push_cast <;> rfl
              exact Int.cast_injective hR
            have hz1_sum : ∑ i, s1.z i = 2 * Fintype.card V := by
              rw [hstep1.sum_z hs0, hz0]
            obtain ⟨hM1_le, hm1_le, hstrict⟩ :=
              hstep_preserves s0 s1 yi0 yi1 hM0 hm0 hm1 hM1
            by_cases hdrop : stateMax yi1 s1.z < M ∨ m < stateMin yi1 s1.z
            · refine ⟨1, s1, yi1, ⟨fun j ↦ if j = 0 then s0 else s1, rfl, rfl, fun j hj ↦ ?_⟩,
                hs1, hz1_sum, hy1, Or.inl (hstrict hdrop)⟩
              have : j = 0 := by omega
              subst this
              simpa using hstep1
            · have hM1_eq : stateMax yi1 s1.z = M := by omega
              have hzu : (0 : ℝ) < (s0.z u : ℝ) := Nat.cast_pos.mpr (hs0 u)
              have hceil_u : ⌈(yi0 u : ℝ) / (s0.z u : ℝ)⌉ ≤ M := by
                rw [← hM0]
                exact Finset.le_sup' (f := fun i ↦ ⌈(yi0 i : ℝ) / (s0.z i : ℝ)⌉) (Finset.mem_univ u)
              have hdiv_ge : ((M - 1 : ℤ) : ℝ) ≤ (yi0 u : ℝ) / (s0.z u : ℝ) := by
                rw [le_div_iff₀ hzu]
                exact_mod_cast (by omega : (M - 1) * (s0.z u : ℤ) ≤ yi0 u)
              have hdiv_le : (yi0 u : ℝ) / (s0.z u : ℝ) ≤ (M : ℝ) := Int.ceil_le.mp hceil_u
              have hfl_ge : M - 1 ≤ ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ := Int.le_floor.mpr hdiv_ge
              have hfl_le : ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ ≤ M :=
                Int.floor_le_iff.mpr (lt_of_le_of_lt hdiv_le (by linarith))
              have hex_other : ∀ i, i ≠ u → i ≠ v →
                  (yi1 i - (M - 1) * (s1.z i : ℤ)).toNat =
                    (yi0 i - (M - 1) * (s0.z i : ℤ)).toNat := by
                intro i hiu hiv
                rw [hy1_eq i, hz1_upd i]
                simp only [hiu, hiv, ↓reduceIte]
              have hdu_eq : yi1 u - (M - 1) * (s1.z u : ℤ) =
                  yi0 u - (M - 1) * (s0.z u : ℤ) -
                    (⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ - (M - 1)) := by
                rw [hy1_eq u, hz1_upd u]
                simp only [↓reduceIte]
                have hz_cast : ((s0.z u - 1 : ℕ) : ℤ) = (s0.z u : ℤ) - 1 := by
                  rw [Int.ofNat_sub (hs0 u)]; norm_num
                rw [hz_cast]
                ring
              have hdv_eq : yi1 v - (M - 1) * (s1.z v : ℤ) =
                  yi0 v - (M - 1) * (s0.z v : ℤ) +
                    (⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ - (M - 1)) := by
                rw [hy1_eq v, hz1_upd v]
                simp only [Ne.symm huv, ↓reduceIte]
                push_cast
                ring
              have hub : u ≠ b := by intro h; subst h; exact hw_lt hb_lt
              have hv_z : 2 ≤ s1.z v := by
                rw [hz1_upd v]
                simp only [Ne.symm huv, ↓reduceIte]
                have := hs0 v; omega
              by_cases hflM : ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ = M
              · have hyu_exact : yi0 u = M * (s0.z u : ℤ) := by
                  have hgeM : (M : ℝ) ≤ (yi0 u : ℝ) / (s0.z u : ℝ) := by
                    rw [← hflM]; exact Int.floor_le _
                  exact_mod_cast le_antisymm ((div_le_iff₀ hzu).mp hdiv_le)
                    ((le_div_iff₀ hzu).mp hgeM)
                have hdu_ge2 : 2 ≤ yi0 u - (M - 1) * (s0.z u : ℤ) := by
                  rw [hyu_exact]
                  have : (s0.z u : ℤ) ≥ 2 := by exact_mod_cast hw_z
                  nlinarith
                have hex_u : (yi1 u - (M - 1) * (s1.z u : ℤ)).toNat =
                    (yi0 u - (M - 1) * (s0.z u : ℤ)).toNat - 1 ∧
                    (yi1 u - (M - 1) * (s1.z u : ℤ)).toNat <
                    (yi0 u - (M - 1) * (s0.z u : ℤ)).toNat := by omega
                by_cases hv_neg : yi0 v < (M - 1) * (s0.z v : ℤ)
                · have hex_sum : excesOf yi1 s1.z < excesOf yi0 s0.z := by
                    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨u, Finset.mem_univ u, hex_u.2⟩
                    by_cases hiu : i = u
                    · subst hiu; omega
                    · by_cases hiv : i = v
                      · subst hiv; omega
                      · exact le_of_eq (hex_other i hiu hiv)
                  have hex_drop : stateExcess yi1 s1.z < ex0 := by
                    have hdef : stateExcess yi1 s1.z = excesOf yi1 s1.z := by
                      simp [stateExcess, excesOf, hM1_eq]
                    omega
                  refine ⟨1, s1, yi1, ⟨fun j ↦ if j = 0 then s0 else s1, rfl, rfl, fun j hj ↦ ?_⟩,
                    hs1, hz1_sum, hy1, ?_⟩
                  · have : j = 0 := by omega
                    subst this
                    simpa using hstep1
                  · by_cases hgap_lt : (stateMax yi1 s1.z - stateMin yi1 s1.z).toNat < gap0
                    · exact Or.inl hgap_lt
                    · exact Or.inr ⟨by omega, hex_drop⟩
                · have hvb : v ≠ b := by intro h; subst h; exact hv_neg hb_lt
                  have hb_lt1 : yi1 b < (M - 1) * (s1.z b : ℤ) := by
                    rw [hy1_eq b, hz1_upd b]
                    simp only [hub.symm, hvb.symm, ↓reduceIte]
                    exact hb_lt
                  have hex_v : (yi1 v - (M - 1) * (s1.z v : ℤ)).toNat =
                      (yi0 v - (M - 1) * (s0.z v : ℤ)).toNat + 1 := by omega
                  have hex_eq : excesOf yi1 s1.z = excesOf yi0 s0.z := by
                    let f1 : V → ℕ := fun i ↦ (yi1 i - (M - 1) * (s1.z i : ℤ)).toNat
                    let f0 : V → ℕ := fun i ↦ (yi0 i - (M - 1) * (s0.z i : ℤ)).toNat
                    change ∑ i, f1 i = ∑ i, f0 i
                    have hsplit1 : ∑ i, f1 i = f1 u + f1 v + ∑ i ∈ Finset.univ.filter
                        (fun i ↦ i ≠ u ∧ i ≠ v), f1 i := by
                      rw [← Finset.add_sum_erase Finset.univ f1 (Finset.mem_univ u),
                        ← Finset.add_sum_erase (Finset.univ.erase u) f1
                          (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)]
                      have hfil : ((Finset.univ.erase u).erase v) =
                          Finset.univ.filter (fun i ↦ i ≠ u ∧ i ≠ v) := by
                        ext i; simp [and_comm]
                      rw [hfil]; ring
                    have hsplit0 : ∑ i, f0 i = f0 u + f0 v + ∑ i ∈ Finset.univ.filter
                        (fun i ↦ i ≠ u ∧ i ≠ v), f0 i := by
                      rw [← Finset.add_sum_erase Finset.univ f0 (Finset.mem_univ u),
                        ← Finset.add_sum_erase (Finset.univ.erase u) f0
                          (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)]
                      have hfil : ((Finset.univ.erase u).erase v) =
                          Finset.univ.filter (fun i ↦ i ≠ u ∧ i ≠ v) := by
                        ext i; simp [and_comm]
                      rw [hfil]; ring
                    have hrem : ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ u ∧ i ≠ v), f1 i =
                        ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ u ∧ i ≠ v), f0 i :=
                      Finset.sum_congr rfl fun i hi ↦ by
                        rcases Finset.mem_filter.mp hi with ⟨_, hiu, hiv⟩
                        exact hex_other i hiu hiv
                    rw [hsplit1, hsplit0, hrem]
                    have hf1u : f1 u = f0 u - 1 := hex_u.1
                    have hf1v : f1 v = f0 v + 1 := hex_v
                    have hf0u_pos : 1 ≤ f0 u := by
                      change 1 ≤ (yi0 u - (M - 1) * (s0.z u : ℤ)).toNat; omega
                    omega
                  have hex_sum : excesOf yi1 s1.z ≤ ex0 := by omega
                  obtain ⟨k', sk, yik, ⟨traj', h0', hk', hsteps'⟩, hsk_z, hsk_sum, hyk, hred⟩ :=
                    ih (t0 + 1) s1 yi1 hchain_tl hs1 hz1_sum hy1 hM1_eq hm1_le hex_sum
                      v b rfl hlast_tl hv_z hb_lt1
                  refine ⟨k' + 1, sk, yik,
                    ⟨fun j ↦ match j with | 0 => s0 | j' + 1 => traj' j', rfl, hk', fun j hj ↦ ?_⟩,
                    hsk_z, hsk_sum, hyk, hred⟩
                  cases j with
                  | zero => simpa [h0'] using hstep1
                  | succ j' =>
                    have hj' := hsteps' j' (by omega)
                    have hadd : t0 + (j' + 1) = t0 + 1 + j' := by omega
                    rw [hadd]
                    exact hj'
              · have hfl_eq : ⌊(yi0 u : ℝ) / (s0.z u : ℝ)⌋ = M - 1 := by omega
                have hex_eq : excesOf yi1 s1.z = excesOf yi0 s0.z := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  by_cases hiu : i = u
                  · subst hiu; omega
                  · by_cases hiv : i = v
                    · subst hiv; omega
                    · exact hex_other i hiu hiv
                have hex_sum : excesOf yi1 s1.z ≤ ex0 := by omega
                have hb_lt1 : yi1 b < (M - 1) * (s1.z b : ℤ) := by
                  by_cases hvb : b = v
                  · subst hvb; omega
                  · rw [hy1_eq b, hz1_upd b]
                    simp only [hub.symm, hvb, ↓reduceIte]
                    exact hb_lt
                obtain ⟨k', sk, yik, ⟨traj', h0', hk', hsteps'⟩, hsk_z, hsk_sum, hyk, hred⟩ :=
                  ih (t0 + 1) s1 yi1 hchain_tl hs1 hz1_sum hy1 hM1_eq hm1_le hex_sum
                    v b rfl hlast_tl hv_z hb_lt1
                refine ⟨k' + 1, sk, yik,
                  ⟨fun j ↦ match j with | 0 => s0 | j' + 1 => traj' j', rfl, hk', fun j hj ↦ ?_⟩,
                  hsk_z, hsk_sum, hyk, hred⟩
                cases j with
                | zero => simpa [h0'] using hstep1
                | succ j' =>
                  have hj' := hsteps' j' (by omega)
                  have hadd : t0 + (j' + 1) = t0 + 1 + j' := by omega
                  rw [hadd]
                  exact hj'
  obtain ⟨w, hw_z⟩ := exists_z_ge_two s.z hz_sum
  obtain ⟨b, hb_lt⟩ := lt_stateMax_sub_one_mul_exists yi s.z hs hgap
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hG w b)
  let l := (G.arrowWalkEquiv w b p).1
  have hl := (G.arrowWalkEquiv w b p).2
  exact walk_excess_to_below l t s yi hl.1 hs hz_sum hy rfl le_rfl (le_of_eq hex0_eq)
    w b hl.2.1 hl.2.2 hw_z hb_lt

/-- **Finite-time reachability of Algorithm 2**: on a nonempty finite strongly connected digraph `G`
with `0 < D` and `G.diam ≤ D`, for any initial vector `ρ` satisfying `∀ i, ∃ k : ℤ, 2 * ρ i = k`
(for example `ρ i = symMidRiseQuant Δ (z_in i) / Δ`), there exists a terminating execution
`QuantizedConsensusRun G D Δ ρ`. -/
theorem exists_quantizedConsensusRun [Nonempty V] {G : Digraph V} (hG : G.IsStronglyConnected)
    {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D) (Δ : ℝ) {ρ : V → ℝ}
    (hInt : ∀ i : V, ∃ yi0 : ℤ, 2 * ρ i = (yi0 : ℝ)) :
    Nonempty (QuantizedConsensusRun G D Δ ρ) := by
  have hreach : ∀ N1 N2 : ℕ, ∀ (t : ℕ) (s : QuantizedConsensusState V) (yi : V → ℤ),
      (stateMax yi s.z - stateMin yi s.z).toNat ≤ N1 →
      stateExcess yi s.z ≤ N2 →
      (∀ i, 1 ≤ s.z i) → ∑ i, s.z i = 2 * Fintype.card V → (∀ i, s.y i = (yi i : ℝ)) →
      ∃ (steps : ℕ) (traj : ℕ → QuantizedConsensusState V),
        0 < steps ∧ (t + steps) % D = 0 ∧ traj 0 = s ∧
        (∀ j < steps, QuantizedConsensusStep G D (t + j) (traj j) (traj (j + 1))) ∧
        (∀ i : V, (traj steps).M i - (traj steps).m i ≤ 1) := by
    intro N1
    induction N1 using Nat.strongRecOn with
    | ind N1 ih1 =>
      intro N2
      induction N2 using Nat.strongRecOn with
      | ind N2 ih2 =>
        intro t s yi hN1 hN2 hs hz_sum hy
        by_cases hgap : stateMax yi s.z - stateMin yi s.z ≤ 1
        · let rem : ℕ := D - t % D
          let total : ℕ := rem + D
          have htotal_pos : 0 < total := by omega
          have hmod_rem : (t + rem) % D = 0 := by
            have hlt : t % D < D := Nat.mod_lt t hD
            have hdiv := Nat.div_add_mod t D
            have heq : t + rem = (t / D + 1) * D := by
              dsimp [rem]
              rw [Nat.add_mul, Nat.one_mul, mul_comm (t / D) D]
              omega
            rw [heq, Nat.mul_mod_left]
          have hmod_total : (t + total) % D = 0 := by
            have heq : t + total = t + rem + D := by dsimp [total]; omega
            rw [heq, Nat.add_mod, hmod_rem, Nat.mod_self]
            simp
          obtain ⟨traj, h0, hsteps, hyz⟩ := exists_self_steps G D t total s hs
          refine ⟨total, traj, htotal_pos, hmod_total, h0, hsteps, fun i ↦ ?_⟩
          let k0 : ℕ := t / D + 1
          have hk0_eq : k0 * D = t + rem := by
            have hdiv := Nat.div_add_mod t D
            have hlt : t % D < D := Nat.mod_lt t hD
            dsimp [k0, rem]
            rw [Nat.add_mul, Nat.one_mul, mul_comm (t / D) D]
            omega
          have hk1_eq : (k0 + 1) * D = t + total := by
            dsimp [total]
            rw [Nat.add_mul, Nat.one_mul, hk0_eq]
            omega
          let trajShift : ℕ → QuantizedConsensusState V := fun idx ↦
            if idx < t then s else traj (idx - t)
          have hstep_blk : ∀ r, r < D → QuantizedConsensusStep G D (k0 * D + r)
              (trajShift (k0 * D + r)) (trajShift (k0 * D + r + 1)) := by
            intro r hr
            have hsub1 : ¬ k0 * D + r < t := by rw [hk0_eq]; omega
            have hsub2 : ¬ k0 * D + r + 1 < t := by rw [hk0_eq]; omega
            simp only [trajShift, hsub1, hsub2, ↓reduceIte]
            have hlt : k0 * D + r - t < total := by
              rw [hk0_eq]; dsimp [total]; omega
            have heq1 : t + (k0 * D + r - t) = k0 * D + r := by rw [hk0_eq]; omega
            have heq2 : k0 * D + r - t + 1 = k0 * D + r + 1 - t := by rw [hk0_eq]; omega
            have hst := hsteps (k0 * D + r - t) hlt
            rw [heq1, heq2] at hst
            exact hst
          have hend := epoch_end_consensus hG hD hDiam k0 hstep_blk i
          have hk0_sub : ¬ k0 * D < t := by rw [hk0_eq]; omega
          have hk1_sub : ¬ (k0 + 1) * D < t := by rw [hk1_eq]; omega
          have hrem_le : k0 * D - t ≤ total := by rw [hk0_eq]; omega
          have hyz_rem := hyz (k0 * D - t) hrem_le
          have h_total_eq : (k0 + 1) * D - t = total := by rw [hk1_eq]; omega
          simp only [trajShift, hk0_sub, hk1_sub, ↓reduceIte, h_total_eq] at hend
          rw [hyz_rem.1, hyz_rem.2] at hend
          have hM_eq : (traj total).M i = stateMax yi s.z := by
            rw [hend.1]
            dsimp [stateMax]
            congr 1
            ext u
            rw [hy u]
          have hm_eq : (traj total).m i = stateMin yi s.z := by
            rw [hend.2]
            dsimp [stateMin]
            congr 1
            ext u
            rw [hy u]
          rw [hM_eq, hm_eq]
          exact hgap
        · have hgap2 : 2 ≤ stateMax yi s.z - stateMin yi s.z := by omega
          obtain ⟨k, sk, yik, ⟨traj1, h01, hk1, hsteps1⟩, hsk_z, hsk_sum, hyk, hred⟩ :=
            exists_walk_reduce hG D t s hs hz_sum yi hy hgap2
          have hnext : ∃ (steps2 : ℕ) (traj2 : ℕ → QuantizedConsensusState V),
              0 < steps2 ∧ (t + k + steps2) % D = 0 ∧ traj2 0 = sk ∧
              (∀ j < steps2, QuantizedConsensusStep G D (t + k + j) (traj2 j) (traj2 (j + 1))) ∧
              (∀ i : V, (traj2 steps2).M i - (traj2 steps2).m i ≤ 1) := by
            rcases hred with hlt1 | ⟨heq1, hlt2⟩
            · exact ih1 (stateMax yik sk.z - stateMin yik sk.z).toNat (by omega)
                (stateExcess yik sk.z) (t + k) sk yik le_rfl le_rfl hsk_z hsk_sum hyk
            · exact ih2 (stateExcess yik sk.z) (by omega)
                (t + k) sk yik (by omega) le_rfl hsk_z hsk_sum hyk
          obtain ⟨steps2, traj2, h2_pos, h2_mod, h2_0, h2_steps, h2_stop⟩ := hnext
          refine ⟨k + steps2, fun j ↦ if j < k then traj1 j else traj2 (j - k),
            by omega, ?_, ?_, ?_, ?_⟩
          · have heq : t + (k + steps2) = t + k + steps2 := by omega
            rw [heq]; exact h2_mod
          · by_cases hk0 : 0 < k
            · simp [hk0, h01]
            · have hk_zero : k = 0 := by omega
              subst hk_zero
              simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
              exact h2_0.trans (hk1.symm.trans h01)
          · intro j hj
            dsimp only
            by_cases hjk : j < k
            · simp only [hjk, ↓reduceIte]
              by_cases hj1 : j + 1 < k
              · simp only [hj1, ↓reduceIte]
                exact hsteps1 j hjk
              · have hj_eq : j + 1 = k := by omega
                simp only [hj1, ↓reduceIte]
                have hrhs : traj2 (j + 1 - k) = traj1 (j + 1) := by
                  rw [hj_eq, Nat.sub_self, h2_0, ← hk1]
                rw [hrhs]
                exact hsteps1 j hjk
            · have hj1 : ¬ j + 1 < k := by omega
              simp only [hjk, hj1, ↓reduceIte]
              have heq_t : t + j = t + k + (j - k) := by omega
              have heq_s : j + 1 - k = (j - k) + 1 := by omega
              rw [heq_t, heq_s]
              exact h2_steps (j - k) (by omega)
          · have hnk : ¬ k + steps2 < k := by omega
            simp only [hnk, ↓reduceIte, Nat.add_sub_cancel_left]
            exact h2_stop
  choose yi0 hyi0 using hInt
  let s0 := initQuantizedConsensus ρ
  have hs0 : ∀ i, 1 ≤ s0.z i := fun _ ↦ by
    dsimp [s0]; rw [initQuantizedConsensus_def]; norm_num
  have hz0 : ∑ i : V, s0.z i = 2 * Fintype.card V := by
    dsimp [s0]; rw [initQuantizedConsensus_def]; simp [mul_comm]
  have hy0 : ∀ i, s0.y i = (yi0 i : ℝ) := fun i ↦ by
    dsimp [s0]; rw [initQuantizedConsensus_def]; exact hyi0 i
  obtain ⟨steps, traj, hpos, hmod, hinit, hsteps, hstop⟩ :=
    hreach (stateMax yi0 s0.z - stateMin yi0 s0.z).toNat (stateExcess yi0 s0.z)
      0 s0 yi0 le_rfl le_rfl hs0 hz0 hy0
  exact ⟨⟨steps, hpos, by simpa using hmod, traj, hinit,
    fun t ht ↦ by simpa using hsteps t ht, hstop⟩⟩

/-- Finite-time reachability of Algorithm 2 on inputs `ρ i = symMidRiseQuant Δ (z_in i) / Δ`
when `Δ ≠ 0`. -/
theorem exists_quantizedConsensusRun_of_symMidRiseQuant [Nonempty V]
    {G : Digraph V} (hG : G.IsStronglyConnected)
    {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D) {Δ : ℝ} (hΔ : Δ ≠ 0) (z_in : V → ℝ) :
    Nonempty (QuantizedConsensusRun G D Δ (fun i ↦ symMidRiseQuant Δ (z_in i) / Δ)) :=
  exists_quantizedConsensusRun hG hD hDiam Δ fun i ↦
    ⟨2 * ⌊z_in i / Δ⌋ + 1, two_mul_symMidRiseQuant_div hΔ (z_in i)⟩

end ConsensusReachability

end Papers.arxiv_2504_16477
