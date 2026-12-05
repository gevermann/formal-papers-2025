module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2505_08020.KeyLemma

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Winding Number on Cycles in List Colouring Reconfiguration

Formalizes the winding-number lower bound and invariant of Section 4.1 of `arXiv:2505.08020`:
- `cycleEdgeSign`, `windingNumber`, `three_mul_windingNumber_eq`: signed edge weight along
  oriented cycle edges and exact integrality `3 * windingNumber a = ∑ i, cycleEdgeSign a i`.
- `windingNumber_invariant`: invariance of `windingNumber` under `ListRecoloringEquiv` on
  `cycleGraph n` (`n ≥ 3`).
- `exists_two_unfrozen_not_equiv_cycleGraph`: for `n ≥ 8`, construction of two unfrozen
  `3`-colourings of `cycleGraph n` whose winding numbers differ by `2` and which are not
  `ListRecoloringEquiv`.
- `cycleGraph_recoloring_classes_ge`: for `n ≥ 3`, at least `(n + 4) / 6` pairwise
  inequivalent `3`-colourings of `cycleGraph n`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Example (lines 954-976): `cycleEdgeSign`, `windingNumber`, `three_mul_windingNumber_eq`,
  `windingNumber_invariant`, `exists_two_unfrozen_not_equiv_cycleGraph`,
  `cycleGraph_recoloring_classes_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section WindingNumber

private def nextFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

private def prevFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ i.pos⟩

private lemma nextFin_prevFin {n : ℕ} (i : Fin n) : nextFin (prevFin i) = i := by
  ext
  have hi : i.val < n := i.isLt
  have h1 : (i.val + (n - 1)) % n + 1 ≡ i.val + n [MOD n] := by
    change ((i.val + (n - 1)) % n + 1) % n = (i.val + n) % n
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : i.val + (n - 1) + 1 = i.val + n := by omega
    rw [this]
  change ((i.val + (n - 1)) % n + 1) % n = i.val
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma prevFin_nextFin {n : ℕ} (i : Fin n) : prevFin (nextFin i) = i := by
  ext
  have hi : i.val < n := i.isLt
  change ((i.val + 1) % n + (n - 1)) % n = i.val
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : i.val + 1 + (n - 1) = i.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma nextFin_bijective (n : ℕ) : Function.Bijective (@nextFin n) :=
  Function.bijective_iff_has_inverse.mpr ⟨prevFin, prevFin_nextFin, nextFin_prevFin⟩

private lemma nextFin_eq_add_one {m : ℕ} (i : Fin (m + 3)) : nextFin i = i + 1 := by
  ext
  simp [nextFin, Fin.val_add]

private lemma prevFin_eq_sub_one {m : ℕ} (i : Fin (m + 3)) : prevFin i = i - 1 := by
  ext
  have hi : i.val < m + 3 := i.isLt
  simp only [prevFin, Fin.val_sub, Fin.val_one]
  have : m + 3 - 1 + i.val = i.val + (m + 3 - 1) := by omega
  rw [this]

/-- Signed edge weight `f_a(e_i)` along the oriented cycle edge `(i, i + 1)` on `Fin 3`. -/
@[expose] def cycleEdgeSign {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) (i : Fin n) : ℤ :=
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
  if a j = a i + 1 then 1 else if a i = a j + 1 then -1 else 0

/-- Definitional expansion of `cycleEdgeSign`. -/
lemma cycleEdgeSign_def {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) (i : Fin n) :
    cycleEdgeSign a i =
      let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
      if a j = a i + 1 then 1 else if a i = a j + 1 then -1 else 0 := rfl

/-- The winding number `f(a) = (1 / 3) * ∑ i, cycleEdgeSign a i` of a `3`-colouring `a` of
`cycleGraph n`. -/
@[expose] def windingNumber {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) : ℤ :=
  (∑ i : Fin n, cycleEdgeSign a i) / 3

/-- Definitional expansion of `windingNumber`. -/
lemma windingNumber_def {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) :
    windingNumber a = (∑ i : Fin n, cycleEdgeSign a i) / 3 := rfl

private lemma cycleEdgeSign_mod_three (x y : Fin 3) :
    (3 : ℤ) ∣ (if y = x + 1 then (1 : ℤ) else if x = y + 1 then -1 else 0) -
      ((y.val : ℤ) - (x.val : ℤ)) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma three_dvd_sum_cycleEdgeSign {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) :
    (3 : ℤ) ∣ ∑ i : Fin n, cycleEdgeSign a i := by
  have hdiff : ∑ i : Fin n, (((a (nextFin i)).val : ℤ) - (a i).val) = 0 := by
    rw [Finset.sum_sub_distrib,
      Fintype.sum_bijective nextFin (nextFin_bijective n) _ (fun i ↦ ((a i).val : ℤ))
        fun _ ↦ rfl, sub_self]
  have hdvd : (3 : ℤ) ∣
      ∑ i : Fin n, (cycleEdgeSign a i - (((a (nextFin i)).val : ℤ) - (a i).val)) :=
    Finset.dvd_sum fun i _ ↦ cycleEdgeSign_mod_three (a i) (a (nextFin i))
  rw [Finset.sum_sub_distrib, hdiff, sub_zero] at hdvd
  exact hdvd

/-- The winding number of every `3`-colouring of `cycleGraph n` is an exact integer:
`3 * windingNumber a = ∑ i, cycleEdgeSign a i`. -/
theorem three_mul_windingNumber_eq {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) :
    3 * windingNumber a = ∑ i : Fin n, cycleEdgeSign a i :=
  Int.mul_ediv_cancel' (three_dvd_sum_cycleEdgeSign a)

private lemma cycleEdgeSign_pair_zero {x y : Fin 3} (hxy : x ≠ y) :
    (if y = x + 1 then (1 : ℤ) else if x = y + 1 then -1 else 0) +
      (if x = y + 1 then (1 : ℤ) else if y = x + 1 then -1 else 0) = 0 := by
  fin_cases x <;> fin_cases y <;> simp_all

private lemma third_color_eq {c₁ c₂ d₁ d₂ : Fin 3} (hc : c₁ ≠ c₂)
    (h11 : d₁ ≠ c₁) (h12 : d₁ ≠ c₂) (h21 : d₂ ≠ c₁) (h22 : d₂ ≠ c₂) : d₁ = d₂ := by
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases d₁ <;> fin_cases d₂ <;> simp_all

private lemma sum_cycleEdgeSign_of_adj {m : ℕ} {c₁ c₂ : (cycleGraph (m + 3)).Coloring (Fin 3)}
    (hadj : ((cycleGraph (m + 3)).recoloringGraph (Fin 3)).Adj c₁ c₂) :
    ∑ i : Fin (m + 3), cycleEdgeSign c₁ i = ∑ i : Fin (m + 3), cycleEdgeSign c₂ i := by
  obtain ⟨v, hne, huniq⟩ := recoloringGraph_adj_iff_existsUnique.mp hadj
  have h1ne0 : (1 : Fin (m + 3)) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    rw [Fin.val_one, Fin.val_zero] at hval
    omega
  have hne_prev : v - 1 ≠ v := fun h ↦ h1ne0 (sub_eq_self.mp h)
  have hne_next : v + 1 ≠ v := fun h ↦ h1ne0 (add_eq_left.mp h)
  have hne_pn : v - 1 ≠ v + 1 := by
    intro h
    have h2 : (1 : Fin (m + 3)) + 1 = 0 := by
      calc (1 : Fin (m + 3)) + 1
          = (v + 1) - (v - 1) := by abel
        _ = (v - 1) - (v - 1) := by rw [← h]
        _ = 0 := sub_self _
    have hval := congrArg Fin.val h2
    rw [Fin.val_add, Fin.val_one, Fin.val_zero,
      Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at hval
    omega
  have heq_prev : c₂ (v - 1) = c₁ (v - 1) := by
    by_contra h
    exact hne_prev (huniq (v - 1) (Ne.symm h))
  have heq_next : c₂ (v + 1) = c₁ (v + 1) := by
    by_contra h
    exact hne_next (huniq (v + 1) (Ne.symm h))
  have hadj_prev : (cycleGraph (m + 3)).Adj (v - 1) v := by
    rw [cycleGraph_adj]; right; rw [sub_sub_cancel]
  have hadj_next : (cycleGraph (m + 3)).Adj v (v + 1) := by
    rw [cycleGraph_adj]; right; rw [add_sub_cancel_left]
  have hnbr_eq : c₁ (v - 1) = c₁ (v + 1) := by
    refine third_color_eq hne ?_ ?_ ?_ ?_
    · exact c₁.valid hadj_prev
    · rw [← heq_prev]; exact c₂.valid hadj_prev
    · exact (c₁.valid hadj_next).symm
    · rw [← heq_next]; exact (c₂.valid hadj_next).symm
  have hother : ∀ i : Fin (m + 3), i ≠ v - 1 → i ≠ v →
      cycleEdgeSign c₁ i = cycleEdgeSign c₂ i := by
    intro i hi1 hi2
    have hni : nextFin i ≠ v := by
      rw [nextFin_eq_add_one]
      intro h
      exact hi1 (eq_sub_of_add_eq h)
    have hc_i : c₁ i = c₂ i := by
      by_contra h
      exact hi2 (huniq i h)
    have hc_ni : c₁ (nextFin i) = c₂ (nextFin i) := by
      by_contra h
      exact hni (huniq (nextFin i) h)
    change (if c₁ (nextFin i) = c₁ i + 1 then (1 : ℤ)
        else if c₁ i = c₁ (nextFin i) + 1 then -1 else 0) =
      (if c₂ (nextFin i) = c₂ i + 1 then (1 : ℤ)
        else if c₂ i = c₂ (nextFin i) + 1 then -1 else 0)
    rw [hc_i, hc_ni]
  have hpair1 : cycleEdgeSign c₁ (v - 1) + cycleEdgeSign c₁ v = 0 := by
    change (if c₁ (nextFin (v - 1)) = c₁ (v - 1) + 1 then (1 : ℤ)
        else if c₁ (v - 1) = c₁ (nextFin (v - 1)) + 1 then -1 else 0) +
      (if c₁ (nextFin v) = c₁ v + 1 then (1 : ℤ)
        else if c₁ v = c₁ (nextFin v) + 1 then -1 else 0) = 0
    rw [nextFin_eq_add_one, nextFin_eq_add_one, sub_add_cancel, hnbr_eq]
    exact cycleEdgeSign_pair_zero ((c₁.valid hadj_next).symm)
  have hpair2 : cycleEdgeSign c₂ (v - 1) + cycleEdgeSign c₂ v = 0 := by
    change (if c₂ (nextFin (v - 1)) = c₂ (v - 1) + 1 then (1 : ℤ)
        else if c₂ (v - 1) = c₂ (nextFin (v - 1)) + 1 then -1 else 0) +
      (if c₂ (nextFin v) = c₂ v + 1 then (1 : ℤ)
        else if c₂ v = c₂ (nextFin v) + 1 then -1 else 0) = 0
    rw [nextFin_eq_add_one, nextFin_eq_add_one, sub_add_cancel, heq_prev, heq_next, hnbr_eq]
    exact cycleEdgeSign_pair_zero (by rw [← heq_next]; exact (c₂.valid hadj_next).symm)
  let S := ((Finset.univ : Finset (Fin (m + 3))).erase v).erase (v - 1)
  have hv_mem : v ∈ (Finset.univ : Finset (Fin (m + 3))) := Finset.mem_univ v
  have hprev_mem : v - 1 ∈ (Finset.univ : Finset (Fin (m + 3))).erase v :=
    Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ _⟩
  have hsplit : ∀ f : Fin (m + 3) → ℤ,
      ∑ i : Fin (m + 3), f i = f (v - 1) + f v + ∑ i ∈ S, f i := fun f ↦ by
    rw [← Finset.add_sum_erase _ f hv_mem,
      ← Finset.add_sum_erase ((Finset.univ : Finset (Fin (m + 3))).erase v) f hprev_mem]
    ring
  rw [hsplit (cycleEdgeSign c₁), hsplit (cycleEdgeSign c₂), hpair1, hpair2, zero_add, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hi
  exact hother i hi.1 hi.2.1

/-- The winding number is invariant under `ListRecoloringEquiv` on `cycleGraph n` (`n ≥ 3`). -/
theorem windingNumber_invariant {n : ℕ} (hn : 3 ≤ n) {L : Fin n → Finset (Fin 3)}
    {a b : (cycleGraph n).Coloring (Fin 3)}
    (h : ListRecoloringEquiv (cycleGraph n) L a b) :
    windingNumber a = windingNumber b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ha, hb, ⟨w⟩⟩ := h
  have hw : ∀ {x y : {c : (cycleGraph (m + 3)).Coloring (Fin 3) // c.RespectsList L}},
      (listRecoloringGraph (cycleGraph (m + 3)) L).Walk x y →
      windingNumber x.1 = windingNumber y.1 := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons x' y' z' hadj _ ih =>
      have hadj' : ((cycleGraph (m + 3)).recoloringGraph (Fin 3)).Adj x'.1 y'.1 := hadj
      have hsum := sum_cycleEdgeSign_of_adj hadj'
      have hxy : windingNumber x'.1 = windingNumber y'.1 := by
        simp only [windingNumber_def, hsum]
      exact hxy.trans ih
  exact hw w

private def windingColFun (n k : ℕ) (i : Fin n) : Fin 3 :=
  if i.val < 3 * k then ⟨i.val % 3, by omega⟩
  else ⟨(i.val - 3 * k) % 2, by omega⟩

private lemma windingColFun_adj_next {n k : ℕ} (hn : 3 ≤ n) (hk : 3 * k ≤ n)
    (hpar : Even (n - 3 * k)) (i : Fin n) :
    windingColFun n k i ≠ windingColFun n k (nextFin i) := by
  have hi : i.val < n := i.isLt
  by_cases h1 : i.val + 1 < 3 * k
  · have h2 : i.val < 3 * k := by omega
    have h3 : (nextFin i).val = i.val + 1 := by
      simp [nextFin, Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
    intro heq
    have hval := congrArg Fin.val heq
    simp only [windingColFun, h2, h3, h1, ↓reduceIte] at hval
    omega
  · by_cases h2 : i.val < 3 * k
    · have hik : i.val + 1 = 3 * k := by omega
      have hval2 : (i.val % 3) = 2 := by omega
      by_cases hkn : 3 * k < n
      · have h3 : (nextFin i).val = 3 * k := by
          simp [nextFin, hik, Nat.mod_eq_of_lt hkn]
        intro heq
        have hval := congrArg Fin.val heq
        simp only [windingColFun, h2, h3, lt_irrefl, ↓reduceIte, Nat.sub_self,
          Nat.zero_mod] at hval
        rw [hval2] at hval
        omega
      · have hkn_eq : 3 * k = n := by omega
        have h3 : (nextFin i).val = 0 := by
          simp [nextFin, hik, hkn_eq]
        have hkpos : 0 < 3 * k := by omega
        intro heq
        have hval := congrArg Fin.val heq
        simp only [windingColFun, h2, h3, hkpos, ↓reduceIte, Nat.zero_mod] at hval
        rw [hval2] at hval
        omega
    · by_cases hlast : i.val + 1 < n
      · have h3 : (nextFin i).val = i.val + 1 := by simp [nextFin, Nat.mod_eq_of_lt hlast]
        have hge2 : ¬ i.val + 1 < 3 * k := by omega
        intro heq
        have hval := congrArg Fin.val heq
        simp only [windingColFun, h2, h3, hge2, ↓reduceIte] at hval
        omega
      · have hilast : i.val + 1 = n := by omega
        have h3 : (nextFin i).val = 0 := by simp [nextFin, hilast]
        obtain ⟨m, hm⟩ := hpar
        have hodd : (i.val - 3 * k) % 2 = 1 := by omega
        have hc1 : windingColFun n k i = 1 := by
          ext; simp [windingColFun, h2, hodd]
        have hc2 : windingColFun n k (nextFin i) = 0 := by
          ext
          by_cases hk0 : 0 < 3 * k
          · simp [windingColFun, h3, hk0]
          · simp [windingColFun, h3, hk0]
        rw [hc1, hc2]
        decide

private def windingColoring {n k : ℕ} (hn : 3 ≤ n) (hk : 3 * k ≤ n) (hpar : Even (n - 3 * k)) :
    (cycleGraph n).Coloring (Fin 3) :=
  Coloring.mk (windingColFun n k) fun {u v} huv ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [cycleGraph_adj'] at huv
    have key : ∀ x y : Fin (m + 3), (y - x).val = 1 → y = nextFin x := fun x y hy ↦ by
      rw [nextFin_eq_add_one]
      have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one (m + 2)
      have hsub : y - x = 1 := Fin.ext (hy.trans h1.symm)
      exact eq_add_of_sub_eq' hsub
    rcases huv with h | h
    · exact (windingColFun_adj_next hn hk hpar v).symm.imp fun heq ↦ by
        rw [key v u h] at heq; exact heq
    · exact (windingColFun_adj_next hn hk hpar u).imp fun heq ↦ by
        rw [key u v h] at heq; exact heq

private lemma cycleEdgeSign_windingColoring_lt {n k : ℕ} (hn : 3 ≤ n) (hk : 3 * k ≤ n)
    (hpar : Even (n - 3 * k)) {i : Fin n} (hi : i.val < 3 * k) :
    cycleEdgeSign (windingColoring hn hk hpar) i = 1 := by
  change (if windingColFun n k (nextFin i) = windingColFun n k i + 1 then (1 : ℤ)
    else if windingColFun n k i = windingColFun n k (nextFin i) + 1 then -1 else 0) = 1
  by_cases h1 : i.val + 1 < 3 * k
  · have hnext : (nextFin i).val = i.val + 1 := by
      simp [nextFin, Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
    have hEq : windingColFun n k (nextFin i) = windingColFun n k i + 1 := by
      ext
      simp only [windingColFun, hi, hnext, h1, ↓reduceIte, Fin.val_add, Fin.val_one]
      omega
    simp [hEq]
  · have hik : i.val + 1 = 3 * k := by omega
    have hval2 : i.val % 3 = 2 := by omega
    by_cases hkn : 3 * k < n
    · have hnext : (nextFin i).val = 3 * k := by simp [nextFin, hik, Nat.mod_eq_of_lt hkn]
      have hc1 : windingColFun n k i = 2 := by
        ext; simp [windingColFun, hi, hval2]
      have hc2 : windingColFun n k (nextFin i) = 0 := by
        ext; simp [windingColFun, hnext]
      simp [hc1, hc2]
    · have hkn_eq : 3 * k = n := by omega
      have hnext : (nextFin i).val = 0 := by simp [nextFin, hik, hkn_eq]
      have hkpos : 0 < 3 * k := by omega
      have hc1 : windingColFun n k i = 2 := by
        ext; simp [windingColFun, hi, hval2]
      have hc2 : windingColFun n k (nextFin i) = 0 := by
        ext; simp [windingColFun, hnext, hkpos]
      simp [hc1, hc2]

private lemma cycleEdgeSign_windingColoring_ge {n k : ℕ} (hn : 3 ≤ n) (hk : 3 * k ≤ n)
    (hpar : Even (n - 3 * k)) {i : Fin n} (hi : 3 * k ≤ i.val) :
    cycleEdgeSign (windingColoring hn hk hpar) i =
      if (i.val - 3 * k) % 2 = 0 then 1 else -1 := by
  change (if windingColFun n k (nextFin i) = windingColFun n k i + 1 then (1 : ℤ)
    else if windingColFun n k i = windingColFun n k (nextFin i) + 1 then -1 else 0) = _
  have hnot : ¬ i.val < 3 * k := by omega
  obtain ⟨m, hm⟩ := hpar
  by_cases hev : (i.val - 3 * k) % 2 = 0
  · have hlt : i.val + 1 < n := by omega
    have hnext : (nextFin i).val = i.val + 1 := by simp [nextFin, Nat.mod_eq_of_lt hlt]
    have hnot2 : ¬ i.val + 1 < 3 * k := by omega
    have hodd : (i.val + 1 - 3 * k) % 2 = 1 := by omega
    have h0 : windingColFun n k i = 0 := by
      ext; simp [windingColFun, hnot, hev]
    have h1 : windingColFun n k (nextFin i) = 1 := by
      ext; simp [windingColFun, hnext, hnot2, hodd]
    simp [hev, h0, h1]
  · have hodd : (i.val - 3 * k) % 2 = 1 := by omega
    have h1 : windingColFun n k i = 1 := by
      ext; simp [windingColFun, hnot, hodd]
    have h0 : windingColFun n k (nextFin i) = 0 := by
      by_cases hlt : i.val + 1 < n
      · have hnext : (nextFin i).val = i.val + 1 := by simp [nextFin, Nat.mod_eq_of_lt hlt]
        have hnot2 : ¬ i.val + 1 < 3 * k := by omega
        have hev2 : (i.val + 1 - 3 * k) % 2 = 0 := by omega
        ext; simp [windingColFun, hnext, hnot2, hev2]
      · have hilast : i.val + 1 = n := by omega
        have hnext : (nextFin i).val = 0 := by simp [nextFin, hilast]
        ext
        by_cases hk0 : 0 < 3 * k
        · simp [windingColFun, hnext, hk0]
        · simp [windingColFun, hnext, hk0]
    simp [hev, h0, h1]

private lemma sum_alt_two_mul (m : ℕ) :
    ∑ j : Fin (m + m), (if j.val % 2 = 0 then (1 : ℤ) else -1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : (m + 1) + (m + 1) = (m + m) + 1 + 1 := by omega
    let e : Fin ((m + 1) + (m + 1)) ≃ Fin ((m + m) + 1 + 1) := finCongr heq
    rw [Fintype.sum_equiv e _ (fun j ↦ if j.val % 2 = 0 then (1 : ℤ) else -1)
      fun j ↦ by simp [e]]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (m + m) % 2 = 0 := by omega
    have h2 : (m + m + 1) % 2 = 1 := by omega
    simp [h1, h2, ih]

private lemma windingNumber_windingColoring {n k : ℕ} (hn : 3 ≤ n) (hk : 3 * k ≤ n)
    (hpar : Even (n - 3 * k)) :
    windingNumber (windingColoring hn hk hpar) = (k : ℤ) := by
  rw [windingNumber_def]
  have hsum : ∑ i : Fin n, cycleEdgeSign (windingColoring hn hk hpar) i = 3 * (k : ℤ) := by
    let p : Fin n → Prop := fun i ↦ i.val < 3 * k
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
    have hs1 : ∑ i ∈ Finset.univ.filter p, cycleEdgeSign (windingColoring hn hk hpar) i =
        3 * (k : ℤ) := by
      have hcon : ∑ i ∈ Finset.univ.filter p, cycleEdgeSign (windingColoring hn hk hpar) i =
          ∑ _i ∈ Finset.univ.filter p, (1 : ℤ) :=
        Finset.sum_congr rfl fun i hi ↦
          cycleEdgeSign_windingColoring_lt hn hk hpar (Finset.mem_filter.mp hi).2
      rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter p).card = 3 * k := by
        let e : Fin (3 * k) ≃ Finset.univ.filter p :=
          { toFun := fun j ↦
              ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
            invFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe (Finset.univ.filter p), Fintype.card_congr e.symm,
          Fintype.card_fin]
      rw [hcard]
      push_cast
      rfl
    have hs2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i),
        cycleEdgeSign (windingColoring hn hk hpar) i = 0 := by
      have hpar' := hpar
      obtain ⟨m, hm⟩ := hpar'
      let e : Fin (m + m) ≃ Finset.univ.filter (fun i ↦ ¬ p i) :=
        { toFun := fun j ↦ ⟨⟨3 * k + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p]⟩⟩
          invFun := fun i ↦ ⟨i.1.val - 3 * k, by
            have := (Finset.mem_filter.mp i.2).2; simp only [p] at this; omega⟩
          left_inv := fun j ↦ by ext; simp
          right_inv := fun i ↦ Subtype.ext (Fin.ext (by
            have := (Finset.mem_filter.mp i.2).2; simp only [p] at this; dsimp; omega)) }
      rw [← Finset.sum_coe_sort]
      have hcon : ∀ i : Finset.univ.filter (fun i ↦ ¬ p i),
          cycleEdgeSign (windingColoring hn hk hpar) i.1 =
            if (i.1.val - 3 * k) % 2 = 0 then 1 else -1 := fun i ↦
        cycleEdgeSign_windingColoring_ge hn hk hpar
          (by have := (Finset.mem_filter.mp i.2).2; simp only [p] at this; omega)
      simp_rw [hcon]
      rw [Fintype.sum_equiv e.symm
        (fun i : Finset.univ.filter (fun i ↦ ¬ p i) ↦
          if (i.1.val - 3 * k) % 2 = 0 then (1 : ℤ) else -1)
        (fun j : Fin (m + m) ↦ if j.val % 2 = 0 then (1 : ℤ) else -1)
        fun _ ↦ rfl]
      exact sum_alt_two_mul m
    rw [hs1, hs2, add_zero]
  rw [hsum]
  omega

private lemma swap12_sign_eq (x y : Fin 3) :
    (if Equiv.swap (1 : Fin 3) 2 y = Equiv.swap (1 : Fin 3) 2 x + 1 then (1 : ℤ)
      else if Equiv.swap (1 : Fin 3) 2 x = Equiv.swap (1 : Fin 3) 2 y + 1 then -1 else 0) =
    -(if y = x + 1 then (1 : ℤ) else if x = y + 1 then -1 else 0) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma cycleEdgeSign_swap12 {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) (i : Fin n) :
    cycleEdgeSign ((cycleGraph n).recolorOfEquiv (Equiv.swap (1 : Fin 3) 2) a) i =
      - cycleEdgeSign a i :=
  swap12_sign_eq (a i) (a (nextFin i))

private lemma windingNumber_swap12 {n : ℕ} (a : (cycleGraph n).Coloring (Fin 3)) :
    windingNumber ((cycleGraph n).recolorOfEquiv (Equiv.swap (1 : Fin 3) 2) a) =
      - windingNumber a := by
  rw [windingNumber_def, windingNumber_def]
  simp_rw [cycleEdgeSign_swap12, Finset.sum_neg_distrib]
  exact Int.neg_ediv_of_dvd (three_dvd_sum_cycleEdgeSign a)

private lemma exists_third_fin3 (x y : Fin 3) : ∃ c : Fin 3, c ≠ x ∧ c ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma isVertexUnfrozen_cycleGraph_of_nbr_eq {n : ℕ} (hn : 3 ≤ n)
    (a : (cycleGraph n).Coloring (Fin 3)) (v : Fin n) (heq : a (prevFin v) = a (nextFin v)) :
    IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨c, hc1, hc2⟩ := exists_third_fin3 (a v) (a (nextFin v))
  refine ⟨v, c, Finset.mem_univ c, hc1, fun u huv hequ ↦ ?_⟩
  have hu_mem : u ∈ (cycleGraph (m + 3)).neighborFinset v :=
    (mem_neighborFinset _ v u).mpr huv
  rw [cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl
  · rw [← prevFin_eq_sub_one, heq] at hequ; exact hc2 hequ.symm
  · rw [← nextFin_eq_add_one] at hequ; exact hc2 hequ.symm

/-- For `n ≥ 8`, there exist two unfrozen `3`-colourings of `cycleGraph n` with winding numbers
differing by `2` that are not `ListRecoloringEquiv`. -/
theorem exists_two_unfrozen_not_equiv_cycleGraph {n : ℕ} (hn : 8 ≤ n) :
    ∃ a b : (cycleGraph n).Coloring (Fin 3),
      IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) a ∧
      IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) b ∧
      windingNumber a = windingNumber b - 2 ∧
      ¬ ListRecoloringEquiv (cycleGraph n) (fun _ ↦ Finset.univ) a b := by
  by_cases hev : Even n
  · let a := windingColoring (by omega : 3 ≤ n) (by omega : 3 * 0 ≤ n) (by simpa using hev)
    let b := windingColoring (by omega : 3 ≤ n) (by omega : 3 * 2 ≤ n)
      (by obtain ⟨m, hm⟩ := hev; exact ⟨m - 3, by omega⟩)
    have hua : IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) a := by
      refine isVertexUnfrozen_cycleGraph_of_nbr_eq (by omega) a ⟨1, by omega⟩ ?_
      have hp : (prevFin ⟨1, by omega⟩ : Fin n).val = 0 := by
        simp [prevFin, show 1 + (n - 1) = n by omega]
      have hnx : (nextFin ⟨1, by omega⟩ : Fin n).val = 2 := by
        simp [nextFin, Nat.mod_eq_of_lt (by omega : 2 < n)]
      change windingColFun n 0 (prevFin ⟨1, by omega⟩) =
        windingColFun n 0 (nextFin ⟨1, by omega⟩)
      ext; simp [windingColFun, hp, hnx]
    have hub : IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) b := by
      refine isVertexUnfrozen_cycleGraph_of_nbr_eq (by omega) b ⟨7, by omega⟩ ?_
      have hp : (prevFin ⟨7, by omega⟩ : Fin n).val = 6 := by
        have : (7 + (n - 1)) % n = 6 := by
          rw [show 7 + (n - 1) = 6 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp [prevFin, this]
      have hnx : (nextFin ⟨7, by omega⟩ : Fin n).val = if n = 8 then 0 else 8 := by
        by_cases h8 : n = 8
        · subst h8; simp [nextFin]
        · simp [nextFin, h8, Nat.mod_eq_of_lt (by omega : 8 < n)]
      change windingColFun n 2 (prevFin ⟨7, by omega⟩) =
        windingColFun n 2 (nextFin ⟨7, by omega⟩)
      ext
      by_cases h8 : n = 8
      · simp [windingColFun, hp, hnx, h8]
      · simp [windingColFun, hp, hnx, h8]
    have hwa : windingNumber a = 0 := windingNumber_windingColoring _ _ _
    have hwb : windingNumber b = 2 := windingNumber_windingColoring _ _ _
    refine ⟨a, b, hua, hub, by omega, fun h ↦ ?_⟩
    have := windingNumber_invariant (by omega) h
    omega
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    have hpar : Even (n - 3 * 1) := by
      obtain ⟨m, hm⟩ := hodd
      exact ⟨m - 1, by omega⟩
    let b := windingColoring (by omega : 3 ≤ n) (by omega : 3 * 1 ≤ n) hpar
    let a := (cycleGraph n).recolorOfEquiv (Equiv.swap (1 : Fin 3) 2) b
    have hub : IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) b := by
      refine isVertexUnfrozen_cycleGraph_of_nbr_eq (by omega) b ⟨4, by omega⟩ ?_
      have hp : (prevFin ⟨4, by omega⟩ : Fin n).val = 3 := by
        have : (4 + (n - 1)) % n = 3 := by
          rw [show 4 + (n - 1) = 3 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp [prevFin, this]
      have hnx : (nextFin ⟨4, by omega⟩ : Fin n).val = 5 := by
        simp [nextFin, Nat.mod_eq_of_lt (by omega : 5 < n)]
      change windingColFun n 1 (prevFin ⟨4, by omega⟩) =
        windingColFun n 1 (nextFin ⟨4, by omega⟩)
      ext; simp [windingColFun, hp, hnx]
    have hua : IsColoringUnfrozen (cycleGraph n) (fun _ ↦ Finset.univ) a := by
      refine isVertexUnfrozen_cycleGraph_of_nbr_eq (by omega) a ⟨4, by omega⟩ ?_
      have hp : (prevFin ⟨4, by omega⟩ : Fin n).val = 3 := by
        have : (4 + (n - 1)) % n = 3 := by
          rw [show 4 + (n - 1) = 3 + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp [prevFin, this]
      have hnx : (nextFin ⟨4, by omega⟩ : Fin n).val = 5 := by
        simp [nextFin, Nat.mod_eq_of_lt (by omega : 5 < n)]
      change Equiv.swap (1 : Fin 3) 2 (windingColFun n 1 (prevFin ⟨4, by omega⟩)) =
        Equiv.swap (1 : Fin 3) 2 (windingColFun n 1 (nextFin ⟨4, by omega⟩))
      have h1 : windingColFun n 1 (prevFin ⟨4, by omega⟩) = 0 := by
        ext; simp [windingColFun, hp]
      have h2 : windingColFun n 1 (nextFin ⟨4, by omega⟩) = 0 := by
        ext; simp [windingColFun, hnx]
      rw [h1, h2]
    have hwb : windingNumber b = 1 := windingNumber_windingColoring _ _ _
    have hwa : windingNumber a = -1 := by rw [windingNumber_swap12, hwb]
    refine ⟨a, b, hua, hub, by omega, fun h ↦ ?_⟩
    have := windingNumber_invariant (by omega) h
    omega

/-- For `n ≥ 3`, there are at least `(n + 4) / 6` pairwise inequivalent `3`-colourings of
`cycleGraph n`. -/
theorem cycleGraph_recoloring_classes_ge {n : ℕ} (hn : 3 ≤ n) :
    ∃ f : Fin ((n + 4) / 6) → (cycleGraph n).Coloring (Fin 3),
      ∀ j k : Fin ((n + 4) / 6), j ≠ k →
        ¬ ListRecoloringEquiv (cycleGraph n) (fun _ ↦ Finset.univ) (f j) (f k) := by
  have hk_le : ∀ j : Fin ((n + 4) / 6), 3 * (n % 2 + 2 * j.val) ≤ n := fun j ↦ by
    have hj := j.isLt
    omega
  have hpar : ∀ j : Fin ((n + 4) / 6), Even (n - 3 * (n % 2 + 2 * j.val)) := fun j ↦ by
    have hle := hk_le j
    exact ⟨(n - 3 * (n % 2 + 2 * j.val)) / 2, by omega⟩
  refine ⟨fun j ↦ windingColoring hn (hk_le j) (hpar j), fun j k hne heq ↦ ?_⟩
  have hw := windingNumber_invariant hn heq
  rw [windingNumber_windingColoring, windingNumber_windingColoring] at hw
  apply hne
  ext
  omega

end WindingNumber

end Papers.arxiv_2505_08020
