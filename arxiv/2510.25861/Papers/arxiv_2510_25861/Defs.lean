module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Tze-Yang Poon, "Online
   3-Taxi on General Metrics", arXiv:2510.25861, https://arxiv.org/abs/2510.25861. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Basic
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Online $k$-Taxi Problem Definitions and Reductions

This module formalizes the $k$-taxi problem (hard version) on general metric spaces from
Section 2 (Preliminaries) of Christian Coester and Tze-Yang Poon, *Online 3-Taxi on General
Metrics* (`arXiv:2510.25861`).

## Main definitions

- `Config S k`: a configuration of `k` taxis in `S`, modeled as `Sym S k`.
- `matchDist`: minimum-weight perfect matching distance between two configurations.
- `Serves`, `scheduleCost`, `optCost`: valid serving schedules, total empty-run overhead cost,
  and optimal offline cost.
- `OnlineAlgorithm`, `IsCompetitive`: deterministic online algorithms and `ρ`-competitiveness.
- `TaxiIdx`, `lazyOfflineNext`, `lazyOfflineCost`: lazy single-taxi-per-step offline schedules
  for 3 taxis.
- `VirtualRunner`, `deferredOnlineAlg`: deferring virtual-point movements in an isometrically
  embedded ambient space back to the original metric space.

## Main results

- `exists_lazy_offline_le`: any valid 3-taxi offline schedule can be transformed into a lazy
  single-taxi-per-step offline schedule of no greater cost.
- `deferredOnlineAlg_cost_le`: deferring virtual movements never increases the algorithm's cost.
-/

public section

namespace Papers.arxiv_2510_25861

universe u v

/-! ### Configurations and Minimum-Weight Perfect Matching Distance -/

/-- A configuration of `k` taxis in a metric space `S`, represented as a multiset of size `k`. -/
abbrev Config (S : Type u) (k : ℕ) : Type u := Sym S k

/-- Convert a `k`-tuple of points into a configuration of `k` taxis. -/
def ofTuple {S : Type u} {k : ℕ} (x : Fin k → S) : Config S k :=
  Sym.mk (Multiset.ofList (List.ofFn x)) (by simp)

/-- Construct a 3-taxi configuration from three points. -/
def ofTriple {S : Type u} (x₁ x₂ x₃ : S) : Config S 3 :=
  x₁ ::ₛ x₂ ::ₛ x₃ ::ₛ Sym.nil

/-- Convert a triple `(x₁, x₂, x₃)` to a `Fin 3 → S` tuple. -/
def tripleToTuple {S : Type u} (x₁ x₂ x₃ : S) : Fin 3 → S
  | ⟨0, _⟩ => x₁
  | ⟨1, _⟩ => x₂
  | ⟨2, _⟩ => x₃

@[simp]
theorem tripleToTuple_zero {S : Type u} (x₁ x₂ x₃ : S) : tripleToTuple x₁ x₂ x₃ 0 = x₁ := by rfl

@[simp]
theorem tripleToTuple_one {S : Type u} (x₁ x₂ x₃ : S) : tripleToTuple x₁ x₂ x₃ 1 = x₂ := by rfl

@[simp]
theorem tripleToTuple_two {S : Type u} (x₁ x₂ x₃ : S) : tripleToTuple x₁ x₂ x₃ 2 = x₃ := by rfl

theorem ofTriple_eq_ofTuple {S : Type u} (x₁ x₂ x₃ : S) :
    ofTriple x₁ x₂ x₃ = ofTuple (tripleToTuple x₁ x₂ x₃) := by
  apply Sym.ext
  change (x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ 0 : Multiset S) = Multiset.ofList [x₁, x₂, x₃]
  rfl

theorem mem_ofTuple_iff {S : Type u} {k : ℕ} {x : Fin k → S} {a : S} :
    a ∈ ofTuple x ↔ ∃ i : Fin k, x i = a := by
  change a ∈ Multiset.ofList (List.ofFn x) ↔ _
  simp [List.mem_ofFn]

theorem mem_ofTriple_iff {S : Type u} {x₁ x₂ x₃ a : S} :
    a ∈ ofTriple x₁ x₂ x₃ ↔ a = x₁ ∨ a = x₂ ∨ a = x₃ := by
  simp [ofTriple, Sym.mem_cons, Sym.notMem_nil]

theorem ofTriple_map {S : Type u} {E : Type v} (f : S → E) (x₁ x₂ x₃ : S) :
    (ofTriple x₁ x₂ x₃).map f = ofTriple (f x₁) (f x₂) (f x₃) := by
  apply Sym.ext
  simp [ofTriple, Sym.coe_map, Sym.coe_cons, Sym.coe_nil]

theorem exists_ofTriple {S : Type u} (C : Config S 3) :
    ∃ x₁ x₂ x₃ : S, ofTriple x₁ x₂ x₃ = C := by
  rcases C with ⟨m, hm⟩
  induction m using Quotient.inductionOn with
  | h l =>
    match l, hm with
    | [a, b, c], _ =>
      refine ⟨a, b, c, ?_⟩
      apply Sym.ext
      rfl

/-- Relocate one taxi from pick-up location `r` to drop-off location `s`. -/
noncomputable def relocate {S : Type u} {k : ℕ} (C : Config S k) (r s : S)
    (hr : r ∈ C) : Config S k := by
  classical
  exact ⟨s ::ₘ (C : Multiset S).erase r, by
    rw [Multiset.card_cons, Multiset.card_erase_add_one (Sym.mem_coe.2 hr), Sym.card_coe]⟩

theorem relocate_cons_head {S : Type u} {k : ℕ} (C : Config S k) (r s : S)
    (hr : r ∈ r ::ₛ C := Sym.mem_cons_self r C) :
    relocate (r ::ₛ C) r s hr = s ::ₛ C := by
  classical
  apply Sym.ext
  simp [relocate, Sym.coe_cons]

theorem relocate_ofTriple_fst {S : Type u} (r x₂ x₃ s : S)
    (hr : r ∈ ofTriple r x₂ x₃ := by simp [ofTriple]) :
    relocate (ofTriple r x₂ x₃) r s hr = ofTriple s x₂ x₃ := by
  exact relocate_cons_head (x₂ ::ₛ x₃ ::ₛ Sym.nil) r s hr

theorem relocate_map {S : Type u} {E : Type v} {k : ℕ} (f : S → E)
    (C : Config S k) (r s : S) (hr : r ∈ C) :
    (relocate C r s hr).map f = relocate (C.map f) (f r) (f s) (Sym.mem_map.2 ⟨r, hr, rfl⟩) := by
  classical
  apply Sym.ext
  change Multiset.map f (s ::ₘ (C : Multiset S).erase r) =
    f s ::ₘ (Multiset.map f (C : Multiset S)).erase (f r)
  rw [Multiset.map_cons, Multiset.map_erase_of_mem f (C : Multiset S) (Sym.mem_coe.2 hr)]

/-- Minimum-weight perfect matching distance between two `k`-tuples. -/
noncomputable def tupleMatchDist {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x y : Fin k → S) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) ↦ ∑ i : Fin k, dist (x i) (y (σ i)))

theorem tupleMatchDist_le {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x y : Fin k → S) (σ : Equiv.Perm (Fin k)) :
    tupleMatchDist x y ≤ ∑ i : Fin k, dist (x i) (y (σ i)) :=
  Finset.inf'_le _ (Finset.mem_univ σ)

theorem exists_perm_tupleMatchDist_eq {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x y : Fin k → S) :
    ∃ σ : Equiv.Perm (Fin k), tupleMatchDist x y = ∑ i : Fin k, dist (x i) (y (σ i)) := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin k) ↦ ∑ i : Fin k, dist (x i) (y (σ i)))
  exact ⟨σ, hσ⟩

theorem tupleMatchDist_comp_left {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x y : Fin k → S) (π : Equiv.Perm (Fin k)) :
    tupleMatchDist (x ∘ π) y = tupleMatchDist x y := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq x y
    rw [hσ]
    calc
      tupleMatchDist (x ∘ π) y
          ≤ ∑ i : Fin k, dist (x (π i)) (y (σ (π i))) := tupleMatchDist_le (x ∘ π) y (σ * π)
      _ = ∑ j : Fin k, dist (x j) (y (σ j)) :=
        Fintype.sum_equiv π _ _ (fun _ ↦ rfl)
  · obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq (x ∘ π) y
    rw [hσ]
    calc
      tupleMatchDist x y
          ≤ ∑ j : Fin k, dist (x j) (y (σ (π.symm j))) := tupleMatchDist_le x y (σ * π.symm)
      _ = ∑ i : Fin k, dist (x (π i)) (y (σ i)) :=
        Fintype.sum_equiv π.symm _ _ (fun j ↦ by simp)

theorem tupleMatchDist_comp_right {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x y : Fin k → S) (π : Equiv.Perm (Fin k)) :
    tupleMatchDist x (y ∘ π) = tupleMatchDist x y := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq x y
    rw [hσ]
    calc
      tupleMatchDist x (y ∘ π)
          ≤ ∑ i : Fin k, dist (x i) (y (π (π.symm (σ i)))) :=
            tupleMatchDist_le x (y ∘ π) (π.symm * σ)
      _ = ∑ i : Fin k, dist (x i) (y (σ i)) := by simp
  · obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq x (y ∘ π)
    rw [hσ]
    exact tupleMatchDist_le x y (π * σ)

private theorem exists_equiv_of_list_perm {S : Type u} {l₁ l₂ : List S} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (a :: l₁).length ≃ Fin (a :: l₂).length :=
      { toFun := fun i ↦
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else ⟨(e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1 + 1, by
            have := (e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).2; simp [this]⟩
        invFun := fun j ↦
          if h0 : j.1 = 0 then ⟨0, by simp⟩
          else ⟨(e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).1 + 1, by
            have := (e.symm ⟨j.1 - 1, by have := j.2; simp at this; omega⟩).2; simp [this]⟩
        left_inv := fun i ↦ by
          ext; by_cases h0 : i.1 = 0
          · simp [h0]
          · simp [h0]; omega
        right_inv := fun j ↦ by
          ext; by_cases h0 : j.1 = 0
          · simp [h0]
          · simp [h0]; omega }
    refine ⟨e', fun i ↦ ?_⟩
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by simp⟩ := Fin.ext h0
      subst hi
      simp [e']
    · have hlt : i.1 - 1 < l₁.length := by have := i.2; simp at this; omega
      let j : Fin l₁.length := ⟨i.1 - 1, hlt⟩
      have hlhs : (a :: l₁)[i] = l₁[j] := by
        cases i with
        | mk n hn =>
          cases n with
          | zero => contradiction
          | succ m => rfl
      have hrhs : (a :: l₂)[e' i] = l₂[e j] := by
        have hi0 : i ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
        simp [e', j, hi0]
      rw [hlhs, hrhs, he j]
  | @swap a b l =>
    let e' : Fin (b :: a :: l).length ≃ Fin (a :: b :: l).length :=
      { toFun := fun i ↦
          if i.1 = 0 then ⟨1, by simp⟩
          else if i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, by simpa using i.2⟩
        invFun := fun i ↦
          if i.1 = 0 then ⟨1, by simp⟩
          else if i.1 = 1 then ⟨0, by simp⟩
          else ⟨i.1, by simpa using i.2⟩
        left_inv := fun i ↦ by
          ext; by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1]
        right_inv := fun i ↦ by
          ext; by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1] }
    refine ⟨e', fun i ↦ ?_⟩
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => simp [e']
    | 1, _ => simp [e']
    | m + 2, _ => simp [e']
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private theorem exists_perm_of_list_perm {S : Type u} {k : ℕ}
    {v w : List.Vector S k} (h : v.1.Perm w.1) :
    ∃ π : Equiv.Perm (Fin k), ∀ i : Fin k, v.get i = w.get (π i) := by
  obtain ⟨e, he⟩ := exists_equiv_of_list_perm h
  let f₁ : Fin k ≃ Fin v.1.length := finCongr v.2.symm
  let f₂ : Fin w.1.length ≃ Fin k := finCongr w.2
  refine ⟨f₁.trans (e.trans f₂), fun i ↦ ?_⟩
  have hget := he (f₁ i)
  simpa [List.Vector.get, f₁, f₂] using hget

private noncomputable def sym'MatchDist {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C C' : Sym.Sym' S k) : ℝ :=
  Quotient.lift₂ (fun v w : List.Vector S k ↦ tupleMatchDist v.get w.get)
    (fun v₁ w₁ v₂ w₂ hv hw ↦ by
      obtain ⟨π₁, hπ₁⟩ := exists_perm_of_list_perm hv
      obtain ⟨π₂, hπ₂⟩ := exists_perm_of_list_perm hw
      have h1 : v₁.get = v₂.get ∘ π₁ := funext hπ₁
      have h2 : w₁.get = w₂.get ∘ π₂ := funext hπ₂
      rw [h1, h2, tupleMatchDist_comp_left, tupleMatchDist_comp_right])
    C C'

/-- Minimum-weight perfect matching distance `d(C, C')` between two `k`-taxi configurations. -/
noncomputable def matchDist {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C C' : Config S k) : ℝ :=
  sym'MatchDist (Sym.symEquivSym' C) (Sym.symEquivSym' C')

private theorem ofTuple_eq_ofVector {S : Type u} {k : ℕ} (x : Fin k → S) :
    ofTuple x = Sym.ofVector (List.Vector.ofFn x) := by
  apply Sym.ext
  change Multiset.ofList (List.ofFn x) = Multiset.ofList (List.Vector.ofFn x).toList
  rw [List.Vector.toList_ofFn]

theorem matchDist_ofTuple {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x y : Fin k → S) :
    matchDist (ofTuple x) (ofTuple y) = tupleMatchDist x y := by
  have hx : Sym.symEquivSym' (ofTuple x) = ⟦List.Vector.ofFn x⟧ := by
    rw [ofTuple_eq_ofVector]
    rfl
  have hy : Sym.symEquivSym' (ofTuple y) = ⟦List.Vector.ofFn y⟧ := by
    rw [ofTuple_eq_ofVector]
    rfl
  simp only [matchDist, hx, hy, sym'MatchDist, Quotient.lift₂_mk]
  congr 1 <;> (ext i; simp [List.Vector.get_ofFn])

theorem matchDist_ofTriple_le {S : Type u} [PseudoMetricSpace S]
    (x₁ x₂ x₃ y₁ y₂ y₃ : S) :
    matchDist (ofTriple x₁ x₂ x₃) (ofTriple y₁ y₂ y₃) ≤
      dist x₁ y₁ + dist x₂ y₂ + dist x₃ y₃ := by
  rw [ofTriple_eq_ofTuple, ofTriple_eq_ofTuple, matchDist_ofTuple]
  calc
    tupleMatchDist (tripleToTuple x₁ x₂ x₃) (tripleToTuple y₁ y₂ y₃)
        ≤ ∑ i : Fin 3, dist (tripleToTuple x₁ x₂ x₃ i) (tripleToTuple y₁ y₂ y₃ i) :=
          tupleMatchDist_le _ _ (Equiv.refl _)
    _ = dist x₁ y₁ + dist x₂ y₂ + dist x₃ y₃ := by
      simp [Fin.sum_univ_three, tripleToTuple]

theorem exists_ofTuple {S : Type u} {k : ℕ} (C : Config S k) :
    ∃ x : Fin k → S, ofTuple x = C := by
  obtain ⟨v, hv⟩ := Quotient.exists_rep (Sym.symEquivSym' C)
  refine ⟨v.get, ?_⟩
  apply Sym.symEquivSym'.injective
  rw [← hv, ofTuple_eq_ofVector]
  change ⟦List.Vector.ofFn v.get⟧ = ⟦v⟧
  rw [List.Vector.ofFn_get]

private theorem ofTuple_comp_perm {S : Type u} {k : ℕ} (y : Fin k → S) (σ : Equiv.Perm (Fin k)) :
    ofTuple (y ∘ σ) = ofTuple y := by
  apply Sym.ext
  have h1 : (ofTuple (y ∘ σ) : Multiset S) = Finset.univ.val.map (y ∘ σ) := by
    change Multiset.ofList (List.ofFn (y ∘ σ)) = _
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  have h2 : (ofTuple y : Multiset S) = Finset.univ.val.map y := by
    change Multiset.ofList (List.ofFn y) = _
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  rw [h1, h2, ← Multiset.map_map]
  congr 1
  have hmap : Finset.univ.map σ.toEmbedding = Finset.univ := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨σ.symm i, by simp⟩
  exact congrArg Finset.val hmap

theorem exists_tuple_matchDist_eq {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (x : Fin k → S) (C' : Config S k) :
    ∃ y : Fin k → S, ofTuple y = C' ∧ matchDist (ofTuple x) C' = ∑ i : Fin k, dist (x i) (y i) := by
  obtain ⟨y₀, rfl⟩ := exists_ofTuple C'
  rw [matchDist_ofTuple]
  obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq x y₀
  exact ⟨y₀ ∘ σ, ofTuple_comp_perm y₀ σ, hσ⟩

theorem matchDist_nonneg {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C C' : Config S k) : 0 ≤ matchDist C C' := by
  obtain ⟨x, rfl⟩ := exists_ofTuple C
  obtain ⟨y, rfl, h⟩ := exists_tuple_matchDist_eq x C'
  rw [h]
  exact Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)

theorem matchDist_self {S : Type u} [PseudoMetricSpace S] {k : ℕ} (C : Config S k) :
    matchDist C C = 0 := by
  apply le_antisymm
  · obtain ⟨x, rfl⟩ := exists_ofTuple C
    rw [matchDist_ofTuple]
    calc
      tupleMatchDist x x ≤ ∑ i : Fin k, dist (x i) (x i) := tupleMatchDist_le x x (Equiv.refl _)
      _ = 0 := by simp
  · exact matchDist_nonneg C C

theorem matchDist_symm {S : Type u} [PseudoMetricSpace S] {k : ℕ} (C C' : Config S k) :
    matchDist C C' = matchDist C' C := by
  obtain ⟨x, rfl⟩ := exists_ofTuple C
  obtain ⟨y, rfl⟩ := exists_ofTuple C'
  rw [matchDist_ofTuple, matchDist_ofTuple]
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq y x
    rw [hσ]
    calc
      tupleMatchDist x y ≤ ∑ i : Fin k, dist (x i) (y (σ.symm i)) := tupleMatchDist_le x y σ.symm
      _ = ∑ j : Fin k, dist (y j) (x (σ j)) :=
        Fintype.sum_equiv σ.symm _ _ (fun i ↦ by simp [dist_comm])
  · obtain ⟨σ, hσ⟩ := exists_perm_tupleMatchDist_eq x y
    rw [hσ]
    calc
      tupleMatchDist y x ≤ ∑ i : Fin k, dist (y i) (x (σ.symm i)) := tupleMatchDist_le y x σ.symm
      _ = ∑ j : Fin k, dist (x j) (y (σ j)) :=
        Fintype.sum_equiv σ.symm _ _ (fun i ↦ by simp [dist_comm])

theorem matchDist_triangle {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C₁ C₂ C₃ : Config S k) :
    matchDist C₁ C₃ ≤ matchDist C₁ C₂ + matchDist C₂ C₃ := by
  obtain ⟨x, rfl⟩ := exists_ofTuple C₁
  obtain ⟨y, rfl, h12⟩ := exists_tuple_matchDist_eq x C₂
  obtain ⟨z, rfl, h23⟩ := exists_tuple_matchDist_eq y C₃
  rw [h12, h23, matchDist_ofTuple, ← Finset.sum_add_distrib]
  calc
    tupleMatchDist x z ≤ ∑ i : Fin k, dist (x i) (z i) := tupleMatchDist_le x z (Equiv.refl _)
    _ ≤ ∑ i : Fin k, (dist (x i) (y i) + dist (y i) (z i)) :=
      Finset.sum_le_sum (fun i _ ↦ dist_triangle _ _ _)

theorem matchDist_map_isometry {S : Type u} {E : Type v} [PseudoMetricSpace S]
    [PseudoMetricSpace E] {k : ℕ} {f : S → E} (hf : Isometry f) (C C' : Config S k) :
    matchDist (C.map f) (C'.map f) = matchDist C C' := by
  obtain ⟨x, rfl⟩ := exists_ofTuple C
  obtain ⟨y, rfl⟩ := exists_ofTuple C'
  have hx : (ofTuple x).map f = ofTuple (f ∘ x) := by
    apply Sym.ext
    simp [ofTuple, List.map_ofFn]
  have hy : (ofTuple y).map f = ofTuple (f ∘ y) := by
    apply Sym.ext
    simp [ofTuple, List.map_ofFn]
  rw [hx, hy, matchDist_ofTuple, matchDist_ofTuple]
  simp only [tupleMatchDist, Function.comp_apply, hf.dist_eq]

/-! ### The Hard $k$-Taxi Problem: Schedules, Offline Optimum, and Online Algorithms -/

/-- A sequence of configurations `hats` serves a request sequence `reqs` if they have the same
length and each pick-up point `r_t` belongs to the corresponding configuration `C_t`. -/
def Serves {S : Type u} {k : ℕ} : List (S × S) → List (Config S k) → Prop
  | [], [] => True
  | (r, _) :: reqs, Chat :: hats => r ∈ Chat ∧ Serves reqs hats
  | _, _ => False

theorem serves_nil {S : Type u} {k : ℕ} :
    Serves (S := S) (k := k) [] [] := trivial

theorem serves_cons_iff {S : Type u} {k : ℕ} {r s : S} {reqs : List (S × S)}
    {Chat : Config S k} {hats : List (Config S k)} :
    Serves ((r, s) :: reqs) (Chat :: hats) ↔ r ∈ Chat ∧ Serves reqs hats := Iff.rfl

theorem not_serves_cons_nil {S : Type u} {k : ℕ} {req : S × S} {reqs : List (S × S)} :
    ¬ Serves (k := k) (req :: reqs) [] := fun h ↦ h

theorem serves_map {S : Type u} {E : Type v} {k : ℕ} (f : S → E)
    {reqs : List (S × S)} {hats : List (Config S k)} (h : Serves reqs hats) :
    Serves (reqs.map (Prod.map f f)) (hats.map (Sym.map f)) := by
  induction reqs generalizing hats with
  | nil =>
    cases hats with
    | nil => trivial
    | cons _ _ => cases h
  | cons req rest ih =>
    cases hats with
    | nil => cases h
    | cons Chat hats' =>
      rcases h with ⟨hr, hrest⟩
      exact ⟨Sym.mem_map.2 ⟨req.1, hr, rfl⟩, ih hrest⟩

/-- Total overhead cost (empty-run distance) of serving `reqs` via configurations `hats`
starting from initial configuration `C₀`. -/
noncomputable def scheduleCost {S : Type u} [PseudoMetricSpace S] {k : ℕ} :
    Config S k → List (S × S) → List (Config S k) → ℝ
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | C, (r, s) :: reqs, Chat :: hats =>
      matchDist C Chat +
        @dite ℝ (r ∈ Chat) (Classical.propDecidable _)
          (fun hr ↦ scheduleCost (relocate Chat r s hr) reqs hats)
          (fun _ ↦ 0)

theorem scheduleCost_cons_of_mem {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C Chat : Config S k) (r s : S) (reqs : List (S × S))
    (hats : List (Config S k)) (hr : r ∈ Chat) :
    scheduleCost C ((r, s) :: reqs) (Chat :: hats) =
      matchDist C Chat + scheduleCost (relocate Chat r s hr) reqs hats := by
  simp only [scheduleCost, hr, ↓reduceDIte]

theorem scheduleCost_nonneg {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C : Config S k) (reqs : List (S × S)) (hats : List (Config S k)) :
    0 ≤ scheduleCost C reqs hats := by
  induction reqs generalizing C hats with
  | nil => simp [scheduleCost]
  | cons req rest ih =>
    cases hats with
    | nil => simp [scheduleCost]
    | cons Chat hats' =>
      rcases req with ⟨r, s⟩
      simp only [scheduleCost]
      have h1 : 0 ≤ matchDist C Chat := matchDist_nonneg C Chat
      by_cases hr : r ∈ Chat
      · simp only [hr, ↓reduceDIte]
        linarith [ih (relocate Chat r s hr) hats']
      · simp only [hr, ↓reduceDIte]
        linarith

theorem scheduleCost_map_isometry {S : Type u} {E : Type v} [PseudoMetricSpace S]
    [PseudoMetricSpace E] {k : ℕ} {f : S → E} (hf : Isometry f) (C : Config S k)
    {reqs : List (S × S)} {hats : List (Config S k)} (h : Serves reqs hats) :
    scheduleCost (C.map f) (reqs.map (Prod.map f f)) (hats.map (Sym.map f)) =
      scheduleCost C reqs hats := by
  induction reqs generalizing C hats with
  | nil =>
    cases hats with
    | nil => rfl
    | cons _ _ => cases h
  | cons req rest ih =>
    cases hats with
    | nil => cases h
    | cons Chat hats' =>
      rcases req with ⟨r, s⟩
      rcases h with ⟨hr, hrest⟩
      have hrf : f r ∈ Chat.map f := Sym.mem_map.2 ⟨r, hr, rfl⟩
      simp only [List.map_cons, Prod.map_apply]
      rw [scheduleCost_cons_of_mem _ _ _ _ _ _ hrf, scheduleCost_cons_of_mem _ _ _ _ _ _ hr,
        matchDist_map_isometry hf, ← relocate_map f Chat r s hr, ih _ hrest]

theorem exists_serves {S : Type u} {k : ℕ} [NeZero k] (reqs : List (S × S)) :
    ∃ hats : List (Config S k), Serves reqs hats := by
  induction reqs with
  | nil => exact ⟨[], trivial⟩
  | cons req rest ih =>
    obtain ⟨hats, hh⟩ := ih
    refine ⟨Sym.replicate k req.1 :: hats, ⟨?_, hh⟩⟩
    rw [Sym.mem_replicate]
    exact ⟨NeZero.ne k, rfl⟩

/-- Optimal offline cost `OPT` for serving `reqs` from initial configuration `C₀`. -/
noncomputable def optCost {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C₀ : Config S k) (reqs : List (S × S)) : ℝ :=
  sInf { c : ℝ | ∃ hats, Serves reqs hats ∧ scheduleCost C₀ reqs hats = c }

theorem optCost_le {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (C₀ : Config S k) {reqs : List (S × S)} {hats : List (Config S k)}
    (h : Serves reqs hats) :
    optCost C₀ reqs ≤ scheduleCost C₀ reqs hats := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨hats', -, rfl⟩
    exact scheduleCost_nonneg C₀ reqs hats'
  · exact ⟨hats, h, rfl⟩

theorem le_optCost {S : Type u} [PseudoMetricSpace S] {k : ℕ} [NeZero k]
    (C₀ : Config S k) (reqs : List (S × S)) {M : ℝ}
    (hM : ∀ hats, Serves reqs hats → M ≤ scheduleCost C₀ reqs hats) :
    M ≤ optCost C₀ reqs := by
  obtain ⟨hats₀, hh₀⟩ := exists_serves (k := k) reqs
  have hne : ({ c : ℝ | ∃ hats, Serves reqs hats ∧ scheduleCost C₀ reqs hats = c }).Nonempty :=
    ⟨scheduleCost C₀ reqs hats₀, hats₀, hh₀, rfl⟩
  apply le_csInf hne
  rintro c ⟨hats, hh, rfl⟩
  exact hM hats hh

theorem optCost_nonneg {S : Type u} [PseudoMetricSpace S] {k : ℕ} [NeZero k]
    (C₀ : Config S k) (reqs : List (S × S)) :
    0 ≤ optCost C₀ reqs :=
  le_optCost C₀ reqs (fun hats _ ↦ scheduleCost_nonneg C₀ reqs hats)

/-- A deterministic online algorithm for the `k`-taxi problem chooses each configuration
causally from the initial configuration, the prefix of past requests, and the current
request `(r_t, s_t)`, without knowledge of future requests. -/
structure OnlineAlgorithm (S : Type u) (k : ℕ) where
  /-- Causal decision rule outputting `C_t` given `C₀`, prior requests, and current request. -/
  choose : Config S k → List (S × S) → S × S → Config S k
  /-- The chosen configuration contains the current pick-up location `r_t`. -/
  mem_choose : ∀ C₀ history req, req.1 ∈ choose C₀ history req

/-- Configurations output by an online algorithm starting from request history `history`. -/
def OnlineAlgorithm.hatsFrom {S : Type u} {k : ℕ} (alg : OnlineAlgorithm S k)
    (C₀ : Config S k) : List (S × S) → List (S × S) → List (Config S k)
  | _, [] => []
  | history, req :: rest =>
      alg.choose C₀ history req :: alg.hatsFrom C₀ (history ++ [req]) rest

/-- Sequence of configurations output by an online algorithm on `reqs` from `C₀`. -/
def OnlineAlgorithm.hats {S : Type u} {k : ℕ} (alg : OnlineAlgorithm S k)
    (C₀ : Config S k) (reqs : List (S × S)) : List (Config S k) :=
  alg.hatsFrom C₀ [] reqs

theorem OnlineAlgorithm.serves_hatsFrom {S : Type u} {k : ℕ} (alg : OnlineAlgorithm S k)
    (C₀ : Config S k) (history reqs : List (S × S)) :
    Serves reqs (alg.hatsFrom C₀ history reqs) := by
  induction reqs generalizing history with
  | nil => trivial
  | cons req rest ih =>
    exact ⟨alg.mem_choose C₀ history req, ih (history ++ [req])⟩

theorem OnlineAlgorithm.serves {S : Type u} {k : ℕ} (alg : OnlineAlgorithm S k)
    (C₀ : Config S k) (reqs : List (S × S)) :
    Serves reqs (alg.hats C₀ reqs) :=
  alg.serves_hatsFrom C₀ [] reqs

/-- Total overhead cost incurred by `alg` on request sequence `reqs` from `C₀`. -/
noncomputable def OnlineAlgorithm.cost {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (alg : OnlineAlgorithm S k) (C₀ : Config S k) (reqs : List (S × S)) : ℝ :=
  scheduleCost C₀ reqs (alg.hats C₀ reqs)

/-- An online algorithm is `ρ`-competitive if for every initial configuration `C₀` there is a
constant `c` (independent of the request sequence) with `COST ≤ ρ * OPT + c`. -/
def IsCompetitive {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    (alg : OnlineAlgorithm S k) (ρ : ℝ) : Prop :=
  ∀ C₀ : Config S k, ∃ c : ℝ, ∀ reqs : List (S × S),
    alg.cost C₀ reqs ≤ ρ * optCost C₀ reqs + c

theorem isCompetitive_iff {S : Type u} [PseudoMetricSpace S] {k : ℕ}
    {alg : OnlineAlgorithm S k} {ρ : ℝ} :
    IsCompetitive alg ρ ↔
      ∀ C₀ : Config S k, ∃ c : ℝ, ∀ reqs : List (S × S),
        alg.cost C₀ reqs ≤ ρ * optCost C₀ reqs + c := Iff.rfl

/-! ### Lazy Single-Taxi Offline Reduction for 3 Taxis -/

/-- Index of one of the three taxis: active (`active`) or one of the two passive taxis. -/
inductive TaxiIdx : Type
  | active
  | passive2
  | passive3
  deriving DecidableEq

/-- An ordered triple of 3 taxi locations `(active, passive2, passive3)`. -/
@[ext]
structure TaxiTriple (S : Type u) : Type u where
  /-- Active taxi location. -/
  x₁ : S
  /-- First passive taxi location. -/
  x₂ : S
  /-- Second passive taxi location. -/
  x₃ : S

/-- Extract the location of taxi `i` from a `TaxiTriple`. -/
def TaxiTriple.get {S : Type u} (t : TaxiTriple S) : TaxiIdx → S
  | .active => t.x₁
  | .passive2 => t.x₂
  | .passive3 => t.x₃

/-- Underlying unordered 3-taxi configuration of a `TaxiTriple`. -/
def TaxiTriple.toConfig {S : Type u} (t : TaxiTriple S) : Config S 3 :=
  ofTriple t.x₁ t.x₂ t.x₃

/-- Map a function across a `TaxiTriple`. -/
def TaxiTriple.map {S : Type u} {E : Type v} (f : S → E) (t : TaxiTriple S) : TaxiTriple E :=
  ⟨f t.x₁, f t.x₂, f t.x₃⟩

/-- Reindex a `TaxiTriple` so that taxi `i` becomes the active taxi (`x₁`). -/
def TaxiTriple.reindex {S : Type u} (t : TaxiTriple S) : TaxiIdx → TaxiTriple S
  | .active => t
  | .passive2 => ⟨t.x₂, t.x₁, t.x₃⟩
  | .passive3 => ⟨t.x₃, t.x₂, t.x₁⟩

/-- Move only taxi `i` to location `r`. -/
def TaxiTriple.moveOne {S : Type u} (t : TaxiTriple S) (i : TaxiIdx) (r : S) : TaxiTriple S :=
  match i with
  | .active => ⟨r, t.x₂, t.x₃⟩
  | .passive2 => ⟨t.x₁, r, t.x₃⟩
  | .passive3 => ⟨t.x₁, t.x₂, r⟩

/-- Relocate the active taxi `x₁` to `s`. -/
def TaxiTriple.relocActive {S : Type u} (t : TaxiTriple S) (s : S) : TaxiTriple S :=
  ⟨s, t.x₂, t.x₃⟩

@[simp]
theorem TaxiTriple.get_active {S : Type u} (t : TaxiTriple S) : t.get .active = t.x₁ := by rfl

@[simp]
theorem TaxiTriple.get_passive2 {S : Type u} (t : TaxiTriple S) : t.get .passive2 = t.x₂ := by rfl

@[simp]
theorem TaxiTriple.get_passive3 {S : Type u} (t : TaxiTriple S) : t.get .passive3 = t.x₃ := by rfl

@[simp]
theorem TaxiTriple.reindex_active {S : Type u} (t : TaxiTriple S) :
    t.reindex .active = t := by rfl

@[simp]
theorem TaxiTriple.reindex_passive2 {S : Type u} (t : TaxiTriple S) :
    t.reindex .passive2 = ⟨t.x₂, t.x₁, t.x₃⟩ := by rfl

@[simp]
theorem TaxiTriple.reindex_passive3 {S : Type u} (t : TaxiTriple S) :
    t.reindex .passive3 = ⟨t.x₃, t.x₂, t.x₁⟩ := by rfl

@[simp]
theorem TaxiTriple.moveOne_active {S : Type u} (t : TaxiTriple S) (r : S) :
    t.moveOne .active r = ⟨r, t.x₂, t.x₃⟩ := by rfl

@[simp]
theorem TaxiTriple.moveOne_passive2 {S : Type u} (t : TaxiTriple S) (r : S) :
    t.moveOne .passive2 r = ⟨t.x₁, r, t.x₃⟩ := by rfl

@[simp]
theorem TaxiTriple.moveOne_passive3 {S : Type u} (t : TaxiTriple S) (r : S) :
    t.moveOne .passive3 r = ⟨t.x₁, t.x₂, r⟩ := by rfl

@[simp]
theorem TaxiTriple.relocActive_mk {S : Type u} (x₁ x₂ x₃ s : S) :
    (TaxiTriple.mk x₁ x₂ x₃).relocActive s = ⟨s, x₂, x₃⟩ := by rfl

theorem TaxiTriple.relocActive_eq {S : Type u} (t : TaxiTriple S) (s : S) :
    t.relocActive s = ⟨s, t.x₂, t.x₃⟩ := by rfl

theorem TaxiTriple.map_eq {S : Type u} {E : Type v} (f : S → E) (t : TaxiTriple S) :
    t.map f = ⟨f t.x₁, f t.x₂, f t.x₃⟩ := by rfl

theorem TaxiTriple.toConfig_reindex {S : Type u} (t : TaxiTriple S) (i : TaxiIdx) :
    (t.reindex i).toConfig = t.toConfig := by
  cases i <;> simp only [TaxiTriple.reindex, TaxiTriple.toConfig, ofTriple]
  · rw [Sym.cons_swap]
  · rw [Sym.cons_swap t.x₃ t.x₂, Sym.cons_swap t.x₃ t.x₁, Sym.cons_swap t.x₂ t.x₁]

theorem TaxiTriple.get_moveOne_self {S : Type u} (t : TaxiTriple S) (i : TaxiIdx) (r : S) :
    (t.moveOne i r).get i = r := by
  cases i <;> rfl

theorem TaxiTriple.reindex_moveOne_x₁ {S : Type u} (t : TaxiTriple S) (i : TaxiIdx) (r : S) :
    ((t.moveOne i r).reindex i).x₁ = r := by
  cases i <;> rfl

private theorem relocate_eq_of_eq {S : Type u} {k : ℕ} {C₁ C₂ : Config S k} (h : C₁ = C₂)
    (r s : S) (hr₁ : r ∈ C₁) (hr₂ : r ∈ C₂) :
    relocate C₁ r s hr₁ = relocate C₂ r s hr₂ := by
  subst h
  rfl

private theorem relocate_toConfig_of_x₁ {S : Type u} (t : TaxiTriple S) (r s : S)
    (hx : t.x₁ = r) (hr : r ∈ t.toConfig) :
    relocate t.toConfig r s hr = (t.relocActive s).toConfig := by
  rcases t with ⟨a, b, c⟩
  dsimp only at hx
  subst hx
  exact relocate_ofTriple_fst a b c s hr

theorem TaxiTriple.reloc_after_moveOne {S : Type u} (t : TaxiTriple S) (i : TaxiIdx) (r s : S)
    (hr : r ∈ (t.moveOne i r).toConfig := by
      cases i <;> simp [TaxiTriple.moveOne, TaxiTriple.toConfig, mem_ofTriple_iff]) :
    relocate (t.moveOne i r).toConfig r s hr =
      (((t.moveOne i r).reindex i).relocActive s).toConfig := by
  have heq : (t.moveOne i r).toConfig = ((t.moveOne i r).reindex i).toConfig :=
    (TaxiTriple.toConfig_reindex (t.moveOne i r) i).symm
  have hr' : r ∈ ((t.moveOne i r).reindex i).toConfig := heq ▸ hr
  rw [relocate_eq_of_eq heq r s hr hr']
  exact relocate_toConfig_of_x₁ ((t.moveOne i r).reindex i) r s (t.reindex_moveOne_x₁ i r) hr'

/-- One lazy offline step: move only taxi `i` to `r`, reindex it to active, and relocate to `s`. -/
def lazyOfflineNext {S : Type u} (y : TaxiTriple S) (i : TaxiIdx) (req : S × S) : TaxiTriple S :=
  ((y.moveOne i req.1).reindex i).relocActive req.2

theorem lazyOfflineNext_eq {S : Type u} (y : TaxiTriple S) (i : TaxiIdx) (req : S × S) :
    lazyOfflineNext y i req = ((y.moveOne i req.1).reindex i).relocActive req.2 := by rfl

/-- Total cost of a lazy offline schedule specified by `choices : List TaxiIdx`. -/
noncomputable def lazyOfflineCost {S : Type u} [PseudoMetricSpace S] :
    TaxiTriple S → List (S × S) → List TaxiIdx → ℝ
  | _, [], _ => 0
  | _, _ :: _, [] => 0
  | y, req :: rest, i :: is =>
      dist (y.get i) req.1 + lazyOfflineCost (lazyOfflineNext y i req) rest is

@[simp]
theorem lazyOfflineCost_nil {S : Type u} [PseudoMetricSpace S]
    (y : TaxiTriple S) (choices : List TaxiIdx) :
    lazyOfflineCost y [] choices = 0 := by rfl

@[simp]
theorem lazyOfflineCost_cons {S : Type u} [PseudoMetricSpace S]
    (y : TaxiTriple S) (req : S × S) (rest : List (S × S)) (i : TaxiIdx) (is : List TaxiIdx) :
    lazyOfflineCost y (req :: rest) (i :: is) =
      dist (y.get i) req.1 + lazyOfflineCost (lazyOfflineNext y i req) rest is := by rfl

theorem lazyOfflineCost_map_isometry {S : Type u} {E : Type v} [PseudoMetricSpace S]
    [PseudoMetricSpace E] {f : S → E} (hf : Isometry f)
    (y : TaxiTriple S) (reqs : List (S × S)) (choices : List TaxiIdx) :
    lazyOfflineCost (y.map f) (reqs.map (Prod.map f f)) choices =
      lazyOfflineCost y reqs choices := by
  induction reqs generalizing y choices with
  | nil => simp [lazyOfflineCost]
  | cons req rest ih =>
    cases choices with
    | nil => simp [lazyOfflineCost]
    | cons i is =>
      rcases req with ⟨r, s⟩
      have hget : (y.map f).get i = f (y.get i) := by cases i <;> rfl
      have hnext : lazyOfflineNext (y.map f) i (f r, f s) =
          (lazyOfflineNext y i (r, s)).map f := by
        cases i <;> rfl
      simp only [List.map_cons, Prod.map_apply, lazyOfflineCost, hget, hf.dist_eq, hnext]
      rw [ih]

private theorem exists_triple_matchDist_eq {S : Type u} [PseudoMetricSpace S]
    (z : TaxiTriple S) (C' : Config S 3) :
    ∃ z' : TaxiTriple S, z'.toConfig = C' ∧
      matchDist z.toConfig C' = dist z.x₁ z'.x₁ + dist z.x₂ z'.x₂ + dist z.x₃ z'.x₃ := by
  have hz : z.toConfig = ofTuple (tripleToTuple z.x₁ z.x₂ z.x₃) := ofTriple_eq_ofTuple _ _ _
  rw [hz]
  obtain ⟨y, hyC, hdist⟩ := exists_tuple_matchDist_eq (tripleToTuple z.x₁ z.x₂ z.x₃) C'
  refine ⟨⟨y 0, y 1, y 2⟩, ?_, ?_⟩
  · rw [TaxiTriple.toConfig, ofTriple_eq_ofTuple]
    convert hyC using 2
    ext i
    fin_cases i <;> rfl
  · rw [hdist, Fin.sum_univ_three]
    rfl

private theorem exists_idx_of_mem_toConfig {S : Type u} (z : TaxiTriple S) {r : S}
    (hr : r ∈ z.toConfig) : ∃ i : TaxiIdx, z.get i = r := by
  rw [TaxiTriple.toConfig, mem_ofTriple_iff] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨.active, rfl⟩
  · exact ⟨.passive2, rfl⟩
  · exact ⟨.passive3, rfl⟩

/-- Sum of pairwise distances between two ordered 3-taxi triples. -/
noncomputable def tripleDistSum {S : Type u} [PseudoMetricSpace S] (w z : TaxiTriple S) : ℝ :=
  dist w.x₁ z.x₁ + dist w.x₂ z.x₂ + dist w.x₃ z.x₃

theorem tripleDistSum_eq {S : Type u} [PseudoMetricSpace S] (w z : TaxiTriple S) :
    tripleDistSum w z = dist w.x₁ z.x₁ + dist w.x₂ z.x₂ + dist w.x₃ z.x₃ := by rfl

theorem tripleDistSum_self {S : Type u} [PseudoMetricSpace S] (w : TaxiTriple S) :
    tripleDistSum w w = 0 := by
  simp [tripleDistSum]

theorem tripleDistSum_triangle {S : Type u} [PseudoMetricSpace S] (u v w : TaxiTriple S) :
    tripleDistSum u w ≤ tripleDistSum u v + tripleDistSum v w := by
  unfold tripleDistSum
  linarith [dist_triangle u.x₁ v.x₁ w.x₁, dist_triangle u.x₂ v.x₂ w.x₂,
    dist_triangle u.x₃ v.x₃ w.x₃]

theorem tripleDistSum_nonneg {S : Type u} [PseudoMetricSpace S] (w z : TaxiTriple S) :
    0 ≤ tripleDistSum w z := by
  unfold tripleDistSum
  linarith [dist_nonneg (x := w.x₁) (y := z.x₁), dist_nonneg (x := w.x₂) (y := z.x₂),
    dist_nonneg (x := w.x₃) (y := z.x₃)]

private theorem exists_lazy_offline_aux {S : Type u} [PseudoMetricSpace S]
    (w z : TaxiTriple S) (reqs : List (S × S)) (hats : List (Config S 3))
    (h : Serves reqs hats) :
    ∃ choices : List TaxiIdx, choices.length = reqs.length ∧
      lazyOfflineCost w reqs choices ≤ tripleDistSum w z + scheduleCost z.toConfig reqs hats := by
  induction reqs generalizing w z hats with
  | nil =>
    cases hats with
    | nil =>
      refine ⟨[], rfl, ?_⟩
      simp only [lazyOfflineCost, scheduleCost, add_zero]
      exact tripleDistSum_nonneg w z
    | cons _ _ => cases h
  | cons req rest ih =>
    cases hats with
    | nil => cases h
    | cons Chat hats' =>
      rcases req with ⟨r, s⟩
      rcases h with ⟨hr, hrest⟩
      obtain ⟨zHat, hzHatC, hmd⟩ := exists_triple_matchDist_eq z Chat
      have hr' : r ∈ zHat.toConfig := hzHatC.symm ▸ hr
      obtain ⟨i, hi⟩ := exists_idx_of_mem_toConfig zHat hr'
      let zNext : TaxiTriple S := (zHat.reindex i).relocActive s
      let wNext : TaxiTriple S := lazyOfflineNext w i (r, s)
      have hreloc : relocate Chat r s hr = zNext.toConfig := by
        have h1 : relocate zHat.toConfig r s hr' = zNext.toConfig := by
          have heq : zHat.toConfig = (zHat.reindex i).toConfig :=
            (TaxiTriple.toConfig_reindex zHat i).symm
          have hr'' : r ∈ (zHat.reindex i).toConfig := heq ▸ hr'
          rw [relocate_eq_of_eq heq r s hr' hr'']
          have hx₁ : (zHat.reindex i).x₁ = r := by
            cases i <;> simpa [TaxiTriple.reindex, TaxiTriple.get] using hi
          exact relocate_toConfig_of_x₁ (zHat.reindex i) r s hx₁ hr''
        rw [relocate_eq_of_eq hzHatC.symm r s hr hr']
        exact h1
      obtain ⟨choices', hlen', hcost'⟩ := ih wNext zNext hats' hrest
      refine ⟨i :: choices', by simp [hlen'], ?_⟩
      rw [scheduleCost_cons_of_mem _ _ _ _ _ _ hr, hmd, hreloc]
      simp only [lazyOfflineCost]
      have hstep : dist (w.get i) r + tripleDistSum wNext zNext ≤
          tripleDistSum w z + (dist z.x₁ zHat.x₁ + dist z.x₂ zHat.x₂ + dist z.x₃ zHat.x₃) := by
        cases i <;> simp only [wNext, zNext, lazyOfflineNext, TaxiTriple.get, TaxiTriple.moveOne,
            TaxiTriple.reindex, TaxiTriple.relocActive, tripleDistSum, dist_self, zero_add] at hi ⊢
        · rw [← hi]
          linarith [dist_triangle w.x₁ z.x₁ zHat.x₁, dist_triangle w.x₂ z.x₂ zHat.x₂,
            dist_triangle w.x₃ z.x₃ zHat.x₃]
        · rw [← hi]
          linarith [dist_triangle w.x₁ z.x₁ zHat.x₁, dist_triangle w.x₂ z.x₂ zHat.x₂,
            dist_triangle w.x₃ z.x₃ zHat.x₃]
        · rw [← hi]
          linarith [dist_triangle w.x₁ z.x₁ zHat.x₁, dist_triangle w.x₂ z.x₂ zHat.x₂,
            dist_triangle w.x₃ z.x₃ zHat.x₃]
      linarith

/-- Any valid 3-taxi offline schedule can be replaced by a lazy single-taxi-per-step offline
schedule of no greater total cost (Section 3.3.1, line 332). -/
theorem exists_lazy_offline_le {S : Type u} [PseudoMetricSpace S]
    (y₀ : TaxiTriple S) {reqs : List (S × S)} {hats : List (Config S 3)}
    (h : Serves reqs hats) :
    ∃ choices : List TaxiIdx, choices.length = reqs.length ∧
      lazyOfflineCost y₀ reqs choices ≤ scheduleCost y₀.toConfig reqs hats := by
  obtain ⟨choices, hlen, hle⟩ := exists_lazy_offline_aux y₀ y₀ reqs hats h
  have hzero : tripleDistSum y₀ y₀ = 0 := by simp [tripleDistSum]
  rw [hzero, zero_add] at hle
  exact ⟨choices, hlen, hle⟩

/-! ### Deferring Virtual-Point Movements Back to the Original Metric Space -/

/-- A stateful 3-taxi virtual algorithm operating in an ambient metric space `E`. -/
structure VirtualRunner (E : Type v) (State : Type v) where
  /-- Initialize internal state from three starting taxi locations. -/
  init : TaxiTriple E → State
  /-- Current virtual taxi locations stored in `State`. -/
  pos : State → TaxiTriple E
  /-- `init` starts at the given triple. -/
  pos_init : ∀ t, pos (init t) = t
  /-- Process a request `(r, s)` in `E`, returning `(postMovePos, servingIdx, postRelocState)`. -/
  step : State → E × E → TaxiTriple E × TaxiIdx × State
  /-- The serving taxi reaches the pick-up location `r`. -/
  step_serves : ∀ st req, ((step st req).1).get (step st req).2.1 = req.1
  /-- After reindexing and relocating the serving taxi to `s`, the new positions match. -/
  step_pos : ∀ st req,
    pos (step st req).2.2 = (((step st req).1).reindex (step st req).2.1).relocActive req.2

/-- Virtual movement cost of a single request step (sum of the three taxis' travel distances). -/
noncomputable def VirtualRunner.stepCost {E : Type v} [PseudoMetricSpace E] {State : Type v}
    (V : VirtualRunner E State) (st : State) (req : E × E) : ℝ :=
  tripleDistSum (V.pos st) (V.step st req).1

theorem VirtualRunner.stepCost_eq {E : Type v} [PseudoMetricSpace E] {State : Type v}
    (V : VirtualRunner E State) (st : State) (req : E × E) :
    V.stepCost st req = tripleDistSum (V.pos st) (V.step st req).1 := by rfl

/-- Run a `VirtualRunner` along a request sequence, returning the total virtual movement cost. -/
noncomputable def VirtualRunner.runCost {E : Type v} [PseudoMetricSpace E] {State : Type v}
    (V : VirtualRunner E State) : State → List (E × E) → ℝ
  | _, [] => 0
  | st, req :: rest => V.stepCost st req + V.runCost (V.step st req).2.2 rest

@[simp]
theorem VirtualRunner.runCost_nil {E : Type v} [PseudoMetricSpace E] {State : Type v}
    (V : VirtualRunner E State) (st : State) : V.runCost st [] = 0 := by rfl

@[simp]
theorem VirtualRunner.runCost_cons {E : Type v} [PseudoMetricSpace E] {State : Type v}
    (V : VirtualRunner E State) (st : State) (req : E × E) (rest : List (E × E)) :
    V.runCost st (req :: rest) = V.stepCost st req + V.runCost (V.step st req).2.2 rest := by rfl

/-- Run the deferred real taxi triple in lockstep with a `VirtualRunner`. -/
def deferredRun {S : Type u} {E : Type v} {State : Type v}
    (V : VirtualRunner E State) (ι : S → E) :
    State × TaxiTriple S → List (S × S) → State × TaxiTriple S
  | p, [] => p
  | (st, u), req :: rest =>
      let res := V.step st (ι req.1, ι req.2)
      let idx := res.2.1
      deferredRun V ι (res.2.2, ((u.moveOne idx req.1).reindex idx).relocActive req.2) rest

private theorem deferredRun_append_single {S : Type u} {E : Type v} {State : Type v}
    (V : VirtualRunner E State) (ι : S → E) (p : State × TaxiTriple S)
    (history : List (S × S)) (req : S × S) :
    deferredRun V ι p (history ++ [req]) =
      let q := deferredRun V ι p history
      let res := V.step q.1 (ι req.1, ι req.2)
      (res.2.2, ((q.2.moveOne res.2.1 req.1).reindex res.2.1).relocActive req.2) := by
  induction history generalizing p with
  | nil => rfl
  | cons h rest ih => exact ih _

/-- Choose an arbitrary canonical triple representing a 3-taxi configuration. -/
noncomputable def chooseTriple {S : Type u} (C₀ : Config S 3) : TaxiTriple S :=
  let h := exists_ofTriple C₀
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩

theorem chooseTriple_toConfig {S : Type u} (C₀ : Config S 3) :
    (chooseTriple C₀).toConfig = C₀ :=
  (exists_ofTriple C₀).choose_spec.choose_spec.choose_spec

/-- Defer a virtual runner `V` (whose ambient space and embedding may depend on `C₀`) to obtain
a genuine deterministic online algorithm in the original metric space `S`. -/
noncomputable def deferredOnlineAlg {S : Type u} {E : Config S 3 → Type v}
    {State : Config S 3 → Type v}
    (V : ∀ C₀ : Config S 3, VirtualRunner (E C₀) (State C₀))
    (ι : ∀ C₀ : Config S 3, S → E C₀) : OnlineAlgorithm S 3 where
  choose C₀ history req :=
    let u₀ := chooseTriple C₀
    let st₀ := (V C₀).init (u₀.map (ι C₀))
    let q := deferredRun (V C₀) (ι C₀) (st₀, u₀) history
    let idx := ((V C₀).step q.1 (ι C₀ req.1, ι C₀ req.2)).2.1
    (q.2.moveOne idx req.1).toConfig
  mem_choose C₀ history req := by
    dsimp only
    cases ((V C₀).step (deferredRun (V C₀) (ι C₀)
      ((V C₀).init ((chooseTriple C₀).map (ι C₀)), chooseTriple C₀) history).1
      (ι C₀ req.1, ι C₀ req.2)).2.1 <;>
      simp [TaxiTriple.moveOne, TaxiTriple.toConfig, mem_ofTriple_iff]

private theorem deferredOnlineAlg_cost_aux {S : Type u} {E : Config S 3 → Type v}
    {State : Config S 3 → Type v} [PseudoMetricSpace S] [∀ C₀, PseudoMetricSpace (E C₀)]
    (V : ∀ C₀ : Config S 3, VirtualRunner (E C₀) (State C₀))
    (ι : ∀ C₀ : Config S 3, S → E C₀)
    (C₀ : Config S 3) (hι : Isometry (ι C₀)) (history reqs : List (S × S)) :
    let u₀ := chooseTriple C₀
    let st₀ := (V C₀).init (u₀.map (ι C₀))
    let q := deferredRun (V C₀) (ι C₀) (st₀, u₀) history
    scheduleCost q.2.toConfig reqs ((deferredOnlineAlg V ι).hatsFrom C₀ history reqs) ≤
      tripleDistSum (q.2.map (ι C₀)) ((V C₀).pos q.1) +
        (V C₀).runCost q.1 (reqs.map (Prod.map (ι C₀) (ι C₀))) := by
  induction reqs generalizing history with
  | nil =>
    intro u₀ st₀ q
    simp only [scheduleCost, List.map_nil, VirtualRunner.runCost, add_zero]
    exact tripleDistSum_nonneg _ _
  | cons req rest ih =>
    rcases req with ⟨r, s⟩
    intro u₀ st₀ q
    set res := (V C₀).step q.1 (ι C₀ r, ι C₀ s)
    set idx := res.2.1
    set Chat := (q.2.moveOne idx r).toConfig
    have hr : r ∈ Chat := by
      change r ∈ (q.2.moveOne idx r).toConfig
      cases hidx : idx <;> simp [TaxiTriple.moveOne, TaxiTriple.toConfig, mem_ofTriple_iff]
    have hq_next : deferredRun (V C₀) (ι C₀) (st₀, u₀) (history ++ [(r, s)]) =
        (res.2.2, ((q.2.moveOne idx r).reindex idx).relocActive s) := by
      rw [deferredRun_append_single]
    have hreloc : relocate Chat r s hr =
        (((q.2.moveOne idx r).reindex idx).relocActive s).toConfig :=
      q.2.reloc_after_moveOne idx r s hr
    have hih := ih (history ++ [(r, s)])
    dsimp only at hih
    rw [hq_next] at hih
    have hhats : (deferredOnlineAlg V ι).hatsFrom C₀ history ((r, s) :: rest) =
        Chat :: (deferredOnlineAlg V ι).hatsFrom C₀ (history ++ [(r, s)]) rest := rfl
    rw [hhats, scheduleCost_cons_of_mem _ _ _ _ _ _ hr, hreloc]
    simp only [List.map_cons, Prod.map_apply, VirtualRunner.runCost, VirtualRunner.stepCost]
    have hmd : matchDist q.2.toConfig Chat ≤ dist (q.2.get idx) r := by
      change matchDist q.2.toConfig (q.2.moveOne idx r).toConfig ≤ dist (q.2.get idx) r
      cases hidx : idx
      · simpa [TaxiTriple.moveOne, TaxiTriple.toConfig, TaxiTriple.get] using
          matchDist_ofTriple_le q.2.x₁ q.2.x₂ q.2.x₃ r q.2.x₂ q.2.x₃
      · simpa [TaxiTriple.moveOne, TaxiTriple.toConfig, TaxiTriple.get] using
          matchDist_ofTriple_le q.2.x₁ q.2.x₂ q.2.x₃ q.2.x₁ r q.2.x₃
      · simpa [TaxiTriple.moveOne, TaxiTriple.toConfig, TaxiTriple.get] using
          matchDist_ofTriple_le q.2.x₁ q.2.x₂ q.2.x₃ q.2.x₁ q.2.x₂ r
    have hserve : res.1.get idx = ι C₀ r := (V C₀).step_serves q.1 (ι C₀ r, ι C₀ s)
    have hpos : (V C₀).pos res.2.2 = (res.1.reindex idx).relocActive (ι C₀ s) :=
      (V C₀).step_pos q.1 (ι C₀ r, ι C₀ s)
    have hpot : dist (q.2.get idx) r +
        tripleDistSum ((((q.2.moveOne idx r).reindex idx).relocActive s).map (ι C₀))
          ((V C₀).pos res.2.2) ≤
        tripleDistSum (q.2.map (ι C₀)) ((V C₀).pos q.1) +
          tripleDistSum ((V C₀).pos q.1) res.1 := by
      rw [hpos, ← hι.dist_eq (q.2.get idx) r, ← hserve]
      cases hidx : idx <;> simp only [TaxiTriple.get, TaxiTriple.moveOne, TaxiTriple.reindex,
        TaxiTriple.relocActive, TaxiTriple.map, tripleDistSum, dist_self, zero_add]
      · linarith [dist_triangle (ι C₀ q.2.x₁) ((V C₀).pos q.1).x₁ res.1.x₁,
          dist_triangle (ι C₀ q.2.x₂) ((V C₀).pos q.1).x₂ res.1.x₂,
          dist_triangle (ι C₀ q.2.x₃) ((V C₀).pos q.1).x₃ res.1.x₃]
      · linarith [dist_triangle (ι C₀ q.2.x₁) ((V C₀).pos q.1).x₁ res.1.x₁,
          dist_triangle (ι C₀ q.2.x₂) ((V C₀).pos q.1).x₂ res.1.x₂,
          dist_triangle (ι C₀ q.2.x₃) ((V C₀).pos q.1).x₃ res.1.x₃]
      · linarith [dist_triangle (ι C₀ q.2.x₁) ((V C₀).pos q.1).x₁ res.1.x₁,
          dist_triangle (ι C₀ q.2.x₂) ((V C₀).pos q.1).x₂ res.1.x₂,
          dist_triangle (ι C₀ q.2.x₃) ((V C₀).pos q.1).x₃ res.1.x₃]
    linarith

/-- Deferring virtual movements in an isometrically embedded metric space never increases
the total cost of the online algorithm (Section 2, line 99). -/
theorem deferredOnlineAlg_cost_le {S : Type u} {E : Config S 3 → Type v}
    {State : Config S 3 → Type v} [PseudoMetricSpace S] [∀ C₀, PseudoMetricSpace (E C₀)]
    (V : ∀ C₀ : Config S 3, VirtualRunner (E C₀) (State C₀))
    (ι : ∀ C₀ : Config S 3, S → E C₀)
    (C₀ : Config S 3) (hι : Isometry (ι C₀)) (reqs : List (S × S)) :
    (deferredOnlineAlg V ι).cost C₀ reqs ≤
      (V C₀).runCost ((V C₀).init ((chooseTriple C₀).map (ι C₀)))
        (reqs.map (Prod.map (ι C₀) (ι C₀))) := by
  have h := deferredOnlineAlg_cost_aux V ι C₀ hι [] reqs
  dsimp only [deferredRun] at h
  rw [chooseTriple_toConfig, (V C₀).pos_init] at h
  have hzero : tripleDistSum ((chooseTriple C₀).map (ι C₀)) ((chooseTriple C₀).map (ι C₀)) = 0 := by
    simp [tripleDistSum]
  rw [hzero, zero_add] at h
  exact h

end Papers.arxiv_2510_25861
