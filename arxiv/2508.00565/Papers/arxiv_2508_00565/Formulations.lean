module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe De Prins, Guy Van der Sande, Peter
   Bienstman, Thomas Van Vaerenbergh, "A More Convex Ising Formulation of Max-3-Cut Using
   Higher-Order Spin Interactions", arXiv:2508.00565 (v1), https://arxiv.org/abs/2508.00565v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MultiwayCut.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Max-3-Cut Formulations: QUBO, Ising, Higher-Order Ising, and Rescaled Ising

Formalizes the discrete spin and bit formulations of the Max-3-Cut problem from Section 2 of
Robbe De Prins, Guy Van der Sande, Peter Bienstman, and Thomas Van Vaerenbergh,
"A More Convex Ising Formulation of Max-3-Cut Using Higher-Order Spin Interactions"
(`arXiv:2508.00565v1`).

## Main declarations

- `Papers.arxiv_2508_00565.quboEnergy`: Quadratic Unconstrained Binary Optimization (QUBO)
  Hamiltonian $\mathcal{H}_{\text{QUBO}}$ for Max-3-Cut (Eq. 1).
- `Papers.arxiv_2508_00565.isingEnergy`: Quadratic Ising Hamiltonian $\mathcal{H}_{\text{Ising}}$
  for Max-3-Cut (Eq. 3).
- `Papers.arxiv_2508_00565.hoEnergy`: Higher-order Ising Hamiltonian $\mathcal{H}_{\text{HO}}$
  with quadratic vertex and quartic edge interactions (Eq. 5).
- `Papers.arxiv_2508_00565.rescaledIsingEnergy`: Rescaled Ising Hamiltonian
  $\mathcal{H}_{\text{Ising, res}}$ with linear-term factor $3/5$ (Eq. 7).
- `Papers.arxiv_2508_00565.quboEnergy_spinToBit_eq_isingEnergy`: Exact algebraic equivalence
  between $\mathcal{H}_{\text{QUBO}}$ and $\mathcal{H}_{\text{Ising}}$ up to an explicit
  spin-independent constant.
- `Papers.arxiv_2508_00565.hammingDist_quboValidTriplet`: Any two distinct one-hot Ising
  color states have Hamming distance $2$, requiring an invalid intermediate state under single
  spin flips.
- `Papers.arxiv_2508_00565.exists_hammingDist_hoValidTriplet_eq_one`: Any two distinct colors in
  the higher-order Ising encoding are connected by a single spin flip (`hammingDist = 1`).
- `Papers.arxiv_2508_00565.hoEnergy_valid_eq` and
  `Papers.arxiv_2508_00565.hoEnergy_valid_lt_of_not_isHoValidConfig`: Exact Max-3-Cut objective
  representation and global ground-state optimality of $\mathcal{H}_{\text{HO}}$.

## Source correspondence

- `main.tex` (, Eqs. 1–7).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00565

open Finset SimpleGraph PaperLib.SimpleGraph

section DiscreteSpinAndBit

/-- Predicate asserting that a real scalar takes binary values `0` or `1`. -/
def IsBinaryScalar (x : ℝ) : Prop := x = 0 ∨ x = 1

/-- Predicate asserting that a real scalar takes Ising spin values `1` or `-1`. -/
def IsSpinScalar (s : ℝ) : Prop := s = 1 ∨ s = -1

lemma isSpinScalar_iff (s : ℝ) : IsSpinScalar s ↔ s = 1 ∨ s = -1 := by
  unfold IsSpinScalar; rfl

/-- Predicate asserting that every coordinate of a vertex spin configuration lies in `{1, -1}`. -/
def IsSpinConfig {V : Type*} (σ : V → Fin 3 → ℝ) : Prop :=
  ∀ v i, IsSpinScalar (σ v i)

lemma isSpinConfig_iff {V : Type*} (σ : V → Fin 3 → ℝ) :
    IsSpinConfig σ ↔ ∀ v i, IsSpinScalar (σ v i) := by
  unfold IsSpinConfig; rfl

/-- Predicate asserting that every coordinate of a single spin triplet lies in `{1, -1}`. -/
def IsSpinTriplet (t : Fin 3 → ℝ) : Prop :=
  ∀ i, IsSpinScalar (t i)

lemma isSpinTriplet_iff (t : Fin 3 → ℝ) :
    IsSpinTriplet t ↔ ∀ i, IsSpinScalar (t i) := by
  unfold IsSpinTriplet; rfl

/-- Conversion from Ising spin variables `σ ∈ {-1, 1}` to binary variables `x = (σ + 1) / 2`
(Eq. 2). -/
noncomputable def spinToBit (s : ℝ) : ℝ := (s + 1) / 2

lemma spinToBit_def (s : ℝ) : spinToBit s = (s + 1) / 2 := by
  unfold spinToBit; rfl

@[simp]
lemma spinToBit_one : spinToBit 1 = 1 := by
  rw [spinToBit_def]; norm_num

@[simp]
lemma spinToBit_neg_one : spinToBit (-1) = 0 := by
  rw [spinToBit_def]; norm_num

lemma isBinaryScalar_spinToBit {s : ℝ} (hs : IsSpinScalar s) :
    IsBinaryScalar (spinToBit s) := by
  rcases hs with rfl | rfl
  · exact Or.inr spinToBit_one
  · exact Or.inl spinToBit_neg_one

lemma sq_eq_one_of_isSpinScalar {s : ℝ} (hs : IsSpinScalar s) : s ^ 2 = 1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- All-up spin triplet `(1, 1, 1)`. -/
def allUpTriplet : Fin 3 → ℝ := fun _ ↦ 1

/-- All-down spin triplet `(-1, -1, -1)`. -/
def allDownTriplet : Fin 3 → ℝ := fun _ ↦ -1

@[simp]
lemma allUpTriplet_apply (i : Fin 3) : allUpTriplet i = 1 := by
  unfold allUpTriplet; rfl

@[simp]
lemma allDownTriplet_apply (i : Fin 3) : allDownTriplet i = -1 := by
  unfold allDownTriplet; rfl

lemma isSpinTriplet_allUp : IsSpinTriplet allUpTriplet := fun _ ↦ Or.inl rfl

lemma isSpinTriplet_allDown : IsSpinTriplet allDownTriplet := fun _ ↦ Or.inr rfl

/-- Standard one-hot Ising spin triplet encoding color `c : Fin 3` (Eq. 4):
`+1` at coordinate `c` and `-1` elsewhere. -/
def quboValidTriplet (c : Fin 3) : Fin 3 → ℝ := fun i ↦ if i = c then 1 else -1

lemma quboValidTriplet_def (c : Fin 3) :
    quboValidTriplet c = fun i ↦ if i = c then 1 else -1 := by
  unfold quboValidTriplet; rfl

@[simp]
lemma quboValidTriplet_self (c : Fin 3) : quboValidTriplet c c = 1 := by
  simp [quboValidTriplet_def]

@[simp]
lemma quboValidTriplet_of_ne {c i : Fin 3} (h : i ≠ c) : quboValidTriplet c i = -1 := by
  simp [quboValidTriplet_def, h]

lemma isSpinTriplet_quboValidTriplet (c : Fin 3) : IsSpinTriplet (quboValidTriplet c) := by
  intro i
  by_cases h : i = c
  · simp [h, IsSpinScalar]
  · simp [h, IsSpinScalar]

lemma quboValidTriplet_injective : Function.Injective quboValidTriplet := by
  intro c₁ c₂ h
  have h1 : quboValidTriplet c₁ c₁ = quboValidTriplet c₂ c₁ := congrFun h c₁
  rw [quboValidTriplet_self] at h1
  by_contra hne
  rw [quboValidTriplet_of_ne hne] at h1
  norm_num at h1

/-- Predicate characterizing valid one-hot spin triplets in the quadratic Ising encoding (Eq. 4). -/
def IsQuboValidTriplet (t : Fin 3 → ℝ) : Prop := ∃ c : Fin 3, t = quboValidTriplet c

/-- Predicate characterizing valid one-hot spin configurations across all vertices. -/
def IsQuboValidConfig {V : Type*} (σ : V → Fin 3 → ℝ) : Prop :=
  ∀ v, IsQuboValidTriplet (σ v)

/-- Higher-order Ising spin triplet encoding color `c : Fin 3` with polarity `b : Bool` (Eq. 6):
one-hot encoding modulo global spin inversion within each triplet. -/
def hoValidTriplet (c : Fin 3) (b : Bool) : Fin 3 → ℝ :=
  fun i ↦ if b then quboValidTriplet c i else -quboValidTriplet c i

lemma hoValidTriplet_def (c : Fin 3) (b : Bool) :
    hoValidTriplet c b = fun i ↦ if b then quboValidTriplet c i else -quboValidTriplet c i := by
  unfold hoValidTriplet; rfl

@[simp]
lemma hoValidTriplet_true (c : Fin 3) : hoValidTriplet c true = quboValidTriplet c := by
  ext i; simp [hoValidTriplet_def]

@[simp]
lemma hoValidTriplet_false (c : Fin 3) :
    hoValidTriplet c false = fun i ↦ -quboValidTriplet c i := by
  ext i; simp [hoValidTriplet_def]

lemma isSpinTriplet_hoValidTriplet (c : Fin 3) (b : Bool) :
    IsSpinTriplet (hoValidTriplet c b) := by
  intro i
  cases b <;> by_cases h : i = c <;> simp [hoValidTriplet_def, h, IsSpinScalar]

/-- Predicate characterizing valid spin triplets in the higher-order Ising encoding (Eq. 6). -/
def IsHoValidTriplet (t : Fin 3 → ℝ) : Prop :=
  ∃ (c : Fin 3) (b : Bool), t = hoValidTriplet c b

lemma isHoValidTriplet_iff (t : Fin 3 → ℝ) :
    IsHoValidTriplet t ↔ ∃ (c : Fin 3) (b : Bool), t = hoValidTriplet c b := by
  unfold IsHoValidTriplet; rfl

/-- Predicate characterizing valid higher-order spin configurations across all vertices. -/
def IsHoValidConfig {V : Type*} (σ : V → Fin 3 → ℝ) : Prop :=
  ∀ v, IsHoValidTriplet (σ v)

lemma isHoValidTriplet_of_isQuboValidTriplet {t : Fin 3 → ℝ} (ht : IsQuboValidTriplet t) :
    IsHoValidTriplet t := by
  rcases ht with ⟨c, rfl⟩
  exact ⟨c, true, (hoValidTriplet_true c).symm⟩

lemma isHoValidTriplet_iff_ne_allUp_allDown {t : Fin 3 → ℝ} (ht : IsSpinTriplet t) :
    IsHoValidTriplet t ↔ t ≠ allUpTriplet ∧ t ≠ allDownTriplet := by
  constructor
  · rintro ⟨c, b, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      cases b
      · have h0 := congrFun h c
        simp [hoValidTriplet_def] at h0
        linarith
      · obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ c := by fin_cases c <;> decide
        have h0 := congrFun h j
        simp [hoValidTriplet_def, hj] at h0
        linarith
    · intro h
      cases b
      · obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ c := by fin_cases c <;> decide
        have h0 := congrFun h j
        simp [hoValidTriplet_def, hj] at h0
        linarith
      · have h0 := congrFun h c
        simp [hoValidTriplet_def] at h0
        linarith
  · rintro ⟨hup, hdown⟩
    rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases ht 2 with h2 | h2
    · exfalso; apply hup; ext i; fin_cases i <;> simp [h0, h1, h2]
    · refine ⟨2, false, ?_⟩; ext i; fin_cases i <;> simp [hoValidTriplet_def, h0, h1, h2]
    · refine ⟨1, false, ?_⟩; ext i; fin_cases i <;> simp [hoValidTriplet_def, h0, h1, h2]
    · refine ⟨0, true, ?_⟩; ext i; fin_cases i <;> simp [hoValidTriplet_def, h0, h1, h2]
    · refine ⟨0, false, ?_⟩; ext i; fin_cases i <;> simp [hoValidTriplet_def, h0, h1, h2]
    · refine ⟨1, true, ?_⟩; ext i; fin_cases i <;> simp [hoValidTriplet_def, h0, h1, h2]
    · refine ⟨2, true, ?_⟩; ext i; fin_cases i <;> simp [hoValidTriplet_def, h0, h1, h2]
    · exfalso; apply hdown; ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Color uniqueness for valid higher-order spin triplets:
`hoValidTriplet c₁ b₁ = hoValidTriplet c₂ b₂` forces `c₁ = c₂` and `b₁ = b₂`. -/
lemma hoValidTriplet_injective {c₁ c₂ : Fin 3} {b₁ b₂ : Bool}
    (h : hoValidTriplet c₁ b₁ = hoValidTriplet c₂ b₂) : c₁ = c₂ ∧ b₁ = b₂ := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases c₁ <;> fin_cases c₂ <;> cases b₁ <;> cases b₂ <;>
    simp [hoValidTriplet_def] at h0 h1 h2 <;>
    (try linarith) <;>
    exact ⟨rfl, rfl⟩

/-- Boolean decision procedure for valid one-hot triplets on `Fin 3 → Bool`. -/
def isQuboValidBoolTriplet (t : Fin 3 → Bool) : Bool :=
  (t 0 && !t 1 && !t 2) || (!t 0 && t 1 && !t 2) || (!t 0 && !t 1 && t 2)

/-- Boolean decision procedure for valid higher-order triplets on `Fin 3 → Bool`. -/
def isHoValidBoolTriplet (t : Fin 3 → Bool) : Bool :=
  !(t 0 && t 1 && t 2) && !(!t 0 && !t 1 && !t 2)

lemma isQuboValidTriplet_bool_iff (t : Fin 3 → Bool) :
    IsQuboValidTriplet (fun i ↦ if t i then 1 else -1) ↔ isQuboValidBoolTriplet t = true := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    fin_cases c <;> cases ht0 : t 0 <;> cases ht1 : t 1 <;> cases ht2 : t 2 <;>
      simp [ht0, ht1, ht2] at h0 h1 h2 <;>
      (try linarith) <;>
      simp [isQuboValidBoolTriplet, ht0, ht1, ht2]
  · intro h
    cases ht0 : t 0 <;> cases ht1 : t 1 <;> cases ht2 : t 2 <;>
      simp [isQuboValidBoolTriplet, ht0, ht1, ht2] at h
    · refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [ht0, ht1, ht2]
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [ht0, ht1, ht2]
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [ht0, ht1, ht2]

lemma isHoValidTriplet_bool_iff (t : Fin 3 → Bool) :
    IsHoValidTriplet (fun i ↦ if t i then 1 else -1) ↔ isHoValidBoolTriplet t = true := by
  have hspin : IsSpinTriplet (fun i ↦ if t i then 1 else -1) := by
    intro i; cases hti : t i <;> simp [IsSpinScalar, hti]
  rw [isHoValidTriplet_iff_ne_allUp_allDown hspin]
  constructor
  · rintro ⟨hup, hdown⟩
    cases ht0 : t 0 <;> cases ht1 : t 1 <;> cases ht2 : t 2 <;>
      simp only [isHoValidBoolTriplet, ht0, ht1, ht2, Bool.and_self, Bool.and_true,
        Bool.and_false, Bool.not_true, Bool.not_false]
    · exfalso; apply hdown; ext i; fin_cases i <;> simp [ht0, ht1, ht2]
    · exfalso; apply hup; ext i; fin_cases i <;> simp [ht0, ht1, ht2]
  · intro h
    cases ht0 : t 0 <;> cases ht1 : t 1 <;> cases ht2 : t 2 <;>
      simp [isHoValidBoolTriplet, ht0, ht1, ht2] at h <;>
      refine ⟨?_, ?_⟩ <;> intro heq <;>
      have h0 := congrFun heq 0 <;> have h1 := congrFun heq 1 <;> have h2 := congrFun heq 2 <;>
      simp only [allUpTriplet_apply, allDownTriplet_apply] at h0 h1 h2 <;>
      rw [ht0] at h0 <;> rw [ht1] at h1 <;> rw [ht2] at h2 <;>
      simp at h0 h1 h2 <;>
      linarith

/-- Count of valid quadratic Ising triplets among the `8` Boolean triplets `Fin 3 → Bool`. -/
theorem card_quboValid_bool_triplets :
    (Finset.univ.filter fun t : Fin 3 → Bool ↦ isQuboValidBoolTriplet t = true).card = 3 := by
  decide

/-- Count of invalid quadratic Ising triplets among the `8` Boolean triplets `Fin 3 → Bool`
(`5 / 8 = 62.5%`). -/
theorem card_quboInvalid_bool_triplets :
    (Finset.univ.filter fun t : Fin 3 → Bool ↦ isQuboValidBoolTriplet t = false).card = 5 := by
  decide

/-- Count of valid higher-order Ising triplets among the `8` Boolean triplets `Fin 3 → Bool`
(`6 / 8 = 75%`). -/
theorem card_hoValid_bool_triplets :
    (Finset.univ.filter fun t : Fin 3 → Bool ↦ isHoValidBoolTriplet t = true).card = 6 := by
  decide

/-- Count of invalid higher-order Ising triplets among the `8` Boolean triplets `Fin 3 → Bool`
(`2 / 8 = 25%`). -/
theorem card_hoInvalid_bool_triplets :
    (Finset.univ.filter fun t : Fin 3 → Bool ↦ isHoValidBoolTriplet t = false).card = 2 := by
  decide

/-- Any two distinct valid one-hot Ising states have Hamming distance `2` (Section 2.1). -/
theorem hammingDist_quboValidTriplet {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    hammingDist (quboValidTriplet c₁) (quboValidTriplet c₂) = 2 := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp at hne <;>
    simp [hammingDist, Finset.card_filter, Fin.sum_univ_three, quboValidTriplet_def] <;>
    norm_num

/-- Any spin triplet at Hamming distance `1` from a valid one-hot Ising state is invalid, so
transitioning between distinct colors in the quadratic Ising encoding must pass through an
invalid intermediate state (Section 2.1). -/
theorem not_isQuboValidTriplet_of_hammingDist_eq_one {c : Fin 3} {t : Fin 3 → ℝ}
    (hd : hammingDist (quboValidTriplet c) t = 1) :
    ¬ IsQuboValidTriplet t := by
  rintro ⟨c', rfl⟩
  by_cases hcc : c = c'
  · subst hcc
    simp at hd
  · rw [hammingDist_quboValidTriplet hcc] at hd
    omega

/-- In the higher-order Ising encoding, every color state has a single-spin-flip neighbor
(`hammingDist = 1`) representing any other target color (Section 2.2). -/
theorem exists_hammingDist_hoValidTriplet_eq_one {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) (b₁ : Bool) :
    hammingDist (hoValidTriplet c₁ b₁) (hoValidTriplet c₂ (!b₁)) = 1 := by
  fin_cases c₁ <;> fin_cases c₂ <;> cases b₁ <;> simp at hne <;>
    simp [hammingDist, Finset.card_filter, Fin.sum_univ_three, hoValidTriplet_def,
      quboValidTriplet_def] <;> norm_num

end DiscreteSpinAndBit

section Hamiltonians

variable {V : Type*} [Fintype V]

/-- Single-vertex off-diagonal pair sum `∑_{i ≠ j} t_i * t_j`. -/
def offDiagPairSum (t : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ (Finset.univ.erase i), t i * t j

lemma offDiagPairSum_def (t : Fin 3 → ℝ) :
    offDiagPairSum t = ∑ i : Fin 3, ∑ j ∈ (Finset.univ.erase i), t i * t j := by
  unfold offDiagPairSum; rfl

lemma offDiagPairSum_expand (t : Fin 3 → ℝ) :
    offDiagPairSum t = 2 * (t 0 * t 1 + t 1 * t 2 + t 2 * t 0) := by
  simp only [offDiagPairSum_def, Fin.sum_univ_three]
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [h0, h1, h2]
  simp only [zero_ne_one, mem_singleton, Fin.reduceEq, not_false_eq_true, sum_insert,
    sum_singleton]
  ring

@[simp]
lemma offDiagPairSum_quboValidTriplet (c : Fin 3) :
    offDiagPairSum (quboValidTriplet c) = -2 := by
  rw [offDiagPairSum_expand]
  fin_cases c <;> simp

@[simp]
lemma offDiagPairSum_hoValidTriplet (c : Fin 3) (b : Bool) :
    offDiagPairSum (hoValidTriplet c b) = -2 := by
  rw [offDiagPairSum_expand]
  fin_cases c <;> cases b <;> simp [hoValidTriplet_def]

@[simp]
lemma offDiagPairSum_allUp : offDiagPairSum allUpTriplet = 6 := by
  rw [offDiagPairSum_expand]; simp; norm_num

@[simp]
lemma offDiagPairSum_allDown : offDiagPairSum allDownTriplet = 6 := by
  rw [offDiagPairSum_expand]; simp; norm_num

/-- Quartic edge interaction sum `∑_{i ≠ j} t_u_i * t_v_i * t_u_j * t_v_j` (Eq. 5). -/
def hoEdgePairSum (tu tv : Fin 3 → ℝ) : ℝ :=
  offDiagPairSum (fun i ↦ tu i * tv i)

lemma hoEdgePairSum_def (tu tv : Fin 3 → ℝ) :
    hoEdgePairSum tu tv = offDiagPairSum (fun i ↦ tu i * tv i) := by
  unfold hoEdgePairSum; rfl

lemma hoEdgePairSum_symm (tu tv : Fin 3 → ℝ) :
    hoEdgePairSum tu tv = hoEdgePairSum tv tu := by
  simp only [hoEdgePairSum_def, mul_comm]

lemma hoEdgePairSum_hoValid_same {c : Fin 3} (b₁ b₂ : Bool) :
    hoEdgePairSum (hoValidTriplet c b₁) (hoValidTriplet c b₂) = 6 := by
  rw [hoEdgePairSum_def, offDiagPairSum_expand]
  fin_cases c <;> cases b₁ <;> cases b₂ <;> simp [hoValidTriplet_def] <;> norm_num

lemma hoEdgePairSum_hoValid_ne {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) (b₁ b₂ : Bool) :
    hoEdgePairSum (hoValidTriplet c₁ b₁) (hoValidTriplet c₂ b₂) = -2 := by
  rw [hoEdgePairSum_def, offDiagPairSum_expand]
  fin_cases c₁ <;> fin_cases c₂ <;> cases b₁ <;> cases b₂ <;> simp at hne <;>
    simp [hoValidTriplet_def]

lemma hoEdgePairSum_ge_neg_two {tu tv : Fin 3 → ℝ}
    (hu : IsSpinTriplet tu) (hv : IsSpinTriplet tv) :
    -2 ≤ hoEdgePairSum tu tv := by
  rw [hoEdgePairSum_def, offDiagPairSum_expand]
  rcases hu 0 with h0 | h0 <;> rcases hu 1 with h1 | h1 <;> rcases hu 2 with h2 | h2 <;>
    rcases hv 0 with k0 | k0 <;> rcases hv 1 with k1 | k1 <;> rcases hv 2 with k2 | k2 <;>
    simp only [h0, h1, h2, k0, k1, k2] <;> norm_num

/-- Quadratic Unconstrained Binary Optimization (QUBO) energy for Max-3-Cut (Eq. 1). -/
def quboEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (x : V → Fin 3 → ℝ) : ℝ :=
  A * ∑ v : V, (1 - ∑ i : Fin 3, x v i) ^ 2 +
    B * ∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun u v ↦ ∑ i : Fin 3, x u i * x v i, fun u v ↦ by simp [mul_comm]⟩ e

/-- Quadratic Ising energy for Max-3-Cut (Eq. 3). -/
noncomputable def isingEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (s : V → Fin 3 → ℝ) : ℝ :=
  (A / 4) * ∑ v : V, offDiagPairSum (s v) +
    (B / 4) * ∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun u v ↦ ∑ i : Fin 3, s u i * s v i, fun u v ↦ by simp [mul_comm]⟩ e +
    ∑ v : V, ∑ i : Fin 3, (A / 2 + (B / 4) * (G.degree v : ℝ)) * s v i

lemma isingEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (s : V → Fin 3 → ℝ) :
    isingEnergy G A B s =
      (A / 4) * ∑ v : V, offDiagPairSum (s v) +
        (B / 4) * ∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ ∑ i : Fin 3, s u i * s v i, fun u v ↦ by simp [mul_comm]⟩ e +
        ∑ v : V, ∑ i : Fin 3, (A / 2 + (B / 4) * (G.degree v : ℝ)) * s v i := by
  unfold isingEnergy; rfl

/-- Higher-order Ising energy for Max-3-Cut with quadratic vertex and quartic edge terms
(Eq. 5). -/
def hoEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (s : V → Fin 3 → ℝ) : ℝ :=
  A * ∑ v : V, offDiagPairSum (s v) +
    B * ∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun u v ↦ hoEdgePairSum (s u) (s v), fun u v ↦ hoEdgePairSum_symm (s u) (s v)⟩ e

lemma hoEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (s : V → Fin 3 → ℝ) :
    hoEnergy G A B s =
      A * ∑ v : V, offDiagPairSum (s v) +
        B * ∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ hoEdgePairSum (s u) (s v), fun u v ↦ hoEdgePairSum_symm (s u) (s v)⟩ e := by
  unfold hoEnergy; rfl

/-- Rescaled Ising energy for Max-3-Cut with linear-term rescaling factor `0.6 = 3 / 5`
(Eq. 7). -/
noncomputable def rescaledIsingEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (s : V → Fin 3 → ℝ) : ℝ :=
  (A / 4) * ∑ v : V, offDiagPairSum (s v) +
    (B / 4) * ∑ e ∈ G.edgeFinset, Sym2.lift
      ⟨fun u v ↦ ∑ i : Fin 3, s u i * s v i, fun u v ↦ by simp [mul_comm]⟩ e +
    (3 / 5 : ℝ) * ∑ v : V, ∑ i : Fin 3, (A / 2 + (B / 4) * (G.degree v : ℝ)) * s v i

lemma rescaledIsingEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (s : V → Fin 3 → ℝ) :
    rescaledIsingEnergy G A B s =
      (A / 4) * ∑ v : V, offDiagPairSum (s v) +
        (B / 4) * ∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ ∑ i : Fin 3, s u i * s v i, fun u v ↦ by simp [mul_comm]⟩ e +
        (3 / 5 : ℝ) * ∑ v : V, ∑ i : Fin 3,
          (A / 2 + (B / 4) * (G.degree v : ℝ)) * s v i := by
  unfold rescaledIsingEnergy; rfl

private lemma sum_edgeFinset_endpoints (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f u + f v, fun _u _v ↦ add_comm _ _⟩ e) =
      ∑ v : V, (G.degree v : ℝ) * f v := by
  classical
  have h1 :
      (2 : ℝ) * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm _ _⟩ e =
        ∑ d : G.Dart, (f d.fst + f d.snd) := by
    rw [Finset.mul_sum]
    have hfiber :
        (∑ d : G.Dart, (f d.fst + f d.snd)) =
          ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
            (f d.fst + f d.snd) := by
      refine (Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
        (t := G.edgeFinset) ?_ _).symm
      intro d _
      rw [mem_edgeFinset]
      exact d.edge_mem
    rw [hfiber]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := mem_edgeFinset.mp he
      let d₀ : G.Dart := ⟨(u, v), hadj⟩
      have hset :
          (Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v))) = {d₀, d₀.symm} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        simpa [d₀] using dart_edge_eq_iff d d₀
      rw [hset, Finset.sum_pair d₀.symm_ne.symm]
      simp only [Sym2.lift_mk, d₀, Dart.symm, Prod.fst_swap, Prod.snd_swap]
      ring
  have h2 : (∑ d : G.Dart, (f d.fst + f d.snd)) = 2 * ∑ v : V, (G.degree v : ℝ) * f v := by
    rw [Finset.sum_add_distrib]
    have hsymm : (∑ d : G.Dart, f d.snd) = ∑ d : G.Dart, f d.fst :=
      Finset.sum_bij (fun d _ ↦ d.symm) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Dart.symm_involutive.injective h)
        (fun d _ ↦ ⟨d.symm, Finset.mem_univ _, Dart.symm_symm d⟩)
        (fun _ _ ↦ rfl)
    rw [hsymm, ← two_mul]
    congr 1
    have hfiber :
        (∑ d : G.Dart, f d.fst) =
          ∑ v : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f d.fst :=
      (Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst :
        (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f d.fst) =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f v := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, G.dart_fst_fiber_card_eq_degree v, nsmul_eq_mul]
  linarith

/-- Exact algebraic equivalence between the QUBO formulation (Eq. 1) and the quadratic Ising
formulation (Eq. 3) under `x_{v, i} = (σ_{v, i} + 1) / 2` on discrete spins `σ_{v, i} ∈ {-1, 1}`,
recovering the exact omitted constant `A |V| + (3 B / 4) |E|` (Section 2.1). -/
theorem quboEnergy_spinToBit_eq_isingEnergy (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : ℝ) {σ : V → Fin 3 → ℝ} (hσ : IsSpinConfig σ) :
    quboEnergy G A B (fun v i ↦ spinToBit (σ v i)) =
      isingEnergy G A B σ + A * (Fintype.card V : ℝ) +
        (3 * B / 4) * (G.edgeFinset.card : ℝ) := by
  simp only [quboEnergy, isingEnergy]
  have hv :
      (∑ v : V, (1 - ∑ i : Fin 3, spinToBit (σ v i)) ^ 2) =
        (1 / 4 : ℝ) * (∑ v : V, offDiagPairSum (σ v)) +
          (1 / 2 : ℝ) * (∑ v : V, ∑ i : Fin 3, σ v i) + (Fintype.card V : ℝ) := by
    have hterm : ∀ v : V,
        (1 - ∑ i : Fin 3, spinToBit (σ v i)) ^ 2 =
          (1 / 4 : ℝ) * offDiagPairSum (σ v) + (1 / 2 : ℝ) * (∑ i : Fin 3, σ v i) + 1 := by
      intro v
      rw [offDiagPairSum_expand]
      simp only [Fin.sum_univ_three, spinToBit_def]
      have h0 : σ v 0 ^ 2 = 1 := sq_eq_one_of_isSpinScalar (hσ v 0)
      have h1 : σ v 1 ^ 2 = 1 := sq_eq_one_of_isSpinScalar (hσ v 1)
      have h2 : σ v 2 ^ 2 = 1 := sq_eq_one_of_isSpinScalar (hσ v 2)
      have hsq : σ v 0 ^ 2 + σ v 1 ^ 2 + σ v 2 ^ 2 = 3 := by linarith
      calc
        (1 - ((σ v 0 + 1) / 2 + (σ v 1 + 1) / 2 + (σ v 2 + 1) / 2)) ^ 2
            = (1 / 4 : ℝ) * (σ v 0 ^ 2 + σ v 1 ^ 2 + σ v 2 ^ 2) +
                (1 / 4 : ℝ) * (2 * (σ v 0 * σ v 1 + σ v 1 * σ v 2 + σ v 2 * σ v 0)) +
                (1 / 2 : ℝ) * (σ v 0 + σ v 1 + σ v 2) + (1 / 4 : ℝ) := by ring
        _ = (1 / 4 : ℝ) * 3 +
              (1 / 4 : ℝ) * (2 * (σ v 0 * σ v 1 + σ v 1 * σ v 2 + σ v 2 * σ v 0)) +
              (1 / 2 : ℝ) * (σ v 0 + σ v 1 + σ v 2) + (1 / 4 : ℝ) := by rw [hsq]
        _ = (1 / 4 : ℝ) * (2 * (σ v 0 * σ v 1 + σ v 1 * σ v 2 + σ v 2 * σ v 0)) +
              (1 / 2 : ℝ) * (σ v 0 + σ v 1 + σ v 2) + 1 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have he :
      (∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ ∑ i : Fin 3, spinToBit (σ u i) * spinToBit (σ v i),
          fun u v ↦ by simp [mul_comm]⟩ e) =
        (1 / 4 : ℝ) * (∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ ∑ i : Fin 3, σ u i * σ v i, fun u v ↦ by simp [mul_comm]⟩ e) +
        (1 / 4 : ℝ) * (∑ v : V, ∑ i : Fin 3, (G.degree v : ℝ) * σ v i) +
        (3 / 4 : ℝ) * (G.edgeFinset.card : ℝ) := by
    have hLift : ∀ u v : V,
        (∑ i : Fin 3, spinToBit (σ u i) * spinToBit (σ v i)) =
          (1 / 4 : ℝ) * (∑ i : Fin 3, σ u i * σ v i) +
            (1 / 4 : ℝ) * ((∑ i : Fin 3, σ u i) + (∑ i : Fin 3, σ v i)) + (3 / 4 : ℝ) := by
      intro u v
      simp only [Fin.sum_univ_three, spinToBit_def]
      ring
    have hsum :
        (∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ ∑ i : Fin 3, spinToBit (σ u i) * spinToBit (σ v i),
            fun u v ↦ by simp [mul_comm]⟩ e) =
          (1 / 4 : ℝ) * (∑ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v ↦ ∑ i : Fin 3, σ u i * σ v i, fun u v ↦ by simp [mul_comm]⟩ e) +
          (1 / 4 : ℝ) * (∑ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v ↦ (∑ i : Fin 3, σ u i) + (∑ i : Fin 3, σ v i),
              fun u v ↦ add_comm _ _⟩ e) +
          (3 / 4 : ℝ) * (G.edgeFinset.card : ℝ) := by
      have hcongr :
          (∑ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v ↦ ∑ i : Fin 3, spinToBit (σ u i) * spinToBit (σ v i),
              fun u v ↦ by simp [mul_comm]⟩ e) =
            ∑ e ∈ G.edgeFinset,
              ((1 / 4 : ℝ) * Sym2.lift
                ⟨fun u v ↦ ∑ i : Fin 3, σ u i * σ v i, fun u v ↦ by simp [mul_comm]⟩ e +
               (1 / 4 : ℝ) * Sym2.lift
                ⟨fun u v ↦ (∑ i : Fin 3, σ u i) + (∑ i : Fin 3, σ v i),
                  fun u v ↦ add_comm _ _⟩ e + (3 / 4 : ℝ)) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v => exact hLift u v
      rw [hcongr]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum, sum_edgeFinset_endpoints]
    simp_rw [Finset.mul_sum]
  rw [hv, he]
  have hlin :
      (∑ v : V, ∑ i : Fin 3, (A / 2 + B / 4 * (G.degree v : ℝ)) * σ v i) =
        (A / 2) * (∑ v : V, ∑ i : Fin 3, σ v i) +
          (B / 4) * (∑ v : V, ∑ i : Fin 3, (G.degree v : ℝ) * σ v i) := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  rw [hlin]
  ring

/-- Exact evaluation of the higher-order Ising Hamiltonian on any valid color assignment
`c : V → Fin 3` and polarity assignment `b : V → Bool` (Section 2.2):
$$\mathcal{H}_{\text{HO}} = -2 A |V| + 6 B |E| - 8 B \cdot \mathrm{cut}_3(G, c).$$ -/
theorem hoEnergy_valid_eq (G : SimpleGraph V) [DecidableRel G.Adj] (A B : ℝ)
    (c : V → Fin 3) (b : V → Bool) :
    hoEnergy G A B (fun v ↦ hoValidTriplet (c v) (b v)) =
      -2 * A * (Fintype.card V : ℝ) + 6 * B * (G.edgeFinset.card : ℝ) -
        8 * B * ((multiCutEdges G c).card : ℝ) := by
  simp only [hoEnergy, offDiagPairSum_hoValidTriplet, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hedge :
      (∑ e ∈ G.edgeFinset, Sym2.lift
        ⟨fun u v ↦ hoEdgePairSum (hoValidTriplet (c u) (b u)) (hoValidTriplet (c v) (b v)),
          fun u v ↦ hoEdgePairSum_symm _ _⟩ e) =
        6 * (G.edgeFinset.card : ℝ) - 8 * ((multiCutEdges G c).card : ℝ) := by
    have hsplit :
        (∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ hoEdgePairSum (hoValidTriplet (c u) (b u)) (hoValidTriplet (c v) (b v)),
            fun u v ↦ hoEdgePairSum_symm _ _⟩ e) =
          (∑ e ∈ G.edgeFinset with crossesCutBool c e, (-2 : ℝ)) +
            (∑ e ∈ G.edgeFinset with ¬ crossesCutBool c e, (6 : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not G.edgeFinset
        (fun e ↦ crossesCutBool c e = true)]
      congr 1
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.lift_mk, crossesCutBool_mk, decide_eq_true_eq] at he ⊢
          exact hoEdgePairSum_hoValid_ne he.2 (b u) (b v)
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.lift_mk, crossesCutBool_mk, decide_eq_true_eq,
            not_not] at he ⊢
          rw [he.2]
          exact hoEdgePairSum_hoValid_same (b u) (b v)
    have hcard_sum :
        (G.edgeFinset.filter (fun e ↦ crossesCutBool c e = true)).card +
          (G.edgeFinset.filter (fun e ↦ ¬ crossesCutBool c e = true)).card =
          G.edgeFinset.card :=
      Finset.card_filter_add_card_filter_not (p := fun e ↦ crossesCutBool c e = true)
    have hcut_eq :
        G.edgeFinset.filter (fun e ↦ crossesCutBool c e = true) =
          multiCutEdges G c := by
      ext e; simp [multiCutEdges_def]
    rw [hsplit, hcut_eq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcard_real :
        ((multiCutEdges G c).card : ℝ) +
          ((G.edgeFinset.filter (fun e ↦ ¬ crossesCutBool c e = true)).card : ℝ) =
          (G.edgeFinset.card : ℝ) := by
      exact_mod_cast (hcut_eq ▸ hcard_sum)
    linarith
  rw [hedge]
  ring

/-- Among valid higher-order spin configurations, minimizing $\mathcal{H}_{\text{HO}}$ for `B > 0`
is equivalent to maximizing the 3-cut size `(multiCutEdges G c).card` (Section 2.2). -/
theorem hoEnergy_valid_le_iff (G : SimpleGraph V) [DecidableRel G.Adj] (A : ℝ) {B : ℝ}
    (hB : 0 < B) (c₁ c₂ : V → Fin 3) (b₁ b₂ : V → Bool) :
    hoEnergy G A B (fun v ↦ hoValidTriplet (c₁ v) (b₁ v)) ≤
      hoEnergy G A B (fun v ↦ hoValidTriplet (c₂ v) (b₂ v)) ↔
      (multiCutEdges G c₂).card ≤ (multiCutEdges G c₁).card := by
  rw [hoEnergy_valid_eq, hoEnergy_valid_eq]
  constructor
  · intro h
    have hmul : 8 * B * ((multiCutEdges G c₂).card : ℝ) ≤
        8 * B * ((multiCutEdges G c₁).card : ℝ) := by linarith
    have h8B : 0 < 8 * B := by linarith
    have hcast : ((multiCutEdges G c₂).card : ℝ) ≤ ((multiCutEdges G c₁).card : ℝ) :=
      le_of_mul_le_mul_left hmul h8B
    exact_mod_cast hcast
  · intro h
    have hcast : ((multiCutEdges G c₂).card : ℝ) ≤ ((multiCutEdges G c₁).card : ℝ) := by
      exact_mod_cast h
    have h8B : 0 ≤ 8 * B := by linarith
    nlinarith

/-- Global ground-state validity of $\mathcal{H}_{\text{HO}}$: when `A > 0`, `B > 0`, and
`A > B * |E|` (so the vertex stabilizer dominates the worst-case edge range), any invalid discrete
spin configuration has strictly higher energy than a valid Max-3-Cut configuration. -/
theorem hoEnergy_valid_lt_of_not_isHoValidConfig (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : ℝ} (hB : 0 < B) (hAB : B * (G.edgeFinset.card : ℝ) < A)
    {σ : V → Fin 3 → ℝ} (hσ : IsSpinConfig σ) (hinv : ¬ IsHoValidConfig σ)
    (c : V → Fin 3) (b : V → Bool) :
    hoEnergy G A B (fun v ↦ hoValidTriplet (c v) (b v)) < hoEnergy G A B σ := by
  classical
  rw [hoEnergy_valid_eq]
  simp only [IsHoValidConfig, not_forall] at hinv
  rcases hinv with ⟨v₀, hv₀⟩
  have hoff_ge : ∀ v : V, -2 ≤ offDiagPairSum (σ v) := by
    intro v
    by_cases hv : IsHoValidTriplet (σ v)
    · rcases hv with ⟨cv, bv, hcv⟩
      rw [hcv, offDiagPairSum_hoValidTriplet]
    · have hcases := (isHoValidTriplet_iff_ne_allUp_allDown (hσ v)).not.mp hv
      push Not at hcases
      by_cases hup : σ v = allUpTriplet
      · rw [hup, offDiagPairSum_allUp]; norm_num
      · rw [hcases hup, offDiagPairSum_allDown]; norm_num
  have hv₀_eq : offDiagPairSum (σ v₀) = 6 := by
    have hcases := (isHoValidTriplet_iff_ne_allUp_allDown (hσ v₀)).not.mp hv₀
    push Not at hcases
    by_cases hup : σ v₀ = allUpTriplet
    · rw [hup, offDiagPairSum_allUp]
    · rw [hcases hup, offDiagPairSum_allDown]
  have hsum_v :
      -2 * (Fintype.card V : ℝ) + 8 ≤ ∑ v : V, offDiagPairSum (σ v) := by
    have hdecomp :
        (∑ v : V, offDiagPairSum (σ v)) =
          offDiagPairSum (σ v₀) + ∑ v ∈ Finset.univ.erase v₀, offDiagPairSum (σ v) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)).symm
    have hrest :
        ∑ v ∈ Finset.univ.erase v₀, (-2 : ℝ) ≤
          ∑ v ∈ Finset.univ.erase v₀, offDiagPairSum (σ v) :=
      Finset.sum_le_sum fun v _ ↦ hoff_ge v
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
      nsmul_eq_mul] at hrest
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    rw [Nat.cast_sub hpos, Nat.cast_one] at hrest
    linarith
  have hsum_e :
      -2 * (G.edgeFinset.card : ℝ) ≤
        ∑ e ∈ G.edgeFinset, Sym2.lift
          ⟨fun u v ↦ hoEdgePairSum (σ u) (σ v), fun u v ↦ hoEdgePairSum_symm (σ u) (σ v)⟩ e := by
    have hle :
        ∑ _e ∈ G.edgeFinset, (-2 : ℝ) ≤
          ∑ e ∈ G.edgeFinset, Sym2.lift
            ⟨fun u v ↦ hoEdgePairSum (σ u) (σ v), fun u v ↦ hoEdgePairSum_symm (σ u) (σ v)⟩ e := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v => exact hoEdgePairSum_ge_neg_two (hσ u) (hσ v)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    linarith
  have hA : 0 < A := by
    have h0 : 0 ≤ B * (G.edgeFinset.card : ℝ) := by positivity
    linarith
  have hcut_nonneg : 0 ≤ ((multiCutEdges G c).card : ℝ) := Nat.cast_nonneg _
  simp only [hoEnergy]
  nlinarith

end Hamiltonians

end Papers.arxiv_2508_00565
