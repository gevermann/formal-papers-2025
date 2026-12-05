module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aurora Hiveley, "Experimenting with Permutation Wordle", arXiv:2506.23452,
https://arxiv.org/abs/2506.23452 (published in Journal of Integer Sequences, Vol. 29 (2026),
Article 26.1.7). Original paper copyright (c) 2025 Aurora Hiveley, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Permutation Wordle: Strategies, Dynamics, and Generating Polynomials

Core definitions and game dynamics for Permutation Wordle from Aurora Hiveley, *Experimenting with
Permutation Wordle* (`main.tex`, `arXiv:2506.23452`), including
correct/incorrect index sets, deranged/cyclic/inductive strategies, round transitions, first-hit
stratification, generating polynomials, and the cyclic-predecessor characterization of `ρ = 2`.

## Main declarations

- `correctPositions`, `incorrectPositions`, `card_incorrectPositions_ne_one`,
  `correctPositions_one_eq_empty_iff_mem_derangements`: position finsets and derangements.
- `Strategy`, `Strategy.IsDeranged`, `Strategy.IsCyclic`, `Strategy.IsInductive`, `cyclicShift`,
  `cyclicShiftLeft`, `Strategy.ofTop`, `Strategy.IsCyclic.isDeranged`,
  `Strategy.IsCyclic.component_sq_ne_self`: strategy families and predicates.
- `Strategy.stepBy`, `Strategy.step`, `Strategy.iterGuess`, `Strategy.guess`, `Strategy.correctSet`,
  `Strategy.incorrectSet`, `Strategy.WinsIn`, `Strategy.FirstHitAt`, `Strategy.winningCount`,
  `Strategy.firstHitWinCount`, `Strategy.genPoly`, `Strategy.coeff_genPoly_eq_winningCount`,
  `Strategy.winningCount_three_eq_sum_firstHitWinCount`: game dynamics and generating polynomial.
- `cyclePred`, `firstHitWinCount_two_eq_card_legal`: cyclic predecessor inside a subset and exact
  subset-count formula for `firstHitWinCount 2` under inductive strategies.

## Source correspondence (`main.tex`)

- `\label{sec:not}`, `\label{sub: inductive}`: `correctPositions`, `incorrectPositions`,
  `Strategy`, `cyclicShift`, `cyclicShiftLeft`, `Strategy.ofTop`, `Strategy.IsDeranged`,
  `Strategy.IsCyclic`, `Strategy.IsInductive`, `Strategy.step`, `Strategy.guess`.
- `\label{sec:gf}`: `Strategy.WinsIn`, `Strategy.winningCount`, `Strategy.genPoly`,
  `Strategy.coeff_genPoly_eq_winningCount`.
- `\label{sub:cubic}`, `\label{sub:worstcubic}`: `Strategy.FirstHitAt`, `Strategy.firstHitWinCount`,
  `Strategy.winningCount_three_eq_sum_firstHitWinCount`, `cyclePred`,
  `firstHitWinCount_two_eq_card_legal`.
-/

@[expose] public section

namespace Papers.arxiv_2506_23452

/-! ### Correct and incorrect positions -/

section Positions

/-- The finset of positions in `Fin n` where `guess` and `secret` agree. -/
def correctPositions {n : ℕ} (guess secret : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ guess i = secret i

/-- The finset of positions in `Fin n` where `guess` and `secret` disagree. -/
def incorrectPositions {n : ℕ} (guess secret : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ guess i ≠ secret i

theorem correctPositions_def {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    correctPositions guess secret = Finset.univ.filter fun i ↦ guess i = secret i := rfl

theorem incorrectPositions_def {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    incorrectPositions guess secret = Finset.univ.filter fun i ↦ guess i ≠ secret i := rfl

@[simp, grind =] theorem mem_correctPositions_iff {n : ℕ} {guess secret : Equiv.Perm (Fin n)}
    {i : Fin n} : i ∈ correctPositions guess secret ↔ guess i = secret i := by
  simp [correctPositions_def]

@[simp, grind =] theorem mem_incorrectPositions_iff {n : ℕ} {guess secret : Equiv.Perm (Fin n)}
    {i : Fin n} : i ∈ incorrectPositions guess secret ↔ guess i ≠ secret i := by
  simp [incorrectPositions_def]

/-- The incorrect positions are the complement of the correct positions. -/
theorem incorrectPositions_eq_compl_correctPositions {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    incorrectPositions guess secret = (correctPositions guess secret)ᶜ := by ext i; simp

/-- The correct positions are the complement of the incorrect positions. -/
theorem correctPositions_eq_compl_incorrectPositions {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    correctPositions guess secret = (incorrectPositions guess secret)ᶜ := by ext i; simp

/-- Correct and incorrect positions are disjoint. -/
theorem disjoint_correctPositions_incorrectPositions {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    Disjoint (correctPositions guess secret) (incorrectPositions guess secret) := by
  rw [incorrectPositions_eq_compl_correctPositions]; exact disjoint_compl_right

/-- Correct and incorrect positions partition `Finset.univ`. -/
theorem correctPositions_union_incorrectPositions {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    correctPositions guess secret ∪ incorrectPositions guess secret = Finset.univ := by
  rw [incorrectPositions_eq_compl_correctPositions, Finset.union_compl]

/-- The numbers of correct and incorrect positions sum to `n`. -/
theorem card_correctPositions_add_card_incorrectPositions {n : ℕ}
    (guess secret : Equiv.Perm (Fin n)) :
    (correctPositions guess secret).card + (incorrectPositions guess secret).card = n := by
  rw [incorrectPositions_eq_compl_correctPositions, Finset.card_add_card_compl, Fintype.card_fin]

/-- Every position is correct if and only if `guess = secret`. -/
theorem correctPositions_eq_univ_iff {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    correctPositions guess secret = Finset.univ ↔ guess = secret := by
  rw [Finset.eq_univ_iff_forall, Equiv.ext_iff]; simp

/-- No position is incorrect if and only if `guess = secret`. -/
theorem incorrectPositions_eq_empty_iff {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    incorrectPositions guess secret = ∅ ↔ guess = secret := by
  rw [incorrectPositions_eq_compl_correctPositions, Finset.compl_eq_empty_iff,
    correctPositions_eq_univ_iff]

/-- Two permutations on `Fin n` cannot disagree at exactly one index. -/
theorem card_incorrectPositions_ne_one {n : ℕ} (guess secret : Equiv.Perm (Fin n)) :
    (incorrectPositions guess secret).card ≠ 1 := by
  have hsupp : incorrectPositions guess secret = (secret⁻¹ * guess).support := by
    ext i; rw [mem_incorrectPositions_iff, Equiv.Perm.mem_support, Equiv.Perm.mul_apply,
      ne_eq, ne_eq, not_iff_not, Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  rw [hsupp]; exact Equiv.Perm.card_support_ne_one (secret⁻¹ * guess)

/-- The correct positions of `1` against `secret` are the fixed points of `secret`. -/
theorem correctPositions_one_eq_fixedPointFinset {n : ℕ} (secret : Equiv.Perm (Fin n)) :
    correctPositions (1 : Equiv.Perm (Fin n)) secret = secret.fixedPointFinset := by
  ext i
  rw [mem_correctPositions_iff, Equiv.Perm.mem_fixedPointFinset_iff, Equiv.Perm.one_apply, eq_comm]

/-- `correctPositions 1 secret = ∅` if and only if `secret` is a derangement of `Fin n`. -/
theorem correctPositions_one_eq_empty_iff_mem_derangements {n : ℕ} (secret : Equiv.Perm (Fin n)) :
    correctPositions (1 : Equiv.Perm (Fin n)) secret = ∅ ↔ secret ∈ derangements (Fin n) := by
  rw [correctPositions_one_eq_fixedPointFinset,
    Equiv.Perm.mem_derangements_iff_fixedPointFinset_eq_empty]

/-- `incorrectPositions 1 secret = Finset.univ` if and only if `secret` is a derangement. -/
theorem incorrectPositions_one_eq_univ_iff_mem_derangements {n : ℕ} (secret : Equiv.Perm (Fin n)) :
    incorrectPositions (1 : Equiv.Perm (Fin n)) secret = Finset.univ ↔
      secret ∈ derangements (Fin n) := by
  rw [incorrectPositions_eq_compl_correctPositions, Finset.compl_eq_univ_iff,
    correctPositions_one_eq_empty_iff_mem_derangements]

end Positions

/-! ### Strategies and predicates -/

section Strategies

/-- A Permutation Wordle strategy of length `n`, assigning to each number `k` (`1 ≤ k ≤ n`) of
remaining incorrect positions a permutation on `Fin k`. -/
@[ext]
structure Strategy (n : ℕ) where
  /-- The component permutation used when `k` positions (`1 ≤ k ≤ n`) are incorrect. -/
  component : ∀ k : ℕ, 1 ≤ k → k ≤ n → Equiv.Perm (Fin k)

namespace Strategy

/-- A strategy `S` is deranged if every component `S[k]` with `2 ≤ k ≤ n` is a derangement. -/
def IsDeranged {n : ℕ} (S : Strategy n) : Prop :=
  ∀ k (hk1 : 2 ≤ k) (hkn : k ≤ n), S.component k (by omega) hkn ∈ derangements (Fin k)

theorem isDeranged_iff {n : ℕ} (S : Strategy n) : S.IsDeranged ↔
    ∀ k (hk1 : 2 ≤ k) (hkn : k ≤ n), S.component k (by omega) hkn ∈ derangements (Fin k) :=
  Iff.rfl

/-- A strategy `S` is cyclic if every component `S[k]` with `2 ≤ k ≤ n` is a full `k`-cycle. -/
def IsCyclic {n : ℕ} (S : Strategy n) : Prop :=
  ∀ k (hk1 : 2 ≤ k) (hkn : k ≤ n),
    (S.component k (by omega) hkn).IsCycle ∧ (S.component k (by omega) hkn).support = Finset.univ

theorem isCyclic_iff {n : ℕ} (S : Strategy n) : S.IsCyclic ↔ ∀ k (hk1 : 2 ≤ k) (hkn : k ≤ n),
    (S.component k (by omega) hkn).IsCycle ∧ (S.component k (by omega) hkn).support = Finset.univ :=
  Iff.rfl

/-- Every cyclic strategy is deranged. -/
theorem IsCyclic.isDeranged {n : ℕ} {S : Strategy n} (hS : S.IsCyclic) : S.IsDeranged :=
  fun k hk1 hkn ↦ Equiv.Perm.mem_derangements_iff_support_eq_univ.mpr (hS k hk1 hkn).2

/-- In a cyclic strategy, no component of size `k ≥ 3` sends an element to itself in two steps. -/
theorem IsCyclic.component_sq_ne_self {n : ℕ} {S : Strategy n} (hS : S.IsCyclic)
    {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (x : Fin k) :
    S.component k (by omega) hkn (S.component k (by omega) hkn x) ≠ x := by
  obtain ⟨hcyc, hsupp⟩ := hS k (by omega) hkn
  set s := S.component k (by omega) hkn
  have hx : s x ≠ x := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)
  intro hsq
  have hcard : s.support.card = 2 := by
    rw [hcyc.eq_swap_of_apply_apply_eq_self hx hsq, Equiv.Perm.card_support_swap hx.symm]
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at hcard; omega

end Strategy

/-- The standard rightward cyclic shift strategy (`CS`), with `k`-th component `finRotate k`. -/
def cyclicShift (n : ℕ) : Strategy n where component k _ _ := finRotate k

/-- The leftward top-level cyclic shift strategy (`CSL`), shifting left at size `n` and right for
all smaller sizes `k < n`. -/
def cyclicShiftLeft (n : ℕ) : Strategy n where
  component k _ _ := if k = n then (finRotate k)⁻¹ else finRotate k

/-- The inductive strategy agreeing with `cyclicShift` below `n` and having prescribed top
component `σ` on `Fin n`. -/
def Strategy.ofTop {n : ℕ} (σ : Equiv.Perm (Fin n)) : Strategy n where
  component k _ _ := if h : k = n then h ▸ σ else finRotate k

/-- A strategy `S` is inductive if it is cyclic and agrees with `finRotate k` for `1 ≤ k < n`. -/
def Strategy.IsInductive {n : ℕ} (S : Strategy n) : Prop :=
  S.IsCyclic ∧ ∀ k (hk1 : 1 ≤ k) (hkn : k < n), S.component k hk1 (by omega) = finRotate k

@[simp] theorem cyclicShift_component {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (cyclicShift n).component k hk1 hkn = finRotate k := rfl

@[simp] theorem cyclicShiftLeft_component_self {n : ℕ} (hn : 1 ≤ n) :
    (cyclicShiftLeft n).component n hn le_rfl = (finRotate n)⁻¹ := ite_eq_left rfl

@[simp] theorem cyclicShiftLeft_component_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (cyclicShiftLeft n).component k hk1 (le_of_lt hkn) = finRotate k := ite_eq_right (ne_of_lt hkn)

namespace Strategy

@[simp] theorem ofTop_component_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    (ofTop σ).component n hn le_rfl = σ := dite_eq_left rfl

@[simp] theorem ofTop_component_lt {n k : ℕ} (σ : Equiv.Perm (Fin n)) (hk1 : 1 ≤ k) (hkn : k < n) :
    (ofTop σ).component k hk1 (le_of_lt hkn) = finRotate k := dite_eq_right (ne_of_lt hkn)

theorem isInductive_iff {n : ℕ} (S : Strategy n) : S.IsInductive ↔
    S.IsCyclic ∧ ∀ k (hk1 : 1 ≤ k) (hkn : k < n), S.component k hk1 (by omega) = finRotate k :=
  Iff.rfl

end Strategy

/-- `cyclicShift n` is a cyclic strategy for every `n : ℕ`. -/
theorem cyclicShift_isCyclic (n : ℕ) : (cyclicShift n).IsCyclic := by
  intro k hk1 _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  exact ⟨isCycle_finRotate, support_finRotate⟩

/-- `cyclicShift n` is an inductive strategy for every `n : ℕ`. -/
theorem cyclicShift_isInductive (n : ℕ) : (cyclicShift n).IsInductive :=
  ⟨cyclicShift_isCyclic n, fun _ _ _ ↦ rfl⟩

/-- `cyclicShiftLeft n` is a cyclic strategy for every `n : ℕ`. -/
theorem cyclicShiftLeft_isCyclic (n : ℕ) : (cyclicShiftLeft n).IsCyclic := by
  intro k hk1 hkn
  by_cases h : k = n
  · subst h; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [cyclicShiftLeft_component_self, Equiv.Perm.isCycle_inv, Equiv.Perm.support_inv]
    exact ⟨isCycle_finRotate, support_finRotate⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [cyclicShiftLeft_component_lt (by omega) (lt_of_le_of_ne hkn h)]
    exact ⟨isCycle_finRotate, support_finRotate⟩

/-- `cyclicShiftLeft n` is an inductive strategy for every `n : ℕ`. -/
theorem cyclicShiftLeft_isInductive (n : ℕ) : (cyclicShiftLeft n).IsInductive :=
  ⟨cyclicShiftLeft_isCyclic n, fun _ hk1 hkn ↦ cyclicShiftLeft_component_lt hk1 hkn⟩

namespace Strategy

/-- For `2 ≤ n`, `Strategy.ofTop σ` is inductive iff `σ` is a full cycle on `Fin n`. -/
theorem ofTop_isInductive_iff {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (ofTop σ).IsInductive ↔ σ.IsCycle ∧ σ.support = Finset.univ := by
  refine ⟨fun h ↦ by simpa [ofTop_component_self] using h.1 n hn le_rfl, fun ⟨hc, hs⟩ ↦ ?_⟩
  refine ⟨fun k hk1 hkn ↦ ?_, fun k hk1 hkn ↦ ofTop_component_lt σ hk1 hkn⟩
  by_cases h : k = n
  · subst h; rw [ofTop_component_self]; exact ⟨hc, hs⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [ofTop_component_lt σ (by omega) (lt_of_le_of_ne hkn h)]
    exact ⟨isCycle_finRotate, support_finRotate⟩

/-- An inductive strategy whose top component equals `finRotate n` equals `cyclicShift n`. -/
theorem eq_cyclicShift_of_isInductive_of_component_eq {n : ℕ} (S : Strategy n)
    (hS : S.IsInductive) (hn : 1 ≤ n) (htop : S.component n hn le_rfl = finRotate n) :
    S = cyclicShift n := by
  ext k hk1 hkn i
  by_cases h : k = n
  · subst h; rw [htop, cyclicShift_component]
  · rw [hS.2 k hk1 (lt_of_le_of_ne hkn h), cyclicShift_component]

/-- An inductive strategy whose top component equals `(finRotate n)⁻¹` equals
`cyclicShiftLeft n`. -/
theorem eq_cyclicShiftLeft_of_isInductive_of_component_eq {n : ℕ} (S : Strategy n)
    (hS : S.IsInductive) (hn : 1 ≤ n) (htop : S.component n hn le_rfl = (finRotate n)⁻¹) :
    S = cyclicShiftLeft n := by
  ext k hk1 hkn i
  by_cases h : k = n
  · subst h; rw [htop, cyclicShiftLeft_component_self]
  · rw [hS.2 k hk1 (lt_of_le_of_ne hkn h), cyclicShiftLeft_component_lt hk1 (lt_of_le_of_ne hkn h)]

end Strategy

end Strategies

/-! ### Game dynamics and generating polynomial -/

namespace Strategy

section Dynamics

/-- Update `guess` by fixing positions outside `I` and permuting the entries at `I` via
`S[|I|]`. -/
noncomputable def stepBy {n : ℕ} (S : Strategy n)
    (I : Finset (Fin n)) (guess : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if h : 1 ≤ I.card then
    guess * ((S.component I.card h ((Finset.card_le_univ I).trans_eq
      (Fintype.card_fin n))).extendDomain (I.orderIsoOfFin rfl).toEquiv)⁻¹
  else guess

/-- One round of Permutation Wordle: given `secret` and current `guess`, lock in all correct
positions and permute the incorrect positions according to `S[|I|]`. -/
noncomputable def step {n : ℕ} (S : Strategy n)
    (secret guess : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let I := incorrectPositions guess secret
  if h : 1 ≤ I.card then
    guess * ((S.component I.card h
      ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n))).extendDomain
        (I.orderIsoOfFin rfl).toEquiv)⁻¹
  else guess

theorem step_eq_stepBy {n : ℕ} (S : Strategy n) (secret guess : Equiv.Perm (Fin n)) :
    S.step secret guess = S.stepBy (incorrectPositions guess secret) guess := rfl

@[simp] theorem stepBy_empty {n : ℕ} (S : Strategy n) (guess : Equiv.Perm (Fin n)) :
    S.stepBy ∅ guess = guess := by
  rw [stepBy, dite_eq_right (by simp)]

theorem stepBy_eq_self_of_not_one_le_card {n : ℕ} (S : Strategy n) (I : Finset (Fin n))
    (guess : Equiv.Perm (Fin n)) (hI : ¬ 1 ≤ I.card) : S.stepBy I guess = guess := by
  rw [stepBy, dite_eq_right hI]

theorem stepBy_apply_of_notMem {n : ℕ} (S : Strategy n) (I : Finset (Fin n))
    (guess : Equiv.Perm (Fin n)) {i : Fin n} (hi : i ∉ I) : S.stepBy I guess i = guess i := by
  rw [stepBy]; split_ifs with h
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.Perm.extendDomain_symm,
      Equiv.Perm.extendDomain_apply_not_subtype _ _ hi]
  · rfl

theorem stepBy_apply_orderIsoOfFin {n : ℕ} (S : Strategy n) (I : Finset (Fin n))
    (guess : Equiv.Perm (Fin n)) (h : 1 ≤ I.card) (j : Fin I.card) :
    S.stepBy I guess (I.orderIsoOfFin rfl j) =
      guess (I.orderIsoOfFin rfl
        ((S.component I.card h ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n)))⁻¹ j)) := by
  rw [stepBy, dite_eq_left h, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.Perm.extendDomain_symm]
  change guess ((Equiv.Perm.extendDomain
    (S.component I.card h ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n)))⁻¹
    (I.orderIsoOfFin rfl).toEquiv) ((I.orderIsoOfFin rfl).toEquiv j)) = _
  rw [Equiv.Perm.extendDomain_apply_image]; rfl

/-- Elements outside `incorrectPositions guess secret` are fixed by a step. -/
theorem step_apply_of_notMem_incorrectPositions {n : ℕ} (S : Strategy n)
    {secret guess : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i ∉ incorrectPositions guess secret) : S.step secret guess i = guess i :=
  S.stepBy_apply_of_notMem (incorrectPositions guess secret) guess hi

/-- Correct positions remain unchanged after a step. -/
theorem step_apply_of_mem_correctPositions {n : ℕ} (S : Strategy n)
    {secret guess : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i ∈ correctPositions guess secret) : S.step secret guess i = guess i :=
  S.step_apply_of_notMem_incorrectPositions (by
    rwa [incorrectPositions_eq_compl_correctPositions, Finset.mem_compl, not_not])

/-- Action of `S.step` on the `j`-th incorrect position in order. -/
theorem step_apply_orderIsoOfFin {n : ℕ} (S : Strategy n)
    (secret guess : Equiv.Perm (Fin n)) (h : 1 ≤ (incorrectPositions guess secret).card)
    (j : Fin (incorrectPositions guess secret).card) :
    S.step secret guess ((incorrectPositions guess secret).orderIsoOfFin rfl j) =
      guess ((incorrectPositions guess secret).orderIsoOfFin rfl
        ((S.component (incorrectPositions guess secret).card h
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))⁻¹ j)) :=
  S.stepBy_apply_orderIsoOfFin (incorrectPositions guess secret) guess h j

/-- Applying `S.step` to the `S[|I|] j`-th incorrect position yields `guess (e j)`. -/
theorem step_apply_orderIsoOfFin_apply {n : ℕ} (S : Strategy n)
    (secret guess : Equiv.Perm (Fin n)) (h : 1 ≤ (incorrectPositions guess secret).card)
    (j : Fin (incorrectPositions guess secret).card) :
    S.step secret guess ((incorrectPositions guess secret).orderIsoOfFin rfl
      (S.component (incorrectPositions guess secret).card h
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) j)) =
      guess ((incorrectPositions guess secret).orderIsoOfFin rfl j) := by
  rw [step_apply_orderIsoOfFin S secret guess h]; simp

end Dynamics

end Strategy

/-- Correct positions are monotone under a single strategy step. -/
theorem correctPositions_subset_step {n : ℕ} (S : Strategy n) (secret guess : Equiv.Perm (Fin n)) :
    correctPositions guess secret ⊆ correctPositions (S.step secret guess) secret := fun i hi ↦ by
  rw [mem_correctPositions_iff] at hi ⊢
  rw [S.step_apply_of_mem_correctPositions (mem_correctPositions_iff.mpr hi), hi]

/-- Incorrect positions are antitone under a single strategy step. -/
theorem incorrectPositions_step_subset {n : ℕ} (S : Strategy n)
    (secret guess : Equiv.Perm (Fin n)) :
    incorrectPositions (S.step secret guess) secret ⊆ incorrectPositions guess secret := by
  rw [incorrectPositions_eq_compl_correctPositions, incorrectPositions_eq_compl_correctPositions]
  exact Finset.compl_subset_compl.mpr (correctPositions_subset_step S secret guess)

namespace Strategy

section IteratedGuesses

/-- Once `guess = secret`, `S.step` fixes `secret`. -/
@[simp] theorem step_eq_self_of_eq {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.step secret secret = secret := by
  rw [step]
  have h0 : (incorrectPositions secret secret).card = 0 := by
    rw [Finset.card_eq_zero, incorrectPositions_eq_empty_iff]
  rw [dite_eq_right (by omega)]

/-- `S.step` depends only on `S[|I|]` at the current set of incorrect positions. -/
theorem step_eq_of_component_eq {n : ℕ} {S₁ S₂ : Strategy n} {secret guess : Equiv.Perm (Fin n)}
    (hcomp : ∀ h : 1 ≤ (incorrectPositions guess secret).card,
      S₁.component (incorrectPositions guess secret).card h
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) =
      S₂.component (incorrectPositions guess secret).card h
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))) :
    S₁.step secret guess = S₂.step secret guess := by
  rw [step, step]; split_ifs with h <;> simp_all

theorem stepBy_ne_self_of_isDeranged {n : ℕ} {S : Strategy n} (hS : S.IsDeranged)
    {I : Finset (Fin n)} (hI : I.card ≠ 1) (guess : Equiv.Perm (Fin n)) {i : Fin n}
    (hi : i ∈ I) : S.stepBy I guess i ≠ guess i := by
  have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i, hi⟩
  have h2 : 2 ≤ I.card := by omega
  let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
  let j : Fin I.card := e.symm ⟨i, hi⟩
  have hij : (e j : Fin n) = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
  rw [← hij, stepBy_apply_orderIsoOfFin S I guess h1 j]
  intro heq
  have hder : (S.component I.card h1
      ((Finset.card_le_univ I).trans_eq (Fintype.card_fin n)))⁻¹ ∈ derangements (Fin I.card) :=
    (Equiv.Perm.inv_mem_derangements_iff _).mpr (hS I.card h2 _)
  exact hder j (e.injective (Subtype.ext (guess.injective heq)))

/-- Under a deranged strategy, `S.stepBy I guess` disagrees with `guess` precisely on `I`
whenever `I.card ≠ 1`. -/
theorem incorrectPositions_stepBy {n : ℕ} {S : Strategy n} (hS : S.IsDeranged)
    {I : Finset (Fin n)} (hI : I.card ≠ 1) (guess : Equiv.Perm (Fin n)) :
    incorrectPositions guess (S.stepBy I guess) = I := by
  ext i
  rw [mem_incorrectPositions_iff]
  by_cases hi : i ∈ I
  · exact iff_of_true (S.stepBy_ne_self_of_isDeranged hS hI guess hi).symm hi
  · exact iff_of_false (not_not.mpr (S.stepBy_apply_of_notMem I guess hi).symm) hi

/-- Under a deranged strategy, `S.stepBy I guess` agrees with `guess` precisely on `Iᶜ`
whenever `I.card ≠ 1`. -/
theorem correctPositions_stepBy {n : ℕ} {S : Strategy n} (hS : S.IsDeranged)
    {I : Finset (Fin n)} (hI : I.card ≠ 1) (guess : Equiv.Perm (Fin n)) :
    correctPositions guess (S.stepBy I guess) = Iᶜ := by
  rw [correctPositions_eq_compl_incorrectPositions, S.incorrectPositions_stepBy hS hI guess]

/-- Under a deranged strategy, every incorrect position changes value on the next step. -/
theorem step_ne_self_of_isDeranged {n : ℕ} (S : Strategy n) (hS : S.IsDeranged)
    {secret guess : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i ∈ incorrectPositions guess secret) : S.step secret guess i ≠ guess i :=
  stepBy_ne_self_of_isDeranged hS (card_incorrectPositions_ne_one guess secret) guess hi

/-- Zero-indexed iterated guess sequence starting at the identity permutation `1`. -/
noncomputable def iterGuess {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | k + 1 => S.step secret (S.iterGuess secret k)

@[simp] theorem iterGuess_zero {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.iterGuess secret 0 = 1 := rfl

@[simp] theorem iterGuess_succ {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (k : ℕ) :
    S.iterGuess secret (k + 1) = S.step secret (S.iterGuess secret k) := rfl

/-- The `r`-th guess `γ_r` (with `γ₁ = 1`) generated by strategy `S` against `secret`. -/
noncomputable def guess {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    Equiv.Perm (Fin n) := S.iterGuess secret (r - 1)

theorem guess_def {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.guess secret r = S.iterGuess secret (r - 1) := rfl

/-- The finset `𝒥_r` of correct positions at round `r`. -/
noncomputable def correctSet {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    Finset (Fin n) := correctPositions (S.guess secret r) secret

theorem correctSet_def {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.correctSet secret r = correctPositions (S.guess secret r) secret := rfl

@[simp, grind =] theorem mem_correctSet_iff {n : ℕ} {S : Strategy n} {secret : Equiv.Perm (Fin n)}
    {r : ℕ} {i : Fin n} : i ∈ S.correctSet secret r ↔ S.guess secret r i = secret i :=
  mem_correctPositions_iff

/-- The finset `ℐ_r` of incorrect positions at round `r`. -/
noncomputable def incorrectSet {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    Finset (Fin n) := incorrectPositions (S.guess secret r) secret

theorem incorrectSet_def {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.incorrectSet secret r = incorrectPositions (S.guess secret r) secret := rfl

@[simp, grind =] theorem mem_incorrectSet_iff {n : ℕ} {S : Strategy n}
    {secret : Equiv.Perm (Fin n)} {r : ℕ} {i : Fin n} :
    i ∈ S.incorrectSet secret r ↔ S.guess secret r i ≠ secret i := mem_incorrectPositions_iff

/-- `incorrectSet` is the complement of `correctSet`. -/
theorem incorrectSet_eq_compl_correctSet {n : ℕ} (S : Strategy n)
    (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.incorrectSet secret r = (S.correctSet secret r)ᶜ :=
  incorrectPositions_eq_compl_correctPositions _ _

/-- `correctSet` is the complement of `incorrectSet`. -/
theorem correctSet_eq_compl_incorrectSet {n : ℕ} (S : Strategy n)
    (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.correctSet secret r = (S.incorrectSet secret r)ᶜ :=
  correctPositions_eq_compl_incorrectPositions _ _

@[simp] theorem guess_one {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.guess secret 1 = 1 := rfl

/-- For `1 ≤ r`, guess `r + 1` is obtained by applying `S.step` to guess `r`. -/
theorem guess_succ {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) {r : ℕ} (hr : 1 ≤ r) :
    S.guess secret (r + 1) = S.step secret (S.guess secret r) := by
  rw [guess_def, guess_def, show r + 1 - 1 = (r - 1) + 1 by omega, iterGuess_succ]

theorem guess_two {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.guess secret 2 = S.step secret 1 := rfl

theorem guess_three {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.guess secret 3 = S.step secret (S.guess secret 2) := rfl

/-- The round-1 correct set is empty if and only if `secret` is a derangement. -/
theorem correctSet_one_eq_empty_iff_mem_derangements {n : ℕ} (S : Strategy n)
    (secret : Equiv.Perm (Fin n)) : S.correctSet secret 1 = ∅ ↔ secret ∈ derangements (Fin n) := by
  rw [correctSet_def, guess_one, correctPositions_one_eq_empty_iff_mem_derangements]

private lemma coe_orderIsoOfFin_univ_cast {n k : ℕ}
    (hk : (Finset.univ : Finset (Fin n)).card = k) (hkn : k = n) (j : Fin k) :
    ((Finset.univ.orderIsoOfFin hk j : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))}) :
      Fin n) = Fin.cast hkn j := by
  rw [Finset.coe_orderIsoOfFin_apply]
  have hfun : (Fin.cast hkn : Fin k → Fin n) = Finset.univ.orderEmbOfFin hk :=
    Finset.orderEmbOfFin_unique hk (fun _ ↦ Finset.mem_univ _) (Fin.castOrderIso hkn).strictMono
  exact (congrFun hfun j).symm

theorem stepBy_univ {n : ℕ} (S : Strategy n) (hn : 1 ≤ n) (guess : Equiv.Perm (Fin n)) :
    S.stepBy Finset.univ guess = guess * (S.component n hn le_rfl)⁻¹ := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n :=
    Finset.card_univ.trans (Fintype.card_fin n)
  have h1 : 1 ≤ (Finset.univ : Finset (Fin n)).card := hcard.symm ▸ hn
  have hcast : ∀ (k : ℕ) (hk : k = n) (hk1 : 1 ≤ k) (hkn : k ≤ n) (y : Fin k),
      Fin.cast hk ((S.component k hk1 hkn)⁻¹ y) = (S.component n hn le_rfl)⁻¹ (Fin.cast hk y) := by
    intro k hk _ _ _; subst hk; rfl
  ext x
  let x' : Fin (Finset.univ : Finset (Fin n)).card := Fin.cast hcard.symm x
  have hstep := S.stepBy_apply_orderIsoOfFin Finset.univ guess h1 x'
  rw [coe_orderIsoOfFin_univ_cast rfl hcard x', (Fin.ext rfl : Fin.cast hcard x' = x)] at hstep
  rw [hstep, coe_orderIsoOfFin_univ_cast rfl hcard, hcast _ hcard,
    (Fin.ext rfl : Fin.cast hcard x' = x)]; rfl

/-- When `1 ≤ n` and `secret` is a derangement of `Fin n`, the second guess is `(S[n])⁻¹`. -/
theorem guess_two_of_mem_derangements {n : ℕ} (S : Strategy n) (hn : 1 ≤ n)
    {secret : Equiv.Perm (Fin n)} (hsecret : secret ∈ derangements (Fin n)) :
    S.guess secret 2 = (S.component n hn le_rfl)⁻¹ := by
  rw [guess_two, step_eq_stepBy,
    (incorrectPositions_one_eq_univ_iff_mem_derangements secret).mpr hsecret,
    stepBy_univ S hn 1, one_mul]

/-- The set of correct positions grows monotonically from round `r` to `r + 1` for `1 ≤ r`. -/
theorem correctSet_subset_succ {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n))
    {r : ℕ} (hr : 1 ≤ r) : S.correctSet secret r ⊆ S.correctSet secret (r + 1) := by
  rw [correctSet_def, correctSet_def, S.guess_succ secret hr]
  exact correctPositions_subset_step S secret (S.guess secret r)

/-- For any inductive strategy `S`, if `secret ∉ derangements (Fin n)`, then `S.guess secret 2`
agrees with `(cyclicShift n).guess secret 2`. -/
theorem guess_two_eq_of_not_mem_derangements {n : ℕ} (S : Strategy n) (hS : S.IsInductive)
    {secret : Equiv.Perm (Fin n)} (hsecret : secret ∉ derangements (Fin n)) :
    S.guess secret 2 = (cyclicShift n).guess secret 2 := by
  rw [guess_two, guess_two]
  refine step_eq_of_component_eq fun h ↦ ?_
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
    ((correctPositions_one_eq_empty_iff_mem_derangements secret).not.mpr hsecret))
  have hsum := card_correctPositions_add_card_incorrectPositions 1 secret
  rw [hS.2 _ h (by omega), cyclicShift_component]

/-- For any inductive strategy `S`, if `secret ∉ derangements (Fin n)`, then `S.guess secret 3`
agrees with `(cyclicShift n).guess secret 3`. -/
theorem guess_three_eq_of_not_mem_derangements {n : ℕ} (S : Strategy n) (hS : S.IsInductive)
    {secret : Equiv.Perm (Fin n)} (hsecret : secret ∉ derangements (Fin n)) :
    S.guess secret 3 = (cyclicShift n).guess secret 3 := by
  rw [guess_three, guess_three, S.guess_two_eq_of_not_mem_derangements hS hsecret]
  refine step_eq_of_component_eq fun h ↦ ?_
  have hne : (correctPositions (1 : Equiv.Perm (Fin n)) secret).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr
      ((correctPositions_one_eq_empty_iff_mem_derangements secret).not.mpr hsecret)
  have hpos := (Finset.card_pos.mpr hne).trans_le
    (Finset.card_le_card (correctPositions_subset_step (cyclicShift n) secret 1))
  have hsum := card_correctPositions_add_card_incorrectPositions ((cyclicShift n).guess secret 2)
    secret
  rw [← guess_two] at hpos
  rw [hS.2 _ h (by omega), cyclicShift_component]

end IteratedGuesses

section WinningAndGenPoly

/-- `S.WinsIn secret r` holds if `S` first guesses `secret` exactly at round `r ≥ 1`. -/
def WinsIn {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  1 ≤ r ∧ S.guess secret r = secret ∧ ∀ t, 1 ≤ t → t < r → S.guess secret t ≠ secret

theorem winsIn_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.WinsIn secret r ↔
      1 ≤ r ∧ S.guess secret r = secret ∧ ∀ t, 1 ≤ t → t < r → S.guess secret t ≠ secret := Iff.rfl

/-- `S.FirstHitAt secret r` holds if `r ≥ 1` is the first round with a nonempty `correctSet`. -/
def FirstHitAt {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) : Prop :=
  1 ≤ r ∧ (S.correctSet secret r).Nonempty ∧ ∀ t, 1 ≤ t → t < r → S.correctSet secret t = ∅

theorem firstHitAt_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) (r : ℕ) :
    S.FirstHitAt secret r ↔
      1 ≤ r ∧ (S.correctSet secret r).Nonempty ∧ ∀ t, 1 ≤ t → t < r → S.correctSet secret t = ∅ :=
  Iff.rfl

/-- The number of permutations in `Equiv.Perm (Fin n)` solved by `S` in exactly `r` guesses. -/
noncomputable def winningCount {n : ℕ} (S : Strategy n) (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π r).card

/-- Filter-cardinality expression for `Strategy.winningCount` under any `DecidablePred`. -/
theorem winningCount_eq_card_filter {n : ℕ} (S : Strategy n) (r : ℕ)
    [DecidablePred fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π r] :
    S.winningCount r = (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π r).card := by
  classical
  rw [winningCount]; congr!

/-- The number of permutations in `Equiv.Perm (Fin n)` solved by `S` in `3` guesses whose first
correct position appears at round `i`. -/
noncomputable def firstHitWinCount {n : ℕ} (S : Strategy n) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π 3 ∧ S.FirstHitAt π i).card

/-- Filter-cardinality expression for `Strategy.firstHitWinCount` under any `DecidablePred`. -/
theorem firstHitWinCount_eq_card_filter {n : ℕ} (S : Strategy n) (i : ℕ)
    [DecidablePred fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π 3 ∧ S.FirstHitAt π i] :
    S.firstHitWinCount i =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ S.WinsIn π 3 ∧ S.FirstHitAt π i).card := by
  classical
  rw [firstHitWinCount]; congr!

/-- The generating polynomial $f_S(x) = \sum_{\pi \in \mathfrak{S}_n} x^{r_S(\pi)}$. -/
noncomputable def genPoly {n : ℕ} (S : Strategy n) : Polynomial ℕ := by
  classical
  exact ∑ π : Equiv.Perm (Fin n),
    if h : ∃ r, S.WinsIn π r then Polynomial.X ^ (Nat.find h) else 0

theorem winsIn_one_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.WinsIn secret 1 ↔ secret = 1 := by
  rw [winsIn_iff, guess_one]
  exact ⟨fun ⟨_, h1, _⟩ ↦ h1.symm, fun h ↦ ⟨le_rfl, h.symm, fun _ _ _ ↦ by omega⟩⟩

theorem winsIn_two_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.WinsIn secret 2 ↔ secret ≠ 1 ∧ S.guess secret 2 = secret := by
  rw [winsIn_iff]
  refine ⟨fun ⟨_, h2, hlt⟩ ↦ ⟨?_, h2⟩, fun ⟨hne, h2⟩ ↦ ⟨by decide, h2, fun t _ _ ↦ ?_⟩⟩
  · have hne := hlt 1 le_rfl (by decide); rw [guess_one] at hne; exact hne.symm
  · obtain rfl : t = 1 := by omega
    rw [guess_one]; exact hne.symm

theorem winsIn_three_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.WinsIn secret 3 ↔ secret ≠ 1 ∧ S.guess secret 2 ≠ secret ∧ S.guess secret 3 = secret := by
  rw [winsIn_iff]
  refine ⟨fun ⟨_, h3, hlt⟩ ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ ⟨by decide, h3, fun t _ _ ↦ ?_⟩⟩
  · have h1 := hlt 1 le_rfl (by decide); rw [guess_one] at h1
    exact ⟨h1.symm, hlt 2 (by decide) (by decide), h3⟩
  · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
    · rw [guess_one]; exact h1.symm
    · exact h2

/-- A secret permutation can win in at most one round number `r`. -/
theorem winsIn_unique {n : ℕ} {S : Strategy n} {secret : Equiv.Perm (Fin n)} {r₁ r₂ : ℕ}
    (h₁ : S.WinsIn secret r₁) (h₂ : S.WinsIn secret r₂) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 r₁ h₁.1 hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 r₂ h₂.1 hgt)

/-- The `r`-th coefficient of `S.genPoly` equals `S.winningCount r`. -/
theorem coeff_genPoly_eq_winningCount {n : ℕ} (S : Strategy n) (r : ℕ) :
    S.genPoly.coeff r = S.winningCount r := by
  classical
  rw [genPoly, winningCount_eq_card_filter, Polynomial.finsetSum_coeff, Finset.card_filter]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs with hex hwin₁ hwin₂
  · rw [Polynomial.coeff_X_pow, ite_eq_left (winsIn_unique hwin₁ (Nat.find_spec hex))]
  · rw [Polynomial.coeff_X_pow, ite_eq_right]; intro heq; exact hwin₁ (heq ▸ Nat.find_spec hex)
  · exact absurd ⟨r, hwin₂⟩ hex
  · simp

theorem firstHitAt_one_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.FirstHitAt secret 1 ↔ (S.correctSet secret 1).Nonempty := by
  rw [firstHitAt_iff]
  exact ⟨fun ⟨_, hne, _⟩ ↦ hne, fun hne ↦ ⟨le_rfl, hne, fun _ _ _ ↦ by omega⟩⟩

theorem firstHitAt_two_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.FirstHitAt secret 2 ↔ S.correctSet secret 1 = ∅ ∧ (S.correctSet secret 2).Nonempty := by
  rw [firstHitAt_iff]
  refine ⟨fun ⟨_, h2, hlt⟩ ↦ ⟨hlt 1 le_rfl (by decide), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by decide, h2, ?_⟩⟩
  intro t _ _; obtain rfl : t = 1 := by omega
  exact h1

theorem firstHitAt_three_iff {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n)) :
    S.FirstHitAt secret 3 ↔
      S.correctSet secret 1 = ∅ ∧ S.correctSet secret 2 = ∅ ∧ (S.correctSet secret 3).Nonempty := by
  rw [firstHitAt_iff]
  refine ⟨fun ⟨_, h3, hlt⟩ ↦ ⟨hlt 1 le_rfl (by decide), hlt 2 (by decide) (by decide), h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by decide, h3, fun t _ _ ↦ ?_⟩⟩
  rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> assumption

private lemma firstHitAt_disjoint {n : ℕ} (S : Strategy n) (secret : Equiv.Perm (Fin n))
    {i j : ℕ} (hij : i ≠ j) : ¬ (S.FirstHitAt secret i ∧ S.FirstHitAt secret j) := by
  rintro ⟨hi, hj⟩; rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Finset.nonempty_iff_ne_empty.mp hi.2.1 (hj.2.2 i hi.1 hlt)
  · exact hij rfl
  · exact Finset.nonempty_iff_ne_empty.mp hj.2.1 (hi.2.2 j hj.1 hgt)

/-- For `1 ≤ n`, the number of permutations won in `3` guesses decomposes by first-hit round
`i ∈ {1, 2, 3}`. -/
theorem winningCount_three_eq_sum_firstHitWinCount {n : ℕ} (S : Strategy n) (hn : 1 ≤ n) :
    S.winningCount 3 = S.firstHitWinCount 1 + S.firstHitWinCount 2 + S.firstHitWinCount 3 := by
  classical
  rw [winningCount_eq_card_filter, firstHitWinCount_eq_card_filter,
    firstHitWinCount_eq_card_filter, firstHitWinCount_eq_card_filter]
  let B (i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ S.WinsIn π 3 ∧ S.FirstHitAt π i
  have hdisj : ∀ {i j}, i ≠ j → Disjoint (B i) (B j) := fun hij ↦
    Finset.disjoint_left.mpr fun π h₁ h₂ ↦ firstHitAt_disjoint S π hij
      ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
  have hunion : (Finset.univ.filter fun π ↦ S.WinsIn π 3) = B 1 ∪ B 2 ∪ B 3 := by
    ext π; simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hW ↦ ?_, by rintro ((⟨hW, _⟩ | ⟨hW, _⟩) | ⟨hW, _⟩) <;> exact hW⟩
    have h3 : (S.correctSet π 3).Nonempty := by
      rw [correctSet_def, hW.2.1, (correctPositions_eq_univ_iff π π).mpr rfl]
      exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    by_cases hc1 : (S.correctSet π 1).Nonempty
    · exact Or.inl (Or.inl ⟨hW, (firstHitAt_one_iff S π).mpr hc1⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hc1
      by_cases hc2 : (S.correctSet π 2).Nonempty
      · exact Or.inl (Or.inr ⟨hW, (firstHitAt_two_iff S π).mpr ⟨hc1, hc2⟩⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hc2
        exact Or.inr ⟨hW, (firstHitAt_three_iff S π).mpr ⟨hc1, hc2, h3⟩⟩
  change (Finset.univ.filter fun π ↦ S.WinsIn π 3).card = (B 1).card + (B 2).card + (B 3).card
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨hdisj (by decide), hdisj (by decide)⟩), Finset.card_union_of_disjoint (hdisj (by decide))]

end WinningAndGenPoly

end Strategy

/-! ### Cyclic predecessor on a subset and characterization of `firstHitWinCount 2` -/

section CyclePred

/-- The cyclic predecessor of `y` inside a finset `I : Finset (Fin n)` (defaulting to `y` when
`y ∉ I`). -/
noncomputable def cyclePred {n : ℕ} (I : Finset (Fin n)) (y : Fin n) : Fin n :=
  if hy : y ∈ I then
    ((I.orderIsoOfFin rfl) ((finRotate I.card)⁻¹ ((I.orderIsoOfFin rfl).symm ⟨y, hy⟩)) : Fin n)
  else y

/-- For `y ∈ I`, `cyclePred I y` belongs to `I`. -/
theorem cyclePred_mem {n : ℕ} {I : Finset (Fin n)} {y : Fin n} (hy : y ∈ I) :
    cyclePred I y ∈ I := by
  rw [cyclePred, dite_eq_left hy]; exact Subtype.prop _

/-- For `2 ≤ I.card` and `y ∈ I`, `cyclePred I y ≠ y`. -/
theorem cyclePred_ne_self {n : ℕ} {I : Finset (Fin n)} (hI : 2 ≤ I.card) {y : Fin n} (hy : y ∈ I) :
    cyclePred I y ≠ y := by
  rw [cyclePred, dite_eq_left hy]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hI
  let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
  intro heq
  have hsub : e ((finRotate I.card)⁻¹ (e.symm ⟨y, hy⟩)) = ⟨y, hy⟩ := Subtype.ext heq
  have hrot : (finRotate I.card)⁻¹ (e.symm ⟨y, hy⟩) = e.symm ⟨y, hy⟩ :=
    e.injective (hsub.trans (e.apply_symm_apply ⟨y, hy⟩).symm)
  have hder : finRotate I.card ∈ derangements (Fin I.card) := by
    rw [Equiv.Perm.mem_derangements_iff_support_eq_univ]
    revert hm; generalize I.card = k; rintro rfl; exact support_finRotate
  exact ((Equiv.Perm.inv_mem_derangements_iff _).mpr hder) _ hrot

private lemma finRotate_symm_le_of_lt {k : ℕ} (hk : 2 ≤ k) {j j' : Fin k} (hlt : j' < j) :
    j' ≤ (finRotate k)⁻¹ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Equiv.Perm.inv_def, finRotate_symm_apply, Fin.le_def]
  have hne : j ≠ 0 := fun h0 ↦ by rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
  rw [Fin.val_sub_one_of_ne_zero hne]
  have := Fin.lt_def.mp hlt
  omega

private lemma finRotate_symm_zero_eq {k : ℕ} (hk : 2 ≤ k) :
    (finRotate k)⁻¹ ⟨0, by omega⟩ = ⟨k - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Equiv.Perm.inv_def, finRotate_symm_apply]
  ext
  change ((0 : Fin (m + 2)) - 1).val = m + 2 - 1
  simp

/-- If `I` has `2 ≤ I.card` and an element strictly less than `y`, then `cyclePred I y < y`. -/
theorem cyclePred_lt_of_exists_lt {n : ℕ} {I : Finset (Fin n)} (hI : 2 ≤ I.card) {y : Fin n}
    (hy : y ∈ I) (hlt : ∃ z ∈ I, z < y) : cyclePred I y < y := by
  rw [cyclePred, dite_eq_left hy]
  have : NeZero I.card := ⟨by omega⟩
  let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
  let j : Fin I.card := e.symm ⟨y, hy⟩
  obtain ⟨z, hz, hzy⟩ := hlt
  have hjne : j ≠ 0 := fun hj0 ↦ by
    have hltj : e.symm ⟨z, hz⟩ < j := e.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hzy)
    rw [hj0] at hltj; exact not_lt_of_ge (Fin.zero_le _) hltj
  have hprev : (finRotate I.card)⁻¹ j < j := (finRotate_symm_lt_iff_ne_zero j).mpr hjne
  have hlt_sub : (e ((finRotate I.card)⁻¹ j) : Fin n) < (e j : Fin n) :=
    Subtype.mk_lt_mk.mp (e.lt_iff_lt.mpr hprev)
  have hej : (e j : Fin n) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  rwa [hej] at hlt_sub

/-- Every element `z ∈ I` with `z < y` satisfies `z ≤ cyclePred I y`. -/
theorem le_cyclePred_of_lt {n : ℕ} {I : Finset (Fin n)} (hI : 2 ≤ I.card) {y z : Fin n}
    (hy : y ∈ I) (hz : z ∈ I) (hzy : z < y) : z ≤ cyclePred I y := by
  rw [cyclePred, dite_eq_left hy]
  let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
  have hltj : e.symm ⟨z, hz⟩ < e.symm ⟨y, hy⟩ :=
    e.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hzy)
  have hez : (e (e.symm ⟨z, hz⟩) : Fin n) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  exact hez ▸ Subtype.mk_le_mk.mp (e.le_iff_le.mpr (finRotate_symm_le_of_lt hI hltj))

/-- If `y` is the minimum element of `I`, then `z ≤ cyclePred I y` for every `z ∈ I`. -/
theorem le_cyclePred_of_min {n : ℕ} {I : Finset (Fin n)} (hI : 2 ≤ I.card) {y z : Fin n}
    (hy : y ∈ I) (hmin : ∀ w ∈ I, y ≤ w) (hz : z ∈ I) : z ≤ cyclePred I y := by
  rw [cyclePred, dite_eq_left hy]
  let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
  let j : Fin I.card := e.symm ⟨y, hy⟩
  have hj0 : j = ⟨0, by omega⟩ := by
    ext; by_contra hne
    have h0lt : (⟨0, by omega⟩ : Fin I.card) < j := Nat.pos_of_ne_zero hne
    have he0 : (e ⟨0, by omega⟩ : Fin n) < (e j : Fin n) :=
      Subtype.mk_lt_mk.mp (e.lt_iff_lt.mpr h0lt)
    have hej : (e j : Fin n) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    exact not_lt_of_ge (hmin _ (Subtype.prop _)) (hej ▸ he0)
  have hle : e.symm ⟨z, hz⟩ ≤ (finRotate I.card)⁻¹ j := by
    rw [hj0, finRotate_symm_zero_eq hI, Fin.le_def]
    dsimp only; have := (e.symm ⟨z, hz⟩).isLt; omega
  have hez : (e (e.symm ⟨z, hz⟩) : Fin n) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
  exact hez ▸ Subtype.mk_le_mk.mp (e.le_iff_le.mpr hle)

/-- For an inductive strategy `S` of length `n ≥ 3`, `S.firstHitWinCount 2` equals the number of
subsets `I ⊆ Fin n` with `2 ≤ |I| ≤ n - 1` such that `S[n] y ≠ cyclePred I y` for every `y ∈ I`. -/
theorem firstHitWinCount_two_eq_card_legal {n : ℕ} (hn : 3 ≤ n) (S : Strategy n)
    (hS : S.IsInductive) :
    S.firstHitWinCount 2 =
      (Finset.univ.filter fun I : Finset (Fin n) ↦
        2 ≤ I.card ∧ I.card ≤ n - 1 ∧
          ∀ y ∈ I, S.component n (by omega) le_rfl y ≠ cyclePred I y).card := by
  classical
  rw [S.firstHitWinCount_eq_card_filter 2]
  let σ : Equiv.Perm (Fin n) := S.component n (by omega) le_rfl
  let γ₂ : Equiv.Perm (Fin n) := σ⁻¹
  have hσ_der : σ ∈ derangements (Fin n) := hS.1.isDeranged n (by omega) le_rfl
  have hγ₂_der : γ₂ ∈ derangements (Fin n) := (Equiv.Perm.inv_mem_derangements_iff σ).mpr hσ_der
  have hstepBy_I : ∀ (I : Finset (Fin n)) (hI2 : 2 ≤ I.card) (hIlt : I.card ≤ n - 1) (y : Fin n)
      (hy : y ∈ I), S.stepBy I γ₂ y = γ₂ (cyclePred I y) := by
    intro I hI2 hIlt y hy
    rw [cyclePred, dite_eq_left hy]
    let e : Fin I.card ≃o {x : Fin n // x ∈ I} := I.orderIsoOfFin rfl
    let j : Fin I.card := e.symm ⟨y, hy⟩
    have hij : (e j : Fin n) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    have hcomp : S.component I.card (by omega) ((Finset.card_le_univ I).trans_eq
        (Fintype.card_fin n)) = finRotate I.card := hS.2 I.card (by omega) (by omega)
    conv_lhs => rw [← hij]
    rw [S.stepBy_apply_orderIsoOfFin I γ₂ (by omega) j, hcomp]
  refine Finset.card_bij (fun π _ ↦ incorrectPositions γ₂ π) ?_ ?_ ?_
  · intro π hπ
    obtain ⟨hW, hF⟩ := (Finset.mem_filter.mp hπ).2
    obtain ⟨hc1, hc2⟩ := (S.firstHitAt_two_iff π).mp hF
    obtain ⟨hne1, hne2, hg3⟩ := (S.winsIn_three_iff π).mp hW
    have hπ_der : π ∈ derangements (Fin n) :=
      (S.correctSet_one_eq_empty_iff_mem_derangements π).mp hc1
    have hg2 : S.guess π 2 = γ₂ := S.guess_two_of_mem_derangements (by omega) hπ_der
    rw [S.correctSet_def, hg2] at hc2
    have h1_inc : 1 ≤ (incorrectPositions γ₂ π).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        ((incorrectPositions_eq_empty_iff γ₂ π).not.mpr (hg2 ▸ hne2)))
    have hne1_inc := card_incorrectPositions_ne_one γ₂ π
    have hsum := card_correctPositions_add_card_incorrectPositions γ₂ π
    have h1_cor : 1 ≤ (correctPositions γ₂ π).card := Finset.card_pos.mpr hc2
    have hI2 : 2 ≤ (incorrectPositions γ₂ π).card := by omega
    have hIlt : (incorrectPositions γ₂ π).card ≤ n - 1 := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI2, hIlt, fun y hy ↦ ?_⟩
    have hstep_eq : S.stepBy (incorrectPositions γ₂ π) γ₂ = π := by
      rw [← Strategy.step_eq_stepBy, ← hg2, ← S.guess_three]; exact hg3
    have hy_ne : S.stepBy (incorrectPositions γ₂ π) γ₂ y ≠ y := by
      rw [hstep_eq]; exact hπ_der y
    rw [hstepBy_I _ hI2 hIlt y hy] at hy_ne
    intro hcyc
    exact hy_ne (by rw [← hcyc]; exact Equiv.symm_apply_apply σ y)
  · intro π₁ hπ₁ π₂ hπ₂ heq
    obtain ⟨hW₁, hF₁⟩ := (Finset.mem_filter.mp hπ₁).2
    obtain ⟨hW₂, hF₂⟩ := (Finset.mem_filter.mp hπ₂).2
    have hg2₁ : S.guess π₁ 2 = γ₂ := S.guess_two_of_mem_derangements (by omega)
      ((S.correctSet_one_eq_empty_iff_mem_derangements π₁).mp ((S.firstHitAt_two_iff π₁).mp hF₁).1)
    have hg2₂ : S.guess π₂ 2 = γ₂ := S.guess_two_of_mem_derangements (by omega)
      ((S.correctSet_one_eq_empty_iff_mem_derangements π₂).mp ((S.firstHitAt_two_iff π₂).mp hF₂).1)
    have h3₁ := ((S.winsIn_three_iff π₁).mp hW₁).2.2
    have h3₂ := ((S.winsIn_three_iff π₂).mp hW₂).2.2
    rw [S.guess_three, Strategy.step_eq_stepBy, hg2₁, heq, ← hg2₂, ← Strategy.step_eq_stepBy,
      ← S.guess_three, h3₂] at h3₁
    exact h3₁.symm
  · intro I hI
    obtain ⟨hI2, hIlt, hlegal⟩ := (Finset.mem_filter.mp hI).2
    let π : Equiv.Perm (Fin n) := S.stepBy I γ₂
    have hinc : incorrectPositions γ₂ π = I :=
      S.incorrectPositions_stepBy hS.1.isDeranged (by omega) γ₂
    have hπ_der : π ∈ derangements (Fin n) := by
      intro y
      by_cases hy : y ∈ I
      · change S.stepBy I γ₂ y ≠ y
        rw [hstepBy_I I hI2 hIlt y hy]
        intro heq
        exact hlegal y hy (by
          have : σ (γ₂ (cyclePred I y)) = σ y := congrArg σ heq
          rw [show σ (γ₂ (cyclePred I y)) = cyclePred I y from Equiv.apply_symm_apply σ _] at this
          exact this.symm)
      · change S.stepBy I γ₂ y ≠ y
        rw [S.stepBy_apply_of_notMem I γ₂ hy]
        exact hγ₂_der y
    have hc1 : S.correctSet π 1 = ∅ :=
      (S.correctSet_one_eq_empty_iff_mem_derangements π).mpr hπ_der
    have hg2 : S.guess π 2 = γ₂ := S.guess_two_of_mem_derangements (by omega) hπ_der
    have hc2 : (S.correctSet π 2).Nonempty := by
      rw [S.correctSet_def, hg2, correctPositions_eq_compl_incorrectPositions, hinc,
        ← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      omega
    have hne1 : π ≠ 1 := fun h1 ↦ (hπ_der ⟨0, by omega⟩) (by rw [h1, Equiv.Perm.one_apply])
    have hne2 : S.guess π 2 ≠ π := fun heq ↦ by
      rw [hg2] at heq
      rw [(incorrectPositions_eq_empty_iff γ₂ π).mpr heq] at hinc
      rw [← hinc, Finset.card_empty] at hI2; omega
    have hg3 : S.guess π 3 = π := by
      rw [S.guess_three, Strategy.step_eq_stepBy, hg2, hinc]
    exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (S.winsIn_three_iff π).mpr ⟨hne1, hne2, hg3⟩,
      (S.firstHitAt_two_iff π).mpr ⟨hc1, hc2⟩⟩, hinc⟩

end CyclePred

end Papers.arxiv_2506_23452
