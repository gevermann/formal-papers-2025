module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan S. Mihai, Florin Stoican, Martin
   Monnigmann, Bogdan D. Ciubotaru, "Explicit MPC for the constrained zonotope case with
   low-rank matrix updates", arXiv:2511.02433 (v2), https://arxiv.org/abs/2511.02433. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02433.CriticalRegion
public import Papers.arxiv_2511_02433.MatrixUpdates
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Explicit CZ-MPC Algorithms and Section 6 Joint Non-Vacuity

Formalization of Section 5 Algorithms 1 and 2 and
Section 6 joint non-vacuity (`czProposition6_nonvacuous`) of Stefan S. Mihai, Florin Stoican,
Martin Monnigmann, and Bogdan D. Ciubotaru, *Explicit MPC for the constrained zonotope case with
low-rank matrix updates* (`arXiv:2511.02433v2`), strictly inside
`namespace Papers.arxiv_2511_02433`, under standard Lean axioms.

## Main declarations

- **Binary indicator operations and Algorithm 1 candidate generation**:
  `czBitXor`, `czHyperPairDisjoint`, `czIsValidIndicator`, `czActiveSetOfIndicator`,
  `czActiveCount`, `czUnconstrainedCoords`, `czActivateLowerIndicator`, `czActivateUpperIndicator`,
  `czCandidateChildren`, `mem_czCandidateChildren_spec`, `mem_czCandidateChildren_iff`,
  `finite_validIndicators`, `ncard_validIndicators_le`.
- **Recursive critical region update (Algorithm 2)**:
  `czGrevilleStepFromPinv`, `czGrevilleStepFromPinvTol`, `czMatrixSpectrum`,
  `czMinEigenvalueMod`, `CZRecursiveStepResult`, `czRecursiveStep`, `czRecursiveStep_sound_tol`,
  `czRecursiveStep_sound`.
- **Section 6 joint non-vacuity**:
  `czProposition6_nonvacuous`.
-/

public section

namespace Papers.arxiv_2511_02433

open Matrix Convex

/-! ### Section 5: Explicit MPC Algorithms 1 and 2 -/

section ExplicitMPCAlgorithm

/-- Binary exclusive OR (Equation (70), `main.tex:1026`) on `{0, 1}` indicators. -/
def czBitXor (x y : ℕ) : ℕ := if x = y then 0 else 1

/-- Definitional unfolding of `czBitXor`. -/
theorem czBitXor_def (x y : ℕ) : czBitXor x y = if x = y then 0 else 1 := by rfl

@[simp, grind =]
theorem czBitXor_self (x : ℕ) : czBitXor x x = 0 := by simp [czBitXor_def]

theorem czBitXor_comm (x y : ℕ) : czBitXor x y = czBitXor y x := by
  simp only [czBitXor_def, eq_comm]

@[simp, grind =]
theorem czBitXor_eq_zero_iff (x y : ℕ) : czBitXor x y = 0 ↔ x = y := by
  simp [czBitXor_def]

@[simp, grind =]
theorem czBitXor_eq_one_iff (x y : ℕ) : czBitXor x y = 1 ↔ x ≠ y := by
  simp [czBitXor_def]

/-- Footnote 4 (`main.tex:1021`): for any $\xi \in \mathbb{R}^{\bar{D}}$, the upper bound
$\xi_i = 1$ and lower bound $-\xi_i = 1$ cannot be simultaneously active. -/
theorem czHyperPairDisjoint {D : Type*} [Fintype D] [DecidableEq D] (ξ : D → ℝ) (i : D) :
    ¬ ((hypercubeMatrix D *ᵥ ξ) (Sum.inl i) = 1 ∧
       (hypercubeMatrix D *ᵥ ξ) (Sum.inr i) = 1) := by
  simp only [hypercubeMatrix_mulVec_inl, hypercubeMatrix_mulVec_inr]
  rintro ⟨h1, h2⟩
  linarith

/-- Predicate asserting that `a : D ⊕ D → ℕ` is a valid binary indicator encoding an active set
without simultaneous upper- and lower-bound activation on any coordinate. -/
def czIsValidIndicator {D : Type*} (a : D ⊕ D → ℕ) : Prop :=
  (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ j, ¬ (a (Sum.inl j) = 1 ∧ a (Sum.inr j) = 1))

/-- Definitional unfolding of `czIsValidIndicator`. -/
theorem czIsValidIndicator_def {D : Type*} (a : D ⊕ D → ℕ) :
    czIsValidIndicator a =
      ((∀ k, a k = 0 ∨ a k = 1) ∧ (∀ j, ¬ (a (Sum.inl j) = 1 ∧ a (Sum.inr j) = 1))) := by rfl

/-- Active constraint index set $\mathbb{A} = \{k \mid a_k = 1\}$ represented by a binary
indicator `a`. -/
def czActiveSetOfIndicator {D : Type*} (a : D ⊕ D → ℕ) : Set (D ⊕ D) := {k | a k = 1}

/-- Definitional unfolding of `czActiveSetOfIndicator`. -/
theorem czActiveSetOfIndicator_def {D : Type*} (a : D ⊕ D → ℕ) :
    czActiveSetOfIndicator a = {k | a k = 1} := by rfl

@[simp, grind =]
theorem mem_czActiveSetOfIndicator_iff {D : Type*} (a : D ⊕ D → ℕ) (k : D ⊕ D) :
    k ∈ czActiveSetOfIndicator a ↔ a k = 1 := Iff.rfl

/-- Number of active constraints $|\mathbb{A}|$ in a binary indicator `a`. -/
def czActiveCount {D : Type*} [Fintype D] (a : D ⊕ D → ℕ) : ℕ :=
  (Finset.univ.filter (fun k ↦ a k = 1)).card

/-- Definitional unfolding of `czActiveCount`. -/
theorem czActiveCount_def {D : Type*} [Fintype D] (a : D ⊕ D → ℕ) :
    czActiveCount a = (Finset.univ.filter (fun k ↦ a k = 1)).card := by rfl

/-- Unconstrained generator coordinates $\mathcal{S}_{(\mathbb{A})}$ (Equation (69),
`main.tex:1023`) where neither $\xi_i \le 1$ nor $-\xi_i \le 1$ is active. -/
def czUnconstrainedCoords {D : Type*} (a : D ⊕ D → ℕ) : Set D :=
  {i : D | czBitXor (a (Sum.inl i)) (a (Sum.inr i)) = 0 ∧ a (Sum.inl i) = 0}

/-- Definitional unfolding of `czUnconstrainedCoords`. -/
theorem czUnconstrainedCoords_def {D : Type*} (a : D ⊕ D → ℕ) :
    czUnconstrainedCoords a =
      {i : D | czBitXor (a (Sum.inl i)) (a (Sum.inr i)) = 0 ∧ a (Sum.inl i) = 0} := by rfl

/-- A coordinate `i` lies in `czUnconstrainedCoords a` iff both `a (Sum.inl i) = 0` and
`a (Sum.inr i) = 0`. -/
theorem mem_czUnconstrainedCoords_iff_eq_zero {D : Type*} (a : D ⊕ D → ℕ) (i : D) :
    i ∈ czUnconstrainedCoords a ↔ a (Sum.inl i) = 0 ∧ a (Sum.inr i) = 0 := by
  rw [czUnconstrainedCoords_def, Set.mem_ofPred_eq, czBitXor_eq_zero_iff]
  exact ⟨fun ⟨heq, hl⟩ ↦ ⟨hl, heq.symm.trans hl⟩, fun ⟨hl, hr⟩ ↦ ⟨hl.trans hr.symm, hl⟩⟩

/-- Child indicator activating the lower bound $-\xi_i = 1$ (`Sum.inr i`, Algorithm 1 Step 7). -/
def czActivateLowerIndicator {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) (i : D) :
    D ⊕ D → ℕ :=
  fun k ↦ if k = Sum.inl i then 0 else if k = Sum.inr i then 1 else h k

/-- Definitional unfolding of `czActivateLowerIndicator`. -/
theorem czActivateLowerIndicator_def {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) (i : D) :
    czActivateLowerIndicator h i =
      fun k ↦ if k = Sum.inl i then 0 else if k = Sum.inr i then 1 else h k := by rfl

/-- Child indicator activating the upper bound $\xi_i = 1$ (`Sum.inl i`, Algorithm 1 Step 9). -/
def czActivateUpperIndicator {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) (i : D) :
    D ⊕ D → ℕ :=
  fun k ↦ if k = Sum.inl i then 1 else if k = Sum.inr i then 0 else h k

/-- Definitional unfolding of `czActivateUpperIndicator`. -/
theorem czActivateUpperIndicator_def {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) (i : D) :
    czActivateUpperIndicator h i =
      fun k ↦ if k = Sum.inl i then 1 else if k = Sum.inr i then 0 else h k := by rfl

/-- Entrywise specification of `czActivateLowerIndicator`. -/
theorem czActivateLowerIndicator_spec {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) (i : D) :
    czActivateLowerIndicator h i (Sum.inl i) = 0 ∧
      czActivateLowerIndicator h i (Sum.inr i) = 1 ∧
      ∀ k, k ≠ Sum.inl i → k ≠ Sum.inr i → czActivateLowerIndicator h i k = h k :=
  ⟨by simp [czActivateLowerIndicator_def], by simp [czActivateLowerIndicator_def],
    fun _ hkl hkr ↦ by simp [czActivateLowerIndicator_def, hkl, hkr]⟩

/-- Entrywise specification of `czActivateUpperIndicator`. -/
theorem czActivateUpperIndicator_spec {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) (i : D) :
    czActivateUpperIndicator h i (Sum.inl i) = 1 ∧
      czActivateUpperIndicator h i (Sum.inr i) = 0 ∧
      ∀ k, k ≠ Sum.inl i → k ≠ Sum.inr i → czActivateUpperIndicator h i k = h k :=
  ⟨by simp [czActivateUpperIndicator_def], by simp [czActivateUpperIndicator_def],
    fun _ hkl hkr ↦ by simp [czActivateUpperIndicator_def, hkl, hkr]⟩

/-- Activating the lower bound at an unconstrained coordinate inserts `Sum.inr i` into the
active set. -/
theorem czActiveSetOfIndicator_activateLower {D : Type*} [DecidableEq D]
    {h : D ⊕ D → ℕ} {i : D} (hi : i ∈ czUnconstrainedCoords h) :
    Sum.inr i ∉ czActiveSetOfIndicator h ∧
      czActiveSetOfIndicator (czActivateLowerIndicator h i) =
        czActiveSetOfIndicator h ∪ {Sum.inr i} := by
  obtain ⟨hl, hr⟩ := (mem_czUnconstrainedCoords_iff_eq_zero h i).mp hi
  refine ⟨by simp [mem_czActiveSetOfIndicator_iff, hr], ?_⟩
  ext k
  simp only [mem_czActiveSetOfIndicator_iff, czActivateLowerIndicator_def, Set.mem_union,
    Set.mem_singleton_iff]
  by_cases hkl : k = Sum.inl i
  · subst hkl; simp [hl]
  · by_cases hkr : k = Sum.inr i
    · subst hkr; simp
    · simp [hkl, hkr]

/-- Activating the upper bound at an unconstrained coordinate inserts `Sum.inl i` into the
active set. -/
theorem czActiveSetOfIndicator_activateUpper {D : Type*} [DecidableEq D]
    {h : D ⊕ D → ℕ} {i : D} (hi : i ∈ czUnconstrainedCoords h) :
    Sum.inl i ∉ czActiveSetOfIndicator h ∧
      czActiveSetOfIndicator (czActivateUpperIndicator h i) =
        czActiveSetOfIndicator h ∪ {Sum.inl i} := by
  obtain ⟨hl, hr⟩ := (mem_czUnconstrainedCoords_iff_eq_zero h i).mp hi
  refine ⟨by simp [mem_czActiveSetOfIndicator_iff, hl], ?_⟩
  ext k
  simp only [mem_czActiveSetOfIndicator_iff, czActivateUpperIndicator_def, Set.mem_union,
    Set.mem_singleton_iff]
  by_cases hkl : k = Sum.inl i
  · subst hkl; simp
  · by_cases hkr : k = Sum.inr i
    · subst hkr; simp [hr]
    · simp [hkl, hkr]

/-- Activating the lower bound at an unconstrained coordinate increments `czActiveCount` by `1`. -/
theorem czActiveCount_activateLower {D : Type*} [Fintype D] [DecidableEq D]
    {h : D ⊕ D → ℕ} {i : D} (hi : i ∈ czUnconstrainedCoords h) :
    czActiveCount (czActivateLowerIndicator h i) = czActiveCount h + 1 := by
  obtain ⟨hnotmem, hset⟩ := czActiveSetOfIndicator_activateLower hi
  have hfin : Finset.univ.filter (fun k ↦ czActivateLowerIndicator h i k = 1) =
      insert (Sum.inr i) (Finset.univ.filter (fun k ↦ h k = 1)) := by
    ext k
    have hk := Set.ext_iff.mp hset k
    simpa [mem_czActiveSetOfIndicator_iff, or_comm] using hk
  rw [czActiveCount_def, czActiveCount_def, hfin, Finset.card_insert_of_notMem]
  simpa [mem_czActiveSetOfIndicator_iff] using hnotmem

/-- Activating the upper bound at an unconstrained coordinate increments `czActiveCount` by `1`. -/
theorem czActiveCount_activateUpper {D : Type*} [Fintype D] [DecidableEq D]
    {h : D ⊕ D → ℕ} {i : D} (hi : i ∈ czUnconstrainedCoords h) :
    czActiveCount (czActivateUpperIndicator h i) = czActiveCount h + 1 := by
  obtain ⟨hnotmem, hset⟩ := czActiveSetOfIndicator_activateUpper hi
  have hfin : Finset.univ.filter (fun k ↦ czActivateUpperIndicator h i k = 1) =
      insert (Sum.inl i) (Finset.univ.filter (fun k ↦ h k = 1)) := by
    ext k
    have hk := Set.ext_iff.mp hset k
    simpa [mem_czActiveSetOfIndicator_iff, or_comm] using hk
  rw [czActiveCount_def, czActiveCount_def, hfin, Finset.card_insert_of_notMem]
  simpa [mem_czActiveSetOfIndicator_iff] using hnotmem

/-- Candidate child indicator set $\mathcal{G}$ generated from parent `h` in Algorithm 1
Steps 4–10 (`main.tex:984–990`). -/
def czCandidateChildren {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) :
    Set (D ⊕ D → ℕ) :=
  {h' | ∃ i ∈ czUnconstrainedCoords h,
    h' = czActivateLowerIndicator h i ∨ h' = czActivateUpperIndicator h i}

/-- Definitional unfolding of `czCandidateChildren`. -/
theorem czCandidateChildren_def {D : Type*} [DecidableEq D] (h : D ⊕ D → ℕ) :
    czCandidateChildren h =
      {h' | ∃ i ∈ czUnconstrainedCoords h,
        h' = czActivateLowerIndicator h i ∨ h' = czActivateUpperIndicator h i} := by rfl

private lemma czIsValidIndicator_activateLower {D : Type*} [DecidableEq D]
    {h : D ⊕ D → ℕ} (hh : czIsValidIndicator h) (i : D) :
    czIsValidIndicator (czActivateLowerIndicator h i) := by
  refine ⟨fun k ↦ ?_, fun j ⟨hjl, hjr⟩ ↦ ?_⟩
  · simp only [czActivateLowerIndicator_def]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact hh.1 k]
  · by_cases hji : j = i
    · subst hji; simp [czActivateLowerIndicator_def] at hjl
    · have hjl' : h (Sum.inl j) = 1 := by simpa [czActivateLowerIndicator_def, hji] using hjl
      have hjr' : h (Sum.inr j) = 1 := by simpa [czActivateLowerIndicator_def, hji] using hjr
      exact hh.2 j ⟨hjl', hjr'⟩

private lemma czIsValidIndicator_activateUpper {D : Type*} [DecidableEq D]
    {h : D ⊕ D → ℕ} (hh : czIsValidIndicator h) (i : D) :
    czIsValidIndicator (czActivateUpperIndicator h i) := by
  refine ⟨fun k ↦ ?_, fun j ⟨hjl, hjr⟩ ↦ ?_⟩
  · simp only [czActivateUpperIndicator_def]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl; exact hh.1 k]
  · by_cases hji : j = i
    · subst hji; simp [czActivateUpperIndicator_def] at hjr
    · have hjl' : h (Sum.inl j) = 1 := by simpa [czActivateUpperIndicator_def, hji] using hjl
      have hjr' : h (Sum.inr j) = 1 := by simpa [czActivateUpperIndicator_def, hji] using hjr
      exact hh.2 j ⟨hjl', hjr'⟩

/-- Every candidate child generated in Algorithm 1 Steps 4–10 preserves `czIsValidIndicator`,
increments `czActiveCount` by `1`, and activates a single new constraint
`i₀ ∉ czActiveSetOfIndicator h`. -/
theorem mem_czCandidateChildren_spec {D : Type*} [Fintype D] [DecidableEq D]
    {h h' : D ⊕ D → ℕ} (hh : czIsValidIndicator h) (hh' : h' ∈ czCandidateChildren h) :
    czIsValidIndicator h' ∧
      czActiveCount h' = czActiveCount h + 1 ∧
      ∃ i₀ ∉ czActiveSetOfIndicator h,
        czActiveSetOfIndicator h' = czActiveSetOfIndicator h ∪ {i₀} := by
  obtain ⟨i, hi, rfl | rfl⟩ := hh'
  · obtain ⟨hnot, hset⟩ := czActiveSetOfIndicator_activateLower hi
    exact ⟨czIsValidIndicator_activateLower hh i, czActiveCount_activateLower hi,
      ⟨Sum.inr i, hnot, hset⟩⟩
  · obtain ⟨hnot, hset⟩ := czActiveSetOfIndicator_activateUpper hi
    exact ⟨czIsValidIndicator_activateUpper hh i, czActiveCount_activateUpper hi,
      ⟨Sum.inl i, hnot, hset⟩⟩

private lemma eq_of_czActiveSetOfIndicator_eq {D : Type*} {a b : D ⊕ D → ℕ}
    (ha : czIsValidIndicator a) (hb : czIsValidIndicator b)
    (hset : czActiveSetOfIndicator a = czActiveSetOfIndicator b) : a = b := by
  funext k
  have hk : a k = 1 ↔ b k = 1 := by
    simpa only [mem_czActiveSetOfIndicator_iff] using Set.ext_iff.mp hset k
  rcases ha.1 k with ha0 | ha1 <;> rcases hb.1 k with hb0 | hb1
  · rw [ha0, hb0]
  · exfalso; exact zero_ne_one (ha0.symm.trans (hk.mpr hb1))
  · exfalso; exact zero_ne_one (hb0.symm.trans (hk.mp ha1))
  · rw [ha1, hb1]

/-- **Child-facet completeness of Algorithm 1**: for any valid parent indicator `h`, an indicator
`h'` belongs to `czCandidateChildren h` if and only if `h'` is a valid indicator whose active set
is obtained from `czActiveSetOfIndicator h` by adjoining a single new constraint `i₀`. -/
theorem mem_czCandidateChildren_iff {D : Type*} [DecidableEq D]
    {h h' : D ⊕ D → ℕ} (hh : czIsValidIndicator h) :
    h' ∈ czCandidateChildren h ↔
      czIsValidIndicator h' ∧
        ∃ i₀ ∉ czActiveSetOfIndicator h,
          czActiveSetOfIndicator h' = czActiveSetOfIndicator h ∪ {i₀} := by
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · obtain ⟨hnot, hset⟩ := czActiveSetOfIndicator_activateLower hi
      exact ⟨czIsValidIndicator_activateLower hh i, ⟨Sum.inr i, hnot, hset⟩⟩
    · obtain ⟨hnot, hset⟩ := czActiveSetOfIndicator_activateUpper hi
      exact ⟨czIsValidIndicator_activateUpper hh i, ⟨Sum.inl i, hnot, hset⟩⟩
  · rintro ⟨hh', i₀, hi₀, hset⟩
    rcases i₀ with i | i
    · have hl : h (Sum.inl i) = 0 := by
        rcases hh.1 (Sum.inl i) with h0 | h1
        · exact h0
        · exact False.elim (hi₀ h1)
      have hl' : h' (Sum.inl i) = 1 := by
        have hmem : Sum.inl i ∈ czActiveSetOfIndicator h' := by rw [hset]; exact Or.inr rfl
        exact hmem
      have hr : h (Sum.inr i) = 0 := by
        rcases hh.1 (Sum.inr i) with h0 | h1
        · exact h0
        · have hr' : h' (Sum.inr i) = 1 := by
            have hmem : Sum.inr i ∈ czActiveSetOfIndicator h' := by rw [hset]; exact Or.inl h1
            exact hmem
          exact False.elim (hh'.2 i ⟨hl', hr'⟩)
      have hi : i ∈ czUnconstrainedCoords h :=
        (mem_czUnconstrainedCoords_iff_eq_zero h i).mpr ⟨hl, hr⟩
      refine ⟨i, hi, Or.inr ?_⟩
      apply eq_of_czActiveSetOfIndicator_eq hh' (czIsValidIndicator_activateUpper hh i)
      rw [hset, (czActiveSetOfIndicator_activateUpper hi).2]
    · have hr : h (Sum.inr i) = 0 := by
        rcases hh.1 (Sum.inr i) with h0 | h1
        · exact h0
        · exact False.elim (hi₀ h1)
      have hr' : h' (Sum.inr i) = 1 := by
        have hmem : Sum.inr i ∈ czActiveSetOfIndicator h' := by rw [hset]; exact Or.inr rfl
        exact hmem
      have hl : h (Sum.inl i) = 0 := by
        rcases hh.1 (Sum.inl i) with h0 | h1
        · exact h0
        · have hl' : h' (Sum.inl i) = 1 := by
            have hmem : Sum.inl i ∈ czActiveSetOfIndicator h' := by rw [hset]; exact Or.inl h1
            exact hmem
          exact False.elim (hh'.2 i ⟨hl', hr'⟩)
      have hi : i ∈ czUnconstrainedCoords h :=
        (mem_czUnconstrainedCoords_iff_eq_zero h i).mpr ⟨hl, hr⟩
      refine ⟨i, hi, Or.inl ?_⟩
      apply eq_of_czActiveSetOfIndicator_eq hh' (czIsValidIndicator_activateLower hh i)
      rw [hset, (czActiveSetOfIndicator_activateLower hi).2]

private def encodeValidIndicator {D : Type*} (a : D ⊕ D → ℕ) : D → Fin 3 :=
  fun i ↦ if a (Sum.inl i) = 1 then 1 else if a (Sum.inr i) = 1 then 2 else 0

private lemma injOn_encodeValidIndicator (D : Type*) :
    Set.InjOn (encodeValidIndicator (D := D)) {a : D ⊕ D → ℕ | czIsValidIndicator a} := by
  intro a ha b hb hab
  ext (i | i)
  · have hfa := congr_fun hab i
    dsimp only [encodeValidIndicator] at hfa
    rcases ha.1 (Sum.inl i) with ha0 | ha1 <;> rcases hb.1 (Sum.inl i) with hb0 | hb1
    · rw [ha0, hb0]
    · exfalso; simp only [ha0, hb1, zero_ne_one, ↓reduceIte] at hfa
      split_ifs at hfa <;> simp at hfa
    · exfalso; simp only [ha1, hb0, zero_ne_one, ↓reduceIte] at hfa
      split_ifs at hfa <;> simp at hfa
    · rw [ha1, hb1]
  · have hfa := congr_fun hab i
    dsimp only [encodeValidIndicator] at hfa
    rcases ha.1 (Sum.inr i) with ha0 | ha1 <;> rcases hb.1 (Sum.inr i) with hb0 | hb1
    · rw [ha0, hb0]
    · exfalso
      have hbl : b (Sum.inl i) ≠ 1 := fun h1 ↦ hb.2 i ⟨h1, hb1⟩
      simp only [ha0, hb1, hbl, zero_ne_one, ↓reduceIte] at hfa
      split_ifs at hfa <;> simp at hfa
    · exfalso
      have hal : a (Sum.inl i) ≠ 1 := fun h1 ↦ ha.2 i ⟨h1, ha1⟩
      simp only [ha1, hb0, hal, zero_ne_one, ↓reduceIte] at hfa
      split_ifs at hfa <;> simp at hfa
    · rw [ha1, hb1]

/-- Finiteness of the set of valid active-set indicators on finite `D`, establishing finite
termination of Algorithm 1. -/
theorem finite_validIndicators (D : Type*) [Finite D] :
    {a : D ⊕ D → ℕ | czIsValidIndicator a}.Finite :=
  Set.Finite.of_injOn (fun _ _ ↦ Set.mem_univ _) (injOn_encodeValidIndicator D)
    Set.finite_univ

/-- Cardinality upper bound `3 ^ Fintype.card D` on valid active-set indicators. -/
theorem ncard_validIndicators_le (D : Type*) [Fintype D] :
    {a : D ⊕ D → ℕ | czIsValidIndicator a}.ncard ≤ 3 ^ Fintype.card D := by
  have hle := Set.ncard_le_ncard_of_injOn
    (f := encodeValidIndicator (D := D))
    (s := {a : D ⊕ D → ℕ | czIsValidIndicator a})
    (t := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (injOn_encodeValidIndicator D) Set.finite_univ
  simpa [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card] using hle

/-! ### Section 5: Algorithm 2 Recursive Critical Region Update -/

/-- One-step Greville pseudoinverse column-append update expressed from `(T, Tpinv, y)`. -/
noncomputable def czGrevilleStepFromPinv {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (Tpinv : Matrix κ D ℝ) (y : D → ℝ) : Matrix (κ ⊕ Unit) D ℝ :=
  let d := Tpinv *ᵥ y
  let c := y - T *ᵥ d
  let b := @ite _ (c ≠ 0) (Classical.propDecidable _)
    ((c ⬝ᵥ c)⁻¹ • c) ((1 + d ⬝ᵥ d)⁻¹ • (Tpinvᵀ *ᵥ d))
  fromRows (Tpinv - vecMulVec d b) (replicateRow Unit b)

/-- Definitional unfolding of `czGrevilleStepFromPinv`. -/
theorem czGrevilleStepFromPinv_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (Tpinv : Matrix κ D ℝ) (y : D → ℝ)
    [Decidable (y - T *ᵥ (Tpinv *ᵥ y) ≠ 0)] :
    czGrevilleStepFromPinv T Tpinv y =
      let d := Tpinv *ᵥ y
      let c := y - T *ᵥ d
      let b := if c ≠ 0 then (c ⬝ᵥ c)⁻¹ • c else (1 + d ⬝ᵥ d)⁻¹ • (Tpinvᵀ *ᵥ d)
      fromRows (Tpinv - vecMulVec d b) (replicateRow Unit b) := by
  unfold czGrevilleStepFromPinv
  dsimp only
  split_ifs <;> rfl

private lemma czGrevilleStepFromPinv_eq_grevillePinvAppend {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (y : D → ℝ) :
    czGrevilleStepFromPinv T T.pinv y = Matrix.grevillePinvAppend T y := by
  classical
  rw [czGrevilleStepFromPinv_def, Matrix.grevillePinvAppend_def, Matrix.grevilleB_def,
    Matrix.grevilleC_def, Matrix.grevilleD_def]

/-- Tolerance-thresholded one-step Greville pseudoinverse column-append update expressed from
`(T, Tpinv, y, ε)` (Remark 4.8, `main.tex:933–948`), branching on
`Real.sqrt (c ⬝ᵥ c) > ε`. -/
noncomputable def czGrevilleStepFromPinvTol {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (Tpinv : Matrix κ D ℝ) (y : D → ℝ) (ε : ℝ) : Matrix (κ ⊕ Unit) D ℝ :=
  let d := Tpinv *ᵥ y
  let c := y - T *ᵥ d
  let b := @ite _ (Real.sqrt (c ⬝ᵥ c) > ε) (Classical.propDecidable _)
    ((c ⬝ᵥ c)⁻¹ • c) ((1 + d ⬝ᵥ d)⁻¹ • (Tpinvᵀ *ᵥ d))
  fromRows (Tpinv - vecMulVec d b) (replicateRow Unit b)

/-- Definitional unfolding of `czGrevilleStepFromPinvTol`. -/
theorem czGrevilleStepFromPinvTol_def {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (Tpinv : Matrix κ D ℝ) (y : D → ℝ) (ε : ℝ)
    [Decidable (Real.sqrt ((y - T *ᵥ (Tpinv *ᵥ y)) ⬝ᵥ (y - T *ᵥ (Tpinv *ᵥ y))) > ε)] :
    czGrevilleStepFromPinvTol T Tpinv y ε =
      let d := Tpinv *ᵥ y
      let c := y - T *ᵥ d
      let b :=
        if Real.sqrt (c ⬝ᵥ c) > ε then (c ⬝ᵥ c)⁻¹ • c
        else (1 + d ⬝ᵥ d)⁻¹ • (Tpinvᵀ *ᵥ d)
      fromRows (Tpinv - vecMulVec d b) (replicateRow Unit b) := by
  unfold czGrevilleStepFromPinvTol
  dsimp only
  split_ifs <;> rfl

/-- At zero tolerance `ε = 0`, `czGrevilleStepFromPinvTol` reduces to `czGrevilleStepFromPinv`. -/
@[simp, grind =]
theorem czGrevilleStepFromPinvTol_zero {D κ : Type*} [Fintype D] [Fintype κ]
    (T : Matrix D κ ℝ) (Tpinv : Matrix κ D ℝ) (y : D → ℝ) :
    czGrevilleStepFromPinvTol T Tpinv y 0 = czGrevilleStepFromPinv T Tpinv y := by
  classical
  rw [czGrevilleStepFromPinvTol_def, czGrevilleStepFromPinv_def]
  have hiff :
      Real.sqrt ((y - T *ᵥ (Tpinv *ᵥ y)) ⬝ᵥ (y - T *ᵥ (Tpinv *ᵥ y))) > 0 ↔
        y - T *ᵥ (Tpinv *ᵥ y) ≠ 0 := by
    rw [gt_iff_lt, Real.sqrt_pos, lt_iff_le_and_ne]
    refine ⟨fun ⟨_, hne⟩ hc ↦ hne (by rw [hc, dotProduct_zero]), fun hne ↦ ?_⟩
    exact ⟨Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _,
      Ne.symm (mt dotProduct_self_eq_zero.mp hne)⟩
  simp only [hiff]

private lemma czGrevilleStepFromPinvTol_eq_grevillePinvAppend_of_branch {D κ : Type*}
    [Fintype D] [Fintype κ] (T : Matrix D κ ℝ) (y : D → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbranch : y - T *ᵥ (T.pinv *ᵥ y) = 0 ∨
      ε < Real.sqrt ((y - T *ᵥ (T.pinv *ᵥ y)) ⬝ᵥ (y - T *ᵥ (T.pinv *ᵥ y)))) :
    czGrevilleStepFromPinvTol T T.pinv y ε = Matrix.grevillePinvAppend T y := by
  classical
  rw [czGrevilleStepFromPinvTol_def, Matrix.grevillePinvAppend_def, Matrix.grevilleB_def,
    Matrix.grevilleC_def, Matrix.grevilleD_def]
  rcases hbranch with hc0 | hgt
  · have hnot1 : ¬ Real.sqrt ((y - T *ᵥ (T.pinv *ᵥ y)) ⬝ᵥ
        (y - T *ᵥ (T.pinv *ᵥ y))) > ε := by
      rw [hc0, dotProduct_zero, Real.sqrt_zero]
      exact not_lt_of_ge hε
    have hnot2 : ¬ (y - T *ᵥ (T.pinv *ᵥ y) ≠ 0) := not_not.mpr hc0
    simp only [hnot1, ↓reduceIte, hnot2]
  · have hpos : 0 < Real.sqrt ((y - T *ᵥ (T.pinv *ᵥ y)) ⬝ᵥ (y - T *ᵥ (T.pinv *ᵥ y))) :=
      lt_of_le_of_lt hε hgt
    have hne : y - T *ᵥ (T.pinv *ᵥ y) ≠ 0 := fun hc0 ↦ by
      rw [hc0, dotProduct_zero, Real.sqrt_zero] at hpos
      exact lt_irrefl _ hpos
    dsimp only
    simp only [gt_iff_lt.mpr hgt, ↓reduceIte]
    split_ifs
    rfl

/-- Complex spectrum $\Lambda(V) = \{\lambda \in \mathbb{C} : \det(\lambda I - V) = 0\}$
(`main.tex:280`) of a real square matrix $V \in \mathbb{R}^{d \times d}$. -/
def czMatrixSpectrum {d : Type*} [Fintype d] [DecidableEq d] (V : Matrix d d ℝ) : Set ℂ :=
  {μ : ℂ | (μ • (1 : Matrix d d ℂ) - V.map Complex.ofReal).det = 0}

/-- Definitional unfolding of `czMatrixSpectrum`. -/
theorem czMatrixSpectrum_def {d : Type*} [Fintype d] [DecidableEq d] (V : Matrix d d ℝ) :
    czMatrixSpectrum V = {μ : ℂ | (μ • (1 : Matrix d d ℂ) - V.map Complex.ofReal).det = 0} := by
  unfold czMatrixSpectrum; rfl

/-- Minimum eigenvalue modulus $\min_{\lambda \in \Lambda(V)} |\lambda|$
(Algorithm 2 Step 10, `main.tex:1050`). -/
noncomputable def czMinEigenvalueMod {d : Type*} [Fintype d] [DecidableEq d]
    (V : Matrix d d ℝ) : ℝ :=
  sInf ((fun μ : ℂ ↦ ‖μ‖) '' czMatrixSpectrum V)

/-- Definitional unfolding of `czMinEigenvalueMod`. -/
theorem czMinEigenvalueMod_def {d : Type*} [Fintype d] [DecidableEq d] (V : Matrix d d ℝ) :
    czMinEigenvalueMod V = sInf ((fun μ : ℂ ↦ ‖μ‖) '' czMatrixSpectrum V) := by
  unfold czMinEigenvalueMod; rfl

/-- Explicit quadratic characterization of `czMatrixSpectrum V` for `2 × 2` real matrices `V`. -/
theorem czMatrixSpectrum_fin_two (V : Matrix (Fin 2) (Fin 2) ℝ) :
    let tr : ℝ := V 0 0 + V 1 1
    let Δ : ℝ := tr ^ 2 - 4 * V.det
    let s : ℂ := if 0 ≤ Δ then (Real.sqrt Δ : ℂ) else Complex.I * (Real.sqrt (-Δ) : ℂ)
    czMatrixSpectrum V = {((tr : ℂ) + s) / 2, ((tr : ℂ) - s) / 2} := by
  intro tr Δ s
  have hs2 : s ^ 2 = (Δ : ℂ) := by
    dsimp only [s]
    split_ifs with hΔ
    · norm_cast
      exact Real.sq_sqrt hΔ
    · have hΔneg : 0 ≤ -Δ := by linarith
      calc
        (Complex.I * (Real.sqrt (-Δ) : ℂ)) ^ 2
            = Complex.I ^ 2 * ((Real.sqrt (-Δ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = (-1 : ℂ) * ((-Δ : ℝ) : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hΔneg]
        _ = (Δ : ℂ) := by push_cast; ring
  ext μ
  simp only [czMatrixSpectrum_def, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hdet :
      (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - V.map Complex.ofReal).det =
        (μ - ((tr : ℂ) + s) / 2) * (μ - ((tr : ℂ) - s) / 2) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      smul_eq_mul, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, mul_zero,
      zero_sub]
    have hD : (V.det : ℂ) = (V 0 0 : ℂ) * (V 1 1 : ℂ) - (V 0 1 : ℂ) * (V 1 0 : ℂ) := by
      rw [Matrix.det_fin_two]; push_cast; ring
    have hΔc : (Δ : ℂ) = (tr : ℂ) ^ 2 - 4 * (V.det : ℂ) := by
      dsimp only [Δ]; push_cast; ring
    have htrc : (tr : ℂ) = (V 0 0 : ℂ) + (V 1 1 : ℂ) := by
      dsimp only [tr]; push_cast; ring
    have hsq : (μ - ((tr : ℂ) + s) / 2) * (μ - ((tr : ℂ) - s) / 2) =
        μ ^ 2 - (tr : ℂ) * μ + ((tr : ℂ) ^ 2 - s ^ 2) / 4 := by ring
    rw [hsq, hs2, hΔc, htrc, hD]
    ring
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For a `2 × 2` real matrix `V`, `0 ∈ czMatrixSpectrum V` iff `V.det = 0`. -/
theorem zero_mem_czMatrixSpectrum_fin_two_iff (V : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 : ℂ) ∈ czMatrixSpectrum V ↔ V.det = 0 := by
  rw [czMatrixSpectrum_def, Set.mem_ofPred_eq, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
    smul_eq_mul, zero_mul, zero_sub, Fin.isValue]
  rw [Matrix.det_fin_two]
  have h :
      (-(V 0 0 : ℂ)) * (-(V 1 1 : ℂ)) - (-(V 0 1 : ℂ)) * (-(V 1 0 : ℂ)) =
        ((V 0 0 * V 1 1 - V 0 1 * V 1 0 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, Complex.ofReal_eq_zero]

private lemma sInf_pair_real (a b : ℝ) : sInf ({a, b} : Set ℝ) = min a b := by
  refine le_antisymm ?_ ?_
  · refine le_min (csInf_le ⟨min a b, ?_⟩ (Set.mem_insert a {b}))
      (csInf_le ⟨min a b, ?_⟩ (Set.mem_insert_of_mem a rfl))
    · rintro x (rfl | rfl) <;> [exact min_le_left _ _; exact min_le_right _ _]
    · rintro x (rfl | rfl) <;> [exact min_le_left _ _; exact min_le_right _ _]
  · refine le_csInf ⟨a, Set.mem_insert a {b}⟩ ?_
    rintro x (rfl | rfl)
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- For a `2 × 2` real matrix `V`, `ε < czMinEigenvalueMod V` iff every eigenvalue `μ ∈ Λ(V)`
satisfies `ε < ‖μ‖`. -/
theorem lt_czMinEigenvalueMod_fin_two_iff (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    ε < czMinEigenvalueMod V ↔ ∀ μ ∈ czMatrixSpectrum V, ε < ‖μ‖ := by
  rw [czMinEigenvalueMod_def, czMatrixSpectrum_fin_two]
  simp only [Set.image_pair, sInf_pair_real, lt_min_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- If `0 ≤ ε` and `ε < czMinEigenvalueMod V`, then `V.det ≠ 0`. -/
theorem det_ne_zero_of_lt_czMinEigenvalueMod (V : Matrix (Fin 2) (Fin 2) ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hlt : ε < czMinEigenvalueMod V) : V.det ≠ 0 := by
  intro hdet
  have h0 : (0 : ℂ) ∈ czMatrixSpectrum V := (zero_mem_czMatrixSpectrum_fin_two_iff V).mpr hdet
  have hlt0 := (lt_czMinEigenvalueMod_fin_two_iff V ε).mp hlt 0 h0
  rw [norm_zero] at hlt0
  linarith

/-- At zero tolerance `ε = 0`, `0 < czMinEigenvalueMod V` is equivalent to `V.det ≠ 0`. -/
theorem zero_lt_czMinEigenvalueMod_fin_two_iff (V : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < czMinEigenvalueMod V ↔ V.det ≠ 0 := by
  refine ⟨det_ne_zero_of_lt_czMinEigenvalueMod V le_rfl, fun hdet ↦ ?_⟩
  rw [lt_czMinEigenvalueMod_fin_two_iff]
  intro μ hμ
  rw [norm_pos_iff]
  intro hμ0
  subst hμ0
  exact hdet ((zero_mem_czMatrixSpectrum_fin_two_iff V).mp hμ)

/-- Updated matrices and polyhedral critical region half-space representation returned by a
successful step of Algorithm 2. -/
structure CZRecursiveStepResult (D n nc : Type*) (nA d : ℕ) (Ibar : Type*) where
  /-- Updated null-space basis matrix $Z_{(\bar{\mathbb{A}})}$. -/
  ZAbar : Matrix D (Fin d) ℝ
  /-- Updated inverse KKT matrix $K_{(\bar{\mathbb{A}})}^{-1}$. -/
  KinvAbar : Matrix D D ℝ
  /-- Updated Moore–Penrose pseudoinverse $T_{(\bar{\mathbb{A}})}^+$. -/
  TpinvAbar : Matrix (nc ⊕ Fin (nA + 1)) D ℝ
  /-- Updated dual multiplier slope matrix $S_{(\bar{\mathbb{A}})}$. -/
  SAbar : Matrix (nc ⊕ Fin (nA + 1)) n ℝ
  /-- Updated dual multiplier offset vector $s_{(\bar{\mathbb{A}})}$. -/
  sAbar : nc ⊕ Fin (nA + 1) → ℝ
  /-- Half-space constraint matrix $L_{(\bar{\mathbb{A}})}$ of the critical region. -/
  Labar : Matrix (Ibar ⊕ Fin (nA + 1)) n ℝ
  /-- Half-space constraint RHS vector $\ell_{(\bar{\mathbb{A}})}$ of the critical region. -/
  labar : Ibar ⊕ Fin (nA + 1) → ℝ

/-- Recursive critical region update step modeling Algorithm 2 (`main.tex:1035–1060`): updates
$Z_{(\bar{\mathbb{A}})}$, $T_{(\bar{\mathbb{A}})}^+$ via `czGrevilleStepFromPinvTol`
(Equation (66), Remark 4.8), and $K_{(\bar{\mathbb{A}})}^{-1}$ via sparse null-space intersection
and rank-two Woodbury update after checking pivot nonvanishing, reduced-Hessian positive
definiteness, and the `2 × 2` capacitance spectrum guard `ε < min_{λ ∈ Λ(cap)} |λ|`
(Step 10, `main.tex:1050`, using `Wmat` for the Eq. (63) factor printed as `V` in Step 10). -/
noncomputable def czRecursiveStep {D U n nc Ibar : Type*} {nA d : ℕ}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype nc]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix (Fin nA) D ℝ) (YIbar : Matrix Ibar D ℝ)
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (ZA : Matrix D (Fin (d + 1)) ℝ) (KinvA : Matrix D D ℝ)
    (TpinvA : Matrix (nc ⊕ Fin nA) D ℝ)
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) (ε : ℝ) :
    Option (CZRecursiveStepResult D n nc nA d Ibar) :=
  let z := y ᵥ* ZA
  let ZAbar : Matrix D (Fin d) ℝ := ZA * sparseKernelMatrix z j
  let Umat := (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow z j)).submatrix e.symm id
  let Wmat := kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j)
  let cap : Matrix (Fin 2) (Fin 2) ℝ := 1 + Wmat * KinvA * Umat
  @ite _ (z j ≠ 0 ∧ (ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar).PosDef ∧ ε < czMinEigenvalueMod cap)
    (Classical.propDecidable _)
    (let eCol : (nc ⊕ Fin (nA + 1)) ≃ ((nc ⊕ Fin nA) ⊕ Unit) :=
      (Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm).trans
        (Equiv.sumAssoc nc (Fin nA) Unit).symm
     let TpinvAbar :=
       (czGrevilleStepFromPinvTol (czMatrixT FD YA) TpinvA y ε).submatrix eCol id
     let KinvAbar :=
       (KinvA - KinvA * Umat * cap⁻¹ * Wmat * KinvA) *
         (rowPermMatrix (kktSquarePerm e ebar j p))ᵀ
     let KinvAbar_block := KinvAbar.submatrix id ebar
     let κ1bar := czKappa1 (A := Fin (nA + 1)) GD Qtilde cD θ1D ZAbar
     let κ2bar := czKappa2 (A := Fin (nA + 1)) GD Htilde θ2D ZAbar
     let SAbar := czMatrixS GD Qtilde Htilde TpinvAbar KinvAbar_block κ2bar
     let sAbar := czVecs GD Qtilde cD TpinvAbar KinvAbar_block κ1bar
     let Labar := czCriticalRegionMat YIbar KinvAbar_block κ2bar SAbar
     let labar := czCriticalRegionRHS YIbar KinvAbar_block κ1bar sAbar
     some ⟨ZAbar, KinvAbar, TpinvAbar, SAbar, sAbar, Labar, labar⟩)
    none

/-- Definitional unfolding of `czRecursiveStep`. -/
theorem czRecursiveStep_def {D U n nc Ibar : Type*} {nA d : ℕ}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype nc]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix (Fin nA) D ℝ) (YIbar : Matrix Ibar D ℝ)
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (ZA : Matrix D (Fin (d + 1)) ℝ) (KinvA : Matrix D D ℝ)
    (TpinvA : Matrix (nc ⊕ Fin nA) D ℝ)
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) (ε : ℝ)
    [Decidable ((y ᵥ* ZA) j ≠ 0 ∧
      ((ZA * sparseKernelMatrix (y ᵥ* ZA) j)ᵀ * GDᵀ * Qtilde * GD *
        (ZA * sparseKernelMatrix (y ᵥ* ZA) j)).PosDef ∧
      ε < czMinEigenvalueMod ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA *
          (kktUpdateU (ρ := nc ⊕ Fin nA) j
            (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id))] :
    czRecursiveStep GD Qtilde Htilde cD FD θ1D θ2D YA YIbar e ebar
        ZA KinvA TpinvA y j p ε =
      let z := y ᵥ* ZA
      let ZAbar : Matrix D (Fin d) ℝ := ZA * sparseKernelMatrix z j
      let Umat := (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow z j)).submatrix e.symm id
      let Wmat := kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j)
      let cap : Matrix (Fin 2) (Fin 2) ℝ := 1 + Wmat * KinvA * Umat
      if z j ≠ 0 ∧ (ZAbarᵀ * GDᵀ * Qtilde * GD * ZAbar).PosDef ∧ ε < czMinEigenvalueMod cap then
        let eCol : (nc ⊕ Fin (nA + 1)) ≃ ((nc ⊕ Fin nA) ⊕ Unit) :=
          (Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm).trans
            (Equiv.sumAssoc nc (Fin nA) Unit).symm
        let TpinvAbar :=
          (czGrevilleStepFromPinvTol (czMatrixT FD YA) TpinvA y ε).submatrix eCol id
        let KinvAbar :=
          (KinvA - KinvA * Umat * cap⁻¹ * Wmat * KinvA) *
            (rowPermMatrix (kktSquarePerm e ebar j p))ᵀ
        let KinvAbar_block := KinvAbar.submatrix id ebar
        let κ1bar := czKappa1 (A := Fin (nA + 1)) GD Qtilde cD θ1D ZAbar
        let κ2bar := czKappa2 (A := Fin (nA + 1)) GD Htilde θ2D ZAbar
        let SAbar := czMatrixS GD Qtilde Htilde TpinvAbar KinvAbar_block κ2bar
        let sAbar := czVecs GD Qtilde cD TpinvAbar KinvAbar_block κ1bar
        let Labar := czCriticalRegionMat YIbar KinvAbar_block κ2bar SAbar
        let labar := czCriticalRegionRHS YIbar KinvAbar_block κ1bar sAbar
        some ⟨ZAbar, KinvAbar, TpinvAbar, SAbar, sAbar, Labar, labar⟩
      else
        none := by
  unfold czRecursiveStep
  dsimp only
  split_ifs <;> rfl

private lemma czMatrixT_insert_eq_submatrix {D nc : Type*} {nA : ℕ}
    (FD : Matrix nc D ℝ) (YA : Matrix (Fin nA) D ℝ) (y : D → ℝ) (p : Fin (nA + 1)) :
    czMatrixT FD ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id) =
      (Matrix.fromCols (czMatrixT FD YA) (Matrix.replicateCol Unit y)).submatrix id
        ((Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm).trans
          (Equiv.sumAssoc nc (Fin nA) Unit).symm) := by
  ext r c
  rcases c with c | q
  · simp [czMatrixT_def]
  · refine p.succAboveCases ?_ ?_ q <;> simp [czMatrixT_def]

private lemma czMatrixK_mul_submatrix_eq_one {D U nc A d : Type*}
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq nc] [DecidableEq A] [DecidableEq d]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (FD : Matrix nc D ℝ)
    (YA : Matrix A D ℝ) (ZA : Matrix D d ℝ)
    (e : (d ⊕ (nc ⊕ A)) ≃ D) {Kinv : Matrix D D ℝ}
    (hK1 : kktSquareMatrix e GD Qtilde FD YA ZA * Kinv = 1) :
    czMatrixK GD Qtilde FD YA ZA * Kinv.submatrix id e = 1 := by
  ext r c
  have hcell := congrFun₂ hK1 (e r) (e c)
  simp only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] at hcell
  rw [Matrix.mul_apply, Matrix.one_apply, ← hcell]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [kktSquareMatrix_def, kktBlockMatrix_def, czMatrixK_def]

/-- **Tolerance-aware soundness of Algorithm 2**: for any nonnegative tolerance `0 ≤ ε`, whenever
`czRecursiveStep` succeeds with `some res` from valid parent invariants `(ZA, KinvA, TpinvA)`,
`res.ZAbar` spans `ker T_Abarᵀ` with injective `mulVec`,
`res.ZAbarᵀ * GDᵀ * Qtilde * GD * res.ZAbar` is positive definite, `res.KinvAbar` is the two-sided
inverse of `kktSquareMatrix ebar ...`, `res.Labar.halfspacePolyhedron res.labar =
czCriticalRegion ...`, and `res.TpinvAbar = (czMatrixT FD YAbar).pinv` whenever the Greville
residual either vanishes (`c = 0`) or exceeds `ε` in Euclidean norm. -/
theorem czRecursiveStep_sound_tol {D U n nc Ibar : Type*} {nA d : ℕ}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc] [DecidableEq nc]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix (Fin nA) D ℝ) (YIbar : Matrix Ibar D ℝ)
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (ZA : Matrix D (Fin (d + 1)) ℝ) (KinvA : Matrix D D ℝ)
    (TpinvA : Matrix (nc ⊕ Fin nA) D ℝ)
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : Fin (d + 1) → ℝ, ZA *ᵥ v = z)
    (hZ_inj : Function.Injective ZA.mulVec)
    (hKA1 : kktSquareMatrix e GD Qtilde FD YA ZA * KinvA = 1)
    (hKA2 : KinvA * kktSquareMatrix e GD Qtilde FD YA ZA = 1)
    (hTpinvA : TpinvA = (czMatrixT FD YA).pinv)
    {res : CZRecursiveStepResult D n nc nA d Ibar}
    (hstep : czRecursiveStep GD Qtilde Htilde cD FD θ1D θ2D YA YIbar e ebar
      ZA KinvA TpinvA y j p ε = some res) :
    let YAbar := (fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id
    let KinvAbar_block := res.KinvAbar.submatrix id ebar
    let κ1bar := czKappa1 (A := Fin (nA + 1)) GD Qtilde cD θ1D res.ZAbar
    let κ2bar := czKappa2 (A := Fin (nA + 1)) GD Htilde θ2D res.ZAbar
    let c := y - czMatrixT FD YA *ᵥ (TpinvA *ᵥ y)
    (∀ z : D → ℝ, (czMatrixT FD YAbar)ᵀ *ᵥ z = 0 ↔ ∃ w : Fin d → ℝ, res.ZAbar *ᵥ w = z) ∧
      Function.Injective res.ZAbar.mulVec ∧
      (res.ZAbarᵀ * GDᵀ * Qtilde * GD * res.ZAbar).PosDef ∧
      kktSquareMatrix ebar GD Qtilde FD YAbar res.ZAbar * res.KinvAbar = 1 ∧
      res.KinvAbar * kktSquareMatrix ebar GD Qtilde FD YAbar res.ZAbar = 1 ∧
      czMatrixK GD Qtilde FD YAbar res.ZAbar * KinvAbar_block = 1 ∧
      ((c = 0 ∨ ε < Real.sqrt (c ⬝ᵥ c)) → res.TpinvAbar = (czMatrixT FD YAbar).pinv) ∧
      res.Labar.halfspacePolyhedron res.labar =
        czCriticalRegion YIbar KinvAbar_block κ1bar κ2bar res.SAbar res.sAbar := by
  classical
  rw [czRecursiveStep_def] at hstep
  dsimp only at hstep
  split_ifs at hstep with hcond
  cases hstep
  obtain ⟨hyz, hPD, hεeig⟩ := hcond
  dsimp only
  have hZ_rows : ∀ z : D → ℝ, fromRows FD YA *ᵥ z = 0 ↔ ∃ v : Fin (d + 1) → ℝ, ZA *ᵥ v = z := by
    intro z; rw [← czMatrixT_transpose_eq_fromRows]; exact hZ_ker z
  have hker_base := range_mul_sparseKernelMatrix_eq_ker_inter_fromRows hZ_rows y hyz
  have hker_bar : ∀ z : D → ℝ,
      (czMatrixT FD
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id))ᵀ *ᵥ z = 0 ↔
        ∃ w : Fin d → ℝ, (ZA * sparseKernelMatrix (y ᵥ* ZA) j) *ᵥ w = z := by
    intro z
    rw [czMatrixT_transpose_eq_fromRows, ← hker_base z]
    have hsub_row : ∀ q : Fin (nA + 1),
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id *ᵥ z) q =
          (fromRows YA (replicateRow Unit y) *ᵥ z) ((insertActiveEquiv p).symm q) := fun _ ↦ rfl
    constructor
    · intro h
      ext (r | (a | u))
      · exact congr_fun h (Sum.inl r)
      · have h1 := congr_fun h (Sum.inr (p.succAbove a))
        simpa only [Matrix.fromRows_mulVec, Sum.elim_inr, hsub_row,
          insertActiveEquiv_symm_apply_succAbove, Sum.elim_inl, Pi.zero_apply] using h1
      · cases u
        have h1 := congr_fun h (Sum.inr p)
        simpa only [Matrix.fromRows_mulVec, Sum.elim_inr, hsub_row,
          insertActiveEquiv_symm_apply_self, Pi.zero_apply] using h1
    · intro h
      ext (r | q)
      · exact congr_fun h (Sum.inl r)
      · refine p.succAboveCases ?_ ?_ q
        · have h1 := congr_fun h (Sum.inr (Sum.inr ()))
          simpa only [Matrix.fromRows_mulVec, Sum.elim_inr, hsub_row,
            insertActiveEquiv_symm_apply_self, Pi.zero_apply] using h1
        · intro a
          have h1 := congr_fun h (Sum.inr (Sum.inl a))
          simpa only [Matrix.fromRows_mulVec, Sum.elim_inr, hsub_row,
            insertActiveEquiv_symm_apply_succAbove, Sum.elim_inl, Pi.zero_apply] using h1
  have hK_unit : IsUnit (kktSquareMatrix e GD Qtilde FD YA ZA) :=
    ⟨⟨kktSquareMatrix e GD Qtilde FD YA ZA, KinvA, hKA1, hKA2⟩, rfl⟩
  have hKinv_eq : (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ = KinvA :=
    Matrix.inv_eq_right_inv hKA1
  have hcap_det_ne : ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA *
        (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id).det ≠
      0 :=
    det_ne_zero_of_lt_czMinEigenvalueMod _ hε hεeig
  have hcap_unit : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) *
        (kktSquareMatrix e GD Qtilde FD YA ZA)⁻¹ *
        (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id) := by
    rw [hKinv_eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr hcap_det_ne.isUnit
  have hKbar_unit : IsUnit (kktSquareMatrix ebar GD Qtilde FD
      ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
      (ZA * sparseKernelMatrix (y ᵥ* ZA) j)) :=
    (isUnit_kktSquareMatrix_appendRow_iff e ebar GD Qtilde FD YA ZA hK_unit y j p).mpr hcap_unit
  have hinv_bar : (kktSquareMatrix ebar GD Qtilde FD
      ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
      (ZA * sparseKernelMatrix (y ᵥ* ZA) j))⁻¹ =
      (KinvA - KinvA *
        (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA *
            (kktUpdateU (ρ := nc ⊕ Fin nA) j
              (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id)⁻¹ *
        kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA) *
      (rowPermMatrix (kktSquarePerm e ebar j p))ᵀ := by
    rw [inv_kktSquareMatrix_appendRow e ebar GD Qtilde FD YA ZA hK_unit y j p hcap_unit, hKinv_eq]
  have hKbar1 : kktSquareMatrix ebar GD Qtilde FD
      ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
      (ZA * sparseKernelMatrix (y ᵥ* ZA) j) *
      ((KinvA - KinvA *
        (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA *
            (kktUpdateU (ρ := nc ⊕ Fin nA) j
              (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id)⁻¹ *
        kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA) *
      (rowPermMatrix (kktSquarePerm e ebar j p))ᵀ) = 1 := by
    rw [← hinv_bar]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKbar_unit)
  have hKbar2 : ((KinvA - KinvA *
        (kktUpdateU (ρ := nc ⊕ Fin nA) j (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
          kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA *
            (kktUpdateU (ρ := nc ⊕ Fin nA) j
              (sparseKernelRow (y ᵥ* ZA) j)).submatrix e.symm id)⁻¹ *
        kktUpdateW y ((ZAᵀ * GDᵀ * Qtilde * GD) j) * KinvA) *
      (rowPermMatrix (kktSquarePerm e ebar j p))ᵀ) *
      kktSquareMatrix ebar GD Qtilde FD
        ((fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id)
        (ZA * sparseKernelMatrix (y ᵥ* ZA) j) = 1 := by
    rw [← hinv_bar]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hKbar_unit)
  have hTpinv_eq :
      (y - czMatrixT FD YA *ᵥ (TpinvA *ᵥ y) = 0 ∨
          ε < Real.sqrt ((y - czMatrixT FD YA *ᵥ (TpinvA *ᵥ y)) ⬝ᵥ
            (y - czMatrixT FD YA *ᵥ (TpinvA *ᵥ y)))) →
        (czGrevilleStepFromPinvTol (czMatrixT FD YA) TpinvA y ε).submatrix
          ((Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm).trans
            (Equiv.sumAssoc nc (Fin nA) Unit).symm) id =
          (czMatrixT FD
            ((fromRows YA (replicateRow Unit y)).submatrix
              (insertActiveEquiv p).symm id)).pinv := by
    intro hbranch
    subst hTpinvA
    rw [czMatrixT_insert_eq_submatrix]
    have hsub : (Matrix.fromCols (czMatrixT FD YA) (Matrix.replicateCol Unit y)).submatrix id
        ((Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm).trans
          (Equiv.sumAssoc nc (Fin nA) Unit).symm) =
        (Matrix.fromCols (czMatrixT FD YA) (Matrix.replicateCol Unit y)).submatrix
          (Equiv.refl D)
          ((Equiv.sumCongr (Equiv.refl nc) (insertActiveEquiv p).symm).trans
            (Equiv.sumAssoc nc (Fin nA) Unit).symm) := rfl
    rw [hsub, Matrix.pinv_submatrix, Matrix.pinv_fromCols_replicateCol,
      czGrevilleStepFromPinvTol_eq_grevillePinvAppend_of_branch _ _ hε hbranch]
    rfl
  refine ⟨hker_bar, mulVec_mul_sparseKernelMatrix_injective hZ_inj _ j, hPD,
    hKbar1, hKbar2, czMatrixK_mul_submatrix_eq_one _ _ _ _ _ ebar hKbar1, hTpinv_eq,
    (czCriticalRegion_eq_halfspacePolyhedron _ _ _ _ _ _).symm⟩

/-- **Exact soundness of Algorithm 2 (`ε = 0`)**: whenever `czRecursiveStep` succeeds with
`some res` at tolerance `ε = 0` from valid parent invariants `(ZA, KinvA, TpinvA)`, `res.ZAbar`
spans `ker T_Abarᵀ` with injective `mulVec`, `res.ZAbarᵀ * GDᵀ * Qtilde * GD * res.ZAbar` is
positive definite, `res.KinvAbar` is the two-sided inverse of `kktSquareMatrix ebar ...`,
`res.TpinvAbar = T_Abar.pinv`, and `res.Labar.halfspacePolyhedron res.labar =
czCriticalRegion ...`. -/
theorem czRecursiveStep_sound {D U n nc Ibar : Type*} {nA d : ℕ}
    [Fintype D] [DecidableEq D] [Fintype U] [Fintype n] [Fintype nc] [DecidableEq nc]
    (GD : Matrix U D ℝ) (Qtilde : Matrix U U ℝ) (Htilde : Matrix n U ℝ) (cD : U → ℝ)
    (FD : Matrix nc D ℝ) (θ1D : nc → ℝ) (θ2D : Matrix nc n ℝ)
    (YA : Matrix (Fin nA) D ℝ) (YIbar : Matrix Ibar D ℝ)
    (e : (Fin (d + 1) ⊕ (nc ⊕ Fin nA)) ≃ D)
    (ebar : (Fin d ⊕ (nc ⊕ Fin (nA + 1))) ≃ D)
    (ZA : Matrix D (Fin (d + 1)) ℝ) (KinvA : Matrix D D ℝ)
    (TpinvA : Matrix (nc ⊕ Fin nA) D ℝ)
    (y : D → ℝ) (j : Fin (d + 1)) (p : Fin (nA + 1)) {ε : ℝ} (hε : ε = 0)
    (hZ_ker : ∀ z : D → ℝ, (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : Fin (d + 1) → ℝ, ZA *ᵥ v = z)
    (hZ_inj : Function.Injective ZA.mulVec)
    (hKA1 : kktSquareMatrix e GD Qtilde FD YA ZA * KinvA = 1)
    (hKA2 : KinvA * kktSquareMatrix e GD Qtilde FD YA ZA = 1)
    (hTpinvA : TpinvA = (czMatrixT FD YA).pinv)
    {res : CZRecursiveStepResult D n nc nA d Ibar}
    (hstep : czRecursiveStep GD Qtilde Htilde cD FD θ1D θ2D YA YIbar e ebar
      ZA KinvA TpinvA y j p ε = some res) :
    let YAbar := (fromRows YA (replicateRow Unit y)).submatrix (insertActiveEquiv p).symm id
    let KinvAbar_block := res.KinvAbar.submatrix id ebar
    let κ1bar := czKappa1 (A := Fin (nA + 1)) GD Qtilde cD θ1D res.ZAbar
    let κ2bar := czKappa2 (A := Fin (nA + 1)) GD Htilde θ2D res.ZAbar
    (∀ z : D → ℝ, (czMatrixT FD YAbar)ᵀ *ᵥ z = 0 ↔ ∃ w : Fin d → ℝ, res.ZAbar *ᵥ w = z) ∧
      Function.Injective res.ZAbar.mulVec ∧
      (res.ZAbarᵀ * GDᵀ * Qtilde * GD * res.ZAbar).PosDef ∧
      kktSquareMatrix ebar GD Qtilde FD YAbar res.ZAbar * res.KinvAbar = 1 ∧
      res.KinvAbar * kktSquareMatrix ebar GD Qtilde FD YAbar res.ZAbar = 1 ∧
      czMatrixK GD Qtilde FD YAbar res.ZAbar * KinvAbar_block = 1 ∧
      res.TpinvAbar = (czMatrixT FD YAbar).pinv ∧
      res.Labar.halfspacePolyhedron res.labar =
        czCriticalRegion YIbar KinvAbar_block κ1bar κ2bar res.SAbar res.sAbar := by
  subst hε
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := czRecursiveStep_sound_tol GD Qtilde Htilde cD FD θ1D
    θ2D YA YIbar e ebar ZA KinvA TpinvA y j p le_rfl hZ_ker hZ_inj hKA1 hKA2 hTpinvA hstep
  refine ⟨h1, h2, h3, h4, h5, h6, h7 ?_, h8⟩
  by_cases hc : y - czMatrixT FD YA *ᵥ (TpinvA *ᵥ y) = 0
  · exact Or.inl hc
  · right
    rw [Real.sqrt_pos, lt_iff_le_and_ne]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _,
      Ne.symm (mt dotProduct_self_eq_zero.mp hc)⟩

end ExplicitMPCAlgorithm

/-! ### Section 6: Joint Non-Vacuity Witness for Proposition 4.1 -/

section JointNonVacuity

/-- Local decidable equality shortcut for the 3-generator lifted index type `czGenIdx`. -/
@[nolint defsWithUnderscore]
local instance instDecidableEqCZGenIdx (N : ℕ) :
    DecidableEq (czGenIdx N (Fin 1) (Fin 1) (Fin 1)) :=
  inferInstance

/-- Local decidable equality shortcut for the lifted equality index type `czEqIdx`. -/
@[nolint defsWithUnderscore]
local instance instDecidableEqCZEqIdx (N : ℕ) :
    DecidableEq (czEqIdx N (Fin 1) Empty) :=
  inferInstance

private lemma czProp6_hK1 :
    let N : ℕ := 1
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qtilde : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let GU : Matrix (Fin 1) (Fin 1) ℝ := 1
    let GX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let GT : Matrix (Fin 1) (Fin 1) ℝ := 1
    let FT : Matrix Empty (Fin 1) ℝ := 0
    let Aset : Set (czGenIdx N (Fin 1) (Fin 1) (Fin 1) ⊕ czGenIdx N (Fin 1) (Fin 1) (Fin 1)) := ∅
    let ZA : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1)) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ match r with
        | Sum.inl (Sum.inl _) => 1
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr _ => 1
    let Kinv : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))
        (Fin 1 ⊕ (czEqIdx N (Fin 1) Empty ⊕ Aset)) ℝ :=
      Matrix.of fun r c ↦ match r, c with
        | Sum.inl (Sum.inl _), Sum.inl _ => 1
        | Sum.inl (Sum.inr _), Sum.inr (Sum.inl (Sum.inl (Sum.inl _))) => -1
        | Sum.inr _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr (Sum.inl (Sum.inl (Sum.inr _))) => -1
        | _, _ => 0
    czMatrixK (czGenD N (Fin 1) (Fin 1) GU) Qtilde (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset) ZA * Kinv = 1 := by
  intro N Ad Bd Qtilde GU GX GT FT Aset ZA Kinv
  ext (e | (((p | r) | k) | ⟨_, ha⟩)) (e' | (((p' | r') | k') | ⟨_, ha'⟩))
  · fin_cases e; fin_cases e'
    simp [N, Qtilde, GU, ZA, czMatrixK_def, czGenD_def, Kinv, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type]
  · rcases p' with ⟨i', j'⟩; fin_cases e; fin_cases i'; fin_cases j'
    simp [N, Qtilde, GU, ZA, czMatrixK_def, czGenD_def, Kinv, Matrix.mul_apply,
      Fintype.sum_sum_type]
  · fin_cases e; fin_cases r'
    simp [N, Qtilde, GU, ZA, czMatrixK_def, czGenD_def, Kinv, Matrix.mul_apply,
      Fintype.sum_sum_type]
  · exact Empty.elim k'
  · exact False.elim ha'
  · rcases p with ⟨i, j⟩; fin_cases i; fin_cases j; fin_cases e'
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixK_def, czConMatD_def, Kinv,
      Matrix.mul_apply, Fintype.sum_sum_type]
  · rcases p with ⟨i, j⟩; rcases p' with ⟨i', j'⟩
    fin_cases i; fin_cases j; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixK_def, czConMatD_def, Kinv,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · rcases p with ⟨i, j⟩; fin_cases i; fin_cases j; fin_cases r'
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixK_def, czConMatD_def, Kinv,
      Matrix.mul_apply, Fintype.sum_sum_type]
  · exact Empty.elim k'
  · exact False.elim ha'
  · fin_cases r; fin_cases e'
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixK_def, czConMatD_def, Kinv,
      Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · rcases p' with ⟨i', j'⟩; fin_cases r; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixK_def, czConMatD_def, Kinv,
      Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases r; fin_cases r'
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixK_def, czConMatD_def, Kinv,
      Matrix.mul_apply, Fintype.sum_sum_type]
  · exact Empty.elim k'
  · exact False.elim ha'
  · exact Empty.elim k
  · exact Empty.elim k
  · exact Empty.elim k
  · exact Empty.elim k
  · exact Empty.elim k
  · exact False.elim ha
  · exact False.elim ha
  · exact False.elim ha
  · exact False.elim ha
  · exact False.elim ha

private lemma czProp6_hK2 :
    let N : ℕ := 1
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qtilde : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let GU : Matrix (Fin 1) (Fin 1) ℝ := 1
    let GX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let GT : Matrix (Fin 1) (Fin 1) ℝ := 1
    let FT : Matrix Empty (Fin 1) ℝ := 0
    let Aset : Set (czGenIdx N (Fin 1) (Fin 1) (Fin 1) ⊕ czGenIdx N (Fin 1) (Fin 1) (Fin 1)) := ∅
    let ZA : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1)) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ match r with
        | Sum.inl (Sum.inl _) => 1
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr _ => 1
    let Kinv : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))
        (Fin 1 ⊕ (czEqIdx N (Fin 1) Empty ⊕ Aset)) ℝ :=
      Matrix.of fun r c ↦ match r, c with
        | Sum.inl (Sum.inl _), Sum.inl _ => 1
        | Sum.inl (Sum.inr _), Sum.inr (Sum.inl (Sum.inl (Sum.inl _))) => -1
        | Sum.inr _, Sum.inl _ => 1
        | Sum.inr _, Sum.inr (Sum.inl (Sum.inl (Sum.inr _))) => -1
        | _, _ => 0
    Kinv * czMatrixK (czGenD N (Fin 1) (Fin 1) GU) Qtilde (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset) ZA = 1 := by
  intro N Ad Bd Qtilde GU GX GT FT Aset ZA Kinv
  ext ((⟨i, j⟩ | ⟨i, j⟩) | k) ((⟨i', j'⟩ | ⟨i', j'⟩) | k')
  · fin_cases i; fin_cases j; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · fin_cases i; fin_cases j; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j; fin_cases k'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · fin_cases i; fin_cases j; fin_cases k'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases k; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · fin_cases k; fin_cases i'; fin_cases j'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases k; fin_cases k'
    simp [N, Ad, Bd, Qtilde, GU, GX, GT, FT, ZA, czMatrixK_def, czGenD_def,
      czConMatD_def, Kinv, Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Section 6 joint non-vacuity (`czProposition6_nonvacuous`)**: constructs a concrete
rank-deficient lifted constrained-zonotope mpQP ($N = 1, n = 1, m = 1, g_{\mathcal{U}} = 1,
g_{\mathcal{X}} = 1, g_{\mathcal{T}} = 1, c_{\mathcal{T}} = 0, \mathbb{A} = \emptyset$) with a
nontrivial 1-dimensional null space $Z_{(\mathbb{A})} \in \mathbb{R}^{3 \times 1}$ verifying all
hypotheses of both `isMinOn_mpqpObj_of_mem_czCriticalRegion` and
`eq_czOptGenLaw_of_mem_czCriticalRegionStrict` simultaneously, including $\tilde{Q} \succ 0$, rank
deficiency of $G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}}$, nontrivial positive definiteness
of the reduced Hessian $Z_{(\mathbb{A})}^\top G_{\mathcal{D}}^\top \tilde{Q} G_{\mathcal{D}}
Z_{(\mathbb{A})}$, null-space span $\mathrm{range}\, Z_{(\mathbb{A})} = \ker T_{(\mathbb{A})}^\top$,
injectivity of $T_{(\mathbb{A})}$, two-sided KKT matrix inverse, nonemptiness of
$\mathrm{CR}_{(\mathbb{A})}^{\circ}$, and global optimality of `czOptInputLaw`. -/
theorem czProposition6_nonvacuous :
    let N : ℕ := 1
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Qtilde : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let Htilde : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := 0
    let cU : Fin 1 → ℝ := 0
    let GU : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cX : Fin 1 → ℝ := 0
    let GX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let cTvec : Fin 1 → ℝ := 0
    let GT : Matrix (Fin 1) (Fin 1) ℝ := 1
    let FT : Matrix Empty (Fin 1) ℝ := 0
    let θT : Empty → ℝ := 0
    let Aset : Set (czGenIdx N (Fin 1) (Fin 1) (Fin 1) ⊕ czGenIdx N (Fin 1) (Fin 1) (Fin 1)) := ∅
    let ZA : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1)) (Fin 1) ℝ :=
      Matrix.of fun r _ ↦ match r with
        | Sum.inl (Sum.inl _) => 1
        | Sum.inl (Sum.inr _) => 0
        | Sum.inr _ => 1
    ∃ (Kinv : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))
        (Fin 1 ⊕ (czEqIdx N (Fin 1) Empty ⊕ Aset)) ℝ),
      let cD := czCenterD N cU
      let GD := czGenD N (Fin 1) (Fin 1) GU
      let FD := czConMatD N Ad Bd GU GX GT FT
      let θ1D := czTheta1D N Ad Bd cU cX cTvec θT
      let θ2D := czTheta2D N Ad Empty
      let YA := activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset
      let YI := inactiveRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset
      let κ1 := czKappa1 (A := Aset) GD Qtilde cD θ1D ZA
      let κ2 := czKappa2 (A := Aset) GD Htilde θ2D ZA
      let SA := czMatrixS GD Qtilde Htilde (czMatrixT FD YA).pinv Kinv κ2
      let sA := czVecs GD Qtilde cD (czMatrixT FD YA).pinv Kinv κ1
      Qtilde.PosDef ∧
      (∃ v : czGenIdx N (Fin 1) (Fin 1) (Fin 1) → ℝ, v ≠ 0 ∧ (GDᵀ * Qtilde * GD) *ᵥ v = 0) ∧
      Function.Injective ZA.mulVec ∧
      (ZAᵀ * GDᵀ * Qtilde * GD * ZA).PosDef ∧
      (∀ z : czGenIdx N (Fin 1) (Fin 1) (Fin 1) → ℝ,
        (czMatrixT FD YA)ᵀ *ᵥ z = 0 ↔ ∃ v : Fin 1 → ℝ, ZA *ᵥ v = z) ∧
      Function.Injective (czMatrixT FD YA).mulVec ∧
      czMatrixK GD Qtilde FD YA ZA * Kinv = 1 ∧
      Kinv * czMatrixK GD Qtilde FD YA ZA = 1 ∧
      (∀ z ≠ 0, FD *ᵥ z = 0 → YA *ᵥ z = 0 → 0 < z ⬝ᵥ ((GDᵀ * Qtilde * GD) *ᵥ z)) ∧
      (czCriticalRegionStrict YI Kinv κ1 κ2 SA sA).Nonempty ∧
      ∀ x₀ ∈ czCriticalRegion YI Kinv κ1 κ2 SA sA,
        czOptInputLaw cD GD Kinv κ1 κ2 x₀ ∈
            czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀ ∧
          IsMinOn (mpqpObj Qtilde Htilde x₀)
            (czMpcFeasibleSet N Ad Bd cU GU cX GX cTvec GT FT θT x₀)
            (czOptInputLaw cD GD Kinv κ1 κ2 x₀) := by
  intro N Ad Bd Qtilde Htilde cU GU cX GX cTvec GT FT θT Aset ZA
  let Kinv : Matrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))
      (Fin 1 ⊕ (czEqIdx N (Fin 1) Empty ⊕ Aset)) ℝ :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl (Sum.inl _), Sum.inl _ => 1
      | Sum.inl (Sum.inr _), Sum.inr (Sum.inl (Sum.inl (Sum.inl _))) => -1
      | Sum.inr _, Sum.inl _ => 1
      | Sum.inr _, Sum.inr (Sum.inl (Sum.inl (Sum.inr _))) => -1
      | _, _ => 0
  have hZA_inj : Function.Injective ZA.mulVec := by
    intro v₁ v₂ h
    ext k; fin_cases k
    have h0 := congr_fun h (Sum.inl (Sum.inl (0, 0)))
    simpa [ZA, mulVec, dotProduct] using h0
  have hred_eq : ZAᵀ * (czGenD N (Fin 1) (Fin 1) GU)ᵀ * Qtilde *
      czGenD N (Fin 1) (Fin 1) GU * ZA = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [N, Qtilde, GU, ZA, czGenD_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
  have hred_pd : (ZAᵀ * (czGenD N (Fin 1) (Fin 1) GU)ᵀ * Qtilde *
      czGenD N (Fin 1) (Fin 1) GU * ZA).PosDef := by
    rw [hred_eq]; exact PosDef.one
  have hZ_ker : ∀ z : czGenIdx N (Fin 1) (Fin 1) (Fin 1) → ℝ,
      (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
        (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset))ᵀ *ᵥ z = 0 ↔
        ∃ v : Fin 1 → ℝ, ZA *ᵥ v = z := by
    intro z
    rw [czMatrixT_transpose_mulVec_eq_zero_iff]
    constructor
    · rintro ⟨hF, _⟩
      have h0 := congr_fun hF (Sum.inl (Sum.inl (0, 0)))
      have h1 := congr_fun hF (Sum.inl (Sum.inr 0))
      simp [N, Ad, Bd, GU, GX, GT, FT, czConMatD_def, mulVec, dotProduct, Matrix.mul_apply,
        Fintype.sum_sum_type, Fintype.sum_prod_type] at h0 h1
      refine ⟨fun _ ↦ z (Sum.inl (Sum.inl (0, 0))), ?_⟩
      ext ((⟨i, j⟩ | ⟨i, j⟩) | k)
      · fin_cases i; fin_cases j; simp [ZA, mulVec, dotProduct]
      · fin_cases i; fin_cases j; simp [ZA, mulVec, dotProduct]; linarith
      · fin_cases k; simp [ZA, mulVec, dotProduct]; linarith
    · rintro ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · ext ((⟨i, j⟩ | r) | k)
        · fin_cases i; fin_cases j
          simp [N, Ad, Bd, GU, GX, GT, FT, ZA, czConMatD_def, mulVec, dotProduct, Matrix.mul_apply,
            Fintype.sum_sum_type]
        · fin_cases r
          simp [N, Ad, Bd, GU, GX, GT, FT, ZA, czConMatD_def, mulVec, dotProduct, Matrix.mul_apply,
            Fintype.sum_sum_type, Fintype.sum_prod_type]
        · exact Empty.elim k
      · ext ⟨_, ha⟩; exact False.elim ha
  have hT_inj : Function.Injective
      (czMatrixT (czConMatD N Ad Bd GU GX GT FT)
        (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset)).mulVec := by
    intro v₁ v₂ hv
    have h0 := congr_fun hv (Sum.inl (Sum.inl (0, 0)))
    have h1 := congr_fun hv (Sum.inl (Sum.inr (0, 0)))
    simp [N, Ad, Bd, GU, GX, GT, FT, czMatrixT_def, czConMatD_def, activeRows_def,
      mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type] at h0 h1
    ext (((⟨i, j⟩ | r) | k) | ⟨_, ha⟩)
    · have hi0 : i = 0 := Subsingleton.elim i 0
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hi0; subst hj0; linarith
    · have hr0 : r = 0 := Subsingleton.elim r 0
      subst hr0; linarith
    · exact Empty.elim k
    · exact False.elim ha
  have hK1 : czMatrixK (czGenD N (Fin 1) (Fin 1) GU) Qtilde (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset) ZA * Kinv = 1 :=
    czProp6_hK1
  have hK2 : Kinv * czMatrixK (czGenD N (Fin 1) (Fin 1) GU) Qtilde (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset) ZA = 1 :=
    czProp6_hK2
  refine ⟨Kinv, PosDef.one, ?_, hZA_inj, hred_pd, hZ_ker, hT_inj, hK1, hK2, ?_, ?_, ?_⟩
  · let v : czGenIdx N (Fin 1) (Fin 1) (Fin 1) → ℝ :=
      Sum.elim (Sum.elim 0 (fun _ ↦ 1)) 0
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have h1 := congr_fun hv0 (Sum.inl (Sum.inr (0, 0)))
      simp [v] at h1
    · ext ((⟨i, j⟩ | ⟨i, j⟩) | k)
      · fin_cases i; fin_cases j
        simp [N, Qtilde, GU, v, czGenD_def, mulVec, dotProduct, Matrix.mul_apply]
      · fin_cases i; fin_cases j
        simp [N, Qtilde, GU, v, czGenD_def, mulVec, dotProduct, Matrix.mul_apply]
      · fin_cases k
        simp [N, Qtilde, GU, v, czGenD_def, mulVec, dotProduct, Matrix.mul_apply]
  · exact (posDef_reducedHessian_iff (czGenD N (Fin 1) (Fin 1) GU) PosDef.one
      (czConMatD N Ad Bd GU GX GT FT)
      (activeRows (hypercubeMatrix (czGenIdx N (Fin 1) (Fin 1) (Fin 1))) Aset)
      hZA_inj hZ_ker).mp hred_pd
  · rw [czCriticalRegionStrict_def]
    refine ⟨0, fun i ↦ ?_, fun a ↦ False.elim a.2⟩
    simp [N, cU, cX, cTvec, θT, czKappa1_def, czTheta1D_def, ZA, Kinv,
      mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · intro x₀ hx₀
    exact isMinOn_mpqpObj_of_mem_czCriticalRegion (N := N) (Ad := Ad) (Bd := Bd)
      (hQ := PosDef.one.posSemidef) (Htilde := Htilde) (cU := cU) (GU := GU) (cX := cX)
      (GX := GX) (cTvec := cTvec) (GT := GT) (FT := FT) (θT := θT)
      Aset ZA Kinv hZ_ker hK1 hx₀

end JointNonVacuity

attribute [nolint defsWithUnderscore]
  czBitXor czIsValidIndicator czActiveSetOfIndicator czActiveCount czUnconstrainedCoords
  czActivateLowerIndicator czActivateUpperIndicator czCandidateChildren czGrevilleStepFromPinv
  czGrevilleStepFromPinvTol czMatrixSpectrum czMinEigenvalueMod czRecursiveStep
  CZRecursiveStepResult.ZAbar CZRecursiveStepResult.KinvAbar CZRecursiveStepResult.TpinvAbar
  CZRecursiveStepResult.SAbar CZRecursiveStepResult.sAbar CZRecursiveStepResult.Labar
  CZRecursiveStepResult.labar

end Papers.arxiv_2511_02433
