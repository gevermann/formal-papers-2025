module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_14567.CommonCause
public import Papers.arxiv_2501_14567.FiniteObstruction
public import Papers.arxiv_2501_14567.QuantumLogic

import Mathlib.Order.Atoms.Finite

/-!
# Quantum Common Causes and the Finite Quantum-Logic Obstruction

This module defines Reichenbach's common cause relation and common cause completeness on quantum
logics (`OrthomodularLattice` equipped with `OrthoProbMeasure`), bridges them to the Boolean
notions along `toOrthoProbMeasure`, and formalizes the finite quantum-logic obstruction from Section
3 of Dominika Burešová, *"A countable Boolean algebra that is Reichenbach's common cause complete"*
(`arXiv:2501.14567v1`, line 231):

1. **Quantum common causes and completeness**: `IsQuantumCommonCause`,
   `IsQuantumCommonCauseComplete`, `IsQuantumTriviallyCommonCauseComplete`,
   `IsQuantumNontriviallyCommonCauseComplete`, Reichenbach's covariance positivity theorem
   `IsQuantumCommonCause.cov_pos`, and the `toOrthoProbMeasure` equivalence lemmas.
2. **Finite quantum-logic obstruction**: no finite orthomodular lattice with a strictly positive
   state can be nontrivially quantum common cause complete (`lt_and_lt_of_isQuantumCommonCause_...`,
   `isQuantumTriviallyCommonCauseComplete_of_finite_of_strictPos`,
   `not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos`), together with the
   16-element finite sharpness witness `toOrthoProbMeasure finFourSplitProb` when strict positivity
   is dropped (`finFourSplitProb_quantum_nontriviallyCCC`).

## Main declarations

- `Papers.arxiv_2501_14567.IsQuantumCommonCause`,
  `Papers.arxiv_2501_14567.IsQuantumCommonCause.symm`,
  `Papers.arxiv_2501_14567.IsQuantumCommonCause.cov_pos`,
  `Papers.arxiv_2501_14567.IsQuantumCommonCauseComplete`,
  `Papers.arxiv_2501_14567.IsQuantumTriviallyCommonCauseComplete`,
  `Papers.arxiv_2501_14567.IsQuantumNontriviallyCommonCauseComplete`
- `Papers.arxiv_2501_14567.lt_and_lt_of_isQuantumCommonCause_of_le_of_strictPos`,
  `Papers.arxiv_2501_14567.isQuantumTriviallyCommonCauseComplete_of_finite_of_strictPos`,
  `Papers.arxiv_2501_14567.not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos`,
  `Papers.arxiv_2501_14567.finFourSplitProb_quantum_nontriviallyCCC`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Section 3, line 231):
  - Finite quantum-logic obstruction remark (`main.tex` line 231):
    `IsQuantumCommonCause`, `IsQuantumCommonCauseComplete`,
    `IsQuantumTriviallyCommonCauseComplete`, `IsQuantumNontriviallyCommonCauseComplete`,
    `isQuantumTriviallyCommonCauseComplete_of_finite_of_strictPos`,
    `not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos`,
    `finFourSplitProb_quantum_nontriviallyCCC`.

## Formalization Notes

1. **Strict positivity in the finite quantum-logic remark (`arXiv:2501.14567v1`, `main.tex` line
   231)**:
   The obstruction that finite quantum logics cannot be nontrivially common cause complete holds for
   every strictly positive state on a finite orthomodular lattice
   (`not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos`), while dropping strict
   positivity permits finite counterexamples (`toOrthoProbMeasure finFourSplitProb`, and the
   non-Boolean horizontal sum in `HorizontalSumQuantumLogic.lean`). See
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra InvolutionLattice

/-! ### Quantum common causes and finite quantum-logic obstruction -/

section QuantumCommonCause

variable {L : Type*} [OrthomodularLattice L]

/-- Reichenbach common cause relation on a quantum logic `(L, m)`: `c` is a common cause of `a`
and `b` if `a, b, c` are pairwise distinct, `c` commutes with both `a` and `b`, `0 < m c` and
`0 < m (inv c)`, and `(RCCP1)`–`(RCCP4)` hold. -/
@[nolint defsWithUnderscore]
def IsQuantumCommonCause (m : OrthoProbMeasure L) (a b c : L) : Prop :=
  a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
    Commutes a c ∧ Commutes b c ∧
    0 < m c ∧ 0 < m (inv c) ∧
    m.condProb (a ⊓ b) c = m.condProb a c * m.condProb b c ∧
    m.condProb (a ⊓ b) (inv c) = m.condProb a (inv c) * m.condProb b (inv c) ∧
    m.condProb a (inv c) < m.condProb a c ∧
    m.condProb b (inv c) < m.condProb b c

lemma isQuantumCommonCause_def (m : OrthoProbMeasure L) (a b c : L) :
    IsQuantumCommonCause m a b c =
      (a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
        Commutes a c ∧ Commutes b c ∧
        0 < m c ∧ 0 < m (inv c) ∧
        m.condProb (a ⊓ b) c = m.condProb a c * m.condProb b c ∧
        m.condProb (a ⊓ b) (inv c) = m.condProb a (inv c) * m.condProb b (inv c) ∧
        m.condProb a (inv c) < m.condProb a c ∧
        m.condProb b (inv c) < m.condProb b c) := by
  delta IsQuantumCommonCause
  exact (rfl : (IsQuantumCommonCause m a b c : Prop) = _)

@[simp, grind =]
lemma isQuantumCommonCause_iff (m : OrthoProbMeasure L) (a b c : L) :
    IsQuantumCommonCause m a b c ↔
      a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
        Commutes a c ∧ Commutes b c ∧
        0 < m c ∧ 0 < m (inv c) ∧
        m.condProb (a ⊓ b) c = m.condProb a c * m.condProb b c ∧
        m.condProb (a ⊓ b) (inv c) = m.condProb a (inv c) * m.condProb b (inv c) ∧
        m.condProb a (inv c) < m.condProb a c ∧
        m.condProb b (inv c) < m.condProb b c := by
  rw [isQuantumCommonCause_def m]

/-- Symmetry of `IsQuantumCommonCause` in the first two arguments. -/
theorem IsQuantumCommonCause.symm {m : OrthoProbMeasure L} {a b c : L}
    (h : IsQuantumCommonCause m a b c) : IsQuantumCommonCause m b a c := by
  rcases h with ⟨hab, hca, hcb, hac, hbc, hc, hc', h1, h2, h3, h4⟩
  exact ⟨hab.symm, hcb, hca, hbc, hac, hc, hc',
    by rw [inf_comm, h1, mul_comm], by rw [inf_comm, h2, mul_comm], h4, h3⟩

/-- Every quantum common cause implies positive covariance `0 < m.cov a b`. -/
theorem IsQuantumCommonCause.cov_pos {m : OrthoProbMeasure L} {a b c : L}
    (h : IsQuantumCommonCause m a b c) : 0 < m.cov a b := by
  rcases h with ⟨_, _, _, hac, hbc, hc, hc', h1, h2, h3, h4⟩
  rw [m.cov_eq_of_cond_indep hac hbc hc hc' h1 h2]
  exact mul_pos (mul_pos (mul_pos hc hc') (sub_pos.mpr h3)) (sub_pos.mpr h4)

/-- Quantum common cause completeness: every pair of distinct compatible positively correlated
events `a, b` admits a quantum common cause `c`. -/
@[nolint defsWithUnderscore]
def IsQuantumCommonCauseComplete (m : OrthoProbMeasure L) : Prop :=
  ∀ ⦃a b : L⦄, a ≠ b → Commutes a b → 0 < m.cov a b → ∃ c : L, IsQuantumCommonCause m a b c

lemma isQuantumCommonCauseComplete_def (m : OrthoProbMeasure L) :
    IsQuantumCommonCauseComplete m =
      (∀ ⦃a b : L⦄, a ≠ b → Commutes a b → 0 < m.cov a b →
        ∃ c : L, IsQuantumCommonCause m a b c) := by
  delta IsQuantumCommonCauseComplete
  exact (rfl : (IsQuantumCommonCauseComplete m : Prop) = _)

@[simp, grind =]
lemma isQuantumCommonCauseComplete_iff (m : OrthoProbMeasure L) :
    IsQuantumCommonCauseComplete m ↔
      ∀ a b : L, a ≠ b → Commutes a b → 0 < m.cov a b → ∃ c : L, IsQuantumCommonCause m a b c :=
  ⟨fun h a b hab hc hcov ↦ @h a b hab hc hcov, fun h a b hab hc hcov ↦ h a b hab hc hcov⟩

/-- Trivial quantum common cause completeness: no distinct compatible pair has positive
covariance. -/
@[nolint defsWithUnderscore]
def IsQuantumTriviallyCommonCauseComplete (m : OrthoProbMeasure L) : Prop :=
  ∀ ⦃a b : L⦄, a ≠ b → Commutes a b → m.cov a b ≤ 0

lemma isQuantumTriviallyCommonCauseComplete_def (m : OrthoProbMeasure L) :
    IsQuantumTriviallyCommonCauseComplete m =
      (∀ ⦃a b : L⦄, a ≠ b → Commutes a b → m.cov a b ≤ 0) := by
  delta IsQuantumTriviallyCommonCauseComplete
  exact (rfl : (IsQuantumTriviallyCommonCauseComplete m : Prop) = _)

@[simp, grind =]
lemma isQuantumTriviallyCommonCauseComplete_iff (m : OrthoProbMeasure L) :
    IsQuantumTriviallyCommonCauseComplete m ↔
      ∀ a b : L, a ≠ b → Commutes a b → m.cov a b ≤ 0 :=
  ⟨fun h a b hab hc ↦ @h a b hab hc, fun h a b hab hc ↦ h a b hab hc⟩

/-- Nontrivial quantum common cause completeness. -/
@[nolint defsWithUnderscore]
def IsQuantumNontriviallyCommonCauseComplete (m : OrthoProbMeasure L) : Prop :=
  IsQuantumCommonCauseComplete m ∧ ¬ IsQuantumTriviallyCommonCauseComplete m

lemma isQuantumNontriviallyCommonCauseComplete_def (m : OrthoProbMeasure L) :
    IsQuantumNontriviallyCommonCauseComplete m =
      (IsQuantumCommonCauseComplete m ∧ ¬ IsQuantumTriviallyCommonCauseComplete m) := by
  delta IsQuantumNontriviallyCommonCauseComplete
  exact (rfl : (IsQuantumNontriviallyCommonCauseComplete m : Prop) = _)

@[simp, grind =]
lemma isQuantumNontriviallyCommonCauseComplete_iff (m : OrthoProbMeasure L) :
    IsQuantumNontriviallyCommonCauseComplete m ↔
      IsQuantumCommonCauseComplete m ∧ ¬ IsQuantumTriviallyCommonCauseComplete m := by
  rw [isQuantumNontriviallyCommonCauseComplete_def m]

@[grind =]
lemma isQuantumCommonCause_toOrthoProbMeasure_iff {B : Type*} [BooleanAlgebra B]
    (p : ProbMeasure B) (a b c : B) :
    IsQuantumCommonCause (toOrthoProbMeasure p) a b c ↔ IsCommonCause p a b c := by
  simp [isQuantumCommonCause_iff, isCommonCause_iff]

@[grind =]
lemma isQuantumCommonCauseComplete_toOrthoProbMeasure_iff {B : Type*} [BooleanAlgebra B]
    (p : ProbMeasure B) :
    IsQuantumCommonCauseComplete (toOrthoProbMeasure p) ↔ IsCommonCauseComplete p := by
  simp [isQuantumCommonCauseComplete_iff, isCommonCauseComplete_iff]

@[grind =]
lemma isQuantumTriviallyCommonCauseComplete_toOrthoProbMeasure_iff {B : Type*} [BooleanAlgebra B]
    (p : ProbMeasure B) :
    IsQuantumTriviallyCommonCauseComplete (toOrthoProbMeasure p) ↔
      IsTriviallyCommonCauseComplete p := by
  simp [isQuantumTriviallyCommonCauseComplete_iff, isTriviallyCommonCauseComplete_iff]

@[grind =]
lemma isQuantumNontriviallyCommonCauseComplete_toOrthoProbMeasure_iff {B : Type*} [BooleanAlgebra B]
    (p : ProbMeasure B) :
    IsQuantumNontriviallyCommonCauseComplete (toOrthoProbMeasure p) ↔
      IsNontriviallyCommonCauseComplete p := by
  simp [isQuantumNontriviallyCommonCauseComplete_iff, isNontriviallyCommonCauseComplete_iff]

/-- Under a strictly positive state on an orthomodular lattice, any quantum common cause `c` of
comparable events `a ≤ b` satisfies `a < c < b`. -/
theorem lt_and_lt_of_isQuantumCommonCause_of_le_of_strictPos {m : OrthoProbMeasure L}
    (hm : m.IsStrictlyPositive) {a b c : L} (hab : a ≤ b) (hcc : IsQuantumCommonCause m a b c) :
    a < c ∧ c < b := by
  rcases hcc with ⟨_, hca, hcb, hac, _, hc, hc', h1, h2, h3, h4⟩
  have hab_inf : a ⊓ b = a := inf_eq_left.mpr hab
  have hac_pos : 0 < m.condProb a c := (m.condProb_nonneg a (inv c)).trans_lt h3
  have hbc_eq_one : m.condProb b c = 1 := by
    rw [hab_inf] at h1
    exact mul_left_cancel₀ hac_pos.ne' (h1.symm.trans (mul_one _).symm)
  have hcb_le : c ≤ b := by
    have hmap : m (b ⊓ c) = m c := by
      have hmul := m.mul_condProb b hc
      rw [hbc_eq_one, mul_one] at hmul
      exact hmul.symm
    exact inf_eq_right.mp (hm.eq_of_le_of_map_eq inf_le_right hmap)
  have hbc'_lt_one : m.condProb b (inv c) < 1 :=
    h4.trans_le (m.condProb_le_one b c)
  have hac'_eq_zero : m.condProb a (inv c) = 0 := by
    rw [hab_inf] at h2
    have hzero : m.condProb a (inv c) * (1 - m.condProb b (inv c)) = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hbc'_lt_one.ne')
  have hac_le : a ≤ c := by
    have hmap : m (a ⊓ inv c) = 0 := by
      have hmul := m.mul_condProb a hc'
      rw [hac'_eq_zero, mul_zero] at hmul
      exact hmul.symm
    have hbot : a ⊓ inv c = ⊥ := hm.map_eq_zero_iff.mp hmap
    have hcomm := hac
    rw [commutes_iff, hbot, sup_bot_eq] at hcomm
    exact hcomm ▸ inf_le_right
  exact ⟨lt_of_le_of_ne hac_le hca.symm, lt_of_le_of_ne hcb_le hcb⟩

private lemma sup_inf_inv_eq_of_le_inv {e₁ e₂ : L} (h : e₁ ≤ inv e₂) :
    (e₁ ⊔ e₂) ⊓ inv e₁ = e₂ := by
  have he₂_le : e₂ ≤ (e₁ ⊔ e₂) ⊓ inv e₁ :=
    le_inf le_sup_right (le_inv_iff_inv_le.mp h)
  have hbot : ((e₁ ⊔ e₂) ⊓ inv e₁) ⊓ inv e₂ = ⊥ := by
    calc
      ((e₁ ⊔ e₂) ⊓ inv e₁) ⊓ inv e₂
          = (e₁ ⊔ e₂) ⊓ (inv e₁ ⊓ inv e₂) := inf_assoc _ _ _
      _ = (e₁ ⊔ e₂) ⊓ InvolutionLattice.inv (e₁ ⊔ e₂) := by rw [InvolutionLattice.inv_sup]
      _ = ⊥ := OrthomodularLattice.inf_inv_self _
  have hom := OrthomodularLattice.orthomodular he₂_le
  rwa [hbot, sup_bot_eq] at hom

/-- Finite quantum-logic obstruction: every finite orthomodular lattice with a strictly positive
quantum common cause complete state is trivially common cause complete. -/
theorem isQuantumTriviallyCommonCauseComplete_of_finite_of_strictPos [Finite L]
    {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) (hccc : IsQuantumCommonCauseComplete m) :
    IsQuantumTriviallyCommonCauseComplete m := by
  rw [isQuantumTriviallyCommonCauseComplete_iff]
  intro a₀ b₀ hab₀ hcomm₀
  by_contra hcov_not
  have hcov₀ : 0 < m.cov a₀ b₀ := lt_of_not_ge hcov_not
  let d₁ : L := a₀ ⊓ b₀
  let d₂ : L := (a₀ ⊔ b₀) ⊓ inv (a₀ ⊓ b₀)
  let d₃ : L := inv (a₀ ⊔ b₀)
  have hd₁ : d₁ ≠ ⊥ := hm.map_pos_iff.mp (m.map_inf_pos_of_cov_pos hcov₀)
  have hd₂ : d₂ ≠ ⊥ := by
    intro h0
    have hom := OrthomodularLattice.orthomodular (inf_le_sup : a₀ ⊓ b₀ ≤ a₀ ⊔ b₀)
    change a₀ ⊔ b₀ = d₁ ⊔ d₂ at hom
    rw [h0, sup_bot_eq] at hom
    exact hab₀ (le_antisymm (le_sup_left.trans (hom.le.trans inf_le_right))
      (le_sup_right.trans (hom.le.trans inf_le_left)))
  have hd₃ : d₃ ≠ ⊥ := by
    have hpos : 0 < m d₃ := by
      change 0 < m (inv (a₀ ⊔ b₀))
      rw [InvolutionLattice.inv_sup]
      exact m.map_inv_inf_inv_pos_of_cov_pos_of_commutes hcomm₀ hcov₀
    exact hm.map_pos_iff.mp hpos
  obtain ⟨e₁, he₁, he₁_le⟩ := (eq_bot_or_exists_atom_le d₁).resolve_left hd₁
  obtain ⟨e₂, he₂, he₂_le⟩ := (eq_bot_or_exists_atom_le d₂).resolve_left hd₂
  have hortho : e₁ ≤ inv e₂ := by
    calc
      e₁ ≤ d₁ := he₁_le
      _ = inv (inv d₁) := (InvolutionLattice.inv_inv d₁).symm
      _ ≤ inv d₂ := inv_antitone inf_le_right
      _ ≤ inv e₂ := inv_antitone he₂_le
  have he₁_lt : e₁ < e₁ ⊔ e₂ := by
    refine lt_of_le_of_ne le_sup_left fun h ↦ he₂.ne_bot ?_
    have he₂_le_e₁ : e₂ ≤ e₁ := le_sup_right.trans h.symm.le
    exact le_bot_iff.mp ((le_inf he₂_le_e₁ (le_inv_iff_inv_le.mp hortho)).trans
      (OrthomodularLattice.inf_inv_self e₁).le)
  have hsup_ne_top : e₁ ⊔ e₂ ≠ ⊤ := by
    intro htop
    have hsup_le : e₁ ⊔ e₂ ≤ a₀ ⊔ b₀ :=
      sup_le (he₁_le.trans inf_le_sup) (he₂_le.trans inf_le_left)
    have hab_top : a₀ ⊔ b₀ = ⊤ := top_unique (htop ▸ hsup_le)
    exact hd₃ (by change inv (a₀ ⊔ b₀) = ⊥; rw [hab_top, InvolutionLattice.inv_top])
  have hcov_e : 0 < m.cov e₁ (e₁ ⊔ e₂) := by
    have hcov_eq : m.cov e₁ (e₁ ⊔ e₂) = m e₁ * (1 - m (e₁ ⊔ e₂)) := by
      rw [OrthoProbMeasure.cov_def, inf_eq_left.mpr le_sup_left]
      ring
    rw [hcov_eq]
    exact mul_pos (hm.map_pos_iff.mpr he₁.ne_bot)
      (sub_pos.mpr (hm.map_lt_one_iff.mpr hsup_ne_top))
  obtain ⟨c, hcc⟩ :=
    (isQuantumCommonCauseComplete_iff m).mp hccc _ _ he₁_lt.ne (commutes_of_le le_sup_left) hcov_e
  obtain ⟨hc_gt, hc_lt⟩ := lt_and_lt_of_isQuantumCommonCause_of_le_of_strictPos hm le_sup_left hcc
  have hrem_le : c ⊓ inv e₁ ≤ e₂ := by
    calc
      c ⊓ inv e₁ ≤ (e₁ ⊔ e₂) ⊓ inv e₁ := inf_le_inf_right _ hc_lt.le
      _ = e₂ := sup_inf_inv_eq_of_le_inv hortho
  have hc_decomp : c = e₁ ⊔ (c ⊓ inv e₁) := OrthomodularLattice.orthomodular hc_gt.le
  rcases he₂.le_iff.mp hrem_le with hbot | hfull
  · rw [hbot, sup_bot_eq] at hc_decomp
    exact hc_gt.ne' hc_decomp
  · rw [hfull] at hc_decomp
    exact hc_lt.ne hc_decomp

/-- No finite orthomodular lattice with a strictly positive state is nontrivially quantum common
cause complete. -/
theorem not_isQuantumNontriviallyCommonCauseComplete_of_finite_of_strictPos [Finite L]
    {m : OrthoProbMeasure L} (hm : m.IsStrictlyPositive) :
    ¬ IsQuantumNontriviallyCommonCauseComplete m := by
  rw [isQuantumNontriviallyCommonCauseComplete_iff]
  exact fun ⟨hccc, hnot_triv⟩ ↦
    hnot_triv (isQuantumTriviallyCommonCauseComplete_of_finite_of_strictPos hm hccc)

/-- Sharpness witness for strict positivity on finite quantum logics: `toOrthoProbMeasure
finFourSplitProb` is nontrivially quantum common cause complete on the 16-element finite
orthomodular lattice `Set (Fin 4)`. -/
theorem finFourSplitProb_quantum_nontriviallyCCC :
    ¬ (toOrthoProbMeasure finFourSplitProb).IsStrictlyPositive ∧
      IsQuantumNontriviallyCommonCauseComplete (toOrthoProbMeasure finFourSplitProb) := by
  rw [toOrthoProbMeasure_isStrictlyPositive_iff,
    isQuantumNontriviallyCommonCauseComplete_toOrthoProbMeasure_iff]
  exact ⟨not_isStrictlyPositive_finFourSplitProb,
    finFourSplitProb_isNontriviallyCommonCauseComplete⟩

end QuantumCommonCause

end Papers.arxiv_2501_14567
