module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.OrthomodularSum
public import Papers.arxiv_2501_14567.Completeness
public import Papers.arxiv_2501_14567.QuantumCommonCause

/-!
# Horizontal Sums of Quantum Logics and Arbitrarily Large Infinite CCC Examples

This module constructs finitely additive probability states on horizontal sums of orthomodular
lattices and proves the quantum-logic extension from Section 3 of Dominika Burešová, *"A countable
Boolean algebra that is Reichenbach's common cause complete"* (`arXiv:2501.14567v1`, lines
231–232):

1. **Glued states on horizontal sums (`horizontalSumOrthoProb`)**: state construction on
   `HorizontalSum L`, preservation of strict positivity
   (`horizontalSumOrthoProb_isStrictlyPositive`),
   conditional probability and covariance preservation along `HorizontalSum.inl`, preservation of
   compatibility (`commutes_inl_iff`), failure of compatibility and distributivity across distinct
   summands (`not_commutes_mid_of_ne`, `mid_inf_sup_inv_ne_of_ne`), preservation of
   `IsQuantumCommonCauseComplete` and `IsQuantumNontriviallyCommonCauseComplete`, and automatic
   compatibility of all positively correlated pairs in horizontal sums of Boolean algebras
   (`horizontalSumOrthoProb_allPairs_ccc_of_boolean`).
2. **Non-Boolean finite non-strictly-positive sharpness witness (`finiteNonBooleanQuantumLogic`)**:
   explicit finite non-Boolean orthomodular lattice (`HorizontalSum` of two copies of `Set (Fin 4)`)
   carrying a non-strictly-positive state that is nontrivially quantum common cause complete
   (`finiteNonBooleanQuantumProb_nontriviallyCCC`).
3. **Countable and arbitrarily large infinite non-Boolean CCC quantum logics**: the horizontal sum
   `ratQuantumLogic I` and strictly positive state `ratQuantumProb I` of `I`-many copies of
   `ratIntervalSubalgebra`, establishing both the countable example
   (`exists_countable_nonBoolean_quantumLogic_ccc`) and non-Boolean strictly positive CCC quantum
   logics of every infinite cardinality `κ` (`exists_quantumLogic_ccc_card_eq`) and at least every
   cardinal `κ` (`exists_quantumLogic_ccc_card_ge`).

## Main declarations

- `Papers.arxiv_2501_14567.horizontalSumOrthoProb`,
  `Papers.arxiv_2501_14567.horizontalSumOrthoProb_isStrictlyPositive`,
  `Papers.arxiv_2501_14567.horizontalSumOrthoProb_isQuantumCommonCauseComplete`,
  `Papers.arxiv_2501_14567.horizontalSumOrthoProb_allPairs_ccc_of_boolean`,
  `Papers.arxiv_2501_14567.horizontalSumOrthoProb_isQuantumNontriviallyCommonCauseComplete`
- `Papers.arxiv_2501_14567.finiteNonBooleanQuantumLogic`,
  `Papers.arxiv_2501_14567.finiteNonBooleanQuantumProb`,
  `Papers.arxiv_2501_14567.finiteNonBooleanQuantumProb_nontriviallyCCC`
- `Papers.arxiv_2501_14567.ratQuantumLogic`, `Papers.arxiv_2501_14567.ratQuantumProb`,
  `Papers.arxiv_2501_14567.ratQuantumProb_isStrictlyPositive`,
  `Papers.arxiv_2501_14567.ratQuantumProb_isQuantumNontriviallyCommonCauseComplete`,
  `Papers.arxiv_2501_14567.ratQuantumLogic_nonBoolean`,
  `Papers.arxiv_2501_14567.exists_countable_nonBoolean_quantumLogic_ccc`,
  `Papers.arxiv_2501_14567.exists_quantumLogic_ccc_card_eq`,
  `Papers.arxiv_2501_14567.exists_quantumLogic_ccc_card_ge`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Section 3, lines 231–232):
  - Finite quantum-logic strict-positivity boundary (`main.tex` line 231):
    `finiteNonBooleanQuantumLogic`, `finiteNonBooleanQuantumProb`,
    `finiteNonBooleanQuantumProb_nontriviallyCCC`.
  - Horizontal sum of copies of Construction 3.6 (`main.tex` lines 231–232):
    `horizontalSumOrthoProb`, `horizontalSumOrthoProb_isQuantumCommonCauseComplete`,
    `horizontalSumOrthoProb_allPairs_ccc_of_boolean`,
    `horizontalSumOrthoProb_isQuantumNontriviallyCommonCauseComplete`,
    `ratQuantumLogic`, `ratQuantumProb`, `exists_countable_nonBoolean_quantumLogic_ccc`,
    `exists_quantumLogic_ccc_card_eq`, `exists_quantumLogic_ccc_card_ge`.

## Formalization Notes

1. **Strict positivity in the finite quantum-logic remark (`arXiv:2501.14567v1`, `main.tex` line
   231)**:
   Dropping strict positivity enables nontrivial common cause completeness even on finite
   non-Boolean orthomodular lattices, witnessed explicitly by
   `finiteNonBooleanQuantumProb_nontriviallyCCC`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra InvolutionLattice Cardinal

/-! ### Horizontal sum states and arbitrarily large infinite CCC quantum logics -/

section HorizontalSumQuantumLogic

universe u

open HorizontalSum

private def horizontalSumStateFun {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] (m : ∀ i, OrthoProbMeasure (L i)) :
    HorizontalSum L → ℝ
  | .bot => 0
  | .mid i x _ _ => m i x
  | .top => 1

/-- Glued finitely additive probability state on a horizontal sum `HorizontalSum L` of
orthomodular lattices induced by a family of summand states `m : ∀ i, OrthoProbMeasure (L i)`. -/
@[nolint defsWithUnderscore]
noncomputable def horizontalSumOrthoProb {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) : OrthoProbMeasure (HorizontalSum L) where
  toFun := horizontalSumStateFun m
  map_bot' := rfl
  map_top' := rfl
  nonneg' z := by
    rcases z with _ | ⟨i, x, _, _⟩ | _
    · exact le_rfl
    · exact (m i).nonneg x
    · exact zero_le_one
  map_sup_ortho' {u v} huv := by
    rcases u with _ | ⟨i, a, ha₁, ha₂⟩ | _
    · rw [bot_eq_bot, bot_sup_eq]
      change horizontalSumStateFun m v = 0 + horizontalSumStateFun m v
      ring
    · rcases v with _ | ⟨j, b, hb₁, hb₂⟩ | _
      · rw [bot_eq_bot, sup_bot_eq]
        change horizontalSumStateFun m (mid i a ha₁ ha₂) =
          horizontalSumStateFun m (mid i a ha₁ ha₂) + 0
        ring
      · have hle : (mid i a ha₁ ha₂ : HorizontalSum L) ≤
            mid j (inv b) (mt InvolutionLattice.inv_eq_bot_iff.mp hb₂)
              (mt InvolutionLattice.inv_eq_top_iff.mp hb₁) := huv
        obtain ⟨rfl, hab⟩ := mid_le_mid_iff.mp hle
        have hsup_eq :
            (mid i a ha₁ ha₂ : HorizontalSum L) ⊔ mid i b hb₁ hb₂ = inl i (a ⊔ b) := by
          classical
          simp [sup_def, sup]
        have hinl_val :
            horizontalSumStateFun m (inl i (a ⊔ b)) = m i (a ⊔ b) := by
          by_cases hbot : a ⊔ b = ⊥
          · rw [hbot, inl_bot]
            exact (m i).map_bot.symm
          · by_cases htop : a ⊔ b = ⊤
            · rw [htop, inl_top]
              exact (m i).map_top.symm
            · rw [inl_of_ne_bot_of_ne_top i hbot htop]
              rfl
        change horizontalSumStateFun m
            ((mid i a ha₁ ha₂ : HorizontalSum L) ⊔ mid i b hb₁ hb₂) = m i a + m i b
        rw [hsup_eq, hinl_val, (m i).map_sup_ortho hab]
      · have hle : (mid i a ha₁ ha₂ : HorizontalSum L) ≤ ⊥ := huv
        exact False.elim (le_def.mp hle)
    · rcases v with _ | ⟨j, b, hb₁, hb₂⟩ | _
      · rw [bot_eq_bot, sup_bot_eq]
        change (1 : ℝ) = 1 + 0
        ring
      · have hle : (⊤ : HorizontalSum L) ≤
            mid j (inv b) (mt InvolutionLattice.inv_eq_bot_iff.mp hb₂)
              (mt InvolutionLattice.inv_eq_top_iff.mp hb₁) := huv
        exact False.elim (le_def.mp hle)
      · have hle : (⊤ : HorizontalSum L) ≤ ⊥ := huv
        exact False.elim (le_def.mp hle)

@[simp, grind =]
lemma horizontalSumOrthoProb_inl {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) (i : I) (x : L i) :
    horizontalSumOrthoProb m (inl i x) = m i x := by
  by_cases hx_bot : x = ⊥
  · subst hx_bot; rw [inl_bot, (horizontalSumOrthoProb m).map_bot, (m i).map_bot]
  · by_cases hx_top : x = ⊤
    · subst hx_top; rw [inl_top, (horizontalSumOrthoProb m).map_top, (m i).map_top]
    · rw [inl_of_ne_bot_of_ne_top i hx_bot hx_top]
      rfl

@[simp, grind =]
lemma horizontalSumOrthoProb_mid {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) (i : I) (x : L i) (hx₁ : x ≠ ⊥) (hx₂ : x ≠ ⊤) :
    horizontalSumOrthoProb m (mid i x hx₁ hx₂) = m i x := by
  delta horizontalSumOrthoProb horizontalSumStateFun; rfl

/-- Strict positivity passes from all summands `m i` to `horizontalSumOrthoProb m`. -/
theorem horizontalSumOrthoProb_isStrictlyPositive {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    {m : ∀ i, OrthoProbMeasure (L i)} (hm : ∀ i, (m i).IsStrictlyPositive) :
    (horizontalSumOrthoProb m).IsStrictlyPositive := by
  rw [OrthoProbMeasure.isStrictlyPositive_iff]
  intro u hu
  rcases u with _ | ⟨i, x, hx₁, hx₂⟩ | _
  · rfl
  · rw [horizontalSumOrthoProb_mid] at hu
    exact absurd ((hm i).map_eq_zero_iff.mp hu) hx₁
  · change (1 : ℝ) = 0 at hu
    norm_num at hu

/-- On `HorizontalSum L`, `inl i` preserves conditional probabilities. -/
lemma horizontalSumOrthoProb_condProb_inl {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) (i : I) (x y : L i) :
    (horizontalSumOrthoProb m).condProb (inl i x) (inl i y) = (m i).condProb x y := by
  rw [OrthoProbMeasure.condProb_def, OrthoProbMeasure.condProb_def, inl_inf_inl_same,
    horizontalSumOrthoProb_inl, horizontalSumOrthoProb_inl]

/-- On `HorizontalSum L`, `inl i` preserves covariance. -/
lemma horizontalSumOrthoProb_cov_inl {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) (i : I) (x y : L i) :
    (horizontalSumOrthoProb m).cov (inl i x) (inl i y) = (m i).cov x y := by
  rw [OrthoProbMeasure.cov_def, OrthoProbMeasure.cov_def, inl_inf_inl_same,
    horizontalSumOrthoProb_inl, horizontalSumOrthoProb_inl, horizontalSumOrthoProb_inl]

/-- On `HorizontalSum L`, `inl i` preserves compatibility `Commutes`. -/
lemma commutes_inl_iff {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (i : I) (x y : L i) :
    Commutes (inl i x : HorizontalSum L) (inl i y) ↔ Commutes x y := by
  rw [commutes_iff, commutes_iff, involution_inl, inl_inf_inl_same, inl_inf_inl_same,
    inl_sup_inl_same]
  exact (inlOrderEmbedding i).injective.eq_iff

/-- Interior elements from distinct summands `i ≠ j` in `HorizontalSum L` do not commute. -/
lemma not_commutes_mid_of_ne {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] {i j : I} (hij : i ≠ j)
    (a : L i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) (b : L j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    ¬ Commutes (mid i a ha₁ ha₂ : HorizontalSum L) (mid j b hb₁ hb₂) := by
  intro h
  rw [commutes_iff, involution_mid, mid_inf_mid_of_ne hij, mid_inf_mid_of_ne hij,
    bot_sup_eq] at h
  exact mid_ne_bot i a ha₁ ha₂ h

/-- Interior elements from distinct summands `i ≠ j` witness failure of distributivity in
`HorizontalSum L`. -/
lemma mid_inf_sup_inv_ne_of_ne {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] {i j : I} (hij : i ≠ j)
    (a : L i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) (b : L j) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤) :
    (mid i a ha₁ ha₂ : HorizontalSum L) ⊓
        (mid j b hb₁ hb₂ ⊔ InvolutionLattice.inv (mid j b hb₁ hb₂)) ≠
      ((mid i a ha₁ ha₂ : HorizontalSum L) ⊓ mid j b hb₁ hb₂) ⊔
        ((mid i a ha₁ ha₂ : HorizontalSum L) ⊓
          InvolutionLattice.inv (mid j b hb₁ hb₂)) := by
  rw [OrthomodularLattice.sup_inv_self, inf_top_eq, involution_mid, mid_inf_mid_of_ne hij,
    mid_inf_mid_of_ne hij, bot_sup_eq]
  exact mid_ne_bot i a ha₁ ha₂

/-- On `HorizontalSum L`, `inl i` preserves `IsQuantumCommonCause`. -/
theorem horizontalSumOrthoProb_isQuantumCommonCause_inl {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) (i : I) {a b c : L i}
    (hcc : IsQuantumCommonCause (m i) a b c) :
    IsQuantumCommonCause (horizontalSumOrthoProb m) (inl i a) (inl i b) (inl i c) := by
  rw [isQuantumCommonCause_iff] at hcc
  rcases hcc with ⟨hab, hca, hcb, hac, hbc, hc, hc', h1, h2, h3, h4⟩
  have hinj := (inlOrderEmbedding (L := L) i).injective
  refine (isQuantumCommonCause_iff _ _ _ _).mpr ?_
  refine ⟨hinj.ne hab, hinj.ne hca, hinj.ne hcb,
    (commutes_inl_iff i a c).mpr hac, (commutes_inl_iff i b c).mpr hbc,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [horizontalSumOrthoProb_inl]
  · rwa [involution_inl, horizontalSumOrthoProb_inl]
  · rw [inl_inf_inl_same, horizontalSumOrthoProb_condProb_inl,
      horizontalSumOrthoProb_condProb_inl, horizontalSumOrthoProb_condProb_inl, h1]
  · rw [involution_inl, inl_inf_inl_same, horizontalSumOrthoProb_condProb_inl,
      horizontalSumOrthoProb_condProb_inl, horizontalSumOrthoProb_condProb_inl, h2]
  · rw [involution_inl, horizontalSumOrthoProb_condProb_inl, horizontalSumOrthoProb_condProb_inl]
    exact h3
  · rw [involution_inl, horizontalSumOrthoProb_condProb_inl, horizontalSumOrthoProb_condProb_inl]
    exact h4

/-- Any pair of distinct elements `u ≠ v` in `HorizontalSum L` with positive covariance under
`horizontalSumOrthoProb m` necessarily belongs to the interior of a single summand `i`. -/
lemma exists_same_summand_of_cov_pos {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    (m : ∀ i, OrthoProbMeasure (L i)) {u v : HorizontalSum L}
    (hcov : 0 < (horizontalSumOrthoProb m).cov u v) :
    ∃ (i : I) (a b : L i) (ha₁ : a ≠ ⊥) (ha₂ : a ≠ ⊤) (hb₁ : b ≠ ⊥) (hb₂ : b ≠ ⊤),
      u = mid i a ha₁ ha₂ ∧ v = mid i b hb₁ hb₂ ∧ 0 < (m i).cov a b := by
  rcases u with _ | ⟨i, a, ha₁, ha₂⟩ | _
  · exfalso
    rw [bot_eq_bot, OrthoProbMeasure.cov_def, bot_inf_eq,
      (horizontalSumOrthoProb m).map_bot, zero_mul, sub_zero] at hcov
    exact lt_irrefl 0 hcov
  · rcases v with _ | ⟨j, b, hb₁, hb₂⟩ | _
    · exfalso
      rw [bot_eq_bot, OrthoProbMeasure.cov_def, inf_bot_eq,
        (horizontalSumOrthoProb m).map_bot, mul_zero, sub_zero] at hcov
      exact lt_irrefl 0 hcov
    · by_cases hij : i = j
      · subst hij
        refine ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, rfl, rfl, ?_⟩
        rwa [← inl_of_ne_bot_of_ne_top i ha₁ ha₂, ← inl_of_ne_bot_of_ne_top i hb₁ hb₂,
          horizontalSumOrthoProb_cov_inl] at hcov
      · exfalso
        rw [OrthoProbMeasure.cov_def, mid_inf_mid_of_ne hij,
          (horizontalSumOrthoProb m).map_bot, zero_sub, horizontalSumOrthoProb_mid,
          horizontalSumOrthoProb_mid] at hcov
        have hnn : 0 ≤ m i a * m j b := mul_nonneg ((m i).nonneg a) ((m j).nonneg b)
        linarith
    · exfalso
      rw [top_eq_top, OrthoProbMeasure.cov_def, inf_top_eq,
        (horizontalSumOrthoProb m).map_top, mul_one, sub_self] at hcov
      exact lt_irrefl 0 hcov
  · exfalso
    rw [top_eq_top, OrthoProbMeasure.cov_def, top_inf_eq,
      (horizontalSumOrthoProb m).map_top, one_mul, sub_self] at hcov
    exact lt_irrefl 0 hcov

/-- Quantum common cause completeness passes from all summands `m i` to
`horizontalSumOrthoProb m`. -/
theorem horizontalSumOrthoProb_isQuantumCommonCauseComplete {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    {m : ∀ i, OrthoProbMeasure (L i)} (hm : ∀ i, IsQuantumCommonCauseComplete (m i)) :
    IsQuantumCommonCauseComplete (horizontalSumOrthoProb m) := by
  rw [isQuantumCommonCauseComplete_iff]
  intro u v huv hcomm hcov
  obtain ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, rfl, rfl, hcov_i⟩ :=
    exists_same_summand_of_cov_pos m hcov
  have hab : a ≠ b := fun h ↦ huv (by subst h; rfl)
  have hcomm_i : Commutes a b := by
    rw [← inl_of_ne_bot_of_ne_top i ha₁ ha₂, ← inl_of_ne_bot_of_ne_top i hb₁ hb₂,
      commutes_inl_iff] at hcomm
    exact hcomm
  obtain ⟨c, hcc⟩ := (isQuantumCommonCauseComplete_iff (m i)).mp (hm i) _ _ hab hcomm_i hcov_i
  refine ⟨inl i c, ?_⟩
  rw [← inl_of_ne_bot_of_ne_top i ha₁ ha₂, ← inl_of_ne_bot_of_ne_top i hb₁ hb₂]
  exact horizontalSumOrthoProb_isQuantumCommonCause_inl m i hcc

/-- For a horizontal sum of Boolean algebras with CCC measures, every distinct positively
correlated pair `(u, v)` automatically commutes and admits a quantum common cause. -/
theorem horizontalSumOrthoProb_allPairs_ccc_of_boolean {I : Type*} {B : I → Type*}
    [∀ i, BooleanAlgebra (B i)] [∀ i, Nontrivial (B i)]
    {p : ∀ i, ProbMeasure (B i)} (hp : ∀ i, IsCommonCauseComplete (p i))
    {u v : HorizontalSum B} (huv : u ≠ v)
    (hcov : 0 < (horizontalSumOrthoProb (fun i ↦ toOrthoProbMeasure (p i))).cov u v) :
    Commutes u v ∧
      ∃ c : HorizontalSum B,
        IsQuantumCommonCause
          (horizontalSumOrthoProb (fun i ↦ toOrthoProbMeasure (p i))) u v c := by
  obtain ⟨i, a, b, ha₁, ha₂, hb₁, hb₂, rfl, rfl, hcov_i⟩ :=
    exists_same_summand_of_cov_pos (fun i ↦ toOrthoProbMeasure (p i)) hcov
  rw [toOrthoProbMeasure_cov] at hcov_i
  have hab : a ≠ b := fun h ↦ huv (by subst h; rfl)
  have hcomm_uv :
      Commutes (mid i a ha₁ ha₂ : HorizontalSum B) (mid i b hb₁ hb₂) := by
    rw [← inl_of_ne_bot_of_ne_top i ha₁ ha₂, ← inl_of_ne_bot_of_ne_top i hb₁ hb₂,
      commutes_inl_iff]
    exact commutes_of_boolean a b
  obtain ⟨c, hcc⟩ := (isCommonCauseComplete_iff (p i)).mp (hp i) a b hab hcov_i
  refine ⟨hcomm_uv, inl i c, ?_⟩
  rw [← inl_of_ne_bot_of_ne_top i ha₁ ha₂, ← inl_of_ne_bot_of_ne_top i hb₁ hb₂]
  exact horizontalSumOrthoProb_isQuantumCommonCause_inl _ i
    ((isQuantumCommonCause_toOrthoProbMeasure_iff (p i) a b c).mpr hcc)

/-- Nontrivial quantum common cause completeness on `HorizontalSum L` when all summands are CCC
and at least one summand is not trivially CCC. -/
theorem horizontalSumOrthoProb_isQuantumNontriviallyCommonCauseComplete {I : Type*} {L : I → Type*}
    [∀ i, OrthomodularLattice (L i)] [∀ i, Nontrivial (L i)]
    {m : ∀ i, OrthoProbMeasure (L i)} (hm : ∀ i, IsQuantumCommonCauseComplete (m i))
    (hnt : ∃ i : I, ¬ IsQuantumTriviallyCommonCauseComplete (m i)) :
    IsQuantumNontriviallyCommonCauseComplete (horizontalSumOrthoProb m) := by
  rw [isQuantumNontriviallyCommonCauseComplete_iff]
  refine ⟨horizontalSumOrthoProb_isQuantumCommonCauseComplete hm, ?_⟩
  obtain ⟨i, hi⟩ := hnt
  rw [isQuantumTriviallyCommonCauseComplete_iff] at hi ⊢
  push Not at hi ⊢
  obtain ⟨a, b, hab, hcomm, hcov⟩ := hi
  refine ⟨inl i a, inl i b, (inlOrderEmbedding (L := L) i).injective.ne hab,
    (commutes_inl_iff i a b).mpr hcomm, ?_⟩
  rwa [horizontalSumOrthoProb_cov_inl]

private lemma finite_horizontalSum_of_finite {I : Type*} {L : I → Type*}
    [∀ i, Bot (L i)] [∀ i, Top (L i)] [Finite I] [∀ i, Finite (L i)] :
    Finite (HorizontalSum L) := by
  let encode : HorizontalSum L → Option (Option ((i : I) × L i))
    | .bot => none
    | .top => some none
    | .mid i x _ _ => some (some ⟨i, x⟩)
  refine Finite.of_injective encode fun u v huv ↦ ?_
  rcases u with _ | ⟨i, a, _, _⟩ | _ <;> rcases v with _ | ⟨j, b, _, _⟩ | _ <;>
    dsimp only [encode] at huv
  · rfl
  · cases huv
  · cases huv
  · cases huv
  · cases huv
    rfl
  · cases huv
  · cases huv
  · cases huv
  · rfl

/-- Finite non-Boolean orthomodular lattice obtained as the horizontal sum of two copies of
`Set (Fin 4)`. -/
@[nolint defsWithUnderscore]
abbrev finiteNonBooleanQuantumLogic : Type :=
  HorizontalSum (fun _ : Bool ↦ Set (Fin 4))

/-- Glued non-strictly-positive finitely additive state on `finiteNonBooleanQuantumLogic`
obtained from `finFourSplitProb`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteNonBooleanQuantumProb : OrthoProbMeasure finiteNonBooleanQuantumLogic :=
  horizontalSumOrthoProb (fun _ : Bool ↦ toOrthoProbMeasure finFourSplitProb)

/-- Non-Boolean finite sharpness witness: `finiteNonBooleanQuantumLogic` is finite and
non-Boolean, yet `finiteNonBooleanQuantumProb` is nontrivially quantum common cause complete
because strict positivity fails. -/
theorem finiteNonBooleanQuantumProb_nontriviallyCCC :
    Finite finiteNonBooleanQuantumLogic ∧
      ¬ finiteNonBooleanQuantumProb.IsStrictlyPositive ∧
      (∃ x y z : finiteNonBooleanQuantumLogic, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
      (∃ x y : finiteNonBooleanQuantumLogic, ¬ Commutes x y) ∧
      IsQuantumNontriviallyCommonCauseComplete finiteNonBooleanQuantumProb := by
  have hfin : Finite finiteNonBooleanQuantumLogic := finite_horizontalSum_of_finite
  have hnsp : ¬ finiteNonBooleanQuantumProb.IsStrictlyPositive := by
    intro hsp
    have hbot : ({2} : Set (Fin 4)) ≠ ⊥ := fun h ↦ by
      have hp := congrArg (fun s : Set (Fin 4) ↦ (2 : Fin 4) ∈ s) h
      simp at hp
    have htop : ({2} : Set (Fin 4)) ≠ ⊤ := fun h ↦ by
      have hp := congrArg (fun s : Set (Fin 4) ↦ (0 : Fin 4) ∈ s) h
      simp at hp
    have hzero :
        finiteNonBooleanQuantumProb (mid false ({2} : Set (Fin 4)) hbot htop) = 0 := by
      change horizontalSumOrthoProb (fun _ : Bool ↦ toOrthoProbMeasure finFourSplitProb)
        (mid false ({2} : Set (Fin 4)) hbot htop) = 0
      rw [horizontalSumOrthoProb_mid, toOrthoProbMeasure_apply, finFourSplitProb_singleton_two]
    exact mid_ne_bot false ({2} : Set (Fin 4)) hbot htop (hsp.map_eq_zero_iff.mp hzero)
  have h0_bot : ({0} : Set (Fin 4)) ≠ ⊥ := fun h ↦ by
    have hp := congrArg (fun s : Set (Fin 4) ↦ (0 : Fin 4) ∈ s) h
    simp at hp
  have h0_top : ({0} : Set (Fin 4)) ≠ ⊤ := fun h ↦ by
    have hp := congrArg (fun s : Set (Fin 4) ↦ (1 : Fin 4) ∈ s) h
    simp at hp
  have hdist : ∃ x y z : finiteNonBooleanQuantumLogic, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) :=
    ⟨mid false {0} h0_bot h0_top, mid true {0} h0_bot h0_top,
      InvolutionLattice.inv (mid true {0} h0_bot h0_top),
      mid_inf_sup_inv_ne_of_ne (L := fun _ : Bool ↦ Set (Fin 4))
        Bool.false_ne_true {0} h0_bot h0_top {0} h0_bot h0_top⟩
  have hnc : ∃ x y : finiteNonBooleanQuantumLogic, ¬ Commutes x y :=
    ⟨mid false {0} h0_bot h0_top, mid true {0} h0_bot h0_top,
      not_commutes_mid_of_ne (L := fun _ : Bool ↦ Set (Fin 4))
        Bool.false_ne_true {0} h0_bot h0_top {0} h0_bot h0_top⟩
  have hccc : IsQuantumNontriviallyCommonCauseComplete finiteNonBooleanQuantumProb :=
    horizontalSumOrthoProb_isQuantumNontriviallyCommonCauseComplete
      (fun _ ↦ (isQuantumCommonCauseComplete_toOrthoProbMeasure_iff _).mpr
        finFourSplitProb_isCommonCauseComplete)
      ⟨false, by
        rw [isQuantumTriviallyCommonCauseComplete_toOrthoProbMeasure_iff]
        exact not_isTriviallyCommonCauseComplete_finFourSplitProb⟩
  exact ⟨hfin, hnsp, hdist, hnc, hccc⟩

/-- Horizontal sum of `I`-many copies of the countable rational half-open interval Boolean algebra
`ratIntervalSubalgebra`. -/
@[nolint defsWithUnderscore]
abbrev ratQuantumLogic (I : Type*) : Type _ :=
  HorizontalSum (fun _ : I ↦ ratIntervalSubalgebra)

/-- Glued strictly positive finitely additive probability state on `ratQuantumLogic I`. -/
@[nolint defsWithUnderscore]
noncomputable def ratQuantumProb (I : Type*) : OrthoProbMeasure (ratQuantumLogic I) :=
  horizontalSumOrthoProb (fun _ : I ↦ toOrthoProbMeasure ratIntervalProb)

theorem ratQuantumProb_isStrictlyPositive (I : Type*) :
    (ratQuantumProb I).IsStrictlyPositive :=
  horizontalSumOrthoProb_isStrictlyPositive fun _ ↦
    (toOrthoProbMeasure_isStrictlyPositive_iff ratIntervalProb).mpr
      (intervalProb_isStrictlyPositive ⊥)

theorem ratQuantumProb_isQuantumNontriviallyCommonCauseComplete {I : Type*} [Nonempty I] :
    IsQuantumNontriviallyCommonCauseComplete (ratQuantumProb I) := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine horizontalSumOrthoProb_isQuantumNontriviallyCommonCauseComplete
    (fun _ ↦ (isQuantumCommonCauseComplete_toOrthoProbMeasure_iff _).mpr
      ratIntervalProb_isCommonCauseComplete)
    ⟨i₀, ?_⟩
  rw [isQuantumTriviallyCommonCauseComplete_toOrthoProbMeasure_iff]
  exact not_isTriviallyCommonCauseComplete_ratIntervalProb

theorem ratQuantumLogic_nonBoolean {I : Type*} [Nontrivial I] :
    (∃ x y z : ratQuantumLogic I, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
      (∃ x y : ratQuantumLogic I, ¬ Commutes x y) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  have hbot : halfInterval ≠ (⊥ : ratIntervalSubalgebra) := by
    intro h
    have hp := congrArg ratIntervalProb h
    rw [ratIntervalProb_halfInterval, ratIntervalProb.map_bot] at hp
    norm_num at hp
  have htop : halfInterval ≠ (⊤ : ratIntervalSubalgebra) := by
    intro h
    have hp := congrArg ratIntervalProb h
    rw [ratIntervalProb_halfInterval, ratIntervalProb.map_top] at hp
    norm_num at hp
  exact ⟨⟨mid i halfInterval hbot htop, mid j halfInterval hbot htop,
      InvolutionLattice.inv (mid j halfInterval hbot htop),
      mid_inf_sup_inv_ne_of_ne (L := fun _ : I ↦ ratIntervalSubalgebra)
        hij halfInterval hbot htop halfInterval hbot htop⟩,
    ⟨mid i halfInterval hbot htop, mid j halfInterval hbot htop,
      not_commutes_mid_of_ne (L := fun _ : I ↦ ratIntervalSubalgebra)
        hij halfInterval hbot htop halfInterval hbot htop⟩⟩

private lemma countable_horizontalSum_of_countable {I : Type*} {L : I → Type*}
    [∀ i, Bot (L i)] [∀ i, Top (L i)] [Countable I] [∀ i, Countable (L i)] :
    Countable (HorizontalSum L) := by
  let encode : HorizontalSum L → Option (Option ((i : I) × L i))
    | .bot => none
    | .top => some none
    | .mid i x _ _ => some (some ⟨i, x⟩)
  refine Function.Injective.countable (f := encode) fun u v huv ↦ ?_
  rcases u with _ | ⟨i, a, _, _⟩ | _ <;> rcases v with _ | ⟨j, b, _, _⟩ | _ <;>
    dsimp only [encode] at huv
  · rfl
  · cases huv
  · cases huv
  · cases huv
  · cases huv
    rfl
  · cases huv
  · cases huv
  · cases huv
  · rfl

private lemma card_horizontalSum_ratIntervalSubalgebra (I : Type u) :
    Cardinal.mk I ≤ Cardinal.mk (ratQuantumLogic I) ∧
      Cardinal.mk (ratQuantumLogic I) ≤ max (Cardinal.mk I) Cardinal.aleph0 := by
  have hbot : halfInterval ≠ (⊥ : ratIntervalSubalgebra) := by
    intro h
    have hp := congrArg ratIntervalProb h
    rw [ratIntervalProb_halfInterval, ratIntervalProb.map_bot] at hp
    norm_num at hp
  have htop : halfInterval ≠ (⊤ : ratIntervalSubalgebra) := by
    intro h
    have hp := congrArg ratIntervalProb h
    rw [ratIntervalProb_halfInterval, ratIntervalProb.map_top] at hp
    norm_num at hp
  refine ⟨?_, ?_⟩
  · refine Cardinal.mk_le_of_injective (f := fun i : I ↦ mid i halfInterval hbot htop) ?_
    intro i j hij
    cases hij
    rfl
  · let encode :
        ratQuantumLogic I → PUnit.{u + 1} ⊕ PUnit.{u + 1} ⊕ (I × ULift.{u} ratIntervalSubalgebra)
      | .bot => Sum.inl PUnit.unit
      | .top => Sum.inr (Sum.inl PUnit.unit)
      | .mid i x _ _ => Sum.inr (Sum.inr (i, ULift.up x))
    have hinj : Function.Injective encode := by
      intro u v huv
      rcases u with _ | ⟨i, a, _, _⟩ | _ <;> rcases v with _ | ⟨j, b, _, _⟩ | _ <;>
        dsimp only [encode] at huv
      · rfl
      · cases huv
      · cases huv
      · cases huv
      · cases huv
        rfl
      · cases huv
      · cases huv
      · cases huv
      · rfl
    calc
      Cardinal.mk (ratQuantumLogic I)
          ≤ Cardinal.mk
              (PUnit.{u + 1} ⊕ PUnit.{u + 1} ⊕ (I × ULift.{u} ratIntervalSubalgebra)) :=
            Cardinal.mk_le_of_injective hinj
      _ = 1 + (1 + Cardinal.mk I * Cardinal.mk (ULift.{u} ratIntervalSubalgebra)) := by
            simp only [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ max (Cardinal.mk I) Cardinal.aleph0 := by
        have hrat_le :
            Cardinal.mk (ULift.{u} ratIntervalSubalgebra) ≤ Cardinal.aleph0.{u} :=
          Cardinal.mk_le_aleph0
        have h1 : (1 : Cardinal.{u}) ≤ max (Cardinal.mk I) Cardinal.aleph0 :=
          (Cardinal.one_lt_aleph0.le).trans (le_max_right _ _)
        have hmul :
            Cardinal.mk I * Cardinal.mk (ULift.{u} ratIntervalSubalgebra) ≤
              max (Cardinal.mk I) Cardinal.aleph0 := by
          calc
            Cardinal.mk I * Cardinal.mk (ULift.{u} ratIntervalSubalgebra)
                ≤ max (Cardinal.mk I) Cardinal.aleph0 * max (Cardinal.mk I) Cardinal.aleph0 :=
                  mul_le_mul' (le_max_left _ _) (hrat_le.trans (le_max_right _ _))
            _ = max (Cardinal.mk I) Cardinal.aleph0 :=
              Cardinal.mul_eq_self (le_max_right _ _)
        have hadd1 :
            1 + Cardinal.mk I * Cardinal.mk (ULift.{u} ratIntervalSubalgebra) ≤
              max (Cardinal.mk I) Cardinal.aleph0 :=
          (Cardinal.add_le_max _ _).trans (max_le (max_le h1 hmul) (le_max_right _ _))
        exact (Cardinal.add_le_max _ _).trans (max_le (max_le h1 hadd1) (le_max_right _ _))

/-- Countable non-Boolean quantum logic (`ratQuantumLogic Bool`) with a strictly positive,
nontrivially common cause complete probability state. -/
theorem exists_countable_nonBoolean_quantumLogic_ccc :
    ∃ (Q : Type) (_ : OrthomodularLattice Q) (m : OrthoProbMeasure Q),
      Countable Q ∧
        Infinite Q ∧
        m.IsStrictlyPositive ∧
        (∃ x y z : Q, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
        (∃ x y : Q, ¬ Commutes x y) ∧
        IsQuantumNontriviallyCommonCauseComplete m ∧
        (∀ u v : Q, u ≠ v → 0 < m.cov u v →
          Commutes u v ∧ ∃ c : Q, IsQuantumCommonCause m u v c) := by
  have hcnt : Countable (ratQuantumLogic Bool) := countable_horizontalSum_of_countable
  have hinf : Infinite (ratQuantumLogic Bool) :=
    Infinite.of_injective _
      (inlOrderEmbedding (L := fun _ : Bool ↦ ratIntervalSubalgebra) false).injective
  obtain ⟨hdist, hnc⟩ := ratQuantumLogic_nonBoolean (I := Bool)
  exact ⟨ratQuantumLogic Bool, inferInstance, ratQuantumProb Bool, hcnt, hinf,
    ratQuantumProb_isStrictlyPositive Bool, hdist, hnc,
    ratQuantumProb_isQuantumNontriviallyCommonCauseComplete,
    fun u v huv hcov ↦ horizontalSumOrthoProb_allPairs_ccc_of_boolean
      (fun _ ↦ ratIntervalProb_isCommonCauseComplete) huv hcov⟩

/-- For every infinite cardinal `κ : Cardinal.{u}`, there exists a non-Boolean orthomodular lattice
`Q : Type u` of exact cardinality `κ` carrying a strictly positive finitely additive state that is
nontrivially quantum common cause complete. -/
theorem exists_quantumLogic_ccc_card_eq (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (Q : Type u) (_ : OrthomodularLattice Q) (m : OrthoProbMeasure Q),
      Cardinal.mk Q = κ ∧
        m.IsStrictlyPositive ∧
        (∃ x y z : Q, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
        (∃ x y : Q, ¬ Commutes x y) ∧
        IsQuantumNontriviallyCommonCauseComplete m ∧
        (∀ u v : Q, u ≠ v → 0 < m.cov u v →
          Commutes u v ∧ ∃ c : Q, IsQuantumCommonCause m u v c) := by
  let I : Type u := κ.out ⊕ ULift.{u} Bool
  have hI_nt : Nontrivial I :=
    ⟨⟨Sum.inr (ULift.up false), Sum.inr (ULift.up true), fun h ↦ by cases h⟩⟩
  obtain ⟨hle_card, hcard_le⟩ := card_horizontalSum_ratIntervalSubalgebra I
  have hI_ge : κ ≤ Cardinal.mk I := by
    calc
      κ = Cardinal.mk κ.out := (Cardinal.mk_out κ).symm
      _ ≤ Cardinal.mk I := Cardinal.mk_le_of_injective Sum.inl_injective
  have hI_le : Cardinal.mk I ≤ κ := by
    have h2 : (2 : Cardinal.{u}) ≤ κ :=
      (by norm_num : (2 : Cardinal.{u}) ≤ Cardinal.aleph0).trans hκ
    have hbool : Cardinal.mk (ULift.{u} Bool) = 2 := by
      rw [Cardinal.mk_fintype]
      norm_num
    calc
      Cardinal.mk I = Cardinal.mk κ.out + Cardinal.mk (ULift.{u} Bool) := by
        rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      _ = κ + 2 := by rw [Cardinal.mk_out, hbool]
      _ ≤ κ := (Cardinal.add_le_max κ 2).trans (max_le (max_le le_rfl h2) hκ)
  have hQ_eq : Cardinal.mk (ratQuantumLogic I) = κ := by
    apply _root_.le_antisymm
    · exact hcard_le.trans (max_le hI_le hκ)
    · exact hI_ge.trans hle_card
  obtain ⟨hdist, hnc⟩ := ratQuantumLogic_nonBoolean (I := I)
  exact ⟨ratQuantumLogic I, inferInstance, ratQuantumProb I, hQ_eq,
    ratQuantumProb_isStrictlyPositive I, hdist, hnc,
    ratQuantumProb_isQuantumNontriviallyCommonCauseComplete,
    fun u v huv hcov ↦ horizontalSumOrthoProb_allPairs_ccc_of_boolean
      (fun _ ↦ ratIntervalProb_isCommonCauseComplete) huv hcov⟩

/-- For every cardinal `κ : Cardinal.{u}`, there exists an infinite non-Boolean orthomodular
lattice `Q : Type u` of cardinality at least `κ` carrying a strictly positive finitely additive
state that is nontrivially quantum common cause complete. -/
theorem exists_quantumLogic_ccc_card_ge (κ : Cardinal.{u}) :
    ∃ (Q : Type u) (_ : OrthomodularLattice Q) (m : OrthoProbMeasure Q),
      κ ≤ Cardinal.mk Q ∧
        Infinite Q ∧
        m.IsStrictlyPositive ∧
        (∃ x y z : Q, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) ∧
        (∃ x y : Q, ¬ Commutes x y) ∧
        IsQuantumNontriviallyCommonCauseComplete m ∧
        (∀ u v : Q, u ≠ v → 0 < m.cov u v →
          Commutes u v ∧ ∃ c : Q, IsQuantumCommonCause m u v c) := by
  obtain ⟨Q, hOM, m, hQ_eq, hsp, hdist, hnc, hccc, hall⟩ :=
    exists_quantumLogic_ccc_card_eq (max κ Cardinal.aleph0) (le_max_right _ _)
  have hQ_ge_aleph0 : Cardinal.aleph0 ≤ Cardinal.mk Q := hQ_eq ▸ le_max_right _ _
  have hinf : Infinite Q := Cardinal.aleph0_le_mk_iff.mp hQ_ge_aleph0
  exact ⟨Q, hOM, m, (le_max_left _ _).trans_eq hQ_eq.symm, hinf, hsp, hdist, hnc, hccc, hall⟩

end HorizontalSumQuantumLogic

end Papers.arxiv_2501_14567
