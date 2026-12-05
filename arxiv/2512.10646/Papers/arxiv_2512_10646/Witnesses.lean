module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.Prod
public import Papers.arxiv_2512_10646.Counterexamples
public import Papers.arxiv_2512_10646.Eigenfunctional

import Papers.arxiv_2512_10646.NonsingularLocallyConvex

/-!
# Joint-Hypothesis Witnesses for Main Theorems

This module provides unconditional non-degenerate joint-hypothesis witnesses for all main
theorems of Monod (`arXiv:2512.10646v5`, `eigenform_final.tex`),
together with an unconditional witness for Schaefer's locally convex non-singularity criterion.
The Section 2 `L^2[0, 1]` counterexample without countability lives in
`Papers.arxiv_2512_10646.L2Counterexample`.

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `witness_eigenfunctional_positive_operator` (Theorem A): the right shift on
  `ℓ^∞(ℤ, ℝ)` (`ℤ →ᵇ ℝ`) acting on `v = δ_0`.
* `witness_eigenfunctional_commutative_semigroup` and
  `witness_eigenfunctional_commutative_monoid` (Theorem B): the powers
  subsemigroup and powers submonoid of the right shift on `ℓ^∞(ℤ, ℝ)` (`ℤ →ᵇ ℝ`) acting on
  `v = δ_0`.
* `halfSecondOp`, `witness_eigenfunctional_commutative_semigroup_of_bddAbove` (Theorem C): a
  nontrivial commutative semigroup of positive operators on the
  **non-nonsingular** ordered space `Lex (ℤ →₀ ℝ) × ℝ` acting on `v = (0, 1)`.
* `halfSecondPairOp`, `witness_eigenfunctional_commutative_monoid_of_bddAbove` (Theorem C): a
  nontrivial commutative monoid of positive operators on the
  **non-nonsingular** ordered space `Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)` acting on `v = (0, ![1, 1])`,
  explicitly exhibiting `Submodule.span ℝ (monoidOrbit S v) ≠ monoidOrbitIdeal S v`.
* `witness_isNonsingular_of_locallyConvexSpace` (`[Schaefer, V.4.1]`): non-singularity of
  `Fin 2 → ℝ`.

## References

* N. Monod, *Eigenfunctionals for positive operators*, `arXiv:2512.10646v5`, Sections 1–2
  (`eigenform_final.tex`).
* H. H. Schaefer, *Topological Vector Spaces*, Chapter V, Section 4.1 (`[Schaefer, V.4.1]`).
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Set
open scoped BoundedContinuousFunction Papers.arxiv_2512_10646

section HeadlineWitnesses

private lemma rightShiftLinfInt_ne_id :
    rightShiftLinfInt ≠ PositiveLinearMap.id ℝ (ℤ →ᵇ ℝ) := by
  intro h
  have h1 : rightShiftLinfInt deltaZeroLinfInt 1 = deltaZeroLinfInt 1 :=
    congrArg (fun T : (ℤ →ᵇ ℝ) →ₚ[ℝ] (ℤ →ᵇ ℝ) ↦ T deltaZeroLinfInt 1) h
  rw [rightShiftLinfInt_apply, deltaZeroLinfInt_apply, deltaZeroLinfInt_apply] at h1
  norm_num at h1

private lemma rightShiftLinfInt_toLinearMap_ne_one :
    rightShiftLinfInt.toLinearMap ≠ (1 : Module.End ℝ (ℤ →ᵇ ℝ)) := by
  intro h
  apply rightShiftLinfInt_ne_id
  ext u n
  exact congrArg (fun f : Module.End ℝ (ℤ →ᵇ ℝ) ↦ f u n) h

/-- Unconditional non-degenerate witness for **Theorem A**: on the
infinite-dimensional non-singular space `ℓ^∞(ℤ, ℝ)` (`ℤ →ᵇ ℝ`), the nontrivial right shift
`T ≠ id` and `v = δ_0 > 0` satisfy all hypotheses and conclusion of
`eigenfunctional_positive_operator`. -/
theorem witness_eigenfunctional_positive_operator :
    rightShiftLinfInt ≠ PositiveLinearMap.id ℝ (ℤ →ᵇ ℝ) ∧
    (0 : ℤ →ᵇ ℝ) < deltaZeroLinfInt ∧
    BddAbove (orbit rightShiftLinfInt deltaZeroLinfInt) ∧
    ∃ (J : orbitIdeal rightShiftLinfInt deltaZeroLinfInt →ₚ[ℝ] ℝ) (t : ℝ),
      0 ≤ t ∧ t ≤ 1 ∧
      (∀ u : orbitIdeal rightShiftLinfInt deltaZeroLinfInt,
        J (restrictOrbitIdeal rightShiftLinfInt deltaZeroLinfInt_pos.le u) = t * J u) ∧
      J ⟨deltaZeroLinfInt, mem_orbitIdeal_self rightShiftLinfInt deltaZeroLinfInt⟩ = 1 :=
  ⟨rightShiftLinfInt_ne_id, deltaZeroLinfInt_pos, orbitBounded_rightShiftLinfInt,
    eigenfunctional_positive_operator rightShiftLinfInt deltaZeroLinfInt_pos
      orbitBounded_rightShiftLinfInt⟩

/-- Unconditional non-degenerate witness for **Theorem B** (semigroup
form): on `ℓ^∞(ℤ, ℝ)` (`ℤ →ᵇ ℝ`) with `S = powersSubsemigroup rightShiftLinfInt` and `v = δ_0 > 0`,
all hypotheses and the conclusion of
`eigenfunctional_commutative_semigroup_of_bddAbove_semigroupOrbit` hold. -/
theorem witness_eigenfunctional_commutative_semigroup :
    let S := powersSubsemigroup rightShiftLinfInt
    rightShiftLinfInt.toLinearMap ∈ S ∧
    rightShiftLinfInt.toLinearMap ≠ (1 : Module.End ℝ (ℤ →ᵇ ℝ)) ∧
    (0 : ℤ →ᵇ ℝ) < deltaZeroLinfInt ∧
    BddAbove (semigroupOrbit S deltaZeroLinfInt) ∧
    (∃ (J : semigroupOrbitIdeal S deltaZeroLinfInt →ₚ[ℝ] ℝ) (t : S → ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ T₁ T₂ : S, t (T₁ * T₂) = t T₁ * t T₂) ∧
      (∀ (T : S) (u : semigroupOrbitIdeal S deltaZeroLinfInt),
        J (restrictSemigroupOrbitIdeal
          (fun _ h ↦ powersSubsemigroup_monotone rightShiftLinfInt h)
          deltaZeroLinfInt_pos.le (mem_adjoinOne_of_mem T.2) u) = t T * J u) ∧
      J ⟨deltaZeroLinfInt, mem_semigroupOrbitIdeal_self S deltaZeroLinfInt⟩ = 1) := by
  intro S
  have hmem : rightShiftLinfInt.toLinearMap ∈ S := ⟨1, pow_one _⟩
  have hpos : ∀ T ∈ S, Monotone T := fun _ h ↦ powersSubsemigroup_monotone rightShiftLinfInt h
  have hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁ :=
    fun _ h₁ _ h₂ ↦ powersSubsemigroup_comm rightShiftLinfInt h₁ h₂
  have hbdd : BddAbove (semigroupOrbit S deltaZeroLinfInt) := by
    rw [semigroupOrbit_powersSubsemigroup_eq_orbit]
    exact orbitBounded_rightShiftLinfInt
  exact ⟨hmem, rightShiftLinfInt_toLinearMap_ne_one, deltaZeroLinfInt_pos, hbdd,
    eigenfunctional_commutative_semigroup_of_bddAbove_semigroupOrbit hpos hcomm
      deltaZeroLinfInt_pos hbdd⟩

/-- Unconditional non-degenerate witness for **Theorem B**: on
`ℓ^∞(ℤ, ℝ)` (`ℤ →ᵇ ℝ`) with `S = powersSubmonoid rightShiftLinfInt` and `v = δ_0 > 0`, all
hypotheses and the conclusion of `eigenfunctional_commutative_monoid` hold. -/
theorem witness_eigenfunctional_commutative_monoid :
    let S := powersSubmonoid rightShiftLinfInt
    rightShiftLinfInt.toLinearMap ∈ S ∧
    rightShiftLinfInt.toLinearMap ≠ (1 : Module.End ℝ (ℤ →ᵇ ℝ)) ∧
    S ≠ ⊥ ∧
    (0 : ℤ →ᵇ ℝ) < deltaZeroLinfInt ∧
    BddAbove (monoidOrbit S deltaZeroLinfInt) ∧
    (∃ (J : monoidOrbitIdeal S deltaZeroLinfInt →ₚ[ℝ] ℝ) (t : S →* ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ (T : S) (u : monoidOrbitIdeal S deltaZeroLinfInt),
        J (restrictMonoidOrbitIdeal
          (fun _ h ↦ powersSubmonoid_monotone rightShiftLinfInt h)
          deltaZeroLinfInt_pos.le T.2 u) = t T * J u) ∧
      J ⟨deltaZeroLinfInt, mem_monoidOrbitIdeal_self S deltaZeroLinfInt⟩ = 1) := by
  intro S
  have hmem : rightShiftLinfInt.toLinearMap ∈ S := ⟨1, pow_one _⟩
  have hne_bot : S ≠ ⊥ := by
    intro hbot
    rw [hbot, Submonoid.mem_bot] at hmem
    exact rightShiftLinfInt_toLinearMap_ne_one hmem
  have hpos : ∀ T ∈ S, Monotone T := fun _ h ↦ powersSubmonoid_monotone rightShiftLinfInt h
  have hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁ :=
    fun _ h₁ _ h₂ ↦ powersSubmonoid_comm rightShiftLinfInt h₁ h₂
  have hbdd : BddAbove (monoidOrbit S deltaZeroLinfInt) := by
    rw [monoidOrbit_powersSubmonoid_eq_orbit]
    exact orbitBounded_rightShiftLinfInt
  exact ⟨hmem, rightShiftLinfInt_toLinearMap_ne_one, hne_bot, deltaZeroLinfInt_pos, hbdd,
    eigenfunctional_commutative_monoid hpos hcomm deltaZeroLinfInt_pos hbdd⟩

section TheoremCWitness

local instance instPosSMulMonoLexFinsuppInt : PosSMulMono ℝ (Lex (ℤ →₀ ℝ)) :=
  posSMulMono_lexFinsuppInt

/-- Positive operator on `Lex (ℤ →₀ ℝ) × ℝ` scaling the second coordinate by `1 / 2`. -/
noncomputable def halfSecondOp : (Lex (ℤ →₀ ℝ) × ℝ) →ₚ[ℝ] (Lex (ℤ →₀ ℝ) × ℝ) where
  toLinearMap :=
    { toFun := fun p ↦ (p.1, (1 / 2 : ℝ) * p.2)
      map_add' := fun p q ↦ by
        ext <;> simp [mul_add]
      map_smul' := fun c p ↦ by
        ext <;> simp [mul_left_comm] }
  monotone' _ _ h := ⟨h.1, mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩

private lemma halfSecondOp_pow_apply (n : ℕ) (p : Lex (ℤ →₀ ℝ) × ℝ) :
    (halfSecondOp.toLinearMap ^ n) p = (p.1, (1 / 2 : ℝ) ^ n * p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (p.1, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * p.2)) = _
    rw [← mul_assoc, ← pow_succ']

private lemma not_isNonsingular_lexFinsuppInt_prod
    (E : Type*) [AddCommGroup E] [PartialOrder E] [Module ℝ E] :
    ¬ Order.IsNonsingular ℝ (Lex (ℤ →₀ ℝ) × E) := by
  intro hns
  let w : Lex (ℤ →₀ ℝ) × E := (toLex (Finsupp.single (0 : ℤ) (1 : ℝ)), 0)
  have hw_pos : (0 : Lex (ℤ →₀ ℝ) × E) < w := by
    refine lt_of_le_of_ne ⟨le_of_lt ?_, le_rfl⟩ fun h0 ↦ ?_
    · refine (Finsupp.Lex.lt_iff (α := ℤ) (N := ℝ)).mpr ⟨(0 : ℤ), fun j hj ↦ ?_, ?_⟩
      · change (0 : ℝ) = (Finsupp.single (0 : ℤ) (1 : ℝ)) j
        simp [ne_of_lt hj]
      · change (0 : ℝ) < (Finsupp.single (0 : ℤ) (1 : ℝ)) 0
        simp
    · have hfst : (0 : Lex (ℤ →₀ ℝ)) = toLex (Finsupp.single (0 : ℤ) (1 : ℝ)) :=
        congrArg Prod.fst h0
      have hval : (0 : ℝ) = (Finsupp.single (0 : ℤ) (1 : ℝ)) 0 :=
        congrArg (fun x : Lex (ℤ →₀ ℝ) ↦ (ofLex x) 0) hfst
      simp at hval
  obtain ⟨φ, hφw⟩ := hns.exists_positiveLinearMap_ne_zero hw_pos
  let inl : Lex (ℤ →₀ ℝ) →ₚ[ℝ] Lex (ℤ →₀ ℝ) × E :=
    { toLinearMap := LinearMap.inl ℝ (Lex (ℤ →₀ ℝ)) E
      monotone' := fun _ _ h ↦ ⟨h, le_rfl⟩ }
  have hcomp_zero : φ.comp inl = 0 := lexFinsuppInt_positiveLinearMap_eq_zero _
  have h0 : (φ.comp inl) (toLex (Finsupp.single (0 : ℤ) (1 : ℝ))) = 0 := by
    rw [hcomp_zero]
    rfl
  exact hφw h0

/-- Unconditional non-degenerate witness for **Theorem C** (semigroup
form): on the **non-nonsingular** ordered space `V = Lex (ℤ →₀ ℝ) × ℝ`, the nontrivial commutative
semigroup `S = powersSubsemigroup halfSecondOp`, `v = (0, 1) > 0`, and the second-coordinate
functional satisfy all hypotheses and conclusion of
`eigenfunctional_commutative_semigroup_of_bddAbove`. -/
theorem witness_eigenfunctional_commutative_semigroup_of_bddAbove :
    ¬ Order.IsNonsingular ℝ (Lex (ℤ →₀ ℝ) × ℝ) ∧
    let V := Lex (ℤ →₀ ℝ) × ℝ
    let S := powersSubsemigroup halfSecondOp
    let v : V := (0, 1)
    halfSecondOp.toLinearMap ∈ S ∧
    halfSecondOp.toLinearMap ≠ (1 : Module.End ℝ V) ∧
    (0 : V) < v ∧
    ∃ (J : semigroupOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S → ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ T₁ T₂ : S, t (T₁ * T₂) = t T₁ * t T₂) ∧
      (∀ (T : S) (u : semigroupOrbitIdeal S v),
        J (restrictSemigroupOrbitIdeal
          (fun _ h ↦ powersSubsemigroup_monotone halfSecondOp h)
          (le_of_lt (Prod.mk_lt_mk_iff_right.mpr zero_lt_one))
          (mem_adjoinOne_of_mem T.2) u) = t T * J u) ∧
      J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 := by
  refine ⟨not_isNonsingular_lexFinsuppInt_prod ℝ, ?_⟩
  intro V S v
  have hmem : halfSecondOp.toLinearMap ∈ S := ⟨1, pow_one _⟩
  have hne : halfSecondOp.toLinearMap ≠ (1 : Module.End ℝ V) := by
    intro h
    have hv : halfSecondOp v = v := congrArg (fun f : Module.End ℝ V ↦ f v) h
    have hsnd : (1 / 2 : ℝ) * 1 = 1 := congrArg Prod.snd hv
    norm_num at hsnd
  have hv_pos : (0 : V) < v := Prod.mk_lt_mk_iff_right.mpr zero_lt_one
  have hpos : ∀ T ∈ S, Monotone T := fun _ h ↦ powersSubsemigroup_monotone halfSecondOp h
  have hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁ :=
    fun _ h₁ _ h₂ ↦ powersSubsemigroup_comm halfSecondOp h₁ h₂
  let sndPos : V →ₚ[ℝ] ℝ :=
    { toLinearMap := LinearMap.snd ℝ (Lex (ℤ →₀ ℝ)) ℝ
      monotone' := fun _ _ h ↦ h.2 }
  let ζ : Submodule.span ℝ (semigroupOrbit S v) →ₚ[ℝ] ℝ :=
    { toLinearMap := sndPos.toLinearMap.comp (Submodule.span ℝ (semigroupOrbit S v)).subtype
      monotone' := fun _ _ h ↦ sndPos.monotone' h }
  have hzeta : ∃ (ζ₀ : Submodule.span ℝ (semigroupOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ₀ ⟨v, Submodule.subset_span (mem_monoidOrbit_self (adjoinOne S) v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ₀ ⟨T.1 v, Submodule.subset_span ⟨T.1, Or.inr T.2, rfl⟩⟩| ≤ M := by
    refine ⟨ζ, 1, one_ne_zero, fun T ↦ ?_⟩
    obtain ⟨n, hn⟩ := T.2
    change |(T.1 v).2| ≤ 1
    rw [← hn, halfSecondOp_pow_apply]
    dsimp only [v]
    rw [mul_one, abs_of_nonneg (pow_nonneg (by norm_num) n)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨hmem, hne, hv_pos,
    eigenfunctional_commutative_semigroup_of_bddAbove hpos hcomm hv_pos.le hzeta⟩

/-- Positive operator on `Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)` scaling the `Fin 2 → ℝ` component by
`1 / 2`. -/
noncomputable def halfSecondPairOp :
    (Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)) →ₚ[ℝ] (Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)) where
  toLinearMap :=
    { toFun := fun p ↦ (p.1, (1 / 2 : ℝ) • p.2)
      map_add' := fun p q ↦ Prod.ext rfl (smul_add (1 / 2 : ℝ) p.2 q.2)
      map_smul' := fun c p ↦ Prod.ext rfl (smul_comm (1 / 2 : ℝ) c p.2) }
  monotone' _ _ h := ⟨h.1, smul_le_smul_of_nonneg_left h.2 (by norm_num)⟩

private lemma halfSecondPairOp_pow_apply (n : ℕ) (p : Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)) :
    (halfSecondPairOp.toLinearMap ^ n) p = (p.1, (1 / 2 : ℝ) ^ n • p.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (p.1, (1 / 2 : ℝ) • ((1 / 2 : ℝ) ^ n • p.2)) = _
    rw [← smul_assoc, smul_eq_mul, ← pow_succ']

/-- Unconditional non-degenerate witness for **Theorem C** on the
**non-nonsingular** ordered space `V = Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)` with `v = (0, ![1, 1]) > 0`
and `S = powersSubmonoid halfSecondPairOp`, explicitly witnessing `¬ Order.IsNonsingular ℝ V`,
`S ≠ ⊥`, strictness `Submodule.span ℝ (monoidOrbit S v) ≠ monoidOrbitIdeal S v`, and the full
conclusion of `eigenfunctional_commutative_monoid_of_bddAbove`. -/
theorem witness_eigenfunctional_commutative_monoid_of_bddAbove :
    ¬ Order.IsNonsingular ℝ (Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)) ∧
    let V := Lex (ℤ →₀ ℝ) × (Fin 2 → ℝ)
    let S := powersSubmonoid halfSecondPairOp
    let v : V := (0, ![1, 1])
    halfSecondPairOp.toLinearMap ∈ S ∧
    halfSecondPairOp.toLinearMap ≠ (1 : Module.End ℝ V) ∧
    S ≠ ⊥ ∧
    (0 : V) < v ∧
    Submodule.span ℝ (monoidOrbit S v) ≠ monoidOrbitIdeal S v ∧
    (∃ (ζ : Submodule.span ℝ (monoidOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ ⟨v, Submodule.subset_span (mem_monoidOrbit_self S v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ ⟨T.1 v, Submodule.subset_span (mem_monoidOrbit_of_mem T.2)⟩| ≤ M) ∧
    (∃ (J : monoidOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S →* ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ (T : S) (u : monoidOrbitIdeal S v),
        J (restrictMonoidOrbitIdeal (v := v)
          (fun _ h ↦ powersSubmonoid_monotone halfSecondPairOp h)
          ⟨le_rfl, Fin.forall_fin_two.mpr ⟨zero_le_one, zero_le_one⟩⟩
          T.2 u) = t T * J u) ∧
      J ⟨v, mem_monoidOrbitIdeal_self S v⟩ = 1) := by
  refine ⟨not_isNonsingular_lexFinsuppInt_prod (Fin 2 → ℝ), ?_⟩
  intro V S v
  have hmem : halfSecondPairOp.toLinearMap ∈ S := ⟨1, pow_one _⟩
  have hne : halfSecondPairOp.toLinearMap ≠ (1 : Module.End ℝ V) := by
    intro h
    have hv : halfSecondPairOp v = v := congrArg (fun f : Module.End ℝ V ↦ f v) h
    have h0 : (1 / 2 : ℝ) * 1 = 1 := congrArg (fun p : V ↦ p.2 0) hv
    norm_num at h0
  have hne_bot : S ≠ ⊥ := by
    intro hbot
    rw [hbot, Submonoid.mem_bot] at hmem
    exact hne hmem
  have hv_pos : (0 : V) < v := by
    refine Prod.mk_lt_mk_iff_right.mpr (Pi.lt_def.mpr ⟨?_, ⟨0, by norm_num⟩⟩)
    exact Fin.forall_fin_two.mpr ⟨zero_le_one, zero_le_one⟩
  have hstrict : Submodule.span ℝ (monoidOrbit S v) ≠ monoidOrbitIdeal S v := by
    intro heq
    let u : V := (0, ![1, 0])
    have hu_ideal : u ∈ monoidOrbitIdeal S v := by
      refine (ordConnected_orderIdeal (monoidOrbit S v)).out
        ((monoidOrbitIdeal S v).neg_mem (mem_monoidOrbitIdeal_self S v))
        (mem_monoidOrbitIdeal_self S v) ⟨⟨neg_zero.le, ?_⟩, ⟨le_rfl, ?_⟩⟩
      · intro i; fin_cases i <;> simp [u, v]
      · intro i; fin_cases i <;> simp [u, v]
    have hu_span : u ∈ Submodule.span ℝ (monoidOrbit S v) := heq ▸ hu_ideal
    have hdiag : ∀ x ∈ Submodule.span ℝ (monoidOrbit S v), x.2 0 = x.2 1 := by
      intro x hx
      refine Submodule.span_induction (fun y hy ↦ ?_) rfl
        (fun a b _ _ ha hb ↦ by change a.2 0 + b.2 0 = a.2 1 + b.2 1; rw [ha, hb])
        (fun c a _ ha ↦ by change c * a.2 0 = c * a.2 1; rw [ha]) hx
      obtain ⟨T, hT, rfl⟩ := hy
      obtain ⟨n, rfl⟩ := hT
      dsimp only
      rw [halfSecondPairOp_pow_apply]
      change (1 / 2 : ℝ) ^ n * 1 = (1 / 2 : ℝ) ^ n * 1
      rfl
    have h10 := hdiag u hu_span
    change (1 : ℝ) = 0 at h10
    exact one_ne_zero h10
  have hpos : ∀ T ∈ S, Monotone T := fun _ h ↦ powersSubmonoid_monotone halfSecondPairOp h
  have hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁ :=
    fun _ h₁ _ h₂ ↦ powersSubmonoid_comm halfSecondPairOp h₁ h₂
  let proj0 : V →ₚ[ℝ] ℝ :=
    { toLinearMap := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (LinearMap.snd ℝ (Lex (ℤ →₀ ℝ)) (Fin 2 → ℝ))
      monotone' := fun _ _ h ↦ h.2 0 }
  let ζ : Submodule.span ℝ (monoidOrbit S v) →ₚ[ℝ] ℝ :=
    { toLinearMap := proj0.toLinearMap.comp (Submodule.span ℝ (monoidOrbit S v)).subtype
      monotone' := fun _ _ h ↦ proj0.monotone' h }
  have hzeta : ∃ (ζ₀ : Submodule.span ℝ (monoidOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ₀ ⟨v, Submodule.subset_span (mem_monoidOrbit_self S v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ₀ ⟨T.1 v, Submodule.subset_span (mem_monoidOrbit_of_mem T.2)⟩| ≤ M := by
    refine ⟨ζ, 1, ?_, fun T ↦ ?_⟩
    · change (![1, 1] : Fin 2 → ℝ) 0 ≠ 0
      norm_num
    · obtain ⟨n, hn⟩ := T.2
      change |(T.1 v).2 0| ≤ 1
      rw [← hn, halfSecondPairOp_pow_apply]
      change |(1 / 2 : ℝ) ^ n * 1| ≤ 1
      rw [mul_one, abs_of_nonneg (pow_nonneg (by norm_num) n)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨hmem, hne, hne_bot, hv_pos, hstrict, hzeta,
    eigenfunctional_commutative_monoid_of_bddAbove hpos hcomm hv_pos.le hzeta⟩

end TheoremCWitness

/-- Unconditional witness for **Schaefer's locally convex non-singularity criterion** (`[V.4.1]`):
`Fin 2 → ℝ` is a nontrivial Hausdorff locally convex ordered vector space whose positive cone is
closed, hence `Order.IsNonsingular ℝ (Fin 2 → ℝ)`. -/
theorem witness_isNonsingular_of_locallyConvexSpace :
    Nontrivial (Fin 2 → ℝ) ∧ Order.IsNonsingular ℝ (Fin 2 → ℝ) :=
  ⟨inferInstance, Order.isNonsingular_of_locallyConvexSpace⟩

end HeadlineWitnesses

end Papers.arxiv_2512_10646
