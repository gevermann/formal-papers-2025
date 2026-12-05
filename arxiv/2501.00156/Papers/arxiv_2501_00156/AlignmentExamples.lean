module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2501_00156.GreedyAlignment

/-!
# Three-Polynomial Non-Optimality Benchmark for Greedy Alignment

Formalization of Section 4, Example 4.4 and Figure 2 of Oliver Daisey, Yue Ren, and Yuvraj
Singh, *Embedding polynomial systems into vertically parametrised families: A case study on
ODEbase* (`arXiv:2501.00156v1`).

## Main declarations

- **Text polynomials and supports**:
  - `examplePolyOneText`, `examplePolyTwoText`, `examplePolyThree` and their `_def` and
    `support_coeff_*` lemmas
  - `exampleSupportOneText`, `exampleSupportTwoText`, `exampleSupportThree`,
    `exampleSupportsText`, `support_coeff_examplePolysText`
- **Figure supports and discrepancy disproofs**:
  - `exampleSupportOneFig`, `exampleSupportTwoFig`, `exampleSupportsFig`
  - `exampleSupportOneText_ne_fig`, `exampleSupportTwoText_ne_fig`,
    `not_exists_vadd_exampleSupportTwoText_eq_fig`
- **Optimality and greedy-alignment results**:
  - Text variant: `alignmentCost_exampleSupportsText_ge`,
    `alignmentCost_exampleSupportsText_optimal`, `isOptimalAlignment_exampleSupportsText`,
    `isGreedyAlignment_exampleSupportsText_nonoptimal`,
    `alignmentCost_exampleSupportsText_nonoptimal`,
    `not_isOptimalAlignment_exampleSupportsText_nonoptimal`,
    `isGreedyAlignment_exampleSupportsText_optimal`
  - Figure variant: `alignmentCost_exampleSupportsFig_ge`,
    `alignmentCost_exampleSupportsFig_optimal`, `isOptimalAlignment_exampleSupportsFig`,
    `alignmentCost_eq_six_of_isGreedyAlignment_exampleSupportsFig`,
    `alignmentCost_greedyAlignment_exampleSupportsFig`,
    `not_isOptimalAlignment_of_isGreedyAlignment_exampleSupportsFig`

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 4, Example 4.4 (`\label{ex:greedyNotOptimal}`): `examplePolyOneText`,
  `examplePolyTwoText`, `examplePolyThree`, `exampleSupportsText`,
  `support_coeff_examplePolysText`, and the text-variant optimality and greedy theorems.
- Section 4, Figure 2 (`\label{fig:greedyNotOptimal}`): `exampleSupportOneFig`,
  `exampleSupportTwoFig`, `exampleSupportsFig`, and the figure-variant optimality and greedy
  theorems.
-/

public section

namespace Papers.arxiv_2501_00156

open scoped Pointwise

/-! ### Example polynomials and coefficient supports -/

section TextPolynomials

/-- First polynomial `1 + x + xy` of the three-polynomial non-optimality example. -/
noncomputable def examplePolyOneText (K : Type*) [CommSemiring K] : MvLaurent 2 K :=
  AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1 +
    AddMonoidAlgebra.single ![1, 1] 1

/-- Definitional unfolding of `examplePolyOneText`. -/
theorem examplePolyOneText_def (K : Type*) [CommSemiring K] :
    examplePolyOneText K =
      AddMonoidAlgebra.single ![0, 0] 1 + AddMonoidAlgebra.single ![1, 0] 1 +
        AddMonoidAlgebra.single ![1, 1] 1 := by rfl

/-- Second polynomial `y + x + xy` of the three-polynomial non-optimality example. -/
noncomputable def examplePolyTwoText (K : Type*) [CommSemiring K] : MvLaurent 2 K :=
  AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, 0] 1 +
    AddMonoidAlgebra.single ![1, 1] 1

/-- Definitional unfolding of `examplePolyTwoText`. -/
theorem examplePolyTwoText_def (K : Type*) [CommSemiring K] :
    examplePolyTwoText K =
      AddMonoidAlgebra.single ![0, 1] 1 + AddMonoidAlgebra.single ![1, 0] 1 +
        AddMonoidAlgebra.single ![1, 1] 1 := by rfl

/-- Third polynomial `x + y + x²y + y²x` of the three-polynomial non-optimality example. -/
noncomputable def examplePolyThree (K : Type*) [CommSemiring K] : MvLaurent 2 K :=
  AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1 +
    AddMonoidAlgebra.single ![2, 1] 1 + AddMonoidAlgebra.single ![1, 2] 1

/-- Definitional unfolding of `examplePolyThree`. -/
theorem examplePolyThree_def (K : Type*) [CommSemiring K] :
    examplePolyThree K =
      AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1 +
        AddMonoidAlgebra.single ![2, 1] 1 + AddMonoidAlgebra.single ![1, 2] 1 := by rfl

private lemma support_coeff_three_singles {K G : Type*} [Semiring K] [Nontrivial K]
    [DecidableEq G] {a b c : G} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (AddMonoidAlgebra.single a (1 : K) + AddMonoidAlgebra.single b 1 +
      AddMonoidAlgebra.single c 1).coeff.support = {a, b, c} := by
  ext p
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hpa : a = p
  · subst hpa
    simp [hab.symm, hac.symm]
  · by_cases hpb : b = p
    · subst hpb
      simp [hpa, hbc.symm]
    · by_cases hpc : c = p
      · subst hpc
        simp [hpa, hpb]
      · simp [hpa, hpb, hpc, Ne.symm hpa, Ne.symm hpb, Ne.symm hpc]

private lemma support_coeff_four_singles {K G : Type*} [Semiring K] [Nontrivial K]
    [DecidableEq G] {a b c d : G} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (AddMonoidAlgebra.single a (1 : K) + AddMonoidAlgebra.single b 1 +
      AddMonoidAlgebra.single c 1 + AddMonoidAlgebra.single d 1).coeff.support = {a, b, c, d} := by
  ext p
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hpa : a = p
  · subst hpa
    simp [hab.symm, hac.symm, had.symm]
  · by_cases hpb : b = p
    · subst hpb
      simp [hpa, hbc.symm, hbd.symm]
    · by_cases hpc : c = p
      · subst hpc
        simp [hpa, hpb, hcd.symm]
      · by_cases hpd : d = p
        · subst hpd
          simp [hpa, hpb, hpc]
        · simp [hpa, hpb, hpc, hpd, Ne.symm hpa, Ne.symm hpb, Ne.symm hpc, Ne.symm hpd]

/-- Coefficient support of `examplePolyOneText K` over any nontrivial commutative semiring `K`. -/
theorem support_coeff_examplePolyOneText (K : Type*) [CommSemiring K] [Nontrivial K] :
    (examplePolyOneText K).coeff.support = {![0, 0], ![1, 0], ![1, 1]} := by
  rw [examplePolyOneText_def]
  exact support_coeff_three_singles (by decide) (by decide) (by decide)

/-- Coefficient support of `examplePolyTwoText K` over any nontrivial commutative semiring `K`. -/
theorem support_coeff_examplePolyTwoText (K : Type*) [CommSemiring K] [Nontrivial K] :
    (examplePolyTwoText K).coeff.support = {![0, 1], ![1, 0], ![1, 1]} := by
  rw [examplePolyTwoText_def]
  exact support_coeff_three_singles (by decide) (by decide) (by decide)

/-- Coefficient support of `examplePolyThree K` over any nontrivial commutative semiring `K`. -/
theorem support_coeff_examplePolyThree (K : Type*) [CommSemiring K] [Nontrivial K] :
    (examplePolyThree K).coeff.support = {![1, 0], ![0, 1], ![2, 1], ![1, 2]} := by
  rw [examplePolyThree_def]
  exact support_coeff_four_singles (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

end TextPolynomials

/-! ### Support families and text-versus-figure discrepancy disproofs -/

section SupportFamilies

/-- Support of the first text polynomial `1 + x + xy`. -/
def exampleSupportOneText : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1]}

/-- Definitional unfolding of `exampleSupportOneText`. -/
theorem exampleSupportOneText_def :
    exampleSupportOneText = {![0, 0], ![1, 0], ![1, 1]} := by rfl

/-- Support of the second text polynomial `y + x + xy`. -/
def exampleSupportTwoText : Finset (Fin 2 → ℤ) := {![0, 1], ![1, 0], ![1, 1]}

/-- Definitional unfolding of `exampleSupportTwoText`. -/
theorem exampleSupportTwoText_def :
    exampleSupportTwoText = {![0, 1], ![1, 0], ![1, 1]} := by rfl

/-- Support of the third polynomial `x + y + x²y + y²x`. -/
def exampleSupportThree : Finset (Fin 2 → ℤ) := {![1, 0], ![0, 1], ![2, 1], ![1, 2]}

/-- Definitional unfolding of `exampleSupportThree`. -/
theorem exampleSupportThree_def :
    exampleSupportThree = {![1, 0], ![0, 1], ![2, 1], ![1, 2]} := by rfl

/-- Three-set support family corresponding to the text polynomial formulas. -/
def exampleSupportsText : Fin 3 → Finset (Fin 2 → ℤ) :=
  ![exampleSupportOneText, exampleSupportTwoText, exampleSupportThree]

/-- Definitional unfolding of `exampleSupportsText`. -/
theorem exampleSupportsText_def :
    exampleSupportsText =
      ![exampleSupportOneText, exampleSupportTwoText, exampleSupportThree] := by rfl

/-- The coefficient-support family of `(examplePolyOneText K, examplePolyTwoText K,
examplePolyThree K)` equals `exampleSupportsText` over any nontrivial commutative semiring `K`. -/
theorem support_coeff_examplePolysText (K : Type*) [CommSemiring K] [Nontrivial K] :
    (fun i ↦ (![examplePolyOneText K, examplePolyTwoText K,
      examplePolyThree K] i).coeff.support) = exampleSupportsText := by
  funext ⟨val, hval⟩
  have hvals : val = 0 ∨ val = 1 ∨ val = 2 := by omega
  rcases hvals with rfl | rfl | rfl
  · exact support_coeff_examplePolyOneText K
  · exact support_coeff_examplePolyTwoText K
  · exact support_coeff_examplePolyThree K

/-- First support set depicted in the three-set figure. -/
def exampleSupportOneFig : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1], ![1, 1]}

/-- Definitional unfolding of `exampleSupportOneFig`. -/
theorem exampleSupportOneFig_def :
    exampleSupportOneFig = {![0, 0], ![0, 1], ![1, 1]} := by rfl

/-- Second support set depicted in the three-set figure. -/
def exampleSupportTwoFig : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![1, 1]}

/-- Definitional unfolding of `exampleSupportTwoFig`. -/
theorem exampleSupportTwoFig_def :
    exampleSupportTwoFig = {![0, 0], ![1, 0], ![1, 1]} := by rfl

/-- Three-set support family depicted in the figure. -/
def exampleSupportsFig : Fin 3 → Finset (Fin 2 → ℤ) :=
  ![exampleSupportOneFig, exampleSupportTwoFig, exampleSupportThree]

/-- Definitional unfolding of `exampleSupportsFig`. -/
theorem exampleSupportsFig_def :
    exampleSupportsFig =
      ![exampleSupportOneFig, exampleSupportTwoFig, exampleSupportThree] := by rfl

/-- The first text support set differs from the first support set depicted in the figure. -/
theorem exampleSupportOneText_ne_fig : exampleSupportOneText ≠ exampleSupportOneFig := by
  decide

/-- The second text support set differs from the second support set depicted in the figure. -/
theorem exampleSupportTwoText_ne_fig : exampleSupportTwoText ≠ exampleSupportTwoFig := by
  decide

private lemma diff_mem_sub_of_vadd_eq {n : ℕ} {A B : Finset (Fin n → ℤ)} {v a b : Fin n → ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (h : v +ᵥ A = B) : a - b ∈ B - B := by
  rw [← h]
  refine Finset.mem_sub.2 ⟨v +ᵥ a, Finset.mem_vadd_finset.2 ⟨a, ha, rfl⟩,
    v +ᵥ b, Finset.mem_vadd_finset.2 ⟨b, hb, rfl⟩, ?_⟩
  simp [vadd_eq_add]

/-- The second text support set `{(0, 1), (1, 0), (1, 1)}` is not a translate of either of the
first two support sets depicted in the figure. -/
theorem not_exists_vadd_exampleSupportTwoText_eq_fig :
    (∀ v : Fin 2 → ℤ, v +ᵥ exampleSupportTwoText ≠ exampleSupportOneFig) ∧
      (∀ v : Fin 2 → ℤ, v +ᵥ exampleSupportTwoText ≠ exampleSupportTwoFig) := by
  constructor
  · intro v hv
    have hmem :
        (![1, 0] : Fin 2 → ℤ) - ![0, 1] ∈ exampleSupportOneFig - exampleSupportOneFig :=
      diff_mem_sub_of_vadd_eq (by decide) (by decide) hv
    have hnot :
        (![1, 0] : Fin 2 → ℤ) - ![0, 1] ∉ exampleSupportOneFig - exampleSupportOneFig := by
      decide
    exact hnot hmem
  · intro v hv
    have hmem :
        (![1, 0] : Fin 2 → ℤ) - ![0, 1] ∈ exampleSupportTwoFig - exampleSupportTwoFig :=
      diff_mem_sub_of_vadd_eq (by decide) (by decide) hv
    have hnot :
        (![1, 0] : Fin 2 → ℤ) - ![0, 1] ∉ exampleSupportTwoFig - exampleSupportTwoFig := by
      decide
    exact hnot hmem

end SupportFamilies

/-! ### Optimality and greedy-alignment analysis -/

section OptimalityAndGreedy

private lemma alignmentCost_ge_five_of_parity {S : Fin 3 → Finset (Fin 2 → ℤ)}
    (hS2_card : (S 2).card = 4) (hS2_odd : ∀ p ∈ S 2, (p 0 + p 1) % 2 = 1)
    (hS0_mixed : ∃ a ∈ S 0, ∃ b ∈ S 0, (a 0 + a 1) % 2 ≠ (b 0 + b 1) % 2)
    (v : Fin 3 → Fin 2 → ℤ) : 5 ≤ alignmentCost S v := by
  obtain ⟨a, ha0, b, hb0, hab⟩ := hS0_mixed
  have hshift : ∀ p ∈ v 2 +ᵥ S 2, (p 0 + p 1) % 2 = (v 2 0 + v 2 1 + 1) % 2 := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.1 hp
    have hs1 := hS2_odd s hs
    simp only [vadd_eq_add, Pi.add_apply]
    omega
  have hx_ne : ((v 0 +ᵥ a) 0 + (v 0 +ᵥ a) 1) % 2 ≠ ((v 0 +ᵥ b) 0 + (v 0 +ᵥ b) 1) % 2 := by
    simp only [vadd_eq_add, Pi.add_apply]
    omega
  have hex : ∃ z ∈ v 0 +ᵥ S 0, z ∉ v 2 +ᵥ S 2 := by
    by_cases ha : v 0 +ᵥ a ∈ v 2 +ᵥ S 2
    · refine ⟨v 0 +ᵥ b, Finset.mem_vadd_finset.2 ⟨b, hb0, rfl⟩, fun hb ↦ ?_⟩
      exact hx_ne ((hshift _ ha).trans (hshift _ hb).symm)
    · exact ⟨v 0 +ᵥ a, Finset.mem_vadd_finset.2 ⟨a, ha0, rfl⟩, ha⟩
  obtain ⟨z, hz0, hz2⟩ := hex
  have hsub : insert z (v 2 +ᵥ S 2) ⊆ alignedUnion S v := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp2
    · exact mem_alignedUnion.2 ⟨0, hz0⟩
    · exact mem_alignedUnion.2 ⟨2, hp2⟩
  have hcard2 : (v 2 +ᵥ S 2).card = 4 := by
    rw [card_vadd_finset_eq, hS2_card]
  rw [alignmentCost_def]
  calc
    5 = (v 2 +ᵥ S 2).card + 1 := by omega
    _ = (insert z (v 2 +ᵥ S 2)).card := (Finset.card_insert_of_notMem hz2).symm
    _ ≤ (alignedUnion S v).card := Finset.card_le_card hsub

/-- Every alignment of the text support family `exampleSupportsText` has cost at least `5`. -/
theorem alignmentCost_exampleSupportsText_ge (v : Fin 3 → Fin 2 → ℤ) :
    5 ≤ alignmentCost exampleSupportsText v :=
  alignmentCost_ge_five_of_parity (by decide) (by decide)
    ⟨![0, 0], by decide, ![1, 0], by decide, by decide⟩ v

/-- The optimal alignment cost of `exampleSupportsText` at `(0, (0, -1), (0, -1))` is `5`. -/
theorem alignmentCost_exampleSupportsText_optimal :
    alignmentCost exampleSupportsText ![0, ![0, -1], ![0, -1]] = 5 := by
  rw [alignmentCost_def, alignedUnion_def]
  decide

/-- The translation tuple `(0, (0, -1), (0, -1))` is an optimal alignment of
`exampleSupportsText`. -/
theorem isOptimalAlignment_exampleSupportsText :
    IsOptimalAlignment exampleSupportsText ![0, ![0, -1], ![0, -1]] := by
  rw [isOptimalAlignment_iff]
  intro w
  rw [alignmentCost_exampleSupportsText_optimal]
  exact alignmentCost_exampleSupportsText_ge w

private lemma isGreedyAlignment_fin3_of_isMinOn {S : Fin 3 → Finset (Fin 2 → ℤ)}
    {v : Fin 3 → Fin 2 → ℤ} (hv0 : v 0 = 0)
    (hv1 : IsMinOn (fun w ↦ (S 0 ∪ (w +ᵥ S 1)).card) (↑(S 0 - S 1) : Set (Fin 2 → ℤ)) (v 1))
    (hv2 : IsMinOn (fun w ↦ ((S 0 ∪ (v 1 +ᵥ S 1)) ∪ (w +ᵥ S 2)).card)
      (↑((S 0 ∪ (v 1 +ᵥ S 1)) - S 2) : Set (Fin 2 → ℤ)) (v 2)) :
    IsGreedyAlignment S v := by
  rw [isGreedyAlignment_iff]
  refine ⟨fun _ ↦ hv0, fun ℓ hℓ w ↦ ?_⟩
  have hcases : ℓ = 1 ∨ ℓ = 2 := by
    rcases ℓ with ⟨val, hval⟩
    change 0 < val at hℓ
    have hl : val = 1 ∨ val = 2 := by omega
    rcases hl with rfl | rfl
    · left; rfl
    · right; rfl
  rcases hcases with rfl | rfl
  · have hflt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [hflt1, Finset.singleton_biUnion, hv0, zero_vadd_finset_eq]
    exact isMinOn_card_union_vadd_sub_implies_global hv1 w
  · have hflt2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
    rw [hflt2, Finset.biUnion_insert, Finset.singleton_biUnion, hv0, zero_vadd_finset_eq]
    exact isMinOn_card_union_vadd_sub_implies_global hv2 w

/-- The translation tuple `(0, (0, 0), (0, 0))` is a valid greedy alignment of
`exampleSupportsText`. -/
theorem isGreedyAlignment_exampleSupportsText_nonoptimal :
    IsGreedyAlignment exampleSupportsText ![0, ![0, 0], ![0, 0]] := by
  refine isGreedyAlignment_fin3_of_isMinOn rfl ?_ ?_ <;>
    intro w hw <;> revert w hw <;> decide

/-- The greedy alignment `(0, (0, 0), (0, 0))` of `exampleSupportsText` has cost `6`. -/
theorem alignmentCost_exampleSupportsText_nonoptimal :
    alignmentCost exampleSupportsText ![0, ![0, 0], ![0, 0]] = 6 := by
  rw [alignmentCost_def, alignedUnion_def]
  decide

/-- The greedy alignment `(0, (0, 0), (0, 0))` of `exampleSupportsText` is not optimal. -/
theorem not_isOptimalAlignment_exampleSupportsText_nonoptimal :
    ¬ IsOptimalAlignment exampleSupportsText ![0, ![0, 0], ![0, 0]] := by
  intro hopt
  have hle := isOptimalAlignment_iff.1 hopt ![0, ![0, -1], ![0, -1]]
  rw [alignmentCost_exampleSupportsText_nonoptimal,
    alignmentCost_exampleSupportsText_optimal] at hle
  omega

/-- The translation tuple `(0, (0, -1), (0, -1))` is also a valid greedy alignment of
`exampleSupportsText` (achieving the optimal cost `5`). -/
theorem isGreedyAlignment_exampleSupportsText_optimal :
    IsGreedyAlignment exampleSupportsText ![0, ![0, -1], ![0, -1]] := by
  refine isGreedyAlignment_fin3_of_isMinOn rfl ?_ ?_ <;>
    intro w hw <;> revert w hw <;> decide

/-- Every alignment of the figure support family `exampleSupportsFig` has cost at least `5`. -/
theorem alignmentCost_exampleSupportsFig_ge (v : Fin 3 → Fin 2 → ℤ) :
    5 ≤ alignmentCost exampleSupportsFig v :=
  alignmentCost_ge_five_of_parity (by decide) (by decide)
    ⟨![0, 0], by decide, ![0, 1], by decide, by decide⟩ v

/-- The optimal alignment cost of `exampleSupportsFig` at `(0, (-1, 1), (-1, 0))` is `5`. -/
theorem alignmentCost_exampleSupportsFig_optimal :
    alignmentCost exampleSupportsFig ![0, ![-1, 1], ![-1, 0]] = 5 := by
  rw [alignmentCost_def, alignedUnion_def]
  decide

/-- The translation tuple `(0, (-1, 1), (-1, 0))` is an optimal alignment of
`exampleSupportsFig`. -/
theorem isOptimalAlignment_exampleSupportsFig :
    IsOptimalAlignment exampleSupportsFig ![0, ![-1, 1], ![-1, 0]] := by
  rw [isOptimalAlignment_iff]
  intro w
  rw [alignmentCost_exampleSupportsFig_optimal]
  exact alignmentCost_exampleSupportsFig_ge w

private lemma six_le_card_union_vadd_exampleSupportThree {U : Finset (Fin 2 → ℤ)}
    (hU_card : U.card = 4)
    (hU_even : (U.filter (fun p ↦ (p 0 + p 1) % 2 = 0)).card ≤ 2)
    (hU_odd : (U.filter (fun p ↦ (p 0 + p 1) % 2 = 1)).card ≤ 2)
    (w : Fin 2 → ℤ) :
    6 ≤ (U ∪ (w +ᵥ exampleSupportThree)).card := by
  have hS3 : ∀ p ∈ exampleSupportThree, (p 0 + p 1) % 2 = 1 := by decide
  have hS3_card : exampleSupportThree.card = 4 := by decide
  let c : ℤ := (w 0 + w 1 + 1) % 2
  have hsub : U ∩ (w +ᵥ exampleSupportThree) ⊆ U.filter (fun p ↦ (p 0 + p 1) % 2 = c) := by
    intro p hp
    rw [Finset.mem_inter, Finset.mem_vadd_finset] at hp
    obtain ⟨hpU, s, hs, rfl⟩ := hp
    refine Finset.mem_filter.2 ⟨hpU, ?_⟩
    have hs1 := hS3 s hs
    simp only [vadd_eq_add, Pi.add_apply, c]
    omega
  have hinter_le : (U ∩ (w +ᵥ exampleSupportThree)).card ≤ 2 := by
    refine (Finset.card_le_card hsub).trans ?_
    have hc : c = 0 ∨ c = 1 := by omega
    rcases hc with hc0 | hc1
    · simpa [hc0] using hU_even
    · simpa [hc1] using hU_odd
  have hsum := Finset.card_union_add_card_inter U (w +ᵥ exampleSupportThree)
  have hw3 : (w +ᵥ exampleSupportThree).card = 4 := by
    rw [card_vadd_finset_eq, hS3_card]
  omega

/-- Every greedy alignment of the figure support family `exampleSupportsFig` has cost `6`. -/
theorem alignmentCost_eq_six_of_isGreedyAlignment_exampleSupportsFig
    {v : Fin 3 → Fin 2 → ℤ} (hv : IsGreedyAlignment exampleSupportsFig v) :
    alignmentCost exampleSupportsFig v = 6 := by
  rw [isGreedyAlignment_iff] at hv
  have hv0 : v 0 = 0 := hv.1 (by decide)
  have hmin1 : (exampleSupportOneFig ∪ (v 1 +ᵥ exampleSupportTwoFig)).card ≤ 4 := by
    have hflt1 : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    have hstep1 := hv.2 1 (by decide) 0
    rw [hflt1, Finset.singleton_biUnion, hv0, zero_vadd_finset_eq] at hstep1
    have hzero :
        (exampleSupportOneFig ∪ ((0 : Fin 2 → ℤ) +ᵥ exampleSupportTwoFig)).card = 4 := by
      decide
    exact hstep1.trans_eq hzero
  have hv1_sub : v 1 ∈ exampleSupportOneFig - exampleSupportTwoFig :=
    mem_sub_of_card_union_vadd_lt (hmin1.trans_lt (by decide))
  have hv1_cases : v 1 = ![0, 0] ∨ v 1 = ![0, 1] ∨ v 1 = ![-1, 0] := by
    have hcand : ∀ x ∈ exampleSupportOneFig - exampleSupportTwoFig,
        (exampleSupportOneFig ∪ (x +ᵥ exampleSupportTwoFig)).card ≤ 4 →
        x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![-1, 0] := by
      decide
    exact hcand (v 1) hv1_sub hmin1
  have hflt2 : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
  have hstep2 := hv.2 2 (by decide)
  rw [hflt2, Finset.biUnion_insert, Finset.singleton_biUnion, hv0, zero_vadd_finset_eq] at hstep2
  have hstep2' : ∀ w : Fin 2 → ℤ,
      ((exampleSupportOneFig ∪ (v 1 +ᵥ exampleSupportTwoFig)) ∪
        (v 2 +ᵥ exampleSupportThree)).card ≤
      ((exampleSupportOneFig ∪ (v 1 +ᵥ exampleSupportTwoFig)) ∪
        (w +ᵥ exampleSupportThree)).card := hstep2
  have hunion : alignedUnion exampleSupportsFig v =
      (exampleSupportOneFig ∪ (v 1 +ᵥ exampleSupportTwoFig)) ∪
        (v 2 +ᵥ exampleSupportThree) := by
    ext x
    simp only [mem_alignedUnion, Finset.mem_union]
    constructor
    · rintro ⟨⟨_ | _ | _ | _, hval⟩, hi⟩
      · exact Or.inl (Or.inl (by simpa [exampleSupportsFig, hv0, zero_vadd_finset_eq] using hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
      · omega
    · rintro ((hx | hx) | hx)
      · exact ⟨0, by simpa [exampleSupportsFig, hv0, zero_vadd_finset_eq] using hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
  rw [alignmentCost_def, hunion]
  rcases hv1_cases with hv1 | hv1 | hv1 <;> rw [hv1] at hstep2' ⊢
  · exact le_antisymm ((hstep2' ![0, 0]).trans_eq (by decide))
      (six_le_card_union_vadd_exampleSupportThree (by decide) (by decide) (by decide) (v 2))
  · exact le_antisymm ((hstep2' ![0, 0]).trans_eq (by decide))
      (six_le_card_union_vadd_exampleSupportThree (by decide) (by decide) (by decide) (v 2))
  · exact le_antisymm ((hstep2' ![-1, 0]).trans_eq (by decide))
      (six_le_card_union_vadd_exampleSupportThree (by decide) (by decide) (by decide) (v 2))

/-- In particular, `greedyAlignment exampleSupportsFig` achieves alignment cost `6`. -/
theorem alignmentCost_greedyAlignment_exampleSupportsFig :
    alignmentCost exampleSupportsFig (greedyAlignment exampleSupportsFig) = 6 :=
  alignmentCost_eq_six_of_isGreedyAlignment_exampleSupportsFig
    (greedyAlignment_isGreedyAlignment exampleSupportsFig)

/-- No greedy alignment of `exampleSupportsFig` is optimal. -/
theorem not_isOptimalAlignment_of_isGreedyAlignment_exampleSupportsFig
    {v : Fin 3 → Fin 2 → ℤ} (hv : IsGreedyAlignment exampleSupportsFig v) :
    ¬ IsOptimalAlignment exampleSupportsFig v := by
  intro hopt
  have hle := isOptimalAlignment_iff.1 hopt ![0, ![-1, 1], ![-1, 0]]
  rw [alignmentCost_eq_six_of_isGreedyAlignment_exampleSupportsFig hv,
    alignmentCost_exampleSupportsFig_optimal] at hle
  omega

end OptimalityAndGreedy

end Papers.arxiv_2501_00156
