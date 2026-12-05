module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari Abdou, Bouzid Mosbahi,
   "Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz
   algebras", arXiv:2501.10887, https://arxiv.org/abs/2501.10887. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10887.Algebras
public import Papers.arxiv_2501_10887.SystemAlgorithm
public import Papers.arxiv_2501_10887.Derivations
public import Papers.arxiv_2501_10887.AntiDerivations
public import Papers.arxiv_2501_10887.BiderivationsPart1
public import Papers.arxiv_2501_10887.BiderivationsPart2
public import Papers.arxiv_2501_10887.BiderivationsPart3
public import Papers.arxiv_2501_10887.BiderivationsPart4
public import Papers.arxiv_2501_10887.OmittedAlgebras

/-!
# Classification Bounds, Table 3 Witnesses, and Omission Counterexamples

Synthesizes the Section 2 classification representatives `L₁`–`L₂₁`, Section 5 `L₁` biderivation
basis verification, concrete counterexamples and witnesses for all seven Table 3 discrepancies,
sharp isomorphism-invariant dimension ranges across `IsIsoToListedRepresentative`, and
non-isomorphism and Corollary 5.1 counterexamples for the omitted 4-dimensional nilpotent algebras
`AbelianFour`, `SplitFour`, and `IndecompOmittedFour`, all verified under standard Lean axioms.

## Main declarations

- `IsIsoToListedRepresentative`, `isIsoToListedRepresentative_iff`,
  `listedRepresentative_properties`: isomorphism-class predicate for the 21 listed families
  `L₁`–`L₂₁` and forward dimension/nilpotency/non-Lie properties.
- `L1_bideriv_e1_e1`, `L1_bideriv_e2_e1`, `L1_bideriv_e3_e1`: Section 5 `L₁` biderivation basis
  compatibility checks.
- `table3_L3_finrank_ne_five`, `table3_L7_finrank_ne_five`, `table3_L7_not_derEq`,
  `table3_L7_entry32_witness`, `table3_L10_not_antiDerEq`, `table3_L10_not_compatEq`,
  `table3_L12_entry32_independent`, `table3_L13_one_finrank_ne_eight`,
  `table3_L14_finrank_ne_four`, `table3_L14_upper_block_witness`, `table3_L20_not_derEq`,
  `table3_L20_not_antiDerEq`, `table3_L20_neg_one_d11_witness`: Table 3 counterexamples and
  witnesses.
- `finrank_derivation_mem_Icc_of_isIsoToListedRepresentative`,
  `finrank_antiDerivation_mem_Icc_of_isIsoToListedRepresentative`,
  `finrank_antiDerivation_ne_ten_of_isIsoToListedRepresentative`,
  `finrank_biderivation_mem_Icc_of_isIsoToListedRepresentative`,
  `finrank_derivation_of_finrank_antiDerivation_eq_nine`,
  `listedRepresentative_dimension_extrema`: sharp dimension ranges `[3, 7]`, `[3, 9]`, and
  `[3, 12]` across `IsIsoToListedRepresentative` and extremal witnesses.
- `not_isIsoToListedRepresentative_abelianFour`, `not_isIsoToListedRepresentative_splitFour`,
  `not_isIsoToListedRepresentative_indecompOmittedFour`,
  `corollary_unrestricted_counterexample_abelianFour`,
  `corollary_nonLie_counterexample_splitFour`: non-isomorphism of the three omitted algebras and
  counterexamples to the unrestricted Corollary 5.1 dimension bounds.

## Source correspondence

- `main.tex` (arXiv:2501.10887, lines 211–325): Section 2
  classification representatives `L₁`–`L₂₁`.
- `main.tex` (arXiv:2501.10887, lines 890–1281): Table 3
  biderivations and Section 5 `L₁` basis compatibility proof.
- `main.tex` (arXiv:2501.10887, lines 1304–1310): Corollary 5.1
  dimension-range statement.

## Formalization notes

- Table 3 (`main.tex`, arXiv:2501.10887, lines 890–1256) contains
  seven discrepancies: `L₃` (`dim = 6 ≠ 5`), `L₇` (`(3, 2) = d₃₂`, `dim = 7 ≠ 5`), `L₁₀` (`D`
  entry `(3, 2) = d₃₂`), `L₁₂` (`d` entry `(3, 2) = d₃₂`), `L₁₃(α)` (`α = 1` gives `dim = 12 ≠
  8`), `L₁₄(α)` (nonzero upper `3 × 3` block, `dim ∈ {7, 9}`, never `4`), and `L₂₀(α)` (sign
  error at `(1, 1)` and omitted `α = -1` branch).
- Corollary 5.1 (`main.tex`, arXiv:2501.10887, lines 1304–1310):
  across the 21 listed families `L₁`–`L₂₁`, `dim AntiDer` ranges over `[3, 9]` and never attains
  `10` (`finrank_antiDerivation_ne_ten_of_isIsoToListedRepresentative`); unrestricted
  4-dimensional nilpotent right Leibniz algebras (`AbelianFour`, `SplitFour`) exceed `(7, 10, 12)`
  (`corollary_unrestricted_counterexample_abelianFour`,
  `corollary_nonLie_counterexample_splitFour`).
-/

public section

namespace Papers.arxiv_2501_10887

open scoped Papers.arxiv_2501_10887

/-! ### Section 2 classification representatives and transfer lemmas -/

/-- An algebra `A` over `ℂ` belongs to the isomorphism class of the 21 representative families
`L₁`–`L₂₁` listed in Section 2 of `arXiv:2501.10887` (`main.tex` lines 211–325) if it admits a
`RightLeibnizEquiv ℂ` to one of those representatives within its stated parameter domain. -/
def IsIsoToListedRepresentative (A : Type*) [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A] :
    Prop :=
  Nonempty (RightLeibnizEquiv ℂ A L1) ∨
    Nonempty (RightLeibnizEquiv ℂ A L2) ∨
    Nonempty (RightLeibnizEquiv ℂ A L3) ∨
    (∃ α : ℂ, (α = 0 ∨ α = 1) ∧ Nonempty (RightLeibnizEquiv ℂ A (L4 α))) ∨
    Nonempty (RightLeibnizEquiv ℂ A L5) ∨
    Nonempty (RightLeibnizEquiv ℂ A L6) ∨
    Nonempty (RightLeibnizEquiv ℂ A L7) ∨
    Nonempty (RightLeibnizEquiv ℂ A L8) ∨
    Nonempty (RightLeibnizEquiv ℂ A L9) ∨
    Nonempty (RightLeibnizEquiv ℂ A L10) ∨
    Nonempty (RightLeibnizEquiv ℂ A L11) ∨
    Nonempty (RightLeibnizEquiv ℂ A L12) ∨
    (∃ α : ℂ, Nonempty (RightLeibnizEquiv ℂ A (L13 α))) ∨
    (∃ α : ℂ, Nonempty (RightLeibnizEquiv ℂ A (L14 α))) ∨
    Nonempty (RightLeibnizEquiv ℂ A L15) ∨
    Nonempty (RightLeibnizEquiv ℂ A L16) ∨
    Nonempty (RightLeibnizEquiv ℂ A L17) ∨
    Nonempty (RightLeibnizEquiv ℂ A L18) ∨
    Nonempty (RightLeibnizEquiv ℂ A L19) ∨
    (∃ (α : ℂ) (hα : α ≠ 1), Nonempty (RightLeibnizEquiv ℂ A (L20 α hα))) ∨
    Nonempty (RightLeibnizEquiv ℂ A L21)

/-- Characterization of `IsIsoToListedRepresentative` across the 21 listed families. -/
theorem isIsoToListedRepresentative_iff (A : Type*) [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] :
    IsIsoToListedRepresentative A ↔
      Nonempty (RightLeibnizEquiv ℂ A L1) ∨
        Nonempty (RightLeibnizEquiv ℂ A L2) ∨
        Nonempty (RightLeibnizEquiv ℂ A L3) ∨
        (∃ α : ℂ, (α = 0 ∨ α = 1) ∧ Nonempty (RightLeibnizEquiv ℂ A (L4 α))) ∨
        Nonempty (RightLeibnizEquiv ℂ A L5) ∨
        Nonempty (RightLeibnizEquiv ℂ A L6) ∨
        Nonempty (RightLeibnizEquiv ℂ A L7) ∨
        Nonempty (RightLeibnizEquiv ℂ A L8) ∨
        Nonempty (RightLeibnizEquiv ℂ A L9) ∨
        Nonempty (RightLeibnizEquiv ℂ A L10) ∨
        Nonempty (RightLeibnizEquiv ℂ A L11) ∨
        Nonempty (RightLeibnizEquiv ℂ A L12) ∨
        (∃ α : ℂ, Nonempty (RightLeibnizEquiv ℂ A (L13 α))) ∨
        (∃ α : ℂ, Nonempty (RightLeibnizEquiv ℂ A (L14 α))) ∨
        Nonempty (RightLeibnizEquiv ℂ A L15) ∨
        Nonempty (RightLeibnizEquiv ℂ A L16) ∨
        Nonempty (RightLeibnizEquiv ℂ A L17) ∨
        Nonempty (RightLeibnizEquiv ℂ A L18) ∨
        Nonempty (RightLeibnizEquiv ℂ A L19) ∨
        (∃ (α : ℂ) (hα : α ≠ 1), Nonempty (RightLeibnizEquiv ℂ A (L20 α hα))) ∨
        Nonempty (RightLeibnizEquiv ℂ A L21) := Iff.rfl

private lemma bracketSubmodule_map {A B : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A]
    [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B] (e : RightLeibnizEquiv ℂ A B)
    (U V : Submodule ℂ A) :
    (RightLeibnizAlgebra.bracketSubmodule ℂ A U V).map (e.toLinearEquiv : A →ₗ[ℂ] B) =
      RightLeibnizAlgebra.bracketSubmodule ℂ B (U.map (e.toLinearEquiv : A →ₗ[ℂ] B))
        (V.map (e.toLinearEquiv : A →ₗ[ℂ] B)) := by
  rw [RightLeibnizAlgebra.bracketSubmodule_def, RightLeibnizAlgebra.bracketSubmodule_def,
    Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map, LinearEquiv.coe_coe,
    RightLeibnizEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (e.map_lie u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨⁅u, v⁆, ⟨u, hu, v, hv, rfl⟩, e.map_lie u v⟩

private lemma lowerCentralSeries_map {A B : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A]
    [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B] (e : RightLeibnizEquiv ℂ A B) (n : ℕ) :
    (RightLeibnizAlgebra.lowerCentralSeries ℂ A n).map (e.toLinearEquiv : A →ₗ[ℂ] B) =
      RightLeibnizAlgebra.lowerCentralSeries ℂ B n := by
  induction n with
  | zero =>
    simp [RightLeibnizAlgebra.lowerCentralSeries_zero, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective]
  | succ n ih =>
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_succ,
      bracketSubmodule_map, ih, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective]

private lemma isNilpotent_of_equiv {A B : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A]
    [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B] (e : RightLeibnizEquiv ℂ A B)
    (hB : RightLeibnizAlgebra.IsNilpotent ℂ B) : RightLeibnizAlgebra.IsNilpotent ℂ A := by
  obtain ⟨n, hn⟩ := hB
  refine ⟨n, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem : e x ∈ RightLeibnizAlgebra.lowerCentralSeries ℂ B n := by
    rw [← lowerCentralSeries_map e n]
    exact Submodule.mem_map_of_mem hx
  rw [hn, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot ℂ).mpr (e.toLinearEquiv.injective (hmem.trans (map_zero e).symm))

private lemma exists_lie_self_ne_zero_of_equiv {A B : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B]
    (e : RightLeibnizEquiv ℂ A B) (hB : ∃ y : B, ⁅y, y⁆ ≠ 0) : ∃ x : A, ⁅x, x⁆ ≠ 0 := by
  obtain ⟨y, hy⟩ := hB
  refine ⟨e.symm y, fun h0 ↦ hy ?_⟩
  have hmap := congrArg e h0
  rw [e.map_lie, e.apply_symm_apply, map_zero] at hmap
  exact hmap

private lemma properties_of_equiv {A B : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A]
    [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B] (h : Nonempty (RightLeibnizEquiv ℂ A B))
    (hdim : Module.finrank ℂ B = 4) (hnil : RightLeibnizAlgebra.IsNilpotent ℂ B)
    (hnl : ∃ y : B, ⁅y, y⁆ ≠ 0) :
    Module.finrank ℂ A = 4 ∧ RightLeibnizAlgebra.IsNilpotent ℂ A ∧ (∃ x : A, ⁅x, x⁆ ≠ 0) := by
  obtain ⟨e⟩ := h
  exact ⟨e.toLinearEquiv.finrank_eq.trans hdim, isNilpotent_of_equiv e hnil,
    exists_lie_self_ne_zero_of_equiv e hnl⟩

/-- Every right Leibniz algebra isomorphic to one of the 21 listed representatives `L₁`–`L₂₁`
is 4-dimensional, nilpotent, and non-Lie (`∃ x, ⁅x, x⁆ ≠ 0`). -/
theorem listedRepresentative_properties (A : Type*) [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] :
    IsIsoToListedRepresentative A →
      Module.finrank ℂ A = 4 ∧ RightLeibnizAlgebra.IsNilpotent ℂ A ∧ (∃ x : A, ⁅x, x⁆ ≠ 0) := by
  rw [isIsoToListedRepresentative_iff]
  rintro (h | h | h | ⟨α, _, h⟩ | h | h | h | h | h | h | h | h | ⟨α, h⟩ | ⟨α, h⟩ | h | h | h |
    h | h | ⟨α, hα, h⟩ | h)
  · exact properties_of_equiv h (finrank_alg4 gamma1) isNilpotent_L1 exists_lie_self_ne_zero_L1
  · exact properties_of_equiv h (finrank_alg4 gamma2) isNilpotent_L2 exists_lie_self_ne_zero_L2
  · exact properties_of_equiv h (finrank_alg4 gamma3) isNilpotent_L3 exists_lie_self_ne_zero_L3
  · exact properties_of_equiv h (finrank_alg4 (gamma4 α)) (isNilpotent_L4 α)
      (exists_lie_self_ne_zero_L4 α)
  · exact properties_of_equiv h (finrank_alg4 gamma5) isNilpotent_L5 exists_lie_self_ne_zero_L5
  · exact properties_of_equiv h (finrank_alg4 gamma6) isNilpotent_L6 exists_lie_self_ne_zero_L6
  · exact properties_of_equiv h (finrank_alg4 gamma7) isNilpotent_L7 exists_lie_self_ne_zero_L7
  · exact properties_of_equiv h (finrank_alg4 gamma8) isNilpotent_L8 exists_lie_self_ne_zero_L8
  · exact properties_of_equiv h (finrank_alg4 gamma9) isNilpotent_L9 exists_lie_self_ne_zero_L9
  · exact properties_of_equiv h (finrank_alg4 gamma10) isNilpotent_L10 exists_lie_self_ne_zero_L10
  · exact properties_of_equiv h (finrank_alg4 gamma11) isNilpotent_L11 exists_lie_self_ne_zero_L11
  · exact properties_of_equiv h (finrank_alg4 gamma12) isNilpotent_L12 exists_lie_self_ne_zero_L12
  · exact properties_of_equiv h (finrank_alg4 (gamma13 α)) (isNilpotent_L13 α)
      (exists_lie_self_ne_zero_L13 α)
  · exact properties_of_equiv h (finrank_alg4 (gamma14 α)) (isNilpotent_L14 α)
      (exists_lie_self_ne_zero_L14 α)
  · exact properties_of_equiv h (finrank_alg4 gamma15) isNilpotent_L15 exists_lie_self_ne_zero_L15
  · exact properties_of_equiv h (finrank_alg4 gamma16) isNilpotent_L16 exists_lie_self_ne_zero_L16
  · exact properties_of_equiv h (finrank_alg4 gamma17) isNilpotent_L17 exists_lie_self_ne_zero_L17
  · exact properties_of_equiv h (finrank_alg4 gamma18) isNilpotent_L18 exists_lie_self_ne_zero_L18
  · exact properties_of_equiv h (finrank_alg4 gamma19) isNilpotent_L19 exists_lie_self_ne_zero_L19
  · exact properties_of_equiv h (finrank_alg4 (gamma20 α hα)) (isNilpotent_L20 α hα)
      (exists_lie_self_ne_zero_L20 α hα)
  · exact properties_of_equiv h (finrank_alg4 gamma21) isNilpotent_L21 exists_lie_self_ne_zero_L21

/-! ### Section 5 `L₁` biderivation basis compatibility proof -/

private lemma L1_bideriv_toDeriv_basis_val (c : Fin 3 → ℂ) (i j : Fin 4) :
    ((biderivEquivL1 c).toDeriv (basis4 gamma1 j)).val i =
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 1) (c 0) 0 0) i j := by
  have h := congrFun (congrFun (biderivEquivL1_toMatrix_fst c) i) j
  simpa [LinearMap.toMatrix_apply] using h

private lemma L1_bideriv_toAntiDeriv_basis_val (c : Fin 3 → ℂ) (i j : Fin 4) :
    ((biderivEquivL1 c).toAntiDeriv (basis4 gamma1 j)).val i =
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 (c 0) 0 0 0) (row4 (c 2) 0 0 0) i j := by
  have h := congrFun (congrFun (biderivEquivL1_toMatrix_snd c) i) j
  simpa [LinearMap.toMatrix_apply] using h

/-- Explicit `L₁` biderivation basis compatibility on `e₁` (`main.tex` lines 1267, 1271). -/
theorem L1_bideriv_e1_e1 (c : Fin 3 → ℂ) :
    let b := biderivEquivL1 c
    ⁅b.toDeriv (basis4 gamma1 0), basis4 gamma1 0⁆ = c 0 • basis4 gamma1 3 ∧
      ⁅b.toAntiDeriv (basis4 gamma1 0), basis4 gamma1 0⁆ = c 0 • basis4 gamma1 3 := by
  intro b
  have hd0 : b.toDeriv (basis4 gamma1 0) =
      c 0 • basis4 gamma1 2 + c 1 • basis4 gamma1 3 := by
    ext s
    fin_cases s <;> (dsimp only [b]; rw [L1_bideriv_toDeriv_basis_val]; simp)
  have ha0 : b.toAntiDeriv (basis4 gamma1 0) =
      c 0 • basis4 gamma1 2 + c 2 • basis4 gamma1 3 := by
    ext s
    fin_cases s <;> (dsimp only [b]; rw [L1_bideriv_toAntiDeriv_basis_val]; simp)
  rw [hd0, ha0]
  constructor <;>
    (ext s; fin_cases s <;>
      simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply])

/-- Explicit `L₁` biderivation basis compatibility on `e₂` (`main.tex` lines 1276–1277). -/
theorem L1_bideriv_e2_e1 (c : Fin 3 → ℂ) :
    let b := biderivEquivL1 c
    ⁅b.toDeriv (basis4 gamma1 1), basis4 gamma1 0⁆ = 0 ∧
      ⁅b.toAntiDeriv (basis4 gamma1 1), basis4 gamma1 0⁆ = 0 := by
  intro b
  have hd1 : b.toDeriv (basis4 gamma1 1) = c 0 • basis4 gamma1 3 := by
    ext s
    fin_cases s <;> (dsimp only [b]; rw [L1_bideriv_toDeriv_basis_val]; simp)
  have ha1 : b.toAntiDeriv (basis4 gamma1 1) = 0 := by
    ext s
    fin_cases s <;> (dsimp only [b]; rw [L1_bideriv_toAntiDeriv_basis_val]; simp)
  rw [hd1, ha1, RightLeibnizRing.zero_lie]
  refine ⟨?_, rfl⟩
  ext s
  fin_cases s <;>
    simp [LinearMap.rightLeibnizTableBracket_apply, Fin.sum_univ_four, Pi.single_apply]

/-- Explicit `L₁` biderivation basis compatibility on `e₃` (`main.tex` lines 1276–1277). -/
theorem L1_bideriv_e3_e1 (c : Fin 3 → ℂ) :
    let b := biderivEquivL1 c
    ⁅b.toDeriv (basis4 gamma1 2), basis4 gamma1 0⁆ = 0 ∧
      ⁅b.toAntiDeriv (basis4 gamma1 2), basis4 gamma1 0⁆ = 0 := by
  intro b
  have hd2 : b.toDeriv (basis4 gamma1 2) = 0 := by
    ext s
    fin_cases s <;> (dsimp only [b]; rw [L1_bideriv_toDeriv_basis_val]; simp)
  have ha2 : b.toAntiDeriv (basis4 gamma1 2) = 0 := by
    ext s
    fin_cases s <;> (dsimp only [b]; rw [L1_bideriv_toAntiDeriv_basis_val]; simp)
  rw [hd2, ha2, RightLeibnizRing.zero_lie]
  exact ⟨rfl, rfl⟩

/-! ### Table 3 discrepancy counterexamples and witnesses -/

/-- Counterexample for Table 3 `L₃` (`main.tex` lines 928–942): `dim BiDer(L₃) = 6 ≠ 5`. -/
theorem table3_L3_finrank_ne_five :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L3) ≠ 5 := by
  rw [finrank_biderivation_L3]
  decide

/-- Counterexample for Table 3 `L₇` (`main.tex` lines 992–1006): `dim BiDer(L₇) = 7 ≠ 5`. -/
theorem table3_L7_finrank_ne_five :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L7) ≠ 5 := by
  rw [finrank_biderivation_L7]
  decide

/-- Counterexample for Table 3 `L₇` (`main.tex` lines 992–1006): the printed derivation matrix
with `(3, 1) = (3, 2) = 1` and `(4, 3) = 0` fails `derEq gamma7` at `(1, 0, 3)`. -/
theorem table3_L7_not_derEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 1 0 0) (row4 0 0 0 0)
    ¬ derEq gamma7 M := by
  dsimp only
  intro h
  have h103 := derEq_eval h 1 0 3
  simp at h103

/-- Witness for Table 3 `L₇` (`main.tex` lines 992–1006): there exists a genuine biderivation
of `L₇` whose derivation component has `(3, 2) = 1` and `(3, 1) = 0`. -/
theorem table3_L7_entry32_witness :
    ∃ b : RightLeibnizLeftCompatBiderivation ℂ L7,
      LinearMap.toMatrix (basis4 gamma7) (basis4 gamma7) (b.toDeriv : L7 →ₗ[ℂ] L7) 2 1 = 1 ∧
        LinearMap.toMatrix (basis4 gamma7) (basis4 gamma7) (b.toDeriv : L7 →ₗ[ℂ] L7) 2 0 = 0 := by
  refine ⟨biderivEquivL7 (fun k ↦ if k = 2 then 1 else 0), ?_⟩
  simp

/-- Counterexample for Table 3 `L₁₀` (`main.tex` lines 1053–1067): the printed antiderivation
matrix `D` with `(3, 1) = (3, 2) = 1` and `(4, 3) = 0` fails `antiDerEq gamma10` at
`(0, 1, 3)`. -/
theorem table3_L10_not_antiDerEq :
    let N : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 1 0 0) (row4 0 0 0 0)
    ¬ antiDerEq gamma10 N := by
  dsimp only
  intro h
  have h013 := antiDerEq_eval h 0 1 3
  simp at h013

/-- Counterexample for Table 3 `L₁₀` (`main.tex` lines 1053–1067): the printed antiderivation
matrix `D` with `(3, 1) = (3, 2) = 1` and `(4, 3) = 0` fails `compatEq gamma10` against `d` with
`(3, 1) = 1` and `(3, 2) = 0` at `(1, 0, 3)`. -/
theorem table3_L10_not_compatEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 0 0 0) (row4 0 0 0 0)
    let N : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 1 1 0 0) (row4 0 0 0 0)
    ¬ compatEq gamma10 M N := by
  dsimp only
  intro h
  have h103 := compatEq_eval h 1 0 3
  simp at h103

/-- Witness for Table 3 `L₁₂` (`main.tex` lines 1085–1099): there exists a genuine biderivation
of `L₁₂` whose derivation component has `(3, 2) = 1` and `(3, 1) = 0`. -/
theorem table3_L12_entry32_independent :
    ∃ b : RightLeibnizLeftCompatBiderivation ℂ L12,
      LinearMap.toMatrix (basis4 gamma12) (basis4 gamma12) (b.toDeriv : L12 →ₗ[ℂ] L12) 2 1 = 1 ∧
        LinearMap.toMatrix (basis4 gamma12) (basis4 gamma12)
          (b.toDeriv : L12 →ₗ[ℂ] L12) 2 0 = 0 := by
  refine ⟨biderivEquivL12 (fun k ↦ if k = 1 then 1 else 0), ?_⟩
  simp

/-- Counterexample for Table 3 `L₁₃(1)` (`main.tex` lines 1101–1115): `dim BiDer(L₁₃(1)) = 12 ≠
8`. -/
theorem table3_L13_one_finrank_ne_eight :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L13 1)) ≠ 8 := by
  rw [finrank_biderivation_L13_one]
  decide

/-- Counterexample for Table 3 `L₁₄(α)` (`main.tex` lines 1117–1131): `dim BiDer(L₁₄(α))` is
never `4` for any `α : ℂ`. -/
theorem table3_L14_finrank_ne_four (α : ℂ) :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ (L14 α)) ≠ 4 := by
  by_cases hα : α ^ 2 + 1 = 0
  · rw [finrank_biderivation_L14_sq_neg_one α hα]
    decide
  · rw [finrank_biderivation_L14_ne_sq_neg_one α hα]
    decide

/-- Witness for Table 3 `L₁₄(α)` (`main.tex` lines 1117–1131): for every `α : ℂ`, there exists a
genuine biderivation whose derivation component has `(3, 3) = 1`. -/
theorem table3_L14_upper_block_witness (α : ℂ) :
    ∃ b : RightLeibnizLeftCompatBiderivation ℂ (L14 α),
      LinearMap.toMatrix (basis4 (gamma14 α)) (basis4 (gamma14 α))
        (b.toDeriv : L14 α →ₗ[ℂ] L14 α) 2 2 = 1 := by
  by_cases hα : α ^ 2 + 1 = 0
  · refine ⟨biderivEquivL14SqNegOne α hα (fun k ↦ if k = 0 then 1 else 0), ?_⟩
    simp
  · refine ⟨biderivEquivL14NeSqNegOne α hα (fun k ↦ if k = 0 then 1 else 0), ?_⟩
    simp

/-- Counterexample for Table 3 `L₂₀(α)` (`main.tex` lines 1223–1237): at `α = 0` and `d₂₂ = 1`,
the printed formula `(1, 1) = (α - 1)/(α + 1) * d₂₂ = -1` fails `derEq (gamma20 0 zero_ne_one)`
at `(0, 1, 3)`. -/
theorem table3_L20_not_derEq :
    let M : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 (((0 - 1) / (0 + 1) : ℂ) * 1) 0 0 0) (row4 0 1 0 0) (row4 0 0 2 0)
        (row4 0 0 0 ((2 / (0 + 1) : ℂ) * 1))
    ¬ derEq (gamma20 0 zero_ne_one) M := by
  dsimp only
  intro h
  have h013 := derEq_eval h 0 1 3
  simp at h013

/-- Counterexample for Table 3 `L₂₀(α)` (`main.tex` lines 1223–1237): at `α = 0` and `d₂₂ = 1`,
the printed formula `(1, 1) = (α - 1)/(α + 1) * d₂₂ = -1` fails
`antiDerEq (gamma20 0 zero_ne_one)` at `(0, 1, 3)`. -/
theorem table3_L20_not_antiDerEq :
    let N : Matrix (Fin 4) (Fin 4) ℂ :=
      mat4 (row4 (((0 - 1) / (0 + 1) : ℂ) * 1) 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0)
        (row4 0 0 0 0)
    ¬ antiDerEq (gamma20 0 zero_ne_one) N := by
  dsimp only
  intro h
  have h013 := antiDerEq_eval h 0 1 3
  simp at h013
  norm_num at h013

/-- Witness for Table 3 `L₂₀(-1)` (`main.tex` lines 1223–1237): at `α = -1`, there exists a
genuine biderivation with `(1, 1) = 1` and `(2, 2) = 0`. -/
theorem table3_L20_neg_one_d11_witness :
    ∃ b : RightLeibnizLeftCompatBiderivation ℂ (L20 (-1) (by norm_num)),
      LinearMap.toMatrix (basis4 (gamma20 (-1) (by norm_num)))
          (basis4 (gamma20 (-1) (by norm_num)))
          (b.toDeriv : L20 (-1) (by norm_num) →ₗ[ℂ] L20 (-1) (by norm_num)) 0 0 = 1 ∧
        LinearMap.toMatrix (basis4 (gamma20 (-1) (by norm_num)))
            (basis4 (gamma20 (-1) (by norm_num)))
            (b.toDeriv : L20 (-1) (by norm_num) →ₗ[ℂ] L20 (-1) (by norm_num)) 1 1 = 0 := by
  refine ⟨biderivEquivL20NegOne (fun k ↦ if k = 0 then 1 else 0), ?_⟩
  simp

/-! ### Dimension ranges across `IsIsoToListedRepresentative` and omission counterexamples -/

private lemma finrank_derivation_of_equiv {A B : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B]
    (h : Nonempty (RightLeibnizEquiv ℂ A B)) :
    Module.finrank ℂ (RightLeibnizDerivation ℂ A) =
      Module.finrank ℂ (RightLeibnizDerivation ℂ B) := by
  obtain ⟨e⟩ := h
  exact e.derivLieEquiv.toLinearEquiv.finrank_eq

private lemma finrank_antiDerivation_of_equiv {A B : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B]
    (h : Nonempty (RightLeibnizEquiv ℂ A B)) :
    Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A) =
      Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ B) := by
  obtain ⟨e⟩ := h
  exact e.rightSlotAntiDerivLinearEquiv.finrank_eq

private lemma finrank_biderivation_of_equiv {A B : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B]
    (h : Nonempty (RightLeibnizEquiv ℂ A B)) :
    Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ A) =
      Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ B) := by
  obtain ⟨e⟩ := h
  exact e.leftCompatBiderivEquiv.finrank_eq

private lemma finrank_summary_of_equiv {A B : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] [RightLeibnizRing B] [RightLeibnizAlgebra ℂ B]
    (h : Nonempty (RightLeibnizEquiv ℂ A B))
    {d a b : ℕ}
    (hd : Module.finrank ℂ (RightLeibnizDerivation ℂ B) = d)
    (ha : Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ B) = a)
    (hb : Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ B) = b)
    (hbound : (3 ≤ d ∧ d ≤ 7) ∧ (3 ≤ a ∧ a ≤ 9) ∧ (3 ≤ b ∧ b ≤ 12) ∧ (a = 9 → d = 5 ∨ d = 7)) :
    let dA := Module.finrank ℂ (RightLeibnizDerivation ℂ A)
    let aA := Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A)
    let bA := Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ A)
    (3 ≤ dA ∧ dA ≤ 7) ∧ (3 ≤ aA ∧ aA ≤ 9) ∧ (3 ≤ bA ∧ bA ≤ 12) ∧ (aA = 9 → dA = 5 ∨ dA = 7) := by
  rw [finrank_derivation_of_equiv h, finrank_antiDerivation_of_equiv h,
    finrank_biderivation_of_equiv h, hd, ha, hb]
  exact hbound

private lemma finrank_cases_of_isIsoToListedRepresentative {A : Type*} [RightLeibnizRing A]
    [RightLeibnizAlgebra ℂ A] (h : IsIsoToListedRepresentative A) :
    let d := Module.finrank ℂ (RightLeibnizDerivation ℂ A)
    let a := Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A)
    let b := Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ A)
    (3 ≤ d ∧ d ≤ 7) ∧ (3 ≤ a ∧ a ≤ 9) ∧ (3 ≤ b ∧ b ≤ 12) ∧ (a = 9 → d = 5 ∨ d = 7) := by
  rw [isIsoToListedRepresentative_iff] at h
  rcases h with h | h | h | ⟨α, hα, h⟩ | h | h | h | h | h | h | h | h | ⟨α, h⟩ | ⟨α, h⟩ | h | h |
    h | h | h | ⟨α, hα, h⟩ | h
  · exact finrank_summary_of_equiv h finrank_derivation_L1 finrank_antiDerivation_L1
      finrank_biderivation_L1 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L2 finrank_antiDerivation_L2
      finrank_biderivation_L2 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L3 finrank_antiDerivation_L3
      finrank_biderivation_L3 (by omega)
  · rcases hα with rfl | rfl
    · exact finrank_summary_of_equiv h (finrank_derivation_L4_ne_one 0 zero_ne_one)
        (finrank_antiDerivation_L4 0) (finrank_biderivation_L4 0) (by omega)
    · exact finrank_summary_of_equiv h finrank_derivation_L4_one
        (finrank_antiDerivation_L4 1) (finrank_biderivation_L4 1) (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L5 finrank_antiDerivation_L5
      finrank_biderivation_L5 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L6 finrank_antiDerivation_L6
      finrank_biderivation_L6 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L7 finrank_antiDerivation_L7
      finrank_biderivation_L7 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L8 finrank_antiDerivation_L8
      finrank_biderivation_L8 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L9 finrank_antiDerivation_L9
      finrank_biderivation_L9 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L10 finrank_antiDerivation_L10
      finrank_biderivation_L10 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L11 finrank_antiDerivation_L11
      finrank_biderivation_L11 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L12 finrank_antiDerivation_L12
      finrank_biderivation_L12 (by omega)
  · by_cases hα : α = 1
    · subst hα
      exact finrank_summary_of_equiv h finrank_derivation_L13_one (finrank_antiDerivation_L13 1)
        finrank_biderivation_L13_one (by omega)
    · exact finrank_summary_of_equiv h (finrank_derivation_L13_ne_one α hα)
        (finrank_antiDerivation_L13 α) (finrank_biderivation_L13_ne_one α hα) (by omega)
  · by_cases hα0 : α = 0 <;> by_cases hsq : α ^ 2 + 1 = 0
    · exact finrank_summary_of_equiv h (hα0 ▸ finrank_derivation_L14_zero)
        (finrank_antiDerivation_L14 α) (finrank_biderivation_L14_sq_neg_one α hsq) (by omega)
    · exact finrank_summary_of_equiv h (hα0 ▸ finrank_derivation_L14_zero)
        (finrank_antiDerivation_L14 α) (finrank_biderivation_L14_ne_sq_neg_one α hsq) (by omega)
    · exact finrank_summary_of_equiv h (finrank_derivation_L14_ne_zero α hα0)
        (finrank_antiDerivation_L14 α) (finrank_biderivation_L14_sq_neg_one α hsq) (by omega)
    · exact finrank_summary_of_equiv h (finrank_derivation_L14_ne_zero α hα0)
        (finrank_antiDerivation_L14 α) (finrank_biderivation_L14_ne_sq_neg_one α hsq) (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L15 finrank_antiDerivation_L15
      finrank_biderivation_L15 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L16 finrank_antiDerivation_L16
      finrank_biderivation_L16 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L17 finrank_antiDerivation_L17
      finrank_biderivation_L17 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L18 finrank_antiDerivation_L18
      finrank_biderivation_L18 (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L19 finrank_antiDerivation_L19
      finrank_biderivation_L19 (by omega)
  · by_cases hαm1 : α = -1
    · subst hαm1
      exact finrank_summary_of_equiv h (finrank_derivation_L20 (-1) hα)
        (finrank_antiDerivation_L20 (-1) hα) finrank_biderivation_L20_neg_one (by omega)
    · exact finrank_summary_of_equiv h (finrank_derivation_L20 α hα)
        (finrank_antiDerivation_L20 α hα) (finrank_biderivation_L20_ne_neg_one α hα hαm1)
        (by omega)
  · exact finrank_summary_of_equiv h finrank_derivation_L21 finrank_antiDerivation_L21
      finrank_biderivation_L21 (by omega)

/-- Every algebra in the listed classification has derivation dimension between `3` and `7`. -/
theorem finrank_derivation_mem_Icc_of_isIsoToListedRepresentative :
    ∀ {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A],
      IsIsoToListedRepresentative A →
        3 ≤ Module.finrank ℂ (RightLeibnizDerivation ℂ A) ∧
          Module.finrank ℂ (RightLeibnizDerivation ℂ A) ≤ 7 := fun h ↦
  (finrank_cases_of_isIsoToListedRepresentative h).1

/-- Every algebra in the listed classification has antiderivation dimension between `3` and
`9`. -/
theorem finrank_antiDerivation_mem_Icc_of_isIsoToListedRepresentative :
    ∀ {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A],
      IsIsoToListedRepresentative A →
        3 ≤ Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A) ∧
          Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A) ≤ 9 := fun h ↦
  (finrank_cases_of_isIsoToListedRepresentative h).2.1

/-- No algebra in the listed classification has 10-dimensional antiderivation space. -/
theorem finrank_antiDerivation_ne_ten_of_isIsoToListedRepresentative :
    ∀ {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A],
      IsIsoToListedRepresentative A →
        Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A) ≠ 10 := fun h heq ↦ by
  have hle := (finrank_antiDerivation_mem_Icc_of_isIsoToListedRepresentative h).2
  omega

/-- Every algebra in the listed classification has biderivation dimension between `3` and `12`. -/
theorem finrank_biderivation_mem_Icc_of_isIsoToListedRepresentative :
    ∀ {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A],
      IsIsoToListedRepresentative A →
        3 ≤ Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ A) ∧
          Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ A) ≤ 12 := fun h ↦
  (finrank_cases_of_isIsoToListedRepresentative h).2.2.1

/-- Every listed representative with 9-dimensional antiderivation space has derivation dimension
`5` or `7`. -/
theorem finrank_derivation_of_finrank_antiDerivation_eq_nine :
    ∀ {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra ℂ A],
      IsIsoToListedRepresentative A →
        Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ A) = 9 →
          Module.finrank ℂ (RightLeibnizDerivation ℂ A) = 5 ∨
            Module.finrank ℂ (RightLeibnizDerivation ℂ A) = 7 := fun h hanti ↦
  (finrank_cases_of_isIsoToListedRepresentative h).2.2.2 hanti

/-- The dimension bounds `[3, 7]` for `Der`, `[3, 9]` for `AntiDer`, and `[3, 12]` for `BiDer`
are all attained among the 21 listed representatives (`L₄(0)`, `L₁₈`, `L₁`, `L₂₁`, `L₁₉`). -/
theorem listedRepresentative_dimension_extrema :
    (IsIsoToListedRepresentative (L4 0) ∧
        Module.finrank ℂ (RightLeibnizDerivation ℂ (L4 0)) = 3) ∧
      (IsIsoToListedRepresentative L18 ∧
        Module.finrank ℂ (RightLeibnizDerivation ℂ L18) = 7) ∧
      (IsIsoToListedRepresentative L1 ∧
        Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L1) = 3 ∧
        Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L1) = 3) ∧
      (IsIsoToListedRepresentative L21 ∧
        Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ L21) = 9) ∧
      (IsIsoToListedRepresentative L19 ∧
        Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ L19) = 12) := by
  refine ⟨⟨?_, finrank_derivation_L4_ne_one 0 zero_ne_one⟩,
    ⟨?_, finrank_derivation_L18⟩,
    ⟨?_, finrank_antiDerivation_L1, finrank_biderivation_L1⟩,
    ⟨?_, finrank_antiDerivation_L21⟩,
    ⟨?_, finrank_biderivation_L19⟩⟩
  · rw [isIsoToListedRepresentative_iff]
    exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨0, Or.inl rfl, ⟨RightLeibnizEquiv.refl⟩⟩
  · rw [isIsoToListedRepresentative_iff]
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨RightLeibnizEquiv.refl⟩
  · rw [isIsoToListedRepresentative_iff]
    exact Or.inl ⟨RightLeibnizEquiv.refl⟩
  · rw [isIsoToListedRepresentative_iff]
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr ⟨RightLeibnizEquiv.refl⟩
  · rw [isIsoToListedRepresentative_iff]
    exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨RightLeibnizEquiv.refl⟩

/-- `AbelianFour` is not isomorphic to any of the 21 listed representatives `L₁`–`L₂₁`. -/
theorem not_isIsoToListedRepresentative_abelianFour :
    ¬ IsIsoToListedRepresentative AbelianFour := by
  intro h
  have hle := (finrank_derivation_mem_Icc_of_isIsoToListedRepresentative h).2
  rw [finrank_derivation_abelianFour] at hle
  omega

/-- `SplitFour` is not isomorphic to any of the 21 listed representatives `L₁`–`L₂₁`. -/
theorem not_isIsoToListedRepresentative_splitFour :
    ¬ IsIsoToListedRepresentative SplitFour := by
  intro h
  have hle := (finrank_derivation_mem_Icc_of_isIsoToListedRepresentative h).2
  rw [finrank_derivation_splitFour] at hle
  omega

/-- `IndecompOmittedFour` is not isomorphic to any of the 21 listed representatives `L₁`–`L₂₁`. -/
theorem not_isIsoToListedRepresentative_indecompOmittedFour :
    ¬ IsIsoToListedRepresentative IndecompOmittedFour := by
  intro h
  have hder := finrank_derivation_of_finrank_antiDerivation_eq_nine h
    finrank_antiDerivation_indecompOmittedFour
  rw [finrank_derivation_indecompOmittedFour] at hder
  omega

/-- `AbelianFour` is a 4-dimensional nilpotent complex right Leibniz algebra whose `Der`,
`AntiDer`, and `BiDer` dimensions (`16`, `16`, `32`) exceed the Corollary 5.1 upper bounds
`(7, 10, 12)`. -/
theorem corollary_unrestricted_counterexample_abelianFour :
    Module.finrank ℂ AbelianFour = 4 ∧
      RightLeibnizAlgebra.IsNilpotent ℂ AbelianFour ∧
      7 < Module.finrank ℂ (RightLeibnizDerivation ℂ AbelianFour) ∧
      10 < Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ AbelianFour) ∧
      12 < Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ AbelianFour) := by
  rw [finrank_alg4 gammaAbelian, finrank_derivation_abelianFour,
    finrank_antiDerivation_abelianFour, finrank_biderivation_abelianFour]
  exact ⟨rfl, isNilpotent_abelianFour, by omega, by omega, by omega⟩

/-- `SplitFour` is a 4-dimensional nilpotent non-Lie complex right Leibniz algebra whose `Der`,
`AntiDer`, and `BiDer` dimensions (`10`, `10`, `19`) exceed the sharp bounds `(7, 9, 12)` (and
Corollary 5.1 upper bounds `7` and `12`). -/
theorem corollary_nonLie_counterexample_splitFour :
    Module.finrank ℂ SplitFour = 4 ∧
      RightLeibnizAlgebra.IsNilpotent ℂ SplitFour ∧
      (∃ x : SplitFour, ⁅x, x⁆ ≠ 0) ∧
      7 < Module.finrank ℂ (RightLeibnizDerivation ℂ SplitFour) ∧
      9 < Module.finrank ℂ (RightLeibnizRightSlotAntiDerivation ℂ SplitFour) ∧
      12 < Module.finrank ℂ (RightLeibnizLeftCompatBiderivation ℂ SplitFour) := by
  rw [finrank_alg4 gammaSplit, finrank_derivation_splitFour, finrank_antiDerivation_splitFour,
    finrank_biderivation_splitFour]
  exact ⟨rfl, isNilpotent_splitFour, exists_lie_self_ne_zero_splitFour, by omega, by omega,
    by omega⟩

end Papers.arxiv_2501_10887
