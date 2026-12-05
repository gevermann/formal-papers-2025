module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernández Rúa, Elías
   Fernández-Combarro Álvarez, "A semifield of order 128 and fractional dimension $\frac{7}{3}$
   relative to one of its subsemifields", arXiv:2504.03033 (v1),
   https://arxiv.org/abs/2504.03033v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2504_03033.ExampleMatrices
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Opposite

/-!
# A Semifield of Order 128 and Fractional Dimension `7/3` over `𝔽₈`

This module constructs the explicit semifield `Semifield128` of order `2 ^ 7 = 128` defined by the
standard basis `matA` of Rúa and Combarro (`arXiv:2504.03033v1`, Section 2), proves that it is a
proper (non-associative), non-commutative semifield containing a subsemifield `subsemifield8` of
order `2 ^ 3 = 8` isomorphic to `GaloisField 2 3` (`𝔽₈`), deduces that its relative dimension is
`7 / 3` (hence fractional), analyzes its opposite semifield `Semifield128ᵐᵒᵖ` and transposed 3-cube
in the Knuth orbit, and establishes the existence witness at `t = 7` for Cordero and Chen's 2013
problem.

## Main declarations

- `Papers.arxiv_2504_03033.Semifield128`: the finite unital semifield of order `128` associated
  with `matA`.
- `Papers.arxiv_2504_03033.isProperSemifield_semifield128`: proof that `Semifield128` is
  non-associative (a proper semifield).
- `Papers.arxiv_2504_03033.subsemifield8`: the subsemifield of order `8` spanned by
  `{a_1 = 1, a_2, a_3 = a_2^2}` with `a_2^3 = a_2 + 1`.
- `Papers.arxiv_2504_03033.subsemifield8RingEquivGaloisField`: ring isomorphism
  `subsemifield8 ≃+* GaloisField 2 3`.
- `Papers.arxiv_2504_03033.isFractionalDim_semifield128`: fractional dimension
  `relativeDim 7 3 = 7 / 3`.
- `Papers.arxiv_2504_03033.cubicalArray_basis128Op`: transposed 3-cube `A_{i₂ i₁ i₃}` of the
  opposite semifield `Semifield128ᵐᵒᵖ` in its Knuth orbit.
- `Papers.arxiv_2504_03033.exists_fractional_semifield_128_over_F8` and
  `Papers.arxiv_2504_03033.cordero_chen_2013_problem_t_eq_7`: main existence theorems.

## Source correspondence

- Abstract & Section 1 (`main.tex`, lines 23–33): fractional semifield of order `128` over `𝔽₈` of
  dimension `7/3`, supporting Cordero and Chen (2013) at `t = 7`.
- Section 2 (`main.tex`, lines 58–69): semifield `S` defined by `A_1, ..., A_7`, subsemifield
  `{a_1 = 1, a_2, a_3 = a_2^2}` (`a_2^3 = a_2 + 1`) isomorphic to `𝔽₈`, and opposite semifield
  `S^{opp}` with transposed 3-cube `{A_{i₂ i₁ i₃}}`.
- Section 3 (`main.tex`, lines 74–76): example of a fractional semifield of dimension `n / m` with
  `m ≠ 2`.

## Formalization Notes

- `main.tex`, line 66 states `"Hence, the fractional dimension \frac{3}{7}."` at the end of Section
  2, inverting the ratio `n / m = 7 / 3` defined in Section 1 (`main.tex` line 28) and stated in
  the title (`line 15`) and Section 1 (`line 32`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2504_03033

open scoped BigOperators

public section

section Semifield128Structure

/-- The semifield `S` of order `128` constructed from the seven standard-basis matrices `matA`
(Section 2, `main.tex` lines 58–66). -/
abbrev Semifield128 : Type :=
  SemifieldOfMatrices matA

@[instance_reducible]
instance instNonAssocRingSemifield128 : NonAssocRing Semifield128 :=
  SemifieldOfMatrices.nonAssocRingOfStandardBasis isStandardBasis_matA

instance instIsDivisionRingSemifield128 : NonAssocRing.IsDivisionRing Semifield128 :=
  SemifieldOfMatrices.isDivisionRing_of_standardBasis isStandardBasis_matA

@[simp]
theorem semifield128_mul_toFun (x y : Semifield128) (k : Fin 7) :
    (x * y).toFun k = ∑ i : Fin 7, ∑ j : Fin 7, x.toFun i * y.toFun j * matA i k j :=
  SemifieldOfMatrices.mul_toFun x y k

@[simp]
theorem semifield128_one_toFun (k : Fin 7) :
    (1 : Semifield128).toFun k = if k = 0 then 1 else 0 :=
  SemifieldOfMatrices.one_toFun k

theorem card_semifield128 : Nat.card Semifield128 = 2 ^ 7 :=
  SemifieldOfMatrices.card_eq

theorem fintype_card_semifield128 : Fintype.card Semifield128 = 128 :=
  SemifieldOfMatrices.fintype_card_eq

/-- The standard `𝔽₂`-basis vectors `a_1, ..., a_7` (0-indexed as `0, ..., 6`) of `Semifield128`. -/
def stdBasis128 (i : Fin 7) : Semifield128 :=
  SemifieldOfMatrices.ofFun (Pi.single i 1)

@[simp]
theorem stdBasis128_toFun (i k : Fin 7) :
    (stdBasis128 i).toFun k = if k = i then 1 else 0 := by
  rw [stdBasis128, SemifieldOfMatrices.ofFun_toFun, Pi.single_apply]

theorem stdBasis128_zero : stdBasis128 0 = 1 := by
  ext k
  simp

theorem stdBasis128_mul_stdBasis128 (i j k : Fin 7) :
    (stdBasis128 i * stdBasis128 j).toFun k = matA i k j := by
  simp only [semifield128_mul_toFun, stdBasis128_toFun]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest_i : ∑ i' ∈ Finset.univ.erase i,
      ∑ j' : Fin 7, (if i' = i then (1 : ZMod 2) else 0) *
        (if j' = j then (1 : ZMod 2) else 0) * matA i' k j' = 0 := by
    refine Finset.sum_eq_zero fun i' hi' ↦ ?_
    have hi : i' ≠ i := (Finset.mem_erase.mp hi').1
    simp [hi]
  rw [hrest_i, add_zero]
  simp only [↓reduceIte, one_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest_j : ∑ j' ∈ Finset.univ.erase j,
      (if j' = j then (1 : ZMod 2) else 0) * matA i k j' = 0 := by
    refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    have hj : j' ≠ j := (Finset.mem_erase.mp hj').1
    simp [hj]
  rw [hrest_j, add_zero]
  simp

theorem stdBasis128_linearIndependent : LinearIndependent (ZMod 2) stdBasis128 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrArg (fun x : Semifield128 ↦ x.toFun i) hc
  simp only [SemifieldOfMatrices.toFun_zero, Pi.zero_apply] at hi
  have hsum : (∑ j : Fin 7, c j • stdBasis128 j).toFun i = c i := by
    have happ : ∀ (s : Finset (Fin 7)),
        (∑ j ∈ s, c j • stdBasis128 j).toFun i = ∑ j ∈ s, c j * (stdBasis128 j).toFun i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SemifieldOfMatrices.toFun_add,
          Pi.add_apply, ih, SemifieldOfMatrices.toFun_smul, Pi.smul_apply, smul_eq_mul]
    rw [happ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, c j * (stdBasis128 j).toFun i = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      simp [stdBasis128_toFun, hij]
    rw [hrest, add_zero]
    simp
  rw [hsum] at hi
  exact hi

theorem stdBasis128_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range stdBasis128) := by
  intro x _
  have hx : x = ∑ i : Fin 7, x.toFun i • stdBasis128 i := by
    ext k
    have happ : ∀ (s : Finset (Fin 7)),
        (∑ i ∈ s, x.toFun i • stdBasis128 i).toFun k =
          ∑ i ∈ s, x.toFun i * (stdBasis128 i).toFun k := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SemifieldOfMatrices.toFun_add,
          Pi.add_apply, ih, SemifieldOfMatrices.toFun_smul, Pi.smul_apply, smul_eq_mul]
    rw [happ, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, x.toFun i * (stdBasis128 i).toFun k = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : k ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
      simp [stdBasis128_toFun, hik]
    rw [hrest, add_zero]
    simp
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The `𝔽₂`-basis `(a_1, ..., a_7)` of `Semifield128`. -/
noncomputable def basis128 : Module.Basis (Fin 7) (ZMod 2) Semifield128 :=
  Module.Basis.mk stdBasis128_linearIndependent stdBasis128_span

@[simp]
theorem basis128_apply (i : Fin 7) : basis128 i = stdBasis128 i := by
  simp [basis128]

theorem cubicalArray_basis128 (i j k : Fin 7) :
    cubicalArray basis128 i j k = matA i k j := by
  symm
  have h := congrArg (fun C ↦ C i j k)
    (cubicalArray_unique basis128 (fun i₁ i₂ i₃ ↦ matA i₁ i₃ i₂) fun i₁ i₂ ↦ by
      ext m
      rw [basis128_apply, basis128_apply, stdBasis128_mul_stdBasis128]
      have happ : ∀ (s : Finset (Fin 7)),
          (∑ i₃ ∈ s, matA i₁ i₃ i₂ • basis128 i₃).toFun m =
            ∑ i₃ ∈ s, matA i₁ i₃ i₂ * (stdBasis128 i₃).toFun m := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, SemifieldOfMatrices.toFun_add,
            Pi.add_apply, ih, SemifieldOfMatrices.toFun_smul, Pi.smul_apply, smul_eq_mul,
            basis128_apply]
      rw [happ, ← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      have hrest : ∑ i₃ ∈ Finset.univ.erase m, matA i₁ i₃ i₂ * (stdBasis128 i₃).toFun m = 0 := by
        refine Finset.sum_eq_zero fun i₃ hi₃ ↦ ?_
        have hm : m ≠ i₃ := Ne.symm (Finset.mem_erase.mp hi₃).1
        simp [stdBasis128_toFun, hm]
      rw [hrest, add_zero]
      simp)
  exact h

end Semifield128Structure

section ProperAndNonCommutative

/-- Explicit non-associative triple `(a_2 * a_3) * a_4 ≠ a_2 * (a_3 * a_4)` in `Semifield128`. -/
theorem semifield128_not_assoc :
    (stdBasis128 1 * stdBasis128 2) * stdBasis128 3 ≠
      stdBasis128 1 * (stdBasis128 2 * stdBasis128 3) := by
  intro h
  have h3 := congrArg (fun x : Semifield128 ↦ x.toFun 3) h
  have hL : ((stdBasis128 1 * stdBasis128 2) * stdBasis128 3).toFun 3 =
      ∑ m : Fin 7, matA 1 m 2 * matA m 3 3 := by
    rw [semifield128_mul_toFun]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [stdBasis128_mul_stdBasis128]
    simp only [stdBasis128_toFun]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (3 : Fin 7))]
    have hrest : ∑ j ∈ Finset.univ.erase 3,
        matA 1 m 2 * (if j = 3 then (1 : ZMod 2) else 0) * matA m 3 j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj3 : j ≠ 3 := (Finset.mem_erase.mp hj).1
      simp [hj3]
    rw [hrest, add_zero]
    simp
  have hR : (stdBasis128 1 * (stdBasis128 2 * stdBasis128 3)).toFun 3 =
      ∑ m : Fin 7, matA 1 3 m * matA 2 m 3 := by
    rw [semifield128_mul_toFun]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin 7))]
    have hrest : ∑ i ∈ Finset.univ.erase 1,
        ∑ m : Fin 7,
          (stdBasis128 1).toFun i * (stdBasis128 2 * stdBasis128 3).toFun m * matA i 3 m = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
      simp [stdBasis128_toFun, hi1]
    rw [hrest, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [stdBasis128_mul_stdBasis128]
    simp [stdBasis128_toFun, mul_comm]
  rw [hL, hR] at h3
  exact matA_not_assoc_entry3 h3

/-- **`Semifield128` is a proper semifield (`main.tex` lines 28, 32)**: its multiplication is not
associative. -/
theorem isProperSemifield_semifield128 : IsProperSemifield Semifield128 :=
  ⟨inferInstance, fun hassoc ↦ semifield128_not_assoc (hassoc _ _ _)⟩

/-- Explicit non-commuting pair `a_2 * a_4 ≠ a_4 * a_2` in `Semifield128` (`main.tex` line 68). -/
theorem semifield128_not_comm_witness :
    stdBasis128 1 * stdBasis128 3 ≠ stdBasis128 3 * stdBasis128 1 := by
  intro h
  have h3 := congrArg (fun x : Semifield128 ↦ x.toFun 3) h
  rw [stdBasis128_mul_stdBasis128, stdBasis128_mul_stdBasis128] at h3
  exact matA_not_comm_entry3 h3

/-- **`Semifield128` is not commutative (`main.tex` line 68)**. -/
theorem not_comm_semifield128 : ¬ ∀ x y : Semifield128, x * y = y * x :=
  fun hcomm ↦ semifield128_not_comm_witness (hcomm _ _)

end ProperAndNonCommutative

section SubsemifieldOrder8

/-- Multiplicative relations `a_2^2 = a_3`, `a_2 a_3 = a_2 + 1`, `a_3 a_2 = a_2 + 1`,
`a_3^2 = a_2 + a_3` (`main.tex` line 66). -/
theorem stdBasis128_one_sq : stdBasis128 1 * stdBasis128 1 = stdBasis128 2 := by
  obtain ⟨_, _, _, _, h101, _, _, _, _,
    _, _, _, _, h111, _, _, _, _,
    _, _, _, _, h121, _, _, _, _⟩ := matA_upperLeft_table
  ext k
  rw [stdBasis128_mul_stdBasis128]
  fin_cases k
  · simp [h101]
  · simp [h111]
  · simp [h121]
  · simp [matA_block_lowerLeft 1 3 1 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 1 4 1 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 1 5 1 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 1 6 1 (by decide) (by decide) (by decide)]

theorem stdBasis128_one_mul_two : stdBasis128 1 * stdBasis128 2 = stdBasis128 1 + 1 := by
  obtain ⟨_, _, _, _, _, h102, _, _, _,
    _, _, _, _, _, h112, _, _, _,
    _, _, _, _, _, h122, _, _, _⟩ := matA_upperLeft_table
  ext k
  rw [stdBasis128_mul_stdBasis128, SemifieldOfMatrices.toFun_add, Pi.add_apply,
    semifield128_one_toFun]
  fin_cases k
  · simp [h102]
  · simp [h112]
  · simp [h122]
  · simp [matA_block_lowerLeft 1 3 2 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 1 4 2 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 1 5 2 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 1 6 2 (by decide) (by decide) (by decide)]

theorem stdBasis128_two_mul_one : stdBasis128 2 * stdBasis128 1 = stdBasis128 1 + 1 := by
  obtain ⟨_, _, _, _, _, _, _, h201, _,
    _, _, _, _, _, _, _, h211, _,
    _, _, _, _, _, _, _, h221, _⟩ := matA_upperLeft_table
  ext k
  rw [stdBasis128_mul_stdBasis128, SemifieldOfMatrices.toFun_add, Pi.add_apply,
    semifield128_one_toFun]
  fin_cases k
  · simp [h201]
  · simp [h211]
  · simp [h221]
  · simp [matA_block_lowerLeft 2 3 1 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 2 4 1 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 2 5 1 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 2 6 1 (by decide) (by decide) (by decide)]

theorem stdBasis128_two_sq : stdBasis128 2 * stdBasis128 2 = stdBasis128 1 + stdBasis128 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, h202,
    _, _, _, _, _, _, _, _, h212,
    _, _, _, _, _, _, _, _, h222⟩ := matA_upperLeft_table
  ext k
  rw [stdBasis128_mul_stdBasis128, SemifieldOfMatrices.toFun_add, Pi.add_apply]
  fin_cases k
  · simp [h202]
  · simp [h212]
  · simp [h222]
  · simp [matA_block_lowerLeft 2 3 2 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 2 4 2 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 2 5 2 (by decide) (by decide) (by decide)]
  · simp [matA_block_lowerLeft 2 6 2 (by decide) (by decide) (by decide)]

private def subsemifield8Carrier : Set Semifield128 :=
  {x : Semifield128 | ∀ k : Fin 7, 3 ≤ k.1 → x.toFun k = 0}

private lemma subsemifield8Carrier_mul_closed {a b : Semifield128}
    (ha : a ∈ subsemifield8Carrier) (hb : b ∈ subsemifield8Carrier) :
    a * b ∈ subsemifield8Carrier := by
  intro k hk
  rw [semifield128_mul_toFun]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hi : 3 ≤ i.1
  · simp [ha i hi]
  · by_cases hj : 3 ≤ j.1
    · simp [hb j hj]
    · simp [matA_block_lowerLeft i k j (by omega) (by omega) hk]

/-- **The subsemifield `T ≅ 𝔽₈` of order `8` (`main.tex` lines 24, 32, 66)**: the `𝔽₂`-linear
span of `{a_1 = 1, a_2, a_3 = a_2^2}` inside `Semifield128`. -/
def subsemifield8 : Subsemifield Semifield128 :=
  Subsemifield.ofFinite
    subsemifield8Carrier
    (Set.toFinite _)
    (fun k _ ↦ rfl)
    (fun k hk ↦ by
      have hk0 : k ≠ 0 := by intro h; subst h; simp at hk
      change (SemifieldOfMatrices.one matA).toFun k = 0
      simp [SemifieldOfMatrices.one_toFun, hk0])
    (fun ha hb k hk ↦ by
      simp [ha k hk, hb k hk])
    (fun ha k hk ↦ by
      simp [ha k hk])
    subsemifield8Carrier_mul_closed

theorem mem_subsemifield8_iff {x : Semifield128} :
    x ∈ subsemifield8 ↔ ∀ k : Fin 7, 3 ≤ k.1 → x.toFun k = 0 :=
  Iff.rfl

/-- Characterization of `subsemifield8` as the `𝔽₂`-linear span of `{a_1, a_2, a_3}`
(`main.tex` line 66). -/
theorem mem_subsemifield8_iff_mem_span {x : Semifield128} :
    x ∈ subsemifield8 ↔
      x ∈ Submodule.span (ZMod 2)
        ({stdBasis128 0, stdBasis128 1, stdBasis128 2} : Set Semifield128) := by
  constructor
  · intro hx
    have hx' := mem_subsemifield8_iff.mp hx
    have hdecomp : x =
        x.toFun 0 • stdBasis128 0 + x.toFun 1 • stdBasis128 1 + x.toFun 2 • stdBasis128 2 := by
      ext k
      fin_cases k
      · simp
      · simp
      · simp
      · have h3 := hx' 3 (by decide); simp [h3]
      · have h4 := hx' 4 (by decide); simp [h4]
      · have h5 := hx' 5 (by decide); simp [h5]
      · have h6 := hx' 6 (by decide); simp [h6]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      refine mem_subsemifield8_iff.mpr fun k hk ↦ ?_
      rcases hy with rfl | rfl | rfl <;> fin_cases k <;> simp_all
    | zero => exact subsemifield8.zero_mem
    | add u v _ _ hu hv => exact subsemifield8.add_mem hu hv
    | smul c u _ hu =>
      refine mem_subsemifield8_iff.mpr fun k hk ↦ ?_
      simp [mem_subsemifield8_iff.mp hu k hk]

/-- Coordinate equivalence between `subsemifield8` and `Fin 3 → ZMod 2`. -/
def subsemifield8EquivFin3 : subsemifield8 ≃ (Fin 3 → ZMod 2) where
  toFun x i := x.1.toFun ⟨i.1, by omega⟩
  invFun v :=
    ⟨SemifieldOfMatrices.ofFun fun k : Fin 7 ↦
        if hk : k.1 < 3 then v ⟨k.1, hk⟩ else 0,
      mem_subsemifield8_iff.mpr fun k hk ↦ by
        have hlt : ¬ k.1 < 3 := by omega
        simp [SemifieldOfMatrices.ofFun_toFun, hlt]⟩
  left_inv x := by
    apply Subtype.ext
    ext k
    by_cases hk : k.1 < 3
    · simp [SemifieldOfMatrices.ofFun_toFun, hk]
    · have hk3 : 3 ≤ k.1 := by omega
      have hx3 := mem_subsemifield8_iff.mp x.2 k hk3
      simp [SemifieldOfMatrices.ofFun_toFun, hk, hx3]
  right_inv v := by
    ext i
    simp [SemifieldOfMatrices.ofFun_toFun, i.2]

instance instFintypeSubsemifield8 : Fintype subsemifield8 :=
  Fintype.ofEquiv (Fin 3 → ZMod 2) subsemifield8EquivFin3.symm

instance instDecidableEqSubsemifield8 : DecidableEq subsemifield8 :=
  Subtype.instDecidableEq

theorem fintype_card_subsemifield8 : Fintype.card subsemifield8 = 8 := by
  rw [Fintype.card_congr subsemifield8EquivFin3]
  simp

theorem card_subsemifield8 : Nat.card subsemifield8 = 2 ^ 3 := by
  rw [Nat.card_eq_fintype_card, fintype_card_subsemifield8]
  decide

private lemma subsemifield8_mul_coords (x y : Semifield128)
    (hx : ∀ k : Fin 7, 3 ≤ k.1 → x.toFun k = 0)
    (hy : ∀ k : Fin 7, 3 ≤ k.1 → y.toFun k = 0) :
    (x * y).toFun 0 =
      x.toFun 0 * y.toFun 0 + x.toFun 1 * y.toFun 2 + x.toFun 2 * y.toFun 1 ∧
    (x * y).toFun 1 =
      x.toFun 0 * y.toFun 1 + x.toFun 1 * y.toFun 0 +
      x.toFun 1 * y.toFun 2 + x.toFun 2 * y.toFun 1 + x.toFun 2 * y.toFun 2 ∧
    (x * y).toFun 2 =
      x.toFun 0 * y.toFun 2 + x.toFun 1 * y.toFun 1 +
      x.toFun 2 * y.toFun 0 + x.toFun 2 * y.toFun 2 := by
  obtain ⟨h000, h001, h002, h100, h101, h102, h200, h201, h202,
    h010, h011, h012, h110, h111, h112, h210, h211, h212,
    h020, h021, h022, h120, h121, h122, h220, h221, h222⟩ := matA_upperLeft_table
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [semifield128_mul_toFun, Fin.sum_univ_seven,
      hx 3 (by decide), hx 4 (by decide), hx 5 (by decide), hx 6 (by decide),
      hy 3 (by decide), hy 4 (by decide), hy 5 (by decide), hy 6 (by decide),
      zero_mul, mul_zero, add_zero,
      h000, h001, h002, h100, h101, h102, h200, h201, h202,
      h010, h011, h012, h110, h111, h112, h210, h211, h212,
      h020, h021, h022, h120, h121, h122, h220, h221, h222,
      mul_one, zero_add, add_assoc]

/-- Multiplication in `subsemifield8` is associative. -/
theorem subsemifield8_mul_assoc (a b c : subsemifield8) : (a * b) * c = a * (b * c) := by
  apply Subtype.ext
  have ha := mem_subsemifield8_iff.mp a.2
  have hb := mem_subsemifield8_iff.mp b.2
  have hc := mem_subsemifield8_iff.mp c.2
  have hab : ∀ k : Fin 7, 3 ≤ k.1 → (a.1 * b.1).toFun k = 0 :=
    mem_subsemifield8_iff.mp (a * b).2
  have hbc : ∀ k : Fin 7, 3 ≤ k.1 → (b.1 * c.1).toFun k = 0 :=
    mem_subsemifield8_iff.mp (b * c).2
  obtain ⟨hab0, hab1, hab2⟩ := subsemifield8_mul_coords a.1 b.1 ha hb
  obtain ⟨hbc0, hbc1, hbc2⟩ := subsemifield8_mul_coords b.1 c.1 hb hc
  obtain ⟨hl0, hl1, hl2⟩ := subsemifield8_mul_coords (a.1 * b.1) c.1 hab hc
  obtain ⟨hr0, hr1, hr2⟩ := subsemifield8_mul_coords a.1 (b.1 * c.1) ha hbc
  ext k
  fin_cases k
  · change ((a.1 * b.1) * c.1).toFun 0 = (a.1 * (b.1 * c.1)).toFun 0
    rw [hl0, hr0, hab0, hab1, hab2, hbc0, hbc1, hbc2]
    ring
  · change ((a.1 * b.1) * c.1).toFun 1 = (a.1 * (b.1 * c.1)).toFun 1
    rw [hl1, hr1, hab0, hab1, hab2, hbc0, hbc1, hbc2]
    ring
  · change ((a.1 * b.1) * c.1).toFun 2 = (a.1 * (b.1 * c.1)).toFun 2
    rw [hl2, hr2, hab0, hab1, hab2, hbc0, hbc1, hbc2]
    ring
  · exact (mem_subsemifield8_iff.mp ((a * b) * c).2 3 (by decide)).trans
      (mem_subsemifield8_iff.mp (a * (b * c)).2 3 (by decide)).symm
  · exact (mem_subsemifield8_iff.mp ((a * b) * c).2 4 (by decide)).trans
      (mem_subsemifield8_iff.mp (a * (b * c)).2 4 (by decide)).symm
  · exact (mem_subsemifield8_iff.mp ((a * b) * c).2 5 (by decide)).trans
      (mem_subsemifield8_iff.mp (a * (b * c)).2 5 (by decide)).symm
  · exact (mem_subsemifield8_iff.mp ((a * b) * c).2 6 (by decide)).trans
      (mem_subsemifield8_iff.mp (a * (b * c)).2 6 (by decide)).symm

/-- Multiplication in `subsemifield8` is commutative. -/
theorem subsemifield8_mul_comm (a b : subsemifield8) : a * b = b * a := by
  apply Subtype.ext
  have ha := mem_subsemifield8_iff.mp a.2
  have hb := mem_subsemifield8_iff.mp b.2
  obtain ⟨hab0, hab1, hab2⟩ := subsemifield8_mul_coords a.1 b.1 ha hb
  obtain ⟨hba0, hba1, hba2⟩ := subsemifield8_mul_coords b.1 a.1 hb ha
  ext k
  fin_cases k
  · change (a.1 * b.1).toFun 0 = (b.1 * a.1).toFun 0
    rw [hab0, hba0]; ring
  · change (a.1 * b.1).toFun 1 = (b.1 * a.1).toFun 1
    rw [hab1, hba1]; ring
  · change (a.1 * b.1).toFun 2 = (b.1 * a.1).toFun 2
    rw [hab2, hba2]; ring
  · exact (mem_subsemifield8_iff.mp (a * b).2 3 (by decide)).trans
      (mem_subsemifield8_iff.mp (b * a).2 3 (by decide)).symm
  · exact (mem_subsemifield8_iff.mp (a * b).2 4 (by decide)).trans
      (mem_subsemifield8_iff.mp (b * a).2 4 (by decide)).symm
  · exact (mem_subsemifield8_iff.mp (a * b).2 5 (by decide)).trans
      (mem_subsemifield8_iff.mp (b * a).2 5 (by decide)).symm
  · exact (mem_subsemifield8_iff.mp (a * b).2 6 (by decide)).trans
      (mem_subsemifield8_iff.mp (b * a).2 6 (by decide)).symm

/-- Multiplicative inverse on `subsemifield8`. -/
noncomputable def subsemifield8Inv (a : subsemifield8) : subsemifield8 :=
  if ha : a = 0 then 0
  else Classical.choose ((NonAssocRing.IsLeftDivisionRing.bijective_mul_left a ha).2 1)

theorem subsemifield8_mul_inv_cancel {a : subsemifield8} (ha : a ≠ 0) :
    a * subsemifield8Inv a = 1 := by
  simp only [subsemifield8Inv, ha, ↓reduceDIte]
  exact Classical.choose_spec ((NonAssocRing.IsLeftDivisionRing.bijective_mul_left a ha).2 1)

/-- `subsemifield8` is a finite field of order `8`. -/
noncomputable instance instFieldSubsemifield8 : Field subsemifield8 where
  mul_assoc := subsemifield8_mul_assoc
  mul_comm := subsemifield8_mul_comm
  inv := subsemifield8Inv
  mul_inv_cancel _ ha := subsemifield8_mul_inv_cancel ha
  inv_zero := by simp [subsemifield8Inv]
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

noncomputable instance instAlgebraZModSubsemifield8 : Algebra (ZMod 2) subsemifield8 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP subsemifield8 2 :=
    charP_of_card_eq_pow Nat.prime_two (by decide) card_subsemifield8
  ZMod.algebra subsemifield8 2

/-- **`subsemifield8` is isomorphic to the Galois field `𝔽₈` (`GaloisField 2 3`, `main.tex`
lines 24, 32, 66)** as a `ZMod 2`-algebra. -/
noncomputable def subsemifield8AlgEquivGaloisField :
    subsemifield8 ≃ₐ[ZMod 2] GaloisField 2 3 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  GaloisField.algEquivGaloisField 2 3 card_subsemifield8

/-- Ring isomorphism `subsemifield8 ≃+* GaloisField 2 3` (`main.tex` lines 24, 32, 66). -/
noncomputable def subsemifield8RingEquivGaloisField :
    subsemifield8 ≃+* GaloisField 2 3 :=
  subsemifield8AlgEquivGaloisField.toRingEquiv

/-- The relative dimension of `Semifield128` (order `2 ^ 7`) over `subsemifield8` (order `2 ^ 3`)
is `7 / 3`, which is fractional (`main.tex` lines 15, 24, 32). -/
theorem relativeDim_semifield128_subsemifield8 :
    relativeDim 7 3 = 7 / 3 :=
  rfl

theorem isFractionalDim_semifield128 : IsFractionalDim 7 3 :=
  (isFractionalDim_iff_not_dvd (by decide)).mpr (by decide)

end SubsemifieldOrder8

section OppositeAndKnuthOrbit

/-- The opposite ring `Semifield128ᵐᵒᵖ` (`S^{opp}`, `main.tex` lines 68–69) is also a finite unital
semifield of order `2 ^ 7 = 128`. -/
theorem card_semifield128_op : Nat.card Semifield128ᵐᵒᵖ = 2 ^ 7 := by
  rw [Nat.card_congr MulOpposite.opEquiv.symm, card_semifield128]

theorem isProperSemifield_semifield128_op : IsProperSemifield Semifield128ᵐᵒᵖ := by
  refine ⟨inferInstance, fun hassoc ↦ ?_⟩
  apply semifield128_not_assoc
  have h := congrArg MulOpposite.unop
    (hassoc (MulOpposite.op (stdBasis128 3)) (MulOpposite.op (stdBasis128 2))
      (MulOpposite.op (stdBasis128 1)))
  simpa using h.symm

theorem not_comm_semifield128_op : ¬ ∀ x y : Semifield128ᵐᵒᵖ, x * y = y * x := by
  intro hcomm
  apply semifield128_not_comm_witness
  have h := congrArg MulOpposite.unop
    (hcomm (MulOpposite.op (stdBasis128 3)) (MulOpposite.op (stdBasis128 1)))
  simpa using h

/-- The opposite subsemifield `subsemifield8Op` of order `8` inside `Semifield128ᵐᵒᵖ`. -/
def subsemifield8Op : Subsemifield Semifield128ᵐᵒᵖ :=
  Subsemifield.ofFinite
    (MulOpposite.op '' subsemifield8.carrier)
    (subsemifield8.carrier.toFinite.image MulOpposite.op)
    ⟨0, Subsemifield.mem_carrier.mpr subsemifield8.zero_mem, rfl⟩
    ⟨1, Subsemifield.mem_carrier.mpr subsemifield8.one_mem, rfl⟩
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a + b, Subsemifield.mem_carrier.mpr
        (subsemifield8.add_mem (Subsemifield.mem_carrier.mp ha)
          (Subsemifield.mem_carrier.mp hb)), rfl⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, Subsemifield.mem_carrier.mpr
        (subsemifield8.neg_mem (Subsemifield.mem_carrier.mp ha)), rfl⟩)
    (by
      rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨b * a, Subsemifield.mem_carrier.mpr
        (subsemifield8.mul_mem (Subsemifield.mem_carrier.mp hb)
          (Subsemifield.mem_carrier.mp ha)), rfl⟩)

theorem mem_subsemifield8Op_iff {x : Semifield128ᵐᵒᵖ} :
    x ∈ subsemifield8Op ↔ x.unop ∈ subsemifield8 := by
  simp only [← Subsemifield.mem_carrier, subsemifield8Op]
  constructor
  · rintro ⟨a, ha, h⟩
    have ha' : a ∈ subsemifield8 := Subsemifield.mem_carrier.mp ha
    simpa [← h] using ha'
  · intro hx
    exact ⟨x.unop, Subsemifield.mem_carrier.mpr hx, MulOpposite.op_unop x⟩

private def subsemifield8OpRingEquiv : subsemifield8Op ≃+* subsemifield8 where
  toFun x := ⟨x.1.unop, mem_subsemifield8Op_iff.mp x.2⟩
  invFun a := ⟨MulOpposite.op a.1, mem_subsemifield8Op_iff.mpr a.2⟩
  left_inv x := Subtype.ext (MulOpposite.op_unop x.1)
  right_inv _a := Subtype.ext rfl
  map_mul' x y := Subtype.ext <|
    (MulOpposite.unop_mul x.1 y.1).trans <|
      congrArg Subtype.val <|
        subsemifield8_mul_comm
          ⟨y.1.unop, mem_subsemifield8Op_iff.mp y.2⟩
          ⟨x.1.unop, mem_subsemifield8Op_iff.mp x.2⟩
  map_add' _x _y := Subtype.ext rfl

theorem card_subsemifield8Op : Nat.card subsemifield8Op = 2 ^ 3 := by
  rw [Nat.card_congr subsemifield8OpRingEquiv.toEquiv, card_subsemifield8]

/-- `subsemifield8Op` is isomorphic to `GaloisField 2 3` (`𝔽₈`), so `Semifield128ᵐᵒᵖ` is also a
fractional semifield of dimension `7 / 3` (`main.tex` line 68). -/
noncomputable def subsemifield8OpRingEquivGaloisField :
    subsemifield8Op ≃+* GaloisField 2 3 :=
  subsemifield8OpRingEquiv.trans subsemifield8RingEquivGaloisField

/-- The `𝔽₂`-basis `(op a_1, ..., op a_7)` of `Semifield128ᵐᵒᵖ` corresponding to
`(a_1, ..., a_7)`. -/
noncomputable def basis128Op : Module.Basis (Fin 7) (ZMod 2) Semifield128ᵐᵒᵖ :=
  basis128.map (MulOpposite.opLinearEquiv (ZMod 2))

@[simp]
theorem basis128Op_apply (i : Fin 7) : basis128Op i = MulOpposite.op (basis128 i) := by
  simp [basis128Op]

/-- **Transposed 3-cube in the Knuth orbit (`main.tex` lines 68–69)**: with respect to the
corresponding basis `(op a_1, ..., op a_7)`, the 3-cube of `Semifield128ᵐᵒᵖ` is
`A^{opp}_{i₁ i₂ i₃} = A_{i₂ i₁ i₃}`. -/
theorem cubicalArray_basis128Op (i₁ i₂ i₃ : Fin 7) :
    cubicalArray basis128Op i₁ i₂ i₃ = cubicalArray basis128 i₂ i₁ i₃ := by
  simp only [cubicalArray_apply, basis128Op, Module.Basis.map_apply,
    MulOpposite.coe_opLinearEquiv, ← MulOpposite.op_mul, Module.Basis.map_repr,
    LinearEquiv.trans_apply]
  rfl

/-- **Right-multiplication standard basis of `Semifield128ᵐᵒᵖ` (`main.tex` lines 68–69)**: left
multiplication by `op a_i` in `Semifield128ᵐᵒᵖ` corresponds to right multiplication
`R_{a_i}(w) = w a_i` in `Semifield128`, whose matrix in basis `basis128Op` has `(k, j)` entry
`(matA j) k i`. -/
theorem leftMulMatOfBasis_basis128Op (i k j : Fin 7) :
    leftMulMatOfBasis basis128Op i k j = matA j k i := by
  rw [leftMulMatOfBasis_apply, cubicalArray_basis128Op, cubicalArray_basis128]

end OppositeAndKnuthOrbit

section MainResults

/-- **Main Result (Abstract, Section 1 & Section 3, `main.tex` lines 24, 32, 76)**:
There exists a finite proper semifield `S` of order `2 ^ 7 = 128` containing a subsemifield `T`
of order `2 ^ 3 = 8` isomorphic to `GaloisField 2 3` (`𝔽₈`), so `S` is a fractional semifield of
relative dimension `relativeDim 7 3 = 7 / 3` (`m = 3 ≠ 2`). -/
theorem exists_fractional_semifield_128_over_F8 :
    ∃ (S : Type) (_ : NonAssocRing S) (_ : NonAssocRing.IsDivisionRing S) (_ : Finite S)
      (T : Subsemifield S),
      Nat.card S = 2 ^ 7 ∧
      IsProperSemifield S ∧
      Nat.card T = 2 ^ 3 ∧
      Nonempty (T ≃+* GaloisField 2 3) ∧
      IsFractionalDim 7 3 ∧
      relativeDim 7 3 = 7 / 3 :=
  ⟨Semifield128, instNonAssocRingSemifield128, instIsDivisionRingSemifield128, inferInstance,
    subsemifield8, card_semifield128, isProperSemifield_semifield128,
    card_subsemifield8, ⟨subsemifield8RingEquivGaloisField⟩,
    isFractionalDim_semifield128, relativeDim_semifield128_subsemifield8⟩

/-- **Instance `t = 7` of the Cordero–Chen (2013) Problem (`main.tex` lines 24, 30, 76)**:
For `t = 7` (which is relatively prime to `3`), there exists a finite proper semifield `S` of
order `2 ^ t` admitting a subsemifield `T` of order `2 ^ 3` isomorphic to `GaloisField 2 3`. -/
theorem cordero_chen_2013_problem_t_eq_7 :
    ∃ t : ℕ, Nat.Coprime t 3 ∧
      ∃ (S : Type) (_ : NonAssocRing S) (_ : NonAssocRing.IsDivisionRing S) (_ : Finite S)
        (T : Subsemifield S),
        Nat.card S = 2 ^ t ∧
        IsProperSemifield S ∧
        Nat.card T = 2 ^ 3 ∧
        Nonempty (T ≃+* GaloisField 2 3) :=
  ⟨7, by decide, Semifield128, instNonAssocRingSemifield128, instIsDivisionRingSemifield128,
    inferInstance, subsemifield8, card_semifield128, isProperSemifield_semifield128,
    card_subsemifield8, ⟨subsemifield8RingEquivGaloisField⟩⟩

end MainResults

end

end Papers.arxiv_2504_03033
