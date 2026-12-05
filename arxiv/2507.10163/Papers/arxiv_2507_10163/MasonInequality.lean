module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Crăciun, "Linear Independence of Powers for Polynomials", arXiv:2507.10163 (v1),
https://arxiv.org/abs/2507.10163 (arXiv:2507.10163v1). Original paper copyright (c) 2025 Alexandru
Crăciun, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.UnitEquation.GeneralizedMason
public import Mathlib.Basic.Real.Basic

/-!
# Generalized Mason's Inequality and Opening Reductions (`arXiv:2507.10163v1`, §2.1)

Formalization of the opening reduction steps of Section 2 and Generalized Mason's Inequality in
Section 2.1 of Alexandru Crăciun, *Linear Independence of Powers for Polynomials*
(`main.tex`, `arXiv:2507.10163v1`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_10163.linearIndependent_mul_left_iff`: multiplying a family of elements in
  an `F`-algebra domain by a nonzero factor preserves and reflects `F`-linear independence.
* `Papers.arxiv_2507_10163.linearIndependent_polynomial_map_algebraMap`: extending coefficients
  along a characteristic-zero field extension preserves linear independence of univariate
  polynomials.
* `Papers.arxiv_2507_10163.counterexample_prop_mason_no_common_root_real`,
  `Papers.arxiv_2507_10163.counterexample_prop_mason_real_root_count`: concrete counterexamples
  over `ℝ[X]` illustrating the statement discrepancies in Generalized Mason's Inequality when the
  base field is not algebraically closed or setwise coprimality is omitted.
* `Papers.arxiv_2507_10163.prop_mason_ideal_span`,
  `Papers.arxiv_2507_10163.prop_mason_algClosed`: repaired forms of Generalized Mason's
  Inequality under setwise coprimality (`Ideal.span (Set.range p) = ⊤`) with
  `(radical (∏ j, p j)).natDegree` over arbitrary characteristic-zero fields, and under the
  absence of common roots with `Nat.card` over algebraically closed characteristic-zero fields.

## Source correspondence

* `main.tex`, `arXiv:2507.10163v1`:
  * Opening reduction remarks (lines 155–161):
    `Papers.arxiv_2507_10163.linearIndependent_mul_left_iff`,
    `Papers.arxiv_2507_10163.linearIndependent_polynomial_map_algebraMap`.
  * Proposition 4 (lines 167–190):
    `Papers.arxiv_2507_10163.prop_mason_ideal_span`,
    `Papers.arxiv_2507_10163.prop_mason_algClosed`,
    `Papers.arxiv_2507_10163.counterexample_prop_mason_no_common_root_real`,
    `Papers.arxiv_2507_10163.counterexample_prop_mason_real_root_count`.
  * See `README.md#formalization-notes` for discussion of Proposition 4 over non-algebraically
    closed fields.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_10163

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

section ReductionHelpers

/-- Multiplying a family in a domain `F`-algebra by a nonzero element `g` preserves and reflects
`F`-linear independence. -/
theorem linearIndependent_mul_left_iff {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    [IsDomain A] {ι : Type*} {g : A} (hg : g ≠ 0) (q : ι → A) :
    LinearIndependent F (fun i ↦ g * q i) ↔ LinearIndependent F q := by
  let L : A →ₗ[F] A := Algebra.lmul F A g
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    exact mul_left_cancel₀ hg hab
  change LinearIndependent F (L ∘ q) ↔ LinearIndependent F q
  exact LinearMap.linearIndependent_iff L hker

/-- Extending coefficients along a field extension of characteristic zero preserves linear
independence of univariate polynomials. -/
theorem linearIndependent_polynomial_map_algebraMap {F K : Type*} [Field F] [CharZero F]
    [Field K] [Algebra F K] {ι : Type*} {p : ι → F[X]} (hp : LinearIndependent F p) :
    LinearIndependent K (fun i ↦ (p i).map (algebraMap F K)) := by
  have : CharZero K := ⟨fun m n h ↦ by
    apply Nat.cast_injective (R := F)
    apply (algebraMap F K).injective
    simpa only [map_natCast] using h⟩
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let m := s.card
  let e : Fin m ≃ s := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have hp_sub : LinearIndependent F (fun j : Fin m ↦ p (e j).1) :=
    hp.comp (fun j : Fin m ↦ (e j).1) (Subtype.val_injective.comp e.injective)
  have hW : hasseWronskian (fun j : Fin m ↦ p (e j).1) ≠ 0 :=
    hasseWronskian_ne_zero_of_linearIndependent hp_sub
  have hW_map : hasseWronskian (fun j : Fin m ↦ (p (e j).1).map (algebraMap F K)) ≠ 0 := by
    rw [hasseWronskian_map]
    exact Polynomial.map_ne_zero hW
  have hK_fin : LinearIndependent K (fun j : Fin m ↦ (p (e j).1).map (algebraMap F K)) :=
    linearIndependent_iff_hasseWronskian_ne_zero.mpr hW_map
  convert hK_fin.comp e.symm e.symm.injective using 1
  ext1 j
  simp

end ReductionHelpers

section GeneralizedMasonProp

private lemma finrank_three_zero_sum_eq_two {K : Type*} [Field K] {p : Fin 3 → K[X]}
    (hsum : ∑ i, p i = 0) (hli : LinearIndependent K ![p 0, p 2]) :
    Module.finrank K (Submodule.span K (Set.range p)) = 2 := by
  have hspan : Submodule.span K (Set.range p) = Submodule.span K (Set.range ![p 0, p 2]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · have hp1 : p 1 = -(p 0 + p 2) := by
          rw [Fin.sum_univ_three] at hsum
          calc p 1 = p 0 + p 1 + p 2 - (p 0 + p 2) := by ring
            _ = 0 - (p 0 + p 2) := by rw [hsum]
            _ = -(p 0 + p 2) := by ring
        change p 1 ∈ _
        rw [hp1]
        exact neg_mem (add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
      · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Over `ℝ[X]`, there exists a `3`-tuple `p` (namely
`![(X ^ 2 + 1) ^ 4, -((X ^ 2 + 1) ^ 3 * (X ^ 2 + 2)), (X ^ 2 + 1) ^ 3]`) that sums to zero,
spans a `2`-dimensional `ℝ`-subspace, and has no common root in `ℝ`, yet violates the generalized
Mason degree bound `(p 0).natDegree ≤ (3 - 1).choose 2 * (N - 1)` both for
`N = Nat.card {a : ℝ // (∏ j, p j).IsRoot a}` and for `N = (radical (∏ j, p j)).natDegree`. -/
theorem counterexample_prop_mason_no_common_root_real :
    ∃ p : Fin 3 → ℝ[X],
      ∑ i, p i = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range p)) = 2 ∧
      (∀ a : ℝ, ∃ i, ¬ (p i).IsRoot a) ∧
      ¬ ((p 0).natDegree ≤
        (3 - 1).choose 2 * (Nat.card {a : ℝ // (∏ j, p j).IsRoot a} - 1)) ∧
      ¬ ((p 0).natDegree ≤ (3 - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1)) := by
  let q₁ : ℝ[X] := X ^ 2 + 1
  let q₂ : ℝ[X] := X ^ 2 + 2
  let p : Fin 3 → ℝ[X] := ![q₁ ^ 4, -(q₁ ^ 3 * q₂), q₁ ^ 3]
  have hq1_ne : q₁ ≠ 0 := by
    intro h0
    have hc := congrArg (eval 0) h0
    simp [q₁] at hc
  have hq2_ne : q₂ ≠ 0 := by
    intro h0
    have hc := congrArg (eval 0) h0
    simp [q₂] at hc
  have hq1_deg : q₁.natDegree = 2 := by
    simpa only [q₁, map_one] using natDegree_X_pow_add_C (n := 2) (r := (1 : ℝ))
  have hq2_deg : q₂.natDegree = 2 := by
    simpa only [q₂, map_ofNat] using natDegree_X_pow_add_C (n := 2) (r := (2 : ℝ))
  have hp0_deg : (p 0).natDegree = 8 := by
    change (q₁ ^ 4).natDegree = 8
    rw [natDegree_pow, hq1_deg]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [p, q₁, q₂, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · have hp2_deg : (p 2).natDegree = 6 := by
      change (q₁ ^ 3).natDegree = 6
      rw [natDegree_pow, hq1_deg]
    have hinj : Function.Injective fun j : Fin 2 ↦ (![p 0, p 2] j).natDegree := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hnz : ∀ j : Fin 2, ![p 0, p 2] j ≠ 0 := by
      intro j
      fin_cases j <;> exact pow_ne_zero _ hq1_ne
    have hli : LinearIndependent ℝ ![p 0, p 2] :=
      linearIndependent_iff_hasseWronskian_ne_zero.mpr
        (hasseWronskian_ne_zero_of_injective_natDegree hnz hinj)
    exact finrank_three_zero_sum_eq_two (by
      simp only [p, q₁, q₂, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring) hli
  · intro a
    refine ⟨2, ?_⟩
    simp only [p, q₁, IsRoot.def, Matrix.cons_val, eval_pow, eval_add, eval_X, eval_one]
    have hpos : 0 < a ^ 2 + 1 := by positivity
    exact pow_ne_zero 3 hpos.ne'
  · have hempty : IsEmpty {a : ℝ // (∏ j, p j).IsRoot a} := by
      refine ⟨fun ⟨a, ha⟩ ↦ ?_⟩
      simp only [IsRoot.def, p, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, q₁, q₂, eval_mul, eval_neg, eval_pow, eval_add, eval_X, eval_one,
        eval_ofNat] at ha
      have hneg : (a ^ 2 + 1) ^ 4 * -((a ^ 2 + 1) ^ 3 * (a ^ 2 + 2)) * (a ^ 2 + 1) ^ 3 =
          -((a ^ 2 + 1) ^ 4 * ((a ^ 2 + 1) ^ 3 * (a ^ 2 + 2)) * (a ^ 2 + 1) ^ 3) := by ring
      have hpos : 0 < (a ^ 2 + 1) ^ 4 * ((a ^ 2 + 1) ^ 3 * (a ^ 2 + 2)) * (a ^ 2 + 1) ^ 3 := by
        positivity
      linarith
    have hcard0 : Nat.card {a : ℝ // (∏ j, p j).IsRoot a} = 0 := by
      rw [Nat.card_eq_zero]
      exact Or.inl hempty
    rw [hp0_deg, hcard0]
    decide
  · have hprod : ∏ j : Fin 3, p j = -(q₁ ^ 10 * q₂) := by
      simp only [p, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hrad_dvd : radical (∏ j : Fin 3, p j) ∣ q₁ * q₂ := by
      rw [hprod, UniqueFactorizationDomain.radical_neg]
      exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
        radical_dvd_self)
    have hrad_le : (radical (∏ j : Fin 3, p j)).natDegree ≤ 4 := by
      refine (natDegree_le_of_dvd hrad_dvd (mul_ne_zero hq1_ne hq2_ne)).trans ?_
      rw [natDegree_mul hq1_ne hq2_ne, hq1_deg, hq2_deg]
    have hchoose : (3 - 1).choose 2 = 1 := by decide
    rw [hp0_deg, hchoose]
    omega

/-- Over `ℝ[X]`, there exists a setwise coprime `3`-tuple `p`
(`Ideal.span (Set.range p) = ⊤`, namely `![(X ^ 2 + 1) ^ 2, -(X ^ 4), -(2 * X ^ 2 + 1)]`) that
sums to zero and spans a `2`-dimensional `ℝ`-subspace, yet has only one distinct root in `ℝ`
(`0`) and thus violates
`(p 0).natDegree ≤ (3 - 1).choose 2 * (Nat.card {a : ℝ // (∏ j, p j).IsRoot a} - 1)`. -/
theorem counterexample_prop_mason_real_root_count :
    ∃ p : Fin 3 → ℝ[X],
      ∑ i, p i = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range p)) = 2 ∧
      Ideal.span (Set.range p) = ⊤ ∧
      ¬ ((p 0).natDegree ≤
        (3 - 1).choose 2 * (Nat.card {a : ℝ // (∏ j, p j).IsRoot a} - 1)) := by
  let p : Fin 3 → ℝ[X] := ![(X ^ 2 + 1) ^ 2, -(X ^ 4), -(2 * X ^ 2 + 1)]
  have hp0_deg : (p 0).natDegree = 4 := by
    change ((X ^ 2 + 1 : ℝ[X]) ^ 2).natDegree = 4
    have h1 : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
      simpa only [map_one] using natDegree_X_pow_add_C (n := 2) (r := (1 : ℝ))
    rw [natDegree_pow, h1]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp only [p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have hli : LinearIndependent ℝ ![p 0, p 2] := by
      have hp2_deg : (p 2).natDegree = 2 := by
        change (-(2 * X ^ 2 + 1 : ℝ[X])).natDegree = 2
        rw [natDegree_neg, add_comm, ← C_ofNat 2]
        have h2X : (C (2 : ℝ) * X ^ 2).natDegree = 2 := by
          rw [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_X_pow]
        have h1_lt : (1 : ℝ[X]).natDegree < (C (2 : ℝ) * X ^ 2).natDegree := by
          rw [natDegree_one, h2X]; decide
        rw [natDegree_add_eq_right_of_natDegree_lt h1_lt, h2X]
      have hp0_ne : p 0 ≠ 0 := by
        intro h0
        have hc := congrArg (eval 0) h0
        simp [p] at hc
      have hp2_ne : p 2 ≠ 0 := by
        intro h0
        have hc := congrArg (eval 0) h0
        simp [p] at hc
      refine linearIndependent_iff_hasseWronskian_ne_zero.mpr
        (hasseWronskian_ne_zero_of_injective_natDegree ?_ ?_)
      · intro j
        fin_cases j <;> assumption
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
    exact finrank_three_zero_sum_eq_two (by
      simp only [p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring) hli
  · rw [Ideal.eq_top_iff_one]
    have hp1_mem : p 1 ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨1, rfl⟩
    have hp2_mem : p 2 ∈ Ideal.span (Set.range p) := Ideal.subset_span ⟨2, rfl⟩
    have h1_eq : (1 : ℝ[X]) = (2 * X ^ 2 - 1) * p 2 + (-4) * p 1 := by
      simp only [p, Matrix.cons_val, Matrix.cons_val_one]
      ring
    rw [h1_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp2_mem) (Ideal.mul_mem_left _ _ hp1_mem)
  · have hsub_eq : ∀ a : ℝ, (∏ j, p j).IsRoot a ↔ a = 0 := by
      intro a
      simp only [IsRoot.def, p, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, eval_mul, eval_neg, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
      have hpos₁ : 0 < a ^ 2 + 1 := by positivity
      have hpos₂ : 0 < 2 * a ^ 2 + 1 := by positivity
      constructor
      · intro h
        have hpow : (a ^ 2 + 1) ^ 2 * a ^ 4 * (2 * a ^ 2 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hpow with ha | h2
        · rcases mul_eq_zero.mp ha with h1 | ha4
          · linarith [pow_pos hpos₁ 2]
          · exact eq_zero_of_pow_eq_zero ha4
        · linarith
      · rintro rfl
        ring
    let equivUnit : {a : ℝ // (∏ j, p j).IsRoot a} ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨0, (hsub_eq 0).mpr rfl⟩
        left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext ((hsub_eq a).mp ha).symm
        right_inv := fun _ ↦ rfl }
    have hcard : Nat.card {a : ℝ // (∏ j, p j).IsRoot a} = 1 := by
      rw [Nat.card_congr equivUnit, Nat.card_eq_fintype_card, Fintype.card_unit]
    rw [hp0_deg, hcard]
    decide

/-- **Generalized Mason's Inequality** (setwise coprime form over an arbitrary field `F` of
characteristic zero): if `k` polynomials `p : Fin k → F[X]` sum to zero, span a subspace of
dimension `k - 1`, and generate the unit ideal `Ideal.span (Set.range p) = ⊤`, then for every `i`,
`(p i).natDegree ≤ (k - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1)`. -/
theorem prop_mason_ideal_span {F : Type*} [Field F] [CharZero F] {k : ℕ}
    {p : Fin k → F[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank F (Submodule.span F (Set.range p)) = k - 1)
    (hcop : Ideal.span (Set.range p) = ⊤) (i : Fin k) :
    (p i).natDegree ≤ (k - 1).choose 2 * ((radical (∏ j, p j)).natDegree - 1) :=
  Polynomial.natDegree_le_choose_two_mul_natDegree_radical_sub_one hsum hdim hcop i

/-- **Generalized Mason's Inequality** (algebraically closed root-count form in characteristic
zero): if `k` polynomials `p : Fin k → K[X]` sum to zero, span a subspace of dimension `k - 1`,
and have no common root in `K`, then for every `i`,
`(p i).natDegree ≤ (k - 1).choose 2 * (Nat.card {a : K // (∏ j, p j).IsRoot a} - 1)`. -/
theorem prop_mason_algClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {k : ℕ}
    {p : Fin k → K[X]} (hsum : ∑ i, p i = 0)
    (hdim : Module.finrank K (Submodule.span K (Set.range p)) = k - 1)
    (hno_root : ∀ a : K, ∃ i, ¬ (p i).IsRoot a) (i : Fin k) :
    (p i).natDegree ≤
      (k - 1).choose 2 * (Nat.card {a : K // (∏ j, p j).IsRoot a} - 1) :=
  Polynomial.natDegree_le_choose_two_mul_natCard_isRoot_sub_one hsum hdim hno_root i

end GeneralizedMasonProp

end Papers.arxiv_2507_10163
