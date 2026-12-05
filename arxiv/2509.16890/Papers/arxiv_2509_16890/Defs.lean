module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Counting Integer Matrices with Fixed Determinant and Bounded Entries

This module formalizes the matrix-counting sets, finite sets, and counting functions studied by
Dhanda, Haynes, and Prasala (`arxiv-2509.16890`) on canonical `Matrix (Fin k) (Fin k) ℤ` and
`Matrix (Fin 2) (Fin 2) ℤ` carriers, together with benchmark evaluations, sign symmetries, the
inclusion-exclusion reduction to ordered entry bounds `|r| ≤ |q|` and `|r| = |q|`, and the divisor
upper bound on the diagonal locus `|r| = |q|`.

## Main declarations

* `Matrix.detNormSet`, `Matrix.detNormSet_def`, `Matrix.mem_detNormSet`,
  `Matrix.detNormCount`, `Matrix.detNormCount_def`: general norm-bounded integer matrix set
  `{A : Matrix (Fin k) (Fin k) ℤ | A.det = n ∧ ‖A‖ ≤ X}` and its cardinality `S_{k, ‖·‖}(n, X)`.
* `Matrix.detSupSet`, `Matrix.detSupSet_def`, `Matrix.mem_detSupSet_iff`,
  `Matrix.detSupSet_eq_empty_of_lt_zero`, `Matrix.detSupSet_finite`: specialization to Mathlib's
  elementwise supremum norm `Matrix.seminormedAddCommGroup`.
* `Matrix.detSupFinset`, `Matrix.detSupFinset_def`, `Matrix.coe_detSupFinset`,
  `Matrix.mem_detSupFinset`, `Matrix.mem_detSupFinset_iff_of_nonneg`,
  `Matrix.detSupFinset_eq_natFloor`: explicit `Finset` realization of `detSupSet`.
* `Matrix.detSupCount`, `Matrix.detSupCount_def`, `Matrix.detSupCount_eq_card_finset`,
  `Matrix.card_detSupFinset`, `Matrix.detSupCount_eq_natFloor`, `Matrix.detSupCount_two_le`:
  elementwise sup-norm matrix count `S_{k, ‖·‖_∞}(n, X)`, floor invariance, and trivial
  `(2⌊X⌋₊ + 1)^4` upper bound for `k = 2`.
* `Matrix.detSupCount_two_one_one`,
  `Matrix.sq_two_mul_natFloor_add_one_le_detSupCount_two_zero`: exact benchmark evaluation
  `S_{2, ‖·‖_∞}(1, 1) = 20` and quadratic lower bound at singular determinant `n = 0`.
* `Matrix.detLeqFinset`, `Matrix.detLeqFinset_def`, `Matrix.mem_detLeqFinset`,
  `Matrix.detLeqCount`, `Matrix.detLeqCount_def`, `Matrix.detLeqCount_eq_card`,
  `Matrix.card_detLeqFinset`: finite set and count `S_{\mathrm{leq}}(n, X)` of integer 4-tuples
  `(a, b, q, r)` with `|a|, |b|, |q| ≤ X`, `|r| ≤ |q|`, and `a r - b q = n`.
* `Matrix.detEqFinset`, `Matrix.detEqFinset_def`, `Matrix.mem_detEqFinset`,
  `Matrix.detEqCount`, `Matrix.detEqCount_def`, `Matrix.detEqCount_eq_card`,
  `Matrix.card_detEqFinset`: finite set and count `S_{\mathrm{eq}}(n, X)` on the diagonal locus
  `|r| = |q|`.
* `Matrix.detSupCount_two_neg`, `Matrix.detLeqCount_neg`, `Matrix.detEqCount_neg`: determinant
  sign symmetries `n ↦ -n`.
* `Matrix.detSupCount_two_nat_eq_add_sub`, `Matrix.detSupCount_two_nat_add_detEqCount`,
  `Matrix.cast_detSupCount_two_nat_eq`: inclusion-exclusion decomposition
  `S(n, X) = 2 S_{\mathrm{leq}}(n, X) - S_{\mathrm{eq}}(n, X)`.
* `Matrix.detEqCount_le`: explicit bound `S_{\mathrm{eq}}(n, X) ≤ 12 σ_0(n) X` for `n > 0` and
  `X ≥ 1`.

## Source correspondence

* `DetsV1.5.tex`:
  * `\label{sec.Intro}` (lines 69, 85, 127): `Matrix.detNormSet`, `Matrix.detNormCount`,
    `Matrix.detSupSet`, `Matrix.detSupFinset`, `Matrix.detSupCount`,
    `Matrix.detSupCount_eq_natFloor`, `Matrix.detSupCount_two_le`,
    `Matrix.detSupCount_two_one_one`,
    `Matrix.sq_two_mul_natFloor_add_one_le_detSupCount_two_zero`.
  * `\label{eqn.S_dSum-1}` (lines 128–136): `Matrix.detLeqFinset`, `Matrix.detLeqCount`,
    `Matrix.detEqFinset`, `Matrix.detEqCount`, `Matrix.detSupCount_two_neg`,
    `Matrix.detLeqCount_neg`, `Matrix.detEqCount_neg`, `Matrix.detSupCount_two_nat_eq_add_sub`,
    `Matrix.detSupCount_two_nat_add_detEqCount`, `Matrix.cast_detSupCount_two_nat_eq`.
  * Diagonal `|r| = |q|` bound (line 203): `Matrix.detEqCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_16890

open Matrix

/-! ### General norm and elementwise supremum norm determinant counts -/

/-- The set of `k × k` integer matrices of determinant `n` and norm at most `X` with respect to a
given `Norm` on `Matrix (Fin k) (Fin k) ℤ`. -/
def detNormSet (k : ℕ) [Norm (Matrix (Fin k) (Fin k) ℤ)] (n : ℤ) (X : ℝ) :
    Set (Matrix (Fin k) (Fin k) ℤ) :=
  {A | A.det = n ∧ ‖A‖ ≤ X}

/-- Definitional expansion of `Matrix.detNormSet`. -/
theorem detNormSet_def (k : ℕ) [Norm (Matrix (Fin k) (Fin k) ℤ)] (n : ℤ) (X : ℝ) :
    detNormSet k n X = {A | A.det = n ∧ ‖A‖ ≤ X} := by
  rfl

@[simp, grind =]
theorem mem_detNormSet (k : ℕ) [Norm (Matrix (Fin k) (Fin k) ℤ)] {n : ℤ} {X : ℝ}
    {A : Matrix (Fin k) (Fin k) ℤ} :
    A ∈ detNormSet k n X ↔ A.det = n ∧ ‖A‖ ≤ X := by
  rfl

/-- The cardinality `S_{k, ‖·‖}(n, X)` of `Matrix.detNormSet k n X`, defined via `Set.ncard`. -/
noncomputable def detNormCount (k : ℕ) [Norm (Matrix (Fin k) (Fin k) ℤ)] (n : ℤ) (X : ℝ) : ℕ :=
  (detNormSet k n X).ncard

/-- Definitional expansion of `Matrix.detNormCount`. -/
theorem detNormCount_def (k : ℕ) [Norm (Matrix (Fin k) (Fin k) ℤ)] (n : ℤ) (X : ℝ) :
    detNormCount k n X = (detNormSet k n X).ncard := by
  rfl

/-- The set of `k × k` integer matrices of determinant `n` whose elementwise supremum norm
(`Matrix.seminormedAddCommGroup`) is at most `X`. -/
def detSupSet (k : ℕ) (n : ℤ) (X : ℝ) : Set (Matrix (Fin k) (Fin k) ℤ) :=
  @detNormSet k Matrix.seminormedAddCommGroup.toNorm n X

/-- Definitional expansion of `Matrix.detSupSet`. -/
theorem detSupSet_def (k : ℕ) (n : ℤ) (X : ℝ) :
    detSupSet k n X = @detNormSet k Matrix.seminormedAddCommGroup.toNorm n X := by
  rfl

/-- For `0 ≤ X`, a `k × k` integer matrix belongs to `Matrix.detSupSet k n X` if and only if its
determinant is `n` and every entry has real absolute value at most `X`. -/
theorem mem_detSupSet_iff {k : ℕ} {n : ℤ} {X : ℝ} (hX : 0 ≤ X)
    {A : Matrix (Fin k) (Fin k) ℤ} :
    A ∈ detSupSet k n X ↔ A.det = n ∧ ∀ i j, |(A i j : ℝ)| ≤ X := by
  let _ : SeminormedAddCommGroup (Matrix (Fin k) (Fin k) ℤ) := Matrix.seminormedAddCommGroup
  rw [detSupSet_def, mem_detNormSet, Matrix.norm_le_iff hX]
  simp_rw [Int.norm_eq_abs]

/-- For `1 ≤ k` and `X < 0`, `Matrix.detSupSet k n X` is empty because every matrix entry has
nonnegative absolute value. -/
theorem detSupSet_eq_empty_of_lt_zero {k : ℕ} (hk : 1 ≤ k) {n : ℤ} {X : ℝ} (hX : X < 0) :
    detSupSet k n X = ∅ := by
  let _ : SeminormedAddCommGroup (Matrix (Fin k) (Fin k) ℤ) := Matrix.seminormedAddCommGroup
  ext A
  simp only [detSupSet_def, mem_detNormSet, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hnorm
  let i₀ : Fin k := ⟨0, hk⟩
  have h0 : (0 : ℝ) ≤ ‖A‖ :=
    (norm_nonneg (A i₀ i₀)).trans (Matrix.norm_apply_le_norm A (i := i₀) (j := i₀))
  linarith

/-- Explicit `Finset` of `k × k` integer matrices of determinant `n` and elementwise supremum norm
at most `X`: empty when `X < 0`, and otherwise obtained by filtering matrices with entries in
`[-⌊X⌋₊, ⌊X⌋₊]` by `A.det = n`. -/
noncomputable def detSupFinset (k : ℕ) (n : ℤ) (X : ℝ) : Finset (Matrix (Fin k) (Fin k) ℤ) :=
  if X < 0 then ∅
  else
    ((Fintype.piFinset fun _ : Fin k ↦
        Fintype.piFinset fun _ : Fin k ↦
          Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).map Matrix.of.toEmbedding).filter
      fun A ↦ A.det = n

/-- Definitional expansion of `Matrix.detSupFinset`. -/
theorem detSupFinset_def (k : ℕ) (n : ℤ) (X : ℝ) :
    detSupFinset k n X =
      if X < 0 then ∅
      else
        ((Fintype.piFinset fun _ : Fin k ↦
            Fintype.piFinset fun _ : Fin k ↦
              Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).map Matrix.of.toEmbedding).filter
          fun A ↦ A.det = n := by
  rfl

private lemma abs_intCast_le_iff_mem_Icc {X : ℝ} (hX : 0 ≤ X) (m : ℤ) :
    |(m : ℝ)| ≤ X ↔ m ∈ Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le]
  constructor
  · intro hm
    lift |m| to ℕ using abs_nonneg m with a ha
    have ha_real : (a : ℝ) ≤ X := by
      have hcast : (a : ℝ) = |(m : ℝ)| := by exact_mod_cast ha
      exact hcast ▸ hm
    exact Int.ofNat_le.mpr ((Nat.le_floor_iff hX).mpr ha_real)
  · intro hm
    have hm_real : |(m : ℝ)| ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hm
    exact hm_real.trans (Nat.floor_le hX)

/-- Coercing `Matrix.detSupFinset k n X` to `Set` recovers `Matrix.detSupSet k n X`. -/
@[simp]
theorem coe_detSupFinset (k : ℕ) (n : ℤ) (X : ℝ) :
    (detSupFinset k n X : Set (Matrix (Fin k) (Fin k) ℤ)) = detSupSet k n X := by
  ext A
  rw [Finset.mem_coe, detSupFinset_def]
  split_ifs with hX
  · let _ : SeminormedAddCommGroup (Matrix (Fin k) (Fin k) ℤ) := Matrix.seminormedAddCommGroup
    simp only [Finset.notMem_empty, detSupSet_def, mem_detNormSet, false_iff, not_and]
    intro _ hnorm
    linarith [norm_nonneg A]
  · have hX0 : 0 ≤ X := not_lt.mp hX
    rw [mem_detSupSet_iff hX0, Finset.mem_filter, Finset.mem_map_equiv]
    simp only [of_symm_apply, Fintype.mem_piFinset]
    rw [and_comm]
    refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
    exact (abs_intCast_le_iff_mem_Icc hX0 (A i j)).symm

/-- The set `Matrix.detSupSet k n X` of integer matrices with fixed determinant and bounded
elementwise supremum norm is always finite. -/
theorem detSupSet_finite (k : ℕ) (n : ℤ) (X : ℝ) : (detSupSet k n X).Finite := by
  rw [← coe_detSupFinset]
  exact (detSupFinset k n X).finite_toSet

@[simp, grind =]
theorem mem_detSupFinset {k : ℕ} {n : ℤ} {X : ℝ} {A : Matrix (Fin k) (Fin k) ℤ} :
    A ∈ detSupFinset k n X ↔ A ∈ detSupSet k n X := by
  rw [← Finset.mem_coe, coe_detSupFinset]

/-- For `0 ≤ X`, membership in `Matrix.detSupFinset k n X` is equivalent to `A.det = n` together
with the entrywise bound `|(A i j : ℝ)| ≤ X`. -/
theorem mem_detSupFinset_iff_of_nonneg {k : ℕ} {n : ℤ} {X : ℝ} (hX : 0 ≤ X)
    {A : Matrix (Fin k) (Fin k) ℤ} :
    A ∈ detSupFinset k n X ↔ A.det = n ∧ ∀ i j, |(A i j : ℝ)| ≤ X := by
  rw [mem_detSupFinset, mem_detSupSet_iff hX]

/-- The number `S_{k, ‖·‖_∞}(n, X)` of `k × k` integer matrices of determinant `n` and elementwise
supremum norm at most `X`. -/
noncomputable def detSupCount (k : ℕ) (n : ℤ) (X : ℝ) : ℕ :=
  @detNormCount k Matrix.seminormedAddCommGroup.toNorm n X

/-- Definitional expansion of `Matrix.detSupCount`. -/
theorem detSupCount_def (k : ℕ) (n : ℤ) (X : ℝ) :
    detSupCount k n X = @detNormCount k Matrix.seminormedAddCommGroup.toNorm n X := by
  rfl

/-- `Matrix.detSupCount k n X` equals the cardinality of `Matrix.detSupFinset k n X`. -/
theorem detSupCount_eq_card_finset (k : ℕ) (n : ℤ) (X : ℝ) :
    detSupCount k n X = (detSupFinset k n X).card := by
  rw [detSupCount_def, detNormCount_def, ← detSupSet_def, ← coe_detSupFinset,
    Set.ncard_coe_finset]

@[simp, grind =]
theorem card_detSupFinset (k : ℕ) (n : ℤ) (X : ℝ) :
    (detSupFinset k n X).card = detSupCount k n X :=
  (detSupCount_eq_card_finset k n X).symm

/-- For `0 ≤ X`, replacing `X` by its natural floor `⌊X⌋₊` leaves `Matrix.detSupFinset k n X`
unchanged. -/
theorem detSupFinset_eq_natFloor {k : ℕ} {n : ℤ} {X : ℝ} (hX : 0 ≤ X) :
    detSupFinset k n X = detSupFinset k n (⌊X⌋₊ : ℝ) := by
  ext A
  have hfloor_nonneg : (0 : ℝ) ≤ (⌊X⌋₊ : ℝ) := Nat.cast_nonneg ⌊X⌋₊
  rw [mem_detSupFinset_iff_of_nonneg hX, mem_detSupFinset_iff_of_nonneg hfloor_nonneg]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ ?_
  rw [abs_intCast_le_iff_mem_Icc hX, abs_intCast_le_iff_mem_Icc hfloor_nonneg, Nat.floor_natCast]

/-- For `0 ≤ X`, replacing `X` by its natural floor `⌊X⌋₊` leaves `Matrix.detSupCount k n X`
unchanged. -/
theorem detSupCount_eq_natFloor {k : ℕ} {n : ℤ} {X : ℝ} (hX : 0 ≤ X) :
    detSupCount k n X = detSupCount k n (⌊X⌋₊ : ℝ) := by
  rw [detSupCount_eq_card_finset, detSupCount_eq_card_finset, detSupFinset_eq_natFloor hX]

private lemma card_Icc_neg_natCast (m : ℕ) :
    (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

/-- Trivial box bound: for `0 ≤ X`, there are at most `(2 * ⌊X⌋₊ + 1) ^ 4` integer `2 × 2` matrices
of determinant `n` and elementwise supremum norm at most `X`. -/
theorem detSupCount_two_le {n : ℤ} {X : ℝ} (hX : 0 ≤ X) :
    detSupCount 2 n X ≤ (2 * ⌊X⌋₊ + 1) ^ 4 := by
  rw [detSupCount_eq_card_finset, detSupFinset_def, ite_eq_right (not_lt.mpr hX)]
  calc
    (((Fintype.piFinset fun _ : Fin 2 ↦
          Fintype.piFinset fun _ : Fin 2 ↦
            Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).map Matrix.of.toEmbedding).filter
        fun A ↦ A.det = n).card
      ≤ ((Fintype.piFinset fun _ : Fin 2 ↦
            Fintype.piFinset fun _ : Fin 2 ↦
              Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).map Matrix.of.toEmbedding).card :=
        Finset.card_filter_le _ _
    _ = (2 * ⌊X⌋₊ + 1) ^ 4 := by
        rw [Finset.card_map, Fintype.card_piFinset]
        simp only [Fintype.card_piFinset, card_Icc_neg_natCast, Finset.prod_const, Finset.card_fin]
        ring

/-! ### Benchmark evaluations and singular-determinant witness -/

private lemma detSupCount_two_nat_eq_card_tuple (n : ℤ) (X : ℕ) :
    detSupCount 2 n (X : ℝ) =
      ((Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ
          Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ Finset.Icc (-(X : ℤ)) (X : ℤ)).filter
        fun p ↦ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n).card := by
  let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hmemI : ∀ m : ℤ, |(m : ℝ)| ≤ (X : ℝ) ↔ m ∈ I := fun m ↦ by
    simpa [I, Nat.floor_natCast] using abs_intCast_le_iff_mem_Icc hX0 m
  rw [detSupCount_eq_card_finset]
  refine Finset.card_bij (fun A _ ↦ (A 0 0, A 0 1, A 1 0, A 1 1)) ?_ ?_ ?_
  · intro A hA
    rw [mem_detSupFinset_iff_of_nonneg hX0] at hA
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨(hmemI _).mp (hA.2 0 0), Finset.mem_product.mpr
      ⟨(hmemI _).mp (hA.2 0 1), Finset.mem_product.mpr
        ⟨(hmemI _).mp (hA.2 1 0), (hmemI _).mp (hA.2 1 1)⟩⟩⟩, ?_⟩
    simpa [Matrix.det_fin_two] using hA.1
  · intro A₁ _ A₂ _ hEq
    simp only [Prod.mk.injEq] at hEq
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hEq]
  · intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨hpI, hpdet⟩
    simp only [Finset.mem_product] at hpI
    rcases hpI with ⟨ha, hb, hq, hr⟩
    simp only [Finset.mem_Icc] at ha hb hq hr
    let A : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then p.1 else p.2.1)
        else (if j = 0 then p.2.2.1 else p.2.2.2)
    refine ⟨A, ?_, by simp [A]⟩
    rw [mem_detSupFinset_iff_of_nonneg hX0]
    refine ⟨by simpa [A, Matrix.det_fin_two] using hpdet, fun i j ↦ ?_⟩
    rw [hmemI]
    fin_cases i <;> fin_cases j <;> simpa [I, A]

/-- Benchmark evaluation: there are exactly `20` integer `2 × 2` matrices of determinant `1` whose
entries lie in `{-1, 0, 1}`. -/
theorem detSupCount_two_one_one : detSupCount 2 1 1 = 20 := by
  have h := detSupCount_two_nat_eq_card_tuple 1 1
  norm_num at h
  rw [h]
  decide

/-- Intended-domain lower bound at `n = 0`: for `0 ≤ X`, matrices with first row `(a, b)` in
`[-⌊X⌋₊, ⌊X⌋₊]²` and second row `(0, 0)` inject into `Matrix.detSupFinset 2 0 X`, giving at least
`(2 * ⌊X⌋₊ + 1) ^ 2` singular matrices of elementwise supremum norm at most `X`. -/
theorem sq_two_mul_natFloor_add_one_le_detSupCount_two_zero {X : ℝ} (hX : 0 ≤ X) :
    (2 * ⌊X⌋₊ + 1) ^ 2 ≤ detSupCount 2 0 X := by
  rw [detSupCount_eq_card_finset]
  let I := Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)
  let rowMap : ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun p ↦
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then p.1 else p.2) else 0
  have hcard : (I ×ˢ I).card = (2 * ⌊X⌋₊ + 1) ^ 2 := by
    rw [Finset.card_product, card_Icc_neg_natCast, sq]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn rowMap ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rcases hp with ⟨hp1, hp2⟩
    simp only [I, Finset.mem_Icc] at hp1 hp2
    rw [Finset.mem_coe, mem_detSupFinset_iff_of_nonneg hX]
    refine ⟨by simp [rowMap, Matrix.det_fin_two], fun i j ↦ ?_⟩
    rw [abs_intCast_le_iff_mem_Icc hX, Finset.mem_Icc]
    fin_cases i <;> fin_cases j
    · simpa [rowMap] using hp1
    · simpa [rowMap] using hp2
    · simp [rowMap]
    · simp [rowMap]
  · intro p₁ _ p₂ _ hEq
    have h00 := congr_fun (congr_fun hEq 0) 0
    have h01 := congr_fun (congr_fun hEq 0) 1
    simp only [rowMap, of_apply, ↓reduceIte] at h00 h01
    exact Prod.ext h00 h01

/-! ### Tuple sets `S_leq` and `S_eq`, sign symmetries, and inclusion-exclusion -/

/-- Finite set `S_{\mathrm{leq}}(n, X)` of integer 4-tuples `(a, b, q, r)` satisfying
`|a|, |b|, |q| ≤ X`, `|r| ≤ |q|`, and `a * r - b * q = n`. -/
def detLeqFinset (n : ℤ) (X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun p ↦
    |p.2.2.2| ≤ |p.2.2.1| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n

/-- Definitional expansion of `Matrix.detLeqFinset`. -/
theorem detLeqFinset_def (n : ℤ) (X : ℕ) :
    detLeqFinset n X =
      let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
      (I ×ˢ I ×ˢ I ×ˢ I).filter fun p ↦
        |p.2.2.2| ≤ |p.2.2.1| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n := by
  rfl

@[simp, grind =]
theorem mem_detLeqFinset {n : ℤ} {X : ℕ} {p : ℤ × ℤ × ℤ × ℤ} :
    p ∈ detLeqFinset n X ↔
      |p.1| ≤ (X : ℤ) ∧ |p.2.1| ≤ (X : ℤ) ∧ |p.2.2.1| ≤ (X : ℤ) ∧
        |p.2.2.2| ≤ |p.2.2.1| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n := by
  simp only [detLeqFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨⟨ha, hb, hq, _⟩, hrq, hdet⟩
    exact ⟨ha, hb, hq, hrq, hdet⟩
  · rintro ⟨ha, hb, hq, hrq, hdet⟩
    exact ⟨⟨ha, hb, hq, hrq.trans hq⟩, hrq, hdet⟩

/-- Number `S_{\mathrm{leq}}(n, X)` of integer 4-tuples `(a, b, q, r)` satisfying
`|a|, |b|, |q| ≤ X`, `|r| ≤ |q|`, and `a * r - b * q = n`. -/
def detLeqCount (n : ℤ) (X : ℕ) : ℕ :=
  (detLeqFinset n X).card

/-- Definitional expansion of `Matrix.detLeqCount`. -/
theorem detLeqCount_def (n : ℤ) (X : ℕ) :
    detLeqCount n X = (detLeqFinset n X).card := by
  rfl

/-- `Matrix.detLeqCount n X` equals the cardinality of `Matrix.detLeqFinset n X`. -/
theorem detLeqCount_eq_card (n : ℤ) (X : ℕ) :
    detLeqCount n X = (detLeqFinset n X).card := by
  rfl

@[simp, grind =]
theorem card_detLeqFinset (n : ℤ) (X : ℕ) :
    (detLeqFinset n X).card = detLeqCount n X := by
  rfl

/-- Finite set `S_{\mathrm{eq}}(n, X)` of integer 4-tuples `(a, b, q, r)` satisfying
`|a|, |b|, |q| ≤ X`, `|r| = |q|`, and `a * r - b * q = n`. -/
def detEqFinset (n : ℤ) (X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
  (I ×ˢ I ×ˢ I ×ˢ I).filter fun p ↦
    |p.2.2.2| = |p.2.2.1| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n

/-- Definitional expansion of `Matrix.detEqFinset`. -/
theorem detEqFinset_def (n : ℤ) (X : ℕ) :
    detEqFinset n X =
      let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
      (I ×ˢ I ×ˢ I ×ˢ I).filter fun p ↦
        |p.2.2.2| = |p.2.2.1| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n := by
  rfl

@[simp, grind =]
theorem mem_detEqFinset {n : ℤ} {X : ℕ} {p : ℤ × ℤ × ℤ × ℤ} :
    p ∈ detEqFinset n X ↔
      |p.1| ≤ (X : ℤ) ∧ |p.2.1| ≤ (X : ℤ) ∧ |p.2.2.1| ≤ (X : ℤ) ∧
        |p.2.2.2| = |p.2.2.1| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n := by
  simp only [detEqFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, ← abs_le]
  constructor
  · rintro ⟨⟨ha, hb, hq, _⟩, hrq, hdet⟩
    exact ⟨ha, hb, hq, hrq, hdet⟩
  · rintro ⟨ha, hb, hq, hrq, hdet⟩
    exact ⟨⟨ha, hb, hq, hrq ▸ hq⟩, hrq, hdet⟩

/-- Number `S_{\mathrm{eq}}(n, X)` of integer 4-tuples `(a, b, q, r)` satisfying
`|a|, |b|, |q| ≤ X`, `|r| = |q|`, and `a * r - b * q = n`. -/
def detEqCount (n : ℤ) (X : ℕ) : ℕ :=
  (detEqFinset n X).card

/-- Definitional expansion of `Matrix.detEqCount`. -/
theorem detEqCount_def (n : ℤ) (X : ℕ) :
    detEqCount n X = (detEqFinset n X).card := by
  rfl

/-- `Matrix.detEqCount n X` equals the cardinality of `Matrix.detEqFinset n X`. -/
theorem detEqCount_eq_card (n : ℤ) (X : ℕ) :
    detEqCount n X = (detEqFinset n X).card := by
  rfl

@[simp, grind =]
theorem card_detEqFinset (n : ℤ) (X : ℕ) :
    (detEqFinset n X).card = detEqCount n X := by
  rfl

/-- Negating the target determinant leaves the `2 × 2` supremum-norm matrix count unchanged. -/
theorem detSupCount_two_neg (n : ℤ) (X : ℝ) :
    detSupCount 2 (-n) X = detSupCount 2 n X := by
  rw [detSupCount_eq_card_finset, detSupCount_eq_card_finset]
  by_cases hX : X < 0
  · rw [detSupFinset_def, detSupFinset_def, ite_eq_left hX, ite_eq_left hX]
  · have hX0 : 0 ≤ X := not_lt.mp hX
    let flipRow : Matrix (Fin 2) (Fin 2) ℤ → Matrix (Fin 2) (Fin 2) ℤ := fun A ↦
      Matrix.of fun i j ↦ if i = 0 then -A i j else A i j
    have hinv : ∀ A, flipRow (flipRow A) = A := by
      intro A
      ext i j
      simp only [flipRow, of_apply]
      split_ifs <;> simp
    have hmem : ∀ {m : ℤ} {A : Matrix (Fin 2) (Fin 2) ℤ},
        A ∈ detSupFinset 2 m X → flipRow A ∈ detSupFinset 2 (-m) X := by
      intro m A hA
      rw [mem_detSupFinset_iff_of_nonneg hX0] at hA ⊢
      refine ⟨?_, ?_⟩
      · simp only [flipRow, Matrix.det_fin_two, of_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
        rw [← hA.1, Matrix.det_fin_two]
        ring
      · intro i j
        simp only [flipRow, of_apply]
        split_ifs
        · simpa [Int.cast_neg, abs_neg] using hA.2 i j
        · exact hA.2 i j
    refine Finset.card_bij (fun A _ ↦ flipRow A)
      (fun _ hA ↦ by simpa only [neg_neg] using hmem hA) ?_ ?_
    · intro A₁ _ A₂ _ hEq
      rw [← hinv A₁, ← hinv A₂, hEq]
    · intro B hB
      exact ⟨flipRow B, hmem hB, hinv B⟩

/-- Negating the target determinant leaves `Matrix.detLeqCount` unchanged. -/
theorem detLeqCount_neg (n : ℤ) (X : ℕ) :
    detLeqCount (-n) X = detLeqCount n X := by
  rw [detLeqCount_def, detLeqCount_def]
  let negAB : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦ (-p.1, -p.2.1, p.2.2.1, p.2.2.2)
  have hinv : ∀ p, negAB (negAB p) = p := fun p ↦ by simp [negAB]
  have hmem : ∀ {m : ℤ} {p : ℤ × ℤ × ℤ × ℤ},
      p ∈ detLeqFinset m X → negAB p ∈ detLeqFinset (-m) X := by
    intro m p hp
    rw [mem_detLeqFinset] at hp ⊢
    refine ⟨by simpa [negAB] using hp.1, by simpa [negAB] using hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
    simp only [negAB]
    linarith [hp.2.2.2.2]
  refine Finset.card_bij (fun p _ ↦ negAB p)
    (fun _ hp ↦ by simpa only [neg_neg] using hmem hp) ?_ ?_
  · intro p₁ _ p₂ _ hEq
    rw [← hinv p₁, ← hinv p₂, hEq]
  · intro q hq
    exact ⟨negAB q, hmem hq, hinv q⟩

/-- Negating the target determinant leaves `Matrix.detEqCount` unchanged. -/
theorem detEqCount_neg (n : ℤ) (X : ℕ) :
    detEqCount (-n) X = detEqCount n X := by
  rw [detEqCount_def, detEqCount_def]
  let negAB : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦ (-p.1, -p.2.1, p.2.2.1, p.2.2.2)
  have hinv : ∀ p, negAB (negAB p) = p := fun p ↦ by simp [negAB]
  have hmem : ∀ {m : ℤ} {p : ℤ × ℤ × ℤ × ℤ},
      p ∈ detEqFinset m X → negAB p ∈ detEqFinset (-m) X := by
    intro m p hp
    rw [mem_detEqFinset] at hp ⊢
    refine ⟨by simpa [negAB] using hp.1, by simpa [negAB] using hp.2.1, hp.2.2.1, hp.2.2.2.1, ?_⟩
    simp only [negAB]
    linarith [hp.2.2.2.2]
  refine Finset.card_bij (fun p _ ↦ negAB p)
    (fun _ hp ↦ by simpa only [neg_neg] using hmem hp) ?_ ?_
  · intro p₁ _ p₂ _ hEq
    rw [← hinv p₁, ← hinv p₂, hEq]
  · intro q hq
    exact ⟨negAB q, hmem hq, hinv q⟩

/-- Inclusion-exclusion decomposition of `Matrix.detSupCount 2 n (X : ℝ)` into tuples with
`|r| ≤ |q|`, tuples with `|q| ≤ |r|` (counted by `Matrix.detLeqCount (-n) X`), and their overlap
`|r| = |q|`. -/
theorem detSupCount_two_nat_eq_add_sub (n : ℤ) (X : ℕ) :
    detSupCount 2 n (X : ℝ) + detEqCount n X = detLeqCount n X + detLeqCount (-n) X := by
  let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let tupleSet : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (I ×ˢ I ×ˢ I ×ˢ I).filter fun p ↦ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n
  let geqSet : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (I ×ˢ I ×ˢ I ×ˢ I).filter fun p ↦
      |p.2.2.1| ≤ |p.2.2.2| ∧ p.1 * p.2.2.2 - p.2.1 * p.2.2.1 = n
  have hsup_card : detSupCount 2 n (X : ℝ) = tupleSet.card :=
    detSupCount_two_nat_eq_card_tuple n X
  have hunion : detLeqFinset n X ∪ geqSet = tupleSet := by
    ext p
    simp only [Finset.mem_union, detLeqFinset_def, geqSet, tupleSet, Finset.mem_filter]
    constructor
    · rintro (⟨hpI, _, hdet⟩ | ⟨hpI, _, hdet⟩) <;> exact ⟨hpI, hdet⟩
    · rintro ⟨hpI, hdet⟩
      rcases le_total |p.2.2.2| |p.2.2.1| with hle | hge
      · exact Or.inl ⟨hpI, hle, hdet⟩
      · exact Or.inr ⟨hpI, hge, hdet⟩
  have hinter : detLeqFinset n X ∩ geqSet = detEqFinset n X := by
    ext p
    simp only [Finset.mem_inter, detLeqFinset_def, geqSet, detEqFinset_def, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpI, hle, hdet⟩, ⟨_, hge, _⟩⟩
      exact ⟨hpI, le_antisymm hle hge, hdet⟩
    · rintro ⟨hpI, heq, hdet⟩
      exact ⟨⟨hpI, heq.le, hdet⟩, ⟨hpI, heq.ge, hdet⟩⟩
  have hgeq_card : geqSet.card = detLeqCount (-n) X := by
    rw [detLeqCount_def]
    let swapPair : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p ↦ (p.2.1, p.1, p.2.2.2, p.2.2.1)
    have hinv : ∀ p, swapPair (swapPair p) = p := fun p ↦ by simp [swapPair]
    refine Finset.card_bij (fun p _ ↦ swapPair p) ?_ ?_ ?_
    · intro p hp
      simp only [geqSet, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc, ← abs_le] at hp
      rcases hp with ⟨⟨ha, hb, _, hr⟩, hqr, hdet⟩
      rw [mem_detLeqFinset]
      refine ⟨hb, ha, hr, hqr, ?_⟩
      simp only [swapPair]
      linarith
    · intro p₁ _ p₂ _ hEq
      rw [← hinv p₁, ← hinv p₂, hEq]
    · intro p hp
      refine ⟨swapPair p, ?_, hinv p⟩
      rw [mem_detLeqFinset] at hp
      rcases hp with ⟨ha, hb, hq, hrq, hdet⟩
      simp only [geqSet, swapPair, Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc,
        ← abs_le]
      refine ⟨⟨hb, ha, hrq.trans hq, hq⟩, hrq, ?_⟩
      linarith
  have hie := Finset.card_union_add_card_inter (detLeqFinset n X) geqSet
  rw [hunion, hinter, ← hsup_card, card_detEqFinset, card_detLeqFinset, hgeq_card] at hie
  exact hie

/-- Symmetric inclusion-exclusion identity
`S(n, X) + S_{\mathrm{eq}}(n, X) = 2 S_{\mathrm{leq}}(n, X)` for `n ∈ ℤ` and `X ∈ ℕ`. -/
theorem detSupCount_two_nat_add_detEqCount (n : ℤ) (X : ℕ) :
    detSupCount 2 n (X : ℝ) + detEqCount n X = 2 * detLeqCount n X := by
  rw [detSupCount_two_nat_eq_add_sub, detLeqCount_neg, two_mul]

/-- Real-cast form `S(n, X) = 2 S_{\mathrm{leq}}(n, X) - S_{\mathrm{eq}}(n, X)` of the
inclusion-exclusion identity for `n ∈ ℤ` and `X ∈ ℕ`. -/
theorem cast_detSupCount_two_nat_eq (n : ℤ) (X : ℕ) :
    (detSupCount 2 n (X : ℝ) : ℝ) = 2 * (detLeqCount n X : ℝ) - (detEqCount n X : ℝ) := by
  have h := congr_arg (Nat.cast (R := ℝ)) (detSupCount_two_nat_add_detEqCount n X)
  push_cast at h
  linarith

/-! ### Divisor upper bound on the diagonal locus `|r| = |q|` -/

/-- For positive determinant `n > 0` and bound `X ≥ 1`, the diagonal count
`S_{\mathrm{eq}}(n, X)` is at most `12 * σ₀(n) * X`, where `σ₀(n)` (`ArithmeticFunction.sigma 0 n`)
is the number of positive divisors of `n`. -/
theorem detEqCount_le {n : ℕ} (hn : 0 < n) {X : ℕ} (hX : 1 ≤ X) :
    detEqCount (n : ℤ) X ≤ 12 * ArithmeticFunction.sigma 0 n * X := by
  rw [detEqCount_def]
  let I := Finset.Icc (-(X : ℤ)) (X : ℤ)
  let target : Finset (ℕ × Bool × Bool × ℤ) :=
    n.divisors ×ˢ (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ I
  let encode : ℤ × ℤ × ℤ × ℤ → ℕ × Bool × Bool × ℤ := fun p ↦
    (p.2.2.1.natAbs, decide (0 ≤ p.2.2.1), decide (p.2.2.2 = p.2.2.1), p.1)
  have hle_target : (detEqFinset (n : ℤ) X).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_detEqFinset] at hp
      rcases hp with ⟨ha, _, _, hrq, hdet⟩
      have hdvd_int : p.2.2.1 ∣ (n : ℤ) := by
        rcases abs_eq_abs.mp hrq with hreq | hrneg
        · refine ⟨p.1 - p.2.1, ?_⟩
          rw [← hdet, hreq]
          ring
        · refine ⟨-p.1 - p.2.1, ?_⟩
          rw [← hdet, hrneg]
          ring
      have hdvd_nat : p.2.2.1.natAbs ∣ n := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd_int
      have hdiv : p.2.2.1.natAbs ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd_nat, hn.ne'⟩
      have haI : p.1 ∈ I := Finset.mem_Icc.mpr (abs_le.mp ha)
      rw [Finset.mem_coe]
      simp only [target, encode, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hdiv, haI⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [Finset.mem_coe, mem_detEqFinset] at hp₁ hp₂
      simp only [encode, Prod.mk.injEq, decide_eq_decide] at hEq
      rcases hEq with ⟨hnatAbs, hsign, hr_iff, ha_eq⟩
      have hq_eq : p₁.2.2.1 = p₂.2.2.1 := by
        by_cases h0 : 0 ≤ p₁.2.2.1
        · have h0' : 0 ≤ p₂.2.2.1 := hsign.mp h0
          rw [← Int.natAbs_of_nonneg h0, ← Int.natAbs_of_nonneg h0', hnatAbs]
        · have h0' : ¬ 0 ≤ p₂.2.2.1 := fun h ↦ h0 (hsign.mpr h)
          have hle₁ : p₁.2.2.1 ≤ 0 := le_of_lt (not_le.mp h0)
          have hle₂ : p₂.2.2.1 ≤ 0 := le_of_lt (not_le.mp h0')
          have hn₁ := Int.ofNat_natAbs_of_nonpos hle₁
          have hn₂ := Int.ofNat_natAbs_of_nonpos hle₂
          omega
      have hr_eq : p₁.2.2.2 = p₂.2.2.2 := by
        rcases abs_eq_abs.mp hp₁.2.2.2.1 with hr₁ | hr₁
        · have hr₂ : p₂.2.2.2 = p₂.2.2.1 := hr_iff.mp hr₁
          rw [hr₁, hr₂, hq_eq]
        · by_cases h₂ : p₂.2.2.2 = p₂.2.2.1
          · have h₁ : p₁.2.2.2 = p₁.2.2.1 := hr_iff.mpr h₂
            rw [h₁, h₂, hq_eq]
          · rcases abs_eq_abs.mp hp₂.2.2.2.1 with hr₂ | hr₂
            · exact absurd hr₂ h₂
            · rw [hr₁, hr₂, hq_eq]
      have hq_ne : p₁.2.2.1 ≠ 0 := by
        intro hq0
        have hr0 : p₁.2.2.2 = 0 := by
          have hrq₁ := hp₁.2.2.2.1
          rw [hq0, abs_zero, abs_eq_zero] at hrq₁
          exact hrq₁
        have hdet₁ := hp₁.2.2.2.2
        rw [hq0, hr0] at hdet₁
        omega
      have hb_eq : p₁.2.1 = p₂.2.1 := by
        have hdet₁ := hp₁.2.2.2.2
        have hdet₂ := hp₂.2.2.2.2
        rw [← ha_eq, ← hq_eq, ← hr_eq] at hdet₂
        have hmul : (p₁.2.1 - p₂.2.1) * p₁.2.2.1 = 0 := by linarith
        rcases mul_eq_zero.mp hmul with hsub | hq0
        · linarith
        · exact absurd hq0 hq_ne
      ext
      · exact ha_eq
      · exact hb_eq
      · exact hq_eq
      · exact hr_eq
  have htarget_card : target.card = 4 * ArithmeticFunction.sigma 0 n * (2 * X + 1) := by
    simp only [target, I, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      card_Icc_neg_natCast, ← ArithmeticFunction.sigma_zero_apply]
    ring
  calc
    (detEqFinset (n : ℤ) X).card ≤ target.card := hle_target
    _ = 4 * ArithmeticFunction.sigma 0 n * (2 * X + 1) := htarget_card
    _ ≤ 4 * ArithmeticFunction.sigma 0 n * (3 * X) := by
        refine Nat.mul_le_mul_left _ ?_
        omega
    _ = 12 * ArithmeticFunction.sigma 0 n * X := by ring

end Papers.arxiv_2509_16890
