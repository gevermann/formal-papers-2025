module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "An improved lower bound
   to Erdos' problem concerning products of distances for fixed diameter", arXiv:2512.14251
   (2025-12-16), https://arxiv.org/abs/2512.14251. Original paper copyright (c) 2025 Nat
   Sothanaphan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Polynomial Discriminants, Diameter, and Regular Polygons (`arXiv:2512.14251`)

This module formalizes the foundational definitions and regular $n$-gon evaluations from
Section 1 of Nat Sothanaphan, *An improved lower bound to Erdos' problem concerning products of
distances for fixed diameter* (`arXiv:2512.14251`):

1. **Discriminant absolute value, root-set diameter, and root-family polynomials**:
   `polyDiscrAbs`, `polyRootDiam`, `rootFamilyPoly`, diameter characterization via pairwise
   distances, the root-difference product formulas (`polyDiscrAbs_rootFamilyPoly_eq_prod_Ioi`,
   `polyDiscrAbs_rootFamilyPoly_eq_prod_erase`, `polyDiscrAbs_eq_prod_erase_of_isRootEnumeration`),
   and the uniform bound `polyDiscrAbs f ≤ 2 ^ (n * (n - 1))` when `polyRootDiam f = 2`.
2. **Maximum discriminant `Δ_max(n)`**: `deltaMaxSet` and `deltaMax`, boundedness above,
   nonemptiness for `2 ≤ n`, nonnegativity, and `polyDiscrAbs_le_deltaMax`.
3. **Regular $n$-gons**: the unit-circle vertices `regVertex` (realizing `X ^ n - 1` for `n ≥ 1`),
   the even diameter-$2$ configuration (`polyRootDiam_regVertex_even`,
   `polyDiscrAbs_regVertex_even`), and the scaled odd diameter-$2$ configuration `oddRegVertex`
   (`polyRootDiam_oddRegVertex`, `polyDiscrAbs_oddRegVertex`, `tendsto_polyDiscrAbs_oddRegVertex`).

## Main declarations

* `polyDiscrAbs`, `polyRootDiam`, `rootFamilyPoly`, `polyRootDiam_rootFamilyPoly_le_iff`,
  `polyRootDiam_rootFamilyPoly_eq_iff`.
* `polyDiscrAbs_rootFamilyPoly_eq_prod_Ioi`, `polyDiscrAbs_rootFamilyPoly_eq_prod_erase`,
  `polyDiscrAbs_eq_prod_erase_of_isRootEnumeration`, `polyDiscrAbs_le_of_polyRootDiam_eq_two`.
* `deltaMaxSet`, `deltaMax`, `bddAbove_deltaMaxSet`, `nonempty_deltaMaxSet`, `deltaMax_nonneg`,
  `polyDiscrAbs_le_deltaMax`.
* `regVertex`, `rootFamilyPoly_regVertex_eq`, `polyRootDiam_regVertex_even`,
  `polyDiscrAbs_regVertex_even`.
* `oddRegVertex`, `polyRootDiam_oddRegVertex`, `polyDiscrAbs_oddRegVertex`,
  `tendsto_polyDiscrAbs_oddRegVertex`.

## Source correspondence

* `main.tex`, Section 1 (Introduction, lines 28–58).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial Topology

namespace Papers.arxiv_2512_14251

section PolynomialCarriers

/-- The absolute value of the discriminant of a complex polynomial `f : ℂ[X]`. -/
noncomputable def polyDiscrAbs (f : ℂ[X]) : ℝ := ‖f.discr‖

lemma polyDiscrAbs_def (f : ℂ[X]) : polyDiscrAbs f = ‖f.discr‖ := rfl

@[simp]
lemma polyDiscrAbs_nonneg (f : ℂ[X]) : 0 ≤ polyDiscrAbs f := norm_nonneg _

/-- The Euclidean diameter of the root set of a complex polynomial `f : ℂ[X]`. -/
noncomputable def polyRootDiam (f : ℂ[X]) : ℝ := Metric.diam (f.rootSet ℂ)

lemma polyRootDiam_def (f : ℂ[X]) : polyRootDiam f = Metric.diam (f.rootSet ℂ) := rfl

@[simp]
lemma polyRootDiam_nonneg (f : ℂ[X]) : 0 ≤ polyRootDiam f := Metric.diam_nonneg

/-- The monic complex polynomial `∏ i, (X - C (z i))` with root family `z : Fin n → ℂ`. -/
noncomputable def rootFamilyPoly {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i))

lemma rootFamilyPoly_def {n : ℕ} (z : Fin n → ℂ) :
    rootFamilyPoly z = ∏ i : Fin n, (Polynomial.X - Polynomial.C (z i)) := rfl

@[simp]
lemma monic_rootFamilyPoly {n : ℕ} (z : Fin n → ℂ) : (rootFamilyPoly z).Monic :=
  Polynomial.monic_prod_X_sub_C z Finset.univ

@[simp, grind =]
lemma natDegree_rootFamilyPoly {n : ℕ} (z : Fin n → ℂ) : (rootFamilyPoly z).natDegree = n := by
  simp [rootFamilyPoly_def]

@[simp, grind =]
lemma rootSet_rootFamilyPoly {n : ℕ} (z : Fin n → ℂ) :
    (rootFamilyPoly z).rootSet ℂ = Set.range z := by
  ext a
  rw [Polynomial.mem_rootSet_of_ne (monic_rootFamilyPoly z).ne_zero, rootFamilyPoly_def,
    map_prod]
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply, Set.mem_range]
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))

@[simp, grind =]
lemma polyRootDiam_rootFamilyPoly {n : ℕ} (z : Fin n → ℂ) :
    polyRootDiam (rootFamilyPoly z) = Metric.diam (Set.range z) := by
  rw [polyRootDiam_def, rootSet_rootFamilyPoly]

/-- For any `d ≥ 0`, the root-set diameter of `rootFamilyPoly z` is at most `d` if and only if
every pair of points in `z` is at distance at most `d`. -/
theorem polyRootDiam_rootFamilyPoly_le_iff {n : ℕ} (z : Fin n → ℂ) {d : ℝ} (hd : 0 ≤ d) :
    polyRootDiam (rootFamilyPoly z) ≤ d ↔ ∀ i j, ‖z i - z j‖ ≤ d := by
  rw [polyRootDiam_rootFamilyPoly]
  constructor
  · intro h i j
    rw [← Complex.dist_eq]
    exact (Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded
      (Set.mem_range_self i) (Set.mem_range_self j)).trans h
  · intro h
    refine Metric.diam_le_of_forall_dist_le hd ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [Complex.dist_eq]
    exact h i j

/-- For `0 < n`, the root-set diameter of `rootFamilyPoly z` equals `d` if and only if all
pairwise distances are at most `d` and some pair achieves distance `d`. -/
theorem polyRootDiam_rootFamilyPoly_eq_iff {n : ℕ} (z : Fin n → ℂ) (hn : 0 < n) {d : ℝ} :
    polyRootDiam (rootFamilyPoly z) = d ↔
      (∀ i j, ‖z i - z j‖ ≤ d) ∧ ∃ i j, ‖z i - z j‖ = d := by
  constructor
  · intro h
    have hd : 0 ≤ d := h ▸ polyRootDiam_nonneg _
    have hle : ∀ i j, ‖z i - z j‖ ≤ d := (polyRootDiam_rootFamilyPoly_le_iff z hd).mp h.le
    let f : Fin n × Fin n → ℝ := fun p ↦ ‖z p.1 - z p.2‖
    have hs : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup' hs f
    have hM_le : Finset.univ.sup' hs f ≤ d := Finset.sup'_le hs f fun p _ ↦ hle p.1 p.2
    have hM_nonneg : 0 ≤ Finset.univ.sup' hs f :=
      (norm_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ (⟨0, hn⟩, ⟨0, hn⟩)))
    have hd_le_M : d ≤ Finset.univ.sup' hs f := by
      rw [← h]
      exact (polyRootDiam_rootFamilyPoly_le_iff z hM_nonneg).mpr fun a b ↦
        Finset.le_sup' f (Finset.mem_univ (a, b))
    exact ⟨hle, i, j, hij.symm.trans (le_antisymm hM_le hd_le_M)⟩
  · rintro ⟨hle, i, j, hij⟩
    have hd : 0 ≤ d := hij ▸ norm_nonneg _
    refine le_antisymm ((polyRootDiam_rootFamilyPoly_le_iff z hd).mpr hle) ?_
    rw [polyRootDiam_rootFamilyPoly, ← hij, ← Complex.dist_eq]
    exact Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded
      (Set.mem_range_self i) (Set.mem_range_self j)

end PolynomialCarriers

section DiscriminantFormulas

/-- The discriminant absolute value of `rootFamilyPoly z` equals the square of the product of
pairwise distances over ordered index pairs `i < j`. -/
theorem polyDiscrAbs_rootFamilyPoly_eq_prod_Ioi {n : ℕ} (z : Fin n → ℂ) :
    polyDiscrAbs (rootFamilyPoly z) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖) ^ 2 := by
  rw [polyDiscrAbs_def, rootFamilyPoly_def, Polynomial.discr_prod_X_sub_C_eq_sq, norm_pow,
    norm_prod]
  refine congrArg (· ^ 2) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [norm_prod]

/-- The discriminant absolute value of `rootFamilyPoly z` equals the product of all off-diagonal
pairwise distances `‖z i - z j‖` for `i ≠ j`. -/
theorem polyDiscrAbs_rootFamilyPoly_eq_prod_erase {n : ℕ} (z : Fin n → ℂ) :
    polyDiscrAbs (rootFamilyPoly z) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by
  rw [polyDiscrAbs_rootFamilyPoly_eq_prod_Ioi, sq]
  have hrev : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ norm_sub_rev _ _
  conv_lhs => lhs; rw [hrev]
  rw [← Finset.prod_mul_distrib]
  have hmul :
      (∏ i : Fin n, (∏ j ∈ Finset.Ioi i, ‖z j - z i‖) * (∏ j ∈ Finset.Ioi i, ‖z i - z j‖)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z j - z i‖ * ‖z i - z j‖ :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib.symm
  rw [hmul, Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j ↦ ‖z i - z j‖)]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr ?_ fun j _ ↦ norm_sub_rev _ _
  rw [Finset.compl_singleton]

/-- Scaling all roots of `rootFamilyPoly z` by `c : ℂ` scales its discriminant absolute value by
`‖c‖ ^ (n * (n - 1))`. -/
lemma polyDiscrAbs_rootFamilyPoly_mul {n : ℕ} (c : ℂ) (z : Fin n → ℂ) :
    polyDiscrAbs (rootFamilyPoly (fun j ↦ c * z j)) =
      ‖c‖ ^ (n * (n - 1)) * polyDiscrAbs (rootFamilyPoly z) := by
  rw [polyDiscrAbs_rootFamilyPoly_eq_prod_erase, polyDiscrAbs_rootFamilyPoly_eq_prod_erase]
  have hterm : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      ‖c * z i - c * z j‖ = ‖c‖ * ‖z i - z j‖ := fun i j _ ↦ by
    rw [← mul_sub, norm_mul]
  calc
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖c * z i - c * z j‖
        = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (‖c‖ * ‖z i - z j‖) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hterm i)
    _ = ∏ i : Fin n, (‖c‖ ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    _ = ‖c‖ ^ (n * (n - 1)) * ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul]
          ring

/-- A monic complex polynomial with a degree-`n` root enumeration `z : Fin n → ℂ` equals
`rootFamilyPoly z`. -/
lemma eq_rootFamilyPoly_of_isRootEnumeration {n : ℕ} {f : ℂ[X]} (hf : f.Monic)
    {z : Fin n → ℂ} (hz : f.IsRootEnumeration z) : f = rootFamilyPoly z := by
  have hdeg : (f.map (algebraMap ℂ ℂ)).natDegree ≤ Fintype.card (Fin n) := by
    have hroots : f.roots.card = n := by simpa using hz.card_roots
    rw [Algebra.algebraMap_self, Polynomial.map_id,
      (IsAlgClosed.splits f).natDegree_eq_card_roots, hroots, Fintype.card_fin]
  have hfac := hz.eq_C_mul_prod_X_sub_C hdeg
  simpa [hf.leadingCoeff, rootFamilyPoly_def] using hfac

/-- For any monic complex polynomial `f` and root enumeration `z : Fin n → ℂ`, `polyDiscrAbs f` is
the product of off-diagonal pairwise distances `‖z i - z j‖`. -/
theorem polyDiscrAbs_eq_prod_erase_of_isRootEnumeration {n : ℕ} {f : ℂ[X]} (hf : f.Monic)
    {z : Fin n → ℂ} (hz : f.IsRootEnumeration z) :
    polyDiscrAbs f = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by
  rw [eq_rootFamilyPoly_of_isRootEnumeration hf hz, polyDiscrAbs_rootFamilyPoly_eq_prod_erase]

/-- Any monic complex polynomial `f` of degree `n` whose root set has diameter `2` satisfies
`polyDiscrAbs f ≤ 2 ^ (n * (n - 1))`. -/
theorem polyDiscrAbs_le_of_polyRootDiam_eq_two {n : ℕ} {f : ℂ[X]} (hf : f.Monic)
    (hdeg : f.natDegree = n) (hdiam : polyRootDiam f = 2) :
    polyDiscrAbs f ≤ (2 : ℝ) ^ (n * (n - 1)) := by
  subst hdeg
  have hsplit : (f.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : (f.map (algebraMap ℂ ℂ)).natDegree = Fintype.card (Fin f.natDegree) := by
    simp
  obtain ⟨z, hz⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hcard).mpr hsplit
  have hf_eq : f = rootFamilyPoly z := eq_rootFamilyPoly_of_isRootEnumeration hf hz
  have hle : ∀ i j, ‖z i - z j‖ ≤ 2 :=
    (polyRootDiam_rootFamilyPoly_le_iff z (by norm_num)).mp (hf_eq ▸ hdiam).le
  rw [polyDiscrAbs_eq_prod_erase_of_isRootEnumeration hf hz]
  calc
    ∏ i : Fin f.natDegree, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖
        ≤ ∏ i : Fin f.natDegree, ∏ _j ∈ Finset.univ.erase i, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦ norm_nonneg _)
            fun i _ ↦ Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hle i j
    _ = ∏ i : Fin f.natDegree, (2 : ℝ) ^ (f.natDegree - 1) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    _ = (2 : ℝ) ^ (f.natDegree * (f.natDegree - 1)) := by
          rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]

end DiscriminantFormulas

section DeltaMax

/-- The set of discriminant absolute values `|discr f|` of monic degree-`n` polynomials
`f : ℂ[X]` whose root set has diameter `2`. -/
def deltaMaxSet (n : ℕ) : Set ℝ :=
  {d : ℝ | ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧ polyRootDiam f = 2 ∧ polyDiscrAbs f = d}

lemma deltaMaxSet_def (n : ℕ) :
    deltaMaxSet n =
      {d : ℝ | ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧ polyRootDiam f = 2 ∧ polyDiscrAbs f = d} :=
  rfl

/-- The extremal discriminant `Δ_max(n)` over monic degree-`n` complex polynomials with root
diameter `2`. -/
noncomputable def deltaMax (n : ℕ) : ℝ := sSup (deltaMaxSet n)

lemma deltaMax_def (n : ℕ) :
    deltaMax n =
      sSup
        {d : ℝ | ∃ f : ℂ[X], f.Monic ∧ f.natDegree = n ∧ polyRootDiam f = 2 ∧ polyDiscrAbs f = d} :=
  rfl

/-- For every `n`, `deltaMaxSet n` is bounded above by `2 ^ (n * (n - 1))`. -/
theorem bddAbove_deltaMaxSet (n : ℕ) : BddAbove (deltaMaxSet n) := by
  refine ⟨(2 : ℝ) ^ (n * (n - 1)), ?_⟩
  intro d hd
  rw [deltaMaxSet_def] at hd
  obtain ⟨f, hf, hdeg, hdiam, rfl⟩ := hd
  exact polyDiscrAbs_le_of_polyRootDiam_eq_two hf hdeg hdiam

/-- For `n ≥ 2`, `deltaMaxSet n` is nonempty. -/
theorem nonempty_deltaMaxSet {n : ℕ} (hn : 2 ≤ n) : (deltaMaxSet n).Nonempty := by
  let z : Fin n → ℂ := fun i ↦ if (i : ℕ) = 1 then 2 else 0
  have hdiam : polyRootDiam (rootFamilyPoly z) = 2 := by
    refine (polyRootDiam_rootFamilyPoly_eq_iff z (by omega)).mpr ⟨?_, ?_⟩
    · intro i j
      dsimp only [z]
      split_ifs <;> norm_num
    · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ?_⟩
      simp [z]
  exact ⟨polyDiscrAbs (rootFamilyPoly z), rootFamilyPoly z,
    monic_rootFamilyPoly z, natDegree_rootFamilyPoly z, hdiam, rfl⟩

/-- `deltaMax n` is nonnegative for every `n : ℕ`. -/
@[simp]
theorem deltaMax_nonneg (n : ℕ) : 0 ≤ deltaMax n := by
  rw [deltaMax_def]
  refine Real.sSup_nonneg ?_
  rintro d ⟨f, -, -, -, rfl⟩
  exact polyDiscrAbs_nonneg f

/-- Any monic degree-`n` complex polynomial `f` with root-set diameter `2` satisfies
`polyDiscrAbs f ≤ deltaMax n`. -/
theorem polyDiscrAbs_le_deltaMax {n : ℕ} {f : ℂ[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (hdiam : polyRootDiam f = 2) : polyDiscrAbs f ≤ deltaMax n :=
  le_csSup (bddAbove_deltaMaxSet n) ⟨f, hf, hdeg, hdiam, rfl⟩

end DeltaMax

section RegularPolygon

/-- The `j`-th vertex `exp (2π i j / n)` of the regular `n`-gon on the unit circle. -/
noncomputable def regVertex (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n)

lemma regVertex_def (n : ℕ) (j : Fin n) :
    regVertex n j = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) := rfl

private lemma regVertex_arg_eq (n : ℕ) (j : Fin n) :
    2 * Real.pi * Complex.I * (j : ℕ) / n =
      Complex.I * (((2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ)) := by
  push_cast
  ring

@[simp]
lemma norm_regVertex (n : ℕ) (j : Fin n) : ‖regVertex n j‖ = 1 := by
  rw [regVertex_def, regVertex_arg_eq]
  exact Complex.norm_exp_I_mul_ofReal _

@[simp]
lemma regVertex_ne_zero (n : ℕ) (j : Fin n) : regVertex n j ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
lemma regVertex_pow_eq_one (n : ℕ) (j : Fin n) : regVertex n j ^ n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  rw [regVertex_def, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (j : ℕ) / n) =
      (j : ℕ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn]
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I (j : ℕ)

/-- The regular `n`-gon vertices `regVertex n : Fin n → ℂ` are pairwise distinct. -/
lemma regVertex_injective (n : ℕ) : Function.Injective (regVertex n) := by
  intro i j hij
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  rw [regVertex_def, regVertex_def, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨k, hk⟩ := hij
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (2 * Real.pi * Complex.I : ℂ) * ((i : ℂ) / n) =
      (2 * Real.pi * Complex.I : ℂ) * ((j : ℂ) / n + k) := by
    calc
      (2 * Real.pi * Complex.I : ℂ) * ((i : ℂ) / n)
          = 2 * Real.pi * Complex.I * (i : ℕ) / n := by ring
      _ = 2 * Real.pi * Complex.I * (j : ℕ) / n + k * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I : ℂ) * ((j : ℂ) / n + k) := by ring
  have h2 := mul_left_cancel₀ hpi h1
  have h3 : ((i : ℂ) - (j : ℂ)) = (k : ℂ) * n := by
    calc
      (i : ℂ) - (j : ℂ) = n * ((i : ℂ) / n - (j : ℂ) / n) := by field_simp [hn]
      _ = n * (k : ℂ) := by rw [h2]; ring
      _ = (k : ℂ) * n := by ring
  have h4 : ((i : ℤ) - (j : ℤ) : ℤ) = k * (n : ℤ) := by
    exact_mod_cast h3
  have hk0 : k = 0 := by
    have hi : (i : ℤ) < n := Int.ofNat_lt.mpr i.isLt
    have hj : (j : ℤ) < n := Int.ofNat_lt.mpr j.isLt
    nlinarith
  subst hk0
  ext
  omega

/-- For `n ≥ 1`, `rootFamilyPoly (regVertex n)` equals `X ^ n - 1`. -/
theorem rootFamilyPoly_regVertex_eq {n : ℕ} (hn : 1 ≤ n) :
    rootFamilyPoly (regVertex n) = Polynomial.X ^ n - 1 := by
  have hmon : (Polynomial.X ^ n - 1 : ℂ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hnodup : (Finset.univ.val.map (regVertex n)).Nodup :=
    Finset.univ.nodup.map (regVertex_injective n)
  have hsub : ∀ a ∈ Finset.univ.val.map (regVertex n), a ∈ (Polynomial.X ^ n - 1 : ℂ[X]).roots := by
    intro a ha
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp ha
    rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, regVertex_pow_eq_one, sub_self]
  have hle : Finset.univ.val.map (regVertex n) ≤ (Polynomial.X ^ n - 1 : ℂ[X]).roots :=
    Multiset.le_iff_count.mpr fun a ↦ by
      by_cases ha : a ∈ Finset.univ.val.map (regVertex n)
      · rw [Multiset.count_eq_one_of_mem hnodup ha]
        exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (hsub a ha))
      · rw [Multiset.count_eq_zero_of_notMem ha]
        exact Nat.zero_le _
  have hcard : (Polynomial.X ^ n - 1 : ℂ[X]).roots.card ≤
      (Finset.univ.val.map (regVertex n)).card := by
    have hdeg : (Polynomial.X ^ n - 1 : ℂ[X]).natDegree = n := by
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.card_roots' (Polynomial.X ^ n - 1 : ℂ[X])).trans_eq hdeg
  have hroots : (Polynomial.X ^ n - 1 : ℂ[X]).roots = Finset.univ.val.map (regVertex n) :=
    (Multiset.eq_of_le_of_card_le hle hcard).symm
  have henum : (Polynomial.X ^ n - 1 : ℂ[X]).IsRootEnumeration (regVertex n) := by
    rw [Polynomial.isRootEnumeration_iff, Algebra.algebraMap_self, Polynomial.map_id, hroots]
  exact (eq_rootFamilyPoly_of_isRootEnumeration hmon henum).symm

/-- For `n ≥ 1`, the discriminant absolute value of the regular `n`-gon on the unit circle is
`n ^ n`. -/
theorem polyDiscrAbs_regVertex {n : ℕ} (hn : 1 ≤ n) :
    polyDiscrAbs (rootFamilyPoly (regVertex n)) = (n : ℝ) ^ n := by
  rw [polyDiscrAbs_def, rootFamilyPoly_regVertex_eq hn, ← Polynomial.C_1,
    Polynomial.discr_X_pow_sub_C]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one,
    Complex.norm_natCast]

/-- Distance formula between two vertices of the regular `n`-gon on the unit circle. -/
lemma norm_regVertex_sub (n : ℕ) (i j : Fin n) :
    ‖regVertex n i - regVertex n j‖ = 2 * |Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / n)| := by
  rw [regVertex_def, regVertex_def, regVertex_arg_eq, regVertex_arg_eq]
  set α : ℝ := 2 * Real.pi * (i : ℕ) / n
  set β : ℝ := 2 * Real.pi * (j : ℕ) / n
  have hfac : Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β) =
      Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  congr 3
  dsimp only [α, β]
  ring

/-- For `m ≥ 1`, the regular `2 * m`-gon on the unit circle has diameter `2`. -/
theorem polyRootDiam_regVertex_even {m : ℕ} (hm : 1 ≤ m) :
    polyRootDiam (rootFamilyPoly (regVertex (2 * m))) = 2 := by
  refine (polyRootDiam_rootFamilyPoly_eq_iff (regVertex (2 * m)) (by omega)).mpr ⟨?_, ?_⟩
  · intro i j
    calc
      ‖regVertex (2 * m) i - regVertex (2 * m) j‖
          ≤ ‖regVertex (2 * m) i‖ + ‖regVertex (2 * m) j‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_regVertex]
      _ = 2 := by norm_num
  · refine ⟨⟨0, by omega⟩, ⟨m, by omega⟩, ?_⟩
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : regVertex (2 * m) ⟨0, by omega⟩ = 1 := by
      simp [regVertex_def]
    have hm_val : regVertex (2 * m) ⟨m, by omega⟩ = -1 := by
      rw [regVertex_def]
      have harg : 2 * Real.pi * Complex.I * ((⟨m, by omega⟩ : Fin (2 * m)) : ℕ) / ↑(2 * m) =
          Real.pi * Complex.I := by
        push_cast
        field_simp [hm0]
      rw [harg, Complex.exp_pi_mul_I]
    rw [h0, hm_val]
    norm_num

/-- For `m ≥ 1`, the regular `2 * m`-gon on the unit circle has discriminant `(2 * m) ^ (2 * m)`.
-/
theorem polyDiscrAbs_regVertex_even {m : ℕ} (hm : 1 ≤ m) :
    polyDiscrAbs (rootFamilyPoly (regVertex (2 * m))) = ((2 * m : ℕ) : ℝ) ^ (2 * m) :=
  polyDiscrAbs_regVertex (by omega)

/-- The `j`-th vertex of the regular `n`-gon scaled to have diameter `2` for odd `n ≥ 3`. -/
noncomputable def oddRegVertex (n : ℕ) (j : Fin n) : ℂ :=
  ((1 / Real.cos (Real.pi / (2 * n)) : ℝ) : ℂ) * regVertex n j

lemma oddRegVertex_def (n : ℕ) (j : Fin n) :
    oddRegVertex n j = ((1 / Real.cos (Real.pi / (2 * n)) : ℝ) : ℂ) * regVertex n j := rfl

private lemma cos_pi_div_two_mul_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.cos (Real.pi / (2 * n)) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have hpi := Real.pi_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith [div_pos hpi (by positivity : (0 : ℝ) < 2 * n)]
  · have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith

private lemma sin_pi_mul_div_odd_le (k m : ℕ) (hm : m < 2 * k + 1) :
    Real.sin (Real.pi * (m : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ≤
      Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) := by
  have hsub_eq : Real.pi / 2 - Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)) =
      Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [← Real.sin_pi_div_two_sub, hsub_eq]
  have hpi_half : Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hk_le : 2 * (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    nlinarith [Real.pi_pos]
  by_cases hm_half : m ≤ k
  · have h_nn : -(Real.pi / 2) ≤ Real.pi * (m : ℝ) / ((2 * k + 1 : ℕ) : ℝ) :=
      le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (by positivity)
    have hk_nn : -(Real.pi / 2) ≤ Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) :=
      le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (by positivity)
    refine Real.strictMonoOn_sin.monotoneOn ⟨h_nn, ?_⟩ ⟨hk_nn, hpi_half⟩ ?_
    · exact le_trans (by gcongr) hpi_half
    · gcongr
  · rw [← Real.sin_pi_sub]
    have hrem : Real.pi - Real.pi * (m : ℝ) / ((2 * k + 1 : ℕ) : ℝ) =
        Real.pi * ((2 * k + 1 - m : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm.le]
      push_cast
      field_simp
    rw [hrem]
    have hm_le_k : (2 * k + 1 - m : ℕ) ≤ k := by omega
    have h_nn : -(Real.pi / 2) ≤
        Real.pi * ((2 * k + 1 - m : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) :=
      le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (by positivity)
    have hk_nn : -(Real.pi / 2) ≤ Real.pi * (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) :=
      le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (by positivity)
    refine Real.strictMonoOn_sin.monotoneOn ⟨h_nn, ?_⟩ ⟨hk_nn, hpi_half⟩ ?_
    · exact le_trans (by gcongr) hpi_half
    · gcongr

private lemma abs_sin_pi_sub_div_odd_le (k : ℕ) (i j : Fin (2 * k + 1)) :
    |Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / ((2 * k + 1 : ℕ) : ℝ))| ≤
      Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) := by
  rcases le_total (j : ℕ) (i : ℕ) with hij | hij
  · have hdiff : (i : ℝ) - (j : ℝ) = (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hij]
    have hm : (i : ℕ) - (j : ℕ) < 2 * k + 1 := by omega
    have h_nn : 0 ≤ Real.pi * (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      positivity
    have h_le : Real.pi * (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (((i : ℕ) - (j : ℕ) : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hm.le
      nlinarith [Real.pi_pos]
    rw [hdiff, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h_nn h_le)]
    exact sin_pi_mul_div_odd_le k ((i : ℕ) - (j : ℕ)) hm
  · have hdiff : (i : ℝ) - (j : ℝ) = -(((j : ℕ) - (i : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hij]
      ring
    have hm : (j : ℕ) - (i : ℕ) < 2 * k + 1 := by omega
    have h_nn : 0 ≤ Real.pi * (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      positivity
    have h_le : Real.pi * (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hm.le
      nlinarith [Real.pi_pos]
    rw [hdiff, mul_neg, neg_div, Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h_nn h_le)]
    exact sin_pi_mul_div_odd_le k ((j : ℕ) - (i : ℕ)) hm

/-- For odd `n ≥ 3`, the scaled regular `n`-gon `oddRegVertex n` has diameter `2`. -/
theorem polyRootDiam_oddRegVertex {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    polyRootDiam (rootFamilyPoly (oddRegVertex n)) = 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ))) :=
    cos_pi_div_two_mul_pos (by omega)
  have hscale_eq : ∀ i j : Fin (2 * k + 1),
      ‖oddRegVertex (2 * k + 1) i - oddRegVertex (2 * k + 1) j‖ =
        (1 / Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)))) *
          ‖regVertex (2 * k + 1) i - regVertex (2 * k + 1) j‖ := fun i j ↦ by
    rw [oddRegVertex_def, oddRegVertex_def, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr hcos_pos.le)]
  refine (polyRootDiam_rootFamilyPoly_eq_iff (oddRegVertex (2 * k + 1)) (by omega)).mpr ⟨?_, ?_⟩
  · intro i j
    rw [hscale_eq, norm_regVertex_sub]
    have hsin_le := abs_sin_pi_sub_div_odd_le k i j
    calc
      (1 / Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)))) *
          (2 * |Real.sin (Real.pi * ((i : ℝ) - (j : ℝ)) / ((2 * k + 1 : ℕ) : ℝ))|)
          ≤ (1 / Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)))) *
              (2 * Real.cos (Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)))) := by
            gcongr
      _ = 2 := by field_simp [hcos_pos.ne']
  · refine ⟨⟨k, by omega⟩, ⟨0, by omega⟩, ?_⟩
    rw [hscale_eq, norm_regVertex_sub]
    have hangle :
        Real.pi * (((⟨k, by omega⟩ : Fin (2 * k + 1)) : ℝ) -
          ((⟨0, by omega⟩ : Fin (2 * k + 1)) : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) =
          Real.pi / 2 - Real.pi / (2 * ((2 * k + 1 : ℕ) : ℝ)) := by
      simp only [Nat.cast_zero, sub_zero]
      push_cast
      field_simp
      ring
    rw [hangle, Real.sin_pi_div_two_sub, abs_of_pos hcos_pos]
    field_simp [hcos_pos.ne']

/-- For `n ≥ 2`, the discriminant absolute value of the scaled regular `n`-gon `oddRegVertex n`
is `cos (π / (2 * n)) ^ (-(n * (n - 1) : ℤ)) * n ^ n`. -/
theorem polyDiscrAbs_oddRegVertex {n : ℕ} (hn : 2 ≤ n) :
    polyDiscrAbs (rootFamilyPoly (oddRegVertex n)) =
      (Real.cos (Real.pi / (2 * n))) ^ (-(n * (n - 1) : ℤ)) * (n : ℝ) ^ n := by
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * n)) := cos_pi_div_two_mul_pos hn
  have hdef :
      oddRegVertex n = fun j ↦
        ((1 / Real.cos (Real.pi / (2 * n)) : ℝ) : ℂ) * regVertex n j :=
    rfl
  have hexp : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hdef, polyDiscrAbs_rootFamilyPoly_mul, polyDiscrAbs_regVertex (by omega),
    Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hcos_pos.le),
    one_div, zpow_neg, inv_pow, ← zpow_natCast, hexp]

/-- As `k → ∞` (with `n = 2 * k + 3`), the normalized discriminant `Δ / n ^ n` of the scaled
regular `n`-gon converges to `exp (π ^ 2 / 8)`. -/
theorem tendsto_polyDiscrAbs_oddRegVertex :
    Filter.Tendsto
      (fun k : ℕ ↦
        polyDiscrAbs (rootFamilyPoly (oddRegVertex (2 * k + 3))) /
          ((2 * k + 3 : ℕ) : ℝ) ^ (2 * k + 3))
      Filter.atTop (𝓝 (Real.exp (Real.pi ^ 2 / 8))) := by
  have h_eq :
      (fun k : ℕ ↦
        polyDiscrAbs (rootFamilyPoly (oddRegVertex (2 * k + 3))) /
          ((2 * k + 3 : ℕ) : ℝ) ^ (2 * k + 3)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦
        (Real.cos (Real.pi / (2 * ((2 * k + 3 : ℕ) : ℝ)))) ^
          (-((((2 * k + 3) * (2 * k + 2) : ℕ) : ℤ)))) := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    dsimp only
    rw [polyDiscrAbs_oddRegVertex (by omega)]
    have hpos : (0 : ℝ) < ((2 * k + 3 : ℕ) : ℝ) ^ (2 * k + 3) := by positivity
    rw [mul_div_cancel_right₀ _ hpos.ne']
    congr 2
    rw [Nat.cast_mul]
    push_cast
    ring
  have hexp_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ -(((n * (n - 1) : ℕ) : ℝ)) * Real.log (Real.cos (Real.pi / (2 * n))))
        Filter.atTop (𝓝 (Real.pi ^ 2 / 8)) := by
    have h_cos_bound : ∀ x : ℝ, 0 ≤ x → x < 1 →
        |Real.log (Real.cos x) + x ^ 2 / 2| ≤ x ^ 4 := by
      intro x hx0 hx1
      have hx_pi : x < Real.pi / 2 := lt_of_lt_of_le hx1 (by linarith [Real.two_le_pi])
      have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_pi⟩
      have hcos_le1 : Real.cos x ≤ 1 := Real.cos_le_one x
      have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
      have hsin_ge : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) :=
        Real.sin_ge_sub_cube (by positivity)
      have hsin_lhs_nn : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by nlinarith [sq_nonneg x]
      have hsin_sq_ge : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
        pow_le_pow_left₀ hsin_lhs_nn hsin_ge 2
      have h1sub_cos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
        rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
        ring
      have h1sub_cos_ge : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
        rw [h1sub_cos]
        have hpol : x ^ 2 / 2 - x ^ 4 / 24 ≤ 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2 := by
          have : 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2 - (x ^ 2 / 2 - x ^ 4 / 24) =
              x ^ 6 / 1152 := by ring
          linarith [show (0 : ℝ) ≤ x ^ 6 / 1152 by positivity]
        linarith
      let t : ℝ := 1 - Real.cos x
      have ht0 : 0 ≤ t := sub_nonneg.mpr hcos_le1
      have ht_le : t ≤ x ^ 2 / 2 := by dsimp only [t]; linarith
      have ht_lt1 : |t| < 1 := by
        rw [abs_of_nonneg ht0]
        nlinarith [sq_nonneg x]
      have hlog_err := Real.abs_log_sub_add_sum_range_le ht_lt1 1
      simp only [Finset.sum_range_one, zero_add, Nat.cast_zero, pow_one, div_one] at hlog_err
      have h_t_eq : 1 - t = Real.cos x := by dsimp only [t]; ring
      rw [h_t_eq, abs_of_nonneg ht0] at hlog_err
      have h1mt : 1 / 2 ≤ 1 - t := by nlinarith [sq_nonneg x]
      have h_err1 : |t + Real.log (Real.cos x)| ≤ 2 * (x ^ 2 / 2) ^ 2 := by
        refine hlog_err.trans ?_
        calc
          t ^ 2 / (1 - t) ≤ t ^ 2 / (1 / 2) := by gcongr
          _ = 2 * t ^ 2 := by ring
          _ ≤ 2 * (x ^ 2 / 2) ^ 2 := by gcongr
      have h_err2 : |t - x ^ 2 / 2| ≤ x ^ 4 / 24 := by
        rw [abs_le]
        constructor <;> dsimp only [t] <;> linarith
      have htri : |Real.log (Real.cos x) + x ^ 2 / 2| ≤
          |t + Real.log (Real.cos x)| + |t - x ^ 2 / 2| := by
        calc
          |Real.log (Real.cos x) + x ^ 2 / 2|
              = |(t + Real.log (Real.cos x)) - (t - x ^ 2 / 2)| := by ring_nf
          _ ≤ |t + Real.log (Real.cos x)| + |t - x ^ 2 / 2| := abs_sub _ _
      calc
        |Real.log (Real.cos x) + x ^ 2 / 2|
            ≤ 2 * (x ^ 2 / 2) ^ 2 + x ^ 4 / 24 := htri.trans (add_le_add h_err1 h_err2)
        _ ≤ x ^ 4 := by
          have : x ^ 4 - (2 * (x ^ 2 / 2) ^ 2 + x ^ 4 / 24) = 11 / 24 * x ^ 4 := by ring
          linarith [show (0 : ℝ) ≤ 11 / 24 * x ^ 4 by positivity]
    have h_main :
        Filter.Tendsto
          (fun n : ℕ ↦ ((n * (n - 1) : ℕ) : ℝ) * ((Real.pi / (2 * n)) ^ 2 / 2))
          Filter.atTop (𝓝 (Real.pi ^ 2 / 8)) := by
      have h_ev :
          (fun n : ℕ ↦ ((n * (n - 1) : ℕ) : ℝ) * ((Real.pi / (2 * n)) ^ 2 / 2)) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (Real.pi ^ 2 / 8)) := by
        refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        dsimp only
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
        field_simp [hn_pos.ne']
        ring
      have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * (Real.pi ^ 2 / 8))
          Filter.atTop (𝓝 ((1 - 0) * (Real.pi ^ 2 / 8))) := by
        refine Filter.Tendsto.mul_const _ ?_
        exact tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using hlim.congr' h_ev.symm
    have h_err_zero :
        Filter.Tendsto
          (fun n : ℕ ↦
            -(((n * (n - 1) : ℕ) : ℝ)) * Real.log (Real.cos (Real.pi / (2 * n))) -
              ((n * (n - 1) : ℕ) : ℝ) * ((Real.pi / (2 * n)) ^ 2 / 2))
          Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_dom : ∀ᶠ n : ℕ in Filter.atTop,
          ‖-(((n * (n - 1) : ℕ) : ℝ)) * Real.log (Real.cos (Real.pi / (2 * n))) -
            ((n * (n - 1) : ℕ) : ℝ) * ((Real.pi / (2 * n)) ^ 2 / 2)‖ ≤
            Real.pi ^ 4 / (16 * (n : ℝ) ^ 2) := by
        refine Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hn_ge3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have hx0 : 0 ≤ Real.pi / (2 * (n : ℝ)) := by positivity
        have hx1 : Real.pi / (2 * (n : ℝ)) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith [Real.pi_le_four]
        have hcb := h_cos_bound (Real.pi / (2 * n)) hx0 hx1
        have hfac :
            -(((n * (n - 1) : ℕ) : ℝ)) * Real.log (Real.cos (Real.pi / (2 * n))) -
              ((n * (n - 1) : ℕ) : ℝ) * ((Real.pi / (2 * n)) ^ 2 / 2) =
              -(((n * (n - 1) : ℕ) : ℝ) *
                (Real.log (Real.cos (Real.pi / (2 * n))) + (Real.pi / (2 * n)) ^ 2 / 2)) := by
          ring
        rw [Real.norm_eq_abs, hfac, abs_neg, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        calc
          ((n * (n - 1) : ℕ) : ℝ) *
              |Real.log (Real.cos (Real.pi / (2 * n))) + (Real.pi / (2 * n)) ^ 2 / 2|
              ≤ ((n * (n - 1) : ℕ) : ℝ) * (Real.pi / (2 * n)) ^ 4 := by
                gcongr
          _ ≤ (n : ℝ) ^ 2 * (Real.pi / (2 * n)) ^ 4 := by
                have hle : ((n * (n - 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
                  have hnat : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
                  simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hnat
                gcongr
          _ = Real.pi ^ 4 / (16 * (n : ℝ) ^ 2) := by
                field_simp [hn_pos.ne']
                ring
      have h_rhs : Filter.Tendsto (fun n : ℕ ↦ Real.pi ^ 4 / (16 * (n : ℝ) ^ 2))
          Filter.atTop (𝓝 0) := by
        have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) Filter.atTop Filter.atTop :=
          (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        have hmul : Filter.Tendsto (fun n : ℕ ↦ 16 * (n : ℝ) ^ 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) hpow
        exact tendsto_const_nhds.div_atTop hmul
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) h_dom h_rhs
    simpa using h_err_zero.add h_main
  have h_n_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (-((n * (n - 1) : ℕ) : ℤ)))
        Filter.atTop (𝓝 (Real.exp (Real.pi ^ 2 / 8))) := by
    have h_ev :
        (fun n : ℕ ↦ (Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (-((n * (n - 1) : ℕ) : ℤ))) =ᶠ[
          Filter.atTop]
        (fun n : ℕ ↦
          Real.exp (-(((n * (n - 1) : ℕ) : ℝ)) * Real.log (Real.cos (Real.pi / (2 * n))))) := by
      refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      dsimp only
      have hcos_pos : 0 < Real.cos (Real.pi / (2 * n)) := cos_pi_div_two_mul_pos hn
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hcos_pos,
        ← Real.exp_neg]
      congr 1
      ring
    exact (Real.continuous_exp.continuousAt.tendsto.comp hexp_lim).congr' h_ev.symm
  have h_sub : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 3) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have h_comp :
      Filter.Tendsto
        (fun k : ℕ ↦
          (Real.cos (Real.pi / (2 * ((2 * k + 3 : ℕ) : ℝ)))) ^
            (-((((2 * k + 3) * (2 * k + 2) : ℕ) : ℤ))))
        Filter.atTop (𝓝 (Real.exp (Real.pi ^ 2 / 8))) := by
    refine (h_n_lim.comp h_sub).congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 3
  exact h_comp.congr' h_eq.symm

end RegularPolygon

end Papers.arxiv_2512_14251
